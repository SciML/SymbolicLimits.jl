using ScopedValues: ScopedValue, with
import SpecialFunctions

const _GRUNTZ_SYMBOLS = ScopedValue{Dict{BasicSymbolic, Int}}()

isconstant(t::BasicSymbolic) = !issym(t) && !iscall(t)

# Keep SymbolicUtils symbols distinct from the constants and internal variables that
# the generic Gruntz front end otherwise identifies by their printed names.
function Gruntz.leafatom(t::BasicSymbolic)
    symbols = _GRUNTZ_SYMBOLS[]
    id = get!(() -> length(symbols) + 1, symbols, t)
    return Gruntz.Atom(:leaf, t, Any[], "L:symbolic:$id")
end

Gruntz.leaf_number(t::BasicSymbolic) = isconstant(t) ? Gruntz.from_number(unwrap_const(t)) : nothing
Gruntz.complex_leaf(t::BasicSymbolic) = isconstant(t) ? Gruntz.complex_leaf(unwrap_const(t)) : nothing
Gruntz.surely_free(t::BasicSymbolic) = issym(t)

function Gruntz.leaf_big(t::BasicSymbolic)
    issym(t) && throw(Gruntz.FreeSymbol(t))
    return invoke(Gruntz.leaf_big, Tuple{Any}, t)
end

function _supported_operation(op)
    op isa Function || return false
    name = nameof(op)
    return (isdefined(Base, name) && getfield(Base, name) === op) ||
        (isdefined(SpecialFunctions, name) && getfield(SpecialFunctions, name) === op)
end

function _check_supported(t, forbidden = nothing, domains = nothing)
    t isa Union{Integer, Rational, AbstractFloat, AbstractIrrational, Complex} && isfinite(t) ||
        throw(ArgumentError("Unsupported limit point or constant: $t"))
    return nothing
end

function _check_supported(t::BasicSymbolic, forbidden = nothing, domains = nothing)
    if issym(t)
        isequal(t, forbidden) && throw(ArgumentError("The limit point must not contain the limit variable"))
        _real_type(t) || error("Unsupported symbol type: $t::$(symtype(t))")
    elseif isconstant(t)
        _check_supported(unwrap_const(t))
    elseif iscall(t)
        op = operation(t)
        _supported_operation(op) || error("Unsupported operation: $op from $(parentmodule(op))")
        args = arguments(t)
        foreach(arg -> _check_supported(arg, forbidden, domains), args)
        # Inspect the input tree before Gruntz can cancel or introduce these operations.
        if domains !== nothing
            if op === log || op === sqrt
                for arg in args
                    _real_type(arg) && push!(domains, (arg, op === log))
                end
            elseif op === (^) && length(args) == 2
                base, exponent = args
                if _real_type(base) && _real_type(exponent) && !_integer_exponent(exponent)
                    push!(domains, (base, false))
                end
            end
        end
    else
        error("Unsupported expression: $t")
    end
    return nothing
end

_real_type(t) = (T = symtype(t); T === Number || T <: Real)

function _integer_exponent(t)
    value = unwrap_const(t)
    value isa Real && return isinteger(value)
    symtype(t) <: Integer && return true
    return iscall(t) && operation(t) in (floor, ceil, trunc, round)
end

_unresolved_domain(err) = err isa Union{Gruntz.NeedSign, Gruntz.GruntzError, Gruntz.NeedMorePrecision}

function _check_real_domains(domains, var, point, dir)
    isempty(domains) && return nothing
    length(domains) > 1 && unique!(first, domains)
    xa = Gruntz.leafatom(var)
    x = Gruntz.atomS(xa)
    Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), true, xa) do
        inf = Gruntz.infdir(point)
        approaches = if inf != 0
            (inf > 0 ? x : Gruntz.negS(x),)
        else
            p = try
                Gruntz.from_term(point)
            catch err
                _unresolved_domain(err) || rethrow()
                return
            end
            step = Gruntz.powS(x, Gruntz.Q(-1))
            dir === :+ ? (Gruntz.addS(p, step),) :
                dir === :- ? (Gruntz.subS(p, step),) :
                (Gruntz.addS(p, step), Gruntz.subS(p, step))
        end
        for (arg, islog) in domains, approach in approaches
            _eventually_negative(arg, xa, approach) || continue
            name = islog ? "Real logarithm" : "Real power"
            throw(DomainError(arg, "$name has an eventually negative $(islog ? "argument" : "base")"))
        end
    end
    return nothing
end

function _eventually_negative(arg, xa, approach)
    return try
        a = with(() -> Gruntz.from_term(arg), Gruntz.DEFER_DOMAIN => true)
        sign = Gruntz.structural_sign(a)
        sign === nothing || return sign < 0
        a = Gruntz.subs_atoms(a, atom -> atom == xa ? approach : nothing)
        Gruntz.sgn(Gruntz.resolve_piecewise(a, xa), xa) < 0
    catch err
        # An undecided sign leaves the domain to Gruntz's parameter cases.
        _unresolved_domain(err) || rethrow()
        false
    end
end

_contains(t, var) = t isa BasicSymbolic &&
    (issym(t) ? isequal(t, var) : iscall(t) && any(arg -> _contains(arg, var), arguments(t)))

_has_parameter(t, var) = t isa BasicSymbolic &&
    (issym(t) ? !isequal(t, var) : iscall(t) && any(arg -> _has_parameter(arg, var), arguments(t)))

function _limit_error(err::Gruntz.GruntzError)
    err.kind === :nolimit && return ArgumentError(err.msg)
    return ErrorException("Cannot compute the limit: $(err.msg)")
end

const _RELATIONS = Dict(:< => <, :<= => <=, :(==) => ==, :!= => !=, :>= => >=, :> => >)

_assumption(c::Gruntz.CaseCondition) = SymbolicUtils.term(_RELATIONS[c.rel], c.lhs, c.rhs; type = Bool)

function _gruntz_limit(expr, var, h, side)
    issym(var) || throw(ArgumentError("The limit variable must be a symbol"))
    point = unwrap_const(h)
    infinite = point isa Real && isinf(point)
    if infinite
        allowed = signbit(point) ? :right : :left
        side ∈ (allowed, _AUTO) || throw(ArgumentError("Cannot take limit on the $side side of $point"))
        point = signbit(point) ? -Inf : Inf
    end
    _check_supported(var)
    infinite || _check_supported(point, var)
    _contains(expr, var) || return unwrap_const(expr), Set{Any}()
    domains = Tuple{BasicSymbolic, Bool}[]
    _check_supported(expr, nothing, domains)
    dir = side === :left ? :- : side === :right ? :+ : :both
    symbols = Dict{BasicSymbolic, Int}()
    return with(_GRUNTZ_SYMBOLS => symbols) do
        _check_real_domains(domains, var, point, dir)
        value, assumptions = if _has_parameter(expr, var) || _has_parameter(point, var)
            _parametric_limit(expr, var, point, dir)
        else
            value = try
                Gruntz.gruntz_limit(expr, var, point; dir)
            catch err
                err isa Gruntz.GruntzError || rethrow()
                throw(_limit_error(err))
            end
            value, Set{Any}()
        end
        if value isa Number && iszero(value) && !infinite && _nonzero_at_point(expr, var, point)
            error("Cannot compute the limit: the expression is nonzero at the limit point")
        end
        return value, assumptions
    end
end

# The limit for generic parameter values, with the conditions of its case as the
# assumptions: the only case of `gruntz_cases` where the expression is defined, or else
# the one case whose conditions only exclude exceptional values.
function _parametric_limit(expr, var, point, dir)
    cases = try
        Gruntz.gruntz_cases(expr, var, point; dir)
    catch err
        err isa Gruntz.GruntzError || rethrow()
        throw(_limit_error(err))
    end
    generic = findall(case -> case.second !== :undefined, cases.cases)
    if length(generic) > 1
        filter!(i -> all(c -> c.rel === :!=, cases.cases[i].first), generic)
    end
    if length(generic) != 1
        split = _sign_split(cases.cases)
        split === nothing || return split
        error("Cannot compute the limit: it depends on the parameters as follows\n$(sprint(show, MIME"text/plain"(), cases))")
    end
    conditions, value = cases.cases[only(generic)]
    value isa Gruntz.GruntzError && throw(_limit_error(value))
    value === :nolimit && throw(ArgumentError("The limit does not exist for generic parameter values"))
    value isa Symbol && error("Cannot compute the limit: it is $value for generic parameter values")
    return value, Set{Any}(_assumption.(conditions))
end

# Opposite infinite limits for `d < 0` and `d > 0`, where `d` is the difference of the two
# sides of one condition, give the limit `copysign(Inf, ±sign(d))` for `d != 0`.
function _sign_split(cases)
    length(cases) in (2, 3) && all(case -> length(case.first) == 1, cases) || return nothing
    c = only(first(cases).first)
    on_c(case) = isequal(only(case.first).lhs, c.lhs) && isequal(only(case.first).rhs, c.rhs)
    all(on_c, cases) || return nothing
    below = findfirst(case -> only(case.first).rel in (:<, :<=), cases)
    above = findfirst(case -> only(case.first).rel in (:>, :>=), cases)
    (below === nothing || above === nothing) && return nothing
    low, high = cases[below].second, cases[above].second
    (low isa Float64 && isinf(low) && high == -low) || return nothing
    d = high > 0 ? c.lhs - c.rhs : c.rhs - c.lhs
    return copysign(Inf, sign(d)), Set{Any}([_assumption(Gruntz.CaseCondition(c.lhs, :!=, c.rhs))])
end

function _discontinuous_call(expr)
    return expr isa BasicSymbolic && iscall(expr) &&
        (
        operation(expr) in (floor, ceil, trunc, sign, mod, rem) ||
            any(_discontinuous_call, arguments(expr))
    )
end

# Check a zero limit against symbolic substitution at a finite point when defined.
function _nonzero_at_point(expr, var, point)
    _discontinuous_call(expr) && return false
    xa = Gruntz.leafatom(var)
    return Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, xa) do
        try
            p = Gruntz.from_term(point)
            e = with(() -> Gruntz.from_term(expr), Gruntz.DEFER_DOMAIN => true)
            at_point = Gruntz.subs_atoms(e, a -> a == xa ? p : nothing)
            return !iszero(at_point) && !Gruntz.ident_zero(at_point)
        catch err
            # At a singular point, substitution may be undefined even with a finite limit.
            err isa Union{Gruntz.GruntzError, DivideError, DomainError} || rethrow()
            return false
        end
    end
end
