using ScopedValues: ScopedValue, with
import SpecialFunctions

const _GRUNTZ_SYMBOLS = ScopedValue{Dict{BasicSymbolic, Int}}()
const _RealDomain = Tuple{BasicSymbolic, Union{Function, Rational{Int}, BasicSymbolic}}
const _RESTRICTED_INVERSES = (asin, acos, atanh, acosh, asec, acsc, asech, acoth, acsch)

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

function _supported_operation(op)
    op isa Function || return false
    name = nameof(op)::Symbol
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
            if op === log
                for arg in args
                    _real_type(arg) && push!(domains, (arg, log))
                end
            elseif op in _RESTRICTED_INVERSES && length(args) == 1 && _real_type(only(args))
                push!(domains, (only(args), op))
            elseif op === sqrt && length(args) == 1 && _real_type(only(args))
                push!(domains, (only(args), 1 // 2))
            elseif op === (^) && length(args) == 2
                base, exponent = args
                if _real_type(base) && _real_type(exponent) && !_integer_exponent(exponent)
                    push!(domains, (base, exponent))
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

function _domain_constraints(a, op::Function)
    one = Gruntz.oneS()
    if op === log
        return ((a, :positive),)
    elseif op === acsch
        return ((Gruntz.mulS(a, a), :positive),)
    elseif op === acosh
        return ((Gruntz.subS(a, one), :nonnegative),)
    elseif op === asech
        return ((a, :positive), (Gruntz.subS(one, a), :nonnegative))
    elseif op in (asec, acsc, acoth)
        bound = Gruntz.subS(Gruntz.mkabs(a), one)
        return ((bound, op === acoth ? :positive : :nonnegative),)
    end
    relation = op === atanh ? :positive : :nonnegative
    return ((Gruntz.addS(a, one), relation), (Gruntz.subS(one, a), relation))
end

_domain_constraints(a, exponent) = ((a, :power),)

function _check_real_domains(domains, xa, point, dir; iscase = false)
    isempty(domains) && return nothing
    x = Gruntz.atomS(xa)
    inf = Gruntz.infdir(point)
    approaches = if inf != 0
        (inf > 0 ? x : Gruntz.negS(x),)
    else
        p = Gruntz.from_term(point)
        step = Gruntz.powS(x, Gruntz.Q(-1))
        dir === :+ ? (Gruntz.addS(p, step),) :
            dir === :- ? (Gruntz.subS(p, step),) :
            (Gruntz.addS(p, step), Gruntz.subS(p, step))
    end
    for (arg, rule) in domains
        # The input tree is visited children first. Only normalize an exponent
        # after checking the domains of the operations that produced it.
        if rule isa BasicSymbolic
            exponent = with(() -> Gruntz.from_term(rule), Gruntz.DEFER_DOMAIN => true)
            q = Gruntz.ratconst(exponent)
            q !== nothing && isinteger(q) && continue
        end
        a = with(() -> Gruntz.from_term(arg), Gruntz.DEFER_DOMAIN => true)
        for (constraint, relation) in _domain_constraints(a, rule)
            sign = Gruntz.structural_sign(constraint)
            for approach in approaches
                s = sign === nothing ? _approach_sign(constraint, xa, approach) : sign
                s > 0 && continue
                s == 0 && (
                    relation === :nonnegative ||
                        (relation === :power && _nonnegative_exponent(rule, xa, approach))
                ) && continue
                msg = if rule === log
                    "Expected an eventually positive real logarithm argument"
                elseif rule isa Function
                    "Real $rule is undefined along the approach"
                else
                    "Real non-integer power is undefined along the approach"
                end
                iscase && throw(Gruntz.GruntzError("$msg: $arg", :domain))
                throw(DomainError(arg, msg))
            end
        end
    end
    return nothing
end

function _approach_sign(a, xa, approach)
    substituted = Gruntz.subs_atoms(a, atom -> atom == xa ? approach : nothing)
    resolved = Gruntz.resolve_piecewise(substituted, xa)
    return try
        Gruntz.sgn(resolved, xa)
    catch err
        (err isa Gruntz.GruntzError && err.kind === :fail && err.msg == Gruntz.OSC_MSG) || rethrow()
        Gruntz.oscillatory_domain_sign(resolved, xa)
    end
end

function _nonnegative_exponent(exponent, xa, approach)
    value = unwrap_const(exponent)
    value isa Real && return value >= 0
    e = with(() -> Gruntz.from_term(exponent), Gruntz.DEFER_DOMAIN => true)
    return _approach_sign(e, xa, approach) >= 0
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

function _unwrap_identity(t)
    while t isa BasicSymbolic && iscall(t) && operation(t) === identity && length(arguments(t)) == 1
        t = only(arguments(t))
    end
    return unwrap_const(t)
end

const _ARITHMETIC_OPS = (identity, +, -, *, /, floor, ceil, sign)

function _closed_arithmetic(t)
    t isa BasicSymbolic && iscall(t) || return unwrap_const(t) isa Real
    return operation(t) in _ARITHMETIC_OPS &&
        all(_closed_arithmetic, arguments(t))
end

# Use Gruntz's exact arithmetic and sign certificates for closed terms.
# Numerical substitution first would lose the sign of π - Float64(π).
function _closed_value(expr, xa)
    literal = _unwrap_identity(expr)
    literal isa BasicSymbolic && iscall(literal) || return literal
    op = operation(literal)
    args = arguments(literal)
    all(_closed_arithmetic, args) || return expr
    normalize(t) = Gruntz.resolve_piecewise(Gruntz.from_term(t), xa)
    if op === iszero && length(args) == 1
        return iszero(Gruntz.csign(normalize(only(args))))
    elseif op in values(_RELATIONS) && length(args) == 2
        a, b = normalize.(args)
        return op(Gruntz.csign(Gruntz.subS(a, b)), 0)
    end
    op in _ARITHMETIC_OPS || return expr
    r = Gruntz.ratconst(normalize(literal))
    return r === nothing ? expr : Gruntz.num(r)
end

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
    independent = !_contains(expr, var)
    parameters = _has_parameter(expr, var)
    domains = _RealDomain[]
    _check_supported(expr, nothing, domains)
    if independent
        # Parameter-only expressions pass through unchanged. Still validate
        # closed subexpressions, e.g. the logarithm in a + log(-1).
        filter!(domains) do (arg, rule)
            !_has_parameter(arg, var) && !_has_parameter(rule, var)
        end
        parameters && isempty(domains) && return unwrap_const(expr), Set{Any}()
    end
    length(domains) > 1 && unique!(domains)
    dir = side === :left ? :- : side === :right ? :+ : :both
    symbols = Dict{BasicSymbolic, Int}()
    return with(_GRUNTZ_SYMBOLS => symbols) do
        value, assumptions = if !independent && (parameters || _has_parameter(point, var))
            _parametric_limit(expr, var, point, dir, domains)
        else
            value = try
                if independent || !isempty(domains)
                    xa = Gruntz.leafatom(var)
                    constant = Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), true, xa) do
                        _check_real_domains(domains, xa, point, dir)
                        independent && !parameters ? _closed_value(expr, xa) : unwrap_const(expr)
                    end
                    independent && return constant, Set{Any}()
                end
                Gruntz.gruntz_limit(expr, var, point; dir)
            catch err
                err isa Gruntz.GruntzError || rethrow()
                throw(_limit_error(err))
            end
            # Gruntz's exact zero has no sign. Preserve the IEEE direction
            # of a floating-point or irrational coefficient divided by x.
            if infinite && value isa Real && iszero(value)
                quotient = _unwrap_identity(expr)
                if iscall(quotient) && operation(quotient) === (/)
                    coefficient, denominator = _unwrap_identity.(arguments(quotient))
                    if coefficient isa Union{AbstractFloat, AbstractIrrational} && isequal(denominator, var)
                        return coefficient / unwrap_const(h), Set{Any}()
                    end
                end
            end
            if value isa Number && iszero(value) && !infinite && _nonzero_at_point(expr, Gruntz.leafatom(var), point)
                error("Cannot compute the limit: the expression is nonzero at the limit point")
            end
            value, Set{Any}()
        end
        return value, assumptions
    end
end

# The limit for generic parameter values, with the conditions of its case as the
# assumptions: the only case of `gruntz_cases` where the expression is defined, or else
# the one case whose conditions only exclude exceptional values.
function _parametric_limit(expr, var, point, dir, domains)
    finite = Gruntz.infdir(point) == 0
    cases = try
        xa = Gruntz.leafatom(var)
        Gruntz._gruntz_cases(expr, var, xa) do
            _check_real_domains(domains, xa, point, dir; iscase = true)
            value = Gruntz.limit_value(expr, xa, point, dir)
            if finite && value isa Gruntz.Sum && iszero(value) && _nonzero_at_point(expr, xa, point)
                throw(Gruntz.GruntzError("the expression is nonzero at the limit point"))
            end
            value
        end
    catch err
        err isa Gruntz.GruntzError || rethrow()
        throw(_limit_error(err))
    end
    generic = findall(case -> case.second !== :undefined && case.second !== :domain, cases.cases)
    if isempty(generic) && any(case -> case.second === :domain, cases.cases)
        throw(DomainError(expr, "A real operation is undefined on the requested approach"))
    end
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
function _nonzero_at_point(expr, xa, point)
    _discontinuous_call(expr) && return false
    ctx = Gruntz.CONTEXT[]
    return Gruntz.with_context(ctx.conds, ctx.subst, false, xa) do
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
