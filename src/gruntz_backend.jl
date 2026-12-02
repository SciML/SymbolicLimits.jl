using ScopedValues: ScopedValue, with
import SpecialFunctions

const _GRUNTZ_SYMBOLS = ScopedValue{Dict{BasicSymbolic, Int}}()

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

function _gruntz_operation(op)
    op isa Function || return false
    name = nameof(op)
    return (isdefined(Base, name) && getfield(Base, name) === op) ||
        (isdefined(SpecialFunctions, name) && getfield(SpecialFunctions, name) === op)
end

function _gruntz_compatible(t, forbidden = nothing)
    return t isa Union{Integer, Rational, AbstractFloat, AbstractIrrational, Complex} && isfinite(t)
end

function _gruntz_compatible(t::BasicSymbolic, forbidden = nothing)
    if issym(t)
        isequal(t, forbidden) && throw(ArgumentError("The limit point must not contain the limit variable"))
        T = symtype(t)
        return T === Number || T <: Real
    elseif isconstant(t)
        return _gruntz_compatible(unwrap_const(t))
    end
    return iscall(t) && _gruntz_operation(operation(t)) &&
        all(arg -> _gruntz_compatible(arg, forbidden), arguments(t))
end

function _bundled_gruntz_limit(expr, var, h, side)
    issym(var) || throw(ArgumentError("The limit variable must be a symbol"))
    point = unwrap_const(h)
    infinite = point isa AbstractFloat && isinf(point)
    if infinite
        allowed = signbit(point) ? :right : :left
        side ∈ (allowed, _AUTO) || throw(ArgumentError("Cannot take limit on the $side side of $point"))
    end
    (
        _gruntz_compatible(var) && _gruntz_compatible(expr) &&
            (infinite || _gruntz_compatible(point, var))
    ) || return nothing
    dir = side === :left ? :- : side === :right ? :+ : :both
    symbols = Dict{BasicSymbolic, Int}()
    return with(_GRUNTZ_SYMBOLS => symbols) do
        value = try
            Gruntz.gruntz_limit(expr, var, point; dir)
        catch err
            err isa Gruntz.GruntzError || rethrow()
            if err.kind === :nolimit &&
                    (length(symbols) == 1 || _gruntz_agrees(expr, var, point, dir, :nolimit))
                throw(ArgumentError(err.msg))
            end
            return nothing
        end
        if value isa Number && iszero(value)
            if !infinite && _nonzero_at_point(expr, var, point)
                return nothing
            end
            if length(symbols) > 1 && !_gruntz_agrees(expr, var, point, dir, value)
                return nothing
            end
        end
        return value, Set{Any}()
    end
end

function _gruntz_agrees(expr, var, point, dir, expected)
    cases = try
        Gruntz.gruntz_cases(expr, var, point; dir)
    catch err
        err isa Gruntz.GruntzError || rethrow()
        return false
    end
    return length(cases) == 1 && isempty(first(cases).first) && isequal(first(cases).second, expected)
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
