module SymbolicLimits

using PrecompileTools: @compile_workload, @setup_workload
using SymbolicUtils: @syms

export limit

include("limits.jl")
const _AUTO = :__0x6246e6c6ad56df8113c7eb80b2a84080__

"""
    limit(expr, var, h[, side::Symbol]) -> Tuple

Compute the symbolic limit of `expr` as `var` approaches `h`.

# Arguments

  - `expr`: A scalar `SymbolicUtils.BasicSymbolic` expression, or a scalar value.
  - `var`: The symbolic variable that approaches `h`.
  - `h`: The finite limit point, `Inf`, or `-Inf`.
  - `side::Symbol`: The optional direction of approach. Use `:left`, `:right`, or `:both`.
    When omitted, the function computes a two-sided finite limit and uses the only meaningful
    direction for `Inf` and `-Inf`.

# Returns

A tuple `(value, assumptions)`, where `value` is the computed limit and `assumptions` is a
`Set` of symbolic propositions used by the zero-equivalence heuristic. The result is valid
when every proposition in `assumptions` holds.

# Throws

Throws `ArgumentError` when `side` is not `:left`, `:right`, or `:both`, or when a direction
is incompatible with an infinite limit point. A two-sided finite limit throws `ArgumentError`
when its one-sided values differ.

# Examples

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real
(x,)

julia> limit(x^2 / exp(x), x, Inf)[1]
0

julia> limit(1 / x, x, 0, :left)[1]
-Inf
```
"""
function limit end

limit(expr, var::BasicSymbolic, h) = limit(expr, var, h, _AUTO)
limit(expr, var::BasicSymbolic, h, side::Symbol) = expr
function _bigfloat_limit_point(var, h)
    if issym(var) && symtype(var) <: BigFloat && h isa Real &&
            (h isa Integer || h isa AbstractFloat || h isa Rational)
        h isa BigFloat && return h
        isfinite(h) || return h
        point = BigFloat(h)
        point == h && return point
    end
    return h
end

function _finite_limit(expr, var, h, side, axis)
    step = 1 / axis
    if side == :left
        return limit_inf(SymbolicUtils.substitute(expr, Dict(var => h - step)), axis)
    elseif side == :right
        return limit_inf(SymbolicUtils.substitute(expr, Dict(var => h + step)), axis)
    end
    @assert side ∈ (:both, _AUTO)
    assumptions = LimitAssumptions()
    left = limit_inf(SymbolicUtils.substitute(expr, Dict(var => h - step)), axis, assumptions)
    right = limit_inf(SymbolicUtils.substitute(expr, Dict(var => h + step)), axis, assumptions)
    limits_equal(left, right, assumptions) ||
        throw(ArgumentError("The left sided limit ($left) and right sided limit ($right) are not equal"))
    return right, assumptions.recorded
end

function limit(expr::BasicSymbolic, var::BasicSymbolic{T}, h, side::Symbol) where {T}
    side ∈ (:left, :right, :both, _AUTO) || throw(ArgumentError("Unknown side: $side"))
    return if isinf(h)
        if signbit(h)
            side ∈ (:right, _AUTO) ||
                throw(ArgumentError("Cannot take limit on the $side side of -Inf"))
            limit_inf(SymbolicUtils.substitute(expr, Dict(var => -var)), var)
        else
            side ∈ (:left, _AUTO) ||
                throw(ArgumentError("Cannot take limit on the $side side of Inf"))
            limit_inf(expr, var)
        end
    else
        axis = issym(var) && symtype(var) <: AbstractFloat ?
            SymbolicUtils.Sym{T}(gensym(); type = Real) : var
        point = _bigfloat_limit_point(var, h)
        if point isa BigFloat
            setprecision(BigFloat, precision(point)) do
                _finite_limit(expr, var, point, side, axis)
            end
        else
            _finite_limit(expr, var, point, side, axis)
        end
    end
end

include("precompilation.jl")

end
