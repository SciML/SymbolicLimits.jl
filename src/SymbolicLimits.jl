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
function limit(expr::BasicSymbolic, var::BasicSymbolic, h, side::Symbol)
    side ∈ (:left, :right, :both, _AUTO) || throw(ArgumentError("Unknown side: $side"))
    wrapped = has_wrapped_irrational(expr)
    h = wrapped ? unwrap_const(h) : h
    if h isa Real && isinf(h)
        allowed_side = signbit(h) ? :right : :left
        side ∈ (allowed_side, _AUTO) ||
            throw(ArgumentError("Cannot take limit on the $side side of $h"))
    end
    wrapped && return irrational_limit(expr, var, h, side)
    has_wrapped_irrational(h) && throw(unsupported_irrational_limit())
    function solve_at_infinity(shifted, assumptions...)
        has_wrapped_irrational(shifted) && throw(unsupported_irrational_limit())
        return limit_inf(shifted, var, assumptions...)
    end
    return if isinf(h)
        if signbit(h)
            solve_at_infinity(SymbolicUtils.substitute(expr, Dict(var => -var)))
        else
            solve_at_infinity(expr)
        end
    else
        if side == :left
            solve_at_infinity(SymbolicUtils.substitute(expr, Dict(var => h - 1 / var)))
        elseif side == :right
            solve_at_infinity(SymbolicUtils.substitute(expr, Dict(var => h + 1 / var)))
        else
            @assert side ∈ (:both, _AUTO)
            assumptions = LimitAssumptions()
            left = solve_at_infinity(SymbolicUtils.substitute(expr, Dict(var => h - 1 / var)), assumptions)
            right = solve_at_infinity(SymbolicUtils.substitute(expr, Dict(var => h + 1 / var)), assumptions)
            limits_equal(left, right, assumptions) ||
                throw(ArgumentError("The left sided limit ($left) and right sided limit ($right) are not equal"))
            right, assumptions.recorded
        end
    end
end

include("precompilation.jl")

end
