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

Numeric constants such as `log(1 + exp(3)) - 3` are not rounded when their zero test or sign
affects the result. If it cannot be determined, an `ErrorException` is thrown. A result that
depends on other symbols keeps its constants unevaluated.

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
    return if isinf(h)
        if signbit(h)
            side ∈ (:right, _AUTO) ||
                throw(ArgumentError("Cannot take limit on the $side side of -Inf"))
            if has_wrapped_irrational(expr)
                result = irrational_limit_inf(expr, var, h)
                result === nothing || return result
            end
            limit_inf(substitute_keeping_constants(expr, var, -var), var; input = expr)
        else
            side ∈ (:left, _AUTO) ||
                throw(ArgumentError("Cannot take limit on the $side side of Inf"))
            if has_wrapped_irrational(expr)
                result = irrational_limit_inf(expr, var, h)
                result === nothing && throw(unsupported_irrational_limit())
                return result
            end
            limit_inf(expr, var)
        end
    else
        if side == :left
            limit_inf(substitute_keeping_constants(expr, var, h - 1 / var), var; input = expr, point = h)
        elseif side == :right
            limit_inf(substitute_keeping_constants(expr, var, h + 1 / var), var; input = expr, point = h)
        else
            @assert side ∈ (:both, _AUTO)
            assumptions = LimitAssumptions(has_uncertain_float(expr) || has_uncertain_float(h))
            left = limit_inf(substitute_keeping_constants(expr, var, h - 1 / var), var, assumptions)
            right = limit_inf(substitute_keeping_constants(expr, var, h + 1 / var), var, assumptions)
            limits_equal(left, right, assumptions) ||
                throw(ArgumentError("The left sided limit ($left) and right sided limit ($right) are not equal"))
            limit_value(right, expr, assumptions.float_zero, h), assumptions.recorded
        end
    end
end

include("precompilation.jl")

end
