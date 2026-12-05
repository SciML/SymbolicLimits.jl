module SymbolicLimits

using PrecompileTools: @compile_workload, @setup_workload
using SymbolicUtils: @syms

export limit

include("limits.jl")
include("gruntz/Gruntz.jl")
include("gruntz_backend.jl")
const _AUTO = :__0x6246e6c6ad56df8113c7eb80b2a84080__

"""
    limit(expr, var, h[, side::Symbol]; gruntz::Bool = false)

Compute the symbolic limit of `expr` as `var` approaches `h`.

# Arguments

  - `expr`: A scalar `SymbolicUtils.BasicSymbolic` expression, or a scalar value.
  - `var`: The symbolic variable that approaches `h`.
  - `h`: The finite limit point, `Inf`, or `-Inf`.
  - `side::Symbol`: The optional direction of approach. Use `:left`, `:right`, or `:both`.
    When omitted, the function computes a two-sided finite limit and uses the only meaningful
    direction for `Inf` and `-Inf`.

# Keywords

  - `gruntz`: Select the bundled Gruntz backend, adapted from jverzani and contributors'
    GruntzLimit.jl. It handles additional operations and finite symbolic points. If it
    cannot compute a limit, the existing algorithm is used. It throws `ArgumentError`
    when the backend determines that a limit does not exist.

# Returns

A tuple `(value, assumptions)`, where `value` is the computed limit and `assumptions` is a
`Set` of symbolic propositions used by the zero-equivalence heuristic. The result is valid
when every proposition in `assumptions` holds. Successful Gruntz results have an empty
assumption set. Results with free parameters can be generic.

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

function limit(expr, var::BasicSymbolic, h; gruntz::Bool = false)
    return gruntz ? limit(expr, var, h, _AUTO; gruntz) : limit(expr, var, h, _AUTO)
end
limit(expr, var::BasicSymbolic, h, side::Symbol; gruntz::Bool = false) = expr
function limit(expr::BasicSymbolic, var::BasicSymbolic, h, side::Symbol; gruntz::Bool = false)
    side ∈ (:left, :right, :both, _AUTO) || throw(ArgumentError("Unknown side: $side"))
    if gruntz
        result = _bundled_gruntz_limit(expr, var, h, side)
        result === nothing || return result
    end
    return _existing_limit(expr, var, h, side)
end

function _existing_limit(expr, var, h, side)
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
        if side == :left
            limit_inf(SymbolicUtils.substitute(expr, Dict(var => h - 1 / var)), var)
        elseif side == :right
            limit_inf(SymbolicUtils.substitute(expr, Dict(var => h + 1 / var)), var)
        else
            @assert side ∈ (:both, _AUTO)
            assumptions = LimitAssumptions()
            left = limit_inf(SymbolicUtils.substitute(expr, Dict(var => h - 1 / var)), var, assumptions)
            right = limit_inf(SymbolicUtils.substitute(expr, Dict(var => h + 1 / var)), var, assumptions)
            limits_equal(left, right, assumptions) ||
                throw(ArgumentError("The left sided limit ($left) and right sided limit ($right) are not equal"))
            right, assumptions.recorded
        end
    end
end

include("precompilation.jl")

end
