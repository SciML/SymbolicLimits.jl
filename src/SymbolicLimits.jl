module SymbolicLimits

using PrecompileTools: @compile_workload, @setup_workload
using SymbolicUtils: SymbolicUtils, @syms, BasicSymbolic, issym, symtype, unwrap_const
using TermInterface: arguments, iscall, operation

export limit

include("limits.jl")
include("gruntz/Gruntz.jl")
include("symbolicutils_adapter.jl")
const _AUTO = :__0x6246e6c6ad56df8113c7eb80b2a84080__

"""
    limit(expr, var, h[, side::Symbol]; gruntz::Bool = false) -> Tuple

Compute the symbolic limit of `expr` as `var` approaches `h`.

# Arguments

  - `expr`: A scalar `SymbolicUtils.BasicSymbolic` expression, or a scalar value.
  - `var`: The symbolic variable that approaches `h`.
  - `h`: The finite limit point, `Inf`, or `-Inf`. With `gruntz = true`, `h` can also be
    an infinite rational (`1//0` or `-1//0`) or a symbolic expression that does not
    contain `var`.
  - `side::Symbol`: The optional direction of approach. Use `:left`, `:right`, or `:both`.
    When omitted, the function computes a two-sided finite limit and uses the only meaningful
    direction for `Inf` and `-Inf`.

# Keywords

  - `gruntz`: Use the bundled implementation of Gruntz's algorithm, adapted from
    GruntzLimit.jl by John Verzani (jverzani) and contributors under the MIT license,
    instead of the default algorithm. It supports trigonometric, hyperbolic and special
    functions and their inverses, finite symbolic limit points, and free parameters. It
    returns exact symbolic values, for example `log(2)` rather than `0.6931471805599453`,
    and it does not fall back to the default algorithm.

# Returns

A tuple `(value, assumptions)`. By default, `assumptions` is a `Set` of symbolic
propositions used by the zero-equivalence heuristic, and the result is valid when every
proposition in `assumptions` holds.

With `gruntz = true`, `assumptions` is a `Set` of symbolic conditions on the free
parameters of `expr` and `h`, and the result is correct if they all hold. For example, the
limit of `sin(a*x)/sin(b*x)` at zero is `a/b` under the assumption `b != 0`. Assumptions
can also restrict the real domain of the input, even when the limit value is constant.

# Throws

Throws `ArgumentError` when `side` is not `:left`, `:right`, or `:both`, or when a direction
is incompatible with an infinite limit point. A two-sided finite limit throws `ArgumentError`
when its one-sided values differ.

With `gruntz = true`, `limit` also throws `ArgumentError` when no limit exists. It throws
`DomainError` when a real logarithm, non-integer power or inverse function is provably
outside its domain arbitrarily far along the requested approach. A real logarithm
requires a positive argument. A real non-integer power requires a nonnegative base, and a
negative exponent requires a positive base. It throws `ErrorException` when the expression
uses an unsupported operation or when the limit cannot be computed, for example when a
sign along the approach cannot be certified or when the parameter cases cannot be
combined into a single generic result.

# Examples

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real b::Real
(x, a, b)

julia> limit(x^2 / exp(x), x, Inf)[1]
0

julia> limit(1 / x, x, 0, :left)[1]
-Inf

julia> limit(log(x), x, 2, :left)
(0.6931471805599453, Set(Any[true]))

julia> limit(log(x), x, 2, :left; gruntz = true)
(log(2), Set{Any}())

julia> limit(sin(x) / x, x, 0; gruntz = true)[1]
1

julia> limit((sin(x) - sin(a)) / (x - a), x, a; gruntz = true)[1]
cos(a)

julia> limit(sin(a * x) / sin(b * x), x, 0; gruntz = true)
(a / b, Set(Any[b != 0]))

julia> limit(a * x, x, Inf; gruntz = true)
(copysign(Inf, sign(a)), Set(Any[a != 0]))
```
"""
function limit end

function limit(expr, var::BasicSymbolic, h; gruntz::Bool = false)
    return gruntz ? limit(expr, var, h, _AUTO; gruntz) : limit(expr, var, h, _AUTO)
end
limit(expr, var::BasicSymbolic, h, side::Symbol; gruntz::Bool = false) = expr
function limit(expr::BasicSymbolic, var::BasicSymbolic, h, side::Symbol; gruntz::Bool = false)
    side ∈ (:left, :right, :both, _AUTO) || throw(ArgumentError("Unknown side: $side"))
    gruntz && return _gruntz_limit(expr, var, h, side)
    return if isinf(h)
        if signbit(h)
            side ∈ (:right, _AUTO) ||
                throw(ArgumentError("Cannot take limit on the $side side of -Inf"))
            if has_wrapped_irrational(expr)
                result = irrational_limit_inf(expr, var, h)
                result === nothing || return result
            end
            limit_inf(SymbolicUtils.substitute(expr, Dict(var => -var)), var)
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
