module SymbolicLimits

using PrecompileTools: @compile_workload, @setup_workload
using SymbolicUtils: SymbolicUtils, @syms, BasicSymbolic, issym, symtype, unwrap_const
using TermInterface: arguments, iscall, operation

export limit

include("gruntz/Gruntz.jl")
include("symbolicutils_adapter.jl")
const _AUTO = :__0x6246e6c6ad56df8113c7eb80b2a84080__

"""
    limit(expr, var, h[, side::Symbol])

Compute the symbolic limit of `expr` as `var` approaches `h` with Gruntz's algorithm.

# Arguments

  - `expr`: A scalar `SymbolicUtils.BasicSymbolic` expression, or a scalar value.
  - `var`: The symbolic variable that approaches `h`.
  - `h`: The limit point: an infinity (including `1//0` and `-1//0`), a finite number,
    or a symbolic expression that does not contain `var`.
  - `side::Symbol`: The optional direction of approach. Use `:left`, `:right`, or `:both`.
    When omitted, the function computes a two-sided finite limit and uses the only meaningful
    direction for `Inf` and `-Inf`.

# Returns

For a `SymbolicUtils` expression, a tuple `(value, assumptions)`, where `value` is the
computed limit and `assumptions` is a `Set` of symbolic conditions on the free parameters
of `expr` and `h`. The returned result is correct if the assumptions all hold. For example,
the limit of `sin(a*x)/sin(b*x)` at zero is `a/b` under the assumption `b != 0`. Assumptions
can also restrict the real domain of the input, even when the limit value is constant.

For a plain scalar input, `limit` returns that scalar. For example, `limit(1.5, x, Inf)`
returns `1.5`.

Results are exact and symbolic. Floating-point inputs are read as exact rationals, so
`limit(1.5 * x / (x + 1), x, Inf)[1]` returns `3//2`, and closed limits can be symbolic
terms such as `log(2)` or `(-1//2)*exp(1)`. A real numeric result converts to `Float64`
with `Float64(value)`. `float(value)` selects a floating-point type from the input, so a
`Rational{BigInt}` becomes a `BigFloat`. A complex result converts with `ComplexF64`;
`Float64` throws `InexactError`. Symbolic terms require folding first with
`SymbolicUtils.unwrap_const(SymbolicUtils.evaluate(value))`. Folding uses ordinary
floating-point arithmetic, so a closed term can round. Convert a real folded result to
`Float64` and a complex folded result to `ComplexF64`.

# Throws

Throws `ArgumentError` when no limit exists, when `side` is not `:left`, `:right`, or `:both`,
or when a direction is incompatible with an infinite limit point. A two-sided finite limit
throws `ArgumentError` when its one-sided values differ. Throws `DomainError` when a real
logarithm or non-integer power is provably outside its domain arbitrarily far along the
requested approach. A real logarithm requires a positive argument. A real non-integer
power requires a nonnegative base, and a negative fractional exponent requires a positive
base. Real `atanh` requires `abs(x) < 1`, `acoth` requires `abs(x) > 1`, `asech` requires
`0 < x <= 1`, and `acsch` excludes zero, including floating-point zero.
Throws `ErrorException` when the expression uses an unsupported operation or when the
limit cannot be computed, for example when the parameter cases cannot be combined into a
single generic result.

# Examples

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real b::Real
(x, a, b)

julia> limit(x^2 / exp(x), x, Inf)[1]
0

julia> limit(1 / x, x, 0, :left)[1]
-Inf

julia> limit(sin(x) / x, x, 0)[1]
1

julia> limit((sin(x) - sin(a)) / (x - a), x, a)[1]
cos(a)

julia> limit(sin(a * x) / sin(b * x), x, 0)
(a / b, Set(Any[b != 0]))

julia> limit(a * x, x, Inf)
(copysign(Inf, sign(a)), Set(Any[a != 0]))
```
"""
function limit end

limit(expr, var::BasicSymbolic, h) = limit(expr, var, h, _AUTO)
limit(expr, var::BasicSymbolic, h, side::Symbol) = expr
function limit(expr::BasicSymbolic, var::BasicSymbolic, h, side::Symbol)
    side ∈ (:left, :right, :both, _AUTO) || throw(ArgumentError("Unknown side: $side"))
    return _gruntz_limit(expr, var, h, side)
end

include("precompilation.jl")

end
