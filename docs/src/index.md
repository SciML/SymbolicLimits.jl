```@meta
CurrentModule = SymbolicLimits
```

# SymbolicLimits.jl

SymbolicLimits.jl computes symbolic limits of SymbolicUtils expressions with the
algorithm from Dominik Gruntz's thesis
[*On Computing Limits in a Symbolic Manipulation System*](https://doi.org/10.3929/ethz-a-001631582)
(ETH Zürich, 1996).

The implementation is adapted from [GruntzLimit.jl](https://github.com/jverzani/GruntzLimit.jl)
by John Verzani (jverzani) and contributors, and keeps their MIT license.

## Quick Start

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real;

julia> limit(exp(x + exp(-x)) - exp(x), x, Inf)[1]
1

julia> limit(sin(x) / x, x, 0)[1]
1

julia> limit((x^2 - 1) / (x - 1), x, 1)[1]
2

julia> limit((sin(x) - sin(a)) / (x - a), x, a)[1]
cos(a)
```

## Breaking change for numeric callers

Gruntz is the only limit algorithm. A closed limit can now be an exact symbolic
term. In v1.2.3, the example below returned the `Float64` value `0.6931471805599453`
with the trivial assumption `true`. Directly calling `Float64(value)` on the new
symbolic result raises a `MethodError`. Evaluate the closed term first.

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real;

julia> value, conditions = limit(log(x), x, 2, :left)
(log(2), Set{Any}())

julia> SymbolicUtils.unwrap_const(SymbolicUtils.substitute(value, Dict(); fold = Val(true)))
0.6931471805599453
```

For parameterized results, check the conditions and substitute the parameter
values before converting the result to a number.

## Supported expressions

Expressions may combine rational operations, powers with any real exponent, `exp`,
`log`, trigonometric and hyperbolic functions and their inverses, `abs`, `sign`, `erf`
and related special functions. The limit point is an infinity (including `1//0` and
`-1//0`), a finite number, or a symbolic expression that does not contain the limit
variable. The limit variable and the other symbols are treated as real. A real logarithm
requires an eventually positive argument, and a real non-integer power requires an
eventually nonnegative base, with a positive base required for a negative exponent. For example,
`sqrt(x)` has a right-hand limit of zero at zero and raises `DomainError` from the left.
Real inverse functions also require their arguments to stay in their domains along the
approach. For example, `asin` and `acos` accept arguments in `[-1, 1]`, `atanh` requires
`-1 < x < 1`, and `acosh` requires `x >= 1`. The real domains of `acoth`, `asech`
and `acsch` require `abs(x) > 1`, `0 < x <= 1` and `x != 0`, respectively.
These conditions apply to explicit floating-point constants as well. A limit point itself can lie on a domain
boundary, as in the approach of `atanh(x)` to `Inf` when `x` tends to 1 from the left.
Domain checks apply to operations present in the input expression. To preserve a nested
operation that would be simplified during construction, use `SymbolicUtils.term`, as in
`term(^, term(^, a + x, 1//2), 2)`.

## Assumptions

`limit` returns `(value, assumptions)`. The returned result is correct if the assumptions
all hold. The assumptions are conditions on the free parameters that can restrict both
the value and the real domain of the input along the requested approach:

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real b::Real;

julia> limit(sin(a * x) / sin(b * x), x, 0)
(a / b, Set(Any[b != 0]))

julia> limit(a * x, x, Inf)
(copysign(Inf, sign(a)), Set(Any[a != 0]))

julia> limit(exp(log(a + x)), x, 0, :right)
(a, Set(Any[a >= 0]))
```

When `a = 0`, `a + x` is positive throughout the right-hand approach, so the
assumption includes zero. At negative `a`, the specialized call raises `DomainError`.

When the parameter cases cannot be combined into a single generic result, as for
`exp(a * x) / exp(x)` at `Inf`, `limit` throws an error that lists the cases.
Substitute a value or an expression of known sign for the parameter to compute one
of them.

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real;

julia> limit(exp(a * x) / exp(x), x, Inf)
ERROR: Cannot compute the limit: it depends on the parameters as follows
LimitCases with 3 cases:
  a < 1  =>  0
  a == 1  =>  1
  a > 1  =>  Inf
[...]
```

Zero equivalence of exp-log expressions is undecidable. Exact zeros are decided
symbolically, and some signs of constants are estimated numerically. When a required
zero or sign test cannot be resolved, `limit` throws an error instead of returning a
value that depends on it. When the limit does not exist, `limit` throws an
`ArgumentError`.

## Performance

`limit` computes every limit with the Gruntz algorithm. On the 149-case corpus of [PR
#79](https://github.com/SciML/SymbolicLimits.jl/pull/79) (rational functions, the examples
of Gruntz's thesis, exp/log, trigonometric limits at finite points, oscillatory limits,
symbolic parameters and this package's tests), v1.3.0 returns the expected limit for 142
cases, against 60 for v1.2.3, which used a series-based method.

### Warm calls

Minimum of up to 35 `BenchmarkTools` samples per corpus case after its first call,
single-threaded, Julia 1.12.7 on an Apple M2 Max. GruntzLimit.jl, whose code `limit`
adapts, is called with `dir = :both` for two-sided limits at finite points; `limit` also
returns the assumption set.

| Warm time over the 149 cases | SymbolicLimits v1.3.0 | GruntzLimit.jl 1.9.1 |
|:---|---:|---:|
| Median | 0.66 ms | 0.68 ms |
| Sum | 939 ms | 1003 ms |

### Compared with v1.2.3

Measured for [PR #79](https://github.com/SciML/SymbolicLimits.jl/pull/79) on Julia 1.12.4.
v1.2.3 fails in under 0.2 ms on most of the inputs it does not support, so the all-case
median is lower for it.

| Measurement | v1.2.3 | v1.3.0 |
|:---|---:|---:|
| Median warm time, the 60 corpus cases both solve | 23.3 ms | 0.61 ms |
| Median warm time, all 149 corpus cases | 0.154 ms | 0.754 ms |
| `using SymbolicLimits` in a fresh process | 0.28–0.50 s | 0.19–0.20 s |
| First call, `limit(x^2 / exp(x), x, Inf)` | 7.3–13.5 s | 2.4–2.5 s |
| First call on the next new expression | 4.3–7.1 s | 1.2–1.3 s |

Median warm times of `SUITE["limit"]` in `benchmark/benchmarks.jl`, measured on one shared
machine:

| Case | Expression | v1.2.3 (ms) | v1.3.0 (ms) |
|:---|:---|---:|---:|
| `reciprocal` | `limit(-1 / x, x, Inf)` | 3.379 | 0.199 |
| `log_ratio` | `limit(-x / log(x), x, Inf)` | 5.022 | 0.439 |
| `exp_nested` | `limit(exp(x + exp(-x)) - exp(x), x, Inf)` | 45.838 | 1.838 |
| `poly_over_exp` | `limit(x^7 / exp(x), x, Inf)` | 10.061 | 0.904 |
| `poly_log` | `limit(x^2 / (x^2 + log(x)), x, Inf)` | 15.092 | 0.919 |
| `neg_inf` | `limit(x * exp(x), x, -Inf)` | 8.914 | 0.855 |

## API Reference

```@docs
limit
```
