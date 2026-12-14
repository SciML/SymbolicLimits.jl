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

## Benchmarks

Snapshot from [PR #79](https://github.com/SciML/SymbolicLimits.jl/pull/79) (`v1.3.0`),
comparing the Gruntz algorithm against the `v1.2.3` series-based engine on Julia 1.12.4
using `BenchmarkTools`.

### 149-case evaluation corpus

Measured with `BenchmarkTools.@belapsed` per case across 149 cases (rational functions,
Gruntz thesis examples, exp/log, trigonometric limits at finite points, oscillatory limits,
symbolic parameters, and the package test suite) against `main` (`e418eca`; Gruntz solves
142/149 vs. 60/149 for `e418eca`):

| Comparison | Median ratio (new / old) | Summed ratio (new / old) | Median ms (old → new) |
|:---|---:|---:|---:|
| 60 cases both solve | 0.023 | 0.0097 | 23.3 → 0.61 |
| All 149 cases | 2.19 | 0.025 | 0.154 → 0.754 |

The all-case median is higher because `e418eca` fails in under 0.2 ms on the 84 inputs it
does not support. In fresh Julia 1.12.4 processes (three runs each), `using SymbolicLimits`
takes `0.19–0.20 s` (vs. `0.28–0.50 s`), the first `limit(x^2 / exp(x), x, Inf)` call takes
`2.4–2.5 s` (vs. `7.3–13.5 s`), and the next new expression takes `1.2–1.3 s` (vs.
`4.3–7.1 s`).

### `benchmark/benchmarks.jl` suite

Median per-case wall time from `tune!` / `run` of `SUITE["limit"]` in
`benchmark/benchmarks.jl` on Julia 1.12 (comparing `origin/main` at `56164a6` against
PR #79 on the same shared machine; absolute times vary with hardware and load):

| Case | Expression | Old median (ms) | Gruntz median (ms) | Speedup |
|:---|:---|---:|---:|---:|
| `reciprocal` | `limit(-1 / x, x, Inf)` | 3.379 | 0.199 | ~17× |
| `log_ratio` | `limit(-x / log(x), x, Inf)` | 5.022 | 0.439 | ~11× |
| `exp_nested` | `limit(exp(x + exp(-x)) - exp(x), x, Inf)` | 45.838 | 1.838 | ~25× |
| `poly_over_exp` | `limit(x^7 / exp(x), x, Inf)` | 10.061 | 0.904 | ~11× |
| `poly_log` | `limit(x^2 / (x^2 + log(x)), x, Inf)` | 15.092 | 0.919 | ~16× |
| `neg_inf` | `limit(x * exp(x), x, -Inf)` | 8.914 | 0.855 | ~10× |

## API Reference

```@docs
limit
```
