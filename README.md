# SymbolicLimits

[![Stable](https://img.shields.io/badge/docs-stable-blue.svg)](https://docs.sciml.ai/SymbolicLimits/stable/)
[![Dev](https://img.shields.io/badge/docs-dev-blue.svg)](https://docs.sciml.ai/SymbolicLimits/dev/)
[![Build Status](https://github.com/SciML/SymbolicLimits.jl/actions/workflows/Tests.yml/badge.svg?branch=main)](https://github.com/SciML/SymbolicLimits.jl/actions/workflows/Tests.yml?query=branch%3Amain)
[![Coverage](https://codecov.io/gh/SciML/SymbolicLimits.jl/branch/main/graph/badge.svg)](https://codecov.io/gh/SciML/SymbolicLimits.jl)
[![PkgEval](https://JuliaCI.github.io/NanosoldierReports/pkgeval_badges/S/SymbolicLimits.svg)](https://JuliaCI.github.io/NanosoldierReports/pkgeval_badges/S/SymbolicLimits.html)
[![Aqua](https://raw.githubusercontent.com/JuliaTesting/Aqua.jl/master/badge.svg)](https://github.com/JuliaTesting/Aqua.jl)

SymbolicLimits computes symbolic limits with the algorithm from Dominik Gruntz's thesis
[*On Computing Limits in a Symbolic Manipulation System*](https://doi.org/10.3929/ethz-a-001631582).
The implementation is adapted from [GruntzLimit.jl](https://github.com/jverzani/GruntzLimit.jl)
by John Verzani (jverzani) and contributors, under the MIT license.

# Limitations of computing symbolic limits

Zero equivalence of log-exp functions is undecidable and reducible to computing symbolic limits. Specifically, to
determine if the expression `x` is zero, compute the limit `limit(ϵ/(x + ϵ), ϵ, 0)`, which is 1 if `x == 0` and 0
if `x != 0`. SymbolicLimits decides exact zeros symbolically and estimates some signs of constants numerically. When
a required zero or sign test cannot be resolved, `limit` throws an error rather than return a value that depends on
it.

# API

The `limit` function is the whole of the public API of this package.

`limit(expr, var, h[, side::Symbol])`

Compute the limit of `expr` as `var` approaches `h`. For a symbolic expression the result is `(limit, assumptions)`.
A plain numeric input is returned unchanged. The returned result is correct if the assumptions all hold. The
assumptions are conditions on free parameters, such as `b != 0` for the limit `a/b` of `sin(a*x)/sin(b*x)` at zero.

`h` is `Inf`, `-Inf`, a finite number, or a symbolic expression that does not contain `var`. `side` indicates the
direction from which `var` approaches `h`. It may be one of `:left`, `:right`, or `:both`. If `side` is `:both` and
the two sides do not align, an `ArgumentError` is thrown. Side defaults to `:both` for finite `h`, `:left` for
`h = Inf`, and `:right` for `h = -Inf`. `limit` throws an `ArgumentError` when no limit exists.

## Symbolic results and numeric conversion

`limit` returns exact, symbolic results. Floating-point inputs (`Float64`, `Float32`, `BigFloat`) are read as exact
rationals, so rational limits come back as exact `Rational` values (`3//2`, not `1.5`), and closed limits can be
symbolic expressions (`(-1//2)*exp(1)`, `log(2)`) rather than plain floating-point numbers.

When the input expression is already a plain number, `limit` returns that number rather than a `(value, assumptions)`
tuple: `limit(1.5, x, Inf)` returns `1.5`.

When the returned `value` is already a real plain number (`Int`, `Rational`, or a floating-point value), convert it
with `Float64(value)` when a `Float64` is required. `float(value)` selects a floating-point type from the input:
`float` of a `Rational{Int}` is a `Float64`, while `float` of a `Rational{BigInt}` is a `BigFloat`.

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit(1.5 * x / (x + 1), x, Inf)
@assert value === 3 // 2
@assert Float64(value) === 1.5
@assert float(value) === 1.5
big_value, _ = limit(big"0.1" * x / (x + 1), x, Inf)
@assert big_value isa Rational{BigInt}
@assert float(big_value) isa BigFloat
@assert Float64(big_value) === 0.1
```

When the returned `value` is complex, `Float64(value)` throws `InexactError`. Convert a double-precision complex
result with `ComplexF64`:

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit((1 + im) * x / (x + 1), x, Inf)
@assert value === 1 + 1im
@assert ComplexF64(value) === 1.0 + 1.0im
```

When `value` is a symbolic expression, calling `Float64(value)` or `float(value)` directly raises a `MethodError`.
Fold closed terms with `SymbolicUtils.evaluate`, unwrap the result with `SymbolicUtils.unwrap_const`, then convert.
Folding uses ordinary floating-point arithmetic, so a closed term can round: `limit(log(1 + exp(x)), x, -40)[1]`
folds to `0.0`, while the value is about `4.24835e-18`. Convert a real folded result to `Float64` and a complex
folded result to `ComplexF64`. The fold-and-unwrap call works for closed results that are rationals, integers,
irrationals, or symbolic terms:

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit(-exp(x) / 2, x, 1)
number = Float64(SymbolicUtils.unwrap_const(SymbolicUtils.evaluate(value)))
@assert number === -exp(1.0) / 2
under_val, _ = limit(log(1 + exp(x)), x, -40)
@assert SymbolicUtils.unwrap_const(SymbolicUtils.evaluate(under_val)) === 0.0
```

For parameterized results, check `conditions` and substitute parameter values with `SymbolicUtils.substitute` before
evaluating, unwrapping and converting.

## Demo

```julia
using Pkg;
pkg"activate --temp";
pkg"add SymbolicLimits";
pkg"add SymbolicUtils" # slow

using SymbolicLimits, SymbolicUtils # slow

@syms x::Real

limit(exp(x+exp(-x))-exp(x), x, Inf)[1] == 1 # slow

# the rest is fast

limit(-1/x, x, Inf)[1]
limit(-x / log(x), x, Inf)[1]
limit(exp(x+exp(-x))-exp(x), x, Inf)[1]
limit(x^7/exp(x), x, Inf)[1]
limit(x^70000/exp(x), x, Inf)[1]
limit(log(log(x*exp(x*exp(x))+1))-exp(exp(log(log(x))+1/x)), x, Inf)[1]
limit(sin(x)/x, x, 0)[1]
```

# Performance

On the 149-case corpus of [PR #79](https://github.com/SciML/SymbolicLimits.jl/pull/79) (rational functions, the examples of Gruntz's thesis, exp/log, trigonometric limits at finite points, oscillatory limits, symbolic parameters and this package's tests), v1.3.0 returns the expected limit for 142 cases, against 60 for v1.2.3, which used a series-based method.

## Warm calls

Minimum of up to 35 `BenchmarkTools` samples per corpus case after its first call, single-threaded, Julia 1.12.7 on an Apple M2 Max. The cases are in [`benchmark/corpus.tsv`](https://github.com/SciML/SymbolicLimits.jl/blob/main/benchmark/corpus.tsv), and [`benchmark/corpus.jl`](https://github.com/SciML/SymbolicLimits.jl/blob/main/benchmark/corpus.jl) measures them for either package. A case that throws counts with the time to its error. GruntzLimit.jl, whose code `limit` adapts, is called with `dir = :both` for two-sided limits at finite points; `limit` also returns the assumption set.

| Warm time over the 149 cases | SymbolicLimits v1.3.0 | GruntzLimit.jl 1.9.1 |
|:---|---:|---:|
| Median | 0.66 ms | 0.68 ms |
| Sum | 939 ms | 1003 ms |

## Compared with v1.2.3

Measured for [PR #79](https://github.com/SciML/SymbolicLimits.jl/pull/79) on Julia 1.12.4. v1.2.3 fails in under 0.2 ms on most of the inputs it does not support, so the all-case median is lower for it.

| Measurement | v1.2.3 | v1.3.0 |
|:---|---:|---:|
| Median warm time, the 60 corpus cases both solve | 23.3 ms | 0.61 ms |
| Median warm time, all 149 corpus cases | 0.154 ms | 0.754 ms |
| `using SymbolicLimits` in a fresh process | 0.28–0.50 s | 0.19–0.20 s |
| First call, `limit(x^2 / exp(x), x, Inf)` | 7.3–13.5 s | 2.4–2.5 s |
| First call on the next new expression | 4.3–7.1 s | 1.2–1.3 s |

Median warm times of `SUITE["limit"]` in `benchmark/benchmarks.jl`, measured on one shared machine:

| Case | Expression | v1.2.3 (ms) | v1.3.0 (ms) |
|:---|:---|---:|---:|
| `reciprocal` | `limit(-1 / x, x, Inf)` | 3.379 | 0.199 |
| `log_ratio` | `limit(-x / log(x), x, Inf)` | 5.022 | 0.439 |
| `exp_nested` | `limit(exp(x + exp(-x)) - exp(x), x, Inf)` | 45.838 | 1.838 |
| `poly_over_exp` | `limit(x^7 / exp(x), x, Inf)` | 10.061 | 0.904 |
| `poly_log` | `limit(x^2 / (x^2 + log(x)), x, Inf)` | 15.092 | 0.919 |
| `neg_inf` | `limit(x * exp(x), x, -Inf)` | 8.914 | 0.855 |
