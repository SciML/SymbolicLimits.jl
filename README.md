# SymbolicLimits

[![Stable](https://img.shields.io/badge/docs-stable-blue.svg)](https://docs.sciml.ai/SymbolicLimits/stable/)
[![Dev](https://img.shields.io/badge/docs-dev-blue.svg)](https://docs.sciml.ai/SymbolicLimits/dev/)
[![Build Status](https://github.com/SciML/SymbolicLimits.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/SciML/SymbolicLimits.jl/actions/workflows/CI.yml?query=branch%3Amain)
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

Compute the limit of `expr` as `var` approaches `h` and return `(limit, assumptions)`. The returned result is correct
if the assumptions all hold. The assumptions are conditions on free parameters, such as `b != 0` for the limit `a/b`
of `sin(a*x)/sin(b*x)` at zero.

`h` is `Inf`, `-Inf`, a finite number, or a symbolic expression that does not contain `var`. `side` indicates the
direction from which `var` approaches `h`. It may be one of `:left`, `:right`, or `:both`. If `side` is `:both` and
the two sides do not align, an `ArgumentError` is thrown. Side defaults to `:both` for finite `h`, `:left` for
`h = Inf`, and `:right` for `h = -Inf`. `limit` throws an `ArgumentError` when no limit exists.

## Breaking change for numeric callers

Gruntz is now the sole algorithm. Some limits that returned a `Float64` in v1.2.3
now return an exact symbolic term. For example, `limit(log(x), x, 2, :left)`
returns `(log(2), Set{Any}())`. Evaluate closed terms before numeric conversion.

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit(log(x), x, 2, :left)
number = SymbolicUtils.unwrap_const(SymbolicUtils.substitute(value, Dict(); fold = Val(true)))
@assert number === log(2.0)
```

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

# Benchmarks

Snapshot from [PR #79](https://github.com/SciML/SymbolicLimits.jl/pull/79) (`v1.3.0`), comparing the Gruntz algorithm against the `v1.2.3` series-based engine on Julia 1.12.4 using `BenchmarkTools`.

## 149-case evaluation corpus

Measured with `BenchmarkTools.@belapsed` per case across 149 cases (rational functions, Gruntz thesis examples, exp/log, trigonometric limits at finite points, oscillatory limits, symbolic parameters, and the package test suite) against `main` (`e418eca`; Gruntz solves 142/149 vs. 60/149 for `e418eca`):

| Comparison | Median ratio (new / old) | Summed ratio (new / old) | Median ms (old → new) |
|:---|---:|---:|---:|
| 60 cases both solve | 0.023 | 0.0097 | 23.3 → 0.61 |
| All 149 cases | 2.19 | 0.025 | 0.154 → 0.754 |

The all-case median is higher because `e418eca` fails in under 0.2 ms on the 84 inputs it does not support. In fresh Julia 1.12.4 processes (three runs each), `using SymbolicLimits` drops from `0.28–0.50 s` to `0.19–0.20 s`, the first `limit(x^2 / exp(x), x, Inf)` call drops from `7.3–13.5 s` to `2.4–2.5 s`, and the next new expression drops from `4.3–7.1 s` to `1.2–1.3 s`.

## `benchmark/benchmarks.jl` suite

Median per-case wall time from `tune!` / `run` of `SUITE["limit"]` in `benchmark/benchmarks.jl` on Julia 1.12 (comparing `origin/main` at `56164a6` against PR #79 on the same shared machine; absolute times vary with hardware and load):

| Case | Expression | Old median (ms) | Gruntz median (ms) | Speedup |
|:---|:---|---:|---:|---:|
| `reciprocal` | `limit(-1 / x, x, Inf)` | 3.379 | 0.199 | ~17× |
| `log_ratio` | `limit(-x / log(x), x, Inf)` | 5.022 | 0.439 | ~11× |
| `exp_nested` | `limit(exp(x + exp(-x)) - exp(x), x, Inf)` | 45.838 | 1.838 | ~25× |
| `poly_over_exp` | `limit(x^7 / exp(x), x, Inf)` | 10.061 | 0.904 | ~11× |
| `poly_log` | `limit(x^2 / (x^2 + log(x)), x, Inf)` | 15.092 | 0.919 | ~16× |
| `neg_inf` | `limit(x * exp(x), x, -Inf)` | 8.914 | 0.855 | ~10× |
