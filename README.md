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
