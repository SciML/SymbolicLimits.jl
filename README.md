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

## Symbolic results and numeric conversion

`limit` returns exact, symbolic results. Floating-point inputs (`Float64`, `Float32`, `BigFloat`) are read as exact
rationals, so rational limits come back as exact `Rational` values (`3//2`, not `1.5`), and closed limits can be
symbolic expressions (`(-1//2)*exp(1)`, `log(2)`) rather than plain floating-point numbers.

When the returned `value` is already a plain number (`Int`, `Rational`, or `Float64`), convert it with `Float64(value)`
or `float(value)`:

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit(1.5 * x / (x + 1), x, Inf)
@assert value === 3 // 2
@assert Float64(value) === 1.5
@assert float(value) === 1.5
```

When `value` is a symbolic expression, calling `Float64(value)` or `float(value)` directly raises a `MethodError`.
Evaluate and unwrap closed terms first with `SymbolicUtils.unwrap_const(SymbolicUtils.substitute(value, Dict(); fold = Val(true)))`,
then convert to `Float64`. That single call works uniformly for all closed results (rationals, integers, irrationals,
and symbolic terms):

```julia
using SymbolicLimits, SymbolicUtils
@syms x::Real
value, conditions = limit(-exp(x) / 2, x, 1)
number = Float64(SymbolicUtils.unwrap_const(SymbolicUtils.substitute(value, Dict(); fold = Val(true))))
@assert number === -exp(1.0) / 2
```

For parameterized results, check `conditions` and substitute parameter values through the `Dict` passed to
`SymbolicUtils.substitute` before unwrapping and converting to `Float64`.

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
