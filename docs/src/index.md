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

## Supported expressions

Expressions may combine rational operations, powers with any real exponent, `exp`,
`log`, trigonometric and hyperbolic functions and their inverses, `abs`, `sign`, `erf`
and related special functions. The limit point is `Inf`, `-Inf`, a finite number, or a
symbolic expression that does not contain the limit variable. The limit variable and the
other symbols are treated as real. Fractional powers and logarithms use the principal
complex branch, so the left-hand limit of `sqrt(x)` at zero is zero.

## Assumptions

`limit` returns `(value, assumptions)`. The returned result is correct if the assumptions
all hold. The assumptions are conditions on the free parameters that exclude
exceptional values:

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real b::Real;

julia> limit(sin(a * x) / sin(b * x), x, 0)
(a / b, Set(Any[b != 0]))
```

When the limit depends on the sign of a parameter, as for `a * x` at `Inf`, `limit`
throws an error that lists the cases. Substitute a value or an expression of known sign
for the parameter to compute one of them.

Zero equivalence of exp-log expressions is undecidable. Exact zeros are decided
symbolically, and some signs of constants are estimated numerically. When a required
zero or sign test cannot be resolved, `limit` throws an error instead of returning a
value that depends on it. When the limit does not exist, `limit` throws an
`ArgumentError`.

## API Reference

```@docs
limit
```
