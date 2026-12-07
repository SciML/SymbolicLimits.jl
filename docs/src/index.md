```@meta
CurrentModule = SymbolicLimits
```

# SymbolicLimits.jl

SymbolicLimits.jl is a Julia package for computing symbolic limits using the Gruntz algorithm. It provides robust limit computation for complex symbolic expressions involving exponentials, logarithms, and algebraic operations.

## Overview

Computing symbolic limits is a fundamental operation in symbolic mathematics, but it's also computationally challenging. Zero equivalence of log-exp functions is undecidable and reducible to computing symbolic limits. SymbolicLimits.jl implements the Gruntz algorithm to handle this complexity by using a heuristic zero-equivalence detector and tracking all assumptions made during computation.

## Key Features

- **Robust Limit Computation**: Handles complex expressions involving exponentials and logarithms
- **Assumption Tracking**: Returns both the limit result and the assumptions required for correctness
- **Gruntz Algorithm**: Implements the state-of-the-art algorithm for symbolic limits
- **Direction Support**: Supports left-sided, right-sided, and two-sided limits

## Quick Start

```julia
using SymbolicLimits, SymbolicUtils

@syms x::Real

# Basic limits
limit(exp(x+exp(-x))-exp(x), x, Inf)
limit(-1/x, x, Inf)
limit(-x / log(x), x, Inf)
```

## Limitations and Assumptions

Since zero equivalence is undecidable, SymbolicLimits uses heuristics and tracks assumptions. The returned result is correct if all tracked assumptions hold. In practice, the heuristics are reliable for most mathematical expressions encountered in typical use cases.

## Algorithm Background

The package implements the Gruntz algorithm (1996), which handles limits by:

1. Finding most rapidly varying subexpressions (MRV sets)
2. Rewriting expressions in terms of distinguished subexpressions
3. Computing series expansions around the most varying terms
4. Extracting leading coefficients and exponents

## Bundled Gruntz backend

`limit(expr, var, h[, side]; gruntz = true)` uses a bundled implementation of Gruntz's
algorithm adapted from [GruntzLimit.jl](https://github.com/jverzani/GruntzLimit.jl) by
John Verzani (jverzani) and contributors, which keeps their MIT license. The default
algorithm is used unless `gruntz = true` is passed, and the backend does not fall back to it.

The backend returns exact symbolic values. Where the default algorithm returns a
`Float64`, the backend can return a symbolic constant, such as `log(2)`:

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real;

julia> limit(log(x), x, 2, :left)
(0.6931471805599453, Set(Any[true]))

julia> limit(log(x), x, 2, :left; gruntz = true)
(log(2), Set{Any}())

julia> limit(sin(x) / x, x, 0; gruntz = true)[1]
1

julia> limit((x^2 - 1) / (x - 1), x, 1; gruntz = true)[1]
2

julia> limit((sin(x) - sin(a)) / (x - a), x, a; gruntz = true)[1]
cos(a)
```

### Supported expressions

Expressions may combine rational operations, powers with any real exponent, `exp`,
`log`, trigonometric and hyperbolic functions and their inverses, `abs`, `sign`, `erf`
and related special functions. The limit point is an infinity (including `1//0` and
`-1//0`), a finite number, or a symbolic expression that does not contain the limit
variable. The limit variable and the other symbols are treated as real. A real logarithm
requires an eventually positive argument, and a real non-integer power requires an
eventually nonnegative base, with a positive base required for a negative exponent. For
example, `sqrt(x)` has a right-hand limit of zero at zero and raises `DomainError` from
the left. Real inverse functions also require their arguments to stay in their domains
along the approach. For example, `asin` and `acos` accept arguments in `[-1, 1]`, `atanh`
requires `-1 < x < 1`, and `acosh` requires `x >= 1`. A limit point itself can lie on a
domain boundary, as in the approach of `atanh(x)` to `Inf` when `x` tends to 1 from the
left. Domain checks apply to operations present in the input expression. To preserve a
nested operation that would be simplified during construction, use `SymbolicUtils.term`,
as in `term(^, term(^, a + x, 1//2), 2)`. When the sign of a domain argument cannot be
certified along the approach, for example because it oscillates, `limit` throws an
`ErrorException`.

### Assumptions

With `gruntz = true`, the assumptions are conditions on the free parameters that can
restrict both the value and the real domain of the input along the requested approach.
The returned result is correct if they all hold:

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real b::Real;

julia> limit(sin(a * x) / sin(b * x), x, 0; gruntz = true)
(a / b, Set(Any[b != 0]))

julia> limit(a * x, x, Inf; gruntz = true)
(copysign(Inf, sign(a)), Set(Any[a != 0]))

julia> limit(exp(log(a + x)), x, 0, :right; gruntz = true)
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

julia> limit(exp(a * x) / exp(x), x, Inf; gruntz = true)
ERROR: Cannot compute the limit: it depends on the parameters as follows
LimitCases with 3 cases:
  a < 1  =>  0
  a == 1  =>  1
  a > 1  =>  Inf
[...]
```

The backend decides exact zeros symbolically and certifies signs of constants with
outward-rounded enclosures. When a required zero or sign test cannot be
resolved, `limit` throws an error instead of returning a value that depends on it.
When the limit does not exist, `limit` throws an `ArgumentError`.

## API Reference

```@docs
limit
```
