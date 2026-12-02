```@meta
CurrentModule = SymbolicLimits
```

# Opt-in Gruntz backend

Pass `gruntz = true` to [`limit`](@ref) to use the bundled backend. It implements
the algorithm from Dominik Gruntz's thesis
[*On Computing Limits in a Symbolic Manipulation System*](https://doi.org/10.3929/ethz-a-001631582).
The implementation is adapted from [GruntzLimit.jl](https://github.com/jverzani/GruntzLimit.jl)
by jverzani and contributors and retains their MIT license.

```jldoctest
julia> using SymbolicLimits, SymbolicUtils

julia> @syms x::Real a::Real;

julia> limit(sin(x) / x, x, 0; gruntz = true)[1]
1

julia> limit((x^2 - 1) / (x - 1), x, 1; gruntz = true)[1]
2

julia> limit((sin(x) - sin(a)) / (x - a), x, a; gruntz = true)[1]
cos(a)
```

The backend supports trigonometric functions, functions such as `erf`, roots,
non-integer powers, and finite symbolic points. The limit variable and symbolic
parameters are treated as real. The backend uses principal complex
branches for fractional powers and some other operations. For example, the
left-hand limit of `sqrt(x)` at zero is zero under this convention.

A successful Gruntz call returns `(value, Set{Any}())`. Values involving free
parameters can be generic. For example, a result containing `a / b` requires
`b ≠ 0`. Substitute any exceptional parameter values into the input before
taking the limit. The bundled implementation decides exact zeros symbolically
and uses numerical estimates for some signs. If a required sign or zero test
remains unresolved, `limit` falls back to the existing algorithm.

When Gruntz determines that the limit does not exist, `limit` throws an
`ArgumentError`. When the backend encounters an unsupported operation or
otherwise cannot compute a result, `limit` uses the existing algorithm. Calls
without `gruntz = true` use the existing algorithm directly.
