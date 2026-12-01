using SymbolicLimits, SymbolicUtils
using Test

@syms u::Real

# exp(log(u)) == u for u > 0, so the right-hand limit at 0 is 0 (#62)
@test limit(exp(log(u)), u, 0, :right)[1] == 0

# exp(log(u) + 1) == exp(1) * u → 0
@test limit(exp(log(u) + 1), u, 0, :right)[1] == 0

# exp(2 * log(u)) == u^2 → 0
@test limit(exp(2 * log(u)), u, 0, :right)[1] == 0

# exp(-log(u)) == 1 / u → ∞
@test limit(exp(-log(u)), u, 0, :right)[1] == Inf

# exp(log(u)) == u → ∞ at ∞
@test limit(exp(log(u)), u, Inf)[1] == Inf
