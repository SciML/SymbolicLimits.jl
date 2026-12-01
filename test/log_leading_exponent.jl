using SymbolicLimits, SymbolicUtils
using Test

@syms u::Real

# lim_{u→0+} log(u) = -∞
@test limit(log(u), u, 0, :right)[1] === -Inf

# lim_{u→∞} log(1/u) = lim_{u→∞} (-log(u)) = -∞
@test limit(log(1 / u), u, Inf)[1] === -Inf

# lim_{u→0+} 1/log(u) = 1/(-∞) = 0
@test limit(1 / log(u), u, 0, :right)[1] == 0

# lim_{u→∞} log(1 + 1/u) = log(1) = 0
@test limit(log(1 + 1 / u), u, Inf)[1] == 0

# (u + 1)^2 - u^2 - 2u is identically 1, so this is log(1) = 0; it must not hang
@test limit(log((u + 1)^2 - u^2 - 2u), u, Inf)[1] == 0
