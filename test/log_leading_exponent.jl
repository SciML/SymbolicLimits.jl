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

# Leading term of log(1 + u^-k) sits at order k for arbitrarily large k
@test limit(log(1 + 1 / u^2000), u, Inf)[1] == 0
@test limit(u^2000 * log(1 + 1 / u^2000), u, Inf)[1] == 1
@test limit(u^70000 * log(1 + 1 / u^70000), u, Inf)[1] == 1
@test limit(log(1 + u^2000) / u^2000, u, 0, :right)[1] == 1

let n = 1002
    @test limit(u^n * log(exp(1 / u^n) + 1 / u^(n + 1)), u, Inf)[1] == 1
end

# An identically zero part (leading exponent Inf) inside sums, products and quotients
let L = log((u + 1)^2 - u^2 - 2u)
    @test limit(1 + L, u, Inf)[1] == 1
    @test limit(1 + L / u, u, Inf)[1] == 1
    @test limit(1 / u + L, u, Inf)[1] == 0
    @test limit(1 + u * L, u, Inf)[1] == 1
    @test limit(1 / (1 + L), u, Inf)[1] == 1
    @test limit(log(1 + L), u, Inf)[1] == 0
end
@test limit(1 + ((u + 1)^2 - u^2 - 2u - 1) * exp(-u), u, Inf)[1] == 1
