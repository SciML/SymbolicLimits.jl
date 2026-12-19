using SymbolicLimits, SymbolicUtils, Test
using SymbolicUtils: term

@syms x::Real
E(n) = term(exp, n; type = Real)
L(z) = term(log, z; type = Real)

# Since log(1 + e^3) - 3 == log(1 + e^-3), `c` equals -log1p(e^-200 / (1 + e^-3)), about
# -1.32e-87. Summed term by term in Float64 it rounds to about +9.7e-17.
l1 = L(1 + E(3))
l2 = L(1 + E(-3) + E(-200))
c = l1 - l2 - 3

@testset "Sign of a cancelling constant" begin
    @test limit(x * c, x, Inf)[1] == -Inf
    @test limit(-x * c, x, Inf)[1] == Inf
    @test limit(x * c, x, -Inf)[1] == Inf
    @test limit(c / x, x, 0, :right)[1] == -Inf
    @test limit(c / x, x, 0, :left)[1] == Inf
    @test limit(x / c, x, Inf)[1] == -Inf
    @test limit(c * exp(x), x, Inf)[1] == -Inf
    @test limit(c * log(x), x, Inf)[1] == -Inf
    @test limit(c * x^2 - x, x, Inf)[1] == -Inf
    @test limit(exp(c * x), x, Inf)[1] == 0
    @test limit(exp(-c * x), x, Inf)[1] == Inf
end

@testset "Cancellation across series terms" begin
    @test limit(x * l1 - x * l2 - 3x, x, Inf)[1] == -Inf
    @test limit(l1 * log(x) - l2 * log(x) - 3 * log(x), x, Inf)[1] == -Inf
    @test limit(x * (log(1 + E(3) + 1 / x) - l2 - 3), x, Inf)[1] == -Inf
    @test limit(x * (exp(c + 1 / x) - 1), x, Inf)[1] == -Inf
    @test limit(c * x^2 * log(1 + 1 / (3x)), x, Inf)[1] == -Inf
    # log(1 + e^-200) is positive although 1 + e^-200 rounds to 1.
    @test limit(x * L(1 + E(-200)), x, Inf)[1] == Inf
end

@testset "Floats are read as exact rationals" begin
    @test limit(x * (l1 - l2 - 3.0), x, Inf)[1] == -Inf
    @test limit(x * (0.5 * l1 - 0.5 * l2 - 1.5), x, Inf)[1] == -Inf
    # 0.1 is above 1/10 and 0.3 below 3/10, by more than |c| / 10.
    @test limit(x * (0.1 * l1 - 0.1 * l2 - 0.3), x, Inf)[1] == Inf
    # The Float64 nearest log(2) is below it, its successor above it.
    @test limit(x * (L(2) - log(2)), x, Inf)[1] == Inf
    @test limit(x * (L(2) - nextfloat(log(2))), x, Inf)[1] == -Inf
end

@testset "Exact zeros" begin
    @test limit(x * (E(3) * E(-3) - 1), x, Inf)[1] == 0
    @test limit(x * (L(4) - 2L(2)), x, Inf)[1] == 0
    @test limit(x * (L(4 // 9) - 2L(2 // 3)), x, Inf)[1] == 0
    @test limit(x * (L(6) - L(2) - L(3)), x, Inf)[1] == 0
    @test limit(x * (L(big(3)^42 + 1) - 42L(3)), x, Inf)[1] == Inf
end
