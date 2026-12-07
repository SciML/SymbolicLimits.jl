using SymbolicLimits
using SymbolicUtils: @syms, term
using Test

@syms x::Real a::Real
E(n) = term(exp, n; type = Real)
L(z) = term(log, z; type = Real)

# https://github.com/SciML/SymbolicLimits.jl/issues/83
# Since log(1 + e^3) - 3 == log(1 + e^-3), `c` equals
# -log1p(e^-200 / (1 + e^-3)), which is negative (about -1.32e-87). Evaluated term by term
# in Float64 it is about +9.7e-17.
l1 = L(1 + E(3))
l2 = L(1 + E(-3) + E(-200))
c = l1 - l2 - 3
c_value = -log1p(exp(-200) / (1 + exp(-3)))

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
end

@testset "Cancellation across series terms" begin
    @test limit(x * l1 - x * l2 - 3x, x, Inf)[1] == -Inf
    @test limit(l1 * log(x) - l2 * log(x) - 3 * log(x), x, Inf)[1] == -Inf
    # The constant term of each series is `c` or `exp(c) - 1`, both negative.
    @test limit(x * (log(1 + E(3) + 1 / x) - l2 - 3), x, Inf)[1] == -Inf
    @test limit(x * (exp(c + 1 / x) - 1), x, Inf)[1] == -Inf
    # log(1 + e^-200) is positive although 1 + e^-200 rounds to 1.
    @test limit(x * L(1 + E(-200)), x, Inf)[1] == Inf
end

@testset "Finite limits" begin
    @test limit(c + 1 / x, x, Inf)[1] ≈ c_value
    @test limit(c + x, x, 0)[1] ≈ c_value
    @test limit(log(1 + c + 1 / x), x, Inf)[1] ≈ log1p(c_value)
    # Constants next to other symbols are not rounded one by one.
    @test isequal(limit(a * c + 1 / x, x, Inf)[1], a * c)
end

@testset "Floats that stand for fractions" begin
    @test limit(x * (l1 - l2 - 3.0), x, Inf)[1] == -Inf
    # `c / 2` and `c / 10` written with floats.
    @test limit(x * (0.5 * l1 - 0.5 * l2 - 1.5), x, Inf)[1] == -Inf
    @test limit(x * (0.1 * l1 - 0.1 * l2 - 0.3), x, Inf)[1] == -Inf
    # The series of these has a coefficient 1/3, which must not be rounded next to `c`.
    @test limit(c * x^2 * log(1 + 1 / (3x)), x, Inf)[1] == -Inf
    @test limit(c * x * (exp(1 / (3x)) - 1), x, Inf)[1] ≈ c_value / 3
    @test limit(c * x * (x + 1) / (3x), x, Inf)[1] == -Inf
    d = L(1 + E(3.0)) - L(1 + E(-3.0) + E(-200.0)) - 3
    @test limit(x * d, x, Inf)[1] == -Inf
end

@testset "Exact zeros" begin
    @test limit(x * (E(3) * E(-3) - 1), x, Inf)[1] == 0
    @test limit(x * (E(1)^2 - E(2)), x, Inf)[1] == 0
    @test limit(x * (log(2 + 1 / x) - L(2)), x, Inf)[1] == 0.5
    # `log(2)`, `exp(1)` and `ℯ` are rounded by Julia or SymbolicUtils before `limit` sees them.
    @test limit((log(x) - log(2)) / (x - 2), x, 2)[1] == 0.5
    @test limit((exp(x) - exp(1)) / (x - 1), x, 1)[1] ≈ ℯ
    @test limit((exp(x) - ℯ) / (x - 1), x, 1)[1] ≈ ℯ
end

@testset "Undetermined signs throw" begin
    # Positive, but not distinguishable from zero at the largest precision used.
    @test_throws "Cannot determine the sign" limit(x * L(1 + E(-100_000)), x, Inf)
    # Zero, but not provably so by the rules used here.
    @test_throws "Cannot determine the sign" limit(x * (L(6) - L(2) - L(3)), x, Inf)
    @test_throws "Cannot determine the sign" limit((L(6) - L(2) - L(3)) / x, x, 0, :right)
    # `log(2)` minus a float next to it: the difference is within the float's uncertainty.
    @test_throws "Cannot determine the sign" limit(x * (L(2) - nextfloat(log(2))), x, Inf)
    @test_throws DomainError limit(x * L(L(1 // 2)), x, Inf)
end

@testset "Uncertain floats decide signs only beyond their rounding error" begin
    # Positive although `1 + exp(-40)` rounds to 1.
    @test limit(x * (L(1 + E(-40)) - 1.0e-30), x, Inf)[1] == Inf
    @test limit(x * (L(2) - 0.7), x, Inf)[1] == -Inf
end
