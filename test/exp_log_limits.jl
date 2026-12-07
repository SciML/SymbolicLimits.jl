using SymbolicLimits, SymbolicUtils
using TermInterface: arguments, iscall, operation
using Test

@syms u::Real a::Real b::Real y::Real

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

@test limit(exp(log(u)) / u, u, 0, :right)[1] == 1
@test limit(exp(log(-u)) / u, u, 0, :left)[1] == -1
@test limit(u * exp(-log(u)), u, 0, :right)[1] == 1
@test limit((exp(log(u)) - u) / u^2, u, 0, :right)[1] == 0
@test limit((exp(log(u) + u) - u - u^2) / u^3, u, 0, :right)[1] == 0.5
@test limit((exp(2 * log(u) + u) - u^2 - u^3) / u^4, u, 0, :right)[1] == 0.5
@test limit((exp(-log(u) + u) - 1 / u - 1) / u, u, 0, :right)[1] == 0.5
@test limit(exp((log(u) + log(1 / u)) / y), u, 0, :right)[1] == 1
@test limit(exp((log(u) + log(1 / u))^2), u, 0, :right)[1] == 1

@test limit(((1 // 10) * exp(u) + (2 // 10) * exp(2 * u) - 3 // 10) / u, u, 0, :right)[1] ==
    0.5
@test limit(((1 // 3) * exp(u) + (1 // 6) * exp(2 * u) - 1 // 2) / u, u, 0, :right)[1] ≈ 2 / 3
@test limit(((1 // 10) * exp(u) + (2 // 10) * exp(2 * u) - 3 // 10) / u, u, 0)[1] == 0.5
@test limit(exp(exp(-u)), u, Inf)[1] === 1

@test limit((exp((1 + a) * (1 + b) - 1 - a - b - a * b + u) - 1 - u) / u^2, u, 0)[1] == 0.5
@test limit((exp(2 * (log(u + u^2) + 1) - log(u + u^2) - 2) - u) / u^2, u, 0, :right)[1] == 1
@test limit((exp((a + 1) * log(u + u^2) - a * log(u + u^2)) - u) / u^2, u, 0, :right)[1] == 1

@test limit((exp(u^21) - 1) / u^21, u, 0)[1] == 1
@test limit((exp(u^25) - 1) / u^25, u, 0)[1] == 1

@testset "Common exponential scale" begin
    function wide_value(expr)
        return iscall(expr) ? operation(expr)(map(wide_value, arguments(expr))...) :
            BigFloat(SymbolicUtils.unwrap_const(expr))
    end

    for expr in (
            exp(log(u) + 710) / exp(log(u) + 711),
            exp(log(u) - 746) / exp(log(u) - 745),
            exp(log(u) + 710 + u) / exp(log(u) + 711),
        )
        @testset "$expr" begin
            numeric = wide_value(limit(expr, u, 0, :right)[1])
            @test isfinite(numeric) && isapprox(numeric, exp(-1); rtol = 8 * eps(Float64))
        end
    end

    @testset "Exponential ratio with canceling logarithms" begin
        ratio = exp(log(u) + 710 + u) / exp(log(u) + 711)
        value, assumptions = limit(ratio + (log(u) + log(1 / u)), u, 0, :right)
        numeric = wide_value(value)
        @test isfinite(numeric) && isapprox(numeric, exp(BigFloat(-1)); rtol = 8 * eps(Float64))
        @test false ∉ assumptions
    end
end

@testset "Identically zero terms in a sum" begin
    ratio = exp(log(u) + 1 + u) / exp(log(u) + 2)
    cancel = log(u) + log(1 / u)
    @test limit((ratio * cancel + ratio^2 * cancel) / u^2, u, 0, :right)[1] == 0
    @test limit((u * (exp(log(u)) - u) + u^3) / u^3, u, 0, :right)[1] == 1
end

@testset "Basis substitution requires a logarithm of the basis" begin
    @syms ω::Real x::Real
    h = -x
    for (expr, order, substituted) in ((log(a) + ω, 0, false), (log(ω) + x, Inf, true))
        assumptions = SymbolicLimits.LimitAssumptions()
        @test SymbolicLimits.get_leading_exponent(expr, ω, h, assumptions) == order
        residual = SymbolicUtils.substitute(expr, Dict(ω => exp(h)))
        @test any(key -> isequal(key, residual), keys(assumptions.zero_cache)) == substituted
    end
end

@testset "Underflowing exponential ratio with canceling logarithms" begin
    ratio = exp(log(u) - 746) / exp(log(u) - 745)
    # The value is exp(-1). Without common-scale cancellation, factorial overflow ends the search.
    @test_throws OverflowError limit(ratio + (log(u) + log(1 / u)), u, 0, :right)
end
