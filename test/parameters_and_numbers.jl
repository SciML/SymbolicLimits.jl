using SymbolicLimits: SymbolicLimits
using SymbolicUtils
using SymbolicUtils: term
using Test

limit(args...) = SymbolicLimits.limit(args...; gruntz = true)

@syms x::Real a::Real b::Real
conditions(assumptions) = sort!(string.(collect(assumptions)))

@testset "Parameters and assumptions" begin
    @test isequal(limit(x + a, x, 0), (a, Set{Any}()))
    @test limit(a / x, x, Inf) == (0, Set{Any}())
    @test limit(a * exp(-x), x, Inf) == (0, Set{Any}())
    @test limit(x^a / exp(x), x, Inf) == (0, Set{Any}())
    @test limit(x * exp(-a), x, Inf) == (Inf, Set{Any}())

    value, assumptions = limit(sin(a * x) / sin(b * x), x, 0)
    @test isequal(value, a / b)
    @test conditions(assumptions) == ["b != 0"]

    value, assumptions = limit(exp(x) / (a * exp(x) + 1), x, Inf)
    @test isequal(value, 1 / a)
    @test conditions(assumptions) == ["a != 0"]

    value, assumptions = limit((a^x - b^x) / x, x, 0)
    @test isequal(value, log(a) - log(b))
    @test conditions(assumptions) == ["a > 0", "b > 0"]

    for (expr, d) in ((a * x, a), (-a * x, -a), (a * x^2 + x, a))
        value, assumptions = limit(expr, x, Inf)
        @test isequal(value, copysign(Inf, sign(d)))
        @test conditions(assumptions) == ["a != 0"]
    end
    @test_throws r"depends on the parameters" limit(exp(a * x) / exp(x), x, Inf)

    independent = exp(log((a + b)^3))
    @test isequal(limit(independent, x, Inf), (independent, Set{Any}()))
    @test isequal(limit(sqrt(a - b), x, 0, :left), (sqrt(a - b), Set{Any}()))
    @test limit(x^2 / x^2, x, 0)[1] === 1
end

@testset "Exact, BigFloat and Float32 numbers" begin
    @test limit((1 // 3) * x / (x + 2), x, Inf)[1] == 1 // 3
    @test limit(sqrt(2) * x / x, x, Inf)[1] == sqrt(2)
    @test limit(big"1.5" * x / (x + 1), x, Inf)[1] == 1.5
    @test limit(1.5f0 * x / (x + 1), x, Inf)[1] == 1.5
    @test limit(x^2, x, 1.5f0)[1] == 2.25
    @test limit(x^2, x, big"1.5")[1] == 2.25
    @test limit(x^2 + 1, x, 0.5)[1] == 1.25
    @test limit(1 / x, x, big(Inf))[1] == 0
    @test limit(exp(-x), x, Inf32)[1] == 0
    @test limit(exp(x), x, -Inf32)[1] == 0
end

@testset "Typed limit variables" begin
    @syms xf::Float64 xb::BigFloat q::Float64 y::Float64
    @test limit(xf^2, xf, 0, :right)[1] == 0     # issue 90
    @test limit(xb^2, xb, Inf, :left)[1] == Inf  # issue 93
    @test limit(q * x, x, 0, :both)[1] == 0      # issue 94
    @test limit(2.0 * y, y, Inf)[1] == Inf       # issue 95
end

@testset "Reported wrong answers and failures" begin
    @syms u::Real
    @test limit(exp(log(u)), u, 0, :right)[1] == 0  # issue 62
    # issue 67
    @test limit((x^2 - 1) / (x - 1), x, 1)[1] == 2
    @test limit((x^3 - 8) / (x^2 - 4), x, 2)[1] == 3
    @test limit((x^2 - 4) / (x^2 - 5x + 6), x, 2)[1] == -4
    @test limit((x^4 - 1) / (x - 1), x, 1)[1] == 4
    # issue 68: Gruntz §8.18
    f = (
        exp(exp(-x / (1 + exp(-x)))) * exp(-x / (1 + exp(-x / (1 + exp(-x))))) *
            exp(exp(-x + exp(-x / (1 + exp(-x)))))
    ) / exp(-x / (1 + exp(-x)))^2 - exp(x) + x
    @test limit(f, x, Inf)[1] == 2
    # issue 73
    @test limit((exp(x + x^2) - 1 - x - 3x^2 / 2) / x^3, x, 0)[1] == 7 // 6
    @test limit((log(1 + x + x^2) - x - x^2 / 2) / x^3, x, 0)[1] == -2 // 3
    @test limit((1 / (1 + x + x^2) - 1 + x) / x^3, x, 0)[1] == 1
    @test limit(exp(log(u) / 2), u, 0, :right)[1] == 0    # issue 75
    @test limit(exp(log(u^2)), u, 0, :right)[1] == 0      # issue 76
    @test limit(exp(2.0 * log(u)), u, 0, :right)[1] == 0  # issue 77
    # issues 80 and 87: no heuristic assumptions without parameters
    @test limit((x + 1) * (x + 2) - x^2 - 3x - 2, x, Inf) == (0, Set{Any}())
    @test isequal(limit(x + a, x, 0), (a, Set{Any}()))
    # issue 88
    @test limit(exp(log(((1 + u)^2 - 1) / u)), u, 0, :right)[1] == 2
    @test limit(exp(log(1 / (1 + u)^2)), u, Inf)[1] == 0
    @test limit(1 + exp(log(u^2)), u, 0, :right)[1] == 1
    @test limit(pi * u, u, Inf)[1] == Inf                 # issue 89
    @test limit(term(identity, exp(-x); type = Real) / exp(-x), x, Inf)[1] == 1  # issue 96
end

@testset "Symbolics.jl limit tests" begin
    @syms z
    @test limit(exp(z + exp(-z)) - exp(z), z, Inf)[1] == 1
    @test limit(z^7 / exp(z), z, Inf)[1] == 0
    @test limit(log(log(z * exp(z * exp(z)) + 1)) - exp(exp(log(log(z)) + 1 / z)), z, Inf)[1] == 0
    @test limit(2exp(-z) / exp(-z), z, 0)[1] == 2
    @test_throws ArgumentError limit(1 / z, z, 0)
    @test limit(1 / z, z, 0, :left)[1] == -Inf
    @test limit(1 / z, z, 0, :right)[1] == Inf
end
