using SymbolicLimits, SymbolicUtils
using Test

@syms x
limit(x + 1, x, 0)[1] == 1
limit(x, x, 0)[1] == 0
@test_throws ArgumentError limit(1 / x, x, 0)
@test limit(1 / x, x, 0, :left)[1] == -Inf
@test limit(1 / x, x, 0, :right)[1] == Inf

# Two-sided limits whose one-sided limits are the same infinity. `Inf - Inf`
# and `-Inf - (-Inf)` are `NaN`, so their equality cannot be tested by
# checking whether the difference of the one-sided limits is zero.
@test limit(1 / x^2, x, 0)[1] == Inf
@test limit(-1 / x^2, x, 0)[1] == -Inf
# Opposite infinities are not equal.
@test_throws ArgumentError limit(-1 / x, x, 0)
# Equal finite one-sided limits.
@test limit(x + 1, x, 0)[1] == 1
@test limit(x, x, 0)[1] == 0
# Unequal finite one-sided limits: -1 from the left, 1 from the right.
@test_throws ArgumentError limit((exp(1 / x) - 1) / (exp(1 / x) + 1), x, 0)
# One-sided limits that are not provably equal (`a` from the left, `b` from
# the right) must throw rather than return one of the two sides.
@syms a::Real b::Real
@test_throws ArgumentError limit(a + (b - a) * exp(1 / x) / (1 + exp(1 / x)), x, 0)

@testset "Invalid inputs with a Float64 variable" begin
    @syms xf::Float64
    @test_throws ArgumentError limit(exp(xf), exp(xf), 0, :right)
    @test_throws ArgumentError limit(xf^2, xf, 0, :invalid)
    @test_throws ArgumentError limit(xf^2, xf, Inf, :right)
    @test_throws ArgumentError limit(xf^2, xf, -Inf, :left)
end

@testset "Finite limits with floating-point variables" begin
    @syms xf::Float64 x32::Float32 xr::Real p::Real
    for var in (xf, x32), side in (:left, :right, :both)
        @test limit(var^2, var, 0, side)[1] == 0
    end
    @test limit(xf + 2.0, xf, 1.0)[1] == 3.0
    @test limit(1 / xf, xf, 0, :left)[1] == -Inf
    @test limit(1 / xf, xf, 0, :right)[1] == Inf
    @test_throws ArgumentError limit(1 / xf, xf, 0, :both)

    @testset "Exponential of a real logarithm" begin
        for var in (xf, xr), side in (:left, :right, :both)
            @test limit(exp(log(var^2)), var, 0, side)[1] == 0
            @test_throws DomainError limit(exp(log(-var^2)), var, 0, side)
        end
    end

    @testset "Assumptions use only caller variables" begin
        value, assumptions = limit(p + xf^2, xf, 0, :both)
        @test isequal(value, p)
        @test !isempty(assumptions)
        caller_variables = Set((xf, p))
        @test all(assumption -> SymbolicUtils.search_variables(assumption) ⊆ caller_variables, assumptions)
    end
end

@testset "Shifted polynomial quotients" begin
    @syms xf::Float64 xr::Real
    for var in (xf, xr), point in (1, 1.0), side in (:left, :right, :both)
        @test limit((var^2 - 1) / (var - 1), var, point, side)[1] == 2
    end
end

@testset "Signed zero at finite points" begin
    @syms xr::Real q::Real qf::Float64
    for coefficient in (q, qf)
        @test limit(coefficient * xr, xr, 0, :both)[1] == 0
    end
end

@testset "Finite BigFloat evaluation" begin
    @syms xb::BigFloat xr::Real
    for point in (1, 750)
        value = limit(exp(xb), xb, point)[1]
        expected = exp(BigFloat(point))
        @test value isa BigFloat
        @test isfinite(value)
        @test abs(value - expected) <= eps(expected)
    end

    setprecision(BigFloat, 256) do
        point = BigFloat(1; precision = 128)
        expected = exp(BigFloat(1))
        for var in (xb, xr)
            value = limit(exp(var), var, point)[1]
            @test value isa BigFloat
            @test precision(value) == precision(expected)
            @test abs(value - expected) <= eps(expected)
        end
    end
end

@testset "Wider BigFloat approach points" begin
    @syms xb::BigFloat xf::Float64
    point = setprecision(BigFloat, 128) do
        BigFloat(1) + ldexp(BigFloat(1), -70)
    end
    setprecision(BigFloat, 64) do
        for var in (xb, xf), side in (:left, :both)
            @test_throws AssertionError limit(inv(var - 1), var, point, side)
        end
    end
end

if Threads.nthreads() >= 2
    @testset "Concurrent BigFloat precision" begin
        @syms xr::Real
        expr = exp(xr)
        point = BigFloat(1; precision = 128)
        ambient = precision(BigFloat)
        observed = Set{Int}()
        ready = Threads.Atomic{Bool}(false)
        finished = Threads.Atomic{Bool}(false)
        Threads.@threads :static for worker in 1:2
            if worker == 1
                while !ready[]
                    yield()
                end
                try
                    for _ in 1:30
                        limit(expr, xr, point)
                    end
                finally
                    finished[] = true
                end
            else
                push!(observed, precision(BigFloat(1)))
                ready[] = true
                while !finished[]
                    push!(observed, precision(BigFloat(1)))
                end
            end
        end
        @test observed == Set([ambient])
    end
end
