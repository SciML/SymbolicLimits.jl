using SymbolicLimits, SymbolicUtils, Test

@testset "zero-equivalence assumptions" begin
    @syms x::Real y::Real
    identity = (x + 1) * (x + 2) - x^2 - 3x - 2
    value, assumptions = limit(identity, x, Inf)
    @test isequal(value, 0)
    @test !(false in assumptions)

    assumptions = Set{Any}()
    @test SymbolicLimits.zero_equivalence(identity, assumptions)
    @test isempty(assumptions)

    @testset "rounded coefficients" begin
        a = 0.1
        expr = x * ((x + a) * (x - a) - x^2 + a * a)
        value, assumptions = limit(expr, x, Inf)
        @test isequal(value, Inf) || false in assumptions
    end

    @testset "floating-point exponents" begin
        for FloatType in (Float16, Float32, Float64, BigFloat)
            power = SymbolicUtils.term(^, x + 1, FloatType(2); type = Real)
            assumptions = Set{Any}()
            SymbolicLimits.zero_equivalence(power - x^2 - 2x - 1, assumptions)
            @test assumptions == Set([false])
        end
    end

    @testset "complex coefficients" begin
        assumptions = Set{Any}()
        SymbolicLimits.zero_equivalence((x + 2im) * (x - 2im) - x^2 - 4, assumptions)
        @test assumptions == Set([false])
    end

    @testset "integer overflow" begin
        n = 1 << (4 * sizeof(Int))
        value, assumptions = limit((x + n) * (x - n) - x^2, x, Inf)
        @test isequal(value, -big(n)^2) || false in assumptions
    end

    @testset "rational overflow" begin
        r = 1 // (1 << (4 * sizeof(Int)))
        p = (y + 1) * (y + 2) - y^2 - 3y - 2
        expr = x * (p + (y + r) * (y - r) * ((1 + exp(log(y)) - y)^2 - 1))
        value, assumptions = limit(expr, x, Inf)
        @test isequal(value, 0) && false in assumptions
    end

    @testset "identically zero denominator" begin
        fraction = SymbolicUtils.term(/, identity, identity; type = Real)
        assumptions = Set{Any}()
        SymbolicLimits.zero_equivalence(identity * fraction, assumptions)
        @test assumptions == Set([false])
    end

    @testset "parameter poles" begin
        expr = x * ((1 + 1 / y) * (2 + 1 / y) - 2 - 3 / y - 1 / y^2)
        value, assumptions = limit(expr, x, Inf)
        @test isequal(value, 0) && false in assumptions
    end

    @testset "unit and non-unit coefficients" begin
        unit = (x + y) * (x - y) - x^2 + y^2
        scaled = 3 * (x + y) * (x - y) - 3x^2 + 3y^2
        for expr in (unit, scaled)
            assumptions = SymbolicLimits.LimitAssumptions()
            for _ in 1:2
                @test SymbolicLimits.zero_equivalence(expr, assumptions)
                @test isempty(assumptions.recorded)
            end
        end
    end
end
