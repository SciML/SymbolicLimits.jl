using SymbolicLimits, SymbolicUtils, Test

function _measure_zero_equivalence_allocations(expr)
    SymbolicUtils.simplify(SymbolicLimits.strong_log_exp_simplify(expr); expand = true)
    SymbolicLimits.zero_equivalence(expr, Set{Any}())
    base_bytes = @allocated SymbolicUtils.simplify(
        SymbolicLimits.strong_log_exp_simplify(expr); expand = true
    )
    ze_bytes = @allocated SymbolicLimits.zero_equivalence(expr, Set{Any}())
    return base_bytes, ze_bytes
end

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

    @testset "factored polynomial cancellation" begin
        @syms z::Real v1::Real v2::Real v3::Real v4::Real v5::Real v6::Real
        q = prod(1 + v for v in (v1, v2, v3, v4, v5, v6))
        factored = q * (z + 2) - q * z - 2 * q
        assumptions = SymbolicLimits.LimitAssumptions()
        @test SymbolicLimits.zero_equivalence(factored, assumptions)
        @test isempty(assumptions.recorded)
        base_bytes, ze_bytes = _measure_zero_equivalence_allocations(factored)
        @test ze_bytes < 1.3 * base_bytes

        bits, needs_rewrite = SymbolicLimits.polynomial_bits(factored, ())
        @test bits < SymbolicLimits._INT_MAGNITUDE_BITS && !needs_rewrite
    end

    @testset "polynomial rewrite classification" begin
        @syms ω::Real
        assumptions = SymbolicLimits.LimitAssumptions()
        SymbolicLimits.add_expansion_variable!(assumptions, ω)
        reciprocal_id = (1 + 1 / ω) * (2 + 1 / ω) - 2 - 3 / ω - 1 / ω^2
        rec_bits, rec_needs_rewrite = SymbolicLimits.polynomial_bits(
            reciprocal_id, assumptions.expansion_variables
        )
        @test rec_bits < SymbolicLimits._INT_MAGNITUDE_BITS && rec_needs_rewrite
        @test SymbolicLimits.zero_equivalence(reciprocal_id, assumptions)
        @test isempty(assumptions.recorded)

        exp_zero_id = SymbolicUtils.term(exp, 0; type = Real) * identity
        exp_bits, exp_needs_rewrite = SymbolicLimits.polynomial_bits(exp_zero_id, ())
        @test exp_bits < SymbolicLimits._INT_MAGNITUDE_BITS && exp_needs_rewrite
        exp_assumptions = Set{Any}()
        @test SymbolicLimits.zero_equivalence(exp_zero_id, exp_assumptions)
        @test isempty(exp_assumptions)
    end
end
