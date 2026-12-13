using SymbolicLimits, SymbolicUtils, Test
using SymbolicLimits: LimitAssumptions, signed_limit_inf

# A plain `Set` takes the uncached path.
function uncached(expr, x)
    recorded = Set{Any}()
    return signed_limit_inf(expr, x, recorded), recorded
end

@syms x::Real y::Real

@testset "repeated sublimit" begin
    for expr in (
            exp(x + exp(-x)) - exp(x),
            x^7 / exp(x),
            log(x + exp(x)) / x,
            exp(-x) - exp(-x - exp(-x)),
        )
        value, recorded = uncached(expr, x)
        @test !isempty(recorded)
        assumptions = LimitAssumptions()
        @test isequal(signed_limit_inf(expr, x, assumptions), value)
        @test isequal(assumptions.recorded, recorded)

        # These bodies record assumptions, so only a cache hit leaves this empty.
        empty!(assumptions.recorded)
        @test isequal(signed_limit_inf(expr, x, assumptions), value)
        @test isempty(assumptions.recorded)
    end
end

@testset "second variable" begin
    expr = exp(-x) + exp(-y)
    assumptions = LimitAssumptions()
    recorded = Set{Any}()
    for var in (x, y, x, y)
        value, new_records = uncached(expr, var)
        union!(recorded, new_records)
        @test isequal(signed_limit_inf(expr, var, assumptions), value)
        @test isequal(assumptions.recorded, recorded)
    end
    @test !isequal(uncached(expr, x)[1], uncached(expr, y)[1])
end

@testset "fresh solves" begin
    expr = exp(x + exp(-x)) - exp(x)
    value, recorded = uncached(expr, x)
    for _ in 1:2
        result, assumptions = limit(expr, x, Inf)
        @test isequal(result, value[1])
        @test isequal(assumptions, recorded)
    end
end

@testset "two-sided assumptions" begin
    for expr in (x, x^2, exp(x), log(1 + x^2), x / (exp(x) + 1))
        recorded = Set{Any}()
        left, right = map((-1, 1)) do direction
            substituted = SymbolicUtils.substitute(expr, Dict(x => direction / x))
            signed_limit_inf(substituted, x, recorded)[1]
        end
        @test SymbolicLimits.limits_equal(left, right, recorded)
        result, assumptions = limit(expr, x, 0, :both)
        @test isequal(result, right)
        @test isequal(assumptions, recorded)
    end
end

@testset "signed zero" begin
    assumptions = LimitAssumptions()
    for _ in 1:2
        @test isequal(signed_limit_inf(exp(-x), x, assumptions), (0, 1))
        @test isequal(signed_limit_inf(-exp(-x), x, assumptions), (0, -1))
        @test isequal(signed_limit_inf(-1 / exp(-x), x, assumptions), (-Inf, -1))
    end
end

@testset "failing sublimit" begin
    expr = exp(x) + sin(x)
    assumptions = LimitAssumptions()
    for _ in 1:2
        @test_throws ErrorException("Not implemented: sin") signed_limit_inf(expr, x, assumptions)
        @test !haskey(assumptions.signed_cache, (expr, x))
        @test !haskey(assumptions.signed_cache, (sin(x), x))
    end
end
