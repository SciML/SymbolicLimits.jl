using SymbolicLimits, SymbolicUtils, Test
using SymbolicUtils: term
using TermInterface: maketerm

@syms x::Real a::Real
exact(op, args...) = maketerm(typeof(x), op, Any[args...], nothing)

@testset "Gruntz review regressions" verbose = true begin
    @testset "Integer exponents after exact normalization" begin
        for exponent in (2, exact(log, exact(exp, 2)))
            @test limit(exact(^, -2, exponent) + x, x, 0, :right) == (4, Set{Any}())
        end
        @test_throws DomainError limit(exact(^, -2, 1 // 2 + x) + x, x, 0, :right)
        @test_throws DomainError limit(exact(^, -2, exact(exp, exact(log, -2))) + x, x, 0, :right)
    end
    @testset "Closed real domains" begin
        @test_throws DomainError limit(term(log, -1), x, 0, :right)
        @test_throws DomainError limit(term(sqrt, -1), x, 0, :right)
        @test_throws DomainError limit(a + term(log, -1), x, 0, :right)
        @test isequal(limit(term(log, 2), x, 0), (term(log, 2), Set{Any}()))
        @test isequal(limit(log(a), x, 0), (log(a), Set{Any}()))
    end
    @testset "Harmonic correlations" begin
        @test limit(exp(log(3 // 2 + sin(x) - cos(2x))) / x, x, Inf) == (0, Set{Any}())
        @test_throws DomainError limit(exp(log(3 // 2 + sin(x) + cos(2x))) / x, x, Inf)
        z = exact(exp, im * x)
        @test limit(exact(conj, z) * z, x, Inf) == (1, Set{Any}())
        @test_throws ArgumentError limit(cos(x)^2 + 2sin(x)^2, x, Inf)
    end
    @testset "Logarithmic identities" begin
        u = 1 / (1 + exact(exp, 1)) + exact(exp, 1) / (1 + exact(exp, 1))
        c = exact(log, 1 + u) + exact(log, 2 + u) - exact(log, 5 + u)
        @test limit(x * c, x, Inf) == (0, Set{Any}())
        k = exact(log, 1 + exact(exp, 3)) - exact(log, 1 + exact(exp, -3)) - 3
        @test limit(1 + k * sign(x), x, 0) == (1, Set{Any}())
        d = exact(log, 1 + exact(exp, 3)) - exact(log, 1 + exact(exp, -3) + exact(exp, -200)) - 3
        @test limit(x * d, x, Inf) == (-Inf, Set{Any}())
    end
    @testset "Explicit inverse-function endpoints" begin
        for (f, point) in (
                (atanh, 1.0), (atanh, -1.0), (acoth, 1.0), (acoth, -1.0),
                (asech, 0.0), (asech, -0.0), (acsch, 0.0), (acsch, -0.0),
            )
            @test_throws DomainError limit(x * exact(f, point), x, 1)
        end
    end
    @testset "Evaluate exact numeric results" begin
        for (expr, point, expected, numeric) in (
                (log(x), 2, term(log, 2), log(2.0)),
                (exp(x), 1, term(exp, 1), exp(1.0)),
                (exp(x + 1) / exp(x), Inf, term(exp, 1), exp(1.0)),
            )
            for args in ((expr, x, point), (expr, x, point, :left))
                value, assumptions = limit(args...)
                @test isempty(assumptions)
                @test isequal(value, expected)
                @test SymbolicUtils.unwrap_const(SymbolicUtils.substitute(value, Dict(); fold = Val(true))) === numeric
            end
        end
    end
end
