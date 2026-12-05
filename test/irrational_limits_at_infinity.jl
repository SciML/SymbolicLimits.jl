using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real
c = SymbolicUtils.term(identity, pi; type = Real)
wrapped(op, a, b) = SymbolicUtils.term(op, a, b; type = Real)

@testset "irrational constants at infinity" begin
    for (expr, point, expected) in (
            (pi * x, Inf, Inf),
            (pi * x, -Inf, -Inf),
            (x * pi, Inf, Inf),
            (x + pi, Inf, Inf),
            (x + pi, -Inf, -Inf),
            (MathConstants.e * x, Inf, Inf),
            (MathConstants.e * x, -Inf, -Inf),
            (wrapped(*, x, c), Inf, Inf),
            (wrapped(*, x, c), -Inf, -Inf),
            (wrapped(+, x, c), -Inf, -Inf),
            (wrapped(/, x, c), Inf, Inf),
            (wrapped(/, x, c), -Inf, -Inf),
            (wrapped(/, c, x), Inf, 0.0),
            (wrapped(/, c, x), -Inf, -0.0),
        )
        @testset "$expr at $point" begin
            @test isequal(limit(expr, x, point), (expected, Set{Any}()))
            side = point > 0 ? :left : :right
            @test isequal(limit(expr, x, point, side), (expected, Set{Any}()))
        end
    end
    @test isequal(limit(c, x, Inf), (pi, Set{Any}()))
    @test isequal(limit(c, x, -Inf), (pi, Set{Any}()))
    @test_throws ArgumentError limit(pi * x, x, Inf, :right)
    @test_throws ArgumentError limit(pi * x, x, -Inf, :left)
end

@testset "unsupported irrational combinations at infinity" begin
    unsupported = ArgumentError("This combination of an irrational constant and other terms is not supported")
    mixed = wrapped(+, wrapped(*, x, c), -Float64(pi) * x)
    for expr in (
            mixed,
            wrapped(+, wrapped(*, x, c), -BigFloat(pi) * x),
            1 + mixed,
            exp(mixed),
            exp(wrapped(*, x, c)) / exp(Float64(pi) * x),
            wrapped(*, x^2, c),
            wrapped(*, x, wrapped(*, 2, c)),
        )
        @testset "$expr" begin
            for point in (Inf, -Inf)
                @test_throws unsupported limit(expr, x, point)
            end
        end
    end
end
