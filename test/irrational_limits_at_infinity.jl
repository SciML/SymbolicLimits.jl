using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real
c = SymbolicUtils.term(identity, pi; type = Real)
wrapped(op, a, b) = SymbolicUtils.term(op, a, b; type = Real)

# Older SymbolicUtils releases fold `pi * x` into a Float64 coefficient, which takes the
# generic path and may report the trivial assumption `true`.
plain_cases = (
    (pi * x, Inf, Inf),
    (pi * x, -Inf, -Inf),
    (x * pi, Inf, Inf),
    (x + pi, Inf, Inf),
    (x + pi, -Inf, -Inf),
    (MathConstants.e * x, Inf, Inf),
    (MathConstants.e * x, -Inf, -Inf),
)
wrapped_cases = (
    (wrapped(*, x, c), Inf, Inf),
    (wrapped(*, x, c), -Inf, -Inf),
    (wrapped(+, x, c), -Inf, -Inf),
    (wrapped(/, x, c), Inf, Inf),
    (wrapped(/, x, c), -Inf, -Inf),
    (wrapped(/, c, x), Inf, 0.0),
    (wrapped(/, c, x), -Inf, -0.0),
)
only_trivial(assumptions) = all(a -> a === true, assumptions)

@testset "irrational constants at infinity" begin
    for (cases, assumptions_ok) in ((plain_cases, only_trivial), (wrapped_cases, isempty))
        for (expr, point, expected) in cases
            @testset "$expr at $point" begin
                side = point > 0 ? :left : :right
                for (value, assumptions) in (limit(expr, x, point), limit(expr, x, point, side))
                    @test isequal(value, expected)
                    @test assumptions_ok(assumptions)
                end
            end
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
