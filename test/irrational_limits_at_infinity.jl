using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real
c = SymbolicUtils.term(identity, pi; type = Real)
e = SymbolicUtils.term(identity, MathConstants.e; type = Real)
typed = SymbolicUtils.term(identity, pi; type = typeof(pi))
wrapped(op, args...; type = Real) = SymbolicUtils.term(op, args...; type)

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

@testset "irrational constants at infinity" begin
    for cases in (plain_cases, wrapped_cases)
        for (expr, point, expected) in cases
            @testset "$expr at $point" begin
                side = point > 0 ? :left : :right
                for (value, assumptions) in (limit(expr, x, point), limit(expr, x, point, side))
                    @test isequal(value, expected)
                    @test isempty(assumptions)
                end
            end
        end
    end
    @test isequal(limit(c, x, Inf), (pi, Set{Any}()))
    @test isequal(limit(c, x, -Inf), (pi, Set{Any}()))
    @test_throws ArgumentError limit(pi * x, x, Inf, :right)
    @test_throws ArgumentError limit(pi * x, x, -Inf, :left)
end

@testset "Negative-infinity normalization of wrapped irrationals" begin
    f = pi * x
    for (expr, value) in (
            (wrapped(/, f, f), 1),
            (wrapped(*, c, 0), 0),
            (wrapped(-, c, typed), 0),
            (wrapped(/, c, typed), 1),
            (wrapped(/, wrapped(*, c, x), wrapped(*, typed, x)), 1),
        )
        @test isequal(limit(expr, x, -Inf), (value, Set{Any}()))
        @test isequal(limit(expr, x, -Inf, :right), (value, Set{Any}()))
    end
    for (op, value) in ((floor, 3), (sign, 1), (iszero, false))
        expr = SymbolicUtils.term(op, c; type = op === iszero ? Bool : Real)
        @test isequal(limit(expr, x, -Inf), (value, Set{Any}()))
        @test isequal(limit(expr, x, -Inf, :right), (value, Set{Any}()))
    end
end

function check_infinities(expr, positive, negative)
    for (point, side, expected) in ((Inf, :left, positive), (-Inf, :right, negative))
        @test isequal(limit(expr, x, point), (expected, Set{Any}()))
        @test isequal(limit(expr, x, point, side), (expected, Set{Any}()))
    end
    return
end

@testset "Closed irrational coefficients at both infinities" begin
    two_pi = wrapped(*, 2, c)
    floor_two_pi = wrapped(floor, two_pi)
    # The signs follow from 2 < e < 3 < π < 7/2.
    for (expr, positive, negative) in (
            (floor_two_pi, 6, 6),
            (wrapped(>, c, 3; type = Bool), true, true),
            (wrapped(*, floor_two_pi, x), Inf, -Inf),
            (wrapped(+, wrapped(*, floor_two_pi, x), -6 * x), 0, 0),
            (wrapped(*, two_pi, x), Inf, -Inf),
            (wrapped(*, x, two_pi), Inf, -Inf),
            (wrapped(/, x, two_pi), Inf, -Inf),
            (wrapped(+, x, two_pi), Inf, -Inf),
            (wrapped(*, wrapped(+, c, 1), x), Inf, -Inf),
            (wrapped(*, wrapped(-, c, 3), x), Inf, -Inf),
            (wrapped(*, wrapped(-, c, e), x), Inf, -Inf),
            (wrapped(*, wrapped(-, e, c), x), -Inf, Inf),
            (wrapped(*, wrapped(^, c, 2), x), Inf, -Inf),
            (wrapped(*, wrapped(ceil, wrapped(/, c, 2)), x), Inf, -Inf),
            (wrapped(*, x^2, c), Inf, Inf),
            (exp(wrapped(*, c, x)), Inf, 0),
            (exp(wrapped(*, wrapped(*, -2, c), x)), 0, Inf),
        )
        @testset "$expr" begin
            check_infinities(expr, positive, negative)
        end
    end
end

@testset "Logarithm of a product with an irrational coefficient" begin
    @syms xf::Float64
    for var in (x, xf)
        product = wrapped(*, var, c)
        @test limit(product, var, Inf)[1] == Inf
        @test limit(product, var, -Inf)[1] == -Inf
        @test limit(exp(log(product)), var, Inf)[1] == Inf
    end
    @test limit(exp(log(pi * x)), x, Inf)[1] == Inf
end

@testset "Exact and rounded irrational coefficients" begin
    mixed = wrapped(+, wrapped(*, x, c), -Float64(pi) * x)
    rounded = BigFloat(pi)
    direction = setprecision(BigFloat, 2 * precision(rounded)) do
        @test BigFloat(pi) > Float64(pi)
        @test BigFloat(pi) != rounded
        return BigFloat(pi) > rounded ? Inf : -Inf
    end
    check_infinities(mixed, Inf, -Inf)
    check_infinities(wrapped(+, wrapped(*, x, c), -rounded * x), direction, -direction)
    check_infinities(1 + mixed, Inf, -Inf)
    check_infinities(exp(mixed), Inf, 0)
    check_infinities(exp(wrapped(*, x, c)) / exp(Float64(pi) * x), Inf, 0)
end

@testset "Signed reciprocal zeros retain the precision of the limit point" begin
    for point in (Inf32, -Inf32, big(Inf), -big(Inf))
        for coefficient in (c, wrapped(identity, c))
            result, assumptions = limit(wrapped(/, coefficient, x), x, point)
            @test typeof(result) === typeof(point)
            @test isequal(result, copysign(zero(point), point))
            @test isempty(assumptions)
        end
    end
end

@testset "Nested closed operations" begin
    floor_pi = wrapped(floor, c)
    check_infinities(wrapped(iszero, wrapped(-, floor_pi, 3); type = Bool), true, true)
    check_infinities(wrapped(==, floor_pi, 3; type = Bool), true, true)
    check_infinities(wrapped(>, c, Float64(pi); type = Bool), true, true)
    check_infinities(wrapped(identity, wrapped(/, c, x)), 0.0, -0.0)
    check_infinities(wrapped(/, c, wrapped(identity, x)), 0.0, -0.0)
    for expr in (wrapped(+, im, 1; type = ComplexF64), wrapped(+, wrapped(cospi, 2), 1))
        @test isequal(limit(expr, x, Inf), (expr, Set{Any}()))
    end
end
