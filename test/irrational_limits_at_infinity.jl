using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real
c = SymbolicUtils.term(identity, pi; type = Real)
e = SymbolicUtils.term(identity, MathConstants.e; type = Real)
typed = SymbolicUtils.term(identity, pi; type = typeof(pi))
wrapped(op, args...; type = Real) = SymbolicUtils.term(op, args...; type)

keeps_wrapper(ex) = SymbolicUtils.iscall(ex) &&
    (SymbolicUtils.operation(ex) === identity || any(keeps_wrapper, SymbolicUtils.arguments(ex)))
# Older SymbolicUtils releases fold wrapped irrationals into Float64 values when `limit`
# reflects `x => -x`; the limit at -Inf of other shapes is then computed on that folded form.
reflection_folds(expr) = !keeps_wrapper(SymbolicUtils.substitute(expr, Dict(x => -x)))
only_trivial(assumptions) = all(a -> a === true, assumptions)
unsupported = ArgumentError("This combination of an irrational constant and other terms is not supported")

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
        if SymbolicUtils.unwrap_const(SymbolicUtils.substitute(expr, Dict())) isa Number
            @test isequal(limit(expr, x, -Inf), (value, Set{Any}()))
            @test isequal(limit(expr, x, -Inf, :right), (value, Set{Any}()))
        else
            @test_throws ErrorException limit(expr, x, -Inf)
        end
    end
end

@testset "Closed irrational coefficients at both infinities" begin
    two_pi = wrapped(*, 2, c)
    floor_two_pi = wrapped(floor, two_pi)
    # Each value is the limit at -Inf, which is reachable only when reflection folds the constants.
    for (expr, value) in (
            (floor_two_pi, 6),
            (wrapped(>, c, 3; type = Bool), true),
            (wrapped(*, floor_two_pi, x), -Inf),
            (wrapped(+, wrapped(*, floor_two_pi, x), -6 * x), 0),
            (wrapped(*, two_pi, x), -Inf),
            (wrapped(*, x, two_pi), -Inf),
            (wrapped(/, x, two_pi), -Inf),
            (wrapped(+, x, two_pi), -Inf),
            (wrapped(*, wrapped(+, c, 1), x), -Inf),
            (wrapped(*, wrapped(-, c, 3), x), -Inf),
            (wrapped(*, wrapped(-, c, e), x), -Inf),
            (wrapped(*, wrapped(-, e, c), x), Inf),
            (wrapped(*, wrapped(^, c, 2), x), -Inf),
            (wrapped(*, wrapped(ceil, wrapped(/, c, 2)), x), -Inf),
            (wrapped(*, x^2, c), Inf),
            (exp(wrapped(*, c, x)), 0),
            (exp(wrapped(*, wrapped(*, -2, c), x)), Inf),
        )
        @testset "$expr" begin
            @test_throws unsupported limit(expr, x, Inf)
            @test_throws unsupported limit(expr, x, Inf, :left)
            if reflection_folds(expr)
                for (result, assumptions) in (limit(expr, x, -Inf), limit(expr, x, -Inf, :right))
                    @test isequal(result, value)
                    @test only_trivial(assumptions)
                end
            else
                @test_throws ErrorException limit(expr, x, -Inf)
                @test_throws ErrorException limit(expr, x, -Inf, :right)
            end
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

@testset "unsupported irrational combinations at infinity" begin
    mixed = wrapped(+, wrapped(*, x, c), -Float64(pi) * x)
    for expr in (
            mixed,
            wrapped(+, wrapped(*, x, c), -BigFloat(pi) * x),
            1 + mixed,
            exp(mixed),
            exp(wrapped(*, x, c)) / exp(Float64(pi) * x),
        )
        @testset "$expr" begin
            @test_throws unsupported limit(expr, x, Inf)
            # Where reflection folds the constants, the limit at -Inf is computed on the folded form.
            reflection_folds(expr) || @test_throws ErrorException limit(expr, x, -Inf)
        end
    end
end
