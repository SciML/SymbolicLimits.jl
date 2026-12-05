using SymbolicLimits, SymbolicUtils
using SymbolicUtils: BasicSymbolic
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

@syms u::Real
@test limit(exp(log(u^2)), u, 0, :right) == (0, Set{Any}())
v = 1 / (1 + u^2)
@test_throws ArgumentError limit(exp(log(v^2)), v, Inf)

@testset "Outer exp of log" begin
    numeric_value(value) = SymbolicUtils.unwrap_const(simplify(value))
    @test numeric_value(substitute(limit(exp(log(1 + a^2 + u)), u, 0, :right)[1], Dict(a => 2))) ≈ 5

    @test_throws DomainError limit(exp(log(-u^2)), u, Inf, :left)
    @test_throws DomainError limit(exp(log(-u^2)), u, 0, :right)
    @test limit(exp(log(u^2)), u, Inf, :left) == (Inf, Set{Any}())

    g = (1 + u)^2 - 1
    @test_throws DomainError limit(exp(log(g)), u, 0, :left)
    @test limit(exp(log(g / u)), u, 0, :right) == (2, Set{Any}())

    @testset "Factored polynomials" begin
        for c in (60_000, 100_000)
            @test limit(exp(log((c + u)^4)), u, 0, :right)[1] ≈ big(c)^4
        end
        g = 2 * (1 + u)^24
        @test limit(exp(log(g)), u, 0, :right) == (2, Set{Any}())
    end

    @testset "Large monomial coefficients" begin
        for c in (60_000, 100_000)
            g = SymbolicUtils.term(^, c * u, 4)
            coefficient = big(c)^4
            @test limit(exp(log(g)), u, Inf) == (copysign(Inf, coefficient), Set{Any}())
            reciprocal = SymbolicUtils.term(/, 1, g)
            @test limit(exp(log(reciprocal)), u, Inf) == (copysign(0.0, 1 // coefficient), Set{Any}())
        end
        g = SymbolicUtils.term(^, -60_000 * u, 5)
        @test_throws DomainError limit(exp(log(g)), u, Inf)
    end

    @testset "Parameter specialization" begin
        positive = ((1 + a^2 * u)^2 - 1 + u^2) / ((1 + 2a^2 * u)^2 - 1 + u^2)
        sign_dependent = ((1 + a^2 * u)^2 - 1 - u^2) / (1 - (1 + a^2 * u)^2 - u^2)
        for g in (positive, sign_dependent)
            expr = exp(log(g))
            @test numeric_value(limit(substitute(expr, Dict(a => 0)), u, 0, :right)[1]) ≈ 1
        end
        @test limit(exp(log(positive)), u, 0, :right) == (1 // 2, Set([SymbolicUtils.term(!=, a, 0; type = Bool)]))
        @test limit(exp(log(sign_dependent)), u, 0, :right) == (1, Set([SymbolicUtils.term(==, a, 0; type = Bool)]))
        @test_throws DomainError limit(substitute(exp(log(sign_dependent)), Dict(a => -1)), u, 0, :right)
    end

    @testset "Independent argument" begin
        @syms c::Real d::Real e::Real f::Real
        g = (a + b + c + d + e + f)^9
        expr = exp(log(g))
        @test isequal(limit(expr, u, Inf), (expr, Set{Any}()))
    end

    @testset "Square representations" begin
        for side in (:left, :right, :both)
            @test limit(exp(log(x^2)), x, 0, side)[1] == 0
        end
        @test limit(exp(log(u^Int8(2))), u, 0, :right)[1] == 0
    end
end

@testset "Real domains through rewrites" begin
    raw(op, args...) = any(arg -> arg isa BasicSymbolic, args) ? SymbolicUtils.term(op, args...) : op(args...)
    real_log(z) = z isa Real && z <= 0 ? throw(DomainError(z)) : raw(log, z)
    inverse_root(z) = z isa Real && z <= 0 ? throw(DomainError(z)) : raw(^, z, -1 // 2)
    function evaluate_at(value, sample)
        isequal(value, a) && return sample
        iscall(value) && return operation(value)(map(arg -> evaluate_at(arg, sample), arguments(value))...)
        return unwrap_const(value)
    end

    @testset "$name" for (name, expr, side, valid) in (
            ("exp(log)", (p, x) -> raw(exp, real_log(p + x)), :right, (true, true, false)),
            ("log(exp)", (p, x) -> real_log(raw(exp, p + x)), :right, (true, true, true)),
            ("log(exp) with an inner log", (p, x) -> real_log(raw(exp, raw(exp, real_log(p + x)))), :right, (true, true, false)),
            ("squared fractional power", (p, x) -> raw(^, raw(^, p + x, 1 // 2), 2), :right, (true, true, false)),
            ("product of roots", (p, x) -> raw(*, raw(sqrt, p + x), raw(sqrt, p + 2x)), :right, (true, true, false)),
            ("product with opposite shifts", (p, x) -> raw(*, raw(sqrt, p + x), raw(sqrt, x - p)), :right, (false, true, false)),
            ("power of a product", (p, x) -> raw(^, raw(*, raw(sqrt, p - x), raw(exp, real_log(p - 2x))), 2), :left, (true, true, false)),
            ("sum of logarithms", (p, x) -> raw(exp, real_log(p + x) + real_log(p + 2x)), :right, (true, true, false)),
            ("scaled logarithm", (p, x) -> raw(exp, 2 * real_log(p + x^2)), :both, (true, true, false)),
            ("log of a square", (p, x) -> raw(exp, real_log((p + x)^2)), :right, (true, true, true)),
            ("log of an identically zero argument", (p, x) -> raw(exp, real_log(raw(*, p, x))), :right, (true, false, false)),
            ("root of an identically zero base", (p, x) -> raw(^, raw(sqrt, raw(*, p, x)), 2), :right, (true, true, false)),
            ("inverse root of an identically zero base", (p, x) -> raw(^, inverse_root(raw(*, p, x)), -2), :right, (true, false, false)),
        )
        value, assumptions = limit(expr(a, u), u, 0, side)
        steps = side === :right ? (1.0e-8,) : side === :left ? (-1.0e-8,) : (-1.0e-8, 1.0e-8)
        for (sample, in_domain) in zip((2, 0, -1), valid)
            @test all(condition -> evaluate_at(condition, sample), assumptions) == in_domain
            if in_domain
                specialized, _ = limit(expr(sample, u), u, 0, side)
                actual = evaluate_at(specialized, sample)
                @test evaluate_at(value, sample) ≈ actual
                for step in steps
                    @test isapprox(expr(sample, step), actual; atol = 1.0e-6, rtol = 0)
                end
            else
                @test_throws DomainError limit(expr(sample, u), u, 0, side)
                for step in steps
                    @test_throws DomainError expr(sample, step)
                end
            end
        end
    end
end
