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

@testset "Real domains of oscillating arguments" begin
    raw = SymbolicUtils.term
    log_roundtrip(g) = raw(exp, raw(log, g))
    root(g) = raw(sqrt, g)
    power(g) = raw(^, g, 3 // 2)
    inverse_power(g) = raw(^, g, -3 // 2)
    s, t = sin(u), sin(1 / u)
    nonnegative_a = Set([raw(>=, a, 0; type = Bool)])
    positive_a = Set([raw(>, a, 0; type = Bool)])
    @testset "$name" for (name, expr, point, side, expected) in (
            ("positive log", log_roundtrip(2 + s) / u, Inf, :left, 0),
            ("positive square root", root(2 + s) * exp(-u), Inf, :left, 0),
            ("positive inverse power", inverse_power(2 + s) / u, -Inf, :right, 0),
            ("finite right log", u * log_roundtrip(2 + t), 0, :right, 0),
            ("finite left square root", u * root(2 + t), 0, :left, 0),
            ("finite two-sided power", u * inverse_power(2 + t), 0, :both, 0),
            ("negative log", log_roundtrip(-2 + s) / u, Inf, :left, DomainError),
            ("negative square root", u * root(-2 + t), 0, :left, DomainError),
            ("negative power", power(-2 + s) / u, -Inf, :right, DomainError),
            ("sign-changing log", log_roundtrip(s) / u, Inf, :left, DomainError),
            ("sign-changing square root", u * root(t), 0, :right, DomainError),
            ("sign-changing power", u * power(t), 0, :left, DomainError),
            ("nested positive log", log_roundtrip(raw(log, 4 + s)) / u, Inf, :left, 0),
            ("nested negative log", log_roundtrip(raw(log, (2 + s) / 4)) / u, Inf, :left, DomainError),
            ("dominant scale", log_roundtrip(u + s) / u, Inf, :left, 1),
            ("positive vanishing scale", log_roundtrip((2 + s) / u), Inf, :left, 0),
            ("negative vanishing scale", log_roundtrip((-2 + s) / u), Inf, :left, DomainError),
            ("log with parameter scale", log_roundtrip(a * (2 + s)) / u, Inf, :left, (0, positive_a)),
            ("square root with parameter scale", root(a * (2 + s)) / u, Inf, :left, (0, nonnegative_a)),
            ("power with parameter scale", power(a * (2 + s)) / u, Inf, :left, (0, nonnegative_a)),
            ("log with parameter shift", log_roundtrip(a + u), 0, :right, (a, nonnegative_a)),
            ("log with parameter phase", log_roundtrip(1 + sin(a * u)) / u, Inf, :left, (0, Set([raw(==, a, 0; type = Bool)]))),
            ("right side in domain", u^2 * log_roundtrip((2 + t) / u), 0, :right, 0),
            ("left side outside domain", u^2 * log_roundtrip((2 + t) / u), 0, :left, DomainError),
            ("square root with zeros", root(1 + s) / u, Inf, :left, 0),
            ("power with zeros", power(1 + s) / u, Inf, :left, 0),
            ("log with zeros", log_roundtrip(1 + s) / u, Inf, :left, DomainError),
            ("inverse power with zeros", inverse_power(1 + s) / u, Inf, :left, DomainError),
            ("nonpositive log with zeros", log_roundtrip(-abs(s)) / u, Inf, :left, DomainError),
            ("positive vanishing lower bound", log_roundtrip(1 + s + 1 / u) / u, Inf, :left, 0),
            ("square root of an oscillating square", root(s^2) / u, Inf, :left, 0),
            ("same-phase sine and cosine", log_roundtrip(3 // 2 + s + cos(u)) / u, Inf, :left, 0),
            ("cancelling trigonometric terms", log_roundtrip(1 + sin(u + 1 / u) - s) / u, Inf, :left, 0),
            ("cancelling root terms", log_roundtrip(2 / u + u - root(u^2 + s)) / u, Inf, :left, 0),
            ("oscillating result", raw(log, 2 + s), Inf, :left, ArgumentError),
        )
        if expected isa Type
            @test_throws expected limit(expr, u, point, side)
        else
            result = expected isa Tuple ? expected : (expected, Set{Any}())
            @test limit(expr, u, point, side) == result
        end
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

@testset "Real domains of inverse functions" begin
    @testset "$f outside its real domain" for (f, args) in (
            (atanh, (2 + 1 / u, -2 + 1 / u, 1 + 1 / u, -1 - 1 / u)),
            (acosh, (-2 + 1 / u, 1 - 1 / u)),
            (asin, (1 + 1 / u, -1 - 1 / u)),
            (acos, (1 + 1 / u, -1 - 1 / u)),
            (asec, (1 - 1 / u, -1 + 1 / u)),
            (acsc, (1 - 1 / u, -1 + 1 / u)),
            (asech, (-1 / u, 1 + 1 / u)),
            (acoth, (1 - 1 / u, -1 + 1 / u)),
            (acsch, (0, sin(u))),
        )
        for arg in args
            @test_throws DomainError limit(term(f, arg) / u, u, Inf)
        end
    end

    @testset "$f within its real domain" for (f, arg, expected) in (
            (atanh, 1 / u, 0), (atanh, 1 - 1 / u, Inf), (atanh, -1 + 1 / u, -Inf),
            (acosh, 1 + 1 / u, 0), (acosh, 1, 0),
            (asin, 1 - 1 / u, π / 2), (asin, -1 + 1 / u, -π / 2), (asin, 1, π / 2),
            (acos, 1 - 1 / u, 0), (acos, -1 + 1 / u, Float64(π)), (acos, -1, Float64(π)),
            (asec, 1 + 1 / u, 0), (acsc, -1 - 1 / u, -π / 2),
            (asech, 1 - 1 / u, 0), (acoth, 1 + 1 / u, Inf), (acsch, u, 0),
        )
        value, assumptions = limit(term(f, arg) / (1 + 1 / u), u, Inf)
        @test isempty(assumptions)
        @test unwrap_const(simplify(value)) ≈ expected
    end

    @test limit(term(acosh, 1 + u), u, 0, :right) == (0, Set{Any}())
    @test_throws DomainError limit(term(acosh, -2 + 1 / u), u, Inf)
    @test_throws DomainError limit(term(acosh, 1 + u), u, 0, :left)
    @test_throws DomainError limit(term(acosh, 1 + u), u, 0, :both)
    @test limit(term(atanh, 1 / u) / u, u, Inf) == (0, Set{Any}())

    function evaluate(value, sample)
        isequal(value, a) && return sample
        iscall(value) && return operation(value)(map(arg -> evaluate(arg, sample), arguments(value))...)
        return unwrap_const(value)
    end

    value, assumptions = limit(u * term(atanh, a + u), u, 0, :right)
    @test value == 0
    for (sample, valid) in ((-2, false), (-1, true), (0, true), (1, false), (2, false))
        @test all(condition -> evaluate(condition, sample), assumptions) == valid
    end
end
