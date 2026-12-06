using SymbolicLimits, SymbolicUtils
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

    g = (1 + u)^2 - 1
    @test_throws AssertionError limit(exp(log(g)), u, 0, :left)
    @test_throws AssertionError limit(exp(log(g / u)), u, 0, :right)

    @testset "Factored polynomials" begin
        for c in (60_000, 100_000)
            @test limit(exp(log((c + u)^4)), u, 0, :right)[1] ≈ big(c)^4
        end
        g = 2 * (1 + u)^24
        @test SymbolicLimits.log_monomial_degree_sign(substitute(g, Dict(u => 1 / u)), u) === nothing
        @test limit(exp(log(g)), u, 0, :right) == (2.0, Set{Any}([true]))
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
            at_zero = Dict(a => 0)
            @test numeric_value(limit(substitute(expr, at_zero), u, 0, :right)[1]) ≈ 1
            @test numeric_value(substitute(limit(expr, u, 0, :right)[1], at_zero)) ≈ 1
        end
    end

    @testset "Independent argument" begin
        @syms c::Real d::Real e::Real f::Real
        g = (a + b + c + d + e + f)^9
        expr = exp(log(g))
        @test SymbolicLimits.log_monomial_degree_sign(g, u) === nothing
        @test isequal(limit(expr, u, Inf)[1], expr)
    end

    @testset "Square representations" begin
        for side in (:left, :right, :both)
            @test limit(exp(log(x^2)), x, 0, side)[1] == 0
        end
        @test limit(exp(log(u^Int8(2))), u, 0, :right)[1] == 0
    end
end

@testset "Invalid inputs with a Float64 variable" begin
    @syms xf::Float64
    @test_throws ArgumentError limit(exp(xf), exp(xf), 0, :right)
    @test_throws ArgumentError limit(xf^2, xf, 0, :invalid)
    @test_throws ArgumentError limit(xf^2, xf, Inf, :right)
    @test_throws ArgumentError limit(xf^2, xf, -Inf, :left)
end

@testset "Finite limits with floating-point variables" begin
    @syms xf::Float64 x32::Float32 xr::Real p::Real
    for var in (xf, x32), side in (:left, :right, :both)
        @test limit(var^2, var, 0, side)[1] == 0
    end
    @test limit(xf + 2.0, xf, 1.0)[1] == 3.0
    @test limit(1 / xf, xf, 0, :left)[1] == -Inf
    @test limit(1 / xf, xf, 0, :right)[1] == Inf
    @test_throws ArgumentError limit(1 / xf, xf, 0, :both)

    @testset "Exponential of a real logarithm" begin
        for var in (xf, xr), side in (:left, :right, :both)
            @test limit(exp(log(var^2)), var, 0, side)[1] == 0
            @test_throws DomainError limit(exp(log(-var^2)), var, 0, side)
        end
        @test limit(exp(log(xr)), xr, Inf)[1] == Inf

        mixed = ((xr + xr^2)^2 - xr^2) / xr^3
        for step in (1 / xr, -1 / xr)
            at_step(expr) = SymbolicUtils.substitute(expr, Dict(xr => step))
            @test SymbolicLimits.log_monomial_degree_sign(at_step(xr^2), xr) == (-2, 1)
            @test SymbolicLimits.log_monomial_degree_sign(at_step(-xr^2), xr) == (-2, -1)
            @test SymbolicLimits.log_monomial_degree_sign(at_step(mixed), xr) === nothing
        end
    end

    @testset "Assumptions use only caller variables" begin
        value, assumptions = limit(p + xf^2, xf, 0, :both)
        @test isequal(value, p)
        @test !isempty(assumptions)
        caller_variables = Set((xf, p))
        @test all(assumption -> SymbolicUtils.search_variables(assumption) ⊆ caller_variables, assumptions)
    end
end

@testset "Sparse polynomial limits" begin
    @syms xr::Real
    n = 32
    numerator = (xr + xr^n)^2 - xr^2
    @test limit(numerator / xr, xr, 0, :right)[1] == 0

    expr = ((xr + xr^64)^2 - xr^2) / xr
    solve() = limit(expr, xr, 0, :right)[1]
    @test solve() == 0
    reference_bytes = 228_930_400
    @test (@allocated solve()) < 2 * reference_bytes
end
