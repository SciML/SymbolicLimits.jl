using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real y::Real

value(args...) = limit(args...)[1]

@testset "Removable singularities of rational functions (issue 67)" begin
    for (f, a, expected) in (
            ((x^2 - 1) / (x - 1), 1, 2), # x + 1
            ((x^3 - 8) / (x^2 - 4), 2, 3), # (x^2 + 2x + 4) / (x + 2)
            ((x^2 - 4) / (x^2 - 5x + 6), 2, -4), # (x + 2) / (x - 3)
            ((x^4 - 1) / (x - 1), 1, 4), # (x + 1) * (x^2 + 1)
            ((x^3 - 3x + 2) / (x^3 - x^2 - x + 1), 1, 3 // 2), # (x + 2) / (x + 1)
            ((x^5 - 5x + 4) / (x - 1)^2, 1, 10), # half the second derivative of x^5 at 1
            ((9x^2 - 1) / (3x - 1), 1 // 3, 2), # 3x + 1
            (((x + 1)^2 - 1) / x, 0, 2), # x + 2
        )
        @test value(f, x, a) == expected
        @test value(f, x, a, :left) == expected
        @test value(f, x, a, :right) == expected
    end
end

# (x - a)^m (x + 5) / ((x - a)^n (x + 7)), expanded so that the common factor is hidden
@testset "Multiplicity $m over $n at $a" for a in (1, -3 // 2), m in 1:3, n in 1:3
    num = SymbolicUtils.expand((x - a)^m * (x + 5))
    den = SymbolicUtils.expand((x - a)^n * (x + 7))
    c = (a + 5) // (a + 7) # positive at both points
    right = m > n ? 0 : m == n ? c : Inf
    left = m > n ? 0 : m == n ? c : isodd(n - m) ? -Inf : Inf
    @test value(num / den, x, a, :right) == right
    @test value(num / den, x, a, :left) == left
    if m >= n
        @test value(num / den, x, a) == right
    elseif isodd(n - m)
        @test_throws ArgumentError value(num / den, x, a)
    end
end

@testset "Poles and zeros left after cancellation" begin
    f = (x^2 - 1) / (x - 1)^2 # (x + 1) / (x - 1)
    @test value(f, x, 1, :left) == -Inf
    @test value(f, x, 1, :right) == Inf
    @test_throws ArgumentError value(f, x, 1)
    @test value((x - 1)^2 / (x^2 - 1), x, 1) == 0 # (x - 1) / (x + 1)
end

@testset "Cancellation at infinity" begin
    f = (x + 1)^3 - x^3 - 3x^2 # 3x + 1
    @test value(f, x, Inf) == Inf
    @test value(f / x, x, Inf) == 3
    @test value((x + 1)^2 - x^2 - 2x, x, Inf) == 1
    # an identically zero summand has leading exponent Inf alongside finite ones
    @test value(((x + 1)^2 - x^2 - 2x - 1) * x + 2, x, Inf) == 2
end

@testset "Taylor series of exp and log" begin
    @test value((exp(x) - 1 - x) / x^2, x, 0) == 1 // 2
    @test value((log(1 + x) - x) / x^2, x, 0) == -1 // 2
    @test value((log(1 + x) - x + x^2 / 2) / x^3, x, 0) == 1 // 3
    # log(1 + x + x^2) = x + x^2/2 + O(x^3)
    @test value((log(1 + x + x^2) - x) / x^2, x, 0) == 1 // 2
    # exp(u + u^2) = 1 + u + 3u^2/2 + O(u^3) with u = 1/x
    @test value(x^2 * (exp(1 / x + 1 / x^2) - 1 - 1 / x), x, Inf) == 3 // 2
    # exp(exp(x) - 1) generates the Bell numbers: 1 + x + 2x^2/2! + 5x^3/3! + ...
    @test value((exp(exp(x) - 1) - 1 - x - x^2) / x^3, x, 0) == 5 // 6
    # 1 / (exp(x) - 1) = 1/x - 1/2 + x/12 - x^3/720 + ...
    @test value((x / (exp(x) - 1) - 1 + x / 2 - x^2 / 12) / x^4, x, 0) == -1 // 720
end

@testset "Integer arithmetic neither rounds nor wraps around" begin
    # 1/(x + 13) = 1/13 - x/13^2 + x^2/13^3 + ...; rounding these in Float64 gave -Inf
    @test value((1 / (x + 13) - 1 // 13 + x * (1 // 169)) / x^2, x, 0) == 1 // 2197
    # 2^70 does not fit in an Int64
    @test value((2x - 2)^70 / (x - 1)^70, x, 1) == big(2)^70
    @test value((1024x - 1024)^7 / (x - 1)^7, x, 1) == big(2)^70
    # the same with factors that cannot be evaluated exactly: 2^70 e and 2^70 log(2)
    @test value(exp(x) * (2x - 2)^70 / (x - 1)^70, x, 1) ≈ 2.0^70 * exp(1)
    @test value(log(x + 1) * (2x - 2)^70 / (x - 1)^70, x, 1) ≈ 2.0^70 * log(2)
    # 2^130 does not fit in an Int128, so this must throw rather than wrap around
    @test_throws OverflowError value((2x - 2)^130 / (x - 1)^130, x, 1)
    # products of these denominators do not fit in an Int64
    n = Int64(10)^10
    @test value(1 / (x + n)^2, x, 0) == 1 // big(n)^2
    @test value(1 / (x + n) + 1 / (x + n + 1), x, 0) == 1 // big(n) + 1 // (big(n) + 1)
    # (x + 2^32)^2 - x^2 - 2^33 x = 2^64, which `expand` reports as zero in Int64
    @test value((x + Int64(2)^32)^2 - x^2 - Int64(2)^33 * x, x, 0) == big(2)^64
end

@testset "Symbolic parameters" begin
    iszero_difference(u, v) =
        isequal(SymbolicUtils.unwrap_const(SymbolicUtils.simplify(u - v; expand = true)), 0)
    @test iszero_difference(value(((x + y)^3 - y^3) / x, x, 0), 3y^2)
    @test iszero_difference(value((log(x + y) - log(y)) / x, x, 0), 1 / y)
    @test iszero_difference(value((x^2 + 2x * y) / x, x, 0), 2y)
    # constants left by a cancelled parameter still widen: 2^35 * 2^35 must not wrap to 0
    g1 = (Int64(2)^35 * x * y) / (x * y + x^2 * y) + x
    g2 = (Int64(2)^35 * x * y) / (x * y + 2 * x^2 * y) + x
    @test value(g1 * g2, x, 0) == big(2)^70
    n = big(10)^10
    q1 = (x * y) / (Int64(10)^10 * x * y + x^2 * y) + x
    q2 = (x * y) / ((Int64(10)^10 + 1) * x * y + x^2 * y) + x
    @test value(q1 * q2, x, 0) == 1 // (n * (n + 1))
    @test value(q1 + q2, x, 0) == 1 // n + 1 // (n + 1)
    @test !(SymbolicLimits.mul((2y) / y, SymbolicLimits.exact(3)) isa SymbolicUtils.BasicSymbolic)
end

@testset "Floating point numbers" begin
    # 0.5 is exact, so the singularity is removable
    @test value((x^2 - 0.25) / (x - 0.5), x, 0.5) == 1
    # 0.1^2 != 0.01 in Float64: whether the numerator vanishes cannot be decided
    for side in (:left, :right, :both)
        @test_throws ArgumentError value((x^2 - 0.01) / (x - 0.1), x, 0.1, side)
    end
    @test_throws ArgumentError value((x - 0.1) / (x^2 - 0.01), x, 0.1, :right)
    @test_throws ArgumentError value((x^2 - 0.01) / (x^3 - 0.001), x, 0.1, :right)
    @test_throws ArgumentError value(1 / (x^2 - 0.01), x, 0.1, :right)
    @test_throws ArgumentError value(log(x^2 - 0.01), x, 0.1, :right)
    @test_throws ArgumentError value(exp(-(x^2 - 0.01) / (x - 0.1)^2), x, 0.1, :right)
    # without a vanishing divisor the rounding residue is harmless, and must not throw
    v, assumptions = limit(x^2 - 0.01, x, 0.1)
    @test abs(v) < 1.0e-15
    @test all(a -> a === true, assumptions)
    @test abs(value((x^2 - 2) / (x + 1), x, sqrt(2))) < 1.0e-15
    @test value(exp(x^2 - 2), x, sqrt(2)) ≈ 1
    # a residue in a subterm that a dominant term absorbs must not throw
    @test value(1 / (((x + 0.1)^2 - 0.01) * (x + 1.0) + 5.0), x, 0.0) ≈ 0.2
    @test value(log(((x + 0.1)^2 - 0.01) * (x + 1.0) + exp(1.0)), x, 0.0) ≈ 1.0
    # nor may a cancelled intermediate power in a series composition
    @test value(
        (1 / (1 + 0.1x + 0.3x^2 - 0.45x^3) - 1.0 + 0.1x + 0.29x^2 - 0.509x^3) / x^5,
        x, 0.0, :right
    ) == -Inf
    # smooth inputs well above rounding noise must not throw either
    @test value(1 / (x^2 - 0.99999999), x, 1.0) ≈ 1.0e8 rtol = 1.0e-6
    @test value(1 / (x^2 - 0.9997f0), x, 1.0f0) ≈ 1 / (1 - Float64(0.9997f0)) rtol = 1.0e-3
    @test value(1 / (x^2 - 0.5f0), x, 1.0f0) == 2
    @test value(1 / (x^2 - Float16(0.5)), x, Float16(1)) == 2
    # the zero test still distinguishes zero from nonzero for small floats
    @test SymbolicLimits.zero_equivalence((x^2 - 1.0f0) / (x - 1.0f0) - (x + 1.0f0), Set{Any}())
    @test !SymbolicLimits.zero_equivalence((x^2 - 1.0f0) / (x - 1.0f0) - (x + 2.0f0), Set{Any}())
    @test !SymbolicLimits.zero_equivalence(0.9997f0 + exp(x) - (1.0f0 - 1 / exp(x))^2, Set{Any}())
    @test SymbolicLimits.zero_equivalence(
        (x^2 - Float16(1)) / (x - Float16(1)) - (x + Float16(1)), Set{Any}()
    )
end

@testset "Unchanged behavior" begin
    @test value((x^2 + 1) / (x + 2), x, 0) == 1 // 2
    @test value((2x^2 + 1) / (x^2 - x), x, Inf) == 2
    @test value(1 / x, x, 0, :left) == -Inf
    @test value(1 / x, x, 0, :right) == Inf
    @test_throws ArgumentError value(1 / x, x, 0)
    @test_throws ErrorException value((sqrt(x) - 1) / (x - 1), x, 1)
end
