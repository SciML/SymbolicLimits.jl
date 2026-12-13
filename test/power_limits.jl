using Test, SymbolicLimits, SymbolicUtils

@syms x::Real

@testset "Finite limits of positive integer powers" begin
    p = Int64(10001) // 10000
    offset = Int64(1) // 10007
    # Keep the public limits within the coefficient range of polynomial expansion.
    p_float, offset_float = Float64(p), Float64(offset)
    quartic = x^4 + offset_float
    expected = big(p)^4 + offset
    quotient = x^4 / (x + offset_float)
    expected_quotient = big(p)^4 / (big(p) + offset)
    r = Int64(100001) // 100000
    r_float = Float64(r)
    expected_power = big(r)^4
    q = 10 // 7
    rational_cancellation = (x^6 - q^6)^2 / (x - q)
    a = 1.1
    float_cancellation = ((a + x^2)^5 - (a + x^3) * (a + x^4)^4) / x
    for side in (:left, :right, :both)
        @test limit(10 * x^18, x, 10, side)[1] == 1.0e19
        @test limit(x^18 + 90 * x^17, x, 10, side)[1] == 1.0e19
        @test abs(limit(quartic, x, p_float, side)[1] - expected) <= 8 * eps(Float64)
        @test abs(limit(quotient, x, p_float, side)[1] - expected_quotient) <= 8 * eps(Float64)
        @test abs(limit(x^4 / (x + offset), x, p, side)[1] - expected_quotient) <= 8 * eps(Float64)
        @test limit(rational_cancellation, x, q, side)[1] == 0
        @test limit(float_cancellation, x, 0, side)[1] == 0
        @test limit(x^10, x, 10, side)[1] == 1.0e10
        @test limit(x^19, x, 10, side)[1] == 1.0e19
        @test abs(limit(x^4, x, r_float, side)[1] - expected_power) <= 8 * eps(Float64)
    end
    @test limit(rational_cancellation, x, q)[1] == 0
    @test limit((UInt(5) + x)^2 - (1 + x), x, 0, :right)[1] === 24.0
    @test limit((UInt(5) + x)^2 * (x - 1), x, 0, :right)[1] === -25.0

    series_term(expr, i) = SymbolicLimits.get_series_term(expr, x, nothing, i, Set{Any}())
    @test series_term((p + x)^4 + offset, 0) == expected
    @test series_term((r + x)^4, 0) == expected_power
    @test series_term((UInt(5) + x)^2 - (1 + x), 0) == 24
    @test series_term((UInt(5) + x)^2 * (x - 1), 0) == -25

    largest = typemax(Int)
    @test series_term((largest + x)^2, 1) == 2 * big(largest)
end

@testset "Finite polynomial cancellation" begin
    a = 0.25 + eps(Float64)
    b = 3a
    f(x) = (1 + a * x)^15 - (1 + b * x)^5
    expr = (f(x) - f(-x)) / x^2
    for side in (:left, :right)
        @test limit(expr, x, 0, side)[1] == 0
    end
end
