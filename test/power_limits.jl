using Test, SymbolicLimits, SymbolicUtils

@syms x::Real

@testset "Finite limits of positive integer powers" begin
    p = 10001 // 10000
    offset = 1 // 10007
    quartic = x^4 + offset
    expected = big(p)^4 + offset
    quotient = x^4 / (x + offset)
    expected_quotient = big(p)^4 / (big(p) + offset)
    r = 100001 // 100000
    q = 10 // 7
    rational_cancellation = (x^6 - q^6)^2 / (x - q)
    a = 1.1
    float_cancellation = ((a + x^2)^5 - (a + x^3) * (a + x^4)^4) / x
    for side in (:left, :right, :both)
        @test limit(10 * x^18, x, 10, side)[1] == 1.0e19
        @test limit(x^18 + 90 * x^17, x, 10, side)[1] == 1.0e19
        @test abs(limit(quartic, x, p, side)[1] - expected) <= 8 * eps(Float64)
        @test abs(limit(quotient, x, p, side)[1] - expected_quotient) <= 8 * eps(Float64)
        @test limit(rational_cancellation, x, q, side)[1] == 0
        @test limit(float_cancellation, x, 0, side)[1] == 0
        @test limit(x^10, x, 10, side)[1] == 1.0e10
        @test limit(x^19, x, 10, side)[1] == 1.0e19
        @test abs(limit(x^4, x, r, side)[1] - big(r)^4) <= 8 * eps(Float64)
    end
    @test limit(rational_cancellation, x, q)[1] == 0

    largest = typemax(Int)
    @test SymbolicLimits.get_series_term((largest + x)^2, x, nothing, 1, Set{Any}()) == 2 * big(largest)
end
