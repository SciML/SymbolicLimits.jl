using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real

value(args...) = limit(args...)[1]

@testset "Removable singularities of rational functions (issue 67)" begin
    for (f, a, expected) in (
            ((x^2 - 1) / (x - 1), 1, 2),
            ((x^3 - 8) / (x^2 - 4), 2, 3),
            ((x^2 - 4) / (x^2 - 5x + 6), 2, -4),
            ((x^4 - 1) / (x - 1), 1, 4),
        )
        @test value(f, x, a) ≈ expected
        @test value(f, x, a, :left) ≈ expected
        @test value(f, x, a, :right) ≈ expected
    end
end

@testset "Removable singularities at exact rational points" begin
    p = 10 // 7
    f = (x^6 - p^6)^2 / (x - p)
    g = ((x - 5 // 2)^4 - (11 // 6)^4) / ((x + 5 // 2)^4 - (19 // 6)^4)
    for direction in ((:left,), (:right,), ())
        @test value(f, x, p, direction...) == 0
        @test value(g, x, 2 // 3, direction...) ≈ -1331 // 6859
    end
end

# (x - a)^m (x + 5) / ((x - a)^n (x + 7)), expanded so that the common factor is hidden
@testset "Multiplicity $m over $n at $a" for a in (1, -3 // 2), m in 1:3, n in 1:3
    num = SymbolicUtils.expand((x - a)^m * (x + 5))
    den = SymbolicUtils.expand((x - a)^n * (x + 7))
    c = (a + 5) // (a + 7) # positive at both points
    right = m > n ? 0 : m == n ? c : Inf
    left = m > n ? 0 : m == n ? c : isodd(n - m) ? -Inf : Inf
    @test value(num / den, x, a, :right) ≈ right
    @test value(num / den, x, a, :left) ≈ left
    if m >= n
        @test value(num / den, x, a) ≈ right
    elseif isodd(n - m)
        @test_throws ArgumentError value(num / den, x, a)
    end
end
