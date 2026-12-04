using SymbolicLimits, SymbolicUtils, Test
@syms x::Real
c = SymbolicUtils.term(identity, pi; type = Real)
expr = c / x
@testset "pole endpoints" begin
    for (point, side, expected) in ((0.0, :left, -Inf), (-0.0, :right, Inf), (-Inf, :right, -0.0), (Inf, :left, 0.0))
        value, assumptions = limit(expr, x, point, side)
        @test value === expected && isempty(assumptions)
    end
    @test_throws ArgumentError limit(expr, x, 0, :both)
    @test_throws ArgumentError limit(x / c, x, nextfloat(0.0))
end
