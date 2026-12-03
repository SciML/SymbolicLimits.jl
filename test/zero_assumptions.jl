using SymbolicLimits, SymbolicUtils, Test

@testset "zero-equivalence assumptions" begin
    @syms x::Real
    identity = (x + 1) * (x + 2) - x^2 - 3x - 2
    value, assumptions = limit(identity, x, Inf)
    @test isequal(value, 0)
    @test !(false in assumptions)

    assumptions = Set{Any}()
    @test SymbolicLimits.zero_equivalence(identity, assumptions)
    @test isempty(assumptions)
end
