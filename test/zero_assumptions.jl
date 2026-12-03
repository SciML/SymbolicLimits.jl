using SymbolicLimits, SymbolicUtils, Test
using TermInterface: operation, arguments, iscall

@testset "zero-equivalence assumptions" begin
    @syms x::Real
    identity = (x + 1) * (x + 2) - x^2 - 3x - 2
    value, assumptions = limit(identity, x, Inf)
    @test isequal(value, 0)
    @test !(false in assumptions)

    assumptions = Set{Any}()
    @test SymbolicLimits.zero_equivalence(identity, assumptions)
    @test isempty(assumptions)

    assumptions = Set{Any}()
    @test !SymbolicLimits.zero_equivalence(x, assumptions)
    predicate = only(assumptions)
    @test predicate isa SymbolicUtils.BasicSymbolic
    @test operation(predicate) === (!=)
    @test isequal(first(arguments(predicate)), x)
    for (value, expected) in ((1, true), (0, false))
        substituted = substitute(predicate, Dict(x => value))
        result = iscall(substituted) ?
            operation(substituted)(unwrap_const.(arguments(substituted))...) :
            unwrap_const(substituted)
        @test result === expected
    end

    assumptions = Set{Any}()
    heuristic_identity = exp(log(x)) - x
    @test SymbolicLimits.zero_equivalence(heuristic_identity, assumptions)
    predicate = only(assumptions)
    @test predicate isa SymbolicUtils.BasicSymbolic
    @test operation(predicate) === (==)
    @test isequal(first(arguments(predicate)), heuristic_identity)
end
