using SymbolicLimits, SymbolicUtils, Test
using TermInterface: operation, arguments, iscall

function evaluate(expr)
    return iscall(expr) ? operation(expr)(evaluate.(arguments(expr))...) : unwrap_const(expr)
end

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
        @test evaluate(substitute(predicate, Dict(x => value))) === expected
    end

    assumptions = Set{Any}()
    heuristic_identity = exp(log(x)) - x
    @test SymbolicLimits.zero_equivalence(heuristic_identity, assumptions)
    predicate = only(assumptions)
    @test predicate isa SymbolicUtils.BasicSymbolic
    @test operation(predicate) === (==)
    @test isequal(first(arguments(predicate)), heuristic_identity)
end

@testset "limit assumptions use caller variables" begin
    @syms x::Real a::Real
    expr = x + a
    caller_variables = SymbolicUtils.search_variables(expr)
    for (point, side, expected, sample) in (
            (0, :both, a, nothing), (-2, :left, a - 2, -2.01), (-2, :right, a - 2, -1.99),
            (Inf, :left, Inf, 16), (-Inf, :right, -Inf, -16),
        )
        value, assumptions = limit(expr, x, point, side)
        @test isequal(value, expected)
        @test all(assumptions) do predicate
            issubset(SymbolicUtils.search_variables(predicate), caller_variables)
        end
        if sample !== nothing
            @test all(assumptions) do predicate
                evaluate(substitute(predicate, Dict(x => sample, a => 1))) === true
            end
        end
    end

    _, assumptions = limit(a * x, x, Inf)
    @test any(assumptions) do predicate
        iscall(predicate) && operation(predicate) === (!=) &&
            isequal(first(arguments(predicate)), a) && iszero(unwrap_const(last(arguments(predicate))))
    end
end

@testset "zero-equivalence assumption variants" begin
    for T in (SymbolicUtils.SymReal, SymbolicUtils.SafeReal, SymbolicUtils.TreeReal)
        @testset "$T" begin
            a = SymbolicUtils.Sym{T}(:a; type = Real)
            assumptions = Set{Any}()
            @test !SymbolicLimits.zero_equivalence(a, assumptions)
            predicate = only(assumptions)
            @test predicate isa SymbolicUtils.BasicSymbolic{T}
            for (value, expected) in ((0, false), (1, true))
                @test evaluate(substitute(predicate, Dict(a => value))) === expected
            end
        end
    end
end
