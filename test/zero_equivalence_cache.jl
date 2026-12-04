using SymbolicLimits, SymbolicUtils, Test

struct CountedZero <: Number
    simplifications::Base.RefValue{Int}
end

struct CountedBasis{T}
    exponent::T
    exponentiations::Base.RefValue{Int}
end

function Base.exp(basis::CountedBasis)
    basis.exponentiations[] += 1
    return exp(basis.exponent)
end

Base.iszero(::CountedZero) = true
function SymbolicUtils.simplify(value::CountedZero; expand = false)
    value.simplifications[] += 1
    return value
end

@testset "literal zero bypasses simplification" begin
    simplifications = Ref(0)
    @test SymbolicLimits.zero_equivalence(CountedZero(simplifications), Set{Any}())
    @test simplifications[] == 0
end

@testset "zero-equivalence cache" begin
    @syms x::Real
    evaluations = Ref(0)
    function counted(arg)
        evaluations[] += 1
        return arg
    end
    for (arg, result) in ((x, false), (0, true))
        expr = term(counted, arg; type = Real)
        uncached = Set{Any}()
        @test SymbolicLimits.zero_equivalence(expr, uncached) === result
        @test !isempty(uncached)
        evaluations[] = 0

        assumptions = SymbolicLimits.LimitAssumptions()
        @test SymbolicLimits.zero_equivalence(expr, assumptions) === result
        @test isequal(assumptions.recorded, uncached)
        first_evaluations = evaluations[]
        @test first_evaluations > 0

        empty!(assumptions.recorded)
        @test SymbolicLimits.zero_equivalence(expr, assumptions) === result
        @test isequal(assumptions.recorded, uncached)
        @test evaluations[] == first_evaluations

        @test SymbolicLimits.zero_equivalence(expr, SymbolicLimits.LimitAssumptions()) === result
        @test evaluations[] == 2 * first_evaluations
    end
end

@testset "Series basis zero-equivalence cache" begin
    @syms ω::Real η::Real z::Real
    expr = ω - exp(z)
    exponentiations = Ref(0)
    basis = CountedBasis(z, exponentiations)
    assumptions = SymbolicLimits.LimitAssumptions()
    @test SymbolicLimits.get_leading_exponent(expr, ω, basis, assumptions) === Inf
    @test exponentiations[] == 1
    recorded = copy(assumptions.recorded)
    @test !isempty(recorded)

    empty!(assumptions.recorded)
    @test SymbolicLimits.get_leading_exponent(expr, ω, basis, assumptions) === Inf
    @test isequal(assumptions.recorded, recorded)
    @test exponentiations[] == 1

    @test SymbolicLimits.get_leading_exponent(expr, ω, 2z, assumptions) == 0
    @test SymbolicLimits.get_leading_exponent(expr, η, basis, assumptions) == 0
    @test SymbolicLimits.get_leading_exponent(expr, ω, basis, assumptions) === Inf
end

@testset "MRV probes and literal zeros" begin
    @syms x::Real
    for candidates in ([x], [exp(x), x], [exp(log(x)), x], [exp(log(x))], [exp(x)])
        uncached = Set{Any}()
        expected = any(candidate -> SymbolicLimits.zero_equivalence(candidate - x, uncached), candidates)
        assumptions = SymbolicLimits.LimitAssumptions()
        @test SymbolicLimits.is_mrv_member(x, candidates, assumptions) === expected
        @test isequal(assumptions.recorded, uncached)
    end

    for zero in (0, -0.0, x - x)
        assumptions = SymbolicLimits.LimitAssumptions()
        @test SymbolicLimits.zero_equivalence(zero, assumptions)
        @test isempty(assumptions.zero_cache)
    end
end
