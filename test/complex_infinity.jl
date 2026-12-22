using SymbolicLimits, SymbolicUtils, Test
using SpecialFunctions: cosint

const G = SymbolicLimits.Gruntz

function kind(f, args...; kw...)
    try
        G.gruntz_limit(f, args...; kw...)
    catch err
        return err.kind
    end
    return nothing
end

@testset "Infinite limits in a complex direction" begin
    # cosint(x) at 0⁻ is -∞ + iπ
    @test kind(:(cosint(x)), :x, 0; dir = :-) === :complex_infinity
    @test kind(:(x^(-sqrt(2))), :x, 0; dir = :-) === :complex_infinity
    @test kind(:(acosh(-x)), :x) === :complex_infinity
    # atan of an argument that tends to i
    @test kind(:(atan(im + 1 / x)), :x) === :complex_infinity
    @test kind(:(log(x)), :x, 0; dir = :-) === :complex_infinity
end

@testset "Operation names are inferred as Symbol" begin
    @test Base.return_types(G.opname, (Function,)) == [Symbol]
end

@testset "SymbolicLimits error text" begin
    @syms x::Real
    @test_throws "in a direction of the complex plane" limit(cosint(x), x, 0, :left)
end
