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
    @test kind(:(x + im), :x) === :complex_infinity
    @test G.gruntz_limit(:(x + im / x), :x, Inf) == Inf
    @test kind(:(x + im * sin(x)), :x) === :nolimit
end

@testset "Pole of atan in a series" begin
    x, w = G.leafatom(:x), G.WLEAF
    # (-1)^(1/2), as a base atom: its square is -1
    root = G.monoS(G.Mono([G.baseatom(G.constS(-1)) => G.Q(1 // 2)]), G.Q(1))
    a = G.PS(Dict(G.EX0 => root, G.EX1 => G.oneS()), G.HUGE_P)
    err = @test_throws G.GruntzError G.atanPS(a, x, G.Q(4))
    @test err.value.kind === :complex_infinity
    @test err.value.msg == G.ATAN_POLE_MSG
end

@testset "Complex infinity in parameter cases" begin
    cases = G.gruntz_cases(:(a * cosint(x)), :x, 0; dir = :-)
    @test cases[:a => 0].second == 0
    for v in (1, -1)
        err = cases[:a => v].second
        @test err isa G.GruntzError
        @test err.kind === :complex_infinity
    end
    e(msg) = G.GruntzError(msg, :complex_infinity)
    @test G.same_value(e("one"), e("one"))
    @test !G.same_value(e("one"), e("two"))
end

@testset "Operation names are inferred as Symbol" begin
    @test Base.return_types(G.opname, (Function,)) == [Symbol]
end

@testset "SymbolicLimits error text" begin
    @syms x::Real
    @test_throws "in a direction of the complex plane" limit(cosint(x), x, 0, :left)
end
