using SymbolicLimits, SymbolicUtils
using SymbolicLimits: Gruntz
using Test

@testset "Monomial keys" begin
    a, b = Gruntz.leafatom(:a), Gruntz.leafatom(:b)
    q = Gruntz.Q(1)
    ab = Gruntz.Mono([a => q, b => q])
    ab_again = Gruntz.mono(Dict(b => q, a => q))
    # This single leaf prints like the product of the two leaves.
    one_leaf = Gruntz.Mono([Gruntz.leafatom(Symbol("a^1//1*L:b")) => q])
    a_squared_b = Gruntz.Mono([a => 2q, b => q])
    terms = Dict(ab => 1, one_leaf => 2, a_squared_b => 3)
    @test length(terms) == 3
    @test terms[ab_again] == 1
    @test terms[one_leaf] == 2
    @test terms[a_squared_b] == 3

    product_sum = Gruntz.monoS(ab, q)
    leaf_sum = Gruntz.monoS(one_leaf, q)
    @test length(Set((product_sum, leaf_sum))) == 2
    @test length(Set((Gruntz.Ex(q, product_sum), Gruntz.Ex(q, leaf_sum)))) == 2
end

@testset "Numeric signs and precision" begin
    log_two = Gruntz.funatom(:log, [Gruntz.constS(2)])
    log_three = Gruntz.funatom(:log, [Gruntz.constS(3)])
    below = big"693147180559945309417232121458176568" // big(10)^36
    above = below + 1 // big(10)^36
    positive = Gruntz.subS(Gruntz.atomS(log_two), Gruntz.constS(below))
    negative = Gruntz.subS(Gruntz.atomS(log_two), Gruntz.constS(above))
    well_separated = Gruntz.subS(Gruntz.atomS(log_three), Gruntz.atomS(log_two))
    setprecision(BigFloat, 64) do
        @test Gruntz.low_precision_log_sign(well_separated) == 1
        @test Gruntz.low_precision_log_sign(positive) === nothing
        @test Gruntz.low_precision_log_sign(negative) === nothing
    end
    setprecision(BigFloat, 256) do
        Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, Gruntz.WLEAF) do
            @test Gruntz.csign(positive) == 1
            @test Gruntz.csign(negative) == -1
            @test Gruntz.csign(positive) == 1
            @test Gruntz.numval(log_two) < Gruntz.numval(log_three)
            setprecision(BigFloat, 96) do
                @test precision(Gruntz.numval(log_two)) == 96
            end
            @test precision(Gruntz.numval(log_two)) == 256
        end
    end
end

@testset "Limits with distinct same-named symbols" begin
    @syms x::Real a::Real
    real_x = x
    @syms x::BigFloat
    @test isequal(limit(real_x + x, real_x, 0), (x, Set{Any}()))
    @test isequal(limit(real_x + x, x, 0), (real_x, Set{Any}()))

    for (p, expected) in ((3, 5), (7, 7), (3, 5))
        @test limit((p^real_x + 5^real_x)^(1 / real_x), real_x, Inf) == (expected, Set{Any}())
    end
    for p in (a, x, a)
        @test isequal(limit(sin(p * real_x) / real_x, real_x, 0), (p, Set{Any}()))
    end
end
