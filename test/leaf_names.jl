using SymbolicLimits
using Test
const G = SymbolicLimits.Gruntz

@testset "Names that contain key separators" begin
    # Without escaping, each name reads as the expression it is compared with.
    for (name, ex) in (
            "a^1//1*L:b" => :(a * b), "a^2//1" => :(a^2),
            "a^1//1+1//1*L:b" => :(a + b),
        )
        c = Symbol(name)
        @test G.gruntz_limit(:($ex - $c + 1 / z), :z, Inf) != 0
        @test G.gruntz_limit(:(sin($ex) - sin($c) + 1 / z), :z, Inf) != 0
        @test G.gruntz_limit(:($c - $c + 1 / z), :z, Inf) == 0
        # The sign of a * b, a^2 or a + b says nothing about the sign of c.
        signs = [:a => :positive, :b => :positive]
        @test G.gruntz_limit(:($ex * z), :z, Inf; signs) == Inf
        @test_throws G.GruntzError G.gruntz_limit(:(($ex - $c) * z), :z, Inf; signs)
    end
    keys = [G.leafatom(Symbol(n)).key for n in ("a*b", "a\\*b", "a\\\\*b", "a", "a()")]
    @test allunique(keys)
end

@testset "Symbols named like constants" begin
    for c in (Base.MathConstants.eulergamma, Base.MathConstants.catalan, Base.MathConstants.golden)
        s = Symbol(string(c))
        @test G.gruntz_limit(:($s - $c + 1 / z), :z, Inf) != 0
        @test G.gruntz_limit(:($s * z), :z, Inf; signs = [s => :negative]) == -Inf
        @test G.gruntz_limit(:($c - $c + 1 / z), :z, Inf) == 0
    end
    @test G.gruntz_limit(:(__gruntz_w__ + 1 / z), :z, Inf) == :__gruntz_w__
    # The names pi and π mean the constant.
    @test G.gruntz_limit(:((pi - $π) * z), :z, Inf) == 0
    @test G.gruntz_limit(:((π - $π) * z), :z, Inf) == 0
end
