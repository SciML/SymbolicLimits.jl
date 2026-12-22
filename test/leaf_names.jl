using SymbolicLimits
using Test
const G = SymbolicLimits.Gruntz

# √2 as a constant that prints like the key of γ * π
struct ProductNamed <: AbstractIrrational end
Base.show(io::IO, ::ProductNamed) = print(io, "γ()^1//1*L:π")
Base.BigFloat(::ProductNamed; precision = Base.precision(BigFloat)) = sqrt(BigFloat(2; precision))
Base.Float64(::ProductNamed) = sqrt(2.0)
Base.Float32(::ProductNamed) = sqrt(2.0f0)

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

@testset "Constants that print like an expression" begin
    γ, c = Base.MathConstants.eulergamma, ProductNamed()
    product = G.mulS(G.from_number(γ), G.from_number(π))
    @test G.skey(product) != G.skey(G.from_number(c))
    r = G.gruntz_limit(:(a + $π * $γ - $c + 1 / z), :z, Inf)
    @test r != :a
    at_one = Core.eval(Module(), Expr(:let, :(a = 1), r))
    @test at_one ≈ 1 + π * γ - sqrt(2)
end
