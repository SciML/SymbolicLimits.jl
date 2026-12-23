using SymbolicLimits, SymbolicUtils
using Test
const G = SymbolicLimits.Gruntz

# √2 as a constant that prints as `name`
struct NamedRoot{name} <: AbstractIrrational end
Base.show(io::IO, ::NamedRoot{name}) where {name} = print(io, name)
Base.BigFloat(::NamedRoot; precision = Base.precision(BigFloat)) = sqrt(BigFloat(2; precision))
Base.Float64(::NamedRoot) = sqrt(2.0)
Base.Float32(::NamedRoot) = sqrt(2.0f0)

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

# The value at a = 1 of the limit of `ex` for z -> Inf. The free parameter a avoids the sign of
# a `NamedRoot`, which cannot be certified.
function limit_at_one(ex)
    r = G.gruntz_limit(ex, :z, Inf)
    return Core.eval(Module(), Expr(:let, :(a = 1), r))
end

@testset "Constants that print like an expression" begin
    γ = Base.MathConstants.eulergamma
    product = G.mulS(G.from_number(γ), G.from_number(π))
    @syms x::Real a::Real
    # The keys of γ * π with and without the parentheses of constants
    for name in (Symbol("γ()^1//1*L:π"), Symbol("γ^1//1*L:π"))
        c = NamedRoot{name}()
        @test G.skey(product) != G.skey(G.from_number(c))
        @test limit_at_one(:(a + $π * $γ - $c + 1 / z)) ≈ 1 + π * γ - sqrt(2)
        γπ = SymbolicUtils.term(*, π, γ; type = Real)
        @test !isequal(limit(a + γπ - c + 1 / x, x, Inf)[1], a)
    end
end

@testset "Constants that print like another constant or an internal name" begin
    γ, c = Base.MathConstants.eulergamma, NamedRoot{:γ}()
    @test limit_at_one(:(a + $c - $γ + 1 / z)) ≈ 1 + sqrt(2) - γ
    @test limit_at_one(:(a + $c - $c + 1 / z)) == 1
    @test limit_at_one(:(a + $(NamedRoot{:im}()) + im + 1 / z)) ≈ 1 + sqrt(2) + im
    w = NamedRoot{:__gruntz_w__}()
    @test limit_at_one(:((a + $w) * exp(-z) / (exp(-z) + exp(-2 * z)))) ≈ 1 + sqrt(2)
    for name in (:im, :__gruntz_w__)
        keys = [G.constatom(NamedRoot{name}()).key, G.constatom(Irrational{name}()).key, G.leafatom(name).key]
        @test allunique([keys; G.IM_ATOM.key; G.WLEAF.key])
    end
end
