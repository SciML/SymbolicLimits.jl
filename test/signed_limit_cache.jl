using SymbolicLimits, SymbolicUtils, Test

const G = SymbolicLimits.Gruntz
@syms x::Real y::Real

function with_cache(f)
    symbols = Dict{SymbolicUtils.BasicSymbolic, Int}()
    return SymbolicLimits.with(SymbolicLimits._GRUNTZ_SYMBOLS => symbols) do
        xa, ya = G.leafatom(x), G.leafatom(y)
        G.with_context(G.Cond[], Dict{String, G.Sum}(), false, xa) do
            f(xa, ya, G.CONTEXT[].limit_cache)
        end
    end
end

@testset "repeated sublimit" begin
    for (expr, expected) in (
            (exp(x + exp(-x)) - exp(x), 1),
            (x^7 / exp(x), 0),
            (log(x + exp(x)) / x, 1),
            (exp(-x) - exp(-x - exp(-x)), 0),
        )
        with_cache() do xa, _, cache
            e = G.from_term(expr)
            key = (G.skey(e), xa.key)
            @test isempty(cache)
            value = G.limitinf(e, xa)
            @test G.ratconst(value) == expected
            @test cache[key] === value
            @test G.limitinf(e, xa) === value
            @test G.lim_equal(G._limitinf(e, xa), value)
        end
        @test limit(expr, x, Inf) == (expected, Set{Any}())
    end
end

@testset "second variable" begin
    expr = exp(-x) + exp(-y)
    with_cache() do xa, ya, cache
        e = G.from_term(expr)
        for (var, remaining) in ((xa, y), (ya, x), (xa, y), (ya, x))
            value = G.limitinf(e, var)
            @test G.skey(value) == G.skey(G.from_term(exp(-remaining)))
            @test cache[(G.skey(e), var.key)] === value
        end
        @test !G.lim_equal(G.limitinf(e, xa), G.limitinf(e, ya))
    end
end

@testset "fresh solves" begin
    expr = exp(x + exp(-x)) - exp(x)
    for _ in 1:2
        @test limit(expr, x, Inf) == (1, Set{Any}())
        @test G.CONTEXT[].limit_cache === nothing
        @test G.CONTEXT[].sign_cache === nothing
    end
    with_cache() do xa, _, outer
        G.limitinf(G.from_term(expr), xa)
        @test !isempty(outer)
        with_cache() do _, _, inner
            @test inner !== outer
            @test isempty(inner)
        end
        @test G.CONTEXT[].limit_cache === outer
    end
end

@testset "two-sided assumptions" begin
    for (expr, expected) in ((x, 0), (x^2, 0), (exp(x), 1), (log(1 + x^2), 0), (x / (exp(x) + 1), 0))
        left, right = map((-1, 1)) do direction
            substituted = SymbolicUtils.substitute(expr, Dict(x => direction / x))
            limit(substituted, x, Inf)
        end
        @test left == (expected, Set{Any}())
        @test right == left
        @test limit(expr, x, 0, :both) == right
    end
    for (v, p) in ((x, y), (y, x), (x, y))
        value, assumptions = limit(sin(v) / sin(p * v), v, 0, :both)
        @test isequal(value, 1 / p)
        @test string.(collect(assumptions)) == ["$p != 0"]
    end
end

@testset "signed zero" begin
    with_cache() do xa, _, cache
        for _ in 1:2
            for (expr, expected, direction) in ((exp(-x), 0, 1), (-exp(-x), 0, -1), (-1 / exp(-x), -Inf, -1))
                e = G.from_term(expr)
                value = G.limitinf(e, xa)
                @test value isa G.Infinity ? G.signof(value) * Inf == expected : G.ratconst(value) == expected
                @test G.sgn(e, xa) == direction
                @test cache[(G.skey(e), xa.key)] === value
            end
        end
    end
end

@testset "failing sublimit" begin
    expr = exp(x) + sin(x)
    @test limit(expr, x, Inf) == (Inf, Set{Any}())
    oscillating = exp(-x) + sin(x)
    @test_throws ArgumentError limit(oscillating, x, Inf)
    with_cache() do xa, _, cache
        growing = G.from_term(expr)
        for _ in 1:2
            value = G.limitinf(growing, xa)
            @test G.signof(value) == 1
            @test cache[(G.skey(growing), xa.key)] === value
            for arg in (oscillating, sin(x))
                e = G.from_term(arg)
                @test_throws G.GruntzError G.limitinf(e, xa)
                @test !haskey(cache, (G.skey(e), xa.key))
            end
        end
    end
end
