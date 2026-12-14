using SymbolicLimits, SymbolicUtils, Test

const G = SymbolicLimits.Gruntz
@syms x::Real y::Real

SymbolicLimits.with(SymbolicLimits._GRUNTZ_SYMBOLS => Dict{SymbolicUtils.BasicSymbolic, Int}()) do
    xa = G.leafatom(x)
    @testset "literal zero bypasses simplification" begin
        G.with_context(G.Cond[], Dict{String, G.Sum}(), true, xa) do
            for value in (0, -0.0, x - x)
                @test G.zerostate(G.from_term(value)) === true
                @test isempty(G.CONTEXT[].sign_cache)
                @test isempty(G.CONTEXT[].limit_cache)
            end
        end
    end

    @testset "zero-equivalence cache" begin
        # A parameter can vanish in one case and be nonzero in the next.
        # The sign cache belongs to the case, and callers get a private copy.
        p = G.from_term(y)
        key = (G.skey(p), true)
        for (relation, expected) in ((:>, [1]), (:(==), [0]), (:<, [-1]), (:>, [1]))
            conditions = [G.Cond(p, relation)]
            G.with_context(conditions, Dict{String, G.Sum}(), true, xa) do
                cache = G.CONTEXT[].sign_cache
                @test isempty(cache)
                @test G.zerostate(p) === iszero(only(expected))
                entry = cache[key]
                @test entry == expected
                @test G._possible_signs(p, true) == expected
                empty!(G.possible_signs(p))
                @test G.possible_signs(p) == expected
                @test cache[key] === entry
                @test G.zerostate(p) === iszero(only(expected))
                @test G.CONTEXT[].conds == [G.Cond(p, relation)]
            end
        end
    end

    @testset "MRV probes and literal zeros" begin
        for (candidates, expected) in (
                ([x], true), ([exp(x), x], true), ([exp(log(x)), x], true),
                ([exp(log(x))], true), ([exp(x)], false),
            )
            probe() = any(candidate -> xa in G.mrv(G.from_term(candidate), xa), candidates)
            @test probe() == expected
            G.with_context(G.Cond[], Dict{String, G.Sum}(), true, xa) do
                @test probe() == expected
                @test probe() == expected
            end
        end
    end
end
