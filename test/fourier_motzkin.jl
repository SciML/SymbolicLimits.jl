using SymbolicLimits, Test

const G = SymbolicLimits.Gruntz
const Q = G.Q

row(k, strict = true; a...) = G.Ineq(Dict{String, Q}(String(u) => Q(t) for (u, t) in a), Q(k), strict)

# 0 < a_i + h < 1 for 23 variables a_i, and h > 0, k > 0. Eliminating h first gives
# 24 * 24 + 1 rows; eliminating each a_i first gives one row each.
const IDS = (2, 1, 3, 4, 5, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31)

function strip_rows(ids)
    rows = [row(0; h = 1), row(0; k = 1)]
    for i in ids
        a = Symbol(:a, i)
        push!(rows, row(0; a => 1, :h => 1), row(1; a => -1, :h => -1))
    end
    return rows
end

@testset "Elimination order" begin
    for ids in (IDS, reverse(IDS))
        rows = strip_rows(ids)
        @test G.feasible(rows)
        # h < 0 contradicts h > 0; the h row comes first, so the order is not taken from it.
        @test !G.feasible(pushfirst!(copy(rows), row(0; h = -1)))
        @test !G.feasible(push!(copy(rows), row(-1; k = -1, h = -1), row(0, false; k = 1)))
    end
    @test G.elimination_variable(strip_rows(IDS)) == "a1"
end

@testset "Constant rows" begin
    @test G.feasible(G.Ineq[])
    @test G.feasible([row(1)])
    @test !G.feasible([row(0)])
    @test G.feasible([row(0, false)])
    @test !G.feasible([row(-1, false), row(0; h = 1)])
end

@testset "Assumptions from the issue in both orders" begin
    for ids in (IDS, reverse(IDS))
        signs = Pair{Any, Symbol}[]
        for i in ids
            a = Symbol(:a, i)
            push!(signs, :($a + h) => :positive, :($a + h - 1) => :negative)
        end
        push!(signs, :h => :positive, :k => :positive)
        @test G.gruntz_limit(:((h + k) * x), :x, Inf; signs) == Inf
    end
end
