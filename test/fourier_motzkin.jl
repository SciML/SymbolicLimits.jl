using SymbolicLimits, Test

const G = SymbolicLimits.Gruntz
const Q = G.Q

cheapest(rows) = G.cheapest_variable(rows, G.sign_counts(rows))
row(k, strict = true; a...) = G.Ineq(Dict{String, Q}(String(u) => Q(t) for (u, t) in a), Q(k), strict)

# 0 < a_i + h < 1 for 23 variables a_i, and h > 0, k > 0. With h < 0 added, eliminating h
# first gives 24 * 24 + 1 rows; eliminating each a_i first gives one row each.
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
    @test cheapest(strip_rows(IDS)) == "a1"
end

@testset "Constant rows" begin
    @test G.feasible(G.Ineq[])
    @test G.feasible([row(1)])
    @test !G.feasible([row(0)])
    @test G.feasible([row(0, false)])
    @test !G.feasible([row(-1, false), row(0; h = 1)])
    # Either variable gives 23 * 23 rows, so only the constant row shows the contradiction.
    rows = [row(i; a = s, b = s) for i in 1:23 for s in (1, -1)]
    @test G.feasible(rows)
    @test !G.feasible(push!(rows, row(0)))
end

@testset "Row counts above typemax(Int32)" begin
    rows = [row(0; a = 1, h = s) for s in (1, -1) for _ in 1:50_000]
    @test cheapest(rows) == "a"
    # 32-bit counts, whose product overflows on every system unless it is widened
    @test G.row_count(1, Int32(50_000), Int32(50_000)) == 2_500_000_001
end

@testset "Variables of one sign" begin
    ones = [row(-i; Symbol(:u, i) => (-1)^i, :a => (-1)^(i ÷ 2)) for i in 1:40]
    chain = [row(-1; Symbol(:v, i) => 1, Symbol(:v, i + 1) => -1) for i in 1:40]
    for rows in (ones, chain, [ones; chain]), order in (identity, reverse)
        contradiction = [row(0; a = 1, b = 1), row(0; a = -1, b = -1)]
        for pick in (G.cheapest_variable, G.first_variable)
            @test G.eliminate(order(rows), pick) === true
            @test G.eliminate(order([rows; contradiction]), pick) === false
            @test G.eliminate(order([rows; contradiction[1]]), pick) === true
        end
    end
    # A coefficient of 0 does not count as a sign.
    @test !G.feasible([row(0; a = 1, b = 0), row(0; a = -1), row(0; b = 1)])
end

@testset "Assumptions from the issue in both orders" begin
    for ids in (IDS, reverse(IDS))
        signs = Pair{Any, Symbol}[:h => :positive, :k => :positive]
        for i in ids
            a = Symbol(:a, i)
            push!(signs, :($a + h) => :positive, :($a + h - 1) => :negative)
        end
        @test G.gruntz_limit(:((h + k) * x), :x, Inf; signs) == Inf
    end
end

# b + c > 0 follows from the first two assumptions, and all of them hold at (a, b, c) = (0, 1, 1).
# Eliminating the cheapest variable first gives 29, 116 and then 700 rows for b + c < 0, while
# the order b, c, a stays below the limit.
@testset "Cheapest variable first grows too large" begin
    coeffs = [
        (1, 2, 2), (1, 2, -2), (1, 2, -1), (2, 1, -2), (2, 2, 1),
        (2, -1, -2), (-1, 2, -1), (2, 2, 1), (-2, -2, -2),
        (2, 1, -1), (2, 2, -1), (2, 1, -2), (1, 2, 2),
        (2, -2, -2), (1, -1, -1),
    ]
    signs = Pair{Any, Symbol}[:b => :positive, :c => :positive]
    for (i, (p, q, r)) in enumerate(coeffs)
        k = i + max(0, -q - r)
        push!(signs, :($p * a + $q * b + $r * c + $k) => :positive)
    end
    @test G.gruntz_limit(:((b + c) * x), :x, Inf; signs) == Inf
    @test only(G.gruntz_cases(:((b + c) * x), :x, Inf; signs)).second == Inf
end
