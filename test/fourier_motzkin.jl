using SymbolicLimits, Test

const G = SymbolicLimits.Gruntz
const Q = G.Q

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
    @test G.cheapest_variable(strip_rows(IDS)) == "a1"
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
    @test G.cheapest_variable(rows) == "a"
    # 32-bit counts, whose product overflows on every system unless it is widened
    @test G.row_count(1, Int32(50_000), Int32(50_000)) == 2_500_000_001
end

@testset "Variables of one sign" begin
    # Only the two ends of a chain have one sign, and dropping them exposes the next two.
    # Built without `row`, which compiles for each new name.
    ineq(k, a...) = G.Ineq(Dict{String, Q}(a...), Q(k), true)
    chain = [ineq(-1, "v$i" => 1, "v$(i + 1)" => -1) for i in 1:600]
    single = [ineq(-i, "u$i" => (-1)^i) for i in 1:600]
    contradiction = [row(0; a = 1, b = 1), row(0, false; a = -1, b = -1)]
    for rows in (chain, single, [chain; single]), order in (identity, reverse)
        @test isempty(G.drop_one_sided(order(rows)))
        # These have more rows than the limit, so the contradiction shows only without them.
        all_rows = order([rows; contradiction])
        before = deepcopy(all_rows)
        @test length(G.drop_one_sided(all_rows)) == 2
        @test !G.feasible(all_rows)
        @test all(((c, d),) -> c.a == d.a && c.k == d.k, zip(all_rows, before))
        @test G.feasible(order([rows; contradiction[1]]))
    end
    # A coefficient of 0 does not count as a sign.
    @test !G.feasible([row(0; a = 1, b = 0), row(0; a = -1), row(0; b = 1)])
end

# In both systems the first row has a variable of one sign, u. Without that row all orders
# grow too large; with it, eliminating a variable of the sum first shows that the sum is
# positive. The name of u decides whether it comes before or after those.
@testset "Order of the rows with a variable of one sign" begin
    coeffs = [
        (0, 1, 0, 0, 1, 1), (1, 1, 0, 0, 0, 1), (0, 0, 1, -1, 0, 0), (0, 1, 0, 1, 0, 0),
        (-1, 1, -1, -1, 0, 11), (-2, -1, -1, -1, 0, 12), (1, 1, -1, -1, 0, 13),
        (-2, -2, 1, 1, 0, 14), (-1, -2, 1, -1, 0, 15), (-1, 2, 1, -2, 0, 16),
        (1, -1, -2, -1, 0, 17), (1, 2, 2, 1, 0, 18),
    ]
    for u in (:u42, :aux1)
        names = (:a27, :b14, :c43, :d37, u)
        # b14 + c43 is the sum of rows 3 and 4.
        signs = map(coeffs) do r
            Expr(:call, :+, r[end], (:($c * $n) for (c, n) in zip(r, names) if c != 0)...) => :positive
        end
        @test G.gruntz_limit(:((b14 + c43) * x), :x, Inf; signs) == Inf
        @test only(G.gruntz_cases(:((b14 + c43) * x), :x, Inf; signs)).second == Inf
    end

    for u in (:u, :a1)
        signs = Pair{Any, Symbol}[:(p + q + $u) => :positive]
        for (ex, ks) in (
                :d => 1:7, :(-d) => 1:6, :(d + e) => 1:19, :(d - e) => 1:10, :(-d - e) => 1:9,
                :(p + q) => 0:19, :(-p - q) => 1:19,
            )
            append!(signs, [:($ex + $k) => :positive for k in ks])
        end
        @test G.gruntz_limit(:((p + q) * x), :x, Inf; signs) == Inf
        @test only(G.gruntz_cases(:((p + q) * x), :x, Inf; signs)).second == Inf
    end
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
