# MIT License
#
# Copyright (c) 2026 jverzani <jverzani@gmail.com> and contributors
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

# ---------------------------------------------------------------------------
# Linear inequalities: Fourier–Motzkin elimination
# ---------------------------------------------------------------------------
# sum(a[v] * v) + k > 0 (strict) or >= 0
struct Ineq
    a::Dict{String, Q}
    k::Q
    strict::Bool
end
negate(a::Dict{String, Q}) = Dict{String, Q}(v => -t for (v, t) in a)


# Fourier–Motzkin elimination: whether the inequalities have a real solution, the
# monomials taken as independent variables. Eliminating the cheapest variable first can
# still lead to a costly later step, so the order of the rows is tried next. Rows that
# `drop_one_sided` removes can change either order, so both are tried with all rows too. A
# system that grows too large each time is taken to be feasible (nothing is pruned).
function feasible(cs::Vector{Ineq})
    rest = drop_one_sided(cs)
    r = eliminate(rest, cheapest_variable)
    r === nothing && length(rest) < length(cs) && (r = eliminate(cs, cheapest_variable))
    r === nothing && (r = eliminate(cs, first_variable))
    return r === nothing || r
end

# Whether the inequalities have a real solution, eliminating the variable `pick` selects
# until none is left; nothing if the system grows too large.
function eliminate(cs::Vector{Ineq}, pick)
    while true
        cs = drop_constant_rows(cs)
        cs === nothing && return false
        isempty(cs) && return true
        v = pick(cs)
        pos, neg, rest = Ineq[], Ineq[], Ineq[]
        for c in cs
            t = get(c.a, v, Q(0))
            iszero(t) ? push!(rest, c) : t > 0 ? push!(pos, c) : push!(neg, c)
        end
        row_count(length(rest), length(pos), length(neg)) > 500 && return nothing
        for p in pos, n in neg
            tp, tn = p.a[v], -n.a[v]
            a = Dict{String, Q}()
            for (u, t) in p.a
                u == v || (a[u] = get(a, u, Q(0)) + t / tp)
            end
            for (u, t) in n.a
                u == v || (a[u] = get(a, u, Q(0)) + t / tn)
            end
            push!(rest, Ineq(a, p.k / tp + n.k / tn, p.strict || n.strict))
        end
        cs = rest
    end
    return
end

# The rows that involve a variable, or nothing when a row without one is violated
function drop_constant_rows(cs::Vector{Ineq})
    out = Ineq[]
    for c in cs
        if any(!iszero, values(c.a))
            push!(out, c)
        elseif c.strict ? c.k <= 0 : c.k < 0
            return nothing
        end
    end
    return out
end

# The rows left after eliminating a variable with p positive and n negative rows, which are
# replaced by p n rows. The product can exceed typemax(Int) on 32-bit systems.
row_count(rest, p, n) = rest + widemul(p, n)

# The least variable by name in the first row. The order of a Dict differs between Julia
# versions, so it must not decide which systems grow too large.
first_variable(cs::Vector{Ineq}) = minimum(u for (u, t) in first(cs).a if !iszero(t))

# The variable whose elimination leaves the fewest rows, the least by name among those
function cheapest_variable(cs::Vector{Ineq})
    growth((u, (p, n))) = (row_count(-p - n, p, n), u)
    return first(argmin(growth, sign_counts(cs)))
end

# The numbers of rows in which each variable has a positive and a negative coefficient
function sign_counts(cs::Vector{Ineq})
    counts = Dict{String, Tuple{Int, Int}}()
    for c in cs, (u, t) in c.a
        iszero(t) && continue
        p, n = get(counts, u, (0, 0))
        counts[u] = t > 0 ? (p + 1, n) : (p, n + 1)
    end
    return counts
end

# The rows without those that have a variable of only one sign: a large enough value of it
# satisfies them. Dropping them can leave another variable with one sign, and so on; each
# variable is visited once.
function drop_one_sided(cs::Vector{Ineq})
    counts = sign_counts(cs)
    rows = Dict{String, Vector{Int}}(u => Int[] for u in keys(counts))
    for (i, c) in enumerate(cs), (u, t) in c.a
        iszero(t) || push!(rows[u], i)
    end
    one_sided((p, n)) = iszero(p) || iszero(n)
    kept = trues(length(cs))
    queue = [u for (u, signs) in counts if one_sided(signs)]
    while !isempty(queue)
        for i in rows[pop!(queue)]
            kept[i] || continue
            kept[i] = false
            for (u, t) in cs[i].a
                iszero(t) && continue
                p, n = counts[u]
                counts[u] = t > 0 ? (p - 1, n) : (p, n - 1)
                one_sided((p, n)) || !one_sided(counts[u]) || push!(queue, u)
            end
        end
    end
    return cs[kept]
end
