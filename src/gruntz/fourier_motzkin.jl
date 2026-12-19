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
# monomials taken as independent variables. Each step eliminates the variable that
# yields the fewest rows, ties broken by name. A system that grows too large is taken
# to be feasible (nothing is pruned).
function feasible(cs::Vector{Ineq})
    while true
        cs = drop_constant_rows(cs)
        cs === nothing && return false
        v = elimination_variable(cs)
        v === nothing && return true
        pos, neg, rest = Ineq[], Ineq[], Ineq[]
        for c in cs
            t = get(c.a, v, Q(0))
            iszero(t) ? push!(rest, c) : t > 0 ? push!(pos, c) : push!(neg, c)
        end
        length(rest) + length(pos) * length(neg) > 500 && return true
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

# The variable whose elimination leaves the fewest rows (each of its p positive and n
# negative rows replaced by p n rows), the least by name among those; nothing if none
function elimination_variable(cs::Vector{Ineq})
    counts = Dict{String, Tuple{Int, Int}}()
    for c in cs, (u, t) in c.a
        iszero(t) && continue
        p, n = get(counts, u, (0, 0))
        counts[u] = t > 0 ? (p + 1, n) : (p, n + 1)
    end
    isempty(counts) && return nothing
    growth((u, (p, n))) = (p * n - p - n, u)
    return first(argmin(growth, counts))
end
