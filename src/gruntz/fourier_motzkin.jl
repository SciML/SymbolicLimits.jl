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
    a::Dict{Mono, BigFloat}
    k::BigFloat
    strict::Bool
end
negate(a::Dict{Mono, BigFloat}) = Dict{Mono, BigFloat}(v => -t for (v, t) in a)

const FM_TOL = 1.0e-40          # a Float64: a BigFloat constant is unsafe in precompiled code
const FM_MAX_ROWS = 500

function fm_variable_lt(a::Mono, b::Mono)
    for ((atom_a, exp_a), (atom_b, exp_b)) in zip(a.fs, b.fs)
        atom_a.key == atom_b.key || return isless(atom_a.key, atom_b.key)
        exp_a == exp_b || return exp_a < exp_b
    end
    return length(a.fs) < length(b.fs)
end

# Fourier–Motzkin elimination: whether the inequalities have a real solution, the
# monomials taken as independent variables. A system that grows too large is taken
# to be feasible (nothing is pruned).
function feasible(cs::Vector{Ineq})
    counts = Dict{Mono, Tuple{Int, Int}}()
    while true
        empty!(counts)
        for c in cs, (u, t) in c.a
            if t > FM_TOL
                npos, nneg = get(counts, u, (0, 0))
                counts[u] = (npos + 1, nneg)
            elseif t < -FM_TOL
                npos, nneg = get(counts, u, (0, 0))
                counts[u] = (npos, nneg + 1)
            end
        end
        isempty(counts) && break
        v, best = first(keys(counts)), typemax(Int)
        for (u, (npos, nneg)) in counts
            rows = length(cs) - npos - nneg + npos * nneg
            if rows < best || (rows == best && fm_variable_lt(u, v))
                v, best = u, rows
            end
        end
        best > FM_MAX_ROWS && return true
        pos, neg, rest = Ineq[], Ineq[], Ineq[]
        for c in cs
            t = get(c.a, v, nothing)
            if t !== nothing && t > FM_TOL
                push!(pos, c)
            elseif t !== nothing && t < -FM_TOL
                push!(neg, c)
            else
                push!(rest, c)
            end
        end
        for p in pos, n in neg
            tp, tn = p.a[v], -n.a[v]
            a = Dict{Mono, BigFloat}()
            for (u, t) in p.a
                u == v || (a[u] = get(a, u, BigFloat(0)) + t / tp)
            end
            for (u, t) in n.a
                u == v || (a[u] = get(a, u, BigFloat(0)) + t / tn)
            end
            push!(rest, Ineq(a, p.k / tp + n.k / tn, p.strict || n.strict))
        end
        cs = rest
    end
    return all(c -> c.strict ? c.k > FM_TOL : c.k >= -FM_TOL, cs)
end
