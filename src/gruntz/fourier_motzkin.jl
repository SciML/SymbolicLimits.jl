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
    a::Dict{String, BigFloat}
    k::BigFloat
    strict::Bool
end
negate(a::Dict{String, BigFloat}) = Dict{String, BigFloat}(v => -t for (v, t) in a)

const FM_TOL = 1.0e-40          # a Float64: a BigFloat constant is unsafe in precompiled code

# Fourier–Motzkin elimination: whether the inequalities have a real solution, the
# monomials taken as independent variables. A system that grows too large is taken
# to be feasible (nothing is pruned).
function feasible(cs::Vector{Ineq})
    while true
        i = findfirst(c -> any(t -> abs(t) > FM_TOL, values(c.a)), cs)
        i === nothing && break
        v = first(u for (u, t) in cs[i].a if abs(t) > FM_TOL)
        pos, neg, rest = Ineq[], Ineq[], Ineq[]
        for c in cs
            t = get(c.a, v, BigFloat(0))
            abs(t) <= FM_TOL ? push!(rest, c) : t > 0 ? push!(pos, c) : push!(neg, c)
        end
        for p in pos, n in neg
            tp, tn = p.a[v], -n.a[v]
            a = Dict{String, BigFloat}()
            for (u, t) in p.a
                u == v || (a[u] = get(a, u, BigFloat(0)) + t / tp)
            end
            for (u, t) in n.a
                u == v || (a[u] = get(a, u, BigFloat(0)) + t / tn)
            end
            push!(rest, Ineq(a, p.k / tp + n.k / tn, p.strict || n.strict))
        end
        cs = rest
        length(cs) > 500 && return true
    end
    return all(c -> c.strict ? c.k > FM_TOL : c.k >= -FM_TOL, cs)
end
