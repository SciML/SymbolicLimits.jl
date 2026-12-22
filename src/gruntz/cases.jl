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
# Splitting into cases
# ---------------------------------------------------------------------------
# The limit is computed under a context; when a sign is needed that the context does
# not decide (`NeedSign`), it is computed again for each sign the context allows,
# the case c = 0 by substituting for a parameter. The result is a tree of cases;
# branches with the same limit are merged.
abstract type CaseTree end
struct Leaf <: CaseTree
    v::Any                       # a Sum, an Infinity or a GruntzError
end
struct Split <: CaseTree
    c::Sum                       # the constant split on
    rels::Vector{Symbol}         # of each branch: :<, :(==), :>, :!=; merged :<=, :>=
    zsub::Any                    # the == branch's substitution key => value, or nothing
    kids::Vector{CaseTree}
end

const MAX_CASES = 64
const MAX_DEPTH = 12

# The constant to split on for a needed sign: a product of parameters is split on
# one factor at a time, log(s) on s - 1.
function split_target(c::Sum; zerotest::Bool = false)
    c = clear_factors(ratsimp(c))[1]
    # whether c = 0, c with two parameters of undecided sign dividing every term,
    # C (M1 + M2) a²: split on one first, as no one substitution solves c = 0 (kept as a
    # condition, it is tested again at each order)
    if zerotest
        ps = filter(a -> atom_sign(a) === nothing, common_params(c))
        length(ps) >= 2 && return atomS(ps[1])
    end
    # a polynomial in one parameter p with a rational root r on both sides of which p may
    # lie: split on p - r (1 - a^2 on a + 1 and a - 1), its sign then decided on each
    # interval (see `poly_signs`)
    up = univariate_poly(c)
    if up !== nothing && length(ptrim!(up[2])) > 2
        p, P = up
        for r in rational_roots(P)
            t = subS(atomS(p), constS(r))
            length(possible_signs(t)) > 1 && return t
        end
    end
    vars = Dict{String, Mono}()
    a, k0 = linform(c, vars)
    (length(a) == 1 && iszero(k0)) || return c
    for (at, _) in only(values(vars)).fs
        atom_sign(at) === nothing || continue
        return at.kind === :leaf ? atomS(at) :
            at.kind === :base ? at.args[1]::Sum :
            at.kind === :fun && at.head === :log ? subS(at.args[1]::Sum, oneS()) :
            at.kind === :fun && at.head in (:abs, :atan, :erf, :sign, :sinint, :erfi, :dawson, :li2) ? at.args[1]::Sum : c
    end
    return c
end

function solve_cases(run, ctx::Vector{Cond}, sub::Dict{String, Sum}, x::Atom, depth::Int, count::Ref{Int})
    need = try
        return Leaf(with_context(run, ctx, sub, true, x))
    catch err
        err isa GruntzError && return Leaf(err)
        err isa NeedSign || rethrow()
        err
    end
    (depth >= MAX_DEPTH || count[] >= MAX_CASES) &&
        return Leaf(GruntzError("too many cases"))
    c, rels, zsub = with_context(ctx, sub, true, x) do
        c = split_target(need.c; zerotest = need.zerotest)
        ps = possible_signs(c)
        rels = need.zerotest && c === need.c ?
            [r for (r, ok) in ((:(==), 0 in ps), (:!=, any(!=(0), ps))) if ok] :
            [p < 0 ? :< : p == 0 ? :(==) : :> for p in ps]
        c, rels, (:(==) in rels ? solve_zero_cond(c) : (nothing, nothing))
    end
    zsub, nz = zsub
    length(rels) < 2 && return Leaf(GruntzError("could not split on the sign of $(skey(c))"))
    rs, kids = Symbol[], CaseTree[]
    for rel in rels
        count[] += 1
        if rel === :(==)
            if zsub === nothing
                # not solved: the limit is computed with the condition c = 0 in the
                # context; not with a second such condition, whose zero tests at each
                # order would split again without end (a coefficient that vanishes at
                # isolated values of a, sqrt(2a³ - 1) = a^(5/3))
                if any(cd -> cd.rel === :(==), ctx)
                    push!(rs, rel)
                    push!(kids, Leaf(GruntzError("the condition could not be solved for a parameter")))
                    continue
                end
                sub2, ctx2 = sub, [ctx; normcond(c, rel)]
            else
                sub2 = with_context(() -> add_subst!(copy(sub), zsub), ctx, sub, false, x)
                ctx1 = nz === nothing ? ctx : [ctx; normcond(nz, :!=)]   # p = -B/A needs A ≠ 0
                ctx2 = with_context(() -> subst_ctx(ctx1, sub2), ctx, sub, false, x)
            end
        else
            sub2, ctx2 = sub, [ctx; normcond(c, rel)]
        end
        ctx2 === nothing && continue
        push!(rs, rel)
        push!(kids, solve_cases(run, ctx2, sub2, x, depth + 1, count))
    end
    return simplify(Split(c, rs, zsub, kids))
end

function same_value(a, b)
    a isa Sum && b isa Sum && return skey(a) == skey(b)
    a isa Infinity && b isa Infinity && return a.sign == b.sign
    a isa GruntzError && b isa GruntzError && return a.kind == b.kind &&
        (!(a.kind in (:fail, :complex_infinity)) || a.msg == b.msg)
    return false
end

# Merges branches with the same limit: c < 0 and c > 0 into c != 0; the case c = 0
# into a neighbour whose limit is the same, or becomes the same with the
# substitution of the case (exp(a) at a = 0 is 1). A split left with one branch is
# that branch.
function simplify(t::Split)
    rels, kids = copy(t.rels), copy(t.kids)
    i = findfirst(==(:!=), rels)
    if i !== nothing && kids[i] isa Split && skey(kids[i].c) == skey(t.c) && all(in((:<, :>)), kids[i].rels)
        k = kids[i]
        deleteat!(rels, i); deleteat!(kids, i)
        append!(rels, k.rels); append!(kids, k.kids)
    end
    at(r) = findfirst(==(r), rels)
    leafv(j) = j !== nothing && kids[j] isa Leaf ? kids[j].v : nothing
    lt, gt = at(:<), at(:>)
    if leafv(lt) !== nothing && leafv(gt) !== nothing && same_value(leafv(lt), leafv(gt))
        rels[lt] = :!=
        deleteat!(rels, gt); deleteat!(kids, gt)
    end
    eq = at(:(==))
    z = leafv(eq)
    if z !== nothing
        function subd(v)
            (v isa Sum && t.zsub !== nothing) || return v
            return try
                with_context(() -> substS(v, Dict(t.zsub)), Cond[], Dict{String, Sum}(), false, CONTEXT[].x)
            catch err
                err isa GruntzError || rethrow()
                nothing
            end
        end
        for literal in (true, false), r in (:!=, :<, :>)
            j = at(r)
            v = leafv(j)
            v === nothing && continue
            literal || (v = subd(v))
            (v === nothing || !same_value(z, v)) && continue
            rels[j] = r === :< ? :<= : r === :> ? :>= : r
            deleteat!(rels, eq); deleteat!(kids, eq)
            break
        end
    end
    length(kids) == 1 && return kids[1]
    return Split(t.c, rels, t.zsub, kids)
end

function flatten_cases(t::CaseTree, conds::Vector{Tuple{Sum, Symbol}}, out)
    if t isa Leaf
        push!(out, copy(conds) => t.v)
    else
        for (rel, k) in zip(t.rels, t.kids)
            push!(conds, (t.c, rel))
            flatten_cases(k, conds, out)
            pop!(conds)
        end
    end
    return out
end

const CondList = Vector{Tuple{Sum, Symbol}}

# whether the conditions `a` imply the condition `l`
# (with `domain`, the logs of parameters in `a` are taken to be real; see `satisfiable`)
implies(a::CondList, l::Tuple{Sum, Symbol}; domain::Bool = false) =
    !any(r -> satisfiable(push!(copy(a), (l[1], r)); domain = domain ? a : nothing), negations(l[2]))

# whether `k` implies `a` or `b`
function covers(k::CondList, a::CondList, b::CondList)
    (isempty(a) || isempty(b)) && return true
    return !any(na -> any(nb -> satisfiable([k; na; nb]; domain = k), nots(b)), nots(a))
end

# Cases of the flattened tree with the same limit are merged when their union is
# described by some of their conditions (a <= 0 and 0 < a < 2 give a < 2), and
# conditions implied by the others of a case are dropped.
merge_cases(cases) = with(() -> _merge_cases(cases), SAT_CACHE => Dict{String, Bool}())
function _merge_cases(cases)
    prune(a::CondList) = (
        a = copy(a); i = 1;
        while i <= length(a)
            implies(deleteat!(copy(a), i), a[i]) ? deleteat!(a, i) : (i += 1)
        end; a
    )
    cases = Any[prune(cs) => v for (cs, v) in cases]
    merged, absorbing = true, false
    failed = Set{Tuple{String, String}}()     # pairs of cases (as conditions) not absorbed
    while merged
        merged = false
        for i in eachindex(cases), j in (i + 1):length(cases)
            (a, va), (b, vb) = cases[i], cases[j]
            v = matching_value(a, va, b, vb)
            v === nothing && continue
            cands = unique(
                l -> (skey(l[1]), l[2]),
                [(c, r) for (c, rel) in [a; b] for r in (rel, rel === :< ? :<= : rel === :> ? :>= : rel)]
            )
            filter!(l -> implies(a, l; domain = true) && implies(b, l; domain = true), cands)
            # fewer conditions describe a larger set: when all of them do not describe
            # the union, no subset does; but they may with points of other cases where
            # the limit is the same (see `absorb`)
            if !covers(cands, a, b)
                (absorbing && !isempty(cands)) || continue
                key = (condkey(a), condkey(b))
                key in failed && continue
                absorb!(cases, i, j, cands, v, prune) || (push!(failed, key); continue)
                merged, absorbing = true, false
                break
            end
            k = nothing
            for n in 0:min(3, length(cands)), sub in subsets_of(cands, n)
                if covers(sub, a, b)
                    k = sub
                    break
                end
            end
            k === nothing && continue
            # the logs' domains, taken as implied in merging, are stated
            cases[i] = prune([k; domain_conds(k)]) => v
            deleteat!(cases, j)
            merged, absorbing = true, false
            break
        end
        # no pair merges: once, with points of other cases (see `absorb!`), the slower
        # test, then pairs again
        if !merged && !absorbing
            merged = absorbing = true
        end
    end
    return cases
end

nots(x::CondList) = [(c, r) for (c, rel) in x for r in negations(rel)]

# whether the limits v and w are equal where the conditions hold
function equal_on(conds::CondList, v, w)
    same_value(v, w) && return true
    (v isa Sum && w isa Sum) || return false
    return implies(conds, (subS(v, w), :(==)); domain = true)
end
# whether the conditions `p` imply all of `c`
within(p::CondList, c::CondList) = all(l -> implies(p, l; domain = true), c)

# Cases i and j, of limit v, whose union is k but for points of other cases where the
# limit is v too (max(a, b): b for 0 < a < 1, a <= b and for a >= 1, b > 1, a <= b; the
# point a == b == 1 in the case b <= 1, a >= 1 of limit a): merged as k, the other cases
# keeping their points outside k, when those are described by one more condition
# (b <= 1, a >= 1, a > b). Each piece of k outside cases i and j must lie in one other
# case (cases are disjoint, so no other case meets k outside the pieces). Returns
# whether the cases were merged.
function absorb!(cases, i::Int, j::Int, k::CondList, v, prune)
    a, b = cases[i][1], cases[j][1]
    pieces = CondList[]
    for na in nots(a), nb in nots(b)
        P = [k; na; nb]
        satisfiable(P; domain = k) && push!(pieces, P)
        length(pieces) > 4 && return false
    end
    others = Int[]
    for P in pieces
        m = findfirst(eachindex(cases)) do m
            m != i && m != j && satisfiable([P; cases[m][1]]; domain = P) && within(P, cases[m][1])
        end
        (m === nothing || !equal_on(P, cases[m][2], v)) && return false
        m in others || push!(others, m)
    end
    isempty(others) && return false
    # each other case c, less k: c with one condition l (c with any other negation of k
    # implies l), or empty
    rest = Dict{Int, Any}()
    for m in others
        c = cases[m][1]
        ns = filter(n -> satisfiable([c; n]; domain = c), nots(k))
        if isempty(ns)
            rest[m] = nothing
            continue
        end
        l = findfirst(ns) do n
            all(n2 -> n2 === n || !any(r -> satisfiable([c; n2; (n[1], r)]; domain = c), negations(n[2])), ns)
        end
        l === nothing && return false
        rest[m] = [c; ns[l]]
    end
    cases[i] = prune([k; domain_conds(k)]) => v
    for m in others
        r = rest[m]
        r === nothing || (cases[m] = prune(r) => cases[m][2])
    end
    deleteat!(cases, sort!([j; [m for m in others if rest[m] === nothing]]))
    return true
end

# The limit for the union of two cases when it is the same in both, possibly after
# substituting the equalities of one case into the other's limit (1 for a == 1, and
# a otherwise, give a)
function matching_value(a::CondList, va, b::CondList, vb)
    same_value(va, vb) && return va
    v = subst_eqs(a, vb)
    v !== nothing && same_value(va, v) && return vb
    v = subst_eqs(b, va)
    v !== nothing && same_value(vb, v) && return va
    return nothing
end
function subst_eqs(conds::CondList, v)
    v isa Sum || return nothing
    sub = Dict{String, Sum}()
    for (c, rel) in conds
        rel === :(==) || continue
        sol = solve_zero(substS(c, sub))
        sol === nothing || add_subst!(sub, sol)
    end
    isempty(sub) && return nothing
    return try
        substS(v, sub)
    catch err
        err isa GruntzError || rethrow()
        nothing
    end
end

subsets_of(v, n) = n == 0 ? [eltype(v)[]] :
    [[v[i]; s] for i in eachindex(v) for s in subsets_of(v[(i + 1):end], n - 1)]
