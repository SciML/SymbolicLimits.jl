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
# Bounded oscillation
# ---------------------------------------------------------------------------
# Gruntz's algorithm needs every subexpression to have an asymptotic expansion, which
# sin(u) and cos(u) for u -> ±oo, and exp of such, have not. When the algorithm stops at
# one (`OSC_MSG`), the limit may still be decided by bounds, as SymPy does with
# `AccumBounds`. Each subexpression s is rated as
#
#     s = P * (β + o(1))   (x -> +oo),
#
# P free of oscillation (its limit is computed by Gruntz's algorithm), β bounded with
# its limit points in the interval [lo, hi]; `exact` when they fill it. β = 1 when
# there is no interval (`iv === nothing`). Then P -> 0 gives 0, and P -> ±oo gives ±oo
# when the interval has one sign. Sums keep their dominant terms (x + 2cos(x) ~ x), the
# ratios of the terms to one another decided by Gruntz's algorithm.
#
# The limit points of a continuous function of s/P are the image of those of β, so
# `exact` survives continuous maps of one quantity (powers, exp, affine combinations);
# products and sums of two bounded quantities are not exact (sin(x) and cos(x) are
# taken to be independent). Intervals are computed in floating point and widened, so
# that a bound that is 0 is never taken for a sign.
#
# A fractional power of a β that changes sign is complex (the principal value of
# sqrt(x sin(1/x)) at 0⁺); such a β is `cplx`, and [lo, hi] = [-M, M] only bounds its
# modulus by M: it has no sign, and its limit is known only when P -> 0.
struct Iv
    lo::Float64
    hi::Float64
    exact::Bool
    cplx::Bool
end
Iv(lo, hi, exact) = Iv(lo, hi, exact, false)
modbound(iv::Iv) = max(abs(iv.lo), abs(iv.hi))
cplxiv(M) = Iv(-M - IV_TOL * (1 + M), M + IV_TOL * (1 + M), false, true)
struct Rated
    P::Sum
    iv::Union{Nothing, Iv}
end

oscfail() = throw(GruntzError(OSC_MSG))
const IV_TOL = 1.0e-12
const SIGN_TOL = 1.0e-9     # beyond the widening: a bound that is surely not 0
widen(lo, hi, exact) = Iv(lo - IV_TOL * (1 + abs(lo)), hi + IV_TOL * (1 + abs(hi)), exact)
positive(iv::Iv) = !iv.cplx && iv.lo > 0
negative(iv::Iv) = !iv.cplx && iv.hi < 0
onesigned(iv::Iv) = positive(iv) || negative(iv)

function ivmul(a::Union{Nothing, Iv}, b::Union{Nothing, Iv})
    a === nothing && return b
    b === nothing && return a
    (a.cplx || b.cplx) && return cplxiv(modbound(a) * modbound(b))
    ps = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return widen(minimum(ps), maximum(ps), false)
end

# [lo, hi]^e, for e an integer or [lo, hi] nonnegative; 0 excluded for e < 0
function ivpow(a::Iv, e::Q)
    e < 0 && !onesigned(a) && oscfail()
    lo, hi = if a.cplx
        0.0, modbound(a)
    else
        a.lo, a.hi
    end
    b = pow_bounds(big_bounds(lo, hi), e)
    b === nothing && oscfail()
    l, h = float_bounds(b)
    return a.cplx ? cplxiv(h) : widen(l, h, a.exact)
end

function float_bounds(b::ConstantBounds)
    lo, hi = Float64(b[1], RoundDown), Float64(b[2], RoundUp)
    (isfinite(lo) && isfinite(hi)) || oscfail()
    return lo, hi
end

function oscillation_constant(c::Sum)
    b = refine_bounds(b -> bounds_sign(b) !== nothing, c)
    b === nothing && oscfail()
    return b
end

big_bounds(lo::Float64, hi::Float64) = (BigFloat(lo; precision = 53), BigFloat(hi; precision = 53))

function scale_bounds(b::ConstantBounds, lo::Float64, hi::Float64)
    scaled = mul_bounds(b, big_bounds(lo, hi))
    scaled === nothing && oscfail()
    return scaled
end

# Does `a` oscillate, or contain something that does?
function hasosc(a::Atom, x::Atom, memo::Dict{String, Bool})
    return get!(memo, a.key) do
        a.kind === :leaf && return false
        hasleaf(a, x.key) || return false
        any(u -> hasosc(u::Sum, x, memo), a.args) && return true
        a.kind === :fun && a.head in (:sin, :cos, :clausen2) && limitinf(a.args[1]::Sum, x) isa Infinity ||
            a.kind === :fun && a.head in (:fracpart, :erfcxre, :erfcxim, :oscrem)
    end
end
hasosc(s::Sum, x::Atom, memo) = any(m -> any(p -> hasosc(p.first, x, memo), m.fs), keys(s.t))

struct OscRater
    x::Atom
    osc::Dict{String, Bool}
    atoms::Dict{String, Rated}
end
OscRater(x::Atom) = OscRater(x, Dict{String, Bool}(), Dict{String, Rated}())
hasosc(R::OscRater, s) = hasosc(s, R.x, R.osc)
lim(R::OscRater, s::Sum) = limitinf(s, R.x)

function rate(R::OscRater, s::Sum)::Rated
    hasosc(R, s) || return Rated(s, nothing)
    # terms are grouped by their oscillating factors, whose coefficients are summed
    # exactly: (x^2 f(x) - x) cos(x), not x^2 f(x) cos(x) - x cos(x) bounded apart
    groups = Dict{Mono, Sum}()
    for (m, c) in s.t
        mo = Mono(filter(p -> hasosc(R, p.first), m.fs))
        k = monoS(Mono(filter(p -> !hasosc(R, p.first), m.fs)), c)
        groups[mo] = addS(get(groups, mo, zeroS()), k)
    end
    P0 = get(groups, ONEMONO, zeroS())
    cands = Rated[]
    for (mo, k) in groups
        (mo == ONEMONO || iszero(k)) && continue
        r = rate_mono(R, mo, Q(1))
        push!(cands, Rated(mulS(k, r.P), r.iv))
    end
    sort!(cands; by = r -> skey(r.P))       # a deterministic order
    iszero(P0) || pushfirst!(cands, Rated(P0, nothing))
    length(cands) == 1 && return cands[1]
    # the dominant term D; the others are c D (1 + o(1)) with c finite
    D = cands[1].P
    for r in cands[2:end]
        lim(R, mulS(r.P, powS(D, Q(-1)))) isa Infinity && (D = r.P)
    end
    iD = powS(D, Q(-1))
    same = Tuple{ConstantBounds, Rated}[]
    for r in cands
        c = lim(R, mulS(r.P, iD))
        c isa Infinity && oscfail()
        numzero(c, R.x) && continue
        push!(same, (oscillation_constant(c), r))
    end
    if all(p -> p[2].iv === nothing, same)
        # several terms P_j (1 + o(1)) of the same order may cancel to a lower order
        length(same) == 1 && return same[1][2]
        p = foldl(addS, (p[2].P for p in same); init = zeroS())
        b = oscillation_constant(lim(R, mulS(p, iD)))
        bounds_sign(b) in (-1, 1) || oscfail()
        return Rated(p, nothing)
    end
    if any(p -> p[2].iv !== nothing && p[2].iv.cplx, same)
        bound = 0.0
        for (v, r) in same
            scale = r.iv === nothing ? 1.0 : modbound(r.iv)
            lo, hi = float_bounds(scale_bounds(v, -scale, scale))
            bound = nextfloat(bound + max(-lo, hi))
        end
        isfinite(bound) || oscfail()
        return Rated(D, cplxiv(bound))
    end
    total = (BigFloat(0), BigFloat(0))
    for (v, r) in same
        a, b = r.iv === nothing ? (1.0, 1.0) : (r.iv.lo, r.iv.hi)
        total = add_bounds(total, scale_bounds(v, a, b))
        total === nothing && oscfail()
    end
    lo, hi = float_bounds(total)
    nb = count(p -> p[2].iv !== nothing, same)
    exact = nb == 1 && any(p -> p[2].iv !== nothing && p[2].iv.exact, same)
    return Rated(D, widen(lo, hi, exact))
end

function rate_mono(R::OscRater, m::Mono, c::Q)
    P = constS(c)
    iv = nothing
    for (a, e) in m.fs
        r = rate_pow(R, rate_atom(R, a), e)
        P = mulS(P, r.P)
        iv = iv === nothing ? r.iv : ivmul(iv, r.iv)
    end
    return Rated(P, iv)
end

function rate_pow(R::OscRater, r::Rated, e::Q)
    isone(e) && return r
    iv = r.iv
    iv === nothing && return Rated(powS(r.P, e), nothing)
    isinteger(e) && return Rated(powS(r.P, e), ivpow(iv, e))
    # a fractional power: β nonnegative, or nonpositive (a bound 0 is widened: clamped);
    # otherwise complex, |P β|^e = |P|^e |β|^e
    if iv.cplx || (iv.lo <= -SIGN_TOL && iv.hi >= SIGN_TOL)
        e < 0 && oscfail()
        return Rated(powS(scaleS(r.P, Q(sgn(r.P, R.x))), e), cplxiv(modbound(iv)^Float64(e)))
    elseif iv.lo > -SIGN_TOL
        Rated(powS(r.P, e), ivpow(Iv(max(iv.lo, 0.0), iv.hi, iv.exact), e))
    elseif iv.hi < SIGN_TOL
        Rated(powS(negS(r.P), e), ivpow(Iv(max(-iv.hi, 0.0), -iv.lo, iv.exact), e))
    end
end

const CL2_MAX = 1.0149416064096536             # max Cl₂ = Cl₂(π/3)

function rate_atom(R::OscRater, a::Atom)::Rated
    hasosc(R, a) || return Rated(atomS(a), nothing)
    return get!(R.atoms, a.key) do
        a.kind === :base && return rate(R, a.args[1]::Sum)
        a.kind === :fun || oscfail()
        u = a.args[1]::Sum
        a.head in (:sin, :cos) && return Rated(oneS(), Iv(-1.0, 1.0, diverges(R, u)))
        a.head === :clausen2 && return Rated(oneS(), Iv(-CL2_MAX, CL2_MAX, diverges(R, u)))   # 2π-periodic
        a.head === :fracpart && return Rated(oneS(), Iv(0.0, 1.0, false))   # u - floor(u), u -> ±oo
        a.head in (:erfcxre, :erfcxim) && return Rated(oneS(), Iv(-1.0, 1.0, false))   # |w(z)| <= 1
        a.head === :oscrem && (b = oscrem_bound(a); return Rated(oneS(), Iv(-b, b, false)))
        a.head === :exp && return rate_exp(R, u)
        a.head === :log && return rate_log(R, u)
        a.head === :abs && return rate_abs(R, u)
        oscfail()
    end
end

# u -> ±oo: sin(u) and cos(u) then take every value in [-1, 1] infinitely often
function diverges(R::OscRater, u::Sum)
    hasosc(R, u) || return true             # an oscillating sin or cos: u -> ±oo
    r = rate(R, u)
    r.iv !== nothing && r.iv.cplx && oscfail()  # sin of a complex u need not be bounded
    return lim(R, r.P) isa Infinity && (r.iv === nothing || onesigned(r.iv))
end

# exp(U0 + O), U0 the terms free of oscillation and O = P (β + o(1)) the others, rated
# together (so that they may cancel): P tends to a finite limit L, and O to the
# interval L [lo, hi]
function rate_exp(R::OscRater, u::Sum)
    U0, O = zeroS(), zeroS()
    for (m, c) in u.t
        any(p -> hasosc(R, p.first), m.fs) ? (O = addS(O, monoS(m, c))) : (U0 = addS(U0, monoS(m, c)))
    end
    r = rate(R, O)
    L = lim(R, r.P)
    L isa Infinity && oscfail()
    numzero(L, R.x) && return Rated(mkexp(U0), nothing)
    r.iv !== nothing && r.iv.cplx && oscfail()
    a, b = r.iv === nothing ? (1.0, 1.0) : (r.iv.lo, r.iv.hi)
    lb, ub = scale_bounds(oscillation_constant(L), a, b)
    lo, hi = float_bounds((lower(bound_exp(lb)), upper(bound_exp(ub))))
    return Rated(mkexp(U0), widen(lo, hi, r.iv === nothing || r.iv.exact))
end

# log(P (β + o(1))) = log(P) + log(β) + o(1)
function rate_log(R::OscRater, u::Sum)
    r = rate(R, u)
    iv = r.iv
    iv === nothing || positive(iv) || oscfail()
    lP = mklog(r.P)
    L = lim(R, lP)
    L isa Infinity && return Rated(lP, nothing)
    if iv === nothing
        numzero(L, R.x) && oscfail()
        return Rated(lP, nothing)
    end
    lo, hi = big_bounds(iv.lo, iv.hi)
    logs = (lower(bound_log(lo)), upper(bound_log(hi)))
    b = add_bounds(oscillation_constant(L), logs)
    b === nothing && oscfail()
    lo, hi = float_bounds(b)
    return Rated(oneS(), widen(lo, hi, iv.exact))
end

# |P (β + o(1))| = |P| (|β| + o(1)), P of eventual sign
function rate_abs(R::OscRater, u::Sum)
    r = rate(R, u)
    P = scaleS(r.P, Q(sgn(r.P, R.x)))
    iv = r.iv
    iv === nothing && return Rated(P, nothing)
    iv.cplx && return Rated(P, Iv(0.0, modbound(iv), false))
    lo, hi = iv.lo >= 0 ? (iv.lo, iv.hi) : iv.hi <= 0 ? (-iv.hi, -iv.lo) : (0.0, max(-iv.lo, iv.hi))
    return Rated(P, Iv(lo, hi, iv.exact))
end

# The limit of e, x -> +oo, where Gruntz's algorithm met an oscillating subexpression.
# When the rating fails, dominated oscillating terms under powers and logs are expanded
# (see `expand_dominated`) and the rating is tried again.
bounded_limit(e::Sum, x::Atom) = with_oscillation_bounds(_bounded_limit, e, x)

function oscillatory_domain_sign(e::Sum, x::Atom)
    merged = merge_trig(e, x)
    return try
        with_oscillation_bounds(_oscillatory_domain_sign, merged, x)
    catch err
        (err isa GruntzError && err.msg == OSC_MSG) || rethrow()
        lower = attained_trig_minimum(OscRater(x), merged)
        lower === nothing && rethrow()
        sgn(lower, x)
    end
end

function _oscillatory_domain_sign(e::Sum, x::Atom)
    r = rate(OscRater(x), e)
    iv = r.iv
    (iv === nothing || positive(iv)) && return sgn(r.P, x)
    negative(iv) && return -sgn(r.P, x)
    if iv.exact && !iv.cplx
        s = sgn(r.P, x)
        iszero(s) && return 0
        tol = SIGN_TOL * max(1, modbound(iv))
        (s > 0 ? iv.lo < -tol : iv.hi > tol) && return -1
    end
    return oscfail()
end

# For an unbounded continuous phase, its periodic extrema are attained arbitrarily far
# along the approach. An exact lower envelope distinguishes a zero from a positive bound.
function attained_trig_minimum(R::OscRater, e::Sum)
    offset = zeroS()
    terms = Tuple{Atom, Q, Sum}[]
    for (m, c) in e.t
        oscillating = filter(p -> hasosc(R, p.first), m.fs)
        if isempty(oscillating)
            offset = addS(offset, monoS(m, c))
            continue
        end
        length(oscillating) == 1 || return nothing
        a, q = only(oscillating)
        a.kind === :fun && a.head in (:sin, :cos) && isinteger(q) && q > 0 || return nothing
        hasosc(R, a.args[1]::Sum) && return nothing
        coefficient = monoS(Mono(filter(p -> p.first != a, m.fs)), c)
        push!(terms, (a, q, coefficient))
        length(terms) <= 2 || return nothing
    end
    if length(terms) == 1
        _, q, c = only(terms)
        s = sgn(c, R.x)
        return addS(offset, iseven(numerator(q)) && s >= 0 ? zeroS() : scaleS(c, Q(-s)))
    elseif length(terms) == 2
        (a, p, c), (b, q, d) = terms
        isone(p) && isone(q) || return nothing
        u, v = ratconst(c), ratconst(d)
        (u === nothing || v === nothing) && return nothing
        if a.head != b.head && skey(a.args[1]) == skey(b.args[1])
            return subS(offset, powS(constS(u^2 + v^2), Q(1) // 2))
        end
        # cos(2t) is a quadratic in either sin(t) or cos(t). Minimize
        # k + linear*z - 2k*z^2 over [-1, 1], including an interior vertex.
        for (f, g, linear, harmonic) in ((a, b, u, v), (b, a, v, u))
            g.head === :cos || continue
            twice = scaleS(f.args[1]::Sum, Q(2))
            phase = g.args[1]::Sum
            (iszero(subS(phase, twice)) || iszero(addS(phase, twice))) || continue
            k = f.head === :sin ? harmonic : -harmonic
            lower = -k - abs(linear)
            if k < 0 && abs(linear) <= -4k
                lower = k + linear^2 / (8k)
            end
            return addS(offset, constS(lower))
        end
    end
    return nothing
end

function with_oscillation_bounds(analyze, e::Sum, x::Atom)
    err0 = try
        return analyze(e, x)
    catch err
        (err isa GruntzError && err.msg == OSC_MSG) || rethrow()
        err
    end
    for k in (2, 4)
        e2 = expand_dominated(e, x, k)
        skey(e2) == skey(e) && break
        try
            return analyze(e2, x)
        catch err
            (err isa GruntzError && err.msg == OSC_MSG) || rethrow()
        end
    end
    throw(err0)
end

# A power or log of B = A + O, O the terms of B with an oscillating factor and δ = O/A
# tending to 0 (sqrt(x² + sin(x)), log(1 + 1/(n² + cos(n)))), whose rating as a whole
# loses the cancellation of A against other terms (x - sqrt(x² + sin(x))). B^q =
# A^q (1 + δ)^q and log(B) = log(A) + log(1 + δ) are expanded to k terms, with Taylor's
# remainder ρ δ^k, ρ a bounded atom `oscrem` (see `oscrem_bound`).
mkoscrem(δ::Sum, kind::Int, q::Q, k::Int) =
    atomS(funatom(:oscrem, Sum[δ, constS(Q(kind)), constS(q), constS(Q(k))]))

# For |δ| <= 1/2 (eventually, as δ -> 0) and |ξ| <= |δ|: the remainder of (1 + δ)^q
# (kind 2) is binomial(q, k) (1 + ξ)^(q - k) δ^k, its coefficient at most
# |binomial(q, k)| max(2^(k - q), (3/2)^(q - k)); that of log(1 + δ) (kind 1) is
# ± (1 + ξ)^(-k)/k δ^k, at most 2^k/k.
function oscrem_bound(a::Atom)
    kind, q, k = (ratconst(a.args[i]::Sum)::Q for i in 2:4)
    kind == 1 && return 2.0^Float64(k) / Float64(k)
    b = abs(Float64(prod((q - j) / (j + 1) for j in 0:(Int(k) - 1); init = Q(1))))
    return b * max(2.0^Float64(k - q), 1.5^Float64(q - k))
end

function expand_dominated(e::Sum, x::Atom, k::Int)
    memo = Dict{String, Bool}()
    osc(a) = hasosc(a, x, memo)
    function split(B::Sum)                  # (A, δ), or nothing
        A, O = zeroS(), zeroS()
        for (m, c) in B.t
            t = monoS(m, c)
            any(p -> osc(p.first), m.fs) ? (O = addS(O, t)) : (A = addS(A, t))
        end
        (isempty(A.t) || isempty(O.t)) && return nothing
        δ = mulS(O, powS(A, Q(-1)))
        small = try
            L = bounded_limit(δ, x)
            L isa Sum && numzero(L, x) === true
        catch err
            err isa GruntzError || rethrow()
            false
        end
        return small ? (A, δ) : nothing
    end
    rem(δ, kind, q) = mulS(mkoscrem(δ, kind, q, k), powS(δ, Q(k)))
    function tr(s::Sum)::Sum
        res = zeroS()
        for (m, c) in s.t
            term = constS(c)
            for (a, q) in m.fs
                term = mulS(term, trpow(a, q))
            end
            res = addS(res, term)
        end
        return res
    end
    function trpow(a::Atom, q::Q)
        (a.kind === :leaf || !osc(a)) && return powS(atomS(a), q)
        if a.kind === :base
            B = tr(a.args[1]::Sum)
            sp = split(B)
            sp === nothing && return powS(B, q)
            A, δ = sp
            taylor = foldl(addS, (scaleS(powS(δ, Q(j)), binomq(q, j)) for j in 0:(k - 1)))
            return mulS(powS(A, q), addS(taylor, rem(δ, 2, q)))
        end
        a.kind === :fun || return powS(atomS(a), q)
        args = Sum[tr(u::Sum) for u in a.args]
        if a.head === :log
            sp = split(args[1])
            if sp !== nothing
                A, δ = sp
                taylor = foldl(addS, (scaleS(powS(δ, Q(j)), Q(isodd(j) ? 1 : -1) // j) for j in 1:(k - 1)); init = zeroS())
                return powS(addS(mklog(A), addS(taylor, rem(δ, 1, Q(1)))), q)
            end
        end
        return powS(mkfun(a.head, args), q)
    end
    return tr(e)
end

function _bounded_limit(e::Sum, x::Atom)
    R = OscRater(x)
    r = rate(R, e)
    L = lim(R, r.P)
    iv = r.iv
    iv === nothing && return L
    nolimit = GruntzError("the limit does not exist: the expression oscillates", :nolimit)
    if L isa Infinity
        positive(iv) && return L
        negative(iv) && return Infinity(-signof(L))
        # β near +1 and -1 infinitely often; not when it only touches 0, as then the
        # o(1) can decide (x (1 - cos(x)) + sqrt(x) -> oo)
        iv.exact && iv.lo < -SIGN_TOL && iv.hi > SIGN_TOL && throw(nolimit)
    else
        numzero(L, x) && return zeroS()
        iv.exact && iv.hi - iv.lo > SIGN_TOL && throw(nolimit)
    end
    return oscfail()
end
