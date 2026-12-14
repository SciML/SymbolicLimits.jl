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
# Gruntz's algorithm
# ---------------------------------------------------------------------------
const DEPTH = ScopedValue(0)   # the depth of recursion of `limitinf`

# The same limits are asked for many times over (comparing mrv classes, signs of
# leading coefficients): the results are cached for the extent of the context, which
# fixes the conditions they depend on. Sums are never mutated, so sharing is safe.
function limitinf(e::Sum, x::Atom)::Union{Sum, Infinity}
    hasleaf(e, x.key) || return e
    cache = CONTEXT[].limit_cache
    cache === nothing && return _limitinf(e, x)
    k = (skey(e), x.key)
    r = get(cache, k, nothing)
    r === nothing || return r::Union{Sum, Infinity}
    r = _limitinf(e, x)
    cache[k] = r
    return r
end

function _limitinf(e::Sum, x::Atom)::Union{Sum, Infinity}
    DEPTH[] > 120 && throw(
        GruntzError(
            "recursion limit reached: the expression is too " *
                "complicated for the algorithm as implemented"
        )
    )
    return with(DEPTH => DEPTH[] + 1) do
        c0, e0 = mrv_leadterm(e, x)
        if sign(e0) > 0
            zeroS()
        elseif sign(e0) < 0
            s = try
                sgn(c0, x)
            catch err
                err isa NeedSign || rethrow()
                return Infinity(0, err)
            end
            s == 0 && throw(GruntzError("could not determine the sign of the leading coefficient"))
            Infinity(s)
        else
            skey(c0) == skey(e) &&
                throw(GruntzError("no progress: leading coefficient equals the expression"))
            limitinf(c0, x)
        end
    end
end

# sign of e as x -> +oo (nonzero for nonzero e)
function sgn(c::Sum, x::Atom)::Int
    hasleaf(c, x.key) || return csign(c)
    if length(c.t) == 1
        m, co = first(c.t)
        sg = co < 0 ? -1 : 1
        simple = true
        for (a, e) in m.fs
            if hasleaf(a, x.key)
                if !(a == x || (a.kind === :fun && a.head === :exp))
                    simple = false
                    break
                end
            else
                # an even power of a parameter is positive where it is nonzero, which
                # outside case splitting it is taken to be (a^2 x)
                (iseven(numerator(e)) && isone(denominator(e)) && !CONTEXT[].cases) && continue
                s2 = csign(atomS(a))
                s2 == 0 && throw(GruntzError("zero constant factor"))
                if s2 < 0
                    isone(denominator(e)) || throw(GruntzError("complex power", :undefined))
                    isodd(numerator(e)) && (sg = -sg)
                end
            end
        end
        simple && return sg
    end
    L = limitinf(c, x)
    L isa Infinity && return signof(L)
    v = csign(L)
    v != 0 && return v
    c1, _ = mrv_leadterm(c, x)
    return sgn(c1, x)
end

logof(a::Atom) = (a.kind === :fun && a.head === :exp) ? a.args[1]::Sum : mklog(atomS(a))

function compare(a::Atom, b::Atom, x::Atom)
    c = limitinf(mulS(logof(a), powS(logof(b), Q(-1))), x)
    return c isa Infinity ? :gt : (numzero(c, x) ? :lt : :eq)
end

function mrv_max(f::Vector{Atom}, g::Vector{Atom}, x::Atom)
    isempty(f) && return g
    isempty(g) && return f
    any(a -> a in g, f) && return union(f, g)
    c = compare(f[1], g[1], x)
    return c === :gt ? f : c === :lt ? g : union(f, g)
end

function mrv(e::Sum, x::Atom)::Vector{Atom}
    Ω = Atom[]
    hasleaf(e, x.key) || return Ω
    for m in keys(e.t), (a, _) in m.fs
        Ω = mrv_max(Ω, mrv_atom(a, x), x)
    end
    return Ω
end

function mrv_atom(a::Atom, x::Atom)::Vector{Atom}
    hasleaf(a, x.key) || return Atom[]
    a.kind === :leaf && return Atom[a]
    a.kind === :base && return mrv(a.args[1]::Sum, x)
    if a.head === :exp
        u = a.args[1]::Sum
        L = limitinf(u, x)
        return L isa Infinity ? mrv_max(Atom[a], mrv(u, x), x) : mrv(u, x)
    end
    Ω = Atom[]
    for u in a.args
        Ω = mrv_max(Ω, mrv(u::Sum, x), x)
    end
    return Ω
end

function single_atom(s::Sum)
    length(s.t) == 1 || return nothing
    m, c = first(s.t)
    return (isone(c) && length(m.fs) == 1) ? m.fs[1].first : nothing
end

# returns (c0, e0) with e = c0 * w^e0 + ..., w -> 0+ the exponential of the mrv class
function mrv_leadterm(e::Sum, x::Atom)
    Ω = mrv(e, x)
    isempty(Ω) && return e, EX0
    if any(==(x), Ω)
        # move up: x -> exp(x). The mrv set is mapped, never recomputed (avoids infinite recursion).
        xup = mkexp(atomS(x))
        up = a -> a == x ? xup : nothing
        newΩ = Atom[]
        ok = true
        for a in Ω
            at = single_atom(subs_atoms(atomS(a), up))
            (at === nothing || at.kind !== :fun || at.head !== :exp) ? (ok = false) : push!(newΩ, at)
        end
        e = subs_atoms(e, up)
        # members that no longer occur (x of log(x), now x) are dropped, unless none
        # is left: a w made from one would give every term a power of w with a
        # parameter (x^a, a free)
        occurring = filter(a -> hasatom(e, a.key), newΩ)
        isempty(occurring) || (newΩ = occurring)
        Ω = ok ? newΩ : mrv(e, x)
        any(==(x), Ω) && throw(GruntzError("internal error while moving up"))
    end
    sort!(Ω; by = a -> length(a.key))
    g1 = Ω[1].args[1]::Sum
    σ = sgn(g1, x)
    wS = atomS(WLEAF)
    wpow = Dict{String, Sum}()      # exp(g_i) = w^(-σ c_i) * exp(g_i - c_i g_1)
    rest = Dict{String, Sum}()      # g_i - c_i g_1
    for a in Ω
        gi = a.args[1]::Sum
        ci = limitinf(mulS(gi, powS(g1, Q(-1))), x)
        ci isa Infinity && throw(GruntzError("internal error: mrv class is inconsistent"))
        cq = ratconst(ci)
        iszero(ci) && throw(GruntzError("internal error: mrv class is inconsistent"))
        # an irrational ratio: w^(-σ ci) is a leaf of its own; so is a rational one with a
        # large numerator or denominator (from floats, 18.94/1.0557), as in w^g, g the gcd
        # of the exponents (see `wgcd`), the exponents would be too large
        if cq === nothing || max(abs(numerator(cq)), denominator(cq)) > MAX_WRATIO
            wpow[a.key] = atomS(wpowatom(scaleS(ci, Q(-σ))))
            rest[a.key] = subS(gi, mulS(g1, ci))
        else
            wpow[a.key] = powS(wS, Q(-σ) * cq)
            rest[a.key] = subS(gi, scaleS(g1, cq))
        end
    end
    # The factor exp(g_i - c_i g_1) may itself contain members of Ω inside its
    # argument (e.g. exp(exp(-x)) = exp(w)), so it is rewritten recursively.
    memo = Dict{String, Sum}()
    function rewrite(a::Atom)
        haskey(wpow, a.key) || return nothing
        haskey(memo, a.key) && return memo[a.key]
        v = mulS(wpow[a.key], subs_atoms(mkexp(rest[a.key]), rewrite))
        memo[a.key] = v
        return v
    end
    f = subs_atoms(e, rewrite)
    logw = scaleS(g1, Q(-σ))                   # log(w) = -σ g1
    # Expanded in w^g, g the gcd of the exponents of w, every exponent is an integer:
    # exp(-x/40) is exp(x)^(-1/40), so w = exp(-x) occurs as w^(1/40), and a series in
    # w to order P would need 40 P terms in each nested function (sinh(tanh(x/40)))
    # (not for a tiny g, from exponents that were floats: exp(-18.94x) and exp(-1.0557x))
    g = wgcd(f)
    g !== nothing && max(numerator(g), denominator(g)) > MAX_WRATIO && (g = nothing)
    if g !== nothing && !isone(g)
        f = subs_atoms(f, a -> a == WLEAF ? powS(wS, inv(g)) : nothing)
        logw = scaleS(logw, g)
    end
    # the same precision in the original w
    maxP = g === nothing ? LEADTERM_MAXP : max(LEADTERM_MAXP, LEADTERM_MAXP / g)
    return leadterm(f, WLEAF, logw, x; maxP)
end

const MAX_WRATIO = 10_000

# The gcd of the exponents of w in s (in atoms too), or nothing when there is none, or
# when w^r with an irrational r occurs (see `wpowatom`)
function wgcd(s::Sum)
    g = Ref{Union{Nothing, Q}}(nothing)
    irr = Ref(false)
    function walk(s::Sum)
        for m in keys(s.t), (a, e) in m.fs
            if a == WLEAF
                g[] = g[] === nothing ? abs(e) : gcd(g[], e)
            elseif iswleaf(a)
                irr[] = true
            elseif a.kind !== :leaf
                foreach(u -> walk(u::Sum), a.args)
            end
        end
        return
    end
    walk(s)
    return irr[] ? nothing : g[]
end

# At x -> +oo every expression handled here has an eventual constant sign, so
# sign(u) is that constant and abs(u) = sign(u) * u; floor(u) is eventually constant
# too (see `resolve_floor`). Inner abs, sign and floor are resolved first. An abs or
# sign of a constant whose sign cannot be decided (free parameter) stays as an atom.
# erf(u), for u -> ±oo, is rewritten as ±(1 - exp(-u^2) erfs(±u)), so that the
# exponential takes part in the mrv comparisons (as in SymPy's gruntz).
function resolve_piecewise(e::Sum, x::Atom)
    function res(a::Atom)
        (a.kind === :fun && a.head in (:abs, :sign, :floor, :erf, :gamma, :sinint, :cosint, :erfi, :altsign, :lambertw, :carg, :expinti, :besselk, :besseli, :besselj, :airyai, :airybi, :airyaiprime, :airybiprime, :zeta, :polygamma, :polygammav, :cbrt, :li2, :uigamma)) ||
            return nothing
        if a.head === :uigamma
            s = subs_atoms(a.args[1]::Sum, res)
            z = subs_atoms(a.args[2]::Sum, res)
            result = resolve_uigamma(s, z, x)
            return hasleaf(s, x.key) || hasleaf(z, x.key) ? subs_atoms(result, res) : result
        end
        a.head === :carg && return resolve_carg(subs_atoms(a.args[1]::Sum, res), subs_atoms(a.args[2]::Sum, res), x)
        u = subs_atoms(a.args[1]::Sum, res)
        a.head === :altsign && return resolve_altsign(u, x)
        a.head === :lambertw && return resolve_lambertw(u, x)
        a.head in (:sinint, :cosint, :erfi) && return resolve_infinite(a.head, u, x)
        a.head === :expinti && return resolve_expinti(u, x)
        a.head === :besselk && return resolve_besselk(u, a.args[2]::Sum, x)
        a.head === :besseli && return resolve_besseli(u, a.args[2]::Sum, x)
        a.head === :besselj && return resolve_besselj(u, a.args[2]::Sum, x)
        a.head in AIRY_HEADS && return resolve_airy(a.head, u, x)
        if a.head === :zeta     # at finite points by `zetaPS`; not at infinity
            hasleaf(u, x.key) && limitinf(u, x) isa Infinity &&
                throw(GruntzError("zeta of an argument that tends to infinity is not supported"))
            return mkzeta(u)
        end
        a.head === :floor && return resolve_floor(u, x)
        a.head === :gamma && return resolve_gamma(u, x)
        a.head === :polygamma && return resolve_polygamma(u, Int(ratconst(a.args[2]::Sum)::Q), x)
        a.head === :polygammav && return resolve_polygammav(u, subs_atoms(a.args[2]::Sum, res), x)
        a.head === :erf && return resolve_erf(u, x)
        a.head === :cbrt && return subs_atoms(resolve_cbrt(u, x), res)
        a.head === :li2 && return resolve_li2(u, x)
        sg = hasleaf(u, x.key) ? try
                sgn(u, x)
        catch err
                # an oscillating argument (abs(sin(x))) is left to `bounded_limit`
                (err isa GruntzError && err.msg == OSC_MSG && a.head === :abs) || rethrow()
                nothing
        end : try
                csign(u)
        catch err
                err isa NeedSign ? nothing : rethrow()
        end
        sg === nothing && return a.head === :abs ? mkabs(u) : mksign(u)
        return a.head === :abs ? scaleS(u, Q(sg)) : constS(sg)
    end
    return subs_atoms(e, res)
end

# cbrt(u), the real cube root. For u with a nonzero finite limit L, cbrt(L) (u/L)^(1/3),
# u/L tending to 1: no sign of a parameter is needed (cbrt(a^2 x) at x = a is a, for
# either sign of a). Otherwise (u tends to 0 or ±oo) sign(u) |u|^(1/3), whose sign and
# abs are then resolved.
function resolve_cbrt(u::Sum, x::Atom)
    hasleaf(u, x.key) || return mkcbrt(u)
    L = limitinf(u, x)
    if L isa Sum && !isempty(L.t)
        z = zerostate(L)
        if z === false
            return mulS(mkcbrt(L), powS(mulS(u, powS(L, Q(-1))), Q(1) // 3))
        end
        z isa NeedSign && throw(z)
    end
    return mulS(mksign(u), powS(mkabs(u), Q(1) // 3))
end

# gamma(s, z), the upper incomplete gamma function. For s -> +oo, z constant and
# positive: gamma(s) - z^s exp(-z) igs(s, z), igs(s, z) = Σ_(k>=0) z^k/(s (s+1)...(s+k))
# having a series in 1/s (see `igsPS`). For z -> +oo, s constant: z^(s-1) exp(-z)
# igz(z, s), igz having the asymptotic series Σ_k (s-1)(s-2)...(s-k) z^(-k).
function resolve_uigamma(s::Sum, z::Sum, x::Atom)
    hs, hz = hasleaf(s, x.key), hasleaf(z, x.key)
    (hs || hz) || return mkuigamma(s, z)
    unsupported = GruntzError(
        "gamma(s, z) is supported only for s -> +oo with z constant, " *
            "or z -> +oo with s constant"
    )
    (hs && hz) && throw(unsupported)
    if hs
        L = limitinf(s, x)
        (L isa Infinity && signof(L) > 0) || throw(unsupported)
        csign(z) > 0 || throw(unsupported)
        ig = atomS(funatom(:igs, Sum[s, z]))
        return subS(mkgamma(s), mulS(mulS(mkexp(subS(mulS(s, mklog(z)), z)), ig), oneS()))
    end
    L = limitinf(z, x)
    (L isa Infinity && signof(L) > 0) || throw(unsupported)
    return mulS(mulS(mkpow(z, subS(s, oneS())), mkexp(negS(z))), atomS(funatom(:igz, Sum[z, s])))
end

# li2(u): for u -> -oo, by the inversion formula -π²/6 - log(-u)²/2 - li2(1/u); for u -> 1
# from below, where log(1 - u) is singular, by the reflection formula
# π²/6 - log(u) log(1 - u) - li2(1 - u); for u tending to a number below 1, by Taylor's
# series (see `li2PS`). Above 1 it is not real.
function resolve_li2(u::Sum, x::Atom)
    hasleaf(u, x.key) || return mkli2(u)
    notreal() = throw(GruntzError("li2 of a number above 1 is not real", :undefined))
    L = limitinf(u, x)
    p2 = powS(atomS(PI_ATOM), Q(2))
    if L isa Infinity
        signof(L) > 0 && notreal()
        l = mklog(negS(u))
        return subS(negS(addS(scaleS(p2, Q(1) // 6), scaleS(mulS(l, l), Q(1) // 2))), mkli2(powS(u, Q(-1))))
    end
    t = subS(oneS(), u)
    s = csign(subS(oneS(), L))
    s < 0 && notreal()
    s > 0 && return mkli2(u)
    sgn(t, x) > 0 || notreal()
    return subS(subS(scaleS(p2, Q(1) // 6), mulS(mklog(u), mklog(t))), mkli2(t))
end

function resolve_erf(u::Sum, x::Atom)
    hasleaf(u, x.key) || return mkerf(u)
    L = limitinf(u, x)
    L isa Infinity || return mkerf(u)
    σ = Q(signof(L))
    return scaleS(subS(oneS(), mulS(mkexp(negS(mulS(u, u))), mkerfs(scaleS(u, σ)))), σ)
end

# (-1)^u: for u -> ±oo the sign of a sequence, cos(π u), which oscillates; otherwise
# not real
function resolve_altsign(u::Sum, x::Atom)
    hasleaf(u, x.key) && limitinf(u, x) isa Infinity && return mkcos(mulS(atomS(PI_ATOM), u))
    throw(GruntzError("power of a negative number with a non-integer exponent", :undefined))
end

# lambertw(u). For u -> +oo, wexp(log(u)): W(u) ~ log(u) has its asymptotic series in
# log(u) and log(log(u)), which is computed when log(u) tends to infinity in the expansion
# variable (see `wexpPS`). Otherwise u must tend to a limit above the branch point -1/e.
function resolve_lambertw(u::Sum, x::Atom)
    hasleaf(u, x.key) || return mklambertw(u)
    L = limitinf(u, x)
    if L isa Infinity
        signof(L) > 0 || throw(GruntzError("lambertw of a number below -1/e is not real", :undefined))
        return mkwexp(mklog(u))
    end
    s = csign(addS(L, mkexp(constS(Q(-1)))))
    s == 0 && throw(GruntzError("lambertw at its branch point -1/e is not supported"))
    s < 0 && throw(GruntzError("lambertw of a number below -1/e is not real", :undefined))
    return mklambertw(u)
end

# gamma(u), for u -> +oo, by Stirling's formula: exp((u - 1/2) log(u) - u + log(2π)/2 +
# lgrem(u)), lgrem having an asymptotic series in 1/u (see `lgremPS`). At a finite limit,
# a pole included, by its Laurent series (see `gammaPS`); u -> -oo is not supported.
function resolve_gamma(u::Sum, x::Atom)
    hasleaf(u, x.key) || return mkgamma(u)
    L = limitinf(u, x)
    L isa Infinity || return mkgamma(u)
    signof(L) > 0 ||
        throw(GruntzError("gamma is supported only for an argument that tends to +oo or to a finite limit"))
    half = Q(1) // 2
    l2pi = mklog(scaleS(atomS(PI_ATOM), Q(2)))
    return mkexp(addS(subS(mulS(subS(u, constS(half)), mklog(u)), u), addS(scaleS(l2pi, half), mklgrem(u))))
end

# polygamma(k, u): for u -> +oo, log(u) + psiaux(u, 0) or psiaux(u, k) (see `psiauxPS`);
# at a finite limit, Taylor's series, or the recurrence at a pole (see `polygammaPS`).
# For u -> -oo the poles accumulate.
# polygamma(ν, u) with an order ν in x that tends to an integer m >= 0, at an argument
# with a finite limit that is not a pole: polygamma(m, u) + O(ν - m), the function being
# analytic in both there (SymPy #5415: polygamma(2 + 1/x, 3 + exp(-x)) -> polygamma(2, 3)).
# The O term (`bigO`) has no known coefficients, so a limit that needs them fails. At an
# argument tending to infinity the order enters the growth (u^-ν), and it is not supported.
function resolve_polygammav(u::Sum, ν::Sum, x::Atom)
    Lν = limitinf(ν, x)
    m = Lν isa Infinity ? nothing : ratconst(Lν)
    (m !== nothing && isinteger(m) && m >= 0) ||
        throw(GruntzError("polygamma is supported only for an order that tends to a nonnegative integer"))
    Lu = hasleaf(u, x.key) ? limitinf(u, x) : u
    Lu isa Infinity &&
        throw(GruntzError("polygamma with a varying order is not supported for an argument that tends to infinity"))
    r = ratconst(Lu)
    (r !== nothing && isinteger(r) && r <= 0) && throw(GruntzError("polygamma has a pole at $(numerator(r))", :undefined))
    d = subS(ν, constS(m))
    p = resolve_polygamma(u, Int(m), x)
    return isempty(d.t) ? p : addS(p, mkaux(:bigO, d))
end

function resolve_polygamma(u::Sum, k::Int, x::Atom)
    hasleaf(u, x.key) || return mkpolygamma(k, u)
    L = limitinf(u, x)
    L isa Infinity || return mkpolygamma(k, u)
    signof(L) > 0 || throw(GruntzError("polygamma of an argument that tends to -oo (poles accumulate)"))
    return k == 0 ? addS(mklog(u), mkpsiaux(u, 0)) : mkpsiaux(u, k)
end

# sinint, cosint and erfi of an argument that tends to ±oo, rewritten with their
# auxiliary functions (see `mkodd`); sinint and erfi are odd. The oscillating sin and
# cos are left to `bounded_limit`. An argument with a finite limit is expanded by
# Taylor's series (see `specialPS`); for cosint it must tend to a positive number, or to
# 0 from above.
function resolve_infinite(h::Symbol, u::Sum, x::Atom)
    rebuild() = h === :cosint ? mkcosint(u) : mkodd(h, u)
    hasleaf(u, x.key) || return rebuild()
    L = limitinf(u, x)
    if !(L isa Infinity)
        if h === :cosint
            s = csign(L)
            s == 0 && (s = sgn(u, x))
            s > 0 || throw(GruntzError("cosint of a negative number is not real", :undefined))
        end
        return rebuild()
    end
    σ = signof(L)
    h === :cosint && σ < 0 && throw(GruntzError("cosint of a negative number is not real", :undefined))
    v = scaleS(u, Q(σ))                     # v -> +oo
    if h === :erfi                          # erfi(u) = 2/sqrt(π) exp(u^2) dawson(u)
        k = scaleS(powS(atomS(PI_ATOM), -Q(1) // 2), Q(2 * σ))
        return mulS(k, mulS(mkexp(mulS(u, u)), mkaux(:dawson, v)))
    end
    f, g = mkaux(:fsi, v), mkaux(:gsi, v)
    if h === :sinint
        s = subS(scaleS(atomS(PI_ATOM), Q(1) // 2), addS(mulS(f, mkcos(v)), mulS(g, mksin(v))))
        return scaleS(s, Q(σ))
    end
    return subS(mulS(f, mksin(v)), mulS(g, mkcos(v)))
end

# expinti(u): for u -> ±oo, exp(u) eiaux(u); at finite points by Taylor's series (see
# `specialPS`)
function resolve_expinti(u::Sum, x::Atom)
    hasleaf(u, x.key) && limitinf(u, x) isa Infinity && return mulS(mkexp(u), mkaux(:eiaux, u))
    return mkexpinti(u)
end

# besselj(ν, u): for u -> 0, (u/2)^ν jred(u, ν), jred entire (see `jredPS`), so that the
# order may be a parameter; at another finite limit by Taylor's series (see
# `besseljPS`). For u -> ±oo it oscillates, and is not supported.
function resolve_besselj(u::Sum, ν::Sum, x::Atom)
    hasleaf(u, x.key) || return mkbesselj(ν, u)
    L = limitinf(u, x)
    L isa Infinity && throw(GruntzError("besselj of an argument that tends to infinity is not supported"))
    isempty(L.t) || return mkbesselj(ν, u)
    return mulS(mkpow(scaleS(u, Q(1) // 2), ν), mkjred(u, ν))
end

# besseli(ν, u): for u -> +oo, exp(u)/sqrt(2πu) iaux(u); at a finite limit by Taylor's
# series, or its series at 0 (see `besseliPS`). For u < 0, I_n(u) = (-1)^n I_n(-u) for an
# integer n; otherwise it is not real (see `apply_op_c` for its complex value).
function resolve_besseli(u::Sum, ν::Sum, x::Atom)
    nu = ratconst(ν)::Q
    L = hasleaf(u, x.key) ? limitinf(u, x) : u
    s = L isa Infinity ? signof(L) : csign(L)
    s == 0 && hasleaf(u, x.key) && (s = sgn(u, x))
    if s < 0
        isinteger(nu) || throw(GruntzError("besseli of a negative number is not real", :undefined))
        return scaleS(resolve_besseli(negS(u), ν, x), Q(iseven(numerator(nu)) ? 1 : -1))
    end
    L isa Infinity || return mkbesseli(ν, u)
    k = powS(mulS(scaleS(atomS(PI_ATOM), Q(2)), u), -Q(1) // 2)
    return mulS(mulS(k, mkexp(u)), mkiaux(u, ν))
end

# airyai(u), airybi(u) and their derivatives airyaiprime, airybiprime. For u positive
# near the limit point (u -> +oo in particular), with ζ = 2/3 u^(3/2) (DLMF 9.6.1-9.6.3):
#   Ai(u) = sqrt(u/3) K_(1/3)(ζ)/π,   Bi(u) = sqrt(u/3) (I_(-1/3)(ζ) + I_(1/3)(ζ)),
#   Ai'(u) = -u K_(2/3)(ζ)/(π√3),     Bi'(u) = u/√3 (I_(-2/3)(ζ) + I_(2/3)(ζ)).
# For u -> -oo, with v = -u, ζ = 2/3 v^(3/2), θ = ζ - π/4 (DLMF 9.7.9-9.7.12):
#   Ai(u) = (cos θ P(ζ) + sin θ Q(ζ))/(√π v^(1/4)),  Bi(u) = (-sin θ P(ζ) + cos θ Q(ζ))/(√π v^(1/4)),
#   Ai'(u) = v^(1/4) (sin θ R(ζ) - cos θ S(ζ))/√π,   Bi'(u) = v^(1/4) (cos θ R(ζ) + sin θ S(ζ))/√π,
# P, Q, R, S (airyp, ...) having asymptotic series (see `auxPS`); the oscillation is left to
# `bounded_limit`. At other finite points with u <= 0 they are not supported.
const AIRY_HEADS = (:airyai, :airybi, :airyaiprime, :airybiprime)
function resolve_airy(h::Symbol, u::Sum, x::Atom)
    prime = h in (:airyaiprime, :airybiprime)
    isai = h in (:airyai, :airyaiprime)
    if hasleaf(u, x.key)
        L = limitinf(u, x)
        if L isa Infinity && signof(L) < 0
            v = negS(u)
            ζ = scaleS(powS(v, Q(3) // 2), Q(2) // 3)
            θ = subS(ζ, scaleS(atomS(PI_ATOM), Q(1) // 4))
            c, s = mkcos(θ), mksin(θ)
            k = mulS(powS(atomS(PI_ATOM), -Q(1) // 2), powS(v, Q(prime ? 1 : -1) // 4))
            if prime
                R, S = mkaux(:airyr, ζ), mkaux(:airys, ζ)
                return mulS(k, isai ? subS(mulS(s, R), mulS(c, S)) : addS(mulS(c, R), mulS(s, S)))
            end
            P, Qa = mkaux(:airyp, ζ), mkaux(:airyq, ζ)
            return mulS(k, isai ? addS(mulS(c, P), mulS(s, Qa)) : subS(mulS(c, Qa), mulS(s, P)))
        end
        pos = L isa Infinity ? true : (s = csign(L); s > 0 || (s == 0 && sgn(u, x) > 0))
        pos || throw(GruntzError("$h is supported only for an argument that is positive near the limit point, or tends to ±oo"))
    else         # a constant: rewritten as well when positive, so that Ai(x) - Ai(1) cancels
        s = csign(u)
        if s == 0 && isempty(u.t)     # Ai(0) = 3^(-2/3)/Γ(2/3), Bi(0) = 3^(-1/6)/Γ(2/3),
            # Ai'(0) = -3^(-1/3)/Γ(1/3), Bi'(0) = 3^(1/6)/Γ(1/3)
            e, g, sg = h === :airyai ? (-Q(2) // 3, Q(2) // 3, 1) : h === :airybi ? (-Q(1) // 6, Q(2) // 3, 1) :
                h === :airyaiprime ? (-Q(1) // 3, Q(1) // 3, -1) : (Q(1) // 6, Q(1) // 3, 1)
            return scaleS(mulS(powS(constS(Q(3)), e), powS(mkgamma(constS(g)), Q(-1))), Q(sg))
        end
        s > 0 || return mkairy(h, u)
    end
    ζ = scaleS(powS(u, Q(3) // 2), Q(2) // 3)
    ν = constS(prime ? Q(2) // 3 : Q(1) // 3)
    k = prime ? scaleS(mulS(u, powS(constS(Q(3)), -Q(1) // 2)), Q(isai ? -1 : 1)) :
        powS(scaleS(u, Q(1) // 3), Q(1) // 2)
    isai && return mulS(mulS(k, powS(atomS(PI_ATOM), Q(-1))), resolve_besselk(ζ, ν, x))
    return mulS(k, addS(resolve_besseli(ζ, ν, x), resolve_besseli(ζ, negS(ν), x)))
end

# besselk(ν, u): for u -> +oo, sqrt(π/(2u)) exp(-u) kaux(u); at a positive finite limit by
# Taylor's series (see `besselkPS`), and for u -> 0+ by its expansion at 0. Not real for
# u < 0.
function resolve_besselk(u::Sum, ν::Sum, x::Atom)
    L = hasleaf(u, x.key) ? limitinf(u, x) : u
    if L isa Infinity
        signof(L) > 0 || throw(GruntzError("besselk of a negative number is not real", :undefined))
        k = powS(mulS(scaleS(atomS(PI_ATOM), Q(1) // 2), powS(u, Q(-1))), Q(1) // 2)
        return mulS(mulS(k, mkexp(negS(u))), mkkaux(u, ν))
    end
    s = csign(L)
    if s == 0                            # u -> 0: by the expansion at 0 (see `besselk0PS`)
        (hasleaf(u, x.key) && sgn(u, x) > 0) ||
            throw(
            GruntzError(
                hasleaf(u, x.key) ? "besselk of a negative number is not real" :
                    "besselk has a singularity at 0", :undefined
            )
        )
        return mkbesselk(ν, u)
    end
    s < 0 && throw(GruntzError("besselk of a negative number is not real", :undefined))
    return mkbesselk(ν, u)
end

# floor(u) for x -> +oo, u tending to a finite L: floor(L) when L is not an integer;
# when it is, L or L - 1 as u approaches it from above or below (a jump). A
# constant u with a parameter stays as a `floor` atom; a limit L with a parameter
# is an error, as whether it is an integer cannot be decided.
function resolve_floor(u::Sum, x::Atom)
    hasx = hasleaf(u, x.key)
    L = hasx ? limitinf(u, x) : u
    # u - 1 < floor(u) <= u: floor(u) = u - fracpart(u), fracpart bounded in [0, 1)
    # (see `bounded_limit`), so x floor(1/x) -> 1 at 0⁺
    L isa Infinity && return subS(u, atomS(funatom(:fracpart, Sum[u])))
    r = ratconst(L)
    if r === nothing
        if surely_free(L)
            hasx || return mkfloor(u)
            throw(
                GruntzError(
                    "the argument of floor tends to a limit with a parameter, " *
                        "which may or may not be an integer"
                )
            )
        end
        b = refine_bounds(L) do (lo, hi)
            n = bound_floor(lo)
            return n == bound_floor(hi) && lo > n
        end
        b === nothing && throw(GruntzError("cannot resolve the integer boundary of floor"))
        lo, hi = b
        max(bound_abs(lo), bound_abs(hi)) < big(2)^4096 ||
            throw(GruntzError("cannot resolve the integer boundary of floor"))
        n = floor(BigInt, hi)
        lo > n && return constS(n)
        lo > n - 1 || throw(GruntzError("cannot resolve the integer boundary of floor"))
        sg = csign(subS(L, constS(n)))
        sg < 0 && return constS(n - 1)
        sg > 0 && return constS(n)
        r = Q(n)
    end
    isinteger(r) || return constS(floor(r))
    d = subS(u, constS(r))
    (hasx && !isempty(d.t)) || return constS(r)
    return constS(sgn(d, x) > 0 ? r : r - 1)
end

# An oscillating subexpression (sin(x)) stops Gruntz's algorithm; the limit is then
# decided by bounds where it can be (see `bounded_limit`)
function limit_pos(e::Sum, x::Atom)
    e = resolve_piecewise(e, x)
    return try
        limitinf(e, x)
    catch err
        (err isa GruntzError && err.kind === :fail && err.msg == OSC_MSG) || rethrow()
        bounded_limit(merge_trig(e, x), x)
    end
end

# Combine matching squares before range estimation treats the atoms as
# independent. This also covers the real part of z * conj(z).
function combine_trig_squares(e::Sum)
    result = e
    for (m, c) in e.t
        length(m.fs) == 1 || continue
        a, q = only(m.fs)
        a.kind === :fun && a.head === :cos && q == 2 || continue
        sine = powS(mksin(a.args[1]::Sum), Q(2))
        length(sine.t) == 1 && haskey(e.t, first(keys(sine.t))) || continue
        result = subS(result, monoS(m, c))
        result = addS(result, scaleS(subS(oneS(), sine), c))
    end
    return result
end

# Oscillating sin(u) and cos(u) whose arguments differ by a quantity with a finite limit
# are written with one argument v, by sin(v + d) = sin(v) cos(d) + cos(v) sin(d) and
# cos(v + d) = cos(v) cos(d) - sin(v) sin(d), d = u - v (and likewise for u = -v + d),
# so that cancellations show: sin(x + 1/x) - sin(x) = sin(x) (cos(1/x) - 1) +
# cos(x) sin(1/x), each term a bounded factor times one that tends to 0.
function merge_trig(e::Sum, x::Atom)
    e = combine_trig_squares(e)
    args = Dict{String, Sum}()
    function collect!(s::Sum)
        for m in keys(s.t), (a, _) in m.fs
            (a.kind === :leaf || !hasleaf(a, x.key)) && continue
            foreach(u -> collect!(u::Sum), a.args)
            a.kind === :fun && a.head in (:sin, :cos) || continue
            u = a.args[1]::Sum
            haskey(args, skey(u)) && continue
            L = try
                limitinf(u, x)
            catch err
                err isa GruntzError || rethrow()
                nothing
            end
            L isa Infinity && (args[skey(u)] = u)
        end
        return
    end
    collect!(e)
    length(args) < 2 && return e
    finite(d) = try
        !(limitinf(d, x) isa Infinity)
    catch err
        err isa GruntzError || rethrow()
        false
    end
    reps = Sum[]                 # one argument v for each class, shortest first
    rep = Dict{String, Tuple{Sum, Int, Sum}}()  # key of u => (v, ±1, d) with u = ±v + d
    for u in sort!(collect(values(args)); by = u -> (length(skey(u)), skey(u)))
        found = false
        for v in reps
            for s in (1, -1)
                d = subS(u, scaleS(v, Q(s)))
                if finite(d)
                    rep[skey(u)] = (v, s, d)
                    found = true
                    break
                end
            end
            found && break
        end
        found || push!(reps, u)
    end
    isempty(rep) && return e
    function f(a::Atom)
        (a.kind === :fun && a.head in (:sin, :cos)) || return nothing
        r = get(rep, skey(a.args[1]::Sum), nothing)
        r === nothing && return nothing
        v, s, d = r
        sv, cv, sd, cd = scaleS(mksin(v), Q(s)), mkcos(v), mksin(d), mkcos(d)   # sin(±v), cos(±v)
        return a.head === :sin ? addS(mulS(sv, cd), mulS(cv, sd)) : subS(mulS(cv, cd), mulS(sv, sd))
    end
    return subs_atoms(e, f)
end
