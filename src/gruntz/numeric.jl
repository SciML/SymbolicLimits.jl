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

const ConstantBounds = Tuple{BigFloat, BigFloat}
const BOUNDS_PRECISION = ScopedValue{Union{Nothing, Int}}(nothing)

bounds_precision() = @something BOUNDS_PRECISION[] precision(BigFloat)
bound_float(x, mode = RoundNearest) = BigFloat(x, mode; precision = bounds_precision())

# The MPFR library Julia's `BigFloat` uses: on Julia 1.14 a lazily loaded library that
# is not found by name on Windows.
const libmpfr = Base.MPFR.libmpfr

# MPFR operations here take their working precision and rounding explicitly.
for (op, mpfr) in (
        (:bound_neg, :mpfr_neg), (:bound_exp, :mpfr_exp),
        (:bound_log, :mpfr_log), (:bound_log1p, :mpfr_log1p), (:bound_atan, :mpfr_atan),
        (:bound_sin, :mpfr_sin), (:bound_cos, :mpfr_cos), (:bound_erf, :mpfr_erf),
        (:bound_gamma, :mpfr_gamma), (:bound_digamma, :mpfr_digamma), (:bound_zeta, :mpfr_zeta),
        (:bound_airyai, :mpfr_ai), (:bound_expinti, :mpfr_eint), (:bound_erfc, :mpfr_erfc),
        (:bound_dilog, :mpfr_li2),
    )
    @eval function $op(x::BigFloat)
        z = BigFloat(; precision = precision(x))
        ccall(($(QuoteNode(mpfr)), libmpfr), Cint, (Ref{BigFloat}, Ref{BigFloat}, Cint), z, x, 0)
        return z
    end
end

for (op, mpfr) in (
        (:bound_add, :mpfr_add), (:bound_sub, :mpfr_sub), (:bound_mul, :mpfr_mul),
        (:bound_div, :mpfr_div), (:bound_pow, :mpfr_pow),
    )
    @eval function $op(x::BigFloat, y::BigFloat)
        z = BigFloat(; precision = max(precision(x), precision(y)))
        ccall(($(QuoteNode(mpfr)), libmpfr), Cint, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Cint), z, x, y, 0)
        return z
    end
end

function bound_pow(x::BigFloat, n::BigInt)
    z = BigFloat(; precision = precision(x))
    ccall((:mpfr_pow_z, libmpfr), Cint, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigInt}, Cint), z, x, n, 0)
    return z
end

function bound_floor(x::BigFloat)
    z = BigFloat(; precision = precision(x))
    ccall((:mpfr_floor, libmpfr), Cint, (Ref{BigFloat}, Ref{BigFloat}), z, x)
    return z
end

bound_abs(x::BigFloat) = signbit(x) ? bound_neg(x) : x

struct NumericCache
    precision::Int
    rounding::RoundingMode
    atoms::Dict{Atom, ConstantBounds}
end
NumericCache() = NumericCache(bounds_precision(), rounding(BigFloat), Dict{Atom, ConstantBounds}())

# MPFR rounds each primitive to an adjacent representable number. Stepping
# outward also encloses the exact result at underflow and overflow.
lower(x::BigFloat) = prevfloat(x)
upper(x::BigFloat) = nextfloat(x)

function constant_bounds(lo::BigFloat, hi::BigFloat)
    return isfinite(lo) && isfinite(hi) ? (lo, hi) : nothing
end

function add_bounds(a::ConstantBounds, b::ConstantBounds)
    a[1] == a[2] == 0 && return b
    b[1] == b[2] == 0 && return a
    return constant_bounds(lower(bound_add(a[1], b[1])), upper(bound_add(a[2], b[2])))
end

function mul_bounds(a::ConstantBounds, b::ConstantBounds)
    if a[1] == a[2] == 1
        return b
    elseif b[1] == b[2] == 1
        return a
    end
    products = (bound_mul(a[1], b[1]), bound_mul(a[1], b[2]), bound_mul(a[2], b[1]), bound_mul(a[2], b[2]))
    return constant_bounds(lower(minimum(products)), upper(maximum(products)))
end

function pow_bounds(a::ConstantBounds, e::Q)
    isone(e) && return a
    lo, hi = a
    if isinteger(e)
        n = numerator(e)
        n < 0 && lo <= 0 <= hi && return nothing
        p, q = bound_pow(lo, n), bound_pow(hi, n)
        minval = iseven(n) && lo <= 0 <= hi ? bound_float(0) : lower(min(p, q))
        return constant_bounds(minval, upper(max(p, q)))
    end
    (lo < 0 || (iszero(lo) && e < 0)) && return nothing
    exponent = closed_bounds(e)
    exponent === nothing && return nothing
    p, q = exponent
    (p <= 0 <= q) && return nothing
    values = (bound_pow(lo, p), bound_pow(lo, q), bound_pow(hi, p), bound_pow(hi, q))
    return constant_bounds(max(bound_float(0), lower(minimum(values))), upper(maximum(values)))
end

function constant_bounds(x::Union{Q, Atom, Sum}, bits::Int = bounds_precision())
    return with(() -> closed_bounds(x), BOUNDS_PRECISION => bits)
end

function closed_bounds(q::Q)
    n, d = abs(numerator(q)), denominator(q)
    p, r = bound_float(n, RoundDown), bound_float(n, RoundUp)
    a, b = bound_float(d, RoundDown), bound_float(d, RoundUp)
    all(isfinite, (p, r, a, b)) || return nothing
    iszero(n) && return (p, r)
    if a == b == 1
        return q > 0 ? (p, r) : (bound_neg(r), bound_neg(p))
    end
    lo, hi = max(bound_float(0), lower(bound_div(p, b))), upper(bound_div(r, a))
    return q > 0 ? constant_bounds(lo, hi) : constant_bounds(bound_neg(hi), bound_neg(lo))
end

function lipschitz_bounds(f, (lo, hi)::ConstantBounds)
    # f has Lipschitz constant 1 and range in [-1, 1].
    v = f(lo)
    width = upper(bound_sub(hi, lo))
    return (
        max(bound_float(-1), lower(bound_sub(lower(v), width))),
        min(bound_float(1), upper(bound_add(upper(v), width))),
    )
end

function closed_bounds(a::Atom)
    cache = CONTEXT[].numeric_cache
    if cache !== nothing && cache.precision == bounds_precision() &&
            cache.rounding === rounding(BigFloat) && a.kind !== :leaf &&
            all(u -> ratconst(u::Sum) !== nothing, a.args)
        bounds = get(cache.atoms, a, nothing)
        bounds === nothing || return bounds
        bounds = evaluate_atom_bounds(a)
        bounds === nothing || (cache.atoms[a] = bounds)
        return bounds
    end
    return evaluate_atom_bounds(a)
end

function evaluate_atom_bounds(a::Atom)
    if a.kind === :leaf
        h = a.head
        if h === Base.MathConstants.golden
            return endpoints((SpecialInterval(1) + SpecialInterval(5)^(1 // 2)) / SpecialInterval(2))
        end
        h === π || h === Base.MathConstants.eulergamma || h === Base.MathConstants.catalan || return nothing
        return (bound_float(h, RoundDown), bound_float(h, RoundUp))
    elseif a.kind === :base
        return closed_bounds(a.args[1]::Sum)
    end

    h, u = a.head, a.args[1]::Sum
    if h === :log && get(u.t, ONEMONO, zero(Q)) == 1
        b = closed_bounds(subS(u, oneS()))
        (b === nothing || b[1] <= -1) && return nothing
        return constant_bounds(lower(bound_log1p(b[1])), upper(bound_log1p(b[2])))
    end

    b = closed_bounds(u)
    b === nothing && return nothing
    lo, hi = b
    if h === :exp
        return constant_bounds(max(bound_float(0), lower(bound_exp(lo))), upper(bound_exp(hi)))
    elseif h === :log
        lo > 0 || return nothing
        return constant_bounds(lower(bound_log(lo)), upper(bound_log(hi)))
    elseif h === :atan
        return constant_bounds(lower(bound_atan(lo)), upper(bound_atan(hi)))
    elseif h === :erf
        return constant_bounds(lower(bound_erf(lo)), upper(bound_erf(hi)))
    elseif h === :sin || h === :cos
        return lipschitz_bounds(h === :sin ? bound_sin : bound_cos, b)
    elseif h === :abs
        return (lo <= 0 <= hi ? bound_float(0) : min(bound_abs(lo), bound_abs(hi)), max(bound_abs(lo), bound_abs(hi)))
    elseif h === :sign
        sg = bounds_sign(b)
        return sg === nothing ? nothing : closed_bounds(Q(sg))
    elseif h === :floor
        return (bound_floor(lo), bound_floor(hi))
    elseif h === :fracpart
        f = bound_floor(lo)
        f == bound_floor(hi) || return (bound_float(0), bound_float(1))
        return add_bounds(b, (bound_neg(f), bound_neg(f)))
    end
    return special_bounds(h, b, a.args)
end

function closed_bounds(s::Sum)
    r = ratconst(s)
    r === nothing || return closed_bounds(r)
    acc = closed_bounds(zero(Q))
    for (m, c) in s.t
        v = closed_bounds(c)
        v === nothing && return nothing
        for (a, e) in m.fs
            b = closed_bounds(a)
            b === nothing && return nothing
            p = pow_bounds(b, e)
            p === nothing && return nothing
            v = mul_bounds(v, p)
            v === nothing && return nothing
        end
        acc = add_bounds(acc, v)
        acc === nothing && return nothing
    end
    return acc
end

bounds_sign((lo, hi)::ConstantBounds) = lo > 0 ? 1 : hi < 0 ? -1 : lo == hi == 0 ? 0 : nothing

function refine_bounds(f, s::Sum)
    bits = bounds_precision()
    b = constant_bounds(s, bits)
    b !== nothing && f(b) && return b
    if bits < 512
        b = constant_bounds(s, 512)
        b !== nothing && f(b) && return b
    end
    c = with(() -> factored_bounds(s), BOUNDS_PRECISION => max(bits, 512))
    return c !== nothing && f(c) ? c : b
end

# Bounds of `s` as the product of the monomial common to its terms and the remaining sum.
# Bounding each term on its own widens the common monomial once per term, which hides the
# value of (1 - c) / (1 - c) for a tiny 1 - c.
function factored_bounds(s::Sum)
    p = common_monomial(s)
    isempty(p.fs) && return nothing
    q = powMono(p, Q(-1))
    a = closed_bounds(Sum(Dict{Mono, Q}(mulMono(m, q) => c for (m, c) in s.t)))
    b = closed_bounds(monoS(p, Q(1)))
    return a === nothing || b === nothing ? nothing : mul_bounds(a, b)
end

# The atoms whose exponents in all terms of `s` have one sign, each to the smallest of them.
function common_monomial(s::Sum)
    length(s.t) > 1 || return ONEMONO
    shortest = argmin(m -> length(m.fs), keys(s.t))
    isempty(shortest.fs) && return ONEMONO
    powers = [Dict{Atom, Q}(m.fs) for m in keys(s.t)]
    fs = Pair{Atom, Q}[]
    for (a, _) in shortest.fs
        lo, hi = extrema(get(d, a, QZERO) for d in powers)
        lo > 0 ? push!(fs, a => lo) : hi < 0 && push!(fs, a => hi)
    end
    return Mono(fs)
end

surely_free(h) = !(h isa Number)
surely_free(a::Atom) = a.kind === :leaf ? surely_free(a.head) : any(surely_free, a.args)
surely_free(s::Sum) = any(m -> any(p -> surely_free(p.first), m.fs), keys(s.t))

# Cl₂(v): v reduced to (-π, π], then v - v log|v| + Σ |B_2n| / (2n (2n+1)!) v^(2n+1),
# whose terms decrease at least like 4^(-n)
function clausen2_big(v::BigFloat)
    tp = 2 * big(π)
    t = v - tp * round(v / tp)
    iszero(t) && return t
    s = t - t * log(abs(t))
    t2, p = t * t, t
    for n in 1:2000
        p *= t2
        term = abs(BigFloat(bernoulli(2n))) / (2n * factorial(big(2n + 1))) * p
        s += term
        abs(term) <= eps(BigFloat) * abs(s) && break
    end
    return s
end
clausen2(t::Real) = Float64(clausen2_big(BigFloat(t)))

# li2(v), v <= 1: Σ v^k/k² for |v| <= 1/2, reduced to that range by the reflection
# (1/2 < v <= 1), Landen (-1 <= v < -1/2) and inversion (v < -1) formulas
function li2_big(v::BigFloat)
    v > 1 && throw(DomainError(v, "li2 of a number above 1 is not real"))
    p2 = big(π)^2
    v == 1 && return p2 / 6
    v < -1 && return -p2 / 6 - log(-v)^2 / 2 - li2_big(1 / v)
    v < -0.5 && return -li2_big(v / (v - 1)) - log1p(-v)^2 / 2
    v > 0.5 && return p2 / 6 - log(v) * log1p(-v) - li2_big(1 - v)
    s, p = zero(v), one(v)
    for k in 1:100_000
        p *= v
        term = p / k^2
        s += term
        abs(term) <= eps(BigFloat) * abs(s) && break
    end
    return s
end
li2(t::Real) = Float64(li2_big(BigFloat(t)))
