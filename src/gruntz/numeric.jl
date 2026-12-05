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

struct NumericCache
    precision::Int
    rounding::RoundingMode
    atoms::Dict{Atom, ConstantBounds}
end
NumericCache() = NumericCache(precision(BigFloat), rounding(BigFloat), Dict{Atom, ConstantBounds}())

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
    return constant_bounds(lower(a[1] + b[1]), upper(a[2] + b[2]))
end

function mul_bounds(a::ConstantBounds, b::ConstantBounds)
    if a[1] == a[2] == 1
        return b
    elseif b[1] == b[2] == 1
        return a
    end
    products = (a[1] * b[1], a[1] * b[2], a[2] * b[1], a[2] * b[2])
    return constant_bounds(lower(minimum(products)), upper(maximum(products)))
end

function pow_bounds(a::ConstantBounds, e::Q)
    isone(e) && return a
    lo, hi = a
    if isinteger(e)
        n = numerator(e)
        n < 0 && lo <= 0 <= hi && return nothing
        p, q = lo^n, hi^n
        minval = iseven(n) && lo <= 0 <= hi ? zero(lo) : lower(min(p, q))
        return constant_bounds(minval, upper(max(p, q)))
    end
    (lo < 0 || (iszero(lo) && e < 0)) && return nothing
    exponent = constant_bounds(e)
    exponent === nothing && return nothing
    p, q = exponent
    (p <= 0 <= q) && return nothing
    values = (lo^p, lo^q, hi^p, hi^q)
    return constant_bounds(max(zero(lo), lower(minimum(values))), upper(maximum(values)))
end

function constant_bounds(q::Q)
    n, d = abs(numerator(q)), denominator(q)
    p, r = BigFloat(n, RoundDown), BigFloat(n, RoundUp)
    a, b = BigFloat(d, RoundDown), BigFloat(d, RoundUp)
    all(isfinite, (p, r, a, b)) || return nothing
    iszero(n) && return (p, r)
    if a == b == 1
        return q > 0 ? (p, r) : (-r, -p)
    end
    lo, hi = max(zero(p), lower(p / b)), upper(r / a)
    return q > 0 ? constant_bounds(lo, hi) : constant_bounds(-hi, -lo)
end

function constant_bounds(a::Atom)
    cache = CONTEXT[].numeric_cache
    if cache !== nothing && cache.precision == precision(BigFloat) &&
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
            r = sqrt(BigFloat(5))
            unit = one(r)
            return (lower((unit + lower(r)) / 2), upper((unit + upper(r)) / 2))
        end
        h === π || h === Base.MathConstants.eulergamma || h === Base.MathConstants.catalan || return nothing
        return (BigFloat(h, RoundDown), BigFloat(h, RoundUp))
    elseif a.kind === :base
        return constant_bounds(a.args[1]::Sum)
    end

    h, u = a.head, a.args[1]::Sum
    if h === :log && get(u.t, ONEMONO, zero(Q)) == 1
        b = constant_bounds(subS(u, oneS()))
        (b === nothing || b[1] <= -1) && return nothing
        return constant_bounds(lower(log1p(b[1])), upper(log1p(b[2])))
    end

    b = constant_bounds(u)
    b === nothing && return nothing
    lo, hi = b
    if h === :exp
        return constant_bounds(max(zero(lo), lower(exp(lo))), upper(exp(hi)))
    elseif h === :log
        lo > 0 || return nothing
        return constant_bounds(lower(log(lo)), upper(log(hi)))
    elseif h === :atan
        return constant_bounds(lower(atan(lo)), upper(atan(hi)))
    elseif h === :erf
        return constant_bounds(lower(SpecialFunctions.erf(lo)), upper(SpecialFunctions.erf(hi)))
    elseif h === :sin || h === :cos
        # Both functions have Lipschitz constant 1 on the real line.
        v = h === :sin ? sin(lo) : cos(lo)
        width = upper(hi - lo)
        return (max(-one(v), lower(lower(v) - width)), min(one(v), upper(upper(v) + width)))
    elseif h === :abs
        return (lo <= 0 <= hi ? zero(lo) : min(abs(lo), abs(hi)), max(abs(lo), abs(hi)))
    elseif h === :sign
        sg = bounds_sign(b)
        return sg === nothing ? nothing : (BigFloat(sg), BigFloat(sg))
    elseif h === :floor
        return (floor(lo), floor(hi))
    elseif h === :fracpart
        f = floor(lo)
        f == floor(hi) || return (zero(lo), one(hi))
        return add_bounds(b, (-f, -f))
    end
    return nothing
end

function constant_bounds(s::Sum)
    r = ratconst(s)
    r === nothing || return constant_bounds(r)
    acc = (BigFloat(0), BigFloat(0))
    for (m, c) in s.t
        v = constant_bounds(c)
        v === nothing && return nothing
        for (a, e) in m.fs
            b = constant_bounds(a)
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
    b = constant_bounds(s)
    b !== nothing && f(b) && return b
    # Scoped precision changes are local to this task starting with Julia 1.12.
    if VERSION >= v"1.12" && precision(BigFloat) < 512
        return setprecision(() -> constant_bounds(s), BigFloat, 512)
    end
    return b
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
