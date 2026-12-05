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
# Numeric evaluation
# ---------------------------------------------------------------------------
# --- numeric evaluation (for signs of constants) -----------------------------
# Real numbers convert directly. Other `Number` leaves (e.g. SymEngine's `Basic`
# constants) are tried through Float64; anything that is not a finite number is a
# free symbol (a parameter), and `FreeSymbol` is thrown.
struct FreeSymbol <: Exception
    h::Any
end

function resolved_numeric_sign(v)
    isfinite(v) && abs(v) >= big"1e-60" ||
        throw(GruntzError("cannot resolve the sign of a numerical residual"))
    return v > 0 ? 1 : -1
end

function leaf_big(h)
    h isa Real && return BigFloat(h)
    if h isa Function            # a callable leaf answers without an exception
        v = leaf_value(h)
        v === nothing && throw(FreeSymbol(h))
        return BigFloat(v)
    end
    for conv in (BigFloat, Float64)
        try
            v = BigFloat(conv(h))
            isfinite(v) && return v
        catch
        end
    end
    throw(FreeSymbol(h))
end

# functions that SpecialFunctions evaluates in Float64 only; fsi and gsi are the
# auxiliary functions of sinint and cosint
fsi(t) = SpecialFunctions.cosint(t) * sin(t) - (SpecialFunctions.sinint(t) - π / 2) * cos(t)
gsi(t) = -SpecialFunctions.cosint(t) * cos(t) - (SpecialFunctions.sinint(t) - π / 2) * sin(t)
const F64_FUNS = Dict{Symbol, Function}(
    :sinint => SpecialFunctions.sinint, :cosint => SpecialFunctions.cosint,
    :erfi => SpecialFunctions.erfi, :dawson => SpecialFunctions.dawson,
    :fsi => fsi, :gsi => gsi, :expinti => SpecialFunctions.expinti,
    :eiaux => t -> exp(-t) * SpecialFunctions.expinti(t)
)

const AIRY_FUNS = Dict(
    :airyai => SpecialFunctions.airyai, :airybi => SpecialFunctions.airybi,
    :airyaiprime => SpecialFunctions.airyaiprime, :airybiprime => SpecialFunctions.airybiprime
)
# the auxiliary functions of the Airy functions at -oo (see `resolve_airy`), at ζ = 2/3 v^(3/2)
function airyaux(h::Symbol, ζ::Float64)
    v = (3ζ / 2)^(2 / 3)
    s, c = sincos(ζ - π / 4)
    if h in (:airyp, :airyq)
        ai, bi, k = SpecialFunctions.airyai(-v), SpecialFunctions.airybi(-v), sqrt(π) * v^(1 / 4)
        return h === :airyp ? k * (ai * c - bi * s) : k * (ai * s + bi * c)
    end
    ai, bi, k = SpecialFunctions.airyaiprime(-v), SpecialFunctions.airybiprime(-v), sqrt(π) / v^(1 / 4)
    return h === :airyr ? k * (ai * s + bi * c) : k * (bi * s - ai * c)
end

struct NumericCache
    precision::Int
    rounding::RoundingMode
    atoms::Dict{Atom, BigFloat}
    signs::Dict{Sum, Union{Int, Nothing}}
end
NumericCache() = NumericCache(precision(BigFloat), rounding(BigFloat), Dict{Atom, BigFloat}(), Dict{Sum, Union{Int, Nothing}}())

function numeric_cache()
    cache = CONTEXT[].numeric_cache
    cache === nothing && return nothing
    return cache.precision == precision(BigFloat) && cache.rounding === rounding(BigFloat) ? cache : nothing
end

# For short products of logs of exactly representable integers, the rounding error
# at 64 bits is bounded conservatively by 2^-48 times the sum of the term magnitudes.
function low_precision_log_sign(s::Sum)
    length(s.t) <= 32 || return nothing
    total, magnitude = BigFloat(0), BigFloat(0)
    for (m, c) in ordered_terms(s.t)
        length(m.fs) <= 8 || return nothing
        v = bigq(c)
        for (a, e) in m.fs
            a.kind === :fun && a.head === :log || return nothing
            q = ratconst(a.args[1]::Sum)
            q !== nothing && isinteger(q) && 2 <= q <= 2^30 || return nothing
            isinteger(e) && -8 <= e <= 8 || return nothing
            v *= log(BigFloat(numerator(q)))^Int(e)
        end
        total += v
        magnitude += abs(v)
    end
    abs(total) > ldexp(max(magnitude, one(magnitude)), -48) || return nothing
    return total > 0 ? 1 : -1
end

function numval(a::Atom)
    cache = numeric_cache()
    cache === nothing && return evaluate_atom(a)
    return get!(() -> evaluate_atom(a), cache.atoms, a)
end

function evaluate_atom(a::Atom)
    if a.kind === :leaf
        return leaf_big(a.head)
    elseif a.kind === :base
        return numeric_argument(a.args[1]::Sum)
    end
    u = a.args[1]::Sum
    if a.head === :sign
        sg = structural_sign(u)
        sg === nothing || return BigFloat(sg)
    end
    v = numeric_argument(u)
    if a.head in (:besselk, :kaux)
        ν, t = Float64(numeric_argument(a.args[2]::Sum)), Float64(v)
        k = SpecialFunctions.besselk(ν, t)
        return BigFloat(a.head === :besselk ? k : k / (sqrt(π / (2t)) * exp(-t)))
    elseif a.head in (:besselj, :jred)
        ν, t = Float64(numeric_argument(a.args[2]::Sum)), Float64(v)
        J = BigFloat(SpecialFunctions.besselj(ν, t))
        return a.head === :besselj ? J : J / (v / 2)^BigFloat(ν)
    elseif a.head === :uigamma
        return BigFloat(SpecialFunctions.gamma(Float64(v), Float64(numeric_argument(a.args[2]::Sum))))
    elseif a.head in (:erfcxre, :erfcxim)
        w = SpecialFunctions.erfcx(complex(Float64(v), Float64(numeric_argument(a.args[2]::Sum))))
        return BigFloat(a.head === :erfcxre ? real(w) : imag(w))
    elseif a.head in (:besseli, :iaux)
        ν, t = Float64(numeric_argument(a.args[2]::Sum)), Float64(v)
        return BigFloat(
            a.head === :besseli ? SpecialFunctions.besseli(ν, t) :
                SpecialFunctions.besselix(ν, t) * sqrt(2π * t)
        )
    end
    a.head === :zeta && return BigFloat(SpecialFunctions.zeta(Float64(v)))
    a.head in keys(AIRY_FUNS) && return BigFloat(AIRY_FUNS[a.head](Float64(v)))
    a.head in (:airyp, :airyq, :airyr, :airys) && return BigFloat(airyaux(a.head, Float64(v)))
    a.head === :polygamma &&
        return BigFloat(SpecialFunctions.polygamma(Int(numeric_argument(a.args[2]::Sum)), Float64(v)))
    if a.head === :psiaux                    # ψ^(k)(v), less log(v) for k = 0
        k = Int(numeric_argument(a.args[2]::Sum))
        return BigFloat(SpecialFunctions.polygamma(k, Float64(v))) - (k == 0 ? log(v) : zero(v))
    end
    return a.head === :exp ? exp(v) : a.head === :log ? log(v) : a.head === :sin ? sin(v) :
        a.head === :atan ? atan(v) : a.head === :erf ? SpecialFunctions.erf(v) :
        a.head === :erfs ? SpecialFunctions.erfcx(v) : a.head === :gamma ? SpecialFunctions.gamma(v) :
        a.head in keys(F64_FUNS) ? BigFloat(F64_FUNS[a.head](Float64(v))) :
        a.head === :lgrem ? SpecialFunctions.loggamma(v) - ((v - 1 / 2) * log(v) - v + log(2 * big(π)) / 2) : a.head === :abs ? abs(v) : a.head === :floor ? floor(v) : a.head === :fracpart ? v - floor(v) :
        a.head === :sign ? BigFloat(resolved_numeric_sign(v)) :
        a.head === :clausen2 ? clausen2_big(v) : a.head === :li2 ? li2_big(v) :
        a.head === :lambertw ? lambertw_big(v) : a.head === :wexp ? wexp_big(v) :
        a.head === :cos ? cos(v) : throw(GruntzError("cannot evaluate $(a.head)"))
end
function numterm(m::Mono, c::Q)
    v = bigq(c)
    for (a, e) in m.fs
        u = numval(a)
        v *= isone(e) ? u : u^bigq(e)
    end
    return v
end

function numval(s::Sum)
    v = BigFloat(0)
    for (m, c) in ordered_terms(s.t)
        v += numterm(m, c)
    end
    return v
end

function numeric_subtotals(s::Sum)
    positive, negative = BigFloat(0), BigFloat(0)
    for (m, c) in ordered_terms(s.t)
        v = numterm(m, c)
        if signbit(v)
            negative += v
        else
            positive += v
        end
    end
    return positive + negative, max(positive, -negative)
end

separated_from_zero(s::Sum, total, scale, bits) =
    abs(total) > length(s.t) * ldexp(scale, 8 - bits)

function refined_subtotals(s::Sum, bits::Int)
    retry_bits = max(256, 2bits)
    return setprecision(BigFloat, retry_bits) do
        v, scale = numeric_subtotals(s)
        separated_from_zero(s, v, scale, retry_bits) ? v : nothing
    end
end

function numeric_argument(s::Sum)
    length(s.t) <= 1 && return numval(s)
    v, scale = numeric_subtotals(s)
    bits = precision(BigFloat)
    separated_from_zero(s, v, scale, min(bits, 53)) && return v
    @static if VERSION >= v"1.12"
        if precision_refinable(s)
            refined = refined_subtotals(s, bits)
            refined === nothing || return BigFloat(refined)
            ident_zero(s) && return BigFloat(0)
            throw(GruntzError("cannot resolve the value of a numerical residual"))
        end
        return v
    else
        return reference_numeric_value(s)
    end
end

function precision_refinable(a::Atom)
    a.kind === :leaf && return a.head isa Real
    return (a.kind === :base || a.head in (:exp, :log, :sin, :cos, :atan, :erf, :erfs, :gamma, :abs)) &&
        all(precision_refinable, a.args)
end
precision_refinable(s::Sum) = all(m -> all(p -> precision_refinable(p.first), m.fs), keys(s.t))

struct TextHashMono
    mono::Mono
    text::String
end
Base.isequal(a::TextHashMono, b::TextHashMono) = isequal(a.mono, b.mono)
Base.hash(m::TextHashMono, h::UInt) = hash(m.text, h)

function reference_numeric_value(s::Sum)
    terms = Dict(TextHashMono(m, monotext(m)) => c for (m, c) in ordered_terms(s.t))
    return foldl((v, (m, c)) -> v + numterm(m.mono, c), terms; init = BigFloat(0))
end

bigq(q::Q) = isinteger(q) ? BigFloat(numerator(q)) : BigFloat(numerator(q)) / BigFloat(denominator(q))

# Does the atom contain a leaf that is certainly a free symbol? Decided without
# exceptions for callable leaves (a `throw` costs ~40 μs, for its backtrace, and atoms
# are tested often); other leaves are left to `numval`.
surely_free(h) = h isa Function && !(h isa Real) && leaf_value(h) === nothing
function surely_free(a::Atom)
    a.kind === :leaf && return surely_free(a.head)
    return any(u -> any(m -> any(p -> surely_free(p.first), m.fs), keys((u::Sum).t)), a.args)
end

# the value of an atom, or nothing for an atom with parameters
function numval_or_nothing(a::Atom)
    surely_free(a) && return nothing
    return try
        numval(a)
    catch err
        err isa Union{FreeSymbol, DomainError} || rethrow()
        nothing
    end
end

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

# The principal branch of Lambert's W, for v >= -1/e, by Halley's iteration
function lambertw_big(v::BigFloat)
    v < -exp(big(-1)) && throw(DomainError(v, "lambertw of a number below -1/e"))
    iszero(v) && return v
    d = 1 + exp(big(1)) * v
    d < 10eps(BigFloat) && return big(-1)
    w = v < -big"0.25" ? sqrt(2d) - 1 : v < 3 ? log1p(v) : log(v) - log(log(v))
    for _ in 1:200
        e = exp(w)
        f = w * e - v
        wn = w - f / (e * (w + 1) - (w + 2) * f / (2w + 2))
        abs(wn - w) <= eps(BigFloat) * (1 + abs(wn)) && return wn
        w = wn
    end
    return w
end
# W(exp(L)), by Newton's iteration on F + log(F) = L for large L
function wexp_big(L::BigFloat)
    L < 2 && return lambertw_big(exp(L))
    F = L - log(L)
    for _ in 1:200
        Fn = F - (F + log(F) - L) / (1 + 1 / F)
        abs(Fn - F) <= eps(BigFloat) * (1 + abs(Fn)) && return Fn
        F = Fn
    end
    return F
end
