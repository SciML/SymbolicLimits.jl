struct UnboundedSpecialFunction <: Exception end

struct SpecialInterval
    lo::BigFloat
    hi::BigFloat

    function SpecialInterval(lo::BigFloat, hi::BigFloat)
        isfinite(lo) && isfinite(hi) && lo <= hi || throw(UnboundedSpecialFunction())
        return new(lo, hi)
    end
end

SpecialInterval(b::ConstantBounds) = SpecialInterval(b...)
SpecialInterval(::Nothing) = throw(UnboundedSpecialFunction())
SpecialInterval(x::Union{Integer, Rational}) = SpecialInterval(closed_bounds(Q(x)))
SpecialInterval(x::BigFloat) = SpecialInterval(x, x)
endpoints(x::SpecialInterval) = (x.lo, x.hi)
magnitude(x::SpecialInterval) = max(bound_abs(x.lo), bound_abs(x.hi))

Base.:+(x::SpecialInterval, y::SpecialInterval) = SpecialInterval(add_bounds(endpoints(x), endpoints(y)))
Base.:-(x::SpecialInterval) = SpecialInterval(bound_neg(x.hi), bound_neg(x.lo))
Base.:-(x::SpecialInterval, y::SpecialInterval) = x + (-y)
function Base.:*(x::SpecialInterval, y::SpecialInterval)
    (x.lo == x.hi == 0 || y.lo == y.hi == 0) && return SpecialInterval(0)
    return SpecialInterval(mul_bounds(endpoints(x), endpoints(y)))
end
function Base.:^(x::SpecialInterval, n::Union{Integer, Rational})
    iszero(n) && return SpecialInterval(1)
    x.lo == x.hi == 0 && n > 0 && return x
    return SpecialInterval(pow_bounds(endpoints(x), Q(n)))
end
Base.:/(x::SpecialInterval, y::SpecialInterval) = x * inv(y)
Base.inv(x::SpecialInterval) = x^Q(-1)

function monotone_bounds(f, x::SpecialInterval; increasing = true)
    lo, hi = increasing ? endpoints(x) : (x.hi, x.lo)
    return SpecialInterval(lower(f(lo)), upper(f(hi)))
end

Base.exp(x::SpecialInterval) = monotone_bounds(bound_exp, x)
function Base.log(x::SpecialInterval)
    x.lo > 0 || throw(UnboundedSpecialFunction())
    return monotone_bounds(bound_log, x)
end
Base.:^(x::SpecialInterval, y::SpecialInterval) = exp(y * log(x))

function widen(x::SpecialInterval, error::BigFloat)
    iszero(error) && return x
    return SpecialInterval(lower(bound_sub(x.lo, error)), upper(bound_add(x.hi, error)))
end

function gamma_bounds(x::SpecialInterval)
    x.lo > 0 && return convex_bounds(bound_gamma, x, SpecialInterval(1))
    bound_floor(x.lo) == bound_floor(x.hi) && !isinteger(x.lo) || throw(UnboundedSpecialFunction())
    shift = ceil(BigInt, bound_neg(x.lo))
    if shift <= 64
        product = SpecialInterval(1)
        for j in 0:(Int(shift) - 1)
            product *= x + SpecialInterval(j)
        end
        return gamma_bounds(x + SpecialInterval(shift)) / product
    end
    pi = pi_bounds()
    return pi / (sin(pi * x) * gamma_bounds(SpecialInterval(1) - x))
end

function convex_bounds(f, x::SpecialInterval, step::SpecialInterval)
    a = f(x.lo)
    x.lo == x.hi && return SpecialInterval(lower(a), upper(a))
    b = f(x.hi)
    right = SpecialInterval(x.hi) + step
    c = f(right.hi)
    # A forward secant bounds the slope throughout x.
    slope = (SpecialInterval(upper(c)) - SpecialInterval(lower(b))) /
        (SpecialInterval(right.hi) - SpecialInterval(x.hi))
    width = SpecialInterval(x.hi) - SpecialInterval(x.lo)
    error = (SpecialInterval(max(bound_float(0), slope.hi)) * width).hi
    return SpecialInterval(max(bound_float(0), lower(bound_sub(lower(b), error))), upper(max(a, b)))
end

pi_bounds() = SpecialInterval(bound_float(π, RoundDown), bound_float(π, RoundUp))
euler_bounds() = SpecialInterval(bound_float(Base.MathConstants.eulergamma, RoundDown), bound_float(Base.MathConstants.eulergamma, RoundUp))

Base.sin(x::SpecialInterval) = SpecialInterval(lipschitz_bounds(bound_sin, endpoints(x)))
Base.cos(x::SpecialInterval) = SpecialInterval(lipschitz_bounds(bound_cos, endpoints(x)))

function series_tail(total::SpecialInterval, term::SpecialInterval, ratio::BigFloat)
    (0 <= ratio < 1) || return nothing
    error = (
        SpecialInterval(magnitude(term)) * SpecialInterval(ratio) /
            (SpecialInterval(1) - SpecialInterval(ratio))
    ).hi
    unit = bound_float(1)
    epsilon = bound_sub(upper(unit), unit)
    iszero(error) || error <= lower(bound_mul(epsilon, magnitude(total))) || return nothing
    return widen(total, error)
end

function hypergeom(a::Tuple, b::Tuple, z::SpecialInterval)
    # For every m >= n >= max(|a|, 2|b|), the term ratio is at most
    # 2^(length(a)+length(b)) * |z| / n^(1+length(b)-length(a)).
    zero_b = bound_float(0)
    min_n = max(bound_float(1), maximum(magnitude, a; init = zero_b), upper(bound_mul(bound_float(2), maximum(magnitude, b; init = zero_b))))
    degree = 1 + length(b) - length(a)
    majorant = SpecialInterval(BigInt(2)^(length(a) + length(b))) * SpecialInterval(magnitude(z))
    term = total = SpecialInterval(1)
    for n in 1:8192
        previous = SpecialInterval(n - 1)
        term = (term * z / SpecialInterval(n)) *
            (
            prod(v -> previous + v, a; init = SpecialInterval(1)) /
                prod(v -> previous + v, b; init = SpecialInterval(1))
        )
        total += term
        if n >= min_n
            tail = series_tail(total, term, (majorant / SpecialInterval(n)^degree).hi)
            tail === nothing || return tail
        end
    end
    throw(UnboundedSpecialFunction())
end

function oscillatory_integral_bounds(h::Symbol, x::SpecialInterval)
    n = floor(Int, min(x.lo, bounds_precision()))
    term = inv(x)
    f = g = SpecialInterval(0)
    for k in 0:(n - 1)
        signed = isodd(k ÷ 2) ? -term : term
        if iseven(k)
            f += signed
        else
            g += signed
        end
        k + 1 < n && (term *= SpecialInterval(k + 1) / x)
    end
    # After n integrations by parts the remaining integral is bounded by (n-1)! / x^n.
    s, c = sin(x), cos(x)
    result = h === :sinint ? pi_bounds() / SpecialInterval(2) - (f * c + g * s) : f * s - g * c
    return widen(result, magnitude(term))
end

function dawson_asymptotic(x::SpecialInterval)
    # 2x D(x) = ∫₀ˣ² e⁻ᵗ (1 - t/x²)⁻¹ᐟ² dt. Expand on [0, x²/2], where the
    # binomial tail is bounded by 2(t/x²)^n. Bound both integral tails separately.
    square = x^2
    two, four = SpecialInterval(2), SpecialInterval(4)
    n = floor(Int, min((square / four).lo, bounds_precision()))
    term = SpecialInterval(1)
    total = factorial_term = term
    for k in 1:n
        term *= SpecialInterval(2k - 1) / (two * square)
        factorial_term *= SpecialInterval(k) / square
        k < n && (total += term)
    end
    error = two * factorial_term + two * square * exp(-square / two) + four * exp(-square / four)
    return widen(total, error.hi) / (two * x)
end

function integral_bounds(h::Symbol, x::SpecialInterval)
    half = SpecialInterval(1 // 2)
    three_halves = SpecialInterval(3 // 2)
    if h === :sinint
        x.hi <= -32 && return -oscillatory_integral_bounds(h, -x)
        x.lo >= 32 && return oscillatory_integral_bounds(h, x)
        return x * hypergeom((half,), (three_halves, three_halves), -x^2 / SpecialInterval(4))
    elseif h === :cosint
        x.lo >= 32 && return oscillatory_integral_bounds(h, x)
        z = -x^2 / SpecialInterval(4)
        unit, two = SpecialInterval(1), SpecialInterval(2)
        return euler_bounds() + log(x) + z * hypergeom((unit, unit), (two, two, three_halves), z)
    end
    if x.lo >= 16 || x.hi <= -16
        dawson = x.lo >= 16 ? dawson_asymptotic(x) : -dawson_asymptotic(-x)
        return h === :dawson ? dawson : SpecialInterval(2) * dawson * exp(x^2) / pi_bounds()^(1 // 2)
    end
    square = x^2
    integral = x * hypergeom((half,), (three_halves,), square)
    return h === :erfi ? SpecialInterval(2) * integral / pi_bounds()^(1 // 2) : integral * exp(-square)
end

function airy_bounds(h::Symbol, x::SpecialInterval)
    if h === :airyai && (x.lo >= 0 || x.lo == x.hi)
        return monotone_bounds(bound_airyai, x; increasing = false)
    elseif h === :airyaiprime && x.lo >= 16
        z = SpecialInterval(2 // 3) * x^(3 // 2)
        return -(x / SpecialInterval(3)^(1 // 2) / pi_bounds()) * bessel_bounds(:besselk, z, Q(2 // 3))
    elseif x.hi <= -16
        t = -x
        z = SpecialInterval(2 // 3) * t^(3 // 2)
        derivative = h in (:airyaiprime, :airybiprime)
        order = derivative ? Q(2 // 3) : Q(1 // 3)
        negative = bessel_bounds(:besselj, z, -order)
        positive = bessel_bounds(:besselj, z, order)
        if h in (:airyai, :airyaiprime)
            return derivative ? t * (positive - negative) / SpecialInterval(3) :
                t^(1 // 2) * (negative + positive) / SpecialInterval(3)
        end
        return derivative ? t * (positive + negative) / SpecialInterval(3)^(1 // 2) :
            (t / SpecialInterval(3))^(1 // 2) * (negative - positive)
    end
    one_third, two_thirds = SpecialInterval(1 // 3), SpecialInterval(2 // 3)
    three = SpecialInterval(3)
    a = SpecialInterval(1) / (three^(2 // 3) * gamma_bounds(two_thirds))
    b = SpecialInterval(1) / (three^(1 // 3) * gamma_bounds(one_third))
    z = x^3 / SpecialInterval(9)
    if h in (:airyaiprime, :airybiprime)
        f = x^2 * hypergeom((), (SpecialInterval(5 // 3),), z) / SpecialInterval(2)
        g = hypergeom((), (one_third,), z)
    else
        f = hypergeom((), (two_thirds,), z)
        g = x * hypergeom((), (SpecialInterval(4 // 3),), z)
    end
    return h in (:airyai, :airyaiprime) ? a * f - b * g : three^(1 // 2) * (a * f + b * g)
end

function bessel_series(x::SpecialInterval, order::Q; modified::Bool)
    if isinteger(order) && order < 0
        positive = bessel_series(x, -order; modified)
        return modified || iseven(numerator(order)) ? positive : -positive
    end
    half_x = x / SpecialInterval(2)
    z = modified ? half_x^2 : -half_x^2
    v = SpecialInterval(1 + order)
    return (half_x^order / gamma_bounds(v)) * hypergeom((), (v,), z)
end

function bessel_k_series(x::SpecialInterval, order_one::Bool)
    z = (x / SpecialInterval(2))^2
    logarithm = log(x / SpecialInterval(2)) + euler_bounds()
    i0 = bessel_series(x, Q(0); modified = true)
    i1 = order_one ? bessel_series(x, Q(1); modified = true) : nothing
    term = unit = SpecialInterval(1)
    harmonic = total = SpecialInterval(0)
    for n in 1:8192
        index = SpecialInterval(n)
        harmonic += unit / index
        term *= z / index^2
        weighted = harmonic * term
        order_one && (weighted *= index)
        total += weighted
        # The harmonic and index weights increase the successive-term ratio by at most 3.
        bound = (SpecialInterval(3) * z / SpecialInterval(n + 1)^2).hi
        tail = series_tail(total, weighted, bound)
        tail === nothing && continue
        return order_one ? (i0 - SpecialInterval(2) * tail) / x + logarithm * i1 : tail - logarithm * i0
    end
    throw(UnboundedSpecialFunction())
end

function bessel_k_integer(x::SpecialInterval, n::BigInt)
    0 <= n <= 8192 || throw(UnboundedSpecialFunction())
    previous = x.lo >= 32 ? bessel_asymptotic(:besselk, x, Q(0)) : bessel_k_series(x, false)
    n == 0 && return previous
    current = x.lo >= 32 ? bessel_asymptotic(:besselk, x, Q(1)) : bessel_k_series(x, true)
    n == 1 && return current
    scale = SpecialInterval(2) / x
    for k in 1:(Int(n) - 1)
        previous, current = current, previous + (scale * SpecialInterval(k)) * current
    end
    return current
end

function bessel_asymptotic(h::Symbol, x::SpecialInterval, order::Q)
    # DLMF 10.17(iii) and 10.40(ii) bound each series by its first omitted term.
    n = max(2, 2 * (floor(Int, min(x.lo, bounds_precision())) ÷ 2))
    term = SpecialInterval(1)
    even, odd = SpecialInterval(0), SpecialInterval(0)
    scale = SpecialInterval(8) * x
    for k in 0:(n + 1)
        if h === :besselk
            k == n && return (pi_bounds() / (SpecialInterval(2) * x))^(1 // 2) * exp(-x) *
                widen(even, magnitude(term))
            even += term
        elseif k == n
            even = widen(even, magnitude(term))
        elseif k == n + 1
            odd = widen(odd, magnitude(term))
        else
            signed = isodd(k ÷ 2) ? -term : term
            if iseven(k)
                even += signed
            else
                odd += signed
            end
        end
        term *= SpecialInterval((4order^2 - (2k + 1)^2) / (k + 1)) / scale
    end
    pi = pi_bounds()
    phase = x - pi * SpecialInterval(order / 2 + 1 // 4)
    return (SpecialInterval(2) / (pi * x))^(1 // 2) * (cos(phase) * even - sin(phase) * odd)
end

function bessel_j_integer(x::BigFloat, order::Clong)
    z = BigFloat(; precision = precision(x))
    ccall((:mpfr_jn, :libmpfr), Cint, (Ref{BigFloat}, Clong, Ref{BigFloat}, Cint), z, order, x, 0)
    return z
end

function bessel_bounds(h::Symbol, x::SpecialInterval, order::Q)
    h === :besseli && return bessel_series(x, order; modified = true)
    if h === :besselj
        if isinteger(order) && abs(numerator(order)) <= typemax(Clong)
            # The integer-order derivative (Jₙ₋₁ - Jₙ₊₁)/2 has modulus at most one.
            return SpecialInterval(lipschitz_bounds(t -> bessel_j_integer(t, Clong(numerator(order))), endpoints(x)))
        end
        x.lo >= 32 && abs(order) <= 1 && return bessel_asymptotic(h, x, order)
        return bessel_series(x, order; modified = false)
    end
    x.lo > 0 || throw(UnboundedSpecialFunction())
    isinteger(order) && return bessel_k_integer(x, abs(numerator(order)))
    x.lo >= 32 && abs(order) <= 1 && return bessel_asymptotic(h, x, order)
    pi = pi_bounds()
    diff = bessel_series(x, -order; modified = true) - bessel_series(x, order; modified = true)
    return pi * diff / (SpecialInterval(2) * sin(pi * SpecialInterval(order)))
end

function hurwitz_bounds(s::SpecialInterval, x::SpecialInterval)
    x.lo > 0 && !(s.lo <= 1 <= s.hi) || throw(UnboundedSpecialFunction())
    n = max(32, bounds_precision() ÷ 4)
    m = max(8, bounds_precision() ÷ 12)
    one = SpecialInterval(1)
    t = x + SpecialInterval(n)
    total = sum(j -> (x + SpecialInterval(j))^(-s), 0:(n - 1))
    total += t^(one - s) / (s - one) + t^(-s) / SpecialInterval(2)
    rising = s
    denom = (SpecialInterval(2) * pi_bounds())^2
    denom_power = denom
    correction = SpecialInterval(0)
    for k in 1:m
        b = monotone_bounds(bound_zeta, SpecialInterval(2k)) * SpecialInterval(2) / denom_power
        correction = b * rising * t^(SpecialInterval(1 - 2k) - s)
        total = isodd(k) ? total + correction : total - correction
        rising *= (s + SpecialInterval(2k - 1)) * (s + SpecialInterval(2k))
        denom_power *= denom
    end
    # The integral remainder uses |B₂ₘ({t})| ≤ |B₂ₘ|. Integrating the derivative
    # against that bound leaves the magnitude of the last correction.
    s.lo > 1 - 2m || throw(UnboundedSpecialFunction())
    return widen(total, magnitude(correction))
end

function zeta_bounds(x::SpecialInterval)
    x.lo <= 1 <= x.hi && throw(UnboundedSpecialFunction())
    if x.lo == x.hi || x.lo > 1
        return monotone_bounds(bound_zeta, x; increasing = false)
    elseif x.hi < 0
        one, two, pi = SpecialInterval(1), SpecialInterval(2), pi_bounds()
        y = one - x
        return two^x * pi^(x - one) * sin(pi * x / two) * gamma_bounds(y) * zeta_bounds(y)
    end
    return hurwitz_bounds(x, SpecialInterval(1))
end

function polygamma_bounds(x::SpecialInterval, order::Q)
    isinteger(order) && order >= 0 || throw(UnboundedSpecialFunction())
    (x.lo > 0 || (bound_floor(x.lo) == bound_floor(x.hi) && !isinteger(x.lo))) || throw(UnboundedSpecialFunction())
    iszero(order) && return monotone_bounds(bound_digamma, x)
    s = 1 + order
    scale = gamma_bounds(SpecialInterval(s))
    iseven(numerator(order)) && (scale = -scale)
    x.lo > 0 && return scale * hurwitz_bounds(SpecialInterval(s), x)
    shift = ceil(BigInt, bound_neg(x.lo))
    shift <= 8192 || throw(UnboundedSpecialFunction())
    shifted = hurwitz_bounds(SpecialInterval(s), x + SpecialInterval(shift))
    partial = sum(j -> (x + SpecialInterval(j))^(-s), 0:(Int(shift) - 1))
    return scale * (partial + shifted)
end

function upper_gamma(a::BigFloat, x::BigFloat)
    value = BigFloat(; precision = max(precision(a), precision(x)))
    ccall((:mpfr_gamma_inc, :libmpfr), Cint, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Cint), value, a, x, 0)
    return value
end

function incomplete_gamma_bounds(a::SpecialInterval, x::SpecialInterval)
    x.lo > 0 || throw(UnboundedSpecialFunction())
    step = SpecialInterval(1)
    lo = convex_bounds(t -> upper_gamma(t, x.hi), a, step).lo
    hi = convex_bounds(t -> upper_gamma(t, x.lo), a, step).hi
    return SpecialInterval(lo, hi)
end

function clausen_bounds(x::SpecialInterval)
    period = pi_bounds() * SpecialInterval(2)
    turns = round(BigInt, bound_div(x.lo, period.lo))
    t = x - period * SpecialInterval(turns)
    r = magnitude(t)
    r < period.lo || throw(UnboundedSpecialFunction())
    if t.lo > 0
        first_term = t * (SpecialInterval(1) - log(t))
    elseif t.hi < 0
        first_term = t * (SpecialInterval(1) - log(-t))
    elseif r == 0
        return t
    else
        r <= lower(bound_exp(bound_float(-1))) || throw(UnboundedSpecialFunction())
        bound = (SpecialInterval(r) * (SpecialInterval(1) - log(SpecialInterval(r)))).hi
        first_term = SpecialInterval(bound_neg(bound), bound)
    end
    ratio = (t / period)^2
    power, total = t, first_term
    for n in 1:8192
        power *= ratio
        term = monotone_bounds(bound_zeta, SpecialInterval(2n)) * power /
            SpecialInterval(n * (2n + 1))
        total += term
        tail = series_tail(total, term, ratio.hi)
        tail === nothing || return tail
    end
    throw(UnboundedSpecialFunction())
end

function lambert_bracket(x::BigFloat)
    zero_x = bound_float(0)
    lo, hi = x < 0 ? (bound_float(-1), zero_x) : (zero_x, x)
    if x >= 1
        hi = min(hi, (log(SpecialInterval(x)) + SpecialInterval(1)).hi)
    elseif bound_abs(x) <= 0.25
        lo = min(zero_x, lower(bound_mul(bound_float(2), x)))
    end
    two = bound_float(2)
    for _ in 1:(bounds_precision() + 8)
        mid = bound_div(bound_add(lo, hi), two)
        lo < mid < hi || break
        y = SpecialInterval(mid) * exp(SpecialInterval(mid))
        if y.hi < x
            lo = mid
        elseif y.lo > x
            hi = mid
        else
            break
        end
    end
    return SpecialInterval(lo, hi)
end

function special_bounds(h::Symbol, b::ConstantBounds, args)
    try
        interval = special_interval(h, SpecialInterval(b), args)
        return interval === nothing ? nothing : endpoints(interval)
    catch err
        err isa UnboundedSpecialFunction || rethrow()
        return nothing
    end
end

function special_interval(h::Symbol, x::SpecialInterval, args)
    if h === :gamma
        return gamma_bounds(x)
    elseif h === :uigamma
        return incomplete_gamma_bounds(x, SpecialInterval(closed_bounds(args[2]::Sum)))
    elseif h === :polygamma
        order = ratconst(args[2]::Sum)
        order === nothing && throw(UnboundedSpecialFunction())
        return polygamma_bounds(x, order)
    elseif h === :zeta
        return zeta_bounds(x)
    elseif h === :expinti
        x.lo <= 0 <= x.hi && throw(UnboundedSpecialFunction())
        return monotone_bounds(bound_expinti, x; increasing = x.lo > 0)
    elseif h === :li2
        x.hi <= 1 || throw(UnboundedSpecialFunction())
        return monotone_bounds(bound_dilog, x)
    elseif h === :clausen2
        return clausen_bounds(x)
    elseif h === :lambertw
        x.lo >= bound_neg(lower(bound_exp(bound_float(-1)))) || throw(UnboundedSpecialFunction())
        return SpecialInterval(lambert_bracket(x.lo).lo, lambert_bracket(x.hi).hi)
    elseif h === :erfs
        return exp(x^2) * monotone_bounds(bound_erfc, x; increasing = false)
    elseif h in (:sinint, :cosint, :erfi, :dawson)
        return integral_bounds(h, x)
    elseif h in (:airyai, :airybi, :airyaiprime, :airybiprime)
        return airy_bounds(h, x)
    elseif h in (:besselk, :besseli, :besselj)
        order = ratconst(args[2]::Sum)
        order === nothing && throw(UnboundedSpecialFunction())
        return bessel_bounds(h, x, order)
    end
    return nothing
end
