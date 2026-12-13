# `exp` and `log` of numeric constants are not evaluated while a limit is computed. Zero
# tests and signs of constants such as `log(1 + exp(3)) - 3` come from `BigFloat` enclosures
# of increasing precision or from an algebraic proof of zero. When neither settles the
# question the answer is "unknown", and a computation that depends on it throws.

using GMP_jll: libgmp
using MPFR_jll: libmpfr

const CONSTANT_PRECISIONS = (128, 512, 2048, 8192)

"""
    is_constant(value)

Return `true` if `value` is a finite real number or an arithmetic, `exp` and `log`
expression of finite real numbers.
"""
is_constant(value) = false
is_constant(value::Real) = isfinite(value)
function is_constant(expr::BasicSymbolic)
    value = unwrap_const(expr)
    value === expr || return is_constant(value)
    iscall(expr) || return false
    op = operation(expr)
    return any(f -> f === op, (+, -, *, /, ^, exp, log)) && all(is_constant, arguments(expr))
end

# A float is read as a fraction if it is the nearest float to one with a denominator of at
# most 10^6, as 0.5, 0.1 and the series coefficient 1/3 are. Any other float is uncertain: it
# may be a rounded value, such as a `log(2)` that Julia already evaluated.
simple_fraction(value) = nothing
function simple_fraction(value::Union{Float16, Float32, Float64})
    isfinite(value) || return nothing
    q = rationalize(BigInt, value)
    denominator(q) <= 10^6 || return nothing
    exact = Rational{BigInt}(value)
    offset = q - exact
    iszero(offset) && return q
    neighbor = offset < 0 ? prevfloat(value) : nextfloat(value)
    step = Rational{BigInt}(abs(neighbor - value))
    distance = 2abs(offset)
    distance < step && return q
    return distance == step && iseven(numerator(exact / step)) ? q : nothing
end

function has_uncertain_float(expr)
    value = unwrap_const(expr)
    value isa BasicSymbolic ||
        return value isa Union{Float16, Float32, Float64} && simple_fraction(value) === nothing
    return iscall(value) && any(has_uncertain_float, arguments(value))
end

function float_value(expr)
    value = unwrap_const(expr)
    value isa BasicSymbolic || return value
    op = operation(value)
    args = map(float_value, arguments(value))
    op === (/) && return args[1] / args[2]
    op === (^) && args[1] isa Integer && args[2] < 0 && return float(args[1])^args[2]
    # The stored order of terms varies between Julia versions; fix the order of rounding.
    (op === (+) || op === (*)) && return reduce(op, sort!(args; by = a -> (abs(a), a)))
    return op(args...)
end

# Some supported versions of `substitute` evaluate constant subterms, so exclude those from
# the substitution.
substitute_keeping_constants(expr, var, value) =
    SymbolicUtils.substitute(expr, Dict(var => value); filterer = !is_constant)

function exact_exp(value, ::Type{T}) where {T}
    value isa Real && isfinite(value) || return exp(value)
    return iszero(value) ? 1 : exp(SymbolicUtils.Const{T}(value))
end

function exact_log(value, ::Type{T}) where {T}
    v = unwrap_const(value)
    v isa Real && isfinite(v) && v > 0 || return _log(value)
    return isone(v) ? 0 : log(SymbolicUtils.Const{T}(v))
end

# MPFR rounds at the destination precision, with 2 for up and 3 for down.
mpfr_rounding(::typeof(RoundUp)) = Cint(2)
mpfr_rounding(::typeof(RoundDown)) = Cint(3)

for op in (:neg, :exp, :log)
    @eval function mpfr_endpoint(::Val{$(QuoteNode(op))}, bits, rounding, input::BigFloat)
        result = BigFloat(; precision = bits)
        ccall(
            ($(QuoteNode(Symbol(:mpfr_, op))), libmpfr), Cint,
            (Ref{BigFloat}, Ref{BigFloat}, Cint),
            result, input, mpfr_rounding(rounding)
        )
        return result
    end
end

for (op, operand_type) in ((:add, BigFloat), (:sub, BigFloat), (:mul, BigFloat), (:div, BigFloat), (:pow_z, BigInt))
    @eval function mpfr_endpoint(::Val{$(QuoteNode(op))}, bits, rounding, a::BigFloat, b::$operand_type)
        result = BigFloat(; precision = bits)
        ccall(
            ($(QuoteNode(Symbol(:mpfr_, op))), libmpfr), Cint,
            (Ref{BigFloat}, Ref{BigFloat}, Ref{$operand_type}, Cint),
            result, a, b, mpfr_rounding(rounding)
        )
        return result
    end
end

checked_enclosure(lo, hi) = (isnan(lo) || isnan(hi)) ? nothing : (lo, hi)

function monotone_enclosure(op, a, bits)
    return checked_enclosure(
        mpfr_endpoint(op, bits, RoundDown, a[1]), mpfr_endpoint(op, bits, RoundUp, a[2])
    )
end

function add_enclosures(a, b, bits)
    return checked_enclosure(
        mpfr_endpoint(Val(:add), bits, RoundDown, a[1], b[1]),
        mpfr_endpoint(Val(:add), bits, RoundUp, a[2], b[2])
    )
end

function negate_enclosure(a, bits)
    return monotone_enclosure(Val(:neg), reverse(a), bits)
end

function extrema_enclosure(op, pairs, bits)
    lo = minimum(pair -> mpfr_endpoint(op, bits, RoundDown, pair...), pairs)
    hi = maximum(pair -> mpfr_endpoint(op, bits, RoundUp, pair...), pairs)
    return checked_enclosure(lo, hi)
end

function mul_enclosures(a, b, bits)
    return extrema_enclosure(Val(:mul), Iterators.product(a, b), bits)
end

function div_enclosures(a, b, bits)
    b[1] <= 0 <= b[2] && return nothing
    return extrema_enclosure(Val(:div), Iterators.product(a, b), bits)
end

exp_enclosure(a, bits) = monotone_enclosure(Val(:exp), a, bits)

function log_enclosure(a, bits)
    a[2] < 0 && throw(DomainError(Float64(a[2]), "Real logarithm of a negative constant"))
    return a[1] > 0 ? monotone_enclosure(Val(:log), a, bits) : nothing
end

function integer_power_enclosure(a, n::Integer, bits)
    lo, hi = a
    straddles_zero = lo <= 0 <= hi
    straddles_zero && n < 0 && return nothing
    power = BigInt(n)
    bounds = extrema_enclosure(Val(:pow_z), ((lo, power), (hi, power)), bits)
    bounds === nothing && return nothing
    return straddles_zero && n > 0 && iseven(n) ?
        (BigFloat(0; precision = bits), bounds[2]) : bounds
end

# With `widen = true`, an uncertain float `v` stands for any number within a relative
# distance of 2^(13 - precision(v)) of it, which is 2^-40 for `Float64`.
enclose(value, bits, widen::Bool) = nothing
function enclose(value::Union{Integer, Irrational{:π}}, bits, widen::Bool)
    return (BigFloat(value, RoundDown; precision = bits), BigFloat(value, RoundUp; precision = bits))
end
enclose(::Irrational{:ℯ}, bits, widen::Bool) = exp_enclosure(enclose(1, bits, widen), bits)
function enclose(value::Rational, bits, widen::Bool)
    num, den = enclose(numerator(value), bits, widen), enclose(denominator(value), bits, widen)
    return div_enclosures(num, den, bits)
end
function enclose(value::AbstractFloat, bits, widen::Bool)
    q = simple_fraction(value)
    q === nothing || return enclose(q, bits, widen)
    lo = BigFloat(value, RoundDown; precision = bits)
    hi = BigFloat(value, RoundUp; precision = bits)
    if widen && value isa Union{Float16, Float32, Float64}
        magnitude = BigFloat(abs(value), RoundUp; precision = bits)
        scale = BigFloat(ldexp(1.0, 13 - precision(value)); precision = bits)
        margin = mpfr_endpoint(Val(:mul), bits, RoundUp, magnitude, scale)
        lo = mpfr_endpoint(Val(:sub), bits, RoundDown, lo, margin)
        hi = mpfr_endpoint(Val(:add), bits, RoundUp, hi, margin)
    end
    return checked_enclosure(lo, hi)
end
function enclose(expr::BasicSymbolic, bits, widen::Bool)
    value = unwrap_const(expr)
    value === expr || return enclose(value, bits, widen)
    op = operation(expr)
    args = arguments(expr)
    bounds = map(a -> enclose(a, bits, widen), args)
    any(isnothing, bounds) && return nothing
    if op === (+) || op === (*)
        combine = op === (+) ? add_enclosures : mul_enclosures
        result = first(bounds)
        for next in Iterators.drop(bounds, 1)
            result = combine(result, next, bits)
            result === nothing && return nothing
        end
        return result
    elseif op === (-)
        length(bounds) == 1 && return negate_enclosure(only(bounds), bits)
        return add_enclosures(bounds[1], negate_enclosure(bounds[2], bits), bits)
    elseif op === (/)
        return div_enclosures(bounds[1], bounds[2], bits)
    elseif op === exp
        return exp_enclosure(only(bounds), bits)
    elseif op === log
        return log_enclosure(only(bounds), bits)
    end
    @assert op === (^)
    exponent = unwrap_const(args[2])
    if exponent isa Union{Integer, Rational} && isinteger(exponent)
        return integer_power_enclosure(bounds[1], Integer(exponent), bits)
    end
    logarithm = log_enclosure(bounds[1], bits)
    logarithm === nothing && return nothing
    product = mul_enclosures(bounds[2], logarithm, bits)
    return product === nothing ? nothing : exp_enclosure(product, bits)
end

function primitive_power(value::BigInt)
    ccall((:__gmpz_perfect_power_p, libgmp), Cint, (Ref{BigInt},), value) == 0 &&
        return value, 1
    root = BigInt()
    for exponent in (ndigits(value; base = 2) - 1):-1:2
        exact = ccall(
            (:__gmpz_root, libgmp), Cint,
            (Ref{BigInt}, Ref{BigInt}, Culong), root, value, exponent
        )
        exact != 0 && return root, exponent
    end
    return value, 1
end

exact_fraction(value::AbstractFloat) = Rational{BigInt}(value)
function exact_fraction(value::BigFloat)
    iszero(value) && return BigInt(0) // BigInt(1)
    # Extract the stored bits before using the value in an exact zero proof.
    significand = BigInt()
    exponent = ccall(
        (:mpfr_get_z_2exp, libmpfr), Clong,
        (Ref{BigInt}, Ref{BigFloat}), significand, value
    )
    return exponent < 0 ? significand // (BigInt(1) << -exponent) :
        (significand << exponent) // BigInt(1)
end

"""
    abstract_constants(expr, atoms, T, exact)

Replace constant `exp` and `log` calls in `expr` by opaque symbols, recorded in `atoms`, so
that algebraic simplification cannot evaluate and round them. `exp` of a rational number is
written as a power of the symbol for `ℯ`. With `exact = true`, arithmetic is also exact:
floating-point numbers are replaced by rationals.
"""
function abstract_constants(expr, atoms, ::Type{T}, exact) where {T}
    value = unwrap_const(expr)
    atom(key) = get!(() -> SymbolicUtils.Sym{T}(gensym(:constant); type = Real), atoms, key)
    if !(value isa BasicSymbolic)
        value === ℯ && return atom((exp, 1))
        value isa AbstractIrrational && return atom(value)
        exact && value isa AbstractFloat && isfinite(value) || return value
        return @something simple_fraction(value) exact_fraction(value)
    end
    iscall(value) || return value
    op = operation(value)
    args = Any[abstract_constants(a, atoms, T, exact) for a in arguments(value)]
    if (op === exp || op === log) && is_constant(value)
        arg = only(args)
        op === log && arg isa Real && isone(arg) && return 0
        if exact && op === log && arg isa Union{Integer, Rational} && arg > 0
            num = BigInt(numerator(arg))
            den = BigInt(denominator(arg))
            result = 0
            if num > 1
                base, exponent = primitive_power(num)
                result += exponent * atom((log, base))
            end
            if den > 1
                base, exponent = primitive_power(den)
                result -= exponent * atom((log, base))
            end
            return result
        end
        if op === exp && arg isa Union{Integer, Rational}
            return atom((exp, 1))^(isinteger(arg) ? Int(arg) : arg)
        end
        return atom((op, arg))
    end
    if exact && all(a -> a isa Union{Integer, Rational}, args)
        op === (^) && !isinteger(args[2]) && return atom((op, args[1], args[2]))
        numbers = map(a -> Rational{BigInt}(a), args)
        op === (/) && return numbers[1] // numbers[2]
        op === (^) && return numbers[1]^Int(args[2])
        return op(numbers...)
    end
    return op(args...)
end

function proves_zero(expr::BasicSymbolic{T}) where {T}
    abstracted = abstract_constants(expr, Dict{Any, Any}(), T, true)
    return isknownzero(simplify(abstracted, expand = true))
end

function literal_log_sign(expr::BasicSymbolic)
    iscall(expr) && operation(expr) === log || return nothing
    arg = unwrap_const(only(arguments(expr)))
    arg isa AbstractFloat && isfinite(arg) && arg > 0 || return nothing
    return arg > 1 ? 1 : (arg < 1 ? -1 : 0)
end

function factor_sign(expr)
    value = unwrap_const(expr)
    value isa BasicSymbolic && return certified_sign(value)
    return value isa Real && isfinite(value) ? (value > 0 ? 1 : (value < 0 ? -1 : 0)) : nothing
end

function multiplicative_sign(expr::BasicSymbolic)
    iscall(expr) || return nothing
    op = operation(expr)
    args = arguments(expr)
    if op === (-) && length(args) == 1
        s = factor_sign(only(args))
        return s === nothing ? nothing : -s
    elseif op === (*)
        result = 1
        for arg in args
            s = factor_sign(arg)
            s === nothing && return nothing
            result *= s
        end
        return result
    elseif op === (/)
        num = factor_sign(args[1])
        den = factor_sign(args[2])
        (num === nothing || den === nothing || iszero(den)) && return nothing
        return num * den
    elseif op === (^)
        exponent = unwrap_const(args[2])
        exponent isa Union{Integer, Rational} && isinteger(exponent) || return nothing
        n = Integer(exponent)
        base = factor_sign(args[1])
        (base === nothing || (iszero(base) && n <= 0)) && return nothing
        return iszero(base) ? 0 : (iseven(n) ? 1 : base)
    end
    return nothing
end

function certified_sign(expr::BasicSymbolic)
    s = literal_log_sign(expr)
    s === nothing || return s
    for bits in CONSTANT_PRECISIONS
        bounds = enclose(expr, bits, true)
        bounds === nothing && continue
        bounds[1] > 0 && return 1
        bounds[2] < 0 && return -1
        # Only a well-defined constant can be proven to be zero.
        bits == first(CONSTANT_PRECISIONS) && proves_zero(expr) && return 0
    end
    return multiplicative_sign(expr)
end

"""
    constant_sign(c, float_zero)

Return the sign of the constant `c`, or `nothing` if it cannot be determined.

`float_zero` is `true` when the input of `limit` contains an uncertain float. A constant
whose sign depends on such a float is then taken to be zero if it evaluates to zero in
floating-point arithmetic, as `log(2) - 0.6931471805599453` does.
"""
function constant_sign(c, float_zero)
    value = unwrap_const(c)
    value isa BasicSymbolic || return sign(value)
    s = certified_sign(value)
    s === nothing && float_zero && has_uncertain_float(value) &&
        iszero(float_value(value)) && return 0
    return s
end

function throw_undetermined_sign(c)
    return error(
        "Cannot determine the sign of the constant $c, so the limit cannot be computed \
        reliably. It was not distinguished from zero with $(last(CONSTANT_PRECISIONS))-bit \
        arithmetic, within the rounding uncertainty of any floating-point numbers in it."
    )
end

determined_sign(c, float_zero) =
    @something constant_sign(c, float_zero) throw_undetermined_sign(c)

round_constant(value, ::Type{Float64}, bits) = Float64(value, RoundNearest)
round_constant(value, ::Type{BigFloat}, bits) = BigFloat(value, RoundNearest; precision = bits)

function constant_value(c::BasicSymbolic, float_zero, result_bits)
    result_type = result_bits > 0 ? BigFloat : Float64
    zero_result = result_type === BigFloat ? BigFloat(0; precision = result_bits) : 0.0
    constant_sign(c, float_zero) == 0 && return zero_result
    for extra_bits in CONSTANT_PRECISIONS
        bounds = enclose(c, result_bits + extra_bits, false)
        bounds === nothing && continue
        lo, hi = map(value -> round_constant(value, result_type, result_bits), bounds)
        lo == hi && return iszero(lo) ? zero_result : lo
    end
    return error("Cannot evaluate the constant $c to $result_type precision")
end

bigfloat_precision(value) = 0
bigfloat_precision(value::BigFloat) = precision(value)
function bigfloat_precision(expr::BasicSymbolic)
    value = unwrap_const(expr)
    value === expr || return bigfloat_precision(value)
    return iscall(expr) ? maximum(bigfloat_precision, arguments(expr); init = 0) : 0
end

# Convert a constant limit value to floating point. A value that still depends on symbols is
# left exact (rounding its constants one by one could destroy a cancellation between them),
# as is an `input` that does not depend on the limit variable.
function limit_value(value, input, float_zero, point = nothing)
    value isa BasicSymbolic && !isequal(value, input) && is_constant(value) || return value
    constant = unwrap_const(value)
    constant isa BasicSymbolic || return constant
    bits = max(bigfloat_precision(constant), bigfloat_precision(input), bigfloat_precision(point))
    bits > 0 && (bits = max(bits, precision(BigFloat)))
    return constant_value(constant, float_zero, bits)
end
