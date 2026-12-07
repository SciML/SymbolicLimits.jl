# `exp` and `log` of numeric constants are not evaluated while a limit is computed. Zero
# tests and signs of constants such as `log(1 + exp(3)) - 3` come from `BigFloat` enclosures
# of increasing precision or from an algebraic proof of zero. When neither settles the
# question the answer is "unknown", and a computation that depends on it throws.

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
    return denominator(q) <= 10^6 && oftype(value, q) == value ? q : nothing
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

# An enclosure is a `(lower, upper)` pair of `BigFloat`s, or `nothing` if no bound is known.
# MPFR rounds each operation below to a neighbor of the exact result, so one step outward on
# each side encloses it.
function outward(lo::BigFloat, hi::BigFloat)
    (isnan(lo) || isnan(hi)) && return nothing
    return prevfloat(lo), nextfloat(hi)
end

add_enclosures(a, b) = outward(a[1] + b[1], a[2] + b[2])
negate_enclosure(a) = (-a[2], -a[1])

function mul_enclosures(a, b)
    products = (a[1] * b[1], a[1] * b[2], a[2] * b[1], a[2] * b[2])
    any(isnan, products) && return nothing
    return outward(minimum(products), maximum(products))
end

function div_enclosures(a, b)
    b[1] <= 0 <= b[2] && return nothing
    reciprocal = outward(inv(b[2]), inv(b[1]))
    return reciprocal === nothing ? nothing : mul_enclosures(a, reciprocal)
end

exp_enclosure(a) = outward(exp(a[1]), exp(a[2]))

function log_enclosure(a)
    a[2] < 0 && throw(DomainError(Float64(a[2]), "Real logarithm of a negative constant"))
    return a[1] > 0 ? outward(log(a[1]), log(a[2])) : nothing
end

function integer_power_enclosure(a, n::Integer)
    lo, hi = a
    straddles_zero = lo <= 0 <= hi
    straddles_zero && n < 0 && return nothing
    p, q = lo^n, hi^n
    bounds = outward(min(p, q), max(p, q))
    bounds === nothing && return nothing
    return straddles_zero && iseven(n) ? (zero(BigFloat), bounds[2]) : bounds
end

# With `widen = true`, an uncertain float `v` stands for any number within a relative
# distance of 2^(13 - precision(v)) of it, which is 2^-40 for `Float64`.
enclose(value, widen::Bool) = nothing
function enclose(value::Union{Integer, Irrational{:π}, Irrational{:ℯ}}, widen::Bool)
    x = BigFloat(value)
    return outward(x, x)
end
function enclose(value::Rational, widen::Bool)
    num, den = enclose(numerator(value), widen), enclose(denominator(value), widen)
    return div_enclosures(num, den)
end
function enclose(value::AbstractFloat, widen::Bool)
    q = simple_fraction(value)
    q === nothing || return enclose(q, widen)
    x = BigFloat(value)
    uncertain = widen && value isa Union{Float16, Float32, Float64}
    margin = uncertain ? abs(x) * ldexp(big(1.0), 13 - precision(value)) : zero(x)
    return outward(x - margin, x + margin)
end
function enclose(expr::BasicSymbolic, widen::Bool)
    value = unwrap_const(expr)
    value === expr || return enclose(value, widen)
    op = operation(expr)
    args = arguments(expr)
    bounds = map(a -> enclose(a, widen), args)
    any(isnothing, bounds) && return nothing
    if op === (+) || op === (*)
        combine = op === (+) ? add_enclosures : mul_enclosures
        result = first(bounds)
        for next in Iterators.drop(bounds, 1)
            result = combine(result, next)
            result === nothing && return nothing
        end
        return result
    elseif op === (-)
        length(bounds) == 1 && return negate_enclosure(only(bounds))
        return add_enclosures(bounds[1], negate_enclosure(bounds[2]))
    elseif op === (/)
        return div_enclosures(bounds[1], bounds[2])
    elseif op === exp
        return exp_enclosure(only(bounds))
    elseif op === log
        return log_enclosure(only(bounds))
    end
    @assert op === (^)
    exponent = unwrap_const(args[2])
    if exponent isa Union{Integer, Rational} && isinteger(exponent)
        return integer_power_enclosure(bounds[1], Integer(exponent))
    end
    logarithm = log_enclosure(bounds[1])
    logarithm === nothing && return nothing
    product = mul_enclosures(bounds[2], logarithm)
    return product === nothing ? nothing : exp_enclosure(product)
end

function enclose(value, bits::Int, widen::Bool)
    return setprecision(() -> enclose(value, widen), BigFloat, bits)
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
        return @something simple_fraction(value) Rational{BigInt}(value)
    end
    iscall(value) || return value
    op = operation(value)
    args = Any[abstract_constants(a, atoms, T, exact) for a in arguments(value)]
    if (op === exp || op === log) && is_constant(value)
        arg = only(args)
        op === log && arg isa Real && isone(arg) && return 0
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

function certified_sign(expr::BasicSymbolic)
    for bits in CONSTANT_PRECISIONS
        bounds = enclose(expr, bits, true)
        bounds === nothing && continue
        bounds[1] > 0 && return 1
        bounds[2] < 0 && return -1
        # Only a well-defined constant can be proven to be zero.
        bits == first(CONSTANT_PRECISIONS) && proves_zero(expr) && return 0
    end
    return nothing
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

function constant_value(c::BasicSymbolic, float_zero)
    constant_sign(c, float_zero) == 0 && return 0.0
    for bits in CONSTANT_PRECISIONS
        bounds = enclose(c, bits, false)
        bounds === nothing && continue
        lo, hi = Float64(bounds[1]), Float64(bounds[2])
        lo == hi && return iszero(lo) ? 0.0 : lo
    end
    return error("Cannot evaluate the constant $c to Float64 precision")
end

# Convert a constant limit value to floating point. A value that still depends on symbols is
# left exact (rounding its constants one by one could destroy a cancellation between them),
# as is an `input` that does not depend on the limit variable.
function limit_value(value, input, float_zero)
    value isa BasicSymbolic && !isequal(value, input) && is_constant(value) || return value
    constant = unwrap_const(value)
    return constant isa BasicSymbolic ? constant_value(constant, float_zero) : constant
end
