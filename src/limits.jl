# Paper: https://www.cybertester.com/data/gruntz.pdf (1996)

# The limit_inf of a continuous function `f` (e.g. all rational functions) is the function
# applied to the limits `y...` of its arguments (provided `f(y...)`` exists)

# Generations of limit_inf algorithms:

# 1) heuristic
# 2) series
# 3) this

# Comparability class: f ≍ g iff log(f)/log(g) -> c for c ∈ ℝ*
# f ≺ g iff log(f)/log(g) -> 0
# Ω(expr) is the set of most varying subexpressions of expr

# Topl-sort Ω by containment
# Take a smallest element of Ω and call it ω.
# From largest to smallest, rewrite elements f ∈ Ω in terms of ω in the form
# Assume f is of the form exp(s) and ω is of the form exp(t).
# -- Recursively compute c = lim(s/t)
# f = exp(s) = exp((s/t)*t) = exp(t)^(s/t) = ω^(s/t) ≠ ω^c
# f = f*ω^c/ω^c = exp(log(f)-c*log(ω))*ω^c = exp(s-ct)*ω^c

# Recursively compute a series expansion of the rewritten expression in terms of ω
# This should be a lazy construction that includes a query to a zero-equivalence oracle

# We can't just do a series expansion of the raw input in terms of x because given a series
# expansion of `g` in terms of `x`, how do we get a series expansion of `log(g)` in terms of
# `x`?

using SymbolicUtils: SymbolicUtils, simplify, unwrap_const
using SymbolicUtils: BasicSymbolic, isterm, issym, isdiv, isadd, ismul, symtype
using TermInterface: TermInterface, arguments, iscall, operation

"""
    is_exp(expr)

Check if an expression is of the form `exp(...)`.

# Arguments

  - `expr`: The value to classify.

# Returns

`true` when `expr` is a symbolic call to `exp`; otherwise `false`.
"""
is_exp(expr) = false
is_exp(expr::BasicSymbolic) = iscall(expr) && operation(expr) == exp

isconstant(expr::BasicSymbolic) = !issym(expr) && !iscall(expr)
isaddmul(expr::BasicSymbolic) = isadd(expr) || ismul(expr)

wrapped_irrational(expr) = nothing
function wrapped_irrational(expr::BasicSymbolic)
    isterm(expr) && operation(expr) === identity || return nothing
    args = arguments(expr)
    length(args) == 1 || return nothing
    value = unwrap_const(only(args))
    return value isa AbstractIrrational ? value : nothing
end

has_wrapped_irrational(expr) = false
has_wrapped_irrational(expr::BasicSymbolic) =
    iscall(expr) && (wrapped_irrational(expr) !== nothing || any(has_wrapped_irrational, arguments(expr)))

unsupported_irrational_limit() =
    ArgumentError("This combination of an irrational constant and other terms is not supported")

function irrational_limit_inf(expr, var, h)
    constant = wrapped_irrational(expr)
    constant === nothing || return constant, Set{Any}()
    log_product = !signbit(h) && issym(var) && is_exp(expr)
    if log_product
        log_expr = only(arguments(expr))
        iscall(log_expr) && operation(log_expr) === log || return nothing
        expr = only(arguments(log_expr))
        iscall(expr) && operation(expr) === (*) || return nothing
    end
    iscall(expr) || return nothing
    op = operation(expr)
    args = arguments(expr)
    (op === (+) || op === (*) || op === (/)) && length(args) == 2 || return nothing
    a, b = args
    variable_first = a === var
    variable_first || b === var || return nothing
    constant = wrapped_irrational(variable_first ? b : a)
    constant === nothing && return nothing
    negative_coefficient = op !== (+) && signbit(float(constant))
    log_product && negative_coefficient && return nothing
    negative = xor(signbit(h), negative_coefficient)
    T = promote_type(typeof(h), typeof(constant))
    magnitude = op === (/) && !variable_first ? zero(T) : T(Inf)
    return (negative ? -magnitude : magnitude), Set{Any}()
end

function isknownzero(expr)
    value = unwrap_const(SymbolicUtils.unwrap(expr))
    return (value isa Number || value isa AbstractArray) && iszero(value)
end

struct LimitAssumptions
    recorded::Set{Any}
    zero_cache::IdDict{BasicSymbolic, Tuple{Bool, Bool}}
    # (expr, x) => (limit, sign). A hit records nothing, so `recorded` must only grow.
    signed_cache::IdDict{Tuple{BasicSymbolic, BasicSymbolic}, Tuple{Any, Any}}
end

function LimitAssumptions()
    return LimitAssumptions(
        Set{Any}(), IdDict{BasicSymbolic, Tuple{Bool, Bool}}(),
        IdDict{Tuple{BasicSymbolic, BasicSymbolic}, Tuple{Any, Any}}()
    )
end
function Base.push!(assumptions::LimitAssumptions, condition)
    push!(assumptions.recorded, condition)
    return assumptions
end

# unused. This function provides a measure of the "size" of an expression, for use in proofs
# of termination and debugging nontermination only:
# function S(expr, x)
#     expr === x && return Set([x])
#     expr isa BasicSymbolic || return Set([])
#     t = exprtype(expr)
#     t == SYM && return Set([])
#     t in (ADD, MUL, DIV) && return mapreduce(Base.Fix2(S, x), ∪, arguments(expr))
#     t == POW && arguments(expr)[2] isa Real && isinteger(arguments(expr)[2]) && return S(arguments(expr)[1], x)
#     t == POW && error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
#     t == TERM && operation(expr) == log && return S(only(arguments(expr)), x) ∪ Set([expr])
#     t == TERM && operation(expr) == exp && return S(only(arguments(expr)), x) ∪ Set([expr])
# end
# _size(expr, x) = length(S(expr, x))

"""
    limit_inf(expr, x)

Compute the one-sided limit of `expr` as `x` approaches positive infinity.

# Arguments

  - `expr`: The scalar expression whose limit is computed.
  - `x::BasicSymbolic`: The symbolic variable approaching positive infinity.

# Returns

A tuple `(value, assumptions)`, where `assumptions` records the propositions used by the
zero-equivalence heuristic.
"""
function limit_inf(expr, x::BasicSymbolic)
    assumptions = LimitAssumptions()
    return limit_inf(expr, x, assumptions), assumptions.recorded
end

limit_inf(expr, x::BasicSymbolic, assumptions::LimitAssumptions) =
    signed_limit_inf(expr, x, assumptions)[1]

function log_monomial_degree_sign(expr, x)
    expr === x && return (1, 1)
    if isconstant(expr)
        value = unwrap_const(expr)
        value isa Real && isfinite(value) && !iszero(value) || return nothing
        return (0, signbit(value) ? -1 : 1)
    end
    iscall(expr) || return nothing
    type = symtype(expr)
    (type === Number || type <: Real) || return nothing
    op = operation(expr)
    if op === (*)
        degree, coefficient_sign = 0, 1
        for arg in arguments(expr)
            part = log_monomial_degree_sign(arg, x)
            part === nothing && return nothing
            degree, overflow = Base.Checked.add_with_overflow(degree, part[1])
            overflow && return nothing
            coefficient_sign *= part[2]
        end
        return degree, coefficient_sign
    elseif op === (/)
        num, den = arguments(expr)
        numerator = log_monomial_degree_sign(num, x)
        numerator === nothing && return nothing
        denominator = log_monomial_degree_sign(den, x)
        denominator === nothing && return nothing
        degree, overflow = Base.Checked.sub_with_overflow(numerator[1], denominator[1])
        overflow && return nothing
        return degree, numerator[2] * denominator[2]
    elseif op === (^)
        base, exponent = arguments(expr)
        part = log_monomial_degree_sign(base, x)
        part === nothing && return nothing
        exponent = unwrap_const(exponent)
        exponent isa Integer && 0 < exponent <= typemax(Int) || return nothing
        degree, overflow = Base.Checked.mul_with_overflow(part[1], Int(exponent))
        overflow && return nothing
        return degree, iseven(exponent) ? 1 : part[2]
    end
    return nothing
end

"""
    signed_limit_inf(expr, x, assumptions)

Compute the limit of `expr` as `x` approaches infinity and return `(limit, sign)`.
This function handles both symbolic expressions and scalar values, tracking assumptions
made during the computation.

For scalar expressions, returns `(expr, sign(expr))`.
For symbolic expressions, applies the Gruntz algorithm to compute the limit.

# Arguments

  - `expr`: The expression to take the limit of
  - `x`: The variable approaching infinity
  - `assumptions`: A set to track assumptions made during computation

# Returns

A tuple `(limit, sign)` where:

  - `limit`: The computed limit value
  - `sign`: The sign of the limit
"""
function signed_limit_inf(expr::Field, x::BasicSymbolic, assumptions) where {Field}
    @assert symtype(x) <: Field || Field <: symtype(x)
    return expr, sign(expr)
end
function signed_limit_inf(expr::BasicSymbolic{T}, x::BasicSymbolic{T}, assumptions) where {T}
    Field = symtype(expr)
    @assert symtype(x) <: Field || Field <: symtype(x)
    expr === x && return (Inf, 1)
    isconstant(expr) && return signed_limit_inf(unwrap_const(expr), x, assumptions)
    return signed_limit_result(expr, x, assumptions)
end

signed_limit_result(expr, x, assumptions) = gruntz_signed_limit(expr, x, assumptions)
function signed_limit_result(expr, x, assumptions::LimitAssumptions)
    return get!(
        () -> gruntz_signed_limit(expr, x, assumptions), assumptions.signed_cache, (expr, x)
    )
end

function gruntz_signed_limit(expr::BasicSymbolic{T}, x::BasicSymbolic{T}, assumptions) where {T}
    Field = symtype(expr)
    if issym(x) && is_exp(expr) && (symtype(x) === Number || symtype(x) === Real)
        arg = only(arguments(expr))
        if iscall(arg) && operation(arg) === log
            log_arg = only(arguments(arg))
            monomial = log_monomial_degree_sign(log_arg, x)
            # A nonzero degree determines the limit without coefficient arithmetic.
            if monomial !== nothing && !iszero(monomial[1])
                degree, coefficient_sign = monomial
                coefficient_sign < 0 && throw(DomainError(log_arg, "Real logarithm has an eventually negative argument"))
                return (degree < 0 ? 0 : Inf, 1)
            end
        end
    end
    Ω = most_rapidly_varying_subexpressions(expr, x, assumptions)
    isempty(Ω) && return (expr, sign(expr))
    ω_val = last(Ω)
    ω_sym = SymbolicUtils.Sym{T}(Symbol(:ω, gensym()); type = Field)

    while !is_exp(ω_val) # equivalent to x ∈ Ω
        expr = recursive(expr) do f, ex
            symtype(ex) === Field || return ex
            iscall(ex) || return ex === x ? exp(x) : ex
            operation(ex)(f.(arguments(ex))...)
        end
        expr = log_exp_simplify(expr)
        # Ω = most_rapidly_varying_subexpressions(expr, x) NO! this line could lead to infinite recursion
        Ω = [
            log_exp_simplify(
                recursive(expr) do f, ex
                    symtype(ex) === Field || return ex
                    iscall(ex) || return ex === x ? exp(x) : ex
                    operation(ex)(f.(arguments(ex))...)
                end
            ) for expr in Ω
        ]
        ω_val = last(Ω)
    end

    # normalize ω to approach zero (it is already structurally positive)
    @assert operation(ω_val) == exp
    h = only(arguments(ω_val))
    lm = signed_limit_inf(h, x, assumptions)[1]
    @assert isinf(lm)
    if lm > 0
        h = -h
        ω_val = exp(h)
    end

    # This ensures that mrv(expr2) == {ω}. TODO: do we need to do top-down with recursion even after replacement?
    expr2 = recursive(expr) do f, ex # This traverses from largest to smallest, as required?
        symtype(ex) === Field || return ex
        iscall(ex) || return ex
        if is_mrv_member(ex, Ω, assumptions)
            ex = rewrite(ex, ω_sym, h, x, assumptions)
            symtype(ex) === Field || return ex
            iscall(ex) || return ex
        end
        operation(ex)(f.(arguments(ex))...)
    end

    exponent = get_leading_exponent(expr2, ω_sym, h, assumptions)
    exponent === Inf && return (0, 0) # TODO: track sign
    leading_coefficient = get_series_term(expr2, ω_sym, h, exponent, assumptions)
    leading_coefficient, lc_sign = signed_limit_inf(leading_coefficient, x, assumptions)
    res = if exponent < 0
        # This will fail if leading_coefficient is not scalar, oh well, we'll solve that error later. Inf sign kinda matters.
        copysign(Inf, lc_sign), lc_sign
    elseif exponent > 0
        # This will fail if leading_coefficient is not scalar, oh well, we'll solve that error later. We can always drop zero sign
        copysign(zero(Field), lc_sign), lc_sign
    else
        leading_coefficient, lc_sign
    end
    return res
end

function is_mrv_member(expr, candidates, assumptions)
    # Even a failed probe before a structural match can record an assumption.
    return any(candidates) do candidate
        difference = isequal(candidate, expr) ? 0 : candidate - expr
        zero_equivalence(difference, assumptions)
    end
end

"""
    recursive(f, args...)

Apply `f` recursively to `args`, passing the recursive function as `f`'s first argument.

# Arguments

  - `f`: A callable accepting the recursive function followed by the current arguments.
  - `args...`: The initial arguments supplied to `f`.

# Returns

The result of `f`, with recursive calls delegated through the first argument it receives.

# Examples

```julia
recursive(expr) do f, ex
    # f is the recursive function, ex is the current expression
    # Apply f to subexpressions and build the result
end
```
"""
function recursive(f, args...)
    g(args...) = f(g, args...)
    return g(args...)
end

"""
    log_exp_simplify(expr)

Simplify expressions by canceling `log(exp(x))` → `x` transformations.

This function performs basic log-exp simplifications that are always valid, specifically
canceling `log(exp(x))` to `x`. This is a conservative simplification that doesn't extend domains.

# Arguments

  - `expr`: The expression to simplify

# Returns

The simplified expression with log-exp cancellations applied.
"""
log_exp_simplify(expr) = expr
function log_exp_simplify(expr::BasicSymbolic)
    issym(expr) && return expr
    isconstant(expr) && return expr
    isterm(expr) && operation(expr) == log ||
        return operation(expr)(log_exp_simplify.(arguments(expr))...)
    arg = log_exp_simplify(only(arguments(expr)))
    # TODO: return _log(arg)
    arg isa BasicSymbolic && isterm(arg) && operation(arg) == exp ||
        return log(arg)
    return only(arguments(arg))
end

"""
    strong_log_exp_simplify(expr)

Simplify nested logarithms and exponentials, including `log(exp(x))` and `exp(log(x))`.

# Arguments

  - `expr`: The expression to simplify.

# Returns

The simplified expression. Unlike [`log_exp_simplify`](@ref), this transformation can extend
the domain because it replaces `exp(log(x))` with `x`.
"""
strong_log_exp_simplify(expr) = expr
function strong_log_exp_simplify(expr::BasicSymbolic)
    iscall(expr) || return unwrap_const(expr)
    operation(expr) in (log, exp) ||
        return unwrap_const(operation(expr)(strong_log_exp_simplify.(arguments(expr))...))
    arg = strong_log_exp_simplify(only(arguments(expr)))
    # TODO: return _log(arg)
    iscall(arg) && operation(arg) in (log, exp) &&
        operation(arg) != operation(expr) || return operation(expr)(arg)
    return only(arguments(arg))
end

"""
    most_rapidly_varying_subexpressions(expr, x, assumptions)

Find the most rapidly varying subexpressions (MRV set) in `expr` with respect to `x`.

The MRV set consists of subexpressions that grow most rapidly as `x` approaches infinity.
This is a key component of the Gruntz algorithm for computing symbolic limits.

For scalar expressions, returns an empty list.

# Arguments

  - `expr`: The expression to analyze
  - `x`: The variable with respect to which we find rapidly varying subexpressions
  - `assumptions`: A set to track assumptions made during computation

# Returns

A list of the most rapidly varying subexpressions in `expr`.
"""
function most_rapidly_varying_subexpressions(expr::Field, x::BasicSymbolic{T}, assumptions) where {Field, T}
    @assert Field <: symtype(x)
    return []
end
function most_rapidly_varying_subexpressions(
        expr::BasicSymbolic{T}, x::BasicSymbolic{T}, assumptions
    ) where {T}
    Field = symtype(expr)
    @assert symtype(x) <: Field || Field <: symtype(x)
    issym(x) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $x"))
    # TODO: this is slow. This whole algorithm is slow. Profile, benchmark, and optimize it.
    ret = if isconstant(expr)
        return most_rapidly_varying_subexpressions(unwrap_const(expr), x, assumptions)
    elseif issym(expr)
        if expr.name == x.name
            [expr]
        else
            []
        end
    elseif isterm(expr)
        op = operation(expr)
        if op == log
            arg = only(arguments(expr))
            most_rapidly_varying_subexpressions(arg, x, assumptions)
        elseif op == exp
            arg = only(arguments(expr))
            res = if isfinite(signed_limit_inf(arg, x, assumptions)[1])
                most_rapidly_varying_subexpressions(arg, x, assumptions)
            else
                mrv_join(x, assumptions)([expr], most_rapidly_varying_subexpressions(arg, x, assumptions)) # ensure that the inner most exprs stay last
            end
            res
        elseif op == ^
            args = arguments(expr)
            @assert length(args) == 2
            base, exponent = args
            exponent = unwrap_const(exponent)
            if exponent isa Real && isinteger(exponent) && exponent > 0
                most_rapidly_varying_subexpressions(base, x, assumptions)
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isaddmul(expr) || isdiv(expr)
        mapreduce(
            expr -> most_rapidly_varying_subexpressions(expr, x, assumptions),
            mrv_join(x, assumptions), arguments(expr), init = []
        )
    else
        error("Unknown Expr type")
    end
    return ret
end

function is_exp_or_x(expr::BasicSymbolic, x::BasicSymbolic)
    return expr === x || iscall(expr) && operation(expr) == exp
end

"""
    compare_variance_rapidity(expr1, expr2, x, assumptions)

Compare the rapidity of growth between two expressions as `x` approaches infinity.

Returns:

  - `-1` if `expr1` grows slower than `expr2` (i.e., `expr1 ≺ expr2`)
  - `0` if `expr1` and `expr2` grow at the same rate (i.e., `expr1 ≍ expr2`)
  - `1` if `expr1` grows faster than `expr2` (i.e., `expr1 ≻ expr2`)

The comparison is based on the limit of `log(expr1)/log(expr2)` as `x` approaches infinity:

  - `f ≺ g` iff `log(f)/log(g) → 0`
  - `f ≍ g` iff `log(f)/log(g) → c` for some finite nonzero constant `c`
  - `f ≻ g` iff `log(f)/log(g) → ∞`

# Arguments

  - `expr1`, `expr2`: Expressions to compare (must be of the form `x` or `exp(...)`).
  - `x`: The variable approaching infinity
  - `assumptions`: A set to track assumptions made during computation

# Returns

An integer (-1, 0, or 1) indicating the relative growth rates.
"""
function compare_variance_rapidity(expr1, expr2, x, assumptions)
    @assert is_exp_or_x(expr1, x)
    @assert is_exp_or_x(expr2, x)
    # expr1 === expr2 && return 0 # both x (or both same exp, either way okay, but for sure we cover the both x case)
    # expr1 === x && expr2 !== x && return compare_variance_rapidity(expr2, expr1, x)
    # @assert expr1 !== x
    # if expr2 !== x
    #     # they are both exp's, so it's safe (i.e. not a larger sub-expression) to call
    #     lim = limit_inf(only(arguments(expr1))/only(arguments(expr2)), x) # equivalent to limit_inf(_log(expr1)/_log(expr2), x) = limit_inf(log(expr1)/log(expr2), x)
    # else
    #     s = only(arguments(expr1))
    #     if _occursin(ln(x), s)
    #         # also safe
    #         lim = limit_inf(s/ln(x), x)
    #     else
    #     s/ln(x)
    # end
    # iszero(lim) && return -1
    # isfinite(lim) && return 0
    # isinf(lim) && return 1

    lim = signed_limit_inf(_log(expr1) / _log(expr2), x, assumptions)[1]
    isknownzero(lim) && return -1
    isfinite(lim) && return 0
    isinf(lim) && return 1
    error("Unexpected limit_inf result: $lim") # e.g. if it depends on other variables?
end

function mrv_join(x, assumptions)
    return function (mrvs1, mrvs2)
        isempty(mrvs1) && return mrvs2
        isempty(mrvs2) && return mrvs1
        cmp = compare_variance_rapidity(first(mrvs1), first(mrvs2), x, assumptions)
        return if cmp == -1
            mrvs2
        elseif cmp == 1
            mrvs1
        else
            vcat(mrvs1, mrvs2) # sets? unions? performance? nah. This saves us a topo-sort.
        end
    end
end

"""
    rewrite(expr, ω, h, x, assumptions)

Rewrite `expr` in the form `A⋅ω^c` where `A` is less rapidly varying than `ω` and `c` is a real number.

This function takes an exponential expression and rewrites it in terms of a distinguished
exponential subexpression `ω`. The symbol `ω` represents `exp(h)` where `h` is the argument
of the most rapidly varying exponential.

The rewriting follows the formula: if `expr = exp(s)` and `ω = exp(h)`, then we compute
`c = lim(s/h, x, ∞)` and rewrite as `exp(s-c⋅h) ⋅ ω^c`.

# Arguments

  - `expr`: An exponential expression to rewrite (must be of the form `exp(...)`)
  - `ω`: A symbol representing the distinguished exponential `exp(h)`
  - `h`: The argument of the distinguished exponential
  - `x`: The variable approaching infinity
  - `assumptions`: A set to track assumptions made during computation

# Returns

An expression of the form `A⋅ω^c` where `A` is less rapidly varying than `ω`.
"""
function rewrite(
        expr::BasicSymbolic{T}, ω::BasicSymbolic{T},
        h::BasicSymbolic{T}, x::BasicSymbolic{T}, assumptions
    ) where {T}
    Field = symtype(expr)
    _T = promote_type(symtype(ω), symtype(h), symtype(x))
    @assert _T !== Any
    @assert _T <: Field || Field <: _T
    @assert iscall(expr) && operation(expr) == exp
    @assert issym(ω)
    @assert issym(x)

    s = only(arguments(expr))
    t = h
    c = signed_limit_inf(s / t, x, assumptions)[1]
    @assert isfinite(c) && !isknownzero(c)
    return exp(s - c * t) * ω^c # I wonder how this works with multiple variables...
end

signed_coefficient(x::Unsigned) = x <= typemax(Int) ? Int(x) : widen(signed(x))
function signed_coefficient(x::Rational{T}) where {T <: Unsigned}
    return signed_coefficient(numerator(x)) // signed_coefficient(denominator(x))
end
signed_coefficient(x) = x

is_unsigned_coefficient(x) = x isa Unsigned || x isa Rational{<:Unsigned}
is_signed_coefficient(x) = x isa Signed || x isa Rational{<:Signed}

series_coefficient_op(op, checked_op, a, b) = op(a, b)

function series_coefficient_op(op, checked_op, a::Union{Integer, Rational}, b::Union{Integer, Rational})
    if (is_unsigned_coefficient(a) && is_signed_coefficient(b)) ||
            (is_signed_coefficient(a) && is_unsigned_coefficient(b))
        a = signed_coefficient(a)
        b = signed_coefficient(b)
    end
    try
        # Rational arithmetic already checks its intermediate operations.
        return a isa Integer && b isa Integer ? checked_op(a, b) : op(a, b)
    catch err
        err isa OverflowError || rethrow()
        return op(big(a), big(b))
    end
end

add_series_coefficients(a, b) = series_coefficient_op(+, Base.Checked.checked_add, a, b)
mul_series_coefficients(a, b) = series_coefficient_op(*, Base.Checked.checked_mul, a, b)

pow_series_coefficient(a, n) = series_coefficient_op(^, ^, a, n)

function pow_series_coefficient(a::Integer, n)
    n == 1 && return a
    half = pow_series_coefficient(a, n ÷ 2)
    square = mul_series_coefficients(half, half)
    return iseven(n) ? square : mul_series_coefficients(square, a)
end

function is_structural_unit(expr)
    value = unwrap_const(expr)
    value isa Number && return value == 1
    if is_exp(expr)
        return isknownzero(only(arguments(expr)))
    elseif ismul(expr)
        return all(is_structural_unit, arguments(expr))
    elseif isdiv(expr)
        num, den = arguments(expr)
        return is_structural_unit(num) && is_structural_unit(den)
    elseif isterm(expr) && operation(expr) == ^
        base, exponent = arguments(expr)
        return unwrap_const(exponent) isa Real && is_structural_unit(base)
    end
    return false
end

function is_series_monomial(expr)
    (!iscall(expr) || is_structural_unit(expr)) && return true
    (ismul(expr) || isdiv(expr)) && return all(is_series_monomial, arguments(expr))
    return isterm(expr) && operation(expr) == (^) && is_series_monomial(first(arguments(expr)))
end

function is_series_polynomial(expr, ω)
    if issym(expr)
        return expr.name == ω.name
    elseif isconstant(expr)
        value = unwrap_const(expr)
        return value isa Union{Integer, Rational, Float16, Float32, Float64} && isfinite(value)
    elseif is_structural_unit(expr)
        return true
    elseif isadd(expr) || ismul(expr)
        return all(arg -> is_series_polynomial(arg, ω), arguments(expr))
    elseif isdiv(expr)
        num, den = arguments(expr)
        return is_series_polynomial(num, ω) && is_structural_unit(den)
    elseif isterm(expr) && operation(expr) == ^
        base, exponent = arguments(expr)
        n = unwrap_const(exponent)
        return n isa Real && isinteger(n) && 0 < n <= typemax(Int) &&
            is_series_polynomial(base, ω)
    end
    return false
end

function sum_series_terms(expr, ω, h, i, assumptions, exact)
    coefficient = exact ? 0 : zero(symtype(expr))
    positive = negative = false
    for arg in arguments(expr)
        term = get_series_term(arg, ω, h, i, assumptions, exact)
        coefficient = add_series_coefficients(coefficient, term)
        if !exact && term isa Real
            positive |= term > 0
            negative |= term < 0
        end
    end
    if coefficient isa Union{Float16, Float32, Float64} && positive && negative &&
            is_series_polynomial(expr, ω)
        # Test cancellation using the exact values represented by the binary floats.
        exact_term = sum_series_terms(expr, ω, h, i, assumptions, true)
        rounded = oftype(coefficient, exact_term)
        return iszero(rounded) && !iszero(exact_term) ? exact_term : rounded
    end
    return coefficient
end

"""
    get_series_term(expr, ω, h, i, assumptions)

Get the coefficient of `ω^i` in the series expansion of `expr` around the most rapidly varying term.

This function computes the `i`-th coefficient in the series expansion of `expr` in powers of `ω`,
where `ω` represents the expression `exp(h)`. The expansion takes the form:
`expr = c₀ + c₁⋅ω + c₂⋅ω² + ...`

This is a core component of the Gruntz algorithm for computing limits.

# Arguments

  - `expr`: The expression to expand
  - `ω`: A symbol representing the distinguished exponential `exp(h)`
  - `h`: The argument of the distinguished exponential
  - `i`: The power of `ω` for which to compute the coefficient
  - `assumptions`: A set to track assumptions made during computation

# Returns

The coefficient of `ω^i` in the series expansion of `expr`.
"""
function get_series_term(
        expr::BasicSymbolic{T}, ω::BasicSymbolic{T},
        h, i::Int, assumptions, exact::Bool = false
    ) where {T}
    Field = symtype(expr)
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))

    if isconstant(expr)
        return get_series_term(unwrap_const(expr), ω, h, i, assumptions, exact)
    elseif issym(expr)
        if expr.name == ω.name
            exact && return Int(i == 1)
            i == 1 ? one(Field) : zero(Field)
        else
            i == 0 ? expr : zero(Field)
        end
    elseif isterm(expr)
        exact && is_structural_unit(expr) && return Int(i == 0)
        op = operation(expr)
        if op == log
            arg = only(arguments(expr))
            exponent = get_leading_exponent(arg, ω, h, assumptions)
            t0 = get_series_term(arg, ω, h, exponent, assumptions)
            if i == 0
                unwrap_const(_log(t0) + h * exponent) # _log(t0 * ω^exponent), but get the cancelation right.
            else
                # TODO: refactor this to share code for the "sum of powers of a series" form
                sm = zero(Field)
                for k in 1:i # the sum starts at 1
                    term = i ÷ k
                    if term * k == i # integral
                        sm += (
                            -get_series_term(
                                arg, ω, h, term + exponent, assumptions
                            ) / t0
                        )^k / k
                    end
                end
                # TODO: All these for loops are ugly and error-prone
                # abstract this all away into a lazy series type to pay of the tech-debt.
                -sm
            end
        elseif op == exp
            i < 0 && return zero(Field)
            arg = only(arguments(expr))
            exponent = get_leading_exponent(arg, ω, h, assumptions)
            sm = i == 0 ? one(Field) : zero(Field) # k == 0 adds one to the sum
            if exponent == 0
                # e^c0 * sum (s-t0)^k/k!
                # TODO: refactor this to share code for the "sum of powers of a series" form
                for k in 1:i
                    term = i ÷ k
                    if term * k == i # integral
                        sm += get_series_term(arg, ω, h, term, assumptions)^k / factorial(k) # this could overflow... oh well. It'll error if it does.
                    end
                end
                sm * exp(get_series_term(arg, ω, h, exponent, assumptions))
            else
                @assert exponent > 0 # from the theory.
                # sum s^k/k!
                for k in 1:i
                    term = i ÷ k
                    if term * k == i && term >= exponent # integral and not structural zero
                        sm += get_series_term(arg, ω, h, term, assumptions)^k / factorial(k) # this could overflow... oh well. It'll error if it does.
                    end
                end
                sm
            end
        elseif op == ^
            args = arguments(expr)
            @assert length(args) == 2
            base, exponent = args
            exponent = unwrap_const(exponent)
            if exponent isa Real && isinteger(exponent) && exponent > 0
                base_exponent = exact && !is_series_monomial(base) ?
                    0 : get_leading_exponent(base, ω, h, assumptions)
                structural_zero = exact ? 0 : zero(Field)
                base_exponent === Inf && return structural_zero
                if exponent > typemax(Int)
                    base_exponent > 0 && return structural_zero
                    error("Not implemented: POW with exponent $exponent that does not fit in an Int.")
                end
                n = Int(exponent)
                if base_exponent isa Integer
                    lead = widemul(n, base_exponent)
                    i < lead && return structural_zero
                    (lead < typemin(Int) || lead > typemax(Int)) &&
                        error("Not implemented: POW with leading exponent $lead that does not fit in an Int.")
                end
                if i == n * base_exponent
                    leading = get_series_term(base, ω, h, base_exponent, assumptions, exact)
                    return pow_series_coefficient(leading, n)
                end
                is_series_monomial(base) && return structural_zero
                cache = Dict{Tuple{Int, Int}, Any}()
                function power_term(k, j)
                    return get!(cache, (k, j)) do
                        if k == 1
                            return get_series_term(base, ω, h, j, assumptions, exact)
                        end
                        if j == k * base_exponent
                            return pow_series_coefficient(power_term(1, base_exponent), k)
                        end
                        k1 = k ÷ 2
                        k2 = k - k1
                        exponent1 = k1 * base_exponent
                        exponent2 = k2 * base_exponent
                        coefficient_sum = structural_zero
                        for m in exponent1:(j - exponent2)
                            product = mul_series_coefficients(power_term(k1, m), power_term(k2, j - m))
                            coefficient_sum = add_series_coefficients(coefficient_sum, product)
                        end
                        coefficient_sum
                    end
                end
                power_term(n, i)
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isadd(expr)
        sum_series_terms(expr, ω, h, i, assumptions, exact)
    elseif ismul(expr)
        arg1, arg_rest = Iterators.peel(arguments(expr))
        arg2 = prod(arg_rest)
        # A polynomial's coefficients below order zero are structurally zero.
        exponent1 = exact ? 0 : get_leading_exponent(arg1, ω, h, assumptions)
        exponent2 = exact ? 0 : get_leading_exponent(arg2, ω, h, assumptions)
        sm = exact ? 0 : zero(Field)
        for j in exponent1:(i - exponent2)
            t1 = get_series_term(arg1, ω, h, j, assumptions, exact)
            t2 = get_series_term(arg2, ω, h, i - j, assumptions, exact)
            sm = add_series_coefficients(sm, mul_series_coefficients(t1, t2))
        end
        sm
    elseif isdiv(expr)
        args = arguments(expr)
        @assert length(args) == 2
        num, den = args
        exact && is_structural_unit(den) &&
            return get_series_term(num, ω, h, i, assumptions, exact)
        num_exponent = get_leading_exponent(num, ω, h, assumptions)
        den_exponent = get_leading_exponent(den, ω, h, assumptions)
        den_leading_term = get_series_term(den, ω, h, den_exponent, assumptions)
        @assert !zero_equivalence(den_leading_term, assumptions)
        sm = zero(Field)
        for j in num_exponent:(i + den_exponent)
            t_num = get_series_term(num, ω, h, j, assumptions)
            exponent = i + den_exponent - j
            # TODO: refactor this to share code for the "sum of powers of a series" form
            sm2 = exponent == 0 ? one(Field) : zero(Field) # k = 0 adds one to the sum
            for k in 1:exponent
                term = exponent ÷ k
                if term * k == exponent # integral
                    sm2 += (
                        -get_series_term(
                            den, ω, h, term + den_exponent, assumptions
                        ) / den_leading_term
                    )^k
                end
            end
            sm += sm2 * t_num
        end
        sm / den_leading_term
    else
        error("Unknown Expr type")
    end
end
function get_series_term(
        expr::Field, ω::BasicSymbolic{T}, h, i::Int, assumptions, exact::Bool = false
    ) where {Field, T}
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))
    i != 0 && return exact ? 0 : zero(Field)
    return exact && expr isa Union{Float16, Float32, Float64} ? Rational{BigInt}(expr) : expr
end

"""
    get_leading_exponent(expr, ω, h, assumptions)

Find the leading (smallest) exponent in the series expansion of `expr` in powers of `ω`.

This function determines the power of the leading term in the series expansion:
`expr = c_{e}⋅ω^e + c_{e+1}⋅ω^{e+1} + ...`
where `e` is the leading exponent (the smallest exponent with a non-zero coefficient).

Returns `Inf` if `expr` is equivalent to zero.

# Arguments

  - `expr`: The expression to analyze
  - `ω`: A symbol representing the distinguished exponential `exp(h)`
  - `h`: The argument of the distinguished exponential
  - `assumptions`: A set to track assumptions made during computation

# Returns

The leading exponent `e`, or `Inf` if `expr` is equivalent to zero.
"""
function get_leading_exponent(expr::BasicSymbolic{T}, ω::BasicSymbolic{T}, h, assumptions) where {T}
    Field = symtype(expr)
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))

    zero_equivalence(expr, assumptions) && return Inf

    if isconstant(expr)
        return get_leading_exponent(unwrap_const(expr), ω, h, assumptions)
    elseif issym(expr)
        if expr.name == ω.name
            1
        else
            0
        end
    elseif isterm(expr)
        op = operation(expr)
        if op == log
            arg = only(arguments(expr))
            exponent = get_leading_exponent(arg, ω, h, assumptions)
            lt = get_series_term(arg, ω, h, exponent, assumptions)
            # ω^0 coeff of log is log(lt)+h*exponent; nonzero unless lt≈1 and exponent==0
            if !zero_equivalence(lt - one(Field), assumptions) || !iszero(exponent)
                0
            else
                # There will never be a term with power less than 0, and the zero power term
                # is log(T0) which is handled above.
                findfirst(
                    i -> !zero_equivalence(get_series_term(expr, ω, h, i, assumptions), assumptions),
                    1:typemax(Int)
                )
            end
        elseif op == exp
            0
        elseif op == ^
            args = arguments(expr)
            @assert length(args) == 2
            base, exponent = args
            exponent = unwrap_const(exponent)
            if exponent isa Real && isinteger(exponent) && exponent > 0
                base_exponent = get_leading_exponent(base, ω, h, assumptions)
                if exponent isa Integer && base_exponent isa Integer
                    lead = widemul(exponent, base_exponent)
                    (lead < typemin(Int) || lead > typemax(Int)) &&
                        error("Not implemented: POW with leading exponent $lead that does not fit in an Int.")
                    Int(lead)
                else
                    exponent * base_exponent
                end
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isadd(expr)
        exponent = minimum(
            get_leading_exponent(arg, ω, h, assumptions)
                for arg in arguments(expr)
        )
        for i in exponent:typemax(Int)
            sm = get_series_term(expr, ω, h, i, assumptions)
            if !zero_equivalence(sm, assumptions)
                return i
            end
            i > exponent + 1000 && error("This is likely due to known zero_equivalence bugs")
        end
    elseif ismul(expr)
        sum(get_leading_exponent(arg, ω, h, assumptions) for arg in arguments(expr))
    elseif isdiv(expr)
        args = arguments(expr)
        @assert length(args) == 2
        num, den = args
        # The naive answer is actually correct. See the get_series_term implementation for how.
        get_leading_exponent(num, ω, h, assumptions) -
            get_leading_exponent(den, ω, h, assumptions)
    else
        error("Unknown Expr type")
    end
end
function get_leading_exponent(expr::Field, ω::BasicSymbolic{T}, h, assumptions) where {Field, T}
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))
    return zero_equivalence(expr, assumptions) ? Inf : 0
end

_log(x) = _log(x, nothing, nothing)
_log(x, ω, h) = log(x)
function _log(x::BasicSymbolic, ω, h)
    iscall(x) && operation(x) == exp && return only(arguments(x))
    x === ω && return h
    return log(x)
end

"""
    zero_equivalence(expr, assumptions)

Determine if `expr` is equivalent to zero on its domain using heuristic methods.

This function uses symbolic simplification to determine if an expression is zero.
Since zero equivalence of general expressions is undecidable, this function uses heuristics
and records the result as an assumption that must hold for the computed limit to be correct.

The function applies strong log-exp simplification and algebraic expansion before testing
for zero equivalence.

# Arguments

  - `expr`: The expression to test for zero equivalence
  - `assumptions`: A set to record assumptions made (updated in-place)

# Returns

`true` if the expression is determined to be zero, `false` otherwise.

# Side Effects

Adds an assumption about the zero-equivalence of `expr` to the `assumptions` set.
"""
function zero_equivalence(expr, assumptions)
    if isknownzero(expr)
        push!(assumptions, true)
        return true
    end
    result, condition = zero_equivalence_result(expr, assumptions)
    push!(assumptions, condition)
    return result
end

zero_equivalence_result(expr, assumptions) = zero_equivalence_result(expr)
function zero_equivalence_result(expr::BasicSymbolic, assumptions::LimitAssumptions)
    return get!(() -> zero_equivalence_result(expr), assumptions.zero_cache, expr)
end

function zero_equivalence_result(expr)
    res = isknownzero(simplify(strong_log_exp_simplify(expr), expand = true))
    return res, !res
end

"""
    limits_equal(left, right, assumptions)

Determine whether the one-sided limit values `left` and `right` are provably
equal, recording any zero-equivalence assumption in `assumptions`.

Finite values are compared by testing `left - right` for zero equivalence.
That test cannot be used when either value is infinite, because the
difference of two equal infinities is `NaN`: infinite values are equal only
when both are the same infinity.
"""
function limits_equal(left, right, assumptions)
    left_value = unwrap_const(SymbolicUtils.unwrap(left))
    right_value = unwrap_const(SymbolicUtils.unwrap(right))
    if (left_value isa Number && isinf(left_value)) ||
            (right_value isa Number && isinf(right_value))
        return left_value isa Number && right_value isa Number &&
            isequal(left_value, right_value)
    end
    return zero_equivalence(left - right, assumptions)
end
