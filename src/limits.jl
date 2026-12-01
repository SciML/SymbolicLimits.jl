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

function isknownzero(expr)
    value = unwrap_const(SymbolicUtils.unwrap(expr))
    return (value isa Number || value isa AbstractArray) && iszero(value)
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

# Throws

Among other errors, throws `ArgumentError` when a divisor, a log argument, or an infinite
limit depends on whether a floating point series coefficient that cancels to rounding level
is zero, and `OverflowError` when an exact series coefficient does not fit in an `Int128`.
"""
function limit_inf(expr, x::BasicSymbolic)
    assumptions = Set{Any}()
    limit = signed_limit_inf(expr, x, assumptions)[1]
    filter!(a -> !(a isa RoundingResidue), assumptions)
    return limit, assumptions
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
    value = narrow(expr)
    return value, sign(value)
end
function signed_limit_inf(expr::BasicSymbolic{T}, x::BasicSymbolic{T}, assumptions) where {T}
    Field = symtype(expr)
    @assert symtype(x) <: Field || Field <: symtype(x)
    expr === x && return (Inf, 1)
    isconstant(expr) && return signed_limit_inf(unwrap_const(expr), x, assumptions)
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
        # ex ∈ Ω && return rewrite(ex, ω, h, x) # ∈ uses symbolic equality which is iffy
        if any(x -> zero_equivalence(x - ex, assumptions), Ω)
            ex = rewrite(ex, ω_sym, h, x, assumptions)
            symtype(ex) === Field || return ex
            iscall(ex) || return ex
        end
        operation(ex)(f.(arguments(ex))...)
    end

    known_residues = residues_in(assumptions)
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
    value = unwrap_const(res[1])
    if exponent < 0 || value isa Number && isinf(value)
        check_residues(new_residues(assumptions, known_residues), leading_coefficient)
    end
    return res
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

# Series coefficients are computed exactly where the input allows it. Integer and rational
# constants become `Int128` rationals (`BigInt` ones stay `BigInt`), whose arithmetic does not
# round and throws on overflow. Unlike `Rational{BigInt}`, these combine with `Float64` to give
# `Float64`. `narrow` undoes the widening on returned values, and before a number enters a
# symbolic expression: SymbolicUtils' polynomial arithmetic fails on mixed integer types.
exact(c) = c
exact(c::Union{Integer, Rational}) = c // Int128(1)
narrow(c) = c
narrow(c::Int128) = typemin(Int) <= c <= typemax(Int) ? Int(c) : c
function narrow(c::Rational)
    num, den = narrow(numerator(c)), narrow(denominator(c))
    return isone(den) ? num : num // den
end
issymbolic(c) = unwrap_const(c) isa BasicSymbolic
lower(c) = narrow(unwrap_const(c))
# A symbolic operation whose parameters cancel leaves a constant `BasicSymbolic`
# wrapping an un-widened scalar; unwrap and widen those like any other scalar.
normalize_coeff(c) = issymbolic(c) ? c : exact(unwrap_const(c))
# Outputs are narrowed again; every arithmetic entry point re-widens its inputs.
finish_coeff(c) = issymbolic(c) ? c : narrow(unwrap_const(c))

function mul(a, b)
    a, b = normalize_coeff(a), normalize_coeff(b)
    return finish_coeff(issymbolic(a) || issymbolic(b) ? lower(a) * lower(b) : a * b)
end
function divide(a, b)
    a, b = normalize_coeff(a), normalize_coeff(b)
    if issymbolic(a) || issymbolic(b)
        return finish_coeff(lower(a) / lower(b))
    end
    return finish_coeff(a isa Integer && b isa Integer ? exact(a) // b : a / b)
end
divide(a::Integer, b::Integer) = narrow(exact(a) // b)

function exact_power(c, n)
    n == 0 && return 1
    value = unwrap_const(c)
    return value isa Number && isone(value) ? value : exact(value)^n
end

# A floating point sum that cancels to the level of rounding error may or may not be zero.
# Keeping it as a nonzero coefficient is harmless for a value close to zero, but not when it is
# divided by, is the argument of a log, or makes the limit infinite. Such sums are recorded in
# `assumptions` so that those uses can throw; `limit_inf` removes the records again.
mutable struct RoundingResidue
    value::Any
    scale::Any
end

# Near rounding noise: far above one rounding step, far below `sqrt(eps)`.
residue_tol(value) = 256 * eps(typeof(value))

residues_in(assumptions) = Any[a for a in assumptions if a isa RoundingResidue]
new_residues(assumptions, known) = Any[r for r in residues_in(assumptions) if !(r in known)]

function check_residues(residues, governing)
    isempty(residues) && return nothing
    value = unwrap_const(governing)
    if value isa Number
        # Only the coefficient that governs the decision can throw: a residue
        # absorbed into a much larger governing coefficient cannot change it.
        any(r -> abs(value) <= residue_tol(r.value) * r.scale, residues) || return nothing
    end
    residue = first(residues).value
    throw(
        ArgumentError(
            "Cannot determine whether the floating point series coefficient $residue is zero, \
            and the limit depends on it. Use exact numbers (integers or rationals) instead."
        )
    )
end

"""
    without_residues(f, assumptions)

Return `f()`, requiring that no coefficient it computes may be nothing but rounding error.

# Arguments

  - `f`: A function of no arguments that computes a divisor or the argument of a log.
  - `assumptions`: The set in which `sum_coefficients` records such coefficients.

# Returns

The value of `f()`.

# Throws

Throws `ArgumentError` when `f` computes such a coefficient.
"""
function without_residues(f, assumptions)
    known = residues_in(assumptions)
    result = f()
    governing = result isa Tuple ? last(result) : result
    check_residues(new_residues(assumptions, known), governing)
    return result
end

"""
    sum_coefficients(terms, Field, assumptions)

Sum the series coefficients in `terms`, returning `zero(Field)` if there are none.

# Arguments

  - `terms`: A collection of scalar or symbolic coefficients.
  - `Field`: The type that determines the zero returned for an empty sum.
  - `assumptions`: A set to record floating point sums that may only be rounding error.

# Returns

The sum of `terms`.
"""
function sum_coefficients(terms, Field, assumptions)
    nonzero = Any[normalize_coeff(t) for t in terms if !isknownzero(t)]
    isempty(nonzero) && return zero(Field)
    total = if any(issymbolic, nonzero)
        finish_coeff(sum(lower, nonzero))
    else
        finish_coeff(sum(nonzero))
    end
    value = unwrap_const(total)
    if value isa AbstractFloat && isfinite(value) && !iszero(value)
        scale = sum(t -> t isa Number ? abs(t) : zero(value), unwrap_const.(nonzero))
        abs(value) > residue_tol(value) * scale ||
            push!(assumptions, RoundingResidue(value, scale))
    end
    return total
end

"""
    series_composition_term(a, r, Field, assumptions; kmax = length(r))

Return the coefficient of `ω^n` in `sum(a(k) * s^k for k in 0:kmax)`, where
`s = r[1]*ω + r[2]*ω^2 + ... + r[n]*ω^n` and `n = length(r)`.

# Arguments

  - `a`: A function returning the `k`th coefficient of the outer power series.
  - `r`: The coefficients of `ω^1` through `ω^n` of the inner series `s`.
  - `Field`: The type that determines the zero returned for an empty sum.
  - `assumptions`: Passed to `sum_coefficients`.
  - `kmax`: The degree of the outer series.

# Returns

The coefficient of `ω^n`.
"""
function series_composition_term(a, r, Field, assumptions; kmax = length(r))
    n = length(r)
    n == 0 && return a(0)
    support = findall(!isknownzero, r)
    isempty(support) && return zero(Field)
    # `power[m]` is the coefficient of ω^m in s^k. Every product that contributes to it must
    # be included: it is not just `r[m ÷ k]^k`.
    power = r
    terms = Any[]
    for k in 1:min(n ÷ first(support), kmax) # higher powers of s start above ω^n
        if k > 1
            products = [Any[] for _ in 1:n]
            for j in findall(!isknownzero, power), l in support
                j + l <= n && push!(products[j + l], mul(power[j], r[l]))
            end
            power = [sum_coefficients(terms_m, Field, assumptions) for terms_m in products]
        end
        isknownzero(power[n]) || push!(terms, mul(a(k), power[n]))
    end
    return sum_coefficients(terms, Field, assumptions)
end

# The exponent `k` if `expr` is `c*ω^k` with `c` free of `ω`, otherwise `nothing`
function monomial_exponent(expr, ω)
    value = unwrap_const(expr)
    value isa BasicSymbolic || return 0
    issym(value) && return Int(value.name == ω.name)
    iscall(value) || return 0
    op = operation(value)
    args = arguments(value)
    if op === (^) && unwrap_const(args[2]) isa Integer
        n = unwrap_const(args[2])
        typemin(Int) <= n <= typemax(Int) || return nothing
        k = monomial_exponent(args[1], ω)
        k === nothing && return nothing
        product = widemul(k, Int(n))
        return typemin(Int) <= product <= typemax(Int) ? Int(product) : nothing
    end
    exponents = [monomial_exponent(arg, ω) for arg in args]
    any(isnothing, exponents) && return nothing
    op === (*) && return sum(exponents)
    op === (/) && return exponents[1] - exponents[2]
    op === (+) && return allequal(exponents) ? first(exponents) : nothing
    return op in (exp, log) && all(iszero, exponents) ? 0 : nothing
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
        h, i::Int, assumptions
    ) where {T}
    Field = symtype(expr)
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))

    # `c*ω^k` has no coefficient but the `k`th. Answering that here matters: `log`, `exp`,
    # powers and quotients ask for every coefficient up to `i`, and working out each zero by
    # recursion slows the search for a leading term by a further factor of `i`.
    monomial = monomial_exponent(expr, ω)
    monomial === nothing || i == monomial || return zero(Field)

    if isconstant(expr)
        return get_series_term(unwrap_const(expr), ω, h, i, assumptions)
    elseif issym(expr)
        if expr.name == ω.name
            i == 1 ? one(Field) : zero(Field)
        else
            i == 0 ? expr : zero(Field)
        end
    elseif isterm(expr)
        op = operation(expr)
        if op == log
            i < 0 && return zero(Field)
            arg = only(arguments(expr))
            exponent, t0 = without_residues(assumptions) do
                e = get_leading_exponent(arg, ω, h, assumptions)
                e, get_series_term(arg, ω, h, e, assumptions)
            end
            if i == 0
                unwrap_const(_log(t0) + h * exponent) # _log(t0 * ω^exponent), but get the cancelation right.
            else
                # log(t0 * ω^exponent * (1 + s)) has the nonconstant part sum -(-s)^k/k
                r = [
                    divide(get_series_term(arg, ω, h, exponent + m, assumptions), t0)
                        for m in 1:i
                ]
                series_composition_term(
                    k -> (isodd(k) ? 1 : -1) // k, r, Field, assumptions
                )
            end
        elseif op == exp
            i < 0 && return zero(Field)
            arg = only(arguments(expr))
            exponent = get_leading_exponent(arg, ω, h, assumptions)
            exponent == 0 || @assert exponent > 0 # from the theory.
            # e^c0 * sum s^k/k!, where s is the nonconstant part of arg
            r = [
                m >= exponent ? get_series_term(arg, ω, h, m, assumptions) : zero(Field)
                    for m in 1:i
            ]
            # this factorial could overflow... oh well. It'll error if it does.
            sm = series_composition_term(
                k -> k == 0 ? one(Field) : 1 // factorial(Int128(k)), r, Field, assumptions
            )
            exponent == 0 || return sm
            c0 = get_series_term(arg, ω, h, 0, assumptions)
            mul(sm, exp(lower(c0)))
        elseif op == ^
            args = arguments(expr)
            @assert length(args) == 2
            base, exponent = args
            exponent = unwrap_const(exponent)
            if exponent isa Real && isinteger(exponent) && exponent > 0
                p = Int(exponent)
                e = get_leading_exponent(base, ω, h, assumptions)
                # base = ω^e * (c0 + s), so this is the ω^n coefficient of (c0 + s)^p
                n = i - p * e
                n < 0 && return zero(Field) # includes e == Inf, where base is zero
                c0 = get_series_term(base, ω, h, e, assumptions)
                r = [get_series_term(base, ω, h, e + m, assumptions) for m in 1:n]
                series_composition_term(
                    # both `Int128`: on Julia 1.10 mixed argument types give a `Float64`
                    k -> mul(narrow(binomial(Int128(p), Int128(k))), exact_power(c0, p - k)),
                    r, Field, assumptions;
                    kmax = p
                )
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isadd(expr)
        sum_coefficients(
            Any[get_series_term(arg, ω, h, i, assumptions) for arg in arguments(expr)],
            Field, assumptions
        )
    elseif ismul(expr)
        arg1, arg_rest = Iterators.peel(arguments(expr))
        arg2 = prod(arg_rest)
        exponent1 = get_leading_exponent(arg1, ω, h, assumptions)
        exponent2 = get_leading_exponent(arg2, ω, h, assumptions)
        orders = exponent1:(i - exponent2)
        # a factor that is a single term contributes at one order only
        k1, k2 = monomial_exponent(arg1, ω), monomial_exponent(arg2, ω)
        single = k1 !== nothing ? k1 : k2 !== nothing ? i - k2 : nothing
        if single !== nothing && !isempty(orders)
            orders = filter(==(single), orders)
        end
        terms = Any[]
        for j in orders
            t1 = get_series_term(arg1, ω, h, j, assumptions)
            t2 = get_series_term(arg2, ω, h, i - j, assumptions)
            push!(terms, mul(t1, t2))
        end
        sum_coefficients(terms, Field, assumptions)
    elseif isdiv(expr)
        args = arguments(expr)
        @assert length(args) == 2
        num, den = args
        num_exponent = get_leading_exponent(num, ω, h, assumptions)
        den_exponent, den_leading_term = without_residues(assumptions) do
            e = get_leading_exponent(den, ω, h, assumptions)
            e, get_series_term(den, ω, h, e, assumptions)
        end
        @assert !zero_equivalence(den_leading_term, assumptions)
        order = i + den_exponent - num_exponent # of the highest term needed from 1/den
        order < 0 && return zero(Field)
        if monomial_exponent(den, ω) !== nothing # dividing by a single term only shifts
            term = get_series_term(num, ω, h, i + den_exponent, assumptions)
            return divide(isknownzero(term) ? zero(Field) : term, den_leading_term)
        end
        # den = den_leading_term * ω^den_exponent * (1 + s) and 1/(1 + s) = sum (-s)^k
        r = [
            divide(
                get_series_term(den, ω, h, den_exponent + m, assumptions),
                den_leading_term
            ) for m in 1:order
        ]
        terms = Any[]
        for j in num_exponent:(i + den_exponent)
            t_num = get_series_term(num, ω, h, j, assumptions)
            isknownzero(t_num) && continue
            inverse = series_composition_term(
                k -> iseven(k) ? 1 : -1, r[1:(i + den_exponent - j)], Field, assumptions
            )
            push!(terms, mul(inverse, t_num))
        end
        divide(sum_coefficients(terms, Field, assumptions), den_leading_term)
    else
        error("Unknown Expr type")
    end
end
function get_series_term(
        expr::Field, ω::BasicSymbolic{T}, h, i::Int, assumptions
    ) where {Field, T}
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))
    return i == 0 ? exact(expr) : zero(Field)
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
            exponent, lt = without_residues(assumptions) do
                e = get_leading_exponent(arg, ω, h, assumptions)
                e, get_series_term(arg, ω, h, e, assumptions)
            end
            # ω^0 coeff of log is log(lt)+h*exponent; nonzero unless lt≈1 and exponent==0
            known = residues_in(assumptions)
            lt_minus_one = sum_coefficients(Any[lt, -one(Field)], Field, assumptions)
            check_residues(new_residues(assumptions, known), lt_minus_one)
            if !zero_equivalence(lt_minus_one, assumptions) || !iszero(exponent)
                0
            else
                for i in 1:1000
                    if !zero_equivalence(get_series_term(expr, ω, h, i, assumptions), assumptions)
                        return i
                    end
                end
                error("This is likely due to known zero_equivalence bugs")
            end
        elseif op == exp
            0
        elseif op == ^
            args = arguments(expr)
            @assert length(args) == 2
            base, exponent = args
            exponent = unwrap_const(exponent)
            if exponent isa Real && isinteger(exponent) && exponent > 0
                exponent * get_leading_exponent(base, ω, h, assumptions)
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isadd(expr)
        arg_exponents = Any[get_leading_exponent(arg, ω, h, assumptions) for arg in arguments(expr)]
        all(e -> e === Inf, arg_exponents) && return Inf
        exponent = minimum(Int(e) for e in arg_exponents if e !== Inf)
        for i in exponent:typemax(Int)
            sm = sum_coefficients(
                Any[get_series_term(arg, ω, h, i, assumptions) for arg in arguments(expr)],
                Field, assumptions
            )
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
        num_exponent = get_leading_exponent(num, ω, h, assumptions)
        # The divisor's leading coefficient itself is checked in `get_series_term`.
        den_exponent = get_leading_exponent(den, ω, h, assumptions)
        num_exponent - den_exponent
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

# `simplify` multiplies machine integers together, which wrap around silently: it reports e.g.
# `(2x)^64` as zero. A "zero" verdict is therefore overturned for expressions that are certainly
# not identically zero. Evaluate `expr` exactly at a sample point, or return `nothing` if that
# is not possible. This is done here because other number types inside SymbolicUtils'
# polynomial arithmetic break it for some versions.
function exact_sample(expr, point)
    value = unwrap_const(expr)
    value isa Union{Integer, Rational} && return big(value) // 1
    value isa BasicSymbolic || return nothing
    issym(value) && return get!(() -> big(1000003) // (999983 + 2length(point)), point, value)
    iscall(value) || return nothing
    op = operation(value)
    args = arguments(value)
    if op === (^)
        base = exact_sample(args[1], point)
        n = unwrap_const(args[2])
        base === nothing && return nothing
        return n isa Integer && !(iszero(base) && n < 0) ? base^n : nothing
    end
    values = map(arg -> exact_sample(arg, point), args)
    any(isnothing, values) && return nothing
    op === (+) && return sum(values)
    op === (*) && return prod(values)
    op === (/) && return iszero(values[2]) ? nothing : values[1] / values[2]
    # `rewrite` leaves factors of `exp(0)` behind
    return op === exp && iszero(only(values)) ? big(1) // 1 : nothing
end

# Whether `expr` is certainly not identically zero
function surely_nonzero(expr)
    sample = exact_sample(expr, Dict{Any, Rational{BigInt}}())
    sample === nothing || return !iszero(sample)
    value = unwrap_const(expr)
    value isa BasicSymbolic && iscall(value) || return false
    op = operation(value)
    args = arguments(value)
    op === exp && return true
    op === (*) && return all(surely_nonzero, args)
    (op === (/) || op === (^)) && return surely_nonzero(first(args))
    op === log || return false
    inner = exact_sample(only(args), Dict{Any, Rational{BigInt}}())
    return inner !== nothing && !isone(inner)
end

is_small_float(value::Number) = value isa Union{Float16, Float32} ||
    value isa Complex && (is_small_float(real(value)) || is_small_float(imag(value)))
is_small_float(value) = false

function has_small_float(expr::BasicSymbolic)
    value = unwrap_const(expr)
    value isa BasicSymbolic || return is_small_float(value)
    issym(value) && return false
    return iscall(value) && any(has_small_float, arguments(value))
end
has_small_float(expr) = is_small_float(expr)

# With `Float16`/`Float32` constants, `simplify` can throw in the polynomial gcd
# of `simplify_fractions` (SymbolicUtils 4.0.0). A fraction is zero exactly when
# its numerator is, so flattening and expanding the numerator decides without it.
function zero_by_flattening(expr)
    simplified = simplify(expr; expand = true, simplify_fractions = false)
    isknownzero(simplified) && return true
    simplified isa BasicSymbolic || return false
    flattened = SymbolicUtils.flatten_fractions(simplified)
    if isdiv(flattened)
        num, den = arguments(flattened)
        isknownzero(SymbolicUtils.expand(den)) && return nothing
        return isknownzero(SymbolicUtils.expand(num))
    end
    return isknownzero(SymbolicUtils.expand(flattened))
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
    simplified_expr = strong_log_exp_simplify(expr)
    flattened = has_small_float(simplified_expr) ? zero_by_flattening(simplified_expr) :
        nothing
    res = (
        flattened === nothing ?
            isknownzero(simplify(simplified_expr, expand = true)) : flattened
    ) && !surely_nonzero(expr)
    if !res
        value = unwrap_const(expr)
        # `log(arg)` is zero exactly when `arg - 1` is; testing that form lets
        # expansion cancel inside the argument, under the same nonzero guard.
        if value isa BasicSymbolic && iscall(value) && operation(value) == log
            res = zero_equivalence(only(arguments(value)) - 1, assumptions)
        end
    end
    push!(assumptions, res ? isknownzero(expr) : !isknownzero(expr))
    return res
end
