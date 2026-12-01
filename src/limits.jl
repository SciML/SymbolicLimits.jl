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
"""
function limit_inf(expr, x::BasicSymbolic)
    assumptions = Set{Any}()
    limit = signed_limit_inf(expr, x, assumptions)[1]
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
    return expr, sign(expr)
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

"""
    symbols_in(expr, acc)

Collect the names of the symbols occurring in `expr` into `acc`.

# Arguments

  - `expr`: The expression to inspect.
  - `acc`: The set of symbol names accumulated so far.

# Returns

The set `acc` with the symbol names in `expr` added.
"""
function symbols_in(expr, acc = Set{Symbol}())
    expr isa BasicSymbolic || return acc
    if issym(expr)
        push!(acc, expr.name)
    elseif iscall(expr)
        for arg in arguments(expr)
            symbols_in(arg, acc)
        end
    end
    return acc
end

"""
    h_multiple(expr, h)

Return the real number `q` with `expr == q * h` when simplification proves one, else `nothing`.

# Arguments

  - `expr`: The expression to test.
  - `h`: The expression whose multiples are recognized.

# Returns

The real multiplier `q`, or `nothing` when no real multiplier is found.
"""
function h_multiple(expr, h)
    unwrap_const(h) isa Number && return nothing
    isknownzero(h) && return nothing
    ratio = unwrap_const(simplify(strong_log_exp_simplify(expr / h), expand = true))
    return ratio isa Real ? ratio : nothing
end

"""
    plain_h_coefficient(coeff, h)

Return the real coefficient `k` of the term `k * h` in the series coefficient `coeff`.

The ω⁰ coefficient of a `log` is `log(t0) + e * h`, so a coefficient can contain a multiple
of `h`. This function only recognizes multiples that are explicit in the arithmetic of
`coeff` (sums and numeric multiples); anything that could hide a multiple of `h`, such as a
`log` or `exp` of an expression involving the symbols of `h`, gives `nothing`.

# Arguments

  - `coeff`: A series coefficient, which does not contain `ω`.
  - `h`: The argument of the distinguished exponential `ω = exp(h)`.

# Returns

The real coefficient `k`, or `nothing` when it cannot be determined.
"""
function plain_h_coefficient(coeff, h)
    value = unwrap_const(coeff)
    value isa Number && return 0
    value isa BasicSymbolic || return nothing
    isknownzero(value) && return 0
    multiple = h_multiple(value, h)
    multiple !== nothing && return multiple
    h_symbols = symbols_in(h)
    if isadd(value)
        total = 0
        for arg in arguments(value)
            k = plain_h_coefficient(arg, h)
            k === nothing && return nothing
            total += k
        end
        return total
    elseif ismul(value)
        numeric = 1
        symbolic_factors = Any[]
        for arg in arguments(value)
            factor = unwrap_const(arg)
            if factor isa Number
                numeric *= factor
            else
                push!(symbolic_factors, arg)
            end
        end
        isempty(symbolic_factors) && return 0
        if length(symbolic_factors) == 1
            k = plain_h_coefficient(only(symbolic_factors), h)
            return k === nothing ? nothing : numeric * k
        end
        for factor in symbolic_factors
            k = plain_h_coefficient(factor, h)
            (k === nothing || !iszero(k)) && return nothing
        end
        return 0
    elseif isdiv(value)
        num, den = arguments(value)
        divisor = unwrap_const(den)
        divisor isa Number || return nothing
        k = plain_h_coefficient(num, h)
        return k === nothing ? nothing : k / divisor
    elseif issym(value)
        return value.name in h_symbols ? nothing : 0
    elseif iscall(value)
        return isempty(intersect(symbols_in(value), h_symbols)) ? 0 : nothing
    else
        return nothing
    end
end

"""
    leading_exponent_lower_bound(expr, ω, h, assumptions)

Return a lower bound on the leading exponent of `expr` in powers of `ω`.

Unlike [`get_leading_exponent`](@ref), this never searches upward through the coefficients
of a sum: the bound for a sum is the minimum bound of its terms, since cancellation can
only raise the leading exponent.

# Arguments

  - `expr`: The expression to analyze.
  - `ω`: A symbol representing the distinguished exponential `exp(h)`.
  - `h`: The argument of the distinguished exponential.
  - `assumptions`: A set to track assumptions made during computation.

# Returns

A number no larger than the leading exponent of `expr`.
"""
function leading_exponent_lower_bound(expr, ω, h, assumptions)
    expr isa BasicSymbolic || return get_leading_exponent(expr, ω, h, assumptions)
    if isadd(expr)
        return minimum(
            arg -> leading_exponent_lower_bound(arg, ω, h, assumptions),
            arguments(expr)
        )
    elseif ismul(expr)
        return sum(
            arg -> leading_exponent_lower_bound(arg, ω, h, assumptions),
            arguments(expr)
        )
    elseif isterm(expr) && operation(expr) == log
        return 0
    else
        return get_leading_exponent(expr, ω, h, assumptions)
    end
end

"""
    series_has_no_negative_terms(expr, ω, h, assumptions)

Check whether the series expansion of `expr` in powers of `ω` has no negative powers.

# Arguments

  - `expr`: The expression to analyze.
  - `ω`: A symbol representing the distinguished exponential `exp(h)`.
  - `h`: The argument of the distinguished exponential.
  - `assumptions`: A set to track assumptions made during computation.

# Returns

`true` when every coefficient of a negative power of `ω` is zero.
"""
function series_has_no_negative_terms(expr, ω, h, assumptions)
    bound = leading_exponent_lower_bound(expr, ω, h, assumptions)
    bound >= 0 && return true
    return all(
        i -> zero_equivalence(get_series_term(expr, ω, h, i, assumptions), assumptions),
        Int(bound):-1
    )
end

"""
    exp_series_shift(arg, ω, h, assumptions)

Split the ω⁰ coefficient of `arg` as `k * h + rest` for an integer `k`, when possible.

Then `exp(arg) = ω^k * exp(rest) * exp(arg - c₀)`, where `c₀` is that coefficient, so the
series of `exp(arg)` starts at the power `ω^k` instead of putting `exp(k * h) = ω^k` into
a coefficient, where it would not be in a lower comparability class than `ω`.

# Arguments

  - `arg`: The argument of an `exp` whose series is being computed.
  - `ω`: A symbol representing the distinguished exponential `exp(h)`.
  - `h`: The argument of the distinguished exponential.
  - `assumptions`: A set to track assumptions made during computation.

# Returns

The pair `(k, rest)`, or `nothing` when no integer split can be determined.
"""
function exp_series_shift(arg, ω, h, assumptions)
    h === nothing && return nothing
    coeff0 = get_series_term(arg, ω, h, 0, assumptions)
    k = plain_h_coefficient(coeff0, h)
    (k === nothing || !(k isa Real) || !isinteger(k)) && return nothing
    shift = Int(k)
    rest = unwrap_const(coeff0 - shift * h)
    return shift, rest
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
            arg = only(arguments(expr))
            if series_has_no_negative_terms(arg, ω, h, assumptions)
                shift = exp_series_shift(arg, ω, h, assumptions)
                if shift !== nothing
                    k, rest = shift
                    j = i - k
                    j < 0 && return zero(Field)
                    # ω^k * e^rest * sum (arg - c0)^m / m!, where arg - c0 has
                    # no ω^0 term, so its powers use the terms of arg from ω^1 on.
                    sm = j == 0 ? one(Field) : zero(Field)
                    for m in 1:j
                        term = j ÷ m
                        if term * m == j # integral
                            sm += get_series_term(arg, ω, h, term, assumptions)^m /
                                factorial(m)
                        end
                    end
                    return unwrap_const(sm * exp(rest))
                end
            end
            i < 0 && return zero(Field)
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
                t = i ÷ exponent
                if t * exponent == i # integral
                    get_series_term(base, ω, h, t, assumptions)^exponent
                else
                    zero(Field)
                end
            else
                error("Not implemented: POW with noninteger exponent $exponent. Transform to log/exp.")
            end
        else
            error("Not implemented: $op")
        end
    elseif isadd(expr)
        sum(get_series_term(arg, ω, h, i, assumptions) for arg in arguments(expr))
    elseif ismul(expr)
        arg1, arg_rest = Iterators.peel(arguments(expr))
        arg2 = prod(arg_rest)
        exponent1 = get_leading_exponent(arg1, ω, h, assumptions)
        exponent2 = get_leading_exponent(arg2, ω, h, assumptions)
        sm = zero(Field)
        for j in exponent1:(i - exponent2)
            t1 = get_series_term(arg1, ω, h, j, assumptions)
            t2 = get_series_term(arg2, ω, h, i - j, assumptions)
            sm += t1 * t2
        end
        sm
    elseif isdiv(expr)
        args = arguments(expr)
        @assert length(args) == 2
        num, den = args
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
        expr::Field, ω::BasicSymbolic{T}, h, i::Int, assumptions
    ) where {Field, T}
    @assert symtype(ω) <: Field || Field <: symtype(ω)
    issym(ω) ||
        throw(ArgumentError("Must expand with respect to a symbol. Got $ω"))
    return i == 0 ? expr : zero(Field)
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
            arg = only(arguments(expr))
            if series_has_no_negative_terms(arg, ω, h, assumptions)
                shift = exp_series_shift(arg, ω, h, assumptions)
                shift === nothing ? 0 : first(shift)
            else
                0
            end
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
        exponent = minimum(
            get_leading_exponent(arg, ω, h, assumptions)
                for arg in arguments(expr)
        )
        for i in exponent:typemax(Int)
            sm = sum(get_series_term(arg, ω, h, i, assumptions) for arg in arguments(expr))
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
    res = isknownzero(simplify(strong_log_exp_simplify(expr), expand = true))
    push!(assumptions, res ? isknownzero(expr) : !isknownzero(expr))
    return res
end
