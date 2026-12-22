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
# TermInterface <-> canonical form
# ---------------------------------------------------------------------------
function from_number(t)
    t isa Integer && return constS(Q(t))
    t isa Rational && return constS(Q(t))
    if t isa AbstractIrrational
        return t === ℯ ? mkexp(oneS()) : atomS(constatom(t))
    end
    if t isa AbstractFloat
        isfinite(t) || throw(GruntzError("non-finite number in expression"))
        return constS(Q(t))
    end
    t isa Complex && (
        iszero(imag(t)) ? (return from_number(real(t))) :
            throw(GruntzError("complex numbers are not supported here"))
    )
    return leafS(t)                    # symbolic wrapper types (e.g. Num) that are leaves
end

safe_iscall(t) = try
    iscall(t) === true
catch
    false
end

const NAMED_CONSTANTS = Dict{String, Any}(
    "pi" => π, "π" => π, "E" => ℯ, "ℯ" => ℯ, "exp(1)" => ℯ,   # SymEngine prints E as exp(1)
    "EulerGamma" => Base.MathConstants.eulergamma,
    "Catalan" => Base.MathConstants.catalan,
    "GoldenRatio" => Base.MathConstants.golden
)

# A leaf that is a callable constant (e.g. a symbolic number) is evaluated; a
# variable or parameter cannot be called with no arguments and stays an atom.
function leaf_value(t)
    t isa Function || return nothing
    return try
        v = t()
        v isa Real ? v : nothing
    catch
        nothing
    end
end

# Numeric leaves of symbolic packages that are not Julia numbers (e.g. SymEngine's
# `Basic` integers, rationals, floats and named constants such as `E`, `pi`, or
# SymbolicUtils' constants, which print like `2` or `(10//3)`) are recognised
# through their printed form, which is exact and package independent. Only the
# unambiguous names `π` and `ℯ` are taken as constants for leaves that are not
# `Number`s, where a name like `E` could be a variable. Returns a `Sum`, or
# `nothing` for a symbol.
function leaf_number(t)
    if t isa Function
        v = leaf_value(t)
        return v === nothing ? nothing : from_number(v)
    end
    t isa Symbol && return nothing      # an `Expr` variable
    complex_leaf(t) === nothing || throw(GruntzError("complex numbers are not supported here"))
    s = string(t)
    m = match(r"^\((.*)\)$", s)
    m === nothing || (s = m.captures[1])
    m = match(r"^(-?\d+)(?:/{1,2}(\d+))?$", s)
    if m !== nothing
        n = parse(BigInt, m.captures[1])
        d = m.captures[2] === nothing ? big(1) : parse(BigInt, m.captures[2])
        return constS(Q(n // d))
    end
    if occursin(r"^-?(\d+\.\d*|\.\d+|\d+)([eE][+-]?\d+)?$", s)
        return constS(rationalize(BigInt, parse(Float64, s)))
    end
    (t isa Number || s in ("π", "ℯ")) || return nothing
    return haskey(NAMED_CONSTANTS, s) ? from_number(NAMED_CONSTANTS[s]) : nothing
end

# Constants written as bare symbols in a Julia `Expr`, e.g. :(pi * x)
const EXPR_CONSTANTS = Dict{Symbol, Any}(:pi => π, :π => π, :ℯ => ℯ)

function from_term(t)::Sum
    if safe_iscall(t)
        args = arguments(t)
        if !isempty(args)
            length(args) == 1 && opname(op_or_name(t)) === :abs && has_rpow(args[1]) &&
                return abs_term(args[1])
            return apply_op(op_or_name(t), Sum[from_term(a) for a in args])
        end
    end
    t isa Union{Integer, Rational, AbstractFloat, AbstractIrrational, Complex} && return from_number(t)
    t isa Symbol && haskey(EXPR_CONSTANTS, t) && return from_number(EXPR_CONSTANTS[t])
    v = leaf_number(t)
    return v === nothing ? leafS(t) : v
end

opname(op) = op isa Symbol ? op : (op isa Function ? nameof(op)::Symbol : Symbol(string(op)))

# abs of a power of a real number is the power of its abs, for the principal value of a
# power of a negative number too: |b^e| = |b|^e for real e (|exp(e (log|b| + iπ))|). So
# abs(sqrt(x^2 - 1)) is sqrt(abs(x^2 - 1)), real where x^2 - 1 < 0, and
# abs((-n/(n + 1))^n) is abs(n/(n + 1))^n. The rewrite is made, through products and
# quotients, for the powers with a fractional or a nonconstant exponent (`has_rpow`).
function abs_term(t)
    has_rpow(t) || return mkabs(from_term(t))
    n, args = opname(op_or_name(t)), arguments(t)
    if n === :^
        return mkpow(abs_term(args[1]), from_term(args[2]))
    elseif n === :sqrt
        return powS(abs_term(args[1]), Q(1) // 2)
    elseif n === :cbrt
        return powS(abs_term(args[1]), Q(1) // 3)
    elseif n === :*
        return foldl(mulS, Sum[abs_term(a) for a in args]; init = oneS())
    elseif n === :/
        return mulS(abs_term(args[1]), powS(abs_term(args[2]), Q(-1)))
    elseif n === :- && length(args) == 1
        return abs_term(args[1])
    end
    return mkabs(from_term(t))
end
function has_rpow(t)
    safe_iscall(t) || return false
    args = arguments(t)
    isempty(args) && return false
    n = opname(op_or_name(t))
    n in (:sqrt, :cbrt) && length(args) == 1 && return true
    if n === :^ && length(args) == 2
        r = try
            ratconst(from_term(args[2]))
        catch err
            err isa GruntzError || rethrow(); nothing
        end
        return r === nothing || !isinteger(r) || has_rpow(args[1])
    end
    return (n === :* || (n === :/ && length(args) == 2) || (n === :- && length(args) == 1)) && any(has_rpow, args)
end

# The operation of a term; when the package gives none (`missing`, as SymEngine does for
# its `ceiling`), the function name it prints, e.g. :ceiling for `ceiling(y)`
function op_or_name(t)
    op = operation(t)
    ismissing(op) || return op
    m = match(r"^([A-Za-z_][A-Za-z_0-9]*)\(", string(t))
    return m === nothing ? op : Symbol(m.captures[1])
end

# a leaf: a variable, or a parameter, replaced by its value when one is given
function leafS(t)
    a = leafatom(t)
    v = get(CONTEXT[].subst, a.key, nothing)
    return v === nothing ? atomS(a) : v
end

# Functions rewritten in terms of others: f(u) = 1/RECIPROCALS[f](u) and
# f(u) = INVERSES[f](1/u) (Julia's definitions of asec, acsc, acot, ...).
const RECIPROCALS = Dict(
    :sec => :cos, :csc => :sin, :cot => :tan,
    :sech => :cosh, :csch => :sinh, :coth => :tanh
)
const INVERSES = Dict(
    :asec => :acos, :acsc => :asin, :acot => :atan,
    :asech => :acosh, :acsch => :asinh, :acoth => :atanh
)

function apply_op(op, a::Vector{Sum})
    n = op isa Symbol ? op : (op isa Function ? nameof(op)::Symbol : Symbol(string(op)))
    na = length(a)
    half = Q(1) // 2
    return if n === :identity && na == 1       # SymbolicUtils wraps constants such as π
        a[1]
    elseif n === :+
        foldl(addS, a; init = zeroS())
    elseif n === :-
        na == 1 ? negS(a[1]) : subS(a[1], foldl(addS, a[2:end]; init = zeroS()))
    elseif n === :*
        foldl(mulS, a; init = oneS())
    elseif n in (:/, ://) && na == 2                  # `//` from rational literals in an `Expr`
        mulS(a[1], powS(a[2], Q(-1)))
    elseif n === :inv && na == 1
        powS(a[1], Q(-1))
    elseif n === :^ && na == 2
        mkpow(a[1], a[2])
    elseif n === :sqrt && na == 1
        powS(a[1], half)
    elseif n === :cbrt && na == 1
        mkcbrt(a[1])
    elseif n === :exp && na == 1
        mkexp(a[1])
    elseif n === :log && na == 1
        mklog(a[1])
    elseif n === :log && na == 2
        mulS(mklog(a[2]), powS(mklog(a[1]), Q(-1)))
    elseif n === :atan && na == 1
        mkatan(a[1])
    elseif n === :erf && na == 1
        mkerf(a[1])
    elseif n === :erf && na == 2                      # erf(u, v) = erf(v) - erf(u)
        subS(mkerf(a[2]), mkerf(a[1]))
    elseif n === :erfc && na == 1                     # erfc(u) = 1 - erf(u)
        subS(oneS(), mkerf(a[1]))
    elseif n in (:min, :max) && na >= 1               # max(u, v) = (u + v + |u - v|)/2
        s = n === :max ? 1 : -1
        foldl((u, v) -> scaleS(addS(addS(u, v), scaleS(mkabs(subS(u, v)), Q(s))), half), a)
    elseif n === :lambertw && (na == 1 || (na == 2 && ratconst(a[2]) == 0))   # the principal branch
        mklambertw(a[1])
    elseif n === :gamma && na == 1
        mkgamma(a[1])
    elseif n === :gamma && na == 2                    # the upper incomplete gamma function
        mkuigamma(a[1], a[2])
    elseif n in (:digamma, :trigamma) && na == 1      # ψ = polygamma(0, ⋅), ψ' = polygamma(1, ⋅)
        mkpolygamma(n === :digamma ? 0 : 1, a[1])
    elseif n === :polygamma && na == 2 && (k = ratconst(a[1]); k !== nothing && isinteger(k) && k >= 0)
        mkpolygamma(Int(k), a[2])
    elseif n === :polygamma && na == 2 && hasleaf(a[1], CONTEXT[].x.key)   # an order in x
        atomS(funatom(:polygammav, Sum[a[2], a[1]]))
    elseif n === :factorial && na == 1                # factorial(u) = gamma(u + 1)
        mkgamma(addS(a[1], oneS()))
    elseif n in (:loggamma, :lgamma) && na == 1
        mklog(mkgamma(a[1]))
    elseif n in (:sinint, :erfi, :dawson) && na == 1
        mkodd(n, a[1])
    elseif n === :binomial && na == 2
        mkbinomial(a[1], a[2])
    elseif n in (:li0, :li1, :li2) && na == 1         # polylogarithms Li_0, Li_1, Li_2
        mkpolylog(n === :li0 ? 0 : n === :li1 ? 1 : 2, a[1])
    elseif n in (:polylog, :li) && na == 2 && ratconst(a[1]) in (0, 1, 2)
        mkpolylog(Int(ratconst(a[1])), a[2])
    elseif n === :clausen2 && na == 1
        mkclausen2(a[1])
    elseif n === :cosint && na == 1
        mkcosint(a[1])
    elseif n === :expinti && na == 1
        mkexpinti(a[1])
    elseif n === :besselk && na == 2
        mkbesselk(a[1], a[2])
    elseif n in (:zeta, :_zeta_num) && na == 1          # _zeta_num: SymJ's name for zeta
        mkzeta(a[1])
    elseif n in (:airyai, :airybi, :airyaiprime, :airybiprime) && na == 1
        mkairy(n, a[1])
    elseif n === :besseli && na == 2
        mkbesseli(a[1], a[2])
    elseif n === :besselj && na == 2
        mkbesselj(a[1], a[2])
    elseif n in (:besselj0, :besselj1) && na == 1
        mkbesselj(constS(Q(n === :besselj0 ? 0 : 1)), a[1])
    elseif n === :abs && na == 1
        mkabs(a[1])
    elseif n === :sign && na == 1
        mksign(a[1])
    elseif n === :floor && na == 1
        mkfloor(a[1])
    elseif n in (:ceil, :ceiling) && na == 1           # SymEngine prints ceil as ceiling
        mkceil(a[1])
    elseif n === :trunc && na == 1                    # trunc(u) = sign(u) floor(|u|)
        mktrunc(a[1])
    elseif n in (:mod, :rem) && na == 2               # mod(u, v) = u - v floor(u/v)
        ratconst(a[2]) == 0 && throw(GruntzError("$n(u, 0)", :undefined))
        q = mulS(a[1], powS(a[2], Q(-1)))
        subS(a[1], mulS(a[2], n === :mod ? mkfloor(q) : mktrunc(q)))   # rem: with trunc
    elseif n === :sin && na == 1
        mksin(a[1])
    elseif n === :cos && na == 1
        mkcos(a[1])
    elseif n === :tan && na == 1
        mulS(mksin(a[1]), powS(mkcos(a[1]), Q(-1)))
    elseif n in (:sinh, :cosh, :tanh) && na == 1
        p, m = mkexp(a[1]), mkexp(negS(a[1]))
        s = scaleS(subS(p, m), half)
        c = scaleS(addS(p, m), half)
        n === :sinh ? s : n === :cosh ? c : mulS(s, powS(c, Q(-1)))
    elseif haskey(RECIPROCALS, n) && na == 1
        powS(apply_op(RECIPROCALS[n], a), Q(-1))      # sec = 1/cos, coth = 1/tanh, ...
    elseif n === :asin && na == 1                     # asin(u) = atan(u / sqrt(1 - u^2))
        u = a[1]
        r = ratconst(u)
        r in (-1, 1) ? scaleS(atomS(PI_ATOM), r * half) :
            mkatan(mulS(u, powS(subS(oneS(), mulS(u, u)), -half)))
    elseif n === :acos && na == 1                     # acos(u) = π/2 - asin(u)
        subS(scaleS(atomS(PI_ATOM), half), apply_op(:asin, a))
    elseif n in (:asec, :acsc, :acot) && na == 1      # asec(u) = acos(1/u), ...
        apply_op(INVERSES[n], Sum[powS(a[1], Q(-1))])
    elseif n === :asinh && na == 1                    # log(u + sqrt(u^2 + 1))
        mklog(addS(a[1], powS(addS(mulS(a[1], a[1]), oneS()), half)))
    elseif n === :acosh && na == 1                    # log(u + sqrt(u^2 - 1))
        mklog(addS(a[1], powS(subS(mulS(a[1], a[1]), oneS()), half)))
    elseif n === :atanh && na == 1                    # log((1 + u)/(1 - u)) / 2
        scaleS(subS(mklog(addS(oneS(), a[1])), mklog(subS(oneS(), a[1]))), half)
    elseif n in (:asech, :acsch, :acoth) && na == 1   # asech(u) = acosh(1/u), ...
        apply_op(INVERSES[n], Sum[powS(a[1], Q(-1))])
    else
        throw(GruntzError("unsupported function/operator `$n` with $na argument(s)"))
    end
end
