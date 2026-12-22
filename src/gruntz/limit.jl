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
# Public API
# ---------------------------------------------------------------------------
function lim_equal(a, b)
    (a isa Infinity && b isa Infinity) && return signof(a) == signof(b)
    # the same value written differently: -1/(c² - s²) and 1/(s² - c²) (SymPy #6364)
    (a isa Sum && b isa Sum) && return skey(a) == skey(b) || zerostate(subS(a, b)) === true
    return false
end

# the values of `signs`, as relations to 0
const SIGN_RELS = Dict(
    :positive => :>, :negative => :<, :nonnegative => :>=,
    :nonpositive => :<=, :zero => :(==), :nonzero => :!=
)

# The context and substitutions given by `signs`: pairs `c => s`, `c` a parameter or
# an expression in parameters and `s` a key of `SIGN_RELS`. A zero is solved for a
# parameter and substituted.
function signs_context(signs, x::Atom)
    ctx, sub = Cond[], Dict{String, Sum}()
    zs = Sum[]
    for (p, sg) in signs
        haskey(SIGN_RELS, sg) || throw(
            ArgumentError(
                "the sign of `$p` must be one of " *
                    join(repr.(sort!(collect(keys(SIGN_RELS)))), ", ") * "; got $(repr(sg))"
            )
        )
        c = from_term(p)
        ratconst(c) === nothing || throw(ArgumentError("`$p` has no parameter"))
        sg === :zero ? push!(zs, c) : push!(ctx, normcond(c, SIGN_RELS[sg]))
    end
    with_context(Cond[], sub, false, x) do
        for c in zs
            sol, nz = solve_zero_cond(substS(c, sub))
            sol === nothing && throw(ArgumentError("cannot solve `$(skey(c)) = 0` for a parameter"))
            add_subst!(sub, sol)
            nz === nothing || push!(ctx, normcond(nz, :!=))
        end
        ctx = subst_ctx(ctx, sub)
    end
    ctx === nothing && throw(ArgumentError("the signs given are contradictory"))
    return ctx, sub
end

# +1 / -1 for +/-infinity (Julia floats or a symbolic package's infinity), else 0
function infdir(x0)
    x0 isa AbstractFloat && return isinf(x0) ? (x0 > 0 ? 1 : -1) : 0
    x0 isa Number || return 0
    s = string(x0)
    return s in ("Inf", "+Inf", "inf", "oo", "+oo", "Infinity") ? 1 :
        s in ("-Inf", "-inf", "-oo", "-Infinity") ? -1 : 0
end

function _limit(e::Sum, xa::Atom, x0, dir::Symbol)
    xS = atomS(xa)
    inf = infdir(x0)
    if inf != 0
        return inf > 0 ? limit_pos(subs_atoms(e, _ -> nothing), xa) :   # rebuild: see DEFER_DOMAIN
            limit_pos(subs_atoms(e, a -> a == xa ? negS(xS) : nothing), xa)
    end
    p = from_term(x0)
    hasleaf(p, xa.key) && throw(GruntzError("the limit point must not contain the variable"))
    inv_x = powS(xS, Q(-1))
    side(sg) = limit_pos(subs_atoms(e, a -> a == xa ? addS(p, scaleS(inv_x, Q(sg))) : nothing), xa)
    return if dir === :+
        side(1)
    elseif dir === :-
        side(-1)
    elseif dir === :both
        l, r = side(1), side(-1)
        lim_equal(l, r) || throw(GruntzError("one-sided limits differ", :nolimit))
        # After proving equality, opposite symbolic residuals may cancel
        # in the average and reveal the common rational value.
        if l isa Sum && r isa Sum && skey(l) != skey(r)
            total = ratconst(addS(l, r))
            total === nothing || return constS(total / 2)
        end
        l
    else
        throw(GruntzError("dir must be :+, :- or :both"))
    end
end

"""
    gruntz_limit(f, x, x0 = Inf; dir = :+, build = nothing, lift = nothing, signs = ())

Compute ``\\lim_{x \\to x_0} f(x)`` with Gruntz's algorithm.

* `f`: a symbolic expression implementing TermInterface's `iscall`, `operation` and
  `arguments` (e.g. a SymEngine `Basic` or a Julia `Expr`).
* `x`: the variable, the same object that appears in `f` (a `Basic` symbol, or a
  `Symbol` for an `Expr`).
* `x0`: `Inf`, `-Inf`, or a finite point: a number or an expression not containing `x`.
* `dir`: `:+` (from the right, the default), `:-` (from the left) or `:both` (both
  one-sided limits must agree). Only used for finite `x0`.
* `build`: `build(op, args...)` constructs a compound result term. When `x` is a
  `Symbol` (`Expr` input) the default is `Expr(:call, nameof(op), args...)`, giving an
  unevaluated `Expr`; otherwise it calls `op(args...)`, which is right for types like
  SymEngine's `Basic`.
* `lift`: converts plain Julia numbers (and `π`) in the result to the symbolic number
  type. The default uses the constructor of `typeof(f)` when that is a non-`Real`
  `Number` (as with `Basic`); otherwise numbers are left as they are.
* `signs`: signs of parameters, or of expressions in them,
  as pairs `c => s` with `s` one of `:positive`, `:negative`, `:nonnegative`,
  `:nonpositive`, `:zero` or `:nonzero` (e.g. `Dict(a => :positive)` or
  `Dict(a - 2 => :negative)`). `c` is written like `f`: a `Symbol` or `Expr` for an `Expr`,
  a term of the same package otherwise. Consequences are used (`a > 2` from `a - 2 > 0`).
  A zero is solved for a parameter, which is substituted. Without them, a parameter is a real number
  of unknown sign. When the limit depends on a sign that is not decided, a `GruntzError`
  names the constant (see [`gruntz_cases`](@ref)). A constant that may or may not be zero is
  taken to be nonzero, so answers are generic (`a/b` for `b != 0`).

Returns `Inf`, `-Inf`, an `Int`/`Rational` for rational limits, or otherwise a term
assembled with `build`. Throws [`GruntzError`](@ref) when the limit does not exist or
cannot be computed.

# Examples

```jldoctest
julia> using SymbolicLimits.Gruntz: gruntz_limit

julia> gruntz_limit(:(sin(x)/x), :x, 0)
1

julia> gruntz_limit(:(1/x), :x, 0; dir = :-)
-Inf

julia> gruntz_limit(:((1 + a/x)^x), :x)
:(exp(a))

julia> gruntz_limit(:(atan(x)), :x)
:(1//2 * π)
```
"""
function gruntz_limit(
        f, x, x0 = Inf; dir::Symbol = :+, build = nothing, lift = nothing,
        signs = ()
    )
    xa = leafatom(x)
    ctx, sub = signs_context(signs, xa)
    bd = Builder(
        build === nothing ? auto_build(f, x) : build,
        lift === nothing ? auto_lift(f, x) : lift, input_ops(f)
    )
    L = with_context(ctx, sub, false, xa) do
        try
            limit_value(f, xa, x0, dir)
        catch err
            err isa NeedSign || rethrow()
            c = show_condition(bd, split_target(err.c), :>)
            throw(
                GruntzError(
                    "the limit depends on the sign of `$(difference(c))`, which " *
                        "cannot be decided: give it with `signs`, or use `gruntz_cases`", :sign
                )
            )
        end
    end
    return user_value(bd, L)
end

# lhs - rhs of a condition, as a string
function difference(c)
    c.rhs isa Number && iszero(c.rhs) && return string(c.lhs)
    c.rhs isa Real && c.rhs < 0 && return string(c.lhs, " + ", -c.rhs)
    r = c.rhs                                        # M1 > -1*M2: M1 + M2
    if r isa Expr && r.head === :call && r.args[1] === :* && r.args[2] isa Real && r.args[2] < 0
        rest = r.args[3:end]
        t = r.args[2] == -1 && length(rest) == 1 ? rest[1] : Expr(:call, :*, -r.args[2], rest...)
        return string(c.lhs, " + ", t)
    end
    return string(c.lhs, " - ", c.rhs)
end

# the limit, an infinite one with its sign decided
function limit_value(f, xa::Atom, x0, dir::Symbol)
    if has_complex(f)                    # the real and imaginary parts (see complex.jl)
        z = with(() -> from_term_c(f), DEFER_DOMAIN => true)
        isrealC(z) || return complex_limit(_limit(z.re, xa, x0, dir), _limit(z.im, xa, x0, dir), xa)
        e = z.re
    else
        e = with(() -> from_term(f), DEFER_DOMAIN => true)
    end
    L = try
        _limit(e, xa, x0, dir)
    catch err
        # a log or fractional power of an argument that is negative near the limit
        # point: on the principal branches, as complex values ((t + 1) cos(log(-t - 1))
        # at -1 from above is 0)
        (err isa GruntzError && err.msg in BRANCH_MSGS && !BRANCH_X[]) || rethrow()
        z = with(() -> from_term_c(f), DEFER_DOMAIN => true, BRANCH_X => true)
        return complex_limit(_limit(z.re, xa, x0, dir), _limit(z.im, xa, x0, dir), xa)
    end
    L isa Infinity && signof(L)
    return L isa Sum ? cancel_base_inv(L) : L
end

const BRANCH_MSGS = ("log of a negative number", "complex power of a negative number", NEG_SYMPOW_MSG)

# re + i im from the limits of the parts
function complex_limit(re, im_, xa::Atom)
    if im_ isa Sum && numzero(im_, xa)
        re isa Infinity && signof(re)
        return re isa Sum ? cancel_base_inv(re) : re
    end
    (re isa Infinity || im_ isa Infinity) &&
        throw(GruntzError("the limit is infinite, in a direction of the complex plane", :complex_infinity))
    return cancel_base_inv(addS(re, mulS(atomS(IM_ATOM), im_)))
end

function user_value(bd::Builder, L)
    L isa Infinity && return signof(L) > 0 ? Inf : -Inf
    if L isa GruntzError
        # an infinite limit in a complex direction stays the error: its text says which limit
        return L.kind in (:fail, :complex_infinity) ? L : L.kind
    end
    r = ratconst(L)
    r !== nothing && return num(r)
    if hasatom(L, IM_ATOM.key)           # re + i im, as a Complex when both are rational
        isim(m) = any(p -> p.first == IM_ATOM, m.fs)
        re = Sum(Dict{Mono, Q}(m => c for (m, c) in L.t if !isim(m)))
        ims = Sum(Dict{Mono, Q}(Mono(filter(p -> p.first != IM_ATOM, m.fs)) => c for (m, c) in L.t if isim(m)))
        rr, ri = ratconst(re), ratconst(ims)
        (rr !== nothing && ri !== nothing) && return bd.lift(Complex(num(rr), num(ri)))
    end
    return to_term(bd, L)
end
