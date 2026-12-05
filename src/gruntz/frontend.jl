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
# A front end: `@limit` (not exported)
# ---------------------------------------------------------------------------
# the direction given to `@limit`, as `gruntz_cases` takes it
function limit_dir(dir)
    dir in (:+, "+", '+', +) && return :+
    dir in (:-, "-", '-', -) && return :-
    dir in (:both, "both") && return :both
    throw(
        ArgumentError(
            "dir must be :both, or :+ / :- (also given as +, \"+\", '+' or -, \"-\", '-'); " *
                "got $(repr(dir))"
        )
    )
end

# the value of the cases when it is the same for all values of the parameters, otherwise the cases
function limit_value(cs::LimitCases)
    (length(cs) == 1 && isempty(cs[1].first)) || return cs
    v = cs.vals[1]
    v isa GruntzError && throw(v)
    return cs[1].second
end

"""
    Gruntz.@limit(f, x => x0)
    Gruntz.@limit(f, x => x0, dir)
    Gruntz.@limit(f, x => x0, [dir,] key = value...)

The limit of the expression `f` as `x` tends to `x0`: a convenience front end to
[`gruntz_cases`](@ref), written without quoting. `f` is taken as a Julia `Expr` in the
variable `x`. Other names in `f` are parameters; use `\$v` to put in the value of a variable
`v`. The point `x0`, `dir` and the keyword values are evaluated as usual.

* `dir` is `:both` (the default: both one-sided limits must agree), or `:+` / `:-`, which
  may also be given as `+`, `"+"`, `'+'` and `-`, `"-"`, `'-'`.
* the keywords are passed on: `signs`, `build`, `lift`.

Returns the limit when it is the same for all values of the parameters, otherwise the
[`LimitCases`](@ref). Throws [`GruntzError`](@ref) when the limit does not exist or
cannot be computed for any value of the parameters.

```julia
julia> import SymbolicLimits.Gruntz: @limit

julia> @limit(sin(x)/x, x => 0)
1

julia> @limit(1/x, x => 0, -)
-Inf

julia> @limit(x^a, x => Inf, signs = Dict(:a => :positive))
Inf
```
"""
macro limit(f, xx0, args...)
    (
        xx0 isa Expr && xx0.head === :call && length(xx0.args) == 3 &&
            xx0.args[1] === :(=>) && xx0.args[2] isa Symbol
    ) ||
        throw(ArgumentError("@limit: the second argument must be `x => x0`, `x` a variable name"))
    x, x0 = xx0.args[2], xx0.args[3]
    dir, kws = :(:both), Any[]
    for (i, a) in enumerate(args)
        if a isa Expr && a.head === :(=) && a.args[1] === :dir
            dir = esc(a.args[2])
        elseif a isa Expr && a.head === :(=) && a.args[1] isa Symbol
            push!(kws, Expr(:kw, a.args[1], esc(a.args[2])))
        elseif i == 1
            dir = esc(a)
        else
            throw(
                ArgumentError(
                    "@limit: after `x => x0`, only a direction and `key = value` " *
                        "arguments are allowed; got `$a`"
                )
            )
        end
    end
    # quoting (not a QuoteNode) lets `$v` put in the value of `v`
    return :(
        limit_value(
            gruntz_cases(
                $(esc(Expr(:quote, f))), $(QuoteNode(x)), $(esc(x0));
                dir = limit_dir($dir), $(kws...)
            )
        )
    )
end
