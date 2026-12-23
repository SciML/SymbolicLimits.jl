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

module Gruntz

using TermInterface: iscall, operation, arguments, maketerm
using ScopedValues: ScopedValue, with
import SpecialFunctions


const Q = Rational{BigInt}
const HUGE = Q(10)^12   # "exact" precision marker for power series

"""
    GruntzError(msg)

Thrown by [`gruntz_limit`](@ref) when a limit cannot be computed: the limit does not
exist (bounded oscillation such as `sin(x)` at `Inf`, or one-sided limits that differ
with `dir = :both`), the expression uses an unsupported function, or the
algorithm as implemented cannot finish (e.g. the sign of a constant involving a free
parameter cannot be decided).

`kind` is `:nolimit` when the limit is known not to exist, `:undefined` when the
expression is not defined (e.g. `log` of a negative number), `:complex_infinity` when
its real or imaginary part tends to an infinity and the limit of the imaginary part is
infinite or nonzero (`cosint(x)` at `0⁻`, which is `-∞ + iπ`), `:sign` when the limit
depends on the sign of a constant with a parameter that cannot be decided (give it with
`signs`, or use [`gruntz_cases`](@ref)), and `:fail` otherwise.
"""
struct GruntzError <: Exception
    msg::String
    kind::Symbol
end
GruntzError(msg) = GruntzError(msg, :fail)
Base.showerror(io::IO, e::GruntzError) = print(io, "GruntzError: ", e.msg)

struct NeedMorePrecision <: Exception end
# An infinite limit. The sign is 0 when it depends on a free parameter (e.g.
# a*log(x) as x -> oo): enough to classify exp(a*log(x)) in the mrv set, where only
# finiteness matters. Where the sign itself is needed, `signof` throws `need`, the
# `NeedSign` that left it undecided.
struct Infinity
    sign::Int
    need::Any
end
Infinity(s::Int) = Infinity(s, nothing)
signof(L::Infinity) = L.sign == 0 ? throw(L.need) : L.sign

include("canonical.jl")
include("constructors.jl")
include("numeric.jl")
include("special_bounds.jl")
include("fourier_motzkin.jl")
include("conditions.jl")
include("series.jl")
include("algorithm.jl")
include("oscillation.jl")
include("from_term.jl")
include("complex.jl")
include("to_term.jl")
include("limit.jl")
include("cases.jl")
include("limit_cases.jl")
include("frontend.jl")

end # module
