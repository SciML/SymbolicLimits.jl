using SymbolicLimits, SymbolicUtils
using Test

@syms u::Real

# lim_{u→0+} log(u) = -∞
@test limit(log(u), u, 0, :right)[1] === -Inf

# lim_{u→∞} log(1/u) = lim_{u→∞} (-log(u)) = -∞
@test limit(log(1 / u), u, Inf)[1] === -Inf

# lim_{u→0+} 1/log(u) = 1/(-∞) = 0
@test limit(1 / log(u), u, 0, :right)[1] == 0

# lim_{u→∞} log(1 + 1/u) = log(1) = 0
@test limit(log(1 + 1 / u), u, Inf)[1] == 0

# A log whose argument is identically 1 is identically 0, and must terminate.
# The bounded order search in `get_leading_exponent` keeps these from hanging
# even where the identity is not recognised.
@test limit(log((1 + u)^2 / (1 + 2u + u^2)), u, 0)[1] == 0
@test limit(log((1 + u)^2 / (1 + 2u + u^2)), u, 0, :right)[1] == 0
@test limit(log((u + 1)^2 - u^2 - 2u), u, Inf)[1] == 0

# The argument-minus-one test must not be fooled by Int64 wrap-around in
# expansion: (u + 2^32)^2 - u^2 - 2^33*u is 2^64, not 0.
@test limit(log((u + Int64(2)^32)^2 - u^2 - Int64(2)^33 * u + 1), u, 0)[1] ≈ log(2.0^64 + 1)

# Issue 62: exp(log(u)) cannot be computed yet, so it must raise, and promptly. `main` raises
# after about 12 s; recomputing every series coefficient made this take over 10 minutes.
@syms x::Real

for (f, args) in (
        (exp(log(u)), (u, 0, :right)), (exp(log(u)) / u, (u, 0, :right)),
        (exp(log(1 / x)), (x, Inf)),
    )
    t = @elapsed @test_throws ErrorException limit(f, args...)
    @test t < 120
end
