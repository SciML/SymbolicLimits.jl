using SymbolicLimits: limit
using SymbolicUtils: @syms
using TermInterface: maketerm
using SpecialFunctions: erf
using Test

@syms x::Real a::Real
glimit(args...) = limit(args...; gruntz = true)
exact(op, args...) = maketerm(typeof(x), op, Any[args...], nothing)

@testset "Finite limits and directions" begin
    # Taylor coefficients at zero and the usual derivative of erf.
    @test glimit(sin(x) / x, x, 0) == (1, Set())
    @test glimit((1 - cos(x)) / x^2, x, 0)[1] == 1 // 2
    @test glimit(atan(x) / x, x, 0)[1] == 1
    @test glimit(erf(x), x, Inf)[1] == 1
    @test isequal(glimit(erf(x) / x, x, 0)[1], 2 * exact(identity, π)^(-1 // 2))
    @test glimit((x^2 - 1) / (x - 1), x, 1)[1] == 2  # x + 1
    @test glimit(1 / x^2, x, 0)[1] == Inf            # same on both sides
    @test glimit(1 / x, x, 0, :left)[1] == -Inf
    @test glimit(1 / x, x, 0, :right)[1] == Inf
    @test glimit(atan(x) / x, x, -Inf, :right)[1] == 0
end

@testset "Symbolic limit points and results" begin
    pi_term = exact(identity, π)
    @test glimit(sin(x)^2 / (1 + cos(x)), x, pi_term)[1] == 2 # identity gives 1 - cos(x)
    @test glimit((pi_term / 2 - x) * tan(x), x, pi_term / 2)[1] == 1
    @test glimit(cos(2x), x, pi_term / 4)[1] == 0
    @test isequal(glimit((sin(x) - sin(a)) / (x - a), x, a)[1], cos(a))
    @test isequal(glimit((exp(x) - exp(a)) / (x - a), x, a)[1], exp(a))
    @test isequal(glimit(sin(a * x) / x, x, 0)[1], a)
    @test isequal(glimit(atan(x), x, Inf)[1], (1 // 2) * pi_term)
end

@testset "Growth and Gruntz thesis examples" begin
    @test glimit(sqrt(x^2 + x) - x, x, Inf)[1] == 1 // 2  # rationalize the numerator
    @test glimit(log(x)^10 / x^(1 // 10), x, Inf)[1] == 0
    @test glimit(exp(x) * (exp(1 / x - exp(-x)) - exp(1 / x)), x, Inf)[1] == -1 # §8.1
    @test glimit((3^x + 5^x)^(1 / x), x, Inf)[1] == 5                         # §8.12
    @test glimit(exp(x) * (sin(1 / x + exp(-x)) - sin(1 / x + exp(-x^2))), x, Inf)[1] == 1 # §8.21
end

@testset "Opt-in, fallback, and validation" begin
    @test_throws r"Not implemented: sin" limit(sin(x) / x, x, 0)
    @test_throws r"Not implemented: sin" limit(sin(x) / x, x, 0; gruntz = false)
    @test glimit(3, x, 0) == 3
    # Gruntz cannot choose the sign of a; the existing algorithm can return a formal answer.
    @test isequal(glimit(a * x, x, Inf), limit(a * x, x, Inf))
    @test_throws ArgumentError glimit(sin(x), x, Inf)
    @test_throws ArgumentError glimit(1 / x, x, 0, :both)
    @test_throws ArgumentError glimit(sin(x), x, Inf, :right)
    @test_throws ArgumentError glimit(sin(x), x, 0, :up)
    @test_throws ArgumentError glimit(x, x + 1, 0)
    @test_throws ArgumentError glimit(x, x, x)

    # The limit differs at a = 1, so a generic zero or no-limit verdict is insufficient.
    @test_throws r"Not implemented: sin" glimit(sin(x) / (a - 1 + x), x, 0)
    @test_throws r"Not implemented: sin" glimit((a - 1) * sin(1 / x), x, 0)
end

@testset "Typed leaves and finite-point zero checking" begin
    @syms im::Real __gruntz_w__::Real y
    @test glimit(sin(im) / im, im, 0)[1] == 1
    @test glimit(sin(y) / y, y, 0)[1] == 1
    @test glimit(sin(__gruntz_w__) / __gruntz_w__, __gruntz_w__, 0)[1] == 1
    @test glimit(floor(x), x, 1, :left)[1] == 0

    # sin(exp(-200)) is positive, despite being below the backend's numerical
    # zero threshold. The symbolic point must also go through the zero check.
    tiny_point = exact(exp, -200)
    @test_throws MethodError glimit(sin(x), x, tiny_point)
end
