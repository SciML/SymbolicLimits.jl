import SymbolicLimits: SymbolicLimits, limit
using SymbolicUtils: @syms, BasicSymbolic
using TermInterface: maketerm
using SpecialFunctions: erf
using Test

module CustomTrig
    sin(t::Real) = 2t
end

struct DownstreamExpression end
limit(::DownstreamExpression, ::BasicSymbolic, h, side::Symbol) = :downstream

@syms x::Real a::Real
glimit(args...) = limit(args...; gruntz = true)
exact(op, args...) = maketerm(typeof(x), op, Any[args...], nothing)

@testset "Finite limits and directions" begin
    # Taylor coefficients at zero and the usual derivative of erf.
    @test glimit(Base.sin(x) / x, x, 0) == (1, Set())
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
    custom = exact(CustomTrig.sin, x) / x
    default_error = try
        limit(custom, x, 0)
    catch err
        err
    end
    @test default_error isa ErrorException
    @test_throws default_error glimit(custom, x, 0)
    @test_throws MethodError glimit(Base.sin(x), x, exact(CustomTrig.sin, 1))

    downstream = DownstreamExpression()
    @test limit(downstream, x, 0, :right) === :downstream
    @test limit(downstream, x, 0) === :downstream
    @test limit(downstream, x, 0; gruntz = false) === :downstream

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

@testset "Typed leaves and finite points" begin
    @syms im::Real __gruntz_w__::Real y
    @test glimit(sin(im) / im, im, 0)[1] == 1
    @test glimit(sin(y) / y, y, 0)[1] == 1
    @test glimit(sin(__gruntz_w__) / __gruntz_w__, __gruntz_w__, 0)[1] == 1
    @test glimit(floor(x), x, 1, :left)[1] == 0

    for p in (prevfloat(1.0), nextfloat(1.0))
        @test glimit(1 / (x - 1), x, p, :right)[1] == inv(p - 1)
        @test glimit(1 / (x - p), x, 1.0, :right)[1] == inv(1.0 - p)
    end
    @test glimit(1 / (x - 1), x, 1.0, :right)[1] == Inf
end

@testset "Fractional powers at finite points" begin
    @test glimit(x^(1 // 2), x, 4, :right) == (2, Set{Any}())
    for p in (0.0001, 0.1)
        power, assumptions = glimit(x^p, x, 2, :right)
        @test isempty(assumptions)
        @test Float64(power) == 2.0^p
    end
end

@testset "Small symbolic coefficients" begin
    tiny_point = exact(exp, -200)
    c = exact(Base.sin, tiny_point)
    @test isequal(glimit(Base.sin(x), x, tiny_point)[1], exact(Base.sin, exact(exp, 1)^(-200)))
    @test glimit(c * x, x, Inf)[1] == Inf
    @test_throws ArgumentError glimit(1 + c * sign(x), x, 0, :both)

    exact_zero = exact(Base.sin, exact(identity, π))
    @test glimit(exact_zero * x, x, Inf)[1] == 0
    @test glimit(1 + exact_zero * sign(x), x, 0, :both)[1] == 1

    residual = c - tiny_point
    @test_throws r"Not implemented: sin" glimit(residual * x, x, Inf)
    @test SymbolicLimits._bundled_gruntz_limit(1 + residual * sign(x), x, 0, :both) === nothing
end

@testset "Exact logarithmic cancellation" begin
    coefficient = exact(log, 1 + exact(exp, 3)) - exact(log, 1 + exact(exp, -3)) - 3
    @test glimit(x * coefficient, x, Inf) == (0, Set{Any}())
end

@testset "Sums of logarithms" begin
    e = exact(exp, 1)
    d = 1 + e
    a = 1 + 1 / d + e / d
    log_a, log_two, log_three, log_seven = exact.(log, (a, 2, 3, 7))

    @test glimit(x * (log_a - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test glimit(x * (log_a + log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test glimit(x * (log_a - log_two + log_three), x, Inf) == (Inf, Set{Any}())
    @test glimit(x * (log_a + log_three - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test glimit(x * (2log_a - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test glimit(x * (log_a + log_three - exact(log, 6)), x, Inf) == (0, Set{Any}())
end
