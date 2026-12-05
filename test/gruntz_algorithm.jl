import SymbolicLimits: SymbolicLimits, limit
using SymbolicUtils: @syms, BasicSymbolic, arguments, iscall, operation, unwrap_const
using TermInterface: maketerm
using SpecialFunctions: erf, sinint
using Test

module CustomTrig
    sin(t::Real) = 2t
end

struct DownstreamExpression end
limit(::DownstreamExpression, ::BasicSymbolic, h, side::Symbol) = :downstream

@syms x::Real a::Real
exact(op, args...) = maketerm(typeof(x), op, Any[args...], nothing)

@testset "Finite limits and directions" begin
    # Taylor coefficients at zero and the usual derivative of erf.
    @test limit(Base.sin(x) / x, x, 0) == (1, Set())
    @test limit((1 - cos(x)) / x^2, x, 0)[1] == 1 // 2
    @test limit(atan(x) / x, x, 0)[1] == 1
    @test limit(erf(x), x, Inf)[1] == 1
    @test isequal(limit(erf(x) / x, x, 0)[1], 2 * exact(identity, π)^(-1 // 2))
    @test limit((x^2 - 1) / (x - 1), x, 1)[1] == 2  # x + 1
    @test limit(1 / x^2, x, 0)[1] == Inf            # same on both sides
    @test limit(1 / x, x, 0, :left)[1] == -Inf
    @test limit(1 / x, x, 0, :right)[1] == Inf
    @test limit(atan(x) / x, x, -Inf, :right)[1] == 0
end

@testset "Symbolic limit points and results" begin
    pi_term = exact(identity, π)
    @test limit(sin(x)^2 / (1 + cos(x)), x, pi_term)[1] == 2 # identity gives 1 - cos(x)
    @test limit((pi_term / 2 - x) * tan(x), x, pi_term / 2)[1] == 1
    @test limit(cos(2x), x, pi_term / 4)[1] == 0
    @test isequal(limit((sin(x) - sin(a)) / (x - a), x, a)[1], cos(a))
    @test isequal(limit((exp(x) - exp(a)) / (x - a), x, a)[1], exp(a))
    @test isequal(limit(sin(a * x) / x, x, 0)[1], a)
    @test isequal(limit(atan(x), x, Inf)[1], (1 // 2) * pi_term)
end

@testset "Exact infinite limit points" begin
    for (point, side, opposite, value) in ((1 // 0, :left, :right, Inf), (-1 // 0, :right, :left, -Inf))
        @test limit(x, x, point, side) == (value, Set{Any}())
        @test limit(x, x, point) == (value, Set{Any}())
        @test_throws ArgumentError limit(x, x, point, opposite)
        @test_throws ArgumentError limit(x, x, point, :both)
    end
    @test limit(2x, x, 1 // 3, :both) == (2 // 3, Set{Any}())
end

@testset "Growth and Gruntz thesis examples" begin
    @test limit(sqrt(x^2 + x) - x, x, Inf)[1] == 1 // 2  # rationalize the numerator
    @test limit(log(x)^10 / x^(1 // 10), x, Inf)[1] == 0
    @test limit(exp(x) * (exp(1 / x - exp(-x)) - exp(1 / x)), x, Inf)[1] == -1 # §8.1
    @test limit((3^x + 5^x)^(1 / x), x, Inf)[1] == 5                         # §8.12
    @test limit(exp(x) * (sin(1 / x + exp(-x)) - sin(1 / x + exp(-x^2))), x, Inf)[1] == 1 # §8.21
end

@testset "Unsupported input and validation" begin
    custom = exact(CustomTrig.sin, x) / x
    @test_throws r"Unsupported operation: sin from .*CustomTrig" limit(custom, x, 0)
    @test_throws r"Unsupported operation" limit(Base.sin(x), x, exact(CustomTrig.sin, 1))

    downstream = DownstreamExpression()
    @test limit(downstream, x, 0, :right) === :downstream
    @test limit(downstream, x, 0) === :downstream

    @test limit(3, x, 0) == 3
    @test_throws ArgumentError limit(sin(x), x, Inf)
    @test_throws ArgumentError limit(1 / x, x, 0, :both)
    @test_throws ArgumentError limit(sin(x), x, Inf, :right)
    @test_throws ArgumentError limit(sin(x), x, 0, :up)
    @test_throws ArgumentError limit(x, x + 1, 0)
    @test_throws ArgumentError limit(x, x, x)

    # The limit is 0 at a = 1 and differs elsewhere.
    value, assumptions = limit(sin(x) / (a - 1 + x), x, 0)
    @test value == 0
    @test string.(collect(assumptions)) == ["a != 1"]
    @test_throws ArgumentError limit((a - 1) * sin(1 / x), x, 0)
end

@testset "Typed leaves and finite points" begin
    @syms im::Real __gruntz_w__::Real y
    @test limit(sin(im) / im, im, 0)[1] == 1
    @test limit(sin(y) / y, y, 0)[1] == 1
    @test limit(sin(__gruntz_w__) / __gruntz_w__, __gruntz_w__, 0)[1] == 1
    @test limit(floor(x), x, 1, :left)[1] == 0

    for p in (prevfloat(1.0), nextfloat(1.0))
        @test limit(1 / (x - 1), x, p, :right)[1] == inv(p - 1)
        @test limit(1 / (x - p), x, 1.0, :right)[1] == inv(1.0 - p)
    end
    @test limit(1 / (x - 1), x, 1.0, :right)[1] == Inf
end

@testset "Fractional powers at finite points" begin
    @test limit(x^(1 // 2), x, 4, :right) == (2, Set{Any}())
    for p in (0.0001, 0.1)
        power, assumptions = limit(x^p, x, 2, :right)
        @test isempty(assumptions)
        @test Float64(power) == 2.0^p
    end
end

@testset "Real logarithm and power domains" begin
    @test_throws DomainError limit(log(x), x, 0, :left)
    @test_throws DomainError limit(sqrt(x), x, 0, :left)
    @test_throws DomainError limit(sqrt(x), x, 0, :both)
    @test_throws DomainError limit(abs(sqrt(x)), x, 0, :left)
    @test_throws DomainError limit((-x^2)^(3 // 2), x, 0, :right)
    @test limit(sqrt(-x), x, 0, :left) == (0, Set{Any}())
    @test limit(sqrt(log(x)^2), x, 0, :right) == (Inf, Set{Any}())
    @test limit((-x)^2, x, Inf) == (Inf, Set{Any}())
end

@testset "Small symbolic coefficients" begin
    tiny_point = exact(exp, -200)
    c = exact(Base.sin, tiny_point)
    @test isequal(limit(Base.sin(x), x, tiny_point)[1], exact(Base.sin, exact(exp, 1)^(-200)))
    @test limit(c * x, x, Inf)[1] == Inf
    @test_throws ArgumentError limit(1 + c * sign(x), x, 0, :both)

    exact_zero = exact(Base.sin, exact(identity, π))
    @test limit(exact_zero * x, x, Inf)[1] == 0
    @test limit(1 + exact_zero * sign(x), x, 0, :both)[1] == 1

    residual = c - tiny_point
    @test_throws r"Cannot compute the limit" limit(residual * x, x, Inf)
    @test_throws r"Cannot compute the limit" limit(1 + residual * sign(x), x, 0, :both)
end

@testset "Exact logarithmic cancellation" begin
    coefficient = exact(log, 1 + exact(exp, 3)) - exact(log, 1 + exact(exp, -3)) - 3
    @test limit(x * coefficient, x, Inf) == (0, Set{Any}())
end

@testset "Sums of logarithms" begin
    e = exact(exp, 1)
    d = 1 + e
    a = 1 + 1 / d + e / d
    log_a, log_two, log_three, log_seven = exact.(log, (a, 2, 3, 7))

    @test limit(x * (log_a - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test limit(x * (log_a + log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test limit(x * (log_a - log_two + log_three), x, Inf) == (Inf, Set{Any}())
    @test limit(x * (log_a + log_three - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test limit(x * (2log_a - log_two - log_seven), x, Inf) == (-Inf, Set{Any}())
    @test limit(x * (log_a + log_three - exact(log, 6)), x, Inf) == (0, Set{Any}())
end

@testset "Certified constant decisions" begin
    for (bits, k) in ((64, 60), (256, 200))
        setprecision(BigFloat, bits) do
            z = exact(exp, -k)
            for (label, coefficient, expected) in (
                    ("review reproducer", exact(log, 1 + z) / z - 1 // 2, Inf),
                    ("opposite sign", 1 // 2 - exact(log, 1 + z) / z, -Inf),
                )
                @testset "$bits bits, $label" begin
                    @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
                end
            end
            for (side, expected) in ((-1, 0), (1, 1))
                @test limit(exact(floor, 1 + side * exact(log, 1 + z) + 1 / x), x, Inf) ==
                    (expected, Set{Any}())
            end
        end
    end

    setprecision(BigFloat, 640) do
        z = exact(exp, -200)
        for (label, coefficient, expected) in (
                ("log ratio below one", exact(log, 1 + z) / z - 1, -Inf),
                ("log ratio above one", exact(log, 1 - z) / (-z) - 1, Inf),
                ("nested exponential above its tangent", (exact(exp, z) - 1) / z - 1, Inf),
                ("nested exponential below the linear increment", (1 - exact(exp, -z)) / z - 1, -Inf),
            )
            @testset "$label" begin
                @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
            end
        end
    end

    setprecision(BigFloat, 256) do
        z = exact(exp, -200)
        tiny = exact(exp, -100_000)
        underflow = exact(exp, -(big(10)^20))
        for (label, coefficient) in (
                ("unresolved cancellation", exact(log, 1 + tiny) / tiny - 1),
                ("exponential underflow and reciprocal overflow", exact(log, 1 + underflow) / underflow - 1 // 2),
                ("special function without a certified enclosure", (exact(sinint, 1 + z) - exact(sinint, 1)) / z - 1 // 2),
            )
            @testset "$label" begin
                @test_throws r"Cannot compute the limit: cannot resolve the sign" limit(x * coefficient, x, Inf)
            end
        end
    end
end

@testset "Exact closed constants" begin
    function evaluate(value, sample = nothing)
        isequal(value, a) && return sample
        iscall(value) && return operation(value)(map(arg -> evaluate(arg, sample), arguments(value))...)
        return BigFloat(unwrap_const(value))
    end

    constants = (
        ("pi", exact(identity, π), BigFloat(π)),
        ("e", exact(identity, ℯ), BigFloat(ℯ)),
        ("Euler gamma", exact(identity, Base.MathConstants.eulergamma), BigFloat(Base.MathConstants.eulergamma)),
        ("golden ratio", exact(identity, Base.MathConstants.golden), BigFloat(Base.MathConstants.golden)),
        ("Catalan", exact(identity, Base.MathConstants.catalan), BigFloat(Base.MathConstants.catalan)),
        ("arithmetic", (1 + exact(sqrt, 5)) / 2, (1 + sqrt(BigFloat(5))) / 2),
        ("nested exp and log", exact(log, 1 + exact(exp, 2 // 3)), log1p(exp(BigFloat(2) / 3))),
    )
    @testset "$name" for (name, c, reference) in constants
        for sign in (-1, 1)
            point = sign * c
            @test limit(exact(exp, point * x), x, Inf) == (sign > 0 ? Inf : 0, Set{Any}())
            @test limit(x * exact(log, 1 + exact(exp, point)), x, Inf) == (Inf, Set{Any}())
            @test limit(x - point, x, point) == (0, Set{Any}())
            value, assumptions = limit(exact(exp, x), x, point)
            @test isempty(assumptions)
            @test evaluate(value) ≈ exp(sign * reference)
            value, assumptions = limit(exact(log, 1 + exact(exp, x)), x, point)
            @test isempty(assumptions)
            @test evaluate(value) ≈ log1p(exp(sign * reference))

            value, assumptions = limit(exact(exp, exact(log, a + x - point)), x, 0, :right)
            @test evaluate(value, sign * reference + 1) ≈ 1
            for offset in (-1, 1)
                @test all(condition -> evaluate(condition, sign * reference + offset), assumptions) == (offset > 0)
            end
        end
        value, assumptions = limit(log(x), x, c)
        @test isempty(assumptions)
        @test evaluate(value) ≈ log(reference)
        @test_throws DomainError limit(log(x), x, -c)
    end

    @test limit(exp(Base.MathConstants.golden * x), x, Inf) == (Inf, Set{Any}())
    @test evaluate(limit(log(x), x, Base.MathConstants.golden)[1]) ≈ log(BigFloat(Base.MathConstants.golden))
    @test limit(x * (exact(identity, Base.MathConstants.golden) - 2), x, Inf) == (-Inf, Set{Any}())
end
