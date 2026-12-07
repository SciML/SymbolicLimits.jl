import SymbolicLimits: SymbolicLimits
using SymbolicUtils: @syms, BasicSymbolic, arguments, iscall, operation, term, unwrap_const
using TermInterface: maketerm
import SpecialFunctions as SF
using SpecialFunctions: erf, sinint
using Test

module CustomTrig
    sin(t::Real) = 2t
end

struct DownstreamExpression end
SymbolicLimits.limit(::DownstreamExpression, ::BasicSymbolic, h, side::Symbol) = :downstream
limit(args...) = SymbolicLimits.limit(args...; gruntz = true)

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

@testset "Exact symbolic output" begin
    value, assumptions = limit(log(x), x, 2, :left)
    @test isequal(value, exact(log, 2))
    @test !(value isa Number)
    @test isempty(assumptions)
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
    @test SymbolicLimits.limit(downstream, x, 0, :right) === :downstream
    @test SymbolicLimits.limit(downstream, x, 0) === :downstream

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
        @test limit(x * ((exact(sinint, 1 + z) - exact(sinint, 1)) / z - 1 // 2), x, Inf) == (Inf, Set{Any}())
        tiny = exact(exp, -100_000)
        underflow = exact(exp, -(big(10)^20))
        tiny_gap = exact(sinint, 1 + tiny) - exact(sinint, 1)
        @test_throws r"cannot resolve the sign" limit(exact(sign, tiny_gap + 1 / x), x, Inf)
        @test_throws r"cannot resolve the sign|cannot resolve the integer boundary" limit(exact(floor, 1 + tiny_gap + 1 / x), x, Inf)
        @test_throws r"cannot resolve the sign" limit(exact(log, tiny_gap + 1 / x) / x, x, Inf)
        for (label, coefficient) in (
                ("unresolved cancellation", exact(log, 1 + tiny) / tiny - 1),
                ("exponential underflow and reciprocal overflow", exact(log, 1 + underflow) / underflow - 1 // 2),
                ("unresolved special-function cancellation", tiny_gap / tiny - 1 // 2),
            )
            @testset "$label" begin
                @test_throws r"Cannot compute the limit: cannot resolve the sign" limit(x * coefficient, x, Inf)
            end
        end
    end
end

@testset "Certified special-function decisions" begin
    @test limit(exact(floor, exact(sinint, 1) + 1 / x), x, Inf) == (0, Set{Any}())
    # Reference values computed with mpmath at 110 decimal digits.
    constants = (
        (erf, (2 // 3,), "0.65422141384883968426838353060004229204072178438586"),
        (erf, (2 // 3, 4 // 3), "0.28643214735924043839763863518822788679571480596227"),
        (SF.erfc, (2 // 3,), "0.34577858615116031573161646939995770795927821561414"),
        (SF.gamma, (4 // 3,), "0.89297951156924921121856431365822588137622979265243"),
        (SF.gamma, (-4 // 3,), "3.04676536370940093812689806334765601741848634862779"),
        (SF.gamma, (-1 // 3, 3 // 2), "0.07808029672390434784893201989110720506864295023860"),
        (SF.digamma, (5 // 3,), "0.18176558421341152759765918335488687812863795137232"),
        (SF.trigamma, (-5 // 3,), "12.70559712542709408179200409989251636051890411928098"),
        (SF.polygamma, (2, 5 // 3), "-0.63483656489729528833062844378038095069509657567618"),
        (SF.loggamma, (4 // 3,), "-0.11319164174034262220807119994456431291193406143686"),
        (factorial, (1 // 3,), "0.89297951156924921121856431365822588137622979265243"),
        (binomial, (5 // 3, 1 // 3), "1.41511670090789925112417637615744783873518085341379"),
        (sinint, (-17,), "-1.59013641587070112243384741000357779730535022799313"),
        (SF.cosint, (7 // 2,), "-0.03212854851248111561669442340485852995868667997796"),
        (SF.erfi, (5 // 3,), "6.92411092307011301852214392269520452103219489816901"),
        (SF.dawson, (5 // 3,), "0.38153588943708791013561651687283567405103567429964"),
        (SF.dawson, (40,), "0.01250390991784397319934131457777236163998066282061"),
        (SF.expinti, (-7 // 3,), "-0.03108339065063154960156018170321238994661088835034"),
        (SF.besselk, (1 // 3, 3 // 2), "0.22015769026776687111322956588542316055913626959108"),
        (SF.besselk, (0, 3 // 2), "0.21380556264752573672162099625086201779788106480114"),
        (SF.besselk, (1, 3 // 2), "0.27738780045684381608535966143875402328569764915607"),
        (SF.besseli, (-1 // 3, 3 // 2), "1.62280829621638094725025596274847072866618568345420"),
        (SF.besselj, (1 // 3, 3 // 2), "0.63713263706489236266018922627648968222316252030694"),
        (SF.besselj0, (3 // 2,), "0.51182767173591812874905174428341171962566511395754"),
        (SF.besselj1, (3 // 2,), "0.55793650791009964199012121315608939952945013192800"),
        (SF.zeta, (-4 // 3,), "-0.04006132995626422975537275681133413054660149119817"),
        (SF.zeta, (2 // 3,), "-2.44758073623365823109099570422300521301545223575799"),
        (SF.airyai, (-2 // 3,), "0.50598407581582669645765151013415229182888192932922"),
        (SF.airybi, (-2 // 3,), "0.29332700773606699789789850922392731477884711086873"),
        (SF.airyaiprime, (2 // 3,), "-0.20423569325755591890906267067533687905798366736714"),
        (SF.airybiprime, (2 // 3,), "0.63247927774522667869674078684378727602792174667489"),
        (sinint, (40,), "1.58698511935478450677566596201464204613937788485235"),
        (SF.cosint, (40,), "0.01902000789620876696198120342026796242410318621788"),
        (SF.besselk, (1 // 3, 40), "8.4043837769480931801952551333034296021504038986740e-19"),
        (SF.besselj, (-2 // 3, 40), "-0.10577154801431177039669880501031441551697673500086"),
        (SF.airyaiprime, (20,), "-7.5863916257483549605153717059128075058170482602567e-27"),
        (SF.airyaiprime, (-20,), "0.89286285673647123839840993411431862501622705810233"),
        (SF.airybi, (-20,), "-0.20013930932265134928360479933589026213619747491763"),
        (SF.airybiprime, (-20,), "-0.79142903383953647935628153146252251289298341460609"),
    )
    @testset "$f$args" for (f, args, digits) in constants
        reference = parse(BigFloat, digits)
        scale = big(2)^max(20, 20 - exponent(abs(reference)))
        below = floor(BigInt, reference * scale) // scale
        above = ceil(BigInt, reference * scale) // scale
        c = term(f, args...; type = Real)
        positive, negative = c - below, c - above
        @test limit(exact(floor, c + 1 / x), x, Inf) == (floor(Int, reference), Set{Any}())
        @test limit(exact(floor, positive + 1 / x), x, Inf) == (0, Set{Any}())
        @test limit(exact(floor, negative + 1 / x), x, Inf) == (-1, Set{Any}())
        @test limit(exact(sign, positive + 1 / x), x, Inf) == (1, Set{Any}())
        @test limit(exact(sign, negative + 1 / x), x, Inf) == (-1, Set{Any}())
        @test limit(x * positive, x, Inf) == (Inf, Set{Any}())
        @test limit(x * negative, x, Inf) == (-Inf, Set{Any}())
        @test_throws ArgumentError limit(1 + positive * sign(x), x, 0)
        @test limit(exact(log, positive + 1 / x) / x, x, Inf) == (0, Set{Any}())
        @test_throws DomainError limit(exact(log, negative + 1 / x) / x, x, Inf)
    end
end

@testset "Certified special functions in quoted expressions" begin
    G = SymbolicLimits.Gruntz
    constants = (
        (:(lambertw(-1 // 3)), "-0.61906128673594511215232699402092223330147177726297"),
        (:(clausen2(11 // 3)), "-0.35787959474312341678733420864254670653826212115425"),
        (:(polylog(0, 2 // 5)), "0.66666666666666666666666666666666666666666666666667"),
        (:(polylog(1, -2 // 3)), "-0.51082562376599068320551409630366193487811079644577"),
        (:(polylog(2, -5 // 3)), "-1.24729830175151663262776599821442745880067999745711"),
    )
    @testset "$c" for (c, digits) in constants
        reference = parse(BigFloat, digits)
        scale = 2^20
        below = floor(Int, reference * scale) // scale
        above = ceil(Int, reference * scale) // scale
        positive, negative = :($c - $below), :($c - $above)
        @test G.gruntz_limit(:(floor($c + 1 / x)), :x) == floor(Int, reference)
        @test G.gruntz_limit(:(floor($positive + 1 / x)), :x) == 0
        @test G.gruntz_limit(:(floor($negative + 1 / x)), :x) == -1
        @test G.gruntz_limit(:(sign($positive + 1 / x)), :x) == 1
        @test G.gruntz_limit(:(sign($negative + 1 / x)), :x) == -1
        @test G.gruntz_limit(:(x * $positive), :x) == Inf
        @test G.gruntz_limit(:(x * $negative), :x) == -Inf
        @test_throws r"one-sided limits differ" G.gruntz_limit(:(1 + $positive * sign(x)), :x, 0; dir = :both)
        G.with_context(G.Cond[], Dict{String, G.Sum}(), false, G.leafatom(:x)) do
            @test G.mklog(G.from_term(positive)) isa G.Sum
            @test_throws r"log of a nonpositive number|log of a negative number" G.mklog(G.from_term(negative))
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
