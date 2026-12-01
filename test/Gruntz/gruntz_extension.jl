using SymbolicLimits, SymbolicUtils, GruntzLimit
using SymbolicUtils: simplify, unwrap_const
using SpecialFunctions: erf
using Test

@syms x::Real h::Real a::Real

glimit(args...) = limit(args...; gruntz = true)

@testset "GruntzLimit extension" begin
    @test !isnothing(Base.get_extension(SymbolicLimits, :SymbolicLimitsGruntzLimitExt))

    @testset "default path runs only the native algorithm" begin
        @test_throws r"Not implemented: sin" limit(sin(x) / x, x, 0)
        @test_throws r"Not implemented: sin" limit(sin(x) / x, x, 0; gruntz = false)
        @test_throws r"Not implemented: sin" limit(sin(x) / x, x, Inf)
        @test_throws r"Not implemented: (sin|tan)" limit((tan(x) - sin(x)) / x^3, x, 0)
        @test_throws r"Not implemented: sin" limit(x * sin(1 / x), x, Inf)
        @test_throws r"Not implemented: sin" limit(sin(x), x, Inf)
        @test_throws r"Not implemented: sin" limit(sin(1 / x), x, 0)
        @test_throws r"Not implemented: (sin|cos)" limit(sin(x)^2 + cos(x)^2, x, Inf)
        @test_throws ArgumentError limit(1 / x, x, 0)
        @test limit(exp(x + exp(-x)) - exp(x), x, Inf)[1] == 1
        @test limit(x^7 / exp(x), x, Inf)[1] == 0
        @test limit(x * exp(x), x, -Inf)[1] == 0
        @test limit(1 / x, x, 0, :left)[1] == -Inf
        @test limit(1 / x, x, 0, :right)[1] == Inf
        @test limit(x + 1.0e-100, x, 0)[1] == 1.0e-100
    end

    @testset "limits beyond the native algorithm" begin
        @test glimit(sin(x) / x, x, 0)[1] == 1
        @test glimit(sin(x) / x, x, Inf)[1] == 0
        @test glimit((tan(x) - sin(x)) / x^3, x, 0)[1] == 1 // 2
        @test glimit(x * sin(1 / x), x, Inf)[1] == 1
        @test glimit(exp(x) * (sin(1 / x + exp(-x)) - sin(1 / x)), x, Inf)[1] == 1
        @test glimit(exp(csc(x)) / exp(cot(x)), x, 0)[1] == 1
        @test glimit(1 / (x^log(log(log(log(1 / x - 1))))), x, 0, :right)[1] == Inf
        v = glimit((erf(x - exp(-exp(x))) - erf(x)) * exp(exp(x)) * exp(x^2), x, Inf)[1]
        @test Float64(unwrap_const(simplify(v))) ≈ -2 / √π
    end

    @testset "native results are returned first" begin
        @test glimit(x + 1.0e-100, x, 0)[1] == 1.0e-100
        c = big"1e-1000"
        @test glimit(c * x, x, Inf)[1] == Inf
        @test glimit(x + c, x, 0)[1] ≈ c
    end

    @testset "generic parameter answers are not returned as unconditional" begin
        @test_throws ErrorException glimit(sin(x) / (a + x), x, 0)
        expr = SymbolicUtils.substitute(sin(x) / (a + x), Dict(a => 0))
        @test glimit(expr, x, 0)[1] == 1
        @test_throws ErrorException glimit(sin(x) / (a - 1 + x), x, 0)
        specialized = SymbolicUtils.substitute(sin(x) / (a - 1 + x), Dict(a => 1))
        @test glimit(specialized, x, 0)[1] == 1
        @test_throws ErrorException glimit(sin(a * x) / x, x, 0)
        @test_throws ErrorException glimit((a - 1) * sin(1 / x), x, 0)
        collapsed = SymbolicUtils.substitute((a - 1) * sin(1 / x), Dict(a => 1))
        @test glimit(collapsed, x, 0)[1] == 0
    end

    @testset "inexact and unverifiable fallback inputs are declined" begin
        @test_throws ErrorException glimit(sin(x) + 1.0e-100, x, 0)
        @test_throws ErrorException glimit(sin(x) + 1.0e-50, x, 0)
        @test_throws ErrorException glimit(sin(x) + (x + 1.0e-40)^2, x, 0)
        @test_throws ErrorException glimit(sin(x)^2, x, 1.0e-40)
        @test_throws ErrorException glimit(sin(x)^2 / (1 + cos(x)), x, π)
        @test_throws ErrorException glimit(sin(x)^2, x, big"1" // big"10"^40)
        @test isequal(
            glimit(sin(x)^2, x, 1 // 10^6)[1],
            SymbolicUtils.substitute(sin(x)^2, Dict(x => 1 // 10^6))
        )
        tiny = big(1) // big(10)^80
        @test_throws ErrorException glimit(sin(tiny + 1 / x), x, Inf)
        @test_throws ErrorException glimit(sin(x) * sin(tiny + x) / x, x, 0)
        @test_throws ErrorException glimit(1 - cos(x), x, big(1) // big(10)^40)
        @test glimit(sin(x) + 2, x, 0)[1] == 2
        @test_throws ErrorException glimit(Inf * sin(x), x, 0)
        @test_throws ErrorException glimit((1 // 0) * sin(x), x, 0)
        @test_throws ErrorException glimit(atan(x), x, 1 // 0)
        @test_throws MethodError glimit(sin(x), x, SymbolicUtils.Const{SymbolicUtils.SymReal}(Inf))
    end

    @testset "symbol identity is preserved" begin
        @syms π::Real
        r = glimit(π * x, x, 1)[1]
        @test r === π
        @test isequal(unwrap_const(SymbolicUtils.substitute(r, Dict(π => 3))), 3)
        @syms im::Real
        @test_throws ErrorException glimit(sin(im) / im, im, 0)
        @test_throws ErrorException glimit(cos(im), im, 0)
    end

    @testset "opt-in agrees with the native results" begin
        @test glimit(exp(x + exp(-x)) - exp(x), x, Inf)[1] == 1
        @test glimit(x^7 / exp(x), x, Inf)[1] == 0
        @test glimit(x * exp(x), x, -Inf)[1] == 0
        @test glimit(1 / x, x, 0, :left)[1] == -Inf
        @test glimit(1 / x, x, 0, :right)[1] == Inf
        @test glimit(x + 1, x, 0)[1] == 1
    end

    @testset "limits that do not exist" begin
        @test_throws ArgumentError glimit(1 / x, x, 0)
        @test_throws ArgumentError glimit(sin(x), x, Inf)
        @test_throws ArgumentError glimit(sin(1 / x), x, 0)
    end

    @testset "argument validation is unchanged" begin
        @test_throws ArgumentError limit(x, x, 0, :up)
        @test_throws ArgumentError limit(x^2, x, Inf, :right)
        @test_throws ArgumentError glimit(x, x, 0, :up)
        @test_throws ArgumentError glimit(x, x + 1, 0)
        @test_throws ArgumentError glimit(x^2, x, Inf, :right)
        @test_throws ArgumentError glimit(x^2, x, -Inf, :left)
    end

    @testset "undecided limits fall back to the native algorithm" begin
        # The native algorithm reports whichever of sin/cos it meets first, which
        # depends on term ordering and differs across Julia and SymbolicUtils versions.
        @test_throws r"Not implemented: (sin|cos)" glimit(sin(x)^2 + cos(x)^2, x, Inf)
    end
end
