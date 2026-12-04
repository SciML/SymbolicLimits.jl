using SymbolicLimits, SymbolicUtils
using TermInterface: arguments, iscall, operation
using Test

let
    @syms x::Real h::Real
    @test limit(exp(x + exp(-x)) - exp(x), x, Inf)[1] == 1
    @test limit(x^7 / exp(x), x, Inf)[1] == 0
    @test_broken limit((arccos(x + h) - arccos(x)) / h, h, 0, :right)[1] == _unknown_
    @test_broken limit(1 / (x^log(log(log(log(1 / x - 1))))), x, 0, :right)[1] == Inf
    @test_broken limit((erf(x - exp(-exp(x))) - erf(x)) * exp(exp(x)) * exp(x^2), x, Inf)[1] ≈
        -2 / √π
    @test_broken limit(exp(csc(x)) / exp(cot(x)), x, 0)[1] == 1
    @test_broken limit(exp(x) * (sin(1 / x + exp(-x)) - sin(1 / x)), x, Inf)[1] == 1
    @test limit(log(log(x * exp(x * exp(x)) + 1)) - exp(exp(log(log(x)) + 1 / x)), x, Inf)[1] ==
        0
    @test limit(2exp(-x) / exp(-x), x, 0)[1] == 2
    @test_broken limit(exp(csc(x)) / exp(cot(x)), x, 0)[1] == 1
end

@testset "standalone irrational constant" begin
    @syms x::Real h::Real
    c = SymbolicUtils.term(identity, pi; type = Real)
    @test limit(c, x, Inf)[1] === pi
    @test isequal(limit(c, x, h), (pi, Set()))
    for bits in (128, 256)
        setprecision(BigFloat, bits) do
            point = BigFloat(2)
            for side in (:left, :right, :both)
                @test isequal(limit(c, x, point, side), (pi, Set{Any}()))
            end
        end
    end
end

@testset "irrational constants" begin
    @syms x::Real
    for (expr, point, expected) in (
            (pi * x, Inf, Inf),
            (pi * x, -Inf, -Inf),
            (pi * x, 2, 2pi),
            (x + pi, Inf, Inf),
            (x + pi, -Inf, -Inf),
            (x + pi, 2, 2 + pi),
            (x / pi, Inf, Inf),
            (x / pi, -Inf, -Inf),
            (x / pi, 2, 2 / pi),
            (-pi * x, Inf, -Inf),
            (-pi * x, -Inf, Inf),
            (-pi * x, 2, -2pi),
            (pi * x, 0, 0),
            (MathConstants.e * x, Inf, Inf),
        )
        @testset "$expr at $point" begin
            @test limit(expr, x, point)[1] == expected
        end
    end
end

function retains_irrational(expr)
    iscall(expr) || return false
    args = arguments(expr)
    return (operation(expr) === identity && SymbolicUtils.unwrap_const(only(args)) isa AbstractIrrational) ||
        any(retains_irrational, args)
end

@testset "unsupported irrational combinations" begin
    @syms x::Real
    rounded_pi = Float64(pi)
    mixed = pi * x - rounded_pi * x
    e = MathConstants.e
    unsupported = ArgumentError("This combination of an irrational constant and other terms is not supported")
    for expr in (
            mixed,
            pi * x - rationalize(BigInt, rounded_pi; tol = 0) * x,
            pi * x - BigFloat(pi) * x,
            pi * x - Float32(pi) * x,
            e * x - Float64(e) * x,
            1 + mixed,
            mixed / x,
            exp(mixed),
            log(1 + mixed),
            exp(pi * x) / exp(rounded_pi * x),
        )
        retains_irrational(expr) || continue
        @testset "$expr" begin
            for point in (Inf, -Inf, 2)
                @test_throws unsupported limit(expr, x, point)
            end
        end
    end
    expr = x - rounded_pi
    shifted = SymbolicUtils.substitute(expr, Dict(x => pi + 1 / x))
    if retains_irrational(shifted)
        @test_throws unsupported limit(expr, x, pi, :right)
    end
end

@testset "direct wrapped irrational limits" begin
    @syms x::Real
    c = SymbolicUtils.term(identity, pi; type = Real)
    cases = ((pi * x, *, x, c), (x + pi, +, x, c), (x / pi, /, x, c), (pi / x, /, c, x))
    for (natural, op, a, b) in cases
        expr = retains_irrational(natural) ? natural : SymbolicUtils.term(op, a, b; type = Real)
        evaluate(point) = a === x ? op(point, pi) : pi / point
        for point in (Float16(2), Float32(2), 2.0, 2, 2 // 3, pi), side in (:left, :right, :both)
            expected = evaluate(point)
            @test begin
                value, assumptions = limit(expr, x, point, side)
                typeof(value) === typeof(expected) && isequal(value, expected) && isempty(assumptions)
            end
        end
        for bits in (128, 256)
            setprecision(BigFloat, bits) do
                for point in (BigFloat(2), BigFloat(3; precision = 192)), side in (:left, :right, :both)
                    expected = evaluate(point)
                    @test begin
                        value, assumptions = limit(expr, x, point, side)
                        value isa BigFloat && precision(value) == precision(expected) &&
                            isequal(value, expected) && isempty(assumptions)
                    end
                end
            end
        end
    end

    expr = retains_irrational(x + pi) ? x + pi : SymbolicUtils.term(+, x, c; type = Real)
    for point in (-2, -Float64(pi)), side in (:left, :right, :both)
        @test isequal(limit(expr, x, point, side)[1], point + pi)
    end
    point = floatmax(Float64)
    @test isequal(limit(SymbolicUtils.term(*, x, c; type = Real), x, point)[1], point * pi)
end

@testset "wrapped irrational limit assumptions" begin
    @syms x::Real h::Real
    c = SymbolicUtils.term(identity, pi; type = Real)
    product(v) = SymbolicUtils.term(*, v, c; type = Real)
    affine(v) = SymbolicUtils.term(+, v, c; type = Real)
    quotient(a, b) = SymbolicUtils.term(/, a, b; type = Real)
    nonzero = SymbolicUtils.term(!=, h, 0; type = Bool)
    for (expr, expected) in (
            (product(x), (product(h), Set{Any}())),
            (affine(x), (affine(h), Set{Any}())),
            (x / c, (quotient(h, c), Set{Any}())),
            (c / x, (quotient(c, h), Set{Any}([nonzero]))),
        )
        for side in (:left, :right, :both)
            @test isequal(limit(expr, x, h, side), expected)
        end
    end
end
