using SymbolicLimits, SymbolicUtils
using SpecialFunctions: erf
using Test

let
    @syms x::Real h::Real
    @test limit(exp(x + exp(-x)) - exp(x), x, Inf)[1] == 1
    @test limit(x^7 / exp(x), x, Inf)[1] == 0
    @test limit((acos(h) - SymbolicUtils.term(acos, 0)) / h, h, 0, :right) == (-1, Set{Any}())
    @test limit(1 / (x^log(log(log(log(1 / x - 1))))), x, 0, :right)[1] == Inf
    value = limit((erf(x - exp(-exp(x))) - erf(x)) * exp(exp(x)) * exp(x^2), x, Inf)[1]
    @test eval(SymbolicUtils.Code.toexpr(value)) ≈ -2 / √π
    @test limit(exp(csc(x)) / exp(cot(x)), x, 0)[1] == 1
    @test limit(exp(x) * (sin(1 / x + exp(-x)) - sin(1 / x)), x, Inf)[1] == 1
    @test limit(log(log(x * exp(x * exp(x)) + 1)) - exp(exp(log(log(x)) + 1 / x)), x, Inf)[1] ==
        0
    @test limit(2exp(-x) / exp(-x), x, 0)[1] == 2
    @test limit(exp(csc(x)) / exp(cot(x)), x, 0)[1] == 1
end
