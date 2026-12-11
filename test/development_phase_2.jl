using SymbolicLimits, SymbolicUtils
using Test

let
    @syms x::Real ω::Real
    @test limit(-1 / x, x, Inf)[1] == 0
    @test limit(-x / log(x), x, Inf)[1] === -Inf
    @test limit(x / exp(x), x, Inf)[1] == 0
    @test limit(1 / (exp(exp(-x)) - 1), x, Inf)[1] === Inf
    @test limit(exp(x + exp(-x)) - exp(x), x, Inf)[1] == 1
    @test limit(x^7 / exp(x), x, Inf)[1] == 0
    @test limit(x^70000 / exp(x), x, Inf)[1] == 0
    @test limit(log(x / exp(-x)) - x - log(x), x, Inf)[1] == 0
    @test limit(ω * (1 / ω), ω, 0)[1] == 1
    @test limit(x^2 / (x^2 + log(x)), x, Inf)[1] == 1
    @test limit((exp(ω) - 1 - ω) / ω^2, ω, 0)[1] == 1 // 2
    @test limit((1.0 - exp(-x + exp(log(x)))) * exp(x), x, Inf)[1] == 0
    @test limit(x + log(x) - exp(exp(1 / x + log(log(x)))), x, Inf)[1] == 0
    @test limit(log(log(x * exp(x * exp(x)) + 1)) - exp(exp(log(log(x)) + 1 / x)), x, Inf)[1] == 0
end
