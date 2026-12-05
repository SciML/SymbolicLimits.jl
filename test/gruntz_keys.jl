using SymbolicLimits, SymbolicUtils
using SymbolicLimits: Gruntz
using Test

@testset "Monomial keys" begin
    a, b = Gruntz.leafatom(:a), Gruntz.leafatom(:b)
    q = Gruntz.Q(1)
    ab = Gruntz.Mono([a => q, b => q])
    ab_again = Gruntz.mono(Dict(b => q, a => q))
    # This single leaf prints like the product of the two leaves.
    one_leaf = Gruntz.Mono([Gruntz.leafatom(Symbol("a^1//1*L:b")) => q])
    a_squared_b = Gruntz.Mono([a => 2q, b => q])
    terms = Dict(ab => 1, one_leaf => 2, a_squared_b => 3)
    @test length(terms) == 3
    @test terms[ab_again] == 1
    @test terms[one_leaf] == 2
    @test terms[a_squared_b] == 3

    product_sum = Gruntz.monoS(ab, q)
    leaf_sum = Gruntz.monoS(one_leaf, q)
    @test length(Set((product_sum, leaf_sum))) == 2
    @test length(Set((Gruntz.Ex(q, product_sum), Gruntz.Ex(q, leaf_sum)))) == 2
end

@testset "Numeric signs and precision" begin
    log_two = Gruntz.funatom(:log, [Gruntz.constS(2)])
    log_three = Gruntz.funatom(:log, [Gruntz.constS(3)])
    below = big"693147180559945309417232121458176568" // big(10)^36
    above = below + 1 // big(10)^36
    positive = Gruntz.subS(Gruntz.atomS(log_two), Gruntz.constS(below))
    negative = Gruntz.subS(Gruntz.atomS(log_two), Gruntz.constS(above))
    well_separated = Gruntz.subS(Gruntz.atomS(log_three), Gruntz.atomS(log_two))
    setprecision(BigFloat, 64) do
        @test Gruntz.low_precision_log_sign(well_separated) == 1
        @test Gruntz.low_precision_log_sign(positive) === nothing
        @test Gruntz.low_precision_log_sign(negative) === nothing
    end
    setprecision(BigFloat, 256) do
        Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, Gruntz.WLEAF) do
            @test Gruntz.csign(positive) == 1
            @test Gruntz.csign(negative) == -1
            @test Gruntz.csign(positive) == 1
            @test Gruntz.numval(log_two) < Gruntz.numval(log_three)
            setprecision(BigFloat, 96) do
                @test precision(Gruntz.numval(log_two)) == 96
            end
            @test precision(Gruntz.numval(log_two)) == 256
        end
    end
end

@testset "Limits with distinct same-named symbols" begin
    @syms x::Real a::Real
    real_x = x
    @syms x::BigFloat
    @test isequal(limit(real_x + x, real_x, 0), (x, Set{Any}()))
    @test isequal(limit(real_x + x, x, 0), (real_x, Set{Any}()))

    for (p, expected) in ((3, 5), (7, 7), (3, 5))
        @test limit((p^real_x + 5^real_x)^(1 / real_x), real_x, Inf) == (expected, Set{Any}())
    end
    for p in (a, x, a)
        @test isequal(limit(sin(p * real_x) / real_x, real_x, 0), (p, Set{Any}()))
    end
end

@testset "Limit sign near numerical cancellation" begin
    @syms x::Real
    t(n) = SymbolicUtils.term(log, n; type = Real)
    c = big"722211217755809866618217" // big"302231454903657293676544"
    logs = t(10) - t(11) + t(12)
    for bits in (80, 256)
        setprecision(BigFloat, bits) do
            @test limit(x * (logs - c), x, Inf) == (Inf, Set{Any}())
            near_zero = Gruntz.from_term(logs - c)
            @test Gruntz.zerostate(near_zero) === false
            @test Gruntz.zerostate(Gruntz.from_term(t(30) - t(10) - t(3))) === true
        end
    end
end

@testset "Nested limit signs near numerical cancellation" begin
    @syms x::Real
    t(f, args...) = SymbolicUtils.term(f, args...; type = Real)
    c = big"722211217755809866618217" // big"302231454903657293676544"
    logs = t(log, 10) - t(log, 11) + t(log, 12)
    fine_step = 1 // big(2)^128
    fine_cutoff = setprecision(BigFloat, 512) do
        floor(BigInt, log(BigFloat(120) / 11) / fine_step) * fine_step
    end
    near_zero = (
        (128, c, 1 // big(2)^81),
        (256, fine_cutoff, fine_step),
    )
    if VERSION >= v"1.12"
        near_zero = ((80, c, 1 // big(2)^81), (128, fine_cutoff, fine_step), near_zero...)
    end
    cases = (
        ("sine", u -> t(sin, u)),
        ("logarithm", u -> t(log, 1 + u)),
        ("exponential", u -> t(exp, t(sin, u)) - 1),
        ("power", u -> t(^, 1 + t(sin, u), 1 // 2) - 1),
    )
    setprecision(BigFloat, 80) do
        @test limit(x * t(sin, logs - c), x, Inf) == (Inf, Set{Any}())
    end
    for (bits, cutoff, step) in near_zero, (offset, expected) in ((0, Inf), (step, -Inf))
        setprecision(BigFloat, bits) do
            for (name, f) in cases
                @testset "$name at $bits bits, expected $expected" begin
                    coefficient = f(logs - (cutoff + offset))
                    @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
                    @test Gruntz.zerostate(Gruntz.from_term(coefficient)) === false
                end
            end
        end
    end
    setprecision(BigFloat, 128) do
        residual = Gruntz.from_term(logs - c)
        values = map((0, 64, 256)) do capacity
            terms = sizehint!(Dict{Gruntz.Mono, Gruntz.Q}(), capacity)
            merge!(terms, residual.t)
            atom = Gruntz.funatom(:sin, [Gruntz.Sum(terms)])
            return Gruntz.numval(atom)
        end
        @test values[1] == values[2] == values[3] > 0
    end
end

@static if VERSION >= v"1.12"
    @testset "Zero decision after rounding to zero" begin
        rounded_log_two = big"837963523372001241319908" // big(2)^80
        residual = Gruntz.from_term(SymbolicUtils.term(log, 2; type = Real) - rounded_log_two)
        setprecision(BigFloat, 80) do
            @test iszero(Gruntz.numval(residual))
            @test Gruntz.zerostate(residual) === false
        end
    end
end

@testset "Linear assumptions with a shared variable" begin
    ids = (2, 1, 3, 4, 5, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31)
    for order in (ids, reverse(ids))
        signs = Pair{Any, Symbol}[]
        for i in order
            a = Symbol(:a, i)
            push!(signs, :($a + h) => :positive, :($a + h - 1) => :negative)
        end
        push!(signs, :h => :positive, :k => :positive)
        @test Gruntz.gruntz_limit(:((h + k) * x), :x, Inf; signs) == Inf
    end
end
