using SpecialFunctions: sinint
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
        @test Gruntz.csign(well_separated) == 1
    end
    setprecision(BigFloat, 256) do
        Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, Gruntz.WLEAF) do
            @test Gruntz.csign(positive) == 1
            @test Gruntz.csign(negative) == -1
            @test Gruntz.csign(positive) == 1
            @test Gruntz.numval(log_two) < Gruntz.numval(log_three)
            setprecision(BigFloat, 96) do
                @test Gruntz.numval(log_two) == log(BigFloat(2))
                @test precision(Gruntz.numval(log_two)) == 96
            end
            setrounding(BigFloat, RoundDown) do
                @test Gruntz.numval(log_two) == log(BigFloat(2))
            end
            @test Gruntz.numval(log_two) == log(BigFloat(2))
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
        (80, c, 1 // big(2)^81),
        (128, c, 1 // big(2)^81),
        (128, fine_cutoff, fine_step),
        (256, fine_cutoff, fine_step),
    )
    function reference_value(s::Gruntz.Sum)
        total = BigFloat(0)
        for (m, c) in s.t
            term = BigFloat(numerator(c)) / BigFloat(denominator(c))
            for (a, e) in m.fs
                v = reference_value(only(a.args))
                value = a.kind === :base ? v : getproperty(Base, a.head)(v)
                term *= value^(BigFloat(numerator(e)) / BigFloat(denominator(e)))
            end
            total += term
        end
        return total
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
    for (bits, cutoff, step) in near_zero, offset in (0, step)
        setprecision(BigFloat, bits) do
            for (name, f) in cases
                @testset "$name at $bits bits, offset $offset" begin
                    coefficient = f(logs - (cutoff + offset))
                    constant = Gruntz.from_term(coefficient)
                    value = reference_value(constant)
                    @test isequal(Gruntz.numval(constant), value)
                    if abs(value) < big"1e-60"
                        @test_throws ErrorException("Cannot compute the limit: cannot resolve the sign of a numerical residual") limit(x * coefficient, x, Inf)
                        @test_throws Gruntz.GruntzError Gruntz.zerostate(constant)
                    else
                        @test limit(x * coefficient, x, Inf) == (copysign(Inf, value), Set{Any}())
                        @test Gruntz.zerostate(constant) === false
                    end
                end
            end
        end
    end
    setprecision(BigFloat, 128) do
        residual = Gruntz.from_term(logs - c)
        for capacity in (0, 64, 256)
            terms = sizehint!(Dict{Gruntz.Mono, Gruntz.Q}(), capacity)
            merge!(terms, residual.t)
            atom = Gruntz.funatom(:sin, [Gruntz.Sum(terms)])
            @test Gruntz.numval(atom) == sin(reference_value(Gruntz.Sum(terms))) > 0
        end
    end
end

@testset "Zero decision after rounding to zero" begin
    rounded_log_two = big"837963523372001241319908" // big(2)^80
    residual = Gruntz.from_term(SymbolicUtils.term(log, 2; type = Real) - rounded_log_two)
    setprecision(BigFloat, 80) do
        @test iszero(Gruntz.numval(residual))
        @test_throws Gruntz.GruntzError Gruntz.zerostate(residual)
    end
end

@testset "Near-cancelling constants at sign and integer boundaries" begin
    @syms x::Real
    raw(f, args...) = SymbolicUtils.term(f, args...; type = Real)
    floor_cutoff = big"957354057819839171869238637982269431267" // big(2)^128
    floor_residual = raw(log, 10) - raw(log, 3) + raw(log, 5) - floor_cutoff
    mixed_cutoff = -big"230445874475122216649853" // big(2)^81
    mixed_residual = raw(log, 2) - raw(log, 11) + raw(log, 5) - mixed_cutoff +
        raw(sinint, 1 // big(2)^82)
    cases = Tuple{Int, String, Function, Any, Float64}[
        (128, "floor review case", floor, floor_residual, -Inf),
        (256, "floor review case", floor, floor_residual, -Inf),
        (80, "sign review case", identity, mixed_residual, Inf),
        (256, "sign review case", identity, mixed_residual, Inf),
    ]
    logs = raw(log, 10) - raw(log, 3) + raw(log, 5)
    for bits in (80, 128, 256)
        step = 1 // big(2)^min(bits - 6, 128)
        cutoff = setprecision(BigFloat, 512) do
            return floor(BigInt, log(BigFloat(50) / 3) / step) * step
        end
        for mixed in (false, true), direction in (-1, 1)
            extra = mixed ? raw(sinint, step / 32) : 0
            residual = logs - (cutoff - direction * 2step) + extra
            name = "$(mixed ? "mixed" : "logarithmic"), side $direction"
            for op in (floor, ceil, identity)
                push!(cases, (bits, name, op, residual, direction * Inf))
            end
        end
    end
    for (bits, name, op, residual, expected) in cases
        @testset "$op at $bits bits ($name)" begin
            setprecision(BigFloat, bits) do
                coefficient = op === floor ? 2 * raw(floor, 1 + residual) - 1 :
                    op === ceil ? 2 * raw(ceil, 1 + residual) - 3 : residual
                @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
                if op === identity
                    constant = Gruntz.from_term(residual)
                    @test Gruntz.csign(constant) == Int(sign(expected))
                    @test Gruntz.zerostate(constant) === false
                end
            end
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
