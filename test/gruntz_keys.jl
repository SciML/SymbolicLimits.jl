using SpecialFunctions: besselj, sinint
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

@testset "Terms grouped by variable factors" begin
    x, w, a, b = Gruntz.leafatom.((:x, :w, :a, :b))
    s = Gruntz.from_term(:(a * x^2 + b * x^2 + 3 * x^2 + a * x * w + 2 * a + 5))
    original = copy(s.t)
    groups = Gruntz.group_terms(in((x, w)), s)
    @test s.t == original
    mono(ps...) = Gruntz.mono(Dict{Gruntz.Atom, Gruntz.Q}(ps...))
    @test groups == Dict(
        mono(x => 2) => Gruntz.from_term(:(a + b + 3)),
        mono(x => 1, w => 1) => Gruntz.from_term(:a),
        Gruntz.ONEMONO => Gruntz.from_term(:(2 * a + 5)),
    )
    # log(6) - log(2) - log(3) is 0, but its terms do not cancel by themselves.
    zero_sum = Gruntz.from_term(:(log(30) - log(3) - log(10)))
    xs, ws = Gruntz.atomS(x), Gruntz.atomS(w)
    with_zero = Gruntz.addS(Gruntz.mulS(zero_sum, Gruntz.mulS(xs, xs)), Gruntz.from_term(:(a * x + b * x)))
    Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, x) do
        @test Gruntz.drop_zero_groups(with_zero, w, x) == Gruntz.from_term(:(a * x + b * x))
        @test Gruntz.drop_zero_groups(s, w, x) === s
    end
    Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), true, x) do
        @test Gruntz.numzero(Gruntz.mulS(zero_sum, Gruntz.addS(xs, ws)), x)
        @test !Gruntz.numzero(Gruntz.addS(Gruntz.mulS(zero_sum, xs), Gruntz.from_term(:(2 * x^2))), x)
        @test_throws Gruntz.NeedSign Gruntz.numzero(Gruntz.from_term(:(a * x + b * x)), x)
    end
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
        log_two_down = setrounding(() -> Gruntz.constant_bounds(log_two), BigFloat, RoundDown)
        Gruntz.with_context(Gruntz.Cond[], Dict{String, Gruntz.Sum}(), false, Gruntz.WLEAF) do
            @test Gruntz.csign(positive) == 1
            @test Gruntz.csign(negative) == -1
            @test Gruntz.csign(positive) == 1
            log_two_bounds = Gruntz.constant_bounds(log_two)
            @test last(log_two_bounds) < first(Gruntz.constant_bounds(log_three))
            @test Gruntz.constant_bounds(log_two) === log_two_bounds
            setprecision(BigFloat, 96) do
                lo, hi = Gruntz.constant_bounds(log_two)
                @test lo <= log(BigFloat(2)) <= hi
                @test precision(lo) == precision(hi) == 96
            end
            setrounding(BigFloat, RoundDown) do
                @test Gruntz.constant_bounds(log_two) == log_two_down
                # The endpoints do not depend on the rounding mode, so only a new pair shows
                # that the cached one was not used.
                @test Gruntz.constant_bounds(log_two) !== log_two_bounds
            end
            @test Gruntz.constant_bounds(log_two) === log_two_bounds
            @test precision(first(log_two_bounds)) == 256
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
            near_zero = Gruntz.from_term(logs - c)
            @test limit(x * (logs - c), x, Inf) == (Inf, Set{Any}())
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
    cases = (
        ("sine", u -> t(sin, u)),
        ("logarithm", u -> t(log, 1 + u)),
        ("exponential", u -> t(exp, t(sin, u)) - 1),
        ("power", u -> t(^, 1 + t(sin, u), 1 // 2) - 1),
    )
    for (bits, cutoff, step) in near_zero, offset in (0, step)
        reference = setprecision(BigFloat, 512) do
            log(BigFloat(120) / 11) - BigFloat(cutoff + offset)
        end
        @test sign(reference) == (iszero(offset) ? 1 : -1)
        expected = copysign(Inf, reference)
        setprecision(BigFloat, bits) do
            for (name, f) in cases
                @testset "$name at $bits bits, offset $offset" begin
                    coefficient = f(logs - (cutoff + offset))
                    constant = Gruntz.from_term(coefficient)
                    @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
                    @test Gruntz.csign(constant) == Int(sign(expected))
                    @test Gruntz.zerostate(constant) === false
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
            @test Gruntz.bounds_sign(Gruntz.constant_bounds(atom)) == 1
        end
    end
end

@testset "Zero decision near a rounded constant" begin
    rounded_log_two = big"837963523372001241319908" // big(2)^80
    residual = Gruntz.from_term(SymbolicUtils.term(log, 2; type = Real) - rounded_log_two)
    setprecision(BigFloat, 80) do
        lo, hi = Gruntz.constant_bounds(residual)
        @test lo <= 0 <= hi
        @test Gruntz.zerostate(residual) === false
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
    sign_error = r"Cannot compute the limit: cannot resolve the sign of a numerical residual"
    floor_error = r"Cannot compute the limit: cannot resolve the integer boundary of floor"
    cases = Tuple{Int, String, Function, Any, Union{Float64, Regex}}[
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
    # The first residual is below 2^-600, past the 512-bit refinement. A Bessel J of
    # irrational order has no certified bounds.
    below_refinement = logs - setprecision(BigFloat, 1024) do
        return floor(BigInt, log(BigFloat(50) / 3) * BigFloat(2)^600) // big(2)^600
    end
    uncertified = raw(besselj, raw(log, 2), 1 // 3)
    for bits in (80, 128, 256), op in (floor, ceil, identity)
        push!(cases, (bits, "below 512 bits", op, below_refinement, sign_error))
        push!(cases, (bits, "uncertified", op, uncertified, op === identity ? sign_error : floor_error))
    end
    for (bits, name, op, residual, expected) in cases
        @testset "$op at $bits bits ($name)" begin
            setprecision(BigFloat, bits) do
                coefficient = op === floor ? 2 * raw(floor, 1 + residual) - 1 :
                    op === ceil ? 2 * raw(ceil, 1 + residual) - 3 : residual
                if expected isa Regex
                    @test_throws expected limit(x * coefficient, x, Inf)
                else
                    @test limit(x * coefficient, x, Inf) == (expected, Set{Any}())
                end
                if op === identity
                    constant = Gruntz.from_term(residual)
                    if expected isa Regex
                        @test_throws Gruntz.GruntzError Gruntz.csign(constant)
                        @test_throws Gruntz.GruntzError Gruntz.zerostate(constant)
                    else
                        @test Gruntz.csign(constant) == Int(sign(expected))
                        @test Gruntz.zerostate(constant) === false
                    end
                end
            end
        end
    end
end
