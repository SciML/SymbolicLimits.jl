using SymbolicLimits, SymbolicUtils
using Test

# `identity` is a term the series expansion does not implement, so a limit that held
# one around a part depending on the variable threw "Not implemented: identity".
# See issue #96.

@syms x::Real
wrapped(op, args...; type = Real) = SymbolicUtils.term(op, args...; type)
# A limit can come back as a symbolic number; compare the scalar it holds.
scalar(v) = v isa SymbolicUtils.BasicSymbolic ? SymbolicUtils.unwrap_const(v) : v
wraps_identity(ex) = SymbolicUtils.iscall(ex) &&
    (SymbolicUtils.operation(ex) === identity || any(wraps_identity, SymbolicUtils.arguments(ex)))

@testset "identity around a variable-dependent part" begin
    @test scalar(first(limit(wrapped(identity, exp(-x)) / exp(-x), x, Inf))) == 1
    @test scalar(first(limit(wrapped(identity, x) / x, x, Inf))) == 1
    @test scalar(first(limit(wrapped(identity, exp(-x)), x, Inf))) == 0
    @test scalar(first(limit(wrapped(identity, exp(-x)) + exp(-x), x, Inf))) == 0
    @test scalar(first(limit(wrapped(identity, exp(x)), x, Inf))) == Inf
end

@testset "an identity that wraps a constant keeps its wrapper" begin
    c = wrapped(identity, pi)
    @test wraps_identity(c)
    @test scalar(first(limit(c, x, Inf))) == pi
end
