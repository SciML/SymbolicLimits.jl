using SymbolicLimits, SymbolicUtils
using Test

@syms x::Real

@test isnothing(Base.get_extension(SymbolicLimits, :SymbolicLimitsGruntzLimitExt))
@test limit(x + 1, x, 0; gruntz = false)[1] == 1
@test limit(1 / x, x, 0, :left; gruntz = false)[1] == -Inf
@test limit(2, x, 0; gruntz = false) == 2
@test_throws "GruntzLimit" limit(x + 1, x, 0; gruntz = true)
@test_throws "GruntzLimit" limit(sin(x) / x, x, 0; gruntz = true)
@test_throws r"Not implemented: sin" limit(sin(x) / x, x, 0)
