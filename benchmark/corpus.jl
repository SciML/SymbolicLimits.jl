# Warm times of `limit`, or of GruntzLimit.jl's `gruntz_limit`, over the cases of corpus.tsv.
#
#     julia --project=<env> benchmark/corpus.jl [SymbolicLimits|GruntzLimit] [out.tsv]
#
# <env> has the measured package, SymbolicUtils, SpecialFunctions and BenchmarkTools. For
# each case the output file gets its number, the time in ms (the minimum of up to 35 samples
# in one second, after a first call) and the result or error.
#
# The expressions are evaluated as Julia code, as for the published times, so exp(1) in case
# 67, π/4 in case 92 and π/2 in case 93 are `Float64` numbers. `limit` reads these exactly,
# and its results there are not those at the exact constants.
using BenchmarkTools, DelimitedFiles, SpecialFunctions, SymbolicUtils

const PACKAGE = Symbol(get(ARGS, 1, "SymbolicLimits"))
PACKAGE in (:SymbolicLimits, :GruntzLimit) || error("unknown package $PACKAGE")
@eval using $PACKAGE

@syms x::Real a::Real b::Real

function solve(f, point, side)
    return try
        if side === :both && point isa Real && isinf(point)
            PACKAGE === :SymbolicLimits ? limit(f, x, point) : gruntz_limit(f, x, point)
        elseif PACKAGE === :SymbolicLimits
            limit(f, x, point, (; both = :both, + = :right, - = :left)[side])
        else
            gruntz_limit(f, x, point; dir = side)
        end
    catch err
        err
    end
end

cases = readdlm(joinpath(@__DIR__, "corpus.tsv"), '\t', String; skipstart = 1, quotes = false)
results = map(eachrow(cases)) do (id, expression, point, side)
    f, p, s = eval(Meta.parse(expression)), eval(Meta.parse(point)), Symbol(side)
    value = solve(f, p, s)
    trial = @benchmark solve($f, $p, $s) samples = 35 evals = 1 seconds = 1
    text = value isa Exception ? sprint(showerror, value) : string(value)
    (; id, ms = minimum(trial.times) / 1.0e6, failed = value isa Exception, text)
end

times = getfield.(results, :ms)
sorted = sort(times)
println(PACKAGE, ": ", length(times), " cases, ", count(r -> r.failed, results), " errors")
println("median ", round(sorted[cld(end, 2)]; sigdigits = 4), " ms, sum ", round(sum(times); sigdigits = 4), " ms")
if length(ARGS) > 1
    open(ARGS[2], "w") do io
        foreach(r -> println(io, r.id, '\t', r.ms, '\t', escape_string(r.text)), results)
    end
end
