using SymbolicLimits, SymbolicUtils
using Test

let
    @syms x::Real y::Real ω::Real
    # Check algebraic identities separately from asymptotic decay.
    function exact_zero(expr)
        G = SymbolicLimits.Gruntz
        symbols = Dict{SymbolicUtils.BasicSymbolic, Int}()
        return SymbolicLimits.with(SymbolicLimits._GRUNTZ_SYMBOLS => symbols) do
            G.with_context(G.Cond[], Dict{String, G.Sum}(), false, G.leafatom(x)) do
                residual = G.from_term(expr)
                iszero(residual) || G.ident_zero(residual)
            end
        end
    end
    vanishes(expr) = limit(expr * exp(x), x, Inf)[1] == 0

    @test vanishes(exp(-2x))
    @test !exact_zero(exp(-2x))
    @test exact_zero(x * (x + y) - x - x * y + x - x * (x + 1) + x)
    @test exact_zero(exp((x + 1) * x - x * x - x) - 1)
    @test vanishes(x * (x + y) - x - x * y + x - x * (x + 1) + x)
    @test vanishes(exp((x + 1) * x - x * x - x) - 1)

    @test limit(x^2 / x^2, x, 0)[1] == 1
    @test limit(x^2 / x, x, 0)[1] == 0
    @test limit(log(exp(x)) / x, x, 0)[1] == 1
    @test limit(log(exp(x)), x, 0)[1] == 0
    @test limit((log(exp(x)) - x) / x^2, x, 0)[1] == 0

    # exp(x + exp(-x)) rewritten in terms of ω = exp(-x) is exp(ω)/ω.
    @test vanishes(exp(x + exp(-x)) - exp(exp(-x)) / exp(-x))
    @test limit(exp(ω) / ω - 1 / ω, ω, 0)[1] == 1

    # Leading exponent and the following series coefficients at zero.
    for (expr, lead, coefficients) in ((x, 1, (1, 0)), (x^2, 2, (1, 0)), (x^2 + x, 1, (1, 1)))
        @test limit(expr / x^(lead - 1), x, 0)[1] == 0
        @test limit(expr / x^lead, x, 0)[1] == coefficients[1]
        @test limit((expr - coefficients[1] * x^lead) / x^(lead + 1), x, 0)[1] == coefficients[2]
    end

    @test limit(x^100 / exp(x), x, Inf)[1] == 0
    @test limit((x + 2(x + 1)) / x, x, Inf)[1] == 3

    for (expr, simplified) in (
            (log(exp(x)), x), (exp(log(x)), x), (log(exp(log(x))), log(x)),
            (log(exp(1 + x)), 1 + x), (log(log(exp(exp(x)))), x), (log(exp(log(exp(x)))), x),
        )
        @test exact_zero(expr - simplified)
        @test vanishes(expr - simplified)
    end
end
