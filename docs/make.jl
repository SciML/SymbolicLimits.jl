using SymbolicLimits
using Documenter

DocMeta.setdocmeta!(SymbolicLimits, :DocTestSetup, :(using SymbolicLimits, SymbolicUtils); recursive = true)

makedocs(;
    modules = [SymbolicLimits],
    authors = "Lilith Orion Hafner <lilithhafner@gmail.com> and contributors",
    checkdocs = :exports,
    repo = "https://github.com/SciML/SymbolicLimits.jl/blob/{commit}{path}#{line}",
    sitename = "SymbolicLimits.jl",
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://docs.sciml.ai/SymbolicLimits/stable/",
        edit_link = "main",
        assets = String[]
    ),
    pages = [
        "Home" => "index.md",
        "Opt-in Gruntz backend" => "gruntz.md",
    ]
)

deploydocs(;
    repo = "github.com/SciML/SymbolicLimits.jl",
    devbranch = "main"
)
