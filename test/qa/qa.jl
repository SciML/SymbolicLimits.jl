using SciMLTesting, SymbolicLimits

# The Gruntz bounds call MPFR with explicit precision and rounding through the library
# handle of Julia's `BigFloat`, which `Base` does not declare public.
run_qa(
    SymbolicLimits;
    ei_kwargs = (; all_qualified_accesses_are_public = (; ignore = (:MPFR, :libmpfr)))
)
