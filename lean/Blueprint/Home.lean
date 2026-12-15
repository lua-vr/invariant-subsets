import VersoManual

/-! The home page of the blueprint site, with links to the Convex and Subset blueprints. -/

open Verso.Genre Manual

#doc (Manual) "Invariant subsets: blueprints" =>
%%%
htmlSplit := .never
%%%

*[Invariant convex sets for operators without non-trivial invariant subspaces](convex/)*

Catalin Badea, Francisco Calderaro, Waleed Noor, Lua Viana Reis

If the spectrum of an operator lies outside the closed unit disc and in one of the two open
half-planes bounded by the real axis, then the closed convex hull of each of its orbits is a linear
subspace. In particular, for every operator $`B` on a complex Banach space and every $`c>r(B)+1`,
where $`r(B)` is the spectral radius of $`B`, the non-empty closed invariant convex sets of $`B+icI`
are the closed invariant subspaces of $`B`; thus the invariant subspace problem can be stated in
terms of convex sets. This argument, based on Pringsheim's theorem, fails on the unit circle.
Combining Poisson averages of orbits with Markov's inequality for polynomials, we show that if $`Q`
has no non-trivial closed invariant subspace and $`\liminf_{d\to\infty}d^2\lVert Q^d\rVert^{1/d}=0`,
then $`\lambda(I+wQ)` has no non-trivial closed invariant convex set for every non-real $`\lambda`
with $`|\lambda|\ge1` and every $`w\ne0`. Such quasinilpotent operators $`Q` can be constructed
using the coupled-block construction; for real towers and real $`w` this range of $`\lambda` is
sharp. On the unit circle we determine the closed convex hulls of the orbits.

[Blueprint](convex/) · [Dependency graph](convex/Dependency-Graph/) ·
[Summary](convex/Blueprint-Summary/)

*[A Hilbert space counterexample to the invariant subset problem](subset/)*

Catalin Badea, Francisco Calderaro, Waleed Noor, Lua Viana Reis

We construct a bounded linear operator $`T` on (separable, infinite-dimensional, complex) Hilbert
space such that every non-zero vector is hypercyclic for both $`T` and $`T^*`. The norm of $`T` can
be chosen arbitrarily close to one. We also describe further properties of the iterates of $`T` and
$`T^*`, as well as the spectrum and essential spectrum of $`T`. The proof is based on a modification
of the recent coupled-block construction yielding a counterexample to the invariant subspace
problem.

[Blueprint](subset/) · [Dependency graph](subset/Dependency-Graph/) ·
[Summary](subset/Blueprint-Summary/)
