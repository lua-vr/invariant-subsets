import VersoManual

/-! The home page of the blueprint site, with links to the Hyp and Convex blueprints. -/

open Verso.Genre Manual

#doc (Manual) "Invariant subsets: blueprints" =>
%%%
htmlSplit := .never
%%%

This site holds the blueprints of two Lean formalizations in the repository
[lua-vr/invariant-subsets](https://github.com/lua-vr/invariant-subsets). A blueprint connects the
statements of the Lean declarations, given in their docstrings, with prose following the paper,
and shows which statements are formalized.

*[A bounded operator on ℓ² without non-trivial closed invariant subsets](hyp/)*

There is a bounded linear operator $`T` on $`\ell^2 = \ell^2(\mathbb N, \mathbb C)` such that the
orbit $`\{T^nx : n \ge 0\}` of every non-zero vector $`x` is dense. Equivalently, the only closed
subsets $`C \subseteq \ell^2` with $`T(C) \subseteq C` are $`\emptyset`, $`\{0\}` and $`\ell^2`, so
the invariant subset problem on separable infinite-dimensional complex Hilbert space has a negative
answer. The proof builds on a counterexample to the invariant subspace problem on $`\ell^2` and on
the constructions of Read's type of Grivaux and Roginskaya.

[Blueprint](hyp/) · [Dependency graph](hyp/Dependency-Graph/) · [Summary](hyp/Blueprint-Summary/)

*[Invariant convex sets for operators without non-trivial invariant subspaces](convex/)*

This blueprint accompanies the paper of the same title by C. Badea, F. Calderaro, W. Noor and
L. Viana Reis. Let $`Q` be a quasinilpotent operator without non-trivial closed invariant subspaces,
$`w \ne 0` and $`\lambda \notin \mathbb R`. Then $`\lambda(I + wQ)` has no non-trivial closed
invariant convex set if $`|\lambda| > 1`, and also if $`|\lambda| = 1` when $`Q` is super-fast
approximable by nilpotents, as the limit operators of towers with super-decay are.

[Blueprint](convex/) · [Dependency graph](convex/Dependency-Graph/) ·
[Summary](convex/Blueprint-Summary/)
