import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.RealScalars

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Invariant convex sets and half-spaces" =>
%%%
htmlSplit := .never
%%%

Throughout this chapter $`X` is a Banach space over $`\mathbb F = \mathbb R` or $`\mathbb C` and
$`S \in \mathcal B(X)`. On a real space the real parts below are omitted. The equivalence of (ii) and
(iii) in the next lemma, for a single vector $`x`, is the Hahn–Banach characterization of
convex-cyclic vectors of {citet BBF16}[].

{blueprint_decl convex_basic}

In Lean, the conditions (ii) and (iii) are `CondII` and `CondIII`.

For (i) $`\Rightarrow` (ii), the closure of $`\operatorname{conv}\mathcal O_S(x)` is a closed
invariant convex set containing $`x \ne 0`, so it is $`X`.

In Lean: {name}`closure_convexHull_orbit_invariant`, {name}`convex_basic_i_ii`.

{docstring closure_convexHull_orbit_invariant}

{docstring convex_basic_i_ii}

For (ii) $`\Rightarrow` (iii), if $`\operatorname{Re}\langle S^nx, x^* \rangle \le c` for all $`n`,
then $`\operatorname{Re} x^* \le c` on the closure of $`\operatorname{conv}\mathcal O_S(x)`, which is
therefore not $`X`.

In Lean: {name}`convex_basic_ii_iii`.

{docstring convex_basic_ii_iii}

For (iii) $`\Rightarrow` (i), let $`C` be a closed invariant convex set other than $`\emptyset`,
$`\{0\}` and $`X`, and pick $`x \in C \setminus \{0\}`. The Hahn–Banach separation theorem, applied to
$`C` and a point outside $`C`, gives $`x^* \ne 0` and $`c` with $`\operatorname{Re} x^* \le c` on
$`C`, hence on the orbit of $`x`.

In Lean: {name}`convex_basic_iii_i`.

{docstring convex_basic_iii_i}

{blueprint_decl necessary}

The three parts are proved separately. For (a), subspaces are convex, and the line spanned by an
eigenvector is an invariant subspace. The same argument gives injectivity for operators with trivial
lattice, which is used repeatedly below.

In Lean: {name}`necessary_a`, {name}`necessary_a_eigen`, {name}`injective_of_ltriv`.

{docstring necessary_a}

{docstring necessary_a_eigen}

{docstring injective_of_ltriv}

For (b), a bounded orbit has a bounded closed convex hull, which is not $`X`; if $`r(S) < 1`, then
$`S^n \to 0` in norm, and all orbits are bounded.

In Lean: {name}`necessary_b`, {name}`orbit_bounded_of_gelfandRadius_lt_one`, {name}`necessary_b_radius`.

{docstring necessary_b}

{docstring orbit_bounded_of_gelfandRadius_lt_one}

{docstring necessary_b_radius}

For (c), $`\langle S^{*n}x^*, Jx \rangle = \langle S^nx, x^* \rangle`, where $`J : X \to X^{**}` is the
canonical embedding. As $`X` is reflexive, every non-zero element of $`X^{**}` is $`Jx` for some
$`x \ne 0`, so condition (iii) of {bpref "lem:convex-basic"}[] for $`S` gives the same condition for
$`S^*`. For the Hilbert space adjoint,
$`\operatorname{Re}\langle S^{*n}y, x \rangle = \operatorname{Re}\langle S^nx, y \rangle`.

In Lean: {name}`necessary_c`, {name}`necessary_c_hilbert`.

{docstring necessary_c}

{docstring necessary_c_hilbert}

In (a) the restriction to eigenvalues in $`\mathbb F` matters: two times the rotation by $`\pi/2` on
$`\mathbb R^2` has no non-trivial closed invariant convex set, although its complexification has the
eigenvalues $`\pm 2i`.

In Lean: {name}`rot2`, {name}`rotation_example`.

{docstring rot2}

{docstring rotation_example}

Since convexity refers to real convex combinations, invariant convex sets do not see the complex
structure.

{blueprint_decl realification}

In Lean: {name}`ctriv_restrictScalars`, {name}`IsRealStr`, {name}`IsRealStr.nontrivialClosedInvariant`.

{docstring ctriv_restrictScalars}

{docstring IsRealStr}

{docstring IsRealStr.nontrivialClosedInvariant}
