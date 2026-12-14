import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremA

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Functionals which are bounded above on an orbit" =>
%%%
htmlSplit := .never
%%%

# The theorem

The results away from the unit circle rest on the following theorem. Recall that
$`\widetilde E = \{\overline z : z \in E\}` and $`E^{-1} = \{1/z : z \in E\}` for $`E \subset \mathbb C`
with $`0 \notin E`. In Lean, the hypothesis $`(\mathrm P_\mathbb C)` is the structure `PC`.

{blueprint_decl half_bounded}

The hypotheses of part (b) are those of {bpref "thm:A"}[]. In the complex case $`K` contains no real
number, since a real number in $`K` would also lie in $`\widetilde K`. The following lemma gives the
case of a spectrum in a half-plane.

{blueprint_decl half_plane_lemma}

The closed convex hull $`K` of $`E` lies in a closed half-plane $`\{\operatorname{Im} z \le -\delta\}`
with $`\delta > 0`, which gives $`K \cap \widetilde K = \emptyset`. Every point $`z` of
$`\mathbb C \setminus (K \cup \widetilde K)` with $`\operatorname{Im} z < 0` is joined to the real axis
by a horizontal half-line which avoids $`K`, chosen by separating $`z` from $`K`, followed by a
vertical segment far to the left or right; points of the upper half-plane are handled by reflection.
The statement is split into the part about $`E` and the two half-planes, using
$`1/w = \overline w/|w|^2`.

In Lean: {name}`half_plane`, {name}`half_plane_lower`, {name}`half_plane_upper`.

{docstring half_plane}

{docstring half_plane_lower}

{docstring half_plane_upper}

# Pringsheim's theorem, and the proof of the theorem

The proof uses a classical theorem of Pringsheim (Remmert, _Theory of Complex Functions_, p. 235).
Its short proof expands the continuation in a Taylor series at $`R/2`, which converges at
$`R + s` for some $`s > 0`; since all the coefficients are non-negative, the double series may be
rearranged, and gives $`\sum_n c_n(R + s)^n < \infty`, contradicting the definition of $`R`.

{blueprint_decl pringsheim}

It is used in the following form, applied to the series $`\sum_n (M - b_n)z^n`, whose coefficients
are non-negative and which coincides with $`M/(1 - z) - g(z)` near $`0`.

{blueprint_decl pringsheim_use}

In Lean: {name}`radius_claim`.

{docstring radius_claim}

We also need an elementary topological fact: every component of $`\mathbb D \setminus L` meets the
annulus $`\{r < |z| < 1\}`, where $`L \subset \{|z| \le r\}`, since a component which does not meet it
would be open and closed in $`\mathbb C \setminus L` and bounded.

{blueprint_decl topology}

_The complex case._ Write $`\varphi = \operatorname{Re} x^*` and
$`b_n = \operatorname{Re}\langle A^nx, x^* \rangle \le M`, where $`M = 0` in (a). The generating
function
$$`f(z) = \langle (I - zA)^{-1}x, x^* \rangle`
is holomorphic on $`\mathbb C \setminus K` with Taylor coefficients $`\langle A^nx, x^* \rangle`, and
tends to $`0` at infinity because $`A` is invertible.

In Lean: {name}`genFun`, {name}`isUnit_one_sub_smul`, {name}`genFun_hasSum`, {name}`genFun_tendsto_cocompact`.

{docstring genFun}

{docstring isUnit_one_sub_smul}

{docstring genFun_hasSum}

{docstring genFun_tendsto_cocompact}

The function $`g = \frac12(f + f^\#)`, where $`f^\#(z) = \overline{f(\overline z)}`, is holomorphic
on $`G = \mathbb C \setminus (K \cup \widetilde K)`, which contains $`[0, \infty)`, and has the Taylor
coefficients $`b_n`. By {bpref "lem:pringsheim-use"}[], the radius of convergence of
$`\sum_n b_n z^n` is infinite in (a) and at least $`1` in (b). Put $`\Omega = \mathbb C` in (a) and
$`\Omega = \mathbb D` in (b). Since $`\Omega \setminus (K \cup \widetilde K)` is connected (by
hypothesis, respectively by {bpref "lem:topology"}[]), the sum $`g_0` of the series equals $`g` there,
and $`f = 2g_0 - f^\#` extends $`f` holomorphically across $`K`. The resulting entire function tends to
$`0` at infinity, so it vanishes by Liouville's theorem, and all the coefficients
$`\langle A^nx, x^* \rangle` vanish.

In Lean: {name}`glue_liouville`, {name}`core_complex`.

{docstring glue_liouville}

{docstring core_complex}

_The real case._ Here $`f(z) = \varphi_\mathbb C((I - zA_\mathbb C)^{-1}x)` already has the real
Taylor coefficients $`b_n = \varphi(A^nx)`, and $`K = \sigma(A)^{-1}` is symmetric and does not meet
$`[0, \infty)`. The same argument, applied to $`f` itself, shows that $`f` vanishes.

In Lean: {name}`realIci`, {name}`core_real`.

{docstring realIci}

{docstring core_real}

This gives the four cases of the theorem, the complex ones in the stronger form with $`x^*`. In
Lean: `exists_re_eq`, `half_bounded_complex_a`, `half_bounded_complex_b`, `half_bounded_complex_a'`, `half_bounded_complex_b'`, `half_bounded_real_a`, `half_bounded_real_b`.

# Convex hulls of orbits, and the proof of Theorem A

{blueprint_decl hull}

Let $`E` be the closed linear span of the orbit and $`C \subset E` the closed convex cone, respectively
the closed convex hull, generated by the orbit. If $`y \in E \setminus C`, the Hahn–Banach theorem in
$`X` regarded as a real space gives $`\varphi \le M` on $`C` and $`\varphi(y) > M`, where $`M = 0` for
the cone. By {bpref "thm:half-bounded"}[], $`\varphi` vanishes on $`E`; in the complex case this uses
the stronger conclusion $`\langle A^nx, x^* \rangle = 0`, since a real-linear functional vanishing at
the vectors $`A^nx` need not vanish at $`iA^nx`. Hence $`\varphi(y) = 0 \le M`, a contradiction.

In Lean: {name}`hull_of_vanish`, {name}`re_le_zero_of_cone`, {name}`hull_complex_a`, {name}`hull_complex_b`, {name}`hull_real_a`, {name}`hull_real_b`.

{docstring hull_of_vanish}

{docstring re_le_zero_of_cone}

{docstring hull_complex_a}

{docstring hull_complex_b}

{docstring hull_real_a}

{docstring hull_real_b}

The proof of {bpref "thm:A"}[] follows. Part (a) is {bpref "cor:hull"}[](b). For (b), if $`C` is a
non-empty closed invariant convex set, then $`C` contains, with each of its points $`x`, the closed
convex hull of the orbit of $`x`, which is a subspace by (a). So $`C` is a union of subspaces, hence
stable under multiplication by scalars, and, being convex, under addition.

In Lean: {name}`IsClosedConvexInvariant`, {name}`closedConvexInvariant_iff_of_hull`, {name}`real_hyp_of_A`, {name}`theoremA_complex_a`, {name}`theoremA_complex_a_cyclic`, {name}`theoremA_complex_b`, {name}`theoremA_real_a`, {name}`theoremA_real_a_cyclic`, {name}`theoremA_real_b`.

{docstring IsClosedConvexInvariant}

{docstring closedConvexInvariant_iff_of_hull}

{docstring real_hyp_of_A}

{docstring theoremA_complex_a}

{docstring theoremA_complex_a_cyclic}

{docstring theoremA_complex_b}

{docstring theoremA_real_a}

{docstring theoremA_real_a_cyclic}

{docstring theoremA_real_b}

The connectedness of $`\mathbb C \setminus (K \cup \widetilde K)` cannot be replaced by the condition
$`\sigma(A) \cap \widetilde{\sigma(A)} = \emptyset`. The example is a multiplication operator on a
circle $`\Gamma` centred at $`4i`, together with the eigenvalue $`-4i`; the mean value property gives
a real-linear functional which vanishes on the closed convex hull of an orbit but not on its closed
linear span.

In Lean: {name}`opΓ`, {name}`spectrum_opΓ`.

{docstring opΓ}

{docstring spectrum_opΓ}

{blueprint_decl connectedness_example}

# An operator-norm version

Applied to the left multiplication $`L_A : B \mapsto AB` on $`\mathcal B(X)` and the vector $`I`,
whose orbit is $`\{A^n : n \ge 0\}`, the corollary gives a statement in the operator norm. The
hypotheses carry over because $`\sigma(L_A) \subset \sigma(A)`; in the real case this goes through
the isomorphism $`\mathcal B(X)_\mathbb C \cong \mathcal B(X_\mathbb C)`.

{blueprint_decl norm_hull}

In Lean: {name}`lmul`, {name}`σℝ_lmul_subset`, {name}`norm_hull_complex`, {name}`norm_hull_real`.

{docstring lmul}

{docstring σℝ_lmul_subset}

{docstring norm_hull_complex}

{docstring norm_hull_real}

For multiplication operators this contains a convex Stone–Weierstrass theorem; for intervals it is
the sufficiency part of the theorem of {citet FM15}[], by which the convex
polynomials are dense in $`C([a, b])` if and only if $`b < -1`.

In Lean: {name}`not_mem_σℝ_of_isUnit`, {name}`convex_stone_weierstrass`.

{docstring not_mem_σℝ_of_isUnit}

{docstring convex_stone_weierstrass}
