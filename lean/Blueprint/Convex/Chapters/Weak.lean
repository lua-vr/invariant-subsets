import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.RealScalars
import Convex.TwoHalfSpaces

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

-- TODO: once `Convex/TheoremC.lean` builds past its `#exit`, import `Convex.WeakTower`, write
-- `{bpref "thm:C"}[]` for "Theorem C" and name `Tower.RealStr.weak` after the discussion of
-- $`(R_2)`.

#doc (Manual) "Weakly closed invariant sets and real scalars" =>
%%%
htmlSplit := .never
%%%

# Weakly closed invariant sets

Let $`Q` be a quasinilpotent operator with trivial lattice. Then $`Q^nx \to 0` for every $`x`, so the
closure of the orbit of $`x \ne 0` is the compact countable set $`\{0\} \cup \{Q^nx : n \ge 0\}`,
although its closed linear span is the whole space.

In Lean: {name}`Quasinilpotent.tendsto_pow_apply`, {name}`Quasinilpotent.closure_orbit`.

{docstring Quasinilpotent.tendsto_pow_apply}

{docstring Quasinilpotent.closure_orbit}

The operators of {bpref "cor:B1"}[] and of Theorem C lie between the convex and the hypercyclic
property. To compare them with weak hypercyclicity, let $`H \ne \{0\}` be a complex Hilbert space and
$`S \in \mathcal B(H)`. By {bpref "lem:convex-basic"}[], $`S \in \mathcal C_{\mathrm{triv}}(H)` if
and only if every non-zero orbit meets every _open real half-space_
$`\{u \in H : \operatorname{Re}\langle u, y \rangle > c\}`, where $`y \ne 0` and $`c \in \mathbb R`.
For $`m \ge 1` we say that $`S` has _property_ $`(R_m)` if every non-zero orbit of $`S` meets every
non-empty intersection of $`m` open real half-spaces.

In Lean: {name}`halfSpace`, {name}`HasR`, {name}`IsWeaklyClosed`, {name}`IsWeaklyHypercyclic`, {name}`IsNontrivialWeaklyClosedInvariant`.

{docstring halfSpace}

{docstring HasR}

{docstring IsWeaklyClosed}

{docstring IsWeaklyHypercyclic}

{docstring IsNontrivialWeaklyClosedInvariant}

{blueprint_decl lemma_R}

Part (a) is {bpref "lem:convex-basic"}[](iii). For (b), every finite intersection of open half-spaces
is weakly open, and conversely every non-empty weakly open set contains a non-empty intersection of
$`4m` open half-spaces, since $`\operatorname{Im}\langle u, y \rangle = \operatorname{Re}\langle u, iy
\rangle`. The weak closure of an orbit is a weakly closed invariant set, because $`S` is weakly
continuous.

In Lean: {name}`lemma_R_a`, {name}`hasR_of_weaklyHypercyclic`, {name}`weaklyHypercyclic_of_hasR`, {name}`weakClosure_invariant`, {name}`weaklyHypercyclic_iff_no_weaklyClosed`, {name}`lemma_R_b`.

{docstring lemma_R_a}

{docstring hasR_of_weaklyHypercyclic}

{docstring weaklyHypercyclic_of_hasR}

{docstring weakClosure_invariant}

{docstring weaklyHypercyclic_iff_no_weaklyClosed}

{docstring lemma_R_b}

For operators which come from a real structure there is a simple obstruction to weak
hypercyclicity.

{blueprint_decl real_forms}

Write $`v = p + iq` with $`p, q \in H_\mathbb R`. Then $`v \in E` if and only if $`p` and $`q` are
linearly dependent over $`\mathbb R`, a condition expressed by weakly continuous functions of $`v`; so
$`E` is weakly closed. For orthonormal $`a, b \in H_\mathbb R` put $`X(v) = \langle p, a \rangle`,
$`Y(v) = \langle q, b \rangle`, $`U(v) = \langle p, b \rangle`, $`V(v) = \langle q, a \rangle` and
$`Z = \frac12(U + V)`. On $`E` we have $`XY = UV \le Z^2`, while on the intersection of the half-spaces
$`X - Z > 0`, $`Y - Z > 0`, $`Z > 0` we have $`XY > Z^2`; the intersection contains
$`2a + b + i(a + 2b)`.

In Lean: {name}`realCone`, {name}`threeHalfSpaces`, {name}`realCone_invariant`, {name}`mem_realCone_iff`, {name}`realCone_weaklyClosed`, {name}`realCone_nontrivial`, {name}`threeHalfSpaces_nonempty`, {name}`realCone_disjoint_threeHalfSpaces`, {name}`realCone_nontrivialWeaklyClosedInvariant`, {name}`not_hasR_three`, {name}`not_forall_weaklyHypercyclic`.

{docstring realCone}

{docstring threeHalfSpaces}

{docstring realCone_invariant}

{docstring mem_realCone_iff}

{docstring realCone_weaklyClosed}

{docstring realCone_nontrivial}

{docstring threeHalfSpaces_nonempty}

{docstring realCone_disjoint_threeHalfSpaces}

{docstring realCone_nontrivialWeaklyClosedInvariant}

{docstring not_hasR_three}

{docstring not_forall_weaklyHypercyclic}

Three is the least number of half-spaces with this property.

{blueprint_decl realCone_meets_two}

With the real-linear map $`L(v) = (\operatorname{Re}\langle v, y_1 \rangle, \operatorname{Re}\langle v,
y_2 \rangle)`, it suffices to show $`L(E) = L(H)`. If neither $`L(H_\mathbb R)` nor $`L(iH_\mathbb R)` is
all of $`L(H)`, they are two distinct lines in $`\mathbb R^2`; since a real vector space is not the
union of two proper subspaces, some $`u \in H_\mathbb R` has $`L(u) \ne 0` and $`L(iu) \ne 0`, and then
$`L(\mathbb Cu) = \mathbb R^2` with $`\mathbb Cu \subset E`.

In Lean: {name}`exists_eq_smul_add_smul`.

{docstring exists_eq_smul_add_smul}

Thus the set $`E` gives no obstruction to $`(R_2)`. For particular operators there are other
obstructions.

{blueprint_decl R2_obstructions}

(a) For non-zero $`x, a \in H_\mathbb R`, the numbers $`\langle (\lambda B)^nx, a \rangle =
\lambda^n\langle B^nx, a \rangle` lie on the finitely many lines $`\lambda^n\mathbb R`. An open sector
$`\Sigma` of opening less than $`\pi` which avoids them is the intersection of two open half-planes
bounded by lines through $`0`, so $`\{v : \langle v, a \rangle \in \Sigma\}` is a non-empty
intersection of two open real half-spaces which the orbit of $`x` misses.

In Lean: {name}`not_hasR_two_of_root`.

{docstring not_hasR_two_of_root}

(b) Put $`u_n = S^nx`. Then $`\|u_n\| \ge \|x\|/\|S^{-n}\|`, and $`\|S^{-n}\|` tends to $`0`
geometrically by the spectral radius formula. For such a sequence, a random choice
$`y = \sum_n a_n\xi_n u_n/\|u_n\|`, with $`a_n = \|u_n\|^{-1/2}` and independent $`\xi_n` uniformly
distributed in $`[-1, 1]`, gives $`|\operatorname{Re}\langle u_n, y \rangle| \ge \delta` for all
$`n` with positive probability, once $`\delta\sum_n a_n < 1`; this probabilistic step is stated and
not formalized. The orbit of $`x` then misses the open strip
$`\{v : |\operatorname{Re}\langle v, y \rangle| < \delta\}`, a non-empty intersection of two open real
half-spaces.

In Lean: {name}`exists_forall_le_abs_re_inner`, {name}`exists_strip_of_inv`, {name}`not_hasR_two_of_inv`.

{docstring exists_forall_le_abs_re_inner}

{docstring exists_strip_of_inv}

{docstring not_hasR_two_of_inv}

Part (b) is a quantitative form, for a single strip, of the lemma of {citet DT03}[] (Lemma 1): a
sequence whose norms grow geometrically does not have $`0` in its weak closure.

For real towers and real $`w`, the operators $`\lambda(I + wT)` of Theorem C(a), with
$`\lambda \notin \mathbb R` and $`|\lambda| \ge 1`, therefore satisfy $`(R_1)` but not $`(R_3)`; they
have a non-trivial weakly closed invariant set. By {bpref "prop:R2-obstr"}[], they do not have
$`(R_2)` when $`|\lambda| > 1`, or when $`\lambda` is a root of unity. Whether they have $`(R_2)` when
$`|\lambda| = 1` and $`\lambda` is not a root of unity is open; {bpref "prop:R2"}[] shows that the set
$`E` does not decide this question.

# Real scalars and positivity

For $`\lambda = 1` the operators $`I + wT` are not covered by Corollary B1. A bound
$`\operatorname{Re}\langle (I + T)^nx, y \rangle \le C` only gives $`\operatorname{Re}F_{x,y} \le C` on
$`[0, \infty)`, and one-sided bounds do not control Taylor coefficients. There are also genuine
obstructions: an invariant closed convex cone of $`T` is invariant under $`I + T`, and if $`T` is the
complexification of a real operator, then $`\lambda(I + wT)` leaves $`H_\mathbb R` invariant for all
real $`\lambda` and $`w`.

In Lean: {name}`one_sided_example`, {name}`cone_invariant`.

{docstring one_sided_example}

{docstring cone_invariant}

More generally, by {bpref "rem:realification"}[], for real $`\lambda` and $`w` the operator
$`\lambda(I + wT)` has no non-trivial closed invariant convex set if and only if its realification has
none; in particular $`T_{\mathrm{rl}}` must have trivial lattice.

In Lean: {name}`ctriv_real_iff`, {name}`ltriv_rl_of_ctriv`.

{docstring ctriv_real_iff}

{docstring ltriv_rl_of_ctriv}

The following complement to Theorem C(b) shows that this condition suffices for $`\lambda \le -1`
if, in addition, $`T \in \mathrm{SA}(X)`.

{blueprint_decl prop_negative}

Every closed complex subspace is a closed real subspace, so $`\operatorname{Lat}(T)` is trivial, and
$`T_{\mathrm{rl}} \in \mathrm{SA}(H_{\mathrm{rl}})` with the nilpotent operators $`(N_j)_{\mathrm{rl}}`.
For non-real $`\lambda` with $`|\lambda| \ge 1`, {bpref "cor:B1"}[] applies; for $`\lambda = -\rho`
with $`\rho \ge 1`, {bpref "cor:B2"}[] for $`T_{\mathrm{rl}}` and {bpref "rem:realification"}[] apply;
for $`|\lambda| < 1`, {bpref "lem:necessary"}[](b) applies.

In Lean: {name}`ltriv_of_ltriv_rl`, {name}`SA.restrictScalars`.

{docstring ltriv_of_ltriv_rl}

{docstring SA.restrictScalars}

Operators as in this proposition exist: the tower of Theorem B of {citet Bad26b}[], built with the
phase $`e^{i\pi/4}` and with the additional bounds (T6), has a limit operator $`T \in \mathrm{SA}(H)`
with $`\operatorname{Lat}(T_{\mathrm{rl}})` trivial. The proof of the latter produces polynomials
$`p_n` with real coefficients such that $`p_n(T) \to iT^2` in the strong operator topology; the last
step of that argument is formalized, while the existence statement is cited.

In Lean: {name}`ltriv_rl_of_real_polys`, {name}`exists_SA_ltriv_rl`.

{docstring ltriv_rl_of_real_polys}

{docstring exists_SA_ltriv_rl}

For such an operator $`T` and real $`w \ne 0`, the values $`\lambda \in [1, \infty)` remain undecided.
