/-
Common definitions for the formalization of `overleaf/subset.tex` (Badea, Calderaro, Noor,
Viana Reis, "A Hilbert space counterexample to the invariant subset problem").

* `Subset.IsBlock t e`      : a block `(K, t, e)` (§2.a);
* `Subset.dnorm p`          : `‖p‖_𝔻 = max_{|z| ≤ 1} |p(z)|`; the coefficient norm `|p|₁` is `IspMinimal.l1`;
* `Subset.Tests t θ`        : the set of tests `𝒯_θ(K, t)` (§5.a);
* `Subset.IsTruncShifts`    : "on `Mᗮ`, `A` is an orthogonal sum of truncated shifts" (§1.c, §2.c);
* `Subset.compression M A`  : the compression `P_M A|_M` (§1.c);
* `Subset.traceNorm`        : the trace norm `‖C‖₁`, defined as the nuclear norm.
-/

import Minimal.Main
import Mathlib
import VersoBlueprint

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

set_option doc.verso true in
/-- A _block_ is a triple $`(K, t, e)`, where $`K` is a complex Hilbert space of finite dimension
$`d \ge 1`, $`t` is a nilpotent operator on $`K`, and $`e \in K` is a cyclic vector for $`t`; thus
$`e, te, \ldots, t^{d-1}e` is a basis of $`K` and $`t^d = 0`.

In Lean, finite-dimensionality of $`K` is a typeclass assumption where it is needed. -/
@[blueprint "def:block"]
structure IsBlock (t : K →L[ℂ] K) (e : K) : Prop where
  /-- $`d \ge 1` -/
  finrank_pos : 0 < finrank ℂ K
  /-- $`t` is nilpotent -/
  nilpotent : IsNilpotent t
  /-- $`e` is cyclic: the vectors $`p(t)e` exhaust $`K` -/
  cyclic : ∀ v : K, ∃ f : ℂ[X], aeval t f e = v

set_option doc.verso true in
/-- For a polynomial $`p(z) = \sum_j p_jz^j`, $`\|p\|_{\mathbb D} = \max_{|z| \le 1} |p(z)|`. The
coefficient norm $`|p|_1 = \sum_j |p_j|` is defined in the companion development. -/
@[blueprint "def:dnorm"]
def dnorm (p : ℂ[X]) : ℝ := sSup ((fun z : ℂ => ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1)

set_option doc.verso true in
/-- For a block $`(K, t, e)` of dimension $`d` and $`\theta \in (0, 1]`, the set of _tests_ is
$`\mathcal T_\theta(K, t) = \{p \in z^2\mathbb C[z] : \deg p < d,\ |p|_1 \le \theta,\ \|p(t)\| \le 1\}`;
it contains the zero polynomial. -/
@[blueprint "def:tests"]
def Tests (t : K →L[ℂ] K) (θ : ℝ) : Set ℂ[X] :=
  {p | X ^ 2 ∣ p ∧ p.natDegree < finrank ℂ K ∧ l1 p ≤ θ ∧ ‖aeval t p‖ ≤ 1}

set_option doc.verso true in
/-- For $`w > 0`, the _truncated shift of weight_ $`w` on a space with orthonormal basis
$`f_0, \ldots, f_{k-1}` sends $`f_i` to $`wf_{i+1}` for $`i < k - 1` and $`f_{k-1}` to $`0`; its
$`j`th power has norm $`w^j` for $`j < k` and vanishes for $`j \ge k`.

In Lean, the predicate states that on the orthogonal complement of a subspace $`M`, the operator
$`A` is an orthogonal sum of truncated shifts, the summand $`i` having weight $`w_i` and length
$`\mathrm{len}_i`. -/
@[blueprint "def:trunc-shift"]
def IsTruncShifts (A : K →L[ℂ] K) (M : Submodule ℂ K) {ι : Type} (len : ι → ℕ) (w : ι → ℝ) : Prop :=
  ∃ f : (Σ i : ι, Fin (len i)) → K, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = Mᗮ ∧
    ∀ (i : ι) (j : Fin (len i)),
      A (f ⟨i, j⟩) = if h : (j : ℕ) + 1 < len i then (w i : ℂ) • f ⟨i, ⟨j + 1, h⟩⟩ else 0

set_option doc.verso true in
/-- For a closed subspace $`M` of $`H` with orthogonal projection $`P_M`, the _compression_ of
$`A \in \mathcal B(H)` to $`M` is $`P_MA|_M \in \mathcal B(M)`. -/
@[blueprint "def:compression"]
def compression (M : Submodule ℂ K) [M.HasOrthogonalProjection] (A : K →L[ℂ] K) : M →L[ℂ] M :=
  M.orthogonalProjectionOnto ∘L A ∘L M.subtypeL

/-- The rank-one operator `x ↦ ⟨x, y⟩ u` (inner product linear in `x`). -/
def rankOne (u y : K) : K →L[ℂ] K := (innerSL ℂ y).smulRight u

/-- The trace norm `‖C‖₁` of an operator, defined as its nuclear norm: the infimum of
`∑ ‖u i‖ ‖y i‖` over all representations `C = ∑ i, ⟨·, y i⟩ u i` as a finite sum of rank-one operators.
On a Hilbert space this is the sum of the singular numbers of `C` (not proved here). -/
def traceNorm (C : K →L[ℂ] K) : ℝ :=
  sInf {s : ℝ | ∃ (n : ℕ) (u y : Fin n → K), C = ∑ i, rankOne (u i) (y i) ∧ s = ∑ i, ‖u i‖ * ‖y i‖}

end

end Subset
