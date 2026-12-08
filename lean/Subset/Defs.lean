/-
Common definitions for the formalization of the main text of
C. Badea, "A Hilbert space operator with every non-zero vector hypercyclic" (`subset.tex`).

* `Subset.IsBlock t e`      : a block `(K, t, e)` (§2.a);
* `Subset.dnorm p`          : `‖p‖_𝔻 = max_{|z| ≤ 1} |p(z)|`; the coefficient norm `|p|₁` is `IspMinimal.l1`;
* `Subset.Tests t θ`        : the set of tests `𝒯_θ(K, t)` (§4.a);
* `Subset.IsTruncShifts`    : "on `Mᗮ`, `A` is an orthogonal sum of truncated shifts" (§1.d, §2.c);
* `Subset.traceNorm`        : the trace norm `‖C‖₁`, defined as the nuclear norm.
-/

import Minimal.Main
import Mathlib

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A *block* `(K, t, e)` (`subset.tex`, §2.a): `K` has dimension `d ≥ 1`, `t` is nilpotent and `e` is a
cyclic vector for `t`. (Finite-dimensionality of `K` is a typeclass assumption where it is needed; the
dimension `d` is `Module.finrank ℂ K`.) -/
structure IsBlock (t : K →L[ℂ] K) (e : K) : Prop where
  /-- `d ≥ 1` -/
  finrank_pos : 0 < finrank ℂ K
  /-- `t` is nilpotent -/
  nilpotent : IsNilpotent t
  /-- `e` is cyclic: the vectors `p(t) e` exhaust `K` -/
  cyclic : ∀ v : K, ∃ f : ℂ[X], aeval t f e = v

/-- `‖p‖_𝔻 = max_{|z| ≤ 1} |p(z)|`. -/
def dnorm (p : ℂ[X]) : ℝ := sSup ((fun z : ℂ => ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1)

/-- The tests `𝒯_θ(K, t) = {p ∈ z²ℂ[z] : deg p < d, |p|₁ ≤ θ, ‖p(t)‖ ≤ 1}`, `d = dim K` (§4.a).
The zero polynomial is a test (`natDegree 0 = 0 < d`). -/
def Tests (t : K →L[ℂ] K) (θ : ℝ) : Set ℂ[X] :=
  {p | X ^ 2 ∣ p ∧ p.natDegree < finrank ℂ K ∧ l1 p ≤ θ ∧ ‖aeval t p‖ ≤ 1}

/-- On the orthogonal complement of the subspace `M`, the operator `A` is an orthogonal sum of
truncated shifts: there is an orthonormal basis `f i j` (`i : ι`, `j < len i`) of `Mᗮ` with
`A (f i j) = w i • f i (j + 1)` for `j + 1 < len i` and `A (f i (len i - 1)) = 0`.
The summand `i` is the truncated shift of weight `w i` and length `len i` (§1.d). -/
def IsTruncShifts (A : K →L[ℂ] K) (M : Submodule ℂ K) {ι : Type} (len : ι → ℕ) (w : ι → ℝ) : Prop :=
  ∃ f : (Σ i : ι, Fin (len i)) → K, Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = Mᗮ ∧
    ∀ (i : ι) (j : Fin (len i)),
      A (f ⟨i, j⟩) = if h : (j : ℕ) + 1 < len i then (w i : ℂ) • f ⟨i, ⟨j + 1, h⟩⟩ else 0

/-- The rank-one operator `x ↦ ⟨x, y⟩ u` (inner product linear in `x`). -/
def rankOne (u y : K) : K →L[ℂ] K := (innerSL ℂ y).smulRight u

/-- The trace norm `‖C‖₁` of an operator, defined as its nuclear norm: the infimum of
`∑ ‖u i‖ ‖y i‖` over all representations `C = ∑ i, ⟨·, y i⟩ u i` as a finite sum of rank-one operators.
On a Hilbert space this is the sum of the singular numbers of `C` (not proved here). -/
def traceNorm (C : K →L[ℂ] K) : ℝ :=
  sInf {s : ℝ | ∃ (n : ℕ) (u y : Fin n → K), C = ∑ i, rankOne (u i) (y i) ∧ s = ∑ i, ‖u i‖ * ‖y i‖}

end

end Subset
