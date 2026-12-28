import Mathlib
import TauCeti.Analysis.Normed.Module.Dual.Complexification
import Blueprint.PaperEnv
import VersoBlueprint

/-!
# Complexification

`convex-ISP-05.tex`, §1.b, "Complexification and restriction of scalars". The complexification
$`Y_{\mathbb C} = Y \oplus iY` of a real Banach space, with the norm
$`\|x+iy\| = \sup_\theta \|x\cos\theta + y\sin\theta\|` of the paper, is
{name}`TauCeti.Complexification`, and $`T_{\mathbb C}` is {name}`ContinuousLinearMap.complexify`.
This file adds what is needed on spectra and functionals.
-/

noncomputable section

namespace ConvexISP

open TauCeti (Complexification)
open TauCeti.Complexification (ofReal)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma ofReal_ne_zero {x : X} (hx : x ≠ 0) : ofReal x ≠ 0 :=
  fun h => hx (congrArg Complexification.re h)

lemma complexify_algebraMap (t : ℝ) :
    (algebraMap ℝ (X →L[ℝ] X) t).complexify =
      algebraMap ℂ (Complexification X →L[ℂ] Complexification X) (t : ℂ) := by
  refine ContinuousLinearMap.ext fun z => ?_
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

lemma complexify_pow_ofReal (T : X →L[ℝ] X) (n : ℕ) (x : X) :
    (T.complexify ^ n) (ofReal x) = ofReal ((T ^ n) x) := by
  rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_ofReal]

/-- $`T_{\mathbb C}` is invertible iff $`T` is. -/
lemma isUnit_complexify_iff [CompleteSpace X] (T : X →L[ℝ] X) :
    IsUnit T.complexify ↔ IsUnit T := by
  refine ⟨fun h => ?_, fun h => h.map (ContinuousLinearMap.complexifyAlgHom X)⟩
  rw [ContinuousLinearMap.isUnit_iff_bijective] at h ⊢
  refine ⟨T.injective_complexify_iff.1 h.1, fun y => ?_⟩
  obtain ⟨z, hz⟩ := h.2 (ofReal y)
  exact ⟨z.re, by simpa using congrArg Complexification.re hz⟩

/-- The complexification $`\varphi_\mathbb{C}(x+iy) = \varphi(x) + i\varphi(y)` of a continuous
real-linear functional $`\varphi`. -/
def dualCx (φ : X →L[ℝ] ℝ) : Complexification X →L[ℂ] ℂ :=
  TauCeti.Complexification.strongDualEquiv X (ofReal φ)

@[simp] lemma dualCx_ofReal (φ : X →L[ℝ] ℝ) (x : X) : dualCx φ (ofReal x) = (φ x : ℂ) := by
  simp [dualCx]

end ConvexISP
