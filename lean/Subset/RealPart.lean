/-
`subset.tex`, §9.b: the complexification is isometric (`‖p(R₀)‖ = ‖p(R)‖`), and the operators commuting
with the conjugation.

* `realPart` (`Subset/RealOrbits.lean`) is the restriction `B ↦ B|_{H₀}` of operators commuting with the
  conjugation; it is isometric (`norm_realPart`) and multiplicative (`realPart_pow`, `realPart_aeval`):
  this is the paper's "`‖p(R₀)‖ = ‖p(R)‖` for every real polynomial `p`".
-/

import Subset.RealOrbits

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-! ### The complexification is isometric -/

/-- The imaginary part `ℓ²(ℕ, ℂ) → ℓ²(ℕ, ℝ)`, as `Re(-i z)`. -/
def imL : L2C →L[ℝ] L2R := reL ∘L ((-Complex.I) • ContinuousLinearMap.id ℂ L2C).restrictScalars ℝ

theorem imL_apply (z : L2C) : imL z = reL ((-Complex.I) • z) := rfl

/-- `z = Re z + i Im z`. -/
theorem decomp_re_im (z : L2C) : z = ofRealL (reL z) + Complex.I • ofRealL (imL z) := by
  refine lp.ext <| funext fun i => ?_
  change z i = ((z i).re : ℂ) + Complex.I * (((-Complex.I) * z i).re : ℂ)
  apply Complex.ext <;> simp

theorem norm_sq_re_im (a b : L2R) :
    ‖ofRealL a + Complex.I • ofRealL b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, inner_ofRealL, norm_smul, Complex.norm_I, one_mul,
    LinearIsometry.norm_map, LinearIsometry.norm_map]
  simp

theorem realPart_apply (B : L2C →L[ℂ] L2C) (u : L2R) : realPart B u = reL (B (ofRealL u)) := rfl

/-- An operator commuting with the conjugation acts on `Re z + i Im z` through `R₀ = B|_{H₀}`. -/
theorem apply_re_im (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) (a b : L2R) :
    B (ofRealL a + Complex.I • ofRealL b) =
      ofRealL (realPart B a) + Complex.I • ofRealL (realPart B b) := by
  rw [map_add, map_smul, ofRealL_realPart B hB, ofRealL_realPart B hB]

/-- The complexification is isometric: `‖R₀‖ = ‖R‖` (and so `‖p(R₀)‖ = ‖p(R)‖`). -/
theorem norm_realPart (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) :
    ‖realPart B‖ = ‖B‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    calc ‖realPart B u‖ = ‖ofRealL (realPart B u)‖ := (LinearIsometry.norm_map _ _).symm
      _ = ‖B (ofRealL u)‖ := by rw [ofRealL_realPart B hB]
      _ ≤ ‖B‖ * ‖ofRealL u‖ := B.le_opNorm _
      _ = ‖B‖ * ‖u‖ := by rw [LinearIsometry.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [decomp_re_im z, apply_re_im B hB]
    have h1 := norm_sq_re_im (realPart B (reL z)) (realPart B (imL z))
    have h2 := norm_sq_re_im (reL z) (imL z)
    have h3 := (realPart B).le_opNorm (reL z)
    have h4 := (realPart B).le_opNorm (imL z)
    have h5 : ‖ofRealL (realPart B (reL z)) + Complex.I • ofRealL (realPart B (imL z))‖ ^ 2 ≤
        (‖realPart B‖ * ‖ofRealL (reL z) + Complex.I • ofRealL (imL z)‖) ^ 2 := by
      rw [h1, mul_pow, h2, mul_add]
      have := norm_nonneg (realPart B (reL z))
      have := norm_nonneg (realPart B (imL z))
      gcongr
      · exact (by nlinarith [norm_nonneg (realPart B), norm_nonneg (reL z)] :
          ‖realPart B (reL z)‖ ^ 2 ≤ ‖realPart B‖ ^ 2 * ‖reL z‖ ^ 2)
      · exact (by nlinarith [norm_nonneg (realPart B), norm_nonneg (imL z)] :
          ‖realPart B (imL z)‖ ^ 2 ≤ ‖realPart B‖ ^ 2 * ‖imL z‖ ^ 2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5

/-- The operators commuting with the conjugation. -/
def StarComm (B : L2C →L[ℂ] L2C) : Prop := ∀ z, B (star z) = star (B z)

theorem isClosed_starComm : IsClosed {B : L2C →L[ℂ] L2C | StarComm B} := by
  simp only [StarComm, Set.setOf_forall]
  exact isClosed_iInter fun z => isClosed_eq (ContinuousLinearMap.apply ℂ L2C (star z)).continuous
    (continuous_star.comp (ContinuousLinearMap.apply ℂ L2C z).continuous)

theorem StarComm.mul {B C : L2C →L[ℂ] L2C} (hB : StarComm B) (hC : StarComm C) :
    StarComm (B * C) := fun z => by
  change B (C (star z)) = star (B (C z)); rw [hC, hB]

theorem starComm_aeval (B : L2C →L[ℂ] L2C) (hB : StarComm B) (p : ℝ[X]) :
    StarComm (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro z; rw [map_add, ContinuousLinearMap.add_apply, hp, hq,
      ContinuousLinearMap.add_apply, star_add]
  | monomial n a =>
    intro z
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ContinuousLinearMap.smul_apply, pow_star_comm B hB, star_smul, star_trivial]

theorem realPart_add (B C : L2C →L[ℂ] L2C) : realPart (B + C) = realPart B + realPart C := by
  simp [realPart, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

theorem realPart_sub (B C : L2C →L[ℂ] L2C) : realPart (B - C) = realPart B - realPart C := by
  simp [realPart, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]

theorem realPart_pow (B : L2C →L[ℂ] L2C) (hB : StarComm B) (n : ℕ) :
    realPart (B ^ n) = realPart B ^ n := by
  refine ContinuousLinearMap.ext fun u => ?_
  rw [realPart_apply, ← ofRealL_realPart_pow B hB, reL_ofRealL]

theorem realPart_aeval (B : L2C →L[ℂ] L2C) (hB : StarComm B) (p : ℝ[X]) :
    realPart (aeval B p) = aeval (realPart B) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, realPart_add, hp, hq]
  | monomial n a =>
    refine ContinuousLinearMap.ext fun u => ?_
    rw [aeval_monomial, aeval_monomial, realPart_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, ← ofRealL_realPart_pow B hB,
      map_smul, reL_ofRealL]

theorem norm_realPart_le (B : L2C →L[ℂ] L2C) : ‖realPart B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  calc ‖realPart B u‖ ≤ ‖B (ofRealL u)‖ := norm_reLm_le _
    _ ≤ ‖B‖ * ‖ofRealL u‖ := B.le_opNorm _
    _ = ‖B‖ * ‖u‖ := by rw [LinearIsometry.norm_map]

theorem starComm_pow {B : L2C →L[ℂ] L2C} (hB : StarComm B) (n : ℕ) : StarComm (B ^ n) :=
  pow_star_comm B hB n

end Subset
