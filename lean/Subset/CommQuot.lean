/-
`subset.tex`, §7.b, last assertion of Theorem 7.5 (`thm:char-exact`): "the quotient by the commutator ideal
is a commutative `C*`-algebra with the same characters".

Mathlib has no quotient `C*`-algebra. The fact needed is proved here with the quotient *Banach* algebra
only: let `I` be a closed two-sided ideal of a unital `C*`-algebra `A` which contains the commutators, and
let `a = a*` be annihilated by all characters of `A`. Then
* `A ⧸ I` is a commutative Banach algebra (`quotNormedCommRing`), and the spectrum of the class of `a`
  is `{0}` (its points are values of characters), so `dist(a^n, I)^{1/n} → 0` (Gelfand's formula);
* by the functional calculus of `a` in `A`: if `f` vanishes on `[-ε, ε]` then `f(a) = g_n(a) a^{2n}` with
  `‖g_n(a)‖ ≤ ‖a‖ ε^{-2n}`, hence `dist(a, I) ≤ ε + ‖a‖ 4^{-n}` (`exists_near_of_pow_small`);
so `a ∈ I` (`mem_of_characters_vanish`). No `C*`-identity of the quotient norm is needed.
-/

import Subset.CstarGen

open Filter Topology
open scoped CStarAlgebra

noncomputable section

namespace Subset

section CommQuot

variable {A : Type*} [CStarAlgebra A] (I : Ideal A) [I.IsTwoSided] [hI : IsClosed (I : Set A)]

/-- The quotient norm is submultiplicative (two-sided ideal of a non-commutative normed ring). -/
theorem quot_norm_mul_le (x y : A ⧸ I) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (‖x‖ + δ) * (‖y‖ + δ) ≤ ‖x‖ * ‖y‖ + ε := by
    have hs : 0 < ‖x‖ + ‖y‖ + 1 := by positivity
    refine ⟨min 1 (ε / (‖x‖ + ‖y‖ + 1)), by positivity, ?_⟩
    set δ := min 1 (ε / (‖x‖ + ‖y‖ + 1)) with hδdef
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ * (‖x‖ + ‖y‖ + 1) ≤ ε := (le_div_iff₀ hs).1 (min_le_right _ _)
    have h0 : 0 < δ := by positivity
    nlinarith [norm_nonneg x, norm_nonneg y]
  obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x hδ
  obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y hδ
  change ‖Ideal.Quotient.mk I a * Ideal.Quotient.mk I b‖ ≤ _
  rw [← map_mul]
  have h1 : ‖Ideal.Quotient.mk I (a * b)‖ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le I _
  exact h1.trans ((norm_mul_le _ _).trans
    ((mul_le_mul ha.le hb.le (norm_nonneg _) (by positivity)).trans hδε))

/-- `A ⧸ I` as a commutative normed ring, if `I` contains the commutators. -/
@[reducible] def quotNormedCommRing (hcomm : ∀ a b : A, a * b - b * a ∈ I) : NormedCommRing (A ⧸ I) :=
  { Ideal.Quotient.ring I, Submodule.Quotient.normedAddCommGroup I with
    dist_eq := dist_eq_norm_neg_add
    norm_mul_le := quot_norm_mul_le I
    mul_comm := fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
      exact hcomm a b }

omit hI [I.IsTwoSided] in
/-- Functional calculus: if `a^{2n}` is within `(ε/2)^{2n}` of `I` (through `m`), then `a` is within
`ε + ‖a‖ 4^{-n}` of `I`. -/
theorem exists_near_of_pow_small (a : A) (ha : IsSelfAdjoint a) (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (m : A) (hm : a ^ (2 * n) - m ∈ I) (hmn : ‖m‖ ≤ (ε / 2) ^ (2 * n)) :
    ∃ j ∈ I, ‖a - j‖ ≤ ε + ‖a‖ * (1 / 4) ^ n := by
  set c : ℝ → ℝ := fun t => max (-ε) (min ε t) with hc
  set f : ℝ → ℝ := fun t => t - c t with hf
  set k : ℝ → ℝ := fun t => (max |t| ε)⁻¹ with hk
  have hcc : Continuous c := by fun_prop
  have hfc : Continuous f := by fun_prop
  have hkpos : ∀ t, 0 < max |t| ε := fun t => lt_of_lt_of_le hε (le_max_right _ _)
  have hkc : Continuous k :=
    (continuous_abs.max continuous_const).inv₀ fun t => (hkpos t).ne'
  have hgc : Continuous fun t => f t * k t ^ (2 * n) := hfc.mul (hkc.pow _)
  set G := cfc (fun t => f t * k t ^ (2 * n)) a with hG
  have hfabs : ∀ t, |f t| ≤ |t| := by
    intro t
    simp only [hf, hc]
    by_cases h1 : t ≤ ε
    · by_cases h2 : -ε ≤ t
      · rw [min_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [not_le] at h2
        rw [min_eq_right h1, max_eq_left h2.le, abs_of_neg (by linarith : t < 0), abs_le]
        constructor <;> linarith
    · rw [not_le] at h1
      rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_pos (by linarith : 0 < t), abs_le]
      constructor <;> linarith
  have h1 : cfc f a = G * a ^ (2 * n) := by
    have e : cfc f a = cfc (fun t => (f t * k t ^ (2 * n)) * t ^ (2 * n)) a := by
      refine cfc_congr fun t _ => ?_
      by_cases ht : |t| ≤ ε
      · have h0 : f t = 0 := by
          have := abs_le.1 ht
          simp only [hf, hc]
          rw [min_eq_right this.2, max_eq_right this.1, sub_self]
        simp only [h0, zero_mul]
      · rw [not_le] at ht
        have ht0 : t ^ 2 ≠ 0 := by
          have : 0 < |t| := lt_trans hε ht
          exact pow_ne_zero 2 (abs_pos.1 this)
        have hk1 : k t ^ (2 * n) * t ^ (2 * n) = 1 := by
          simp only [hk]
          rw [max_eq_left ht.le, ← mul_pow, pow_mul, mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ ht0,
            one_pow]
        simp only [mul_assoc, hk1, mul_one]
    rw [e, cfc_mul (fun t => f t * k t ^ (2 * n)) (fun t => t ^ (2 * n)) a hgc.continuousOn
      (continuous_pow _).continuousOn, cfc_pow_id a (2 * n)]
  have h2 : a - cfc f a = cfc c a := by
    have h : cfc (fun t => c t + f t) a = a := by
      have e : (fun t => c t + f t) = id := by funext t; simp [hf]
      rw [e, cfc_id ℝ a]
    rw [cfc_add (a := a) c f hcc.continuousOn hfc.continuousOn] at h
    rw [sub_eq_iff_eq_add]; exact h.symm
  have h3 : ‖cfc c a‖ ≤ ε := norm_cfc_le hε.le fun t _ => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h4 : ‖G‖ ≤ ‖a‖ * ε⁻¹ ^ (2 * n) := norm_cfc_le (by positivity) fun t ht => by
    have ht' : |t| ≤ ‖a‖ := by
      have := spectrum.norm_le_norm_of_mem ht
      rwa [Real.norm_eq_abs] at this
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ((hfabs t).trans ht') (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
      (norm_nonneg _)
    simp only [hk]
    rw [abs_of_pos (inv_pos.2 (hkpos t))]
    exact inv_anti₀ hε (le_max_right _ _)
  refine ⟨G * (a ^ (2 * n) - m), I.mul_mem_left _ hm, ?_⟩
  have e : a - G * (a ^ (2 * n) - m) = cfc c a + G * m := by
    rw [mul_sub, ← h1, ← h2]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h3 ?_)
  calc ‖G * m‖ ≤ ‖G‖ * ‖m‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * ε⁻¹ ^ (2 * n) * (ε / 2) ^ (2 * n) :=
        mul_le_mul h4 hmn (norm_nonneg _) (by positivity)
    _ = ‖a‖ * (1 / 4) ^ n := by
        rw [mul_assoc, ← mul_pow, pow_mul]
        congr 2
        field_simp
        norm_num

/-- A self-adjoint element annihilated by all characters lies in every closed two-sided ideal which
contains the commutators. -/
theorem mem_of_characters_vanish_selfAdjoint (hcomm : ∀ a b : A, a * b - b * a ∈ I) (a : A)
    (ha : IsSelfAdjoint a) (hχ : ∀ χ : WeakDual.characterSpace ℂ A, χ a = 0) : a ∈ I := by
  letI : NormedCommRing (A ⧸ I) := quotNormedCommRing I hcomm
  letI : NormedAlgebra ℂ (A ⧸ I) :=
    { Submodule.Quotient.normedSpace I ℂ, (Ideal.Quotient.algebra ℂ : Algebra ℂ (A ⧸ I)) with }
  set q : A ⧸ I := Ideal.Quotient.mk I a with hq
  have hspec : ∀ z ∈ spectrum ℂ q, z = 0 := by
    intro z hz
    obtain ⟨ψ, hψ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 hz
    let χ : WeakDual.characterSpace ℂ A := WeakDual.CharacterSpace.equivAlgHom.symm
      ((WeakDual.CharacterSpace.toAlgHom ψ).comp (Ideal.Quotient.mkₐ ℂ I))
    have h : χ a = z := hψ
    rw [← h, hχ]
  have hrad : spectralRadius ℂ q = 0 := by
    rw [spectralRadius]
    simp only [ENNReal.iSup_eq_zero]
    intro z hz
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    rcases hz with hz | hz
    · rw [hspec z hz]; simp
    · rw [Set.mem_singleton_iff.1 hz]; simp
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius q
  rw [hrad] at hlim
  have hcl : a ∈ closure (I : Set A) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    have hev : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (‖q ^ n‖ ^ (1 / n : ℝ)) < ENNReal.ofReal (ε / 4 / 2) :=
      (tendsto_order.1 hlim).2 _ (ENNReal.ofReal_pos.2 (by positivity))
    have hev2 : ∀ᶠ n : ℕ in atTop, ‖a‖ * (1 / 4 : ℝ) ^ n < ε / 4 := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ‖a‖
      rw [mul_zero] at this
      exact (tendsto_order.1 this).2 _ hε4
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 hev2
    set n := max (max N N2) 1 with hn
    have hn1 : 1 ≤ n := le_max_right _ _
    have hnN : N ≤ 2 * n := by have : N ≤ n := (le_max_left _ _).trans (le_max_left _ _); omega
    have hnN2 : N2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have h1 := hN (2 * n) hnN
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
    have h2 : ‖q ^ (2 * n)‖ < (ε / 4 / 2) ^ (2 * n) := by
      have h3 := pow_lt_pow_left₀ h1 (by positivity) (by omega : 2 * n ≠ 0)
      rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at h3
    obtain ⟨m, hmq, hmn⟩ := Submodule.Quotient.norm_mk_lt (q ^ (2 * n)) (sub_pos.2 h2)
    have hm : a ^ (2 * n) - m ∈ I := by
      rw [← Ideal.Quotient.eq, map_pow]
      exact hmq.symm
    obtain ⟨j, hj, hj2⟩ := exists_near_of_pow_small I a ha (ε / 4) hε4 n m hm (by linarith)
    refine ⟨j, hj, ?_⟩
    rw [dist_eq_norm]
    have := hN2 n hnN2
    linarith
  rwa [hI.closure_eq] at hcl

/-- An element annihilated by all characters lies in every closed two-sided ideal which contains the
commutators. -/
theorem mem_of_characters_vanish (hcomm : ∀ a b : A, a * b - b * a ∈ I) (x : A)
    (hχ : ∀ χ : WeakDual.characterSpace ℂ A, χ x = 0) : x ∈ I := by
  set a₁ : A := (2⁻¹ : ℂ) • (x + star x) with ha₁
  set a₂ : A := (2⁻¹ * -Complex.I : ℂ) • (x - star x) with ha₂
  have hs1 : IsSelfAdjoint a₁ := by
    rw [IsSelfAdjoint, ha₁, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hs2 : IsSelfAdjoint a₂ := by
    rw [IsSelfAdjoint, ha₂, star_smul, star_sub, star_star, ← neg_sub x, smul_neg, ← neg_smul]
    congr 1
    simp
  have hx : x = a₁ + Complex.I • a₂ := by
    have e : Complex.I * (2⁻¹ * -Complex.I) = 2⁻¹ := by
      rw [mul_comm (2⁻¹ : ℂ), ← mul_assoc, mul_neg, Complex.I_mul_I]; simp
    have e2 : x + star x + (x - star x) = (2 : ℂ) • x := by rw [two_smul]; abel
    rw [ha₁, ha₂, smul_smul, e, ← smul_add, e2, smul_smul]
    simp
  have h1 : a₁ ∈ I := mem_of_characters_vanish_selfAdjoint I hcomm a₁ hs1 fun χ => by
    rw [ha₁, map_smul, map_add, map_star, hχ]; simp
  have h2 : a₂ ∈ I := mem_of_characters_vanish_selfAdjoint I hcomm a₂ hs2 fun χ => by
    rw [ha₂, map_smul, map_sub, map_star, hχ]; simp
  rw [hx]
  exact I.add_mem h1 (I.smul_of_tower_mem _ h2)

end CommQuot

end Subset
