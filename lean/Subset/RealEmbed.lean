/-
§9 of `subset.tex` (`sec:real`): a *real* embedding of a tower of spaces with conjugations into
`ℓ²(ℕ, ℂ)`.

Given finite-dimensional complex inner product spaces `K n` with conjugations `σ n` (`IsConj`) and
isometries `V n : K n → K (n+1)` of strictly increasing dimension commuting with the conjugations,
`exists_embed_real` gives compatible isometries `J n : K n → ℓ²(ℕ, ℂ)` of dense union (`IsEmbed`,
as in `IspMinimal.exists_embed`) which carry `σ n` to the coordinatewise conjugation `star` of `ℓ²`.

The proof is that of `IspMinimal.exists_embed` (`Minimal/Limit.lean`), with all orthonormal bases
chosen `σ`-real (consisting of `σ`-fixed vectors): `exists_fixed_onb_extension` extends an orthonormal
family of `σ`-fixed vectors to an orthonormal basis of `σ`-fixed vectors; the key step
(`exists_fixed_unit_orth`) is that the orthogonal complement of such a family, being `σ`-invariant
and nonzero, contains a `σ`-fixed unit vector (`w + σ w` or `i w`).
-/

import Subset.RealConj

open Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Subset

section Fixed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {σ : K → K}

/-- A family of `k < dim K` vectors has a nonzero vector orthogonal to all of them which is fixed
by `σ`, if they are fixed by `σ`; normalised, a `σ`-fixed unit vector. -/
theorem exists_fixed_unit_orth (hσ : IsConj σ) {k : ℕ} (u : Fin k → K)
    (hu : ∀ i, σ (u i) = u i) (hk : k < finrank ℂ K) :
    ∃ e : K, ‖e‖ = 1 ∧ σ e = e ∧ ∀ i, ⟪u i, e⟫_ℂ = 0 := by
  let f : K →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i => innerₛₗ ℂ (u i)
  have hf : ∀ w, w ∈ LinearMap.ker f ↔ ∀ i, ⟪u i, w⟫_ℂ = 0 := fun w => by
    simp [f, funext_iff]
  have hker : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rwa [Module.finrank_fin_fun])
  obtain ⟨w, hwk, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hwo := (hf w).1 hwk
  -- `σ` preserves orthogonality to the `u i`
  have hσo : ∀ x, (∀ i, ⟪u i, x⟫_ℂ = 0) → ∀ i, ⟪u i, σ x⟫_ℂ = 0 := fun x hx i => by
    have := hσ.inner_map (σ x) (u i)
    rw [hσ.invol, hu] at this
    rw [← this, ← inner_conj_symm, hx, map_zero]
  -- a nonzero `σ`-fixed vector orthogonal to the `u i`
  obtain ⟨z, hz0, hzσ, hzo⟩ : ∃ z : K, z ≠ 0 ∧ σ z = z ∧ ∀ i, ⟪u i, z⟫_ℂ = 0 := by
    by_cases h : w + σ w = 0
    · refine ⟨Complex.I • w, smul_ne_zero Complex.I_ne_zero hw0, ?_, fun i => ?_⟩
      · rw [hσ.map_smul, eq_neg_of_add_eq_zero_right h, Complex.conj_I, neg_smul, smul_neg, neg_neg]
      · rw [inner_smul_right, hwo, mul_zero]
    · refine ⟨w + σ w, h, ?_, fun i => ?_⟩
      · rw [hσ.map_add, hσ.invol, add_comm]
      · rw [inner_add_right, hwo, hσo w hwo, add_zero]
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) • z, ?_, ?_, fun i => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  · rw [hσ.map_real_smul, hzσ]
  · rw [inner_smul_right, hzo, mul_zero]

/-- An orthonormal family of `σ`-fixed vectors extends to an orthonormal basis of `σ`-fixed
vectors. -/
theorem exists_fixed_onb_extension (hσ : IsConj σ) :
    ∀ (m k : ℕ) (u : Fin k → K), finrank ℂ K = k + m → Orthonormal ℂ u → (∀ i, σ (u i) = u i) →
      ∃ b : OrthonormalBasis (Fin (finrank ℂ K)) ℂ K, (∀ j, σ (b j) = b j) ∧
        ∀ (h : k ≤ finrank ℂ K) i, b (Fin.castLE h i) = u i := by
  intro m
  induction m with
  | zero =>
    intro k u hk hu hσu
    have hk' : k = finrank ℂ K := by omega
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range u) :=
      (hu.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hk'])).ge
    let b0 : OrthonormalBasis (Fin k) ℂ K := OrthonormalBasis.mk hu hspan
    have hb0 : ∀ i, b0 i = u i := fun i => by simp [b0]
    refine ⟨b0.reindex (finCongr hk'), fun j => ?_, fun h i => ?_⟩
    · rw [OrthonormalBasis.reindex_apply, hb0, hσu]
    · rw [OrthonormalBasis.reindex_apply, hb0]
      congr 1
  | succ m ih =>
    intro k u hk hu hσu
    obtain ⟨e, he1, heσ, heo⟩ := exists_fixed_unit_orth hσ u hσu (by omega)
    let u' : Fin (k + 1) → K := Fin.snoc u e
    have hu' : Orthonormal ℂ u' := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp [u', inner_self_eq_norm_sq_to_K, he1]
        | cast j =>
          rw [← inner_conj_symm]
          simp [u', heo, (Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last => simp [u', heo, (Fin.castSucc_lt_last i).ne]
        | cast j =>
          simp only [u', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.1 hu i j
    have hσu' : ∀ i, σ (u' i) = u' i := fun i => by
      induction i using Fin.lastCases with
      | last => simp [u', heσ]
      | cast i => simp [u', hσu]
    obtain ⟨b, hbσ, hb⟩ := ih (k + 1) u' (by omega) hu' hσu'
    refine ⟨b, hbσ, fun h i => ?_⟩
    have := hb (by omega) (Fin.castSucc i)
    simp only [u', Fin.snoc_castSucc] at this
    rw [← this]
    congr 1

end Fixed

/-! ### The standard unit vectors of `ℓ²` and the isometry attached to a basis -/

/-- The standard unit vectors of `ℓ²(ℕ, ℂ)`. -/
private def rembed_e (i : ℕ) : L2C := lp.single 2 i (1 : ℂ)

-- As in `Minimal/Limit.lean`: the following two proofs track proofs in Mathlib: that of
-- `rembed_e_orthonormal` tracks the proof of `HilbertBasis.orthonormal`, and that of
-- `rembed_single` tracks the `lp.single_smul` step in the proof of `HilbertBasis.hasSum_repr_symm`,
-- both in Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
private theorem rembed_e_orthonormal : Orthonormal ℂ rembed_e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold rembed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem rembed_single (i : ℕ) (a : ℂ) : (lp.single 2 i a : L2C) = a • rembed_e i := by
  unfold rembed_e
  rw [← lp.single_smul, smul_eq_mul, mul_one]

private theorem star_rembed_e (i : ℕ) : star (rembed_e i) = rembed_e i := by
  ext j
  rw [lp.star_apply]
  unfold rembed_e
  rw [lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem rembed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) :
    ∃ J : E →ₗᵢ[ℂ] L2C, ∀ i, J (b i) = rembed_e i.val := by
  let f : E →ₗ[ℂ] L2C := b.toBasis.constr ℂ fun i => rembed_e i.val
  have hf : ∀ i, f (b.toBasis i) = rembed_e i.val := fun i => b.toBasis.constr_basis ℂ _ i
  have h1 : Orthonormal ℂ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal ℂ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = rembed_e ∘ Fin.val := funext hf
    rw [this]
    exact rembed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩

/-- An isometry sending a basis of `σ`-fixed vectors to standard unit vectors carries `σ` to
`star`. -/
private theorem rembed_star {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    {σ : E → E} (hσ : IsConj σ) (b : OrthonormalBasis (Fin m) ℂ E) (hb : ∀ i, σ (b i) = b i)
    (J : E →ₗᵢ[ℂ] L2C) (hJ : ∀ i, J (b i) = rembed_e i.val) (v : E) :
    J (σ v) = star (J v) := by
  have hσv : σ v = ∑ i, conj ⟪b i, v⟫_ℂ • b i := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [hσ.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ.map_smul, hb]
  conv_rhs => rw [← b.sum_repr' v]
  rw [hσv, map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, hJ, star_smul, star_rembed_e]
  rfl

/-- **Real embedding of a tower with conjugations.** Finite-dimensional complex inner product spaces
`K n` with conjugations `σ n` and isometries `V n : K n → K (n+1)` of strictly increasing dimension
with `V n ∘ σ n = σ (n+1) ∘ V n` embed compatibly, with dense union (`IsEmbed`), into `ℓ²(ℕ, ℂ)` by
isometries carrying `σ n` to the coordinatewise conjugation `star`. -/
theorem exists_embed_real (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (hd : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1)))
    (σ : ∀ n, K n → K n) (hσ : ∀ n, IsConj (σ n))
    (hV : ∀ n v, V n (σ n v) = σ (n + 1) (V n v)) :
    ∃ J : ∀ n, K n →ₗᵢ[ℂ] L2C, IspMinimal.IsEmbed V J ∧ ∀ n v, J n (σ n v) = star (J n v) := by
  have hle : ∀ n, n ≤ finrank ℂ (K n) := fun n =>
    (strictMono_nat_of_lt_succ (f := fun n => finrank ℂ (K n)) hd).le_apply
  -- the type of `σ`-real orthonormal bases
  let RB : ℕ → Type := fun n =>
    {b : OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n) // ∀ j, σ n (b j) = b j}
  have hnxt : ∀ n (b : RB n), ∃ b' : RB (n + 1),
      ∀ i, b'.1 (Fin.castLE (hd n).le i) = V n (b.1 i) := fun n b => by
    obtain ⟨b', hb'σ, hb'⟩ := exists_fixed_onb_extension (hσ (n + 1))
      (finrank ℂ (K (n + 1)) - finrank ℂ (K n)) _ (fun i => V n (b.1 i))
      (by have := hd n; omega) (b.1.orthonormal.comp_linearIsometry (V n))
      (fun i => by rw [← hV, b.2])
    exact ⟨⟨b', hb'σ⟩, fun i => hb' _ i⟩
  have h0 : Nonempty (RB 0) := by
    obtain ⟨b, hbσ, -⟩ := exists_fixed_onb_extension (hσ 0) (finrank ℂ (K 0)) 0 Fin.elim0
      (by omega) (orthonormal_iff_ite.2 fun i => i.elim0) (fun i => i.elim0)
    exact ⟨⟨b, hbσ⟩⟩
  choose nxt hnxt using hnxt
  let rb : ∀ n, RB n := fun n => Nat.rec (motive := RB) h0.some nxt n
  let b : ∀ n, OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n) := fun n => (rb n).1
  have hbσ : ∀ n j, σ n (b n j) = b n j := fun n => (rb n).2
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hd n).le i) = V n (b n i) := fun n i =>
    hnxt n (rb n) i
  choose J hJ using fun n => rembed_iso (b n)
  refine ⟨J, ⟨?_, ?_⟩, fun n v => rembed_star (hσ n) (b n) (hbσ n) (J n) (hJ n) v⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v
  · intro x δ hδ
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hmem : (∑ i ∈ Finset.range N, (lp.single 2 i (x i) : L2C)) ∈
        LinearMap.range (J n).toLinearMap := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i < finrank ℂ (K n) := (Finset.mem_range.mp hi).trans_le (hn.trans (hle n))
      rw [rembed_single]
      exact Submodule.smul_mem _ _ ⟨b n ⟨i, hi'⟩, hJ n ⟨i, hi'⟩⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hv' : J n v = _ := hv
    rw [hv', ← dist_eq_norm, dist_comm]
    exact (hN N le_rfl).le

end Subset
