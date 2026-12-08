/-
`subset.tex`, §7.b, proof of Proposition 7.4 (`prop:shiftquot`): the norm inequalities
`‖f(F, F†)‖ ≤ sup_k ‖f(F_k, F_k†)‖` for `F = ⨁_k F_k`, and `‖f(U, U†)‖, ‖f(U†, U)‖ ≤ sup_k ‖f(F_k, F_k†)‖`
for the unilateral shift `U` ("regard `F_k` as acting on the span of the first `k` basis vectors, and as
zero on its complement"; "reversing the order of the basis shows that `F_k` is unitarily equivalent to
`F_k†`").
-/

import Subset.BlockSum

open Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (adj adj_J inner_adj norm_adj_le)

variable {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem euclid_sum {k : ℕ} (u : EuclideanSpace ℂ (Fin k)) :
    u = ∑ i, u i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem isometry_single_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : ℕ}
    (Y : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] E) (f : Fin k → E)
    (hY : ∀ i, Y (EuclideanSpace.single i (1 : ℂ)) = f i) (u : EuclideanSpace ℂ (Fin k)) :
    Y u = ∑ i, u i • f i := by
  conv_lhs => rw [euclid_sum u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hY]

theorem inner_isometry_single {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k l : ℕ}
    (Y : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] E) (f : Fin k → E)
    (hY : ∀ i, Y (EuclideanSpace.single i (1 : ℂ)) = f i)
    (Z : EuclideanSpace ℂ (Fin l) →ₗᵢ[ℂ] E) (g : Fin l → E)
    (hZ : ∀ i, Z (EuclideanSpace.single i (1 : ℂ)) = g i) (h : ∀ i j, ⟪f i, g j⟫_ℂ = 0)
    (u : EuclideanSpace ℂ (Fin k)) (v : EuclideanSpace ℂ (Fin l)) : ⟪Y u, Z v⟫_ℂ = 0 := by
  rw [isometry_single_apply Y f hY, isometry_single_apply Z g hZ, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]

/-- `‖f(F, F†)‖ ≤ sup_k ‖f(F_k, F_k†)‖` for `F = ⨁_{k ≥ 1} F_k`. -/
theorem IsSumTruncShifts.norm_ncEval_le {F : HF →L[ℂ] HF} (hFF : IsSumTruncShifts F)
    (T : H →L[ℂ] H) (hT : ∀ k, 1 ≤ k → ∀ f, ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖)
    (f : FreeAlgebra ℂ (Fin 2)) : ‖ncEval F f‖ ≤ ‖ncEval T f‖ := by
  obtain ⟨b, hb⟩ := hFF
  have hon : ∀ k : ℕ, Orthonormal ℂ (fun j : Fin (k + 1) => b ⟨k, j⟩) := fun k =>
    b.orthonormal.comp _ sigma_mk_injective
  choose Y hY using fun k => exists_isometry_single _ (hon k)
  refine norm_ncEval_le_of_blocks (fun k => k + 1) (fun k => by omega) F Y ?_ ?_ ?_ T hT f
  · intro k
    refine clm_ext_single fun i => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hY, truncShift_single, hb]
    split_ifs with h'
    · rw [hY]
    · rw [map_zero]
  · intro k l hkl u v
    refine inner_isometry_single (Y k) _ (hY k) (Y l) _ (hY l) (fun i j => ?_) u v
    exact b.orthonormal.2 fun h => hkl (congrArg Sigma.fst h)
  · have h1 := b.dense_span
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h1
    refine h1.mono (Submodule.span_le.2 ?_)
    rintro _ ⟨⟨k, j⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem k ⟨EuclideanSpace.single j 1, hY k j⟩

omit [CompleteSpace HF] in
/-- A bounded sequence of operators which converges on a Hilbert basis converges strongly. -/
theorem tendsto_apply_of_hilbertBasis {α : Type} (b : HilbertBasis α ℂ HF) (A : ℕ → HF →L[ℂ] HF)
    (A' : HF →L[ℂ] HF) (C : ℝ) (hb : ∀ m, ‖A m‖ ≤ C)
    (h : ∀ a, Tendsto (fun m => A m (b a)) atTop (𝓝 (A' (b a)))) (x : HF) :
    Tendsto (fun m => A m x) atTop (𝓝 (A' x)) := by
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range b),
      Tendsto (fun m => A m y) atTop (𝓝 (A' y)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact h a
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul c y _ hy => simpa only [map_smul] using hy.const_smul c
  have hd := b.dense_span
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D := |C| + ‖A'‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hd x) (ε / (3 * D)) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hspan y hy) (ε / 3) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  rw [dist_eq_norm] at h1 hxy ⊢
  have e : A m x - A' x = A m (x - y) + (A m y - A' y) - A' (x - y) := by
    rw [map_sub, map_sub]; abel
  have h2 : ‖A m (x - y)‖ ≤ |C| * ‖x - y‖ :=
    ((A m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hb m).trans (le_abs_self C)) (norm_nonneg _))
  have h3 : ‖A' (x - y)‖ ≤ ‖A'‖ * ‖x - y‖ := A'.le_opNorm _
  have h4 : D * ‖x - y‖ < ε / 3 := by
    have := mul_lt_mul_of_pos_left hxy hD0
    have e2 : D * (ε / (3 * D)) = ε / 3 := by field_simp
    linarith
  have h5 : 0 ≤ ‖x - y‖ := norm_nonneg _
  rw [e]
  calc ‖A m (x - y) + (A m y - A' y) - A' (x - y)‖
      ≤ ‖A m (x - y)‖ + ‖A m y - A' y‖ + ‖A' (x - y)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by rw [hD] at h4; nlinarith

/-- `F_m ⊕ 0`: an operator which acts as `F_m` on the basis vectors `b (g i)`, `i < m` (where `g`
enumerates `{0, …, m−1}`), and as zero on the others, is an orthogonal sum of `F_m` and copies of
`F_1 = 0`. -/
theorem norm_ncEval_le_of_fin_block (b : HilbertBasis ℕ ℂ HF) (m : ℕ) (hm : 1 ≤ m) (g : Fin m → ℕ)
    (hginj : Function.Injective g) (hgsurj : ∀ l, l < m → ∃ i, g i = l) (hglt : ∀ i, g i < m)
    (A : HF →L[ℂ] HF)
    (hA1 : ∀ i : Fin m, A (b (g i)) = if h : (i : ℕ) + 1 < m then b (g ⟨i + 1, h⟩) else 0)
    (hA2 : ∀ l, m ≤ l → A (b l) = 0) (T : H →L[ℂ] H)
    (hT : ∀ k, 1 ≤ k → ∀ f, ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖)
    (f : FreeAlgebra ℂ (Fin 2)) : ‖ncEval A f‖ ≤ ‖ncEval T f‖ := by
  obtain ⟨Y0, hY0⟩ := exists_isometry_single (fun i : Fin m => b (g i))
    (b.orthonormal.comp _ hginj)
  have hon1 : ∀ l : ℕ, Orthonormal ℂ (fun _ : Fin 1 => b (m + l)) := fun l =>
    ⟨fun _ => b.orthonormal.1 _, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  choose Z hZ using fun l : ℕ => exists_isometry_single _ (hon1 l)
  let n : Option ℕ → ℕ := fun o => match o with
    | none => m
    | some _ => 1
  let Y : ∀ o, EuclideanSpace ℂ (Fin (n o)) →ₗᵢ[ℂ] HF := fun o => match o with
    | none => Y0
    | some l => Z l
  have hbb : ∀ i j : ℕ, i ≠ j → ⟪b i, b j⟫_ℂ = 0 := fun i j hij => b.orthonormal.2 hij
  refine norm_ncEval_le_of_blocks n (fun o => by cases o <;> simp [n, hm]) A Y ?_ ?_ ?_ T hT f
  · rintro (_ | l)
    · refine clm_ext_single fun i => ?_
      change A (Y0 _) = Y0 (truncShift m _)
      rw [hY0, truncShift_single, hA1]
      split_ifs with h'
      · rw [hY0]
      · rw [map_zero]
    · refine clm_ext_single fun i => ?_
      change A (Z l _) = Z l (truncShift 1 _)
      rw [hZ, truncShift_single, hA2 _ (Nat.le_add_right m l)]
      simp
  · rintro (_ | l) (_ | l') hne u v
    · exact absurd rfl hne
    · exact inner_isometry_single Y0 _ hY0 (Z l') _ (hZ l')
        (fun i j => hbb _ _ (by have := hglt i; omega)) u v
    · exact inner_isometry_single (Z l) _ (hZ l) Y0 _ hY0
        (fun i j => hbb _ _ (by have := hglt j; omega)) u v
    · exact inner_isometry_single (Z l) _ (hZ l) (Z l') _ (hZ l')
        (fun i j => hbb _ _ (fun h => hne (by rw [Nat.add_left_cancel h]))) u v
  · have h1 := b.dense_span
    rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h1
    refine h1.mono (Submodule.span_le.2 ?_)
    rintro _ ⟨l, rfl⟩
    by_cases hl : l < m
    · obtain ⟨i, hi⟩ := hgsurj l hl
      exact Submodule.mem_iSup_of_mem none ⟨EuclideanSpace.single i 1, by rw [← hi]; exact hY0 i⟩
    · obtain ⟨d, rfl⟩ : ∃ d, l = m + d := ⟨l - m, by omega⟩
      exact Submodule.mem_iSup_of_mem (some d) ⟨EuclideanSpace.single 0 1, hZ d 0⟩

/-- Proof of `prop:shiftquot`(b): `‖f(U, U†)‖ ≤ sup_k ‖f(F_k, F_k†)‖` and
`‖f(U†, U)‖ ≤ sup_k ‖f(F_k, F_k†)‖` for the unilateral shift `U`. -/
theorem IsUnilateralShift.norm_ncEval_le {U : HF →L[ℂ] HF} (hU : IsUnilateralShift U)
    (T : H →L[ℂ] H) (hT3 : ‖T‖ ≤ 3)
    (hT : ∀ k, 1 ≤ k → ∀ f, ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖)
    (f : FreeAlgebra ℂ (Fin 2)) :
    ‖ncEval U f‖ ≤ ‖ncEval T f‖ ∧ ‖ncEval (adjoint U) f‖ ≤ ‖ncEval T f‖ := by
  obtain ⟨b, hb⟩ := hU
  have hon : ∀ i j : ℕ, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 b.orthonormal
  have hbb : ∀ i j : ℕ, i ≠ j → ⟪b i, b j⟫_ℂ = 0 := fun i j hij => b.orthonormal.2 hij
  choose Y hY using fun m : ℕ => exists_isometry_single (fun i : Fin m => b (i : ℕ))
    (b.orthonormal.comp _ Fin.val_injective)
  -- `A m = F_m ⊕ 0`: `F_m` on the span of the first `m` basis vectors
  set A : ℕ → HF →L[ℂ] HF :=
    fun m => (Y m).toContinuousLinearMap ∘L truncShift m ∘L adj (Y m) with hAdef
  have ha : ∀ m l (h : l < m), adj (Y m) (b l) = EuclideanSpace.single ⟨l, h⟩ 1 :=
    fun m l h => by rw [← hY m ⟨l, h⟩, adj_J]
  have hz : ∀ m l, m ≤ l → adj (Y m) (b l) = 0 := fun m l h => by
    refine ext_inner_left ℂ fun u => ?_
    rw [inner_adj, inner_zero_right, isometry_single_apply (Y m) _ (hY m), sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, hbb _ _ (by have := i.2; omega), mul_zero]
  have hc : ∀ m l, A m (b l) = if l + 1 < m then b (l + 1) else 0 := by
    intro m l
    simp only [hAdef, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    by_cases h : l < m
    · rw [ha m l h, truncShift_single]
      by_cases h' : l + 1 < m
      · rw [dif_pos (show ((⟨l, h⟩ : Fin m) : ℕ) + 1 < m from h'), if_pos h']
        exact hY m ⟨l + 1, h'⟩
      · rw [dif_neg (show ¬ ((⟨l, h⟩ : Fin m) : ℕ) + 1 < m from h'), if_neg h', map_zero]
    · rw [hz m l (by omega), map_zero, map_zero, if_neg (by omega)]
  have hd : ∀ m l, adjoint (A m) (b l) = if 0 < l ∧ l < m then b (l - 1) else 0 := by
    intro m l
    apply b.repr.injective
    ext l'
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hc]
    by_cases h1 : l' + 1 < m <;> by_cases h2 : 0 < l ∧ l < m <;> simp [h1, h2, hon] <;> first | omega | exact if_congr (by omega) rfl rfl
  have he : ∀ l, adjoint U (b l) = if 0 < l then b (l - 1) else 0 := by
    intro l
    apply b.repr.injective
    ext l'
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hb]
    by_cases h2 : 0 < l <;> simp [h2, hon] <;> first | omega | exact if_congr (by omega) rfl rfl
  have hA : ∀ m, 1 ≤ m → ∀ f, ‖ncEval (A m) f‖ ≤ ‖ncEval T f‖ := fun m hm f =>
    norm_ncEval_le_of_fin_block b m hm (fun i => (i : ℕ)) Fin.val_injective
      (fun l hl => ⟨⟨l, hl⟩, rfl⟩) (fun i => i.2) (A m)
      (fun i => by rw [hc]; split_ifs <;> rfl) (fun l hl => by rw [hc, if_neg (by omega)]) T hT f
  have hA' : ∀ m, 1 ≤ m → ∀ f, ‖ncEval (adjoint (A m)) f‖ ≤ ‖ncEval T f‖ := fun m hm f =>
    norm_ncEval_le_of_fin_block b m hm (fun i => m - 1 - (i : ℕ))
      (fun i j h => Fin.ext (by have := i.2; have := j.2; simp only at h; omega))
      (fun l hl => ⟨⟨m - 1 - l, by omega⟩, by simp only; omega⟩)
      (fun i => by have := i.2; omega) (adjoint (A m))
      (fun i => by
        have hi := i.2
        rw [hd]
        by_cases h : (i : ℕ) + 1 < m
        · rw [dif_pos h, if_pos ⟨by omega, by omega⟩]
          congr 1
        · rw [dif_neg h, if_neg (by omega)])
      (fun l hl => by rw [hd, if_neg (by omega)]) T hT f
  have hn : ∀ m, ‖A (m + 1)‖ ≤ 3 := fun m => by
    have := hA (m + 1) (by omega) (FreeAlgebra.ι ℂ 0)
    rw [ncEval_ι0, ncEval_ι0] at this
    exact this.trans hT3
  have hn' : ∀ m, ‖adjoint (A (m + 1))‖ ≤ 3 := fun m => by
    rw [LinearIsometryEquiv.norm_map]; exact hn m
  have hs1 : ∀ x, Tendsto (fun m => A (m + 1) x) atTop (𝓝 (U x)) :=
    tendsto_apply_of_hilbertBasis b (fun m => A (m + 1)) U 3 hn fun l => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (l + 1)] with m hm
      rw [hc, if_pos (by omega), hb]
  have hs2 : ∀ x, Tendsto (fun m => adjoint (A (m + 1)) x) atTop (𝓝 (adjoint U x)) :=
    tendsto_apply_of_hilbertBasis b (fun m => adjoint (A (m + 1))) (adjoint U) 3 hn' fun l => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (l + 1)] with m hm
      rw [hd, he]
      by_cases h : 0 < l
      · rw [if_pos (⟨h, by omega⟩ : 0 < l ∧ l < m + 1), if_pos h]
      · rw [if_neg (fun h' : 0 < l ∧ l < m + 1 => h h'.1), if_neg h]
  refine ⟨norm_ncEval_le_of_strong hn hs1 hs2 f _ (norm_nonneg _) fun m => hA (m + 1) (by omega) f,
    norm_ncEval_le_of_strong (A := fun m => adjoint (A (m + 1))) (A' := adjoint U) hn' hs2
      (fun x => by simpa only [ContinuousLinearMap.adjoint_adjoint] using hs1 x) f _ (norm_nonneg _)
      fun m => hA' (m + 1) (by omega) f⟩

end Subset
