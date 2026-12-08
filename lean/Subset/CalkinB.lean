/-
`subset.tex`, §7.a: Proposition 7.1(b) (`prop:trace-calkin`) — `‖A‖_ess = ‖A‖` on `C*(T)`, and `C*(T)`
contains no non-zero compact operator. Definitions (`essNorm`, `Cstar`) are in `Subset/Calkin.lean`.
-/

import Subset.Calkin

open Polynomial Module Filter Topology
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

section NC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem ncEval_ι0 (A : E →L[ℂ] E) : ncEval A (FreeAlgebra.ι ℂ 0) = A := by
  simp [ncEval]

theorem ncEval_ι1 (A : E →L[ℂ] E) : ncEval A (FreeAlgebra.ι ℂ 1) = adjoint A := by
  simp [ncEval]

/-- If `D Y = Y t` and `D† Y = Y t†`, then `f(D, D†) Y = Y f(t, t†)`. -/
theorem ncEval_comp_of_comp (D : F →L[ℂ] F) (t : E →L[ℂ] E) (Y : E →L[ℂ] F)
    (h1 : D ∘L Y = Y ∘L t) (h2 : adjoint D ∘L Y = Y ∘L adjoint t) (f : FreeAlgebra ℂ (Fin 2)) :
    ncEval D f ∘L Y = Y ∘L ncEval t f := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    fin_cases i
    · simpa [ncEval_ι0] using h1
    · simpa [ncEval_ι1] using h2
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    change (ncEval D a ∘L ncEval D b) ∘L Y = Y ∘L (ncEval t a ∘L ncEval t b)
    rw [ContinuousLinearMap.comp_assoc, hb, ← ContinuousLinearMap.comp_assoc, ha,
      ContinuousLinearMap.comp_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ha, hb]

/-- `f(A, A†)` is bounded and Lipschitz in `A` on the ball of radius `3`, uniformly in the space. -/
theorem ncEval_lipschitz (f : FreeAlgebra ℂ (Fin 2)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] (A B : E →L[ℂ] E), ‖A‖ ≤ 3 → ‖B‖ ≤ 3 →
      ‖ncEval A f‖ ≤ M ∧ ‖ncEval A f - ncEval B f‖ ≤ L * ‖A - B‖ := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨‖r‖, 0, norm_nonneg _, le_rfl, fun E _ _ _ A B _ _ => ⟨?_, ?_⟩⟩
    · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      refine (norm_smul_le _ _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    · rw [AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | grade1 i =>
    refine ⟨3, 1, by norm_num, by norm_num, fun E _ _ _ A B hA _ => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, ncEval_ι0, one_mul, le_refl, and_true]; exact hA
    · simp only [Fin.mk_one, ncEval_ι1, one_mul, ← map_sub, LinearIsometryEquiv.norm_map,
        le_refl, and_true]
      exact hA
  | mul a b ha hb =>
    obtain ⟨Ma, La, hMa, hLa, ha⟩ := ha
    obtain ⟨Mb, Lb, hMb, hLb, hb⟩ := hb
    refine ⟨Ma * Mb, Ma * Lb + La * Mb, by positivity, by positivity,
      fun E _ _ _ A B hA hB => ?_⟩
    obtain ⟨a1, a2⟩ := ha E A B hA hB
    obtain ⟨b1, b2⟩ := hb E A B hA hB
    obtain ⟨b3, -⟩ := hb E B A hB hA
    rw [map_mul, map_mul]
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul a1 b1 (norm_nonneg _) hMa), ?_⟩
    have e : ncEval A a * ncEval A b - ncEval B a * ncEval B b =
        ncEval A a * (ncEval A b - ncEval B b) + (ncEval A a - ncEval B a) * ncEval B b := by
      noncomm_ring
    rw [e]
    have h1 := (norm_mul_le (ncEval A a) (ncEval A b - ncEval B b)).trans
      (mul_le_mul a1 b2 (norm_nonneg _) hMa)
    have h2 := (norm_mul_le (ncEval A a - ncEval B a) (ncEval B b)).trans
      (mul_le_mul a2 b3 (norm_nonneg _) (mul_nonneg hLa (norm_nonneg _)))
    refine (norm_add_le _ _).trans ?_
    nlinarith
  | add a b ha hb =>
    obtain ⟨Ma, La, hMa, hLa, ha⟩ := ha
    obtain ⟨Mb, Lb, hMb, hLb, hb⟩ := hb
    refine ⟨Ma + Mb, La + Lb, by positivity, by positivity, fun E _ _ _ A B hA hB => ?_⟩
    obtain ⟨a1, a2⟩ := ha E A B hA hB
    obtain ⟨b1, b2⟩ := hb E A B hA hB
    rw [map_add, map_add]
    refine ⟨(norm_add_le _ _).trans (add_le_add a1 b1), ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a2 b2)

/-- The range of `f ↦ f(T, T†)` is closed under adjoints. -/
theorem star_ncEval_mem (T : E →L[ℂ] E) (f : FreeAlgebra ℂ (Fin 2)) :
    ∃ g, ncEval T g = star (ncEval T f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨algebraMap ℂ _ (star r), ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, star_smul, star_one]
  | grade1 i =>
    fin_cases i
    · exact ⟨FreeAlgebra.ι ℂ 1, by
        simp only [Fin.zero_eta, ncEval_ι0, ncEval_ι1, ContinuousLinearMap.star_eq_adjoint]⟩
    · exact ⟨FreeAlgebra.ι ℂ 0, by
        simp only [Fin.mk_one, ncEval_ι0, ncEval_ι1, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_adjoint]⟩
  | mul a b ha hb =>
    obtain ⟨ga, ha⟩ := ha
    obtain ⟨gb, hb⟩ := hb
    exact ⟨gb * ga, by rw [map_mul, map_mul, star_mul, ha, hb]⟩
  | add a b ha hb =>
    obtain ⟨ga, ha⟩ := ha
    obtain ⟨gb, hb⟩ := hb
    exact ⟨ga + gb, by rw [map_add, map_add, star_add, ha, hb]⟩

/-- `C*(T)` is the norm closure of `{f(T, T†)}`. -/
theorem Cstar_eq_closure (T : E →L[ℂ] E) :
    (Cstar T : Set (E →L[ℂ] E)) = closure (Set.range (ncEval T)) := by
  have h1 : (StarAlgebra.adjoin ℂ ({T} : Set (E →L[ℂ] E)) : Set (E →L[ℂ] E)) =
      Set.range (ncEval T) := by
    apply Set.Subset.antisymm
    · let S : StarSubalgebra ℂ (E →L[ℂ] E) :=
        { (ncEval T).range with
          star_mem' := by
            rintro _ ⟨f, rfl⟩
            obtain ⟨g, hg⟩ := star_ncEval_mem T f
            exact ⟨g, hg⟩ }
      have : StarAlgebra.adjoin ℂ ({T} : Set (E →L[ℂ] E)) ≤ S :=
        StarAlgebra.adjoin_le (by
          intro x hx
          rw [Set.mem_singleton_iff.1 hx]
          exact ⟨FreeAlgebra.ι ℂ 0, ncEval_ι0 T⟩)
      intro x hx
      exact this hx
    · rintro _ ⟨f, rfl⟩
      induction f using FreeAlgebra.induction with
      | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem _ r
      | grade1 i =>
        fin_cases i
        · simp only [Fin.zero_eta, ncEval_ι0]
          exact StarAlgebra.self_mem_adjoin_singleton ℂ T
        · simp only [Fin.mk_one, ncEval_ι1, ← ContinuousLinearMap.star_eq_adjoint]
          exact StarAlgebra.star_self_mem_adjoin_singleton ℂ T
      | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
  rw [← h1]
  rfl

end NC

section Weak

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A compact operator maps a bounded weakly null sequence to a norm-null sequence. -/
theorem IsCompactOperator.tendsto_of_weakly_null {C : H →L[ℂ] H} (hC : IsCompactOperator C)
    (w : ℕ → H) (hw : ∀ n, ‖w n‖ ≤ 1) (hweak : ∀ x, Tendsto (fun n => ⟪x, w n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => C (w n)) atTop (𝓝 0) := by
  obtain ⟨Kc, hKc, hsub⟩ := hC.image_closedBall_subset_compact 1
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmem : ∀ n, C (w (ns n)) ∈ Kc := fun n =>
    hsub ⟨w (ns n), by simpa using hw (ns n), rfl⟩
  obtain ⟨y, -, φ, hφ, hlim⟩ := hKc.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have h1 : Tendsto (fun k => ⟪y, C (w (ns (φ k)))⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hlim
  have h2 : Tendsto (fun k => ⟪y, C (w (ns (φ k)))⟫_ℂ) atTop (𝓝 0) := by
    have := (hweak (adjoint C y)).comp (hns.comp hφ.tendsto_atTop)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hy : y = 0 := inner_self_eq_zero.1 (tendsto_nhds_unique h1 h2)
  rw [hy] at hlim
  exact hlim

end Weak

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

theorem norm_T_sub_D_le (𝔗 : Tower) (n : ℕ) : ‖𝔗.T (n + 1) - 𝔗.D n‖ ≤ 𝔗.η (n + 1) := by
  have h := 𝔗.low_diff n X (by rw [natDegree_X]; exact 𝔗.d_pos n)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 1
  rwa [aeval_X, aeval_X, hl, mul_one] at h

theorem norm_D_le_three (𝔗 : Tower) (n : ℕ) : ‖𝔗.D n‖ ≤ 3 :=
  (𝔗.norm_D_le n).trans (max_le (ciSup_le 𝔗.norm_T_le_three) (by linarith [𝔗.τ_le 0]))

theorem η_tendsto (𝔗 : Tower) : Tendsto (fun n => 𝔗.η (n + 1)) atTop (𝓝 0) :=
  squeeze_zero (fun n => (𝔗.η_pos n).le) 𝔗.η_le
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))

/-- Proof of `prop:trace-calkin`(b): at a separation level `n` there is a vector
`w = ι_{n+1} Ṽ_n v` of norm at most one, orthogonal to `ι_n K_n`, on which `f(T, T†)` almost attains
`‖f(T_n, T_n†)‖`. -/
theorem IsLimitOp.exists_w (hι : IsEmbed 𝔗.V ι) (f : FreeAlgebra ℂ (Fin 2)) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ n, ‖ncEval (𝔗.T (n + 1)) f - ncEval (𝔗.D n) f‖ ≤ L * ‖𝔗.T (n + 1) - 𝔗.D n‖)
    (n : ℕ) (hn : n % 3 ≠ 2) :
    ∃ w : H, ‖w‖ ≤ 1 ∧ (∀ u : 𝔗.K n, ⟪ι n u, w⟫_ℂ = 0) ∧
      ‖ncEval (𝔗.T n) f‖ - (1 / 2) ^ n - L * 𝔗.η (n + 1) - ncErr ι T f (n + 1)
        ≤ ‖ncEval T f w‖ := by
  obtain ⟨Vt, horth, hD, hDadj, -⟩ := 𝔗.shifts_sep n hn
  obtain ⟨v, hv1, hv⟩ := (ncEval (𝔗.T n) f).exists_lt_apply_of_lt_opNorm
    (show ‖ncEval (𝔗.T n) f‖ - (1 / 2) ^ n < ‖ncEval (𝔗.T n) f‖ by
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith)
  have hVt : ‖Vt v‖ ≤ 1 := by rw [LinearIsometry.norm_map]; exact hv1.le
  refine ⟨ι (n + 1) (Vt v), by rwa [LinearIsometry.norm_map], fun u => ?_, ?_⟩
  · rw [← hι.comp, LinearIsometry.inner_map_map]; exact horth u v
  · have h1 := ncErr_apply (ι := ι) (T := T) f (n + 1) (Vt v)
    have h2 : ncEval (𝔗.D n) f (Vt v) = Vt (ncEval (𝔗.T n) f v) :=
      DFunLike.congr_fun (ncEval_comp_of_comp _ _ _ hD hDadj f) v
    have h3 : ‖ncEval (𝔗.T (n + 1)) f (Vt v) - ncEval (𝔗.D n) f (Vt v)‖ ≤ L * 𝔗.η (n + 1) := by
      have := (ncEval (𝔗.T (n + 1)) f - ncEval (𝔗.D n) f).le_opNorm (Vt v)
      have h4 := (hL n).trans (mul_le_mul_of_nonneg_left (𝔗.norm_T_sub_D_le n) hL0)
      have h5 : 0 ≤ L * 𝔗.η (n + 1) := mul_nonneg hL0 (𝔗.η_pos n).le
      calc _ ≤ ‖ncEval (𝔗.T (n + 1)) f - ncEval (𝔗.D n) f‖ * ‖Vt v‖ := this
        _ ≤ (L * 𝔗.η (n + 1)) * 1 := mul_le_mul h4 hVt (norm_nonneg _) h5
        _ = _ := mul_one _
    rw [h2] at h3
    have h6 := norm_sub_norm_le (Vt (ncEval (𝔗.T n) f v)) (ncEval (𝔗.T (n + 1)) f (Vt v))
    rw [norm_sub_rev, LinearIsometry.norm_map] at h6
    have h7 := norm_sub_norm_le (ι (n + 1) (ncEval (𝔗.T (n + 1)) f (Vt v)))
      (ncEval T f (ι (n + 1) (Vt v)))
    rw [norm_sub_rev, LinearIsometry.norm_map] at h7
    have h8 : ncErr ι T f (n + 1) * ‖Vt v‖ ≤ ncErr ι T f (n + 1) :=
      mul_le_of_le_one_right (norm_nonneg _) hVt
    linarith

/-- Proof of `prop:trace-calkin`(b): `‖f(T, T†) + C‖ ≥ ‖f(T, T†)‖` for every compact `C`. -/
theorem IsLimitOp.norm_le_norm_sub_compact (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (f : FreeAlgebra ℂ (Fin 2))
    (C : H →L[ℂ] H) (hC : IsCompactOperator C) : ‖ncEval T f‖ ≤ ‖ncEval T f - C‖ := by
  obtain ⟨M, L, -, hL0, hML⟩ := ncEval_lipschitz f
  have hL : ∀ n, ‖ncEval (𝔗.T (n + 1)) f - ncEval (𝔗.D n) f‖ ≤ L * ‖𝔗.T (n + 1) - 𝔗.D n‖ :=
    fun n => (hML _ _ _ (𝔗.norm_T_le_three (n + 1)) (𝔗.norm_D_le_three n)).2
  choose w hw1 hw2 hw3 using fun k : ℕ =>
    IsLimitOp.exists_w (ι := ι) (T := T) hι f L hL0 hL (3 * k) (by omega)
  have h3 : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => (by omega : k ≤ 3 * k)) tendsto_id
  have h31 : Tendsto (fun k : ℕ => 3 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => (by omega : k ≤ 3 * k + 1)) tendsto_id
  have hweak : ∀ x, Tendsto (fun k => ⟪x, w k⟫_ℂ) atTop (𝓝 0) := by
    intro x
    refine squeeze_zero_norm (fun k => ?_) ((Hyp.proj_tendsto hι x).comp h3)
    have e : ⟪x, w k⟫_ℂ = ⟪x - proj (ι (3 * k)) x, w k⟫_ℂ := by
      rw [inner_sub_left, proj, hw2, sub_zero]
    rw [e]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hw1 k))
  have hCw := (IsCompactOperator.tendsto_of_weakly_null hC w hw1 hweak).norm
  rw [norm_zero] at hCw
  have hlim : Tendsto (fun k => ‖ncEval (𝔗.T (3 * k)) f‖ - (1 / 2) ^ (3 * k)
      - L * 𝔗.η (3 * k + 1) - ncErr ι T f (3 * k + 1) - ‖C (w k)‖) atTop (𝓝 ‖ncEval T f‖) := by
    have a1 := (hT.norm_ncEval_tendsto hι f).comp h3
    have a2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp h3
    have a3 := (𝔗.η_tendsto.comp h3).const_mul L
    have a4 := (hT.ncErr_tendsto hι f).comp h31
    simpa using (((a1.sub a2).sub a3).sub a4).sub hCw
  refine le_of_tendsto' hlim fun k => ?_
  have h4 := (ncEval T f - C).le_opNorm (w k)
  have h5 : ‖ncEval T f - C‖ * ‖w k‖ ≤ ‖ncEval T f - C‖ :=
    mul_le_of_le_one_right (norm_nonneg _) (hw1 k)
  have h6 := norm_sub_norm_le (ncEval T f (w k)) (C (w k))
  have h7 := hw3 k
  rw [sub_apply] at h4
  linarith

/-- `‖A + C‖ ≥ ‖A‖` for `A ∈ C*(T)` and `C` compact. -/
theorem IsLimitOp.norm_le_norm_sub_compact' (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (A : H →L[ℂ] H)
    (hA : A ∈ Cstar T) (C : H →L[ℂ] H) (hC : IsCompactOperator C) : ‖A‖ ≤ ‖A - C‖ := by
  have hA' : A ∈ closure (Set.range (ncEval T)) := by rw [← Cstar_eq_closure]; exact hA
  have hcl : IsClosed {A : H →L[ℂ] H | ‖A‖ ≤ ‖A - C‖} :=
    isClosed_le continuous_norm (continuous_norm.comp (continuous_id.sub continuous_const))
  refine closure_minimal ?_ hcl hA'
  rintro _ ⟨f, rfl⟩
  exact hT.norm_le_norm_sub_compact hι f C hC

/-- **Proposition 7.1(b)** (`prop:trace-calkin`), first assertion. In every tower,
`‖A‖_ess = ‖A‖` for all `A ∈ C*(T)`. -/
theorem IsLimitOp.essNorm_eq (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    ∀ A ∈ Cstar T, essNorm A = ‖A‖ := by
  intro A hA
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨0, isCompactOperator_zero, by rw [sub_zero]⟩)
    (le_csInf ⟨_, 0, isCompactOperator_zero, rfl⟩ ?_)
  · rintro r ⟨C, -, rfl⟩; exact norm_nonneg _
  · rintro r ⟨C, hC, rfl⟩
    exact hT.norm_le_norm_sub_compact' hι A hA C hC

/-- **Proposition 7.1(b)**, second assertion: `C*(T)` contains no non-zero compact operator. -/
theorem IsLimitOp.no_compact (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    ∀ A ∈ Cstar T, IsCompactOperator A → A = 0 := by
  intro A hA hc
  have := hT.norm_le_norm_sub_compact' hι A hA A hc
  rw [sub_self, norm_zero] at this
  exact norm_le_zero_iff.1 this

end Tower

end Subset
