/-
`subset.tex`, §7.a: Proposition 7.1(a) (`prop:trace-calkin`) — `T = B + K` with `B` block-diagonal and
`K` of small trace norm. Definitions and the lemmas of the proof are in `Subset/Calkin.lean`.
-/

import Subset.Calkin
import Subset.TraceNorm

open Polynomial Module Filter Topology
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T K : H →L[ℂ] H}

/-- Standard facts on the trace norm (sum of the singular numbers): for a norm-convergent series
`K = Σ_n ι_{n+1} C_n ι_{n+1}†`, `‖K‖₁ ≤ Σ_n ‖C_n‖₁`. Proved in `Subset/TraceNorm.lean`. -/
theorem traceNormInf_le_tsum (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (K : H →L[ℂ] H)
    (hK : HasSum (fun n => 𝔗.Eop ι n) K)
    (hs : Summable fun n => traceNorm (𝔗.T (n + 1) - 𝔗.D n)) :
    traceNormInf K ≤ ENNReal.ofReal (∑' n, traceNorm (𝔗.T (n + 1) - 𝔗.D n)) :=
  traceNormInf_le_tsum' ι K hK hs

/-- A truncated-shift sum is nilpotent on `Mᗮ`: `A^N = 0` there, `N = dim`. -/
theorem _root_.Subset.IsTruncShifts.pow_eq_zero {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : E →L[ℂ] E} {M : Submodule ℂ E}
    {ι' : Type} {len : ι' → ℕ} {w : ι' → ℝ} (h : IsTruncShifts A M len w) (y : E) (hy : y ∈ Mᗮ) :
    (A ^ finrank ℂ E) y = 0 := by
  obtain ⟨f, hf, hspan, hA⟩ := h
  have key : ∀ (k : ℕ) (i : ι') (j : Fin (len i)), len i ≤ (j : ℕ) + k → (A ^ k) (f ⟨i, j⟩) = 0 := by
    intro k
    induction k with
    | zero => intro i j hj; exact absurd j.2 (by omega)
    | succ k ih =>
      intro i j hj
      rw [pow_succ, mul_apply_eq_comp, hA]
      split_ifs with h1
      · rw [map_smul, ih i ⟨j + 1, h1⟩ (by simp only; omega), smul_zero]
      · exact map_zero _
  have hlen : ∀ i, len i ≤ finrank ℂ E := fun i => by
    have hinj : Function.Injective (fun j : Fin (len i) => (⟨i, j⟩ : Σ i : ι', Fin (len i))) :=
      fun a b hab => by simpa using hab
    have := (hf.comp _ hinj).linearIndependent.fintype_card_le_finrank
    simpa using this
  rw [← hspan] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact key _ i j ((hlen i).trans (Nat.le_add_left _ _))
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- `D_n` is nilpotent on `L_{n+1} = K_{n+1} ⊖ V_n K_n` (§7, first paragraph: `B_{n+1}` is nilpotent). -/
theorem D_pow_perp_eq_zero (𝔗 : Tower) (n : ℕ) :
    ∃ k : ℕ, ∀ y : 𝔗.K (n + 1), (∀ v, ⟪𝔗.V n v, y⟫_ℂ = 0) → (𝔗.D n ^ k) y = 0 := by
  by_cases hn : n % 3 = 2
  · obtain ⟨ι', len, w, -, hsh⟩ := 𝔗.shifts_conv n hn
    refine ⟨_, fun y hy => hsh.pow_eq_zero y ?_⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    exact hy v
  · obtain ⟨Vt, horth, hD, -, ι', len, w, -, hsh⟩ := 𝔗.shifts_sep n hn
    obtain ⟨kT, hkT⟩ := (𝔗.block n).nilpotent
    refine ⟨kT + finrank ℂ (𝔗.K (n + 1)), fun y hy => ?_⟩
    set u := adjoint Vt.toContinuousLinearMap y with hu
    have h2 : y - Vt u ∈ (LinearMap.range (𝔗.V n).toLinearMap ⊔ LinearMap.range Vt.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨_, ⟨v, rfl⟩, _, ⟨v', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      have e1 : ⟪𝔗.V n v, y - Vt u⟫_ℂ = 0 := by
        rw [inner_sub_right, hy v, horth v u, sub_zero]
      have e2 : ⟪Vt v', y - Vt u⟫_ℂ = 0 := by
        rw [inner_sub_right, LinearIsometry.inner_map_map, hu,
          ContinuousLinearMap.adjoint_inner_right]
        exact sub_self _
      change ⟪𝔗.V n v + Vt v', y - Vt u⟫_ℂ = 0
      rw [inner_add_left, e1, e2, add_zero]
    have h3 : (𝔗.D n ^ (kT + finrank ℂ (𝔗.K (n + 1)))) (y - Vt u) = 0 := by
      rw [pow_add, mul_apply_eq_comp, hsh.pow_eq_zero _ h2, map_zero]
    have h4 : (𝔗.D n ^ (kT + finrank ℂ (𝔗.K (n + 1)))) (Vt u) = 0 := by
      have := DFunLike.congr_fun (pow_comp_of_comp _ _ _ hD (kT + finrank ℂ (𝔗.K (n + 1)))) u
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
      rw [this, pow_add, hkT, zero_mul]
      simp
    have e : y = (y - Vt u) + Vt u := by abel
    rw [e, map_add, h3, h4, add_zero]

/-- The summands of `B`: `M_0 = ι₀ K₀`, `M_{n+1} = ι_{n+1} L_{n+1}`. -/
def Msum (𝔗 : Tower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) : ℕ → Submodule ℂ H
  | 0 => LinearMap.range (ι 0).toLinearMap
  | n + 1 => ((LinearMap.range (𝔗.V n).toLinearMap)ᗮ).map (ι (n + 1)).toLinearMap

theorem mem_Msum_succ (n : ℕ) (x : H) :
    x ∈ Msum 𝔗 ι (n + 1) ↔ ∃ y : 𝔗.K (n + 1), (∀ v, ⟪𝔗.V n v, y⟫_ℂ = 0) ∧ ι (n + 1) y = x := by
  rw [Msum, Submodule.mem_map]
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  rw [Submodule.mem_orthogonal]
  exact ⟨fun h v => h _ ⟨v, rfl⟩, by rintro h _ ⟨v, rfl⟩; exact h v⟩

theorem Msum_le_range (n : ℕ) : Msum 𝔗 ι n ≤ LinearMap.range (ι n).toLinearMap := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    intro x hx
    obtain ⟨y, -, rfl⟩ := (mem_Msum_succ n x).1 hx
    exact ⟨y, rfl⟩

theorem Msum_orth (hι : IsEmbed 𝔗.V ι) (m k : ℕ) (x y : H) (hx : x ∈ Msum 𝔗 ι m)
    (hy : y ∈ Msum 𝔗 ι (m + k + 1)) : ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨u, rfl⟩ := Msum_le_range m hx
  obtain ⟨y', hy', rfl⟩ := (mem_Msum_succ _ y).1 hy
  change ⟪ι m u, _⟫_ℂ = 0
  rw [← J_upV hι m k u, ← hι.comp, LinearIsometry.inner_map_map]
  exact hy' _

theorem range_le_iSup_Msum (hι : IsEmbed 𝔗.V ι) (n : ℕ) :
    LinearMap.range (ι n).toLinearMap ≤ ⨆ m, Msum 𝔗 ι m := by
  induction n with
  | zero => exact le_iSup (Msum 𝔗 ι) 0
  | succ n ih =>
    rintro _ ⟨v, rfl⟩
    set u := adjoint (𝔗.V n).toContinuousLinearMap v
    have e : v = 𝔗.V n u + (v - 𝔗.V n u) := by abel
    change ι (n + 1) v ∈ _
    rw [e, map_add, hι.comp]
    refine add_mem (ih ⟨u, rfl⟩) (le_iSup (Msum 𝔗 ι) (n + 1) ?_)
    exact (mem_Msum_succ n _).2 ⟨_, 𝔗.sub_VVadj_perp n v, rfl⟩

/-- `B = T − K` is an orthogonal direct sum of nilpotent operators on finite-dimensional spaces:
on `ι₀ K₀` it is `T₀`, and on `ι_{n+1} L_{n+1}` it is `D_n` restricted to `L_{n+1}`, i.e. `B_{n+1}`. -/
theorem IsLimitOp.isOrthSumNilpotent_B (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (hK : HasSum (fun n => 𝔗.Eop ι n) K) : IsOrthSumNilpotent (T - K) := by
  refine ⟨Msum 𝔗 ι, fun n => ?_, fun m n hmn x hx y hy => ?_, ?_, fun n => ?_⟩
  · cases n with
    | zero => exact inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (ι 0).toLinearMap))
    | succ n => exact inferInstanceAs (FiniteDimensional ℂ
        (((LinearMap.range (𝔗.V n).toLinearMap)ᗮ).map (ι (n + 1)).toLinearMap))
  · rcases lt_or_gt_of_ne hmn with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact Msum_orth hι m k x y hx hy
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [← inner_conj_symm, Msum_orth hι n k y x hy hx, map_zero]
  · refine Submodule.dense_iff_topologicalClosure_eq_top.1 (Metric.dense_iff.2 fun x r hr => ?_)
    obtain ⟨N, hN⟩ := hι.dense x (r / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN N le_rfl
    refine ⟨ι N v, ?_, range_le_iSup_Msum hι N ⟨v, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    linarith
  · cases n with
    | zero =>
      have h0 : ∀ x ∈ Msum 𝔗 ι 0, (T - K) x = 0 := by
        rintro _ ⟨v, rfl⟩
        change (T - K) (ι 0 v) = 0
        rw [hT.B_ι hι hK]
        change ι 0 (𝔗.T 0 v) = 0
        rw [𝔗.T_zero]; simp
      exact ⟨fun x hx => by rw [h0 x hx]; exact zero_mem _, 1, fun x hx => by
        rw [pow_one]; exact h0 x hx⟩
    | succ n =>
      have hB : ∀ y : 𝔗.K (n + 1), (∀ v, ⟪𝔗.V n v, y⟫_ℂ = 0) →
          (T - K) (ι (n + 1) y) = ι (n + 1) (𝔗.D n y) := fun y hy => by
        rw [hT.B_ι hι hK, 𝔗.Bn_succ_perp n y hy]
      have hpow : ∀ (k : ℕ) (y : 𝔗.K (n + 1)), (∀ v, ⟪𝔗.V n v, y⟫_ℂ = 0) →
          ((T - K) ^ k) (ι (n + 1) y) = ι (n + 1) ((𝔗.D n ^ k) y) ∧
            ∀ v, ⟪𝔗.V n v, (𝔗.D n ^ k) y⟫_ℂ = 0 := by
        intro k
        induction k with
        | zero => intro y hy; exact ⟨rfl, hy⟩
        | succ k ih =>
          intro y hy
          obtain ⟨h1, h2⟩ := ih y hy
          rw [pow_succ', mul_apply_eq_comp, h1, hB _ h2, pow_succ',
            mul_apply_eq_comp]
          exact ⟨rfl, 𝔗.D_perp n _ h2⟩
      obtain ⟨k, hk⟩ := 𝔗.D_pow_perp_eq_zero n
      refine ⟨fun x hx => ?_, k, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_Msum_succ n x).1 hx
        rw [hB y hy]
        exact (mem_Msum_succ n _).2 ⟨_, 𝔗.D_perp n y hy, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := (mem_Msum_succ n x).1 hx
        rw [(hpow k y hy).1, hk y hy, map_zero]

/-- **Proposition 7.1(a)** (`prop:trace-calkin`). Suppose `‖T_{n+1} − D_n‖₁ ≤ ξ_{n+1}` for all `n ≥ 0`
with `Σ ξ_n < ∞`. Then `T = B + K`, where `B = T₀ ⊕ ⨁ B_{n+1}` (i.e. `B ι₀ = ι₀ T₀` and
`B ι_{n+1} x = ι_{n+1} D_n x` for `x ∈ L_{n+1} = K_{n+1} ⊖ V_n K_n`) is an orthogonal direct sum of
nilpotent operators on finite-dimensional spaces, `‖B‖ ≤ max{sup ‖T_n‖, 1 + τ₀}`,
`K = Σ_n ι_{n+1}(T_{n+1} − D_n)ι_{n+1}†` and `‖K‖₁ ≤ Σ ξ_n`; `‖[T, P_n]‖ → 0` and `T` is quasidiagonal. -/
theorem IsLimitOp.trace_calkin_a (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (ξ : ℕ → ℝ)
    (hξ : ∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ ξ (n + 1))
    (hsum : Summable fun n => ξ (n + 1)) :
    ∃ B K : H →L[ℂ] H, T = B + K ∧
      B ∘L (ι 0).toContinuousLinearMap = (ι 0).toContinuousLinearMap ∘L 𝔗.T 0 ∧
      (∀ n (x : 𝔗.K (n + 1)), (∀ v, ⟪𝔗.V n v, x⟫_ℂ = 0) →
        B (ι (n + 1) x) = ι (n + 1) (𝔗.D n x)) ∧
      IsOrthSumNilpotent B ∧
      ‖B‖ ≤ max (⨆ n, ‖𝔗.T n‖) (1 + 𝔗.τ 0) ∧
      HasSum (fun n => 𝔗.Eop ι n) K ∧
      traceNormInf K ≤ ENNReal.ofReal (∑' n, ξ (n + 1)) ∧
      Tendsto (fun n => ‖T * Pr (ι n) - Pr (ι n) * T‖) atTop (𝓝 0) ∧
      IsQuasidiagonal T := by
  have hsE := summable_Eop ι ξ hξ hsum
  obtain ⟨K, hK⟩ := hsE
  have hst : Summable fun n => traceNorm (𝔗.T (n + 1) - 𝔗.D n) :=
    Summable.of_nonneg_of_le (fun n => traceNorm_nonneg _) hξ hsum
  have hcomm := hT.comm_tendsto hι hK
  refine ⟨T - K, K, by abel, ?_, ?_, hT.isOrthSumNilpotent_B hι hK, hT.norm_B_le hι hK, hK, ?_,
    hcomm, isQuasidiagonal_of_comm hι T hcomm⟩
  · ext v
    exact hT.B_ι hι hK 0 v
  · intro n x hx
    rw [hT.B_ι hι hK, 𝔗.Bn_succ_perp n x hx]
  · exact (traceNormInf_le_tsum ι K hK hst).trans
      (ENNReal.ofReal_le_ofReal (hst.tsum_le_tsum hξ hsum))

end Tower

end Subset
