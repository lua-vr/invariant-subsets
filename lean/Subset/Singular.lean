/-
`subset.tex`, §7.a: Proposition 7.2 (`prop:singular-envelope`) — prescribed singular numbers.

The proposition says "a standard tower can be chosen so that `s_j(K) ≤ b_j`". It is split into
* `Tower.SingData 𝔗 b` : the requirements which the proof imposes on the tower (ranks `a_{n+1}` of
  `T_{n+1} − D_n`, trace-norm bounds `ξ_{n+1} ≤ 2^{-n-1} b_{A_{n+1}}`, `A_n = a_1 + ⋯ + a_n`);
* `Tower.IsLimitOp.singular_envelope` : in a tower with these properties, `s_h(K) ≤ b_h` for all `h ≥ 1`;
* the existence of such towers is part of `Subset.exists_tower_structure` (`Subset/Structure.lean`).
The singular numbers are the approximation numbers `sNum` (`Subset/Calkin.lean`).
-/

import Subset.Calkin
import Subset.GridAux

open Polynomial Module Filter Topology
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

namespace Tower

/-- The requirements of the proof of `prop:singular-envelope` on a tower, for a sequence `(b_j)`:
numbers `a_{n+1} ≥ rank (T_{n+1} − D_n)` (in the paper `a_{n+1} = 4 d_n − 1` at a separation step and
`2m + 1` at a conversion step) and `ξ_{n+1} ≥ ‖T_{n+1} − D_n‖₁` with
`ξ_{n+1} ≤ 2^{-n-1} b_{A_{n+1}}`, where `A_n = a_1 + ⋯ + a_n`. -/
structure SingData (𝔗 : Tower) (b : ℕ → ℝ) where
  /-- the rank bounds `a_n` (`n ≥ 1`) -/
  a : ℕ → ℕ
  /-- the trace-norm bounds `ξ_n` (`n ≥ 1`) -/
  ξ : ℕ → ℝ
  /-- `rank (T_{n+1} − D_n) ≤ a_{n+1}` -/
  rank_le : ∀ n, finrank ℂ (LinearMap.range
    ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) : 𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1)))
      ≤ a (n + 1)
  /-- `‖T_{n+1} − D_n‖₁ ≤ ξ_{n+1}` -/
  trace_le : ∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ ξ (n + 1)
  /-- `ξ_{n+1} ≤ 2^{-n-1} b_{A_{n+1}}` -/
  ξ_le : ∀ n, ξ (n + 1) ≤ (1 / 2) ^ (n + 1) * b (∑ i ∈ Finset.range (n + 1), a (i + 1))

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- `A_n = a_1 + ⋯ + a_n`. -/
def SingData.A {b : ℕ → ℝ} (S : 𝔗.SingData b) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, S.a (i + 1)

theorem SingData.A_mono {b : ℕ → ℝ} (S : 𝔗.SingData b) : Monotone S.A := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem SingData.ξ_nonneg {b : ℕ → ℝ} (S : 𝔗.SingData b) (n : ℕ) : 0 ≤ S.ξ (n + 1) :=
  (traceNorm_nonneg _).trans (S.trace_le n)

/-- In the situation of `prop:singular-envelope`, `Σ ξ_n < ∞`. -/
theorem SingData.summable {b : ℕ → ℝ}
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (S : 𝔗.SingData b) :
    Summable fun n => S.ξ (n + 1) := by
  have hg : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * max (b 0) (b 1) := by
    simp only [pow_succ]
    exact (summable_geometric_two.mul_right _).mul_right _
  refine Summable.of_nonneg_of_le S.ξ_nonneg (fun n => (S.ξ_le n).trans ?_) hg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos (∑ i ∈ Finset.range (n + 1), S.a (i + 1)) with h | h
  · rw [h]; exact le_max_left _ _
  · exact (hb 1 _ le_rfl h).trans (le_max_right _ _)

/-- `rank E_{n+1} ≤ a_{n+1}`. -/
theorem SingData.rank_Eop_le {b : ℕ → ℝ} (S : 𝔗.SingData b) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) :
    (𝔗.Eop ι n : H →ₗ[ℂ] H).rank ≤ (S.a (n + 1) : Cardinal) := by
  have h1 : (𝔗.Eop ι n : H →ₗ[ℂ] H) = (ι (n + 1)).toLinearMap ∘ₗ
      (((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) : 𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1)) ∘ₗ
        (adj (ι (n + 1)) : H →ₗ[ℂ] 𝔗.K (n + 1))) := rfl
  rw [h1]
  refine (LinearMap.rank_comp_le_right _ _).trans ((LinearMap.rank_comp_le_left _ _).trans ?_)
  rw [LinearMap.rank, ← Module.finrank_eq_rank]
  exact_mod_cast S.rank_le n

/-- `rank (Σ_{j ≤ n} E_j) ≤ A_n`. -/
theorem SingData.rank_sum_le {b : ℕ → ℝ} (S : 𝔗.SingData b) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) :
    ((∑ m ∈ Finset.range n, 𝔗.Eop ι m : H →L[ℂ] H) : H →ₗ[ℂ] H).rank ≤ (S.A n : Cardinal) := by
  induction n with
  | zero => simp [SingData.A]
  | succ n ih =>
    have e : S.A (n + 1) = S.A n + S.a (n + 1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, e, ContinuousLinearMap.toLinearMap_add, Nat.cast_add]
    exact (LinearMap.rank_add_le _ _).trans (add_le_add ih (S.rank_Eop_le ι n))

omit [CompleteSpace H] in
theorem sNum_le {K F : H →L[ℂ] H} {h : ℕ} (hF : (F : H →ₗ[ℂ] H).rank < (h : Cardinal)) :
    sNum h K ≤ ‖K - F‖ :=
  csInf_le ⟨0, by rintro r ⟨F, -, rfl⟩; exact norm_nonneg _⟩ ⟨F, hF, rfl⟩

theorem sum_geom_Ico_le (n N : ℕ) :
    ∑ m ∈ Finset.Ico n N, (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ n := by
  by_cases hN : n ≤ N
  · have key : ∑ m ∈ Finset.Ico n N, (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ n - (1 / 2) ^ N := by
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih => rw [Finset.sum_Ico_succ_top hN, ih]; ring
    rw [key]
    have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity

/-- **Proposition 7.2** (`prop:singular-envelope`), the estimate. Let `(b_j)_{j ≥ 1}` be a non-increasing
sequence of positive numbers. In a tower which satisfies the requirements `SingData b`, the operator
`K = Σ_n ι_{n+1}(T_{n+1} − D_n)ι_{n+1}†` of Proposition 7.1 satisfies `s_h(K) ≤ b_h` for all `h ≥ 1`. -/
theorem singular_envelope {b : ℕ → ℝ} (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (S : 𝔗.SingData b)
    (K : H →L[ℂ] H) (hK : HasSum (fun n => 𝔗.Eop ι n) K) :
    ∀ h, 1 ≤ h → sNum h K ≤ b h := by
  intro h hh
  have hlim : ∀ n, Tendsto (fun N => ‖∑ m ∈ Finset.range N, 𝔗.Eop ι m
      - ∑ m ∈ Finset.range n, 𝔗.Eop ι m‖) atTop
      (𝓝 ‖K - ∑ m ∈ Finset.range n, 𝔗.Eop ι m‖) := fun n =>
    (hK.tendsto_sum_nat.sub tendsto_const_nhds).norm
  by_cases hex : ∃ n, h ≤ S.A (n + 1)
  · -- `A_n < h ≤ A_{n+1}`
    classical
    set n := Nat.find hex with hn
    have h1 : h ≤ S.A (n + 1) := Nat.find_spec hex
    have h0 : S.A n < h := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · rw [h']; simpa [SingData.A] using Nat.lt_of_lt_of_le Nat.zero_lt_one hh
      · have := Nat.find_min hex (m := n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact not_le.1 this
    have hF : ((∑ m ∈ Finset.range n, 𝔗.Eop ι m : H →L[ℂ] H) : H →ₗ[ℂ] H).rank
        < (h : Cardinal) := lt_of_le_of_lt (S.rank_sum_le ι n) (by exact_mod_cast h0)
    refine (sNum_le hF).trans ?_
    have hbA : 0 < b (S.A (n + 1)) := hb0 _ (hh.trans h1)
    have hbound : ‖K - ∑ m ∈ Finset.range n, 𝔗.Eop ι m‖ ≤ b (S.A (n + 1)) := by
      refine le_of_tendsto (hlim n) ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      rw [← Finset.sum_range_add_sum_Ico _ hN, add_sub_cancel_left]
      calc ‖∑ m ∈ Finset.Ico n N, 𝔗.Eop ι m‖
          ≤ ∑ m ∈ Finset.Ico n N, ‖𝔗.Eop ι m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Ico n N, (1 / 2 : ℝ) ^ (m + 1) * b (S.A (n + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' : n ≤ m := (Finset.mem_Ico.1 hm).1
            refine ((norm_Eop_le_traceNorm ι m).trans (S.trace_le m)).trans
              ((S.ξ_le m).trans ?_)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hb _ _ (hh.trans h1) (S.A_mono (Nat.succ_le_succ hm'))
        _ = (∑ m ∈ Finset.Ico n N, (1 / 2 : ℝ) ^ (m + 1)) * b (S.A (n + 1)) := by
            rw [Finset.sum_mul]
        _ ≤ (1 / 2) ^ n * b (S.A (n + 1)) :=
            mul_le_mul_of_nonneg_right (sum_geom_Ico_le n N) hbA.le
        _ ≤ b (S.A (n + 1)) :=
            mul_le_of_le_one_left hbA.le (pow_le_one₀ (by norm_num) (by norm_num))
    exact hbound.trans (hb _ _ hh h1)
  · -- all `A_n < h`: `K` is a norm limit of operators of rank `< h`
    push Not at hex
    have hA : ∀ n, S.A n < h := by
      intro n
      rcases Nat.eq_zero_or_pos n with h' | h'
      · rw [h']; simpa [SingData.A] using Nat.lt_of_lt_of_le Nat.zero_lt_one hh
      · have := hex (n - 1)
        rwa [show n - 1 + 1 = n by omega] at this
    have h0 : Tendsto (fun n => ‖K - ∑ m ∈ Finset.range n, 𝔗.Eop ι m‖) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := K)).sub hK.tendsto_sum_nat
      rw [sub_self] at h1
      simpa using h1.norm
    have : sNum h K ≤ 0 := ge_of_tendsto' h0 fun n =>
      sNum_le (lt_of_le_of_lt (S.rank_sum_le ι n) (by exact_mod_cast hA n))
    exact this.trans (hb0 h hh).le

end Tower

end Subset
