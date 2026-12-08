/-
§8.e of `subset.tex` (`sec:parameter-order`): one tower for all the statements (continued from
`Subset/ReturnsExists.lean`).

* `Construction.towerR`            : the tower of the recursion with the return steps (the assembly is
  that of `Construction.tower'`, for the sequence of levels chosen with `exists_next_ret` at the
  return levels);
* `exists_tower_free_returns`      : `exists_tower_free'` with, in addition, `RetStep` at the return
  levels;
* `Tower.returns_of_retStep`       : `Tower.Returns` from `RetStep`;
* `exists_standard_returns_tower`  : a standard tower with return levels and with the free choices of
  `exists_standard_tower_free`.
-/

import Subset.ReturnsExists

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The next step of the recursion: a return step at the return levels (where the target is `1`),
and the step of `exists_next'` otherwise. -/
theorem exists_nextR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) {n : ℕ}
    (a : XLevel n) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n a b //
      IsRet n → RetStep n (τ n) a.lev.t a.lev.e b.lev.t X.L.V X.L.c}) := by
  by_cases hn : IsRet n
  · have h := H.ϑ_gt n _ hn.conv a.lev.block.finrank_pos
    rw [hr n _ hn, dnorm_one, max_self] at h
    exact exists_next_ret F a hn (H.τ_pos n) (H.τ_le n) (hr n _ hn) h
  · obtain ⟨⟨b, X⟩⟩ := exists_next' H F a
    exact ⟨⟨b, X, fun h => absurd h hn⟩⟩

/-- The extended levels of the recursion with the free choices `F`. -/
def xlevelSeqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : (n : ℕ) → XLevel n
  | 0 => baseXLevel F
  | n + 1 => (Classical.choice (exists_nextR H hr F (xlevelSeqR H hr F n))).1

/-- The extended links. -/
def xlinkSeqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n : ℕ) :
    XLink τ tgt ϑ F n (xlevelSeqR H hr F n) (xlevelSeqR H hr F (n + 1)) :=
  (Classical.choice (exists_nextR H hr F (xlevelSeqR H hr F n))).2.1

/-- The levels of the recursion with the free choices `F`. -/
def levelSeqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n : ℕ) : Level n := (xlevelSeqR H hr F n).lev

/-- The links between consecutive levels. -/
def linkSeqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n : ℕ) :
    Link τ tgt ϑ n (levelSeqR H hr F n) (levelSeqR H hr F (n + 1)) := (xlinkSeqR H hr F n).L

def ηseqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqR H hr F n).η

def νseqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqR H hr F n).ν

def μseqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqR H hr F n).μ

def PiseqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max ‖aeval (levelSeqR H hr F n).t (tgt n (finrank ℂ (levelSeqR H hr F n).K))‖
      (ϑ n (finrank ℂ (levelSeqR H hr F n).K)) + (linkSeqR H hr F n).η

/-- The rank bounds `a_n` (`n ≥ 1`). -/
def rkseqR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (xlinkSeqR H hr F n).rk

theorem A_eq_sumR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n : ℕ) :
    (xlevelSeqR H hr F n).A = ∑ i ∈ Finset.range n, rkseqR H hr F (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(xlinkSeqR H hr F n).A_eq, ih, Finset.sum_range_succ]; rfl

theorem ηacc_leR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeqR H hr F n).ηacc m ≤ F.ηZ j m (levelSeqR H hr F j).K (levelSeqR H hr F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeqR H hr F j).ηacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeqR H hr F n).ηacc_eq]; exact (min_le_left _ _).trans ih

theorem ξacc_leR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeqR H hr F n).ξacc m ≤ F.ξZ j m (levelSeqR H hr F j).K (levelSeqR H hr F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeqR H hr F j).ξacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeqR H hr F n).ξacc_eq]; exact (min_le_left _ _).trans ih

theorem μbar_le_μR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeqR H hr F (n + 1)).μbar ≤ (linkSeqR H hr F k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeqR H hr F k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeqR H hr F (n + 1)).μbar_le).trans ih

theorem sum_ν_leR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseqR H hr F j ≤ μseqR H hr F (n₀ + 1) / 4 := by
  have hμ : 0 < μseqR H hr F (n₀ + 1) := (linkSeqR H hr F n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseqR H hr F j ≤
        μseqR H hr F (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
      induction N, hN using Nat.le_induction with
      | base =>
        rw [Finset.Ico_self, Finset.sum_empty]
        have : (1 / 2 : ℝ) ^ (n₀ + 2 + 1) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have : (0 : ℝ) ≤ 1 / 4 - (1 / 2) ^ (n₀ + 2 + 1) := by norm_num at this ⊢; linarith
        positivity
      | succ N hN ih =>
        rw [Finset.sum_Ico_succ_top hN]
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
        have h1 : νseqR H hr F (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeqR H hr F j).μbar :=
          (linkSeqR H hr F j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeqR H hr F (i + 1)).μbar ≤ μseqR H hr F (n₀ + 1) :=
          μbar_le_μR H hr F n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeqR H hr F (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseqR H hr F (n₀ + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e1 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1) = 2 * (1 / 2) ^ (i + 1 + 3) := by ring
        have e2 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1 + 1) = (1 / 2) ^ (i + 1 + 3) := by ring
        rw [e1] at ih
        rw [e2]
        nlinarith
    have : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- The tower built by the recursion with the free choices `F`. -/
def towerR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) : Tower where
  K := fun n => (levelSeqR H hr F n).K
  nacg := fun n => (levelSeqR H hr F n).nacg
  ips := fun n => (levelSeqR H hr F n).ips
  fd := fun n => (levelSeqR H hr F n).fd
  T := fun n => (levelSeqR H hr F n).t
  e := fun n => (levelSeqR H hr F n).e
  V := fun n => (linkSeqR H hr F n).V
  D := fun n => (linkSeqR H hr F n).D
  Wp := fun n => (linkSeqR H hr F n).Wp
  Wm := fun n => (linkSeqR H hr F n).Wm
  τ := τ
  η := ηseqR H hr F
  θ := fun n => (levelSeqR H hr F n).θ
  ν := νseqR H hr F
  μ := μseqR H hr F
  q := fun n => tgt n (finrank ℂ (levelSeqR H hr F n).K)
  c := fun n => (linkSeqR H hr F n).c
  η' := ηseqR H hr F
  Pi := PiseqR H hr F
  block := fun n => (levelSeqR H hr F n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  η_pos := fun n => (linkSeqR H hr F n).η_pos
  η_le := fun n => (linkSeqR H hr F n).η_le
  θ_pos := fun n => (levelSeqR H hr F n).θ_pos
  θ_le := fun n => (levelSeqR H hr F n).θ_le
  ν_pos := fun n => (linkSeqR H hr F n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeqR H hr F n).μ_pos
  q_deg := fun n hn => H.deg n _ hn (levelSeqR H hr F n).block.finrank_pos
  D_V := fun n => (linkSeqR H hr F n).D_V
  Dadj_V := fun n => (linkSeqR H hr F n).Dadj_V
  shifts_sep := fun n => (linkSeqR H hr F n).shifts_sep
  shifts_conv := fun n => (linkSeqR H hr F n).shifts_conv
  low_diff := fun n => (linkSeqR H hr F n).low_diff
  Wp_V := fun n => (linkSeqR H hr F n).Wp_V
  Wm_V := fun n => (linkSeqR H hr F n).Wm_V
  pyth := fun n => (linkSeqR H hr F n).pyth
  split := fun n => (linkSeqR H hr F n).split
  sum_ν_le := sum_ν_leR H hr F
  reach := fun n => (linkSeqR H hr F n).reach
  c_lt := fun n => (linkSeqR H hr F n).c_lt
  conv := fun n => (linkSeqR H hr F n).conv
  conv_adj := fun n => (linkSeqR H hr F n).conv_adj
  conv_norm := fun n => (linkSeqR H hr F n).conv_norm
  two_mul_d_le := fun n => (linkSeqR H hr F n).two_mul


theorem retStepR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (F : Free) (n : ℕ)
    (hn : IsRet n) :
    RetStep n (τ n) (levelSeqR H hr F n).t (levelSeqR H hr F n).e (levelSeqR H hr F (n + 1)).t
      (linkSeqR H hr F n).V (linkSeqR H hr F n).c :=
  (Classical.choice (exists_nextR H hr F (xlevelSeqR H hr F n))).2.2 hn

end Construction

/-- `exists_tower_free'` with return levels (§8.a, §8.e): if the target is `1` at the levels
`n ≡ 5, 8 mod 9`, the tower can be chosen so that in addition the conversion step at each of these
levels has the properties `RetStep` (`c_n = n k_n`, the gap scale of §8.a, (8.1), (4.10)). -/
theorem exists_tower_free_returns (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)
    (hdeg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d)
    (hϑ : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d)
    (hret : ∀ n d, IsRet n → tgt n d = 1) (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.τ = τ ∧
      (∀ n, n % 3 = 2 →
        𝔗.q n = tgt n (𝔗.d n) ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧
        𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (ϑ n (𝔗.d n)) + 𝔗.η (n + 1)) ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n ∧ 𝔗.HasGapShift n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) ∧
      (∀ n, IsRet n → RetStep n (𝔗.τ n) (𝔗.T n) (𝔗.e n) (𝔗.T (n + 1)) (𝔗.V n) (𝔗.c n)) := by
  let H : Construction.Hyps τ tgt ϑ := ⟨hτ0, hτ1, hτ, hdeg, hϑ⟩
  refine ⟨Construction.towerR H hret F, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun n => (Construction.xlinkSeqR H hret F n).ex.η_le,
    fun j n hjn => ((Construction.xlinkSeqR H hret F n).ex.η_le_acc).trans
      (Construction.ηacc_leR H hret F j n hjn n),
    ⟨Construction.rkseqR H hret F, fun n => (Construction.xlinkSeqR H hret F n).ex.rank_le,
      fun n hn => (Construction.xlinkSeqR H hret F n).ex.rk_sep hn, fun n => ?_⟩,
    fun j n hjn => ((Construction.xlinkSeqR H hret F n).ex.trace_acc).trans
      (Construction.ξacc_leR H hret F j n hjn n),
    fun n hn => ⟨(Construction.xlinkSeqR H hret F n).ex.c_dvd hn,
      (Construction.xlinkSeqR H hret F n).ex.c_ge hn, (Construction.xlinkSeqR H hret F n).ex.gap hn⟩,
    fun n hn => (Construction.xlinkSeqR H hret F n).ex.sepF hn,
    fun n hn => Construction.retStepR H hret F n hn⟩
  rw [← Construction.A_eq_sumR H hret F (n + 1), (Construction.xlinkSeqR H hret F n).A_eq]
  exact (Construction.xlinkSeqR H hret F n).ex.trace

/-- `Tower.Returns` (§8.a) from the properties `RetStep` of the conversion steps at the return
levels. That `k_n > c_{n'}` for the earlier return levels `n'` follows from `k_n > d_n`
(since `c_{n'} < d_{n'+1} ≤ d_n`). -/
theorem Tower.returns_of_retStep (𝔗 : Tower) (hτ : Tendsto 𝔗.τ atTop (𝓝 0))
    (hq : ∀ n, IsRet n → 𝔗.q n = 1)
    (hPi : ∀ n, IsRet n →
      𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (1 + 1 / ((n : ℝ) + 1)) + 𝔗.η (n + 1))
    (hη' : ∀ n, IsRet n → 𝔗.η' (n + 1) = 𝔗.η (n + 1))
    (hR : ∀ n, IsRet n → RetStep n (𝔗.τ n) (𝔗.T n) (𝔗.e n) (𝔗.T (n + 1)) (𝔗.V n) (𝔗.c n)) :
    Nonempty 𝔗.Returns := by
  classical
  have hR' : ∀ n, ∃ (k m : ℕ) (γ : ℝ), IsRet n →
      RetData n (𝔗.τ n) (𝔗.T n) (𝔗.e n) (𝔗.T (n + 1)) (𝔗.V n) (𝔗.c n) k m γ := fun n => by
    by_cases hn : IsRet n
    · obtain ⟨k, m, γ, h⟩ := hR n hn
      exact ⟨k, m, γ, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hn⟩
  choose k m γ h using hR'
  exact ⟨
    { k := k, m := m, γ := γ
      τ_tendsto := hτ
      q_one := hq
      Pi_eq := hPi
      η'_eq := hη'
      d_lt_k := fun n hn => (h n hn).1
      fact_dvd := fun n hn => (h n hn).2.1
      c_lt_k := fun n hn n' hn' hlt =>
        ((𝔗.c_lt n' hn'.conv).trans_le (𝔗.d_mono (Nat.succ_le_of_lt hlt))).trans (h n hn).1
      c_eq := fun n hn => (h n hn).2.2.1
      γ_fwd := fun n hn => (h n (Or.inl hn)).2.2.2.1 hn
      γ_adj := fun n hn => (h n (Or.inr hn)).2.2.2.2.1 hn
      choice_le := fun n hn => (h n hn).2.2.2.2.2.1
      le_choice := fun n hn => (h n hn).2.2.2.2.2.2.1
      win_le := fun n hn j hj hjc v => ((h n hn).2.2.2.2.2.2.2 j hj hjc v).1
      le_win := fun n hn j hj hjc v => ((h n hn).2.2.2.2.2.2.2 j hj hjc v).2.1
      win_adj_le := fun n hn j hj hjc v => ((h n hn).2.2.2.2.2.2.2 j hj hjc v).2.2.1
      le_win_adj := fun n hn j hj hjc v => ((h n hn).2.2.2.2.2.2.2 j hj hjc v).2.2.2 }⟩

/-- §8.e (`sec:parameter-order`): there is one tower for all the statements of §6–§8. For every
`ε ∈ (0, 1]`, every sequence `qt` and all the free choices `F` of §5.b (as in
`exists_standard_tower_free`: bounds for `η_{n+1}` and `‖T_{n+1} − D_n‖₁`, divisors and lower bounds for
`c_n`), there is a standard tower with these choices which has the return levels of §8.a
(`Tower.Returns`: `c_n = n k_n`, the gap scale `γ`, (8.1) and (4.10) at the levels `n ≡ 5, 8 mod 9`). -/
theorem exists_standard_returns_tower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (qt : ℕ → ℂ[X])
    (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.IsStandard ε qt ∧ Nonempty 𝔗.Returns ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) := by
  classical
  set τ : ℕ → ℝ := fun n => ε / (3 * n + 3) with hτ
  set tgt : ℕ → ℕ → ℂ[X] := fun n d =>
    if n % 9 = 2 then (if (qt n).natDegree < d then qt n else 0) else 1 with htgt
  set ϑ : ℕ → ℕ → ℝ := fun n d => max 1 (dnorm (tgt n d)) + 1 / ((n : ℝ) + 1) with hϑ
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
    simp only [hτ]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hτa : ∀ n, τ (n + 1) ≤ τ n := fun n => by
    simp only [hτ]
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    push_cast
    linarith
  obtain ⟨𝔗, h1, h2, h3, h3Z, ⟨a, ha1, ha2, h4⟩, h4Z, h5, h6, h7⟩ :=
    exists_tower_free_returns τ hτ0 hτ1 hτa tgt ϑ
    (fun n d _ hd => by
      simp only [htgt]
      split_ifs with h h'
      · exact h'
      · rw [natDegree_zero]; exact hd
      · rw [natDegree_one]; exact hd)
    (fun n d _ _ => by
      simp only [hϑ]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    (fun n d hn => by
      simp only [htgt]
      rw [if_neg (by rcases hn with hn | hn <;> simp only [IsFwd, IsAdj] at hn <;> omega)])
    { ηb := fun n => min (ε * (1 / 2) ^ (n + 3)) (F.ηb n)
      ξb := fun n A => min ((1 / 2) ^ n) (F.ξb n A)
      ηZ := F.ηZ, ξZ := F.ξZ
      cdiv := fun n => n.factorial * F.cdiv n
      cmin := fun n d => max (d + n) (F.cmin n d)
      ηb_pos := fun n => lt_min (by positivity) (F.ηb_pos n)
      ξb_pos := fun n A => lt_min (by positivity) (F.ξb_pos n A)
      ηZ_pos := F.ηZ_pos, ξZ_pos := F.ξZ_pos
      cdiv_pos := fun n => Nat.mul_pos (Nat.factorial_pos n) (F.cdiv_pos n) }
  refine ⟨𝔗, ⟨hε, hε1, fun n => by rw [h1], fun n => (h3 n).trans (min_le_left _ _),
    fun n hn => ?_, fun n hn => ?_,
    fun n hn => (h2 n hn).2.1, fun n hn => ?_, fun n hn => (Nat.dvd_mul_right _ _).trans (h5 n hn).1,
    fun n hn => (le_max_left _ _).trans (h5 n hn).2.1, fun n hn => (h5 n hn).2.2, ?_⟩, ?_,
    fun n => (h3 n).trans (min_le_right _ _), h3Z,
    ⟨a, ha1, ha2, fun n => (h4 n).trans (min_le_right _ _)⟩, h4Z,
    fun n hn => ⟨(Nat.dvd_mul_left _ _).trans (h5 n hn).1,
      (le_max_right _ _).trans (h5 n hn).2.1⟩, h6⟩
  · rw [(h2 n (by omega)).1]
    simp only [htgt, if_pos hn]
  · rw [(h2 n (by omega)).1]
    simp only [htgt]
    rw [if_neg (by omega)]
  · rw [(h2 n hn).2.2, (h2 n hn).1]
  · refine ⟨fun n => (1 / 2) ^ (n - 1), ?_, fun n => ?_⟩
    · refine (summable_nat_add_iff 1).1 ?_
      simpa using summable_geometric_two
    · simpa using (h4 n).trans (min_le_left _ _)
  · have hq1 : ∀ n, IsRet n → 𝔗.q n = 1 := fun n hn => by
      rw [(h2 n hn.conv).1]
      simp only [htgt]
      rw [if_neg (by rcases hn with hn | hn <;> simp only [IsFwd, IsAdj] at hn <;> omega)]
    refine 𝔗.returns_of_retStep ?_ hq1 (fun n hn => ?_) (fun n hn => (h2 n hn.conv).2.1)
      h7
    · rw [h1]
      have h3n : Tendsto (fun n : ℕ => (3 : ℝ) * n + 3) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop h3n
    · rw [(h2 n hn.conv).2.2]
      simp only [hϑ]
      rw [← (h2 n hn.conv).1, hq1 n hn, dnorm_one, max_self]

end Subset
