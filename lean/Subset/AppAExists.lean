/-
Appendix A of `subset.tex`: existence of original towers (the recursion of §5 with the conversion steps
of Proposition A.2).

* `Original.tower`        : the tower built from the steps of `Subset/AppATower.lean`;
* `exists_originalTower`  : for every sequence `(α_n, β_n)` in `{|a| + |b| ≤ 2}` every tail of which is
  dense in this set there is an original tower with the targets `α_n + β_n z`.
-/

import Subset.AppATower
import Subset.AppALimit

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Original

open Construction (Level baseLevel)

variable {α β : ℕ → ℂ}

theorem exists_next (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) {n : ℕ} (a : Level n) :
    Nonempty (Σ b : Level (n + 1), OLink α β n a b) := by
  by_cases hn : n % 3 = 2
  · exact exists_next_conv α β a hn (hαβ n)
  · exact exists_next_sep α β a hn

/-- The levels of the recursion. -/
def levelSeq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) : (n : ℕ) → Level n
  | 0 => baseLevel
  | n + 1 => (Classical.choice (exists_next hαβ (levelSeq hαβ n))).1

/-- The steps of the recursion. -/
def linkSeq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) (n : ℕ) :
    OLink α β n (levelSeq hαβ n) (levelSeq hαβ (n + 1)) :=
  (Classical.choice (exists_next hαβ (levelSeq hαβ n))).2

def ηseq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq hαβ n).η

def νseq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq hαβ n).ν

def μseq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq hαβ n).μ

/-- (A.4): `η'_{n+1} = 2/(d_n + 1)`. -/
def η'seq (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 / ((finrank ℂ (levelSeq hαβ n).K : ℝ) + 1)

variable (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2)

theorem μbar_le_μ (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeq hαβ (n + 1)).μbar ≤ (linkSeq hαβ k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeq hαβ k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeq hαβ (n + 1)).μbar_le).trans ih

theorem sum_ν_le (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq hαβ j ≤ μseq hαβ (n₀ + 1) / 4 := by
  have hμ : 0 < μseq hαβ (n₀ + 1) := (linkSeq hαβ n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq hαβ j ≤
        μseq hαβ (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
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
        have h1 : νseq hαβ (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeq hαβ j).μbar :=
          (linkSeq hαβ j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeq hαβ (i + 1)).μbar ≤ μseq hαβ (n₀ + 1) :=
          μbar_le_μ hαβ n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeq hαβ (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseq hαβ (n₀ + 1) :=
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

/-- `‖T_n‖ ≤ 3 − 2^{-n}`. -/
theorem norm_le (n : ℕ) : ‖(levelSeq hαβ n).t‖ ≤ 3 - (1 / 2) ^ n := by
  induction n with
  | zero =>
    change ‖(0 : ℂ →L[ℂ] ℂ)‖ ≤ _
    rw [norm_zero]; norm_num
  | succ n ih =>
    have h1 := (linkSeq hαβ n).norm_le
    have h2 := (linkSeq hαβ n).η_le
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 : max ‖(levelSeq hαβ n).t‖ 2 ≤ 3 - (1 / 2) ^ n := max_le ih (by linarith)
    have e : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by ring
    rw [e] at h2 ⊢
    linarith

/-- `d_n ≥ 2^n`. -/
theorem two_pow_le (n : ℕ) : 2 ^ n ≤ finrank ℂ (levelSeq hαβ n).K := by
  induction n with
  | zero => exact (levelSeq hαβ 0).block.finrank_pos
  | succ n ih =>
    have := (linkSeq hαβ n).two_mul
    rw [pow_succ]
    omega

/-- The original tower built by the recursion. -/
def tower : Tower where
  K := fun n => (levelSeq hαβ n).K
  nacg := fun n => (levelSeq hαβ n).nacg
  ips := fun n => (levelSeq hαβ n).ips
  fd := fun n => (levelSeq hαβ n).fd
  T := fun n => (levelSeq hαβ n).t
  e := fun n => (levelSeq hαβ n).e
  V := fun n => (linkSeq hαβ n).V
  D := fun n => (linkSeq hαβ n).D
  Wp := fun n => (linkSeq hαβ n).Wp
  Wm := fun n => (linkSeq hαβ n).Wm
  τ := fun _ => 1
  η := ηseq hαβ
  θ := fun n => (levelSeq hαβ n).θ
  ν := νseq hαβ
  μ := μseq hαβ
  q := fun n => C (α n) + C (β n) * X
  c := fun n => (linkSeq hαβ n).c
  η' := η'seq hαβ
  Pi := fun _ => 17
  block := fun n => (levelSeq hαβ n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  τ_pos := fun _ => one_pos
  τ_le := fun _ => le_rfl
  τ_anti := fun _ => le_rfl
  η_pos := fun n => (linkSeq hαβ n).η_pos
  η_le := fun n => (linkSeq hαβ n).η_le
  θ_pos := fun n => (levelSeq hαβ n).θ_pos
  θ_le := fun n => (levelSeq hαβ n).θ_le
  ν_pos := fun n => (linkSeq hαβ n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq hαβ n).μ_pos
  q_deg := fun n hn => by
    have h1 : (C (α n) + C (β n) * X : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have h2 := two_pow_le hαβ n
    have h3 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  D_V := fun n => (linkSeq hαβ n).D_V
  Dadj_V := fun n => (linkSeq hαβ n).Dadj_V
  shifts_sep := fun n => (linkSeq hαβ n).shifts_sep
  shifts_conv := fun n => (linkSeq hαβ n).shifts_conv
  low_diff := fun n => (linkSeq hαβ n).low_diff
  Wp_V := fun n => (linkSeq hαβ n).Wp_V
  Wm_V := fun n => (linkSeq hαβ n).Wm_V
  pyth := fun n => (linkSeq hαβ n).pyth
  split := fun n => (linkSeq hαβ n).split
  sum_ν_le := sum_ν_le hαβ
  reach := fun n => (linkSeq hαβ n).reach
  c_lt := fun n => (linkSeq hαβ n).c_lt
  conv := fun n => (linkSeq hαβ n).conv
  conv_adj := fun n => (linkSeq hαβ n).conv_adj
  conv_norm := fun n hn => by
    refine ((linkSeq hαβ n).conv_norm hn).trans ?_
    have h1 := norm_le hαβ n
    have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h3 : max ‖(levelSeq hαβ n).t‖ 2 ≤ 3 := max_le (by linarith) (by norm_num)
    linarith
  two_mul_d_le := fun n => (linkSeq hαβ n).two_mul

end Original

/-- **Existence of original towers** (`subset.tex`, Appendix A.c): for every sequence `(α_n, β_n)` in
`{|a| + |b| ≤ 2}` every tail of which (along the conversion levels) is dense in this set, there is an
original tower with the affine targets `q_n = α_n + β_n z`. -/
theorem exists_originalTower (α β : ℕ → ℂ) (hαβ : ∀ n, ‖α n‖ + ‖β n‖ ≤ 2)
    (hdense : ∀ (N : ℕ) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → ∀ ε : ℝ, 0 < ε →
      ∃ n, N ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < ε) :
    ∃ 𝔗 : Tower, IsOriginalTower 𝔗 α β :=
  ⟨Original.tower hαβ,
    { τ_eq := fun _ => rfl
      αβ_le := fun n _ => hαβ n
      dense := hdense
      q_eq := fun _ _ => rfl
      η'_eq := fun _ _ => rfl
      Pi_eq := fun _ _ => rfl
      trace_le := fun n => (Original.linkSeq hαβ n).trace_le
      step := fun n hn => (Original.linkSeq hαβ n).step hn }⟩

/-- A sequence `(α_n, β_n)` in `{|a| + |b| ≤ 2}` every tail of which, along the conversion levels
`n ≡ 2 mod 3`, is dense in this set. -/
theorem exists_dense_affine_seq :
    ∃ α β : ℕ → ℂ, (∀ n, ‖α n‖ + ‖β n‖ ≤ 2) ∧
      ∀ (N : ℕ) (a b : ℂ), ‖a‖ + ‖b‖ ≤ 2 → ∀ ε : ℝ, 0 < ε →
        ∃ n, N ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < ε := by
  let S : Set (ℂ × ℂ) := {z | ‖z.1‖ + ‖z.2‖ ≤ 2}
  have : Nonempty S := ⟨⟨(0, 0), by simp [S]⟩⟩
  let u : ℕ → S := TopologicalSpace.denseSeq S
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq S
  refine ⟨fun n => (u (Nat.unpair (n / 3)).1).1.1, fun n => (u (Nat.unpair (n / 3)).1).1.2,
    fun n => (u (Nat.unpair (n / 3)).1).2, fun N a b hab ε hε => ?_⟩
  obtain ⟨k, hk⟩ := hu.exists_dist_lt (⟨(a, b), hab⟩ : S) (half_pos hε)
  refine ⟨3 * Nat.pair k N + 2, ?_, by omega, ?_⟩
  · have := Nat.right_le_pair k N
    omega
  · have e : (3 * Nat.pair k N + 2) / 3 = Nat.pair k N := by omega
    simp only [e, Nat.unpair_pair]
    rw [dist_comm, Subtype.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hk
    have h1 := (le_max_left _ _).trans_lt hk
    have h2 := (le_max_right _ _).trans_lt hk
    simp only at h1 h2
    linarith

/-- There are original towers and limit operators of them (on `ℓ²`). -/
theorem exists_original_limit :
    ∃ (α β : ℕ → ℂ) (𝔗 : Tower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      IsOriginalTower 𝔗 α β ∧ IspMinimal.IsEmbed 𝔗.V ι ∧ 𝔗.IsLimitOp ι T := by
  obtain ⟨α, β, hαβ, hdense⟩ := exists_dense_affine_seq
  obtain ⟨𝔗, h𝔗⟩ := exists_originalTower α β hαβ hdense
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, -, -⟩ := 𝔗.limit_a ι hι
  exact ⟨α, β, 𝔗, ι, T, h𝔗, hι, hT⟩

/-- **There is an operator as in Theorem A.3** (parts (a) and the spectral part of (b)): a bounded
operator `T` on `ℓ²` with `‖T‖ ≤ 3`, such that every non-zero vector is hypercyclic for `λT` and
`λT^*` (`|λ| = 1`), the strong-* closures of `{T^n}` and `ℂ[T]` coincide, neither `T` nor `T^*` is
topologically mixing, and `σ(T) = σ_ess(T) = σ_lre(T)` is the closed unit disc. -/
theorem exists_old_exact :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ‖T‖ ≤ 3 ∧
      (∀ lam : ℂ, ‖lam‖ = 1 → ∀ x, x ≠ 0 →
        Dense (Set.range fun n : ℕ => ((lam • T) ^ n) x) ∧
        Dense (Set.range fun n : ℕ => ((lam • adjoint T) ^ n) x)) ∧
      strongStarClosure (powerSet T) = strongStarClosure (polySet T) ∧
      ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
      spectrum ℂ T = Metric.closedBall (0 : ℂ) 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
      lreSpectrum T = Metric.closedBall 0 1 := by
  obtain ⟨α, β, 𝔗, ι, T, h𝔗, hι, hT⟩ := exists_original_limit
  obtain ⟨h1, h2, h3, h4, h5⟩ := old_exact_a h𝔗 hι hT
  obtain ⟨⟨h6, h7, h8⟩, -⟩ := old_exact_b h𝔗 hι hT
  exact ⟨T, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Subset
