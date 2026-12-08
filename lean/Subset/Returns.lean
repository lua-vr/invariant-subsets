/-
§8.a of `subset.tex` (`sec:returns`): the return levels of a standard tower, and Lemma 8.1
(`lem:returns`).

The §6 worker's standard tower was not available when this file was written, so the properties of the
tower which §8 uses are listed as an explicit structure `Subset.Tower.Returns` around `Tower`:

* the return levels are the levels `n ≡ 5` (forward) and `n ≡ 8 mod 9` (adjoint); there `q_n = 1`,
  `ϑ_n = 1 + 1/(n+1)` (through the value of `Π_{n+1}` in (T6)) and `η'_{n+1} = η_{n+1}`;
* `M_n = n`, an integer `k_n > d_n` divisible by `n!` and larger than `c_{n'}` for every earlier return
  level `n'`, and `c_n = M_n k_n`;
* the gap scale `γ = ρ^{-(M_n - 1/2) k_n}` (forward) or `ρ^{-k_n/2}` (adjoint), and the bounds (4.10)
  `eq:window-bounds` of Lemma 4.3 for the step `n → n+1` with this `γ` and the number `m` of rows;
* the choice (8.1) `eq:return-choice` of `k_n`;
* `τ_n → 0` (in a standard tower `τ_n = ε/(3n+3)`).

The existence of a tower with these properties is §8.e (`Subset/OneTower.lean`).
-/

import Subset.ConvLevel
import Subset.ConvInterBounds

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed)

/-- The forward return levels: `n ≡ 5 mod 9`. -/
def IsFwd (n : ℕ) : Prop := n % 9 = 5

/-- The adjoint return levels: `n ≡ 8 mod 9`. -/
def IsAdj (n : ℕ) : Prop := n % 9 = 8

/-- The return levels: `n ≡ 5` or `8 mod 9`. -/
def IsRet (n : ℕ) : Prop := IsFwd n ∨ IsAdj n

instance : DecidablePred IsFwd := fun n => inferInstanceAs (Decidable (n % 9 = 5))
instance : DecidablePred IsAdj := fun n => inferInstanceAs (Decidable (n % 9 = 8))

theorem IsRet.conv {n : ℕ} (h : IsRet n) : n % 3 = 2 := by
  rcases h with h | h <;> simp only [IsFwd, IsAdj] at h <;> omega

theorem IsRet.five_le {n : ℕ} (h : IsRet n) : 5 ≤ n := by
  rcases h with h | h <;> simp only [IsFwd, IsAdj] at h <;> omega

theorem infinite_isFwd : {n | IsFwd n}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨9 * a + 5, by simp [IsFwd, Nat.add_mod], by omega⟩

theorem infinite_isAdj : {n | IsAdj n}.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => ⟨9 * a + 8, by simp [IsAdj, Nat.add_mod], by omega⟩

theorem infinite_isRet : {n | IsRet n}.Infinite :=
  infinite_isFwd.mono fun _ h => Or.inl h

namespace Tower

/-- The data and properties of the return levels of a standard tower (`subset.tex`, §8.a,
`sec:returns`), for a tower `𝔗`: the integers `k_n` (with `M_n = n`, `c_n = M_n k_n`), the number `m`
of recursion rows and the gap scale `γ` of the conversion step at the level `n`, the bounds (4.10) of
Lemma 4.3 for that step, and the choice (8.1). The fields are meaningful at the return levels only. -/
structure Returns (𝔗 : Tower) where
  /-- the integers `k_n` -/
  k : ℕ → ℕ
  /-- the number `m` of Proposition 4.1 at the level `n` -/
  m : ℕ → ℕ
  /-- the gap scale `γ` at the level `n` -/
  γ : ℕ → ℝ
  /-- standard tower: `τ_n → 0` -/
  τ_tendsto : Tendsto 𝔗.τ atTop (𝓝 0)
  /-- the target at a return level is `q_n = 1` -/
  q_one : ∀ n, IsRet n → 𝔗.q n = 1
  /-- the value of `Π_{n+1}` in (T6), with `ϑ_n = 1 + 1/(n+1)` -/
  Pi_eq : ∀ n, IsRet n →
    𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (1 + 1 / ((n : ℝ) + 1)) + 𝔗.η (n + 1)
  /-- `η'_{n+1} = η_{n+1}` in (T6) -/
  η'_eq : ∀ n, IsRet n → 𝔗.η' (n + 1) = 𝔗.η (n + 1)
  /-- `k_n > d_n` -/
  d_lt_k : ∀ n, IsRet n → 𝔗.d n < k n
  /-- `k_n` is divisible by `n!` -/
  fact_dvd : ∀ n, IsRet n → n.factorial ∣ k n
  /-- `k_n` is larger than the exponent `c_{n'}` of every earlier return level `n'` -/
  c_lt_k : ∀ n, IsRet n → ∀ n', IsRet n' → n' < n → 𝔗.c n' < k n
  /-- `c_n = M_n k_n` with `M_n = n` -/
  c_eq : ∀ n, IsRet n → 𝔗.c n = n * k n
  /-- `γ = ρ^{-(M_n - 1/2) k_n}` at a forward return level -/
  γ_fwd : ∀ n, IsFwd n → γ n = 𝔗.ρ n ^ (-((n : ℝ) - 1 / 2) * (k n : ℝ))
  /-- `γ = ρ^{-k_n/2}` at an adjoint return level -/
  γ_adj : ∀ n, IsAdj n → γ n = 𝔗.ρ n ^ (-(k n : ℝ) / 2)
  /-- (8.1) `eq:return-choice`, first part: `max{(1+τ_n)κ, mκ'} ρ^{-k_n/2} ≤ 2^{-n}` -/
  choice_le : ∀ n, IsRet n →
    max ((1 + 𝔗.τ n) * κ (𝔗.T n) (𝔗.e n)) (m n * κ' (𝔗.T n) (𝔗.e n)) * 𝔗.ρ n ^ (-(k n : ℝ) / 2)
      ≤ (1 / 2) ^ n
  /-- (8.1) `eq:return-choice`, second part: `min{a, a'/(1+τ_n)} ρ^{k_n/2} ≥ n` -/
  le_choice : ∀ n, IsRet n →
    (n : ℝ) ≤ min (windowA (𝔗.T n) (𝔗.e n)) (windowA' (𝔗.T n) (𝔗.e n) / (1 + 𝔗.τ n))
      * 𝔗.ρ n ^ ((k n : ℝ) / 2)
  /-- (4.10) for the step `n → n+1`: `‖S^j J v‖ ≤ (1+τ) κ γ ρ^j ‖v‖` for `d ≤ j ≤ c - d` -/
  win_le : ∀ n, IsRet n → ∀ j, 𝔗.d n ≤ j → j ≤ 𝔗.c n - 𝔗.d n → ∀ v : 𝔗.K n,
    ‖(𝔗.T (n + 1) ^ j) (𝔗.V n v)‖ ≤
      (1 + 𝔗.τ n) * κ (𝔗.T n) (𝔗.e n) * (γ n * 𝔗.ρ n ^ j) * ‖v‖
  /-- (4.10): `a γ ρ^j ‖v‖ ≤ ‖S^j J v‖` -/
  le_win : ∀ n, IsRet n → ∀ j, 𝔗.d n ≤ j → j ≤ 𝔗.c n - 𝔗.d n → ∀ v : 𝔗.K n,
    windowA (𝔗.T n) (𝔗.e n) * (γ n * 𝔗.ρ n ^ j) * ‖v‖ ≤ ‖(𝔗.T (n + 1) ^ j) (𝔗.V n v)‖
  /-- (4.10): `‖(S†)^j J v‖ ≤ m κ' ‖v‖ / (γ ρ^{c-j})` -/
  win_adj_le : ∀ n, IsRet n → ∀ j, 𝔗.d n ≤ j → j ≤ 𝔗.c n - 𝔗.d n → ∀ v : 𝔗.K n,
    ‖(adjoint (𝔗.T (n + 1)) ^ j) (𝔗.V n v)‖ ≤
      m n * κ' (𝔗.T n) (𝔗.e n) * ‖v‖ / (γ n * 𝔗.ρ n ^ (𝔗.c n - j))
  /-- (4.10): `a' ‖v‖ / (γ ρ^{c-j+d}) ≤ ‖(S†)^j J v‖` -/
  le_win_adj : ∀ n, IsRet n → ∀ j, 𝔗.d n ≤ j → j ≤ 𝔗.c n - 𝔗.d n → ∀ v : 𝔗.K n,
    windowA' (𝔗.T n) (𝔗.e n) * ‖v‖ / (γ n * 𝔗.ρ n ^ (𝔗.c n - j + 𝔗.d n)) ≤
      ‖(adjoint (𝔗.T (n + 1)) ^ j) (𝔗.V n v)‖

namespace Returns

variable {𝔗 : Tower} (R : 𝔗.Returns)

/-- The interval `I_n = {j : k_n ≤ j ≤ (M_n - 1) k_n}`, `M_n = n` (§8.a). -/
def I (n : ℕ) : Set ℕ := {j | R.k n ≤ j ∧ j ≤ (n - 1) * R.k n}

/-- `E`: the union of the intervals `I_n` over the forward return levels (Corollary 8.4). -/
def E : Set ℕ := ⋃ n ∈ {n | IsFwd n}, R.I n

/-- `F`: the union of the intervals `I_n` over the adjoint return levels (Corollary 8.4). -/
def F : Set ℕ := ⋃ n ∈ {n | IsAdj n}, R.I n

theorem k_pos {n : ℕ} (hn : IsRet n) : 0 < R.k n := (Nat.zero_le _).trans_lt (R.d_lt_k n hn)

/-- For `j ∈ I_n`: `d ≤ j ≤ c_n - d`, `k_n ≤ c_n - j`, `j < c_n` (first lines of the proof of
Lemma 8.1). -/
theorem I_range {n : ℕ} (hn : IsRet n) {j : ℕ} (hj : j ∈ R.I n) :
    𝔗.d n ≤ j ∧ j ≤ 𝔗.c n - 𝔗.d n ∧ R.k n ≤ 𝔗.c n - j ∧ j < 𝔗.c n ∧ j + R.k n ≤ 𝔗.c n := by
  obtain ⟨h1, h2⟩ := hj
  have h3 := R.d_lt_k n hn
  have h4 := R.c_eq n hn
  have h5 := hn.five_le
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h6 : (n' + 1) * R.k (n' + 1) = n' * R.k (n' + 1) + R.k (n' + 1) := by ring
  simp only [Nat.add_sub_cancel] at h2
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- "These intervals are mutually disjoint" (§8.a). -/
theorem I_disjoint {n n' : ℕ} (hn : IsRet n) (hn' : IsRet n') (h : n' < n) :
    Disjoint (R.I n') (R.I n) := by
  rw [Set.disjoint_left]
  intro j hj hj'
  have h1 := (R.I_range hn' hj).2.2.2.1
  have h2 := R.c_lt_k n hn n' hn' h
  have h3 := hj'.1
  omega

end Returns

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The dense linear subspace `𝒟 = ⋃_n ι_n K_n` of `H`. -/
def dom (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) : Submodule ℂ H := ⨆ n, LinearMap.range (ι n).toLinearMap

theorem ι_mem_dom (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) (u : 𝔗.K n) : ι n u ∈ dom ι :=
  Submodule.mem_iSup_of_mem n ⟨u, rfl⟩

/-- `ι_n u = ι_m (V_{m,n} u)` for `n ≤ m`. -/
theorem exists_ι_eq {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} (hι : IsEmbed 𝔗.V ι) {n m : ℕ} (h : n ≤ m)
    (u : 𝔗.K n) : ∃ w : 𝔗.K m, ι m w = ι n u ∧ ‖w‖ = ‖u‖ := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨u, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    exact ⟨𝔗.V m w, by rw [hι.comp, hw], by rw [LinearIsometry.norm_map, hw']⟩

/-- Every vector of `𝒟` belongs to `ι_n K_n` for all large `n`. -/
theorem mem_dom {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} (hι : IsEmbed 𝔗.V ι) {x : H} (hx : x ∈ dom ι) :
    ∃ N, ∀ n, N ≤ n → ∃ u : 𝔗.K n, ι n u = x := by
  have hdir : Directed (· ≤ ·) fun n => LinearMap.range (ι n).toLinearMap := by
    refine directed_of_isDirected_le fun n m h => ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨w, hw, -⟩ := exists_ι_eq hι h u
    exact ⟨w, hw⟩
  obtain ⟨N, u, rfl⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨w, hw, -⟩ := exists_ι_eq hι hn u
  exact ⟨w, hw⟩

/-- `𝒟` is dense. -/
theorem dense_dom {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} (hι : IsEmbed 𝔗.V ι) : Dense (dom ι : Set H) := by
  refine Metric.dense_iff.2 fun x r hr => ?_
  obtain ⟨N, hN⟩ := hι.dense x (r / 2) (by positivity)
  obtain ⟨v, hv⟩ := hN N le_rfl
  refine ⟨ι N v, ?_, ι_mem_dom ι N v⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  linarith

variable [CompleteSpace H] {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The passage from `S^j J` to `T^j ι_n` (and adjoints) in the proof of Lemma 8.1: for `j < c_n` the
norms change by at most `η̃_{n+1} ≤ 2^{-n-1}`. -/
theorem IsLimitOp.pow_ι_close (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) {n : ℕ} (hn : n % 3 = 2)
    {j : ℕ} (hj : j < 𝔗.c n) (u : 𝔗.K n) :
    ‖(T ^ j) (ι n u) - ι (n + 1) ((𝔗.T (n + 1) ^ j) (𝔗.V n u))‖ ≤ (1 / 2) ^ (n + 1) * ‖u‖ ∧
    ‖(adjoint T ^ j) (ι n u) - ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ j) (𝔗.V n u))‖
      ≤ (1 / 2) ^ (n + 1) * ‖u‖ := by
  have hdeg : (X ^ j : ℂ[X]).natDegree ≤ 𝔗.d (n + 1) := by
    rw [natDegree_X_pow]; exact (hj.trans (𝔗.c_lt n hn)).le
  have h1 := hT.transfer_apply hι (n + 1) (X ^ j) hdeg (𝔗.V n u)
  have h2 := hT.transfer_adj_apply hι (n + 1) (X ^ j) hdeg (𝔗.V n u)
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, LinearIsometry.norm_map, hι.comp] at h1
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, LinearIsometry.norm_map, hι.comp,
    adjoint_pow, adjoint_pow] at h2
  have h3 := mul_le_mul_of_nonneg_right (𝔗.ηTail_le (n + 1)) (norm_nonneg u)
  exact ⟨h1.trans h3, h2.trans h3⟩

theorem ρ_pos (𝔗 : Tower) (n : ℕ) : 0 < 𝔗.ρ n :=
  lt_trans zero_lt_one (Subset.one_lt_rho (𝔗.τ_pos n) (𝔗.d_pos n))

theorem one_le_ρ (𝔗 : Tower) (n : ℕ) : 1 ≤ 𝔗.ρ n :=
  (Subset.one_lt_rho (𝔗.τ_pos n) (𝔗.d_pos n)).le

/-- **Lemma 8.1** (`lem:returns`), forward return levels: for `u ∈ K_n` and `j ∈ I_n`,
`‖T^j ι_n u‖ ≤ 2^{1-n} ‖u‖` and `‖(T†)^j ι_n u‖ ≥ (n - 1) ‖u‖`. -/
theorem IsLimitOp.returns_fwd (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) {n : ℕ}
    (hn : IsFwd n) (u : 𝔗.K n) {j : ℕ} (hj : j ∈ R.I n) :
    ‖(T ^ j) (ι n u)‖ ≤ 2 * (1 / 2) ^ n * ‖u‖ ∧
    ((n : ℝ) - 1) * ‖u‖ ≤ ‖(adjoint T ^ j) (ι n u)‖ := by
  have hr : IsRet n := Or.inl hn
  obtain ⟨hd, hcd, hkc, hjc, hjk⟩ := R.I_range hr hj
  have hρ0 := 𝔗.ρ_pos n
  have hρ1 := 𝔗.one_le_ρ n
  have hτ := 𝔗.τ_pos n
  have hu := norm_nonneg u
  set x : ℝ := 𝔗.ρ n ^ ((R.k n : ℝ) / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hρ0 _
  have hxinv : 𝔗.ρ n ^ (-(R.k n : ℝ) / 2) = x⁻¹ := by
    rw [hx, ← Real.rpow_neg hρ0.le]; congr 1; ring
  have hγ0 : 0 < R.γ n := by rw [R.γ_fwd n hn]; exact Real.rpow_pos_of_pos hρ0 _
  -- `γ ρ^{c_n - k_n} = ρ^{-k_n/2}`
  have hγ : R.γ n * 𝔗.ρ n ^ (𝔗.c n - R.k n) = x⁻¹ := by
    rw [← hxinv, R.γ_fwd n hn, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
    congr 1
    have : ((𝔗.c n - R.k n : ℕ) : ℝ) = n * R.k n - R.k n := by
      rw [Nat.cast_sub (by omega), R.c_eq n hr]; push_cast; ring
    rw [this]; ring
  obtain ⟨hc1, hc2⟩ := hT.pow_ι_close hι hr.conv hjc u
  have hch1 := R.choice_le n hr
  have hch2 := R.le_choice n hr
  rw [hxinv] at hch1
  rw [← hx] at hch2
  constructor
  · -- upper bound
    have h1 := R.win_le n hr j hd hcd u
    have h2 : R.γ n * 𝔗.ρ n ^ j ≤ x⁻¹ := by
      rw [← hγ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by omega)) hγ0.le
    have hκ : 0 ≤ (1 + 𝔗.τ n) * κ (𝔗.T n) (𝔗.e n) := mul_nonneg (by linarith) κ_nonneg
    have h3 : (1 + 𝔗.τ n) * κ (𝔗.T n) (𝔗.e n) * (R.γ n * 𝔗.ρ n ^ j) ≤ (1 / 2) ^ n :=
      (mul_le_mul_of_nonneg_left h2 hκ).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 hx0.le)).trans hch1)
    have h4 := mul_le_mul_of_nonneg_right h3 hu
    have h5 := norm_sub_norm_le ((T ^ j) (ι n u)) (ι (n + 1) ((𝔗.T (n + 1) ^ j) (𝔗.V n u)))
    rw [LinearIsometry.norm_map] at h5
    have h6 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    have h7 : (0 : ℝ) ≤ (1 / 2) ^ n * ‖u‖ := by positivity
    rw [h6] at hc1
    nlinarith
  · -- lower bound
    have h1 := R.le_win_adj n hr j hd hcd u
    have hρd : 𝔗.ρ n ^ 𝔗.d n = 1 + 𝔗.τ n := rho_pow (𝔗.τ_pos n) (𝔗.d_pos n)
    have h2 : R.γ n * 𝔗.ρ n ^ (𝔗.c n - j + 𝔗.d n) ≤ x⁻¹ * (1 + 𝔗.τ n) := by
      rw [← hγ, ← hρd, mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 (by have := hj.1; omega)) hγ0.le
    have h2' : 0 < R.γ n * 𝔗.ρ n ^ (𝔗.c n - j + 𝔗.d n) := mul_pos hγ0 (pow_pos hρ0 _)
    have ha' : 0 ≤ windowA' (𝔗.T n) (𝔗.e n) * ‖u‖ :=
      mul_nonneg (windowA'_pos (𝔗.block n)).le hu
    have h3 : windowA' (𝔗.T n) (𝔗.e n) / (1 + 𝔗.τ n) * x * ‖u‖ ≤
        windowA' (𝔗.T n) (𝔗.e n) * ‖u‖ / (R.γ n * 𝔗.ρ n ^ (𝔗.c n - j + 𝔗.d n)) := by
      have := div_le_div_of_nonneg_left ha' h2' h2
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 : (n : ℝ) * ‖u‖ ≤ windowA' (𝔗.T n) (𝔗.e n) / (1 + 𝔗.τ n) * x * ‖u‖ :=
      mul_le_mul_of_nonneg_right (hch2.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le)) hu
    have h5 := norm_sub_norm_le (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ j) (𝔗.V n u)))
      ((adjoint T ^ j) (ι n u))
    rw [LinearIsometry.norm_map, norm_sub_rev] at h5
    have h6 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_right h6 hu
    linarith

/-- **Lemma 8.1** (`lem:returns`), adjoint return levels: for `u ∈ K_n` and `j ∈ I_n`,
`‖(T†)^j ι_n u‖ ≤ 2^{1-n} ‖u‖` and `‖T^j ι_n u‖ ≥ (n - 1) ‖u‖`. -/
theorem IsLimitOp.returns_adj (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) {n : ℕ}
    (hn : IsAdj n) (u : 𝔗.K n) {j : ℕ} (hj : j ∈ R.I n) :
    ‖(adjoint T ^ j) (ι n u)‖ ≤ 2 * (1 / 2) ^ n * ‖u‖ ∧
    ((n : ℝ) - 1) * ‖u‖ ≤ ‖(T ^ j) (ι n u)‖ := by
  have hr : IsRet n := Or.inr hn
  obtain ⟨hd, hcd, hkc, hjc, hjk⟩ := R.I_range hr hj
  have hρ0 := 𝔗.ρ_pos n
  have hρ1 := 𝔗.one_le_ρ n
  have hτ := 𝔗.τ_pos n
  have hu := norm_nonneg u
  set x : ℝ := 𝔗.ρ n ^ ((R.k n : ℝ) / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hρ0 _
  have hxinv : 𝔗.ρ n ^ (-(R.k n : ℝ) / 2) = x⁻¹ := by
    rw [hx, ← Real.rpow_neg hρ0.le]; congr 1; ring
  have hγ0 : 0 < R.γ n := by rw [R.γ_adj n hn]; exact Real.rpow_pos_of_pos hρ0 _
  -- `γ ρ^{k_n} = ρ^{k_n/2}`
  have hγ : R.γ n * 𝔗.ρ n ^ R.k n = x := by
    rw [hx, R.γ_adj n hn, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
    congr 1; ring
  obtain ⟨hc1, hc2⟩ := hT.pow_ι_close hι hr.conv hjc u
  have hch1 := R.choice_le n hr
  have hch2 := R.le_choice n hr
  rw [hxinv] at hch1
  rw [← hx] at hch2
  constructor
  · -- upper bound
    have h1 := R.win_adj_le n hr j hd hcd u
    have h2 : x ≤ R.γ n * 𝔗.ρ n ^ (𝔗.c n - j) := by
      rw [← hγ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hkc) hγ0.le
    have hκ : 0 ≤ (R.m n : ℝ) * κ' (𝔗.T n) (𝔗.e n) * ‖u‖ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) κ'_nonneg) hu
    have h3 : (R.m n : ℝ) * κ' (𝔗.T n) (𝔗.e n) * ‖u‖ / (R.γ n * 𝔗.ρ n ^ (𝔗.c n - j)) ≤
        (R.m n : ℝ) * κ' (𝔗.T n) (𝔗.e n) * x⁻¹ * ‖u‖ := by
      refine (div_le_div_of_nonneg_left hκ hx0 h2).trans (le_of_eq ?_)
      field_simp
    have h3' : (R.m n : ℝ) * κ' (𝔗.T n) (𝔗.e n) * x⁻¹ * ‖u‖ ≤ (1 / 2) ^ n * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hx0.le)).trans hch1) hu
    have h5 := norm_sub_norm_le ((adjoint T ^ j) (ι n u))
      (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ j) (𝔗.V n u)))
    rw [LinearIsometry.norm_map] at h5
    have h6 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
    have h7 : (0 : ℝ) ≤ (1 / 2) ^ n * ‖u‖ := by positivity
    rw [h6] at hc2
    nlinarith
  · -- lower bound
    have h1 := R.le_win n hr j hd hcd u
    have h2 : x ≤ R.γ n * 𝔗.ρ n ^ j := by
      rw [← hγ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hj.1) hγ0.le
    have ha : 0 ≤ windowA (𝔗.T n) (𝔗.e n) := (windowA_pos (𝔗.block n)).le
    have h4 : (n : ℝ) * ‖u‖ ≤ windowA (𝔗.T n) (𝔗.e n) * (R.γ n * 𝔗.ρ n ^ j) * ‖u‖ :=
      mul_le_mul_of_nonneg_right ((hch2.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hx0.le)).trans
          (mul_le_mul_of_nonneg_left h2 ha)) hu
    have h5 := norm_sub_norm_le (ι (n + 1) ((𝔗.T (n + 1) ^ j) (𝔗.V n u))) ((T ^ j) (ι n u))
    rw [LinearIsometry.norm_map, norm_sub_rev] at h5
    have h6 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_right h6 hu
    linarith

/-- **Lemma 8.1** (`lem:returns`), last assertion: along the return levels, `T^{c_n} → I` strongly-*
and `‖T^{c_n}‖ → 1`. (The lower bound `‖T^{c_n}‖ ≥ 1` is obtained here from the strong convergence
`T^{c_n} → I`; the paper quotes (6.2) `eq:spectral-lower`.) -/
theorem IsLimitOp.returns_limit (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    (∀ x, Tendsto (fun n => (T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 x)) ∧
    (∀ x, Tendsto (fun n => (adjoint T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 x)) ∧
    Tendsto (fun n => ‖T ^ 𝔗.c n‖) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 1) := by
  have hηT : Tendsto 𝔗.ηTail atTop (𝓝 0) := 𝔗.ηTail_tendsto
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 {n | IsRet n}, IsRet n :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hid' : ∀ n, ‖(1 : 𝔗.K n →L[ℂ] 𝔗.K n)‖ ≤ 1 := fun n => ContinuousLinearMap.norm_id_le
  have hη' : Tendsto (fun n => 𝔗.η' (n + 1)) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 0) := by
    have h1 : Tendsto (fun n => 𝔗.η (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (𝔗.η_pos n).le) (fun n => 𝔗.η_le n) ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    refine (h1.mono_left inf_le_left).congr' ?_
    filter_upwards [hmem] with n hn using (R.η'_eq n hn).symm
  have hPi : ∀ n ∈ {n | IsRet n}, 𝔗.Pi (n + 1) ≤ 3 := by
    intro n hn
    rw [R.Pi_eq n hn, R.q_one n hn, map_one]
    have h1 := 𝔗.η_le n
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := max_le ((hid' n).trans (by linarith : (1 : ℝ) ≤ 1 + 1)) (by linarith :
      1 + 1 / ((n : ℝ) + 1) ≤ 1 + 1)
    linarith
  obtain ⟨hs, hsa, -⟩ := hT.conv_limit hι 1 {n | IsRet n} infinite_isRet
    (fun n hn => IsRet.conv hn) (fun n hn => R.q_one n hn) hη' ⟨3, hPi⟩
  simp only [map_one, one_apply_eq_self] at hs hsa
  have hsa' : ∀ x, Tendsto (fun n => (adjoint T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 x) := by
    intro x
    have := hsa x
    rwa [show adjoint (1 : H →L[ℂ] H) = 1 from ContinuousLinearMap.adjoint_id,
      one_apply_eq_self] at this
  refine ⟨hs, hsa', ?_⟩
  -- the norms
  set g : ℕ → ℝ := fun n => max (max (𝔗.ηTail n) (1 / ((n : ℝ) + 1))) (𝔗.τ (n + 1)) + 𝔗.ηTail n
    with hg
  have hg0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n => 𝔗.τ (n + 1)) atTop (𝓝 0) :=
      R.τ_tendsto.comp (tendsto_add_atTop_nat 1)
    have h3 := ((hηT.max h1).max h2).add hηT
    simp only [max_self, add_zero] at h3
    exact h3
  have hup : ∀ᶠ n in atTop ⊓ 𝓟 {n | IsRet n}, ‖T ^ 𝔗.c n‖ ≤ 1 + g n := by
    filter_upwards [hmem] with n hn
    have h := hT.taper_limitnorm hι n hn.conv (1 + 1 / ((n : ℝ) + 1)) (R.Pi_eq n hn)
    rw [R.q_one n hn, map_one] at h
    have hl : l1 (1 : ℂ[X]) = 1 := by simpa using Hyp.l1_X_pow 0
    rw [hl, mul_one] at h
    refine h.trans ?_
    simp only [hg]
    have e1 : max (max (‖(1 : H →L[ℂ] H)‖ + 𝔗.ηTail n) (1 + 1 / ((n : ℝ) + 1))) (1 + 𝔗.τ (n + 1))
        ≤ 1 + max (max (𝔗.ηTail n) (1 / ((n : ℝ) + 1))) (𝔗.τ (n + 1)) := by
      rw [← max_add_add_left, ← max_add_add_left]
      exact max_le_max (max_le_max (by linarith) le_rfl) le_rfl
    linarith
  have hlow : ∀ n, ‖(T ^ 𝔗.c n) (ι 0 (𝔗.e 0))‖ ≤ ‖T ^ 𝔗.c n‖ := by
    intro n
    have := (T ^ 𝔗.c n).le_opNorm (ι 0 (𝔗.e 0))
    rwa [LinearIsometry.norm_map, 𝔗.norm_e_zero, mul_one] at this
  have h1 : Tendsto (fun n => ‖(T ^ 𝔗.c n) (ι 0 (𝔗.e 0))‖) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 1) := by
    have := (hs (ι 0 (𝔗.e 0))).norm
    rwa [LinearIsometry.norm_map, 𝔗.norm_e_zero] at this
  have h2 : Tendsto (fun n => 1 + g n) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hg0.mono_left inf_le_left)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (Eventually.of_forall hlow) hup

end Tower

end Subset
