import Subset.GridLow
import Subset.StepSpec

/-!
# The separation step: the grid

Proposition 3.1 (`prop:sep-step`) of `overleaf/subset.tex`, Steps 1 and 2 of the proof.

* `Grid.Group G r0 s c Γ γ`: a group of $`d` rows of a grid, as in Step 1: row $`r_0` has a copy
  head of scale $`s`, the rows $`r_0 + j`, $`1 \le j < d`, have recursion heads of length $`d - j`
  with the polynomial $`c z` and head scale $`\Gamma`, and all rows of the group have gap scale
  $`\gamma`. The lemmas `Group.h_base`, `Group.h_step`, `Group.h_gap` are the three lines of (3.1)
  (`eq:sep-rows`).
* `sepGrid t e τ lam u P`: the grid of Step 1, with the scales of the table:
  $`(s, \Gamma, \gamma) = (1, u, u^2)` and coefficient $`-\lambda` in the first group,
  $`(u^3, u^4, u^5)` and coefficient $`+\lambda` in the second.
* Step 2: the three kinds of terms of the boundary sum (`Group.βhead_base_le`, `Group.βhead_rec_le`,
  `Group.h_zero_eq`, `Group.norm_h_zero_le`, `sepGrid_rowEnd_le`) and `sepGrid_β_le`:
  $`\beta \le (4d - 1) C_1 u`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-! ## Small general facts -/

theorem psum_one_C_mul_X {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ℂ) (f : ℕ → E) :
    psum 1 (C c * X) f = c • f 1 := by
  simp [psum, Finset.sum_range_succ]

theorem Grid.norm_real_smul_φ_le {t : K →L[ℂ] K} {e : K} (G : Grid t e) {x : ℝ} (hx : 0 ≤ x)
    (r l : ℕ) : ‖((x : ℝ) : ℂ) • G.φ r l‖ ≤ x := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx]
  exact mul_le_of_le_one_right hx (G.norm_φ_le r l)

theorem rho_pow_self {τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ} (hn : 0 < n) : rho τ n ^ n = 1 + τ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [rho, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hn',
    Real.rpow_one]

theorem one_lt_rho {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) : 1 < rho τ n := by
  rw [rho]
  exact Real.one_lt_rpow (by linarith) (by positivity)

theorem sum_pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ∑ k ∈ Finset.range j, x ^ k ≤ (1 + x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have h1 : ∑ k ∈ Finset.range j, x ^ (k + 1) = x * ∑ k ∈ Finset.range j, x ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => pow_succ' x k
    have h2 : (1 : ℝ) ≤ (1 + x) ^ j := one_le_pow₀ (by linarith)
    rw [h1, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hx]

/-! ## Step 1: groups of rows -/

/-- A _group_ of $`d` rows of a grid, as in Step 1 of the proof of Proposition 3.1: row $`r_0` has a
copy head with scale $`s`; the row $`r_0 + j`, $`1 \le j < d`, has a recursion head of length
$`d - j` with the polynomial $`a(z) = c z` and head scale $`\Gamma`; all rows of the group have the
gap scale $`\gamma`; and $`l = 1`. -/
structure Grid.Group {t : K →L[ℂ] K} {e : K} (G : Grid t e) (r0 : ℕ) (s : ℝ) (c : ℂ) (Γ γ : ℝ) :
    Prop where
  /-- the group fits into the grid -/
  le : r0 + d ≤ G.rstar
  /-- $`l = 1` -/
  l_eq : G.l = 1
  /-- row $`r_0` has a copy head with scale $`s` -/
  base : G.head r0 = .copy s
  /-- row $`r_0 + j` has a recursion head of length $`d - j` with polynomial $`c z` and head scale
$`\Gamma` -/
  recr : ∀ j, 0 < j → j < d → G.head (r0 + j) = .recur (d - j) (C c * X) Γ
  /-- the gap scale is $`\gamma` -/
  gam : ∀ j, j < d → G.γ (r0 + j) = γ

namespace Grid.Group

variable {t : K →L[ℂ] K} {e : K} {G : Grid t e} {r0 : ℕ} {s : ℝ} {c : ℂ} {Γ γ : ℝ}

theorem n_eq (F : G.Group r0 s c Γ γ) {j : ℕ} (hj : j < d) : G.n (r0 + j) = d - j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.add_zero, G.n_copy F.base, Nat.sub_zero]
  · rw [G.n_recur (F.recr j hj0 hj)]

theorem s_pos (F : G.Group r0 s c Γ γ) (hG : G.Valid) : 0 < s := hG.copy_pos r0 s F.base

theorem γ_pos (F : G.Group r0 s c Γ γ) (hG : G.Valid) : 0 < γ := by
  have h := hG.γ_pos (r0 + 0)
  rwa [F.gam 0 hG.d_pos] at h

theorem Γ_pos (F : G.Group r0 s c Γ γ) (hG : G.Valid) {j : ℕ} (hj0 : 0 < j) (hj : j < d) : 0 < Γ :=
  (hG.recur_ok _ _ _ _ (F.recr j hj0 hj)).2.2.2

/-- (3.1) `eq:sep-rows`, first line: $`h_{r_0,i} = s J t^i e` for $`i < d`. -/
theorem h_base (F : G.Group r0 s c Γ γ) (hG : G.Valid) {l : ℕ} (hl : l < d) :
    G.h r0 l = (s : ℂ) • G.J r0 ((t ^ l) e) :=
  G.h_copy (by have := F.le; have := hG.d_pos; omega) F.base hl

/-- (3.1) `eq:sep-rows`, third line: $`h_{r_0+j,i} = \gamma \rho^i \varphi_{r_0+j,i}` for
$`i + j \ge d`. -/
theorem h_gap (F : G.Group r0 s c Γ γ) {j l : ℕ} (hj : j < d) (hl : d ≤ j + l) :
    G.h (r0 + j) l = ((γ * G.ρ ^ l : ℝ) : ℂ) • G.φ (r0 + j) l := by
  rw [Grid.h_gap G (by have := F.le; omega) (by rw [F.n_eq hj]; omega), Grid.g, F.gam j hj]

/-- (3.1) `eq:sep-rows`, second line:
$`h_{r_0+j+1,i} = c h_{r_0+j,i+1} + \Gamma \varphi_{r_0+j+1,i}` for $`i + j + 1 < d`. -/
theorem h_step (F : G.Group r0 s c Γ γ) {j l : ℕ} (hjl : j + 1 + l < d) :
    G.h (r0 + j + 1) l = c • G.h (r0 + j) (l + 1) + (Γ : ℂ) • G.φ (r0 + j + 1) l := by
  have h := G.h_recur (r := r0 + j) (by have := F.le; omega)
    (F.recr (j + 1) (by omega) (by omega)) (i := l) (by omega)
  rw [h, F.l_eq, psum_one_C_mul_X]

/-- The chain vectors of a group have no component in the copy head of a row outside the group. -/
theorem Ja_h_eq_zero (F : G.Group r0 s c Γ γ) (hG : G.Valid) {r' : ℕ}
    (hr' : ∀ j, j < d → r' ≠ r0 + j) : ∀ j, j < d → ∀ i, G.Ja r' (G.h (r0 + j) i) = 0 := by
  intro j
  induction j with
  | zero =>
    intro hd i
    have h0 : r' ≠ r0 := hr' 0 hd
    rcases Nat.lt_or_ge i d with h | h
    · rw [Nat.add_zero, F.h_base hG h, map_smul, G.Ja_J_of_ne h0, smul_zero]
    · rw [F.h_gap hd (by omega), map_smul, G.Ja_φ_eq_zero (Or.inl (hr' 0 hd)), smul_zero]
  | succ j ih =>
    intro hj i
    rcases Nat.lt_or_ge (j + 1 + i) d with h | h
    · have e1 : G.h (r0 + (j + 1)) i = _ := F.h_step h
      have hne : r' ≠ r0 + j + 1 := hr' (j + 1) hj
      rw [e1, map_add, map_smul, map_smul, ih (by omega),
        G.Ja_φ_eq_zero (Or.inl hne), smul_zero, smul_zero, add_zero]
    · rw [F.h_gap hj (by omega), map_smul, G.Ja_φ_eq_zero (Or.inl (hr' (j + 1) hj)), smul_zero]

/-! ## Step 2: the terms of the boundary sum -/

/-- Step 2, copy heads: the term of the boundary sum is at most
$`\kappa \gamma \rho^d / s \le (1 + \tau) \kappa \gamma / s`. -/
theorem βhead_base_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ) :
    G.βhead r0 ≤ (1 + τ) * κ t e * (γ / s) := by
  have hs := F.s_pos hG
  have hγ := F.γ_pos hG
  have hγ0 : G.γ r0 = γ := F.gam 0 hG.d_pos
  rw [G.βhead_copy F.base, hγ0]
  have h1 : ‖coord t e (d - 1)‖ * (γ * G.ρ ^ d) ≤ κ t e * (γ * (1 + τ)) :=
    mul_le_mul (norm_coord_le_κ _) (mul_le_mul_of_nonneg_left hρ hγ.le)
      (mul_nonneg hγ.le (pow_nonneg hG.ρ_pos.le _)) κ_nonneg
  calc _ ≤ κ t e * (γ * (1 + τ)) / s := div_le_div_of_nonneg_right h1 hs.le
    _ = (1 + τ) * κ t e * (γ / s) := by ring

/-- Step 2, recursion heads: for the row $`r_0 + j`, $`1 \le j < d`, the vector of the boundary sum
is $`g_{r_0+j,d-j} - c h_{r_0+j-1,d-j+1}`, a combination of two coordinate vectors in columns at
most $`d`, and the term is at most $`(1 + \tau)(1 + \lambda) \gamma / \Gamma`. -/
theorem βhead_rec_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ lam : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ)
    (hc : ‖c‖ ≤ lam) {j : ℕ} (hj0 : 0 < j) (hj : j < d) :
    G.βhead (r0 + j) ≤ (1 + τ) * (1 + lam) * (γ / Γ) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hγ := F.γ_pos hG
  have hΓ0 := F.Γ_pos hG hj0 hj
  have hlam : 0 ≤ lam := (norm_nonneg c).trans hc
  have hρ0 : 0 ≤ G.ρ := hG.ρ_pos.le
  have e1 : r0 + (j + 1) - 1 = r0 + j := by omega
  have e2 : d - (j + 1) + 1 = d - j := by omega
  have hpow : ∀ n, n ≤ d → G.ρ ^ n ≤ 1 + τ := fun n hn =>
    (pow_le_pow_right₀ hG.ρ_ge hn).trans hρ
  have hτ : 0 ≤ 1 + τ := (pow_nonneg hρ0 d).trans hρ
  rw [G.βhead_recur (F.recr (j + 1) hj0 hj), F.l_eq, psum_one_C_mul_X, e1, e2,
    F.h_gap (j := j) (by omega) (by omega), Grid.g, F.gam (j + 1) hj]
  have h1 : ‖((γ * G.ρ ^ (d - (j + 1)) : ℝ) : ℂ) • G.φ (r0 + (j + 1)) (d - (j + 1))‖ ≤
      γ * (1 + τ) := by
    refine (G.norm_real_smul_φ_le (mul_nonneg hγ.le (pow_nonneg hρ0 _)) _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) hγ.le
  have h2 : ‖c • ((γ * G.ρ ^ (d - j) : ℝ) : ℂ) • G.φ (r0 + j) (d - j)‖ ≤ lam * (γ * (1 + τ)) := by
    rw [norm_smul]
    refine mul_le_mul hc ?_ (norm_nonneg _) hlam
    refine (G.norm_real_smul_φ_le (mul_nonneg hγ.le (pow_nonneg hρ0 _)) _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hpow _ (by omega)) hγ.le
  have h3 : ‖((γ * G.ρ ^ (d - (j + 1)) : ℝ) : ℂ) • G.φ (r0 + (j + 1)) (d - (j + 1)) -
      c • ((γ * G.ρ ^ (d - j) : ℝ) : ℂ) • G.φ (r0 + j) (d - j)‖ ≤
      γ * (1 + τ) + lam * (γ * (1 + τ)) := (norm_sub_le _ _).trans (add_le_add h1 h2)
  calc _ ≤ 1 / Γ * (γ * (1 + τ) + lam * (γ * (1 + τ))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + τ) * (1 + lam) * (γ / Γ) := by ring

/-- Step 2, row ends: iterating (3.1),
$`h_{r_0+j,l} = c^j h_{r_0,j+l} + \Gamma \sum_{k<j} c^k \varphi_{r_0+j-k,l+k}` for $`j + l < d`
(the paper states the case $`l = 0`). -/
theorem h_iter (F : G.Group r0 s c Γ γ) : ∀ j l, j + l < d →
    G.h (r0 + j) l = c ^ j • G.h r0 (j + l) +
      (Γ : ℂ) • ∑ k ∈ Finset.range j, c ^ k • G.φ (r0 + j - k) (l + k) := by
  intro j
  induction j with
  | zero =>
    intro l _
    simp
  | succ j ih =>
    intro l hl
    have e1 : G.h (r0 + (j + 1)) l = _ := F.h_step (j := j) (l := l) (by omega)
    have hsum : ∑ k ∈ Finset.range (j + 1), c ^ k • G.φ (r0 + (j + 1) - k) (l + k) =
        G.φ (r0 + j + 1) l + c • ∑ k ∈ Finset.range j, c ^ k • G.φ (r0 + j - k) (l + 1 + k) := by
      rw [Finset.sum_range_succ', pow_zero, one_smul, Nat.add_zero, Nat.sub_zero, add_comm,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [smul_smul, ← pow_succ', show r0 + (j + 1) - (k + 1) = r0 + j - k by omega,
        show l + (k + 1) = l + 1 + k by omega]
    rw [e1, ih (l + 1) (by omega), hsum, show j + (l + 1) = j + 1 + l by omega, smul_add,
      smul_add, smul_smul, ← pow_succ', smul_comm c (Γ : ℂ), add_assoc]
    congr 1
    rw [add_comm]

/-- Step 2, row ends: $`h_{r_0+j,0} = c^j h_{r_0,j} + \Gamma \sum_{k<j} c^k \varphi_{r_0+j-k,k}` for
$`j < d`. -/
theorem h_zero_eq (F : G.Group r0 s c Γ γ) {j : ℕ} (hj : j < d) :
    G.h (r0 + j) 0 = c ^ j • G.h r0 j +
      (Γ : ℂ) • ∑ k ∈ Finset.range j, c ^ k • G.φ (r0 + j - k) k := by
  have h := F.h_iter j 0 (by omega)
  simpa using h

/-- Step 2, row ends: $`\|h_{r_0+j,0}\| \le \lambda^j s \kappa' + \Gamma \sum_{k<j} \lambda^k` for
$`j < d`. -/
theorem norm_h_zero_le' (F : G.Group r0 s c Γ γ) (hG : G.Valid) {lam : ℝ} (hc : ‖c‖ ≤ lam)
    (hΓ : 0 ≤ Γ) {j : ℕ} (hj : j < d) :
    ‖G.h (r0 + j) 0‖ ≤ lam ^ j * s * κ' t e + Γ * ∑ k ∈ Finset.range j, lam ^ k := by
  have hs := F.s_pos hG
  have hlam : 0 ≤ lam := (norm_nonneg c).trans hc
  rw [F.h_zero_eq hj, F.h_base hG hj]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _) ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left ((G.norm_J_le r0 _).trans (hG.block.norm_pow_e_le j)) hs.le
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hΓ]
    refine mul_le_mul_of_nonneg_left ?_ hΓ
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, norm_pow]
    calc ‖c‖ ^ k * ‖G.φ (r0 + j - k) k‖ ≤ lam ^ k * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _) (G.norm_φ_le _ _) (norm_nonneg _)
            (by positivity)
      _ = lam ^ k := mul_one _

/-- Step 2, row ends: $`\|h_{r_0+j,0}\| \le M_0 = (1 + \lambda)^d (\kappa' + 1)` for $`j < d`, if
$`s, \Gamma \le 1`. -/
theorem norm_h_zero_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {lam : ℝ} (hc : ‖c‖ ≤ lam)
    (hΓ : 0 ≤ Γ) (hΓ1 : Γ ≤ 1) (hs1 : s ≤ 1) {j : ℕ} (hj : j < d) :
    ‖G.h (r0 + j) 0‖ ≤ (1 + lam) ^ d * (κ' t e + 1) := by
  have hs := F.s_pos hG
  have hlam : 0 ≤ lam := (norm_nonneg c).trans hc
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  refine (F.norm_h_zero_le' hG hc hΓ hj).trans ?_
  have h1 : lam ^ j ≤ (1 + lam) ^ d :=
    (pow_le_pow_left₀ hlam (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj.le)
  have h2 : ∑ k ∈ Finset.range j, lam ^ k ≤ (1 + lam) ^ d :=
    (sum_pow_le_one_add_pow hlam j).trans (pow_le_pow_right₀ (by linarith) hj.le)
  have h3 : 0 ≤ ∑ k ∈ Finset.range j, lam ^ k := Finset.sum_nonneg fun k _ => pow_nonneg hlam k
  have h4 : lam ^ j * s * κ' t e ≤ (1 + lam) ^ d * κ' t e := by
    refine mul_le_mul_of_nonneg_right ?_ hκ'
    calc lam ^ j * s ≤ lam ^ j * 1 := mul_le_mul_of_nonneg_left hs1 (pow_nonneg hlam j)
      _ ≤ (1 + lam) ^ d := by rw [mul_one]; exact h1
  have h5 : Γ * ∑ k ∈ Finset.range j, lam ^ k ≤ (1 + lam) ^ d :=
    (mul_le_of_le_one_left h3 hΓ1).trans h2
  linarith

end Grid.Group

/-! ## Step 1: the grid of the separation step -/

/-- The heads of the grid of Step 1 (rows $`r < 2d`; periodic for the other $`r`). -/
def sepHead (n : ℕ) (lam u : ℝ) (r : ℕ) : Head :=
  if r % n = 0 then .copy (if r < n then 1 else u ^ 3)
  else .recur (n - r % n) (C (((if r < n then -lam else lam : ℝ)) : ℂ) * X)
    (if r < n then u else u ^ 4)

/-- The grid of Step 1 of the proof of Proposition 3.1: $`2d` rows of length $`P`, $`l = 1`,
$`\rho = (1 + \tau)^{1/d}`; the scales are $`(s, \Gamma, \gamma) = (1, u, u^2)` in the first group
(rows $`0, \dots, d-1`, coefficient $`-\lambda`) and $`(u^3, u^4, u^5)` in the second (rows
$`d, \dots, 2d-1`, coefficient $`+\lambda`). -/
def sepGrid (t : K →L[ℂ] K) (e : K) (τ lam u : ℝ) (P : ℕ) : Grid t e where
  rstar := 2 * d
  l := 1
  c := P
  ρ := rho τ d
  head := sepHead d lam u
  γ r := if r < d then u ^ 2 else u ^ 5
  u _ := stdOrthonormalBasis ℂ K

variable {t : K →L[ℂ] K} {e : K} {τ lam u : ℝ} {P : ℕ}

/-- The hypotheses on the parameters of the grid of Step 1. -/
structure SepParams (t : K →L[ℂ] K) (e : K) (τ lam u : ℝ) (P : ℕ) : Prop where
  block : IsBlock t e
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  lam_ge : 2 ≤ lam
  u_pos : 0 < u
  u_lt : u < 1
  P_ge : d + 2 ≤ P

namespace SepParams

theorem d_pos (h : SepParams t e τ lam u P) : 0 < d := h.block.finrank_pos

theorem valid (h : SepParams t e τ lam u P) : (sepGrid t e τ lam u P).Valid where
  block := h.block
  rstar_pos := by have := h.d_pos; show 1 ≤ 2 * d; omega
  l_pos := le_rfl
  c_ge := h.P_ge
  one_lt_ρ := one_lt_rho h.τ_pos h.d_pos
  row0 := ⟨1, by
    show sepHead d lam u 0 = _
    rw [sepHead, ite_eq_left (Nat.zero_mod _), ite_eq_left h.d_pos]⟩
  copy_pos := by
    intro r s hk
    change sepHead d lam u r = _ at hk
    unfold sepHead at hk
    have hu := h.u_pos
    split_ifs at hk <;> cases hk <;> positivity
  recur_ok := by
    intro r n a Γ hk
    change sepHead d lam u r = _ at hk
    unfold sepHead at hk
    have hu := h.u_pos
    have hm := Nat.mod_lt r h.d_pos
    have hdeg : ∀ c : ℂ, (C c * X : ℂ[X]).natDegree ≤ 1 := fun c =>
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    split_ifs at hk with h1 h2 <;> cases hk <;>
      exact ⟨by omega, by omega, hdeg _, by positivity⟩
  γ_pos := by
    intro r
    have hu := h.u_pos
    show 0 < if r < d then u ^ 2 else u ^ 5
    split_ifs <;> positivity

/-- The first group: rows $`0, \dots, d-1`, $`(s, c, \Gamma, \gamma) = (1, -\lambda, u, u^2)`. -/
theorem groupM (h : SepParams t e τ lam u P) :
    (sepGrid t e τ lam u P).Group 0 1 (-(lam : ℂ)) u (u ^ 2) where
  le := by show 0 + d ≤ 2 * d; omega
  l_eq := rfl
  base := by
    show sepHead d lam u 0 = _
    rw [sepHead, ite_eq_left (Nat.zero_mod _), ite_eq_left h.d_pos]
  recr := by
    intro j hj0 hj
    show sepHead d lam u (0 + j) = _
    rw [Nat.zero_add, sepHead, Nat.mod_eq_of_lt hj, ite_eq_right (by omega), ite_eq_left hj, ite_eq_left hj]
    push_cast
    rfl
  gam := by
    intro j hj
    show (if 0 + j < d then u ^ 2 else u ^ 5) = u ^ 2
    rw [ite_eq_left (by omega)]

/-- The second group: rows $`d, \dots, 2d-1`,
$`(s, c, \Gamma, \gamma) = (u^3, +\lambda, u^4, u^5)`. -/
theorem groupP (h : SepParams t e τ lam u P) :
    (sepGrid t e τ lam u P).Group d (u ^ 3) (lam : ℂ) (u ^ 4) (u ^ 5) where
  le := by show d + d ≤ 2 * d; omega
  l_eq := rfl
  base := by
    show sepHead d lam u d = _
    rw [sepHead, ite_eq_left (Nat.mod_self _), ite_eq_right (lt_irrefl _)]
  recr := by
    intro j hj0 hj
    show sepHead d lam u (d + j) = _
    rw [sepHead, Nat.add_mod_left, Nat.mod_eq_of_lt hj, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  gam := by
    intro j hj
    show (if d + j < d then u ^ 2 else u ^ 5) = u ^ 5
    rw [ite_eq_right (by omega)]

theorem ρ_pow (h : SepParams t e τ lam u P) : (sepGrid t e τ lam u P).ρ ^ d = 1 + τ :=
  rho_pow_self h.τ_pos.le h.d_pos

theorem norm_cM (h : SepParams t e τ lam u P) : ‖(-(lam : ℂ))‖ ≤ lam := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith [h.lam_ge])]

theorem norm_cP (h : SepParams t e τ lam u P) : ‖(lam : ℂ)‖ ≤ lam := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [h.lam_ge])]

/-- The rows $`0` and $`d` are the rows with a copy head. -/
theorem copies_eq (h : SepParams t e τ lam u P) : (sepGrid t e τ lam u P).copies = {0, d} := by
  have hd := h.d_pos
  ext r
  rw [Grid.mem_copies, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, s, hs⟩
    change r < 2 * d at hr
    change sepHead d lam u r = _ at hs
    unfold sepHead at hs
    by_cases h1 : r % d = 0
    · rcases Nat.lt_or_ge r d with h2 | h2
      · left
        rwa [Nat.mod_eq_of_lt h2] at h1
      · right
        have : (r - d) % d = 0 := by rw [← Nat.mod_eq_sub_mod h2]; exact h1
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
    · rw [ite_eq_right h1] at hs
      cases hs
  · rintro (rfl | rfl)
    · exact ⟨by show 0 < 2 * d; omega, _, h.groupM.base⟩
    · exact ⟨by show d < 2 * d; omega, _, h.groupP.base⟩

/-- $`h_{2d,i} = 0`. -/
theorem h_2d (i : ℕ) : (sepGrid t e τ lam u P).h (d + d) i = 0 :=
  Grid.h_of_le _ (by show 2 * d ≤ d + d; omega) i

/-- Step 2: $`\|h_{d,0}\| \le \kappa'`. -/
theorem norm_h_d_le (h : SepParams t e τ lam u P) :
    ‖(sepGrid t e τ lam u P).h d 0‖ ≤ u ^ 3 * κ' t e := by
  have hu := h.u_pos
  rw [h.groupP.h_base h.valid h.d_pos, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Grid.norm_J_le _ d _).trans (h.block.norm_pow_e_le 0)) (by positivity)

end SepParams

/-- $`C_1 = \max\{(1 + \tau) \kappa, (1 + \tau)(1 + \lambda)\}` (Step 2). -/
def sepC₁ (t : K →L[ℂ] K) (e : K) (τ lam : ℝ) : ℝ := max ((1 + τ) * κ t e) ((1 + τ) * (1 + lam))

/-- $`M_0 = (1 + \lambda)^d (\kappa' + 1)` (Step 2). -/
def sepM₀ (t : K →L[ℂ] K) (e : K) (lam : ℝ) : ℝ := (1 + lam) ^ d * (κ' t e + 1)

namespace SepParams

theorem one_le_C₁ (h : SepParams t e τ lam u P) : 1 ≤ sepC₁ t e τ lam := by
  refine le_trans ?_ (le_max_right _ _)
  nlinarith [h.τ_pos, h.lam_ge]

/-- Step 2: all the chain vectors $`h_{r+1,0}`, $`r < 2d - 1`, have norm at most $`M_0`. -/
theorem norm_h_succ_zero_le (h : SepParams t e τ lam u P) {r : ℕ} (hr : r + 1 < 2 * d) :
    ‖(sepGrid t e τ lam u P).h (r + 1) 0‖ ≤ sepM₀ t e lam := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hG := h.valid
  rcases Nat.lt_or_ge (r + 1) d with h1 | h1
  · have := h.groupM.norm_h_zero_le hG h.norm_cM hu.le hu1.le le_rfl h1
    rwa [Nat.zero_add] at this
  · have := h.groupP.norm_h_zero_le hG h.norm_cP (by positivity) (pow_le_one₀ hu.le hu1.le)
      (pow_le_one₀ hu.le hu1.le) (j := r + 1 - d) (by omega)
    rwa [show d + (r + 1 - d) = r + 1 by omega] at this

/-- Step 2, copy heads: each contributes at most $`(1 + \tau) \kappa u^2`. -/
theorem βhead_copy_le (h : SepParams t e τ lam u P) :
    (sepGrid t e τ lam u P).βhead 0 ≤ (1 + τ) * κ t e * u ^ 2 ∧
      (sepGrid t e τ lam u P).βhead d ≤ (1 + τ) * κ t e * u ^ 2 := by
  have hu := h.u_pos
  constructor
  · have := h.groupM.βhead_base_le h.valid h.ρ_pow.le
    rwa [div_one] at this
  · have := h.groupP.βhead_base_le h.valid h.ρ_pow.le
    rwa [show u ^ 5 / u ^ 3 = u ^ 2 by field_simp] at this

/-- Step 2, recursion heads: each contributes at most $`(1 + \tau)(1 + \lambda) u`. -/
theorem βhead_recur_le (h : SepParams t e τ lam u P) {j : ℕ} (hj0 : 0 < j) (hj : j < d) :
    (sepGrid t e τ lam u P).βhead j ≤ (1 + τ) * (1 + lam) * u ∧
      (sepGrid t e τ lam u P).βhead (d + j) ≤ (1 + τ) * (1 + lam) * u := by
  have hu := h.u_pos
  constructor
  · have := h.groupM.βhead_rec_le h.valid h.ρ_pow.le h.norm_cM hj0 hj
    rwa [Nat.zero_add, show u ^ 2 / u = u by field_simp] at this
  · have := h.groupP.βhead_rec_le h.valid h.ρ_pow.le h.norm_cP hj0 hj
    rwa [show u ^ 5 / u ^ 4 = u by field_simp] at this

/-- Step 2: every head contributes at most $`C_1 u` to the boundary sum. -/
theorem βhead_le (h : SepParams t e τ lam u P) {r : ℕ} (hr : r < 2 * d) :
    (sepGrid t e τ lam u P).βhead r ≤ sepC₁ t e τ lam * u := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hκ : 0 ≤ (1 + τ) * κ t e := mul_nonneg (by linarith [h.τ_pos]) κ_nonneg
  have hc : (1 + τ) * κ t e * u ^ 2 ≤ sepC₁ t e τ lam * u := by
    calc (1 + τ) * κ t e * u ^ 2 ≤ (1 + τ) * κ t e * u :=
          mul_le_mul_of_nonneg_left (by nlinarith) hκ
      _ ≤ sepC₁ t e τ lam * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le
  have hr' : (1 + τ) * (1 + lam) * u ≤ sepC₁ t e τ lam * u :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
  rcases Nat.lt_or_ge r d with h1 | h1
  · rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact h.βhead_copy_le.1.trans hc
    · exact (h.βhead_recur_le h0 h1).1.trans hr'
  · rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · exact h.βhead_copy_le.2.trans hc
    · have := (h.βhead_recur_le (j := r - d) (by omega) (by omega)).2
      rw [show d + (r - d) = r by omega] at this
      exact this.trans hr'

/-- Step 2, row ends: if $`M_0 \le u^6 \rho^{P-1}`, every row end contributes at most $`u`. -/
theorem rowEnd_le (h : SepParams t e τ lam u P)
    (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1)) {r : ℕ} (hr : r + 1 < 2 * d) :
    ‖(sepGrid t e τ lam u P).h (r + 1) 0‖ /
      ((sepGrid t e τ lam u P).γ r * (sepGrid t e τ lam u P).ρ ^ ((sepGrid t e τ lam u P).c - 1))
      ≤ u := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hρ : 0 < rho τ d ^ (P - 1) := pow_pos (zero_lt_one.trans (one_lt_rho h.τ_pos h.d_pos)) _
  have hγ : u ^ 5 ≤ (sepGrid t e τ lam u P).γ r := by
    show u ^ 5 ≤ if r < d then u ^ 2 else u ^ 5
    split_ifs
    · exact pow_le_pow_of_le_one hu.le hu1.le (by norm_num)
    · exact le_rfl
  have hpos : 0 < (sepGrid t e τ lam u P).γ r * rho τ d ^ (P - 1) :=
    mul_pos (h.valid.γ_pos r) hρ
  show _ / ((sepGrid t e τ lam u P).γ r * rho τ d ^ (P - 1)) ≤ u
  rw [div_le_iff₀ hpos]
  refine (h.norm_h_succ_zero_le hr).trans (hP.trans ?_)
  calc u ^ 6 * rho τ d ^ (P - 1) = u * (u ^ 5 * rho τ d ^ (P - 1)) := by ring
    _ ≤ u * ((sepGrid t e τ lam u P).γ r * rho τ d ^ (P - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hρ.le) hu.le

/-- Step 2: $`\beta \le (4d - 1) C_1 u`, if $`M_0 \le u^6 \rho^{P-1}`. -/
theorem β_le (h : SepParams t e τ lam u P) (hP : sepM₀ t e lam ≤ u ^ 6 * rho τ d ^ (P - 1)) :
    (sepGrid t e τ lam u P).β ≤ (4 * (d : ℝ) - 1) * sepC₁ t e τ lam * u := by
  have hu := h.u_pos
  have hd := h.d_pos
  have h1 : ∑ r ∈ Finset.range (2 * d), (sepGrid t e τ lam u P).βhead r ≤
      ∑ _r ∈ Finset.range (2 * d), sepC₁ t e τ lam * u :=
    Finset.sum_le_sum fun r hr => h.βhead_le (Finset.mem_range.1 hr)
  have h2 : ∑ r ∈ Finset.range (2 * d - 1), ‖(sepGrid t e τ lam u P).h (r + 1) 0‖ /
      ((sepGrid t e τ lam u P).γ r * (sepGrid t e τ lam u P).ρ ^ ((sepGrid t e τ lam u P).c - 1)) ≤
      ∑ _r ∈ Finset.range (2 * d - 1), sepC₁ t e τ lam * u := by
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_range] at hr
    refine (h.rowEnd_le hP (by omega)).trans ?_
    exact le_mul_of_one_le_left hu.le h.one_le_C₁
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  have h3 : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h3] at h2
  push_cast at h1
  show ∑ r ∈ Finset.range (2 * d), _ + ∑ r ∈ Finset.range (2 * d - 1), _ ≤ _
  linarith

end SepParams

end

end Subset
