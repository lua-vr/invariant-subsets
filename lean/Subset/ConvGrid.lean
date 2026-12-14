import Subset.GridShifts
import Subset.StepSpec

/-!
# The tapered grid

§4 "The conversion step" of `overleaf/subset.tex`: the tapered grid of Proposition 4.1
(`prop:conversion`).

`convGrid t e q ϑ τ Γ m γ c` is the grid of §2.b with $`m + 1` rows of length $`c`; row $`0` has a
copy head with scale $`1` (the isometry $`J = J_0` is given by the standard orthonormal basis of
$`K`); the rows $`s = 1, \dots, m` have recursion heads of length $`d` with polynomial
$`a_s = w_s q`, $`w_s = (m - s)/(m - 1)`, and head scale $`G_s = \Gamma \vartheta^{s-1}`; all gap
scales are $`\gamma`; $`\rho = (1 + \tau)^{1/d}`, $`l = \max\{1, \deg q\}`.

`ConvPar` collects the standing assumptions on the parameters; the chain formulas (4.1)
`eq:taper-row` are `convGrid_h_zero`, `convGrid_h_succ`, `convGrid_h_gap`.
-/

open Polynomial Module
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- The weight $`w_s = (m - s)/(m - 1)` of row $`s` of the tapered grid. -/
def convW (m s : ℕ) : ℝ := ((m : ℝ) - s) / ((m : ℝ) - 1)

/-- The head scale $`G_s = \Gamma \vartheta^{s-1}` of row $`s \ge 1` of the tapered grid. -/
def convG (Γ ϑ : ℝ) (s : ℕ) : ℝ := Γ * ϑ ^ (s - 1)

/-- $`l = \max\{1, \deg q\}`. -/
def convL (q : ℂ[X]) : ℕ := max 1 q.natDegree

/-- The tapered grid of Proposition 4.1 (`prop:conversion`). -/
def convGrid (t : K →L[ℂ] K) (e : K) (q : ℂ[X]) (ϑ τ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) : Grid t e where
  rstar := m + 1
  l := convL q
  c := c
  ρ := rho τ d
  head := fun s => match s with
    | 0 => .copy 1
    | s + 1 => .recur d (C (convW m (s + 1) : ℂ) * q) (convG Γ ϑ (s + 1))
  γ := fun _ => γ
  u := fun _ => stdOrthonormalBasis ℂ K

theorem convW_one {m : ℕ} (hm : 2 ≤ m) : convW m 1 = 1 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [convW, Nat.cast_one, div_self (by linarith)]

theorem convW_self (m : ℕ) : convW m m = 0 := by
  rw [convW, sub_self, zero_div]

theorem convW_nonneg {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) : 0 ≤ convW m s := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : (s : ℝ) ≤ m := by exact_mod_cast hs
  exact div_nonneg (by linarith) (by linarith)

theorem convW_le_one {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) : convW m s ≤ 1 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [convW, div_le_one (by linarith)]
  linarith

/-- $`w_{s+1} - w_s = -1/(m - 1)`. -/
theorem convW_succ_sub {m : ℕ} (s : ℕ) : convW m (s + 1) - convW m s = -(1 / ((m : ℝ) - 1)) := by
  rw [convW, convW, Nat.cast_add, Nat.cast_one]
  ring

theorem convG_pos {Γ ϑ : ℝ} (hΓ : 0 < Γ) (hϑ : 0 < ϑ) (s : ℕ) : 0 < convG Γ ϑ s :=
  mul_pos hΓ (pow_pos hϑ _)

theorem convG_succ (Γ ϑ : ℝ) {s : ℕ} (hs : 1 ≤ s) : convG Γ ϑ (s + 1) = ϑ * convG Γ ϑ s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [convG, Nat.add_sub_cancel]
  ring

theorem convG_one (Γ ϑ : ℝ) : convG Γ ϑ 1 = Γ := by
  simp [convG]

/-- $`G_s \ge \Gamma` for $`\vartheta \ge 1`. -/
theorem le_convG {Γ ϑ : ℝ} (hΓ : 0 ≤ Γ) (hϑ : 1 ≤ ϑ) (s : ℕ) : Γ ≤ convG Γ ϑ s :=
  le_mul_of_one_le_right hΓ (one_le_pow₀ hϑ)

/-- $`G_s \le G_m` for $`s \le m`, $`\vartheta \ge 1`. -/
theorem convG_mono {Γ ϑ : ℝ} (hΓ : 0 ≤ Γ) (hϑ : 1 ≤ ϑ) {s m : ℕ} (hs : s ≤ m) :
    convG Γ ϑ s ≤ convG Γ ϑ m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϑ (by omega)) hΓ

theorem one_lt_rho {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) : 1 < rho τ n :=
  Real.one_lt_rpow (by linarith) (by positivity)

theorem rho_pow {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) : rho τ n ^ n = 1 + τ := by
  rw [rho, one_div]
  exact Real.rpow_inv_natCast_pow (by linarith) hn.ne'

theorem psum_C_mul {E : Type*} [AddCommGroup E] [Module ℂ E] (l : ℕ) (w : ℂ) (q : ℂ[X])
    (f : ℕ → E) : psum l (C w * q) f = w • psum l q f := by
  simp only [psum, coeff_C_mul, Finset.smul_sum, smul_smul]

/-- The standing assumptions on the parameters of the tapered grid: $`(K, t, e)` is a block,
$`\vartheta \ge 1`, $`0 < \tau`, $`0 < \Gamma`, $`m \ge 2`, $`\gamma > 0`, $`c > d + l`. -/
structure ConvPar (t : K →L[ℂ] K) (e : K) (q : ℂ[X]) (ϑ τ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) : Prop where
  block : IsBlock t e
  one_le_ϑ : 1 ≤ ϑ
  τ_pos : 0 < τ
  Γ_pos : 0 < Γ
  two_le_m : 2 ≤ m
  γ_pos : 0 < γ
  lt_c : d + convL q < c

section

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c

theorem convGrid_head_zero : (𝔊).head 0 = .copy 1 := rfl

theorem convGrid_head_succ (s : ℕ) :
    (𝔊).head (s + 1) = .recur d (C (convW m (s + 1) : ℂ) * q) (convG Γ ϑ (s + 1)) := rfl

theorem convGrid_n (r : ℕ) : (𝔊).n r = d := by
  cases r with
  | zero => exact (𝔊).n_copy convGrid_head_zero
  | succ s => exact (𝔊).n_recur (convGrid_head_succ s)

theorem convL_pos (q : ℂ[X]) : 1 ≤ convL q := le_max_left _ _

theorem natDegree_le_convL (q : ℂ[X]) : q.natDegree ≤ convL q := le_max_right _ _

theorem ConvPar.d_pos (P : ConvPar t e q ϑ τ Γ m γ c) : 0 < d := P.block.finrank_pos

theorem ConvPar.ϑ_pos (P : ConvPar t e q ϑ τ Γ m γ c) : 0 < ϑ := lt_of_lt_of_le zero_lt_one P.one_le_ϑ

theorem ConvPar.valid (P : ConvPar t e q ϑ τ Γ m γ c) : (𝔊).Valid where
  block := P.block
  rstar_pos := Nat.succ_pos m
  l_pos := convL_pos q
  c_ge := P.lt_c
  one_lt_ρ := one_lt_rho P.τ_pos P.d_pos
  row0 := ⟨1, rfl⟩
  copy_pos := fun r s hk => by
    cases r with
    | zero => rw [convGrid_head_zero] at hk; cases hk; exact one_pos
    | succ r => rw [convGrid_head_succ] at hk; cases hk
  recur_ok := fun r n a Γ' hk => by
    cases r with
    | zero => rw [convGrid_head_zero] at hk; cases hk
    | succ r =>
      rw [convGrid_head_succ] at hk
      cases hk
      exact ⟨P.d_pos, le_rfl, (natDegree_C_mul_le _ _).trans (natDegree_le_convL q),
        convG_pos P.Γ_pos P.ϑ_pos _⟩
  γ_pos := fun _ => P.γ_pos

theorem convGrid_copies : (𝔊).copies = {0} := by
  ext r
  rw [Grid.mem_copies, Finset.mem_singleton]
  constructor
  · rintro ⟨-, s, hk⟩
    cases r with
    | zero => rfl
    | succ r => rw [convGrid_head_succ] at hk; cases hk
  · rintro rfl
    exact ⟨Nat.succ_pos m, 1, rfl⟩

theorem ConvPar.ρ_pos (P : ConvPar t e q ϑ τ Γ m γ c) : 0 < rho τ d :=
  lt_trans zero_lt_one (one_lt_rho P.τ_pos P.d_pos)

theorem ConvPar.one_le_ρ (P : ConvPar t e q ϑ τ Γ m γ c) : 1 ≤ rho τ d :=
  (one_lt_rho P.τ_pos P.d_pos).le

/-- (4.1) `eq:taper-row`, row $`0`: $`h_{0,i} = J t^i e` for $`i < d`. -/
theorem convGrid_h_zero {i : ℕ} (hi : i < d) : (𝔊).h 0 i = (𝔊).J 0 ((t ^ i) e) := by
  rw [(𝔊).h_copy (Nat.succ_pos m) convGrid_head_zero hi, Complex.ofReal_one, one_smul]

/-- (4.1) `eq:taper-row`, rows $`1 \le s \le m`:
$`h_{s,i} = w_s \sum_{j \le l} q_j h_{s-1,i+j} + G_s \varphi_{s,i}` for $`i < d`. -/
theorem convGrid_h_succ {s : ℕ} (hs : s + 1 ≤ m) {i : ℕ} (hi : i < d) :
    (𝔊).h (s + 1) i = (convW m (s + 1) : ℂ) • psum (convL q) q (fun j => (𝔊).h s (i + j))
      + (convG Γ ϑ (s + 1) : ℂ) • (𝔊).φ (s + 1) i := by
  rw [(𝔊).h_recur (show s + 1 < (𝔊).rstar from Nat.succ_lt_succ hs) (convGrid_head_succ s) hi,
    psum_C_mul]
  rfl

/-- (4.1) `eq:taper-row`, gaps: $`h_{s,i} = \gamma \rho^i \varphi_{s,i}` for $`d \le i` (and
$`s \le m`). -/
theorem convGrid_h_gap {s : ℕ} (hs : s ≤ m) {i : ℕ} (hi : d ≤ i) :
    (𝔊).h s i = ((γ * rho τ d ^ i : ℝ) : ℂ) • (𝔊).φ s i := by
  rw [(𝔊).h_gap (show s < (𝔊).rstar from Nat.lt_succ_of_le hs) (by rw [convGrid_n]; exact hi)]
  rfl

/-- The rows beyond the grid vanish: $`h_{m+1,i} = 0`. -/
theorem convGrid_h_last (i : ℕ) : (𝔊).h (m + 1) i = 0 := (𝔊).h_of_le le_rfl i

end

end Subset
