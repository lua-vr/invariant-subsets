import Subset.SepGrid

/-!
# The separation step: one whole row

Proposition 3.1 (`prop:sep-step`) of `overleaf/subset.tex`, Step 3 of the proof: one whole row.

$`S^P` is computed on the coordinates by Lemma 2.1(b):
* copy heads: `Group.norm_Sc_J_sub_le`, and (3.2) (`eq:sep-copy`) `SepParams.sep_copy_M`,
  `sep_copy_P`: $`\|S^P J_\pm - c_\pm J_\pm t\| \le \kappa (3 + \kappa') u`;
* recursion heads: `Group.Sc_interior`, `Group.Sc_recEnd`, `Group.norm_Sc_recEnd_le`;
* gaps: `Group.Sc_gap`, `Group.Sc_last`;
* the operators $`Z = J_+ t J_+^* - J_- t J_-^*` (`sepZ`), $`Y` (`sepY`, `norm_sepY_le`:
  $`\|Y\| \le 1`) and $`X = S^P - \lambda Z - Y` (`sepX`); `SepParams.norm_sepX_le`:
  $`\|X\| \le C_2 u`;
* `SepParams.long_power`: $`\|S^P - \lambda Z\| \le 2` if $`C_2 u \le 1`, which is part (c).
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single norm_tab_le_of_orth)

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- The coefficients of $`Y` on the rows of a group: the coordinate $`\varphi_{r_0+j,i}` is mapped
by $`S^P` exactly to $`\varphi_{r_0+j+1,i}` (interior of a recursion head, or a gap followed by a
row of the same group), or to $`\zeta \varphi_{r_0+d,i}` (gap of the last row of the group,
$`i \ge d`); otherwise the coefficient is $`0`. -/
def sepYc (n : ℕ) (ζ : ℝ) (j i : ℕ) : ℝ :=
  if n ≤ j + i then (if j + 1 < n then 1 else if n ≤ i then ζ else 0)
  else if 0 < j ∧ j + i + 1 < n then 1 else 0

theorem abs_sepYc_le (n : ℕ) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (j i : ℕ) : |sepYc n ζ j i| ≤ 1 := by
  unfold sepYc
  split_ifs <;> simp [abs_of_nonneg, *]

namespace Grid.Group

variable {t : K →L[ℂ] K} {e : K} {G : Grid t e} {r0 : ℕ} {s : ℝ} {c : ℂ} {Γ γ : ℝ}

/-! ## $`S^c` on the recursion heads and the gaps of a group -/

/-- Step 3, recursion heads: $`S^P \varphi_{r_0+j,i} = \varphi_{r_0+j+1,i}` if $`j \ge 1` and
$`i + j + 1 < d`. -/
theorem Sc_interior (F : G.Group r0 s c Γ γ) (hG : G.Valid) {j l : ℕ} (hj : 0 < j)
    (hjl : j + l + 1 < d) : (G.S ^ G.c) (G.φ (r0 + j) l) = G.φ (r0 + j + 1) l := by
  have hΓ : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (F.Γ_pos hG hj (by omega)).ne'
  rw [G.Sc_φ_recur hG (by have := F.le; omega) (F.recr j hj (by omega)) (by omega : l < d - j),
    F.l_eq, psum_one_C_mul_X, F.h_step (by omega), add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hΓ, one_smul]

/-- Step 3, recursion heads: if $`j \ge 1` and $`i + j + 1 = d`, then
$`S^P \varphi_{r_0+j,i} = \Gamma^{-1} (h_{r_0+j+1,i} - c h_{r_0+j,i+1})`, and $`h_{r_0+j,i+1}` is a
gap vector. -/
theorem Sc_recEnd (F : G.Group r0 s c Γ γ) (hG : G.Valid) {j l : ℕ} (hj : 0 < j)
    (hjl : j + l + 1 = d) :
    (G.S ^ G.c) (G.φ (r0 + j) l) =
      (Γ : ℂ)⁻¹ • (G.h (r0 + j + 1) l -
        c • ((γ * G.ρ ^ (l + 1) : ℝ) : ℂ) • G.φ (r0 + j) (l + 1)) := by
  rw [G.Sc_φ_recur hG (by have := F.le; omega) (F.recr j hj (by omega)) (by omega : l < d - j),
    F.l_eq, psum_one_C_mul_X, F.h_gap (by omega) (by omega)]

/-- Step 3, recursion heads: if $`j \ge 1` and $`i + j + 1 = d`, then
$`\|S^P \varphi_{r_0+j,i}\| \le (2 (1 + \lambda) \gamma + \nu) / \Gamma`, where $`\nu` bounds
$`h_{r_0+d,0}` (the two gap vectors have norm at most $`2\gamma`). -/
theorem norm_Sc_recEnd_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ lam ν : ℝ}
    (hρ : G.ρ ^ d ≤ 1 + τ) (hτ : τ ≤ 1) (hc : ‖c‖ ≤ lam) (hν : ‖G.h (r0 + d) 0‖ ≤ ν)
    {j l : ℕ} (hj : 0 < j) (hjl : j + l + 1 = d) :
    ‖(G.S ^ G.c) (G.φ (r0 + j) l)‖ ≤ (2 * (1 + lam) * γ + ν) / Γ := by
  have hγ := F.γ_pos hG
  have hΓ0 := F.Γ_pos hG hj (by omega)
  have hlam : 0 ≤ lam := (norm_nonneg c).trans hc
  have hρ0 : 0 ≤ G.ρ := hG.ρ_pos.le
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hpow : ∀ n, n ≤ d → G.ρ ^ n ≤ 2 := fun n hn =>
    ((pow_le_pow_right₀ hG.ρ_ge hn).trans hρ).trans (by linarith)
  rw [F.Sc_recEnd hG hj hjl, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΓ0.le,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hΓ0.le
  have h3 : ‖G.h (r0 + j + 1) l‖ ≤ 2 * γ + ν := by
    rcases Nat.lt_or_ge (j + 1) d with h' | h'
    · have e1 : G.h (r0 + j + 1) l = _ := F.h_gap (j := j + 1) h' (by omega)
      rw [e1]
      refine (G.norm_real_smul_φ_le (mul_nonneg hγ.le (pow_nonneg hρ0 _)) _ _).trans ?_
      have := hpow l (by omega)
      nlinarith
    · have e1 : r0 + j + 1 = r0 + d := by omega
      have e' : l = 0 := by omega
      rw [e1, e']
      linarith
  have h4 : ‖c • ((γ * G.ρ ^ (l + 1) : ℝ) : ℂ) • G.φ (r0 + j) (l + 1)‖ ≤ lam * (2 * γ) := by
    rw [norm_smul]
    refine mul_le_mul hc ?_ (norm_nonneg _) hlam
    refine (G.norm_real_smul_φ_le (mul_nonneg hγ.le (pow_nonneg hρ0 _)) _ _).trans ?_
    have := hpow (l + 1) (by omega)
    nlinarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (2 * γ + ν) + lam * (2 * γ) := add_le_add h3 h4
    _ = 2 * (1 + lam) * γ + ν := by ring

/-- Step 3, gaps: $`S^P \varphi_{r_0+j,i} = \varphi_{r_0+j+1,i}` if the rows $`r_0 + j` and
$`r_0 + j + 1` belong to the same group and $`i + j \ge d`. -/
theorem Sc_gap (F : G.Group r0 s c Γ γ) (hG : G.Valid) {j l : ℕ} (hj : j + 1 < d)
    (hjl : d ≤ j + l) (hl : l < G.c) :
    (G.S ^ G.c) (G.φ (r0 + j) l) = G.φ (r0 + j + 1) l := by
  have hγ := F.γ_pos hG
  have hne : ((γ * G.ρ ^ l : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos hγ (pow_pos hG.ρ_pos l)).ne'
  have e1 : G.h (r0 + j + 1) l = _ := F.h_gap (j := j + 1) hj (by omega)
  rw [G.Sc_φ_gap hG (by have := F.le; omega) (by rw [F.n_eq (by omega)]; omega) hl,
    F.gam j (by omega), e1, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rfl

/-- Step 3, gaps: on the gap of the last row of a group,
$`S^P \varphi_{r_0+d-1,i} = (\gamma \rho^i)^{-1} h_{r_0+d,i}` ($`1 \le i < P`). -/
theorem Sc_last (F : G.Group r0 s c Γ γ) (hG : G.Valid) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < G.c) :
    (G.S ^ G.c) (G.φ (r0 + (d - 1)) i) = ((γ * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h (r0 + d) i := by
  have hd := hG.d_pos
  have e1 : r0 + (d - 1) + 1 = r0 + d := by omega
  rw [G.Sc_φ_gap hG (by have := F.le; omega) (by rw [F.n_eq (by omega)]; omega) hi,
    F.gam (d - 1) (by omega), e1]

/-- Step 3: on the coordinates of a group which do not belong to its copy head, $`S^P` agrees with
the coefficients {name}`sepYc` of $`Y` up to $`\theta` in the columns $`i < d`, and exactly in the
columns $`i \ge d`; here $`\theta \ge (2 (1 + \lambda) \gamma + \nu) / \Gamma` and the junction with
the row after the group (hypothesis `hJ`) is treated separately. -/
theorem dev_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ lam θ ν ζ : ℝ}
    (hρ : G.ρ ^ d ≤ 1 + τ) (hτ : τ ≤ 1) (hθ : 0 ≤ θ) (hc : ‖c‖ ≤ lam)
    (hν : ‖G.h (r0 + d) 0‖ ≤ ν) (h2 : 2 * (1 + lam) * γ + ν ≤ θ * Γ)
    (hJ : ∀ i, 1 ≤ i → i < G.c →
      ‖(G.S ^ G.c) (G.φ (r0 + (d - 1)) i) -
        (((if d ≤ i then ζ else 0 : ℝ) : ℂ)) • G.φ (r0 + d) i‖ ≤ if i < d then θ else 0)
    {j i : ℕ} (hj : j < d) (hi : i < G.c) (hji : 0 < j ∨ d ≤ i) :
    ‖(G.S ^ G.c) (G.φ (r0 + j) i) - ((sepYc d ζ j i : ℝ) : ℂ) • G.φ (r0 + j + 1) i‖ ≤
      if i < d then θ else 0 := by
  have hzero : (0 : ℝ) ≤ if i < d then θ else 0 := by split_ifs <;> [exact hθ; exact le_rfl]
  rcases Nat.lt_or_ge (j + i) d with hji' | hji'
  · -- recursion head positions
    have hj0 : 0 < j := by omega
    rcases Nat.lt_or_ge (j + i + 1) d with h | h
    · have hg : sepYc d ζ j i = 1 := by
        rw [sepYc, ite_eq_right (by omega), ite_eq_left ⟨hj0, h⟩]
      rw [hg, F.Sc_interior hG hj0 h, Complex.ofReal_one, one_smul, sub_self, norm_zero]
      exact hzero
    · have hg : sepYc d ζ j i = 0 := by
        rw [sepYc, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hΓ0 := F.Γ_pos hG hj0 hj
      rw [hg, Complex.ofReal_zero, zero_smul, sub_zero, ite_eq_left (by omega)]
      refine (F.norm_Sc_recEnd_le hG hρ hτ hc hν hj0 (by omega)).trans ?_
      rwa [div_le_iff₀ hΓ0]
  · -- gap positions
    rcases Nat.lt_or_ge (j + 1) d with h | h
    · have hg : sepYc d ζ j i = 1 := by rw [sepYc, ite_eq_left hji', ite_eq_left h]
      rw [hg, F.Sc_gap hG h hji' hi, Complex.ofReal_one, one_smul, sub_self, norm_zero]
      exact hzero
    · have hj' : j = d - 1 := by omega
      subst hj'
      have hg : sepYc d ζ (d - 1) i = if d ≤ i then ζ else 0 := by
        rw [sepYc, ite_eq_left hji', ite_eq_right (by omega)]
      have e1 : r0 + (d - 1) + 1 = r0 + d := by omega
      rw [hg, e1]
      exact hJ i (by omega) hi

/-! ## $`S^c` on the copy head of a group -/

/-- Step 3, copy heads: $`S^P J t^i e = s^{-1} h_{r_0+1,i}` differs from $`c J t^{i+1} e` by
$`(\Gamma/s) \varphi_{r_0+1,i}` if $`i < d - 1`; for $`i = d - 1` the target vanishes and
$`h_{r_0+1,d-1}` is a gap vector of norm at most $`(1 + \tau) \gamma` if $`d \ge 2`, and the vector
$`h_{r_0+d,0}` if $`d = 1`. -/
theorem norm_Sc_J_sub_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ : ℝ} (hρ : G.ρ ^ d ≤ 1 + τ)
    (hΓ : 0 ≤ Γ) {l : ℕ} (hl : l < d) :
    ‖(G.S ^ G.c) (G.J r0 ((t ^ l) e)) - c • G.J r0 ((t ^ (l + 1)) e)‖ ≤
      (Γ + (1 + τ) * γ + ‖G.h (r0 + d) 0‖) / s := by
  have hs := F.s_pos hG
  have hγ := F.γ_pos hG
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hρ0 : 0 ≤ G.ρ := hG.ρ_pos.le
  have hτ : 0 ≤ 1 + τ := (pow_nonneg hρ0 d).trans hρ
  have hn := norm_nonneg (G.h (r0 + d) 0)
  have hr0 : r0 < G.rstar := by have := F.le; have := hG.d_pos; omega
  rw [G.Sc_J_pow hG hr0 F.base hl, le_div_iff₀ hs]
  rcases Nat.lt_or_ge (l + 1) d with h | h
  · have e1 : G.h (r0 + 1) l = _ := F.h_step (j := 0) (by omega)
    rw [e1, Nat.add_zero, F.h_base hG h, smul_add, smul_comm c (s : ℂ), smul_smul _ (s : ℂ),
      inv_mul_cancel₀ hsne, one_smul, add_sub_cancel_left, norm_smul, norm_smul, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hΓ,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    have := mul_le_of_le_one_right hΓ (G.norm_φ_le (r0 + 1) l)
    nlinarith
  · have e1 : l + 1 = d := by omega
    rw [e1, hG.block.pow_finrank, zero_apply, map_zero, smul_zero, sub_zero,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · rw [F.h_gap h1 (by omega)]
      refine (G.norm_real_smul_φ_le (mul_nonneg hγ.le (pow_nonneg hρ0 _)) _ _).trans ?_
      have : G.ρ ^ l ≤ 1 + τ := (pow_le_pow_right₀ hG.ρ_ge hl.le).trans hρ
      nlinarith
    · have hd1 : d = 1 := by omega
      have hl0 : l = 0 := by omega
      subst hl0
      have e' : r0 + d = r0 + 1 := by omega
      rw [e']
      nlinarith

/-- Step 3, copy heads:
$`\|S^P J - c J t\| \le \kappa (\Gamma + (1 + \tau) \gamma + \|h_{r_0+d,0}\|) / s`. -/
theorem norm_Sc_comp_J_sub_le (F : G.Group r0 s c Γ γ) (hG : G.Valid) {τ : ℝ}
    (hρ : G.ρ ^ d ≤ 1 + τ) (hΓ : 0 ≤ Γ) :
    ‖(G.S ^ G.c) ∘L G.J r0 - c • (G.J r0 ∘L t)‖ ≤
      κ t e * ((Γ + (1 + τ) * γ + ‖G.h (r0 + d) 0‖) / s) := by
  refine hG.block.norm_le_κ_mul _ _ fun i hi => ?_
  have h := F.norm_Sc_J_sub_le hG hρ hΓ hi
  rw [pow_succ'] at h
  exact h

end Grid.Group

/-! ## The operators $`Z`, $`Y`, $`X` of Step 3 -/

variable {t : K →L[ℂ] K} {e : K} {τ lam u : ℝ} {P : ℕ}

/-- $`Z = J_+ t J_+^* - J_- t J_-^*` (Step 3). -/
def sepZ (t : K →L[ℂ] K) (e : K) (τ lam u : ℝ) (P : ℕ) :
    (sepGrid t e τ lam u P).E →L[ℂ] (sepGrid t e τ lam u P).E :=
  (sepGrid t e τ lam u P).J d ∘L t ∘L (sepGrid t e τ lam u P).Ja d -
    (sepGrid t e τ lam u P).J 0 ∘L t ∘L (sepGrid t e τ lam u P).Ja 0

/-- The coefficient of $`Y` at the coordinate $`(r, i)`: $`1` where
$`S^P \varphi_{r,i} = \varphi_{r+1,i}`, $`u^3` where $`S^P \varphi_{d-1,i} = u^3 \varphi_{d,i}`, and
$`0` otherwise. -/
def sepYcoef (n : ℕ) (u : ℝ) (r i : ℕ) : ℝ :=
  if r < n then sepYc n (u ^ 3) r i else sepYc n 0 (r - n) i

/-- The operator $`Y` of Step 3: it maps $`\varphi_{r,i}` to $`\varphi_{r+1,i}`, or to
$`u^3 \varphi_{d,i}`, in the cases where $`S^P \varphi_{r,i}` is such a vector, and all other
coordinates to $`0`. -/
def sepY (t : K →L[ℂ] K) (e : K) (τ lam u : ℝ) (P : ℕ) :
    (sepGrid t e τ lam u P).E →L[ℂ] (sepGrid t e τ lam u P).E :=
  tab fun p : Fin (sepGrid t e τ lam u P).rstar × Fin (sepGrid t e τ lam u P).c =>
    ((sepYcoef d u p.1 p.2 : ℝ) : ℂ) • (sepGrid t e τ lam u P).φ ((p.1 : ℕ) + 1) p.2

/-- The operator $`X = S^P - \lambda Z - Y` of Step 3. -/
def sepX (t : K →L[ℂ] K) (e : K) (τ lam u : ℝ) (P : ℕ) :
    (sepGrid t e τ lam u P).E →L[ℂ] (sepGrid t e τ lam u P).E :=
  (sepGrid t e τ lam u P).S ^ P - (lam : ℂ) • sepZ t e τ lam u P - sepY t e τ lam u P

/-- $`C_2 = 2 \kappa (3 + \kappa') + 2 d^2 [2 (1 + \lambda) + \kappa']` (Step 3). -/
def sepC₂ (t : K →L[ℂ] K) (e : K) (lam : ℝ) : ℝ :=
  2 * (κ t e * (3 + κ' t e)) + 2 * (d : ℝ) ^ 2 * (2 * (1 + lam) + κ' t e)

theorem abs_sepYcoef_le (n : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (r i : ℕ) :
    |sepYcoef n u r i| ≤ 1 := by
  unfold sepYcoef
  split_ifs
  · exact abs_sepYc_le n (by positivity) (pow_le_one₀ h0 h1) _ _
  · exact abs_sepYc_le n le_rfl zero_le_one _ _

theorem sepY_φ {r i : ℕ} (hr : r < 2 * d) (hi : i < P) :
    sepY t e τ lam u P ((sepGrid t e τ lam u P).φ r i) =
      ((sepYcoef d u r i : ℝ) : ℂ) • (sepGrid t e τ lam u P).φ (r + 1) i := by
  rw [(sepGrid t e τ lam u P).φ_of_lt hr hi, sepY, tab_single]

/-- Step 3: the non-zero columns of $`Y` are multiples, of modulus at most one, of distinct
coordinate vectors, so $`\|Y\| \le 1`. -/
theorem norm_sepY_le (h0 : 0 ≤ u) (h1 : u ≤ 1) : ‖sepY t e τ lam u P‖ ≤ 1 := by
  refine norm_tab_le_of_orth _ 1 zero_le_one (fun p => ?_) (fun p p' hpp => ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (abs_sepYcoef_le _ h0 h1 _ _) (Grid.norm_φ_le _ _ _) (norm_nonneg _)
      zero_le_one).trans (by norm_num)
  · rw [inner_smul_left, inner_smul_right, Grid.inner_φ_φ, ite_eq_right, mul_zero, mul_zero]
    rintro ⟨h1, h2, -⟩
    exact hpp (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))

namespace SepParams

/-- (3.2) `eq:sep-copy` for the first group: $`\|S^P J_- - c_- J_- t\| \le \kappa (3 + \kappa') u`,
$`c_- = -\lambda`. -/
theorem sep_copy_M (h : SepParams t e τ lam u P) :
    ‖((sepGrid t e τ lam u P).S ^ P) ∘L (sepGrid t e τ lam u P).J 0 -
      (-(lam : ℂ)) • ((sepGrid t e τ lam u P).J 0 ∘L t)‖ ≤ κ t e * (3 + κ' t e) * u := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  have hτ := h.τ_le
  have hτ0 := h.τ_pos
  have h1 := h.groupM.norm_Sc_comp_J_sub_le h.valid h.ρ_pow.le hu.le
  rw [Nat.zero_add, div_one] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ κ_nonneg
  have h2 := h.norm_h_d_le
  have h3 : u ^ 2 ≤ u := by nlinarith
  have h4 : u ^ 3 ≤ u := by nlinarith
  have h5 : u ^ 3 * κ' t e ≤ u * κ' t e := mul_le_mul_of_nonneg_right h4 hκ'
  nlinarith

/-- (3.2) `eq:sep-copy` for the second group: $`\|S^P J_+ - c_+ J_+ t\| \le \kappa (3 + \kappa') u`,
$`c_+ = \lambda`. -/
theorem sep_copy_P (h : SepParams t e τ lam u P) :
    ‖((sepGrid t e τ lam u P).S ^ P) ∘L (sepGrid t e τ lam u P).J d -
      (lam : ℂ) • ((sepGrid t e τ lam u P).J d ∘L t)‖ ≤ κ t e * (3 + κ' t e) * u := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  have hτ := h.τ_le
  have hτ0 := h.τ_pos
  have h1 := h.groupP.norm_Sc_comp_J_sub_le h.valid h.ρ_pow.le (by positivity)
  rw [SepParams.h_2d, norm_zero, add_zero] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ κ_nonneg
  have e1 : (u ^ 4 + (1 + τ) * u ^ 5) / u ^ 3 = u + (1 + τ) * u ^ 2 := by field_simp
  rw [e1]
  have h3 : u ^ 2 ≤ u := by nlinarith
  nlinarith

/-- Step 3, the junction of the two groups: on the gap of row $`d - 1`, $`S^P \varphi_{d-1,i}` is
$`u^3 \varphi_{d,i}` if $`i \ge d`, and $`u \rho^{-i} J_+ t^i e`, of norm at most $`\kappa' u`, if
$`1 \le i < d`. -/
theorem junction_M (h : SepParams t e τ lam u P) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P) :
    ‖((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).φ (0 + (d - 1)) i) -
      (((if d ≤ i then u ^ 3 else 0 : ℝ) : ℂ)) • (sepGrid t e τ lam u P).φ (0 + d) i‖ ≤
        if i < d then κ' t e * u else 0 := by
  have hu := h.u_pos
  have hG := h.valid
  have hρ1 : 1 ≤ rho τ d := (one_lt_rho h.τ_pos h.d_pos).le
  have hpow : 0 < rho τ d ^ i := pow_pos (zero_lt_one.trans_le hρ1) _
  have hpos : 0 < u ^ 2 * rho τ d ^ i := mul_pos (by positivity) hpow
  have key : ((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).φ (0 + (d - 1)) i) = _ :=
    h.groupM.Sc_last hG hi1 hi
  rw [key, Nat.zero_add]
  rcases Nat.lt_or_ge i d with hid | hid
  · rw [ite_eq_left hid, ite_eq_right (by omega), Complex.ofReal_zero, zero_smul, sub_zero,
      h.groupP.h_base hG hid, norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ u ^ 2 * (sepGrid t e τ lam u P).ρ ^ i from hpos.le),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 3)]
    show (u ^ 2 * rho τ d ^ i)⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ hpos]
    have h2 : ‖(sepGrid t e τ lam u P).J d ((t ^ i) e)‖ ≤ κ' t e :=
      (Grid.norm_J_le _ d _).trans (h.block.norm_pow_e_le i)
    have h3 : u ^ 3 * ‖(sepGrid t e τ lam u P).J d ((t ^ i) e)‖ ≤ u ^ 3 * κ' t e :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : u ^ 2 * 1 * (κ' t e * u) ≤ u ^ 2 * rho τ d ^ i * (κ' t e * u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hρ1) (by positivity))
        (mul_nonneg κ'_nonneg hu.le)
    nlinarith
  · have e1 : (sepGrid t e τ lam u P).h d i = _ := h.groupP.h_gap (j := 0) h.d_pos (by omega)
    have hc' : (u ^ 2 * rho τ d ^ i)⁻¹ * (u ^ 5 * rho τ d ^ i) = u ^ 3 := by
      have := hpow.ne'
      field_simp
    rw [ite_eq_left hid, ite_eq_right (by omega), e1, smul_smul, Nat.add_zero]
    show ‖(((u ^ 2 * rho τ d ^ i : ℝ) : ℂ)⁻¹ * ((u ^ 5 * rho τ d ^ i : ℝ) : ℂ)) • _ - _‖ ≤ 0
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hc', sub_self, norm_zero]

/-- Step 3, the last row: on the gap of row $`2d - 1`, $`S^P \varphi_{2d-1,i} = 0`. -/
theorem junction_P (h : SepParams t e τ lam u P) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < P) :
    ‖((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).φ (d + (d - 1)) i) -
      (((if d ≤ i then 0 else 0 : ℝ) : ℂ)) • (sepGrid t e τ lam u P).φ (d + d) i‖ ≤
        if i < d then (2 * (1 + lam) + κ' t e) * u else 0 := by
  have key : ((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).φ (d + (d - 1)) i) = _ :=
    h.groupP.Sc_last h.valid hi1 hi
  rw [key, SepParams.h_2d, smul_zero, ite_self, Complex.ofReal_zero, zero_smul, sub_self,
    norm_zero]
  have hu := h.u_pos
  have hl := h.lam_ge
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  split_ifs
  · positivity
  · exact le_rfl

/-- Step 3: on every coordinate $`\varphi_{r,i}` which is not a coordinate of a copy head,
$`S^P - Y` (and hence $`X`) has norm at most $`[2 (1 + \lambda) + \kappa'] u` if $`i < d`, and
vanishes if $`i \ge d`. -/
theorem dev_le (h : SepParams t e τ lam u P) {r i : ℕ} (hr : r < 2 * d) (hi : i < P)
    (hri : (r ≠ 0 ∧ r ≠ d) ∨ d ≤ i) :
    ‖((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).φ r i) -
      ((sepYcoef d u r i : ℝ) : ℂ) • (sepGrid t e τ lam u P).φ (r + 1) i‖ ≤
        if i < d then (2 * (1 + lam) + κ' t e) * u else 0 := by
  have hu := h.u_pos
  have hu1 := h.u_lt
  have hl := h.lam_ge
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  have hG := h.valid
  have hθ : 0 ≤ (2 * (1 + lam) + κ' t e) * u := by positivity
  have h3 : u ^ 2 ≤ u := by nlinarith
  rcases Nat.lt_or_ge r d with hrd | hrd
  · have hν : ‖(sepGrid t e τ lam u P).h (0 + d) 0‖ ≤ u ^ 3 * κ' t e := by
      rw [Nat.zero_add]
      exact h.norm_h_d_le
    have h2 : 2 * (1 + lam) * u ^ 2 + u ^ 3 * κ' t e ≤ (2 * (1 + lam) + κ' t e) * u * u := by
      have : u ^ 3 * κ' t e ≤ u ^ 2 * κ' t e :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.le hu1.le (by norm_num)) hκ'
      nlinarith
    have hJ : ∀ i, 1 ≤ i → i < (sepGrid t e τ lam u P).c →
        ‖((sepGrid t e τ lam u P).S ^ (sepGrid t e τ lam u P).c)
            ((sepGrid t e τ lam u P).φ (0 + (d - 1)) i) -
          (((if d ≤ i then u ^ 3 else 0 : ℝ) : ℂ)) • (sepGrid t e τ lam u P).φ (0 + d) i‖ ≤
            if i < d then (2 * (1 + lam) + κ' t e) * u else 0 := by
      intro i hi1 hi
      refine (h.junction_M hi1 hi).trans ?_
      split_ifs
      · nlinarith
      · exact le_rfl
    have key := h.groupM.dev_le hG h.ρ_pow.le h.τ_le hθ h.norm_cM hν h2 hJ hrd
      (show i < (sepGrid t e τ lam u P).c from hi) (by omega)
    simp only [Nat.zero_add] at key
    rw [sepYcoef, ite_eq_left hrd]
    exact key
  · have hν : ‖(sepGrid t e τ lam u P).h (d + d) 0‖ ≤ 0 := by rw [SepParams.h_2d, norm_zero]
    have h2 : 2 * (1 + lam) * u ^ 5 + 0 ≤ (2 * (1 + lam) + κ' t e) * u * u ^ 4 := by
      have : 0 ≤ κ' t e * u ^ 5 := by positivity
      nlinarith
    have key := h.groupP.dev_le hG h.ρ_pow.le h.τ_le hθ h.norm_cP hν h2
      (fun i hi1 hi => h.junction_P hi1 hi) (j := r - d) (by omega)
      (show i < (sepGrid t e τ lam u P).c from hi) (by omega)
    rw [show d + (r - d) = r by omega] at key
    rw [sepYcoef, ite_eq_right (by omega)]
    exact key

theorem sum_fin_ite_lt (m n : ℕ) (hn : n ≤ m) (b : ℝ) :
    ∑ i : Fin m, (if (i : ℕ) < n then b else 0) = n * b := by
  have h1 : (Finset.range m).filter (· < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then b else 0) m, ← Finset.sum_filter, h1,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem d_le_c (h : SepParams t e τ lam u P) : d ≤ (sepGrid t e τ lam u P).c := by
  have := h.P_ge
  show d ≤ P
  omega

theorem zero_lt_rstar (h : SepParams t e τ lam u P) : 0 < (sepGrid t e τ lam u P).rstar := by
  have := h.d_pos
  show 0 < 2 * d
  omega

theorem d_lt_rstar (h : SepParams t e τ lam u P) : d < (sepGrid t e τ lam u P).rstar := by
  have := h.d_pos
  show d < 2 * d
  omega

theorem sepX_apply (x : (sepGrid t e τ lam u P).E) :
    sepX t e τ lam u P x = ((sepGrid t e τ lam u P).S ^ P) x -
      (lam : ℂ) • ((sepGrid t e τ lam u P).J d (t ((sepGrid t e τ lam u P).Ja d x)) -
        (sepGrid t e τ lam u P).J 0 (t ((sepGrid t e τ lam u P).Ja 0 x))) -
      sepY t e τ lam u P x := rfl

/-- $`Y` vanishes on the copy heads. -/
theorem sepY_J (h : SepParams t e τ lam u P) {r : ℕ} (hr : r = 0 ∨ r = d) (v : K) :
    sepY t e τ lam u P ((sepGrid t e τ lam u P).J r v) = 0 := by
  have hd := h.d_pos
  rw [Grid.J_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := i.2
  have hc : sepYcoef d u r i = 0 := by
    rcases hr with rfl | rfl
    · rw [sepYcoef, ite_eq_left hd, sepYc, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [sepYcoef, ite_eq_right (lt_irrefl _), Nat.sub_self, sepYc, ite_eq_right (by omega),
        ite_eq_right (by omega)]
  rw [map_smul, sepY_φ (by rcases hr with rfl | rfl <;> omega) (by have := h.P_ge; omega), hc,
    Complex.ofReal_zero, zero_smul, smul_zero]

/-- Step 3: the restriction of $`X` to $`J_-K` is $`S^P J_- - c_- J_- t`. -/
theorem sepX_comp_J_M (h : SepParams t e τ lam u P) :
    sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J 0 =
      ((sepGrid t e τ lam u P).S ^ P) ∘L (sepGrid t e τ lam u P).J 0 -
        (-(lam : ℂ)) • ((sepGrid t e τ lam u P).J 0 ∘L t) := by
  ext1 v
  have hd := h.d_pos
  show sepX t e τ lam u P ((sepGrid t e τ lam u P).J 0 v) =
    ((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).J 0 v) -
      (-(lam : ℂ)) • (sepGrid t e τ lam u P).J 0 (t v)
  rw [sepX_apply, h.sepY_J (Or.inl rfl), Grid.Ja_J _ h.zero_lt_rstar h.d_le_c,
    Grid.Ja_J_of_ne _ (by omega : d ≠ 0), map_zero, map_zero, zero_sub, sub_zero, smul_neg,
    neg_smul]

/-- Step 3: the restriction of $`X` to $`J_+K` is $`S^P J_+ - c_+ J_+ t`. -/
theorem sepX_comp_J_P (h : SepParams t e τ lam u P) :
    sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J d =
      ((sepGrid t e τ lam u P).S ^ P) ∘L (sepGrid t e τ lam u P).J d -
        (lam : ℂ) • ((sepGrid t e τ lam u P).J d ∘L t) := by
  ext1 v
  have hd := h.d_pos
  show sepX t e τ lam u P ((sepGrid t e τ lam u P).J d v) =
    ((sepGrid t e τ lam u P).S ^ P) ((sepGrid t e τ lam u P).J d v) -
      (lam : ℂ) • (sepGrid t e τ lam u P).J d (t v)
  rw [sepX_apply, h.sepY_J (Or.inr rfl), Grid.Ja_J _ h.d_lt_rstar h.d_le_c,
    Grid.Ja_J_of_ne _ (by omega : 0 ≠ d), map_zero, map_zero, sub_zero, sub_zero]

/-- Step 3: $`X` vanishes on the coordinates $`\varphi_{r,i}` with $`i \ge d`, and maps each
coordinate with $`i < d` outside the copy heads to a vector of norm at most
$`[2 (1 + \lambda) + \kappa'] u`. -/
theorem norm_sepX_φ_le (h : SepParams t e τ lam u P) {r i : ℕ} (hr : r < 2 * d) (hi : i < P)
    (hri : (r ≠ 0 ∧ r ≠ d) ∨ d ≤ i) :
    ‖sepX t e τ lam u P ((sepGrid t e τ lam u P).φ r i)‖ ≤
      if i < d then (2 * (1 + lam) + κ' t e) * u else 0 := by
  rw [sepX_apply, Grid.Ja_φ_eq_zero _ (by omega : d ≠ r ∨ d ≤ i),
    Grid.Ja_φ_eq_zero _ (by omega : 0 ≠ r ∨ d ≤ i), map_zero, map_zero, map_zero, sub_self,
    smul_zero, sub_zero, sepY_φ hr hi]
  exact h.dev_le hr hi hri

/-- Step 3: $`\|X\| \le C_2 u`,
$`C_2 = 2 \kappa (3 + \kappa') + 2 d^2 [2 (1 + \lambda) + \kappa']`. -/
theorem norm_sepX_le (h : SepParams t e τ lam u P) :
    ‖sepX t e τ lam u P‖ ≤ sepC₂ t e lam * u := by
  have hu := h.u_pos
  have hl := h.lam_ge
  have hd := h.d_pos
  have hκ : 0 ≤ κ t e := κ_nonneg
  have hκ' : 0 ≤ κ' t e := κ'_nonneg
  have hC : 0 ≤ sepC₂ t e lam * u := by unfold sepC₂; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  set y : (sepGrid t e τ lam u P).E := x - (sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x)
    - (sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x) with hy
  have hy0 : (sepGrid t e τ lam u P).Ja 0 y = 0 := by
    rw [hy, map_sub, map_sub, Grid.Ja_J _ h.zero_lt_rstar h.d_le_c,
      Grid.Ja_J_of_ne _ (by omega : 0 ≠ d), sub_self, sub_zero]
  have hyd : (sepGrid t e τ lam u P).Ja d y = 0 := by
    rw [hy, map_sub, map_sub, Grid.Ja_J _ h.d_lt_rstar h.d_le_c,
      Grid.Ja_J_of_ne _ (by omega : d ≠ 0), sub_zero, sub_self]
  have hx : x = ((sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x) +
      (sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x)) + y := by
    rw [hy]; abel
  have hyn : ‖y‖ ≤ ‖x‖ := by
    have h0 : ⟪(sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x) +
        (sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x), y⟫_ℂ = 0 := by
      rw [inner_add_left, Grid.inner_J_left, Grid.inner_J_left, hy0, hyd, inner_zero_right,
        inner_zero_right, add_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [← hx] at h1
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [norm_nonneg y, norm_nonneg x,
      mul_self_nonneg ‖(sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x) +
        (sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x)‖]
  have hM : ‖sepX t e τ lam u P ((sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x))‖ ≤
      κ t e * (3 + κ' t e) * u * ‖x‖ := by
    have h1 : ‖sepX t e τ lam u P ((sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x))‖ ≤
        ‖sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J 0‖ * ‖(sepGrid t e τ lam u P).Ja 0 x‖ :=
      (sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J 0).le_opNorm _
    have h2 : ‖sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J 0‖ ≤ κ t e * (3 + κ' t e) * u := by
      rw [h.sepX_comp_J_M]
      exact h.sep_copy_M
    have hnn : 0 ≤ κ t e * (3 + κ' t e) * u := by positivity
    exact h1.trans (mul_le_mul h2 (Grid.norm_Ja_le _ 0 x) (norm_nonneg _) hnn)
  have hP : ‖sepX t e τ lam u P ((sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x))‖ ≤
      κ t e * (3 + κ' t e) * u * ‖x‖ := by
    have h1 : ‖sepX t e τ lam u P ((sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x))‖ ≤
        ‖sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J d‖ * ‖(sepGrid t e τ lam u P).Ja d x‖ :=
      (sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J d).le_opNorm _
    have h2 : ‖sepX t e τ lam u P ∘L (sepGrid t e τ lam u P).J d‖ ≤ κ t e * (3 + κ' t e) * u := by
      rw [h.sepX_comp_J_P]
      exact h.sep_copy_P
    have hnn : 0 ≤ κ t e * (3 + κ' t e) * u := by positivity
    exact h1.trans (mul_le_mul h2 (Grid.norm_Ja_le _ d x) (norm_nonneg _) hnn)
  have hcop : ∀ r ∈ (sepGrid t e τ lam u P).copies, (sepGrid t e τ lam u P).Ja r y = 0 := by
    intro r hr
    rw [h.copies_eq, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hy0
    · exact hyd
  have hY : ‖sepX t e τ lam u P y‖ ≤
      2 * (d : ℝ) ^ 2 * (2 * (1 + lam) + κ' t e) * u * ‖x‖ := by
    have h1 : sepX t e τ lam u P y = ∑ p, y p • sepX t e τ lam u P (EuclideanSpace.single p 1) := by
      conv_lhs => rw [eq_tab (sepX t e τ lam u P), tab_apply]
    rw [h1]
    have h2 : ∀ p : Fin (sepGrid t e τ lam u P).rstar × Fin (sepGrid t e τ lam u P).c,
        ‖y p • sepX t e τ lam u P (EuclideanSpace.single p 1)‖ ≤
          if (p.2 : ℕ) < d then ‖x‖ * ((2 * (1 + lam) + κ' t e) * u) else 0 := by
      intro p
      have hφ : (sepGrid t e τ lam u P).φ p.1 p.2 = EuclideanSpace.single p 1 :=
        (sepGrid t e τ lam u P).φ_of_lt p.1.2 p.2.2
      rw [norm_smul, ← hφ]
      by_cases hc : ((p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = d) ∧ (p.2 : ℕ) < d
      · have hk : ∃ s, (sepGrid t e τ lam u P).head (p.1 : ℕ) = .copy s := by
          rcases hc.1 with h0 | h0
          · exact ⟨_, by rw [h0]; exact h.groupM.base⟩
          · exact ⟨_, by rw [h0]; exact h.groupP.base⟩
        obtain ⟨s, hk⟩ := hk
        have hz : y p = 0 := (sepGrid t e τ lam u P).coord_eq_zero_of_Ja hcop hk hc.2
        rw [hz, norm_zero, zero_mul, ite_eq_left hc.2]
        positivity
      · have h3 := h.norm_sepX_φ_le (r := p.1) (i := p.2) p.1.2 p.2.2 (by omega)
        have h4 : ‖y p‖ ≤ ‖x‖ := (PiLp.norm_apply_le y p).trans hyn
        split_ifs at h3 ⊢ with h5
        · exact mul_le_mul h4 h3 (norm_nonneg _) (norm_nonneg _)
        · rw [norm_le_zero_iff.1 h3, norm_zero, mul_zero]
    have h4 : ∀ r : Fin (sepGrid t e τ lam u P).rstar, ∑ i : Fin (sepGrid t e τ lam u P).c,
        (if (i : ℕ) < d then ‖x‖ * ((2 * (1 + lam) + κ' t e) * u) else 0) =
        d * (‖x‖ * ((2 * (1 + lam) + κ' t e) * u)) := fun _ =>
      sum_fin_ite_lt P d (by have := h.P_ge; omega) _
    have h3 : ∑ p : Fin (sepGrid t e τ lam u P).rstar × Fin (sepGrid t e τ lam u P).c,
        (if (p.2 : ℕ) < d then ‖x‖ * ((2 * (1 + lam) + κ' t e) * u) else 0) =
        2 * (d : ℝ) ^ 2 * (2 * (1 + lam) + κ' t e) * u * ‖x‖ := by
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun r _ => h4 r), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      show ((2 * d : ℕ) : ℝ) * _ = _
      push_cast
      ring
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => h2 p).trans h3.le)
  have hsplit : sepX t e τ lam u P x =
      sepX t e τ lam u P ((sepGrid t e τ lam u P).J 0 ((sepGrid t e τ lam u P).Ja 0 x)) +
      sepX t e τ lam u P ((sepGrid t e τ lam u P).J d ((sepGrid t e τ lam u P).Ja d x)) +
      sepX t e τ lam u P y := by
    conv_lhs => rw [hx]
    rw [map_add, map_add]
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hM hP)) hY).trans
    (le_of_eq ?_))
  unfold sepC₂
  ring

/-- Proposition 3.1(c) (Step 3): if $`C_2 u \le 1`, then
$`\|S^P - \lambda Z\| \le \|Y\| + \|X\| \le 2`. -/
theorem long_power (h : SepParams t e τ lam u P) (hu : sepC₂ t e lam * u ≤ 1) :
    ‖(sepGrid t e τ lam u P).S ^ P - (lam : ℂ) • sepZ t e τ lam u P‖ ≤ 2 := by
  have e1 : (sepGrid t e τ lam u P).S ^ P - (lam : ℂ) • sepZ t e τ lam u P =
      sepY t e τ lam u P + sepX t e τ lam u P := by
    rw [sepX]; abel
  rw [e1]
  have h1 := norm_sepY_le (t := t) (e := e) (τ := τ) (lam := lam) (P := P) h.u_pos.le h.u_lt.le
  have h2 := h.norm_sepX_le
  exact (norm_add_le _ _).trans (by linarith)

end SepParams

end

end Subset
