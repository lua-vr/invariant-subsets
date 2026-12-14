import Subset.StepSpec
import Hyp.StepAux

/-!
# The separation step: splitting

Proposition 3.1 (`prop:sep-step`) of `overleaf/subset.tex`, Step 4 of the proof: splitting.

The step uses only parts (b) and (c) of the proposition, so it is formalized for abstract data
`Sep.SplitHyp`: isometries $`J_-, J_+ : K \to E` with orthogonal ranges, operators $`S`, $`D` on
$`E` and an integer $`P \ge 1` such that $`D J_\pm = J_\pm t`, $`\|S - D\| \le \eta`, (2.10)
`eq:low-norm`, (2.11) `eq:low-inter` and $`\|S^P - \lambda Z\| \le 2` hold, where
$`Z = J_+ t J_+^* - J_- t J_-^*`, and a number $`B \ge 1 + \tau` with $`\|t^k\| \le B` for all $`k`.
The paper takes $`B = \max\{1 + \tau, \max_{k<d} \|t^k\|\}` (`lowB`); since $`t^d = 0`, the bound
$`\|t^k\| \le B` then holds for every $`k`, so the case distinction $`d \le 2` / $`d \ge 3` of the
paper is not needed.

With $`\varpi = (3 B + 2)/\lambda + \eta B/2` ($`\omega`), $`W = S^P/\lambda`,
$`D_\pm = J_\pm t^2 J_\pm^*`:
* `Sep.Z_mul_Z`, `Sep.D_mul_Z`: $`Z^2 = D_+ + D_-`, $`D Z = D_+ - D_-`;
* `Sep.norm_Z_le`, `Sep.SplitHyp.norm_SD_Z_le`, `norm_W_sub_Z_le`, `norm_S_le`;
* `Sep.SplitHyp.norm_W_sq_sub_le`, `norm_S_W_sub_le`: the two displayed estimates;
* `Sep.SplitHyp.norm_Wp_sub_le`, `norm_Wm_sub_le`: $`\|W_\pm - D_\pm\| \le \omega`;
  `Sep.aeval_wpoly`, `Sep.l1_wpoly_le`: $`W_\pm` are the values at $`S` of polynomials divisible by
  $`z^2` with $`|\cdot|_1 \le 1/\lambda`;
* `Sep.SplitHyp.norm_side_le`:
  $`\|\tilde{p}(S) W_\pm - J_\pm p(t) J_\pm^*\| \le \theta [(B + 1) \varpi + \eta B]`;
* `Sep.SplitHyp.split`: part (d).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (l1_smul l1_add_le l1_X_pow l1_mul_le ptrunc natDegree_ptrunc_lt l1_ptrunc_le
  X_pow_dvd_ptrunc aeval_ptrunc norm_aeval_le_of_pow_le)

namespace Sep

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- $`B_0 = \max\{2, \max_{0 \le k < d} \|t^k\|\}`. Step 4 holds for every $`B \ge 1 + \tau` with
$`\|t^k\| \le B` for all $`k`; the record {name}`SepOut` uses $`B_0`, and Proposition 3.1 in the
form of the paper (`separation`) uses the paper's $`B = \max\{1 + \tau, \max_{k<d} \|t^k\|\}`
(`lowB`). -/
def B₀ (t : K →L[ℂ] K) : ℝ := max 2 (maxPowNorm t (finrank ℂ K))

/-- $`\varpi = (3 B + 2)/\lambda + \eta B/2` (Proposition 3.1(d)). -/
def ω (B η lam : ℝ) : ℝ := (3 * B + 2) / lam + η * B / 2

theorem two_le_B₀ (t : K →L[ℂ] K) : 2 ≤ B₀ t := le_max_left _ _

/-- $`\|t^k\| \le \max\{a, \max_{k<d} \|t^k\|\}` for all $`k`, if $`t^d = 0` and $`a \ge 0`. -/
theorem norm_pow_le_max {t : K →L[ℂ] K} (ht : t ^ finrank ℂ K = 0) {a : ℝ} (ha : 0 ≤ a)
    (k : ℕ) : ‖t ^ k‖ ≤ max a (maxPowNorm t (finrank ℂ K)) := by
  rcases Nat.lt_or_ge k (finrank ℂ K) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    exact le_ciSup (f := fun k : Fin (finrank ℂ K) => ‖t ^ (k : ℕ)‖) (Finite.bddAbove_range _)
      ⟨k, h⟩
  · rw [pow_eq_zero_of_le h ht, norm_zero]
    exact ha.trans (le_max_left _ _)

/-- $`\|t^k\| \le B_0` for all $`k`, if $`t^d = 0`. -/
theorem norm_pow_le_B₀ {t : K →L[ℂ] K} (ht : t ^ finrank ℂ K = 0) (k : ℕ) : ‖t ^ k‖ ≤ B₀ t :=
  norm_pow_le_max ht (by norm_num) k

/-! ## Two isometries with orthogonal ranges -/

theorem adj_J (J : K →ₗᵢ[ℂ] E) (v : K) : adjoint J.toContinuousLinearMap (J v) = v :=
  IspMinimal.adj_J J v

theorem adj_J_of_orth {J J' : K →ₗᵢ[ℂ] E} (h : ∀ v w : K, ⟪J v, J' w⟫_ℂ = 0) (v : K) :
    adjoint J.toContinuousLinearMap (J' v) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  exact h w v

theorem norm_adjoint_J_le (J : K →ₗᵢ[ℂ] E) : ‖adjoint J.toContinuousLinearMap‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact J.norm_toContinuousLinearMap_le

theorem conjIso_mul (J : K →ₗᵢ[ℂ] E) (A B : K →L[ℂ] K) :
    conjIso J A * conjIso J B = conjIso J (A * B) := by
  ext x
  simp only [mul_apply_eq_comp, conjIso_apply, adj_J]

theorem conjIso_mul_of_orth {J J' : K →ₗᵢ[ℂ] E} (h : ∀ v w : K, ⟪J v, J' w⟫_ℂ = 0)
    (A B : K →L[ℂ] K) : conjIso J A * conjIso J' B = 0 := by
  ext x
  simp only [mul_apply_eq_comp, conjIso_apply, adj_J_of_orth h, map_zero,
    zero_apply]

theorem conjIso_neg (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) : conjIso J (-A) = -conjIso J A := by
  ext x
  simp only [conjIso_apply, neg_apply, map_neg]

section Orth

variable {Jm Jp : K →ₗᵢ[ℂ] E} (orth : ∀ v w : K, ⟪Jm v, Jp w⟫_ℂ = 0)

include orth

theorem orth' (v w : K) : ⟪Jp v, Jm w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, orth, map_zero]

theorem norm_sq_add (a b : K) : ‖Jp a + Jm b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth' orth a b)
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map] at h
  rw [sq, sq, sq]
  exact h

/-- Bessel's inequality for the two copies: $`\|J_+^* x\|^2 + \|J_-^* x\|^2 \le \|x\|^2`. -/
theorem bessel (x : E) :
    ‖adjoint Jp.toContinuousLinearMap x‖ ^ 2 + ‖adjoint Jm.toContinuousLinearMap x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
  set a := adjoint Jp.toContinuousLinearMap x
  set b := adjoint Jm.toContinuousLinearMap x
  have h1 : ⟪Jp a + Jm b, x⟫_ℂ = ⟪a, a⟫_ℂ + ⟪b, b⟫_ℂ := by
    rw [inner_add_left]
    congr 1
    · exact (ContinuousLinearMap.adjoint_inner_right Jp.toContinuousLinearMap a x).symm
    · exact (ContinuousLinearMap.adjoint_inner_right Jm.toContinuousLinearMap b x).symm
  have h2 : (⟪Jp a + Jm b, x⟫_ℂ).re = ‖Jp a + Jm b‖ ^ 2 := by
    rw [h1, norm_sq_add orth, Complex.add_re, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 := Hyp.norm_le_of_re_inner_eq_sq h2
  have h4 : ‖Jp a + Jm b‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rwa [norm_sq_add orth] at h4

/-- An orthogonal sum $`J_+ A_+ J_+^* + J_- A_- J_-^*` has norm at most
$`\max\{\|A_+\|, \|A_-\|\}`. -/
theorem norm_orthSum_le (Ap Am : K →L[ℂ] K) {c : ℝ} (hc : 0 ≤ c) (hp : ‖Ap‖ ≤ c)
    (hm : ‖Am‖ ≤ c) : ‖conjIso Jp Ap + conjIso Jm Am‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [add_apply, conjIso_apply, conjIso_apply]
  set a := adjoint Jp.toContinuousLinearMap x
  set b := adjoint Jm.toContinuousLinearMap x
  have h1 : ‖Ap a‖ ≤ c * ‖a‖ := Ap.le_of_opNorm_le hp a
  have h2 : ‖Am b‖ ≤ c * ‖b‖ := Am.le_of_opNorm_le hm b
  have h3 : ‖Jp (Ap a) + Jm (Am b)‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [norm_sq_add orth]
    have h4 := bessel orth x
    have h5 : ‖Ap a‖ ^ 2 ≤ (c * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 : ‖Am b‖ ^ 2 ≤ (c * ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h7 : c ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ c ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 h3

/-- Step 4: $`Z^2 = D_+ + D_-`, where $`Z = J_+ t J_+^* - J_- t J_-^*` and
$`D_\pm = J_\pm t^2 J_\pm^*`. -/
theorem Z_mul_Z (t : K →L[ℂ] K) :
    (conjIso Jp t - conjIso Jm t) * (conjIso Jp t - conjIso Jm t) =
      conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2) := by
  rw [mul_sub, sub_mul, sub_mul, conjIso_mul, conjIso_mul, conjIso_mul_of_orth orth,
    conjIso_mul_of_orth (orth' orth), sq]
  abel

/-- Step 4: $`\|Z\| \le \|t\|` (the paper has equality). -/
theorem norm_Z_le (t : K →L[ℂ] K) : ‖conjIso Jp t - conjIso Jm t‖ ≤ ‖t‖ := by
  have h := norm_orthSum_le orth t (-t) (norm_nonneg t) le_rfl (by rw [norm_neg])
  rwa [conjIso_neg, ← sub_eq_add_neg] at h

end Orth

/-- Step 4: $`D Z = D_+ - D_-`, if $`D J_\pm = J_\pm t`. -/
theorem D_mul_Z {Jm Jp : K →ₗᵢ[ℂ] E} {t : K →L[ℂ] K} {D : E →L[ℂ] E}
    (hm : D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L t)
    (hp : D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L t) :
    D * (conjIso Jp t - conjIso Jm t) = conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2) := by
  ext x
  have h1 := DFunLike.congr_fun hm (t (adjoint Jm.toContinuousLinearMap x))
  have h2 := DFunLike.congr_fun hp (t (adjoint Jp.toContinuousLinearMap x))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2
  simp only [mul_apply_eq_comp, sub_apply, conjIso_apply, map_sub,
    h1, h2, sq]

/-! ## The polynomials of $`W_\pm` -/

/-- The polynomial $`(\lambda^{-2} z^{2P} + \sigma \lambda^{-1} z^{P+1})/2` ($`\sigma = \pm1`),
whose value at $`S` is $`W_\pm`. -/
def wpoly (lam : ℝ) (P : ℕ) (σ : ℂ) : ℂ[X] :=
  (1 / 2 : ℂ) • ((((lam : ℂ)⁻¹ * (lam : ℂ)⁻¹)) • X ^ (P + P) + (σ * (lam : ℂ)⁻¹) • X ^ (P + 1))

theorem aeval_wpoly (S : E →L[ℂ] E) (lam : ℝ) (P : ℕ) (σ : ℂ) :
    aeval S (wpoly lam P σ) =
      (1 / 2 : ℂ) • (((lam : ℂ)⁻¹ • S ^ P) * ((lam : ℂ)⁻¹ • S ^ P) +
        σ • (S * ((lam : ℂ)⁻¹ • S ^ P))) := by
  rw [wpoly, map_smul, map_add, map_smul, map_smul, map_pow, map_pow, aeval_X,
    smul_mul_smul_comm, ← pow_add, mul_smul_comm, ← pow_succ', smul_smul]

theorem X_sq_dvd_wpoly (lam : ℝ) {P : ℕ} (hP : 1 ≤ P) (σ : ℂ) : X ^ 2 ∣ wpoly lam P σ := by
  refine dvd_smul_of_dvd _ (dvd_add (dvd_smul_of_dvd _ ?_) (dvd_smul_of_dvd _ ?_))
  · exact pow_dvd_pow X (by omega)
  · exact pow_dvd_pow X (by omega)

/-- Step 4: the coefficient norm of the polynomial of $`W_\pm` is at most $`1/\lambda`. -/
theorem l1_wpoly_le {lam : ℝ} (hlam : 2 ≤ lam) (P : ℕ) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    l1 (wpoly lam P σ) ≤ 1 / lam := by
  have h0 : (0 : ℝ) < lam := by linarith
  have hn : ‖(lam : ℂ)⁻¹‖ = lam⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
  rw [wpoly, l1_smul]
  have h1 := l1_add_le ((((lam : ℂ)⁻¹ * (lam : ℂ)⁻¹)) • (X : ℂ[X]) ^ (P + P))
    ((σ * (lam : ℂ)⁻¹) • X ^ (P + 1))
  rw [l1_smul, l1_smul, l1_X_pow, l1_X_pow, norm_mul, norm_mul, hσ, hn] at h1
  have h2 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h3 : 0 < lam⁻¹ := inv_pos.2 h0
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4, one_div lam]
  nlinarith

/-! ## The hypotheses of Step 4 -/

/-- The data and hypotheses of Step 4 of the proof of Proposition 3.1: parts (b) and (c) (and
$`D J_\pm = J_\pm t` from (a)), for isometries $`J_-, J_+` with orthogonal ranges, and the constant
$`B`. -/
structure SplitHyp (t : K →L[ℂ] K) (Jm Jp : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E) (P : ℕ)
    (τ η lam B : ℝ) : Prop where
  pow_d : t ^ finrank ℂ K = 0
  /-- $`\|t^k\| \le B` for all $`k` -/
  pow_le_B : ∀ k : ℕ, ‖t ^ k‖ ≤ B
  /-- $`1 + \tau \le B` -/
  one_add_le_B : 1 + τ ≤ B
  one_le_B : 1 ≤ B
  τ_le : τ ≤ 1
  η_pos : 0 < η
  η_le : η ≤ 1
  lam_ge : 2 ≤ lam
  P_pos : 1 ≤ P
  E_pos : 0 < finrank ℂ E
  nil : S ^ finrank ℂ E = 0
  orth : ∀ v w : K, ⟪Jm v, Jp w⟫_ℂ = 0
  D_Jm : D ∘L Jm.toContinuousLinearMap = Jm.toContinuousLinearMap ∘L t
  D_Jp : D ∘L Jp.toContinuousLinearMap = Jp.toContinuousLinearMap ∘L t
  /-- (2.9) for $`p = z` -/
  S_sub_D : ‖S - D‖ ≤ η
  /-- (2.10) -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (2.11) for $`J_-` -/
  low_inter_m : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jm.toContinuousLinearMap - Jm.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (2.11) for $`J_+` -/
  low_inter_p : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
    ‖aeval S p ∘L Jp.toContinuousLinearMap - Jp.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (c) -/
  long_power : ‖S ^ P - (lam : ℂ) • (conjIso Jp t - conjIso Jm t)‖ ≤ 2

namespace SplitHyp

variable {t : K →L[ℂ] K} {Jm Jp : K →ₗᵢ[ℂ] E} {S D : E →L[ℂ] E} {P : ℕ} {τ η lam B : ℝ}

/-- Step 4: $`\|Z\| \le B`. -/
theorem norm_Z_le (H : SplitHyp t Jm Jp S D P τ η lam B) :
    ‖conjIso Jp t - conjIso Jm t‖ ≤ B := by
  have h := H.pow_le_B 1
  rw [pow_one] at h
  exact (Sep.norm_Z_le H.orth t).trans h

/-- Step 4: $`\|(S - D) Z\| \le \eta B`. -/
theorem norm_SD_Z_le (H : SplitHyp t Jm Jp S D P τ η lam B) :
    ‖(S - D) * (conjIso Jp t - conjIso Jm t)‖ ≤ η * B :=
  (norm_mul_le _ _).trans (mul_le_mul H.S_sub_D H.norm_Z_le (norm_nonneg _) H.η_pos.le)

/-- Step 4: $`\|W - Z\| \le 2/\lambda`, $`W = S^P/\lambda`, by (c). -/
theorem norm_W_sub_Z_le (H : SplitHyp t Jm Jp S D P τ η lam B) :
    ‖(lam : ℂ)⁻¹ • S ^ P - (conjIso Jp t - conjIso Jm t)‖ ≤ 2 / lam := by
  have h0 : (0 : ℝ) < lam := by linarith [H.lam_ge]
  have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have e1 : (lam : ℂ)⁻¹ • S ^ P - (conjIso Jp t - conjIso Jm t) =
      (lam : ℂ)⁻¹ • (S ^ P - (lam : ℂ) • (conjIso Jp t - conjIso Jm t)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [e1, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left H.long_power (inv_nonneg.2 h0.le)

/-- Step 4: $`\|S\| \le B + 1`, by (b). -/
theorem norm_S_le (H : SplitHyp t Jm Jp S D P τ η lam B) (hd : 1 ≤ finrank ℂ K) :
    ‖S‖ ≤ B + 1 := by
  have h := H.low_norm X (natDegree_X_le.trans hd)
  have h1 : l1 (X : ℂ[X]) = 1 := by
    have := l1_X_pow 1
    rwa [pow_one] at this
  rw [aeval_X, aeval_X, h1, mul_one, mul_one] at h
  have h2 := H.pow_le_B 1
  rw [pow_one] at h2
  have h3 : max ‖t‖ (1 + τ) ≤ B := max_le h2 H.one_add_le_B
  linarith [H.η_le]

/-- Step 4, first displayed estimate: $`\|W^2 - (D_+ + D_-)\| \le (4 B_0 + 2)/\lambda`. -/
theorem norm_W_sq_sub_le (H : SplitHyp t Jm Jp S D P τ η lam B) :
    ‖((lam : ℂ)⁻¹ • S ^ P) * ((lam : ℂ)⁻¹ • S ^ P) -
      (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2))‖ ≤ (4 * B + 2) / lam := by
  have h0 : (0 : ℝ) < lam := by linarith [H.lam_ge]
  set W := (lam : ℂ)⁻¹ • S ^ P
  set Z := conjIso Jp t - conjIso Jm t with hZ
  have hB := H.one_le_B
  have hZn : ‖Z‖ ≤ B := H.norm_Z_le
  have hWZ : ‖W - Z‖ ≤ 2 / lam := H.norm_W_sub_Z_le
  have e1 : W * W - (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2)) =
      Z * (W - Z) + (W - Z) * Z + (W - Z) * (W - Z) := by
    have key : ∀ W Z Q : E →L[ℂ] E, Z * Z = Q →
        W * W - Q = Z * (W - Z) + (W - Z) * Z + (W - Z) * (W - Z) := by
      intro W Z Q h
      subst h
      noncomm_ring
    exact key W Z _ (Z_mul_Z H.orth t)
  have h2 : 2 / lam ≤ 1 := by rw [div_le_one h0]; exact H.lam_ge
  have h3 : 0 ≤ 2 / lam := by positivity
  have hn0 := norm_nonneg (W - Z)
  have hn1 := norm_nonneg Z
  rw [e1]
  calc ‖Z * (W - Z) + (W - Z) * Z + (W - Z) * (W - Z)‖
      ≤ ‖Z‖ * ‖W - Z‖ + ‖W - Z‖ * ‖Z‖ + ‖W - Z‖ * ‖W - Z‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
    _ ≤ B * (2 / lam) + (2 / lam) * B + (2 / lam) * 1 := by
        have a1 : ‖Z‖ * ‖W - Z‖ ≤ B * (2 / lam) := mul_le_mul hZn hWZ hn0 (by linarith)
        have a2 : ‖W - Z‖ * ‖Z‖ ≤ (2 / lam) * B := mul_le_mul hWZ hZn hn1 h3
        have a3 : ‖W - Z‖ * ‖W - Z‖ ≤ (2 / lam) * 1 := mul_le_mul hWZ (hWZ.trans h2) hn0 h3
        linarith
    _ = (4 * B + 2) / lam := by ring

/-- Step 4, second displayed estimate: $`\|S W - (D_+ - D_-)\| \le (2 B + 2)/\lambda + \eta B`. -/
theorem norm_S_W_sub_le (H : SplitHyp t Jm Jp S D P τ η lam B) (hd : 1 ≤ finrank ℂ K) :
    ‖S * ((lam : ℂ)⁻¹ • S ^ P) - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2))‖ ≤
      (2 * B + 2) / lam + η * B := by
  have h0 : (0 : ℝ) < lam := by linarith [H.lam_ge]
  set W := (lam : ℂ)⁻¹ • S ^ P
  set Z := conjIso Jp t - conjIso Jm t with hZ
  have hB := H.one_le_B
  have hWZ : ‖W - Z‖ ≤ 2 / lam := H.norm_W_sub_Z_le
  have hS := H.norm_S_le hd
  have e1 : S * W - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2)) = S * (W - Z) + (S - D) * Z := by
    have key : ∀ S D W Z Q : E →L[ℂ] E, D * Z = Q →
        S * W - Q = S * (W - Z) + (S - D) * Z := by
      intro S D W Z Q h
      subst h
      noncomm_ring
    exact key S D W Z _ (D_mul_Z H.D_Jm H.D_Jp)
  rw [e1]
  calc ‖S * (W - Z) + (S - D) * Z‖ ≤ ‖S‖ * ‖W - Z‖ + ‖(S - D) * Z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (B + 1) * (2 / lam) + η * B :=
        add_le_add (mul_le_mul hS hWZ (norm_nonneg _) (by linarith)) H.norm_SD_Z_le
    _ = (2 * B + 2) / lam + η * B := by ring

/-- Step 4: $`\|W_+ - D_+\| \le \varpi`, $`W_+ = (W^2 + S W)/2`. -/
theorem norm_Wp_sub_le (H : SplitHyp t Jm Jp S D P τ η lam B) (hd : 1 ≤ finrank ℂ K) :
    ‖aeval S (wpoly lam P 1) - conjIso Jp (t ^ 2)‖ ≤ ω B η lam := by
  rw [aeval_wpoly, one_smul]
  set W := (lam : ℂ)⁻¹ • S ^ P
  have e1 : (1 / 2 : ℂ) • (W * W + S * W) - conjIso Jp (t ^ 2) =
      (1 / 2 : ℂ) • ((W * W - (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2))) +
        (S * W - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2)))) := by
    module
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e1, norm_smul, h4]
  have h1 := H.norm_W_sq_sub_le
  have h2 := H.norm_S_W_sub_le hd
  have h3 := norm_add_le (W * W - (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2)))
    (S * W - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2)))
  have e2 : ω B η lam = 1 / 2 * ((4 * B + 2) / lam + ((2 * B + 2) / lam + η * B)) := by
    unfold ω; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (by norm_num)

/-- Step 4: $`\|W_- - D_-\| \le \varpi`, $`W_- = (W^2 - S W)/2`. -/
theorem norm_Wm_sub_le (H : SplitHyp t Jm Jp S D P τ η lam B) (hd : 1 ≤ finrank ℂ K) :
    ‖aeval S (wpoly lam P (-1)) - conjIso Jm (t ^ 2)‖ ≤ ω B η lam := by
  rw [aeval_wpoly]
  set W := (lam : ℂ)⁻¹ • S ^ P
  have e1 : (1 / 2 : ℂ) • (W * W + (-1 : ℂ) • (S * W)) - conjIso Jm (t ^ 2) =
      (1 / 2 : ℂ) • ((W * W - (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2))) -
        (S * W - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2)))) := by
    module
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [e1, norm_smul, h4]
  have h1 := H.norm_W_sq_sub_le
  have h2 := H.norm_S_W_sub_le hd
  have h3 := norm_sub_le (W * W - (conjIso Jp (t ^ 2) + conjIso Jm (t ^ 2)))
    (S * W - (conjIso Jp (t ^ 2) - conjIso Jm (t ^ 2)))
  have e2 : ω B η lam = 1 / 2 * ((4 * B + 2) / lam + ((2 * B + 2) / lam + η * B)) := by
    unfold ω; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (by norm_num)

theorem ω_nonneg (H : SplitHyp t Jm Jp S D P τ η lam B) : 0 ≤ ω B η lam := by
  have h0 : (0 : ℝ) < lam := by linarith [H.lam_ge]
  have hB := H.one_le_B
  have := H.η_pos
  unfold ω
  positivity

/-- Step 4: for $`p = z^2 \tilde{p}` of degree less than $`d` with $`|\tilde{p}|_1 \le \theta`, and
$`W'` with $`\|W' - J t^2 J^*\| \le \varpi` ($`J = J_+` or $`J_-`),
$`\|\tilde{p}(S) W' - J p(t) J^*\| \le (B + 1) \theta \varpi + \|(\tilde{p}(S) J - J \tilde{p}(t)) t^2 J^*\| \le \theta [(B + 1) \varpi + \eta B]`. -/
theorem norm_side_le (H : SplitHyp t Jm Jp S D P τ η lam B) (J : K →ₗᵢ[ℂ] E)
    (hJ : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
      ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p)
    {θ : ℝ} (q : ℂ[X]) (hq : (X ^ 2 * q).natDegree < finrank ℂ K) (hl1 : l1 q ≤ θ)
    (W' : E →L[ℂ] E) (hW : ‖W' - conjIso J (t ^ 2)‖ ≤ ω B η lam) :
    ‖aeval S q * W' - conjIso J (aeval t (X ^ 2 * q))‖ ≤
      θ * ((B + 1) * ω B η lam + η * B) := by
  have hB := H.one_le_B
  have hη := H.η_pos
  have hθ : 0 ≤ θ := (l1_nonneg q).trans hl1
  have hω := H.ω_nonneg
  have hdeg : q.natDegree ≤ finrank ℂ K := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0, natDegree_X_pow] at hq
      omega
  -- `‖p̃(t)‖ ≤ B θ`
  have h1 : ‖aeval t q‖ ≤ B * θ := by
    have := norm_aeval_le_of_pow_le t B (q.natDegree + 1)
      (fun k _ => H.pow_le_B k) q (Nat.lt_succ_self _)
    calc ‖aeval t q‖ ≤ l1 q * B := this
      _ ≤ B * θ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl1 (by linarith)
  -- `‖p̃(S)‖ ≤ (B + 1) θ`, by (2.10)
  have h2 : ‖aeval S q‖ ≤ (B + 1) * θ := by
    refine (H.low_norm q hdeg).trans ?_
    have a1 : max ‖aeval t q‖ ((1 + τ) * l1 q) ≤ B * θ := by
      refine max_le h1 ?_
      exact mul_le_mul H.one_add_le_B hl1 (l1_nonneg q) (by linarith)
    have a2 : η * l1 q ≤ 1 * θ := mul_le_mul H.η_le hl1 (l1_nonneg q) zero_le_one
    linarith
  have e1 : aeval S q * W' - conjIso J (aeval t (X ^ 2 * q)) =
      aeval S q * (W' - conjIso J (t ^ 2)) +
        (aeval S q ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t q) ∘L
          ((t ^ 2) ∘L adjoint J.toContinuousLinearMap) := by
    have e2 : aeval t (X ^ 2 * q) = aeval t q * t ^ 2 := by
      rw [mul_comm, map_mul, map_pow, aeval_X]
    rw [e2]
    ext x
    simp only [mul_apply_eq_comp, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, conjIso_apply, map_sub,
      LinearIsometry.coe_toContinuousLinearMap]
    abel
  rw [e1]
  have h3 : ‖(t ^ 2) ∘L adjoint J.toContinuousLinearMap‖ ≤ B := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖t ^ 2‖ * ‖adjoint J.toContinuousLinearMap‖ ≤ B * 1 :=
          mul_le_mul (H.pow_le_B 2) (norm_adjoint_J_le J) (norm_nonneg _)
            (by linarith)
      _ = B := mul_one _
  have h4 : ‖aeval S q ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t q‖ ≤
      η * θ := (hJ q hdeg).trans (mul_le_mul_of_nonneg_left hl1 hη.le)
  calc _ ≤ ‖aeval S q‖ * ‖W' - conjIso J (t ^ 2)‖ +
        ‖aeval S q ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t q‖ *
          ‖(t ^ 2) ∘L adjoint J.toContinuousLinearMap‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
    _ ≤ (B + 1) * θ * ω B η lam + η * θ * B :=
        add_le_add (mul_le_mul h2 hW (norm_nonneg _) (by positivity))
          (mul_le_mul h4 h3 (norm_nonneg _) (by positivity))
    _ = θ * ((B + 1) * ω B η lam + η * B) := by ring

/-- Proposition 3.1(d) (Step 4): splitting. -/
theorem split (H : SplitHyp t Jm Jp S D P τ η lam B) (hd : 1 ≤ finrank ℂ K) (θ : ℝ)
    (pp : ℂ[X]) (hpp : pp ∈ Tests t θ) (pm : ℂ[X]) (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests S (2 * θ / lam),
      ‖aeval S g - conjIso Jp (aeval t pp) - conjIso Jm (aeval t pm)‖ ≤
        4 * θ * ((B + 1) * ω B η lam + η * B) := by
  have h0 : (0 : ℝ) < lam := by linarith [H.lam_ge]
  obtain ⟨⟨qp, rfl⟩, hdp, hlp, hnp⟩ := hpp
  obtain ⟨⟨qm, rfl⟩, hdm, hlm, hnm⟩ := hpm
  rw [Hyp.l1_X_pow_mul] at hlp hlm
  have hθ : 0 ≤ θ := (l1_nonneg qp).trans hlp
  -- `G₀ = p̃₊(S) W₊ + p̃₋(S) W₋ = g₀(S)` and `A₀ = J₊ p₊(t) J₊^* + J₋ p₋(t) J₋^*`
  set g0 : ℂ[X] := qp * wpoly lam P 1 + qm * wpoly lam P (-1) with hg0
  set A0 := conjIso Jp (aeval t (X ^ 2 * qp)) + conjIso Jm (aeval t (X ^ 2 * qm)) with hA0
  set ε := θ * ((B + 1) * ω B η lam + η * B) with hε
  have hA0n : ‖A0‖ ≤ 1 := norm_orthSum_le H.orth _ _ zero_le_one hnp hnm
  have hGA : ‖aeval S g0 - A0‖ ≤ 2 * ε := by
    have e1 : aeval S g0 - A0 =
        (aeval S qp * aeval S (wpoly lam P 1) - conjIso Jp (aeval t (X ^ 2 * qp))) +
        (aeval S qm * aeval S (wpoly lam P (-1)) - conjIso Jm (aeval t (X ^ 2 * qm))) := by
      rw [hg0, hA0, map_add, map_mul, map_mul]
      abel
    rw [e1, two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (H.norm_side_le Jp H.low_inter_p qp hdp hlp _ (H.norm_Wp_sub_le hd))
      (H.norm_side_le Jm H.low_inter_m qm hdm hlm _ (H.norm_Wm_sub_le hd)))
  have hg0dvd : X ^ 2 ∣ g0 :=
    dvd_add (Dvd.dvd.mul_left (X_sq_dvd_wpoly lam H.P_pos 1) _)
      (Dvd.dvd.mul_left (X_sq_dvd_wpoly lam H.P_pos (-1)) _)
  have hg0l1 : l1 g0 ≤ 2 * θ / lam := by
    have a1 : l1 (qp * wpoly lam P 1) ≤ θ * (1 / lam) :=
      (l1_mul_le _ _).trans (mul_le_mul hlp (l1_wpoly_le H.lam_ge P (by simp)) (l1_nonneg _) hθ)
    have a2 : l1 (qm * wpoly lam P (-1)) ≤ θ * (1 / lam) :=
      (l1_mul_le _ _).trans (mul_le_mul hlm (l1_wpoly_le H.lam_ge P (by simp)) (l1_nonneg _) hθ)
    calc l1 g0 ≤ θ * (1 / lam) + θ * (1 / lam) := (l1_add_le _ _).trans (add_le_add a1 a2)
      _ = 2 * θ / lam := by ring
  -- truncation and normalization
  set m : ℝ := max 1 ‖aeval S g0‖ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hmG : ‖aeval S g0‖ ≤ m := le_max_right _ _
  have hmn : ‖((m⁻¹ : ℝ) : ℂ)‖ = m⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hm0.le)]
  have hminv : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  set g : ℂ[X] := ((m⁻¹ : ℝ) : ℂ) • ptrunc (finrank ℂ E) g0 with hg
  have hgS : aeval S g = ((m⁻¹ : ℝ) : ℂ) • aeval S g0 := by
    rw [hg, map_smul, aeval_ptrunc S _ H.nil]
  refine ⟨g, ⟨dvd_smul_of_dvd _ (X_pow_dvd_ptrunc _ 2 _ hg0dvd),
    lt_of_le_of_lt (natDegree_smul_le _ _) (natDegree_ptrunc_lt _ H.E_pos _), ?_, ?_⟩, ?_⟩
  · rw [hg, l1_smul, hmn]
    calc m⁻¹ * l1 (ptrunc (finrank ℂ E) g0) ≤ 1 * l1 g0 :=
          mul_le_mul hminv (l1_ptrunc_le _ _) (l1_nonneg _) zero_le_one
      _ ≤ 2 * θ / lam := by rw [one_mul]; exact hg0l1
  · rw [hgS, norm_smul, hmn, inv_mul_le_iff₀ hm0, mul_one]
    exact hmG
  · -- `‖g(S) - G₀‖ = (‖G₀‖ - 1)₊ ≤ ‖G₀ - A₀‖`
    have h1 : ‖aeval S g - aeval S g0‖ ≤ ‖aeval S g0 - A0‖ := by
      have e1 : aeval S g - aeval S g0 = (((m⁻¹ : ℝ) : ℂ) - 1) • aeval S g0 := by
        rw [hgS, sub_smul, one_smul]
      have e2 : ‖(((m⁻¹ : ℝ) : ℂ) - 1)‖ = 1 - m⁻¹ := by
        have : (((m⁻¹ : ℝ) : ℂ) - 1) = ((m⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      rw [e1, norm_smul, e2]
      have h2 : ‖aeval S g0‖ ≤ 1 + ‖aeval S g0 - A0‖ := by
        have : aeval S g0 = A0 + (aeval S g0 - A0) := by abel
        calc ‖aeval S g0‖ = ‖A0 + (aeval S g0 - A0)‖ := by rw [← this]
          _ ≤ 1 + ‖aeval S g0 - A0‖ := (norm_add_le _ _).trans (add_le_add hA0n le_rfl)
      rcases le_total ‖aeval S g0‖ 1 with h3 | h3
      · have : m = 1 := max_eq_left h3
        rw [this, inv_one, sub_self, zero_mul]
        exact norm_nonneg _
      · have : m = ‖aeval S g0‖ := max_eq_right h3
        rw [← this, sub_mul, one_mul, inv_mul_cancel₀ hm0.ne']
        linarith
    have e3 : aeval S g - conjIso Jp (aeval t (X ^ 2 * qp)) - conjIso Jm (aeval t (X ^ 2 * qm)) =
        (aeval S g - aeval S g0) + (aeval S g0 - A0) := by
      rw [hA0]; abel
    rw [e3]
    calc _ ≤ ‖aeval S g - aeval S g0‖ + ‖aeval S g0 - A0‖ := norm_add_le _ _
      _ ≤ 2 * ε + 2 * ε := add_le_add (h1.trans hGA) hGA
      _ = 4 * θ * ((B + 1) * ω B η lam + η * B) := by rw [hε]; ring

end SplitHyp

end Sep

end Subset
