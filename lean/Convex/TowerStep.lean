import Convex.Tower

/-!
# The perturbation step

`convex-ISP-05.tex`, §5.1 and §5.3: the constant $`L(t)` of a block, and Proposition 5.3
(`prop:step`), the perturbation step, which the paper cites from \[Exp, Proposition 5.1\] and
\[Badea, Proposition 3.2\].

`lean/Minimal/` contains the step as {name}`IspMinimal.lemma2` (Lemma 3.2 of \[CL\]); its pieces
({name (full := IspMinimal.exists_multipliers)}`exists_multipliers`,
{name (full := IspMinimal.exists_S)}`exists_S`, {name (full := IspMinimal.qual_reach)}`qual_reach`,
{name (full := IspMinimal.reach_of_qual)}`reach_of_qual`, `split`) give Proposition 5.3 in the form
stated in the paper — $`D \ge 2d + 1` and $`R` independent of $`\varepsilon` — with
$`c_{\mathrm{step}} = 24` (`prop_step`). The paper's values $`c_{\mathrm{step}} = 18` (\[Exp\]) and
$`c_{\mathrm{step}} = 7` (\[Badea\], real companion step) are not in `Minimal/`; only
$`c_{\mathrm{step}} \ge 2` is used.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-! ## The constant $`L(t)` -/

/-- If $`q` has degree $`< d` and $`q \equiv r` modulo $`z^d`, then
$`\sum j|q_j| \le \sum j|r_j|`. -/
theorem ell_le_of_dvd_sub {q r : ℂ[X]} {d : ℕ} (hq : q.natDegree < d) (h : X ^ d ∣ q - r) :
    ell q ≤ ell r := by
  have hc : ∀ j ∈ q.support, q.coeff j = r.coeff j := by
    intro j hj
    have hjd : j < d := by
      by_contra hjd
      exact (Polynomial.mem_support_iff.1 hj)
        (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    have := (Polynomial.X_pow_dvd_iff.1 h) j hjd
    rw [Polynomial.coeff_sub, sub_eq_zero] at this
    exact this
  have hsub : q.support ⊆ r.support := by
    intro j hj
    rw [Polynomial.mem_support_iff, ← hc j hj]
    exact Polynomial.mem_support_iff.1 hj
  unfold ell
  calc ∑ j ∈ q.support, (j : ℝ) * ‖q.coeff j‖ = ∑ j ∈ q.support, (j : ℝ) * ‖r.coeff j‖ :=
        Finset.sum_congr rfl fun j hj => by rw [hc j hj]
    _ ≤ ∑ j ∈ r.support, (j : ℝ) * ‖r.coeff j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

/-- $`\sum (i+1)|c_i| \le \sum (i+2)|c_i| = \sum j|a_j|` for
$`q = z^2 \sum c_i z^i = \sum a_j z^j`. -/
theorem l1_add_ell_le (p : ℂ[X]) : l1 p + ell p ≤ ell (X ^ 2 * p) := by
  have hinj : Set.InjOn (fun i : ℕ => i + 2) (p.support : Set ℕ) := fun a _ b _ h => by
    simpa using h
  have hsub : p.support.image (fun i : ℕ => i + 2) ⊆ (X ^ 2 * p).support := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul]
    exact Polynomial.mem_support_iff.1 hi
  have h1 : l1 p + ell p ≤
      ∑ i ∈ p.support, ((i + 2 : ℕ) : ℝ) * ‖(X ^ 2 * p).coeff (i + 2)‖ := by
    unfold l1 ell
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Polynomial.coeff_X_pow_mul]
    push_cast
    nlinarith [norm_nonneg (p.coeff i)]
  have h2 : ∑ i ∈ p.support, ((i + 2 : ℕ) : ℝ) * ‖(X ^ 2 * p).coeff (i + 2)‖ =
      ∑ j ∈ p.support.image (fun i : ℕ => i + 2), ((j : ℕ) : ℝ) * ‖(X ^ 2 * p).coeff j‖ :=
    (Finset.sum_image (f := fun j : ℕ => (j : ℝ) * ‖(X ^ 2 * p).coeff j‖) hinj).symm
  have h3 : ∑ j ∈ p.support.image (fun i : ℕ => i + 2), ((j : ℕ) : ℝ) * ‖(X ^ 2 * p).coeff j‖ ≤
      ell (X ^ 2 * p) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  linarith

section Block

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The supremum in the definition of $`L(t)` is finite ("because $`I(t)` is finite-dimensional");
here by comparison with the constant `Lconst t` of `Minimal/`. -/
theorem Lset_le {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) :
    ∀ x ∈ Lset t, x ≤ 2 * Lconst t := by
  rintro x ⟨q, ⟨f, rfl⟩, hdeg, hn, rfl⟩
  obtain ⟨p, hp, hpL⟩ := (Lconst_spec t).2 (aeval t (X ^ 2 * f)) ⟨⟨f, rfl⟩, hn⟩
  obtain ⟨x0, -, hann⟩ := ht
  have hdvd : X ^ finrank ℂ K ∣ X ^ 2 * f - X ^ 2 * p := by
    rw [← hann, map_sub, hp, sub_self, zero_apply]
  exact (ell_le_of_dvd_sub hdeg hdvd).trans ((ell_X2_mul_le p).trans (by linarith))

theorem L_le_two_Lconst {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) : L t ≤ 2 * Lconst t :=
  max_le (by linarith [one_le_Lconst t])
    (Real.sSup_le (Lset_le ht) (by linarith [one_le_Lconst t]))

/-- $`\sum_{j=2}^{d-1} j|a_j| \le L(t)` for $`A = q_A(t) \in I_1(t)`. -/
theorem ell_le_L {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) {q : ℂ[X]} (h2 : X ^ 2 ∣ q)
    (hdeg : q.natDegree < finrank ℂ K) (hn : ‖aeval t q‖ ≤ 1) : ell q ≤ L t :=
  le_max_of_le_right (le_csSup ⟨_, Lset_le ht⟩ ⟨q, h2, hdeg, hn, rfl⟩)

/-- Every $`A \in I_1(t)` is $`q_A(t)` with $`q_A = \sum_{j=2}^{d-1} a_j z^j`,
$`\sum j|a_j| \le L(t)`. -/
theorem exists_qA {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {A : K →L[ℂ] K} (hA : A ∈ I1 t) :
    ∃ p : ℂ[X], A = aeval t (X ^ 2 * p) ∧ (X ^ 2 * p).natDegree < finrank ℂ K ∧
      ell (X ^ 2 * p) ≤ L t := by
  obtain ⟨⟨f, hf⟩, hn⟩ := hA
  set d := finrank ℂ K with hddef
  have hmon : (X ^ (d - 2) : ℂ[X]).Monic := monic_X_pow _
  set p := f %ₘ X ^ (d - 2) with hpdef
  have hfp : f = p + X ^ (d - 2) * (f /ₘ X ^ (d - 2)) := (modByMonic_add_div f _).symm
  have h0 : t ^ (2 + (d - 2)) = 0 := pow_eq_zero_of_le (by omega) ht.pow_eq_zero
  have hAp : A = aeval t (X ^ 2 * p) := by
    rw [hf]
    conv_lhs => rw [hfp]
    rw [mul_add, map_add, ← mul_assoc, ← pow_add]
    simp only [map_mul, map_pow, aeval_X]
    rw [h0, zero_mul, add_zero]
  have hdeg : (X ^ 2 * p).natDegree < d := by
    by_cases hp0 : p = 0
    · rw [hp0, mul_zero, natDegree_zero]; omega
    · have h1 : p.degree < (X ^ (d - 2) : ℂ[X]).degree := degree_modByMonic_lt f hmon
      rw [degree_X_pow] at h1
      have h2 : p.natDegree < d - 2 := (natDegree_lt_iff_degree_lt hp0).2 h1
      rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hp0, natDegree_X_pow]
      omega
  exact ⟨p, hAp, hdeg, ell_le_L ht (dvd_mul_right _ _) hdeg (by rw [← hAp]; exact hn)⟩

/-- The paper's $`L(t)` is a coefficient bound in the sense of `Minimal/`. -/
theorem coeffBound_L {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K) :
    CoeffBound t (L t) := by
  refine ⟨one_le_L t, fun A hA => ?_⟩
  obtain ⟨p, hp, -, hL⟩ := exists_qA ht hd hA
  exact ⟨p, hp, (l1_add_ell_le p).trans hL⟩

/-! ## Proposition 5.3 (the step) -/

/-- $`S_\varepsilon = t \otimes I_D + \varepsilon R`, with $`D = m + 1`. -/
def Seps {m : ℕ} (t : K →L[ℂ] K) (R : Pw m K →L[ℂ] Pw m K) (ε : ℝ) : Pw m K →L[ℂ] Pw m K :=
  IspMinimal.lift m t + (ε : ℂ) • R

/-- The property of $`(D, R)` in Proposition 5.3, for a block $`(K, t)` of size $`d = \dim K`,
$`\tau > 0` and $`c_{\mathrm{step}} = c`; here $`D = m + 1`. It says that $`D \ge 2d + 1`, and that
for every $`\varepsilon > 0` with $`\varepsilon\|R\| \le \tau` the pair $`(K^D, S_\varepsilon)` is a
block of size $`dD` and there is $`\mu = \mu(\varepsilon) > 0` with (a) Near, (b) Reach and
(c) Split. -/
def IsStep' (c : ℝ) (t : K →L[ℂ] K) (τ : ℝ) (m : ℕ) (R : Pw m K →L[ℂ] Pw m K) : Prop :=
  2 * finrank ℂ K + 1 ≤ m + 1 ∧ ∀ ε : ℝ, 0 < ε → ε * ‖R‖ ≤ τ →
    IsBlock (Seps t R ε) (finrank ℂ K * (m + 1)) ∧ ∃ μ : ℝ, 0 < μ ∧
      (‖Seps t R ε - IspMinimal.lift m t‖ ≤ τ ∧ ‖Seps t R ε‖ ≤ 1) ∧
      (∀ v w : Pw m K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus m K v‖ → 1 / 2 ≤ ‖Vplus m K w‖ →
        ∃ A ∈ I1 (Seps t R ε), μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      (∀ Am ∈ I1 t, ∀ Ap ∈ I1 t, ∃ G ∈ I1 (Seps t R ε), ‖G - sepOp m Ap Am‖ ≤ c * L t * τ)

/-- The property of $`(D, R)` in Proposition 5.3, indexed by $`D`; see {name}`IsStep'`. -/
def IsStep (c : ℝ) (t : K →L[ℂ] K) (τ : ℝ) (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K) : Prop :=
  1 ≤ D ∧ IsStep' c t τ (D - 1) R

/-- Proposition 5.3 with $`c_{\mathrm{step}} = 24`, the constant of `lean/Minimal/`: let
$`(K, t)` be a block of size $`d`, and $`0 < \tau \le 1 - \|t\|`. There are $`D \ge 2d + 1` and $`R`
on $`K^D` with the property {name}`IsStep'`. -/
theorem prop_step' {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (m : ℕ) (R : Pw m K →L[ℂ] Pw m K), IsStep' 24 t τ m R := by
  have ht1 : ‖t‖ ≤ 1 := by linarith
  have hτ1' : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd2, hd1, u, hu0, hul, hur, hu⟩ := exists_multipliers (finrank ℂ K) τ hτ
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t (finrank ℂ K) ht hd u hu (τ : ℂ) hη0
  refine ⟨d, R, by omega, fun ε hε hεR => ?_⟩
  have hε0 : ((ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  obtain ⟨hblock, hpow⟩ := hR ε hε0
  have ha : ‖Seps t R ε - IspMinimal.lift d t‖ ≤ τ := by
    rw [Seps, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact hεR
  have hS1 : ‖Seps t R ε‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' (Seps t R ε) (IspMinimal.lift d t)
    have := norm_lift_le (d := d) t
    linarith
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ Alg2 (Seps t R ε), ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reach t (finrank ℂ K) ht.pow_eq_zero hd hd2 u (τ : ℂ) ε _ hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual (Seps t R ε) (Vminus d K) (Vplus d K) hqual
  refine ⟨hblock, μ, hμ, ⟨ha, hS1⟩, hreach, fun Am hAm Ap hAp => ?_⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1' hur (τ : ℂ) hη _ ha hS1 hd hε0 hpow (L t)
    (coeffBound_L ht hd) Ap Am hAp hAm

/-- Proposition 5.3 with $`c_{\mathrm{step}} = 24`, in the form with $`D`. -/
theorem prop_step {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 24 t τ D R := by
  obtain ⟨m, R, h⟩ := prop_step' ht hd hτ hτ1
  exact ⟨m + 1, R, by omega, h⟩

/-- Proposition 5.3 with $`c_{\mathrm{step}} = 18` for the step of \[Exp, Proposition 5.1(c) and
Remark 5.11\]. Cited, not formalized; `lean/Minimal/` has $`c_{\mathrm{step}} = 24`, see
{name}`prop_step`. -/
theorem prop_step_Exp {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 18 t τ D R := by
  sorry

end Block

end ConvexISP
