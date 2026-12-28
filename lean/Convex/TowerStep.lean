import Convex.Tower

/-!
# The perturbation step

`convex-ISP-05.tex`, §5.1 and §5.3: the constant $`L(t)` of a block, and Proposition 5.3
(`prop:step`), the perturbation step, which the paper cites from \[Exp, Proposition 5.1\] and
\[Badea, Proposition 3.2\].

`lean/Minimal/` contains the step as {name}`IspMinimal.lemma2`, with the constant $`24`. Its pieces
({name (full := IspMinimal.exists_multipliers)}`exists_multipliers`,
{name (full := IspMinimal.exists_S)}`exists_S`, {name (full := IspMinimal.qual_reach)}`qual_reach`,
{name (full := IspMinimal.reach_of_qual)}`reach_of_qual`,
{name (full := IspMinimal.norm_W_sub_le)}`norm_W_sub_le`) give the step in the form stated in the
paper — $`D \ge 2d + 1` and $`R` independent of $`\varepsilon` — with the paper's constant
$`c_{\mathrm{step}} = 18` (`prop_step`); Split with this constant is
`exists_mem_I1_norm_sub_sepOp_le`. The real companion step of \[Badea\], with
$`c_{\mathrm{step}} = 7`, is in `Convex/CompanionStep.lean` and `Convex/TowerReal.lean`. The
construction of towers uses only $`c_{\mathrm{step}} \ge 2`.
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

/-- $`\sum (i+2)|c_i| \le \sum j|a_j|` for $`q = z^2 \sum c_i z^i = \sum a_j z^j`. -/
theorem two_mul_l1_add_ell_le (p : ℂ[X]) : 2 * l1 p + ell p ≤ ell (X ^ 2 * p) := by
  have hinj : Set.InjOn (fun i : ℕ => i + 2) (p.support : Set ℕ) := fun a _ b _ h => by
    simpa using h
  have hsub : p.support.image (fun i : ℕ => i + 2) ⊆ (X ^ 2 * p).support := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul]
    exact Polynomial.mem_support_iff.1 hi
  have h1 : 2 * l1 p + ell p ≤
      ∑ i ∈ p.support, ((i + 2 : ℕ) : ℝ) * ‖(X ^ 2 * p).coeff (i + 2)‖ := by
    unfold l1 ell
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Polynomial.coeff_X_pow_mul]
    push_cast
    linarith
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
  exact ⟨p, hp, by linarith [two_mul_l1_add_ell_le p, l1_nonneg p]⟩

/-! ## Split -/

omit [FiniteDimensional ℂ K] in
/-- Split for one end slot $`s`: if $`W` is close to the operator $`x^2E_s` which acts as $`t^2` in
the slot $`s` and as $`0` in the other slots, then $`p(S)W` is close to the operator which acts as
$`A = t^2p(t)` in the slot $`s` and as $`0` in the other slots. -/
theorem norm_aeval_mul_sub_coord_le {m : ℕ} {t : K →L[ℂ] K} (ht : ‖t‖ ≤ 1) {τ δ : ℝ}
    {S W : Pw m K →L[ℂ] Pw m K} (hS : ‖S - IspMinimal.lift m t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {s : Fin (m + 1)} (hW : ‖W - x2E m t s‖ ≤ δ) {p : ℂ[X]} {A : K →L[ℂ] K}
    (hA : A = aeval t (X ^ 2 * p)) :
    ‖aeval S p * W - coord (fun j => if j = s then A else 0)‖ ≤ l1 p * δ + ell p * τ := by
  have hx : ‖IspMinimal.lift m t‖ ≤ 1 := (norm_lift_le t).trans ht
  have hC : coord (fun j => if j = s then A else 0) =
      aeval (IspMinimal.lift m t) p * x2E m t s := by
    rw [hA, mul_comm (X ^ 2) p, aeval_lift, x2E, IspMinimal.lift, coord_mul]
    refine coord_congr fun j => ?_
    split_ifs <;> simp [pow_two]
  have h := norm_mul_sub_mul_le _ _ _ _ (norm_aeval_le S hS1 p) (norm_aeval_sub_le S _ hS1 hx p)
    hW (norm_x2E_le t ht s)
  have hell := ell_nonneg p
  grw [hC, h, hS]
  linarith

/-- A vector at distance at most $`\beta` from a point $`b` of the closed unit ball has a multiple in
the ball at distance at most $`2\beta` from $`b`. -/
theorem exists_norm_smul_le_one_and_norm_smul_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E} {β : ℝ} (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ ≤ β) :
    ∃ c : ℝ, ‖c • a‖ ≤ 1 ∧ ‖c • a - b‖ ≤ 2 * β := by
  obtain ha | ha := le_or_gt ‖a‖ 1
  · use 1
    grind [one_smul, norm_nonneg]
  have h1 : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]
  have h2 : ‖‖a‖⁻¹ • a - a‖ = |1 - ‖a‖| := by
    rw [(SameRay.sameRay_nonneg_smul_left a (by positivity)).norm_sub, h1]
  use ‖a‖⁻¹, h1.le
  grind [norm_sub_le_norm_sub_add_norm_sub (‖a‖⁻¹ • a) a b, norm_sub_norm_le a b]

/-- The two end slots in the proof of Split: operators $`G_\pm \in \mathcal{I}(S)` close to
$`A_\pm` in the last and the first slot give an element of $`\mathcal{I}_1(S)` close to
$`A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+`. -/
theorem exists_mem_I1_of_end_slots {m : ℕ} (hm : 1 ≤ m) {Ap Am : K →L[ℂ] K} (hAp : ‖Ap‖ ≤ 1)
    (hAm : ‖Am‖ ≤ 1) {S Gp Gm : Pw m K →L[ℂ] Pw m K} (hGp : Gp ∈ Alg2 S) (hGm : Gm ∈ Alg2 S) {β : ℝ}
    (hp : ‖Gp - coord (fun j => if j = Fin.last m then Ap else 0)‖ ≤ β)
    (hn : ‖Gm - coord (fun j => if j = 0 then Am else 0)‖ ≤ β) :
    ∃ G ∈ I1 S, ‖G - sepOp m Ap Am‖ ≤ 4 * β := by
  have hC : sepOp m Ap Am = coord (fun j => if j = Fin.last m then Ap else 0) +
      coord (fun j => if j = 0 then Am else 0) := by
    rw [sepOp, coord_add]
    refine coord_congr fun j => ?_
    grind [zero_ne_last hm]
  have hGC : ‖Gp + Gm - sepOp m Ap Am‖ ≤ 2 * β := by
    grw [hC, add_sub_add_comm, norm_add_le, hp, hn]
    linarith
  obtain ⟨c, hc1, hc⟩ :=
    exists_norm_smul_le_one_and_norm_smul_sub_le (norm_sepOp_le Ap Am 1 hAp hAm) hGC
  use c • (Gp + Gm), ⟨smul_mem_Alg2 (c : ℂ) (add_mem_Alg2 hGp hGm), hc1⟩
  linarith

/-- Split with the constant $`18`: $`A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+`, with
$`A_-, A_+ \in \mathcal{I}_1(t)`, is close to an element of $`\mathcal{I}_1(S)`. The number of slots
is $`D = m + 1`. Compare {name}`IspMinimal.split`, which has the constant $`24`. -/
theorem exists_mem_I1_norm_sub_sepOp_le {m : ℕ} (hm : 1 ≤ m) {t : K →L[ℂ] K} (ht : ‖t‖ ≤ 1)
    {u : Fin (m + 1) → ℂ} (hu0 : u 0 = -1) (hul : u (Fin.last m) = 1) {τ : ℝ} (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last m → ‖u j‖ ≤ τ) {η : ℂ} (hη : ‖η‖ ≤ τ)
    {S : Pw m K →L[ℂ] Pw m K} (hS : ‖S - IspMinimal.lift m t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    {L : ℝ} (hL : CoeffBound t L) {Ap Am : K →L[ℂ] K} (hAp : Ap ∈ I1 t) (hAm : Am ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp m Ap Am‖ ≤ 18 * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hone : ∀ A ∈ I1 t, ∀ (e : ℂ) (_ : ‖e‖ = 1) (s : Fin (m + 1))
      (_ : ∀ j, sigma m j ^ 2 + e * sigma m j = if j = s then 2 else 0),
      ∃ G ∈ Alg2 S, ‖G - coord (fun j => if j = s then A else 0)‖ ≤ 9 / 2 * L * τ := by
    intro A hA e he s hrel
    obtain ⟨p, hp, hpL⟩ := hL.2 A hA
    refine ⟨_, aeval_mul_mem_Alg2 p (Wop_mem hq hε hpow e), ?_⟩
    refine (norm_aeval_mul_sub_coord_le ht hS hS1
      (norm_W_sub_le hm t ht u hu0 hul τ hτ1 hu η hη S hS hS1 e he s hrel) hp).trans ?_
    have := ell_nonneg p
    calc l1 p * ((6 * τ + 3 * τ) / 2) + ell p * τ ≤ 9 / 2 * (l1 p + ell p) * τ := by nlinarith
      _ ≤ 9 / 2 * L * τ := by gcongr
  obtain ⟨Gp, hGp, hGp'⟩ := hone Ap hAp 1 (by simp) _ (sigma_rel_plus hm)
  obtain ⟨Gm, hGm, hGm'⟩ := hone Am hAm (-1) (by simp) _ (sigma_rel_minus hm)
  obtain ⟨G, hG, hG'⟩ := exists_mem_I1_of_end_slots hm hAp.2 hAm.2 hGp hGm hGp' hGm'
  exact ⟨G, hG, hG'.trans_eq (by ring)⟩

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

/-- The perturbation step with $`c_{\mathrm{step}} = 18`: for a block $`(K, t)` of size $`d` and
$`0 < \tau \le 1 - \|t\|` there are $`D \ge 2d + 1` and $`R` on $`K^D` with the property
{name}`IsStep'`. -/
theorem prop_step' {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (m : ℕ) (R : Pw m K →L[ℂ] Pw m K), IsStep' 18 t τ m R := by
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
  exact exists_mem_I1_norm_sub_sepOp_le hd1 ht1 hu0 hul hτ1' hur hη ha hS1 hd hε0 hpow
    (coeffBound_L ht hd) hAp hAm

/-- The perturbation step with $`c_{\mathrm{step}} = 18`, indexed by the number $`D` of slots; see
{name}`prop_step'`. -/
theorem prop_step {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 18 t τ D R := by
  obtain ⟨m, R, h⟩ := prop_step' ht hd hτ hτ1
  exact ⟨m + 1, R, by omega, h⟩

end Block

end ConvexISP
