/-
`convex-ISP-05.tex`, §6.a: Proposition 6.3 (`prop:R2`, "Two half-spaces").
-/
import Convex.RealForms

open Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConvexISP

section Abstract

/-- The core of the proof of Proposition 6.3, for $`A = L|_{H_\mathbb{R}}` and
$`B = L(i\,\cdot)|_{H_\mathbb{R}}`: every vector of $`\operatorname{range}A + \operatorname{range}B`
is $`sAu + tBu` for some $`u` and $`s, t \in \mathbb{R}`. If neither range contains the other, both
are lines, since the target has dimension at most two; a vector space is not the union of two
proper subspaces, so some $`u` has $`Au \ne 0` and $`Bu \ne 0`, and these vectors span the two
lines. -/
@[blueprint]
lemma exists_eq_smul_add_smul {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (hW : finrank ℝ W ≤ 2) (A B : U →ₗ[ℝ] W) {w : W}
    (hw : w ∈ LinearMap.range A ⊔ LinearMap.range B) :
    ∃ (u : U) (s t : ℝ), w = s • A u + t • B u := by
  by_cases hBA : LinearMap.range B ≤ LinearMap.range A
  · obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 (sup_le le_rfl hBA hw)
    exact ⟨u, 1, 0, by simp⟩
  by_cases hAB : LinearMap.range A ≤ LinearMap.range B
  · obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 (sup_le hAB le_rfl hw)
    exact ⟨u, 0, 1, by simp⟩
  -- a range which is a proper subspace of `range A ⊔ range B` is the line spanned by any of its
  -- non-zero vectors
  have hline : ∀ (C : U →ₗ[ℝ] W) (D : Submodule ℝ W), LinearMap.range C < D →
      ∀ u, C u ≠ 0 → LinearMap.range C = ℝ ∙ C u := by
    intro C D hCD u hu
    have h1 := Submodule.finrank_lt_finrank_of_lt hCD
    have h2 := Submodule.finrank_le D
    refine (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range_self C u)) ?_).symm
    rw [finrank_span_singleton hu]
    omega
  have hne : ∀ C : U →ₗ[ℝ] W, LinearMap.range C ≠ ⊥ → ∃ x, C x ≠ 0 := fun C hC => by
    by_contra! h0
    exact hC (LinearMap.range_eq_bot.2 (LinearMap.ext h0))
  obtain ⟨x, hx⟩ := hne A fun h0 => hAB (h0 ▸ bot_le)
  obtain ⟨y, hy⟩ := hne B fun h0 => hBA (h0 ▸ bot_le)
  -- `ker A ∪ ker B ≠ U`
  obtain ⟨u, hAu, hBu⟩ : ∃ u, A u ≠ 0 ∧ B u ≠ 0 := by
    by_cases h1 : B x = 0
    · by_cases h2 : A y = 0
      · exact ⟨x + y, by simpa [h2] using hx, by simpa [h1] using hy⟩
      · exact ⟨y, h2, hy⟩
    · exact ⟨x, hx, h1⟩
  obtain ⟨_, h1, _, h2, rfl⟩ := Submodule.mem_sup.1 hw
  rw [hline A _ (left_lt_sup.2 hBA) u hAu, Submodule.mem_span_singleton] at h1
  rw [hline B _ (right_lt_sup.2 hAB) u hBu, Submodule.mem_span_singleton] at h2
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, rfl⟩ := h2
  exact ⟨u, s, t, rfl⟩

end Abstract

section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] {HR : Submodule ℝ H}

/-- Two half-spaces. Let $`H`, $`H_\mathbb{R}` and $`E` be as in Proposition 6.2. Then $`E` meets
every non-empty intersection $`W_1 \cap W_2` of two open real half-spaces
$`W_k = \{v \in H : \operatorname{Re}\langle v, y_k\rangle > c_k\}`, where $`y_k \ne 0` and
$`c_k \in \mathbb{R}`.

The hypotheses $`y_k \ne 0` and $`\dim H_\mathbb{R} \ge 2` are not needed. -/
@[blueprint "prop:R2"]
theorem realCone_meets_two (h : IsRealStr HR) (y₁ y₂ : H) (c₁ c₂ : ℝ)
    (hne : (halfSpace y₁ c₁ ∩ halfSpace y₂ c₂).Nonempty) :
    (realCone HR ∩ (halfSpace y₁ c₁ ∩ halfSpace y₂ c₂)).Nonempty := by
  let L : H →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => ((⟪y₁, v⟫_ℂ).re, (⟪y₂, v⟫_ℂ).re)
      map_add' := fun v w => by simp [inner_add_right]
      map_smul' := fun r v => by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v, inner_smul_right, inner_smul_right]
        simp }
  have hL : ∀ v v', L v = L v' → v ∈ halfSpace y₁ c₁ ∩ halfSpace y₂ c₂ →
      v' ∈ halfSpace y₁ c₁ ∩ halfSpace y₂ c₂ := by
    intro v v' hvv' hv
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hvv'
    simp only [mem_inter_iff, mem_halfSpace] at hv ⊢
    rw [← hvv'.1, ← hvv'.2]
    exact hv
  -- multiplication by `i`, as a real-linear map
  let J : H →ₗ[ℝ] H := (Complex.I • LinearMap.id : H →ₗ[ℂ] H).restrictScalars ℝ
  obtain ⟨v, hv⟩ := hne
  obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp v
  obtain ⟨u, s, t, hst⟩ := exists_eq_smul_add_smul (by simp) (L.comp HR.subtype)
    (L.comp (J.comp HR.subtype)) (w := L (p + Complex.I • q))
    (by rw [map_add]; exact Submodule.add_mem_sup ⟨⟨p, hp⟩, rfl⟩ ⟨⟨q, hq⟩, rfl⟩)
  refine ⟨((s : ℂ) + t * Complex.I) • (u : H), ⟨_, u, u.2, rfl⟩, hL _ _ ?_ hv⟩
  have e : ((s : ℂ) + t * Complex.I) • (u : H) = s • (u : H) + t • J u := by
    simp [J, add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hst, e, map_add, map_smul, map_smul]
  rfl

end Transfer

section Obstructions

/-- Proof of Proposition 6.4(a): the lines $`\zeta^k\mathbb{R}`, $`k < m`, do not cover
$`\mathbb{C}`, since a real vector space is not a finite union of proper subspaces. So some
$`\gamma` has $`\operatorname{Im}(\gamma\zeta^k) \ne 0` for all $`k < m`. -/
lemma exists_im_mul_pow_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) (m : ℕ) :
    ∃ γ : ℂ, ∀ k < m, (γ * ζ ^ k).im ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ k : Fin m, ((ℝ ∙ (ζ ^ (k : ℕ))⁻¹ : Submodule ℝ ℂ) : Set ℂ) = univ := by
    refine eq_univ_of_forall fun γ => ?_
    obtain ⟨k, hk, him⟩ := hcon γ
    refine mem_iUnion.2 ⟨⟨k, hk⟩, Submodule.mem_span_singleton.2 ⟨(γ * ζ ^ k).re, ?_⟩⟩
    have e : ((γ * ζ ^ k).re : ℂ) = γ * ζ ^ k := Complex.ext (by simp) (by simp [him])
    rw [Complex.real_smul, e, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζ), mul_one]
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  have h1 := finrank_span_singleton (K := ℝ) (inv_ne_zero (pow_ne_zero (k : ℕ) hζ))
  rw [hk, finrank_top, Complex.finrank_real_complex] at h1
  exact absurd h1 (by norm_num)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  {HR : Submodule ℝ H}

/-- Proposition 6.4(a): let $`H = H_\mathbb{R} \oplus iH_\mathbb{R} \ne \{0\}` and let $`B` map
$`H_\mathbb{R}` into itself. If $`\lambda \ne 0` and $`\lambda/|\lambda|` is a root of unity, then
$`\lambda B` does not have $`(R_2)`: for non-zero $`x, a \in H_\mathbb{R}`, the numbers
$`\langle (\lambda B)^n x, a\rangle` lie on finitely many lines through $`0`, and an open sector
avoiding them gives two half-spaces whose intersection the orbit of $`x` misses. Here the sector is
$`\{z : \varepsilon\operatorname{Re}(\gamma z) > |\operatorname{Im}(\gamma z)|\}` with $`a = x`. -/
@[blueprint]
theorem not_hasR_two_of_root [Nontrivial H] (h : IsRealStr HR) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ HR, B x ∈ HR) {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ} (hm : 0 < m)
    (hroot : (lam / (‖lam‖ : ℂ)) ^ m = 1) : ¬HasR (lam • B) 2 := by
  intro hR
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ HR, x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp z
    by_cases hp0 : p = 0
    · refine ⟨q, hq, ?_⟩
      rintro rfl
      simp [hp0] at hz
    · exact ⟨p, hp, hp0⟩
  have hBpow : ∀ n : ℕ, (B ^ n) x ∈ HR := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ']; exact hB _ ih
  set ζ : ℂ := lam / (‖lam‖ : ℂ) with hζ
  have hnorm0 : (‖lam‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hlam
  have hζ0 : ζ ≠ 0 := div_ne_zero hlam hnorm0
  have hlamζ : lam = (‖lam‖ : ℂ) * ζ := by rw [hζ, mul_div_cancel₀ _ hnorm0]
  obtain ⟨γ, hγ⟩ := exists_im_mul_pow_ne_zero hζ0 m
  have hγ0 : γ ≠ 0 := fun h0 => hγ 0 hm (by simp [h0])
  set s : ℕ → ℝ := fun k => (γ * ζ ^ k).re with hs
  set u : ℕ → ℝ := fun k => (γ * ζ ^ k).im with hu
  have hpos : ∀ k < m, 0 < |u k| / (|s k| + 1) := fun k hk =>
    div_pos (abs_pos.2 (hγ k hk)) (by positivity)
  set ε := (Finset.range m).inf' ⟨0, Finset.mem_range.2 hm⟩ (fun k => |u k| / (|s k| + 1))
    with hεdef
  have hε0 : 0 < ε := (Finset.lt_inf'_iff _).2 fun k hk => hpos k (Finset.mem_range.1 hk)
  have hε : ∀ k < m, ε * |s k| < |u k| := by
    intro k hk
    have h1 : ε ≤ |u k| / (|s k| + 1) := Finset.inf'_le _ (Finset.mem_range.2 hk)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hre : ∀ (β : ℂ) (v : H), (⟪(starRingEnd ℂ β) • x, v⟫_ℂ).re = (β * ⟪x, v⟫_ℂ).re := by
    intro β v
    rw [inner_smul_left, Complex.conj_conj]
  set y : Fin 2 → H := ![(starRingEnd ℂ ((ε + Complex.I) * γ)) • x,
    (starRingEnd ℂ ((ε - Complex.I) * γ)) • x] with hy
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j
    fin_cases j <;> simp [y, hx0, hγ0, Complex.ext_iff]
  have hxx : ⟪x, (γ⁻¹ / ((‖x‖ : ℂ) ^ 2)) • x⟫_ℂ = γ⁻¹ := by
    have hxn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    field_simp
    norm_cast
  have hne : (⋂ j, halfSpace (y j) ((![0, 0] : Fin 2 → ℝ) j)).Nonempty := by
    refine ⟨(γ⁻¹ / ((‖x‖ : ℂ) ^ 2)) • x, mem_iInter.2 fun j => ?_⟩
    rw [mem_halfSpace]
    fin_cases j
    · show (0 : ℝ) < (⟪(starRingEnd ℂ ((ε + Complex.I) * γ)) • x, _⟫_ℂ).re
      rw [hre, hxx, mul_assoc, mul_inv_cancel₀ hγ0, mul_one]
      simpa using hε0
    · show (0 : ℝ) < (⟪(starRingEnd ℂ ((ε - Complex.I) * γ)) • x, _⟫_ℂ).re
      rw [hre, hxx, mul_assoc, mul_inv_cancel₀ hγ0, mul_one]
      simpa using hε0
  obtain ⟨v, ⟨n, rfl⟩, hv⟩ := hR x hx0 y ![0, 0] hy0 hne
  have hv0 := mem_iInter.1 hv 0
  have hv1 := mem_iInter.1 hv 1
  simp only [y, mem_halfSpace, hre, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
  set k := n % m with hk
  set r : ℝ := (⟪x, (B ^ n) x⟫_ℂ).re with hr
  have hrr : ⟪x, (B ^ n) x⟫_ℂ = r := h.inner_eq hx (hBpow n)
  have hζn : ζ ^ n = ζ ^ k := by
    conv_lhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hroot, one_pow, mul_one]
  set ρ : ℝ := ‖lam‖ ^ n * r with hρ
  have hz : γ * ⟪x, ((lam • B) ^ n) x⟫_ℂ = (ρ : ℂ) * (γ * ζ ^ k) := by
    rw [smul_pow, smul_apply, inner_smul_right, hrr, hlamζ, mul_pow, hζn,
      hρ]
    push_cast
    ring
  have e1 : ((ε + Complex.I) * γ * ⟪x, ((lam • B) ^ n) x⟫_ℂ).re = ρ * (ε * s k - u k) := by
    rw [mul_assoc, hz]
    simp only [hs, hu, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have e2 : ((ε - Complex.I) * γ * ⟪x, ((lam • B) ^ n) x⟫_ℂ).re = ρ * (ε * s k + u k) := by
    rw [mul_assoc, hz]
    simp only [hs, hu, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [e1] at hv0
  rw [e2] at hv1
  have hkm := hε k (Nat.mod_lt _ hm)
  have hprod : 0 < ρ ^ 2 * ((ε * s k) ^ 2 - u k ^ 2) := by
    have := mul_pos hv0 hv1
    linarith [show ρ * (ε * s k - u k) * (ρ * (ε * s k + u k)) =
      ρ ^ 2 * ((ε * s k) ^ 2 - u k ^ 2) by ring]
  have hsq : (ε * s k) ^ 2 < u k ^ 2 := by
    rw [← sq_abs (u k), ← sq_abs (ε * s k), abs_mul, abs_of_pos hε0]
    exact pow_lt_pow_left₀ hkm (by positivity) two_ne_zero
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) (by linarith : (ε * s k) ^ 2 - u k ^ 2 ≤ 0)
  linarith

/-- The probabilistic step of Proposition 6.4(b): if $`u_n \ne 0` and $`\|u_n\|` grows
geometrically, there are $`y \in H` and $`\delta > 0` with
$`|\operatorname{Re}\langle u_n, y\rangle| \ge \delta` for all $`n`.

Not formalized. The proof in the paper: $`a_n = \|u_n\|^{-1/2}` is summable. For independent random
variables $`\xi_n` uniformly distributed in $`[-1, 1]`, put
$`y = \sum_n a_n\xi_n u_n/\|u_n\|`. Conditioning on $`(\xi_k)_{k \ne n}` gives
$`\operatorname{Re}\langle u_n, y\rangle = \beta + \xi_n/a_n` with $`\beta` fixed, so
$`|\operatorname{Re}\langle u_n, y\rangle| < \delta` has probability at most $`\delta a_n`; choose
$`\delta\sum_n a_n < 1`. -/
@[blueprint]
theorem exists_forall_le_abs_re_inner {u : ℕ → H} (hu : ∀ n, u n ≠ 0)
    (hgrowth : ∃ c > 0, ∃ q < 1, ∀ᶠ n in atTop, c ≤ q ^ n * ‖u n‖) :
    ∃ y : H, ∃ δ > 0, ∀ n, δ ≤ |(⟪y, u n⟫_ℂ).re| := by
  sorry

/-- Proposition 6.4(b), first assertion: if $`S` is invertible with $`r(S^{-1}) < 1`, then for every
$`x \ne 0` there are $`y` and $`\delta > 0` with $`|\operatorname{Re}\langle S^n x, y\rangle| \ge \delta`
for all $`n \ge 0`. The norms $`\|S^n x\| \ge \|x\|/\|S^{-n}\|` grow geometrically by Gelfand's
formula, and the probabilistic step applies. -/
@[blueprint]
theorem exists_strip_of_inv {S : H →L[ℂ] H} (hS : IsUnit S)
    (hr : gelfandRadius (↑hS.unit⁻¹ : H →L[ℂ] H) < 1) {x : H} (hx : x ≠ 0) :
    ∃ y : H, ∃ δ > 0, ∀ n : ℕ, δ ≤ |(⟪y, (S ^ n) x⟫_ℂ).re| := by
  set T : H →L[ℂ] H := ↑hS.unit⁻¹ with hT
  have hinv : ∀ n : ℕ, T ^ n * S ^ n = 1 := by
    intro n
    have h1 : ((hS.unit⁻¹ ^ n * hS.unit ^ n : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) = 1 := by
      rw [inv_pow, inv_mul_cancel, Units.val_one]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec] using h1
  have hback : ∀ n : ℕ, x = (T ^ n) ((S ^ n) x) := fun n =>
    (congrArg (fun A : H →L[ℂ] H => A x) (hinv n)).symm
  have hu : ∀ n : ℕ, (S ^ n) x ≠ 0 := fun n h0 => hx (by rw [hback n, h0, map_zero])
  obtain ⟨Q, hrQ, hQ1⟩ := exists_between hr
  have hQtop : Q ≠ ⊤ := ne_top_of_lt hQ1
  have hq1 : Q.toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hQ1
  refine exists_forall_le_abs_re_inner hu ⟨‖x‖, norm_pos_iff.2 hx, Q.toReal, hq1, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hrQ, eventually_ge_atTop 1] with n hn hn1
  have h1 : ‖T ^ n‖ ^ (1 / (n : ℝ)) < Q.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hQtop).1 hn
  have h2 : ‖T ^ n‖ ≤ Q.toReal ^ n := by
    have := pow_le_pow_left₀ (by positivity) h1.le n
    rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at this
  calc ‖x‖ = ‖(T ^ n) ((S ^ n) x)‖ := by rw [← hback n]
    _ ≤ ‖T ^ n‖ * ‖(S ^ n) x‖ := (T ^ n).le_opNorm _
    _ ≤ Q.toReal ^ n * ‖(S ^ n) x‖ := by gcongr

/-- Proposition 6.4(b), "in particular": an invertible $`S` with $`r(S^{-1}) < 1` does not have
$`(R_2)`, since the orbit of $`x \ne 0` misses the open strip
$`\{v : |\operatorname{Re}\langle v, y\rangle| < \delta\}`, a non-empty intersection of two open
real half-spaces. -/
@[blueprint]
theorem not_hasR_two_of_inv [Nontrivial H] {S : H →L[ℂ] H} (hS : IsUnit S)
    (hr : gelfandRadius (↑hS.unit⁻¹ : H →L[ℂ] H) < 1) : ¬HasR S 2 := by
  intro hR
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨y, δ, hδ, hy⟩ := exists_strip_of_inv hS hr hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    have := hy 0
    simp at this
    linarith
  obtain ⟨v, ⟨n, rfl⟩, hv⟩ := hR x hx ![y, -y] ![-δ, -δ]
    (by intro j; fin_cases j <;> simp [hy0])
    ⟨0, mem_iInter.2 fun j => by fin_cases j <;> simp [mem_halfSpace, hδ]⟩
  have h0 := mem_iInter.1 hv 0
  have h1 := mem_iInter.1 hv 1
  simp only [mem_halfSpace, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left,
    Complex.neg_re] at h0 h1
  rcases le_abs'.1 (hy n) with h | h <;> linarith

/-- Obstructions to $`(R_2)`. Let $`H` be a complex Hilbert space, $`H \ne \{0\}`.

* (a) Let $`H = H_\mathbb{R} \oplus iH_\mathbb{R}` and let $`B` be an operator on $`H` which maps
  $`H_\mathbb{R}` into itself. If $`\lambda \ne 0` and $`\lambda/|\lambda|` is a root of unity, then
  $`\lambda B` does not have $`(R_2)`.
* (b) Let $`S` be an invertible operator on $`H` with $`r(S^{-1}) < 1`. Then for every $`x \ne 0`
  there are $`y \in H` and $`\delta > 0` such that
  $`|\operatorname{Re}\langle S^n x, y\rangle| \ge \delta` for all $`n \ge 0`. In particular, $`S`
  does not have $`(R_2)`.

The probabilistic step of (b) is `exists_forall_le_abs_re_inner`, which is not formalized. -/
@[blueprint "prop:R2-obstr"]
theorem R2_obstructions [Nontrivial H] :
    (∀ {HR : Submodule ℝ H}, IsRealStr HR → ∀ B : H →L[ℂ] H, (∀ x ∈ HR, B x ∈ HR) →
      ∀ lam : ℂ, lam ≠ 0 → ∀ m : ℕ, 0 < m → (lam / (‖lam‖ : ℂ)) ^ m = 1 →
        ¬HasR (lam • B) 2) ∧
    ∀ (S : H →L[ℂ] H) (hS : IsUnit S), gelfandRadius (↑hS.unit⁻¹ : H →L[ℂ] H) < 1 →
      (∀ x : H, x ≠ 0 → ∃ y : H, ∃ δ > 0, ∀ n : ℕ, δ ≤ |(⟪y, (S ^ n) x⟫_ℂ).re|) ∧
        ¬HasR S 2 :=
  ⟨fun h B hB _ hlam _ hm hroot => not_hasR_two_of_root h B hB hlam hm hroot,
    fun _ hS hr => ⟨fun _ hx => exists_strip_of_inv hS hr hx, not_hasR_two_of_inv hS hr⟩⟩

end Obstructions

end ConvexISP
