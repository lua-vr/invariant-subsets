/-
`convex-ISP-05.tex`, §6.a: Proposition 6.3 (`prop:R2`, "Two half-spaces").

The proof is done in a real inner product space `V` (the paper's `H_ℝ`) and then transferred to
`H = H_ℝ ⊕ iH_ℝ`. Steps 1-4 of the paper are followed, with one reparametrisation: instead of the
unit vectors `e_θ = (cos θ, sin θ)` and the finite exceptional set `Z ⊂ [0, 2π)` we use all
`e = (s, t) ∈ ℝ²` (the element of `E` is then `(s + it) u` instead of `e^{iθ} u`), because the
relation of Step 2 holds trivially where `w_1` or `w_2` vanishes. The statement with `θ` is recovered
in `two_half_theta`.
-/
import Convex.RealForms

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConvexISP

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Step 2, independent case: if the Gram determinant of `a, b` is not zero, the map
`u ↦ (⟨u,a⟩, ⟨u,b⟩)` from `span{a,b}` to `ℝ²` is onto. -/
lemma gram_solve (a b : V) (hD : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 ≠ 0) (s t : ℝ) :
    ∃ u : V, ⟪u, a⟫_ℝ = s ∧ ⟪u, b⟫_ℝ = t := by
  set D := ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 with hDdef
  refine ⟨((s * ‖b‖ ^ 2 - t * ⟪a, b⟫_ℝ) / D) • a + ((t * ‖a‖ ^ 2 - s * ⟪a, b⟫_ℝ) / D) • b, ?_, ?_⟩
  · rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm a b]
    simp only [conj_trivial]
    field_simp
    rw [hDdef]; ring
  · rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    rw [hDdef]; ring

/-- Step 2 of the proof of Proposition 6.3: if `⟨u,a⟩ > c₁`, `⟨u,b⟩ > c₂` has no solution `u`,
then `b = -α a` with `α > 0` when `a, b ≠ 0`; in the form `‖b‖ a + ‖a‖ b = 0`, which also holds if
`a = 0` or `b = 0`. -/
lemma neg_coll (a b : V) (c₁ c₂ : ℝ) (hno : ¬∃ u : V, c₁ < ⟪u, a⟫_ℝ ∧ c₂ < ⟪u, b⟫_ℝ) :
    ‖b‖ • a + ‖a‖ • b = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hD : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 = 0 := by
    by_contra hD
    obtain ⟨u, h1, h2⟩ := gram_solve a b hD (c₁ + 1) (c₂ + 1)
    exact hno ⟨u, by linarith, by linarith⟩
  have h' : ⟪a, b⟫_ℝ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by linear_combination -hD
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
  · -- `b = β a` with `β > 0`: `u = s a` for large `s`
    exfalso
    apply hno
    refine ⟨(max (c₁ / ‖a‖ ^ 2) (c₂ / (‖a‖ * ‖b‖)) + 1) • a, ?_, ?_⟩
    · rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have := le_max_left (c₁ / ‖a‖ ^ 2) (c₂ / (‖a‖ * ‖b‖))
      have hp : 0 < ‖a‖ ^ 2 := by positivity
      rw [div_le_iff₀ hp] at this
      nlinarith
    · rw [inner_smul_left, h1]
      simp only [conj_trivial]
      have := le_max_right (c₁ / ‖a‖ ^ 2) (c₂ / (‖a‖ * ‖b‖))
      have hp : 0 < ‖a‖ * ‖b‖ := by positivity
      rw [div_le_iff₀ hp] at this
      nlinarith
  · have h2 : ⟪a, -b⟫_ℝ = ‖a‖ * ‖-b‖ := by rw [inner_neg_right, h1, norm_neg]; ring
    have := (inner_eq_norm_mul_iff_real).1 h2
    rw [norm_neg, smul_neg] at this
    rw [this]; simp

/-- Step 3 of the proof of Proposition 6.3 (`eq:neg-coll` implies `Φ₂ = -α Φ₁` with a constant
`α > 0`), for linear maps `Φ₁, Φ₂ ≠ 0` on any real vector space `W` (the paper has `W = ℝ²`).
The case "`Φ₁ f`, `Φ₁ e₀` independent" is the paper's argument with three eigenvectors
(`e₀`, `f`, `e₀ + f`), and the kernel statement `hK` replaces the comparison of the two arcs in the
rank one case. -/
lemma neg_coll_const {W : Type*} [AddCommGroup W] [Module ℝ W] (Φ₁ Φ₂ : W →ₗ[ℝ] V)
    (h₁ : Φ₁ ≠ 0) (h₂ : Φ₂ ≠ 0) (hH : ∀ e, ‖Φ₂ e‖ • Φ₁ e + ‖Φ₁ e‖ • Φ₂ e = 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ e, Φ₂ e = -(α • Φ₁ e) := by
  -- the relation, solved for `Φ₂ e`
  have hrel : ∀ (Ψ₁ Ψ₂ : W →ₗ[ℝ] V), (∀ e, ‖Ψ₂ e‖ • Ψ₁ e + ‖Ψ₁ e‖ • Ψ₂ e = 0) →
      ∀ e, Ψ₁ e ≠ 0 → Ψ₂ e = -((‖Ψ₂ e‖ / ‖Ψ₁ e‖) • Ψ₁ e) := by
    intro Ψ₁ Ψ₂ h e he
    have hn : ‖Ψ₁ e‖ ≠ 0 := norm_ne_zero_iff.2 he
    have h1 : ‖Ψ₁ e‖ • Ψ₂ e = -(‖Ψ₂ e‖ • Ψ₁ e) := eq_neg_of_add_eq_zero_right (h e)
    calc Ψ₂ e = ‖Ψ₁ e‖⁻¹ • (‖Ψ₁ e‖ • Ψ₂ e) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
      _ = -((‖Ψ₂ e‖ / ‖Ψ₁ e‖) • Ψ₁ e) := by rw [h1, smul_neg, smul_smul, div_eq_inv_mul]
  -- the kernel of `Φ₁` is contained in the kernel of `Φ₂`
  have hK : ∀ (Ψ₁ Ψ₂ : W →ₗ[ℝ] V), Ψ₁ ≠ 0 → (∀ e, ‖Ψ₂ e‖ • Ψ₁ e + ‖Ψ₁ e‖ • Ψ₂ e = 0) →
      ∀ k, Ψ₁ k = 0 → Ψ₂ k = 0 := by
    intro Ψ₁ Ψ₂ hΨ h k hk
    obtain ⟨e, he⟩ : ∃ e, Ψ₁ e ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΨ (LinearMap.ext hall)
    set A := Ψ₁ e with hA
    have hAt : ∀ t : ℝ, Ψ₁ (e + t • k) = A := by intro t; simp [hk, hA]
    -- `⟨Ψ₂ e, A⟩ + t ⟨Ψ₂ k, A⟩ ≤ 0` for all `t`
    have hle : ∀ t : ℝ, ⟪Ψ₂ e, A⟫_ℝ + t * ⟪Ψ₂ k, A⟫_ℝ ≤ 0 := by
      intro t
      have h1 := hrel Ψ₁ Ψ₂ h (e + t • k) (by rw [hAt]; exact he)
      rw [hAt] at h1
      have h2 : ⟪Ψ₂ (e + t • k), A⟫_ℝ = ⟪Ψ₂ e, A⟫_ℝ + t * ⟪Ψ₂ k, A⟫_ℝ := by
        rw [map_add, map_smul, inner_add_left, inner_smul_left]; simp
      rw [← h2, h1, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have : 0 ≤ ‖Ψ₂ (e + t • k)‖ / ‖A‖ * ‖A‖ ^ 2 := by positivity
      linarith
    have hin : ⟪Ψ₂ k, A⟫_ℝ = 0 := by
      by_contra hne
      have := hle ((1 - ⟪Ψ₂ e, A⟫_ℝ) / ⟪Ψ₂ k, A⟫_ℝ)
      rw [div_mul_cancel₀ _ hne] at this
      linarith
    -- `Ψ₂ k` is a multiple of `A`
    have e0 := hrel Ψ₁ Ψ₂ h e he
    have e1 := hrel Ψ₁ Ψ₂ h (e + (1 : ℝ) • k) (by rw [hAt]; exact he)
    rw [hAt, map_add, map_smul, one_smul] at e1
    have hk2 : Ψ₂ k = ((‖Ψ₂ e‖ / ‖A‖) - (‖Ψ₂ e + Ψ₂ k‖ / ‖A‖)) • A := by
      have e0' : Ψ₂ e = -((‖Ψ₂ e‖ / ‖A‖) • A) := e0
      rw [sub_smul]
      calc Ψ₂ k = (Ψ₂ e + Ψ₂ k) - Ψ₂ e := by abel
        _ = -((‖Ψ₂ e + Ψ₂ k‖ / ‖A‖) • A) - -((‖Ψ₂ e‖ / ‖A‖) • A) :=
          congrArg₂ (· - ·) e1 e0'
        _ = _ := by abel
    rw [hk2, inner_smul_left, real_inner_self_eq_norm_sq] at hin
    simp only [conj_trivial] at hin
    have hA2 : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 he)
    rw [hk2, (mul_eq_zero.1 hin).resolve_right hA2, zero_smul]
  have hH' : ∀ e, ‖Φ₁ e‖ • Φ₂ e + ‖Φ₂ e‖ • Φ₁ e = 0 := fun e => by rw [add_comm]; exact hH e
  obtain ⟨e₀, he₀⟩ : ∃ e, Φ₁ e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h₁ (LinearMap.ext hall)
  have he₀' : Φ₂ e₀ ≠ 0 := fun h0 => he₀ (hK Φ₂ Φ₁ h₂ hH' e₀ h0)
  refine ⟨‖Φ₂ e₀‖ / ‖Φ₁ e₀‖, div_pos (norm_pos_iff.2 he₀') (norm_pos_iff.2 he₀), fun f => ?_⟩
  set α₀ := ‖Φ₂ e₀‖ / ‖Φ₁ e₀‖ with hα₀
  have r0 : Φ₂ e₀ = -(α₀ • Φ₁ e₀) := hrel Φ₁ Φ₂ hH e₀ he₀
  by_cases hdep : ∃ c : ℝ, Φ₁ f = c • Φ₁ e₀
  · obtain ⟨c, hc⟩ := hdep
    have hker : Φ₁ (f - c • e₀) = 0 := by rw [map_sub, map_smul, hc, sub_self]
    have := hK Φ₁ Φ₂ h₁ hH _ hker
    rw [map_sub, map_smul, sub_eq_zero] at this
    rw [this, r0, hc, smul_neg, smul_comm]
  · push Not at hdep
    have hf : Φ₁ f ≠ 0 := fun h0 => hdep 0 (by rw [h0, zero_smul])
    have hef : Φ₁ (e₀ + f) ≠ 0 := fun h0 => hdep (-1) (by
      rw [map_add] at h0
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right h0)
    have rf := hrel Φ₁ Φ₂ hH f hf
    have ref := hrel Φ₁ Φ₂ hH (e₀ + f) hef
    set αf := ‖Φ₂ f‖ / ‖Φ₁ f‖
    set α' := ‖Φ₂ (e₀ + f)‖ / ‖Φ₁ (e₀ + f)‖
    rw [map_add, map_add, r0, rf] at ref
    have hlin : (αf - α') • Φ₁ f = (α' - α₀) • Φ₁ e₀ := by
      have : (αf - α') • Φ₁ f - (α' - α₀) • Φ₁ e₀
          = -(-(α₀ • Φ₁ e₀) + -(αf • Φ₁ f)) + -(α' • (Φ₁ e₀ + Φ₁ f)) := by
        simp only [sub_smul, smul_add]; abel
      rw [← sub_eq_zero, this, ← ref]; abel
    have h1 : αf = α' := by
      by_contra hne
      have hne' : αf - α' ≠ 0 := sub_ne_zero.2 hne
      apply hdep ((αf - α')⁻¹ * (α' - α₀))
      rw [mul_smul, ← hlin, smul_smul, inv_mul_cancel₀ hne', one_smul]
    rw [h1, sub_self, zero_smul] at hlin
    have h2 : α' = α₀ := by
      rcases smul_eq_zero.1 hlin.symm with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h he₀
    rw [rf, h1, h2]

/-- Proposition 6.3 (`prop:R2`), real form (`eq:two-half` with `(s, t)` in place of `e_θ`):
if `(p_k, q_k) ≠ 0` and the two conditions `⟨p,p_k⟩ + ⟨q,q_k⟩ > c_k` have a common solution
`(p, q)`, there are `s, t ∈ ℝ` and `u` with `⟨u, s p_k + t q_k⟩ > c_k`, `k = 1, 2`. -/
theorem two_half (p₁ q₁ p₂ q₂ : V) (c₁ c₂ : ℝ) (h₁ : ¬(p₁ = 0 ∧ q₁ = 0))
    (h₂ : ¬(p₂ = 0 ∧ q₂ = 0))
    (hne : ∃ p q : V, c₁ < ⟪p, p₁⟫_ℝ + ⟪q, q₁⟫_ℝ ∧ c₂ < ⟪p, p₂⟫_ℝ + ⟪q, q₂⟫_ℝ) :
    ∃ (s t : ℝ) (u : V), c₁ < ⟪u, s • p₁ + t • q₁⟫_ℝ ∧ c₂ < ⟪u, s • p₂ + t • q₂⟫_ℝ := by
  by_contra hno
  push Not at hno
  let Φ : V → V → (ℝ × ℝ →ₗ[ℝ] V) := fun p q =>
    (LinearMap.fst ℝ ℝ ℝ).smulRight p + (LinearMap.snd ℝ ℝ ℝ).smulRight q
  have hΦ : ∀ p q (e : ℝ × ℝ), Φ p q e = e.1 • p + e.2 • q := fun p q e => rfl
  have hΦ0 : ∀ p q, ¬(p = 0 ∧ q = 0) → Φ p q ≠ 0 := by
    intro p q hpq h0
    apply hpq
    constructor
    · have := hΦ p q (1, 0); rw [h0] at this; simpa using this.symm
    · have := hΦ p q (0, 1); rw [h0] at this; simpa using this.symm
  have hH : ∀ e, ‖Φ p₂ q₂ e‖ • Φ p₁ q₁ e + ‖Φ p₁ q₁ e‖ • Φ p₂ q₂ e = 0 := by
    intro e
    apply neg_coll _ _ c₁ c₂
    rintro ⟨u, hu1, hu2⟩
    exact absurd hu2 (not_lt.2 (hno e.1 e.2 u hu1))
  obtain ⟨α, hα, hαe⟩ := neg_coll_const (Φ p₁ q₁) (Φ p₂ q₂) (hΦ0 _ _ h₁) (hΦ0 _ _ h₂) hH
  have hp : p₂ = -(α • p₁) := by simpa [hΦ] using hαe (1, 0)
  have hq : q₂ = -(α • q₁) := by simpa [hΦ] using hαe (0, 1)
  -- Step 4
  obtain ⟨p, q, hm1, hm2⟩ := hne
  set m := ⟪p, p₁⟫_ℝ + ⟪q, q₁⟫_ℝ with hm
  have hm2' : c₂ < -(α * m) := by
    rw [hp, hq] at hm2
    simp only [inner_neg_right, inner_smul_right] at hm2
    rw [hm]; linarith
  obtain ⟨e, he⟩ : ∃ e, Φ p₁ q₁ e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΦ0 _ _ h₁ (LinearMap.ext hall)
  set A := Φ p₁ q₁ e with hA
  have hA2 : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 he)
  have hu : ⟪(m / ‖A‖ ^ 2) • A, A⟫_ℝ = m := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [div_mul_cancel₀ _ hA2]
  have h2 := hno e.1 e.2 ((m / ‖A‖ ^ 2) • A) (by rw [← hΦ, ← hA, hu]; exact hm1)
  rw [← hΦ, hαe, ← hA, inner_neg_right, inner_smul_right, hu] at h2
  linarith

/-- Proposition 6.3, `eq:two-half` as in the paper: there are `θ ∈ ℝ` and `u` with
`⟨u, w_k(θ)⟩ > c_k`, where `w_k(θ) = cos θ p_k + sin θ q_k`. -/
theorem two_half_theta (p₁ q₁ p₂ q₂ : V) (c₁ c₂ : ℝ) (h₁ : ¬(p₁ = 0 ∧ q₁ = 0))
    (h₂ : ¬(p₂ = 0 ∧ q₂ = 0))
    (hne : ∃ p q : V, c₁ < ⟪p, p₁⟫_ℝ + ⟪q, q₁⟫_ℝ ∧ c₂ < ⟪p, p₂⟫_ℝ + ⟪q, q₂⟫_ℝ) :
    ∃ (θ : ℝ) (u : V), c₁ < ⟪u, Real.cos θ • p₁ + Real.sin θ • q₁⟫_ℝ ∧
      c₂ < ⟪u, Real.cos θ • p₂ + Real.sin θ • q₂⟫_ℝ := by
  obtain ⟨s, t, u, hu1, hu2⟩ := two_half p₁ q₁ p₂ q₂ c₁ c₂ h₁ h₂ hne
  set z : ℂ := ⟨s, t⟩ with hz
  have hs : s = ‖z‖ * Real.cos z.arg := by rw [Complex.norm_mul_cos_arg]
  have ht : t = ‖z‖ * Real.sin z.arg := by rw [Complex.norm_mul_sin_arg]
  refine ⟨z.arg, ‖z‖ • u, ?_, ?_⟩
  · rw [inner_smul_left, conj_trivial, ← inner_smul_right, smul_add, smul_smul, smul_smul, ← hs, ← ht]
    exact hu1
  · rw [inner_smul_left, conj_trivial, ← inner_smul_right, smul_add, smul_smul, smul_smul, ← hs, ← ht]
    exact hu2

end Abstract

section Transfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] {HR : Submodule ℝ H}

omit [IsScalarTower ℝ ℂ H] in
/-- `Re ⟨c u, a + i b⟩ = Re c ⟨u,a⟩ + Im c ⟨u,b⟩` for `a, b, u ∈ H_ℝ` (the displayed formula before
`eq:two-half`, with `c = e^{iθ}`). -/
lemma IsRealStr.re_inner_smul (h : IsRealStr HR) {a b x : H} (ha : a ∈ HR) (hb : b ∈ HR)
    (hx : x ∈ HR) (c : ℂ) :
    (⟪a + Complex.I • b, c • x⟫_ℂ).re = c.re * (⟪a, x⟫_ℂ).re + c.im * (⟪b, x⟫_ℂ).re := by
  rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_right, h.inner_eq ha hx,
    h.inner_eq hb hx]
  simp only [Complex.conj_I, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

omit [IsScalarTower ℝ ℂ H] in
lemma IsRealStr.re_inner_add (h : IsRealStr HR) {a b x y : H} (ha : a ∈ HR) (hb : b ∈ HR)
    (hx : x ∈ HR) (hy : y ∈ HR) :
    (⟪a + Complex.I • b, x + Complex.I • y⟫_ℂ).re = (⟪a, x⟫_ℂ).re + (⟪b, y⟫_ℂ).re := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.inner_eq ha hx, h.inner_eq hb hx, h.inner_eq ha hy, h.inner_eq hb hy]
  simp

/-- Proposition 6.3 (`prop:R2`, two half-spaces): for `H`, `H_ℝ`, `E` as in Proposition 6.2, `E`
meets every non-empty intersection `W₁ ∩ W₂` of two open real half-spaces
`W_k = {v : Re ⟨v, y_k⟩ > c_k}`, `y_k ≠ 0`, `c_k ∈ ℝ`.
(The hypothesis `dim H_ℝ ≥ 2` of Proposition 6.2 is not used.) -/
theorem realCone_meets_two (h : IsRealStr HR) (y₁ y₂ : H) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (c₁ c₂ : ℝ) (hne : (halfSpace y₁ c₁ ∩ halfSpace y₂ c₂).Nonempty) :
    (realCone HR ∩ (halfSpace y₁ c₁ ∩ halfSpace y₂ c₂)).Nonempty := by
  obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := h.exists_decomp y₁
  obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := h.exists_decomp y₂
  obtain ⟨v, hv1, hv2⟩ := hne
  obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp v
  rw [mem_halfSpace, h.re_inner_add hp₁ hq₁ hp hq] at hv1
  rw [mem_halfSpace, h.re_inner_add hp₂ hq₂ hp hq] at hv2
  have h₁ : ¬(p₁ = 0 ∧ q₁ = 0) := by rintro ⟨rfl, rfl⟩; simp at hy₁
  have h₂ : ¬(p₂ = 0 ∧ q₂ = 0) := by rintro ⟨rfl, rfl⟩; simp at hy₂
  let _ := realIP (H := H)
  have hR : ∀ a b : H, ⟪a, b⟫_ℝ = (⟪a, b⟫_ℂ).re := fun _ _ => rfl
  obtain ⟨s, t, u, hu1, hu2⟩ := two_half p₁ q₁ p₂ q₂ c₁ c₂ h₁ h₂
    ⟨p, q, by rw [real_inner_comm, real_inner_comm q₁, hR, hR]; exact hv1,
      by rw [real_inner_comm, real_inner_comm q₂, hR, hR]; exact hv2⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := h.exists_decomp u
  have key : ∀ a ∈ HR, ∀ b ∈ HR, ⟪u₁ + Complex.I • u₂, s • a + t • b⟫_ℝ
      = (⟪a + Complex.I • b, (⟨s, t⟩ : ℂ) • u₁⟫_ℂ).re := by
    intro a ha b hb
    have e1 : (⟪u₁, a⟫_ℂ).re = (⟪a, u₁⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) u₁ a
    have e2 : (⟪u₁, b⟫_ℂ).re = (⟪b, u₁⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) u₁ b
    rw [h.re_inner_smul ha hb hu₁, hR, inner_add_left, inner_smul_left,
      h.inner_eq hu₂ (HR.add_mem (HR.smul_mem s ha) (HR.smul_mem t hb)),
      RCLike.real_smul_eq_coe_smul (K := ℂ) s, RCLike.real_smul_eq_coe_smul (K := ℂ) t,
      inner_add_right, inner_smul_right, inner_smul_right, h.inner_eq hu₁ ha, h.inner_eq hu₁ hb,
      e1, e2]
    simp
  rw [key p₁ hp₁ q₁ hq₁] at hu1
  rw [key p₂ hp₂ q₂ hq₂] at hu2
  exact ⟨_, ⟨_, u₁, hu₁, rfl⟩, hu1, hu2⟩

end Transfer

end ConvexISP
