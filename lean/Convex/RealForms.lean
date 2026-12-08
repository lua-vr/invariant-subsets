/-
`convex-ISP-05.tex`, §6.a: Proposition 6.2 (`prop:real-forms`, "Real structures").

Encoding of real structures. A complex Hilbert space of the form `H = H_ℝ ⊕ iH_ℝ` (§1.b) is given by
a real subspace `HR : Submodule ℝ H` with `IsRealStr HR`: the inner product is real on `HR`, and
every vector is `x + i y` with `x, y ∈ HR`. (Then `‖x + iy‖² = ‖x‖² + ‖y‖²`, the decomposition is
unique, `HR` is closed, and `H` is the Hilbert space complexification of `HR`. This is the same
predicate as `IsRealForm` of `Convex/TowerReal.lean`; see `Convex/WeakTower.lean`.) No conjugation
is used. "`B` maps `H_ℝ` into itself" is `∀ x ∈ HR, B x ∈ HR`, and `dim H_ℝ ≥ 2` is
`2 ≤ Module.rank ℝ HR`.

The paper's `⟨u, y⟩` (linear in `u`) is Mathlib's `⟪y, u⟫_ℂ`.
-/
import Convex.Weak

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConvexISP

section RealIP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H]

/-- The real inner product `Re ⟨x, y⟩` on `H_rl`, built on the given real normed space structure
of `H` (so that no instance diamond arises). -/
@[reducible] def realIP : InnerProductSpace ℝ H where
  inner x y := (⟪x, y⟫_ℂ).re
  norm_sq_eq_re_inner x := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simpa using this.symm
  conj_inner_symm x y := by
    have := inner_re_symm (𝕜 := ℂ) x y
    simpa using this.symm
  add_left x y z := by simp [inner_add_left]
  smul_left x y r := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
    simp

end RealIP

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Equality in the Cauchy–Schwarz inequality: `p`, `q` are linearly dependent. -/
lemma exists_smul_of_gram_eq_zero (p q : V) (h : ‖p‖ ^ 2 * ‖q‖ ^ 2 = ⟪p, q⟫_ℝ ^ 2) :
    p = 0 ∨ ∃ t : ℝ, q = t • p := by
  by_cases hp : p = 0
  · exact Or.inl hp
  right
  have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have h' : ⟪p, q⟫_ℝ ^ 2 = (‖p‖ * ‖q‖) ^ 2 := by rw [← h]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
  · have := (inner_eq_norm_mul_iff_real).1 h1
    refine ⟨‖q‖ / ‖p‖, ?_⟩
    rw [div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ hp', one_smul]
  · have h2 : ⟪p, -q⟫_ℝ = ‖p‖ * ‖-q‖ := by rw [inner_neg_right, h1, norm_neg]; ring
    have := (inner_eq_norm_mul_iff_real).1 h2
    rw [norm_neg] at this
    refine ⟨-(‖q‖ / ‖p‖), ?_⟩
    rw [neg_smul, div_eq_inv_mul, mul_smul, this, smul_smul, inv_mul_cancel₀ hp', one_smul,
      neg_neg]

end Abstract

section RealStr

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H]

/-- `H = H_ℝ ⊕ iH_ℝ` for a real Hilbert space `H_ℝ` (§1.b): the inner product is real on the real
subspace `HR`, and every vector is `x + i y` with `x, y ∈ HR`. -/
structure IsRealStr (HR : Submodule ℝ H) : Prop where
  inner_im : ∀ x ∈ HR, ∀ y ∈ HR, (⟪x, y⟫_ℂ).im = 0
  exists_decomp : ∀ z : H, ∃ x ∈ HR, ∃ y ∈ HR, z = x + Complex.I • y

/-- The set `E = {c u : c ∈ ℂ, u ∈ H_ℝ}` of Proposition 6.2. -/
def realCone (HR : Submodule ℝ H) : Set H := {v | ∃ c : ℂ, ∃ u ∈ HR, v = c • u}

/-- The intersection of the four open half-spaces of Proposition 6.2:
`Re ⟨v,a⟩ > 0`, `Re ⟨v,a'⟩ > 0`, `Im ⟨v,a⟩ < 0`, `Im ⟨v,a'⟩ > 0`. -/
def fourHalfSpaces (a a' : H) : Set H :=
  {v | 0 < (⟪a, v⟫_ℂ).re ∧ 0 < (⟪a', v⟫_ℂ).re ∧ (⟪a, v⟫_ℂ).im < 0 ∧ 0 < (⟪a', v⟫_ℂ).im}

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- Each of the four sets is an open real half-space, since `Im ⟨v,a⟩ = Re ⟨v, i a⟩`
(end of the proof of Proposition 6.2). -/
lemma fourHalfSpaces_eq (a a' : H) :
    fourHalfSpaces a a' = ⋂ j : Fin 4,
      halfSpace (![a, a', -(Complex.I • a), Complex.I • a'] j) ((fun _ => (0 : ℝ)) j) := by
  ext v
  simp only [fourHalfSpaces, mem_ofPred_eq, mem_iInter, mem_halfSpace, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, inner_neg_left, inner_smul_left, Complex.conj_I,
    neg_mul, neg_neg, Complex.I_mul_re, Complex.neg_re, IsEmpty.forall_iff,
    and_true]
  simp only [Left.neg_pos_iff]

variable {HR : Submodule ℝ H}

omit [IsScalarTower ℝ ℂ H] in
lemma IsRealStr.inner_eq (h : IsRealStr HR) {x y : H} (hx : x ∈ HR) (hy : y ∈ HR) :
    ⟪x, y⟫_ℂ = ((⟪x, y⟫_ℂ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [h.inner_im x hx y hy]

omit [IsScalarTower ℝ ℂ H] in
/-- Proof of Proposition 6.2: invariance of `E` under `cB`. -/
theorem realCone_invariant (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    IsInvariant (c • B) (realCone HR) := by
  rintro _ ⟨_, ⟨c', u, hu, rfl⟩, rfl⟩
  refine ⟨c * c', B u, hB u hu, ?_⟩
  simp [smul_smul, mul_comm]

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- The weakly continuous function `v ↦ ⟨q,b⟩⟨p,b'⟩ - ⟨p,b⟩⟨q,b'⟩` (with `v = p + i q`) of the proof
of Proposition 6.2, written with `⟨p,b⟩ = Re ⟨v,b⟩` and `⟨q,b⟩ = Im ⟨v,b⟩`. -/
def minor (b b' v : H) : ℝ :=
  (⟪b, v⟫_ℂ).im * (⟪b', v⟫_ℂ).re - (⟪b, v⟫_ℂ).re * (⟪b', v⟫_ℂ).im

/-- Proof of Proposition 6.2: `v ∈ E` iff `⟨q,b⟩⟨p,b'⟩ - ⟨p,b⟩⟨q,b'⟩ = 0` for all `b, b' ∈ H_ℝ`. -/
theorem mem_realCone_iff (h : IsRealStr HR) (v : H) :
    v ∈ realCone HR ↔ ∀ b ∈ HR, ∀ b' ∈ HR, minor b b' v = 0 := by
  constructor
  · rintro ⟨c, u, hu, rfl⟩ b hb b' hb'
    unfold minor
    rw [inner_smul_right, inner_smul_right, h.inner_eq hb hu, h.inner_eq hb' hu]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · intro hv
    obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp v
    have key := hv q hq p hp
    unfold minor at key
    have e1 : ⟪q, p + Complex.I • q⟫_ℂ = ((⟪q, p⟫_ℂ).re : ℂ) + Complex.I * ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.inner_eq hq hp]
      simp
    have e2 : ⟪p, p + Complex.I • q⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((⟪p, q⟫_ℂ).re : ℂ) := by
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.inner_eq hp hq]
      simp
    rw [e1, e2] at key
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero, zero_add] at key
    have hsymm : (⟪q, p⟫_ℂ).re = (⟪p, q⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) q p
    rw [hsymm] at key
    let _ := realIP (H := H)
    have hg : ‖p‖ ^ 2 * ‖q‖ ^ 2 = ⟪p, q⟫_ℝ ^ 2 := by
      have : ⟪p, q⟫_ℝ = (⟪p, q⟫_ℂ).re := rfl
      rw [this]; linarith
    rcases exists_smul_of_gram_eq_zero p q hg with rfl | ⟨t, rfl⟩
    · exact ⟨Complex.I, q, hq, by simp⟩
    · refine ⟨1 + Complex.I * t, p, hp, ?_⟩
      rw [add_smul, one_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
lemma isClosed_minor (b b' : H) : IsClosed (toWeakSpace ℂ H '' {v | minor b b' v = 0}) := by
  have h1 : toWeakSpace ℂ H '' {v | minor b b' v = 0}
      = {w : WeakSpace ℂ H |
          (WeakSpace.pairing ℂ H w (innerSL ℂ b)).im * (WeakSpace.pairing ℂ H w (innerSL ℂ b')).re
          - (WeakSpace.pairing ℂ H w (innerSL ℂ b)).re
            * (WeakSpace.pairing ℂ H w (innerSL ℂ b')).im = 0} := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hw
      exact ⟨(toWeakSpace ℂ H).symm w, hw, (toWeakSpace ℂ H).apply_symm_apply w⟩
  rw [h1]
  have c1 := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ H) (innerSL ℂ b)
  have c2 := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ H) (innerSL ℂ b')
  exact isClosed_eq (((Complex.continuous_im.comp c1).mul (Complex.continuous_re.comp c2)).sub
    ((Complex.continuous_re.comp c1).mul (Complex.continuous_im.comp c2))) continuous_const

/-- Proposition 6.2 (`prop:real-forms`): `E` is weakly closed. -/
theorem realCone_weaklyClosed (h : IsRealStr HR) : IsWeaklyClosed (realCone HR) := by
  have h1 : realCone HR = ⋂ b ∈ HR, ⋂ b' ∈ HR, {v | minor b b' v = 0} := by
    ext v
    rw [mem_realCone_iff h]
    simp only [mem_iInter, mem_ofPred_eq]
  unfold IsWeaklyClosed
  rw [h1]
  simp only [image_iInter (toWeakSpace ℂ H).bijective]
  exact isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun b' =>
    isClosed_iInter fun _ => isClosed_minor b b'

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- Proposition 6.2: the vector `a + a' + i(a' - a)` lies in the intersection of the four
half-spaces, for orthonormal `a, a'`. -/
theorem fourHalfSpaces_nonempty {a a' : H} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1)
    (horth : ⟪a, a'⟫_ℂ = 0) : a + a' + Complex.I • (a' - a) ∈ fourHalfSpaces a a' := by
  have horth' : ⟪a', a⟫_ℂ = 0 := inner_eq_zero_symm.1 horth
  have e1 : ⟪a, a + a' + Complex.I • (a' - a)⟫_ℂ = 1 - Complex.I := by
    simp [inner_add_right, inner_sub_right, inner_smul_right, horth, inner_self_eq_norm_sq_to_K,
      ha]
    ring
  have e2 : ⟪a', a + a' + Complex.I • (a' - a)⟫_ℂ = 1 + Complex.I := by
    simp [inner_add_right, inner_sub_right, inner_smul_right, horth', inner_self_eq_norm_sq_to_K,
      ha']
  simp [fourHalfSpaces, e1, e2]

omit [IsScalarTower ℝ ℂ H] in
/-- Proposition 6.2 (`prop:real-forms`): `E` does not meet the intersection of the four open
half-spaces. (Orthonormality of `a, a'` is not used here, only `a, a' ∈ H_ℝ`; it is used for the
non-emptiness, `fourHalfSpaces_nonempty`.) -/
theorem realCone_disjoint_fourHalfSpaces (h : IsRealStr HR) {a a' : H} (ha : a ∈ HR)
    (ha' : a' ∈ HR) : Disjoint (realCone HR) (fourHalfSpaces a a') := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, u, hu, rfl⟩ ⟨h1, h2, h3, h4⟩
  rw [inner_smul_right, h.inner_eq ha hu] at h1 h3
  rw [inner_smul_right, h.inner_eq ha' hu] at h2 h4
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add] at h1 h2 h3 h4
  set r := (⟪a, u⟫_ℂ).re
  set r' := (⟪a', u⟫_ℂ).re
  have k1 : 0 < c.re ^ 2 * (r * r') := by nlinarith [mul_pos h1 h2]
  have k2 : c.im ^ 2 * (r * r') < 0 := by nlinarith [mul_pos (neg_pos.2 h3) h4]
  rcases le_or_gt (r * r') 0 with h0 | h0
  · nlinarith [mul_nonneg (sq_nonneg c.re) (neg_nonneg.2 h0)]
  · nlinarith [mul_nonneg (sq_nonneg c.im) h0.le]

/-- If `dim H_ℝ ≥ 2`, there are orthonormal `a, a' ∈ H_ℝ`. -/
lemma IsRealStr.exists_orthonormal (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR) :
    ∃ a ∈ HR, ∃ a' ∈ HR, ‖a‖ = 1 ∧ ‖a'‖ = 1 ∧ ⟪a, a'⟫_ℂ = 0 := by
  have hnot : ¬Module.rank ℝ HR ≤ 1 := fun h1 => by
    have := hdim.trans h1
    norm_num at this
  rw [rank_le_one_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot 0
  have hx0 : (x : H) ≠ 0 := fun h0 => hx 0 (by rw [smul_zero]; exact (Subtype.ext h0).symm)
  obtain ⟨y, hy⟩ := hnot x
  set g : ℝ := (⟪(x : H), (y : H)⟫_ℂ).re / ‖(x : H)‖ ^ 2 with hg
  have hnx : ‖(x : H)‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  have hz0 : (y : H) - g • (x : H) ≠ 0 := fun h0 =>
    hy g (Subtype.ext (by simpa using (sub_eq_zero.1 h0).symm))
  have hxz : ⟪(x : H), (y : H) - g • (x : H)⟫_ℂ = 0 := by
    rw [inner_sub_right, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      inner_self_eq_norm_sq_to_K, h.inner_eq x.2 y.2, hg]
    have : ((‖(x : H)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnx
    simp only [Complex.coe_algebraMap]
    push_cast
    field_simp
    ring
  refine ⟨‖(x : H)‖⁻¹ • (x : H), HR.smul_mem _ x.2, ‖(y : H) - g • (x : H)‖⁻¹ • ((y : H) - g • (x : H)),
    HR.smul_mem _ (HR.sub_mem y.2 (HR.smul_mem _ x.2)), ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  · rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ) _ (_ - _),
      inner_smul_left, inner_smul_right, hxz]
    simp

/-- If `dim_ℂ H ≥ 2` then `dim_ℝ H_ℝ ≥ 2`. -/
lemma IsRealStr.two_le_rank (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℂ H) :
    2 ≤ Module.rank ℝ HR := by
  have hnot : ¬Module.rank ℝ HR ≤ 1 := by
    intro h1
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 h1
    have h2 : Module.rank ℂ H ≤ 1 := by
      rw [rank_le_one_iff]
      refine ⟨(v₀ : H), fun z => ?_⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_decomp z
      obtain ⟨r, hr⟩ := hv₀ ⟨x, hx⟩
      obtain ⟨r', hr'⟩ := hv₀ ⟨y, hy⟩
      have e1 : x = r • (v₀ : H) := (congrArg Subtype.val hr).symm
      have e2 : y = r' • (v₀ : H) := (congrArg Subtype.val hr').symm
      refine ⟨(r : ℂ) + Complex.I * (r' : ℂ), ?_⟩
      rw [e1, e2, RCLike.real_smul_eq_coe_smul (K := ℂ) r, RCLike.real_smul_eq_coe_smul (K := ℂ) r',
        add_smul, mul_smul]
      rfl
    have := hdim.trans h2
    norm_num at this
  have h3 : ((1 : ℕ) : Cardinal) + 1 ≤ Module.rank ℝ HR :=
    Cardinal.natCast_add_one_le_iff.2 (by exact_mod_cast not_le.1 hnot)
  have e : ((1 : ℕ) : Cardinal) + 1 = 2 := by norm_num
  rwa [e] at h3

/-- Proposition 6.2 (`prop:real-forms`): `E` is different from `∅`, `{0}` and `H`. -/
theorem realCone_nontrivial (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR) :
    (realCone HR).Nonempty ∧ realCone HR ≠ {0} ∧ realCone HR ≠ univ := by
  obtain ⟨a, ha, a', ha', h1, h2, h3⟩ := h.exists_orthonormal hdim
  have haE : a ∈ realCone HR := ⟨1, a, ha, by simp⟩
  refine ⟨⟨a, haE⟩, ?_, ?_⟩
  · intro h0
    rw [h0] at haE
    have : a = 0 := haE
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  · intro hu
    have hm := fourHalfSpaces_nonempty h1 h2 h3
    exact Set.disjoint_left.1 (realCone_disjoint_fourHalfSpaces h ha ha') (hu ▸ mem_univ _) hm

/-- Proposition 6.2 (`prop:real-forms`), collected: for `B` mapping `H_ℝ` into itself and `c ∈ ℂ`,
`E` is a non-trivial weakly closed invariant set of `cB`. -/
theorem realCone_nontrivialWeaklyClosedInvariant (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    IsNontrivialWeaklyClosedInvariant (c • B) (realCone HR) :=
  ⟨(realCone_nontrivial h hdim).1, realCone_weaklyClosed h, realCone_invariant B hB c,
    (realCone_nontrivial h hdim).2.1, (realCone_nontrivial h hdim).2.2⟩

/-- Proposition 6.2 (`prop:real-forms`), "Consequently": `cB` does not have `(R_4)`. -/
theorem not_hasR_four (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) : ¬HasR (c • B) 4 := by
  intro hR
  obtain ⟨a, ha, a', ha', h1, h2, h3⟩ := h.exists_orthonormal hdim
  have haE : a ∈ realCone HR := ⟨1, a, ha, by simp⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at h1; exact zero_ne_one h1
  have ha'0 : a' ≠ 0 := by rintro rfl; rw [norm_zero] at h2; exact zero_ne_one h2
  have hne : (⋂ j : Fin 4, halfSpace (![a, a', -(Complex.I • a), Complex.I • a'] j)
      ((fun _ => (0 : ℝ)) j)).Nonempty := by
    rw [← fourHalfSpaces_eq]
    exact ⟨_, fourHalfSpaces_nonempty h1 h2 h3⟩
  have hy : ∀ j : Fin 4, (![a, a', -(Complex.I • a), Complex.I • a'] j) ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha0, ha'0]
  obtain ⟨v, hv1, hv2⟩ := hR a ha0 _ _ hy hne
  rw [← fourHalfSpaces_eq] at hv2
  exact Set.disjoint_left.1 (realCone_disjoint_fourHalfSpaces h ha ha')
    (orbit_subset_of_invariant (realCone_invariant B hB c) haE hv1) hv2

/-- Proposition 6.2 (`prop:real-forms`), "Consequently": not every non-zero vector is weakly
hypercyclic for `cB`. -/
theorem not_forall_weaklyHypercyclic (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    ¬∀ x : H, x ≠ 0 → IsWeaklyHypercyclic (c • B) x := fun hw =>
  not_hasR_four h hdim B hB c (hasR_of_weaklyHypercyclic _ hw 4)

end RealStr

end ConvexISP
