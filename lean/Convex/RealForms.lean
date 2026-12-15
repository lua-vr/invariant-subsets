import Convex.Weak

/-!
# Real structures

`convex-ISP-05.tex`, §6.a: Proposition 6.2 (`prop:real-forms`, "Real structures").

Encoding of real structures. A complex Hilbert space of the form
$`H = H_{\mathbb R} \oplus iH_{\mathbb R}` (§1.b) is given by a real subspace `HR : Submodule ℝ H`
with `IsRealStr HR`: the inner product is real on `HR`, and every vector is $`x + i y` with
`x, y ∈ HR`. (Then $`\|x + iy\|^2 = \|x\|^2 + \|y\|^2`, the decomposition is unique, `HR` is closed,
and $`H` is the Hilbert space complexification of `HR`. This is the same predicate as `IsRealForm`
of `Convex/TowerReal.lean`; see `Convex/WeakTower.lean`.) No conjugation is used. "$`B` maps
$`H_{\mathbb R}` into itself" is `∀ x ∈ HR, B x ∈ HR`, and $`\dim H_{\mathbb R} \ge 2` is
`2 ≤ Module.rank ℝ HR`.

The paper's $`\langle u, y\rangle` (linear in $`u`) is Mathlib's $`\langle y, u\rangle_{\mathbb C}`.
-/

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConvexISP

section RealIP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H]

/-- The real inner product $`\operatorname{Re} \langle x, y\rangle` on $`H_{\mathrm{rl}}`, built on
the given real normed space structure of $`H` (so that no instance diamond arises). -/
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

/-- Equality in the Cauchy–Schwarz inequality: $`p`, $`q` are linearly dependent. -/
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

/-- $`H = H_\mathbb{R} \oplus iH_\mathbb{R}` for a real Hilbert space $`H_\mathbb{R}`: the inner
product is real on the real subspace $`H_\mathbb{R}`, and every vector is $`x + iy` with
$`x, y \in H_\mathbb{R}`. -/
structure IsRealStr (HR : Submodule ℝ H) : Prop where
  /-- the inner product is real on $`H_{\mathbb R}` -/
  inner_im : ∀ x ∈ HR, ∀ y ∈ HR, (⟪x, y⟫_ℂ).im = 0
  /-- every vector is $`x + iy` with $`x, y \in H_{\mathbb R}` -/
  exists_decomp : ∀ z : H, ∃ x ∈ HR, ∃ y ∈ HR, z = x + Complex.I • y

/-- The set $`E = \{cu : c \in \mathbb{C}, u \in H_\mathbb{R}\}` of Proposition 6.2. -/
def realCone (HR : Submodule ℝ H) : Set H := {v | ∃ c : ℂ, ∃ u ∈ HR, v = c • u}

/-- The vectors $`y` for which $`v \mapsto \operatorname{Re}\langle v, y\rangle` are the
functionals $`X - Z`, $`Y - Z` and $`Z` of the proof of Proposition 6.2; see
`mem_threeHalfSpaces`. -/
def threeVecs (a b : H) : Fin 3 → H :=
  ![a - (2⁻¹ : ℂ) • (b + Complex.I • a), Complex.I • b - (2⁻¹ : ℂ) • (b + Complex.I • a),
    (2⁻¹ : ℂ) • (b + Complex.I • a)]

/-- The intersection of the three open real half-spaces $`X - Z > 0`, $`Y - Z > 0` and $`Z > 0`
of Proposition 6.2. -/
def threeHalfSpaces (a b : H) : Set H := ⋂ j, halfSpace (threeVecs a b j) 0

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- For $`v = p + iq` and $`a, b \in H_{\mathbb R}`, write
$`X = \langle p,a\rangle = \operatorname{Re} \langle v,a\rangle`,
$`Y = \langle q,b\rangle = \operatorname{Im} \langle v,b\rangle`,
$`U = \langle p,b\rangle = \operatorname{Re} \langle v,b\rangle`,
$`V = \langle q,a\rangle = \operatorname{Im} \langle v,a\rangle` and $`Z = (U + V)/2`. The three
half-spaces are $`X - Z > 0`, $`Y - Z > 0` and $`Z > 0`. -/
lemma mem_threeHalfSpaces {a b v : H} : v ∈ threeHalfSpaces a b ↔
    ((⟪b, v⟫_ℂ).re + (⟪a, v⟫_ℂ).im) / 2 < (⟪a, v⟫_ℂ).re ∧
      ((⟪b, v⟫_ℂ).re + (⟪a, v⟫_ℂ).im) / 2 < (⟪b, v⟫_ℂ).im ∧
      0 < ((⟪b, v⟫_ℂ).re + (⟪a, v⟫_ℂ).im) / 2 := by
  simp [threeHalfSpaces, threeVecs, Fin.forall_fin_succ, mem_halfSpace, inner_sub_left,
    inner_add_left, inner_smul_left, sub_pos]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- A half-space $`\{\operatorname{Re} \langle u, y\rangle > c\}` with $`c \ge 0` which contains a
point has $`y \ne 0`. -/
lemma ne_zero_of_mem_halfSpace {y u : H} {c : ℝ} (hu : u ∈ halfSpace y c) (hc : 0 ≤ c) :
    y ≠ 0 := by
  rintro rfl
  rw [mem_halfSpace, inner_zero_left, Complex.zero_re] at hu
  linarith

variable {HR : Submodule ℝ H}

omit [IsScalarTower ℝ ℂ H] in
lemma IsRealStr.inner_eq (h : IsRealStr HR) {x y : H} (hx : x ∈ HR) (hy : y ∈ HR) :
    ⟪x, y⟫_ℂ = ((⟪x, y⟫_ℂ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [h.inner_im x hx y hy]

omit [IsScalarTower ℝ ℂ H] in
/-- Proof of Proposition 6.2: $`E` is invariant under $`cB`, as $`cB(c'u) = (cc')Bu` with
$`Bu \in H_\mathbb{R}`. -/
theorem realCone_invariant (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    IsInvariant (c • B) (realCone HR) := by
  rintro _ ⟨_, ⟨c', u, hu, rfl⟩, rfl⟩
  refine ⟨c * c', B u, hB u hu, ?_⟩
  simp [smul_smul, mul_comm]

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- The weakly continuous function
$`v \mapsto \langle q,b\rangle\langle p,b'\rangle - \langle p,b\rangle\langle q,b'\rangle` (with
$`v = p + i q`) of the proof of Proposition 6.2, written with
$`\langle p,b\rangle = \operatorname{Re} \langle v,b\rangle` and
$`\langle q,b\rangle = \operatorname{Im} \langle v,b\rangle`. -/
def minor (b b' v : H) : ℝ :=
  (⟪b, v⟫_ℂ).im * (⟪b', v⟫_ℂ).re - (⟪b, v⟫_ℂ).re * (⟪b', v⟫_ℂ).im

/-- Proof of Proposition 6.2: for $`v = p + iq`, $`v \in E` if and only if
$`\langle q, b\rangle\langle p, b'\rangle - \langle p, b\rangle\langle q, b'\rangle = 0` for all
$`b, b' \in H_\mathbb{R}`. -/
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

/-- Proposition 6.2: $`E` is weakly closed. -/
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
/-- Proof of Proposition 6.2: for orthonormal $`a, b`, the vector $`2a + b + i(a + 2b)` lies in the
intersection of the three half-spaces; there $`X = Y = 2` and $`U = V = Z = 1`. -/
theorem threeHalfSpaces_nonempty {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (horth : ⟪a, b⟫_ℂ = 0) :
    (2 : ℂ) • a + b + Complex.I • (a + (2 : ℂ) • b) ∈ threeHalfSpaces a b := by
  have horth' : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 horth
  have e1 : ⟪a, (2 : ℂ) • a + b + Complex.I • (a + (2 : ℂ) • b)⟫_ℂ = 2 + Complex.I := by
    simp [inner_add_right, inner_smul_right, horth, inner_self_eq_norm_sq_to_K, ha]
  have e2 : ⟪b, (2 : ℂ) • a + b + Complex.I • (a + (2 : ℂ) • b)⟫_ℂ = 1 + 2 * Complex.I := by
    simp [inner_add_right, inner_smul_right, horth', inner_self_eq_norm_sq_to_K, hb, mul_comm]
  rw [mem_threeHalfSpaces, e1, e2]
  norm_num

omit [IsScalarTower ℝ ℂ H] in
/-- Proof of Proposition 6.2: $`E` does not meet the intersection of the three open half-spaces,
for any $`a, b \in H_\mathbb{R}`. On $`E`, $`p` and $`q` are linearly dependent, so
$`XY = UV \le Z^2`; on the intersection, $`X > Z > 0` and $`Y > Z > 0`, so $`XY > Z^2`. -/
theorem realCone_disjoint_threeHalfSpaces (h : IsRealStr HR) {a b : H} (ha : a ∈ HR)
    (hb : b ∈ HR) : Disjoint (realCone HR) (threeHalfSpaces a b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨c, u, hu, rfl⟩ hv
  rw [mem_threeHalfSpaces, inner_smul_right, inner_smul_right, h.inner_eq ha hu,
    h.inner_eq hb hu] at hv
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  set r := (⟪a, u⟫_ℂ).re
  set s := (⟪b, u⟫_ℂ).re
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos h3 (sub_pos.2 h1),
    mul_pos h3 (sub_pos.2 h2), sq_nonneg (c.re * s - c.im * r)]

/-- If $`\dim H_{\mathbb R} \ge 2`, there are orthonormal $`a, a' \in H_{\mathbb R}`. -/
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

/-- If $`\dim_{\mathbb C} H \ge 2` then $`\dim_{\mathbb R} H_{\mathbb R} \ge 2`. -/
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

/-- Proposition 6.2: $`E` is different from $`\emptyset`, $`\{0\}` and $`H`; for orthonormal
$`a, b \in H_\mathbb{R}`, $`a + ib \notin E`. -/
theorem realCone_nontrivial (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR) :
    (realCone HR).Nonempty ∧ realCone HR ≠ {0} ∧ realCone HR ≠ univ := by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h.exists_orthonormal hdim
  have haE : a ∈ realCone HR := ⟨1, a, ha, by simp⟩
  refine ⟨⟨a, haE⟩, ?_, ?_⟩
  · intro h0
    rw [h0] at haE
    have : a = 0 := haE
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  · -- `a + ib ∉ E`
    intro hu
    have hm := (mem_realCone_iff h (a + Complex.I • b)).1 (hu ▸ mem_univ _) b hb a ha
    have h3' : ⟪b, a⟫_ℂ = 0 := inner_eq_zero_symm.1 h3
    simp [minor, inner_add_right, inner_smul_right, h3, h3', inner_self_eq_norm_sq_to_K, h1, h2]
      at hm

/-- Proposition 6.2, collected: for $`B` mapping $`H_\mathbb{R}` into itself and
$`c \in \mathbb{C}`, $`E` is a non-trivial weakly closed invariant set of $`cB`. -/
theorem realCone_nontrivialWeaklyClosedInvariant (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    IsNontrivialWeaklyClosedInvariant (c • B) (realCone HR) :=
  ⟨(realCone_nontrivial h hdim).1, realCone_weaklyClosed h, realCone_invariant B hB c,
    (realCone_nontrivial h hdim).2.1, (realCone_nontrivial h hdim).2.2⟩

/-- Proposition 6.2: $`cB` does not have $`(R_3)`. -/
theorem not_hasR_three (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) : ¬HasR (c • B) 3 := by
  intro hR
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h.exists_orthonormal hdim
  have haE : a ∈ realCone HR := ⟨1, a, ha, by simp⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at h1; exact zero_ne_one h1
  have hv₀ := threeHalfSpaces_nonempty h1 h2 h3
  obtain ⟨v, hv1, hv2⟩ := hR a ha0 (threeVecs a b) (fun _ => 0)
    (fun j => ne_zero_of_mem_halfSpace (mem_iInter.1 hv₀ j) le_rfl) ⟨_, hv₀⟩
  exact Set.disjoint_left.1 (realCone_disjoint_threeHalfSpaces h ha hb)
    (orbit_subset_of_invariant (realCone_invariant B hB c) haE hv1) hv2

/-- Proposition 6.2: not every non-zero vector is weakly hypercyclic for $`cB`. -/
theorem not_forall_weaklyHypercyclic (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR)
    (B : H →L[ℂ] H) (hB : ∀ x ∈ HR, B x ∈ HR) (c : ℂ) :
    ¬∀ x : H, x ≠ 0 → IsWeaklyHypercyclic (c • B) x := fun hw =>
  not_hasR_three h hdim B hB c (hasR_of_weaklyHypercyclic _ hw 3)

/-- *Real structures.* Let $`H=H_{\mathbb R}\oplus iH_{\mathbb R}` be the complexification of a real
Hilbert space $`H_{\mathbb R}` of dimension at least two, and let $`B` be an operator on $`H` which
maps $`H_{\mathbb R}` into itself. The set
$$`E=\{cu:\ c\in\mathbb C,\ u\in H_{\mathbb R}\}`
is weakly closed, it is different from $`\emptyset`, $`\{0\}` and $`H`, and it is invariant under
$`cB` for every $`c\in\mathbb C`. There are three open real half-spaces whose intersection is
non-empty and does not meet $`E`. Consequently $`cB` does not have $`(R_3)`, and not every non-zero
vector is weakly hypercyclic for $`cB`. -/
@[blueprint "prop:real-forms", paper_env proposition "6.2"]
theorem real_forms (h : IsRealStr HR) (hdim : 2 ≤ Module.rank ℝ HR) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ HR, B x ∈ HR) :
    IsWeaklyClosed (realCone HR) ∧
    ((realCone HR).Nonempty ∧ realCone HR ≠ {0} ∧ realCone HR ≠ univ) ∧
    (∀ c : ℂ, IsInvariant (c • B) (realCone HR)) ∧
    (∃ y : Fin 3 → H, (∀ j, y j ≠ 0) ∧ (⋂ j, halfSpace (y j) 0).Nonempty ∧
      Disjoint (realCone HR) (⋂ j, halfSpace (y j) 0)) ∧
    ∀ c : ℂ, ¬HasR (c • B) 3 ∧ ¬∀ x : H, x ≠ 0 → IsWeaklyHypercyclic (c • B) x := by
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := h.exists_orthonormal hdim
  have hv₀ := threeHalfSpaces_nonempty h1 h2 h3
  exact ⟨realCone_weaklyClosed h, realCone_nontrivial h hdim, realCone_invariant B hB,
    ⟨threeVecs a b, fun j => ne_zero_of_mem_halfSpace (mem_iInter.1 hv₀ j) le_rfl, ⟨_, hv₀⟩,
      realCone_disjoint_threeHalfSpaces h ha hb⟩,
    fun c => ⟨not_hasR_three h hdim B hB c, not_forall_weaklyHypercyclic h hdim B hB c⟩⟩

end RealStr

end ConvexISP
