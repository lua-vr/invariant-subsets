/-
`subset.tex`, §7.b, proof of Theorem 7.5 (`thm:char-exact`): the quantity
`𝔡(A, z) = inf_{‖x‖=1} (‖(A − z)x‖² + ‖(A† − z̄)x‖²)^{1/2}`.

* `Subset.qfrak A z x` : `(‖(A − z)x‖² + ‖(A† − z̄)x‖²)^{1/2}`; `Subset.dfrak A z` : its infimum over unit `x`;
* `qfrak_perturb`      : `|𝔡(A, z) − 𝔡(A', z)| ≤ √2 ‖A − A'‖`, in pointwise form and across an isometry;
* `qfrak_sq_peel`      : "for an orthogonal sum it is the infimum over the summands" (one reducing copy);
* `IsTruncShifts.shift_lower`, `.qfrak_ge` : (7.1) `eq:shift-d` for an orthogonal sum of truncated shifts
  of weights in `[1, 2]`.
-/

import Subset.LimitOp

open Polynomial Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `(‖(A − zI)x‖² + ‖(A† − z̄I)x‖²)^{1/2}`. -/
def qfrak (A : E →L[ℂ] E) (z : ℂ) (x : E) : ℝ :=
  Real.sqrt (‖A x - z • x‖ ^ 2 + ‖adjoint A x - conj z • x‖ ^ 2)

/-- `𝔡(A, z) = inf_{‖x‖ = 1} (‖(A − zI)x‖² + ‖(A† − z̄I)x‖²)^{1/2}` (proof of `thm:char-exact`). -/
def dfrak (A : E →L[ℂ] E) (z : ℂ) : ℝ := ⨅ x : {x : E // ‖x‖ = 1}, qfrak A z x.1

theorem qfrak_nonneg (A : E →L[ℂ] E) (z : ℂ) (x : E) : 0 ≤ qfrak A z x := Real.sqrt_nonneg _

theorem qfrak_sq (A : E →L[ℂ] E) (z : ℂ) (x : E) :
    qfrak A z x ^ 2 = ‖A x - z • x‖ ^ 2 + ‖adjoint A x - conj z • x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dfrak_nonneg (A : E →L[ℂ] E) (z : ℂ) : 0 ≤ dfrak A z :=
  Real.iInf_nonneg fun _ => qfrak_nonneg _ _ _

theorem qfrak_smul (A : E →L[ℂ] E) (z c : ℂ) (x : E) : qfrak A z (c • x) = ‖c‖ * qfrak A z x := by
  have e1 : A (c • x) - z • c • x = c • (A x - z • x) := by
    rw [map_smul, smul_sub, smul_comm z c x]
  have e2 : adjoint A (c • x) - conj z • c • x = c • (adjoint A x - conj z • x) := by
    rw [map_smul, smul_sub, smul_comm (conj z) c x]
  rw [qfrak, qfrak, e1, e2, norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `𝔡(A, z) ‖x‖ ≤ (‖(A − z)x‖² + ‖(A† − z̄)x‖²)^{1/2}` for every `x`. -/
theorem dfrak_mul_le (A : E →L[ℂ] E) (z : ℂ) (x : E) : dfrak A z * ‖x‖ ≤ qfrak A z x := by
  by_cases hx : x = 0
  · rw [hx, norm_zero, mul_zero]; exact qfrak_nonneg _ _ _
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hu : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx']
  have h1 : dfrak A z ≤ qfrak A z (((‖x‖⁻¹ : ℝ) : ℂ) • x) :=
    ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact qfrak_nonneg _ _ _⟩
      (⟨_, hu⟩ : {x : E // ‖x‖ = 1})
  rw [qfrak_smul, Complex.norm_real, norm_inv, norm_norm] at h1
  have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx
  calc dfrak A z * ‖x‖ ≤ ‖x‖⁻¹ * qfrak A z x * ‖x‖ := mul_le_mul_of_nonneg_right h1 h2.le
    _ = qfrak A z x := by field_simp

theorem le_dfrak [Nontrivial E] (A : E →L[ℂ] E) (z : ℂ) (c : ℝ)
    (h : ∀ x : E, ‖x‖ = 1 → c ≤ qfrak A z x) : c ≤ dfrak A z := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hne : Nonempty {x : E // ‖x‖ = 1} := ⟨⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩⟩
  exact le_ciInf fun y => h y.1 y.2

/-- The triangle inequality in `ℝ²`, in the form used for `𝔡`. -/
theorem sqrt_sq_add_sq_le {a b a' b' e : ℝ} (ha : |a - a'| ≤ e) (hb : |b - b'| ≤ e) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a' ^ 2 + b' ^ 2) + Real.sqrt 2 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  have n1 : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := fun x y => by
    rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
  have h1 := norm_add_le (⟨a', b'⟩ : ℂ) (⟨a - a', b - b'⟩ : ℂ)
  have e1 : (⟨a', b'⟩ : ℂ) + ⟨a - a', b - b'⟩ = ⟨a, b⟩ := by
    apply Complex.ext <;> simp
  rw [e1, n1, n1, n1] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  have h2 : (a - a') ^ 2 + (b - b') ^ 2 ≤ 2 * e ^ 2 := by
    have := sq_le_sq' (neg_le_of_abs_le ha) (le_of_abs_le ha)
    have := sq_le_sq' (neg_le_of_abs_le hb) (le_of_abs_le hb)
    linarith
  calc Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2) ≤ Real.sqrt (2 * e ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt 2 * e := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq he]

/-- `|𝔡(A, z) − 𝔡(A', z)| ≤ √2 ‖A − A'‖`, pointwise and across an isometry `J`: if `A' J` and `J A`
(and the adjoints) differ by at most `δ`, then `q_{A'}(J u) ≥ q_A(u) − √2 δ ‖u‖`. -/
theorem qfrak_perturb (J : E →ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (A' : F →L[ℂ] F) (δ : ℝ) (u : E)
    (h1 : ‖A' (J u) - J (A u)‖ ≤ δ * ‖u‖)
    (h2 : ‖adjoint A' (J u) - J (adjoint A u)‖ ≤ δ * ‖u‖) (z : ℂ) :
    qfrak A z u - Real.sqrt 2 * (δ * ‖u‖) ≤ qfrak A' z (J u) := by
  have e1 : ‖A u - z • u‖ = ‖J (A u) - z • J u‖ := by
    rw [← map_smul, ← map_sub, LinearIsometry.norm_map]
  have e2 : ‖adjoint A u - conj z • u‖ = ‖J (adjoint A u) - conj z • J u‖ := by
    rw [← map_smul, ← map_sub, LinearIsometry.norm_map]
  have a1 : |‖A u - z • u‖ - ‖A' (J u) - z • J u‖| ≤ δ * ‖u‖ := by
    rw [e1]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]; exact h1
  have a2 : |‖adjoint A u - conj z • u‖ - ‖adjoint A' (J u) - conj z • J u‖| ≤ δ * ‖u‖ := by
    rw [e2]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]; exact h2
  have := sqrt_sq_add_sq_le a1 a2
  rw [qfrak, qfrak]
  linarith

/-- One reducing copy: if `D V = V T` and `D† V = V T†`, then for `x = V a + y`, `a = V† x`,
`q_D(x)² = q_T(a)² + q_D(y)²`, `‖x‖² = ‖a‖² + ‖y‖²` and `y ⊥ V K`. -/
theorem qfrak_sq_peel (D : F →L[ℂ] F) (T : E →L[ℂ] E) (V : E →ₗᵢ[ℂ] F)
    (hDV : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L T)
    (hDadj : adjoint D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L adjoint T)
    (z : ℂ) (x : F) :
    qfrak D z x ^ 2 = qfrak T z (adj V x) ^ 2 + qfrak D z (x - V (adj V x)) ^ 2 ∧
      ‖x‖ ^ 2 = ‖adj V x‖ ^ 2 + ‖x - V (adj V x)‖ ^ 2 ∧ ∀ v, ⟪V v, x - V (adj V x)⟫_ℂ = 0 := by
  set a := adj V x with ha
  obtain ⟨y, hy⟩ : ∃ y, y = x - V a := ⟨_, rfl⟩
  rw [← hy]
  have hDV' : ∀ v, D (V v) = V (T v) := fun v => DFunLike.congr_fun hDV v
  have hDadj' : ∀ v, adjoint D (V v) = V (adjoint T v) := fun v => DFunLike.congr_fun hDadj v
  have hperp : ∀ v, ⟪V v, y⟫_ℂ = 0 := fun v => by
    rw [hy, inner_sub_right, LinearIsometry.inner_map_map, ha, inner_adj, sub_self]
  have hx : x = V a + y := by rw [hy]; abel
  have o1 : ∀ v, ⟪V v, D y - z • y⟫_ℂ = 0 := fun v => by
    rw [inner_sub_right, inner_smul_right, hperp, mul_zero, sub_zero,
      ← ContinuousLinearMap.adjoint_inner_left, hDadj', hperp]
  have o2 : ∀ v, ⟪V v, adjoint D y - conj z • y⟫_ℂ = 0 := fun v => by
    rw [inner_sub_right, inner_smul_right, hperp, mul_zero, sub_zero,
      ContinuousLinearMap.adjoint_inner_right, hDV', hperp]
  have s1 : D x - z • x = V (T a - z • a) + (D y - z • y) := by
    conv_lhs => rw [hx]
    rw [map_add, hDV', smul_add, map_sub, map_smul]; abel
  have s2 : adjoint D x - conj z • x = V (adjoint T a - conj z • a) + (adjoint D y - conj z • y) := by
    conv_lhs => rw [hx]
    rw [map_add, hDadj', smul_add, map_sub, map_smul]; abel
  refine ⟨?_, ?_, hperp⟩
  · rw [qfrak_sq, qfrak_sq, qfrak_sq, s1, s2, sq ‖_ + _‖, sq ‖_ + _‖,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (o1 _),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (o2 _),
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    ring
  · conv_lhs => rw [hx]
    rw [sq ‖_ + _‖, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hperp _),
      LinearIsometry.norm_map]
    ring

end Generic

section Shifts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The computation behind (7.1) `eq:shift-d`, for an orthogonal sum of truncated shifts of weights in
`[1, 2]` on `Mᗮ`: for `s ∈ Mᗮ` and `|z| ≤ 1`,
`min{|z|², 1 − |z|²} ‖s‖ ≤ 2 ‖(A − z)s‖ + |z| ‖(A† − z̄)s‖`. -/
theorem IsTruncShifts.shift_lower {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 2)
    (z : ℂ) (hz1 : ‖z‖ ≤ 1) (s : E) (hs : s ∈ Mᗮ) :
    min (‖z‖ ^ 2) (1 - ‖z‖ ^ 2) * ‖s‖ ≤
      2 * ‖A s - z • s‖ + ‖z‖ * ‖adjoint A s - conj z • s‖ := by
  classical
  have hA2 := h.apply_mem_and_norm_le (ρ := 2)
    (fun i => by rw [abs_of_nonneg (by linarith [(hw i).1])]; exact (hw i).2)
  obtain ⟨f, hf, hspan, hA⟩ := h
  have : Finite (Σ i : ι, Fin (len i)) := hf.linearIndependent.finite
  cases nonempty_fintype (Σ i : ι, Fin (len i))
  rw [← hspan] at hs
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  set κ : (Σ i : ι, Fin (len i)) → ℝ := fun a => ‖A (f a)‖ ^ 2 with hκ
  have hκ01 : ∀ a, κ a = 0 ∨ 1 ≤ κ a := by
    rintro ⟨i, j⟩
    simp only [hκ]
    rw [hA]
    split_ifs with hj
    · right
      rw [norm_smul, hf.1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(hw i).1])]
      nlinarith [(hw i).1]
    · left; simp
  have horth : ∀ a b, a ≠ b → ⟪A (f a), A (f b)⟫_ℂ = 0 := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hab
    rw [hA, hA]
    split_ifs with hj hj'
    · rw [inner_smul_left, inner_smul_right, hf.2, mul_zero, mul_zero]
      intro heq
      apply hab
      have h1 : i = i' := congrArg Sigma.fst heq
      subst h1
      have h2 := eq_of_heq (Sigma.mk.inj heq).2
      have h3 : (j : ℕ) + 1 = (j' : ℕ) + 1 := congrArg Fin.val h2
      have h4 : j = j' := Fin.ext (by omega)
      rw [h4]
    all_goals simp
  have hg : ∀ a b, ⟪A (f a), A (f b)⟫_ℂ = if a = b then (κ a : ℂ) else 0 := by
    intro a b
    split_ifs with hab
    · rw [← hab, inner_self_eq_norm_sq_to_K]; simp [hκ]
    · exact horth a b hab
  set σ : (Σ i : ι, Fin (len i)) → ℝ := fun a => if ‖z‖ ^ 2 ≤ κ a then 1 else -1 with hσ
  have hσ1 : ∀ a, ‖(σ a : ℂ)‖ = 1 := by
    intro a; simp only [hσ]; split_ifs <;> simp
  set s := ∑ a, c a • f a with hsdef
  set t := ∑ a, (c a * (σ a : ℂ)) • f a with htdef
  have hsn : ‖s‖ ^ 2 = ∑ a, ‖c a‖ ^ 2 := by
    have h1 : ⟪s, s⟫_ℂ = ∑ a, conj (c a) * c a := hf.inner_sum c c Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h1
    simp only [Complex.conj_mul'] at h1
    have h2 : ((‖s‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖c a‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h1
    exact Complex.ofReal_injective h2
  have htn : ‖t‖ ^ 2 = ∑ a, ‖c a‖ ^ 2 := by
    have h1 : ⟪t, t⟫_ℂ = ∑ a, conj (c a * (σ a : ℂ)) * (c a * (σ a : ℂ)) :=
      hf.inner_sum _ _ Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h1
    simp only [Complex.conj_mul', norm_mul, hσ1, mul_one] at h1
    have h2 : ((‖t‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖c a‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h1
    exact Complex.ofReal_injective h2
  have hts : ‖t‖ = ‖s‖ := by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (htn.trans hsn.symm)
  have htmem : t ∈ Mᗮ := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hAt : ‖A t‖ ≤ 2 * ‖s‖ := by rw [← hts]; exact (hA2 t htmem).2
  -- the quantity `X = ⟨A s, A t⟩ − |z|² ⟨s, t⟩`
  have hX1 : ⟪A s, A t⟫_ℂ = ∑ a, conj (c a) * (c a * (σ a : ℂ)) * (κ a : ℂ) := by
    simp only [hsdef, htdef, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, hg, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring
  have hX2 : ⟪s, t⟫_ℂ = ∑ a, conj (c a) * (c a * (σ a : ℂ)) := hf.inner_sum _ _ Finset.univ
  set m := min (‖z‖ ^ 2) (1 - ‖z‖ ^ 2) with hm
  have hX : ⟪A s, A t⟫_ℂ - ((‖z‖ ^ 2 : ℝ) : ℂ) * ⟪s, t⟫_ℂ =
      ((∑ a, ‖c a‖ ^ 2 * (σ a * (κ a - ‖z‖ ^ 2)) : ℝ) : ℂ) := by
    rw [hX1, hX2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Complex.conj_mul']
    ring
  have hlow : m * ‖s‖ ^ 2 ≤ ∑ a, ‖c a‖ ^ 2 * (σ a * (κ a - ‖z‖ ^ 2)) := by
    rw [hsn, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_comm m]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hm1 : m ≤ ‖z‖ ^ 2 := min_le_left _ _
    have hm2 : m ≤ 1 - ‖z‖ ^ 2 := min_le_right _ _
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    simp only [hσ]
    split_ifs with hc
    · rcases hκ01 a with h0 | h1
      · rw [h0] at hc ⊢
        have : ‖z‖ ^ 2 = 0 := le_antisymm hc (sq_nonneg _)
        linarith
      · linarith
    · rcases hκ01 a with h0 | h1
      · rw [h0]; linarith
      · exfalso; exact hc (hz2.trans h1)
  have hXeq : ⟪A s, A t⟫_ℂ - ((‖z‖ ^ 2 : ℝ) : ℂ) * ⟪s, t⟫_ℂ =
      ⟪A s - z • s, A t⟫_ℂ + ⟪z • (adjoint A s - conj z • s), t⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, Complex.conj_conj]
    have : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by rw [Complex.conj_mul']; push_cast; rfl
    rw [this]; ring
  have hup : ‖⟪A s, A t⟫_ℂ - ((‖z‖ ^ 2 : ℝ) : ℂ) * ⟪s, t⟫_ℂ‖ ≤
      (2 * ‖A s - z • s‖ + ‖z‖ * ‖adjoint A s - conj z • s‖) * ‖s‖ := by
    rw [hXeq]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖⟪A s - z • s, A t⟫_ℂ‖ ≤ ‖A s - z • s‖ * (2 * ‖s‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hAt (norm_nonneg _))
    have h2 : ‖⟪z • (adjoint A s - conj z • s), t⟫_ℂ‖ ≤
        ‖z‖ * ‖adjoint A s - conj z • s‖ * ‖s‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_smul, hts]
    linarith
  rw [hX] at hup
  have hre : ∑ a, ‖c a‖ ^ 2 * (σ a * (κ a - ‖z‖ ^ 2)) ≤
      (2 * ‖A s - z • s‖ + ‖z‖ * ‖adjoint A s - conj z • s‖) * ‖s‖ := by
    refine le_trans ?_ hup
    rw [Complex.norm_real]
    exact le_abs_self _
  have hfin : m * ‖s‖ * ‖s‖ ≤
      (2 * ‖A s - z • s‖ + ‖z‖ * ‖adjoint A s - conj z • s‖) * ‖s‖ := by
    calc m * ‖s‖ * ‖s‖ = m * ‖s‖ ^ 2 := by ring
      _ ≤ _ := hlow.trans hre
  by_cases hs0 : ‖s‖ = 0
  · rw [hs0, mul_zero]; positivity
  · exact le_of_mul_le_mul_right hfin (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0))

/-- (7.1) `eq:shift-d` on the part `Mᗮ` of the space where `A` is an orthogonal sum of truncated shifts
of weights in `[1, 2]`: `(1/√5) min{|z|², 1 − |z|²} ‖s‖ ≤ (‖(A − z)s‖² + ‖(A† − z̄)s‖²)^{1/2}`. -/
theorem IsTruncShifts.qfrak_ge {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ 2)
    (z : ℂ) (hz1 : ‖z‖ ≤ 1) (s : E) (hs : s ∈ Mᗮ) :
    1 / Real.sqrt 5 * min (‖z‖ ^ 2) (1 - ‖z‖ ^ 2) * ‖s‖ ≤ qfrak A z s := by
  have h1 := h.shift_lower hw z hz1 s hs
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  set a := ‖A s - z • s‖
  set b := ‖adjoint A s - conj z • s‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have h2 : 2 * a + ‖z‖ * b ≤ Real.sqrt 5 * qfrak A z s := by
    have e : Real.sqrt 5 * qfrak A z s = Real.sqrt (5 * (a ^ 2 + b ^ 2)) := by
      rw [qfrak, Real.sqrt_mul (by norm_num)]
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (‖z‖ * a - 2 * b), mul_nonneg (sub_nonneg.2 hz1) (add_nonneg ha hb),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hz1) (by linarith : (0:ℝ) ≤ 1 + ‖z‖))
        (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  rw [one_div, mul_assoc, inv_mul_le_iff₀ h5]
  exact h1.trans h2

/-- `q_D ≥ c ‖·‖` from the two orthogonal parts (used with `qfrak_sq_peel`). -/
theorem le_of_peel {c qx qa qy nx na ny : ℝ} (hc : 0 ≤ c) (hqx : 0 ≤ qx) (hna : 0 ≤ na)
    (hny : 0 ≤ ny) (hnx : 0 ≤ nx)
    (h1 : qx ^ 2 = qa ^ 2 + qy ^ 2) (h2 : nx ^ 2 = na ^ 2 + ny ^ 2) (ha : c * na ≤ qa)
    (hy : c * ny ≤ qy) : c * nx ≤ qx := by
  have h3 : (c * nx) ^ 2 ≤ qx ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hc hna) ha 2
    have := pow_le_pow_left₀ (mul_nonneg hc hny) hy 2
    rw [h1, mul_pow, h2]
    nlinarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc hnx) hqx (by norm_num)).1 h3

end Shifts

end Subset
