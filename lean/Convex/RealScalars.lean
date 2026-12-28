import Convex.TheoremB
import Convex.Translates
import Convex.RealForms
import Convex.PhaseTower

/-!
# Real scalars and positivity

`convex-ISP-05.tex`, §6.b "Real scalars and positivity": the remarks at the beginning of the
subsection and Proposition 6.5 (`prop:negative`).

Restriction of scalars. For a complex space $`X` the paper's $`X_{\mathrm{rl}}` is $`X` itself with
the real normed space structure `[NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]` that all files of this
library carry (it is needed for real convexity), and $`S_{\mathrm{rl}}` is
`S.restrictScalars ℝ : X →L[ℝ] X`. No type synonym is used.
-/

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace ConvexISP

/-! ## One-sided bounds do not control Taylor coefficients -/

/-- One-sided bounds do not control Taylor coefficients: for $`A > 0` the polynomial
$`p(t) = C - (1 - At)^2` satisfies $`p \le C` on $`[0, \infty)`, $`p(0) = C - 1` and
$`p'(0) = 2A`. -/
theorem one_sided_example (A C : ℝ) (_hA : 0 < A) :
    let p : ℝ → ℝ := fun t => C - (1 - A * t) ^ 2
    (∀ t, 0 ≤ t → p t ≤ C) ∧ p 0 = C - 1 ∧ deriv p 0 = 2 * A := by
  intro p
  refine ⟨fun t _ => ?_, by simp [p], ?_⟩
  · simp only [p]; nlinarith [sq_nonneg (1 - A * t)]
  · have h1 : HasDerivAt (fun t : ℝ => 1 - A * t) (-A) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul A).const_sub 1
    have h2 : HasDerivAt p (2 * A) 0 := by
      have := (h1.pow 2).const_sub C
      convert this using 1
      simp
    exact h2.deriv

/-! ## Invariant cones -/

section Cone

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X]

/-- If $`T` leaves invariant a closed convex cone $`K` other than $`\{0\}` and $`X`, then $`K` is
a non-trivial closed invariant convex set for $`I + T`. -/
theorem cone_invariant (T : X →L[𝕜] X) (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K) (hinv : IsInvariant T K)
    (h0 : K ≠ {0}) (h1 : K ≠ univ) :
    Convex ℝ K ∧ IsNontrivialClosedInvariant (⇑((1 : X →L[𝕜] X) + T)) K := by
  refine ⟨hconv, hne, hcl, ?_, h0, h1⟩
  rintro _ ⟨x, hx, rfl⟩
  have hTx : T x ∈ K := hinv ⟨x, hx, rfl⟩
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • T x ∈ K :=
    hconv hx hTx (by norm_num) (by norm_num) (by norm_num)
  have := hcone _ hmid 2 (by norm_num)
  have e : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • T x) = (1 + T) x := by
    rw [smul_add, smul_smul, smul_smul]
    norm_num
  exact e ▸ this

end Cone

/-! ## General facts on lattices -/

section LatFacts

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma bot_mem_Lat (S : X →L[𝕜] X) : (⊥ : Submodule 𝕜 X) ∈ Lat S := by
  refine ⟨by simp, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [Submodule.bot_coe, mem_singleton_iff] at hy ⊢
  rw [hy, map_zero]

lemma top_mem_Lat (S : X →L[𝕜] X) : (⊤ : Submodule 𝕜 X) ∈ Lat S :=
  ⟨by simp, fun _ _ => trivial⟩

lemma ltriv_of_Lat_subset {S T : X →L[𝕜] X} (hS : Ltriv S) (hsub : Lat T ⊆ Lat S) : Ltriv T := by
  unfold Ltriv at hS ⊢
  apply Subset.antisymm
  · exact hS ▸ hsub
  · rintro M (rfl | rfl)
    · exact bot_mem_Lat T
    · exact top_mem_Lat T

lemma Lat_subset_Lat_translate (T : X →L[𝕜] X) (lam w : 𝕜) : Lat T ⊆ Lat (lam • (1 + w • T)) := by
  rintro M ⟨hcl, hinv⟩
  refine ⟨hcl, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hTy : T y ∈ M := hinv ⟨y, hy, rfl⟩
  exact M.smul_mem _ (M.add_mem hy (M.smul_mem _ hTy))

end LatFacts

/-! ## Restriction of scalars (Remark 2.3) -/

section Realification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X]

/-- Remark 2.3: $`S \in \mathcal{C}_{\mathrm{triv}}(X)` if and only if
$`S_{\mathrm{rl}} \in \mathcal{C}_{\mathrm{triv}}(X_{\mathrm{rl}})`, since convexity refers to real
convex combinations. -/
theorem ctriv_restrictScalars (S : X →L[ℂ] X) : Ctriv (S.restrictScalars ℝ) ↔ Ctriv S := Iff.rfl

/-- For real $`\lambda`, $`w`, the realification of $`\lambda(I + wT)` is
$`\lambda(I + wT_{\mathrm{rl}})`. -/
theorem restrictScalars_real_translate (T : X →L[ℂ] X) (lam w : ℝ) :
    ((lam : ℂ) • (1 + (w : ℂ) • T)).restrictScalars ℝ = lam • (1 + w • T.restrictScalars ℝ) := by
  ext x
  simp only [ContinuousLinearMap.coe_restrictScalars', smul_apply,
    add_apply, one_apply_eq_self]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) lam, RCLike.real_smul_eq_coe_smul (K := ℂ) w]
  rfl

/-- For $`T` on a complex space and real $`\lambda`, $`w`, the operator $`\lambda(I + wT)` has no
non-trivial closed invariant convex set if and only if $`\lambda(I + wT_{\mathrm{rl}})` has none. -/
theorem ctriv_real_iff (T : X →L[ℂ] X) (lam w : ℝ) :
    Ctriv ((lam : ℂ) • (1 + (w : ℂ) • T)) ↔ Ctriv (lam • (1 + w • T.restrictScalars ℝ)) := by
  rw [← restrictScalars_real_translate]
  exact Iff.rfl

/-- If $`\lambda(I + wT)` has no non-trivial closed invariant convex set for real $`\lambda`, $`w`,
then $`T_{\mathrm{rl}}` has trivial lattice. -/
theorem ltriv_rl_of_ctriv (T : X →L[ℂ] X) (lam w : ℝ)
    (h : Ctriv ((lam : ℂ) • (1 + (w : ℂ) • T))) : Ltriv (T.restrictScalars ℝ) :=
  ltriv_of_Lat_subset (necessary_a _ ((ctriv_real_iff T lam w).1 h))
    (Lat_subset_Lat_translate _ lam w)

/-- Proof of Proposition 6.5: every closed complex subspace is a closed real subspace, so
$`\operatorname{Lat}(T) \subset \operatorname{Lat}(T_{\mathrm{rl}})`, and $`\operatorname{Lat}(T)`
is trivial if $`\operatorname{Lat}(T_{\mathrm{rl}})` is. -/
theorem ltriv_of_ltriv_rl (T : X →L[ℂ] X) (h : Ltriv (T.restrictScalars ℝ)) : Ltriv T := by
  unfold Ltriv at h ⊢
  apply Subset.antisymm
  · rintro M ⟨hcl, hinv⟩
    have hM : M.restrictScalars ℝ ∈ Lat (T.restrictScalars ℝ) := ⟨hcl, hinv⟩
    rw [h] at hM
    rcases hM with hM | hM
    · left
      exact SetLike.coe_injective (by
        have := congrArg (fun N : Submodule ℝ X => (N : Set X)) hM
        simpa using this)
    · right
      exact SetLike.coe_injective (by
        have := congrArg (fun N : Submodule ℝ X => (N : Set X)) hM
        simpa using this)
  · rintro M (rfl | rfl)
    · exact bot_mem_Lat T
    · exact top_mem_Lat T

lemma restrictScalars_pow (A : X →L[ℂ] X) (n : ℕ) :
    (A.restrictScalars ℝ) ^ n = (A ^ n).restrictScalars ℝ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, pow_succ]; rfl

/-- Proof of Proposition 6.5: the operators $`(N_j)_{\mathrm{rl}}` are nilpotent, with the same
norms and the same distances to $`T_{\mathrm{rl}}`; so
$`T_{\mathrm{rl}} \in \mathrm{SA}(X_{\mathrm{rl}})`. -/
theorem SA.restrictScalars {T : X →L[ℂ] X} (hT : SA T) : SA (T.restrictScalars ℝ) := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  refine ⟨fun j => (N j).restrictScalars ℝ, d, M, ℓ, h.one_le_d, fun j => ?_, fun j => ?_, h.ℓ_pos,
    fun j => ?_, h.tendsto⟩
  · rw [restrictScalars_pow, h.nilp]; rfl
  · rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_restrictScalars]
    exact h.le_M j
  · have : T.restrictScalars ℝ - (N j).restrictScalars ℝ = (T - N j).restrictScalars ℝ := rfl
    rw [this, ContinuousLinearMap.norm_restrictScalars]
    exact h.approx j

/-- $`\dim_{\mathbb C} X \ge 2` implies $`\dim_{\mathbb R} X_{\mathrm{rl}} \ge 2`. -/
lemma two_le_rank_real (hdim : 2 ≤ Module.rank ℂ X) : 2 ≤ Module.rank ℝ X := by
  have hnot : ¬Module.rank ℝ X ≤ 1 := by
    intro h1
    obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.1 h1
    have h2 : Module.rank ℂ X ≤ 1 := by
      rw [rank_le_one_iff]
      refine ⟨v₀, fun v => ?_⟩
      obtain ⟨r, rfl⟩ := hv₀ v
      exact ⟨(r : ℂ), (RCLike.real_smul_eq_coe_smul (K := ℂ) r v₀).symm⟩
    have := hdim.trans h2
    norm_num at this
  have h3 : ((1 : ℕ) : Cardinal) + 1 ≤ Module.rank ℝ X :=
    Cardinal.natCast_add_one_le_iff.2 (by exact_mod_cast not_le.1 hnot)
  have e : ((1 : ℕ) : Cardinal) + 1 = 2 := by norm_num
  rwa [e] at h3

variable [CompleteSpace X]

/-- Lemma 2.2(b) for $`\lambda(I + cQ)`, $`Q` quasinilpotent: if $`|\lambda| < 1`, then
$`r(\lambda(I + cQ)) = |\lambda| < 1`, and the operator has a non-trivial closed invariant convex
set when $`X \ne \{0\}`. -/
theorem not_ctriv_of_norm_lt_one [Nontrivial X] {Q : X →L[ℂ] X} (hQ : Quasinilpotent Q) (lam c : ℂ)
    (hlam : ‖lam‖ < 1) : ¬Ctriv (lam • (1 + c • Q)) := by
  intro hC
  have h1 := ENNReal.one_le_ofReal.2 (necessary_b_radius _ hC)
  have e : lam • (1 + c • Q) = lam • (1 : X →L[ℂ] X) + (lam * c) • Q := by
    rw [smul_add, smul_smul]
  have hσ := spectrum_translate ((lam * c) • Q) (hQ.smul _) lam
  rw [← e] at hσ
  rw [← spectrum.spectralRadius_eq_gelfandRadius] at h1
  have h2 : spectralRadius ℂ (lam • (1 + c • Q)) ≤ ‖lam‖₊ := by
    refine iSup₂_le fun k hk => ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hk
    rcases hk with hk | hk
    · rw [show k = lam from hσ hk]; rfl
    · rw [show k = 0 from hk]; simp
  have h3 : ((‖lam‖₊ : ℝ≥0∞)) < 1 := by exact_mod_cast hlam
  exact absurd (h1.trans h2) (not_le.2 h3)

end Realification

/-! ## Complexifications leave $`H_{\mathbb R}` invariant (Remark 2.3) -/

section RealStr

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] {HR : Submodule ℝ H}

omit [IsScalarTower ℝ ℂ H] in
/-- $`H_{\mathbb R}` is closed. -/
theorem IsRealStr.isClosed (h : IsRealStr HR) : IsClosed (HR : Set H) := by
  have e : (HR : Set H) = ⋂ y ∈ HR, {z | (⟪y, z⟫_ℂ).im = 0} := by
    ext z
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hz y hy
      exact h.inner_im y hy z hz
    · intro hz
      obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp z
      have := hz q hq
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.inner_eq hq hp] at this
      have hq0 : ‖q‖ ^ 2 = 0 := by
        have e2 : ((((⟪q, p⟫_ℂ).re : ℝ) : ℂ) + Complex.I * ((‖q‖ : ℝ) : ℂ) ^ 2).im = ‖q‖ ^ 2 := by
          rw [← Complex.ofReal_pow]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re]
          ring
        simp only [Complex.coe_algebraMap] at this
        rw [← e2]; exact this
      have : q = 0 := norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 hq0)
      rw [this, smul_zero, add_zero]
      exact hp
  rw [e]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (Complex.continuous_im.comp (continuous_const.inner continuous_id)) continuous_const

omit [IsScalarTower ℝ ℂ H] in
/-- Example in Remark 2.3: if $`H = H_\mathbb{R} \oplus iH_\mathbb{R} \ne \{0\}` and $`B` maps
$`H_\mathbb{R}` into itself, then $`H_\mathbb{R}` is a non-trivial closed invariant convex set of
$`B`. -/
theorem IsRealStr.nontrivialClosedInvariant [Nontrivial H] (h : IsRealStr HR) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ HR, B x ∈ HR) :
    Convex ℝ (HR : Set H) ∧ IsNontrivialClosedInvariant (⇑B) (HR : Set H) := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ HR, x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    obtain ⟨p, hp, q, hq, rfl⟩ := h.exists_decomp z
    by_cases hp0 : p = 0
    · refine ⟨q, hq, ?_⟩
      rintro rfl
      simp [hp0] at hz
    · exact ⟨p, hp, hp0⟩
  refine ⟨HR.convex, ⟨0, HR.zero_mem⟩, h.isClosed, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hB y hy
  · intro h0
    have : x ∈ ({0} : Set H) := h0 ▸ hx
    exact hx0 this
  · intro hu
    have hI : Complex.I • x ∈ (HR : Set H) := hu ▸ mem_univ _
    have := h.inner_im x hx _ hI
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at this
    have e2 : (Complex.I * ((‖x‖ : ℝ) : ℂ) ^ 2).im = ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_pow]
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
      ring
    simp only [Complex.coe_algebraMap] at this
    rw [e2] at this
    exact hx0 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this))

/-- If $`H = H_\mathbb{R} \oplus iH_\mathbb{R} \ne \{0\}` and $`B` maps $`H_\mathbb{R}` into
itself, then for all real $`\lambda`, $`w` the operator $`\lambda(I + wB)` leaves $`H_\mathbb{R}`
invariant, and $`H_\mathbb{R}` is a non-trivial closed invariant convex set. -/
theorem realStr_nontrivial_invariant [Nontrivial H] (h : IsRealStr HR) (B : H →L[ℂ] H)
    (hB : ∀ x ∈ HR, B x ∈ HR) (lam w : ℝ) :
    Convex ℝ (HR : Set H) ∧
      IsNontrivialClosedInvariant (⇑((lam : ℂ) • ((1 : H →L[ℂ] H) + (w : ℂ) • B))) (HR : Set H) :=
  h.nontrivialClosedInvariant _ fun y hy => by
    have e : ((lam : ℂ) • ((1 : H →L[ℂ] H) + (w : ℂ) • B)) y = lam • (y + w • B y) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) lam, RCLike.real_smul_eq_coe_smul (K := ℂ) w]
      rfl
    exact e.symm ▸ HR.smul_mem _ (HR.add_mem hy (HR.smul_mem _ (hB y hy)))

end RealStr

universe u in
/-- *Restriction of scalars.* Let $`X` be complex. Since convexity refers to real convex combinations, a
subset of $`X` is a closed convex set invariant under $`S` if and only if it is a closed convex
subset of $`X_{\mathrm r}` invariant under $`S_{\mathrm r}`. Hence $`S\in\mathcal
C_{\mathrm{triv}}(X)` if and only if $`S_{\mathrm r}\in\mathcal C_{\mathrm{triv}}(X_{\mathrm r})`,
and then $`S_{\mathrm r}\in\mathcal L_{\mathrm{triv}}(X_{\mathrm r})` by Lemma 2.2(a). This is
stronger than $`S\in\mathcal L_{\mathrm{triv}}(X)`: the invariant subspaces of $`S_{\mathrm r}` are
the closed real-linear subspaces of $`X` invariant under $`S`, and they need not be complex
subspaces. For instance, if $`X=H_{\mathbb R}\oplus iH_{\mathbb R}` is the complexification of a
real Hilbert space and $`S` maps $`H_{\mathbb R}` into itself, then $`H_{\mathbb R}` is a
non-trivial closed invariant convex set of $`S`. -/
@[blueprint "rem:realification", paper_env remark "2.3"]
theorem realification :
    (∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
      [IsScalarTower ℝ ℂ X] (S : X →L[ℂ] X),
      (Ctriv (S.restrictScalars ℝ) ↔ Ctriv S) ∧ (Ctriv S → Ltriv (S.restrictScalars ℝ))) ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [Nontrivial H] {HR : Submodule ℝ H}, IsRealStr HR →
      ∀ S : H →L[ℂ] H, (∀ x ∈ HR, S x ∈ HR) →
        Convex ℝ (HR : Set H) ∧ IsNontrivialClosedInvariant (⇑S) (HR : Set H) :=
  ⟨fun S => ⟨ctriv_restrictScalars S, fun h => necessary_a _ ((ctriv_restrictScalars S).2 h)⟩,
    fun h S hS => h.nontrivialClosedInvariant S hS⟩

/-! ## Proposition 6.5 -/

section Negative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- Let $`H` be a complex Hilbert space of dimension at least two, and let $`T\in\mathcal{SA}(H)`
satisfy $`\operatorname{Lat}(T_{\mathrm r})=\{\{0\},H\}`. Then $`T` is quasinilpotent,
$`\operatorname{Lat}(T)=\{\{0\},H\}`, and for every $`w\in\mathbb R\setminus\{0\}` the operator
$`\lambda(I+wT)` has no non-trivial closed invariant convex set whenever $`|\lambda|\ge1` and
$`\lambda\notin[1,\infty)`, and has one whenever $`|\lambda|<1`. -/
@[blueprint "prop:negative", paper_env proposition "6.5"]
theorem prop_negative (hdim : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hSA : SA T)
    (hL : Ltriv (T.restrictScalars ℝ)) :
    Quasinilpotent T ∧ Ltriv T ∧ ∀ w : ℝ, w ≠ 0 → ∀ lam : ℂ,
      (1 ≤ ‖lam‖ → ¬(lam.im = 0 ∧ 1 ≤ lam.re) → Ctriv (lam • (1 + (w : ℂ) • T))) ∧
      (‖lam‖ < 1 → ∃ C : Set H, Convex ℝ C ∧
        IsNontrivialClosedInvariant (⇑(lam • ((1 : H →L[ℂ] H) + (w : ℂ) • T))) C) := by
  have hLT : Ltriv T := ltriv_of_ltriv_rl T hL
  have hQ : Quasinilpotent T := hSA.quasinilpotent
  refine ⟨hQ, hLT, fun w hw lam => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩⟩
  · by_cases him : lam.im = 0
    · -- `λ = -ρ` with `ρ ≥ 1`: Corollary B2 for `T_rl` on `H_rl`
      have hre : lam.re ≤ -1 := by
        have hlt : lam.re < 1 := not_le.1 fun hle => h2 ⟨him, hle⟩
        have hn : ‖lam‖ = |lam.re| := by
          have : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
          rw [this, Complex.norm_real, Real.norm_eq_abs]; simp
        rw [hn] at h1
        rcases le_abs.1 h1 with h | h <;> linarith
      have hB2 := corB2 (two_le_rank_real hdim) (Or.inl hSA.restrictScalars) hL
        (ρ := -lam.re) (by linarith) hw
      have e : lam • (1 + (w : ℂ) • T) = ((lam.re : ℝ) : ℂ) • (1 + (w : ℂ) • T) := by
        congr 1
        exact Complex.ext rfl (by simp [him])
      rw [e, ctriv_real_iff]
      rwa [neg_neg] at hB2
    · -- `λ ∉ ℝ`: Corollary B1
      exact corB1 hdim (Or.inl hSA) hLT him h1 (by exact_mod_cast hw)
  · have : Nontrivial H := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      have : Module.rank ℂ H = 0 := rank_zero_iff.2 hn
      rw [this] at hdim
      norm_num at hdim
    by_contra hno
    exact not_ctriv_of_norm_lt_one hQ lam (w : ℂ) h1 (show Ctriv _ from hno)

end Negative

/-! ## Existence -/

section Existence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X]

omit [IsScalarTower ℝ ℂ X] in
/-- A closed real subspace invariant under $`T` is invariant under $`p(T)` for every polynomial $`p`
with real coefficients. -/
lemma aeval_real_mem [IsScalarTower ℝ ℂ X] (T : X →L[ℂ] X) (M : Submodule ℝ X)
    (hinv : IsInvariant T (M : Set X)) (p : Polynomial ℝ) (x : X) (hx : x ∈ M) :
    Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) x ∈ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add]
    exact M.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have e : (((algebraMap ℝ ℂ) a • (1 : X →L[ℂ] X)) * T ^ n) x = a • (T ^ n) x := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a]
      rfl
    rw [e]
    exact M.smul_mem _ (pow_mem_of_invariant (S := T) hinv hx n)

/-- The step of the existence argument after Proposition 6.5 that gives
$`\operatorname{Lat}(T_{\mathrm{rl}}) = \{\{0\}, H\}` from polynomials $`p_n` with real
coefficients such that $`p_n(T) \to iT^2` in the strong operator topology. A closed real invariant
subspace $`M \ne \{0\}` satisfies $`iT^2 M \subset M`, so the closed complex invariant subspace
$`M \cap iM` contains $`T^2 x \ne 0` for $`x \in M \setminus \{0\}`; hence $`M \cap iM = X`. -/
theorem ltriv_rl_of_real_polys (hdim : 2 ≤ Module.rank ℂ X) (T : X →L[ℂ] X) (hL : Ltriv T)
    (p : ℕ → Polynomial ℝ)
    (hp : ∀ x : X, Tendsto (fun n => Polynomial.aeval T ((p n).map (algebraMap ℝ ℂ)) x) atTop
      (𝓝 (Complex.I • (T ^ 2) x))) :
    Ltriv (T.restrictScalars ℝ) := by
  unfold Ltriv
  apply Subset.antisymm
  swap
  · rintro M (rfl | rfl)
    · exact bot_mem_Lat _
    · exact top_mem_Lat _
  rintro M ⟨hcl, hinv⟩
  have hinv' : IsInvariant T (M : Set X) := hinv
  have hTM : ∀ x ∈ M, T x ∈ M := fun x hx => hinv' ⟨x, hx, rfl⟩
  -- `i T² M ⊂ M`
  have hI : ∀ x ∈ M, Complex.I • (T ^ 2) x ∈ M := fun x hx =>
    hcl.mem_of_tendsto (hp x) (Eventually.of_forall fun n => aeval_real_mem T M hinv' (p n) x hx)
  -- the complex subspace `L = M ∩ iM`
  let L : Submodule ℂ X :=
    { carrier := {x | x ∈ M ∧ Complex.I • x ∈ M}
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, by
        rw [smul_add]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨M.zero_mem, by rw [smul_zero]; exact M.zero_mem⟩
      smul_mem' := fun c x hx => by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have e1 : c • x = c.re • x + c.im • (Complex.I • x) := by
          conv_lhs => rw [hc]
          rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ) c.re,
            RCLike.real_smul_eq_coe_smul (K := ℂ) c.im]
          rfl
        have e2 : Complex.I • c • x = c.re • (Complex.I • x) + c.im • (-x) := by
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c.re,
            RCLike.real_smul_eq_coe_smul (K := ℂ) c.im, smul_neg, ← neg_smul, smul_smul,
            smul_smul, ← add_smul]
          congr 1
          apply Complex.ext <;> simp
        exact ⟨e1 ▸ M.add_mem (M.smul_mem _ hx.1) (M.smul_mem _ hx.2),
          e2 ▸ M.add_mem (M.smul_mem _ hx.2) (M.smul_mem _ (M.neg_mem hx.1))⟩ }
  have hLmem : ∀ x, x ∈ L ↔ x ∈ M ∧ Complex.I • x ∈ M := fun _ => Iff.rfl
  have hLcl : IsClosed (L : Set X) := by
    have : (L : Set X) = (M : Set X) ∩ (fun x : X => Complex.I • x) ⁻¹' (M : Set X) := rfl
    rw [this]
    exact hcl.inter (hcl.preimage (continuous_const_smul _))
  have hLlat : L ∈ Lat T := by
    refine ⟨hLcl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hTM x hx.1, by rw [← map_smul]; exact hTM _ hx.2⟩
  by_cases hM : M = ⊥
  · exact Or.inl hM
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff M).1 hM
  -- `T²x` is non-zero, since `T` is injective, and lies in `L`
  have hinj := injective_of_ltriv hdim hL
  have hT2 : (T ^ 2) x ≠ 0 := by
    rw [pow_two]
    exact fun h => hx0 ((map_eq_zero_iff T hinj).1 ((map_eq_zero_iff T hinj).1 h))
  have hxL : (T ^ 2) x ∈ L := ⟨pow_mem_of_invariant (S := T) hinv' hx 2, hI x hx⟩
  rw [hL] at hLlat
  rcases hLlat with hbot | htop
  · exact absurd ((Submodule.mem_bot ℂ).1 (hbot ▸ hxL)) hT2
  · have htop' : L = ⊤ := htop
    refine Or.inr (eq_top_iff.2 fun y _ => ?_)
    have : y ∈ L := htop' ▸ Submodule.mem_top
    exact this.1

/-- Operators as in Proposition 6.5 exist, on $`\ell^2`: the limit operator of a tower with phase
$`\lambda_0 = e^{i\pi/4}` ({name}`exists_tower_phase`), started from the zero block on
$`\mathbb C`. The relations (6.3) give polynomials $`p_n` with real coefficients such that
$`p_n(T) \to iT^2`; so {name}`ltriv_rl_of_real_polys` applies. -/
theorem exists_SA_ltriv_rl :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      SA T ∧ Ltriv (T.restrictScalars ℝ) := by
  have hlam : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 2 = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  obtain ⟨P, -, h6, ε, Y, h⟩ := exists_tower_phase (Complex.norm_exp_ofReal_mul_I (Real.pi / 4))
    IspMinimal.baseLevel.T
    (by rw [IspMinimal.baseLevel.block.finrank_eq]; exact IspMinimal.baseLevel.block)
    (by rw [IspMinimal.baseLevel.block.finrank_eq]; exact le_rfl)
    (by change ‖(0 : ℂ →L[ℂ] ℂ)‖ < 1; simp)
  obtain ⟨J, hJ⟩ := P.exists_limitSpace
  have hdim : 2 ≤ Module.rank ℂ IspMinimal.ℓ2 := by
    have h := mt Module.rank_lt_aleph0_iff.1 IspMinimal.ℓ2_not_finiteDimensional
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans (not_lt.1 h)
  exact ⟨P.limitOp J hJ, P.prop_tower_SA J hJ h6,
    ltriv_rl_of_real_polys hdim _ (P.prop_tower_Ltriv J hJ) _ (h.tendsto hlam J hJ)⟩

end Existence

end ConvexISP
