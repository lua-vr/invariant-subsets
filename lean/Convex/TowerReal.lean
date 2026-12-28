import Convex.TowerSA
import Convex.CompanionStep

/-!
# Real towers

`convex-ISP-05.tex`, §5: real blocks, real towers (end of Definition 5.1), the real subspace
$`H_{\mathbb R}` of the limit space and the restriction $`T_{\mathbb R}` of the limit operator
(§5.2), the real companion step (Proposition 5.3) and the real half of Proposition 5.5. The paper
cites \[Badea, Sections 2 and 3\] for the real theory; it is not in `lean/Minimal/`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open TauCeti (Complexification)

noncomputable section

namespace ConvexISP

open IspMinimal

/-- $`E = E_\mathbb{R} \oplus iE_\mathbb{R}` for a real Hilbert space $`E_\mathbb{R}`: a real
subspace on which the inner product is real, such that every vector is $`x + iy` with
$`x, y \in E_\mathbb{R}`. Then $`\|x + iy\|^2 = \|x\|^2 + \|y\|^2`, the decomposition is unique and
$`E_\mathbb{R}` is closed. -/
structure IsRealForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ER : Submodule ℝ E) : Prop where
  /-- the inner product is real on $`E_{\mathbb R}` -/
  inner_im : ∀ x ∈ ER, ∀ y ∈ ER, (⟪x, y⟫_ℂ).im = 0
  /-- every vector is $`x + iy` with $`x, y \in E_{\mathbb R}` -/
  exists_decomp : ∀ z : E, ∃ x ∈ ER, ∃ y ∈ ER, z = x + Complex.I • y

section RealForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- $`\|x + iy\|^2 = \|x\|^2 + \|y\|^2` if $`\operatorname{Im}\langle x, y\rangle = 0`. -/
theorem norm_add_I_smul_sq {x y : E} (h : (⟪x, y⟫_ℂ).im = 0) :
    ‖x + Complex.I • y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  simp [h]

theorem norm_le_norm_add_I_smul {x y : E} (h : (⟪x, y⟫_ℂ).im = 0) : ‖x‖ ≤ ‖x + Complex.I • y‖ := by
  have := norm_add_I_smul_sq h
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + Complex.I • y)]

theorem norm_le_norm_add_I_smul' {x y : E} (h : (⟪x, y⟫_ℂ).im = 0) : ‖y‖ ≤ ‖x + Complex.I • y‖ := by
  have := norm_add_I_smul_sq h
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + Complex.I • y)]

end RealForm

/-- Conversely, if $`H` is a complex Hilbert space of the form $`H=H_{\mathbb R}\oplus iH_{\mathbb
R}` for a real Hilbert space $`H_{\mathbb R}`, and $`T` maps $`H_{\mathbb R}` into itself, we write
$`T_{\mathbb R}` for the restriction of $`T` to $`H_{\mathbb R}`; then $`T=(T_{\mathbb R})_{\mathbb
C}`. -/
@[blueprint "def:real-part"]
def restrictR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (S : Submodule ℝ E) (h : ∀ x ∈ S, T x ∈ S) : S →L[ℝ] S :=
  ((T.restrictScalars ℝ).comp S.subtypeL).codRestrict S fun x => h x x.2

@[simp] theorem restrictR_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (S : Submodule ℝ E) (h : ∀ x ∈ S, T x ∈ S) (x : S) :
    (restrictR T S h x : E) = T x := rfl

-- The case of a real space `Y`.
/-- We write $`\mathcal Q_{\mathrm{triv}}(Y)` for the set of quasinilpotent operators $`T` on a real
or complex Hilbert space $`Y` such that $`\operatorname{Lat}(T_{\mathbb C})` is trivial, where
$`T_{\mathbb C}=T` if $`Y` is complex. -/
@[blueprint "def:qtriv"]
def QtrivR {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Y →L[ℝ] Y) : Prop :=
  Quasinilpotent T ∧ Ltriv T.complexify

section LtrivCx

/-- $`\operatorname{Lat}(S)` is trivial as soon as every member of it is $`\{0\}` or the whole
space. -/
theorem ltriv_of_forall_Lat {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (S : X →L[𝕜] X) (h : ∀ M ∈ Lat S, M = ⊥ ∨ M = ⊤) : Ltriv S := by
  ext M
  refine ⟨fun hM => h M hM, ?_⟩
  rintro (rfl | rfl)
  · refine ⟨by simp, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [Submodule.bot_coe, Set.mem_singleton_iff] at hy ⊢
    rw [hy, map_zero]
  · exact ⟨by simp, fun _ _ => trivial⟩

/-- From the proof of Theorem C(b): the lattice of $`T_\mathbb{R}` is trivial if that of
$`(T_\mathbb{R})_\mathbb{C}` is, because the complexification of a closed invariant subspace of
$`T_\mathbb{R}` is a closed invariant subspace of $`(T_\mathbb{R})_\mathbb{C}`. -/
theorem ltriv_of_ltriv_complexify {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Y →L[ℝ] Y) (h : Ltriv T.complexify) : Ltriv T := by
  refine ltriv_of_forall_Lat T fun N ⟨hcl, hinv⟩ => ?_
  -- the complexification `N_ℂ = N ⊕ iN` of `N`
  let Nc : Submodule ℂ (Complexification Y) :=
    { carrier := {z | z.re ∈ N ∧ z.im ∈ N}
      add_mem' := fun ha hb => ⟨N.add_mem ha.1 hb.1, N.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨N.zero_mem, N.zero_mem⟩
      smul_mem' := fun c z hz => by
        simp only [Set.mem_setOf_eq, Complexification.smul_re, Complexification.smul_im]
        exact ⟨N.sub_mem (N.smul_mem _ hz.1) (N.smul_mem _ hz.2),
          N.add_mem (N.smul_mem _ hz.1) (N.smul_mem _ hz.2)⟩ }
  have hNc : Nc ∈ Lat T.complexify := by
    refine ⟨?_, ?_⟩
    · have : (Nc : Set (Complexification Y)) =
          Complexification.reCLM Y ⁻¹' N ∩ Complexification.imCLM Y ⁻¹' N := by
        ext z; simp [Nc]
      rw [this]
      exact (hcl.preimage (ContinuousLinearMap.continuous _)).inter
        (hcl.preimage (ContinuousLinearMap.continuous _))
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨by simpa using hinv ⟨_, hz.1, rfl⟩, by simpa using hinv ⟨_, hz.2, rfl⟩⟩
  have hι : ∀ x, x ∈ N ↔ .ofReal x ∈ Nc := fun x => ⟨fun hx => ⟨hx, N.zero_mem⟩, fun hx => hx.1⟩
  rw [h] at hNc
  rcases hNc with hNc | hNc
  · left
    rw [eq_bot_iff]
    intro x hx
    have := (hι x).1 hx
    rw [hNc, Submodule.mem_bot] at this
    exact (Submodule.mem_bot ℝ).2 (congrArg Complexification.re this)
  · right
    rw [eq_top_iff]
    intro x _
    exact (hι x).2 (by rw [hNc]; trivial)

end LtrivCx

section CxReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ER : Submodule ℝ E)

/-- The identification $`(E_\mathbb{R})_\mathbb{C} \to E`, $`x + iy \mapsto x + iy`, for
$`E = E_\mathbb{R} \oplus iE_\mathbb{R}`. -/
def cxToE : Complexification ER →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun z => (z.re : E) + Complex.I • (z.im : E)
      map_add' := fun z w => by
        simp only [Complexification.add_re, Complexification.add_im, Submodule.coe_add, smul_add]
        abel
      map_smul' := fun c z => by
        simp only [Complexification.smul_re, Complexification.smul_im, Submodule.coe_sub,
          Submodule.coe_add, Submodule.coe_smul, RingHom.id_apply]
        rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
        conv_rhs => rw [← Complex.re_add_im c]
        have hI : (c.im * Complex.I) * Complex.I = -c.im := by
          rw [mul_assoc, Complex.I_mul_I, mul_neg_one]
        rw [smul_add ((c.re : ℂ) + c.im * Complex.I), add_smul _ _ (Complex.I • (z.im : E)),
          smul_smul (c.im * Complex.I), hI]
        module }
    2 fun z => by
      change ‖(z.re : E) + Complex.I • (z.im : E)‖ ≤ 2 * ‖z‖
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul]
      change ‖z.re‖ + ‖z.im‖ ≤ _
      linarith [Complexification.norm_re_le z, Complexification.norm_im_le z]

theorem cxToE_apply (z : Complexification ER) :
    cxToE ER z = (z.re : E) + Complex.I • (z.im : E) := rfl

end CxReal

section PowR

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The real subspace $`K_{\mathbb R}^D` of $`K^D` ($`D = m + 1`). -/
def powR (m : ℕ) (KR : Submodule ℝ K) : Submodule ℝ (Pw m K) where
  carrier := {v | ∀ s, v s ∈ KR}
  add_mem' ha hb s := KR.add_mem (ha s) (hb s)
  zero_mem' _ := KR.zero_mem
  smul_mem' r _ hv s := KR.smul_mem r (hv s)

theorem mem_powR {m : ℕ} {KR : Submodule ℝ K} {v : Pw m K} : v ∈ powR m KR ↔ ∀ s, v s ∈ KR :=
  Iff.rfl

/-- If $`K = K_{\mathbb R} \oplus iK_{\mathbb R}`, then
$`K^D = K_{\mathbb R}^D \oplus iK_{\mathbb R}^D`. -/
theorem isRealForm_powR (m : ℕ) {KR : Submodule ℝ K} (h : IsRealForm KR) : IsRealForm (powR m KR) := by
  refine ⟨fun x hx y hy => ?_, fun z => ?_⟩
  · rw [PiLp.inner_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun s _ => h.inner_im _ (hx s) _ (hy s)
  · choose x hx y hy e using fun s => h.exists_decomp (z s)
    refine ⟨WithLp.toLp 2 x, hx, WithLp.toLp 2 y, hy, ?_⟩
    ext s
    exact e s

end PowR

section RealBlock

/-- A linear map which maps real vectors spanning $`E` to real vectors maps all real vectors to real
vectors. -/
theorem IsRealForm.map_mem_of_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ER : Submodule ℝ E} (h : IsRealForm ER) {ι : Type*} [Fintype ι] {g : ι → E}
    (hg : ∀ i, g i ∈ ER) (hspan : Submodule.span ℂ (Set.range g) = ⊤) (R : E →L[ℂ] E)
    (hR : ∀ i, R (g i) ∈ ER) : ∀ v ∈ ER, R v ∈ ER := by
  intro v hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ Submodule.mem_top (x := v))
  have hp : ∑ i, (c i).re • g i ∈ ER := ER.sum_mem fun i _ => ER.smul_mem _ (hg i)
  have hq : ∑ i, (c i).im • g i ∈ ER := ER.sum_mem fun i _ => ER.smul_mem _ (hg i)
  have e : v = ∑ i, (c i).re • g i + Complex.I • ∑ i, (c i).im • g i := by
    rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm Complex.I,
      Complex.re_add_im]
  -- `v` is real, so the imaginary parts of the coefficients do not contribute
  have h0 : v = ∑ i, (c i).re • g i := by
    have h1 := norm_le_norm_add_I_smul (h.inner_im _ (ER.sub_mem hv hp) _ (ER.neg_mem hq))
    have h2 : v - ∑ i, (c i).re • g i + Complex.I • -∑ i, (c i).im • g i = 0 := by
      rw [smul_neg]
      nth_rewrite 1 [e]
      abel
    rw [h2, norm_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  rw [h0, map_sum]
  refine ER.sum_mem fun i _ => ?_
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  exact ER.smul_mem _ (hR i)

/-- A real block $`(K, t)` has a cyclic vector in $`K_{\mathbb R}`: any
$`e \in K_{\mathbb R}` with $`t^{d-1}e \ne 0`. -/
theorem exists_real_cyclic {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {t : K →L[ℂ] K} {d : ℕ} (ht : IsBlock t d) (hd : 1 ≤ d) {KR : Submodule ℝ K}
    (hKR : IsRealForm KR) : ∃ e ∈ KR, ∀ ξ : K, ∃ f : ℂ[X], aeval t f e = ξ := by
  obtain ⟨x0, hcyc, hann⟩ := ht
  obtain ⟨e, he, hte⟩ : ∃ e ∈ KR, (t ^ (d - 1)) e ≠ 0 := by
    by_contra! h
    obtain ⟨p, hp, q, hq, hx⟩ := hKR.exists_decomp x0
    have h0 : aeval t (X ^ (d - 1) : ℂ[X]) x0 = 0 := by
      rw [map_pow, aeval_X, hx, map_add, map_smul, h p hp, h q hq, smul_zero, add_zero]
    have := (pow_dvd_pow_iff (X_ne_zero (R := ℂ)) not_isUnit_X).1 ((hann _).1 h0)
    omega
  refine ⟨e, he, fun ξ => ?_⟩
  obtain ⟨f, rfl⟩ := hcyc e
  obtain ⟨g, rfl⟩ := hcyc ξ
  have hmul : ∀ (a b : ℂ[X]) (v : K), aeval t (a * b) v = aeval t a (aeval t b v) := by
    intro a b v; rw [map_mul]; rfl
  have hf : ¬X ∣ f := by
    rintro ⟨f', rfl⟩
    refine hte ?_
    rw [show t ^ (d - 1) = aeval t (X ^ (d - 1) : ℂ[X]) by simp, ← hmul, hann, ← mul_assoc,
      ← pow_succ, Nat.sub_add_cancel hd]
    exact dvd_mul_right _ _
  obtain ⟨a, b, hab⟩ : IsCoprime ((X : ℂ[X]) ^ d) f :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hf).pow_left
  refine ⟨g * b, ?_⟩
  rw [← hmul, ← sub_eq_zero, ← sub_apply, ← map_sub, hann]
  exact ⟨-(g * a), by linear_combination g * hab⟩

end RealBlock

/-- Proposition 5.3 for the real companion step, with $`c_{\mathrm{step}} = 7`: if $`(K, t)` is a
real block, then so is $`(K^D, S_\varepsilon)`, with real subspace $`K_\mathbb{R}^D`. The step is
{name}`exists_companion`, for a cyclic vector in $`K_{\mathbb R}`. -/
theorem prop_step_real {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    (KR : Submodule ℝ K) (hKR : IsRealForm KR) (htR : ∀ x ∈ KR, t x ∈ KR)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 7 t τ D R ∧
      ∀ ε : ℝ, 0 < ε → ε * ‖R‖ ≤ τ → ∀ v : Pw (D - 1) K, (∀ s, v s ∈ KR) →
        ∀ s, Seps t R ε v s ∈ KR := by
  obtain ⟨e, he, hcyc⟩ := exists_real_cyclic ht hd hKR
  obtain ⟨m, R, y, hm, -, -, hstep, hyR, hR, hspan⟩ := exists_companion ht hd hcyc hτ hτ1
  have hform := isRealForm_powR m hKR
  have hxR : ∀ v ∈ powR m KR, IspMinimal.lift m t v ∈ powR m KR := fun v hv s => htR _ (hv s)
  have hpow : ∀ A : Pw m K →L[ℂ] Pw m K, (∀ v ∈ powR m KR, A v ∈ powR m KR) →
      ∀ n, ∀ v ∈ powR m KR, (A ^ n) v ∈ powR m KR := by
    intro A hA n
    induction n with
    | zero => exact fun v hv => hv
    | succ n ih => intro v hv; rw [pow_succ']; exact hA _ (ih v hv)
  have he0 : sing 0 e ∈ powR m KR := fun s => by
    rw [sing_apply]
    split_ifs
    exacts [he, KR.zero_mem]
  have hy := hpow y fun v hv => hyR KR htR v hv
  -- `R` maps the basis `x^i y^j [e]_0` of `K^D`, which is real, to real vectors
  have hRR : ∀ v ∈ powR m KR, R v ∈ powR m KR := by
    refine hform.map_mem_of_span (fun p => hpow _ hxR _ _ (hy _ _ he0)) hspan R fun p => ?_
    rw [hR p.1 p.1.2]
    split_ifs
    exacts [hy _ _ he0, Submodule.zero_mem _]
  refine ⟨m + 1, R, ⟨by omega, hm, fun ε hε hεR => ?_⟩, fun ε _ _ v hv s => ?_⟩
  · refine (hstep ε (Complex.ofReal_ne_zero.2 hε.ne') ?_).1
    rwa [Complex.norm_real, Real.norm_of_nonneg hε.le]
  · refine KR.add_mem (htR _ (hv s)) ?_
    change (ε : ℂ) • R v s ∈ KR
    rw [Complex.coe_smul]
    exact KR.smul_mem _ (hRR v hv s)

/-- *The step.* Let $`(K,t)` be a block of size $`d`, let $`L=L(t)`, and let $`0<\tau\le1-\lVert
t\rVert`. There are an integer $`D\ge2d+1` and an operator $`R` on $`K^D` with the following
property. For every $`\varepsilon>0` with $`\varepsilon\lVert R\rVert\le\tau`, the pair
$`(K^D,S_\varepsilon)`, where
$$`S_\varepsilon=t\otimes I_D+\varepsilon R ,`
is a block of size $`dD`, and there is a number $`\mu=\mu(\varepsilon)>0` such that

(a) _Near._ $`\lVert S_\varepsilon-t\otimes I_D\rVert\le\tau`, and $`\lVert
S_\varepsilon\rVert\le1`;

(b) _Reach._ if $`v,w\in K^D` satisfy $`\lVert v\rVert,\lVert w\rVert\le2` and $`\lVert
V_-v\rVert,\lVert V_+w\rVert\ge\frac12`, then $`\operatorname{Re}\langle Av,w\rangle\ge\mu` for some
$`A\in\mathcal I_1(S_\varepsilon)`;

(c) _Split._ for all $`A_-,A_+\in\mathcal I_1(t)` there is $`G\in\mathcal I_1(S_\varepsilon)` with
$`\lVert G-(A_-\oplus0\oplus\cdots\oplus0\oplus A_+)\rVert\le c_{\mathrm{step}}L\tau`,

where $`c_{\mathrm{step}}=18` for the step of \[Bad26a\] (see \[Bad26a, Proposition 5.1(c) and
Remark 5.11\]) and $`c_{\mathrm{step}}=7` for the real companion step of \[Bad26b\]. In the real
companion step, if $`(K,t)` is a real block, then so is $`(K^D,S_\varepsilon)`, with real subspace
$`K_{\mathbb R}^D`. -/
@[blueprint "prop:step", paper_env proposition "5.3"]
theorem step {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    (∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 18 t τ D R) ∧
    ∀ KR : Submodule ℝ K, IsRealForm KR → (∀ x ∈ KR, t x ∈ KR) →
      ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep 7 t τ D R ∧
        ∀ ε : ℝ, 0 < ε → ε * ‖R‖ ≤ τ → ∀ v : Pw (D - 1) K, (∀ s, v s ∈ KR) →
          ∀ s, Seps t R ε v s ∈ KR :=
  ⟨prop_step ht hd hτ hτ1, fun KR hKR htR => prop_step_real ht hd KR hKR htR hτ hτ1⟩

namespace Tower

variable (P : Tower)

/-- End of Definition 5.1: the tower is real if all its blocks $`(K_n, t_n)` are real, with real
subspaces $`K_{n,\mathbb{R}}`, and $`K_{n,\mathbb{R}} = K_{n-1,\mathbb{R}}^{D_n}` for $`n \ge 1`. -/
structure RealStr where
  /-- the real subspaces $`K_{n,\mathbb R}` -/
  KR : ∀ n, Submodule ℝ (P.K n)
  /-- $`K_n = K_{n,\mathbb R} \oplus iK_{n,\mathbb R}` -/
  isRealForm : ∀ n, IsRealForm (KR n)
  /-- $`t_n` maps $`K_{n,\mathbb R}` into itself -/
  t_mem : ∀ n, ∀ x ∈ KR n, P.t n x ∈ KR n
  /-- $`K_{n+1,\mathbb R} = K_{n,\mathbb R}^{D_{n+1}}` -/
  slots_mem : ∀ n (v : P.K (n + 1)), v ∈ KR (n + 1) ↔ ∀ s, P.slots n v s ∈ KR n

variable {P}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : P.RealStr) (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

/-- The closure $`H_\mathbb{R}` of $`\bigcup_n K_{n,\mathbb{R}}` in the limit space; then
$`H = H_\mathbb{R} \oplus iH_\mathbb{R}`. -/
def RealStr.HR : Submodule ℝ H :=
  (⨆ n, (R.KR n).map ((J n).toLinearMap.restrictScalars ℝ)).topologicalClosure

theorem RealStr.isClosed_HR : IsClosed (R.HR J : Set H) := Submodule.isClosed_topologicalClosure _

instance [CompleteSpace H] : CompleteSpace (R.HR J) := (R.isClosed_HR J).completeSpace_coe

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem RealStr.J_mem (n : ℕ) {v : P.K n} (hv : v ∈ R.KR n) : J n v ∈ R.HR J :=
  Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem n (Submodule.mem_map_of_mem (f := (J n).toLinearMap.restrictScalars ℝ) hv))

/-- $`\iota` maps $`K_{n,\mathbb R}` into $`K_{n+1,\mathbb R}`. -/
theorem RealStr.ι_mem (n : ℕ) {v : P.K n} (hv : v ∈ R.KR n) : P.ι n v ∈ R.KR (n + 1) := by
  rw [R.slots_mem]
  intro s
  rw [P.ι_apply, LinearIsometryEquiv.apply_symm_apply, Vmap_apply, sing_apply, sing_apply]
  unfold isq2
  rw [Complex.coe_smul]
  refine (R.KR n).smul_mem _ ((R.KR n).add_mem ?_ ?_) <;>
    · split_ifs
      exacts [hv, (R.KR n).zero_mem]

/-- $`A \otimes I` maps $`K_{n+1,\mathbb R}` into itself if $`A` maps $`K_{n,\mathbb R}` into
itself. -/
theorem RealStr.amp1_mem (n : ℕ) (A : P.K n →L[ℂ] P.K n) (hA : ∀ x ∈ R.KR n, A x ∈ R.KR n) :
    ∀ x ∈ R.KR (n + 1), P.amp1 n A x ∈ R.KR (n + 1) := by
  intro x hx
  rw [R.slots_mem] at hx ⊢
  intro s
  change P.slots n ((P.slots n).symm (IspMinimal.lift _ A (P.slots n x))) s ∈ R.KR n
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hA _ (hx s)

theorem RealStr.ampSeq_mem (n : ℕ) (A : P.K n →L[ℂ] P.K n) (hA : ∀ x ∈ R.KR n, A x ∈ R.KR n)
    {m : ℕ} (hm : n ≤ m) : ∀ x ∈ R.KR m, P.ampSeq n A m x ∈ R.KR m := by
  induction m, hm using Nat.le_induction with
  | base => rw [P.ampSeq_self]; exact hA
  | succ m hm ih => rw [P.ampSeq_succ n A hm]; exact R.amp1_mem m _ ih

omit [CompleteSpace H] in
include hJ in
theorem RealStr.exists_up (n : ℕ) {v : P.K n} (hv : v ∈ R.KR n) (k : ℕ) :
    ∃ w ∈ R.KR (n + k), J (n + k) w = J n v := by
  induction k with
  | zero => exact ⟨v, hv, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, e⟩ := ih
    exact ⟨P.ι (n + k) w, R.ι_mem (n + k) hw, (hJ.comp (n + k) w).trans e⟩

omit [CompleteSpace H] in
include hJ in
theorem RealStr.exists_up_le {n N : ℕ} (h : n ≤ N) {v : P.K n} (hv : v ∈ R.KR n) :
    ∃ w ∈ R.KR N, J N w = J n v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact R.exists_up J hJ n hv k

omit [CompleteSpace H] in
include hJ in
/-- $`\langle J_m v, J_n u\rangle` is real for $`v \in K_{m,\mathbb R}`,
$`u \in K_{n,\mathbb R}`. -/
theorem RealStr.inner_im_J {m n : ℕ} {v : P.K m} (hv : v ∈ R.KR m) {u : P.K n} (hu : u ∈ R.KR n) :
    (⟪J m v, J n u⟫_ℂ).im = 0 := by
  obtain ⟨w, hw, e⟩ := R.exists_up_le J hJ (le_max_left m n) hv
  obtain ⟨w', hw', e'⟩ := R.exists_up_le J hJ (le_max_right m n) hu
  rw [← e, ← e', LinearIsometry.inner_map_map]
  exact (R.isRealForm _).inner_im w hw w' hw'

omit [CompleteSpace H] in
include hJ in
theorem RealStr.inner_im_HR {x y : H} (hx : x ∈ R.HR J) (hy : y ∈ R.HR J) :
    (⟪x, y⟫_ℂ).im = 0 := by
  set S := ⨆ n, (R.KR n).map ((J n).toLinearMap.restrictScalars ℝ)
  have hS : ∀ x ∈ S, ∀ y ∈ S, (⟪x, y⟫_ℂ).im = 0 := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => (⟪x, y⟫_ℂ).im = 0) hx ?_ (by simp)
      (fun x x' h h' => by rw [inner_add_left, Complex.add_im, h, h', add_zero])
    intro m x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    refine Submodule.iSup_induction _
      (motive := fun y => (⟪(J m).toLinearMap.restrictScalars ℝ v, y⟫_ℂ).im = 0) hy ?_ (by simp)
      (fun y y' h h' => by rw [inner_add_right, Complex.add_im, h, h', add_zero])
    intro n y hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hy
    exact R.inner_im_J J hJ hv hu
  have hc : IsClosed {p : H × H | (⟪p.1, p.2⟫_ℂ).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp (continuous_fst.inner continuous_snd)) continuous_const
  have hsub : closure ((S : Set H) ×ˢ (S : Set H)) ⊆ {p : H × H | (⟪p.1, p.2⟫_ℂ).im = 0} :=
    closure_minimal (fun p hp => hS p.1 hp.1 p.2 hp.2) hc
  rw [closure_prod_eq] at hsub
  have hx' : x ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have hy' : y ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hy
  exact hsub (Set.mk_mem_prod hx' hy')

/-- The real-linear map $`H_{\mathbb R} \times H_{\mathbb R} \to H`, $`(x, y) \mapsto x + iy`. -/
def RealStr.decompMap : (R.HR J × R.HR J) →ₗ[ℝ] H where
  toFun p := (p.1 : H) + Complex.I • (p.2 : H)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]
    rw [smul_comm]

include hJ in
/-- §5.2 (limit space): in a real tower, $`H = H_{\mathbb R} \oplus iH_{\mathbb R}` (\[Badea,
Section 2\]). Proof: $`(x, y) \mapsto x + iy` is bounded below on the complete space
$`H_{\mathbb R} \times H_{\mathbb R}` ($`\|x + iy\|^2 = \|x\|^2 + \|y\|^2`), so its range is closed;
the range contains every $`K_n = K_{n,\mathbb R} \oplus iK_{n,\mathbb R}`, whose union is dense.
($`H` complete is needed: the limit space is the completion.) -/
theorem RealStr.isRealForm_HR : IsRealForm (R.HR J) := by
  refine ⟨fun x hx y hy => R.inner_im_HR J hJ hx hy, fun z => ?_⟩
  set f := R.decompMap J
  have hbd : ∀ p : R.HR J × R.HR J, ‖f p‖ ≤ 2 * ‖p‖ := by
    intro p
    change ‖(p.1 : H) + Complex.I • (p.2 : H)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ‖(p.1 : H)‖ ≤ ‖p‖ := norm_fst_le p
    have h2 : ‖(p.2 : H)‖ ≤ ‖p‖ := norm_snd_le p
    linarith
  set fc := f.mkContinuous 2 hbd
  have hanti : AntilipschitzWith 1 fc := by
    refine ContinuousLinearMap.antilipschitz_of_bound fc fun p => ?_
    have h : (⟪(p.1 : H), (p.2 : H)⟫_ℂ).im = 0 := R.inner_im_HR J hJ p.1.2 p.2.2
    change ‖p‖ ≤ 1 * ‖(p.1 : H) + Complex.I • (p.2 : H)‖
    rw [one_mul]
    exact max_le (norm_le_norm_add_I_smul h) (norm_le_norm_add_I_smul' h)
  have hcl : IsClosed (Set.range fc) := hanti.isClosed_range fc.uniformContinuous
  have hlev : ∀ n (v : P.K n), J n v ∈ Set.range fc := by
    intro n v
    obtain ⟨a, ha, b, hb, rfl⟩ := (R.isRealForm n).exists_decomp v
    refine ⟨(⟨J n a, R.J_mem J n ha⟩, ⟨J n b, R.J_mem J n hb⟩), ?_⟩
    change J n a + Complex.I • J n b = J n (a + Complex.I • b)
    rw [map_add, map_smul]
  have hz : z ∈ closure (Set.range fc) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := hJ.dense z (δ / 2) (half_pos hδ)
    obtain ⟨v, hv⟩ := hN N le_rfl
    exact ⟨_, hlev N v, by rw [dist_eq_norm]; linarith⟩
  rw [hcl.closure_eq] at hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨p.1, p.1.2, p.2, p.2.2, hp.symm⟩

/-- In a real tower, $`\widehat A` maps $`H_\mathbb{R}` into itself if $`A` maps
$`K_{n,\mathbb{R}}` into itself (\[Badea, Section 2\]). -/
theorem RealStr.hat_mem (n : ℕ) (A : P.K n →L[ℂ] P.K n) (hA : ∀ x ∈ R.KR n, A x ∈ R.KR n) :
    ∀ x ∈ R.HR J, P.hat J hJ n A x ∈ R.HR J := by
  let f : H →ₗ[ℝ] H := ((P.hat J hJ n A).restrictScalars ℝ : H →L[ℝ] H)
  have hcl : IsClosed ((R.HR J).comap f : Set H) :=
    (R.isClosed_HR J).preimage (P.hat J hJ n A).continuous
  have hle : R.HR J ≤ (R.HR J).comap f := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun n' => ?_) hcl
    refine Submodule.map_le_iff_le_comap.2 fun v hv => ?_
    change P.hat J hJ n A (J n' v) ∈ R.HR J
    obtain ⟨w, hw, e⟩ := R.exists_up J hJ n' hv n
    rw [← e, P.hat_apply J hJ n A (Nat.le_add_left n n')]
    exact R.J_mem J _ (R.ampSeq_mem n A hA (Nat.le_add_left n n') w hw)
  exact fun x hx => hle hx

/-- In a real tower, $`T` maps $`H_\mathbb{R}` into itself. -/
theorem RealStr.limitOp_mem : ∀ x ∈ R.HR J, P.limitOp J hJ x ∈ R.HR J := by
  intro x hx
  have h : Tendsto (fun n => P.hat J hJ n (P.t n) x) atTop (𝓝 (P.limitOp J hJ x)) :=
    ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp (P.tendsto_limitOp J hJ)
  exact (R.isClosed_HR J).mem_of_tendsto h
    (Eventually.of_forall fun n => R.hat_mem J hJ n (P.t n) (R.t_mem n) x hx)

/-- $`T_\mathbb{R}`, the restriction of the limit operator to $`H_\mathbb{R}`. -/
def RealStr.limitOpR : R.HR J →L[ℝ] R.HR J := restrictR (P.limitOp J hJ) (R.HR J) (R.limitOp_mem J hJ)

/-- $`\widehat t_n|_{H_\mathbb{R}}`. -/
def RealStr.hatR (n : ℕ) : R.HR J →L[ℝ] R.HR J :=
  restrictR (P.hat J hJ n (P.t n)) (R.HR J) (R.hat_mem J hJ n (P.t n) (R.t_mem n))

/-- Restriction to an invariant real subspace does not increase norms (proof of Proposition 5.5). -/
theorem norm_restrictR_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (S : Submodule ℝ E) (h : ∀ x ∈ S, T x ∈ S) : ‖restrictR T S h‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => T.le_opNorm x

theorem restrictR_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (S : Submodule ℝ E) (h : ∀ x ∈ S, T x ∈ S) (k : ℕ) (x : S) :
    ((restrictR T S h ^ k) x : E) = (T ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (restrictR T S h x)

/-- $`\|T_{\mathbb R} - N_{\mathbb R}\| \le \|T - N\|` for restrictions to an invariant real
subspace. -/
theorem norm_restrictR_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T N : E →L[ℂ] E) (S : Submodule ℝ E) (hT : ∀ x ∈ S, T x ∈ S) (hN : ∀ x ∈ S, N x ∈ S) :
    ‖restrictR T S hT - restrictR N S hN‖ ≤ ‖T - N‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => (T - N).le_opNorm x

/-- Proposition 5.5, real half, first part: if the tower is real and satisfies (T6), then
$`T_\mathbb{R} \in \mathrm{SA}(H_\mathbb{R})`, with $`N_n = \widehat t_n|_{H_\mathbb{R}}`, $`M = 1`
and $`\ell_n = n\,d_n^2`, as restriction to $`H_\mathbb{R}` does not increase norms. -/
theorem RealStr.isSAData (h6 : P.T6) :
    IsSAData (R.limitOpR J hJ) (fun j => R.hatR J hJ (j + 1)) (fun j => P.d (j + 1)) 1
      (fun j => P.ell (j + 1)) where
  one_le_d j := P.d_pos _
  nilp j := by
    ext x
    rw [RealStr.hatR, restrictR_pow_apply, P.hat_t_pow J hJ]
    rfl
  le_M j := max_le ((norm_restrictR_le _ _ _).trans (P.norm_limitOp_le J hJ))
    ((norm_restrictR_le _ _ _).trans (P.norm_hat_t_le J hJ _))
  ℓ_pos j := P.ell_pos (by omega)
  approx j := by
    have h := (P.isSAData J hJ h6).approx j
    have h1 : ‖R.limitOpR J hJ - R.hatR J hJ (j + 1)‖ ≤
        ‖P.limitOp J hJ - P.hat J hJ (j + 1) (P.t (j + 1))‖ := norm_restrictR_sub_le _ _ _ _ _
    have h2 : 0 ≤ P.ell (j + 1) * Real.exp (1 * P.ell (j + 1)) :=
      mul_nonneg (P.ell_pos (by omega)).le (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left h1 h2).trans h
  tendsto := (P.isSAData J hJ h6).tendsto

/-- $`T_\mathbb{R} \in \mathrm{SA}(H_\mathbb{R})`. -/
theorem RealStr.prop_tower_SA (h6 : P.T6) : SA (R.limitOpR J hJ) :=
  ⟨_, _, _, _, R.isSAData J hJ h6⟩

/-- Proposition 5.5, real half, second part:
$`T_\mathbb{R} \in \mathcal{Q}_{\mathrm{triv}}(H_\mathbb{R})`, since
$`(T_\mathbb{R})_\mathbb{C} = T`. -/
theorem RealStr.prop_tower_Qtriv (h6 : P.T6) : QtrivR (R.limitOpR J hJ) := by
  refine ⟨(R.prop_tower_SA J hJ h6).quasinilpotent, ?_⟩
  -- `(T_ℝ)_ℂ = T` under `cxToE : (H_ℝ)_ℂ → H`, and `Lat(T)` is trivial (Theorem 5.2)
  set Φ := cxToE (R.HR J)
  have hre := R.isRealForm_HR J hJ
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [cxToE_apply] at hz
    have him := hre.inner_im _ z.re.2 _ z.im.2
    have h1 := norm_le_norm_add_I_smul him
    have h2 := norm_le_norm_add_I_smul' him
    rw [hz, norm_zero] at h1 h2
    ext1
    · exact norm_le_zero_iff.1 h1
    · exact norm_le_zero_iff.1 h2
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨x, hx, y, hy, rfl⟩ := hre.exists_decomp z
    exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  have hcomm : ∀ z, Φ ((R.limitOpR J hJ).complexify z) = P.limitOp J hJ (Φ z) := by
    intro z
    rw [cxToE_apply, cxToE_apply, map_add, map_smul, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, RealStr.limitOpR, restrictR_apply, restrictR_apply]
  let e := ContinuousLinearEquiv.ofBijective Φ (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have hL := P.thm_tower J hJ
  refine ltriv_of_forall_Lat _ fun M ⟨hcl, hinv⟩ => ?_
  have hM' : M.map (Φ : Complexification (R.HR J) →ₗ[ℂ] H) ∈ Lat (P.limitOp J hJ) := by
    refine ⟨?_, ?_⟩
    · have : (M.map (Φ : Complexification (R.HR J) →ₗ[ℂ] H) : Set H) = e.toHomeomorph '' (M : Set _) := by
        ext z; simp [e]
      rw [this]
      exact e.toHomeomorph.isClosedMap _ hcl
    · rintro _ ⟨_, ⟨L, hLM, rfl⟩, rfl⟩
      refine ⟨(R.limitOpR J hJ).complexify L, hinv ⟨L, hLM, rfl⟩, ?_⟩
      exact hcomm L
  rw [hL] at hM'
  have hc : M = (M.map (Φ : Complexification (R.HR J) →ₗ[ℂ] H)).comap (Φ : Complexification (R.HR J) →ₗ[ℂ] H) :=
    (Submodule.comap_map_eq_of_injective hinj M).symm
  rcases hM' with h | h
  · left; rw [hc, h, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj]
  · right; rw [hc, h, Submodule.comap_top]

/-- Let $`T` be the limit operator of a tower satisfying (T6). Then $`T\in\mathcal{SA}(H)`, with
$`N_n=\widehat t_n`, $`M=1` and $`\ell_n=n\,d_n^{\,2}` $`(n\ge1)`. Hence $`T` is quasinilpotent, and
$`\operatorname{Lat}(T)=\{\{0\},H\}`. If the tower is real, then $`T_{\mathbb
R}\in\mathcal{SA}(H_{\mathbb R})`, with $`N_n=\widehat t_n|_{H_{\mathbb R}}`, and $`T_{\mathbb
R}\in\mathcal Q_{\mathrm{triv}}(H_{\mathbb R})`. -/
@[blueprint "prop:tower-SA", paper_env proposition "5.5"]
theorem tower_SA (h6 : P.T6) :
    IsSAData (P.limitOp J hJ) (fun j => P.hat J hJ (j + 1) (P.t (j + 1))) (fun j => P.d (j + 1))
      1 (fun j => P.ell (j + 1)) ∧
    Quasinilpotent (P.limitOp J hJ) ∧ Ltriv (P.limitOp J hJ) ∧
    ∀ R : P.RealStr, IsSAData (R.limitOpR J hJ) (fun j => R.hatR J hJ (j + 1))
      (fun j => P.d (j + 1)) 1 (fun j => P.ell (j + 1)) ∧ QtrivR (R.limitOpR J hJ) :=
  ⟨P.isSAData J hJ h6, P.prop_tower_quasinilpotent J hJ h6, P.prop_tower_Ltriv J hJ,
    fun R => ⟨R.isSAData J hJ h6, R.prop_tower_Qtriv J hJ h6⟩⟩

end Tower

-- The real case of Lemma 5.4 (`exists_real_tower_T5_T6`) is in `Convex/TowerRealConstruction.lean`.

end ConvexISP
