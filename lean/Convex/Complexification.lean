import Mathlib
import Blueprint.PaperEnv
import VersoBlueprint

/-!
# Complexification

Complexification of a real Banach space and of its operators (`convex-ISP-05.tex`, §1.b,
"Complexification and restriction of scalars").

Mathlib has no complexification of real normed spaces. We realize $`X_{\mathbb C}` as a one-field
structure around the space `ℂ →L[ℝ] X` of real-linear maps $`\mathbb C \to X` with the operator
norm; $`\mathbb C` acts by `(z • L) w = L (z * w)`. The vector $`x + i y` of the paper is
`ι x + I • ι y`, i.e. the map `w ↦ re w • x - im w • y`, and its operator norm is
$`\sup_{\theta} \|x \cos \theta + y \sin \theta\|`, the norm chosen in the paper.
-/

open Set Filter Topology

noncomputable section

namespace ConvexISP

/-- For a real Banach space $`Y`, the complexification is $`Y_\mathbb{C} = Y \oplus iY` with the
norm $`\|x+iy\| = \sup_\theta \|x\cos\theta + y\sin\theta\|`. It is realized as the space of
continuous real-linear maps $`\mathbb{C} \to Y`, the vector $`x + iy` being
$`w \mapsto (\operatorname{Re} w) x - (\operatorname{Im} w) y`. -/
structure Cx (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Constructor from a real-linear map $`\mathbb C \to X`. -/
  ofCLM ::
  /-- The underlying real-linear map $`\mathbb C \to X`. -/
  toCLM : ℂ →L[ℝ] X

namespace Cx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

@[simp] lemma toCLM_ofCLM (L : ℂ →L[ℝ] X) : toCLM (ofCLM L) = L := rfl
@[simp] lemma ofCLM_toCLM (L : Cx X) : ofCLM (toCLM L) = L := rfl

/-- {name}`toCLM` as an equivalence. -/
def equivCLM : Cx X ≃ (ℂ →L[ℝ] X) where
  toFun := toCLM
  invFun := ofCLM

instance : AddCommGroup (Cx X) := equivCLM.addCommGroup

/-- {name}`toCLM` as an additive equivalence. -/
def toCLMAddEquiv : Cx X ≃+ (ℂ →L[ℝ] X) := { equivCLM with map_add' _ _ := rfl }

instance : NormedAddCommGroup (Cx X) :=
  NormedAddCommGroup.induced _ _ (toCLMAddEquiv (X := X)) toCLMAddEquiv.injective

lemma norm_def (L : Cx X) : ‖L‖ = ‖toCLM L‖ := rfl

lemma isometry_toCLM : Isometry (toCLM : Cx X → ℂ →L[ℝ] X) :=
  AddMonoidHomClass.isometry_of_norm toCLMAddEquiv fun _ => rfl

lemma isometry_ofCLM : Isometry (ofCLM : (ℂ →L[ℝ] X) → Cx X) :=
  AddMonoidHomClass.isometry_of_norm toCLMAddEquiv.symm fun _ => rfl

@[fun_prop] lemma continuous_toCLM : Continuous (toCLM : Cx X → ℂ →L[ℝ] X) :=
  isometry_toCLM.continuous

@[fun_prop] lemma continuous_ofCLM : Continuous (ofCLM : (ℂ →L[ℝ] X) → Cx X) :=
  isometry_ofCLM.continuous

instance [CompleteSpace X] : CompleteSpace (Cx X) :=
  (isometry_toCLM.isUniformInducing.completeSpace_congr equivCLM.surjective).2 inferInstance

@[ext] lemma ext {L M : Cx X} (h : ∀ w, toCLM L w = toCLM M w) : L = M := by
  cases L; cases M; congr; exact ContinuousLinearMap.ext h

@[simp] lemma toCLM_add (L M : Cx X) : toCLM (L + M) = toCLM L + toCLM M := rfl
@[simp] lemma toCLM_zero : toCLM (0 : Cx X) = 0 := rfl
@[simp] lemma toCLM_neg (L : Cx X) : toCLM (-L) = -toCLM L := rfl
@[simp] lemma toCLM_sub (L M : Cx X) : toCLM (L - M) = toCLM L - toCLM M := rfl

instance : SMul ℂ (Cx X) :=
  ⟨fun z L => ofCLM ((toCLM L).comp (z • ContinuousLinearMap.id ℝ ℂ))⟩

@[simp] lemma toCLM_smul_apply (z : ℂ) (L : Cx X) (w : ℂ) : toCLM (z • L) w = toCLM L (z * w) := rfl

lemma toCLM_apply (L : Cx X) (w : ℂ) :
    toCLM L w = w.re • toCLM L 1 + w.im • toCLM L Complex.I := by
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

instance : Module ℂ (Cx X) where
  one_smul L := by ext w; simp
  mul_smul a b L := by ext w; simp [mul_comm a b, mul_assoc]
  smul_zero a := by ext w; simp
  smul_add a L M := by ext w; simp
  add_smul a b L := by ext w; simp [add_mul]
  zero_smul L := by ext w; simp

@[simp] lemma toCLM_real_smul_apply (t : ℝ) (L : Cx X) (w : ℂ) :
    toCLM (t • L) w = t • toCLM L w := by
  show toCLM L ((t : ℂ) * w) = _
  rw [← Complex.real_smul, map_smul]

instance : NormedSpace ℂ (Cx X) where
  norm_smul_le z L := by
    have h1 : ‖(toCLM L).comp (z • ContinuousLinearMap.id ℝ ℂ)‖
        ≤ ‖toCLM L‖ * ‖z • ContinuousLinearMap.id ℝ ℂ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    have h2 : ‖z • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖z‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    calc ‖z • L‖ = ‖(toCLM L).comp (z • ContinuousLinearMap.id ℝ ℂ)‖ := rfl
      _ ≤ ‖toCLM L‖ * ‖z‖ := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = ‖z‖ * ‖L‖ := by rw [mul_comm]; rfl

/-- The embedding $`X \to X_{\mathbb C}`, $`x \mapsto x + i0`. -/
def ι (x : X) : Cx X := ofCLM (Complex.reCLM.smulRight x)

@[simp] lemma toCLM_ι (x : X) (w : ℂ) : toCLM (ι x) w = w.re • x := rfl

lemma ι_add (x y : X) : ι (x + y) = ι x + ι y := by ext w; simp
lemma ι_zero : ι (0 : X) = 0 := by ext w; simp
lemma ι_smul (t : ℝ) (x : X) : ι (t • x) = (t : ℂ) • ι x := by ext w; simp [smul_smul, mul_comm]

lemma ι_injective : Function.Injective (ι : X → Cx X) := by
  intro x y h
  have := congrArg (fun L => toCLM L 1) h
  simpa using this

/-- Every element of $`X_{\mathbb C}` is $`x + i y` with $`x = L 1`, $`y = -L i`. -/
lemma eq_ι_add (L : Cx X) : L = ι (toCLM L 1) + Complex.I • ι (-(toCLM L Complex.I)) := by
  ext w
  rw [toCLM_apply L w]
  simp

lemma norm_ι (x : X) : ‖ι x‖ = ‖x‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    show ‖w.re • x‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (norm_nonneg _)
  · have := (toCLM (ι x)).le_opNorm 1
    rw [norm_def]
    simpa using this

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For a continuous real-linear map $`T : Y \to Z` between real Banach spaces, the
complexification $`T_\mathbb{C} : Y_\mathbb{C} \to Z_\mathbb{C}` is
$`T_\mathbb{C}(x+iy) = Tx + iTy`, realized as $`L \mapsto T \circ L`. -/
def map (T : X →L[ℝ] Y) : Cx X →L[ℂ] Cx Y where
  toFun L := ofCLM (T.comp (toCLM L))
  map_add' L M := by ext w; simp
  map_smul' z L := by ext w; simp
  cont := by fun_prop

@[simp] lemma toCLM_map (T : X →L[ℝ] Y) (L : Cx X) (w : ℂ) :
    toCLM (map T L) w = T (toCLM L w) := rfl

@[simp] lemma map_ι (T : X →L[ℝ] Y) (x : X) : map T (ι x) = ι (T x) := by
  ext w; simp

/-- $`\|T_\mathbb{C}\| = \|T\|` for $`T : Y \to Z`. -/
lemma opNorm_map (T : X →L[ℝ] Y) : ‖map T‖ = ‖T‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L =>
      ContinuousLinearMap.opNorm_comp_le T (toCLM L)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have := (map T).le_opNorm (ι x)
    rwa [map_ι, norm_ι, norm_ι] at this

variable (X) in
/-- For an operator $`T` on a real Banach space $`Y`, the complexification $`T_\mathbb{C}` is
$`T_\mathbb{C}(x+iy) = Tx + iTy`; here as a ring homomorphism
$`\mathcal{B}(Y) \to \mathcal{B}(Y_\mathbb{C})`. -/
def complexify : (X →L[ℝ] X) →+* (Cx X →L[ℂ] Cx X) where
  toFun := map
  map_one' := by ext L w; rfl
  map_mul' S T := by ext L w; rfl
  map_zero' := by ext L w; rfl
  map_add' S T := by ext L w; rfl

@[simp] lemma toCLM_complexify (T : X →L[ℝ] X) (L : Cx X) (w : ℂ) :
    toCLM (complexify X T L) w = T (toCLM L w) := rfl

@[simp] lemma complexify_ι (T : X →L[ℝ] X) (x : X) : complexify X T (ι x) = ι (T x) :=
  map_ι T x

lemma complexify_pow_ι (T : X →L[ℝ] X) (n : ℕ) (x : X) :
    (complexify X T ^ n) (ι x) = ι ((T ^ n) x) := by
  rw [← map_pow]; exact complexify_ι _ _

lemma complexify_smul (t : ℝ) (T : X →L[ℝ] X) :
    complexify X (t • T) = (t : ℂ) • complexify X T := by
  ext L w; simp

lemma complexify_algebraMap (t : ℝ) :
    complexify X (algebraMap ℝ (X →L[ℝ] X) t) = algebraMap ℂ (Cx X →L[ℂ] Cx X) (t : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, complexify_smul, map_one]

/-- $`\|T_\mathbb{C}\| = \|T\|`. -/
lemma norm_complexify (T : X →L[ℝ] X) : ‖complexify X T‖ = ‖T‖ :=
  opNorm_map T

/-- $`\mathbb{R}_\mathbb{C} = \mathbb{C}` isometrically, $`x + iy \mapsto x + iy`. On maps
$`M : \mathbb{C} \to \mathbb{R}` this is $`M \mapsto M(1) - i M(i)`, with inverse
$`z \mapsto (w \mapsto \operatorname{Re}(zw))`. -/
def realEquiv : Cx ℝ ≃ₗᵢ[ℂ] ℂ :=
  LinearIsometryEquiv.symm
    { toFun z := z • ι 1
      invFun M := (toCLM M 1 : ℂ) - Complex.I * (toCLM M Complex.I : ℂ)
      map_add' z w := add_smul z w _
      map_smul' z w := mul_smul z w _
      left_inv z := by apply Complex.ext <;> simp
      right_inv M := by
        ext w
        rw [toCLM_apply M w]
        simp
        ring
      norm_map' z := by simp [norm_smul, norm_ι] }

@[simp] lemma realEquiv_apply (M : Cx ℝ) :
    realEquiv M = (toCLM M 1 : ℂ) - Complex.I * (toCLM M Complex.I : ℂ) := rfl

@[simp] lemma realEquiv_symm_apply (z : ℂ) : realEquiv.symm z = z • ι 1 := rfl

/-- The complexification $`\varphi_\mathbb{C}` of a continuous real-linear functional $`\varphi`
on $`Y`, $`\varphi_\mathbb{C}(x+iy) = \varphi(x) + i\varphi(y)`. It is the complexification of
$`\varphi : Y \to \mathbb{R}` followed by $`\mathbb{R}_\mathbb{C} = \mathbb{C}`. -/
def dualCx (φ : X →L[ℝ] ℝ) : Cx X →L[ℂ] ℂ :=
  realEquiv.toLinearIsometry.toContinuousLinearMap.comp (map φ)

@[simp] lemma dualCx_ι (φ : X →L[ℝ] ℝ) (x : X) : dualCx φ (ι x) = (φ x : ℂ) := by
  simp [dualCx]

/-- $`\|\varphi_\mathbb{C}\| = \|\varphi\|`. -/
lemma norm_dualCx (φ : X →L[ℝ] ℝ) : ‖dualCx φ‖ = ‖φ‖ := by
  rw [dualCx, LinearIsometry.norm_toContinuousLinearMap_comp, opNorm_map]

end Cx

end ConvexISP
