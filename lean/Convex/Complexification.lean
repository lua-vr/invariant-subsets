/-
Complexification of a real Banach space and of its operators (`convex-ISP-05.tex`, §1.b,
"Complexification and restriction of scalars").

Mathlib has no complexification of real normed spaces. We realize `X_ℂ` as the space
`ℂ →L[ℝ] X` of real-linear maps `ℂ → X` with the operator norm; `ℂ` acts by `(z • L) w = L (z * w)`.
The vector `x + i y` of the paper is `ι x + I • ι y`, i.e. the map `w ↦ re w • x - im w • y`, and its
operator norm is `sup_θ ‖x cos θ + y sin θ‖`, the norm chosen in the paper.
-/
import Mathlib
import VersoBlueprint

open Set Filter Topology

noncomputable section

namespace ConvexISP

/-- For a real Banach space $`Y`, the complexification is $`Y_\mathbb{C} = Y \oplus iY` with the
norm $`\|x+iy\| = \sup_\theta \|x\cos\theta + y\sin\theta\|`. It is realized as the space of
continuous real-linear maps $`\mathbb{C} \to Y`, the vector $`x + iy` being
$`w \mapsto (\operatorname{Re} w) x - (\operatorname{Im} w) y`. -/
@[blueprint]
def Cx (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Type _ := ℂ →L[ℝ] X

namespace Cx

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

instance : NormedAddCommGroup (Cx X) := inferInstanceAs (NormedAddCommGroup (ℂ →L[ℝ] X))

instance [CompleteSpace X] : CompleteSpace (Cx X) :=
  inferInstanceAs (CompleteSpace (ℂ →L[ℝ] X))

/-- The underlying real-linear map `ℂ → X`. -/
def toCLM (L : Cx X) : ℂ →L[ℝ] X := L

/-- Constructor from a real-linear map `ℂ → X`. -/
def ofCLM (L : ℂ →L[ℝ] X) : Cx X := L

@[simp] lemma toCLM_ofCLM (L : ℂ →L[ℝ] X) : toCLM (ofCLM L) = L := rfl
@[simp] lemma ofCLM_toCLM (L : Cx X) : ofCLM (toCLM L) = L := rfl

lemma norm_def (L : Cx X) : ‖L‖ = ‖toCLM L‖ := rfl

@[ext] lemma ext {L M : Cx X} (h : ∀ w, toCLM L w = toCLM M w) : L = M :=
  ContinuousLinearMap.ext h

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

/-- The embedding `X → X_ℂ`, `x ↦ x + i0`. -/
def ι (x : X) : Cx X := ofCLM (Complex.reCLM.smulRight x)

@[simp] lemma toCLM_ι (x : X) (w : ℂ) : toCLM (ι x) w = w.re • x := rfl

lemma ι_add (x y : X) : ι (x + y) = ι x + ι y := by ext w; simp
lemma ι_zero : ι (0 : X) = 0 := by ext w; simp
lemma ι_smul (t : ℝ) (x : X) : ι (t • x) = (t : ℂ) • ι x := by ext w; simp [smul_smul, mul_comm]

lemma ι_injective : Function.Injective (ι : X → Cx X) := by
  intro x y h
  have := congrArg (fun L => toCLM L 1) h
  simpa using this

/-- Every element of `X_ℂ` is `x + i y` with `x = L 1`, `y = -L i`. -/
lemma eq_ι_add (L : Cx X) : L = ι (toCLM L 1) + Complex.I • ι (-(toCLM L Complex.I)) := by
  ext w
  rw [toCLM_apply L w]
  simp

variable (X) in
/-- For an operator $`T` on a real Banach space $`Y`, the complexification $`T_\mathbb{C}` is
$`T_\mathbb{C}(x+iy) = Tx + iTy`; here as a ring homomorphism
$`\mathcal{B}(Y) \to \mathcal{B}(Y_\mathbb{C})`. -/
@[blueprint]
def complexify : (X →L[ℝ] X) →+* (Cx X →L[ℂ] Cx X) where
  toFun T :=
    { toFun := fun L => ofCLM (T.comp (toCLM L))
      map_add' := fun L M => by ext w; simp
      map_smul' := fun z L => by ext w; simp
      cont := (ContinuousLinearMap.compL ℝ ℂ X X T).continuous }
  map_one' := by ext L w; rfl
  map_mul' S T := by ext L w; rfl
  map_zero' := by ext L w; rfl
  map_add' S T := by ext L w; rfl

@[simp] lemma toCLM_complexify (T : X →L[ℝ] X) (L : Cx X) (w : ℂ) :
    toCLM (complexify X T L) w = T (toCLM L w) := rfl

@[simp] lemma complexify_ι (T : X →L[ℝ] X) (x : X) : complexify X T (ι x) = ι (T x) := by
  ext w; simp

lemma complexify_pow_ι (T : X →L[ℝ] X) (n : ℕ) (x : X) :
    (complexify X T ^ n) (ι x) = ι ((T ^ n) x) := by
  rw [← map_pow]; exact complexify_ι _ _

lemma complexify_smul (t : ℝ) (T : X →L[ℝ] X) :
    complexify X (t • T) = (t : ℂ) • complexify X T := by
  ext L w; simp

lemma complexify_algebraMap (t : ℝ) :
    complexify X (algebraMap ℝ (X →L[ℝ] X) t) = algebraMap ℂ (Cx X →L[ℂ] Cx X) (t : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, complexify_smul, map_one]

lemma norm_ι (x : X) : ‖ι x‖ = ‖x‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    show ‖w.re • x‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (norm_nonneg _)
  · have := (toCLM (ι x)).le_opNorm 1
    rw [norm_def]
    simpa using this

/-- $`\|T_\mathbb{C}\| = \|T\|`. -/
@[blueprint]
lemma norm_complexify (T : X →L[ℝ] X) : ‖complexify X T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L => ?_
    exact ContinuousLinearMap.opNorm_comp_le T (toCLM L)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have := (complexify X T).le_opNorm (ι x)
    rwa [complexify_ι, norm_ι, norm_ι] at this

/-- The complexification $`\varphi_\mathbb{C}` of a continuous real-linear functional $`\varphi`
on $`Y`, $`\varphi_\mathbb{C}(x+iy) = \varphi(x) + i\varphi(y)`. -/
@[blueprint]
def dualCx (φ : X →L[ℝ] ℝ) : Cx X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => (φ (toCLM L 1) : ℂ) - Complex.I * (φ (toCLM L Complex.I) : ℂ)
      map_add' := fun L M => by simp; ring
      map_smul' := fun z L => by
        simp only [toCLM_smul_apply, mul_one, RingHom.id_apply, smul_eq_mul]
        rw [toCLM_apply L z, toCLM_apply L (z * Complex.I)]
        apply Complex.ext <;> simp }
    (2 * ‖φ‖) (fun L => by
      have h1 : ‖φ (toCLM L 1)‖ ≤ ‖φ‖ * ‖L‖ := by
        refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        simpa [norm_def] using (toCLM L).le_opNorm 1
      have h2 : ‖φ (toCLM L Complex.I)‖ ≤ ‖φ‖ * ‖L‖ := by
        refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        simpa [norm_def] using (toCLM L).le_opNorm Complex.I
      calc ‖(φ (toCLM L 1) : ℂ) - Complex.I * (φ (toCLM L Complex.I) : ℂ)‖
          ≤ ‖(φ (toCLM L 1) : ℂ)‖ + ‖Complex.I * (φ (toCLM L Complex.I) : ℂ)‖ := norm_sub_le _ _
        _ = ‖φ (toCLM L 1)‖ + ‖φ (toCLM L Complex.I)‖ := by simp
        _ ≤ 2 * ‖φ‖ * ‖L‖ := by linarith)

@[simp] lemma dualCx_ι (φ : X →L[ℝ] ℝ) (x : X) : dualCx φ (ι x) = (φ x : ℂ) := by
  simp [dualCx]

end Cx

end ConvexISP
