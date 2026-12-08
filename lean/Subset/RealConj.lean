/-
§9 of `subset.tex` (`sec:real`): conjugations (real structures) on finite-dimensional complex inner
product spaces, used for the existence of real standard towers.

* `IsConj σ`   : `σ` is an antiunitary involution (a *conjugation*): additive, conjugate-linear,
  `σ ∘ σ = id`, `⟪σ v, σ w⟫ = ⟪w, v⟫`;
* `conjE`      : the coordinatewise conjugation of `EuclideanSpace ℂ ι`;
* `obConj b`   : the conjugation fixing the vectors of an orthonormal basis `b`;
* `stdConj K`  : the conjugation fixing `stdOrthonormalBasis ℂ K` (the real structure of the blocks
  of a real tower);
* `stdU ι`     : a unitary of `EuclideanSpace ℂ ι` with `stdConj ∘ stdU = stdU ∘ conjE`.
-/

import Subset.Real

open Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Subset

/-- A conjugation (antiunitary involution) of a complex inner product space. -/
structure IsConj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (σ : K → K) : Prop where
  map_add : ∀ v w, σ (v + w) = σ v + σ w
  map_smul : ∀ (c : ℂ) v, σ (c • v) = conj c • σ v
  invol : ∀ v, σ (σ v) = v
  inner_map : ∀ v w, ⟪σ v, σ w⟫_ℂ = ⟪w, v⟫_ℂ

namespace IsConj

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {σ : K → K}

theorem map_zero (h : IsConj σ) : σ 0 = 0 := by
  simpa using h.map_smul 0 0

theorem map_neg (h : IsConj σ) (v : K) : σ (-v) = -σ v := by
  simpa using h.map_smul (-1) v

theorem map_sub (h : IsConj σ) (v w : K) : σ (v - w) = σ v - σ w := by
  rw [sub_eq_add_neg, h.map_add, h.map_neg, ← sub_eq_add_neg]

theorem map_sum (h : IsConj σ) {ι : Type*} (s : Finset ι) (f : ι → K) :
    σ (∑ i ∈ s, f i) = ∑ i ∈ s, σ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, h.map_add, ih, Finset.sum_insert ha]

theorem map_real_smul (h : IsConj σ) (r : ℝ) (v : K) : σ ((r : ℂ) • v) = (r : ℂ) • σ v := by
  rw [h.map_smul, Complex.conj_ofReal]

theorem norm_map (h : IsConj σ) (v : K) : ‖σ v‖ = ‖v‖ := by
  have h1 := h.inner_map v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖σ v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem injective (h : IsConj σ) : Function.Injective σ := fun v w hvw => by
  rw [← h.invol v, hvw, h.invol]

/-- The inner product of `σ`-fixed vectors is real. -/
theorem conj_inner_of_fixed (h : IsConj σ) {v w : K} (hv : σ v = v) (hw : σ w = w) :
    conj ⟪v, w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have := h.inner_map v w
  rw [hv, hw] at this
  rw [inner_conj_symm, this]

end IsConj

/-! ### The coordinatewise conjugation -/

section Euclid

variable {ι : Type*} [Fintype ι]

/-- The coordinatewise conjugation of `EuclideanSpace ℂ ι`. -/
def conjE (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => conj (x i)

@[simp] theorem conjE_apply (x : EuclideanSpace ℂ ι) (i : ι) : conjE x i = conj (x i) := rfl

theorem isConj_conjE : IsConj (conjE : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) where
  map_add v w := by ext i; simp
  map_smul c v := by ext i; simp
  invol v := by ext i; simp
  inner_map v w := by
    simp only [PiLp.inner_apply, conjE_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]

theorem conjE_single [DecidableEq ι] (i : ι) (r : ℝ) :
    conjE (EuclideanSpace.single i (r : ℂ)) = EuclideanSpace.single i (r : ℂ) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

end Euclid

/-! ### The conjugation fixing an orthonormal basis -/

section Basis

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {ι : Type*} [Fintype ι]

/-- The conjugation fixing the vectors of the orthonormal basis `b`. -/
def obConj (b : OrthonormalBasis ι ℂ K) (v : K) : K := b.repr.symm (conjE (b.repr v))

theorem isConj_obConj (b : OrthonormalBasis ι ℂ K) : IsConj (obConj b) where
  map_add v w := by simp [obConj, isConj_conjE.map_add]
  map_smul c v := by simp [obConj, isConj_conjE.map_smul]
  invol v := by simp [obConj, isConj_conjE.invol]
  inner_map v w := by
    simp only [obConj, LinearIsometryEquiv.inner_map_map]
    rw [isConj_conjE.inner_map, LinearIsometryEquiv.inner_map_map]

theorem obConj_basis [DecidableEq ι] (b : OrthonormalBasis ι ℂ K) (i : ι) : obConj b (b i) = b i := by
  rw [obConj, b.repr_self, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, conjE_single,
    Complex.ofReal_one, ← b.repr_self, LinearIsometryEquiv.symm_apply_apply]

theorem obConj_reindex {ι' : Type*} [Fintype ι'] (b : OrthonormalBasis ι ℂ K) (e : ι ≃ ι') (v : K) :
    obConj (b.reindex e) v = obConj b v := by
  apply (b.repr).injective
  ext i
  simp only [obConj, LinearIsometryEquiv.apply_symm_apply, conjE_apply]
  have h1 : ∀ x : K, (b.reindex e).repr x (e i) = b.repr x i := fun x => by
    rw [OrthonormalBasis.repr_reindex, Equiv.symm_apply_apply]
  have h2 := h1 ((b.reindex e).repr.symm (conjE ((b.reindex e).repr v)))
  rw [LinearIsometryEquiv.apply_symm_apply, conjE_apply, h1] at h2
  exact h2.symm

end Basis

/-! ### The standard conjugation -/

section Std

variable (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The conjugation fixing `stdOrthonormalBasis ℂ K`. -/
def stdConj : K → K := obConj (stdOrthonormalBasis ℂ K)

theorem isConj_stdConj : IsConj (stdConj K) := isConj_obConj _

theorem stdConj_basis (i : Fin (finrank ℂ K)) :
    stdConj K (stdOrthonormalBasis ℂ K i) = stdOrthonormalBasis ℂ K i :=
  obConj_basis _ i

end Std

section StdU

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- A unitary of `EuclideanSpace ℂ ι` carrying the coordinatewise conjugation to `stdConj`. -/
def stdU : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  ((stdOrthonormalBasis ℂ (EuclideanSpace ℂ ι)).reindex
    (Fintype.equivOfCardEq (α := Fin (finrank ℂ (EuclideanSpace ℂ ι))) (β := ι) (by simp))).repr.symm

theorem stdConj_stdU (x : EuclideanSpace ℂ ι) :
    stdConj (EuclideanSpace ℂ ι) (stdU ι x) = stdU ι (conjE x) := by
  rw [stdConj, ← obConj_reindex _ (Fintype.equivOfCardEq (α := Fin (finrank ℂ (EuclideanSpace ℂ ι))) (β := ι) (by simp)), obConj, stdU,
    LinearIsometryEquiv.apply_symm_apply]

end StdU

end Subset
