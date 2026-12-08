/-
Appendix A of `subset.tex` ("The original rows"), part 1: Lemma A.1 (`lem:affine-criterion`, the affine
criterion).

The strong and the strong-* closure of a set `𝒜` of operators are defined by the basic neighbourhoods of
the two topologies: `A` is in the strong closure of `𝒜` if for every finite set `F ⊆ H` and every `ε > 0`
there is `B ∈ 𝒜` with `‖B x − A x‖ < ε` for all `x ∈ F`; for the strong-* closure also
`‖B† x − A† x‖ < ε`. Both are instances of `Subset.opClosure` (`star = false / true`), so that the
semigroup argument of the paper is written once.

* `Subset.affine_criterion` : Lemma A.1, both sentences, as stated in the paper.

The proof follows the paper: the closure `𝒮` of the powers is a semigroup (`opClosure_powers_mul`, by the
two approximations of the paper), it contains the scalars and the operators `T − z`, hence `ℂ[T]`
(factorisation); evaluation at `x`; adjoints and the orthogonal-complement argument in the strong-* case.
-/

import Subset.TowerLemmas

open Polynomial
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `B` is `(F, ε)`-close to `A` in the strong (`star = false`) or strong-* (`star = true`) topology. -/
def OpNear (star : Bool) (B A : H →L[ℂ] H) (F : Finset H) (ε : ℝ) : Prop :=
  ∀ x ∈ F, ‖B x - A x‖ < ε ∧ (star = true → ‖adjoint B x - adjoint A x‖ < ε)

/-- The closure of a set of operators in the strong (`star = false`) or strong-* (`star = true`)
topology, in terms of basic neighbourhoods. -/
def opClosure (star : Bool) (𝒜 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {A | ∀ (F : Finset H) (ε : ℝ), 0 < ε → ∃ B ∈ 𝒜, OpNear star B A F ε}

/-- The strong closure of a set of operators. -/
abbrev strongClosure (𝒜 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) := opClosure false 𝒜

/-- The strong-* closure of a set of operators. -/
abbrev strongStarClosure (𝒜 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) := opClosure true 𝒜

/-- The set of powers `{T^n : n ≥ 0}`. -/
def powerSet (T : H →L[ℂ] H) : Set (H →L[ℂ] H) := Set.range fun n : ℕ => T ^ n

/-- The set `ℂ[T]` of polynomials in `T`. -/
def polySet (T : H →L[ℂ] H) : Set (H →L[ℂ] H) := Set.range fun p : ℂ[X] => aeval T p

theorem mem_strongClosure {𝒜 : Set (H →L[ℂ] H)} {A : H →L[ℂ] H} :
    A ∈ strongClosure 𝒜 ↔
      ∀ (F : Finset H) (ε : ℝ), 0 < ε → ∃ B ∈ 𝒜, ∀ x ∈ F, ‖B x - A x‖ < ε := by
  simp [strongClosure, opClosure, OpNear]

theorem mem_strongStarClosure {𝒜 : Set (H →L[ℂ] H)} {A : H →L[ℂ] H} :
    A ∈ strongStarClosure 𝒜 ↔
      ∀ (F : Finset H) (ε : ℝ), 0 < ε → ∃ B ∈ 𝒜, ∀ x ∈ F,
        ‖B x - A x‖ < ε ∧ ‖adjoint B x - adjoint A x‖ < ε := by
  simp [strongStarClosure, opClosure, OpNear]

section Closure

variable {star : Bool} {𝒜 ℬ : Set (H →L[ℂ] H)}

theorem subset_opClosure : 𝒜 ⊆ opClosure star 𝒜 := fun A hA F ε hε =>
  ⟨A, hA, fun x _ => ⟨by simpa using hε, fun _ => by simpa using hε⟩⟩

theorem opClosure_mono (h : 𝒜 ⊆ ℬ) : opClosure star 𝒜 ⊆ opClosure star ℬ := fun A hA F ε hε => by
  obtain ⟨B, hB, hBA⟩ := hA F ε hε
  exact ⟨B, h hB, hBA⟩

/-- The strong-* closure is contained in the strong closure. -/
theorem opClosure_true_subset : opClosure true 𝒜 ⊆ opClosure false 𝒜 := fun A hA F ε hε => by
  obtain ⟨B, hB, hBA⟩ := hA F ε hε
  exact ⟨B, hB, fun x hx => ⟨(hBA x hx).1, fun h => absurd h (by simp)⟩⟩

/-- The closure is closed. -/
theorem opClosure_opClosure : opClosure star (opClosure star 𝒜) ⊆ opClosure star 𝒜 := by
  intro A hA F ε hε
  obtain ⟨B, hB, hBA⟩ := hA F (ε / 2) (by positivity)
  obtain ⟨C, hC, hCB⟩ := hB F (ε / 2) (by positivity)
  refine ⟨C, hC, fun x hx => ⟨?_, fun hs => ?_⟩⟩
  · have h1 := (hBA x hx).1
    have h2 := (hCB x hx).1
    have h3 := norm_sub_le_norm_sub_add_norm_sub (C x) (B x) (A x)
    linarith
  · have h1 := (hBA x hx).2 hs
    have h2 := (hCB x hx).2 hs
    have h3 := norm_sub_le_norm_sub_add_norm_sub (adjoint C x) (adjoint B x) (adjoint A x)
    linarith

/-- Multiplication on the left by a fixed operator is continuous. -/
theorem mul_left_mem_opClosure (C : H →L[ℂ] H) {A : H →L[ℂ] H} (hA : A ∈ opClosure star 𝒜) :
    C * A ∈ opClosure star ((fun B => C * B) '' 𝒜) := by
  classical
  intro F ε hε
  have hC : 0 < ‖C‖ + 1 := by positivity
  obtain ⟨B, hB, hBA⟩ := hA (F ∪ F.image (adjoint C)) (ε / (‖C‖ + 1)) (by positivity)
  refine ⟨C * B, ⟨B, hB, rfl⟩, fun x hx => ⟨?_, fun hs => ?_⟩⟩
  · have h1 := (hBA x (Finset.mem_union_left _ hx)).1
    have h2 : ‖(C * B) x - (C * A) x‖ ≤ ‖C‖ * ‖B x - A x‖ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← map_sub]
      exact C.le_opNorm _
    have h3 : ‖C‖ * ‖B x - A x‖ ≤ (‖C‖ + 1) * ‖B x - A x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : (‖C‖ + 1) * ‖B x - A x‖ < ε := by
      rw [lt_div_iff₀ hC] at h1
      linarith
    linarith
  · have h1 := (hBA (adjoint C x)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))).2 hs
    have e : ∀ D : H →L[ℂ] H, adjoint (C * D) x = adjoint D (adjoint C x) := fun D => by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
    rw [e, e]
    refine h1.trans_le (div_le_self hε.le ?_)
    linarith [norm_nonneg C]

/-- Multiplication on the right by a fixed operator is continuous. -/
theorem mul_right_mem_opClosure (C : H →L[ℂ] H) {A : H →L[ℂ] H} (hA : A ∈ opClosure star 𝒜) :
    A * C ∈ opClosure star ((fun B => B * C) '' 𝒜) := by
  classical
  intro F ε hε
  have hC : 0 < ‖C‖ + 1 := by positivity
  obtain ⟨B, hB, hBA⟩ := hA (F ∪ F.image C) (ε / (‖C‖ + 1)) (by positivity)
  refine ⟨B * C, ⟨B, hB, rfl⟩, fun x hx => ⟨?_, fun hs => ?_⟩⟩
  · have h1 := (hBA (C x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))).1
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine h1.trans_le (div_le_self hε.le ?_)
    linarith [norm_nonneg C]
  · have h1 := (hBA x (Finset.mem_union_left _ hx)).2 hs
    have e : ∀ D : H →L[ℂ] H, adjoint (D * C) x = adjoint C (adjoint D x) := fun D => by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]; rfl
    rw [e, e, ← map_sub]
    have h2 : ‖adjoint C (adjoint B x - adjoint A x)‖ ≤ ‖C‖ * ‖adjoint B x - adjoint A x‖ := by
      have := (adjoint C).le_opNorm (adjoint B x - adjoint A x)
      rwa [LinearIsometryEquiv.norm_map] at this
    have h3 : ‖C‖ * ‖adjoint B x - adjoint A x‖ ≤ (‖C‖ + 1) * ‖adjoint B x - adjoint A x‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h4 : (‖C‖ + 1) * ‖adjoint B x - adjoint A x‖ < ε := by
      rw [lt_div_iff₀ hC] at h1
      linarith
    linarith

end Closure

variable {star : Bool}

/-- Proof of Lemma A.1, first step: the closure `𝒮` of the powers is a semigroup. If `A, B ∈ 𝒮`,
approximating `B` gives `T^n B ∈ 𝒮`, and then approximating `A` gives `A B ∈ 𝒮`. -/
theorem opClosure_powers_mul (T : H →L[ℂ] H) {A B : H →L[ℂ] H}
    (hA : A ∈ opClosure star (powerSet T)) (hB : B ∈ opClosure star (powerSet T)) :
    A * B ∈ opClosure star (powerSet T) := by
  have h1 : ∀ n : ℕ, T ^ n * B ∈ opClosure star (powerSet T) := by
    intro n
    refine opClosure_mono ?_ (mul_left_mem_opClosure (T ^ n) hB)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨n + k, by simp only [pow_add]⟩
  refine opClosure_opClosure (opClosure_mono ?_ (mul_right_mem_opClosure B hA))
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact h1 n

/-- The closure of the powers, as a submonoid of the operators. -/
def powersClosure (star : Bool) (T : H →L[ℂ] H) : Submonoid (H →L[ℂ] H) where
  carrier := opClosure star (powerSet T)
  one_mem' := subset_opClosure ⟨0, pow_zero T⟩
  mul_mem' := fun hA hB => opClosure_powers_mul T hA hB

/-- Proof of Lemma A.1, second step: if the closure `𝒮` of the powers contains the operators `aI + bT`
with `|a| + |b| ≤ ϱ`, where `ϱ > 1`, then it contains `ℂ[T]` (scalars are products of numbers of modulus
at most `ϱ`; a non-zero multiple of `T − z` lies in the affine ball; factorisation). -/
theorem aeval_mem_opClosure_powers (T : H →L[ℂ] H) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (h : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ ϱ → a • (1 : H →L[ℂ] H) + b • T ∈ opClosure star (powerSet T))
    (p : ℂ[X]) : aeval T p ∈ opClosure star (powerSet T) := by
  set S : Submonoid ℂ[X] := (powersClosure star T).comap (aeval T) with hS
  have hϱ0 : 0 < ϱ := by linarith
  have hL : ∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ ϱ → C a + C b * X ∈ S := by
    intro a b hab
    have := h a b hab
    show aeval T (C a + C b * X) ∈ opClosure star (powerSet T)
    simpa [Algebra.algebraMap_eq_smul_one] using this
  -- all scalars
  have hconst : ∀ a : ℂ, C a ∈ S := by
    intro a
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ hϱ
    have hne : ((ϱ : ℂ)) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.2 hϱ0.ne')
    have e : C a = (C (ϱ : ℂ) + C 0 * X) ^ n * (C (a / (ϱ : ℂ) ^ n) + C 0 * X) := by
      rw [map_zero, zero_mul, add_zero, add_zero, ← C_pow, ← C_mul, mul_div_cancel₀ _ hne]
    rw [e]
    refine mul_mem (pow_mem (hL _ _ ?_) n) (hL _ _ ?_)
    · rw [norm_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg hϱ0.le]
    · rw [norm_zero, add_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hϱ0.le,
        div_le_iff₀ (pow_pos hϱ0 n)]
      have : (1 : ℝ) ≤ ϱ := hϱ.le
      nlinarith [pow_pos hϱ0 n]
  -- all `X + a`
  have hlin : ∀ a : ℂ, X + C a ∈ S := by
    intro a
    set lam : ℝ := ϱ / (1 + ‖a‖) with hlam
    have h1 : 0 < 1 + ‖a‖ := by positivity
    have hl0 : 0 < lam := div_pos hϱ0 h1
    have hlne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
    have e : X + C a = C ((lam : ℂ)⁻¹) * (C ((lam : ℂ) * a) + C (lam : ℂ) * X) := by
      rw [mul_add, ← C_mul, ← mul_assoc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlne, one_mul,
        C_1, one_mul, add_comm]
    rw [e]
    refine mul_mem (hconst _) (hL _ _ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
    have : lam * (1 + ‖a‖) = ϱ := div_mul_cancel₀ _ h1.ne'
    linarith
  refine Submonoid.closure_le (S := S).2 ?_ (IsAlgClosed.splits p)
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact hconst a
  · exact hlin a

/-- Evaluation at `x` is continuous: if `A` is in the strong closure of the powers of `T`, then `A x` is
in the closure of the orbit of `x`. -/
theorem apply_mem_closure_orbit (T : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A ∈ opClosure star (powerSet T)) (x : H) :
    A x ∈ closure (Set.range fun n : ℕ => (T ^ n) x) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hA {x} ε hε
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (hn x (Finset.mem_singleton_self x)).1

/-- If every non-zero vector is cyclic for `T`, then every non-zero vector is cyclic for `T†`: the
orthogonal complement of a `T†`-invariant subspace is `T`-invariant. (Here in the form: a vector
orthogonal to all `p(T†) x` is orthogonal to `x`'s … hence zero.) -/
theorem dense_adjoint_of_dense (T : H →L[ℂ] H)
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x)) (x : H) (hx : x ≠ 0) :
    Dense (Set.range fun p : ℂ[X] => aeval (adjoint T) p x) := by
  let M := LinearMap.range
    ((ContinuousLinearMap.apply ℂ H x).toLinearMap ∘ₗ (aeval (adjoint T)).toLinearMap)
  have hM : Dense (M : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    by_contra hy0
    -- `x` is orthogonal to all `p(T) y`, which are dense
    have h0 : ∀ p : ℂ[X], ⟪x, aeval T p y⟫_ℂ = 0 := by
      intro p
      have h1 : aeval (adjoint T) (p.map (starRingEnd ℂ)) x ∈ M := ⟨_, rfl⟩
      have h2 := (Submodule.mem_orthogonal M y).1 hy _ h1
      rw [aeval_adjoint, ContinuousLinearMap.adjoint_inner_left] at h2
      exact h2
    have h3 : ∀ z ∈ closure (Set.range fun p : ℂ[X] => aeval T p y), ⟪x, z⟫_ℂ = 0 := by
      intro z hz
      refine closure_minimal (s := Set.range fun p : ℂ[X] => aeval T p y)
        (t := {z | ⟪x, z⟫_ℂ = 0}) ?_ ?_ hz
      · rintro _ ⟨p, rfl⟩
        exact h0 p
      · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have h4 := h3 x (by rw [(hcyc y hy0).closure_eq]; trivial)
    exact hx (inner_self_eq_zero.1 h4)
  refine hM.mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, rfl⟩

/-- **Lemma A.1** (`lem:affine-criterion`, the affine criterion). Let `T` be a bounded operator on `H`
for which every non-zero vector is cyclic, and let `ϱ > 1`.
* If the strong closure of `{T^n}` contains every `aI + bT` with `|a| + |b| ≤ ϱ`, then it contains
  `ℂ[T]`, and every non-zero vector is hypercyclic for `T`.
* If the strong-* closure of `{T^n}` contains these operators, it is equal to the strong-* closure of
  `ℂ[T]`, and every non-zero vector is also hypercyclic for `T†`. -/
theorem affine_criterion (T : H →L[ℂ] H)
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x))
    (ϱ : ℝ) (hϱ : 1 < ϱ) :
    ((∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ ϱ → a • (1 : H →L[ℂ] H) + b • T ∈ strongClosure (powerSet T)) →
      polySet T ⊆ strongClosure (powerSet T) ∧
      ∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) ∧
    ((∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ ϱ → a • (1 : H →L[ℂ] H) + b • T ∈ strongStarClosure (powerSet T)) →
      strongStarClosure (powerSet T) = strongStarClosure (polySet T) ∧
      (∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) ∧
      ∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => (adjoint T ^ n) x)) := by
  have first : ∀ (T : H →L[ℂ] H),
      (∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x)) →
      polySet T ⊆ strongClosure (powerSet T) →
      ∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x) := by
    intro T hcyc hpoly x hx
    refine dense_closure.1 ((hcyc x hx).mono ?_)
    rintro _ ⟨p, rfl⟩
    exact apply_mem_closure_orbit T (hpoly ⟨p, rfl⟩) x
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpoly : polySet T ⊆ strongClosure (powerSet T) := by
      rintro _ ⟨p, rfl⟩
      exact aeval_mem_opClosure_powers T hϱ h p
    exact ⟨hpoly, first T hcyc hpoly⟩
  · have hpoly : polySet T ⊆ strongStarClosure (powerSet T) := by
      rintro _ ⟨p, rfl⟩
      exact aeval_mem_opClosure_powers T hϱ h p
    have hpow : powerSet T ⊆ polySet T := by
      rintro _ ⟨n, rfl⟩
      exact ⟨X ^ n, by simp⟩
    refine ⟨Set.Subset.antisymm (opClosure_mono hpow)
      ((opClosure_mono hpoly).trans opClosure_opClosure),
      first T hcyc (hpoly.trans opClosure_true_subset), ?_⟩
    -- taking adjoints: every polynomial in `T†` is a strong limit of powers of `T†`
    refine first (adjoint T) (dense_adjoint_of_dense T hcyc) ?_
    rintro _ ⟨p, rfl⟩
    intro F ε hε
    have hmem : aeval T (p.map (starRingEnd ℂ)) ∈ strongStarClosure (powerSet T) :=
      hpoly ⟨_, rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem F ε hε
    refine ⟨adjoint T ^ n, ⟨n, rfl⟩, fun x hx => ⟨?_, fun hs => absurd hs (by simp)⟩⟩
    have h1 := (hn x hx).2 rfl
    have e1 : adjoint (T ^ n) = adjoint T ^ n := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    have e2 : adjoint (aeval T (p.map (starRingEnd ℂ))) = aeval (adjoint T) p := by
      rw [← aeval_adjoint, Polynomial.map_map]
      congr 1
      ext k
      simp
    rwa [e1, e2] at h1

end Subset
