/-
`subset.tex`, Proposition 9.1(b) (`prop:real-transfer`), the remaining parts: Proposition 6.1
(`prop:spectrum`) and Lemma 6.2 (`lem:norm-lower`) for `R`; Corollary 6.3 (`cor:taper-balls`) and
Proposition 6.6 (`prop:tuples-mixing`) with `𝒜(T)`, `ℂ[T]`, `ℂ[z]` replaced by `𝒜_ℝ(R)`, `ℝ[R]`, `ℝ[z]`.
The proofs are those of `Subset/SharpNorms.lean` and `Subset/Tuples.lean`, from `MainIReal`.

The last assertion of Proposition 6.6(a) ("a complex-linear subspace if `r = 0` or `s = 0`") does not
transfer: see `RealStdTower.orbit_closure_not_complexLinear` (`Subset/RealOrbits.lean`).
-/

import Subset.RealSharp
import Subset.Tuples

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem aeval_real_mem_closure (T : H →L[ℂ] H) (p : ℝ[X]) :
    aeval T p ∈ closure (Set.range fun p : ℝ[X] => aeval T p) :=
  subset_closure ⟨p, rfl⟩

theorem aeval_C_mul_real (T : H →L[ℂ] H) (c : ℝ) (p : ℝ[X]) :
    aeval T (C c * p) = ((c : ℂ)) • aeval T p := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ← Complex.coe_smul]

/-- `𝒫^ℝ_C = {p(T) : p ∈ ℝ[z], ‖p(T)‖ ≤ C}` (Corollary 6.3 with `ℝ[z]` in place of `ℂ[z]`). -/
def polyBallR (T : H →L[ℂ] H) (C : ℝ) : Set (H →L[ℂ] H) :=
  {A | ∃ p : ℝ[X], A = aeval T p ∧ ‖aeval T p‖ ≤ C}

theorem MainIReal.mem_sotsClosure_powBall {T : H →L[ℂ] H} (hi : MainIReal T) (k N : ℕ) (hk : 1 ≤ k)
    {A : H →L[ℂ] H} (hA : A ∈ closure (Set.range fun p : ℝ[X] => aeval T p)) {C : ℝ}
    (hC : max 1 ‖A‖ < C) : A ∈ sotsClosure (powBall T k N C) := by
  obtain ⟨n, hn, h1, h2, h3⟩ := hi A hA k hk
  refine mem_sotsClosure_of_tendsto (fun j => T ^ (k * n j)) ?_ h1 (fun x => ?_)
  · filter_upwards [(tendsto_order.1 h3).2 _ hC, eventually_ge_atTop N] with j hj hjN
    exact ⟨n j, hjN.trans hn.le_apply, rfl, hj⟩
  · simp only [adjoint_pow']
    exact h2 x

theorem powBall_subset_polyBallR (T : H →L[ℂ] H) (k N : ℕ) (C : ℝ) :
    powBall T k N C ⊆ polyBallR T C := by
  rintro _ ⟨n, -, rfl, hn⟩
  exact ⟨X ^ (k * n), by rw [aeval_X_pow], by rw [aeval_X_pow]; exact hn.le⟩

/-- **Corollary 6.3(a)** for `ℝ[z]` (Proposition 9.1(b)): if `C > 1`, the strong-* closures of
`𝒰_{k,N,C}` and of `𝒫^ℝ_C` coincide. -/
theorem MainIReal.taper_balls_a {T : H →L[ℂ] H} (hi : MainIReal T) (k N : ℕ) (hk : 1 ≤ k)
    (_hN : 1 ≤ N) (C : ℝ) (hC : 1 < C) :
    sotsClosure (powBall T k N C) = sotsClosure (polyBallR T C) := by
  refine Set.Subset.antisymm (sotsClosure_mono (powBall_subset_polyBallR T k N C)) ?_
  rw [← sotsClosure_idem (powBall T k N C)]
  refine sotsClosure_mono ?_
  rintro _ ⟨p, rfl, hp⟩
  refine mem_sotsClosure_of_norm fun ε hε => ?_
  set t : ℝ := min (1 / 2) (ε / (2 * (C + 1))) with ht
  have hC0 : 0 < C + 1 := by linarith
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have hnc : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨((1 - t : ℝ) : ℂ) • aeval T p, hi.mem_sotsClosure_powBall k N hk
    (by rw [← aeval_C_mul_real]; exact aeval_real_mem_closure T _) ?_, ?_⟩
  · rw [norm_smul, hnc]
    refine max_lt hC ?_
    have h0 := norm_nonneg (aeval T p)
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; linarith
    · nlinarith
  · have e : ((1 - t : ℝ) : ℂ) • aeval T p - aeval T p = ((-t : ℝ) : ℂ) • aeval T p := by
      push_cast
      module
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    have h1 : t * ‖aeval T p‖ ≤ t * C := mul_le_mul_of_nonneg_left hp ht0.le
    have h2 : t ≤ ε / (2 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith

/-- **Corollary 6.3(a)**, second statement, for `ℝ[T]`: the strong-* closures of `{T^{kn} : n ≥ 0}`
and of `ℝ[T]` coincide. -/
theorem MainIReal.taper_balls_a' {T : H →L[ℂ] H} (hi : MainIReal T) (k : ℕ) (hk : 1 ≤ k) :
    sotsClosure (Set.range fun n : ℕ => T ^ (k * n)) =
      sotsClosure (Set.range fun p : ℝ[X] => aeval T p) := by
  refine Set.Subset.antisymm (sotsClosure_mono ?_) ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨X ^ (k * n), by simp⟩
  · rw [← sotsClosure_idem (Set.range fun n : ℕ => T ^ (k * n))]
    refine sotsClosure_mono ?_
    rintro _ ⟨p, rfl⟩
    refine sotsClosure_mono ?_ (hi.mem_sotsClosure_powBall k 1 hk (aeval_real_mem_closure T p)
      (C := max 1 ‖aeval T p‖ + 1) (by linarith))
    rintro _ ⟨n, -, rfl, -⟩
    exact ⟨n, rfl⟩

/-- **Corollary 6.3(b)** for `ℝ[z]`: `closure 𝒫^ℝ_1 = ⋂_{δ > 0} closure 𝒰_{k,N,1+δ}`. -/
theorem MainIReal.taper_balls_b {T : H →L[ℂ] H} (hi : MainIReal T) (k N : ℕ) (hk : 1 ≤ k)
    (hN : 1 ≤ N) :
    sotsClosure (polyBallR T 1) = ⋂ δ : {δ : ℝ // 0 < δ}, sotsClosure (powBall T k N (1 + δ)) := by
  have hrw : ∀ δ : {δ : ℝ // 0 < δ}, sotsClosure (powBall T k N (1 + δ)) =
      sotsClosure (polyBallR T (1 + δ)) := fun δ =>
    hi.taper_balls_a k N hk hN _ (by linarith [δ.2])
  simp only [hrw]
  refine Set.Subset.antisymm (Set.subset_iInter fun δ => sotsClosure_mono ?_) ?_
  · rintro _ ⟨p, rfl, hp⟩
    exact ⟨p, rfl, hp.trans (by linarith [δ.2])⟩
  · intro A hA
    rw [Set.mem_iInter] at hA
    have hscale : ∀ δ : ℝ, 0 < δ → (((1 + δ)⁻¹ : ℝ) : ℂ) • A ∈ sotsClosure (polyBallR T 1) := by
      intro δ hδ F ε hε
      obtain ⟨_, ⟨p, rfl, hp⟩, hB⟩ := hA ⟨δ, hδ⟩ F ε hε
      have hc0 : 0 < (1 + δ)⁻¹ := by positivity
      have hc1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hnc : ‖(((1 + δ)⁻¹ : ℝ) : ℂ)‖ = (1 + δ)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have hev := aeval_C_mul_real T (1 + δ)⁻¹ p
      refine ⟨(((1 + δ)⁻¹ : ℝ) : ℂ) • aeval T p, ⟨C ((1 + δ)⁻¹) * p, hev.symm, ?_⟩,
        fun x hx => ⟨?_, ?_⟩⟩
      · rw [hev, norm_smul, hnc, inv_mul_le_iff₀ (by positivity), mul_one]
        exact hp
      · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, ← smul_sub, norm_smul,
          hnc]
        have := (hB x hx).1
        have h0 := norm_nonneg (aeval T p x - A x)
        nlinarith
      · rw [map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smul_apply, ← smul_sub, norm_smul, RingHomIsometric.norm_map, hnc]
        have := (hB x hx).2
        have h0 := norm_nonneg (adjoint (aeval T p) x - adjoint A x)
        nlinarith
    refine mem_sotsClosure_of_norm fun ε hε => ?_
    set δ := ε / (‖A‖ + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    refine ⟨_, hscale δ hδ0, ?_⟩
    have e : (((1 + δ)⁻¹ : ℝ) : ℂ) • A - A = (((1 + δ)⁻¹ - 1 : ℝ) : ℂ) • A := by
      push_cast
      module
    have h1 : (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) := by field_simp; ring
    rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, h1, abs_neg,
      abs_of_pos (by positivity)]
    have h2 : δ / (1 + δ) ≤ δ := div_le_self hδ0.le (by linarith)
    have h3 : δ * (‖A‖ + 1) = ε := by rw [hδ]; field_simp
    have h4 := norm_nonneg A
    nlinarith

/-- The set `{(p(T)x_1, …, p(T)x_r, p(T)†y_1, …, p(T)†y_s) : p ∈ ℝ[z]}`. -/
def tuplePolyR (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    Set ((Fin r → H) × (Fin s → H)) :=
  Set.range fun p : ℝ[X] => (fun i => aeval T p (x i), fun j => adjoint (aeval T p) (y j))

/-- **Proposition 6.6(a)** for `ℝ[z]` (Proposition 9.1(b)): the closure of the orbit of a tuple under
`T^{kn}`, `(T†)^{kn}` is the closure of the tuples `(p(T)x_i, p(T)†y_j)`, `p ∈ ℝ[z]`. -/
theorem MainIReal.tuples_closure {T : H →L[ℂ] H} (hi : MainIReal T) (k : ℕ) (hk : 1 ≤ k) {r s : ℕ}
    (x : Fin r → H) (y : Fin s → H) :
    closure (tupleOrbit T k x y) = closure (tuplePolyR T x y) := by
  classical
  refine Set.Subset.antisymm (closure_mono ?_) ?_
  · rintro _ ⟨n, rfl⟩
    refine ⟨X ^ (k * n), ?_⟩
    simp only [aeval_X_pow, adjoint_pow']
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨p, rfl⟩
  have hmem : aeval T p ∈ sotsClosure (Set.range fun n : ℕ => T ^ (k * n)) := by
    rw [hi.taper_balls_a' k hk]
    exact subset_sotsClosure _ ⟨p, rfl⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem (Finset.univ.image x ∪ Finset.univ.image y) ε hε
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [dist_comm, dist_eq_norm]
    exact (hn (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))).1
  · have h2 :=
      (hn (y j) (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))).2
    rw [adjoint_pow'] at h2
    rw [dist_comm, dist_eq_norm]
    exact h2

/-- The tuples `(p(T)x_i, p(T)†y_j)`, `p ∈ ℝ[z]`, form a real-linear subspace. -/
def tuplePolyRSub (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    Submodule ℝ ((Fin r → H) × (Fin s → H)) where
  carrier := tuplePolyR T x y
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨p + q, ?_⟩
    ext <;> simp
  zero_mem' := ⟨0, by ext <;> simp⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨C c * p, ?_⟩
    ext i
    · simp only [aeval_C_mul_real, Prod.smul_fst, Pi.smul_apply, ContinuousLinearMap.smul_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm
    · simp only [aeval_C_mul_real, Prod.smul_snd, Pi.smul_apply, map_smulₛₗ, Complex.conj_ofReal,
        ContinuousLinearMap.smul_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm

/-- **Proposition 6.6(a)** for `ℝ[z]`: the closure is a real-linear subspace. -/
theorem MainIReal.tuples_real {T : H →L[ℂ] H} (hi : MainIReal T) (k : ℕ) (hk : 1 ≤ k) {r s : ℕ}
    (x : Fin r → H) (y : Fin s → H) :
    ∃ M : Submodule ℝ ((Fin r → H) × (Fin s → H)),
      (M : Set ((Fin r → H) × (Fin s → H))) = closure (tupleOrbit T k x y) := by
  refine ⟨(tuplePolyRSub T x y).topologicalClosure, ?_⟩
  rw [hi.tuples_closure k hk, Submodule.topologicalClosure_coe]
  rfl

/-- **Proposition 6.6(c)** from `MainIReal`: neither `T` nor `T†` is topologically mixing. -/
theorem MainIReal.not_topMixing [Nontrivial H] {T : H →L[ℂ] H} (hi : MainIReal T) :
    ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) := by
  obtain ⟨n, hn, -, -, h3⟩ := hi 0 (by simpa using aeval_real_mem_closure T 0) 1 le_rfl
  rw [norm_zero, max_eq_left zero_le_one] at h3
  have hev : ∀ᶠ j in atTop, ‖T ^ (1 * n j)‖ ≤ 2 :=
    (h3.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))).mono fun _ h => h.le
  have hfreq : ∃ᶠ m : ℕ in atTop, ‖T ^ m‖ ≤ 2 := by
    rw [frequently_atTop]
    intro N
    obtain ⟨j, hj1, hj2⟩ := (hev.and (eventually_ge_atTop N)).exists
    exact ⟨1 * n j, by rw [one_mul]; exact hj2.trans hn.le_apply, hj1⟩
  refine ⟨not_topMixing_of_frequently' T hfreq, not_topMixing_of_frequently' _ ?_⟩
  refine hfreq.mono fun m hm => ?_
  rwa [← adjoint_pow', LinearIsometryEquiv.norm_map]

end General

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- **Proposition 9.1(b)**, Proposition 6.1 (`prop:spectrum`) for `R`. -/
theorem real_spectrum :
    spectrum ℂ 𝔯.R = Metric.closedBall 0 1 ∧ essSpectrum 𝔯.R = Metric.closedBall 0 1 ∧
      lreSpectrum 𝔯.R = Metric.closedBall 0 1 :=
  𝔯.hR.spectrum_eq 𝔯.hι 𝔯.specHyp

/-- **Proposition 9.1(b)**, Lemma 6.2 (`lem:norm-lower`) for `R`. -/
theorem real_norm_lower (m : ℕ → ℕ) (A : L2C →L[ℂ] L2C)
    (hA : ∀ x, Tendsto (fun j => (𝔯.R ^ m j) x) atTop (𝓝 (A x))) :
    ((max 1 ‖A‖ : ℝ) : EReal) ≤ liminf (fun j => ((‖𝔯.R ^ m j‖ : ℝ) : EReal)) atTop :=
  𝔯.hR.norm_lower 𝔯.hι 𝔯.specHyp m A hA

end RealStdTower

end Subset
