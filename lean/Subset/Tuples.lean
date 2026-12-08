/-
Orbits of tuples (`subset.tex`, §6.e, Proposition 6.6 `prop:tuples-mixing`).
-/

import Subset.SharpNorms
import Subset.Transitive

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orbit of the tuple `(x_1, …, x_r, y_1, …, y_s)` under `T^{kn}` on the `x_i` and `(T†)^{kn}` on
the `y_j`, in `H^r × H^s`. -/
def tupleOrbit (T : H →L[ℂ] H) (k : ℕ) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    Set ((Fin r → H) × (Fin s → H)) :=
  Set.range fun n : ℕ => (fun i => (T ^ (k * n)) (x i), fun j => (adjoint T ^ (k * n)) (y j))

/-- The set `{(p(T)x_1, …, p(T)x_r, p(T)†y_1, …, p(T)†y_s) : p ∈ ℂ[z]}`. -/
def tuplePoly (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    Set ((Fin r → H) × (Fin s → H)) :=
  Set.range fun p : ℂ[X] => (fun i => aeval T p (x i), fun j => adjoint (aeval T p) (y j))

theorem tupleOrbit_subset_tuplePoly (T : H →L[ℂ] H) (k : ℕ) {r s : ℕ} (x : Fin r → H)
    (y : Fin s → H) : tupleOrbit T k x y ⊆ tuplePoly T x y := by
  rintro _ ⟨n, rfl⟩
  refine ⟨X ^ (k * n), ?_⟩
  simp only [aeval_X_pow, adjoint_pow']

/-- **Proposition 6.6(a)** (`prop:tuples-mixing`): the closure of the orbit of a tuple under
`T^{kn}`, `(T†)^{kn}` is the closure of the tuples `(p(T)x_i, p(T)†y_j)`. -/
theorem MainI.tuples_closure {T : H →L[ℂ] H} (hi : MainI T) (k : ℕ) (hk : 1 ≤ k) {r s : ℕ}
    (x : Fin r → H) (y : Fin s → H) :
    closure (tupleOrbit T k x y) = closure (tuplePoly T x y) := by
  classical
  refine Set.Subset.antisymm (closure_mono (tupleOrbit_subset_tuplePoly T k x y)) ?_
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

theorem tuplePoly_add (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H)
    {a b : (Fin r → H) × (Fin s → H)} (ha : a ∈ tuplePoly T x y) (hb : b ∈ tuplePoly T x y) :
    a + b ∈ tuplePoly T x y := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  refine ⟨p + q, ?_⟩
  ext <;> simp

theorem tuplePoly_zero (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    (0 : (Fin r → H) × (Fin s → H)) ∈ tuplePoly T x y := by
  refine ⟨0, ?_⟩
  ext <;> simp

/-- The tuples `(p(T)x_i, p(T)†y_j)` form a real-linear subspace. -/
def tuplePolyReal (T : H →L[ℂ] H) {r s : ℕ} (x : Fin r → H) (y : Fin s → H) :
    Submodule ℝ ((Fin r → H) × (Fin s → H)) where
  carrier := tuplePoly T x y
  add_mem' := tuplePoly_add T x y
  zero_mem' := tuplePoly_zero T x y
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨C (c : ℂ) * p, ?_⟩
    have hev : aeval T (C (c : ℂ) * p) = (c : ℂ) • aeval T p := by
      rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext i
    · simp only [hev, Prod.smul_fst, Pi.smul_apply, ContinuousLinearMap.smul_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm
    · simp only [hev, Prod.smul_snd, Pi.smul_apply, map_smulₛₗ, Complex.conj_ofReal,
        ContinuousLinearMap.smul_apply]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c _).symm

/-- **Proposition 6.6(a)**: the closure is a real-linear subspace. -/
theorem MainI.tuples_real {T : H →L[ℂ] H} (hi : MainI T) (k : ℕ) (hk : 1 ≤ k) {r s : ℕ}
    (x : Fin r → H) (y : Fin s → H) :
    ∃ M : Submodule ℝ ((Fin r → H) × (Fin s → H)),
      (M : Set ((Fin r → H) × (Fin s → H))) = closure (tupleOrbit T k x y) := by
  refine ⟨(tuplePolyReal T x y).topologicalClosure, ?_⟩
  rw [hi.tuples_closure k hk, Submodule.topologicalClosure_coe]
  rfl

/-- **Proposition 6.6(a)**: the closure is a complex-linear subspace if `r = 0` or `s = 0`. -/
theorem MainI.tuples_complex {T : H →L[ℂ] H} (hi : MainI T) (k : ℕ) (hk : 1 ≤ k) {r s : ℕ}
    (hrs : r = 0 ∨ s = 0) (x : Fin r → H) (y : Fin s → H) :
    ∃ M : Submodule ℂ ((Fin r → H) × (Fin s → H)),
      (M : Set ((Fin r → H) × (Fin s → H))) = closure (tupleOrbit T k x y) := by
  have hev : ∀ (c : ℂ) (p : ℂ[X]), aeval T (C c * p) = c • aeval T p := fun c p => by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  let M₀ : Submodule ℂ ((Fin r → H) × (Fin s → H)) :=
    { carrier := tuplePoly T x y
      add_mem' := tuplePoly_add T x y
      zero_mem' := tuplePoly_zero T x y
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        rcases hrs with h | h
        · subst h
          refine ⟨C (starRingEnd ℂ c) * p, ?_⟩
          ext i
          · exact i.elim0
          · simp [hev, map_smulₛₗ]
        · subst h
          refine ⟨C c * p, ?_⟩
          ext i
          · simp [hev]
          · exact i.elim0 }
  refine ⟨M₀.topologicalClosure, ?_⟩
  rw [hi.tuples_closure k hk, Submodule.topologicalClosure_coe]
  rfl

/-- **Proposition 6.6(b)**: the closure of the orbit of `(x, y) ≠ (0, 0)` under `T ⊕ T†` is contained in
the proper closed set `{(u, v) : ⟨u, y⟩ = ⟨x, v⟩}` (inner products linear in the first variable, as in the
paper: `⟨u, y⟩ = ⟪y, u⟫`). This holds for every bounded operator `T`. -/
theorem orbit_sum_adjoint (T : H →L[ℂ] H) (x y : H) (hxy : (x, y) ≠ (0, 0)) :
    closure (Set.range fun n : ℕ => ((T ^ n) x, (adjoint T ^ n) y)) ⊆
        {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} ∧
      IsClosed {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} ∧
      {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} ≠ Set.univ := by
  have hcl : IsClosed {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_snd.inner continuous_const)
  refine ⟨closure_minimal ?_ hcl, hcl, fun h => ?_⟩
  · rintro _ ⟨n, rfl⟩
    change ⟪y, (T ^ n) x⟫_ℂ = ⟪(adjoint T ^ n) y, x⟫_ℂ
    rw [← adjoint_pow', ContinuousLinearMap.adjoint_inner_left]
  · by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx => hxy (by rw [hx, hy])
      have : ((0 : H), x) ∈ {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} := by rw [h]; trivial
      have h1 : ⟪y, (0 : H)⟫_ℂ = ⟪x, x⟫_ℂ := this
      rw [inner_zero_right] at h1
      exact hx (inner_self_eq_zero.1 h1.symm)
    · have : (y, (0 : H)) ∈ {w : H × H | ⟪y, w.1⟫_ℂ = ⟪w.2, x⟫_ℂ} := by rw [h]; trivial
      have h1 : ⟪y, y⟫_ℂ = ⟪(0 : H), x⟫_ℂ := this
      rw [inner_zero_left] at h1
      exact hy (inner_self_eq_zero.1 h1)

theorem prodMap_pow_apply (T S : H →L[ℂ] H) (n : ℕ) (w : H × H) :
    ((T.prodMap S) ^ n) w = ((T ^ n) w.1, (S ^ n) w.2) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, pow_succ, pow_succ]
    rfl

/-- **Proposition 6.6(b)**: `T ⊕ T†` is not hypercyclic (`H ≠ 0`). -/
theorem not_hypercyclic_sum_adjoint [Nontrivial H] (T : H →L[ℂ] H) (w : H × H) :
    ¬ Dense (Set.range fun n : ℕ => ((T.prodMap (adjoint T)) ^ n) w) := by
  intro hd
  obtain ⟨x, y⟩ := w
  simp only [prodMap_pow_apply] at hd
  by_cases hxy : (x, y) = (0, 0)
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hsub : (Set.range fun n : ℕ => ((T ^ n) x, (adjoint T ^ n) y)) ⊆ {(0 : H × H)} := by
      rintro _ ⟨n, rfl⟩
      rw [Prod.mk.injEq] at hxy
      simp [hxy.1, hxy.2]
    have := closure_minimal hsub isClosed_singleton (hd (v, v))
    rw [Set.mem_singleton_iff, Prod.mk_eq_zero] at this
    exact hv this.1
  · obtain ⟨h1, -, h3⟩ := orbit_sum_adjoint T x y hxy
    exact h3 (Set.eq_univ_of_univ_subset (hd.closure_eq ▸ h1))

-- Topological mixing is `Subset.IsTopMixing` (Subset/Transitive.lean).

/-- An operator with `‖A^n‖ ≤ 2` for infinitely many `n` is not topologically mixing: for these
exponents the image of the open unit ball does not meet the open unit ball with centre `y`, `‖y‖ > 3`. -/
theorem not_topMixing_of_frequently' [Nontrivial H] (A : H →L[ℂ] H)
    (h : ∃ᶠ n : ℕ in atTop, ‖A ^ n‖ ≤ 2) : ¬ IsTopMixing A := by
  intro hmix
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set y : H := ((4 / ‖v‖ : ℝ) : ℂ) • v with hy
  have hyn : ‖y‖ = 4 := by
    rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hev := hmix (Metric.ball 0 1) (Metric.ball y 1) Metric.isOpen_ball ⟨0, by simp⟩
    Metric.isOpen_ball ⟨y, by simp⟩
  obtain ⟨n, hn, _, ⟨u, hu, rfl⟩, hV⟩ := (h.and_eventually hev).exists
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [Metric.mem_ball, dist_eq_norm] at hV
  have h1 : ‖(A ^ n) u‖ ≤ 2 * 1 :=
    ((A ^ n).le_opNorm u).trans (mul_le_mul hn hu.le (norm_nonneg _) (by norm_num))
  have h2 := norm_sub_norm_le y ((A ^ n) u)
  rw [norm_sub_rev] at hV
  linarith

/-- **Proposition 6.6(c)**: neither `T` nor `T†` is topologically mixing (`H ≠ 0`). -/
theorem MainI.not_topMixing [Nontrivial H] {T : H →L[ℂ] H} (hi : MainI T) :
    ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) := by
  obtain ⟨n, hn, -, -, h3⟩ := hi 0 (zero_mem _) 1 le_rfl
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

end Subset
