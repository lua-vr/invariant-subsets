/-
`subset.tex`, §9 (`sec:real`) and Theorem 1.3 (`thm:real`): real Hilbert spaces.

This file contains
* the real and complex sequence spaces `L2R = ℓ²(ℕ, ℝ)`, `L2C = ℓ²(ℕ, ℂ)`, the inclusion
  `ofRealL : ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℂ)` (whose range is the real subspace `H₀`, the fixed points of the
  coordinatewise conjugation `star`) and the real part `reL`;
* the statement `ThmReal ε` of Theorem 1.3 (parts (i)–(iv); see its docstring for part (v));
* the *realification* `ℓ²(ℕ, ℂ) ≃ₗᵢ[ℝ] ℓ²(ℕ, ℝ)` and the observation that Theorem A already gives a
  real operator all of whose non-zero vectors are hypercyclic (`exists_real_allHypercyclic`); this is
  not the route of the paper (which uses real towers, `Subset/RealTransfer.lean`), see the report.
-/

import Subset.TheoremA

open Polynomial Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-- `ℓ²(ℕ, ℝ)`. -/
abbrev L2R : Type := lp (fun _ : ℕ => ℝ) 2

/-- `ℓ²(ℕ, ℂ)`. -/
abbrev L2C : Type := lp (fun _ : ℕ => ℂ) 2

/-! ### The real inner product of `ℓ²(ℕ, ℂ)` -/

/-- The real inner product of `ℓ²(ℕ, ℂ)` is `Re ⟪·,·⟫`. -/
theorem inner_real_L2C (x y : L2C) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x y)]
  rfl

/-- The real adjoint of a complex operator, regarded as a real operator, is its complex adjoint. -/
theorem adjoint_restrictScalars (T : L2C →L[ℂ] L2C) :
    adjoint (T.restrictScalars ℝ) = (adjoint T).restrictScalars ℝ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
  have h1 : ((adjoint T).restrictScalars ℝ) x = (adjoint T) x := rfl
  have h2 : (T.restrictScalars ℝ) y = T y := rfl
  rw [h1, h2, inner_real_L2C, inner_real_L2C, ContinuousLinearMap.adjoint_inner_left]

/-! ### Real sequences inside complex sequences -/

/-- The inclusion `ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℂ)`. -/
def ofRealL : L2R →ₗᵢ[ℝ] L2C where
  toFun u := ⟨fun i => ((u i : ℝ) : ℂ), (lp.memℓp u).mono' fun i => by simp⟩
  map_add' u v := lp.ext <| funext fun i => by simp; rfl
  map_smul' a u := lp.ext <| funext fun i => by
    change ((a * u i : ℝ) : ℂ) = (a : ℂ) * (u i : ℂ)
    push_cast; ring
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 2
    funext i
    change ‖((u i : ℝ) : ℂ)‖ ^ _ = _
    rw [Complex.norm_real]

@[simp] theorem ofRealL_apply (u : L2R) (i : ℕ) : (ofRealL u : ℕ → ℂ) i = ((u i : ℝ) : ℂ) := rfl

/-- The real part `ℓ²(ℕ, ℂ) → ℓ²(ℕ, ℝ)`, coordinatewise. -/
def reLm : L2C →ₗ[ℝ] L2R where
  toFun z := ⟨fun i => (z i).re, (lp.memℓp z).mono' fun i => by
    simpa using Complex.abs_re_le_norm (z i)⟩
  map_add' u v := lp.ext <| funext fun i => by simp; rfl
  map_smul' a u := lp.ext <| funext fun i => by
    change ((a : ℂ) * u i).re = a * (u i).re
    simp

theorem norm_reLm_le (z : L2C) : ‖reLm z‖ ≤ ‖z‖ := by
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
  rw [lp.norm_rpow_eq_tsum (by norm_num)]
  refine Summable.tsum_le_tsum (fun i => ?_) ?_ ?_
  · change ‖(z i).re‖ ^ _ ≤ ‖z i‖ ^ _
    have : ‖(z i).re‖ ≤ ‖z i‖ := by simpa using Complex.abs_re_le_norm (z i)
    gcongr
  · exact (lp.memℓp (reLm z)).summable (by norm_num)
  · exact (lp.memℓp z).summable (by norm_num)

/-- The real part as a bounded real-linear operator. -/
def reL : L2C →L[ℝ] L2R := reLm.mkContinuous 1 fun z => by rw [one_mul]; exact norm_reLm_le z

@[simp] theorem reL_apply (z : L2C) (i : ℕ) : (reL z : ℕ → ℝ) i = (z i).re := rfl

@[simp] theorem reL_ofRealL (u : L2R) : reL (ofRealL u) = u := lp.ext <| funext fun i => by simp

theorem star_ofRealL (u : L2R) : star (ofRealL u) = ofRealL u :=
  lp.ext <| funext fun i => by simp [lp.star_apply]

/-- The fixed points of `star` (the real sequences) are the range of `ofRealL`. -/
theorem star_eq_iff (z : L2C) : star z = z ↔ ∃ u, ofRealL u = z := by
  constructor
  · intro h
    refine ⟨reL z, lp.ext <| funext fun i => ?_⟩
    have hi : star (z i) = z i := by
      have := congrArg (fun w : L2C => (w : ℕ → ℂ) i) h
      simpa [lp.star_apply] using this
    rw [ofRealL_apply, reL_apply]
    exact Complex.conj_eq_iff_re.1 hi
  · rintro ⟨u, rfl⟩; exact star_ofRealL u

/-- `⟪Re z, v⟫ = Re ⟪z, v⟫` for a real sequence `v`. -/
theorem inner_reL (z : L2C) (v : L2R) : ⟪reL z, v⟫_ℝ = (⟪z, ofRealL v⟫_ℂ).re := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  refine tsum_congr fun i => ?_
  rw [reL_apply, ofRealL_apply, real_inner_eq_re_inner, RCLike.inner_apply', RCLike.inner_apply']
  simp [Complex.mul_re]

theorem inner_ofRealL (u v : L2R) : ⟪ofRealL u, ofRealL v⟫_ℂ = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [ofRealL_apply, ofRealL_apply, RCLike.inner_apply', real_inner_eq_re_inner, RCLike.inner_apply']
  simp

/-- `⟪star x, star y⟫ = ⟪y, x⟫` in `ℓ²(ℕ, ℂ)`. -/
theorem inner_star_star (x y : L2C) : ⟪star x, star y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [lp.star_apply, lp.star_apply]
  rw [RCLike.inner_apply', RCLike.inner_apply']
  simp [mul_comm]

theorem star_smul_L2C (c : ℂ) (x : L2C) : star (c • x) = starRingEnd ℂ c • star x :=
  lp.ext <| funext fun i => by
    change star (c * x i) = starRingEnd ℂ c * star (x i)
    rw [star_mul', Complex.star_def, mul_comm]

theorem continuous_star_L2C : Continuous (star : L2C → L2C) := continuous_star

/-! ### Statement of Theorem 1.3 -/

/-- The closed real-linear span `M_x` of the orbit `{Bⁿ x : n ≥ 0}` (Theorem 1.3(iv), Proposition 9.2). -/
def Mx (B : L2C →L[ℂ] L2C) (x : L2C) : Set L2C :=
  closure (Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x) : Set L2C)

/-- **Theorem 1.3** (`thm:real`, `subset.tex` line 299), parts (i)–(iv), for a given `ε > 0`: there is a
bounded operator `R₀` on `ℓ²(ℕ, ℝ)` with `1 < ‖R₀‖ < 1 + ε` and
* (i) for every `k ≥ 1`, every `A` in the norm closure of `ℝ[R₀]` is a strong-* limit of powers
  `R₀^{k n_j}` (`n_1 < n_2 < ⋯`) with `‖R₀^{k n_j}‖ → max{1, ‖A‖}`;
* (ii) every non-zero vector is hypercyclic for `±R₀^k` and `±(R₀*)^k`, `k ≥ 1`;
* (iii) `R₀` and `R₀*` are weakly mixing (`R₀ ⊕ R₀` has a dense orbit), and there is a dense `G_δ` set
  `G₀` such that for `x ∈ G₀`, `B ∈ {R₀, R₀*}` and `1 ≤ r_1 < ⋯ < r_p`, `(B^{r_1 n}x, …, B^{r_p n}x)` is
  dense in `(ℓ²)^p`;
* (iv) the complexification `R` of `R₀` (the complex operator on `ℓ²(ℕ, ℂ)` with `R u = R₀ u` for real
  sequences `u`, which determines it) has no non-trivial closed invariant subspace; for `x ≠ 0`,
  `B ∈ {R, R*}`, `k ≥ 1`, the closure of `{B^{kn} x}` is `M_x`, and `M_x + i M_x` is dense.

`ThmRealOp ε R₀` is the conjunction of these properties of `R₀`; `ThmReal ε` asserts that such `R₀`
exists. Part (v) is `ThmRealV` (`Subset/RealStructure.lean`), which uses the predicates of §7–§8. -/
def ThmRealOp (ε : ℝ) (R₀ : L2R →L[ℝ] L2R) : Prop :=
  1 < ‖R₀‖ ∧ ‖R₀‖ < 1 + ε ∧
    -- (i)
    (∀ k : ℕ, 1 ≤ k → ∀ A ∈ closure (Set.range fun p : ℝ[X] => aeval R₀ p),
      ∃ n : ℕ → ℕ, StrictMono n ∧
        (∀ x, Tendsto (fun j => (R₀ ^ (k * n j)) x) atTop (𝓝 (A x))) ∧
        (∀ x, Tendsto (fun j => adjoint (R₀ ^ (k * n j)) x) atTop (𝓝 (adjoint A x))) ∧
        Tendsto (fun j => ‖R₀ ^ (k * n j)‖) atTop (𝓝 (max 1 ‖A‖))) ∧
    -- (ii)
    (∀ k : ℕ, 1 ≤ k → ∀ x : L2R, x ≠ 0 → ∀ s ∈ ({1, -1} : Set ℝ),
      Dense (Set.range fun n : ℕ => ((s • R₀ ^ k) ^ n) x) ∧
      Dense (Set.range fun n : ℕ => ((s • adjoint R₀ ^ k) ^ n) x)) ∧
    -- (iii)
    (∀ B ∈ ({R₀, adjoint R₀} : Set (L2R →L[ℝ] L2R)),
      ∃ z : L2R × L2R, Dense (Set.range fun n : ℕ => ((B ^ n) z.1, (B ^ n) z.2))) ∧
    (∃ G₀ : Set L2R, IsGδ G₀ ∧ Dense G₀ ∧ ∀ x ∈ G₀, ∀ B ∈ ({R₀, adjoint R₀} : Set (L2R →L[ℝ] L2R)),
      ∀ (p : ℕ) (r : Fin p → ℕ), StrictMono r → (∀ i, 1 ≤ r i) →
        Dense (Set.range fun n : ℕ => fun i => (B ^ (r i * n)) x)) ∧
    -- (iv)
    (∃ R : L2C →L[ℂ] L2C, (∀ u, R (ofRealL u) = ofRealL (R₀ u)) ∧
      (∀ M : Submodule ℂ L2C, IsClosed (M : Set L2C) → (∀ x ∈ M, R x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
      ∀ x : L2C, x ≠ 0 → ∀ B ∈ ({R, adjoint R} : Set (L2C →L[ℂ] L2C)), ∀ k : ℕ, 1 ≤ k →
        closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = Mx B x ∧
        Dense {z : L2C | ∃ a ∈ Mx B x, ∃ b ∈ Mx B x, z = a + Complex.I • b})

/-- **Theorem 1.3(i)–(iv)** (`thm:real`) for `ε > 0`: an operator `R₀` as in `ThmRealOp` exists. -/
def ThmReal (ε : ℝ) : Prop := ∃ R₀ : L2R →L[ℝ] L2R, ThmRealOp ε R₀

/-! ### Realification -/

/-- The family `e_n, i e_n` of `ℓ²(ℕ, ℂ)`, indexed by `ℕ × Bool`. -/
def realFamily (j : ℕ × Bool) : L2C := lp.single 2 j.1 (if j.2 then Complex.I else 1)

theorem inner_single_single_real (n m : ℕ) (a b : ℂ) :
    ⟪(lp.single 2 n a : L2C), (lp.single 2 m b : L2C)⟫_ℝ =
      if n = m then (starRingEnd ℂ a * b).re else 0 := by
  classical
  rw [inner_real_L2C, lp.inner_single_left]
  by_cases h : n = m
  · subst h; rw [lp.single_apply_self, RCLike.inner_apply', ite_eq_left rfl]
  · rw [lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 m b h, if_neg h, inner_zero_right,
      Complex.zero_re]

theorem realFamily_orthonormal : Orthonormal ℝ realFamily := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨n, b⟩ ⟨m, b'⟩
  simp only [realFamily, inner_single_single_real]
  by_cases hnm : n = m
  · subst hnm
    cases b <;> cases b' <;> simp
  · simp [hnm]

theorem realFamily_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range realFamily))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have h : ∀ j, ⟪realFamily j, y⟫_ℝ = 0 := fun j =>
    (Submodule.mem_orthogonal _ _).1 hy _ (Submodule.subset_span ⟨j, rfl⟩)
  refine lp.ext <| funext fun n => ?_
  have h1 := h (n, false)
  have h2 := h (n, true)
  simp only [realFamily] at h1 h2
  rw [inner_real_L2C, lp.inner_single_left, RCLike.inner_apply'] at h1 h2
  apply Complex.ext
  · simpa using h1
  · simpa using h2

/-- A Hilbert basis of `ℓ²(ℕ, ℂ)` regarded as a real Hilbert space, indexed by `ℕ`. -/
def realHilbertBasis : HilbertBasis ℕ ℝ L2C :=
  (HilbertBasis.mkOfOrthogonalEqBot realFamily_orthonormal realFamily_orthogonal_eq_bot).reindex
    ((Equiv.prodComm ℕ Bool).trans Equiv.boolProdNatEquivNat)

/-- **Realification.** `ℓ²(ℕ, ℂ)`, regarded as a real Hilbert space (inner product `Re ⟪·,·⟫`), is
isometrically isomorphic to `ℓ²(ℕ, ℝ)`. -/
def realL2Equiv : L2C ≃ₗᵢ[ℝ] L2R := realHilbertBasis.repr

/-- The realification of a complex operator `T` on `ℓ²(ℕ, ℂ)`, transported to `ℓ²(ℕ, ℝ)`. -/
def realify (T : L2C →L[ℂ] L2C) : L2R →L[ℝ] L2R :=
  (realL2Equiv : L2C →L[ℝ] L2R) ∘L T.restrictScalars ℝ ∘L (realL2Equiv.symm : L2R →L[ℝ] L2C)

theorem realify_pow_apply (T : L2C →L[ℂ] L2C) (n : ℕ) (x : L2R) :
    (realify T ^ n) x = realL2Equiv ((T ^ n) (realL2Equiv.symm x)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]
    simp [realify]

/-- The real adjoint of the realification is the realification of the complex adjoint. -/
theorem adjoint_realify (T : L2C →L[ℂ] L2C) : adjoint (realify T) = realify (adjoint T) := by
  simp only [realify, ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, adjoint_restrictScalars, ContinuousLinearMap.comp_assoc]

/-- Density of orbits is the same for `T` and for its realification. -/
theorem dense_orbit_realify_iff (T : L2C →L[ℂ] L2C) (x : L2R) :
    Dense (Set.range fun n : ℕ => (realify T ^ n) x) ↔
      Dense (Set.range fun n : ℕ => (T ^ n) (realL2Equiv.symm x)) := by
  have he : Set.range (fun n : ℕ => (realify T ^ n) x) =
      realL2Equiv '' Set.range fun n : ℕ => (T ^ n) (realL2Equiv.symm x) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun n => realify_pow_apply T n x)
  rw [he]
  exact realL2Equiv.toHomeomorph.isDenseEmbedding.dense_image

/-- **Real analogue of Theorem A, from Theorem A by realification** (not the paper's route): there is a
bounded operator on `ℓ²(ℕ, ℝ)` all of whose non-zero vectors have a dense orbit. -/
theorem exists_real_allHypercyclic :
    ∃ R₀ : L2R →L[ℝ] L2R, ∀ x : L2R, x ≠ 0 → Dense (Set.range fun n : ℕ => (R₀ ^ n) x) := by
  obtain ⟨T, hT⟩ := theoremA
  refine ⟨realify T, fun x hx => (dense_orbit_realify_iff T x).2 (hT _ ?_)⟩
  simpa using hx

theorem realify_mul (A B : L2C →L[ℂ] L2C) : realify (A * B) = realify A * realify B := by
  ext x; simp [realify]

theorem realify_pow (A : L2C →L[ℂ] L2C) (n : ℕ) : realify (A ^ n) = realify A ^ n := by
  induction n with
  | zero => ext x; simp [realify]
  | succ n ih => rw [pow_succ, realify_mul, ih, pow_succ]

theorem realify_smul (s : ℝ) (A : L2C →L[ℂ] L2C) : realify ((s : ℂ) • A) = s • realify A := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [realify, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_restrictScalars']
  rw [Complex.coe_smul]
  exact realL2Equiv.map_smul s _

/-- **Improvement (realification).** Theorem 1.3(ii) for `R₀ = realify T` follows from Theorem 1.2(ii)
for `T` (here as hypothesis, with `λ = ±1`), without real towers. -/
theorem thm_real_ii_of_realify (T : L2C →L[ℂ] L2C)
    (hT : ∀ k : ℕ, 1 ≤ k → ∀ x : L2C, x ≠ 0 → ∀ s ∈ ({1, -1} : Set ℝ),
      Dense (Set.range fun n : ℕ => (((s : ℂ) • T ^ k) ^ n) x) ∧
      Dense (Set.range fun n : ℕ => (((s : ℂ) • adjoint T ^ k) ^ n) x)) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : L2R, x ≠ 0 → ∀ s ∈ ({1, -1} : Set ℝ),
      Dense (Set.range fun n : ℕ => ((s • realify T ^ k) ^ n) x) ∧
      Dense (Set.range fun n : ℕ => ((s • adjoint (realify T) ^ k) ^ n) x) := by
  intro k hk x hx s hs
  have hx' : realL2Equiv.symm x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2⟩ := hT k hk _ hx' s hs
  rw [adjoint_realify, ← realify_pow, ← realify_pow, ← realify_smul, ← realify_smul]
  exact ⟨(dense_orbit_realify_iff _ x).2 h1, (dense_orbit_realify_iff _ x).2 h2⟩

end Subset
