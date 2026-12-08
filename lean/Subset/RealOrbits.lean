/-
`subset.tex`, §9.b: Proposition 9.2 (`prop:real-orbits`, line 2615) and the proof of Theorem 1.3
(`thm:real`, line 299; proof after Proposition 9.2).

* `orbit_closure_of`: the argument of Proposition 9.2 for an operator `B` on `ℓ²(ℕ, ℂ)` commuting with the
  conjugation, under the two inputs the paper uses (`q(B)x` in the closure of `{B^{kn}x}` for rational
  `q`, and density of `ℂ[B]x`).
* `RealStdTower.real_orbits`: Proposition 9.2.
* `RealStdTower.R₀` and its norm bounds, Theorem 1.3(ii) (`hypercyclic_pm`); the assembly `thmReal` of
  Theorem 1.3(i)–(iv) is in `Subset/RealOneTower.lean`.
-/

import Subset.RealTransfer

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-! ### Real-linear closures -/

/-- The fixed points of the conjugation, `H₀`, as a real subspace. -/
def H0 : Submodule ℝ L2C where
  carrier := {z | star z = z}
  add_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq] at *; rw [star_add, ha, hb]
  zero_mem' := star_zero _
  smul_mem' c z hz := by
    simp only [Set.mem_setOf_eq] at *
    rw [star_smul, star_trivial, hz]

theorem mem_H0 (z : L2C) : z ∈ H0 ↔ star z = z := Iff.rfl

theorem isClosed_H0 : IsClosed (H0 : Set L2C) := isClosed_eq continuous_star continuous_id

theorem aeval_ratC_apply (B : L2C →L[ℂ] L2C) (x : L2C) (r : ℚ) (q : ℚ[X]) :
    ((r : ℝ) : ℝ) • aeval B (ratC q) x = aeval B (ratC (C r * q)) x := by
  rw [ratC, ratC, Polynomial.map_mul, map_mul, Polynomial.map_C, aeval_C, mul_apply_eq_comp,
    Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The closure of `{q(B)x : q ∈ ℚ[X]}` contains the real-linear span of the orbit: it is a closed
`ℚ`-subspace, hence a real subspace. -/
theorem span_subset_closure_rat (B : L2C →L[ℂ] L2C) (x : L2C) :
    (Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x) : Set L2C) ⊆
      closure (Set.range fun q : ℚ[X] => aeval B (ratC q) x) := by
  set S := Set.range fun q : ℚ[X] => aeval B (ratC q) x with hS
  have hadd : ∀ u ∈ closure S, ∀ v ∈ closure S, u + v ∈ closure S := by
    intro u hu v hv
    refine map_mem_closure₂ continuous_add hu hv ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨p + q, by simp only [ratC, Polynomial.map_add, map_add, ContinuousLinearMap.add_apply]⟩
  have hzero : (0 : L2C) ∈ closure S := subset_closure ⟨0, by simp [ratC]⟩
  have hrat : ∀ r : ℚ, ∀ u ∈ closure S, ((r : ℝ) : ℝ) • u ∈ closure S := by
    intro r u hu
    refine map_mem_closure (continuous_const_smul _) hu ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨C r * q, (aeval_ratC_apply B x r q).symm⟩
  have hreal : ∀ a : ℝ, ∀ u ∈ closure S, a • u ∈ closure S := by
    intro a u hu
    have hcl : IsClosed {b : ℝ | b • u ∈ closure S} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {b : ℝ | b • u ∈ closure S} := by
      rintro _ ⟨r, rfl⟩; exact hrat r u hu
    have := closure_minimal hsub hcl
    rw [Rat.denseRange_cast.closure_range] at this
    exact this (Set.mem_univ a)
  let M : Submodule ℝ L2C :=
    { carrier := closure S
      add_mem' := fun ha hb => hadd _ ha _ hb
      zero_mem' := hzero
      smul_mem' := fun c _ hz => hreal c _ hz }
  have : Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    refine subset_closure ⟨X ^ n, ?_⟩
    simp [ratC]
  exact this

/-- `p(B)x = a + i b` with `a, b` in the real span of the orbit. -/
theorem aeval_mem_span_add_I (B : L2C →L[ℂ] L2C) (x : L2C) (p : ℂ[X]) :
    ∃ a ∈ Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x),
      ∃ b ∈ Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x),
        aeval B p x = a + Complex.I • b := by
  set N := Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a1, ha1, b1, hb1, h1⟩ := hp
    obtain ⟨a2, ha2, b2, hb2, h2⟩ := hq
    refine ⟨a1 + a2, N.add_mem ha1 ha2, b1 + b2, N.add_mem hb1 hb2, ?_⟩
    rw [map_add, ContinuousLinearMap.add_apply, h1, h2, smul_add]
    abel
  | monomial n c =>
    have hB : (B ^ n) x ∈ N := Submodule.subset_span ⟨n, rfl⟩
    refine ⟨c.re • (B ^ n) x, N.smul_mem _ hB, c.im • (B ^ n) x, N.smul_mem _ hB, ?_⟩
    rw [aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im c]
    simp [mul_comm]

/-- **The argument of Proposition 9.2**, for an operator `B` on `ℓ²(ℕ, ℂ)` commuting with the
conjugation, a vector `x` with `ℂ[B]x` dense, and `k` such that `q(B)x` lies in the closure of
`{B^{kn}x}` for every `q ∈ ℚ[X]`. -/
theorem orbit_closure_of (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) (x : L2C) (k : ℕ)
    (hdense : Dense (Set.range fun p : ℂ[X] => aeval B p x))
    (hconv : ∀ q : ℚ[X], aeval B (ratC q) x ∈ closure (Set.range fun n : ℕ => (B ^ (k * n)) x)) :
    closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = Mx B x ∧
      Dense {z : L2C | ∃ a ∈ Mx B x, ∃ b ∈ Mx B x, z = a + Complex.I • b} ∧
      (star x = x → Mx B x = (H0 : Set L2C)) := by
  set N := Submodule.span ℝ (Set.range fun n : ℕ => (B ^ n) x)
  have hMx : Mx B x = closure (N : Set L2C) := rfl
  -- the closure of the orbit `{B^{kn}x}` is `M_x`
  have h1 : closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = Mx B x := by
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨n, rfl⟩
      exact subset_closure (Submodule.subset_span ⟨k * n, rfl⟩)
    · rw [hMx]
      refine closure_minimal ((span_subset_closure_rat B x).trans ?_) isClosed_closure
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨q, rfl⟩
      exact hconv q
  -- `M_x + i M_x` contains `ℂ[B]x`
  have h2 : Dense {z : L2C | ∃ a ∈ Mx B x, ∃ b ∈ Mx B x, z = a + Complex.I • b} := by
    refine hdense.mono ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨a, ha, b, hb, h⟩ := aeval_mem_span_add_I B x p
    exact ⟨a, subset_closure ha, b, subset_closure hb, h⟩
  refine ⟨h1, h2, fun hx => ?_⟩
  -- `M_x ⊆ H₀`
  have hsub : Mx B x ⊆ (H0 : Set L2C) := by
    refine closure_minimal ?_ isClosed_H0
    change N ≤ H0
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    change star ((B ^ n) x) = (B ^ n) x
    rw [← pow_star_comm B hB, hx]
  refine le_antisymm hsub fun y hy => ?_
  -- `H₀ ⊆ M_x`: apply the real part `z ↦ (z + z̄)/2` to the dense set `M_x + i M_x`
  set f : L2C → L2C := fun z => (1 / 2 : ℝ) • (z + star z) with hf
  have hfc : Continuous f :=
    (continuous_id.add continuous_star).const_smul (1 / 2 : ℝ)
  have hfy : f y = y := by
    simp only [hf, (mem_H0 y).1 hy]
    rw [← two_smul ℝ y, smul_smul]
    norm_num
  rw [← hfy]
  have hcl : IsClosed (Mx B x) := isClosed_closure
  have hy' : y ∈ closure {z : L2C | ∃ a ∈ Mx B x, ∃ b ∈ Mx B x, z = a + Complex.I • b} :=
    h2.closure_eq ▸ Set.mem_univ y
  refine hcl.closure_subset (map_mem_closure (t := Mx B x) hfc hy' ?_)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : star a = a := hsub ha
    have hb' : star b = b := hsub hb
    have : f (a + Complex.I • b) = a := by
      simp only [hf, star_add, star_smul_L2C, ha', hb', Complex.conj_I]
      rw [neg_smul, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ a, smul_smul]
      norm_num
    rw [this]
    exact ha

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- **Proposition 9.2** (`prop:real-orbits`). Let `B ∈ {R, R*}` and `x ≠ 0`. For every `k ≥ 1` the closure
of `{B^{kn}x : n ≥ 0}` is the closed real-linear span `M_x` of `{Bⁿx}`; `M_x + i M_x` is dense, and
`M_x = H₀` if `x ∈ H₀`. -/
theorem real_orbits (B : L2C →L[ℂ] L2C) (hB : B ∈ ({𝔯.R, adjoint 𝔯.R} : Set (L2C →L[ℂ] L2C)))
    (x : L2C) (hx : x ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = Mx B x ∧
      Dense {z : L2C | ∃ a ∈ Mx B x, ∃ b ∈ Mx B x, z = a + Complex.I • b} ∧
      (star x = x → Mx B x = (H0 : Set L2C)) := by
  rcases hB with rfl | rfl
  · exact orbit_closure_of _ 𝔯.R_star x k (𝔯.dense_aeval x hx).1
      fun q => (𝔯.mem_closure_pow q k hk x).1
  · refine orbit_closure_of _ 𝔯.Radj_star x k (𝔯.dense_aeval x hx).2 fun q => ?_
    rw [← adjoint_aeval_ratC]
    exact (𝔯.mem_closure_pow q k hk x).2

end RealStdTower

/-! ### From `R` on `ℓ²(ℕ, ℂ)` to `R₀` on `ℓ²(ℕ, ℝ)` -/

/-- The restriction `R₀ = R|_{H₀}` of an operator commuting with the conjugation, as an operator on
`ℓ²(ℕ, ℝ)`. -/
def realPart (B : L2C →L[ℂ] L2C) : L2R →L[ℝ] L2R :=
  reL ∘L B.restrictScalars ℝ ∘L ofRealL.toContinuousLinearMap

theorem ofRealL_realPart (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) (u : L2R) :
    ofRealL (realPart B u) = B (ofRealL u) := by
  obtain ⟨v, hv⟩ := (star_eq_iff (B (ofRealL u))).1 (by rw [← hB, star_ofRealL])
  change ofRealL (reL (B (ofRealL u))) = _
  rw [← hv, reL_ofRealL]

theorem ofRealL_realPart_pow (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) (n : ℕ)
    (u : L2R) : ofRealL ((realPart B ^ n) u) = (B ^ n) (ofRealL u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, ofRealL_realPart B hB, pow_succ, mul_apply_eq_comp]

/-- The adjoint of `R₀` in `H₀` is `R*|_{H₀}`. -/
theorem adjoint_realPart (B : L2C →L[ℂ] L2C) : adjoint (realPart B) = realPart (adjoint B) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_
  change ⟪reL (adjoint B (ofRealL u)), v⟫_ℝ = ⟪u, reL (B (ofRealL v))⟫_ℝ
  rw [inner_reL, real_inner_comm, inner_reL, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm, Complex.conj_re]

theorem dense_realPart (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z)) (x : L2R) (k : ℕ)
    (h : closure (Set.range fun n : ℕ => (B ^ (k * n)) (ofRealL x)) = (H0 : Set L2C)) :
    Dense (Set.range fun n : ℕ => (realPart B ^ (k * n)) x) := by
  intro y
  have hind := ofRealL.isometry.isEmbedding.isInducing
  rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage, ← Set.range_comp]
  have : (ofRealL ∘ fun n : ℕ => (realPart B ^ (k * n)) x) =
      fun n : ℕ => (B ^ (k * n)) (ofRealL x) := funext fun n => ofRealL_realPart_pow B hB _ x
  rw [this, h]
  exact star_ofRealL y

theorem ofRealL_ne_zero {x : L2R} (hx : x ≠ 0) : ofRealL x ≠ 0 := by
  intro h; apply hx; rw [← reL_ofRealL x, h, map_zero]

/-- Theorem 1.3(ii) for one operator `B ∈ {R, R*}`, from Proposition 9.2. -/
theorem hypercyclic_pm (B : L2C →L[ℂ] L2C) (hB : ∀ z, B (star z) = star (B z))
    (horb : ∀ x : L2C, x ≠ 0 → star x = x → ∀ k : ℕ, 1 ≤ k →
      closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = (H0 : Set L2C))
    (k : ℕ) (hk : 1 ≤ k) (x : L2R) (hx : x ≠ 0) (s : ℝ) (hs : s ∈ ({1, -1} : Set ℝ)) :
    Dense (Set.range fun n : ℕ => ((s • realPart B ^ k) ^ n) x) := by
  have hd : ∀ k', 1 ≤ k' → Dense (Set.range fun n : ℕ => (realPart B ^ (k' * n)) x) :=
    fun k' hk' => dense_realPart B hB x k' (horb _ (ofRealL_ne_zero hx) (star_ofRealL x) k' hk')
  rcases hs with rfl | rfl
  · refine (hd k hk).mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp [pow_mul]⟩
  · refine (hd (2 * k) (by omega)).mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨2 * n, ?_⟩
    simp only
    have e1 : ((-1 : ℝ) • realPart B ^ k) ^ (2 * n) = realPart B ^ (2 * k * n) := by
      rw [pow_mul, show (2 * k * n) = k * 2 * n by ring, pow_mul, pow_mul, sq, sq]
      congr 1; ext y; simp only [mul_apply_eq_comp, ContinuousLinearMap.smul_apply, map_smul, smul_smul]; norm_num
    rw [e1]

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- `R₀ = R|_{H₀}` on `ℓ²(ℕ, ℝ)`. -/
def R₀ : L2R →L[ℝ] L2R := realPart 𝔯.R

/-- `M_x = H₀` for `0 ≠ x ∈ H₀` (Proposition 9.2), with the closure of `{B^{kn}x}`. -/
theorem orbit_H0 (B : L2C →L[ℂ] L2C) (hB : B ∈ ({𝔯.R, adjoint 𝔯.R} : Set (L2C →L[ℂ] L2C)))
    (x : L2C) (hx : x ≠ 0) (hxs : star x = x) (k : ℕ) (hk : 1 ≤ k) :
    closure (Set.range fun n : ℕ => (B ^ (k * n)) x) = (H0 : Set L2C) := by
  obtain ⟨h1, -, h3⟩ := 𝔯.real_orbits B hB x hx k hk
  rw [h1, h3 hxs]

/-- `1 < ‖R₀‖`: the constant `2` is a rational target, so `2x` is in the closure of the orbit of `x`. -/
theorem one_lt_norm_R₀ : 1 < ‖𝔯.R₀‖ := by
  by_contra hle
  push Not at hle
  set u : L2R := lp.single 2 0 1
  have hu : u ≠ 0 := by
    intro h
    have := congrArg (fun w : L2R => (w : ℕ → ℝ) 0) h
    simp [u] at this
  have hmem := (𝔯.mem_closure_pow (C 2) 1 le_rfl (ofRealL u)).1
  have h2 : aeval 𝔯.R (ratC (C 2)) (ofRealL u) = ofRealL ((2 : ℝ) • u) := by
    rw [map_smul, ratC, Polynomial.map_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp
  rw [h2] at hmem
  have hcl : closure (Set.range fun n : ℕ => (𝔯.R ^ (1 * n)) (ofRealL u)) ⊆
      Metric.closedBall 0 ‖u‖ := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖(𝔯.R ^ (1 * n)) (ofRealL u)‖ ≤ ‖u‖
    rw [one_mul, ← ofRealL_realPart_pow _ 𝔯.R_star, LinearIsometry.norm_map]
    have hpow : ‖realPart 𝔯.R ^ n‖ ≤ 1 := by
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
      · exact (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) hle)
    calc ‖(realPart 𝔯.R ^ n) u‖ ≤ ‖realPart 𝔯.R ^ n‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖u‖ := by gcongr
      _ = ‖u‖ := one_mul _
  have := hcl hmem
  rw [mem_closedBall_zero_iff, LinearIsometry.norm_map, norm_smul, Real.norm_two] at this
  have : ‖u‖ = 0 := by linarith [norm_nonneg u]
  exact hu (norm_eq_zero.1 this)

/-- `‖R₀‖ < 1 + ε` ((6.1) `eq:T-norm`; `‖R₀‖ ≤ ‖R‖`). -/
theorem norm_R₀_lt : ‖𝔯.R₀‖ < 1 + ε := by
  have hε := 𝔯.std.ε_pos
  have h1 : ‖𝔯.R₀‖ ≤ ‖𝔯.R‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    calc ‖𝔯.R₀ u‖ = ‖ofRealL (𝔯.R₀ u)‖ := (LinearIsometry.norm_map _ _).symm
      _ = ‖𝔯.R (ofRealL u)‖ := by rw [R₀, ofRealL_realPart _ 𝔯.R_star]
      _ ≤ ‖𝔯.R‖ * ‖ofRealL u‖ := 𝔯.R.le_opNorm _
      _ = ‖𝔯.R‖ * ‖u‖ := by rw [LinearIsometry.norm_map]
  have h2 : ‖𝔯.R‖ ≤ 1 + 𝔯.𝔗.τ 0 + 𝔯.𝔗.ηTail 0 :=
    𝔯.hR.norm_le.trans (ciSup_le 𝔯.𝔗.norm_T_le')
  have h3 : 𝔯.𝔗.τ 0 = ε / 3 := by rw [𝔯.std.τ_eq 0]; norm_num
  have h4 : 𝔯.𝔗.ηTail 0 ≤ ε / 4 := by
    have hs := summable_tail 𝔯.𝔗.η_nonneg' 𝔯.𝔗.η_le 0
    have hg : Summable fun j : ℕ => ε / 8 * (1 / 2 : ℝ) ^ j :=
      summable_geometric_two.mul_left _
    calc 𝔯.𝔗.ηTail 0 = ∑' j : ℕ, 𝔯.𝔗.η (0 + 1 + j) := rfl
      _ ≤ ∑' j : ℕ, ε / 8 * (1 / 2 : ℝ) ^ j := by
        refine hs.tsum_le_tsum (fun j => ?_) hg
        rw [show 0 + 1 + j = j + 1 by ring]
        refine (𝔯.std.η_le_ε j).trans (le_of_eq ?_)
        rw [pow_add]; ring
      _ = ε / 4 := by rw [tsum_mul_left, tsum_geometric_two]; ring
  linarith

/-- **Finding** (Proposition 9.1(b) applied to Proposition 6.6(a), `prop:tuples-mixing`): for `R` the
closure of `{R^{kn}x}` (the case `s = 0`, `r = 1`) is *not* a complex-linear subspace in general: for
`0 ≠ x ∈ H₀` it is `H₀`, which does not contain `i x`. -/
theorem orbit_closure_not_complexLinear (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : L2C, x ≠ 0 ∧ x ∈ closure (Set.range fun n : ℕ => (𝔯.R ^ (k * n)) x) ∧
      Complex.I • x ∉ closure (Set.range fun n : ℕ => (𝔯.R ^ (k * n)) x) := by
  set u : L2R := lp.single 2 0 1
  have hu : u ≠ 0 := by
    intro h
    have := congrArg (fun w : L2R => (w : ℕ → ℝ) 0) h
    simp [u] at this
  have hx := ofRealL_ne_zero hu
  have hcl := 𝔯.orbit_H0 𝔯.R (Or.inl rfl) _ hx (star_ofRealL u) k hk
  refine ⟨ofRealL u, hx, by rw [hcl]; exact star_ofRealL u, fun h => ?_⟩
  rw [hcl] at h
  have h' : star (Complex.I • ofRealL u) = Complex.I • ofRealL u := h
  rw [star_smul_L2C, Complex.conj_I, star_ofRealL, neg_smul, neg_eq_iff_add_eq_zero,
    ← two_smul ℂ, smul_smul, smul_eq_zero] at h'
  rcases h' with h' | h'
  · norm_num [Complex.ext_iff] at h'
  · exact hx h'

end RealStdTower

end Subset
