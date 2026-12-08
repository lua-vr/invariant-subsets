/-
Transport of a step of the tower recursion along a unitary of the new space (used for real towers,
§9 of `subset.tex`).

Given a step `X : XLink τ tgt ϑ F n xa xb` and a unitary `U` of `K_{n+1}`, the level
`(K_{n+1}, U T_{n+1} U⁻¹, U e_{n+1})` (`Construction.Level.transport`) is again the target of a step from
`xa`, with `V' = U V`, `D' = U D U⁻¹`, `W±' = W± U⁻¹` and the same numbers (`XLink.transport`); the
return-step property `RetStep` (§8.a) is transported as well.

* `uconj U`              : the conjugation `A ↦ U A U⁻¹` (an algebra automorphism);
* `aeval_uconj`, `adjoint_uconj`, `norm_uconj`, `finrank_range_uconj`, `traceNorm_uconj`;
* `IsBlock.uconj`, `IsTruncShifts.uconj`, `GapShift.uconj`, `RetData.uconj`;
* `Construction.Link.transport`, `Construction.XLink.transport`.
-/

import Subset.ReturnsExists

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

section Conj

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Conjugation by a unitary `U`: `A ↦ U A U⁻¹`, as an algebra automorphism. -/
def uconj (U : K ≃ₗᵢ[ℂ] K) : (K →L[ℂ] K) ≃A[ℂ] (K →L[ℂ] K) :=
  U.toContinuousLinearEquiv.conjContinuousAlgEquiv

variable (U : K ≃ₗᵢ[ℂ] K)

@[simp] theorem uconj_apply (A : K →L[ℂ] K) (x : K) : uconj U A x = U (A (U.symm x)) := rfl

theorem uconj_eq (A : K →L[ℂ] K) :
    uconj U A = (U : K →L[ℂ] K) ∘L A ∘L (U.symm : K →L[ℂ] K) := rfl

theorem uconj_symm_uconj (A : K →L[ℂ] K) : uconj U.symm (uconj U A) = A :=
  ContinuousLinearMap.ext fun x => by simp

theorem uconj_pow (A : K →L[ℂ] K) (j : ℕ) : uconj U A ^ j = uconj U (A ^ j) :=
  (map_pow (uconj U) A j).symm

theorem uconj_pow_apply (A : K →L[ℂ] K) (j : ℕ) (x : K) :
    (uconj U A ^ j) x = U ((A ^ j) (U.symm x)) := by
  rw [uconj_pow, uconj_apply]

theorem aeval_uconj (A : K →L[ℂ] K) (p : ℂ[X]) : aeval (uconj U A) p = uconj U (aeval A p) :=
  Polynomial.aeval_algHom_apply (uconj U).toAlgHom A p

theorem adjoint_uconj [CompleteSpace K] (A : K →L[ℂ] K) : adjoint (uconj U A) = uconj U (adjoint A) := by
  rw [uconj_eq, uconj_eq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm, U.symm_symm,
    ContinuousLinearMap.comp_assoc]

@[simp] theorem adjoint_symm_apply [CompleteSpace K] (x : K) :
    adjoint (U.symm : K →L[ℂ] K) x = U x := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, U.symm_symm]; rfl

@[simp] theorem adjoint_symm_apply' [CompleteSpace K] (x : K) :
    adjoint ((U.toContinuousLinearEquiv.symm : K ≃L[ℂ] K) : K →L[ℂ] K) x = U x :=
  adjoint_symm_apply U x

theorem norm_uconj_le (A : K →L[ℂ] K) : ‖uconj U A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [uconj_apply, LinearIsometryEquiv.norm_map]
    exact (A.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

@[simp] theorem norm_uconj (A : K →L[ℂ] K) : ‖uconj U A‖ = ‖A‖ :=
  le_antisymm (norm_uconj_le U A) (by
    simpa [uconj_symm_uconj] using norm_uconj_le U.symm (uconj U A))

theorem finrank_range_uconj (A : K →L[ℂ] K) :
    finrank ℂ (LinearMap.range ((uconj U A : K →L[ℂ] K) : K →ₗ[ℂ] K)) =
      finrank ℂ (LinearMap.range (A : K →ₗ[ℂ] K)) := by
  have h : LinearMap.range ((uconj U A : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      (LinearMap.range (A : K →ₗ[ℂ] K)).map (U.toLinearEquiv : K →ₗ[ℂ] K) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe, uconj_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨U x, by simp⟩
  rw [h, LinearEquiv.finrank_map_eq]

theorem uconj_rankOne (u y : K) : uconj U (rankOne u y) = rankOne (U u) (U y) :=
  ContinuousLinearMap.ext fun x => by
    rw [uconj_apply, rankOne_apply, rankOne_apply, map_smul, LinearIsometryEquiv.inner_map_eq_flip]

theorem traceNorm_set_uconj (A : K →L[ℂ] K) {n : ℕ} (u y : Fin n → K)
    (h : A = ∑ i, rankOne (u i) (y i)) :
    uconj U A = ∑ i, rankOne (U (u i)) (U (y i)) := by
  rw [h, map_sum]; simp only [uconj_rankOne]

theorem traceNorm_uconj (A : K →L[ℂ] K) : traceNorm (uconj U A) = traceNorm A := by
  unfold traceNorm
  congr 1
  ext s
  constructor
  · rintro ⟨n, u, y, h, rfl⟩
    refine ⟨n, fun i => U.symm (u i), fun i => U.symm (y i), ?_, by simp⟩
    rw [← uconj_symm_uconj U A]; exact traceNorm_set_uconj U.symm _ u y h
  · rintro ⟨n, u, y, h, rfl⟩
    exact ⟨n, fun i => U (u i), fun i => U (y i), traceNorm_set_uconj U A u y h, by simp⟩

theorem range_uLI_comp {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (V : K' →ₗᵢ[ℂ] K) :
    LinearMap.range (U.toLinearIsometry.comp V).toLinearMap =
      (LinearMap.range V.toLinearMap).map (U.toLinearEquiv : K →ₗ[ℂ] K) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨V x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩

theorem Tests_uconj [FiniteDimensional ℂ K] (t : K →L[ℂ] K) (θ : ℝ) :
    Tests (uconj U t) θ = Tests t θ := by
  ext p
  simp only [Tests, aeval_uconj, norm_uconj]

theorem IsBlock.uconj {t : K →L[ℂ] K} {e : K} (h : IsBlock t e) : IsBlock (Subset.uconj U t) (U e) where
  finrank_pos := h.finrank_pos
  nilpotent := h.nilpotent.map (Subset.uconj U)
  cyclic v := by
    obtain ⟨f, hf⟩ := h.cyclic (U.symm v)
    exact ⟨f, by rw [aeval_uconj, uconj_apply, U.symm_apply_apply, hf, U.apply_symm_apply]⟩

theorem IsTruncShifts.uconj [CompleteSpace K] {A : K →L[ℂ] K} {M : Submodule ℂ K} {ι : Type}
    {len : ι → ℕ} {w : ι → ℝ} (h : IsTruncShifts A M len w) :
    IsTruncShifts (Subset.uconj U A) (M.map (U.toLinearEquiv : K →ₗ[ℂ] K)) len w := by
  obtain ⟨f, hf, hspan, hA⟩ := h
  refine ⟨fun a => U (f a), hf.comp_linearIsometryEquiv U, ?_, fun i j => ?_⟩
  · rw [← Submodule.map_orthogonal_equiv, ← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  · rw [uconj_apply, U.symm_apply_apply, hA]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]

theorem GapShift.uconj [CompleteSpace K] {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    {V : K' →ₗᵢ[ℂ] K} {D : K →L[ℂ] K} {ρ : ℝ} {l : ℕ} (h : GapShift V D ρ l) :
    GapShift (U.toLinearIsometry.comp V) (Subset.uconj U D) ρ l := by
  obtain ⟨f, hf, hV, hD, hDa⟩ := h
  refine ⟨fun i => U (f i), hf.comp_linearIsometryEquiv U, fun i v => ?_, fun i => ?_, fun i => ?_⟩
  · simpa using hV i v
  · rw [uconj_apply, U.symm_apply_apply, hD]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  · rw [adjoint_uconj, uconj_apply, U.symm_apply_apply, hDa]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]

theorem RetData.uconj [FiniteDimensional ℂ K] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} {τ : ℝ} {t : E →L[ℂ] E} {e : E}
    {S : K →L[ℂ] K} {V : E →ₗᵢ[ℂ] K} {c k m : ℕ} {γ : ℝ} (h : RetData n τ t e S V c k m γ) :
    RetData n τ t e (Subset.uconj U S) (U.toLinearIsometry.comp V) c k m γ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun j hj1 hj2 v => ?_⟩
  have e1 : ‖(Subset.uconj U S ^ j) ((U.toLinearIsometry.comp V) v)‖ = ‖(S ^ j) (V v)‖ := by
    simp [uconj_pow_apply]
  have e2 : ‖(adjoint (Subset.uconj U S) ^ j) ((U.toLinearIsometry.comp V) v)‖ =
      ‖(adjoint S ^ j) (V v)‖ := by
    simp [uconj_pow_apply, adjoint_uconj]
  rw [e1, e2]
  exact h8 j hj1 hj2 v

theorem RetStep.uconj [FiniteDimensional ℂ K] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {n : ℕ} {τ : ℝ} {t : E →L[ℂ] E} {e : E}
    {S : K →L[ℂ] K} {V : E →ₗᵢ[ℂ] K} {c : ℕ} (h : RetStep n τ t e S V c) :
    RetStep n τ t e (Subset.uconj U S) (U.toLinearIsometry.comp V) c := by
  obtain ⟨k, m, γ, h⟩ := h
  exact ⟨k, m, γ, h.uconj U⟩

end Conj

namespace Construction

/-- The level `(K, U t U⁻¹, U e)` with the same `θ`, `μ̄`. -/
abbrev Level.transport {m : ℕ} (b : Level m) (U : b.K ≃ₗᵢ[ℂ] b.K) : Level m where
  K := b.K
  t := Subset.uconj U b.t
  e := U b.e
  θ := b.θ
  μbar := b.μbar
  block := b.block.uconj U
  θ_pos := b.θ_pos
  θ_le := b.θ_le
  μbar_pos := b.μbar_pos
  θ_small := b.θ_small

section
variable {m : ℕ} (b : Level m) (U : b.K ≃ₗᵢ[ℂ] b.K)
@[simp] theorem Level.transport_t : (b.transport U).t = uconj U b.t := rfl
@[simp] theorem Level.transport_e : (b.transport U).e = U b.e := rfl
@[simp] theorem Level.transport_θ : (b.transport U).θ = b.θ := rfl
@[simp] theorem Level.transport_μbar : (b.transport U).μbar = b.μbar := rfl
end

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The step `a → b` transported along a unitary `U` of `K_b`: `V' = U V`, `D' = U D U⁻¹`,
`W±' = W± U⁻¹`, the same numbers. -/
def Link.transport {n : ℕ} {a : Level n} {b : Level (n + 1)} (L : Link τ tgt ϑ n a b)
    (U : b.K ≃ₗᵢ[ℂ] b.K) : Link τ tgt ϑ n a (b.transport U) where
  V := U.toLinearIsometry.comp L.V
  D := Subset.uconj U L.D
  Wp := L.Wp ∘L (U.symm : b.K →L[ℂ] b.K)
  Wm := L.Wm ∘L (U.symm : b.K →L[ℂ] b.K)
  η := L.η
  ν := L.ν
  μ := L.μ
  c := L.c
  η_pos := L.η_pos
  η_le := L.η_le
  ν_pos := L.ν_pos
  μ_pos := L.μ_pos
  ν_le := L.ν_le
  μbar_le := L.μbar_le
  μbar_le_μ := L.μbar_le_μ
  D_V := ContinuousLinearMap.ext fun x => by
    have := DFunLike.congr_fun L.D_V x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
    simp [this]
  Dadj_V := ContinuousLinearMap.ext fun x => by
    have := DFunLike.congr_fun L.Dadj_V x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
    simp [adjoint_uconj, this]
  shifts_sep hn := by
    obtain ⟨Vt, h0, h1, h2, ι, len, w, hw, hT⟩ := L.shifts_sep hn
    refine ⟨U.toLinearIsometry.comp Vt, fun v w => by simpa using h0 v w,
      ContinuousLinearMap.ext fun x => ?_, ContinuousLinearMap.ext fun x => ?_, ι, len, w, hw, ?_⟩
    · have := DFunLike.congr_fun h1 x
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
      simp [this]
    · have := DFunLike.congr_fun h2 x
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at this
      simp [adjoint_uconj, this]
    · have := hT.uconj U
      rwa [Submodule.map_sup, ← range_uLI_comp, ← range_uLI_comp] at this
  shifts_conv hn := by
    obtain ⟨ι, len, w, hw, hT⟩ := L.shifts_conv hn
    refine ⟨ι, len, w, hw, ?_⟩
    have := hT.uconj U
    rwa [← range_uLI_comp] at this
  low_diff p hp := by
    rw [Level.transport_t, aeval_uconj, aeval_uconj, ← map_sub, norm_uconj]
    exact L.low_diff p hp
  Wp_V := ContinuousLinearMap.ext fun x => by simpa using DFunLike.congr_fun L.Wp_V x
  Wm_V := ContinuousLinearMap.ext fun x => by simpa using DFunLike.congr_fun L.Wm_V x
  pyth v := by simpa using L.pyth (U.symm v)
  split pp hpp pm hpm := by
    obtain ⟨g, hg, hle⟩ := L.split pp hpp pm hpm
    refine ⟨g, by rwa [Level.transport_t, Level.transport_θ, Tests_uconj], ?_⟩
    calc _ = ‖Subset.uconj U (aeval b.t g - (1 / 2 : ℂ) • (adjoint L.Wp ∘L aeval a.t pp ∘L L.Wp
          + adjoint L.Wm ∘L aeval a.t pm ∘L L.Wm))‖ := by
          congr 1
          refine ContinuousLinearMap.ext fun x => ?_
          simp [aeval_uconj, ContinuousLinearMap.adjoint_comp]
      _ ≤ _ := by rw [norm_uconj]; exact hle
  reach hn v w hv hw hm hp := by
    obtain ⟨g, hg, hμ⟩ := L.reach hn (U.symm v) (U.symm w) (by simpa using hv) (by simpa using hw)
      (by simpa using hm) (by simpa using hp)
    refine ⟨g, by rwa [Level.transport_t, Level.transport_θ, Tests_uconj], ?_⟩
    rw [Level.transport_t, aeval_uconj, uconj_apply, ← U.inner_map_map (U.symm w),
      U.apply_symm_apply] at *
    exact hμ
  c_lt hn := L.c_lt hn
  conv hn := by
    calc _ = ‖U.toLinearIsometry.toContinuousLinearMap ∘L ((b.t ^ L.c) ∘L L.V.toContinuousLinearMap
          - L.V.toContinuousLinearMap ∘L aeval a.t (tgt n (finrank ℂ a.K)))‖ := by
          congr 1
          refine ContinuousLinearMap.ext fun x => ?_
          simp [uconj_pow_apply]
      _ ≤ _ := by rw [LinearIsometry.norm_toContinuousLinearMap_comp]; exact L.conv hn
  conv_adj hn := by
    calc _ = ‖U.toLinearIsometry.toContinuousLinearMap ∘L
          ((adjoint b.t ^ L.c) ∘L L.V.toContinuousLinearMap
          - L.V.toContinuousLinearMap ∘L adjoint (aeval a.t (tgt n (finrank ℂ a.K))))‖ := by
          congr 1
          refine ContinuousLinearMap.ext fun x => ?_
          simp [uconj_pow_apply, adjoint_uconj]
      _ ≤ _ := by rw [LinearIsometry.norm_toContinuousLinearMap_comp]; exact L.conv_adj hn
  conv_norm hn := by
    rw [Level.transport_t, uconj_pow, norm_uconj]
    exact L.conv_norm hn
  two_mul := L.two_mul

@[simp] theorem Link.transport_V {n : ℕ} {a : Level n} {b : Level (n + 1)} (L : Link τ tgt ϑ n a b)
    (U : b.K ≃ₗᵢ[ℂ] b.K) (v : a.K) : (L.transport U).V v = U (L.V v) := rfl

theorem Link.transport_D {n : ℕ} {a : Level n} {b : Level (n + 1)} (L : Link τ tgt ϑ n a b)
    (U : b.K ≃ₗᵢ[ℂ] b.K) : (L.transport U).D = Subset.uconj U L.D := rfl

theorem Link.transport_c {n : ℕ} {a : Level n} {b : Level (n + 1)} (L : Link τ tgt ϑ n a b)
    (U : b.K ≃ₗᵢ[ℂ] b.K) : (L.transport U).c = L.c := rfl

/-- The additional properties of a step are transported along `U`. -/
theorem Link.Extra.transport {F : Free} {n : ℕ} {xa : XLevel n} {b : Level (n + 1)}
    {L : Link τ tgt ϑ n xa.lev b} {rk : ℕ} (E : L.Extra F xa rk) (U : b.K ≃ₗᵢ[ℂ] b.K) :
    (L.transport U).Extra F xa rk := by
  have hsub : (b.transport U).t - (L.transport U).D = Subset.uconj U (b.t - L.D) :=
    (map_sub (Subset.uconj U) b.t L.D).symm
  exact
    { rank_le := by rw [hsub, finrank_range_uconj]; exact E.rank_le
      rk_sep := E.rk_sep
      η_le := E.η_le
      η_le_acc := E.η_le_acc
      trace := by rw [hsub, traceNorm_uconj]; exact E.trace
      trace_acc := by rw [hsub, traceNorm_uconj]; exact E.trace_acc
      c_dvd := E.c_dvd
      c_ge := E.c_ge
      gap := fun hn => (E.gap hn).uconj U
      sepF := fun hn k hk hkd => (E.sepF hn k hk hkd).uconj U }

/-- The step `X : xa → xb` transported along a unitary `U` of `K_{n+1}`. -/
def XLink.transport' {F : Free} {n : ℕ} {xa : XLevel n} {xb : XLevel (n + 1)}
    (X : XLink τ tgt ϑ F n xa xb) (U : xb.lev.K ≃ₗᵢ[ℂ] xb.lev.K) :
    XLink τ tgt ϑ F n xa (xa.next F (xb.lev.transport U) X.rk) where
  L := X.L.transport U
  rk := X.rk
  A_eq := rfl
  ηacc_eq := rfl
  ξacc_eq := rfl
  ex := X.ex.transport U

/-- **Transport of a step along a unitary.** Given a step `X : xa → xb` and a unitary `U` of
`K_{n+1}`, there is a step from `xa` to the level `(K_{n+1}, U T_{n+1} U⁻¹, U e_{n+1})` with
`V' = U V`, `D' = U D U⁻¹`, the same `c_n` and rank bound; a return step (`RetStep`, §8.a) is
transported to a return step. -/
theorem XLink.transport {F : Free} {n : ℕ} {xa : XLevel n} {xb : XLevel (n + 1)}
    (X : XLink τ tgt ϑ F n xa xb) (U : xb.lev.K ≃ₗᵢ[ℂ] xb.lev.K) :
    ∃ X' : XLink τ tgt ϑ F n xa (xa.next F (xb.lev.transport U) X.rk),
      (∀ v, X'.L.V v = U (X.L.V v)) ∧ X'.L.D = Subset.uconj U X.L.D ∧ X'.L.c = X.L.c ∧
      X'.rk = X.rk ∧
      ∀ τ0 : ℝ, RetStep n τ0 xa.lev.t xa.lev.e xb.lev.t X.L.V X.L.c →
        RetStep n τ0 xa.lev.t xa.lev.e (xb.lev.transport U).t X'.L.V X'.L.c :=
  ⟨X.transport' U, fun _ => rfl, rfl, rfl, rfl, fun _ h => h.uconj U⟩

end Construction
end Subset
