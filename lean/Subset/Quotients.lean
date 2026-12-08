/-
`subset.tex`, §7.b: Proposition 7.4 (`prop:shiftquot`) — finite-dimensional quotients of `C*(T)`.

Encodings.
* `Subset.truncShift k` (from `Subset/ConvQF.lean`) : `F_k` on `ℂ^k = EuclideanSpace ℂ (Fin k)`.
  The algebra of `k × k` matrices is the `C*`-algebra of all operators on `EuclideanSpace ℂ (Fin k)`.
* `Subset.IsSumTruncShifts F` : `F = ⨁_{k ≥ 1} F_k` up to unitary equivalence: the space has a Hilbert
  basis `b ⟨k, j⟩` (`k ≥ 0`, `j < k + 1`) on which `F` acts as `F_{k+1}` in each block.
* `Subset.IsUnilateralShift U` : `U` is the unilateral shift: `U b_n = b_{n+1}` on a Hilbert basis.
* `Tower.HasF 𝔗` : at every separation level `n` and for `1 ≤ k < d_n`, `D_n` has a reducing subspace on
  which it is unitarily equivalent to `F_k` (Proposition 3.1(a); not recorded in (T1) nor in `Tower`).
* a surjective `*`-homomorphism `C*(T) → 𝔄` mapping `T` to `a` is a `φ : Cstar T →⋆ₐ[ℂ] 𝔄`.
-/

import Subset.CalkinB
import Subset.TowerFree
import Subset.ShiftCircle

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

section Extension

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

/-- Standard step used three times in the proof of `prop:shiftquot` (proved in `Subset/CstarHom.lean`):
if `‖f(S, S†)‖ ≤ ‖f(T, T†)‖` for every polynomial `f` in two non-commuting variables, then
`f(T, T†) ↦ f(S, S†)` is well defined and contractive, and extends to a `*`-homomorphism of `C*(T)` onto
`C*(S)` (onto, because the range of a `*`-homomorphism of `C*`-algebras is closed). -/
theorem exists_starAlgHom_of_norm_le (T : H →L[ℂ] H) (S : HF →L[ℂ] HF)
    (h : ∀ f : FreeAlgebra ℂ (Fin 2), ‖ncEval S f‖ ≤ ‖ncEval T f‖) :
    ∃ φ : Cstar T →⋆ₐ[ℂ] Cstar S, Function.Surjective φ ∧
      φ ⟨T, StarAlgebra.elemental.self_mem ℂ T⟩ = ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩ :=
  exists_starAlgHom_of_norm_le' T S h

/-- Proof of `prop:shiftquot`(a) (proved in `Subset/CstarHom.lean`): `C*(F_k)` contains the rank-one
projection `I − F_k F_k†` and with it all matrix units, so it is the algebra of all `k × k` matrices. -/
theorem Cstar_truncShift (k : ℕ) (hk : 1 ≤ k) : Cstar (truncShift k) = ⊤ :=
  Cstar_truncShift' k hk

/-- A closed `*`-subalgebra which contains `x` contains `C*(x)`. -/
theorem elemental_le {A : Type*} [CStarAlgebra A] {x : A} {S : StarSubalgebra ℂ A}
    (hS : IsClosed (S : Set A)) (hx : x ∈ S) : StarAlgebra.elemental ℂ x ≤ S :=
  StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (by intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact hx)) hS

/-- `C*(T†) = C*(T)`. -/
theorem Cstar_adjoint (T : H →L[ℂ] H) : Cstar (adjoint T) = Cstar T := by
  refine le_antisymm (elemental_le (StarAlgebra.elemental.isClosed ℂ T) ?_)
    (elemental_le (StarAlgebra.elemental.isClosed ℂ (adjoint T)) ?_)
  · exact StarAlgebra.elemental.star_self_mem ℂ T
  · have := StarAlgebra.elemental.star_self_mem ℂ (adjoint T)
    rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint] at this

/-- Transport of a surjective `*`-homomorphism along an equality of the target subalgebras. -/
theorem exists_starAlgHom_congr {A B : Type*} [Semiring A] [Algebra ℂ A] [StarRing A] [Semiring B]
    [Algebra ℂ B] [StarRing B] [StarModule ℂ B] {S S' : StarSubalgebra ℂ B} (h : S = S')
    (φ : A →⋆ₐ[ℂ] S) (hφ : Function.Surjective φ) :
    ∃ φ' : A →⋆ₐ[ℂ] S', Function.Surjective φ' ∧ ∀ a, ((φ' a : S') : B) = φ a := by
  subst h
  exact ⟨φ, hφ, fun _ => rfl⟩

end Extension

namespace Tower

/-- Proposition 3.1(a), the summands `F_k`: at every separation level `n` and for every `1 ≤ k < d_n`,
`D_n` has a reducing subspace on which it is unitarily equivalent to `F_k`. -/
def HasF (𝔗 : Tower) : Prop :=
  ∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n →
    ∃ Y : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] 𝔗.K (n + 1),
      𝔗.D n ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L truncShift k ∧
      adjoint (𝔗.D n) ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L adjoint (truncShift k)

/-- The backward shift on `ℂ^k`. -/
theorem _root_.Subset.exists_backShift (k : ℕ) :
    ∃ G : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k),
      ∀ i : Fin k, G (EuclideanSpace.single i (1 : ℂ)) =
        if h : 0 < (i : ℕ) then EuclideanSpace.single ⟨(i : ℕ) - 1, by omega⟩ (1 : ℂ) else 0 := by
  refine ⟨LinearMap.toContinuousLinearMap ((EuclideanSpace.basisFun (Fin k) ℂ).toBasis.constr ℂ
      (fun i => if h : 0 < (i : ℕ) then EuclideanSpace.single ⟨(i : ℕ) - 1, by omega⟩ (1 : ℂ)
        else 0)), fun i => ?_⟩
  have := (EuclideanSpace.basisFun (Fin k) ℂ).toBasis.constr_basis ℂ
    (fun i : Fin k => if h : 0 < (i : ℕ) then
      EuclideanSpace.single (⟨(i : ℕ) - 1, by omega⟩ : Fin k) (1 : ℂ) else 0) i
  simpa using this

/-- A summand of `D` in the form `GapShift V D 1 k` gives an isometry `Y : ℂ^k → E` with
`D Y = Y F_k` and `D† Y = Y F_k†`. -/
theorem _root_.Subset.GapShift.exists_isometry {K E : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : K →ₗᵢ[ℂ] E} {D : E →L[ℂ] E} {k : ℕ} (h : GapShift V D 1 k) :
    ∃ Y : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] E,
      D ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L truncShift k ∧
      adjoint D ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L adjoint (truncShift k) := by
  obtain ⟨f, hf, -, hD, hDadj⟩ := h
  obtain ⟨Y, hY⟩ := exists_isometry_single f hf
  obtain ⟨G, hG⟩ := exists_backShift k
  have h1 : D ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L truncShift k := by
    refine clm_ext_single fun i => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hY, truncShift_single, hD]
    split_ifs with h'
    · rw [hY, Complex.ofReal_one, one_smul]
    · rw [map_zero]
  have h2 : adjoint D ∘L Y.toContinuousLinearMap = Y.toContinuousLinearMap ∘L G := by
    refine clm_ext_single fun i => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hY, hG, hDadj]
    split_ifs with h'
    · rw [hY, Complex.ofReal_one, one_smul]
    · rw [map_zero]
  have hYY : adjoint Y.toContinuousLinearMap ∘L Y.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ _ := by
    ext1 x
    exact adj_J Y x
  have h3 : adjoint (truncShift k) = G := by
    have e1 : truncShift k = adjoint Y.toContinuousLinearMap ∘L D ∘L Y.toContinuousLinearMap := by
      rw [h1, ← ContinuousLinearMap.comp_assoc, hYY, ContinuousLinearMap.id_comp]
    have e2 : G = adjoint Y.toContinuousLinearMap ∘L adjoint D ∘L Y.toContinuousLinearMap := by
      rw [h2, ← ContinuousLinearMap.comp_assoc, hYY, ContinuousLinearMap.id_comp]
    rw [e2]
    conv_lhs => rw [e1]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  exact ⟨Y, h1, by rw [h3]; exact h2⟩

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}
  {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

/-- `T` as an element of `C*(T)`. -/
abbrev gen (T : H →L[ℂ] H) : Cstar T := ⟨T, StarAlgebra.elemental.self_mem ℂ T⟩

/-- `d_n > n`. -/
theorem lt_d (𝔗 : Tower) (n : ℕ) : n < 𝔗.d n := by
  induction n with
  | zero => exact 𝔗.d_pos 0
  | succ n ih => exact lt_of_le_of_lt ih (𝔗.d_lt n)

/-- Proof of `prop:shiftquot`, the key estimate: `‖f(F_k, F_k†)‖ ≤ ‖f(T, T†)‖` for every `k ≥ 1` and
every polynomial `f` in two non-commuting variables. -/
theorem IsLimitOp.norm_ncEval_truncShift_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (hF : 𝔗.HasF) (k : ℕ) (hk : 1 ≤ k) (f : FreeAlgebra ℂ (Fin 2)) :
    ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖ := by
  obtain ⟨M, L, -, hL0, hML⟩ := ncEval_lipschitz f
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  have h3 : Tendsto (fun j : ℕ => 3 * j + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 3 * j + 1)) tendsto_id
  have h30 : Tendsto (fun j : ℕ => 3 * j) atTop atTop :=
    Filter.tendsto_atTop_mono (fun j => (by omega : j ≤ 3 * j)) tendsto_id
  have hlim : Tendsto (fun j : ℕ => ‖ncEval T f‖ * ‖u‖ + L * 𝔗.η (3 * j + 1) * ‖u‖
      + ncErr ι T f (3 * j + 1) * ‖u‖) atTop (𝓝 (‖ncEval T f‖ * ‖u‖)) := by
    have a3 := ((𝔗.η_tendsto.comp h30).const_mul L).mul_const ‖u‖
    have a4 := ((hT.ncErr_tendsto hι f).comp h3).mul_const ‖u‖
    simpa using (tendsto_const_nhds.add a3).add a4
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  set n := 3 * j with hn
  have hkd : k < 𝔗.d n := lt_of_le_of_lt (by omega) (𝔗.lt_d n)
  obtain ⟨Y, hD, hDadj⟩ := hF n (by omega) k hk hkd
  have h1 := ncErr_apply (ι := ι) (T := T) f (n + 1) (Y u)
  have h2 : ncEval (𝔗.D n) f (Y u) = Y (ncEval (truncShift k) f u) :=
    DFunLike.congr_fun (ncEval_comp_of_comp _ _ _ hD hDadj f) u
  have h4 : ‖ncEval (𝔗.T (n + 1)) f (Y u) - ncEval (𝔗.D n) f (Y u)‖
      ≤ L * 𝔗.η (n + 1) * ‖u‖ := by
    have := (ncEval (𝔗.T (n + 1)) f - ncEval (𝔗.D n) f).le_opNorm (Y u)
    rw [LinearIsometry.norm_map] at this
    have h5 := ((hML _ _ _ (𝔗.norm_T_le_three (n + 1)) (𝔗.norm_D_le_three n)).2).trans
      (mul_le_mul_of_nonneg_left (𝔗.norm_T_sub_D_le n) hL0)
    exact this.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
  rw [h2] at h4
  have h6 := norm_sub_norm_le (Y (ncEval (truncShift k) f u)) (ncEval (𝔗.T (n + 1)) f (Y u))
  rw [norm_sub_rev, LinearIsometry.norm_map] at h6
  have h7 := norm_sub_norm_le (ι (n + 1) (ncEval (𝔗.T (n + 1)) f (Y u)))
    (ncEval T f (ι (n + 1) (Y u)))
  rw [norm_sub_rev, LinearIsometry.norm_map] at h7
  have h8 := (ncEval T f).le_opNorm (ι (n + 1) (Y u))
  rw [LinearIsometry.norm_map] at h8 h1
  rw [LinearIsometry.norm_map] at h8
  linarith

/-- **Proposition 7.4** (`prop:shiftquot`), main assertion: the map `T ↦ F` extends to a surjective
`*`-homomorphism `C*(T) → C*(F)`, `F = ⨁_k F_k`. -/
theorem IsLimitOp.shiftquot (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hF : 𝔗.HasF)
    (F : HF →L[ℂ] HF) (hFF : IsSumTruncShifts F) :
    ∃ φ : Cstar T →⋆ₐ[ℂ] Cstar F, Function.Surjective φ ∧ φ (gen T) = gen F :=
  exists_starAlgHom_of_norm_le T F
    (hFF.norm_ncEval_le T fun k hk f => hT.norm_ncEval_truncShift_le hι hF k hk f)

/-- **Proposition 7.4(a)**: for every `k ≥ 1` there is a surjective `*`-homomorphism of `C*(T)` onto the
algebra of `k × k` matrices which maps `T` to `F_k`. -/
theorem IsLimitOp.shiftquot_a (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hF : 𝔗.HasF)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ φ : Cstar T →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)),
      Function.Surjective φ ∧ φ (gen T) = truncShift k := by
  obtain ⟨φ, hφ, hφT⟩ := exists_starAlgHom_of_norm_le T (truncShift k)
    (hT.norm_ncEval_truncShift_le hι hF k hk)
  refine ⟨(Cstar (truncShift k)).subtype.comp φ, fun A => ?_, ?_⟩
  · have hA : A ∈ Cstar (truncShift k) := by rw [Cstar_truncShift k hk]; trivial
    obtain ⟨x, hx⟩ := hφ ⟨A, hA⟩
    exact ⟨x, by simp [hx]⟩
  · simp [gen, hφT]

/-- **Proposition 7.4(b)**: there are `*`-homomorphisms of `C*(T)` onto `C*(U)` which map `T` to `U`,
respectively to `U†`, and a `*`-homomorphism onto `C(𝕋)` which maps `T` to the function `z`. -/
theorem IsLimitOp.shiftquot_b (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hF : 𝔗.HasF)
    (U : HF →L[ℂ] HF) (hU : IsUnilateralShift U) :
    (∃ φ : Cstar T →⋆ₐ[ℂ] Cstar U, Function.Surjective φ ∧ φ (gen T) = gen U) ∧
    (∃ φ : Cstar T →⋆ₐ[ℂ] Cstar U, Function.Surjective φ ∧ φ (gen T) = star (gen U)) ∧
    (∃ φ : Cstar T →⋆ₐ[ℂ] C(Circle, ℂ), Function.Surjective φ ∧ φ (gen T) = circleZ) := by
  have hk : ∀ k, 1 ≤ k → ∀ f, ‖ncEval (truncShift k) f‖ ≤ ‖ncEval T f‖ :=
    fun k hk f => hT.norm_ncEval_truncShift_le hι hF k hk f
  have hn := fun f => hU.norm_ncEval_le T hT.norm_le_three hk f
  refine ⟨exists_starAlgHom_of_norm_le T U fun f => (hn f).1, ?_, ?_⟩
  · obtain ⟨φ, hφ, hφT⟩ := exists_starAlgHom_of_norm_le T (adjoint U) fun f => (hn f).2
    obtain ⟨φ', hφ', hφφ'⟩ := exists_starAlgHom_congr (Cstar_adjoint U) φ hφ
    refine ⟨φ', hφ', Subtype.ext ?_⟩
    rw [hφφ', hφT]
    rfl
  · have hU3 : ‖U‖ ≤ 3 := by
      have := (hn (FreeAlgebra.ι ℂ 0)).1
      rw [ncEval_ι0, ncEval_ι0] at this
      exact this.trans hT.norm_le_three
    have h : ∀ f : FreeAlgebra ℂ (Fin 2), ‖ev circleZ f‖ ≤ ‖ev T f‖ := by
      intro f
      rw [ContinuousMap.norm_le _ (norm_nonneg _)]
      intro w
      rw [ev_circleZ_apply]
      exact (hU.norm_ev_le hU3 w (Circle.norm_coe w) f).trans (hn f).1
    obtain ⟨φ, hφ, hφT⟩ := exists_starAlgHom_elemental T circleZ h
    refine ⟨(StarAlgebra.elemental ℂ circleZ).subtype.comp φ, fun g => ?_, ?_⟩
    · have hg : g ∈ StarAlgebra.elemental ℂ circleZ := by rw [elemental_circleZ]; trivial
      obtain ⟨x, hx⟩ := hφ ⟨g, hg⟩
      exact ⟨x, by simp [hx]⟩
    · simp [gen, hφT]

/-- **Proposition 7.4(c)**, first part: `C*(T)` acts irreducibly on `H` (no non-trivial closed subspace is
invariant under `C*(T)`). Since the identity representation is faithful, this is also the statement
that `C*(T)` is primitive. -/
theorem IsLimitOp.irreducible (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (M : Submodule ℂ H)
    (hM : IsClosed (M : Set H)) (hinv : ∀ A ∈ Cstar T, ∀ x ∈ M, A x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hxM, hx0⟩ := (Submodule.ne_bot_iff M).1 hbot
  have hd := (hT.universal_cyclicity hι).2.1 x hx0
  have hsub : (Set.range fun p : ℂ[X] => aeval T p x) ⊆ (M : Set H) := by
    rintro _ ⟨p, rfl⟩
    refine hinv _ ?_ x hxM
    have h1 : aeval T p ∈ Algebra.adjoin ℂ ({T} : Set (H →L[ℂ] H)) :=
      Polynomial.aeval_mem_adjoin_singleton ℂ T
    have h2 : Algebra.adjoin ℂ ({T} : Set (H →L[ℂ] H)) ≤ (Cstar T).toSubalgebra :=
      Algebra.adjoin_le (by
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        exact StarAlgebra.elemental.self_mem ℂ T)
    exact h2 h1
  have : closure (Set.range fun p : ℂ[X] => aeval T p x) ⊆ (M : Set H) :=
    closure_minimal hsub hM
  rw [hd.closure_eq] at this
  exact SetLike.coe_injective (Set.eq_univ_of_univ_subset this)

/-- **Proposition 7.4(c)**, second part: `C*(T)` is not simple: it has a closed two-sided ideal which is
neither `0` nor `C*(T)` (the kernel of the character of (a) for `k = 1`). -/
theorem IsLimitOp.not_simple (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (hF : 𝔗.HasF) :
    ∃ I : TwoSidedIdeal (Cstar T), IsClosed (I : Set (Cstar T)) ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  obtain ⟨φ, -, hφT⟩ := hT.shiftquot_a hι hF 1 le_rfl
  have h0 : truncShift 1 = 0 := by
    ext x i
    have hx : x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) := by
      ext j; fin_cases j; simp
    rw [hx, map_smul, truncShift_single]
    simp
  refine ⟨TwoSidedIdeal.ker φ, ?_, ?_, ?_⟩
  · have hc : Continuous φ :=
      AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le φ a
    have : (TwoSidedIdeal.ker φ : Set (Cstar T)) = φ ⁻¹' {0} := by
      ext x; exact TwoSidedIdeal.mem_ker φ
    rw [this]
    exact isClosed_singleton.preimage hc
  · intro h
    have hmem : gen T ∈ TwoSidedIdeal.ker φ := (TwoSidedIdeal.mem_ker φ).2 (by rw [hφT, h0])
    rw [h, TwoSidedIdeal.mem_bot] at hmem
    have hT0 : T = 0 := congrArg Subtype.val hmem
    obtain ⟨y, hy0, -⟩ := exists_orthogonal ι (0 : H)
    exact hy0 ((hT.universal_cyclicity hι).2.2.2.1 0 y (by rw [hT0]; simp))
  · intro h
    have hmem : (1 : Cstar T) ∈ TwoSidedIdeal.ker φ := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_ker, map_one] at hmem
    have := DFunLike.congr_fun hmem (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))
    have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0 = 0 := by
      simpa using congrFun (congrArg (fun v : EuclideanSpace ℂ (Fin 1) => (v : Fin 1 → ℂ)) this) 0
    simp at h1

end Tower

end Subset
