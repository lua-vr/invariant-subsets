/-
Two facts on `C*`-algebras used in the proof of Proposition 7.3 (`prop:shiftquot`) of `subset.tex`
(statements of `Subset/Quotients.lean`, proved here under primed names):

* `exists_starAlgHom_of_norm_le'` : if `‖f(S, S†)‖ ≤ ‖f(T, T†)‖` for all non-commutative polynomials
  `f`, there is a `*`-homomorphism of `C*(T)` onto `C*(S)` with `T ↦ S`;
* `Cstar_truncShift'`             : `C*(F_k)` is the algebra of all operators on `ℂ^k`.

Auxiliary: `surjective_of_denseRange` (a `*`-homomorphism of `C*`-algebras with dense range is onto; the
quotient `C*`-algebra is not in Mathlib, the proof truncates self-adjoint preimages by the functional
calculus), `coe_elemental_eq_closure` (`C*(x)` is the closure of `{f(x, x*)}`).
-/

import Subset.CalkinB
import Subset.ConvRows

open Filter Topology
open scoped CStarAlgebra InnerProductSpace ComplexStarModule
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

section Surj

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- A self-adjoint element of the range of a `*`-homomorphism has a self-adjoint preimage of the same
norm (truncate a self-adjoint preimage by the functional calculus). -/
theorem exists_selfAdjoint_preimage (φ : A →⋆ₐ[ℂ] B) (a₀ : A) (hb : IsSelfAdjoint (φ a₀)) :
    ∃ a : A, φ a = φ a₀ ∧ ‖a‖ ≤ ‖φ a₀‖ := by
  set b := φ a₀ with hbdef
  set a₁ : A := (2⁻¹ : ℂ) • (a₀ + star a₀) with ha₁
  have hsa : IsSelfAdjoint a₁ := by
    rw [IsSelfAdjoint, ha₁, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hφa₁ : φ a₁ = b := by
    rw [ha₁, map_smul, map_add, map_star, ← hbdef, hb.star_eq, ← two_smul ℂ b, smul_smul]
    norm_num
  set g : ℝ → ℝ := fun t => max (-‖b‖) (min ‖b‖ t) with hg
  have hgc : Continuous g := by fun_prop
  refine ⟨cfc g a₁, ?_, ?_⟩
  · have hsb : IsSelfAdjoint (φ a₁) := hφa₁ ▸ hb
    rw [StarAlgHom.map_cfc φ g a₁ hgc.continuousOn (map_continuous φ) hsa hsb, hφa₁]
    have h1 : cfc g b = cfc (id : ℝ → ℝ) b := by
      refine cfc_congr fun x hx => ?_
      have h2 : ‖x‖ ≤ ‖b‖ := spectrum.norm_le_norm_of_mem hx
      rw [Real.norm_eq_abs, abs_le] at h2
      simp only [hg, id]
      rw [min_eq_right h2.2, max_eq_right h2.1]
    rw [h1, cfc_id ℝ b hb]
  · refine norm_cfc_le (norm_nonneg b) fun x _ => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [norm_nonneg b]) (min_le_left _ _)⟩

/-- A `*`-homomorphism of `C*`-algebras with dense range is surjective. -/
theorem surjective_of_denseRange (φ : A →⋆ₐ[ℂ] B) (hd : DenseRange φ) : Function.Surjective φ := by
  have hsa : ∀ b : B, IsSelfAdjoint b → ∃ a, φ a = b := by
    intro b hb
    have hex : ∀ n : ℕ, ∃ s : A, IsSelfAdjoint (φ s) ∧ ‖b - φ s‖ < (1 / 2) ^ n := by
      intro n
      obtain ⟨y, hy⟩ := hd.exists_dist_lt b (show (0 : ℝ) < (1 / 2) ^ n by positivity)
      rw [dist_eq_norm] at hy
      refine ⟨(2⁻¹ : ℂ) • (y + star y), ?_, ?_⟩
      · rw [IsSelfAdjoint, map_smul, map_add, map_star, star_smul, star_add, star_star, add_comm]
        congr 1
        simp
      · have e : b - φ ((2⁻¹ : ℂ) • (y + star y)) =
            (2⁻¹ : ℂ) • ((b - φ y) + star (b - φ y)) := by
          rw [map_smul, map_add, map_star, star_sub, hb.star_eq, smul_add, smul_add, smul_sub,
            smul_sub]
          have : b = (2⁻¹ : ℂ) • b + (2⁻¹ : ℂ) • b := by
            rw [← add_smul]; norm_num
          nth_rw 1 [this]
          abel
        rw [e, norm_smul]
        have h2 : ‖(b - φ y) + star (b - φ y)‖ ≤ 2 * ‖b - φ y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_star]; linarith
        have h3 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
        rw [h3]
        linarith
    choose s hs1 hs2 using hex
    have hd' : ∀ n, ∃ a : A, φ a = φ (s (n + 1) - s n) ∧ ‖a‖ ≤ ‖φ (s (n + 1) - s n)‖ := fun n =>
      exists_selfAdjoint_preimage φ _ (by
        rw [map_sub]; exact (hs1 (n + 1)).sub (hs1 n))
    choose a ha1 ha2 using hd'
    have hbound : ∀ n, ‖a n‖ ≤ 2 * (1 / 2) ^ n := by
      intro n
      refine (ha2 n).trans ?_
      have e : φ (s (n + 1) - s n) = (b - φ (s n)) - (b - φ (s (n + 1))) := by
        rw [map_sub]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have h1 := (hs2 n).le
      have h2 := (hs2 (n + 1)).le
      have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      linarith
    have hsum : Summable a :=
      Summable.of_norm_bounded (summable_geometric_two.mul_left 2) hbound
    refine ⟨s 0 + ∑' n, a n, ?_⟩
    have hpart : ∀ N, φ (s 0 + ∑ n ∈ Finset.range N, a n) = φ (s N) := by
      intro N
      rw [map_add, map_sum]
      simp only [ha1, map_sub]
      rw [Finset.sum_range_sub (fun n => φ (s n))]
      abel
    have h1 : Tendsto (fun N => φ (s 0 + ∑ n ∈ Finset.range N, a n)) atTop
        (𝓝 (φ (s 0 + ∑' n, a n))) :=
      ((map_continuous φ).tendsto _).comp (hsum.hasSum.tendsto_sum_nat.const_add (s 0))
    have h2 : Tendsto (fun N => φ (s N)) atTop (𝓝 b) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [norm_sub_rev]; exact (hs2 N).le
    simp only [hpart] at h1
    exact tendsto_nhds_unique h1 h2
  intro b
  obtain ⟨a1, h1⟩ := hsa (ℜ b : B) (ℜ b).2
  obtain ⟨a2, h2⟩ := hsa (ℑ b : B) (ℑ b).2
  refine ⟨a1 + Complex.I • a2, ?_⟩
  rw [map_add, map_smul, h1, h2, realPart_add_I_smul_imaginaryPart]

end Surj

section Factor

variable {A B C : Type*} [Semiring A] [Algebra ℂ A] [StarRing A] [Semiring B] [Algebra ℂ B]
  [StarRing B] [Semiring C] [Algebra ℂ C] [StarRing C]

/-- A `*`-homomorphism factors through a bijective one. -/
theorem exists_starAlgHom_factor (π1 : A →⋆ₐ[ℂ] B) (π2 : A →⋆ₐ[ℂ] C)
    (h : Function.Bijective π1) : ∃ φ : B →⋆ₐ[ℂ] C, ∀ a, φ (π1 a) = π2 a := by
  obtain ⟨hinj, hs1⟩ := h
  choose ψ hψ using hs1
  have hψ' : ∀ z, ψ (π1 z) = z := fun z => hinj (hψ _)
  exact
    ⟨{ toFun := fun y => π2 (ψ y)
       map_one' := by
         have : ψ 1 = 1 := hinj (by rw [hψ, map_one])
         rw [this, map_one]
       map_mul' := fun x y => by
         have : ψ (x * y) = ψ x * ψ y := hinj (by rw [hψ, map_mul, hψ, hψ])
         rw [this, map_mul]
       map_zero' := by
         have : ψ 0 = 0 := hinj (by rw [hψ, map_zero])
         rw [this, map_zero]
       map_add' := fun x y => by
         have : ψ (x + y) = ψ x + ψ y := hinj (by rw [hψ, map_add, hψ, hψ])
         rw [this, map_add]
       commutes' := fun r => by
         have : ψ (algebraMap ℂ _ r) = algebraMap ℂ _ r :=
           hinj (by rw [hψ]; exact (AlgHomClass.commutes π1 r).symm)
         rw [this]; exact AlgHomClass.commutes π2 r
       map_star' := fun x => by
         have e1 : π1 (star (ψ x)) = star x :=
           (map_star π1 (ψ x)).trans (congrArg star (hψ x))
         have : ψ (star x) = star (ψ x) := hinj ((hψ _).trans e1.symm)
         rw [this]; exact map_star π2 (ψ x) },
      fun a => congrArg π2 (hψ' a)⟩

end Factor

section Elemental

variable {A : Type*} [CStarAlgebra A]

/-- `f ↦ f(x, x*)` for a polynomial `f` in two non-commuting variables. -/
def ev (x : A) : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] A := FreeAlgebra.lift ℂ ![x, star x]

theorem ev_mem_adjoin (x : A) (f : FreeAlgebra ℂ (Fin 2)) :
    ev x f ∈ StarAlgebra.adjoin ℂ ({x} : Set A) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem _ r
  | grade1 i =>
    fin_cases i
    · have : ev x (FreeAlgebra.ι ℂ 0) = x := by simp [ev]
      rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl, this]
      exact StarAlgebra.self_mem_adjoin_singleton ℂ x
    · have : ev x (FreeAlgebra.ι ℂ 1) = star x := by simp [ev]
      rw [show (⟨1, by norm_num⟩ : Fin 2) = 1 from rfl, this]
      exact star_mem (StarAlgebra.self_mem_adjoin_singleton ℂ x)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem exists_ev_star (x : A) (f : FreeAlgebra ℂ (Fin 2)) :
    ∃ g : FreeAlgebra ℂ (Fin 2), ev x g = star (ev x f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    exact ⟨algebraMap ℂ _ (star r), by rw [AlgHom.commutes, AlgHom.commutes, algebraMap_star_comm]⟩
  | grade1 i =>
    fin_cases i
    · exact ⟨FreeAlgebra.ι ℂ 1, by simp [ev]⟩
    · exact ⟨FreeAlgebra.ι ℂ 0, by simp [ev]⟩
  | mul a b ha hb =>
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    exact ⟨gb * ga, by rw [map_mul, map_mul, star_mul, hga, hgb]⟩
  | add a b ha hb =>
    obtain ⟨ga, hga⟩ := ha
    obtain ⟨gb, hgb⟩ := hb
    exact ⟨ga + gb, by rw [map_add, map_add, star_add, hga, hgb]⟩

theorem mem_range_ev_of_mem_adjoin (x : A) {y : A} (hy : y ∈ StarAlgebra.adjoin ℂ ({x} : Set A)) :
    y ∈ Set.range (ev x) := by
  induction hy using StarAlgebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    exact ⟨FreeAlgebra.ι ℂ 0, by simp [ev, hz]⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, AlgHom.commutes _ r⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨f + g, map_add _ _ _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨f * g, map_mul _ _ _⟩
  | star a _ ha =>
    obtain ⟨f, rfl⟩ := ha
    exact exists_ev_star x f

/-- `C*(x)` is the closure of `{f(x, x*)}`. -/
theorem coe_elemental_eq_closure (x : A) :
    (StarAlgebra.elemental ℂ x : Set A) = closure (Set.range (ev x)) := by
  have : (StarAlgebra.adjoin ℂ ({x} : Set A) : Set A) = Set.range (ev x) :=
    Set.Subset.antisymm (fun y hy => mem_range_ev_of_mem_adjoin x hy)
      (by rintro _ ⟨f, rfl⟩; exact ev_mem_adjoin x f)
  rw [← this]
  rfl

end Elemental

section Extension

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {HF : Type} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [CompleteSpace HF]

theorem ev_eq_ncEval (T : H →L[ℂ] H) : ev T = ncEval T := rfl

theorem ev_prod (T : H →L[ℂ] H) (S : HF →L[ℂ] HF) (f : FreeAlgebra ℂ (Fin 2)) :
    ev ((T, S) : (H →L[ℂ] H) × (HF →L[ℂ] HF)) f = (ncEval T f, ncEval S f) := by
  have : ev ((T, S) : (H →L[ℂ] H) × (HF →L[ℂ] HF)) = (ncEval T).prod (ncEval S) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i
    · simp [ev, ncEval]
    · simp [ev, ncEval]
      rfl
  rw [this]; rfl

/-- If `‖f(S, S†)‖ ≤ ‖f(T, T†)‖` for every polynomial `f` in two non-commuting variables, then there
is a `*`-homomorphism of `C*(T)` onto `C*(S)` which maps `T` to `S` (the statement of
`exists_starAlgHom_of_norm_le` of `Subset/Quotients.lean`). The graph `C*((T, S)) ⊆ B(H) × B(H_F)`
projects isometrically onto `C*(T)` and onto `C*(S)`. -/
theorem exists_starAlgHom_of_norm_le' (T : H →L[ℂ] H) (S : HF →L[ℂ] HF)
    (h : ∀ f : FreeAlgebra ℂ (Fin 2), ‖ncEval S f‖ ≤ ‖ncEval T f‖) :
    ∃ φ : Cstar T →⋆ₐ[ℂ] Cstar S, Function.Surjective φ ∧
      φ ⟨T, StarAlgebra.elemental.self_mem ℂ T⟩ = ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩ := by
  classical
  set Γ : StarSubalgebra ℂ ((H →L[ℂ] H) × (HF →L[ℂ] HF)) := StarAlgebra.elemental ℂ (T, S) with hΓ
  have hΓc : ∀ z ∈ Γ, z ∈ closure (Set.range fun f => (ncEval T f, ncEval S f)) := by
    intro z hz
    have h1 : z ∈ (Γ : Set _) := hz
    rw [hΓ, coe_elemental_eq_closure] at h1
    have h2 : Set.range (ev ((T, S) : (H →L[ℂ] H) × (HF →L[ℂ] HF))) =
        Set.range fun f => (ncEval T f, ncEval S f) := by
      ext w; simp only [Set.mem_range, ev_prod]
    rwa [h2] at h1
  have hmemΓ : ∀ f, ((ncEval T f, ncEval S f) : (H →L[ℂ] H) × (HF →L[ℂ] HF)) ∈ Γ := by
    intro f
    have h1 : ev ((T, S) : (H →L[ℂ] H) × (HF →L[ℂ] HF)) f ∈ (Γ : Set _) := by
      rw [hΓ, coe_elemental_eq_closure]; exact subset_closure ⟨f, rfl⟩
    rwa [ev_prod] at h1
  have hmemT : ∀ f, ncEval T f ∈ Cstar T := fun f => by
    have h1 : ev T f ∈ (Cstar T : Set _) := by
      rw [coe_elemental_eq_closure]; exact subset_closure ⟨f, rfl⟩
    exact h1
  have hmemS : ∀ f, ncEval S f ∈ Cstar S := fun f => by
    have h1 : ev S f ∈ (Cstar S : Set _) := by
      rw [coe_elemental_eq_closure]; exact subset_closure ⟨f, rfl⟩
    exact h1
  have hnorm : ∀ z ∈ Γ, ‖z.2‖ ≤ ‖z.1‖ := by
    intro z hz
    have hcl : IsClosed {z : (H →L[ℂ] H) × (HF →L[ℂ] HF) | ‖z.2‖ ≤ ‖z.1‖} :=
      isClosed_le (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact h f) hcl (hΓc z hz)
  have hfst : ∀ z ∈ Γ, z.1 ∈ Cstar T := by
    intro z hz
    have hcl : IsClosed {z : (H →L[ℂ] H) × (HF →L[ℂ] HF) | z.1 ∈ Cstar T} :=
      (StarAlgebra.elemental.isClosed ℂ T).preimage continuous_fst
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact hmemT f) hcl (hΓc z hz)
  have hsnd : ∀ z ∈ Γ, z.2 ∈ Cstar S := by
    intro z hz
    have hcl : IsClosed {z : (H →L[ℂ] H) × (HF →L[ℂ] HF) | z.2 ∈ Cstar S} :=
      (StarAlgebra.elemental.isClosed ℂ S).preimage continuous_snd
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact hmemS f) hcl (hΓc z hz)
  obtain ⟨π1, hπ1⟩ : ∃ π1 : Γ →⋆ₐ[ℂ] Cstar T, ∀ z : Γ, ((π1 z : Cstar T) : H →L[ℂ] H) = z.1.1 :=
    ⟨{ toFun := fun z => ⟨z.1.1, hfst z.1 z.2⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl
       map_star' := fun _ => rfl }, fun _ => rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ π2 : Γ →⋆ₐ[ℂ] Cstar S, ∀ z : Γ, ((π2 z : Cstar S) : HF →L[ℂ] HF) = z.1.2 :=
    ⟨{ toFun := fun z => ⟨z.1.2, hsnd z.1 z.2⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl
       map_star' := fun _ => rfl }, fun _ => rfl⟩
  have hinj : Function.Injective π1 := by
    refine (injective_iff_map_eq_zero π1).2 fun z hz => ?_
    have h1 : z.1.1 = 0 := by rw [← hπ1, hz]; rfl
    have h2 : z.1.2 = 0 := by
      have := hnorm z.1 z.2
      rw [h1, norm_zero] at this
      exact norm_le_zero_iff.1 this
    exact Subtype.ext (Prod.ext h1 h2)
  have hd1 : DenseRange π1 := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : H →L[ℂ] H) ∈ closure (Set.range (ev T)) := by
      rw [← coe_elemental_eq_closure]; exact y.2
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hy ε hε
    refine ⟨⟨_, hmemΓ f⟩, ?_⟩
    rw [Subtype.dist_eq, hπ1]; exact hf
  have hd2 : DenseRange π2 := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : HF →L[ℂ] HF) ∈ closure (Set.range (ev S)) := by
      rw [← coe_elemental_eq_closure]; exact y.2
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hy ε hε
    refine ⟨⟨_, hmemΓ f⟩, ?_⟩
    rw [Subtype.dist_eq, hπ2]; exact hf
  have hs1 := surjective_of_denseRange π1 hd1
  have hs2 := surjective_of_denseRange π2 hd2
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_factor π1 π2 ⟨hinj, hs1⟩
  refine ⟨φ, fun y => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hs2 y
    exact ⟨π1 z, (hφ z).trans hz⟩
  · have h1 : π1 ⟨(T, S), StarAlgebra.elemental.self_mem ℂ _⟩ =
        ⟨T, StarAlgebra.elemental.self_mem ℂ T⟩ := Subtype.ext (hπ1 _)
    have h2 : π2 ⟨(T, S), StarAlgebra.elemental.self_mem ℂ _⟩ =
        ⟨S, StarAlgebra.elemental.self_mem ℂ S⟩ := Subtype.ext (hπ2 _)
    rw [← h1, hφ, h2]

/-- The inner products with the basis vectors determine an operator on `ℂ^k`. -/
theorem ext_stdv {k : ℕ} {A B : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)}
    (hAB : ∀ a b : Fin k, ⟪A (stdv k a), stdv k b⟫_ℂ = ⟪B (stdv k a), stdv k b⟫_ℂ) : A = B := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin k) ℂ).toBasis.ext fun a => ?_)
  have e : (EuclideanSpace.basisFun (Fin k) ℂ).toBasis a = stdv k a := by
    rw [stdv_of_lt a.2]; simp
  rw [e]
  show A (stdv k a) = B (stdv k a)
  ext b
  have h1 := congrArg (starRingEnd ℂ) (hAB a b)
  rw [inner_conj_symm, inner_conj_symm, stdv_of_lt b.2, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left] at h1
  simpa using h1

/-- `C*(F_k)` is the algebra of all operators on `ℂ^k` (the statement of `Cstar_truncShift` of
`Subset/Quotients.lean`): it contains the rank-one projection `I − F_k† F_k` onto `e_{k-1}` and with it
the matrix units `(F_k†)^{k-1-i} (I − F_k† F_k) F_k^{k-1-j}`. -/
theorem Cstar_truncShift' (k : ℕ) (hk : 1 ≤ k) : Cstar (truncShift k) = ⊤ := by
  classical
  set F := truncShift k with hF
  set Q : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) := 1 - adjoint F * F with hQ
  have hFm : F ∈ Cstar F := StarAlgebra.elemental.self_mem ℂ F
  have hFa : adjoint F ∈ Cstar F := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_mem hFm
  have hQm : Q ∈ Cstar F := sub_mem (one_mem _) (mul_mem hFa hFm)
  set E : Fin k → Fin k → EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
    fun i j => adjoint F ^ (k - 1 - i) * Q * F ^ (k - 1 - j) with hE
  have hEm : ∀ i j, E i j ∈ Cstar F := fun i j =>
    mul_mem (mul_mem (pow_mem hFa _) hQm) (pow_mem hFm _)
  have hQs : ∀ a b : ℕ, ⟪Q (stdv k a), stdv k b⟫_ℂ =
      if a = b ∧ a + 1 = k then 1 else 0 := by
    intro a b
    have h1 : ⟪Q (stdv k a), stdv k b⟫_ℂ =
        ⟪stdv k a, stdv k b⟫_ℂ - ⟪F (stdv k a), F (stdv k b)⟫_ℂ := by
      rw [hQ, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [h1, hF, truncShift_stdv, truncShift_stdv, inner_stdv, inner_stdv]
    split_ifs <;> first | (exfalso; omega) | simp
  have hEs : ∀ (i j a b : Fin k), ⟪E i j (stdv k a), stdv k b⟫_ℂ =
      if a = j ∧ b = i then 1 else 0 := by
    intro i j a b
    have h1 : ⟪E i j (stdv k a), stdv k b⟫_ℂ =
        ⟪Q ((F ^ (k - 1 - j)) (stdv k a)), (F ^ (k - 1 - i)) (stdv k b)⟫_ℂ := by
      rw [hE]
      simp only [ContinuousLinearMap.mul_apply]
      have hap : adjoint F ^ (k - 1 - (i : ℕ)) = adjoint (F ^ (k - 1 - (i : ℕ))) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
      rw [hap, ContinuousLinearMap.adjoint_inner_left]
    rw [h1, hF, truncShift_pow_stdv, truncShift_pow_stdv, hQs]
    have ha := a.2
    have hb := b.2
    have hi := i.2
    have hj := j.2
    by_cases hc : a = j ∧ b = i
    · rw [if_pos hc, if_pos]
      obtain ⟨rfl, rfl⟩ := hc
      omega
    · rw [if_neg hc, if_neg]
      intro hc'
      exact hc ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  rw [eq_top_iff]
  intro A _
  have hA : A = ∑ i : Fin k, ∑ j : Fin k, ⟪stdv k i, A (stdv k j)⟫_ℂ • E i j := by
    refine ext_stdv fun a b => ?_
    rw [ContinuousLinearMap.sum_apply, sum_inner]
    simp only [ContinuousLinearMap.sum_apply, sum_inner, ContinuousLinearMap.smul_apply,
      inner_smul_left, hEs]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp
    · intro j _ hj
      rw [if_neg (fun h => hj h.1.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (fun h => hi h.2.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hA]
  exact sum_mem fun i _ => sum_mem fun j _ => (Cstar F).smul_mem (hEm i j) _

end Extension

end Subset
