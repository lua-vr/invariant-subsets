/-
`subset.tex`, §7.b: the extension step of the proof of Proposition 7.4 (`prop:shiftquot`) for a general
target `C*`-algebra (needed for the homomorphism onto `C(𝕋)`), following the proof of
`exists_starAlgHom_of_norm_le'` in `Subset/CstarHom.lean`.

* `ev_map`                      : `ψ(f(x, x*)) = f(ψ x, (ψ x)*)` for a `*`-homomorphism `ψ`;
* `exists_starAlgHom_elemental` : if `‖f(y, y*)‖ ≤ ‖f(x, x*)‖` for all `f`, there is a `*`-homomorphism
  of `C*(x)` onto `C*(y)` with `x ↦ y`;
* `circleZ`, `elemental_circleZ` : the function `z` generates `C(𝕋)` (Stone–Weierstrass).
-/

import Subset.CstarHom

open Filter Topology
open scoped CStarAlgebra

noncomputable section

namespace Subset

section Gen

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem ev_map (ψ : A →⋆ₐ[ℂ] B) (x : A) (f : FreeAlgebra ℂ (Fin 2)) :
    ψ (ev x f) = ev (ψ x) f := by
  have : (ψ.toAlgHom).comp (ev x) = ev (ψ x) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i
    · simp [ev]
    · simp [ev]; exact map_star ψ x
  exact DFunLike.congr_fun this f

theorem ev_prod_gen (x : A) (y : B) (f : FreeAlgebra ℂ (Fin 2)) :
    ev ((x, y) : A × B) f = (ev x f, ev y f) := by
  have : ev ((x, y) : A × B) = (ev x).prod (ev y) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i
    · simp [ev]
    · simp [ev]
      rfl
  rw [this]; rfl

theorem ev_mem_elemental (x : A) (f : FreeAlgebra ℂ (Fin 2)) :
    ev x f ∈ StarAlgebra.elemental ℂ x := by
  have h1 : ev x f ∈ (StarAlgebra.elemental ℂ x : Set A) := by
    rw [coe_elemental_eq_closure]; exact subset_closure ⟨f, rfl⟩
  exact h1

/-- If `‖f(y, y*)‖ ≤ ‖f(x, x*)‖` for every polynomial `f` in two non-commuting variables, there is a
`*`-homomorphism of `C*(x)` onto `C*(y)` which maps `x` to `y`. -/
theorem exists_starAlgHom_elemental (x : A) (y : B)
    (h : ∀ f : FreeAlgebra ℂ (Fin 2), ‖ev y f‖ ≤ ‖ev x f‖) :
    ∃ φ : StarAlgebra.elemental ℂ x →⋆ₐ[ℂ] StarAlgebra.elemental ℂ y, Function.Surjective φ ∧
      φ ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩ = ⟨y, StarAlgebra.elemental.self_mem ℂ y⟩ := by
  classical
  set Γ : StarSubalgebra ℂ (A × B) := StarAlgebra.elemental ℂ (x, y) with hΓ
  have hΓc : ∀ z ∈ Γ, z ∈ closure (Set.range fun f => (ev x f, ev y f)) := by
    intro z hz
    have h1 : z ∈ (Γ : Set _) := hz
    rw [hΓ, coe_elemental_eq_closure] at h1
    have h2 : Set.range (ev ((x, y) : A × B)) = Set.range fun f => (ev x f, ev y f) := by
      ext w; simp only [Set.mem_range, ev_prod_gen]
    rwa [h2] at h1
  have hmemΓ : ∀ f, ((ev x f, ev y f) : A × B) ∈ Γ := by
    intro f
    have h1 := ev_mem_elemental ((x, y) : A × B) f
    rwa [ev_prod_gen] at h1
  have hnorm : ∀ z ∈ Γ, ‖z.2‖ ≤ ‖z.1‖ := by
    intro z hz
    have hcl : IsClosed {z : A × B | ‖z.2‖ ≤ ‖z.1‖} :=
      isClosed_le (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact h f) hcl (hΓc z hz)
  have hfst : ∀ z ∈ Γ, z.1 ∈ StarAlgebra.elemental ℂ x := by
    intro z hz
    have hcl : IsClosed {z : A × B | z.1 ∈ StarAlgebra.elemental ℂ x} :=
      (StarAlgebra.elemental.isClosed ℂ x).preimage continuous_fst
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact ev_mem_elemental x f) hcl (hΓc z hz)
  have hsnd : ∀ z ∈ Γ, z.2 ∈ StarAlgebra.elemental ℂ y := by
    intro z hz
    have hcl : IsClosed {z : A × B | z.2 ∈ StarAlgebra.elemental ℂ y} :=
      (StarAlgebra.elemental.isClosed ℂ y).preimage continuous_snd
    exact closure_minimal (by rintro _ ⟨f, rfl⟩; exact ev_mem_elemental y f) hcl (hΓc z hz)
  obtain ⟨π1, hπ1⟩ : ∃ π1 : Γ →⋆ₐ[ℂ] StarAlgebra.elemental ℂ x,
      ∀ z : Γ, ((π1 z : StarAlgebra.elemental ℂ x) : A) = z.1.1 :=
    ⟨{ toFun := fun z => ⟨z.1.1, hfst z.1 z.2⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl
       map_star' := fun _ => rfl }, fun _ => rfl⟩
  obtain ⟨π2, hπ2⟩ : ∃ π2 : Γ →⋆ₐ[ℂ] StarAlgebra.elemental ℂ y,
      ∀ z : Γ, ((π2 z : StarAlgebra.elemental ℂ y) : B) = z.1.2 :=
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
    intro w ε hε
    have hw : (w : A) ∈ closure (Set.range (ev x)) := by
      rw [← coe_elemental_eq_closure]; exact w.2
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hw ε hε
    refine ⟨⟨_, hmemΓ f⟩, ?_⟩
    rw [Subtype.dist_eq, hπ1]; exact hf
  have hd2 : DenseRange π2 := by
    rw [Metric.denseRange_iff]
    intro w ε hε
    have hw : (w : B) ∈ closure (Set.range (ev y)) := by
      rw [← coe_elemental_eq_closure]; exact w.2
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hw ε hε
    refine ⟨⟨_, hmemΓ f⟩, ?_⟩
    rw [Subtype.dist_eq, hπ2]; exact hf
  have hs1 := surjective_of_denseRange π1 hd1
  have hs2 := surjective_of_denseRange π2 hd2
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_factor π1 π2 ⟨hinj, hs1⟩
  refine ⟨φ, fun w => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hs2 w
    exact ⟨π1 z, (hφ z).trans hz⟩
  · have h1 : π1 ⟨(x, y), StarAlgebra.elemental.self_mem ℂ _⟩ =
        ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩ := Subtype.ext (hπ1 _)
    have h2 : π2 ⟨(x, y), StarAlgebra.elemental.self_mem ℂ _⟩ =
        ⟨y, StarAlgebra.elemental.self_mem ℂ y⟩ := Subtype.ext (hπ2 _)
    rw [← h1, hφ, h2]

end Gen

/-- The function `z` on the circle `𝕋`. -/
def circleZ : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtypeVal⟩

/-- `f(z, z̄)` at a point of the circle. -/
theorem ev_circleZ_apply (f : FreeAlgebra ℂ (Fin 2)) (w : Circle) :
    ev circleZ f w = ev (w : ℂ) f :=
  ev_map (ContinuousMap.evalStarAlgHom ℂ ℂ w) circleZ f

/-- Stone–Weierstrass: the function `z` generates `C(𝕋)`. -/
theorem elemental_circleZ : StarAlgebra.elemental ℂ circleZ = ⊤ := by
  have hsep : (StarAlgebra.adjoin ℂ ({circleZ} : Set C(Circle, ℂ))).SeparatesPoints := by
    intro a b hab
    refine ⟨fun w => circleZ w, ⟨circleZ, StarAlgebra.self_mem_adjoin_singleton ℂ circleZ, rfl⟩, ?_⟩
    exact fun h => hab (Subtype.ext h)
  exact ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep

end Subset
