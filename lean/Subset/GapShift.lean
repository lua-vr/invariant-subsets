/-
Towers with the free choices of §5.b (`sec:schedule`) of `subset.tex` exposed.

`Subset.exists_tower` does not expose the free choices listed at the end of §5.b. `exists_tower_free'`
re-runs the recursion with them (`Construction.Free`):
* upper bounds for `η_{n+1}` and for `‖T_{n+1} − D_n‖₁`, which may depend on `n`, on the blocks
  `(K_j, T_j)` at the levels `j ≤ n`, and (for the trace norm) on the sum `a_1 + ⋯ + a_{n+1}` of the rank
  bounds;
* at a conversion level, a divisor `cdiv n` of `c_n` and a lower bound `cmin n d_n` of `c_n`.
It also records summands of `D_n` which the abstract property (T1) hides (`GapShift`): at a conversion
level the truncated shift of weight `ρ_n` and length `c_n − d_n` carried by the gap of row 1 of the grid
(`Tower.HasGapShift`; used in the proof of Proposition 6.1, `prop:spectrum`), and at a separation level
the summands `F_k`, `1 ≤ k < d_n`.
-/

import Subset.ConvSplit

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- A truncated shift of weight `ρ` and length `l` which is an orthogonal summand of `D` (a reducing
subspace), orthogonal to the range of `V`: orthonormal vectors `f_0, …, f_{l-1}` with
`D f_i = ρ f_{i+1}` (`i < l − 1`), `D f_{l-1} = 0`, `D† f_i = ρ f_{i-1}` (`i > 0`), `D† f_0 = 0`. -/
def GapShift {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : K →ₗᵢ[ℂ] E) (D : E →L[ℂ] E) (ρ : ℝ) (l : ℕ) : Prop :=
  ∃ f : Fin l → E, Orthonormal ℂ f ∧ (∀ i v, ⟪V v, f i⟫_ℂ = 0) ∧
    (∀ i : Fin l, D (f i) = if h : (i : ℕ) + 1 < l then (ρ : ℂ) • f ⟨i + 1, h⟩ else 0) ∧
    (∀ i : Fin l, adjoint D (f i) =
      if h : 0 < (i : ℕ) then (ρ : ℂ) • f ⟨i - 1, by omega⟩ else 0)

/-- A summand of an orthogonal sum of truncated shifts on `Mᗮ`, where `M` is invariant under `A` and
contains the range of `V`, is a `GapShift`. -/
theorem IsTruncShifts.gapShift {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type} {len : ι → ℕ} {w : ι → ℝ}
    (h : IsTruncShifts A M len w) (hAM : ∀ x ∈ M, A x ∈ M) (V : K →ₗᵢ[ℂ] E)
    (hV : ∀ v, V v ∈ M) (i : ι) : GapShift V A (w i) (len i) := by
  classical
  obtain ⟨f, hf, hspan, hA⟩ := h
  have hfM : ∀ a, f a ∈ Mᗮ := fun a => hspan ▸ Submodule.subset_span ⟨a, rfl⟩
  have hite := orthonormal_iff_ite.1 hf
  let g : Fin (len i) → E := fun j => f ⟨i, j⟩
  have hg : ∀ j : Fin (len i), A (g j) =
      if h : (j : ℕ) + 1 < len i then ((w i : ℝ) : ℂ) • g ⟨j + 1, h⟩ else 0 :=
    fun j => hA i j
  have hgg : ∀ a b : Fin (len i), ⟪g a, g b⟫_ℂ = if a = b then 1 else 0 := fun a b => by
    change ⟪f ⟨i, a⟩, f ⟨i, b⟩⟫_ℂ = _
    rw [hite]
    congr 1
    exact propext ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => by rw [h]⟩
  refine ⟨g, orthonormal_iff_ite.2 hgg, ?_, hg, ?_⟩
  · intro j v
    exact (hfM _) (V v) (hV v)
  · intro j
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    set tg : E := if h : 0 < (j : ℕ) then
      ((w i : ℝ) : ℂ) • g ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ else 0
      with htg
    have htgM : tg ∈ Mᗮ := by
      rw [htg]
      split_ifs
      · exact Submodule.smul_mem _ _ (hfM _)
      · exact Submodule.zero_mem _
    have key : ∀ j' : Fin (len i), ⟪A (g j'), g j⟫_ℂ = ⟪g j', tg⟫_ℂ := by
      intro j'
      rw [hg, htg]
      have hj := j.2
      by_cases h1 : (j' : ℕ) + 1 < len i <;> by_cases h2 : 0 < (j : ℕ)
      · rw [dif_pos h1, dif_pos h2, inner_smul_left, inner_smul_right, hgg, hgg,
          Complex.conj_ofReal]
        congr 2
        simp only [Fin.ext_iff, eq_iff_iff]
        omega
      · rw [dif_pos h1, dif_neg h2, inner_smul_left, hgg, inner_zero_right, if_neg, mul_zero]
        simp only [Fin.ext_iff]
        omega
      · rw [dif_neg h1, dif_pos h2, inner_zero_left, inner_smul_right, hgg, if_neg, mul_zero]
        simp only [Fin.ext_iff]
        omega
      · rw [dif_neg h1, dif_neg h2, inner_zero_left, inner_zero_right]
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := M) y
    have e1 : ⟪A y1, g j⟫_ℂ = ⟪y1, tg⟫_ℂ := by
      rw [hfM _ _ (hAM y1 hy1), htgM _ hy1]
    have e2 : ⟪A y2, g j⟫_ℂ = ⟪y2, tg⟫_ℂ := by
      rw [← hspan] at hy2
      induction hy2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨i', j'⟩, rfl⟩ := hx
        by_cases hi : i' = i
        · subst hi
          exact key j'
        · have hne : ∀ (a : Fin _) (b : Fin (len i)), ⟪f ⟨i', a⟩, g b⟫_ℂ = 0 := fun a b => by
            rw [hite, if_neg]
            intro h
            exact hi (congrArg Sigma.fst h)
          rw [hA, htg]
          split_ifs
          · rw [inner_smul_left, inner_smul_right, hne, hne, mul_zero, mul_zero]
          · rw [inner_smul_left, hne, mul_zero, inner_zero_right]
          · rw [inner_zero_left, inner_smul_right, hne, mul_zero]
          · rw [inner_zero_left, inner_zero_right]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
      | smul a x _ hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]
    rw [map_add, inner_add_left, inner_add_left, e1, e2]

end Subset
