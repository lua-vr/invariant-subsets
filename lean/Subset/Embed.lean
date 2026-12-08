/-
The claim of the introduction of `subset.tex` (§1.a, marked "to be verified"): the spaces `K_n` of a
chain of isometries `V_n : K_n → K_{n+1}` embed isometrically and compatibly into `ℓ²(ℕ, 𝕜)`, with dense
union.

`Subset.exists_embed_l2` proves this for `𝕜 = ℝ` or `ℂ` and finite-dimensional `𝕜`-Hilbert spaces `K_n`,
under the hypothesis that the dimensions `dim K_n` are unbounded. (They are non-decreasing because the
`V_n` are isometries; if they are bounded, the union is finite-dimensional and not dense, so the
hypothesis is also necessary.) The proof is that of `IspMinimal.exists_embed` (`Minimal/Limit.lean`),
which is the case `𝕜 = ℂ` with strictly increasing dimensions.

The case "`K_n` complex, `H = ℓ²(ℕ, ℝ)`" is the case `𝕜 = ℝ` applied to the `K_n` regarded as real
Hilbert spaces (of dimension `2 d_n`, with the inner product `Re⟨·,·⟩`); the embeddings are then
real-linear.
-/

import Mathlib

open Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

variable {𝕜 : Type} [RCLike 𝕜]

private theorem embed_extend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (V : E →ₗᵢ[𝕜] F) (h : finrank 𝕜 E ≤ finrank 𝕜 F)
    (b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E) :
    ∃ b' : OrthonormalBasis (Fin (finrank 𝕜 F)) 𝕜 F, ∀ i, b' (Fin.castLE h i) = V (b i) := by
  classical
  let v : Fin (finrank 𝕜 F) → F := fun j =>
    if hj : j.val < finrank 𝕜 E then V (b ⟨j.val, hj⟩) else 0
  let s : Set (Fin (finrank 𝕜 F)) := {j | j.val < finrank 𝕜 E}
  have hv : Orthonormal 𝕜 (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < finrank 𝕜 E := hi
    have hj' : j.val < finrank 𝕜 E := hj
    have h1 : s.domRestrict v ⟨i, hi⟩ = V (b ⟨i.val, hi'⟩) := dite_eq_left hi'
    have h2 : s.domRestrict v ⟨j, hj⟩ = V (b ⟨j.val, hj'⟩) := dite_eq_left hj'
    rw [h1, h2, LinearIsometry.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', fun i => ?_⟩
  have hi : (Fin.castLE h i).val < finrank 𝕜 E := i.isLt
  rw [hb' _ hi]
  exact dite_eq_left hi

/-- The standard unit vectors of `ℓ²(ℕ, 𝕜)`. -/
private def embed_e (i : ℕ) : lp (fun _ : ℕ => 𝕜) 2 := lp.single 2 i (1 : 𝕜)

private theorem embed_e_orthonormal : Orthonormal 𝕜 (embed_e (𝕜 := 𝕜)) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold embed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem embed_single (i : ℕ) (a : 𝕜) :
    (lp.single 2 i a : lp (fun _ : ℕ => 𝕜) 2) = a • embed_e i := by
  unfold embed_e
  rw [← lp.single_smul, smul_eq_mul, mul_one]

private theorem embed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) 𝕜 E) :
    ∃ J : E →ₗᵢ[𝕜] lp (fun _ : ℕ => 𝕜) 2, ∀ i, J (b i) = embed_e i.val := by
  let f : E →ₗ[𝕜] lp (fun _ : ℕ => 𝕜) 2 := b.toBasis.constr 𝕜 fun i => embed_e i.val
  have hf : ∀ i, f (b.toBasis i) = embed_e i.val := fun i => b.toBasis.constr_basis 𝕜 _ i
  have h1 : Orthonormal 𝕜 b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal 𝕜 (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = embed_e ∘ Fin.val := funext hf
    rw [this]
    exact embed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩

/-- **The embedding claim of the introduction.** Let `K_n` be finite-dimensional Hilbert spaces over
`𝕜 = ℝ` or `ℂ` and `V_n : K_n → K_{n+1}` isometries, with `dim K_n` unbounded. Then there are isometries
`ι_n : K_n → ℓ²(ℕ, 𝕜)` with `ι_{n+1} ∘ V_n = ι_n` and `⋃_n ι_n K_n` dense. -/
theorem exists_embed_l2 (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace 𝕜 (K n)] [∀ n, FiniteDimensional 𝕜 (K n)]
    (V : ∀ n, K n →ₗᵢ[𝕜] K (n + 1)) (hV : ∀ N : ℕ, ∃ n, N ≤ finrank 𝕜 (K n)) :
    ∃ ι : ∀ n, K n →ₗᵢ[𝕜] lp (fun _ : ℕ => 𝕜) 2,
      (∀ n (v : K n), ι (n + 1) (V n v) = ι n v) ∧ Dense (⋃ n, Set.range (ι n)) := by
  have hle : ∀ n, finrank 𝕜 (K n) ≤ finrank 𝕜 (K (n + 1)) := fun n =>
    LinearMap.finrank_le_finrank_of_injective (f := (V n).toLinearMap) (V n).injective
  choose nxt hnxt using fun n => embed_extend (V n) (hle n)
  let b : ∀ n, OrthonormalBasis (Fin (finrank 𝕜 (K n))) 𝕜 (K n) := fun n =>
    Nat.rec (motive := fun n => OrthonormalBasis (Fin (finrank 𝕜 (K n))) 𝕜 (K n))
      (stdOrthonormalBasis 𝕜 (K 0)) nxt n
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hle n) i) = V n (b n i) := fun n i =>
    hnxt n (b n) i
  choose J hJ using fun n => embed_iso (b n)
  refine ⟨J, ?_, ?_⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v
  · rw [Metric.dense_iff]
    intro x δ hδ
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs δ hδ
    obtain ⟨n, hn⟩ := hV N
    have hmem : (∑ i ∈ Finset.range N, (lp.single 2 i (x i) : lp (fun _ : ℕ => 𝕜) 2)) ∈
        LinearMap.range (J n).toLinearMap := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i < finrank 𝕜 (K n) := (Finset.mem_range.mp hi).trans_le hn
      rw [embed_single]
      exact Submodule.smul_mem _ _ ⟨b n ⟨i, hi'⟩, hJ n ⟨i, hi'⟩⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨J n v, ?_, Set.mem_iUnion.2 ⟨n, v, rfl⟩⟩
    have hv' : J n v = _ := hv
    rw [hv', Metric.mem_ball]
    exact hN N le_rfl

end Subset
