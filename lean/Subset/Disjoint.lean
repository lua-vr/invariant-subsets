/-
§8.b of `subset.tex`: Theorem 8.2 (`thm:disjoint-powers`) for the limit operator of a tower with return
levels.

* `Tower.IsLimitOp.intRet_fwd`, `.intRet_adj` : (8.2) `eq:intermediate-returns` (from Lemma 8.1);
* `Tower.IsLimitOp.disjoint_powers_a`, `.disjoint_powers_b`, `.weaklyMixing` : Theorem 8.2;
* `Tower.IsLimitOp.not_topMixing` : neither `T` nor `T†` is topologically mixing.
The proofs for a general operator with (8.2) are in `Subset/Transitive.lean`.
-/

import Subset.Returns
import Subset.Transitive

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

/-! ### Theorem 8.2 for the limit operator of a tower with return levels -/

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- `H` is separable: the union of the finite-dimensional spaces `ι_n K_n` is dense. -/
theorem secondCountable_of_embed (hι : IsEmbed 𝔗.V ι) : SecondCountableTopology H := by
  have hsep : TopologicalSpace.IsSeparable (⋃ n, Set.range (ι n)) :=
    .iUnion fun n => by
      haveI := FiniteDimensional.proper ℂ (𝔗.K n)
      exact TopologicalSpace.isSeparable_range (ι n).continuous
  have hd : Dense (⋃ n, Set.range (ι n)) := by
    refine Metric.dense_iff.2 fun x r hr => ?_
    obtain ⟨N, hN⟩ := hι.dense x (r / 2) (by positivity)
    obtain ⟨v, hv⟩ := hN N le_rfl
    refine ⟨ι N v, ?_, Set.mem_iUnion.2 ⟨N, v, rfl⟩⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    linarith
  have h2 := hsep.closure
  rw [hd.closure_eq] at h2
  have : TopologicalSpace.SeparableSpace H := TopologicalSpace.isSeparable_univ_iff.1 h2
  exact UniformSpace.secondCountable_of_separable _

theorem neBot_fwd : NeBot (atTop ⊓ 𝓟 {n | IsFwd n}) :=
  frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 infinite_isFwd)

theorem neBot_adj : NeBot (atTop ⊓ 𝓟 {n | IsAdj n}) :=
  frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 infinite_isAdj)

/-- (8.2) from the estimates of Lemma 8.1 along a family `P` of return levels. -/
theorem intRet_aux (hι : IsEmbed 𝔗.V ι) (R : 𝔗.Returns) (P : ℕ → Prop)
    (hP : ∀ n, P n → IsRet n) (A : H →L[ℂ] H)
    (hsmall : ∀ n, P n → ∀ (u : 𝔗.K n) (j : ℕ), j ∈ R.I n →
      ‖(A ^ j) (ι n u)‖ ≤ 2 * (1 / 2) ^ n * ‖u‖)
    (hret : ∀ x, Tendsto (fun n => (A ^ 𝔗.c n) x) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 x))
    (hbdd : Tendsto (fun n => ‖A ^ 𝔗.c n‖) (atTop ⊓ 𝓟 {n | IsRet n}) (𝓝 1)) :
    IntRet A (dom ι) (atTop ⊓ 𝓟 {n | P n}) R.k id := by
  have hle : atTop ⊓ 𝓟 {n | P n} ≤ atTop ⊓ 𝓟 {n | IsRet n} :=
    inf_le_inf_left _ (principal_mono.2 hP)
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 {n | P n}, P n :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  refine ⟨?_, ?_, ?_, tendsto_id.mono_left inf_le_left⟩
  · intro u hu ε hε
    obtain ⟨N, hN⟩ := mem_dom hι hu
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * ‖u‖) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2).mul_const ‖u‖
      simpa using this
    have h2 : ∀ᶠ n : ℕ in atTop, 2 * (1 / 2 : ℝ) ^ n * ‖u‖ ≤ ε :=
      h1.eventually (eventually_le_nhds hε)
    filter_upwards [hmem, h2.filter_mono inf_le_left,
      (eventually_ge_atTop N).filter_mono inf_le_left] with n hPn h2n hNn i hi1 hi2
    obtain ⟨w, rfl⟩ := hN n hNn
    rw [LinearIsometry.norm_map] at h2n
    simp only [id] at hi2
    refine (hsmall n hPn w (i * R.k n) ⟨Nat.le_mul_of_pos_left _ hi1, ?_⟩).trans h2n
    exact Nat.mul_le_mul_right _ (by omega)
  · intro u _
    refine ((hret u).mono_left hle).congr' ?_
    filter_upwards [hmem] with n hn
    simp only [id, R.c_eq n (hP n hn)]
  · refine ⟨2, ?_⟩
    filter_upwards [(hbdd.mono_left hle).eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
      hmem] with n h1 hn
    simpa only [id, R.c_eq n (hP n hn)] using h1

/-- (8.2) `eq:intermediate-returns` for `A = T`, along the forward return levels. -/
theorem IsLimitOp.intRet_fwd (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    IntRet T (dom ι) (atTop ⊓ 𝓟 {n | IsFwd n}) R.k id :=
  intRet_aux hι R IsFwd (fun _ h => Or.inl h) T
    (fun _ hn u _ hj => (hT.returns_fwd hι R hn u hj).1) (hT.returns_limit hι R).1
    (hT.returns_limit hι R).2.2

/-- (8.2) `eq:intermediate-returns` for `A = T†`, along the adjoint return levels. -/
theorem IsLimitOp.intRet_adj (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    IntRet (adjoint T) (dom ι) (atTop ⊓ 𝓟 {n | IsAdj n}) R.k id :=
  intRet_aux hι R IsAdj (fun _ h => Or.inr h) (adjoint T)
    (fun _ hn u _ hj => (hT.returns_adj hι R hn u hj).1) (hT.returns_limit hι R).2.1
    ((hT.returns_limit hι R).2.2.congr fun n => by
      rw [← adjoint_pow, LinearIsometryEquiv.norm_map])

/-- **Theorem 8.2(a)** (`thm:disjoint-powers`): there is a dense `G_δ` set `G ⊆ H`, the same for `T`
and `T†`, such that every `x ∈ G` is disjointly hypercyclic for `A^{r_1}, …, A^{r_p}` whenever
`1 ≤ r_1 < ⋯ < r_p`, for `A = T` and for `A = T†`. -/
theorem IsLimitOp.disjoint_powers_a (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns) :
    ∃ G : Set H, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∀ A : H →L[ℂ] H, A = T ∨ A = adjoint T →
      ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
        DisjHC (fun i => A ^ r i) x := by
  classical
  haveI := secondCountable_of_embed hι
  haveI := neBot_fwd
  haveI := neBot_adj
  have h1 := hT.intRet_fwd hι R
  have h2 := hT.intRet_adj hι R
  have hd := dense_dom hι
  let S : (H →L[ℂ] H) → (Σ p : ℕ, Fin p → ℕ) → Set H := fun A σ =>
    if (∀ i, 1 ≤ σ.2 i) ∧ StrictMono σ.2 then {x | DisjHC (fun i => A ^ σ.2 i) x} else Set.univ
  have hG : ∀ A σ, IsGδ (S A σ) := by
    intro A σ
    simp only [S]
    split_ifs
    exacts [isGδ_disjHC _, IsGδ.univ]
  have hD : ∀ σ, Dense (S T σ) ∧ Dense (S (adjoint T) σ) := by
    intro σ
    simp only [S]
    split_ifs with hσ
    · exact ⟨h1.dense_disjHC hd σ.2 hσ.1 hσ.2, h2.dense_disjHC hd σ.2 hσ.1 hσ.2⟩
    · exact ⟨dense_univ, dense_univ⟩
  refine ⟨(⋂ σ, S T σ) ∩ (⋂ σ, S (adjoint T) σ),
    (IsGδ.iInter fun σ => hG T σ).inter (IsGδ.iInter fun σ => hG _ σ),
    Dense.inter_of_Gδ (IsGδ.iInter fun σ => hG T σ) (IsGδ.iInter fun σ => hG _ σ)
      (dense_iInter_of_Gδ (fun σ => hG T σ) fun σ => (hD σ).1)
      (dense_iInter_of_Gδ (fun σ => hG _ σ) fun σ => (hD σ).2), ?_⟩
  rintro x ⟨hx1, hx2⟩ A hA p r hr1 hr
  rcases hA with rfl | rfl
  · have := Set.mem_iInter.1 hx1 ⟨p, r⟩
    simp only [S] at this
    rw [if_pos ⟨hr1, hr⟩] at this
    exact this
  · have := Set.mem_iInter.1 hx2 ⟨p, r⟩
    simp only [S] at this
    rw [if_pos ⟨hr1, hr⟩] at this
    exact this

/-- **Theorem 8.2(b)** (`thm:disjoint-powers`): for `A = T` or `A = T†` and a finite or countably
infinite family `(r_i)_{i ∈ I}` of positive integers with `sup_i ‖A^{r_i}‖ < ∞`, the operator
`⨁_i A^{r_i}` on the Hilbert sum `ℓ²(I, H)` (exists and) is weakly mixing. -/
theorem IsLimitOp.disjoint_powers_b (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns)
    {A : H →L[ℂ] H} (hA : A = T ∨ A = adjoint T) {I : Type} [Countable I] (r : I → ℕ)
    (hr1 : ∀ i, 1 ≤ r i) (hbd : ∃ C : ℝ, ∀ i, ‖A ^ r i‖ ≤ C) :
    (∃ AA : lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2, ∀ x i, AA x i = (A ^ r i) (x i)) ∧
    ∀ AA : lp (fun _ : I => H) 2 →L[ℂ] lp (fun _ : I => H) 2,
      (∀ x i, AA x i = (A ^ r i) (x i)) → WeaklyMixing AA := by
  haveI := secondCountable_of_embed hι
  haveI := neBot_fwd
  haveI := neBot_adj
  refine ⟨exists_lp_sum (fun i => A ^ r i) hbd, fun AA hAA => weaklyMixing_of_dense ?_⟩
  rcases hA with rfl | rfl
  · exact (hT.intRet_fwd hι R).sum_densePairs (dense_dom hι) r hr1 AA hAA
  · exact (hT.intRet_adj hι R).sum_densePairs (dense_dom hι) r hr1 AA hAA

/-- **Theorem 8.2(b)**, "in particular": `T` and `T†` are weakly mixing; the pairs with a dense orbit
form a dense set (a `G_δ` set by `isGδ_densePairs`). -/
theorem IsLimitOp.weaklyMixing (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns)
    {A : H →L[ℂ] H} (hA : A = T ∨ A = adjoint T) :
    WeaklyMixing A ∧ Dense (densePairs A) := by
  haveI := secondCountable_of_embed hι
  haveI := neBot_fwd
  haveI := neBot_adj
  have h : Dense (densePairs A) := by
    rcases hA with rfl | rfl
    · exact (hT.intRet_fwd hι R).densePairs (dense_dom hι)
    · exact (hT.intRet_adj hι R).densePairs (dense_dom hι)
  exact ⟨weaklyMixing_of_dense h, h⟩

/-- Neither `T` nor `T†` is topologically mixing (Theorem 1.1(iii); Proposition 6.6(c)). Here it is
deduced from `‖T^{c_n}‖ → 1` along the return levels (Lemma 8.1). -/
theorem IsLimitOp.not_topMixing (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns)
    {A : H →L[ℂ] H} (hA : A = T ∨ A = adjoint T) : ¬ IsTopMixing A := by
  haveI : Nontrivial H := ⟨⟨ι 0 (𝔗.e 0), 0, fun h => by
    have := congrArg norm h
    rw [LinearIsometry.norm_map, 𝔗.norm_e_zero, norm_zero] at this
    exact one_ne_zero this⟩⟩
  have h1 := ((hT.returns_limit hι R).2.2).eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_inf_principal.1 h1)
  have hfreq : ∃ᶠ n : ℕ in atTop, ‖T ^ n‖ ≤ 2 := by
    refine frequently_atTop.2 fun N => ?_
    have hm : IsRet (9 * (max N0 N) + 5) := Or.inl (by simp [IsFwd, Nat.add_mod])
    refine ⟨𝔗.c (9 * (max N0 N) + 5), ?_, hN0 _ (by have := le_max_left N0 N; omega) hm⟩
    rw [R.c_eq _ hm]
    have hk := R.k_pos hm
    have := le_max_right N0 N
    calc N ≤ (9 * max N0 N + 5) * 1 := by omega
      _ ≤ (9 * max N0 N + 5) * R.k (9 * max N0 N + 5) := Nat.mul_le_mul_left _ hk
  rcases hA with rfl | rfl
  · exact not_topMixing_of_frequently _ 2 hfreq
  · refine not_topMixing_of_frequently _ 2 (hfreq.mono fun n hn => ?_)
    rwa [← adjoint_pow, LinearIsometryEquiv.norm_map]

end Tower

end Subset
