/-
§8.b of `subset.tex`: Proposition 8.3 (`prop:exceptional-pairs`, pairs without a dense orbit).

* `IsIntertwined`             : `y = X x` for a closed, densely defined, injective `X` with dense range
  commuting with `A`;
* `exceptional_pairs_iff`     : the equivalence, for an operator with all non-zero vectors cyclic and
  with the description of the orbit closures of pairs of Proposition 6.6(a);
* `isMeagre_compl_densePairs` : the pairs without a dense orbit form a meagre set;
* `Tower.IsLimitOp.exceptional_pairs` : Proposition 8.3 for the limit operator of a tower with return
  levels.
-/

import Subset.Disjoint
import Subset.Cyclic

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

/-! ### Proposition 8.3: pairs without a dense orbit -/

section Pairs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `y = X x` for a closed, densely defined, injective linear operator `X` with dense range such that
`A` maps the domain of `X` into itself and `X A u = A X u` on the domain (Proposition 8.3). -/
def IsIntertwined (A : H →L[ℂ] H) (x y : H) : Prop :=
  ∃ X : H →ₗ.[ℂ] H, X.IsClosed ∧ Dense (X.domain : Set H) ∧ Function.Injective X ∧
    Dense (Set.range X) ∧ (∀ u : X.domain, ∃ h : A u ∈ X.domain, X ⟨A u, h⟩ = A (X u)) ∧
    ∃ h : x ∈ X.domain, X ⟨x, h⟩ = y

theorem aeval_X_mul_apply (A : H →L[ℂ] H) (p : ℂ[X]) (u : H) :
    aeval A (X * p) u = A (aeval A p u) := by
  rw [map_mul, aeval_X]; rfl

theorem aeval_mul_apply (A : H →L[ℂ] H) (p q : ℂ[X]) (u : H) :
    aeval A (p * q) u = aeval A p (aeval A q u) := by
  rw [map_mul]; rfl

/-- The step "if one of the two subspaces `{u : (u, 0) ∈ 𝓜}`, `{v : (0, v) ∈ 𝓜}` is not `{0}`, then
`𝓜 = H ⊕ H`" of the proof of Proposition 8.3. -/
theorem pairs_eq_top (A : H →L[ℂ] H)
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval A p x))
    (M : Submodule ℂ (H × H)) (hMc : IsClosed (M : Set (H × H)))
    (hinv : ∀ p : ℂ[X], ∀ z ∈ M, (aeval A p z.1, aeval A p z.2) ∈ M)
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : (x, y) ∈ M)
    (h : (∃ v : H, v ≠ 0 ∧ ((0 : H), v) ∈ M) ∨ (∃ u : H, u ≠ 0 ∧ (u, (0 : H)) ∈ M)) : M = ⊤ := by
  have hc2 : IsClosed {w : H | ((0 : H), w) ∈ M} :=
    hMc.preimage (continuous_const.prodMk continuous_id)
  have hc1 : IsClosed {u : H | (u, (0 : H)) ∈ M} :=
    hMc.preimage (continuous_id.prodMk continuous_const)
  have hall : (∀ w : H, ((0 : H), w) ∈ M) ∧ (∀ u : H, (u, (0 : H)) ∈ M) := by
    rcases h with ⟨v, hv, hvM⟩ | ⟨u, hu, huM⟩
    · have h2 : ∀ w : H, ((0 : H), w) ∈ M := by
        intro w
        have hsub : (Set.range fun p : ℂ[X] => aeval A p v) ⊆ {w : H | ((0 : H), w) ∈ M} := by
          rintro _ ⟨p, rfl⟩
          simpa using hinv p _ hvM
        exact hc2.closure_subset_iff.2 hsub ((hcyc v hv) w)
      refine ⟨h2, fun u => ?_⟩
      have hsub : (Set.range fun p : ℂ[X] => aeval A p x) ⊆ {u : H | (u, (0 : H)) ∈ M} := by
        rintro _ ⟨p, rfl⟩
        have := M.sub_mem (hinv p _ hxy) (h2 (aeval A p y))
        simpa using this
      exact hc1.closure_subset_iff.2 hsub ((hcyc x hx) u)
    · have h1 : ∀ w : H, (w, (0 : H)) ∈ M := by
        intro w
        have hsub : (Set.range fun p : ℂ[X] => aeval A p u) ⊆ {u : H | (u, (0 : H)) ∈ M} := by
          rintro _ ⟨p, rfl⟩
          simpa using hinv p _ huM
        exact hc1.closure_subset_iff.2 hsub ((hcyc u hu) w)
      refine ⟨fun w => ?_, h1⟩
      have hsub : (Set.range fun p : ℂ[X] => aeval A p y) ⊆ {w : H | ((0 : H), w) ∈ M} := by
        rintro _ ⟨p, rfl⟩
        have := M.sub_mem (hinv p _ hxy) (h1 (aeval A p x))
        simpa using this
      exact hc2.closure_subset_iff.2 hsub ((hcyc y hy) w)
  rw [eq_top_iff]
  rintro ⟨u, w⟩ -
  have := M.add_mem (hall.2 u) (hall.1 w)
  simpa using this

/-- **Proposition 8.3** (`prop:exceptional-pairs`), first assertion, for an operator `A` such that
every non-zero vector is cyclic and such that the closure of the orbit of a pair under `A ⊕ A` is the
closure of `{(p(A)x, p(A)y)}` (Proposition 6.6(a)): for non-zero `x, y`, the orbit of `(x, y)` is not
dense if and only if `y = X x` for an operator `X` as in `IsIntertwined`. -/
theorem exceptional_pairs_iff (A : H →L[ℂ] H)
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval A p x))
    (hclos : ∀ x y : H, closure (Set.range fun n : ℕ => ((A ^ n) x, (A ^ n) y)) =
      closure (Set.range fun p : ℂ[X] => (aeval A p x, aeval A p y)))
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    (x, y) ∉ densePairs A ↔ IsIntertwined A x y := by
  -- the closed subspace `𝓜`
  set L : ℂ[X] →ₗ[ℂ] H × H :=
    LinearMap.prod ((ContinuousLinearMap.apply ℂ H x).toLinearMap ∘ₗ (aeval A).toLinearMap)
      ((ContinuousLinearMap.apply ℂ H y).toLinearMap ∘ₗ (aeval A).toLinearMap) with hL
  have hLp : ∀ p : ℂ[X], L p = (aeval A p x, aeval A p y) := fun p => rfl
  set M : Submodule ℂ (H × H) := (LinearMap.range L).topologicalClosure with hM
  have hMc : IsClosed (M : Set (H × H)) := Submodule.isClosed_topologicalClosure _
  have hMset : (M : Set (H × H)) = closure (Set.range fun p : ℂ[X] => (aeval A p x, aeval A p y)) := by
    rw [hM, Submodule.topologicalClosure_coe]
    congr 1
  have hLM : ∀ p : ℂ[X], (aeval A p x, aeval A p y) ∈ M := fun p =>
    (LinearMap.range L).le_topologicalClosure ⟨p, hLp p⟩
  have hinv : ∀ p : ℂ[X], ∀ z ∈ M, (aeval A p z.1, aeval A p z.2) ∈ M := by
    intro p z hz
    have hcont : Continuous fun z : H × H => (aeval A p z.1, aeval A p z.2) :=
      ((aeval A p).continuous.comp continuous_fst).prodMk
        ((aeval A p).continuous.comp continuous_snd)
    have hmaps : Set.MapsTo (fun z : H × H => (aeval A p z.1, aeval A p z.2))
        (LinearMap.range L : Set (H × H)) (LinearMap.range L : Set (H × H)) := by
      rintro _ ⟨q, rfl⟩
      refine ⟨p * q, ?_⟩
      rw [hLp, hLp, aeval_mul_apply, aeval_mul_apply]
    have h := map_mem_closure hcont
      (show z ∈ closure (LinearMap.range L : Set (H × H)) from hz) hmaps
    exact h
  have hxyM : (x, y) ∈ M := by simpa using hLM 1
  have hdense_iff : (x, y) ∈ densePairs A ↔ M = ⊤ := by
    rw [densePairs, Set.mem_ofPred_eq, dense_iff_closure_eq, hclos x y, ← hMset]
    constructor
    · intro h; exact SetLike.coe_injective (by rw [h]; rfl)
    · intro h; rw [h]; rfl
  rw [hdense_iff]
  constructor
  · intro hne
    have hW : ∀ z : H × H, z ∈ M → z.1 = 0 → z.2 = 0 := by
      rintro ⟨u, v⟩ hz (hu : u = 0)
      by_contra hv
      subst hu
      exact hne (pairs_eq_top A hcyc M hMc hinv x y hx hy hxyM (Or.inl ⟨v, hv, hz⟩))
    have hU : ∀ z : H × H, z ∈ M → z.2 = 0 → z.1 = 0 := by
      rintro ⟨u, v⟩ hz (hv : v = 0)
      by_contra hu
      subst hv
      exact hne (pairs_eq_top A hcyc M hMc hinv x y hx hy hxyM (Or.inr ⟨u, hu, hz⟩))
    have hgraph : M.toLinearPMap.graph = M := Submodule.toLinearPMap_graph_eq M hW
    have hmemg : ∀ d : M.toLinearPMap.domain, ((d : H), M.toLinearPMap d) ∈ M :=
      fun d => Submodule.mem_graph_toLinearPMap hW d
    have hofM : ∀ {u v : H}, (u, v) ∈ M →
        ∃ h : u ∈ M.toLinearPMap.domain, M.toLinearPMap ⟨u, h⟩ = v := by
      intro u v huv
      rw [← hgraph, LinearPMap.mem_graph_iff] at huv
      obtain ⟨⟨d, hd⟩, h1, h2⟩ := huv
      simp only at h1 h2
      subst h1
      exact ⟨hd, h2⟩
    refine ⟨M.toLinearPMap, ?_, ?_, ?_, ?_, ?_, hofM hxyM⟩
    · rw [LinearPMap.IsClosed, hgraph]; exact hMc
    · refine (hcyc x hx).mono ?_
      rintro _ ⟨p, rfl⟩
      exact (hofM (hLM p)).1
    · intro a b hab
      have h1 := M.sub_mem (hmemg a) (hmemg b)
      rw [hab] at h1
      have h2 := hU _ h1 (by simp)
      exact Subtype.ext (sub_eq_zero.1 h2)
    · refine (hcyc y hy).mono ?_
      rintro _ ⟨p, rfl⟩
      obtain ⟨h, h'⟩ := hofM (hLM p)
      exact ⟨⟨_, h⟩, h'⟩
    · intro u
      have h1 := hinv X _ (hmemg u)
      rw [aeval_X] at h1
      exact hofM h1
  · rintro ⟨Xo, hXc, -, -, -, hcomm, hxd, hXx⟩ htop
    have hpow : ∀ n : ℕ, ∃ h : (A ^ n) x ∈ Xo.domain, Xo ⟨(A ^ n) x, h⟩ = (A ^ n) y := by
      intro n
      induction n with
      | zero => exact ⟨hxd, hXx⟩
      | succ n ih =>
        obtain ⟨h, h'⟩ := ih
        obtain ⟨h2, h2'⟩ := hcomm ⟨(A ^ n) x, h⟩
        rw [h'] at h2'
        rw [pow_succ']
        exact ⟨h2, h2'⟩
    have hpoly : ∀ p : ℂ[X], ∃ h : aeval A p x ∈ Xo.domain, Xo ⟨aeval A p x, h⟩ = aeval A p y := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨h1, h1'⟩ := hp
        obtain ⟨h2, h2'⟩ := hq
        have := Xo.map_add ⟨_, h1⟩ ⟨_, h2⟩
        rw [h1', h2'] at this
        simp only [map_add, add_apply]
        exact ⟨Xo.domain.add_mem h1 h2, this⟩
      | monomial n a =>
        obtain ⟨h1, h1'⟩ := hpow n
        have := Xo.map_smul a ⟨_, h1⟩
        rw [h1'] at this
        have e : ∀ u : H, aeval A (monomial n a) u = a • (A ^ n) u := fun u => by
          rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
          simp
        rw [e, e]
        exact ⟨Xo.domain.smul_mem a h1, this⟩
    have hsub : (M : Set (H × H)) ⊆ Xo.graph := by
      rw [hMset]
      refine (IsClosed.closure_subset_iff hXc).2 ?_
      rintro _ ⟨p, rfl⟩
      obtain ⟨h, h'⟩ := hpoly p
      exact (LinearPMap.mem_graph_iff Xo).2 ⟨⟨_, h⟩, rfl, h'⟩
    have h0y : ((0 : H), y) ∈ Xo.graph := hsub (by rw [htop]; trivial)
    exact hy (Xo.graph_fst_eq_zero_snd h0y rfl)

/-- **Proposition 8.3**, last assertion: if the pairs with a dense orbit are dense, the set of all
pairs whose orbit is not dense is meagre in `H ⊕ H`. -/
theorem isMeagre_compl_densePairs [SecondCountableTopology H] (A : H →L[ℂ] H)
    (h : Dense (densePairs A)) : IsMeagre (densePairs A)ᶜ := by
  rw [IsMeagre, compl_compl]
  exact residual_of_dense_Gδ (isGδ_densePairs A) h

end Pairs

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- **Proposition 8.3** (`prop:exceptional-pairs`) for the limit operator of a tower with return
levels, `A = T` or `A = T†`. The hypothesis `hclos` is Proposition 6.6(a) (`prop:tuples-mixing`) for
`k = 1` and the pair `(x, y)` (i.e. `r = 2, s = 0` for `A = T`, and `r = 0, s = 2` for `A = T†`),
which is proved in §6 for a standard tower. -/
theorem IsLimitOp.exceptional_pairs (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns)
    {A : H →L[ℂ] H} (hA : A = T ∨ A = adjoint T)
    (hclos : ∀ x y : H, closure (Set.range fun n : ℕ => ((A ^ n) x, (A ^ n) y)) =
      closure (Set.range fun p : ℂ[X] => (aeval A p x, aeval A p y))) :
    (∀ x y : H, x ≠ 0 → y ≠ 0 → ((x, y) ∉ densePairs A ↔ IsIntertwined A x y)) ∧
    IsMeagre (densePairs A)ᶜ := by
  haveI := secondCountable_of_embed hι
  obtain ⟨-, h1, h2, -, -⟩ := hT.universal_cyclicity hι
  have hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval A p x) := by
    rcases hA with rfl | rfl
    exacts [h1, h2]
  exact ⟨fun x y hx hy => exceptional_pairs_iff A hcyc hclos x y hx hy,
    isMeagre_compl_densePairs A (hT.weaklyMixing hι R hA).2⟩

end Tower

end Subset
