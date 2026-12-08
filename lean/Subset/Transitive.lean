/-
§8.b of `subset.tex`, the part which does not depend on the tower: the notions of weak mixing,
topological mixing and disjoint hypercyclicity, and the two halves of the proof of Theorem 8.2
(`thm:disjoint-powers`) for an arbitrary operator with the properties (8.2).

* `WeaklyMixing`, `IsTopMixing`, `DisjHC`, `densePairs` : the notions of §1.c and §8.b
  (`IsTopMixing` is literally `Subset.TopMixing` of `Subset/Tuples.lean`; the name differs only to
  avoid a clash);
* `IntRet` : the three properties (8.2) `eq:intermediate-returns` of an operator `A`, a dense subspace
  `𝒟` and integers `k_n`, `M_n` (along a filter `l`);
* `isGδ_dense_range`, `dense_dense_range` : the Baire category argument;
* `IntRet.dense_disjHC` : proof of Theorem 8.2(a);
* `IntRet.sum_densePairs`, `IntRet.densePairs`, `exists_lp_sum` : proof of Theorem 8.2(b);
* `not_topMixing_of_frequently` : the argument of Proposition 6.6(c).
-/

import Subset.Defs

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

/-! ### Definitions -/

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `A` is *weakly mixing* if `A ⊕ A` has a dense orbit (§1.c). The space `X ⊕ X` is `X × X`
(the topology does not depend on the choice of the norm of the sum). -/
def WeaklyMixing (A : X →L[ℂ] X) : Prop :=
  ∃ x y : X, Dense (Set.range fun n : ℕ => ((A ^ n) x, (A ^ n) y))

/-- `A` is *topologically mixing* if for all non-empty open `U`, `V` one has `A^n U ∩ V ≠ ∅` for all
large `n` (§1.c). -/
def IsTopMixing (A : X →L[ℂ] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ᶠ n : ℕ in atTop, ((A ^ n) '' U ∩ V).Nonempty

/-- `x` is *disjointly hypercyclic* for `B_1, …, B_p`: the sequence `(B_1^n x, …, B_p^n x)_{n ≥ 0}` is
dense in `X^p` (§8.b). -/
def DisjHC {p : ℕ} (B : Fin p → X →L[ℂ] X) (x : X) : Prop :=
  Dense (Set.range fun n : ℕ => fun i : Fin p => (B i ^ n) x)

/-- The pairs with a dense orbit under `A ⊕ A`. -/
def densePairs (A : X →L[ℂ] X) : Set (X × X) :=
  {z | Dense (Set.range fun n : ℕ => ((A ^ n) z.1, (A ^ n) z.2))}

/-- (8.2) `eq:intermediate-returns`: for every `u ∈ 𝒟`, as `n → ∞` along `l`,
`max_{1 ≤ i < M_n} ‖A^{i k_n} u‖ → 0`, `A^{M_n k_n} u → u`, and `‖A^{M_n k_n}‖` is bounded; moreover
`M_n → ∞`. -/
structure IntRet (A : X →L[ℂ] X) (𝒟 : Submodule ℂ X) (l : Filter ℕ) (k M : ℕ → ℕ) : Prop where
  small : ∀ u ∈ 𝒟, ∀ ε > 0, ∀ᶠ n in l, ∀ i, 1 ≤ i → i < M n → ‖(A ^ (i * k n)) u‖ ≤ ε
  ret : ∀ u ∈ 𝒟, Tendsto (fun n => (A ^ (M n * k n)) u) l (𝓝 u)
  bdd : ∃ C : ℝ, ∀ᶠ n in l, ‖A ^ (M n * k n)‖ ≤ C
  M_top : Tendsto M l atTop

/-- `u'` is reached from `u` along the powers `B^{k_n}`: there are `x_n → u` with `B^{k_n} x_n → u'`. -/
def Reach {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (B : Y →L[ℂ] Y) (l : Filter ℕ)
    (k : ℕ → ℕ) (u u' : Y) : Prop :=
  ∃ x : ℕ → Y, Tendsto x l (𝓝 u) ∧ Tendsto (fun n => (B ^ k n) (x n)) l (𝓝 u')

end Defs

/-! ### The Baire category argument -/

section Baire

variable {Y Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]

theorem countable_basis_ne (Z : Type*) [TopologicalSpace Z] [SecondCountableTopology Z] :
    {V | V ∈ TopologicalSpace.countableBasis Z ∧ V.Nonempty}.Countable :=
  Set.Countable.mono (s₁ := {V | V ∈ TopologicalSpace.countableBasis Z ∧ V.Nonempty})
    (fun _ hV => hV.1) (TopologicalSpace.countable_countableBasis Z)

theorem dense_range_eq (F : ℕ → Y → Z) :
    {x | Dense (Set.range fun n => F n x)} =
      ⋂ V ∈ {V | V ∈ TopologicalSpace.countableBasis Z ∧ V.Nonempty}, ⋃ n, F n ⁻¹' V := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
  rw [(TopologicalSpace.isBasis_countableBasis Z).dense_iff]
  constructor
  · intro h V hV
    obtain ⟨z, hz, n, rfl⟩ := h V hV.1 hV.2
    exact ⟨n, hz⟩
  · intro h V hV hne
    obtain ⟨n, hn⟩ := h V ⟨hV, hne⟩
    exact ⟨_, hn, n, rfl⟩

variable [TopologicalSpace Y]

/-- The set of the points `x` with `(F_n x)_n` dense is a `G_δ` set: it is the intersection of the
open sets `G_V = ⋃_n F_n⁻¹ V` over a countable base. -/
theorem isGδ_dense_range (F : ℕ → Y → Z) (hF : ∀ n, Continuous (F n)) :
    IsGδ {x | Dense (Set.range fun n => F n x)} := by
  rw [dense_range_eq]
  exact IsGδ.biInter_of_isOpen (countable_basis_ne Z) fun V hV =>
      isOpen_iUnion fun n =>
        ((TopologicalSpace.isBasis_countableBasis Z).isOpen hV.1).preimage (hF n)

/-- The Baire category argument of the proof of Theorem 8.2: if every `G_V` meets every non-empty open
set, the points `x` with `(F_n x)_n` dense form a dense set. -/
theorem dense_dense_range [BaireSpace Y] (F : ℕ → Y → Z) (hF : ∀ n, Continuous (F n))
    (h : ∀ U : Set Y, ∀ V : Set Z, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n, ∃ x ∈ U, F n x ∈ V) :
    Dense {x | Dense (Set.range fun n => F n x)} := by
  rw [dense_range_eq]
  refine dense_biInter_of_isOpen (fun V hV => isOpen_iUnion fun n =>
      ((TopologicalSpace.isBasis_countableBasis Z).isOpen hV.1).preimage (hF n))
    (countable_basis_ne Z) fun V hV => ?_
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨n, x, hxU, hxV⟩ :=
    h U V hU hUne ((TopologicalSpace.isBasis_countableBasis Z).isOpen hV.1) hV.2
  exact ⟨x, hxU, Set.mem_iUnion.2 ⟨n, hxV⟩⟩

end Baire

/-! ### Theorem 8.2 for an operator with (8.2) -/

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem isGδ_disjHC {p : ℕ} (B : Fin p → X →L[ℂ] X) [SecondCountableTopology X] :
    IsGδ {x | DisjHC B x} :=
  isGδ_dense_range (fun n x i => (B i ^ n) x)
    fun n => continuous_pi fun i => (B i ^ n).continuous

theorem isGδ_densePairs (A : X →L[ℂ] X) [SecondCountableTopology X] : IsGδ (densePairs A) :=
  isGδ_dense_range (fun n (z : X × X) => ((A ^ n) z.1, (A ^ n) z.2))
    fun n => ((A ^ n).continuous.comp continuous_fst).prodMk ((A ^ n).continuous.comp continuous_snd)

variable {A : X →L[ℂ] X} {𝒟 : Submodule ℂ X} {l : Filter ℕ} {k M : ℕ → ℕ}

theorem IntRet.tendsto_small (h : IntRet A 𝒟 l k M) {u : X} (hu : u ∈ 𝒟) (e : ℕ → ℕ)
    (he : ∀ᶠ n in l, 1 ≤ e n ∧ e n < M n) :
    Tendsto (fun n => (A ^ (e n * k n)) u) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha =>
    Eventually.of_forall fun n => lt_of_lt_of_le ha (norm_nonneg _), fun a ha => ?_⟩
  filter_upwards [h.small u hu (a / 2) (half_pos ha), he] with n h1 h2
  exact lt_of_le_of_lt (h1 _ h2.1 h2.2) (half_lt_self ha)

theorem IntRet.tendsto_ret_small (h : IntRet A 𝒟 l k M) {u : X} (hu : u ∈ 𝒟) (e : ℕ → ℕ)
    (he : ∀ᶠ n in l, 1 ≤ e n ∧ e n < M n) :
    Tendsto (fun n => (A ^ (M n * k n)) ((A ^ (e n * k n)) u)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bdd
  have h1 := (h.tendsto_small hu e he).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun n => max C 0 * ‖(A ^ (e n * k n)) u‖) l (𝓝 0) := by
    simpa using h1.const_mul (max C 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h2
  filter_upwards [hC] with n hn
  exact ((A ^ (M n * k n)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hn.trans (le_max_left _ _)) (norm_nonneg _))

theorem IntRet.eventually_lt (h : IntRet A 𝒟 l k M) (a : ℕ) : ∀ᶠ n in l, a < M n :=
  h.M_top.eventually_gt_atTop a

/-- Proof of Theorem 8.2(a): for `1 ≤ r_1 < ⋯ < r_p` the disjointly hypercyclic vectors of
`A^{r_1}, …, A^{r_p}` are dense. -/
theorem IntRet.dense_disjHC [CompleteSpace X] [SecondCountableTopology X] [l.NeBot]
    (h : IntRet A 𝒟 l k M) (h𝒟 : Dense (𝒟 : Set X)) {p : ℕ} (r : Fin p → ℕ) (hr1 : ∀ i, 1 ≤ r i)
    (hr : StrictMono r) : Dense {x | DisjHC (fun i => A ^ r i) x} := by
  refine dense_dense_range (fun n x i => ((A ^ r i) ^ n) x)
    (fun n => continuous_pi fun i => ((A ^ r i) ^ n).continuous) ?_
  intro U V hU hUne hV hVne
  obtain ⟨u0, hu0, hu0U⟩ := h𝒟.exists_mem_open hU hUne
  have hpi : Dense (Set.pi Set.univ fun _ : Fin p => (𝒟 : Set X)) :=
    dense_pi Set.univ fun _ _ => h𝒟
  obtain ⟨u, hu𝒟, huV⟩ := hpi.exists_mem_open hV hVne
  have hu : ∀ i, u i ∈ 𝒟 := fun i => hu𝒟 i (Set.mem_univ i)
  -- the vectors `w_n`
  set w : ℕ → X := fun n => u0 + ∑ i, (A ^ ((M n - r i) * k n)) (u i) with hw
  have hM : ∀ᶠ n in l, ∀ i, r i < M n := eventually_all.2 fun i => h.eventually_lt (r i)
  have hw0 : Tendsto w l (𝓝 u0) := by
    have h1 : Tendsto (fun n => ∑ i, (A ^ ((M n - r i) * k n)) (u i)) l (𝓝 (∑ _i : Fin p, (0 : X))) :=
      tendsto_finsetSum _ fun i _ => h.tendsto_small (hu i) _ (by
        filter_upwards [hM] with n hn
        have := hn i; have := hr1 i
        omega)
    simpa using tendsto_const_nhds.add h1
  have hAw : ∀ j, Tendsto (fun n => ((A ^ r j) ^ k n) (w n)) l (𝓝 (u j)) := by
    intro j
    have h0 : Tendsto (fun n => (A ^ (r j * k n)) u0) l (𝓝 0) :=
      h.tendsto_small hu0 (fun _ => r j) (by
        filter_upwards [hM] with n hn using ⟨hr1 j, hn j⟩)
    have hterm : ∀ i, Tendsto (fun n => (A ^ (r j * k n)) ((A ^ ((M n - r i) * k n)) (u i))) l
        (𝓝 (if i = j then u j else 0)) := by
      intro i
      rcases lt_trichotomy i j with hij | hij | hij
      · -- `i < j`
        rw [if_neg hij.ne]
        refine (h.tendsto_ret_small (hu i) (fun _ => r j - r i) ?_).congr' ?_
        · filter_upwards [hM] with n hn
          have := hn j; have := hr hij
          omega
        · filter_upwards [hM] with n hn
          rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← pow_add,
            ← pow_add, ← add_mul, ← add_mul]
          congr 3
          have := hn i; have := hr hij
          omega
      · -- `i = j`
        subst hij
        rw [if_pos rfl]
        refine (h.ret (u i) (hu i)).congr' ?_
        filter_upwards [hM] with n hn
        rw [← ContinuousLinearMap.mul_apply, ← pow_add, ← add_mul]
        congr 3
        have := hn i
        omega
      · -- `i > j`
        rw [if_neg hij.ne']
        refine (h.tendsto_small (hu i) (fun n => M n - r i + r j) ?_).congr' ?_
        · filter_upwards [hM] with n hn
          have := hn i; have := hr hij; have := hr1 j
          omega
        · filter_upwards [hM] with n hn
          rw [← ContinuousLinearMap.mul_apply, ← pow_add, ← add_mul]
          congr 3
          omega
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun i _ => hterm i
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)] at hsum
    have := h0.add hsum
    rw [zero_add] at this
    refine this.congr fun n => ?_
    simp only [hw, map_add, map_sum, pow_mul]
  have h1 : ∀ᶠ n in l, w n ∈ U := hw0 (hU.mem_nhds hu0U)
  have h2 : ∀ᶠ n in l, (fun j => ((A ^ r j) ^ k n) (w n)) ∈ V :=
    (tendsto_pi_nhds.2 hAw) (hV.mem_nhds huV)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨k n, w n, hn1, hn2⟩

/-- If the relation `Reach` holds on a dense set, the pairs with a dense orbit under `B ⊕ B` are
dense (Baire argument of Theorem 8.2(b), applied to `B ⊕ B`). -/
theorem dense_densePairs_of_reach {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] [SecondCountableTopology Y] {B : Y →L[ℂ] Y} [l.NeBot] {D : Set Y}
    (hD : Dense D) (h : ∀ u ∈ D, ∀ u' ∈ D, Reach B l k u u') : Dense (densePairs B) := by
  refine dense_dense_range (fun n (z : Y × Y) => ((B ^ n) z.1, (B ^ n) z.2))
    (fun n => ((B ^ n).continuous.comp continuous_fst).prodMk
      ((B ^ n).continuous.comp continuous_snd)) ?_
  intro U V hU hUne hV hVne
  obtain ⟨⟨u1, u2⟩, ⟨hu1, hu2⟩, huU⟩ := (hD.prod hD).exists_mem_open hU hUne
  obtain ⟨⟨v1, v2⟩, ⟨hv1, hv2⟩, hvV⟩ := (hD.prod hD).exists_mem_open hV hVne
  obtain ⟨x, hx1, hx2⟩ := h u1 hu1 v1 hv1
  obtain ⟨y, hy1, hy2⟩ := h u2 hu2 v2 hv2
  have h1 : ∀ᶠ n in l, (x n, y n) ∈ U := (hx1.prodMk_nhds hy1) (hU.mem_nhds huU)
  have h2 : ∀ᶠ n in l, ((B ^ k n) (x n), (B ^ k n) (y n)) ∈ V :=
    (hx2.prodMk_nhds hy2) (hV.mem_nhds hvV)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨k n, (x n, y n), hn1, hn2⟩

theorem Reach.add {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {B : Y →L[ℂ] Y}
    {u u' v v' : Y} (h1 : Reach B l k u u') (h2 : Reach B l k v v') :
    Reach B l k (u + v) (u' + v') := by
  obtain ⟨x, hx1, hx2⟩ := h1
  obtain ⟨y, hy1, hy2⟩ := h2
  refine ⟨fun n => x n + y n, hx1.add hy1, ?_⟩
  simpa only [map_add] using hx2.add hy2

theorem Reach.smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {B : Y →L[ℂ] Y}
    {u u' : Y} (a : ℂ) (h1 : Reach B l k u u') : Reach B l k (a • u) (a • u') := by
  obtain ⟨x, hx1, hx2⟩ := h1
  refine ⟨fun n => a • x n, hx1.const_smul a, ?_⟩
  simpa only [map_smul] using hx2.const_smul a

theorem Reach.zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (B : Y →L[ℂ] Y) :
    Reach B l k 0 0 :=
  ⟨fun _ => 0, tendsto_const_nhds, by simp only [map_zero]; exact tendsto_const_nhds⟩

/-- The vectors with finitely many non-zero coordinates, all in a dense set `C`, are dense in the
Hilbert sum. -/
theorem dense_span_single {I : Type} [DecidableEq I] (C : Set X) (hC : Dense C) :
    Dense (Submodule.span ℂ
      (⋃ i : I, (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) '' C) :
        Set (lp (fun _ : I => X) 2)) := by
  set D := Submodule.span ℂ
    (⋃ i : I, (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) '' C) with hD
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  have hsingle : ∀ (i : I) (v : X),
      (lp.single 2 i v : lp (fun _ : I => X) 2) ∈ D.topologicalClosure := by
    intro i v
    have hcont : Continuous (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) :=
      (lp.singleContinuousLinearMap ℂ (fun _ : I => X) 2 i).continuous
    have h2 := image_closure_subset_closure_image hcont ⟨v, hC v, rfl⟩
    refine closure_mono ?_ h2
    rintro _ ⟨c, hc, rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, c, hc, rfl⟩)
  intro f _
  have hs := lp.hasSum_single (p := 2) (by norm_num) f
  exact D.isClosed_topologicalClosure.mem_of_tendsto hs
    (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => hsingle i (f i))

/-- The Hilbert sum of countably many copies of a separable space is separable. -/
theorem secondCountable_lp {I : Type} [Countable I] [SecondCountableTopology X] :
    SecondCountableTopology (lp (fun _ : I => X) 2) := by
  classical
  have h1 : TopologicalSpace.IsSeparable
      (⋃ i : I, (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) '' Set.univ) :=
    .iUnion fun i => by
      rw [Set.image_univ]
      exact TopologicalSpace.isSeparable_range
        (lp.singleContinuousLinearMap ℂ (fun _ : I => X) 2 i).continuous
  have h2 := (h1.span (R := ℂ)).closure
  have h3 := dense_span_single (I := I) (Set.univ : Set X) dense_univ
  rw [h3.closure_eq] at h2
  have : TopologicalSpace.SeparableSpace (lp (fun _ : I => X) 2) :=
    TopologicalSpace.isSeparable_univ_iff.1 h2
  exact UniformSpace.secondCountable_of_separable _

theorem weaklyMixing_of_dense {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {B : Y →L[ℂ] Y} (h : Dense (densePairs B)) : WeaklyMixing B := by
  obtain ⟨⟨x, y⟩, hz⟩ := h.nonempty
  exact ⟨x, y, hz⟩

/-- Proof of Theorem 8.2(b): let `(r_i)_{i ∈ I}` be a countable family of positive integers and `𝐀` the
operator `⨁_i A^{r_i}` on the Hilbert sum `ℓ²(I, X)`. Then the pairs with a dense orbit under `𝐀 ⊕ 𝐀`
are dense. -/
theorem IntRet.sum_densePairs [CompleteSpace X] [SecondCountableTopology X] [l.NeBot]
    (h : IntRet A 𝒟 l k M) (h𝒟 : Dense (𝒟 : Set X)) {I : Type} [Countable I] (r : I → ℕ)
    (hr1 : ∀ i, 1 ≤ r i)
    (AA : lp (fun _ : I => X) 2 →L[ℂ] lp (fun _ : I => X) 2)
    (hAA : ∀ x i, AA x i = (A ^ r i) (x i)) : Dense (densePairs AA) := by
  classical
  haveI : SecondCountableTopology (lp (fun _ : I => X) 2) := secondCountable_lp
  have hAs : ∀ (i : I) (v : X), AA (lp.single 2 i v) = lp.single 2 i ((A ^ r i) v) := by
    intro i v
    refine lp.ext (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      rw [hAA, lp.single_apply_self, lp.single_apply_self]
    · rw [hAA, lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hj, map_zero]
  have hAp : ∀ (n : ℕ) (i : I) (v : X),
      (AA ^ n) (lp.single 2 i v) = lp.single 2 i ((A ^ (r i * n)) v) := by
    intro n
    induction n with
    | zero => intro i v; simp
    | succ n ih =>
      intro i v
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hAs, ← ContinuousLinearMap.mul_apply,
        ← pow_add]
      congr 3
      ring
  have hcont : ∀ i : I, Continuous (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) :=
    fun i => (lp.singleContinuousLinearMap ℂ (fun _ : I => X) 2 i).continuous
  have hM : ∀ i, ∀ᶠ n in l, r i < M n := fun i => h.eventually_lt (r i)
  set D := Submodule.span ℂ
    (⋃ i : I, (fun v : X => (lp.single 2 i v : lp (fun _ : I => X) 2)) '' (𝒟 : Set X)) with hD
  have key1 : ∀ u ∈ D, Reach AA l k u 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨fun _ => lp.single 2 i v, tendsto_const_nhds, ?_⟩
      have h1 := h.tendsto_small hv (fun _ => r i) (by
        filter_upwards [hM i] with n hn using ⟨hr1 i, hn⟩)
      have h2 := ((hcont i).tendsto 0).comp h1
      rw [lp.single_zero] at h2
      exact h2.congr fun n => (hAp (k n) i v).symm
    | zero => exact Reach.zero AA
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul a x _ hx => simpa using hx.smul a
  have key2 : ∀ u ∈ D, Reach AA l k 0 u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨fun n => lp.single 2 i ((A ^ ((M n - r i) * k n)) v), ?_, ?_⟩
      · have h1 := h.tendsto_small hv (fun n => M n - r i) (by
          filter_upwards [hM i] with n hn
          have := hr1 i
          omega)
        have h2 := ((hcont i).tendsto 0).comp h1
        rwa [lp.single_zero] at h2
      · have h2 := ((hcont i).tendsto v).comp (h.ret v hv)
        refine h2.congr' ?_
        filter_upwards [hM i] with n hn
        simp only [Function.comp_apply]
        rw [hAp, ← ContinuousLinearMap.mul_apply, ← pow_add, ← add_mul]
        congr 4
        omega
    | zero => exact Reach.zero AA
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul a x _ hx => simpa using hx.smul a
  refine dense_densePairs_of_reach (l := l) (k := k) (dense_span_single (𝒟 : Set X) h𝒟)
    fun u hu u' hu' => ?_
  simpa using (key1 u hu).add (key2 u' hu')

/-- The operator `⨁_i A_i` on `ℓ²(I, X)` exists if `sup_i ‖A_i‖ < ∞`. -/
theorem exists_lp_sum {I : Type} (B : I → X →L[ℂ] X) (hB : ∃ C : ℝ, ∀ i, ‖B i‖ ≤ C) :
    ∃ AA : lp (fun _ : I => X) 2 →L[ℂ] lp (fun _ : I => X) 2, ∀ x i, AA x i = B i (x i) := by
  obtain ⟨C, hC⟩ := hB
  set C' := max C 0 with hC'def
  have hC' : ∀ i, ‖B i‖ ≤ C' := fun i => (hC i).trans (le_max_left _ _)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hbound : ∀ (f : lp (fun _ : I => X) 2) (s : Finset I),
      ∑ i ∈ s, ‖B i (f i)‖ ^ (2 : ENNReal).toReal ≤ (C' * ‖f‖) ^ (2 : ENNReal).toReal := by
    intro f s
    calc ∑ i ∈ s, ‖B i (f i)‖ ^ (2 : ENNReal).toReal
        ≤ ∑ i ∈ s, C' ^ (2 : ENNReal).toReal * ‖f i‖ ^ (2 : ENNReal).toReal :=
          Finset.sum_le_sum fun i _ => by
            rw [← Real.mul_rpow hC'0 (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (((B i).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hC' i) (norm_nonneg _))) hp.le
      _ = C' ^ (2 : ENNReal).toReal * ∑ i ∈ s, ‖f i‖ ^ (2 : ENNReal).toReal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C' ^ (2 : ENNReal).toReal * ‖f‖ ^ (2 : ENNReal).toReal :=
          mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp f s) (Real.rpow_nonneg hC'0 _)
      _ = (C' * ‖f‖) ^ (2 : ENNReal).toReal := (Real.mul_rpow hC'0 (norm_nonneg _)).symm
  have hmem : ∀ f : lp (fun _ : I => X) 2, Memℓp (fun i => B i (f i)) 2 :=
    fun f => memℓp_gen' (hbound f)
  let L : lp (fun _ : I => X) 2 →ₗ[ℂ] lp (fun _ : I => X) 2 :=
    { toFun := fun f => ⟨fun i => B i (f i), hmem f⟩
      map_add' := fun f g => lp.ext (funext fun i => by simp <;> rfl)
      map_smul' := fun c f => lp.ext (funext fun i => by simp <;> rfl) }
  exact ⟨L.mkContinuous C' fun f =>
    lp.norm_le_of_forall_sum_le hp (mul_nonneg hC'0 (norm_nonneg _)) (hbound f), fun x i => rfl⟩

/-- `A` itself: the pairs with a dense orbit under `A ⊕ A` are dense. -/
theorem IntRet.densePairs [CompleteSpace X] [SecondCountableTopology X] [l.NeBot]
    (h : IntRet A 𝒟 l k M) (h𝒟 : Dense (𝒟 : Set X)) : Dense (densePairs A) := by
  refine dense_densePairs_of_reach (l := l) (k := k) h𝒟 fun u hu u' hu' => ?_
  have hM : ∀ᶠ n in l, 1 < M n := h.eventually_lt 1
  refine ⟨fun n => u + (A ^ ((M n - 1) * k n)) u', ?_, ?_⟩
  · have h1 := h.tendsto_small hu' (fun n => M n - 1) (by
      filter_upwards [hM] with n hn; omega)
    simpa using tendsto_const_nhds.add h1
  · have h1 := h.tendsto_small hu (fun _ => 1) (by filter_upwards [hM] with n hn using ⟨le_rfl, hn⟩)
    have h2 := h1.add (h.ret u' hu')
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hM] with n hn
    rw [map_add, ← ContinuousLinearMap.mul_apply, ← pow_add, one_mul]
    congr 3
    have : M n = (M n - 1) + 1 := by omega
    nth_rw 1 [this]
    ring

/-- An operator with `‖A^n‖ ≤ C` for infinitely many `n` is not topologically mixing
(proof of Proposition 6.6(c)). -/
theorem not_topMixing_of_frequently [Nontrivial X] (A : X →L[ℂ] X) (C : ℝ)
    (h : ∃ᶠ n : ℕ in atTop, ‖A ^ n‖ ≤ C) : ¬ IsTopMixing A := by
  intro hmix
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  set C' := max C 0 with hC'
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set y : X := (((C' + 2) / ‖x‖ : ℝ) : ℂ) • x with hy
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hyn : ‖y‖ = C' + 2 := by
    rw [hy, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx0.ne']
  have h1 := hmix (Metric.ball 0 1) (Metric.ball y 1) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self one_pos⟩ Metric.isOpen_ball ⟨y, Metric.mem_ball_self one_pos⟩
  obtain ⟨n, hn, ⟨_, ⟨u, hu, rfl⟩, hv⟩⟩ := (h.and_eventually h1).exists
  rw [Metric.mem_ball, dist_zero_right] at hu
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have h2 := (A ^ n).le_opNorm u
  have h3 := norm_sub_norm_le y ((A ^ n) u)
  rw [norm_sub_rev] at h3
  have h4 : ‖A ^ n‖ * ‖u‖ ≤ C' * 1 :=
    mul_le_mul (hn.trans (le_max_left _ _)) hu.le (norm_nonneg _) hC'0
  linarith

end Generic

end Subset
