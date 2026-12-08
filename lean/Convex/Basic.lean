/-
Definitions (§1.a, §1.b) and §2 "Invariant convex sets and half-spaces" of
Badea, Calderaro, Noor, Viana Reis, "Invariant convex sets of operators without invariant subspaces"
(`convex-ISP-05.tex`).

The namespace is `ConvexISP` (a namespace `Convex` would clash with Mathlib's predicate `Convex` and
its lemmas `Convex.closure`, ...).

Conventions. `X` is a normed space over `𝕜` with `RCLike 𝕜` (`𝕜 = ℝ` or `ℂ`), and it carries a
compatible real structure (`[NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]`), since convexity always refers
to real convex combinations. Real parts are `RCLike.re`, which is the identity for `𝕜 = ℝ`.
-/
import Convex.Complexification

open Set Filter Topology
open scoped ComplexConjugate NNReal ENNReal Pointwise

noncomputable section

namespace ConvexISP

section Defs

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `F` is invariant under `S`: `S(F) ⊂ F` (§1.a). -/
def IsInvariant (S : X → X) (F : Set X) : Prop := S '' F ⊆ F

/-- A non-void closed invariant set which is different from `{0}` and from the whole space (§1.a). -/
def IsNontrivialClosedInvariant (S : X → X) (F : Set X) : Prop :=
  F.Nonempty ∧ IsClosed F ∧ IsInvariant S F ∧ F ≠ {0} ∧ F ≠ univ

/-- The orbit `𝒪_S(x) = {Sⁿ x : n ≥ 0}` (§1.a). -/
def orbit (S : X →L[𝕜] X) (x : X) : Set X := range fun n : ℕ => (S ^ n) x

/-- `Lat(S)`: the lattice of (closed) invariant subspaces of `S` (§1.b). -/
def Lat (S : X →L[𝕜] X) : Set (Submodule 𝕜 X) := {M | IsClosed (M : Set X) ∧ IsInvariant S M}

/-- `S ∈ Ltriv(X)`: `Lat(S) = {{0}, X}` (§1.b). -/
def Ltriv (S : X →L[𝕜] X) : Prop := Lat S = {⊥, ⊤}

/-- `x` is cyclic for `S`: the closed linear span of the orbit is `X` (§1.a). -/
def IsCyclic (S : X →L[𝕜] X) (x : X) : Prop := (Submodule.span 𝕜 (orbit S x)).topologicalClosure = ⊤

variable [NormedSpace ℝ X]

/-- `S ∈ Ctriv(X)`: `S` has no non-trivial closed invariant convex set (§1.b). Convexity is real. -/
def Ctriv (S : X →L[𝕜] X) : Prop := ¬∃ C : Set X, Convex ℝ C ∧ IsNontrivialClosedInvariant S C

/-- `x` is convex-cyclic for `S`: the convex hull of its orbit is dense (§1.a). -/
def IsConvexCyclic (S : X →L[𝕜] X) (x : X) : Prop := Dense (convexHull ℝ (orbit S x))

omit [NormedSpace ℝ X] in
/-- `S` is quasinilpotent: `‖Sⁿ‖^{1/n} → 0` (§1.b; the paper defines it by `r(S) = 0` and gives this
as the equivalent form. It makes sense verbatim on real and complex spaces). -/
def Quasinilpotent (S : X →L[𝕜] X) : Prop :=
  Tendsto (fun n : ℕ => ‖S ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)

omit [NormedSpace ℝ X] in
/-- The spectral radius, in the form `r(S) = limsup ‖Sⁿ‖^{1/n}` (Gelfand's formula), which makes
sense verbatim over `ℝ` and `ℂ`. See `gelfandRadius_eq_spectralRadius` (complex spaces) and
`gelfandRadius_eq_spectralRadius_complexify` (real spaces, via the complexification), and
`quasinilpotent_iff_spectralRadius`, `quasinilpotent_iff_spectralRadius_complexify`. -/
def gelfandRadius (S : X →L[𝕜] X) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ENNReal.ofReal (‖S ^ n‖ ^ (1 / (n : ℝ)))) atTop

end Defs

/-- `Ẽ = {z̄ : z ∈ E}` (§1.b). -/
def tilde (E : Set ℂ) : Set ℂ := {w | ∃ z ∈ E, w = conj z}

/-- `E⁻¹ = {1/z : z ∈ E}` (§1.b; the paper requires `0 ∉ E`). -/
def invSet (E : Set ℂ) : Set ℂ := {w | ∃ z ∈ E, w = 1 / z}

/-- The open unit disc `𝔻`. -/
abbrev 𝔻 : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The closed unit disc. -/
abbrev 𝔻bar : Set ℂ := Metric.closedBall (0 : ℂ) 1

/-- The spectrum of an operator on a real Banach space: by the paper's convention (§1.b) it is the
spectrum of the complexification. -/
def σℝ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →L[ℝ] X) : Set ℂ :=
  spectrum ℂ (Cx.complexify X A)

/-- The Banach space adjoint `S* ∈ ℬ(X*)`, `⟨u, S* x*⟩ = ⟨S u, x*⟩` (§1.b). -/
def adj {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.precomp 𝕜 S

/-! ## §2. Invariant convex sets and half-spaces -/

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]

/-- Condition (ii) of Lemma 2.1: every non-zero vector is convex-cyclic. -/
def CondII (S : X →L[𝕜] X) : Prop := ∀ x : X, x ≠ 0 → Dense (convexHull ℝ (orbit S x))

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Condition (iii) of Lemma 2.1: for all non-zero `x ∈ X` and `x* ∈ X*`,
`sup_{n ≥ 0} Re ⟨Sⁿ x, x*⟩ = +∞`. -/
def CondIII (S : X →L[𝕜] X) : Prop :=
  ∀ x : X, x ≠ 0 → ∀ f : StrongDual 𝕜 X, f ≠ 0 →
    ⨆ n : ℕ, ((RCLike.re (f ((S ^ n) x)) : ℝ) : EReal) = ⊤

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- `sup_n Re ⟨Sⁿ x, x*⟩ = +∞` means: unbounded above. -/
lemma condIII_iff (S : X →L[𝕜] X) :
    CondIII S ↔ ∀ x : X, x ≠ 0 → ∀ f : StrongDual 𝕜 X, f ≠ 0 →
      ∀ c : ℝ, ∃ n : ℕ, c < RCLike.re (f ((S ^ n) x)) := by
  unfold CondIII
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun f =>
    forall_congr' fun _ => ?_
  rw [iSup_eq_top]
  constructor
  · intro h c
    obtain ⟨n, hn⟩ := h c (EReal.coe_lt_top c)
    exact ⟨n, EReal.coe_lt_coe_iff.1 hn⟩
  · intro h b hb
    induction b with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | coe c => obtain ⟨n, hn⟩ := h c; exact ⟨n, EReal.coe_lt_coe_iff.2 hn⟩
    | top => exact absurd hb (lt_irrefl _)

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
lemma orbit_invariant (S : X →L[𝕜] X) (x : X) : IsInvariant S (orbit S x) := by
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, by simp [pow_succ']⟩

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
lemma self_mem_orbit (S : X →L[𝕜] X) (x : X) : x ∈ orbit S x := ⟨0, by simp⟩

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
lemma pow_mem_of_invariant {S : X →L[𝕜] X} {C : Set X} (hC : IsInvariant S C) {x : X}
    (hx : x ∈ C) (n : ℕ) : (S ^ n) x ∈ C := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ']; exact hC ⟨_, ih, rfl⟩

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
lemma orbit_subset_of_invariant {S : X →L[𝕜] X} {C : Set X} (hC : IsInvariant S C) {x : X}
    (hx : x ∈ C) : orbit S x ⊆ C := by
  rintro _ ⟨n, rfl⟩; exact pow_mem_of_invariant hC hx n

omit [CompleteSpace X] in
/-- The closed convex hull of an orbit is invariant (proof of Lemma 2.1, (i) ⇒ (ii)). -/
lemma closure_convexHull_orbit_invariant (S : X →L[𝕜] X) (x : X) :
    IsInvariant S (closure (convexHull ℝ (orbit S x))) := by
  have h1 : S '' convexHull ℝ (orbit S x) ⊆ convexHull ℝ (orbit S x) := by
    have := ((S : X →L[𝕜] X).restrictScalars ℝ : X →ₗ[ℝ] X).image_convexHull (orbit S x)
    have h2 : (⇑((S : X →L[𝕜] X).restrictScalars ℝ : X →ₗ[ℝ] X)) = ⇑S := rfl
    rw [h2] at this
    rw [this]
    exact convexHull_mono (orbit_invariant S x)
  exact (image_closure_subset_closure_image S.continuous).trans (closure_mono h1)

omit [CompleteSpace X] in
/-- Lemma 2.1 (`lem:convex-basic`), (i) ⇒ (ii). -/
theorem convex_basic_i_ii (S : X →L[𝕜] X) (h : Ctriv S) : CondII S := by
  intro x hx
  by_contra hd
  apply h
  refine ⟨closure (convexHull ℝ (orbit S x)), (convex_convexHull ℝ _).closure, ?_, isClosed_closure,
    closure_convexHull_orbit_invariant S x, ?_, ?_⟩
  · exact ⟨x, subset_closure (subset_convexHull ℝ _ (self_mem_orbit S x))⟩
  · intro h0
    have : x ∈ ({0} : Set X) := h0 ▸ subset_closure (subset_convexHull ℝ _ (self_mem_orbit S x))
    exact hx this
  · intro hu
    exact hd (dense_iff_closure_eq.2 hu)

omit [CompleteSpace X] in
/-- Lemma 2.1 (`lem:convex-basic`), (ii) ⇒ (iii). -/
theorem convex_basic_ii_iii (S : X →L[𝕜] X) (h : CondII S) : CondIII S := by
  rw [condIII_iff]
  intro x hx f hf c
  by_contra hc
  push Not at hc
  -- `Re x* ≤ c` on the closure of the convex hull of the orbit
  let fr : X →L[ℝ] ℝ := RCLike.reCLM.comp (f.restrictScalars ℝ)
  have hfr : ∀ y, fr y = RCLike.re (f y) := fun y => rfl
  have hsub : closure (convexHull ℝ (orbit S x)) ⊆ {y | fr y ≤ c} := by
    apply closure_minimal _ (isClosed_le fr.continuous continuous_const)
    apply convexHull_min _ (convex_halfSpace_le fr.isLinear c)
    rintro _ ⟨n, rfl⟩
    exact hc n
  rw [(h x hx).closure_eq] at hsub
  -- but `x* ≠ 0`
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hf (ContinuousLinearMap.ext h0)
  have hpos : 0 < ‖f y‖ ^ 2 := by positivity
  have key : ∀ t : ℝ, t * ‖f y‖ ^ 2 ≤ c := by
    intro t
    have := hsub (mem_univ (((t : 𝕜) * (starRingEnd 𝕜) (f y)) • y))
    simp only [mem_ofPred_eq, hfr, map_smul, smul_eq_mul] at this
    rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re] at this
    exact this
  have := key ((c + 1) / ‖f y‖ ^ 2)
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

omit [CompleteSpace X] in
/-- Lemma 2.1 (`lem:convex-basic`), (iii) ⇒ (i). -/
theorem convex_basic_iii_i (S : X →L[𝕜] X) (h : CondIII S) : Ctriv S := by
  rw [condIII_iff] at h
  rintro ⟨C, hconv, ⟨x₀, hx₀⟩, hclosed, hinv, hne0, hneuniv⟩
  -- pick `x ∈ C ∖ {0}`
  obtain ⟨x, hxC, hx⟩ : ∃ x ∈ C, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne0
    ext y
    constructor
    · intro hy; exact hall y hy
    · rintro rfl; exact hall x₀ hx₀ ▸ hx₀
  obtain ⟨y, hy⟩ : ∃ y, y ∉ C := by
    by_contra hall
    push Not at hall
    exact hneuniv (eq_univ_of_forall hall)
  obtain ⟨f, u, hfu, huy⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv hclosed hy
  have hf : f ≠ 0 := by
    rintro rfl
    have := hfu x hxC
    simp only [zero_apply, map_zero] at this huy
    linarith
  obtain ⟨n, hn⟩ := h x hx f hf u
  exact absurd (hfu _ (pow_mem_of_invariant hinv hxC n)) (not_lt.2 hn.le)

omit [CompleteSpace X] in
/-- Lemma 2.1 (`lem:convex-basic`): (i) ⇔ (ii) ⇔ (iii). -/
theorem convex_basic (S : X →L[𝕜] X) : List.TFAE [Ctriv S, CondII S, CondIII S] := by
  tfae_have 1 → 2 := convex_basic_i_ii S
  tfae_have 2 → 3 := convex_basic_ii_iii S
  tfae_have 3 → 1 := convex_basic_iii_i S
  tfae_finish

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (a), first part: `S ∈ Ltriv(X)`. (`dim X ≥ 2` is not used.) -/
theorem necessary_a (S : X →L[𝕜] X) (hS : Ctriv S) : Ltriv S := by
  unfold Ltriv
  ext M
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hcl, hinv⟩
    by_contra hM
    push Not at hM
    apply hS
    refine ⟨M, ?_, ⟨0, M.zero_mem⟩, hcl, hinv, ?_, ?_⟩
    · intro a ha b hb s t _ _ _
      exact M.add_mem (M.smul_of_tower_mem s ha) (M.smul_of_tower_mem t hb)
    · intro h0; exact hM.1 (SetLike.coe_injective (by simpa using h0))
    · intro h1; exact hM.2 (SetLike.coe_injective (by simpa using h1))
  · rintro (rfl | rfl)
    · refine ⟨by simp, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      simp only [Submodule.bot_coe, mem_singleton_iff] at hy ⊢
      rw [hy, map_zero]
    · exact ⟨by simp, fun _ _ => trivial⟩

omit [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (a), "in particular": `S` has no eigenvalues (`dim X ≥ 2`). -/
theorem necessary_a_eigen (hdim : 2 ≤ Module.rank 𝕜 X) (S : X →L[𝕜] X) (hS : Ctriv S) (μ : 𝕜) :
    ¬Module.End.HasEigenvalue (S : X →ₗ[𝕜] X) μ := by
  intro hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hSv : S v = μ • v := hv.apply_eq_smul
  have hmem : (𝕜 ∙ v) ∈ Lat S := by
    refine ⟨Submodule.isClosed_of_finiteDimensional _, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [SetLike.mem_coe, map_smul, hSv]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  rw [necessary_a S hS] at hmem
  rcases hmem with h | h
  · exact hv.2 ((Submodule.span_singleton_eq_bot).1 h)
  · have h1 : Module.rank 𝕜 (𝕜 ∙ v) ≤ 1 := rank_span_le (R := 𝕜) ({v} : Set X) |>.trans (by simp)
    rw [h, rank_top] at h1
    have : (2 : Cardinal) ≤ 1 := hdim.trans h1
    exact absurd this (by norm_num)

omit [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (b), first part: every non-zero orbit of `S` is unbounded.
(`dim X ≥ 2` is not used.) -/
theorem necessary_b (S : X →L[𝕜] X) (hS : Ctriv S) (x : X) (hx : x ≠ 0) :
    ¬Bornology.IsBounded (orbit S x) := by
  intro hb
  have hd := convex_basic_i_ii S hS x hx
  have hb' : Bornology.IsBounded (closure (convexHull ℝ (orbit S x))) :=
    (isBounded_convexHull.2 hb).closure
  rw [hd.closure_eq] at hb'
  have : Nontrivial X := ⟨⟨x, 0, hx⟩⟩
  exact NormedSpace.unbounded_univ 𝕜 X hb'

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
/-- If `r(S) < 1`, all orbits are bounded (proof of Lemma 2.2 (b)). -/
lemma orbit_bounded_of_gelfandRadius_lt_one (S : X →L[𝕜] X) (h : gelfandRadius S < 1) (x : X) :
    Bornology.IsBounded (orbit S x) := by
  have hev := Filter.eventually_lt_of_limsup_lt h
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 1)).exists_forall_of_atTop
  have hle : ∀ n ≥ N, ‖S ^ n‖ ≤ 1 := by
    intro n hn
    obtain ⟨h1, h2⟩ := hN n hn
    have h3 : ‖S ^ n‖ ^ (1 / (n : ℝ)) < 1 := by
      have := (ENNReal.ofReal_lt_one).1 h1
      exact this
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) ≤ ‖S ^ n‖ ^ (1 / (n : ℝ)) :=
      Real.one_le_rpow hgt.le (by positivity)
    linarith
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖x‖ + ∑ n ∈ Finset.range N, ‖(S ^ n) x‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsum : 0 ≤ ∑ n ∈ Finset.range N, ‖(S ^ n) x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hn : n < N
  · have := Finset.single_le_sum (f := fun n => ‖(S ^ n) x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 hn)
    linarith [norm_nonneg x]
  · have := (S ^ n).le_opNorm x
    have h1 := hle n (not_lt.1 hn)
    have : ‖(S ^ n) x‖ ≤ ‖x‖ := this.trans (by nlinarith [norm_nonneg x])
    linarith

omit [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (b), "in particular": `r(S) ≥ 1`. (Only `X ≠ {0}` is used; the
statement is false for `X = {0}`.) -/
theorem necessary_b_radius [Nontrivial X] (S : X →L[𝕜] X) (hS : Ctriv S) :
    1 ≤ gelfandRadius S := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact necessary_b S hS x hx (orbit_bounded_of_gelfandRadius_lt_one S h x)

omit [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (c): `V S V⁻¹ ∈ Ctriv(X)` for every invertible operator `V`.
(`dim X ≥ 2` is not used.) -/
theorem necessary_c (S : X →L[𝕜] X) (hS : Ctriv S) (V : X ≃L[𝕜] X) :
    Ctriv ((V : X →L[𝕜] X) * S * (V.symm : X →L[𝕜] X)) := by
  rintro ⟨C, hconv, ⟨c, hc⟩, hclosed, hinv, hne0, hneuniv⟩
  apply hS
  refine ⟨V ⁻¹' C, ?_, ⟨V.symm c, by simpa using hc⟩, hclosed.preimage V.continuous, ?_, ?_, ?_⟩
  · exact hconv.linear_preimage (((V : X →L[𝕜] X).restrictScalars ℝ : X →ₗ[ℝ] X))
  · rintro _ ⟨y, hy, rfl⟩
    have := hinv ⟨V y, hy, rfl⟩
    simpa using this
  · intro h0
    apply hne0
    ext y
    have : V.symm y ∈ V ⁻¹' C ↔ V.symm y ∈ ({0} : Set X) := by rw [h0]
    simpa using this
  · intro h1
    apply hneuniv
    ext y
    have : V.symm y ∈ V ⁻¹' C ↔ V.symm y ∈ (univ : Set X) := by rw [h1]
    simpa using this

omit [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] in
lemma adj_pow_apply (S : X →L[𝕜] X) (n : ℕ) (f : StrongDual 𝕜 X) (x : X) :
    ((adj S ^ n) f) x = f ((S ^ n) x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    rfl

omit [CompleteSpace X] in
/-- Lemma 2.2 (`lem:necessary`) (d): if `X` is reflexive, then `S* ∈ Ctriv(X*)`.
(`dim X ≥ 2` is not used.) -/
theorem necessary_d (S : X →L[𝕜] X) (hS : Ctriv S)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    Ctriv (adj S) := by
  have h3 := (condIII_iff S).1 (convex_basic_ii_iii S (convex_basic_i_ii S hS))
  apply convex_basic_iii_i
  rw [condIII_iff]
  intro g hg Φ hΦ c
  obtain ⟨x, rfl⟩ := hrefl Φ
  have hx : x ≠ 0 := by rintro rfl; exact hΦ (map_zero _)
  obtain ⟨n, hn⟩ := h3 x hx g hg c
  refine ⟨n, ?_⟩
  rw [NormedSpace.dual_def, adj_pow_apply]
  exact hn

end Basic

section Hilbert

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- Lemma 2.2 (`lem:necessary`) (d), "in particular": on a Hilbert space the Hilbert space adjoint
belongs to `Ctriv`. -/
theorem necessary_d_hilbert (S : H →L[𝕜] H) (hS : Ctriv S) :
    Ctriv (ContinuousLinearMap.adjoint S) := by
  have h3 := (condIII_iff S).1 (convex_basic_ii_iii S (convex_basic_i_ii S hS))
  apply convex_basic_iii_i
  rw [condIII_iff]
  intro y hy f hf c
  -- `f = ⟨x, ·⟩`
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
  have hx : x ≠ 0 := by rintro rfl; exact hf (map_zero _)
  have hg : InnerProductSpace.toDual 𝕜 H y ≠ 0 := by
    intro h0; exact hy ((InnerProductSpace.toDual 𝕜 H).injective (by simpa using h0))
  obtain ⟨n, hn⟩ := h3 x hx _ hg c
  refine ⟨n, ?_⟩
  have hpow : (ContinuousLinearMap.adjoint S) ^ n = ContinuousLinearMap.adjoint (S ^ n) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  rw [InnerProductSpace.toDual_apply_apply] at hn ⊢
  rw [hpow, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.conj_re]
  exact hn

end Hilbert

section Radius

/-! ### The spectral radius: agreement of the norm formulas with `r(S)` (§1.b) -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- On a complex Banach space, `gelfandRadius S` is the spectral radius `r(S)` (Gelfand). -/
theorem gelfandRadius_eq_spectralRadius (S : X →L[ℂ] X) :
    gelfandRadius S = spectralRadius ℂ S :=
  (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S).limsup_eq

/-- On a complex Banach space, `S` is quasinilpotent (`‖Sⁿ‖^{1/n} → 0`) iff `r(S) = 0`. -/
theorem quasinilpotent_iff_spectralRadius (S : X →L[ℂ] X) :
    Quasinilpotent S ↔ spectralRadius ℂ S = 0 := by
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S
  constructor
  · intro hQ
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (‖S ^ n‖ ^ (1 / (n : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal 0)) := (ENNReal.continuous_ofReal.tendsto 0).comp hQ
    rw [ENNReal.ofReal_zero] at h2
    exact tendsto_nhds_unique h1 h2
  · intro h0
    rw [h0] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
lemma norm_complexify_pow (S : Y →L[ℝ] Y) (n : ℕ) : ‖Cx.complexify Y S ^ n‖ = ‖S ^ n‖ := by
  rw [← map_pow, Cx.norm_complexify]

omit [CompleteSpace Y] in
lemma quasinilpotent_complexify (S : Y →L[ℝ] Y) :
    Quasinilpotent (Cx.complexify Y S) ↔ Quasinilpotent S := by
  unfold Quasinilpotent
  simp only [norm_complexify_pow]

/-- On a real Banach space, `gelfandRadius S` is the spectral radius of the complexification. -/
theorem gelfandRadius_eq_spectralRadius_complexify (S : Y →L[ℝ] Y) :
    gelfandRadius S = spectralRadius ℂ (Cx.complexify Y S) := by
  rw [← gelfandRadius_eq_spectralRadius]
  unfold gelfandRadius
  simp only [norm_complexify_pow]

/-- On a real Banach space, `S` is quasinilpotent iff `r(S) = 0`, where `r(S)` refers to the
complexification. -/
theorem quasinilpotent_iff_spectralRadius_complexify (S : Y →L[ℝ] Y) :
    Quasinilpotent S ↔ spectralRadius ℂ (Cx.complexify Y S) = 0 := by
  rw [← quasinilpotent_complexify, quasinilpotent_iff_spectralRadius]

/-- `T_ℂ` is invertible iff `T` is. -/
lemma isUnit_complexify_iff (T : Y →L[ℝ] Y) : IsUnit (Cx.complexify Y T) ↔ IsUnit T := by
  constructor
  · rintro ⟨w, hw⟩
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinv : ∀ L : Cx Y, (↑w⁻¹ : Cx Y →L[ℂ] Cx Y) (Cx.complexify Y T L) = L := fun L => by
      rw [← hw, ← mul_apply_eq_comp, Units.inv_mul]; rfl
    have hinv' : ∀ L : Cx Y, Cx.complexify Y T ((↑w⁻¹ : Cx Y →L[ℂ] Cx Y) L) = L := fun L => by
      rw [← hw, ← mul_apply_eq_comp, Units.mul_inv]; rfl
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have := hinv (Cx.ι x)
      rw [Cx.complexify_ι, hx, Cx.ι_zero, map_zero] at this
      exact Cx.ι_injective (by rw [← this, Cx.ι_zero])
    · intro y
      refine ⟨Cx.toCLM ((↑w⁻¹ : Cx Y →L[ℂ] Cx Y) (Cx.ι y)) 1, ?_⟩
      have := congrArg (fun L => Cx.toCLM L 1) (hinv' (Cx.ι y))
      simpa using this
  · exact fun h => h.map (Cx.complexify Y)

/-- Sanity check for the definition of `σℝ`: the real points of the spectrum of the complexification
are the points of the real spectrum. -/
theorem ofReal_mem_σℝ_iff (A : Y →L[ℝ] Y) (t : ℝ) : (t : ℂ) ∈ σℝ A ↔ t ∈ spectrum ℝ A := by
  unfold σℝ
  rw [spectrum.mem_iff, spectrum.mem_iff, ← Cx.complexify_algebraMap, ← map_sub,
    isUnit_complexify_iff]

end Radius

end ConvexISP
