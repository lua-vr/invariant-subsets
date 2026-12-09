/-
`convex-ISP-05.tex`, §6.a "Weakly closed invariant sets": open real half-spaces, property `(R_m)`,
weakly hypercyclic vectors, weakly closed sets, and the (unnumbered) lemma after the definition of
`(R_m)` (.tex line 1572).

Conventions. The paper's inner product `⟨u, y⟩` is linear in the first variable; Mathlib's `⟪y, u⟫_ℂ`
is linear in the second one. So the paper's `⟨u, y⟩` is `⟪y, u⟫_ℂ` here.
The weak topology is Mathlib's `WeakSpace ℂ H`, and subsets of `H` are transported along
`toWeakSpace ℂ H` (the identity map).
-/
import Convex.Basic

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace ConvexISP

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The open real half-space $`\{u \in H : \operatorname{Re}\langle u, y\rangle > c\}`. The paper
requires $`y \ne 0`. -/
@[blueprint]
def halfSpace (y : H) (c : ℝ) : Set H := {u | c < (⟪y, u⟫_ℂ).re}

/-- Property $`(R_m)`: every non-zero orbit of $`S` meets every non-empty intersection of $`m`
open real half-spaces. The paper defines it for $`m \ge 1`. -/
@[blueprint]
def HasR (S : H →L[ℂ] H) (m : ℕ) : Prop :=
  ∀ x : H, x ≠ 0 → ∀ (y : Fin m → H) (c : Fin m → ℝ), (∀ j, y j ≠ 0) →
    (⋂ j, halfSpace (y j) (c j)).Nonempty → (orbit S x ∩ ⋂ j, halfSpace (y j) (c j)).Nonempty

/-- $`F \subset H` is weakly closed. -/
@[blueprint]
def IsWeaklyClosed (F : Set H) : Prop := IsClosed (toWeakSpace ℂ H '' F)

/-- $`x` is weakly hypercyclic for $`S`: its orbit is weakly dense. -/
@[blueprint]
def IsWeaklyHypercyclic (S : H →L[ℂ] H) (x : H) : Prop := Dense (toWeakSpace ℂ H '' orbit S x)

/-- A non-trivial weakly closed invariant set: non-empty, weakly closed, invariant, and different
from $`\{0\}` and $`H`. -/
@[blueprint]
def IsNontrivialWeaklyClosedInvariant (S : H → H) (F : Set H) : Prop :=
  F.Nonempty ∧ IsWeaklyClosed F ∧ IsInvariant S F ∧ F ≠ {0} ∧ F ≠ univ

lemma mem_halfSpace {y u : H} {c : ℝ} : u ∈ halfSpace y c ↔ c < (⟪y, u⟫_ℂ).re := Iff.rfl

/-- Each `halfSpace y c` is weakly open. -/
lemma isOpen_halfSpace (y : H) (c : ℝ) : IsOpen (toWeakSpace ℂ H '' halfSpace y c) := by
  have h1 : toWeakSpace ℂ H '' halfSpace y c
      = (fun v : WeakSpace ℂ H => (WeakSpace.pairing ℂ H v (innerSL ℂ y)).re) ⁻¹' Ioi c := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      exact ⟨(toWeakSpace ℂ H).symm v, hv, (toWeakSpace ℂ H).apply_symm_apply v⟩
  rw [h1]
  refine isOpen_Ioi.preimage (Complex.continuous_re.comp ?_)
  exact LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℂ H) (innerSL ℂ y)

/-- `(R_m)` for all `m ≥ 1` gives the same for families indexed by any finite type (including the
empty one, where the intersection is `H`). -/
lemma HasR.of_fintype {S : H →L[ℂ] H} (h : ∀ m, 1 ≤ m → HasR S m) {ι : Type*} [Fintype ι]
    (x : H) (hx : x ≠ 0) (y : ι → H) (c : ι → ℝ) (hy : ∀ j, y j ≠ 0)
    (hne : (⋂ j, halfSpace (y j) (c j)).Nonempty) :
    (orbit S x ∩ ⋂ j, halfSpace (y j) (c j)).Nonempty := by
  classical
  let e := Fintype.equivFin ι
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    exact ⟨x, self_mem_orbit S x, by simp⟩
  · obtain ⟨u, hu⟩ := hne
    have key := h _ hpos x hx (fun j => y (e.symm j)) (fun j => c (e.symm j))
      (fun j => hy _) ⟨u, mem_iInter.2 fun j => mem_iInter.1 hu _⟩
    obtain ⟨v, hv1, hv2⟩ := key
    refine ⟨v, hv1, mem_iInter.2 fun j => ?_⟩
    have := mem_iInter.1 hv2 (e j)
    simpa using this

end Defs

section Lemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- Lemma 6.1(a): $`S` has $`(R_1)` if and only if $`S \in \mathcal{C}_{\mathrm{triv}}(H)`, by
Lemma 2.1(iii). -/
@[blueprint]
theorem lemma_R_a [Nontrivial H] (S : H →L[ℂ] H) : HasR S 1 ↔ Ctriv S := by
  have hC : Ctriv S ↔ CondIII S := by
    have := convex_basic S
    exact ⟨fun h => convex_basic_ii_iii S (convex_basic_i_ii S h), convex_basic_iii_i S⟩
  rw [hC, condIII_iff]
  constructor
  · intro h x hx f hf c
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective f
    have hy : y ≠ 0 := by rintro rfl; exact hf (map_zero _)
    have hne : (⋂ _ : Fin 1, halfSpace y c).Nonempty := by
      refine ⟨(((c + 1) / ‖y‖ ^ 2 : ℝ) : ℂ) • y, mem_iInter.2 fun _ => ?_⟩
      rw [mem_halfSpace, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hpos : 0 < ‖y‖ ^ 2 := by positivity
      have : ((((c + 1) / ‖y‖ ^ 2 : ℝ) : ℂ) * ((‖y‖ : ℂ)) ^ 2).re = c + 1 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
          div_mul_cancel₀ _ hpos.ne']
      simp only [Complex.coe_algebraMap] at this ⊢
      rw [this]; linarith
    obtain ⟨v, ⟨n, rfl⟩, hv⟩ := h x hx (fun _ => y) (fun _ => c) (fun _ => hy) hne
    exact ⟨n, mem_iInter.1 hv 0⟩
  · intro h x hx y c hy _
    have hf : InnerProductSpace.toDual ℂ H (y 0) ≠ 0 := by
      intro h0; exact hy 0 ((InnerProductSpace.toDual ℂ H).injective (by simpa using h0))
    obtain ⟨n, hn⟩ := h x hx _ hf (c 0)
    refine ⟨_, ⟨n, rfl⟩, mem_iInter.2 fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact hn

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
/-- Proof of Lemma 6.1(b), first half: a finite intersection of open half-spaces is weakly open; so
weakly dense orbits meet it. -/
@[blueprint]
theorem hasR_of_weaklyHypercyclic (S : H →L[ℂ] H)
    (h : ∀ x : H, x ≠ 0 → IsWeaklyHypercyclic S x) (m : ℕ) : HasR S m := by
  intro x hx y c _ hne
  have hopen : IsOpen (toWeakSpace ℂ H '' ⋂ j, halfSpace (y j) (c j)) := by
    rw [image_iInter (toWeakSpace ℂ H).bijective]
    exact isOpen_iInter_of_finite fun j => isOpen_halfSpace _ _
  obtain ⟨_, ⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩ :=
    (h x hx).inter_open_nonempty _ hopen (hne.image _)
  obtain rfl := (toWeakSpace ℂ H).injective hvu
  exact ⟨v, hv, hu⟩

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- Proof of Lemma 6.1(b), second half: every non-empty weakly open set contains a non-empty
intersection of $`4m` open half-spaces, with non-zero $`y_j` (if no condition remains, it is
$`H`), so $`(R_m)` for all $`m` makes every non-zero orbit weakly dense. -/
@[blueprint]
theorem weaklyHypercyclic_of_hasR (S : H →L[ℂ] H) (h : ∀ m, 1 ≤ m → HasR S m) (x : H)
    (hx : x ≠ 0) : IsWeaklyHypercyclic S x := by
  classical
  unfold IsWeaklyHypercyclic
  rw [dense_iff_inter_open]
  rintro U hU ⟨u0', hu0'⟩
  -- `U` is the preimage of an open set `V` of the product space `H* → ℂ`
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hIu, hsub⟩ := isOpen_pi_iff.1 hV _ hu0'
  set u0 : H := (toWeakSpace ℂ H).symm u0' with hu0
  have hev : ∀ f : StrongDual ℂ H, ∀ ε' : ℝ, f ∈ I → ∃ ε > 0, Metric.ball (f u0) ε ⊆ u f := by
    intro f _ hf
    exact Metric.isOpen_iff.1 (hIu f hf).1 _ (hIu f hf).2
  choose! ε hεpos hεball using fun f => hev f 0
  -- the index set: the non-zero functionals of `I`, four half-spaces for each
  let ι := {f : StrongDual ℂ H // f ∈ I.filter (fun f => f ≠ 0)} × Fin 4
  let yy : ι → H := fun p => (Complex.I ^ (p.2 : ℕ)) • (InnerProductSpace.toDual ℂ H).symm p.1.1
  let cc : ι → ℝ := fun p => (conj (Complex.I ^ (p.2 : ℕ)) * p.1.1 u0).re - ε p.1.1 / 2
  have hin : ∀ (p : ι) (v : H), v ∈ halfSpace (yy p) (cc p) ↔
      -(ε p.1.1 / 2) < (conj (Complex.I ^ (p.2 : ℕ)) * (p.1.1 v - p.1.1 u0)).re := by
    intro p v
    have e1 : ⟪yy p, v⟫_ℂ = conj (Complex.I ^ (p.2 : ℕ)) * p.1.1 v := by
      simp only [yy, inner_smul_left]
      congr 1
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    rw [mem_halfSpace, e1, mul_sub, Complex.sub_re]
    simp only [cc]
    constructor <;> intro hh <;> linarith
  have hyy : ∀ p, yy p ≠ 0 := by
    intro p
    refine smul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
    intro h0
    exact (Finset.mem_filter.1 p.1.2).2 (by simpa using h0)
  have hne : (⋂ p, halfSpace (yy p) (cc p)).Nonempty := by
    refine ⟨u0, mem_iInter.2 fun p => ?_⟩
    rw [hin]
    simpa using hεpos p.1.1 (Finset.mem_filter.1 p.1.2).1
  obtain ⟨_, ⟨n, rfl⟩, hv⟩ := HasR.of_fintype h x hx yy cc hyy hne
  refine ⟨toWeakSpace ℂ H ((S ^ n) x), ?_, ⟨_, ⟨n, rfl⟩, rfl⟩⟩
  apply hsub
  intro f hf
  by_cases hf0 : f = 0
  · subst hf0
    have := (hIu 0 hf).2
    simpa using this
  · apply hεball f hf
    rw [Metric.mem_ball, dist_eq_norm]
    have hk : ∀ k : Fin 4, -(ε f / 2)
        < (conj (Complex.I ^ (k : ℕ)) * (f ((S ^ n) x) - f u0)).re := fun k =>
      (hin (⟨⟨f, Finset.mem_filter.2 ⟨hf, hf0⟩⟩, k⟩ : ι) _).1 (mem_iInter.1 hv _)
    set d := f ((S ^ n) x) - f u0 with hd
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    have h3 := hk 3
    have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, i2]; ring
    simp only [Fin.val_zero, pow_zero, map_one, one_mul, Fin.val_one, pow_one, Complex.conj_I,
      neg_mul, Complex.neg_re, Complex.I_mul_re] at h0 h1
    have h2' : -(ε f / 2) < -d.re := by
      have : ((2 : Fin 4) : ℕ) = 2 := rfl
      rw [this, i2] at h2
      simpa using h2
    have h3' : -(ε f / 2) < -d.im := by
      have : ((3 : Fin 4) : ℕ) = 3 := rfl
      rw [this, i3] at h3
      simpa using h3
    have h1' : -(ε f / 2) < d.im := by simpa using h1
    calc ‖d‖ ≤ |d.re| + |d.im| := Complex.norm_le_abs_re_add_abs_im d
      _ < ε f := by
        have a1 : |d.re| < ε f / 2 := abs_lt.2 ⟨h0, by linarith⟩
        have a2 : |d.im| < ε f / 2 := abs_lt.2 ⟨h1', by linarith⟩
        linarith

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
/-- $`S` is weakly continuous, so the weak closure of an invariant set is invariant. -/
@[blueprint]
lemma weakClosure_invariant (S : H →L[ℂ] H) {A : Set H} (hA : IsInvariant S A) :
    IsInvariant S ((toWeakSpace ℂ H) ⁻¹' closure (toWeakSpace ℂ H '' A)) := by
  rintro _ ⟨v, hv, rfl⟩
  have hc : Continuous (WeakSpace.map S) := (WeakSpace.map S).continuous
  have hmaps : MapsTo (WeakSpace.map S) (toWeakSpace ℂ H '' A) (toWeakSpace ℂ H '' A) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨S a, hA ⟨a, ha, rfl⟩, rfl⟩
  have h := map_mem_closure (f := WeakSpace.map S) (s := toWeakSpace ℂ H '' A)
    (t := toWeakSpace ℂ H '' A) (x := toWeakSpace ℂ H v) hc hv hmaps
  exact h

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
/-- Proof of Lemma 6.1(b), last equivalence: every non-zero vector is weakly hypercyclic if and
only if there is no non-trivial weakly closed invariant set. -/
@[blueprint]
theorem weaklyHypercyclic_iff_no_weaklyClosed (S : H →L[ℂ] H) :
    (∀ x : H, x ≠ 0 → IsWeaklyHypercyclic S x) ↔
      ¬∃ F : Set H, IsNontrivialWeaklyClosedInvariant S F := by
  constructor
  · rintro h ⟨F, ⟨x₀, hx₀⟩, hcl, hinv, hne0, hneuniv⟩
    obtain ⟨x, hxF, hx⟩ : ∃ x ∈ F, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne0
      ext y
      constructor
      · intro hy; exact hall y hy
      · rintro rfl; exact hall x₀ hx₀ ▸ hx₀
    have hsub : toWeakSpace ℂ H '' orbit S x ⊆ toWeakSpace ℂ H '' F :=
      image_mono (orbit_subset_of_invariant hinv hxF)
    have h1 : closure (toWeakSpace ℂ H '' orbit S x) ⊆ toWeakSpace ℂ H '' F :=
      closure_minimal hsub hcl
    rw [(h x hx).closure_eq] at h1
    apply hneuniv
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨w, hw, hwv⟩ := h1 (mem_univ (toWeakSpace ℂ H v))
    exact (toWeakSpace ℂ H).injective hwv ▸ hw
  · intro h x hx
    by_contra hd
    apply h
    have hxcl : x ∈ (toWeakSpace ℂ H) ⁻¹' closure (toWeakSpace ℂ H '' orbit S x) :=
      show toWeakSpace ℂ H x ∈ closure _ from subset_closure ⟨x, self_mem_orbit S x, rfl⟩
    refine ⟨(toWeakSpace ℂ H) ⁻¹' closure (toWeakSpace ℂ H '' orbit S x), ?_, ?_,
      weakClosure_invariant S (orbit_invariant S x), ?_, ?_⟩
    · exact ⟨x, hxcl⟩
    · unfold IsWeaklyClosed
      rw [image_preimage_eq _ (toWeakSpace ℂ H).surjective]
      exact isClosed_closure
    · intro h0
      have : x ∈ ({0} : Set H) := h0 ▸ hxcl
      exact hx this
    · intro hu
      apply hd
      unfold IsWeaklyHypercyclic
      rw [dense_iff_closure_eq]
      refine eq_univ_of_forall fun v => ?_
      have : (toWeakSpace ℂ H).symm v ∈ (univ : Set H) := mem_univ _
      rw [← hu] at this
      simpa using this

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- Lemma 6.1(b): $`S` has $`(R_m)` for every $`m` if and only if every non-zero vector is weakly
hypercyclic for $`S`, that is, if and only if $`S` has no non-trivial weakly closed invariant
set. -/
@[blueprint]
theorem lemma_R_b [Nontrivial H] (S : H →L[ℂ] H) :
    List.TFAE [∀ m, 1 ≤ m → HasR S m,
      ∀ x : H, x ≠ 0 → IsWeaklyHypercyclic S x,
      ¬∃ F : Set H, IsNontrivialWeaklyClosedInvariant S F] := by
  tfae_have 1 → 2 := fun h x hx => weaklyHypercyclic_of_hasR S h x hx
  tfae_have 2 → 1 := fun h m _ => hasR_of_weaklyHypercyclic S h m
  tfae_have 2 ↔ 3 := weaklyHypercyclic_iff_no_weaklyClosed S
  tfae_finish

/-- Let $`H \ne \{0\}` be a complex Hilbert space and $`S \in \mathcal{B}(H)`.
(a) $`S` has $`(R_1)` if and only if $`S \in \mathcal{C}_{\mathrm{triv}}(H)`.
(b) $`S` has $`(R_m)` for every $`m` if and only if every non-zero vector is weakly hypercyclic
for $`S`, that is, if and only if $`S` has no non-trivial weakly closed invariant set. -/
@[blueprint]
theorem lemma_R [Nontrivial H] (S : H →L[ℂ] H) :
    (HasR S 1 ↔ Ctriv S) ∧
      List.TFAE [∀ m, 1 ≤ m → HasR S m,
        ∀ x : H, x ≠ 0 → IsWeaklyHypercyclic S x,
        ¬∃ F : Set H, IsNontrivialWeaklyClosedInvariant S F] :=
  ⟨lemma_R_a S, lemma_R_b S⟩

end Lemma

/-! ### The opening remark of §6.a: orbits of a quasinilpotent operator -/

section Orbit

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Opening remark of §6: if $`Q` is quasinilpotent, then $`Q^n x \to 0` for every $`x`. -/
@[blueprint]
theorem Quasinilpotent.tendsto_pow_apply {Q : X →L[𝕜] X} (hQ : Quasinilpotent Q) (x : X) :
    Tendsto (fun n : ℕ => (Q ^ n) x) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, ‖(Q ^ n) x‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := by
    filter_upwards [hQ.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop 1] with n hn h1
    have e : ‖Q ^ n‖ = (‖Q ^ n‖ ^ (1 / (n : ℝ))) ^ n := by
      rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)]
    calc ‖(Q ^ n) x‖ ≤ ‖Q ^ n‖ * ‖x‖ := (Q ^ n).le_opNorm x
      _ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ := by
        gcongr
        rw [e]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.le n
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const ‖x‖
  exact squeeze_zero_norm' hev hlim

/-- Opening remark of §6: the closure of the orbit of $`x` under a quasinilpotent $`Q` is the
compact countable set $`\{0\} \cup \{Q^n x : n \ge 0\}`. -/
@[blueprint]
theorem Quasinilpotent.closure_orbit {Q : X →L[𝕜] X} (hQ : Quasinilpotent Q) (x : X) :
    closure (orbit Q x) = insert 0 (orbit Q x) ∧ IsCompact (insert (0 : X) (orbit Q x)) ∧
      (insert (0 : X) (orbit Q x)).Countable := by
  have hlim := hQ.tendsto_pow_apply x
  have hc : IsCompact (insert (0 : X) (orbit Q x)) := hlim.isCompact_insert_range
  refine ⟨Subset.antisymm ?_ ?_, hc, (countable_range _).insert 0⟩
  · exact closure_minimal (subset_insert _ _) hc.isClosed
  · rintro y (rfl | hy)
    · exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨n, rfl⟩)
    · exact subset_closure hy

end Orbit

end ConvexISP
