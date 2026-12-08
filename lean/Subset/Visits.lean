/-
§8.d of `subset.tex`: visits to a ball, and invariant measures.

* `upperBanachDensity` : the upper Banach density `d^*(E)` of `E ⊆ ℕ₀`;
* `visits A Ω x h L`   : `#{s ∈ [h, h+L) : A^s x ∈ Ω}`;
* `sparse_visits`      : Theorem 8.5 (`thm:sparse-visits`);
* `sparse_visits_ball`, `sparse_visits_compact` : its two "in particular" cases;
* `upperBanachDensity_visits_eq_zero` : the upper Banach density of `{s : A^s x ∈ Ω}` is `0`;
* `invariant_measure_eq_dirac` : the measure-theoretic step of the proof of Theorem 1.2(iv).
-/

import Mathlib

open Filter Topology MeasureTheory
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-- The upper Banach density `d^*(E) = limsup_{L → ∞} sup_{h ≥ 0} |E ∩ [h, h+L)| / L` of `E ⊆ ℕ₀`
(§8.d). -/
def upperBanachDensity (E : Set ℕ) : ℝ :=
  limsup (fun L : ℕ => ⨆ h : ℕ, ((E ∩ Set.Ico h (h + L)).ncard : ℝ) / L) atTop

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `#{s ∈ [h, h+L) : A^s x ∈ Ω}`. -/
def visits (A : H →L[ℂ] H) (Ω : Set H) (x : H) (h L : ℕ) : ℕ :=
  ({s | (A ^ s) x ∈ Ω} ∩ Set.Ico h (h + L)).ncard

/-- `sup_{x ∈ H, h ≥ 0} #{s ∈ [h, h+L) : A^s x ∈ Ω} / L`. -/
def supVisits (A : H →L[ℂ] H) (Ω : Set H) (L : ℕ) : ℝ :=
  ⨆ z : H × ℕ, (visits A Ω z.1 z.2 L : ℝ) / L

open scoped Classical in
theorem visits_eq_card (A : H →L[ℂ] H) (Ω : Set H) (x : H) (h L : ℕ) :
    visits A Ω x h L = ((Finset.Ico h (h + L)).filter fun s => (A ^ s) x ∈ Ω).card := by
  classical
  rw [visits, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [and_comm]

theorem visits_le (A : H →L[ℂ] H) (Ω : Set H) (x : H) (h L : ℕ) : visits A Ω x h L ≤ L := by
  classical
  rw [visits_eq_card]
  exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

theorem visits_mono (A : H →L[ℂ] H) {Ω Ω' : Set H} (hΩ : Ω ⊆ Ω') (x : H) (h L : ℕ) :
    visits A Ω x h L ≤ visits A Ω' x h L :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ fun _ hs => hΩ hs)
    ((Set.finite_Ico h (h + L)).inter_of_right _)

theorem visits_union_le (A : H →L[ℂ] H) (Ω Ω' : Set H) (x : H) (h L : ℕ) :
    visits A (Ω ∪ Ω') x h L ≤ visits A Ω x h L + visits A Ω' x h L := by
  have : {s | (A ^ s) x ∈ Ω ∪ Ω'} ∩ Set.Ico h (h + L) =
      ({s | (A ^ s) x ∈ Ω} ∩ Set.Ico h (h + L)) ∪ ({s | (A ^ s) x ∈ Ω'} ∩ Set.Ico h (h + L)) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [visits, this]
  exact Set.ncard_union_le _ _

theorem visits_div_le_one (A : H →L[ℂ] H) (Ω : Set H) (x : H) (h L : ℕ) :
    (visits A Ω x h L : ℝ) / L ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · rw [div_le_one (by exact_mod_cast hL)]
    exact_mod_cast visits_le A Ω x h L

theorem bddAbove_visits (A : H →L[ℂ] H) (Ω : Set H) (L : ℕ) :
    BddAbove (Set.range fun z : H × ℕ => (visits A Ω z.1 z.2 L : ℝ) / L) :=
  ⟨1, by rintro _ ⟨z, rfl⟩; exact visits_div_le_one A Ω z.1 z.2 L⟩

theorem supVisits_nonneg (A : H →L[ℂ] H) (Ω : Set H) (L : ℕ) : 0 ≤ supVisits A Ω L :=
  Real.iSup_nonneg fun _ => by positivity

theorem le_supVisits (A : H →L[ℂ] H) (Ω : Set H) (x : H) (h L : ℕ) :
    (visits A Ω x h L : ℝ) / L ≤ supVisits A Ω L :=
  le_ciSup (bddAbove_visits A Ω L) (x, h)

theorem supVisits_mono (A : H →L[ℂ] H) {Ω Ω' : Set H} (hΩ : Ω ⊆ Ω') (L : ℕ) :
    supVisits A Ω L ≤ supVisits A Ω' L :=
  ciSup_le fun z => le_trans (div_le_div_of_nonneg_right
    (by exact_mod_cast visits_mono A hΩ z.1 z.2 L) (Nat.cast_nonneg L)) (le_supVisits A Ω' z.1 z.2 L)

theorem supVisits_union_le (A : H →L[ℂ] H) (Ω Ω' : Set H) (L : ℕ) :
    supVisits A (Ω ∪ Ω') L ≤ supVisits A Ω L + supVisits A Ω' L := by
  refine ciSup_le fun z => ?_
  have h1 : (visits A (Ω ∪ Ω') z.1 z.2 L : ℝ) ≤ visits A Ω z.1 z.2 L + visits A Ω' z.1 z.2 L := by
    exact_mod_cast visits_union_le A Ω Ω' z.1 z.2 L
  have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) L)
  rw [add_div] at h2
  exact h2.trans (add_le_add (le_supVisits A Ω z.1 z.2 L) (le_supVisits A Ω' z.1 z.2 L))

/-- Squeeze: if `supVisits A Ω L ≤ g L` eventually and `g → 0`, then `supVisits A Ω L → 0`. -/
theorem supVisits_tendsto_of_le (A : H →L[ℂ] H) (Ω : Set H) (g : ℕ → ℝ)
    (hg : Tendsto g atTop (𝓝 0)) (h : ∀ L, supVisits A Ω L ≤ g L) :
    Tendsto (supVisits A Ω) atTop (𝓝 0) :=
  squeeze_zero (supVisits_nonneg A Ω) h hg

variable [CompleteSpace H]

/-- First step of the proof of Theorem 8.5: if `‖(A†)^s f‖ < δ / C_Ω`, then `A^s Ω ∩ Ω = ∅`. -/
theorem not_mem_of_small (A : H →L[ℂ] H) (Ω : Set H) (f : H) (δ C : ℝ)
    (hC : ∀ u ∈ Ω, ‖u‖ ≤ C) (hC0 : 0 < C) (hf : ∀ u ∈ Ω, δ ≤ ‖⟪f, u⟫_ℂ‖) (s : ℕ)
    (hs : ‖(adjoint A ^ s) f‖ < δ / C) (u : H) (hu : u ∈ Ω) : (A ^ s) u ∉ Ω := by
  intro hu'
  have h1 := hf _ hu'
  have h2 : ⟪f, (A ^ s) u⟫_ℂ = ⟪(adjoint A ^ s) f, u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  rw [h2] at h1
  have h3 := norm_inner_le_norm (𝕜 := ℂ) ((adjoint A ^ s) f) u
  have h4 : ‖(adjoint A ^ s) f‖ * ‖u‖ ≤ ‖(adjoint A ^ s) f‖ * C :=
    mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg _)
  have h5 : ‖(adjoint A ^ s) f‖ * C < δ := by rwa [lt_div_iff₀ hC0] at hs
  linarith

/-- The choice of the numbers `a_0 = 0 < a_1 < ⋯ < a_k` in the proof of Theorem 8.5 (as a finite set
`S` with largest element `a_k`): `‖(A†)^{a_i - a_{i'}} f‖ < ε` for `i' < i`. -/
theorem exists_differences (A : H →L[ℂ] H) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h0 : ∀ x, Tendsto (fun j => (adjoint A ^ n j) x) atTop (𝓝 0)) (f : H) (ε : ℝ) (hε : 0 < ε)
    (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k + 1 ∧ ∃ m ∈ S, (∀ s ∈ S, s ≤ m) ∧
      ∀ s ∈ S, ∀ t ∈ S, t < s → ‖(adjoint A ^ (s - t)) f‖ < ε := by
  induction k with
  | zero =>
    refine ⟨{0}, by simp, 0, by simp, by simp, ?_⟩
    intro s hs t ht hts
    rw [Finset.mem_singleton] at hs ht
    omega
  | succ k ih =>
    obtain ⟨S, hcard, m, hm, hmax, hS⟩ := ih
    have h1 : ∀ t ∈ S, ∀ᶠ j in atTop, ‖(adjoint A ^ n j) ((adjoint A ^ (m - t)) f)‖ < ε :=
      fun t _ => by
        have := (h0 ((adjoint A ^ (m - t)) f)).norm
        rw [norm_zero] at this
        exact this.eventually (eventually_lt_nhds hε)
    have h2 : ∀ᶠ j in atTop, ∀ t ∈ S, ‖(adjoint A ^ n j) ((adjoint A ^ (m - t)) f)‖ < ε :=
      (Finset.eventually_all S).2 h1
    obtain ⟨j, hj, hj1⟩ := (h2.and (hn.eventually_ge_atTop 1)).exists
    have hnew : m + n j ∉ S := fun h => by have := hmax _ h; omega
    refine ⟨insert (m + n j) S, by rw [Finset.card_insert_of_notMem hnew, hcard], m + n j,
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact le_rfl
      · exact (hmax s hs).trans (Nat.le_add_right _ _)
    · intro s hs t ht hts
      rcases Finset.mem_insert.1 hs with rfl | hs
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · omega
        · have := hj t ht
          rw [← ContinuousLinearMap.mul_apply, ← pow_add] at this
          have e : m + n j - t = n j + (m - t) := by have := hmax t ht; omega
          rwa [e]
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · have := hmax s hs; omega
        · exact hS s hs t ht hts

/-- The counting step of the proof of Theorem 8.5: for every `k` there is `a` (the number `a_k`) with
`(k + 1) #{s ∈ [h, h+L) : A^s x ∈ Ω} ≤ L + a` for all `x`, `h`, `L`. -/
theorem visits_bound (A : H →L[ℂ] H) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h0 : ∀ x, Tendsto (fun j => (adjoint A ^ n j) x) atTop (𝓝 0))
    (Ω : Set H) (hΩ : Bornology.IsBounded Ω) (f : H) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ u ∈ Ω, δ ≤ ‖⟪f, u⟫_ℂ‖) (k : ℕ) :
    ∃ a : ℕ, ∀ (x : H) (h L : ℕ), (k + 1) * visits A Ω x h L ≤ L + a := by
  classical
  obtain ⟨C0, hC0⟩ := hΩ.exists_norm_le
  set C := max C0 1 with hCdef
  have hC : ∀ u ∈ Ω, ‖u‖ ≤ C := fun u hu => (hC0 u hu).trans (le_max_left _ _)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨S, hcard, m, hm, hmax, hS⟩ :=
    exists_differences A n hn h0 f (δ / C) (div_pos hδ hCpos) k
  refine ⟨m, fun x h L => ?_⟩
  rw [visits_eq_card]
  set N := (Finset.Ico h (h + L)).filter fun s => (A ^ s) x ∈ Ω with hN
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (N ×ˢ S : Finset (ℕ × ℕ)) := by
    have key : ∀ n1 ∈ N, ∀ n2 ∈ N, ∀ s ∈ S, ∀ t ∈ S, n1 + s = n2 + t → ¬ t < s := by
      intro n1 hn1 n2 hn2 s hs t ht heq hts
      have hu1 := (Finset.mem_filter.1 hn1).2
      have hu2 := (Finset.mem_filter.1 hn2).2
      have e : n2 = (s - t) + n1 := by omega
      rw [e, pow_add, ContinuousLinearMap.mul_apply] at hu2
      exact not_mem_of_small A Ω f δ C hC hCpos hf (s - t) (hS s hs t ht hts) _ hu1 hu2
    rintro ⟨n1, s⟩ h1 ⟨n2, t⟩ h2 heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    simp only at heq
    have ha := key n1 h1.1 n2 h2.1 s h1.2 t h2.2 heq
    have hb := key n2 h2.1 n1 h1.1 t h2.2 s h1.2 heq.symm
    have : s = t := by omega
    subst this
    simp only [Prod.mk.injEq, and_true]
    omega
  have hmaps : ∀ p ∈ (N ×ˢ S : Finset (ℕ × ℕ)), p.1 + p.2 ∈ Finset.Ico h (h + L + m) := by
    rintro ⟨n1, s⟩ hp
    rw [Finset.mem_product] at hp
    have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hp.1).1
    have h2 := hmax s hp.2
    simp only [Finset.mem_Ico]
    omega
  have hle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, hcard, Nat.card_Ico] at hle
  rw [mul_comm]
  omega

/-- **Theorem 8.5** (`thm:sparse-visits`). Let `A` be a bounded operator on a Hilbert space `H` such
that `(A†)^{n_j} → 0` strongly for some integers `n_j → ∞`, and let `Ω ⊆ H` be a bounded set with
`|⟨u, f⟩| ≥ δ` for all `u ∈ Ω`, for some `f ∈ H` and `δ > 0`. Then
`lim_{L → ∞} sup_{x ∈ H, h ≥ 0} #{s ∈ [h, h+L) : A^s x ∈ Ω} / L = 0`. -/
theorem sparse_visits (A : H →L[ℂ] H) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h0 : ∀ x, Tendsto (fun j => (adjoint A ^ n j) x) atTop (𝓝 0))
    (Ω : Set H) (hΩ : Bornology.IsBounded Ω) (f : H) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ u ∈ Ω, δ ≤ ‖⟪f, u⟫_ℂ‖) :
    Tendsto (supVisits A Ω) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha =>
    Eventually.of_forall fun L => lt_of_lt_of_le ha (supVisits_nonneg A Ω L), fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  obtain ⟨a, ha⟩ := visits_bound A n hn h0 Ω hΩ f δ hδ hf k
  filter_upwards [eventually_ge_atTop (max a 1)] with L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_right a 1).trans hL
  have hLa : (a : ℝ) ≤ L := by exact_mod_cast (le_max_left a 1).trans hL
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hb : 2 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  refine lt_of_le_of_lt (ciSup_le fun z => ?_) hb
  have h1 : ((k : ℝ) + 1) * visits A Ω z.1 z.2 L ≤ L + a := by exact_mod_cast ha z.1 z.2 L
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- **Theorem 8.5**, "in particular", balls: the conclusion holds for every ball whose closure does
not contain `0` (here: every subset of a closed ball `B̄(v, r)` with `r < ‖v‖`). -/
theorem sparse_visits_ball (A : H →L[ℂ] H) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h0 : ∀ x, Tendsto (fun j => (adjoint A ^ n j) x) atTop (𝓝 0))
    (v : H) (r : ℝ) (hr : r < ‖v‖) (Ω : Set H) (hΩ : Ω ⊆ Metric.closedBall v r) :
    Tendsto (supVisits A Ω) atTop (𝓝 0) := by
  -- `f = v/‖v‖`, `δ = ‖v‖ - r`
  refine sparse_visits A n hn h0 Ω (Metric.isBounded_closedBall.subset hΩ)
    (((‖v‖⁻¹ : ℝ) : ℂ) • v) (‖v‖ - r) (by linarith) fun u hu => ?_
  have hu' := hΩ hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu'
  have hv0 : 0 < ‖v‖ := lt_of_le_of_lt ((norm_nonneg _).trans hu') hr
  have h1 : ⟪v, u⟫_ℂ = ⟪v, v⟫_ℂ + ⟪v, u - v⟫_ℂ := by rw [← inner_add_right]; congr 1; abel
  have h2 : ‖v‖ ^ 2 - ‖v‖ * r ≤ ‖⟪v, u⟫_ℂ‖ := by
    have h3 : (⟪v, u⟫_ℂ).re ≤ ‖⟪v, u⟫_ℂ‖ := Complex.re_le_norm _
    have h4 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h5 : -(‖v‖ * ‖u - v‖) ≤ (⟪v, u - v⟫_ℂ).re := by
      have := Complex.abs_re_le_norm ⟪v, u - v⟫_ℂ
      have := norm_inner_le_norm (𝕜 := ℂ) v (u - v)
      have := neg_abs_le (⟪v, u - v⟫_ℂ).re
      linarith
    have h6 : ‖v‖ * ‖u - v‖ ≤ ‖v‖ * r := mul_le_mul_of_nonneg_left hu' hv0.le
    have h7 : (⟪v, u⟫_ℂ).re = ‖v‖ ^ 2 + (⟪v, u - v⟫_ℂ).re := by rw [h1, Complex.add_re, h4]
    linarith
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hv0.le)]
  rw [show ‖v‖ - r = ‖v‖⁻¹ * (‖v‖ ^ 2 - ‖v‖ * r) by field_simp]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hv0.le)

/-- **Theorem 8.5**, "in particular", compact sets: the conclusion holds for every compact subset of
`H ∖ {0}`. -/
theorem sparse_visits_compact (A : H →L[ℂ] H) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (h0 : ∀ x, Tendsto (fun j => (adjoint A ^ n j) x) atTop (𝓝 0))
    (Ω : Set H) (hΩ : IsCompact Ω) (hΩ0 : (0 : H) ∉ Ω) :
    Tendsto (supVisits A Ω) atTop (𝓝 0) := by
  classical
  obtain ⟨t, ht, hcov⟩ := hΩ.elim_nhds_subcover (fun x => Metric.closedBall x (‖x‖ / 2))
    fun x hx => Metric.closedBall_mem_nhds x (half_pos (norm_pos_iff.2 fun h => hΩ0 (h ▸ hx)))
  have hfin : ∀ t : Finset H, (∀ x ∈ t, x ≠ 0) →
      Tendsto (supVisits A (⋃ x ∈ t, Metric.closedBall x (‖x‖ / 2))) atTop (𝓝 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      refine supVisits_tendsto_of_le A _ (fun _ => 0) tendsto_const_nhds fun L => ?_
      refine ciSup_le fun z => ?_
      have : visits A (⋃ x ∈ (∅ : Finset H), Metric.closedBall x (‖x‖ / 2)) z.1 z.2 L = 0 := by
        simp [visits]
      rw [this]; simp
    | insert a t _ ih =>
      intro hne
      have h1 := sparse_visits_ball A n hn h0 a (‖a‖ / 2)
        (half_lt_self (norm_pos_iff.2 (hne a (Finset.mem_insert_self a t)))) _ subset_rfl
      have h2 := ih fun x hx => hne x (Finset.mem_insert_of_mem hx)
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine supVisits_tendsto_of_le A _ _ h3 fun L => ?_
      rw [Finset.set_biUnion_insert]
      exact supVisits_union_le A _ _ L
  exact supVisits_tendsto_of_le A _ _ (hfin t fun x hx h => hΩ0 (h ▸ ht x hx))
    fun L => supVisits_mono A hcov L

/-- If `supVisits A Ω L → 0`, then for every `x` the upper Banach density of `{s : A^s x ∈ Ω}` is
zero (Theorem 1.2(iv), first assertion; the uniformity in `x` is the hypothesis). -/
theorem upperBanachDensity_visits_eq_zero (A : H →L[ℂ] H) (Ω : Set H)
    (h : Tendsto (supVisits A Ω) atTop (𝓝 0)) (x : H) :
    upperBanachDensity {s | (A ^ s) x ∈ Ω} = 0 := by
  rw [upperBanachDensity]
  refine Tendsto.limsup_eq (squeeze_zero (fun L => Real.iSup_nonneg fun _ => by positivity)
    (fun L => ?_) h)
  exact ciSup_le fun h' => le_supVisits A Ω x h' L

/-- The measure-theoretic step of the proof of Theorem 1.2(iv): if `supVisits A Ω L → 0` for every
ball `Ω` whose closure does not contain `0`, the only `A`-invariant Borel probability measure is the
point mass at `0`. -/
theorem invariant_measure_eq_dirac [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (A : H →L[ℂ] H)
    (h : ∀ (v : H) (r : ℝ), r < ‖v‖ → Tendsto (supVisits A (Metric.closedBall v r)) atTop (𝓝 0))
    (μ : Measure H) [IsProbabilityMeasure μ] (hμ : Measure.map A μ = μ) :
    μ = Measure.dirac 0 := by
  classical
  -- invariance under the powers
  have hpow : ∀ s : ℕ, Measure.map (A ^ s) μ = μ := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have : ⇑(A ^ (s + 1)) = ⇑(A ^ s) ∘ ⇑A := by rw [pow_succ]; rfl
      rw [this, ← Measure.map_map (A ^ s).measurable A.measurable, hμ, ih]
  -- every ball whose closure does not contain `0` is a null set
  have hball : ∀ (v : H) (r : ℝ), r < ‖v‖ → μ (Metric.closedBall v r) = 0 := by
    intro v r hr
    set Ω := Metric.closedBall v r with hΩ
    have hΩm : MeasurableSet Ω := measurableSet_closedBall
    have hpre : ∀ s : ℕ, μ.real ((A ^ s) ⁻¹' Ω) = μ.real Ω := fun s => by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply (A ^ s).measurable hΩm, hpow s]
    have hle : ∀ L : ℕ, 1 ≤ L → μ.real Ω ≤ supVisits A Ω L := by
      intro L hL
      have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
      have hint : ∀ s : ℕ, Integrable (((A ^ s) ⁻¹' Ω).indicator (1 : H → ℝ)) μ := fun s =>
        (integrable_const (1 : ℝ)).indicator (hΩm.preimage (A ^ s).measurable)
      have h1 : ∫ x, ∑ s ∈ Finset.range L, ((A ^ s) ⁻¹' Ω).indicator (1 : H → ℝ) x ∂μ
          = L * μ.real Ω := by
        rw [integral_finsetSum _ fun s _ => hint s]
        simp only [integral_indicator_one (hΩm.preimage (A ^ _).measurable), hpre,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ∫ x, ∑ s ∈ Finset.range L, ((A ^ s) ⁻¹' Ω).indicator (1 : H → ℝ) x ∂μ
          ≤ ∫ _x, (L : ℝ) * supVisits A Ω L ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun s _ => hint s) (integrable_const _)
          fun x => ?_
        have h3 : ∑ s ∈ Finset.range L, ((A ^ s) ⁻¹' Ω).indicator (1 : H → ℝ) x
            = (visits A Ω x 0 L : ℝ) := by
          rw [visits_eq_card, zero_add, ← Finset.range_eq_Ico, ← Finset.sum_boole]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Set.indicator_apply]
        have h4 := le_supVisits A Ω x 0 L
        rw [div_le_iff₀ hL0] at h4
        simp only [h3]
        linarith
      rw [h1, integral_const, probReal_univ, one_smul] at h2
      exact le_of_mul_le_mul_left h2 hL0
    have h0 : μ.real Ω ≤ 0 :=
      ge_of_tendsto (h v r hr) (eventually_atTop.2 ⟨1, hle⟩)
    have := le_antisymm h0 measureReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)] at this
  -- countably many such balls cover `H ∖ {0}`
  have hcompl : μ ({0}ᶜ : Set H) = 0 := by
    obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : {x : H // x ≠ 0} => Metric.ball (x : H) (‖(x : H)‖ / 2))
      fun _ => Metric.isOpen_ball
    have hU : (⋃ x : {x : H // x ≠ 0}, Metric.ball (x : H) (‖(x : H)‖ / 2)) = {0}ᶜ := by
      ext y
      simp only [Set.mem_iUnion, Metric.mem_ball, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨x, hx⟩, hxy⟩ rfl
        rw [dist_zero_left] at hxy
        have := norm_pos_iff.2 hx
        simp only at hxy
        linarith
      · intro hy
        exact ⟨⟨y, hy⟩, by simpa using norm_pos_iff.2 hy⟩
    rw [← hU, ← hTU, measure_biUnion_null_iff hT]
    intro x _
    exact measure_mono_null Metric.ball_subset_closedBall
      (hball x _ (half_lt_self (norm_pos_iff.2 x.2)))
  -- hence `μ` is the point mass at `0`
  refine Measure.ext fun s hs => ?_
  by_cases h0s : (0 : H) ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h0s, Pi.one_apply]
    have h1 : μ sᶜ = 0 := measure_mono_null (show sᶜ ⊆ ({0}ᶜ : Set H) from fun y hy (h : y = 0) => hy (h.symm ▸ h0s)) hcompl
    have h2 := measure_add_measure_compl (μ := μ) hs
    rw [h1, add_zero, measure_univ] at h2
    exact h2
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0s]
    exact measure_mono_null (show s ⊆ ({0}ᶜ : Set H) from fun y hy (h : y = 0) => h0s (h ▸ hy)) hcompl

end

end Subset
