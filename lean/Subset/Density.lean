/-
§8.c of `subset.tex`: decay and growth on long intervals.

* `upperDensity`     : the upper density `limsup_{L → ∞} |E ∩ [1, L]| / L` of `E ⊆ ℕ`;
* `DistIrregular`    : distributionally irregular vectors (Bernardes–Bonilla–Müller–Peris);
* `Tower.IsLimitOp.opposite_density_sets` : Corollary 8.4 (`cor:opposite-density-sets`).
-/

import Subset.Returns

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

/-- The upper density `limsup_{L → ∞} |E ∩ [1, L]| / L` of `E ⊆ ℕ` (§8.c). -/
def upperDensity (E : Set ℕ) : ℝ :=
  limsup (fun L : ℕ => ((E ∩ Set.Icc 1 L).ncard : ℝ) / L) atTop

/-- `x` is *distributionally irregular* for `A`: there are sets `E', F' ⊆ ℕ` of upper density one with
`A^j x → 0` as `j → ∞` in `E'` and `‖A^j x‖ → ∞` as `j → ∞` in `F'` (§8.c). -/
def DistIrregular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X →L[ℂ] X) (x : X) :
    Prop :=
  ∃ E' F' : Set ℕ, upperDensity E' = 1 ∧ upperDensity F' = 1 ∧
    Tendsto (fun j => (A ^ j) x) (atTop ⊓ 𝓟 E') (𝓝 0) ∧
    Tendsto (fun j => ‖(A ^ j) x‖) (atTop ⊓ 𝓟 F') atTop

/-- The density computation of the proof of Corollary 8.4: if `E` contains the intervals
`[k_n, (M_n - 1) k_n]` for `n` in an infinite set `𝔑`, with `k_n ≥ 1` and `M_n → ∞` along `𝔑`, then
`E` has upper density one. -/
theorem upperDensity_eq_one (E : Set ℕ) (𝔑 : Set ℕ) (h𝔑 : 𝔑.Infinite) (k M : ℕ → ℕ)
    (hk : ∀ n ∈ 𝔑, 1 ≤ k n) (hM : Tendsto M (atTop ⊓ 𝓟 𝔑) atTop)
    (hE : ∀ n ∈ 𝔑, ∀ j, k n ≤ j → j ≤ (M n - 1) * k n → j ∈ E) : upperDensity E = 1 := by
  haveI : NeBot (atTop ⊓ 𝓟 𝔑) :=
    frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 h𝔑)
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  rw [upperDensity]
  set f : ℕ → ℝ := fun L => ((E ∩ Set.Icc 1 L).ncard : ℝ) / L with hf
  have hIcc : ∀ a b : ℕ, (Set.Icc a b).ncard = b + 1 - a := fun a b => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  have hf1 : ∀ L, f L ≤ 1 := by
    intro L
    have h1 : (E ∩ Set.Icc 1 L).ncard ≤ L :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 L)).trans
        (by rw [hIcc]; omega)
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [hf]
    · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      rw [hf, div_le_one hL']
      exact_mod_cast h1
  have hf0 : ∀ L, 0 ≤ f L := fun L => by positivity
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of ⟨1, hf1⟩
  refine le_antisymm (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hf0)
    (Eventually.of_forall hf1)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hfreq : ∃ᶠ L in atTop, 1 - ε ≤ f L := by
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨B, hB⟩ := exists_nat_ge (1 / ε + 2)
    obtain ⟨n, hn, hn𝔑⟩ := ((hM.eventually_ge_atTop (max (N + 2) B)).and hmem).exists
    have hk := hk n hn𝔑
    obtain ⟨a, ha⟩ : ∃ a, M n = a + 1 := ⟨M n - 1, by have := le_max_left (N + 2) B; omega⟩
    have haN : N + 1 ≤ a := by have := le_max_left (N + 2) B; omega
    have haB : 1 / ε + 1 ≤ a := by
      have h1 : (B : ℝ) ≤ M n := by exact_mod_cast (le_max_right (N + 2) B).trans hn
      rw [ha] at h1; push_cast at h1; linarith
    have ha0 : (0 : ℝ) < a := by have := one_div_pos.2 hε; linarith
    have hk0 : (0 : ℝ) < k n := by exact_mod_cast hk
    refine ⟨a * k n, ?_, ?_⟩
    · calc N ≤ a * 1 := by omega
        _ ≤ a * k n := Nat.mul_le_mul_left _ hk
    · have hsub : Set.Icc (k n) (a * k n) ⊆ E ∩ Set.Icc 1 (a * k n) := by
        intro j hj
        refine ⟨hE n hn𝔑 j hj.1 (by rw [ha, Nat.add_sub_cancel]; exact hj.2), hk.trans hj.1, hj.2⟩
      have h1 := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (a * k n)).inter_of_right E)
      rw [hIcc] at h1
      have h2 : a * k n - k n ≤ (E ∩ Set.Icc 1 (a * k n)).ncard := by omega
      have h3 : ((a * k n - k n : ℕ) : ℝ) = a * k n - k n := by
        rw [Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega))]; push_cast; ring
      have h4 : (a : ℝ) * k n - k n ≤ ((E ∩ Set.Icc 1 (a * k n)).ncard : ℝ) := by
        rw [← h3]; exact_mod_cast h2
      simp only [hf]
      rw [le_div_iff₀ (by push_cast; positivity)]
      push_cast
      have h5 : 1 ≤ ε * a := by
        have : 1 / ε ≤ a := by linarith
        rw [div_le_iff₀ hε] at this
        linarith
      nlinarith
  have := le_limsup_of_frequently_le hfreq hbdd
  linarith

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- `E` and `F` are disjoint (Corollary 8.4). -/
theorem Returns.disjoint_E_F (R : 𝔗.Returns) : Disjoint R.E R.F := by
  rw [Set.disjoint_left]
  intro j hj hj'
  simp only [Returns.E, Returns.F, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hj hj'
  obtain ⟨n, hn, hjn⟩ := hj
  obtain ⟨n', hn', hjn'⟩ := hj'
  have hne : n ≠ n' := by
    rintro rfl
    simp only [IsFwd, IsAdj] at hn hn'
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.1 (R.I_disjoint (Or.inr hn') (Or.inl hn) h) hjn hjn'
  · exact Set.disjoint_left.1 (R.I_disjoint (Or.inl hn) (Or.inr hn') h) hjn' hjn

/-- `E` and `F` have upper density one (Corollary 8.4). -/
theorem Returns.upperDensity_E_F (R : 𝔗.Returns) : upperDensity R.E = 1 ∧ upperDensity R.F = 1 := by
  constructor
  · refine upperDensity_eq_one R.E {n | IsFwd n} infinite_isFwd R.k id
      (fun n hn => R.k_pos (Or.inl hn)) (tendsto_id.mono_left inf_le_left) fun n hn j h1 h2 => ?_
    exact Set.mem_iUnion₂.2 ⟨n, hn, h1, h2⟩
  · refine upperDensity_eq_one R.F {n | IsAdj n} infinite_isAdj R.k id
      (fun n hn => R.k_pos (Or.inr hn)) (tendsto_id.mono_left inf_le_left) fun n hn j h1 h2 => ?_
    exact Set.mem_iUnion₂.2 ⟨n, hn, h1, h2⟩

/-- As `j → ∞` in a union of intervals `I_n`, `n ∈ P`, the level `n` of `j` tends to infinity. -/
theorem Returns.eventually_level (R : 𝔗.Returns) (P : ℕ → Prop) (Q : ℕ → Prop)
    (hQ : ∀ᶠ n in atTop, Q n) :
    ∀ᶠ j in atTop ⊓ 𝓟 (⋃ n ∈ {n | P n}, R.I n), ∃ n, P n ∧ j ∈ R.I n ∧ Q n := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hQ
  refine eventually_inf_principal.2 ?_
  filter_upwards [eventually_gt_atTop (∑ n ∈ Finset.range N1, n * R.k n)] with j hj hjE
  obtain ⟨n, hn, hjn⟩ := Set.mem_iUnion₂.1 hjE
  refine ⟨n, hn, hjn, hN1 n ?_⟩
  by_contra hlt
  have h1 : n * R.k n ≤ ∑ n ∈ Finset.range N1, n * R.k n :=
    Finset.single_le_sum (f := fun n => n * R.k n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (not_le.1 hlt))
  have h2 : (n - 1) * R.k n ≤ n * R.k n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h3 := hjn.2
  omega

theorem Returns.tendsto_zero_of_le (R : 𝔗.Returns) (P : ℕ → Prop) (f b : ℕ → ℝ) (N : ℕ)
    (hf : ∀ j, 0 ≤ f j) (h : ∀ n, P n → N ≤ n → ∀ j ∈ R.I n, f j ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto f (atTop ⊓ 𝓟 (⋃ n ∈ {n | P n}, R.I n)) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => lt_of_lt_of_le ha (hf j),
    fun a ha => ?_⟩
  filter_upwards [R.eventually_level P (fun n => N ≤ n ∧ b n < a)
    ((eventually_ge_atTop N).and (hb.eventually (eventually_lt_nhds ha)))] with j hj
  obtain ⟨n, hn, hjn, hNn, hbn⟩ := hj
  exact (h n hn hNn j hjn).trans_lt hbn

theorem Returns.tendsto_atTop_of_le (R : 𝔗.Returns) (P : ℕ → Prop) (f b : ℕ → ℝ) (N : ℕ)
    (h : ∀ n, P n → N ≤ n → ∀ j ∈ R.I n, b n ≤ f j) (hb : Tendsto b atTop atTop) :
    Tendsto f (atTop ⊓ 𝓟 (⋃ n ∈ {n | P n}, R.I n)) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [R.eventually_level P (fun n => N ≤ n ∧ B ≤ b n)
    ((eventually_ge_atTop N).and (hb.eventually_ge_atTop B))] with j hj
  obtain ⟨n, hn, hjn, hNn, hbn⟩ := hj
  exact hbn.trans (h n hn hNn j hjn)

/-- **Corollary 8.4** (`cor:opposite-density-sets`): `E` and `F` are disjoint sets of upper density
one, and for every non-zero `x ∈ 𝒟 = ⋃_n ι_n K_n`:
`‖T^j x‖ → 0`, `‖(T†)^j x‖ → ∞` as `j → ∞` in `E`, and
`‖T^j x‖ → ∞`, `‖(T†)^j x‖ → 0` as `j → ∞` in `F`. -/
theorem IsLimitOp.opposite_density_sets (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (R : 𝔗.Returns) :
    Disjoint R.E R.F ∧ upperDensity R.E = 1 ∧ upperDensity R.F = 1 ∧
    ∀ x ∈ dom ι, x ≠ 0 →
      Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 R.E) (𝓝 0) ∧
      Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 R.E) atTop ∧
      Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 R.F) atTop ∧
      Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 R.F) (𝓝 0) := by
  refine ⟨R.disjoint_E_F, R.upperDensity_E_F.1, R.upperDensity_E_F.2, fun x hx hx0 => ?_⟩
  obtain ⟨N, hN⟩ := mem_dom hι hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hb0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * ‖x‖) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).mul_const ‖x‖
    simpa using this
  have hbT : Tendsto (fun n : ℕ => ((n : ℝ) - 1) * ‖x‖) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).atTop_mul_const hxn
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine R.tendsto_zero_of_le IsFwd _ _ N (fun _ => norm_nonneg _) (fun n hn hNn j hj => ?_) hb0
    obtain ⟨u, rfl⟩ := hN n hNn
    simpa only [LinearIsometry.norm_map] using (hT.returns_fwd hι R hn u hj).1
  · refine R.tendsto_atTop_of_le IsFwd _ _ N (fun n hn hNn j hj => ?_) hbT
    obtain ⟨u, rfl⟩ := hN n hNn
    simpa only [LinearIsometry.norm_map] using (hT.returns_fwd hι R hn u hj).2
  · refine R.tendsto_atTop_of_le IsAdj _ _ N (fun n hn hNn j hj => ?_) hbT
    obtain ⟨u, rfl⟩ := hN n hNn
    simpa only [LinearIsometry.norm_map] using (hT.returns_adj hι R hn u hj).2
  · refine R.tendsto_zero_of_le IsAdj _ _ N (fun _ => norm_nonneg _) (fun n hn hNn j hj => ?_) hb0
    obtain ⟨u, rfl⟩ := hN n hNn
    simpa only [LinearIsometry.norm_map] using (hT.returns_adj hι R hn u hj).1

/-- **Corollary 8.4**, "in particular": every non-zero vector of `𝒟` is distributionally irregular for
`T` and for `T†`. -/
theorem IsLimitOp.distIrregular (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (R : 𝔗.Returns)
    {x : H} (hx : x ∈ dom ι) (hx0 : x ≠ 0) :
    DistIrregular T x ∧ DistIrregular (adjoint T) x := by
  obtain ⟨-, hE, hF, h⟩ := hT.opposite_density_sets hι R
  obtain ⟨h1, h2, h3, h4⟩ := h x hx hx0
  exact ⟨⟨R.E, R.F, hE, hF, tendsto_zero_iff_norm_tendsto_zero.2 h1, h3⟩,
    ⟨R.F, R.E, hF, hE, tendsto_zero_iff_norm_tendsto_zero.2 h4, h2⟩⟩

end Tower

end Subset
