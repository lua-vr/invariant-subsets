/-
Auxiliary material for §2 "Row grids" of `subset.tex`:

* the constants of a block (§2.a): the coordinate functionals `Subset.coord t e i` (`ℓ_i`) of the cyclic
  basis `e, te, …, t^{d-1}e`, the constants `Subset.κ t e = Σ ‖ℓ_i‖`, `Subset.κ' t e = Σ ‖t^i e‖`,
  and the remark `‖A t^i e‖ ≤ C` for all `i < d` implies `‖A‖ ≤ κ C` (`IsBlock.norm_le_κ_mul`);
* `Subset.psum l a f = Σ_{j ≤ l} a_j • f j` (the combinations in the recursion heads);
* `Subset.lowB t τ = max{1 + τ, max_{k<d} ‖t^k‖}` (the constant `B` of Lemma 2.2);
* tools for `Subset.traceNorm` (the nuclear-norm definition of `‖·‖₁`).
-/

import Subset.Defs
import Hyp.Tools

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-! ### The constants of a block (§2.a) -/

section Block

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K}

local notation "d" => Module.finrank ℂ K

/-- In a block, `t ^ d = 0` (`d = dim K`). -/
theorem IsBlock.pow_finrank (h : IsBlock t e) : t ^ d = 0 := by
  have h1 : IsNilpotent (t : K →ₗ[ℂ] K) := by
    obtain ⟨n, hn⟩ := h.nilpotent
    refine ⟨n, ?_⟩
    have := congrArg (fun f : K →L[ℂ] K => (f : K →ₗ[ℂ] K)) hn
    simpa using this
  have h2 := IsNilpotent.charpoly_eq_X_pow_finrank h1
  have h3 := LinearMap.aeval_self_charpoly (t : K →ₗ[ℂ] K)
  rw [h2, map_pow, aeval_X] at h3
  have h5 : ∀ (n : ℕ) (w : K), ((t : K →ₗ[ℂ] K) ^ n) w = (t ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [pow_succ, pow_succ]
      exact ih (t w)
  ext v
  rw [← h5, h3]
  rfl

/-- The vectors `e, te, …, t^{d-1}e` span `K`. -/
theorem IsBlock.span_pow (h : IsBlock t e) :
    Submodule.span ℂ (Set.range fun a : Fin d => (t ^ (a : ℕ)) e) = ⊤ :=
  IspMinimal.span_pow_of_cyclic h.pow_finrank h.cyclic

/-- The cyclic basis `e, te, …, t^{d-1}e` of a block. -/
def IsBlock.basis (h : IsBlock t e) : Basis (Fin d) ℂ K :=
  basisOfTopLeSpanOfCardEqFinrank (fun a : Fin d => (t ^ (a : ℕ)) e) h.span_pow.ge
    (by rw [Fintype.card_fin])

theorem IsBlock.basis_apply (h : IsBlock t e) (a : Fin d) : h.basis a = (t ^ (a : ℕ)) e := by
  rw [IsBlock.basis, coe_basisOfTopLeSpanOfCardEqFinrank]

open Classical in
/-- The coordinate functional `ℓ_i` of the cyclic basis `e, te, …, t^{d-1}e` of a block (§2.a):
`v = Σ_{i<d} ℓ_i(v) t^i e`. (Junk value `0` if `(K, t, e)` is not a block or `i ≥ d`.) -/
def coord (t : K →L[ℂ] K) (e : K) (i : ℕ) : K →L[ℂ] ℂ :=
  if h : IsBlock t e ∧ i < d then LinearMap.toContinuousLinearMap (h.1.basis.coord ⟨i, h.2⟩) else 0

theorem IsBlock.coord_eq (h : IsBlock t e) (i : Fin d) (v : K) :
    coord t e i v = h.basis.repr v i := by
  rw [coord, dif_pos ⟨h, i.2⟩]
  rfl

theorem coord_eq_zero_of_le {i : ℕ} (hi : d ≤ i) : coord t e i = 0 := by
  rw [coord, dif_neg (fun h => absurd h.2 (not_lt.2 hi))]

attribute [irreducible] coord

/-- `v = Σ_{i<d} ℓ_i(v) t^i e`. -/
theorem IsBlock.sum_coord (h : IsBlock t e) (v : K) :
    ∑ i : Fin d, coord t e i v • (t ^ (i : ℕ)) e = v := by
  simp only [h.coord_eq, ← h.basis_apply]
  exact h.basis.sum_repr v

/-- `ℓ_l(t^i e) = δ_{il}`. -/
theorem IsBlock.coord_pow (h : IsBlock t e) (i l : Fin d) :
    coord t e l ((t ^ (i : ℕ)) e) = if i = l then 1 else 0 := by
  rw [h.coord_eq, ← h.basis_apply, Basis.repr_self, Finsupp.single_apply]

/-- The top coordinate `ℓ_{d-1}` on the cyclic basis. -/
theorem IsBlock.top_pow (h : IsBlock t e) (i : ℕ) (hi : i < d) :
    coord t e (d - 1) ((t ^ i) e) = if i + 1 = d then 1 else 0 := by
  have h1 := h.coord_pow ⟨i, hi⟩ ⟨d - 1, by omega⟩
  simp only [Fin.mk.injEq] at h1
  rw [h1]
  by_cases h2 : i + 1 = d
  · rw [if_pos h2, if_pos (by omega)]
  · rw [if_neg h2, if_neg (by omega)]

variable (t e) in
set_option doc.verso true in
/-- Let $`(K, t, e)` be a block of dimension $`d`, and let $`\xi_0, \ldots, \xi_{d-1}` be the
coordinate functionals of the basis $`e, te, \ldots, t^{d-1}e`, so that
$`v = \sum_{i<d}\xi_i(v)\,t^ie`. The _constants of the block_ are
$`\kappa = \sum_{i<d}\|\xi_i\|` and $`\kappa' = \sum_{i<d}\|t^ie\|`.

In Lean, $`\kappa'` is the next definition. -/
@[blueprint "def:block-constants"]
def κ : ℝ := ∑ i : Fin d, ‖coord t e i‖

variable (t e) in
/-- The constant `κ' = Σ_{i<d} ‖t^i e‖` of a block (§2.a). -/
def κ' : ℝ := ∑ i : Fin d, ‖(t ^ (i : ℕ)) e‖

theorem κ_nonneg : 0 ≤ κ t e := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem κ'_nonneg : 0 ≤ κ' t e := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_coord_le_κ (i : ℕ) : ‖coord t e i‖ ≤ κ t e := by
  by_cases hi : i < d
  · have h := Finset.single_le_sum (f := fun l : Fin d => ‖coord t e l‖) (s := Finset.univ)
      (fun l _ => norm_nonneg (coord t e l)) (Finset.mem_univ (⟨i, hi⟩ : Fin d))
    exact h
  · rw [coord_eq_zero_of_le (not_lt.1 hi), norm_zero]
    exact κ_nonneg

theorem sum_norm_coord_le (v : K) : ∑ l : Fin d, ‖coord t e l v‖ ≤ κ t e * ‖v‖ := by
  rw [κ, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => (coord t e l).le_opNorm v

theorem IsBlock.norm_pow_e_le (h : IsBlock t e) (i : ℕ) : ‖(t ^ i) e‖ ≤ κ' t e := by
  by_cases hi : i < d
  · exact Finset.single_le_sum (f := fun l : Fin d => ‖(t ^ (l : ℕ)) e‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin d))
  · rw [pow_eq_zero_of_le (not_lt.1 hi) h.pow_finrank]
    simpa using κ'_nonneg

/-- §2.a, the remark after the definition of `κ, κ'`: if `‖A t^i e‖ ≤ C` for all `i < d`, then
`‖A‖ ≤ κ C`. (Stated for bounded operators from `K` into any normed space.) -/
theorem IsBlock.norm_le_κ_mul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (h : IsBlock t e) (A : K →L[ℂ] F) (C : ℝ) (hA : ∀ i, i < d → ‖A ((t ^ i) e)‖ ≤ C) :
    ‖A‖ ≤ κ t e * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0 h.finrank_pos)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg κ_nonneg hC) fun v => ?_
  conv_lhs => rw [← h.sum_coord v, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin d, ‖A (coord t e i v • (t ^ (i : ℕ)) e)‖
      ≤ ∑ i : Fin d, ‖coord t e i v‖ * C := Finset.sum_le_sum fun i _ => by
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hA i i.2) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖coord t e i v‖) * C := by rw [Finset.sum_mul]
    _ ≤ κ t e * ‖v‖ * C := mul_le_mul_of_nonneg_right (sum_norm_coord_le v) hC
    _ = κ t e * C * ‖v‖ := by ring

variable (t) in
/-- The constant `B = max{1 + τ, max_{0 ≤ k < d} ‖t^k‖}` of Lemma 2.2 (`lem:low-power`). -/
def lowB (τ : ℝ) : ℝ := max (1 + τ) (⨆ k : Fin d, ‖t ^ (k : ℕ)‖)

theorem le_lowB (τ : ℝ) : 1 + τ ≤ lowB t τ := le_max_left _ _

theorem norm_pow_le_lowB (τ : ℝ) {k : ℕ} (hk : k < d) : ‖t ^ k‖ ≤ lowB t τ :=
  le_trans (le_ciSup (f := fun k : Fin d => ‖t ^ (k : ℕ)‖) (Finite.bddAbove_range _) ⟨k, hk⟩)
    (le_max_right _ _)

/-- In a block all powers of `t` are bounded by `B` (as `t^d = 0`), if `τ ≥ -1`. -/
theorem IsBlock.norm_pow_le_lowB (h : IsBlock t e) {τ : ℝ} (hτ : -1 ≤ τ) (k : ℕ) :
    ‖t ^ k‖ ≤ lowB t τ := by
  by_cases hk : k < d
  · exact Subset.norm_pow_le_lowB τ hk
  · rw [pow_eq_zero_of_le (not_lt.1 hk) h.pow_finrank, norm_zero]
    exact le_trans (by linarith) (le_lowB τ)

end Block

/-! ### Combinations with the coefficients of a polynomial -/

section Psum

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The combination `Σ_{j=0}^{l} a_j • f j` of the values of `f` with the coefficients of the
polynomial `a(z) = Σ_j a_j z^j` (as in the recursion heads, eq. (2.1) of `subset.tex`). -/
def psum (l : ℕ) (a : ℂ[X]) (f : ℕ → E) : E := ∑ j ∈ Finset.range (l + 1), a.coeff j • f j

theorem psum_congr (l : ℕ) (a : ℂ[X]) {f g : ℕ → E} (h : ∀ j, j ≤ l → f j = g j) :
    psum l a f = psum l a g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

theorem psum_zero (l : ℕ) (a : ℂ[X]) : psum l a (fun _ => (0 : E)) = 0 := by
  simp [psum]

theorem psum_sub (l : ℕ) (a : ℂ[X]) (f g : ℕ → E) :
    psum l a (fun k => f k - g k) = psum l a f - psum l a g := by
  simp only [psum, smul_sub, Finset.sum_sub_distrib]

theorem psum_smul (l : ℕ) (a : ℂ[X]) (c : ℂ) (f : ℕ → E) :
    psum l a (fun k => c • f k) = c • psum l a f := by
  simp only [psum, Finset.smul_sum, smul_comm c]

theorem map_psum {F : Type*} [AddCommGroup F] [Module ℂ F] {G : Type*} [FunLike G E F]
    [LinearMapClass G ℂ E F] (L : G) (l : ℕ) (a : ℂ[X]) (f : ℕ → E) :
    L (psum l a f) = psum l a (fun k => L (f k)) := by
  simp only [psum, map_sum, map_smul]

/-- If `deg a ≤ l`, the sum may be taken over any longer range. -/
theorem psum_eq_of_natDegree_le {l m : ℕ} {a : ℂ[X]} (ha : a.natDegree ≤ l) (hm : l ≤ m)
    (f : ℕ → E) : psum m a f = psum l a f := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

end Psum

/-- A partial sum of the moduli of the coefficients is at most `|a|₁`. -/
theorem sum_norm_coeff_le_l1 (a : ℂ[X]) (s : Finset ℕ) : ∑ j ∈ s, ‖a.coeff j‖ ≤ l1 a := by
  classical
  have h1 : ∑ j ∈ s, ‖a.coeff j‖ = ∑ j ∈ s ∩ a.support, ‖a.coeff j‖ := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun j hj hj' => ?_
    have : j ∉ a.support := fun h => hj' (Finset.mem_inter.2 ⟨hj, h⟩)
    rw [Polynomial.notMem_support_iff.1 this, norm_zero]
  rw [h1, IspMinimal.l1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _

theorem norm_psum_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (l : ℕ) (a : ℂ[X])
    (f : ℕ → E) {B : ℝ} (hB : ∀ j, j ≤ l → ‖f j‖ ≤ B) : ‖psum l a f‖ ≤ l1 a * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le l))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (l + 1), ‖a.coeff j • f j‖
      ≤ ∑ j ∈ Finset.range (l + 1), ‖a.coeff j‖ * B := Finset.sum_le_sum fun j hj => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hB j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
          (norm_nonneg _)
    _ = (∑ j ∈ Finset.range (l + 1), ‖a.coeff j‖) * B := by rw [Finset.sum_mul]
    _ ≤ l1 a * B := mul_le_mul_of_nonneg_right (sum_norm_coeff_le_l1 a _) hB0

/-! ### The trace norm -/

section Trace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem rankOne_apply (u y x : K) : rankOne u y x = ⟪y, x⟫_ℂ • u := rfl

theorem norm_rankOne_le (u y : K) : ‖rankOne u y‖ ≤ ‖u‖ * ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x => ?_
  rw [rankOne_apply, norm_smul]
  calc ‖⟪y, x⟫_ℂ‖ * ‖u‖ ≤ ‖y‖ * ‖x‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm y x) (norm_nonneg _)
    _ = ‖u‖ * ‖y‖ * ‖x‖ := by ring

/-- The range of a rank-one operator. -/
theorem rankOne_mem_span (u y x : K) : rankOne u y x ∈ Submodule.span ℂ {u} := by
  rw [rankOne_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem traceNorm_set_bddBelow (C : K →L[ℂ] K) :
    BddBelow {s : ℝ | ∃ (n : ℕ) (u y : Fin n → K),
      C = ∑ i, rankOne (u i) (y i) ∧ s = ∑ i, ‖u i‖ * ‖y i‖} := by
  refine ⟨0, ?_⟩
  rintro s ⟨n, u, y, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem traceNorm_nonneg (C : K →L[ℂ] K) : 0 ≤ traceNorm C := by
  refine Real.sInf_nonneg ?_
  rintro s ⟨n, u, y, -, rfl⟩
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- If `C` is a finite sum of rank-one operators `⟨·, y i⟩ u i`, then `‖C‖₁ ≤ Σ ‖u i‖ ‖y i‖`. -/
theorem traceNorm_le_of_eq_sum {ι : Type*} (s : Finset ι) (u y : ι → K) (C : K →L[ℂ] K)
    (hC : C = ∑ i ∈ s, rankOne (u i) (y i)) : traceNorm C ≤ ∑ i ∈ s, ‖u i‖ * ‖y i‖ := by
  refine csInf_le (traceNorm_set_bddBelow C) ?_
  refine ⟨s.card, fun k => u (s.equivFin.symm k), fun k => y (s.equivFin.symm k), ?_, ?_⟩
  · rw [hC, ← Finset.sum_coe_sort s (fun i => rankOne (u i) (y i))]
    exact (Equiv.sum_comp s.equivFin.symm (fun i : s => rankOne (u i) (y i))).symm
  · rw [← Finset.sum_coe_sort s (fun i => ‖u i‖ * ‖y i‖)]
    exact (Equiv.sum_comp s.equivFin.symm (fun i : s => ‖u i‖ * ‖y i‖)).symm

/-- `‖C‖ ≤ ‖C‖₁` for an operator of finite rank (given as a finite sum of rank-one operators). -/
theorem norm_le_traceNorm {ι : Type*} (s : Finset ι) (u y : ι → K) (C : K →L[ℂ] K)
    (hC : C = ∑ i ∈ s, rankOne (u i) (y i)) : ‖C‖ ≤ traceNorm C := by
  refine le_csInf ?_ ?_
  · refine ⟨_, s.card, fun k => u (s.equivFin.symm k), fun k => y (s.equivFin.symm k), ?_, rfl⟩
    rw [hC, ← Finset.sum_coe_sort s (fun i => rankOne (u i) (y i))]
    exact (Equiv.sum_comp s.equivFin.symm (fun i : s => rankOne (u i) (y i))).symm
  · rintro r ⟨n, u', y', hC', rfl⟩
    rw [hC']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_rankOne_le _ _)

/-- The rank of a sum of `n` rank-one operators is at most `n`. -/
theorem finrank_range_le_of_eq_sum {ι : Type*} (s : Finset ι) (u y : ι → K) (C : K →L[ℂ] K)
    (hC : C = ∑ i ∈ s, rankOne (u i) (y i)) :
    finrank ℂ (LinearMap.range (C : K →ₗ[ℂ] K)) ≤ s.card := by
  classical
  have h1 : LinearMap.range (C : K →ₗ[ℂ] K) ≤ Submodule.span ℂ ((s.image u : Finset K) : Set K) := by
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hC, _root_.sum_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem u hi)))
  calc finrank ℂ (LinearMap.range (C : K →ₗ[ℂ] K))
      ≤ finrank ℂ (Submodule.span ℂ ((s.image u : Finset K) : Set K)) :=
        Submodule.finrank_mono h1
    _ ≤ (s.image u).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end Trace

end Subset
