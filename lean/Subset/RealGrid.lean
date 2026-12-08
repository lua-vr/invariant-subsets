/-
§9 of `subset.tex` (`sec:real`): the row-system operators of a grid are real.

If `σ` is a conjugation of `K` commuting with `t`, fixing `e` and the bases `G.u r`, and the
polynomials of the recursion heads have real coefficients, then `G.J r ∘ σ = conjE ∘ G.J r`, and
the operators `G.S`, `G.D` commute with the coordinatewise conjugation `conjE` (`Grid.S_conj`,
`Grid.D_conj`). Corollaries for `sepGrid` and `convGrid` with `σ = stdConj K`.
-/

import Subset.RealConj
import Subset.SepGrid
import Subset.ConvGrid

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open Hyp (tab tab_apply)

/-! ### Real vectors of `EuclideanSpace ℂ ι` -/

section Euclid

variable {ι : Type} [Fintype ι]

/-- A vector is real if it is fixed by the coordinatewise conjugation. -/
def IsRealE (x : EuclideanSpace ℂ ι) : Prop := conjE x = x

namespace IsRealE

variable {x y : EuclideanSpace ℂ ι}

theorem eq (h : IsRealE x) : conjE x = x := h

theorem zero : IsRealE (0 : EuclideanSpace ℂ ι) := isConj_conjE.map_zero

theorem add (hx : IsRealE x) (hy : IsRealE y) : IsRealE (x + y) := by
  rw [IsRealE, isConj_conjE.map_add, hx.eq, hy.eq]

theorem sub (hx : IsRealE x) (hy : IsRealE y) : IsRealE (x - y) := by
  rw [IsRealE, isConj_conjE.map_sub, hx.eq, hy.eq]

theorem smul {c : ℂ} (hc : conj c = c) (hx : IsRealE x) : IsRealE (c • x) := by
  rw [IsRealE, isConj_conjE.map_smul, hc, hx.eq]

theorem ofReal_smul (r : ℝ) (hx : IsRealE x) : IsRealE ((r : ℂ) • x) :=
  hx.smul (Complex.conj_ofReal r)

theorem sum {α : Type*} {s : Finset α} {f : α → EuclideanSpace ℂ ι}
    (h : ∀ i ∈ s, IsRealE (f i)) : IsRealE (∑ i ∈ s, f i) := by
  rw [IsRealE, isConj_conjE.map_sum]
  exact Finset.sum_congr rfl h

theorem psum (l : ℕ) {a : ℂ[X]} {f : ℕ → EuclideanSpace ℂ ι}
    (ha : ∀ k, conj (a.coeff k) = a.coeff k) (hf : ∀ k, IsRealE (f k)) :
    IsRealE (Subset.psum l a f) :=
  sum fun j _ => (hf j).smul (ha j)

theorem single [DecidableEq ι] (p : ι) (r : ℝ) : IsRealE (EuclideanSpace.single p (r : ℂ)) :=
  conjE_single p r

theorem single_one [DecidableEq ι] (p : ι) : IsRealE (EuclideanSpace.single p (1 : ℂ)) := by
  simpa using single p 1

end IsRealE

theorem conj_inv_ofReal (r : ℝ) : conj ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

/-- A table operator with real entries commutes with `conjE`. -/
theorem tab_conjE [DecidableEq ι] {ι' : Type} [Fintype ι'] (f : ι → EuclideanSpace ℂ ι')
    (hf : ∀ p, IsRealE (f p)) (x : EuclideanSpace ℂ ι) : tab f (conjE x) = conjE (tab f x) := by
  rw [tab_apply, tab_apply, isConj_conjE.map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [isConj_conjE.map_smul, conjE_apply, (hf p).eq]

end Euclid

/-! ### Grids -/

section GridSec

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

variable {t : K →L[ℂ] K} {e : K} {σ : K → K}

theorem conj_pow_e_fixed (ht : ∀ v, t (σ v) = σ (t v)) (he : σ e = e) (i : ℕ) :
    σ ((t ^ i) e) = (t ^ i) e := by
  induction i with
  | zero => simpa using he
  | succ i ih =>
    rw [pow_succ']
    change σ (t ((t ^ i) e)) = t ((t ^ i) e)
    rw [← ht, ih]

/-- The coordinates `ℓ_k` of a `σ`-fixed vector are real. -/
theorem conj_coord_of_fixed (hσ : IsConj σ) (ht : ∀ v, t (σ v) = σ (t v)) (he : σ e = e) (k : ℕ)
    {v : K} (hv : σ v = v) : conj (coord t e k v) = coord t e k v := by
  by_cases hb : IsBlock t e
  · by_cases hk : k < d
    · have h1 : σ v = ∑ i : Fin d, conj (coord t e i v) • (t ^ (i : ℕ)) e := by
        conv_lhs => rw [← hb.sum_coord v]
        rw [hσ.map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hσ.map_smul, conj_pow_e_fixed ht he]
      have h2 : coord t e k v = conj (coord t e k v) := by
        conv_lhs => rw [← hv, h1]
        rw [map_sum, Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
        · have := hb.coord_pow ⟨k, hk⟩ ⟨k, hk⟩
          dsimp only at this
          rw [map_smul, smul_eq_mul, this]; simp
        · intro i _ hi
          have := hb.coord_pow i ⟨k, hk⟩
          dsimp only at this
          rw [map_smul, smul_eq_mul, this]; simp [hi]
        · simp
      exact h2.symm
    · rw [coord_eq_zero_of_le (not_lt.1 hk)]
      simp
  · have : coord t e k = 0 := by
      unfold coord
      rw [dite_eq_right (fun h => hb h.1)]
    rw [this]
    simp

namespace Grid

variable (G : Grid t e)

theorem φ_real (r i : ℕ) : IsRealE (G.φ r i) := by
  unfold φ
  split_ifs
  · exact IsRealE.single_one _
  · exact IsRealE.zero

theorem g_real (r i : ℕ) : IsRealE (G.g r i) := (G.φ_real r i).ofReal_smul _

theorem gapD_real (r i : ℕ) : IsRealE (G.gapD r i) := by
  unfold gapD
  split_ifs
  · exact (G.φ_real _ _).ofReal_smul _
  · exact IsRealE.zero

/-- `J_r ∘ σ = conjE ∘ J_r` if `σ` fixes the basis `u r`. -/
theorem J_conj (hσ : IsConj σ) (hu : ∀ r i, σ (G.u r i) = G.u r i) (r : ℕ) (v : K) :
    G.J r (σ v) = conjE (G.J r v) := by
  rw [J_apply, J_apply, isConj_conjE.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ⟪G.u r i, σ v⟫_ℂ = conj ⟪G.u r i, v⟫_ℂ := by
    conv_lhs => rw [← hu r i]
    rw [hσ.inner_map, inner_conj_symm]
  rw [isConj_conjE.map_smul, (G.φ_real r i).eq, h1]

theorem Jₗᵢ_conj (hσ : IsConj σ) (hu : ∀ r i, σ (G.u r i) = G.u r i) {r : ℕ} (hr : r < G.rstar)
    (hd : d ≤ G.c) (v : K) : G.Jₗᵢ hr hd (σ v) = conjE (G.Jₗᵢ hr hd v) :=
  G.J_conj hσ hu r v

theorem J_real (hσ : IsConj σ) (hu : ∀ r i, σ (G.u r i) = G.u r i) (r : ℕ) {v : K}
    (hv : σ v = v) : IsRealE (G.J r v) := by
  unfold IsRealE
  rw [← G.J_conj hσ hu r v, hv]

variable {G}

/-- The hypotheses of realness of a grid. -/
structure RealHyp (G : Grid t e) (σ : K → K) : Prop where
  isConj : IsConj σ
  comm : ∀ v, t (σ v) = σ (t v)
  fix_e : σ e = e
  fix_u : ∀ r i, σ (G.u r i) = G.u r i
  coeff : ∀ r n a Γ, G.head r = .recur n a Γ → ∀ k, conj (a.coeff k) = a.coeff k

theorem rowv_real (H : RealHyp G σ) (prev : ℕ → G.E) (hp : ∀ i, IsRealE (prev i)) (r i : ℕ) :
    IsRealE (G.rowv prev r i) := by
  by_cases hr : r < G.rstar
  · rcases hk : G.head r with s | ⟨n, a, Γ⟩
    · rw [G.rowv_copy prev hr hk]
      split_ifs
      · exact (G.J_real H.isConj H.fix_u r (conj_pow_e_fixed H.comm H.fix_e i)).ofReal_smul s
      · exact G.g_real r i
    · rw [G.rowv_recur prev hr hk]
      split_ifs
      · exact (IsRealE.psum _ (H.coeff r n a Γ hk) fun k => hp _).add
          ((G.φ_real r i).ofReal_smul Γ)
      · exact G.g_real r i
  · rw [G.rowv_of_le prev (not_lt.1 hr)]
    exact IsRealE.zero

theorem h_real (H : RealHyp G σ) (r i : ℕ) : IsRealE (G.h r i) := by
  induction r generalizing i with
  | zero =>
    rw [Grid.h]
    exact rowv_real H _ (fun _ => IsRealE.zero) 0 i
  | succ r ih =>
    rw [Grid.h]
    exact rowv_real H _ ih (r + 1) i

theorem gapS_real (H : RealHyp G σ) (r i : ℕ) : IsRealE (G.gapS r i) := by
  unfold gapS
  split_ifs
  · exact (G.φ_real _ _).ofReal_smul _
  · exact (h_real H _ _).smul (conj_inv_ofReal _)

theorem recEnd_real (H : RealHyp G σ) {r n : ℕ} {a : ℂ[X]}
    (ha : ∀ k, conj (a.coeff k) = a.coeff k) : IsRealE (G.recEnd r n a) :=
  (G.g_real r n).sub (IsRealE.psum _ ha fun _ => h_real H _ _)

theorem tabS_real (H : RealHyp G σ) (p : Fin G.rstar × Fin G.c) : IsRealE (G.tabS p) := by
  rw [tabS]
  split
  next s hk =>
    split_ifs with h
    · have hfu := H.fix_u p.1 ⟨p.2, h⟩
      have htu : σ (t (G.u p.1 ⟨p.2, h⟩)) = t (G.u p.1 ⟨p.2, h⟩) := by rw [← H.comm, hfu]
      refine (G.J_real H.isConj H.fix_u _ htu).add ((G.g_real _ _).smul ?_)
      rw [map_div₀, conj_coord_of_fixed H.isConj H.comm H.fix_e _ hfu, Complex.conj_ofReal]
    · exact gapS_real H _ _
  next n a Γ hk =>
    split_ifs
    · exact G.φ_real _ _
    · exact (recEnd_real H (H.coeff _ _ _ _ hk)).smul (conj_inv_ofReal _)
    · exact gapS_real H _ _

theorem tabDf_real (p : Fin G.rstar × Fin G.c) : IsRealE (G.tabDf p) := by
  rw [tabDf]
  split
  · split_ifs
    · exact IsRealE.zero
    · exact G.gapD_real _ _
  · split_ifs
    · exact G.φ_real _ _
    · exact IsRealE.zero
    · exact G.gapD_real _ _

theorem tabD_real (H : RealHyp G σ) (p : Fin G.rstar × Fin G.c) : IsRealE (G.tabD p) := by
  rw [tabD]
  split
  · split_ifs with h
    · have htu : σ (t (G.u p.1 ⟨p.2, h⟩)) = t (G.u p.1 ⟨p.2, h⟩) := by
        rw [← H.comm, H.fix_u]
      exact G.J_real H.isConj H.fix_u _ htu
    · exact G.gapD_real _ _
  · exact tabDf_real p

variable (G)

/-- The operator `S` of a grid commutes with `conjE` (realness of `S`). -/
theorem S_conj (hσ : IsConj σ) (ht : ∀ v, t (σ v) = σ (t v)) (he : σ e = e)
    (hu : ∀ r i, σ (G.u r i) = G.u r i)
    (ha : ∀ r n a Γ, G.head r = .recur n a Γ → ∀ k, conj (a.coeff k) = a.coeff k) (x : G.E) :
    G.S (conjE x) = conjE (G.S x) :=
  tab_conjE _ (tabS_real ⟨hσ, ht, he, hu, ha⟩) x

/-- The operator `D` of a grid commutes with `conjE` (realness of `D`). -/
theorem D_conj (hσ : IsConj σ) (ht : ∀ v, t (σ v) = σ (t v)) (he : σ e = e)
    (hu : ∀ r i, σ (G.u r i) = G.u r i)
    (ha : ∀ r n a Γ, G.head r = .recur n a Γ → ∀ k, conj (a.coeff k) = a.coeff k) (x : G.E) :
    G.D (conjE x) = conjE (G.D x) :=
  tab_conjE _ (tabD_real ⟨hσ, ht, he, hu, ha⟩) x

end Grid

/-! ### The concrete grids -/

theorem conj_coeff_C_ofReal_mul (x : ℝ) {q : ℂ[X]} (hq : ∀ k, conj (q.coeff k) = q.coeff k)
    (k : ℕ) : conj ((C (x : ℂ) * q).coeff k) = (C (x : ℂ) * q).coeff k := by
  rw [coeff_C_mul, map_mul, Complex.conj_ofReal, hq]

theorem conj_coeff_X (k : ℕ) : conj ((X : ℂ[X]).coeff k) = (X : ℂ[X]).coeff k := by
  rw [coeff_X]
  split_ifs <;> simp

section Sep

variable {τ lam u : ℝ} {P : ℕ}

theorem sepGrid_fix_u (r : ℕ) (i : Fin d) :
    stdConj K ((sepGrid t e τ lam u P).u r i) = (sepGrid t e τ lam u P).u r i :=
  stdConj_basis K i

theorem sepGrid_coeff (r n : ℕ) (a : ℂ[X]) (Γ : ℝ)
    (hk : (sepGrid t e τ lam u P).head r = .recur n a Γ) (k : ℕ) :
    conj (a.coeff k) = a.coeff k := by
  change sepHead d lam u r = _ at hk
  unfold sepHead at hk
  split_ifs at hk <;> cases hk <;> exact conj_coeff_C_ofReal_mul _ conj_coeff_X k

theorem sepGrid_J_conj (r : ℕ) (v : K) :
    (sepGrid t e τ lam u P).J r (stdConj K v) = conjE ((sepGrid t e τ lam u P).J r v) :=
  Grid.J_conj _ (isConj_stdConj K) sepGrid_fix_u r v

theorem sepGrid_S_conj (ht : ∀ v, t (stdConj K v) = stdConj K (t v)) (he : stdConj K e = e)
    (x : (sepGrid t e τ lam u P).E) :
    (sepGrid t e τ lam u P).S (conjE x) = conjE ((sepGrid t e τ lam u P).S x) :=
  Grid.S_conj _ (isConj_stdConj K) ht he sepGrid_fix_u sepGrid_coeff x

theorem sepGrid_D_conj (ht : ∀ v, t (stdConj K v) = stdConj K (t v)) (he : stdConj K e = e)
    (x : (sepGrid t e τ lam u P).E) :
    (sepGrid t e τ lam u P).D (conjE x) = conjE ((sepGrid t e τ lam u P).D x) :=
  Grid.D_conj _ (isConj_stdConj K) ht he sepGrid_fix_u sepGrid_coeff x

end Sep

section Conv

variable {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

theorem convGrid_fix_u (r : ℕ) (i : Fin d) :
    stdConj K ((convGrid t e q ϑ τ Γ m γ c).u r i) = (convGrid t e q ϑ τ Γ m γ c).u r i :=
  stdConj_basis K i

theorem convGrid_coeff (hq : ∀ k, conj (q.coeff k) = q.coeff k) (r n : ℕ) (a : ℂ[X]) (Γ' : ℝ)
    (hk : (convGrid t e q ϑ τ Γ m γ c).head r = .recur n a Γ') (k : ℕ) :
    conj (a.coeff k) = a.coeff k := by
  cases r with
  | zero => cases hk
  | succ s =>
    change Head.recur d (C (convW m (s + 1) : ℂ) * q) (convG Γ ϑ (s + 1)) = _ at hk
    cases hk
    exact conj_coeff_C_ofReal_mul _ hq k

theorem convGrid_J_conj (r : ℕ) (v : K) :
    (convGrid t e q ϑ τ Γ m γ c).J r (stdConj K v) =
      conjE ((convGrid t e q ϑ τ Γ m γ c).J r v) :=
  Grid.J_conj _ (isConj_stdConj K) convGrid_fix_u r v

theorem convGrid_S_conj (hq : ∀ k, conj (q.coeff k) = q.coeff k)
    (ht : ∀ v, t (stdConj K v) = stdConj K (t v)) (he : stdConj K e = e)
    (x : (convGrid t e q ϑ τ Γ m γ c).E) :
    (convGrid t e q ϑ τ Γ m γ c).S (conjE x) = conjE ((convGrid t e q ϑ τ Γ m γ c).S x) :=
  Grid.S_conj _ (isConj_stdConj K) ht he convGrid_fix_u (convGrid_coeff hq) x

theorem convGrid_D_conj (hq : ∀ k, conj (q.coeff k) = q.coeff k)
    (ht : ∀ v, t (stdConj K v) = stdConj K (t v)) (he : stdConj K e = e)
    (x : (convGrid t e q ϑ τ Γ m γ c).E) :
    (convGrid t e q ϑ τ Γ m γ c).D (conjE x) = conjE ((convGrid t e q ϑ τ Γ m γ c).D x) :=
  Grid.D_conj _ (isConj_stdConj K) ht he convGrid_fix_u (convGrid_coeff hq) x

end Conv

end GridSec

end Subset
