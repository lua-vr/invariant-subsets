/-
Row systems: the common framework of the two step constructions.

Given a block `(K, t)` of size `d` with cyclic vector `e`, a *row system* `P` describes a space
`E = ℂ^(R × per)` (rows `r < R`, positions `i < per`, standard basis `φ r i`) and a nilpotent operator
`S` on `E` with a cyclic "chain" `hh r i` (`S (hh r i) = hh r (i+1)`, `S (hh r (per-1)) = hh (r+1) 0`).

Each row `r` is of one of two kinds:
* `copy sc`: positions `i < d` carry an isometric copy `ι r` of `K`, with chain vectors
  `hh r i = sc • ι r (t^i e)`;
* `shade n N Γ` (`n ≤ d`, `N` a polynomial): for `i < n`, `hh r i = Σ_k N_k • hh (r-1) (i+k) + Γ • φ r i`
  (written `psum N (fun k => hh (r-1) (i+k)) + Γ • φ r i`).
The remaining positions of every row are *gap* positions with `hh r i = ε_r ρ^i • φ r i`.

`S` is defined by its table on the standard basis; `S = D + (small)` where `D` is `t` on the copies and a
weighted shift (weights `1` or `ρ`) on the other coordinates.
-/

import Hyp.Tools

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

/-! ### Blocks with chosen data -/

section Blk

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A block $`(K, t)` of size $`d` with chosen data: a cyclic vector $`e`, so that
$`e, te, \dots, t^{d-1}e` is a basis of $`K` and $`t^d = 0`, an orthonormal basis $`(u_i)` of $`K`,
and the coordinate functionals $`c_l` of the basis $`(t^l e)`. -/
@[blueprint]
structure Blk (t : K →L[ℂ] K) (d : ℕ) where
  /-- the cyclic vector $`e` -/
  e : K
  /-- an orthonormal basis $`(u_i)_{i<d}` of $`K` -/
  u : OrthonormalBasis (Fin d) ℂ K
  /-- the coordinate functionals $`c_l` of the basis $`(t^l e)_{l<d}` -/
  cK : Fin d → (K →L[ℂ] ℂ)
  /-- $`t^d = 0` -/
  pow_zero : t ^ d = 0
  /-- $`v = \sum_l c_l(v)\, t^l e` -/
  repr : ∀ v : K, ∑ l : Fin d, cK l v • (t ^ (l : ℕ)) e = v
  /-- $`c_l(t^i e) = \delta_{il}` -/
  cK_pow : ∀ i l : Fin d, cK l ((t ^ (i : ℕ)) e) = if i = l then 1 else 0

theorem _root_.IspMinimal.IsBlock.nonempty_blk [FiniteDimensional ℂ K] {t : K →L[ℂ] K} {d : ℕ}
    (h : IsBlock t d) : Nonempty (Blk t d) := by
  have hfin : finrank ℂ K = d := h.finrank_eq
  have hT : t ^ d = 0 := h.pow_eq_zero
  obtain ⟨x0, hc, -⟩ := h
  have hspan := IspMinimal.span_pow_of_cyclic hT hc
  have hcard : Fintype.card (Fin d) = finrank ℂ K := by rw [hfin, Fintype.card_fin]
  obtain ⟨B, hB⟩ : ∃ B : Basis (Fin d) ℂ K, ∀ a : Fin d, B a = (t ^ (a : ℕ)) x0 :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun a => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  exact ⟨{
    e := x0
    u := (stdOrthonormalBasis ℂ K).reindex (finCongr hfin)
    cK := fun l => LinearMap.toContinuousLinearMap (B.coord l)
    pow_zero := hT
    repr := fun v => by
      simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, ← hB]
      exact B.sum_repr v
    cK_pow := fun i l => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, ← hB, Basis.repr_self,
        Finsupp.single_apply] }⟩

variable {t : K →L[ℂ] K} {d : ℕ} (b : Blk t d)

/-- The coefficient of `t^(d-1) e`. -/
def Blk.top : K →L[ℂ] ℂ := ∑ l : Fin d, if (l : ℕ) + 1 = d then b.cK l else 0

/-- `top` as a sum over the coordinates. -/
theorem Blk.top_apply' (v : K) :
    b.top v = ∑ l : Fin d, if (l : ℕ) + 1 = d then b.cK l v else 0 := by
  rw [Blk.top, _root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> rfl

theorem Blk.top_pow (i : ℕ) (hi : i < d) : b.top ((t ^ i) b.e) = if i + 1 = d then 1 else 0 := by
  rw [b.top_apply']
  by_cases h : i + 1 = d
  · rw [ite_eq_left h, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
    · rw [ite_eq_left h, b.cK_pow ⟨i, hi⟩ ⟨i, hi⟩, ite_eq_left rfl]
    · intro l _ hne
      rw [ite_eq_right]
      intro h'
      exact hne (Fin.ext (by simp only; omega))
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) + 1 = d
    · rw [ite_eq_left hl, b.cK_pow ⟨i, hi⟩ l, ite_eq_right]
      intro h'
      apply h
      rw [← hl, ← h']
    · rw [ite_eq_right hl]

theorem Blk.top_apply (v : K) (l : Fin d) (hl : (l : ℕ) + 1 = d) : b.top v = b.cK l v := by
  rw [b.top_apply', Finset.sum_eq_single l]
  · rw [ite_eq_left hl]
  · intro l' _ hne
    rw [ite_eq_right]
    intro h'
    exact hne (Fin.ext (by omega))
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- `t v = Σ_l c_l(v) t^(l+1) e`. -/
theorem Blk.t_apply (v : K) : t v = ∑ l : Fin d, b.cK l v • (t ^ ((l : ℕ) + 1)) b.e := by
  conv_lhs => rw [← b.repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, pow_succ']
  rfl

/-- A bound for the coordinates: `Σ_l |c_l(v)| ≤ κ ‖v‖`. -/
def Blk.κ : ℝ := ∑ l : Fin d, ‖b.cK l‖

theorem Blk.κ_nonneg : 0 ≤ b.κ :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem Blk.sum_norm_cK_le (v : K) : ∑ l : Fin d, ‖b.cK l v‖ ≤ b.κ * ‖v‖ := by
  rw [Blk.κ, Finset.sum_mul]
  exact Finset.sum_le_sum fun l _ => (b.cK l).le_opNorm v

theorem Blk.norm_top_le (v : K) : ‖b.top v‖ ≤ b.κ * ‖v‖ := by
  refine le_trans ?_ (b.sum_norm_cK_le v)
  rw [b.top_apply']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- A bound for the chain vectors of `K`: `‖t^i e‖ ≤ N`. -/
def Blk.N : ℝ := ∑ i : Fin d, ‖(t ^ (i : ℕ)) b.e‖

theorem Blk.N_nonneg : 0 ≤ b.N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem Blk.norm_pow_e_le (i : ℕ) : ‖(t ^ i) b.e‖ ≤ b.N := by
  by_cases hi : i < d
  · exact Finset.single_le_sum (f := fun l : Fin d => ‖(t ^ (l : ℕ)) b.e‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin d))
  · rw [pow_eq_zero_of_le (not_lt.1 hi) b.pow_zero]
    simpa using b.N_nonneg

end Blk

/-! ### Row systems -/

/-- The kind of a row of a row system: a *copy* row with scale $`\sigma > 0`, or a *shade* row with head
length $`n \le d`, a polynomial $`N \in \mathbb C[X]` and scale $`\Gamma > 0`. -/
@[blueprint]
inductive RowKind
  /-- a copy row with scale $`\sigma` -/
  | copy (sc : ℝ)
  /-- a shade row with head length $`n`, polynomial $`N` and scale $`\Gamma` -/
  | shade (n : ℕ) (N : ℂ[X]) (Γ : ℝ)

/-- Is the row a copy row? -/
def RowKind.isCopy : RowKind → Prop
  | .copy _ => True
  | .shade _ _ _ => False

instance : DecidablePred RowKind.isCopy := fun k => by
  cases k <;> simp only [RowKind.isCopy] <;> infer_instance

theorem RowKind.isCopy_iff (k : RowKind) : k.isCopy ↔ ∃ sc, k = .copy sc := by
  cases k <;> simp [RowKind.isCopy]

/-- A *row system*: a number of rows $`R`, a period $`\pi` (the length of a row), a kind for each
row $`r < R`, gap scales $`\varepsilon_r > 0` and a growth rate $`\rho \ge 1`. Its space is
$`E = \mathbb C^{R \times \pi}` with standard basis $`\varphi_{r,i}`. -/
@[blueprint]
structure Rows where
  /-- the number $`R` of rows -/
  R : ℕ
  /-- the period $`\pi`, the length of each row -/
  per : ℕ
  /-- the kind of each row -/
  kind : ℕ → RowKind
  /-- the gap scales $`\varepsilon_r` -/
  ε : ℕ → ℝ
  /-- the growth rate $`\rho` of the gaps -/
  ρ : ℝ

namespace Rows

variable (P : Rows)

/-- The head length of row `r` for a block of size `d`. -/
def hl (d r : ℕ) : ℕ :=
  match P.kind r with
  | .copy _ => d
  | .shade n _ _ => n

/-- The index set of the copy rows. -/
def copies : Finset ℕ := (Finset.range P.R).filter fun r => (P.kind r).isCopy

theorem mem_copies {r : ℕ} : r ∈ P.copies ↔ r < P.R ∧ ∃ sc, P.kind r = .copy sc := by
  simp [copies, RowKind.isCopy_iff]

/-- The conditions on a row system for a block of size $`d`: $`d \ge 1`, $`R \ge 1`, $`\pi \ge d + 2`,
row $`0` is a copy row, all scales are positive, a shade head of length $`n` with polynomial $`N`
has $`n \le d` and $`n + \deg N < \pi`, and $`\rho \ge 1`. -/
@[blueprint]
structure Valid (d : ℕ) : Prop where
  /-- $`d \ge 1` -/
  d_pos : 0 < d
  /-- $`R \ge 1` -/
  R_pos : 0 < P.R
  /-- $`\pi \ge d + 2` -/
  per_ge : d + 2 ≤ P.per
  /-- row $`0` is a copy row -/
  row0 : ∃ sc, P.kind 0 = .copy sc
  /-- the scales of the copy rows are positive -/
  copy_pos : ∀ r sc, P.kind r = .copy sc → 0 < sc
  /-- shade heads have length at most $`d`, fit with their polynomial into a row, and have positive
  scale -/
  shade_ok : ∀ r n N Γ, P.kind r = .shade n N Γ → n ≤ d ∧ n + N.natDegree < P.per ∧ 0 < Γ
  /-- the gap scales are positive -/
  ε_pos : ∀ r, 0 < P.ε r
  /-- $`\rho \ge 1` -/
  ρ_ge : 1 ≤ P.ρ

/-- The space of the row system. -/
abbrev E : Type := EuclideanSpace ℂ (Fin P.R × Fin P.per)

/-- The standard basis vector at row `r`, position `i` (zero if out of range). -/
def φ (r i : ℕ) : P.E :=
  if h : r < P.R ∧ i < P.per then EuclideanSpace.single (⟨r, h.1⟩, ⟨i, h.2⟩) (1 : ℂ) else 0

/-- The gap vector at `(r, i)`: `ε_r ρ^i • φ r i`. -/
def gapv (r i : ℕ) : P.E := ((P.ε r * P.ρ ^ i : ℝ) : ℂ) • P.φ r i

theorem φ_of_lt {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    P.φ r i = EuclideanSpace.single (⟨r, hr⟩, ⟨i, hi⟩) (1 : ℂ) := by
  rw [φ, dite_eq_left ⟨hr, hi⟩]

theorem φ_eq_zero {r i : ℕ} (h : ¬(r < P.R ∧ i < P.per)) : P.φ r i = 0 := by
  rw [φ, dite_eq_right h]

theorem inner_φ_φ (r i r' i' : ℕ) :
    ⟪P.φ r i, P.φ r' i'⟫_ℂ = if r = r' ∧ i = i' ∧ r < P.R ∧ i < P.per then 1 else 0 := by
  by_cases h : r < P.R ∧ i < P.per
  · by_cases h' : r' < P.R ∧ i' < P.per
    · rw [P.φ_of_lt h.1 h.2, P.φ_of_lt h'.1 h'.2, EuclideanSpace.inner_single_left, map_one,
        one_mul, PiLp.single_apply]
      by_cases he : r = r' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := he
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, h⟩]
      · rw [ite_eq_right, ite_eq_right (fun hh => he ⟨hh.1, hh.2.1⟩)]
        intro hh
        rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq] at hh
        exact he hh
    · rw [P.φ_eq_zero h', inner_zero_right, ite_eq_right]
      rintro ⟨rfl, rfl, h1, h2⟩
      exact h' ⟨h1, h2⟩
  · rw [P.φ_eq_zero h, inner_zero_left, ite_eq_right]
    rintro ⟨-, -, h1, h2⟩
    exact h ⟨h1, h2⟩

theorem norm_φ {r i : ℕ} (hr : r < P.R) (hi : i < P.per) : ‖P.φ r i‖ = 1 := by
  rw [P.φ_of_lt hr hi, PiLp.norm_single, norm_one]

theorem norm_φ_le (r i : ℕ) : ‖P.φ r i‖ ≤ 1 := by
  by_cases h : r < P.R ∧ i < P.per
  · exact (P.norm_φ h.1 h.2).le
  · rw [P.φ_eq_zero h, norm_zero]
    exact zero_le_one

/-- Coordinates: `x (r, i) = ⟪φ r i, x⟫`. -/
theorem inner_φ_left {r i : ℕ} (hr : r < P.R) (hi : i < P.per) (x : P.E) :
    ⟪P.φ r i, x⟫_ℂ = x (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [P.φ_of_lt hr hi, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Every vector is the combination of the standard basis vectors given by its coordinates. -/
theorem sum_smul_φ (x : P.E) : ∑ p : Fin P.R × Fin P.per, x p • P.φ p.1 p.2 = x := by
  have h1 : (ContinuousLinearMap.id ℂ P.E) x =
      tab (fun p => (ContinuousLinearMap.id ℂ P.E) (EuclideanSpace.single p (1 : ℂ))) x := by
    rw [← eq_tab]
  rw [tab_apply] at h1
  simp only [ContinuousLinearMap.id_apply] at h1
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [P.φ_of_lt p.1.2 p.2.2]

/-- The head length of a copy row. -/
theorem hl_copy {d r : ℕ} {sc : ℝ} (hk : P.kind r = .copy sc) : P.hl d r = d := by
  rw [hl, hk]

/-- The head length of a shade row. -/
theorem hl_shade {d r n : ℕ} {N : ℂ[X]} {Γ : ℝ} (hk : P.kind r = .shade n N Γ) :
    P.hl d r = n := by
  rw [hl, hk]

variable {P}

theorem Valid.per_pos {d : ℕ} (hP : P.Valid d) : 0 < P.per := by
  have := hP.per_ge
  omega

theorem Valid.d_lt_per {d : ℕ} (hP : P.Valid d) : d < P.per := by
  have := hP.per_ge
  omega

theorem Valid.hl_le {d : ℕ} (hP : P.Valid d) (r : ℕ) : P.hl d r ≤ d := by
  rcases hk : P.kind r with sc | ⟨n, N, Γ⟩
  · rw [P.hl_copy hk]
  · rw [P.hl_shade hk]
    exact (hP.shade_ok _ _ _ _ hk).1

/-- A shade row is not the first row. -/
theorem Valid.shade_pos {d : ℕ} (hP : P.Valid d) {r n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · obtain ⟨sc, h0⟩ := hP.row0
    rw [h0] at hk
    cases hk
  · exact h

theorem Valid.ρ_pos {d : ℕ} (hP : P.Valid d) : 0 < P.ρ :=
  lt_of_lt_of_le zero_lt_one hP.ρ_ge

theorem Valid.gap_pos {d : ℕ} (hP : P.Valid d) (r i : ℕ) : 0 < P.ε r * P.ρ ^ i :=
  mul_pos (hP.ε_pos r) (pow_pos hP.ρ_pos i)

theorem Valid.gap_ne {d : ℕ} (hP : P.Valid d) (r i : ℕ) : ((P.ε r * P.ρ ^ i : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hP.gap_pos r i).ne'

theorem Valid.copy_ne {d : ℕ} (hP : P.Valid d) {r : ℕ} {sc : ℝ} (hk : P.kind r = .copy sc) :
    (sc : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hP.copy_pos r sc hk).ne'

theorem Valid.shade_ne {d : ℕ} (hP : P.Valid d) {r n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) : (Γ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hP.shade_ok _ _ _ _ hk).2.2.ne'

variable (P)

/-- The value of the weighted shift at a gap position. -/
def gapD (r i : ℕ) : P.E := if i + 1 < P.per then (P.ρ : ℂ) • P.φ r (i + 1) else 0

/-- The table of the flat part `Df` of the main part `D`: a weighted shift, zero on the copies
(for a block of size `d`). -/
def tabDf (d : ℕ) (p : Fin P.R × Fin P.per) : P.E :=
  match P.kind p.1 with
  | .copy _ => if (p.2 : ℕ) < d then 0 else P.gapD p.1 p.2
  | .shade n _ _ =>
      if (p.2 : ℕ) + 1 < n then P.φ p.1 (p.2 + 1)
      else if (p.2 : ℕ) + 1 = n then 0 else P.gapD p.1 p.2

/-- The flat part of the main part: a weighted shift with weights `0`, `1`, `ρ`. -/
def Df (d : ℕ) : P.E →L[ℂ] P.E := tab (P.tabDf d)

end Rows

section Sys

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}
variable (b : Blk t d) (P : Rows)

/-- The copy of $`K` in row $`r`: the linear isometry $`\iota_r \colon K \to E` with
$`\iota_r u_i = \varphi_{r,i}` for $`i < d`. -/
@[blueprint]
def ι (r : ℕ) : K →L[ℂ] P.E := ∑ i : Fin d, (innerSL ℂ (b.u i)).smulRight (P.φ r i)

/-- The adjoint of `ι r`: `x ↦ Σ_i ⟪φ r i, x⟫ u_i`. -/
def ιa (r : ℕ) : P.E →L[ℂ] K := ∑ i : Fin d, (innerSL ℂ (P.φ r i)).smulRight (b.u i)

theorem ι_apply (r : ℕ) (v : K) : ι b P r v = ∑ i : Fin d, ⟪b.u i, v⟫_ℂ • P.φ r i := by
  rw [ι, _root_.sum_apply]
  rfl

theorem ιa_apply (r : ℕ) (x : P.E) : ιa b P r x = ∑ i : Fin d, ⟪P.φ r i, x⟫_ℂ • b.u i := by
  rw [ιa, _root_.sum_apply]
  rfl

theorem ι_u (r : ℕ) (i : Fin d) : ι b P r (b.u i) = P.φ r i := by
  rw [ι_apply, Finset.sum_eq_single i]
  · rw [b.u.inner_eq_ite, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [b.u.inner_eq_ite, ite_eq_right hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The coordinates of `ι r' v`. -/
theorem inner_φ_ι (r r' : ℕ) (i : Fin d) (v : K) :
    ⟪P.φ r i, ι b P r' v⟫_ℂ = if r = r' ∧ r < P.R ∧ (i : ℕ) < P.per then ⟪b.u i, v⟫_ℂ else 0 := by
  rw [ι_apply, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, P.inner_φ_φ]
    by_cases h : r = r' ∧ r < P.R ∧ (i : ℕ) < P.per
    · rw [ite_eq_left ⟨h.1, rfl, h.2⟩, ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.2⟩), ite_eq_right h, mul_zero]
  · intro j _ hj
    rw [inner_smul_right, P.inner_φ_φ, ite_eq_right, mul_zero]
    rintro ⟨-, h, -⟩
    exact hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `ι r' v` vanishes at the positions `≥ d`. -/
theorem inner_φ_ι_of_le (r r' : ℕ) {i : ℕ} (hi : d ≤ i) (v : K) :
    ⟪P.φ r i, ι b P r' v⟫_ℂ = 0 := by
  rw [ι_apply, inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_right, P.inner_φ_φ, ite_eq_right, mul_zero]
  rintro ⟨-, h, -⟩
  have := j.2
  omega

/-- adjointness -/
theorem inner_ι_left (r : ℕ) (v : K) (x : P.E) : ⟪ι b P r v, x⟫_ℂ = ⟪v, ιa b P r x⟫_ℂ := by
  rw [ι_apply, ιa_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem ιa_ι {r : ℕ} (hr : r < P.R) (hd : d ≤ P.per) (v : K) : ιa b P r (ι b P r v) = v := by
  rw [ιa_apply]
  conv_rhs => rw [← b.u.sum_repr' v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_φ_ι, ite_eq_left ⟨rfl, hr, lt_of_lt_of_le i.2 hd⟩]

theorem ιa_ι_of_ne {r r' : ℕ} (h : r ≠ r') (v : K) : ιa b P r (ι b P r' v) = 0 := by
  rw [ιa_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_φ_ι, ite_eq_right (fun h' => h h'.1), zero_smul]

theorem inner_ι_ι {r : ℕ} (hr : r < P.R) (hd : d ≤ P.per) (v w : K) :
    ⟪ι b P r v, ι b P r w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_ι_left, ιa_ι b P hr hd]

theorem inner_ι_ι_of_ne {r r' : ℕ} (h : r ≠ r') (v w : K) : ⟪ι b P r v, ι b P r' w⟫_ℂ = 0 := by
  rw [inner_ι_left, ιa_ι_of_ne b P h, inner_zero_right]

theorem norm_ι {r : ℕ} (hr : r < P.R) (hd : d ≤ P.per) (v : K) : ‖ι b P r v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, inner_ι_ι b P hr hd]

theorem norm_ι_le (r : ℕ) (v : K) : ‖ι b P r v‖ ≤ ‖v‖ := by
  have h2 : ⟪ι b P r v, ι b P r v⟫_ℂ =
      ((∑ i : Fin d, if r < P.R ∧ (i : ℕ) < P.per then ‖⟪b.u i, v⟫_ℂ‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [inner_ι_left, ιa_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_φ_ι]
    by_cases h : r < P.R ∧ (i : ℕ) < P.per
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h, ← inner_conj_symm v, Complex.mul_conj']
      push_cast
      rfl
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, zero_mul, Complex.ofReal_zero]
  have h3 : ‖ι b P r v‖ ^ 2 =
      ∑ i : Fin d, if r < P.R ∧ (i : ℕ) < P.per then ‖⟪b.u i, v⟫_ℂ‖ ^ 2 else 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, RCLike.re_to_complex, Complex.ofReal_re]
  have h4 : ‖ι b P r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h3, ← b.u.sum_sq_norm_inner_right v]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

theorem norm_ιa_le (r : ℕ) (x : P.E) : ‖ιa b P r x‖ ≤ ‖x‖ := by
  by_cases h0 : ιa b P r x = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  · have h1 : ‖ιa b P r x‖ * ‖ιa b P r x‖ ≤ ‖ιa b P r x‖ * ‖x‖ := by
      have h2 : ⟪ι b P r (ιa b P r x), x⟫_ℂ = ⟪ιa b P r x, ιa b P r x⟫_ℂ :=
        inner_ι_left b P r _ x
      have h3 : ‖⟪ι b P r (ιa b P r x), x⟫_ℂ‖ ≤ ‖ι b P r (ιa b P r x)‖ * ‖x‖ :=
        norm_inner_le_norm _ _
      rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (norm_ι_le b P r _) (norm_nonneg _))
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h0)

theorem ιa_φ {r i : ℕ} (hr : r < P.R) (hi : i < d) (hd : d ≤ P.per) :
    ιa b P r (P.φ r i) = b.u ⟨i, hi⟩ := by
  rw [ιa_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
  · rw [P.inner_φ_φ, ite_eq_left ⟨rfl, rfl, hr, lt_of_lt_of_le hi hd⟩, one_smul]
  · intro j _ hj
    rw [P.inner_φ_φ, ite_eq_right, zero_smul]
    rintro ⟨-, h, -⟩
    exact hj (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ιa_φ_eq_zero {r r' i : ℕ} (h : r ≠ r' ∨ d ≤ i) : ιa b P r (P.φ r' i) = 0 := by
  rw [ιa_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [P.inner_φ_φ, ite_eq_right, zero_smul]
  rintro ⟨h1, h2, -⟩
  rcases h with h | h
  · exact h h1
  · have := j.2
    omega

/-- `ι r` as a linear isometry. -/
def ιₗᵢ {r : ℕ} (hr : r < P.R) (hd : d ≤ P.per) : K →ₗᵢ[ℂ] P.E :=
  { (ι b P r : K →ₗ[ℂ] P.E) with norm_map' := fun v => norm_ι b P hr hd v }

@[simp] theorem ιₗᵢ_apply {r : ℕ} (hr : r < P.R) (hd : d ≤ P.per) (v : K) :
    ιₗᵢ b P hr hd v = ι b P r v := rfl

/-! ### The chain -/

/-- Row `r` of the chain, given the previous row. -/
def rowv (prev : ℕ → P.E) (r i : ℕ) : P.E :=
  if P.R ≤ r then 0 else
    match P.kind r with
    | .copy sc => if i < d then (sc : ℂ) • ι b P r ((t ^ i) b.e) else P.gapv r i
    | .shade n N Γ =>
        if i < n then psum N (fun k => prev (i + k)) + (Γ : ℂ) • P.φ r i else P.gapv r i

/-- The *chain* $`h_{r,i} \in E`, defined by recursion on the row $`r`:
* $`h_{r,i} = \sigma\,\iota_r(t^i e)` on the head $`i < d` of a copy row with scale $`\sigma`;
* $`h_{r,i} = \sum_k N_k\,h_{r-1,i+k} + \Gamma\,\varphi_{r,i}` on the head $`i < n` of a
  shade row with head length $`n`, polynomial $`N = \sum_k N_kX^k` and scale $`\Gamma`;
* $`h_{r,i} = \varepsilon_r \rho^i\,\varphi_{r,i}` at all other positions (the *gap*).

Modulo the rows before $`r`, the vectors $`h_{r,i}` form a basis of row $`r`. -/
@[blueprint]
def hh : ℕ → ℕ → P.E
  | 0 => rowv b P (fun _ => 0) 0
  | r + 1 => rowv b P (hh r) (r + 1)

/-- The chain in linear order: `ch (r * per + i) = hh r i`. -/
def ch (j : ℕ) : P.E := hh b P (j / P.per) (j % P.per)

theorem rowv_of_le (prev : ℕ → P.E) {r : ℕ} (hr : P.R ≤ r) (i : ℕ) : rowv b P prev r i = 0 := by
  rw [rowv, ite_eq_left hr]

theorem rowv_copy (prev : ℕ → P.E) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc)
    (i : ℕ) :
    rowv b P prev r i = if i < d then (sc : ℂ) • ι b P r ((t ^ i) b.e) else P.gapv r i := by
  rw [rowv, ite_eq_right (not_le.2 hr), hk]

theorem rowv_shade (prev : ℕ → P.E) {r : ℕ} (hr : r < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) (i : ℕ) :
    rowv b P prev r i =
      if i < n then psum N (fun k => prev (i + k)) + (Γ : ℂ) • P.φ r i else P.gapv r i := by
  rw [rowv, ite_eq_right (not_le.2 hr), hk]

theorem rowv_gap (prev : ℕ → P.E) {r : ℕ} (hr : r < P.R) {i : ℕ} (hi : P.hl d r ≤ i) :
    rowv b P prev r i = P.gapv r i := by
  rcases hk : P.kind r with sc | ⟨n, N, Γ⟩
  · rw [P.hl_copy hk] at hi
    rw [rowv_copy b P prev hr hk, ite_eq_right (not_lt.2 hi)]
  · rw [P.hl_shade hk] at hi
    rw [rowv_shade b P prev hr hk, ite_eq_right (not_lt.2 hi)]

theorem hh_of_le {r : ℕ} (hr : P.R ≤ r) (i : ℕ) : hh b P r i = 0 := by
  cases r with
  | zero => rw [hh, rowv_of_le b P _ hr]
  | succ r => rw [hh, rowv_of_le b P _ hr]

theorem hh_copy {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc) {i : ℕ} (hi : i < d) :
    hh b P r i = (sc : ℂ) • ι b P r ((t ^ i) b.e) := by
  cases r with
  | zero => rw [hh, rowv_copy b P _ hr hk, ite_eq_left hi]
  | succ r => rw [hh, rowv_copy b P _ hr hk, ite_eq_left hi]

theorem hh_gap {r : ℕ} (hr : r < P.R) {i : ℕ} (hi : P.hl d r ≤ i) : hh b P r i = P.gapv r i := by
  cases r with
  | zero => rw [hh, rowv_gap b P _ hr hi]
  | succ r => rw [hh, rowv_gap b P _ hr hi]

theorem hh_shade {r : ℕ} (hr : r + 1 < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind (r + 1) = .shade n N Γ) {i : ℕ} (hi : i < n) :
    hh b P (r + 1) i = psum N (fun k => hh b P r (i + k)) + (Γ : ℂ) • P.φ (r + 1) i := by
  rw [hh, rowv_shade b P _ hr hk, ite_eq_left hi]

theorem hh_eq_zero_of_le (hP : P.Valid d) (r : ℕ) {i : ℕ} (hi : P.per ≤ i) : hh b P r i = 0 := by
  by_cases hr : r < P.R
  · have h1 := hP.hl_le r
    have h2 := hP.per_ge
    rw [hh_gap b P hr (by omega), Rows.gapv, P.φ_eq_zero (fun h => by omega), smul_zero]
  · exact hh_of_le b P (not_lt.1 hr) i

/-- In the degenerate case `per = 0` the whole chain vanishes. -/
theorem hh_eq_zero_of_per (hper : P.per = 0) (r i : ℕ) : hh b P r i = 0 := by
  have hφ : ∀ r i, P.φ r i = 0 := fun r i => P.φ_eq_zero (fun h => by omega)
  have hι : ∀ r (v : K), ι b P r v = 0 := fun r v => by
    rw [ι_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hφ, smul_zero]
  have hg : ∀ r i, P.gapv r i = 0 := fun r i => by rw [Rows.gapv, hφ, smul_zero]
  have key : ∀ prev : ℕ → P.E, (∀ i, prev i = 0) → ∀ r i, rowv b P prev r i = 0 := by
    intro prev hprev r i
    by_cases hr : r < P.R
    · rcases hk : P.kind r with sc | ⟨n, N, Γ⟩
      · rw [rowv_copy b P prev hr hk, hι, hg, smul_zero, ite_self]
      · rw [rowv_shade b P prev hr hk, hφ, hg, smul_zero, add_zero]
        simp only [hprev, psum_zero, ite_self]
    · exact rowv_of_le b P prev (not_lt.1 hr) i
  induction r generalizing i with
  | zero =>
    rw [hh]
    exact key _ (fun _ => rfl) 0 i
  | succ r ih =>
    rw [hh]
    exact key _ ih (r + 1) i

theorem ch_eq_zero {j : ℕ} (hj : P.R * P.per ≤ j) : ch b P j = 0 := by
  rcases Nat.eq_zero_or_pos P.per with hper | hper
  · exact hh_eq_zero_of_per b P hper _ _
  · exact hh_of_le b P ((Nat.le_div_iff_mul_le hper).2 hj) _

/-- `ch (r * per + i) = hh r i` for `i < per`. -/
theorem ch_mul_add (r : ℕ) {i : ℕ} (hi : i < P.per) : ch b P (r * P.per + i) = hh b P r i := by
  have hper : 0 < P.per := by omega
  rw [ch, mul_comm, Nat.mul_add_div hper, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi]

/-- The value of $`\Gamma S` at the last head position $`n - 1` of a shade row $`r` with polynomial
$`N`: $`\varepsilon_r\rho^n\varphi_{r,n} - \sum_k N_k\,h_{r-1,n+k}`. -/
def shendv (r n : ℕ) (N : ℂ[X]) : P.E := P.gapv r n - psum N (fun k => hh b P (r - 1) (n + k))

/-! ### The operator `S` (by its table) -/

/-- The value of `S` at a gap position `(r, i)`. -/
def gapS (r i : ℕ) : P.E :=
  if i + 1 < P.per then (P.ρ : ℂ) • P.φ r (i + 1)
  else ((P.ε r * P.ρ ^ i : ℝ) : ℂ)⁻¹ • hh b P (r + 1) 0

/-- The table of `S`. -/
def tabS (p : Fin P.R × Fin P.per) : P.E :=
  match P.kind p.1 with
  | .copy sc =>
      if h : (p.2 : ℕ) < d then
        ι b P p.1 (t (b.u ⟨p.2, h⟩)) + (b.top (b.u ⟨p.2, h⟩) / (sc : ℂ)) • P.gapv p.1 d
      else gapS b P p.1 p.2
  | .shade n N Γ =>
      if (p.2 : ℕ) + 1 < n then P.φ p.1 (p.2 + 1)
      else if (p.2 : ℕ) + 1 = n then (Γ : ℂ)⁻¹ • shendv b P p.1 n N
      else gapS b P p.1 p.2

/-- The operator $`S` of a row system: it maps each chain vector to the next one in the order
$`(r,i) \mapsto r\pi + i`, and the last one to $`0`. It is defined by its values on the standard
basis, obtained by solving the defining relations of the chain: inside a gap
$`S\varphi_{r,i} = \rho\,\varphi_{r,i+1}`, inside a shade head $`S\varphi_{r,i} = \varphi_{r,i+1}`,
and at the ends of copy heads, shade heads and rows it takes small values, the *couplings*. -/
@[blueprint]
def S : P.E →L[ℂ] P.E := tab (tabS b P)

/-- The table of the main part `D`: `t` on the copies, the weighted shift elsewhere. -/
def tabD (p : Fin P.R × Fin P.per) : P.E :=
  match P.kind p.1 with
  | .copy _ => if h : (p.2 : ℕ) < d then ι b P p.1 (t (b.u ⟨p.2, h⟩)) else P.gapD p.1 p.2
  | .shade _ _ _ => P.tabDf d p

/-- The main part $`D` of $`S`: $`t` on each copy $`\iota_r K`, and the weighted shift
$`\varphi_{r,i} \mapsto \rho\,\varphi_{r,i+1}` (gaps) or $`\varphi_{r,i} \mapsto \varphi_{r,i+1}`
(shade heads) elsewhere, with value $`0` at the ends of heads and rows. -/
@[blueprint]
def D : P.E →L[ℂ] P.E := tab (tabD b P)

/-! ### The table of `S` in terms of `φ` and `ι` -/

/-- `S` at a standard basis vector is the table entry. -/
theorem S_φ {r i : ℕ} (hr : r < P.R) (hi : i < P.per) :
    S b P (P.φ r i) = tabS b P (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [S, P.φ_of_lt hr hi, tab_single]

/-- The table of `S` on a copy row. -/
theorem tabS_copy {r i : ℕ} (hr : r < P.R) (hi : i < P.per) {sc : ℝ} (hk : P.kind r = .copy sc) :
    tabS b P (⟨r, hr⟩, ⟨i, hi⟩) =
      if h : i < d then
        ι b P r (t (b.u ⟨i, h⟩)) + (b.top (b.u ⟨i, h⟩) / (sc : ℂ)) • P.gapv r d
      else gapS b P r i := by
  simp only [tabS, hk]

/-- The table of `S` on a shade row. -/
theorem tabS_shade {r i : ℕ} (hr : r < P.R) (hi : i < P.per) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) :
    tabS b P (⟨r, hr⟩, ⟨i, hi⟩) =
      if i + 1 < n then P.φ r (i + 1)
      else if i + 1 = n then (Γ : ℂ)⁻¹ • shendv b P r n N
      else gapS b P r i := by
  simp only [tabS, hk]

/-- At a gap position the table entry is `gapS`. -/
theorem tabS_gap {r i : ℕ} (hr : r < P.R) (hi : i < P.per) (hl : P.hl d r ≤ i) :
    tabS b P (⟨r, hr⟩, ⟨i, hi⟩) = gapS b P r i := by
  rcases hk : P.kind r with sc | ⟨n, N, Γ⟩
  · rw [P.hl_copy hk] at hl
    rw [tabS_copy b P hr hi hk, dite_eq_right (not_lt.2 hl)]
  · rw [P.hl_shade hk] at hl
    rw [tabS_shade b P hr hi hk, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem S_φ_gap (hP : P.Valid d) {r i : ℕ} (hr : r < P.R) (hi : P.hl d r ≤ i) (hi' : i + 1 < P.per) :
    S b P (P.φ r i) = (P.ρ : ℂ) • P.φ r (i + 1) := by
  have _ := hP
  rw [S_φ b P hr (by omega), tabS_gap b P hr _ hi, gapS, ite_eq_left hi']

theorem S_φ_rowend (hP : P.Valid d) {r : ℕ} (hr : r < P.R) :
    S b P (P.φ r (P.per - 1)) = ((P.ε r * P.ρ ^ (P.per - 1) : ℝ) : ℂ)⁻¹ • hh b P (r + 1) 0 := by
  have h1 := hP.hl_le r
  have h2 := hP.per_ge
  rw [S_φ b P hr (by omega), tabS_gap b P hr _ (by omega), gapS, ite_eq_right (by omega)]

theorem S_φ_shade (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) {i : ℕ} (hi : i + 1 < n) :
    S b P (P.φ r i) = P.φ r (i + 1) := by
  have h1 := (hP.shade_ok _ _ _ _ hk).1
  have h2 := hP.per_ge
  rw [S_φ b P hr (by omega), tabS_shade b P hr _ hk, ite_eq_left hi]

theorem S_φ_shend (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) (hn : 0 < n) :
    S b P (P.φ r (n - 1)) = (Γ : ℂ)⁻¹ • shendv b P r n N := by
  have h1 := (hP.shade_ok _ _ _ _ hk).1
  have h2 := hP.per_ge
  rw [S_φ b P hr (by omega), tabS_shade b P hr _ hk, ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- `S` at a copy-head position (the table entry). -/
theorem S_φ_copy (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc)
    (i : Fin d) :
    S b P (P.φ r i) = ι b P r (t (b.u i)) + (b.top (b.u i) / (sc : ℂ)) • P.gapv r d := by
  rw [S_φ b P hr (lt_trans i.2 hP.d_lt_per), tabS_copy b P hr _ hk, dite_eq_left i.2]

/-- On a copy row with scale $`\sigma`,
$`S\iota_r v = \iota_r(tv) + \sigma^{-1}\tau(v)\,h_{r,d}`, where $`\tau(v)` is the coefficient of
$`t^{d-1}e` in $`v`. -/
@[blueprint]
theorem S_ι (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc) (v : K) :
    S b P (ι b P r v) = ι b P r (t v) + (b.top v / (sc : ℂ)) • P.gapv r d := by
  have h2 : S b P (ι b P r v) = ∑ i : Fin d,
      ⟪b.u i, v⟫_ℂ • (ι b P r (t (b.u i)) + (b.top (b.u i) / (sc : ℂ)) • P.gapv r d) := by
    rw [ι_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, S_φ_copy b P hP hr hk]
  rw [h2]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [← map_smul, ← map_sum, b.u.sum_repr']
  · simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← b.u.sum_repr' v, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc]

/-! ### The chain relations -/

/-- `S` maps the gap vector at `(r, i)` to the next one. -/
theorem S_gapv (hP : P.Valid d) {r i : ℕ} (hr : r < P.R) (hi : P.hl d r ≤ i)
    (hi' : i + 1 < P.per) : S b P (P.gapv r i) = P.gapv r (i + 1) := by
  rw [Rows.gapv, map_smul, S_φ_gap b P hP hr hi hi', smul_smul, Rows.gapv]
  congr 1
  push_cast
  ring

private theorem S_hh_gap (hP : P.Valid d) {r i : ℕ} (hr : r < P.R) (hi : P.hl d r ≤ i)
    (hi' : i + 1 < P.per) : S b P (hh b P r i) = hh b P r (i + 1) := by
  rw [hh_gap b P hr hi, hh_gap b P hr (by omega), S_gapv b P hP hr hi hi']

private theorem S_hh_copy (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ}
    (hk : P.kind r = .copy sc) {i : ℕ} (hi : i + 1 < P.per) :
    S b P (hh b P r i) = hh b P r (i + 1) := by
  by_cases hid : i < d
  · rw [hh_copy b P hr hk hid, map_smul, S_ι b P hP hr hk, b.top_pow i hid]
    have ht : t ((t ^ i) b.e) = (t ^ (i + 1)) b.e := by
      rw [pow_succ']
      rfl
    by_cases hid' : i + 1 < d
    · rw [ite_eq_right (by omega), zero_div, zero_smul, add_zero, hh_copy b P hr hk hid', ht]
    · have hd : i + 1 = d := by omega
      rw [ite_eq_left hd, ht, hd, b.pow_zero, _root_.zero_apply, map_zero, zero_add, smul_smul,
        mul_one_div_cancel (hP.copy_ne hk), one_smul, hh_gap b P hr (P.hl_copy hk).le]
  · exact S_hh_gap b P hP hr (by rw [P.hl_copy hk]; omega) hi

theorem S_hh (hP : P.Valid d) (r : ℕ) {i : ℕ} (hi : i + 1 < P.per) :
    S b P (hh b P r i) = hh b P r (i + 1) := by
  induction r generalizing i with
  | zero =>
    obtain ⟨sc, hk⟩ := hP.row0
    exact S_hh_copy b P hP hP.R_pos hk hi
  | succ r ih =>
    by_cases hr : r + 1 < P.R
    · rcases hk : P.kind (r + 1) with sc | ⟨n, N, Γ⟩
      · exact S_hh_copy b P hP hr hk hi
      · have hn := hP.shade_ok _ _ _ _ hk
        by_cases hin : i < n
        · have e : psum N (fun k => S b P (hh b P r (i + k))) =
              psum N (fun k => hh b P r (i + 1 + k)) :=
            psum_congr N fun k hk' => by
              rw [ih (by omega : i + k + 1 < P.per)]
              congr 1
              omega
          rw [hh_shade b P hr hk hin, map_add, map_smul, map_psum, e]
          by_cases hin' : i + 1 < n
          · rw [S_φ_shade b P hP hr hk hin', hh_shade b P hr hk hin']
          · obtain rfl : n = i + 1 := by omega
            have h := S_φ_shend b P hP hr hk (Nat.succ_pos i)
            simp only [Nat.add_sub_cancel] at h
            rw [h, smul_smul, mul_inv_cancel₀ (hP.shade_ne hk), one_smul,
              hh_gap b P hr (P.hl_shade hk).le, shendv, Nat.add_sub_cancel]
            abel
        · exact S_hh_gap b P hP hr (by rw [P.hl_shade hk]; omega) hi
    · rw [hh_of_le b P (not_lt.1 hr), hh_of_le b P (not_lt.1 hr), map_zero]

theorem S_hh_last (hP : P.Valid d) (r : ℕ) :
    S b P (hh b P r (P.per - 1)) = hh b P (r + 1) 0 := by
  by_cases hr : r < P.R
  · have h1 := hP.hl_le r
    have h2 := hP.per_ge
    rw [hh_gap b P hr (by omega), Rows.gapv, map_smul, S_φ_rowend b P hP hr, smul_smul,
      mul_inv_cancel₀ (hP.gap_ne r _), one_smul]
  · rw [hh_of_le b P (not_lt.1 hr), hh_of_le b P (by omega : P.R ≤ r + 1), map_zero]

/-- $`S` maps each chain vector to the next one. -/
@[blueprint]
theorem S_ch (hP : P.Valid d) (j : ℕ) : S b P (ch b P j) = ch b P (j + 1) := by
  have hper : 0 < P.per := hP.per_pos
  have hm : j % P.per < P.per := Nat.mod_lt _ hper
  have hj : j / P.per * P.per + j % P.per = j := Nat.div_add_mod' j P.per
  by_cases h : j % P.per + 1 < P.per
  · have h2 : ch b P (j + 1) = hh b P (j / P.per) (j % P.per + 1) := by
      rw [← ch_mul_add b P (j / P.per) h, ← add_assoc, hj]
    rw [h2, ch, S_hh b P hP _ h]
  · have h3 : j % P.per = P.per - 1 := by omega
    have h2 : ch b P (j + 1) = hh b P (j / P.per + 1) 0 := by
      rw [← ch_mul_add b P (j / P.per + 1) hper]
      congr 1
      rw [add_zero, add_mul, one_mul]
      omega
    rw [h2, ch, h3, S_hh_last b P hP]

theorem S_pow_ch (hP : P.Valid d) (k j : ℕ) : (S b P ^ k) (ch b P j) = ch b P (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, S_ch b P hP, ih, add_assoc, add_comm 1 k]

theorem S_pow_hh (hP : P.Valid d) (r : ℕ) {i k : ℕ} (hik : i + k < P.per) :
    (S b P ^ k) (hh b P r i) = hh b P r (i + k) := by
  rw [← ch_mul_add b P r (by omega : i < P.per), S_pow_ch b P hP, add_assoc,
    ch_mul_add b P r hik]

/-- $`S^\pi h_{r,i} = h_{r+1,i}` for $`i < \pi`: the power $`S^\pi` maps each row of the chain to the
next one (with $`h_{R,i} = 0`). -/
@[blueprint]
theorem S_pow_per_hh (hP : P.Valid d) (r : ℕ) {i : ℕ} (hi : i < P.per) :
    (S b P ^ P.per) (hh b P r i) = hh b P (r + 1) i := by
  rw [← ch_mul_add b P r hi, S_pow_ch b P hP, ← ch_mul_add b P (r + 1) hi]
  congr 1
  ring

/-! ### The standard basis and the copies in terms of the chain -/

/-- A gap basis vector is a multiple of the chain vector. -/
theorem φ_eq_gap (hP : P.Valid d) {r i : ℕ} (hr : r < P.R) (hi : P.hl d r ≤ i) :
    P.φ r i = ((P.ε r * P.ρ ^ i : ℝ) : ℂ)⁻¹ • hh b P r i := by
  rw [hh_gap b P hr hi, Rows.gapv, smul_smul, inv_mul_cancel₀ (hP.gap_ne r i), one_smul]

/-- A shade-head basis vector in terms of the chain. -/
theorem φ_eq_shade (hP : P.Valid d) {r : ℕ} (hr : r + 1 < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind (r + 1) = .shade n N Γ) {i : ℕ} (hi : i < n) :
    P.φ (r + 1) i =
      (Γ : ℂ)⁻¹ • (hh b P (r + 1) i - psum N (fun k => hh b P r (i + k))) := by
  have h : hh b P (r + 1) i - psum N (fun k => hh b P r (i + k)) = (Γ : ℂ) • P.φ (r + 1) i := by
    rw [hh_shade b P hr hk hi]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (hP.shade_ne hk), one_smul]

/-- A copy in terms of the chain: `ι r v = Σ_l (c_l(v) / sc) • hh r l`. -/
theorem ι_eq_sum_hh (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc)
    (v : K) : ι b P r v = ∑ l : Fin d, (b.cK l v / (sc : ℂ)) • hh b P r l := by
  conv_lhs => rw [← b.repr v, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hh_copy b P hr hk l.2, smul_smul, div_mul_cancel₀ _ (hP.copy_ne hk)]

/-- Every `hh r i` (also out of range, where it is zero) lies in the span of the chain. -/
theorem hh_mem_span_ch (hP : P.Valid d) (r i : ℕ) :
    hh b P r i ∈ Submodule.span ℂ (Set.range fun j : Fin (P.R * P.per) => ch b P j) := by
  by_cases hr : r < P.R
  · by_cases hi : i < P.per
    · have hlt : r * P.per + i < P.R * P.per :=
        calc r * P.per + i < r * P.per + P.per := by omega
          _ = (r + 1) * P.per := by ring
          _ ≤ P.R * P.per := Nat.mul_le_mul_right _ hr
      exact Submodule.subset_span ⟨⟨r * P.per + i, hlt⟩, ch_mul_add b P r hi⟩
    · rw [hh_eq_zero_of_le b P hP r (not_lt.1 hi)]
      exact Submodule.zero_mem _
  · rw [hh_of_le b P (not_lt.1 hr)]
    exact Submodule.zero_mem _

/-- Every standard basis vector lies in the span of the chain. -/
theorem φ_mem_span_ch (hP : P.Valid d) (r i : ℕ) :
    P.φ r i ∈ Submodule.span ℂ (Set.range fun j : Fin (P.R * P.per) => ch b P j) := by
  have hm := hh_mem_span_ch b P hP
  by_cases hr : r < P.R
  swap
  · rw [P.φ_eq_zero (fun h => hr h.1)]
    exact Submodule.zero_mem _
  by_cases hi : P.hl d r ≤ i
  · rw [φ_eq_gap b P hP hr hi]
    exact Submodule.smul_mem _ _ (hm r i)
  · rcases hk : P.kind r with sc | ⟨n, N, Γ⟩
    · rw [P.hl_copy hk] at hi
      have h := ι_u b P r ⟨i, not_le.1 hi⟩
      rw [← h, ι_eq_sum_hh b P hP hr hk]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hm r l)
    · rw [P.hl_shade hk] at hi
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hP.shade_pos hk; omega⟩
      rw [φ_eq_shade b P hP hr hk (not_le.1 hi)]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hm _ _)
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hm _ _)))

theorem span_ch (hP : P.Valid d) :
    Submodule.span ℂ (Set.range fun j : Fin (P.R * P.per) => ch b P j) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← P.sum_smul_φ x]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (φ_mem_span_ch b P hP _ _)

/-- Every vector lies in the span of the chain. -/
theorem mem_span_ch (hP : P.Valid d) (x : P.E) :
    x ∈ Submodule.span ℂ (Set.range fun j : Fin (P.R * P.per) => ch b P j) := by
  rw [span_ch b P hP]
  exact Submodule.mem_top

theorem S_pow_card (hP : P.Valid d) : S b P ^ (P.R * P.per) = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [_root_.zero_apply]
  induction mem_span_ch b P hP x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [S_pow_ch b P hP]
    exact ch_eq_zero b P (by omega)
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem finrank_E : finrank ℂ P.E = P.R * P.per := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- $`(E, S)` is a block of size $`R\pi`: the chain is a basis of $`E`, so $`h_{0,0}` is a cyclic vector
and $`S^{R\pi} = 0`. -/
@[blueprint (uses := ["IspMinimal.IsBlock"])]
theorem isBlock_S (hP : P.Valid d) : IsBlock (S b P) (P.R * P.per) := by
  refine IspMinimal.isBlock_of_cyclic (x0 := ch b P 0) (finrank_E P) (S_pow_card b P hP)
    fun ξ => ?_
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_ch b P hP ξ)
  refine ⟨∑ j : Fin (P.R * P.per), C (a j) * X ^ (j : ℕ), ?_⟩
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp, S_pow_ch b P hP, zero_add,
    Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self]

/-- The range of $`S^k` is spanned by the chain vectors of index at least $`k`. -/
@[blueprint]
theorem S_pow_mem_span (hP : P.Valid d) (k : ℕ) (x : P.E) :
    (S b P ^ k) x ∈ Submodule.span ℂ (Set.range fun j : ℕ => ch b P (k + j)) := by
  induction mem_span_ch b P hP x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [S_pow_ch b P hP, add_comm]
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-! ### `S ^ per` on the standard basis and on the copies -/

theorem Sper_φ_gap (hP : P.Valid d) {r i : ℕ} (hr : r < P.R) (hi : P.hl d r ≤ i) (hi' : i < P.per) :
    (S b P ^ P.per) (P.φ r i) = ((P.ε r * P.ρ ^ i : ℝ) : ℂ)⁻¹ • hh b P (r + 1) i := by
  rw [φ_eq_gap b P hP hr hi, map_smul, S_pow_per_hh b P hP r hi']

theorem Sper_φ_shade (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {n : ℕ} {N : ℂ[X]} {Γ : ℝ}
    (hk : P.kind r = .shade n N Γ) {i : ℕ} (hi : i < n) :
    (S b P ^ P.per) (P.φ r i) =
      (Γ : ℂ)⁻¹ • (hh b P (r + 1) i - psum N (fun k => hh b P r (i + k))) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hP.shade_pos hk; omega⟩
  have hn := hP.shade_ok _ _ _ _ hk
  rw [φ_eq_shade b P hP hr hk hi, map_smul, map_sub, map_psum,
    S_pow_per_hh b P hP _ (by omega : i < P.per)]
  congr 2
  exact psum_congr N fun k hk' => S_pow_per_hh b P hP _ (by omega)

/-- On a copy row $`r` with scale $`\sigma`,
$`S^\pi \iota_r v = \sum_{l<d} \sigma^{-1} c_l(v)\, h_{r+1,l}`, where $`c_l(v)` are the coordinates
of $`v` in the basis $`(t^l e)`. -/
@[blueprint]
theorem Sper_ι (hP : P.Valid d) {r : ℕ} (hr : r < P.R) {sc : ℝ} (hk : P.kind r = .copy sc) (v : K) :
    (S b P ^ P.per) (ι b P r v) = ∑ l : Fin d, (b.cK l v / (sc : ℂ)) • hh b P (r + 1) l := by
  rw [ι_eq_sum_hh b P hP hr hk, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, S_pow_per_hh b P hP r (lt_trans l.2 hP.d_lt_per)]

end Sys

end Hyp
