/-
§2 "Row grids" of `subset.tex`, part 1: the grid, the chain basis, the operator `S`, and Lemma 2.1.

Given a block `(K, t, e)` of dimension `d`, a grid `G : Grid t e` consists of `r_*` rows of length `c`
(coordinates `φ r i`, `r < r_*`, `i < c`, the standard basis of `G.E = ℂ^(r_* × c)`), a growth factor
`ρ`, gap scales `γ r`, and for each row a head (`G.head r`), which is

* a copy head `Head.copy s`: length `d`, isometry `G.J r : K → E` onto the span of the head
  coordinates (given by an orthonormal basis `G.u r` of `K`: `J_r (u_r i) = φ r i`), scale `s`;
* a recursion head `Head.recur n a Γ`: length `n`, polynomial `a`, head scale `Γ`.

`G.g r i = γ_r ρ^i φ_{r,i}`, `G.h r i` is the chain basis `h_{r,i}` (with `h_{r,i} = 0` for `r ≥ r_*`),
`G.S` is the operator advancing the chain basis, and `G.D` is the comparison operator (its properties
are in `Subset/GridLow.lean`). `G.Valid` collects the conditions of §2.b on the parameters.

Main statements: `Grid.S_h`, `Grid.S_h_last`, `Grid.S_pow_c_h` (eq. (2.2)), `Grid.isBlock_S`,
`Grid.coordinates_a`, `Grid.coordinates_b` (Lemma 2.1).

Conventions: `φ r i = 0` and `g r i = 0` if `r ≥ r_*` or `i ≥ c`; all data are indexed by `ℕ`.
-/

import Subset.GridAux

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

/-- The head of a row of a grid (§2.b): a *copy head* with scale `s`, or a *recursion head* with
length `n`, polynomial `a` and head scale `Γ`. -/
inductive Head
  /-- a copy head with scale `s` -/
  | copy (s : ℝ)
  /-- a recursion head of length `n` with polynomial `a` and head scale `Γ` -/
  | recur (n : ℕ) (a : ℂ[X]) (Γ : ℝ)

/-- Is the head a copy head? -/
def Head.isCopy : Head → Prop
  | .copy _ => True
  | .recur _ _ _ => False

instance : DecidablePred Head.isCopy := fun k => by
  cases k <;> simp only [Head.isCopy] <;> infer_instance

theorem Head.isCopy_iff (k : Head) : k.isCopy ↔ ∃ s, k = .copy s := by
  cases k <;> simp [Head.isCopy]

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

set_option doc.verso true in
/-- Fix a block $`(K, t, e)` of dimension $`d`, integers $`r_* \ge 1` (the number of rows),
$`\ell \ge 1` and $`c \ge d + \ell + 1` (the length of the rows), and a number $`\rho > 1`. Let $`E`
be a Hilbert space with orthonormal basis $`\phi_{r,i}` ($`0 \le r < r_*`, $`0 \le i < c`), the
_coordinates of row_ $`r`. Each row $`r` is divided into a _head_, consisting of its first $`n_r`
coordinates, where $`1 \le n_r \le d`, and a _gap_, consisting of the others. Each row has a
_gap scale_ $`\gamma_r > 0`. Each head is of one of two kinds. A _copy head_ has length $`n_r = d`
and comes with an isometry $`J_r` of $`K` onto the span of the head coordinates and a scale
$`s_r > 0`; row $`0` always has a copy head. A _recursion head_ belongs to a row $`r \ge 1` and
comes with a polynomial $`a_r` of degree at most $`\ell` and a _head scale_ $`\Gamma_r > 0`.

In Lean, $`E = \mathbb C^{r_* \times c}`, the isometry $`J_r` is given by an orthonormal basis of
$`K` which it maps to the head coordinates, and the conditions on the parameters are collected in
the predicate _Valid_ below. -/
@[blueprint "def:grid"]
structure Grid (t : K →L[ℂ] K) (e : K) where
  /-- the number $`r_*` of rows -/
  rstar : ℕ
  /-- the bound $`\ell` for the degrees of the polynomials $`a_r` -/
  l : ℕ
  /-- the length $`c` of the rows -/
  c : ℕ
  /-- the growth factor $`\rho` of the gaps -/
  ρ : ℝ
  /-- the head of each row -/
  head : ℕ → Head
  /-- the gap scales $`\gamma_r` -/
  γ : ℕ → ℝ
  /-- orthonormal bases of $`K` defining the isometries $`J_r` -/
  u : ℕ → OrthonormalBasis (Fin d) ℂ K

namespace Grid

variable {t : K →L[ℂ] K} {e : K} (G : Grid t e)

/-- The head length `n_r` of row `r`. -/
def n (r : ℕ) : ℕ :=
  match G.head r with
  | .copy _ => d
  | .recur n _ _ => n

/-- The index set of the rows with a copy head. -/
def copies : Finset ℕ := (Finset.range G.rstar).filter fun r => (G.head r).isCopy

theorem mem_copies {r : ℕ} : r ∈ G.copies ↔ r < G.rstar ∧ ∃ s, G.head r = .copy s := by
  simp [copies, Head.isCopy_iff]

/-- The conditions of §2.b on a grid over a block `(K, t, e)` of dimension `d`: `r_* ≥ 1`, `l ≥ 1`,
`c ≥ d + l + 1`, `ρ > 1`; row `0` has a copy head; copy heads have a scale `s > 0`; a recursion
head has length `1 ≤ n ≤ d`, a polynomial of degree at most `l` and a head scale `Γ > 0` (it belongs
to a row `r ≥ 1` since row `0` has a copy head); the gap scales are positive.
(The conditions on the rows are imposed for all `r : ℕ`; only the rows `r < r_*` matter.) -/
structure Valid : Prop where
  /-- `(K, t, e)` is a block -/
  block : IsBlock t e
  /-- `r_* ≥ 1` -/
  rstar_pos : 1 ≤ G.rstar
  /-- `l ≥ 1` -/
  l_pos : 1 ≤ G.l
  /-- `c ≥ d + l + 1` -/
  c_ge : d + G.l + 1 ≤ G.c
  /-- `ρ > 1` -/
  one_lt_ρ : 1 < G.ρ
  /-- row `0` has a copy head -/
  row0 : ∃ s, G.head 0 = .copy s
  /-- the scales of the copy heads are positive -/
  copy_pos : ∀ r s, G.head r = .copy s → 0 < s
  /-- recursion heads have length `1 ≤ n ≤ d`, a polynomial of degree `≤ l`, and positive scale -/
  recur_ok : ∀ r n a Γ, G.head r = .recur n a Γ → 1 ≤ n ∧ n ≤ d ∧ a.natDegree ≤ G.l ∧ 0 < Γ
  /-- the gap scales are positive -/
  γ_pos : ∀ r, 0 < G.γ r

/-- The space of the row system. -/
abbrev E : Type := EuclideanSpace ℂ (Fin G.rstar × Fin G.c)

/-- The standard basis vector at row `r`, position `i` (zero if out of range). -/
def φ (r i : ℕ) : G.E :=
  if h : r < G.rstar ∧ i < G.c then EuclideanSpace.single (⟨r, h.1⟩, ⟨i, h.2⟩) (1 : ℂ) else 0

/-- The gap vector at `(r, i)`: `ε_r ρ^i • φ r i`. -/
def g (r i : ℕ) : G.E := ((G.γ r * G.ρ ^ i : ℝ) : ℂ) • G.φ r i

theorem φ_of_lt {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) :
    G.φ r i = EuclideanSpace.single (⟨r, hr⟩, ⟨i, hi⟩) (1 : ℂ) := by
  rw [φ, dite_eq_left ⟨hr, hi⟩]

theorem φ_eq_zero {r i : ℕ} (h : ¬(r < G.rstar ∧ i < G.c)) : G.φ r i = 0 := by
  rw [φ, dite_eq_right h]

theorem inner_φ_φ (r i r' i' : ℕ) :
    ⟪G.φ r i, G.φ r' i'⟫_ℂ = if r = r' ∧ i = i' ∧ r < G.rstar ∧ i < G.c then 1 else 0 := by
  by_cases h : r < G.rstar ∧ i < G.c
  · by_cases h' : r' < G.rstar ∧ i' < G.c
    · rw [G.φ_of_lt h.1 h.2, G.φ_of_lt h'.1 h'.2, EuclideanSpace.inner_single_left, map_one,
        one_mul, PiLp.single_apply]
      by_cases he : r = r' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := he
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, h⟩]
      · rw [ite_eq_right, ite_eq_right (fun h => he ⟨h.1, h.2.1⟩)]
        intro h
        rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq] at h
        exact he h
    · rw [G.φ_eq_zero h', inner_zero_right, ite_eq_right]
      rintro ⟨rfl, rfl, h1, h2⟩
      exact h' ⟨h1, h2⟩
  · rw [G.φ_eq_zero h, inner_zero_left, ite_eq_right]
    rintro ⟨-, -, h1, h2⟩
    exact h ⟨h1, h2⟩

theorem norm_φ {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) : ‖G.φ r i‖ = 1 := by
  rw [G.φ_of_lt hr hi, PiLp.norm_single, norm_one]

theorem norm_φ_le (r i : ℕ) : ‖G.φ r i‖ ≤ 1 := by
  by_cases h : r < G.rstar ∧ i < G.c
  · exact (G.norm_φ h.1 h.2).le
  · rw [G.φ_eq_zero h, norm_zero]
    exact zero_le_one

/-- Coordinates: `x (r, i) = ⟪φ r i, x⟫`. -/
theorem inner_φ_left {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) (x : G.E) :
    ⟪G.φ r i, x⟫_ℂ = x (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [G.φ_of_lt hr hi, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Every vector is the combination of the standard basis vectors given by its coordinates. -/
theorem sum_smul_φ (x : G.E) : ∑ p : Fin G.rstar × Fin G.c, x p • G.φ p.1 p.2 = x := by
  have h1 : (ContinuousLinearMap.id ℂ G.E) x =
      tab (fun p => (ContinuousLinearMap.id ℂ G.E) (EuclideanSpace.single p (1 : ℂ))) x := by
    rw [← eq_tab]
  rw [tab_apply] at h1
  simp only [ContinuousLinearMap.id_apply] at h1
  conv_rhs => rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [G.φ_of_lt p.1.2 p.2.2]

/-- The head length of a copy head. -/
theorem n_copy {r : ℕ} {s : ℝ} (hk : G.head r = .copy s) : G.n r = d := by
  rw [n, hk]

/-- The head length of a recursion head. -/
theorem n_recur {r n : ℕ} {a : ℂ[X]} {Γ : ℝ} (hk : G.head r = .recur n a Γ) :
    G.n r = n := by
  rw [Grid.n, hk]

variable {G}

theorem Valid.d_pos (hG : G.Valid) : 0 < d := hG.block.finrank_pos

theorem Valid.c_pos (hG : G.Valid) : 0 < G.c := by
  have := hG.c_ge
  omega

theorem Valid.d_lt_c (hG : G.Valid) : d < G.c := by
  have := hG.c_ge
  omega

theorem Valid.n_le (hG : G.Valid) (r : ℕ) : G.n r ≤ d := by
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.n_copy hk]
  · rw [G.n_recur hk]
    exact (hG.recur_ok _ _ _ _ hk).2.1

theorem Valid.n_pos (hG : G.Valid) (r : ℕ) : 1 ≤ G.n r := by
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.n_copy hk]
    exact hG.d_pos
  · rw [G.n_recur hk]
    exact (hG.recur_ok _ _ _ _ hk).1

/-- A recursion head belongs to a row `r ≥ 1`. -/
theorem Valid.recur_pos (hG : G.Valid) {r n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · obtain ⟨s, h0⟩ := hG.row0
    rw [h0] at hk
    cases hk
  · exact h

theorem Valid.ρ_ge (hG : G.Valid) : 1 ≤ G.ρ := hG.one_lt_ρ.le

theorem Valid.ρ_pos (hG : G.Valid) : 0 < G.ρ :=
  lt_of_lt_of_le zero_lt_one hG.ρ_ge

theorem Valid.gap_pos (hG : G.Valid) (r i : ℕ) : 0 < G.γ r * G.ρ ^ i :=
  mul_pos (hG.γ_pos r) (pow_pos hG.ρ_pos i)

theorem Valid.gap_ne (hG : G.Valid) (r i : ℕ) : ((G.γ r * G.ρ ^ i : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hG.gap_pos r i).ne'

theorem Valid.copy_ne (hG : G.Valid) {r : ℕ} {s : ℝ} (hk : G.head r = .copy s) :
    (s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hG.copy_pos r s hk).ne'

theorem Valid.recur_ne (hG : G.Valid) {r n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) : (Γ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (hG.recur_ok _ _ _ _ hk).2.2.2.ne'

variable (G)

/-- The value of the truncated shift of weight `ρ` at a gap coordinate. -/
def gapD (r i : ℕ) : G.E := if i + 1 < G.c then (G.ρ : ℂ) • G.φ r (i + 1) else 0

/-- The table of the part `Df` of `D` off the copy heads: truncated shifts of weight `1` on the
recursion heads and of weight `ρ` on the gaps; zero on the copy heads. -/
def tabDf (p : Fin G.rstar × Fin G.c) : G.E :=
  match G.head p.1 with
  | .copy _ => if (p.2 : ℕ) < d then 0 else G.gapD p.1 p.2
  | .recur n _ _ =>
      if (p.2 : ℕ) + 1 < n then G.φ p.1 (p.2 + 1)
      else if (p.2 : ℕ) + 1 = n then 0 else G.gapD p.1 p.2

/-- The part of `D` off the copy heads: the orthogonal sum of the truncated shifts. -/
def Df : G.E →L[ℂ] G.E := tab (G.tabDf)


/-- The copy of $`K` in row $`r`: the linear isometry $`\iota_r \colon K \to E` with
$`\iota_r u_i = \varphi_{r,i}` for $`i < d`. -/
def J (r : ℕ) : K →L[ℂ] G.E := ∑ i : Fin d, (innerSL ℂ (G.u r i)).smulRight (G.φ r i)

/-- The adjoint of `J r`: `x ↦ Σ_i ⟪φ r i, x⟫ u_i`. -/
def Ja (r : ℕ) : G.E →L[ℂ] K := ∑ i : Fin d, (innerSL ℂ (G.φ r i)).smulRight (G.u r i)

theorem J_apply (r : ℕ) (v : K) : G.J r v = ∑ i : Fin d, ⟪G.u r i, v⟫_ℂ • G.φ r i := by
  rw [J, _root_.sum_apply]
  rfl

theorem Ja_apply (r : ℕ) (x : G.E) : G.Ja r x = ∑ i : Fin d, ⟪G.φ r i, x⟫_ℂ • G.u r i := by
  rw [Ja, _root_.sum_apply]
  rfl

theorem J_u (r : ℕ) (i : Fin d) : G.J r (G.u r i) = G.φ r i := by
  rw [J_apply, Finset.sum_eq_single i]
  · rw [(G.u r).inner_eq_ite, ite_eq_left rfl, one_smul]
  · intro j _ hj
    rw [(G.u r).inner_eq_ite, ite_eq_right hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The coordinates of `J r' v`. -/
theorem inner_φ_J (r r' : ℕ) (i : Fin d) (v : K) :
    ⟪G.φ r i, G.J r' v⟫_ℂ = if r = r' ∧ r < G.rstar ∧ (i : ℕ) < G.c then ⟪G.u r' i, v⟫_ℂ else 0 := by
  rw [J_apply, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, G.inner_φ_φ]
    by_cases h : r = r' ∧ r < G.rstar ∧ (i : ℕ) < G.c
    · rw [ite_eq_left ⟨h.1, rfl, h.2⟩, ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.2⟩), ite_eq_right h, mul_zero]
  · intro j _ hj
    rw [inner_smul_right, G.inner_φ_φ, ite_eq_right, mul_zero]
    rintro ⟨-, h, -⟩
    exact hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `J r' v` vanishes at the positions `≥ d`. -/
theorem inner_φ_J_of_le (r r' : ℕ) {i : ℕ} (hi : d ≤ i) (v : K) :
    ⟪G.φ r i, G.J r' v⟫_ℂ = 0 := by
  rw [J_apply, inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_right, G.inner_φ_φ, ite_eq_right, mul_zero]
  rintro ⟨-, h, -⟩
  have := j.2
  omega

/-- adjointness -/
theorem inner_J_left (r : ℕ) (v : K) (x : G.E) : ⟪G.J r v, x⟫_ℂ = ⟪v, G.Ja r x⟫_ℂ := by
  rw [J_apply, Ja_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem Ja_J {r : ℕ} (hr : r < G.rstar) (hd : d ≤ G.c) (v : K) : G.Ja r (G.J r v) = v := by
  rw [Ja_apply]
  conv_rhs => rw [← (G.u r).sum_repr' v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_φ_J, ite_eq_left ⟨rfl, hr, lt_of_lt_of_le i.2 hd⟩]

theorem Ja_J_of_ne {r r' : ℕ} (h : r ≠ r') (v : K) : G.Ja r (G.J r' v) = 0 := by
  rw [Ja_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_φ_J, ite_eq_right (fun h' => h h'.1), zero_smul]

theorem inner_J_J {r : ℕ} (hr : r < G.rstar) (hd : d ≤ G.c) (v w : K) :
    ⟪G.J r v, G.J r w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_J_left, G.Ja_J hr hd]

theorem inner_J_J_of_ne {r r' : ℕ} (h : r ≠ r') (v w : K) : ⟪G.J r v, G.J r' w⟫_ℂ = 0 := by
  rw [inner_J_left, G.Ja_J_of_ne h, inner_zero_right]

theorem norm_J {r : ℕ} (hr : r < G.rstar) (hd : d ≤ G.c) (v : K) : ‖G.J r v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) v, G.inner_J_J hr hd]

theorem norm_J_le (r : ℕ) (v : K) : ‖G.J r v‖ ≤ ‖v‖ := by
  have h2 : ⟪G.J r v, G.J r v⟫_ℂ =
      ((∑ i : Fin d, if r < G.rstar ∧ (i : ℕ) < G.c then ‖⟪G.u r i, v⟫_ℂ‖ ^ 2 else 0 : ℝ) : ℂ) := by
    rw [inner_J_left, Ja_apply, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_φ_J]
    by_cases h : r < G.rstar ∧ (i : ℕ) < G.c
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h, ← inner_conj_symm v, Complex.mul_conj']
      push_cast
      rfl
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, zero_mul, Complex.ofReal_zero]
  have h3 : ‖G.J r v‖ ^ 2 =
      ∑ i : Fin d, if r < G.rstar ∧ (i : ℕ) < G.c then ‖⟪G.u r i, v⟫_ℂ‖ ^ 2 else 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, RCLike.re_to_complex, Complex.ofReal_re]
  have h4 : ‖G.J r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h3, ← (G.u r).sum_sq_norm_inner_right v]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

theorem norm_Ja_le (r : ℕ) (x : G.E) : ‖G.Ja r x‖ ≤ ‖x‖ := by
  by_cases h0 : G.Ja r x = 0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  · have h1 : ‖G.Ja r x‖ * ‖G.Ja r x‖ ≤ ‖G.Ja r x‖ * ‖x‖ := by
      have h2 : ⟪G.J r (G.Ja r x), x⟫_ℂ = ⟪G.Ja r x, G.Ja r x⟫_ℂ :=
        G.inner_J_left r _ x
      have h3 : ‖⟪G.J r (G.Ja r x), x⟫_ℂ‖ ≤ ‖G.J r (G.Ja r x)‖ * ‖x‖ :=
        norm_inner_le_norm _ _
      rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (G.norm_J_le r _) (norm_nonneg _))
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h0)

theorem Ja_φ {r i : ℕ} (hr : r < G.rstar) (hi : i < d) (hd : d ≤ G.c) :
    G.Ja r (G.φ r i) = G.u r ⟨i, hi⟩ := by
  rw [Ja_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin d)]
  · rw [G.inner_φ_φ, ite_eq_left ⟨rfl, rfl, hr, lt_of_lt_of_le hi hd⟩, one_smul]
  · intro j _ hj
    rw [G.inner_φ_φ, ite_eq_right, zero_smul]
    rintro ⟨-, h, -⟩
    exact hj (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem Ja_φ_eq_zero {r r' i : ℕ} (h : r ≠ r' ∨ d ≤ i) : G.Ja r (G.φ r' i) = 0 := by
  rw [Ja_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [G.inner_φ_φ, ite_eq_right, zero_smul]
  rintro ⟨h1, h2, -⟩
  rcases h with h | h
  · exact h h1
  · have := j.2
    omega

/-- `J r` as a linear isometry. -/
def Jₗᵢ {r : ℕ} (hr : r < G.rstar) (hd : d ≤ G.c) : K →ₗᵢ[ℂ] G.E :=
  { (G.J r : K →ₗ[ℂ] G.E) with norm_map' := fun v => G.norm_J hr hd v }

@[simp] theorem Jₗᵢ_apply {r : ℕ} (hr : r < G.rstar) (hd : d ≤ G.c) (v : K) :
    G.Jₗᵢ hr hd v = G.J r v := rfl

/-! ### The chain -/

/-- Row `r` of the chain, given the previous row. -/
def rowv (prev : ℕ → G.E) (r i : ℕ) : G.E :=
  if G.rstar ≤ r then 0 else
    match G.head r with
    | .copy s => if i < d then (s : ℂ) • G.J r ((t ^ i) e) else G.g r i
    | .recur n a Γ =>
        if i < n then psum G.l a (fun k => prev (i + k)) + (Γ : ℂ) • G.φ r i else G.g r i

set_option doc.verso true in
/-- In a grid, put $`g_{r,i} = \gamma_r\rho^i\phi_{r,i}` ($`0 \le i < c`). The vectors $`h_{r,i}`
are defined row by row: in the gaps, $`h_{r,i} = g_{r,i}` for $`n_r \le i < c`; on a copy head,
$`h_{r,i} = s_rJ_rt^ie` ($`0 \le i < d`); on a recursion head,
$`h_{r,i} = \sum_{j=0}^{\ell}a_{r,j}\,h_{r-1,i+j} + \Gamma_r\phi_{r,i}` ($`0 \le i < n_r`). They
form a basis of $`E`, the _chain basis_. We put $`h_{r_*,i} = 0`.

In Lean, $`h_{r,i} = 0` for all $`r \ge r_*`. -/
@[blueprint "def:chain-basis"]
def h : ℕ → ℕ → G.E
  | 0 => G.rowv (fun _ => 0) 0
  | r + 1 => G.rowv (h r) (r + 1)

/-- The chain in linear order: `ch (r * per + i) = h r i`. -/
def ch (j : ℕ) : G.E := G.h (j / G.c) (j % G.c)

theorem rowv_of_le (prev : ℕ → G.E) {r : ℕ} (hr : G.rstar ≤ r) (i : ℕ) : G.rowv prev r i = 0 := by
  rw [rowv, ite_eq_left hr]

theorem rowv_copy (prev : ℕ → G.E) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s)
    (i : ℕ) :
    G.rowv prev r i = if i < d then (s : ℂ) • G.J r ((t ^ i) e) else G.g r i := by
  rw [rowv, ite_eq_right (not_le.2 hr), hk]

theorem rowv_recur (prev : ℕ → G.E) {r : ℕ} (hr : r < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) (i : ℕ) :
    G.rowv prev r i =
      if i < n then psum G.l a (fun k => prev (i + k)) + (Γ : ℂ) • G.φ r i else G.g r i := by
  rw [rowv, ite_eq_right (not_le.2 hr), hk]

theorem rowv_gap (prev : ℕ → G.E) {r : ℕ} (hr : r < G.rstar) {i : ℕ} (hi : G.n r ≤ i) :
    G.rowv prev r i = G.g r i := by
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.n_copy hk] at hi
    rw [G.rowv_copy prev hr hk, ite_eq_right (not_lt.2 hi)]
  · rw [G.n_recur hk] at hi
    rw [G.rowv_recur prev hr hk, ite_eq_right (not_lt.2 hi)]

theorem h_of_le {r : ℕ} (hr : G.rstar ≤ r) (i : ℕ) : G.h r i = 0 := by
  cases r with
  | zero => rw [h, G.rowv_of_le _ hr]
  | succ r => rw [h, G.rowv_of_le _ hr]

theorem h_copy {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s) {i : ℕ} (hi : i < d) :
    G.h r i = (s : ℂ) • G.J r ((t ^ i) e) := by
  cases r with
  | zero => rw [h, G.rowv_copy _ hr hk, ite_eq_left hi]
  | succ r => rw [h, G.rowv_copy _ hr hk, ite_eq_left hi]

theorem h_gap {r : ℕ} (hr : r < G.rstar) {i : ℕ} (hi : G.n r ≤ i) : G.h r i = G.g r i := by
  cases r with
  | zero => rw [h, G.rowv_gap _ hr hi]
  | succ r => rw [h, G.rowv_gap _ hr hi]

theorem h_recur {r : ℕ} (hr : r + 1 < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head (r + 1) = .recur n a Γ) {i : ℕ} (hi : i < n) :
    G.h (r + 1) i = psum G.l a (fun k => G.h r (i + k)) + (Γ : ℂ) • G.φ (r + 1) i := by
  rw [h, G.rowv_recur _ hr hk, ite_eq_left hi]

theorem h_eq_zero_of_le (hG : G.Valid) (r : ℕ) {i : ℕ} (hi : G.c ≤ i) : G.h r i = 0 := by
  by_cases hr : r < G.rstar
  · have h1 := hG.n_le r
    have h2 := hG.c_ge
    rw [G.h_gap hr (by omega), Grid.g, G.φ_eq_zero (fun h => by omega), smul_zero]
  · exact G.h_of_le (not_lt.1 hr) i

/-- In the degenerate case `per = 0` the whole chain vanishes. -/
theorem h_eq_zero_of_per (hper : G.c = 0) (r i : ℕ) : G.h r i = 0 := by
  have hφ : ∀ r i, G.φ r i = 0 := fun r i => G.φ_eq_zero (fun h => by omega)
  have hJ : ∀ r (v : K), G.J r v = 0 := fun r v => by
    rw [J_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hφ, smul_zero]
  have hg : ∀ r i, G.g r i = 0 := fun r i => by rw [Grid.g, hφ, smul_zero]
  have key : ∀ prev : ℕ → G.E, (∀ i, prev i = 0) → ∀ r i, G.rowv prev r i = 0 := by
    intro prev hprev r i
    by_cases hr : r < G.rstar
    · rcases hk : G.head r with s | ⟨n, a, Γ⟩
      · rw [G.rowv_copy prev hr hk, hJ, hg, smul_zero, ite_self]
      · rw [G.rowv_recur prev hr hk, hφ, hg, smul_zero, add_zero]
        simp only [hprev, psum_zero, ite_self]
    · exact G.rowv_of_le prev (not_lt.1 hr) i
  induction r generalizing i with
  | zero =>
    rw [h]
    exact key _ (fun _ => rfl) 0 i
  | succ r ih =>
    rw [h]
    exact key _ ih (r + 1) i

theorem ch_eq_zero {j : ℕ} (hj : G.rstar * G.c ≤ j) : G.ch j = 0 := by
  rcases Nat.eq_zero_or_pos G.c with hper | hper
  · exact G.h_eq_zero_of_per hper _ _
  · exact G.h_of_le ((Nat.le_div_iff_mul_le hper).2 hj) _

/-- `ch (r * per + i) = h r i` for `i < per`. -/
theorem ch_mul_add (r : ℕ) {i : ℕ} (hi : i < G.c) : G.ch (r * G.c + i) = G.h r i := by
  have hper : 0 < G.c := by omega
  rw [ch, mul_comm, Nat.mul_add_div hper, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi]

/-- The value of $`\Gamma S` at the last head position $`n - 1` of a recur row $`r` with polynomial
$`N`: $`\varepsilon_r\rho^n\varphi_{r,n} - \sum_k N_k\,h_{r-1,n+k}`. -/
def recEnd (r n : ℕ) (a : ℂ[X]) : G.E := G.g r n - psum G.l a (fun k => G.h (r - 1) (n + k))

/-! ### The operator `S` (by its table) -/

/-- The value of `S` at a gap position `(r, i)`. -/
def gapS (r i : ℕ) : G.E :=
  if i + 1 < G.c then (G.ρ : ℂ) • G.φ r (i + 1)
  else ((G.γ r * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0

/-- The table of `S`. -/
def tabS (p : Fin G.rstar × Fin G.c) : G.E :=
  match G.head p.1 with
  | .copy s =>
      if h : (p.2 : ℕ) < d then
        G.J p.1 (t (G.u p.1 ⟨p.2, h⟩)) + (coord t e (d - 1) (G.u p.1 ⟨p.2, h⟩) / (s : ℂ)) • G.g p.1 d
      else G.gapS p.1 p.2
  | .recur n a Γ =>
      if (p.2 : ℕ) + 1 < n then G.φ p.1 (p.2 + 1)
      else if (p.2 : ℕ) + 1 = n then (Γ : ℂ)⁻¹ • G.recEnd p.1 n a
      else G.gapS p.1 p.2

set_option doc.verso true in
/-- The operator $`S` on the space $`E` of a grid advances the chain basis in lexicographic
order: $`Sh_{r,i} = h_{r,i+1}` for $`i < c - 1` and $`Sh_{r,c-1} = h_{r+1,0}`. Thus $`S` is
nilpotent with a single Jordan block of size $`r_*c`, $`h_{0,0}` is a cyclic vector, and
$`S^ch_{r,i} = h_{r+1,i}`.

In Lean, $`S` is defined by its values on the coordinates, as given by Lemma 2.1(a); the
relations above are then proved. -/
@[blueprint "def:grid-operator"]
def S : G.E →L[ℂ] G.E := tab (G.tabS)

/-- The table of the main part `D`: `t` on the copies, the weighted shift elsewhere. -/
def tabD (p : Fin G.rstar × Fin G.c) : G.E :=
  match G.head p.1 with
  | .copy _ => if h : (p.2 : ℕ) < d then G.J p.1 (t (G.u p.1 ⟨p.2, h⟩)) else G.gapD p.1 p.2
  | .recur _ _ _ => G.tabDf p

set_option doc.verso true in
/-- The _comparison operator_ $`D` of a grid leaves invariant the span of each head and of each
gap, and acts there as $`J_rtJ_r^*` on a copy head, as the truncated shift of weight $`1` on a
recursion head, and as the truncated shift of weight $`\rho` on a gap (with respect to the
coordinates $`\phi_{r,i}`). -/
@[blueprint "def:comparison"]
def D : G.E →L[ℂ] G.E := tab (G.tabD)

/-! ### The table of `S` in terms of `φ` and `J` -/

/-- `S` at a standard basis vector is the table entry. -/
theorem S_φ {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) :
    G.S (G.φ r i) = G.tabS (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [S, G.φ_of_lt hr hi, tab_single]

/-- The table of `S` on a copy row. -/
theorem tabS_copy {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) {s : ℝ} (hk : G.head r = .copy s) :
    G.tabS (⟨r, hr⟩, ⟨i, hi⟩) =
      if h : i < d then
        G.J r (t (G.u r ⟨i, h⟩)) + (coord t e (d - 1) (G.u r ⟨i, h⟩) / (s : ℂ)) • G.g r d
      else G.gapS r i := by
  simp only [tabS, hk]

/-- The table of `S` on a recur row. -/
theorem tabS_recur {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) :
    G.tabS (⟨r, hr⟩, ⟨i, hi⟩) =
      if i + 1 < n then G.φ r (i + 1)
      else if i + 1 = n then (Γ : ℂ)⁻¹ • G.recEnd r n a
      else G.gapS r i := by
  simp only [tabS, hk]

/-- At a gap position the table entry is `gapS`. -/
theorem tabS_gap {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) (hl : G.n r ≤ i) :
    G.tabS (⟨r, hr⟩, ⟨i, hi⟩) = G.gapS r i := by
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.n_copy hk] at hl
    rw [G.tabS_copy hr hi hk, dite_eq_right (not_lt.2 hl)]
  · rw [G.n_recur hk] at hl
    rw [G.tabS_recur hr hi hk, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem S_φ_gap (hG : G.Valid) {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i) (hi' : i + 1 < G.c) :
    G.S (G.φ r i) = (G.ρ : ℂ) • G.φ r (i + 1) := by
  have _ := hG
  rw [G.S_φ hr (by omega), G.tabS_gap hr _ hi, gapS, ite_eq_left hi']

theorem S_φ_rowend (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) :
    G.S (G.φ r (G.c - 1)) = ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0 := by
  have h1 := hG.n_le r
  have h2 := hG.c_ge
  rw [G.S_φ hr (by omega), G.tabS_gap hr _ (by omega), gapS, ite_eq_right (by omega)]

theorem S_φ_recur (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) {i : ℕ} (hi : i + 1 < n) :
    G.S (G.φ r i) = G.φ r (i + 1) := by
  have h1 := (hG.recur_ok _ _ _ _ hk).2.1
  have h2 := hG.c_ge
  rw [G.S_φ hr (by omega), G.tabS_recur hr _ hk, ite_eq_left hi]

theorem S_φ_recEnd (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) (hn : 0 < n) :
    G.S (G.φ r (n - 1)) = (Γ : ℂ)⁻¹ • G.recEnd r n a := by
  have h1 := (hG.recur_ok _ _ _ _ hk).2.1
  have h2 := hG.c_ge
  rw [G.S_φ hr (by omega), G.tabS_recur hr _ hk, ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- `S` at a copy-head position (the table entry). -/
theorem S_φ_copy (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s)
    (i : Fin d) :
    G.S (G.φ r i) = G.J r (t (G.u r i)) + (coord t e (d - 1) (G.u r i) / (s : ℂ)) • G.g r d := by
  rw [G.S_φ hr (lt_trans i.2 hG.d_lt_c), G.tabS_copy hr _ hk, dite_eq_left i.2]

/-- On a copy row with scale $`\sigma`,
$`S\iota_r v = \iota_r(tv) + \sigma^{-1}\tau(v)\,h_{r,d}`, where $`\tau(v)` is the coefficient of
$`t^{d-1}e` in $`v`. -/
theorem S_J (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s) (v : K) :
    G.S (G.J r v) = G.J r (t v) + (coord t e (d - 1) v / (s : ℂ)) • G.g r d := by
  have h2 : G.S (G.J r v) = ∑ i : Fin d,
      ⟪G.u r i, v⟫_ℂ • (G.J r (t (G.u r i)) + (coord t e (d - 1) (G.u r i) / (s : ℂ)) • G.g r d) := by
    rw [J_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, G.S_φ_copy hG hr hk]
  rw [h2]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [← map_smul, ← map_sum, (G.u r).sum_repr']
  · simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    conv_rhs => rw [← (G.u r).sum_repr' v, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc]

/-! ### The chain relations -/

/-- `S` maps the gap vector at `(r, i)` to the next one. -/
theorem S_g (hG : G.Valid) {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i)
    (hi' : i + 1 < G.c) : G.S (G.g r i) = G.g r (i + 1) := by
  rw [Grid.g, map_smul, G.S_φ_gap hG hr hi hi', smul_smul, Grid.g]
  congr 1
  push_cast
  ring

private theorem S_h_gap (hG : G.Valid) {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i)
    (hi' : i + 1 < G.c) : G.S (G.h r i) = G.h r (i + 1) := by
  rw [G.h_gap hr hi, G.h_gap hr (by omega), G.S_g hG hr hi hi']

private theorem S_h_copy (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ}
    (hk : G.head r = .copy s) {i : ℕ} (hi : i + 1 < G.c) :
    G.S (G.h r i) = G.h r (i + 1) := by
  by_cases hid : i < d
  · rw [G.h_copy hr hk hid, map_smul, G.S_J hG hr hk, hG.block.top_pow i hid]
    have ht : t ((t ^ i) e) = (t ^ (i + 1)) e := by
      rw [pow_succ']
      rfl
    by_cases hid' : i + 1 < d
    · rw [ite_eq_right (by omega), zero_div, zero_smul, add_zero, G.h_copy hr hk hid', ht]
    · have hd : i + 1 = d := by omega
      rw [ite_eq_left hd, ht, hd, hG.block.pow_finrank, _root_.zero_apply, map_zero, zero_add, smul_smul,
        mul_one_div_cancel (hG.copy_ne hk), one_smul, G.h_gap hr (G.n_copy hk).le]
  · exact G.S_h_gap hG hr (by rw [G.n_copy hk]; omega) hi

theorem S_h (hG : G.Valid) (r : ℕ) {i : ℕ} (hi : i + 1 < G.c) :
    G.S (G.h r i) = G.h r (i + 1) := by
  induction r generalizing i with
  | zero =>
    obtain ⟨s, hk⟩ := hG.row0
    exact G.S_h_copy hG hG.rstar_pos hk hi
  | succ r ih =>
    by_cases hr : r + 1 < G.rstar
    · rcases hk : G.head (r + 1) with s | ⟨n, a, Γ⟩
      · exact G.S_h_copy hG hr hk hi
      · have hn := (hG.recur_ok _ _ _ _ hk).2.1
        have hc := hG.c_ge
        by_cases hin : i < n
        · have e : psum G.l a (fun k => G.S (G.h r (i + k))) =
              psum G.l a (fun k => G.h r (i + 1 + k)) :=
            psum_congr G.l a fun k hk' => by
              rw [ih (by omega : i + k + 1 < G.c)]
              congr 1
              omega
          rw [G.h_recur hr hk hin, map_add, map_smul, map_psum, e]
          by_cases hin' : i + 1 < n
          · rw [G.S_φ_recur hG hr hk hin', G.h_recur hr hk hin']
          · obtain rfl : n = i + 1 := by omega
            have h := G.S_φ_recEnd hG hr hk (Nat.succ_pos i)
            simp only [Nat.add_sub_cancel] at h
            rw [h, smul_smul, mul_inv_cancel₀ (hG.recur_ne hk), one_smul,
              G.h_gap hr (G.n_recur hk).le, recEnd, Nat.add_sub_cancel]
            abel
        · exact G.S_h_gap hG hr (by rw [G.n_recur hk]; omega) hi
    · rw [G.h_of_le (not_lt.1 hr), G.h_of_le (not_lt.1 hr), map_zero]

theorem S_h_last (hG : G.Valid) (r : ℕ) :
    G.S (G.h r (G.c - 1)) = G.h (r + 1) 0 := by
  by_cases hr : r < G.rstar
  · have h1 := hG.n_le r
    have h2 := hG.c_ge
    rw [G.h_gap hr (by omega), Grid.g, map_smul, G.S_φ_rowend hG hr, smul_smul,
      mul_inv_cancel₀ (hG.gap_ne r _), one_smul]
  · rw [G.h_of_le (not_lt.1 hr), G.h_of_le (by omega : G.rstar ≤ r + 1), map_zero]

/-- $`S` maps each chain vector to the next one. -/
theorem S_ch (hG : G.Valid) (j : ℕ) : G.S (G.ch j) = G.ch (j + 1) := by
  have hper : 0 < G.c := hG.c_pos
  have hm : j % G.c < G.c := Nat.mod_lt _ hper
  have hj : j / G.c * G.c + j % G.c = j := Nat.div_add_mod' j G.c
  by_cases h : j % G.c + 1 < G.c
  · have h2 : G.ch (j + 1) = G.h (j / G.c) (j % G.c + 1) := by
      rw [← G.ch_mul_add (j / G.c) h, ← add_assoc, hj]
    rw [h2, ch, G.S_h hG _ h]
  · have h3 : j % G.c = G.c - 1 := by omega
    have h2 : G.ch (j + 1) = G.h (j / G.c + 1) 0 := by
      rw [← G.ch_mul_add (j / G.c + 1) hper]
      congr 1
      rw [add_zero, add_mul, one_mul]
      omega
    rw [h2, ch, h3, G.S_h_last hG]

theorem S_pow_ch (hG : G.Valid) (k j : ℕ) : (G.S ^ k) (G.ch j) = G.ch (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, G.S_ch hG, ih, add_assoc, add_comm 1 k]

theorem S_pow_h (hG : G.Valid) (r : ℕ) {i k : ℕ} (hik : i + k < G.c) :
    (G.S ^ k) (G.h r i) = G.h r (i + k) := by
  rw [← G.ch_mul_add r (by omega : i < G.c), G.S_pow_ch hG, add_assoc,
    G.ch_mul_add r hik]

/-- $`S^\pi h_{r,i} = h_{r+1,i}` for $`i < \pi`: the power $`S^\pi` maps each row of the chain to the
next one (with $`h_{R,i} = 0`). -/
theorem S_pow_c_h (hG : G.Valid) (r : ℕ) {i : ℕ} (hi : i < G.c) :
    (G.S ^ G.c) (G.h r i) = G.h (r + 1) i := by
  rw [← G.ch_mul_add r hi, G.S_pow_ch hG, ← G.ch_mul_add (r + 1) hi]
  congr 1
  ring

/-! ### The standard basis and the copies in terms of the chain -/

/-- A gap basis vector is a multiple of the chain vector. -/
theorem φ_eq_gap (hG : G.Valid) {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i) :
    G.φ r i = ((G.γ r * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h r i := by
  rw [G.h_gap hr hi, Grid.g, smul_smul, inv_mul_cancel₀ (hG.gap_ne r i), one_smul]

/-- A recur-head basis vector in terms of the chain. -/
theorem φ_eq_recur (hG : G.Valid) {r : ℕ} (hr : r + 1 < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head (r + 1) = .recur n a Γ) {i : ℕ} (hi : i < n) :
    G.φ (r + 1) i =
      (Γ : ℂ)⁻¹ • (G.h (r + 1) i - psum G.l a (fun k => G.h r (i + k))) := by
  have h : G.h (r + 1) i - psum G.l a (fun k => G.h r (i + k)) = (Γ : ℂ) • G.φ (r + 1) i := by
    rw [G.h_recur hr hk hi]
    abel
  rw [h, smul_smul, inv_mul_cancel₀ (hG.recur_ne hk), one_smul]

/-- A copy in terms of the chain: `J r v = Σ_l (c_l(v) / s) • h r l`. -/
theorem J_eq_sum_h (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s)
    (v : K) : G.J r v = ∑ l : Fin d, (coord t e l v / (s : ℂ)) • G.h r l := by
  conv_lhs => rw [← hG.block.sum_coord v, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, G.h_copy hr hk l.2, smul_smul, div_mul_cancel₀ _ (hG.copy_ne hk)]

/-- Every `h r i` (also out of range, where it is zero) lies in the span of the chain. -/
theorem h_mem_span_ch (hG : G.Valid) (r i : ℕ) :
    G.h r i ∈ Submodule.span ℂ (Set.range fun j : Fin (G.rstar * G.c) => G.ch j) := by
  by_cases hr : r < G.rstar
  · by_cases hi : i < G.c
    · have hlt : r * G.c + i < G.rstar * G.c :=
        calc r * G.c + i < r * G.c + G.c := by omega
          _ = (r + 1) * G.c := by ring
          _ ≤ G.rstar * G.c := Nat.mul_le_mul_right _ hr
      exact Submodule.subset_span ⟨⟨r * G.c + i, hlt⟩, G.ch_mul_add r hi⟩
    · rw [G.h_eq_zero_of_le hG r (not_lt.1 hi)]
      exact Submodule.zero_mem _
  · rw [G.h_of_le (not_lt.1 hr)]
    exact Submodule.zero_mem _

/-- Every standard basis vector lies in the span of the chain. -/
theorem φ_mem_span_ch (hG : G.Valid) (r i : ℕ) :
    G.φ r i ∈ Submodule.span ℂ (Set.range fun j : Fin (G.rstar * G.c) => G.ch j) := by
  have hm := G.h_mem_span_ch hG
  by_cases hr : r < G.rstar
  swap
  · rw [G.φ_eq_zero (fun h => hr h.1)]
    exact Submodule.zero_mem _
  by_cases hi : G.n r ≤ i
  · rw [G.φ_eq_gap hG hr hi]
    exact Submodule.smul_mem _ _ (hm r i)
  · rcases hk : G.head r with s | ⟨n, a, Γ⟩
    · rw [G.n_copy hk] at hi
      have h := G.J_u r ⟨i, not_le.1 hi⟩
      rw [← h, G.J_eq_sum_h hG hr hk]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hm r l)
    · rw [G.n_recur hk] at hi
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hG.recur_pos hk; omega⟩
      rw [G.φ_eq_recur hG hr hk (not_le.1 hi)]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hm _ _)
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hm _ _)))

theorem span_ch (hG : G.Valid) :
    Submodule.span ℂ (Set.range fun j : Fin (G.rstar * G.c) => G.ch j) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← G.sum_smul_φ x]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (G.φ_mem_span_ch hG _ _)

/-- Every vector lies in the span of the chain. -/
theorem mem_span_ch (hG : G.Valid) (x : G.E) :
    x ∈ Submodule.span ℂ (Set.range fun j : Fin (G.rstar * G.c) => G.ch j) := by
  rw [G.span_ch hG]
  exact Submodule.mem_top

theorem S_pow_card (hG : G.Valid) : G.S ^ (G.rstar * G.c) = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [_root_.zero_apply]
  induction G.mem_span_ch hG x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [G.S_pow_ch hG]
    exact G.ch_eq_zero (by omega)
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem finrank_E : finrank ℂ G.E = G.rstar * G.c := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- §2.b: `S` is nilpotent (with `S^(r_* c) = 0`, `Grid.S_pow_card`), and `h_{0,0}` is a cyclic vector:
`(E, S, h_{0,0})` is a block, of dimension `r_* c` (`Grid.finrank_E`). -/
theorem isBlock_S (hG : G.Valid) : IsBlock G.S (G.h 0 0) where
  finrank_pos := by
    rw [G.finrank_E]
    exact Nat.mul_pos hG.rstar_pos hG.c_pos
  nilpotent := ⟨_, G.S_pow_card hG⟩
  cyclic := fun ξ => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (G.mem_span_ch hG ξ)
    refine ⟨∑ j : Fin (G.rstar * G.c), C (a j) * X ^ (j : ℕ), ?_⟩
    have h0 : G.h 0 0 = G.ch 0 := by rw [ch, Nat.zero_div, Nat.zero_mod]
    rw [map_sum, _root_.sum_apply, h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, mul_apply_eq_comp, G.S_pow_ch hG, zero_add,
      Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self]

/-- The range of $`S^k` is spanned by the chain vectors of index at least $`k`. -/
theorem S_pow_mem_span (hG : G.Valid) (k : ℕ) (x : G.E) :
    (G.S ^ k) x ∈ Submodule.span ℂ (Set.range fun j : ℕ => G.ch (k + j)) := by
  induction G.mem_span_ch hG x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [G.S_pow_ch hG, add_comm]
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

theorem Sc_φ_gap (hG : G.Valid) {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i) (hi' : i < G.c) :
    (G.S ^ G.c) (G.φ r i) = ((G.γ r * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h (r + 1) i := by
  rw [G.φ_eq_gap hG hr hi, map_smul, G.S_pow_c_h hG r hi']

theorem Sc_φ_recur (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) {i : ℕ} (hi : i < n) :
    (G.S ^ G.c) (G.φ r i) =
      (Γ : ℂ)⁻¹ • (G.h (r + 1) i - psum G.l a (fun k => G.h r (i + k))) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hG.recur_pos hk; omega⟩
  have hn := (hG.recur_ok _ _ _ _ hk).2.1
  have hc := hG.c_ge
  rw [G.φ_eq_recur hG hr hk hi, map_smul, map_sub, map_psum,
    G.S_pow_c_h hG _ (by omega : i < G.c)]
  congr 2
  exact psum_congr G.l a fun k hk' => G.S_pow_c_h hG _ (by omega)

/-- On a copy row $`r` with scale $`\sigma`,
$`S^\pi \iota_r v = \sum_{l<d} \sigma^{-1} c_l(v)\, h_{r+1,l}`, where $`c_l(v)` are the coordinates
of $`v` in the basis $`(t^l e)`. -/
theorem Sc_J (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s) (v : K) :
    (G.S ^ G.c) (G.J r v) = ∑ l : Fin d, (coord t e l v / (s : ℂ)) • G.h (r + 1) l := by
  rw [G.J_eq_sum_h hG hr hk, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, G.S_pow_c_h hG r (lt_trans l.2 hG.d_lt_c)]


/-- Lemma 2.1(b), copy head: `S^c J_r t^i e = s_r⁻¹ h_{r+1,i}`. -/
theorem Sc_J_pow (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {s : ℝ} (hk : G.head r = .copy s)
    {i : ℕ} (hi : i < d) : (G.S ^ G.c) (G.J r ((t ^ i) e)) = (s : ℂ)⁻¹ • G.h (r + 1) i := by
  have h1 : G.J r ((t ^ i) e) = (s : ℂ)⁻¹ • G.h r i := by
    rw [G.h_copy hr hk hi, smul_smul, inv_mul_cancel₀ (hG.copy_ne hk), one_smul]
  rw [h1, map_smul, G.S_pow_c_h hG r (lt_trans hi hG.d_lt_c)]

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1(a)** (`lem:coordinates`, one step), for a row `r < r_*`:
* (2.3) in the gap, `S φ_{r,i} = ρ φ_{r,i+1}` for `n_r ≤ i < c - 1`, and
  `S φ_{r,c-1} = h_{r+1,0} / (γ_r ρ^{c-1})`;
* (2.4) on a copy head, `S J_r v = J_r t v + (ℓ_{d-1}(v) / s_r) g_{r,d}`;
* on a recursion head, `S φ_{r,i} = φ_{r,i+1}` for `i < n_r - 1`, and
  (2.5) `S φ_{r,n_r-1} = Γ_r⁻¹ (g_{r,n_r} - Σ_j a_{r,j} h_{r-1,n_r+j})`. -/
theorem coordinates_a (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) :
    (∀ i, G.n r ≤ i → i < G.c - 1 → G.S (G.φ r i) = (G.ρ : ℂ) • G.φ r (i + 1)) ∧
    G.S (G.φ r (G.c - 1)) = ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0 ∧
    (∀ s, G.head r = .copy s → ∀ v : K,
      G.S (G.J r v) = G.J r (t v) + (coord t e (d - 1) v / (s : ℂ)) • G.g r d) ∧
    (∀ n a Γ, G.head r = .recur n a Γ →
      (∀ i, i < n - 1 → G.S (G.φ r i) = G.φ r (i + 1)) ∧
      G.S (G.φ r (n - 1)) =
        (Γ : ℂ)⁻¹ • (G.g r n - psum G.l a (fun j => G.h (r - 1) (n + j)))) := by
  refine ⟨fun i hi hi' => G.S_φ_gap hG hr hi (by omega), G.S_φ_rowend hG hr,
    fun s hk v => G.S_J hG hr hk v, fun n a Γ hk => ⟨fun i hi => G.S_φ_recur hG hr hk (by omega),
      G.S_φ_recEnd hG hr hk (hG.recur_ok _ _ _ _ hk).1⟩⟩

/-- **Lemma 2.1(b)** (`lem:coordinates`, one row), for a row `r < r_*`:
* in the gap, `S^c φ_{r,i} = (γ_r ρ^i)⁻¹ h_{r+1,i}` for `n_r ≤ i < c`;
* on a copy head, `S^c J_r t^i e = s_r⁻¹ h_{r+1,i}` for `i < d`;
* (2.6) on a recursion head, `S^c φ_{r,i} = Γ_r⁻¹ (h_{r+1,i} - Σ_j a_{r,j} h_{r,i+j})` for `i < n_r`. -/
theorem coordinates_b (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) :
    (∀ i, G.n r ≤ i → i < G.c →
      (G.S ^ G.c) (G.φ r i) = ((G.γ r * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h (r + 1) i) ∧
    (∀ s, G.head r = .copy s → ∀ i, i < d →
      (G.S ^ G.c) (G.J r ((t ^ i) e)) = (s : ℂ)⁻¹ • G.h (r + 1) i) ∧
    (∀ n a Γ, G.head r = .recur n a Γ → ∀ i, i < n →
      (G.S ^ G.c) (G.φ r i) =
        (Γ : ℂ)⁻¹ • (G.h (r + 1) i - psum G.l a (fun j => G.h r (i + j)))) :=
  ⟨fun _ hi hi' => G.Sc_φ_gap hG hr hi hi', fun _ hk _ hi => G.Sc_J_pow hG hr hk hi,
    fun _ _ _ hk _ hi => G.Sc_φ_recur hG hr hk hi⟩

set_option doc.verso true in
/-- Let $`r < r_*` be a row of a grid.
(a) One step. In the gap of row $`r`, $`S\phi_{r,i} = \rho\,\phi_{r,i+1}` ($`n_r \le i < c - 1`)
and $`S\phi_{r,c-1} = h_{r+1,0}/(\gamma_r\rho^{c-1})`. On a copy head,
$`SJ_rv = J_rtv + \frac{\xi_{d-1}(v)}{s_r}\,g_{r,d}` ($`v \in K`). On a recursion head,
$`S\phi_{r,i} = \phi_{r,i+1}` for $`0 \le i < n_r - 1`, and
$`S\phi_{r,n_r-1} = \frac1{\Gamma_r}\bigl(g_{r,n_r} - \sum_{j=0}^{\ell}a_{r,j}\,h_{r-1,n_r+j}\bigr)`.
(b) One row. In the gap of row $`r`, $`S^c\phi_{r,i} = (\gamma_r\rho^i)^{-1}h_{r+1,i}`. On a copy
head, $`S^cJ_rt^ie = s_r^{-1}h_{r+1,i}`. On a recursion head,
$`S^c\phi_{r,i} = \frac1{\Gamma_r}\bigl(h_{r+1,i} - \sum_{j=0}^{\ell}a_{r,j}\,h_{r,i+j}\bigr)`
($`0 \le i < n_r`). -/
@[blueprint "lem:coordinates"]
theorem coordinates (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) :
    ((∀ i, G.n r ≤ i → i < G.c - 1 → G.S (G.φ r i) = (G.ρ : ℂ) • G.φ r (i + 1)) ∧
      G.S (G.φ r (G.c - 1)) = ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ)⁻¹ • G.h (r + 1) 0 ∧
      (∀ s, G.head r = .copy s → ∀ v : K,
        G.S (G.J r v) = G.J r (t v) + (coord t e (d - 1) v / (s : ℂ)) • G.g r d) ∧
      (∀ n a Γ, G.head r = .recur n a Γ →
        (∀ i, i < n - 1 → G.S (G.φ r i) = G.φ r (i + 1)) ∧
        G.S (G.φ r (n - 1)) =
          (Γ : ℂ)⁻¹ • (G.g r n - psum G.l a (fun j => G.h (r - 1) (n + j))))) ∧
    ((∀ i, G.n r ≤ i → i < G.c →
        (G.S ^ G.c) (G.φ r i) = ((G.γ r * G.ρ ^ i : ℝ) : ℂ)⁻¹ • G.h (r + 1) i) ∧
      (∀ s, G.head r = .copy s → ∀ i, i < d →
        (G.S ^ G.c) (G.J r ((t ^ i) e)) = (s : ℂ)⁻¹ • G.h (r + 1) i) ∧
      (∀ n a Γ, G.head r = .recur n a Γ → ∀ i, i < n →
        (G.S ^ G.c) (G.φ r i) =
          (Γ : ℂ)⁻¹ • (G.h (r + 1) i - psum G.l a (fun j => G.h r (i + j))))) :=
  ⟨G.coordinates_a hG hr, G.coordinates_b hG hr⟩

/-! ### The isometries `J_r` -/

/-- `J_r` maps `K` onto the span of the head coordinates `φ_{r,i}`, `i < d`. -/
theorem range_J (r : ℕ) :
    LinearMap.range (G.J r : K →ₗ[ℂ] G.E) = Submodule.span ℂ (Set.range fun i : Fin d => G.φ r i) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, J_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨G.u r i, G.J_u r i⟩

/-- The adjoint of `J_r` is `Ja r : x ↦ Σ_i ⟪φ_{r,i}, x⟫ u_i`. -/
theorem adjoint_J [CompleteSpace K] (r : ℕ) : ContinuousLinearMap.adjoint (G.J r) = G.Ja r := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x v
  rw [← inner_conj_symm, ← G.inner_J_left, inner_conj_symm]

end Grid

end

end Subset
