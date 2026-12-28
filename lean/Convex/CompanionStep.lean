import Convex.TowerStep

/-!
# The companion step

The real companion step of \[Badea, Section 3\], used in Proposition 5.3 (`prop:step`) of
`convex-ISP-05.tex` with $`c_{\mathrm{step}} = 7` and, in its phase version
\[Badea, Proposition 3.2(e)\], in the existence argument after Proposition 6.5.

* `exists_pairs`: \[Badea, Lemma 3.1\], with $`1 - \alpha z + \beta z^2` written as
  $`(1 - wz)(1 - w'z)`, where $`w + w'` and $`ww'` are real. The coefficients of $`1 - z^2` are
  cancelled one after the other, instead of using the binomial series.
* `companionY`: the operator $`y` on $`K^D`, $`D = 2\nu + 2`; its nilpotence is
  `companionY_pow_eq_zero`.
* `exists_companion`: the step for $`S = x + cR` with a complex number $`c \ne 0`,
  $`|c|\|R\| \le \tau`. The step with a phase $`\lambda` is the case $`c = \lambda\varepsilon`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-! ## Real quadratic factors -/

section Factors

/-- $`p` is a product of factors $`(1 - wz)(1 - w'z)` with $`|w|, |w'| \le r` and real
$`w + w'`, $`ww'`. -/
def IsFactors (r : ℝ) (p : ℝ[X]) : Prop :=
  ∃ l : List (ℂ × ℂ), (∀ v ∈ l, ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ r ∧ (v.1 + v.2).im = 0 ∧ (v.1 * v.2).im = 0) ∧
    p.map (algebraMap ℝ ℂ) = (l.map fun v => (1 - C v.1 * X) * (1 - C v.2 * X)).prod

theorem IsFactors.one (r : ℝ) : IsFactors r 1 := ⟨[], by simp, by simp⟩

theorem IsFactors.mul {r : ℝ} {p q : ℝ[X]} (hp : IsFactors r p) (hq : IsFactors r q) :
    IsFactors r (p * q) := by
  obtain ⟨l, hl, e⟩ := hp
  obtain ⟨l', hl', e'⟩ := hq
  refine ⟨l ++ l', fun v hv => ?_, by simp [e, e']⟩
  rcases List.mem_append.1 hv with h | h
  exacts [hl v h, hl' v h]

theorem IsFactors.pow {r : ℝ} {p : ℝ[X]} (hp : IsFactors r p) (n : ℕ) : IsFactors r (p ^ n) := by
  induction n with
  | zero => simpa using IsFactors.one r
  | succ n ih => rw [pow_succ]; exact ih.mul hp

private theorem exists_factor_of_natDegree_le_one {r : ℝ} (hr : 0 ≤ r) {P : ℂ[X]}
    (hdeg : P.natDegree ≤ 1) (h0 : P.coeff 0 = 1) (hroot : ∀ z, P.eval z = 0 → 1 ≤ r * ‖z‖) :
    ∃ w : ℂ, ‖w‖ ≤ r ∧ P = 1 - C w * X := by
  have hP : P = 1 - C (-P.coeff 1) * X := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg, h0]
    simp [add_comm]
  refine ⟨-P.coeff 1, ?_, hP⟩
  set w := -P.coeff 1
  by_cases hw : w = 0
  · simpa [hw] using hr
  have h := hroot w⁻¹ (by rw [hP]; simp [hw])
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 hw)] at h
  linarith

private theorem exists_factors_of_natDegree_le_two {r : ℝ} (hr : 0 ≤ r) {P : ℂ[X]}
    (hdeg : P.natDegree ≤ 2) (h0 : P.coeff 0 = 1) (hroot : ∀ z, P.eval z = 0 → 1 ≤ r * ‖z‖) :
    ∃ w w' : ℂ, ‖w‖ ≤ r ∧ ‖w'‖ ≤ r ∧ P = (1 - C w * X) * (1 - C w' * X) := by
  by_cases h1 : P.natDegree ≤ 1
  · obtain ⟨w, hw, e⟩ := exists_factor_of_natDegree_le_one hr h1 h0 hroot
    exact ⟨w, 0, hw, by simpa using hr, by simpa using e⟩
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP0]; exact_mod_cast (by omega : P.natDegree ≠ 0))
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := hroot 0 hz
    norm_num at this
  have hP : P = (1 - C z⁻¹ * X) * (C (-z) * Q) := by
    have e : (X - C z : ℂ[X]) = (1 - C z⁻¹ * X) * C (-z) := by
      have : C z⁻¹ * C z = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hz0, C_1]
      rw [C_neg]
      linear_combination -X * this
    rw [hQ, e, mul_assoc]
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hP0 hQ
  have hQdeg : Q.natDegree ≤ 1 := by
    have := congrArg natDegree hQ
    rw [natDegree_mul (X_sub_C_ne_zero z) hQ0, natDegree_X_sub_C] at this
    omega
  obtain ⟨w', hw', e⟩ := exists_factor_of_natDegree_le_one (P := C (-z) * Q) hr
    ((natDegree_C_mul_le _ _).trans hQdeg)
    (by have := congrArg (fun p : ℂ[X] => p.coeff 0) hP
        simp only [mul_coeff_zero] at this
        simpa [h0] using this.symm)
    (fun u hu => hroot u (by rw [hP, eval_mul, hu, mul_zero]))
  refine ⟨z⁻¹, w', ?_, hw', by rw [← e]; exact hP⟩
  have h := hroot z hz
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hz0)]
  exact h

/-- A real polynomial with constant term $`1`, all of whose complex roots have modulus at least
$`1/r`, is a product as in {name}`IsFactors`: factor it into irreducible real polynomials, which have
degree at most $`2`. -/
theorem isFactors_of_roots {r : ℝ} (hr : 0 ≤ r) (p : ℝ[X]) (h0 : p.coeff 0 = 1)
    (hroot : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → 1 ≤ r * ‖z‖) : IsFactors r p := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, h0, C_1]
    exact IsFactors.one r
  obtain ⟨g, hg, q, hq⟩ := exists_irreducible_of_natDegree_pos (Nat.pos_of_ne_zero hdeg)
  have hgq : g.coeff 0 * q.coeff 0 = 1 := by rw [← mul_coeff_zero, ← hq, h0]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hgq
  have hq0 : q ≠ 0 := by rintro rfl; simp at hgq
  -- normalize the factors to have constant term `1`
  set g' := C (g.coeff 0)⁻¹ * g
  set q' := C (g.coeff 0) * q
  have hp : p = g' * q' := by
    have : C (g.coeff 0)⁻¹ * C (g.coeff 0) = (1 : ℝ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ hg0, C_1]
    simp only [g', q']
    linear_combination hq - g * q * this
  have hdg : g'.natDegree = g.natDegree := natDegree_C_mul (inv_ne_zero hg0)
  have hdq : q'.natDegree = q.natDegree := natDegree_C_mul hg0
  have hdp : p.natDegree = g.natDegree + q.natDegree := by rw [hq, natDegree_mul hg.ne_zero hq0]
  have hg1 : 0 < g.natDegree := hg.natDegree_pos
  have hmap : p.map (algebraMap ℝ ℂ) = g'.map (algebraMap ℝ ℂ) * q'.map (algebraMap ℝ ℂ) := by
    rw [hp, Polynomial.map_mul]
  have hq' : IsFactors r q' := by
    refine ih _ (by omega) q' (by simpa [q'] using hgq) (fun z hz => hroot z ?_) rfl
    rw [hmap, eval_mul, hz, mul_zero]
  have hg' : IsFactors r g' := by
    have hc0 : g'.coeff 0 = 1 := by simp [g', hg0]
    obtain ⟨w, w', hw, hw', e⟩ := exists_factors_of_natDegree_le_two hr
      (P := g'.map (algebraMap ℝ ℂ))
      ((natDegree_map_le).trans (hdg.le.trans hg.natDegree_le_two)) (by simp [hc0])
      (fun z hz => hroot z (by rw [hmap, eval_mul, hz, zero_mul]))
    have e2 : g'.map (algebraMap ℝ ℂ) = C (w * w') * X ^ 2 + C (-(w + w')) * X + C 1 := by
      rw [e]; simp only [C_mul, C_neg, C_add, C_1]; ring
    have c1 := congrArg (fun p : ℂ[X] => (p.coeff 1).im) e2
    have c2 := congrArg (fun p : ℂ[X] => (p.coeff 2).im) e2
    simp only [coeff_map, Complex.coe_algebraMap, Complex.ofReal_im] at c1 c2
    have c1' : (C (w * w') * X ^ 2 + C (-(w + w')) * X + C 1 : ℂ[X]).coeff 1 = -(w + w') := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have c2' : (C (w * w') * X ^ 2 + C (-(w + w')) * X + C 1 : ℂ[X]).coeff 2 = w * w' := by
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [c1', Complex.neg_im] at c1
    rw [c2'] at c2
    exact ⟨[(w, w')], by simpa using ⟨hw, hw', by simpa using (neg_eq_zero.1 c1.symm), by
      simpa using c2.symm⟩, by simpa using e⟩
  rw [hp]
  exact hg'.mul hq'

private theorem sq_dvd_one_sub_pow (a : ℝ[X]) (N : ℕ) : a ^ 2 ∣ (1 - a) ^ N - (1 - (N : ℝ[X]) * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * (1 - a) + N, ?_⟩
    push_cast
    rw [pow_succ]
    linear_combination (1 - a) * hu

/-- $`(1 - z^2)p \equiv 1 \pmod{z^n}` for a product $`p` as in {name}`IsFactors`. If this holds for
$`p` and the coefficient of $`z^n` in $`(1 - z^2)p` is $`c`, then it holds for
$`p(1 - \frac cN z^n)^N` modulo $`z^{n+1}`. -/
theorem exists_isFactors_dvd {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ p : ℝ[X], IsFactors r p ∧ X ^ n ∣ (1 - X ^ 2) * p - 1 := by
  induction n with
  | zero => exact ⟨1, IsFactors.one r, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp, s, hs⟩ := ih
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, IsFactors.one r, -X, by ring⟩
    set c := s.coeff 0
    obtain ⟨N, hN⟩ := exists_nat_gt (|c| / r ^ n)
    have hrn : 0 < r ^ n := pow_pos hr n
    have hN0 : (0 : ℝ) < N := (by positivity : 0 ≤ |c| / r ^ n).trans_lt hN
    rw [div_lt_iff₀ hrn] at hN
    set a : ℝ[X] := C (c / N) * X ^ n
    have hf : IsFactors r (1 - a) := by
      refine isFactors_of_roots hr.le _ (by simp [a, coeff_X_pow, hn.ne]) fun z hz => ?_
      have h1 : ((c / N : ℝ) : ℂ) * z ^ n = 1 := by
        simp only [a, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C,
          Polynomial.map_pow, map_X, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hz
        exact (sub_eq_zero.1 hz).symm
      have h2 : |c| / N * ‖z‖ ^ n = 1 := by
        have := congrArg norm h1
        rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast,
          norm_one] at this
      by_contra hlt
      have h3 : (r * ‖z‖) ^ n < 1 := pow_lt_one₀ (by positivity) (not_le.1 hlt) hn.ne'
      have h4 : |c| / N ≤ r ^ n := by rw [div_le_iff₀ hN0]; linarith
      rw [mul_pow] at h3
      nlinarith [mul_le_mul_of_nonneg_right h4 (pow_nonneg (norm_nonneg z) n)]
    refine ⟨p * (1 - a) ^ N, hp.mul (hf.pow N), ?_⟩
    obtain ⟨u, hu⟩ := sq_dvd_one_sub_pow a N
    obtain ⟨s', hs'⟩ := X_dvd_iff.2 (show (s - C c).coeff 0 = 0 by simp [c])
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hNa : (N : ℝ[X]) * a = C c * X ^ (k + 1) := by
      simp only [a]
      rw [← mul_assoc, ← C_eq_natCast, ← C_mul, mul_div_cancel₀ _ hN0.ne']
    have ha2 : a ^ 2 = X ^ (k + 1 + 1) * (C (c / N) ^ 2 * X ^ k) := by simp only [a]; ring
    refine ⟨s' - X ^ k * s * C c + (1 + X ^ (k + 1) * s) * (C (c / N) ^ 2 * X ^ k) * u, ?_⟩
    rw [hNa, ha2] at hu
    linear_combination (1 - a) ^ N * hs + (1 + X ^ (k + 1) * s) * hu + X ^ (k + 1) * hs'

/-- \[Badea, Lemma 3.1\], with the multipliers in the order of the slots: $`w_0 = -1`,
$`w_{2\nu+1} = 1`, and the pairs $`(w_{2\ell+1}, w_{2\ell+2})`, $`0 \le \ell < \nu`, are small, with
real sums and products. -/
theorem exists_pairs (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (ν : ℕ) (w : ℕ → ℂ), d ≤ ν ∧ w 0 = -1 ∧ w (2 * ν + 1) = 1 ∧
      (∀ l < ν, ‖w (2 * l + 1)‖ ≤ r ∧ ‖w (2 * l + 2)‖ ≤ r ∧
        (w (2 * l + 1) + w (2 * l + 2)).im = 0 ∧ (w (2 * l + 1) * w (2 * l + 2)).im = 0) ∧
      (X : ℂ[X]) ^ d ∣ (∏ k ∈ Finset.range (2 * ν + 2), (1 - C (w k) * X)) - 1 := by
  obtain ⟨p, ⟨l₀, hl₀, hp⟩, hdvd⟩ := exists_isFactors_dvd hr d
  obtain ⟨l, hlen, hl, hlp⟩ : ∃ l : List (ℂ × ℂ), d ≤ l.length ∧
      (∀ v ∈ l, ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ r ∧ (v.1 + v.2).im = 0 ∧ (v.1 * v.2).im = 0) ∧
      p.map (algebraMap ℝ ℂ) = (l.map fun v => (1 - C v.1 * X) * (1 - C v.2 * X)).prod := by
    refine ⟨l₀ ++ List.replicate d (0, 0), by simp, fun v hv => ?_, by simp [hp]⟩
    rcases List.mem_append.1 hv with h | h
    · exact hl₀ v h
    · rw [List.eq_of_mem_replicate h]; simp [hr.le]
  set ν := l.length
  let P : ℕ → ℂ × ℂ := fun i => l.getD i (0, 0)
  let w : ℕ → ℂ := fun k => if k = 0 then -1 else if k = 2 * ν + 1 then 1 else
    if k % 2 = 1 then (P (k / 2)).1 else (P (k / 2 - 1)).2
  have hw1 : ∀ i < ν, w (2 * i + 1) = (P i).1 := fun i hi => by
    simp only [w]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (2 * i + 1) / 2 = i by omega]
  have hw2 : ∀ i < ν, w (2 * i + 2) = (P i).2 := fun i hi => by
    simp only [w]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (2 * i + 2) / 2 - 1 = i by omega]
  have hwl : w (2 * ν + 1) = 1 := by simp [w]
  have hP : ∀ i (hi : i < ν), P i = l[i] := fun i hi => List.getD_eq_getElem l _ hi
  refine ⟨ν, w, hlen, rfl, hwl, fun i hi => ?_, ?_⟩
  · rw [hw1 i hi, hw2 i hi, hP i hi]
    exact hl _ (List.getElem_mem hi)
  have hprod : ∀ k ≤ ν, ∏ j ∈ Finset.range (2 * k + 1), (1 - C (w j) * X) =
      (1 + X) * ∏ i ∈ Finset.range k, ((1 - C (P i).1 * X) * (1 - C (P i).2 * X)) := by
    intro k
    induction k with
    | zero => intro _; simp [w]
    | succ k ih =>
      intro hk
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih (by omega), Finset.prod_range_succ _ k, hw1 k (by omega),
        show 2 * k + 1 + 1 = 2 * k + 2 by ring, hw2 k (by omega)]
      ring
  have hlist : (l.map fun v => (1 - C v.1 * X) * (1 - C v.2 * X)).prod =
      ∏ i ∈ Finset.range ν, ((1 - C (P i).1 * X) * (1 - C (P i).2 * X)) := by
    rw [Finset.prod_range, ← Fin.prod_univ_fun_getElem l fun v => (1 - C v.1 * X) * (1 - C v.2 * X)]
    exact Finset.prod_congr rfl fun i _ => by rw [hP i i.2]
  rw [show 2 * ν + 2 = 2 * ν + 1 + 1 by ring, Finset.prod_range_succ, hprod ν le_rfl, hwl,
    ← hlist, ← hlp]
  have h := Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_one] at h
  convert h using 1
  rw [C_1]; ring

end Factors

/-! ## The operator $`y` -/

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {m : ℕ}

/-- The backward shift $`(v_s)_s \mapsto (v_{s+1})_s`, with $`v_D = 0`. -/
def bshift (m : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw m K →L[ℂ] Pw m K :=
  mkPi fun s => if h : s.val + 1 < m + 1 then prj ⟨s.val + 1, h⟩ else 0

theorem norm_bshift_le : ‖bshift m K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [one_mul, norm_sq_Pw, norm_sq_Pw, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h1 : ∀ i : Fin m, bshift m K ξ i.castSucc = ξ i.succ := by
    intro i
    simp only [bshift, mkPi_apply, Fin.val_castSucc]
    rw [dite_eq_left (by omega)]
    rfl
  have h2 : bshift m K ξ (Fin.last m) = 0 := by simp [bshift]
  simp only [h1, h2, norm_zero]
  have := sq_nonneg ‖ξ 0‖
  linarith

/-- The operator $`y` of \[Badea, (3.2)\] on $`K^D`, with diagonal entries $`a_s t`, the entry
$`\kappa` from each slot to the next one, and the entry $`b_s t^2` from slot $`s + 1` to slot
$`s`. -/
def companionY (m : ℕ) (t : K →L[ℂ] K) (a b : ℕ → ℂ) (κ : ℂ) : Pw m K →L[ℂ] Pw m K :=
  coord (fun s => a s • t) + κ • shift m K + coord (fun s => b s • (t * t)) * bshift m K

/-- The component of a vector of $`K^D` in slot $`n`, and $`0` if $`n \ge D`. -/
def slot (ξ : Pw m K) (n : ℕ) : K := if h : n < m + 1 then ξ ⟨n, h⟩ else 0

omit [InnerProductSpace ℂ K] in
theorem slot_val (ξ : Pw m K) (s : Fin (m + 1)) : slot ξ s = ξ s := by simp [slot, s.2]

omit [InnerProductSpace ℂ K] in
theorem slot_of_lt (ξ : Pw m K) {n : ℕ} (h : m < n) : slot ξ n = 0 := by
  rw [slot, dite_eq_right (by omega)]

theorem slot_sing (s : Fin (m + 1)) (v : K) (n : ℕ) : slot (sing s v) n = if n = s then v else 0 := by
  unfold slot
  split_ifs with h h' h'
  · subst h'; exact sing_apply_self s v
  · exact sing_apply_ne (fun e => h' (congrArg Fin.val e)) v
  · omega
  · rfl

variable (t : K →L[ℂ] K) (a b : ℕ → ℂ) (κ : ℂ)

theorem slot_companionY_zero (ξ : Pw m K) :
    slot (companionY m t a b κ ξ) 0 = a 0 • t (slot ξ 0) + b 0 • t (t (slot ξ 1)) := by
  rw [show (0 : ℕ) = ((0 : Fin (m + 1)) : ℕ) from rfl, slot_val]
  change a 0 • t (ξ 0) + κ • shift m K ξ 0 + b 0 • t (t (bshift m K ξ 0)) = _
  have : bshift m K ξ 0 = slot ξ 1 := by
    simp only [bshift, mkPi_apply, slot, Fin.val_zero, zero_add]
    split_ifs <;> rfl
  rw [shift_apply_zero, smul_zero, add_zero, this, slot_val]
  rfl

theorem slot_companionY_succ (ξ : Pw m K) {n : ℕ} (hn : n + 1 ≤ m) :
    slot (companionY m t a b κ ξ) (n + 1) =
      a (n + 1) • t (slot ξ (n + 1)) + κ • slot ξ n + b (n + 1) • t (t (slot ξ (n + 2))) := by
  have hs : ((⟨n, by omega⟩ : Fin m).succ : Fin (m + 1)).val = n + 1 := rfl
  have h1 : slot ξ n = ξ (⟨n, by omega⟩ : Fin m).castSucc := by
    rw [← slot_val]; rfl
  have h2 : bshift m K ξ (⟨n, by omega⟩ : Fin m).succ = slot ξ (n + 2) := by
    simp only [bshift, mkPi_apply, slot, Fin.val_succ]
    split_ifs <;> rfl
  rw [← h2, h1, ← hs, slot_val, slot_val]
  rfl

theorem slot_lift (A : K →L[ℂ] K) (ξ : Pw m K) (n : ℕ) : slot (IspMinimal.lift m A ξ) n = A (slot ξ n) := by
  unfold slot
  split_ifs
  · rfl
  · rw [map_zero]

theorem slot_sub_smul (ξ η : Pw m K) (c : ℂ) (n : ℕ) :
    slot (ξ - c • η) n = slot ξ n - c • slot η n := by
  unfold slot
  split_ifs
  · rfl
  · simp

omit [InnerProductSpace ℂ K] in
theorem ext_slot {ξ η : Pw m K} (h : ∀ n ≤ m, slot ξ n = slot η n) : ξ = η :=
  PiLp.ext fun s => by rw [← slot_val, ← slot_val]; exact h _ (Nat.lt_succ_iff.1 s.2)

theorem companionY_commute : Commute (companionY m t a b κ) (IspMinimal.lift m t) := by
  refine ContinuousLinearMap.ext fun ξ => ext_slot fun n hn => ?_
  change slot (companionY m t a b κ (IspMinimal.lift m t ξ)) n =
    slot (IspMinimal.lift m t (companionY m t a b κ ξ)) n
  rw [slot_lift]
  cases n with
  | zero => simp [slot_companionY_zero, slot_lift]
  | succ n => simp [slot_companionY_succ _ _ _ _ _ hn, slot_lift]

/-- The relations between the entries of $`y` and the multipliers $`w`: the pair of slots
$`(2\ell + 1, 2\ell + 2)` carries the companion matrix of
$`(z - w_{2\ell+1}t)(z - w_{2\ell+2}t)`. -/
structure IsCompanion (ν : ℕ) (w a b : ℕ → ℂ) (κ : ℂ) : Prop where
  w_zero : w 0 = -1
  w_last : w (2 * ν + 1) = 1
  a_zero : a 0 = -1
  a_last : a (2 * ν + 1) = 1
  a_odd : ∀ l < ν, a (2 * l + 1) = 0
  a_even : ∀ l < ν, a (2 * l + 2) = w (2 * l + 1) + w (2 * l + 2)
  b_even : ∀ l, b (2 * l) = 0
  b_odd : ∀ l < ν, κ * b (2 * l + 1) = -(w (2 * l + 1) * w (2 * l + 2))

variable {t a b κ} {ν : ℕ} {w : ℕ → ℂ}

/-- The filtration argument of \[Badea\]: the product of the factors belonging to the first slot and
the first $`k` pairs maps $`K^D` into the vectors supported in the slots of index
$`\ge 2k + 1`. -/
theorem slot_flagProd_eq_zero (h : IsCompanion ν w a b κ) (ξ : Pw (2 * ν + 1) K) {k : ℕ}
    (hk : k ≤ ν) : ∀ n < 2 * k + 1, slot (flagProd (companionY (2 * ν + 1) t a b κ)
      (IspMinimal.lift (2 * ν + 1) t) w (2 * k + 1) ξ) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    change slot (companionY _ t a b κ ξ - w 0 • IspMinimal.lift _ t ξ) 0 = 0
    rw [slot_sub_smul, slot_companionY_zero, slot_lift, h.w_zero, h.a_zero,
      show b 0 = 0 from h.b_even 0]
    simp
  | succ k ih =>
    have ih := ih (by omega)
    set η := flagProd (companionY (2 * ν + 1) t a b κ) (IspMinimal.lift (2 * ν + 1) t) w (2 * k + 1) ξ
    set ζ := companionY _ t a b κ η - w (2 * k + 1) • IspMinimal.lift _ t η
    have e : flagProd (companionY (2 * ν + 1) t a b κ) (IspMinimal.lift (2 * ν + 1) t) w
        (2 * (k + 1) + 1) ξ = companionY _ t a b κ ζ - w (2 * k + 2) • IspMinimal.lift _ t ζ := rfl
    have hkν : k < ν := by omega
    have hodd := h.b_odd k hkν
    -- `y - w x` preserves the vectors supported in the slots of index `≥ 2k + 1`
    have hpres : ∀ (c : ℂ) (θ : Pw (2 * ν + 1) K), (∀ n < 2 * k + 1, slot θ n = 0) →
        ∀ n < 2 * k + 1, slot (companionY _ t a b κ θ - c • IspMinimal.lift _ t θ) n = 0 := by
      intro c θ hθ n hn
      have hb : b n • t (t (slot θ (n + 1))) = 0 := by
        rcases Nat.lt_or_ge (n + 1) (2 * k + 1) with h' | h'
        · rw [hθ _ h']; simp
        · rw [show n = 2 * k by omega, h.b_even]; simp
      rw [slot_sub_smul, slot_lift, hθ n hn]
      cases n with
      | zero => rw [slot_companionY_zero, hθ 0 hn, hb]; simp
      | succ n => rw [slot_companionY_succ _ _ _ _ _ (by omega), hθ _ hn, hθ n (by omega), hb]; simp
    have hζ := hpres (w (2 * k + 1)) η ih
    have hζ1 : slot ζ (2 * k + 1) = b (2 * k + 1) • t (t (slot η (2 * k + 2))) -
        w (2 * k + 1) • t (slot η (2 * k + 1)) := by
      rw [slot_sub_smul, slot_lift, slot_companionY_succ _ _ _ _ _ (by omega), h.a_odd k hkν,
        ih (2 * k) (by omega)]
      simp
    have hζ2 : slot ζ (2 * k + 2) =
        w (2 * k + 2) • t (slot η (2 * k + 2)) + κ • slot η (2 * k + 1) := by
      rw [slot_sub_smul, slot_lift, slot_companionY_succ _ _ _ _ _ (by omega : 2 * k + 1 + 1 ≤ _),
        h.a_even k hkν, show b (2 * k + 1 + 1) = 0 from h.b_even (k + 1)]
      module
    intro n hn
    rw [e]
    rcases Nat.lt_or_ge n (2 * k + 1) with h' | h'
    · exact hpres _ ζ hζ n h'
    obtain rfl | rfl : n = 2 * k + 1 ∨ n = 2 * k + 2 := by omega
    · rw [slot_sub_smul, slot_lift, slot_companionY_succ _ _ _ _ _ (by omega), h.a_odd k hkν,
        hζ (2 * k) (by omega), hζ1, hζ2]
      simp only [map_add, map_sub, map_smul]
      linear_combination (norm := module) hodd • t (t (slot η (2 * k + 1)))
    · rw [slot_sub_smul, slot_lift, slot_companionY_succ _ _ _ _ _ (by omega : 2 * k + 1 + 1 ≤ _),
        h.a_even k hkν, show b (2 * k + 1 + 1) = 0 from h.b_even (k + 1), hζ1, hζ2]
      simp only [map_add, map_smul]
      linear_combination (norm := module) hodd • t (t (slot η (2 * k + 2)))

/-- $`y^D = 0`. -/
theorem companionY_pow_eq_zero (h : IsCompanion ν w a b κ) {q : ℕ} (ht : t ^ q = 0)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range (2 * ν + 2), (1 - C (w k) * X)) - 1) :
    companionY (2 * ν + 1) t a b κ ^ (2 * ν + 2) = 0 := by
  rw [← homogenise _ _ (companionY_commute t a b κ) q (by rw [lift_pow, ht, lift_zero]) w _ hw]
  refine ContinuousLinearMap.ext fun ξ => ext_slot fun n hn => ?_
  have hη := slot_flagProd_eq_zero (t := t) h ξ le_rfl
  set η := flagProd (companionY (2 * ν + 1) t a b κ) (IspMinimal.lift (2 * ν + 1) t) w (2 * ν + 1) ξ
  change slot (companionY _ t a b κ η - w (2 * ν + 1) • IspMinimal.lift _ t η) n = slot 0 n
  have h0 : slot (0 : Pw (2 * ν + 1) K) n = 0 := by unfold slot; split_ifs <;> rfl
  have hb : b n • t (t (slot η (n + 1))) = 0 := by
    rcases Nat.lt_or_ge (n + 1) (2 * ν + 1) with h' | h'
    · rw [hη _ h']; simp
    obtain rfl | rfl : n = 2 * ν ∨ n = 2 * ν + 1 := by omega
    · rw [h.b_even]; simp
    · rw [slot_of_lt _ (by omega)]; simp
  rw [h0, slot_sub_smul, slot_lift]
  cases n with
  | zero => rw [slot_companionY_zero, hη 0 (by omega), hb]; simp
  | succ n =>
    rw [slot_companionY_succ _ _ _ _ _ hn, hη n (by omega), hb]
    rcases Nat.lt_or_ge (n + 1) (2 * ν + 1) with h' | h'
    · rw [hη _ h']; simp
    · rw [show n + 1 = 2 * ν + 1 by omega, h.a_last, h.w_last]; simp

/-- $`(y^n v)_0 = (-t)^n v_0`; in particular $`(y^d v)_0 = 0`. -/
theorem companionY_pow_apply_zero (h : IsCompanion ν w a b κ) {q : ℕ} (ht : t ^ q = 0)
    (ξ : Pw m K) : (companionY m t a b κ ^ q) ξ 0 = 0 := by
  have key : ∀ n, (companionY m t a b κ ^ n) ξ 0 = (-1 : ℂ) ^ n • (t ^ n) (ξ 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := slot_companionY_zero t a b κ ((companionY m t a b κ ^ n) ξ)
      rw [show (0 : ℕ) = ((0 : Fin (m + 1)) : ℕ) from rfl, slot_val, slot_val, ih, Fin.val_zero,
        h.a_zero, show b 0 = 0 from h.b_even 0, zero_smul, add_zero, map_smul, smul_smul] at this
      rw [pow_succ', pow_succ', pow_succ']
      exact this
  rw [key, ht]
  simp

/-- $`y^n[v]_{D-1} = [t^n v]_{D-1}`; in particular $`y^d[v]_{D-1} = 0`. -/
theorem companionY_pow_sing_last (h : IsCompanion ν w a b κ) {q : ℕ} (ht : t ^ q = 0) (v : K) :
    (companionY (2 * ν + 1) t a b κ ^ q) (sing (Fin.last _) v) = 0 := by
  have hstep : ∀ u, companionY (2 * ν + 1) t a b κ (sing (Fin.last _) u) = sing (Fin.last _) (t u) := by
    intro u
    refine ext_slot fun n hn => ?_
    cases n with
    | zero => simp [slot_companionY_zero, slot_sing, show b 0 = 0 from h.b_even 0]
    | succ n =>
      rw [slot_companionY_succ _ _ _ _ _ hn]
      simp only [slot_sing, Fin.val_last]
      rw [ite_eq_right (by omega : ¬n = 2 * ν + 1)]
      rcases Nat.lt_or_ge n (2 * ν) with h' | h'
      · rw [ite_eq_right (by omega : ¬n + 1 = 2 * ν + 1)]
        by_cases h'' : n + 2 = 2 * ν + 1
        · rw [show n + 1 = 2 * ν by omega, h.b_even]; simp
        · rw [ite_eq_right h'']; simp [h'.ne]
      · rw [show n = 2 * ν by omega, h.a_last]; simp
  have key : ∀ n, (companionY (2 * ν + 1) t a b κ ^ n) (sing (Fin.last _) v) =
      sing (Fin.last _) ((t ^ n) v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg _ ih).trans (hstep _)
  rw [key, ht]
  simp

private theorem sum_sing (ξ : Pw m K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun s => ?_
  have : (∑ i, sing i (ξ i) : Pw m K) s = ∑ i, (sing i (ξ i) : Pw m K) s :=
    map_sum (prj s) (fun i => (sing i (ξ i) : Pw m K)) Finset.univ
  rw [this, Finset.sum_eq_single s]
  · exact sing_apply_self _ _
  · exact fun i _ hi => sing_apply_ne hi.symm _
  · simp

/-- The vectors $`x^i y^j[e]_0` span $`K^D`: modulo the slots of index $`\le n`, the operator $`y`
maps $`[v]_n` to $`\kappa[v]_{n+1}`. -/
theorem span_companionY {q : ℕ} {e : K} (hκ : κ ≠ 0)
    (he : Submodule.span ℂ (Set.range fun i : Fin q => (t ^ (i : ℕ)) e) = ⊤)
    (hy : companionY m t a b κ ^ (m + 1) = 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (m + 1) => (IspMinimal.lift m t ^ (p.1 : ℕ))
      ((companionY m t a b κ ^ (p.2 : ℕ)) (sing 0 e))) = ⊤ := by
  set y := companionY m t a b κ
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (m + 1) => (IspMinimal.lift m t ^ (p.1 : ℕ))
      ((y ^ (p.2 : ℕ)) (sing 0 e)))
  have hyW : ∀ v ∈ W, y v ∈ W := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hv
      have e1 : y ((IspMinimal.lift m t ^ (i : ℕ)) ((y ^ (j : ℕ)) (sing 0 e))) =
          (IspMinimal.lift m t ^ (i : ℕ)) ((y ^ ((j : ℕ) + 1)) (sing 0 e)) := by
        rw [pow_succ']
        exact congrArg (fun A : Pw m K →L[ℂ] Pw m K => A ((y ^ (j : ℕ)) (sing 0 e)))
          ((companionY_commute t a b κ).pow_right (i : ℕ)).eq
      change y ((IspMinimal.lift m t ^ (i : ℕ)) ((y ^ (j : ℕ)) (sing 0 e))) ∈ W
      rw [e1]
      rcases Nat.lt_or_ge ((j : ℕ) + 1) (m + 1) with h | h
      · exact Submodule.subset_span ⟨(i, ⟨_, h⟩), rfl⟩
      · rw [show (j : ℕ) + 1 = m + 1 by omega, hy]
        simp
    | zero => rw [map_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [map_add]; exact W.add_mem hu hv
    | smul c v _ hv => rw [map_smul]; exact W.smul_mem c hv
  have key : ∀ n, ∀ s : Fin (m + 1), s.val ≤ n → ∀ v : K, (sing s v : Pw m K) ∈ W := by
    intro n
    induction n with
    | zero =>
      intro s hs v
      obtain rfl : s = 0 := Fin.ext (by simpa using hs)
      have hv : v ∈ Submodule.span ℂ (Set.range fun i : Fin q => (t ^ (i : ℕ)) e) := he ▸ trivial
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        refine Submodule.subset_span ⟨(i, 0), ?_⟩
        refine PiLp.ext fun s => ?_
        simp only [Fin.val_zero, pow_zero, one_apply_eq_self, lift_pow, lift_apply, sing_apply]
        split_ifs <;> simp
      | zero => rw [map_zero]; exact W.zero_mem
      | add u v _ _ hu hv => rw [map_add]; exact W.add_mem hu hv
      | smul c v _ hv => rw [map_smul]; exact W.smul_mem c hv
    | succ n ih =>
      intro s hs v
      rcases Nat.lt_or_ge s.val (n + 1) with h | h
      · exact ih s (by omega) v
      have hsn : s.val = n + 1 := by omega
      have hn : n < m + 1 := by omega
      set z : Pw m K := y (sing ⟨n, hn⟩ v) - κ • sing s v
      have hz : z ∈ W := by
        rw [← sum_sing z]
        refine Submodule.sum_mem _ fun i _ => ?_
        rcases Nat.lt_or_ge i.val (n + 1) with h' | h'
        · exact ih i (by omega) _
        have : z i = 0 := by
          rw [← slot_val, slot_sub_smul]
          obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
          have := i.2
          rw [hj, slot_companionY_succ _ _ _ _ _ (by omega)]
          simp only [slot_sing, hsn]
          rw [ite_eq_right (by omega : ¬j + 1 = n), ite_eq_right (by omega : ¬j + 2 = n)]
          by_cases hjn : j = n
          · simp [hjn]
          · rw [ite_eq_right hjn, ite_eq_right (by omega)]; simp
        rw [this, map_zero]
        exact W.zero_mem
      have h1 : κ • (sing s v : Pw m K) = y (sing ⟨n, hn⟩ v) - z := by simp only [z]; abel
      refine (W.smul_mem_iff hκ).1 ?_
      rw [h1]
      exact W.sub_mem (hyW _ (ih _ le_rfl v)) hz
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key m s (by omega) _

/-- The entries of $`y` are real polynomials in $`t`: if $`t` maps a real subspace $`A` into
itself, then $`y` maps $`A^D` into itself. -/
theorem companionY_mem (ha : ∀ n, (a n).im = 0) (hb : ∀ n, (b n).im = 0) (hκ : κ.im = 0)
    (A : Submodule ℝ K) (hA : ∀ x ∈ A, t x ∈ A) (ξ : Pw m K) (hξ : ∀ s, ξ s ∈ A) (s : Fin (m + 1)) :
    companionY m t a b κ ξ s ∈ A := by
  have hreal : ∀ c : ℂ, c.im = 0 → ∀ x ∈ A, c • x ∈ A := by
    intro c hc x hx
    rw [show c = (c.re : ℂ) from Complex.ext rfl (by simp [hc]), Complex.coe_smul]
    exact A.smul_mem _ hx
  have hsl : ∀ n, slot ξ n ∈ A := by
    intro n
    unfold slot
    split_ifs
    exacts [hξ _, A.zero_mem]
  rw [← slot_val]
  obtain ⟨n, hn⟩ := s
  cases n with
  | zero =>
    rw [slot_companionY_zero]
    exact A.add_mem (hreal _ (ha 0) _ (hA _ (hsl _))) (hreal _ (hb 0) _ (hA _ (hA _ (hsl _))))
  | succ n =>
    rw [slot_companionY_succ _ _ _ _ _ (by simpa using hn)]
    exact A.add_mem (A.add_mem (hreal _ (ha _) _ (hA _ (hsl _))) (hreal _ hκ _ (hsl _)))
      (hreal _ (hb _) _ (hA _ (hA _ (hsl _))))

private theorem norm_add_smul_add_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B C : E →L[ℂ] E) (κ : ℂ) : ‖A + κ • B + C‖ ≤ ‖A‖ + ‖κ‖ * ‖B‖ + ‖C‖ := by
  grw [norm_add_le, norm_add_le, norm_smul]

/-- \[Badea, (3.4)\]: $`\|y\| \le \|t\| + \tau` and $`\|y - Z\| \le 2\tau`, where
$`Z = (t \otimes I)(E_+ - E_-)`. -/
theorem norm_companionY_le (h : IsCompanion ν w a b κ) (hm : m = 2 * ν + 1) (ht : ‖t‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hκ : ‖κ‖ ≤ τ / 2) (ha : ∀ l < ν, ‖a (2 * l + 2)‖ ≤ τ) (hb : ∀ n, ‖b n‖ ≤ τ / 2) :
    ‖companionY m t a b κ‖ ≤ ‖t‖ + τ ∧
      ‖companionY m t a b κ - Zop m t‖ ≤ 2 * τ := by
  have hS : ‖κ‖ * ‖shift m K‖ ≤ τ / 2 :=
    (mul_le_of_le_one_right (norm_nonneg _) norm_shift_le).trans hκ
  have hB : ‖coord (fun s : Fin (m + 1) => b s • (t * t)) * bshift m K‖ ≤ τ / 2 := by
    refine (norm_mul_le_of_le (a := τ / 2) ?_ norm_bshift_le).trans_eq (mul_one _)
    refine norm_coord_le _ _ fun s => ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((IspMinimal.norm_mul_le_of_le ht ht).trans_eq (one_mul 1))).trans (hb _)
  -- the diagonal entries in the interior slots
  have hint : ∀ s : Fin (m + 1), s ≠ 0 → s ≠ Fin.last _ → ‖a s‖ ≤ τ := by
    intro s h0 hl
    have h0' : s.val ≠ 0 := fun e => h0 (Fin.ext e)
    have hl' : s.val ≠ 2 * ν + 1 := fun e => hl (Fin.ext (by simp [e, hm]))
    have := s.2
    rcases Nat.even_or_odd' s.val with ⟨l, hl | hl⟩
    · rw [show s.val = 2 * (l - 1) + 2 by omega]
      exact ha _ (by omega)
    · rw [hl, h.a_odd l (by omega)]
      simpa using hτ
  constructor
  · have hD : ‖coord (fun s : Fin (m + 1) => a s • t)‖ ≤ ‖t‖ := by
      refine norm_coord_le _ _ fun s => ?_
      rw [norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases h0 : s = 0
      · subst h0; simp [h.a_zero]
      by_cases hl : s = Fin.last _
      · subst hl; simp [hm, h.a_last]
      exact (hint s h0 hl).trans hτ1
    unfold companionY
    refine (norm_add_smul_add_le _ _ _ _).trans ?_
    linarith
  · have hD : ‖coord (fun s : Fin (m + 1) => a s • t) - Zop m t‖ ≤ τ := by
      rw [Zop, coord_sub]
      refine norm_coord_le _ _ fun s => ?_
      rw [← sub_smul, norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
      by_cases h0 : s = 0
      · subst h0; rw [sigma_zero (by omega)]; simpa [h.a_zero] using hτ
      by_cases hl : s = Fin.last _
      · subst hl; rw [sigma_last]; simpa [hm, h.a_last] using hτ
      rw [sigma_other hl h0, sub_zero]
      exact hint s h0 hl
    unfold companionY
    rw [add_sub_right_comm, add_sub_right_comm]
    refine (norm_add_smul_add_le _ _ _ _).trans ?_
    linarith

end Y

/-! ## The operator $`R` -/

/-- \[Badea, Lemma 2.4\], as {name}`IspMinimal.exists_chain`, but with the values of $`R`: let $`x`
and $`y` commute, with $`x^q = 0` and $`y^D = 0`, on a space of dimension $`qD` which is spanned by
the vectors $`x^iy^je`. Let $`Rx^{q-1}y^je = y^{j+1}e` and $`Rx^iy^je = 0` for $`i < q - 1`. For
every $`c \ne 0` the operator $`x + cR` is nilpotent and cyclic, and $`(x + cR)^q = cy`. -/
theorem exists_chain_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (x y : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (hc : Commute y x)
    (hx : x ^ q = 0) (hy : y ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (x ^ (p.1 : ℕ)) ((y ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, (∀ i < q, ∀ j, R ((x ^ i) ((y ^ j) e)) =
        if i + 1 = q then (y ^ (j + 1)) e else 0) ∧
      ∀ c : ℂ, c ≠ 0 → IsBlock (x + c • R) (q * D) ∧ (x + c • R) ^ q = c • y := by
  let g : Fin q × Fin D → E := fun p => (x ^ (p.1 : ℕ)) ((y ^ (p.2 : ℕ)) e)
  have hcard : Fintype.card (Fin q × Fin D) = finrank ℂ E := by simp [hfin]
  let B : Basis (Fin q × Fin D) ℂ E := basisOfTopLeSpanOfCardEqFinrank g hspan.ge hcard
  have hB : ∀ p, B p = g p := fun p => by simp [B]
  let R : E →L[ℂ] E := LinearMap.toContinuousLinearMap
    (B.constr ℂ fun p => if (p.1 : ℕ) + 1 = q then (y ^ ((p.2 : ℕ) + 1)) e else 0)
  have hR : ∀ i < q, ∀ j, R ((x ^ i) ((y ^ j) e)) = if i + 1 = q then (y ^ (j + 1)) e else 0 := by
    intro i hi j
    by_cases hj : j < D
    · have : R (B (⟨i, hi⟩, ⟨j, hj⟩)) = if i + 1 = q then (y ^ (j + 1)) e else 0 := by
        simp only [R, LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]
      rwa [hB] at this
    · rw [pow_eq_zero_of_le (by omega : D ≤ j) hy, pow_eq_zero_of_le (by omega : D ≤ j + 1) hy]
      simp
  refine ⟨R, hR, fun c hc0 => ?_⟩
  set S := x + c • R
  have hS1 : ∀ i j, i < q → (S ^ i) ((y ^ j) e) = (x ^ i) ((y ^ j) e) := by
    intro i j hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih (by omega), mul_apply_eq_comp]
      simp only [S, add_apply, smul_apply, hR i (by omega) j]
      rw [ite_eq_right (by omega), smul_zero, add_zero]
  have hS2 : ∀ j, (S ^ q) ((y ^ j) e) = c • (y ^ (j + 1)) e := by
    intro j
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [pow_succ', mul_apply_eq_comp, hS1 r j (by omega)]
    have h0 : x ((x ^ r) ((y ^ j) e)) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_succ', hx]; rfl
    simp only [S, add_apply, smul_apply, hR r (by omega) j, h0]
    simp
  have hSq : S ^ q = c • y := by
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [hB]
    change (S ^ q) ((x ^ i) ((y ^ j) e)) = c • y ((x ^ i) ((y ^ j) e))
    have e1 : (S ^ q) ((x ^ i) ((y ^ j) e)) = (S ^ i) ((S ^ q) ((y ^ j) e)) := by
      rw [← hS1 i j hi]
      change (S ^ q * S ^ i) _ = (S ^ i * S ^ q) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : y ((x ^ i) ((y ^ j) e)) = (x ^ i) ((y ^ (j + 1)) e) := by
      rw [pow_succ', ← mul_apply_eq_comp, (hc.pow_right i).eq]; rfl
    rw [e1, hS2, map_smul, hS1 i _ hi, e2]
  refine ⟨isBlock_of_cyclic (x0 := e) hfin ?_ ?_, hSq⟩
  · rw [pow_mul, hSq, _root_.smul_pow, hy, smul_zero]
  let F : ℂ[X] →ₗ[ℂ] E := (ContinuousLinearMap.apply ℂ E e).toLinearMap ∘ₗ (aeval S).toLinearMap
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩
    refine ⟨(c⁻¹ ^ j) • X ^ (i + q * j), ?_⟩
    rw [map_smul]
    change (c⁻¹ ^ j) • aeval S (X ^ (i + q * j) : ℂ[X]) e = (x ^ i) ((y ^ j) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, hSq, _root_.smul_pow, mul_smul_comm, smul_apply, smul_smul,
      ← mul_pow, inv_mul_cancel₀ hc0, one_pow, one_smul, mul_apply_eq_comp, hS1 i j hi]
  exact fun ξ => hF (Submodule.mem_top (x := ξ))

/-! ## The step -/

section Step

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Split with the constant $`7`, for an operator $`S` with $`S^q = cy`, where $`\|y\| \le 1` and
$`\|y - Z\| \le 2\tau`. -/
theorem exists_mem_I1_norm_sub_sepOp_le_seven {m : ℕ} (hm : 1 ≤ m) {t : K →L[ℂ] K}
    (htb : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K) (ht : ‖t‖ ≤ 1) {τ : ℝ}
    {S y : Pw m K →L[ℂ] Pw m K} (hy : ‖y‖ ≤ 1) (hyZ : ‖y - Zop m t‖ ≤ 2 * τ)
    (hS : ‖S - IspMinimal.lift m t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1) {q : ℕ} (hq : 1 ≤ q) {c : ℂ} (hc : c ≠ 0)
    (hpow : S ^ q = c • y) {Am Ap : K →L[ℂ] K} (hAm : Am ∈ I1 t) (hAp : Ap ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp m Ap Am‖ ≤ 7 * L t * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hS
  have hZ := norm_Zop_le (d := m) t ht
  have hx : ‖IspMinimal.lift m t‖ ≤ 1 := (norm_lift_le t).trans ht
  -- `‖W_± - x²E_±‖ ≤ 7τ/2`
  have hW : ∀ (e : ℂ) (_ : ‖e‖ = 1) (s : Fin (m + 1))
      (_ : ∀ j, sigma m j ^ 2 + e * sigma m j = if j = s then 2 else 0),
      ‖Wop y S e - x2E m t s‖ ≤ 7 / 2 * τ := by
    intro e he s hrel
    have h1 : ‖y * y - Zop m t * Zop m t‖ ≤ 4 * τ := by
      have := norm_mul_sub_mul_le _ _ _ _ hy hyZ hyZ hZ
      linarith
    have h2 : ‖S * y - IspMinimal.lift m t * Zop m t‖ ≤ 3 * τ := by
      have := norm_mul_sub_mul_le _ _ _ _ hS1 hS hyZ hZ
      linarith
    have hid : Wop y S e - x2E m t s = (1 / 2 : ℂ) • ((y * y - Zop m t * Zop m t) +
        e • (S * y - IspMinimal.lift m t * Zop m t)) := by
      rw [x2E_eq t e s hrel, Wop]; module
    rw [hid, norm_smul_half]
    have := norm_add_le (y * y - Zop m t * Zop m t) (e • (S * y - IspMinimal.lift m t * Zop m t))
    rw [norm_smul, he, one_mul] at this
    linarith
  -- one end slot
  have hone : ∀ A ∈ I1 t, ∀ (e : ℂ) (_ : ‖e‖ = 1) (s : Fin (m + 1))
      (_ : ∀ j, sigma m j ^ 2 + e * sigma m j = if j = s then 2 else 0),
      ∃ G ∈ Alg2 S, ‖G - coord (fun j => if j = s then A else 0)‖ ≤ 7 / 4 * L t * τ := by
    intro A hA e he s hrel
    obtain ⟨p, hAp, -, hL⟩ := exists_qA htb hd hA
    refine ⟨aeval S p * Wop y S e, aeval_mul_mem_Alg2 p (Wop_mem hq hc hpow e), ?_⟩
    refine (norm_aeval_mul_sub_coord_le ht hS hS1 (hW e he s hrel) hAp).trans ?_
    have := two_mul_l1_add_ell_le p
    have := ell_nonneg p
    calc l1 p * (7 / 2 * τ) + ell p * τ ≤ 7 / 4 * (2 * l1 p + ell p) * τ := by nlinarith
      _ ≤ 7 / 4 * L t * τ := by gcongr; linarith
  obtain ⟨Gp, hGp, hGp'⟩ := hone Ap hAp 1 (by simp) _ (sigma_rel_plus hm)
  obtain ⟨Gm, hGm, hGm'⟩ := hone Am hAm (-1) (by simp) _ (sigma_rel_minus hm)
  obtain ⟨G, hG, hG'⟩ := exists_mem_I1_of_end_slots hm hAp.2 hAm.2 hGp hGm hGp' hGm'
  exact ⟨G, hG, hG'.trans_eq (by ring)⟩

/-- The properties of $`S` on $`K^D`, $`D = m + 1`, in Proposition 5.3 with
$`c_{\mathrm{step}} = c`: $`(K^D, S)` is a block, and for some $`\mu > 0` Near, Reach and Split hold;
compare {name}`IsStep'`. -/
def IsStepAt (c : ℝ) (t : K →L[ℂ] K) (τ : ℝ) {m : ℕ} (S : Pw m K →L[ℂ] Pw m K) : Prop :=
  IsBlock S (finrank ℂ K * (m + 1)) ∧ ∃ μ : ℝ, 0 < μ ∧
    (‖S - IspMinimal.lift m t‖ ≤ τ ∧ ‖S‖ ≤ 1) ∧
    (∀ v w : Pw m K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus m K v‖ → 1 / 2 ≤ ‖Vplus m K w‖ →
      ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
    (∀ Am ∈ I1 t, ∀ Ap ∈ I1 t, ∃ G ∈ I1 S, ‖G - sepOp m Ap Am‖ ≤ c * L t * τ)

/-- The companion step \[Badea, Proposition 3.2\], for a block $`(K, t)` of size $`d` with cyclic
vector $`e`. The step with a phase $`\lambda`, $`|\lambda| = 1`, is the case
$`c = \lambda\varepsilon`. The last three assertions determine $`R` and are used for real blocks. -/
theorem exists_companion {t : K →L[ℂ] K} (ht : IsBlock t (finrank ℂ K)) (hd : 1 ≤ finrank ℂ K)
    {e : K} (he : ∀ ξ : K, ∃ f : ℂ[X], aeval t f e = ξ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 - ‖t‖) :
    ∃ (m : ℕ) (R y : Pw m K →L[ℂ] Pw m K), 2 * finrank ℂ K + 1 ≤ m + 1 ∧
      ‖y‖ ≤ 1 ∧ ‖y - Zop m t‖ ≤ 2 * τ ∧
      (∀ c : ℂ, c ≠ 0 → ‖c‖ * ‖R‖ ≤ τ →
        IsStepAt 7 t τ (IspMinimal.lift m t + c • R) ∧
        (IspMinimal.lift m t + c • R) ^ finrank ℂ K = c • y) ∧
      (∀ A : Submodule ℝ K, (∀ x ∈ A, t x ∈ A) → ∀ v : Pw m K, (∀ s, v s ∈ A) → ∀ s, y v s ∈ A) ∧
      (∀ i < finrank ℂ K, ∀ j, R ((IspMinimal.lift m t ^ i) ((y ^ j) (sing 0 e))) =
        if i + 1 = finrank ℂ K then (y ^ (j + 1)) (sing 0 e) else 0) ∧
      Submodule.span ℂ (Set.range fun p : Fin (finrank ℂ K) × Fin (m + 1) =>
        (IspMinimal.lift m t ^ (p.1 : ℕ)) ((y ^ (p.2 : ℕ)) (sing 0 e))) = ⊤ := by
  set d := finrank ℂ K with hddef
  have ht1 : ‖t‖ ≤ 1 := by linarith
  have hτ1' : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨ν, w, hdν, hw0, hwl, hwp, hwd⟩ := exists_pairs d (half_pos hτ)
  -- the entries of `y`
  let κ : ℂ := ((τ / 2 : ℝ) : ℂ)
  let a : ℕ → ℂ := fun n => if n = 0 then -1 else if n = 2 * ν + 1 then 1 else
    if n % 2 = 0 ∧ n ≤ 2 * ν then w (n - 1) + w n else 0
  let b : ℕ → ℂ := fun n => if n % 2 = 1 ∧ n < 2 * ν then -(w n * w (n + 1)) / κ else 0
  have hκ0 : κ ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hτ).ne'
  have hκn : ‖κ‖ = τ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hτ).le]
  have ha2 : ∀ l < ν, a (2 * l + 2) = w (2 * l + 1) + w (2 * l + 2) := fun l hl => by
    simp only [a]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
    rfl
  have hb1 : ∀ l < ν, b (2 * l + 1) = -(w (2 * l + 1) * w (2 * l + 2)) / κ := fun l hl => by
    simp only [b]
    rw [ite_eq_left ⟨by omega, by omega⟩]
  have hcomp : IsCompanion ν w a b κ :=
    { w_zero := hw0, w_last := hwl, a_zero := by simp [a], a_last := by simp [a]
      a_odd := fun l hl => by
        simp only [a]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      a_even := ha2
      b_even := fun l => by simp only [b]; rw [ite_eq_right (by omega)]
      b_odd := fun l hl => by rw [hb1 l hl, mul_div_cancel₀ _ hκ0] }
  have hbcases : ∀ n, b n = 0 ∨ ∃ l < ν, n = 2 * l + 1 := by
    intro n
    by_cases h : n % 2 = 1 ∧ n < 2 * ν
    · exact Or.inr ⟨n / 2, by omega, by omega⟩
    · left; simp only [b]; rw [ite_eq_right h]
  have hbn : ∀ n, ‖b n‖ ≤ τ / 2 := by
    intro n
    rcases hbcases n with h | ⟨l, hl, rfl⟩
    · rw [h, norm_zero]; positivity
    · obtain ⟨h1, h2, -, -⟩ := hwp l hl
      rw [hb1 l hl, norm_div, norm_neg, norm_mul, hκn, div_le_iff₀ (half_pos hτ)]
      exact mul_le_mul h1 h2 (norm_nonneg _) (half_pos hτ).le
  have hbim : ∀ n, (b n).im = 0 := by
    intro n
    rcases hbcases n with h | ⟨l, hl, rfl⟩
    · rw [h]; rfl
    · rw [hb1 l hl, Complex.div_ofReal_im, Complex.neg_im, (hwp l hl).2.2.2]; simp
  have haim : ∀ n, (a n).im = 0 := by
    intro n
    by_cases h : n ≠ 0 ∧ n ≠ 2 * ν + 1 ∧ n % 2 = 0 ∧ n ≤ 2 * ν
    · obtain ⟨l, rfl⟩ : ∃ l, n = 2 * l + 2 := ⟨n / 2 - 1, by omega⟩
      rw [ha2 l (by omega)]
      exact (hwp l (by omega)).2.2.1
    · simp only [a]
      split_ifs with h1 h2 h3
      · simp
      · simp
      · exact absurd ⟨h1, h2, h3⟩ h
      · simp
  have han : ∀ l < ν, ‖a (2 * l + 2)‖ ≤ τ := fun l hl => by
    rw [ha2 l hl]
    linarith [norm_add_le (w (2 * l + 1)) (w (2 * l + 2)), (hwp l hl).1, (hwp l hl).2.1]
  set m := 2 * ν + 1
  set y : Pw m K →L[ℂ] Pw m K := companionY m t a b κ
  obtain ⟨hy, hyZ⟩ := norm_companionY_le hcomp (m := m) rfl ht1 hτ.le hτ1' hκn.le han hbn
  have hy1 : ‖y‖ ≤ 1 := hy.trans (by linarith)
  have ht0 := ht.pow_eq_zero
  have hyD : y ^ (m + 1) = 0 := companionY_pow_eq_zero hcomp ht0 hwd
  have hspan := span_companionY (m := m) (a := a) (b := b) hκ0 (span_pow_of_cyclic ht0 he) hyD
  obtain ⟨R, hR, hRc⟩ := exists_chain_apply (IspMinimal.lift m t) y d (m + 1) hd
    (companionY_commute t a b κ) (by rw [lift_pow, ht0, lift_zero]) hyD finrank_Pw (sing 0 e) hspan
  refine ⟨m, R, y, by omega, hy1, hyZ, fun c hc hcR => ?_,
    fun A hA => companionY_mem haim hbim (Complex.ofReal_im _) A hA, hR, hspan⟩
  obtain ⟨hblock, hpow⟩ := hRc c hc
  refine ⟨?_, hpow⟩
  set S := IspMinimal.lift m t + c • R
  have hnear : ‖S - IspMinimal.lift m t‖ ≤ τ := by
    simp only [S]
    rw [add_sub_cancel_left, norm_smul]
    exact hcR
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (IspMinimal.lift m t)
    have := norm_lift_le (d := m) t
    linarith
  -- Reach: the first slot of `ran S^{d²}` vanishes, and `S^{d²}` vanishes on the last slot
  have hk : S ^ (d * d) = c ^ d • y ^ d := by rw [pow_mul, hpow, _root_.smul_pow]
  have hdd : 2 * (d * d) + 1 ≤ d * (m + 1) := by
    have := Nat.mul_le_mul_left d (by omega : 2 * d + 1 ≤ m + 1)
    nlinarith
  have hqual : ∀ ξ ζ : Pw m K, Vminus m K ξ ≠ 0 → Vplus m K ζ ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    obtain ⟨A, hA, hAξ⟩ := hblock.reach (d * d) hdd ξ
      (sing (Fin.last m) (ζ (Fin.last m)))
      (fun v hv => hξ (by
        rw [Vminus_apply, ← hv, hk, smul_apply, PiLp.smul_apply,
          companionY_pow_apply_zero hcomp ht0, smul_zero, smul_zero]))
      (by rw [hk, smul_apply, companionY_pow_sing_last hcomp ht0, smul_zero])
    refine ⟨A, hA, ?_⟩
    rw [hAξ, inner_sing]
    exact fun h => hζ (by rw [Vplus_apply, inner_self_eq_zero.1 h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual S (Vminus m K) (Vplus m K) hqual
  exact ⟨hblock, μ, hμ, ⟨hnear, hS1⟩, hreach, fun Am hAm Ap hAp =>
    exists_mem_I1_norm_sub_sepOp_le_seven (by omega) ht hd ht1 hy1 hyZ hnear hS1 hd hc hpow hAm hAp⟩

end Step

end ConvexISP
