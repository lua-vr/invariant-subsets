import Convex.Defs

/-!
# Markov's inequality

§4.b of `convex-ISP-05.tex`: Markov's inequality for polynomials (Lemma 4.7, `lem:markov`).

The paper cites A. A. Markov's inequality $`\max |q'| \le m^2 \max |q|` on $`[-1,1]` and iterates
it. Mathlib does not have that inequality, but it has the extremal property of the Chebyshev
polynomials for iterated derivatives at the endpoint $`1`
({name}`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`), which is all that is
needed for the derivatives at the endpoint $`0` of $`[0,L]`. The reduction from complex to real
coefficients ($`q = \operatorname{Re} (\alpha p)`) and the affine change of variable are the
paper's.
-/

open Polynomial Finset

namespace ConvexISP

/-- Endpoint form of V. Markov's inequality on $`[-1,1]`: if $`\deg P \le n` and $`|P| \le 1` on
$`[-1,1]`, then $`|P^{(k)}(1)| \le T_n^{(k)}(1) \le n^{2k}`, where $`T_n` is the Chebyshev
polynomial. -/
theorem abs_iterate_derivative_eval_one_le {n : ℕ} {P : ℝ[X]} (k : ℕ) (hP : P.degree ≤ n)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |(derivative^[k] P).eval 1| ≤ (n : ℝ) ^ (2 * k) := by
  have hT : (derivative^[k] (Chebyshev.T ℝ n)).eval 1 ≤ (n : ℝ) ^ (2 * k) := by
    by_cases hk : n < k
    · rw [iterate_derivative_eq_zero_of_degree_lt (by simp [hk])]
      simp only [eval_zero]
      positivity
    · push Not at hk
      rw [Chebyshev.iterate_derivative_T_eval_one_eq_div]
      push_cast
      have h1 : (1 : ℝ) ≤ ∏ l ∈ range k, (2 * (l : ℝ) + 1) := by
        have := Finset.prod_le_prod₀ (s := range k) (f := fun _ : ℕ => (1 : ℝ))
          (g := fun l : ℕ => 2 * (l : ℝ) + 1) (fun _ _ => zero_le_one)
          (fun l _ => by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith)
        simpa using this
      have h2 : ∏ l ∈ range k, ((n : ℝ) ^ 2 - (l : ℝ) ^ 2) ≤ (n : ℝ) ^ (2 * k) := by
        have := Finset.prod_le_prod₀ (s := range k) (f := fun l : ℕ => (n : ℝ) ^ 2 - (l : ℝ) ^ 2)
          (g := fun _ : ℕ => (n : ℝ) ^ 2)
          (fun l hl => by
            have hl' : (l : ℝ) ≤ n := by
              exact_mod_cast (Finset.mem_range.mp hl).le.trans hk
            have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith)
          (fun l _ => by nlinarith [sq_nonneg (l : ℝ)])
        simpa [pow_mul] using this
      have h3 : 0 ≤ ∏ l ∈ range k, ((n : ℝ) ^ 2 - (l : ℝ) ^ 2) :=
        Finset.prod_nonneg fun l hl => by
          have hl' : (l : ℝ) ≤ n := by
            exact_mod_cast (Finset.mem_range.mp hl).le.trans hk
          have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          nlinarith
      exact (div_le_self h3 h1).trans h2
  have h₁ := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := k) le_rfl hP hb
  have h₂ := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (P := -P) (n := n)
    (k := k) (x := 1) le_rfl (by simpa using hP) (by simpa using hb)
  rw [iterate_derivative_neg, eval_neg] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Markov's inequality at the endpoint $`0` of $`[0,L]` for real polynomials $`q` of degree at
most $`m`: $`|q^{(k)}(0)| \le (2m^2/L)^k C` if $`|q| \le C` on $`[0,L]`. -/
theorem markov_real {m : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ m) {L : ℝ} (hL : 0 < L) (k : ℕ)
    {B : ℝ} (hC : 0 < B) (hb : ∀ t ∈ Set.Icc (0 : ℝ) L, |q.eval t| ≤ B) :
    |(derivative^[k] q).eval 0| ≤ (2 * (m : ℝ) ^ 2 / L) ^ k * B := by
  set q₂ : ℝ[X] := q.comp (C (L / 2) * X) with hq₂
  set R : ℝ[X] := C B⁻¹ * q₂.comp (1 - X) with hR
  have hdeg : R.degree ≤ m := by
    refine degree_le_of_natDegree_le ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_comp_le.trans ?_
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      have : (1 - X : ℝ[X]) = C (-1) * X + C 1 := by simp; ring
      rw [this]; exact natDegree_linear_le
    have h2 : q₂.natDegree ≤ m := by
      refine natDegree_comp_le.trans ?_
      have : (C (L / 2) * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_X _ (by positivity)).le
      calc q.natDegree * (C (L / 2) * X : ℝ[X]).natDegree ≤ m * 1 := Nat.mul_le_mul hq this
        _ = m := mul_one m
    calc q₂.natDegree * (1 - X : ℝ[X]).natDegree ≤ m * 1 := Nat.mul_le_mul h2 h1
      _ = m := mul_one m
  have hbR : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 := by
    intro x hx
    have ht : L / 2 * (1 - x) ∈ Set.Icc (0 : ℝ) L := by
      constructor
      · have := hx.2; have : 0 ≤ 1 - x := by linarith
        positivity
      · have := hx.1; nlinarith
    have := hb _ ht
    simp only [hR, hq₂, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X, abs_mul,
      abs_inv, abs_of_pos hC]
    rw [inv_mul_le_iff₀ hC, mul_one]
    exact this
  have key := abs_iterate_derivative_eval_one_le k hdeg hbR
  have hder : (derivative^[k] R).eval 1
      = B⁻¹ * ((-1) ^ k * ((L / 2) ^ k * (derivative^[k] q).eval 0)) := by
    have e1 : (derivative^[k] q₂).eval 0 = (L / 2) ^ k * (derivative^[k] q).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
        coeff_iterate_derivative, hq₂, comp_C_mul_X_coeff]
      simp only [zero_add, nsmul_eq_mul]
      ring
    rw [hR, iterate_derivative_C_mul, iterate_derivative_comp_one_sub_X]
    simp [e1]
  rw [hder] at key
  have hk2 : (0 : ℝ) < (L / 2) ^ k := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hC, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos hk2, inv_mul_le_iff₀ hC] at key
  have : (2 * (m : ℝ) ^ 2 / L) ^ k * B = ((L / 2) ^ k)⁻¹ * (B * (m : ℝ) ^ (2 * k)) := by
    rw [div_pow, mul_pow, div_pow, pow_mul]
    field_simp
  rw [this, le_inv_mul_iff₀ hk2]
  exact key

/-- Lemma 4.7 in the form in which it is used: if $`p` has complex coefficients and degree at
most $`m`, and $`|p| \le C` on $`[0,L]`, then $`|p^{(k)}(0)| \le (2m^2/L)^k C`. The complex case
follows from the real one applied to $`\operatorname{Re}(\alpha p)` with $`|\alpha| = 1`. -/
theorem markov_of_bound {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ m) {L : ℝ} (hL : 0 < L) (k : ℕ)
    {C : ℝ} (hb : ∀ t ∈ Set.Icc (0 : ℝ) L, ‖p.eval (t : ℂ)‖ ≤ C) :
    ‖(derivative^[k] p).eval 0‖ ≤ (2 * (m : ℝ) ^ 2 / L) ^ k * C := by
  set z : ℂ := (derivative^[k] p).eval 0 with hz
  set r : ℝ := (2 * (m : ℝ) ^ 2 / L) ^ k with hr
  have hr0 : 0 ≤ r := by positivity
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 ⟨le_rfl, hL.le⟩)
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  -- the real polynomial `q = Re (conj z · p)`
  set w : ℂ := (starRingEnd ℂ) z with hw
  set q : ℝ[X] := ∑ i ∈ range (m + 1), monomial i (w * p.coeff i).re with hq
  have hqdeg : q.natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hqeval : ∀ t : ℝ, q.eval t = (w * p.eval (t : ℂ)).re := by
    intro t
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum, Complex.re_sum, hq,
      eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, ← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hqcoeff : q.coeff k = (w * p.coeff k).re := by
    rw [hq, finsetSum_coeff]
    have hm : ∀ i, (monomial i (w * p.coeff i).re : ℝ[X]).coeff k
        = if i = k then (w * p.coeff i).re else 0 := fun i => by
      rw [coeff_monomial, Finsupp.single_apply]
    simp only [hm]
    rw [Finset.sum_ite_eq' (range (m + 1)) k]
    split_ifs with h
    · rfl
    · have : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by
        have := Finset.mem_range.not.mp h; omega)
      simp [this]
  have hqder : (derivative^[k] q).eval 0 = ‖z‖ ^ 2 := by
    have hzk : z = (k.factorial : ℂ) * p.coeff k := by
      rw [hz, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
      simp [Nat.descFactorial_self]
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      hqcoeff, nsmul_eq_mul]
    have : ((k.factorial : ℝ) * (w * p.coeff k).re : ℝ) = (w * z).re := by
      rw [hzk, mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [this, hw, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  -- apply the real inequality with the bound `‖z‖ (C + ε)`
  have key : ∀ ε : ℝ, 0 < ε → ‖z‖ ≤ r * (C + ε) := by
    intro ε hε
    have hB : 0 < ‖z‖ * (C + ε) := by positivity
    have hbq : ∀ t ∈ Set.Icc (0 : ℝ) L, |q.eval t| ≤ ‖z‖ * (C + ε) := by
      intro t ht
      rw [hqeval]
      calc |(w * p.eval (t : ℂ)).re| ≤ ‖w * p.eval (t : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ * ‖p.eval (t : ℂ)‖ := by rw [norm_mul, hw, RCLike.norm_conj]
        _ ≤ ‖z‖ * (C + ε) := by gcongr; linarith [hb t ht]
    have := markov_real hqdeg hL k hB hbq
    rw [hqder, abs_of_nonneg (by positivity), sq, ← hr, ← mul_assoc, mul_comm r ‖z‖,
      mul_assoc] at this
    exact le_of_mul_le_mul_left this hzpos
  by_contra hcon
  push Not at hcon
  have hε : 0 < (‖z‖ - r * C) / (r + 1) := by
    apply div_pos <;> linarith
  have := key _ hε
  have h2 : r * ((‖z‖ - r * C) / (r + 1)) < ‖z‖ - r * C := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- *Markov's inequality.* Let $`p` be a polynomial of degree at most $`m` with complex coefficients,
and let $`L>0`. Then for $`k\ge0`
$$`|p^{(k)}(0)|\le\Bigl(\frac{2m^2}L\Bigr)^k\max_{0\le t\le L}|p(t)| .` -/
@[blueprint "lem:markov", paper_env lemma "4.7"]
theorem markov {m : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ m) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ‖(derivative^[k] p).eval 0‖
      ≤ (2 * (m : ℝ) ^ 2 / L) ^ k * sSup ((fun t : ℝ => ‖p.eval (t : ℂ)‖) '' Set.Icc 0 L) := by
  refine markov_of_bound hp hL k fun t ht => ?_
  refine le_csSup ?_ (Set.mem_image_of_mem _ ht)
  refine IsCompact.bddAbove (IsCompact.image_of_continuousOn isCompact_Icc ?_)
  exact (continuous_norm.comp (p.continuous.comp Complex.continuous_ofReal)).continuousOn

end ConvexISP
