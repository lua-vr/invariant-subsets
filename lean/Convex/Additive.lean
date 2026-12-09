/-
§3.e of `convex-ISP-05.tex`: Theorem 3.11 (`thm:additive`), closed invariant sets which are stable
under addition.
-/
import Convex.Translates
import Convex.Poisson

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal Pointwise

noncomputable section

namespace ConvexISP

/-! ### Step 1: a polynomial with non-negative integer coefficients -/

/-- If `⌊N x⌋₊ = ⌊N y⌋₊` for `x, y ≥ 0`, then `|x − y| < 1/N`. -/
lemma abs_sub_lt_of_floor_eq {N : ℕ} (hN : 0 < N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊(N : ℝ) * x⌋₊ = ⌊(N : ℝ) * y⌋₊) : |x - y| < 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Nat.floor_le (mul_nonneg hN'.le hx)
  have h2 := Nat.lt_floor_add_one ((N : ℝ) * x)
  have h3 := Nat.floor_le (mul_nonneg hN'.le hy)
  have h4 := Nat.lt_floor_add_one ((N : ℝ) * y)
  rw [h] at h1 h2
  rw [abs_sub_lt_iff, lt_div_iff₀ hN', lt_div_iff₀ hN']
  constructor <;> nlinarith

/-- Simultaneous Dirichlet approximation (Step 1 of the proof of Theorem 3.11): for
$`a, b \in \mathbb{R}` and $`N \ge 1` there are integers $`q \ge 1`, $`m`, $`n` with
$`|qa - m| < 1/N` and $`|qb - n| < 1/N`, by the pigeonhole principle on $`N^2 + 1` points of
$`[0,1)^2`. -/
@[blueprint]
lemma exists_simultaneous_approx (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ m n : ℤ, |q * a - m| < 1 / N ∧ |q * b - n| < 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set f : ℕ → ℕ × ℕ := fun j =>
    (⌊(N : ℝ) * Int.fract (j * a)⌋₊, ⌊(N : ℝ) * Int.fract (j * b)⌋₊) with hf
  have hlt : ∀ z : ℝ, ⌊(N : ℝ) * Int.fract z⌋₊ < N := fun z => by
    rw [Nat.floor_lt (mul_nonneg hN'.le (Int.fract_nonneg z))]
    have := Int.fract_lt_one z
    nlinarith
  have hmaps : Set.MapsTo f (Finset.range (N ^ 2 + 1) : Set ℕ)
      (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)) := fun j _ => by
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, hf]
    exact ⟨hlt _, hlt _⟩
  have hcard : (Finset.range N ×ˢ Finset.range N).card < (Finset.range (N ^ 2 + 1)).card := by
    simp [sq]
  obtain ⟨i, -, j, -, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- the smaller index is subtracted from the larger one
  obtain ⟨i, j, hlt', hfij⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, hfij⟩
    · exact ⟨j, i, h, hfij.symm⟩
  simp only [hf, Prod.mk.injEq] at hfij
  have key : ∀ c : ℝ, ((j - i : ℕ) : ℝ) * c - ((⌊(j : ℝ) * c⌋ - ⌊(i : ℝ) * c⌋ : ℤ) : ℝ)
      = Int.fract ((j : ℝ) * c) - Int.fract ((i : ℝ) * c) := fun c => by
    rw [Nat.cast_sub hlt'.le, Int.fract, Int.fract]; push_cast; ring
  refine ⟨j - i, by omega, ⌊(j : ℝ) * a⌋ - ⌊(i : ℝ) * a⌋, ⌊(j : ℝ) * b⌋ - ⌊(i : ℝ) * b⌋, ?_, ?_⟩
  · rw [key, abs_sub_comm]
    exact abs_sub_lt_of_floor_eq hN (Int.fract_nonneg _) (Int.fract_nonneg _) hfij.1
  · rw [key, abs_sub_comm]
    exact abs_sub_lt_of_floor_eq hN (Int.fract_nonneg _) (Int.fract_nonneg _) hfij.2

/-- Step 1 of the proof of Theorem 3.11: for $`\lambda \in \mathbb{C} \setminus \mathbb{R}` there
are natural numbers $`q \ge 1`, $`m`, $`n` and $`k \ge 1` with
$`|q + m\lambda^k + n\lambda^{k+1}| < 1`. -/
@[blueprint]
lemma exists_nat_poly_lt_one (lam : ℂ) (hlam : lam.im ≠ 0) :
    ∃ q m n k : ℕ, 1 ≤ q ∧ 1 ≤ k ∧ ‖(q : ℂ) + m * lam ^ k + n * lam ^ (k + 1)‖ < 1 := by
  -- the polynomial has real coefficients, so we may replace `λ` by `λ̄`
  wlog him : 0 < lam.im generalizing lam
  · obtain ⟨q, m, n, k, hq, hk, h⟩ := this (conj lam) (by simpa using hlam)
      (by rw [Complex.conj_im]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 him) hlam))
    refine ⟨q, m, n, k, hq, hk, ?_⟩
    rw [← Complex.norm_conj]
    simpa [map_add, map_mul, map_pow, map_natCast] using h
  have hlam0 : lam ≠ 0 := fun h => by simp [h] at him
  set θ := Complex.arg lam with hθ
  have hsinθ : 0 < Real.sin θ := by
    rw [hθ, Complex.sin_arg]; exact div_pos him (norm_pos_iff.2 hlam0)
  have hθ0 : 0 < θ := by
    by_contra h
    push Not at h
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg lam).le).not_gt hsinθ
  have hθπ : θ < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi lam) fun h => ?_
    rw [h, Real.sin_pi] at hsinθ
    exact lt_irrefl _ hsinθ
  -- `Im λ^j = |λ|^j sin(jθ)`
  have him_pow : ∀ j : ℕ, (lam ^ j).im = ‖lam‖ ^ j * Real.sin (j * θ) := by
    intro j
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I lam]
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow,
      show (j : ℂ) * (lam.arg * Complex.I) = ((j * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  -- `k = ⌊π/θ⌋₊`, so that `kθ ≤ π < (k+1)θ`
  set k := ⌊Real.pi / θ⌋₊ with hk
  have hk1 : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hθ0]; linarith)
  have hkθ : (k : ℝ) * θ ≤ Real.pi := by
    have := Nat.floor_le (div_nonneg Real.pi_pos.le hθ0.le)
    rwa [← hk, le_div_iff₀ hθ0] at this
  have hk1θ : Real.pi < ((k + 1 : ℕ) : ℝ) * θ := by
    have := Nat.lt_floor_add_one (Real.pi / θ)
    rw [← hk, div_lt_iff₀ hθ0] at this
    push_cast
    linarith
  set u := lam ^ k with hu
  set v := lam ^ (k + 1) with hv
  have hu_im : 0 ≤ u.im := by
    rw [hu, him_pow]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hkθ)
  have hv_im : v.im ≤ 0 := by
    rw [hv, him_pow]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((k + 1 : ℕ) : ℝ) * θ - Real.pi)
      (by linarith) (by push_cast at hk1θ ⊢; linarith)
    rw [Real.sin_sub_pi] at hs
    linarith
  -- `D = Im(ū v) = |u|² Im λ > 0`
  set D := u.re * v.im - u.im * v.re with hD
  have hD0 : 0 < D := by
    have e : D = Complex.normSq u * lam.im := by
      have h1 : (conj u * v).im = D := by
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hD]
        ring
      have h2 : conj u * v = (Complex.normSq u : ℂ) * lam := by
        rw [hv, pow_succ, ← hu, ← mul_assoc, Complex.normSq_eq_conj_mul_self]
      rw [← h1, h2, Complex.im_ofReal_mul]
    rw [e]
    exact mul_pos (Complex.normSq_pos.2 (pow_ne_zero _ hlam0)) him
  -- `a, b ≥ 0` with `a λ^k + b λ^{k+1} = -1`
  set a := -v.im / D with ha
  set b := u.im / D with hb
  have ha0 : 0 ≤ a := div_nonneg (neg_nonneg.2 hv_im) hD0.le
  have hb0 : 0 ≤ b := div_nonneg hu_im hD0.le
  have hab : (a : ℂ) * u + (b : ℂ) * v = -1 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.neg_re, Complex.one_re, ha, hb]
      field_simp
      rw [hD]
      ring
    · simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.neg_im, Complex.one_im, ha, hb]
      field_simp
      ring
  -- Dirichlet approximation with `N > |λ|^k + |λ|^{k+1}`
  obtain ⟨N, hN⟩ := exists_nat_gt (‖u‖ + ‖v‖)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one hN']; exact_mod_cast hN0
  obtain ⟨q, hq, m, n, hm, hn⟩ := exists_simultaneous_approx a b hN0
  have hm0 : 0 ≤ m := by
    have h1 : (-1 : ℝ) < m := by
      linarith [(abs_lt.1 hm).2, mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) ha0]
    have : (-1 : ℤ) < m := by exact_mod_cast h1
    omega
  have hn0 : 0 ≤ n := by
    have h1 : (-1 : ℝ) < n := by
      linarith [(abs_lt.1 hn).2, mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) hb0]
    have : (-1 : ℤ) < n := by exact_mod_cast h1
    omega
  refine ⟨q, m.toNat, n.toNat, k, hq, hk1, ?_⟩
  have hmc : ((m.toNat : ℕ) : ℂ) = (m : ℂ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  have hnc : ((n.toNat : ℕ) : ℂ) = (n : ℂ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  -- `P(λ) = (m − qa) λ^k + (n − qb) λ^{k+1}`
  have e : (q : ℂ) + (m.toNat : ℕ) * u + (n.toNat : ℕ) * v
      = (((m : ℝ) - q * a : ℝ) : ℂ) * u + (((n : ℝ) - q * b : ℝ) : ℂ) * v := by
    rw [hmc, hnc]
    push_cast
    linear_combination (q : ℂ) * hab
  rw [e]
  calc _ ≤ ‖(((m : ℝ) - q * a : ℝ) : ℂ) * u‖ + ‖(((n : ℝ) - q * b : ℝ) : ℂ) * v‖ :=
        norm_add_le _ _
    _ = |(m : ℝ) - q * a| * ‖u‖ + |(n : ℝ) - q * b| * ‖v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ 1 / N * ‖u‖ + 1 / N * ‖v‖ := by
        gcongr
        · rw [abs_sub_comm]; exact hm.le
        · rw [abs_sub_comm]; exact hn.le
    _ = (‖u‖ + ‖v‖) / N := by ring
    _ < 1 := by rw [div_lt_one hN']; exact hN

/-! ### Steps 2 and 3 -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Step 2 of the proof of Theorem 3.11: a set $`F` with $`F + F \subset F` which is invariant
under $`S` is invariant under $`P(S)`, for every non-zero polynomial $`P` with non-negative integer
coefficients. -/
@[blueprint]
lemma aeval_mem_of_add (S : X →L[ℂ] X) (F : Set X) (hinv : IsInvariant S F) (hadd : F + F ⊆ F)
    (P : Polynomial ℕ) (hP : P ≠ 0) (u : X) (hu : u ∈ F) : (Polynomial.aeval S P) u ∈ F := by
  have hadd' : ∀ a b, a ∈ F → b ∈ F → a + b ∈ F := fun a b ha hb => hadd ⟨a, ha, b, hb, rfl⟩
  have hnsmul : ∀ (a : ℕ), 1 ≤ a → ∀ v ∈ F, a • v ∈ F := by
    intro a ha v hv
    induction a, ha using Nat.le_induction with
    | base => simpa using hv
    | succ n _ ih => rw [succ_nsmul]; exact hadd' _ _ ih hv
  have e : (Polynomial.aeval S P) u = ∑ k ∈ P.support, P.coeff k • (S ^ k) u := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_natCast, ← nsmul_eq_mul]
    rfl
  rw [e]
  apply Finset.sum_induction_nonempty _ (· ∈ F) hadd'
  · exact Polynomial.nonempty_support_iff.2 hP
  · intro k hk
    exact hnsmul _ (Nat.one_le_iff_ne_zero.2 (Polynomial.mem_support_iff.1 hk)) _
      (pow_mem_of_invariant hinv hu k)

/-- Steps 2 and 3 of the proof of Theorem 3.11: if $`\sigma(T) \subset \{\mu\}` with $`|\mu| < 1`,
then $`\sum_n \|T^n x\| < \infty`. -/
@[blueprint]
lemma summable_norm_pow_apply (T : X →L[ℂ] X) (μ : ℂ) (hσ : spectrum ℂ T ⊆ {μ}) (hμ1 : ‖μ‖ < 1)
    (x : X) : Summable fun n : ℕ => ‖(T ^ n) x‖ := by
  obtain ⟨q, hq1, hq2⟩ := exists_between hμ1
  have hq0 : 0 < q := lt_of_le_of_lt (norm_nonneg _) hq1
  have hrad : spectralRadius ℂ T < ENNReal.ofReal q := by
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1)
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    rw [mem_singleton_iff.1 (hσ hz), ofReal_norm]
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have hev : ∀ᶠ n : ℕ in atTop, ‖(T ^ n) x‖ ≤ q ^ n * ‖x‖ := by
    filter_upwards [h1.eventually (gt_mem_nhds hrad), eventually_ge_atTop 1] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    have h2 : ‖T ^ n‖ ^ (1 / (n : ℝ)) < q := (ENNReal.ofReal_lt_ofReal_iff hq0).1 hn
    have h3 : ‖T ^ n‖ ≤ q ^ n := by
      rw [← Real.rpow_inv_natCast_pow (norm_nonneg (T ^ n)) hn0, ← one_div]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h2.le n
    exact ((T ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one hq0.le hq2).mul_right ‖x‖) ?_
  filter_upwards [hev] with n hn
  rwa [norm_norm]

/-- Closed additive invariant sets. Let $`Q` be a quasinilpotent operator on a complex Banach space
$`X` with $`\dim X \ge 2` and $`\operatorname{Lat}(Q) = \{\{0\}, X\}`, let
$`\lambda \in \mathbb{C} \setminus \mathbb{R}`, and put $`S = \lambda I + Q`. If $`F` is a closed
set with $`S(F) \subset F` and $`F + F \subset F`, then $`F` is $`\emptyset`, $`\{0\}` or $`X`. -/
@[blueprint "thm:additive"]
theorem additive (hdim : 2 ≤ Module.rank ℂ X) (Q : X →L[ℂ] X) (hQ : Quasinilpotent Q)
    (hL : Ltriv Q) (lam : ℂ) (hlam : lam.im ≠ 0) (F : Set X) (hcl : IsClosed F)
    (hinv : IsInvariant (lam • (1 : X →L[ℂ] X) + Q) F) (hadd : F + F ⊆ F) :
    F = ∅ ∨ F = {0} ∨ F = univ := by
  set S := lam • (1 : X →L[ℂ] X) + Q with hS
  have hadd' : ∀ a b, a ∈ F → b ∈ F → a + b ∈ F := fun a b ha hb => hadd ⟨a, ha, b, hb, rfl⟩
  have hσS : spectrum ℂ S ⊆ {lam} := spectrum_translate Q hQ lam
  -- Step 1: `P(z) = q + m z^k + n z^{k+1}`, written as `P = P₀ + 1`
  obtain ⟨q, m, n, k, hq, hk, hPlam⟩ := exists_nat_poly_lt_one lam hlam
  set P₀ : Polynomial ℕ := Polynomial.C (q - 1) + Polynomial.C m * Polynomial.X ^ k
    + Polynomial.C n * Polynomial.X ^ (k + 1) with hP₀
  set P : Polynomial ℕ := P₀ + 1 with hP
  set μ : ℂ := (P.map (Nat.castRingHom ℂ)).eval lam with hμ
  have hPeval : μ = (q : ℂ) + m * lam ^ k + n * lam ^ (k + 1) := by
    rw [hμ, hP, hP₀]
    simp
    push_cast [Nat.cast_sub hq]
    ring
  have hμ1 : ‖μ‖ < 1 := hPeval ▸ hPlam
  have hPcoeff0 : P.coeff 0 = q := by
    simp [hP, hP₀, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ k by omega]
    omega
  have hPdeg : 0 < P.natDegree := by
    by_contra h0
    have hC := Polynomial.eq_C_of_natDegree_le_zero (not_lt.1 h0)
    rw [hPcoeff0] at hC
    rw [hμ, hC, Polynomial.map_C, Polynomial.eval_C] at hμ1
    have : (q : ℝ) < 1 := by simpa using hμ1
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hPdeg
  have hP₀0 : P₀ ≠ 0 := by
    rintro h
    rw [hP, h, zero_add, Polynomial.natDegree_one] at hPdeg
    exact lt_irrefl _ hPdeg
  -- Step 2: `F` is a group
  set L : X →L[ℂ] X := Polynomial.aeval S P with hLdef
  have hLc : L = Polynomial.aeval S (P.map (Nat.castRingHom ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ S P).symm
  have hL₀ : ∀ y, L y = (Polynomial.aeval S P₀) y + y := by
    intro y
    rw [hLdef, hP, map_add, map_one]
    rfl
  have hL1 : ∀ u ∈ F, L u - u ∈ F := fun u hu => by
    rw [hL₀, add_sub_cancel_right]
    exact aeval_mem_of_add S F hinv hadd P₀ hP₀0 u hu
  have hLF : ∀ u ∈ F, L u ∈ F := fun u hu => by
    rw [hL₀]
    exact hadd' _ _ (aeval_mem_of_add S F hinv hadd P₀ hP₀0 u hu) hu
  have hLinvF : IsInvariant L F := by rintro _ ⟨y, hy, rfl⟩; exact hLF y hy
  have hσL : spectrum ℂ L ⊆ {μ} := by
    rw [hLc, spectrum.map_polynomial_aeval]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.1 (hσS hz)]
    exact mem_singleton_iff.2 rfl
  -- `L = Q^s h(S)` with `h(S)` invertible, so `L` is injective
  have hLinj : Function.Injective L := by
    have hPc0 : P.map (Nat.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Nat.cast_injective).2 hP0
    obtain ⟨h, hPh, hndvd⟩ :=
      (P.map (Nat.castRingHom ℂ)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hPc0 lam
    have hh : h.eval lam ≠ 0 := fun h0 => hndvd (Polynomial.dvd_iff_isRoot.2 h0)
    have hhS : IsUnit (Polynomial.aeval S h) := by
      rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval]
      rintro ⟨z, hz, hz0⟩
      rw [mem_singleton_iff.1 (hσS hz)] at hz0
      exact hh hz0
    obtain ⟨w, hw⟩ := hhS
    have hwinj : Function.Injective (Polynomial.aeval S h) := by
      refine Function.LeftInverse.injective (g := ((↑w⁻¹ : X →L[ℂ] X) : X → X)) fun y => ?_
      rw [← hw, ← mul_apply_eq_comp, Units.inv_mul]
      rfl
    have hLfac : L = Q ^ (P.map (Nat.castRingHom ℂ)).rootMultiplicity lam
        * Polynomial.aeval S h := by
      rw [hLc]
      conv_lhs => rw [hPh]
      rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hS,
        Algebra.algebraMap_eq_smul_one, add_sub_cancel_left]
    intro a b hab
    rw [hLfac, mul_apply_eq_comp, mul_apply_eq_comp, pow_apply_eq_iterate,
      pow_apply_eq_iterate] at hab
    exact hwinj (((injective_of_ltriv hdim hL).iterate _) hab)
  -- `L^j u − u ∈ F`, `L^j u → 0`, hence `−u ∈ F`
  have hsub : ∀ u ∈ F, ∀ j, 1 ≤ j → (L ^ j) u - u ∈ F := by
    intro u hu j hj
    induction j, hj using Nat.le_induction with
    | base => simpa using hL1 u hu
    | succ j _ ih =>
      have e : (L ^ (j + 1)) u - u = L ((L ^ j) u - u) + (L u - u) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub]
        abel
      rw [e]
      exact hadd' _ _ (hLF _ ih) (hL1 u hu)
  have hneg : ∀ u ∈ F, -u ∈ F := by
    intro u hu
    have ht : Tendsto (fun j : ℕ => (L ^ j) u - u) atTop (𝓝 (0 - u)) :=
      (tendsto_zero_iff_norm_tendsto_zero.2
        (summable_norm_pow_apply L μ hσL hμ1 u).tendsto_atTop_zero).sub_const u
    rw [zero_sub] at ht
    exact hcl.mem_of_tendsto ht ((eventually_ge_atTop 1).mono fun j hj => hsub u hu j hj)
  rcases F.eq_empty_or_nonempty with hF | ⟨u₀, hu₀⟩
  · exact Or.inl hF
  right
  have h0F : (0 : X) ∈ F := by simpa using hadd' _ _ hu₀ (hneg u₀ hu₀)
  let FG : AddSubgroup X :=
    { carrier := F
      zero_mem' := h0F
      add_mem' := fun {a b} ha hb => hadd' a b ha hb
      neg_mem' := fun {a} ha => hneg a ha }
  by_cases hx : ∃ x ∈ F, x ≠ 0
  swap
  · left
    push Not at hx
    ext y
    rw [mem_singleton_iff]
    exact ⟨hx y, fun h => h ▸ h0F⟩
  right
  obtain ⟨x, hxF, hx0⟩ := hx
  -- Step 3: density. `V_N` is the closed real span of `S^r L^j x`, `r < d = deg P`, `j ≥ N`.
  set d := P.natDegree with hd
  have hpd : P.coeff d ≠ 0 := by
    rw [hd]
    exact Polynomial.leadingCoeff_ne_zero.2 hP0
  have hSd : ∀ y, (S ^ d) y = (P.coeff d : ℝ)⁻¹ •
      (L y - ∑ i ∈ Finset.range d, (P.coeff i : ℝ) • (S ^ i) y) := by
    intro y
    have e : L y = ∑ i ∈ Finset.range d, (P.coeff i : ℝ) • (S ^ i) y
        + (P.coeff d : ℝ) • (S ^ d) y := by
      rw [hLdef, Polynomial.aeval_eq_sum_range, ← hd, Finset.sum_range_succ, add_apply,
        sum_apply]
      simp only [smul_apply, Nat.cast_smul_eq_nsmul]
    rw [e, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hpd), one_smul]
  set g : ℕ → Fin d × ℕ → X := fun N i => (S ^ (i.1 : ℕ)) ((L ^ (i.2 + N)) x) with hg
  set V : ℕ → Submodule ℝ X := fun N => (Submodule.span ℝ (range (g N))).topologicalClosure
    with hV
  have hgF : ∀ N i, g N i ∈ F := fun N i =>
    pow_mem_of_invariant hinv (pow_mem_of_invariant hLinvF hxF _) _
  have hgV : ∀ N i, g N i ∈ V N := fun N i =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hgL : ∀ N j, g N (⟨0, hPdeg⟩, j + 1) = L ((L ^ (j + N)) x) := by
    intro N j
    simp only [hg, pow_zero, one_apply_eq_self]
    rw [show j + 1 + N = (j + N) + 1 by omega, pow_succ', mul_apply_eq_comp]
  -- `V_N` is invariant under `S`
  have hVinv : ∀ N, ∀ y ∈ V N, S y ∈ V N := by
    intro N
    have hspan : Submodule.span ℝ (range (g N)) ≤
        (V N).comap ((S.restrictScalars ℝ : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨r, j⟩, rfl⟩
      show S (g N (r, j)) ∈ V N
      have e : S (g N (r, j)) = (S ^ ((r : ℕ) + 1)) ((L ^ (j + N)) x) := by
        simp only [hg, pow_succ', mul_apply_eq_comp]
      rw [e]
      rcases lt_or_eq_of_le (show (r : ℕ) + 1 ≤ d from r.2) with hr | hr
      · exact hgV N (⟨(r : ℕ) + 1, hr⟩, j)
      · rw [hr, hSd]
        refine (V N).smul_mem _ ((V N).sub_mem ?_ ((V N).sum_mem fun i hi => (V N).smul_mem _ ?_))
        · rw [← hgL]
          exact hgV N _
        · exact hgV N (⟨i, Finset.mem_range.1 hi⟩, j)
    intro y hy
    exact Submodule.topologicalClosure_minimal _ hspan
      ((Submodule.isClosed_topologicalClosure _).preimage (S.restrictScalars ℝ).continuous) hy
  -- `V_N = X`, by Corollary 3.6(a) for `S` and the vector `L^N x ≠ 0`
  have hLS : Ltriv S := by
    unfold Ltriv
    rw [hS, Lat_smul_one_add]
    exact hL
  have h0σ : (0 : ℂ) ∉ spectrum ℂ S := fun h => by
    have := mem_singleton_iff.1 (hσS h)
    rw [← this] at hlam
    simp at hlam
  have hVtop : ∀ N, V N = ⊤ := by
    intro N
    set y := (L ^ N) x with hy
    have hy0 : y ≠ 0 := by
      intro h0
      apply hx0
      apply hLinj.iterate N
      rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate, ← hy, h0, map_zero]
    have hyV : y ∈ V N := by simpa [hg] using hgV N (⟨0, hPdeg⟩, 0)
    have horb : orbit S y ⊆ V N := by
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simpa using hyV
      | succ n ih =>
        show (S ^ (n + 1)) y ∈ V N
        rw [pow_succ', mul_apply_eq_comp]
        exact hVinv N _ ih
    have hspan : orbitSpan S y = ⊤ := by
      have hmem : orbitSpan S y ∈ Lat S := by
        refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
        have h1 : Submodule.span ℂ (orbit S y) ≤
            (Submodule.span ℂ (orbit S y)).comap (S : X →ₗ[ℂ] X) :=
          Submodule.span_le.2 fun o ho => Submodule.subset_span (orbit_invariant S y ⟨o, ho, rfl⟩)
        have h2 : S '' (Submodule.span ℂ (orbit S y) : Set X) ⊆ Submodule.span ℂ (orbit S y) := by
          rintro _ ⟨z, hz, rfl⟩
          exact h1 hz
        exact (image_closure_subset_closure_image S.continuous).trans (closure_mono h2)
      rw [hLS] at hmem
      rcases hmem with h | h
      · have hyy : y ∈ orbitSpan S y := orbit_subset_orbitSpan S y (self_mem_orbit S y)
        rw [h] at hyy
        exact absurd ((Submodule.mem_bot ℂ).1 hyy) hy0
      · exact h
    have hcone := hull_complex_a S h0σ {1 / lam} (PC_singleton _ lam hσS hlam) y
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ closure (Submodule.span ℝ≥0 (orbit S y) : Set X) := by
      rw [hcone, show (Submodule.span ℂ (orbit S y)).topologicalClosure = ⊤ from hspan]
      trivial
    have hsub : (Submodule.span ℝ≥0 (orbit S y) : Set X) ⊆ V N :=
      Submodule.span_le (p := (V N).restrictScalars ℝ≥0) |>.2 horb
    exact closure_minimal hsub (Submodule.isClosed_topologicalClosure _) hv
  -- approximation by integer combinations of the vectors `S^r L^j x ∈ F`
  apply eq_univ_of_forall
  intro v
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro η hη
  have hsum := summable_norm_pow_apply L μ hσL hμ1 x
  set K : ℝ := ∑ r : Fin d, ‖S ^ (r : ℕ)‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htail := tendsto_sum_nat_add fun j : ℕ => ‖(L ^ j) x‖
  obtain ⟨N, hN⟩ :=
    (htail.eventually (gt_mem_nhds (show 0 < η / 2 / (K + 1) by positivity))).exists
  have hv : v ∈ (V N : Set X) := by rw [hVtop N]; trivial
  rw [hV, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hv
  obtain ⟨w, hw, hvw⟩ := hv (η / 2) (half_pos hη)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hw
  refine ⟨∑ i ∈ c.support, round (c i) • g N i,
    FG.sum_mem fun i _ => FG.zsmul_mem (hgF N i) _, ?_⟩
  have hdiff : ‖(c.sum fun i a => a • g N i) - ∑ i ∈ c.support, round (c i) • g N i‖
      ≤ K * ∑' j, ‖(L ^ (j + N)) x‖ := by
    rw [Finsupp.sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ c.support, ‖c i • g N i - round (c i) • g N i‖ ≤ ‖g N i‖ := by
      intro i _
      rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((abs_sub_round _).trans (by norm_num))
    refine (Finset.sum_le_sum hterm).trans ?_
    -- the support lies in a box `Fin d × [0, J)`
    set J := c.support.sup Prod.snd + 1
    have hsubset : c.support ⊆ Finset.univ ×ˢ Finset.range J := fun i hi =>
      Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi))⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_product, hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    calc ∑ j ∈ Finset.range J, ‖g N (r, j)‖
        ≤ ∑ j ∈ Finset.range J, ‖S ^ (r : ℕ)‖ * ‖(L ^ (j + N)) x‖ :=
          Finset.sum_le_sum fun j _ => (S ^ (r : ℕ)).le_opNorm _
      _ = ‖S ^ (r : ℕ)‖ * ∑ j ∈ Finset.range J, ‖(L ^ (j + N)) x‖ := (Finset.mul_sum ..).symm
      _ ≤ ‖S ^ (r : ℕ)‖ * ∑' j, ‖(L ^ (j + N)) x‖ :=
          mul_le_mul_of_nonneg_left (((summable_nat_add_iff N).2 hsum).sum_le_tsum _
            fun _ _ => norm_nonneg _) (norm_nonneg _)
  have hKt : K * ∑' j, ‖(L ^ (j + N)) x‖ < η / 2 := by
    have ht0 : 0 ≤ ∑' j, ‖(L ^ (j + N)) x‖ := tsum_nonneg fun _ => norm_nonneg _
    calc K * ∑' j, ‖(L ^ (j + N)) x‖ ≤ (K + 1) * ∑' j, ‖(L ^ (j + N)) x‖ := by nlinarith
      _ < (K + 1) * (η / 2 / (K + 1)) := mul_lt_mul_of_pos_left hN (by positivity)
      _ = η / 2 := by field_simp
  calc dist v (∑ i ∈ c.support, round (c i) • g N i)
      ≤ dist v (c.sum fun i a => a • g N i)
        + dist (c.sum fun i a => a • g N i) (∑ i ∈ c.support, round (c i) • g N i) :=
        dist_triangle _ _ _
    _ < η / 2 + η / 2 := by
        rw [dist_eq_norm (c.sum _)]
        exact add_lt_add_of_lt_of_le hvw (hdiff.trans hKt.le)
    _ = η := by ring

end ConvexISP
