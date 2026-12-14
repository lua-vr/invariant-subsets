import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Algebra
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-!
# Polynomials with Gaussian rational coefficients

Polynomials with coefficients in $`\mathbb Q + i\mathbb Q` (proof of Theorem A,
`overleaf/subset.tex` §5.g): the targets $`q_n` run through them, each infinitely often
(`IsRichSeq`), and the operators $`q(T)` are norm dense in $`\mathcal A(T)`
(`exists_ratPoly_near_elemental`).
-/

open Polynomial

noncomputable section

namespace Subset

/-- $`a + ib` for rational $`a, b`. -/
def ratCoeff (c : ℚ × ℚ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

theorem ratCoeff_zero : ratCoeff 0 = 0 := by simp [ratCoeff]

theorem exists_ratCoeff_near (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℚ × ℚ, ‖z - ratCoeff c‖ < δ := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - δ / 2 < z.re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - δ / 2 < z.im by linarith)
  refine ⟨(a, b), (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  have h1 : (z - ratCoeff (a, b)).re = z.re - a := by simp [ratCoeff]
  have h2 : (z - ratCoeff (a, b)).im = z.im - b := by simp [ratCoeff]
  rw [h1, h2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

/-- The polynomial with coefficients $`a_k \in \mathbb Q + i\mathbb Q`; these are the polynomials
with coefficients in $`\mathbb Q + i\mathbb Q`, a countable set. -/
def ratPoly (a : ℕ →₀ ℚ × ℚ) : ℂ[X] := ∑ k ∈ a.support, monomial k (ratCoeff (a k))

theorem ratPoly_eq_sum (a : ℕ →₀ ℚ × ℚ) (n : ℕ) (h : a.support ⊆ Finset.range n) :
    ratPoly a = ∑ k ∈ Finset.range n, monomial k (ratCoeff (a k)) := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.1 hk, ratCoeff_zero, monomial_zero_right]

/-- Every polynomial with coefficients in $`\mathbb Q + i\mathbb Q` occurs infinitely often in the
sequence `qt`, at indices $`n \equiv 2 \bmod 9`. -/
def IsRichSeq (qt : ℕ → ℂ[X]) : Prop :=
  ∀ a : ℕ →₀ ℚ × ℚ, ∀ M : ℕ, ∃ n, M ≤ n ∧ n % 9 = 2 ∧ qt n = ratPoly a

theorem exists_richSeq : ∃ qt : ℕ → ℂ[X], IsRichSeq qt := by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ →₀ ℚ × ℚ)
  refine ⟨fun n => ratPoly (e (Nat.unpair (n / 9)).1), fun a M => ?_⟩
  obtain ⟨j, rfl⟩ := he a
  refine ⟨9 * Nat.pair j M + 2, ?_, by omega, ?_⟩
  · have := Nat.right_le_pair j M
    omega
  · simp only
    rw [show (9 * Nat.pair j M + 2) / 9 = Nat.pair j M by omega, Nat.unpair_pair]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem aeval_mem_elemental (T : H →L[ℂ] H) (p : ℂ[X]) : aeval T p ∈ Algebra.elemental ℂ T :=
  Subalgebra.le_topologicalClosure _ (aeval_mem_adjoin_singleton ℂ T)

/-- Operators $`q(T)`, $`q` with coefficients in $`\mathbb Q + i\mathbb Q`, approximate every
$`p(T)` in norm. -/
theorem exists_ratPoly_norm_near (T : H →L[ℂ] H) (p : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ →₀ ℚ × ℚ, ‖aeval T p - aeval T (ratPoly a)‖ < ε := by
  classical
  set n := p.natDegree + 1 with hn
  set B := ∑ k ∈ Finset.range n, ‖T ^ k‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hδ : 0 < ε / (B + 1) := by positivity
  choose c hc using fun k : ℕ => exists_ratCoeff_near (p.coeff k) hδ
  let a : ℕ →₀ ℚ × ℚ := Finsupp.onFinset (Finset.range n) (fun k => if k < n then c k else 0)
    (fun k hk => by
      rw [Finset.mem_range]
      by_contra h
      exact hk (ite_eq_right h))
  have ha : ∀ k ∈ Finset.range n, a k = c k := fun k hk => by
    simp only [a, Finsupp.onFinset_apply, ite_eq_left (Finset.mem_range.1 hk)]
  refine ⟨a, ?_⟩
  have e1 : aeval T (ratPoly a) = ∑ k ∈ Finset.range n, ratCoeff (c k) • T ^ k := by
    rw [ratPoly_eq_sum a n Finsupp.support_onFinset_subset, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ha k hk]
  have e0 : aeval T p = ∑ k ∈ Finset.range n, p.coeff k • T ^ k := by
    rw [aeval_eq_sum_range' (by omega : p.natDegree < n)]
  rw [e1, e0, ← Finset.sum_sub_distrib]
  have h2 : ∀ k ∈ Finset.range n,
      ‖p.coeff k • T ^ k - ratCoeff (c k) • T ^ k‖ ≤ ε / (B + 1) * ‖T ^ k‖ := by
    intro k _
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (hc k).le (norm_nonneg _)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum h2)).trans_lt ?_
  rw [← Finset.mul_sum, ← hB, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Every element of $`\mathcal A(T)` is a norm limit of operators $`q(T)`, $`q` with coefficients
in $`\mathbb Q + i\mathbb Q`. -/
theorem exists_ratPoly_near_elemental (T : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : A ∈ Algebra.elemental ℂ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ →₀ ℚ × ℚ, ‖aeval T (ratPoly a) - A‖ < ε := by
  have hA' : A ∈ closure ((Algebra.adjoin ℂ {T} : Subalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H)) :=
    hA
  obtain ⟨b, hb, hbd⟩ := Metric.mem_closure_iff.1 hA' (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨p, rfl⟩ := hb
  obtain ⟨a, ha⟩ := exists_ratPoly_norm_near T p (half_pos hε)
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at hbd
  have hbd' : ‖A - aeval T p‖ < ε / 2 := hbd
  have t := norm_sub_le_norm_sub_add_norm_sub (aeval T (ratPoly a)) (aeval T p) A
  have r1 := norm_sub_rev (aeval T p) (aeval T (ratPoly a))
  have r2 := norm_sub_rev A (aeval T p)
  linarith

end Subset
