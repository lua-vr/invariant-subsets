/-
Theorem A of `subset.tex` (§4.f, "Proof of Theorem A"): a bounded operator on `ℓ²(ℕ, ℂ)` all of whose
non-zero vectors have a dense orbit.

The proof follows the paper: a tower with `τ_n = 1`, whose targets run through the polynomials with
coefficients in `ℚ + iℚ` (each occurring infinitely often; `q_n = 0` if the degree is not less than
`d_n`), with `ϑ_n = ‖q_n‖_𝔻 + 2`. By `cor:conv-limit` each such `q(T)` is a strong limit of powers of `T`,
and by `prop:universal-cyclicity` the vectors `q(T)x` are dense.

The existence of the tower is `Subset.exists_tower` (`Subset/TowerExists.lean`).
-/

import Subset.Cyclic
import Subset.ConvLevel
import Subset.TowerExists

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed)

/-! ### Polynomials with coefficients in `ℚ + iℚ` -/

/-- `a + ib` for rational `a, b`. -/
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

/-- The polynomial with coefficients `a_k ∈ ℚ + iℚ`; these are the polynomials with coefficients in
`ℚ + iℚ`, a countable set. -/
def ratPoly (a : ℕ →₀ ℚ × ℚ) : ℂ[X] := ∑ k ∈ a.support, monomial k (ratCoeff (a k))

theorem ratPoly_eq_sum (a : ℕ →₀ ℚ × ℚ) (n : ℕ) (h : a.support ⊆ Finset.range n) :
    ratPoly a = ∑ k ∈ Finset.range n, monomial k (ratCoeff (a k)) := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Finsupp.notMem_support_iff.1 hk, ratCoeff_zero, monomial_zero_right]

/-- For a fixed vector `x`, the vectors `q(T)x`, `q` with coefficients in `ℚ + iℚ`, approximate every
`p(T)x`. -/
theorem exists_ratPoly_near {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H)
    (p : ℂ[X]) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ →₀ ℚ × ℚ, ‖aeval T p x - aeval T (ratPoly a) x‖ < ε := by
  classical
  set n := p.natDegree + 1 with hn
  set B := ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hδ : 0 < ε / (B + 1) := by positivity
  choose c hc using fun k : ℕ => exists_ratCoeff_near (p.coeff k) hδ
  let a : ℕ →₀ ℚ × ℚ := Finsupp.onFinset (Finset.range n) (fun k => if k < n then c k else 0)
    (fun k hk => by
      rw [Finset.mem_range]
      by_contra h
      exact hk (if_neg h))
  have ha : ∀ k ∈ Finset.range n, a k = c k := fun k hk => by
    simp only [a, Finsupp.onFinset_apply, if_pos (Finset.mem_range.1 hk)]
  refine ⟨a, ?_⟩
  have e1 : aeval T (ratPoly a) = ∑ k ∈ Finset.range n, ratCoeff (c k) • T ^ k := by
    rw [ratPoly_eq_sum a n Finsupp.support_onFinset_subset, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ha k hk]
  rw [e1, Hyp.aeval_eq_sum_range T p n (by omega), ← sub_apply, ← Finset.sum_sub_distrib,
    sum_apply]
  have h2 : ∀ k ∈ Finset.range n,
      ‖(p.coeff k • T ^ k - ratCoeff (c k) • T ^ k) x‖ ≤ ε / (B + 1) * ‖(T ^ k) x‖ := by
    intro k _
    rw [← sub_smul, smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right (hc k).le (norm_nonneg _)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum h2)).trans_lt ?_
  rw [← Finset.mul_sum, ← hB, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

private theorem dnorm_nonneg' (p : ℂ[X]) : 0 ≤ dnorm p :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)

/-! ### Theorem A -/

/-- **Theorem A.** There is a bounded operator `T` on `ℓ²(ℕ, ℂ)` such that the orbit `{Tⁿ x : n ≥ 0}`
of every non-zero vector `x` is dense. -/
theorem theoremA :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ∀ x : lp (fun _ : ℕ => ℂ) 2, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x) := by
  classical
  -- a sequence in which every polynomial with coefficients in `ℚ + iℚ` occurs infinitely often
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ →₀ ℚ × ℚ)
  set qt : ℕ → ℂ[X] := fun n => ratPoly (e (Nat.unpair (n / 3)).1) with hqt
  set tgt : ℕ → ℕ → ℂ[X] := fun n d => if (qt n).natDegree < d then qt n else 0 with htgt
  set ϑ : ℕ → ℕ → ℝ := fun n d => dnorm (tgt n d) + 2 with hϑ
  obtain ⟨𝔗, hτ, h𝔗⟩ := exists_tower (fun _ => 1) (fun _ => one_pos) (fun _ => le_rfl)
    (fun _ => le_rfl) tgt ϑ
    (fun n d _ hd => by
      simp only [htgt]
      split_ifs with h
      · exact h
      · rw [natDegree_zero]; exact hd)
    (fun n d _ _ => by
      have := dnorm_nonneg' (tgt n d)
      simp only [hϑ]
      exact max_lt (by linarith) (by linarith))
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, -, -⟩ := 𝔗.limit_a ι hι
  refine ⟨T, fun x hx => ?_⟩
  -- every `q(T)x`, `q` with coefficients in `ℚ + iℚ`, is in the closure of the orbit
  have hstep : ∀ a : ℕ →₀ ℚ × ℚ,
      aeval T (ratPoly a) x ∈ closure (Set.range fun n : ℕ => (T ^ n) x) := by
    intro a
    obtain ⟨j, rfl⟩ := he a
    set q := ratPoly (e j) with hq
    set 𝔑 : Set ℕ := {n | n % 3 = 2 ∧ qt n = q ∧ q.natDegree < 𝔗.d n} with h𝔑
    have hdn : ∀ n, n < 𝔗.d n := by
      intro n
      induction n with
      | zero => exact 𝔗.d_pos 0
      | succ n ih => have := 𝔗.d_lt n; omega
    have hinf : 𝔑.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun M => ?_
      set i := max (M + 1) q.natDegree
      refine ⟨3 * Nat.pair j i + 2, ⟨by omega, ?_, ?_⟩, ?_⟩
      · simp only [hqt]
        rw [show (3 * Nat.pair j i + 2) / 3 = Nat.pair j i by omega, Nat.unpair_pair]
      · have h1 : i ≤ Nat.pair j i := Nat.right_le_pair j i
        have h2 := hdn (3 * Nat.pair j i + 2)
        have h3 : q.natDegree ≤ i := le_max_right _ _
        omega
      · have h1 : i ≤ Nat.pair j i := Nat.right_le_pair j i
        have h3 : M + 1 ≤ i := le_max_left _ _
        omega
    have hqn : ∀ n ∈ 𝔑, 𝔗.q n = q := by
      rintro n ⟨hn3, hn1, hn2⟩
      rw [(h𝔗 n hn3).1]
      simp only [htgt]
      rw [hn1, if_pos hn2]
    haveI : NeBot (atTop ⊓ 𝓟 𝔑) :=
      frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 hinf)
    have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have hη' : Tendsto (fun n => 𝔗.η' (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat 1).2
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).mono_left
          inf_le_left
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [hmem] with n hn
        rw [(h𝔗 n hn.1).2.1]; exact (𝔗.η_pos n).le
      · filter_upwards [hmem] with n hn
        rw [(h𝔗 n hn.1).2.1]; exact 𝔗.η_le n
    have hPi : ∃ R : ℝ, ∀ n ∈ 𝔑, 𝔗.Pi (n + 1) ≤ R := by
      refine ⟨max (‖aeval T q‖ + l1 q) (dnorm q + 2) + 1, fun n hn => ?_⟩
      rw [(h𝔗 n hn.1).2.2, hqn n hn]
      have h1 := hT.norm_aeval_level_le hι n q hn.2.2.le
      have h2 : 𝔗.ηTail n * l1 q ≤ l1 q :=
        mul_le_of_le_one_left (l1_nonneg q) (𝔗.ηTail_le_one n)
      have h3 : ϑ n (𝔗.d n) = dnorm q + 2 := by
        simp only [hϑ, htgt]
        rw [hn.2.1, if_pos hn.2.2]
      have h4 : 𝔗.η (n + 1) ≤ 1 :=
        (𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
      rw [h3]
      exact add_le_add (max_le_max (by linarith) le_rfl) h4
    have hlim := (hT.conv_limit hι q 𝔑 hinf (fun n hn => hn.1) hqn hη' hPi).1 x
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨𝔗.c n, rfl⟩)
  -- the vectors `p(T)x` are dense, and each is a limit of vectors `q(T)x` as above
  have hdense := (hT.universal_cyclicity hι).2.1 x hx
  have hsub : (Set.range fun p : ℂ[X] => aeval T p x) ⊆
      closure (Set.range fun n : ℕ => (T ^ n) x) := by
    rintro _ ⟨p, rfl⟩
    rw [← closure_closure, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha⟩ := exists_ratPoly_near T p x hε
    exact ⟨_, hstep a, by rw [dist_eq_norm]; exact ha⟩
  exact dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset
    (hdense.closure_eq ▸ closure_minimal hsub isClosed_closure))

end Subset
