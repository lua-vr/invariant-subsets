/-
The standard tower of `subset.tex`, §6.a (`sec:standard`): `Tower.IsStandard`, `IsRichSeq`,
`exists_standard_tower`, and `exists_standard_tower_free` (a standard tower with the further free
choices of §5.b used in §7–§8; the recursion is in `Subset/TowerFree.lean`).
-/

import Subset.TowerFree

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-! ### The standard tower -/

/-- A *standard tower* (§6.a, `sec:standard`) for `ε ∈ (0, 1]` and a fixed sequence `qt` of polynomials:
* `τ_n = ε/(3n+3)` and `η_{n+1} ≤ ε 2^{-n-3}`;
* if `n ≡ 2 mod 9`, `q_n = qt n` (and `q_n = 0` as long as `deg (qt n) ≥ d_n`); if `n ≡ 5, 8 mod 9`,
  `q_n = 1`; in both cases `ϑ_n = max{1, ‖q_n‖_𝔻} + 1/(n+1)` (which is `1 + 1/(n+1)` at the return
  levels, `dnorm_one`), and (T6) holds with `η'_{n+1} = η_{n+1}`, `Π_{n+1} = max{‖q_n(T_n)‖, ϑ_n} + η_{n+1}`;
* at every conversion level `n! ∣ c_n` and `c_n − d_n ≥ n`;
* `‖T_{n+1} − D_n‖₁ ≤ ξ_{n+1}` with `Σ ξ_n < ∞`.
In addition (see the file header) the gap shift of `D_n` at the conversion levels is recorded.
The requirement that every polynomial with coefficients in `ℚ + iℚ` occurs infinitely often in `qt`
along `n ≡ 2 mod 9` is the separate hypothesis `IsRichSeq qt`. The specification of `(γ, c_n)` at the
return levels (§8) is not part of this definition. -/
structure Tower.IsStandard (𝔗 : Tower) (ε : ℝ) (qt : ℕ → ℂ[X]) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  τ_eq : ∀ n : ℕ, 𝔗.τ n = ε / (3 * n + 3)
  η_le_ε : ∀ n, 𝔗.η (n + 1) ≤ ε * (1 / 2) ^ (n + 3)
  q_two : ∀ n, n % 9 = 2 → 𝔗.q n = if (qt n).natDegree < 𝔗.d n then qt n else 0
  q_ret : ∀ n, n % 9 = 5 ∨ n % 9 = 8 → 𝔗.q n = 1
  η'_eq : ∀ n, n % 3 = 2 → 𝔗.η' (n + 1) = 𝔗.η (n + 1)
  Pi_eq : ∀ n : ℕ, n % 3 = 2 → 𝔗.Pi (n + 1) =
    max ‖aeval (𝔗.T n) (𝔗.q n)‖ (max 1 (dnorm (𝔗.q n)) + 1 / ((n : ℝ) + 1)) + 𝔗.η (n + 1)
  fac_dvd : ∀ n, n % 3 = 2 → n.factorial ∣ 𝔗.c n
  gap_ge : ∀ n, n % 3 = 2 → 𝔗.d n + n ≤ 𝔗.c n
  gapShift : ∀ n, n % 3 = 2 → 𝔗.HasGapShift n
  trace : ∃ ξ : ℕ → ℝ, Summable ξ ∧ ∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ ξ (n + 1)

/-- Every polynomial with coefficients in `ℚ + iℚ` occurs infinitely often in the sequence `qt`, at
indices `n ≡ 2 mod 9`. -/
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

/-- Standard towers exist (§6.a), together with the further free choices `F` of §5.b used in §7–§8
(see `exists_tower_free'` for their meaning): the bounds `F.ηb`, `F.ηZ` for `η_{n+1}`, the rank bounds
`a_{n+1}` and the bounds `F.ξb`, `F.ξZ` for `‖T_{n+1} − D_n‖₁`, the divisors `F.cdiv n` and lower bounds
`F.cmin n d_n` of `c_n`, and the summands `F_k` (`1 ≤ k < d_n`) of `D_n` at the separation levels. -/
theorem exists_standard_tower_free (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (qt : ℕ → ℂ[X])
    (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.IsStandard ε qt ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) := by
  classical
  set τ : ℕ → ℝ := fun n => ε / (3 * n + 3) with hτ
  set tgt : ℕ → ℕ → ℂ[X] := fun n d =>
    if n % 9 = 2 then (if (qt n).natDegree < d then qt n else 0) else 1 with htgt
  set ϑ : ℕ → ℕ → ℝ := fun n d => max 1 (dnorm (tgt n d)) + 1 / ((n : ℝ) + 1) with hϑ
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
    simp only [hτ]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hτa : ∀ n, τ (n + 1) ≤ τ n := fun n => by
    simp only [hτ]
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    push_cast
    linarith
  obtain ⟨𝔗, h1, h2, h3, h3Z, ⟨a, ha1, ha2, h4⟩, h4Z, h5, h6⟩ :=
    exists_tower_free' τ hτ0 hτ1 hτa tgt ϑ
    (fun n d _ hd => by
      simp only [htgt]
      split_ifs with h h'
      · exact h'
      · rw [natDegree_zero]; exact hd
      · rw [natDegree_one]; exact hd)
    (fun n d _ _ => by
      simp only [hϑ]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    { ηb := fun n => min (ε * (1 / 2) ^ (n + 3)) (F.ηb n)
      ξb := fun n A => min ((1 / 2) ^ n) (F.ξb n A)
      ηZ := F.ηZ, ξZ := F.ξZ
      cdiv := fun n => n.factorial * F.cdiv n
      cmin := fun n d => max (d + n) (F.cmin n d)
      ηb_pos := fun n => lt_min (by positivity) (F.ηb_pos n)
      ξb_pos := fun n A => lt_min (by positivity) (F.ξb_pos n A)
      ηZ_pos := F.ηZ_pos, ξZ_pos := F.ξZ_pos
      cdiv_pos := fun n => Nat.mul_pos (Nat.factorial_pos n) (F.cdiv_pos n) }
  refine ⟨𝔗, ⟨hε, hε1, fun n => by rw [h1], fun n => (h3 n).trans (min_le_left _ _),
    fun n hn => ?_, fun n hn => ?_,
    fun n hn => (h2 n hn).2.1, fun n hn => ?_, fun n hn => (Nat.dvd_mul_right _ _).trans (h5 n hn).1,
    fun n hn => (le_max_left _ _).trans (h5 n hn).2.1, fun n hn => (h5 n hn).2.2, ?_⟩,
    fun n => (h3 n).trans (min_le_right _ _), h3Z,
    ⟨a, ha1, ha2, fun n => (h4 n).trans (min_le_right _ _)⟩, h4Z,
    fun n hn => ⟨(Nat.dvd_mul_left _ _).trans (h5 n hn).1,
      (le_max_right _ _).trans (h5 n hn).2.1⟩, h6⟩
  · rw [(h2 n (by omega)).1]
    simp only [htgt, if_pos hn]
  · rw [(h2 n (by omega)).1]
    simp only [htgt]
    rw [if_neg (by omega)]
  · rw [(h2 n hn).2.2, (h2 n hn).1]
  · refine ⟨fun n => (1 / 2) ^ (n - 1), ?_, fun n => ?_⟩
    · refine (summable_nat_add_iff 1).1 ?_
      simpa using summable_geometric_two
    · simpa using (h4 n).trans (min_le_left _ _)

/-- Standard towers exist (§6.a), for every `ε ∈ (0, 1]` and every sequence `qt`. -/
theorem exists_standard_tower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (qt : ℕ → ℂ[X]) :
    ∃ 𝔗 : Tower, 𝔗.IsStandard ε qt := by
  obtain ⟨𝔗, h, -⟩ := exists_standard_tower_free ε hε hε1 qt
    { ηb := fun _ => 1, ξb := fun _ _ => 1, ηZ := fun _ _ _ _ _ _ _ => 1
      ξZ := fun _ _ _ _ _ _ _ => 1, cdiv := fun _ => 1, cmin := fun _ _ => 0
      ηb_pos := fun _ => one_pos, ξb_pos := fun _ _ => one_pos
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
      cdiv_pos := fun _ => one_pos }
  exact ⟨𝔗, h⟩

end Subset
