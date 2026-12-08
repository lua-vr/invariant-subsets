/-
`subset.tex`: Theorem 1.2 (`thm:structure`), parts (i)–(iii), and its proof at the end of §7.

Encodings.
* `essSpectrum`, `lreSpectrum`, `Tower.SpecHyp`, and Proposition 6.1 (`Tower.IsLimitOp.spectrum_eq`,
  `.injective_denseRange`) are those of `Subset/Spectrum.lean`.
* `Subset.exists_tower_structure` : existence of a tower with all the requirements which §7 imposes
  ("choose a standard tower which satisfies the additional requirements of `prop:singular-envelope` and
  of `thm:char-exact`").
-/

import Subset.CalkinA
import Subset.Singular
import Subset.Characters

open Polynomial Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The operators `E_{n+1}` have finite rank, so a norm-convergent sum of them is compact. -/
theorem isCompactOperator_of_hasSum_Eop {K : H →L[ℂ] H} (hK : HasSum (fun n => 𝔗.Eop ι n) K) :
    IsCompactOperator K := by
  have hE : ∀ n, IsCompactOperator (𝔗.Eop ι n) := fun n => by
    haveI : LocallyCompactSpace (𝔗.K (n + 1)) := .of_finiteDimensional_of_complete ℂ _
    exact (isCompactOperator_of_locallyCompactSpace_dom
      ((𝔗.T (n + 1) - 𝔗.D n) ∘L adj (ι (n + 1)))).clm_comp (ι (n + 1)).toContinuousLinearMap
  have hS : ∀ N, IsCompactOperator (∑ n ∈ Finset.range N, 𝔗.Eop ι n : H →L[ℂ] H) := by
    intro N
    induction N with
    | zero => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
    | succ N ih =>
      rw [Finset.sum_range_succ]
      simpa using ih.add (hE N)
  exact isCompactOperator_of_tendsto hK.tendsto_sum_nat (Filter.Eventually.of_forall hS)

/-- The conclusions (i)–(iii) of Theorem 1.2 (`thm:structure`) for an operator `T`, a number `ε` and a
sequence `(b_j)_{j ≥ 1}`. -/
structure StructureI_III (T : H →L[ℂ] H) (ε : ℝ) (b : ℕ → ℝ) : Prop where
  /-- (i) the three spectra -/
  spectrum_eq : spectrum ℂ T = Metric.closedBall 0 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
      lreSpectrum T = Metric.closedBall 0 1
  /-- (i) `T − zI` and `T† − z̄I` are injective and have dense range -/
  inj : ∀ z : ℂ, Function.Injective (T - z • (1 : H →L[ℂ] H)) ∧
    DenseRange (T - z • (1 : H →L[ℂ] H)) ∧
    Function.Injective (adjoint T - conj z • (1 : H →L[ℂ] H)) ∧
    DenseRange (adjoint T - conj z • (1 : H →L[ℂ] H))
  /-- (ii) `T = B + K` -/
  decomp : ∃ B K : H →L[ℂ] H, T = B + K ∧ IsOrthSumNilpotent B ∧ ‖B‖ < 1 + ε ∧
    IsCompactOperator K ∧ ∀ j, 1 ≤ j → sNum j K ≤ b j
  /-- (ii) `T` is quasidiagonal -/
  quasidiagonal : IsQuasidiagonal T
  /-- (iii) `‖A‖_ess = ‖A‖` on `C*(T)` -/
  essNorm_eq : ∀ A ∈ Cstar T, essNorm A = ‖A‖
  /-- (iii) `C*(T)` acts irreducibly -/
  irreducible : ∀ M : Submodule ℂ H, IsClosed (M : Set H) →
    (∀ A ∈ Cstar T, ∀ x ∈ M, A x ∈ M) → M = ⊥ ∨ M = ⊤
  /-- (iii) `C*(T)` contains no non-zero compact operator -/
  no_compact : ∀ A ∈ Cstar T, IsCompactOperator A → A = 0
  /-- (iii) for every `m ≥ 1` a quotient isomorphic to the `m × m` matrices -/
  matrix_quot : ∀ m, 1 ≤ m →
    ∃ φ : Cstar T →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)),
      Function.Surjective φ
  /-- (iii) quotients in which `T` becomes the unilateral shift, respectively its adjoint -/
  shift_quot : ∀ (HU : Type) [NormedAddCommGroup HU] [InnerProductSpace ℂ HU] [CompleteSpace HU]
    (U : HU →L[ℂ] HU), IsUnilateralShift U →
    (∃ φ : Cstar T →⋆ₐ[ℂ] Cstar U, Function.Surjective φ ∧ φ (gen T) = gen U) ∧
    (∃ φ : Cstar T →⋆ₐ[ℂ] Cstar U, Function.Surjective φ ∧ φ (gen T) = star (gen U))
  /-- (iii) the characters are the homomorphisms sending `T` to a point of `{0} ∪ 𝕋` -/
  characters : (∀ χ : WeakDual.characterSpace ℂ (Cstar T), χ (gen T) = 0 ∨ ‖χ (gen T)‖ = 1) ∧
    (∀ z : ℂ, z = 0 ∨ ‖z‖ = 1 → ∃! χ : WeakDual.characterSpace ℂ (Cstar T), χ (gen T) = z)

/-- **Proof of Theorem 1.2(i)–(iii)** for the limit operator of a tower which satisfies the requirements
of §7: (i) is `prop:spectrum`; (ii) is `prop:trace-calkin`(a) with `prop:singular-envelope` and
`‖B‖ ≤ 1 + τ₀ + η̃₀ < 1 + ε`; (iii) is `prop:trace-calkin`(b), `prop:shiftquot` and `thm:char-exact`. -/
theorem IsLimitOp.structure_i_iii (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) {ε : ℝ}
    (hε : 𝔗.τ 0 + 𝔗.ηTail 0 < ε) {b : ℕ → ℝ} (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (hS : 𝔗.SpecHyp) (hF : 𝔗.HasF)
    (S : 𝔗.SingData b) (hC : 𝔗.CharReq) : StructureI_III T ε b := by
  obtain ⟨B, K, hBK, -, -, hnil, hB, hK, -, -, hq⟩ :=
    hT.trace_calkin_a hι S.ξ S.trace_le (S.summable hb)
  obtain ⟨c1, c2, -⟩ := hT.char_exact_chars hι hF hC hS
  refine
    { spectrum_eq := hT.spectrum_eq hι hS
      inj := hT.injective_denseRange hι
      decomp := ⟨B, K, hBK, hnil, ?_, isCompactOperator_of_hasSum_Eop hK,
        singular_envelope hb0 hb S K hK⟩
      quasidiagonal := hq
      essNorm_eq := hT.essNorm_eq hι
      irreducible := hT.irreducible hι
      no_compact := hT.no_compact hι
      matrix_quot := fun m hm => by
        obtain ⟨φ, h1, -⟩ := hT.shiftquot_a hι hF m hm
        exact ⟨φ, h1⟩
      shift_quot := fun HU _ _ _ U hU => by
        obtain ⟨h1, h2, -⟩ := hT.shiftquot_b hι hF U hU
        exact ⟨h1, h2⟩
      characters := ⟨c1, c2⟩ }
  have h1 : (⨆ n, ‖𝔗.T n‖) ≤ 1 + 𝔗.τ 0 + 𝔗.ηTail 0 := ciSup_le 𝔗.norm_T_le'
  have h2 := 𝔗.ηTail_nonneg 0
  exact lt_of_le_of_lt hB (max_lt (by linarith) (by linarith))

end Tower

/-- Existence of the tower used for Theorem 1.2(i)–(iii) (proof at the end of §7, with §6.a and
§8 `sec:parameter-order`): for `ε ∈ (0, 1]` and a non-increasing sequence `(b_j)_{j ≥ 1}` of positive
numbers there is a tower with `τ_n = ε/(3n+3)`, `η_{n+1} ≤ ε 2^{-n-3}`, the hypotheses of `prop:spectrum`,
the summands `F_k` of Proposition 3.1(a), and the requirements of `prop:singular-envelope` and of
`thm:char-exact`. (The remaining requirements of a standard tower concern other sections.) -/
theorem exists_tower_structure (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (b : ℕ → ℝ)
    (hb0 : ∀ j, 1 ≤ j → 0 < b j) (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ 𝔗 : Tower, (∀ n, 𝔗.τ n = ε / (3 * n + 3)) ∧ (∀ n, 𝔗.η (n + 1) ≤ ε * (1 / 2) ^ (n + 3)) ∧
      𝔗.SpecHyp ∧ 𝔗.HasF ∧ Nonempty (𝔗.SingData b) ∧ 𝔗.CharReq := by
  classical
  obtain ⟨qt, hqt⟩ := exists_richSeq
  obtain ⟨𝔗, hstd, -, -, ⟨a, ha1, ha2, ha3⟩, hZ, -, hG⟩ := exists_standard_tower_free ε hε0 hε1 qt
    { ηb := fun _ => 1
      ξb := fun n A => (1 / 2) ^ (n + 1) * b (max A 1)
      ηZ := fun _ _ _ _ _ _ _ => 1
      ξZ := fun j n K _ _ _ t =>
        if 0 < zetaOf j t then (1 / 2) ^ (n - j + 2) * zetaOf j t / Real.sqrt 2 else 1
      cdiv := fun _ => 1
      cmin := fun _ _ => 0
      ηb_pos := fun _ => one_pos
      ξb_pos := fun n A => mul_pos (by positivity) (hb0 _ (le_max_right _ _))
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos
      ξZ_pos := fun j n K _ _ _ t => by
        split_ifs with h
        · positivity
        · exact one_pos
      cdiv_pos := fun _ => one_pos }
  refine ⟨𝔗, hstd.τ_eq, hstd.η_le_ε, hstd.specHyp hqt,
    fun n hn k hk hkd => (hG n hn k hk hkd).exists_isometry, ⟨?_⟩, ?_⟩
  · refine
      { a := a
        ξ := fun n => match n with
          | 0 => 0
          | m + 1 => traceNorm (𝔗.T (m + 1) - 𝔗.D m)
        rank_le := ha1
        trace_le := fun n => le_rfl
        ξ_le := fun n => ?_ }
    have h1 : 1 ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) := by
      have h2 : a (0 + 1) ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) :=
        Finset.single_le_sum (f := fun i => a (i + 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.succ_pos n))
      have h3 := ha2 0 (by norm_num)
      have h4 := 𝔗.d_pos 0
      omega
    have : traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
        (1 / 2) ^ (n + 1) * b (max (∑ i ∈ Finset.range (n + 1), a (i + 1)) 1) := ha3 n
    rw [max_eq_left h1] at this
    exact this
  · intro j n hj hjn
    have hpos : 0 < zetaOf j (𝔗.T j) := 𝔗.zeta_pos j hj
    have h1 : ‖𝔗.T (n + 1) - 𝔗.D n‖ ≤ if 0 < zetaOf j (𝔗.T j) then
        (1 / 2) ^ (n - j + 2) * zetaOf j (𝔗.T j) / Real.sqrt 2 else 1 :=
      (norm_le_traceNorm_fd (𝔗.T (n + 1) - 𝔗.D n)).trans (hZ j n hjn)
    rw [if_pos hpos] at h1
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ h2] at h1
    rw [mul_comm]
    exact h1

/-- **Theorem 1.2(i)–(iii)** (`thm:structure`). Let `(b_j)_{j ≥ 1}` be a non-increasing sequence of
positive numbers and `ε > 0`. There is an operator `T` on `ℓ²(ℕ, ℂ)` with `‖T‖ < 1 + ε` and the
properties (i)–(iii). (That this is the operator of Theorem 1.1
is not part of this statement: `T` is the limit operator of a tower as in `exists_tower_structure`.) -/
theorem structure_i_iii (ε : ℝ) (hε : 0 < ε) (b : ℕ → ℝ) (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, ‖T‖ < 1 + ε ∧
      Tower.StructureI_III T ε b := by
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  obtain ⟨𝔗, hτ, hη, hS, hF, ⟨S⟩, hC⟩ := exists_tower_structure ε' hε'0 (min_le_right _ _) b hb0 hb
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, hT1, hT2⟩ := 𝔗.limit_a ι hι
  have hτ0 : 𝔗.τ 0 = ε' / 3 := by rw [hτ 0]; norm_num
  have htail : 𝔗.ηTail 0 ≤ ε' / 4 := by
    have hs : Summable fun j : ℕ => ε' * (1 / 2 : ℝ) ^ (j + 3) := by
      simp only [pow_add]
      exact ((summable_geometric_two.mul_right _).mul_left _)
    have h1 : 𝔗.ηTail 0 ≤ ∑' j : ℕ, ε' * (1 / 2 : ℝ) ^ (j + 3) := by
      refine (summable_tail 𝔗.η_nonneg' 𝔗.η_le 0).tsum_le_tsum (fun j => ?_) hs
      rw [show 0 + 1 + j = j + 1 by ring]; exact hη j
    have h2 : ∑' j : ℕ, ε' * (1 / 2 : ℝ) ^ (j + 3) = ε' / 4 := by
      simp only [pow_add]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]
      ring
    exact h1.trans_eq h2
  have hlt : 𝔗.τ 0 + 𝔗.ηTail 0 < ε' := by rw [hτ0]; linarith
  have hεε : ε' ≤ ε := min_le_left _ _
  have key := hT.structure_i_iii hι hlt hb0 hb hS hF S hC
  refine ⟨T, by linarith [hT1.trans hT2], { key with decomp := ?_ }⟩
  obtain ⟨B, K, h1, h2, h3, h4⟩ := key.decomp
  exact ⟨B, K, h1, h2, by linarith, h4⟩

end Subset
