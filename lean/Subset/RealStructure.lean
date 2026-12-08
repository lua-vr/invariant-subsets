/-
§9 of `subset.tex` (`sec:real`): Proposition 9.1(c) (`prop:real-transfer`) and Theorem 1.3(v)
(`thm:real`).

* `RealStdTower.real_structure_i_iii` : Proposition 9.1(c), Theorem 1.2(i)–(iii) for `R` (given the
  requirements of §7, as in the complex `IsLimitOp.structure_i_iii`);
* `RealStdTower.real_thm_v`         : Theorem 1.3(v) for the complexification `R`;
* `ThmRealV`, `thmRealV_of`, `thmRealV` : Theorem 1.3 with part (v).
-/

import Subset.RealMain
import Subset.Structure

open Polynomial Module Filter Topology MeasureTheory
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- `τ₀ + η̃₀ < ε` for a standard tower (`τ₀ = ε/3`, `η̃₀ ≤ ε/4`). -/
theorem τ_add_ηTail_lt : 𝔯.𝔗.τ 0 + 𝔯.𝔗.ηTail 0 < ε := by
  have hε := 𝔯.std.ε_pos
  have hτ0 : 𝔯.𝔗.τ 0 = ε / 3 := by rw [𝔯.std.τ_eq 0]; norm_num
  have hs : Summable fun j : ℕ => ε * (1 / 2 : ℝ) ^ (j + 3) := by
    simp only [pow_add]
    exact ((summable_geometric_two.mul_right _).mul_left _)
  have h1 : 𝔯.𝔗.ηTail 0 ≤ ∑' j : ℕ, ε * (1 / 2 : ℝ) ^ (j + 3) := by
    refine (summable_tail 𝔯.𝔗.η_nonneg' 𝔯.𝔗.η_le 0).tsum_le_tsum (fun j => ?_) hs
    rw [show 0 + 1 + j = j + 1 by ring]; exact 𝔯.std.η_le_ε j
  have h2 : ∑' j : ℕ, ε * (1 / 2 : ℝ) ^ (j + 3) = ε / 4 := by
    simp only [pow_add]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]
    ring
  rw [hτ0]
  linarith

/-- **Proposition 9.1(c)** (`prop:real-transfer`): the limit operator `R` of a real standard tower which
satisfies the requirements of §7 (the summands `F_k`, the data of `prop:singular-envelope` for `(b_j)`
and the requirement of `thm:char-exact`) has the properties (i)–(iii) of Theorem 1.2, with the same
proofs. -/
theorem real_structure_i_iii {b : ℕ → ℝ} (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (hF : 𝔯.𝔗.HasF) (S : 𝔯.𝔗.SingData b)
    (hC : 𝔯.𝔗.CharReq) : Tower.StructureI_III 𝔯.R ε b :=
  𝔯.hR.structure_i_iii 𝔯.hι 𝔯.τ_add_ηTail_lt hb0 hb 𝔯.specHyp hF S hC

/-- **Theorem 1.3(v)** (`thm:real`) for a real standard tower with return levels and the requirements
of §7: the complexification `R` of `R₀` has the properties (i)–(v) of Theorem 1.2. -/
theorem real_thm_v {b : ℕ → ℝ} (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (Rt : 𝔯.𝔗.Returns) (hF : 𝔯.𝔗.HasF)
    (S : 𝔯.𝔗.SingData b) (hC : 𝔯.𝔗.CharReq) :
    Tower.StructureI_III 𝔯.R ε b ∧
    -- 1.2(iv)
    (∀ B : L2C →L[ℂ] L2C, B = 𝔯.R ∨ B = adjoint 𝔯.R →
      (∀ (v : L2C) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
        Tendsto (supVisits B Ω) atTop (𝓝 0) ∧ ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
      ∀ (_ : MeasurableSpace L2C) (_ : BorelSpace L2C) (μ : Measure L2C), IsProbabilityMeasure μ →
        (Measure.map B μ = μ ↔ μ = Measure.dirac 0)) ∧
    -- 1.2(v)
    ∃ (𝒟 : Submodule ℂ L2C) (E F : Set ℕ), Dense (𝒟 : Set L2C) ∧ Disjoint E F ∧
      upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
        Tendsto (fun j => ‖(𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
        Tendsto (fun j => ‖(adjoint 𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
        Tendsto (fun j => ‖(𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
        Tendsto (fun j => ‖(adjoint 𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0) := by
  refine ⟨𝔯.real_structure_i_iii hb0 hb hF S hC, fun B hB => ⟨fun v r hr Ω hΩ => ?_,
    fun ms bs μ hμ => (𝔯.real_structure_iv B hB).2 μ hμ⟩, 𝔯.real_structure_v Rt⟩
  letI : MeasurableSpace L2C := borel _
  haveI : BorelSpace L2C := ⟨rfl⟩
  exact (𝔯.real_structure_iv B hB).1 v r hr Ω hΩ

end RealStdTower

/-- **Theorem 1.3** (`thm:real`) including part (v), for `ε > 0` and a non-increasing sequence
`(b_j)_{j ≥ 1}` of positive numbers: there is `R₀` with the properties (i)–(iv) (`ThmRealOp`) whose
complexification `R` has, in addition, the properties (i)–(v) of Theorem 1.2. -/
def ThmRealV (ε : ℝ) (b : ℕ → ℝ) : Prop :=
  ∃ R₀ : L2R →L[ℝ] L2R, ThmRealOp ε R₀ ∧ ∃ R : L2C →L[ℂ] L2C, (∀ u, R (ofRealL u) = ofRealL (R₀ u)) ∧
    Tower.StructureI_III R ε b ∧
    (∀ B : L2C →L[ℂ] L2C, B = R ∨ B = adjoint R →
      (∀ (v : L2C) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
        Tendsto (supVisits B Ω) atTop (𝓝 0) ∧ ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
      ∀ (_ : MeasurableSpace L2C) (_ : BorelSpace L2C) (μ : Measure L2C), IsProbabilityMeasure μ →
        (Measure.map B μ = μ ↔ μ = Measure.dirac 0)) ∧
    ∃ (𝒟 : Submodule ℂ L2C) (E F : Set ℕ), Dense (𝒟 : Set L2C) ∧ Disjoint E F ∧
      upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
        Tendsto (fun j => ‖(R ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
        Tendsto (fun j => ‖(adjoint R ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
        Tendsto (fun j => ‖(R ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
        Tendsto (fun j => ‖(adjoint R ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0)

/-- Theorem 1.3 with part (v), from a real standard tower (for `min ε 1`) with return levels and the
requirements of §7, given (i)–(iv) for its `R₀` (`thmReal_of 𝔯 Rt`, `Subset/RealMain.lean`).
Uses `‖B‖ < 1 + min ε 1 ≤ 1 + ε` in 1.2(ii). -/
theorem thmRealV_of {ε : ℝ} {b : ℕ → ℝ} (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) (𝔯 : RealStdTower (min ε 1)) (Rt : 𝔯.𝔗.Returns)
    (hF : 𝔯.𝔗.HasF) (S : 𝔯.𝔗.SingData b) (hC : 𝔯.𝔗.CharReq) (hop : ThmRealOp ε 𝔯.R₀) :
    ThmRealV ε b := by
  obtain ⟨key, hiv, hv⟩ := 𝔯.real_thm_v hb0 hb Rt hF S hC
  refine ⟨𝔯.R₀, hop, 𝔯.R, fun u => (ofRealL_realPart _ 𝔯.R_star u).symm,
    { key with decomp := ?_ }, hiv, hv⟩
  obtain ⟨B, K, h1, h2, h3, h4⟩ := key.decomp
  exact ⟨B, K, h1, h2, by linarith [min_le_left ε 1], h4⟩

/-- The real standard tower of Theorem 1.3(v) (§8.e for real towers, with the requirements of §7):
the real version of `exists_tower_structure`, with return levels. -/
theorem exists_realStdTower_structure (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (b : ℕ → ℝ)
    (hb0 : ∀ j, 1 ≤ j → 0 < b j) (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ 𝔯 : RealStdTower ε, Nonempty 𝔯.𝔗.Returns ∧ 𝔯.𝔗.HasF ∧ Nonempty (𝔯.𝔗.SingData b) ∧
      𝔯.𝔗.CharReq := by
  classical
  obtain ⟨qt, hqt⟩ := exists_richRat
  obtain ⟨𝔗, hR, hstd, hRet, -, -, ⟨a, ha1, ha2, ha3⟩, hZ, -, hG⟩ :=
    exists_real_standard_returns_tower ε hε hε1 (fun n => ratC (qt n))
      (fun n k => ratC_coeff_real (qt n) k)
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
  obtain ⟨𝔯, rfl⟩ := RealStdTower.of_isRealStd 𝔗 hR qt hqt hstd
  refine ⟨𝔯, hRet, fun n hn k hk hkd => (hG n hn k hk hkd).exists_isometry, ⟨?_⟩, ?_⟩
  · refine
      { a := a
        ξ := fun n => match n with
          | 0 => 0
          | m + 1 => traceNorm (𝔯.𝔗.T (m + 1) - 𝔯.𝔗.D m)
        rank_le := ha1
        trace_le := fun n => le_rfl
        ξ_le := fun n => ?_ }
    have h1 : 1 ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) := by
      have h2 : a (0 + 1) ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) :=
        Finset.single_le_sum (f := fun i => a (i + 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.succ_pos n))
      have h3 := ha2 0 (by norm_num)
      have h4 := 𝔯.𝔗.d_pos 0
      omega
    have : traceNorm (𝔯.𝔗.T (n + 1) - 𝔯.𝔗.D n) ≤
        (1 / 2) ^ (n + 1) * b (max (∑ i ∈ Finset.range (n + 1), a (i + 1)) 1) := ha3 n
    rw [max_eq_left h1] at this
    exact this
  · intro j n hj hjn
    have hpos : 0 < zetaOf j (𝔯.𝔗.T j) := 𝔯.𝔗.zeta_pos j hj
    have h1 : ‖𝔯.𝔗.T (n + 1) - 𝔯.𝔗.D n‖ ≤ if 0 < zetaOf j (𝔯.𝔗.T j) then
        (1 / 2) ^ (n - j + 2) * zetaOf j (𝔯.𝔗.T j) / Real.sqrt 2 else 1 :=
      (norm_le_traceNorm_fd (𝔯.𝔗.T (n + 1) - 𝔯.𝔗.D n)).trans (hZ j n hjn)
    rw [if_pos hpos] at h1
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ h2] at h1
    rw [mul_comm]
    exact h1

/-- **Theorem 1.3** (`thm:real`), including part (v). -/
theorem thmRealV (ε : ℝ) (hε : 0 < ε) (b : ℕ → ℝ) (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) : ThmRealV ε b := by
  obtain ⟨𝔯, ⟨Rt⟩, hF, ⟨S⟩, hC⟩ :=
    exists_realStdTower_structure (min ε 1) (lt_min hε one_pos) (min_le_right _ _) b hb0 hb
  exact thmRealV_of hb0 hb 𝔯 Rt hF S hC (thmReal_of 𝔯 Rt)

end Subset
