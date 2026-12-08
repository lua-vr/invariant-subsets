/-
§9 of `subset.tex` (`sec:real`): real standard towers exist ("by the same argument", §9.a).

* `exists_richRat`                 : a sequence of rational polynomials in which every polynomial occurs
  infinitely often at levels `n ≡ 2 mod 9`;
* `exists_realStdTower_returns`    : a real standard tower (`RealStdTower`) with return levels, from
  `exists_real_standard_returns_tower` and the real embedding `exists_embed_real`;
* `exists_realStdTower`            : a real standard tower.
-/

import Subset.RealTower
import Subset.RealEmbed
import Subset.RealTransfer

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Subset

/-- A sequence of polynomials with rational coefficients in which every such polynomial occurs at
infinitely many levels `n ≡ 2 mod 9`. -/
theorem exists_richRat : ∃ qt : ℕ → ℚ[X], ∀ q : ℚ[X], ∀ M : ℕ, ∃ n, M ≤ n ∧ n % 9 = 2 ∧ qt n = q := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ[X]
  refine ⟨fun n => e (Nat.unpair (n / 9)).1, fun q M => ?_⟩
  obtain ⟨j, rfl⟩ := he q
  refine ⟨9 * Nat.pair j M + 2, ?_, by omega, ?_⟩
  · have := Nat.right_le_pair j M
    omega
  · simp only
    rw [show (9 * Nat.pair j M + 2) / 9 = Nat.pair j M by omega, Nat.unpair_pair]

/-- The trivial free choices. -/
def Construction.trivialFree : Construction.Free :=
  { ηb := fun _ => 1, ξb := fun _ _ => 1, ηZ := fun _ _ _ _ _ _ _ => 1
    ξZ := fun _ _ _ _ _ _ _ => 1, cdiv := fun _ => 1, cmin := fun _ _ => 0
    ηb_pos := fun _ => one_pos, ξb_pos := fun _ _ => one_pos
    ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
    cdiv_pos := fun _ => one_pos }

/-- A real tower (`Tower.IsRealStd`), standard for the rational targets `qt`, gives a
`RealStdTower` (real embedding into `ℓ²(ℕ, ℂ)` and limit operator). -/
theorem RealStdTower.of_isRealStd {ε : ℝ} (𝔗 : Tower) (hR : 𝔗.IsRealStd) (qt : ℕ → ℚ[X])
    (hqt : ∀ q : ℚ[X], ∀ M : ℕ, ∃ n, M ≤ n ∧ n % 9 = 2 ∧ qt n = q)
    (hstd : 𝔗.IsStandard ε (fun n => ratC (qt n))) :
    ∃ 𝔯 : RealStdTower ε, 𝔯.𝔗 = 𝔗 := by
  obtain ⟨hT, he, hV⟩ := hR
  obtain ⟨ι, hι, hισ⟩ := exists_embed_real 𝔗.K 𝔗.V 𝔗.d_lt (fun n => stdConj (𝔗.K n))
    (fun n => isConj_stdConj _) hV
  obtain ⟨R, hRl, -⟩ := 𝔗.limit_a ι hι
  exact ⟨{ 𝔗 := 𝔗, qt := qt, rich := hqt, std := hstd, σ := fun n => stdConj (𝔗.K n)
           σ_invol := fun n => (isConj_stdConj _).invol
           σ_inner := fun n => (isConj_stdConj _).inner_map
           σ_T := hT, σ_e := he, σ_V := hV, ι := ι, hι := hι, ι_σ := hισ, R := R, hR := hRl }, rfl⟩

theorem ratC_coeff_real (q : ℚ[X]) (k : ℕ) : conj ((ratC q).coeff k) = (ratC q).coeff k := by
  simp [ratC, coeff_map]

/-- **Real standard towers with return levels exist** (§9.a with §8.a, §8.e). -/
theorem exists_realStdTower_returns (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ 𝔯 : RealStdTower ε, Nonempty 𝔯.𝔗.Returns := by
  obtain ⟨qt, hqt⟩ := exists_richRat
  obtain ⟨𝔗, hR, hstd, hRet, -⟩ := exists_real_standard_returns_tower ε hε hε1
    (fun n => ratC (qt n)) (fun n k => ratC_coeff_real (qt n) k) Construction.trivialFree
  obtain ⟨𝔯, rfl⟩ := RealStdTower.of_isRealStd 𝔗 hR qt hqt hstd
  exact ⟨𝔯, hRet⟩

/-- **Real standard towers exist** (§9.a). -/
theorem exists_realStdTower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : Nonempty (RealStdTower ε) :=
  let ⟨𝔯, _⟩ := exists_realStdTower_returns ε hε hε1
  ⟨𝔯⟩

end Subset
