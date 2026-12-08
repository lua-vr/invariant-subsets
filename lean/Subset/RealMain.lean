/-
`subset.tex`, Theorem 1.3(i)–(iv) (`thm:real`, line 299): the assembly (proof at the end of §9.b).
(i) is `RealStdTower.thm_real_i`, (ii) is `hypercyclic_pm` with Proposition 9.2, (iii) is
`RealStdTower.thm_real_iii`, (iv) is `RealStdTower.noInvSubspace` with Proposition 9.2.
-/

import Subset.RealThm
import Subset.RealOneTower
import Subset.RealTowerExists

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

/-- **Theorem 1.3(i)–(iv)** (`thm:real`), from a real standard tower with return levels: `R₀ = R|_{H₀}`
for the limit operator `R` has the properties (i)–(iv). -/
theorem thmReal_of {ε : ℝ} (𝔯 : RealStdTower (min ε 1)) (Rt : 𝔯.𝔗.Returns) :
    ThmRealOp ε 𝔯.R₀ := by
  unfold ThmRealOp
  have hR0 : ∀ u, 𝔯.R (ofRealL u) = ofRealL (𝔯.R₀ u) := fun u => (ofRealL_realPart _ 𝔯.R_star u).symm
  have hiii := 𝔯.thm_real_iii Rt
  refine ⟨𝔯.one_lt_norm_R₀, 𝔯.norm_R₀_lt.trans_le (by linarith [min_le_left ε 1]),
    𝔯.thm_real_i, ?_, hiii.1, hiii.2, 𝔯.R, hR0, 𝔯.noInvSubspace.1, ?_⟩
  · intro k hk x hx s hs
    refine ⟨hypercyclic_pm _ 𝔯.R_star
      (fun x hx hxs k hk => 𝔯.orbit_H0 _ (Or.inl rfl) x hx hxs k hk) k hk x hx s hs, ?_⟩
    rw [RealStdTower.R₀, adjoint_realPart]
    exact hypercyclic_pm _ 𝔯.Radj_star
      (fun x hx hxs k hk => 𝔯.orbit_H0 _ (Or.inr rfl) x hx hxs k hk) k hk x hx s hs
  · intro x hx B hB k hk
    obtain ⟨h1, h2, -⟩ := 𝔯.real_orbits B hB x hx k hk
    exact ⟨h1, h2⟩

/-- **Theorem 1.3(i)–(iv)** (`thm:real`). -/
theorem thmReal (ε : ℝ) (hε : 0 < ε) : ThmReal ε := by
  obtain ⟨𝔯, ⟨Rt⟩⟩ := exists_realStdTower_returns (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  exact ⟨𝔯.R₀, thmReal_of 𝔯 Rt⟩

end Subset
