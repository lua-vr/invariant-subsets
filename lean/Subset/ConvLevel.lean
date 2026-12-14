import Subset.LimitOp

/-!
# Powers at the conversion levels

Powers at the conversion levels (`overleaf/subset.tex`, §5.e): the steps of the proof of
Proposition 5.6 (`prop:conv-level`) which hold in every `Tower`. The proposition itself is
`SharpTower.conv_level` (`Subset/SharpLimit.lean`).

* `Tower.IsLimitOp.conv_level`: (5.7) `eq:conv-level` for $`E_n \iota_n`;
* `Tower.IsLimitOp.conv_level_norm`:
  $`\|T^{c_n}\| \le \max\{\Pi_{n+1}, 1 + \tau_{n+1}\} + \tilde{\eta}_{n+1}`, from (5.6) at level
  $`n + 1`;
* `Tower.IsLimitOp.norm_aeval_level_le` : $`\|q(T_n)\| \le \|q(T)\| + \tilde{\eta}_n |q|_1`, from
  (5.5) at level $`n`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj norm_sub_proj_le)

theorem adjoint_pow {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (k : ℕ) : adjoint (A ^ k) = adjoint A ^ k := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- Proposition 5.6 (`prop:conv-level`), (5.7) for $`E_n \iota_n`: for $`n \equiv 2 \bmod 3`,
$`\|(T^{c_n} - q_n(T)) \iota_n\| \le (1 + |q_n|_1) \tilde{\eta}_n`. -/
theorem IsLimitOp.conv_level (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) :
    ‖(T ^ 𝔗.c n - aeval T (𝔗.q n)) ∘L (ι n).toContinuousLinearMap‖
      ≤ (1 + l1 (𝔗.q n)) * 𝔗.ηTail n := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by have := l1_nonneg (𝔗.q n); linarith) (𝔗.ηTail_nonneg n)) fun u => ?_
  change ‖(T ^ 𝔗.c n) (ι n u) - aeval T (𝔗.q n) (ι n u)‖ ≤ _
  have h1 := hT.transfer_apply hι (n + 1) (X ^ 𝔗.c n)
    (by rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le) (𝔗.V n u)
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, hι.comp, LinearIsometry.norm_map] at h1
  have h2 : ‖ι (n + 1) ((𝔗.T (n + 1) ^ 𝔗.c n) (𝔗.V n u)) - ι n (aeval (𝔗.T n) (𝔗.q n) u)‖ ≤
      𝔗.η (n + 1) * ‖u‖ := by
    rw [← hι.comp n, ← map_sub, LinearIsometry.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le _ (𝔗.conv n hn) u
  have h3 := hT.transfer_apply hι n (𝔗.q n) (𝔗.q_deg n hn).le u
  have t1 := norm_sub_le_norm_sub_add_norm_sub ((T ^ 𝔗.c n) (ι n u))
    (ι (n + 1) ((𝔗.T (n + 1) ^ 𝔗.c n) (𝔗.V n u))) (aeval T (𝔗.q n) (ι n u))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (ι (n + 1) ((𝔗.T (n + 1) ^ 𝔗.c n) (𝔗.V n u)))
    (ι n (aeval (𝔗.T n) (𝔗.q n) u)) (aeval T (𝔗.q n) (ι n u))
  rw [norm_sub_rev (ι n (aeval (𝔗.T n) (𝔗.q n) u))] at t2
  have h5 := 𝔗.ηTail_eq n
  have : (1 + l1 (𝔗.q n)) * 𝔗.ηTail n * ‖u‖ =
      𝔗.ηTail (n + 1) * ‖u‖ + 𝔗.η (n + 1) * ‖u‖ + 𝔗.ηTail n * l1 (𝔗.q n) * ‖u‖ := by
    rw [h5]; ring
  linarith

/-- The first step of the proof of (5.8) `eq:taper-limitnorm`: for $`n \equiv 2 \bmod 3`,
$`\|T^{c_n}\| \le \max\{\Pi_{n+1}, 1 + \tau_{n+1}\} + \tilde{\eta}_{n+1}`, by (5.6) at level
$`n + 1` and (T6). -/
theorem IsLimitOp.conv_level_norm (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) :
    ‖T ^ 𝔗.c n‖ ≤ max (𝔗.Pi (n + 1)) (1 + 𝔗.τ (n + 1)) + 𝔗.ηTail (n + 1) := by
  have h := hT.transfer_norm hι (n + 1) (X ^ 𝔗.c n)
    (by rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le)
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, mul_one] at h
  exact h.trans (add_le_add_left (max_le_max (𝔗.conv_norm n hn) le_rfl) _)

/-- $`\|q(T_n)\| \le \|q(T)\| + \tilde{\eta}_n |q|_1` for $`\deg q \le d_n`. -/
theorem IsLimitOp.norm_aeval_level_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T n) p‖ ≤ ‖aeval T p‖ + 𝔗.ηTail n * l1 p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (mul_nonneg (𝔗.ηTail_nonneg n) (l1_nonneg p))) fun u => ?_
  have h1 := hT.transfer_apply hι n p hp u
  have h2 := (aeval T p).le_opNorm (ι n u)
  have h3 := norm_sub_norm_le (ι n (aeval (𝔗.T n) p u)) (aeval T p (ι n u))
  rw [norm_sub_rev] at h3
  rw [LinearIsometry.norm_map] at h2 h3
  rw [add_mul]
  linarith

end Tower

end Subset
