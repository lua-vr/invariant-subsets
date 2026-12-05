/-
From a generalized tower to an operator on `ℓ²` all of whose non-zero vectors are hypercyclic.

Adaptation of `Minimal/Tower.lean` (Fibers, Splitting: `Hyp/GFibers.lean`) and `Minimal/Limit.lean` (embedding in
`ℓ²`, the limit operator: `Hyp/GLimitOp.lean`; the Limit step: here) to `Hyp.GTower`, followed by the conversion
argument and `Hyp.dense_orbit_of`.

`H` is any complete inner product space with compatible isometries `J n : K n → H` of dense union, and `T` a limit
operator (`𝔗.IsLimit J T`).  Main statements:
* `GTower.limit_step`: if `⟪ζ, q(T) ξ⟫ = 0` for all `q` (`ξ, ζ` unit vectors within `1/8` of `K_b`, `b % 3 = 0`), then
  `µ_{b+1}/4 ≤ 3 δ_N + 2^{-N}` for all `N = b + 1 + k`, where `δ_N = ‖ξ − P_N ξ‖ + ‖ζ − P_N ζ‖`;
* `GTower.cyclic`: for all non-zero `x, y` there is a polynomial `p` with `⟪y, p(T) x⟫ ≠ 0`;
* `GTower.conv_norm_le`, `GTower.conv_step`: at a conversion level `m` (`m % 3 = 2`), with `N = N_m`,
  `‖T^{c_m}‖ ≤ ‖N(T_m)‖ + 3` and `‖T^{c_m} (J m v) − N(T) (J m v)‖ ≤ (1 + ‖N‖_{ℓ¹}) 2^{-m} ‖v‖`;
* `GTower.conversion`: `(X q)(T) x ∈ closure (orbit T x)` for every polynomial `q`;
* `GTower.dense_orbit`: every non-zero vector of `H` has a dense orbit under `T`;
* `GTower.exists_hypercyclic`: the main theorem (`H = ℓ²`, with `IspMinimal.exists_embed`).
-/

import Hyp.GTower
import Hyp.Criterion
import Hyp.GFibers
import Hyp.GLimitOp
import Minimal.Limit
import Minimal.Main

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg ℓ2 IsEmbed adj adj_J inner_adj norm_adj_le proj inner_sub_proj
  norm_sub_proj_le norm_proj_eq norm_proj_le)

namespace GTower

variable (𝔗 : GTower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The Limit step and cyclicity -/

omit [CompleteSpace H] in
theorem J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    J (n + k) (𝔗.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

/-- `P_N a = a` for `a ∈ K_n ⊂ K_N`: `J_N* (J_n a) = a` seen in `K_N`. -/
theorem adj_J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    adj (J (n + k)) (J n v) = 𝔗.up n k v := by
  rw [← 𝔗.J_up J hJ n k v, adj_J]

/-- *Limit step.* Let $`T` be a limit operator, $`\xi, \zeta` unit vectors with
$`\langle \zeta, q(T)\xi\rangle = 0` for every polynomial $`q`, and $`b \equiv 0 \pmod 3` with
$`\|\xi - P_b\xi\|, \|\zeta - P_b\zeta\| \le \tfrac18`, where $`P_n = J_nJ_n^*`. Then for every
$`k`, with $`N = b + 1 + k`,
$$`\mu_{b+1}/4 \le 3\bigl(\|\xi - P_N\xi\| + \|\zeta - P_N\zeta\|\bigr) + 2^{-N}.`

The proof applies {name}`fibers` and {name}`splitting` to $`v = J_N^*\xi`, $`w = J_N^*\zeta`, which
gives $`A' = q(T_N) \in \mathcal C_N` with $`\operatorname{Re}\langle w, A'v\rangle \ge \mu_{b+1}/4`
by (T6), and compares $`\langle w, A'v\rangle` with $`\langle\zeta, q(T)\xi\rangle = 0` using
{name}`IsLimit.cls_norm` and {name}`IsLimit.cls_inter`. -/
@[blueprint]
theorem limit_step (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ = 0) (b : ℕ) (hb3 : b % 3 = 0)
    (hb1 : ‖ξ - proj (J b) ξ‖ ≤ 1 / 8) (hb2 : ‖ζ - proj (J b) ζ‖ ≤ 1 / 8) (k : ℕ) :
    𝔗.μ (b + 1) / 4 ≤
      3 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖) + (1 / 2) ^ (b + 1 + k) := by
  -- a = P_b ξ, b = P_b ζ : 7/8 ≤ ‖a‖ ≤ 1
  have ha1 : ‖adj (J b) ξ‖ ≤ 1 := (norm_adj_le (J b) ξ).trans hξ.le
  have hb1' : ‖adj (J b) ζ‖ ≤ 1 := (norm_adj_le (J b) ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖adj (J b) ξ‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖adj (J b) ζ‖ := by
    have := norm_sub_norm_le ζ (ζ - proj (J b) ζ)
    rw [sub_sub_cancel, norm_proj_eq, hζ] at this
    linarith
  -- v = P_N ξ, w = P_N ζ : ‖v‖, ‖w‖ ≤ 1
  have hv1 : ‖adj (J (b + 1 + k)) ξ‖ ≤ 1 := (norm_adj_le _ ξ).trans hξ.le
  have hw1 : ‖adj (J (b + 1 + k)) ζ‖ ≤ 1 := (norm_adj_le _ ζ).trans hζ.le
  -- ‖v − a‖ ≤ 1/8 in K_N:  v − a = P_N (ξ − P_b ξ)
  have hup : ∀ x : H, adj (J (b + 1 + k)) (proj (J b) x) =
      𝔗.up (b + 1) k (𝔗.V b (adj (J b) x)) := by
    intro x
    rw [proj, ← hJ.comp b, 𝔗.adj_J_up J hJ (b + 1) k]
  have hva : ‖adj (J (b + 1 + k)) ξ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ξ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖adj (J (b + 1 + k)) ζ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ζ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  -- Fibers: the family A_s and C with Re⟨Cv, w⟩ ≥ µ/2
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k hb3 _ _ ha1 ha2 hb1' hb2' _ _ hva hwb
  -- Splitting: A' ∈ cls N with ‖A' − C‖ ≤ ρ_N
  obtain ⟨A', hA', hAC⟩ := 𝔗.splitting (b + 1) k A hA
  -- A' = q(T_N), deg q < d_N, l1 q ≤ θ_N ≤ 1
  obtain ⟨q, -, hqd, hql, hqA, hqn⟩ := hA'
  have hl1 : l1 q ≤ 1 := hql.trans (𝔗.θ_le _)
  -- ‖q(T)‖ ≤ 3
  have hqT : ‖aeval T q‖ ≤ 3 := hT.cls_norm (b + 1 + k) q hqd hl1 (by rw [← hqA]; exact hqn)
  have hinter := hT.cls_inter (b + 1 + k) q hqd hl1 (adj (J (b + 1 + k)) ξ)
  rw [← hqA] at hinter
  -- ⟨q(T)ξ, ζ⟩ = ⟨q(T)ξ, ζ − w⟩ + ⟨q(T)(ξ − v), w⟩ + ⟨(q(T) − Â)v, w⟩ + ⟨(A' − C)v, w⟩ + ⟨Cv, w⟩
  have hid : ⟪ζ, aeval T q ξ⟫_ℂ =
      ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T q ξ⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T q (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T q (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
          J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, 𝔗.Cop (b + 1) k A (adj (J (b + 1 + k)) ξ)⟫_ℂ := by
    rw [sub_apply, inner_sub_right (𝕜 := ℂ) (adj (J (b + 1 + k)) ζ),
      ← (J (b + 1 + k)).inner_map_map (adj (J (b + 1 + k)) ζ) (A' _)]
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  -- the four error terms
  have e1 : ‖⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T q ξ⟫_ℂ‖ ≤
      ‖ζ - proj (J (b + 1 + k)) ζ‖ * 3 := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := (aeval T q).le_of_opNorm_le hqT ξ
    rwa [hξ, mul_one] at this
  have e2 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T q (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤
      1 * (3 * ‖ξ - proj (J (b + 1 + k)) ξ‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · exact (aeval T q).le_of_opNorm_le hqT _
  have e3 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T q (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤ 1 * ((1 / 2) ^ (b + 1 + k) * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · refine hinter.trans ?_
      exact mul_le_mul_of_nonneg_left hv1 (by positivity)
  have e4 : ‖⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ‖ ≤
      1 * (𝔗.rho (b + 1) k * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hw1 ?_ (norm_nonneg _) zero_le_one)
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  -- ρ_N = Σ_{b+1 < m ≤ N} γ_m ≤ µ_{b+1}/4
  have hρ : 𝔗.rho (b + 1) k ≤ 𝔗.μ (b + 1) / 4 := by
    have h := 𝔗.sum_γ_le (b + 1) k (by omega)
    have : (0 : ℝ) < (1 / 2) ^ (k + 2) := by positivity
    rw [rho]
    nlinarith [𝔗.μ_pos (b + 1)]
  -- combine: 0 = Re⟨q(T)ξ, ζ⟩ ≥ µ/2 − ρ_N − 2^{-N} − 3δ_N
  have h0 := horth q
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm
    ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T q ξ⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T q (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T q (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r4 := Complex.abs_re_le_norm
    ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

/-- For unit vectors $`\xi, \zeta` there is a polynomial $`q` with $`\langle\zeta, q(T)\xi\rangle \ne 0`:
otherwise the right-hand side in {name}`limit_step` tends to $`0` as $`k \to \infty`, while
$`\mu_{b+1} > 0` does not depend on $`k`. -/
@[blueprint]
theorem cyclic_unit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) :
    ∃ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  -- fix a base level `b = 3 N0` with `P_b ξ, P_b ζ` within 1/8 of `ξ, ζ`
  have h1 := proj_tendsto hJ ξ
  have h2 := proj_tendsto hJ ζ
  obtain ⟨N0, hN0⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))).exists_forall_of_atTop
  have hb := hN0 (3 * N0) (by omega)
  have hμ := 𝔗.μ_pos (3 * N0 + 1)
  have hshift : Tendsto (fun k : ℕ => 3 * N0 + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => 3 * (‖ξ - proj (J (3 * N0 + 1 + k)) ξ‖ +
      ‖ζ - proj (J (3 * N0 + 1 + k)) ζ‖) + (1 / 2 : ℝ) ^ (3 * N0 + 1 + k)) atTop (𝓝 0) := by
    have h := (((h1.comp hshift).add (h2.comp hshift)).const_mul 3).add
      (half_pow_tendsto.comp hshift)
    simp only [add_zero, mul_zero] at h
    exact h
  have h4 := ge_of_tendsto' h3 fun k =>
    𝔗.limit_step J hJ T hT ξ ζ hξ hζ hcon (3 * N0) (by omega) hb.1.le hb.2.le k
  linarith

omit [CompleteSpace H] in
private theorem norm_normalize (x : H) (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

/-- *Cyclicity.* For all non-zero $`x, y \in H` there is a polynomial $`p` with
$`\langle y, p(T)x\rangle \ne 0`. -/
@[blueprint]
theorem cyclic (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ p : ℂ[X], ⟪y, aeval T p x⟫_ℂ ≠ 0 := by
  obtain ⟨q, hq⟩ := 𝔗.cyclic_unit J hJ T hT _ _ (norm_normalize x hx) (norm_normalize y hy)
  refine ⟨q, fun h => hq ?_⟩
  rw [map_smul, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]

/-! ### Conversion -/

variable {𝔗}

omit [CompleteSpace H] in
/-- At a conversion level $`m \equiv 2 \pmod 3`, $`\|T^{c_m}\| \le \|N_m(T_m)\| + 3`, by (L2) at
level $`m + 1`, applied to $`X^{c_m}`, and (T7). -/
@[blueprint]
theorem conv_norm_le {J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H} (hT : 𝔗.IsLimit J T)
    (m : ℕ) (hm : m % 3 = 2) : ‖T ^ 𝔗.cexp m‖ ≤ ‖aeval (𝔗.T m) (𝔗.cN m)‖ + 3 := by
  have h := hT.aeval_norm (m + 1) (X ^ 𝔗.cexp m) (by rw [natDegree_X_pow]; exact 𝔗.conv_lt m hm)
  rw [aeval_X_pow, aeval_X_pow, l1_X_pow] at h
  have h1 := 𝔗.conv_norm m hm
  have h2 : max ‖𝔗.T (m + 1) ^ 𝔗.cexp m‖ (2 * 1) ≤ ‖aeval (𝔗.T m) (𝔗.cN m)‖ + 2 :=
    max_le h1 (by linarith [norm_nonneg (aeval (𝔗.T m) (𝔗.cN m))])
  have h3 : (1 : ℝ) * (1 / 2) ^ (m + 1) ≤ 1 := by
    rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
  calc ‖T ^ 𝔗.cexp m‖ ≤ max ‖𝔗.T (m + 1) ^ 𝔗.cexp m‖ (2 * 1) + 1 * (1 / 2) ^ (m + 1) := h
    _ ≤ (‖aeval (𝔗.T m) (𝔗.cN m)‖ + 2) + 1 := add_le_add h2 h3
    _ = ‖aeval (𝔗.T m) (𝔗.cN m)‖ + 3 := by ring

omit [CompleteSpace H] in
/-- At a conversion level $`m \equiv 2 \pmod 3`, for $`v \in K_m`,
$$`\|T^{c_m}J_mv - N_m(T)J_mv\| \le (1 + \|N_m\|_1)\,2^{-m}\|v\|,`
by (L2) at level $`m + 1` for $`X^{c_m}`, (T7), and (L2) at level $`m` for $`N_m`. -/
@[blueprint]
theorem conv_step {J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} (hJ : IsEmbed 𝔗.V J) {T : H →L[ℂ] H}
    (hT : 𝔗.IsLimit J T) (m : ℕ) (hm : m % 3 = 2) (v : 𝔗.K m) :
    ‖(T ^ 𝔗.cexp m) (J m v) - aeval T (𝔗.cN m) (J m v)‖ ≤
      (1 + l1 (𝔗.cN m)) * (1 / 2) ^ m * ‖v‖ := by
  -- (L2b) at level `m + 1` for `X^c`, applied to `V m v`
  have h1 := hT.aeval_inter (m + 1) (X ^ 𝔗.cexp m)
    (by rw [natDegree_X_pow]; exact 𝔗.conv_lt m hm) (𝔗.V m v)
  rw [aeval_X_pow, aeval_X_pow, l1_X_pow, one_mul, hJ.comp, LinearIsometry.norm_map] at h1
  -- `conv_apx`, transported to `H`
  have h2 : ‖J (m + 1) ((𝔗.T (m + 1) ^ 𝔗.cexp m) (𝔗.V m v)) -
      J m (aeval (𝔗.T m) (𝔗.cN m) v)‖ ≤ (1 / 2) ^ (m + 1) * ‖v‖ := by
    rw [← hJ.comp m (aeval (𝔗.T m) (𝔗.cN m) v), ← map_sub, LinearIsometry.norm_map]
    exact (𝔗.conv_apx m hm v).trans (mul_le_mul_of_nonneg_right (𝔗.η_le _) (norm_nonneg _))
  -- (L2b) at level `m` for `N`
  have h3 := hT.aeval_inter m (𝔗.cN m) (𝔗.conv_deg m hm) v
  rw [norm_sub_rev] at h3
  have t1 := norm_sub_le_norm_sub_add_norm_sub ((T ^ 𝔗.cexp m) (J m v))
    (J (m + 1) ((𝔗.T (m + 1) ^ 𝔗.cexp m) (𝔗.V m v))) (aeval T (𝔗.cN m) (J m v))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) ((𝔗.T (m + 1) ^ 𝔗.cexp m) (𝔗.V m v)))
    (J m (aeval (𝔗.T m) (𝔗.cN m) v)) (aeval T (𝔗.cN m) (J m v))
  rw [half_pow_succ] at h1 h2
  linarith

variable (𝔗)

/-- *Conversion.* For all $`x \in H` and all polynomials $`q`, the vector $`Tq(T)x = (Xq)(T)x` lies
in the closure of the orbit of $`x`. Let $`D = \deg q + 1` and $`L = (\|q\|_1 + 1)3^D`. If
$`m \equiv 2 \pmod 3`, $`\deg N_m \le D` and $`\|N_m - Xq\|_1 \le 1`, then
$`\|N_m(T)\|, \|N_m(T_m)\| \le L`, since $`\|p(A)\| \le 3^D\|p\|_1` for $`\|A\| \le 3` and
$`\deg p \le D`, and
$$`\|T^{c_m}x - (Xq)(T)x\| \le (2L + 3)\|x - P_mx\| + (1 + L)2^{-m}\|x\| + 3^D\|N_m - Xq\|_1\|x\|.`
By (T8) there are arbitrarily large such $`m` with $`\|N_m - Xq\|_1` arbitrarily small. -/
@[blueprint]
theorem conversion (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (x : H) (q : ℂ[X]) : aeval T (X * q) x ∈ closure (orbit T x) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set D := q.natDegree + 1
  -- the bound `L` for `‖N(T)‖`, `‖N(T_m)‖` for the targets `N` close to `X q`
  set L : ℝ := (l1 q + 1) * 3 ^ D with hL
  have hL1 : l1 q + 1 ≤ L := le_mul_of_one_le_right (by linarith [l1_nonneg q]) (one_le_pow₀ (by norm_num))
  have h3D : (1 : ℝ) ≤ 3 ^ D := one_le_pow₀ (by norm_num)
  have hx0 := norm_nonneg x
  -- the accuracy `ε₁` of the target
  obtain ⟨ε₁, hε₁pos, hε₁1, hε₁x⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ 3 ^ D * ε₁ * ‖x‖ ≤ ε / 4 := by
    have hx1 : 0 < 3 ^ D * (‖x‖ + 1) := by positivity
    refine ⟨min 1 (ε / (4 * (3 ^ D * (‖x‖ + 1)))), lt_min one_pos (by positivity), min_le_left _ _,
      ?_⟩
    have h1 : min 1 (ε / (4 * (3 ^ D * (‖x‖ + 1)))) ≤ ε / (4 * (3 ^ D * (‖x‖ + 1))) :=
      min_le_right _ _
    have h2 : ε / (4 * (3 ^ D * (‖x‖ + 1))) * (3 ^ D * (‖x‖ + 1)) = ε / 4 := by
      field_simp
    have h3 : 0 ≤ min 1 (ε / (4 * (3 ^ D * (‖x‖ + 1)))) := (lt_min one_pos (by positivity)).le
    calc 3 ^ D * min 1 (ε / (4 * (3 ^ D * (‖x‖ + 1)))) * ‖x‖
        ≤ min 1 (ε / (4 * (3 ^ D * (‖x‖ + 1)))) * (3 ^ D * (‖x‖ + 1)) := by nlinarith
      _ ≤ ε / (4 * (3 ^ D * (‖x‖ + 1))) * (3 ^ D * (‖x‖ + 1)) :=
          mul_le_mul_of_nonneg_right h1 hx1.le
      _ = ε / 4 := h2
  -- the levels `m ≥ M0` are fine
  have hlim : Tendsto (fun m : ℕ => (2 * L + 3) * ‖x - proj (J m) x‖ +
      (1 + L) * ((1 / 2) ^ m * ‖x‖)) atTop (𝓝 0) := by
    have h := ((proj_tendsto hJ x).const_mul (2 * L + 3)).add
      ((half_pow_tendsto.mul_const ‖x‖).const_mul (1 + L))
    rwa [mul_zero, zero_mul, mul_zero, add_zero] at h
  obtain ⟨M0, hM0⟩ :=
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))).exists_forall_of_atTop
  obtain ⟨m, hmM, hm3, hdeg, hl1⟩ := 𝔗.conv_dense q ε₁ hε₁pos M0
  have hm := hM0 m hmM
  refine ⟨(T ^ 𝔗.cexp m) x, ⟨𝔗.cexp m, rfl⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  set N := 𝔗.cN m
  -- bounds for the target `N`
  have hXq : l1 (X * q) = l1 q := by
    have := l1_X_pow_mul 1 q
    rwa [pow_one] at this
  have hXqd : (X * q).natDegree ≤ D :=
    (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
  have hl1N : l1 N ≤ l1 q + 1 := by
    have h := l1_add_le (N - X * q) (X * q)
    rw [sub_add_cancel, hXq] at h
    linarith
  have hNT : ‖aeval T N‖ ≤ L :=
    (norm_aeval_le_three_pow T hT.norm_le N hdeg).trans
      (mul_le_mul_of_nonneg_right hl1N (by positivity))
  have hNTm : ‖aeval (𝔗.T m) N‖ ≤ L :=
    (norm_aeval_le_three_pow (𝔗.T m) (𝔗.norm_T m) N hdeg).trans
      (mul_le_mul_of_nonneg_right hl1N (by positivity))
  have hTc : ‖T ^ 𝔗.cexp m‖ ≤ L + 3 := (conv_norm_le hT m hm3).trans (by linarith)
  -- `z = P_m x`
  have hvx : ‖adj (J m) x‖ ≤ ‖x‖ := norm_adj_le _ _
  have p1 : ‖(T ^ 𝔗.cexp m) (x - proj (J m) x)‖ ≤ (L + 3) * ‖x - proj (J m) x‖ :=
    (T ^ 𝔗.cexp m).le_of_opNorm_le hTc _
  have p2 : ‖(T ^ 𝔗.cexp m) (proj (J m) x) - aeval T N (proj (J m) x)‖ ≤
      (1 + L) * ((1 / 2) ^ m * ‖x‖) := by
    refine (conv_step hJ hT m hm3 (adj (J m) x)).trans ?_
    have h1 : (1 + l1 N) * (1 / 2) ^ m ≤ (1 + L) * (1 / 2) ^ m :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (1 + l1 N) * (1 / 2) ^ m * ‖adj (J m) x‖ ≤ (1 + L) * (1 / 2) ^ m * ‖x‖ :=
          mul_le_mul h1 hvx (norm_nonneg _) (by have := l1_nonneg q; positivity)
      _ = (1 + L) * ((1 / 2) ^ m * ‖x‖) := by ring
  have p3 : ‖aeval T N (proj (J m) x - x)‖ ≤ L * ‖x - proj (J m) x‖ := by
    rw [← norm_neg, ← map_neg, neg_sub]
    exact (aeval T N).le_of_opNorm_le hNT _
  have p4 : ‖aeval T N x - aeval T (X * q) x‖ ≤ 3 ^ D * ε₁ * ‖x‖ := by
    rw [← _root_.sub_apply, ← map_sub]
    refine ((aeval T (N - X * q)).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ hx0)
    refine (norm_aeval_le_three_pow T hT.norm_le _
      ((natDegree_sub_le _ _).trans (max_le hdeg hXqd))).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl1 (by positivity)
  -- combine
  have e : (T ^ 𝔗.cexp m) x - aeval T (X * q) x =
      (T ^ 𝔗.cexp m) (x - proj (J m) x) +
      ((T ^ 𝔗.cexp m) (proj (J m) x) - aeval T N (proj (J m) x)) +
      aeval T N (proj (J m) x - x) + (aeval T N x - aeval T (X * q) x) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  have t1 := norm_add_le ((T ^ 𝔗.cexp m) (x - proj (J m) x) +
      ((T ^ 𝔗.cexp m) (proj (J m) x) - aeval T N (proj (J m) x)) +
      aeval T N (proj (J m) x - x)) (aeval T N x - aeval T (X * q) x)
  have t2 := norm_add_le ((T ^ 𝔗.cexp m) (x - proj (J m) x) +
      ((T ^ 𝔗.cexp m) (proj (J m) x) - aeval T N (proj (J m) x)))
      (aeval T N (proj (J m) x - x))
  have t3 := norm_add_le ((T ^ 𝔗.cexp m) (x - proj (J m) x))
      ((T ^ 𝔗.cexp m) (proj (J m) x) - aeval T N (proj (J m) x))
  nlinarith

/-- If $`H` is infinite-dimensional, every non-zero vector has a dense orbit under a limit operator of a
generalized tower: cyclicity and conversion are the hypotheses of the hypercyclicity criterion
{name}`dense_orbit_of`. -/
@[blueprint]
theorem dense_orbit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (hH : ¬ FiniteDimensional ℂ H) : ∀ x : H, x ≠ 0 → Dense (orbit T x) :=
  dense_orbit_of T hH (𝔗.cyclic J hJ T hT) (𝔗.conversion J hJ T hT)

end GTower

/-- If a generalized tower exists, then there is a bounded operator $`T` on $`\ell^2` such that every
non-zero vector has a dense orbit. The spaces $`K_n` are embedded compatibly into $`\ell^2` with dense
union, and $`T` is the limit operator. -/
@[blueprint (proofUses := ["IspMinimal.exists_embed"])]
theorem GTower.exists_hypercyclic (𝔗 : GTower) :
    ∃ T : ℓ2 →L[ℂ] ℓ2, ∀ x : ℓ2, x ≠ 0 → Dense (orbit T x) := by
  obtain ⟨J, hJ⟩ := IspMinimal.exists_embed 𝔗.K 𝔗.V 𝔗.rank_lt
  obtain ⟨T, hT⟩ := 𝔗.exists_limit J hJ
  exact ⟨T, 𝔗.dense_orbit J hJ T hT IspMinimal.ℓ2_not_finiteDimensional⟩

end Hyp
