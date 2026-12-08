/-
Powers at the conversion levels (`subset.tex`, §4.e):

* `Tower.IsLimitOp.conv_level`, `.conv_level_adj` : Proposition 4.5 (`prop:conv-level`), (4.6);
* `Tower.IsLimitOp.conv_level_norm`               : (4.7) `eq:conv-level-norm`;
* `Tower.IsLimitOp.taper_limitnorm`               : (4.8) `eq:taper-limitnorm`;
* `Tower.IsLimitOp.conv_limit`                    : Corollary 4.6 (`cor:conv-limit`).

"`n → ∞` in `𝔑`" is the filter `atTop ⊓ 𝓟 𝔑`.
-/

import Subset.LimitOp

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

/-- **Proposition 4.5** (`prop:conv-level`), (4.6) first part: for `n ≡ 2 mod 3`,
`‖(T^{c_n} − q_n(T)) ι_n‖ ≤ (1 + |q_n|₁) η̃_n`. -/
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

/-- **Proposition 4.5** (`prop:conv-level`), (4.6) second part: for `n ≡ 2 mod 3`,
`‖((T†)^{c_n} − q_n(T)†) ι_n‖ ≤ η'_{n+1} + (1 + |q_n|₁) η̃_n`. -/
theorem IsLimitOp.conv_level_adj (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) :
    ‖(adjoint T ^ 𝔗.c n - adjoint (aeval T (𝔗.q n))) ∘L (ι n).toContinuousLinearMap‖
      ≤ 𝔗.η' (n + 1) + (1 + l1 (𝔗.q n)) * 𝔗.ηTail n := by
  have hη' : 0 ≤ 𝔗.η' (n + 1) := (norm_nonneg _).trans (𝔗.conv_adj n hn)
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg hη' (mul_nonneg (by have := l1_nonneg (𝔗.q n); linarith) (𝔗.ηTail_nonneg n)))
    fun u => ?_
  change ‖(adjoint T ^ 𝔗.c n) (ι n u) - adjoint (aeval T (𝔗.q n)) (ι n u)‖ ≤ _
  have h1 := hT.transfer_adj_apply hι (n + 1) (X ^ 𝔗.c n)
    (by rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le) (𝔗.V n u)
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, hι.comp, LinearIsometry.norm_map,
    adjoint_pow, adjoint_pow] at h1
  have h2 : ‖ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u))
      - ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u)‖ ≤ 𝔗.η' (n + 1) * ‖u‖ := by
    rw [← hι.comp n, ← map_sub, LinearIsometry.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le _ (𝔗.conv_adj n hn) u
  have h3 := hT.transfer_adj_apply hι n (𝔗.q n) (𝔗.q_deg n hn).le u
  have t1 := norm_sub_le_norm_sub_add_norm_sub ((adjoint T ^ 𝔗.c n) (ι n u))
    (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u))) (adjoint (aeval T (𝔗.q n)) (ι n u))
  have t2 := norm_sub_le_norm_sub_add_norm_sub
    (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u)))
    (ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u)) (adjoint (aeval T (𝔗.q n)) (ι n u))
  rw [norm_sub_rev (ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u))] at t2
  have h5 : 𝔗.ηTail (n + 1) * ‖u‖ ≤ 𝔗.ηTail n * ‖u‖ :=
    mul_le_mul_of_nonneg_right (𝔗.ηTail_antitone (Nat.le_succ n)) (norm_nonneg _)
  have : (𝔗.η' (n + 1) + (1 + l1 (𝔗.q n)) * 𝔗.ηTail n) * ‖u‖ =
      𝔗.ηTail n * ‖u‖ + 𝔗.η' (n + 1) * ‖u‖ + 𝔗.ηTail n * l1 (𝔗.q n) * ‖u‖ := by ring
  linarith

/-- **Proposition 4.5**, (4.7) `eq:conv-level-norm`: for `n ≡ 2 mod 3`,
`‖T^{c_n}‖ ≤ max{Π_{n+1}, 1 + τ_{n+1}} + η̃_{n+1}`. -/
theorem IsLimitOp.conv_level_norm (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) :
    ‖T ^ 𝔗.c n‖ ≤ max (𝔗.Pi (n + 1)) (1 + 𝔗.τ (n + 1)) + 𝔗.ηTail (n + 1) := by
  have h := hT.transfer_norm hι (n + 1) (X ^ 𝔗.c n)
    (by rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le)
  rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, mul_one] at h
  exact h.trans (add_le_add_left (max_le_max (𝔗.conv_norm n hn) le_rfl) _)

/-- `‖q(T_n)‖ ≤ ‖q(T)‖ + η̃_n |q|₁` for `deg q ≤ d_n`. -/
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

/-- **Proposition 4.5**, (4.8) `eq:taper-limitnorm`: for the conversion steps of §4.b, where
`Π_{n+1} = max{‖q_n(T_n)‖, ϑ_n} + η_{n+1}`,
`‖T^{c_n}‖ ≤ max{‖q_n(T)‖ + η̃_n |q_n|₁, ϑ_n, 1 + τ_{n+1}} + η̃_n`. -/
theorem IsLimitOp.taper_limitnorm (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) (ϑ : ℝ)
    (hPi : 𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ ϑ + 𝔗.η (n + 1)) :
    ‖T ^ 𝔗.c n‖ ≤
      max (max (‖aeval T (𝔗.q n)‖ + 𝔗.ηTail n * l1 (𝔗.q n)) ϑ) (1 + 𝔗.τ (n + 1))
        + 𝔗.ηTail n := by
  have h1 := hT.conv_level_norm hι n hn
  have h2 := hT.norm_aeval_level_le hι n (𝔗.q n) (𝔗.q_deg n hn).le
  have h3 := 𝔗.ηTail_eq n
  have h4 := (𝔗.η_pos n).le
  set M := max (max (‖aeval T (𝔗.q n)‖ + 𝔗.ηTail n * l1 (𝔗.q n)) ϑ) (1 + 𝔗.τ (n + 1))
  have h5 : 𝔗.Pi (n + 1) ≤ M + 𝔗.η (n + 1) := by
    rw [hPi]
    exact add_le_add_left
      ((max_le_max h2 le_rfl).trans (le_max_left _ _)) _
  have h6 : max (𝔗.Pi (n + 1)) (1 + 𝔗.τ (n + 1)) ≤ M + 𝔗.η (n + 1) :=
    max_le h5 ((le_max_right _ _).trans (le_add_of_nonneg_right h4))
  linarith

/-- **Corollary 4.6** (`cor:conv-limit`). Let `q` be a polynomial and `𝔑` an infinite set of conversion
levels with `q_n = q` for `n ∈ 𝔑`, along which `η'_{n+1} → 0` and `Π_{n+1}` is bounded. Then, as
`n → ∞` in `𝔑`, `T^{c_n} → q(T)` strongly-*, and
`limsup ‖T^{c_n}‖ ≤ max{limsup Π_{n+1}, 1 + lim τ_n}` (here `lim τ_n = inf_n τ_n`). -/
theorem IsLimitOp.conv_limit (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (q : ℂ[X]) (𝔑 : Set ℕ)
    (h𝔑 : 𝔑.Infinite) (hconv : ∀ n ∈ 𝔑, n % 3 = 2) (hq : ∀ n ∈ 𝔑, 𝔗.q n = q)
    (hη' : Tendsto (fun n => 𝔗.η' (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0))
    (hPi : ∃ R : ℝ, ∀ n ∈ 𝔑, 𝔗.Pi (n + 1) ≤ R) :
    (∀ x, Tendsto (fun n => (T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 (aeval T q x))) ∧
    (∀ x, Tendsto (fun n => (adjoint T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 (adjoint (aeval T q) x))) ∧
    limsup (fun n => ‖T ^ 𝔗.c n‖) (atTop ⊓ 𝓟 𝔑) ≤
      max (limsup (fun n => 𝔗.Pi (n + 1)) (atTop ⊓ 𝓟 𝔑)) (1 + ⨅ n, 𝔗.τ n) := by
  obtain ⟨R, hR⟩ := hPi
  haveI : NeBot (atTop ⊓ 𝓟 𝔑) :=
    frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 h𝔑)
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  -- uniform bound for the powers
  have hbd : ∀ n ∈ 𝔑, ‖T ^ 𝔗.c n‖ ≤ max R 2 + 1 := by
    intro n hn
    refine (hT.conv_level_norm hι n (hconv n hn)).trans (add_le_add (max_le_max (hR n hn) ?_)
      (𝔗.ηTail_le_one _))
    have := 𝔗.τ_le (n + 1)
    linarith
  have hlim0 : ∀ x : H, Tendsto (fun n => ‖x - proj (ι n) x‖) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := fun x =>
    (Hyp.proj_tendsto hι x).mono_left inf_le_left
  have hη0 : Tendsto 𝔗.ηTail (atTop ⊓ 𝓟 𝔑) (𝓝 0) := 𝔗.ηTail_tendsto.mono_left inf_le_left
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => (max R 2 + 1 + ‖aeval T q‖) * ‖x - proj (ι n) x‖
        + (1 + l1 q) * 𝔗.ηTail n * ‖x‖) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
      simpa using ((hlim0 x).const_mul (max R 2 + 1 + ‖aeval T q‖)).add
        ((hη0.const_mul (1 + l1 q)).mul_const ‖x‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hmem] with n hn
    have e : (T ^ 𝔗.c n) x - aeval T q x = (T ^ 𝔗.c n - aeval T q) (x - proj (ι n) x)
        + (T ^ 𝔗.c n - aeval T q) (ι n (adj (ι n) x)) := by
      rw [← map_add, proj, sub_add_cancel]; rfl
    have h1 : ‖(T ^ 𝔗.c n - aeval T q) (x - proj (ι n) x)‖ ≤
        (max R 2 + 1 + ‖aeval T q‖) * ‖x - proj (ι n) x‖ :=
      ContinuousLinearMap.le_of_opNorm_le _
        ((norm_sub_le _ _).trans (add_le_add_left (hbd n hn) _)) _
    have h2 : ‖(T ^ 𝔗.c n - aeval T q) (ι n (adj (ι n) x))‖ ≤
        (1 + l1 q) * 𝔗.ηTail n * ‖x‖ := by
      have := ContinuousLinearMap.le_of_opNorm_le _ (hT.conv_level hι n (hconv n hn))
        (adj (ι n) x)
      rw [hq n hn] at this
      exact this.trans (mul_le_mul_of_nonneg_left (norm_adj_le _ x)
        (mul_nonneg (by have := l1_nonneg q; linarith) (𝔗.ηTail_nonneg n)))
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => (max R 2 + 1 + ‖aeval T q‖) * ‖x - proj (ι n) x‖
        + (𝔗.η' (n + 1) + (1 + l1 q) * 𝔗.ηTail n) * ‖x‖) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
      simpa using ((hlim0 x).const_mul (max R 2 + 1 + ‖aeval T q‖)).add
        ((hη'.add (hη0.const_mul (1 + l1 q))).mul_const ‖x‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hmem] with n hn
    have e : (adjoint T ^ 𝔗.c n) x - adjoint (aeval T q) x =
        (adjoint T ^ 𝔗.c n - adjoint (aeval T q)) (x - proj (ι n) x)
        + (adjoint T ^ 𝔗.c n - adjoint (aeval T q)) (ι n (adj (ι n) x)) := by
      rw [← map_add, proj, sub_add_cancel]; rfl
    have hn1 : ‖adjoint T ^ 𝔗.c n‖ ≤ max R 2 + 1 := by
      rw [← adjoint_pow, LinearIsometryEquiv.norm_map]; exact hbd n hn
    have hn2 : ‖adjoint (aeval T q)‖ = ‖aeval T q‖ := LinearIsometryEquiv.norm_map _ _
    have h1 : ‖(adjoint T ^ 𝔗.c n - adjoint (aeval T q)) (x - proj (ι n) x)‖ ≤
        (max R 2 + 1 + ‖aeval T q‖) * ‖x - proj (ι n) x‖ :=
      ContinuousLinearMap.le_of_opNorm_le _
        ((norm_sub_le _ _).trans (by rw [hn2]; exact add_le_add_left hn1 _)) _
    have h2 : ‖(adjoint T ^ 𝔗.c n - adjoint (aeval T q)) (ι n (adj (ι n) x))‖ ≤
        (𝔗.η' (n + 1) + (1 + l1 q) * 𝔗.ηTail n) * ‖x‖ := by
      have := ContinuousLinearMap.le_of_opNorm_le _ (hT.conv_level_adj hι n (hconv n hn))
        (adj (ι n) x)
      rw [hq n hn] at this
      have hη'0 : 0 ≤ 𝔗.η' (n + 1) := (norm_nonneg _).trans (𝔗.conv_adj n (hconv n hn))
      exact this.trans (mul_le_mul_of_nonneg_left (norm_adj_le _ x)
        (add_nonneg hη'0 (mul_nonneg (by have := l1_nonneg q; linarith) (𝔗.ηTail_nonneg n))))
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · have hPibdd : IsBoundedUnder (· ≤ ·) (atTop ⊓ 𝓟 𝔑) fun n => 𝔗.Pi (n + 1) :=
      isBoundedUnder_of_eventually_le (a := R) (hmem.mono hR)
    have hτ : Tendsto (fun n => 𝔗.τ (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 (⨅ n, 𝔗.τ n)) := by
      have h := tendsto_atTop_ciInf (f := 𝔗.τ) (antitone_nat_of_succ_le 𝔗.τ_anti)
        ⟨0, by rintro _ ⟨n, rfl⟩; exact (𝔗.τ_pos n).le⟩
      exact ((tendsto_add_atTop_iff_nat 1).2 h).mono_left inf_le_left
    have hη1 : Tendsto (fun n => 𝔗.ηTail (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat 1).2 𝔗.ηTail_tendsto).mono_left inf_le_left
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun n => norm_nonneg _) ?_
    have e1 := eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (limsup (fun n => 𝔗.Pi (n + 1)) (atTop ⊓ 𝓟 𝔑)) (half_pos hε)) hPibdd
    have e2 := (tendsto_order.1 hτ).2 _ (lt_add_of_pos_right (⨅ n, 𝔗.τ n) (half_pos hε))
    have e3 := (tendsto_order.1 hη1).2 _ (half_pos hε)
    filter_upwards [hmem, e1, e2, e3] with n hn h1 h2 h3
    refine (hT.conv_level_norm hι n (hconv n hn)).trans ?_
    have : max (𝔗.Pi (n + 1)) (1 + 𝔗.τ (n + 1)) ≤
        max (limsup (fun n => 𝔗.Pi (n + 1)) (atTop ⊓ 𝓟 𝔑)) (1 + ⨅ n, 𝔗.τ n) + ε / 2 :=
      max_le (h1.le.trans (add_le_add_left (le_max_left _ _) _))
        ((by linarith : 1 + 𝔗.τ (n + 1) ≤ (1 + ⨅ n, 𝔗.τ n) + ε / 2).trans
          (add_le_add_left (le_max_right _ _) _))
    linarith

end Tower

end Subset
