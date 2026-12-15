import Convex.SA
import Convex.TowerStep
import Convex.TowerFibers

/-!
# The tower theorem

`convex-ISP-05.tex`, §5.2: Theorem 5.2 (`thm:tower`), the tower theorem, which the paper cites from
\[Exp, Theorems 7.3 and 8.3\] and \[Badea, Lemma 2.3\].

`lean/Minimal/` proves the first assertion ({name}`IspMinimal.Tower.no_invariant_subspace`) for its
own record {name}`IspMinimal.Tower`, whose fields are not consequences of (T1)–(T4) (see the header
of `Convex/Tower.lean`); so the theorem for a tower in the sense of Definition 5.1 is not a
corollary of `Minimal/`. The proof is run again here: Fibers and Splitting in
`Convex/TowerFibers.lean`, and the Limit step below, which follows
{name}`IspMinimal.Tower.limit_step` but uses the amplification $`\widehat A` as in the paper (\[CL,
§5\]): $`\|q(T) - \widehat A\| \le 2 L(t_N) \tau_{N+1} \le \Gamma_{N+1}` and
$`\|\widehat A\| \le 1`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

theorem slotLift_smul {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {m : ℕ} (e : K' ≃ₗᵢ[ℂ] Pw m K) (a : ℂ)
    (A : K →L[ℂ] K) : slotLift e (a • A) = a • slotLift e A := by
  ext v
  have h : IspMinimal.lift m (a • A) (e v) = a • IspMinimal.lift m A (e v) := PiLp.ext fun _ => rfl
  simp [slotLift_apply, h]

namespace Tower

variable (P : Tower)

theorem ampSeq_smul (n : ℕ) (a : ℂ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) :
    P.ampSeq n (a • A) m = a • P.ampSeq n A m := by
  induction m, h using Nat.le_induction with
  | base => simp [ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ih, amp1, slotLift_smul]; rfl

theorem schedule' {N : ℕ} (hN : 1 ≤ N) : 2 * L (P.t N) * P.τ (N + 1) ≤ P.Γ (N + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact P.schedule n

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

include hJ in
theorem J_up (n k : ℕ) (v : P.K n) : J (n + k) (P.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

variable [CompleteSpace H]

include hJ in
theorem adj_J_up (n k : ℕ) (v : P.K n) : IspMinimal.adj (J (n + k)) (J n v) = P.up n k v := by
  rw [← P.J_up J hJ n k v, adj_J]

include hJ in
/-- $`\|x - P_N x\| \to 0`. -/
theorem proj_tendsto (x : H) : Tendsto (fun N => ‖x - proj (J N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((norm_sub_proj_le (J n) x v).trans hv) (by linarith)

theorem hat_smul (n : ℕ) (a : ℂ) (A : P.K n →L[ℂ] P.K n) :
    P.hat J hJ n (a • A) = a • P.hat J hJ n A := by
  refine P.ext_levels J hJ n _ _ fun m hm v => ?_
  rw [ContinuousLinearMap.smul_apply, hat_apply _ _ _ _ _ hm, hat_apply _ _ _ _ _ hm,
    P.ampSeq_smul n a A hm, ContinuousLinearMap.smul_apply, map_smul]

theorem hat_add (n : ℕ) (A B : P.K n →L[ℂ] P.K n) :
    P.hat J hJ n (A + B) = P.hat J hJ n A + P.hat J hJ n B := by
  have : A + B = A - (0 - B) := by abel
  rw [this, hat_sub, hat_sub, hat_zero]; abel

/-- The amplification is an algebra homomorphism: $`\widehat{q(A)} = q(\widehat A)`. -/
theorem hat_aeval (n : ℕ) (A : P.K n →L[ℂ] P.K n) (q : ℂ[X]) :
    P.hat J hJ n (aeval A q) = aeval (P.hat J hJ n A) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hat_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hat_smul,
      hat_pow]

/-- **Limit step** of the proof of the tower theorem, at base level $`b` and height $`k`
($`N = b + 1 + k`): if $`\langle q(T)\xi, \zeta\rangle = 0` for all $`q`,
$`\|\xi\| = \|\zeta\| = 1`, and $`P_b \xi`, $`P_b \zeta` are within $`1/8` of $`\xi, \zeta`, then
$`\mu_{b+1}/4 \le \delta_N = \|\xi - P_N \xi\| + \|\zeta - P_N \zeta\|`. -/
theorem limit_step (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ q : ℂ[X], ⟪ζ, aeval (P.limitOp J hJ) q ξ⟫_ℂ = 0) (b : ℕ)
    (hb1 : ‖ξ - proj (J b) ξ‖ ≤ 1 / 8) (hb2 : ‖ζ - proj (J b) ζ‖ ≤ 1 / 8) (k : ℕ) :
    P.μ (b + 1) / 4 ≤ ‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖ := by
  set T := P.limitOp J hJ with hT
  set N := b + 1 + k with hN
  have ha1 : ‖IspMinimal.adj (J b) ξ‖ ≤ 1 := (norm_adj_le (J b) ξ).trans hξ.le
  have hb1' : ‖IspMinimal.adj (J b) ζ‖ ≤ 1 := (norm_adj_le (J b) ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖IspMinimal.adj (J b) ξ‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖IspMinimal.adj (J b) ζ‖ := by
    have := norm_sub_norm_le ζ (ζ - proj (J b) ζ)
    rw [sub_sub_cancel, norm_proj_eq, hζ] at this
    linarith
  set v := IspMinimal.adj (J N) ξ with hv
  set w := IspMinimal.adj (J N) ζ with hw
  have hv1 : ‖v‖ ≤ 1 := (norm_adj_le _ ξ).trans hξ.le
  have hw1 : ‖w‖ ≤ 1 := (norm_adj_le _ ζ).trans hζ.le
  have hup : ∀ x : H, IspMinimal.adj (J N) (proj (J b) x) =
      P.up (b + 1) k (P.ι b (IspMinimal.adj (J b) x)) := by
    intro x
    rw [proj, ← hJ.comp b, P.adj_J_up J hJ (b + 1) k]
  have hva : ‖v - P.up (b + 1) k (P.ι b (IspMinimal.adj (J b) ξ))‖ ≤ 1 / 8 := by
    rw [← hup, hv, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖w - P.up (b + 1) k (P.ι b (IspMinimal.adj (J b) ζ))‖ ≤ 1 / 8 := by
    rw [← hup, hw, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  -- Fibers and Splitting
  obtain ⟨A, hA, hC⟩ := P.fibers b k _ _ ha1 ha2 hb1' hb2' v w hva hwb
  obtain ⟨A', hA', hAC⟩ := P.splitting (b + 1) k A hA
  -- `A' = q(t_N)`, `q = z² p`, `Σ j|q_j| ≤ L(t_N)`
  obtain ⟨p, hp, -, hell⟩ := exists_qA (P.block N) (P.d_pos N) hA'
  set Ah := P.hat J hJ N A' with hAh
  have hAh1 : ‖Ah‖ ≤ 1 := (P.norm_hat_le J hJ N A').trans hA'.2
  have hAhq : Ah = aeval (P.hat J hJ N (P.t N)) (X ^ 2 * p) := by
    rw [hAh, hp, hat_aeval]
  -- `‖q(T) − \widehat A‖ ≤ 2 L(t_N) τ_{N+1} ≤ Γ_{N+1}`
  have hqT : ‖aeval T (X ^ 2 * p) - Ah‖ ≤ P.Γ (N + 1) := by
    rw [hAhq]
    refine (norm_aeval_sub_le T _ (P.norm_limitOp_le J hJ) (P.norm_hat_t_le J hJ N) _).trans ?_
    have h1 := P.norm_limitOp_sub_hat_le J hJ N
    have h2 := P.schedule' (N := N) (by omega)
    have h3 : ell (X ^ 2 * p) * ‖T - P.hat J hJ N (P.t N)‖ ≤ L (P.t N) * (2 * P.τ (N + 1)) :=
      mul_le_mul hell h1 (norm_nonneg _) (by linarith [one_le_L (P.t N)])
    linarith
  have hAhJ : Ah (J N v) = J N (A' v) := by
    rw [hAh, P.hat_apply J hJ N A' le_rfl, ampSeq_self]
  -- the decomposition of `⟨q(T)ξ, ζ⟩`
  have hid : ⟪ζ, aeval T (X ^ 2 * p) ξ⟫_ℂ =
      ⟪ζ, (aeval T (X ^ 2 * p) - Ah) ξ⟫_ℂ + ⟪ζ - J N w, Ah ξ⟫_ℂ + ⟪J N w, Ah (ξ - J N v)⟫_ℂ +
      ⟪w, (A' - P.Cop (b + 1) k A) v⟫_ℂ + ⟪w, P.Cop (b + 1) k A v⟫_ℂ := by
    have e : ⟪J N w, Ah (J N v)⟫_ℂ = ⟪w, A' v⟫_ℂ := by rw [hAhJ, (J N).inner_map_map]
    simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right, map_sub]
    rw [e]
    ring
  have e1 : ‖⟪ζ, (aeval T (X ^ 2 * p) - Ah) ξ⟫_ℂ‖ ≤ P.Γ (N + 1) := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := ContinuousLinearMap.le_of_opNorm_le _ hqT ξ
    rw [hξ, mul_one] at this
    rw [hζ, one_mul]
    exact this
  have e2 : ‖⟪ζ - J N w, Ah ξ⟫_ℂ‖ ≤ ‖ζ - proj (J N) ζ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := Ah.le_of_opNorm_le hAh1 ξ
    rw [hξ, mul_one] at this
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans (by rw [mul_one]; rfl)
  have e3 : ‖⟪J N w, Ah (ξ - J N v)⟫_ℂ‖ ≤ ‖ξ - proj (J N) ξ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖J N w‖ ≤ 1 := by rw [(J N).norm_map]; exact hw1
    have h2 : ‖Ah (ξ - J N v)‖ ≤ ‖ξ - J N v‖ := by
      simpa using Ah.le_of_opNorm_le hAh1 (ξ - J N v)
    calc ‖J N w‖ * ‖Ah (ξ - J N v)‖ ≤ 1 * ‖ξ - J N v‖ :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = ‖ξ - proj (J N) ξ‖ := by rw [one_mul]; rfl
  have e4 : ‖⟪w, (A' - P.Cop (b + 1) k A) v⟫_ℂ‖ ≤ P.rho (b + 1) k := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h2 := ((A' - P.Cop (b + 1) k A).le_opNorm v).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
    calc ‖w‖ * ‖(A' - P.Cop (b + 1) k A) v‖ ≤ 1 * (P.rho (b + 1) k * 1) :=
          mul_le_mul hw1 h2 (norm_nonneg _) zero_le_one
      _ = _ := by ring
  -- `ρ_N + Γ_{N+1} = Σ_{b+1 < m ≤ N+1} Γ_m ≤ µ_{b+1}/4`
  have hρ : P.rho (b + 1) k + P.Γ (N + 1) ≤ P.μ (b + 1) / 4 := by
    have h := P.sum_Γ b (k + 1)
    rw [Finset.sum_range_succ] at h
    have e : ∑ j ∈ Finset.range k, P.Γ (b + 2 + j) = P.rho (b + 1) k := rfl
    rw [e, show b + 2 + k = N + 1 by rw [hN]; ring] at h
    exact h
  have h0 := horth (X ^ 2 * p)
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm ⟪ζ, (aeval T (X ^ 2 * p) - Ah) ξ⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪ζ - J N w, Ah ξ⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪J N w, Ah (ξ - J N v)⟫_ℂ
  have r4 := Complex.abs_re_le_norm ⟪w, (A' - P.Cop (b + 1) k A) v⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

omit [CompleteSpace H] in
private theorem aeval_mem (T : H →L[ℂ] H) (M : Submodule ℂ H) (hinv : ∀ x ∈ M, T x ∈ M)
    (p : ℂ[X]) (x : H) (hx : x ∈ M) : aeval T p x ∈ M := by
  have hpow : ∀ j : ℕ, (T ^ j) x ∈ M := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ']
      exact hinv _ ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact M.add_mem hp hq
  | monomial j a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact M.smul_mem a (hpow j)

omit [CompleteSpace H] in
private theorem exists_unit (M : Submodule ℂ H) (h : M ≠ ⊥) : ∃ x ∈ M, ‖x‖ = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hx, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

/-- Theorem 5.2, first assertion, in the form of `lean/Minimal/`: every closed subspace invariant
under the limit operator of a tower is $`\{0\}` or $`H`. Only (T1)–(T4) are used. -/
theorem no_invariant_subspace (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, P.limitOp J hJ x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  have : CompleteSpace M := hM.completeSpace_coe
  have horth : Mᗮ ≠ ⊥ := fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨ξ, hξM, hξ⟩ := exists_unit M hbot
  obtain ⟨ζ, hζM, hζ⟩ := exists_unit Mᗮ horth
  have hq : ∀ q : ℂ[X], ⟪ζ, aeval (P.limitOp J hJ) q ξ⟫_ℂ = 0 := fun q =>
    Submodule.inner_left_of_mem_orthogonal (aeval_mem _ M hinv q ξ hξM) hζM
  have h1 := P.proj_tendsto J hJ ξ
  have h2 := P.proj_tendsto J hJ ζ
  obtain ⟨b, hb⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))).exists
  have hμ := P.μ_pos b
  have hshift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => ‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖)
      atTop (𝓝 0) := by
    have := (h1.comp hshift).add (h2.comp hshift)
    simpa [Function.comp_def] using this
  have h4 := ge_of_tendsto' h3 fun k => P.limit_step J hJ ξ ζ hξ hζ hq b hb.1.le hb.2.le k
  linarith

/-- Theorem 5.2, first assertion: the limit operator of a tower has trivial lattice,
$`\operatorname{Lat}(T) = \{\{0\}, H\}`. -/
theorem thm_tower : Ltriv (P.limitOp J hJ) := by
  ext M
  constructor
  · rintro ⟨hM, hinv⟩
    exact P.no_invariant_subspace J hJ M hM fun x hx => hinv ⟨x, hx, rfl⟩
  · rintro (rfl | rfl)
    · refine ⟨isClosed_singleton, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      simp [hx]
    · exact ⟨isClosed_univ, fun _ _ => trivial⟩

/-- Theorem 5.2, second assertion: the limit operator of a fast tower is quasinilpotent, since by
(5.1) and (T5)
$$`\|T^{d_n}\| = \|T^{d_n} - \widehat t_n^{\,d_n}\| \le d_n\|T - \widehat t_n\| \le 2d_n\tau_{n+1} \le 2^{-nd_n}.` -/
theorem thm_tower_fast (h5 : P.T5) : Quasinilpotent (P.limitOp J hJ) := by
  refine Quasinilpotent.of_forall_exists_pow_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨P.d n, P.d_pos n, ?_⟩
  have h1 := norm_pow_sub_pow_le (P.norm_limitOp_le J hJ) (P.norm_hat_t_le J hJ n) (P.d n)
  rw [P.hat_t_pow J hJ n, sub_zero, one_pow, mul_one] at h1
  have h2 := P.norm_limitOp_sub_hat_le J hJ n
  have h3 : (P.d n : ℝ) * ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖ ≤ (2 : ℝ)⁻¹ ^ (n * P.d n) := by
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (P.d n))
    linarith [h5 n]
  refine h1.trans (h3.trans ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hn.le _

/-- *The tower theorem \[Bad26a, Theorems 7.3 and 8.3\], \[Bad26b, Lemma 2.3\].* Let $`T` be the limit
operator of a tower. Then $`\operatorname{Lat}(T)=\{\{0\},H\}`. If the tower is fast, then $`T` is
quasinilpotent. -/
@[blueprint "thm:tower", paper_env theorem "5.2"]
theorem tower_theorem : Ltriv (P.limitOp J hJ) ∧ (P.T5 → Quasinilpotent (P.limitOp J hJ)) :=
  ⟨P.thm_tower J hJ, P.thm_tower_fast J hJ⟩

end Tower

end ConvexISP
