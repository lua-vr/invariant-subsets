import Subset.Fibers

/-!
# Universal cyclicity

Universal cyclicity (Proposition 5.5, `prop:universal-cyclicity`, `overleaf/subset.tex` §5.d).

* `Tower.IsLimitOp.limit_step`: the estimate of "Passage to $`T`":
  $`\operatorname{Re}\langle q_N(T) x, y\rangle \ge \mu/4 - \tilde{\eta}_N - 3(\|(I - P_N)x\| + \|(I - P_N)y\|)`;
* `Tower.IsLimitOp.exists_re_pos`: the first assertion of the proposition;
* `Tower.IsLimitOp.universal_cyclicity` : the proposition, with its consequences.

$`\operatorname{Re}\langle q(T)x, y\rangle` (linear in the first variable) is
$`\operatorname{Re}\langle y, q(T) x\rangle`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj norm_proj_eq)

/-! ## Consequences of the matrix-coefficient statement, for a general operator -/

section Consequences

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_normalize (x : H) (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

omit [CompleteSpace H] in
theorem exists_inner_ne_zero_of_pos (A : H →L[ℂ] H)
    (hpos : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∃ q : ℂ[X], 0 < (⟪y, aeval A q x⟫_ℂ).re)
    (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ p : ℂ[X], ⟪y, aeval A p x⟫_ℂ ≠ 0 := by
  obtain ⟨q, hq⟩ := hpos _ _ (norm_normalize x hx) (norm_normalize y hy)
  refine ⟨q, fun h => ?_⟩
  rw [map_smul, inner_smul_left, inner_smul_right, h, mul_zero, mul_zero, Complex.zero_re] at hq
  exact lt_irrefl _ hq

/-- If for all unit vectors $`x, y` some $`\operatorname{Re}\langle q(A)x, y\rangle` is positive,
then every non-zero vector is cyclic for $`A`: a unit vector $`y` orthogonal to all $`p(A)x` would
contradict the hypothesis. -/
theorem dense_of_pos (A : H →L[ℂ] H)
    (hpos : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∃ q : ℂ[X], 0 < (⟪y, aeval A q x⟫_ℂ).re)
    (x : H) (hx : x ≠ 0) : Dense (Set.range fun p : ℂ[X] => aeval A p x) := by
  let M :=
    LinearMap.range ((ContinuousLinearMap.apply ℂ H x).toLinearMap ∘ₗ (aeval A).toLinearMap)
  have hM : Dense (M : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    by_contra hy0
    obtain ⟨p, hp⟩ := exists_inner_ne_zero_of_pos A hpos x y hx hy0
    exact hp ((Submodule.mem_orthogonal' M y).1 hy _ ⟨p, rfl⟩)
  refine hM.mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p, rfl⟩

omit [CompleteSpace H] in
theorem aeval_apply_of_eigen (A : H →L[ℂ] H) (μ : ℂ) (x : H) (h : A x = μ • x) (p : ℂ[X]) :
    aeval A p x = eval μ p • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply, eval_add, add_smul, hp, hq]
  | monomial n a =>
    have hk : ∀ k : ℕ, (A ^ k) x = μ ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, ← pow_succ']
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, hk, smul_smul]

omit [CompleteSpace H] in
/-- Under the same hypothesis $`A` has no eigenvalue, if every vector of $`H` has a non-zero
orthogonal vector ($`\dim H \ge 2`): an eigenvector would span an invariant line. -/
theorem no_eigen_of_pos (A : H →L[ℂ] H)
    (hpos : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∃ q : ℂ[X], 0 < (⟪y, aeval A q x⟫_ℂ).re)
    (hH : ∀ x : H, ∃ y : H, y ≠ 0 ∧ ⟪y, x⟫_ℂ = 0) (μ : ℂ) (x : H) (h : A x = μ • x) : x = 0 := by
  by_contra hx
  obtain ⟨y, hy, hyx⟩ := hH x
  obtain ⟨p, hp⟩ := exists_inner_ne_zero_of_pos A hpos x y hx hy
  have hpx := aeval_apply_of_eigen A μ x h p
  exact hp (by rw [hpx, inner_smul_right, hyx, mul_zero])

end Consequences

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- For a test $`q \in \mathcal T_N`: $`\|q(T)\| \le 3`, by (5.6), since $`\deg q < d_N` and
$`|q|_1 \le 1`. -/
theorem IsLimitOp.norm_test_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (N : ℕ) (q : ℂ[X])
    (hq : q ∈ 𝔗.tests N) : ‖aeval T q‖ ≤ 3 := by
  obtain ⟨-, hqd, hql, hqn⟩ := hq
  have h1 := hT.transfer_norm hι N q hqd.le
  have hl1 : l1 q ≤ 1 := hql.trans (𝔗.θ_le N)
  have h2 : (1 + 𝔗.τ N) * l1 q ≤ 2 := by
    have := 𝔗.τ_le N; have := 𝔗.τ_pos N; have := l1_nonneg q
    nlinarith
  have h3 : 𝔗.ηTail N * l1 q ≤ 1 := by
    have := 𝔗.ηTail_le_one N; have := 𝔗.ηTail_nonneg N; have := l1_nonneg q
    nlinarith
  have h4 : max ‖aeval (𝔗.T N) q‖ ((1 + 𝔗.τ N) * l1 q) ≤ 2 := max_le (by linarith) h2
  linarith

/-- The proof of `prop:universal-cyclicity` up to the last display: for unit vectors $`x, y`, a
coarse level $`n_0 \equiv 0 \bmod 3` with $`\|(I - P_{n_0})x\|, \|(I - P_{n_0})y\| \le 1/8`, and
$`N = n_0 + 1 + k`, there is a test $`q_N \in \mathcal T_N` with
$`\operatorname{Re}\langle q_N(T)x, y\rangle \ge \mu_{n_0+1}/4 - \tilde{\eta}_N - 3(\|(I - P_N)x\| + \|(I - P_N)y\|)`. -/
theorem IsLimitOp.limit_step (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (b : ℕ) (hb3 : b % 3 = 0)
    (hb1 : ‖x - proj (ι b) x‖ ≤ 1 / 8) (hb2 : ‖y - proj (ι b) y‖ ≤ 1 / 8) (k : ℕ) :
    ∃ q ∈ 𝔗.tests (b + 1 + k),
      𝔗.μ (b + 1) / 4 - 𝔗.ηTail (b + 1 + k)
        - 3 * (‖x - proj (ι (b + 1 + k)) x‖ + ‖y - proj (ι (b + 1 + k)) y‖)
        ≤ (⟪y, aeval T q x⟫_ℂ).re := by
  -- a = ι_{n₀}† x, a' = ι_{n₀}† y : 7/8 ≤ ‖a‖ ≤ 1
  have ha1 : ‖adj (ι b) x‖ ≤ 1 := (norm_adj_le (ι b) x).trans hx.le
  have hb1' : ‖adj (ι b) y‖ ≤ 1 := (norm_adj_le (ι b) y).trans hy.le
  have ha2 : 7 / 8 ≤ ‖adj (ι b) x‖ := by
    have := norm_sub_norm_le x (x - proj (ι b) x)
    rw [sub_sub_cancel, norm_proj_eq, hx] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖adj (ι b) y‖ := by
    have := norm_sub_norm_le y (y - proj (ι b) y)
    rw [sub_sub_cancel, norm_proj_eq, hy] at this
    linarith
  -- v = ι_N† x, w = ι_N† y
  have hv1 : ‖adj (ι (b + 1 + k)) x‖ ≤ 1 := (norm_adj_le _ x).trans hx.le
  have hw1 : ‖adj (ι (b + 1 + k)) y‖ ≤ 1 := (norm_adj_le _ y).trans hy.le
  have hup : ∀ z : H, adj (ι (b + 1 + k)) (proj (ι b) z) =
      𝔗.up (b + 1) k (𝔗.V b (adj (ι b) z)) := by
    intro z
    rw [proj, ← hι.comp b, adj_J_upV hι (b + 1) k]
  have hva : ‖adj (ι (b + 1 + k)) x - 𝔗.up (b + 1) k (𝔗.V b (adj (ι b) x))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖adj (ι (b + 1 + k)) y - 𝔗.up (b + 1) k (𝔗.V b (adj (ι b) y))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  -- random paths, then one polynomial for all paths
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k hb3 _ _ ha1 ha2 hb1' hb2' _ _ hva hwb
  obtain ⟨A', ⟨q, hq, rfl⟩, hAC⟩ := 𝔗.splitting (b + 1) k A hA
  refine ⟨q, hq, ?_⟩
  have hqT : ‖aeval T q‖ ≤ 3 := hT.norm_test_le hι _ q hq
  have hl1 : l1 q ≤ 1 := hq.2.2.1.trans (𝔗.θ_le _)
  have hinter := hT.transfer_apply hι (b + 1 + k) q hq.2.1.le (adj (ι (b + 1 + k)) x)
  set N := b + 1 + k
  set v := adj (ι N) x
  set w := adj (ι N) y
  set A' := aeval (𝔗.T N) q
  have hid : ⟪y, aeval T q x⟫_ℂ =
      ⟪y - ι N w, aeval T q x⟫_ℂ + ⟪ι N w, aeval T q (x - ι N v)⟫_ℂ +
      ⟪ι N w, aeval T q (ι N v) - ι N (A' v)⟫_ℂ +
      ⟪w, (A' - 𝔗.Cop (b + 1) k A) v⟫_ℂ + ⟪w, 𝔗.Cop (b + 1) k A v⟫_ℂ := by
    rw [sub_apply, inner_sub_right (𝕜 := ℂ) w, ← (ι N).inner_map_map w (A' v)]
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  have e1 : ‖⟪y - ι N w, aeval T q x⟫_ℂ‖ ≤ ‖y - proj (ι N) y‖ * 3 := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := (aeval T q).le_of_opNorm_le hqT x
    rwa [hx, mul_one] at this
  have e2 : ‖⟪ι N w, aeval T q (x - ι N v)⟫_ℂ‖ ≤ 1 * (3 * ‖x - proj (ι N) x‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(ι _).norm_map]; exact hw1
    · exact (aeval T q).le_of_opNorm_le hqT _
  have e3 : ‖⟪ι N w, aeval T q (ι N v) - ι N (A' v)⟫_ℂ‖ ≤ 1 * (𝔗.ηTail N * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(ι _).norm_map]; exact hw1
    · refine hinter.trans ?_
      calc 𝔗.ηTail N * l1 q * ‖v‖ ≤ 𝔗.ηTail N * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hl1 (𝔗.ηTail_nonneg N)) hv1 (norm_nonneg _)
              (by have := 𝔗.ηTail_nonneg N; linarith)
        _ = 𝔗.ηTail N * 1 := by ring
  have hρ : 𝔗.νSum (b + 1) k ≤ 𝔗.μ (b + 1) / 4 := 𝔗.νSum_le b k hb3
  have e4 : ‖⟪w, (A' - 𝔗.Cop (b + 1) k A) v⟫_ℂ‖ ≤ 1 * (𝔗.νSum (b + 1) k * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hw1 ?_ (norm_nonneg _) zero_le_one)
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  rw [hid, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
  have r1 := Complex.abs_re_le_norm ⟪y - ι N w, aeval T q x⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪ι N w, aeval T q (x - ι N v)⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪ι N w, aeval T q (ι N v) - ι N (A' v)⟫_ℂ
  have r4 := Complex.abs_re_le_norm ⟪w, (A' - 𝔗.Cop (b + 1) k A) v⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

/-- *Universal cyclicity* (`prop:universal-cyclicity`), first assertion: for all unit vectors
$`x, y \in H` there is a polynomial $`q` with $`\operatorname{Re}\langle q(T)x, y\rangle > 0`. -/
theorem IsLimitOp.exists_re_pos (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ q : ℂ[X], 0 < (⟪y, aeval T q x⟫_ℂ).re := by
  have h1 := Hyp.proj_tendsto hι x
  have h2 := Hyp.proj_tendsto hι y
  obtain ⟨N0, hN0⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))).exists_forall_of_atTop
  have hb := hN0 (3 * N0) (by omega)
  have hμ := 𝔗.μ_pos (3 * N0 + 1)
  have hshift : Tendsto (fun k : ℕ => 3 * N0 + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => 𝔗.ηTail (3 * N0 + 1 + k) + 3 * (‖x - proj (ι (3 * N0 + 1 + k)) x‖ +
      ‖y - proj (ι (3 * N0 + 1 + k)) y‖)) atTop (𝓝 0) := by
    have h := (𝔗.ηTail_tendsto.comp hshift).add
      (((h1.comp hshift).add (h2.comp hshift)).const_mul 3)
    simp only [add_zero, mul_zero] at h
    exact h
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds (by linarith : (0:ℝ) < 𝔗.μ (3 * N0 + 1) / 4))).exists
  obtain ⟨q, -, hq⟩ := hT.limit_step hι x y hx hy (3 * N0) (by omega) hb.1.le hb.2.le k
  exact ⟨q, by linarith⟩

/-- Every vector of $`H` has a non-zero orthogonal vector (as $`\dim K_1 \ge 2`). -/
theorem exists_orthogonal (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (x : H) : ∃ y : H, y ≠ 0 ∧ ⟪y, x⟫_ℂ = 0 := by
  let f : 𝔗.K 1 →ₗ[ℂ] ℂ := (innerₛₗ ℂ x).comp (ι 1).toLinearMap
  have hlt : finrank ℂ ℂ < finrank ℂ (𝔗.K 1) := by
    rw [finrank_self]
    have h1 : 2 * finrank ℂ (𝔗.K 0) ≤ finrank ℂ (𝔗.K 1) := 𝔗.two_mul_d_le 0
    have h2 : 0 < finrank ℂ (𝔗.K 0) := 𝔗.d_pos 0
    omega
  have hker := f.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨ι 1 v, fun h => hv0 ((ι 1).injective (h.trans (map_zero _).symm)), ?_⟩
  have : ⟪x, ι 1 v⟫_ℂ = 0 := hv
  rw [← inner_conj_symm, this, map_zero]

/-- *Universal cyclicity* (`prop:universal-cyclicity`). For all unit vectors $`x, y \in H` there is
a polynomial $`q` with $`\operatorname{Re}\langle q(T)x, y\rangle > 0`. Consequently every non-zero
vector of $`H` is cyclic for $`T` and for $`T^\dagger`, and neither $`T` nor $`T^\dagger` has an
eigenvalue. -/
theorem IsLimitOp.universal_cyclicity (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    (∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∃ q : ℂ[X], 0 < (⟪y, aeval T q x⟫_ℂ).re) ∧
    (∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x)) ∧
    (∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval (adjoint T) p x)) ∧
    (∀ (μ : ℂ) (x : H), T x = μ • x → x = 0) ∧
    (∀ (μ : ℂ) (x : H), adjoint T x = μ • x → x = 0) := by
  have hpos := hT.exists_re_pos hι
  have hpos' : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ q : ℂ[X], 0 < (⟪y, aeval (adjoint T) q x⟫_ℂ).re := by
    intro x y hx hy
    obtain ⟨q, hq⟩ := hpos y x hy hx
    refine ⟨q.map (starRingEnd ℂ), ?_⟩
    rw [aeval_adjoint, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      Complex.conj_re]
    exact hq
  exact ⟨hpos, dense_of_pos T hpos, dense_of_pos _ hpos',
    no_eigen_of_pos T hpos (exists_orthogonal ι), no_eigen_of_pos _ hpos' (exists_orthogonal ι)⟩

end Tower

end Subset
