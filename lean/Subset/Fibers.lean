import Subset.LimitOp

/-!
# Random paths and the tree replacement

The finite-dimensional part of the proof of the universal cyclicity proposition
(Proposition 5.5, `prop:universal-cyclicity`, `overleaf/subset.tex` §5.d): random paths and the tree
replacement.

The definitions and proofs adapt those of `Minimal/Tower.lean` to {name}`Subset.Tower`. The
expectation over the paths
$`\omega = (\omega_{n_0+1}, \dots, \omega_{N-1})` is the normalized sum over `Fin k → Bool`
(`true ↦ +`, `false ↦ -`).

* `Tower.Ws b k s`: $`W_{\omega} : K_{b+k} \to K_b`;
* `Tower.sep n A₊ A₋`: $`\mathcal C_n(A_+, A_-) = \tfrac12 \sum_s (W_n^s)^\dagger A_s W_n^s`;
* `Tower.Cop b k A`: the operator $`C = \mathbb E[W_{\omega}^\dagger A_{\omega} W_{\omega}]`
  obtained by applying $`\mathcal C` along the tree;
* `Tower.splitting`: "one polynomial for all paths", by (T4);
* `Tower.fibers`: "random paths": $`\operatorname{Re}\langle C v, w\rangle \ge \mu/2`, by (T3) and
  (T5).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Tower

variable (𝔗 : Tower)

theorem zero_mem_tests (n : ℕ) : (0 : ℂ[X]) ∈ 𝔗.tests n := by
  refine ⟨dvd_zero _, ?_, ?_, ?_⟩
  · rw [natDegree_zero]; exact 𝔗.d_pos n
  · rw [l1_zero]; exact (𝔗.θ_pos n).le
  · simp

/-- The operators $`g(T_n)`, $`g \in \mathcal T_n`. -/
def cls (n : ℕ) : Set (𝔗.K n →L[ℂ] 𝔗.K n) := (fun g => aeval (𝔗.T n) g) '' 𝔗.tests n

theorem zero_mem_cls (n : ℕ) : (0 : 𝔗.K n →L[ℂ] 𝔗.K n) ∈ 𝔗.cls n :=
  ⟨0, 𝔗.zero_mem_tests n, by simp⟩

/-- $`V_{b+k,b}`. -/
abbrev up (b k : ℕ) : 𝔗.K b →ₗᵢ[ℂ] 𝔗.K (b + k) := upV 𝔗.V b k

/-- $`W_n^\pm` according to a sign: `true ↦ W⁺`, `false ↦ W⁻`. -/
def W (n : ℕ) : Bool → (𝔗.K (n + 1) →L[ℂ] 𝔗.K n)
  | true => 𝔗.Wp n
  | false => 𝔗.Wm n

theorem Wp_V_apply (n : ℕ) (b : 𝔗.K n) : 𝔗.Wp n (𝔗.V n b) = b :=
  DFunLike.congr_fun (𝔗.Wp_V n) b

theorem Wm_V_apply (n : ℕ) (b : 𝔗.K n) : 𝔗.Wm n (𝔗.V n b) = b :=
  DFunLike.congr_fun (𝔗.Wm_V n) b

theorem W_V (n : ℕ) (c : Bool) (b : 𝔗.K n) : 𝔗.W n c (𝔗.V n b) = b := by
  cases c
  · exact 𝔗.Wm_V_apply n b
  · exact 𝔗.Wp_V_apply n b

/-- $`W_{\omega} = W_b^{\omega_b} \cdots W_{b+k-1}^{\omega_{b+k-1}} : K_{b+k} \to K_b` for a string
of signs. -/
def Ws (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (𝔗.K (b + k) →L[ℂ] 𝔗.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Ws b k (Fin.tail s) ∘L 𝔗.W (b + k) (s 0)

theorem Ws_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Ws b (k + 1) s v = 𝔗.Ws b k (Fin.tail s) (𝔗.W (b + k) (s 0) v) := rfl

theorem Ws_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Ws b (k + 1) (Fin.cons c s) v = 𝔗.Ws b k s (𝔗.W (b + k) c v) := by
  rw [Ws_succ_apply, Fin.tail_cons, Fin.cons_zero]

/-- $`W_{\omega} V_{b+k,b} = I`, by (T3). -/
theorem Ws_up (b k : ℕ) (s : Fin k → Bool) (a : 𝔗.K b) : 𝔗.Ws b k s (𝔗.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Ws_succ_apply]
    change 𝔗.Ws b k (Fin.tail s) (𝔗.W (b + k) (s 0) (𝔗.V (b + k) (𝔗.up b k a))) = a
    rw [W_V, ih]

/-- $`\mathbb E \|W_{\omega} z\|^2 \le \|z\|^2`: (T3), conditioning successively on the signs. -/
theorem sum_norm_sq_Ws_le (b k : ℕ) (u : 𝔗.K (b + k)) :
    ∑ s : Fin k → Bool, ‖𝔗.Ws b k s u‖ ^ 2 ≤ 2 ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero => simp [Ws]
  | succ k ih =>
    rw [IspMinimal.Tower.sum_cons]
    simp only [Ws_cons_apply, W]
    have h1 := ih (𝔗.Wp (b + k) u)
    have h2 := ih (𝔗.Wm (b + k) u)
    have h3 := 𝔗.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

/-- $`\|W_n^-\| \le \sqrt 2`, by (T3). -/
theorem norm_Wm_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Wm n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Wm n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Wp n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- $`\|W_n^+\| \le \sqrt 2`, by (T3). -/
theorem norm_Wp_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Wp n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Wp n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Wm n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-! ## The operation $`\mathcal C_n` -/

/-- $`\mathcal C_n(A_+, A_-) = \tfrac12 \sum_{s=\pm} (W_n^s)^\dagger A_s W_n^s`. -/
def sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (adjoint (𝔗.Wp n) ∘L Bp ∘L 𝔗.Wp n + adjoint (𝔗.Wm n) ∘L Bm ∘L 𝔗.Wm n)

theorem inner_sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.sep n Bp Bm v⟫_ℂ = (⟪𝔗.Wp n w, Bp (𝔗.Wp n v)⟫_ℂ + ⟪𝔗.Wm n w, Bm (𝔗.Wm n v)⟫_ℂ) / 2 := by
  simp only [sep, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem sep_sub (n : ℕ) (Bp Bm Cp Cm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.sep n Bp Bm - 𝔗.sep n Cp Cm = 𝔗.sep n (Bp - Cp) (Bm - Cm) := by
  simp only [sep, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ← smul_sub]
  congr 1
  abel

private theorem cs2 {a1 a2 b1 b2 A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ B ^ 2) :
    a1 * b1 + a2 * b2 ≤ A * B := by
  have h3 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h4 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h5 : (a1 * b1 + a2 * b2) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; exact h3.trans h4
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h5 (mul_nonneg hA hB))

theorem inner_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M)
    (v w : 𝔗.K (n + 1)) : ‖⟪w, 𝔗.sep n Bp Bm v⟫_ℂ‖ ≤ M * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  rw [inner_sep, norm_div, Complex.norm_ofNat]
  have e1 : ‖⟪𝔗.Wp n w, Bp (𝔗.Wp n v)⟫_ℂ‖ ≤ ‖𝔗.Wp n w‖ * (M * ‖𝔗.Wp n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bp.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  have e2 : ‖⟪𝔗.Wm n w, Bm (𝔗.Wm n v)⟫_ℂ‖ ≤ ‖𝔗.Wm n w‖ * (M * ‖𝔗.Wm n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))
  have e3 := norm_add_le ⟪𝔗.Wp n w, Bp (𝔗.Wp n v)⟫_ℂ ⟪𝔗.Wm n w, Bm (𝔗.Wm n v)⟫_ℂ
  have hv := 𝔗.pyth n v
  have hw := 𝔗.pyth n w
  have key : ‖𝔗.Wp n w‖ * ‖𝔗.Wp n v‖ + ‖𝔗.Wm n w‖ * ‖𝔗.Wm n v‖ ≤
      (Real.sqrt 2 * ‖w‖) * (Real.sqrt 2 * ‖v‖) :=
    cs2 (by positivity) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key' : M * (‖𝔗.Wp n w‖ * ‖𝔗.Wp n v‖ + ‖𝔗.Wm n w‖ * ‖𝔗.Wm n v‖) ≤ M * (2 * ‖w‖ * ‖v‖) := by
    refine mul_le_mul_of_nonneg_left (key.trans_eq ?_) hM
    rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖v‖) = (Real.sqrt 2 * Real.sqrt 2) * ‖w‖ * ‖v‖ by ring,
      hsq]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- $`\mathcal C_n` is contractive: if each $`A_s` has norm at most $`\sigma`, so has
$`\mathcal C_n(A_+, A_-)`. -/
theorem norm_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) :
    ‖𝔗.sep n Bp Bm‖ ≤ M :=
  IspMinimal.Tower.opNorm_le_of_inner_le _ ((norm_nonneg _).trans hp) (𝔗.inner_sep_le n Bp Bm hp hm)

/-- (T4) in operator form. -/
theorem split_op (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (hAp : Ap ∈ 𝔗.cls n) (hAm : Am ∈ 𝔗.cls n) :
    ∃ G ∈ 𝔗.cls (n + 1), ‖G - 𝔗.sep n Ap Am‖ ≤ 𝔗.ν (n + 1) := by
  obtain ⟨pp, hpp, rfl⟩ := hAp
  obtain ⟨pm, hpm, rfl⟩ := hAm
  obtain ⟨g, hg, h⟩ := 𝔗.split n pp hpp pm hpm
  exact ⟨_, ⟨g, hg, rfl⟩, h⟩

/-- The operator $`C = \mathbb E[W_{\omega}^\dagger A_{\omega} W_{\omega}]` on $`K_{b+k}`, for a
family $`(A_{\omega})` of operators on $`K_b`: apply $`\mathcal C_b` to the pairs of paths which
differ only in the first sign, then $`\mathcal C_{b+1}`, and so on. -/
def Cop (b : ℕ) : ∀ k : ℕ, ((Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) → (𝔗.K (b + k) →L[ℂ] 𝔗.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => 𝔗.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

theorem inner_Cop (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) (v w : 𝔗.K (b + k)) :
    ⟪w, 𝔗.Cop b k A v⟫_ℂ = (∑ s, ⟪𝔗.Ws b k s w, A s (𝔗.Ws b k s v)⟫_ℂ) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Ws, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (𝔗.inner_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, IspMinimal.Tower.sum_cons]
    simp only [Ws_cons_apply, W]
    rw [pow_succ]
    field_simp

/-- The accumulated error $`\sum_{j<k} \nu_{b+1+j}` of (T4) from level $`b` to level $`b + k`. -/
def νSum (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 𝔗.ν (b + 1 + j)

theorem νSum_succ (b k : ℕ) : 𝔗.νSum b (k + 1) = 𝔗.νSum b k + 𝔗.ν (b + k + 1) := by
  rw [νSum, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

/-- $`\sum_{j = n_0+2}^{N} \nu_j \le \mu_{n_0+1}/4` for $`n_0 \equiv 0 \bmod 3`. -/
theorem νSum_le (n₀ k : ℕ) (h : n₀ % 3 = 0) : 𝔗.νSum (n₀ + 1) k ≤ 𝔗.μ (n₀ + 1) / 4 := by
  have := 𝔗.sum_ν_le n₀ h (n₀ + 2 + k)
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  exact this

/-- _One polynomial for all paths._ For tests $`p_{\omega} \in \mathcal T_b` at the leaves there is
a test $`q \in \mathcal T_{b+k}` with $`\|q(T_{b+k}) - C\| \le \sum_{j<k} \nu_{b+1+j}`. -/
theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (hA : ∀ s, A s ∈ 𝔗.cls b) :
    ∃ A' ∈ 𝔗.cls (b + k), ‖A' - 𝔗.Cop b k A‖ ≤ 𝔗.νSum b k := by
  induction k with
  | zero =>
    exact ⟨A Fin.elim0, hA _, by simp [Cop, νSum]⟩
  | succ k ih =>
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun s => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun s => hA _)
    obtain ⟨G, hG, hG'⟩ := 𝔗.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    have h1 : ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ ≤ 𝔗.νSum b k := by
      simp only [Cop]
      rw [sep_sub]
      exact 𝔗.norm_sep_le _ _ _ hp hm
    rw [νSum_succ]
    calc ‖G - 𝔗.Cop b (k + 1) A‖
        = ‖(G - 𝔗.sep (b + k) Ap Am) + (𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - 𝔗.sep (b + k) Ap Am‖ + ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ := norm_add_le _ _
      _ ≤ 𝔗.ν (b + k + 1) + 𝔗.νSum b k := add_le_add hG' h1
      _ = 𝔗.νSum b k + 𝔗.ν (b + k + 1) := add_comm _ _

/-! ## Random paths -/

private theorem sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- _Random paths._ Let $`b = n_0 \equiv 0 \bmod 3`, $`N = n_0 + 1 + k`, $`a, a' \in K_{n_0}` with
$`7/8 \le \|a\|, \|a'\| \le 1`, and $`v, w \in K_N` with
$`\|v - V_{N,n_0} a\|, \|w - V_{N,n_0} a'\| \le 1/8`. Then there are tests
$`p_{\omega} \in \mathcal T_{n_0+1}` such that
$`C = \mathbb E[W_{\omega}^\dagger p_{\omega}(T_{n_0+1}) W_{\omega}]` satisfies
$`\operatorname{Re}\langle C v, w\rangle \ge \mu_{n_0+1}/2`.

With probability at least $`1/2` the path is good
($`\|W_{\omega} v - V a\|, \|W_{\omega} w - V a'\| < 1/4`); the two Chebyshev estimates
$`\mathbb P\{\|W_{\omega} v - V a\| \ge 1/4\} \le 16 \cdot \mathbb E\|W_{\omega} (v - V_{N,n_0} a)\|^2 \le 1/4`
are used here in the integrated form
$`\operatorname{Re}\langle p_{\omega} W_{\omega} v, W_{\omega} w\rangle \ge \mu (1 - 16\|W_{\omega} v - V a\|^2 - 16\|W_{\omega} w - V a'\|^2)`. -/
theorem fibers (b k : ℕ) (hb : b % 3 = 0) (a0 b0 : 𝔗.K b) (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖) (v w : 𝔗.K (b + 1 + k))
    (hv : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 8) (hw : ‖w - 𝔗.up (b + 1) k (𝔗.V b b0)‖ ≤ 1 / 8) :
    ∃ A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)),
      (∀ s, A s ∈ 𝔗.cls (b + 1)) ∧ 𝔗.μ (b + 1) / 2 ≤ (⟪w, 𝔗.Cop (b + 1) k A v⟫_ℂ).re := by
  classical
  set a := 𝔗.V b a0 with ha_def
  set bb := 𝔗.V b b0 with hb_def
  set μ := 𝔗.μ (b + 1) with hμ_def
  have hμ : 0 < μ := 𝔗.μ_pos b hb
  have hna : ‖a‖ = ‖a0‖ := (𝔗.V b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (𝔗.V b).norm_map b0
  -- the good paths
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖𝔗.Ws (b + 1) k s v - a‖ < 1 / 4 ∧ ‖𝔗.Ws (b + 1) k s w - bb‖ < 1 / 4
  -- (T5) on a good path
  have hgood : ∀ s, good s → ∃ As ∈ 𝔗.cls (b + 1),
      μ ≤ (⟪𝔗.Ws (b + 1) k s w, As (𝔗.Ws (b + 1) k s v)⟫_ℂ).re := by
    rintro s ⟨h1, h2⟩
    suffices hs : ‖𝔗.Ws (b + 1) k s v‖ ≤ 2 ∧ ‖𝔗.Ws (b + 1) k s w‖ ≤ 2 ∧
        1 / 2 ≤ ‖𝔗.Wm b (𝔗.Ws (b + 1) k s v)‖ ∧ 1 / 2 ≤ ‖𝔗.Wp b (𝔗.Ws (b + 1) k s w)‖ by
      obtain ⟨g, hg, hgμ⟩ := 𝔗.reach b hb _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      exact ⟨_, ⟨g, hg, rfl⟩, hgμ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := norm_le_norm_add_norm_sub' (𝔗.Ws (b + 1) k s v) a
      linarith
    · have := norm_le_norm_add_norm_sub' (𝔗.Ws (b + 1) k s w) bb
      linarith
    · have e1 : 𝔗.Wm b (𝔗.Ws (b + 1) k s v) = a0 + 𝔗.Wm b (𝔗.Ws (b + 1) k s v - a) := by
        rw [map_sub, ha_def, 𝔗.Wm_V_apply]; abel
      have e2 := 𝔗.norm_Wm_le b (𝔗.Ws (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(𝔗.Wm b (𝔗.Ws (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
    · have e1 : 𝔗.Wp b (𝔗.Ws (b + 1) k s w) = b0 + 𝔗.Wp b (𝔗.Ws (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, 𝔗.Wp_V_apply]; abel
      have e2 := 𝔗.norm_Wp_le b (𝔗.Ws (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(𝔗.Wp b (𝔗.Ws (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  -- `p_ω = 0` on the other paths
  let A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ 𝔗.cls (b + 1) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact 𝔗.zero_mem_cls _
  refine ⟨A, hA, ?_⟩
  have hpt : ∀ s, μ * (1 - 16 * ‖𝔗.Ws (b + 1) k s v - a‖ ^ 2 - 16 * ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 2)
      ≤ (⟪𝔗.Ws (b + 1) k s w, A s (𝔗.Ws (b + 1) k s v)⟫_ℂ).re := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith [sq_nonneg ‖𝔗.Ws (b + 1) k s v - a‖, sq_nonneg ‖𝔗.Ws (b + 1) k s w - bb‖]
    · simp only [A, h, ↓reduceDIte, zero_apply, inner_zero_right, Complex.zero_re]
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Ws (b + 1) k s v - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Ws (b + 1) k s w - bb‖]
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Ws (b + 1) k s v - a‖]
  have hva : ∑ s : Fin k → Bool, ‖𝔗.Ws (b + 1) k s v - a‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Ws (b + 1) k s v - a = 𝔗.Ws (b + 1) k s (v - 𝔗.up (b + 1) k a) := by
      intro s; rw [map_sub, Ws_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Ws_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  have hwb : ∑ s : Fin k → Bool, ‖𝔗.Ws (b + 1) k s w - bb‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Ws (b + 1) k s w - bb = 𝔗.Ws (b + 1) k s (w - 𝔗.up (b + 1) k bb) := by
      intro s; rw [map_sub, Ws_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Ws_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  rw [inner_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (⟪𝔗.Ws (b + 1) k s w, A s (𝔗.Ws (b + 1) k s v)⟫_ℂ).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

end Subset
