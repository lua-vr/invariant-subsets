import Subset.SharpLimit
import Subset.TowerConstruction
import Subset.RatPoly

/-!
# Theorem A and Corollary B

Theorem A and Corollary B of `overleaf/subset.tex` (§1.a), with the proof of Theorem A from §5.g
(Completion of the construction).
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed)

section Embed

variable {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)} {ι : ∀ n, K n →ₗᵢ[ℂ] H}

/-- A uniformly bounded sequence of operators which converges on $`\bigcup_p \iota_p K_p` converges
strongly. -/
theorem tendsto_apply_of_isEmbed (hι : IsEmbed V ι) (B : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H) {R : ℝ}
    (hB : ∀ j, ‖B j‖ ≤ R)
    (h : ∀ p (v : K p), Tendsto (fun j => B j (ι p v)) atTop (𝓝 (A (ι p v)))) (x : H) :
    Tendsto (fun j => B j x) atTop (𝓝 (A x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := R + ‖A‖ + 1 with hC
  have hC0 : 0 < C := by have := norm_nonneg A; have := (norm_nonneg _).trans (hB 0); linarith
  obtain ⟨N, hN⟩ := hι.dense x (ε / (2 * C)) (by positivity)
  obtain ⟨v, hv⟩ := hN N le_rfl
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 (h N v) (ε / 2) (half_pos hε)
  refine ⟨J, fun j hj => ?_⟩
  have h1 := hJ j hj
  rw [dist_eq_norm] at h1 ⊢
  have e : B j x - A x = (B j - A) (x - ι N v) + (B j (ι N v) - A (ι N v)) := by
    simp only [sub_apply, map_sub]; abel
  have h2 : ‖(B j - A) (x - ι N v)‖ ≤ C * ‖x - ι N v‖ := by
    refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_sub_le _ _).trans ?_) _
    linarith [hB j]
  have h3 : C * ‖x - ι N v‖ ≤ ε / 2 := by
    calc C * ‖x - ι N v‖ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hv hC0.le
      _ = ε / 2 := by field_simp
  rw [e]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- $`\iota_p K_p \subseteq \iota_m K_m` for $`p \le m`. -/
theorem exists_apply_eq_of_isEmbed (hι : IsEmbed V ι) (p : ℕ) (v : K p) (m : ℕ) (hm : p ≤ m) :
    ∃ w : K m, ι m w = ι p v ∧ ‖w‖ = ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨w, hw, hwn⟩ := ih
    exact ⟨V m w, (hι.comp m w).trans hw, ((V m).norm_map w).trans hwn⟩

end Embed

/-- If every $`p(B)x` is a limit of vectors $`B^{k_j} x` and these $`p(B)x` are dense, then $`x` is
hypercyclic for $`B`. -/
theorem isHypercyclicVector_of_tendsto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (x : H) (hd : Dense (Set.range fun p : ℂ[X] => aeval B p x))
    (hp : ∀ p : ℂ[X], ∃ k : ℕ → ℕ, Tendsto (fun j => (B ^ k j) x) atTop (𝓝 (aeval B p x))) :
    IsHypercyclicVector B x := by
  rw [IsHypercyclicVector, Metric.dense_iff]
  intro y ε hε
  obtain ⟨_, hz, ⟨p, rfl⟩⟩ := Metric.dense_iff.1 hd y (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := hp p
  obtain ⟨j, hj⟩ := (hk.eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  refine ⟨_, ?_, ⟨k j, rfl⟩⟩
  rw [Metric.mem_ball] at hz ⊢
  simp only at hz
  linarith [dist_triangle ((B ^ k j) x) (aeval B p x) y]

/-- The lower bound for the norms in Theorem A: if $`T^{m_j} \to A` strongly and $`\|T^k\| \ge 1`
for all $`k`, then for every $`r < \max\{1, \|A\|\}`, eventually $`r < \|T^{m_j}\|`, since the norm
is lower semicontinuous for the strong operator topology. -/
theorem eventually_lt_norm_pow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (h1 : ∀ k : ℕ, 1 ≤ ‖T ^ k‖) {α : Type*} (m : α → ℕ) (l : Filter α)
    (A : H →L[ℂ] H) (hA : ∀ x, Tendsto (fun j => (T ^ m j) x) l (𝓝 (A x))) (r : ℝ)
    (hr : r < max 1 ‖A‖) : ∀ᶠ j in l, r < ‖T ^ m j‖ := by
  rcases lt_max_iff.1 hr with h | h
  · exact Eventually.of_forall fun j => h.trans_le (h1 _)
  · by_cases hr0 : 0 ≤ r
    · obtain ⟨x, hx⟩ := A.exists_mul_lt_of_lt_opNorm hr0 h
      have hx0 : 0 < ‖x‖ := by
        rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
        · rw [norm_eq_zero.1 h0.symm] at hx
          simp at hx
        · exact h0
      filter_upwards [(tendsto_order.1 (hA x).norm).1 _ hx] with j hj
      have := (T ^ m j).le_opNorm x
      by_contra hcon
      push Not at hcon
      nlinarith
    · exact Eventually.of_forall fun j => (lt_of_not_ge hr0).trans_le (norm_nonneg _)

/-- The remark after Theorem A: for an operator with $`\|T^k\| \ge 1` for all $`k` (every
hypercyclic operator, since then $`r(T) \ge 1`), if $`T^{m_j} \to A` strongly, then
$`\liminf_j \|T^{m_j}\| \ge \max\{1, \|A\|\}`. (The $`\liminf` is taken in $`[-\infty, \infty]`, so
that it is meaningful for unbounded sequences.) -/
theorem norm_lower {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H)
    (h1 : ∀ k : ℕ, 1 ≤ ‖T ^ k‖) (m : ℕ → ℕ) (A : H →L[ℂ] H)
    (hA : ∀ x, Tendsto (fun j => (T ^ m j) x) atTop (𝓝 (A x))) :
    ((max 1 ‖A‖ : ℝ) : EReal) ≤ liminf (fun j => ((‖T ^ m j‖ : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  induction c using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hc not_top_lt
  | coe r =>
    have ev : ∀ᶠ j in atTop, (r : EReal) ≤ ((‖T ^ m j‖ : ℝ) : EReal) := by
      filter_upwards [eventually_lt_norm_pow T h1 m atTop A hA r (EReal.coe_lt_coe_iff.1 hc)] with j hj
      exact EReal.coe_le_coe_iff.2 hj.le
    exact le_liminf_of_le (by isBoundedDefault) ev

namespace Tower

variable {𝔗 : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The powers of the limit operator (proof of Theorem A): if every polynomial with coefficients in
$`\mathbb Q + i\mathbb Q` is the target at infinitely many conversion levels and
$`\tau_n \le 1/(n+1)`, then for every $`A \in \mathcal A(T)` there are positive integers
$`k_1 < k_2 < \cdots` with $`T^{k_j} \to A` strongly-\* and $`\|T^{k_j}\| \to \max\{1, \|A\|\}`;
here $`k_j = c_{n_j}` for conversion levels $`n_j` with targets $`r_j`, $`\|r_j(T) - A\| < 1/j`. -/
theorem exists_pow_tendsto (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) {qt : ℕ → ℂ[X]}
    (hqt : IsRichSeq qt) (hq : ∀ n, n % 3 = 2 → 𝔗.q n = qt n)
    (hτ : ∀ n, 𝔗.τ n ≤ 1 / ((n : ℝ) + 1)) (A : H →L[ℂ] H) (hA : A ∈ Algebra.elemental ℂ T) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, 0 < k j) ∧
      (∀ x, Tendsto (fun j => (T ^ k j) x) atTop (𝓝 (A x))) ∧
      (∀ x, Tendsto (fun j => (adjoint T ^ k j) x) atTop (𝓝 (adjoint A x))) ∧
      Tendsto (fun j => ‖T ^ k j‖) atTop (𝓝 (max 1 ‖A‖)) := by
  -- `‖T^k‖ ≥ r(T)^k = 1`
  have hpow1 : ∀ k : ℕ, 1 ≤ ‖T ^ k‖ := by
    have h1 : (1 : ℂ) ∈ spectrum ℂ T := by rw [(spectrum_eq hι hT).2.2]; simp
    intro k
    simpa using spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T k h1)
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j => by positivity
  have hδ1 : ∀ j, δ j ≤ 1 := fun j => by
    rw [hδ, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- polynomials `r_j` with Gaussian rational coefficients and `‖r_j(T) − A‖ < 1/j`
  choose a ha using fun j : ℕ => exists_ratPoly_near_elemental T hA (hδ0 j)
  set r : ℕ → ℂ[X] := fun j => ratPoly (a j) with hr
  -- levels `n_j` with `q_{n_j} = r_j` and `(1 + |r_j|₁) 2^{-n_j} ≤ 1/j`
  have hlev : ∀ j L : ℕ, ∃ n, L < n ∧ n % 3 = 2 ∧ qt n = r j ∧
      (1 + l1 (r j)) * (1 / 2) ^ n ≤ δ j := by
    intro j L
    have hl : 0 < 1 + l1 (r j) := by have := l1_nonneg (r j); linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (hδ0 j) hl)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨n, hn1, hn2, hn3⟩ := hqt (a j) (max M (L + 1))
    refine ⟨n, by have := le_max_right M (L + 1); omega, by omega, hn3, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_left _ _).trans hn1)
    rw [lt_div_iff₀ hl] at hM
    nlinarith
  choose f hf1 hf2 hf3 hf4 using hlev
  obtain ⟨n, hmono, hn⟩ : ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ j, n j % 3 = 2 ∧ qt (n j) = r j ∧
      (1 + l1 (r j)) * (1 / 2) ^ n j ≤ δ j := by
    let n : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun j nj => f (j + 1) nj) j
    refine ⟨n, strictMono_nat_of_lt_succ fun j => hf1 (j + 1) (n j), fun j => ?_⟩
    cases j with
    | zero => exact ⟨hf2 0 0, hf3 0 0, hf4 0 0⟩
    | succ j => exact ⟨hf2 _ _, hf3 _ _, hf4 _ _⟩
  have hqn : ∀ j, 𝔗.q (n j) = r j := fun j => (hq _ (hn j).1).trans (hn j).2.1
  -- the estimates of Proposition 5.6 at the level `n_j`
  have hlevel : ∀ j : ℕ,
      ‖(T ^ 𝔗.c (n j) - aeval T (r j)) ∘L (ι (n j)).toContinuousLinearMap‖ ≤ δ j ∧
      ‖adjoint (T ^ 𝔗.c (n j) - aeval T (r j)) ∘L (ι (n j)).toContinuousLinearMap‖ ≤ δ j ∧
      ‖T ^ 𝔗.c (n j)‖ ≤ max 1 ‖A‖ + 3 * δ j := by
    intro j
    obtain ⟨h1, h2⟩ := conv_level hι hT (n j) (hn j).1
    rw [hqn j] at h1 h2
    have hl := l1_nonneg (r j)
    have hηt : (1 + l1 (r j)) * 𝔗.ηTail (n j) ≤ δ j :=
      (mul_le_mul_of_nonneg_left (𝔗.ηTail_le (n j)) (by linarith)).trans (hn j).2.2
    have hηt0 := 𝔗.ηTail_nonneg (n j)
    have hrA : ‖aeval T (r j)‖ ≤ ‖A‖ + δ j := by
      have := norm_sub_norm_le (aeval T (r j)) A
      linarith [(ha j).le]
    have hτj : 𝔗.τ (n j + 1) ≤ δ j := by
      refine (hτ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
      have hj : (j : ℝ) ≤ n j := by exact_mod_cast hmono.id_le j
      push_cast
      linarith
    refine ⟨(le_max_left _ _).trans (h1.trans hηt), (le_max_right _ _).trans (h1.trans hηt),
      h2.trans ?_⟩
    have e1 : 𝔗.ηTail (n j) * l1 (r j) ≤ δ j := by nlinarith
    have e2 : 𝔗.ηTail (n j) ≤ δ j := by nlinarith
    have e3 : max (‖aeval T (r j)‖ + 𝔗.ηTail (n j) * l1 (r j)) (1 + 𝔗.τ (n j + 1)) ≤
        max 1 ‖A‖ + 2 * δ j :=
      max_le (by linarith [le_max_right 1 ‖A‖]) (by linarith [le_max_left 1 ‖A‖, hδ0 j])
    linarith
  have hR : ∀ j, ‖T ^ 𝔗.c (n j)‖ ≤ max 1 ‖A‖ + 3 := fun j => by
    linarith [(hlevel j).2.2, hδ1 j]
  have hR' : ∀ j, ‖adjoint T ^ 𝔗.c (n j)‖ ≤ max 1 ‖A‖ + 3 := fun j => by
    rw [← adjoint_pow, LinearIsometryEquiv.norm_map]; exact hR j
  -- `k_j = c_{n_j}` is strictly increasing, as `d_n < c_n < d_{n+1}`
  have hkmono : StrictMono fun j => 𝔗.c (n j) := strictMono_nat_of_lt_succ fun j => by
    have h1 : 𝔗.c (n j) < 𝔗.d (n j + 1) := 𝔗.c_lt (n j) (hn j).1
    have h2 : 𝔗.d (n j + 1) ≤ 𝔗.d (n (j + 1)) := 𝔗.d_mono (hmono (Nat.lt_succ_self j))
    have h3 : 𝔗.d (n (j + 1)) < 𝔗.c (n (j + 1)) := 𝔗.d_lt_c _ (hn (j + 1)).1
    exact h1.trans_le (h2.trans h3.le)
  have hkpos : ∀ j, 0 < 𝔗.c (n j) := fun j =>
    lt_of_le_of_lt (Nat.zero_le _) (𝔗.d_lt_c _ (hn j).1)
  -- convergence on `⋃_p ι_p K_p`
  have hconv : ∀ p (v : 𝔗.K p),
      Tendsto (fun j => (T ^ 𝔗.c (n j)) (ι p v)) atTop (𝓝 (A (ι p v))) ∧
      Tendsto (fun j => (adjoint T ^ 𝔗.c (n j)) (ι p v)) atTop (𝓝 (adjoint A (ι p v))) := by
    intro p v
    have hb : Tendsto (fun j => 2 * δ j * ‖v‖) atTop (𝓝 0) := by
      simpa using (hδlim.const_mul 2).mul_const ‖v‖
    have hev : ∀ᶠ j in atTop, ∃ w : 𝔗.K (n j), ι (n j) w = ι p v ∧ ‖w‖ = ‖v‖ := by
      filter_upwards [eventually_ge_atTop p] with j hj
      exact exists_apply_eq_of_isEmbed hι p v (n j) (hj.trans (hmono.id_le j))
    have hιv : ‖ι p v‖ = ‖v‖ := LinearIsometry.norm_map _ _
    constructor
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hev] with j ⟨w, hw, hwn⟩
      rw [norm_norm]
      have e : (T ^ 𝔗.c (n j)) (ι p v) - A (ι p v) =
          ((T ^ 𝔗.c (n j) - aeval T (r j)) ∘L (ι (n j)).toContinuousLinearMap) w
            + (aeval T (r j) - A) (ι p v) := by
        rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hw,
          sub_apply, sub_apply]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hlevel j).1 w
      have h2 := ContinuousLinearMap.le_of_opNorm_le _ (ha j).le (ι p v)
      rw [hwn] at h1
      rw [hιv] at h2
      linarith
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hev] with j ⟨w, hw, hwn⟩
      rw [norm_norm]
      have e : (adjoint T ^ 𝔗.c (n j)) (ι p v) - adjoint A (ι p v) =
          (adjoint (T ^ 𝔗.c (n j) - aeval T (r j)) ∘L (ι (n j)).toContinuousLinearMap) w
            + adjoint (aeval T (r j) - A) (ι p v) := by
        rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hw,
          map_sub, map_sub, sub_apply, sub_apply, adjoint_pow]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hlevel j).2.1 w
      have h2 : ‖adjoint (aeval T (r j) - A)‖ ≤ δ j := by
        rw [LinearIsometryEquiv.norm_map]; exact (ha j).le
      have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 (ι p v)
      rw [hwn] at h1
      rw [hιv] at h3
      linarith
  have hc1 := tendsto_apply_of_isEmbed hι (fun j => T ^ 𝔗.c (n j)) A hR fun p v => (hconv p v).1
  have hc2 := tendsto_apply_of_isEmbed hι (fun j => adjoint T ^ 𝔗.c (n j)) (adjoint A) hR'
    fun p v => (hconv p v).2
  refine ⟨fun j => 𝔗.c (n j), hkmono, hkpos, hc1, hc2, ?_⟩
  -- `‖T^{k_j}‖ → max{1, ‖A‖}`
  rw [tendsto_order]
  refine ⟨fun s hs => eventually_lt_norm_pow T hpow1 _ atTop A hc1 s hs, fun s hs => ?_⟩
  have h3 : Tendsto (fun j => max 1 ‖A‖ + 3 * δ j) atTop (𝓝 (max 1 ‖A‖)) := by
    simpa using (hδlim.const_mul 3).const_add (max 1 ‖A‖)
  filter_upwards [(tendsto_order.1 h3).2 s hs] with j hj
  exact lt_of_le_of_lt (hlevel j).2.2 hj

end Tower

/-- For every $`\varepsilon>0` there exists a bounded linear operator $`T` on $`\ell^2` with $`\lVert
T\rVert<1+\varepsilon` such that every non-zero vector is hypercyclic for both $`T` and $`T^*`. Its
spectrum and its Fredholm essential spectrum are the closed unit disc. For every $`A\in\mathcal
A(T)` there is a strictly increasing sequence of positive integers $`(k_j)` such that
$$`T^{k_j}\longrightarrow A\quad\text{in the strong-$*$ topology}, \qquad \lVert
T^{k_j}\rVert\longrightarrow\max\{1,\lVert A\rVert\}.` -/
@[blueprint "thm:hypercyclic" (uses := ["def:generated-algebra"]), paper_env theorem "A"]
theorem exists_hypercyclic_operator (ε : ℝ) (hε : 0 < ε) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, ‖T‖ < 1 + ε ∧
      (∀ x, x ≠ 0 → IsHypercyclicVector T x ∧ IsHypercyclicVector (adjoint T) x) ∧
      spectrum ℂ T = Metric.closedBall 0 1 ∧ essSpectrum T = Metric.closedBall 0 1 ∧
      ∀ A ∈ Algebra.elemental ℂ T, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, 0 < k j) ∧
        (∀ x, Tendsto (fun j => (T ^ k j) x) atTop (𝓝 (A x))) ∧
        (∀ x, Tendsto (fun j => (adjoint T ^ k j) x) atTop (𝓝 (adjoint A x))) ∧
        Tendsto (fun j => ‖T ^ k j‖) atTop (𝓝 (max 1 ‖A‖)) := by
  -- the tower: `α = min{1, ε/3}`, `τ_n = α/(n+1)`, `η_{n+1} ≤ α 2^{-n-1}`, rich targets
  set α := min 1 (ε / 3) with hα
  have hα0 : 0 < α := lt_min one_pos (by positivity)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαε : α ≤ ε / 3 := min_le_right _ _
  obtain ⟨qt, hqt⟩ := exists_richSeq
  obtain ⟨𝔗, hτ, hq, hη⟩ := exists_tower (fun n => α / ((n : ℝ) + 1))
    (fun n => by positivity)
    (fun n => (div_le_one (by positivity)).2 (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith))
    (fun n => div_le_div_of_nonneg_left hα0.le (by positivity) (by push_cast; linarith))
    qt (fun n => α * (1 / 2) ^ (n + 1)) (fun n => by positivity)
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, hT1, hT2⟩ := 𝔗.limit_a ι hι
  obtain ⟨hess, -, hspec⟩ := Tower.spectrum_eq (𝔗 := 𝔗) hι hT
  have hτn : ∀ n, 𝔗.τ n = α / ((n : ℝ) + 1) := fun n => by rw [hτ]
  -- `‖T‖ ≤ 1 + τ₀ + η̃₀ ≤ 1 + 2α < 1 + ε`
  have hnorm : ‖T‖ < 1 + ε := by
    have hle : ∀ j : ℕ, 𝔗.η (0 + 1 + j) ≤ α / 2 * (1 / 2 : ℝ) ^ j := fun j => by
      rw [show 0 + 1 + j = j + 1 by omega]
      calc 𝔗.η (j + 1) ≤ α * (1 / 2) ^ (j + 1) := hη j
        _ = α / 2 * (1 / 2 : ℝ) ^ j := by ring
    have hg : HasSum (fun j : ℕ => α / 2 * (1 / 2 : ℝ) ^ j) (α / 2 * 2) :=
      hasSum_geometric_two.mul_left _
    have hsum : Summable fun j : ℕ => 𝔗.η (0 + 1 + j) :=
      Summable.of_nonneg_of_le (fun j => by
        rw [show 0 + 1 + j = j + 1 by omega]; exact (𝔗.η_pos j).le) hle hg.summable
    have h3 : 𝔗.ηTail 0 ≤ α := by
      have := hsum.tsum_le_tsum hle hg.summable
      rw [hg.tsum_eq] at this
      change 𝔗.ηTail 0 ≤ α / 2 * 2 at this
      linarith
    have h4 : 𝔗.τ 0 = α := by rw [hτn]; simp
    linarith
  have hτ1 : ∀ n, 𝔗.τ n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [hτn]; exact div_le_div_of_nonneg_right hα1 (by positivity)
  have hmain := fun A hA => Tower.exists_pow_tendsto hι hT hqt (fun n _ => congrFun hq n) hτ1 A hA
  -- every non-zero vector is hypercyclic for `T` and `T*`
  obtain ⟨-, hcyc, hcyc', -, -⟩ := hT.universal_cyclicity hι
  have hcc : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
  refine ⟨T, hnorm, fun x hx => ⟨isHypercyclicVector_of_tendsto T x (hcyc x hx) fun p => ?_,
    isHypercyclicVector_of_tendsto (adjoint T) x (hcyc' x hx) fun p => ?_⟩, hspec, hess, hmain⟩
  · obtain ⟨k, -, -, h, -⟩ := hmain _ (aeval_mem_elemental T p)
    exact ⟨k, h x⟩
  · obtain ⟨k, -, -, -, h, -⟩ := hmain _ (aeval_mem_elemental T (p.map (starRingEnd ℂ)))
    refine ⟨k, ?_⟩
    rw [← aeval_adjoint, Polynomial.map_map, hcc, Polynomial.map_id] at h
    exact h x

/-- For every $`\varepsilon>0` there exists a bounded linear operator $`T` on $`\ell^2` with $`\lVert
T\rVert<1+\varepsilon` whose only closed non-empty invariant subsets are $`\{0\}` and $`\ell^2`. The
same holds for $`T^*`. -/
@[blueprint "cor:B", paper_env corollary "B"]
theorem exists_universallyHypercyclic (ε : ℝ) (hε : 0 < ε) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, ‖T‖ < 1 + ε ∧
      IsUniversallyHypercyclic T ∧ IsUniversallyHypercyclic (adjoint T) := by
  obtain ⟨T, hT, hx, -⟩ := exists_hypercyclic_operator ε hε
  exact ⟨T, hT, isUniversallyHypercyclic_of_forall T fun x h => (hx x h).1,
    isUniversallyHypercyclic_of_forall _ fun x h => (hx x h).2⟩

end Subset
