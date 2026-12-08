/-
Appendix A of `subset.tex`: Theorem A.3 (`thm:old-exact`), parts (c) (the limit of the norms) and (d).

The two-sided estimate for one conversion step is in `Subset/AppASharp.lean`; here it is transported to
the tower ("Passage to `T`") and the limits are taken.
-/

import Subset.AppALimit
import Subset.AppASharp

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J norm_adj_le proj)

/-- Unitarily equivalent operators have powers of the same norm. -/
theorem norm_pow_eq_of_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : ∀ x, U (A x) = B (U x)) (k : ℕ) : ‖A ^ k‖ = ‖B ^ k‖ := by
  have hk : ∀ k x, U ((A ^ k) x) = (B ^ k) (U x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      change U (A ((A ^ k) x)) = B ((B ^ k) (U x))
      rw [h, ih]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_)
  · have := (B ^ k).le_opNorm (U x)
    rw [← hk, U.norm_map, U.norm_map] at this
    exact this
  · have h1 := hk k (U.symm y)
    rw [U.apply_symm_apply] at h1
    rw [← h1, U.norm_map]
    have := (A ^ k).le_opNorm (U.symm y)
    rwa [U.symm.norm_map] at this

/-- `4/√(1 − (r/4)²)`, the second term of the maximum in (A.6). -/
def rowNorm (r : ℝ) : ℝ := 4 / Real.sqrt (1 - (r / 4) ^ 2)

theorem sqrt_rowNorm {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) :
    Real.sqrt (16 + r ^ 2 * (0 + 1 / (1 - (r / 4) ^ 2))) = rowNorm r := by
  have hpos : 0 < 1 - (r / 4) ^ 2 := by nlinarith
  have e : 16 + r ^ 2 * (0 + 1 / (1 - (r / 4) ^ 2)) = 4 ^ 2 / (1 - (r / 4) ^ 2) := by
    rw [zero_add, eq_div_iff hpos.ne', add_mul, mul_assoc, one_div, inv_mul_cancel₀ hpos.ne']
    ring
  rw [e, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), rowNorm]

theorem four_le_rowNorm {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : 4 ≤ rowNorm r := by
  have hpos : 0 < 1 - (r / 4) ^ 2 := by nlinarith
  rw [rowNorm, le_div_iff₀ (Real.sqrt_pos.2 hpos)]
  have : Real.sqrt (1 - (r / 4) ^ 2) ≤ 1 := by
    refine (Real.sqrt_le_sqrt (show 1 - (r / 4) ^ 2 ≤ 1 by nlinarith [sq_nonneg (r / 4)])).trans ?_
    rw [Real.sqrt_one]
  linarith

variable {𝔗 : Tower} {α β : ℕ → ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- The upper bound in (c) at the level `n + 1`. -/
theorem IsOriginalTower.level_upper (h𝔗 : IsOriginalTower 𝔗 α β) (n : ℕ) (hn : n % 3 = 2) :
    ‖𝔗.T (n + 1) ^ 𝔗.c n‖ ≤ max ‖aeval (𝔗.T n) (𝔗.q n)‖
      (Real.sqrt (16 + (‖α n‖ + ‖β n‖) ^ 2 *
        (1 / ((𝔗.d n : ℝ) + 1) ^ 2 + 1 / (1 - ((‖α n‖ + ‖β n‖) / 4) ^ 2))))
      + 𝔗.η (n + 1) + 2 / ((𝔗.d n : ℝ) + 1) := by
  obtain ⟨Γ, γ, δ, B, m, hstd, U, hUT, -, -⟩ := h𝔗.step n hn
  rw [norm_pow_eq_of_equiv U _ _ hUT, h𝔗.q_eq n hn]
  exact affGrid_norm_Sc_upper (𝔗.block n) (𝔗.η_pos n)
    ((𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))) (h𝔗.αβ_le n hn) hstd

/-- The lower bound in (c) at the level `n + 1`, for `2^k ≤ n`. -/
theorem IsOriginalTower.level_lower (h𝔗 : IsOriginalTower 𝔗 α β) (n : ℕ) (hn : n % 3 = 2)
    (k : ℕ) (hk : 2 ^ k ≤ n) (z : ℂ) (hz : ‖z‖ = 1) :
    Real.sqrt (16 + ∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j *
      (max 0 (‖α n + β n * z‖ ^ (j + 1)
        - ((j : ℝ) + 1) * 2 ^ (j + 1) / Real.sqrt (𝔗.d n : ℝ))) ^ 2)
      ≤ ‖𝔗.T (n + 1) ^ 𝔗.c n‖ := by
  obtain ⟨Γ, γ, δ, B, m, hstd, U, hUT, -, -⟩ := h𝔗.step n hn
  rw [norm_pow_eq_of_equiv U _ _ hUT]
  refine affGrid_norm_Sc_lower (𝔗.block n) (𝔗.η_pos n)
    ((𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))) (h𝔗.αβ_le n hn) hstd k ?_ z hz
  by_contra hcon
  have hmk : m ≤ k := by omega
  have h1 : (2 : ℝ) ^ m ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hmk
  have h2 : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hk
  have h3 : (n : ℝ) < (finrank ℂ (𝔗.K n) : ℝ) := by exact_mod_cast 𝔗.lt_dim n
  have hκ' := κ'_nonneg (t := 𝔗.T n) (e := 𝔗.e n)
  have h4 := hstd.m_big
  have h5 : Γ * 2 ^ m ≤ 1 * 2 ^ m := mul_le_mul_of_nonneg_right hstd.Γ_le (by positivity)
  nlinarith

/-- Passage to `T`: `‖T_{n+1}^{c_n}‖ − η̃_{n+1} ≤ ‖T^{c_n}‖ ≤ max{‖T_{n+1}^{c_n}‖, 2} + η̃_{n+1}`. -/
theorem IsLimitOp.norm_pow_c_two_sided (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (hn : n % 3 = 2) :
    ‖𝔗.T (n + 1) ^ 𝔗.c n‖ - 𝔗.ηTail (n + 1) ≤ ‖T ^ 𝔗.c n‖ ∧
    ‖T ^ 𝔗.c n‖ ≤ max ‖𝔗.T (n + 1) ^ 𝔗.c n‖ 2 + 𝔗.ηTail (n + 1) := by
  have hdeg : (X ^ 𝔗.c n : ℂ[X]).natDegree ≤ 𝔗.d (n + 1) := by
    rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le
  constructor
  · have h := hT.norm_aeval_level_le hι (n + 1) (X ^ 𝔗.c n) hdeg
    rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one] at h
    linarith
  · have h := hT.transfer_norm hι (n + 1) (X ^ 𝔗.c n) hdeg
    rw [aeval_X_pow, aeval_X_pow, Hyp.l1_X_pow, mul_one, mul_one] at h
    refine h.trans (add_le_add_left (max_le_max le_rfl ?_) _)
    have := 𝔗.τ_le (n + 1)
    linarith

/-- `q_n(T) → aI + bT` in norm, along conversion levels with `(α_n, β_n) → (a, b)`. -/
theorem tendsto_aeval_q (h𝔗 : IsOriginalTower 𝔗 α β) (T : H →L[ℂ] H) (F : Filter ℕ)
    (hconv : ∀ᶠ n in F, n % 3 = 2) (a b : ℂ)
    (hα : Tendsto α F (𝓝 a)) (hβ : Tendsto β F (𝓝 b)) :
    Tendsto (fun n => aeval T (𝔗.q n)) F (𝓝 (a • (1 : H →L[ℂ] H) + b • T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => ‖α n - a‖ + ‖β n - b‖ * ‖T‖) F (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hα
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hβ
    simpa using h1.add (h2.mul_const ‖T‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hconv] with n hn
  rw [h𝔗.q_eq n hn, aeval_affine]
  have e : α n • (1 : H →L[ℂ] H) + β n • T - (a • (1 : H →L[ℂ] H) + b • T) =
      (α n - a) • (1 : H →L[ℂ] H) + (β n - b) • T := by
    rw [sub_smul, sub_smul]; abel
  rw [e]
  exact norm_affine_op_le T _ _

/-- A point `z` of the circle with `|a + bz| = |a| + |b|`. -/
theorem exists_unit_norm_add (a b : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖a + b * z‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · subst ha; exact ⟨1, norm_one, by simp⟩
  by_cases hb : b = 0
  · subst hb; exact ⟨1, norm_one, by simp⟩
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha2 : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
  have hb2 : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
  refine ⟨(a / ‖a‖) * (starRingEnd ℂ b / ‖b‖), ?_, ?_⟩
  · rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
      norm_norm, norm_norm, div_self ha'.ne', div_self hb'.ne', one_mul]
  · have hbb : b * starRingEnd ℂ b = ((‖b‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have e : a + b * ((a / ‖a‖) * (starRingEnd ℂ b / ‖b‖)) =
        (((1 + ‖b‖ / ‖a‖ : ℝ)) : ℂ) * a := by
      have : b * ((a / ‖a‖) * (starRingEnd ℂ b / ‖b‖)) =
          a * (b * starRingEnd ℂ b) / (‖a‖ * ‖b‖) := by ring
      rw [this, hbb]
      push_cast
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp

omit [CompleteSpace H] in
/-- Lower semicontinuity of the norm for strong convergence. -/
theorem eventually_lt_norm_of_strong {F : Filter ℕ} (Bn : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H)
    (h : ∀ x, Tendsto (fun n => Bn n x) F (𝓝 (A x))) {l : ℝ} (hl : l < ‖A‖) :
    ∀ᶠ n in F, l < ‖Bn n‖ := by
  by_cases h0 : l < 0
  · exact Eventually.of_forall fun n => h0.trans_le (norm_nonneg _)
  obtain ⟨x, hx1, hx⟩ := A.exists_lt_apply_of_lt_opNorm hl
  filter_upwards [(h x).norm.eventually (lt_mem_nhds hx)] with n hn
  have h1 := (Bn n).le_opNorm x
  have h2 := mul_nonneg (norm_nonneg (Bn n)) (sub_nonneg.2 hx1.le)
  nlinarith [norm_nonneg (Bn n), norm_nonneg x]

/-- **Theorem A.3(c)** (`thm:old-exact`), the limit of the norms in (A.6):
`lim ‖T^{c_n}‖ = max{‖aI + bT‖, 4/√(1 − (r/4)²)}`, `r = |a| + |b|`, along a filter of conversion levels
with `(α_n, β_n) → (a, b)`. -/
theorem old_exact_c_norm (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (F : Filter ℕ) (hF : F ≤ atTop) (hconv : ∀ᶠ n in F, n % 3 = 2) (a b : ℂ)
    (hα : Tendsto α F (𝓝 a)) (hβ : Tendsto β F (𝓝 b)) :
    Tendsto (fun n => ‖T ^ 𝔗.c n‖) F
      (𝓝 (max ‖a • (1 : H →L[ℂ] H) + b • T‖ (rowNorm (‖a‖ + ‖b‖)))) := by
  rcases F.eq_or_neBot with rfl | hne
  · exact tendsto_bot
  set A : H →L[ℂ] H := a • (1 : H →L[ℂ] H) + b • T with hA
  set r : ℝ := ‖a‖ + ‖b‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hrn : Tendsto (fun n => ‖α n‖ + ‖β n‖) F (𝓝 r) := hα.norm.add hβ.norm
  have hr2 : r ≤ 2 := le_of_tendsto hrn (hconv.mono fun n hn => h𝔗.αβ_le n hn)
  have hpos : 0 < 1 - (r / 4) ^ 2 := by nlinarith
  obtain ⟨hstrong, -⟩ := old_exact_c_conv h𝔗 hι hT F hF hconv a b hα hβ
  have hd : Tendsto (fun n => (𝔗.d n : ℝ)) F atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_atTop_mono (fun n => (𝔗.lt_dim n).le) tendsto_id).mono_left hF)
  have hηT : Tendsto 𝔗.ηTail F (𝓝 0) := 𝔗.ηTail_tendsto.mono_left hF
  have hηT1 : Tendsto (fun n => 𝔗.ηTail (n + 1)) F (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat 1).2 𝔗.ηTail_tendsto).mono_left hF
  have hη : Tendsto (fun n => 𝔗.η (n + 1)) F (𝓝 0) := 𝔗.η_tendsto.mono_left hF
  have hinv : Tendsto (fun n => 1 / ((𝔗.d n : ℝ) + 1)) F (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_right _ 1 hd)
  have hsq : Tendsto (fun n => 1 / ((𝔗.d n : ℝ) + 1) ^ 2) F (𝓝 0) := by
    have := hinv.pow 2
    simpa [one_div, inv_pow] using this
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · rcases lt_max_iff.1 hl with h | h
    · exact eventually_lt_norm_of_strong _ A hstrong h
    · obtain ⟨z, hz, hzr⟩ := exists_unit_norm_add a b
      have key : ∀ k, ∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j * (max 0 (r ^ (j + 1) - 0)) ^ 2 =
          ∑ j ∈ Finset.range k, r ^ 2 * (r ^ 2 / 16) ^ j := fun k =>
        Finset.sum_congr rfl fun j _ => by
          rw [sub_zero, max_eq_right (by positivity), div_pow, div_pow, one_pow]
          field_simp
          ring_nf
      have hgs : HasSum (fun j : ℕ => r ^ 2 * (r ^ 2 / 16) ^ j) (r ^ 2 * (1 - r ^ 2 / 16)⁻¹) :=
        (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
      have hgeo : Tendsto (fun k => Real.sqrt (16 + ∑ j ∈ Finset.range k,
          (1 / 16 : ℝ) ^ j * (max 0 (r ^ (j + 1) - 0)) ^ 2)) atTop (𝓝 (rowNorm r)) := by
        simp only [key]
        have h1 := (tendsto_const_nhds (x := (16 : ℝ))).add hgs.tendsto_sum_nat
        have h2 := h1.sqrt
        have e : Real.sqrt (16 + r ^ 2 * (1 - r ^ 2 / 16)⁻¹) = rowNorm r := by
          rw [← sqrt_rowNorm hr0 hr2]
          congr 2
          rw [zero_add, one_div]
          congr 2
          ring
        rwa [e] at h2
      obtain ⟨k, hk⟩ := (hgeo.eventually (lt_mem_nhds h)).exists
      have hz' : Tendsto (fun n => ‖α n + β n * z‖) F (𝓝 r) := by
        rw [hr, ← hzr]; exact (hα.add (hβ.mul_const z)).norm
      have hsqrt : Tendsto (fun n => Real.sqrt (𝔗.d n : ℝ)) F atTop :=
        Real.tendsto_sqrt_atTop.comp hd
      have hV : Tendsto (fun n => Real.sqrt (16 + ∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j *
          (max 0 (‖α n + β n * z‖ ^ (j + 1)
            - ((j : ℝ) + 1) * 2 ^ (j + 1) / Real.sqrt (𝔗.d n : ℝ))) ^ 2) - 𝔗.ηTail (n + 1)) F
          (𝓝 (Real.sqrt (16 + ∑ j ∈ Finset.range k,
            (1 / 16 : ℝ) ^ j * (max 0 (r ^ (j + 1) - 0)) ^ 2) - 0)) :=
        ((tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ =>
          (tendsto_const_nhds.mul ((tendsto_const_nhds.max
            ((hz'.pow (j + 1)).sub (tendsto_const_nhds.div_atTop hsqrt))).pow 2)))).sqrt).sub hηT1
      rw [sub_zero] at hV
      filter_upwards [hV.eventually (lt_mem_nhds hk), hconv, hF (eventually_ge_atTop (2 ^ k))]
        with n h1 hn hk2
      have h2 := h𝔗.level_lower n hn k hk2 z hz
      have h3 := (IsLimitOp.norm_pow_c_two_sided hι hT n hn).1
      linarith
  · have t1 : Tendsto (fun n => ‖aeval T (𝔗.q n)‖ + 2 * 𝔗.ηTail n) F (𝓝 (‖A‖ + 2 * 0)) :=
      (tendsto_aeval_q h𝔗 T F hconv a b hα hβ).norm.add (hηT.const_mul 2)
    have t2 : Tendsto (fun n => Real.sqrt (16 + (‖α n‖ + ‖β n‖) ^ 2 *
        (1 / ((𝔗.d n : ℝ) + 1) ^ 2 + 1 / (1 - ((‖α n‖ + ‖β n‖) / 4) ^ 2)))) F
        (𝓝 (Real.sqrt (16 + r ^ 2 * (0 + 1 / (1 - (r / 4) ^ 2))))) :=
      (tendsto_const_nhds.add ((hrn.pow 2).mul (hsq.add (tendsto_const_nhds.div
        (tendsto_const_nhds.sub ((hrn.div_const 4).pow 2)) hpos.ne')))).sqrt
    have t3 := ((((t1.max t2).add hη).add (hinv.const_mul 2)).max
      (tendsto_const_nhds (x := (2 : ℝ)))).add hηT1
    have e : max (max (‖A‖ + 2 * 0) (Real.sqrt (16 + r ^ 2 * (0 + 1 / (1 - (r / 4) ^ 2))))
        + 0 + 2 * 0) 2 + 0 = max ‖A‖ (rowNorm r) := by
      rw [sqrt_rowNorm hr0 hr2, mul_zero, add_zero, add_zero, add_zero, add_zero]
      exact max_eq_left (le_trans (by linarith [four_le_rowNorm hr0 hr2]) (le_max_right _ _))
    rw [e] at t3
    filter_upwards [t3.eventually (gt_mem_nhds hu), hconv] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have h2 := (IsLimitOp.norm_pow_c_two_sided hι hT n hn).2
    have h3 := h𝔗.level_upper n hn
    have h4 := hT.norm_aeval_level_le hι n (𝔗.q n) (𝔗.q_deg n hn).le
    have h5 : l1 (𝔗.q n) ≤ 2 := by
      rw [h𝔗.q_eq n hn]; exact (l1_affine_le _ _).trans (h𝔗.αβ_le n hn)
    have h6 : 𝔗.ηTail n * l1 (𝔗.q n) ≤ 2 * 𝔗.ηTail n := by
      have := mul_le_mul_of_nonneg_left h5 (𝔗.ηTail_nonneg n)
      linarith
    have h7 : 2 / ((𝔗.d n : ℝ) + 1) = 2 * (1 / ((𝔗.d n : ℝ) + 1)) := by ring
    rw [h7] at h3
    refine h2.trans (add_le_add_left (max_le_max (h3.trans ?_) le_rfl) _)
    exact add_le_add_left (add_le_add_left (max_le_max (by linarith) le_rfl) _) _

/-- **Theorem A.3(c)** (`thm:old-exact`), (A.6) `eq:old-exact`. Let `n → ∞` along conversion levels
(an infinite set `𝔑`) with `(α_n, β_n) → (a, b)`, and `r = |a| + |b|`. Then `T^{c_n} → aI + bT`
strongly-*, and `lim ‖T^{c_n}‖ = max{‖aI + bT‖, 4/√(1 − (r/4)²)}`. -/
theorem old_exact_c (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T)
    (𝔑 : Set ℕ) (_h𝔑 : 𝔑.Infinite) (hconv : ∀ n ∈ 𝔑, n % 3 = 2) (a b : ℂ)
    (hα : Tendsto α (atTop ⊓ 𝓟 𝔑) (𝓝 a)) (hβ : Tendsto β (atTop ⊓ 𝓟 𝔑) (𝓝 b)) :
    (∀ x, Tendsto (fun n => (T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 ((a • (1 : H →L[ℂ] H) + b • T) x))) ∧
    (∀ x, Tendsto (fun n => (adjoint T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 𝔑)
      (𝓝 (adjoint (a • (1 : H →L[ℂ] H) + b • T) x))) ∧
    Tendsto (fun n => ‖T ^ 𝔗.c n‖) (atTop ⊓ 𝓟 𝔑)
      (𝓝 (max ‖a • (1 : H →L[ℂ] H) + b • T‖
        (4 / Real.sqrt (1 - ((‖a‖ + ‖b‖) / 4) ^ 2)))) := by
  have hc : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n % 3 = 2 := eventually_inf_principal.2 (Eventually.of_forall hconv)
  obtain ⟨h1, h2⟩ := old_exact_c_conv h𝔗 hι hT (atTop ⊓ 𝓟 𝔑) inf_le_left hc a b hα hβ
  exact ⟨h1, h2, old_exact_c_norm h𝔗 hι hT (atTop ⊓ 𝓟 𝔑) inf_le_left hc a b hα hβ⟩

theorem rowNorm_two : rowNorm 2 = 8 / Real.sqrt 3 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e : (1 - (2 / 4 : ℝ) ^ 2) = 3 / 2 ^ 2 := by norm_num
  rw [rowNorm, e, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  field_simp
  ring

theorem rowNorm_lt {r : ℝ} (h0 : 0 ≤ r) (h2 : r < 2) : rowNorm r < rowNorm 2 := by
  have hy : (0 : ℝ) < 1 - (2 / 4) ^ 2 := by norm_num
  have hxy : (1 : ℝ) - (2 / 4) ^ 2 < 1 - (r / 4) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.2 hy) (Real.sqrt_lt_sqrt hy.le hxy)

/-- A sequence of conversion levels along which `(α_n, β_n) → (a, b)`. -/
theorem IsOriginalTower.exists_seq (h𝔗 : IsOriginalTower 𝔗 α β) (a b : ℂ) (hab : ‖a‖ + ‖b‖ ≤ 2) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ j, k j % 3 = 2) ∧
      Tendsto (fun j => α (k j)) atTop (𝓝 a) ∧ Tendsto (fun j => β (k j)) atTop (𝓝 b) := by
  have key : ∀ j : ℕ, ∃ n, j ≤ n ∧ n % 3 = 2 ∧ ‖α n - a‖ + ‖β n - b‖ < 1 / ((j : ℝ) + 1) :=
    fun j => h𝔗.dense j a b hab _ (by positivity)
  choose k hk1 hk2 hk3 using key
  have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨k, tendsto_atTop_mono hk1 tendsto_id, hk2, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
    have := hk3 j
    have := norm_nonneg (β (k j) - b)
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0
    have := hk3 j
    have := norm_nonneg (α (k j) - a)
    linarith

/-- The conversion exponents increase strictly along the conversion levels:
`c_n ≤ d_{n+1} ≤ d_{n'} < c_{n'}`. -/
theorem IsOriginalTower.c_lt_c (h𝔗 : IsOriginalTower 𝔗 α β) {n n' : ℕ} (hn : n % 3 = 2)
    (hn' : n' % 3 = 2) (h : n < n') : 𝔗.c n < 𝔗.c n' := by
  have hmono : ∀ i j, i ≤ j → 𝔗.d i ≤ 𝔗.d j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (𝔗.d_lt m).le
  have h1 : 𝔗.c n < 𝔗.d (n + 1) := 𝔗.c_lt n hn
  have h2 := hmono (n + 1) n' h
  have h3 : 𝔗.d n' + 1 < 𝔗.c n' - 𝔗.d n' := h𝔗.gap_gt n' hn'
  omega

/-- **Theorem A.3(d)** (`thm:old-exact`). With `C_row = max{2‖T‖, 8/√3} ≤ 6`: every `aI + bT`,
`|a| + |b| ≤ 2`, is a strong-* limit of powers `T^{c_n}` (along an increasing sequence `k` of conversion levels) of
norm less than `C_row`; and if `T^{c_n} → 2T` strongly along conversion levels, then
`‖T^{c_n}‖ → C_row`. -/
theorem old_exact_d (h𝔗 : IsOriginalTower 𝔗 α β) (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    max (2 * ‖T‖) (8 / Real.sqrt 3) ≤ 6 ∧
    (∀ a b : ℂ, ‖a‖ + ‖b‖ ≤ 2 → ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, k j % 3 = 2) ∧
      (∀ j, ‖T ^ 𝔗.c (k j)‖ < max (2 * ‖T‖) (8 / Real.sqrt 3)) ∧
      (∀ x, Tendsto (fun j => (T ^ 𝔗.c (k j)) x) atTop (𝓝 ((a • (1 : H →L[ℂ] H) + b • T) x))) ∧
      (∀ x, Tendsto (fun j => (adjoint T ^ 𝔗.c (k j)) x) atTop
        (𝓝 (adjoint (a • (1 : H →L[ℂ] H) + b • T) x)))) ∧
    (∀ 𝔑 : Set ℕ, 𝔑.Infinite → (∀ n ∈ 𝔑, n % 3 = 2) →
      (∀ x, Tendsto (fun n => (T ^ 𝔗.c n) x) (atTop ⊓ 𝓟 𝔑) (𝓝 ((2 : ℂ) • T x))) →
      Tendsto (fun n => ‖T ^ 𝔗.c n‖) (atTop ⊓ 𝓟 𝔑) (𝓝 (max (2 * ‖T‖) (8 / Real.sqrt 3)))) := by
  have hT1 : 1 ≤ ‖T‖ := by
    have := (hT.spectral_lower hι h𝔗.specHyp).2 1
    rwa [pow_one] at this
  refine ⟨max_le (by have := hT.norm_le_three; linarith) ?_, ?_, ?_⟩
  · have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rw [div_le_iff₀ h3]
    have h4 : (4 / 3 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (4 / 3 : ℝ) = Real.sqrt ((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · intro a b hab
    -- for each `j`, a conversion level near `(1 − 1/(j+2))(a, b)` with a power of small norm
    have key : ∀ j : ℕ, ∃ n, j ≤ n ∧ n % 3 = 2 ∧
        ‖α n - a‖ + ‖β n - b‖ < 1 / ((j : ℝ) + 1) + 2 / ((j : ℝ) + 2) ∧
        ‖T ^ 𝔗.c n‖ < max (2 * ‖T‖) (8 / Real.sqrt 3) := by
      intro j
      set s : ℝ := 1 - 1 / ((j : ℝ) + 2) with hs
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hs0 : 0 < s := by
        rw [hs, sub_pos, div_lt_one hj2]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hs1 : s < 1 := by rw [hs]; linarith [div_pos one_pos hj2]
      have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have hr : ‖(s : ℂ) * a‖ + ‖(s : ℂ) * b‖ = s * (‖a‖ + ‖b‖) := by
        rw [norm_mul, norm_mul, hsn]; ring
      have hr0 : 0 ≤ ‖a‖ + ‖b‖ := by positivity
      have hr2 : s * (‖a‖ + ‖b‖) < 2 := by nlinarith
      obtain ⟨k, hk, hk2, hkα, hkβ⟩ := h𝔗.exists_seq ((s : ℂ) * a) ((s : ℂ) * b)
        (by rw [hr]; exact hr2.le)
      have hlim := old_exact_c_norm h𝔗 hι hT (map k atTop) hk
        (by rw [eventually_map]; exact Eventually.of_forall hk2) _ _
        (tendsto_map'_iff.2 hkα) (tendsto_map'_iff.2 hkβ)
      rw [hr] at hlim
      have hlt : max ‖((s : ℂ) * a) • (1 : H →L[ℂ] H) + ((s : ℂ) * b) • T‖
          (rowNorm (s * (‖a‖ + ‖b‖))) < max (2 * ‖T‖) (8 / Real.sqrt 3) := by
        refine max_lt (lt_max_of_lt_left ?_) (lt_max_of_lt_right ?_)
        · refine (norm_affine_op_le T _ _).trans_lt ?_
          have h1 : ‖(s : ℂ) * b‖ * ‖T‖ ≤ ‖(s : ℂ) * b‖ * ‖T‖ := le_rfl
          have h2 : ‖(s : ℂ) * a‖ ≤ ‖(s : ℂ) * a‖ * ‖T‖ :=
            le_mul_of_one_le_right (norm_nonneg _) hT1
          have h3 : (‖(s : ℂ) * a‖ + ‖(s : ℂ) * b‖) * ‖T‖ < 2 * ‖T‖ := by
            rw [hr]; exact mul_lt_mul_of_pos_right hr2 (by linarith)
          nlinarith
        · rw [← rowNorm_two]
          exact rowNorm_lt (mul_nonneg hs0.le hr0) hr2
      have hd : Tendsto (fun i => ‖α (k i) - (s : ℂ) * a‖ + ‖β (k i) - (s : ℂ) * b‖) atTop
          (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hkα).add
          (tendsto_iff_norm_sub_tendsto_zero.1 hkβ)
      obtain ⟨i, ⟨hi1, hi2⟩, hi3⟩ := (((tendsto_map'_iff.1 hlim).eventually (gt_mem_nhds hlt)).and
        (hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)))).and
        (hk.eventually (eventually_ge_atTop j)) |>.exists
      refine ⟨k i, hi3, hk2 i, ?_, hi1⟩
      have e1 : ‖(s : ℂ) * a - a‖ = (1 - s) * ‖a‖ := by
        have : (s : ℂ) * a - a = ((s - 1 : ℝ) : ℂ) * a := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        ring
      have e2 : ‖(s : ℂ) * b - b‖ = (1 - s) * ‖b‖ := by
        have : (s : ℂ) * b - b = ((s - 1 : ℝ) : ℂ) * b := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        ring
      have t1 := norm_sub_le_norm_sub_add_norm_sub (α (k i)) ((s : ℂ) * a) a
      have t2 := norm_sub_le_norm_sub_add_norm_sub (β (k i)) ((s : ℂ) * b) b
      have e3 : (1 - s) * (‖a‖ + ‖b‖) ≤ 2 / ((j : ℝ) + 2) := by
        have : 1 - s = 1 / ((j : ℝ) + 2) := by rw [hs]; ring
        rw [this, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hab hj2.le
      nlinarith
    choose k hk1 hk2 hk3 hk4 using key
    have hb0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) + 2 / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun j : ℕ => 2 / ((j : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa using h1.add h2
    have hα : Tendsto α (map k atTop) (𝓝 a) := by
      rw [tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hb0
      have := hk3 j
      have := norm_nonneg (β (k j) - b)
      simp only [Function.comp]
      linarith
    have hβ : Tendsto β (map k atTop) (𝓝 b) := by
      rw [tendsto_map'_iff, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hb0
      have := hk3 j
      have := norm_nonneg (α (k j) - a)
      simp only [Function.comp]
      linarith
    obtain ⟨h1, h2⟩ := old_exact_c_conv h𝔗 hι hT (map k atTop)
      (tendsto_atTop_mono hk1 tendsto_id)
      (by rw [eventually_map]; exact Eventually.of_forall hk2) a b hα hβ
    obtain ⟨φ, hφ, hkφ⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hk1 tendsto_id)
    exact ⟨k ∘ φ, hkφ, fun j => hk2 (φ j), fun j => hk4 (φ j),
      fun x => (tendsto_map'_iff.1 (h1 x)).comp hφ.tendsto_atTop,
      fun x => (tendsto_map'_iff.1 (h2 x)).comp hφ.tendsto_atTop⟩
  · intro 𝔑 _ hconv h2T
    set G : Filter ℕ := atTop ⊓ 𝓟 𝔑 with hG
    have hGc : ∀ᶠ n in G, n % 3 = 2 := eventually_inf_principal.2 (Eventually.of_forall hconv)
    let p : ℕ → ℂ × ℂ := fun n => (α n, β n)
    -- `(α_n, β_n) → (0, 2)` along `𝔑`
    have hp : Tendsto p G (𝓝 ((0 : ℂ), (2 : ℂ))) := by
      by_contra hcon
      obtain ⟨W, hW, hfreq⟩ : ∃ W ∈ 𝓝 ((0 : ℂ), (2 : ℂ)), ∃ᶠ n in G, p n ∉ W := by
        by_contra h
        push Not at h
        exact hcon fun W hW => h W hW
      set G' : Filter ℕ := G ⊓ 𝓟 {n | p n ∉ W} with hG'
      have : G'.NeBot := frequently_mem_iff_neBot.1 hfreq
      have hG'c : ∀ᶠ n in G', n % 3 = 2 := hGc.filter_mono inf_le_left
      have hK : map p G' ≤ 𝓟 (Metric.closedBall (0 : ℂ × ℂ) 2) := by
        rw [le_principal_iff, mem_map]
        filter_upwards [hG'c] with n hn
        rw [Set.mem_preimage, mem_closedBall_zero_iff, Prod.norm_def]
        have := h𝔗.αβ_le n hn
        have := norm_nonneg (α n)
        have := norm_nonneg (β n)
        exact max_le (by linarith) (by linarith)
      obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 2).exists_clusterPt hK
      set F : Filter ℕ := comap p (𝓝 x) ⊓ G' with hF
      have : F.NeBot := by
        have : (map p F).NeBot := by
          rw [hF, Filter.push_pull']
          exact hx
        exact map_neBot_iff p |>.1 this
      have hFG : F ≤ G := inf_le_right.trans inf_le_left
      have hpx : Tendsto p F (𝓝 x) := tendsto_iff_comap.2 inf_le_left
      have hα : Tendsto α F (𝓝 x.1) := (continuous_fst.tendsto x).comp hpx
      have hβ : Tendsto β F (𝓝 x.2) := (continuous_snd.tendsto x).comp hpx
      obtain ⟨h1, -⟩ := old_exact_c_conv h𝔗 hι hT F (hFG.trans inf_le_left)
        (hGc.filter_mono hFG) x.1 x.2 hα hβ
      have heq : ∀ y : H, (x.1 • (1 : H →L[ℂ] H) + x.2 • T) y = (2 : ℂ) • T y := fun y =>
        tendsto_nhds_unique (h1 y) ((h2T y).mono_left hFG)
      obtain ⟨x₀, y₀, hxy⟩ := Tower.exists_linearIndependent' ι
      have hx₀ : x₀ ≠ 0 := by simpa using hxy.ne_zero 0
      have heq' : ∀ y : H, x.1 • y + (x.2 - 2) • T y = 0 := fun y => by
        have := heq y
        simp only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self] at this
        rw [sub_smul, ← this]; abel
      have hx2 : x.2 = 2 := by
        by_contra hne
        have hne' : x.2 - 2 ≠ 0 := sub_ne_zero.2 hne
        have hinj := ((old_exact_b h𝔗 hι hT).2 (-x.1 / (x.2 - 2))).1
        have h0 : (T - (-x.1 / (x.2 - 2)) • (1 : H →L[ℂ] H)) x₀ = 0 := by
          have := heq' x₀
          simp only [_root_.sub_apply, _root_.smul_apply, one_apply_eq_self]
          have e : T x₀ = (x.2 - 2)⁻¹ • ((x.2 - 2) • T x₀) := by
            rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
          rw [e, eq_neg_of_add_eq_zero_right this, smul_neg, smul_smul, sub_eq_zero]
          rw [← neg_smul]
          congr 1
          field_simp
        exact hx₀ (hinj (h0.trans (map_zero _).symm))
      have hx1 : x.1 = 0 := by
        have := heq' x₀
        rw [hx2, sub_self, zero_smul, add_zero] at this
        exact (smul_eq_zero.1 this).resolve_right hx₀
      have hxe : x = ((0 : ℂ), (2 : ℂ)) := Prod.ext hx1 hx2
      rw [hxe] at hpx
      have hin : ∀ᶠ n in F, p n ∈ W := hpx.eventually hW
      have hout : ∀ᶠ n in F, p n ∉ W :=
        (eventually_inf_principal.2 (Eventually.of_forall fun _ h => h) :
          ∀ᶠ n in G', p n ∉ W).filter_mono inf_le_right
      exact (hin.and hout).exists.elim fun n hn => hn.2 hn.1
    have hα : Tendsto α G (𝓝 0) := (continuous_fst.tendsto _).comp hp
    have hβ : Tendsto β G (𝓝 2) := (continuous_snd.tendsto _).comp hp
    have h := old_exact_c_norm h𝔗 hι hT G inf_le_left hGc 0 2 hα hβ
    have e1 : ‖(0 : ℂ) • (1 : H →L[ℂ] H) + (2 : ℂ) • T‖ = 2 * ‖T‖ := by
      rw [zero_smul, zero_add, norm_smul]; norm_num
    have e2 : ‖(0 : ℂ)‖ + ‖(2 : ℂ)‖ = 2 := by norm_num
    rwa [e1, e2, rowNorm_two] at h

end Subset
