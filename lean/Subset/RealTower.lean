/-
§9 of `subset.tex` (`sec:real`): real standard towers with return levels exist. The recursion of
`Subset/ReturnsTower.lean` is run once more over real levels (`Level.IsReal`), with the real steps
`exists_nextRR`; the assembly is copied from there.

* `Construction.towerRR`                  : the tower of the real recursion;
* `exists_tower_free_returns_real`        : `exists_tower_free_returns` for real targets, with the
  realness of the blocks and of `V`;
* `exists_real_standard_returns_tower`    : `exists_standard_returns_tower` for targets with real
  coefficients, with the realness of the blocks and of `V`.
-/

import Subset.RealSteps
import Subset.ReturnsTower

open Polynomial Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The targets have real coefficients. -/
def TgtReal (tgt : ℕ → ℕ → ℂ[X]) : Prop := ∀ n d k, conj ((tgt n d).coeff k) = (tgt n d).coeff k

/-- The base level of a real tower: `K₀ = ℂ`, `T₀ = 0`, and `e₀` the vector of
`stdOrthonormalBasis ℂ ℂ` (fixed by `stdConj ℂ`). -/
def baseLevelR : Level 0 where
  K := ℂ
  t := 0
  e := stdOrthonormalBasis ℂ ℂ ⟨0, by simp⟩
  θ := 1
  μbar := 1
  block :=
    { finrank_pos := by rw [finrank_self]; exact one_pos
      nilpotent := ⟨1, pow_one _⟩
      cyclic := fun v => ⟨C (v / stdOrthonormalBasis ℂ ℂ ⟨0, by simp⟩), by
        have h0 : stdOrthonormalBasis ℂ ℂ ⟨0, by simp⟩ ≠ 0 :=
          (stdOrthonormalBasis ℂ ℂ).orthonormal.ne_zero _
        rw [aeval_C, Algebra.algebraMap_eq_smul_one]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
        field_simp⟩ }
  θ_pos := one_pos
  θ_le := le_rfl
  μbar_pos := one_pos
  θ_small := fun h => by omega

theorem baseLevelR_isReal : baseLevelR.IsReal :=
  ⟨fun (v : ℂ) => by
    change (0 : ℂ →L[ℂ] ℂ) (stdConj ℂ v) = stdConj ℂ ((0 : ℂ →L[ℂ] ℂ) v)
    simp only [ContinuousLinearMap.zero_apply, (isConj_stdConj ℂ).map_zero],
    stdConj_basis ℂ _⟩

/-- The base extended level of a real tower. -/
def baseXLevelR (F : Free) : XLevel 0 where
  lev := baseLevelR
  A := 0
  ηacc := fun m => F.ηZ 0 m baseLevelR.K baseLevelR.t
  ξacc := fun m => F.ξZ 0 m baseLevelR.K baseLevelR.t
  ηacc_pos := fun _ => F.ηZ_pos _ _ _ _
  ξacc_pos := fun _ => F.ξZ_pos _ _ _ _

/-- One real step of the recursion. -/
def stepRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free)
    {n : ℕ} (a : {a : XLevel n // a.lev.IsReal}) :=
  Classical.choice (exists_nextRR H hr hc F a.1 a.2)

/-- The real extended levels of the recursion with the free choices `F`. -/
def xlevelSeqRR' (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) :
    (n : ℕ) → {a : XLevel n // a.lev.IsReal}
  | 0 => ⟨baseXLevelR F, baseLevelR_isReal⟩
  | n + 1 => ⟨(stepRR H hr hc F (xlevelSeqRR' H hr hc F n)).1,
      (stepRR H hr hc F (xlevelSeqRR' H hr hc F n)).2.2.2.1⟩

/-- The extended levels. -/
def xlevelSeqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free)
    (n : ℕ) : XLevel n := (xlevelSeqRR' H hr hc F n).1

/-- The extended links. -/
def xlinkSeqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n : ℕ) :
    XLink τ tgt ϑ F n (xlevelSeqRR H hr hc F n) (xlevelSeqRR H hr hc F (n + 1)) :=
  (stepRR H hr hc F (xlevelSeqRR' H hr hc F n)).2.1

/-- The levels of the recursion with the free choices `F`. -/
def levelSeqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n : ℕ) : Level n := (xlevelSeqRR H hr hc F n).lev

/-- The links between consecutive levels. -/
def linkSeqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n : ℕ) :
    Link τ tgt ϑ n (levelSeqRR H hr hc F n) (levelSeqRR H hr hc F (n + 1)) := (xlinkSeqRR H hr hc F n).L

def ηseqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqRR H hr hc F n).η

def νseqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqRR H hr hc F n).ν

def μseqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeqRR H hr hc F n).μ

def PiseqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max ‖aeval (levelSeqRR H hr hc F n).t (tgt n (finrank ℂ (levelSeqRR H hr hc F n).K))‖
      (ϑ n (finrank ℂ (levelSeqRR H hr hc F n).K)) + (linkSeqRR H hr hc F n).η

/-- The rank bounds `a_n` (`n ≥ 1`). -/
def rkseqRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (xlinkSeqRR H hr hc F n).rk

theorem A_eq_sumRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n : ℕ) :
    (xlevelSeqRR H hr hc F n).A = ∑ i ∈ Finset.range n, rkseqRR H hr hc F (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(xlinkSeqRR H hr hc F n).A_eq, ih, Finset.sum_range_succ]; rfl

theorem ηacc_leRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeqRR H hr hc F n).ηacc m ≤ F.ηZ j m (levelSeqRR H hr hc F j).K (levelSeqRR H hr hc F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeqRR H hr hc F j).ηacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeqRR H hr hc F n).ηacc_eq]; exact (min_le_left _ _).trans ih

theorem ξacc_leRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeqRR H hr hc F n).ξacc m ≤ F.ξZ j m (levelSeqRR H hr hc F j).K (levelSeqRR H hr hc F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeqRR H hr hc F j).ξacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeqRR H hr hc F n).ξacc_eq]; exact (min_le_left _ _).trans ih

theorem μbar_le_μRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeqRR H hr hc F (n + 1)).μbar ≤ (linkSeqRR H hr hc F k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeqRR H hr hc F k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeqRR H hr hc F (n + 1)).μbar_le).trans ih

theorem sum_ν_leRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseqRR H hr hc F j ≤ μseqRR H hr hc F (n₀ + 1) / 4 := by
  have hμ : 0 < μseqRR H hr hc F (n₀ + 1) := (linkSeqRR H hr hc F n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseqRR H hr hc F j ≤
        μseqRR H hr hc F (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
      induction N, hN using Nat.le_induction with
      | base =>
        rw [Finset.Ico_self, Finset.sum_empty]
        have : (1 / 2 : ℝ) ^ (n₀ + 2 + 1) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have : (0 : ℝ) ≤ 1 / 4 - (1 / 2) ^ (n₀ + 2 + 1) := by norm_num at this ⊢; linarith
        positivity
      | succ N hN ih =>
        rw [Finset.sum_Ico_succ_top hN]
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
        have h1 : νseqRR H hr hc F (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeqRR H hr hc F j).μbar :=
          (linkSeqRR H hr hc F j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeqRR H hr hc F (i + 1)).μbar ≤ μseqRR H hr hc F (n₀ + 1) :=
          μbar_le_μRR H hr hc F n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeqRR H hr hc F (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseqRR H hr hc F (n₀ + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e1 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1) = 2 * (1 / 2) ^ (i + 1 + 3) := by ring
        have e2 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1 + 1) = (1 / 2) ^ (i + 1 + 3) := by ring
        rw [e1] at ih
        rw [e2]
        nlinarith
    have : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- The tower built by the recursion with the free choices `F`. -/
def towerRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) : Tower where
  K := fun n => (levelSeqRR H hr hc F n).K
  nacg := fun n => (levelSeqRR H hr hc F n).nacg
  ips := fun n => (levelSeqRR H hr hc F n).ips
  fd := fun n => (levelSeqRR H hr hc F n).fd
  T := fun n => (levelSeqRR H hr hc F n).t
  e := fun n => (levelSeqRR H hr hc F n).e
  V := fun n => (linkSeqRR H hr hc F n).V
  D := fun n => (linkSeqRR H hr hc F n).D
  Wp := fun n => (linkSeqRR H hr hc F n).Wp
  Wm := fun n => (linkSeqRR H hr hc F n).Wm
  τ := τ
  η := ηseqRR H hr hc F
  θ := fun n => (levelSeqRR H hr hc F n).θ
  ν := νseqRR H hr hc F
  μ := μseqRR H hr hc F
  q := fun n => tgt n (finrank ℂ (levelSeqRR H hr hc F n).K)
  c := fun n => (linkSeqRR H hr hc F n).c
  η' := ηseqRR H hr hc F
  Pi := PiseqRR H hr hc F
  block := fun n => (levelSeqRR H hr hc F n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := (stdOrthonormalBasis ℂ ℂ).orthonormal.1 _
  θ_zero := rfl
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  η_pos := fun n => (linkSeqRR H hr hc F n).η_pos
  η_le := fun n => (linkSeqRR H hr hc F n).η_le
  θ_pos := fun n => (levelSeqRR H hr hc F n).θ_pos
  θ_le := fun n => (levelSeqRR H hr hc F n).θ_le
  ν_pos := fun n => (linkSeqRR H hr hc F n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeqRR H hr hc F n).μ_pos
  q_deg := fun n hn => H.deg n _ hn (levelSeqRR H hr hc F n).block.finrank_pos
  D_V := fun n => (linkSeqRR H hr hc F n).D_V
  Dadj_V := fun n => (linkSeqRR H hr hc F n).Dadj_V
  shifts_sep := fun n => (linkSeqRR H hr hc F n).shifts_sep
  shifts_conv := fun n => (linkSeqRR H hr hc F n).shifts_conv
  low_diff := fun n => (linkSeqRR H hr hc F n).low_diff
  Wp_V := fun n => (linkSeqRR H hr hc F n).Wp_V
  Wm_V := fun n => (linkSeqRR H hr hc F n).Wm_V
  pyth := fun n => (linkSeqRR H hr hc F n).pyth
  split := fun n => (linkSeqRR H hr hc F n).split
  sum_ν_le := sum_ν_leRR H hr hc F
  reach := fun n => (linkSeqRR H hr hc F n).reach
  c_lt := fun n => (linkSeqRR H hr hc F n).c_lt
  conv := fun n => (linkSeqRR H hr hc F n).conv
  conv_adj := fun n => (linkSeqRR H hr hc F n).conv_adj
  conv_norm := fun n => (linkSeqRR H hr hc F n).conv_norm
  two_mul_d_le := fun n => (linkSeqRR H hr hc F n).two_mul


theorem retStepRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free) (n : ℕ)
    (hn : IsRet n) :
    RetStep n (τ n) (levelSeqRR H hr hc F n).t (levelSeqRR H hr hc F n).e (levelSeqRR H hr hc F (n + 1)).t
      (linkSeqRR H hr hc F n).V (linkSeqRR H hr hc F n).c :=
  (stepRR H hr hc F (xlevelSeqRR' H hr hc F n)).2.2.1 hn


theorem realness (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1) (hc : TgtReal tgt) (F : Free)
    (n : ℕ) : (levelSeqRR H hr hc F n).IsReal ∧
      ∀ v, (linkSeqRR H hr hc F n).V (stdConj _ v) = stdConj _ ((linkSeqRR H hr hc F n).V v) :=
  ⟨(xlevelSeqRR' H hr hc F n).2, (stepRR H hr hc F (xlevelSeqRR' H hr hc F n)).2.2.2.2⟩

end Construction

/-- The blocks of the tower are real for `stdConj`, and so are the maps `V_n`. -/
def Tower.IsRealStd (𝔗 : Tower) : Prop :=
  (∀ n v, 𝔗.T n (stdConj (𝔗.K n) v) = stdConj (𝔗.K n) (𝔗.T n v)) ∧
  (∀ n, stdConj (𝔗.K n) (𝔗.e n) = 𝔗.e n) ∧
  (∀ n v, 𝔗.V n (stdConj (𝔗.K n) v) = stdConj (𝔗.K (n + 1)) (𝔗.V n v))

/-- `exists_tower_free_returns` for targets with real coefficients: the tower is in addition real
(`Tower.IsRealStd`). -/
theorem exists_tower_free_returns_real (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)
    (hdeg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d)
    (hϑ : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d)
    (hret : ∀ n d, IsRet n → tgt n d = 1) (hc : Construction.TgtReal tgt) (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.IsRealStd ∧ 𝔗.τ = τ ∧
      (∀ n, n % 3 = 2 →
        𝔗.q n = tgt n (𝔗.d n) ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧
        𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (ϑ n (𝔗.d n)) + 𝔗.η (n + 1)) ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n ∧ 𝔗.HasGapShift n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) ∧
      (∀ n, IsRet n → RetStep n (𝔗.τ n) (𝔗.T n) (𝔗.e n) (𝔗.T (n + 1)) (𝔗.V n) (𝔗.c n)) := by
  let H : Construction.Hyps τ tgt ϑ := ⟨hτ0, hτ1, hτ, hdeg, hϑ⟩
  refine ⟨Construction.towerRR H hret hc F,
    ⟨fun n => (Construction.realness H hret hc F n).1.1, fun n => (Construction.realness H hret hc F n).1.2,
      fun n => (Construction.realness H hret hc F n).2⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun n => (Construction.xlinkSeqRR H hret hc F n).ex.η_le,
    fun j n hjn => ((Construction.xlinkSeqRR H hret hc F n).ex.η_le_acc).trans
      (Construction.ηacc_leRR H hret hc F j n hjn n),
    ⟨Construction.rkseqRR H hret hc F, fun n => (Construction.xlinkSeqRR H hret hc F n).ex.rank_le,
      fun n hn => (Construction.xlinkSeqRR H hret hc F n).ex.rk_sep hn, fun n => ?_⟩,
    fun j n hjn => ((Construction.xlinkSeqRR H hret hc F n).ex.trace_acc).trans
      (Construction.ξacc_leRR H hret hc F j n hjn n),
    fun n hn => ⟨(Construction.xlinkSeqRR H hret hc F n).ex.c_dvd hn,
      (Construction.xlinkSeqRR H hret hc F n).ex.c_ge hn, (Construction.xlinkSeqRR H hret hc F n).ex.gap hn⟩,
    fun n hn => (Construction.xlinkSeqRR H hret hc F n).ex.sepF hn,
    fun n hn => Construction.retStepRR H hret hc F n hn⟩
  rw [← Construction.A_eq_sumRR H hret hc F (n + 1), (Construction.xlinkSeqRR H hret hc F n).A_eq]
  exact (Construction.xlinkSeqRR H hret hc F n).ex.trace



/-- `exists_standard_returns_tower` for a sequence `qt` of polynomials with real coefficients: the
standard tower with return levels can be chosen real (`Tower.IsRealStd`). For every
`ε ∈ (0, 1]`, every sequence `qt` and all the free choices `F` of §5.b (as in
`exists_standard_tower_free`: bounds for `η_{n+1}` and `‖T_{n+1} − D_n‖₁`, divisors and lower bounds for
`c_n`), there is a standard tower with these choices which has the return levels of §8.a
(`Tower.Returns`: `c_n = n k_n`, the gap scale `γ`, (8.1) and (4.10) at the levels `n ≡ 5, 8 mod 9`). -/
theorem exists_real_standard_returns_tower (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (qt : ℕ → ℂ[X])
    (hqt : ∀ n k, conj ((qt n).coeff k) = (qt n).coeff k) (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.IsRealStd ∧ 𝔗.IsStandard ε qt ∧ Nonempty 𝔗.Returns ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) := by
  classical
  set τ : ℕ → ℝ := fun n => ε / (3 * n + 3) with hτ
  set tgt : ℕ → ℕ → ℂ[X] := fun n d =>
    if n % 9 = 2 then (if (qt n).natDegree < d then qt n else 0) else 1 with htgt
  set ϑ : ℕ → ℕ → ℝ := fun n d => max 1 (dnorm (tgt n d)) + 1 / ((n : ℝ) + 1) with hϑ
  have hτ0 : ∀ n, 0 < τ n := fun n => by positivity
  have hτ1 : ∀ n, τ n ≤ 1 := fun n => by
    simp only [hτ]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hτa : ∀ n, τ (n + 1) ≤ τ n := fun n => by
    simp only [hτ]
    apply div_le_div_of_nonneg_left hε.le (by positivity)
    push_cast
    linarith
  obtain ⟨𝔗, hR, h1, h2, h3, h3Z, ⟨a, ha1, ha2, h4⟩, h4Z, h5, h6, h7⟩ :=
    exists_tower_free_returns_real τ hτ0 hτ1 hτa tgt ϑ
    (fun n d _ hd => by
      simp only [htgt]
      split_ifs with h h'
      · exact h'
      · rw [natDegree_zero]; exact hd
      · rw [natDegree_one]; exact hd)
    (fun n d _ _ => by
      simp only [hϑ]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    (fun n d hn => by
      simp only [htgt]
      rw [if_neg (by rcases hn with hn | hn <;> simp only [IsFwd, IsAdj] at hn <;> omega)])
    (fun n d k => by
      simp only [htgt]
      split_ifs
      · exact hqt n k
      · simp
      · rw [coeff_one]; split_ifs <;> simp)
    { ηb := fun n => min (ε * (1 / 2) ^ (n + 3)) (F.ηb n)
      ξb := fun n A => min ((1 / 2) ^ n) (F.ξb n A)
      ηZ := F.ηZ, ξZ := F.ξZ
      cdiv := fun n => n.factorial * F.cdiv n
      cmin := fun n d => max (d + n) (F.cmin n d)
      ηb_pos := fun n => lt_min (by positivity) (F.ηb_pos n)
      ξb_pos := fun n A => lt_min (by positivity) (F.ξb_pos n A)
      ηZ_pos := F.ηZ_pos, ξZ_pos := F.ξZ_pos
      cdiv_pos := fun n => Nat.mul_pos (Nat.factorial_pos n) (F.cdiv_pos n) }
  refine ⟨𝔗, hR, ⟨hε, hε1, fun n => by rw [h1], fun n => (h3 n).trans (min_le_left _ _),
    fun n hn => ?_, fun n hn => ?_,
    fun n hn => (h2 n hn).2.1, fun n hn => ?_, fun n hn => (Nat.dvd_mul_right _ _).trans (h5 n hn).1,
    fun n hn => (le_max_left _ _).trans (h5 n hn).2.1, fun n hn => (h5 n hn).2.2, ?_⟩, ?_,
    fun n => (h3 n).trans (min_le_right _ _), h3Z,
    ⟨a, ha1, ha2, fun n => (h4 n).trans (min_le_right _ _)⟩, h4Z,
    fun n hn => ⟨(Nat.dvd_mul_left _ _).trans (h5 n hn).1,
      (le_max_right _ _).trans (h5 n hn).2.1⟩, h6⟩
  · rw [(h2 n (by omega)).1]
    simp only [htgt, if_pos hn]
  · rw [(h2 n (by omega)).1]
    simp only [htgt]
    rw [if_neg (by omega)]
  · rw [(h2 n hn).2.2, (h2 n hn).1]
  · refine ⟨fun n => (1 / 2) ^ (n - 1), ?_, fun n => ?_⟩
    · refine (summable_nat_add_iff 1).1 ?_
      simpa using summable_geometric_two
    · simpa using (h4 n).trans (min_le_left _ _)
  · have hq1 : ∀ n, IsRet n → 𝔗.q n = 1 := fun n hn => by
      rw [(h2 n hn.conv).1]
      simp only [htgt]
      rw [if_neg (by rcases hn with hn | hn <;> simp only [IsFwd, IsAdj] at hn <;> omega)]
    refine 𝔗.returns_of_retStep ?_ hq1 (fun n hn => ?_) (fun n hn => (h2 n hn.conv).2.1)
      h7
    · rw [h1]
      have h3n : Tendsto (fun n : ℕ => (3 : ℝ) * n + 3) atTop atTop :=
        tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop h3n
    · rw [(h2 n hn.conv).2.2]
      simp only [hϑ]
      rw [← (h2 n hn.conv).1, hq1 n hn, dnorm_one, max_self]

end Subset
