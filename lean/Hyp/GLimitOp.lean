/-
The limit operator of a generalized tower.

Adaptation of the `Tower`-specific part of `Minimal/Limit.lean` (`exists_limit_op`, `aeval_chain`, `IsLimit`,
`isLimit_of_inter`, `J_up`, `proj_tendsto`) to `Hyp.GTower`.  The differences: the `T n` are bounded by `3`
(not contractions), and the polynomial estimates come from the fields `poly_le`, `spill` (valid for polynomials
of degree `< d n`) instead of from `‖p(A) − p(B)‖ ≤ (Σ i|c_i|)‖A − B‖`.

`H` is any complete inner product space with compatible isometries `J n : K n → H` of dense union
(`IspMinimal.IsEmbed 𝔗.V J`).  Main statements:
* `proj_tendsto`: `‖x − P_N x‖ → 0` (generic);
* `GTower.exists_limit_op`: the compressions `J_m T_m J_m*` converge strongly to some `T` with `‖T‖ ≤ 3`
  and `‖T (J n v) − J n (T_n v)‖ ≤ 2^{-n} ‖v‖`;
* `GTower.aeval_tendsto`: `J m (p(T_m) (J m)* x) → p(T) x` for every polynomial `p` and every `x ∈ H`,
  since `J_m T_m^k J_m* = (J_m T_m J_m*)^k` for `k ≥ 1`;
* `GTower.aeval_chain`: `‖p(T_m)‖ ≤ max ‖p(T_n)‖ (2 l1 p) + l1 p (2^{-n} − 2^{-m})` for `n ≤ m`, `deg p < d n`;
* `GTower.IsLimit` (what the rest of the proof uses about `T`) and `GTower.exists_limit`:
  for `deg p < d n`,
  `‖p(T) (J n v) − J n (p(T_n) v)‖ ≤ l1 p · 2^{-n} ‖v‖` and `‖p(T)‖ ≤ max ‖p(T_n)‖ (2 l1 p) + l1 p · 2^{-n}`;
* `GTower.IsLimit.cls_norm`, `GTower.IsLimit.cls_inter`: the two consequences for `A = q(T_n) ∈ cls n`:
  `‖q(T)‖ ≤ 3` and `‖q(T) (J n v) − J n (A v)‖ ≤ 2^{-n} ‖v‖`.
-/

import Hyp.GFibers
import Minimal.Limit

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg ℓ2 IsEmbed adj adj_J inner_adj norm_adj_le proj inner_sub_proj
  norm_sub_proj_le norm_proj_eq norm_proj_le)

section Generic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, CompleteSpace (K n)] {V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)} {J : ∀ n, K n →ₗᵢ[ℂ] H}

/-- `‖x − P_N x‖ → 0`. -/
theorem proj_tendsto (hJ : IsEmbed V J) (x : H) :
    Tendsto (fun N => ‖x - proj (J N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((norm_sub_proj_le (J n) x v).trans hv) (by linarith)

/-- `P_N x → x`. -/
theorem proj_tendsto' (hJ : IsEmbed V J) (x : H) :
    Tendsto (fun N => proj (J N) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev] using proj_tendsto hJ x

/-- Powers of a uniformly bounded, strongly convergent family of operators converge strongly:
$`S_i^{k+1}x - T^{k+1}x = S_i(S_i^kx - T^kx) + (S_iT^kx - T^{k+1}x)`. -/
theorem tendsto_pow_apply_of_tendsto {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter ι} {S : ι → E →L[𝕜] E} {T : E →L[𝕜] E}
    {C : ℝ} (hC : ∀ i, ‖S i‖ ≤ C) (h : ∀ x, Tendsto (fun i => S i x) l (𝓝 (T x))) (k : ℕ)
    (x : E) : Tendsto (fun i => (S i ^ k) x) l (𝓝 ((T ^ k) x)) := by
  induction k generalizing x with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    have h1 : Tendsto (fun i => S i ((S i ^ k) x - (T ^ k) x)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun i => (S i).le_of_opNorm_le (hC i) _) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ih x)).const_mul C
    simpa using h1.add (h ((T ^ k) x))

end Generic

namespace GTower

/-- `(1/2)^n → 0`. -/
theorem half_pow_tendsto : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem half_pow_le {n m : ℕ} (h : n ≤ m) : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem half_pow_succ (m : ℕ) : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ m / 2 := by
  rw [pow_succ]; ring

variable (𝔗 : GTower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem d_le {n m : ℕ} (h : n ≤ m) : 𝔗.d n ≤ 𝔗.d m :=
  monotone_nat_of_le_succ 𝔗.d_mono h

/-! ### The limit operator -/

omit [CompleteSpace H] in
/-- A vector of level `n` seen at a higher level `m`, with the accumulated defect
`Σ_{n<j≤m} η_j ≤ 2^{-n} − 2^{-m}`. -/
private theorem exists_up' (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (n : ℕ) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (𝔗.T m w) - J n (𝔗.T n v)‖ ≤ ((1 / 2) ^ n - (1 / 2) ^ m) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)) - J m (𝔗.T m w)‖ ≤ (1 / 2) ^ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (𝔗.T m w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      exact (𝔗.inter m w).trans (mul_le_mul_of_nonneg_right (𝔗.η_le _) (norm_nonneg _))
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)))
      (J m (𝔗.T m w)) (J n (𝔗.T n v))
    rw [half_pow_succ] at h1 ⊢
    linarith

/-- The compression $`J_nT_nJ_n^*` of $`T_n` to $`H`, i.e. $`T_n` extended by zero. -/
def compress (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (J n).toContinuousLinearMap ∘L 𝔗.T n ∘L adj (J n)

theorem compress_apply (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) (x : H) :
    𝔗.compress J n x = J n (𝔗.T n (adj (J n) x)) :=
  rfl

theorem norm_compress_le (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) : ‖𝔗.compress J n‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => by
    have h3 := (𝔗.T n).le_of_opNorm_le (𝔗.norm_T n) (adj (J n) x)
    have h2 := norm_adj_le (J n) x
    rw [compress_apply, LinearIsometry.norm_map]
    linarith

theorem compress_apply_J (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) (v : 𝔗.K n) :
    𝔗.compress J n (J n v) = J n (𝔗.T n v) := by
  rw [compress_apply, adj_J]

/-- Since $`J_m^*J_m = 1`, the powers of the compression are the compressions of the powers. -/
theorem compress_pow_apply (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (m k : ℕ) (x : H) :
    (𝔗.compress J m ^ (k + 1)) x = J m ((𝔗.T m ^ (k + 1)) (adj (J m) x)) := by
  induction k with
  | zero => simp [compress_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ' (𝔗.T m) (k + 1), mul_apply_eq_comp,
      compress_apply, adj_J]

/-- *(L1)* Let $`J_n \colon K_n \to H` be linear isometries into a complete inner product space with
$`J_{n+1}V_n = J_n` and $`\bigcup_n J_nK_n` dense. The compressions $`J_mT_mJ_m^*` converge strongly
to a bounded operator $`T` on $`H` with $`\|T\| \le 3` and $`\|TJ_n v - J_nT_n v\| \le 2^{-n}\|v\|`
for all $`n` and $`v \in K_n`.

For $`v \in K_n` the vectors $`J_mT_mv^{(m)}` form a Cauchy sequence by (T1), with increments at
most $`\eta_{m+1}\|v\|` and $`\sum_{m>n}\eta_m \le 2^{-n}`. -/
@[blueprint (uses := ["IspMinimal.IsEmbed"])]
theorem exists_limit_op (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 3 ∧
      (∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ (1 / 2) ^ n * ‖v‖) ∧
      ∀ x, Tendsto (fun m => 𝔗.compress J m x) atTop (𝓝 (T x)) := by
  set A := 𝔗.compress J
  have hA : ∀ m x, ‖A m x‖ ≤ 3 * ‖x‖ := fun m => (A m).le_of_opNorm_le (𝔗.norm_compress_le J m)
  have hAJ : ∀ m v, A m (J m v) = J m (𝔗.T m v) := 𝔗.compress_apply_J J
  have key : ∀ n (v : 𝔗.K n) m, n ≤ m →
      ‖A m (J n v) - J n (𝔗.T n v)‖ ≤ (1 / 2) ^ n * ‖v‖ := by
    intro n v m hm
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up' J hJ n v m hm
    rw [← hw, hAJ]
    have : 0 ≤ (1 / 2 : ℝ) ^ m * ‖v‖ := by positivity
    linarith
  have hC : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 12) (by linarith)
    have hs : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖x‖ + ε / 12)) atTop (𝓝 0) := by
      simpa using half_pow_tendsto.mul_const (‖x‖ + ε / 12)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + ε / 12 := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := hA m (x - J n v)
    have h3 := hA n (x - J n v)
    have h4 : (1 / 2 : ℝ) ^ n * ‖v‖ ≤ (1 / 2) ^ n * (‖x‖ + ε / 12) :=
      mul_le_mul_of_nonneg_left hvn (by positivity)
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (𝔗.T n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 3 * ‖x‖ := by
    intro x
    exact le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous 3 hL, L.mkContinuous_norm_le (by norm_num) hL, fun n v => ?_, hf⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (𝔗.T n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

/-! ### Polynomials of the limit operator as strong limits -/

/-- Let $`T` be the strong limit of the compressions $`J_mT_mJ_m^*`. For every polynomial $`p` and
$`x \in H`, $`J_m\,p(T_m)\,J_m^*x \to p(T)x` as $`m \to \infty`.

For $`k \ge 1`, $`J_mT_m^kJ_m^* = (J_mT_mJ_m^*)^k` since $`J_m^*J_m = 1`, and these powers converge
strongly to $`T^k` since $`\|J_mT_mJ_m^*\| \le 3`; for $`k = 0`, $`J_mJ_m^* = P_m \to 1`. -/
@[blueprint]
theorem aeval_tendsto (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hS : ∀ x, Tendsto (fun m => 𝔗.compress J m x) atTop (𝓝 (T x))) (p : ℂ[X]) (x : H) :
    Tendsto (fun m => J m (aeval (𝔗.T m) p (adj (J m) x))) atTop (𝓝 (aeval T p x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply]
    exact hp.add hq
  | monomial i a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, map_smul]
    refine Tendsto.const_smul ?_ a
    rcases i with _ | k
    · simp only [pow_zero, one_apply_eq_self]
      exact proj_tendsto' hJ x
    · simpa only [compress_pow_apply] using
        tendsto_pow_apply_of_tendsto (𝔗.norm_compress_le J) hS (k + 1) x

omit [CompleteSpace H] in
/-- A vector of level `n` seen at a higher level `m`: the accumulated `spill` for a polynomial of degree
`< d n`. -/
private theorem exists_up_aeval (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (n : ℕ) (p : ℂ[X]) (hp : p.natDegree < 𝔗.d n) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (aeval (𝔗.T m) p w) - J n (aeval (𝔗.T n) p v)‖ ≤
        l1 p * ((1 / 2) ^ n - (1 / 2) ^ m) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (aeval (𝔗.T (m + 1)) p (𝔗.V m w)) - J m (aeval (𝔗.T m) p w)‖ ≤
        l1 p * (1 / 2) ^ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (aeval (𝔗.T m) p w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      refine (𝔗.spill m p (hp.trans_le (𝔗.d_le hm)) w).trans ?_
      rw [mul_comm (l1 p)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (𝔗.η_le _) (l1_nonneg p)) (norm_nonneg _)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (aeval (𝔗.T (m + 1)) p (𝔗.V m w)))
      (J m (aeval (𝔗.T m) p w)) (J n (aeval (𝔗.T n) p v))
    rw [half_pow_succ] at h1 ⊢
    linarith

/-- Iterating (T2): for $`n \le m` and $`\deg p < d_n`,
$`\|p(T_m)\| \le \max(\|p(T_n)\|, 2\|p\|_1) + \|p\|_1(2^{-n} - 2^{-m})`. -/
@[blueprint]
theorem aeval_chain (p : ℂ[X]) (n m : ℕ) (hm : n ≤ m) (hp : p.natDegree < 𝔗.d n) :
    ‖aeval (𝔗.T m) p‖ ≤
      max ‖aeval (𝔗.T n) p‖ (2 * l1 p) + l1 p * ((1 / 2) ^ n - (1 / 2) ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := 𝔗.poly_le m p (hp.trans_le (𝔗.d_le hm))
    have h2 : 𝔗.η (m + 1) * l1 p ≤ (1 / 2) ^ (m + 1) * l1 p :=
      mul_le_mul_of_nonneg_right (𝔗.η_le _) (l1_nonneg p)
    have h3 : 0 ≤ l1 p * ((1 / 2) ^ n - (1 / 2) ^ m) :=
      mul_nonneg (l1_nonneg p) (sub_nonneg.mpr (half_pow_le hm))
    have h4 : max ‖aeval (𝔗.T m) p‖ (2 * l1 p) ≤
        max ‖aeval (𝔗.T n) p‖ (2 * l1 p) + l1 p * ((1 / 2) ^ n - (1 / 2) ^ m) :=
      max_le ih (le_trans (le_max_right _ _) (le_add_of_nonneg_right h3))
    rw [half_pow_succ] at h2 ⊢
    linarith

/-- The properties of the limit operator $`T` on $`H` that the rest of the proof uses: (L1)
$`\|T\| \le 3` and $`\|TJ_nv - J_nT_nv\| \le 2^{-n}\|v\|`, and (L2) for every $`n`, every polynomial
$`p` with $`\deg p < d_n` and every $`v \in K_n`,
$$`\|p(T)J_nv - J_n\,p(T_n)v\| \le 2^{-n}\|p\|_1\|v\|, \qquad
\|p(T)\| \le \max(\|p(T_n)\|, 2\|p\|_1) + 2^{-n}\|p\|_1.` -/
@[blueprint]
structure IsLimit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  /-- (L1) $`\|T\| \le 3` -/
  norm_le : ‖T‖ ≤ 3
  /-- (L1) $`\|TJ_nv - J_nT_nv\| \le 2^{-n}\|v\|` -/
  inter : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ (1 / 2) ^ n * ‖v‖
  /-- (L2) $`\|p(T)J_nv - J_n\,p(T_n)v\| \le 2^{-n}\|p\|_1\|v\|` -/
  aeval_inter : ∀ n (p : ℂ[X]), p.natDegree < 𝔗.d n → ∀ v : 𝔗.K n,
    ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ l1 p * (1 / 2) ^ n * ‖v‖
  /-- (L2) $`\|p(T)\| \le \max(\|p(T_n)\|, 2\|p\|_1) + 2^{-n}\|p\|_1` -/
  aeval_norm : ∀ n (p : ℂ[X]), p.natDegree < 𝔗.d n →
    ‖aeval T p‖ ≤ max ‖aeval (𝔗.T n) p‖ (2 * l1 p) + l1 p * (1 / 2) ^ n

/-- An operator $`T` with property (L1) that is the strong limit of the compressions $`J_mT_mJ_m^*`
also has property (L2), by {name}`aeval_tendsto` and {name}`aeval_chain`. -/
@[blueprint]
theorem isLimit_of_inter (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 3)
    (hi : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ (1 / 2) ^ n * ‖v‖)
    (hS : ∀ x, Tendsto (fun m => 𝔗.compress J m x) atTop (𝓝 (T x))) :
    𝔗.IsLimit J T := by
  have hinter : ∀ n (p : ℂ[X]), p.natDegree < 𝔗.d n → ∀ v : 𝔗.K n,
      ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ l1 p * (1 / 2) ^ n * ‖v‖ := by
    intro n p hp v
    have hlim := ((𝔗.aeval_tendsto J hJ T hS p (J n v)).sub_const (J n (aeval (𝔗.T n) p v))).norm
    refine le_of_tendsto' ((tendsto_add_atTop_iff_nat n).mpr hlim) fun k => ?_
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up_aeval J hJ n p hp v (k + n) (Nat.le_add_left n k)
    have hw' : adj (J (k + n)) (J n v) = w := by rw [← hw, adj_J]
    simp only [hw']
    refine hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (l1_nonneg p)) (norm_nonneg _))
    have : (0 : ℝ) ≤ (1 / 2) ^ (k + n) := by positivity
    linarith
  refine ⟨hT, hi, hinter, fun n p hp => ?_⟩
  set C := max ‖aeval (𝔗.T n) p‖ (2 * l1 p) + l1 p * (1 / 2) ^ n with hCdef
  have hC : 0 ≤ C := by
    have := mul_nonneg (l1_nonneg p) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n)
    have := (norm_nonneg (aeval (𝔗.T n) p)).trans (le_max_left _ (2 * l1 p))
    linarith
  have hlev : ∀ m, n ≤ m → ∀ v : 𝔗.K m, ‖aeval T p (J m v)‖ ≤ C * ‖J m v‖ := by
    intro m hm v
    have h1 := hinter m p (hp.trans_le (𝔗.d_le hm)) v
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (𝔗.aeval_chain p n m hm hp) v
    have h3 := norm_sub_norm_le (aeval T p (J m v)) (J m (aeval (𝔗.T m) p v))
    rw [LinearIsometry.norm_map] at h3 ⊢
    rw [hCdef]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hclosed : IsClosed {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} :=
    isClosed_le (aeval T p).continuous.norm (continuous_const.mul continuous_norm)
  have hx : x ∈ closure {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN (max N n) (le_max_left _ _)
    refine ⟨J _ v, hlev _ (le_max_right _ _) v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hclosed.closure_eq] at hx

/-- *Limit operator.* For isometries $`J_n` as in {name}`exists_limit_op`, there is a bounded operator
$`T` on $`H` with the properties (L1) and (L2). -/
@[blueprint]
theorem exists_limit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimit J T := by
  obtain ⟨T, hT, hi, hS⟩ := 𝔗.exists_limit_op J hJ
  exact ⟨T, 𝔗.isLimit_of_inter J hJ T hT hi hS⟩

/-! ### Consequences for the class `cls n` -/

variable {𝔗}

omit [CompleteSpace H] in
/-- If $`\deg q < d_n`, $`\|q\|_1 \le 1` and $`\|q(T_n)\| \le 1`, in particular if
$`q(T_n) \in \mathcal C_n`, then $`\|q(T)\| \le 3`. This is where the $`\ell^1` bound in the
definition of $`\mathcal C_n` replaces contractivity: $`q(T)` is bounded on all of $`H` by a
constant independent of $`n`. -/
@[blueprint]
theorem IsLimit.cls_norm {J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H} (hT : 𝔗.IsLimit J T)
    (n : ℕ) (q : ℂ[X]) (hq : q.natDegree < 𝔗.d n) (hl : l1 q ≤ 1) (hA : ‖aeval (𝔗.T n) q‖ ≤ 1) :
    ‖aeval T q‖ ≤ 3 := by
  have h1 := hT.aeval_norm n q hq
  have h2 : max ‖aeval (𝔗.T n) q‖ (2 * l1 q) ≤ 2 := max_le (by linarith) (by linarith)
  have h3 : l1 q * (1 / 2) ^ n ≤ 1 * 1 :=
    mul_le_mul hl (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
  linarith

omit [CompleteSpace H] in
/-- If $`\deg q < d_n` and $`\|q\|_1 \le 1`, then $`\|q(T)J_nv - J_n\,q(T_n)v\| \le 2^{-n}\|v\|`. -/
@[blueprint]
theorem IsLimit.cls_inter {J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H} (hT : 𝔗.IsLimit J T)
    (n : ℕ) (q : ℂ[X]) (hq : q.natDegree < 𝔗.d n) (hl : l1 q ≤ 1) (v : 𝔗.K n) :
    ‖aeval T q (J n v) - J n (aeval (𝔗.T n) q v)‖ ≤ (1 / 2) ^ n * ‖v‖ := by
  refine (hT.aeval_inter n q hq v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_of_le_one_left (by positivity) hl

end GTower

end Hyp
