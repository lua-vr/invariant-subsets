import Subset.TowerLemmas

/-!
# The limit operator of a tower

The limit operator of a tower (`overleaf/subset.tex`, §5.c): Proposition 5.3 (`prop:limit`), parts
(a) and (b).

The limit space $`H` is any complete inner product space with isometries `ι n : K n → H` such that
`ι (n+1) ∘ V n = ι n` and `⋃ ι n (K n)` is dense: `IspMinimal.IsEmbed 𝔗.V ι`. Such $`\iota` exist in
$`\ell^2(\mathbb N, \mathbb C)` (`Tower.exists_embed`). The projections are
$`P_n = \iota_n \iota_n^\dagger`.

* `Tower.IsLimitOp ι T`: $`\iota_n T_n \iota_n^\dagger \to T` strongly-\*;
* `Tower.limit_a`: Proposition 5.3(a);
* `Tower.IsLimitOp.transfer`, `.transfer_adj`, `.transfer_norm` : Proposition 5.3(b), (5.5) and
  (5.6).

The generic part (strong limits of compressions $`\iota_m B_m \iota_m^\dagger` of operators $`B_m`
on $`K_m`) is applied to $`B_m = T_m` and to $`B_m = T_m^\dagger`; it adapts the proofs of
`Minimal/Limit.lean`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj)

/-! ## Projections onto an increasing union -/

section Proj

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
  exact lt_of_le_of_lt ((IspMinimal.norm_sub_proj_le (J n) x v).trans hv) (by linarith)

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

end Proj

/-! ## Tails of a series dominated by $`\sum 2^{-n}` -/

/-- The tail $`\sum_{j > n} \varepsilon_j`. -/
def tail (ε : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, ε (n + 1 + j)

section Tail

variable {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε (n + 1)) (hε : ∀ n, ε (n + 1) ≤ (1 / 2) ^ (n + 1))
include hε0 hε

theorem summable_tail (n : ℕ) : Summable fun j : ℕ => ε (n + 1 + j) := by
  have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (n + 1 + j) := by
    simp only [pow_add]
    exact summable_geometric_two.mul_left _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hg
  · rw [show n + 1 + j = n + j + 1 by ring]; exact hε0 _
  · rw [show n + 1 + j = n + j + 1 by ring]; exact hε _

theorem tail_eq (n : ℕ) : tail ε n = ε (n + 1) + tail ε (n + 1) := by
  rw [tail, (summable_tail hε0 hε n).tsum_eq_zero_add, tail]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  rw [show n + 1 + (j + 1) = n + 1 + 1 + j by ring]

theorem tail_nonneg (n : ℕ) : 0 ≤ tail ε n :=
  tsum_nonneg fun j => by rw [show n + 1 + j = n + j + 1 by ring]; exact hε0 _

theorem sum_le_tail (n k : ℕ) : ∑ j ∈ Finset.range k, ε (n + 1 + j) ≤ tail ε n :=
  (summable_tail hε0 hε n).sum_le_tsum _
    fun j _ => by rw [show n + 1 + j = n + j + 1 by ring]; exact hε0 _

theorem tail_le (n : ℕ) : tail ε n ≤ (1 / 2) ^ n := by
  have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (n + 1 + j) := by
    simp only [pow_add]
    exact summable_geometric_two.mul_left _
  have h1 : tail ε n ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (n + 1 + j) :=
    (summable_tail hε0 hε n).tsum_le_tsum
      (fun j => by rw [show n + 1 + j = n + j + 1 by ring]; exact hε _) hg
  have h2 : ∑' j : ℕ, (1 / 2 : ℝ) ^ (n + 1 + j) = (1 / 2) ^ n := by
    simp only [pow_add]
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  exact h1.trans_eq h2

theorem tail_anti (n : ℕ) : tail ε (n + 1) ≤ tail ε n := by
  rw [tail_eq hε0 hε n]; linarith [hε0 n]

theorem tail_antitone {n m : ℕ} (h : n ≤ m) : tail ε m ≤ tail ε n :=
  antitone_nat_of_succ_le (tail_anti hε0 hε) h

theorem tail_tendsto : Tendsto (tail ε) atTop (𝓝 0) :=
  squeeze_zero (tail_nonneg hε0 hε) (tail_le hε0 hε)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Tail

/-! ## Strong limits of compressions -/

section Generic

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, FiniteDimensional ℂ (K n)] (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (J : ∀ n, K n →ₗᵢ[ℂ] H)

/-- $`V_{n+k,n} = V_{n+k-1} \cdots V_n : K_n \to K_{n+k}`. -/
def upV (n : ℕ) : ∀ k : ℕ, K n →ₗᵢ[ℂ] K (n + k)
  | 0 => LinearIsometry.id
  | k + 1 => (V (n + k)).comp (upV n k)

theorem upV_succ (n k : ℕ) (v : K n) : upV V n (k + 1) v = V (n + k) (upV V n k v) := rfl

variable {V J}

omit [CompleteSpace H] in
theorem J_upV (hJ : IsEmbed V J) (n k : ℕ) (v : K n) : J (n + k) (upV V n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [upV_succ]; exact (hJ.comp (n + k) _).trans ih

theorem adj_J_upV (hJ : IsEmbed V J) (n k : ℕ) (v : K n) :
    adj (J (n + k)) (J n v) = upV V n k v := by
  rw [← J_upV hJ n k v, adj_J]

variable (J)

/-- The compression $`\iota_n B \iota_n^\dagger` of an operator $`B` on $`K_n`. -/
def compr (B : ∀ n, K n →L[ℂ] K n) (n : ℕ) : H →L[ℂ] H :=
  (J n).toContinuousLinearMap ∘L B n ∘L adj (J n)

theorem compr_apply (B : ∀ n, K n →L[ℂ] K n) (n : ℕ) (x : H) :
    compr J B n x = J n (B n (adj (J n) x)) := rfl

theorem norm_compr_le (B : ∀ n, K n →L[ℂ] K n) {C : ℝ} (hC : ∀ n, ‖B n‖ ≤ C) (n : ℕ) :
    ‖compr J B n‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC n)) fun x => by
    rw [compr_apply, LinearIsometry.norm_map]
    exact ((B n).le_of_opNorm_le (hC n) _).trans
      (mul_le_mul_of_nonneg_left (norm_adj_le (J n) x) ((norm_nonneg _).trans (hC n)))

theorem compr_pow_apply (B : ∀ n, K n →L[ℂ] K n) (m k : ℕ) (x : H) :
    (compr J B m ^ (k + 1)) x = J m ((B m ^ (k + 1)) (adj (J m) x)) := by
  induction k with
  | zero => simp [compr_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ' (B m) (k + 1), mul_apply_eq_comp,
      compr_apply, adj_J]

theorem adjoint_compr (B : ∀ n, K n →L[ℂ] K n) (n : ℕ) :
    adjoint (compr J B n) = compr J (fun n => adjoint (B n)) n := by
  rw [compr, compr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adj,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

variable {J}

omit [CompleteSpace H] in
/-- Telescoping along the levels $`n, \dots, n + k - 1`. -/
theorem tele (hJ : IsEmbed V J) (F : ∀ m, K m →L[ℂ] K m) (n : ℕ) (c : ℝ) (ε : ℕ → ℝ)
    (h : ∀ m, n ≤ m → ∀ w : K m, ‖F (m + 1) (V m w) - V m (F m w)‖ ≤ ε (m + 1) * c * ‖w‖)
    (k : ℕ) (u : K n) :
    ‖J (n + k) (F (n + k) (upV V n k u)) - J n (F n u)‖ ≤
      (∑ j ∈ Finset.range k, ε (n + 1 + j)) * c * ‖u‖ := by
  induction k with
  | zero => simp [upV]
  | succ k ih =>
    have hnorm : ‖upV V n k u‖ = ‖u‖ := (upV V n k).norm_map u
    have h1 : ‖J (n + (k + 1)) (F (n + (k + 1)) (upV V n (k + 1) u))
        - J (n + k) (F (n + k) (upV V n k u))‖ ≤ ε (n + 1 + k) * c * ‖u‖ := by
      rw [← hJ.comp (n + k) (F (n + k) (upV V n k u)), upV_succ]
      change ‖J (n + k + 1) _ - J (n + k + 1) _‖ ≤ _
      rw [← map_sub, LinearIsometry.norm_map, ← hnorm, show n + 1 + k = n + k + 1 by ring]
      exact h (n + k) (Nat.le_add_right n k) _
    have h2 := norm_sub_le_norm_sub_add_norm_sub
      (J (n + (k + 1)) (F (n + (k + 1)) (upV V n (k + 1) u)))
      (J (n + k) (F (n + k) (upV V n k u))) (J n (F n u))
    rw [Finset.sum_range_succ, add_mul, add_mul]
    linarith

/-- If $`\|B_{m+1} V_m - V_m B_m\| \le \varepsilon_{m+1}` with $`\varepsilon_{m+1} \le 2^{-m-1}` and
$`\|B_m\| \le C`, the compressions $`\iota_m B_m \iota_m^\dagger` converge strongly to an operator
$`L` with $`\|L\| \le C` and $`\|L \iota_n - \iota_n B_n\| \le \sum_{j>n} \varepsilon_j`. -/
theorem exists_strong_limit (hJ : IsEmbed V J) (B : ∀ n, K n →L[ℂ] K n) {C : ℝ}
    (hC : ∀ n, ‖B n‖ ≤ C) {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε (n + 1))
    (hε : ∀ n, ε (n + 1) ≤ (1 / 2) ^ (n + 1))
    (hB : ∀ m (w : K m), ‖B (m + 1) (V m w) - V m (B m w)‖ ≤ ε (m + 1) * ‖w‖) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ C ∧ (∀ x, Tendsto (fun m => compr J B m x) atTop (𝓝 (L x))) ∧
      ∀ n (v : K n), ‖L (J n v) - J n (B n v)‖ ≤ tail ε n * ‖v‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set A := compr J B
  have hA : ∀ m x, ‖A m x‖ ≤ C * ‖x‖ := fun m => (A m).le_of_opNorm_le (norm_compr_le J B hC m)
  have hAJ : ∀ m v, A m (J m v) = J m (B m v) := fun m v => by
    change J m (B m (adj (J m) (J m v))) = _
    rw [adj_J]
  have key : ∀ n (v : K n) m, n ≤ m → ‖A m (J n v) - J n (B n v)‖ ≤ tail ε n * ‖v‖ := by
    intro n v m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h := tele hJ B n 1 ε (fun m _ w => by simpa using hB m w) k v
    change ‖J (n + k) (B (n + k) (adj (J (n + k)) (J n v))) - _‖ ≤ _
    rw [adj_J_upV hJ]
    refine h.trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (sum_le_tail hε0 hε n k) (norm_nonneg _)
  have hCau : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro e he
    set δ := e / (6 * (C + 1)) with hδ
    have hδpos : 0 < δ := by positivity
    have hCδ : 2 * (C * δ) ≤ e / 3 := by
      rw [hδ]
      have : C * (e / (6 * (C + 1))) ≤ e / 6 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    obtain ⟨N, hN⟩ := hJ.dense x δ hδpos
    have hs : Tendsto (fun n : ℕ => tail ε n * (‖x‖ + δ)) atTop (𝓝 0) := by
      simpa using (tail_tendsto hε0 hε).mul_const (‖x‖ + δ)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < e / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + δ := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := (hA m (x - J n v)).trans (mul_le_mul_of_nonneg_left hv hC0)
    have h3 := (hA n (x - J n v)).trans (mul_le_mul_of_nonneg_left hv hC0)
    have h4 : tail ε n * ‖v‖ ≤ tail ε n * (‖x‖ + δ) :=
      mul_le_mul_of_nonneg_left hvn (tail_nonneg hε0 hε n)
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (B n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (B n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (B n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hCau x)
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ C * ‖x‖ := fun x => le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous C hL, L.mkContinuous_norm_le hC0 hL, hf, fun n v => ?_⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (B n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

/-- If the compressions of $`B_m` converge strongly to $`L`, then
$`\iota_m p(B_m) \iota_m^\dagger \to p(L)` strongly, for every polynomial $`p`. -/
theorem aeval_tendsto (hJ : IsEmbed V J) (B : ∀ n, K n →L[ℂ] K n) {C : ℝ} (hC : ∀ n, ‖B n‖ ≤ C)
    (L : H →L[ℂ] H) (hL : ∀ x, Tendsto (fun m => compr J B m x) atTop (𝓝 (L x))) (p : ℂ[X])
    (x : H) : Tendsto (fun m => J m (aeval (B m) p (adj (J m) x))) atTop (𝓝 (aeval L p x)) := by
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
    · simpa only [compr_pow_apply] using
        tendsto_pow_apply_of_tendsto (norm_compr_le J B hC) hL (k + 1) x

/-- Transfer of a polynomial to the limit: the errors of the levels $`m \ge n` add up to the
tail. -/
theorem transfer_of_tendsto (hJ : IsEmbed V J) (B : ∀ n, K n →L[ℂ] K n) {C : ℝ}
    (hC : ∀ n, ‖B n‖ ≤ C) (L : H →L[ℂ] H)
    (hL : ∀ x, Tendsto (fun m => compr J B m x) atTop (𝓝 (L x)))
    {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε (n + 1)) (hε : ∀ n, ε (n + 1) ≤ (1 / 2) ^ (n + 1))
    (p : ℂ[X]) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m, n ≤ m → ∀ w : K m,
      ‖aeval (B (m + 1)) p (V m w) - V m (aeval (B m) p w)‖ ≤ ε (m + 1) * c * ‖w‖) (u : K n) :
    ‖aeval L p (J n u) - J n (aeval (B n) p u)‖ ≤ tail ε n * c * ‖u‖ := by
  have hlim := ((aeval_tendsto hJ B hC L hL p (J n u)).sub_const (J n (aeval (B n) p u))).norm
  refine le_of_tendsto' ((tendsto_add_atTop_iff_nat n).mpr hlim) fun k => ?_
  rw [add_comm k n, adj_J_upV hJ]
  refine (tele hJ (fun m => aeval (B m) p) n c ε h k u).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_le_tail hε0 hε n k) hc) (norm_nonneg _)

/-- A bound for $`\|p(B_m)\|`, $`m \ge n`, passes to the limit. -/
theorem norm_aeval_le_of_tendsto (hJ : IsEmbed V J) (B : ∀ n, K n →L[ℂ] K n) {C : ℝ}
    (hC : ∀ n, ‖B n‖ ≤ C) (L : H →L[ℂ] H)
    (hL : ∀ x, Tendsto (fun m => compr J B m x) atTop (𝓝 (L x)))
    (p : ℂ[X]) (n : ℕ) {R : ℝ} (h : ∀ m, n ≤ m → ‖aeval (B m) p‖ ≤ R) : ‖aeval L p‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (h n le_rfl)
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x => ?_
  refine le_of_tendsto (aeval_tendsto hJ B hC L hL p x).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [LinearIsometry.norm_map]
  exact ((aeval (B m) p).le_of_opNorm_le (h m hm) _).trans
    (mul_le_mul_of_nonneg_left (norm_adj_le _ x) hR)

end Generic

/-! ## The limit operator of a tower -/

namespace Tower

variable (𝔗 : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem d_mono {n m : ℕ} (h : n ≤ m) : 𝔗.d n ≤ 𝔗.d m :=
  monotone_nat_of_le_succ (fun n => by have := 𝔗.two_mul_d_le n; unfold d; omega) h

theorem d_lt (n : ℕ) : 𝔗.d n < 𝔗.d (n + 1) := by
  have := 𝔗.two_mul_d_le n
  have := 𝔗.d_pos n
  unfold d at *
  omega

/-- Isometric embeddings $`\iota_n : K_n \to \ell^2(\mathbb N, \mathbb C)` with
$`\iota_{n+1} V_n = \iota_n` and dense union. -/
theorem exists_embed : ∃ ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, IsEmbed 𝔗.V ι :=
  IspMinimal.exists_embed 𝔗.K 𝔗.V 𝔗.d_lt

theorem η_nonneg' (n : ℕ) : 0 ≤ 𝔗.η (n + 1) := (𝔗.η_pos n).le

theorem ηTail_eq (n : ℕ) : 𝔗.ηTail n = 𝔗.η (n + 1) + 𝔗.ηTail (n + 1) :=
  tail_eq 𝔗.η_nonneg' 𝔗.η_le n

theorem ηTail_nonneg (n : ℕ) : 0 ≤ 𝔗.ηTail n := tail_nonneg 𝔗.η_nonneg' 𝔗.η_le n

/-- $`\tilde{\eta}_n \le 2^{-n}`. -/
theorem ηTail_le (n : ℕ) : 𝔗.ηTail n ≤ (1 / 2) ^ n := tail_le 𝔗.η_nonneg' 𝔗.η_le n

theorem ηTail_le_one (n : ℕ) : 𝔗.ηTail n ≤ 1 :=
  (𝔗.ηTail_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem ηTail_antitone {n m : ℕ} (h : n ≤ m) : 𝔗.ηTail m ≤ 𝔗.ηTail n :=
  tail_antitone 𝔗.η_nonneg' 𝔗.η_le h

theorem ηTail_tendsto : Tendsto 𝔗.ηTail atTop (𝓝 0) := tail_tendsto 𝔗.η_nonneg' 𝔗.η_le

theorem ηSum_le (n : ℕ) : 𝔗.ηSum n ≤ 𝔗.ηTail 0 := by
  refine le_trans (le_of_eq ?_) (sum_le_tail 𝔗.η_nonneg' 𝔗.η_le 0 n)
  exact Finset.sum_congr rfl fun j _ => by rw [zero_add, add_comm]

/-- $`\sup_n \|T_n\| \le 1 + \tau_0 + \tilde{\eta}_0`, termwise. -/
theorem norm_T_le' (n : ℕ) : ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηTail 0 :=
  (𝔗.norm_T_le n).trans (by have := 𝔗.ηSum_le n; linarith)

theorem norm_T_le_three (n : ℕ) : ‖𝔗.T n‖ ≤ 3 := by
  have := 𝔗.norm_T_le' n
  have := 𝔗.τ_le 0
  have := 𝔗.ηTail_le_one 0
  linarith

theorem bddAbove_norm_T : BddAbove (Set.range fun n => ‖𝔗.T n‖) :=
  ⟨3, by rintro _ ⟨n, rfl⟩; exact 𝔗.norm_T_le_three n⟩

/-- The _limit operator_ of a tower is the strong-$`*` limit $`T` of the operators
$`\iota_nT_n\iota_n^*` on $`\ell^2`.

In Lean, the predicate states that $`T` is this limit, for given compatible isometric
embeddings $`\iota_n`; its existence is part (a) of Proposition 5.3. -/
@[blueprint "def:limit-operator"]
structure IsLimitOp (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  /-- $`\iota_nT_n\iota_n^* \to T` strongly -/
  tendsto : ∀ x, Tendsto (fun n => compr ι 𝔗.T n x) atTop (𝓝 (T x))
  /-- $`(\iota_nT_n\iota_n^*)^* \to T^*` strongly -/
  tendsto_adj : ∀ x, Tendsto (fun n => adjoint (compr ι 𝔗.T n) x) atTop (𝓝 (adjoint T x))

variable {𝔗}

theorem IsLimitOp.tendsto_adj' {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}
    (hT : 𝔗.IsLimitOp ι T) (x : H) :
    Tendsto (fun n => compr ι (fun n => adjoint (𝔗.T n)) n x) atTop (𝓝 (adjoint T x)) := by
  simpa only [adjoint_compr] using hT.tendsto_adj x

/-- $`\|T\| \le \sup_n \|T_n\|` for a limit operator. -/
theorem IsLimitOp.norm_le {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H} (hT : 𝔗.IsLimitOp ι T) :
    ‖T‖ ≤ ⨆ n, ‖𝔗.T n‖ := by
  have hsup : ∀ n, ‖𝔗.T n‖ ≤ ⨆ n, ‖𝔗.T n‖ := le_ciSup 𝔗.bddAbove_norm_T
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hsup 0)) fun x => ?_
  refine le_of_tendsto' (hT.tendsto x).norm fun n => ?_
  exact (compr ι 𝔗.T n).le_of_opNorm_le (norm_compr_le ι 𝔗.T hsup n) x

variable (𝔗)

/-- $`T_{m+1} V_m - V_m T_m` and its adjoint analogue: (5.2) for $`p(z) = z`, pointwise. -/
theorem inter_apply (m : ℕ) (w : 𝔗.K m) :
    ‖𝔗.T (m + 1) (𝔗.V m w) - 𝔗.V m (𝔗.T m w)‖ ≤ 𝔗.η (m + 1) * ‖w‖ := by
  have h := 𝔗.rl_spill m X (by rw [natDegree_X]; exact 𝔗.d_pos m)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
  rw [aeval_X, aeval_X, hl, mul_one] at h
  exact ContinuousLinearMap.le_of_opNorm_le _ h w

theorem inter_adj_apply (m : ℕ) (w : 𝔗.K m) :
    ‖adjoint (𝔗.T (m + 1)) (𝔗.V m w) - 𝔗.V m (adjoint (𝔗.T m) w)‖ ≤ 𝔗.η (m + 1) * ‖w‖ := by
  have h := 𝔗.rl_spill_adj m X (by rw [natDegree_X]; exact 𝔗.d_pos m)
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
  rw [aeval_X, aeval_X, hl, mul_one] at h
  exact ContinuousLinearMap.le_of_opNorm_le _ h w

/-- *Proposition 5.3(a)* (`prop:limit`). The operators $`\iota_n T_n \iota_n^\dagger` converge
strongly-\* to an operator $`T` on $`H`, the limit operator of the tower, and
$`\|T\| \le \sup_n \|T_n\| \le 1 + \tau_0 + \tilde{\eta}_0`. -/
theorem limit_a (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hι : IsEmbed 𝔗.V ι) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimitOp ι T ∧
      ‖T‖ ≤ ⨆ n, ‖𝔗.T n‖ ∧ ⨆ n, ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηTail 0 := by
  obtain ⟨L, -, hL, -⟩ := exists_strong_limit hι 𝔗.T 𝔗.norm_T_le_three 𝔗.η_nonneg' 𝔗.η_le
    𝔗.inter_apply
  have hC' : ∀ n, ‖adjoint (𝔗.T n)‖ ≤ 3 := fun n => by
    rw [LinearIsometryEquiv.norm_map]; exact 𝔗.norm_T_le_three n
  obtain ⟨L', -, hL', -⟩ := exists_strong_limit hι (fun n => adjoint (𝔗.T n)) hC' 𝔗.η_nonneg'
    𝔗.η_le 𝔗.inter_adj_apply
  have hadj : L' = adjoint L := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    refine tendsto_nhds_unique (Filter.Tendsto.inner (𝕜 := ℂ) (hL' x) tendsto_const_nhds) ?_
    have h2 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := x)) (hL y)
    refine h2.congr fun n => ?_
    rw [← adjoint_compr, ContinuousLinearMap.adjoint_inner_left]
  have hT : 𝔗.IsLimitOp ι L := ⟨hL, fun x => by
    rw [← hadj]
    simpa only [adjoint_compr] using hL' x⟩
  exact ⟨L, hT, hT.norm_le, ciSup_le 𝔗.norm_T_le'⟩

variable {𝔗}

section Transfer

variable {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- *Proposition 5.3(b)*, (5.5) `eq:transfer`, first part: for $`\deg p \le d_n`,
$`\|p(T) \iota_n - \iota_n p(T_n)\| \le \tilde{\eta}_n |p|_1`. -/
theorem IsLimitOp.transfer (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval T p ∘L (ι n).toContinuousLinearMap - (ι n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖
      ≤ 𝔗.ηTail n * l1 p := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (𝔗.ηTail_nonneg n) (l1_nonneg p)) fun u => ?_
  refine transfer_of_tendsto hι 𝔗.T 𝔗.norm_T_le_three T hT.tendsto 𝔗.η_nonneg' 𝔗.η_le p n
    (l1_nonneg p) (fun m hm w => ?_) u
  exact ContinuousLinearMap.le_of_opNorm_le _ (𝔗.rl_spill m p (hp.trans (𝔗.d_mono hm))) w

/-- *Proposition 5.3(b)*, (5.5) `eq:transfer`, second part: for $`\deg p \le d_n`,
$`\|p(T)^\dagger \iota_n - \iota_n p(T_n)^\dagger\| \le \tilde{\eta}_n |p|_1`. -/
theorem IsLimitOp.transfer_adj (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖adjoint (aeval T p) ∘L (ι n).toContinuousLinearMap
      - (ι n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.ηTail n * l1 p := by
  have hC' : ∀ n, ‖adjoint (𝔗.T n)‖ ≤ 3 := fun n => by
    rw [LinearIsometryEquiv.norm_map]; exact 𝔗.norm_T_le_three n
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (𝔗.ηTail_nonneg n) (l1_nonneg p)) fun u => ?_
  have := transfer_of_tendsto hι (fun n => adjoint (𝔗.T n)) hC' (adjoint T) hT.tendsto_adj'
    𝔗.η_nonneg' 𝔗.η_le (p.map (starRingEnd ℂ)) n (l1_nonneg p) (fun m hm w => ?_) u
  · simp only [aeval_adjoint] at this
    exact this
  · simp only [aeval_adjoint]
    exact ContinuousLinearMap.le_of_opNorm_le _ (𝔗.rl_spill_adj m p (hp.trans (𝔗.d_mono hm))) w

omit [CompleteSpace H] in
/-- Iterating (5.3): for $`n \le m` and $`\deg p \le d_n`,
$`\|p(T_m)\| \le \max\{\|p(T_n)\|, (1 + \tau_n)|p|_1\} + (\tilde{\eta}_n - \tilde{\eta}_m)|p|_1`. -/
theorem norm_aeval_chain (𝔗 : Tower) (n m : ℕ) (hm : n ≤ m) (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T m) p‖ ≤
      max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + (𝔗.ηTail n - 𝔗.ηTail m) * l1 p := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := 𝔗.rl_norm m p (hp.trans (𝔗.d_mono hm))
    have h2 : (1 + 𝔗.τ m) * l1 p ≤ (1 + 𝔗.τ n) * l1 p :=
      mul_le_mul_of_nonneg_right (by have := 𝔗.τ_antitone hm; linarith) (l1_nonneg p)
    have h3 : 0 ≤ (𝔗.ηTail n - 𝔗.ηTail m) * l1 p :=
      mul_nonneg (sub_nonneg.2 (𝔗.ηTail_antitone hm)) (l1_nonneg p)
    have h4 : max ‖aeval (𝔗.T m) p‖ ((1 + 𝔗.τ m) * l1 p) ≤
        max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + (𝔗.ηTail n - 𝔗.ηTail m) * l1 p :=
      max_le ih (h2.trans ((le_max_right _ _).trans (le_add_of_nonneg_right h3)))
    have h5 := 𝔗.ηTail_eq m
    have h6 : (𝔗.ηTail n - 𝔗.ηTail (m + 1)) * l1 p =
        (𝔗.ηTail n - 𝔗.ηTail m) * l1 p + 𝔗.η (m + 1) * l1 p := by rw [h5]; ring
    linarith

/-- *Proposition 5.3(b)*, (5.6) `eq:transfer-norm`: for $`\deg p \le d_n`,
$`\|p(T)\| \le \max\{\|p(T_n)\|, (1 + \tau_n)|p|_1\} + \tilde{\eta}_n |p|_1`. -/
theorem IsLimitOp.transfer_norm (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval T p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.ηTail n * l1 p := by
  refine norm_aeval_le_of_tendsto hι 𝔗.T 𝔗.norm_T_le_three T hT.tendsto p n fun m hm => ?_
  refine (norm_aeval_chain 𝔗 n m hm p hp).trans ?_
  have : (𝔗.ηTail n - 𝔗.ηTail m) * l1 p ≤ 𝔗.ηTail n * l1 p :=
    mul_le_mul_of_nonneg_right (by have := 𝔗.ηTail_nonneg m; linarith) (l1_nonneg p)
  linarith

/-- Pointwise form of (5.5). -/
theorem IsLimitOp.transfer_apply (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) (p : ℂ[X])
    (hp : p.natDegree ≤ 𝔗.d n) (u : 𝔗.K n) :
    ‖aeval T p (ι n u) - ι n (aeval (𝔗.T n) p u)‖ ≤ 𝔗.ηTail n * l1 p * ‖u‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (hT.transfer hι n p hp) u

/-- Pointwise form of (5.5), adjoints. -/
theorem IsLimitOp.transfer_adj_apply (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (p : ℂ[X]) (hp : p.natDegree ≤ 𝔗.d n) (u : 𝔗.K n) :
    ‖adjoint (aeval T p) (ι n u) - ι n (adjoint (aeval (𝔗.T n) p) u)‖ ≤ 𝔗.ηTail n * l1 p * ‖u‖ :=
  ContinuousLinearMap.le_of_opNorm_le _ (hT.transfer_adj hι n p hp) u

end Transfer

end Tower

end Subset
