import Subset.SharpTower
import Subset.Spectrum
import Subset.Hypercyclic

/-!
# Properties of the limit operator

The limit operator of a tower (`overleaf/subset.tex`, §5.c–§5.f): Proposition 5.3 (`prop:limit`),
Lemma 5.4 (`lem:paths`), Proposition 5.5 (`prop:universal-cyclicity`), Proposition 5.6
(`prop:conv-level`) and Proposition 5.7 (`prop:tower-spectrum`).

The proofs of Propositions 5.3 and 5.5 and of Lemma 5.4 are those of `Subset/LimitOp.lean`,
`Subset/Fibers.lean` and `Subset/Cyclic.lean`; here they are stated in the form of the paper.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj adj_J inner_adj norm_adj_le proj norm_sub_proj_le)

section ApSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Besides the spectrum $`\sigma(T)` and the spectral radius $`r(T)`, we use the approximate point
spectrum $`\sigma_{\mathrm{ap}}(T)` and the Fredholm essential spectrum $`\sigma_{\mathrm{ess}}(T)`,
the set of $`\lambda\in\mathbb C` for which $`T-\lambda I` is not Fredholm. -/
@[blueprint "def:ess-spectrum"]
def apSpectrum (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∀ ε > 0, ∃ x : H, ‖x‖ = 1 ∧ ‖A x - z • x‖ < ε}

omit [CompleteSpace H] in
/-- $`\sigma_{\mathrm{ap}}(A) \subseteq \sigma(A)`: an invertible operator is bounded below. -/
theorem apSpectrum_subset_spectrum (A : H →L[ℂ] H) : apSpectrum A ⊆ spectrum ℂ A := by
  intro z hz
  by_contra hcon
  rw [spectrum.mem_iff, not_not] at hcon
  have hu : IsUnit (A - z • (1 : H →L[ℂ] H)) := by
    have : A - z • (1 : H →L[ℂ] H) = -(algebraMap ℂ (H →L[ℂ] H) z - A) := by
      rw [Algebra.algebraMap_eq_smul_one]; abel
    rw [this]
    exact hcon.neg
  obtain ⟨U, hU⟩ := hu
  set C := ‖(↑U⁻¹ : H →L[ℂ] H)‖
  obtain ⟨x, hx, hAx⟩ := hz (1 / (C + 1)) (by positivity)
  have e : x = (↑U⁻¹ : H →L[ℂ] H) (A x - z • x) := by
    have : A x - z • x = (U : H →L[ℂ] H) x := by
      rw [hU]; simp
    rw [this, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, Units.inv_mul]
    rfl
  have h1 : ‖x‖ ≤ C * ‖A x - z • x‖ := by
    conv_lhs => rw [e]
    exact ContinuousLinearMap.le_opNorm _ _
  have hC : 0 ≤ C := norm_nonneg _
  have h2 : C * ‖A x - z • x‖ ≤ C * (1 / (C + 1)) := mul_le_mul_of_nonneg_left hAx.le hC
  have h3 : C * (1 / (C + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

end ApSpectrum

section Gap

variable {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The approximate eigenvector of a truncated shift $`f_0 \mapsto \cdots \mapsto f_{l-1} \mapsto 0`
of weight $`1` (proof of Proposition 5.7): for $`|z| \le 1` the vector
$`u_0 = \sum_{i<l} z^{l-1-i} f_i` satisfies $`(D - z)u_0 = -z^l f_0`, and
$`\|u_0\|^2 = \sum_{j<l} |z|^{2j} \ge \max(1, l|z|^{2l})`, so the normalised vector
$`u = u_0/\|u_0\|` satisfies $`\|(D - z)u\|^2 \le 1/l` uniformly in $`|z| \le 1`. -/
theorem GapShift.approx_eigen_one {V : K →ₗᵢ[ℂ] E} {D : E →L[ℂ] E} {l : ℕ}
    (h : GapShift V D 1 l) (hl : 0 < l) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ u : E, ‖u‖ = 1 ∧ (∀ w, ⟪V w, u⟫_ℂ = 0) ∧ ‖D u - z • u‖ ^ 2 ≤ 1 / l := by
  classical
  obtain ⟨f, hf, hV, hD, -⟩ := h
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have hite := orthonormal_iff_ite.1 hf
  set F : ℕ → E := fun i => if h : i < l' + 1 then f ⟨i, h⟩ else 0 with hF
  have hFV : ∀ i w, ⟪V w, F i⟫_ℂ = 0 := by
    intro i w
    simp only [hF]
    split_ifs <;> simp [hV]
  have hFF : ∀ i j, i < l' + 1 → j < l' + 1 → ⟪F i, F j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j hi hj
    simp [hF, Nat.lt_succ_iff.1 hi, Nat.lt_succ_iff.1 hj, hite]
  have hFn : ∀ i, i < l' + 1 → ‖F i‖ = 1 := fun i hi => by
    simp [hF, Nat.lt_succ_iff.1 hi, hf.1]
  have hDF : ∀ i, i < l' → D (F i) = F (i + 1) := fun i hi => by simp [hF, hi, hi.le, hD]
  have hDl : D (F l') = 0 := by simp [hF, hD]
  set u₀ : E := ∑ i ∈ Finset.range (l' + 1), z ^ (l' - i) • F i with hu₀
  have eu : D u₀ - z • u₀ = -(z ^ (l' + 1) • F 0) := by
    have e1 : D u₀ = ∑ i ∈ Finset.range l', z ^ (l' - (i + 1) + 1) • F (i + 1) := by
      rw [hu₀, map_sum, Finset.sum_range_succ, map_smul, hDl, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [map_smul, hDF i this]
      congr 2
      omega
    have e2 : z • u₀ = ∑ i ∈ Finset.range l', z ^ (l' - (i + 1) + 1) • F (i + 1) +
        z ^ (l' + 1) • F 0 := by
      rw [hu₀, Finset.smul_sum, Finset.sum_range_succ']
      simp only [smul_smul, Nat.sub_zero, ← pow_succ']
    rw [e1, e2, sub_add_cancel_left]
  have hn2 : ‖u₀‖ ^ 2 = ∑ i ∈ Finset.range (l' + 1), ‖z‖ ^ (2 * (l' - i)) := by
    rw [hu₀, norm_sq_sum_of_orth]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_smul, hFn i (Finset.mem_range.1 hi), mul_one, norm_pow, ← pow_mul, mul_comm]
    · intro p hp q hq hpq
      rw [inner_smul_left, inner_smul_right,
        hFF p q (Finset.mem_range.1 hp) (Finset.mem_range.1 hq), ite_eq_right hpq, mul_zero,
        mul_zero]
  have hlow : ((l' + 1 : ℕ) : ℝ) * ‖z‖ ^ (2 * (l' + 1)) ≤ ‖u₀‖ ^ 2 := by
    simpa [hn2] using Finset.card_nsmul_le_sum (Finset.range (l' + 1)) _ _ fun i hi =>
      pow_le_pow_of_le_one (norm_nonneg z) hz (by have := Finset.mem_range.1 hi; omega)
  have hpos : 1 ≤ ‖u₀‖ ^ 2 := by
    rw [hn2, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero]
    exact le_add_of_nonneg_left (by positivity)
  have hu0 : 0 < ‖u₀‖ := by nlinarith [norm_nonneg u₀]
  refine ⟨(‖u₀‖⁻¹ : ℂ) • u₀, ?_, fun w => ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hu0.ne']
  · simp [hu₀, inner_sum, inner_smul_right, hFV]
  · rw [map_smul, smul_comm, ← smul_sub, eu, norm_smul, norm_neg, norm_smul, norm_inv,
      Complex.norm_real, norm_norm, hFn 0 l'.succ_pos, mul_one, norm_pow, mul_pow, inv_pow,
      ← pow_mul, mul_comm (l' + 1) 2, inv_mul_le_iff₀ (by positivity), mul_one_div,
      le_div_iff₀ (by positivity)]
    linarith

end Gap

namespace Tower

variable (𝔗 : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- *The limit operator and transfer.* In every tower the following hold.

(a) The operators $`\iota_nT_n\iota_n^*` converge in the strong-$`*` topology to an operator $`T` on
$`\ell^2`, the _limit operator_ of the tower, and
$$`\lVert T\rVert\le\sup_n\lVert T_n\rVert\le1+\tau_0+\tilde\eta_0 .`

(b) For every $`n` and every polynomial $`p` of degree at most $`d_n`,
$$`\begin{align*} \max\bigl\{\lVert p(T)\iota_n-\iota_np(T_n)\rVert, \lVert
p(T)^*\iota_n-\iota_np(T_n)^*\rVert\bigr\} &\le\tilde\eta_n\lvert p\rvert_1, \tag{5.5} \\ \lVert
p(T)\rVert&\le\max\{\lVert p(T_n)\rVert,(1+\tau_n)\lvert p\rvert_1\}+\tilde\eta_n\lvert p\rvert_1 .
\tag{5.6} \end{align*}` -/
@[blueprint "prop:limit", paper_env proposition "5.3"]
theorem limit_transfer (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hι : IsEmbed 𝔗.V ι) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimitOp ι T ∧
      ‖T‖ ≤ ⨆ n, ‖𝔗.T n‖ ∧ ⨆ n, ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηTail 0 ∧
      ∀ n (p : ℂ[X]), p.natDegree ≤ 𝔗.d n →
        ‖aeval T p ∘L (ι n).toContinuousLinearMap
            - (ι n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤ 𝔗.ηTail n * l1 p ∧
        ‖adjoint (aeval T p) ∘L (ι n).toContinuousLinearMap
            - (ι n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.ηTail n * l1 p ∧
        ‖aeval T p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.ηTail n * l1 p := by
  obtain ⟨T, hT, h1, h2⟩ := 𝔗.limit_a ι hι
  exact ⟨T, hT, h1, h2, fun n p hp =>
    ⟨hT.transfer hι n p hp, hT.transfer_adj hι n p hp, hT.transfer_norm hι n p hp⟩⟩

/-- The average $`\mathbb E[W_{\omega}^* A_{\omega} W_{\omega}]` over the $`2^k` sequences of signs
is the operator {name}`Cop`, obtained by applying the averaging maps
$`\mathcal C_b, \dots, \mathcal C_{b+k-1}`. -/
theorem Cop_eq (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) :
    𝔗.Cop b k A = ((2 : ℂ) ^ k)⁻¹ • ∑ s, adjoint (𝔗.Ws b k s) ∘L A s ∘L 𝔗.Ws b k s := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [inner_Cop, smul_apply, inner_smul_right, sum_apply, inner_sum, div_eq_inv_mul]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- *Averaging over paths.* Let $`n_1\le N` be levels of a tower. For a sequence of signs
$`\omega=(\omega_{n_1},\ldots,\omega_{N-1})\in\{+,-\}^{N-n_1}` put
$$`W_\omega=W_{n_1}^{\omega_{n_1}}\cdots W_{N-1}^{\omega_{N-1}} \colon K_N\to K_{n_1}`
(the identity if $`N=n_1`), and write $`\mathbb E` for the average over the $`2^{N-n_1}` sequences
$`\omega`.

(a) $`W_\omega V_{N,n_1}=I` for every $`\omega`, and $`\mathbb E\lVert W_\omega z\rVert^2\le\lVert
z\rVert^2` for every $`z\in K_N`.

(b) For every family $`(p_\omega)_\omega` of tests in $`\mathcal T_{n_1}` there is a test
$`p\in\mathcal T_N` with
$$`\Bigl\lVert p(T_N)-\mathbb E\bigl[W_\omega^*\,p_\omega(T_{n_1})\,W_\omega\bigr]
\Bigr\rVert\le\sum_{j=n_1+1}^{N}\nu_j .` -/
@[blueprint "lem:paths", paper_env lemma "5.4"]
theorem paths (b k : ℕ) :
    (∀ (s : Fin k → Bool) (a : 𝔗.K b), 𝔗.Ws b k s (𝔗.up b k a) = a) ∧
    (∀ z : 𝔗.K (b + k), (∑ s : Fin k → Bool, ‖𝔗.Ws b k s z‖ ^ 2) / 2 ^ k ≤ ‖z‖ ^ 2) ∧
    ∀ p : (Fin k → Bool) → ℂ[X], (∀ s, p s ∈ 𝔗.tests b) →
      ∃ g ∈ 𝔗.tests (b + k),
        ‖aeval (𝔗.T (b + k)) g - ((2 : ℂ) ^ k)⁻¹ •
            ∑ s, adjoint (𝔗.Ws b k s) ∘L aeval (𝔗.T b) (p s) ∘L 𝔗.Ws b k s‖
          ≤ ∑ j ∈ Finset.Ico (b + 1) (b + k + 1), 𝔗.ν j := by
  refine ⟨𝔗.Ws_up b k, fun z => ?_, fun p hp => ?_⟩
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact 𝔗.sum_norm_sq_Ws_le b k z
  · obtain ⟨A', ⟨g, hg, rfl⟩, h⟩ :=
      𝔗.splitting b k (fun s => aeval (𝔗.T b) (p s)) fun s => ⟨p s, hp s, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [← Cop_eq]
    refine h.trans (le_of_eq ?_)
    rw [νSum, Finset.sum_Ico_eq_sum_range, show b + k + 1 - (b + 1) = k by omega]

variable {𝔗} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- *Universal cyclicity.* For all unit vectors $`x,y\in\ell^2` there is a polynomial $`p` with
$`\operatorname{Re}\langle p(T)x,y\rangle>0`. Consequently every non-zero vector of $`\ell^2` is
cyclic for $`T`. -/
@[blueprint "prop:universal-cyclicity", paper_env proposition "5.5"]
theorem IsLimitOp.universally_cyclic (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    (∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ∃ p : ℂ[X], 0 < (⟪y, aeval T p x⟫_ℂ).re) ∧
    ∀ x : H, x ≠ 0 → IsCyclicVector T x :=
  ⟨(hT.universal_cyclicity hι).1, fun x hx =>
    (isCyclicVector_iff T x).2 ((hT.universal_cyclicity hι).2.1 x hx)⟩

/-- $`\|T^{d_n}\| \le 1 + \tau_n + \tilde{\eta}_n`: (5.6) `eq:transfer-norm` for $`p = z^{d_n}`, as
$`T_n^{d_n} = 0`. -/
theorem IsLimitOp.norm_pow_d_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) :
    ‖T ^ 𝔗.d n‖ ≤ 1 + 𝔗.τ n + 𝔗.ηTail n := by
  have h := hT.transfer_norm hι n (X ^ 𝔗.d n) (by rw [natDegree_X_pow])
  rw [aeval_X_pow, aeval_X_pow, l1_X_pow, mul_one, mul_one] at h
  have h0 : 𝔗.T n ^ 𝔗.d n = 0 := (𝔗.block n).pow_finrank
  rw [h0, norm_zero, max_eq_right (by linarith [𝔗.τ_pos n])] at h
  exact h

/-- $`r(T) \le 1` (proof of Proposition 5.7): $`|z|^{d_n} \le \|T^{d_n}\| \le 3` for
$`z \in \sigma(T)`, and $`d_n \to \infty`. -/
theorem IsLimitOp.spectrum_subset_closedBall (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    spectrum ℂ T ⊆ Metric.closedBall 0 1 := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 : ℝ) hcon
  have hdn : ∀ n, n < 𝔗.d n := by
    intro n
    induction n with
    | zero => exact 𝔗.d_pos 0
    | succ n ih => have := 𝔗.d_lt n; omega
  have h1 : ‖T ^ 𝔗.d k‖ ≤ 3 := by
    have := hT.norm_pow_d_le hι k
    have := 𝔗.τ_le k
    have := 𝔗.ηTail_le_one k
    linarith
  have h2 : ‖z ^ 𝔗.d k‖ ≤ ‖T ^ 𝔗.d k‖ := spectrum.norm_le_norm_of_mem (spectrum.pow_mem_pow T _ hz)
  rw [norm_pow] at h2
  have h3 : ‖z‖ ^ k ≤ ‖z‖ ^ 𝔗.d k := pow_le_pow_right₀ hcon.le (hdn k).le
  linarith

/-- Approximate eigenvectors pass from $`D_n` to $`T`: for a unit vector $`u \in K_{n+1}`,
$`\|(T - z)\iota_{n+1}u\| \le \|(D_n - z)u\| + \tilde{\eta}_n`, by (b) with $`p(z) = z` at level
$`n + 1` and by (T2) (proof of Proposition 5.7). -/
theorem IsLimitOp.norm_sub_smul_le (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ)
    (u : 𝔗.K (n + 1)) (hu : ‖u‖ = 1) (z : ℂ) :
    ‖T (ι (n + 1) u) - z • ι (n + 1) u‖ ≤ ‖𝔗.D n u - z • u‖ + 𝔗.ηTail n := by
  have hl1 : l1 (X : ℂ[X]) = 1 := by simpa using l1_X_pow 1
  -- (b) with `p(z) = z` at level `n + 1`
  have h1 := hT.transfer_apply hι (n + 1) X (by rw [natDegree_X]; exact 𝔗.d_pos _) u
  rw [aeval_X, aeval_X, hl1, mul_one, hu, mul_one] at h1
  -- (T2) with `p(z) = z`
  have h2 : ‖𝔗.T (n + 1) u - 𝔗.D n u‖ ≤ 𝔗.η (n + 1) := by
    have hlow := 𝔗.low_diff n X (by rw [natDegree_X]; exact 𝔗.d_pos _)
    rw [aeval_X, aeval_X, hl1, mul_one] at hlow
    simpa [hu] using (𝔗.T (n + 1) - 𝔗.D n).le_of_opNorm_le hlow u
  have e : T (ι (n + 1) u) - z • ι (n + 1) u = (T (ι (n + 1) u) - ι (n + 1) (𝔗.T (n + 1) u))
      + ι (n + 1) (𝔗.T (n + 1) u - 𝔗.D n u) + ι (n + 1) (𝔗.D n u - z • u) := by
    simp only [map_sub, map_smul]; abel
  rw [e]
  refine norm_add₃_le.trans ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  linarith [𝔗.ηTail_eq n]

end Tower

namespace SharpTower

variable {𝔗 : SharpTower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H} {T : H →L[ℂ] H}

/-- Let $`n\equiv2\pmod3` be a conversion level of a tower and put $`E_n=T^{c_n}-q_n(T)`. Then
$$`\begin{align*} \max\{\lVert E_n\iota_n\rVert,\lVert E_n^*\iota_n\rVert\} &\le (1+\lvert
q_n\rvert_1)\tilde\eta_n, \tag{5.7} \\ \lVert T^{c_n}\rVert &\le \max\bigl\{\lVert
q_n(T)\rVert+\tilde\eta_n\lvert q_n\rvert_1, 1+\tau_{n+1}\bigr\}+\tilde\eta_n . \tag{5.8}
\end{align*}` -/
@[blueprint "prop:conv-level", paper_env proposition "5.6"]
theorem conv_level (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (n : ℕ) (hn : n % 3 = 2) :
    max ‖(T ^ 𝔗.c n - aeval T (𝔗.q n)) ∘L (ι n).toContinuousLinearMap‖
        ‖adjoint (T ^ 𝔗.c n - aeval T (𝔗.q n)) ∘L (ι n).toContinuousLinearMap‖
      ≤ (1 + l1 (𝔗.q n)) * 𝔗.ηTail n ∧
    ‖T ^ 𝔗.c n‖ ≤ max (‖aeval T (𝔗.q n)‖ + 𝔗.ηTail n * l1 (𝔗.q n)) (1 + 𝔗.τ (n + 1))
      + 𝔗.ηTail n := by
  refine ⟨max_le (hT.conv_level hι n hn) ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by have := l1_nonneg (𝔗.q n); linarith) (𝔗.ηTail_nonneg n)) fun u => ?_
    rw [map_sub, adjoint_pow]
    change ‖(adjoint T ^ 𝔗.c n) (ι n u) - adjoint (aeval T (𝔗.q n)) (ι n u)‖ ≤ _
    have h1 := hT.transfer_adj_apply hι (n + 1) (X ^ 𝔗.c n)
      (by rw [natDegree_X_pow]; exact (𝔗.c_lt n hn).le) (𝔗.V n u)
    rw [aeval_X_pow, aeval_X_pow, l1_X_pow, mul_one, hι.comp, LinearIsometry.norm_map,
      adjoint_pow, adjoint_pow] at h1
    have h2 : ‖ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u))
        - ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u)‖ ≤ 𝔗.η (n + 1) * ‖u‖ := by
      rw [← hι.comp n, ← map_sub, LinearIsometry.norm_map, ← 𝔗.η'_eq n hn]
      exact ContinuousLinearMap.le_of_opNorm_le _ (𝔗.conv_adj n hn) u
    have h3 := hT.transfer_adj_apply hι n (𝔗.q n) (𝔗.q_deg n hn).le u
    have t1 := norm_sub_le_norm_sub_add_norm_sub ((adjoint T ^ 𝔗.c n) (ι n u))
      (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u)))
      (adjoint (aeval T (𝔗.q n)) (ι n u))
    have t2 := norm_sub_le_norm_sub_add_norm_sub
      (ι (n + 1) ((adjoint (𝔗.T (n + 1)) ^ 𝔗.c n) (𝔗.V n u)))
      (ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u)) (adjoint (aeval T (𝔗.q n)) (ι n u))
    rw [norm_sub_rev (ι n (adjoint (aeval (𝔗.T n) (𝔗.q n)) u))] at t2
    have h5 := 𝔗.ηTail_eq n
    have : (1 + l1 (𝔗.q n)) * 𝔗.ηTail n * ‖u‖ =
        𝔗.ηTail (n + 1) * ‖u‖ + 𝔗.η (n + 1) * ‖u‖ + 𝔗.ηTail n * l1 (𝔗.q n) * ‖u‖ := by
      rw [h5]; ring
    linarith
  · have h1 := hT.conv_level_norm hι n hn
    have h2 := hT.norm_aeval_level_le hι n (𝔗.q n) (𝔗.q_deg n hn).le
    have h3 := 𝔗.ηTail_eq n
    have hτ := 𝔗.τ_pos (n + 1)
    rw [𝔗.Pi_eq n hn] at h1
    set M := max (‖aeval T (𝔗.q n)‖ + 𝔗.ηTail n * l1 (𝔗.q n)) (1 + 𝔗.τ (n + 1))
    have hM : 1 + 𝔗.τ (n + 1) ≤ M := le_max_right _ _
    have h4 : max 1 ‖aeval (𝔗.T n) (𝔗.q n)‖ ≤ M :=
      max_le (by linarith) (h2.trans (le_max_left _ _))
    have h5 : max (max 1 ‖aeval (𝔗.T n) (𝔗.q n)‖ + 𝔗.η (n + 1)) (1 + 𝔗.τ (n + 1)) ≤
        M + 𝔗.η (n + 1) :=
      max_le (by linarith) ((le_max_right _ _).trans (le_add_of_nonneg_right (𝔗.η_pos n).le))
    linarith

/-- The weight-$`1` truncated shift of length $`d_n` in $`K_{n+1} \ominus V_n K_n` at a conversion
level (the last sentence of (T1)), as a reducing summand of $`D_{n+1}`. -/
theorem gapShift_one (n : ℕ) (hn : n % 3 = 2) : GapShift (𝔗.V n) (𝔗.D n) 1 (𝔗.d n) := by
  obtain ⟨ι', len, w, -, hsh, i, -, -, hwi, hli, -⟩ := 𝔗.unit_shifts n hn
  have h := hsh.gapShift (fun x hx => by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨𝔗.T n v, (DFunLike.congr_fun (𝔗.D_V n) v).symm⟩) (𝔗.V n)
    (fun v => LinearMap.mem_range_self _ v) i
  rwa [hwi, hli] at h

/-- Approximate eigenvectors of $`T` (proof of Proposition 5.7): for $`|z| \le 1` the unit vectors
$`x_j = \iota_{n+1} v_n` at the conversion levels $`n = 3j + 2`, with $`v_n` the approximate
eigenvector of the weight-$`1` truncated shift of length $`d_n` ({name}`GapShift.approx_eigen_one`),
tend weakly to $`0` and satisfy $`\|(T - z)x_j\| \le d_n^{-1/2} + \tilde{\eta}_n \to 0`. -/
theorem approx_eigen (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ x : ℕ → H, (∀ j, ‖x j‖ = 1) ∧ WeaklyNull x ∧
      Tendsto (fun j => T (x j) - z • x j) atTop (𝓝 0) := by
  have key : ∀ j : ℕ, ∃ x : H, ‖x‖ = 1 ∧ (∀ w, ⟪ι (3 * j + 2) w, x⟫_ℂ = 0) ∧
      ‖T x - z • x‖ ≤ √(1 / 𝔗.d (3 * j + 2)) + 𝔗.ηTail (3 * j + 2) := by
    intro j
    obtain ⟨u, hu, ou, bu⟩ :=
      (gapShift_one (3 * j + 2) (by omega)).approx_eigen_one (𝔗.d_pos _) z hz
    refine ⟨ι (3 * j + 2 + 1) u, by rw [LinearIsometry.norm_map, hu], fun w => ?_, ?_⟩
    · rw [← hι.comp _ w, LinearIsometry.inner_map_map]; exact ou w
    · grw [hT.norm_sub_smul_le hι _ u hu z, Real.le_sqrt_of_sq_le bu]
  choose x hx ox bx using key
  have h3 : Tendsto (fun j : ℕ => 3 * j + 2) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 3 * j + 2 by omega) tendsto_id
  have hd : Tendsto (fun j : ℕ => 𝔗.d (3 * j + 2)) atTop atTop :=
    (strictMono_nat_of_lt_succ 𝔗.d_lt).tendsto_atTop.comp h3
  have hlim : Tendsto (fun j : ℕ => √(1 / 𝔗.d (3 * j + 2)) + 𝔗.ηTail (3 * j + 2)) atTop
      (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.comp hd).sqrt.add (𝔗.ηTail_tendsto.comp h3)
  exact ⟨x, hx, Tower.weaklyNull_of_orth hι (fun j => 3 * j + 2) (fun j => by omega) x hx ox,
    squeeze_zero_norm bx hlim⟩

/-- For the limit operator $`T` of every tower,
$$`\sigma_{\mathrm{ess}}(T)=\sigma_{\mathrm{ap}}(T)=\sigma(T)=\overline{\mathbb D}.` -/
@[blueprint "prop:tower-spectrum", paper_env proposition "5.7"]
theorem spectrum_eq (hι : IsEmbed 𝔗.V ι) (hT : 𝔗.IsLimitOp ι T) :
    essSpectrum T = Metric.closedBall 0 1 ∧ apSpectrum T = Metric.closedBall 0 1 ∧
      spectrum ℂ T = Metric.closedBall 0 1 := by
  have hsub := hT.spectrum_subset_closedBall hι
  have hess : Metric.closedBall (0 : ℂ) 1 ⊆ essSpectrum T := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨x, hx, hw, h0⟩ := approx_eigen hι hT z hz
    rintro ⟨hcl, hk, -⟩
    exact not_weaklyNull_of_closedRange_ker _ hcl hk x hx hw h0
  have hap : Metric.closedBall (0 : ℂ) 1 ⊆ apSpectrum T := by
    intro z hz ε hε
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨x, hx, -, h0⟩ := approx_eigen hι hT z hz
    obtain ⟨j, hj⟩ := (h0.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))).exists
    exact ⟨x j, hx j, hj⟩
  have h1 := essSpectrum_subset_spectrum T
  have h2 := apSpectrum_subset_spectrum T
  exact ⟨(h1.trans hsub).antisymm hess, (h2.trans hsub).antisymm hap,
    hsub.antisymm (hess.trans h1)⟩

end SharpTower

end Subset
