/-
§4.b–c of `convex-ISP-05.tex`: Proposition 4.7 (`prop:markov`) and the proofs of Theorem B
(`thm:B`) and Corollaries B1, B2 (`cor:B1`, `cor:B2`).
-/
import Convex.SA
import Convex.Markov
import Convex.Poisson

open Filter Topology NormedSpace
open scoped Nat

namespace ConvexISP

section PropMarkov

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- The estimate which the paper derives from Duhamel's formula in the proof of
Proposition 4.7: for operators `A, B` of norm at most `M`,
`‖e^{zA} - e^{zB}‖ ≤ |z| e^{M|z|} ‖A - B‖`.  (Proved here from the power series and
`‖A^n - B^n‖ ≤ n M^{n-1} ‖A - B‖` instead of the integral formula.) -/
theorem norm_exp_smul_sub_exp_smul_le {A B : X →L[𝕜] X} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M)
    (z : 𝕜) : ‖exp (z • A) - exp (z • B)‖ ≤ ‖z‖ * Real.exp (M * ‖z‖) * ‖A - B‖ := by
  have hs := (exp_series_hasSum_exp' (𝕂 := 𝕜) (z • A)).sub
    (exp_series_hasSum_exp' (𝕂 := 𝕜) (z • B))
  set g : ℕ → ℝ := fun n => ‖z‖ ^ n / n ! * (n * M ^ (n - 1) * ‖A - B‖) with hg
  have h0 : HasSum (fun n : ℕ => (‖z‖ * ‖A - B‖) * ((M * ‖z‖) ^ n / n !))
      ((‖z‖ * ‖A - B‖) * Real.exp (M * ‖z‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp (M * ‖z‖)).mul_left _
  have hgsum : HasSum g (‖z‖ * Real.exp (M * ‖z‖) * ‖A - B‖) := by
    have hshift : (fun n : ℕ => g (n + 1))
        = fun n : ℕ => (‖z‖ * ‖A - B‖) * ((M * ‖z‖) ^ n / n !) := by
      funext n
      simp only [hg, Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have := HasSum.zero_add (f := g) (hshift ▸ h0)
    have hg0 : g 0 = 0 := by simp [hg]
    rw [hg0, zero_add] at this
    convert this using 1
    ring
  refine hs.norm_le_of_bounded hgsum fun n => ?_
  rw [smul_pow, smul_pow, ← smul_sub, ← smul_sub, norm_smul, norm_smul, norm_inv, norm_pow,
    RCLike.norm_natCast]
  have := norm_pow_sub_pow_le hA hB n
  simp only [hg]
  calc ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * ‖A ^ n - B ^ n‖)
      ≤ ((n ! : ℝ))⁻¹ * (‖z‖ ^ n * (n * M ^ (n - 1) * ‖A - B‖)) := by gcongr
    _ = ‖z‖ ^ n / n ! * (n * M ^ (n - 1) * ‖A - B‖) := by ring

/-- The inclusion of the scalar field `𝔽 = ℝ` or `ℂ` into `ℂ`, as an additive map. -/
private noncomputable def ι : 𝕜 →+ ℂ where
  toFun c := ⟨RCLike.re c, RCLike.im c⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' a b := by apply Complex.ext <;> simp

private theorem ι_mul_ofReal (c : 𝕜) (r : ℝ) : ι (c * (r : 𝕜)) = ι c * (r : ℂ) := by
  apply Complex.ext <;> simp [ι]

private theorem norm_ι (c : 𝕜) : ‖ι c‖ = ‖c‖ := by
  have h : ‖ι c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, RCLike.norm_sq_eq_def, Complex.normSq_apply]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- If `N^d = 0`, then `⟨e^{cN}x, x*⟩ = ∑_{k<d} c^k ⟨N^k x, x*⟩ / k!`. -/
theorem apply_exp_smul_of_pow_eq_zero {N : X →L[𝕜] X} {d : ℕ} (hN : N ^ d = 0) (x : X)
    (xs : StrongDual 𝕜 X) (c : 𝕜) :
    xs (exp (c • N) x) = ∑ k ∈ Finset.range d, ((k ! : 𝕜)⁻¹ * c ^ k) * xs ((N ^ k) x) := by
  have h := exp_series_hasSum_exp' (𝕂 := 𝕜) (c • N)
  have hz : ∀ n ∉ Finset.range d, ((n ! : 𝕜)⁻¹) • (c • N) ^ n = 0 := by
    intro n hn
    have hdn : d ≤ n := not_lt.mp (fun h => hn (Finset.mem_range.mpr h))
    have : N ^ n = 0 := by
      rw [← Nat.sub_add_cancel hdn, pow_add, hN, mul_zero]
    rw [smul_pow, this, smul_zero, smul_zero]
  have h2 := h.unique (hasSum_sum_of_ne_finset_zero hz)
  rw [h2]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, smul_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

/-- **Proposition 4.7** (`prop:markov`): let `T ∈ SA(X)`, `x ∈ X`, `x* ∈ X*` and `ω ∈ 𝔽` with
`|ω| = 1`. If `sup_{t ≥ 0} |⟨e^{tωT}x, x*⟩| < ∞`, then `⟨T^k x, x*⟩ = 0` for every `k ≥ 1`. -/
theorem prop_markov {T : X →L[𝕜] X} (hT : SA T) (x : X) (xs : StrongDual 𝕜 X) {ω : 𝕜}
    (hω : ‖ω‖ = 1)
    (hF : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp (((t : 𝕜) * ω) • T) x)‖ ≤ C) :
    ∀ k : ℕ, 1 ≤ k → xs ((T ^ k) x) = 0 := by
  obtain ⟨N, d, M, ℓ, h⟩ := hT
  obtain ⟨C, hC⟩ := hF
  intro k hk
  have hM := h.M_nonneg
  set C' : ℝ := C + ‖x‖ * ‖xs‖ with hC'
  -- Markov's inequality for the polynomial `p_j`
  have hbound : ∀ j, ‖xs ((N j ^ k) x)‖ ≤ (2 * (d j : ℝ) ^ 2 / ℓ j) ^ k * C' := by
    intro j
    -- Taylor coefficients of `p_j(t) = ⟨e^{tωN_j}x, x*⟩`
    set c : ℕ → 𝕜 := fun i => ((i ! : 𝕜)⁻¹ * ω ^ i) * xs ((N j ^ i) x) with hc
    set p : Polynomial ℂ := ∑ i ∈ Finset.range (d j), Polynomial.monomial i (ι (c i)) with hp
    have hpdeg : p.natDegree ≤ d j :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
    have hpeval : ∀ t : ℝ, p.eval (t : ℂ) = ι (xs (exp (((t : 𝕜) * ω) • N j) x)) := by
      intro t
      rw [apply_exp_smul_of_pow_eq_zero (h.nilp j), map_sum, hp, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, ← Complex.ofReal_pow, ← ι_mul_ofReal]
      congr 1
      simp only [hc]
      push_cast
      rw [mul_pow]
      ring
    have hpb : ∀ t ∈ Set.Icc (0 : ℝ) (ℓ j), ‖p.eval (t : ℂ)‖ ≤ C' := by
      intro t ht
      rw [hpeval, norm_ι]
      have hnorm : ‖(t : 𝕜) * ω‖ = t := by
        rw [norm_mul, hω, mul_one, RCLike.norm_ofReal, abs_of_nonneg ht.1]
      have hD := norm_exp_smul_sub_exp_smul_le h.norm_T_le (h.norm_N_le j) ((t : 𝕜) * ω)
      rw [hnorm] at hD
      have hmono : t * Real.exp (M * t) ≤ ℓ j * Real.exp (M * ℓ j) :=
        mul_le_mul ht.2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hM))
          (Real.exp_pos _).le (h.ℓ_pos j).le
      have hD' : ‖exp (((t : 𝕜) * ω) • T) - exp (((t : 𝕜) * ω) • N j)‖ ≤ 1 :=
        hD.trans ((mul_le_mul_of_nonneg_right hmono (norm_nonneg _)).trans (h.approx j))
      have hdiff : ‖xs (exp (((t : 𝕜) * ω) • T) x) - xs (exp (((t : 𝕜) * ω) • N j) x)‖
          ≤ ‖x‖ * ‖xs‖ := by
        rw [← map_sub, ← sub_apply]
        calc _ ≤ ‖xs‖ * (‖exp (((t : 𝕜) * ω) • T) - exp (((t : 𝕜) * ω) • N j)‖ * ‖x‖) :=
              (xs.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)
          _ ≤ ‖xs‖ * (1 * ‖x‖) := by gcongr
          _ = ‖x‖ * ‖xs‖ := by ring
      have hFt := hC t ht.1
      have := norm_sub_norm_le (xs (exp (((t : 𝕜) * ω) • N j) x))
        (xs (exp (((t : 𝕜) * ω) • T) x))
      rw [norm_sub_rev] at this
      linarith
    have hmk := markov_of_bound hpdeg (h.ℓ_pos j) k hpb
    -- `|p_j^{(k)}(0)| = |⟨N_j^k x, x*⟩|`
    have hcoeff : p.coeff k = ι (c k) := by
      rw [hp, Polynomial.finsetSum_coeff]
      have hm : ∀ i, (Polynomial.monomial i (ι (c i)) : Polynomial ℂ).coeff k
          = if i = k then ι (c i) else 0 := fun i => by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      simp only [hm]
      rw [Finset.sum_ite_eq' (Finset.range (d j)) k]
      split_ifs with hkd
      · rfl
      · have hdk : d j ≤ k := not_lt.mp fun h' => hkd (Finset.mem_range.mpr h')
        have : N j ^ k = 0 := by
          rw [← Nat.sub_add_cancel hdk, pow_add, h.nilp j, mul_zero]
        simp [hc, this]
    have hder : ‖(Polynomial.derivative^[k] p).eval 0‖ = ‖xs ((N j ^ k) x)‖ := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, hcoeff, nsmul_eq_mul, norm_mul, norm_ι]
      simp only [hc]
      rw [norm_mul, norm_mul, norm_inv, norm_pow, hω, one_pow, mul_one, RCLike.norm_natCast,
        RCLike.norm_natCast (K := 𝕜), ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
    rw [hder] at hmk
    exact hmk
  -- passage to the limit `j → ∞`
  have hlimR : Tendsto (fun j => (2 * (d j : ℝ) ^ 2 / ℓ j) ^ k * C') atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => 2 * (ℓ j / (d j : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h.tendsto).const_mul (2 : ℝ)
    have h2 : Tendsto (fun j => 2 * (d j : ℝ) ^ 2 / ℓ j) atTop (𝓝 0) := by
      refine h1.congr fun j => ?_
      rw [inv_div]; ring
    have h3 := (h2.pow k).mul_const C'
    rwa [zero_pow (by omega), zero_mul] at h3
  have hlimL : Tendsto (fun j => ‖xs ((N j ^ k) x)‖) atTop (𝓝 ‖xs ((T ^ k) x)‖) := by
    have h1 : Tendsto (fun j => N j ^ k) atTop (𝓝 (T ^ k)) :=
      ((continuous_pow k).tendsto T).comp h.tendsto_N
    have h2 := ((xs ∘L (ContinuousLinearMap.apply 𝕜 X x)).continuous.tendsto (T ^ k)).comp h1
    exact h2.norm
  have := le_of_tendsto_of_tendsto' hlimL hlimR hbound
  exact norm_le_zero_iff.mp this

end PropMarkov

section ThmB

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

omit [CompleteSpace X] in
/-- A scalar multiple of a quasinilpotent operator is quasinilpotent. -/
theorem Quasinilpotent.smul {T : X →L[𝕜] X} (hT : Quasinilpotent T) (c : 𝕜) :
    Quasinilpotent (c • T) := by
  unfold Quasinilpotent at *
  have := hT.const_mul ‖c‖
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [smul_pow, norm_smul, norm_pow c n, Real.mul_rpow (by positivity) (norm_nonneg _), one_div,
    Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']

/-- **Theorem B** (`thm:B`, entire functions along half-lines): let `X` be a Banach space over
`𝔽 = ℝ` or `ℂ` with `dim X ≥ 2`, and let `T ∈ SA(X)` satisfy `Lat(T) = {{0}, X}`. Then `T` is
quasinilpotent, and for all non-zero `x ∈ X`, `x* ∈ X*` the function
`F_{x,x*}(z) = ⟨e^{zT}x, x*⟩` is unbounded on every closed half-line `{z₀ + tω : t ≥ 0}` in `𝔽`
(`z₀, ω ∈ 𝔽`, `|ω| = 1`). -/
theorem thmB (hdim : 2 ≤ Module.rank 𝕜 X) {T : X →L[𝕜] X} (hSA : SA T) (hL : Ltriv T) :
    Quasinilpotent T ∧ ∀ x : X, x ≠ 0 → ∀ xs : StrongDual 𝕜 X, xs ≠ 0 → ∀ z₀ ω : 𝕜, ‖ω‖ = 1 →
      ¬∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖xs (exp ((z₀ + (t : 𝕜) * ω) • T) x)‖ ≤ C := by
  refine ⟨hSA.quasinilpotent, ?_⟩
  rintro x hx xs hxs z₀ ω hω ⟨C, hC⟩
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  -- `x' = e^{z₀T}x ≠ 0`
  set x' := exp (z₀ • T) x with hx'
  have hx'0 : x' ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := isUnit_exp (z₀ • T)
    apply hx
    have h1 : ((↑u⁻¹ : X →L[𝕜] X) * (u : X →L[𝕜] X)) x = x := by rw [Units.inv_mul]; rfl
    rw [← h1]
    show (↑u⁻¹ : X →L[𝕜] X) ((u : X →L[𝕜] X) x) = 0
    rw [hu, ← hx', h0, map_zero]
  have hsplit : ∀ t : ℝ, exp ((z₀ + (t : 𝕜) * ω) • T) x = exp (((t : 𝕜) * ω) • T) x' := by
    intro t
    have hc : Commute (((t : 𝕜) * ω) • T) (z₀ • T) :=
      ((Commute.refl T).smul_left _).smul_right _
    rw [add_comm, add_smul, exp_add_of_commute hc]
    rfl
  have hk := prop_markov hSA x' xs hω ⟨C, fun t ht => by rw [← hsplit]; exact hC t ht⟩
  -- `Z`: the closed linear span of `{T^k x' : k ≥ 1}`
  set S : Set X := Set.range fun k : ℕ => (T ^ (k + 1)) x' with hS
  set Z := (Submodule.span 𝕜 S).topologicalClosure with hZdef
  have hZker : Z ≤ LinearMap.ker (xs : X →ₗ[𝕜] 𝕜) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) xs.isClosed_ker
    rintro _ ⟨k, rfl⟩
    exact hk (k + 1) (by omega)
  have hZLat : Z ∈ Lat T := by
    refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
    have hle : Z ≤ Z.comap (T : X →ₗ[𝕜] X) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨k, rfl⟩
        have e : T ((T ^ (k + 1)) x') = (T ^ (k + 1 + 1)) x' := by
          rw [pow_succ' T (k + 1)]; rfl
        show T ((T ^ (k + 1)) x') ∈ Z
        rw [e]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k + 1, rfl⟩)
      · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    rintro _ ⟨y, hy, rfl⟩
    exact hle hy
  rw [Ltriv] at hL
  have htriv : ∀ W : Submodule 𝕜 X, W ∈ Lat T → W = ⊥ ∨ W = ⊤ := fun W hW => by
    have := hL ▸ hW
    simpa using this
  have hZbot : Z = ⊥ := by
    rcases htriv Z hZLat with h | h
    · exact h
    · exfalso
      apply hxs
      ext y
      have : y ∈ LinearMap.ker (xs : X →ₗ[𝕜] 𝕜) := hZker (h ▸ Submodule.mem_top)
      simpa using this
  have hTx' : T x' = 0 := by
    have : T x' ∈ Z :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)
    rw [hZbot] at this
    simpa using this
  -- `ker T` is a non-zero invariant subspace, so `T = 0`
  have hkerLat : LinearMap.ker (T : X →ₗ[𝕜] X) ∈ Lat T := by
    refine ⟨T.isClosed_ker, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : T y = 0 := hy
    show T (T y) = 0
    rw [hy', map_zero]
  have hker : LinearMap.ker (T : X →ₗ[𝕜] X) = ⊤ := by
    rcases htriv _ hkerLat with h | h
    · exfalso
      apply hx'0
      have : x' ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hTx'
      rw [h] at this
      simpa using this
    · exact h
  -- `Lat(0)` is not trivial when `dim X ≥ 2`
  have hspanLat : Submodule.span 𝕜 {x'} ∈ Lat T := by
    refine ⟨Submodule.isClosed_of_finiteDimensional _, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have hy : y ∈ LinearMap.ker (T : X →ₗ[𝕜] X) := hker ▸ Submodule.mem_top
    have hy' : T y = 0 := hy
    rw [hy']
    exact Submodule.zero_mem _
  rcases htriv _ hspanLat with h | h
  · exact hx'0 (Submodule.span_singleton_eq_bot.mp h)
  · have h1 : Module.rank 𝕜 (Submodule.span 𝕜 ({x'} : Set X)) ≤ 1 :=
      (rank_span_le _).trans (by simp)
    rw [h, rank_top] at h1
    have h2 : (2 : Cardinal) ≤ 1 := hdim.trans h1
    exact absurd h2 (by norm_num)

end ThmB

section CorB1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] in
/-- **Corollary B1** (`cor:B1`, complex scalars), the equivalent formulation: for
`λ ∈ ℂ ∖ ℝ`, `|λ| ≥ 1`, `w ≠ 0` and `S = λ(I + wT)`, `sup_n Re ⟨S^n x, x*⟩ = +∞` for all
non-zero `x`, `x*`. -/
theorem corB1_condIII (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hSA : SA T) (hL : Ltriv T)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    CondIII (lam • (1 + w • T)) := by
  rw [condIII_iff]
  intro x hx xs hxs
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  -- `λ = ρ e^{iθ}` with `θ ∉ πℤ`
  set θ := Complex.arg lam with hθdef
  have hlamθ : lam = (‖lam‖ : ℂ) * Complex.exp (θ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I lam).symm
  have hθ : ∀ k : ℤ, θ ≠ k * Real.pi := by
    intro k hk
    apply hlam
    rw [hlamθ, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hk, Real.sin_int_mul_pi,
      mul_zero]
  have hb : ∀ n : ℕ,
      (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re ≤ max C 0 := by
    intro n
    have h1 := hC n
    have e : xs (((lam • (1 + w • T)) ^ n) x) = ((‖lam‖ ^ n : ℝ) : ℂ)
        * (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)) := by
      rw [smul_pow, smul_apply, map_smul, smul_eq_mul, ← mul_assoc]
      congr 1
      conv_lhs => rw [hlamθ]
      rw [mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow]
      congr 2
      ring
    rw [e] at h1
    have h1' : ‖lam‖ ^ n * (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re
        ≤ C := by
      rw [← Complex.re_ofReal_mul]; exact h1
    have hρn : 1 ≤ ‖lam‖ ^ n := one_le_pow₀ hlam1
    set r := (Complex.exp (Complex.I * n * θ) * xs (((1 + w • T) ^ n) x)).re
    by_cases hr : r ≤ 0
    · exact hr.trans (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  -- Lemma 4.1(a) with `Q = wT`, then Theorem B on the half-line `{t w/|w| : t ≥ 0}`
  obtain ⟨C', hC'⟩ := poisson_a ((hSA.quasinilpotent).smul w) x xs hθ ⟨max C 0, hb⟩
  refine (thmB hdim hSA hL).2 x hx xs hxs 0 (w / ‖w‖) ?_ ⟨C', fun t ht => ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hw)]
  · have := hC' (t / ‖w‖) (div_nonneg ht (norm_nonneg _))
    have e : (0 + (t : ℂ) * (w / ‖w‖)) • T = ((t / ‖w‖ : ℝ) : ℂ) • (w • T) := by
      rw [zero_add, smul_smul]
      congr 1
      push_cast
      ring
    rw [← e] at this
    exact this

/-- **Corollary B1** (`cor:B1`, complex scalars): let `X`, `T` be as in Theorem B with `X`
complex, `λ ∈ ℂ ∖ ℝ` with `|λ| ≥ 1` and `w ∈ ℂ ∖ {0}`. Then `S = λ(I + wT)` has no non-trivial
closed invariant convex set. -/
theorem corB1 (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hSA : SA T) (hL : Ltriv T)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    Ctriv (lam • (1 + w • T)) :=
  convex_basic_iii_i _ (corB1_condIII hdim hSA hL hlam hlam1 hw)

/-- **Corollary B1** (`cor:B1`), last sentence: if `X` is reflexive, the same holds for `S*`. -/
theorem corB1_adj (hdim : 2 ≤ Module.rank ℂ X) {T : X →L[ℂ] X} (hSA : SA T) (hL : Ltriv T)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Ctriv (adj (lam • (1 + w • T))) :=
  necessary_d _ (corB1 hdim hSA hL hlam hlam1 hw) hrefl

end CorB1

section CorB1Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
  [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- **Corollary B1** (`cor:B1`), last sentence, Hilbert space case: the same holds for the
Hilbert space adjoint `S*`. -/
theorem corB1_adjoint (hdim : 2 ≤ Module.rank ℂ H) {T : H →L[ℂ] H} (hSA : SA T) (hL : Ltriv T)
    {lam : ℂ} (hlam : lam.im ≠ 0) (hlam1 : 1 ≤ ‖lam‖) {w : ℂ} (hw : w ≠ 0) :
    Ctriv (ContinuousLinearMap.adjoint (lam • (1 + w • T))) :=
  necessary_d_hilbert _ (corB1 hdim hSA hL hlam hlam1 hw)

end CorB1Hilbert

section CorB2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Corollary B2** (`cor:B2`, real scalars), in the form (iii) of Lemma 2.1. -/
theorem corB2_condIII (hdim : 2 ≤ Module.rank ℝ X) {T : X →L[ℝ] X} (hSA : SA T) (hL : Ltriv T)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℝ} (hw : w ≠ 0) :
    CondIII ((-ρ) • (1 + w • T)) := by
  rw [condIII_iff]
  intro x hx xs hxs
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hcon
  have hb : ∀ n : ℕ, (-1) ^ n * xs (((1 + w • T) ^ n) x) ≤ max C 0 := by
    intro n
    have h1 := hC n
    have e : xs ((((-ρ) • (1 + w • T)) ^ n) x)
        = ρ ^ n * ((-1) ^ n * xs (((1 + w • T) ^ n) x)) := by
      rw [smul_pow, smul_apply, map_smul, smul_eq_mul, neg_pow]
      ring
    rw [e] at h1
    have h1' : ρ ^ n * ((-1) ^ n * xs (((1 + w • T) ^ n) x)) ≤ C := h1
    have hρn : 1 ≤ ρ ^ n := one_le_pow₀ hρ
    set r := (-1) ^ n * xs (((1 + w • T) ^ n) x)
    by_cases hr : r ≤ 0
    · exact hr.trans (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  -- Lemma 4.1(b) with `Q = wT`, then Theorem B on the half-line `{t w/|w| : t ≥ 0}` of `ℝ`
  obtain ⟨C', hC'⟩ := poisson_b ((hSA.quasinilpotent).smul w) x xs ⟨max C 0, hb⟩
  refine (thmB hdim hSA hL).2 x hx xs hxs 0 (w / |w|) ?_ ⟨C', fun t ht => ?_⟩
  · rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, div_self (abs_ne_zero.mpr hw)]
  · have := hC' (t / |w|) (div_nonneg ht (abs_nonneg _))
    have e : (0 + (t : ℝ) * (w / |w|)) • T = (t / |w|) • (w • T) := by
      rw [zero_add, smul_smul]
      congr 1
      ring
    rw [← e, ← Real.norm_eq_abs] at this
    exact this

/-- **Corollary B2** (`cor:B2`, real scalars): let `X`, `T` be as in Theorem B with `X` real.
For every `ρ ≥ 1` and `w ∈ ℝ ∖ {0}`, the operator `-ρ(I + wT)` has no non-trivial closed
invariant convex set. -/
theorem corB2 (hdim : 2 ≤ Module.rank ℝ X) {T : X →L[ℝ] X} (hSA : SA T) (hL : Ltriv T)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {w : ℝ} (hw : w ≠ 0) :
    Ctriv ((-ρ) • (1 + w • T)) :=
  convex_basic_iii_i _ (corB2_condIII hdim hSA hL hρ hw)

end CorB2

end ConvexISP
