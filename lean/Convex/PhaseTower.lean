import Convex.CompanionStep
import Convex.TowerSA

/-!
# Towers with a phase

`convex-ISP-05.tex`, the existence argument after Proposition 6.5 (`prop:negative`), for a tower
built with the phase version of the companion step \[Badea, Proposition 3.2(e)\]:

* `Tower.HasPhase`: the relations (6.3) (`eq:phase`) for a phase $`\lambda_0`;
* `exists_tower_phase`: towers with a given phase of modulus $`1` which satisfy (T6);
* `Tower.HasPhase.tendsto`: if $`\lambda_0^2 = i`, then $`p_n(T) \to iT^2` in the strong operator
  topology, where $`p_n(z) = \varepsilon_{n+1}^{-2}z^{2d_n}`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-! ## The relations -/

/-- The property of the step in \[Badea, Proposition 3.2(e)\]:
$`S_\varepsilon^d = \lambda\varepsilon y`, with $`\|y\| \le 1` and
$`\|y - (t \otimes I_D)(E_+ - E_-)\| \le 2\tau`. -/
def phaseProp (lam : ℂ) : StepProp := fun K _ _ _ t τ D R =>
  ∃ y : Pw (D - 1) K →L[ℂ] Pw (D - 1) K, ‖y‖ ≤ 1 ∧ ‖y - Zop (D - 1) t‖ ≤ 2 * τ ∧
    ∀ ε : ℝ, 0 < ε → ε * ‖R‖ ≤ τ → Seps t R ε ^ finrank ℂ K = (lam * ε) • y

/-- The companion step with the phase $`\lambda`. -/
theorem hasStepWith_phase {lam : ℂ} (hlam : ‖lam‖ = 1) : HasStepWith 7 (phaseProp lam) := by
  intro K _ _ _ t ht hd τ hτ hτ1
  obtain ⟨e, he, -⟩ := id ht
  obtain ⟨m, R, y, hm, hy, hyZ, h, -⟩ := exists_companion ht hd he hτ hτ1
  have hlam0 : lam ≠ 0 := by rintro rfl; simp at hlam
  have key : ∀ ε : ℝ, 0 < ε → ε * ‖lam • R‖ ≤ τ →
      IsStepAt 7 t τ (Seps t (lam • R) ε) ∧ Seps t (lam • R) ε ^ finrank ℂ K = (lam * ε) • y := by
    intro ε hε hεR
    have e1 : Seps t (lam • R) ε = IspMinimal.lift m t + (lam * ε) • R := by
      rw [Seps, smul_smul, mul_comm]
    rw [e1]
    refine h _ (mul_ne_zero hlam0 (Complex.ofReal_ne_zero.2 hε.ne')) ?_
    rw [norm_smul, hlam, one_mul] at hεR
    rwa [norm_mul, hlam, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  exact ⟨m + 1, lam • R, ⟨by omega, hm, fun ε hε hεR => (key ε hε hεR).1⟩,
    y, hy, hyZ, fun ε hε hεR => (key ε hε hεR).2⟩

namespace Tower

variable (P : Tower)

/-- $`Z_{n+1} = (t_n \otimes I_{D_{n+1}})(E_+ - E_-)`, on $`K_{n+1}`. -/
def Z (n : ℕ) : P.K (n + 1) →L[ℂ] P.K (n + 1) :=
  (P.slots n).symm.toLinearIsometry.toContinuousLinearMap ∘L Zop (P.D (n + 1) - 1) (P.t n) ∘L
    (P.slots n).toLinearIsometry.toContinuousLinearMap

/-- The relations (6.3) (`eq:phase`):
$`t_{n+1}^{d_n} = \lambda_0\varepsilon_{n+1}Y_{n+1}`, $`\|Y_{n+1}\| \le 1` and
$`\|Y_{n+1} - Z_{n+1}\| \le 2\tau_{n+1}`. -/
structure HasPhase (lam : ℂ) (ε : ℕ → ℝ) (Y : ∀ n, P.K (n + 1) →L[ℂ] P.K (n + 1)) : Prop where
  ε_pos : ∀ n, 0 < ε n
  pow_eq : ∀ n, P.t (n + 1) ^ P.d n = (lam * ε n) • Y n
  norm_Y : ∀ n, ‖Y n‖ ≤ 1
  norm_sub : ∀ n, ‖Y n - P.Z n‖ ≤ 2 * P.τ (n + 1)

end Tower

/-- For every phase $`\lambda`, $`|\lambda| = 1`, a block $`(K_0, t_0)` with $`\|t_0\| < 1` is the
initial block of a tower satisfying (T6) and the relations (6.3). -/
theorem exists_tower_phase {lam : ℂ} (hlam : ‖lam‖ = 1)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1) :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ P.T6 ∧ ∃ ε Y, P.HasPhase lam ε Y := by
  obtain ⟨P, hP0, hP⟩ :=
    lem_construction_with (by norm_num) (hasStepWith_phase hlam) t0 h0 hd0 hn0 bT56 bT56_pos
  refine ⟨P, hP0, (P.T5_T6_of_le fun n => (hP n).1).2, ?_⟩
  have key : ∀ n, ∃ (ε : ℝ) (Y : P.K (n + 1) →L[ℂ] P.K (n + 1)), 0 < ε ∧
      P.t (n + 1) ^ P.d n = (lam * ε) • Y ∧ ‖Y‖ ≤ 1 ∧ ‖Y - P.Z n‖ ≤ 2 * P.τ (n + 1) := by
    intro n
    obtain ⟨-, ⟨R, ε, -, ⟨y, hy, hyZ, hpow⟩, hε, hεR, ht⟩, -⟩ := hP n
    set s := P.slots n
    -- transport from `K_n^D` to `K_{n+1}`
    let tr : (Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) →
        P.K (n + 1) →L[ℂ] P.K (n + 1) := fun A =>
      s.symm.toLinearIsometry.toContinuousLinearMap ∘L A ∘L s.toLinearIsometry.toContinuousLinearMap
    have htr : ∀ A, ‖tr A‖ ≤ ‖A‖ := fun A => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      change ‖s.symm (A (s v))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact (A.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    refine ⟨ε, tr y, hε, ?_, (htr y).trans hy, ?_⟩
    · have hk : ∀ k v, s ((P.t (n + 1) ^ k) v) = (Seps (P.t n) R ε ^ k) (s v) := by
        intro k
        induction k with
        | zero => exact fun _ => rfl
        | succ k ih =>
          intro v
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ht, ih]
      ext v
      apply s.injective
      rw [hk, Tower.d, hpow ε hε hεR]
      change (lam * ε) • y (s v) = s ((lam * ε) • s.symm (y (s v)))
      rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
    · have e : tr y - P.Z n = tr (y - Zop (P.D (n + 1) - 1) (P.t n)) := by
        ext v
        change s.symm _ - s.symm _ = s.symm (_ - _)
        rw [map_sub]
        rfl
      rw [e]
      exact (htr _).trans hyZ
  choose ε Y h1 h2 h3 h4 using key
  exact ⟨ε, Y, h1, h2, h3, h4⟩

/-! ## The polynomials $`p_n` -/

namespace Tower

variable (P : Tower) {lam : ℂ} {ε : ℕ → ℝ} {Y : ∀ n, P.K (n + 1) →L[ℂ] P.K (n + 1)}

/-- $`p_n(z) = \varepsilon_{n+1}^{-2}z^{2d_n}`. -/
def phasePoly (ε : ℕ → ℝ) (n : ℕ) : ℝ[X] := C ((ε n)⁻¹ ^ 2) * X ^ (2 * P.d n)

theorem aeval_phasePoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ)
    (A : E →L[ℂ] E) : aeval A ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) =
      (((ε n)⁻¹ ^ 2 : ℝ) : ℂ) • A ^ (2 * P.d n) := by
  simp [phasePoly, Algebra.smul_def]

/-- $`Z_{n+1}^2u = t_n^2u` for $`u \in K_n \subset K_{n+1}`. -/
theorem Z_Z_ι (n : ℕ) (u : P.K n) : P.Z n (P.Z n (P.ι n u)) = P.ι n (P.t n (P.t n u)) := by
  have hD := P.one_le_Dpred n
  apply (P.slots n).injective
  change P.slots n ((P.slots n).symm (Zop _ _ (P.slots n ((P.slots n).symm (Zop _ _ (P.slots n
    ((P.slots n).symm (Vmap _ _ u)))))))) = P.slots n ((P.slots n).symm (Vmap _ _ _))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  refine PiLp.ext fun s => ?_
  change sigma _ s • P.t n (sigma _ s • P.t n (Vmap _ _ u s)) = _
  rw [map_smul, smul_smul]
  by_cases h0 : s = 0
  · subst h0
    rw [sigma_zero hD, Vmap_apply_zero hD, Vmap_apply_zero hD]
    simp
  by_cases hl : s = Fin.last _
  · subst hl
    rw [sigma_last, Vmap_apply_last hD, Vmap_apply_last hD]
    simp
  · rw [Vmap_apply_ne h0 hl, Vmap_apply_ne h0 hl]
    simp

variable {P} (h : P.HasPhase lam ε Y) (hlam : lam ^ 2 = Complex.I)
include h hlam

/-- $`A_n = p_n(t_{n+1}) = iY_{n+1}^2`. -/
theorem HasPhase.aeval_t (n : ℕ) :
    aeval (P.t (n + 1)) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) = Complex.I • (Y n * Y n) := by
  have hε : (ε n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.ε_pos n).ne'
  rw [aeval_phasePoly, mul_comm 2, pow_mul, h.pow_eq, pow_two ((lam * _) • Y n), smul_mul_smul_comm, smul_smul]
  congr 1
  push_cast
  field_simp
  rw [← hlam]

theorem HasPhase.norm_aeval_t_le (n : ℕ) :
    ‖aeval (P.t (n + 1)) ((P.phasePoly ε n).map (algebraMap ℝ ℂ))‖ ≤ 1 := by
  rw [h.aeval_t hlam, norm_smul, Complex.norm_I, one_mul]
  exact (IspMinimal.norm_mul_le_of_le (h.norm_Y n) (h.norm_Y n)).trans_eq (one_mul 1)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

/-- $`\|p_n(T) - p_n(\widehat t_{n+1})\| \le 2L(t_{n+1})\tau_{n+2} \le \Gamma_{n+2}`: the
coefficient of $`p_n`, which may be large, is controlled by $`L(t_{n+1})`. -/
theorem HasPhase.norm_aeval_sub_le (n : ℕ) :
    ‖aeval (P.limitOp J hJ) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) -
      aeval (P.hat J hJ (n + 1) (P.t (n + 1))) ((P.phasePoly ε n).map (algebraMap ℝ ℂ))‖ ≤
      P.Γ (n + 2) := by
  set p := (P.phasePoly ε n).map (algebraMap ℝ ℂ)
  have hdvd : X ^ 2 ∣ p := by
    simp only [p, phasePoly, Polynomial.map_mul, Polynomial.map_pow, map_X]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := P.d_pos n; omega)) _
  have hdeg : p.natDegree < finrank ℂ (P.K (n + 1)) := by
    refine (natDegree_map_le.trans (natDegree_C_mul_X_pow_le _ _)).trans_lt ?_
    have h1 := P.d_succ n
    have := P.three_le_D n
    have := P.d_pos n
    change 2 * P.d n < P.d (n + 1)
    rw [h1]; nlinarith
  have hL : IspMinimal.ell p ≤ L (P.t (n + 1)) :=
    ell_le_L (P.block (n + 1)) hdvd hdeg (h.norm_aeval_t_le hlam n)
  have hτ := (P.τ_pos (n + 1)).le
  calc _ ≤ IspMinimal.ell p * ‖P.limitOp J hJ - P.hat J hJ (n + 1) (P.t (n + 1))‖ :=
        IspMinimal.norm_aeval_sub_le _ _ (P.norm_limitOp_le J hJ) (P.norm_hat_t_le J hJ _) p
    _ ≤ L (P.t (n + 1)) * (2 * P.τ (n + 2)) :=
        mul_le_mul hL (P.norm_limitOp_sub_hat_le J hJ (n + 1)) (norm_nonneg _)
          (zero_le_one.trans (one_le_L _))
    _ ≤ P.Γ (n + 2) := by linarith [P.schedule n]

/-- $`p_n(\widehat t_{n+1})v = iY_{n+1}^2v` for $`v \in K_{n+1}`. -/
theorem HasPhase.aeval_hat_apply (n : ℕ) (v : P.K (n + 1)) :
    aeval (P.hat J hJ (n + 1) (P.t (n + 1))) ((P.phasePoly ε n).map (algebraMap ℝ ℂ))
      (J (n + 1) v) = J (n + 1) (Complex.I • Y n (Y n v)) := by
  have h1 := congrArg (fun A : P.K (n + 1) →L[ℂ] P.K (n + 1) => A v) (h.aeval_t hlam n)
  rw [aeval_phasePoly] at h1
  rw [aeval_phasePoly, ← P.hat_pow J hJ, smul_apply, P.hat_apply J hJ _ _ le_rfl, P.ampSeq_self,
    ← map_smul]
  exact congrArg _ h1

/-- $`\|(p_n(T) - iT^2)u\| \le (\Gamma_{n+2} + 8\tau_{n+1})\|u\|` for $`u \in K_n`. -/
theorem HasPhase.norm_sub_le (n : ℕ) (u : P.K n) :
    ‖aeval (P.limitOp J hJ) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) (J n u) -
      Complex.I • (P.limitOp J hJ ^ 2) (J n u)‖ ≤ (P.Γ (n + 2) + 8 * P.τ (n + 1)) * ‖u‖ := by
  set T := P.limitOp J hJ
  set th := P.hat J hJ n (P.t n)
  set p := (P.phasePoly ε n).map (algebraMap ℝ ℂ)
  have hτ := (P.τ_pos n).le
  have hu : ‖P.ι n u‖ = ‖u‖ := LinearIsometry.norm_map _ _
  have h1 : ‖aeval T p (J n u) - J (n + 1) (Complex.I • Y n (Y n (P.ι n u)))‖ ≤
      P.Γ (n + 2) * ‖u‖ := by
    rw [← h.aeval_hat_apply hlam J hJ, hJ.comp, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right (h.norm_aeval_sub_le hlam J hJ n) (norm_nonneg _)
  have hZ1 : ‖P.Z n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖(P.slots n).symm (Zop _ _ (P.slots n v))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (norm_Zop_le _ (P.norm_t n)) (norm_nonneg _)
  have h2 : ‖J (n + 1) (Complex.I • Y n (Y n (P.ι n u))) - Complex.I • (th ^ 2) (J n u)‖ ≤
      4 * P.τ (n + 1) * ‖u‖ := by
    have e1 : (th ^ 2) (J n u) = J (n + 1) (P.Z n (P.Z n (P.ι n u))) := by
      rw [P.Z_Z_ι, hJ.comp, ← P.hat_pow J hJ, P.hat_apply J hJ _ _ le_rfl, P.ampSeq_self, pow_two]
      rfl
    rw [e1, map_smul, ← smul_sub, norm_smul, Complex.norm_I, one_mul, ← map_sub,
      LinearIsometry.norm_map]
    have h3 : ‖Y n * Y n - P.Z n * P.Z n‖ ≤ 4 * P.τ (n + 1) := by
      have := norm_mul_sub_mul_le _ _ _ _ (h.norm_Y n) (h.norm_sub n) (h.norm_sub n) hZ1
      linarith
    refine ((Y n * Y n - P.Z n * P.Z n).le_opNorm (P.ι n u)).trans ?_
    rw [hu]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have h4 : ‖Complex.I • (th ^ 2) (J n u) - Complex.I • (T ^ 2) (J n u)‖ ≤
      4 * P.τ (n + 1) * ‖u‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h5 := P.norm_limitOp_sub_hat_le J hJ n
    rw [norm_sub_rev] at h5
    have := norm_mul_sub_mul_le _ _ _ _ (P.norm_hat_t_le J hJ n) h5 h5 (P.norm_limitOp_le J hJ)
    rw [pow_two, pow_two]
    linarith
  have := norm_sub_le_norm_sub_add_norm_sub (aeval T p (J n u))
    (J (n + 1) (Complex.I • Y n (Y n (P.ι n u)))) (Complex.I • (T ^ 2) (J n u))
  have := norm_sub_le_norm_sub_add_norm_sub (J (n + 1) (Complex.I • Y n (Y n (P.ι n u))))
    (Complex.I • (th ^ 2) (J n u)) (Complex.I • (T ^ 2) (J n u))
  linarith

omit h hlam in
theorem tendsto_Γ (P : Tower) : Tendsto (fun n => P.Γ (n + 2)) atTop (𝓝 0) := by
  refine (summable_of_sum_range_le (c := P.μ 1 / 4) (fun n => (P.Γ_pos (n + 1)).le) fun k => ?_
    ).tendsto_atTop_zero
  have h := P.sum_Γ 0 k
  simp only [show ∀ j, 0 + 2 + j = j + 2 from fun j => by ring] at h
  exact h

omit h hlam in
theorem tendsto_τ (P : Tower) : Tendsto (fun n => P.τ (n + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => P.τ 1 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (P.τ 1)
  refine squeeze_zero (fun n => (P.τ_pos n).le) (fun n => ?_) h1
  simpa [add_comm] using P.τ_le 0 n

/-- $`p_n(T) \to iT^2` in the strong operator topology. -/
theorem HasPhase.tendsto (x : H) :
    Tendsto (fun n => aeval (P.limitOp J hJ) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) x) atTop
      (𝓝 (Complex.I • (P.limitOp J hJ ^ 2) x)) := by
  set T := P.limitOp J hJ
  set B : ℕ → H →L[ℂ] H := fun n =>
    aeval T ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) - Complex.I • T ^ 2
  -- the operators `p_n(T)` are uniformly bounded
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ‖B n‖ ≤ M := by
    obtain ⟨G, hG⟩ := (tendsto_Γ P).bddAbove_range
    refine ⟨G + 1 + ‖Complex.I • T ^ 2‖, fun n => ?_⟩
    have h1 : P.Γ (n + 2) ≤ G := hG ⟨n, rfl⟩
    have h2 := h.norm_aeval_sub_le hlam J hJ n
    have h3 : ‖aeval (P.hat J hJ (n + 1) (P.t (n + 1)))
        ((P.phasePoly ε n).map (algebraMap ℝ ℂ))‖ ≤ 1 := by
      have e : aeval (P.hat J hJ (n + 1) (P.t (n + 1))) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) =
          P.hat J hJ (n + 1) (Complex.I • (Y n * Y n)) := by
        refine P.ext_levels J hJ (n + 1) _ _ fun m hm v => ?_
        have hsm : ∀ (c : ℂ) (A : P.K (n + 1) →L[ℂ] P.K (n + 1)) (m : ℕ), n + 1 ≤ m →
            P.ampSeq (n + 1) (c • A) m = c • P.ampSeq (n + 1) A m := by
          intro c A m hm
          induction m, hm using Nat.le_induction with
          | base => rw [ampSeq_self, ampSeq_self]
          | succ m hm ih =>
            rw [ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ih]
            ext v
            change (P.slots m).symm (c • IspMinimal.lift _ _ (P.slots m v)) = _
            rw [map_smul]; rfl
        rw [aeval_phasePoly, ← h.aeval_t hlam, aeval_phasePoly, ← P.hat_pow J hJ, smul_apply,
          P.hat_apply J hJ _ _ hm, P.hat_apply J hJ _ _ hm, hsm _ _ _ hm, smul_apply, map_smul]
      rw [e, ← h.aeval_t hlam]
      exact (P.norm_hat_le J hJ _ _).trans (h.norm_aeval_t_le hlam n)
    have h4 := norm_le_norm_add_norm_sub' (aeval T ((P.phasePoly ε n).map (algebraMap ℝ ℂ)))
      (aeval (P.hat J hJ (n + 1) (P.t (n + 1))) ((P.phasePoly ε n).map (algebraMap ℝ ℂ)))
    have h5 := _root_.norm_sub_le (aeval T ((P.phasePoly ε n).map (algebraMap ℝ ℂ)))
      (Complex.I • T ^ 2)
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h0 : Tendsto (fun n => P.Γ (n + 2) + 8 * P.τ (n + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_Γ P).add ((tendsto_τ P).const_mul 8)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- approximate `x` by a vector `u` of `K_N`
  obtain ⟨N, -, u, hu⟩ := P.dense_levels J hJ 0 x (show 0 < δ / (2 * (M + 1)) by positivity)
  have h1 : Tendsto (fun n => (P.Γ (n + 2) + 8 * P.τ (n + 1)) * ‖u‖) atTop (𝓝 0) := by
    simpa using h0.mul_const ‖u‖
  obtain ⟨n₀, hn₀⟩ := (h1.eventually (gt_mem_nhds (half_pos hδ))).exists_forall_of_atTop
  refine ⟨max N n₀, fun n hn => ?_⟩
  obtain ⟨u', hu', hnu⟩ : ∃ u' : P.K n, J n u' = J N u ∧ ‖u'‖ = ‖u‖ := by
    have hNn : N ≤ n := (le_max_left _ _).trans hn
    clear hn
    induction n, hNn using Nat.le_induction with
    | base => exact ⟨u, rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨u', h1, h2⟩ := ih
      exact ⟨P.ι n u', (hJ.comp n u').trans h1, by rw [LinearIsometry.norm_map, h2]⟩
  have h2 : ‖B n (J N u)‖ < δ / 2 := by
    rw [← hu']
    refine (h.norm_sub_le hlam J hJ n u').trans_lt ?_
    rw [hnu]
    exact hn₀ n ((le_max_right _ _).trans hn)
  have h3 : ‖B n (x - J N u)‖ ≤ δ / 2 := by
    refine ((B n).le_opNorm _).trans ((mul_le_mul (hM n) hu (norm_nonneg _) hM0).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have e : aeval T ((P.phasePoly ε n).map (algebraMap ℝ ℂ)) x - Complex.I • (T ^ 2) x =
      B n (J N u) + B n (x - J N u) := by
    rw [← map_add, add_sub_cancel]; rfl
  rw [dist_eq_norm, e]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Tower

end ConvexISP
