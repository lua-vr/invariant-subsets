/-
§9 of `subset.tex` (`sec:real`): the conversion steps preserve realness.

* `Construction.exists_next_convR` : `exists_next_conv'` (`Subset/TowerFree.lean`) from a real level and
  for a real target, with a real next level and a real `V` (the proof of `exists_next_conv'`, with the
  grid of `exists_convOut` made explicit);
* `Construction.exists_next_retR`  : `exists_next_ret` (`Subset/ReturnsExists.lean`) likewise.
-/

import Subset.RealStepsSep

open Polynomial Module Filter Topology
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The conversion step (not a return step) from a real level, for a real target: the next level is
real and `V` commutes with the conjugations. -/
theorem exists_next_convR (F : Free) {n : ℕ} (xa : XLevel n) (hn : n % 3 = 2) (hnr : ¬ IsRet n)
    (hτ0 : 0 < τ n) (hτ1 : τ n ≤ 1)
    (hϑ : max 1 (dnorm (tgt n (finrank ℂ xa.lev.K))) < ϑ n (finrank ℂ xa.lev.K))
    (hqr : ∀ k, conj ((tgt n (finrank ℂ xa.lev.K)).coeff k) = (tgt n (finrank ℂ xa.lev.K)).coeff k)
    (hrt : ∀ v, xa.lev.t (stdConj xa.lev.K v) = stdConj xa.lev.K (xa.lev.t v))
    (hre : stdConj xa.lev.K xa.lev.e = xa.lev.e) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n xa b //
      (IsRet n → RetStep n (τ n) xa.lev.t xa.lev.e b.lev.t X.L.V X.L.c) ∧
      RealConcl xa.lev b.lev X.L.V}) := by
  classical
  set a := xa.lev with ha
  have hθ := a.θ_pos
  set d := finrank ℂ a.K with hd
  have hd0 : 0 < d := a.block.finrank_pos
  set q := tgt n d with hq
  set η := min ((1 / 2 : ℝ) ^ (n + 1)) (min (F.ηb n) (xa.ηacc n)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (F.ηb_pos n) (xa.ηacc_pos n))
  have hηle : η ≤ (1 / 2) ^ (n + 1) := min_le_left _ _
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨Γ, -, -, m, hm, h⟩ :=
    conversion_grid a.t a.e a.block q (ϑ n d) (τ n) η hϑ hτ0 hτ1 hη0 hη1
  set rk := 2 * m + 1 with hrk
  set ξ := min (F.ξb n (xa.A + rk)) (xa.ξacc n) with hξ
  have hξ0 : 0 < ξ := lt_min (F.ξb_pos _ _) (xa.ξacc_pos n)
  obtain ⟨γ₀, hγ₀, Λ, hΛ, h⟩ := h ξ hξ0
  have hρ := one_lt_rho hτ0 hd0
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ / γ₀) hρ
  set c₀ := max k (max (d + max 1 q.natDegree) (F.cmin n d)) + 1 with hc₀
  set c := F.cdiv n * c₀ with hc
  have hcc₀ : c₀ ≤ c := Nat.le_mul_of_pos_left _ (F.cdiv_pos n)
  have hc1 : d + max 1 q.natDegree < c :=
    lt_of_lt_of_le (Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))) hcc₀
  have hckc : k ≤ c - 1 := by
    have : k ≤ max k (max (d + max 1 q.natDegree) (F.cmin n d)) := le_max_left _ _
    omega
  have hc2 : Λ ≤ γ₀ * rho (τ n) d ^ (c - 1) := by
    have h1 : rho (τ n) d ^ k ≤ rho (τ n) d ^ (c - 1) := pow_le_pow_right₀ hρ.le hckc
    rw [div_lt_iff₀ hγ₀] at hk
    nlinarith
  have G := h γ₀ hγ₀ le_rfl c hc1 hc2
  have hdc' : d ≤ c := by omega
  let O : ConvOut a.t a.e q (ϑ n d) (τ n) η ξ m c :=
    { E := (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).E
      J := (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).Jₗᵢ (r := 0) (Nat.succ_pos m) hdc'
      S := (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).S
      D := (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).D
      finrank_E := (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).finrank_E
      block := G.block
      D_J := G.D_J
      Dadj_J := G.Dadj_J
      shifts := G.shifts
      rank_le := G.rank_le
      traceNorm_le := G.traceNorm_le
      low_diff := G.low_diff
      low_norm := G.low_norm
      low_inter := G.low_inter
      low_inter_adj := G.low_inter_adj
      low_comp := G.low_comp
      compress_pow := G.compress_pow
      pow_inter := G.pow_inter
      pow_inter_adj := G.pow_inter_adj
      norm_pow := G.norm_pow }
  have hdc : d < c := lt_of_le_of_lt (Nat.le_add_right _ _) hc1
  let b : Level (n + 1) :=
    { K := O.E, t := O.S, e := O.J a.e, θ := a.θ, μbar := a.μbar
      block := O.block
      θ_pos := hθ
      θ_le := a.θ_le
      μbar_pos := a.μbar_pos
      θ_small := fun h' => by omega }
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk ∧ ∀ v, L.V v = O.J v by
    obtain ⟨L, hL, hLV⟩ := h
    have hJ : ∀ (r : ℕ) (v : a.K), (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).J r (stdConj a.K v) =
        conjE ((convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).J r v) := fun r v => convGrid_J_conj r v
    exact real_pack (b := b) (rk := rk) ⟨L, rk, rfl, rfl, rfl, hL⟩ conjE
      (stdU (Fin (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).rstar ×
        Fin (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).c))
      (fun x => stdConj_stdU _ x) (fun x => convGrid_S_conj hqr hrt hre x)
      (by
        change conjE ((convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).J 0 a.e) =
          (convGrid a.t a.e q (ϑ n d) (τ n) Γ m γ₀ c).J 0 a.e
        rw [← hJ, hre])
      (fun v => (hLV _).trans (Eq.trans (hJ 0 v) (congrArg conjE (hLV v).symm)))
      (fun h' => absurd h' hnr)
  refine ⟨
        { V := O.J, D := O.D, Wp := adjoint O.J.toContinuousLinearMap
          Wm := adjoint O.J.toContinuousLinearMap, η := η, ν := 6 * a.θ, μ := 1, c := c
          η_pos := hη0
          η_le := hηle
          ν_pos := by positivity
          μ_pos := one_pos
          ν_le := a.θ_small hn
          μbar_le := le_rfl
          μbar_le_μ := fun h' => by omega
          D_V := O.D_J
          Dadj_V := O.Dadj_J
          shifts_sep := fun h' => absurd hn h'
          shifts_conv := fun _ => ⟨_, _, _, ?_, O.shifts⟩
          low_diff := O.low_diff
          Wp_V := ?_
          Wm_V := ?_
          pyth := ?_
          split := ?_
          reach := fun h' => by omega
          c_lt := fun _ => ?_
          conv := fun _ => O.pow_inter
          conv_adj := fun _ => O.pow_inter_adj
          conv_norm := fun _ => O.norm_pow
          two_mul := ?_ },
    { rank_le := O.rank_le
      rk_sep := fun h' => absurd hn h'
      η_le := (min_le_right _ _).trans (min_le_left _ _)
      η_le_acc := (min_le_right _ _).trans (min_le_right _ _)
      trace := O.traceNorm_le.trans (min_le_left _ _)
      trace_acc := O.traceNorm_le.trans (min_le_right _ _)
      c_dvd := fun _ => Dvd.intro _ rfl
      c_ge := fun _ => ?_
      gap := fun _ => O.gapShift
      sepF := fun h' => absurd hn h' }, fun _ => rfl⟩
  · rintro (i | i)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext v
    exact adjoint_isometry_apply O.J v
  · ext v
    exact adjoint_isometry_apply O.J v
  · intro v
    have h1 := norm_adjoint_isometry_le O.J v
    have h2 := norm_nonneg (adjoint O.J.toContinuousLinearMap v)
    nlinarith
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb, hg6⟩ := O.conv_split hτ0 hτ1 hη0 hη1 a.θ hθ a.θ_le pp pm hpp hpm
    refine ⟨g, hg, ?_⟩
    rw [ContinuousLinearMap.adjoint_adjoint]
    rw [conjIso_add] at hgb
    exact hgb.trans hg6
  · change c < finrank ℂ O.E
    rw [O.finrank_E]
    have hc0 : 0 < c := by omega
    nlinarith
  · change 2 * d ≤ finrank ℂ O.E
    rw [O.finrank_E]
    nlinarith
  · change F.cmin n d ≤ c
    have : F.cmin n d ≤ max k (max (d + max 1 q.natDegree) (F.cmin n d)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    omega

/-- The return step from a real level: the next level is real and `V` commutes with the
conjugations. -/
theorem exists_next_retR (F : Free) {n : ℕ} (xa : XLevel n) (hn : IsRet n) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (htgt : tgt n (finrank ℂ xa.lev.K) = 1)
    (hϑ : 1 < ϑ n (finrank ℂ xa.lev.K))
    (hrt : ∀ v, xa.lev.t (stdConj xa.lev.K v) = stdConj xa.lev.K (xa.lev.t v))
    (hre : stdConj xa.lev.K xa.lev.e = xa.lev.e) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n xa b //
      (IsRet n → RetStep n (τ n) xa.lev.t xa.lev.e b.lev.t X.L.V X.L.c) ∧
      RealConcl xa.lev b.lev X.L.V}) := by
  classical
  have hn3 : n % 3 = 2 := hn.conv
  have hn5 := hn.five_le
  set a := xa.lev with ha
  have hθ := a.θ_pos
  set d := finrank ℂ a.K with hd
  have hd0 : 0 < d := a.block.finrank_pos
  set η := min ((1 / 2 : ℝ) ^ (n + 1)) (min (F.ηb n) (xa.ηacc n)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (F.ηb_pos n) (xa.ηacc_pos n))
  have hηle : η ≤ (1 / 2) ^ (n + 1) := min_le_left _ _
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hϑ' : max 1 (dnorm (1 : ℂ[X])) < ϑ n d := by rw [dnorm_one, max_self]; exact hϑ
  obtain ⟨Γ, hΓ, hΓ1, m, hm, h⟩ :=
    conversion_grid a.t a.e a.block 1 (ϑ n d) (τ n) η hϑ' hτ0 hτ1 hη0 hη1
  set rk := 2 * m + 1 with hrk
  set ξ := min (F.ξb n (xa.A + rk)) (xa.ξacc n) with hξ
  have hξ0 : 0 < ξ := lt_min (F.ξb_pos _ _) (xa.ξacc_pos n)
  obtain ⟨γ₀, hγ₀, Λ, hΛ, h⟩ := h ξ hξ0
  set ρ := rho (τ n) d with hρdef
  have hρ : 1 < ρ := one_lt_rho hτ0 hd0
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  set σ := ρ ^ (1 / 2 : ℝ) with hσdef
  have hσ : 1 < σ := Real.one_lt_rpow hρ (by norm_num)
  set C1 := max ((1 + τ n) * κ a.t a.e) (m * κ' a.t a.e) with hC1def
  set C2 := min (windowA a.t a.e) (windowA' a.t a.e / (1 + τ n)) with hC2def
  have hC2 : 0 < C2 :=
    lt_min (windowA_pos a.block) (div_pos (windowA'_pos a.block) (by linarith))
  have hC1 : 0 ≤ C1 := le_max_of_le_left (mul_nonneg (by linarith) κ_nonneg)
  set B := max (max (1 / γ₀) (Λ * ρ)) (max (C1 * 2 ^ n) (n / C2)) with hBdef
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt B hσ
  set k₁ := max k₀ (max (d + 1) (F.cmin n d)) + 1 with hk₁
  set k := (n.factorial * F.cdiv n) * k₁ with hk
  have hpos : 0 < n.factorial * F.cdiv n := Nat.mul_pos (Nat.factorial_pos n) (F.cdiv_pos n)
  have hk₁k : k₁ ≤ k := Nat.le_mul_of_pos_left _ hpos
  have hkk₀ : k₀ ≤ k := by have := le_max_left k₀ (max (d + 1) (F.cmin n d)); omega
  have hdk : d + 1 < k := by
    have := (le_max_left (d + 1) (F.cmin n d)).trans (le_max_right k₀ _); omega
  have hcmin : F.cmin n d ≤ k := by
    have := (le_max_right (d + 1) (F.cmin n d)).trans (le_max_right k₀ _); omega
  set x := σ ^ k with hxdef
  have hxB : B ≤ x := hk₀.le.trans (pow_le_pow_right₀ hσ.le hkk₀)
  have hx0 : 0 < x := pow_pos (lt_trans one_pos hσ) k
  have hxr : ρ ^ ((k : ℝ) / 2) = x := by
    rw [hxdef, hσdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; congr 1; ring
  have hxinv : ρ ^ (-(k : ℝ) / 2) = x⁻¹ := by
    rw [← hxr, ← Real.rpow_neg hρ0.le]; congr 1; ring
  have hn1 : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set c := n * k with hc
  set γ : ℝ := if IsFwd n then ρ ^ (-((n : ℝ) - 1 / 2) * (k : ℝ)) else ρ ^ (-(k : ℝ) / 2) with hγdef
  have hγ0 : 0 < γ := by
    simp only [hγdef]; split_ifs <;> exact Real.rpow_pos_of_pos hρ0 _
  have hγle : γ ≤ x⁻¹ := by
    simp only [hγdef]
    split_ifs
    · rw [← hxinv]
      exact Real.rpow_le_rpow_of_exponent_le hρ.le (by nlinarith)
    · exact hxinv.le
  have hγge : ρ ^ (-((n : ℝ) - 1 / 2) * (k : ℝ)) ≤ γ := by
    simp only [hγdef]
    split_ifs
    · exact le_rfl
    · exact Real.rpow_le_rpow_of_exponent_le hρ.le (by nlinarith)
  have h1γ : x⁻¹ ≤ γ₀ := by
    rw [inv_le_comm₀ hx0 hγ₀, ← one_div]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans hxB
  have hc1' : d + 1 < c := by
    have : 1 * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hc1 : d + max 1 (1 : ℂ[X]).natDegree < c := by rw [natDegree_one]; simpa using hc1'
  have hc2 : Λ ≤ γ * ρ ^ (c - 1) := by
    have e1 : ρ ^ (c - 1) = ρ ^ ((n : ℝ) * k - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), hc]; push_cast; rfl
    have e2 : ρ ^ (-((n : ℝ) - 1 / 2) * (k : ℝ)) * ρ ^ ((n : ℝ) * k - 1) = x / ρ := by
      rw [← Real.rpow_add hρ0, ← hxr, ← Real.rpow_sub_one hρ0.ne']
      congr 1; ring
    have e3 : Λ ≤ x / ρ := by
      rw [le_div_iff₀ hρ0]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans hxB
    rw [e1]
    calc Λ ≤ x / ρ := e3
      _ = ρ ^ (-((n : ℝ) - 1 / 2) * (k : ℝ)) * ρ ^ ((n : ℝ) * k - 1) := e2.symm
      _ ≤ γ * ρ ^ ((n : ℝ) * k - 1) :=
        mul_le_mul_of_nonneg_right hγge (Real.rpow_nonneg hρ0.le _)
  have G := h γ hγ0 (hγle.trans h1γ) c hc1 hc2
  have hdc : d ≤ c := by omega
  have P : ConvPar a.t a.e (1 : ℂ[X]) (ϑ n d) (τ n) Γ m γ c :=
    ⟨a.block, hϑ.le, hτ0, hΓ, hm, hγ0, by simpa [convL] using hc1'⟩
  have hcdvd : F.cdiv n ∣ c :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _) _
  have hcmin' : F.cmin n d ≤ c := by
    have : 1 * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hR : RetStep n (τ n) a.t a.e (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).S
      ((convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).Jₗᵢ (r := 0) (Nat.succ_pos m) hdc) c := by
    refine ⟨k, m, γ, by omega, ⟨F.cdiv n * k₁, by rw [hk]; ring⟩, rfl, fun hf => ?_, fun hadj => ?_,
      ?_, ?_, fun j hj hjc v => ?_⟩
    · rw [hγdef, ite_eq_left hf]
    · have hnf : ¬ IsFwd n := fun hf => by simp only [IsFwd, IsAdj] at hf hadj; omega
      rw [hγdef, ite_eq_right hnf]
    · change C1 * ρ ^ (-(k : ℝ) / 2) ≤ (1 / 2) ^ n
      rw [hxinv, ← div_eq_mul_inv, div_le_iff₀ hx0]
      have h1 : C1 * 2 ^ n ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hxB
      have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      have h3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      nlinarith
    · change (n : ℝ) ≤ C2 * ρ ^ ((k : ℝ) / 2)
      rw [hxr]
      have h1 : (n : ℝ) / C2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hxB
      rw [div_le_iff₀ hC2] at h1
      linarith
    · obtain ⟨-, -, w1, w2, w3, w4⟩ := window_bounds P hj hjc v
      exact ⟨w2, w1, w4, w3⟩
  let O : ConvOut a.t a.e (1 : ℂ[X]) (ϑ n d) (τ n) η ξ m c :=
    { E := (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).E
      J := (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).Jₗᵢ (r := 0) (Nat.succ_pos m) hdc
      S := (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).S
      D := (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).D
      finrank_E := (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).finrank_E
      block := G.block
      D_J := G.D_J
      Dadj_J := G.Dadj_J
      shifts := G.shifts
      rank_le := G.rank_le
      traceNorm_le := G.traceNorm_le
      low_diff := G.low_diff
      low_norm := G.low_norm
      low_inter := G.low_inter
      low_inter_adj := G.low_inter_adj
      low_comp := G.low_comp
      compress_pow := G.compress_pow
      pow_inter := G.pow_inter
      pow_inter_adj := G.pow_inter_adj
      norm_pow := G.norm_pow }
  have hRO : RetStep n (τ n) a.t a.e O.S O.J c := hR
  let b : Level (n + 1) :=
    { K := O.E, t := O.S, e := O.J a.e, θ := a.θ, μbar := a.μbar
      block := O.block
      θ_pos := hθ
      θ_le := a.θ_le
      μbar_pos := a.μbar_pos
      θ_small := fun h' => by omega }
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk ∧
      RetStep n (τ n) a.t a.e b.t L.V L.c ∧ ∀ v, L.V v = O.J v by
    obtain ⟨L, hL, hR, hLV⟩ := h
    have hq1 : ∀ k, conj ((1 : ℂ[X]).coeff k) = (1 : ℂ[X]).coeff k := fun k => by
      rw [coeff_one]; split_ifs <;> simp
    have hJ : ∀ (r : ℕ) (v : a.K), (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).J r (stdConj a.K v) =
        conjE ((convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).J r v) := fun r v => convGrid_J_conj r v
    exact real_pack (b := b) (rk := rk) ⟨L, rk, rfl, rfl, rfl, hL⟩ conjE
      (stdU (Fin (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).rstar ×
        Fin (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).c))
      (fun x => stdConj_stdU _ x) (fun x => convGrid_S_conj hq1 hrt hre x)
      (by
        change conjE ((convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).J 0 a.e) =
          (convGrid a.t a.e 1 (ϑ n d) (τ n) Γ m γ c).J 0 a.e
        rw [← hJ, hre])
      (fun v => (hLV _).trans (Eq.trans (hJ 0 v) (congrArg conjE (hLV v).symm)))
      (fun _ => hR)
  refine ⟨
        { V := O.J, D := O.D, Wp := adjoint O.J.toContinuousLinearMap
          Wm := adjoint O.J.toContinuousLinearMap, η := η, ν := 6 * a.θ, μ := 1, c := c
          η_pos := hη0
          η_le := hηle
          ν_pos := by positivity
          μ_pos := one_pos
          ν_le := a.θ_small hn3
          μbar_le := le_rfl
          μbar_le_μ := fun h' => by omega
          D_V := O.D_J
          Dadj_V := O.Dadj_J
          shifts_sep := fun h' => absurd hn3 h'
          shifts_conv := fun _ => ⟨_, _, _, ?_, O.shifts⟩
          low_diff := O.low_diff
          Wp_V := ?_
          Wm_V := ?_
          pyth := ?_
          split := ?_
          reach := fun h' => by omega
          c_lt := fun _ => ?_
          conv := fun _ => ?_
          conv_adj := fun _ => ?_
          conv_norm := fun _ => ?_
          two_mul := ?_ },
    { rank_le := O.rank_le
      rk_sep := fun h' => absurd hn3 h'
      η_le := (min_le_right _ _).trans (min_le_left _ _)
      η_le_acc := (min_le_right _ _).trans (min_le_right _ _)
      trace := O.traceNorm_le.trans (min_le_left _ _)
      trace_acc := O.traceNorm_le.trans (min_le_right _ _)
      c_dvd := fun _ => ?_
      c_ge := fun _ => ?_
      gap := fun _ => O.gapShift
      sepF := fun h' => absurd hn3 h' }, ?_, fun _ => rfl⟩
  · rintro (i | i)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext v
    exact adjoint_isometry_apply O.J v
  · ext v
    exact adjoint_isometry_apply O.J v
  · intro v
    have h1 := norm_adjoint_isometry_le O.J v
    have h2 := norm_nonneg (adjoint O.J.toContinuousLinearMap v)
    have h3 := pow_le_pow_left₀ h2 h1 2
    calc 1 / 2 * (‖_‖ ^ 2 + ‖_‖ ^ 2) = ‖adjoint O.J.toContinuousLinearMap v‖ ^ 2 := by ring
      _ ≤ _ := h3
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb, hg6⟩ := O.conv_split hτ0 hτ1 hη0 hη1 a.θ hθ a.θ_le pp pm hpp hpm
    refine ⟨g, hg, ?_⟩
    rw [ContinuousLinearMap.adjoint_adjoint]
    rw [conjIso_add] at hgb
    exact hgb.trans hg6
  · change c < finrank ℂ O.E
    rw [O.finrank_E]
    have : 3 * c ≤ (m + 1) * c := Nat.mul_le_mul_right c (by omega)
    omega
  · rw [htgt]; exact O.pow_inter
  · rw [htgt]; exact O.pow_inter_adj
  · rw [htgt]; exact O.norm_pow
  · change 2 * d ≤ finrank ℂ O.E
    rw [O.finrank_E]
    have : 3 * c ≤ (m + 1) * c := Nat.mul_le_mul_right c (by omega)
    omega
  · exact hcdvd
  · exact hcmin'
  · exact hRO

end Construction

end Subset
