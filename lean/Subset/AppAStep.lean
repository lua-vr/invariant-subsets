/-
Appendix A of `subset.tex`: Proposition A.2 (`prop:reis-cstep`, affine conversion, growth factor `ϑ = 2ϱ`).

* `affine_conversion`            : the first part of Proposition A.2;
* `affine_conversion_standard`   : the second part ("Moreover, for `ϱ = 2` and `τ = 1` …").

`AffGridOut`, `StdPar` and the boundary sum are in `Subset/AppAOut.lean`.
-/

import Subset.AppAOut

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)
open Hyp (tab tab_apply tab_single eq_tab ext_single)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

variable {t : K →L[ℂ] K} {e : K} {α β : ℂ} {ϱ ρ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c
local notation "hh" => d + 1
local notation "𝔮" => (C α + C β * X : ℂ[X])

set_option maxHeartbeats 1600000 in
/-- **Proposition A.2** (`prop:reis-cstep`, affine conversion), first part. Let `(K, t, e)` be a block of
dimension `d ≥ 1`, `0 < τ, η ≤ 1`, `ϱ > 1`, `ξ > 0` and `|α| + |β| ≤ ϱ`. For all sufficiently large `c`
there are `E` with `dim E > c`, `J`, `S`, `D` with (a), (b) of Proposition 4.1 (for some number `m` of
recursion rows) and (A.1), (A.2). Here `E`, `J`, `S`, `D` are those of the grid of the proof, with
`ρ = (1 + τ)^{1/d}` and suitable `Γ`, `γ`, `m`. -/
theorem affine_conversion (hb : IsBlock t e) {τ η ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hϱ : 1 < ϱ) (hξ : 0 < ξ) (hαβ : ‖α‖ + ‖β‖ ≤ ϱ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∃ (m : ℕ) (Γ γ : ℝ),
      AffGridOut t e α β ϱ (rho τ d) Γ m γ c τ η ξ (min η (2 / (((d : ℕ) : ℝ) + 1)))
        (ϱ * Real.sqrt (max 1 ‖t‖ ^ 2 + 8) + Real.sqrt 2 * η) := by
  have hd : 0 < d := hb.finrank_pos
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
  have hκ := hb.κ_pos
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hϱ0 : 0 < ϱ := by linarith
  have hα0 := norm_nonneg α
  have hβ0 := norm_nonneg β
  have hρ1 : 1 < rho τ d := one_lt_rho hτ hd
  have hρd : rho τ d ^ d = 1 + τ := rho_pow hτ hd
  have hρ0 : 0 < rho τ d := by linarith
  have hρ2 : rho τ d ≤ 2 := by
    have : rho τ d ^ 1 ≤ rho τ d ^ d := pow_le_pow_right₀ hρ1.le hd
    rw [pow_one] at this
    linarith
  have hρd1 : rho τ d ^ (d + 1) ≤ 4 := by
    rw [pow_succ, hρd]
    nlinarith
  -- δ
  have hB : 0 < lowB t τ := lt_of_lt_of_le (by linarith) (le_lowB (t := t) τ)
  have hden : 0 < 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 := by positivity
  set δ : ℝ := min ξ (η / (2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2)) with hδdef
  have hδ : 0 < δ := lt_min hξ (by positivity)
  have hδξ : δ ≤ ξ := min_le_left _ _
  have hδη : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ ≤ η := by
    have h1 : δ ≤ η / (2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2) := min_le_right _ _
    rw [le_div_iff₀ hden] at h1
    linarith
  -- Γ
  set Γ : ℝ := min 1 (η / (2 * κ t e)) with hΓdef
  have hΓ : 0 < Γ := lt_min one_pos (by positivity)
  have hΓ1 : Γ ≤ 1 := min_le_left _ _
  have hκΓ : κ t e * Γ ≤ η / 2 := by
    have h1 : Γ ≤ η / (2 * κ t e) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- γ
  have hϑinv : 0 < 1 - (2 * ϱ)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ (show (1 : ℝ) < 2 * ϱ by linarith)
    linarith
  have hD : 0 < Γ * (1 - (2 * ϱ)⁻¹) := mul_pos hΓ hϑinv
  set c3 : ℝ := 2 * κ t e + 8 * ϱ / (Γ * (1 - (2 * ϱ)⁻¹)) with hc3def
  have hc3 : 0 < c3 := by positivity
  set γ : ℝ := min (Γ / 2) (min (η / (4 * κ t e * ϱ)) (δ / (3 * c3))) with hγdef
  have hγ : 0 < γ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have g1 : 2 * γ ≤ Γ := by
    have h1 : γ ≤ Γ / 2 := min_le_left _ _
    linarith
  have g2 : 4 * κ t e * ϱ * γ ≤ η := by
    have h1 : γ ≤ η / (4 * κ t e * ϱ) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have g3 : γ * c3 ≤ δ / 3 := by
    have h1 : γ ≤ δ / (3 * c3) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  clear_value γ c3 Γ δ
  -- m
  set η₂ : ℝ := min η (2 / (((d : ℕ) : ℝ) + 1)) with hη₂def
  have hη₂ : 0 < η₂ := lt_min hη (by positivity)
  have hη₂η : η₂ ≤ η := min_le_left _ _
  clear_value η₂
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (ϱ ^ 2 * (κ' t e + 1) / (Γ * η₂)) (one_lt_two (α := ℝ))
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hϱs : (0 : ℝ) < ϱ ^ s := by positivity
  have hbm : ϱ ^ 2 * (κ' t e + 1) ≤ η₂ * (Γ * 2 ^ s) := by
    rw [div_lt_iff₀ (by positivity)] at hs
    nlinarith
  -- c₀
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (3 * ((s : ℝ) + 1) * ((2 * ϱ) ^ (s + 1) * (κ' t e + 2)) / (γ * δ)) hρ1
  refine ⟨n + d + 2, fun c hc => ⟨s + 1, Γ, γ, ?_⟩⟩
  have P : AffPar t e α β ϱ (rho τ d) Γ (s + 1) γ c :=
    ⟨hb, hαβ, hϱ.le, hρ1, hΓ, Nat.succ_pos s |> Nat.succ_le_of_lt, hγ, by omega⟩
  have hαϱ := P.norm_α_le
  have hβϱ := P.norm_β_le
  have hγΓ : γ * rho τ d ^ d ≤ Γ := by rw [hρd]; nlinarith
  have hG : convG Γ (2 * ϱ) (s + 1) = Γ * (2 ^ s * ϱ ^ s) := by
    rw [convG, Nat.add_sub_cancel, mul_pow]
  have hGpos : 0 < Γ * (2 ^ s * ϱ ^ s) := by positivity
  -- the boundary sum
  have hβ : (affGrid t e α β ϱ (rho τ d) Γ (s + 1) γ c).β ≤ δ := by
    refine (affGrid_β_le P hγΓ hΓ1).trans ?_
    have b1 : κ t e * (γ * rho τ d ^ d) ≤ γ * (2 * κ t e) := by
      rw [hρd]
      have : 0 ≤ κ t e * γ := by positivity
      nlinarith
    have b2 : γ * (rho τ d ^ d * (1 + ‖α‖) + ‖β‖ * rho τ d ^ (d + 1)) / (Γ * (1 - (2 * ϱ)⁻¹)) ≤
        γ * (8 * ϱ / (Γ * (1 - (2 * ϱ)⁻¹))) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hγ.le) hD.le
      have h1 : rho τ d ^ d * (1 + ‖α‖) ≤ 2 * (1 + ϱ) := by
        rw [hρd]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have h2 : ‖β‖ * rho τ d ^ (d + 1) ≤ ϱ * 4 :=
        mul_le_mul hβϱ hρd1 (by positivity) hϱ0.le
      linarith
    have b3 : ((s + 1 : ℕ) : ℝ) * ((2 * ϱ) ^ (s + 1) * (κ' t e + 2)) /
        (γ * rho τ d ^ (c - 1)) ≤ δ / 3 := by
      have hgap : 0 < γ * rho τ d ^ (c - 1) := mul_pos hγ (pow_pos hρ0 _)
      rw [div_le_iff₀ hgap]
      rw [div_lt_iff₀ (mul_pos hγ hδ)] at hn
      have h1 : rho τ d ^ n ≤ rho τ d ^ (c - 1) := pow_le_pow_right₀ hρ1.le (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos hγ hδ).le
      push_cast
      nlinarith
    have b4 : γ * (2 * κ t e) + γ * (8 * ϱ / (Γ * (1 - (2 * ϱ)⁻¹))) = γ * c3 := by
      rw [hc3def]; ring
    linarith
  -- the forward estimate
  have hfwd : κ t e * (Γ + ‖β‖ * (γ * rho τ d ^ d)) ≤ η := by
    rw [hρd]
    have h1 : ‖β‖ * (γ * (1 + τ)) ≤ ϱ * (γ * 2) :=
      mul_le_mul hβϱ (mul_le_mul_of_nonneg_left (by linarith) hγ.le) (by positivity) hϱ0.le
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    have e1 : κ t e * (Γ + ‖β‖ * (γ * (1 + τ))) = κ t e * Γ + κ t e * (‖β‖ * (γ * (1 + τ))) := by
      ring
    have e2 : κ t e * (ϱ * (γ * 2)) = 4 * κ t e * ϱ * γ / 2 := by ring
    rw [e1]
    linarith
  -- the corner
  have hadj : ϱ ^ (s + 1 + 1) * κ' t e / convG Γ (2 * ϱ) (s + 1) ≤ η₂ := by
    rw [hG, div_le_iff₀ hGpos]
    have h1 : ϱ ^ 2 * κ' t e ≤ η₂ * (Γ * 2 ^ s) := by
      have e0 : ϱ ^ 2 * (κ' t e + 1) = ϱ ^ 2 * κ' t e + ϱ ^ 2 := by ring
      linarith [sq_nonneg ϱ]
    have h2 := mul_le_mul_of_nonneg_right h1 hϱs.le
    have e1 : ϱ ^ (s + 1 + 1) * κ' t e = ϱ ^ 2 * κ' t e * ϱ ^ s := by ring
    rw [e1]
    linarith
  -- the norm
  set M : ℝ := max 1 ‖t‖ with hMdef
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hnorm : ‖(affGrid t e α β ϱ (rho τ d) Γ (s + 1) γ c).S ^ c‖ ≤
      ϱ * Real.sqrt (M ^ 2 + 8) + Real.sqrt 2 * η := by
    set w : ℝ := Real.sqrt (M ^ 2 + 8) with hwdef
    set v : ℝ := Real.sqrt 2 with hvdef
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have hw : w ^ 2 = M ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hv : v ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hvw : M + 2 ≤ v * w := by
      by_contra hcon
      push Not at hcon
      have h1 : (v * w) ^ 2 < (M + 2) ^ 2 :=
        pow_lt_pow_left₀ hcon (mul_nonneg hv0 hw0) two_ne_zero
      rw [mul_pow, hv, hw] at h1
      nlinarith [sq_nonneg (M - 2)]
    have hR0 : 0 ≤ ϱ * w + v * η := by positivity
    refine (norm_affGrid_Sc_le_sqrt P).trans ?_
    set a : ℝ := ‖((affGrid t e α β ϱ (rho τ d) Γ (s + 1) γ c).S ^ c) ∘L
      (affGrid t e α β ϱ (rho τ d) Γ (s + 1) γ c).J 0‖ with hadef
    set ℓ : ℝ := ϱ * ‖(affGrid t e α β ϱ (rho τ d) Γ (s + 1) γ c).Υ (d + 1) (s + 1)‖ /
      convG Γ (2 * ϱ) (s + 1) with hℓdef
    have ha0 : 0 ≤ a := norm_nonneg _
    have hℓ0 : 0 ≤ ℓ := by rw [hℓdef, hG]; positivity
    have ha : a ≤ ϱ * M + η := by
      refine (norm_affGrid_Sc_J_le P hfwd).trans ?_
      have h1 : ‖t‖ ≤ M := le_max_right _ _
      have h2 : ‖β‖ * ‖t‖ ≤ ‖β‖ * M := mul_le_mul_of_nonneg_left h1 hβ0
      have h3 : ‖α‖ ≤ ‖α‖ * M := le_mul_of_one_le_right hα0 hM1
      have h4 : (‖α‖ + ‖β‖) * M ≤ ϱ * M := mul_le_mul_of_nonneg_right hαβ (by linarith)
      linarith
    have hℓ : ℓ ≤ 2 * ϱ + η := by
      rw [hℓdef, hG, div_le_iff₀ hGpos]
      have h1 := norm_affΥ_le P hγΓ hΓ1 (le_refl (s + 1))
      have h2 := mul_le_mul_of_nonneg_left h1 hϱ0.le
      have e1 : ϱ * (ϱ ^ (s + 1) * (κ' t e + 1) + Γ * ϱ ^ (s + 1) * (2 ^ (s + 1) - 1) / ϱ) =
          ϱ ^ 2 * (κ' t e + 1) * ϱ ^ s + Γ * (ϱ * ϱ ^ s) * (2 * 2 ^ s - 1) := by
        field_simp
        ring
      rw [e1] at h2
      have h3 := mul_le_mul_of_nonneg_right (hbm.trans
        (mul_le_mul_of_nonneg_right hη₂η (by positivity))) hϱs.le
      have h4 : 0 ≤ Γ * (ϱ * ϱ ^ s) := by positivity
      nlinarith
    have hsq : a ^ 2 + (2 * ϱ) ^ 2 + ℓ ^ 2 ≤ (ϱ * w + v * η) ^ 2 := by
      have h1 : a ^ 2 ≤ (ϱ * M + η) ^ 2 := pow_le_pow_left₀ ha0 ha 2
      have h2 : ℓ ^ 2 ≤ (2 * ϱ + η) ^ 2 := pow_le_pow_left₀ hℓ0 hℓ 2
      have hR2 : (ϱ * w + v * η) ^ 2 = ϱ ^ 2 * (M ^ 2 + 8) + 2 * (ϱ * η) * (v * w) + 2 * η ^ 2 := by
        have : (ϱ * w + v * η) ^ 2 = ϱ ^ 2 * w ^ 2 + 2 * (ϱ * η) * (v * w) + v ^ 2 * η ^ 2 := by
          ring
        rw [this, hw, hv]
      have h3 := mul_le_mul_of_nonneg_left hvw (mul_nonneg hϱ0.le hη.le)
      rw [hR2]
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hR0)
  exact affGridOut_of P hτ hτ1 hρd.le hη1 hδξ hδη hβ hfwd hadj hnorm

/-- **Proposition A.2** (`prop:reis-cstep`), second part: for `ϱ = 2` and `τ = 1`, the grid of the proof
has the properties (a) and (b) (with `ξ = δ`), satisfies the first two relations of (A.1), and (A.3)
`eq:standard-bounds`: `‖(S^*)^c J − J q(t)^*‖ ≤ 2/(d+1)`, `‖S^c‖ ≤ 2 max{‖t‖, 2} + 11`, as soon as its
parameters satisfy (A.5). -/
theorem affine_conversion_standard (hb : IsBlock t e) {η δ B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hαβ : ‖α‖ + ‖β‖ ≤ 2) (h : StdPar t e ρ Γ m γ c η δ B) :
    AffGridOut t e α β 2 ρ Γ m γ c 1 η δ (2 / (((d : ℕ) : ℝ) + 1)) (2 * max ‖t‖ 2 + 11) := by
  have P : AffPar t e α β 2 ρ Γ m γ c :=
    ⟨hb, hαβ, one_le_two, h.one_lt_ρ, h.Γ_pos, h.one_le_m, h.γ_pos, h.c_ge⟩
  have hd1 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hb.finrank_pos
  have hκ := κ_nonneg (t := t) (e := e)
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hγ0 := h.γ_pos
  have hΓ0 := h.Γ_pos
  have hρ0 := P.ρ_pos
  have hρd := h.ρ_pow
  have hα0 := norm_nonneg α
  have hβ0 := norm_nonneg β
  have hρ2 : ρ ≤ 2 := by
    have : ρ ^ 1 ≤ ρ ^ d := pow_le_pow_right₀ h.one_lt_ρ.le hb.finrank_pos
    rw [pow_one] at this
    linarith
  have hρd1 : ρ ^ (d + 1) ≤ 4 := by
    rw [pow_succ]
    have := pow_pos hρ0 d
    nlinarith
  have hγΓ : γ * ρ ^ d ≤ Γ := by
    have := h.γΓ
    nlinarith
  have hκγ : 0 ≤ κ t e * γ := mul_nonneg hκ hγ0.le
  -- `δ > 0`
  have hgap : 0 < γ * ρ ^ (c - 1) := mul_pos hγ0 (pow_pos hρ0 _)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h4m : (0 : ℝ) < 4 ^ m := by positivity
  have hδ0 : 0 < δ := by
    have h1 : 0 < 3 * ((m : ℝ) + 1) * 4 ^ (m + 1) * (κ' t e + 1) := by positivity
    have h2 := h1.trans_le h.c_big
    rw [mul_assoc] at h2
    by_contra hneg
    have h3 : δ * (γ * ρ ^ (c - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hgap.le
    linarith
  -- Lemma 2.2
  have hB : lowB t 1 ≤ B := by
    have : lowB t 1 = max 2 (maxPowNorm t d) := by
      rw [lowB, maxPowNorm]; norm_num
    rw [this]; exact h.B_ge
  have hB0 : 0 < lowB t 1 := lt_of_lt_of_le (by norm_num) (le_lowB (t := t) 1)
  have hδη : 2 * (((d : ℕ) : ℝ) + 1) * lowB t 1 ^ 2 * δ ≤ η := by
    have h1 := h.δ_le
    have hB2 : lowB t 1 ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hB0.le hB 2
    have hden : 0 < 2 * (((d : ℕ) : ℝ) + 1) * B ^ 2 := by
      have : 0 < B := hB0.trans_le hB
      positivity
    rw [le_div_iff₀ hden] at h1
    have : 2 * (((d : ℕ) : ℝ) + 1) * lowB t 1 ^ 2 * δ ≤ 2 * (((d : ℕ) : ℝ) + 1) * B ^ 2 * δ := by
      have h2 : 0 ≤ 2 * (((d : ℕ) : ℝ) + 1) * δ := by positivity
      nlinarith
    linarith
  -- the boundary sum
  have hβ : (affGrid t e α β 2 ρ Γ m γ c).β ≤ δ := by
    refine (affGrid_β_le P hγΓ h.Γ_le).trans ?_
    have b1 : κ t e * (γ * ρ ^ d) ≤ δ / 3 := by
      have h1 := h.dκγ
      have h2 : 6 * κ t e * γ ≤ 6 * (d : ℕ) * κ t e * γ := by nlinarith
      nlinarith
    have b2 : γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) / (Γ * (1 - (2 * 2 : ℝ)⁻¹)) ≤ δ / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1) ≤ 10 := by nlinarith
      have h2 : γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) ≤ γ * 10 :=
        mul_le_mul_of_nonneg_left h1 hγ0.le
      have h3 := h.γΓδ
      norm_num
      nlinarith
    have b3 : m * ((2 * 2 : ℝ) ^ m * (κ' t e + 2)) / (γ * ρ ^ (c - 1)) ≤ δ / 3 := by
      rw [div_le_iff₀ hgap]
      have h1 := h.c_big
      have h2 : (4 : ℝ) ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ]; ring
      rw [h2] at h1
      norm_num
      have h3 : (m : ℝ) * (4 ^ m * (κ' t e + 2)) ≤ ((m : ℝ) + 1) * (4 * 4 ^ m) * (κ' t e + 1) := by
        have h5 : (m : ℝ) * 4 ^ m * (κ' t e + 2) ≤ (m : ℝ) * 4 ^ m * (4 * (κ' t e + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h6 : (0 : ℝ) ≤ 4 * 4 ^ m * (κ' t e + 1) := by positivity
        nlinarith
      nlinarith
    linarith
  -- the forward estimate
  have hfwd : κ t e * (Γ + ‖β‖ * (γ * ρ ^ d)) ≤ η := by
    have h1 := h.κΓ
    have h2 := h.κγ
    have h3 : ‖β‖ ≤ 2 := by linarith
    have h4 : ‖β‖ * (γ * ρ ^ d) ≤ 2 * (γ * 2) :=
      mul_le_mul h3 (mul_le_mul_of_nonneg_left hρd hγ0.le) (by positivity) (by norm_num)
    have h5 : κ t e * (‖β‖ * (γ * ρ ^ d)) ≤ κ t e * (2 * (γ * 2)) :=
      mul_le_mul_of_nonneg_left h4 hκ
    nlinarith
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by have := h.one_le_m; omega⟩
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hG : convG Γ (2 * 2) (s + 1) = Γ * (2 ^ s * 2 ^ s) := by
    rw [convG, Nat.add_sub_cancel, ← mul_pow]
  have hGpos : 0 < Γ * (2 ^ s * 2 ^ s) := by positivity
  have hmb : 4 * (((d : ℕ) : ℝ) + 1) * (κ' t e + 1) ≤ Γ * (2 ^ s * 2) := by
    have := h.m_big; rwa [pow_succ] at this
  -- the corner
  have hadj : (2 : ℝ) ^ (s + 1 + 1) * κ' t e / convG Γ (2 * 2) (s + 1) ≤
      2 / (((d : ℕ) : ℝ) + 1) := by
    rw [hG, div_le_div_iff₀ hGpos (by positivity), pow_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_right hmb h2s.le
    have h2 : 0 ≤ 2 ^ s * (((d : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  -- the norm
  have hnorm : ‖(affGrid t e α β 2 ρ Γ (s + 1) γ c).S ^ c‖ ≤ 2 * max ‖t‖ 2 + 11 := by
    refine (norm_affGrid_Sc_le P).trans ?_
    have n1 := norm_affGrid_Sc_J_le P hfwd
    have n2 : ‖α‖ + ‖β‖ * ‖t‖ ≤ 2 * max ‖t‖ 2 := by
      have h1 : ‖t‖ ≤ max ‖t‖ 2 := le_max_left _ _
      have h2 : (2 : ℝ) ≤ max ‖t‖ 2 := le_max_right _ _
      have h3 : ‖β‖ * ‖t‖ ≤ ‖β‖ * max ‖t‖ 2 := mul_le_mul_of_nonneg_left h1 hβ0
      nlinarith
    have n3 : 2 * ‖(affGrid t e α β 2 ρ Γ (s + 1) γ c).Υ (d + 1) (s + 1)‖ /
        convG Γ (2 * 2) (s + 1) ≤ 5 := by
      rw [hG, div_le_iff₀ hGpos]
      have h1 := norm_affΥ_le P hγΓ h.Γ_le (le_refl (s + 1))
      have h2 : (2 : ℝ) ^ (s + 1) * (κ' t e + 1) + Γ * 2 ^ (s + 1) * (2 ^ (s + 1) - 1) / 2 ≤
          5 / 2 * (Γ * (2 ^ s * 2 ^ s)) := by
        rw [pow_succ]
        have h3 := mul_le_mul_of_nonneg_right hmb h2s.le
        have h4 : 8 * (κ' t e + 1) ≤ 4 * (((d : ℕ) : ℝ) + 1) * (κ' t e + 1) := by nlinarith
        have h5 := mul_le_mul_of_nonneg_right h4 h2s.le
        nlinarith [mul_pos hΓ0 h2s]
      linarith
    linarith
  exact affGridOut_of P one_pos le_rfl (by norm_num; exact hρd) hη1 le_rfl hδη hβ hfwd hadj hnorm

end Subset
