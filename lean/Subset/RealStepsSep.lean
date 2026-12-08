/-
§9 of `subset.tex` (`sec:real`): the separation step preserves realness.

* `Construction.real_pack`         : a step whose new level is real for a conjugation `cj` carried to
  `stdConj` by a unitary `U`, transported along `U` (`XLink.transport`), is a real step;
* `Construction.exists_next_sepR`  : `exists_next_sep'` (`Subset/TowerFree.lean`) from a real level, with
  a real next level and a real `V` (the proof of `exists_next_sep'`, with the grid made explicit).
-/

import Subset.RealLink
import Subset.RealGrid

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The realness conclusion of a step `a → b` with isometry `V` (unfolded `Level.IsReal b` and the
compatibility of `V` with the conjugations). -/
def RealConcl {n : ℕ} (a : Level n) (b : Level (n + 1)) (V : a.K →ₗᵢ[ℂ] b.K) : Prop :=
  ((∀ v, b.t (stdConj b.K v) = stdConj b.K (b.t v)) ∧ stdConj b.K b.e = b.e) ∧
    ∀ v, V (stdConj a.K v) = stdConj b.K (V v)

/-- A step to a level real for a conjugation `cj`, carried to `stdConj` by a unitary `U`: the step
transported along `U` is real. -/
theorem real_pack {F : Free} {n : ℕ} {xa : XLevel n} {b : Level (n + 1)} {rk : ℕ} {P : Prop}
    (X : XLink τ tgt ϑ F n xa (xa.next F b rk)) (cj : b.K → b.K) (U : b.K ≃ₗᵢ[ℂ] b.K)
    (hU : ∀ x, stdConj b.K (U x) = U (cj x))
    (hS : ∀ x, b.t (cj x) = cj (b.t x)) (he : cj b.e = b.e)
    (hV : ∀ v, X.L.V (stdConj xa.lev.K v) = cj (X.L.V v))
    (hP : P → RetStep n (τ n) xa.lev.t xa.lev.e b.t X.L.V X.L.c) :
    Nonempty (Σ b' : XLevel (n + 1), {X' : XLink τ tgt ϑ F n xa b' //
      (P → RetStep n (τ n) xa.lev.t xa.lev.e b'.lev.t X'.L.V X'.L.c) ∧
      RealConcl xa.lev b'.lev X'.L.V}) := by
  obtain ⟨X', hV', -, -, -, hR⟩ := X.transport U
  have hUs : ∀ x, U.symm (stdConj b.K x) = cj (U.symm x) := fun x => by
    have := hU (U.symm x)
    rw [U.apply_symm_apply] at this
    rw [this, U.symm_apply_apply]
  refine ⟨⟨_, X', fun h => hR _ (hP h), ⟨fun (v : b.K) => ?_, ?_⟩, fun v => ?_⟩⟩
  · change U (b.t (U.symm (stdConj b.K v))) = stdConj b.K (U (b.t (U.symm v)))
    rw [hUs, hS, hU]
  · change stdConj b.K (U b.e) = U b.e
    rw [hU, he]
  · rw [hV', hV', hV]
    exact (hU _).symm

/-- The separation step from a real level (the proof of `exists_next_sep'`, with the grid of
`exists_sepOut` made explicit): the next level is real and `V` commutes with the conjugations. -/
theorem exists_next_sepR (F : Free) {n : ℕ} (xa : XLevel n) (hn : n % 3 ≠ 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (hrt : ∀ v, xa.lev.t (stdConj xa.lev.K v) = stdConj xa.lev.K (xa.lev.t v))
    (hre : stdConj xa.lev.K xa.lev.e = xa.lev.e) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n xa b //
      (IsRet n → RetStep n (τ n) xa.lev.t xa.lev.e b.lev.t X.L.V X.L.c) ∧
      RealConcl xa.lev b.lev X.L.V}) := by
  classical
  set a := xa.lev with ha
  have hθ := a.θ_pos
  have hμ := a.μbar_pos
  set d := finrank ℂ a.K with hd
  set B₀ := max 2 (maxPowNorm a.t d) with hB₀
  have hB2 : 2 ≤ B₀ := le_max_left _ _
  set δ := (1 / 2 : ℝ) ^ (n + 3) * a.μbar with hδ
  set δ' := (1 / 2 : ℝ) ^ (n + 4) * a.μbar with hδ'
  have hδ0 : 0 < δ := by positivity
  have hδ'0 : 0 < δ' := by positivity
  set C₁ := 4 * a.θ * ((B₀ + 1) * (3 * B₀ + 2)) with hC₁
  set C₂ := 4 * a.θ * ((B₀ + 1) * B₀ / 2 + B₀) with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  set lam := max 2 (max (2 * C₁ / δ) (12 * a.θ / δ')) with hlam
  have hlam2 : 2 ≤ lam := le_max_left _ _
  have hlam0 : 0 < lam := by linarith
  have hl1 : C₁ / lam ≤ δ / 2 := by
    have : 2 * C₁ / δ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδ0] at this
    rw [div_le_iff₀ hlam0]
    linarith
  have hl2 : 12 * a.θ / lam ≤ δ' := by
    have : 12 * a.θ / δ' ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδ'0] at this
    rw [div_le_iff₀ hlam0]
    linarith
  set η := min (min ((1 / 2 : ℝ) ^ (n + 1)) (δ / (2 * C₂))) (min (F.ηb n) (xa.ηacc n)) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (F.ηb_pos n) (xa.ηacc_pos n))
  have hηle : η ≤ (1 / 2) ^ (n + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hηC : η * C₂ ≤ δ / 2 := by
    have : η ≤ δ / (2 * C₂) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set rk := 4 * d - 1 with hrk
  set ξ := min (F.ξb n (xa.A + rk)) (xa.ξacc n) with hξ
  have hξ0 : 0 < ξ := lt_min (F.ξb_pos _ _) (xa.ξacc_pos n)
  obtain ⟨u, P, h, hP, h1, h2, h3⟩ :=
    exists_sepParams a.t a.e a.block (τ n) η lam ξ hτ0 hτ1 hη0 hlam2 hξ0
  let O := h.sepOut hη0 hη1 hP h1 h2 h3
  set ν := 4 * a.θ * ((B₀ + 1) * ((3 * B₀ + 2) / lam + η * B₀ / 2) + η * B₀) with hν
  have hνeq : ν = C₁ / lam + η * C₂ := by
    rw [hν, hC₁, hC₂]; field_simp; ring
  have hν0 : 0 < ν := by positivity
  have hνle : ν ≤ δ := by rw [hνeq]; linarith
  set θ' := 2 * a.θ / lam with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'le : θ' ≤ a.θ := by
    rw [hθ', div_le_iff₀ hlam0]; nlinarith
  obtain ⟨μ, hμ0, hreach⟩ := O.reach θ' hθ'0
  have hPpos : 0 < O.P := lt_of_lt_of_le (by omega) O.P_ge
  let b : Level (n + 1) :=
    { K := O.E, t := O.S, e := O.Jm a.e, θ := θ'
      μbar := if n % 3 = 0 then min a.μbar μ else a.μbar
      block := O.block
      θ_pos := hθ'0
      θ_le := hθ'le.trans a.θ_le
      μbar_pos := by
        split_ifs
        exacts [lt_min hμ hμ0, hμ]
      θ_small := by
        intro h
        have h0 : ¬ n % 3 = 0 := by omega
        rw [if_neg h0]
        have : 6 * θ' = 12 * a.θ / lam := by rw [hθ']; ring
        rw [this]
        exact hl2 }
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk ∧ ∀ v, L.V v = O.V v by
    obtain ⟨L, hL, hLV⟩ := h
    have hJ : ∀ (r : ℕ) (v : a.K), (sepGrid a.t a.e (τ n) lam u P).J r (stdConj a.K v) =
        conjE ((sepGrid a.t a.e (τ n) lam u P).J r v) := fun r v => sepGrid_J_conj r v
    exact real_pack (b := b) (rk := rk) ⟨L, rk, rfl, rfl, rfl, hL⟩ conjE
      (stdU (Fin (sepGrid a.t a.e (τ n) lam u P).rstar × Fin (sepGrid a.t a.e (τ n) lam u P).c))
      (fun x => stdConj_stdU _ x) (fun x => sepGrid_S_conj hrt hre x)
      (by
        change conjE ((sepGrid a.t a.e (τ n) lam u P).J 0 a.e) =
          (sepGrid a.t a.e (τ n) lam u P).J 0 a.e
        rw [← hJ, hre])
      (fun v => by
        refine (hLV _).trans (Eq.trans ?_ (congrArg conjE (hLV v).symm))
        change ((Real.sqrt 2 : ℂ)⁻¹) • ((sepGrid a.t a.e (τ n) lam u P).J d (stdConj a.K v) +
            (sepGrid a.t a.e (τ n) lam u P).J 0 (stdConj a.K v)) =
          conjE (((Real.sqrt 2 : ℂ)⁻¹) • ((sepGrid a.t a.e (τ n) lam u P).J d v +
            (sepGrid a.t a.e (τ n) lam u P).J 0 v))
        rw [hJ, hJ, isConj_conjE.map_smul, isConj_conjE.map_add, conj_inv_ofReal])
      (fun h' => absurd h'.conv hn)
  refine ⟨
        { V := O.V, D := O.D, Wp := O.Wp, Wm := O.Wm, η := η, ν := ν, μ := μ, c := 0
          η_pos := hη0
          η_le := hηle
          ν_pos := hν0
          μ_pos := hμ0
          ν_le := hνle
          μbar_le := ?_
          μbar_le_μ := ?_
          D_V := O.D_V
          Dadj_V := O.Dadj_V
          shifts_sep := fun _ => ⟨O.Vt, O.inner_V_Vt, O.D_Vt, O.Dadj_Vt, O.ι, O.len, O.w,
            O.w_eq, by have h := O.shifts; rw [← O.range_V_sup_range_Vt] at h; exact h⟩
          shifts_conv := fun h => absurd h hn
          low_diff := O.low_diff
          Wp_V := O.Wp_V
          Wm_V := O.Wm_V
          pyth := O.pyth
          split := ?_
          reach := fun _ v w hv hw hmv hpw => hreach v w hv hw hmv hpw
          c_lt := fun h => absurd h hn
          conv := fun h => absurd h hn
          conv_adj := fun h => absurd h hn
          conv_norm := fun h => absurd h hn
          two_mul := ?_ },
    { rank_le := O.rank_le
      rk_sep := fun _ => rfl
      η_le := (min_le_right _ _).trans (min_le_left _ _)
      η_le_acc := (min_le_right _ _).trans (min_le_right _ _)
      trace := O.traceNorm_le.trans (min_le_left _ _)
      trace_acc := O.traceNorm_le.trans (min_le_right _ _)
      c_dvd := fun h => absurd h hn
      c_ge := fun h => absurd h hn
      gap := fun h => absurd h hn
      sepF := fun _ k hk hkd => O.gapShift_F k hk hkd }, fun _ => rfl⟩
  · change (if n % 3 = 0 then min a.μbar μ else a.μbar) ≤ a.μbar
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  · intro h
    change (if n % 3 = 0 then min a.μbar μ else a.μbar) ≤ μ
    rw [if_pos h]
    exact min_le_right _ _
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb⟩ := O.split a.θ hθ pp hpp pm hpm
    refine ⟨g, hg, ?_⟩
    rw [O.half_sum_eq, ← sub_sub]
    exact hgb
  · change 2 * finrank ℂ a.K ≤ finrank ℂ O.E
    rw [O.finrank_E]
    exact Nat.le_mul_of_pos_right _ hPpos

end Construction

end Subset
