/-
§8.e of `subset.tex` (`sec:parameter-order`): one tower for all the statements.

The recursion of `Subset/Standard.lean` (free choices `Construction.Free`: bounds for `η_{n+1}` and for
`‖T_{n+1} − D_n‖₁`, divisor and lower bound for `c_n`, rank bounds) is run once more, with one change:
at the return levels `n ≡ 5, 8 mod 9` the conversion step is made with the concrete tapered grid
(`conversion_grid`), with the gap scale `γ` and the row length `c_n = n k_n` of §8.a, and the bounds
(4.10) of Lemma 4.3 (`window_bounds`) for that grid are recorded.

* `RetData`, `RetStep`            : the properties of §8.a for one step;
* `Construction.exists_next_ret`  : the return step (choice of `k_n`).
The tower is assembled in `Subset/ReturnsTower.lean`.
-/

import Subset.Standard
import Subset.Returns

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- The properties of §8.a (`sec:returns`) for one conversion step `(K, t, e) → (E, S, V e)` at the
level `n`, with `τ = τ_n`, `d = dim K`, `ρ = (1 + τ)^{1/d}` and row length `c`, for an integer `k`, a
number `m` and a gap scale `γ`: `k > d` is divisible by `n!`, `c = n k`, `γ` is `ρ^{-(n-1/2)k}` at a
forward and `ρ^{-k/2}` at an adjoint return level, and (8.1) and the bounds (4.10) hold. -/
def RetData {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (τ : ℝ) (t : K →L[ℂ] K) (e : K) (S : E →L[ℂ] E) (V : K →ₗᵢ[ℂ] E) (c : ℕ)
    (k m : ℕ) (γ : ℝ) : Prop :=
    finrank ℂ K < k ∧ n.factorial ∣ k ∧ c = n * k ∧
    (IsFwd n → γ = rho τ (finrank ℂ K) ^ (-((n : ℝ) - 1 / 2) * (k : ℝ))) ∧
    (IsAdj n → γ = rho τ (finrank ℂ K) ^ (-(k : ℝ) / 2)) ∧
    max ((1 + τ) * κ t e) (m * κ' t e) * rho τ (finrank ℂ K) ^ (-(k : ℝ) / 2) ≤ (1 / 2) ^ n ∧
    (n : ℝ) ≤ min (windowA t e) (windowA' t e / (1 + τ)) * rho τ (finrank ℂ K) ^ ((k : ℝ) / 2) ∧
    ∀ j, finrank ℂ K ≤ j → j ≤ c - finrank ℂ K → ∀ v : K,
      ‖(S ^ j) (V v)‖ ≤ (1 + τ) * κ t e * (γ * rho τ (finrank ℂ K) ^ j) * ‖v‖ ∧
      windowA t e * (γ * rho τ (finrank ℂ K) ^ j) * ‖v‖ ≤ ‖(S ^ j) (V v)‖ ∧
      ‖(adjoint S ^ j) (V v)‖ ≤ m * κ' t e * ‖v‖ / (γ * rho τ (finrank ℂ K) ^ (c - j)) ∧
      windowA' t e * ‖v‖ / (γ * rho τ (finrank ℂ K) ^ (c - j + finrank ℂ K)) ≤
        ‖(adjoint S ^ j) (V v)‖

/-- `RetData` for some `k`, `m`, `γ`. -/
def RetStep {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (τ : ℝ) (t : K →L[ℂ] K) (e : K) (S : E →L[ℂ] E) (V : K →ₗᵢ[ℂ] E) (c : ℕ) : Prop :=
  ∃ (k m : ℕ) (γ : ℝ), RetData n τ t e S V c k m γ

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- A return step (§8.a): the conversion step with target `1` made with the tapered grid, the gap scale
`γ = ρ^{-(n-1/2)k}` resp. `ρ^{-k/2}` and the row length `c = n k`, where `k` is a large multiple of
`n! · cdiv n`; with all the free choices of `exists_next_conv'`. -/
theorem exists_next_ret (F : Free) {n : ℕ} (xa : XLevel n) (hn : IsRet n) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (htgt : tgt n (finrank ℂ xa.lev.K) = 1)
    (hϑ : 1 < ϑ n (finrank ℂ xa.lev.K)) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n xa b //
      IsRet n → RetStep n (τ n) xa.lev.t xa.lev.e b.lev.t X.L.V X.L.c}) := by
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
  obtain ⟨O, hRO⟩ : ∃ O : ConvOut a.t a.e (1 : ℂ[X]) (ϑ n d) (τ n) η ξ m c,
      RetStep n (τ n) a.t a.e O.S O.J c := ⟨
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
      norm_pow := G.norm_pow }, hR⟩
  let b : Level (n + 1) :=
    { K := O.E, t := O.S, e := O.J a.e, θ := a.θ, μbar := a.μbar
      block := O.block
      θ_pos := hθ
      θ_le := a.θ_le
      μbar_pos := a.μbar_pos
      θ_small := fun h' => by omega }
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk ∧
      RetStep n (τ n) a.t a.e b.t L.V L.c by
    obtain ⟨L, hL, hR⟩ := h
    exact ⟨⟨xa.next F b rk, ⟨⟨L, rk, rfl, rfl, rfl, hL⟩, fun _ => hR⟩⟩⟩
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
      sepF := fun h' => absurd hn3 h' }, ?_⟩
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
