import Subset.ConvBoundary
import Subset.ConvSpectral

/-!
# The conversion step for the tapered grid

§4 of `overleaf/subset.tex`: Proposition 4.1 (`prop:conversion`) for the concrete tapered grid
`convGrid t e q ϑ τ Γ m γ c`: "The choice of the parameters" and the assertions (a)–(d).

* `ConvGridOut t e q ϑ τ η ξ Γ m γ c` : the assertions (a)–(d) for the tapered grid;
* `convGridOut_of`: (a)–(d) from (4.3), $`\beta \le \delta` and $`\|S^c - A\| \le \eta`;
* `conversion_grid`: Proposition 4.1 with the paper's quantifiers and choices
  $`\Gamma = \min\{1, \eta/(4\kappa)\}`, $`M K_1/\sqrt{m-1} \le \eta/2`,
  $`\delta = \min\{\xi, \eta/(2(d+1)B^2)\}`, $`\Lambda = 2 m K_1 \Gamma \vartheta^{m-1}/\delta`.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

set_option linter.unusedSectionVars false

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- The constant $`\kappa` of a block is positive (as $`\ell_0(e) = 1`). -/
theorem IsBlock.κ_pos {t : K →L[ℂ] K} {e : K} (hb : IsBlock t e) : 0 < κ t e := by
  have h1 : coord t e 0 e = 1 := by
    have h := hb.coord_pow ⟨0, hb.finrank_pos⟩ ⟨0, hb.finrank_pos⟩
    simpa using h
  have h2 : ‖coord t e 0 e‖ ≤ ‖coord t e 0‖ * ‖e‖ := (coord t e 0).le_opNorm e
  rw [h1, norm_one] at h2
  have h3 : 0 < ‖coord t e 0‖ := by
    by_contra h
    have h4 : ‖coord t e 0‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h4, zero_mul] at h2
    linarith
  exact lt_of_lt_of_le h3 (norm_coord_le_κ 0)

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q
local notation "𝔄" => convA t e q ϑ τ Γ m γ c

variable (t e q ϑ τ Γ m γ c) in
/-- The assertions of Proposition 4.1 (`prop:conversion`) for the tapered grid `convGrid …`, with
`E = (convGrid …).E` (of dimension $`(m + 1) c`), $`J = J_0`, $`S` and $`D` the operators of the
grid. -/
structure ConvGridOut (η ξ : ℝ) : Prop where
  /-- the grid satisfies the conditions of §2.b -/
  valid : (𝔊).Valid
  /-- $`J` is an isometry -/
  isometry : ∀ v : K, ‖(𝔊).J 0 v‖ = ‖v‖
  /-- $`(E, S, J e)` is a block -/
  block : IsBlock (𝔊).S ((𝔊).J 0 e)
  /-- (a) $`D J = J t` -/
  D_J : (𝔊).D ∘L (𝔊).J 0 = (𝔊).J 0 ∘L t
  /-- (a) $`JK` reduces $`D`: $`D^* J = J t^*` -/
  Dadj_J : adjoint (𝔊).D ∘L (𝔊).J 0 = (𝔊).J 0 ∘L adjoint t
  /-- (a) on $`(JK)^\perp`, $`D` is an orthogonal sum of $`m` truncated shifts of weight $`1` and
  length $`d` and of $`m + 1` truncated shifts of weight $`\rho` and length $`c - d` -/
  shifts : IsTruncShifts (𝔊).D (LinearMap.range ((𝔊).J 0 : K →ₗ[ℂ] (𝔊).E)) (ι := Fin m ⊕ Fin (m + 1))
    (Sum.elim (fun _ => d) (fun _ => c - d)) (Sum.elim (fun _ => 1) (fun _ => rho τ d))
  /-- (b) $`\operatorname{rank} (S - D) \le 2m + 1` -/
  rank_le : finrank ℂ (LinearMap.range (((𝔊).S - (𝔊).D : (𝔊).E →L[ℂ] (𝔊).E) : (𝔊).E →ₗ[ℂ] (𝔊).E))
    ≤ 2 * m + 1
  /-- (b) $`\|S - D\|_1 \le \xi` -/
  traceNorm_le : traceNorm ((𝔊).S - (𝔊).D) ≤ ξ
  /-- (b), (2.9) -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ d → ‖aeval (𝔊).S p - aeval (𝔊).D p‖ ≤ η * l1 p
  /-- (b), (2.10) -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.11) -/
  low_inter : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11), adjoints -/
  low_inter_adj : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval (𝔊).S p) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.12) with the single copy head $`JK` -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p - (𝔊).J 0 ∘L aeval t p ∘L adjoint ((𝔊).J 0)‖ ≤ (1 + τ + η) * l1 p
  /-- (c) $`J^* S^c J = q(t)` -/
  compress_pow : adjoint ((𝔊).J 0) ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0 = aeval t q
  /-- (c) $`\|S^c J - J q(t)\| \le \eta` -/
  pow_inter : ‖((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t q‖ ≤ η
  /-- (c) $`\|(S^*)^c J - J q(t)^*\| \le \eta` -/
  pow_inter_adj : ‖(adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t q)‖ ≤ η
  /-- (d) $`\|S^c\| \le \max\{\|q(t)\|, \vartheta\} + \eta` -/
  norm_pow : ‖(𝔊).S ^ c‖ ≤ max ‖aeval t q‖ ϑ + η

/-- The end of the proof of Proposition 4.1: if (4.3) holds, $`\beta \le \delta` with
$`2(d+1)B^2\delta \le \eta`, $`\delta \le \xi`, and $`\|S^c - A\| \le \eta`, then (a)–(d) hold. -/
theorem convGridOut_of (P : ConvPar t e q ϑ τ Γ m γ c) {η ξ δ : ℝ} (hτ1 : τ ≤ 1) (hη1 : η ≤ 1)
    (hδξ : δ ≤ ξ) (hδ : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ ≤ η) (hβ : (𝔊).β ≤ δ)
    (herr : ‖(𝔊).S ^ c - 𝔄‖ ≤ η) : ConvGridOut t e q ϑ τ Γ m γ c η ξ := by
  have hG := P.valid
  have hc := P.lt_c
  have hdc : d ≤ c := by omega
  have h0 : (0 : ℕ) ∈ (𝔊).copies := by rw [convGrid_copies]; exact Finset.mem_singleton_self 0
  have hLow : (𝔊).Low τ δ η :=
    ⟨hG, P.τ_pos, hτ1, (rho_pow P.τ_pos P.d_pos).le, hβ, hδ, hη1⟩
  have hadj : adjoint ((𝔊).J 0) = (𝔊).Ja 0 := (𝔊).adjoint_J 0
  have hJ1 : ‖(𝔊).J 0‖ ≤ 1 := (𝔊).norm_J_le_one 0
  have hη0 : 0 ≤ η := (norm_nonneg _).trans herr
  have hrank := (𝔊).eq_rank hG
  refine
    { valid := hG
      isometry := fun v => (𝔊).norm_J (Nat.succ_pos m) hdc v
      block := ?_
      D_J := (𝔊).D_comp_J hG h0
      Dadj_J := (𝔊).adjoint_D_comp_J hG h0
      shifts := convGrid_shifts P
      rank_le := ?_
      traceNorm_le := (hrank.2.2.trans hβ).trans hδξ
      low_diff := fun p hp => hLow.low_diff p hp
      low_norm := fun p hp => hLow.low_norm p hp
      low_inter := fun p hp => hLow.low_inter p hp h0
      low_inter_adj := fun p hp => hLow.low_inter_adjoint p hp h0
      low_comp := ?_
      compress_pow := ?_
      pow_inter := ?_
      pow_inter_adj := ?_
      norm_pow := ?_ }
  · have h := (𝔊).isBlock_S hG
    rwa [convGrid_h_zero P.d_pos, pow_zero] at h
  · have h : finrank ℂ (LinearMap.range (((𝔊).S - (𝔊).D : (𝔊).E →L[ℂ] (𝔊).E) : (𝔊).E →ₗ[ℂ] (𝔊).E))
        ≤ 2 * (m + 1) - 1 := hrank.1
    omega
  · intro p hp
    have h := hLow.low_comp p hp
    rwa [convGrid_copies, Finset.sum_singleton] at h
  · rw [hadj]
    exact convGrid_compress P
  · have h : ((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t q = ((𝔊).S ^ c - 𝔄) ∘L (𝔊).J 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, convA_J P]
    rw [h]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul herr hJ1 (norm_nonneg _) hη0).trans (by rw [mul_one]))
  · have h : (adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t q) =
        adjoint ((𝔊).S ^ c - 𝔄) ∘L (𝔊).J 0 := by
      have h1 : adjoint ((𝔊).S ^ c) = adjoint (𝔊).S ^ c := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
      rw [map_sub, ContinuousLinearMap.sub_comp, adjoint_convA_comp_J P, h1]
    rw [h]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_mul herr hJ1 (norm_nonneg _) hη0).trans (by rw [mul_one])
  · have h : (𝔊).S ^ c = 𝔄 + ((𝔊).S ^ c - 𝔄) := by rw [add_sub_cancel]
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (norm_convA_le P) herr)

/-- *Proposition 4.1* (`prop:conversion`) and *Remark 4.3* (`rem:theta-one`) for the tapered grid:
for $`\vartheta \ge 1` with $`\vartheta > |q(0)|` there are $`\Gamma \in (0, 1]` and $`m \ge 2`
(depending only on $`(K, t, e)`, $`q`, $`\vartheta`, $`\tau`, $`\eta`) such that for every
$`\xi > 0` there are $`\gamma_0 > 0` and $`\Lambda > 0` such that for all
$`\gamma \in (0, \gamma_0]` and $`c > d + l` with $`\gamma \rho^{c-1} \ge \Lambda` the tapered grid
`convGrid t e q ϑ τ Γ m γ c` has the properties (a)–(d).

The constant $`K_1` of (4.4) comes from a number $`b \in (|q(0)|, \vartheta)` and the bound
$`\|L^k\| \le C_b b^k` of the spectral radius formula ({name}`exists_norm_convLop_pow_le`). -/
theorem conversion_grid_of_le (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) (ϑ τ η : ℝ)
    (hϑ1 : 1 ≤ ϑ) (hq0 : ‖q.eval 0‖ < ϑ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Γ : ℝ, 0 < Γ ∧ Γ ≤ 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ c : ℕ, d + max 1 q.natDegree < c →
          Λ ≤ γ * rho τ d ^ (c - 1) →
          ConvGridOut t e q ϑ τ Γ m γ c η ξ := by
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le zero_lt_one hϑ1
  have hκ := hb.κ_pos
  have hκ' := κ'_nonneg (t := t) (e := e)
  have hM0 := dnorm_nonneg q
  have hl1 := l1_nonneg q
  -- `b ∈ (|q(0)|, ϑ)` and `C_b`
  set b : ℝ := (‖q.eval 0‖ + ϑ) / 2 with hbdef
  have hqb : ‖q.eval 0‖ < b := by rw [hbdef]; linarith
  have hbϑ : b < ϑ := by rw [hbdef]; linarith
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hqb.le
  obtain ⟨Cb, hCb, hL⟩ := exists_norm_convLop_pow_le (d + convL q) d q hqb
  -- Γ
  set Γ : ℝ := min 1 (η / (4 * κ t e)) with hΓdef
  have hΓ : 0 < Γ := lt_min one_pos (by positivity)
  have hΓ1 : Γ ≤ 1 := min_le_left _ _
  have hκΓ : κ t e * Γ ≤ η / 4 := by
    have h1 : Γ ≤ η / (4 * κ t e) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- m
  set K₁ : ℝ := convK₁ t e ϑ Γ Cb b with hK₁def
  have hr0 : 0 < 1 - b / ϑ := by have := (div_lt_one hϑ0).2 hbϑ; linarith
  have hK₁ : 0 < K₁ := by
    rw [hK₁def, convK₁]
    have : 0 < Cb / (1 - b / ϑ) := div_pos (by linarith) hr0
    have : 0 ≤ Cb * ϑ * (κ' t e + 1) / Γ := by
      have : 0 ≤ Cb := by linarith
      positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * dnorm q * K₁ / η) ^ 2)
  set m : ℕ := N + 2 with hmdef
  have hm : 2 ≤ m := Nat.le_add_left 2 N
  have hmR : ((m : ℝ) - 1) = N + 1 := by rw [hmdef]; push_cast; ring
  have hsqrt : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.2 (by rw [hmR]; positivity)
  have hmK : dnorm q * K₁ / Real.sqrt ((m : ℝ) - 1) ≤ η / 2 := by
    have h1 : 2 * dnorm q * K₁ / η ≤ Real.sqrt ((m : ℝ) - 1) :=
      Real.le_sqrt_of_sq_le (by rw [hmR]; linarith)
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ hsqrt]
    linarith
  refine ⟨Γ, hΓ, hΓ1, m, hm, fun ξ hξ => ?_⟩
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
  -- γ₀
  have hρ : 0 < rho τ d := lt_trans zero_lt_one (one_lt_rho hτ hb.finrank_pos)
  have hmpos : (0 : ℝ) < m := by rw [hmdef]; positivity
  set c1 : ℝ := rho τ d ^ (d + convL q) with hc1def
  set c2 : ℝ := κ t e * rho τ d ^ (d + convL q) * l1 q with hc2def
  set c3 : ℝ := κ t e * rho τ d ^ d + m * (rho τ d ^ (d + convL q) * (1 + l1 q)) / Γ with hc3def
  have hc1 : 0 < c1 := pow_pos hρ _
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  set γ₀ : ℝ := min (Γ / c1) (min (η / 4 / (c2 + 1)) (δ / 2 / c3)) with hγ₀def
  have hγ₀ : 0 < γ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Λ
  set Λ : ℝ := 2 * m * K₁ * (Γ * ϑ ^ (m - 1)) / δ with hΛdef
  have hΛ : 0 < Λ := by positivity
  refine ⟨γ₀, hγ₀, Λ, hΛ, fun γ hγ hγγ₀ c hc hcΛ => ?_⟩
  have P : ConvPar t e q ϑ τ Γ m γ c := ⟨hb, hϑ1, hτ, hΓ, hm, hγ, hc⟩
  have g1 : γ * c1 ≤ Γ := by
    have h1 : γ ≤ Γ / c1 := hγγ₀.trans (min_le_left _ _)
    rwa [le_div_iff₀ hc1] at h1
  have g2 : γ * c2 ≤ η / 4 := by
    have h1 : γ ≤ η / 4 / (c2 + 1) := hγγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  have g3 : γ * c3 ≤ δ / 2 := by
    have h1 : γ ≤ δ / 2 / c3 := hγγ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hc3] at h1
  have hgap : 0 < γ * rho τ d ^ (c - 1) := mul_pos hγ (pow_pos hρ _)
  have g4 : m * K₁ * (Γ * ϑ ^ (m - 1)) / (γ * rho τ d ^ (c - 1)) ≤ δ / 2 := by
    rw [hΛdef, div_le_iff₀ hδ] at hcΛ
    rw [div_le_iff₀ hgap]
    linarith
  have h43 : γ * rho τ d ^ (d + convL q) ≤ Γ := g1
  have hK : RowBound t e q ϑ τ Γ m γ c K₁ :=
    rowBound_convK₁ P h43 hΓ1 (by linarith) hb0 hbϑ hL
  have hβ : (convGrid t e q ϑ τ Γ m γ c).β ≤ δ := by
    refine (convGrid_β_le P hK).trans ?_
    have e1 : κ t e * (γ * rho τ d ^ d) + m * (γ * rho τ d ^ (d + convL q) * (1 + l1 q)) / Γ =
        γ * c3 := by
      rw [hc3def]
      ring
    rw [e1]
    linarith
  have herr : ‖(convGrid t e q ϑ τ Γ m γ c).S ^ c - convA t e q ϑ τ Γ m γ c‖ ≤ η := by
    refine (norm_Sc_sub_convA_le P hK).trans ?_
    have e1 : κ t e * (Γ + γ * rho τ d ^ (d + convL q) * l1 q) = κ t e * Γ + γ * c2 := by
      rw [hc2def]
      ring
    rw [e1]
    linarith
  exact convGridOut_of P hτ1 hη1 hδξ hδη hβ herr

/-- *Proposition 4.1* (`prop:conversion`) for the tapered grid, under the hypothesis
$`\vartheta > \max\{1, \|q\|_{\mathbb D}\}` of the earlier version: a special case of
{name}`conversion_grid_of_le`, as $`|q(0)| \le \|q\|_{\mathbb D}`. -/
theorem conversion_grid (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) (ϑ τ η : ℝ)
    (hϑ : max 1 (dnorm q) < ϑ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ Γ : ℝ, 0 < Γ ∧ Γ ≤ 1 ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ ξ : ℝ, 0 < ξ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ c : ℕ, d + max 1 q.natDegree < c →
          Λ ≤ γ * rho τ d ^ (c - 1) →
          ConvGridOut t e q ϑ τ Γ m γ c η ξ :=
  conversion_grid_of_le t e hb q ϑ τ η (le_max_left _ _ |>.trans hϑ.le)
    ((norm_eval_le_dnorm q (by simp)).trans_lt (lt_of_le_of_lt (le_max_right _ _) hϑ))
    hτ hτ1 hη hη1

end Subset
