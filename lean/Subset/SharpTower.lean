import Subset.Separation
import Subset.Conversion
import Subset.SepLemmas
import Subset.TowerLemmas
import VersoBlueprint

/-!
# The towers of the construction

The towers of `overleaf/subset.tex`, §5.b (`sec:schedule`), and Lemma 5.2 (`lem:steps`).

A tower of the paper is a `Tower` (the record of (T1)–(T6), `Subset/Tower.lean`) whose conversion
steps are sharp conversions (Proposition 4.2): `SharpTower` records that the adjoint tolerance in
(T6) is $`\eta_{n+1}`, that $`\|T_{n+1}^{c_n}\| \le \max\{1, \|q_n(T_n)\|\} + \eta_{n+1}`, and the
last sentence of (T1). The construction (`SharpConstruction`) follows §5.b: separation steps by
Proposition 3.1 with $`\lambda_n` and then $`\eta_{n+1}` chosen for the budget (5.1), the row length
$`P = P_0` if $`n \equiv 0` and $`2 d_n P > \deg q_{n+1}` if $`n \equiv 1 \pmod 3`; conversion steps
by Proposition 4.2.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- A _tower_ is the sequence of blocks $`(K_n, T_n, e_n)` with
$`(K_0, T_0, e_0) = (\mathbb C, 0, 1)` built by the separation steps ($`n \equiv 0, 1 \pmod 3`,
Proposition 3.1) and the conversion steps ($`n \equiv 2 \pmod 3`, Proposition 4.2 with the target
$`q_n`) of §5.b, together with the accompanying data: the isometries $`V_n : K_n \to K_{n+1}`, the
comparison operators $`D_{n+1}`, the maps $`W_n^\pm : K_{n+1} \to K_n`, the numbers $`\tau_n`,
$`\eta_{n+1}`, $`\theta_n`, $`\nu_{n+1}`, $`\mu_{n+1}` and the row lengths $`c_n`. In Lean a tower
is recorded by the properties (T1)–(T6) of Lemma 5.2 which the construction provides. -/
@[blueprint "def:sharp-tower"]
structure SharpTower extends Tower where
  /-- (T6): the adjoint estimate holds with $`\eta_{n+1}` -/
  η'_eq : ∀ n, n % 3 = 2 → η' (n + 1) = η (n + 1)
  /-- (T6): $`\|T_{n+1}^{c_n}\| \le \max\{1, \|q_n(T_n)\|\} + \eta_{n+1}` -/
  Pi_eq : ∀ n, n % 3 = 2 → Pi (n + 1) = max 1 ‖aeval (T n) (q n)‖ + η (n + 1)
  /-- $`d_n < c_n` at a conversion level -/
  d_lt_c : ∀ n, n % 3 = 2 → finrank ℂ (K n) < c n
  /-- (T1) at a conversion step: the summands include $`m \ge 2` truncated shifts of weight $`1` and
  length $`d_n` -/
  unit_shifts : ∀ n, n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ (K n))) ∧
    IsTruncShifts (D n) (LinearMap.range (V n).toLinearMap) len w ∧
    ∃ i j, i ≠ j ∧ w i = 1 ∧ len i = finrank ℂ (K n) ∧ w j = 1 ∧ len j = finrank ℂ (K n)

namespace SharpConstruction

variable (q : ℕ → ℂ[X])

/-- Level $`n` of the recursion: the block $`(K_n, T_n, e_n)`, $`\theta_n \in (0, 1]` and the
running minimum $`\bar{\mu}_n > 0`, with the second condition of the budget (5.1) and
$`\deg q_n < d_n` before a conversion step. -/
structure Level (n : ℕ) where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  t : K →L[ℂ] K
  e : K
  θ : ℝ
  μbar : ℝ
  block : IsBlock t e
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  μbar_pos : 0 < μbar
  θ_small : n % 3 = 2 → 6 * θ ≤ (1 / 2) ^ (n + 3) * μbar
  deg_lt : n % 3 = 2 → (q n).natDegree < finrank ℂ K

attribute [instance] Level.nacg Level.ips Level.fd

/-- Level $`0`: $`(K_0, T_0, e_0) = (\mathbb C, 0, 1)`, $`\theta_0 = 1`, $`\bar{\mu}_0 = 1`. -/
def baseLevel : Level q 0 where
  K := ℂ
  t := 0
  e := 1
  θ := 1
  μbar := 1
  block :=
    { finrank_pos := by rw [finrank_self]; exact one_pos
      nilpotent := ⟨1, pow_one _⟩
      cyclic := fun v => ⟨C v, by
        rw [aeval_C, Algebra.algebraMap_eq_smul_one]
        simp⟩ }
  θ_pos := one_pos
  θ_le := le_rfl
  μbar_pos := one_pos
  θ_small := fun h => by omega
  deg_lt := fun h => by omega

variable (τ ηb : ℕ → ℝ)

/-- The data of the step from level $`n` to level $`n + 1`, with (T1)–(T6) for this step, the first
condition of the budget (5.1), and `η_{n+1} ≤ min{2^{-n-1}, ηb n}`. -/
structure Link (n : ℕ) (a : Level q n) (b : Level q (n + 1)) where
  V : a.K →ₗᵢ[ℂ] b.K
  D : b.K →L[ℂ] b.K
  Wp : b.K →L[ℂ] a.K
  Wm : b.K →L[ℂ] a.K
  η : ℝ
  ν : ℝ
  μ : ℝ
  c : ℕ
  η_pos : 0 < η
  η_le : η ≤ (1 / 2) ^ (n + 1)
  η_le_b : η ≤ ηb n
  ν_pos : 0 < ν
  μ_pos : 0 < μ
  ν_le : ν ≤ (1 / 2) ^ (n + 3) * a.μbar
  μbar_le : b.μbar ≤ a.μbar
  μbar_le_μ : n % 3 = 0 → b.μbar ≤ μ
  D_V : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L a.t
  Dadj_V : adjoint D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L adjoint a.t
  shifts_sep : n % 3 ≠ 2 → ∃ Vt : a.K →ₗᵢ[ℂ] b.K,
    (∀ v w : a.K, ⟪V v, Vt w⟫_ℂ = 0) ∧
    D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L a.t ∧
    adjoint D ∘L Vt.toContinuousLinearMap = Vt.toContinuousLinearMap ∘L adjoint a.t ∧
    ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
      (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ a.K)) ∧
      IsTruncShifts D (LinearMap.range V.toLinearMap ⊔ LinearMap.range Vt.toLinearMap) len w
  shifts_conv : n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ a.K)) ∧
    IsTruncShifts D (LinearMap.range V.toLinearMap) len w
  unit_shifts : n % 3 = 2 → ∃ (ι : Type) (len : ι → ℕ) (w : ι → ℝ),
    (∀ i, w i = 1 ∨ w i = rho (τ n) (finrank ℂ a.K)) ∧
    IsTruncShifts D (LinearMap.range V.toLinearMap) len w ∧
    ∃ i j, i ≠ j ∧ w i = 1 ∧ len i = finrank ℂ a.K ∧ w j = 1 ∧ len j = finrank ℂ a.K
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ a.K → ‖aeval b.t p - aeval D p‖ ≤ η * l1 p
  Wp_V : Wp ∘L V.toContinuousLinearMap = ContinuousLinearMap.id ℂ a.K
  Wm_V : Wm ∘L V.toContinuousLinearMap = ContinuousLinearMap.id ℂ a.K
  pyth : ∀ v : b.K, 1 / 2 * (‖Wp v‖ ^ 2 + ‖Wm v‖ ^ 2) ≤ ‖v‖ ^ 2
  split : ∀ pp ∈ Tests a.t a.θ, ∀ pm ∈ Tests a.t a.θ, ∃ g ∈ Tests b.t b.θ,
    ‖aeval b.t g - (1 / 2 : ℂ) • (adjoint Wp ∘L aeval a.t pp ∘L Wp
        + adjoint Wm ∘L aeval a.t pm ∘L Wm)‖ ≤ ν
  reach : n % 3 = 0 → ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ g ∈ Tests b.t b.θ, μ ≤ (⟪w, aeval b.t g v⟫_ℂ).re
  c_lt : n % 3 = 2 → c < finrank ℂ b.K
  d_lt_c : n % 3 = 2 → finrank ℂ a.K < c
  conv : n % 3 = 2 →
    ‖(b.t ^ c) ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L aeval a.t (q n)‖ ≤ η
  conv_adj : n % 3 = 2 →
    ‖(adjoint b.t ^ c) ∘L V.toContinuousLinearMap
      - V.toContinuousLinearMap ∘L adjoint (aeval a.t (q n))‖ ≤ η
  conv_norm : n % 3 = 2 → ‖b.t ^ c‖ ≤ max 1 ‖aeval a.t (q n)‖ + η
  two_mul : 2 * finrank ℂ a.K ≤ finrank ℂ b.K

variable {q τ ηb}

/-- A separation step ($`n \equiv 0, 1 \bmod 3`): Proposition 3.1 with $`\lambda_n` and then
$`\eta_{n+1}` chosen so that the budget (5.1) holds (item (i)), the row length $`P` of item (ii),
and the reach constant $`\mu_{n+1}` of item (iii). -/
theorem exists_next_sep {n : ℕ} (a : Level q n) (hn : n % 3 ≠ 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (hηb : 0 < ηb n) : Nonempty (Σ b : Level q (n + 1), Link q τ ηb n a b) := by
  classical
  have hθ := a.θ_pos
  have hμ := a.μbar_pos
  set d := finrank ℂ a.K with hd
  -- (i) `B_n`, the dilation `λ_n` and the tolerance `η_{n+1}`
  set B := lowB a.t (τ n) with hB
  have hB1 : 1 ≤ B := by have := le_lowB (t := a.t) (τ n); linarith
  set δ := (1 / 2 : ℝ) ^ (n + 3) * a.μbar with hδ
  set δ' := (1 / 2 : ℝ) ^ (n + 4) * a.μbar with hδ'
  have hδ0 : 0 < δ := by positivity
  have hδ'0 : 0 < δ' := by positivity
  set C₁ := 4 * a.θ * ((B + 1) * (3 * B + 2)) with hC₁
  set C₂ := 4 * a.θ * ((B + 1) * B / 2 + B) with hC₂
  have hC₁0 : 0 < C₁ := mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  have hC₂0 : 0 < C₂ :=
    mul_pos (by positivity) (add_pos (div_pos (mul_pos (by linarith) (by linarith)) two_pos)
      (by linarith))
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
  set η := min (min ((1 / 2 : ℝ) ^ (n + 1)) (ηb n)) (δ / (2 * C₂)) with hη
  have hη0 : 0 < η := lt_min (lt_min (by positivity) hηb) (by positivity)
  have hηle : η ≤ (1 / 2) ^ (n + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hηb' : η ≤ ηb n := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hηC : η * C₂ ≤ δ / 2 := by
    have : η ≤ δ / (2 * C₂) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set ν := 4 * a.θ * ((B + 1) * Sep.ω B η lam + η * B) with hν
  have hνeq : ν = C₁ / lam + η * C₂ := by
    rw [hν, Sep.ω, hC₁, hC₂]; field_simp; ring
  have hν0 : 0 < ν := by
    rw [hνeq]; exact add_pos (div_pos hC₁0 hlam0) (mul_pos hη0 hC₂0)
  have hνle : ν ≤ δ := by rw [hνeq]; linarith
  set θ' := 2 * a.θ / lam with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'le : θ' ≤ a.θ := by
    rw [hθ', div_le_iff₀ hlam0]; nlinarith
  -- (ii) the row length `P`
  obtain ⟨P₀, -, hP⟩ := exists_sepOut_isSeparation a.t a.e a.block hτ0 hτ1 hη0 hη1 hlam2
  set P := if n % 3 = 0 then P₀ else max P₀ ((q (n + 1)).natDegree + 1) with hPdef
  have hPP : P₀ ≤ P := by
    rw [hPdef]; split_ifs
    exacts [le_rfl, le_max_left _ _]
  obtain ⟨O, hOP, hS⟩ := hP P hPP
  -- (iii) the reach constant `μ_{n+1}`
  obtain ⟨μ, hμ0, hreach⟩ := hS.reach θ' hθ'0
  have hPpos : 0 < O.P := lt_of_lt_of_le (by omega) O.P_ge
  refine ⟨⟨{ K := O.E, t := O.S, e := O.Jm a.e, θ := θ'
             μbar := if n % 3 = 0 then min a.μbar μ else a.μbar
             block := hS.block
             θ_pos := hθ'0
             θ_le := hθ'le.trans a.θ_le
             μbar_pos := ?_
             θ_small := ?_
             deg_lt := ?_ },
           { V := O.V, D := O.D, Wp := O.Wp, Wm := O.Wm, η := η, ν := ν, μ := μ, c := 0
             η_pos := hη0
             η_le := hηle
             η_le_b := hηb'
             ν_pos := hν0
             μ_pos := hμ0
             ν_le := hνle
             μbar_le := ?_
             μbar_le_μ := ?_
             D_V := O.D_V
             Dadj_V := O.Dadj_V
             shifts_sep := fun _ => ⟨O.Vt, O.inner_V_Vt, O.D_Vt, O.Dadj_Vt, O.ι, O.len, O.w, O.w_eq,
               by rw [O.range_V_sup_range_Vt]; exact O.shifts⟩
             shifts_conv := fun h => absurd h hn
             unit_shifts := fun h => absurd h hn
             low_diff := hS.low_diff
             Wp_V := O.Wp_V
             Wm_V := O.Wm_V
             pyth := O.pyth
             split := ?_
             reach := fun _ v w hv hw hmv hpw => hreach v w hv hw (by
                 change 1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint O.Jm.toContinuousLinearMap v‖ at hmv
                 exact hmv) (by
                 change 1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint O.Jp.toContinuousLinearMap w‖ at hpw
                 exact hpw)
             c_lt := fun h => absurd h hn
             d_lt_c := fun h => absurd h hn
             conv := fun h => absurd h hn
             conv_adj := fun h => absurd h hn
             conv_norm := fun h => absurd h hn
             two_mul := ?_ }⟩⟩
  · split_ifs
    exacts [lt_min hμ hμ0, hμ]
  · intro h
    have h0 : ¬ n % 3 = 0 := by omega
    simp only [h0, ↓reduceIte]
    have : 6 * θ' = 12 * a.θ / lam := by rw [hθ']; ring
    rw [this]
    exact hl2
  · intro h
    have h0 : ¬ n % 3 = 0 := by omega
    change (q (n + 1)).natDegree < finrank ℂ O.E
    rw [O.finrank_E, hOP, hPdef]
    simp only [h0, ↓reduceIte]
    have h1 : (q (n + 1)).natDegree + 1 ≤ max P₀ ((q (n + 1)).natDegree + 1) := le_max_right _ _
    have h2 : 1 ≤ 2 * d := by have := a.block.finrank_pos; omega
    nlinarith
  · change (if n % 3 = 0 then min a.μbar μ else a.μbar) ≤ a.μbar
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  · intro h
    change (if n % 3 = 0 then min a.μbar μ else a.μbar) ≤ μ
    simp only [h, ↓reduceIte]
    exact min_le_right _ _
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb⟩ := hS.split a.θ hθ pp hpp pm hpm
    refine ⟨g, hg, ?_⟩
    rw [O.half_sum_eq, ← sub_sub]
    exact hgb
  · change 2 * finrank ℂ a.K ≤ finrank ℂ O.E
    rw [O.finrank_E]
    exact Nat.le_mul_of_pos_right _ hPpos

/-- A conversion step ($`n \equiv 2 \bmod 3`): Proposition 4.2 with the target $`q_n`,
$`\tau = \tau_n` and the tolerance `η_{n+1} = min{2^{-n-1}, ηb n}`. -/
theorem exists_next_conv {n : ℕ} (a : Level q n) (hn : n % 3 = 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (hηb : 0 < ηb n) : Nonempty (Σ b : Level q (n + 1), Link q τ ηb n a b) := by
  classical
  have hθ := a.θ_pos
  set d := finrank ℂ a.K with hd
  set η := min ((1 / 2 : ℝ) ^ (n + 1)) (ηb n) with hη
  have hη0 : 0 < η := lt_min (by positivity) hηb
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨⟨ϑ, Γ, m, γ, c, P, hC, -, hup⟩, -⟩ :=
    sharp_conversion a.t a.e a.block (q n) hτ0 hτ1 hη0 hη1
  have hm := hC.two_le_m
  have hc := hC.lt_c
  refine ⟨⟨{ K := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).E
             t := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).S
             e := P.J a.e, θ := a.θ, μbar := a.μbar
             block := hC.block
             θ_pos := hθ
             θ_le := a.θ_le
             μbar_pos := a.μbar_pos
             θ_small := fun h' => by omega
             deg_lt := fun h' => by omega },
           { V := P.J, D := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).D
             Wp := adjoint P.J.toContinuousLinearMap
             Wm := adjoint P.J.toContinuousLinearMap, η := η, ν := 6 * a.θ, μ := 1, c := c
             η_pos := hη0
             η_le := min_le_left _ _
             η_le_b := min_le_right _ _
             ν_pos := by positivity
             μ_pos := one_pos
             ν_le := a.θ_small hn
             μbar_le := le_rfl
             μbar_le_μ := fun h' => by omega
             D_V := hC.D_J
             Dadj_V := hC.Dadj_J
             shifts_sep := fun h' => absurd hn h'
             shifts_conv := fun _ => ⟨_, _, _, fun i => by
               rcases i with i | i
               exacts [Or.inl rfl, Or.inr rfl], hC.shifts⟩
             unit_shifts := fun _ => ⟨_, _, _, fun i => by
               rcases i with i | i
               exacts [Or.inl rfl, Or.inr rfl], hC.shifts,
               Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, by simp, rfl, rfl, rfl, rfl⟩
             low_diff := hC.low_diff
             Wp_V := by ext v; exact adjoint_isometry_apply P.J v
             Wm_V := by ext v; exact adjoint_isometry_apply P.J v
             pyth := fun v => by
               have h1 := norm_adjoint_isometry_le P.J v
               have h2 := norm_nonneg (adjoint P.J.toContinuousLinearMap v)
               nlinarith
             split := ?_
             reach := fun h' => by omega
             c_lt := fun _ => ?_
             d_lt_c := fun _ => lt_of_le_of_lt (Nat.le_add_right _ _) hc
             conv := fun _ => hC.pow_inter
             conv_adj := fun _ => hC.pow_inter_adj
             conv_norm := fun _ => hup
             two_mul := ?_ }⟩⟩
  · intro pp hpp pm hpm
    obtain ⟨g, hg, hgb, hg6⟩ := hC.conv_split hτ0 hτ1 hη0 hη1 a.θ hθ a.θ_le pp pm hpp hpm
    refine ⟨g, hg, ?_⟩
    rw [ContinuousLinearMap.adjoint_adjoint]
    rw [conjIso_add] at hgb
    exact hgb.trans hg6
  · change c < finrank ℂ (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).E
    have h1 : c ≤ m * c := Nat.le_mul_of_pos_left c (by omega)
    rw [hC.finrank_E, add_mul, one_mul]
    omega
  · change 2 * d ≤ finrank ℂ (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).E
    have h1 : c ≤ m * c := Nat.le_mul_of_pos_left c (by omega)
    rw [hC.finrank_E, add_mul, one_mul]
    omega

variable (τ ηb) in
/-- The hypotheses on $`\tau` and on the prescribed bounds for the tolerances. -/
structure Hyps : Prop where
  τ_pos : ∀ n, 0 < τ n
  τ_le : ∀ n, τ n ≤ 1
  τ_anti : ∀ n, τ (n + 1) ≤ τ n
  ηb_pos : ∀ n, 0 < ηb n

theorem exists_next (H : Hyps τ ηb) {n : ℕ} (a : Level q n) :
    Nonempty (Σ b : Level q (n + 1), Link q τ ηb n a b) := by
  by_cases hn : n % 3 = 2
  · exact exists_next_conv a hn (H.τ_pos n) (H.τ_le n) (H.ηb_pos n)
  · exact exists_next_sep a hn (H.τ_pos n) (H.τ_le n) (H.ηb_pos n)

variable (q) in
/-- The levels of the recursion. -/
def levelSeq (H : Hyps τ ηb) : (n : ℕ) → Level q n
  | 0 => baseLevel q
  | n + 1 => (Classical.choice (exists_next H (levelSeq H n))).1

variable (q) in
/-- The links between consecutive levels. -/
def linkSeq (H : Hyps τ ηb) (n : ℕ) :
    Link q τ ηb n (levelSeq q H n) (levelSeq q H (n + 1)) :=
  (Classical.choice (exists_next H (levelSeq q H n))).2

variable (q) in
def ηseq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq q H n).η

variable (q) in
def νseq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq q H n).ν

variable (q) in
def μseq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq q H n).μ

variable (q) in
def Piseq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 1 ‖aeval (levelSeq q H n).t (q n)‖ + (linkSeq q H n).η

/-- $`\bar{\mu}_{j} \le \mu_{n_0+1}` for $`j \ge n_0 + 1`, $`n_0 \equiv 0 \bmod 3`. -/
theorem μbar_le_μ (H : Hyps τ ηb) (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeq q H (n + 1)).μbar ≤ (linkSeq q H k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeq q H k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeq q H (n + 1)).μbar_le).trans ih

/-- (T4), the summation bound: $`\nu_j \le 2^{-j-2} \bar{\mu}_{j-1} \le 2^{-j-2} \mu_{n_0+1}` for
$`j \ge n_0 + 2`. -/
theorem sum_ν_le (H : Hyps τ ηb) (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq q H j ≤ μseq q H (n₀ + 1) / 4 := by
  have hμ : 0 < μseq q H (n₀ + 1) := (linkSeq q H n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq q H j ≤
        μseq q H (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
      induction N, hN using Nat.le_induction with
      | base =>
        rw [Finset.Ico_self, Finset.sum_empty]
        have : (1 / 2 : ℝ) ^ (n₀ + 2 + 1) ≤ (1 / 2) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have : (0 : ℝ) ≤ 1 / 4 - (1 / 2) ^ (n₀ + 2 + 1) := by norm_num at this ⊢; linarith
        positivity
      | succ N hN ih =>
        rw [Finset.sum_Ico_succ_top hN]
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
        have h1 : νseq q H (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeq q H j).μbar :=
          (linkSeq q H j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeq q H (i + 1)).μbar ≤ μseq q H (n₀ + 1) :=
          μbar_le_μ H n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeq q H (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseq q H (n₀ + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e1 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1) = 2 * (1 / 2) ^ (i + 1 + 3) := by ring
        have e2 : (1 / 2 : ℝ) ^ (i + 1 + 1 + 1 + 1) = (1 / 2) ^ (i + 1 + 3) := by ring
        rw [e1] at ih
        rw [e2]
        nlinarith
    have : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
    nlinarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

variable (q) in
/-- The tower built by the recursion. -/
def tower (H : Hyps τ ηb) : SharpTower where
  K := fun n => (levelSeq q H n).K
  nacg := fun n => (levelSeq q H n).nacg
  ips := fun n => (levelSeq q H n).ips
  fd := fun n => (levelSeq q H n).fd
  T := fun n => (levelSeq q H n).t
  e := fun n => (levelSeq q H n).e
  V := fun n => (linkSeq q H n).V
  D := fun n => (linkSeq q H n).D
  Wp := fun n => (linkSeq q H n).Wp
  Wm := fun n => (linkSeq q H n).Wm
  τ := τ
  η := ηseq q H
  θ := fun n => (levelSeq q H n).θ
  ν := νseq q H
  μ := μseq q H
  q := q
  c := fun n => (linkSeq q H n).c
  η' := ηseq q H
  Pi := Piseq q H
  block := fun n => (levelSeq q H n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  η_pos := fun n => (linkSeq q H n).η_pos
  η_le := fun n => (linkSeq q H n).η_le
  θ_pos := fun n => (levelSeq q H n).θ_pos
  θ_le := fun n => (levelSeq q H n).θ_le
  ν_pos := fun n => (linkSeq q H n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq q H n).μ_pos
  q_deg := fun n hn => (levelSeq q H n).deg_lt hn
  D_V := fun n => (linkSeq q H n).D_V
  Dadj_V := fun n => (linkSeq q H n).Dadj_V
  shifts_sep := fun n => (linkSeq q H n).shifts_sep
  shifts_conv := fun n => (linkSeq q H n).shifts_conv
  low_diff := fun n => (linkSeq q H n).low_diff
  Wp_V := fun n => (linkSeq q H n).Wp_V
  Wm_V := fun n => (linkSeq q H n).Wm_V
  pyth := fun n => (linkSeq q H n).pyth
  split := fun n => (linkSeq q H n).split
  sum_ν_le := sum_ν_le H
  reach := fun n => (linkSeq q H n).reach
  c_lt := fun n => (linkSeq q H n).c_lt
  conv := fun n => (linkSeq q H n).conv
  conv_adj := fun n => (linkSeq q H n).conv_adj
  conv_norm := fun n => (linkSeq q H n).conv_norm
  two_mul_d_le := fun n => (linkSeq q H n).two_mul
  η'_eq := fun _ _ => rfl
  Pi_eq := fun _ _ => rfl
  d_lt_c := fun n => (linkSeq q H n).d_lt_c
  unit_shifts := fun n => (linkSeq q H n).unit_shifts

end SharpConstruction

/-- The construction of §5.b gives, for every non-increasing sequence $`\tau_n \in (0, 1]`, all
targets $`q_n` and all prescribed upper bounds for the tolerances $`\eta_{n+1}`, a tower; in a
tower the following holds for every $`n \ge 0`, with $`\rho_n = (1 + \tau_n)^{1/d_n}`.
(T1) $`V_n` is an isometry, its range reduces $`D_{n+1}`, and $`D_{n+1}V_n = V_nT_n`. On
$`K_{n+1} \ominus V_nK_n`, $`D_{n+1}` is an orthogonal sum of truncated shifts of weight $`1` or
$`\rho_n` and, at a separation step, of one further operator unitarily equivalent to $`T_n`. At a
conversion step these summands include $`m \ge 2` truncated shifts of weight $`1` and length $`d_n`.
(T2) For every polynomial $`p` of degree at most $`d_n`,
$`\|p(T_{n+1}) - p(D_{n+1})\| \le \eta_{n+1}|p|_1`. Consequently
$`\max\{\|p(T_{n+1})V_n - V_np(T_n)\|, \|p(T_{n+1})^*V_n - V_np(T_n)^*\|\} \le \eta_{n+1}|p|_1` and
$`\|p(T_{n+1})\| \le \max\{\|p(T_n)\|, (1 + \tau_n)|p|_1\} + \eta_{n+1}|p|_1`.
(T3) $`W_n^\pm V_n = I`, and $`\frac12(\|W_n^+v\|^2 + \|W_n^-v\|^2) \le \|v\|^2` for
$`v \in K_{n+1}`.
(T4) For all $`p_+, p_- \in \mathcal T_n` there is $`g \in \mathcal T_{n+1}` with
$`\|g(T_{n+1}) - \frac12\sum_\pm (W_n^\pm)^*p_\pm(T_n)W_n^\pm\| \le \nu_{n+1}`. Moreover
$`\sum_{j \ge n_0+2}\nu_j \le \mu_{n_0+1}/4` for every $`n_0 \equiv 0 \pmod 3`.
(T5) If $`n \equiv 0 \pmod 3` and $`v, w \in K_{n+1}` satisfy $`\|v\|, \|w\| \le 2` and
$`\|W_n^-v\|, \|W_n^+w\| \ge \frac12`, then there is $`g \in \mathcal T_{n+1}` with
$`\operatorname{Re}\langle g(T_{n+1})v, w\rangle \ge \mu_{n+1}`.
(T6) If $`n \equiv 2 \pmod 3`, then $`c_n < d_{n+1}`,
$`\max\{\|T_{n+1}^{c_n}V_n - V_nq_n(T_n)\|, \|(T_{n+1}^*)^{c_n}V_n - V_nq_n(T_n)^*\|\} \le \eta_{n+1}`
and $`\|T_{n+1}^{c_n}\| \le \max\{1, \|q_n(T_n)\|\} + \eta_{n+1}`. Moreover
$`\|T_n\| \le 1 + \tau_0 + \sum_{j=1}^n \eta_j` and $`d_{n+1} \ge 2d_n`. -/
@[blueprint "lem:steps"]
theorem exists_sharpTower (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (q : ℕ → ℂ[X]) (ηb : ℕ → ℝ) (hηb : ∀ n, 0 < ηb n) :
    ∃ 𝔗 : SharpTower, 𝔗.τ = τ ∧ (∀ n, n % 3 = 2 → 𝔗.q n = q n) ∧ (∀ n, 𝔗.η (n + 1) ≤ ηb n) ∧
      (∀ n (p : ℂ[X]), p.natDegree ≤ 𝔗.d n →
        ‖aeval (𝔗.T (n + 1)) p ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤ 𝔗.η (n + 1) * l1 p ∧
        ‖adjoint (aeval (𝔗.T (n + 1)) p) ∘L (𝔗.V n).toContinuousLinearMap
            - (𝔗.V n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.η (n + 1) * l1 p ∧
        ‖aeval (𝔗.T (n + 1)) p‖ ≤
          max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.η (n + 1) * l1 p) ∧
      ∀ n, ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.ηSum n := by
  set H : SharpConstruction.Hyps τ ηb := ⟨hτ0, hτ1, hτ, hηb⟩
  set 𝔗 := SharpConstruction.tower q H
  exact ⟨𝔗, rfl, fun _ _ => rfl, fun n => (SharpConstruction.linkSeq q H n).η_le_b,
    fun n p hp => ⟨𝔗.rl_spill n p hp, 𝔗.rl_spill_adj n p hp, 𝔗.rl_norm n p hp⟩,
    fun n => 𝔗.toTower.norm_T_le n⟩

end Subset
