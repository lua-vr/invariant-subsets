import Subset.TowerLemmas

/-!
# The construction of a tower

The construction of `overleaf/subset.tex`, §5.b (`sec:schedule`): `exists_tower`. Separation steps
use Proposition 3.1 with $`\lambda_n` and then $`\eta_{n+1}` chosen for the budget (5.1), and the
row length $`P = P_0` if $`n \equiv 0` and $`2 d_n P > \deg q_{n+1}` if $`n \equiv 1 \pmod 3`;
conversion steps use Proposition 4.2.
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

namespace TowerConstruction

variable (q : ℕ → ℂ[X])

/-- Level $`n` of the recursion: the block $`(K_n, T_n, e_n)`, $`\theta_n` and $`\bar\mu_n`. -/
structure Level where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  t : K →L[ℂ] K
  e : K
  θ : ℝ
  reachMin : ℝ
  block : IsBlock t e
  θ_pos : 0 < θ
  reachMin_pos : 0 < reachMin

attribute [instance] Level.nacg Level.ips Level.fd

/-- Level $`0`: $`(K_0, T_0, e_0) = (\mathbb C, 0, 1)`, $`\theta_0 = 1`, $`\bar\mu_0 = 1`. -/
def baseLevel : Level where
  K := ℂ
  t := 0
  e := 1
  θ := 1
  reachMin := 1
  block :=
    { finrank_pos := by simp
      nilpotent := ⟨1, pow_one _⟩
      cyclic := fun v => ⟨C v, by simp [Algebra.algebraMap_eq_smul_one]⟩ }
  θ_pos := one_pos
  reachMin_pos := one_pos

variable (τ ηb : ℕ → ℝ)

/-- The step from level $`n` to level $`n + 1`: the fields of {name}`Tower` for this step, with
$`\eta_{n+1}` at most the prescribed bound `ηb n`. -/
structure Step (n : ℕ) (a b : Level) where
  V : a.K →ₗᵢ[ℂ] b.K
  D : b.K →L[ℂ] b.K
  Wp : b.K →L[ℂ] a.K
  Wm : b.K →L[ℂ] a.K
  η : ℝ
  ν : ℝ
  μ : ℝ
  lam : ℝ
  P : ℕ
  Jm : a.K →ₗᵢ[ℂ] b.K
  Jp : a.K →ₗᵢ[ℂ] b.K
  m : ℕ
  c : ℕ
  η_pos : 0 < η
  η_le : η ≤ (1 / 2) ^ (n + 1)
  η_le_ηb : η ≤ ηb n
  reachMin_eq : b.reachMin = if n % 3 = 0 then min a.reachMin μ else a.reachMin
  two_le_lam : n % 3 ≠ 2 → 2 ≤ lam
  P_ge : n % 3 ≠ 2 → finrank ℂ a.K + 2 ≤ P
  isSeparation : n % 3 ≠ 2 → IsSeparation a.t a.e (τ n) η lam P Jm Jp b.t D
  e_sep : n % 3 ≠ 2 → b.e = Jm a.e
  V_sep : n % 3 ≠ 2 → V.toContinuousLinearMap =
    (Real.sqrt 2 : ℂ)⁻¹ • (Jm.toContinuousLinearMap + Jp.toContinuousLinearMap)
  Wp_sep : n % 3 ≠ 2 → Wp = (Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap
  Wm_sep : n % 3 ≠ 2 → Wm = (Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap
  θ_sep : n % 3 ≠ 2 → b.θ = 2 * a.θ / lam
  ν_sep : n % 3 ≠ 2 → ν = 4 * a.θ * ((lowB a.t (τ n) + 1) * Sep.ω (lowB a.t (τ n)) η lam
    + η * lowB a.t (τ n))
  ν_le_of_sep : n % 3 ≠ 2 → ν ≤ (1 / 2) ^ (n + 3) * a.reachMin
  six_mul_θ_le : n % 3 = 1 → 6 * b.θ ≤ (1 / 2) ^ (n + 4) * a.reachMin
  natDegree_q_lt : n % 3 = 1 → (q (n + 1)).natDegree < finrank ℂ b.K
  μ_pos : n % 3 = 0 → 0 < μ
  reach_sep : n % 3 = 0 → ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap v‖ →
    1 / 2 ≤ ‖(Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap w‖ →
    ∃ g ∈ Tests b.t b.θ, μ ≤ (⟪w, aeval b.t g v⟫_ℂ).re
  isConversion : n % 3 = 2 → IsConversion a.t a.e (q n) (τ n) η m c V b.t D
  conv_norm : n % 3 = 2 → ‖b.t ^ c‖ ≤ max 1 ‖aeval a.t (q n)‖ + η
  e_conv : n % 3 = 2 → b.e = V a.e
  Wp_conv : n % 3 = 2 → Wp = adjoint V.toContinuousLinearMap
  Wm_conv : n % 3 = 2 → Wm = adjoint V.toContinuousLinearMap
  θ_conv : n % 3 = 2 → b.θ = a.θ
  ν_conv : n % 3 = 2 → ν = 6 * a.θ

variable {q τ ηb}

/-- A separation step ($`n \equiv 0, 1 \bmod 3`): Proposition 3.1 with $`\lambda_n` and then
$`\eta_{n+1}` chosen so that the budget (5.1) holds (item (i)), the row length $`P` of item (ii),
and the reach constant $`\mu_{n+1}` of
item (iii). -/
theorem nonempty_step_of_sep {n : ℕ} (a : Level) (hn : n % 3 ≠ 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (hηb : 0 < ηb n) : Nonempty (Σ b : Level, Step q τ ηb n a b) := by
  have hθ := a.θ_pos
  have hμ := a.reachMin_pos
  -- (i) `B_n`, the dilation `λ_n` and the tolerance `η_{n+1}`
  set B := lowB a.t (τ n)
  have hB : 0 < B := by linarith [le_lowB (t := a.t) (τ n)]
  set δ := (1 / 2 : ℝ) ^ (n + 3) * a.reachMin
  set δ' := (1 / 2 : ℝ) ^ (n + 4) * a.reachMin
  have hδ0 : 0 < δ := by positivity
  have hδ'0 : 0 < δ' := by positivity
  set C₁ := 4 * a.θ * ((B + 1) * (3 * B + 2)) with hC₁
  set C₂ := 4 * a.θ * ((B + 1) * B / 2 + B) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set lam := max 2 (max (2 * C₁ / δ) (12 * a.θ / δ'))
  have hlam2 : 2 ≤ lam := le_max_left _ _
  have hlam0 : 0 < lam := by linarith
  have hl1 : C₁ / lam ≤ δ / 2 := by
    have : 2 * C₁ / δ ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this ⊢
    linarith
  have hl2 : 12 * a.θ / lam ≤ δ' :=
    (div_le_comm₀ hδ'0 hlam0).1 ((le_max_right _ _).trans (le_max_right _ _))
  set η := min (min ((1 / 2 : ℝ) ^ (n + 1)) (ηb n)) (δ / (2 * C₂))
  have hη0 : 0 < η := by positivity
  have hηle : η ≤ (1 / 2) ^ (n + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hηb' : η ≤ ηb n := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hηC : η * C₂ ≤ δ / 2 := by
    have : η ≤ δ / (2 * C₂) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set ν := 4 * a.θ * ((B + 1) * Sep.ω B η lam + η * B) with hν
  have hνle : ν ≤ δ := by
    have hνeq : ν = C₁ / lam + η * C₂ := by
      rw [hν, Sep.ω, hC₁, hC₂]; field_simp; ring
    linarith
  set θ' := 2 * a.θ / lam with hθ'
  have hθ'0 : 0 < θ' := by positivity
  -- (ii) the row length `P`
  obtain ⟨P₀, hP₀, hP⟩ := separation a.t a.e a.block hτ0 hτ1 hη0 hη1 hlam2
  set P := if n % 3 = 0 then P₀ else max P₀ ((q (n + 1)).natDegree + 1) with hPdef
  have hPP : P₀ ≤ P := by
    rw [hPdef]
    split_ifs <;> simp
  obtain ⟨E, _, _, _, Jm, Jp, S, D, hS⟩ := hP P hPP
  -- (iii) the reach constant `μ_{n+1}`
  obtain ⟨μ, hμ0, hreach⟩ := hS.reach θ' hθ'0
  refine ⟨⟨{ K := E, t := S, e := Jm a.e, θ := θ'
             reachMin := if n % 3 = 0 then min a.reachMin μ else a.reachMin
             block := hS.block
             θ_pos := hθ'0
             reachMin_pos := by split_ifs <;> positivity },
           { V := hS.V, D := D
             Wp := (Real.sqrt 2 : ℂ) • adjoint Jp.toContinuousLinearMap
             Wm := (Real.sqrt 2 : ℂ) • adjoint Jm.toContinuousLinearMap
             η := η, ν := ν, μ := μ, lam := lam, P := P, Jm := Jm, Jp := Jp, m := 0, c := 0
             η_pos := hη0
             η_le := hηle
             η_le_ηb := hηb'
             reachMin_eq := rfl
             two_le_lam := fun _ => hlam2
             P_ge := fun _ => hP₀.trans hPP
             isSeparation := fun _ => hS
             e_sep := fun _ => rfl
             V_sep := fun _ => hS.toContinuousLinearMap_V
             Wp_sep := fun _ => rfl
             Wm_sep := fun _ => rfl
             θ_sep := fun _ => rfl
             ν_sep := fun _ => rfl
             ν_le_of_sep := fun _ => hνle
             six_mul_θ_le := fun _ => ?_
             natDegree_q_lt := fun h => ?_
             μ_pos := fun _ => hμ0
             reach_sep := fun _ => hreach
             isConversion := fun h => absurd h hn
             conv_norm := fun h => absurd h hn
             e_conv := fun h => absurd h hn
             Wp_conv := fun h => absurd h hn
             Wm_conv := fun h => absurd h hn
             θ_conv := fun h => absurd h hn
             ν_conv := fun h => absurd h hn }⟩⟩
  · calc 6 * θ' = 12 * a.θ / lam := by rw [hθ']; ring
      _ ≤ δ' := hl2
  · change (q (n + 1)).natDegree < finrank ℂ E
    have h1 : (q (n + 1)).natDegree < P := by simp [hPdef, h]
    have h2 := a.block.finrank_pos
    rw [hS.finrank_E]
    exact h1.trans_le (Nat.le_mul_of_pos_left _ (by omega))

/-- A conversion step ($`n \equiv 2 \bmod 3`): Proposition 4.2 with the target $`q_n`,
$`\tau = \tau_n` and the tolerance `η_{n+1} = min{2^{-n-1}, ηb n}`. -/
theorem nonempty_step_of_conv {n : ℕ} (a : Level) (hn : n % 3 = 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) (hηb : 0 < ηb n) : Nonempty (Σ b : Level, Step q τ ηb n a b) := by
  set η := min ((1 / 2 : ℝ) ^ (n + 1)) (ηb n) with hη
  have hη0 : 0 < η := lt_min (by positivity) hηb
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨⟨ϑ, Γ, m, γ, c, P, hC, -, hup⟩, -⟩ :=
    sharp_conversion a.t a.e a.block (q n) hτ0 hτ1 hη0 hη1
  exact ⟨⟨{ K := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).E
            t := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).S
            e := P.J a.e, θ := a.θ, reachMin := a.reachMin
            block := hC.block
            θ_pos := a.θ_pos
            reachMin_pos := a.reachMin_pos },
          { V := P.J, D := (convGrid a.t a.e (q n) ϑ (τ n) Γ m γ c).D
            Wp := adjoint P.J.toContinuousLinearMap
            Wm := adjoint P.J.toContinuousLinearMap
            η := η, ν := 6 * a.θ, μ := 1, lam := 2, P := 0, Jm := P.J, Jp := P.J, m := m, c := c
            η_pos := hη0
            η_le := min_le_left _ _
            η_le_ηb := min_le_right _ _
            reachMin_eq := (ite_eq_right (by omega)).symm
            two_le_lam := fun h => absurd hn h
            P_ge := fun h => absurd hn h
            isSeparation := fun h => absurd hn h
            e_sep := fun h => absurd hn h
            V_sep := fun h => absurd hn h
            Wp_sep := fun h => absurd hn h
            Wm_sep := fun h => absurd hn h
            θ_sep := fun h => absurd hn h
            ν_sep := fun h => absurd hn h
            ν_le_of_sep := fun h => absurd hn h
            six_mul_θ_le := fun h => by omega
            natDegree_q_lt := fun h => by omega
            μ_pos := fun h => by omega
            reach_sep := fun h => by omega
            isConversion := fun _ => hC
            conv_norm := fun _ => hup
            e_conv := fun _ => rfl
            Wp_conv := fun _ => rfl
            Wm_conv := fun _ => rfl
            θ_conv := fun _ => rfl
            ν_conv := fun _ => rfl }⟩⟩

variable (τ ηb) in
/-- The hypotheses on $`\tau` and on the prescribed bounds for the tolerances. -/
structure Hyps : Prop where
  τ_pos : ∀ n, 0 < τ n
  τ_le : ∀ n, τ n ≤ 1
  τ_anti : ∀ n, τ (n + 1) ≤ τ n
  ηb_pos : ∀ n, 0 < ηb n

theorem nonempty_step (H : Hyps τ ηb) (n : ℕ) (a : Level) :
    Nonempty (Σ b : Level, Step q τ ηb n a b) := by
  by_cases hn : n % 3 = 2
  · exact nonempty_step_of_conv a hn (H.τ_pos n) (H.τ_le n) (H.ηb_pos n)
  · exact nonempty_step_of_sep a hn (H.τ_pos n) (H.τ_le n) (H.ηb_pos n)

variable (q) in
/-- The levels of the recursion. -/
def levelSeq (H : Hyps τ ηb) : ℕ → Level
  | 0 => baseLevel
  | n + 1 => (Classical.choice (nonempty_step (q := q) H n (levelSeq H n))).1

variable (q) in
/-- The steps between consecutive levels. -/
def stepSeq (H : Hyps τ ηb) (n : ℕ) : Step q τ ηb n (levelSeq q H n) (levelSeq q H (n + 1)) :=
  (Classical.choice (nonempty_step H n (levelSeq q H n))).2

variable (q) in
def ηSeq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (stepSeq q H n).η

variable (q) in
def νSeq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (stepSeq q H n).ν

variable (q) in
def μSeq (H : Hyps τ ηb) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (stepSeq q H n).μ

theorem reachMin_levelSeq (H : Hyps τ ηb) (n : ℕ) :
    (levelSeq q H n).reachMin = Subset.reachMin (μSeq q H) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(stepSeq q H n).reachMin_eq, reachMin_succ, ih]; rfl

variable (q) in
/-- The tower built by the recursion. -/
def tower (H : Hyps τ ηb) : Tower where
  K n := (levelSeq q H n).K
  nacg n := (levelSeq q H n).nacg
  ips n := (levelSeq q H n).ips
  fd n := (levelSeq q H n).fd
  T n := (levelSeq q H n).t
  e n := (levelSeq q H n).e
  V n := (stepSeq q H n).V
  D n := (stepSeq q H n).D
  Wp n := (stepSeq q H n).Wp
  Wm n := (stepSeq q H n).Wm
  τ := τ
  q := q
  η := ηSeq q H
  θ n := (levelSeq q H n).θ
  ν := νSeq q H
  μ := μSeq q H
  lam n := (stepSeq q H n).lam
  P n := (stepSeq q H n).P
  Jm n := (stepSeq q H n).Jm
  Jp n := (stepSeq q H n).Jp
  m n := (stepSeq q H n).m
  c n := (stepSeq q H n).c
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  η_pos n := (stepSeq q H n).η_pos
  η_le n := (stepSeq q H n).η_le
  two_le_lam n := (stepSeq q H n).two_le_lam
  P_ge n := (stepSeq q H n).P_ge
  isSeparation n := (stepSeq q H n).isSeparation
  e_sep n := (stepSeq q H n).e_sep
  V_sep n := (stepSeq q H n).V_sep
  Wp_sep n := (stepSeq q H n).Wp_sep
  Wm_sep n := (stepSeq q H n).Wm_sep
  θ_sep n := (stepSeq q H n).θ_sep
  ν_sep n := (stepSeq q H n).ν_sep
  ν_le_of_sep n := reachMin_levelSeq H n ▸ (stepSeq q H n).ν_le_of_sep
  six_mul_θ_le n := reachMin_levelSeq H n ▸ (stepSeq q H n).six_mul_θ_le
  natDegree_q_lt n := (stepSeq q H n).natDegree_q_lt
  μ_pos n := (stepSeq q H n).μ_pos
  reach_sep n := (stepSeq q H n).reach_sep
  isConversion n := (stepSeq q H n).isConversion
  conv_norm n := (stepSeq q H n).conv_norm
  e_conv n := (stepSeq q H n).e_conv
  Wp_conv n := (stepSeq q H n).Wp_conv
  Wm_conv n := (stepSeq q H n).Wm_conv
  θ_conv n := (stepSeq q H n).θ_conv
  ν_conv n := (stepSeq q H n).ν_conv

end TowerConstruction

/-- The construction of §5.b: towers exist for every non-increasing sequence $`(\tau_n)` in
$`(0, 1]` and all targets $`q_n`, with $`\eta_{n+1}` below any prescribed positive bounds. -/
theorem exists_tower (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (q : ℕ → ℂ[X]) (ηb : ℕ → ℝ) (hηb : ∀ n, 0 < ηb n) :
    ∃ 𝔗 : Tower, 𝔗.τ = τ ∧ 𝔗.q = q ∧ ∀ n, 𝔗.η (n + 1) ≤ ηb n :=
  let H : TowerConstruction.Hyps τ ηb := ⟨hτ0, hτ1, hτ, hηb⟩
  ⟨TowerConstruction.tower q H, rfl, rfl, fun n => (TowerConstruction.stepSeq q H n).η_le_ηb⟩

end Subset
