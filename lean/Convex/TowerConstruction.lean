import Convex.TowerStep

/-!
# Construction of towers

`convex-ISP-05.tex`, §5.3: Lemma 5.4 (`lem:construction`), the construction of towers with
prescribed upper bounds $`\tau_{n+1} \le b_n`, following the paper's proof (the order of choices).
The counterpart in `lean/Minimal/` is `Minimal/Construction.lean` ({name}`IspMinimal.tower`), which
starts from $`(\mathbb C, 0)`, has no bounds $`b_n` and hides the slots behind a choice; so the
argument is run again here for Definition 5.1.

"$`b_n` depends only on the blocks $`(K_m, t_m)` and the numbers $`\tau_m, \mu_m, \Gamma_m` with
$`m \le n`" is formalized as: $`b` is a function of the list of blocks
$`[(K_n, t_n), \dots, (K_0, t_0)]` and of the list of triples
$`[(\tau_n, \mu_n, \Gamma_n), \dots, (\tau_1, \mu_1, \Gamma_1)]`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-- A finite-dimensional complex Hilbert space with an operator (bundled). -/
structure Blk where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  t : K →L[ℂ] K

attribute [instance] Blk.nacg Blk.ips Blk.fd

/-- The blocks $`(K_n, t_n)` of a tower, bundled. -/
def Tower.blk (P : Tower) (n : ℕ) : Blk := ⟨P.K n, P.t n⟩

/-- $`[(K_n, t_n), \dots, (K_0, t_0)]`. -/
def Tower.blocks (P : Tower) : ℕ → List Blk
  | 0 => [P.blk 0]
  | n + 1 => P.blk (n + 1) :: Tower.blocks P n

/-- $`[(\tau_n, \mu_n, \Gamma_n), \dots, (\tau_1, \mu_1, \Gamma_1)]`. -/
def Tower.nums (P : Tower) : ℕ → List (ℝ × ℝ × ℝ)
  | 0 => []
  | n + 1 => (P.τ (n + 1), P.μ (n + 1), P.Γ (n + 1)) :: Tower.nums P n

/-- The step used in the construction: Proposition 5.3 with $`c_{\mathrm{step}} = c`, as a
hypothesis. -/
def HasStep (c : ℝ) : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K), IsBlock t (finrank ℂ K) → 1 ≤ finrank ℂ K → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - ‖t‖ →
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep c t τ D R

/-- A property of the data $`(K, t)`, $`\tau`, $`(D, R)` of a step. -/
abbrev StepProp : Type 1 :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (_ : K →L[ℂ] K) (_ : ℝ) (D : ℕ) (_ : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), Prop

/-- {name}`HasStep` for steps with an additional property $`Q`, which the construction hands on to
the tower. -/
def HasStepWith (c : ℝ) (Q : StepProp) : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K), IsBlock t (finrank ℂ K) → 1 ≤ finrank ℂ K → ∀ τ : ℝ, 0 < τ → τ ≤ 1 - ‖t‖ →
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep c t τ D R ∧ Q K t τ D R

/-- No additional property. -/
def StepProp.trivial : StepProp := fun _ _ _ _ _ _ _ _ => True

theorem HasStep.with_trivial {c : ℝ} (h : HasStep c) : HasStepWith c .trivial :=
  fun K _ _ _ t ht hd τ hτ hτ1 =>
    let ⟨D, R, hR⟩ := h K t ht hd τ hτ hτ1
    ⟨D, R, hR, True.intro⟩

theorem hasStep_18 : HasStep 18 := fun _ _ _ _ _ ht hd _ hτ hτ1 => prop_step ht hd hτ hτ1

namespace Construction

/-- The tower up to some level $`n`: the block $`(K_n, t_n)`, the numbers $`\tau_n, \mu_n, \Gamma_n`
($`\sigma` is $`\tau_n` for $`n \ge 1` and $`1 - \|t_0\|` for $`n = 0`),
$`\mu_{\min} = \min_{1 \le m \le n} \mu_m`, and the history. -/
structure Stage where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  t : K →L[ℂ] K
  block : IsBlock t (finrank ℂ K)
  dim_pos : 1 ≤ finrank ℂ K
  σ : ℝ
  μ : ℝ
  Γ : ℝ
  μmin : ℝ
  σ_pos : 0 < σ
  μ_pos : 0 < μ
  Γ_pos : 0 < Γ
  μmin_pos : 0 < μmin
  μmin_le : μmin ≤ μ
  norm_t : ‖t‖ + σ ≤ 1
  blocks : List Blk
  nums : List (ℝ × ℝ × ℝ)

attribute [instance] Stage.nacg Stage.ips Stage.fd

variable (c : ℝ) (Q : StepProp) (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ)

/-- The data joining level $`n` (stage $`a`) to level $`n + 1` (stage $`s`). -/
structure Link (n : ℕ) (a s : Stage) where
  D : ℕ
  three_le_D : 3 ≤ D
  slots : s.K ≃ₗᵢ[ℂ] Pw (D - 1) a.K
  σ_half : s.σ ≤ a.σ / 2
  σ_le_b : s.σ ≤ b a.blocks a.nums
  Γ_eq : s.Γ = c * L a.t * s.σ
  Γ_le : 1 ≤ n → s.Γ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_eq : s.μmin = if n = 0 then s.μ else min a.μmin s.μ
  blocks_eq : s.blocks = ⟨s.K, s.t⟩ :: a.blocks
  nums_eq : s.nums = (s.σ, s.μ, s.Γ) :: a.nums
  near : ‖s.t - slotLift slots a.t‖ ≤ s.σ
  reach : ∀ v w : s.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖slotVm slots v‖ →
    1 / 2 ≤ ‖slotVp slots w‖ → ∃ A ∈ I1 s.t, s.μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Am ∈ I1 a.t, ∀ Ap ∈ I1 a.t, ∃ A ∈ I1 s.t, ‖A - slotSep slots Am Ap‖ ≤ s.Γ
  step : ∃ (R : Pw (D - 1) a.K →L[ℂ] Pw (D - 1) a.K) (ε : ℝ), IsStep c a.t s.σ D R ∧ Q a.K a.t s.σ D R ∧ 0 < ε ∧
    ε * ‖R‖ ≤ s.σ ∧ ∀ v, slots (s.t v) = Seps a.t R ε (slots v)

variable {c Q b}

/-- Proof of Lemma 5.4, one stage: the choice of $`\tau_{n+1}`, then of $`D_{n+1}` and $`R` by the
step, then of $`\varepsilon_{n+1}`. -/
theorem exists_next (hc : 2 ≤ c) (hstep : HasStepWith c Q) (hb : ∀ l l', 0 < b l l') (a : Stage) (n : ℕ) :
    Nonempty (Σ s : Stage, Link c Q b n a s) := by
  have hL := one_le_L a.t
  have hσ := a.σ_pos
  have hμ := a.μmin_pos
  have hcL : 0 < c * L a.t := by nlinarith
  -- the finitely many positive upper bounds for `τ_{n+1}`
  set τ' : ℝ := min (min (a.σ / 2) (b a.blocks a.nums))
    (if n = 0 then a.σ / 2 else (1 / 2) ^ (n + 3) * a.μmin / (c * L a.t)) with hτ'
  have hτ'0 : 0 < τ' := by
    refine lt_min (lt_min (by positivity) (hb _ _)) ?_
    split_ifs <;> positivity
  have hτ'1 : τ' ≤ a.σ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ'2 : τ' ≤ b a.blocks a.nums := (min_le_left _ _).trans (min_le_right _ _)
  have hτ'3 : 1 ≤ n → c * L a.t * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    intro hn
    have h0 : τ' ≤ (if n = 0 then a.σ / 2 else (1 / 2) ^ (n + 3) * a.μmin / (c * L a.t)) :=
      min_le_right _ _
    rw [if_neg (by omega), le_div_iff₀ hcL] at h0
    linarith
  have hn : τ' ≤ 1 - ‖a.t‖ := by linarith [a.norm_t]
  -- the step gives `D` and `R`
  obtain ⟨D, R, ⟨hD1, hD2, hR⟩, hQ⟩ := hstep a.K a.t a.block a.dim_pos τ' hτ'0 hn
  -- now choose `ε` with `ε‖R‖ ≤ τ_{n+1}`
  have hR1 : 0 < ‖R‖ + 1 := by positivity
  set ε : ℝ := τ' / (‖R‖ + 1) with hε
  have hε0 : 0 < ε := div_pos hτ'0 hR1
  have hεR : ε * ‖R‖ ≤ τ' := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ hR1]
    nlinarith [norm_nonneg R]
  obtain ⟨hblock, μ', hμ', ⟨ha, hS1⟩, hreach, hsplit⟩ := hR ε hε0 hεR
  have hdim := a.dim_pos
  have hfin : finrank ℂ (Pw (D - 1) a.K) = finrank ℂ a.K * (D - 1 + 1) := finrank_Pw
  let s : Stage :=
    { K := Pw (D - 1) a.K, t := Seps a.t R ε
      block := by rw [hfin]; exact hblock
      dim_pos := by rw [hfin]; nlinarith
      σ := τ', μ := μ', Γ := c * L a.t * τ'
      μmin := if n = 0 then μ' else min a.μmin μ'
      σ_pos := hτ'0, μ_pos := hμ', Γ_pos := by positivity
      μmin_pos := by split_ifs; exacts [hμ', lt_min hμ hμ']
      μmin_le := by split_ifs; exacts [le_rfl, min_le_right _ _]
      norm_t := by
        have := norm_le_norm_add_norm_sub' (Seps a.t R ε) (IspMinimal.lift (D - 1) a.t)
        have := norm_lift_le (d := D - 1) a.t
        linarith [a.norm_t]
      blocks := ⟨Pw (D - 1) a.K, Seps a.t R ε⟩ :: a.blocks
      nums := (τ', μ', c * L a.t * τ') :: a.nums }
  exact ⟨⟨s,
    { D := D, three_le_D := by omega, slots := LinearIsometryEquiv.refl ℂ _
      σ_half := hτ'1, σ_le_b := hτ'2, Γ_eq := rfl, Γ_le := hτ'3, μmin_eq := rfl
      blocks_eq := rfl, nums_eq := rfl
      near := ha, reach := hreach, split := hsplit
      step := ⟨R, ε, ⟨hD1, hD2, hR⟩, hQ, hε0, hεR, fun _ => rfl⟩ }⟩⟩

variable {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]

/-- Level $`0`: the initial block $`(K_0, t_0)` with $`\|t_0\| < 1`. -/
def base (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0)
    (hn0 : ‖t0‖ < 1) : Stage where
  K := K0
  t := t0
  block := h0
  dim_pos := hd0
  σ := 1 - ‖t0‖
  μ := 1
  Γ := 1
  μmin := 1
  σ_pos := by linarith
  μ_pos := one_pos
  Γ_pos := one_pos
  μmin_pos := one_pos
  μmin_le := le_rfl
  norm_t := by linarith
  blocks := [⟨K0, t0⟩]
  nums := []

variable (hc : 2 ≤ c) (hstep : HasStepWith c Q) (hb : ∀ l l', 0 < b l l') (s0 : Stage)

/-- The stages, by recursion with choice. -/
def seq : ℕ → Stage
  | 0 => s0
  | n + 1 => (Classical.choice (exists_next hc hstep hb (seq n) n)).1

/-- The links between consecutive stages. -/
def link (n : ℕ) : Link c Q b n (seq hc hstep hb s0 n) (seq hc hstep hb s0 (n + 1)) :=
  (Classical.choice (exists_next hc hstep hb (seq hc hstep hb s0 n) n)).2

theorem μmin_le_μ (k m : ℕ) (hk : 1 ≤ k) (h : k ≤ m) :
    (seq hc hstep hb s0 m).μmin ≤ (seq hc hstep hb s0 k).μ := by
  induction m, h using Nat.le_induction with
  | base => exact (seq hc hstep hb s0 k).μmin_le
  | succ m hm ih =>
    rw [(link hc hstep hb s0 m).μmin_eq, if_neg (by omega)]
    exact (min_le_left _ _).trans ih

theorem Γ_le (n k : ℕ) :
    (seq hc hstep hb s0 (n + 2 + k)).Γ ≤ (1 / 2) ^ (k + 4) * (seq hc hstep hb s0 (n + 1)).μ := by
  have h := (link hc hstep hb s0 (n + 1 + k)).Γ_le (by omega)
  rw [show n + 1 + k + 1 = n + 2 + k by ring] at h
  refine h.trans ?_
  have h1 := μmin_le_μ hc hstep hb s0 (n + 1) (n + 1 + k) (by omega) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (n + 1 + k + 3) ≤ (1 / 2) ^ (k + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact mul_le_mul h2 h1 (seq hc hstep hb s0 _).μmin_pos.le (by positivity)

/-- The tower produced by the construction. -/
def tower : Tower where
  K := fun n => (seq hc hstep hb s0 n).K
  t := fun n => (seq hc hstep hb s0 n).t
  block := fun n => (seq hc hstep hb s0 n).block
  dim_pos := (seq hc hstep hb s0 0).dim_pos
  norm_t := fun n => by linarith [(seq hc hstep hb s0 n).norm_t, (seq hc hstep hb s0 n).σ_pos]
  D := fun n => match n with
    | 0 => 3
    | n + 1 => (link hc hstep hb s0 n).D
  three_le_D := fun n => (link hc hstep hb s0 n).three_le_D
  slots := fun n => (link hc hstep hb s0 n).slots
  τ := fun n => (seq hc hstep hb s0 n).σ
  μ := fun n => (seq hc hstep hb s0 n).μ
  Γ := fun n => (seq hc hstep hb s0 n).Γ
  τ_pos := fun n => (seq hc hstep hb s0 _).σ_pos
  μ_pos := fun n => (seq hc hstep hb s0 _).μ_pos
  Γ_pos := fun n => (seq hc hstep hb s0 _).Γ_pos
  near := fun n => (link hc hstep hb s0 n).near
  τ_half := fun n => (link hc hstep hb s0 (n + 1)).σ_half
  reach := fun n => (link hc hstep hb s0 n).reach
  split := fun n => (link hc hstep hb s0 n).split
  schedule := fun n => by
    -- "The first half of (T4) holds because `c ≥ 2`."
    rw [(link hc hstep hb s0 (n + 1)).Γ_eq]
    have h1 := one_le_L (seq hc hstep hb s0 (n + 1)).t
    have h2 := (seq hc hstep hb s0 (n + 2)).σ_pos
    nlinarith [mul_pos (by linarith : (0 : ℝ) < L (seq hc hstep hb s0 (n + 1)).t) h2]
  sum_Γ := fun n k => by
    -- `Γ_m ≤ 2^{-m-2} µ_n` for `m > n ≥ 1`
    have hμ := (seq hc hstep hb s0 (n + 1)).μ_pos
    have key : ∑ j ∈ Finset.range k, (seq hc hstep hb s0 (n + 2 + j)).Γ ≤
        (seq hc hstep hb s0 (n + 1)).μ * (1 / 8 - (1 / 2) ^ (k + 3)) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have h := Γ_le hc hstep hb s0 n k
        have e : (1 / 2 : ℝ) ^ (k + 3) = 2 * (1 / 2) ^ (k + 4) := by ring
        have e' : (1 / 2 : ℝ) ^ (k + 1 + 3) = (1 / 2) ^ (k + 4) := by ring
        rw [e'] ; rw [e] at ih
        nlinarith
    have : (0 : ℝ) < (1 / 2) ^ (k + 3) := by positivity
    nlinarith

theorem blocks_eq (h0 : s0.blocks = [⟨s0.K, s0.t⟩]) (n : ℕ) :
    (tower hc hstep hb s0).blocks n = (seq hc hstep hb s0 n).blocks := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [(link hc hstep hb s0 n).blocks_eq, ← ih]
    rfl

theorem nums_eq (h0 : s0.nums = []) (n : ℕ) :
    (tower hc hstep hb s0).nums n = (seq hc hstep hb s0 n).nums := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [(link hc hstep hb s0 n).nums_eq, ← ih]
    rfl

end Construction

open Construction in
/-- `lem_construction` for steps with an additional
property $`Q`. -/
theorem lem_construction_with {c : ℝ} {Q : StepProp} (hc : 2 ≤ c) (hstep : HasStepWith c Q)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1)
    (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ) (hb : ∀ l l', 0 < b l l') :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ ∀ n,
      P.τ (n + 1) ≤ b (P.blocks n) (P.nums n) ∧
      (∃ (R : Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) (ε : ℝ),
        IsStep c (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧
        Q (P.K n) (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧ 0 < ε ∧ ε * ‖R‖ ≤ P.τ (n + 1) ∧
        ∀ v, P.slots n (P.t (n + 1) v) = Seps (P.t n) R ε (P.slots n v)) ∧
      P.Γ (n + 1) = c * L (P.t n) * P.τ (n + 1) := by
  refine ⟨tower hc hstep hb (base t0 h0 hd0 hn0), rfl, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [blocks_eq hc hstep hb _ rfl, nums_eq hc hstep hb _ rfl]
    exact (link hc hstep hb _ n).σ_le_b
  · exact (link hc hstep hb _ n).step
  · exact (link hc hstep hb _ n).Γ_eq

/-- Lemma 5.4 for a step with $`c_{\mathrm{step}} = c \ge 2`: let $`(K_0, t_0)` be a block with
$`\|t_0\| < 1`, and let positive numbers $`b_n` be given, depending only on the tower up to level
$`n`. Then there is a tower with initial block $`(K_0, t_0)` such that for every $`n \ge 0`:
(i) $`\tau_{n+1} \le b_n`; (ii) $`(K_{n+1}, t_{n+1}) = (K_n^D, S_\varepsilon)`, with $`D` and
$`S_\varepsilon` given by the step applied to $`(K_n, t_n)` with $`\tau = \tau_{n+1}` and an
admissible $`\varepsilon`; (iii) $`\Gamma_{n+1} = c\,L(t_n)\tau_{n+1}`. -/
theorem lem_construction {c : ℝ} (hc : 2 ≤ c) (hstep : HasStep c)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1)
    (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ) (hb : ∀ l l', 0 < b l l') :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ ∀ n,
      P.τ (n + 1) ≤ b (P.blocks n) (P.nums n) ∧
      (∃ (R : Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) (ε : ℝ),
        IsStep c (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧ 0 < ε ∧ ε * ‖R‖ ≤ P.τ (n + 1) ∧
        ∀ v, P.slots n (P.t (n + 1) v) = Seps (P.t n) R ε (P.slots n v)) ∧
      P.Γ (n + 1) = c * L (P.t n) * P.τ (n + 1) := by
  obtain ⟨P, hP0, hP⟩ := lem_construction_with hc hstep.with_trivial t0 h0 hd0 hn0 b hb
  refine ⟨P, hP0, fun n => ?_⟩
  obtain ⟨h1, ⟨R, ε, hR, -, h2⟩, h3⟩ := hP n
  exact ⟨h1, ⟨R, ε, hR, h2⟩, h3⟩

/-- The bounds $`b_n = \min\{2^{-nd_n}/(2d_n), \exp(-2n\,d_n^2)\}` at the end of the proof of
Lemma 5.4, with $`2d_n + 1` in place of $`2d_n` so as to have a positive number for every list;
for $`n = 0` this is $`1/(2d_0 + 1)`, where the paper takes $`b_0 = 1/(2d_0)`. -/
def bT56 (l : List Blk) (_ : List (ℝ × ℝ × ℝ)) : ℝ :=
  match l with
  | [] => 1
  | B :: l' =>
    min ((2 : ℝ)⁻¹ ^ (l'.length * finrank ℂ B.K) / (2 * (finrank ℂ B.K : ℝ) + 1))
      (Real.exp (-(2 * l'.length * (finrank ℂ B.K : ℝ) ^ 2)))

theorem bT56_pos (l : List Blk) (l' : List (ℝ × ℝ × ℝ)) : 0 < bT56 l l' := by
  cases l with
  | nil => exact one_pos
  | cons B l => exact lt_min (by positivity) (Real.exp_pos _)

theorem Tower.length_blocks (P : Tower) (n : ℕ) : (P.blocks n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Tower.blocks, ih]

/-- A tower with $`\tau_{n+1} \le b_n`, $`b_n` as in {name}`bT56`, satisfies (T5) and (T6). -/
theorem Tower.T5_T6_of_le (P : Tower) (hP : ∀ n, P.τ (n + 1) ≤ bT56 (P.blocks n) (P.nums n)) :
    P.T5 ∧ P.T6 := by
  have key : ∀ n, P.τ (n + 1) ≤ min ((2 : ℝ)⁻¹ ^ (n * P.d n) / (2 * (P.d n : ℝ) + 1))
      (Real.exp (-(2 * n * (P.d n : ℝ) ^ 2))) := by
    intro n
    have h := hP n
    cases n with
    | zero => simpa [Tower.blocks, Tower.blk, bT56, Tower.d] using h
    | succ n =>
      simpa [Tower.blocks, Tower.blk, bT56, Tower.d, Tower.length_blocks] using h
  refine ⟨fun n => ?_, fun n _ => (key n).trans (min_le_right _ _)⟩
  have h := (key n).trans (min_le_left _ _)
  have hd : (1 : ℝ) ≤ P.d n := by exact_mod_cast P.d_pos n
  have hpos : (0 : ℝ) < 2 * (P.d n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos] at h
  have := P.τ_pos n
  nlinarith

/-- Lemma 5.4, last assertion, complex case: every block $`(K_0, t_0)` with $`\|t_0\| < 1` is the
initial block of a tower satisfying (T5) and (T6). -/
theorem exists_tower_T5_T6
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1) :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ P.T5 ∧ P.T6 := by
  obtain ⟨P, hP0, hP⟩ := lem_construction (by norm_num) hasStep_18 t0 h0 hd0 hn0 bT56 bT56_pos
  exact ⟨P, hP0, P.T5_T6_of_le fun n => (hP n).1⟩

end ConvexISP
