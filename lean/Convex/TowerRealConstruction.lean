import Convex.TowerReal

/-!
# Construction of real towers

`convex-ISP-05.tex`, §5.3: Lemma 5.4 (`lem:construction`), real case: "If $`(K_0, t_0)` is real and
the real companion step is used, the tower is real. In particular, there are towers satisfying (T5)
and (T6), with real blocks." The construction of `Convex/TowerConstruction.lean` is run again with
stages carrying the real subspaces $`K_{n,\mathbb R}` (with
$`K_{n+1,\mathbb R} = K_{n,\mathbb R}^{D_{n+1}}`), using the real step `HasStepReal c` (Proposition
5.3, real companion step, cited from \[Badea\] with $`c = 7`:
{name (full := ConvexISP.prop_step_real)}`prop_step_real`). The parts not involving the real
subspaces (the tower axioms) are copied from `Convex/TowerConstruction.lean`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-- The real companion step (Proposition 5.3, real case) with $`c_{\mathrm{step}} = c`, as a
hypothesis: for a real block $`(K, t)` with real subspace $`K_\mathbb{R}`, the step $`(D, R)` has
the property `IsStep c`, and every $`S_\varepsilon` maps $`K_\mathbb{R}^D` into itself. -/
def HasStepReal (c : ℝ) : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K), IsBlock t (finrank ℂ K) → 1 ≤ finrank ℂ K →
    ∀ KR : Submodule ℝ K, IsRealForm KR → (∀ x ∈ KR, t x ∈ KR) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 - ‖t‖ →
    ∃ (D : ℕ) (R : Pw (D - 1) K →L[ℂ] Pw (D - 1) K), IsStep c t τ D R ∧
      ∀ ε : ℝ, 0 < ε → ε * ‖R‖ ≤ τ → ∀ v : Pw (D - 1) K, (∀ s, v s ∈ KR) →
        ∀ s, Seps t R ε v s ∈ KR

theorem hasStepReal_7 : HasStepReal 7 :=
  fun _ _ _ _ _ ht hd KR hKR htR _ hτ hτ1 => prop_step_real ht hd KR hKR htR hτ hτ1

section PowR

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The real subspace $`K_{\mathbb R}^D` of $`K^D` ($`D = m + 1`). -/
def powR (m : ℕ) (KR : Submodule ℝ K) : Submodule ℝ (Pw m K) where
  carrier := {v | ∀ s, v s ∈ KR}
  add_mem' ha hb s := KR.add_mem (ha s) (hb s)
  zero_mem' _ := KR.zero_mem
  smul_mem' r _ hv s := KR.smul_mem r (hv s)

theorem mem_powR {m : ℕ} {KR : Submodule ℝ K} {v : Pw m K} : v ∈ powR m KR ↔ ∀ s, v s ∈ KR :=
  Iff.rfl

/-- If $`K = K_{\mathbb R} \oplus iK_{\mathbb R}`, then
$`K^D = K_{\mathbb R}^D \oplus iK_{\mathbb R}^D`. -/
theorem isRealForm_powR (m : ℕ) {KR : Submodule ℝ K} (h : IsRealForm KR) : IsRealForm (powR m KR) := by
  refine ⟨fun x hx y hy => ?_, fun z => ?_⟩
  · rw [PiLp.inner_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun s _ => h.inner_im _ (hx s) _ (hy s)
  · choose x hx y hy e using fun s => h.exists_decomp (z s)
    refine ⟨WithLp.toLp 2 x, hx, WithLp.toLp 2 y, hy, ?_⟩
    ext s
    exact e s

end PowR

namespace Construction

/-- A stage together with a real subspace $`K_{n,\mathbb R}` of $`K_n`, invariant under $`t_n`. -/
structure RStage where
  s : Stage
  KR : Submodule ℝ s.K
  real : IsRealForm KR
  t_mem : ∀ x ∈ KR, s.t x ∈ KR

variable (c : ℝ) (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ)

/-- A link between real stages, with $`K_{n+1,\mathbb R} = K_{n,\mathbb R}^{D_{n+1}}`. -/
structure RLink (n : ℕ) (a r : RStage) where
  link : Link c b n a.s r.s
  slots_mem : ∀ v, v ∈ r.KR ↔ ∀ i, link.slots v i ∈ a.KR

variable {c b}

/-- Proof of Lemma 5.4, one stage, with the real companion step (same choices as
{name}`exists_next`). -/
theorem exists_next_real (hstep : HasStepReal c) (hc : 2 ≤ c) (hb : ∀ l l', 0 < b l l')
    (a : RStage) (n : ℕ) : Nonempty (Σ r : RStage, RLink c b n a r) := by
  have hL := one_le_L a.s.t
  have hσ := a.s.σ_pos
  have hμ := a.s.μmin_pos
  have hcL : 0 < c * L a.s.t := by nlinarith
  set τ' : ℝ := min (min (a.s.σ / 2) (b a.s.blocks a.s.nums))
    (if n = 0 then a.s.σ / 2 else (1 / 2) ^ (n + 3) * a.s.μmin / (c * L a.s.t)) with hτ'
  have hτ'0 : 0 < τ' := by
    refine lt_min (lt_min (by positivity) (hb _ _)) ?_
    split_ifs <;> positivity
  have hτ'1 : τ' ≤ a.s.σ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ'2 : τ' ≤ b a.s.blocks a.s.nums := (min_le_left _ _).trans (min_le_right _ _)
  have hτ'3 : 1 ≤ n → c * L a.s.t * τ' ≤ (1 / 2) ^ (n + 3) * a.s.μmin := by
    intro hn
    have h0 : τ' ≤ (if n = 0 then a.s.σ / 2 else (1 / 2) ^ (n + 3) * a.s.μmin / (c * L a.s.t)) :=
      min_le_right _ _
    rw [if_neg (by omega), le_div_iff₀ hcL] at h0
    linarith
  have hn : τ' ≤ 1 - ‖a.s.t‖ := by linarith [a.s.norm_t]
  -- the real step gives `D` and `R`
  obtain ⟨D, R, ⟨hD1, hD2, hR⟩, hreal⟩ :=
    hstep a.s.K a.s.t a.s.block a.s.dim_pos a.KR a.real a.t_mem τ' hτ'0 hn
  have hR1 : 0 < ‖R‖ + 1 := by positivity
  set ε : ℝ := τ' / (‖R‖ + 1) with hε
  have hε0 : 0 < ε := div_pos hτ'0 hR1
  have hεR : ε * ‖R‖ ≤ τ' := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ hR1]
    nlinarith [norm_nonneg R]
  obtain ⟨hblock, μ', hμ', ⟨ha, hS1⟩, hreach, hsplit⟩ := hR ε hε0 hεR
  have hdim := a.s.dim_pos
  have hfin : finrank ℂ (Pw (D - 1) a.s.K) = finrank ℂ a.s.K * (D - 1 + 1) := finrank_Pw
  let s : Stage :=
    { K := Pw (D - 1) a.s.K, t := Seps a.s.t R ε
      block := by rw [hfin]; exact hblock
      dim_pos := by rw [hfin]; nlinarith
      σ := τ', μ := μ', Γ := c * L a.s.t * τ'
      μmin := if n = 0 then μ' else min a.s.μmin μ'
      σ_pos := hτ'0, μ_pos := hμ', Γ_pos := by positivity
      μmin_pos := by split_ifs; exacts [hμ', lt_min hμ hμ']
      μmin_le := by split_ifs; exacts [le_rfl, min_le_right _ _]
      norm_t := by
        have := norm_le_norm_add_norm_sub' (Seps a.s.t R ε) (IspMinimal.lift (D - 1) a.s.t)
        have := norm_lift_le (d := D - 1) a.s.t
        linarith [a.s.norm_t]
      blocks := ⟨Pw (D - 1) a.s.K, Seps a.s.t R ε⟩ :: a.s.blocks
      nums := (τ', μ', c * L a.s.t * τ') :: a.s.nums }
  let r : RStage :=
    { s := s, KR := powR (D - 1) a.KR, real := isRealForm_powR _ a.real
      t_mem := fun v hv => hreal ε hε0 hεR v hv }
  exact ⟨⟨r,
    { link :=
        { D := D, three_le_D := by omega, slots := LinearIsometryEquiv.refl ℂ _
          σ_half := hτ'1, σ_le_b := hτ'2, Γ_eq := rfl, Γ_le := hτ'3, μmin_eq := rfl
          blocks_eq := rfl, nums_eq := rfl
          near := ha, reach := hreach, split := hsplit
          step := ⟨R, ε, ⟨hD1, hD2, hR⟩, hε0, hεR, fun _ => rfl⟩ }
      slots_mem := fun _ => Iff.rfl }⟩⟩

variable (hstep : HasStepReal c) (hc : 2 ≤ c) (hb : ∀ l l', 0 < b l l') (r0 : RStage)

/-- The real stages, by recursion with choice. -/
def rseq : ℕ → RStage
  | 0 => r0
  | n + 1 => (Classical.choice (exists_next_real hstep hc hb (rseq n) n)).1

/-- The links between consecutive real stages. -/
def rlink (n : ℕ) : RLink c b n (rseq hstep hc hb r0 n) (rseq hstep hc hb r0 (n + 1)) :=
  (Classical.choice (exists_next_real hstep hc hb (rseq hstep hc hb r0 n) n)).2

/-! The tower axioms, as in `Convex/TowerConstruction.lean` (copied, for the stages
`(rseq n).s`). -/

theorem rμmin_le_μ (k m : ℕ) (hk : 1 ≤ k) (h : k ≤ m) :
    (rseq hstep hc hb r0 m).s.μmin ≤ (rseq hstep hc hb r0 k).s.μ := by
  induction m, h using Nat.le_induction with
  | base => exact (rseq hstep hc hb r0 k).s.μmin_le
  | succ m hm ih =>
    rw [(rlink hstep hc hb r0 m).link.μmin_eq, if_neg (by omega)]
    exact (min_le_left _ _).trans ih

theorem rΓ_le (n k : ℕ) :
    (rseq hstep hc hb r0 (n + 2 + k)).s.Γ ≤ (1 / 2) ^ (k + 4) * (rseq hstep hc hb r0 (n + 1)).s.μ := by
  have h := (rlink hstep hc hb r0 (n + 1 + k)).link.Γ_le (by omega)
  rw [show n + 1 + k + 1 = n + 2 + k by ring] at h
  refine h.trans ?_
  have h1 := rμmin_le_μ hstep hc hb r0 (n + 1) (n + 1 + k) (by omega) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (n + 1 + k + 3) ≤ (1 / 2) ^ (k + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact mul_le_mul h2 h1 (rseq hstep hc hb r0 _).s.μmin_pos.le (by positivity)

/-- The tower produced by the real construction. -/
def rtower : Tower where
  K := fun n => (rseq hstep hc hb r0 n).s.K
  t := fun n => (rseq hstep hc hb r0 n).s.t
  block := fun n => (rseq hstep hc hb r0 n).s.block
  dim_pos := (rseq hstep hc hb r0 0).s.dim_pos
  norm_t := fun n => by
    linarith [(rseq hstep hc hb r0 n).s.norm_t, (rseq hstep hc hb r0 n).s.σ_pos]
  D := fun n => match n with
    | 0 => 3
    | n + 1 => (rlink hstep hc hb r0 n).link.D
  three_le_D := fun n => (rlink hstep hc hb r0 n).link.three_le_D
  slots := fun n => (rlink hstep hc hb r0 n).link.slots
  τ := fun n => (rseq hstep hc hb r0 n).s.σ
  μ := fun n => (rseq hstep hc hb r0 n).s.μ
  Γ := fun n => (rseq hstep hc hb r0 n).s.Γ
  τ_pos := fun n => (rseq hstep hc hb r0 _).s.σ_pos
  μ_pos := fun n => (rseq hstep hc hb r0 _).s.μ_pos
  Γ_pos := fun n => (rseq hstep hc hb r0 _).s.Γ_pos
  near := fun n => (rlink hstep hc hb r0 n).link.near
  τ_half := fun n => (rlink hstep hc hb r0 (n + 1)).link.σ_half
  reach := fun n => (rlink hstep hc hb r0 n).link.reach
  split := fun n => (rlink hstep hc hb r0 n).link.split
  schedule := fun n => by
    rw [(rlink hstep hc hb r0 (n + 1)).link.Γ_eq]
    have h1 := one_le_L (rseq hstep hc hb r0 (n + 1)).s.t
    have h2 := (rseq hstep hc hb r0 (n + 2)).s.σ_pos
    nlinarith [mul_pos (by linarith : (0 : ℝ) < L (rseq hstep hc hb r0 (n + 1)).s.t) h2]
  sum_Γ := fun n k => by
    have hμ := (rseq hstep hc hb r0 (n + 1)).s.μ_pos
    have key : ∑ j ∈ Finset.range k, (rseq hstep hc hb r0 (n + 2 + j)).s.Γ ≤
        (rseq hstep hc hb r0 (n + 1)).s.μ * (1 / 8 - (1 / 2) ^ (k + 3)) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have h := rΓ_le hstep hc hb r0 n k
        have e : (1 / 2 : ℝ) ^ (k + 3) = 2 * (1 / 2) ^ (k + 4) := by ring
        have e' : (1 / 2 : ℝ) ^ (k + 1 + 3) = (1 / 2) ^ (k + 4) := by ring
        rw [e'] ; rw [e] at ih
        nlinarith
    have : (0 : ℝ) < (1 / 2) ^ (k + 3) := by positivity
    nlinarith

/-- The real structure of {name}`rtower`: $`K_{n,\mathbb R}` from the real stages. -/
def rtowerReal : (rtower hstep hc hb r0).RealStr where
  KR n := (rseq hstep hc hb r0 n).KR
  isRealForm n := (rseq hstep hc hb r0 n).real
  t_mem n := (rseq hstep hc hb r0 n).t_mem
  slots_mem n v := (rlink hstep hc hb r0 n).slots_mem v

theorem rblocks_eq (h0 : r0.s.blocks = [⟨r0.s.K, r0.s.t⟩]) (n : ℕ) :
    (rtower hstep hc hb r0).blocks n = (rseq hstep hc hb r0 n).s.blocks := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [(rlink hstep hc hb r0 n).link.blocks_eq, ← ih]
    rfl

theorem rnums_eq (h0 : r0.s.nums = []) (n : ℕ) :
    (rtower hstep hc hb r0).nums n = (rseq hstep hc hb r0 n).s.nums := by
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    rw [(rlink hstep hc hb r0 n).link.nums_eq, ← ih]
    rfl

end Construction

open Construction in
/-- Lemma 5.4, real case, for a real step with constant $`c \ge 2`: if $`(K_0, t_0)` is a real
block, with real subspace $`K_\mathbb{R}`, with $`\|t_0\| < 1`, and the real companion step is used,
then the tower of Lemma 5.4 is real, with real subspace $`K_\mathbb{R}` at level $`0`;
(i)–(iii) hold as in {name}`lem_construction`. -/
theorem lem_construction_real {c : ℝ} (hc : 2 ≤ c) (hstep : HasStepReal c)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1)
    (KR : Submodule ℝ K0) (hKR : IsRealForm KR) (htR : ∀ x ∈ KR, t0 x ∈ KR)
    (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ) (hb : ∀ l l', 0 < b l l') :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ (∃ R : P.RealStr, HEq (R.KR 0) KR) ∧ ∀ n,
      P.τ (n + 1) ≤ b (P.blocks n) (P.nums n) ∧
      (∃ (R : Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) (ε : ℝ),
        IsStep c (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧ 0 < ε ∧ ε * ‖R‖ ≤ P.τ (n + 1) ∧
        ∀ v, P.slots n (P.t (n + 1) v) = Seps (P.t n) R ε (P.slots n v)) ∧
      P.Γ (n + 1) = c * L (P.t n) * P.τ (n + 1) := by
  let r0 : RStage := ⟨base t0 h0 hd0 hn0, KR, hKR, htR⟩
  refine ⟨rtower hstep hc hb r0, rfl, ⟨rtowerReal hstep hc hb r0, HEq.rfl⟩, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [rblocks_eq hstep hc hb _ rfl, rnums_eq hstep hc hb _ rfl]
    exact (rlink hstep hc hb _ n).link.σ_le_b
  · exact (rlink hstep hc hb _ n).link.step
  · exact (rlink hstep hc hb _ n).link.Γ_eq

/-- Lemma 5.4, last assertion, real case: a real block $`(K_0, t_0)`, with real subspace
$`K_\mathbb{R}`, and with $`\|t_0\| < 1` is the initial block of a real tower satisfying (T5) and
(T6), with real subspace $`K_\mathbb{R}` at level $`0`. Uses the real companion step with
$`c_{\mathrm{step}} = 7` ({name (full := ConvexISP.prop_step_real)}`prop_step_real`, cited). -/
theorem exists_real_tower_T5_T6
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1)
    (KR : Submodule ℝ K0) (hKR : IsRealForm KR) (htR : ∀ x ∈ KR, t0 x ∈ KR) :
    ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ (∃ R : P.RealStr, HEq (R.KR 0) KR) ∧ P.T5 ∧ P.T6 := by
  obtain ⟨P, hP0, hR, hP⟩ := lem_construction_real (by norm_num) hasStepReal_7 t0 h0 hd0 hn0 KR hKR
    htR bT56 bT56_pos
  -- from here on as in `exists_tower_T5_T6`
  have key : ∀ n, P.τ (n + 1) ≤ min ((2 : ℝ)⁻¹ ^ (n * P.d n) / (2 * (P.d n : ℝ) + 1))
      (Real.exp (-(2 * n * (P.d n : ℝ) ^ 2))) := by
    intro n
    have h := (hP n).1
    cases n with
    | zero => simpa [Tower.blocks, Tower.blk, bT56, Tower.d] using h
    | succ n =>
      simpa [Tower.blocks, Tower.blk, bT56, Tower.d, Tower.length_blocks] using h
  refine ⟨P, hP0, hR, fun n => ?_, fun n _ => (key n).trans (min_le_right _ _)⟩
  have h := (key n).trans (min_le_left _ _)
  have hd : (1 : ℝ) ≤ P.d n := by exact_mod_cast P.d_pos n
  have hpos : (0 : ℝ) < 2 * (P.d n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos] at h
  have := P.τ_pos n
  nlinarith

open Construction in
/-- Construction of towers. Let $`(K_0, t_0)` be a block with $`\|t_0\| < 1`. For every
$`n \ge 0` let a positive number $`b_n` be given, which depends only on the blocks $`(K_m, t_m)` and
the numbers $`\tau_m, \mu_m, \Gamma_m` with $`m \le n`. Then there is a tower with initial block
$`(K_0, t_0)` such that for every $`n \ge 0`:
(i) $`\tau_{n+1} \le b_n`;
(ii) $`(K_{n+1}, t_{n+1}) = (K_n^D, S_\varepsilon)`, where $`D` and $`S_\varepsilon` are given by
Proposition 5.3, applied to $`(K_n, t_n)` with $`\tau = \tau_{n+1}` and some admissible
$`\varepsilon = \varepsilon_{n+1}`;
(iii) $`\Gamma_{n+1} = c_{\mathrm{step}} L(t_n)\tau_{n+1}`.
If $`(K_0, t_0)` is real and the real companion step is used, the tower is real. In particular,
there are towers satisfying (T5) and (T6), real or not.

Here the step is a hypothesis with any constant $`c_{\mathrm{step}} \ge 2`. -/
@[blueprint "lem:construction"]
theorem construction {c : ℝ} (hc : 2 ≤ c)
    {K0 : Type} [NormedAddCommGroup K0] [InnerProductSpace ℂ K0] [FiniteDimensional ℂ K0]
    (t0 : K0 →L[ℂ] K0) (h0 : IsBlock t0 (finrank ℂ K0)) (hd0 : 1 ≤ finrank ℂ K0) (hn0 : ‖t0‖ < 1)
    (b : List Blk → List (ℝ × ℝ × ℝ) → ℝ) (hb : ∀ l l', 0 < b l l') :
    (HasStep c → ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ ∀ n,
      P.τ (n + 1) ≤ b (P.blocks n) (P.nums n) ∧
      (∃ (R : Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) (ε : ℝ),
        IsStep c (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧ 0 < ε ∧ ε * ‖R‖ ≤ P.τ (n + 1) ∧
        ∀ v, P.slots n (P.t (n + 1) v) = Seps (P.t n) R ε (P.slots n v)) ∧
      P.Γ (n + 1) = c * L (P.t n) * P.τ (n + 1)) ∧
    (HasStepReal c → ∀ KR : Submodule ℝ K0, IsRealForm KR → (∀ x ∈ KR, t0 x ∈ KR) →
      ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ (∃ R : P.RealStr, HEq (R.KR 0) KR) ∧ ∀ n,
      P.τ (n + 1) ≤ b (P.blocks n) (P.nums n) ∧
      (∃ (R : Pw (P.D (n + 1) - 1) (P.K n) →L[ℂ] Pw (P.D (n + 1) - 1) (P.K n)) (ε : ℝ),
        IsStep c (P.t n) (P.τ (n + 1)) (P.D (n + 1)) R ∧ 0 < ε ∧ ε * ‖R‖ ≤ P.τ (n + 1) ∧
        ∀ v, P.slots n (P.t (n + 1) v) = Seps (P.t n) R ε (P.slots n v)) ∧
      P.Γ (n + 1) = c * L (P.t n) * P.τ (n + 1)) ∧
    (∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ P.T5 ∧ P.T6) ∧
    (∀ KR : Submodule ℝ K0, IsRealForm KR → (∀ x ∈ KR, t0 x ∈ KR) →
      ∃ P : Tower, P.blk 0 = ⟨K0, t0⟩ ∧ (∃ R : P.RealStr, HEq (R.KR 0) KR) ∧ P.T5 ∧ P.T6) :=
  ⟨fun hstep => lem_construction hc hstep t0 h0 hd0 hn0 b hb,
    fun hstep KR hKR htR => lem_construction_real hc hstep t0 h0 hd0 hn0 KR hKR htR b hb,
    exists_tower_T5_T6 t0 h0 hd0 hn0,
    fun KR hKR htR => exists_real_tower_T5_T6 t0 h0 hd0 hn0 KR hKR htR⟩

end ConvexISP
