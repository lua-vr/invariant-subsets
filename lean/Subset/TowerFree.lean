/-
Towers with the free choices of §5.b (`sec:schedule`) of `subset.tex` exposed.

`Subset.exists_tower` does not expose the free choices listed at the end of §5.b. `exists_tower_free'`
re-runs the recursion with them (`Construction.Free`):
* upper bounds for `η_{n+1}` and for `‖T_{n+1} − D_n‖₁`, which may depend on `n`, on the blocks
  `(K_j, T_j)` at the levels `j ≤ n`, and (for the trace norm) on the sum `a_1 + ⋯ + a_{n+1}` of the rank
  bounds;
* at a conversion level, a divisor `cdiv n` of `c_n` and a lower bound `cmin n d_n` of `c_n`.
It also records summands of `D_n` which the abstract property (T1) hides (`GapShift`): at a conversion
level the truncated shift of weight `ρ_n` and length `c_n − d_n` carried by the gap of row 1 of the grid
(`Tower.HasGapShift`; used in the proof of Proposition 6.1, `prop:spectrum`), and at a separation level
the summands `F_k`, `1 ≤ k < d_n`.
-/

import Subset.TowerExists
import Subset.TheoremA

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

/-- A truncated shift of weight `ρ` and length `l` which is an orthogonal summand of `D` (a reducing
subspace), orthogonal to the range of `V`: orthonormal vectors `f_0, …, f_{l-1}` with
`D f_i = ρ f_{i+1}` (`i < l − 1`), `D f_{l-1} = 0`, `D† f_i = ρ f_{i-1}` (`i > 0`), `D† f_0 = 0`. -/
def GapShift {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : K →ₗᵢ[ℂ] E) (D : E →L[ℂ] E) (ρ : ℝ) (l : ℕ) : Prop :=
  ∃ f : Fin l → E, Orthonormal ℂ f ∧ (∀ i v, ⟪V v, f i⟫_ℂ = 0) ∧
    (∀ i : Fin l, D (f i) = if h : (i : ℕ) + 1 < l then (ρ : ℂ) • f ⟨i + 1, h⟩ else 0) ∧
    (∀ i : Fin l, adjoint D (f i) =
      if h : 0 < (i : ℕ) then (ρ : ℂ) • f ⟨i - 1, by omega⟩ else 0)

/-- At the conversion level `n`, `D_n` has the truncated shift of weight `ρ_n` and length `c_n − d_n` as
an orthogonal summand, orthogonal to `V_n K_n` (the gap of row 1 of the grid; `prop:conversion`(a)). -/
def Tower.HasGapShift (𝔗 : Tower) (n : ℕ) : Prop :=
  GapShift (𝔗.V n) (𝔗.D n) (𝔗.ρ n) (𝔗.c n - 𝔗.d n)

/-- A summand of an orthogonal sum of truncated shifts on `Mᗮ`, where `M` is invariant under `A` and
contains the range of `V`, is a `GapShift`. -/
theorem IsTruncShifts.gapShift {K E : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →L[ℂ] E} {M : Submodule ℂ E} {ι : Type} {len : ι → ℕ} {w : ι → ℝ}
    (h : IsTruncShifts A M len w) (hAM : ∀ x ∈ M, A x ∈ M) (V : K →ₗᵢ[ℂ] E)
    (hV : ∀ v, V v ∈ M) (i : ι) : GapShift V A (w i) (len i) := by
  classical
  obtain ⟨f, hf, hspan, hA⟩ := h
  have hfM : ∀ a, f a ∈ Mᗮ := fun a => hspan ▸ Submodule.subset_span ⟨a, rfl⟩
  have hite := orthonormal_iff_ite.1 hf
  let g : Fin (len i) → E := fun j => f ⟨i, j⟩
  have hg : ∀ j : Fin (len i), A (g j) =
      if h : (j : ℕ) + 1 < len i then ((w i : ℝ) : ℂ) • g ⟨j + 1, h⟩ else 0 :=
    fun j => hA i j
  have hgg : ∀ a b : Fin (len i), ⟪g a, g b⟫_ℂ = if a = b then 1 else 0 := fun a b => by
    change ⟪f ⟨i, a⟩, f ⟨i, b⟩⟫_ℂ = _
    rw [hite]
    congr 1
    exact propext ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => by rw [h]⟩
  refine ⟨g, orthonormal_iff_ite.2 hgg, ?_, hg, ?_⟩
  · intro j v
    exact (hfM _) (V v) (hV v)
  · intro j
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    set tg : E := if h : 0 < (j : ℕ) then
      ((w i : ℝ) : ℂ) • g ⟨j - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ else 0
      with htg
    have htgM : tg ∈ Mᗮ := by
      rw [htg]
      split_ifs
      · exact Submodule.smul_mem _ _ (hfM _)
      · exact Submodule.zero_mem _
    have key : ∀ j' : Fin (len i), ⟪A (g j'), g j⟫_ℂ = ⟪g j', tg⟫_ℂ := by
      intro j'
      rw [hg, htg]
      have hj := j.2
      by_cases h1 : (j' : ℕ) + 1 < len i <;> by_cases h2 : 0 < (j : ℕ)
      · rw [dif_pos h1, dif_pos h2, inner_smul_left, inner_smul_right, hgg, hgg,
          Complex.conj_ofReal]
        congr 2
        simp only [Fin.ext_iff, eq_iff_iff]
        omega
      · rw [dif_pos h1, dif_neg h2, inner_smul_left, hgg, inner_zero_right, if_neg, mul_zero]
        simp only [Fin.ext_iff]
        omega
      · rw [dif_neg h1, dif_pos h2, inner_zero_left, inner_smul_right, hgg, if_neg, mul_zero]
        simp only [Fin.ext_iff]
        omega
      · rw [dif_neg h1, dif_neg h2, inner_zero_left, inner_zero_right]
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := M) y
    have e1 : ⟪A y1, g j⟫_ℂ = ⟪y1, tg⟫_ℂ := by
      rw [hfM _ _ (hAM y1 hy1), htgM _ hy1]
    have e2 : ⟪A y2, g j⟫_ℂ = ⟪y2, tg⟫_ℂ := by
      rw [← hspan] at hy2
      induction hy2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨i', j'⟩, rfl⟩ := hx
        by_cases hi : i' = i
        · subst hi
          exact key j'
        · have hne : ∀ (a : Fin _) (b : Fin (len i)), ⟪f ⟨i', a⟩, g b⟫_ℂ = 0 := fun a b => by
            rw [hite, if_neg]
            intro h
            exact hi (congrArg Sigma.fst h)
          rw [hA, htg]
          split_ifs
          · rw [inner_smul_left, inner_smul_right, hne, hne, mul_zero, mul_zero]
          · rw [inner_smul_left, hne, mul_zero, inner_zero_right]
          · rw [inner_zero_left, inner_smul_right, hne, mul_zero]
          · rw [inner_zero_left, inner_zero_right]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
      | smul a x _ hx => rw [map_smul, inner_smul_left, inner_smul_left, hx]
    rw [map_add, inner_add_left, inner_add_left, e1, e2]

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- `prop:conversion`(a): the gap of the first row carries a truncated shift of weight `ρ` and length
`c − d` which reduces `D`. -/
theorem ConvOut.gapShift {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ η ξ : ℝ} {m c : ℕ}
    (O : ConvOut t e q ϑ τ η ξ m c) :
    GapShift O.J O.D (rho τ (finrank ℂ K)) (c - finrank ℂ K) :=
  O.shifts.gapShift (by
    rintro _ ⟨v, rfl⟩
    exact ⟨t v, (DFunLike.congr_fun O.D_J v).symm⟩) O.J (fun v => ⟨v, rfl⟩) (Sum.inr 0)

/-- `prop:sep-step`(a): for `1 ≤ k < d`, `D` has a summand unitarily equivalent to `F_k` (the truncated
shift of weight `1` and length `k`), orthogonal to the range of `V`. -/
theorem SepOut.gapShift_F {t : K →L[ℂ] K} {e : K} {τ η lam ξ : ℝ} (O : SepOut t e τ η lam ξ)
    (k : ℕ) (hk : 1 ≤ k) (hkd : k < finrank ℂ K) : GapShift O.V O.D 1 k := by
  obtain ⟨i, hw, hlen⟩ := O.exists_F k hk hkd
  have hsh := O.shifts
  rw [← O.range_V_sup_range_Vt] at hsh
  have h := hsh.gapShift (by
    intro x hx
    obtain ⟨a, ⟨v, rfl⟩, b, ⟨v', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨t v, ?_⟩)
      (Submodule.mem_sup_right ⟨t v', ?_⟩)
    · exact (DFunLike.congr_fun O.D_V v).symm
    · exact (DFunLike.congr_fun O.D_Vt v').symm) O.V
    (fun v => Submodule.mem_sup_left ⟨v, rfl⟩) i
  rwa [hw, hlen] at h

theorem dnorm_one : dnorm (1 : ℂ[X]) = 1 := by
  have : (fun z : ℂ => ‖(1 : ℂ[X]).eval z‖) '' Metric.closedBall (0 : ℂ) 1 = {1} := by
    ext r
    simp only [eval_one, norm_one, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
  rw [dnorm, this, csSup_singleton]

namespace Construction

/-- The free choices of §5.b (`sec:schedule`) which the later sections use.
* `ηb n` and `ηZ j n (K_j, T_j)` (`j ≤ n`): upper bounds for `η_{n+1}`; the second kind are numbers
  determined by the blocks at the levels `j ≤ n`;
* `ξb n A_{n+1}` and `ξZ j n (K_j, T_j)` (`j ≤ n`): upper bounds for `‖T_{n+1} − D_n‖₁`, where
  `A_{n+1} = a_1 + ⋯ + a_{n+1}` is the sum of the rank bounds (`a_{n+1} = 4 d_n − 1` at a separation
  step, `2m + 1` at a conversion step: known before `ξ_{n+1}` is chosen);
* `cdiv n`: a divisor of `c_n`; `cmin n d_n`: a lower bound for `c_n`. -/
structure Free where
  ηb : ℕ → ℝ
  ξb : ℕ → ℕ → ℝ
  ηZ : ∀ (_j _n : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K], (K →L[ℂ] K) → ℝ
  ξZ : ∀ (_j _n : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K], (K →L[ℂ] K) → ℝ
  cdiv : ℕ → ℕ
  cmin : ℕ → ℕ → ℕ
  ηb_pos : ∀ n, 0 < ηb n
  ξb_pos : ∀ n A, 0 < ξb n A
  ηZ_pos : ∀ (j n : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K), 0 < ηZ j n K t
  ξZ_pos : ∀ (j n : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (t : K →L[ℂ] K), 0 < ξZ j n K t
  cdiv_pos : ∀ n, 0 < cdiv n

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- A level together with the quantities accumulated over the levels `≤ n`: the sum `A_n` of the rank
bounds and the running minima `ηacc n' = min_{j ≤ n} ηZ j n' (K_j, T_j)`, `ξacc` likewise. -/
structure XLevel (n : ℕ) where
  lev : Level n
  A : ℕ
  ηacc : ℕ → ℝ
  ξacc : ℕ → ℝ
  ηacc_pos : ∀ m, 0 < ηacc m
  ξacc_pos : ∀ m, 0 < ξacc m

/-- The additional properties of a step obtained from the free choices (`rk` is the rank bound
`a_{n+1}`). -/
structure Link.Extra (F : Free) {n : ℕ} (a : XLevel n) {b : Level (n + 1)}
    (L : Link τ tgt ϑ n a.lev b) (rk : ℕ) : Prop where
  rank_le : finrank ℂ (LinearMap.range ((b.t - L.D : b.K →L[ℂ] b.K) : b.K →ₗ[ℂ] b.K)) ≤ rk
  rk_sep : n % 3 ≠ 2 → rk = 4 * finrank ℂ a.lev.K - 1
  η_le : L.η ≤ F.ηb n
  η_le_acc : L.η ≤ a.ηacc n
  trace : traceNorm (b.t - L.D) ≤ F.ξb n (a.A + rk)
  trace_acc : traceNorm (b.t - L.D) ≤ a.ξacc n
  c_dvd : n % 3 = 2 → F.cdiv n ∣ L.c
  c_ge : n % 3 = 2 → F.cmin n (finrank ℂ a.lev.K) ≤ L.c
  gap : n % 3 = 2 → GapShift L.V L.D (rho (τ n) (finrank ℂ a.lev.K)) (L.c - finrank ℂ a.lev.K)
  sepF : n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < finrank ℂ a.lev.K → GapShift L.V L.D 1 k

/-- A step with the additional properties obtained from the free choices. -/
structure XLink (τ : ℕ → ℝ) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ) (F : Free) (n : ℕ)
    (a : XLevel n) (b : XLevel (n + 1)) where
  L : Link τ tgt ϑ n a.lev b.lev
  /-- the rank bound `a_{n+1}` -/
  rk : ℕ
  A_eq : b.A = a.A + rk
  ηacc_eq : b.ηacc = fun m => min (a.ηacc m) (F.ηZ (n + 1) m b.lev.K b.lev.t)
  ξacc_eq : b.ξacc = fun m => min (a.ξacc m) (F.ξZ (n + 1) m b.lev.K b.lev.t)
  ex : L.Extra F a rk

/-- The next extended level, given the next level and the rank bound. -/
def XLevel.next (F : Free) {n : ℕ} (a : XLevel n) (b : Level (n + 1)) (rk : ℕ) : XLevel (n + 1) where
  lev := b
  A := a.A + rk
  ηacc := fun m => min (a.ηacc m) (F.ηZ (n + 1) m b.K b.t)
  ξacc := fun m => min (a.ξacc m) (F.ξZ (n + 1) m b.K b.t)
  ηacc_pos := fun m => lt_min (a.ηacc_pos m) (F.ηZ_pos _ _ _ _)
  ξacc_pos := fun m => lt_min (a.ξacc_pos m) (F.ξZ_pos _ _ _ _)

/-- A separation step with the free choices used (the proof of `exists_next_sep`, with `η_{n+1}` and
`ξ_{n+1}` below the prescribed bounds, and with the rank bound and the summands `F_k` recorded). -/
theorem exists_next_sep' (F : Free) {n : ℕ} (xa : XLevel n) (hn : n % 3 ≠ 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1) :
    Nonempty (Σ b : XLevel (n + 1), XLink τ tgt ϑ F n xa b) := by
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
  obtain ⟨O⟩ := exists_sepOut a.t a.e a.block (τ n) η lam ξ hτ0 hτ1 hη0 hη1 hlam2 hξ0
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
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk by
    obtain ⟨L, hL⟩ := h
    exact ⟨⟨xa.next F b rk, ⟨L, rk, rfl, rfl, rfl, hL⟩⟩⟩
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
      sepF := fun _ k hk hkd => O.gapShift_F k hk hkd }⟩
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

/-- A conversion step with the free choices used (the proof of `exists_next_conv`): `η_{n+1}` and then
`ξ_{n+1}` below the prescribed bounds (the second after `m`, hence the rank bound `2m + 1`, is known),
`γ = γ₀`, and a row length `c_n` divisible by `cdiv n` with `c_n ≥ cmin n d_n`. -/
theorem exists_next_conv' (F : Free) {n : ℕ} (xa : XLevel n) (hn : n % 3 = 2) (hτ0 : 0 < τ n)
    (hτ1 : τ n ≤ 1)
    (hϑ : max 1 (dnorm (tgt n (finrank ℂ xa.lev.K))) < ϑ n (finrank ℂ xa.lev.K)) :
    Nonempty (Σ b : XLevel (n + 1), XLink τ tgt ϑ F n xa b) := by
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
  obtain ⟨Γ, -, -, m, hm, h⟩ := exists_convOut a.t a.e a.block q (ϑ n d) (τ n) η hϑ hτ0 hτ1 hη0 hη1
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
  obtain ⟨O⟩ := h γ₀ hγ₀ le_rfl c hc1 hc2
  have hdc : d < c := lt_of_le_of_lt (Nat.le_add_right _ _) hc1
  let b : Level (n + 1) :=
    { K := O.E, t := O.S, e := O.J a.e, θ := a.θ, μbar := a.μbar
      block := O.block
      θ_pos := hθ
      θ_le := a.θ_le
      μbar_pos := a.μbar_pos
      θ_small := fun h' => by omega }
  suffices h : ∃ L : Link τ tgt ϑ n xa.lev b, L.Extra F xa rk by
    obtain ⟨L, hL⟩ := h
    exact ⟨⟨xa.next F b rk, ⟨L, rk, rfl, rfl, rfl, hL⟩⟩⟩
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
      sepF := fun h' => absurd hn h' }⟩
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

theorem exists_next' (H : Hyps τ tgt ϑ) (F : Free) {n : ℕ} (a : XLevel n) :
    Nonempty (Σ b : XLevel (n + 1), XLink τ tgt ϑ F n a b) := by
  by_cases hn : n % 3 = 2
  · exact exists_next_conv' F a hn (H.τ_pos n) (H.τ_le n) (H.ϑ_gt n _ hn a.lev.block.finrank_pos)
  · exact exists_next_sep' F a hn (H.τ_pos n) (H.τ_le n)

/-- The base extended level. -/
def baseXLevel (F : Free) : XLevel 0 where
  lev := baseLevel
  A := 0
  ηacc := fun m => F.ηZ 0 m baseLevel.K baseLevel.t
  ξacc := fun m => F.ξZ 0 m baseLevel.K baseLevel.t
  ηacc_pos := fun _ => F.ηZ_pos _ _ _ _
  ξacc_pos := fun _ => F.ξZ_pos _ _ _ _

/-- The extended levels of the recursion with the free choices `F`. -/
def xlevelSeq (H : Hyps τ tgt ϑ) (F : Free) : (n : ℕ) → XLevel n
  | 0 => baseXLevel F
  | n + 1 => (Classical.choice (exists_next' H F (xlevelSeq H F n))).1

/-- The extended links. -/
def xlinkSeq (H : Hyps τ tgt ϑ) (F : Free) (n : ℕ) :
    XLink τ tgt ϑ F n (xlevelSeq H F n) (xlevelSeq H F (n + 1)) :=
  (Classical.choice (exists_next' H F (xlevelSeq H F n))).2

/-- The levels of the recursion with the free choices `F`. -/
def levelSeq' (H : Hyps τ tgt ϑ) (F : Free) (n : ℕ) : Level n := (xlevelSeq H F n).lev

/-- The links between consecutive levels. -/
def linkSeq' (H : Hyps τ tgt ϑ) (F : Free) (n : ℕ) :
    Link τ tgt ϑ n (levelSeq' H F n) (levelSeq' H F (n + 1)) := (xlinkSeq H F n).L

def ηseq' (H : Hyps τ tgt ϑ) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq' H F n).η

def νseq' (H : Hyps τ tgt ϑ) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq' H F n).ν

def μseq' (H : Hyps τ tgt ϑ) (F : Free) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq' H F n).μ

def Piseq' (H : Hyps τ tgt ϑ) (F : Free) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max ‖aeval (levelSeq' H F n).t (tgt n (finrank ℂ (levelSeq' H F n).K))‖
      (ϑ n (finrank ℂ (levelSeq' H F n).K)) + (linkSeq' H F n).η

/-- The rank bounds `a_n` (`n ≥ 1`). -/
def rkseq (H : Hyps τ tgt ϑ) (F : Free) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (xlinkSeq H F n).rk

theorem A_eq_sum (H : Hyps τ tgt ϑ) (F : Free) (n : ℕ) :
    (xlevelSeq H F n).A = ∑ i ∈ Finset.range n, rkseq H F (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(xlinkSeq H F n).A_eq, ih, Finset.sum_range_succ]; rfl

theorem ηacc_le (H : Hyps τ tgt ϑ) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeq H F n).ηacc m ≤ F.ηZ j m (levelSeq' H F j).K (levelSeq' H F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeq H F j).ηacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeq H F n).ηacc_eq]; exact (min_le_left _ _).trans ih

theorem ξacc_le (H : Hyps τ tgt ϑ) (F : Free) (j n : ℕ) (h : j ≤ n) (m : ℕ) :
    (xlevelSeq H F n).ξacc m ≤ F.ξZ j m (levelSeq' H F j).K (levelSeq' H F j).t := by
  induction n, h using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(xlinkSeq H F j).ξacc_eq]; exact min_le_right _ _
  | succ n _ ih => rw [(xlinkSeq H F n).ξacc_eq]; exact (min_le_left _ _).trans ih

theorem μbar_le_μ' (H : Hyps τ tgt ϑ) (F : Free) (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeq' H F (n + 1)).μbar ≤ (linkSeq' H F k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeq' H F k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeq' H F (n + 1)).μbar_le).trans ih

theorem sum_ν_le' (H : Hyps τ tgt ϑ) (F : Free) (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq' H F j ≤ μseq' H F (n₀ + 1) / 4 := by
  have hμ : 0 < μseq' H F (n₀ + 1) := (linkSeq' H F n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq' H F j ≤
        μseq' H F (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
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
        have h1 : νseq' H F (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeq' H F j).μbar :=
          (linkSeq' H F j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeq' H F (i + 1)).μbar ≤ μseq' H F (n₀ + 1) :=
          μbar_le_μ' H F n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeq' H F (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseq' H F (n₀ + 1) :=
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

/-- The tower built by the recursion with the free choices `F`. -/
def tower' (H : Hyps τ tgt ϑ) (F : Free) : Tower where
  K := fun n => (levelSeq' H F n).K
  nacg := fun n => (levelSeq' H F n).nacg
  ips := fun n => (levelSeq' H F n).ips
  fd := fun n => (levelSeq' H F n).fd
  T := fun n => (levelSeq' H F n).t
  e := fun n => (levelSeq' H F n).e
  V := fun n => (linkSeq' H F n).V
  D := fun n => (linkSeq' H F n).D
  Wp := fun n => (linkSeq' H F n).Wp
  Wm := fun n => (linkSeq' H F n).Wm
  τ := τ
  η := ηseq' H F
  θ := fun n => (levelSeq' H F n).θ
  ν := νseq' H F
  μ := μseq' H F
  q := fun n => tgt n (finrank ℂ (levelSeq' H F n).K)
  c := fun n => (linkSeq' H F n).c
  η' := ηseq' H F
  Pi := Piseq' H F
  block := fun n => (levelSeq' H F n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  η_pos := fun n => (linkSeq' H F n).η_pos
  η_le := fun n => (linkSeq' H F n).η_le
  θ_pos := fun n => (levelSeq' H F n).θ_pos
  θ_le := fun n => (levelSeq' H F n).θ_le
  ν_pos := fun n => (linkSeq' H F n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq' H F n).μ_pos
  q_deg := fun n hn => H.deg n _ hn (levelSeq' H F n).block.finrank_pos
  D_V := fun n => (linkSeq' H F n).D_V
  Dadj_V := fun n => (linkSeq' H F n).Dadj_V
  shifts_sep := fun n => (linkSeq' H F n).shifts_sep
  shifts_conv := fun n => (linkSeq' H F n).shifts_conv
  low_diff := fun n => (linkSeq' H F n).low_diff
  Wp_V := fun n => (linkSeq' H F n).Wp_V
  Wm_V := fun n => (linkSeq' H F n).Wm_V
  pyth := fun n => (linkSeq' H F n).pyth
  split := fun n => (linkSeq' H F n).split
  sum_ν_le := sum_ν_le' H F
  reach := fun n => (linkSeq' H F n).reach
  c_lt := fun n => (linkSeq' H F n).c_lt
  conv := fun n => (linkSeq' H F n).conv
  conv_adj := fun n => (linkSeq' H F n).conv_adj
  conv_norm := fun n => (linkSeq' H F n).conv_norm
  two_mul_d_le := fun n => (linkSeq' H F n).two_mul

end Construction

/-- Existence of towers with the free choices of §5.b (`sec:schedule`), in the form used by §6–§8
(a stronger form of `exists_tower`). Given upper bounds `ηb n`, `ηZ j n (K_j, T_j)` (`j ≤ n`) for
`η_{n+1}`, upper bounds `ξb n A_{n+1}`, `ξZ j n (K_j, T_j)` (`j ≤ n`) for `‖T_{n+1} − D_n‖₁`, divisors
`cdiv n` and lower bounds `cmin n d_n` for `c_n`: there is a tower as in `exists_tower` with, in addition,
* `η_{n+1} ≤ ηb n` and `η_{n+1} ≤ ηZ j n (K_j, T_j)` for `j ≤ n`;
* rank bounds `a_{n+1} ≥ rank (T_{n+1} − D_n)`, with `a_{n+1} = 4 d_n − 1` at the separation levels
  (at a conversion level `a_{n+1} = 2m + 1`);
* `‖T_{n+1} − D_n‖₁ ≤ ξb n (a_1 + ⋯ + a_{n+1})` and `‖T_{n+1} − D_n‖₁ ≤ ξZ j n (K_j, T_j)` for `j ≤ n`;
* at the conversion levels `cdiv n ∣ c_n`, `cmin n d_n ≤ c_n`, and the gap shift of `D_n`;
* at the separation levels, for `1 ≤ k < d_n`, a summand of `D_n` unitarily equivalent to `F_k`,
  as `GapShift (V_n) (D_n) 1 k`. -/
theorem exists_tower_free' (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)
    (hdeg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d)
    (hϑ : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d)
    (F : Construction.Free) :
    ∃ 𝔗 : Tower, 𝔗.τ = τ ∧
      (∀ n, n % 3 = 2 →
        𝔗.q n = tgt n (𝔗.d n) ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧
        𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (ϑ n (𝔗.d n)) + 𝔗.η (n + 1)) ∧
      (∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, finrank ℂ (LinearMap.range ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
          𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n ∧ 𝔗.HasGapShift n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k) := by
  let H : Construction.Hyps τ tgt ϑ := ⟨hτ0, hτ1, hτ, hdeg, hϑ⟩
  refine ⟨Construction.tower' H F, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun n => (Construction.xlinkSeq H F n).ex.η_le,
    fun j n hjn => ((Construction.xlinkSeq H F n).ex.η_le_acc).trans
      (Construction.ηacc_le H F j n hjn n),
    ⟨Construction.rkseq H F, fun n => (Construction.xlinkSeq H F n).ex.rank_le,
      fun n hn => (Construction.xlinkSeq H F n).ex.rk_sep hn, fun n => ?_⟩,
    fun j n hjn => ((Construction.xlinkSeq H F n).ex.trace_acc).trans
      (Construction.ξacc_le H F j n hjn n),
    fun n hn => ⟨(Construction.xlinkSeq H F n).ex.c_dvd hn,
      (Construction.xlinkSeq H F n).ex.c_ge hn, (Construction.xlinkSeq H F n).ex.gap hn⟩,
    fun n hn => (Construction.xlinkSeq H F n).ex.sepF hn⟩
  rw [← Construction.A_eq_sum H F (n + 1), (Construction.xlinkSeq H F n).A_eq]
  exact (Construction.xlinkSeq H F n).ex.trace

/-- `exists_tower_free'` with bounds which depend only on `n`: in addition to `exists_tower`,
`η_{n+1} ≤ ηb n`, `‖T_{n+1} − D_n‖₁ ≤ ξb n`, and at the conversion levels `cdiv n ∣ c_n`,
`cmin n d_n ≤ c_n`, and the gap shift of `D_n` is recorded. -/
theorem exists_tower_free (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)
    (hdeg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d)
    (hϑ : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d)
    (ηb ξb : ℕ → ℝ) (cdiv : ℕ → ℕ) (cmin : ℕ → ℕ → ℕ) (hηb : ∀ n, 0 < ηb n)
    (hξb : ∀ n, 0 < ξb n) (hcdiv : ∀ n, 0 < cdiv n) :
    ∃ 𝔗 : Tower, 𝔗.τ = τ ∧
      (∀ n, n % 3 = 2 →
        𝔗.q n = tgt n (𝔗.d n) ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧
        𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (ϑ n (𝔗.d n)) + 𝔗.η (n + 1)) ∧
      (∀ n, 𝔗.η (n + 1) ≤ ηb n) ∧
      (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ ξb n) ∧
      (∀ n, n % 3 = 2 → cdiv n ∣ 𝔗.c n ∧ cmin n (𝔗.d n) ≤ 𝔗.c n ∧ 𝔗.HasGapShift n) := by
  obtain ⟨𝔗, h1, h2, h3, -, ⟨a, -, -, h4⟩, -, h5, -⟩ := exists_tower_free' τ hτ0 hτ1 hτ tgt ϑ hdeg hϑ
    { ηb := ηb, ξb := fun n _ => ξb n, ηZ := fun _ _ _ _ _ _ _ => 1, ξZ := fun _ _ _ _ _ _ _ => 1
      cdiv := cdiv, cmin := cmin, ηb_pos := hηb, ξb_pos := fun n _ => hξb n
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
      cdiv_pos := hcdiv }
  exact ⟨𝔗, h1, h2, h3, h4, h5⟩

end Subset
