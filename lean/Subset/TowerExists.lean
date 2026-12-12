/-
Existence of towers (`subset.tex`, §4.a–§4.b):

* `Subset.conv_split_of_low_comp` : the proof of `lem:conv-split`, tests across a conversion step;
* `Subset.exists_tower`       : the towers constructed in §4.b (`sec:schedule`) exist, for every
  non-increasing sequence `τ_n ∈ (0, 1]` and every rule for the targets.

The recursion (`Construction.Level`, `Construction.Link`, `Construction.exists_next`) follows
`Hyp/Construction.lean`. A level records the block `(K_n, T_n, e_n)`, `θ_n` and the running minimum
`μ̄_n`; a link records the data of the step and the properties (T1)–(T6) for it. The budget (4.1)
`eq:budget` is met by choosing `λ_n` and then `η_{n+1}`:
`ν_{n+1} ≤ 2^{-n-3} μ̄_n`, and `6 θ_{n+1} ≤ 2^{-n-4} μ̄_n` if `n ≡ 1 mod 3`.
-/

import Subset.Tower
import Subset.SepStep
import Subset.ConvStep
import Subset.SepLemmas
import Hyp.Poly

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

theorem adjoint_isometry_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (v : K) : adjoint J.toContinuousLinearMap (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

theorem norm_adjoint_isometry_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (x : E) : ‖adjoint J.toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h1 : ‖adjoint J.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adjoint J.toContinuousLinearMap).le_of_opNorm_le h1 x

theorem norm_conjIso_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (A : K →L[ℂ] K) : ‖conjIso J A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [conjIso_apply, LinearIsometry.norm_map]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (IspMinimal.norm_adj_le J x) (norm_nonneg _))

theorem conjIso_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (c : ℂ) (A : K →L[ℂ] K) :
    conjIso J (c • A) = c • conjIso J A := by
  ext x
  simp [conjIso_apply]

theorem conjIso_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : K →ₗᵢ[ℂ] E) (A B : K →L[ℂ] K) :
    conjIso J (A + B) = conjIso J A + conjIso J B := by
  ext x
  simp [conjIso_apply]

/-- The proof of Lemma 5.1 (`lem:conv-split`, tests across a conversion step), which uses only the
estimate (2.12) `eq:low-comp` with the single copy head `JK`. -/
theorem conv_split_of_low_comp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {t : K →L[ℂ] K} (J : K →ₗᵢ[ℂ] E) (S : E →L[ℂ] E) {τ η : ℝ}
    (hlow : ∀ p : ℂ[X], p.natDegree ≤ finrank ℂ K →
      ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (pp pm : ℂ[X]) (hpp : pp ∈ Tests t θ) (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests S θ,
      ‖aeval S g - (1 / 2 : ℂ) • conjIso J (aeval t pp + aeval t pm)‖ ≤ 2 * (1 + τ + η) * θ ∧
      2 * (1 + τ + η) * θ ≤ 6 * θ := by
  have hκ : 2 * (1 + τ + η) * θ ≤ 6 * θ := by nlinarith
  obtain ⟨hpp2, hppd, hppl, hppn⟩ := hpp
  obtain ⟨hpm2, hpmd, hpml, hpmn⟩ := hpm
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  -- p = (p₊ + p₋)/2
  set p : ℂ[X] := C (1 / 2 : ℂ) * (pp + pm) with hp
  have hpd : p.natDegree < finrank ℂ K :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt hppd hpmd))
  have hpl : l1 p ≤ θ := by
    rw [hp, Hyp.l1_C_mul, hhalf]
    have := Hyp.l1_add_le pp pm
    linarith
  have hpt : aeval t p = (1 / 2 : ℂ) • (aeval t pp + aeval t pm) := by
    rw [hp, map_mul, aeval_C, map_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hptn : ‖aeval t p‖ ≤ 1 := by
    rw [hpt, norm_smul, hhalf]
    have := norm_add_le (aeval t pp) (aeval t pm)
    linarith
  have hp2 : X ^ 2 ∣ p := Dvd.dvd.mul_left (dvd_add hpp2 hpm2) _
  have hκ0 : 0 ≤ 1 + τ + η := by linarith
  have hcomp : ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * θ :=
    (hlow p hpd.le).trans (mul_le_mul_of_nonneg_left hpl hκ0)
  have hpS : ‖aeval S p‖ ≤ 1 + (1 + τ + η) * θ := by
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (conjIso J (aeval t p))
    have h2 := (norm_conjIso_le J (aeval t p)).trans hptn
    linarith
  -- g = p / max{1, ‖p(S)‖}
  set M := max 1 ‖aeval S p‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hMinv : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hMinv0 : 0 < M⁻¹ := inv_pos.2 hM0
  have hnc : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hMinv0.le]
  set g : ℂ[X] := C ((M⁻¹ : ℝ) : ℂ) * p with hg
  have hgS : aeval S g = ((M⁻¹ : ℝ) : ℂ) • aeval S p := by
    rw [hg, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hfin : finrank ℂ K ≤ finrank ℂ E :=
    LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective
  have hpSM : ‖aeval S p‖ ≤ M := le_max_right _ _
  have hgmem : g ∈ Tests S θ := by
    refine ⟨Dvd.dvd.mul_left hp2 _, ?_, ?_, ?_⟩
    · exact ((natDegree_C_mul_le _ _).trans_lt hpd).trans_le hfin
    · rw [hg, Hyp.l1_C_mul, hnc]
      have := l1_nonneg p
      nlinarith
    · rw [hgS, norm_smul, hnc]
      calc M⁻¹ * ‖aeval S p‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hpSM hMinv0.le
        _ = 1 := inv_mul_cancel₀ hM0.ne'
  have hdiff : ‖aeval S g - aeval S p‖ ≤ (1 + τ + η) * θ := by
    have e : aeval S g - aeval S p = (((M⁻¹ : ℝ) : ℂ) - 1) • aeval S p := by
      rw [hgS, sub_smul, one_smul]
    have hn : ‖((M⁻¹ : ℝ) : ℂ) - 1‖ = 1 - M⁻¹ := by
      have : ((M⁻¹ : ℝ) : ℂ) - 1 = ((M⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    rw [e, norm_smul, hn]
    have h1 : (1 - M⁻¹) * ‖aeval S p‖ ≤ (1 - M⁻¹) * M :=
      mul_le_mul_of_nonneg_left hpSM (by linarith)
    have h2 : (1 - M⁻¹) * M = M - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hM0.ne']
    have h3 : M ≤ 1 + (1 + τ + η) * θ := max_le (by nlinarith) hpS
    linarith
  refine ⟨g, hgmem, ?_, hκ⟩
  rw [← conjIso_smul, ← hpt]
  have := norm_sub_le_norm_sub_add_norm_sub (aeval S g) (aeval S p)
    (conjIso J (aeval t p))
  linarith

/-- Lemma 5.1 (`lem:conv-split`) for the output `ConvOut` of the conversion step. -/
theorem ConvOut.conv_split {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ η ξ : ℝ} {m c : ℕ}
    (O : ConvOut t e q ϑ τ η ξ m c) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (pp pm : ℂ[X]) (hpp : pp ∈ Tests t θ) (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests O.S θ,
      ‖aeval O.S g - (1 / 2 : ℂ) • conjIso O.J (aeval t pp + aeval t pm)‖ ≤ 2 * (1 + τ + η) * θ ∧
      2 * (1 + τ + η) * θ ≤ 6 * θ :=
  conv_split_of_low_comp O.J O.S O.low_comp hτ hτ1 hη hη1 θ hθ hθ1 pp pm hpp hpm

/-! ### The recursion -/

namespace Construction

/-- Level `n` of the recursion: the block `(K_n, T_n, e_n)`, the number `θ_n ∈ (0, 1]`, and the
running minimum `μ̄_n > 0` of the Reach constants recorded so far, with the second condition of the
budget (4.1): `6 θ_n ≤ 2^{-n-3} μ̄_n` before a conversion step. -/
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

attribute [instance] Level.nacg Level.ips Level.fd

/-- Level `0`: `(K₀, T₀, e₀) = (ℂ, 0, 1)`, `θ₀ = 1`, `μ̄₀ = 1`. -/
def baseLevel : Level 0 where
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

variable (τ : ℕ → ℝ) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)

/-- The data of the step from level `n` to level `n + 1`, with the properties (T1)–(T6) for this step
and the first condition of the budget (4.1). -/
structure Link (n : ℕ) (a : Level n) (b : Level (n + 1)) where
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
  conv : n % 3 = 2 →
    ‖(b.t ^ c) ∘L V.toContinuousLinearMap
      - V.toContinuousLinearMap ∘L aeval a.t (tgt n (finrank ℂ a.K))‖ ≤ η
  conv_adj : n % 3 = 2 →
    ‖(adjoint b.t ^ c) ∘L V.toContinuousLinearMap
      - V.toContinuousLinearMap ∘L adjoint (aeval a.t (tgt n (finrank ℂ a.K)))‖ ≤ η
  conv_norm : n % 3 = 2 →
    ‖b.t ^ c‖ ≤ max ‖aeval a.t (tgt n (finrank ℂ a.K))‖ (ϑ n (finrank ℂ a.K)) + η
  two_mul : 2 * finrank ℂ a.K ≤ finrank ℂ b.K

variable {τ tgt ϑ}

theorem one_lt_rho {τ₀ : ℝ} (hτ : 0 < τ₀) {d : ℕ} (hd : 0 < d) : 1 < rho τ₀ d :=
  Real.one_lt_rpow (by linarith) (by positivity)

/-- A separation step (`n ≡ 0, 1 mod 3`): `prop:sep-step` with `λ_n` and then `η_{n+1}` chosen so
that the budget (4.1) holds. -/
theorem exists_next_sep {n : ℕ} (a : Level n) (hn : n % 3 ≠ 2) (hτ0 : 0 < τ n) (hτ1 : τ n ≤ 1) :
    Nonempty (Σ b : Level (n + 1), Link τ tgt ϑ n a b) := by
  classical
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
  -- the dilation λ_n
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
  -- the tolerance η_{n+1}
  set η := min ((1 / 2 : ℝ) ^ (n + 1)) (δ / (2 * C₂)) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hηle : η ≤ (1 / 2) ^ (n + 1) := min_le_left _ _
  have hη1 : η ≤ 1 := hηle.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hηC : η * C₂ ≤ δ / 2 := by
    have : η ≤ δ / (2 * C₂) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨O⟩ := exists_sepOut a.t a.e a.block (τ n) η lam 1 hτ0 hτ1 hη0 hη1 hlam2 one_pos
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
  refine ⟨⟨{ K := O.E, t := O.S, e := O.Jm a.e, θ := θ'
             μbar := if n % 3 = 0 then min a.μbar μ else a.μbar
             block := O.block
             θ_pos := hθ'0
             θ_le := hθ'le.trans a.θ_le
             μbar_pos := ?_
             θ_small := ?_ },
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
             shifts_sep := fun _ => ⟨O.Vt, O.inner_V_Vt, O.D_Vt, O.Dadj_Vt, O.ι, O.len, O.w, O.w_eq,
               by rw [O.range_V_sup_range_Vt]; exact O.shifts⟩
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
             two_mul := ?_ }⟩⟩
  · split_ifs
    exacts [lt_min hμ hμ0, hμ]
  · intro h
    have h0 : ¬ n % 3 = 0 := by omega
    rw [if_neg h0]
    have : 6 * θ' = 12 * a.θ / lam := by rw [hθ']; ring
    rw [this]
    exact hl2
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

/-- A conversion step (`n ≡ 2 mod 3`): `prop:conversion` with target `tgt n d_n`, factor `ϑ n d_n`,
tolerance `η_{n+1} = 2^{-n-1}`, `ξ = 1`, `γ = γ₀` and a sufficiently long row. -/
theorem exists_next_conv {n : ℕ} (a : Level n) (hn : n % 3 = 2) (hτ0 : 0 < τ n) (hτ1 : τ n ≤ 1)
    (hϑ : max 1 (dnorm (tgt n (finrank ℂ a.K))) < ϑ n (finrank ℂ a.K)) :
    Nonempty (Σ b : Level (n + 1), Link τ tgt ϑ n a b) := by
  classical
  have hθ := a.θ_pos
  set d := finrank ℂ a.K with hd
  have hd0 : 0 < d := a.block.finrank_pos
  set q := tgt n d with hq
  set η := (1 / 2 : ℝ) ^ (n + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨Γ, -, -, m, hm, h⟩ := exists_convOut a.t a.e a.block q (ϑ n d) (τ n) η hϑ hτ0 hτ1 hη0 hη1
  obtain ⟨γ₀, hγ₀, Λ, hΛ, h⟩ := h 1 one_pos
  have hρ := one_lt_rho hτ0 hd0
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ / γ₀) hρ
  set c := max k (d + max 1 q.natDegree) + 1 with hc
  have hc1 : d + max 1 q.natDegree < c := Nat.lt_succ_of_le (le_max_right _ _)
  have hc2 : Λ ≤ γ₀ * rho (τ n) d ^ (c - 1) := by
    have h1 : rho (τ n) d ^ k ≤ rho (τ n) d ^ (c - 1) :=
      pow_le_pow_right₀ hρ.le (by rw [hc, Nat.add_sub_cancel]; exact le_max_left _ _)
    rw [div_lt_iff₀ hγ₀] at hk
    nlinarith
  obtain ⟨O⟩ := h γ₀ hγ₀ le_rfl c hc1 hc2
  have hdc : d < c := lt_of_le_of_lt (Nat.le_add_right _ _) hc1
  refine ⟨⟨{ K := O.E, t := O.S, e := O.J a.e, θ := a.θ, μbar := a.μbar
             block := O.block
             θ_pos := hθ
             θ_le := a.θ_le
             μbar_pos := a.μbar_pos
             θ_small := fun h' => by omega },
           { V := O.J, D := O.D, Wp := adjoint O.J.toContinuousLinearMap
             Wm := adjoint O.J.toContinuousLinearMap, η := η, ν := 6 * a.θ, μ := 1, c := c
             η_pos := hη0
             η_le := le_rfl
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
             two_mul := ?_ }⟩⟩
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
    have hc0 : 0 < c := Nat.succ_pos _
    nlinarith
  · change 2 * d ≤ finrank ℂ O.E
    rw [O.finrank_E]
    nlinarith

variable (τ tgt ϑ) in
/-- The hypotheses on `τ` and on the rule for the targets. -/
structure Hyps : Prop where
  τ_pos : ∀ n, 0 < τ n
  τ_le : ∀ n, τ n ≤ 1
  τ_anti : ∀ n, τ (n + 1) ≤ τ n
  deg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d
  ϑ_gt : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d

theorem exists_next (H : Hyps τ tgt ϑ) {n : ℕ} (a : Level n) :
    Nonempty (Σ b : Level (n + 1), Link τ tgt ϑ n a b) := by
  by_cases hn : n % 3 = 2
  · exact exists_next_conv a hn (H.τ_pos n) (H.τ_le n) (H.ϑ_gt n _ hn a.block.finrank_pos)
  · exact exists_next_sep a hn (H.τ_pos n) (H.τ_le n)

/-- The levels of the recursion. -/
def levelSeq (H : Hyps τ tgt ϑ) : (n : ℕ) → Level n
  | 0 => baseLevel
  | n + 1 => (Classical.choice (exists_next H (levelSeq H n))).1

/-- The links between consecutive levels. -/
def linkSeq (H : Hyps τ tgt ϑ) (n : ℕ) : Link τ tgt ϑ n (levelSeq H n) (levelSeq H (n + 1)) :=
  (Classical.choice (exists_next H (levelSeq H n))).2

def ηseq (H : Hyps τ tgt ϑ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq H n).η

def νseq (H : Hyps τ tgt ϑ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq H n).ν

def μseq (H : Hyps τ tgt ϑ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq H n).μ

def Piseq (H : Hyps τ tgt ϑ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max ‖aeval (levelSeq H n).t (tgt n (finrank ℂ (levelSeq H n).K))‖
      (ϑ n (finrank ℂ (levelSeq H n).K)) + (linkSeq H n).η

/-- `μ̄_{j} ≤ μ_{n₀+1}` for `j ≥ n₀ + 1`, `n₀ ≡ 0 mod 3`. -/
theorem μbar_le_μ (H : Hyps τ tgt ϑ) (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeq H (n + 1)).μbar ≤ (linkSeq H k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeq H k).μbar_le_μ hk
  | succ n _ ih => exact ((linkSeq H (n + 1)).μbar_le).trans ih

/-- (T4), the summation bound: `ν_j ≤ 2^{-j-2} μ̄_{j-1} ≤ 2^{-j-2} μ_{n₀+1}` for `j ≥ n₀ + 2`. -/
theorem sum_ν_le (H : Hyps τ tgt ϑ) (n₀ : ℕ) (h0 : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq H j ≤ μseq H (n₀ + 1) / 4 := by
  have hμ : 0 < μseq H (n₀ + 1) := (linkSeq H n₀).μ_pos
  by_cases hN : n₀ + 2 ≤ N
  · have key : ∑ j ∈ Finset.Ico (n₀ + 2) N, νseq H j ≤
        μseq H (n₀ + 1) * (1 / 4 - (1 / 2) ^ (N + 1)) := by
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
        have h1 : νseq H (j + 1) ≤ (1 / 2) ^ (j + 3) * (levelSeq H j).μbar := (linkSeq H j).ν_le
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2 : (levelSeq H (i + 1)).μbar ≤ μseq H (n₀ + 1) :=
          μbar_le_μ H n₀ i (by omega) h0
        have h3 : (1 / 2 : ℝ) ^ (i + 1 + 3) * (levelSeq H (i + 1)).μbar ≤
            (1 / 2) ^ (i + 1 + 3) * μseq H (n₀ + 1) :=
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

/-- The tower built by the recursion. -/
def tower (H : Hyps τ tgt ϑ) : Tower where
  K := fun n => (levelSeq H n).K
  nacg := fun n => (levelSeq H n).nacg
  ips := fun n => (levelSeq H n).ips
  fd := fun n => (levelSeq H n).fd
  T := fun n => (levelSeq H n).t
  e := fun n => (levelSeq H n).e
  V := fun n => (linkSeq H n).V
  D := fun n => (linkSeq H n).D
  Wp := fun n => (linkSeq H n).Wp
  Wm := fun n => (linkSeq H n).Wm
  τ := τ
  η := ηseq H
  θ := fun n => (levelSeq H n).θ
  ν := νseq H
  μ := μseq H
  q := fun n => tgt n (finrank ℂ (levelSeq H n).K)
  c := fun n => (linkSeq H n).c
  η' := ηseq H
  Pi := Piseq H
  block := fun n => (levelSeq H n).block
  finrank_zero := finrank_self ℂ
  T_zero := rfl
  norm_e_zero := by change ‖(1 : ℂ)‖ = 1; exact norm_one
  θ_zero := rfl
  τ_pos := H.τ_pos
  τ_le := H.τ_le
  τ_anti := H.τ_anti
  η_pos := fun n => (linkSeq H n).η_pos
  η_le := fun n => (linkSeq H n).η_le
  θ_pos := fun n => (levelSeq H n).θ_pos
  θ_le := fun n => (levelSeq H n).θ_le
  ν_pos := fun n => (linkSeq H n).ν_pos
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq H n).μ_pos
  q_deg := fun n hn => H.deg n _ hn (levelSeq H n).block.finrank_pos
  D_V := fun n => (linkSeq H n).D_V
  Dadj_V := fun n => (linkSeq H n).Dadj_V
  shifts_sep := fun n => (linkSeq H n).shifts_sep
  shifts_conv := fun n => (linkSeq H n).shifts_conv
  low_diff := fun n => (linkSeq H n).low_diff
  Wp_V := fun n => (linkSeq H n).Wp_V
  Wm_V := fun n => (linkSeq H n).Wm_V
  pyth := fun n => (linkSeq H n).pyth
  split := fun n => (linkSeq H n).split
  sum_ν_le := sum_ν_le H
  reach := fun n => (linkSeq H n).reach
  c_lt := fun n => (linkSeq H n).c_lt
  conv := fun n => (linkSeq H n).conv
  conv_adj := fun n => (linkSeq H n).conv_adj
  conv_norm := fun n => (linkSeq H n).conv_norm
  two_mul_d_le := fun n => (linkSeq H n).two_mul

end Construction

/-- Existence of the towers of §4.b (`sec:schedule`). Given a non-increasing sequence `τ_n ∈ (0, 1]` and
a rule for the targets: for every conversion level `n ≡ 2 mod 3` and every possible dimension `d` of the
block at that level, a polynomial `tgt n d` with `deg < d` and a number `ϑ n d > max{1, ‖tgt n d‖_𝔻}`.
There is a tower with these `τ_n`, with `q_n = tgt n d_n`, and with `η'_{n+1} = η_{n+1}`,
`Π_{n+1} = max{‖q_n(T_n)‖, ϑ_n} + η_{n+1}` at the conversion levels (the values of (T6) for the conversion
steps of `prop:conversion`). -/
theorem exists_tower (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 < τ n) (hτ1 : ∀ n, τ n ≤ 1)
    (hτ : ∀ n, τ (n + 1) ≤ τ n) (tgt : ℕ → ℕ → ℂ[X]) (ϑ : ℕ → ℕ → ℝ)
    (hdeg : ∀ n d, n % 3 = 2 → 1 ≤ d → (tgt n d).natDegree < d)
    (hϑ : ∀ n d, n % 3 = 2 → 1 ≤ d → max 1 (dnorm (tgt n d)) < ϑ n d) :
    ∃ 𝔗 : Tower, 𝔗.τ = τ ∧ ∀ n, n % 3 = 2 →
      𝔗.q n = tgt n (𝔗.d n) ∧ 𝔗.η' (n + 1) = 𝔗.η (n + 1) ∧
      𝔗.Pi (n + 1) = max ‖aeval (𝔗.T n) (𝔗.q n)‖ (ϑ n (𝔗.d n)) + 𝔗.η (n + 1) :=
  ⟨Construction.tower ⟨hτ0, hτ1, hτ, hdeg, hϑ⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end Subset
