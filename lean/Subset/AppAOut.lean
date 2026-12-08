/-
Appendix A of `subset.tex`: the output of Proposition A.2 (`prop:reis-cstep`) and the boundary sum of its grid.

* `AffGridOut`     : the assertions of the proposition for the grid `affGrid …`;
* `StdPar`         : the inequalities (A.5) `eq:standard-c-parameters` ("standard parameters");
* `affGrid_β_le`   : the boundary sum of the grid;
* `affGridOut_of`  : the end of the proof of Proposition A.2, from the estimates of the grid.
-/

import Subset.AppANorm
import Subset.ConvProp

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

variable (t : K →L[ℂ] K) (e : K) (α β : ℂ) (ϱ ρ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ)

local notation "𝔊" => affGrid t e α β ϱ ρ Γ m γ c

/-- The assertions of Proposition A.2 (`prop:reis-cstep`) for the grid `affGrid t e α β ϱ ρ Γ m γ c`, with
`E = (affGrid …).E`, `J = J_0`, `S`, `D` the operators of the grid, `q(z) = α + β z`:
`dim E > c`; (a), (b) of Proposition 4.1 (with `m` recursion rows, gap weight `ρ`, and the numbers `τ`,
`η`, `ξ`); `J^* S^c J = q(t)`, `‖S^c J − J q(t)‖ ≤ η`, `‖(S^*)^c J − J q(t)^*‖ ≤ η'`, `‖S^c‖ ≤ Π`. -/
structure AffGridOut (τ η ξ η' Pi : ℝ) : Prop where
  /-- the grid satisfies the conditions of §2.b -/
  valid : (𝔊).Valid
  /-- `J` is an isometry -/
  isometry : ∀ v : K, ‖(𝔊).J 0 v‖ = ‖v‖
  /-- `(E, S, J e)` is a block -/
  block : IsBlock (𝔊).S ((𝔊).J 0 e)
  /-- `dim E > c` -/
  c_lt : c < finrank ℂ (𝔊).E
  /-- (a) `D J = J t` -/
  D_J : (𝔊).D ∘L (𝔊).J 0 = (𝔊).J 0 ∘L t
  /-- (a) `JK` reduces `D`: `D^* J = J t^*` -/
  Dadj_J : adjoint (𝔊).D ∘L (𝔊).J 0 = (𝔊).J 0 ∘L adjoint t
  /-- (a) on `(JK)ᗮ`, `D` is an orthogonal sum of `m` truncated shifts of weight `1` and length `d`
  and of `m + 1` truncated shifts of weight `ρ` and length `c - d` -/
  shifts : IsTruncShifts (𝔊).D (LinearMap.range ((𝔊).J 0 : K →ₗ[ℂ] (𝔊).E)) (ι := Fin m ⊕ Fin (m + 1))
    (Sum.elim (fun _ => d) (fun _ => c - d)) (Sum.elim (fun _ => 1) (fun _ => ρ))
  /-- (b) `rank (S - D) ≤ 2m + 1` -/
  rank_le : finrank ℂ (LinearMap.range (((𝔊).S - (𝔊).D : (𝔊).E →L[ℂ] (𝔊).E) : (𝔊).E →ₗ[ℂ] (𝔊).E))
    ≤ 2 * m + 1
  /-- (b) `‖S - D‖₁ ≤ ξ` -/
  traceNorm_le : traceNorm ((𝔊).S - (𝔊).D) ≤ ξ
  /-- (b), (2.8) -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ d → ‖aeval (𝔊).S p - aeval (𝔊).D p‖ ≤ η * l1 p
  /-- (b), (2.9) -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.10) -/
  low_inter : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.10), adjoints -/
  low_inter_adj : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval (𝔊).S p) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.11) with the single copy head `JK` -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval (𝔊).S p - (𝔊).J 0 ∘L aeval t p ∘L adjoint ((𝔊).J 0)‖ ≤ (1 + τ + η) * l1 p
  /-- (A.1) `J^* S^c J = q(t)` -/
  compress_pow : adjoint ((𝔊).J 0) ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0 = aeval t (C α + C β * X)
  /-- (A.1) `‖S^c J - J q(t)‖ ≤ η` -/
  pow_inter : ‖((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t (C α + C β * X)‖ ≤ η
  /-- (A.1) `‖(S^*)^c J - J q(t)^*‖ ≤ η'` -/
  pow_inter_adj :
    ‖(adjoint (𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L adjoint (aeval t (C α + C β * X))‖ ≤ η'
  /-- (A.2) / (A.3) `‖S^c‖ ≤ Π` -/
  norm_pow : ‖(𝔊).S ^ c‖ ≤ Pi

/-- The "standard parameters" of Proposition A.2: `1 < ρ ≤ 2^{1/d}` (as `ρ^d ≤ 2`),
`B ≥ max{2, max_{k<d} ‖t^k‖}`, `δ ≤ η/(2(d+1)B²)`, and the inequalities (A.5)
`eq:standard-c-parameters`. (`κ`, `κ'` are the constants of the block.) -/
structure StdPar (η δ B : ℝ) : Prop where
  one_lt_ρ : 1 < ρ
  ρ_pow : ρ ^ d ≤ 2
  B_ge : max 2 (maxPowNorm t d) ≤ B
  δ_le : δ ≤ η / (2 * (((d : ℕ) : ℝ) + 1) * B ^ 2)
  Γ_pos : 0 < Γ
  Γ_le : Γ ≤ 1
  κΓ : κ t e * Γ ≤ η / 2
  γ_pos : 0 < γ
  γ_le : γ ≤ 1 / 4
  κγ : 8 * κ t e * γ ≤ η
  γΓ : 2 * γ ≤ Γ
  dκγ : 6 * (d : ℕ) * κ t e * γ ≤ δ
  γΓδ : 48 * γ ≤ Γ * δ
  one_le_m : 1 ≤ m
  m_big : 4 * (((d : ℕ) : ℝ) + 1) * (κ' t e + 1) ≤ Γ * 2 ^ m
  c_ge : d + 2 ≤ c
  c_big : 3 * ((m : ℝ) + 1) * 4 ^ (m + 1) * (κ' t e + 1) ≤ δ * γ * ρ ^ (c - 1)

variable {t e α β ϱ ρ Γ m γ c}

local notation "hh" => d + 1
local notation "𝔮" => (C α + C β * X : ℂ[X])

/-! ### The boundary sum -/

/-- The copy head contributes at most `κ γ ρ^d` to the boundary sum. -/
theorem affGrid_βhead_zero_le (P : AffPar t e α β ϱ ρ Γ m γ c) :
    (𝔊).βhead 0 ≤ κ t e * (γ * ρ ^ d) := by
  have h : (𝔊).βhead 0 = ‖coord t e (d - 1)‖ * (γ * ρ ^ d) / 1 :=
    (𝔊).βhead_copy affGrid_head_zero
  rw [h, div_one]
  exact mul_le_mul_of_nonneg_right (norm_coord_le_κ _)
    (mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _))

/-- The head of row `s ≥ 1` contributes at most `γ (ρ^d (1 + |α|) + |β| ρ^{d+1})/G_s` to the boundary
sum (the vector in (2.5) involves only the columns `d` and `d + 1`). -/
theorem affGrid_βhead_succ_le (P : AffPar t e α β ϱ ρ Γ m γ c) {s : ℕ} (hs : s + 1 ≤ m) :
    (𝔊).βhead (s + 1) ≤
      γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) / convG Γ (2 * ϱ) (s + 1) := by
  have h : (𝔊).βhead (s + 1) = 1 / convG Γ (2 * ϱ) (s + 1) * ‖(𝔊).g (s + 1) d -
      psum 1 𝔮 (fun j => (𝔊).h (s + 1 - 1) (d + j))‖ :=
    (𝔊).βhead_recur (affGrid_head_succ s)
  have hG := P.G_pos (s + 1)
  have hγ := P.γ_pos.le
  have h1 : ‖(𝔊).g (s + 1) d‖ ≤ γ * ρ ^ d := (𝔊).norm_g_le P.valid (s + 1) d
  have hgap : ∀ j, ‖(𝔊).h s (d + j)‖ ≤ γ * ρ ^ (d + j) := fun j => by
    rw [(𝔊).h_gap (show s < m + 1 by omega) (by rw [affGrid_n]; exact Nat.le_add_right _ _)]
    exact (𝔊).norm_g_le P.valid s (d + j)
  have h2 : ‖psum 1 𝔮 (fun j => (𝔊).h (s + 1 - 1) (d + j))‖ ≤
      ‖α‖ * (γ * ρ ^ d) + ‖β‖ * (γ * ρ ^ (d + 1)) := by
    rw [psum_one_affine, Nat.add_sub_cancel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hgap 0) (norm_nonneg _)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hgap 1) (norm_nonneg _)
  rw [h, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hG.le
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The row ends: `‖h_{s,0}‖ ≤ ‖Υ_s‖ ≤ ϑ^m (κ' + 2)` for `s ≤ m`. -/
theorem norm_affGrid_h_zero_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ)
    (hΓ1 : Γ ≤ 1) {s : ℕ} (hs : s ≤ m) :
    ‖(𝔊).h s 0‖ ≤ (2 * ϱ) ^ m * (κ' t e + 2) := by
  have hϱ := P.ϱ_pos
  have hϱ1 := P.one_le_ϱ
  have hκ := κ'_nonneg (t := t) (e := e)
  refine ((𝔊).norm_h_le_norm_Υ s (Nat.succ_pos d)).trans ((norm_affΥ_le P hγ hΓ1 hs).trans ?_)
  have h1 : (2 * ϱ) ^ s ≤ (2 * ϱ) ^ m := pow_le_pow_right₀ P.one_lt_ϑ.le hs
  have h2 : ϱ ^ s ≤ (2 * ϱ) ^ s := pow_le_pow_left₀ hϱ.le (by linarith) s
  have h3 : Γ * ϱ ^ s * (2 ^ s - 1) / ϱ ≤ (2 * ϱ) ^ s := by
    rw [div_le_iff₀ hϱ, mul_pow]
    have h4 : (0 : ℝ) < 2 ^ s := by positivity
    have h5 : (0 : ℝ) < ϱ ^ s := by positivity
    have h6 : Γ * ϱ ^ s * (2 ^ s - 1) ≤ 1 * ϱ ^ s * 2 ^ s := by
      have := P.Γ_pos
      have h7 : Γ * ϱ ^ s ≤ 1 * ϱ ^ s := mul_le_mul_of_nonneg_right hΓ1 h5.le
      have h8 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith [mul_pos h4 h5]
  have h9 : ϱ ^ s * (κ' t e + 1) ≤ (2 * ϱ) ^ m * (κ' t e + 1) :=
    mul_le_mul_of_nonneg_right (h2.trans h1) (by linarith)
  nlinarith

/-- The boundary sum (2.7) of the affine grid:
`β ≤ κ γ ρ^d + γ (ρ^d (1 + |α|) + |β| ρ^{d+1}) / (Γ (1 - ϑ⁻¹)) + m ϑ^m (κ' + 2)/(γ ρ^{c-1})`. -/
theorem affGrid_β_le (P : AffPar t e α β ϱ ρ Γ m γ c) (hγ : γ * ρ ^ d ≤ Γ) (hΓ1 : Γ ≤ 1) :
    (𝔊).β ≤ κ t e * (γ * ρ ^ d)
      + γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) / (Γ * (1 - (2 * ϱ)⁻¹))
      + m * ((2 * ϱ) ^ m * (κ' t e + 2)) / (γ * ρ ^ (c - 1)) := by
  have hβ : (𝔊).β = ∑ r ∈ Finset.range (m + 1), (𝔊).βhead r +
      ∑ r ∈ Finset.range m, ‖(𝔊).h (r + 1) 0‖ / (γ * ρ ^ (c - 1)) := rfl
  have hgap : 0 < γ * ρ ^ (c - 1) := mul_pos P.γ_pos (pow_pos P.ρ_pos _)
  have hB : 0 ≤ γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) := by
    have := P.γ_pos; have := P.ρ_pos; positivity
  rw [hβ, Finset.sum_range_succ', add_comm (κ t e * (γ * ρ ^ d))]
  refine add_le_add (add_le_add ?_ (affGrid_βhead_zero_le P)) ?_
  · calc ∑ s ∈ Finset.range m, (𝔊).βhead (s + 1)
        ≤ ∑ s ∈ Finset.range m, γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) *
            (1 / convG Γ (2 * ϱ) (s + 1)) :=
          Finset.sum_le_sum fun s hs => by
            rw [mul_one_div]
            exact affGrid_βhead_succ_le P (Finset.mem_range.1 hs)
      _ = γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) *
            ∑ s ∈ Finset.range m, 1 / convG Γ (2 * ϱ) (s + 1) := by rw [Finset.mul_sum]
      _ ≤ γ * (ρ ^ d * (1 + ‖α‖) + ‖β‖ * ρ ^ (d + 1)) * (1 / (Γ * (1 - (2 * ϱ)⁻¹))) :=
          mul_le_mul_of_nonneg_left (sum_inv_convG_le P.Γ_pos P.one_lt_ϑ m) hB
      _ = _ := by rw [mul_one_div]
  · calc ∑ r ∈ Finset.range m, ‖(𝔊).h (r + 1) 0‖ / (γ * ρ ^ (c - 1))
        ≤ ∑ r ∈ Finset.range m, (2 * ϱ) ^ m * (κ' t e + 2) / (γ * ρ ^ (c - 1)) :=
          Finset.sum_le_sum fun r hr => div_le_div_of_nonneg_right
            (norm_affGrid_h_zero_le P hγ hΓ1 (Finset.mem_range.1 hr)) hgap.le
      _ = m * ((2 * ϱ) ^ m * (κ' t e + 2)) / (γ * ρ ^ (c - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

/-! ### The end of the proof -/

theorem norm_aeval_affine_le (t : K →L[ℂ] K) (a b : ℂ) :
    ‖aeval t (C a + C b * X)‖ ≤ ‖a‖ + ‖b‖ * ‖t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) fun v => ?_
  have h : aeval t (C a + C b * X) v = a • v + b • t v := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
  · rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.le_opNorm v) (norm_nonneg _)

/-- The end of the proof of Proposition A.2: Lemma 2.2, (A.6) and (A.9) give the assertions, once the
boundary sum, the forward error, the corner and the norm of `S^c` are estimated. -/
theorem affGridOut_of (P : AffPar t e α β ϱ ρ Γ m γ c) {τ η ξ δ η' Pi : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hρ : ρ ^ d ≤ 1 + τ) (hη1 : η ≤ 1) (hδξ : δ ≤ ξ)
    (hδ : 2 * (((d : ℕ) : ℝ) + 1) * lowB t τ ^ 2 * δ ≤ η) (hβ : (𝔊).β ≤ δ)
    (hfwd : κ t e * (Γ + ‖β‖ * (γ * ρ ^ d)) ≤ η)
    (hadj : ϱ ^ (m + 1) * κ' t e / convG Γ (2 * ϱ) m ≤ η') (hnorm : ‖(𝔊).S ^ c‖ ≤ Pi) :
    AffGridOut t e α β ϱ ρ Γ m γ c τ η ξ η' Pi := by
  have hG := P.valid
  have hc := P.c_ge
  have hdc : d ≤ c := by omega
  have h0 : (0 : ℕ) ∈ (𝔊).copies := by rw [affGrid_copies]; exact Finset.mem_singleton_self 0
  have hLow : (𝔊).Low τ δ η := ⟨hG, hτ, hτ1, hρ, hβ, hδ, hη1⟩
  have hadjJ : adjoint ((𝔊).J 0) = (𝔊).Ja 0 := (𝔊).adjoint_J 0
  have hrank := (𝔊).eq_rank hG
  refine
    { valid := hG
      isometry := fun v => (𝔊).norm_J (Nat.succ_pos m) hdc v
      block := ?_
      c_lt := ?_
      D_J := (𝔊).D_comp_J hG h0
      Dadj_J := (𝔊).adjoint_D_comp_J hG h0
      shifts := affGrid_shifts P
      rank_le := ?_
      traceNorm_le := (hrank.2.2.trans hβ).trans hδξ
      low_diff := fun p hp => hLow.low_diff p hp
      low_norm := fun p hp => hLow.low_norm p hp
      low_inter := fun p hp => hLow.low_inter p hp h0
      low_inter_adj := fun p hp => hLow.low_inter_adjoint p hp h0
      low_comp := ?_
      compress_pow := ?_
      pow_inter := (norm_affGrid_Sc_J_sub_le P).trans hfwd
      pow_inter_adj := (norm_affGrid_adj_le P).trans hadj
      norm_pow := hnorm }
  · have h := (𝔊).isBlock_S hG
    rwa [affGrid_h_zero P.d_pos, pow_zero] at h
  · have h1 : finrank ℂ (𝔊).E = (m + 1) * c := (𝔊).finrank_E
    have h2 := P.one_le_m
    rw [h1]
    nlinarith
  · have h : finrank ℂ (LinearMap.range (((𝔊).S - (𝔊).D : (𝔊).E →L[ℂ] (𝔊).E) : (𝔊).E →ₗ[ℂ] (𝔊).E))
        ≤ 2 * (m + 1) - 1 := hrank.1
    omega
  · intro p hp
    have h := hLow.low_comp p hp
    rwa [affGrid_copies, Finset.sum_singleton] at h
  · rw [hadjJ]
    exact affGrid_compress P

/-- `‖S^c J‖ ≤ |α| + |β| ‖t‖ + η`, if `‖S^c J - J q(t)‖ ≤ η`. -/
theorem norm_affGrid_Sc_J_le (P : AffPar t e α β ϱ ρ Γ m γ c) {η : ℝ}
    (hfwd : κ t e * (Γ + ‖β‖ * (γ * ρ ^ d)) ≤ η) :
    ‖((𝔊).S ^ c) ∘L (𝔊).J 0‖ ≤ ‖α‖ + ‖β‖ * ‖t‖ + η := by
  have h1 := (norm_affGrid_Sc_J_sub_le P).trans hfwd
  have h2 : ‖(𝔊).J 0 ∘L aeval t 𝔮‖ ≤ ‖α‖ + ‖β‖ * ‖t‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ((𝔊).norm_J_le_one 0) (norm_aeval_affine_le t α β) (norm_nonneg _)
        zero_le_one).trans (by rw [one_mul]))
  have h3 := norm_add_le (((𝔊).S ^ c) ∘L (𝔊).J 0 - (𝔊).J 0 ∘L aeval t 𝔮) ((𝔊).J 0 ∘L aeval t 𝔮)
  rw [sub_add_cancel] at h3
  linarith

end Subset
