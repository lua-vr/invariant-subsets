/-
The conversion step (C-step), part 1: the row system, its chain vectors, the smallness of the
couplings (`Small`), and the conversion identity `S ^ per ≈ α + β t` on the copy.

The row system has one copy row (row `0`, scale `1`) followed by `m` shade rows
`shade d α β (Γ1 · 4^(s-1))` (`1 ≤ s ≤ m`); all gap weights are `ε0 ρ^i`.
-/

import Hyp.StepSpec
import Hyp.RowLow

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {t : K →L[ℂ] K} {d : ℕ}

/-- The row system of the conversion step, with $`R = m + 1` rows:
* row $`0`: a copy row with scale $`1`;
* rows $`s = 1, \dots, m`: shade rows with full head length $`d`, coefficients $`(\alpha, \beta)` and
  scale $`\Gamma_s = 4^{s-1}\Gamma_1`;

with all gap scales equal to $`\varepsilon_0`. -/
@[blueprint]
def cRows (d : ℕ) (α β : ℂ) (ρ Γ1 ε0 : ℝ) (m per : ℕ) : Rows where
  R := m + 1
  per := per
  kind := fun r => if r = 0 then .copy 1 else .shade d α β (Γ1 * 4 ^ (r - 1))
  ε := fun _ => ε0
  ρ := ρ

/-- The requirements on the row system `P` of the C-step and on its parameters
(`Γ1`: the weight of the first shade row, `ε0`: the gap weight, `m`: the number of shade rows;
`δ` is the bound required for the couplings). -/
structure CSys (b : Blk t d) (α β : ℂ) (η δ : ℝ) (P : Rows) (Γ1 ε0 : ℝ) (m : ℕ) : Prop where
  R_eq : P.R = m + 1
  kind_zero : P.kind 0 = .copy 1
  kind_succ : ∀ s, P.kind (s + 1) = .shade d α β (Γ1 * 4 ^ s)
  ε_eq : ∀ r, P.ε r = ε0
  d_pos : 0 < d
  hαβ : ‖α‖ + ‖β‖ ≤ 2
  η_pos : 0 < η
  η_le : η ≤ 1
  ρ_gt : 1 < P.ρ
  ρ_pow : P.ρ ^ d ≤ 2
  Γ_pos : 0 < Γ1
  Γ_le : Γ1 ≤ 1
  Γ_κ : b.κ * Γ1 ≤ η / 2
  ε_pos : 0 < ε0
  ε_le : 4 * ε0 ≤ 1
  ε_κ : 8 * b.κ * ε0 ≤ η
  ε_Γ : 2 * ε0 ≤ Γ1
  ε_δ : 6 * d * b.κ * ε0 ≤ δ
  ε_Γδ : 48 * ε0 ≤ Γ1 * δ
  m_pos : 1 ≤ m
  m_big : 4 * (d + 1) * (b.N + 1) ≤ Γ1 * 2 ^ m
  per_ge : d + 2 ≤ P.per
  per_big : 3 * (m + 1) * (4 ^ (m + 1) * (b.N + 1)) ≤ δ * (ε0 * P.ρ ^ (P.per - 1))

/-- A geometric series: `Σ_{s<n} c / 4^s ≤ (4/3) c`. -/
theorem sum_div_four_pow_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∑ s ∈ Finset.range n, c / 4 ^ s ≤ 4 / 3 * c := by
  have key : ∀ n : ℕ, ∑ s ∈ Finset.range n, c / 4 ^ s = 4 / 3 * c - 4 / 3 * c / 4 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [key]
  have : 0 ≤ 4 / 3 * c / 4 ^ n := by positivity
  linarith

namespace CSys

variable {b : Blk t d} {α β : ℂ} {η δ : ℝ} {P : Rows} {Γ1 ε0 : ℝ} {m : ℕ}

section
variable (h : CSys b α β η δ P Γ1 ε0 m)
include h

/-! ### The rows -/

theorem hl_eq (r : ℕ) : P.hl d r = d := by
  cases r with
  | zero => simp [Rows.hl, h.kind_zero]
  | succ s => simp [Rows.hl, h.kind_succ]

theorem copies_eq : P.copies = {0} := by
  ext r
  rw [Rows.mem_copies, Finset.mem_singleton]
  constructor
  · rintro ⟨-, sc, hsc⟩
    cases r with
    | zero => rfl
    | succ s => rw [h.kind_succ] at hsc; cases hsc
  · rintro rfl
    exact ⟨by rw [h.R_eq]; exact Nat.succ_pos m, 1, h.kind_zero⟩

theorem zero_mem_copies : 0 ∈ P.copies := by rw [h.copies_eq]; exact Finset.mem_singleton_self 0

theorem zero_lt_R : 0 < P.R := by rw [h.R_eq]; exact Nat.succ_pos m

theorem d_le_per : d ≤ P.per := le_trans (Nat.le_add_right d 2) h.per_ge

theorem ρ_pos : 0 < P.ρ := lt_trans one_pos h.ρ_gt

theorem valid : P.Valid d where
  d_pos := h.d_pos
  R_pos := h.zero_lt_R
  per_ge := h.per_ge
  row0 := ⟨1, h.kind_zero⟩
  copy_pos := by
    intro r sc hk
    cases r with
    | zero => rw [h.kind_zero] at hk; cases hk; exact one_pos
    | succ s => rw [h.kind_succ] at hk; cases hk
  shade_ok := by
    intro r n a c Γ hk
    cases r with
    | zero => rw [h.kind_zero] at hk; cases hk
    | succ s =>
      rw [h.kind_succ] at hk
      cases hk
      exact ⟨le_rfl, mul_pos h.Γ_pos (by positivity)⟩
  ε_pos := fun r => by rw [h.ε_eq]; exact h.ε_pos
  ρ_ge := h.ρ_gt.le

/-! ### Elementary bounds -/

theorem ρ_pow_le {i : ℕ} (hi : i ≤ d) : P.ρ ^ i ≤ 2 :=
  le_trans (pow_le_pow_right₀ h.ρ_gt.le hi) h.ρ_pow

theorem ρ_le : P.ρ ≤ 2 := by
  have := h.ρ_pow_le (i := 1) h.d_pos
  simpa using this

theorem ρ_pow_succ_le : P.ρ ^ (d + 1) ≤ 4 := by
  rw [pow_succ]
  nlinarith [h.ρ_pow, h.ρ_le, h.ρ_pos, pow_pos h.ρ_pos d]

theorem norm_gapv_le (r i : ℕ) : ‖P.gapv r i‖ ≤ ε0 * P.ρ ^ i := by
  have h0 : 0 ≤ ε0 * P.ρ ^ i := mul_nonneg h.ε_pos.le (pow_nonneg h.ρ_pos.le i)
  rw [Rows.gapv, norm_smul, Complex.norm_real, h.ε_eq, Real.norm_of_nonneg h0]
  calc ε0 * P.ρ ^ i * ‖P.φ r i‖ ≤ ε0 * P.ρ ^ i * 1 :=
        mul_le_mul_of_nonneg_left (P.norm_φ_le r i) h0
    _ = ε0 * P.ρ ^ i := mul_one _

theorem norm_gapv_le_two (r : ℕ) {i : ℕ} (hi : i ≤ d) : ‖P.gapv r i‖ ≤ 2 * ε0 := by
  calc ‖P.gapv r i‖ ≤ ε0 * P.ρ ^ i := h.norm_gapv_le r i
    _ ≤ ε0 * 2 := mul_le_mul_of_nonneg_left (h.ρ_pow_le hi) h.ε_pos.le
    _ = 2 * ε0 := mul_comm _ _

theorem norm_gapv_succ_le (r : ℕ) : ‖P.gapv r (d + 1)‖ ≤ 4 * ε0 := by
  calc ‖P.gapv r (d + 1)‖ ≤ ε0 * P.ρ ^ (d + 1) := h.norm_gapv_le r (d + 1)
    _ ≤ ε0 * 4 := mul_le_mul_of_nonneg_left h.ρ_pow_succ_le h.ε_pos.le
    _ = 4 * ε0 := mul_comm _ _

/-! ### The chain vectors -/

theorem hh_zero {i : ℕ} (hi : i < d) : hh b P 0 i = ι b P 0 ((t ^ i) b.e) := by
  rw [hh_copy b P h.zero_lt_R h.kind_zero hi, Complex.ofReal_one, one_smul]

theorem hh_ge (r : ℕ) {i : ℕ} (hi : d ≤ i) : hh b P r i = P.gapv r i := by
  by_cases hr : r < P.R
  · exact hh_gap b P hr (by rw [h.hl_eq]; exact hi)
  · rw [hh_of_le b P (not_lt.mp hr), Rows.gapv, P.φ_eq_zero (fun hc => hr hc.1), smul_zero]

theorem hh_succ {s : ℕ} (hs : s < m) {i : ℕ} (hi : i < d) :
    hh b P (s + 1) i =
      α • hh b P s i + β • hh b P s (i + 1) + ((Γ1 * 4 ^ s : ℝ) : ℂ) • P.φ (s + 1) i :=
  hh_shade b P (by rw [h.R_eq]; omega) (h.kind_succ s) hi

/-- The chain bound: $`\|h_{s,i}\| \le 4^s(N + 1)` for $`i \le d`, where $`N` bounds the vectors
$`t^ie`; it uses $`|\alpha| + |\beta| \le 2 < 4`. -/
@[blueprint]
theorem norm_hh_le (s : ℕ) {i : ℕ} (hi : i ≤ d) : ‖hh b P s i‖ ≤ 4 ^ s * (b.N + 1) := by
  have hN := b.N_nonneg
  induction s generalizing i with
  | zero =>
    rcases Nat.lt_or_ge i d with hlt | hge
    · rw [h.hh_zero hlt]
      calc ‖ι b P 0 ((t ^ i) b.e)‖ ≤ ‖(t ^ i) b.e‖ := norm_ι_le b P 0 _
        _ ≤ b.N := b.norm_pow_e_le i
        _ ≤ 4 ^ 0 * (b.N + 1) := by simp
    · rw [h.hh_ge 0 hge]
      calc ‖P.gapv 0 i‖ ≤ 2 * ε0 := h.norm_gapv_le_two 0 hi
        _ ≤ 4 ^ 0 * (b.N + 1) := by have := h.ε_le; simp; linarith
  | succ s ih =>
    have h4 : (0 : ℝ) < 4 ^ s := by positivity
    have hX : (4 : ℝ) ^ s ≤ 4 ^ s * (b.N + 1) := by nlinarith
    rcases Nat.lt_or_ge i d with hlt | hge
    · by_cases hs : s < m
      · rw [h.hh_succ hs hlt]
        have e1 := ih hlt.le
        have e2 := ih (i := i + 1) hlt
        calc ‖α • hh b P s i + β • hh b P s (i + 1) + ((Γ1 * 4 ^ s : ℝ) : ℂ) • P.φ (s + 1) i‖
            ≤ ‖α‖ * ‖hh b P s i‖ + ‖β‖ * ‖hh b P s (i + 1)‖ + Γ1 * 4 ^ s * ‖P.φ (s + 1) i‖ := by
              refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (add_le_add ?_ ?_)) ?_)
              · rw [norm_smul]
              · rw [norm_smul]
              · rw [norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (mul_nonneg h.Γ_pos.le h4.le)]
          _ ≤ ‖α‖ * (4 ^ s * (b.N + 1)) + ‖β‖ * (4 ^ s * (b.N + 1)) + Γ1 * 4 ^ s * 1 := by
              have := P.norm_φ_le (s + 1) i
              have := h.Γ_pos
              gcongr
          _ ≤ 4 ^ (s + 1) * (b.N + 1) := by
              have h1 := mul_le_mul_of_nonneg_right h.hαβ (le_trans h4.le hX)
              have h2 := mul_le_mul_of_nonneg_right h.Γ_le h4.le
              rw [pow_succ]
              linarith
      · rw [hh_of_le b P (by rw [h.R_eq]; omega), norm_zero]
        positivity
    · rw [h.hh_ge (s + 1) hge]
      calc ‖P.gapv (s + 1) i‖ ≤ 2 * ε0 := h.norm_gapv_le_two (s + 1) hi
        _ ≤ 4 ^ (s + 1) * (b.N + 1) := by
            have := h.ε_le
            have h1 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
            rw [pow_succ]
            linarith

/-! ### The couplings are small -/

theorem rowend_le {r : ℕ} (hr : r ≤ m) :
    ‖hh b P (r + 1) 0‖ / (ε0 * P.ρ ^ (P.per - 1)) ≤ δ / (3 * (m + 1)) := by
  have hpos : 0 < ε0 * P.ρ ^ (P.per - 1) := mul_pos h.ε_pos (pow_pos h.ρ_pos _)
  have hm : (0 : ℝ) < 3 * (m + 1) := by positivity
  have hN := b.N_nonneg
  rw [div_le_div_iff₀ hpos hm]
  have h1 : ‖hh b P (r + 1) 0‖ ≤ 4 ^ (m + 1) * (b.N + 1) := by
    refine (h.norm_hh_le (r + 1) (Nat.zero_le d)).trans ?_
    have h4 : (4 : ℝ) ^ (r + 1) ≤ 4 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right h4 (by linarith)
  calc ‖hh b P (r + 1) 0‖ * (3 * (m + 1))
      ≤ 4 ^ (m + 1) * (b.N + 1) * (3 * (m + 1)) := mul_le_mul_of_nonneg_right h1 hm.le
    _ = 3 * (m + 1) * (4 ^ (m + 1) * (b.N + 1)) := by ring
    _ ≤ δ * (ε0 * P.ρ ^ (P.per - 1)) := h.per_big

theorem rerr_zero_le : rerr b P 0 ≤ δ / (3 * (m + 1)) + δ / 3 := by
  have e : rerr b P 0 = ‖hh b P (0 + 1) 0‖ / (ε0 * P.ρ ^ (P.per - 1)) +
      (∑ i : Fin d, ‖b.top (b.u i)‖) * (ε0 * P.ρ ^ d) / 1 := by
    simp only [rerr, h.kind_zero, h.ε_eq]
  rw [e, div_one]
  refine add_le_add (h.rowend_le (Nat.zero_le m)) ?_
  have hκ := b.κ_nonneg
  have h1 : ∑ i : Fin d, ‖b.top (b.u i)‖ ≤ d * b.κ := by
    calc ∑ i : Fin d, ‖b.top (b.u i)‖ ≤ ∑ _i : Fin d, b.κ := Finset.sum_le_sum fun i _ => by
          have := b.norm_top_le (b.u i)
          rwa [b.u.orthonormal.norm_eq_one i, mul_one] at this
      _ = d * b.κ := by simp
  have h2 : ε0 * P.ρ ^ d ≤ 2 * ε0 := by
    have := mul_le_mul_of_nonneg_left h.ρ_pow h.ε_pos.le
    linarith
  calc (∑ i : Fin d, ‖b.top (b.u i)‖) * (ε0 * P.ρ ^ d) ≤ (d * b.κ) * (2 * ε0) :=
        mul_le_mul h1 h2 (mul_nonneg h.ε_pos.le (pow_nonneg h.ρ_pos.le d)) (by positivity)
    _ ≤ δ / 3 := by
        have := h.ε_δ
        linarith

theorem rerr_succ_le {s : ℕ} (hs : s < m) :
    rerr b P (s + 1) ≤ δ / (3 * (m + 1)) + 12 * ε0 / Γ1 / 4 ^ s := by
  have e : rerr b P (s + 1) = ‖hh b P (s + 1 + 1) 0‖ / (ε0 * P.ρ ^ (P.per - 1)) +
      ‖P.gapv (s + 1) d - α • hh b P s d - β • hh b P s (d + 1)‖ / (Γ1 * 4 ^ s) := by
    simp only [rerr, h.kind_succ, h.ε_eq, ite_eq_right h.d_pos.ne', Nat.add_sub_cancel]
  rw [e]
  refine add_le_add (h.rowend_le hs) ?_
  rw [h.hh_ge s le_rfl, h.hh_ge s (Nat.le_succ d), div_div]
  have hΓ : 0 < Γ1 * 4 ^ s := mul_pos h.Γ_pos (by positivity)
  refine div_le_div_of_nonneg_right ?_ hΓ.le
  calc ‖P.gapv (s + 1) d - α • P.gapv s d - β • P.gapv s (d + 1)‖
      ≤ ‖P.gapv (s + 1) d‖ + ‖α‖ * ‖P.gapv s d‖ + ‖β‖ * ‖P.gapv s (d + 1)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl ?_)) ?_)
        · rw [norm_smul]
        · rw [norm_smul]
    _ ≤ 2 * ε0 + ‖α‖ * (2 * ε0) + ‖β‖ * (4 * ε0) := by
        have e1 := h.norm_gapv_le_two (s + 1) (le_refl d)
        have e2 := h.norm_gapv_le_two s (le_refl d)
        have e3 := h.norm_gapv_succ_le s
        gcongr
    _ ≤ 12 * ε0 := by
        have e1 := mul_le_mul_of_nonneg_right h.hαβ h.ε_pos.le
        have e2 := mul_nonneg (norm_nonneg α) h.ε_pos.le
        have e3 := mul_nonneg (norm_nonneg β) h.ε_pos.le
        have e4 := h.ε_pos
        linarith

/-- The total size of the couplings of the conversion row system is at most $`\delta`. -/
@[blueprint]
theorem sum_rerr_le : ∑ r ∈ Finset.range P.R, rerr b P r ≤ δ := by
  rw [h.R_eq, Finset.sum_range_succ']
  have h1 : ∑ s ∈ Finset.range m, rerr b P (s + 1) ≤
      ∑ s ∈ Finset.range m, (δ / (3 * (m + 1)) + 12 * ε0 / Γ1 / 4 ^ s) :=
    Finset.sum_le_sum fun s hs => h.rerr_succ_le (Finset.mem_range.mp hs)
  have h2 := sum_div_four_pow_le (12 * ε0 / Γ1)
    (div_nonneg (mul_nonneg (by norm_num) h.ε_pos.le) h.Γ_pos.le) m
  have h3 := h.rerr_zero_le
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h4 : (m : ℝ) * (δ / (3 * (m + 1))) + δ / (3 * (m + 1)) = δ / 3 := by
    field_simp
  have h5 : 4 / 3 * (12 * ε0 / Γ1) ≤ δ / 3 := by
    have := h.ε_Γδ
    rw [show 4 / 3 * (12 * ε0 / Γ1) = 16 * ε0 / Γ1 by ring, div_le_iff₀ h.Γ_pos]
    linarith
  linarith

end

/-- The conversion row system satisfies the hypotheses {name}`Small` (with
$`\delta = \eta/(2(d+1)B^2)`), so low-degree polynomials of $`S` are controlled. -/
@[blueprint]
theorem small {B : ℝ} (h : CSys b α β η (η / (2 * (d + 1) * B ^ 2)) P Γ1 ε0 m) (hB : 2 ≤ B)
    (hBpow : ∀ k, ‖t ^ k‖ ≤ B) : Small b P B η where
  valid := h.valid
  ρ_pow := h.ρ_pow
  B_ge := hB
  B_pow := hBpow
  η_pos := h.η_pos
  η_le := h.η_le
  rerr_le := h.sum_rerr_le

/-! ### The conversion identity on the copy -/

section
variable (h : CSys b α β η δ P Γ1 ε0 m)
include h

/-- $`S^\pi\iota_0 v = \sum_{l<d} c_l(v)\,h_{1,l}`, by the relation $`S^\pi h_{0,l} = h_{1,l}`. -/
@[blueprint]
theorem Sper_ι (v : K) :
    (S b P ^ P.per) (ι b P 0 v) = ∑ l : Fin d, b.cK l v • hh b P 1 l := by
  rw [Hyp.Sper_ι b P h.valid h.zero_lt_R h.kind_zero v]
  simp

/-- $`h_{1,l} = \iota_0(\alpha\,t^le + \beta\,t^{l+1}e)` up to $`4\varepsilon_0 + \Gamma_1`, by the
definition of the first shade row:
$`h_{1,l} = \alpha h_{0,l} + \beta h_{0,l+1} + \Gamma_1\varphi_{1,l}`. -/
@[blueprint]
theorem norm_hh_one_sub_le {l : ℕ} (hl : l < d) :
    ‖hh b P 1 l - ι b P 0 (α • (t ^ l) b.e + β • (t ^ (l + 1)) b.e)‖ ≤ 4 * ε0 + Γ1 := by
  have hm : 0 < m := h.m_pos
  have e1 := h.hh_succ hm hl
  rw [pow_zero, mul_one, h.hh_zero hl] at e1
  have hφ : ‖(Γ1 : ℂ) • P.φ (0 + 1) l‖ ≤ Γ1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.Γ_pos.le]
    calc Γ1 * ‖P.φ (0 + 1) l‖ ≤ Γ1 * 1 := mul_le_mul_of_nonneg_left (P.norm_φ_le _ _) h.Γ_pos.le
      _ = Γ1 := mul_one _
  rcases Nat.lt_or_ge (l + 1) d with hlt | hge
  · have e2 : hh b P (0 + 1) l - ι b P 0 (α • (t ^ l) b.e + β • (t ^ (l + 1)) b.e) =
        (Γ1 : ℂ) • P.φ (0 + 1) l := by
      rw [e1, h.hh_zero hlt, map_add, map_smul, map_smul]
      abel
    rw [show (1 : ℕ) = 0 + 1 from rfl, e2]
    have := h.ε_pos
    linarith
  · have hld : l + 1 = d := le_antisymm hl hge
    have e3 : (t ^ (l + 1)) b.e = 0 := by rw [hld, b.pow_zero]; rfl
    have e2 : hh b P (0 + 1) l - ι b P 0 (α • (t ^ l) b.e + β • (t ^ (l + 1)) b.e) =
        β • P.gapv 0 d + (Γ1 : ℂ) • P.φ (0 + 1) l := by
      rw [e1, e3, smul_zero, add_zero, map_smul, hld, h.hh_ge 0 le_rfl]
      abel
    rw [show (1 : ℕ) = 0 + 1 from rfl, e2]
    have e4 : ‖β • P.gapv 0 d‖ ≤ 4 * ε0 := by
      rw [norm_smul]
      have e5 := h.norm_gapv_le_two 0 (le_refl d)
      have e6 : ‖β‖ ≤ 2 := by have := h.hαβ; have := norm_nonneg α; linarith
      calc ‖β‖ * ‖P.gapv 0 d‖ ≤ 2 * (2 * ε0) :=
            mul_le_mul e6 e5 (norm_nonneg _) (by norm_num)
        _ = 4 * ε0 := by ring
    exact (norm_add_le _ _).trans (add_le_add e4 hφ)

/-- *Conversion.* $`\|S^\pi\iota_0 v - \iota_0(\alpha v + \beta tv)\| \le \eta\|v\|`. Indeed
$`S^\pi\iota_0 v = \alpha\,\iota_0 v + \beta\,S\iota_0 v + \Gamma_1\sum_{l<d} c_l(v)\varphi_{1,l}`
up to the gap terms, $`S\iota_0 v` is close to $`\iota_0(tv)`, and $`\Gamma_1` is small. -/
@[blueprint]
theorem conv (v : K) :
    ‖(S b P ^ P.per) (ι b P 0 v) - ι b P 0 (α • v + β • t v)‖ ≤ η * ‖v‖ := by
  have e1 : α • v + β • t v =
      ∑ l : Fin d, b.cK l v • (α • (t ^ (l : ℕ)) b.e + β • (t ^ ((l : ℕ) + 1)) b.e) := by
    calc α • v + β • t v = α • (∑ l : Fin d, b.cK l v • (t ^ (l : ℕ)) b.e) +
          β • (∑ l : Fin d, b.cK l v • (t ^ ((l : ℕ) + 1)) b.e) := by
          rw [b.repr v, ← b.t_apply v]
      _ = _ := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_add, smul_comm α, smul_comm β]
  have e2 : (S b P ^ P.per) (ι b P 0 v) - ι b P 0 (α • v + β • t v) =
      ∑ l : Fin d, b.cK l v •
        (hh b P 1 l - ι b P 0 (α • (t ^ (l : ℕ)) b.e + β • (t ^ ((l : ℕ) + 1)) b.e)) := by
    rw [h.Sper_ι, e1, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_sub]
  rw [e2]
  have hκ := b.κ_nonneg
  calc ‖∑ l : Fin d, b.cK l v •
        (hh b P 1 l - ι b P 0 (α • (t ^ (l : ℕ)) b.e + β • (t ^ ((l : ℕ) + 1)) b.e))‖
      ≤ ∑ l : Fin d, ‖b.cK l v‖ * (4 * ε0 + Γ1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (h.norm_hh_one_sub_le l.2) (norm_nonneg _)
    _ = (∑ l : Fin d, ‖b.cK l v‖) * (4 * ε0 + Γ1) := by rw [Finset.sum_mul]
    _ ≤ b.κ * ‖v‖ * (4 * ε0 + Γ1) :=
        mul_le_mul_of_nonneg_right (b.sum_norm_cK_le v)
          (add_nonneg (mul_nonneg (by norm_num) h.ε_pos.le) h.Γ_pos.le)
    _ = (4 * b.κ * ε0 + b.κ * Γ1) * ‖v‖ := by ring
    _ ≤ η * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        have := h.ε_κ
        have := h.Γ_κ
        linarith

end

end CSys

end Hyp
