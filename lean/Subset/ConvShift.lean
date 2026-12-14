import Subset.ConvRows

/-!
# The conversion step: the row shift

§4 of `overleaf/subset.tex`, proof of Proposition 4.1 (`prop:conversion`), "The row shift":
the operator $`A` (`convA`), (4.5) `eq:A-norm`, and the comparison of $`S^c` with $`A` on the
coordinates (gaps, last head, intermediate heads, old head).
-/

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

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c
local notation "hh" => d + convL q

variable (t e q ϑ τ Γ m γ c) in
/-- The part of $`A` off the old head: $`\varphi_{s,i} \mapsto \varphi_{s+1,i}` on the gaps,
$`\varphi_{s,i} \mapsto \vartheta \varphi_{s+1,i}` on the heads of the rows $`s \ge 1`, and $`0` on
the old head (recall $`\varphi_{m+1,i} = 0`). -/
def convA' : (𝔊).E →L[ℂ] (𝔊).E :=
  tab fun p : Fin (𝔊).rstar × Fin (𝔊).c =>
    ((if (p.2 : ℕ) < d then (if (p.1 : ℕ) = 0 then 0 else ϑ) else 1 : ℝ) : ℂ)
      • (𝔊).φ ((p.1 : ℕ) + 1) p.2

variable (t e q ϑ τ Γ m γ c) in
/-- The operator $`A` of the proof of Proposition 4.1: $`A J = J q(t)`;
$`A \varphi_{s,i} = \varphi_{s+1,i}` on the gaps of the rows $`s < m`;
$`A \varphi_{s,i} = \vartheta \varphi_{s+1,i}` on the heads of the rows $`1 \le s < m`; $`A = 0` on
the head and on the gap of row $`m`. -/
def convA : (𝔊).E →L[ℂ] (𝔊).E :=
  (𝔊).J 0 ∘L aeval t q ∘L (𝔊).Ja 0 + convA' t e q ϑ τ Γ m γ c

local notation "𝔄'" => convA' t e q ϑ τ Γ m γ c
local notation "𝔄" => convA t e q ϑ τ Γ m γ c

theorem convA'_φ {r i : ℕ} (hr : r ≤ m) (hi : i < c) :
    𝔄' ((𝔊).φ r i) =
      ((if i < d then (if r = 0 then 0 else ϑ) else 1 : ℝ) : ℂ) • (𝔊).φ (r + 1) i := by
  rw [(𝔊).φ_of_lt (show r < (𝔊).rstar from Nat.lt_succ_of_le hr) (show i < (𝔊).c from hi), convA',
    tab_single]

theorem Ja_convA' (x : (𝔊).E) : (𝔊).Ja 0 (𝔄' x) = 0 := by
  rw [convA', tab_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_smul, (𝔊).Ja_φ_eq_zero (Or.inl (Nat.succ_ne_zero _).symm), smul_zero, smul_zero]

theorem convA'_J (P : ConvPar t e q ϑ τ Γ m γ c) (v : K) : 𝔄' ((𝔊).J 0 v) = 0 := by
  rw [Grid.J_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc := P.lt_c
  rw [map_smul, convA'_φ (Nat.zero_le m) (by have := i.2; omega), ite_eq_left i.2, ite_eq_left rfl,
    Complex.ofReal_zero, zero_smul, smul_zero]

/-- (4.5) `eq:A-norm`, second part: $`A J = J q(t)`. -/
theorem convA_J (P : ConvPar t e q ϑ τ Γ m γ c) (v : K) :
    𝔄 ((𝔊).J 0 v) = (𝔊).J 0 (aeval t q v) := by
  have hc := P.lt_c
  rw [convA, _root_.add_apply, convA'_J P, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega)]

theorem Ja_convA (P : ConvPar t e q ϑ τ Γ m γ c) (x : (𝔊).E) :
    (𝔊).Ja 0 (𝔄 x) = aeval t q ((𝔊).Ja 0 x) := by
  have hc := P.lt_c
  rw [convA, _root_.add_apply, map_add, Ja_convA', add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega)]

/-- $`A` off the old head. -/
theorem convA_of_Ja {x : (𝔊).E} (hx : (𝔊).Ja 0 x = 0) : 𝔄 x = 𝔄' x := by
  rw [convA, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx,
    map_zero, map_zero, zero_add]

theorem convA_φ {r i : ℕ} (hr : r ≤ m) (hi : i < c) (h : r ≠ 0 ∨ d ≤ i) :
    𝔄 ((𝔊).φ r i) =
      ((if i < d then (if r = 0 then 0 else ϑ) else 1 : ℝ) : ℂ) • (𝔊).φ (r + 1) i := by
  rw [convA_of_Ja ((𝔊).Ja_φ_eq_zero (h.imp (fun h' => Ne.symm h') id)), convA'_φ hr hi]

theorem norm_convA'_le (hϑ : 1 ≤ ϑ) : ‖𝔄'‖ ≤ ϑ := by
  have hϑ0 : 0 ≤ ϑ := zero_le_one.trans hϑ
  refine Hyp.norm_tab_le_of_orth _ ϑ hϑ0 (fun p => ?_) (fun p p' hp => ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(if (p.2 : ℕ) < d then (if (p.1 : ℕ) = 0 then 0 else ϑ) else 1 : ℝ)| ≤ ϑ := by
      split_ifs
      · rw [abs_zero]; exact hϑ0
      · rw [abs_of_nonneg hϑ0]
      · rw [abs_one]; exact hϑ
    exact (mul_le_mul h1 ((𝔊).norm_φ_le _ _) (norm_nonneg _) hϑ0).trans (by rw [mul_one])
  · have h0 : ⟪(𝔊).φ ((p.1 : ℕ) + 1) p.2, (𝔊).φ ((p'.1 : ℕ) + 1) p'.2⟫_ℂ = 0 := by
      rw [(𝔊).inner_φ_φ]
      refine ite_eq_right ?_
      rintro ⟨h1, h2, -⟩
      exact hp (Prod.ext (Fin.ext (Nat.succ_injective h1)) (Fin.ext h2))
    rw [inner_smul_left, inner_smul_right, h0, mul_zero, mul_zero]

/-- *Eq. (4.5)* (`eq:A-norm`), first part: $`\|A\| \le \max\{\|q(t)\|, \vartheta\}`. -/
theorem norm_convA_le (P : ConvPar t e q ϑ τ Γ m γ c) : ‖𝔄‖ ≤ max ‖aeval t q‖ ϑ := by
  have hc := P.lt_c
  refine Hyp.norm_le_of_blocks ({0} : Finset ℕ) (𝔊).J (𝔊).Ja
    (fun j _ x v => (𝔊).inner_J_left j v x) ?_ ?_ 𝔄 (aeval t q) 𝔄' _ ?_ ?_ (le_max_left _ _)
    ((norm_convA'_le P.one_le_ϑ).trans (le_max_right _ _))
  · intro j hj v
    rw [Finset.mem_singleton.1 hj]
    exact (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega) v
  · intro j hj k hk hjk
    rw [Finset.mem_singleton.1 hj, Finset.mem_singleton.1 hk] at hjk
    exact absurd rfl hjk
  · intro j hj v
    rw [Finset.mem_singleton.1 hj]
    exact convA_J P v
  · intro x hx
    refine ⟨convA_of_Ja (hx 0 (Finset.mem_singleton_self 0)), fun j hj => ?_⟩
    rw [Finset.mem_singleton.1 hj]
    exact Ja_convA' _

/-- *Eq. (4.5)* (`eq:A-norm`), third part: $`A^* J = J q(t)^*`. -/
theorem adjoint_convA_comp_J (P : ConvPar t e q ϑ τ Γ m γ c) :
    adjoint 𝔄 ∘L (𝔊).J 0 = (𝔊).J 0 ∘L adjoint (aeval t q) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun x => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, (𝔊).inner_J_left, (𝔊).inner_J_left, Ja_convA P,
    ContinuousLinearMap.adjoint_inner_left]

/-! ## The comparison of $`S^c` with $`A` on the coordinates -/

/-- On the gaps, $`S^c = A`. -/
theorem convGrid_Sc_gap (P : ConvPar t e q ϑ τ Γ m γ c) {r i : ℕ} (hr : r ≤ m) (hi : d ≤ i)
    (hic : i < c) : ((𝔊).S ^ c) ((𝔊).φ r i) = 𝔄 ((𝔊).φ r i) := by
  have h1 : ((𝔊).S ^ c) ((𝔊).φ r i) = ((γ * rho τ d ^ i : ℝ) : ℂ)⁻¹ • (𝔊).h (r + 1) i :=
    (𝔊).Sc_φ_gap P.valid (Nat.lt_succ_of_le hr) (by rw [convGrid_n]; exact hi) hic
  have hne : ((γ * rho τ d ^ i : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos P.γ_pos (pow_pos P.ρ_pos _)).ne'
  rw [h1, convA_φ hr hic (Or.inr hi), ite_eq_right (not_lt.2 hi), Complex.ofReal_one, one_smul]
  rcases Nat.lt_or_ge r m with hrm | hrm
  · rw [convGrid_h_gap hrm hi, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have hrm' : r = m := le_antisymm hr hrm
    have hφ : (𝔊).φ (m + 1) i = 0 := (𝔊).φ_eq_zero (fun h => absurd h.1 (lt_irrefl _))
    rw [hrm', convGrid_h_last, smul_zero, hφ]

theorem convGrid_Sc_last_aux (P : ConvPar t e q ϑ τ Γ m γ c) {s : ℕ} (hs : s + 1 = m) {i : ℕ}
    (hi : i < d) : ((𝔊).S ^ c) ((𝔊).φ (s + 1) i) = 𝔄 ((𝔊).φ (s + 1) i) := by
  have hc := P.lt_c
  have h1 : ((𝔊).S ^ c) ((𝔊).φ (s + 1) i) = (convG Γ ϑ (s + 1) : ℂ)⁻¹ • ((𝔊).h (s + 1 + 1) i -
      psum (convL q) (C (convW m (s + 1) : ℂ) * q) (fun k => (𝔊).h (s + 1) (i + k))) :=
    (𝔊).Sc_φ_recur P.valid (show s + 1 < m + 1 by omega) (convGrid_head_succ s) hi
  have hw : convW m (s + 1) = 0 := by rw [hs, convW_self]
  have hφ : (𝔊).φ (s + 1 + 1) i = 0 :=
    (𝔊).φ_eq_zero (fun h => absurd h.1 (by show ¬(s + 1 + 1 < m + 1); omega))
  rw [h1, (𝔊).h_of_le (show m + 1 ≤ s + 1 + 1 by omega), hw, Complex.ofReal_zero, map_zero, zero_mul,
    convA_φ (by omega) (by omega) (Or.inl (Nat.succ_ne_zero _)), hφ, smul_zero]
  simp [psum]

/-- On the head of row $`m`, $`S^c = 0 = A`. -/
theorem convGrid_Sc_last (P : ConvPar t e q ϑ τ Γ m γ c) {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).φ m i) = 𝔄 ((𝔊).φ m i) := by
  have hm := P.two_le_m
  have h := convGrid_Sc_last_aux P (s := m - 1) (by omega) hi
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- On the head of a row $`1 \le s < m`:
$`(S^c - A) \varphi_{s,i} = ((w_{s+1} - w_s)/G_s) \sum_j q_j h_{s,i+j} = -(1/((m-1) G_s)) \Upsilon_s q(F) e'_i`. -/
theorem convGrid_Sc_head (P : ConvPar t e q ϑ τ Γ m γ c) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < m)
    {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).φ s i) - 𝔄 ((𝔊).φ s i) =
      ((-(1 / (((m : ℝ) - 1) * convG Γ ϑ s)) : ℝ) : ℂ) •
        (𝔊).Υ hh s (aeval (truncShift hh) q (stdv hh i)) := by
  have hc := P.lt_c
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h1 : ((𝔊).S ^ c) ((𝔊).φ (s' + 1) i) = (convG Γ ϑ (s' + 1) : ℂ)⁻¹ • ((𝔊).h (s' + 1 + 1) i -
      psum (convL q) (C (convW m (s' + 1) : ℂ) * q) (fun k => (𝔊).h (s' + 1) (i + k))) :=
    (𝔊).Sc_φ_recur P.valid (Nat.succ_lt_succ hs.le) (convGrid_head_succ s') hi
  have hG := convG_pos P.Γ_pos P.ϑ_pos (s' + 1)
  have hGne : (convG Γ ϑ (s' + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG.ne'
  have hΥ : (𝔊).Υ hh (s' + 1) (aeval (truncShift hh) q (stdv hh i)) =
      psum (convL q) q (fun k => (𝔊).h (s' + 1) (i + k)) := by
    rw [aeval_truncShift_stdv _ q (natDegree_le_convL q), map_psum]
    exact psum_congr _ _ fun j hj => (𝔊).Υ_stdv _ (by omega)
  rw [h1, hΥ, convGrid_h_succ hs hi, psum_C_mul, convA_φ hs.le (by omega)
    (Or.inl (Nat.succ_ne_zero _)), ite_eq_left hi, ite_eq_right (Nat.succ_ne_zero _),
    convG_succ Γ ϑ hs1]
  set Ψ := psum (convL q) q (fun k => (𝔊).h (s' + 1) (i + k))
  have hw : ((-(1 / (((m : ℝ) - 1) * convG Γ ϑ (s' + 1))) : ℝ) : ℂ) =
      (convG Γ ϑ (s' + 1) : ℂ)⁻¹ * ((convW m (s' + 1 + 1) : ℂ) - (convW m (s' + 1) : ℂ)) := by
    rw [← Complex.ofReal_sub, convW_succ_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast P.two_le_m
    have : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have e1 : (convG Γ ϑ (s' + 1) : ℂ)⁻¹ * ((ϑ * convG Γ ϑ (s' + 1) : ℝ) : ℂ) = (ϑ : ℂ) := by
    push_cast
    field_simp
  rw [hw, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, e1, mul_sub, sub_smul]
  abel

/-- On the old head: $`S^c J t^i e - J q(t) t^i e` consists of $`\Gamma \varphi_{1,i}` and of the
gap vectors $`q_j h_{0,i+j}` with $`i + j \ge d`. -/
theorem convGrid_Sc_old (P : ConvPar t e q ϑ τ Γ m γ c) {i : ℕ} (hi : i < d) :
    ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t q ((t ^ i) e)) =
      (Γ : ℂ) • (𝔊).φ 1 i + psum (convL q) q (fun j =>
        if i + j < d then 0 else ((γ * rho τ d ^ (i + j) : ℝ) : ℂ) • (𝔊).φ 0 (i + j)) := by
  have hm := P.two_le_m
  have h1 : ((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) = ((1 : ℝ) : ℂ)⁻¹ • (𝔊).h (0 + 1) i :=
    (𝔊).Sc_J_pow P.valid (Nat.succ_pos m) convGrid_head_zero hi
  have h2 : aeval t q ((t ^ i) e) = psum (convL q) q (fun j => (t ^ (i + j)) e) := by
    rw [psum_eq_of_natDegree_le le_rfl (natDegree_le_convL q), aeval_eq_sum_range,
      _root_.sum_apply, psum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_apply, add_comm i j, pow_add]
    rfl
  rw [h1, h2, convGrid_h_succ (by omega) hi, convW_one hm, convG_one, Complex.ofReal_one, inv_one,
    one_smul, one_smul, map_psum, add_sub_right_comm, ← psum_sub, add_comm]
  congr 1
  refine psum_congr _ _ fun j _ => ?_
  by_cases hij : i + j < d
  · rw [ite_eq_left hij, convGrid_h_zero hij, sub_self]
  · rw [ite_eq_right hij, convGrid_h_gap (Nat.zero_le m) (not_lt.1 hij),
      pow_eq_zero_of_le (not_lt.1 hij) P.block.pow_finrank, _root_.zero_apply, map_zero, sub_zero]

/-- The old-head error: $`\|S^c J t^i e - J q(t) t^i e\| \le \Gamma + \gamma \rho^h |q|_1`. -/
theorem norm_convGrid_Sc_old_le (P : ConvPar t e q ϑ τ Γ m γ c) {i : ℕ} (hi : i < d) :
    ‖((𝔊).S ^ c) ((𝔊).J 0 ((t ^ i) e)) - (𝔊).J 0 (aeval t q ((t ^ i) e))‖ ≤
      Γ + γ * rho τ d ^ hh * l1 q := by
  rw [convGrid_Sc_old P hi]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.Γ_pos]
    exact (mul_le_mul_of_nonneg_left ((𝔊).norm_φ_le _ _) P.Γ_pos.le).trans (by rw [mul_one])
  · rw [mul_comm]
    refine norm_psum_le _ _ _ fun j hj => ?_
    have hB : 0 ≤ γ * rho τ d ^ hh := mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _)
    split_ifs
    · rw [norm_zero]; exact hB
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos P.γ_pos (pow_pos P.ρ_pos _))]
      refine (mul_le_mul_of_nonneg_left ((𝔊).norm_φ_le _ _)
        (mul_nonneg P.γ_pos.le (pow_nonneg P.ρ_pos.le _))).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_ρ (by omega)) P.γ_pos.le

/-- The old-head part of (4.6): $`\|(S^c - A) J\| \le \kappa (\Gamma + \gamma \rho^h |q|_1)`. -/
theorem norm_Sc_sub_convA_comp_J_le (P : ConvPar t e q ϑ τ Γ m γ c) :
    ‖((𝔊).S ^ c - 𝔄) ∘L (𝔊).J 0‖ ≤ κ t e * (Γ + γ * rho τ d ^ hh * l1 q) := by
  refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
  rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, convA_J P]
  exact norm_convGrid_Sc_old_le P hi

/-- Proposition 4.1(c), first assertion: $`J^* S^c J = q(t)` (with `J^* = Ja 0`). -/
theorem convGrid_compress (P : ConvPar t e q ϑ τ Γ m γ c) :
    (𝔊).Ja 0 ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0 = aeval t q := by
  have hc := P.lt_c
  have h0 : ‖(𝔊).Ja 0 ∘L ((𝔊).S ^ c - 𝔄) ∘L (𝔊).J 0‖ ≤ κ t e * 0 := by
    refine P.block.norm_le_κ_mul _ _ fun i hi => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply,
      convA_J P, convGrid_Sc_old P hi, map_add, map_smul,
      (𝔊).Ja_φ_eq_zero (Or.inl zero_ne_one), smul_zero, zero_add, map_psum]
    have : psum (convL q) q (fun k => (𝔊).Ja 0
        (if i + k < d then 0 else ((γ * rho τ d ^ (i + k) : ℝ) : ℂ) • (𝔊).φ 0 (i + k))) =
        psum (convL q) q (fun _ => (0 : K)) := by
      refine psum_congr _ _ fun j _ => ?_
      split_ifs with hij
      · exact map_zero _
      · rw [map_smul, (𝔊).Ja_φ_eq_zero (Or.inr (not_lt.1 hij)), smul_zero]
    rw [this, psum_zero, norm_zero]
  rw [mul_zero] at h0
  have h1 := norm_le_zero_iff.1 h0
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := DFunLike.congr_fun h1 v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub,
    convA_J P, (𝔊).Ja_J (Nat.succ_pos m) (show d ≤ c by omega), _root_.zero_apply,
    sub_eq_zero] at h2
  exact h2

end Subset
