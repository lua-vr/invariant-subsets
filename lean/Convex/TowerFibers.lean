import Convex.Tower

/-!
# The tower theorem: fibers and splitting

`convex-ISP-05.tex`, Theorem 5.2 (`thm:tower`): the steps "Fibers" and "Splitting" of the proof of
the tower theorem (\[CL, §5\], \[Exp, §7\]), for a tower in the sense of Definition 5.1.

This file is an adaptation of `lean/Minimal/Tower.lean` (Copyright (c) 2026 Anthropic, PBC, Apache
2.0), lines 171–508, from the record {name}`IspMinimal.Tower` to {name}`ConvexISP.Tower`:
$`\gamma_m = 24 L_{m-1} \tau_m` is replaced by the number $`\Gamma_m` of (T3), and nothing else
changes.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

namespace Tower

variable (P : Tower)

theorem Vm_ι (n : ℕ) (b : P.K n) : P.Vm n (P.ι n b) = b := by
  change Vminus _ _ (P.slots n ((P.slots n).symm (Vmap _ _ b))) = b
  rw [LinearIsometryEquiv.apply_symm_apply, Vminus_Vmap (P.one_le_Dpred n)]

theorem Vp_ι (n : ℕ) (b : P.K n) : P.Vp n (P.ι n b) = b := by
  change Vplus _ _ (P.slots n ((P.slots n).symm (Vmap _ _ b))) = b
  rw [LinearIsometryEquiv.apply_symm_apply, Vplus_Vmap (P.one_le_Dpred n)]

theorem pyth (n : ℕ) (v : P.K (n + 1)) : (‖P.Vm n v‖ ^ 2 + ‖P.Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2 := by
  have := pyth_V (P.one_le_Dpred n) (P.slots n v)
  rwa [LinearIsometryEquiv.norm_map] at this

/-! ## The composite embeddings and the maps $`V^s` -/

/-- $`K_b \subset K_{b+k}`: the composite of the embeddings. -/
def up (b : ℕ) : ∀ k : ℕ, P.K b → P.K (b + k)
  | 0 => id
  | k + 1 => fun a => P.ι (b + k) (up b k a)

theorem up_succ (b k : ℕ) (a : P.K b) : P.up b (k + 1) a = P.ι (b + k) (P.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : P.K b) : ‖P.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

theorem up_sub (b k : ℕ) (a a' : P.K b) : P.up b k (a - a') = P.up b k a - P.up b k a' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, up_succ, up_succ, ih, map_sub]

/-- $`V^{\pm}_{n+1}` according to a sign: `true ↦ V⁺`, `false ↦ V⁻`. -/
def W (n : ℕ) : Bool → (P.K (n + 1) →L[ℂ] P.K n)
  | true => P.Vp n
  | false => P.Vm n

theorem W_V (n : ℕ) (c : Bool) (b : P.K n) : P.W n c (P.ι n b) = b := by
  cases c
  · exact P.Vm_ι n b
  · exact P.Vp_ι n b

/-- Paper: $`V^s = V^{s_{n+1}}_{n+1} \cdots V^{s_N}_N : K_N \to K_n`, for `s : Fin k → Bool` (index
$`0` = top level $`N = b + k`). -/
def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (P.K (b + k) →L[ℂ] P.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Vs b k (Fin.tail s) ∘L P.W (b + k) (s 0)

theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : P.K (b + k + 1)) :
    P.Vs b (k + 1) s v = P.Vs b k (Fin.tail s) (P.W (b + k) (s 0) v) := rfl

theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : P.K (b + k + 1)) :
    P.Vs b (k + 1) (Fin.cons c s) v = P.Vs b k s (P.W (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

/-- Paper: $`V^s a = a` for $`a \in K_n` (from $`V^\pm_m b = b`). -/
theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : P.K b) : P.Vs b k s (P.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, W_V, ih]

/-- Paper, Fibers: "Applying (3) level by level, $`E_s \|V^s u\|^2 \le \|u\|^2`" (as a sum:
$`\sum_s \|V^s u\|^2 \le 2^k \|u\|^2`). -/
theorem sum_norm_sq_Vs_le (b k : ℕ) (u : P.K (b + k)) :
    ∑ s : Fin k → Bool, ‖P.Vs b k s u‖ ^ 2 ≤ 2 ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
    rw [IspMinimal.Tower.sum_cons]
    simp only [Vs_cons_apply, W]
    have h1 := ih (P.Vp (b + k) u)
    have h2 := ih (P.Vm (b + k) u)
    have h3 := P.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

/-- $`\|V^- u\| \le \sqrt 2 \|u\|`, from (3). -/
theorem norm_Vm_le (n : ℕ) (u : P.K (n + 1)) : ‖P.Vm n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := P.pyth n u
  have h2 : ‖P.Vm n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖P.Vp n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- $`\|V^+ u\| \le \sqrt 2 \|u\|`, from (3). -/
theorem norm_Vp_le (n : ℕ) (u : P.K (n + 1)) : ‖P.Vp n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := P.pyth n u
  have h2 : ‖P.Vp n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖P.Vm n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-! ## The operator $`B_- \oplus 0 \oplus \cdots \oplus 0 \oplus B_+` in coordinate-free form, and
$`C = E_s (V^s)^* A_s V^s` -/

/-- `sep n B₊ B₋ = ½((V⁺_{n+1})* B₊ V⁺_{n+1} + (V⁻_{n+1})* B₋ V⁻_{n+1})`: the paper's
$`B_- \oplus 0 \oplus \cdots \oplus 0 \oplus B_+` on $`K_{n+1} = K_n^D`. -/
def sep (n : ℕ) (Bp Bm : P.K n →L[ℂ] P.K n) : P.K (n + 1) →L[ℂ] P.K (n + 1) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint (P.Vp n) ∘L Bp ∘L P.Vp n +
    ContinuousLinearMap.adjoint (P.Vm n) ∘L Bm ∘L P.Vm n)

theorem inner_sep (n : ℕ) (Bp Bm : P.K n →L[ℂ] P.K n) (v w : P.K (n + 1)) :
    ⟪w, P.sep n Bp Bm v⟫_ℂ = (⟪P.Vp n w, Bp (P.Vp n v)⟫_ℂ + ⟪P.Vm n w, Bm (P.Vm n v)⟫_ℂ) / 2 := by
  simp only [sep, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem sep_sub (n : ℕ) (Bp Bm Cp Cm : P.K n →L[ℂ] P.K n) :
    P.sep n Bp Bm - P.sep n Cp Cm = P.sep n (Bp - Cp) (Bm - Cm) := by
  simp only [sep, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ← smul_sub]
  congr 1
  abel

theorem cs2 {a1 a2 b1 b2 A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ B ^ 2) :
    a1 * b1 + a2 * b2 ≤ A * B := by
  have h3 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h4 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h5 : (a1 * b1 + a2 * b2) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; exact h3.trans h4
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h5 (mul_nonneg hA hB))

/-- $`|\langle w, (B_- \oplus 0 \oplus \cdots \oplus 0 \oplus B_+) v\rangle| \le M\|v\|\|w\|` when
$`\|B_\pm\| \le M` (Cauchy–Schwarz and (3)). -/
theorem inner_sep_le (n : ℕ) (Bp Bm : P.K n →L[ℂ] P.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M)
    (v w : P.K (n + 1)) : ‖⟪w, P.sep n Bp Bm v⟫_ℂ‖ ≤ M * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  rw [inner_sep, norm_div, Complex.norm_ofNat]
  have e1 : ‖⟪P.Vp n w, Bp (P.Vp n v)⟫_ℂ‖ ≤ ‖P.Vp n w‖ * (M * ‖P.Vp n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bp.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  have e2 : ‖⟪P.Vm n w, Bm (P.Vm n v)⟫_ℂ‖ ≤ ‖P.Vm n w‖ * (M * ‖P.Vm n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))
  have e3 := norm_add_le ⟪P.Vp n w, Bp (P.Vp n v)⟫_ℂ ⟪P.Vm n w, Bm (P.Vm n v)⟫_ℂ
  have hv := P.pyth n v
  have hw := P.pyth n w
  have key : ‖P.Vp n w‖ * ‖P.Vp n v‖ + ‖P.Vm n w‖ * ‖P.Vm n v‖ ≤
      (Real.sqrt 2 * ‖w‖) * (Real.sqrt 2 * ‖v‖) :=
    cs2 (by positivity) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key' : M * (‖P.Vp n w‖ * ‖P.Vp n v‖ + ‖P.Vm n w‖ * ‖P.Vm n v‖) ≤ M * (2 * ‖w‖ * ‖v‖) := by
    refine mul_le_mul_of_nonneg_left (key.trans_eq ?_) hM
    rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖v‖) = (Real.sqrt 2 * Real.sqrt 2) * ‖w‖ * ‖v‖ by ring,
      hsq]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Paper, §2 ("its norm is $`\max \|A_\pm\|`") and Splitting ("costs
$`\max_\pm \|A_\pm - C_\pm\|`"), as: `‖B±‖ ≤ M ⇒ ‖sep B₊ B₋‖ ≤ M`. -/
theorem norm_sep_le (n : ℕ) (Bp Bm : P.K n →L[ℂ] P.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) :
    ‖P.sep n Bp Bm‖ ≤ M :=
  IspMinimal.Tower.opNorm_le_of_inner_le _ ((norm_nonneg _).trans hp) (P.inner_sep_le n Bp Bm hp hm)

/-- (T3) Split with the coordinate-free form of
$`A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+`. -/
theorem slotSep_eq_sep (n : ℕ) (Ap Am : P.K n →L[ℂ] P.K n) :
    slotSep (P.slots n) Am Ap = P.sep n Ap Am := by
  ext v
  refine ext_inner_left ℂ fun w => ?_
  rw [inner_sep, slotSep_apply, ← (P.slots n).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    inner_sepOp_V (P.one_le_Dpred n)]
  rfl

theorem split_op (n : ℕ) (Ap Am : P.K n →L[ℂ] P.K n) (hAp : Ap ∈ I1 (P.t n))
    (hAm : Am ∈ I1 (P.t n)) :
    ∃ G ∈ I1 (P.t (n + 1)), ‖G - P.sep n Ap Am‖ ≤ P.Γ (n + 1) := by
  obtain ⟨G, hG, h⟩ := P.split n Am hAm Ap hAp
  exact ⟨G, hG, by rwa [← slotSep_eq_sep]⟩

/-- Paper: $`C = E_s (V^s)^* A_s V^s`, defined by "sort by $`s_N`":
$`C = C_- \oplus 0 \oplus \cdots \oplus 0 \oplus C_+` with $`C_\pm` the same construction at height
$`k` for the sub-families $`s \mapsto A_{(\pm, s)}`. The averaging formula is `inner_Cop`. -/
def Cop (b : ℕ) : ∀ k : ℕ, ((Fin k → Bool) → (P.K b →L[ℂ] P.K b)) → (P.K (b + k) →L[ℂ] P.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => P.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

/-- Paper: $`\langle Cv, w\rangle = E_s \langle A_s V^s v, V^s w\rangle`, i.e.
$`\langle w, C v\rangle = 2^{-k} \sum_s \langle V^s w, A_s V^s v\rangle`. -/
theorem inner_Cop (b k : ℕ) (A : (Fin k → Bool) → (P.K b →L[ℂ] P.K b)) (v w : P.K (b + k)) :
    ⟪w, P.Cop b k A v⟫_ℂ = (∑ s, ⟪P.Vs b k s w, A s (P.Vs b k s v)⟫_ℂ) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (P.inner_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, IspMinimal.Tower.sum_cons]
    simp only [Vs_cons_apply, W]
    rw [pow_succ]
    field_simp

/-- Paper: $`\rho_N := \sum_{n<m\le N} \gamma_m` with $`n = b`, $`N = b + k`:
`rho b k = Σ_{j<k} γ_{b+1+j}`. -/
def rho (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, P.Γ (b + 1 + j)

theorem rho_zero (b : ℕ) : P.rho b 0 = 0 := by simp [rho]

theorem rho_succ (b k : ℕ) : P.rho b (k + 1) = P.rho b k + P.Γ (b + k + 1) := by
  rw [rho, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

/-- **Splitting** (paper): for any family $`A_s \in I_1(T_n)` there is $`A \in I_1(T_N)` with
$`\|A - C\| \le \rho_N`. -/
theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (P.K b →L[ℂ] P.K b))
    (hA : ∀ s, A s ∈ I1 (P.t b)) :
    ∃ A' ∈ I1 (P.t (b + k)), ‖A' - P.Cop b k A‖ ≤ P.rho b k := by
  induction k with
  | zero =>
    -- "For N = n take A = C."
    exact ⟨A Fin.elim0, hA _, by simp [Cop, rho_zero]⟩
  | succ k ih =>
    -- "sort by s_N: … C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1"
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun s => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun s => hA _)
    -- "Split costs γ_N"
    obtain ⟨G, hG, hG'⟩ := P.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    -- "Replacing C± by A± costs max ‖A± − C±‖ ≤ ρ_{N−1}"
    have h1 : ‖P.sep (b + k) Ap Am - P.Cop b (k + 1) A‖ ≤ P.rho b k := by
      simp only [Cop]
      rw [sep_sub]
      exact P.norm_sep_le _ _ _ hp hm
    rw [rho_succ]
    calc ‖G - P.Cop b (k + 1) A‖
        = ‖(G - P.sep (b + k) Ap Am) + (P.sep (b + k) Ap Am - P.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - P.sep (b + k) Ap Am‖ + ‖P.sep (b + k) Ap Am - P.Cop b (k + 1) A‖ := norm_add_le _ _
      _ ≤ P.Γ (b + k + 1) + P.rho b k := add_le_add hG' h1
      _ = P.rho b k + P.Γ (b + k + 1) := add_comm _ _

/-! ## Fibers -/

theorem sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Fibers** (paper).  Base level $`b` (the paper's $`n - 1`), so Reach is used for the block
$`K_{b+1} = K_b^D` with constant $`\mu_{b+1}`; height $`k`, so $`N = b + 1 + k`; $`a_0, b_0 \in K_b`
are the paper's $`a = P_{n-1}\xi`, $`b = P_{n-1}\zeta` seen in $`K_{n-1}`, with
$`7/8 \le \|a_0\| \le 1` (from $`\|\xi\| = 1`, $`\|\xi - a\| \le 1/8`); $`v, w \in K_N` with
$`\|v - a\|, \|w - b\| \le 1/8`. Conclusion: a family $`A_s \in I_1(T_{b+1})` whose averaged
operator $`C` has $`\operatorname{Re}\langle Cv, w\rangle \ge \mu_{b+1}/2`. -/
theorem fibers (b k : ℕ) (a0 b0 : P.K b) (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖) (v w : P.K (b + 1 + k))
    (hv : ‖v - P.up (b + 1) k (P.ι b a0)‖ ≤ 1 / 8) (hw : ‖w - P.up (b + 1) k (P.ι b b0)‖ ≤ 1 / 8) :
    ∃ A : (Fin k → Bool) → (P.K (b + 1) →L[ℂ] P.K (b + 1)),
      (∀ s, A s ∈ I1 (P.t (b + 1))) ∧ P.μ (b + 1) / 2 ≤ (⟪w, P.Cop (b + 1) k A v⟫_ℂ).re := by
  classical
  set a := P.ι b a0 with ha_def
  set bb := P.ι b b0 with hb_def
  set μ := P.μ (b + 1) with hμ_def
  have hμ : 0 < μ := P.μ_pos _
  have hna : ‖a‖ = ‖a0‖ := (P.ι b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (P.ι b).norm_map b0
  -- the good sign strings
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖P.Vs (b + 1) k s v - a‖ < 1 / 4 ∧ ‖P.Vs (b + 1) k s w - bb‖ < 1 / 4
  -- "Reach gives A_s ∈ I₁(T_n) with Re⟨A_s V^s v, V^s w⟩ ≥ µ"
  have hgood : ∀ s, good s → ∃ As ∈ I1 (P.t (b + 1)),
      μ ≤ (⟪P.Vs (b + 1) k s w, As (P.Vs (b + 1) k s v)⟫_ℂ).re := by
    rintro s ⟨h1, h2⟩
    refine P.reach b _ _ ?_ ?_ ?_ ?_
    · -- ‖V^s v‖ ≤ 5/4 ≤ 2
      have := norm_le_norm_add_norm_sub' (P.Vs (b + 1) k s v) a
      linarith
    · have := norm_le_norm_add_norm_sub' (P.Vs (b + 1) k s w) bb
      linarith
    · -- ‖V⁻ V^s v‖ ≥ ‖V⁻ a‖ − √2/4 = ‖a0‖ − √2/4 ≥ 7/8 − √2/4 > 1/2
      change 1 / 2 ≤ ‖P.Vm b (P.Vs (b + 1) k s v)‖
      have e1 : P.Vm b (P.Vs (b + 1) k s v) = a0 + P.Vm b (P.Vs (b + 1) k s v - a) := by
        rw [map_sub, ha_def, P.Vm_ι]; abel
      have e2 := P.norm_Vm_le b (P.Vs (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(P.Vm b (P.Vs (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
    · change 1 / 2 ≤ ‖P.Vp b (P.Vs (b + 1) k s w)‖
      have e1 : P.Vp b (P.Vs (b + 1) k s w) = b0 + P.Vp b (P.Vs (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, P.Vp_ι]; abel
      have e2 := P.norm_Vp_le b (P.Vs (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(P.Vp b (P.Vs (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  -- "Put A_s = 0 otherwise."
  let A : (Fin k → Bool) → (P.K (b + 1) →L[ℂ] P.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ I1 (P.t (b + 1)) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact zero_mem_I1 _
  refine ⟨A, hA, ?_⟩
  -- pointwise: Re⟨A_s V^s v, V^s w⟩ ≥ µ (1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)
  have hpt : ∀ s, μ * (1 - 16 * ‖P.Vs (b + 1) k s v - a‖ ^ 2 - 16 * ‖P.Vs (b + 1) k s w - bb‖ ^ 2)
      ≤ (⟪P.Vs (b + 1) k s w, A s (P.Vs (b + 1) k s v)⟫_ℂ).re := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith [sq_nonneg ‖P.Vs (b + 1) k s v - a‖, sq_nonneg ‖P.Vs (b + 1) k s w - bb‖]
    · simp only [A, h, ↓reduceDIte, zero_apply, inner_zero_right, Complex.zero_re]
      -- one of the two distances is ≥ 1/4
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖P.Vs (b + 1) k s v - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖P.Vs (b + 1) k s w - bb‖]
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖P.Vs (b + 1) k s w - bb‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖P.Vs (b + 1) k s v - a‖]
  -- "E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64" (by (3))
  have hva : ∑ s : Fin k → Bool, ‖P.Vs (b + 1) k s v - a‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, P.Vs (b + 1) k s v - a = P.Vs (b + 1) k s (v - P.up (b + 1) k a) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (P.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  have hwb : ∑ s : Fin k → Bool, ‖P.Vs (b + 1) k s w - bb‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, P.Vs (b + 1) k s w - bb = P.Vs (b + 1) k s (w - P.up (b + 1) k bb) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (P.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  -- average
  rw [inner_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (⟪P.Vs (b + 1) k s w, A s (P.Vs (b + 1) k s v)⟫_ℂ).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

end ConvexISP
