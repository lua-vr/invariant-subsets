import Minimal.Main
import Mathlib
import Blueprint.PaperEnv
import VersoBlueprint

/-!
# Towers with super-decay

`convex-ISP-05.tex`, §5 "Towers with super-decay", first part: blocks and slots (§5.1), Definition
5.1 (`def:tower`, axioms (T1)–(T4), (T5)), the limit space, amplifications, the limit operator and
the estimates (5.1) (`eq:T-tail`).

Dictionary with `lean/Minimal/` (the Lean development of the coupled-block construction):

* block $`(K, t)` of size $`d`: `IspMinimal.IsBlock t d` (cyclic vector with annihilator `X ^ d`);
* $`I(t)`, $`I_1(t)`: `IspMinimal.Alg2 t`, `IspMinimal.I1 t`;
* $`K^D`: `IspMinimal.Pw (D - 1) K` (`Pw m K` has $`m + 1` slots);
* $`A \otimes I_D`, $`V_\pm`, $`\iota`: {name}`IspMinimal.lift`,
  {name (full := IspMinimal.Vminus)}`Vminus`, {name (full := IspMinimal.Vplus)}`Vplus`,
  {name (full := IspMinimal.Vmap)}`Vmap`;
* $`A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+`: `IspMinimal.sepOp m A₊ A₋` (note the order of
  the arguments);
* $`L(t)`: `ConvexISP.L t` below, the paper's supremum of $`\sum j|a_j|`.  `Minimal/` uses
  instead _some_ bound `Lconst t` (a choice) of $`\sum (i+1)|c_i|`, $`q_A = z^2 \sum c_i z^i`;
  `L_le_two_Lconst` and `coeffBound_L` compare the two;
* tower: `ConvexISP.Tower` below is Definition 5.1 literally, with $`K_n = K_{n-1}^{D_n}`
  expressed by an isometric isomorphism `slots`. {name}`IspMinimal.Tower` is a different record: it
  keeps only consequences of (T1)–(T3) and has the bookkeeping of the construction as fields
  ($`\tau_0 = \mu_0 = 1`,
  $`\gamma_{n+1} = 24 L_n \tau_{n+1} \le 2^{-n-3} \min(\mu_0, \dots, \mu_n)`,
  $`\|T_n\| + \tau_{n+1} \le 1`), which do not follow from (T1)–(T4).

The limit space is any complete $`H` with isometries `J n : K_n → H` compatible with $`\iota` and of
dense union (`IspMinimal.IsEmbed P.ι J`); {name}`IspMinimal.exists_embed` provides one on
$`\ell^2(\mathbb N, \mathbb C)`.
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

/-! ## Blocks and slots (§5.1) -/

section Block

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The numbers $`\sum_{j=2}^{d-1} j|a_j|` for the polynomials $`q_A = \sum_{j=2}^{d-1} a_j z^j`
with $`\|q_A(t)\| \le 1`. -/
def Lset (t : K →L[ℂ] K) : Set ℝ :=
  {x | ∃ q : ℂ[X], X ^ 2 ∣ q ∧ q.natDegree < finrank ℂ K ∧ ‖aeval t q‖ ≤ 1 ∧ x = ell q}

/-- Every $`A\in\mathcal I(t)` is $`A=q_A(t)` for a unique polynomial
$`q_A(z)=\sum_{j=2}^{d-1}a_jz^j`, and
$$`L(t)=\max\Bigl\{1,\ \sup_{A\in\mathcal I_1(t)}\sum_{j=2}^{d-1}j\,|a_j|\Bigr\}`
is finite, because $`\mathcal I(t)` is finite-dimensional. -/
@[blueprint "def:coefficient-bound"]
def L (t : K →L[ℂ] K) : ℝ := max 1 (sSup (Lset t))

theorem one_le_L (t : K →L[ℂ] K) : 1 ≤ L t := le_max_left _ _

end Block

section Slots

variable {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {m : ℕ}

/-- Let $`D\ge3`. The orthogonal sum $`K^D` of $`D` copies of $`K` consists of the vectors
$`v=(v_0,\dots,v_{D-1})` with $`v_s\in K`; the $`s`th copy is _slot_ $`s`. For $`b\in K` we write
$`[b]_s` for the vector with $`b` in slot $`s` and $`0` elsewhere. For $`A\in\mathcal B(K)` the
operator $`A\otimes I_D` acts as $`A` in every slot. Let $`\iota_-b=[b]_0` and
$`\iota_+b=[b]_{D-1}`, let $`E_\pm=\iota_\pm\iota_\pm^*` be the orthogonal projections onto the
first and the last slot, and put
$$`\iota=\tfrac1{\sqrt2}(\iota_-+\iota_+),\qquad V_\pm=\sqrt2\,\iota_\pm^*,\qquad
A_-\oplus0\oplus\cdots\oplus0\oplus A_+ =\iota_-A_-\iota_-^*+\iota_+A_+\iota_+^*`
for $`A_\pm\in\mathcal B(K)`. Thus $`\iota\colon K\to K^D` is an isometry with $`(A\otimes
I_D)\iota=\iota A`, and $`V_\pm\iota=I_K`. -/
@[blueprint "def:slots"]
def slotLift (e : K' ≃ₗᵢ[ℂ] Pw m K) (A : K →L[ℂ] K) : K' →L[ℂ] K' :=
  e.symm.toLinearIsometry.toContinuousLinearMap ∘L IspMinimal.lift m A ∘L
    e.toLinearIsometry.toContinuousLinearMap

/-- $`V_- = \sqrt{2}\,\iota_-^*` on $`K' \cong K^D`. -/
def slotVm (e : K' ≃ₗᵢ[ℂ] Pw m K) : K' →L[ℂ] K :=
  Vminus m K ∘L e.toLinearIsometry.toContinuousLinearMap

/-- $`V_+ = \sqrt{2}\,\iota_+^*` on $`K' \cong K^D`. -/
def slotVp (e : K' ≃ₗᵢ[ℂ] Pw m K) : K' →L[ℂ] K :=
  Vplus m K ∘L e.toLinearIsometry.toContinuousLinearMap

/-- $`A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+ = \iota_- A_- \iota_-^* + \iota_+ A_+ \iota_+^*`
on $`K' \cong K^D`. -/
def slotSep (e : K' ≃ₗᵢ[ℂ] Pw m K) (Am Ap : K →L[ℂ] K) : K' →L[ℂ] K' :=
  e.symm.toLinearIsometry.toContinuousLinearMap ∘L sepOp m Ap Am ∘L
    e.toLinearIsometry.toContinuousLinearMap

/-- The isometry $`\iota = (\iota_- + \iota_+)/\sqrt{2} : K \to K' \cong K^D`. -/
def slotι (e : K' ≃ₗᵢ[ℂ] Pw m K) : K →L[ℂ] K' :=
  e.symm.toLinearIsometry.toContinuousLinearMap ∘L Vmap m K

@[simp] theorem slotLift_apply (e : K' ≃ₗᵢ[ℂ] Pw m K) (A : K →L[ℂ] K) (v : K') :
    slotLift e A v = e.symm (IspMinimal.lift m A (e v)) := rfl

@[simp] theorem slotι_apply (e : K' ≃ₗᵢ[ℂ] Pw m K) (v : K) : slotι e v = e.symm (Vmap m K v) := rfl

theorem slotVm_apply (e : K' ≃ₗᵢ[ℂ] Pw m K) (v : K') : slotVm e v = Vminus m K (e v) := rfl

theorem slotVp_apply (e : K' ≃ₗᵢ[ℂ] Pw m K) (v : K') : slotVp e v = Vplus m K (e v) := rfl

theorem slotSep_apply (e : K' ≃ₗᵢ[ℂ] Pw m K) (Am Ap : K →L[ℂ] K) (v : K') :
    slotSep e Am Ap v = e.symm (sepOp m Ap Am (e v)) := rfl

theorem slotLift_mul (e : K' ≃ₗᵢ[ℂ] Pw m K) (A B : K →L[ℂ] K) :
    slotLift e (A * B) = slotLift e A * slotLift e B := by
  ext v; simp [slotLift_apply, IspMinimal.lift_mul]

theorem slotLift_sub (e : K' ≃ₗᵢ[ℂ] Pw m K) (A B : K →L[ℂ] K) :
    slotLift e (A - B) = slotLift e A - slotLift e B := by
  ext v; simp [slotLift_apply, IspMinimal.lift_sub]

theorem slotLift_one (e : K' ≃ₗᵢ[ℂ] Pw m K) : slotLift e (1 : K →L[ℂ] K) = 1 := by
  ext v; simp [slotLift_apply, IspMinimal.lift_one]

theorem norm_slotLift_le (e : K' ≃ₗᵢ[ℂ] Pw m K) (A : K →L[ℂ] K) : ‖slotLift e A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [slotLift_apply, LinearIsometryEquiv.norm_map]
  refine ((IspMinimal.lift m A).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (norm_lift_le A) (norm_nonneg _)

/-- $`(A \otimes I_D)\iota = \iota A`. -/
theorem slotLift_slotι (e : K' ≃ₗᵢ[ℂ] Pw m K) (A : K →L[ℂ] K) (v : K) :
    slotLift e A (slotι e v) = slotι e (A v) := by
  simp [slotLift_apply, IspMinimal.lift_Vmap]

end Slots

/-! ## Towers (Definition 5.1) -/

/-- *\[Bad26a, Definition 6.1\].* A _tower_ consists of blocks $`(K_n,t_n)`, $`n\ge0`, with $`\lVert
t_n\rVert\le1`, of integers $`D_n\ge3` with $`K_n=K_{n-1}^{D_n}` for $`n\ge1`, and of positive
numbers $`\tau_n,\mu_n,\Gamma_n`, $`n\ge1`. In the following conditions the maps $`V_n^\pm` and the
operators $`A_-\oplus0\oplus\cdots\oplus0\oplus A_+` refer to the $`D_n` slots of $`K_n`. For every
$`n\ge1`:

(T1) _Near._ $`\lVert t_n-t_{n-1}\otimes I_{D_n}\rVert\le\tau_n`, and $`\tau_{n+1}\le\tau_n/2`.

(T2) _Reach._ If $`v,w\in K_n` satisfy $`\lVert v\rVert,\lVert w\rVert\le2` and $`\lVert
V_n^-v\rVert,\lVert V_n^+w\rVert\ge\frac12`, then $`\operatorname{Re}\langle Av,w\rangle\ge\mu_n`
for some $`A\in\mathcal I_1(t_n)`.

(T3) _Split._ For all $`A_-,A_+\in\mathcal I_1(t_{n-1})` there is $`A\in\mathcal I_1(t_n)` with
$`\lVert A-(A_-\oplus0\oplus\cdots\oplus0\oplus A_+)\rVert\le\Gamma_n`.

(T4) _Schedule._ $`2L(t_n)\tau_{n+1}\le\Gamma_{n+1}` and $`\sum_{m>n}\Gamma_m\le\mu_n/4`.

The tower is _fast_ if, with $`d_n=\dim K_n`,

(T5) _Decay._ $`2d_n\tau_{n+1}\le2^{-nd_n}` for every $`n\ge0`.

The tower is _real_ if all its blocks are real and $`K_{n,\mathbb R}=K_{n-1,\mathbb R}^{D_n}` for
$`n\ge1`. The vectors and operators in (T2) and (T3) are complex also in a real tower. -/
@[blueprint "def:tower", paper_env definition "5.1"]
structure Tower where
  /-- the spaces $`K_n` -/
  K : ℕ → Type
  /-- the norm of $`K_n` -/
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  /-- the inner product of $`K_n` -/
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  /-- $`K_n` is finite-dimensional -/
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators $`t_n` -/
  t : ∀ n, K n →L[ℂ] K n
  /-- $`(K_n, t_n)` is a block (of size $`d_n = \dim K_n`) -/
  block : ∀ n, IsBlock (t n) (finrank ℂ (K n))
  /-- $`\dim K_0 \ge 1` -/
  dim_pos : 1 ≤ finrank ℂ (K 0)
  /-- $`\|t_n\| \le 1` -/
  norm_t : ∀ n, ‖t n‖ ≤ 1
  /-- the integers $`D_n`, $`n \ge 1` -/
  D : ℕ → ℕ
  /-- $`D_n \ge 3` -/
  three_le_D : ∀ n, 3 ≤ D (n + 1)
  /-- $`K_{n+1} = K_n^{D_{n+1}}` -/
  slots : ∀ n, K (n + 1) ≃ₗᵢ[ℂ] Pw (D (n + 1) - 1) (K n)
  /-- the perturbation bounds $`\tau_n` -/
  τ : ℕ → ℝ
  /-- the Reach constants $`\mu_n` -/
  μ : ℕ → ℝ
  /-- the Split errors $`\Gamma_n` -/
  Γ : ℕ → ℝ
  /-- $`\tau_n > 0` -/
  τ_pos : ∀ n, 0 < τ (n + 1)
  /-- $`\mu_n > 0` -/
  μ_pos : ∀ n, 0 < μ (n + 1)
  /-- $`\Gamma_n > 0` -/
  Γ_pos : ∀ n, 0 < Γ (n + 1)
  /-- (T1) Near, first half: $`\|t_n - t_{n-1} \otimes I_{D_n}\| \le \tau_n` -/
  near : ∀ n, ‖t (n + 1) - slotLift (slots n) (t n)‖ ≤ τ (n + 1)
  /-- (T1) Near, second half: $`\tau_{n+1} \le \tau_n/2` ($`n \ge 1`) -/
  τ_half : ∀ n, τ (n + 2) ≤ τ (n + 1) / 2
  /-- (T2) Reach -/
  reach : ∀ n (v w : K (n + 1)), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖slotVm (slots n) v‖ →
    1 / 2 ≤ ‖slotVp (slots n) w‖ → ∃ A ∈ I1 (t (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- (T3) Split -/
  split : ∀ n, ∀ Am ∈ I1 (t n), ∀ Ap ∈ I1 (t n),
    ∃ A ∈ I1 (t (n + 1)), ‖A - slotSep (slots n) Am Ap‖ ≤ Γ (n + 1)
  /-- (T4) Schedule, first half: $`2 L(t_n) \tau_{n+1} \le \Gamma_{n+1}` ($`n \ge 1`) -/
  schedule : ∀ n, 2 * L (t (n + 1)) * τ (n + 2) ≤ Γ (n + 2)
  /-- (T4) Schedule, second half: $`\sum_{m>n} \Gamma_m \le \mu_n/4` ($`n \ge 1`), as a bound for all
  partial sums of the series of positive terms -/
  sum_Γ : ∀ n k, ∑ j ∈ Finset.range k, Γ (n + 2 + j) ≤ μ (n + 1) / 4

attribute [instance] Tower.nacg Tower.ips Tower.fd

namespace Tower

variable (P : Tower)

instance (n : ℕ) : CompleteSpace (P.K n) := FiniteDimensional.completeSpace ℂ _

/-- $`d_n = \dim K_n`. -/
def d (n : ℕ) : ℕ := finrank ℂ (P.K n)

/-- (T5) Decay: the tower is fast if $`2d_n\tau_{n+1} \le 2^{-nd_n}` for every $`n \ge 0`, where
$`d_n = \dim K_n`. -/
def T5 : Prop := ∀ n, 2 * (P.d n : ℝ) * P.τ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (n * P.d n)

/-- (T6) _Super-decay._ $`\tau_{n+1}\le\exp(-2n\,d_n^{\,2})` for every $`n\ge1`. -/
@[blueprint "def:super-decay"]
def T6 : Prop := ∀ n, 1 ≤ n → P.τ (n + 1) ≤ Real.exp (-(2 * n * (P.d n : ℝ) ^ 2))

/-- $`A \mapsto A \otimes I_{D_{n+1}}`, from $`B(K_n)` to $`B(K_{n+1})`. -/
def amp1 (n : ℕ) (A : P.K n →L[ℂ] P.K n) : P.K (n + 1) →L[ℂ] P.K (n + 1) := slotLift (P.slots n) A

theorem one_le_Dpred (n : ℕ) : 1 ≤ P.D (n + 1) - 1 := by have := P.three_le_D n; omega

/-- _The limit space._ The maps $`\iota` of the slots of $`K_n` give isometries $`K_{n-1}\to K_n`,
and we identify $`K_{n-1}` with its image. The limit space $`H` is the completion of
$`\bigcup_nK_n`; it is a separable infinite-dimensional complex Hilbert space. In a real tower the
closure $`H_{\mathbb R}` of $`\bigcup_nK_{n,\mathbb R}` is a real Hilbert space, and $`H=H_{\mathbb
R}\oplus iH_{\mathbb R}`. -/
@[blueprint "def:limit-space"]
def ι (n : ℕ) : P.K n →ₗᵢ[ℂ] P.K (n + 1) :=
  ⟨(slotι (P.slots n)).toLinearMap, fun v => by
    change ‖(P.slots n).symm (Vmap _ _ v)‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map, norm_Vmap (P.one_le_Dpred n)]⟩

theorem ι_apply (n : ℕ) (v : P.K n) : P.ι n v = (P.slots n).symm (Vmap _ _ v) := rfl

/-- $`V_{n+1}^- : K_{n+1} \to K_n`. -/
def Vm (n : ℕ) : P.K (n + 1) →L[ℂ] P.K n := slotVm (P.slots n)

/-- $`V_{n+1}^+ : K_{n+1} \to K_n`. -/
def Vp (n : ℕ) : P.K (n + 1) →L[ℂ] P.K n := slotVp (P.slots n)

theorem amp1_ι (n : ℕ) (A : P.K n →L[ℂ] P.K n) (v : P.K n) :
    P.amp1 n A (P.ι n v) = P.ι n (A v) :=
  slotLift_slotι (P.slots n) A v

theorem d_succ (n : ℕ) : P.d (n + 1) = P.d n * P.D (n + 1) := by
  have h := (P.slots n).toLinearEquiv.finrank_eq
  have h3 := P.three_le_D n
  rw [d, h, finrank_Pw, d, Nat.sub_add_cancel (by omega)]

theorem d_pos (n : ℕ) : 1 ≤ P.d n := by
  induction n with
  | zero => exact P.dim_pos
  | succ n ih =>
    rw [d_succ]
    have := P.three_le_D n
    nlinarith

theorem d_lt (n : ℕ) : P.d n < P.d (n + 1) := by
  rw [d_succ]
  have := P.three_le_D n
  have := P.d_pos n
  nlinarith

/-- After Definition 5.1: $`d_n = d_0 D_1 \cdots D_n \ge 3^n`. -/
theorem three_pow_le_d (n : ℕ) : 3 ^ n ≤ P.d n := by
  induction n with
  | zero => exact P.dim_pos
  | succ n ih =>
    rw [d_succ, pow_succ]
    exact Nat.mul_le_mul ih (P.three_le_D n)

/-- $`\tau_{n+1+k} \le \tau_{n+1} / 2^k`. -/
theorem τ_le (n k : ℕ) : P.τ (n + 1 + k) ≤ P.τ (n + 1) * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := P.τ_half (n + k)
    rw [show n + 1 + (k + 1) = n + k + 2 by ring, pow_succ]
    rw [show n + 1 + k = n + k + 1 by ring] at ih
    linarith

/-! ## Amplification to the higher levels -/

/-- For $`A \in B(K_n)`, the operator $`A \otimes I_{D_{n+1}} \otimes \cdots \otimes I_{D_m}` on
$`K_m`, $`m \ge n` (and $`0` for $`m < n`). -/
def ampSeq (n : ℕ) (A : P.K n →L[ℂ] P.K n) : ∀ m, P.K m →L[ℂ] P.K m
  | 0 => if h : n = 0 then h ▸ A else 0
  | m + 1 => if h : n = m + 1 then h ▸ A else if n ≤ m then P.amp1 m (ampSeq n A m) else 0

theorem ampSeq_self (n : ℕ) (A : P.K n →L[ℂ] P.K n) : P.ampSeq n A n = A := by
  cases n <;> simp [ampSeq]

theorem ampSeq_succ (n : ℕ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) :
    P.ampSeq n A (m + 1) = P.amp1 m (P.ampSeq n A m) := by
  have h1 : ¬ n = m + 1 := by omega
  simp [ampSeq, h1, h]

theorem ampSeq_mul (n : ℕ) (A B : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) :
    P.ampSeq n (A * B) m = P.ampSeq n A m * P.ampSeq n B m := by
  induction m, h using Nat.le_induction with
  | base => simp [ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ih, amp1,
      slotLift_mul]; rfl

theorem ampSeq_sub (n : ℕ) (A B : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) :
    P.ampSeq n (A - B) m = P.ampSeq n A m - P.ampSeq n B m := by
  induction m, h using Nat.le_induction with
  | base => simp [ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ hm, ih, amp1,
      slotLift_sub]; rfl

theorem ampSeq_one (n : ℕ) {m : ℕ} (h : n ≤ m) : P.ampSeq n 1 m = 1 := by
  induction m, h using Nat.le_induction with
  | base => simp [ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm, ih, amp1, slotLift_one]

theorem ampSeq_pow (n : ℕ) (A : P.K n →L[ℂ] P.K n) (k : ℕ) {m : ℕ} (h : n ≤ m) :
    P.ampSeq n (A ^ k) m = P.ampSeq n A m ^ k := by
  induction k with
  | zero => simp [ampSeq_one _ _ h]
  | succ k ih => rw [pow_succ, pow_succ, ampSeq_mul _ _ _ _ h, ih]

theorem norm_ampSeq_le (n : ℕ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) :
    ‖P.ampSeq n A m‖ ≤ ‖A‖ := by
  induction m, h using Nat.le_induction with
  | base => simp [ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm]; exact (norm_slotLift_le _ _).trans ih

/-- $`\widehat{A \otimes I_{D_{n+1}}} = \widehat A` at the finite levels. -/
theorem ampSeq_amp1 (n : ℕ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n + 1 ≤ m) :
    P.ampSeq (n + 1) (P.amp1 n A) m = P.ampSeq n A m := by
  induction m, h using Nat.le_induction with
  | base => rw [ampSeq_self, ampSeq_succ _ _ _ le_rfl, ampSeq_self]
  | succ m hm ih => rw [ampSeq_succ _ _ _ hm, ampSeq_succ _ _ _ (by omega), ih]

/-- The amplifications are compatible with the inclusions $`K_m \subset K_{m+1}`. -/
theorem ampSeq_ι (n : ℕ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (h : n ≤ m) (v : P.K m) :
    P.ampSeq n A (m + 1) (P.ι m v) = P.ι m (P.ampSeq n A m v) := by
  rw [ampSeq_succ _ _ _ h, amp1_ι]

/-! ## The limit space, amplifications and the limit operator -/

section Limit

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

/-- A limit space exists: compatible isometries $`J n : K_n \to \ell^2(\mathbb N, \mathbb C)` with
dense union ({name}`IspMinimal.exists_embed`). -/
theorem exists_limitSpace : ∃ J : ∀ n, P.K n →ₗᵢ[ℂ] ℓ2, IsEmbed P.ι J :=
  exists_embed P.K P.ι P.d_lt

include hJ

/-- The union of the levels $`K_m`, $`m \ge n`, is dense in the limit space. -/
theorem dense_levels (n : ℕ) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, n ≤ m ∧ ∃ v : P.K m, ‖x - J m v‖ ≤ δ := by
  obtain ⟨N, hN⟩ := hJ.dense x δ hδ
  exact ⟨max N n, le_max_right _ _, hN _ (le_max_left _ _)⟩

/-- Two operators on the limit space which agree on the levels $`K_m`, $`m \ge n`, are equal. -/
theorem ext_levels (n : ℕ) (A B : H →L[ℂ] H)
    (h : ∀ m, n ≤ m → ∀ v : P.K m, A (J m v) = B (J m v)) : A = B := by
  ext x
  have hcl : IsClosed {x : H | A x = B x} := isClosed_eq A.continuous B.continuous
  have hx : x ∈ closure {x : H | A x = B x} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm, v, hv⟩ := P.dense_levels J hJ n x (half_pos hε)
    exact ⟨J m v, h m hm v, by rw [dist_eq_norm]; linarith⟩
  rwa [hcl.closure_eq] at hx

private theorem exists_up (n : ℕ) (A : P.K n →L[ℂ] P.K n) {k : ℕ} (hk : n ≤ k) (v : P.K k)
    {m : ℕ} (hm : k ≤ m) :
    ∃ w : P.K m, J m w = J k v ∧ J m (P.ampSeq n A m w) = J k (P.ampSeq n A k v) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, rfl⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    exact ⟨P.ι m w, by rw [hJ.comp, hw], by rw [P.ampSeq_ι n A (hk.trans hm), hJ.comp, hw']⟩

variable [CompleteSpace H]

/-- Existence of the amplification $`\widehat A \in \mathcal{B}(H)` of $`A \in \mathcal{B}(K_n)`:
it acts on $`K_m`, $`m \ge n`, as $`A \otimes I_{D_{n+1}} \otimes \cdots \otimes I_{D_m}`, and
$`\|\widehat A\| \le \|A\|`. -/
theorem exists_hat (n : ℕ) (A : P.K n →L[ℂ] P.K n) :
    ∃ Ah : H →L[ℂ] H, ‖Ah‖ ≤ ‖A‖ ∧
      ∀ m, n ≤ m → ∀ v : P.K m, Ah (J m v) = J m (P.ampSeq n A m v) := by
  -- the compressions `J_m (A ⊗ I ⊗ ⋯ ⊗ I) J_m^*`, `m = n + i`
  let B : ℕ → H →L[ℂ] H := fun i =>
    (J (n + i)).toContinuousLinearMap ∘L P.ampSeq n A (n + i) ∘L IspMinimal.adj (J (n + i))
  have hB : ∀ i x, ‖B i x‖ ≤ ‖A‖ * ‖x‖ := by
    intro i x
    simp only [B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    refine ((P.ampSeq n A (n + i)).le_opNorm _).trans ?_
    exact mul_le_mul (P.norm_ampSeq_le n A (Nat.le_add_right n i)) (norm_adj_le _ x)
      (norm_nonneg _) (norm_nonneg _)
  have key : ∀ k, n ≤ k → ∀ (v : P.K k) i, k ≤ n + i →
      B i (J k v) = J k (P.ampSeq n A k v) := by
    intro k hk v i hi
    obtain ⟨w, hw, hw'⟩ := P.exists_up J hJ n A hk v hi
    simp only [B, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [← hw, adj_J, hw']
  have hC : ∀ x, CauchySeq (fun i => B i x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hA : 0 < 2 * ‖A‖ + 1 := by positivity
    obtain ⟨k, hk, v, hv⟩ := P.dense_levels J hJ n x (div_pos hε hA)
    refine ⟨k, fun i hi => ?_⟩
    have h1 := key k hk v i (by omega)
    have h2 := key k hk v k (by omega)
    have h5 : B i x - B k x = B i (x - J k v) - B k (x - J k v) := by
      rw [map_sub, map_sub, h1, h2]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (B i (x - J k v)) (B k (x - J k v))
    have h7 := hB i (x - J k v)
    have h8 := hB k (x - J k v)
    have h9 : ‖A‖ * ‖x - J k v‖ ≤ ‖A‖ * (ε / (2 * ‖A‖ + 1)) :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    have h10 : (2 * ‖A‖) * (ε / (2 * ‖A‖ + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hA]
      nlinarith
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let Lm : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖Lm x‖ ≤ ‖A‖ * ‖x‖ := fun x =>
    le_of_tendsto' (hf x).norm (fun i => hB i x)
  refine ⟨Lm.mkContinuous ‖A‖ hL, Lm.mkContinuous_norm_le (norm_nonneg _) hL, fun m hm v => ?_⟩
  refine tendsto_nhds_unique (hf (J m v)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with i hi
  exact (key m hm v i (by omega)).symm

/-- _Amplification._ For $`A\in\mathcal B(K_n)` the operators $`A\otimes
I_{D_{n+1}}\otimes\cdots\otimes I_{D_m}` on $`K_m`, $`m\ge n`, are compatible with the inclusions
and define an operator $`\widehat A` on $`H`, the _amplification_ of $`A`. The map
$`A\mapsto\widehat A` is a unital isometric $`*`-homomorphism of $`\mathcal B(K_n)` into $`\mathcal
B(H)`, and $`\widehat{A\otimes I_{D_{n+1}}}=\widehat A`. In a real tower, $`\widehat A` maps
$`H_{\mathbb R}` into itself if $`A` maps $`K_{n,\mathbb R}` into itself. See \[Bad26a, Section 6\]
and \[Bad26b, Section 2\]. -/
@[blueprint "def:amplification"]
def hat (n : ℕ) (A : P.K n →L[ℂ] P.K n) : H →L[ℂ] H := Classical.choose (P.exists_hat J hJ n A)

/-- $`\|\widehat A\| \le \|A\|` (the paper states equality; only $`\le` is used). -/
theorem norm_hat_le (n : ℕ) (A : P.K n →L[ℂ] P.K n) : ‖P.hat J hJ n A‖ ≤ ‖A‖ :=
  (Classical.choose_spec (P.exists_hat J hJ n A)).1

theorem hat_apply (n : ℕ) (A : P.K n →L[ℂ] P.K n) {m : ℕ} (hm : n ≤ m) (v : P.K m) :
    P.hat J hJ n A (J m v) = J m (P.ampSeq n A m v) :=
  (Classical.choose_spec (P.exists_hat J hJ n A)).2 m hm v

theorem hat_mul (n : ℕ) (A B : P.K n →L[ℂ] P.K n) :
    P.hat J hJ n (A * B) = P.hat J hJ n A * P.hat J hJ n B := by
  refine P.ext_levels J hJ n _ _ fun m hm v => ?_
  change P.hat J hJ n (A * B) (J m v) = P.hat J hJ n A (P.hat J hJ n B (J m v))
  rw [hat_apply _ _ _ _ _ hm, hat_apply _ _ _ _ _ hm, hat_apply _ _ _ _ _ hm, P.ampSeq_mul n A B hm]
  rfl

theorem hat_sub (n : ℕ) (A B : P.K n →L[ℂ] P.K n) :
    P.hat J hJ n (A - B) = P.hat J hJ n A - P.hat J hJ n B := by
  refine P.ext_levels J hJ n _ _ fun m hm v => ?_
  rw [sub_apply, hat_apply _ _ _ _ _ hm, hat_apply _ _ _ _ _ hm,
    hat_apply _ _ _ _ _ hm, P.ampSeq_sub n A B hm, sub_apply, map_sub]

theorem hat_one (n : ℕ) : P.hat J hJ n 1 = 1 := by
  refine P.ext_levels J hJ n _ _ fun m hm v => ?_
  rw [hat_apply _ _ _ _ _ hm, P.ampSeq_one n hm]
  rfl

theorem hat_pow (n : ℕ) (A : P.K n →L[ℂ] P.K n) (k : ℕ) :
    P.hat J hJ n (A ^ k) = P.hat J hJ n A ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hat_one]
  | succ k ih => rw [pow_succ, pow_succ, hat_mul, ih]

theorem hat_zero (n : ℕ) : P.hat J hJ n 0 = 0 := by
  have := P.hat_sub J hJ n 0 0
  rwa [sub_zero, sub_self] at this

/-- $`\widehat{A \otimes I_{D_{n+1}}} = \widehat A`. -/
theorem hat_amp1 (n : ℕ) (A : P.K n →L[ℂ] P.K n) :
    P.hat J hJ (n + 1) (P.amp1 n A) = P.hat J hJ n A := by
  refine P.ext_levels J hJ (n + 1) _ _ fun m hm v => ?_
  rw [hat_apply _ _ _ _ _ hm, hat_apply _ _ _ _ _ (by omega), P.ampSeq_amp1 n A hm]

/-- $`\|\widehat t_{n+1} - \widehat t_n\| = \|t_{n+1} - t_n \otimes I_{D_{n+1}}\| \le \tau_{n+1}`,
by (T1). -/
theorem norm_hat_succ_sub_le (n : ℕ) :
    ‖P.hat J hJ (n + 1) (P.t (n + 1)) - P.hat J hJ n (P.t n)‖ ≤ P.τ (n + 1) := by
  rw [← P.hat_amp1 J hJ n (P.t n), ← hat_sub]
  exact (P.norm_hat_le J hJ _ _).trans (P.near n)

theorem dist_hat_le (n k : ℕ) :
    dist (P.hat J hJ (n + k) (P.t (n + k))) (P.hat J hJ (n + k + 1) (P.t (n + k + 1))) ≤
      P.τ (n + 1) * (1 / 2) ^ k := by
  rw [dist_comm, dist_eq_norm]
  refine (P.norm_hat_succ_sub_le J hJ (n + k)).trans ?_
  rw [show n + k + 1 = n + 1 + k by ring]
  exact P.τ_le n k

theorem cauchySeq_hat : CauchySeq fun n => P.hat J hJ n (P.t n) := by
  refine cauchySeq_of_le_geometric (1 / 2) (P.τ 1) (by norm_num) fun k => ?_
  rw [dist_comm, dist_eq_norm]
  refine (P.norm_hat_succ_sub_le J hJ k).trans ?_
  rw [show k + 1 = 0 + 1 + k by ring]
  exact P.τ_le 0 k

/-- _The limit operator._ By (T1), $`\lVert\widehat t_{n+1}-\widehat t_n\rVert =\lVert
t_{n+1}-t_n\otimes I_{D_{n+1}}\rVert\le\tau_{n+1}`, and $`\sum_{m>n}\tau_m\le2\tau_{n+1}`. Hence the
operators $`\widehat t_n` converge in norm to an operator $`T` on $`H`, the _limit operator_, and
$$`\lVert T\rVert\le1,\qquad\lVert\widehat t_n\rVert\le1,\qquad \widehat t_n^{\,d_n}=0,\qquad \lVert
T-\widehat t_n\rVert\le2\tau_{n+1}\qquad(n\ge0). \tag{5.1}`
In a real tower, $`T` maps $`H_{\mathbb R}` into itself, and $`T=(T_{\mathbb R})_{\mathbb C}`. -/
@[blueprint "def:limit-operator"]
def limitOp : H →L[ℂ] H := limUnder atTop fun n => P.hat J hJ n (P.t n)

theorem tendsto_limitOp :
    Tendsto (fun n => P.hat J hJ n (P.t n)) atTop (𝓝 (P.limitOp J hJ)) :=
  (P.cauchySeq_hat J hJ).tendsto_limUnder

/-- (5.1) (`eq:T-tail`), second part: $`\|\widehat t_n\| \le 1`. -/
theorem norm_hat_t_le (n : ℕ) : ‖P.hat J hJ n (P.t n)‖ ≤ 1 :=
  (P.norm_hat_le J hJ _ _).trans (P.norm_t n)

/-- (5.1) (`eq:T-tail`), first part: $`\|T\| \le 1`. -/
theorem norm_limitOp_le : ‖P.limitOp J hJ‖ ≤ 1 :=
  le_of_tendsto' (P.tendsto_limitOp J hJ).norm fun n => P.norm_hat_t_le J hJ n

/-- (5.1) (`eq:T-tail`), third part: $`\widehat t_n^{d_n} = 0`. -/
theorem hat_t_pow (n : ℕ) : P.hat J hJ n (P.t n) ^ P.d n = 0 := by
  rw [← hat_pow, d, (P.block n).pow_eq_zero, hat_zero]

/-- (5.1) (`eq:T-tail`), fourth part: $`\|T - \widehat t_n\| \le 2 \tau_{n+1}` ($`n \ge 0`). -/
theorem norm_limitOp_sub_hat_le (n : ℕ) :
    ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖ ≤ 2 * P.τ (n + 1) := by
  have ht : Tendsto ((fun m => P.hat J hJ m (P.t m)) ∘ fun k => n + k) atTop
      (𝓝 (P.limitOp J hJ)) :=
    (P.tendsto_limitOp J hJ).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id)
  have h := dist_le_of_le_geometric_of_tendsto₀ (r := 1 / 2) (C := P.τ (n + 1)) (by norm_num)
    (fun k => P.dist_hat_le J hJ n k) ht
  rw [dist_comm, dist_eq_norm] at h
  have e : P.τ (n + 1) / (1 - 1 / 2) = 2 * P.τ (n + 1) := by ring
  rw [e] at h
  exact h

/-- The estimates (5.1) for the limit operator $`T`:
$$`\|T\| \le 1, \qquad \|\widehat t_n\| \le 1, \qquad \widehat t_n^{\,d_n} = 0, \qquad \|T - \widehat t_n\| \le 2\tau_{n+1} \qquad (n \ge 0).`
They follow from $`\sum_{m>n}\tau_m \le 2\tau_{n+1}`. -/
theorem limitOp_estimates :
    ‖P.limitOp J hJ‖ ≤ 1 ∧ ∀ n, ‖P.hat J hJ n (P.t n)‖ ≤ 1 ∧
      P.hat J hJ n (P.t n) ^ P.d n = 0 ∧
      ‖P.limitOp J hJ - P.hat J hJ n (P.t n)‖ ≤ 2 * P.τ (n + 1) :=
  ⟨P.norm_limitOp_le J hJ, fun n =>
    ⟨P.norm_hat_t_le J hJ n, P.hat_t_pow J hJ n, P.norm_limitOp_sub_hat_le J hJ n⟩⟩

end Limit

end Tower

end ConvexISP
