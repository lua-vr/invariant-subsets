/-
The recursion: a generalized tower exists.

Levels `n = 0, 1, 2, …`; the step `n → n + 1` is
* an A-step if `n % 3 = 0` (the new level `n + 1` is a Reach level),
* an A-step with tiny new class radius if `n % 3 = 1`,
* a C-step (conversion) if `n % 3 = 2`, for the target polynomial `N_n = cN n`: the polynomial
  `tgt (Nat.unpair (n / 3)).1` (of the form `X · Σ_{j<D} a_j X^j` with `(a_j)` from a dense sequence of
  `ℂ^D`), truncated below degree `d_n`.

Bookkeeping (everything auxiliary lives in the namespace `Hyp.Construction`):
* `Level n` : the block `(K_n, T_n)` of size `d_n > n`, the class radius `0 < θ_n ≤ 1` and the running
  minimum `μmin_n > 0` of the Reach constants obtained so far, with the invariants `‖T_n‖ ≤ 3 - 2^{-n}` and
  `6 θ_n ≤ 2^{-n-3} μmin_n` if `n % 3 = 2` (so that the Split error `6 θ_n` of the C-step is admissible).
* `Link n a b` : what joins level `n` to level `n + 1` (the embedding, `V^±`, the constants `η, μ, γ, c` of
  the step and the conclusions of the step theorems, restated for the two levels).
* `Level.exists_next` : one step of the recursion, from `Hyp.exists_A_step` / `Hyp.exists_C_step`:
  - `n % 3 = 0` : A-step with `η0 = 2^{-n-1}`, `θ0 = 1`, `γ0 = 2^{-n-3} μmin_n`;
    `μmin_{n+1} = min μmin_n μ`, where `μ` is the Reach constant of the step;
  - `n % 3 = 1` : A-step with `η0 = 2^{-n-1}`, `θ0 = 2^{-n-4} μmin_n / 6`, `γ0 = 2^{-n-3} μmin_n`;
    the Reach output is discarded and `μmin_{n+1} = μmin_n`;
  - `n % 3 = 2` : C-step for the target `N_n` with `η0 = 2^{-n-1}`; `θ_{n+1} = θ_n`, `γ = 6 θ_n`,
    `μmin_{n+1} = μmin_n`, and `‖T_{n+1}^c‖ ≤ ‖N_n(T_n)‖ + 2`.
* `levelSeq`, `linkSeq` : the recursion, with `Classical.choice`; `tower` : the resulting `GTower`.
-/

import Hyp.Step

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

namespace Construction

/-! ### The conversion targets -/

/-- The polynomial $`X\sum_{j<D} a_jX^j` for coefficients $`a \in \mathbb C^D`. -/
@[blueprint]
def xpoly {D : ℕ} (a : Fin D → ℂ) : ℂ[X] := X * ∑ j : Fin D, C (a j) * X ^ (j : ℕ)

/-- The polynomial $`X\sum_{j<D} a_jX^j` for the member $`a` number $`s` of a fixed dense sequence
of $`\mathbb C^D`. -/
@[blueprint]
def tgt₂ (D s : ℕ) : ℂ[X] := xpoly (TopologicalSpace.denseSeq (Fin D → ℂ) s)

/-- The target number $`k`: {name}`tgt₂` for the pair $`(D, s)` encoded by $`k`. Every polynomial
$`N` with $`N(0) = 0` is approximated by targets. -/
@[blueprint]
def tgt (k : ℕ) : ℂ[X] := tgt₂ (Nat.unpair k).1 (Nat.unpair k).2

/-- The conversion target of the step from level $`n` (used for $`n \equiv 2 \pmod 3`): the target
number $`k` ({name}`tgt`), where $`(k, j)` is the pair encoded by $`\lfloor n/3 \rfloor`. Thus every
target is the target of infinitely many conversion steps. The step from level $`n` converts to its
truncation $`N_n` below degree $`d_n`. -/
@[blueprint]
def cseq (n : ℕ) : ℂ[X] := tgt (Nat.unpair (n / 3)).1

theorem coeff_cseq_zero (n : ℕ) : (cseq n).coeff 0 = 0 := coeff_X_mul_zero _

theorem natDegree_xpoly_le {D : ℕ} (a : Fin D → ℂ) : (xpoly a).natDegree ≤ D := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp [xpoly]
  have h : (∑ j : Fin D, C (a j) * X ^ (j : ℕ)).natDegree ≤ D - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  omega

theorem tgt_pair (D s : ℕ) : tgt (Nat.pair D s) = tgt₂ D s := by
  rw [tgt, Nat.unpair_pair]

/-- $`\|X\sum_{j<D}a_jX^j - Xq\|_1 \le D\,\|a - (q_j)_j\|_\infty` if $`\deg q < D`. -/
theorem l1_xpoly_sub_le {D : ℕ} (q : ℂ[X]) (hqD : q.natDegree < D) (a : Fin D → ℂ) :
    l1 (xpoly a - X * q) ≤ D * ‖a - fun j : Fin D => q.coeff j‖ := by
  have hq : q = ∑ j : Fin D, C (q.coeff j) * X ^ (j : ℕ) := by
    conv_lhs => rw [as_sum_range' q D hqD]
    rw [← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j)) D]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  have e : xpoly a - X * q =
      X * ∑ j : Fin D, C ((a - fun j : Fin D => q.coeff j) j) * X ^ (j : ℕ) := by
    have h2 : ∑ j : Fin D, C ((a - fun j : Fin D => q.coeff j) j) * X ^ (j : ℕ) =
        ∑ j : Fin D, C (a j) * X ^ (j : ℕ) - ∑ j : Fin D, C (q.coeff j) * X ^ (j : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.sub_apply, map_sub, sub_mul]
    rw [h2, ← hq, mul_sub, xpoly]
  rw [e]
  have hX := l1_X_pow_mul 1
    (∑ j : Fin D, C ((a - fun j : Fin D => q.coeff j) j) * X ^ (j : ℕ))
  rw [pow_one] at hX
  rw [hX]
  refine (l1_finset_sum_le _ _).trans ?_
  calc ∑ j : Fin D, l1 (C ((a - fun j : Fin D => q.coeff j) j) * X ^ (j : ℕ))
      = ∑ j : Fin D, ‖(a - fun j : Fin D => q.coeff j) j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [l1_C_mul, l1_X_pow, mul_one]
    _ ≤ ∑ _j : Fin D, ‖a - fun j : Fin D => q.coeff j‖ :=
        Finset.sum_le_sum fun j _ => norm_le_pi_norm _ j
    _ = D * ‖a - fun j : Fin D => q.coeff j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every polynomial $`Xq` is approximated in $`\|\cdot\|_1` by targets of degree at most
$`\deg q + 1`. -/
@[blueprint]
theorem tgt_dense (q : ℂ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ k, (tgt k).natDegree ≤ q.natDegree + 1 ∧ l1 (tgt k - X * q) ≤ ε := by
  obtain ⟨D, hD⟩ : ∃ D, D = q.natDegree + 1 := ⟨_, rfl⟩
  have hD0 : (0 : ℝ) < D := by rw [hD]; positivity
  obtain ⟨s, hs⟩ := (TopologicalSpace.denseRange_denseSeq (Fin D → ℂ)).exists_dist_lt
    (fun j : Fin D => q.coeff j) (div_pos hε hD0)
  refine ⟨Nat.pair D s, ?_, ?_⟩
  · rw [tgt_pair, tgt₂, ← hD]
    exact natDegree_xpoly_le _
  · rw [tgt_pair, tgt₂]
    refine (l1_xpoly_sub_le q (by omega) _).trans ?_
    rw [dist_comm, dist_eq_norm] at hs
    have := (mul_lt_mul_of_pos_left hs hD0).le
    rwa [mul_div_cancel₀ _ hD0.ne'] at this

/-! ### Levels and links -/

/-- Level $`n` of the recursion: a block $`(K_n, T_n)` of size $`d_n`, the class radius
$`0 < \theta_n \le 1`, and the running minimum $`\mu^{\min}_n > 0` of the Reach constants obtained so
far, with the invariants $`d_n > n`, $`\|T_n\| \le 3 - 2^{-n}` and, before a conversion step
($`n \equiv 2 \pmod 3`), $`6\theta_n \le 2^{-(n+3)}\mu^{\min}_n`. -/
@[blueprint]
structure Level (n : ℕ) where
  /-- the space $`K_n` -/
  K : Type
  /-- the norm of $`K_n` -/
  [nacg : NormedAddCommGroup K]
  /-- the inner product of $`K_n` -/
  [ips : InnerProductSpace ℂ K]
  /-- $`K_n` is finite-dimensional -/
  [fd : FiniteDimensional ℂ K]
  /-- the operator $`T_n` -/
  t : K →L[ℂ] K
  /-- the size $`d_n` of the block -/
  d : ℕ
  /-- the class radius $`\theta_n` -/
  θ : ℝ
  /-- the running minimum $`\mu^{\min}_n` of the Reach constants -/
  μmin : ℝ
  /-- $`d_n \ge 1` -/
  d_pos : 0 < d
  /-- $`d_n > n` -/
  d_gt : n < d
  /-- $`(K_n, T_n)` is a block of size $`d_n` -/
  block : IsBlock t d
  /-- $`\theta_n > 0` -/
  θ_pos : 0 < θ
  /-- $`\theta_n \le 1` -/
  θ_le : θ ≤ 1
  /-- $`\mu^{\min}_n > 0` -/
  μmin_pos : 0 < μmin
  /-- $`\|T_n\| \le 3 - 2^{-n}` -/
  norm_t : ‖t‖ ≤ 3 - (1 / 2) ^ n
  /-- before a conversion step, $`6\theta_n \le 2^{-(n+3)}\mu^{\min}_n` -/
  θ_small : n % 3 = 2 → 6 * θ ≤ (1 / 2) ^ (n + 3) * μmin

attribute [instance] Level.nacg Level.ips Level.fd

/-- Level $`0`: $`K_0 = \mathbb C`, $`T_0 = 0`, $`d_0 = 1`, $`\theta_0 = 1` and $`\mu^{\min}_0 = 1`. -/
@[blueprint]
def baseLevel : Level 0 where
  K := ℂ
  t := 0
  d := 1
  θ := 1
  μmin := 1
  d_pos := one_pos
  d_gt := one_pos
  block := by
    refine IspMinimal.isBlock_of_cyclic (x0 := (1 : ℂ)) (Module.finrank_self ℂ) (pow_one _)
      fun ξ => ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp
  θ_pos := one_pos
  θ_le := le_rfl
  μmin_pos := one_pos
  norm_t := by rw [norm_zero, pow_zero]; norm_num
  θ_small := fun h => by omega

/-- The data joining level `n` to level `n + 1`: the embedding `V`, the maps `V^±`, the constants of the
step, and the conclusions of the step theorems. -/
structure Link (n : ℕ) (a : Level n) (b : Level (n + 1)) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  /-- the error of the step -/
  η : ℝ
  /-- the Reach constant of the step (meaningful for `n % 3 = 0`) -/
  μ : ℝ
  /-- the Split error of the step -/
  γ : ℝ
  /-- the conversion exponent of the step (meaningful for `n % 3 = 2`) -/
  c : ℕ
  d_lt : a.d < b.d
  η_pos : 0 < η
  η_le : η ≤ (1 / 2) ^ (n + 1)
  μ_pos : 0 < μ
  γ_nonneg : 0 ≤ γ
  γ_le : γ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_le : b.μmin ≤ a.μmin
  μmin_le_μ : n % 3 = 0 → b.μmin ≤ μ
  inter : ∀ v : a.K, ‖b.t (V v) - V (a.t v)‖ ≤ η * ‖v‖
  poly_le : ∀ p : ℂ[X], p.natDegree < a.d →
    ‖aeval b.t p‖ ≤ max ‖aeval a.t p‖ (2 * l1 p) + η * l1 p
  spill : ∀ p : ℂ[X], p.natDegree < a.d → ∀ v : a.K,
    ‖aeval b.t p (V v) - V (aeval a.t p v)‖ ≤ η * l1 p * ‖v‖
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  pyth : ∀ v : b.K, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : n % 3 = 0 → ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Vp w‖ →
    ∃ A ∈ Cls b.t b.d b.θ, μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ Cls a.t a.d a.θ → Am ∈ Cls a.t a.d a.θ →
    ∃ G ∈ Cls b.t b.d b.θ, ∀ v w : b.K,
      ‖⟪w, G v⟫_ℂ - (⟪Vp w, Ap (Vp v)⟫_ℂ + ⟪Vm w, Am (Vm v)⟫_ℂ) / 2‖ ≤ γ * ‖v‖ * ‖w‖
  conv_lt : n % 3 = 2 → c < b.d
  conv_norm : n % 3 = 2 → ‖b.t ^ c‖ ≤ ‖aeval a.t (ptrunc a.d (cseq n))‖ + 2
  conv_apx : n % 3 = 2 → ∀ v : a.K,
    ‖(b.t ^ c) (V v) - V (aeval a.t (ptrunc a.d (cseq n)) v)‖ ≤ η * ‖v‖

/-- The invariant `‖T_n‖ ≤ 3 - 2^{-n}` is preserved by a step with error `η ≤ 2^{-n-1}`. -/
theorem norm_next {n : ℕ} {x y η : ℝ} (hx : x ≤ 3 - (1 / 2) ^ n) (hη : η ≤ (1 / 2) ^ (n + 1))
    (hy : y ≤ max x 2 + η) : y ≤ 3 - (1 / 2) ^ (n + 1) := by
  have h1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n / 2 := by rw [pow_succ]; ring
  have h3 : max x 2 ≤ 3 - (1 / 2) ^ n := max_le hx (by linarith)
  linarith

/-- A step from level $`n` with error $`\eta \le 2^{-(n+1)}`, new class radius $`\theta' \le \theta_n`,
Split error $`\gamma \le 2^{-(n+3)}\mu^{\min}_n`, Reach if $`n \equiv 0`, the smallness
$`6\theta' \le 2^{-(n+4)}\mu^{\min}_n` if $`n \equiv 1`, and the conversion for $`N_n` with
$`\|S^c\| \le \|N_n(T_n)\| + 2` if $`n \equiv 2 \pmod 3`, yields level $`n + 1` together with the link between the
two levels. The running minimum becomes $`\min(\mu^{\min}_n, \mu)` if $`n \equiv 0` and stays the
same otherwise. -/
@[blueprint]
theorem Level.next_of_step {n : ℕ} (a : Level n) (X : StepData a.K a.t a.d) (θ' μ' γ : ℝ) (c : ℕ)
    (hη : X.η ≤ (1 / 2) ^ (n + 1)) (hθ'0 : 0 < θ') (hθ' : θ' ≤ a.θ) (hμ' : 0 < μ') (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ (1 / 2) ^ (n + 3) * a.μmin) (hsplit : X.HasSplit a.θ θ' γ)
    (hreach : n % 3 = 0 → X.HasReach θ' μ')
    (hsmall : n % 3 = 1 → 6 * θ' ≤ (1 / 2) ^ (n + 4) * a.μmin)
    (hconv : n % 3 = 2 → c < X.Q ∧ ‖X.S ^ c‖ ≤ ‖aeval a.t (ptrunc a.d (cseq n))‖ + 2 ∧
      ∀ v : a.K, ‖(X.S ^ c) (X.V v) - X.V (aeval a.t (ptrunc a.d (cseq n)) v)‖ ≤ X.η * ‖v‖) :
    Nonempty (Σ b : Level (n + 1), Link n a b) := by
  refine ⟨⟨{ K := X.E, t := X.S, d := X.Q, θ := θ'
             μmin := if n % 3 = 0 then min a.μmin μ' else a.μmin
             d_pos := lt_of_le_of_lt (Nat.zero_le _) X.lt
             d_gt := by have := a.d_gt; have := X.lt; omega
             block := X.block
             θ_pos := hθ'0
             θ_le := hθ'.trans a.θ_le
             μmin_pos := ?_
             norm_t := norm_next a.norm_t hη X.norm_S
             θ_small := ?_ },
           { V := X.V, Vm := X.Vm, Vp := X.Vp, η := X.η, μ := μ', γ := γ, c := c
             d_lt := X.lt
             η_pos := X.η_pos
             η_le := hη
             μ_pos := hμ'
             γ_nonneg := hγ0
             γ_le := hγ
             μmin_le := ?_
             μmin_le_μ := ?_
             inter := X.inter
             poly_le := X.poly_le
             spill := X.spill
             Vm_V := X.Vm_V
             Vp_V := X.Vp_V
             pyth := X.pyth
             reach := hreach
             split := hsplit
             conv_lt := fun h => (hconv h).1
             conv_norm := fun h => (hconv h).2.1
             conv_apx := fun h => (hconv h).2.2 }⟩⟩
  · -- `0 < μmin_{n+1}`
    split_ifs
    exacts [lt_min a.μmin_pos hμ', a.μmin_pos]
  · -- the class radius is tiny before a conversion step: `(n + 1) % 3 = 2` means `n % 3 = 1`
    intro h
    split_ifs with h0
    · omega
    · exact hsmall (by omega)
  · -- `μmin_{n+1} ≤ μmin_n`
    change (if n % 3 = 0 then min a.μmin μ' else a.μmin) ≤ a.μmin
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  · -- `μmin_{n+1} ≤ μ'` at a Reach level
    intro h
    change (if n % 3 = 0 then min a.μmin μ' else a.μmin) ≤ μ'
    split_ifs
    exact min_le_right _ _

/-- *One step of the recursion.* Every level $`n` has a successor level, linked to it by
* a two-ended step if $`n \equiv 0 \pmod 3`, whose Reach constant is recorded;
* a two-ended step with new class radius $`\theta_{n+1}` so small that
  $`6\theta_{n+1} \le 2^{-(n+4)}\mu^{\min}_n` if
  $`n \equiv 1`;
* a conversion step for the polynomial $`N_n` if $`n \equiv 2` (note $`d_n \ge 2`, $`N_n(0) = 0`
  and $`\deg N_n < d_n`); then $`\theta_{n+1} = \theta_n`, the Split error is
  $`6\theta_n \le 2^{-(n+3)}\mu^{\min}_n`, and $`\|T_{n+1}^{c}\| \le \|N_n(T_n)\| + 2`.

All parameters of the step are chosen after level $`n` is fixed. The step with
$`n \equiv 1` breaks a circular dependence: the Reach constant of a two-ended step depends on its own
class radius, so the radius has to be reduced by a further two-ended step before a conversion step,
whose Split error $`6\theta` must be small compared with all earlier Reach constants. -/
@[blueprint]
theorem Level.exists_next {n : ℕ} (a : Level n) : Nonempty (Σ b : Level (n + 1), Link n a b) := by
  have hμ := a.μmin_pos
  have hη0 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  have hγ0 : (0 : ℝ) < (1 / 2) ^ (n + 3) * a.μmin := by positivity
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · -- A-step; the new level is a Reach level
    obtain ⟨X, θ', μ', γ, hη, hθ'0, hθ', -, hμ', hγ, hγle, hsplit, hreach⟩ :=
      exists_A_step a.block a.d_pos a.θ a.θ_pos a.θ_le ((1 / 2) ^ (n + 1)) 1
        ((1 / 2) ^ (n + 3) * a.μmin) hη0 one_pos hγ0
    exact a.next_of_step X θ' μ' γ 0 hη hθ'0 hθ' hμ' hγ hγle hsplit (fun _ => hreach)
      (fun h' => by omega) (fun h' => by omega)
  · -- A-step with tiny new class radius; the Reach output is not used
    have hθ0 : (0 : ℝ) < (1 / 2) ^ (n + 4) * a.μmin / 6 := by positivity
    obtain ⟨X, θ', -, γ, hη, hθ'0, hθ', hθ'small, -, hγ, hγle, hsplit, -⟩ :=
      exists_A_step a.block a.d_pos a.θ a.θ_pos a.θ_le ((1 / 2) ^ (n + 1))
        ((1 / 2) ^ (n + 4) * a.μmin / 6) ((1 / 2) ^ (n + 3) * a.μmin) hη0 hθ0 hγ0
    exact a.next_of_step X θ' 1 γ 0 hη hθ'0 hθ' one_pos hγ hγle hsplit (fun h' => by omega)
      (fun _ => by linarith) (fun h' => by omega)
  · -- C-step for the target `ptrunc d_n (cseq n)`; the Split error `6 θ_n` is admissible by
    -- `θ_small`
    have hd1 : 1 < a.d := by have := a.d_gt; omega
    have hN0 : (ptrunc a.d (cseq n)).coeff 0 = 0 := by
      rw [coeff_ptrunc, coeff_cseq_zero, ite_self]
    obtain ⟨X, c, hη, hsplit, hc, hnorm, hconv⟩ :=
      exists_C_step a.block hd1 a.θ a.θ_pos a.θ_le (ptrunc a.d (cseq n)) hN0
        (natDegree_ptrunc_lt a.d a.d_pos _) ((1 / 2) ^ (n + 1)) hη0
    have hθ := a.θ_pos
    exact a.next_of_step X a.θ 1 (6 * a.θ) c hη hθ le_rfl one_pos (by positivity) (a.θ_small h)
      hsplit (fun h' => by omega) (fun h' => by omega) (fun _ => ⟨hc, hnorm, hconv⟩)

/-! ### The recursion -/

/-- The levels of the recursion, chosen one after the other. -/
@[blueprint]
def levelSeq : (n : ℕ) → Level n
  | 0 => baseLevel
  | n + 1 => (Classical.choice (levelSeq n).exists_next).1

/-- The links between consecutive levels. -/
def linkSeq (n : ℕ) : Link n (levelSeq n) (levelSeq (n + 1)) :=
  (Classical.choice (levelSeq n).exists_next).2

/-- The error of the step to level `n`. -/
def ηseq : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq n).η

/-- The Reach constant at level `n` (meaningful for `n % 3 = 1`). -/
def μseq : ℕ → ℝ
  | 0 => 1
  | n + 1 => (linkSeq n).μ

/-- The Split error of the step to level `n`. -/
def γseq : ℕ → ℝ
  | 0 => 0
  | n + 1 => (linkSeq n).γ

/-- The running minimum at level $`n + 1` is at most the Reach constant of every Reach level
$`k + 1 \le n + 1` with $`k \equiv 0 \pmod 3`. This gives condition (T6). -/
@[blueprint]
theorem μmin_le_μ (k n : ℕ) (h : k ≤ n) (hk : k % 3 = 0) :
    (levelSeq (n + 1)).μmin ≤ (linkSeq k).μ := by
  induction n, h using Nat.le_induction with
  | base => exact (linkSeq k).μmin_le_μ hk
  | succ n _ ih => exact ((linkSeq (n + 1)).μmin_le).trans ih

/-- Every polynomial $`Xq` is approximated by the conversion targets $`N_n` of arbitrarily late
steps, of degree at most $`\deg q + 1`: the target {name}`tgt` number $`k` is the target of the steps
from the levels $`n = 3\langle k, j\rangle + 2`, and $`N_n` is that target itself once
$`d_n > n > \deg q + 1`. This gives condition (T8). -/
@[blueprint]
theorem cN_dense (q : ℂ[X]) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ n, M ≤ n ∧ n % 3 = 2 ∧ (ptrunc (levelSeq n).d (cseq n)).natDegree ≤ q.natDegree + 1 ∧
      l1 (ptrunc (levelSeq n).d (cseq n) - X * q) ≤ ε := by
  obtain ⟨k, hkd, hkl⟩ := tgt_dense q ε hε
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * Nat.pair k (M + q.natDegree + 1) + 2 := ⟨_, rfl⟩
  have hc : cseq n = tgt k := by
    unfold cseq
    rw [show n / 3 = Nat.pair k (M + q.natDegree + 1) by omega, Nat.unpair_pair]
  have hnM : M + q.natDegree + 1 ≤ n := by
    have := Nat.right_le_pair k (M + q.natDegree + 1)
    omega
  have ht : ptrunc (levelSeq n).d (cseq n) = tgt k := by
    rw [hc]
    exact ptrunc_of_natDegree_lt _ _ (by have := (levelSeq n).d_gt; omega)
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · rw [ht]; exact hkd
  · rw [ht]; exact hkl

/-- *The construction*, packaged as a generalized tower: $`K_n`, $`T_n`, $`d_n`, $`\theta_n` from the
levels, and $`V_n, V_n^\pm`, $`\eta_n`, $`\mu_n`, $`\gamma_n`, $`c_n` from the links between them. -/
@[blueprint]
def tower : GTower where
  K := fun n => (levelSeq n).K
  nacg := fun n => (levelSeq n).nacg
  ips := fun n => (levelSeq n).ips
  fd := fun n => (levelSeq n).fd
  T := fun n => (levelSeq n).t
  V := fun n => (linkSeq n).V
  Vm := fun n => (linkSeq n).Vm
  Vp := fun n => (linkSeq n).Vp
  d := fun n => (levelSeq n).d
  η := ηseq
  θ := fun n => (levelSeq n).θ
  μ := μseq
  γ := γseq
  cexp := fun n => (linkSeq n).c
  cN := fun n => ptrunc (levelSeq n).d (cseq n)
  d_pos := fun n => (levelSeq n).d_pos
  d_mono := fun n => (linkSeq n).d_lt.le
  η_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq n).η_pos
  η_le := fun n => by
    cases n with
    | zero => exact (pow_zero (1 / 2 : ℝ)).ge
    | succ n => exact (linkSeq n).η_le
  θ_pos := fun n => (levelSeq n).θ_pos
  θ_le := fun n => (levelSeq n).θ_le
  μ_pos := fun n => by
    cases n with
    | zero => exact one_pos
    | succ n => exact (linkSeq n).μ_pos
  γ_nonneg := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (linkSeq n).γ_nonneg
  norm_T := fun n => by
    have h1 := (levelSeq n).norm_t
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    linarith
  inter := fun n => (linkSeq n).inter
  poly_le := fun n => (linkSeq n).poly_le
  spill := fun n => (linkSeq n).spill
  Vm_V := fun n => (linkSeq n).Vm_V
  Vp_V := fun n => (linkSeq n).Vp_V
  pyth := fun n => (linkSeq n).pyth
  reach := fun n => (linkSeq n).reach
  split := fun n => (linkSeq n).split
  γ_le := fun n k hkn hk => by
    -- `k = j + 1` with `j % 3 = 0`, and `n = m + 1` with `j ≤ m`
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact (linkSeq (m + 1)).γ_le.trans
      (mul_le_mul_of_nonneg_left (μmin_le_μ j m (by omega) (by omega)) (by positivity))
  rank_lt := fun n => by
    rw [(levelSeq n).block.finrank_eq, (levelSeq (n + 1)).block.finrank_eq]
    exact (linkSeq n).d_lt
  conv_lt := fun n => (linkSeq n).conv_lt
  conv_deg := fun n _ => natDegree_ptrunc_lt _ (levelSeq n).d_pos _
  conv_norm := fun n => (linkSeq n).conv_norm
  conv_apx := fun n => (linkSeq n).conv_apx
  conv_dense := cN_dense

end Construction

/-- A generalized tower exists. -/
@[blueprint]
theorem exists_tower : Nonempty GTower := ⟨Construction.tower⟩

end Hyp
