/-
Interfaces between the concrete step constructions (`Hyp.AStep`, `Hyp.CStep`), the abstract derivation of
Split and Reach (`Hyp.Step`) and the recursion (`Hyp.Construction`).

* `AOut K t d lam η` : what the two-ended "A-step" delivers for a block `(K, t)` of size `d`:
  a bigger block `(E, S)` containing two orthogonal isometric copies `ι0 K`, `ιF K` of `K`, such that
  low-degree polynomials of `S` behave as those of `t` on the copies and are bounded by `2 ‖·‖_{ℓ¹}` elsewhere,
  and a power `S ^ P` which is `lam • (t on the F-copy − t on the 0-copy)` up to an operator of norm `≤ 2`.
* `COut K t d α β η` : what the one-ended conversion step delivers: one copy `ι K`, and a power `S ^ c`
  of norm `≤ 2 max(‖t‖, 2) + 22` acting on the copy as `α + β t` up to `η`.
* `StepData K t d` : the part of a step that enters `Hyp.GTower` directly.
-/

import Hyp.GTower

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The output of the two-ended step for a block $`(K, t)` of size $`d`, $`\lambda \ge 1` and
$`0 < \eta \le 1`: a block $`(E, S)` of size $`Q > d`, linear isometries
$`\iota_0, \iota_F \colon K \to E` with orthogonal ranges and adjoints $`P_0, P_F`, and an integer
$`\pi \ge 1`, such that
1. $`\|S\| \le \max(\|t\|, 2) + \eta`, and for $`\deg p < d`, $`v \in K` and both copies $`\iota`:
   $`\|p(S)\| \le \max(\|p(t)\|, 2\|p\|_1) + \eta\|p\|_1` and
   $`\|p(S)\iota v - \iota\, p(t)v\| \le \eta\|p\|_1\|v\|`;
2. $`\|S^\pi x - \lambda(\iota_F\,t\,P_Fx - \iota_0\,t\,P_0x)\| \le 2\|x\|` for all $`x \in E`;
3. if $`P_0v \ne 0` and $`P_Fw \ne 0`, then $`\langle w, Av\rangle \ne 0` for some
   $`A \in S^2\mathbb C[S]`. -/
@[blueprint (uses := ["IspMinimal.IsBlock", "IspMinimal.Alg2", "IspMinimal.l1"])]
structure AOut (t : K →L[ℂ] K) (d : ℕ) (lam η : ℝ) where
  /-- the new space $`E` -/
  E : Type
  /-- the norm of $`E` -/
  [nacg : NormedAddCommGroup E]
  /-- the inner product of $`E` -/
  [ips : InnerProductSpace ℂ E]
  /-- $`E` is finite-dimensional -/
  [fd : FiniteDimensional ℂ E]
  /-- the new operator $`S` -/
  S : E →L[ℂ] E
  /-- the size $`Q` of the new block -/
  Q : ℕ
  /-- the exponent $`\pi` -/
  P : ℕ
  /-- the first copy $`\iota_0` -/
  ι0 : K →ₗᵢ[ℂ] E
  /-- the second copy $`\iota_F` -/
  ιF : K →ₗᵢ[ℂ] E
  /-- the adjoint $`P_0` of $`\iota_0` -/
  P0 : E →L[ℂ] K
  /-- the adjoint $`P_F` of $`\iota_F` -/
  PF : E →L[ℂ] K
  /-- $`(E, S)` is a block of size $`Q` -/
  block : IsBlock S Q
  /-- $`d < Q` -/
  lt : d < Q
  /-- $`\pi \ge 1` -/
  P_pos : 0 < P
  /-- $`P_0 = \iota_0^*` -/
  adj0 : ∀ (x : E) (v : K), ⟪ι0 v, x⟫_ℂ = ⟪v, P0 x⟫_ℂ
  /-- $`P_F = \iota_F^*` -/
  adjF : ∀ (x : E) (v : K), ⟪ιF v, x⟫_ℂ = ⟪v, PF x⟫_ℂ
  /-- the two copies are orthogonal -/
  orth : ∀ v w : K, ⟪ι0 v, ιF w⟫_ℂ = 0
  /-- $`\|S\| \le \max(\|t\|, 2) + \eta` -/
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  /-- the norm bound for polynomials of degree less than $`d` -/
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  /-- $`\iota_0` nearly intertwines polynomials of degree less than $`d` -/
  spill0 : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ι0 v) - ι0 (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  /-- $`\iota_F` nearly intertwines polynomials of degree less than $`d` -/
  spillF : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ιF v) - ιF (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  /-- $`\iota_0` nearly intertwines $`t` and $`S` -/
  inter0 : ∀ v : K, ‖S (ι0 v) - ι0 (t v)‖ ≤ η * ‖v‖
  /-- $`\iota_F` nearly intertwines $`t` and $`S` -/
  interF : ∀ v : K, ‖S (ιF v) - ιF (t v)‖ ≤ η * ‖v‖
  /-- $`S^\pi = \lambda(\iota_F\,t\,P_F - \iota_0\,t\,P_0)` up to an operator of norm at most $`2` -/
  pow_P : ∀ x : E, ‖(S ^ P) x - (lam : ℂ) • (ιF (t (PF x)) - ι0 (t (P0 x)))‖ ≤ 2 * ‖x‖
  /-- qualitative Reach -/
  reach : ∀ v w : E, P0 v ≠ 0 → PF w ≠ 0 → ∃ A ∈ Alg2 S, ⟪w, A v⟫_ℂ ≠ 0

attribute [instance] AOut.nacg AOut.ips AOut.fd

/-- The output of the conversion step for a block $`(K, t)` of size $`d`, $`\alpha, \beta \in \mathbb C`
with $`|\alpha| + |\beta| \le 2` and $`0 < \eta \le 1`: a block $`(E, S)` of size $`Q > d`, a linear
isometry $`\iota \colon K \to E` with adjoint $`\iota^*`, and an integer $`c < Q`, such that
1. $`\|S\| \le \max(\|t\|, 2) + \eta`, and for $`\deg p < d`, $`v \in K` and $`x \in E`:
   $`\|p(S)\| \le \max(\|p(t)\|, 2\|p\|_1) + \eta\|p\|_1`,
   $`\|p(S)\iota v - \iota\, p(t)v\| \le \eta\|p\|_1\|v\|` and
   $`\|p(S)x - \iota\, p(t)\iota^*x\| \le (2 + \eta)\|p\|_1\|x\|`;
2. $`\|S^c\iota v - \iota(\alpha v + \beta tv)\| \le \eta\|v\|` for all $`v \in K`;
3. $`\|S^c\| \le 2\max(\|t\|, 2) + 22`. -/
@[blueprint]
structure COut (t : K →L[ℂ] K) (d : ℕ) (α β : ℂ) (η : ℝ) where
  /-- the new space $`E` -/
  E : Type
  /-- the norm of $`E` -/
  [nacg : NormedAddCommGroup E]
  /-- the inner product of $`E` -/
  [ips : InnerProductSpace ℂ E]
  /-- $`E` is finite-dimensional -/
  [fd : FiniteDimensional ℂ E]
  /-- the new operator $`S` -/
  S : E →L[ℂ] E
  /-- the size $`Q` of the new block -/
  Q : ℕ
  /-- the conversion exponent $`c` -/
  c : ℕ
  /-- the copy $`\iota` -/
  ι : K →ₗᵢ[ℂ] E
  /-- the adjoint $`\iota^*` of $`\iota` -/
  Pr : E →L[ℂ] K
  /-- $`(E, S)` is a block of size $`Q` -/
  block : IsBlock S Q
  /-- $`d < Q` -/
  lt : d < Q
  /-- $`c < Q` -/
  c_lt : c < Q
  /-- $`\iota^*` is the adjoint of $`\iota` -/
  adj : ∀ (x : E) (v : K), ⟪ι v, x⟫_ℂ = ⟪v, Pr x⟫_ℂ
  /-- $`\|S\| \le \max(\|t\|, 2) + \eta` -/
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  /-- the norm bound for polynomials of degree less than $`d` -/
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  /-- $`\iota` nearly intertwines polynomials of degree less than $`d` -/
  spill : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ι v) - ι (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  /-- $`\iota` nearly intertwines $`t` and $`S` -/
  inter : ∀ v : K, ‖S (ι v) - ι (t v)‖ ≤ η * ‖v‖
  /-- off the copy, polynomials of $`S` of degree less than $`d` are bounded by $`(2 + \eta)\|p\|_1` -/
  off_head : ∀ p : ℂ[X], p.natDegree < d → ∀ x : E,
    ‖aeval S p x - ι (aeval t p (Pr x))‖ ≤ (2 + η) * l1 p * ‖x‖
  /-- $`\|S^c\| \le 2\max(\|t\|, 2) + 22` -/
  norm_pow : ‖S ^ c‖ ≤ 2 * max ‖t‖ 2 + 22
  /-- conversion: $`S^c` acts on the copy almost as $`\alpha + \beta t` -/
  conv : ∀ v : K, ‖(S ^ c) (ι v) - ι (α • v + β • t v)‖ ≤ η * ‖v‖

attribute [instance] COut.nacg COut.ips COut.fd

/-- The data of a step from a block $`(K, t)` of size $`d` that enter a generalized tower directly: a
block $`(E, S)` of size $`Q > d`, a linear isometry $`V \colon K \to E`, maps
$`V^\pm \colon E \to K` and an error $`\eta > 0`, satisfying the conditions (T1)–(T3) with
$`\eta_{n+1} = \eta`. -/
@[blueprint]
structure StepData (t : K →L[ℂ] K) (d : ℕ) where
  /-- the new space $`E` -/
  E : Type
  /-- the norm of $`E` -/
  [nacg : NormedAddCommGroup E]
  /-- the inner product of $`E` -/
  [ips : InnerProductSpace ℂ E]
  /-- $`E` is finite-dimensional -/
  [fd : FiniteDimensional ℂ E]
  /-- the new operator $`S` -/
  S : E →L[ℂ] E
  /-- the size $`Q` of the new block -/
  Q : ℕ
  /-- the embedding $`V \colon K \to E` -/
  V : K →ₗᵢ[ℂ] E
  /-- the map $`V^- \colon E \to K` -/
  Vm : E →L[ℂ] K
  /-- the map $`V^+ \colon E \to K` -/
  Vp : E →L[ℂ] K
  /-- the error $`\eta` of the step -/
  η : ℝ
  /-- $`(E, S)` is a block of size $`Q` -/
  block : IsBlock S Q
  /-- $`d < Q` -/
  lt : d < Q
  /-- $`\eta > 0` -/
  η_pos : 0 < η
  /-- $`\|S\| \le \max(\|t\|, 2) + \eta` -/
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  /-- $`V` nearly intertwines $`t` and $`S` -/
  inter : ∀ v : K, ‖S (V v) - V (t v)‖ ≤ η * ‖v‖
  /-- the norm bound for polynomials of degree less than $`d` -/
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  /-- $`V` nearly intertwines polynomials of degree less than $`d` -/
  spill : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (V v) - V (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  /-- $`V^-V = \mathrm{id}` -/
  Vm_V : ∀ b : K, Vm (V b) = b
  /-- $`V^+V = \mathrm{id}` -/
  Vp_V : ∀ b : K, Vp (V b) = b
  /-- $`\tfrac12(\|V^-v\|^2 + \|V^+v\|^2) \le \|v\|^2` -/
  pyth : ∀ v : E, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2

attribute [instance] StepData.nacg StepData.ips StepData.fd

variable {K}
variable {t : K →L[ℂ] K} {d : ℕ}

/-- Split from the class $`\mathcal C(t, d, \theta)` to the class $`\mathcal C(S, Q, \theta')` with
error $`\gamma`, as in condition (T5). -/
@[blueprint]
def StepData.HasSplit (X : StepData K t d) (θ θ' γ : ℝ) : Prop :=
  ∀ Ap Am : K →L[ℂ] K, Ap ∈ Cls t d θ → Am ∈ Cls t d θ →
    ∃ G ∈ Cls X.S X.Q θ', ∀ v w : X.E,
      ‖⟪w, G v⟫_ℂ - (⟪X.Vp w, Ap (X.Vp v)⟫_ℂ + ⟪X.Vm w, Am (X.Vm v)⟫_ℂ) / 2‖ ≤ γ * ‖v‖ * ‖w‖

/-- Reach in the class $`\mathcal C(S, Q, \theta')` with constant $`\mu`, as in condition (T4). -/
@[blueprint]
def StepData.HasReach (X : StepData K t d) (θ' μ : ℝ) : Prop :=
  ∀ v w : X.E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖X.Vm v‖ → 1 / 2 ≤ ‖X.Vp w‖ →
    ∃ A ∈ Cls X.S X.Q θ', μ ≤ (⟪w, A v⟫_ℂ).re

end Hyp
