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
module

public import Hyp.GTower

@[expose] public section

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Hyp

open IspMinimal (l1 l1_nonneg IsBlock Alg2)

variable (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- Output of the two-ended step. `P0`, `PF` are the adjoints of the isometries `ι0`, `ιF`. -/
structure AOut (t : K →L[ℂ] K) (d : ℕ) (lam η : ℝ) where
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  S : E →L[ℂ] E
  Q : ℕ
  P : ℕ
  ι0 : K →ₗᵢ[ℂ] E
  ιF : K →ₗᵢ[ℂ] E
  P0 : E →L[ℂ] K
  PF : E →L[ℂ] K
  block : IsBlock S Q
  lt : d < Q
  P_pos : 0 < P
  adj0 : ∀ (x : E) (v : K), ⟪ι0 v, x⟫_ℂ = ⟪v, P0 x⟫_ℂ
  adjF : ∀ (x : E) (v : K), ⟪ιF v, x⟫_ℂ = ⟪v, PF x⟫_ℂ
  orth : ∀ v w : K, ⟪ι0 v, ιF w⟫_ℂ = 0
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  spill0 : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ι0 v) - ι0 (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  spillF : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ιF v) - ιF (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  inter0 : ∀ v : K, ‖S (ι0 v) - ι0 (t v)‖ ≤ η * ‖v‖
  interF : ∀ v : K, ‖S (ιF v) - ιF (t v)‖ ≤ η * ‖v‖
  /-- `S ^ P = lam • (ιF t ιF* − ι0 t ι0*)` up to an operator of norm `≤ 2`. -/
  pow_P : ∀ x : E, ‖(S ^ P) x - (lam : ℂ) • (ιF (t (PF x)) - ι0 (t (P0 x)))‖ ≤ 2 * ‖x‖
  /-- qualitative Reach -/
  reach : ∀ v w : E, P0 v ≠ 0 → PF w ≠ 0 → ∃ A ∈ Alg2 S, ⟪w, A v⟫_ℂ ≠ 0

attribute [instance] AOut.nacg AOut.ips AOut.fd

/-- Output of the conversion step. `Pr` is the adjoint of the isometry `ι`. -/
structure COut (t : K →L[ℂ] K) (d : ℕ) (α β : ℂ) (η : ℝ) where
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  S : E →L[ℂ] E
  Q : ℕ
  c : ℕ
  ι : K →ₗᵢ[ℂ] E
  Pr : E →L[ℂ] K
  block : IsBlock S Q
  lt : d < Q
  c_lt : c < Q
  adj : ∀ (x : E) (v : K), ⟪ι v, x⟫_ℂ = ⟪v, Pr x⟫_ℂ
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  spill : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (ι v) - ι (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  inter : ∀ v : K, ‖S (ι v) - ι (t v)‖ ≤ η * ‖v‖
  /-- off the copy, low-degree polynomials of `S` are bounded by the `ℓ¹` norm of the coefficients -/
  off_head : ∀ p : ℂ[X], p.natDegree < d → ∀ x : E,
    ‖aeval S p x - ι (aeval t p (Pr x))‖ ≤ (2 + η) * l1 p * ‖x‖
  norm_pow : ‖S ^ c‖ ≤ 2 * max ‖t‖ 2 + 22
  /-- conversion: `S ^ c ≈ α + β t` on the copy -/
  conv : ∀ v : K, ‖(S ^ c) (ι v) - ι (α • v + β • t v)‖ ≤ η * ‖v‖

attribute [instance] COut.nacg COut.ips COut.fd

/-- The part of a step `(K, t, d) → (E, S, Q)` that enters `GTower` verbatim. -/
structure StepData (t : K →L[ℂ] K) (d : ℕ) where
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [fd : FiniteDimensional ℂ E]
  S : E →L[ℂ] E
  Q : ℕ
  V : K →ₗᵢ[ℂ] E
  Vm : E →L[ℂ] K
  Vp : E →L[ℂ] K
  η : ℝ
  block : IsBlock S Q
  lt : d < Q
  η_pos : 0 < η
  norm_S : ‖S‖ ≤ max ‖t‖ 2 + η
  inter : ∀ v : K, ‖S (V v) - V (t v)‖ ≤ η * ‖v‖
  poly_le : ∀ p : ℂ[X], p.natDegree < d → ‖aeval S p‖ ≤ max ‖aeval t p‖ (2 * l1 p) + η * l1 p
  spill : ∀ p : ℂ[X], p.natDegree < d → ∀ v : K,
    ‖aeval S p (V v) - V (aeval t p v)‖ ≤ η * l1 p * ‖v‖
  Vm_V : ∀ b : K, Vm (V b) = b
  Vp_V : ∀ b : K, Vp (V b) = b
  pyth : ∀ v : E, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2

attribute [instance] StepData.nacg StepData.ips StepData.fd

variable {K}
variable {t : K →L[ℂ] K} {d : ℕ}

/-- Split from the class `Cls t d θ` to the class `Cls S Q θ'`, with error `γ`. -/
def StepData.HasSplit (X : StepData K t d) (θ θ' γ : ℝ) : Prop :=
  ∀ Ap Am : K →L[ℂ] K, Ap ∈ Cls t d θ → Am ∈ Cls t d θ →
    ∃ G ∈ Cls X.S X.Q θ', ∀ v w : X.E,
      ‖⟪w, G v⟫_ℂ - (⟪X.Vp w, Ap (X.Vp v)⟫_ℂ + ⟪X.Vm w, Am (X.Vm v)⟫_ℂ) / 2‖ ≤ γ * ‖v‖ * ‖w‖

/-- Reach in the class `Cls S Q θ'`, with constant `μ`. -/
def StepData.HasReach (X : StepData K t d) (θ' μ : ℝ) : Prop :=
  ∀ v w : X.E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖X.Vm v‖ → 1 / 2 ≤ ‖X.Vp w‖ →
    ∃ A ∈ Cls X.S X.Q θ', μ ≤ (⟪w, A v⟫_ℂ).re

end Hyp
