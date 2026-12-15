import Subset.ConvProp
import Subset.ConvSplit
import Blueprint.PaperEnv
import VersoBlueprint

/-!
# The conversion step

The conversion step of `overleaf/subset.tex` (§4) in the form of the paper:

* `IsConversion` : parts (a)–(c) of Proposition 4.1;
* `conversion` : Proposition 4.1 (`prop:conversion`);
* `sharp_conversion` : Proposition 4.2 (`prop:sharp`);
* `conversion_theta_one` : Remark 4.3 (`rem:theta-one`);
* `IsConversion.conv_split` : Lemma 5.1 (`lem:conv-split`).

The proofs are those of the conversion grid {name (full := Subset.convGrid)}`convGrid`
(`Subset/ConvProp.lean`); the constant $`K_1` of (4.4) comes from the spectral radius of
$`L = q(F) \Pi_d` (`Subset/ConvSpectral.lean`).
-/

open Polynomial Module
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

/-- Parts (a)–(c) of Proposition 4.1 (`prop:conversion`) for a block $`(K, t, e)`, a polynomial
$`q`, numbers $`\tau, \eta`, integers $`m, c`, an isometry $`J : K \to E`, a block $`(E, S, Je)` and
an operator $`D` on $`E`. -/
structure IsConversion (t : K →L[ℂ] K) (e : K) (q : ℂ[X]) (τ η : ℝ) (m c : ℕ)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (J : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E) : Prop where
  /-- $`m \ge 2` -/
  two_le_m : 2 ≤ m
  /-- $`c > d + \ell`, $`\ell = \max\{1, \deg q\}` -/
  lt_c : d + max 1 q.natDegree < c
  /-- $`\dim E = (m + 1) c` -/
  finrank_E : finrank ℂ E = (m + 1) * c
  /-- $`(E, S, J e)` is a block -/
  block : IsBlock S (J e)
  /-- (a) $`D J = J t` -/
  D_J : D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L t
  /-- (a) $`JK` reduces $`D`: also $`D^\dagger J = J t^\dagger` -/
  Dadj_J : adjoint D ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L adjoint t
  /-- (a) on $`(JK)^\perp`, $`D` is an orthogonal sum of $`m` truncated shifts of weight $`1` and
  length $`d` and of $`m + 1` truncated shifts of weight $`\rho = (1 + \tau)^{1/d}` and length
  $`c - d` -/
  shifts : IsTruncShifts D (LinearMap.range J.toLinearMap) (ι := Fin m ⊕ Fin (m + 1))
    (Sum.elim (fun _ => d) (fun _ => c - d)) (Sum.elim (fun _ => 1) (fun _ => rho τ d))
  /-- (b) $`\|S - D\| \le \eta` -/
  norm_sub_le : ‖S - D‖ ≤ η
  /-- (b), (2.9) `eq:low-diff` -/
  low_diff : ∀ p : ℂ[X], p.natDegree ≤ d → ‖aeval S p - aeval D p‖ ≤ η * l1 p
  /-- (b), (2.10) `eq:low-norm` -/
  low_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (b), (2.11) `eq:low-inter` -/
  low_inter : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (b), (2.11) `eq:low-inter`, adjoints -/
  low_inter_adj : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval S p) ∘L J.toContinuousLinearMap
      - J.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (b), (2.12) `eq:low-comp` with the single copy head $`JK` -/
  low_comp : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p - conjIso J (aeval t p)‖ ≤ (1 + τ + η) * l1 p
  /-- (c) $`J^\dagger S^c J = q(t)` -/
  compress_pow :
    adjoint J.toContinuousLinearMap ∘L (S ^ c) ∘L J.toContinuousLinearMap = aeval t q
  /-- (c) $`\|S^c J - J q(t)\| \le \eta` -/
  pow_inter : ‖(S ^ c) ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t q‖ ≤ η
  /-- (c) $`\|(S^\dagger)^c J - J q(t)^\dagger\| \le \eta` -/
  pow_inter_adj : ‖(adjoint S ^ c) ∘L J.toContinuousLinearMap
      - J.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η

namespace IsConversion

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {τ η : ℝ} {m c : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {J : K →ₗᵢ[ℂ] E} {S D : E →L[ℂ] E}

/-- Parts (a)–(c) with tolerance $`\eta` hold with every larger tolerance. -/
theorem mono (h : IsConversion t e q τ η m c J S D) {η' : ℝ} (hη : η ≤ η') :
    IsConversion t e q τ η' m c J S D where
  two_le_m := h.two_le_m
  lt_c := h.lt_c
  finrank_E := h.finrank_E
  block := h.block
  D_J := h.D_J
  Dadj_J := h.Dadj_J
  shifts := h.shifts
  norm_sub_le := h.norm_sub_le.trans hη
  low_diff p hp := (h.low_diff p hp).trans (by gcongr; exact l1_nonneg p)
  low_norm p hp := (h.low_norm p hp).trans (by gcongr; exact l1_nonneg p)
  low_inter p hp := (h.low_inter p hp).trans (by gcongr; exact l1_nonneg p)
  low_inter_adj p hp := (h.low_inter_adj p hp).trans (by gcongr; exact l1_nonneg p)
  low_comp p hp := (h.low_comp p hp).trans (by gcongr; exact l1_nonneg p)
  compress_pow := h.compress_pow
  pow_inter := h.pow_inter.trans hη
  pow_inter_adj := h.pow_inter_adj.trans hη

/-- *Tests across a conversion step.* Let $`(K,t,e)` be a block of dimension $`d`, let
$`0<\tau,\eta\le1` and $`\theta\in(0,1]`, and let the isometry $`J\colon K\to E` and the block
$`(E,S,Je)` be given by Proposition 4.1 or by Proposition 4.2, with these $`\tau` and $`\eta`. For
all $`p_+,p_-\in\mathcal T_\theta(K,t)` there is $`g\in\mathcal T_\theta(E,S)` with
$$`\bigl\lVert g(S)-\tfrac12J\bigl(p_+(t)+p_-(t)\bigr)J^*\bigr\rVert
\le2(1+\tau+\eta)\theta\le6\theta .` -/
@[blueprint "lem:conv-split", paper_env lemma "5.1"]
theorem conv_split (h : IsConversion t e q τ η m c J S D) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (pp pm : ℂ[X]) (hpp : pp ∈ Tests t θ)
    (hpm : pm ∈ Tests t θ) :
    ∃ g ∈ Tests S θ,
      ‖aeval S g - (1 / 2 : ℂ) • conjIso J (aeval t pp + aeval t pm)‖ ≤ 2 * (1 + τ + η) * θ ∧
      2 * (1 + τ + η) * θ ≤ 6 * θ :=
  conv_split_of_low_comp J S h.low_comp hτ hτ1 hη hη1 θ hθ hθ1 pp pm hpp hpm

end IsConversion

section Grid

variable {t : K →L[ℂ] K} {e : K} {q : ℂ[X]} {ϑ τ Γ : ℝ} {m : ℕ} {γ : ℝ} {c : ℕ}

local notation "𝔊" => convGrid t e q ϑ τ Γ m γ c

theorem ConvPar.d_le_c (P : ConvPar t e q ϑ τ Γ m γ c) : d ≤ (𝔊).c := by
  have := P.lt_c
  change d ≤ c
  omega

/-- The isometry $`J` of a conversion grid, onto the head of row $`0`. -/
def ConvPar.J (P : ConvPar t e q ϑ τ Γ m γ c) : K →ₗᵢ[ℂ] (𝔊).E :=
  (𝔊).Jₗᵢ (r := 0) (Nat.succ_pos m) P.d_le_c

/-- A conversion grid with the conclusions of {name}`conversion_grid_of_le` for $`\xi \le \eta`
satisfies parts (a)–(c) of Proposition 4.1. -/
theorem ConvGridOut.isConversion (P : ConvPar t e q ϑ τ Γ m γ c) {η ξ : ℝ}
    (O : ConvGridOut t e q ϑ τ Γ m γ c η ξ) (hξ : ξ ≤ η) :
    IsConversion t e q τ η m c P.J (𝔊).S (𝔊).D where
  two_le_m := P.two_le_m
  lt_c := P.lt_c
  finrank_E := (𝔊).finrank_E
  block := O.block
  D_J := O.D_J
  Dadj_J := O.Dadj_J
  shifts := O.shifts
  norm_sub_le := ((𝔊).norm_S_sub_D_le_traceNorm O.valid).trans (O.traceNorm_le.trans hξ)
  low_diff := O.low_diff
  low_norm := O.low_norm
  low_inter := O.low_inter
  low_inter_adj := O.low_inter_adj
  low_comp := O.low_comp
  compress_pow := O.compress_pow
  pow_inter := O.pow_inter
  pow_inter_adj := O.pow_inter_adj

/-- The lower bound of Proposition 4.2: for every conversion grid,
$`\|S^c\| \ge \max\{1, \|q(t)\|\}`. -/
theorem ConvPar.le_norm_pow (P : ConvPar t e q ϑ τ Γ m γ c) :
    max 1 ‖aeval t q‖ ≤ ‖(𝔊).S ^ c‖ := by
  have hc := P.lt_c
  have hdc : d < c := by have := convL_pos q; omega
  refine max_le ?_ ?_
  · -- `S^c` maps the gap coordinate `φ_{0,d}` of row `0` to the coordinate `φ_{1,d}` of row `1`
    have h1 : ((𝔊).S ^ c) ((𝔊).φ 0 d) = (𝔊).φ 1 d := by
      rw [convGrid_Sc_gap P (Nat.zero_le m) le_rfl hdc,
        convA_φ (Nat.zero_le m) hdc (Or.inr le_rfl), ite_eq_right (lt_irrefl d),
        Complex.ofReal_one, one_smul]
    have h2 : ‖(𝔊).φ 0 d‖ = 1 := (𝔊).norm_φ (Nat.succ_pos m) hdc
    have h3 : ‖(𝔊).φ 1 d‖ = 1 :=
      (𝔊).norm_φ (by change 1 < m + 1; have := P.two_le_m; omega) hdc
    have := ((𝔊).S ^ c).le_opNorm ((𝔊).φ 0 d)
    rwa [h1, h2, h3, mul_one] at this
  · -- the exact compression `J† S^c J = q(t)`
    rw [← convGrid_compress P]
    calc ‖(𝔊).Ja 0 ∘L ((𝔊).S ^ c) ∘L (𝔊).J 0‖
        ≤ ‖(𝔊).Ja 0‖ * (‖(𝔊).S ^ c‖ * ‖(𝔊).J 0‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖(𝔊).S ^ c‖ * 1) := by
          rw [← (𝔊).adjoint_J 0, LinearIsometryEquiv.norm_map]
          gcongr
          · exact (𝔊).norm_J_le_one 0
          · exact (𝔊).norm_J_le_one 0
      _ = ‖(𝔊).S ^ c‖ := by ring

end Grid

/-- Proposition 4.1 for $`\vartheta \ge 1` and $`\vartheta > |q(0)|`, with the conversion grid of
its proof: this covers Proposition 4.1 ($`\vartheta > \max\{1, |q(0)|\}`) and Remark 4.3
($`\vartheta = 1`). -/
theorem exists_conversion_grid (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) {ϑ τ η : ℝ}
    (hϑ1 : 1 ≤ ϑ) (hq0 : ‖q.eval 0‖ < ϑ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) (P : ConvPar t e q ϑ τ Γ m γ c),
      IsConversion t e q τ η m c P.J (convGrid t e q ϑ τ Γ m γ c).S
        (convGrid t e q ϑ τ Γ m γ c).D ∧
      ‖(convGrid t e q ϑ τ Γ m γ c).S ^ c‖ ≤ max ‖aeval t q‖ ϑ + η := by
  obtain ⟨Γ, hΓ, -, m, hm, H⟩ := conversion_grid_of_le t e hb q ϑ τ η hϑ1 hq0 hτ hτ1 hη hη1
  obtain ⟨γ₀, hγ₀, Λ, hΛ, H⟩ := H η hη
  have hρ := one_lt_rho hτ hb.finrank_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ / γ₀) hρ
  set c := max k (d + max 1 q.natDegree) + 1 with hc
  have hc1 : d + max 1 q.natDegree < c := Nat.lt_succ_of_le (le_max_right _ _)
  have hc2 : Λ ≤ γ₀ * rho τ d ^ (c - 1) := by
    have h1 : rho τ d ^ k ≤ rho τ d ^ (c - 1) :=
      pow_le_pow_right₀ hρ.le (by rw [hc, Nat.add_sub_cancel]; exact le_max_left _ _)
    rw [div_lt_iff₀ hγ₀] at hk
    nlinarith
  have O := H γ₀ hγ₀ le_rfl c hc1 hc2
  have P : ConvPar t e q ϑ τ Γ m γ₀ c := ⟨hb, hϑ1, hτ, hΓ, hm, hγ₀, hc1⟩
  exact ⟨Γ, m, γ₀, c, P, O.isConversion P le_rfl, O.norm_pow⟩

/-- *Polynomial conversion.* Let $`(K,t,e)` be a block of dimension $`d\ge1`, let $`q` be a polynomial,
and let $`\vartheta>\max\{1,\lvert q(0)\rvert\}` and $`0<\tau,\eta\le1`. Put $`\rho=(1+\tau)^{1/d}`
and $`\ell=\max\{1,\deg q\}`. There are integers $`m\ge2`, $`c>d+\ell`, a Hilbert space $`E` of
dimension $`(m+1)c`, an isometry $`J\colon K\to E`, a block $`(E,S,Je)` and an operator $`D` on $`E`
with the following properties.

(a) _Comparison._ $`JK` reduces $`D`, and $`DJ=Jt`. On $`(JK)^\perp`, $`D` is an orthogonal sum of
$`m` truncated shifts of weight $`1` and length $`d` and of $`m+1` truncated shifts of weight
$`\rho` and length $`c-d`.

(b) _Low powers._ $`\lVert S-D\rVert\le\eta`, and the estimates (2.9)–(2.12) hold for every
polynomial $`p` of degree at most $`d`, with the single copy head $`JK`.

(c) _The row shift on the old block._ $`J^*S^cJ=q(t)` and
$$`\lVert S^cJ-Jq(t)\rVert\le\eta,\qquad \lVert(S^*)^cJ-Jq(t)^*\rVert\le\eta .`

(d) _The norm of the row shift._ $`\lVert S^c\rVert\le\max\{\lVert q(t)\rVert,\vartheta\}+\eta`. -/
@[blueprint "prop:conversion", paper_env proposition "4.1"]
theorem conversion (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) {ϑ τ η : ℝ}
    (hϑ : max 1 ‖q.eval 0‖ < ϑ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (m c : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (J : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E),
      IsConversion t e q τ η m c J S D ∧ ‖S ^ c‖ ≤ max ‖aeval t q‖ ϑ + η := by
  obtain ⟨Γ, m, γ, c, P, h, hn⟩ := exists_conversion_grid t e hb q
    ((le_max_left _ _).trans hϑ.le) ((le_max_right _ _).trans_lt hϑ) hτ hτ1 hη hη1
  exact ⟨m, c, _, _, _, _, P.J, _, _, h, hn⟩

/-- This remark is not used in the sequel. When $`\lvert q(0)\rvert<1` one may even take $`\vartheta=1`
in Proposition 4.1. Choose $`\lvert q(0)\rvert<b<1` in its proof. Then (4.4) holds with
$`\vartheta=1`, the bound $`\lVert A\rVert\le\max\{\lVert q(t)\rVert,1\}` still holds, $`G_r=\Gamma`
for every $`r`, and the sum of the $`m` recursion-head contributions to the boundary sum is bounded
by $`m\gamma\rho^{d'}(1+\lvert q\rvert_1)/\Gamma`, which can be made arbitrarily small after $`m`
has been fixed. For example, this applies to $`q(z)=2z` with $`\vartheta=1`, although $`\lVert
q\rVert_{\mathbb D}=2`. -/
@[blueprint "rem:theta-one", paper_env remark "4.3"]
theorem conversion_theta_one (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) {τ η : ℝ}
    (hq0 : ‖q.eval 0‖ < 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (m c : ℕ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : FiniteDimensional ℂ E) (J : K →ₗᵢ[ℂ] E) (S D : E →L[ℂ] E),
      IsConversion t e q τ η m c J S D ∧ ‖S ^ c‖ ≤ max ‖aeval t q‖ 1 + η := by
  obtain ⟨Γ, m, γ, c, P, h, hn⟩ := exists_conversion_grid t e hb q le_rfl hq0 hτ hτ1 hη hη1
  exact ⟨m, c, _, _, _, _, P.J, _, _, h, hn⟩

/-- $`|q(0)| \le \|q(t)\|` for a block: $`t` is nilpotent, so $`0 \in \sigma(t)` and
$`q(0) \in \sigma(q(t))`. -/
theorem IsBlock.norm_eval_zero_le {t : K →L[ℂ] K} {e : K} (hb : IsBlock t e) (q : ℂ[X]) :
    ‖q.eval 0‖ ≤ ‖aeval t q‖ := by
  have : Nontrivial K := Module.nontrivial_of_finrank_pos hb.finrank_pos
  have h0 : (0 : ℂ) ∈ spectrum ℂ t := (spectrum.zero_mem_iff ℂ).2 hb.nilpotent.not_isUnit
  exact spectrum.norm_le_norm_of_mem (spectrum.subset_polynomial_aeval t q ⟨0, h0, rfl⟩)

/-- *Sharp conversion.* Let $`(K,t,e)` be a block of dimension $`d\ge1`, let $`q` be a complex
polynomial, and let $`0<\tau,\eta\le1`. Put $`\rho=(1+\tau)^{1/d}` and $`\ell=\max\{1,\deg q\}`.
There are integers $`m\ge2` and $`c>d+\ell`, a Hilbert space $`E` of dimension $`(m+1)c`, an
isometry $`J\colon K\to E`, a block $`(E,S,Je)` and an operator $`D` on $`E`, all arising from a
conversion grid as in the proof of Proposition 4.1, which satisfy parts (a)–(c) of Proposition 4.1
and
$$`\max\{1,\lVert q(t)\rVert\}\le\lVert S^c\rVert\le\max\{1,\lVert q(t)\rVert\}+\eta . \tag{4.8}`
The lower bound in (4.8) holds for every conversion grid as in the proof of Proposition 4.1, so
$`\max\{1,\lVert q(t)\rVert\}` is the infimum of the possible row-shift norms in this construction. -/
@[blueprint "prop:sharp", paper_env proposition "4.2"]
theorem sharp_conversion (t : K →L[ℂ] K) (e : K) (hb : IsBlock t e) (q : ℂ[X]) {τ η : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    (∃ (ϑ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ) (P : ConvPar t e q ϑ τ Γ m γ c),
      IsConversion t e q τ η m c P.J (convGrid t e q ϑ τ Γ m γ c).S
        (convGrid t e q ϑ τ Γ m γ c).D ∧
      max 1 ‖aeval t q‖ ≤ ‖(convGrid t e q ϑ τ Γ m γ c).S ^ c‖ ∧
      ‖(convGrid t e q ϑ τ Γ m γ c).S ^ c‖ ≤ max 1 ‖aeval t q‖ + η) ∧
    ∀ (ϑ Γ : ℝ) (m : ℕ) (γ : ℝ) (c : ℕ), ConvPar t e q ϑ τ Γ m γ c →
      max 1 ‖aeval t q‖ ≤ ‖(convGrid t e q ϑ τ Γ m γ c).S ^ c‖ := by
  refine ⟨?_, fun ϑ Γ m γ c P => P.le_norm_pow⟩
  -- `ϑ = max{1, |q(0)|} + η/2`, with the tolerance `η/2`
  have hq0 := hb.norm_eval_zero_le q
  have h1 := le_max_left 1 ‖q.eval 0‖
  have h2 := le_max_right 1 ‖q.eval 0‖
  obtain ⟨Γ, m, γ, c, P, h, hn⟩ := exists_conversion_grid t e hb q
    (ϑ := max 1 ‖q.eval 0‖ + η / 2) (by linarith) (by linarith) hτ hτ1 (half_pos hη) (by linarith)
  refine ⟨_, Γ, m, γ, c, P, h.mono (by linarith), P.le_norm_pow, hn.trans ?_⟩
  have h3 : max 1 ‖q.eval 0‖ ≤ max 1 ‖aeval t q‖ := max_le_max le_rfl hq0
  have h4 : ‖aeval t q‖ ≤ max 1 ‖aeval t q‖ := le_max_right _ _
  have h5 : max ‖aeval t q‖ (max 1 ‖q.eval 0‖ + η / 2) ≤ max 1 ‖aeval t q‖ + η / 2 :=
    max_le (by linarith) (by linarith)
  linarith

end Subset
