/-
`convex-ISP-05.tex`: Theorem C (`thm:C`, stated in §1.d, proved in §5.5): towers with super-decay.
-/
import Convex.TheoremB
import Convex.TowerReal
import Convex.RealScalars

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

open IspMinimal

namespace Tower

variable (P : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

#exit

include hJ in
/-- The limit space has dimension at least two (it is infinite-dimensional). -/
@[blueprint]
theorem two_le_rank : 2 ≤ Module.rank ℂ H := by
  have h1 : Module.rank ℂ (P.K 1) ≤ Module.rank ℂ H :=
    LinearMap.rank_le_of_injective (J 1).toLinearMap (J 1).injective
  have h2 : (3 : ℕ) ≤ P.d 1 := by simpa using P.three_pow_le_d 1
  have h3 : ((2 : ℕ) : Cardinal) ≤ Module.rank ℂ (P.K 1) := by
    rw [← Module.finrank_eq_rank ℂ (P.K 1)]
    exact_mod_cast (by unfold Tower.d at h2; omega : 2 ≤ finrank ℂ (P.K 1))
  exact_mod_cast h3.trans h1

/-- Theorem C(a): for the limit operator $`T` of a tower satisfying (T6),
$`T \in \mathrm{SA}(H)` and $`\operatorname{Lat}(T) = \{\{0\}, H\}`; consequently, for every
$`\lambda \in \mathbb{C} \setminus \mathbb{R}` with $`|\lambda| \ge 1` and every
$`w \in \mathbb{C} \setminus \{0\}`, neither $`\lambda(I + wT)` nor its adjoint has a non-trivial
closed invariant convex set. -/
@[blueprint]
theorem thmC_a (h6 : P.T6) :
    SA (P.limitOp J hJ) ∧ Ltriv (P.limitOp J hJ) ∧
      ∀ lam : ℂ, lam.im ≠ 0 → 1 ≤ ‖lam‖ → ∀ w : ℂ, w ≠ 0 →
        Ctriv (lam • (1 + w • P.limitOp J hJ)) ∧
        Ctriv (ContinuousLinearMap.adjoint (lam • (1 + w • P.limitOp J hJ))) := by
  have hSA := P.prop_tower_SA J hJ h6
  have hL := P.thm_tower J hJ
  refine ⟨hSA, hL, fun lam hlam hlam1 w hw => ?_⟩
  exact ⟨corB1 (P.two_le_rank J hJ) (Or.inl hSA) hL hlam hlam1 hw,
    corB1_adjoint (P.two_le_rank J hJ) (Or.inl hSA) hL hlam hlam1 hw⟩

variable {P}
variable (R : P.RealStr)

omit [CompleteSpace H] in
/-- $`\dim H_\mathbb{R} \ge 2`, as needed for Corollary B2: $`K_{1,\mathbb{R}} \subset H_\mathbb{R}`
and $`\dim_\mathbb{R} K_{1,\mathbb{R}} = \dim_\mathbb{C} K_1 \ge 3`. -/
@[blueprint]
theorem RealStr.two_le_rank_HR : 2 ≤ Module.rank ℝ (R.HR J) := by
  -- `dim_ℝ K_1 ≤ 2 dim_ℝ K_{1,ℝ}`, since `(x, y) ↦ x + iy` maps `K_{1,ℝ}²` onto `K_1`
  let g : (R.KR 1 × R.KR 1) →ₗ[ℝ] P.K 1 :=
    { toFun := fun p => (p.1 : P.K 1) + Complex.I • (p.2 : P.K 1)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]; abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_add]
        rw [smul_comm] }
  have hg : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, hx, y, hy, rfl⟩ := (R.isRealForm 1).exists_decomp z
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have h1 : finrank ℝ (P.K 1) ≤ 2 * finrank ℝ (R.KR 1) := by
    have := LinearMap.finrank_range_le g
    rw [hg, finrank_top, Module.finrank_prod] at this
    omega
  have h2 : finrank ℝ (P.K 1) = 2 * P.d 1 := finrank_real_of_complex _
  have h3 : 3 ≤ P.d 1 := by simpa using P.three_pow_le_d 1
  -- `K_{1,ℝ} → H_ℝ`, `v ↦ J_1 v`, is injective
  let f : R.KR 1 →ₗ[ℝ] R.HR J :=
    (((J 1).toLinearMap.restrictScalars ℝ).comp (R.KR 1).subtype).codRestrict (R.HR J)
      fun v => R.J_mem J 1 v.2
  have hf : Function.Injective f := by
    intro a b hab
    have : J 1 a = J 1 b := congrArg Subtype.val hab
    exact Subtype.ext ((J 1).injective this)
  have h4 := LinearMap.rank_le_of_injective f hf
  rw [← Module.finrank_eq_rank] at h4
  refine le_trans ?_ h4
  exact_mod_cast (by omega : 2 ≤ finrank ℝ (R.KR 1))

/-- Theorem C(b), first assertion: if the tower is real, then
$`T_\mathbb{R} \in \mathrm{SA}(H_\mathbb{R}) \cap \mathcal{Q}_{\mathrm{triv}}(H_\mathbb{R})`, and
$`-\rho(I + wT_\mathbb{R})` has no non-trivial closed invariant convex set for $`\rho \ge 1` and
$`w \in \mathbb{R} \setminus \{0\}`. -/
@[blueprint]
theorem thmC_b (h6 : P.T6) :
    SA (R.limitOpR J hJ) ∧ QtrivR (R.limitOpR J hJ) ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ w : ℝ, w ≠ 0 → Ctriv ((-ρ) • (1 + w • R.limitOpR J hJ)) := by
  -- Proposition 5.5 (real half)
  have hSA := R.prop_tower_SA J hJ h6
  have hQ := R.prop_tower_Qtriv J hJ h6
  -- "The lattice of `T_ℝ` is trivial, because the complexification of a closed invariant subspace of
  -- `T_ℝ` is a closed invariant subspace of `T`."
  have hL : Ltriv (R.limitOpR J hJ) := ltriv_of_ltriv_complexify _ hQ.2
  -- Corollary B2
  exact ⟨hSA, hQ, fun ρ hρ w hw => corB2 (R.two_le_rank_HR J) (Or.inl hSA) hL hρ hw⟩

include R in
/-- Theorem C(b), last assertion: for a real tower, $`w \in \mathbb{R} \setminus \{0\}` and
$`\lambda \in \mathbb{C}`, the operator $`\lambda(I + wT)` has no non-trivial closed invariant
convex set if and only if $`\lambda \notin \mathbb{R}` and $`|\lambda| \ge 1`. The real structure
`R` is a hypothesis. -/
@[blueprint]
theorem thmC_b_iff (h6 : P.T6) (w : ℝ) (hw : w ≠ 0) (lam : ℂ) :
    Ctriv (lam • (1 + (w : ℂ) • P.limitOp J hJ)) ↔ lam.im ≠ 0 ∧ 1 ≤ ‖lam‖ := by
  have : Nontrivial H :=
    rank_pos_iff_nontrivial.1 (lt_of_lt_of_le (by norm_num) (P.two_le_rank J hJ))
  constructor
  · intro hC
    by_contra hcon
    rw [not_and_or, not_not, not_le] at hcon
    rcases hcon with him | hlt
    · -- `λ ∈ ℝ`: `λ(I + wT)` maps `H_ℝ` into itself, a non-trivial closed invariant convex set
      have hlam : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
      have hre : IsRealStr (R.HR J) :=
        ⟨(R.isRealForm_HR J hJ).inner_im, (R.isRealForm_HR J hJ).exists_decomp⟩
      obtain ⟨hconv, hnt⟩ := realStr_nontrivial_invariant hre _ (R.limitOp_mem J hJ) lam.re w
      rw [← hlam] at hnt
      exact hC ⟨_, hconv, hnt⟩
    · -- `|λ| < 1`: `r(λ(I + wT)) = |λ| < 1`, Lemma 2.2(b)
      exact not_ctriv_of_norm_lt_one (P.prop_tower_quasinilpotent J hJ h6) lam w hlt hC
  · -- `λ ∉ ℝ`, `|λ| ≥ 1`: part (a)
    rintro ⟨h1, h2⟩
    exact ((P.thmC_a J hJ h6).2.2 lam h1 h2 w (by exact_mod_cast hw)).1

/-- Towers with super-decay. Let $`T` be the limit operator, on the limit space $`H`, of a tower
satisfying (T6).
(a) $`T \in \mathrm{SA}(H)` and $`\operatorname{Lat}(T) = \{\{0\}, H\}`. Consequently, for every
$`\lambda \in \mathbb{C} \setminus \mathbb{R}` with $`|\lambda| \ge 1` and every
$`w \in \mathbb{C} \setminus \{0\}`, neither $`\lambda(I + wT)` nor its adjoint has a non-trivial
closed invariant convex set.
(b) If the tower is real, then
$`T_\mathbb{R} \in \mathrm{SA}(H_\mathbb{R}) \cap \mathcal{Q}_{\mathrm{triv}}(H_\mathbb{R})`, and
$`-\rho(I + wT_\mathbb{R})` has no non-trivial closed invariant convex set for $`\rho \ge 1` and
$`w \in \mathbb{R} \setminus \{0\}`. Moreover, for $`w \in \mathbb{R} \setminus \{0\}` and
$`\lambda \in \mathbb{C}`, the operator $`\lambda(I + wT)` has no non-trivial closed invariant
convex set if and only if $`\lambda \notin \mathbb{R}` and $`|\lambda| \ge 1`. -/
@[blueprint "thm:C"]
theorem theoremC (h6 : P.T6) :
    (SA (P.limitOp J hJ) ∧ Ltriv (P.limitOp J hJ) ∧
      ∀ lam : ℂ, lam.im ≠ 0 → 1 ≤ ‖lam‖ → ∀ w : ℂ, w ≠ 0 →
        Ctriv (lam • (1 + w • P.limitOp J hJ)) ∧
        Ctriv (ContinuousLinearMap.adjoint (lam • (1 + w • P.limitOp J hJ)))) ∧
    ∀ R : P.RealStr, (SA (R.limitOpR J hJ) ∧ QtrivR (R.limitOpR J hJ) ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ∀ w : ℝ, w ≠ 0 → Ctriv ((-ρ) • (1 + w • R.limitOpR J hJ))) ∧
      ∀ w : ℝ, w ≠ 0 → ∀ lam : ℂ,
        (Ctriv (lam • (1 + (w : ℂ) • P.limitOp J hJ)) ↔ lam.im ≠ 0 ∧ 1 ≤ ‖lam‖) :=
  ⟨P.thmC_a J hJ h6, fun R => ⟨R.thmC_b J hJ h6, fun w hw lam => R.thmC_b_iff J hJ h6 w hw lam⟩⟩

end Tower

end ConvexISP
