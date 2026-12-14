import Convex.TheoremC
import Convex.RealForms

/-!
# Weakly closed invariant sets for towers

`convex-ISP-05.tex`, §6.a, the paragraph after Proposition 6.4: for real towers (Definition 5.1)
and real $`w`, the operators $`\lambda(I + wT)` of Theorem C(a), $`\lambda \notin \mathbb R`,
$`|\lambda| \ge 1`, satisfy $`(R_1)` but not $`(R_3)`, and they have a non-trivial weakly closed
invariant set.

This file also identifies the predicate {name (full := ConvexISP.IsRealStr)}`IsRealStr` of
`Convex/RealForms.lean` with {name (full := ConvexISP.IsRealForm)}`IsRealForm` of
`Convex/TowerReal.lean`. The result depends on
{name (full := ConvexISP.Tower.RealStr.isRealForm_HR)}`Tower.RealStr.isRealForm_HR`
($`H = H_{\mathbb R} \oplus iH_{\mathbb R}` for the limit space of a real tower), which belongs to
§5.
-/

open Set Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConvexISP

/-- {name (full := ConvexISP.IsRealForm)}`IsRealForm` (§5) and
{name (full := ConvexISP.IsRealStr)}`IsRealStr` (§6) are the same predicate. -/
theorem isRealStr_iff_isRealForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ER : Submodule ℝ E) : IsRealStr ER ↔ IsRealForm ER :=
  ⟨fun h => ⟨h.inner_im, h.exists_decomp⟩, fun h => ⟨h.inner_im, h.exists_decomp⟩⟩

open IspMinimal

namespace Tower

variable {P : Tower} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : P.RealStr) (J : ∀ n, P.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed P.ι J)

/-- For a real tower with (T6), real $`w \ne 0` and $`\lambda \notin \mathbb{R}`,
$`|\lambda| \ge 1`, the operator $`\lambda(I + wT)` satisfies $`(R_1)` but not $`(R_3)`, and
$`E = \{cu : c \in \mathbb{C}, u \in H_\mathbb{R}\}` is a non-trivial weakly closed invariant set
for it. -/
theorem RealStr.weak (h6 : P.T6) (w : ℝ) (hw : w ≠ 0) (lam : ℂ) (hlam : lam.im ≠ 0)
    (hlam1 : 1 ≤ ‖lam‖) :
    HasR (lam • (1 + (w : ℂ) • P.limitOp J hJ)) 1 ∧
      ¬HasR (lam • (1 + (w : ℂ) • P.limitOp J hJ)) 3 ∧
      IsNontrivialWeaklyClosedInvariant (⇑(lam • (1 + (w : ℂ) • P.limitOp J hJ)))
        (realCone (R.HR J)) := by
  have hreal : IsRealStr (R.HR J) := (isRealStr_iff_isRealForm _).2 (R.isRealForm_HR J hJ)
  have hdim := P.two_le_rank J hJ
  have hdimR := hreal.two_le_rank hdim
  have hB : ∀ x ∈ R.HR J, (1 + (w : ℂ) • P.limitOp J hJ) x ∈ R.HR J := by
    intro x hx
    have e : (1 + (w : ℂ) • P.limitOp J hJ) x = x + w • P.limitOp J hJ x := rfl
    rw [e]
    exact (R.HR J).add_mem hx ((R.HR J).smul_mem _ (R.limitOp_mem J hJ x hx))
  have : Nontrivial H := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have : Module.rank ℂ H = 0 := rank_zero_iff.2 hn
    rw [this] at hdim
    norm_num at hdim
  refine ⟨(lemma_R_a _).2 ((P.thmC_a J hJ h6).2.2 lam hlam hlam1 (w : ℂ) (by exact_mod_cast hw)).1,
    not_hasR_three hreal hdimR _ hB lam,
    realCone_nontrivialWeaklyClosedInvariant hreal hdimR _ hB lam⟩

end Tower

end ConvexISP
