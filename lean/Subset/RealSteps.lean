/-
§9 of `subset.tex` (`sec:real`): the steps of the construction preserve realness.

* `Construction.Level.IsReal` : the block of a level is real for `stdConj` (the conjugation fixing
  `stdOrthonormalBasis`): `t` commutes with it and it fixes `e`;
* `Construction.exists_nextRR` : the next step of the recursion of `Subset/ReturnsTower.lean`
  (`exists_nextR`), from a real level, with a real next level and a real `V`.
-/

import Subset.RealStepsConv

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Subset

namespace Construction

variable {τ : ℕ → ℝ} {tgt : ℕ → ℕ → ℂ[X]} {ϑ : ℕ → ℕ → ℝ}

/-- The block of a level is real for `stdConj`. -/
def Level.IsReal {n : ℕ} (a : Level n) : Prop :=
  (∀ v, a.t (stdConj a.K v) = stdConj a.K (a.t v)) ∧ stdConj a.K a.e = a.e

/-- The next step of the recursion (`exists_nextR`), from a real level: the next level is real and
`V` commutes with the conjugations. -/
theorem exists_nextRR (H : Hyps τ tgt ϑ) (hr : ∀ n d, IsRet n → tgt n d = 1)
    (hreal : ∀ n d k, conj ((tgt n d).coeff k) = (tgt n d).coeff k) (F : Free) {n : ℕ}
    (a : XLevel n) (ha : a.lev.IsReal) :
    Nonempty (Σ b : XLevel (n + 1), {X : XLink τ tgt ϑ F n a b //
      (IsRet n → RetStep n (τ n) a.lev.t a.lev.e b.lev.t X.L.V X.L.c) ∧ b.lev.IsReal ∧
        ∀ v, X.L.V (stdConj a.lev.K v) = stdConj b.lev.K (X.L.V v)}) := by
  by_cases hn : IsRet n
  · have h := H.ϑ_gt n _ hn.conv a.lev.block.finrank_pos
    rw [hr n _ hn, dnorm_one, max_self] at h
    obtain ⟨⟨b, X, h1, h2, h3⟩⟩ :=
      exists_next_retR F a hn (H.τ_pos n) (H.τ_le n) (hr n _ hn) h ha.1 ha.2
    exact ⟨⟨b, X, h1, h2, h3⟩⟩
  · by_cases hn3 : n % 3 = 2
    · obtain ⟨⟨b, X, h1, h2, h3⟩⟩ := exists_next_convR F a hn3 hn (H.τ_pos n) (H.τ_le n)
        (H.ϑ_gt n _ hn3 a.lev.block.finrank_pos) (hreal n _) ha.1 ha.2
      exact ⟨⟨b, X, h1, h2, h3⟩⟩
    · obtain ⟨⟨b, X, h1, h2, h3⟩⟩ := exists_next_sepR F a hn3 (H.τ_pos n) (H.τ_le n) ha.1 ha.2
      exact ⟨⟨b, X, h1, h2, h3⟩⟩

end Construction

end Subset
