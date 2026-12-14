import Subset.GridLow

/-!
# Row grids: the comparison operator as a sum of shifts

§2 "Row grids" of `overleaf/subset.tex`, part 3: the description of the comparison operator $`D` of
§2.c, in the form used in part (a) of Propositions 3.1 and 4.1.

* `Grid.D_comp_J`, `Grid.adjoint_D_comp_J`: $`D J_r = J_r t` and $`D^* J_r = J_r t^*` on each copy
  head (so $`J_r K` reduces $`D`, and $`D` acts there as $`J_r t J_r^*`);
* `Grid.isTruncShifts_D`: on the orthogonal complement `G.copySpaceᗮ` of the copy heads, $`D` is an
  orthogonal sum of truncated shifts (in the sense of {name}`Subset.IsTruncShifts`): one of weight
  $`1` and length $`n_r` on each recursion head (index `Sum.inl r`; length $`0` if row $`r` has a
  copy head), and one of weight $`\rho` and length $`c - n_r` on each gap (index `Sum.inr r`), with
  respect to the coordinates $`\varphi_{r,i}`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace Subset

open Hyp (tab tab_apply tab_single eq_tab ext_single)

section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

local notation "d" => Module.finrank ℂ K

namespace Grid

variable {t : K →L[ℂ] K} {e : K} (G : Grid t e)

/-- §2.c: $`D J_r = J_r t` on a copy head. -/
theorem D_comp_J (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) : G.D ∘L G.J r = G.J r ∘L t :=
  ContinuousLinearMap.ext fun v => G.D_J hG hr v

/-- §2.c: $`D^* J_r = J_r t^*` on a copy head. -/
theorem adjoint_D_comp_J [CompleteSpace K] (hG : G.Valid) {r : ℕ} (hr : r ∈ G.copies) :
    ContinuousLinearMap.adjoint G.D ∘L G.J r = G.J r ∘L ContinuousLinearMap.adjoint t := by
  have h := G.adjoint_aeval_D_comp_J hG hr X
  rwa [aeval_X, aeval_X] at h

/-- The span of the copy heads: the sum of the subspaces $`J_r K` over the rows $`r` with a copy
head. -/
def copySpace : Submodule ℂ G.E := ⨆ r ∈ G.copies, LinearMap.range (G.J r : K →ₗ[ℂ] G.E)

/-- The lengths of the truncated shifts of $`D` off the copy heads: $`n_r` for the recursion head of
row $`r` ($`0` if the head of row $`r` is a copy head), and $`c - n_r` for the gap of row $`r`. -/
def shiftLen : Fin G.rstar ⊕ Fin G.rstar → ℕ
  | .inl r =>
      match G.head r with
      | .copy _ => 0
      | .recur n _ _ => n
  | .inr r => G.c - G.n r

/-- The weights of the truncated shifts of $`D`: $`1` on the recursion heads, $`\rho` on the
gaps. -/
def shiftW : Fin G.rstar ⊕ Fin G.rstar → ℝ
  | .inl _ => 1
  | .inr _ => G.ρ

/-- The orthonormal basis of the complement of the copy heads: the coordinates of the recursion
heads and of the gaps. -/
def shiftVec : (Σ x : Fin G.rstar ⊕ Fin G.rstar, Fin (G.shiftLen x)) → G.E
  | ⟨.inl r, j⟩ => G.φ r j
  | ⟨.inr r, j⟩ => G.φ r (G.n r + j)

/-- The position $`(r, i)` of the coordinate `shiftVec z`. -/
def shiftPos : (Σ x : Fin G.rstar ⊕ Fin G.rstar, Fin (G.shiftLen x)) → ℕ × ℕ
  | ⟨.inl r, j⟩ => (r, j)
  | ⟨.inr r, j⟩ => (r, G.n r + j)

theorem shiftLen_inl_copy {r : Fin G.rstar} {s : ℝ} (hk : G.head r = .copy s) :
    G.shiftLen (.inl r) = 0 := by
  simp only [shiftLen, hk]

theorem shiftLen_inl_recur {r : Fin G.rstar} {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) : G.shiftLen (.inl r) = n := by
  simp only [shiftLen, hk]

theorem shiftLen_inl_le (r : Fin G.rstar) : G.shiftLen (.inl r) ≤ G.n r := by
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.shiftLen_inl_copy hk]
    exact Nat.zero_le _
  · rw [G.shiftLen_inl_recur hk, G.n_recur hk]

theorem not_copy_of_lt_shiftLen {r : Fin G.rstar} {j : ℕ} (hj : j < G.shiftLen (.inl r)) :
    (r : ℕ) ∉ G.copies := by
  intro h
  obtain ⟨-, s, hk⟩ := G.mem_copies.1 h
  rw [G.shiftLen_inl_copy hk] at hj
  omega

theorem shiftVec_eq (z : Σ x : Fin G.rstar ⊕ Fin G.rstar, Fin (G.shiftLen x)) :
    G.shiftVec z = G.φ (G.shiftPos z).1 (G.shiftPos z).2 := by
  rcases z with ⟨r | r, j⟩ <;> rfl

theorem shiftPos_lt (hG : G.Valid) (z : Σ x : Fin G.rstar ⊕ Fin G.rstar, Fin (G.shiftLen x)) :
    (G.shiftPos z).1 < G.rstar ∧ (G.shiftPos z).2 < G.c := by
  have hc := hG.c_ge
  rcases z with ⟨r | r, j⟩
  · have h1 := G.shiftLen_inl_le r
    have h2 := hG.n_le r
    have h3 := j.2
    exact ⟨r.2, by show (j : ℕ) < G.c; omega⟩
  · have h3 : (j : ℕ) < G.c - G.n r := j.2
    exact ⟨r.2, by show G.n r + (j : ℕ) < G.c; omega⟩

theorem shiftPos_injective : Function.Injective G.shiftPos := by
  rintro ⟨r | r, j⟩ ⟨r' | r', j'⟩ h
  · have h1 : (r : ℕ) = r' := congrArg Prod.fst h
    have h2 : (j : ℕ) = j' := congrArg Prod.snd h
    obtain rfl : r = r' := Fin.ext h1
    obtain rfl : j = j' := Fin.ext h2
    rfl
  · have h1 : (r : ℕ) = r' := congrArg Prod.fst h
    have h2 : (j : ℕ) = G.n r' + j' := congrArg Prod.snd h
    obtain rfl : r = r' := Fin.ext h1
    have h3 := G.shiftLen_inl_le r
    have h4 := j.2
    omega
  · have h1 : (r : ℕ) = r' := congrArg Prod.fst h
    have h2 : G.n r + (j : ℕ) = j' := congrArg Prod.snd h
    obtain rfl : r = r' := Fin.ext h1
    have h3 := G.shiftLen_inl_le r
    have h4 := j'.2
    omega
  · have h1 : (r : ℕ) = r' := congrArg Prod.fst h
    have h2 : G.n r + (j : ℕ) = G.n r' + j' := congrArg Prod.snd h
    obtain rfl : r = r' := Fin.ext h1
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl

theorem orthonormal_shiftVec (hG : G.Valid) : Orthonormal ℂ G.shiftVec := by
  rw [orthonormal_iff_ite]
  intro z z'
  rw [G.shiftVec_eq, G.shiftVec_eq, G.inner_φ_φ]
  obtain ⟨h1, h2⟩ := G.shiftPos_lt hG z
  by_cases h : z = z'
  · subst h
    rw [ite_eq_left ⟨rfl, rfl, h1, h2⟩, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨e1, e2, -, -⟩
    exact h (G.shiftPos_injective (Prod.ext e1 e2))

/-- The orthogonal complement of the copy heads consists of the vectors killed by all $`J_r^*`. -/
theorem mem_copySpace_orthogonal {x : G.E} :
    x ∈ G.copySpaceᗮ ↔ ∀ r ∈ G.copies, G.Ja r x = 0 := by
  constructor
  · intro hx r hr
    rw [Submodule.mem_orthogonal] at hx
    refine ext_inner_left ℂ fun v => ?_
    rw [inner_zero_right, ← G.inner_J_left]
    exact hx _ (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr ⟨v, rfl⟩))
  · intro hx
    have hle : G.copySpace ≤ (ℂ ∙ x)ᗮ := by
      refine iSup₂_le fun r hr => ?_
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ContinuousLinearMap.coe_coe,
        G.inner_J_left, hx r hr, inner_zero_right]
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hu)

theorem shiftVec_mem (z : Σ x : Fin G.rstar ⊕ Fin G.rstar, Fin (G.shiftLen x)) :
    G.shiftVec z ∈ G.copySpaceᗮ := by
  rw [G.mem_copySpace_orthogonal]
  intro r' hr'
  obtain ⟨-, s, hk⟩ := G.mem_copies.1 hr'
  rcases z with ⟨r | r, j⟩
  · show G.Ja r' (G.φ r j) = 0
    refine G.Ja_φ_eq_zero (Or.inl ?_)
    rintro rfl
    exact G.not_copy_of_lt_shiftLen j.2 hr'
  · show G.Ja r' (G.φ r (G.n r + j)) = 0
    by_cases h : r' = r
    · subst h
      exact G.Ja_φ_eq_zero (Or.inr (by rw [G.n_copy hk]; omega))
    · exact G.Ja_φ_eq_zero (Or.inl h)

theorem smul_φ_mem_span_shiftVec {x : G.E} (hx : ∀ r ∈ G.copies, G.Ja r x = 0)
    (p : Fin G.rstar × Fin G.c) :
    x p • G.φ p.1 p.2 ∈ Submodule.span ℂ (Set.range G.shiftVec) := by
  obtain ⟨r, i⟩ := p
  by_cases hi : G.n r ≤ (i : ℕ)
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨.inr r, ⟨i - G.n r, ?_⟩⟩, ?_⟩)
    · show (i : ℕ) - G.n r < G.c - G.n r
      have := i.2
      omega
    · show G.φ r (G.n r + ((i : ℕ) - G.n r)) = G.φ r i
      rw [Nat.add_sub_cancel' hi]
  · rcases hk : G.head r with s | ⟨n, a, Γ⟩
    · rw [G.n_copy hk] at hi
      rw [G.coord_eq_zero_of_Ja hx hk (not_le.1 hi), zero_smul]
      exact Submodule.zero_mem _
    · rw [G.n_recur hk] at hi
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨.inl r, ⟨i, ?_⟩⟩, rfl⟩)
      rw [G.shiftLen_inl_recur hk]
      exact not_le.1 hi

theorem span_shiftVec : Submodule.span ℂ (Set.range G.shiftVec) = G.copySpaceᗮ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact G.shiftVec_mem z
  · intro x hx
    rw [G.mem_copySpace_orthogonal] at hx
    have h := G.sum_smul_φ x
    rw [← h]
    exact Submodule.sum_mem _ fun p _ => G.smul_φ_mem_span_shiftVec hx p

theorem D_φ {r i : ℕ} (hr : r < G.rstar) (hi : i < G.c) :
    G.D (G.φ r i) = G.tabD (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [D, G.φ_of_lt hr hi, tab_single]

/-- In a gap, $`D \varphi_{r,i} = \rho \varphi_{r,i+1}` (and $`0` at the end of the row). -/
theorem D_φ_gap {r i : ℕ} (hr : r < G.rstar) (hi : G.n r ≤ i) (hi' : i < G.c) :
    G.D (G.φ r i) = G.gapD r i := by
  rw [G.D_φ hr hi']
  rcases hk : G.head r with s | ⟨n, a, Γ⟩
  · rw [G.n_copy hk] at hi
    rw [G.tabD_copy (r := ⟨r, hr⟩) hk, dite_eq_right (not_lt.2 hi)]
  · rw [G.n_recur hk] at hi
    rw [G.tabD_recur (r := ⟨r, hr⟩) hk, G.tabDf_recur (r := ⟨r, hr⟩) hk,
      ite_eq_right (show ¬(i + 1 < n) by omega), ite_eq_right (show ¬(i + 1 = n) by omega)]

/-- On a recursion head, $`D \varphi_{r,i} = \varphi_{r,i+1}` (and $`0` at the end of the head). -/
theorem D_φ_recur (hG : G.Valid) {r : ℕ} (hr : r < G.rstar) {n : ℕ} {a : ℂ[X]} {Γ : ℝ}
    (hk : G.head r = .recur n a Γ) {i : ℕ} (hi : i < n) :
    G.D (G.φ r i) = if i + 1 < n then G.φ r (i + 1) else 0 := by
  have hn := (hG.recur_ok _ _ _ _ hk).2.1
  have hc := hG.c_ge
  rw [G.D_φ hr (by omega), G.tabD_recur (r := ⟨r, hr⟩) hk, G.tabDf_recur (r := ⟨r, hr⟩) hk]
  by_cases h : i + 1 < n
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (show i + 1 = n by omega)]

/-- *§2.c, the description of $`D`* off the copy heads: on the orthogonal complement of the span of
the copy heads, $`D` is an orthogonal sum of truncated shifts, of weight $`1` and length $`n_r` on
each recursion head and of weight $`\rho` and length $`c - n_r` on each gap, with respect to the
coordinates $`\varphi_{r,i}`. -/
theorem isTruncShifts_D (hG : G.Valid) : IsTruncShifts G.D G.copySpace G.shiftLen G.shiftW := by
  refine ⟨G.shiftVec, G.orthonormal_shiftVec hG, G.span_shiftVec, ?_⟩
  have hc := hG.c_ge
  rintro (r | r) j
  · rcases hk : G.head r with s | ⟨n, a, Γ⟩
    · have h := j.2
      have hlen := G.shiftLen_inl_copy hk
      omega
    · have hlen := G.shiftLen_inl_recur hk
      have hj : (j : ℕ) < n := by
        have h := j.2
        omega
      have e1 : G.D (G.shiftVec ⟨.inl r, j⟩) = if (j : ℕ) + 1 < n then G.φ r (j + 1) else 0 :=
        G.D_φ_recur hG r.2 hk hj
      rw [e1]
      by_cases h : (j : ℕ) + 1 < G.shiftLen (.inl r)
      · rw [dite_eq_left h, ite_eq_left (by omega)]
        show G.φ r (j + 1) = ((1 : ℝ) : ℂ) • G.φ r (j + 1)
        rw [Complex.ofReal_one, one_smul]
      · rw [dite_eq_right h, ite_eq_right (by omega)]
  · have hj : (j : ℕ) < G.c - G.n r := j.2
    have e1 : G.D (G.shiftVec ⟨.inr r, j⟩) = G.gapD r (G.n r + j) :=
      G.D_φ_gap r.2 (Nat.le_add_right _ _) (by omega)
    rw [e1, gapD]
    by_cases h : (j : ℕ) + 1 < G.shiftLen (.inr r)
    · have h' : (j : ℕ) + 1 < G.c - G.n r := h
      rw [dite_eq_left h, ite_eq_left (by omega)]
      rfl
    · have h' : ¬((j : ℕ) + 1 < G.c - G.n r) := h
      rw [dite_eq_right h, ite_eq_right (by omega)]

end Grid

end

end Subset
