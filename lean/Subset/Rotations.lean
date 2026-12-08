/-
Rotations (`subset.tex`, §6.d, Proposition 6.5 `prop:rotation`): if every non-zero vector is hypercyclic
for `T`, then every non-zero vector is hypercyclic for `λT`, `|λ| = 1`.

The proof follows the paper. The last step (a loop of degree `m ≠ 0` in the circle is not homotopic to a
constant loop) is carried out with a continuous logarithm on `ℝ × ℝ` (lifting through the covering map
`exp`); the closed proper subgroup `G` of the circle is handled through the closed subgroup
`{t : e^{it} ∈ G}` of `ℝ`, which is cyclic.
-/

import Mathlib

open Filter Topology

noncomputable section

namespace Subset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Rotation

/-- The closure of the orbit of `u` under `S` (the set `F_u` of the proof). -/
def orb (S : X →L[ℂ] X) (u : X) : Set X := closure (Set.range fun n : ℕ => (S ^ n) u)

theorem isClosed_orb {S : X →L[ℂ] X} {u : X} : IsClosed (orb S u) := isClosed_closure

theorem self_mem (S : X →L[ℂ] X) (u : X) : u ∈ orb S u := subset_closure ⟨0, by simp⟩

theorem map_mem {S : X →L[ℂ] X} {u v : X} (hv : v ∈ orb S u) : S v ∈ orb S u := by
  refine map_mem_closure S.continuous hv ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n + 1, ?_⟩
  show (S ^ (n + 1)) u = S ((S ^ n) u)
  rw [pow_succ']; rfl

theorem orb_subset {S : X →L[ℂ] X} {u : X} {C : Set X} (hC : IsClosed C) (hu : u ∈ C)
    (hS : ∀ v ∈ C, S v ∈ C) : orb S u ⊆ C := by
  have key : ∀ n : ℕ, (S ^ n) u ∈ C := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      have : (S ^ (n + 1)) u = S ((S ^ n) u) := by rw [pow_succ']; rfl
      rw [this]; exact hS _ ih
  refine closure_minimal ?_ hC
  rintro _ ⟨n, rfl⟩
  exact key n

theorem smul_mem {S : X →L[ℂ] X} {u v : X} (a : ℂ) (hv : v ∈ orb S u) :
    a • v ∈ orb S (a • u) := by
  refine map_mem_closure (continuous_const_smul a) hv ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp⟩

/-- `𝕋 F_u = X`. -/
theorem exists_rot (T : X →L[ℂ] X)
    (hT : ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) (lam : ℂ) (hlam : ‖lam‖ = 1)
    (u : X) (hu : u ≠ 0) (v : X) : ∃ α : ℂ, ‖α‖ = 1 ∧ α⁻¹ • v ∈ orb (lam • T) u := by
  set C : Set X := {v | ∃ α : ℂ, ‖α‖ = 1 ∧ α⁻¹ • v ∈ orb (lam • T) u} with hC
  have hclosed : IsClosed C := by
    refine IsSeqClosed.isClosed fun w v hw hv => ?_
    choose α hα1 hα using hw
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (x := α) (fun n => by simp [hα1 n])
    have ha1 : ‖a‖ = 1 := by simpa using ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
    exact ⟨a, ha1, isClosed_orb.mem_of_tendsto
      ((hlim.inv₀ ha0).smul (hv.comp hφ.tendsto_atTop)) (Eventually.of_forall fun n => hα (φ n))⟩
  have hx : u ∈ C := ⟨1, by simp, by simpa using self_mem _ u⟩
  have hinv : ∀ v ∈ C, T v ∈ C := by
    rintro v ⟨α, hα1, hα⟩
    refine ⟨α * lam⁻¹, by simp [hα1, hlam], ?_⟩
    have e : (α * lam⁻¹)⁻¹ • T v = (lam • T) (α⁻¹ • v) := by
      rw [mul_inv, inv_inv, ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_comm]
    rw [e]; exact map_mem hα
  exact orb_subset (S := T) hclosed hx hinv ((hT u hu) v)

theorem exists_pow_near (α : ℂ) (hα : ‖α‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ‖α ^ (n + 1) - 1‖ < ε := by
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (x := fun n : ℕ => α ^ n) (fun n => by simp [hα])
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc ε hε
  have h := hN (N + 1) (Nat.le_succ N) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨d, ?_⟩
  simp only [Function.comp_apply, dist_eq_norm] at h
  rw [hd, show φ N + d + 1 = φ N + (d + 1) by ring, pow_add, ← mul_sub_one, norm_mul, norm_pow, hα,
    one_pow, one_mul] at h
  exact h

/-- A closed subsemigroup of the circle is a group. -/
theorem inv_smul_mem {F : Set X} (hF : IsClosed F) (α : ℂ) (hα : ‖α‖ = 1)
    (h : ∀ y ∈ F, α • y ∈ F) : ∀ y ∈ F, α⁻¹ • y ∈ F := by
  intro y hy
  have hpow : ∀ n : ℕ, α ^ n • y ∈ F := by
    intro n
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [pow_succ', mul_smul]; exact h _ ih
  rw [← hF.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_near α hα (ε / (‖y‖ + 1)) (by positivity)
  refine ⟨α ^ n • y, hpow n, ?_⟩
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have e : α⁻¹ • y - α ^ n • y = (α⁻¹ * (1 - α ^ (n + 1))) • y := by
    rw [mul_sub, mul_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ hα0, one_mul, sub_smul]
  rw [dist_eq_norm, e, norm_smul, norm_mul, norm_inv, hα, inv_one, one_mul, norm_sub_rev]
  calc ‖α ^ (n + 1) - 1‖ * ‖y‖ ≤ ε / (‖y‖ + 1) * ‖y‖ := by gcongr
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg y]

/-- `F_y = F_u` for `0 ≠ y ∈ F_u`. -/
theorem orb_eq (T : X →L[ℂ] X)
    (hT : ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) (lam : ℂ) (hlam : ‖lam‖ = 1)
    {u y : X} (hy0 : y ≠ 0) (hy : y ∈ orb (lam • T) u) :
    orb (lam • T) y = orb (lam • T) u := by
  have h1 : orb (lam • T) y ⊆ orb (lam • T) u := orb_subset isClosed_orb hy (fun v hv => map_mem hv)
  obtain ⟨β, hβ1, hβ⟩ := exists_rot T hT lam hlam y hy0 u
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ1
  have h2 : ∀ w ∈ orb (lam • T) u, β⁻¹ • w ∈ orb (lam • T) y := fun w hw =>
    orb_subset isClosed_orb hβ (fun v hv => map_mem hv) (smul_mem β⁻¹ hw)
  have h3 : ∀ w ∈ orb (lam • T) u, β • w ∈ orb (lam • T) u := by
    have := inv_smul_mem (isClosed_orb (S := lam • T) (u := u)) β⁻¹ (by simp [hβ1])
      (fun w hw => h1 (h2 w hw))
    simpa using this
  refine Set.Subset.antisymm h1 fun w hw => ?_
  have := h2 _ (h3 w hw)
  rwa [smul_smul, inv_mul_cancel₀ hβ0, one_smul] at this

/-- If `u ≠ 0` lies in `α F_x` and in `α' F_x`, then `α'⁻¹ α F_x ⊆ F_x`. -/
theorem rel_mem (T : X →L[ℂ] X)
    (hT : ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) (lam : ℂ) (hlam : ‖lam‖ = 1)
    {x u : X} (hu : u ≠ 0) {α α' : ℂ} (hα : ‖α‖ = 1) (hα' : ‖α'‖ = 1)
    (h : α⁻¹ • u ∈ orb (lam • T) x) (h' : α'⁻¹ • u ∈ orb (lam • T) x) :
    ∀ y ∈ orb (lam • T) x, (α'⁻¹ * α) • y ∈ orb (lam • T) x := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have hα'0 : α' ≠ 0 := by rintro rfl; simp at hα'
  have e1 := orb_eq T hT lam hlam (smul_ne_zero (inv_ne_zero hα0) hu) h
  have e2 := orb_eq T hT lam hlam (smul_ne_zero (inv_ne_zero hα'0) hu) h'
  intro y hy
  rw [← e1] at hy
  have := smul_mem (α'⁻¹ * α) hy
  rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hα0, mul_one, e2] at this

/-- A continuous function on a connected space with values in `2πiℤ` is constant. -/
theorem const_of_exp_eq_one {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] (φ : A → ℂ)
    (hφ : Continuous φ) (h : ∀ a, Complex.exp (φ a) = 1) (a b : A) : φ a = φ b := by
  have im_eq : ∀ c : A, ∃ n : ℤ, φ c = n * (2 * Real.pi * Complex.I) ∧
      (φ c).im = n * (2 * Real.pi) ∧ (φ c).re = 0 := by
    intro c
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h c)
    exact ⟨n, hn, by rw [hn]; simp, by rw [hn]; simp⟩
  have key : ∀ a b : A, ¬ (φ a).im < (φ b).im := by
    intro a b hab
    obtain ⟨na, -, ima, -⟩ := im_eq a
    obtain ⟨nb, -, imb, -⟩ := im_eq b
    have hpre : IsPreconnected (Set.range fun c => (φ c).im) :=
      isPreconnected_range (Complex.continuous_im.comp hφ)
    have hπ := Real.pi_pos
    have hlt : na < nb := by
      rw [ima, imb] at hab
      by_contra hc
      push Not at hc
      have : (nb : ℝ) ≤ na := by exact_mod_cast hc
      nlinarith
    have hmem : ((na : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Set.Icc (φ a).im (φ b).im := by
      rw [ima, imb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hlt
      constructor <;> nlinarith
    obtain ⟨c, hc⟩ := hpre.Icc_subset ⟨a, rfl⟩ ⟨b, rfl⟩ hmem
    obtain ⟨nc, -, imc, -⟩ := im_eq c
    simp only at hc
    rw [imc] at hc
    have h2 : (nc : ℝ) = na + 1 / 2 := by
      have h3 : ((nc : ℝ) - (na + 1 / 2)) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    have h5 : 2 * nc = 2 * na + 1 := by
      have : (2 * (nc : ℝ)) = 2 * na + 1 := by linarith
      exact_mod_cast this
    omega
  obtain ⟨na, -, -, rea⟩ := im_eq a
  obtain ⟨nb, -, -, reb⟩ := im_eq b
  exact Complex.ext (by rw [rea, reb]) (le_antisymm (not_lt.1 (key b a)) (not_lt.1 (key a b)))

/-- A closed proper subgroup `G` of the circle consists of roots of unity of a fixed order. -/
theorem exists_zpow (G : Set ℂ) (hclosed : IsClosed G) (hone : (1 : ℂ) ∈ G)
    (hmul : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) (hinv : ∀ a ∈ G, a⁻¹ ∈ G)
    (hne : ∃ t : ℝ, Complex.exp (t * Complex.I) ∉ G) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ G →
      Complex.exp (t * Complex.I) ^ k = 1 := by
  let Γ : AddSubgroup ℝ :=
    { carrier := {t | Complex.exp (t * Complex.I) ∈ G}
      zero_mem' := by simpa using hone
      add_mem' := fun {a b} ha hb => by
        show Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) ∈ G
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]; exact hmul _ ha _ hb
      neg_mem' := fun {a} ha => by
        show Complex.exp (((-a : ℝ) : ℂ) * Complex.I) ∈ G
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]; exact hinv _ ha }
  have hΓc : IsClosed (Γ : Set ℝ) :=
    hclosed.preimage (f := fun t : ℝ => Complex.exp (t * Complex.I)) (by fun_prop)
  rcases AddSubgroup.dense_or_isCyclic Γ with hd | hcyc
  · exfalso
    obtain ⟨t, ht⟩ := hne
    have : t ∈ closure (Γ : Set ℝ) := hd t
    rw [hΓc.closure_eq] at this
    exact ht this
  · obtain ⟨⟨a, haΓ⟩, hsurj⟩ := hcyc.exists_zsmul_surjective
    have h2π : 2 * Real.pi ∈ Γ := by
      show Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ∈ G
      push_cast
      rw [Complex.exp_two_pi_mul_I]; exact hone
    obtain ⟨k, hk⟩ := hsurj ⟨_, h2π⟩
    have hk' : (k : ℝ) * a = 2 * Real.pi := by simpa using congrArg Subtype.val hk
    refine ⟨k, ?_, fun t ht => ?_⟩
    · rintro rfl
      have := Real.pi_pos
      simp at hk'
    · obtain ⟨n, hn⟩ := hsurj ⟨t, ht⟩
      have hn' : (n : ℝ) * a = t := by simpa using congrArg Subtype.val hn
      rw [← Complex.exp_intCast_mul, Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      have e : (k : ℝ) * t = n * (2 * Real.pi) := by rw [← hk', ← hn']; ring
      have e' : (k : ℂ) * t = n * (2 * Real.pi) := by exact_mod_cast e
      linear_combination Complex.I * e'

end Rotation

open Rotation in
/-- **Proposition 6.5** (`prop:rotation`). Let `X` be a complex Banach space of dimension at least two
(there are two linearly independent vectors), and let `T` be a bounded operator on `X` such that every
non-zero vector is hypercyclic for `T`. Then every non-zero vector is hypercyclic for `λT`, for every
`λ` of modulus one. (Completeness of `X` is not used.) -/
theorem rotation (hdim : ∃ x y : X, LinearIndependent ℂ ![x, y]) (T : X →L[ℂ] X)
    (hT : ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => (T ^ n) x)) (lam : ℂ) (hlam : ‖lam‖ = 1) :
    ∀ x : X, x ≠ 0 → Dense (Set.range fun n : ℕ => ((lam • T) ^ n) x) := by
  intro x hx
  set F : Set X := orb (lam • T) x with hF
  have hFc : IsClosed F := isClosed_orb
  set Gs : Set ℂ := {α : ℂ | ‖α‖ = 1 ∧ ∀ y ∈ F, α • y ∈ F} with hGs
  by_cases hall : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ Gs
  · intro w
    obtain ⟨α, hα1, hα⟩ := exists_rot T hT lam hlam x hx w
    have hα0 : α ≠ 0 := by rintro rfl; simp at hα1
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff α).1 hα1
    have := (hall θ).2 _ hα
    rwa [smul_smul, mul_inv_cancel₀ hα0, one_smul] at this
  exfalso
  push Not at hall
  have hGc : IsClosed Gs := by
    show IsClosed ({α : ℂ | ‖α‖ = 1} ∩ {α : ℂ | ∀ y ∈ F, α • y ∈ F})
    refine (isClosed_eq continuous_norm continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      hFc.preimage (continuous_id.smul continuous_const)
  obtain ⟨k, hk0, hk⟩ := exists_zpow Gs hGc ⟨norm_one, fun y hy => by simpa using hy⟩
    (fun a ha b hb => ⟨by rw [norm_mul, ha.1, hb.1, one_mul],
      fun y hy => by rw [mul_smul]; exact ha.2 _ (hb.2 _ hy)⟩)
    (fun a ha => ⟨by rw [norm_inv, ha.1, inv_one], inv_smul_mem hFc a ha.1 ha.2⟩) hall
  -- a vector `y` which is not a multiple of `x`
  obtain ⟨y, hy⟩ : ∃ y : X, ∀ c : ℂ, y ≠ c • x := by
    obtain ⟨x₀, y₀, h₀⟩ := hdim
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := hcon x₀
    obtain ⟨c', hc'⟩ := hcon y₀
    have h := LinearIndependent.pair_iff.1 h₀ c' (-c) (by rw [hc, hc', smul_smul, smul_smul]; ring_nf; simp)
    have hc0 : c = 0 := by simpa using h.2
    have : x₀ = 0 := by rw [hc, hc0, zero_smul]
    exact h₀.ne_zero 0 (by simpa using this)
  set v : ℝ × ℝ → X := fun p =>
    ((1 - (p.1 : ℂ)) * Complex.exp ((p.2 : ℂ) * Complex.I)) • x + (p.1 : ℂ) • y with hvdef
  have hv : Continuous v := by fun_prop
  have hv0 : ∀ p, v p ≠ 0 := by
    intro p h0
    by_cases hs : (p.1 : ℂ) = 0
    · simp only [hvdef, hs, sub_zero, one_mul, zero_smul, add_zero] at h0
      rcases smul_eq_zero.1 h0 with h | h
      · exact Complex.exp_ne_zero _ h
      · exact hx h
    · have h1 : (p.1 : ℂ) • y =
          -(((1 - (p.1 : ℂ)) * Complex.exp ((p.2 : ℂ) * Complex.I)) • x) :=
        eq_neg_of_add_eq_zero_right h0
      refine hy (-((p.1 : ℂ)⁻¹ * ((1 - (p.1 : ℂ)) * Complex.exp ((p.2 : ℂ) * Complex.I)))) ?_
      calc y = (p.1 : ℂ)⁻¹ • ((p.1 : ℂ) • y) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = _ := by rw [h1, smul_neg, smul_smul, neg_smul]
  have hex : ∀ p, ∃ α : ℂ, ‖α‖ = 1 ∧ α⁻¹ • v p ∈ F := fun p =>
    exists_rot T hT lam hlam x hx (v p)
  choose al hal1 hal using hex
  have hal0 : ∀ p, al p ≠ 0 := fun p h => by simpa [h] using hal1 p
  set g : ℝ × ℝ → ℂ := fun p => al p ^ k with hg
  have WD : ∀ p (α : ℂ), ‖α‖ = 1 → α⁻¹ • v p ∈ F → α ^ k = g p := by
    intro p α hα hm
    have hmem : (al p)⁻¹ * α ∈ Gs :=
      ⟨by rw [norm_mul, norm_inv, hα, hal1 p, inv_one, one_mul],
        rel_mem T hT lam hlam (hv0 p) hα (hal1 p) hm (hal p)⟩
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hmem.1
    have h1 := hk θ (by rw [hθ]; exact hmem)
    rw [hθ, mul_zpow, inv_zpow] at h1
    exact ((inv_mul_eq_one₀ (zpow_ne_zero k (hal0 p))).1 h1).symm
  have hg0 : ∀ p, g p ≠ 0 := fun p => zpow_ne_zero k (hal0 p)
  have hcont : Continuous g := by
    rw [continuous_iff_seqContinuous]
    intro p p₀ hp
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
      (x := fun n => al (p (ns n))) (fun n => by simp [hal1])
    have ha1 : ‖a‖ = 1 := by simpa using ha
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha1
    refine ⟨φ, ?_⟩
    have hmem : a⁻¹ • v p₀ ∈ F := hFc.mem_of_tendsto
      ((hlim.inv₀ ha0).smul ((hv.tendsto p₀).comp ((hp.comp hns).comp hφ.tendsto_atTop)))
      (Eventually.of_forall fun n => hal _)
    rw [← WD p₀ a ha1 hmem]
    exact hlim.zpow₀ k (Or.inl ha0)
  have g0 : ∀ t : ℝ, g (0, t) = Complex.exp (t * Complex.I) ^ k := by
    intro t
    refine (WD (0, t) _ (Complex.norm_exp_ofReal_mul_I t) ?_).symm
    have : v (0, t) = Complex.exp ((t : ℂ) * Complex.I) • x := by simp [hvdef]
    rw [this, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
    exact self_mem _ x
  have g1 : ∀ t : ℝ, g (1, t) = g (1, 0) := by
    intro t
    have : v (1, t) = v (1, 0) := by simp [hvdef]
    exact (WD (1, t) (al (1, 0)) (hal1 _) (by rw [this]; exact hal _)).symm
  have gper : ∀ p : ℝ × ℝ, g (p.1, p.2 + 2 * Real.pi) = g p := by
    intro p
    have : v (p.1, p.2 + 2 * Real.pi) = v p := by
      simp only [hvdef]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (WD _ (al p) (hal1 _) (by rw [this]; exact hal _)).symm
  -- a continuous logarithm of `g`
  obtain ⟨h, ⟨-, hh⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g, hcont⟩ : C(ℝ × ℝ, ℂ)) (a₀ := (0, 0)) (e₀ := Complex.log (g (0, 0)))
    (Complex.exp_log (hg0 _)) (fun p => hg0 p)
  have hexp : ∀ p, Complex.exp (h p) = g p := fun p => congrFun hh p
  have hD := const_of_exp_eq_one (fun p : ℝ × ℝ => h (p.1, p.2 + 2 * Real.pi) - h p)
    ((h.continuous.comp (by fun_prop)).sub h.continuous)
    (fun p => by rw [Complex.exp_sub, hexp, hexp, gper, div_self (hg0 _)]) (0, 0) (1, 0)
  have hE1 := const_of_exp_eq_one (fun t : ℝ => h (1, t) - h (1, 0))
    ((h.continuous.comp (by fun_prop)).sub continuous_const)
    (fun t => by rw [Complex.exp_sub, hexp, hexp, g1, div_self (hg0 _)]) (2 * Real.pi) 0
  have hE0 := const_of_exp_eq_one (fun t : ℝ => h (0, t) - k * (t * Complex.I))
    ((h.continuous.comp (by fun_prop)).sub (by fun_prop))
    (fun t => by
      rw [Complex.exp_sub, hexp, g0, ← Complex.exp_intCast_mul, div_self (Complex.exp_ne_zero _)])
    (2 * Real.pi) 0
  simp only [zero_add, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero] at hD hE1 hE0
  have hfin : (k : ℂ) * ((2 * Real.pi : ℝ) * Complex.I) = 0 := by
    linear_combination hD + hE1 - hE0
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rcases mul_eq_zero.1 hfin with h1 | h1
  · exact hk0 (by exact_mod_cast h1)
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hπ h2
    · exact Complex.I_ne_zero h2

end Subset
