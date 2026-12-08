/-
Theorems 1.1 (`thm:main`) and 1.2 (`thm:structure`) of `subset.tex`, assembled for one operator.

* `MainII T`, `MainI.main_ii`   : Theorem 1.1(ii) and its proof from (i), Prop 5.5 and Prop 6.1;
* `main_i_ii`                   : Theorem 1.1(i),(ii) (standard tower only);
* `exists_main_limit`           : the limit operator of a standard tower with return levels and free
  choices `F`: Theorem 1.1(i)–(iii) and the `F`-extras;
* `main`                        : Theorem 1.1 (i)–(iii), literal;
* `MainIII`, `StructureIV`, `StructureV`, `ExceptionalPairs` : statements for an operator;
* `MainI.pairs_closure`         : Prop 6.6(a) for pairs, the hypothesis of Prop 8.3;
* `exists_main_structure_limit`, `main_structure` : Theorems 1.1 and 1.2 for one operator;
* `main_exceptional_pairs`      : the same operator with Proposition 8.3.
-/

import Subset.OneTower
import Subset.Structure
import Subset.SharpNorms
import Subset.Rotations

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open MeasureTheory
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

section General

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The statement of **Theorem 1.1(ii)** (`thm:main`) for an operator `T`: for every `x ≠ 0`, every `λ`
of modulus one and all integers `k ≥ 1`, `s ≥ 0`, the sets `{(λT^k)^n x}`, `{(λ(T†)^k)^n x}`,
`{T^{kn+s} x}`, `{(T†)^{kn+s} x}` (`n ≥ 0`) are dense. -/
def MainII (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, x ≠ 0 → ∀ lam : ℂ, ‖lam‖ = 1 → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
    Dense (Set.range fun n : ℕ => ((lam • T ^ k) ^ n) x) ∧
    Dense (Set.range fun n : ℕ => ((lam • adjoint T ^ k) ^ n) x) ∧
    Dense (Set.range fun n : ℕ => (T ^ (k * n + s)) x) ∧
    Dense (Set.range fun n : ℕ => (adjoint T ^ (k * n + s)) x)

/-- Proof of Theorem 1.1(ii), first step: by Corollary 6.3(a) the closure of `{T^{kn} x}` contains
`ℂ[T]x`, and the closure of `{(T†)^{kn} x}` contains `{p(T)† x} = ℂ[T†]x`; so every non-zero vector is
hypercyclic for `T^k` and for `(T†)^k`. -/
theorem MainI.dense_pow {T : H →L[ℂ] H} (hi : MainI T)
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x))
    (hcyc' : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval (adjoint T) p x))
    (k : ℕ) (hk : 1 ≤ k) (x : H) (hx : x ≠ 0) :
    Dense (Set.range fun n : ℕ => (T ^ (k * n)) x) ∧
    Dense (Set.range fun n : ℕ => (adjoint T ^ (k * n)) x) := by
  have hmem : ∀ p : ℂ[X], aeval T p ∈ sotsClosure (Set.range fun n : ℕ => T ^ (k * n)) := by
    intro p
    rw [hi.taper_balls_a' k hk]
    exact subset_sotsClosure _ ⟨p, rfl⟩
  constructor
  · rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨_, hz, ⟨p, rfl⟩⟩ := Metric.dense_iff.1 (hcyc x hx) y (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem p {x} (ε / 2) (half_pos hε)
    refine ⟨_, ?_, ⟨n, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have h1 := (hn x (Finset.mem_singleton_self x)).1
    have := norm_sub_le_norm_sub_add_norm_sub ((T ^ (k * n)) x) (aeval T p x) y
    linarith
  · rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨_, hz, ⟨p, rfl⟩⟩ := Metric.dense_iff.1 (hcyc' x hx) y (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem (p.map (starRingEnd ℂ)) {x} (ε / 2) (half_pos hε)
    refine ⟨_, ?_, ⟨n, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have h1 := (hn x (Finset.mem_singleton_self x)).2
    rw [← aeval_adjoint, Polynomial.map_map] at h1
    have hcc : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    rw [hcc, Polynomial.map_id, adjoint_pow'] at h1
    have := norm_sub_le_norm_sub_add_norm_sub ((adjoint T ^ (k * n)) x) (aeval (adjoint T) p x) y
    linarith

theorem injective_pow_of_injective {A : H →L[ℂ] H} (h : Function.Injective A) (s : ℕ) :
    Function.Injective (A ^ s) := by
  induction s with
  | zero => exact fun _ _ h => h
  | succ s ih =>
    rw [pow_succ]
    exact ih.comp h

/-- Proof of **Theorem 1.1(ii)**: from Theorem 1.1(i) (through Corollary 6.3(a)), universal cyclicity
of `T` and `T†` (Proposition 5.5) and the injectivity of `T` and `T†` (so that `(T†)^s` and `T^s` have
dense range; Proposition 6.1), using Proposition 6.5. `H` has dimension at least two. -/
theorem MainI.main_ii {T : H →L[ℂ] H} (hi : MainI T)
    (hdim : ∃ x y : H, LinearIndependent ℂ ![x, y])
    (hcyc : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval T p x))
    (hcyc' : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval (adjoint T) p x))
    (hinj : Function.Injective T) (hinj' : Function.Injective (adjoint T)) : MainII T := by
  intro x hx lam hlam k hk s
  have hd := fun x hx => hi.dense_pow hcyc hcyc' k hk x hx
  have h1 : ∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => ((T ^ k) ^ n) x) := fun x hx => by
    simpa only [← pow_mul] using (hd x hx).1
  have h2 : ∀ x : H, x ≠ 0 → Dense (Set.range fun n : ℕ => ((adjoint T ^ k) ^ n) x) :=
    fun x hx => by simpa only [← pow_mul] using (hd x hx).2
  have r1 : DenseRange (T ^ s) := denseRange_of_adjoint_injective _ (by
    rw [adjoint_pow']; exact injective_pow_of_injective hinj' s)
  have r2 : DenseRange (adjoint T ^ s) := denseRange_of_adjoint_injective _ (by
    rw [adjoint_pow', ContinuousLinearMap.adjoint_adjoint]; exact injective_pow_of_injective hinj s)
  refine ⟨rotation hdim (T ^ k) h1 lam hlam x hx, rotation hdim (adjoint T ^ k) h2 lam hlam x hx,
    ?_, ?_⟩
  · have := r1.comp (show DenseRange (fun n : ℕ => (T ^ (k * n)) x) from (hd x hx).1)
      (T ^ s).continuous
    have e : (fun n : ℕ => (T ^ (k * n + s)) x) = (T ^ s) ∘ fun n : ℕ => (T ^ (k * n)) x := by
      ext n
      rw [add_comm, pow_add]
      rfl
    change DenseRange _
    rw [e]
    exact this
  · have := r2.comp (show DenseRange (fun n : ℕ => (adjoint T ^ (k * n)) x) from (hd x hx).2)
      (adjoint T ^ s).continuous
    have e : (fun n : ℕ => (adjoint T ^ (k * n + s)) x) =
        (adjoint T ^ s) ∘ fun n : ℕ => (adjoint T ^ (k * n)) x := by
      ext n
      rw [add_comm, pow_add]
      rfl
    change DenseRange _
    rw [e]
    exact this

end General

/-- The operator of §6–§8: for `ε ∈ (0, 1]` there are a standard tower, embeddings of its spaces into
`ℓ²(ℕ, ℂ)` and its limit operator `T`. -/
theorem exists_standard_limit (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (𝔗 : Tower) (qt : ℕ → ℂ[X]) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      𝔗.IsStandard ε qt ∧ IsRichSeq qt ∧ IsEmbed 𝔗.V ι ∧ 𝔗.IsLimitOp ι T := by
  obtain ⟨qt, hqt⟩ := exists_richSeq
  obtain ⟨𝔗, h𝔗⟩ := exists_standard_tower ε hε hε1 qt
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, -, -⟩ := 𝔗.limit_a ι hι
  exact ⟨𝔗, qt, ι, T, h𝔗, hqt, hι, hT⟩

/-- `H` has dimension at least two. -/
theorem Tower.exists_linearIndependent {𝔗 : Tower} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) :
    ∃ x y : H, LinearIndependent ℂ ![x, y] := by
  have hx0 : ι 0 (𝔗.e 0) ≠ 0 := by
    intro h
    have := (ι 0).norm_map (𝔗.e 0)
    rw [h, norm_zero, 𝔗.norm_e_zero] at this
    exact zero_ne_one this
  obtain ⟨y, hy0, hy⟩ := Tower.exists_orthogonal ι (ι 0 (𝔗.e 0))
  refine ⟨ι 0 (𝔗.e 0), y, LinearIndependent.pair_iff.2 fun a b hab => ?_⟩
  have h1 : ⟪y, a • ι 0 (𝔗.e 0) + b • y⟫_ℂ = 0 := by rw [hab, inner_zero_right]
  rw [inner_add_right, inner_smul_right, inner_smul_right, hy, mul_zero, zero_add] at h1
  have hb : b = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (inner_self_eq_zero.1 h) hy0
  rw [hb, zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.1 hab).resolve_right hx0, hb⟩

/-- **Theorem 1.1** (`thm:main`), parts (i) and (ii): for every `ε > 0` there is a bounded operator `T`
on `ℓ²(ℕ, ℂ)` with `1 < ‖T‖ < 1 + ε` and the properties (i) and (ii). -/
theorem main_i_ii (ε : ℝ) (hε : 0 < ε) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T := by
  obtain ⟨𝔗, qt, ι, T, hstd, hqt, hι, hT⟩ :=
    exists_standard_limit (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  have hi := hstd.main_i hqt hι hT
  have hdim := Tower.exists_linearIndependent ι
  haveI : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := by
    obtain ⟨x, y, hxy⟩ := hdim
    exact ⟨x, 0, by simpa using hxy.ne_zero 0⟩
  obtain ⟨-, hc, hc', he, he'⟩ := hT.universal_cyclicity hι
  refine ⟨T, hi.one_lt_norm, (hstd.norm_lt hT).trans_le (by linarith [min_le_left ε 1]), hi,
    hi.main_ii hdim hc hc' ?_ ?_⟩
  · exact (injective_iff_map_eq_zero _).2 fun x hx => he 0 x (by rw [hx, zero_smul])
  · exact (injective_iff_map_eq_zero _).2 fun x hx => he' 0 x (by rw [hx, zero_smul])

/-- The operator of §6–§8 with all the choices: for `ε ∈ (0, 1]` and free choices `F` of §5.b there are
a standard tower with return levels and these choices (`exists_standard_returns_tower`), embeddings of its
spaces into `ℓ²(ℕ, ℂ)` and its limit operator `T`, which has `1 < ‖T‖ < 1 + ε` and the properties (i),
(ii), (iii) of Theorem 1.1. -/
theorem exists_main_limit (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (F : Construction.Free) :
    ∃ (𝔗 : Tower) (qt : ℕ → ℂ[X]) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2)
      (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      𝔗.IsStandard ε qt ∧ IsRichSeq qt ∧ IsEmbed 𝔗.V ι ∧ 𝔗.IsLimitOp ι T ∧ Nonempty 𝔗.Returns ∧
      (1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T ∧
        WeaklyMixing T ∧ WeaklyMixing (adjoint T) ∧ ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
        ∃ G : Set (lp (fun _ : ℕ => ℂ) 2), IsGδ G ∧ Dense G ∧
          ∀ x ∈ G, ∀ B : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, B = T ∨ B = adjoint T →
            ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
              Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x)) ∧
      ((∀ n, 𝔗.η (n + 1) ≤ F.ηb n) ∧
      (∀ j n, j ≤ n → 𝔗.η (n + 1) ≤ F.ηZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∃ a : ℕ → ℕ,
        (∀ n, Module.finrank ℂ (LinearMap.range
          ((𝔗.T (n + 1) - 𝔗.D n : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)) :
            𝔗.K (n + 1) →ₗ[ℂ] 𝔗.K (n + 1))) ≤ a (n + 1)) ∧
        (∀ n, n % 3 ≠ 2 → a (n + 1) = 4 * 𝔗.d n - 1) ∧
        (∀ n, traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
          F.ξb n (∑ i ∈ Finset.range (n + 1), a (i + 1)))) ∧
      (∀ j n, j ≤ n → traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤ F.ξZ j n (𝔗.K j) (𝔗.T j)) ∧
      (∀ n, n % 3 = 2 → F.cdiv n ∣ 𝔗.c n ∧ F.cmin n (𝔗.d n) ≤ 𝔗.c n) ∧
      (∀ n, n % 3 ≠ 2 → ∀ k, 1 ≤ k → k < 𝔗.d n → GapShift (𝔗.V n) (𝔗.D n) 1 k)) := by
  obtain ⟨qt, hqt⟩ := exists_richSeq
  obtain ⟨𝔗, hstd, ⟨R⟩, hF⟩ := exists_standard_returns_tower ε hε hε1 qt F
  obtain ⟨ι, hι⟩ := 𝔗.exists_embed
  obtain ⟨T, hT, -, -⟩ := 𝔗.limit_a ι hι
  have hi := hstd.main_i hqt hι hT
  have hdim := Tower.exists_linearIndependent ι
  haveI : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := by
    obtain ⟨x, y, hxy⟩ := hdim
    exact ⟨x, 0, by simpa using hxy.ne_zero 0⟩
  obtain ⟨-, hc, hc', he, he'⟩ := hT.universal_cyclicity hι
  obtain ⟨m1, m2, m3, m4, m5⟩ := hT.main_iii hι R
  refine ⟨𝔗, qt, ι, T, hstd, hqt, hι, hT, ⟨R⟩,
    ⟨hi.one_lt_norm, hstd.norm_lt hT, hi, hi.main_ii hdim hc hc' ?_ ?_, m1, m2, m3, m4, m5⟩, hF⟩
  · exact (injective_iff_map_eq_zero _).2 fun x hx => he 0 x (by rw [hx, zero_smul])
  · exact (injective_iff_map_eq_zero _).2 fun x hx => he' 0 x (by rw [hx, zero_smul])

/-- **Theorem 1.1** (`thm:main`). For every `ε > 0` there is a bounded operator `T` on `ℓ²(ℕ, ℂ)` with
`1 < ‖T‖ < 1 + ε` and:
(i) `MainI T`: for every `A ∈ 𝒜(T)` and `k ≥ 1` there are `n_1 < n_2 < ⋯` with `T^{k n_j} → A`
strongly-* and `‖T^{k n_j}‖ → max{1, ‖A‖}`;
(ii) `MainII T`: for `x ≠ 0`, `|λ| = 1`, `k ≥ 1`, `s ≥ 0` the four sets of (ii) are dense;
(iii) `T` and `T†` are weakly mixing and not topologically mixing, and there is a dense `G_δ` set `G`
such that for `x ∈ G`, `B ∈ {T, T†}` and integers `1 ≤ r_1 < ⋯ < r_p` the sequence
`(B^{r_1 n} x, …, B^{r_p n} x)_{n ≥ 0}` is dense in `(ℓ²)^p`. -/
theorem main (ε : ℝ) (hε : 0 < ε) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T ∧
      (WeaklyMixing T ∧ WeaklyMixing (adjoint T) ∧ ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
        ∃ G : Set (lp (fun _ : ℕ => ℂ) 2), IsGδ G ∧ Dense G ∧
          ∀ x ∈ G, ∀ B : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, B = T ∨ B = adjoint T →
            ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
              Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x)) := by
  obtain ⟨𝔗, qt, ι, T, -, -, -, -, -, ⟨h1, h2, h3, h4, h5⟩, -⟩ :=
    exists_main_limit (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
      { ηb := fun _ => 1, ξb := fun _ _ => 1, ηZ := fun _ _ _ _ _ _ _ => 1
        ξZ := fun _ _ _ _ _ _ _ => 1, cdiv := fun _ => 1, cmin := fun _ _ => 0
        ηb_pos := fun _ => one_pos, ξb_pos := fun _ _ => one_pos
        ηZ_pos := fun _ _ _ _ _ _ _ => one_pos, ξZ_pos := fun _ _ _ _ _ _ _ => one_pos
        cdiv_pos := fun _ => one_pos }
  exact ⟨T, h1, h2.trans_le (by linarith [min_le_left ε 1]), h3, h4, h5⟩

/-! ### Theorem 1.2 for the operator of Theorem 1.1, and Proposition 8.3 -/

section Statements

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The statement of **Theorem 1.1(iii)** (`thm:main`) for an operator `T`. -/
def MainIII (T : H →L[ℂ] H) : Prop :=
  WeaklyMixing T ∧ WeaklyMixing (adjoint T) ∧ ¬ IsTopMixing T ∧ ¬ IsTopMixing (adjoint T) ∧
    ∃ G : Set H, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∀ B : H →L[ℂ] H, B = T ∨ B = adjoint T →
      ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
        Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x)

/-- The statement of **Theorem 1.2(iv)** (`thm:structure`) for an operator `T`: for `B ∈ {T, T†}` and a
subset `Ω` of a closed ball `B̄(v, r)`, `r < ‖v‖`, the upper Banach density of `{n : B^n x ∈ Ω}` is zero
uniformly in `x` (`supVisits B Ω L → 0`), and the only `B`-invariant Borel probability measure is the
point mass at `0`. -/
def StructureIV (T : H →L[ℂ] H) : Prop :=
  ∀ B : H →L[ℂ] H, B = T ∨ B = adjoint T →
    (∀ (v : H) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
      Tendsto (supVisits B Ω) atTop (𝓝 0) ∧ ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
    ∀ (_ : MeasurableSpace H) (_ : BorelSpace H) (μ : Measure H), IsProbabilityMeasure μ →
      (Measure.map B μ = μ ↔ μ = Measure.dirac 0)

/-- The statement of **Theorem 1.2(v)** (`thm:structure`) for an operator `T`. -/
def StructureV (T : H →L[ℂ] H) : Prop :=
  ∃ (𝒟 : Submodule ℂ H) (E F : Set ℕ), Dense (𝒟 : Set H) ∧ Disjoint E F ∧
    upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
      Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
      Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
      Tendsto (fun j => ‖(T ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
      Tendsto (fun j => ‖(adjoint T ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0)

/-- The statement of **Proposition 8.3** (`prop:exceptional-pairs`) for an operator `T`: for
`A ∈ {T, T†}` and non-zero `x, y`, the orbit of `(x, y)` under `A ⊕ A` is not dense if and only if
`y = X x` for an operator `X` as in `IsIntertwined`; and the pairs without a dense orbit form a meagre
set. -/
def ExceptionalPairs (T : H →L[ℂ] H) : Prop :=
  ∀ A : H →L[ℂ] H, A = T ∨ A = adjoint T →
    (∀ x y : H, x ≠ 0 → y ≠ 0 → ((x, y) ∉ densePairs A ↔ IsIntertwined A x y)) ∧
    IsMeagre (densePairs A)ᶜ

/-- Proposition 6.6(a) (`prop:tuples-mixing`) for `k = 1` and pairs, for `A = T` (`r = 2, s = 0`) and
for `A = T†` (`r = 0, s = 2`), in the form of the hypothesis of Proposition 8.3. -/
theorem MainI.pairs_closure {T : H →L[ℂ] H} (hi : MainI T) {A : H →L[ℂ] H}
    (hA : A = T ∨ A = adjoint T) (x y : H) :
    closure (Set.range fun n : ℕ => ((A ^ n) x, (A ^ n) y)) =
      closure (Set.range fun p : ℂ[X] => (aeval A p x, aeval A p y)) := by
  classical
  refine Set.Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨n, rfl⟩
    exact ⟨X ^ n, by simp only [aeval_X_pow]⟩
  rintro _ ⟨p, rfl⟩
  have hmem : ∀ q : ℂ[X], aeval T q ∈ sotsClosure (Set.range fun n : ℕ => T ^ (1 * n)) := by
    intro q
    rw [hi.taper_balls_a' 1 le_rfl]
    exact subset_sotsClosure _ ⟨q, rfl⟩
  have key : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ‖(A ^ n) x - aeval A p x‖ < ε ∧
      ‖(A ^ n) y - aeval A p y‖ < ε := by
    intro ε hε
    rcases hA with rfl | rfl
    · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem p {x, y} ε hε
      simp only [one_mul] at hn
      exact ⟨n, (hn x (by simp)).1, (hn y (by simp)).1⟩
    · have e : aeval (adjoint T) p = adjoint (aeval T (p.map (starRingEnd ℂ))) := by
        rw [← aeval_adjoint, Polynomial.map_map]
        simp
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem (p.map (starRingEnd ℂ)) {x, y} ε hε
      simp only [one_mul] at hn
      rw [adjoint_pow', ← e] at hn
      exact ⟨n, (hn x (by simp)).2, (hn y (by simp)).2⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, h1, h2⟩ := key ε hε
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
  exact ⟨h1, h2⟩

end Statements

/-- The operator of Theorems 1.1 and 1.2 (§8.e, `sec:parameter-order`: one tower for all the statements).
For `ε ∈ (0, 1]` and a non-increasing sequence `(b_j)_{j ≥ 1}` of positive numbers, the limit operator
`T` on `ℓ²(ℕ, ℂ)` of a standard tower with return levels and with the choices of §7 (`ξ_{n+1}` below
`2^{-n-1} b_{A_{n+1}}` and below the bounds of `Tower.CharReq`) has all the properties of Theorem 1.1,
of Theorem 1.2 and of Proposition 8.3. -/
theorem exists_main_structure_limit (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (b : ℕ → ℝ)
    (hb0 : ∀ j, 1 ≤ j → 0 < b j) (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T ∧ MainIII T ∧
      Tower.StructureI_III T ε b ∧ StructureIV T ∧ StructureV T ∧ ExceptionalPairs T := by
  classical
  obtain ⟨𝔗, qt, ι, T, hstd, hqt, hι, hT, ⟨R⟩, ⟨h1, h2, hi, hii, hiii⟩,
      -, -, ⟨a, ha1, ha2, ha3⟩, hZ, -, hG⟩ := exists_main_limit ε hε hε1
    { ηb := fun _ => 1
      ξb := fun n A => (1 / 2) ^ (n + 1) * b (max A 1)
      ηZ := fun _ _ _ _ _ _ _ => 1
      ξZ := fun j n K _ _ _ t =>
        if 0 < zetaOf j t then (1 / 2) ^ (n - j + 2) * zetaOf j t / Real.sqrt 2 else 1
      cdiv := fun _ => 1
      cmin := fun _ _ => 0
      ηb_pos := fun _ => one_pos
      ξb_pos := fun n A => mul_pos (by positivity) (hb0 _ (le_max_right _ _))
      ηZ_pos := fun _ _ _ _ _ _ _ => one_pos
      ξZ_pos := fun j n K _ _ _ t => by
        split_ifs with h
        · positivity
        · exact one_pos
      cdiv_pos := fun _ => one_pos }
  -- the requirements of §7 (as in `exists_tower_structure`)
  have hF : 𝔗.HasF := fun n hn k hk hkd => (hG n hn k hk hkd).exists_isometry
  have S : 𝔗.SingData b := by
    refine
      { a := a
        ξ := fun n => match n with
          | 0 => 0
          | m + 1 => traceNorm (𝔗.T (m + 1) - 𝔗.D m)
        rank_le := ha1
        trace_le := fun n => le_rfl
        ξ_le := fun n => ?_ }
    have h1 : 1 ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) := by
      have h2 : a (0 + 1) ≤ ∑ i ∈ Finset.range (n + 1), a (i + 1) :=
        Finset.single_le_sum (f := fun i => a (i + 1)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.succ_pos n))
      have h3 := ha2 0 (by norm_num)
      have h4 := 𝔗.d_pos 0
      omega
    have : traceNorm (𝔗.T (n + 1) - 𝔗.D n) ≤
        (1 / 2) ^ (n + 1) * b (max (∑ i ∈ Finset.range (n + 1), a (i + 1)) 1) := ha3 n
    rw [max_eq_left h1] at this
    exact this
  have hC : 𝔗.CharReq := by
    intro j n hj hjn
    have hpos : 0 < zetaOf j (𝔗.T j) := 𝔗.zeta_pos j hj
    have h1 : ‖𝔗.T (n + 1) - 𝔗.D n‖ ≤ if 0 < zetaOf j (𝔗.T j) then
        (1 / 2) ^ (n - j + 2) * zetaOf j (𝔗.T j) / Real.sqrt 2 else 1 :=
      (norm_le_traceNorm_fd (𝔗.T (n + 1) - 𝔗.D n)).trans (hZ j n hjn)
    rw [if_pos hpos] at h1
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [le_div_iff₀ h2] at h1
    rw [mul_comm]
    exact h1
  have hlt : 𝔗.τ 0 + 𝔗.ηTail 0 < ε := by
    have hτ0 : 𝔗.τ 0 = ε / 3 := by rw [hstd.τ_eq 0]; norm_num
    have hs : Summable fun j : ℕ => ε * (1 / 2 : ℝ) ^ (j + 3) := by
      simp only [pow_add]
      exact ((summable_geometric_two.mul_right _).mul_left _)
    have h1 : 𝔗.ηTail 0 ≤ ∑' j : ℕ, ε * (1 / 2 : ℝ) ^ (j + 3) := by
      refine (summable_tail 𝔗.η_nonneg' 𝔗.η_le 0).tsum_le_tsum (fun j => ?_) hs
      rw [show 0 + 1 + j = j + 1 by ring]; exact hstd.η_le_ε j
    have h2 : ∑' j : ℕ, ε * (1 / 2 : ℝ) ^ (j + 3) = ε / 4 := by
      simp only [pow_add]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]
      ring
    rw [hτ0]; linarith [h1.trans_eq h2]
  haveI := Tower.secondCountable_of_embed hι
  obtain ⟨n, hn, hn0, hn0'⟩ := hT.exists_null_powers hι (hstd.null_levels hqt)
  refine ⟨T, h1, h2, hi, hii, hiii,
    hT.structure_i_iii hι hlt hb0 hb (hstd.specHyp hqt) hF S hC, fun B hB => ?_,
    hT.structure_v hι R, fun A hA => hT.exceptional_pairs hι R hA (hi.pairs_closure hA)⟩
  refine ⟨fun v r hr Ω hΩ => ?_, fun ms bs μ hμ => ?_⟩
  · letI : MeasurableSpace (lp (fun _ : ℕ => ℂ) 2) := borel _
    haveI : BorelSpace (lp (fun _ : ℕ => ℂ) 2) := ⟨rfl⟩
    exact (structure_iv T n hn hn0 hn0' B hB).1 v r hr Ω hΩ
  · exact (structure_iv T n hn hn0 hn0' B hB).2 μ hμ

/-- **Theorem 1.1** (`thm:main`) and **Theorem 1.2** (`thm:structure`) for one operator. Let
`(b_j)_{j ≥ 1}` be a non-increasing sequence of positive numbers and `ε > 0`. There is a bounded operator
`T` on `ℓ²(ℕ, ℂ)` with `1 < ‖T‖ < 1 + ε`, with the properties (i), (ii), (iii) of Theorem 1.1 and with
the properties (i)–(iii) (`Tower.StructureI_III`), (iv) and (v) of Theorem 1.2. -/
theorem main_structure (ε : ℝ) (hε : 0 < ε) (b : ℕ → ℝ) (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      (1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T ∧ MainIII T) ∧
      (Tower.StructureI_III T ε b ∧ StructureIV T ∧ StructureV T) := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    exists_main_structure_limit (min ε 1) (lt_min hε one_pos) (min_le_right _ _) b hb0 hb
  have hε' : min ε 1 ≤ ε := min_le_left _ _
  refine ⟨T, ⟨h1, by linarith, h3, h4, h5⟩, { h6 with decomp := ?_ }, h7, h8⟩
  obtain ⟨B, K, k1, k2, k3, k4⟩ := h6.decomp
  exact ⟨B, K, k1, k2, by linarith, k4⟩

/-- **Proposition 8.3** (`prop:exceptional-pairs`) for the operator of Theorem 1.1 (and 1.2): the
operator `T` of `main_structure` can be taken with, in addition, `ExceptionalPairs T`. -/
theorem main_exceptional_pairs (ε : ℝ) (hε : 0 < ε) (b : ℕ → ℝ) (hb0 : ∀ j, 1 ≤ j → 0 < b j)
    (hb : ∀ i j, 1 ≤ i → i ≤ j → b j ≤ b i) :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      (1 < ‖T‖ ∧ ‖T‖ < 1 + ε ∧ MainI T ∧ MainII T ∧ MainIII T) ∧
      (Tower.StructureI_III T ε b ∧ StructureIV T ∧ StructureV T) ∧ ExceptionalPairs T := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_main_structure_limit (min ε 1) (lt_min hε one_pos) (min_le_right _ _) b hb0 hb
  have hε' : min ε 1 ≤ ε := min_le_left _ _
  refine ⟨T, ⟨h1, by linarith, h3, h4, h5⟩, ⟨{ h6 with decomp := ?_ }, h7, h8⟩, h9⟩
  obtain ⟨B, K, k1, k2, k3, k4⟩ := h6.decomp
  exact ⟨B, K, k1, k2, by linarith, k4⟩

end Subset
