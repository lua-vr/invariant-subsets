/-
§9 of `subset.tex` (`sec:real`): Proposition 9.1(d) (`prop:real-transfer`) and Theorem 1.3(iii)
(`thm:real`), from the results of §8 for the complex limit operator `R` of a real standard tower with
return levels.

* `RealStdTower.null_levels`        : the target `0` at infinitely many levels `n ≡ 2 mod 9` gives the
  hypothesis of `exists_null_powers` (proof of Prop 9.1, first sentence);
* `RealStdTower.real_main_iii`, `real_structure_iv`, `real_structure_v` : Proposition 9.1(d);
* `RealStdTower.thm_real_iii`       : Theorem 1.3(iii), by the real part `Re : ℓ²(ℕ,ℂ) → ℓ²(ℕ,ℝ)`,
  which is continuous, surjective and intertwines `B` and `B|_{H₀}`;
The assembly of Theorem 1.3(i)–(iv) is in `Subset/RealMain.lean`.
-/

import Subset.RealPart
import Subset.OneTower

open Polynomial Module Filter Topology MeasureTheory
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (IsEmbed)

/-! ### The real part intertwines `B` and `B|_{H₀}` -/

theorem reL_re_im (a b : L2R) : reL (ofRealL a + Complex.I • ofRealL b) = a :=
  lp.ext <| funext fun i => by
    change ((a i : ℂ) + Complex.I * (b i : ℂ)).re = a i
    simp

theorem reL_surjective : Function.Surjective reL := fun a => ⟨ofRealL a, reL_ofRealL a⟩

/-- `Re (B z) = R₀ (Re z)` for `B` commuting with the conjugation, `R₀ = B|_{H₀}`. -/
theorem reL_apply_starComm (B : L2C →L[ℂ] L2C) (hB : StarComm B) (z : L2C) :
    reL (B z) = realPart B (reL z) := by
  conv_lhs => rw [decomp_re_im z, apply_re_im B hB, reL_re_im]

theorem reL_pow_apply (B : L2C →L[ℂ] L2C) (hB : StarComm B) (n : ℕ) (z : L2C) :
    reL ((B ^ n) z) = (realPart B ^ n) (reL z) := by
  rw [reL_apply_starComm _ (starComm_pow hB n), realPart_pow B hB]

/-- The image of a dense set of `p`-tuples under `Re` is dense. -/
theorem dense_image_reL_pi {p : ℕ} {s : Set (Fin p → L2C)} (hs : Dense s) :
    Dense ((fun v : Fin p → L2C => fun i => reL (v i)) '' s) := by
  have hsurj : Function.Surjective fun v : Fin p → L2C => fun i => reL (v i) :=
    fun w => ⟨fun i => ofRealL (w i), funext fun i => reL_ofRealL _⟩
  exact hsurj.denseRange.dense_image (continuous_pi fun i => reL.continuous.comp (continuous_apply i)) hs

/-- `‖0‖_𝔻 = 0` (as `dnorm_zero` of `Subset/Spectrum.lean`, which is not imported here). -/
private theorem dnorm_zero_aux : dnorm (0 : ℂ[X]) = 0 := by
  have : (fun z : ℂ => ‖(0 : ℂ[X]).eval z‖) '' Metric.closedBall (0 : ℂ) 1 = {0} := by
    ext r
    simp only [eval_zero, norm_zero, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by simp, h.symm⟩⟩
  rw [dnorm, this, csSup_singleton]

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

theorem starComm_of_mem {B : L2C →L[ℂ] L2C} (hB : B ∈ ({𝔯.R, adjoint 𝔯.R} : Set (L2C →L[ℂ] L2C))) :
    StarComm B := by
  rcases hB with h | h <;> subst h
  · exact 𝔯.R_star
  · exact 𝔯.Radj_star

theorem exists_realPart {B₀ : L2R →L[ℝ] L2R}
    (hB₀ : B₀ ∈ ({𝔯.R₀, adjoint 𝔯.R₀} : Set (L2R →L[ℝ] L2R))) :
    ∃ B ∈ ({𝔯.R, adjoint 𝔯.R} : Set (L2C →L[ℂ] L2C)), B₀ = realPart B := by
  rcases hB₀ with h | h <;> subst h
  · exact ⟨𝔯.R, Or.inl rfl, rfl⟩
  · exact ⟨adjoint 𝔯.R, Or.inr rfl, adjoint_realPart _⟩

/-! ### Proposition 9.1(d) -/

/-- Proof of Proposition 9.1 (first sentence): the target `0` has rational coefficients and occurs at
infinitely many levels; at these levels `Π_{n+1} ≤ 2`. This is the hypothesis of
`exists_null_powers` (the powers `R^{n_j} → 0` used for Theorem 1.2(iv)). -/
theorem null_levels :
    {n | n % 3 = 2 ∧ 𝔯.𝔗.q n = 0 ∧ 𝔯.𝔗.η' (n + 1) = 𝔯.𝔗.η (n + 1) ∧ 𝔯.𝔗.Pi (n + 1) ≤ 2 ∧
      n ≤ 𝔯.𝔗.c n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨n, hn1, hn2, hn3⟩ := 𝔯.rich 0 (M + 1)
  have hq : 𝔯.𝔗.q n = 0 := by
    rw [𝔯.std.q_two n hn2, hn3]
    simp [ratC]
  have hconv : n % 3 = 2 := by omega
  refine ⟨n, ⟨hconv, hq, 𝔯.std.η'_eq n hconv, ?_, ?_⟩, by omega⟩
  · rw [𝔯.std.Pi_eq n hconv, hq, map_zero, norm_zero, dnorm_zero_aux]
    have h1 : 𝔯.𝔗.η (n + 1) ≤ 1 / 2 := by
      have := 𝔯.std.η_le_ε n
      have h8 : (1 / 2 : ℝ) ^ (n + 3) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega) |>.trans (by norm_num)
      have hε0 := 𝔯.std.ε_pos
      have hε1 := 𝔯.std.ε_le
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 3)]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : max (0 : ℝ) (max 1 0 + 1 / ((n : ℝ) + 1)) ≤ 3 / 2 := by
      rw [max_eq_left (zero_le_one' ℝ)]
      exact max_le (by norm_num) (by linarith)
    linarith
  · have := 𝔯.std.gap_ge n hconv
    omega

/-- **Proposition 9.1(d)** (`prop:real-transfer`), Theorem 1.1(iii) for `R`: `R` and `R†` are weakly
mixing and not topologically mixing, and there is a dense `G_δ` set of `x` with
`(B^{r_1 n}x, …, B^{r_p n}x)` dense (Lemma 8.1 and Theorem 8.2 for `R`, same proofs). -/
theorem real_main_iii (Rt : 𝔯.𝔗.Returns) :
    WeaklyMixing 𝔯.R ∧ WeaklyMixing (adjoint 𝔯.R) ∧ ¬ IsTopMixing 𝔯.R ∧ ¬ IsTopMixing (adjoint 𝔯.R) ∧
    ∃ G : Set L2C, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, ∀ B : L2C →L[ℂ] L2C, B = 𝔯.R ∨ B = adjoint 𝔯.R →
      ∀ (p : ℕ) (r : Fin p → ℕ), (∀ i, 1 ≤ r i) → StrictMono r →
        Dense (Set.range fun n : ℕ => fun i : Fin p => (B ^ (r i * n)) x) :=
  𝔯.hR.main_iii 𝔯.hι Rt

/-- **Proposition 9.1(d)** (`prop:real-transfer`), Theorem 1.2(iv) for `R` (Theorem 8.5 for `R`, with
`R^{n_j} → 0` strongly-* from the target `0`). -/
theorem real_structure_iv [MeasurableSpace L2C] [BorelSpace L2C] (B : L2C →L[ℂ] L2C)
    (hB : B = 𝔯.R ∨ B = adjoint 𝔯.R) :
    (∀ (v : L2C) (r : ℝ), r < ‖v‖ → ∀ Ω ⊆ Metric.closedBall v r,
      Tendsto (supVisits B Ω) atTop (𝓝 0) ∧ ∀ x, upperBanachDensity {s | (B ^ s) x ∈ Ω} = 0) ∧
    ∀ μ : Measure L2C, IsProbabilityMeasure μ → (Measure.map B μ = μ ↔ μ = Measure.dirac 0) := by
  have := Tower.secondCountable_of_embed 𝔯.hι
  obtain ⟨n, hn, hn0, hn0'⟩ := 𝔯.hR.exists_null_powers 𝔯.hι 𝔯.null_levels
  exact structure_iv 𝔯.R n hn hn0 hn0' B hB

/-- **Proposition 9.1(d)** (`prop:real-transfer`), Theorem 1.2(v) for `R` (Corollary 8.4 for `R`). -/
theorem real_structure_v (Rt : 𝔯.𝔗.Returns) :
    ∃ (𝒟 : Submodule ℂ L2C) (E F : Set ℕ), Dense (𝒟 : Set L2C) ∧ Disjoint E F ∧
      upperDensity E = 1 ∧ upperDensity F = 1 ∧ ∀ x ∈ 𝒟, x ≠ 0 →
        Tendsto (fun j => ‖(𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 E) (𝓝 0) ∧
        Tendsto (fun j => ‖(adjoint 𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 E) atTop ∧
        Tendsto (fun j => ‖(𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 F) atTop ∧
        Tendsto (fun j => ‖(adjoint 𝔯.R ^ j) x‖) (atTop ⊓ 𝓟 F) (𝓝 0) :=
  𝔯.hR.structure_v 𝔯.hι Rt

/-! ### Theorem 1.3(iii) -/

/-- **Theorem 1.3(iii)** (`thm:real`) for `R₀ = R|_{H₀}`: `R₀` and `R₀*` are weakly mixing, and there
is a dense `G_δ` set `G₀ ⊆ ℓ²(ℕ, ℝ)` such that for `x ∈ G₀`, `B ∈ {R₀, R₀*}` and `1 ≤ r_1 < ⋯ < r_p`
the sequence `(B^{r_1 n}x, …, B^{r_p n}x)` is dense. Proof: `Re` is continuous, surjective and
`Re ∘ B = B|_{H₀} ∘ Re`, so it maps the dense orbits of Proposition 9.1(d) to dense orbits; `G₀` is
the intersection of the (countably many) dense `G_δ` sets of points with a dense tuple orbit, each of
which contains `Re G`. -/
theorem thm_real_iii (Rt : 𝔯.𝔗.Returns) :
    (∀ B ∈ ({𝔯.R₀, adjoint 𝔯.R₀} : Set (L2R →L[ℝ] L2R)),
      ∃ z : L2R × L2R, Dense (Set.range fun n : ℕ => ((B ^ n) z.1, (B ^ n) z.2))) ∧
    (∃ G₀ : Set L2R, IsGδ G₀ ∧ Dense G₀ ∧ ∀ x ∈ G₀,
      ∀ B ∈ ({𝔯.R₀, adjoint 𝔯.R₀} : Set (L2R →L[ℝ] L2R)),
      ∀ (p : ℕ) (r : Fin p → ℕ), StrictMono r → (∀ i, 1 ≤ r i) →
        Dense (Set.range fun n : ℕ => fun i => (B ^ (r i * n)) x)) := by
  obtain ⟨hw, hwa, -, -, G, -, hGd, hGx⟩ := 𝔯.real_main_iii Rt
  have : SecondCountableTopology L2C := Tower.secondCountable_of_embed 𝔯.hι
  have : SecondCountableTopology L2R := realL2Equiv.symm.toHomeomorph.secondCountableTopology
  refine ⟨fun B₀ hB₀ => ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := 𝔯.exists_realPart hB₀
    have hBs := 𝔯.starComm_of_mem hB
    obtain ⟨x, y, hxy⟩ : WeaklyMixing B := by
      rcases hB with h | h <;> subst h
      · exact hw
      · exact hwa
    refine ⟨(reL x, reL y), ?_⟩
    have heq : (fun n : ℕ => ((realPart B ^ n) (reL x), (realPart B ^ n) (reL y))) =
        Prod.map reL reL ∘ fun n : ℕ => ((B ^ n) x, (B ^ n) y) :=
      funext fun n => Prod.ext (reL_pow_apply B hBs n x).symm (reL_pow_apply B hBs n y).symm
    rw [heq, Set.range_comp]
    exact (reL_surjective.prodMap reL_surjective).denseRange.dense_image
      (reL.continuous.prodMap reL.continuous) hxy
  · -- the set of points with a dense tuple orbit, for `B₀ = R₀` (`b = true`) or `R₀*`
    set Bb : Bool → L2R →L[ℝ] L2R := fun b => if b then 𝔯.R₀ else adjoint 𝔯.R₀ with hBb
    set S : (Σ p : ℕ, Fin p → ℕ) × Bool → Set L2R := fun i =>
      {x | Dense (Set.range fun n : ℕ => fun j : Fin i.1.1 => (Bb i.2 ^ (i.1.2 j * n)) x)} with hS
    set I : Set ((Σ p : ℕ, Fin p → ℕ) × Bool) := {i | StrictMono i.1.2 ∧ ∀ j, 1 ≤ i.1.2 j}
    have hSδ : ∀ i ∈ I, IsGδ (S i) := fun i _ =>
      isGδ_dense_range (fun n x j => (Bb i.2 ^ (i.1.2 j * n)) x)
        fun n => continuous_pi fun j => (Bb i.2 ^ (i.1.2 j * n)).continuous
    have hBbmem : ∀ b, Bb b ∈ ({𝔯.R₀, adjoint 𝔯.R₀} : Set (L2R →L[ℝ] L2R)) := fun b => by
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hSd : ∀ i ∈ I, Dense (S i) := by
      rintro ⟨⟨p, r⟩, b⟩ ⟨hr, hr1⟩
      obtain ⟨B, hB, hBeq⟩ := 𝔯.exists_realPart (hBbmem b)
      have hBs := 𝔯.starComm_of_mem hB
      refine (reL_surjective.denseRange.dense_image reL.continuous hGd).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      have hd := hGx x hx B (by simpa using hB) p r hr1 hr
      have heq : (fun n : ℕ => fun j : Fin p => (Bb b ^ (r j * n)) (reL x)) =
          (fun v : Fin p → L2C => fun j => reL (v j)) ∘
            fun n : ℕ => fun j : Fin p => (B ^ (r j * n)) x :=
        funext fun n => funext fun j => by
          simp only [Function.comp_apply, hBeq]
          exact (reL_pow_apply B hBs _ x).symm
      change Dense (Set.range fun n : ℕ => fun j : Fin p => (Bb b ^ (r j * n)) (reL x))
      rw [heq, Set.range_comp]
      exact dense_image_reL_pi hd
    refine ⟨⋂ i ∈ I, S i, IsGδ.biInter I.to_countable hSδ,
      dense_biInter_of_Gδ hSδ I.to_countable hSd, fun x hx B₀ hB₀ p r hr hr1 => ?_⟩
    have hb : ∃ b, Bb b = B₀ := by
      rcases hB₀ with h | h <;> subst h
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨b, rfl⟩ := hb
    exact Set.mem_iInter₂.1 hx ⟨⟨p, r⟩, b⟩ ⟨hr, hr1⟩

end RealStdTower

end Subset
