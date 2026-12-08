/-
`subset.tex`, §9.a "Real towers" and Proposition 9.1 (`prop:real-transfer`, line 2571).

* `RealStdTower ε`: a real standard tower (§9.a): a standard tower (`Tower.IsStandard`) whose blocks are
  real — `K_n` is the complexification of `K_{n,ℝ}`, recorded by a conjugation `σ_n` of `K_n` (the
  fixed points of `σ_n` are `K_{n,ℝ}`), with `t_n K_{n,ℝ} ⊆ K_{n,ℝ}`, `e_n ∈ K_{n,ℝ}`,
  `V_n K_{n,ℝ} ⊆ K_{n+1,ℝ}` — whose targets at the levels `n ≡ 2 mod 9` run through a sequence of
  polynomials with rational coefficients in which each occurs infinitely often. The space is
  `H = ℓ²(ℕ, ℂ)` with embeddings `ι_n` mapping `K_{n,ℝ}` into the real sequences, so that
  `H₀ = closure ⋃ ι_n K_{n,ℝ}` is the space of real sequences (a normalisation: the paper's `H` is
  abstract and is transported to `ℓ²` at the end of the proof of Theorem 1.3).
* existence of real standard towers: `exists_realStdTower` (`Subset/RealTowerExists.lean`).
* Proposition 9.1: the parts used for Theorem 1.3 are proved: (a) universal cyclicity (no non-trivial
  closed invariant subspace for `R` and `R*`), and Corollary 4.5 for rational targets, in the form
  "`q(R)x` and `q(R)*x` lie in the closures of `{R^{kn}x}`, `{(R*)^{kn}x}`"; the facts `R H₀ ⊆ H₀`,
  `R* H₀ ⊆ H₀` of §9.a are `RealStdTower.R_star`, `.Radj_star`.
-/

import Subset.Real
import Subset.Standard
import Subset.Cyclic
import Subset.ConvLevel

open Polynomial Module Filter Topology
open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

noncomputable section

namespace Subset

open IspMinimal (l1 l1_nonneg IsEmbed adj inner_adj)

/-- A polynomial with rational coefficients, regarded as a complex polynomial. -/
abbrev ratC (q : ℚ[X]) : ℂ[X] := q.map (algebraMap ℚ ℂ)

/-- A **real standard tower** (§9.a) with parameter `ε`, embedded in `ℓ²(ℕ, ℂ)`, together with its limit
operator `R` (Proposition 4.3(a)). See the file header. The paper also records that `D_n`, `J`, `J_±`
are real; these are not needed below and are not recorded. -/
structure RealStdTower (ε : ℝ) where
  /-- the tower -/
  𝔗 : Tower
  /-- the fixed sequence of rational targets -/
  qt : ℕ → ℚ[X]
  /-- every polynomial with rational coefficients occurs infinitely often at levels `n ≡ 2 mod 9` -/
  rich : ∀ q : ℚ[X], ∀ M : ℕ, ∃ n, M ≤ n ∧ n % 9 = 2 ∧ qt n = q
  /-- the requirements of a standard tower (§6.a), with these targets -/
  std : 𝔗.IsStandard ε (fun n => ratC (qt n))
  /-- the conjugation of `K_n = K_{n,ℝ} ⊗ ℂ` -/
  σ : ∀ n, 𝔗.K n → 𝔗.K n
  σ_invol : ∀ n v, σ n (σ n v) = v
  σ_inner : ∀ n v w, ⟪σ n v, σ n w⟫_ℂ = ⟪w, v⟫_ℂ
  /-- `t_n` maps `K_{n,ℝ}` into itself -/
  σ_T : ∀ n v, 𝔗.T n (σ n v) = σ n (𝔗.T n v)
  /-- `e_n ∈ K_{n,ℝ}` -/
  σ_e : ∀ n, σ n (𝔗.e n) = 𝔗.e n
  /-- `V_n` is real -/
  σ_V : ∀ n v, 𝔗.V n (σ n v) = σ (n + 1) (𝔗.V n v)
  /-- the embeddings `ι_n : K_n → ℓ²(ℕ, ℂ)` -/
  ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2C
  hι : IsEmbed 𝔗.V ι
  /-- `ι_n` maps `K_{n,ℝ}` into the real sequences -/
  ι_σ : ∀ n v, ι n (σ n v) = star (ι n v)
  /-- the limit operator -/
  R : L2C →L[ℂ] L2C
  hR : 𝔗.IsLimitOp ι R

/-! ### Generic facts on `star` -/

/-- An operator commuting with the conjugation `star` of `ℓ²(ℕ, ℂ)` has an adjoint commuting with it. -/
theorem adjoint_star_comm (A : L2C →L[ℂ] L2C) (hA : ∀ z, A (star z) = star (A z)) (z : L2C) :
    adjoint A (star z) = star (adjoint A z) := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc ⟪A w, star z⟫_ℂ = ⟪star (star z), star (A w)⟫_ℂ := (inner_star_star _ _).symm
    _ = ⟪z, A (star w)⟫_ℂ := by rw [star_star, hA]
    _ = ⟪adjoint A z, star w⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪w, star (adjoint A z)⟫_ℂ := by rw [← inner_star_star, star_star]

theorem pow_star_comm (A : L2C →L[ℂ] L2C) (hA : ∀ z, A (star z) = star (A z)) (n : ℕ) (z : L2C) :
    (A ^ n) (star z) = star ((A ^ n) z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change (A ^ n) (A (star z)) = star ((A ^ n) (A z))
    rw [hA, ih]

/-- `adjoint (q(A)) = q(A*)` for a polynomial with rational coefficients. -/
theorem adjoint_aeval_ratC (A : L2C →L[ℂ] L2C) (q : ℚ[X]) :
    adjoint (aeval A (ratC q)) = aeval (adjoint A) (ratC q) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
  unfold ratC
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, star_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, star_mul, star_pow,
      ← algebraMap_star_comm, show star (algebraMap ℚ ℂ a) = algebraMap ℚ ℂ a by simp,
      Algebra.commutes]

/-- No non-trivial closed invariant subspace, from the density of `ℂ[A]x` for `x ≠ 0`. -/
theorem noInvSubspace_of_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hA : ∀ x : H, x ≠ 0 → Dense (Set.range fun p : ℂ[X] => aeval A p x))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) (hinv : ∀ x ∈ M, A x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_cases h : M = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hxM, hx0⟩ := (Submodule.ne_bot_iff M).1 h
  have hp : ∀ p : ℂ[X], aeval A p x ∈ M := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, ContinuousLinearMap.add_apply]; exact M.add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
      refine M.smul_mem _ ?_
      induction n with
      | zero => simpa using hxM
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hinv _ ih
  rw [eq_top_iff]
  intro y _
  have : Set.range (fun p : ℂ[X] => aeval A p x) ⊆ M := by rintro _ ⟨p, rfl⟩; exact hp p
  exact (closure_minimal this hM) ((hA x hx0).closure_eq ▸ Set.mem_univ y)

namespace RealStdTower

variable {ε : ℝ} (𝔯 : RealStdTower ε)

/-- `ι_n† (x̄) = σ_n (ι_n† x)`. -/
theorem adj_star (n : ℕ) (x : L2C) : adj (𝔯.ι n) (star x) = 𝔯.σ n (adj (𝔯.ι n) x) := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_adj]
  calc ⟪𝔯.ι n v, star x⟫_ℂ = ⟪x, star (𝔯.ι n v)⟫_ℂ := by rw [← inner_star_star, star_star]
    _ = ⟪x, 𝔯.ι n (𝔯.σ n v)⟫_ℂ := by rw [𝔯.ι_σ]
    _ = ⟪adj (𝔯.ι n) x, 𝔯.σ n v⟫_ℂ := by
      rw [← inner_conj_symm, ← inner_adj, inner_conj_symm]
    _ = ⟪𝔯.σ n (𝔯.σ n v), 𝔯.σ n (adj (𝔯.ι n) x)⟫_ℂ := (𝔯.σ_inner n _ _).symm
    _ = ⟪v, 𝔯.σ n (adj (𝔯.ι n) x)⟫_ℂ := by rw [𝔯.σ_invol]

/-- The compressions `ι_n T_n ι_n†` commute with the conjugation. -/
theorem compr_star (n : ℕ) (x : L2C) :
    compr 𝔯.ι 𝔯.𝔗.T n (star x) = star (compr 𝔯.ι 𝔯.𝔗.T n x) := by
  rw [compr_apply, compr_apply, 𝔯.adj_star, 𝔯.σ_T, 𝔯.ι_σ]

/-- §9.a: the limit operator `R` maps `H₀` (the real sequences) into itself; precisely, it commutes
with the conjugation. -/
theorem R_star (x : L2C) : 𝔯.R (star x) = star (𝔯.R x) := by
  have h1 := 𝔯.hR.tendsto (star x)
  have h2 := (continuous_star.tendsto _).comp (𝔯.hR.tendsto x)
  simp only [Function.comp_def, ← 𝔯.compr_star] at h2
  exact tendsto_nhds_unique h1 h2

/-- §9.a: `R*` maps `H₀` into itself. -/
theorem Radj_star (x : L2C) : adjoint 𝔯.R (star x) = star (adjoint 𝔯.R x) :=
  adjoint_star_comm 𝔯.R 𝔯.R_star x

/-- **Proposition 9.1(a)**, universal cyclicity (Proposition 4.4 for `R`): `ℂ[R]x` and `ℂ[R*]x` are dense
for `x ≠ 0`. -/
theorem dense_aeval (x : L2C) (hx : x ≠ 0) :
    Dense (Set.range fun p : ℂ[X] => aeval 𝔯.R p x) ∧
      Dense (Set.range fun p : ℂ[X] => aeval (adjoint 𝔯.R) p x) :=
  ⟨(𝔯.hR.universal_cyclicity 𝔯.hι).2.1 x hx, (𝔯.hR.universal_cyclicity 𝔯.hι).2.2.1 x hx⟩

/-- **Proposition 9.1**, "in particular": `R` and `R*` have no non-trivial closed invariant subspace. -/
theorem noInvSubspace :
    (∀ M : Submodule ℂ L2C, IsClosed (M : Set L2C) → (∀ x ∈ M, 𝔯.R x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
    (∀ M : Submodule ℂ L2C, IsClosed (M : Set L2C) → (∀ x ∈ M, adjoint 𝔯.R x ∈ M) →
      M = ⊥ ∨ M = ⊤) :=
  ⟨noInvSubspace_of_dense _ fun x hx => (𝔯.dense_aeval x hx).1,
    noInvSubspace_of_dense _ fun x hx => (𝔯.dense_aeval x hx).2⟩

/-- `d_n > n`. -/
theorem lt_d (n : ℕ) : n < 𝔯.𝔗.d n := by
  induction n with
  | zero => exact 𝔯.𝔗.d_pos 0
  | succ n ih => have := 𝔯.𝔗.d_lt n; omega

/-- **Proposition 9.1(a)**, Corollary 4.5 for rational targets, with the divisibility `k ∣ c_n` of a
standard tower: for `q ∈ ℚ[X]` and `k ≥ 1`, `q(R)x` lies in the closure of `{R^{kn}x}` and `q(R)*x` in
the closure of `{(R*)^{kn}x}`. -/
theorem mem_closure_pow (q : ℚ[X]) (k : ℕ) (hk : 1 ≤ k) (x : L2C) :
    aeval 𝔯.R (ratC q) x ∈ closure (Set.range fun n : ℕ => (𝔯.R ^ (k * n)) x) ∧
      adjoint (aeval 𝔯.R (ratC q)) x ∈
        closure (Set.range fun n : ℕ => (adjoint 𝔯.R ^ (k * n)) x) := by
  classical
  set 𝔑 : Set ℕ := {n | k ≤ n ∧ n % 9 = 2 ∧ 𝔯.qt n = q ∧ (ratC q).natDegree < 𝔯.𝔗.d n} with h𝔑
  have hinf : 𝔑.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun M => ?_
    obtain ⟨n, hn1, hn2, hn3⟩ := 𝔯.rich q (M + 1 + k + (ratC q).natDegree)
    refine ⟨n, ⟨by omega, hn2, hn3, ?_⟩, by omega⟩
    have := 𝔯.lt_d n
    omega
  have h3 : ∀ n ∈ 𝔑, n % 3 = 2 := fun n hn => by have := hn.2.1; omega
  have hq : ∀ n ∈ 𝔑, 𝔯.𝔗.q n = ratC q := by
    rintro n ⟨-, hn2, hn3, hn4⟩
    rw [𝔯.std.q_two n hn2, hn3, if_pos hn4]
  have : NeBot (atTop ⊓ 𝓟 𝔑) :=
    frequently_mem_iff_neBot.1 (Nat.frequently_atTop_iff_infinite.2 hinf)
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 𝔑, n ∈ 𝔑 :=
    eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
  have hη : Tendsto (fun n => 𝔯.𝔗.η (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (𝔯.𝔗.η_pos n).le) (fun n => 𝔯.𝔗.η_le n) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hη' : Tendsto (fun n => 𝔯.𝔗.η' (n + 1)) (atTop ⊓ 𝓟 𝔑) (𝓝 0) := by
    refine (hη.mono_left inf_le_left).congr' ?_
    filter_upwards [hmem] with n hn
    exact (𝔯.std.η'_eq n (h3 n hn)).symm
  have hPi : ∃ C : ℝ, ∀ n ∈ 𝔑, 𝔯.𝔗.Pi (n + 1) ≤ C := by
    refine ⟨max (‖aeval 𝔯.R (ratC q)‖ + l1 (ratC q)) (max 1 (dnorm (ratC q)) + 1) + 1,
      fun n hn => ?_⟩
    rw [𝔯.std.Pi_eq n (h3 n hn), hq n hn]
    have h1 := 𝔯.hR.norm_aeval_level_le 𝔯.hι n (ratC q) hn.2.2.2.le
    have h2 : 𝔯.𝔗.ηTail n * l1 (ratC q) ≤ l1 (ratC q) := by
      have := 𝔯.𝔗.ηTail_le n
      have := 𝔯.𝔗.ηTail_nonneg n
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have := l1_nonneg (ratC q)
      nlinarith
    have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h5 : 𝔯.𝔗.η (n + 1) ≤ 1 :=
      (𝔯.𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hA : ‖aeval (𝔯.𝔗.T n) (ratC q)‖ ≤ ‖aeval 𝔯.R (ratC q)‖ + l1 (ratC q) :=
      h1.trans (by linarith)
    have hB : max 1 (dnorm (ratC q)) + 1 / ((n : ℝ) + 1) ≤ max 1 (dnorm (ratC q)) + 1 := by
      linarith
    exact add_le_add (max_le_max hA hB) h5
  obtain ⟨hc1, hc2, -⟩ := 𝔯.hR.conv_limit 𝔯.hι (ratC q) 𝔑 hinf h3 hq hη' hPi
  have hdvd : ∀ n ∈ 𝔑, k ∣ 𝔯.𝔗.c n := fun n hn =>
    (Nat.dvd_factorial (by omega) hn.1).trans (𝔯.std.fac_dvd n (h3 n hn))
  constructor
  · refine mem_closure_of_tendsto (hc1 x) ?_
    filter_upwards [hmem] with n hn
    obtain ⟨m, hm⟩ := hdvd n hn
    exact ⟨m, by simp only [hm]⟩
  · refine mem_closure_of_tendsto (hc2 x) ?_
    filter_upwards [hmem] with n hn
    obtain ⟨m, hm⟩ := hdvd n hn
    exact ⟨m, by simp only [hm]⟩

end RealStdTower

end Subset
