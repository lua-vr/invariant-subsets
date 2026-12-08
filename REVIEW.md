# Review through formalization

Findings from formalizing the two drafts in Lean. Only mathematical points are listed. The ledger
`STATEMENTS.md` says which statements were formalized and with what fidelity; where a section is
not listed under *Coverage*, the absence of findings means "not checked", not "no errors".
*Confirmed* means that a compiled Lean proof (or counterexample) depends on the point;
*suspected* means it was found by reading while formalizing and is not backed by compiled Lean.

## `overleaf/subset.tex` — C. Badea, "A Hilbert space operator with every non-zero vector hypercyclic"

### Coverage

- §2 (row grids, Lemma 2.1, (2.7), Lemma 2.2): formalized completely, no `sorry`
  (`lean/Subset/Grid*.lean`), and checked by an independent fidelity pass.
- §3 (Prop. 3.1, the five steps of its proof) and §4 (Prop. 4.1 with the tapered grid, (4.1)–(4.7),
  Lemma 4.3 with (4.8)–(4.10)): formalized completely, no `sorry`, along the paper's proofs
  (`lean/Subset/Sep*.lean`, `Conv*.lean`). The only deviation: (4.2) is proved with the N-th roots
  of unity (discrete Parseval) instead of L²(𝕋).
- §5 (tests, Lemma 5.1, the tower with (T1)–(T6) and the budget (5.1), Prop. 5.4–5.6, Cor. 5.7,
  proof of Theorem A): formalized completely (`lean/Subset/Tower*.lean`, `LimitOp`, `LimitC`,
  `Cyclic`, `Fibers`, `ConvLevel`, `TheoremA`). **Theorem A is proved in Lean along the main text,
  with only the standard axioms** (`Subset.theoremA`).
- §2–§5 were checked by independent fidelity passes (statements of Prop. 3.1, 4.1 and §5 against
  the Lean declarations, down to the definitions).
- The introduction's "TO BE VERIFIED" (line 154): settled, see below.
- §6–§9 and the introduction: formalized completely, no `sorry`, along the paper's proofs
  (`lean/Subset/`, files listed in `STATEMENTS.md`), each section checked by an independent
  fidelity pass. **Theorems 1.1, 1.2 and 1.3 are proved with only the standard axioms**:
  `Subset.main_structure` gives one operator on ℓ²(ℕ,ℂ) with all of Theorem 1.1 and Theorem 1.2;
  `Subset.thmReal`, `thmRealV` give Theorem 1.3 (i)–(v). The trace norm of infinite-rank operators
  (Prop. 7.1(a)) and the Gelfand step of Theorem 7.5 (kernel of the character map) were proved
  along the way (`TraceNorm.lean`, `CommQuot.lean`), since Mathlib has neither Schatten norms nor
  quotient C*-algebras.
- Appendix A: Lemma A.1, Prop. A.2, Theorem A.3 (a)–(d) and the existence of original towers are
  proved in Lean (`Subset.affine_criterion`, `affine_conversion`, `old_exact_a` … `old_exact_d`,
  `exists_originalTower`, all of (a)–(d) for one operator: `exists_old_exact_all`); Prop. A.5 is proved (`Subset.single_fan`); checked by an independent fidelity pass. One remark: in
  (A.3), line 2774, the bound ‖S^c‖ ≤ 2max{‖t‖,2} + 11 is correct, but the intermediate bound "6"
  in its proof is not sharp (the three contributions are 2max{1,‖t‖}+1, 4 and 4+2/(d+1) ≤ 5). The
  older Lean development `lean/Hyp/` proves the weaker constant 22 (so 28/29 instead of the
  paper's 17/18 in (A.4) and line 2950); this is a weakness of `Hyp`, not of the paper. Also: Theorem A.3(d) uses ‖aI + bT‖ ≤ 2‖T‖, which needs
  ‖T‖ ≥ 1 (true since σ(T) is the closed disc, but not said); (T6) needs deg q_n < d_n, i.e.
  d_n ≥ 2 at conversion levels (true, not said).

### Errors

No mathematical error has been found in §2–§5: every statement there is provable as written, with
the paper's constants, along the paper's argument (including the edge cases d = 1, d = 2, q = 0,
deg q ≥ d, m = 2). The following places need a change of the text:

1. **Introduction, line 154 (the red "TO BE VERIFIED")** — *confirmed true, with a hypothesis and
   one imprecision.* For finite-dimensional Hilbert spaces K_n over 𝕜 = ℝ or ℂ and isometries
   V_n : K_n → K_{n+1}, there are isometries ι_n : K_n → ℓ²(ℕ, 𝕜) with ι_{n+1} ∘ V_n = ι_n and
   dense union **provided dim K_n is unbounded** (necessary: otherwise the union is
   finite-dimensional; true in a tower because d_{n+1} ≥ 2 d_n). Lean:
   `Subset.exists_embed_l2` (`Subset/Embed.lean`), and `IspMinimal.exists_embed` for ℂ.
   As written, the sentence also allows H = ℓ²(ℕ, ℝ) for the *complex* spaces K_n of the complex
   tower; then ι_n can only be real-linear (K_n regarded as a real Hilbert space of dimension
   2 d_n with inner product Re⟨·,·⟩). Smallest fix: "… isometric embedding ι_n : K_n → H, where
   H = ℓ²(ℕ, ℂ), or ι_n : K_{n,ℝ} → ℓ²(ℕ, ℝ) for real towers (Section 9), …". With that wording
   the red marker can be removed: both versions are proved (`Subset.exists_embed_l2`; for real
   towers the embedding of `Subset/RealEmbed.lean` sends K_{n,ℝ} to real sequences).
2. **§5.b, line 1178 versus the proof of Theorem A, line 1542** — *confirmed (statement of the
   construction too narrow for its use).* §5.b fixes the targets q_n and the numbers ϑ_n "for
   every n ≡ 2 (mod 3)" before the construction, but the proof of Theorem A takes q_n = q̃_n if
   deg q̃_n < d_n and q_n = 0 otherwise, which depends on d_n and is known only during the
   recursion. The recursion allows this. Smallest fix: add q_n and ϑ_n to the list of choices
   that may depend on the levels up to n (lines 1234–1243). Lean: `Subset.exists_tower` takes
   the targets as functions of (n, d_n).

3. **Prop. 4.1, line 930 (used at lines 1239, 2154, 2491)** — *confirmed (empty clause).* The
   statement asserts "there is a number Γ ∈ (0,1]", but none of the conclusions (a)–(d) mentions Γ
   (nor γ, except as a parameter); as a statement the clause says nothing, while later sections
   refer to "the numbers Γ and m of Proposition 4.1", which are defined only in the proof
   (Γ = min{1, η/(4κ)}, head scales G_s = Γϑ^{s−1}). Smallest fix: drop Γ from the statement, or
   state it as "the grid of the proof has first head scale Γ" together with the property later
   sections use. Lean: in `Subset.exists_convOut` the clause `∃ Γ, 0 < Γ ≤ 1` is vacuous; the
   concrete version that remembers Γ and the grid is `Subset.conversion_grid`.
4. **Lemma 5.2, "moreover", line 1288** — *confirmed (typo).* ‖T_n‖ ≤ 1 + τ₀ + Σ_{j≤n} η_j uses
   the undefined η₀; the sum is over 1 ≤ j ≤ n. Lean: `Subset.Tower.norm_T_le`.

5. **Prop. 9.1(b), line 2580, applied to Prop. 6.6(a) (line 1837)** — *confirmed.* Prop. 9.1(b)
   says that Prop. 6.6 holds for R "with the same proofs", but the clause of Prop. 6.6(a) that the
   orbit closure is a complex-linear subspace when r = 0 or s = 0 is false for R: for
   0 ≠ x ∈ H₀ the closure of {R^{kn}x} is H₀ (Prop. 9.2), and ix ∉ H₀. Smallest fix: for R,
   state (a) with ℝ[z] and "real-linear". Lean: `Subset.RealStdTower.orbit_closure_not_complexLinear`.
6. **§9.a, line 2550 (definition of a real standard tower)** — *suspected (definition).* "All
   blocks real" must also require V_n K_{n,ℝ} ⊂ K_{n+1,ℝ} (said only in the preceding paragraph);
   without it H₀ ⊥ iH₀ and R H₀ ⊂ H₀ can fail. Lean records it (`RealStdTower`, fields `σ_V`,
   `ι_σ`).

7. **Prop. 6.1, proof (lines ~1597–1619), with Remark `rem:other-steps` (line 1315)** —
   *confirmed (gap in the stated interface).* The proof uses a summand of D_n
   that is a truncated shift of weight ρ_n and length c_n − d_n (the gap of row 1 in Prop. 4.1(a));
   (T1) does not record lengths of summands, so Prop. 6.1 does not follow from (T1)–(T4), (T6) as
   the remark claims. Smallest fix: add the summand to (T1). Simplification: the weight-1 shifts of
   length d_n would also do, and then "c_n − d_n → ∞" is not needed. Lean: `Subset.Tower.SpecHyp`
   (field `gap`, `Tower.HasGapShift`).
8. **Prop. 6.1, end of the proof (line 1652)** — *confirmed (wrong justification).* (6.2) is
   derived from the spectral mapping theorem "and r(T) = 1"; that does not suffice (T = I has
   r(T) = 1 but ‖p(I)‖ = |p(1)|). What the argument uses is σ(T) = 𝔻̄, proved just before.
   Smallest fix: replace "r(T) = 1" by "σ(T) = 𝔻̄". Lean: `Subset.Tower.IsLimitOp.norm_eval_le`.

9. **Theorem 8.5, proof, lines ~2401–2405** — *confirmed (minor).* "sums of distinct elements of
    {b_1, …, b_i}" fails when values repeat (b_1 = b_2 = 5: the sum 10 is never required when b_3
    is chosen). Only the consecutive sums a_i − a_{i'} are needed. Smallest fix: "b_i with distinct
    indices", or choose b_{i+1} > b_i. Lean: `Subset.sparse_visits`.
10. **§8.e step (4), lines ~2503–2505** — *confirmed (omitted condition).* For n ≡ 2 (mod 9) the
    listed conditions on c_n omit c_n > d_n + max{1, deg q_n} of Prop. 4.1, which does not follow
    from c_n ≥ d_n + n when deg q_n ≥ n. Smallest fix: add it to the list (it holds automatically
    at the return levels). Lean: `Subset.Construction.exists_next_ret`, `exists_next_conv'`.

11. **Prop. A.2 "Moreover", lines 2767–2776, used at lines 2892–2894** — *confirmed (wording).* ρ is
    free there (1 < ρ ≤ 2^{1/d}), but (T1), Prop. 6.1 and Prop. 4.1(a) use the weight
    ρ_n = (1+τ_n)^{1/d_n}; for "the results of §4 and §6 are available" the original tower must use
    ρ = 2^{1/d_n}. Smallest fix: say so at line 2892 (or note that (T1) and Prop. 6.1 only need
    weights in (1, 2^{1/d}]). Lean: `Subset.IsOriginalTower` (field `step` with ρ = 𝔗.ρ n).
12. **Prop. A.5 and the paragraph after it, lines ~3120–3142** — *suspected (statement too weak for
    its use).* The paragraph uses A.5 steps as conversion steps of a tower, which needs (T1); but A.5
    does not say how D acts on (JK)^⊥, and its gap weight is (1+τ)^{1/(2d)} rather than ρ_n.
    Smallest fix: state in A.5 that D is the orthogonal sum of D on JK and the weighted truncated shifts
    of (T1) on (JK)^⊥, with weights allowed in (1, ρ_n] (cf. item 11). Lean: `Subset.single_fan`,
    `FanOut` (AppALimit.lean).

### Possible improvements

*Hypotheses that can be dropped*

- Lemma 2.2 (line 555): τ ≤ 1 is not used, and 0 < τ follows from ρ > 1 and ρ^d ≤ 1 + τ. The
  hypothesis 2(d+1)B²δ ≤ η can be 2dB²δ ≤ η (the proof uses 2kB²δ ≤ η for k ≤ d only).
  Lean: `Subset.Grid.Low.low_power` (field `Low.τ_le` is unused).
- (T6) / §5.b (line 1246): "deg q_n < d_n" is only used as deg q_n ≤ d_n (transfer (5.4) at the
  level n), and Prop. 4.1 needs no bound on deg q at all. Lean: `Tower.IsLimitOp.conv_level`.

*Better constants*

- (4.10), line 1115: the upper bound mκ′/(γρ^{c−j}) can be √m κ′/(γρ^{c−j}) (the rows are
  orthogonal and π_s ≤ 1); the lower bound a′/(γρ^{c−j+d}) holds with ρ^{c−j+d−1}, and the first
  upper bound with ρ^{d−1} in place of 1 + τ = ρ^d (i ≤ d − 1). Lean proves the printed constants
  (`Subset.window_bounds`).
- Prop. 3.1(a): the recursion heads give two summands equivalent to F_k for each 1 ≤ k < d (one
  per group), not just one. Lean: `Subset.SepOut.exists_F`.

*Simpler arguments*

- Prop. 7.1(a), line 1911: ‖[K, P_n]‖ → 0 needs no compactness: E_m commutes with P_n for m < n, so
  ‖[K, P_n]‖ ≤ 2Σ_{m>n} ξ_m, with a rate. Lean: `Subset.Tower.IsLimitOp.comm_tendsto`.
- Theorem 7.5, line 2096: the requirement √2‖T_{n+1} − D_n‖ ≤ 2^{-(n−j+2)}ζ_j is on the operator
  norm, and ‖T_{n+1} − D_n‖ ≤ η_{n+1} by (T2) with p = z, so it can be imposed through η_{n+1} alone,
  without the trace norm (relevant for the towers of Remark `rem:other-steps`, which have no ξ).
- Prop. 7.1(b), line 1923: "orthonormal" is not needed (‖v_n‖ ≤ 1 and weak nullness of w_n suffice),
  nor the constant k3^{k−1} of Prop. 5.4(c). Lean: `Subset.Tower.IsLimitOp.essNorm_eq`.
- Theorem 7.5, line 2116: "χ(T) ∈ σ(T) = closed disc" uses Prop. 6.1 (only r(T) ≤ 1); the proof
  should cite it.
- Prop. 6.1: ‖q‖_𝔻 ≤ ‖q(T)‖ and r(T) ≤ 1 follow directly from the approximate eigenvectors,
  without the spectral mapping theorem or Gelfand's formula; the closed range theorem is not needed
  in the semi-Fredholm step. Lean: `Subset.Tower.IsLimitOp.norm_eval_le`.
- Cor. 6.3 and Prop. 6.6 hold for every operator with property 1.1(i) (Theorem 1.1(ii) needs in
  addition universal cyclicity and injectivity of T and T*); "N ≥ 1" in
  Cor. 6.3 is not needed; Prop. 6.5 does not use completeness of X, and only "α ∈ G ⇒ α^k = 1 for
  some k ≠ 0" is needed of the group G. Lean: `Subset.MainI.*`, `Subset.rotation`.
- Lemma 8.1, lines 2216–2218: the citation of (6.2) for ‖T^{c_n}‖ ≥ 1 − o(1) is unnecessary:
  T^{c_n} → I strongly already gives liminf ‖T^{c_n}‖ ≥ 1, so §8.a–c do not depend on §6. Likewise
  "neither is topologically mixing" in Theorem 1.1(iii) (proof at lines 2424–2426) follows from
  Lemma 8.1 alone. Lean: `Subset.Tower.IsLimitOp.returns_limit`, `not_topMixing`.
- §8.a, lines 2159–2160: the requirement that k_n exceed the exponent c_{n'} of every earlier
  return level is automatic, since c_{n'} < d_{n'+1} ≤ d_n < k_n; "k_n > d_n" suffices for the
  disjointness of the I_n.
- Theorem 8.2 holds for every bounded operator on a separable Banach space with a dense subspace
  and integers k_n, M_n → ∞ satisfying (8.2); the tower enters only through Lemma 8.1. Lean:
  `Subset.IntRet.dense_disjHC`, `IntRet.sum_densePairs`.
- §9, Theorem 1.3(i)–(iii) (line 299): real towers are not needed for these. Regard ℓ²(ℕ,ℂ) as a
  real Hilbert space with Re⟨·,·⟩ (isometric to ℓ²(ℕ,ℝ)); the real adjoint of T is the complex
  adjoint, so the realification of the operator of Theorem 1.2 gives (ii) from Theorem 1.2(ii)
  with λ = ±1, (iii) from Theorem 1.2(iii), and the real analogue of Theorem A follows from
  Theorem A directly. Real towers are only needed for (iv), (v). Lean:
  `Subset.exists_real_allHypercyclic`, `Subset.thm_real_ii_of_realify` (no `sorry`).
- Prop. 9.2 needs only Cor. 5.7 (strong-* convergence T^{c_n} → q(T) along levels with q_n = q)
  and n! ∣ c_n, no norm control (Theorem 1.2(i), Cor. 6.4(a)); the same shortcut works for the
  proof of Theorem 1.2(ii) in §6.d. Lean: `Subset.RealStdTower.mem_closure_pow`.
- Prop. 3.1, Step 4 (lines 811–815): the case distinction d ≤ 2 / d ≥ 3 is not needed: since
  t^d = 0, ‖t^k‖ ≤ B₀ for all k, so ‖t²‖ ≤ B₀ and ‖p̃(t)‖ ≤ B₀θ for every d, and for d ≤ 2 the
  general construction returns g = 0. Lean: `Subset.Sep.SplitHyp.split` (no case split).
- Lemma 4.3, line 1123: "by counting dimensions, they span 𝓗" is not needed: each head
  coordinate is explicitly φ_{s,i} = G_s^{−1}(h_{s,i} − w_s h_{s−1,i}). Lemma 4.3 also holds for
  every tapered grid with q = 1, without (4.3), γ ≤ γ₀ or Λ ≤ γρ^{c−1}
  (`Subset.window_forward`, `window_adjoint`, `window_bounds`).
- Prop. 5.4(b), (5.5): the norm bound follows at once from the strong convergence
  ι_m p(T_m) ι_m^* → p(T) and the bound for ‖p(T_m)‖; no approximation on the dense union is
  needed. Lean: `Subset.Tower.IsLimitOp.transfer_norm`.

## `convex/convex-ISP-05.tex` — Badea, Calderaro, Noor, Viana Reis, "Invariant convex sets of operators without invariant subspaces"

### Coverage

- §4 (Lemma 4.1, Definition 4.4, Lemma 4.5, Lemma 4.6, Prop. 4.7, Theorem B, Corollaries B1, B2):
  formalized completely, no `sorry` (`lean/Convex/Poisson.lean`, `SA.lean`, `Markov.lean`,
  `TheoremB.lean`), and checked by an independent fidelity pass.
- §5 (Definition 5.1, Theorem 5.2, Prop. 5.3, Lemma 5.4, Prop. 5.5, Theorem C(a)): formalized, no `sorry` except the cited steps of Prop. 5.3 ([Exp] with c = 18, [Badea]
  real step) (`lean/Convex/Tower*.lean`, `TheoremC.lean`); see the real-tower item below.
- §2 (definitions, Lemma 2.1, 2.2) and §3 (Theorem 3.1, Lemmas 3.2–3.5, Theorem A, Corollaries
  3.6–3.9): formalized completely along the paper's proofs (`lean/Convex/Basic.lean`,
  `Complexification`, `Pringsheim`, `HalfBounded`, `TheoremA`, `Translates`, `Additive`), over ℂ
  and over ℝ (via the complexification with the paper's norm). No `sorry`; Step 1 of the proof of
  Cor. 3.9 is proved without a functional calculus (see below).
- §6 (Lemma 6.1, Props. 6.2–6.4 and the remarks around them): formalized completely along the
  paper (`lean/Convex/Weak.lean`, `RealForms`, `TwoHalfSpaces`, `RealScalars`, `WeakTower`); the
  existence of the example at lines 1778–1800 is cited from [Badea] and left as a `sorry`
  (`ConvexISP.exists_SA_ltriv_rl`). No error found.
- §5, real towers: H = H_ℝ ⊕ iH_ℝ, T_ℝ ∈ Qtriv(H_ℝ) (Prop. 5.5), the real construction lemma and
  Theorem C(b) with its "Moreover" are proved; only the cited real step of [Badea] (c = 7) is a
  `sorry` (`ConvexISP.prop_step_real`).

### Errors

1. **Prop. 5.3(c), line 1398: the constant c = 18** — *suspected (citation).* The paper recalls
   the step with Γ = c·L(t)·τ, c = 18, citing [Exp]. The formalized step of the coupled-block
   construction (`lean/Minimal/`, on which this repository's proof rests) gives the constant 24
   with the paper's L(t): `ConvexISP.prop_step` is proved with c = 24, and c = 18 could not be
   confirmed (`ConvexISP.prop_step_Exp` is left as a cited `sorry`). Nothing in §5 uses more than
   c ≥ 2 (`ConvexISP.lem_construction` is proved for an arbitrary step constant c ≥ 2), so the
   smallest fix is to write "an absolute constant c" (or to check 18 against [Exp]).

2. **Theorem C(b), line 402, and the introduction, lines 377–379: "the tower consists of real
   blocks"** — *confirmed (hypothesis too weak as worded).* Real blocks alone do not define H_ℝ and
   T_ℝ; what the proof (Prop. 5.5) uses is a *real tower* in the sense of Definition 5.1, i.e.
   also K_{n,ℝ} = K_{n−1,ℝ}^{D_n}; without this compatibility H_ℝ and T_ℝ are not defined. Smallest
   fix: "If the tower is real (Definition 5.1), …". Lean: `ConvexISP.Tower.RealStr` is a
   hypothesis of `ConvexISP.Tower.thmC_b` and `thmC_b_iff`.

3. **Lemma 2.2(a), line 507: "in particular S has no eigenvalues"** — *suspected (checked by
   hand; Lean proves the version with eigenvalues in 𝔽): false for complex eigenvalues of a real
   operator.* On X = ℝ² the operator
   S = 2J (J the rotation by π/2) satisfies (A_ℝ) (σ(S) = {±2i}), its only invariant subspaces are
   {0} and ℝ², so by Theorem A(b) it has no non-trivial closed invariant convex set, but S_ℂ has the
   eigenvalues ±2i; line 274 uses "eigenvalue" of real matrices in the complex sense. Smallest fix:
   "no eigenvalues in 𝔽". Lean: `ConvexISP.necessary_a_eigen` (eigenvalues in 𝕜).

Apart from item 3, no error was found in §2–§3 (every hypothesis is used where the paper says, see below for the
redundant ones). No error was found in §4: all constants (4C, 2, 1 and 2C, e^{-2t} in Lemma 4.1; the factor
e^{Mℓ_j}; (2m²/L)^k; the exponents in Prop. 5.5 with M = 1, ℓ_n = n d_n²) are confirmed by the
compiled proofs, and the real case of Theorem B is covered by the same proof.

### Possible improvements

*Hypotheses that can be dropped*

- Theorem 3.1(b) (line 575) and Theorem A (line 218), complex case: the hypothesis
  σ(A) ∩ 𝔻̄ = ∅ follows from σ(A)⁻¹ ⊂ K ⊂ 𝔻 (it is unused in `ConvexISP.half_bounded_complex_b`);
  likewise 0 ∉ σ(A) (line 561) follows from (P_ℝ) in the real case.
- Lemma 2.2 (line 505): dim X ≥ 2 is used only for "S has no eigenvalues" in (a), and "r(S) ≥ 1"
  in (b) needs only X ≠ {0}; the remaining assertions hold in every dimension
  (`ConvexISP.necessary_a`, `necessary_b`, `necessary_c`, `necessary_d`).

*Simpler arguments*

- Theorem 3.1, real case (lines 768–776): the unbounded component U is not needed; the identity
  theorem can be applied directly on the connected set [0,∞) ∪ {|z| > ρ} (case (a)), resp.
  [0,1) ∪ {r < |z| < 1} (case (b)). Lean: `ConvexISP.core_real`.
- Prop. 6.3 (lines 1648–1719): parametrising by (s,t) ∈ ℝ² and the element (s+it)u ∈ E instead
  of e^{iθ}u, Step 1 and the finite exceptional set Z become unnecessary (written as
  ‖w₂‖w₁ + ‖w₁‖w₂ = 0, the collinearity condition holds also where w₁ = 0 or w₂ = 0); in Step 3 the
  rank-one case ("two open arcs of length π coincide outside a finite set") can be replaced by
  ker Φ₁ ⊂ ker Φ₂, because t ↦ ⟨Φ₂(e+tk), Φ₁e⟩ ≤ 0 is affine, hence constant; and dim H_ℝ ≥ 2 is
  not needed. Lean: `ConvexISP.neg_coll`, `neg_coll_const`, `realCone_meets_two`.
- Lines 1794–1798: the step "real polynomials p_n with p_n(T) → iT² strongly, hence Lat(T_ℝ) is
  trivial" is attributed to [Badea], but has a short self-contained proof that would make it
  checkable: for a closed real invariant M, M ∩ iM is a closed complex invariant subspace containing
  T²M; if it is {0} then T² = 0 on M, so M = {0} (otherwise ker T is a non-trivial invariant
  subspace); if it is H then M = H. Lean: `ConvexISP.ltriv_rl_of_real_polys`.
- Prop. 6.2 (lines 1608–1614): disjointness of E from the four half-spaces holds for arbitrary
  a, a' ∈ H_ℝ; orthonormality is only used to exhibit a point of the intersection.
- Cor. 3.9, Step 1 (lines 921–945): the paper's argument is correct; it also has an elementary
  proof without the holomorphic functional calculus, valid without completeness of X: with g the
  local inverse of f(z) = p(λ+z) − p(λ) and g_K its Taylor polynomials, g_K∘f − z → 0 uniformly on
  a small circle |z| = ρ, so by Cauchy's estimate every coefficient of the polynomial g_K∘f − z is
  at most η_K ρ^{−n} with η_K → 0, whence ‖g_K(S₂ − μ) − Q‖ ≤ η_K Σ‖Qⁿ‖ρ^{−n} → 0 (Q
  quasinilpotent). Lean: `ConvexISP.additive_step1`.
- Theorem 5.2, second assertion (line 1360, cited from [Exp]): it has a three-line proof from
  (5.1): ‖T^{d_n}‖ = ‖T^{d_n} − t̂_n^{d_n}‖ ≤ 2 d_n τ_{n+1}. It could be proved instead of cited.
  Lean: `ConvexISP.Tower.thm_tower_fast`.
- Lemma 4.6 (Markov): Prop. 4.7 only uses derivatives at the endpoint 0 of [0, L]. For these, the
  endpoint inequality |q^{(k)}(1)| ≤ T_m^{(k)}(1)·max|q| (V. Markov; in Mathlib as
  `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`) gives the bound in one
  step, without iterating A. Markov's inequality, and with the better constant
  (2/L)^k ∏_{l<k}(m² − l²)/(2l+1). Lean: `ConvexISP.markov_real`, `ConvexISP.markov`.
- Lemma 5.4 (line 1410): "b_n depends only on the blocks and numbers with m ≤ n" — all uses
  ((T5), (T6), Remark 5.6) depend only on (n, d_n), which would make the statement shorter.
  Lean: `ConvexISP.lem_construction`, `exists_tower_T5_T6`.

*What the formalization confirms about the cited results*

- Theorem 5.2, first assertion: it indeed uses only (T1)–(T4) of Definition 5.1 (and only
  D_n ≥ 2). Note that the tower record of the existing Lean development (`IspMinimal.Tower`) is
  not Definition 5.1 (it keeps consequences of it plus bookkeeping of the construction), so the
  theorem was re-proved for Definition 5.1: `ConvexISP.Tower.thm_tower`.
- Lemma 5.4: the super-decay (T6) can be imposed in the inductive construction exactly in the
  order of choices described (τ_{n+1} first, then D and R, then ε): `ConvexISP.exists_tower_T5_T6`.
