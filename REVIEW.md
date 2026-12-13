# Review through formalization

Findings from formalizing the two drafts in Lean. Only mathematical points are listed. The ledger
`STATEMENTS.md` says which statements were formalized and with what fidelity; where a section is
not listed under *Coverage*, the absence of findings means "not checked", not "no errors".
*Confirmed* means that a compiled Lean proof (or counterexample) depends on the point;
*suspected* means it was found by reading while formalizing and is not backed by compiled Lean.

## `overleaf/subset.tex` — Badea, Calderaro, Noor, Viana Reis, "A Hilbert space counterexample to the invariant subset problem"

### Coverage

- All numbered statements (Lemmas 2.1, 2.2, Prop. 3.1, Props. 4.1, 4.2, Remark 4.3, Lemma 5.1,
  Lemma 5.2, Prop. 5.3, Lemma 5.4, Props. 5.5–5.7), Theorem A and Corollary B: formalized along
  the paper's proofs, no `sorry` (`lean/Subset/`, declarations listed in `STATEMENTS.md`; each
  carries the blueprint label of the paper).
- The construction of §5.b (order of the choices of Table 1, the budget (5.1), sharp conversion
  steps) is `Subset.SharpConstruction` (`SharpTower.lean`).
- Theorem A: `Subset.exists_hypercyclic_operator`; Corollary B: `Subset.exists_universallyHypercyclic`
  (`SharpMain.lean`).

### Errors

No mathematical error has been found: every statement is provable as written, with the paper's
constants, along the paper's argument.

### Possible improvements

*Hypotheses that can be dropped*

- Lemma 2.2 (lines 516–518): τ ≤ 1 is not used (field `Grid.Low.τ_le` is unused in
  `Subset.Grid.Low.low_power`). *Suspected:* the hypothesis 2(d+1)B²δ ≤ η can be 2dB²δ ≤ η,
  since the proof (line 544) uses 2kB²δ ≤ η for k ≤ d only.
- Prop. 4.1 (line 1033), with Remark 4.3: the hypothesis ϑ > max{1, |q(0)|} can be weakened to
  ϑ ≥ 1 and ϑ > |q(0)|, which makes Remark 4.3 part of the proposition. The only uses of ϑ > 1
  are line 1101 (where G_r ≥ Γ needs only ϑ ≥ 1) and the geometric sum in (4.7), line 1191.
  There, bound the m recursion-head contributions by mγρ^{d′}(1 + |q|₁)/Γ, as Remark 4.3 does;
  this is enough because γ is chosen after m (Table 1, rows 12–13). Lean: `Subset.conversion`
  uses this bound (`ConvProp.lean`, constant `c3`), and `Subset.conversion_theta_one` is Remark 4.3.

*Simpler arguments*

- Prop. 3.1, Step 4 (lines 856–858): the case distinction d ≤ 2 / d ≥ 3 is not needed. Since
  t^d = 0, ‖t²‖ ≤ B for every d, so the estimate ‖p̃_±(t)‖ ≤ Bθ holds for every d, and for d ≤ 2
  the general construction returns g = 0. Lean: `Subset.Sep.SplitHyp.split` (no case split).
- Prop. 5.7, lines 1960–1962: the case distinction |ζ| < 1 / |ζ| = 1 is not needed. For
  |ζ| ≤ 1 and j < d, |ζ|^{2j} ≥ |ζ|^{2d}, so the denominator is at least √d |ζ|^d and
  ‖(D_{n+1} − ζ)v_n‖ ≤ 1/√d uniformly. Lean: `Subset.GapShift.approx_eigen_one`.
- (2.7), line 499: the proof gives the stronger bound ‖S − D‖₁ ≤ β for the trace norm, since S − D
  is the sum of the rank-one maps listed. Lean: `Subset.Grid.eq_rank`.

## `convex/convex-ISP-05.tex` — Badea, Calderaro, Noor, Viana Reis, "Invariant convex sets of operators without invariant subspaces"

### Coverage

- §2 (definitions, Lemmas 2.1, 2.2, the rotation example, Remark 2.3) and §3 (Theorem 3.1,
  Lemmas 3.2–3.5, Theorem A, Cor. 3.6, Remark 3.7, Cor. 3.8 with the convex Stone–Weierstrass
  theorem, Cor. 3.9, 3.10, Theorem 3.11): formalized completely (`lean/Convex/Basic.lean`,
  `Complexification`, `Pringsheim`, `HalfBounded`, `TheoremA`, `Translates`, `Additive`,
  `RealScalars`), over ℂ and over ℝ (via the complexification with the paper's norm). No `sorry`.
  Not formalized: the complex variant of Stone–Weierstrass (K₀ in a half-plane) and the remark on
  [FM15, Thm 8.1].
- §4 (Lemma 4.1, Definition 4.4, Lemmas 4.5–4.7, Props. 4.8, 4.9, Theorem B, Corollaries B.1,
  B.2, D_λ, Theorem 4.10 and the remark after it): formalized completely, no `sorry`
  (`lean/Convex/Poisson.lean`, `SA.lean`, `Markov.lean`, `TheoremB.lean`). The independent
  fidelity pass predates Lemma 4.6(b)(c) and Theorem 4.10.
- §5 (Definition 5.1, Theorem 5.2, Prop. 5.3, Lemma 5.4, Prop. 5.5, Theorem C): formalized, no
  `sorry` except the cited steps of Prop. 5.3 ([Exp] with c = 18, `ConvexISP.prop_step_Exp`;
  [Badea] real step with c = 7, `ConvexISP.prop_step_real`) (`lean/Convex/Tower*.lean`,
  `TheoremC.lean`). Real towers (H = H_ℝ ⊕ iH_ℝ, T_ℝ ∈ Qtriv(H_ℝ), Theorem C(b) with its
  "Moreover") are proved modulo the real step.
- §6 (Lemma 6.1, Props. 6.2–6.5): formalized along the paper (`lean/Convex/Weak.lean`,
  `RealForms`, `TwoHalfSpaces`, `RealScalars`, `WeakTower`). Left as `sorry`: the existence of
  the example in §6.2 (lines 2141–2196, cited from [Badea], `ConvexISP.exists_SA_ltriv_rl`), and
  in Prop. 6.4(b) the probabilistic choice of y with |Re⟨y,uₙ⟩| ≥ δ for all n
  (`ConvexISP.exists_forall_le_abs_re_inner`), so that step is not checked. No error found.

### Errors

1. **Prop. 5.3(c), line 1743: c_step = 18 for the step of [Exp]** — *suspected (citation).* The
   formalized step of the coupled-block construction (`lean/Minimal/`, on which this repository's
   proof rests) gives the constant 24 with the paper's L(t): `ConvexISP.prop_step` is proved with
   c = 24, and c = 18 could not be confirmed (`ConvexISP.prop_step_Exp` is left as a cited
   `sorry`). Harmless, since the paper now says that only c_step ≥ 2 is used
   (`ConvexISP.lem_construction` is proved for every c ≥ 2); it remains to check 18 against
   [Exp, Prop. 5.1(c), Remark 5.11].

No other error was found in §2–§4: every hypothesis is used where the paper says (see below for
the redundant ones); all constants (4C, 2, 1 and 2C, e^{-2t} in Lemma 4.1; the factor e^{Mℓ_j};
(2m²/L)^k; the exponents in Prop. 5.5 with M = 1, ℓ_n = n d_n²) are confirmed by the compiled
proofs, and the real case of Theorem B is covered by the same proof.

### Possible improvements

*Hypotheses that can be dropped*

- Theorem 3.1 (line 630), real case: 0 ∉ σ(A) follows from (P_ℝ); it is needed as a separate
  hypothesis only in the complex case, where σ(A)⁻¹ must be defined.
- Prop. 6.3 (line 2001): the hypotheses y_k ≠ 0 and dim H_ℝ ≥ 2 are not used in the proof.
  Lean: `ConvexISP.realCone_meets_two`.

*Simpler arguments*

- Remark 3.7 (lines 922–933): the topological argument showing that (A_ℂ) fails for every K is
  not needed. Since ix lies in the closed linear span of the orbit but not in its closed convex
  hull, the conclusion of Cor. 3.6(a) fails, so its hypothesis (A_ℂ) fails for every K.
  Lean: `ConvexISP.connectedness_example`.
- Convex Stone–Weierstrass (lines 962–966): Cor. 3.8 and the identity ‖p(A)‖ = max_{K₀}|p| are not
  needed. Applying Cor. 3.6 to A = M_t and x = 1, whose orbit is {tⁿ} and whose closed span is the
  closure of the real polynomials, gives the density directly. Lean:
  `ConvexISP.convex_stone_weierstrass`.
- Lemma 4.7 (Markov, line 1368): Prop. 4.8 only uses derivatives at the endpoint 0 of [0, L]. For these, the
  endpoint inequality |q^{(k)}(1)| ≤ T_m^{(k)}(1)·max|q| (V. Markov; in Mathlib as
  `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`) gives the bound in one
  step, without iterating A. Markov's inequality, and with the better constant
  (2/L)^k ∏_{l<k}(m² − l²)/(2l+1). Lean: `ConvexISP.markov_real`, `ConvexISP.markov`.
- Lemma 5.4 (line 1759): "b_n depends only on the blocks and numbers with m ≤ n" — all uses
  ((T5), (T6), Remark 5.6) depend only on (n, d_n), which would make the statement shorter.
  Lean: `ConvexISP.lem_construction`, `exists_tower_T5_T6`.

*What the formalization confirms about the cited results*

- Theorem 5.2: the first assertion indeed uses only (T1)–(T4) of Definition 5.1 (and only
  D_n ≥ 2); the second follows from (T5) as on lines 1704–1712 (`ConvexISP.Tower.thm_tower_fast`). Note that the tower record of the existing Lean development (`IspMinimal.Tower`) is
  not Definition 5.1 (it keeps consequences of it plus bookkeeping of the construction), so the
  theorem was re-proved for Definition 5.1: `ConvexISP.Tower.thm_tower`.
- Lemma 5.4: the super-decay (T6) can be imposed in the inductive construction exactly in the
  order of choices described (τ_{n+1} first, then D and R, then ε): `ConvexISP.exists_tower_T5_T6`.
