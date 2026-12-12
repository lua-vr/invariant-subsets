# Ledger of statements

One row per numbered statement of each paper. *Status*: `proved`, `stated (sorry)`, `not started`.
*Fidelity*: `same`, or how the Lean statement differs from the paper and why.
Numbers are those LaTeX produces for the current `.tex` files.
Lean files: `lean/Subset/` (`subset.tex`), `lean/Convex/` (convex paper), `lean/Minimal/`
(coupled-block construction).

## `overleaf/subset.tex` (Badea, Calderaro, Noor, Viana Reis, a Hilbert space counterexample to the invariant subset problem)

Every row below, and every definition of the paper, carries the paper's label as a blueprint tag
on the Lean declaration (`@[blueprint "label"]`); statements and definitions without a `\label` in
the paper have descriptive labels (`thm:hypercyclic`, `cor:B`, `def:sharp-tower`, `def:…`), which
avoid the labels of the Convex blueprint. The definitions are: hypercyclic and cyclic
vectors and operators, universally hypercyclic (`Subset.IsHypercyclicVector`, `IsCyclicVector`,
`IsHypercyclic`, `IsCyclic`, `IsUniversallyHypercyclic`, Hypercyclic.lean); σ_ap, σ_ess
(`Subset.apSpectrum`, SharpLimit.lean; `Subset.essSpectrum`, Spectrum.lean); ‖p‖_𝔻, compression,
truncated shift, block, tests (`Subset.dnorm`, `compression`, `IsTruncShifts`, `IsBlock`, `Tests`,
Defs.lean); constants of a block (`Subset.κ`, `κ'`, GridAux.lean); grid, chain basis, grid
operator, comparison operator (`Subset.Grid`, `Grid.h`, `Grid.S`, `Grid.D`, Grid.lean); boundary
sum (`Subset.Grid.β`, GridLow.lean); tower (`Subset.SharpTower`, SharpTower.lean); limit operator
(`Subset.Tower.IsLimitOp`, LimitOp.lean). 𝒜(T) is Mathlib's `Algebra.elemental ℂ T` and |p|₁ is
`IspMinimal.l1`.

| Statement | Label | Line | Lean declaration | Status | Fidelity |
|---|---|---|---|---|---|
| Theorem A | `thm:hypercyclic` | 145 | `Subset.exists_hypercyclic_operator` (SharpMain.lean) | proved; axioms: propext, Classical.choice, Quot.sound | same; ℓ² = `lp (fun _ : ℕ => ℂ) 2` (indexed from 0); strong-* convergence as strong convergence of T^{k_j} and of (T*)^{k_j} |
| Corollary B | `cor:B` | 178 | `Subset.exists_universallyHypercyclic` (SharpMain.lean) | proved; standard axioms only | same |
| Lemma 2.1 (The action on the coordinates) | `lem:coordinates` | 436 | `Subset.Grid.coordinates` = `coordinates_a`, `coordinates_b` (Grid.lean) | proved | same. E = `EuclideanSpace ℂ (Fin r_* × Fin c)`; J_r is given by an orthonormal basis of K; the conditions of §2.b are `Grid.Valid`, imposed for all r |
| Lemma 2.2 (Low powers) | `lem:low-power` | 515 | `Subset.Grid.Low.low_power` (GridLow.lean); hypotheses `Grid.Low τ δ η`, B = `lowB t τ`; (2.7) `Grid.eq_rank` | proved | same; (2.7) also with the trace norm |
| Proposition 3.1 (Two-ended separation) | `prop:sep-step` | 624 | `Subset.separation` (Separation.lean); steps in SepGrid, SepPow, SepSplit, SepReach | proved | same ("J±K reduce D, DJ± = J±t" as DJ = Jt and D*J = Jt*) |
| Proposition 4.1 (Polynomial conversion) | `prop:conversion` | 1030 | `Subset.conversion` (Conversion.lean), output record `Subset.IsConversion`; grid in ConvProp.lean | proved | same; (4.2) `eq:qF` by the paper's compression argument, with the N-th roots of unity (discrete Parseval identity) in place of H² (`Subset.norm_aeval_truncShift_le`, ConvQF.lean); (4.8) proved with the bound mγρ^{d′}(1+\|q\|₁)/Γ for the recursion heads (REVIEW) |
| Proposition 4.2 (Sharp conversion) | `prop:sharp` | 1232 | `Subset.sharp_conversion` (Conversion.lean) | proved | same; "arising from a conversion grid" as the record of ConvProp.lean; the lower bound for every such grid |
| Remark 4.3 | `rem:theta-one` | 1271 | `Subset.conversion_theta_one` (Conversion.lean) | proved | same |
| Lemma 5.1 (Tests across a conversion step) | `lem:conv-split` | 1300 | `Subset.IsConversion.conv_split` (Conversion.lean) | proved | same |
| Lemma 5.2 (Properties of the steps) | `lem:steps` | 1480 | `Subset.exists_sharpTower` (SharpTower.lean); the tower is `Subset.SharpTower`, (T1)–(T6) are its fields and those of `Subset.Tower`; construction `Subset.SharpConstruction` | proved | same; τ, the targets q_n and upper bounds for η_{n+1} are inputs, as in §5.b |
| Proposition 5.3 (The limit operator and transfer) | `prop:limit` | 1590 | `Subset.Tower.limit_transfer` (SharpLimit.lean) | proved | same; the embeddings ι_n are any compatible isometries with dense union (`IspMinimal.IsEmbed`) |
| Lemma 5.4 (Averaging over paths) | `lem:paths` | 1688 | `Subset.Tower.paths` (SharpLimit.lean) | proved | same |
| Proposition 5.5 (Universal cyclicity) | `prop:universal-cyclicity` | 1765 | `Subset.Tower.IsLimitOp.universally_cyclic` (SharpLimit.lean) | proved | same, with `IsCyclicVector` |
| Proposition 5.6 | `prop:conv-level` | 1879 | `Subset.SharpTower.conv_level` (SharpLimit.lean) | proved | same |
| Proposition 5.7 | `prop:tower-spectrum` | 1926 | `Subset.SharpTower.spectrum_eq` (SharpLimit.lean) | proved | same statement; the approximate eigenvectors are the paper's x_n at the conversion levels n = 3j + 2, with the uniform bound ‖(D_{n+1} − ζ)v_n‖ ≤ 1/√d_n in place of the case distinction \|ζ\| < 1, \|ζ\| = 1 (`GapShift.approx_eigen_one`, `SharpTower.approx_eigen`) |

## `convex/convex-ISP-05.tex` (Badea, Calderaro, Noor, Viana Reis)

| Statement | Label | Line | Lean declaration | Status | Fidelity |
|---|---|---|---|---|---|
| Theorem A (Convex sets away from the unit circle) | `thm:A` | 221 | `ConvexISP.theoremA_complex_a`, `theoremA_complex_b`, `theoremA_real_a`, `theoremA_real_b`, `theoremA_real_a_cyclic` (Convex/TheoremA.lean) | proved | same; stated separately over ℂ and ℝ; real case via complexification `Cx X := ℂ →L[ℝ] X` (paper's norm), σ(A) := spectrum of the complexification |
| Theorem B (Entire functions along half-lines) | `thm:B` | 357 | `ConvexISP.thmB` (Convex/TheoremB.lean) | proved | same; "T ∈ SA(X) or T satisfies (∗)" as `SA T ∨ PowStar T` (dim X ≥ 2 as 2 ≤ Module.rank; unbounded as ¬∃ C) |
| Corollary B.1 (Complex scalars) | `cor:B1` | 375 | `ConvexISP.corB1`, `corB1_condIII`, `corB1_adj`, `corB1_adjoint` (Convex/TheoremB.lean) | proved | same, with `SA T ∨ PowStar T` (λ ∉ ℝ as im λ ≠ 0; reflexive as surjectivity of the canonical embedding) |
| Corollary B.2 (Real scalars) | `cor:B2` | 385 | `ConvexISP.corB2`, `corB2_condIII` (Convex/TheoremB.lean) | proved | same, with `SA T ∨ PowStar T` |
| (T6) super-decay | `` | 430 | `ConvexISP.Tower.T6` | definition | same |
| Theorem C (Towers with super-decay) | `thm:C` | 440 | `ConvexISP.Tower.thmC_a`, `thmC_b`, `thmC_b_iff` (Convex/TheoremC.lean) | proved (a) and (b), only standard axioms | same; (b) takes a real tower (`Tower.RealStr`, Definition 5.1) as hypothesis |
| Lemma 2.1 | `lem:convex-basic` | 539 | `ConvexISP.convex_basic` (TFAE), `convex_basic_i_ii/_ii_iii/_iii_i` (Convex/Basic.lean) | proved | same; completeness not used |
| Lemma 2.2 | `lem:necessary` | 567 | `ConvexISP.necessary_a`, `necessary_a_eigen`, `necessary_b`, `necessary_b_radius`, `necessary_c`, `necessary_c_hilbert` (Convex/Basic.lean) | proved | same, except that dim X ≥ 2 is assumed only where it is used (no eigenvalue: rank ≥ 2; r(S) ≥ 1: X ≠ 0); stronger than the paper |
| Rotation example (after Lemma 2.2) | `` | 598 | `ConvexISP.rotation_example`, `rot2` (Convex/Basic.lean) | proved | ℝ² identified with ℂ, S = multiplication by 2i; (C_triv) proved through (III) and S² = −4 |
| Remark 2.3 (Restriction of scalars) | `rem:realification` | 605 | `ConvexISP.realification`; `ctriv_real_iff`, `ltriv_rl_of_ctriv`, `IsRealStr.nontrivialClosedInvariant` (Convex/RealScalars.lean) | proved | same |
| Theorem 3.1 | `thm:half-bounded` | 628 | `ConvexISP.half_bounded_complex_a/_a'/_b/_b'`, `half_bounded_real_a/_b` (Convex/HalfBounded.lean) | proved | same, split ℝ/ℂ; the end of the proof (cases (a), (b)) is one argument, as in the paper |
| Lemma 3.2 (Half-planes) | `lem:half-plane` | 660 | `ConvexISP.half_plane`, `half_plane_upper`, `half_plane_lower` (Convex/Pringsheim.lean) | proved | same; "in particular" stated for a compact set σ in place of σ(A) |
| Lemma 3.3 (Pringsheim) | `lem:pringsheim` | 712 | `ConvexISP.pringsheim` (Convex/Pringsheim.lean) | proved | same (radius of `ofScalars ℂ c` equals R) |
| Lemma 3.4 | `lem:pringsheim-use` | 743 | `ConvexISP.pringsheim_use` (Convex/Pringsheim.lean) | proved | same |
| Lemma 3.5 | `lem:topology` | 768 | `ConvexISP.topology` (Convex/Pringsheim.lean) | proved | same |
| Corollary 3.6 | `cor:hull` | 857 | `ConvexISP.hull_complex_a/_b`, `hull_real_a/_b` (Convex/TheoremA.lean) | proved | same; closed convex cone = closure of the ℝ≥0-span of the orbit |
| Remark 3.7 (The connectedness condition) | `rem:annulus` | 903 | `ConvexISP.connectedness_example`; operator `opΓ`, `spectrum_opΓ`, functional `ψΓ` (Convex/TheoremA.lean) | proved | same example (A = M_z ⊕ (−4i) on C(Γ) ⊕ ℂ, x = (1,1)); the failure of the conclusion of Cor. 3.6(a) for every K is derived by contraposition from Cor. 3.6(a) itself (iI·x lies in the closed span but not in the closed convex hull), not by the topological argument of the remark |
| Corollary 3.8 (An operator-norm version) | `cor:norm` | 935 | `ConvexISP.norm_hull` = `norm_hull_complex`, `norm_hull_real`; left multiplication `lmul`, `σℝ_lmul_subset`, `Cx.lmulCx` (Convex/TheoremA.lean) | proved | same; Theorem A applied to left multiplication on B(X) with x = I. The second assertion is stated under the hypotheses of Theorem A |
| Convex Stone–Weierstrass (after Cor. 3.8) | `` | 962 | `ConvexISP.convex_stone_weierstrass` (Convex/TheoremA.lean) | proved | K₀ ⊂ (−∞,−1) compact; density of conv{tⁿ} in C(K₀,ℝ); proved by Theorem A for multiplication by t on C(K₀,ℝ), orbit of 1 (not via the operator norm) |
| Corollary 3.9 (Translates of quasinilpotent operators) | `cor:translate` | 984 | `ConvexISP.translate_complex`, `translate_complex_convexCyclic`, `translate_complex_norm`, `translate_real*` (Convex/Translates.lean) | proved | same |
| Corollary 3.10 (A reformulation of the invariant subspace problem) | `cor:affine` | 1015 | `ConvexISP.affine_complex`, `affine_real` (Convex/Translates.lean) | proved | same (c > r(B)+1 in `ENNReal`) |
| Theorem 3.11 (Closed additive invariant sets) | `thm:additive` | 1047 | `ConvexISP.additive`, `exists_nat_poly_lt_one`, `exists_simultaneous_approx` (Convex/Additive.lean) | proved | same (λ ∉ ℝ as im λ ≠ 0; F + F ⊂ F as pointwise `F + F ⊆ F`) |
| Lemma 4.1 (Poisson averaging) | `lem:poisson` | 1176 | `ConvexISP.poisson_a`, `poisson_b` (Convex/Poisson.lean); (4.1) `norm_F_le`, (4.2) `hasSum_poisson` | proved | same (θ ∈ ℝ∖πℤ as ∀ k : ℤ, θ ≠ kπ; sup < ∞ as ∃ C) |
| Definition 4.4 (SA) | `def:SA` | 1272 | `ConvexISP.IsSAData`, `ConvexISP.SA` (Convex/SA.lean) | definition | same, except that j ranges over ℕ instead of j ≥ 1; M existential |
| Lemma 4.5 | `lem:SA-qn` | 1283 | `ConvexISP.IsSAData.lemma_a`, `SA.quasinilpotent`, `SA.smul_conj` (Convex/SA.lean) | proved | same |
| Condition (∗) | `eq:star` | — | `ConvexISP.PowStar` (Convex/SA.lean) | definition | liminf of d² ‖T^d‖^{1/d} taken in ℝ≥0∞ |
| Lemma 4.6 | `lem:star` | 1325 | `ConvexISP.powStar_lemma`; (a) `PowStar.quasinilpotent`, (b) `SA.powStar`, (c) `invCubeShift`, `powStar_invCubeShift`, `not_sa_invCubeShift` (Convex/SA.lean) | proved | same; in (c) the shift is indexed from 0 (We_k = (k+1)^{−3}e_{k+1} on ℓ²(ℕ)) |
| Lemma 4.7 (Markov's inequality) | `lem:markov` | 1368 | `ConvexISP.markov` (Convex/Markov.lean) | proved | same statement (max over [0,L] as sSup); proof via Mathlib’s Chebyshev extremal property at the endpoint, not by iterating A. Markov’s inequality |
| Proposition 4.8 | `prop:markov` | 1391 | `ConvexISP.prop_markov`; shared Markov step `norm_le_of_taylor_bound` (Convex/TheoremB.lean) | proved | same (generic over RCLike 𝕜) |
| Proposition 4.9 | `prop:markov-star` | 1425 | `ConvexISP.prop_markov_star`, `norm_apply_exp_sub_taylor_le` (Convex/TheoremB.lean) | proved | same; the nilpotent case is proved by Markov's inequality with L → ∞ |
| D_λ and its description (before Thm. 4.10) | `` | 1516 | `ConvexISP.powHull`, `isCompact_powHull`, `powHull_neg_one`, `powHull_of_pow_eq_one`, `powHull_exp_of_irrational` (Convex/TheoremB.lean) | proved | D_λ defined for λ ∈ 𝕜 (ℝ or ℂ); root of unity case as the closed convex hull of the m powers |
| Theorem 4.10 (Orbit hulls on the unit circle) | `thm:hull` | 1522 | `ConvexISP.orbit_hull_theorem`; (4.6) `orbit_hull` (`eq:hull`) = `orbit_hull_complex`, `orbit_hull_real`; second assertion `orbit_hull_norm_complex/_real`; Hahn–Banach core `closedConvexHull_orbit_eq`; Y_x as `orbitTail` (Convex/TheoremB.lean) | proved | same; real case written with S = (−1)·(I + wT) |
| Remark after Theorem 4.10 (Condition (II)) | `` | 1538 | `ConvexISP.condII_of_orbit_hull_complex`, `condII_of_orbit_hull_real` (Convex/TheoremB.lean) | proved | same |
| Definition 5.1 (tower, (T1)–(T4)) | `def:tower` | 1631 | `ConvexISP.Tower` (Convex/Tower.lean), `Tower.T5`, `Tower.T6`, `Tower.limitOp`, `Tower.hat` (amplification) | definition | K_n = K_{n−1}^{D_n} as an isometric isomorphism `slots`; "for n ≥ 1" written with n+1; Σ_{m>n}Γ_m ≤ μ_n/4 as a bound on all partial sums. Not `IspMinimal.Tower` (which keeps only consequences of Def. 5.1 plus bookkeeping of the construction) |
| Theorem 5.2 (The tower theorem) | `thm:tower` | 1698 | `ConvexISP.Tower.thm_tower`, `Tower.thm_tower_fast` (Convex/TowerThm.lean, TowerFibers.lean) | proved | same (first assertion cited in the paper, re-proved here for Definition 5.1 towers by re-running `Minimal/Tower.lean`; second assertion from (5.1) and (T5), as in the paper) |
| Proposition 5.3 (The step) | `prop:step` | 1723 | `ConvexISP.prop_step` (c_step = 24, proved); `prop_step_Exp` (c_step = 18) and `prop_step_real` (real step, c_step = 7) (Convex/TowerStep.lean, TowerReal.lean): cited, not formalized | proved with c_step = 24 (`prop_step`); stated (sorry), cited, not formalized: c_step = 18 (`prop_step_Exp`, [Exp, Prop. 5.1(c) and Remark 5.11]) and the real step (`prop_step_real`, [Badea, Prop. 3.2]). Reason: the proofs are in other papers ([Exp] = Badea, coupled-block construction explained; [Badea] = quasinilpotent and quasidiagonal operators on real and complex spaces) which are not in this repository; the paper only cites them. The paper uses only c_step ≥ 2 | same statement except the constant (24 instead of 18) |
| Lemma 5.4 (Construction of towers) | `lem:construction` | 1757 | `ConvexISP.lem_construction`, `exists_tower_T5_T6` (Convex/TowerConstruction.lean); real: `lem_construction_real` (proved), `exists_real_tower_T5_T6` (Convex/TowerRealConstruction.lean) | proved (complex and the real construction lemma); real tower existence proved modulo the cited real step `prop_step_real`. Reason: the proofs are in other papers ([Exp] = Badea, coupled-block construction explained; [Badea] = quasinilpotent and quasidiagonal operators on real and complex spaces) which are not in this repository; the paper only cites them. | same for any c_step ≥ 2; bounds b_n with 2d_n + 1 in place of 2d_n (so b_0 = 1/(2d_0 + 1) instead of 1/(2d_0)) |
| Proposition 5.5 | `prop:tower-SA` | 1824 | `ConvexISP.Tower.prop_tower_SA`, `prop_tower_quasinilpotent`, `prop_tower_Ltriv` (Convex/TowerSA.lean); real: `RealStr.prop_tower_SA`, `RealStr.isRealForm_HR`, `RealStr.prop_tower_Qtriv` (Convex/TowerReal.lean) | proved | same |
| Lemma 6.1 | `` | 1923 | `ConvexISP.lemma_R_a`, `lemma_R_b` (TFAE) (Convex/Weak.lean) | proved | same (weak topology via `WeakSpace ℂ H`; H ≠ {0} kept, unused) |
| Proposition 6.2 (Real structures) | `prop:real-forms` | 1951 | `ConvexISP.realCone_weaklyClosed`, `realCone_nontrivial`, `realCone_invariant`, `threeHalfSpaces_nonempty`, `realCone_disjoint_threeHalfSpaces`, `not_hasR_three`, `not_forall_weaklyHypercyclic` (Convex/RealForms.lean); for towers `Tower.RealStr.weak` (Convex/WeakTower.lean) | proved (including the tower application `Tower.RealStr.weak`, standard axioms only) | same; H = H_ℝ ⊕ iH_ℝ encoded as a real submodule `HR` with `IsRealStr HR` |
| Proposition 6.3 (Two half-spaces) | `prop:R2` | 2001 | `ConvexISP.realCone_meets_two`, `exists_eq_smul_add_smul` (Convex/TwoHalfSpaces.lean) | proved | same; y_k ≠ 0 and dim H_ℝ ≥ 2 not needed |
| Proposition 6.4 (Obstructions to (R_2)) | `prop:R2-obstr` | 2028 | `ConvexISP.R2_obstructions`; (a) `not_hasR_two_of_root`; (b) `not_hasR_two_of_inv`, `exists_strip_of_inv`, `exists_forall_le_abs_re_inner` (Convex/TwoHalfSpaces.lean) | (a) proved; (b) proved modulo `exists_forall_le_abs_re_inner` (stated (sorry): the probabilistic choice of y with \|Re⟨y,uₙ⟩\| ≥ δ for all n) | same; (b) with r(S⁻¹) < 1 as `gelfandRadius` of the inverse unit |
| Proposition 6.5 | `prop:negative` | 2112 | `ConvexISP.prop_negative` (Convex/RealScalars.lean); existence of an example `exists_SA_ltriv_rl` (stated (sorry): cited [Badea, Thm B], not formalized), with the last step `ltriv_rl_of_real_polys` (proved) | proved; the existence of an example (§6.b, `exists_SA_ltriv_rl`) is stated (sorry), cited, not formalized: it is the tower of [Badea, Theorem B]. Reason: the proofs are in other papers ([Exp] = Badea, coupled-block construction explained; [Badea] = quasinilpotent and quasidiagonal operators on real and complex spaces) which are not in this repository; the paper only cites them. | same; λ ∉ [1,∞) as ¬(im λ = 0 ∧ 1 ≤ re λ) |
