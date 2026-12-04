# A bounded operator on ℓ² with no non-trivial closed invariant subset

There is a bounded linear operator T on the Hilbert space ℓ² = ℓ²(ℕ, ℂ) such that the orbit {Tⁿx : n ≥ 0} of every non-zero vector x is dense. Equivalently, the only closed subsets C ⊆ ℓ² with T(C) ⊆ C are ∅, {0} and ℓ². So the *invariant subset problem* for separable infinite-dimensional complex Hilbert space has a negative answer. Since a closed subspace is a closed subset, this strengthens the negative answer to the invariant subspace problem in [anthropics/formal-math, `isp-hilbert-spaces/`](https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces), whose development this project contains and builds on.

The Lean code in `Hyp/` was written by Claude (Anthropic). There is no accompanying paper. The mathematics has not been reviewed by a human expert; only the statement files are short enough to be read by hand, and the proofs are checked by Lean and, in the Comparator run, by the independent kernel nanoda.

## Read the statement

[HypStatement.lean](HypStatement.lean) imports only Mathlib and defines:

- `AllHypercyclic`: some `T : ℓ² →L[ℂ] ℓ²` has a dense orbit at every non-zero vector;
- `OnL2`: some `T : ℓ² →L[ℂ] ℓ²` has no closed invariant subset other than `∅`, `{0}` and `ℓ²`;
- `ISubsetP`: the invariant subset problem as usually posed, for every separable infinite-dimensional complex Hilbert space;
- `HilbertSpaceForm`: the existential form over such a space.

[HypChallenge.lean](HypChallenge.lean) states `allHypercyclic`, `onL2`, `not_ISubsetP` and `hilbert_space_form` with `sorry`. [HypSolution.lean](HypSolution.lean) proves them from [Hyp/Main.lean](Hyp/Main.lean).

## Check the proofs

With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get
    lake build
    lake env lean scripts/HypPrintAxioms.lean

The build prints `sorry` warnings from `HypChallenge.lean` and `Challenge.lean` only; these state the theorems without proof for Comparator. The last command should name no axiom other than `propext`, `Classical.choice` and `Quot.sound`.

The full check runs [leanprover/comparator](https://github.com/leanprover/comparator) with nanoda on [comparator.json](comparator.json) (the Palomar submission). [comparator-isp.json](comparator-isp.json) is the configuration of the included invariant subspace development and is not part of the submission.

Versions: Lean 4.37.0-rc2 (`leanprover/lean4:v4.37.0-rc2`), Mathlib tag v4.37.0-rc2, with the pins in `lake-manifest.json`. All library files use the Lean module system.

## Structure of the proof

| part | files |
|---|---|
| Hypercyclicity criterion: if every non-zero vector is cyclic and every orbit closure is invariant under `a + bT` for `\|a\| + \|b\| ≤ 2`, then every non-zero vector is hypercyclic | `Hyp/Criterion.lean` |
| Polynomial estimates (ℓ¹ norms of coefficients, perturbation lemma) | `Hyp/Poly.lean` |
| Generalized tower: an abstract record of the construction (blocks `T_n` with `‖T_n‖ ≤ 3`, classes of admissible polynomials, Split, Reach every third level, conversion steps) | `Hyp/GTower.lean` |
| Fibers, Splitting, limit operator, cyclicity, conversion and dense orbits for any generalized tower | `Hyp/GFibers.lean`, `Hyp/GLimitOp.lean`, `Hyp/GLimit.lean` |
| Row systems: the common finite-dimensional framework of the step constructions | `Hyp/Tools.lean`, `Hyp/RowSys.lean`, `Hyp/RowLow.lean` |
| Two-ended step (A-step): two copies of the previous block, a power `S^P` acting as `λ(t_F − t_0)` | `Hyp/AStepRows.lean`, `Hyp/AStep.lean` |
| Conversion step (C-step): a bounded power `S^c` acting on the copy as `α + βt` | `Hyp/CStepRows.lean`, `Hyp/CStepPow.lean`, `Hyp/CStep.lean` |
| From step outputs to tower data (Split, quantitative Reach) | `Hyp/StepSpec.lean`, `Hyp/StepAux.lean`, `Hyp/Step.lean` |
| The recursion: a generalized tower exists | `Hyp/Construction.lean` |
| Main theorems | `Hyp/Main.lean`, `HypSolution.lean` |

The cyclicity part follows the invariant subspace construction (Fibers / Splitting / Limit, adapted from `Minimal/`). The new ingredient is the conversion step. At levels `n ≡ 2 (mod 3)` a power `T^{c_n}` with `‖T^{c_n}‖ ≤ 31` acts on the embedded level `n` almost as `a_n + b_n T`, where `(a_n, b_n)` runs through a sequence dense in `{|a| + |b| ≤ 2}`. In the limit, every orbit closure is then invariant under all `a + bT`, and the criterion applies.

`Minimal/`, `Statement.lean`, `Challenge.lean`, `Solution.lean` and `scripts/PrintAxioms.lean` are the development of `isp-hilbert-spaces/` in anthropics/formal-math, ported from v4.34.1 to v4.37.0-rc2 and to the module system (see NOTICE). `Hyp/` imports `Minimal/` for blocks, slots, the embedding into ℓ² and the facts that ℓ² is separable and infinite-dimensional.

## License

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
