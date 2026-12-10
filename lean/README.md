# A bounded operator on $\ell^2$ with no non-trivial closed invariant subset

There is a bounded linear operator $T$ on the Hilbert space $\ell^2 = \ell^2(\mathbb{N}, \mathbb{C})$ such that the orbit $\lbrace T^n x : n \ge 0 \rbrace$ of every non-zero vector $x$ is dense. Equivalently, the only closed subsets $C \subseteq \ell^2$ with $T(C) \subseteq C$ are $\emptyset$, $\lbrace 0 \rbrace$ and $\ell^2$. So the *invariant subset problem* for separable infinite-dimensional complex Hilbert space has a negative answer.

The proof builds on the counterexample to the invariant subspace problem on $\ell^2$ ([hexagon:2612.00240](https://hexagonmath.org/2612.00240v1), formalized in [anthropics/formal-math, `isp-hilbert-spaces/`](https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces)) and on the Read-type constructions of Grivaux and Roginskaya ([arXiv:1301.6143](https://arxiv.org/abs/1301.6143)). An exposition of the proof is in [`paper/paper.tex`](../paper/paper.tex). Work on understanding and presenting the proof and on cleaning up the Lean formalization is ongoing, and the proof may still change.

## Statement

[Statement.lean](Statement.lean) imports only Mathlib and defines:

- `AllHypercyclic`: some bounded operator $T$ on $\ell^2$ has a dense orbit at every non-zero vector;
- `OnL2`: some bounded operator $T$ on $\ell^2$ has no closed invariant subset other than $\emptyset$, $\lbrace 0 \rbrace$ and $\ell^2$.

[Challenge.lean](Challenge.lean) states `allHypercyclic` and `onL2` with `sorry`; [Solution.lean](Solution.lean) proves them.

## Build and check

With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get
    lake build

To check that `Solution.lean` proves the statements of `Challenge.lean` using only the axioms permitted in [comparator.json](comparator.json), run Lean's built-in Comparator in a fresh checkout of this folder, without a `.lake` directory, on Linux with [bubblewrap](https://github.com/containers/bubblewrap) installed:

    lake comparator

It builds the solution in a sandbox, compares the statements and replays the proofs in Lean's kernel and in nanoda; `lake comparator --help` lists the assumptions under which its verdict holds.

## Files

`Minimal/` is the development of `isp-hilbert-spaces/`, ported to v4.37.0-rc2 and the Lean module system (see NOTICE). The rest of the proof is in `Hyp/`.

`Hyp/` and `Solution.lean` are not modules: they import [verso-blueprint](https://github.com/leanprover/verso-blueprint) v4.37.0, which is not a module.

## Blueprint

There are two blueprints:

    lake exe blueprint-hyp      # writes _out/hyp/html-multi/
    lake exe blueprint-convex   # writes _out/convex/html-multi/

The statements and their informal descriptions are the `@[blueprint]` docstrings in `Hyp/` and `Solution.lean`, respectively in `Convex/`; the chapters in `Blueprint/Hyp/Chapters/` and `Blueprint/Convex/Chapters/` connect them with prose. Each blueprint has its own executable, since the dependency graph contains every `@[blueprint]` node the executable imports.

Pushes to the `blueprint` branch publish the Hyp blueprint at <https://invariant-subsets.pages.dev/> and the Convex blueprint at <https://invariant-subsets.pages.dev/convex/> (`.github/workflows/blueprint-pages.yml`); pull requests get preview deployments.

## License

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
