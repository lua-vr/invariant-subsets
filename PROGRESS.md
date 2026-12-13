# Handover note

(Read this, `STATEMENTS.md`, `REVIEW.md`, `jj log`.)

## Layout and decisions
- `lean/Hyp/` is kept unchanged: `Solution.lean` depends on it. `overleaf/subset.tex` is formalized
  in the library `lean/Subset/` (namespace `Subset`), the convex paper in `lean/Convex/`. Both are
  registered in `lean/lakefile.toml` (globs `Subset.+`, `Convex.+`), so every file in those
  directories must compile for `lake build` to pass.
- `Subset/Defs.lean`: `IsBlock t e` (block (K,t,e), d = finrank), `dnorm` (‖p‖_𝔻), `Tests t θ`
  (𝒯_θ), `IsTruncShifts` (orthogonal sum of truncated shifts on Mᗮ). |p|₁ is `IspMinimal.l1`.
- Numbering: the ledger uses the numbers LaTeX produces for the current `subset.tex`, plus labels
  and lines.
- A `Tower` (Subset/Tower.lean) is the abstract structure with (T1)–(T6) of Lemma 5.2 as fields,
  in a slightly greater generality (numbers η', Π); the towers of the paper are `SharpTower`
  (SharpTower.lean), and Lemma 5.2 is the existence theorem `exists_sharpTower`.

## State (updated 2026-12-13)
- **subset.tex**: every numbered statement, Theorem A and Corollary B formalized and proved without
  `sorry`, standard axioms only; each declaration carries the paper's label as a blueprint tag.
  The declarations of an earlier draft of the paper were removed.
- **convex-ISP-05.tex**: complete except three cited results of other papers, kept as `sorry`
  with reasons in the ledger: `prop_step_Exp` (Prop 5.3 with c = 18, [Exp]; proved with c = 24,
  which is all the paper needs), `prop_step_real` ([Badea, Prop. 3.2]), `exists_SA_ltriv_rl`
  (example of §6.b, [Badea, Thm B]).
- Possible next steps: formalize the cited real step from [Badea] once that paper is available;
  `lean/Hyp/` (used by `Solution.lean`) could be rebased on `Subset/` but is left unchanged.

## Pitfalls
- Never run two `lake build` at once; memory ~8 GB.
- `lake build` builds every file in Subset/ and Convex/ (globs).
