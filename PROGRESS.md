# Handover note

(Session of 2026-12-08/09, unattended. Read this, `STATEMENTS.md`, `REVIEW.md`, `git log`.)

## Layout and decisions
- `lean/Hyp/` is kept unchanged: it is the Appendix-A route (affine criterion, growth factor 4) and
  `Solution.lean` depends on it. The main text of `subset.tex` is formalized in a NEW library
  `lean/Subset/` (namespace `Subset`), the convex paper in `lean/Convex/`. Both are registered in
  `lean/lakefile.toml` (globs `Subset.+`, `Convex.+`), so every file in those directories must
  compile for `lake build` to pass.
- `Subset/Defs.lean`: `IsBlock t e` (block (K,t,e), d = finrank), `dnorm` (‖p‖_𝔻), `Tests t θ`
  (𝒯_θ), `IsTruncShifts` (orthogonal sum of truncated shifts on Mᗮ), `traceNorm` (trace norm
  DEFINED as nuclear norm = inf of Σ‖u_i‖‖y_i‖ over rank-one decompositions; equality with the sum
  of singular numbers is not formalized; Mathlib has no Schatten norms). |p|₁ is `IspMinimal.l1`.
- Numbering: the brief's "Prop. 4.3–4.5, Cor. 4.6" are Prop. 5.4–5.6, Cor. 5.7 of the current
  `subset.tex`; the ledger uses the current numbers plus labels and lines.
- A `Tower` (Subset/Tower.lean) is the abstract structure with (T1)–(T6) as fields, in the
  generality of Remark 5.3 (numbers η', Π); the paper's Lemma 5.2 becomes the existence theorem.
- Props 3.1 / 4.1 are stated abstractly as structures `SepOut`, `ConvOut` (Subset/StepSpec.lean)
  with existence theorems in `Subset/SepStep.lean`, `Subset/ConvStep.lean`.

## How the work is organized
- Subagents ("workers") each own some files; rules in `.agent/WORKERS.md`; Lean is run through
  `.agent/lk` (at most 3 Lean processes). Workers do not commit; the orchestrator runs
  `lake build` and commits when it passes.
- After a section is done, a fresh subagent does the fidelity pass (paper vs Lean statements).

## State (updated 2026-12-09, end of the session)
- **subset.tex**: everything formalized and proved without `sorry`, standard axioms only:
  §2–§9, Appendix A (Lemma A.1, Prop. A.2, Theorem A.3 for one operator `exists_old_exact_all`,
  Prop. A.5 `single_fan`), Theorem A, Theorems 1.1, 1.2 (`Subset.main_structure`: one operator),
  1.3 (`thmReal`, `thmRealV`). Gaps of Mathlib filled locally: trace norm of infinite-rank operators
  (`TraceNorm.lean`), the commutator-ideal/character step without a quotient C*-algebra
  (`CommQuot.lean`), *-homomorphisms from C*(F_k) (`CstarHom.lean`, `CstarGen.lean`).
- **convex-ISP-05.tex**: complete except three cited results of other papers, kept as `sorry`
  with reasons in the ledger: `prop_step_Exp` (Prop 5.3 with c = 18, [Exp]; proved with c = 24,
  which is all the paper needs), `prop_step_real` ([Badea, Prop. 3.2]), `exists_SA_ltriv_rl`
  (example of §6.b, [Badea, Thm B]).
- Fidelity passes: every section of both papers, plus the introduction of subset.tex as assembled.
  Reports in `.agent/reports/fidelity-*.md`; their paper findings are in `REVIEW.md`.
- Possible next steps: formalize the cited real step from [Badea] once that paper is available;
  `lean/Hyp/` (used by `Solution.lean`) could be rebased on `Subset/` but is left unchanged.
- Helper scripts: `.agent/ckpt.sh MSG` (full build, commit lean/ if it passes),
  `.agent/bt.sh`, `.agent/waitfinal.sh`, `.agent/led.py` (ledger rows).

## Pitfalls
- Never run two `lake build` at once; memory ~8 GB. Workers use `.agent/lk` (3 slots).
- `lake build` builds every file in Subset/ and Convex/ (globs), including workers' in-progress
  files: a failing build may only mean a worker is mid-edit.
