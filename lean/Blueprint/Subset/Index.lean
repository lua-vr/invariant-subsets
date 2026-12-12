import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import VersoBlueprint.RenderModel
import Blueprint.Subset.Bibliography
import Blueprint.Subset.Chapters.Introduction
import Blueprint.Subset.Chapters.Grids
import Blueprint.Subset.Chapters.Separation
import Blueprint.Subset.Chapters.Conversion
import Blueprint.Subset.Chapters.Tower

open Verso.Genre Manual Informal

open Blueprint.Subset.Chapters

open Lean Elab in
/-- `blueprint_render_model%` without the nodes of the `Hyp` modules: the `Subset` modules import
some of them for their lemmas, but they are not statements of the paper. The graph starts from the
remaining nodes (and so still shows the `Hyp` nodes they depend on); the summary is omitted, since
it would count every imported node. -/
elab "subset_render_model%" : term => do
  Environment.reportImportedConflicts
  let state := Environment.informalExt.getState (← getEnv)
  let hyp : NameSet := state.blueprintAttributeLabelsByModule.foldl (init := {}) fun s m cat =>
    if (`Hyp).isPrefixOf m then cat.labels.foldl (fun s l => s.insert l) s else s
  let snapshot ← match ← Realizations.Capture.capture with
    | .ok snapshot => pure snapshot
    | .error issues => throwError m!"Cannot capture Blueprint realization state: {repr issues}"
  let assessments := snapshot.assessmentMap
  let assessmentFor (label : Name) :=
    match assessments.get? label with
    | some assessment => assessment
    | none => snapshot.assessmentFor label
  let nodes := TraversalIndex.Nodes.capture state (some snapshot) (fun label => some (assessmentFor label))
  let roots := (snapshot.registry.nodes.map (·.label)).filter (!hyp.contains ·)
  let graph := Graph.buildModel snapshot roots (groupTitles := state.groups.toArray)
    (assessmentFor := assessmentFor)
  let serialized := (toJson (nodes, graph, ({} : Commands.Summary))).compress
  Term.elabTerm (← `(RenderModel.fromJsonString! $(quote serialized))) none

-- Capturing the render model inspects every node for `sorry`.
set_option maxHeartbeats 0 in
/-- The nodes and dependency graph of this blueprint (see `subset_render_model%`). -/
def Blueprint.Subset.renderModel : RenderModel := subset_render_model%

#doc (Manual) "A Hilbert space counterexample to the invariant subset problem" =>

{include 0 Introduction}
{include 0 Grids}
{include 0 Separation}
{include 0 Conversion}
{include 0 Tower}

{blueprint_bibliography}
{blueprint_graph}
