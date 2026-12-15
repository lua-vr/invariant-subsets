import VersoManual
import VersoBlueprint
import Blueprint.PaperEnv

/-!
Project-local Verso block commands for the blueprint.
-/

open Lean
open Verso Doc Elab ArgParse

namespace Blueprint

/-- Options for {lit}`blueprint_decl`: like {lit}`blueprint_node`, but selecting the node by
declaration name rather than by label. -/
structure BlueprintDeclConfig where
  decl : Name
  facet : Option String := none
  compact : Bool := false
  showHeader : Bool := true
  siteBase : Option String := none

meta instance : FromArgs BlueprintDeclConfig DocElabM where
  fromArgs :=
    BlueprintDeclConfig.mk <$>
      .positional `decl .resolvedName <*>
      .named `facet .string true <*>
      .flag `compact false <*>
      .flag `header true <*>
      .named `siteBase .string true

/-- The label of the Blueprint node attached to {lit}`decl`. Labels are single-component names, so
the match below recovers their string spelling. -/
meta def labelForDecl (decl : Name) : DocElabM String := do
  match ← Informal.Environment.labelsForLeanDecl decl.eraseMacroScopes with
  | #[.str .anonymous label] => return label
  | #[] =>
    throwError "No Blueprint node is attached to '{decl}'; is the '@[blueprint]' attribute missing?"
  | labels =>
    throwError "'{decl}' takes part in several Blueprint nodes: \
      {labels}; select one with 'blueprint_node'"

/-- Gives the occurrence a number of the form {lit}`4.2`, which the titles in the dependency graph
and the related-node panels then show. Other numbers, such as {lit}`A`, are not representable and
leave the occurrence unchanged. -/
meta def withPaperNumber (occurrence : Informal.BlockOccurrence) (number : String) :
    Informal.BlockOccurrence := Id.run do
  let [sectionNumber, count] := number.splitOn "." | return occurrence
  let some count := count.toNat? | return occurrence
  return { occurrence with
    count
    partPrefix := some sectionNumber
    numberingMode := .sub
    subNumberingCounter := .document
    -- Counts are shifted by the automatically numbered nodes placed in the same source file.
    sourceLocation := .unavailable "numbered as in the paper" }

-- Wraps the Blueprint node of a remark; `StylePatches` corrects its caption.
open Verso.Genre.Manual in
block_extension Block.remark where
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ contents => contents.mapM goB
  toHtml := some fun _ goB _ _ contents => do
    return .element "div" #[("class", "paper_remark")] (← contents.mapM goB)

end Blueprint

open Blueprint in
/--
Render the Blueprint node of a Lean declaration: {lit}`{blueprint_decl Subset.Tower}`.

The identifier is resolved against the ambient {lit}`open` declarations and the current namespace.
The heading shows the number given by {lit}`paper_env`, if any. Accepts the options of
{lit}`blueprint_node` except {lit}`displayLabel`.
-/
@[block_command]
meta def blueprint_decl : BlockCommandOf BlueprintDeclConfig
  | cfg => do
    Informal.Environment.reportImportedConflicts
    let paperEnv? := paperEnvAttr.getParam? (← getEnv) cfg.decl
    let (placement, body) ← Informal.Graft.elaboratePlacement {
      label := ← labelForDecl cfg.decl
      facet := cfg.facet
      -- The empty label hides the automatic number of a node without a number in the paper.
      displayLabel := some <| paperEnv?.elim "" (·.number)
      compact := cfg.compact
      showHeader := cfg.showHeader
      siteBase := cfg.siteBase
    }
    let statement := match paperEnv? with
      | some paperEnv => placement.statement.map (withPaperNumber · paperEnv.number)
      | none => placement.statement
    let node ← ``(Verso.Doc.Block.other
      (Informal.Graft.Block.blueprintGraftNode $(quote { placement with statement }))
      #[$body,*])
    if paperEnv?.any (·.kind.isNone) then
      ``(Verso.Doc.Block.other Block.remark #[$node])
    else
      return node
