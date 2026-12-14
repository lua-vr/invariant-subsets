import VersoManual
import VersoBlueprint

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
  displayLabel : Option String := none
  compact : Bool := false
  showHeader : Bool := true
  siteBase : Option String := none

meta instance : FromArgs BlueprintDeclConfig DocElabM where
  fromArgs :=
    BlueprintDeclConfig.mk <$>
      .positional `decl .resolvedName <*>
      .named `facet .string true <*>
      .named `displayLabel .string true <*>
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

end Blueprint

open Blueprint in
/--
Render the Blueprint node of a Lean declaration: {lit}`{blueprint_decl Subset.Tower}`.

The identifier is resolved against the ambient {lit}`open` declarations and the current namespace.
Accepts the options of {lit}`blueprint_node`.
-/
@[block_command]
meta def blueprint_decl : BlockCommandOf BlueprintDeclConfig
  | cfg => do
    Informal.Graft.blueprintNodeBlock {
      label := ← labelForDecl cfg.decl
      facet := cfg.facet
      displayLabel := cfg.displayLabel
      compact := cfg.compact
      showHeader := cfg.showHeader
      siteBase := cfg.siteBase
    }
