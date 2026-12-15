import VersoBlueprint.Environment

/-!
The attribute `paper_env`, recording the theorem environment and number that a `@[blueprint]`
declaration has in the paper.
-/

open Lean Informal

namespace Blueprint

/-- The environment of a statement in the paper. -/
structure PaperEnv where
  /-- The kind of the Blueprint node; `none` for a remark, which verso-blueprint has no kind for. -/
  kind : Option Data.NodeKind
  /-- The number as printed in the paper, such as `4.2` or `A`. -/
  number : String
deriving Inhabited, Repr

/-- The environments accepted by `paper_env`. -/
syntax paperEnvKind := "theorem" <|> &"proposition" <|> &"lemma" <|> &"corollary" <|>
  &"definition" <|> &"remark"

/-- `@[blueprint "prop:sharp", paper_env proposition "4.2"]` titles the Blueprint node of the
declaration "Proposition 4.2". It must come after `blueprint`. -/
syntax (name := paper_env) "paper_env" ppSpace paperEnvKind ppSpace str : attr

private def elabPaperEnvKind : TSyntax ``paperEnvKind → AttrM (Option Data.NodeKind)
  | `(paperEnvKind| theorem) => return some .theorem
  | `(paperEnvKind| proposition) => return some .proposition
  | `(paperEnvKind| lemma) => return some .lemma
  | `(paperEnvKind| corollary) => return some .corollary
  | `(paperEnvKind| definition) => return some .definition
  | `(paperEnvKind| remark) => return none
  | _ => Elab.throwUnsupportedSyntax

private def elabPaperEnv (decl : Name) : Syntax → AttrM PaperEnv
  | `(attr| paper_env $kind:paperEnvKind $number:str) => do
    if (← Environment.labelsForLeanDecl decl).isEmpty then
      throwError "'{decl}' has no Blueprint node; put 'paper_env' after 'blueprint'"
    return { kind := ← elabPaperEnvKind kind, number := number.getString }
  | _ => Elab.throwUnsupportedSyntax

/-- The paper environments of the declarations tagged `paper_env`. -/
initialize paperEnvAttr : ParametricAttribute PaperEnv ←
  registerParametricAttribute {
    name := `paper_env
    descr := "The theorem environment and number of a Blueprint node in the paper"
    applicationTime := .afterCompilation
    getParam := elabPaperEnv
    -- Errors thrown here are discarded, so `elabPaperEnv` checks that the node exists.
    afterSet := fun decl paperEnv => do
      if let some kind := paperEnv.kind then
        for label in ← Environment.labelsForLeanDecl decl do
          discard <| Environment.contribute label { kind := some kind } }

end Blueprint
