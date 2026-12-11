import VersoBlueprint.SourcePayload

open Lean

namespace Blueprint

/-- File, next to `blueprint-manifest.json`, holding the rendered Lean code of the declarations. -/
def codeRendersFilename : String := "blueprint-code-renders.json"

/-- The output directory Verso uses: the last `--output` argument, else `default`. -/
def outputDir (default : System.FilePath) : List String → System.FilePath
  | "--output" :: dir :: rest => outputDir dir rest
  | _ :: rest => outputDir default rest
  | [] => default

/-- Collects the moved renders, keyed by declaration name. -/
abbrev SplitM := StateT (Std.TreeMap String Json) (Except String)

/-- Moves the `render` of one `externalDecls` entry into the state, leaving an error that names
`codeRendersFilename`. Fails if the declaration already has a different render. -/
def splitDecl (decl : Json) : SplitM Json := do
  let .ok render := decl.getObjVal? "render" | return decl
  let .ok name := decl.getObjValAs? Name "canonical" | return decl
  let key := name.toString
  if let some other := (← get)[key]? then
    unless other == render do throw s!"two different renders of {name}"
  modify (·.insert key render)
  let moved : Informal.Data.ExternalDeclRender :=
    .error (.exception name s!"moved to {codeRendersFilename}")
  return decl.setObjVal! "render" (toJson moved)

/-- Applies `splitDecl` to every entry of `codeData.externalDecls` of a preview. -/
def splitPreview (preview : Json) : SplitM Json := do
  let .ok codeData := preview.getObjVal? "codeData" | return preview
  let .ok decls := codeData.getObjValAs? (Array Json) "externalDecls" | return preview
  let decls ← decls.mapM splitDecl
  return preview.setObjVal! "codeData" (codeData.setObjVal! "externalDecls" (toJson decls))

/-- Moves the rendered Lean code of the declarations (`codeData.externalDecls[].render`) out of
`blueprint-manifest.json` into `codeRendersFilename`, keyed by declaration and stored once. The
browser runtime reads neither (previews come from `blueprint-html-cache.json`); without them the
manifest stays below Cloudflare Pages' 25 MiB per-file limit. Each moved `render` becomes an error
naming the new file, so that the manifest still decodes. -/
def splitCodeRenders (outDir : System.FilePath) : IO Unit := do
  let dataDir := outDir / "html-multi" / "-verso-data"
  let path := dataDir / "blueprint-manifest.json"
  let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile path)
  let previews ← IO.ofExcept <| manifest.getObjValAs? (Array Json) "previews"
  let (previews, renders) ← IO.ofExcept <| (previews.mapM splitPreview : SplitM _).run {}
  IO.FS.writeFile path (manifest.setObjVal! "previews" (toJson previews)).compress
  IO.FS.writeFile (dataDir / codeRendersFilename) (Json.mkObj renders.toList).compress

end Blueprint
