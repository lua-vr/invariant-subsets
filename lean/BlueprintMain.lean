import VersoBlueprint.PreviewManifest
import Blueprint.CodeRenders
import Blueprint.Main
import Blueprint.Home
import Blueprint.Hyp.Index
import Blueprint.Convex.Index
import Blueprint.Subset.Index

/-!
The site generator. `lake exe blueprint [home] [hyp] [convex] [subset] [OPTIONS]` renders the named
pages (all of them by default), each to `_out/<name>/html-multi/`, passing the options to Verso, and
then assembles `_out/site/`: the home page at its root and the blueprints in `hyp/`, `convex/` and
`subset/`.
-/

open Verso.Genre Manual Informal

namespace Blueprint

/-- A page of the site: its document and render model, and its directory in `_out/site/`. -/
structure SitePage where
  /-- The page's name on the command line and its output directory `_out/<name>/`. -/
  name : String
  /-- The page's directory in `_out/site/`. -/
  dir : System.FilePath
  /-- The document to render. -/
  text : Verso.Doc.Part Manual
  /-- The nodes, graph and summary the page is rendered with; empty for the home page. -/
  model : RenderModel := {}

/-- The pages of the site, in rendering order. -/
def sitePages : List SitePage := [
  { name := "home", dir := ".", text := %doc Blueprint.Home },
  { name := "hyp", dir := "hyp", text := %doc Blueprint.Hyp.Index, model := Hyp.renderModel },
  { name := "convex", dir := "convex", text := %doc Blueprint.Convex.Index,
    model := Convex.renderModel },
  { name := "subset", dir := "subset", text := %doc Blueprint.Subset.Index,
    model := Subset.renderModel }]

/-- Copies the files of `src` into `dst`, creating directories as needed. -/
partial def copyDir (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for entry in ← src.readDir do
    if ← entry.path.isDir then
      copyDir entry.path (dst / entry.fileName)
    else
      IO.FS.writeBinFile (dst / entry.fileName) (← IO.FS.readBinFile entry.path)

/-- Replaces the contents of `_out/site/` by the rendered pages. The directory itself is kept, since
`blueprint.sh` serves it. -/
def assembleSite : IO Unit := do
  let site : System.FilePath := "_out/site"
  IO.FS.createDirAll site
  for entry in ← site.readDir do
    if ← entry.path.isDir then IO.FS.removeDirAll entry.path else IO.FS.removeFile entry.path
  for page in sitePages do
    let src : System.FilePath := "_out" / page.name / "html-multi"
    if ← src.pathExists then
      copyDir src (site / page.dir)
    else
      IO.eprintln s!"warning: {src} is missing; run `lake exe blueprint {page.name}`"

end Blueprint

open Blueprint in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let (names, options) := args.span fun arg ↦ sitePages.any (·.name == arg)
  let config ← renderConfig
  for page in sitePages do
    unless names.isEmpty || names.contains page.name do continue
    let outDir : System.FilePath := "_out" / page.name
    let code ← PreviewManifest.blueprintMainWithPreviewData page.text
      ("--output" :: outDir.toString :: options) (extensionImpls := by exact extension_impls%)
      (config := config) (model := page.model)
    unless code == 0 do return code
    splitCodeRenders outDir
  assembleSite
  return 0
