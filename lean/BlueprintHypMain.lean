import VersoBlueprint.PreviewManifest
import Blueprint.CodeRenders
import Blueprint.Main
import Blueprint.Hyp.Index

open Verso.Genre Manual

/-- Writes to `_out/hyp/` unless `--output` is given. -/
def main (args : List String) : IO UInt32 := do
  let code ← Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc Blueprint.Hyp.Index)
    ("--output" :: "_out/hyp" :: args)
    (config := ← Blueprint.renderConfig)
    (extensionImpls := by exact extension_impls%)
  if code == 0 then Blueprint.splitCodeRenders (Blueprint.outputDir "_out/hyp" args)
  return code
