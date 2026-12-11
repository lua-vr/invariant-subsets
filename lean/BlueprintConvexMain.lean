import VersoBlueprint.PreviewManifest
import Blueprint.CodeRenders
import Blueprint.Main
import Blueprint.Convex.Index

open Verso.Genre Manual

-- Capturing the render model inspects every node for `sorry`, which takes more than the default
-- heartbeats for the Convex nodes.
set_option maxHeartbeats 0 in
/-- Writes to `_out/convex/` unless `--output` is given. -/
def main (args : List String) : IO UInt32 := do
  let code ← Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc Blueprint.Convex.Index)
    ("--output" :: "_out/convex" :: args)
    (config := ← Blueprint.renderConfig)
    (extensionImpls := by exact extension_impls%)
  if code == 0 then Blueprint.splitCodeRenders (Blueprint.outputDir "_out/convex" args)
  return code
