import VersoBlueprint.PreviewManifest
import Blueprint.Main
import Blueprint.Convex.Index

open Verso.Genre Manual

-- Capturing the render model inspects every node for `sorry`, which takes more than the default
-- heartbeats for the Convex nodes.
set_option maxHeartbeats 0 in
/-- Writes to `_out/convex/` unless `--output` is given. -/
def main (args : List String) : IO UInt32 := do
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc Blueprint.Convex.Index)
    ("--output" :: "_out/convex" :: args)
    (config := ← Blueprint.renderConfig)
    (extensionImpls := by exact extension_impls%)
