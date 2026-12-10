import VersoManual
import Blueprint.StylePatches

/-!
The rendering configuration shared by the executables `blueprint-hyp` and `blueprint-convex`. Each
executable imports only its own blueprint, since the dependency graph and the summary contain every
`@[blueprint]` node in the executable's environment.
-/

open Verso Doc
open Verso.Genre Manual
open Verso.Output.Html.ContentSecurityPolicy

namespace Blueprint

/-- The inline script that `reloadserver` (run by `blueprint.sh`) injects into each page, verbatim:
the Content-Security-Policy allows it by its hash. -/
def reloadServerScript : String :=
  "\n" ++ "\n".intercalate [
    "async function poll() {",
    "  try {",
    "    var res = await fetch('/api-reloadserver/wait-for-reload', { cache:",
    "        'reload' })",
    "    ",
    "    if(res.status == 204) {",
    "      // Firefox-only: true forces full reload, like ctrl+F5",
    "      location.reload(true)",
    "    } else throw Error(`Expected 204 but got ${res.status}`)",
    "  } catch(e) {",
    "    console.log(`Error polling /api-reloadserver/wait-for-reload: ${e}`)",
    "    setTimeout(poll, 1000)",
    "  }",
    "}",
    "poll()",
    ""]

/-- The dependency graph loads d3 and d3-graphviz from jsDelivr, and d3-graphviz compiles Graphviz
to WebAssembly; verso-blueprint does not add either to the Content-Security-Policy. -/
def renderConfig : IO RenderConfig := do
  let jsDelivr ← IO.ofExcept <| Host.ofString "cdn.jsdelivr.net"
  return {
    extraHead := styleHead
    contentSecurityPolicy :=
      { allowWebAssemblyCompilation := true
        extraScriptSources := #[{ scheme := some .https, host := jsDelivr }]
        extraInlineScripts := #[reloadServerScript] } }

end Blueprint
