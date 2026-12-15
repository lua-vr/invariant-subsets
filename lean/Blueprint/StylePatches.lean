import VersoManual

/-!
Style patches for the blueprint pages, shared by the blueprints: the JuliaMono code
font, statement boxes in the style of the Verso manual's docstring boxes, the Lean names in the
statement headings, and the captions of remarks.
-/

open Verso.Output Html
open Lean (Html)

namespace Blueprint

/-- The JuliaMono code font, from jsDelivr. -/
def fontCss : String := r##"
@font-face {
  font-family: 'JuliaMono';
  src: url('https://cdn.jsdelivr.net/gh/cormullion/juliamono/webfonts/JuliaMono-Regular.woff2') format('woff2');
  font-weight: normal;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'JuliaMono';
  src: url('https://cdn.jsdelivr.net/gh/cormullion/juliamono/webfonts/JuliaMono-Bold.woff2') format('woff2');
  font-weight: bold;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'JuliaMono';
  src: url('https://cdn.jsdelivr.net/gh/cormullion/juliamono/webfonts/JuliaMono-RegularItalic.woff2') format('woff2');
  font-weight: normal;
  font-style: italic;
  font-display: swap;
}
:root {
  --verso-code-font-family: 'JuliaMono', monospace;
  font-family: var(--verso-text-font-family);
}
"##

/--
Restyle the statement blocks (theorem, lemma, definition, ...) like the Verso manual's
`.namedocs` docstring boxes: a rounded `#98B2C0` box with the kind and number at the top left and a
rule above the body. Pure CSS: the emitted block HTML is unchanged.
-/
def manualBoxCss : String := r##"
.bp_wrapper[class*="bp_kind_"] {
  position: relative;
  border: 1px solid #98B2C0;
  border-radius: 0.5rem;
  background: var(--bp-color-surface, #fff);
  padding: 0.5rem 0 0;
  margin-top: var(--verso--box-vertical-margin, 1.5rem);
  margin-bottom: var(--verso--box-vertical-margin, 1.5rem);
  box-shadow: none;
}

/* Keep the statement box visually attached to its code panel. */
.bp_wrapper[class*="bp_kind_"]:has(+ .bp_code_panel_wrapper) {
  margin-bottom: 0.5rem;
}

/* No rule or extra gap under headings (also covers code-panel summaries). */
.bp_heading {
  border-bottom: none;
  padding-bottom: 0;
}

/* Header strip: title at the left, extras at the right, all in flow. */
.bp_wrapper[class*="bp_kind_"] > .bp_heading {
  border-bottom: none;
  padding: 0 var(--verso--box-padding, 1rem) 0.5rem;
}

/* Body: separated by a rule, like `.namedocs .text`. */
.bp_wrapper[class*="bp_kind_"] > .bp_content {
  display: flow-root;
  border-top: 1px solid #98B2C0;
  border-left: 0;
  margin-top: 0;
  padding: 0 var(--verso--box-padding, 1rem);
}

.bp_wrapper[class*="bp_kind_"] > .bp_content > :first-child {
  margin-top: var(--verso--box-padding, 1rem);
}

.bp_wrapper[class*="bp_kind_"] > .bp_content > :last-child {
  margin-bottom: var(--verso--box-padding, 1rem);
}

/* Match the code panel's chrome to the statement box. */
.bp_wrapper.bp_code_panel_wrapper {
  border-color: #98B2C0;
  border-radius: 0.5rem;
}

/* No accent left border on rendered declarations: make it match the other
   sides (this also overrides the 0.12rem narrow-screen variant). */
.bp_external_decl_rendered .declaration {
  border-left: var(--bp-box-border-width, 1px) solid
    var(--bp-box-border-color, var(--bp-color-border-soft));
}

/* Upright statement text: upstream italicizes the body of "plain"-style
   blocks (theorem, lemma, proposition, ...). */
.bp_wrapper.bp_style_plain .bp_content,
div.theorem-style-plain div[class$="_thmcontent"] {
  font-style: normal;
}

/* ---- Flatten the verso-blueprint chrome: no gradients, no drop shadows. ----
   Functional box-shadow rings (focus outlines, :target highlights) are kept. */

:root {
  --bp-shadow-sm: none;
  --bp-shadow-md: none;
  --bp-shadow-lg: none;
}

.bp_code_hover,
.bp_relation_axis_badge {
  box-shadow: none;
}

.bp_external_badge {
  background: var(--bp-color-surface);
}

.bp_decl_target_block {
  background: var(--bp-color-selection-surface-soft);
}

/* Hide the "●" glyph inside the status badge circle; the circle's background
   color already conveys the status. */
.bp_external_status_icon {
  font-size: 0;
}

/* Drop the declaration's own docstring inside the "Lean code for ..." panels:
   it repeats what the blueprint statement above it already says. Docstrings in
   hover tooltips and in structure-field subdocs are untouched.
   Both element names are needed: Verso emits `pre.docstring` and its loader
   script replaces it with a marked-rendered `div.docstring`. */
.bp_code_panel .bp_external_decl_rendered .bp_external_decl_body > pre.docstring,
.bp_code_panel .bp_external_decl_rendered .bp_external_decl_body > div.docstring {
  display: none;
}

/* ... and don't leave the padding of a body that held nothing else. */
.bp_code_panel .bp_external_decl_rendered
  .bp_external_decl_body:not(:has(> :not(pre.docstring, div.docstring))) {
  padding: 0;
}
"##

/--
Show the Lean declaration names in each statement block's heading.

The heading emitted by verso-blueprint only carries the kind and number ("Definition 2.1"); the Lean
names are only present inside the adjacent "Lean code for ..." panel, on the rendered declarations'
`data-decl` attributes. Since the block HTML comes from the upstream package, copy the names into the
heading client-side on load, after the title row.
-/
def declNamesInHeadingJs : String := r##"(function () {
  document.addEventListener("DOMContentLoaded", function () {
    document.querySelectorAll('.bp_wrapper[class*="bp_kind_"]').forEach(function (block) {
      var panel = block.nextElementSibling;
      if (!panel || !panel.classList.contains("bp_code_panel_wrapper")) return;
      var heading = block.querySelector(":scope > .bp_heading");
      var row = heading && heading.querySelector(":scope > .bp_heading_title_row");
      if (!row || heading.querySelector(".bp_heading_decl_name")) return;
      var seen = {};
      var anchor = row;
      panel.querySelectorAll("[data-decl]").forEach(function (decl) {
        var name = decl.getAttribute("data-decl");
        if (!name || seen[name]) return;
        seen[name] = true;
        var span = document.createElement("span");
        span.className = "bp_heading_decl_name";
        span.textContent = name;
        anchor.insertAdjacentElement("afterend", span);
        anchor = span;
      });
    });
  });
})();
"##

def declNamesInHeadingCss : String := r##"
.bp_heading_decl_name {
  font-family: var(--verso-code-font-family, monospace);
  font-size: 0.85em;
  font-weight: normal;
  color: var(--bp-color-text-muted, #555);
}
"##

/-- Caption the remarks, which `blueprint_decl` wraps in `.paper_remark`: verso-blueprint has no kind
for them and calls them theorems. -/
def remarkCaptionJs : String := r##"(function () {
  document.addEventListener("DOMContentLoaded", function () {
    document.querySelectorAll(
      ".paper_remark .bp_heading_title_row_statement > .bp_caption, .paper_remark .bp_code_for"
    ).forEach(function (caption) {
      caption.textContent = caption.textContent.replace("Theorem", "Remark");
    });
  });
})();
"##

/-- Hide the automatic numbers of the nodes not placed by `blueprint_decl`, such as `:::definition`
blocks: only `paper_env` numbers are those of the paper. -/
def automaticNumberCss : String := r##"
.bp_heading_title_row_statement > .bp_label {
  display: none;
}
.bp_graft_manifest_node .bp_heading_title_row_statement > .bp_label {
  display: inline;
}
"##

/-- Keep the figures within the text width, and center them. -/
def figureCss : String := r##"
main section img {
  display: block;
  max-width: 100%;
  height: auto;
  margin: 1.5rem auto 0.5rem;
}
"##

/-- The style patches, for the `extraHead` of the render configuration. -/
def styleHead : Array Html := #[
  html%{<style>{Html.raw fontCss}</style>},
  html%{<style>{Html.raw manualBoxCss}</style>},
  html%{<style>{Html.raw declNamesInHeadingCss}</style>},
  html%{<style>{Html.raw automaticNumberCss}</style>},
  html%{<style>{Html.raw figureCss}</style>},
  html%{<script>{Html.raw declNamesInHeadingJs}</script>},
  html%{<script>{Html.raw remarkCaptionJs}</script>}
]

end Blueprint
