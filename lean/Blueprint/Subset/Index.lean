import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import VersoBlueprint.RenderModel
import Blueprint.Subset.Bibliography
import Blueprint.Subset.Chapters.Introduction
import Blueprint.Subset.Chapters.Grids
import Blueprint.Subset.Chapters.Separation
import Blueprint.Subset.Chapters.Conversion
import Blueprint.Subset.Chapters.Tower

open Verso.Genre Manual Informal

open Blueprint.Subset.Chapters

-- Capturing the render model inspects every node for `sorry`.
set_option maxHeartbeats 0 in
/-- The nodes, dependency graph and summary of this blueprint: every `@[blueprint]` node imported
here. -/
def Blueprint.Subset.renderModel : RenderModel := blueprint_render_model%

#doc (Manual) "A Hilbert space counterexample to the invariant subset problem" =>

{include 0 Introduction}
{include 0 Grids}
{include 0 Separation}
{include 0 Conversion}
{include 0 Tower}

{blueprint_bibliography}
{blueprint_graph}
{blueprint_summary}
