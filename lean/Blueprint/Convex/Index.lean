import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import VersoBlueprint.RenderModel
import Blueprint.Convex.Bibliography
import Blueprint.Convex.Chapters.Introduction
import Blueprint.Convex.Chapters.Basic
import Blueprint.Convex.Chapters.HalfBounded
import Blueprint.Convex.Chapters.Translates
import Blueprint.Convex.Chapters.Poisson
import Blueprint.Convex.Chapters.Towers
import Blueprint.Convex.Chapters.Weak

open Verso.Genre Manual Informal

open Blueprint.Convex.Chapters

-- Capturing the render model inspects every node for `sorry`, which takes more than the default
-- heartbeats for the Convex nodes.
set_option maxHeartbeats 0 in
/-- The nodes, dependency graph and summary of this blueprint: every `@[blueprint]` node imported
here. The executable `blueprint` imports both blueprints and renders each with its own model. -/
def Blueprint.Convex.renderModel : RenderModel := blueprint_render_model%

#doc (Manual) "Invariant convex sets for operators without non-trivial invariant subspaces" =>

{include 0 Introduction}
{include 0 Basic}
{include 0 HalfBounded}
{include 0 Translates}
{include 0 Poisson}
{include 0 Towers}
{include 0 Weak}

{blueprint_bibliography}
{blueprint_graph}
{blueprint_summary}
