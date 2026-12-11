import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import VersoBlueprint.RenderModel
import Blueprint.Hyp.Bibliography
import Blueprint.Hyp.Chapters.Introduction
import Blueprint.Hyp.Chapters.Criterion
import Blueprint.Hyp.Chapters.Towers
import Blueprint.Hyp.Chapters.Limit
import Blueprint.Hyp.Chapters.RowSystems
import Blueprint.Hyp.Chapters.TwoEndedStep
import Blueprint.Hyp.Chapters.ConversionStep
import Blueprint.Hyp.Chapters.Recursion

open Verso.Genre Manual Informal

open Blueprint.Hyp.Chapters

/-- The nodes, dependency graph and summary of this blueprint: every `@[blueprint]` node imported
here. The executable `blueprint` imports both blueprints and renders each with its own model. -/
def Blueprint.Hyp.renderModel : RenderModel := blueprint_render_model%

#doc (Manual) "A bounded operator on ℓ² without non-trivial closed invariant subsets" =>

{include 0 Introduction}
{include 0 Criterion}
{include 0 Towers}
{include 0 Limit}
{include 0 RowSystems}
{include 0 TwoEndedStep}
{include 0 ConversionStep}
{include 0 Recursion}

{blueprint_bibliography}
{blueprint_graph}
{blueprint_summary}
