import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.CStep
import Hyp.StepAux

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The conversion step" =>
%%%
htmlSplit := .never
%%%

The conversion step produces a power of the new operator that acts on the copy of $`K` as a given
polynomial $`N(t)` with $`N(0) = 0`, and whose norm exceeds $`\|N(t)\|` by at most $`2`. Its row
system is a single {bpref "Hyp.Fan"}[fan] with polynomial $`N`: the copy row $`0` with scale $`1`,
followed by $`d - 1` shade rows with head lengths $`d - 1, \dots, 1`. It is the same construction as
each of the two fans of the two-ended step, which use $`N = \mp\lambda X`.

# The row system

{blueprint_decl Hyp.CParams}

{blueprint_decl Hyp.exists_CParams}

{blueprint_decl Hyp.CParams.rows}

{blueprint_decl Hyp.CParams.fan}

{blueprint_decl Hyp.CParams.small}

# The conversion power

Since nothing follows the fan, $`S^\pi` maps the chain vectors of the last row $`d - 1` to $`0`,
and the junction term of {bpref "Hyp.Fan.dev_le"}[] vanishes. Thus $`S^\pi` is
$`\iota_0N(t)\iota_0^*` plus a partial shift from each row to the next, up to small errors.

{blueprint_decl Hyp.CParams.Cop}

{blueprint_decl Hyp.CParams.dev_le}

{blueprint_decl Hyp.CParams.norm_Cop_le}

On the copy, $`S^\pi\iota_0 v` is close to $`\iota_0N(t)v` by
{bpref "Hyp.Fan.norm_Sper_ι_sub_le"}[], again because $`h_{d,0} = 0`.

# The step

{blueprint_decl Hyp.exists_COut}

{blueprint_decl Hyp.COut.stepData}

{blueprint_decl Hyp.COut.hasSplit}

The conversion step does not reduce the class radius and gives no Reach. The bound
$`\|S^c\| \le \|N(t)\| + 2` is what condition (T7) needs: along the conversion levels whose
targets $`N_n` approximate a fixed polynomial $`Xq`, the norms $`\|N_n(T_n)\|` stay bounded.
