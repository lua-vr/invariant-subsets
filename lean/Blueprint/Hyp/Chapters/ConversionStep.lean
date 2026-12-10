import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Hyp.Bibliography
import Hyp.CStep
import Hyp.StepAux

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The conversion step" =>
%%%
htmlSplit := .never
%%%

The conversion step produces a power of the new operator that acts on the copy of $`K` as
$`\alpha + \beta t`, with a bound on its norm that does not depend on $`(\alpha, \beta)`.

{blueprint_decl Hyp.cRows}

The shade rows all have the coefficients $`(\alpha, \beta)`, so $`S^\pi` maps the head of row $`s` to
$`\alpha` times itself plus $`\beta` times itself shifted by one, plus a multiple of the new basis
vectors of row $`s + 1`. The scales $`\Gamma_s` grow by the factor $`4`, which exceeds
$`|\alpha| + |\beta|`, so the chain vectors remain bounded relative to the scales.

{blueprint_decl Hyp.CSys.norm_hh_le}

{blueprint_decl Hyp.CSys.sum_rerr_le}

{blueprint_decl Hyp.CSys.small}

# Conversion on the copy

{blueprint_decl Hyp.CSys.Sper_ι}

{blueprint_decl Hyp.CSys.norm_hh_one_sub_le}

{blueprint_decl Hyp.CSys.conv}

# The norm of the conversion power

To bound $`\|S^\pi\|` on all of $`E`, $`S^\pi` is split into three parts.

{blueprint_decl Hyp.Rows.restOp}

{blueprint_decl Hyp.copyOp}

{blueprint_decl Hyp.lastOp}

{blueprint_decl Hyp.CSys.Sper_eq}

The part on the last row involves the chain vectors $`h_{m,i}`, which are controlled through the
operator that collects them.

{blueprint_decl Hyp.chainOp}

{blueprint_decl Hyp.CSys.chainOp_succ}

{blueprint_decl Hyp.CSys.norm_chainOp_le}

{blueprint_decl Hyp.CSys.norm_chainOp_last}

{blueprint_decl Hyp.CSys.norm_Sper_le}

# The step

{blueprint_decl Hyp.exists_CSys}

{blueprint_decl Hyp.exists_COut}

{blueprint_decl Hyp.COut.stepData}

{blueprint_decl Hyp.COut.hasSplit}

The conversion step does not reduce the class radius and gives no Reach. The bound
$`\|S^c\| \le 2\max(\|t\|, 2) + 22` is uniform in $`(\alpha, \beta)`, which is what condition (T7)
needs.
