import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.AStep
import Hyp.StepAux

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The two-ended step" =>
%%%
htmlSplit := .never
%%%

# Steps

A step of the recursion replaces a block $`(K, t)` of size $`d` by a block $`(E, S)` of larger size.
The conditions of a {bpref "Hyp.GTower"}[generalized tower] that concern a single step are
collected in the following structures.

{blueprint_decl Hyp.StepData}

{blueprint_decl Hyp.StepData.HasSplit}

{blueprint_decl Hyp.StepData.HasReach}

There are two kinds of step. Their outputs are stated first in terms of copies of $`K` inside $`E`,
and turned into step data at the end of this chapter and of the next.

{blueprint_decl Hyp.AOut}

{blueprint_decl Hyp.COut}

# Fans

Both steps are built from _fans_: the row system of the two-ended step consists of two fans, that
of the conversion step of one. In a fan with polynomial $`N`, where $`N(0) = 0`, each shade row
expresses the chain vectors of its head as the combination $`\sum_k N_k\,h_{r-1,i+k}` of those of
the previous row; hence $`S^\pi`, which maps $`h_{r,i}` to $`h_{r+1,i}`, maps the copy row to its
image under $`N(t)`, up to small terms. Since $`N(0) = 0`, a combination at the end of a shade head
involves only gap vectors of the previous row, which are small; the condition $`\rho^{2d} \le 2`
keeps them small over the $`d` positions after the head.

{blueprint_decl Hyp.Fan}

{blueprint_decl Hyp.Fan.norm_hh_gap_le}

{blueprint_decl Hyp.Fan.norm_hh_le}

{blueprint_decl Hyp.Fan.norm_psum_end_le}

{blueprint_decl Hyp.Fan.rerr_le}

{blueprint_decl Hyp.Fan.norm_Sper_ι_sub_le}

On the remaining rows of a fan, $`S^\pi` is close to a partial shift from each row to the next.

{blueprint_decl Hyp.gfan}

{blueprint_decl Hyp.Fan.dev_le}

# The row system

{blueprint_decl Hyp.exists_AParams}

{blueprint_decl Hyp.AParams.rows}

{blueprint_decl Hyp.AParams.small}

The two fans have the polynomials $`-\lambda X` and $`\lambda X`, so the main part of $`S^\pi` is
$`\lambda(\iota_F\,t\,\iota_F^* - \iota_0\,t\,\iota_0^*)`.

{blueprint_decl Hyp.AParams.Aop}

{blueprint_decl Hyp.AParams.dev_le}

{blueprint_decl Hyp.AParams.norm_Aop_le}

Qualitative Reach uses the position of the two copies along the chain: $`\iota_0K` lies at its
beginning and $`\iota_FK` far behind. The following property of blocks turns this into an element
of $`S^2\mathbb C[S]`.

{blueprint_decl Hyp.IsBlock.reach'}

{blueprint_decl Hyp.AParams.ιa_S_pow}

{blueprint_decl Hyp.AParams.ι_mem_range}

{blueprint_decl Hyp.exists_AOut}

# Step data, Split and Reach

{blueprint_decl Hyp.AOut.V}

{blueprint_decl Hyp.AOut.stepData}

The Split condition asks for an element of the new class whose sesquilinear form is the average of
those of $`A^+` and $`A^-` placed on the two copies. Since $`S^\pi` acts on the two copies as
$`\pm\lambda t`, the operators $`\tfrac12(W^2 \pm SW)` with $`W = \lambda^{-1}S^\pi` separate the two
copies; the following two estimates make this precise.

{blueprint_decl Hyp.split_key_bound}

{blueprint_decl Hyp.split_side_bound}

The approximating operator is a polynomial in $`S` that is divisible by $`X^2` and has small
$`\ell^1` norm, but its norm may exceed $`1`; it is brought into the class by a normalisation.

{blueprint_decl Hyp.exists_mem_Cls_of_approx}

{blueprint_decl Hyp.AOut.T₀}

{blueprint_decl Hyp.AOut.exists_split}

{blueprint_decl Hyp.AOut.hasSplit}

Reach with a positive constant follows from qualitative Reach by rescaling and compactness, since
$`E` is finite-dimensional.

{blueprint_decl Hyp.exists_mem_Cls_re_pos}

{blueprint_decl Hyp.exists_reach_const_of_pos}

{blueprint_decl Hyp.AOut.exists_hasReach}

The constant $`\mu` obtained in this way depends on the class radius $`\theta'`, which is the reason
for the order of the steps in the chapter "The recursion".
