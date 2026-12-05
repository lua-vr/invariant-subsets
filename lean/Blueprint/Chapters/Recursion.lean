import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.Main

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The recursion" =>
%%%
htmlSplit := .never
%%%

# Steps with chosen parameters

The two kinds of step are first restated in the form in which the recursion uses them.

{blueprint_decl Hyp.exists_A_step}

{blueprint_decl Hyp.exists_C_step}

# Conversion targets

The conversion steps run through a countable dense set of polynomials $`N` with $`N(0) = 0`, each
of them infinitely often. A conversion step from level $`n` can only produce polynomials of degree
less than $`d_n`, so it converts to the truncation $`N_n` of its target below degree $`d_n`; as
$`d_n > n`, the truncation changes nothing from some level on.

{blueprint_decl Hyp.Construction.xpoly}

{blueprint_decl Hyp.Construction.tgt₂}

{blueprint_decl Hyp.Construction.tgt}

{blueprint_decl Hyp.Construction.tgt_dense}

{blueprint_decl Hyp.Construction.cseq}

{blueprint_decl Hyp.ptrunc}

# Levels

The levels are constructed one after the other. Each level records the data needed to choose the
next step, including the smallest Reach constant obtained so far.

{blueprint_decl Hyp.Construction.Level}

{blueprint_decl Hyp.Construction.baseLevel}

{blueprint_decl Hyp.Construction.Level.next_of_step}

The steps are taken in the periodic order two-ended (Reach), two-ended (small class radius),
conversion. The order is forced by the dependencies between the constants: the Split error of a
conversion step is $`6\theta`, so the class radius must be small compared with all earlier Reach
constants, while the Reach constant of a two-ended step is obtained only after its own class radius
is fixed.

{blueprint_decl Hyp.Construction.Level.exists_next}

{blueprint_decl Hyp.Construction.levelSeq}

{blueprint_decl Hyp.Construction.μmin_le_μ}

{blueprint_decl Hyp.Construction.cN_dense}

# The tower

{blueprint_decl Hyp.Construction.tower}

The operator norms satisfy $`\|T_n\| \le 3 - 2^{-n} \le 3`, and the conversion powers satisfy
$`\|T_{n+1}^{c_n}\| \le \|N_n(T_n)\| + 2`, as required by (T1) and (T7); condition (T8) is
{bpref "Hyp.Construction.cN_dense"}[]. This proves
{bpref "Hyp.exists_tower"}[], and with it the main theorem {bpref "Hyp.exists_all_hypercyclic"}[].
