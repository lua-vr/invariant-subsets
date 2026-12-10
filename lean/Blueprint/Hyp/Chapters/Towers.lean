import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Hyp.Bibliography
import Hyp.Main

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Generalized towers" =>
%%%
htmlSplit := .never
%%%

The operator is the limit of a sequence of blocks $`(K_n, T_n)` with $`K_n \subset K_{n+1}`. At each
level, the following class of operators plays the role of the "polynomials of $`T_n` that are
known to be bounded".

{blueprint_decl Hyp.Cls}

The data and properties of the sequence of blocks used by the rest of the proof are collected in the
following structure. We write $`\mathcal C_n = \mathcal C(T_n, d_n, \theta_n)`.

{blueprint_decl Hyp.GTower}

Compared with the towers of {citet ISP26}[], the operators are not contractions, the unit ball of the
ideal $`T_n^2\mathbb C[T_n]` is replaced by the smaller class $`\mathcal C_n`, the requirement that
$`T_{n+1}` be close in norm to an ampliation of $`T_n` is replaced by the polynomial bounds (T2),
Reach is required only at every third level, and the conversion conditions (T7), (T8) are new. The
role of the three residues modulo $`3` is explained in the chapter "The recursion".

The two main results are the following.

{blueprint_decl Hyp.GTower.exists_hypercyclic}

{blueprint_decl Hyp.exists_tower}

The first theorem is proved in the chapter "From a tower to the operator", the second in the chapters
"Row systems" to "The recursion". Together they give the main theorem
{bpref "Hyp.exists_all_hypercyclic"}[].
