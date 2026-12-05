import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.Criterion

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The hypercyclicity criterion" =>
%%%
htmlSplit := .never
%%%

Throughout this chapter $`T` is a bounded operator on a complex Hilbert space $`H`.

{blueprint_decl Hyp.orbit}

The second hypothesis of the criterion concerns the vectors $`N(T)x` for the polynomials $`N` with
$`N(0) = 0`, that is, $`N = Xq`. These are exactly the vectors $`q(T)y` of the polynomial orbit of
$`y = Tx`, so cyclicity of $`Tx` makes them dense, provided $`Tx \ne 0`. That is where the
infinite dimension of $`H` enters: if $`Tx = 0`, the polynomial orbit of $`x` is the line through
$`x`.

{blueprint_decl Hyp.aeval_X_mul_apply}

{blueprint_decl Hyp.exists_orth_ne_zero}

{blueprint_decl Hyp.dense_orbit_of}

The criterion only asks for the vectors $`Tq(T)x` with $`q` arbitrary, so the coefficients of the
polynomials involved are unbounded; this is necessary: if $`\|T\| \le 1`, then every closed ball
centred at $`0` is invariant, and more generally a hypercyclic operator has unbounded powers.
Conditions of the form "$`N(T)` is a strong limit of powers of $`T` of bounded norm" are central in
Read's construction {citep Rea88}[] and in its analysis by {citet GR14}[].

Finally, hypercyclicity of every non-zero vector is the absence of non-trivial closed invariant
subsets.

{blueprint_decl Hyp.no_invariant_subset_of}
