import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.GLimit

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "From a tower to the operator" =>
%%%
htmlSplit := .never
%%%

Fix a {bpref "Hyp.GTower"}[generalized tower]. The spaces $`K_n` are placed inside a Hilbert space
as follows; the facts below are taken from the formalization of {citet ISP26}[].

:::definition "IspMinimal.IsEmbed" (lean := "IspMinimal.IsEmbed")
Linear isometries $`J_n \colon K_n \to H` into a complete inner product space $`H` are _compatible_
with the tower if $`J_{n+1}V_n = J_n` for all $`n` and $`\bigcup_n J_nK_n` is dense in $`H`. We write
$`P_n = J_nJ_n^*` for the orthogonal projection onto $`J_nK_n`.
:::

:::theorem "IspMinimal.exists_embed" (lean := "IspMinimal.exists_embed")
If $`\dim K_n < \dim K_{n+1}` for all $`n`, there are compatible linear isometries
$`J_n \colon K_n \to \ell^2`.
:::

The argument below is written for any complete inner product space $`H` with compatible isometries
$`J_n`, and $`H = \ell^2` only at the end.

# The limit operator

{blueprint_decl Hyp.GTower.exists_limit_op}

To control polynomials of the limit operator, one iterates (T2) from level $`n` to level $`m`, and
passes to the strong limit of the compressions $`J_m\,p(T_m)\,J_m^*`; this works because $`T_m` and
$`T` are uniformly bounded and nearly intertwined by $`J_m`.

{blueprint_decl Hyp.GTower.aeval_chain}

{blueprint_decl Hyp.GTower.aeval_tendsto}

{blueprint_decl Hyp.GTower.IsLimit}

{blueprint_decl Hyp.GTower.isLimit_of_inter}

{blueprint_decl Hyp.GTower.exists_limit}

For an element $`A = q(T_n)` of the class $`\mathcal C_n`, we have $`\|q\|_1 \le \theta_n \le 1` and
$`\|q(T_n)\| \le 1`, so (L2) gives the following two estimates.

{blueprint_decl Hyp.GTower.IsLimit.cls_norm}

{blueprint_decl Hyp.GTower.IsLimit.cls_inter}

# Cyclicity

The proof of cyclicity follows the three steps Fibers, Splitting and Limit of {citet ISP26}[], with a
different bookkeeping. Suppose that $`\xi, \zeta` are unit vectors with
$`\langle\zeta, q(T)\xi\rangle = 0` for all polynomials $`q`. Choose $`b \equiv 0 \pmod 3` with
$`\|\xi - P_b\xi\|, \|\zeta - P_b\zeta\| \le \tfrac18`, and look at the vectors
$`v = J_N^*\xi` and $`w = J_N^*\zeta` at a high level $`N = b + 1 + k`.

## Fibers

The maps $`V_n^\pm` are used to go down from level $`N` to level $`b + 1` along all $`2^k` strings of
signs.

{blueprint_decl Hyp.GTower.up}

{blueprint_decl Hyp.GTower.Vs}

{blueprint_decl Hyp.GTower.Vs_up}

{blueprint_decl Hyp.GTower.sum_norm_sq_Vs_le}

The operators chosen on the fibers are recombined by averaging.

{blueprint_decl Hyp.GTower.sep}

{blueprint_decl Hyp.GTower.inner_sep_le}

{blueprint_decl Hyp.GTower.Cop}

{blueprint_decl Hyp.GTower.inner_Cop}

By the averaging estimate, the proportion of strings $`s` for which $`V^sv` is far from the image
of $`P_b\xi` is small, and likewise for $`w`; on the remaining strings Reach (T4) at level $`b + 1`
applies, since $`b + 1 \equiv 1 \pmod 3`.

{blueprint_decl Hyp.GTower.fibers}

## Splitting

The averaged operator is not in the class $`\mathcal C_N`, but Split (T5) approximates it level by
level by an element of the class.

{blueprint_decl Hyp.GTower.split_op}

{blueprint_decl Hyp.GTower.rho}

{blueprint_decl Hyp.GTower.splitting}

The accumulated Split error is small compared with the Reach constant $`\mu_{b+1}` by (T6), applied
with the Reach level $`b + 1 \equiv 1 \pmod 3`:

{blueprint_decl Hyp.GTower.sum_γ_le}

## Limit

{blueprint_decl Hyp.GTower.limit_step}

{blueprint_decl Hyp.GTower.cyclic_unit}

{blueprint_decl Hyp.GTower.cyclic}

# Conversion

The conversion conditions (T7) and (T8) give the second hypothesis of the
{bpref "Hyp.dense_orbit_of"}[hypercyclicity criterion]. At a conversion level $`m`, the power
$`T^{c_m}` of the limit operator acts on $`J_mK_m` approximately as $`N_m(T)`, with norm bounded in
terms of $`N_m`; since the targets $`N_m` approximate every polynomial $`Xq` with bounded degree, the
norms $`\|N_m(T)\|` and $`\|N_m(T_m)\|` stay bounded along the relevant levels by the following
crude estimate, which uses $`\|T\|, \|T_m\| \le 3`.

{blueprint_decl Hyp.norm_aeval_le_three_pow}

{blueprint_decl Hyp.GTower.conv_norm_le}

{blueprint_decl Hyp.GTower.conv_step}

{blueprint_decl Hyp.GTower.conversion}

# Dense orbits

{blueprint_decl Hyp.GTower.dense_orbit}

Together with {bpref "IspMinimal.exists_embed"}[] this proves
{bpref "Hyp.GTower.exists_hypercyclic"}[].
