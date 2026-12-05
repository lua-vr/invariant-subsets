import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.RowLow

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Row systems" =>
%%%
htmlSplit := .never
%%%

Both kinds of step are obtained from one finite-dimensional construction. Fix a block $`(K, t)` of
size $`d` with cyclic vector $`e`, and a constant $`B \ge 2` with $`\|t^k\| \le B` for all $`k`.

{blueprint_decl Hyp.exists_pow_bound}

{blueprint_decl Hyp.Blk}

# Definition

{blueprint_decl Hyp.RowKind}

{blueprint_decl Hyp.Rows}

{blueprint_decl Hyp.Rows.Valid}

The operators on $`E` are defined by their values on the standard basis, and are estimated by
comparing these values with a "main part" whose values are orthogonal.

{blueprint_decl Hyp.tab}

{blueprint_decl Hyp.ι}

The positions $`i < d` of a copy row and $`i < n` of a shade row with head length $`n` form the
_head_ of the row; the other positions form the _gap_.

{blueprint_decl Hyp.hh}

{blueprint_decl Hyp.S}

{blueprint_decl Hyp.S_ch}

{blueprint_decl Hyp.isBlock_S}

{blueprint_decl Hyp.S_pow_per_hh}

{blueprint_decl Hyp.S_pow_mem_span}

# The operator on the standard basis

Solving the defining relations of the chain for the standard basis gives the action of $`S`: inside a
gap $`S\varphi_{r,i} = \rho\,\varphi_{r,i+1}`; inside the head of a shade row
($`i + 1 < n`) $`S\varphi_{r,i} = \varphi_{r,i+1}`; at the end of the head of a shade row
$`S\varphi_{r,n-1} = \Gamma^{-1}(h_{r,n} - \sum_k N_k\,h_{r-1,n+k})` for the polynomial $`N` of
the row; at the end of a row
$`S\varphi_{r,\pi-1} = (\varepsilon_r\rho^{\pi-1})^{-1}h_{r+1,0}`; and on a copy row as follows.

{blueprint_decl Hyp.S_ι}

{blueprint_decl Hyp.Sper_ι}

{blueprint_decl Hyp.D}

Thus $`D` is the orthogonal sum of copies of $`t` and of truncated weighted shifts with weights $`1`
or $`\rho`.

{blueprint_decl Hyp.aeval_D_ι}

{blueprint_decl Hyp.norm_aeval_Df_le}

{blueprint_decl Hyp.norm_le_of_blocks}

{blueprint_decl Hyp.norm_aeval_D_le}

{blueprint_decl Hyp.norm_aeval_D_sub_le}

The difference $`S - D` consists of the _couplings_ at the ends of heads and rows. They are small as
soon as the scales are well separated: the gap scale $`\varepsilon_r\rho^d` after a copy must be
small compared with $`\sigma`, the gap scales after a shade head small compared with $`\Gamma`, and
the end of each row, of size $`\varepsilon_r\rho^{\pi-1}`, large compared with the first vector of
the next row.

{blueprint_decl Hyp.rerr}

{blueprint_decl Hyp.norm_tab_le_of_orth}

{blueprint_decl Hyp.norm_le_main_add_small}

{blueprint_decl Hyp.norm_S_sub_D_le}

# Low-degree polynomials

Low-degree polynomials of the perturbation $`S = D + (S - D)` are compared with those of $`D` by the
following lemma.

{blueprint_decl Hyp.norm_aeval_le_of_pow_le}

{blueprint_decl Hyp.norm_add_pow_le_two_mul}

{blueprint_decl Hyp.norm_pow_add_sub_pow_le}

{blueprint_decl Hyp.norm_aeval_add_sub_le}

{blueprint_decl Hyp.Small}

Under these hypotheses, the perturbation lemma with $`n = d + 1` and $`R = S - D` gives the following
estimates. The first three are what condition (T2) of a generalized tower requires. The constant $`2`
in the polynomial bound is the reason for the condition $`\rho^d \le 2`: the gaps must grow, to make
the row ends large, but slowly. (The steps use $`\rho^{2d} \le 2`, since the shade rows look up to
$`d` positions beyond the end of a head.)

{blueprint_decl Hyp.Small.norm_S}

{blueprint_decl Hyp.Small.poly_le}

{blueprint_decl Hyp.Small.spill}

{blueprint_decl Hyp.Small.inter}

{blueprint_decl Hyp.Small.off_copies}
