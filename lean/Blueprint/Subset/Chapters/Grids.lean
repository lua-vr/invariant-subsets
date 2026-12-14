import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.GridLow
import Subset.GridShifts

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open Subset

set_option verso.blueprint.foldCodeBlocks true
set_option verso.docstring.allowMissing true

#doc (Manual) "Row grids" =>
%%%
htmlSplit := .never
%%%

All finite-dimensional constructions of the paper are instances of one scheme: a long Jordan chain,
arranged in rows, whose vectors are prescribed in a fixed orthonormal basis.

# Blocks

{blueprint_decl Subset.IsBlock}

{blueprint_decl Subset.κ}

An estimate on the cyclic basis gives an operator estimate: if a linear map $`A` from $`K` into a
normed space satisfies $`\|At^ie\| \le C` for all $`i < d`, then $`\|A\| \le \kappa C`, since
$`Av = \sum_{i<d}\xi_i(v)\,At^ie`.

In Lean: {name}`coord` (the functionals $`\xi_i`), {name}`κ'`, {name}`IsBlock.sum_coord`, {name}`IsBlock.norm_le_κ_mul`.

{docstring coord}

{docstring κ'}

{docstring IsBlock.sum_coord}

{docstring IsBlock.norm_le_κ_mul}

# Grids and the chain basis

{blueprint_decl Subset.Grid}

{blueprint_decl Subset.Grid.h}

The vectors $`h_{r,i}` form a basis of $`E`. Write $`E_r` for the span of the coordinates of the rows
$`0, \ldots, r`. In a gap, $`h_{r,i}` is a non-zero multiple of $`\phi_{r,i}`; on a recursion head,
$`h_{r,i} - \Gamma_r\phi_{r,i} \in E_{r-1}` with $`\Gamma_r \ne 0`; on a copy head, the vectors
$`h_{r,0}, \ldots, h_{r,d-1}` are $`s_r` times the image under $`J_r` of the basis
$`e, te, \ldots, t^{d-1}e`. Thus, modulo $`E_{r-1}`, the vectors $`h_{r,0}, \ldots, h_{r,c-1}` are a
basis of the span of the coordinates of row $`r`, and the claim follows by induction on $`r`.

{blueprint_decl Subset.Grid.S}

One application of $`S` advances one place along the chain, and $`c` applications move down one row.
A small gap scale $`\gamma_r` makes the first gap vector small at the exit from the head; at the
other end of the row, the coefficient taking $`\phi_{r,c-1}` to $`h_{r+1,0}` is
$`(\gamma_r\rho^{c-1})^{-1}`, which is small when $`c` is large. With $`\rho = (1+\tau)^{1/d}`, the
gain over any $`k \le d` consecutive steps inside a gap is only $`\rho^k \le 1 + \tau`.

In Lean: {name}`Grid.S_h`, {name}`Grid.S_h_last`, {name}`Grid.S_pow_c_h`, {name}`Grid.isBlock_S`.

{docstring Grid.S_h}

{docstring Grid.S_h_last}

{docstring Grid.S_pow_c_h}

{docstring Grid.isBlock_S}

{blueprint_decl Subset.Grid.coordinates}

(a) The formulas in the gap express $`Sg_{r,i} = g_{r,i+1}` and $`Sg_{r,c-1} = h_{r+1,0}`. On a copy
head, $`S` maps $`s_rJ_rt^ie` to $`s_rJ_rt^{i+1}e` for $`i < d-1`, and to $`h_{r,d} = g_{r,d}` for
$`i = d-1`, while $`t^de = 0`. On a recursion head, apply $`S` to the defining recursion: since
$`i + j \le d - 1 + \ell \le c - 2`, each $`h_{r-1,i+j}` is mapped to $`h_{r-1,i+j+1}`, so that
$`\Gamma_rS\phi_{r,i} = h_{r,i+1} - \sum_ja_{r,j}h_{r-1,i+1+j}`. If $`i + 1 < n_r`, the right-hand
side is $`\Gamma_r\phi_{r,i+1}`; if $`i + 1 = n_r`, then $`h_{r,n_r} = g_{r,n_r}`.

(b) Apply $`S^ch_{r,i} = h_{r+1,i}` to $`g_{r,i}`, to $`s_rJ_rt^ie`, and to the two sides of the
recursion.

In Lean: {name}`Grid.coordinates_a`, {name}`Grid.coordinates_b`.

{docstring Grid.coordinates_a}

{docstring Grid.coordinates_b}

# The comparison operator and low powers

{blueprint_decl Subset.Grid.D}

By Lemma 2.1(a), $`S` and $`D` agree except on the last coordinate of each recursion head, on the
last coordinate of each row but the last, and on the copy heads, where they differ by a rank-one
map. These exceptional coordinates and copy heads span mutually orthogonal subspaces, and $`S - D`
vanishes on the orthogonal complement of their sum; so $`S - D` is the sum of the corresponding
rank-one maps, and $`\operatorname{rank}(S - D) \le 2r_* - 1` and $`\|S - D\| \le \beta`.

{blueprint_decl Subset.Grid.β}

In Lean: {name}`Grid.S_sub_D_eq`, {name}`Grid.eq_rank` (which also bounds the trace norm of $`S - D` by
$`\beta`), {name}`Grid.isTruncShifts_D`.

{docstring Grid.S_sub_D_eq}

{docstring Grid.eq_rank}

{docstring Grid.isTruncShifts_D}

{blueprint_decl Subset.Grid.Low.low_power}

On a recursion head or a gap, the $`k`th power of $`D` has norm at most $`\rho^k \le 1 + \tau` for
$`0 \le k \le d`; on a copy head it is $`t^k` in isometric coordinates, and $`t^d = 0`. So
$`\|D^k\| \le B` for $`0 \le k \le d`. By induction on $`k \le d`, $`\|S^k\| \le 2B`: the identity
$`S^k - D^k = \sum_{j<k}D^{k-1-j}(S - D)S^j` gives $`\|S^k - D^k\| \le 2kB^2\delta \le \eta`, hence
$`\|S^k\| \le B + \eta \le 2B`. Summing the bounds $`\|S^k - D^k\| \le \eta` with the weights
$`|p_k|` proves the first estimate. The span of each head and of each gap reduces $`D`, and $`E` is
the orthogonal sum of these subspaces. Hence on a copy head $`p(D)J_r = J_rp(t)` and
$`p(D)^*J_r = J_rp(t)^*`, which gives the third estimate, and the restrictions of $`p(D)` to the
other heads and to the gaps have norm at most $`(1+\tau)|p|_1`, which gives the second and the
fourth. The last assertion is the second estimate for $`p(z) = z`.

In Lean: {name}`Grid.Low.low_diff`, {name}`Grid.Low.low_norm`, {name}`Grid.Low.low_inter`,
{name}`Grid.Low.low_inter_adjoint`, {name}`Grid.Low.low_comp`, {name}`Grid.Low.norm_S_le`.

{docstring Grid.Low.low_diff}

{docstring Grid.Low.low_norm}

{docstring Grid.Low.low_inter}

{docstring Grid.Low.low_inter_adjoint}

{docstring Grid.Low.low_comp}

{docstring Grid.Low.norm_S_le}
