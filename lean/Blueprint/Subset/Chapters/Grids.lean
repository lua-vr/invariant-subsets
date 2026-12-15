import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.GridLow

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open Subset

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Row grids" =>
%%%
tag := "sec:rows"
htmlSplit := .never
%%%

All finite-dimensional constructions of this paper are instances of one scheme: a long Jordan chain,
arranged in rows, whose vectors are prescribed in a fixed orthonormal basis.

# Blocks

{blueprint_decl Subset.IsBlock}

{blueprint_decl Subset.κ}

An estimate on the cyclic basis gives an operator estimate: if a linear map $`A` from $`K` into a
normed space satisfies $`\lVert At^ie\rVert\le C` for all $`i<d`, then $`\lVert A\rVert\le\kappa C`,
since $`Av=\sum_{i<d}\xi_i(v)\,At^ie`. We call $`\kappa` and $`\kappa'` the _constants of the
block_.

# Grids and the chain basis
%%%
tag := "subsec:grid"
%%%

{blueprint_decl Subset.Grid}

{blueprint_decl Subset.Grid.h}

Indeed, write $`E_r` for the span of the coordinates of the rows $`0,\ldots,r`, with
$`E_{-1}=\{0\}`. In a gap, $`h_{r,i}` is a non-zero multiple of $`\phi_{r,i}`. On a recursion head,
$`h_{r,i}-\Gamma_r\phi_{r,i}\in E_{r-1}` with $`\Gamma_r\ne0`. On a copy head, the vectors
$`h_{r,0},\ldots,h_{r,d-1}` are $`s_r` times the image under the isometry $`J_r` of the basis
$`e,te,\ldots,t^{d-1}e` of $`K`, hence a basis of the span of the head coordinates. Thus, modulo
$`E_{r-1}`, the vectors $`h_{r,0},\ldots,h_{r,c-1}` are a basis of the span of the coordinates of
row $`r`, and the claim follows by induction on $`r`. We put $`h_{r_*,i}=0`.

{blueprint_decl Subset.Grid.S}

One application of $`S` advances one place along the chain, and $`c` applications move down one row.
We choose the heads to prescribe the action of $`S^c`. The gap scales and row length serve a
different purpose. A small $`\gamma_r` makes the first gap vector small at the exit from the head.
At the other end of the row, the coefficient taking $`\phi_{r,c-1}` to $`h_{r+1,0}` is
$`(\gamma_r\rho^{c-1})^{-1}`, which can be made small by increasing $`c`. With
$`\rho=(1+\tau)^{1/d}`, the gain over any $`k\le d` consecutive steps inside a gap is only
$`\rho^k\le1+\tau`.

{blueprint_decl Subset.Grid.coordinates (displayLabel := "2.1")}

_Proof._ (a) The formulas (2.3) express $`Sg_{r,i}=g_{r,i+1}` and $`Sg_{r,c-1}=h_{r+1,0}`. On a copy
head, $`S` maps $`s_rJ_rt^ie` to $`s_rJ_rt^{i+1}e` for $`i<d-1`, and to $`h_{r,d}=g_{r,d}` for
$`i=d-1`, while $`t^de=0`; this is (2.4). On a recursion head, apply $`S` to (2.1). Since $`i+j\le
d-1+\ell\le c-2` (this is where the assumption $`c\ge d+\ell+1` is used), each $`h_{r-1,i+j}` is
mapped to $`h_{r-1,i+j+1}`, and so
$$`\Gamma_rS\phi_{r,i}=h_{r,i+1}-\sum_ja_{r,j}h_{r-1,i+1+j}.`
If $`i+1<n_r`, the right-hand side is $`\Gamma_r\phi_{r,i+1}` by (2.1). If $`i+1=n_r`, then
$`h_{r,n_r}=g_{r,n_r}`, which gives (2.5).

(b) Apply (2.2) to $`g_{r,i}`, to $`s_rJ_rt^ie`, and to the two sides of (2.1). □

# The comparison operator and low powers

{blueprint_decl Subset.Grid.D}

By Lemma {bpref "lem:coordinates"}[2.1](a), $`S` and $`D` agree except on the last coordinate of
each recursion head, on the last coordinate of each row but the last, and on the copy heads, where
they differ by a rank-one map. (On the last coordinate of the last row both operators vanish, by the
convention $`h_{r_*,i}=0`.) These exceptional coordinates and copy heads span mutually orthogonal
subspaces, and $`S-D` vanishes on the orthogonal complement of their sum; so $`S-D` is the sum of
the corresponding rank-one maps.

{blueprint_decl Subset.Grid.β}

The rank bound is not used in the sequel; it records that $`S` is a perturbation of the explicit
operator $`D` whose rank does not depend on the row length. The powers of $`D` are easy to compute,
and the next lemma shows how the first $`d` of them approximate the low powers of $`S`.

{blueprint_decl Subset.Grid.Low.low_power (displayLabel := "2.2")}

_Proof._ On a recursion head or a gap, the $`k`th power of $`D` has norm at most $`\rho^k\le1+\tau`
for $`0\le k\le d`. On a copy head it is $`t^k` in isometric coordinates, and $`t^d=0`. So $`\lVert
D^k\rVert\le B` for $`0\le k\le d`. We claim that $`\lVert S^k\rVert\le2B` for $`0\le k\le d`. This
holds for $`k=0`. If it holds for all $`j<k\le d`, the identity
$$`S^k-D^k=\sum_{j=0}^{k-1}D^{k-1-j}(S-D)S^j`
and (2.7) give $`\lVert S^k-D^k\rVert\le k\cdot B\cdot\delta\cdot2B=2kB^2\delta\le\eta` (here $`k\le
d` is used), and hence $`\lVert S^k\rVert\le B+\eta\le2B`, since $`\eta\le1<1+\tau\le B`. Summing
the bounds $`\lVert S^k-D^k\rVert\le\eta` with the weights $`\lvert p_k\rvert` proves (2.9). The
other three estimates follow from (2.9) and the action of $`p(D)` on its reducing subspaces. The
span of each head and of each gap reduces $`D`, that is, it is invariant under $`D` and under
$`D^*`, and $`E` is the orthogonal sum of these subspaces. Hence on a copy head $`p(D)J_r=J_rp(t)`
and $`p(D)^*J_r=J_rp(t)^*`; together with (2.9), applied to $`p(S)-p(D)` and to its adjoint, this
gives (2.11). The restrictions of $`p(D)` to the other heads and to the gaps have norm at most
$`\sum_k\lvert p_k\rvert\rho^k\le(1+\tau)\lvert p\rvert_1`. Since $`p(D)` is the orthogonal sum of
its restrictions, this gives (2.10) and (2.12). The last assertion is (2.10) for $`p(z)=z`. □
