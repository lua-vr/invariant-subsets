import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.Separation

open Verso.Genre Informal
open Verso.Genre.Manual (ref table)
open Subset

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The separation step" =>
%%%
tag := "sec:separation"
htmlSplit := .never
%%%

The separation step produces two orthogonal copies of a block on which polynomial tests can be
chosen independently. The new matrix $`S` acts approximately as $`t` on both copies, while a high
power $`S^P` acts approximately as $`-\lambda t` on the first and as $`+\lambda t` on the second.
The square of $`S^P/\lambda` then has the same sign on both copies and its product with $`S` has
opposite signs; adding and subtracting these two polynomials in $`S` separates the two copies of
$`t^2`. This is why the tests below are polynomials divisible by $`z^2`. The grid used in the proof
is shown in Figure 1.

![Figure 1](figures/separation.svg)

*Figure 1.* The grid of the separation step (Proposition {bpref "prop:sep-step"}[3.1]) for $`d=3`.
Each box is one coordinate $`\phi_{r,i}`. The copy heads (framed, columns $`0\le i<d`) carry $`J_-K`
(row $`0`) and $`J_+K` (row $`d`); in the row $`r_\pm+j` the recursion head has length $`d-j`, and
$`h_{r_\pm+j,i}=c_\pm h_{r_\pm+j-1,i+1}+\Gamma\phi_{r_\pm+j,i}` there. In the gaps
$`h_{r,i}=\gamma\rho^i\phi_{r,i}`. The operator $`S` moves one box to the right along the chain
basis, and $`S^P` moves one row down; on the copy heads $`S^PJ_\pm\approx c_\pm J_\pm t`.

{blueprint_decl Subset.separation (displayLabel := "3.1")}

_Proof._ _Step 1: the grid._ We use the scheme of Section {ref "subsec:grid"}[2.b] with $`2d` rows
of length $`P`, $`\ell=1` and $`\rho=(1+\tau)^{1/d}`. The rows form two groups of $`d` rows each;
the first rows of the groups are $`r_-=0` and $`r_+=d`, and they have copy heads with isometries
$`J_-` and $`J_+`. The row $`r_\pm+j`, $`1\le j<d`, has a recursion head of length $`d-j` with the
polynomial $`a(z)=c_\pm z`, where $`c_\pm=\pm\lambda`. Multiplication by $`z` uses column $`i+1` of
the preceding row to form column $`i` of the new head. The head therefore loses one column at each
step and ends with a single column in the last row of each group. The scales are powers of one
number $`u\in(0,1)`, fixed at the beginning of Step 2:
$$`\begin{array}{c|c|c|c|c|c} \text{group}&\text{first row}&\text{copy scale }s&\text{coefficient}&
\text{head scale }\Gamma&\text{gap scale }\gamma\\ \hline -&r_-=0&1&c_-=-\lambda&u&u^2\\ +&r_+=d&u^3&c_+=+\lambda&u^4&u^5
\end{array}`
Thus, for $`0\le j<d` and $`0\le i<P` (see Figure 1),
$$`\begin{aligned} h_{r_\pm,i}&=sJ_\pm t^ie &&(i<d),\\
h_{r_\pm+j,i}&=c_\pm\,h_{r_\pm+j-1,i+1}+\Gamma\phi_{r_\pm+j,i}&&(j\ge1,\ i+j<d),\\
h_{r_\pm+j,i}&=\gamma\rho^i\phi_{r_\pm+j,i}&&(i+j\ge d). \end{aligned} \tag{3.1}`
The ratio $`\Gamma/s=u` controls the error of $`S^P` on each copy head, and $`\gamma/\Gamma=u`
controls the contribution of each recursion head to the boundary sum. The copy scale of the second
group divided by the gap scale of the first is also $`u`. This controls the part of $`S^P` that
carries gap coordinates of the first group into the second copy head. Let $`S` and $`D` be the
operators of Section {ref "sec:rows"}[2]. Part (a) holds by the definition of $`D`.

_Step 2: the choice of $`u` and $`P_0`, and the boundary sum._ Put
$$`C_1=\max\{(1+\tau)\kappa,(1+\tau)(1+\lambda)\},\qquad M_0=(1+\lambda)^d(\kappa'+1),`
$$`C_2=2\kappa(3+\kappa')+2d^2\bigl[(1+\tau)(1+\lambda)+\kappa'\bigr]`
(the constant $`C_2` is used in Step 3). These numbers depend only on $`d`, $`\tau`, $`\lambda`,
$`\kappa` and $`\kappa'`. Fix $`u\in(0,1)` with
$$`(4d-1)C_1u\le\frac{\eta}{2(d+1)B^2}\qquad\text{and}\qquad C_2u\le1,`
where $`B` is as in Lemma {bpref "lem:low-power"}[2.2]. Then let $`P_0\ge d+2` be so large that
$`M_0\le u^6\rho^{P_0-1}`, and let $`P\ge P_0`; thus $`M_0\le u^6\rho^{P-1}`.

We estimate the three sums in (2.8). A copy head contributes at most
$`\kappa\gamma\rho^d/s\le(1+\tau)\kappa u^2`. For the recursion head of row $`r_\pm+j`, the vector
in (2.8) is $`g_{r_\pm+j,d-j}-c_\pm\,h_{r_\pm+j-1,d-j+1}`. The second term is a gap vector of row
$`r_\pm+j-1`, whose head has length $`d-j+1`. Both terms are multiples of coordinate vectors, in the
columns $`d-j` and $`d-j+1`, which are at most $`d` because $`j\ge1`. Their norms are therefore at
most $`\gamma\rho^d\le(1+\tau)\gamma` and $`\lambda\gamma\rho^d\le\lambda(1+\tau)\gamma`, so the
contribution is at most $`(1+\tau)(1+\lambda)\gamma/\Gamma=(1+\tau)(1+\lambda)u`. For the row ends,
iterate (3.1): $`h_{r_\pm+j,0}=c_\pm^jh_{r_\pm,j}+\Gamma\sum_{k<j}c_\pm^k\phi_{r_\pm+j-k,k}`, so
that
$$`\lVert h_{r_\pm+j,0}\rVert\le\lambda^js\kappa'+\Gamma\sum_{k<j}\lambda^k \le M_0\qquad(0\le
j<d).`
This bounds the first vector of every row. For $`j=0` in the second group it is the vector
$`h_{d,0}=u^3J_+e`, of norm at most $`\kappa'\le M_0`, which is the image of the last coordinate of
row $`d-1`. The gap scale of a row is $`u^2` in the first group (including row $`d-1`) and $`u^5` in
the second, hence at least $`u^5` in all cases. Since $`M_0\le u^6\rho^{P-1}`, every row end
therefore contributes at most $`M_0/(u^5\rho^{P-1})\le u`. There are $`2` copy heads, $`2(d-1)`
recursion heads and $`2d-1` row ends, and each contributes at most $`C_1u`. Altogether
$$`\beta\le(4d-1)C_1u\le\frac{\eta}{2(d+1)B^2},`
and (2.7) and Lemma {bpref "lem:low-power"}[2.2] give (b).

_Step 3: one whole row._ We compute $`S^P` on the coordinates by Lemma
{bpref "lem:coordinates"}[2.1](b). Let
$$`Z=J_+tJ_+^*-J_-tJ_-^* .`
_Copy heads._ $`S^PJ_\pm t^ie=s^{-1}h_{r_\pm+1,i}`. If $`i<d-1`, this differs from $`c_\pm J_\pm
t^{i+1}e` by $`(\Gamma/s)\phi_{r_\pm+1,i}`, of norm $`u`. If $`i=d-1` and $`d\ge2`, the target
$`c_\pm J_\pm t^de` vanishes and $`s^{-1}h_{r_\pm+1,d-1}` is a gap vector of norm at most
$`(1+\tau)\gamma/s=(1+\tau)u^2`. If $`d=1` there are no recursion rows: $`S^PJ_-e=u^3J_+e` and
$`S^PJ_+e=0`. In all cases $`\lVert(S^PJ_\pm-c_\pm J_\pm t)t^ie\rVert\le(3+\kappa')u` for $`i<d`,
and hence
$$`\lVert S^PJ_\pm-c_\pm J_\pm t\rVert\le\kappa(3+\kappa')u . \tag{3.2}`
_Recursion heads._ For $`j\ge1` and $`i+j<d`, (2.6) reads
$`S^P\phi_{r_\pm+j,i}=\Gamma^{-1}(h_{r_\pm+j+1,i}-c_\pm\,h_{r_\pm+j,i+1})`. If $`i+j+1<d`, this is
$`\phi_{r_\pm+j+1,i}`, by (3.1). If $`i+j+1=d`, then $`h_{r_\pm+j,i+1}` is a gap vector of norm at
most $`(1+\tau)\gamma`, and $`h_{r_\pm+j+1,i}` is a gap vector of norm at most $`(1+\tau)\gamma` if
$`j<d-1`, the vector $`h_{d,0}=u^3J_+e` if $`j=d-1` in the first group, and $`0` if $`j=d-1` in the
second group. So in this case $`\lVert S^P\phi_{r_\pm+j,i}\rVert\le[(1+\tau)(1+\lambda)+\kappa']u`.

_Gaps._ $`S^P\phi_{r,i}=(\gamma_r\rho^i)^{-1}h_{r+1,i}`. If the rows $`r` and $`r+1` belong to the
same group, this is $`\phi_{r+1,i}`, because the heads become shorter. For $`r=d-1` it is
$`u^3\phi_{d,i}` if $`i\ge d`, and $`u\rho^{-i}J_+t^ie`, of norm at most $`\kappa'u`, if $`1\le
i<d`. For $`r=2d-1` it is $`0`.

Write $`r=r_\pm+j`, where $`0\le j<d` is the row offset in its group. Define $`Y` on the coordinates
by
$$`Y\phi_{r,i}= \begin{cases} \phi_{r+1,i}, & j<d-1,\quad i\ge d-j,\\ \phi_{r+1,i}, & 1\le
j<d-1,\quad i<d-j-1,\\ u^3\phi_{d,i}, & r=d-1,\quad i\ge d,\\ 0, & \text{otherwise}. \end{cases}`
The first two cases are the gaps and the interiors of recursion heads within a group. The third is
the gap above the next group in columns $`i\ge d`. The non-zero columns of $`Y` are multiples, of
modulus at most one, of distinct coordinate vectors, so $`\lVert Y\rVert\le1`. The operator
$`X=S^P-\lambda Z-Y` vanishes on the coordinates $`\phi_{r,i}` with $`i\ge d`. By (3.2) its
restrictions to $`J_-K` and to $`J_+K` have norms at most $`\kappa(3+\kappa')u`, and each of the
remaining coordinates (those with $`i<d` outside the copy heads; there are $`2d(d-1)<2d^2` of them)
is mapped to a vector of norm at most $`[(1+\tau)(1+\lambda)+\kappa']u`. Hence $`\lVert X\rVert\le
C_2u`, with $`C_2` as in Step 2. Since $`C_2u\le1`, we get $`\lVert S^P-\lambda Z\rVert\le\lVert
Y\rVert+\lVert X\rVert\le2`, which is (c). Table 2 lists all the cases of this step; every
coordinate $`\phi_{r,i}` occurs in exactly one of its rows.

:::table +header
*
  * Coordinates $`\phi_{r,i}`, $`r=r_\pm+j`
  * $`S^P\phi_{r,i}`
  * $`Y\phi_{r,i}`
  * bound for $`X`
*
  * copy heads: $`j=0`, $`i<d`
  * see (3.2)
  * $`0`
  * $`\lVert X|_{J_\pm K}\rVert\le\kappa(3+\kappa')u`
*
  * gaps inside a group: $`j<d-1`, $`i\ge d-j`
  * $`\phi_{r+1,i}`
  * $`\phi_{r+1,i}`
  * $`X\phi_{r,i}=0`
*
  * interior of a recursion head: $`1\le j<d-1`, $`i<d-j-1`
  * $`\phi_{r+1,i}`
  * $`\phi_{r+1,i}`
  * $`X\phi_{r,i}=0`
*
  * last coordinate of a recursion head: $`j\ge1`, $`i=d-j-1`
  * $`\Gamma^{-1}(h_{r+1,i}-c_\pm h_{r,i+1})`
  * $`0`
  * $`\lVert X\phi_{r,i}\rVert\le[(1+\tau)(1+\lambda)+\kappa']u`
*
  * gap of row $`d-1`, columns $`i\ge d`
  * $`u^3\phi_{d,i}`
  * $`u^3\phi_{d,i}`
  * $`X\phi_{r,i}=0`
*
  * gap of row $`d-1`, columns $`1\le i<d`
  * $`u\rho^{-i}J_+t^ie`
  * $`0`
  * $`\lVert X\phi_{r,i}\rVert\le\kappa'u`
*
  * gap of row $`2d-1`
  * $`0`
  * $`0`
  * $`X\phi_{r,i}=0`
:::

*Table 2.* Step 3 of the proof of Proposition {bpref "prop:sep-step"}[3.1]: the action of $`S^P`, of
$`Y` and of $`X=S^P-\lambda Z-Y` on the coordinates. The operator $`Z` vanishes outside the copy
heads, where $`\lambda ZJ_\pm=c_\pm J_\pm t`. Outside the copy heads, $`X` is non-zero on at most
$`3(d-1)` coordinates.

_Step 4: splitting._ Put $`D_\pm=J_\pm t^2J_\pm^*` and $`R=S^P/\lambda`. Since the two copies are
orthogonal, $`Z^2=D_++D_-` and $`DZ=D_+-D_-`. Moreover $`\lVert Z\rVert=\lVert t\rVert\le B` (if
$`d=1`, then $`t=0` and $`Z=0`), so by (b) $`\lVert(S-D)Z\rVert\le\eta B`, $`\lVert
R-Z\rVert\le2/\lambda` by (c), and $`\lVert S\rVert\le B+1` by (b). As $`\lambda\ge2`,
$$`\begin{align*} \lVert R^2-(D_++D_-)\rVert &\le2\lVert Z\rVert\lVert R-Z\rVert+\lVert
R-Z\rVert^2\le(4B+2)/\lambda, \\ \lVert SR-(D_+-D_-)\rVert &\le\lVert S\rVert\lVert
R-Z\rVert+\lVert(S-D)Z\rVert\le(2B+2)/\lambda+\eta B . \end{align*}`
Hence the operators $`R_\pm=(R^2\pm SR)/2` satisfy $`\lVert R_\pm-D_\pm\rVert\le\varpi`. They are
polynomials in $`S`: $`R_\pm` is the value at $`S` of
$`(\lambda^{-2}z^{2P}\pm\lambda^{-1}z^{P+1})/2`, which is divisible by $`z^2` and has coefficient
norm at most $`1/\lambda`.

If $`d\le2`, then $`p_\pm=0`, because $`p_\pm` is divisible by $`z^2` and has degree less than $`d`;
in this case $`g=0` satisfies (d). Let $`d\ge3`, and write $`p_\pm=z^2\tilde p_\pm`, so that
$`\lvert\tilde p_\pm\rvert_1\le\theta`. Then $`\lVert t^2\rVert\le B` and $`\lVert\tilde
p_\pm(t)\rVert\le B\theta`, and (2.10) gives $`\lVert\tilde p_\pm(S)\rVert\le(B+1)\theta`. By
(2.11),
$$`\lVert\tilde p_\pm(S)R_\pm-J_\pm p_\pm(t)J_\pm^*\rVert \le(B+1)\theta\varpi +\lVert(\tilde
p_\pm(S)J_\pm-J_\pm\tilde p_\pm(t))\,t^2J_\pm^*\rVert \le\theta\bigl[(B+1)\varpi+\eta B\bigr].`
Let $`G_0=\tilde p_+(S)R_++\tilde p_-(S)R_-` and $`A_0=J_+p_+(t)J_+^*+J_-p_-(t)J_-^*`; the latter is
a contraction, and $`\lVert G_0-A_0\rVert\le2\theta[(B+1)\varpi+\eta B]`. The operator $`G_0` is the
value at $`S` of a polynomial divisible by $`z^2` with coefficient norm at most $`2\theta/\lambda`.
Take its residue modulo $`z^{2dP}` and divide it by $`\max\{1,\lVert G_0\rVert\}`; let $`g` be the
result. Then $`\lVert g(S)-G_0\rVert=\max\{\lVert G_0\rVert-1,0\}\le\lVert G_0-A_0\rVert`, since
$`A_0` is a contraction, and (d) follows.

_Step 5: reach._ Number the chain basis by $`rP+i`, and put $`k_0=(d-1)P+1`. Every chain vector of
index at least $`k_0` is orthogonal to $`J_-K`: in the first group, a head vector $`h_{j,i}` has
$`i+j<d`, hence index at most $`(d-1)P`; the other chain vectors of that group are multiples of gap
coordinates; and the chain vectors of the second group lie in the span of its coordinates. Therefore
$`\operatorname{ran} S^{k_0}\perp J_-K`. On the other hand the vectors $`h_{d,0},\ldots,h_{d,d-1}`
span $`J_+K` and have indices at least $`dP\ge k_0+1`, so $`J_+K\subseteq\operatorname{ran}
S^{k_0+1}`.

Let $`v,w` be as in (e). Since $`J_-^*v\ne0`, the first non-zero coefficient of $`v` in the chain
basis has an index $`k<k_0`. Write $`v=S^kf(S)h_{0,0}` with $`f(0)\ne0`. Since $`S` is nilpotent,
$`f(S)` is invertible and its inverse is a polynomial in $`S`, so
$$`\{g(S)v:g\in z^2\mathbb C[z]\}=\operatorname{ran} S^{k+2}\supseteq\operatorname{ran} S^{k_0+1}
\supseteq J_+K.`
Take $`g_0\in z^2\mathbb C[z]` with $`g_0(S)v=J_+J_+^*w`; then $`\langle g_0(S)v,w\rangle=\lVert
J_+^*w\rVert^2>0`. Reducing $`g_0` modulo $`z^{2dP}` and multiplying it by a small positive number
gives a polynomial $`g_{v,w}` with $`\lvert g_{v,w}\rvert_1\le\theta'`, $`\lVert
g_{v,w}(S)\rVert\le1` and $`\operatorname{Re}\langle g_{v,w}(S)v,w\rangle =: \mu_{v,w} >0`. By
continuity, the real part of the pairing with $`g_{v,w}(S)` is at least $`\mu_{v,w}/2` on an open
neighbourhood $`N_{v,w}` of $`(v,w)` in $`E\times E`. The set
$$`\left\{(v,w) \in E\times E: \lVert v\rVert,\lVert w\rVert\le2 \text{ and }
\lVert\sqrt2J_-^*v\rVert,\lVert\sqrt2J_+^*w\rVert\ge\frac12 \right\}`
is compact, being closed and bounded in the finite-dimensional space $`E\times E`, and contains
$`(J_-\psi,J_+\psi)` for every unit vector $`\psi\in K`. It is covered by the open sets $`N_{v,w}`;
choose a finite subcover $`N_{v_1,w_1},\ldots,N_{v_s,w_s}`. Since the set is non-empty, $`s\ge1`,
and $`\mu=\frac12\min_{1\le i\le s}\mu_{v_i,w_i}>0` has the required property: every pair $`(v,w)`
of the set lies in some $`N_{v_i,w_i}`, and then $`g=g_{v_i,w_i}` satisfies
$`\operatorname{Re}\langle g(S)v,w\rangle\ge\mu_{v_i,w_i}/2\ge\mu`. The number $`\mu` is obtained by
compactness, and no estimate for it is available; it depends on $`\theta'` and on the whole block
$`(E,S,J_-e)`, in particular on $`P`. □

_Two comments on Proposition {bpref "prop:sep-step"}[3.1]._ Two features of the separation step may
look paradoxical at first sight. Both are essential in Section {ref "sec:tower"}[5].

_Small norm, large powers._ The operator $`S` is a small perturbation of $`D`: by part (b), $`\lVert
S\rVert\le\max\{\lVert t\rVert,1+\tau\}+\eta` and, since $`D^dJ_\pm=J_\pm t^d=0`, also $`\lVert
S^dJ_\pm\rVert\le\eta`. Nevertheless part (c) gives $`\lVert S^P\rVert\ge\lambda\lVert t\rVert-2`,
which is large when $`\lambda` is large and $`t\ne0`. The explanation is that $`S^d` maps a copy
head into the gap of its row: $`S^dJ_\pm t^ie` is the gap vector
$`(\gamma/s)\rho^{d+i}\phi_{r_\pm,d+i}`, of norm about $`u^2`. Each further application of $`S`
multiplies a gap vector by $`\rho`, and after $`P` steps in all the chain has reached the next row,
where $`S^PJ_\pm t^ie=s^{-1}h_{r_\pm+1,i}=c_\pm J_\pm t^{i+1}e+u\,\phi_{r_\pm+1,i}` for $`i<d-1`.
The growth by a power of $`\rho` along the gap makes this possible, and $`\rho=(1+\tau)^{1/d}` is so
close to $`1` that this growth is not seen by the powers $`S^k` with $`k\le d` (Lemma
{bpref "lem:low-power"}[2.2]). Note that the bound in (c) does not depend on $`\lambda`; the price
for a large $`\lambda` is a large minimal row length $`P_0`.

_Small coefficients, large values._ The polynomial $`g` in part (d) has coefficient norm at most
$`2\theta/\lambda`, smaller than that of $`p_\pm` by the factor $`2/\lambda`, although $`g(S)` is as
large as $`p_\pm(t)`. The reason is that $`g` is built from the high powers $`z^{2P}` and $`z^{P+1}`
with coefficients of order $`\lambda^{-2}` and $`\lambda^{-1}`, while $`S^{2P}` and $`S^{P+1}` have
norms of order $`\lambda^2` and $`\lambda`. For instance, for $`d=3` the admissible polynomials are
$`p_\pm=a_\pm z^2` with $`\lvert a_\pm\rvert\le\theta` and $`\lvert a_\pm\rvert\lVert
t^2\rVert\le1`, and, before the final normalisation, the proof gives
$$`g(z)=\frac{a_++a_-}{2\lambda^2}\,z^{2P}+\frac{a_+-a_-}{2\lambda}\,z^{P+1}, \qquad g(S)\approx
a_+J_+t^2J_+^*+a_-J_-t^2J_-^*,`
because $`S^{2P}\approx\lambda^2(J_+t^2J_+^*+J_-t^2J_-^*)` and
$`S^{P+1}\approx\lambda(J_+t^2J_+^*-J_-t^2J_-^*)`, with errors which are small compared with
$`\lambda^2` and $`\lambda` when $`\lambda` is large and $`\eta` is small. Thus the coefficient norm
of a polynomial controls its values at $`S` only through the powers of degree at most $`d`, as in
Lemma {bpref "lem:low-power"}[2.2]; it gives no information on the higher powers. For this reason
the coefficient bounds $`\theta_n` of Section {ref "sec:tower"}[5] can tend to zero rapidly while
the pairings produced by part (e) stay bounded below.
