import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.Conversion

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open Subset

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The conversion step" =>
%%%
tag := "sec:conversion"
htmlSplit := .never
%%%

Let $`(K,t,e)` be a block and $`q` a polynomial. We embed $`K` as the head of the first row of a
grid in such a way that the row shift $`S^c` has compression $`q(t)` to that head, differs little
from $`q(t)` there, and has a controlled norm on the whole grid.

First consider the untapered recursion $`h_{r,i}=\sum_jq_jh_{r-1,i+j}+G_r\phi_{r,i}` in the rows
$`r=1,\ldots,m`, with head scales $`G_r` in geometric progression of ratio $`\vartheta`. On the
heads of the rows $`1\le r<m`, the row shift satisfies $`S^c\phi_{r,i}=\vartheta\phi_{r+1,i}`. On
the last head the recursion stops, and $`S^c\phi_{m,i}=-G_m^{-1}\sum_jq_jh_{m,i+j}` is a remainder
which need not be small. For instance, when $`q=1` it equals $`-h_{m,i}/G_m`, which has norm at
least one, since $`h_{m,i}` has the component $`G_m\phi_{m,i}` in row $`m`. We therefore multiply
the coefficients in row $`r` by a weight $`w_r` which decreases linearly from $`1` to $`0`, so that
the remainder on the last head vanishes. The error on each intermediate head is then $`O(m^{-1})`.
The heads are mutually orthogonal domains, so the error on their sum is $`O(m^{-1/2})`. The grid is
shown in Figure 2.

![Figure 2](figures/conversion.svg)

*Figure 2.* The conversion grid for $`d=3` (Proposition {bpref "prop:conversion"}[4.1]). The head
weights $`w_r` decrease linearly from $`1` to $`0`. On the old head $`S^cJ\approx Jq(t)`. On each
intermediate head $`S^c` approximates $`\vartheta` times the isometry onto the next head (arrows).
The gaps shift isometrically to the next gap, and $`S^c` vanishes on the last row.

{blueprint_decl Subset.conversion (displayLabel := "4.1")}

_Proof._ _The grid._ We use the scheme of Section {ref "subsec:grid"}[2.b] with $`m+1` rows of
length $`c>d+\ell`. Row $`0` has a copy head with isometry $`J` and scale $`1`. The rows
$`r=1,\ldots,m` have recursion heads of length $`d`, with
$$`a_r(z)=w_rq(z),\qquad w_r=\frac{m-r}{m-1},\qquad \Gamma_r=G_r:=\Gamma\vartheta^{r-1}.`
All gap scales are equal to $`\gamma`. Thus
$$`h_{0,i}=Jt^ie,\qquad h_{r,i}=w_r\sum_{j=0}^{\ell}q_j\,h_{r-1,i+j}+G_r\phi_{r,i} \quad(1\le r\le
m),\qquad(0\le i<d), \tag{4.1}`
and $`h_{r,i}=\gamma\rho^i\phi_{r,i}` for $`d\le i<c`. Note that $`w_1=1` and $`w_m=0`. Part (a)
holds by the definition of $`D`.

_The size of the rows._ Put $`d'=d+\ell` and let $`F` be the truncated shift of weight $`1` on
$`\mathbb C^{d'}`, with basis $`e'_0,\ldots,e'_{d'-1}`, and $`\Pi_d` the projection onto the span of
$`e'_0,\ldots,e'_{d-1}`. Then
$$`\lVert q(F)\rVert\le\lVert q\rVert_{\mathbb D} . \tag{4.2}`
Indeed, the matrix of $`q(F)` is the upper left $`d'\times d'` corner of the lower triangular
Toeplitz matrix $`(q_{k-i})_{k,i\ge0}`, where $`q_k=0` for $`k<0` and for $`k>\deg q`. This Toeplitz
matrix represents multiplication by $`q` on the Hardy space $`H^2` in the basis $`1,z,z^2,\ldots`.
The span of $`1,z,\ldots,z^{d'-1}` is the orthogonal complement of the shift-invariant subspace
$`z^{d'}H^2`, so the compression of the shift to it is $`F` and the compression of the
multiplication by $`q` is $`q(F)`; hence $`\lVert q(F)\rVert\le\max_{z\in\mathbb T}\lvert
q(z)\rvert=\lVert q\rVert_{\mathbb D}`, by the maximum modulus principle. For $`0\le r\le m` define
$`\Upsilon_r\colon\mathbb C^{d'}\to E` by $`\Upsilon_re'_i=h_{r,i}`. Since $`i+j<d'` for $`i<d` and
$`j\le \ell`, (4.1) says that
$$`\Upsilon_r=w_r\Upsilon_{r-1}q(F)\Pi_d+\Delta_r\qquad(1\le r\le m),`
where $`\Delta_r` maps $`e'_i` to $`G_r\phi_{r,i}` for $`i<d` and to $`\gamma\rho^i\phi_{r,i}` for
$`d\le i<d'`. We assume from now on that
$$`\gamma\rho^{d'}\le\Gamma\le1 . \tag{4.3}`
Then $`\lVert\Delta_r\rVert\le G_r`, since $`G_r\ge G_1=\Gamma` (recall that $`\vartheta>1`). For a
unit vector $`x=\sum_{i<d'} x_i e'_i`, the head component of $`\Upsilon_0x` has norm at most
$`\sum_{i<d}\lvert x_i\rvert\lVert t^ie\rVert\le\kappa'`. Its orthogonal gap component has norm at
most $`\gamma\rho^{d'}\le1`, since the gap coordinates are orthonormal. Thus
$`\lVert\Upsilon_0\rVert\le\sqrt{(\kappa')^2+1}\le\kappa'+1`.

Put $`M=\lVert q\rVert_{\mathbb D}` and $`L=q(F)\Pi_d`, so that
$`\Upsilon_r=w_r\Upsilon_{r-1}L+\Delta_r`. In the basis $`e'_0,\ldots,e'_{d'-1}` the matrix of $`L`
is lower triangular, with $`q(0)` on the first $`d` diagonal entries and zero on the others; hence
the spectral radius of $`L` is $`\lvert q(0)\rvert<\vartheta`. Fix a number $`b` with $`\lvert
q(0)\rvert<b<\vartheta`. By the spectral radius formula there is a constant $`C_b\ge1`, depending
only on $`q`, $`d'` and $`b`, such that $`\lVert L^k\rVert\le C_bb^k` for all $`k\ge0`. Iterating
the recursion gives
$$`\Upsilon_r=w_r\cdots w_1\,\Upsilon_0L^r +\sum_{j=1}^{r}w_r\cdots w_{j+1}\,\Delta_jL^{r-j}
\qquad(1\le r\le m),`
and therefore, since $`0\le w_j\le1` and $`\lVert\Delta_j\rVert\le G_j`,
$$`\lVert\Upsilon_r\rVert\le C_bb^r(\kappa'+1)+C_b\sum_{j=1}^{r}G_jb^{r-j}.`
Dividing by $`G_r=\Gamma\vartheta^{r-1}`, and using $`G_j/G_r=\vartheta^{-(r-j)}` and
$`b<\vartheta`, we obtain
$$`\frac{\lVert\Upsilon_r\rVert}{G_r}\le K_1:=\frac{C_b\vartheta(\kappa'+1)}{\Gamma} +\frac{C_b}{1-b/\vartheta}\qquad(1\le
r\le m). \tag{4.4}`
The constant $`K_1` does not depend on $`m`, $`\gamma` or $`c`. (If $`\lVert q\rVert_{\mathbb
D}<\vartheta`, the bound $`\lVert L^k\rVert\le\lVert q\rVert_{\mathbb D}^k` from (4.2) can be used
instead, and gives (4.4) with $`C_b=1` and $`b=\lVert q\rVert_{\mathbb D}`. The point of using the
spectral radius of $`L` rather than its norm is that $`\vartheta` may be chosen close to
$`\max\{1,\lvert q(0)\rvert\}`, whatever the size of $`\lVert q\rVert_{\mathbb D}`; see Proposition
{bpref "prop:sharp"}[4.2].)

_The row shift._ Let $`A` be the operator on $`E` defined as follows: $`AJ=Jq(t)`;
$`A\phi_{r,i}=\phi_{r+1,i}` on the gaps of the rows $`r<m`; $`A\phi_{r,i}=\vartheta\phi_{r+1,i}` on
the heads of the rows $`1\le r<m`; and $`A=0` on the head and on the gap of row $`m`. The three
non-zero parts of $`A` have mutually orthogonal domains, and mutually orthogonal ranges, so
$$`\lVert A\rVert\le\max\{\lVert q(t)\rVert,\vartheta\},\qquad AJ=Jq(t),\qquad A^*J=Jq(t)^*.
\tag{4.5}`
We compare $`S^c` with $`A` by Lemma {bpref "lem:coordinates"}[2.1](b). On the gaps, $`S^c=A`. On
the head of row $`m`, (2.6) gives
$`S^c\phi_{m,i}=G_m^{-1}(h_{m+1,i}-w_m\sum_jq_jh_{m,i+j})=0=A\phi_{m,i}`, since $`h_{m+1,i}=0` by
the convention at the end of the grid and $`w_m=0`. On the head of a row $`1\le r<m`, (2.6) and
(4.1) for the row $`r+1` give
$$`(S^c-A)\phi_{r,i}=\frac{w_{r+1}-w_r}{G_r}\sum_{j=0}^{\ell}q_jh_{r,i+j}
=-\frac1{(m-1)G_r}\,\Upsilon_rq(F)e'_i\qquad(i<d).`
By (4.2) and (4.4), the restriction of $`S^c-A` to this head has norm at most $`MK_1/(m-1)`. These
$`m-1` heads are mutually orthogonal: if $`x=\sum_{r=1}^{m-1}x_r` with $`x_r` in the head of row
$`r`, then by the Cauchy–Schwarz inequality
$$`\lVert(S^c-A)x\rVert\le\frac{MK_1}{m-1}\sum_{r=1}^{m-1}\lVert x_r\rVert
\le\frac{MK_1}{\sqrt{m-1}}\,\lVert x\rVert .`
(The images of different heads under $`S^c-A` are not orthogonal, which is why only the factor
$`(m-1)^{-1/2}` is gained.) Finally, on the head of row 0, $`S^cJt^ie=h_{1,i}`, and by (4.1) with
$`w_1=1` the difference $`h_{1,i}-Jq(t)t^ie` consists of $`\Gamma\phi_{1,i}` and of the gap vectors
$`q_jh_{0,i+j}` with $`i+j\ge d`. These vectors are orthogonal to $`JK`, which gives
$`J^*S^cJ=q(t)`, and their sum has norm at most $`\Gamma+\gamma\rho^{d'}\lvert q\rvert_1`.
Altogether
$$`\lVert S^c-A\rVert\le\kappa\bigl(\Gamma+\gamma\rho^{d'}\lvert q\rvert_1\bigr) +\frac{MK_1}{\sqrt{m-1}}
. \tag{4.6}`

_The boundary sum._ In (2.8), the copy head contributes at most $`\kappa\gamma\rho^d`. For the head
of row $`r\ge1`, the vector is $`g_{r,d}-w_r\sum_{j=0}^{\ell}q_jh_{r-1,d+j}`, a combination of gap
vectors in columns at most $`d'`; so this head contributes at most $`\gamma\rho^{d'}(1+\lvert
q\rvert_1)/G_r`. For the row ends, $`\lVert h_{r+1,0}\rVert\le\lVert\Upsilon_{r+1}\rVert\le
K_1G_{r+1}\le K_1G_m` by (4.4) and $`G_1\le\cdots\le G_m`. Hence
$$`\beta\le\kappa\gamma\rho^d +\frac{\gamma\rho^{d'}(1+\lvert q\rvert_1)}{\Gamma(1-\vartheta^{-1})} +\frac{mK_1\Gamma\vartheta^{m-1}}{\gamma\rho^{c-1}}
. \tag{4.7}`

_The choice of the parameters._ Let $`\Gamma=\min\{1,\eta/(4\kappa)\}`. With $`K_1` given by (4.4),
let $`m\ge2` be an integer with $`MK_1/\sqrt{m-1}\le\eta/2`. Put $`\delta=\eta/(2(d+1)B^2)` with
$`B` as in Lemma {bpref "lem:low-power"}[2.2]. Choose $`\gamma>0` so small that (4.3) holds, that
$`\kappa\gamma\rho^{d'}\lvert q\rvert_1\le\eta/4`, and that the sum of the first two terms of (4.7)
is at most $`\delta/2`. Since $`\rho>1`, we can now choose an integer $`c>d+\ell` so large that
$$`\gamma\rho^{c-1}\ge \frac{2mK_1\Gamma\vartheta^{m-1}}{\delta}.`
Then (4.7) gives $`\beta\le\delta`. Thus (2.7) and Lemma {bpref "lem:low-power"}[2.2] give (b),
while (4.6) gives $`\lVert S^c-A\rVert\le\eta`. Together with (4.5) this gives (d) and the forward
bound in (c). Since $`JK` reduces $`A`, we have $`A^*J=Jq(t)^*`, so the adjoint bound in (c) follows
from $`\lVert(S^c-A)^*J\rVert\le\eta`. □

On an intermediate head, $`A` is $`\vartheta` times an isometry, so the estimate $`\lVert
S^c-A\rVert\le\eta` gives $`\lVert S^c\rVert\ge\vartheta-\eta` for the grids constructed above. Thus
the bound in part (d) cannot be improved by more than $`2\eta`, and the size of $`\vartheta`
matters. Had we estimated $`\lVert L^k\rVert` by $`\lVert q\rVert_{\mathbb D}^k` in the proof, we
would have needed $`\vartheta>\lVert q\rVert_{\mathbb D}`, and then $`\lVert S^c\rVert>\lVert
q\rVert_{\mathbb D}-\eta`. When $`\lVert q\rVert_{\mathbb D}>\max\{1,\lVert q(t)\rVert\}`, for
instance for $`q(z)=2z` and $`\lVert t\rVert<\frac12`, this exceeds the optimal value
$`\max\{1,\lVert q(t)\rVert\}` for small $`\eta`. Under the hypothesis $`\vartheta>\max\{1,\lvert
q(0)\rvert\}` of Proposition {bpref "prop:conversion"}[4.1] the optimal value can be attained up to
$`\eta`. This is the form of the conversion step which is used in the proof of Theorem A.

{blueprint_decl Subset.sharp_conversion (displayLabel := "4.2")}

_Proof._ _The upper bound._ Since $`t` is nilpotent, the spectrum of $`q(t)` is $`\{q(0)\}`, and so
$`\lvert q(0)\rvert\le\lVert q(t)\rVert`. Apply Proposition {bpref "prop:conversion"}[4.1] with
$`\vartheta=\max\{1,\lvert q(0)\rvert\}+\eta/2`, which satisfies its hypothesis, and with the
tolerance $`\eta/2` in place of $`\eta`. Parts (a)–(c) then hold with tolerance $`\eta/2\le\eta`,
and part (d) gives
$$`\lVert S^c\rVert\le\max\bigl\{\lVert q(t)\rVert,\max\{1,\lvert q(0)\rvert\}+\eta/2\bigr\}+\eta/2
\le\max\{1,\lVert q(t)\rVert\}+\eta .`

_The lower bound._ For every conversion grid as in the proof of Proposition
{bpref "prop:conversion"}[4.1], the exact compression $`J^*S^cJ=q(t)` gives $`\lVert
S^c\rVert\ge\lVert q(t)\rVert`. Moreover $`S^c` acts isometrically from the gap of row $`0` onto the
gap of row $`1`, and these gaps have length $`c-d>0`; so $`\lVert S^c\rVert\ge1`. □

{blueprint_decl Subset.conversion_theta_one (displayLabel := "4.3")}
