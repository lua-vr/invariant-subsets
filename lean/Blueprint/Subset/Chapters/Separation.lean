import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.Separation

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open Subset

set_option verso.blueprint.foldCodeBlocks true
set_option verso.docstring.allowMissing true

#doc (Manual) "The separation step" =>
%%%
htmlSplit := .never
%%%

The separation step produces two orthogonal copies of a block on which polynomial tests can be
chosen independently. The new matrix $`S` acts approximately as $`t` on both copies, while a high
power $`S^P` acts approximately as $`-\lambda t` on the first and as $`+\lambda t` on the second. The
square of $`S^P/\lambda` then has the same sign on both copies and its product with $`S` has
opposite signs; adding and subtracting these two polynomials in $`S` separates the two copies of
$`t^2`. This is why the tests are polynomials divisible by $`z^2`.

:::definition "IspMinimal.Alg2" (lean := "IspMinimal.Alg2")
For an operator $`t`, $`t^2\mathbb C[t] = \{g(t) : g \in z^2\mathbb C[z]\}`.
:::

{blueprint_decl Subset.separation}

_Step 1: the grid._ The grid has $`2d` rows of length $`P`, $`\ell = 1` and
$`\rho = (1+\tau)^{1/d}`. The rows form two groups of $`d` rows; the first rows $`r_- = 0` and
$`r_+ = d` of the groups have copy heads with isometries $`J_-` and $`J_+`, and the row
$`r_\pm + j`, $`1 \le j < d`, has a recursion head of length $`d - j` with the polynomial
$`c_\pm z`, $`c_\pm = \pm\lambda`. The scales are powers of one number $`u \in (0,1)`: copy scale
$`1`, head scale $`u` and gap scale $`u^2` in the first group, and $`u^3`, $`u^4`, $`u^5` in the
second. Part (a) holds by the definition of $`D`.

In Lean: {name}`SepParams`, {name}`Grid.Group.h_step`.

{docstring SepParams}

{docstring Grid.Group.h_step}

_Step 2: the boundary sum._ With $`C_1 = \max\{(1+\tau)\kappa, (1+\tau)(1+\lambda)\}` and
$`M_0 = (1+\lambda)^d(\kappa' + 1)`, fix $`u` with $`(4d-1)C_1u \le \eta/(2(d+1)B^2)` and
$`C_2u \le 1`, and then $`P_0 \ge d + 2` with $`M_0 \le u^6\rho^{P_0 - 1}`. A copy head contributes
at most $`(1+\tau)\kappa u^2` to $`\beta`, a recursion head at most $`(1+\tau)(1+\lambda)u`, and a row
end at most $`M_0/(u^5\rho^{P-1}) \le u`, since the first vector of every row has norm at most
$`M_0`. So $`\beta \le (4d-1)C_1u`, and Lemma 2.2 gives (b).

In Lean: {name}`SepParams.isSeparation`.

{docstring SepParams.isSeparation}

_Step 3: one whole row._ Let $`Z = J_+tJ_+^* - J_-tJ_-^*`. Lemma 2.1(b) gives
$`\|S^PJ_\pm - c_\pm J_\pm t\| \le \kappa(3 + \kappa')u` on the copy heads. On the gaps and on the
interiors of the recursion heads, $`S^P` maps each coordinate to the coordinate below it, or to
$`u^3` times it at the passage from the first group to the second; collecting these into an
operator $`Y` with $`\|Y\| \le 1`, the remaining operator $`X = S^P - \lambda Z - Y` has norm at most
$`C_2u \le 1`, which gives (c).

In Lean: {name}`SepParams.long_power`.

{docstring SepParams.long_power}

_Step 4: splitting._ Put $`D_\pm = J_\pm t^2J_\pm^*` and $`R = S^P/\lambda`. Then
$`R_\pm = (R^2 \pm SR)/2` satisfy $`\|R_\pm - D_\pm\| \le \varpi`, and $`R_\pm` is the value at $`S` of
a polynomial divisible by $`z^2` with coefficient norm at most $`1/\lambda`. Writing
$`p_\pm = z^2\tilde p_\pm`, the operator $`G_0 = \tilde p_+(S)R_+ + \tilde p_-(S)R_-` is within
$`2\theta[(B+1)\varpi + \eta B]` of the contraction $`J_+p_+(t)J_+^* + J_-p_-(t)J_-^*`; reducing its
polynomial modulo $`z^{2dP}` and dividing by $`\max\{1, \|G_0\|\}` gives $`g`.

In Lean: {name}`Sep.SplitHyp.split`. The Lean proof has no case distinction for $`d \le 2`: since
$`t^d = 0`, the bound $`\|t^2\| \le B` holds for every $`d`.

{docstring Sep.SplitHyp.split}

_Step 5: reach._ Every chain vector of index at least $`k_0 = (d-1)P + 1` is orthogonal to $`J_-K`,
and $`J_+K` lies in the range of $`S^{k_0+1}`. If $`J_-^*v \ne 0`, then the polynomials
$`g(S)v`, $`g \in z^2\mathbb C[z]`, exhaust the range of $`S^{k+2} \supseteq J_+K` for some
$`k < k_0`, and a suitable $`g` gives $`\operatorname{Re}\langle g(S)v, w\rangle > 0`. By continuity
and the compactness of the set of admissible pairs $`(v, w)`, a uniform $`\mu > 0` exists.

In Lean: {name}`Sep.reach`.

{docstring Sep.reach}
