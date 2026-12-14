import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.Conversion

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open Subset

set_option verso.blueprint.foldCodeBlocks true
set_option verso.docstring.allowMissing true

#doc (Manual) "The conversion step" =>
%%%
htmlSplit := .never
%%%

Let $`(K, t, e)` be a block and $`q` a polynomial. We embed $`K` as the head of the first row of a
grid in such a way that the row shift $`S^c` has compression $`q(t)` to that head, differs little
from $`q(t)` there, and has a controlled norm on the whole grid. In the untapered recursion
$`h_{r,i} = \sum_jq_jh_{r-1,i+j} + G_r\phi_{r,i}` the remainder of $`S^c` on the last head need not
be small; we therefore multiply the coefficients in row $`r` by weights $`w_r` decreasing linearly
from $`1` to $`0`. The error on each intermediate head is then $`O(m^{-1})`, and on their orthogonal
sum $`O(m^{-1/2})`.

{blueprint_decl Subset.conversion}

_The grid._ The grid has $`m + 1` rows of length $`c > d + \ell`. Row $`0` has a copy head with
isometry $`J` and scale $`1`; the rows $`1 \le r \le m` have recursion heads of length $`d`, with
$`a_r = w_rq`, $`w_r = (m - r)/(m - 1)` and head scales $`G_r = \Gamma\vartheta^{r-1}`; all gap
scales equal $`\gamma`. Part (a) holds by the definition of $`D`.

In Lean: {name}`ConvPar`, {name}`convGrid_shifts`.

{docstring ConvPar}

{docstring convGrid_shifts}

_The size of the rows._ Let $`F` be the truncated shift of weight $`1` on $`\mathbb C^{d'}`,
$`d' = d + \ell`. Then $`\|q(F)\| \le \|q\|_{\mathbb D}`, since $`q(F)` is a compression of the
multiplication by $`q` on the Hardy space. The maps $`\Upsilon_r : e'_i \mapsto h_{r,i}` satisfy
$`\Upsilon_r = w_r\Upsilon_{r-1}L + \Delta_r` with $`L = q(F)\Pi_d`. The spectral radius of $`L` is
$`|q(0)| < \vartheta`, so $`\|L^k\| \le C_bb^k` for some $`b < \vartheta`, and iterating the recursion
gives $`\|\Upsilon_r\|/G_r \le K_1` with $`K_1` independent of $`m`, $`\gamma` and $`c`.

In Lean: {name}`norm_aeval_truncShift_le` (with the $`N`-th roots of unity in place of the Hardy space),
{name}`exists_norm_convLop_pow_le`.

{docstring norm_aeval_truncShift_le}

{docstring exists_norm_convLop_pow_le}

_The row shift._ Let $`A` act as $`q(t)` on $`JK`, as the isometry from each gap to the next one,
and as $`\vartheta` times the isometry from each intermediate head to the next one, and vanish on
the last row. Then $`\|A\| \le \max\{\|q(t)\|, \vartheta\}` and $`AJ = Jq(t)`, $`A^*J = Jq(t)^*`.
Lemma 2.1(b) shows that $`S^c = A` on the gaps and on the last head, that on each intermediate head
$`S^c - A` has norm at most $`\|q\|_{\mathbb D}K_1/(m-1)`, and that on the copy head the error has
norm at most $`\Gamma + \gamma\rho^{d'}|q|_1` and is orthogonal to $`JK`. Since the intermediate heads
are orthogonal, $`\|S^c - A\| \le \kappa(\Gamma + \gamma\rho^{d'}|q|_1) + \|q\|_{\mathbb D}K_1/\sqrt{m-1}`.

In Lean: {name}`norm_Sc_sub_convA_le`.

{docstring norm_Sc_sub_convA_le}

_The boundary sum._ The copy head contributes at most $`\kappa\gamma\rho^d`, each recursion head at
most $`\gamma\rho^{d'}(1 + |q|_1)/\Gamma`, and each row end at most
$`K_1\Gamma\vartheta^{m-1}/(\gamma\rho^{c-1})`.

In Lean: {name}`convGrid_β_le`. The Lean bound for the recursion heads is
$`m\gamma\rho^{d'}(1 + |q|_1)/\Gamma`, which needs only $`\vartheta \ge 1`.

{docstring convGrid_β_le}

_The choice of the parameters._ Let $`\Gamma = \min\{1, \eta/(4\kappa)\}`, then $`m \ge 2` with
$`\|q\|_{\mathbb D}K_1/\sqrt{m-1} \le \eta/2`, then $`\gamma` small, and finally $`c` large. Then
$`\beta \le \eta/(2(d+1)B^2)`, so Lemma 2.2 gives (b), and $`\|S^c - A\| \le \eta` gives (c) and (d).

In Lean: {name}`conversion_grid`, {name}`exists_conversion_grid`.

{docstring conversion_grid}

{docstring exists_conversion_grid}

{blueprint_decl Subset.sharp_conversion}

_The upper bound._ The spectrum of $`q(t)` is $`\{q(0)\}`, so $`|q(0)| \le \|q(t)\|`. Apply
{bpref "prop:conversion"}[] with $`\vartheta = \max\{1, |q(0)|\} + \eta/2` and the tolerance $`\eta/2`.

_The lower bound._ The exact compression $`J^*S^cJ = q(t)` gives $`\|S^c\| \ge \|q(t)\|`, and
$`S^c` maps the gap of row $`0` isometrically onto the gap of row $`1`, so $`\|S^c\| \ge 1`.

In Lean: {name}`IsBlock.norm_eval_zero_le`, {name}`ConvPar.le_norm_pow`.

{docstring IsBlock.norm_eval_zero_le}

{docstring ConvPar.le_norm_pow}

{blueprint_decl Subset.conversion_theta_one}

Choose $`|q(0)| < b < 1` in the proof of {bpref "prop:conversion"}[]. Then the bound
$`\|\Upsilon_r\|/G_r \le K_1` holds with $`\vartheta = 1`, $`\|A\| \le \max\{\|q(t)\|, 1\}`, and
$`G_r = \Gamma` for every $`r`; the $`m` recursion-head contributions to the boundary sum are bounded
by $`m\gamma\rho^{d'}(1 + |q|_1)/\Gamma`, which can be made small after $`m` has been fixed.
