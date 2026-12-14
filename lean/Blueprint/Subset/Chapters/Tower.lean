import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.SharpMain

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open Subset

set_option verso.blueprint.foldCodeBlocks true
set_option verso.docstring.allowMissing true

#doc (Manual) "The tower and its limit" =>
%%%
htmlSplit := .never
%%%

# Tests

Polynomial tests divisible by $`z^2` are the objects which the separation steps manipulate.

{blueprint_decl Subset.Tests}

Part (d) of {bpref "prop:sep-step"}[] says that two tests on the two copies can be imitated by one
test for the new block, of smaller coefficient norm. A conversion step preserves tests in the
following weaker sense.

{blueprint_decl Subset.IsConversion.conv_split}

Let $`p = (p_+ + p_-)/2`. The last estimate of Lemma 2.2, applied with the single copy head $`JK`,
gives $`\|p(S) - Jp(t)J^*\| \le (1 + \tau + \eta)\theta`. Put $`g = p/\max\{1, \|p(S)\|\}`; since
$`Jp(t)J^*` is a contraction, $`\|g(S) - p(S)\| \le \|p(S) - Jp(t)J^*\|`, and the triangle inequality
gives the assertion. The bound does not become small with $`\eta`; this is why each conversion step
is preceded by a separation step which makes the coefficient bound of the tests small.

# The construction

Fix a non-increasing sequence $`(\tau_n)` in $`(0, 1]` and a polynomial $`q_n` for each
$`n \equiv 2 \pmod 3`. Starting from $`(K_0, T_0, e_0) = (\mathbb C, 0, 1)` and $`\theta_0 = 1`, the
step from level $`n` to level $`n+1` applies {bpref "prop:sep-step"}[] if $`n \equiv 0, 1 \pmod 3`,
with $`V_n = (J_- + J_+)/\sqrt 2`, $`W_n^\pm = \sqrt 2J_\pm^*` and $`\theta_{n+1} = 2\theta_n/\lambda_n`,
and {bpref "prop:sharp"}[] if $`n \equiv 2 \pmod 3`, with $`V_n = J`, $`W_n^\pm = J^*`,
$`\theta_{n+1} = \theta_n` and $`\nu_{n+1} = 6\theta_n`. At the separation steps, the dilation
$`\lambda_n` and the tolerance $`\eta_{n+1}` are chosen so that
$`\nu_{n+1} \le 2^{-n-3}\bar\mu_n`, and $`6\theta_{n+1} \le 2^{-n-4}\bar\mu_n` if
$`n \equiv 1 \pmod 3`, where $`\bar\mu_n` is the minimum of $`1` and the reach constants recorded
so far. The row length $`P` is chosen so that $`d_{n+1} > \deg q_{n+1}` if $`n \equiv 1 \pmod 3`.

{blueprint_decl Subset.SharpTower}

In Lean, the construction is `SharpConstruction`: a level (`SharpConstruction.Level`) carries the
block and the numbers $`\theta_n`, $`\bar\mu_n`; a step (`SharpConstruction.exists_next_sep`,
`SharpConstruction.exists_next_conv`) produces the next level and the link data, in the order of the
choices of the paper.

{blueprint_decl Subset.exists_sharpTower}

At a separation step put $`\widetilde V_n = (J_+ - J_-)/\sqrt 2`; the orthogonality of the two copies
makes $`V_n` and $`\widetilde V_n` isometries with orthogonal ranges, which intertwine
$`D_{n+1}` with $`T_n` and $`D_{n+1}^*` with $`T_n^*`. This proves (T1) on the two copies; the
remaining summands are those of {bpref "prop:sep-step"}[] (a) or {bpref "prop:conversion"}[] (a).
Since $`V_nK_n` reduces $`D_{n+1}`, the low-power estimate applied to $`p(T_{n+1}) - p(D_{n+1})`
and its adjoint gives (T2). (T3) is the orthogonality of the two copies and Bessel's inequality.
(T4) is {bpref "prop:sep-step"}[] (d) or {bpref "lem:conv-split"}[], and the budget gives
$`\nu_j \le 2^{-j-2}\mu_{n_0+1}` for $`j \ge n_0 + 2`. (T5) is {bpref "prop:sep-step"}[] (e), and (T6)
is {bpref "prop:conversion"}[] (c) with {bpref "prop:sharp"}[].

In Lean: {name}`SharpConstruction.tower`, {name}`SharpConstruction.sum_ν_le`, {name}`Tower.rl_spill`,
{name}`Tower.rl_norm`, {name}`Tower.norm_T_le`.

{docstring SharpConstruction.tower}

{docstring SharpConstruction.sum_ν_le}

{docstring Tower.rl_spill}

{docstring Tower.rl_norm}

{docstring Tower.norm_T_le}

# The limit operator

Choose compatible isometries $`\iota_n : K_n \to \ell^2` with $`\iota_{n+1}V_n = \iota_n` and
$`\iota_nK_n = \operatorname{span}\{b_1, \ldots, b_{d_n}\}`, and let $`P_n = \iota_n\iota_n^*`. We
write $`\tilde\eta_n = \sum_{j>n}\eta_j \le 2^{-n}`.

In Lean: {name}`Tower.exists_embed`; the hypothesis {name}`IspMinimal.IsEmbed` records compatibility and the
density of the union.

{docstring Tower.exists_embed}

{docstring IspMinimal.IsEmbed}

{blueprint_decl Subset.Tower.IsLimitOp}

{blueprint_decl Subset.Tower.limit_transfer}

Put $`\widetilde T_m = \iota_mT_m\iota_m^*`. For $`\psi \in K_n` and $`m \ge n`,
$`(\widetilde T_{m+1} - \widetilde T_m)\iota_n\psi = \iota_{m+1}(T_{m+1}V_m - V_mT_m)V_{m,n}\psi`,
of norm at most $`\eta_{m+1}\|\psi\|` by (T2); the same holds for the adjoints. Both sequences are
therefore strongly Cauchy on the dense union, and uniformly bounded, which gives (a). For (b),
telescoping (T2) over the levels $`n, \ldots, m-1` and iterating its norm bound, and then passing
to the strong limits, gives the two estimates.

In Lean: {name}`Tower.limit_a`, {name}`Tower.IsLimitOp.transfer_apply`.

{docstring Tower.limit_a}

{docstring Tower.IsLimitOp.transfer_apply}

# Every non-zero vector is cyclic

{blueprint_decl Subset.Tower.paths}

For operators $`A_\pm` on $`K_n` put
$`\mathcal C_n(A_+, A_-) = \frac12\sum_\pm(W_n^\pm)^*A_\pm W_n^\pm`; by (T3) this map is
contractive in the maximum of the norms. Both parts are proved by induction on $`N`: (a) from (T3),
and (b) by replacing each application of $`\mathcal C_n` by the choice of one test, by (T4), at the
cost $`\nu_{n+1}`.

In Lean: {name}`Tower.Cop_eq`.

{docstring Tower.Cop_eq}

{blueprint_decl Subset.Tower.IsLimitOp.universally_cyclic}

Choose a separation level $`n_0 \equiv 0 \pmod 3` so large that $`x` and $`y` are within $`1/8` of
$`\iota_{n_0}K_{n_0}`, and fix $`\mu = \mu_{n_0+1}`. For $`N > n_0`, let $`v = \iota_N^*x` and
$`w = \iota_N^*y`. By {bpref "lem:paths"}[] (a) and Chebyshev's inequality, at least half of the
paths $`\omega` are good: $`W_\omega v` and $`W_\omega w` are within $`1/4` of the copies of
$`\iota_{n_0}^*x` and $`\iota_{n_0}^*y`. For a good path (T5) gives a test $`p_\omega` with
$`\operatorname{Re}\langle p_\omega(T_{n_0+1})W_\omega v, W_\omega w\rangle \ge \mu`; for the others
put $`p_\omega = 0`. By {bpref "lem:paths"}[] (b) and (T4) there is a test $`p_N` at the level
$`N` with $`\operatorname{Re}\langle p_N(T_N)v, w\rangle \ge \mu/4`, and the transfer estimates give
$`\operatorname{Re}\langle p_N(T)x, y\rangle > 0` for large $`N`.

In Lean: {name}`Tower.IsLimitOp.universal_cyclicity`, {name}`Tower.IsLimitOp.exists_re_pos`.

{docstring Tower.IsLimitOp.universal_cyclicity}

{docstring Tower.IsLimitOp.exists_re_pos}

# Powers at the conversion levels

{blueprint_decl Subset.SharpTower.conv_level}

Since $`c_n < d_{n+1}` and $`\deg q_n < d_n`, the transfer estimate applies to $`z^{c_n}` at level
$`n + 1` and to $`q_n` at level $`n`. With $`\iota_n = \iota_{n+1}V_n` and (T6), the error
$`E_n\iota_n` splits into three terms bounded by $`\tilde\eta_{n+1}`, $`\eta_{n+1}` and
$`\tilde\eta_n|q_n|_1`, and similarly for the adjoint. The norm bound combines the transfer norm
estimate at level $`n+1`, (T6), and the transfer estimate for $`q_n` at level $`n`.

# The spectrum of a tower

{blueprint_decl Subset.SharpTower.spectrum_eq}

The transfer norm estimate for $`z^{d_n}` gives $`\|T^{d_n}\| \le 1 + \tau_n + \tilde\eta_n`, so
$`r(T) \le 1`. For $`|\zeta| \le 1` and a conversion level $`n`, (T1) gives a reducing subspace of
$`D_{n+1}` in $`K_{n+1} \ominus V_nK_n` on which $`D_{n+1}` is the truncated shift of weight $`1` and
length $`d = d_n`. The normalized vector $`v_n` proportional to $`\sum_{j<d}\zeta^jf_{d-1-j}`
satisfies $`(D_{n+1} - \zeta)v_n = -\zeta^d f_0 / (\sum_{j<d}|\zeta|^{2j})^{1/2}`. Since
$`|\zeta|^{2j} \ge |\zeta|^{2d}` for $`j < d`, this has norm at most $`1/\sqrt d`, uniformly in
$`|\zeta| \le 1`. The transfer estimate for $`p(z) = z` at level $`n+1` and (T2) give
$`\|(T - \zeta)x_n\| \le d_n^{-1/2} + \tilde\eta_n \to 0` for $`x_n = \iota_{n+1}v_n`, an orthonormal
sequence. Hence $`\zeta \in \sigma_{\mathrm{ap}}(T)`, and, since $`x_n` tends weakly to $`0`, also
$`\zeta \in \sigma_{\mathrm{ess}}(T)`.

In Lean: {name}`Tower.IsLimitOp.spectrum_subset_closedBall`, {name}`SharpTower.gapShift_one`,
{name}`GapShift.approx_eigen_one`, {name}`Tower.IsLimitOp.norm_sub_smul_le`, {name}`SharpTower.approx_eigen`.

{docstring Tower.IsLimitOp.spectrum_subset_closedBall}

{docstring SharpTower.gapShift_one}

{docstring GapShift.approx_eigen_one}

{docstring Tower.IsLimitOp.norm_sub_smul_le}

{docstring SharpTower.approx_eigen}

# Completion of the construction

_Proof of Theorem A._ Fix $`\varepsilon > 0` and put $`\alpha = \min\{1, \varepsilon/3\}`. Choose the
targets $`q_n` so that every polynomial in $`(\mathbb Q + i\mathbb Q)[z]` occurs infinitely often,
and build the tower with $`\tau_n = \alpha/(n+1)` and $`\eta_{n+1} \le \alpha2^{-n-1}`. Then
$`\|T\| \le 1 + 2\alpha < 1 + \varepsilon`, and {bpref "prop:tower-spectrum"}[] gives the spectra.
For $`A \in \mathcal A(T)`, choose Gaussian rational polynomials $`r_j` with
$`\|r_j(T) - A\| < 1/j`, conversion levels $`n_j` with $`q_{n_j} = r_j` and
$`(1 + |r_j|_1)2^{-n_j} \le 1/j`, and put $`k_j = c_{n_j}`. {bpref "prop:conv-level"}[] gives
$`\limsup_j\|T^{k_j}\| \le \max\{1, \|A\|\}` and the strong-$`*` convergence on the dense union, hence
everywhere. Taking $`A = q(T)` puts $`q(T)x` in the orbit closure of $`x`, and these vectors are
dense by {bpref "prop:universal-cyclicity"}[]; the adjoint convergence gives the same for $`T^*`.
Finally $`\|T^k\| \ge r(T)^k = 1`.

In Lean: {name}`SharpTower.exists_pow_tendsto`, {name}`exists_richSeq`, {name}`isHypercyclicVector_of_tendsto`.

{docstring SharpTower.exists_pow_tendsto}

{docstring exists_richSeq}

{docstring isHypercyclicVector_of_tendsto}
