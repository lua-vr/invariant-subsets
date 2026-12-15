import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Subset.Bibliography
import Subset.SharpMain

open Verso.Genre Informal
open Verso.Genre.Manual (ref table)
open Subset

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The tower and its limit" =>
%%%
tag := "sec:tower"
htmlSplit := .never
%%%

# Tests

Polynomial tests divisible by $`z^2` are the objects which the separation steps manipulate.

{blueprint_decl Subset.Tests}

Part (d) of Proposition {bpref "prop:sep-step"}[3.1] says that two tests on the two copies can be
imitated by one test for the new block, of smaller coefficient norm. A conversion step preserves
tests in the following weaker sense.

{blueprint_decl Subset.IsConversion.conv_split (displayLabel := "5.1")}

_Proof._ Let $`p=(p_++p_-)/2`; then $`z^2\mid p`, $`\lvert p\rvert_1\le\theta`, $`\lVert
p(t)\rVert\le1` and $`\deg p<d<\dim E`. By (2.12), applied with the single copy head $`JK`, $`\lVert
p(S)-Jp(t)J^*\rVert\le(1+\tau+\eta)\theta`. Put $`g=p/\max\{1,\lVert p(S)\rVert\}`. Then
$`g\in\mathcal T_\theta(E,S)` and since $`Jp(t)J^*` is a contraction,
$$`\lVert g(S)-p(S)\rVert=\max\{\lVert p(S)\rVert-1,0\} \le\lVert
p(S)-Jp(t)J^*\rVert\le(1+\tau+\eta)\theta.`
The triangle inequality gives the assertion. □

The estimate uses only (2.12), and is independent of the target and of the head scales. Unlike the
error in Proposition {bpref "prop:sep-step"}[3.1](d), the bound $`6\theta` does not become small
with the tolerance $`\eta`: outside the copy head, $`p(S)` is close to $`p(D)`, which may be of size
$`(1+\tau)\lvert p\rvert_1` on the recursion heads and on the gaps, whereas $`Jp(t)J^*` vanishes
there. The error is small only because $`\theta` is small. For this reason each conversion step of
the tower below is preceded by a separation step which makes the coefficient bound of the tests
small; by the second comment after Proposition {bpref "prop:sep-step"}[3.1], this reduction costs
nothing in operator norm.

# The construction
%%%
tag := "sec:schedule"
%%%

Fix a non-increasing sequence $`(\tau_n)_{n\ge0}` in $`(0,1]` and a polynomial $`q_n` for each
$`n\equiv2\pmod3`. We construct blocks $`(K_n,T_n,e_n)` of dimensions $`d_n` and numbers
$`\theta_n\in(0,1]`, starting from
$$`(K_0,T_0,e_0)=(\mathbb C,0,1),\qquad d_0=1,\qquad\theta_0=1 .`
The step from level $`n` to level $`n+1` produces, besides the new block, an isometry $`V_n\colon
K_n\to K_{n+1}`, an operator $`D_{n+1}` on $`K_{n+1}`, two operators $`W_n^\pm\colon K_{n+1}\to
K_n`, a tolerance $`\eta_{n+1}\in(0,2^{-n-1}]`, a number $`\nu_{n+1}>0` and, if $`n\equiv0\pmod3`, a
number $`\mu_{n+1}>0`. Thus the tolerances are indexed by $`j\ge1`, with $`0<\eta_j\le2^{-j}`. We
write $`\mathcal T_n=\mathcal T_{\theta_n}(K_n,T_n)`. Before the step, the number
$$`\bar\mu_n=\min\bigl(\{1\}\cup\{\mu_{n_0+1}:0\le n_0<n,\ n_0\equiv0\!\!\pmod3\}\bigr)`
is known. Each cycle has three steps. The first separation step records a new reach constant. The
second separation step makes the coefficient norm of the tests small enough to protect all the reach
constants recorded so far, including the new one. It also enlarges the block beyond the degree of
the next target. The conversion step then realises that target, with test error at most six times
the coefficient bound.

_Separation steps: $`n\equiv0` or $`1\pmod3`._ Apply Proposition {bpref "prop:sep-step"}[3.1] to
$`(K_n,T_n,e_n)` with $`\tau=\tau_n`, a dilation $`\lambda=\lambda_n\ge2` and a tolerance
$`\eta=\eta_{n+1}`, and put
$$`\begin{gather*} (K_{n+1},T_{n+1},e_{n+1})=(E,S,J_-e_n),\qquad D_{n+1}=D, \\
V_n=\frac{J_-+J_+}{\sqrt2},\qquad W_n^\pm=\sqrt2\,J_\pm^*,\qquad
\theta_{n+1}=\frac{2\theta_n}{\lambda_n}. \end{gather*}`
The choices are made in the following order.

(i) Put $`B_n=\max\{1+\tau_n,\max_{0\le k<d_n}\lVert T_n^k\rVert\}` and let
$$`\nu_{n+1}=4\theta_n\bigl[(B_n+1)\varpi_n+\eta_{n+1}B_n\bigr],\qquad
\varpi_n=\frac{3B_n+2}{\lambda_n}+\frac{\eta_{n+1}B_n}2,`
be the bound in part (d) of Proposition {bpref "prop:sep-step"}[3.1] for $`\theta=\theta_n`. It
tends to $`0` if first $`\lambda_n\to\infty` and then $`\eta_{n+1}\to0`. We choose $`\lambda_n` and
then $`\eta_{n+1}` so that
$$`\nu_{n+1}\le2^{-n-3}\bar\mu_n,\qquad\text{and}\qquad
6\theta_{n+1}\le2^{-n-4}\bar\mu_n\quad\text{if }n\equiv1\!\!\pmod3 . \tag{5.1}`
This fixes $`\theta_{n+1}` and $`\nu_{n+1}`; none of these choices involves the row length $`P`.
Note that $`\theta_{n+1}=2\theta_n/\lambda_n\le\theta_n\le1` because $`\lambda_n\ge2`, so that
$`\mathcal T_{n+1}` is defined.

(ii) We choose the row length $`P\ge P_0`, where $`P_0` is given by Proposition
{bpref "prop:sep-step"}[3.1]: $`P=P_0` if $`n\equiv0\pmod3`, and $`P` so large that
$`d_{n+1}=2d_nP>\deg q_{n+1}` if $`n\equiv1\pmod3` (the next target is already prescribed). This
fixes the new block.

(iii) If $`n\equiv0\pmod3`, we let $`\mu_{n+1}` be the number $`\mu` of Proposition
{bpref "prop:sep-step"}[3.1](e) for $`\theta'=\theta_{n+1}`; it depends on the new block. If
$`n\equiv1\pmod3`, this step records no new reach constant.

_Conversion steps: $`n\equiv2\pmod3`._ Apply Proposition {bpref "prop:sharp"}[4.2] to the block
$`(K_n,T_n,e_n)`, the target $`q_n`, the gap-growth parameter $`\tau=\tau_n` and the tolerance
$`\eta=\eta_{n+1}`. This gives parts (a)–(c) of Proposition {bpref "prop:conversion"}[4.1] with that
tolerance, and $`\lVert S^c\rVert\le\max\{1,\lVert q_n(T_n)\rVert\}+\eta_{n+1}`. Put
$$`\begin{gather*} (K_{n+1},T_{n+1},e_{n+1})=(E,S,Je_n),\qquad D_{n+1}=D,\qquad V_n=J, \\
W_n^+=W_n^-=J^*,\qquad\theta_{n+1}=\theta_n,\qquad \nu_{n+1}=6\theta_n . \end{gather*}`
We write $`c_n` for the length $`c` of the rows. Since $`\bar\mu_n=\bar\mu_{n-1}` when
$`n\equiv2\pmod3`, the second condition in (5.1), imposed at the preceding step, gives
$`\nu_{n+1}\le2^{-n-3}\bar\mu_n` here as well.

At each step $`\eta_{n+1}` may be chosen below any prescribed positive bound, subject to (5.1) at
separation steps.

{blueprint_decl Subset.SharpTower}

By the choice of $`P` in (ii) at the preceding step, $`\deg q_n<d_n` at every conversion level $`n`.

_The order of the choices._ Table 3 lists the parameters of one cycle in the order in which they are
fixed, together with the quantities on which each of them depends. The construction is free of
circularity for the following reason. The reach constant $`\mu_{n+1}` is defined after the block
$`(K_{n+1},T_{n+1},e_{n+1})` and the number $`\theta_{n+1}` have been fixed, and nothing chosen up
to that point depends on it. It enters only later, through $`\bar\mu_j` for $`j\ge n+1`, in the
conditions (5.1) on $`\lambda_j` and $`\eta_{j+1}`. No lower bound for $`\mu_{n+1}` is available,
since it comes from a compactness argument; this is why the conditions (5.1) are stated relative to
$`\bar\mu_n` and not in absolute terms.

:::table +header
*
  *  
  * Quantity
  * Depends on
  * Where it is fixed
*
  * _Before the construction_
  *  
  *  
  *  
*
  * 0
  * $`(\tau_n)_{n\ge0}`, $`(q_n)_{n\equiv2\,(3)}`
  * free (in the proof of Theorem A: on $`\varepsilon`)
  * Subsection {ref "sec:schedule"}[5.b]
*
  * _Separation step, $`n\equiv0` or $`1\pmod3`. Given: $`(K_n,T_n,e_n)`, $`\theta_n`,
    $`\bar\mu_n`_
  *  
  *  
  *  
*
  * 1
  * $`\lambda_n\ge2`
  * $`\theta_n`, $`B_n`, $`\bar\mu_n`
  * item (i), by (5.1)
*
  * 2
  * $`\eta_{n+1}`
  * $`\lambda_n`, $`\theta_n`, $`B_n`, $`\bar\mu_n`, and the prescribed upper bound
  * item (i), by (5.1)
*
  * 3
  * $`\theta_{n+1}`, $`\nu_{n+1}`
  * $`\theta_n`, $`\lambda_n`, $`\eta_{n+1}`, $`B_n`
  * item (i)
*
  * 4
  * $`u`
  * $`d_n`, $`\tau_n`, $`\lambda_n`, $`\eta_{n+1}`, $`B_n`, and the constants $`\kappa`,
    $`\kappa'` of the block
  * Proposition {bpref "prop:sep-step"}[3.1], Step 2
*
  * 5
  * $`P_0`
  * $`u`, $`d_n`, $`\tau_n`, $`\lambda_n`, $`\kappa'`
  * Proposition {bpref "prop:sep-step"}[3.1], Step 2
*
  * 6
  * $`P`; then $`(K_{n+1},T_{n+1},e_{n+1})` and $`d_{n+1}=2d_nP`
  * $`P_0`, and $`\deg q_{n+1}` if $`n\equiv1`
  * item (ii)
*
  * 7
  * $`\mu_{n+1}` (only if $`n\equiv0`)
  * the new block and $`\theta_{n+1}` (by compactness, no estimate)
  * item (iii); Proposition {bpref "prop:sep-step"}[3.1], Step 5
*
  * _Conversion step, $`n\equiv2\pmod3`. Given: $`(K_n,T_n,e_n)`, $`\theta_n`, the target
    $`q_n`_
  *  
  *  
  *  
*
  * 8
  * $`\eta_{n+1}`
  * only the prescribed upper bound
  * Subsection {ref "sec:schedule"}[5.b]
*
  * 9
  * $`\vartheta=\max\{1,\lvert q_n(0)\rvert\}+\eta_{n+1}/2`
  * $`q_n`, $`\eta_{n+1}`
  * proof of Proposition {bpref "prop:sharp"}[4.2]
*
  * 10
  * $`b`, $`C_b`
  * $`q_n`, $`d_n+\ell`, $`\vartheta`
  * proof of Proposition {bpref "prop:conversion"}[4.1]
*
  * 11
  * $`\Gamma`, then $`K_1`
  * $`\eta_{n+1}`, $`\kappa`; then $`C_b`, $`b`, $`\vartheta`, $`\kappa'`, $`\Gamma`
  * ibid.
*
  * 12
  * $`m`
  * $`\lVert q_n\rVert_{\mathbb D}`, $`K_1`, $`\eta_{n+1}`
  * ibid.
*
  * 13
  * $`\gamma`
  * $`\Gamma`, $`\tau_n`, $`d_n`, $`q_n`, $`\eta_{n+1}`, $`B_n`, $`\kappa`
  * ibid.
*
  * 14
  * $`c_n`; then $`(K_{n+1},T_{n+1},e_{n+1})` and $`d_{n+1}=(m+1)c_n`
  * $`\gamma`, $`m`, $`K_1`, $`\Gamma`, $`\vartheta`, $`\eta_{n+1}`, $`B_n`
  * ibid.
*
  * 15
  * $`\theta_{n+1}=\theta_n`, $`\nu_{n+1}=6\theta_n`
  * $`\theta_n`
  * Subsection {ref "sec:schedule"}[5.b]
:::

*Table 3.* The order of the choices in one cycle of the tower. Each quantity depends only on the
data of the current level and on quantities listed above it. The reach constants enter only through
$`\bar\mu_n`, which involves reach constants recorded at earlier steps.

{blueprint_decl Subset.exists_sharpTower (displayLabel := "5.2")}

_Proof._ At a separation step put $`\widetilde V_n=(J_+-J_-)/\sqrt2`. The orthogonality of the two
copies makes $`V_n` and $`\widetilde V_n` isometries with orthogonal ranges whose sum is
$`J_-K_n\oplus J_+K_n`. Since each copy reduces $`D_{n+1}` and $`D_{n+1}J_\pm=J_\pm T_n`, the same
intertwining identity and its adjoint counterpart hold for their sum and difference:
$$`D_{n+1}U=UT_n,\qquad D_{n+1}^*U=UT_n^* \quad(U=V_n,\widetilde V_n).`
This proves (T1) on the two copies. The remaining summands are those of Proposition
{bpref "prop:sep-step"}[3.1](a) or, at a conversion step, Proposition
{bpref "prop:conversion"}[4.1](a). In either case $`V_nK_n` reduces $`D_{n+1}`. Thus
$`p(D_{n+1})V_n=V_np(T_n)` and $`p(D_{n+1})^*V_n=V_np(T_n)^*`. Applying the low-power norm estimate
to $`p(T_{n+1})-p(D_{n+1})` and its adjoint gives (5.2). The bound (5.3) is (2.10). Starting from
$`T_0=0`, apply (5.3) with $`p(z)=z`. Since $`\tau_n\le\tau_0`, induction gives $`\lVert
T_n\rVert\le1+\tau_0+\sum_{j=1}^n\eta_j`, with the sum empty for $`n=0`.

(T3): at a separation step $`W_n^\pm V_n=I` because $`J_\pm^*J_\mp=0`, and the inequality is
Bessel's inequality for the two orthogonal copies; at a conversion step both are clear. (T4): at a
separation step $`\frac12\sum_\pm(W_n^\pm)^*p_\pm(T_n)W_n^\pm=\sum_\pm J_\pm p_\pm(T_n)J_\pm^*`, and
the assertion is Proposition {bpref "prop:sep-step"}[3.1](d), with $`\lvert
g\rvert_1\le2\theta_n/\lambda_n=\theta_{n+1}`. At a conversion step it is Lemma
{bpref "lem:conv-split"}[5.1]. By (5.1) and the remark on conversion steps,
$`\nu_j\le2^{-j-2}\bar\mu_{j-1}\le2^{-j-2}\mu_{n_0+1}` for $`j\ge n_0+2`, since $`n_0<j-1`. Summing
gives $`\sum_{j\ge n_0+2}\nu_j\le2^{-n_0-3}\mu_{n_0+1}\le\mu_{n_0+1}/8<\mu_{n_0+1}/4`. (T5) is
Proposition {bpref "prop:sep-step"}[3.1](e), and (T6) is Proposition
{bpref "prop:conversion"}[4.1](c) together with (4.8). The last sentence of (T1) is Proposition
{bpref "prop:conversion"}[4.1](a). At a separation step $`d_{n+1}=2d_nP` with $`P\ge d_n+2`. At a
conversion step $`d_{n+1}=(m+1)c_n` with $`m\ge2` and $`c_n>d_n`. Both give $`d_{n+1}\ge2d_n`. □

# The limit operator

In this subsection $`m` and $`n` denote levels of the tower ($`m` is not the number of rows of a
conversion grid). For $`m\ge n` let $`V_{m,n}=V_{m-1}\cdots V_n\colon K_n\to K_m`, with
$`V_{n,n}=I`. Write $`(b_j)_{j\ge1}` for the standard orthonormal basis of $`\ell^2`. Choose a
unitary $`\iota_0` from $`K_0` onto $`\operatorname{span}\{b_1\}`. Given $`\iota_n`, define
$`\iota_{n+1}` on $`V_nK_n` by $`\iota_{n+1}V_nv=\iota_nv`. Extend it on $`K_{n+1}\ominus V_nK_n` by
any unitary onto $`\operatorname{span}\{b_{d_n+1},\ldots,b_{d_{n+1}}\}`. This gives compatible
isometries $`\iota_n` with $`\iota_nK_n=\operatorname{span}\{b_1,\ldots,b_{d_n}\}`. Let
$`P_n=\iota_n\iota_n^*` denote the orthogonal projection onto $`\iota_nK_n`. Since $`d_n\to\infty`,
$`\bigcup_n\iota_nK_n` is the space $`c_{00}` of finitely supported sequences, which is dense in
$`\ell^2`, and $`P_n\to I` strongly. We write
$$`\tilde\eta_n=\sum_{j>n}\eta_j\le2^{-n}`
for the tails of the series of the tolerances.

{blueprint_decl Subset.Tower.IsLimitOp}

{blueprint_decl Subset.Tower.limit_transfer (displayLabel := "5.3")}

_Proof._ Compatibility gives $`\iota_mV_{m,n}=\iota_n` for $`m\ge n`. Put $`\widetilde
T_m=\iota_mT_m\iota_m^*`. For $`\psi\in K_n` and $`m\ge n`,
$$`(\widetilde T_{m+1}-\widetilde T_m)\iota_n\psi =\iota_{m+1}(T_{m+1}V_m-V_mT_m)V_{m,n}\psi .`
Indeed, $`\iota_n\psi=\iota_mV_{m,n}\psi=\iota_{m+1}V_mV_{m,n}\psi`, and $`\iota_k^*\iota_k=I` for
every $`k`, so that
$$`\widetilde T_{m+1}\iota_n\psi=\iota_{m+1}T_{m+1}V_mV_{m,n}\psi, \qquad \widetilde
T_m\iota_n\psi=\iota_mT_mV_{m,n}\psi =\iota_{m+1}V_mT_mV_{m,n}\psi .`
The identity for $`(\widetilde T_{m+1}^*-\widetilde T_m^*)\iota_n\psi` has $`T_{m+1}^*` and $`T_m^*`
on the right. By (5.2) of Lemma {bpref "lem:steps"}[5.2] with $`p(z)=z`, both differences have norm
at most $`\eta_{m+1}\lVert\psi\rVert`. Since $`\sum_m\eta_{m+1}<\infty`, both sequences are strongly
Cauchy on the dense union $`\bigcup_n\iota_nK_n`. Their uniform norm bound $`\sup_m\lVert T_m\rVert`
gives strong limits on $`\ell^2`, and taking limits in $`\langle\widetilde T_m x,y\rangle=\langle
x,\widetilde T_m^*y\rangle` shows that these are $`T` and $`T^*` for the same $`T`. This proves (a).

For $`k\ge1`, the equality $`\iota_m^*\iota_m=I` gives $`\iota_mT_m^k\iota_m^*=\widetilde T_m^k`,
and the corresponding equality holds for the adjoints. Products of uniformly bounded strongly
convergent sequences converge strongly. For $`k=0` the embedded identity is $`P_m\to I` strongly.
Consequently $`\iota_mp(T_m)\iota_m^*\to p(T)` in the strong-$`*` topology for every polynomial
$`p`.

For (b), let $`\deg p\le d_n` and $`m\ge n`. Since $`d_j\ge d_n` for $`j\ge n`, the estimates (5.2)
and (5.3) are available for $`p` at every level $`j\ge n`. Writing
$$`p(T_m)V_{m,n}-V_{m,n}p(T_n)
=\sum_{j=n}^{m-1}V_{m,j+1}\bigl(p(T_{j+1})V_j-V_jp(T_j)\bigr)V_{j,n},`
and similarly for the adjoints, and using (5.2) at the levels $`n,\ldots,m-1`, gives
$$`\max\bigl\{\lVert p(T_m)V_{m,n}-V_{m,n}p(T_n)\rVert, \lVert
p(T_m)^*V_{m,n}-V_{m,n}p(T_n)^*\rVert\bigr\} \le(\tilde\eta_n-\tilde\eta_m)\lvert p\rvert_1 .`
Iterating (5.3), in which $`\tau_j\le\tau_n` for $`j\ge n`, gives
$$`\lVert p(T_m)\rVert\le\max\{\lVert p(T_n)\rVert,(1+\tau_n)\lvert p\rvert_1\} +(\tilde\eta_n-\tilde\eta_m)\lvert
p\rvert_1 .`
Embed these estimates using $`\iota_m V_{m,n}=\iota_n` and pass to the strong limits on each vector:
for $`\psi\in K_n`,
$$`p(T)\iota_n\psi-\iota_np(T_n)\psi
=\lim_{m\to\infty}\iota_m\bigl(p(T_m)V_{m,n}-V_{m,n}p(T_n)\bigr)\psi ,`
because $`\iota_mp(T_m)\iota_m^*\iota_n\psi=\iota_mp(T_m)V_{m,n}\psi` and
$`\iota_np(T_n)\psi=\iota_mV_{m,n}p(T_n)\psi`. The adjoints are treated in the same way, and
$`\lVert p(T)x\rVert=\lim_m\lVert\iota_mp(T_m)\iota_m^*x\rVert \le\liminf_m\lVert p(T_m)\rVert\lVert
x\rVert` for $`x\in\ell^2`. This proves (5.5) and (5.6). □

# Every non-zero vector is cyclic

The proof of cyclicity pulls vectors of a fine level $`K_N` back to a coarse level along all
sequences of signs, and averages over these sequences. The following lemma collects the two facts
about this averaging which are needed.

{blueprint_decl Subset.Tower.paths (displayLabel := "5.4")}

_Proof._ For operators $`A_+,A_-` on $`K_n` put $`\mathcal
C_n(A_+,A_-)=\frac12\sum_{\pm}(W_n^\pm)^*A_\pm W_n^\pm`, an operator on $`K_{n+1}`. Write $`\mathcal
C_n(A_+,A_-)=Z_n^*(A_+\oplus A_-)Z_n`, where $`Z_n\colon K_{n+1}\to K_n\oplus K_n` is given by $`Z_n
v=(W_n^+v,W_n^-v)/\sqrt2`. By (5.4), $`\lVert Z_n\rVert\le1`. Thus
$$`\tag{$\ast$} \lVert\mathcal C_n(A_+,A_-)-\mathcal C_n(B_+,B_-)\rVert \le \max\{\lVert
A_+-B_+\rVert,\lVert A_--B_-\rVert\}.`
We prove (a) and (b) by induction on $`N\ge n_1`. For $`N=n_1` there is only the empty sequence,
$`W_\omega=I`, and $`p=p_\omega` satisfies (b) with error $`0`.

Suppose that the lemma holds for $`N`. A sequence of signs of length $`N+1-n_1` is a pair
$`(\omega,\sigma)`, with $`\omega` as above and $`\sigma=\omega_N\in\{+,-\}`, and
$`W_{(\omega,\sigma)}=W_\omega W_N^\sigma`.

(a) By (T3) of Lemma {bpref "lem:steps"}[5.2], $`W_{(\omega,\sigma)}V_{N+1,n_1}=W_\omega W_N^\sigma
V_NV_{N,n_1} =W_\omega V_{N,n_1}=I`. For $`z\in K_{N+1}`, the induction hypothesis, applied to the
two vectors $`W_N^\pm z\in K_N`, and then (5.4) give
$$`\mathbb E\lVert W_{(\omega,\sigma)}z\rVert^2 =\frac12\sum_{\sigma=\pm}\mathbb E_\omega\lVert
W_\omega W_N^\sigma z\rVert^2 \le\frac12\sum_{\sigma=\pm}\lVert W_N^\sigma z\rVert^2\le\lVert
z\rVert^2 ,`
where $`\mathbb E_\omega` is the average over the sequences $`\omega` of length $`N-n_1`.

(b) Let $`(p_{(\omega,\sigma)})` be a family of tests in $`\mathcal T_{n_1}`. For each sign
$`\sigma` put $`C^\sigma=\mathbb
E_\omega\bigl[W_\omega^*\,p_{(\omega,\sigma)}(T_{n_1})\,W_\omega\bigr]`, an operator on $`K_N`. By
the induction hypothesis there are $`p^+,p^-\in\mathcal T_N` with $`\lVert
p^\sigma(T_N)-C^\sigma\rVert\le\sum_{j=n_1+1}^{N}\nu_j`. Since
$`W_{(\omega,\sigma)}^*=(W_N^\sigma)^*W_\omega^*`,
$$`\mathbb E\bigl[W_{(\omega,\sigma)}^*\,p_{(\omega,\sigma)}(T_{n_1})\,W_{(\omega,\sigma)}\bigr]
=\frac12\sum_{\sigma=\pm}(W_N^\sigma)^*C^\sigma W_N^\sigma =\mathcal C_N(C^+,C^-).`
By (T4) at the level $`N` there is $`p\in\mathcal T_{N+1}` with $`\lVert p(T_{N+1})-\mathcal
C_N(p^+(T_N),p^-(T_N))\rVert\le\nu_{N+1}`, and by ($`\ast`)
$$`\lVert\mathcal C_N(p^+(T_N),p^-(T_N))-\mathcal C_N(C^+,C^-)\rVert \le\max_{\sigma=\pm}\lVert
p^\sigma(T_N)-C^\sigma\rVert \le\sum_{j=n_1+1}^{N}\nu_j .`
The triangle inequality gives (b) for $`N+1`. □

{blueprint_decl Subset.Tower.IsLimitOp.universally_cyclic (displayLabel := "5.5")}

We first choose a separation level $`n_0` to fix a positive reach constant $`\mu`. Every path from a
finer level $`N` back to $`K_{n_0+1}` sends each embedded vector from $`K_{n_0}` to its copy under
$`V_{n_0}`. For the errors in approximating $`x` and $`y` by such coarse vectors, (5.4) bounds their
mean squares after pullback. Thus at least half the paths give a pair to which (T5) applies.
Combining the resulting tests in pairs (Lemma {bpref "lem:paths"}[5.4]) gives a single polynomial at
level $`N` whose positive pairing survives as $`N\to\infty`.

_Proof._ _A coarse level._ Choose $`n_0\equiv0\pmod3` so large that $`\lVert(I-P_{n_0})x\rVert` and
$`\lVert(I-P_{n_0})y\rVert` are at most $`\frac18`. Fix $`\mu=\mu_{n_0+1}` at this stage, since the
reach constants may tend to zero arbitrarily fast. Put $`a=\iota_{n_0}^*x` and $`a'=\iota_{n_0}^*y`;
then $`\frac78\le\lVert a\rVert,\lVert a'\rVert\le1`. For $`N\ge n_0+1` let $`v=\iota_N^*x` and
$`w=\iota_N^*y`. Since $`\iota_N^*P_{n_0}x=V_{N,n_0}a`,
$$`\lVert v-V_{N,n_0}a\rVert\le\tfrac18,\qquad\lVert w-V_{N,n_0}a'\rVert\le\tfrac18 .`

_Random paths._ Let $`\omega=(\omega_{n_0+1},\ldots,\omega_{N-1})` be a sequence of independent
signs, each $`\pm` with probability $`\frac12`, and let
$$`W_\omega=W_{n_0+1}^{\omega_{n_0+1}}\cdots W_{N-1}^{\omega_{N-1}} \colon K_N\to K_{n_0+1}`
be as in Lemma {bpref "lem:paths"}[5.4] with $`n_1=n_0+1` (the identity if $`N=n_0+1`); thus
$`\mathbb P` and $`\mathbb E` refer to the uniform distribution on the $`2^{N-n_0-1}` sequences. By
Lemma {bpref "lem:paths"}[5.4](a), $`W_\omega V_{N,n_0}=W_\omega V_{N,n_0+1}V_{n_0}=V_{n_0}` and
$`\mathbb E\lVert W_\omega z\rVert^2\le\lVert z\rVert^2` for $`z\in K_N`. Hence, by Chebyshev's
inequality,
$$`\mathbb P\bigl\{\lVert W_\omega v-V_{n_0}a\rVert\ge\tfrac14\bigr\} \le16\,\mathbb E\lVert
W_\omega(v-V_{N,n_0}a)\rVert^2\le 16\lVert v-V_{N,n_0}a\rVert^2 \le\tfrac14,`
and likewise for $`w` and $`a'`. So with probability at least $`\frac12` both $`\lVert W_\omega
v-V_{n_0}a\rVert` and $`\lVert W_\omega w-V_{n_0}a'\rVert` are less than $`\frac14`; call such paths
_good_. For a good path, $`\lVert W_\omega v\rVert` and $`\lVert W_\omega w\rVert` are at most
$`\frac54`. Moreover $`\lVert W_{n_0}^\pm\rVert\le\sqrt2` by (T3), and $`W_{n_0}^\pm V_{n_0}=I`, so
$$`\lVert W_{n_0}^-W_\omega v\rVert\ge\lVert a\rVert-\sqrt2\cdot\tfrac14>\tfrac12, \qquad\lVert
W_{n_0}^+W_\omega w\rVert>\tfrac12 .`
Here $`W_{n_0}^-W_\omega v=a+W_{n_0}^-(W_\omega v-V_{n_0}a)`, and $`\lVert
a\rVert-\frac{\sqrt2}4\ge\frac78-\frac{\sqrt2}4>0.875-0.354>\frac12`; the same computation applies
to $`w` and $`a'`. By (T5) at the level $`n_0` there is $`p_\omega\in\mathcal T_{n_0+1}` with
$`\operatorname{Re}\langle p_\omega(T_{n_0+1})W_\omega v,W_\omega w\rangle\ge\mu`. For the other
paths let $`p_\omega=0`. The operator $`C=\mathbb
E\bigl[W_\omega^*\,p_\omega(T_{n_0+1})\,W_\omega\bigr]` on $`K_N` satisfies
$`\operatorname{Re}\langle Cv,w\rangle\ge\mu/2`. Indeed, $`\langle Cv,w\rangle=\mathbb E\,\langle
p_\omega(T_{n_0+1})W_\omega v,W_\omega w\rangle`; the good paths have probability at least
$`\frac12` and each of them contributes at least $`\mu` to the real part, while the other paths
contribute $`0`. Note that $`C` and the tests $`p_\omega` depend on $`N`, $`x` and $`y`.

_One polynomial for all paths._ By Lemma {bpref "lem:paths"}[5.4](b) with $`n_1=n_0+1`, applied to
the family $`(p_\omega)`, there is $`p_N\in\mathcal T_N` with
$$`\lVert p_N(T_N)-C\rVert\le\sum_{j=n_0+2}^N \nu_j\le\frac\mu4,`
by the last assertion of (T4); hence $`\operatorname{Re}\langle p_N(T_N)v,w\rangle\ge\mu/4`, since
$`\lVert v\rVert,\lVert w\rVert\le1`. (In terms of the binary tree of sign sequences, with leaves at
the level $`n_0+1`: the operator $`C` is obtained from the operators $`p_\omega(T_{n_0+1})` at the
leaves by applying the averaging maps $`\mathcal C_{n_0+1},\ldots,\mathcal C_{N-1}` of the proof of
Lemma {bpref "lem:paths"}[5.4], and each application of $`\mathcal C_n` is replaced by the choice of
one test, by (T4), at the cost $`\nu_{n+1}`. The error $`\nu_{n_0+1}` of the step which produced
$`K_{n_0+1}` does not occur.)

_Passage to $`T`._ Since $`\deg p_N<d_N` and $`\lvert p_N\rvert_1\le1`, (5.5) and (5.6) give
$`\lVert p_N(T)\iota_N-\iota_Np_N(T_N)\rVert\le \tilde\eta_N` and $`\lVert
p_N(T)\rVert\le\max\{1,2\}+1=3` (recall that $`\lVert p_N(T_N)\rVert\le1`, $`(1+\tau_N)\lvert
p_N\rvert_1\le2` and $`\tilde\eta_N\le1`). As $`P_Nx=\iota_Nv` and $`P_Ny=\iota_Nw`,
$$`\begin{split} &\lvert\operatorname{Re}\langle p_N(T)x,y\rangle - \operatorname{Re}\langle
p_N(T_N)v,w\rangle\rvert \\ &\le\lvert\langle p_N(T)x,y-P_Ny\rangle + \langle p_N(T)(x -
P_Nx),P_Ny\rangle + \langle p_N(T)\iota_N v - \iota_Np_N(T_N) v,P_Ny\rangle\rvert \\ &\le
3\bigl(\lVert(I-P_N)y\rVert+\lVert(I-P_N)x\rVert\bigr) + \tilde\eta_N. \end{split}`
Hence,
$$`\operatorname{Re}\langle p_N(T)x,y\rangle\ge\frac\mu4-\tilde\eta_N -3\bigl(\lVert(I-P_N)x\rVert+\lVert(I-P_N)y\rVert\bigr).`
The number $`\mu` was fixed before $`N`, and the right-hand side is positive for large $`N`. If some
non-zero $`x` were not cyclic, the closed subspace $`\overline{\{p(T)x:p\in\mathbb C[z]\}}` would be
proper. A unit vector $`y` in its orthogonal complement would contradict the positive pairing just
proved for $`x/\lVert x\rVert` and $`y`. □

# Powers at the conversion levels

{blueprint_decl Subset.SharpTower.conv_level (displayLabel := "5.6")}

_Proof._ Since $`c_n<d_{n+1}` and $`\deg q_n<d_n`, we may apply (5.5) to $`z^{c_n}` at level $`n+1`
and to $`q_n` at level $`n`. Using $`\iota_n=\iota_{n+1}V_n`, we obtain
$$`\begin{align*} \lVert E_n\iota_n\rVert &\le
\lVert(T^{c_n}\iota_{n+1}-\iota_{n+1}T_{n+1}^{c_n})V_n\rVert +\lVert
T_{n+1}^{c_n}V_n-V_nq_n(T_n)\rVert \\ &\qquad+\lVert\iota_nq_n(T_n)-q_n(T)\iota_n\rVert \\ &\le
\tilde\eta_{n+1}+\eta_{n+1}+\tilde\eta_n\lvert q_n\rvert_1. \end{align*}`
The middle bound is (T6). For $`E_n^*\iota_n`, the adjoint estimates in (5.5) give the same first
and third bounds, and (T6) gives $`\lVert(T_{n+1}^*)^{c_n}V_n-V_nq_n(T_n)^*\rVert\le\eta_{n+1}`.
Since $`\tilde\eta_n=\eta_{n+1}+\tilde\eta_{n+1}`, this proves (5.7).

By (5.6) at level $`n+1`,
$$`\lVert T^{c_n}\rVert\le \max\{\lVert T_{n+1}^{c_n}\rVert,1+\tau_{n+1}\}+\tilde\eta_{n+1}.`
By (T6), $`\lVert T_{n+1}^{c_n}\rVert\le\max\{1,\lVert q_n(T_n)\rVert\}+\eta_{n+1}`. As $`\iota_n`
is an isometry, (5.5) at level $`n` gives $`\lVert q_n(T_n)\rVert\le\lVert
q_n(T)\rVert+\tilde\eta_n\lvert q_n\rvert_1`. Combining these bounds proves (5.8). □

# The spectrum of a tower

Recall the approximate point spectrum $`\sigma_{\mathrm{ap}}(T)` and the Fredholm essential spectrum
$`\sigma_{\mathrm{ess}}(T)` from Section {ref "subsec:conventions"}[1.c].

{blueprint_decl Subset.SharpTower.spectrum_eq (displayLabel := "5.7")}

_Proof._ At level $`n` the polynomial $`p(z)=z^{d_n}` has degree exactly $`d_n`, so (5.6) applies.
Since $`T_n^{d_n}=0` and $`\lvert p\rvert_1=1`,
$$`\lVert T^{d_n}\rVert\le 1+\tau_n+\tilde\eta_n.`
The right-hand side is bounded, and $`d_n\to\infty` because $`d_{n+1}\ge2d_n` (Lemma
{bpref "lem:steps"}[5.2]). The spectral radius formula gives $`r(T)\le1`.

Fix $`\lvert\zeta\rvert\le1`. At each conversion level $`n`, put $`d=d_n`. By (T1), $`K_{n+1}\ominus
V_nK_n` contains a subspace, with orthonormal basis $`f_0,\ldots,f_{d-1}`, which reduces $`D_{n+1}`
and on which $`D_{n+1}` is the truncated shift of weight $`1`: $`D_{n+1}f_i=f_{i+1}` for $`i<d-1`
and $`D_{n+1}f_{d-1}=0`. Put
$$`v_n=\frac{\sum_{j=0}^{d-1}\zeta^j f_{d-1-j}} {(\sum_{j=0}^{d-1}\lvert\zeta\rvert^{2j})^{1/2}},`
with the convention $`0^0=1`, so that $`v_n=f_{d-1}` if $`\zeta=0`. Then
$$`\lVert(D_{n+1}-\zeta I)v_n\rVert
=\frac{\lvert\zeta\rvert^{d}}{(\sum_{j=0}^{d-1}\lvert\zeta\rvert^{2j})^{1/2}} \longrightarrow0 .`
Indeed, $`(D_{n+1}-\zeta I)v_n` is $`-\zeta^d f_0` divided by the denominator. As $`d=d_n\to\infty`,
the numerator tends to zero if $`\lvert\zeta\rvert<1`, and the quotient is $`1/\sqrt d` if
$`\lvert\zeta\rvert=1`. Put $`x_n=\iota_{n+1}v_n`. By (5.5) with $`p(z)=z` at level $`n+1` and by
(T2),
$$`\lVert(T-\zeta I)x_n\rVert\le \tilde\eta_{n+1}+\eta_{n+1}+\lVert(D_{n+1}-\zeta I)v_n\rVert
\longrightarrow0 .`
The $`x_n` belong to the pairwise orthogonal subspaces $`\iota_{n+1}K_{n+1}\ominus\iota_nK_n`
($`n\equiv2\pmod3`), so they form an orthonormal sequence. This gives
$`\zeta\in\sigma_{\mathrm{ap}}(T)`. If $`T-\zeta I` were Fredholm, its kernel would be
finite-dimensional, and $`\lVert(T-\zeta I)x\rVert\ge \delta_0\lVert x-Qx\rVert` for some
$`\delta_0>0` and all $`x`, where $`Q` is the orthogonal projection onto the kernel. If
$`g_1,\ldots,g_k` is an orthonormal basis of the kernel, Bessel's inequality gives
$`\sum_n\lvert\langle x_n,g_i\rangle\rvert^2<\infty` for each $`i`, so $`\lVert Qx_n\rVert\to0` and
$`\lVert(T-\zeta I)x_n\rVert\ge \delta_0(1-\lVert Qx_n\rVert)\to\delta_0`, contradicting the last
display. Hence $`\zeta\in\sigma_{\mathrm{ess}}(T)` as well. Both sets lie in $`\sigma(T)`, and
$`r(T)\le1` gives the reverse inclusion. □

# Completion of the construction

_Proof of Theorem A._ Fix $`\varepsilon>0` and put $`\alpha=\min\{1,\varepsilon/3\}`. Choose the
targets $`(q_n)_{n\equiv2\,(3)}` so that every polynomial in $`(\mathbb Q+i\mathbb Q)[z]` occurs
infinitely often. Build the tower of Subsection {ref "sec:schedule"}[5.b] with
$`\tau_n=\alpha/(n+1)` and $`0<\eta_{n+1}\le\alpha2^{-n-1}`, subject to (5.1) at the separation
steps. Proposition {bpref "prop:limit"}[5.3] gives
$$`\lVert T\rVert\le 1+\tau_0+\sum_{j=1}^\infty\eta_j\le 1+2\alpha<1+\varepsilon .`

Proposition {bpref "prop:tower-spectrum"}[5.7] gives
$`\sigma_{\mathrm{ess}}(T)=\sigma(T)=\overline{\mathbb D}`. Fix $`A\in\mathcal A(T)`. For each
integer $`j\ge1` choose a polynomial $`r_j\in(\mathbb Q+i\mathbb Q)[z]` with $`\lVert
r_j(T)-A\rVert<1/j`. This is possible by the definition of $`\mathcal A(T)` and by approximating the
finitely many coefficients of each polynomial by Gaussian rationals. Each $`r_j` occurs at
arbitrarily late conversion levels, so we can choose $`n_j` strictly increasing with
$$`q_{n_j}=r_j,\qquad (1+\lvert r_j\rvert_1)2^{-n_j}\le 1/j.`
Set $`k_j=c_{n_j}`. These are strictly increasing positive integers, since $`d_n<c_n<d_{n+1}` at
every conversion level and the dimensions increase. As $`\tilde\eta_n\le2^{-n}` and $`\tau_n\to0`,
(5.8) of Proposition {bpref "prop:conv-level"}[5.6] gives
$$`\limsup_{j\to\infty}\lVert T^{k_j}\rVert\le\max\{1,\lVert A\rVert\}. \tag{5.9}`

For $`x\in\bigcup_m\iota_mK_m`, we have $`x\in\iota_{n_j}K_{n_j}` for all sufficiently large $`j`.
By (5.7) of Proposition {bpref "prop:conv-level"}[5.6], each of $`\lVert(T^{k_j}-A)x\rVert` and
$`\lVert((T^*)^{k_j}-A^*)x\rVert` is then at most
$$`\bigl((1+\lvert r_j\rvert_1)\tilde\eta_{n_j}+\lVert r_j(T)-A\rVert\bigr)\lVert x\rVert \le
2\lVert x\rVert/j,`
which tends to zero. By (5.9) both sequences of powers are uniformly bounded. Since the union is
dense, this proves $`T^{k_j}\to A` in the strong-$`*` topology.

Taking $`A=q(T)` shows that $`\overline{\mathcal O_T(x)}` contains $`q(T)x` for every polynomial
$`q`. These vectors are dense for $`x\ne0` by Proposition {bpref "prop:universal-cyclicity"}[5.5].
The same proposition implies that $`T` has no non-trivial closed invariant subspace. The orthogonal
complement of a closed $`T^*`-invariant subspace is $`T`-invariant, so every non-zero vector is
cyclic for $`T^*` as well. For every polynomial $`p`, taking $`q(z)=\overline{p(\bar z)}` gives
$`q(T)^*=p(T^*)`. The adjoint convergence just proved therefore puts $`p(T^*)x` in
$`\overline{\mathcal O_{T^*}(x)}`. Thus every non-zero vector is hypercyclic for both $`T` and
$`T^*`.

Finally, $`\liminf_j\lVert T^{k_j}\rVert\ge\max\{1,\lVert A\rVert\}`, as explained after the
statement of Theorem A (here directly: $`\lVert T^k\rVert\ge r(T)^k=1` since
$`\sigma(T)=\overline{\mathbb D}`). Together with (5.9) this gives $`\lim_j\lVert
T^{k_j}\rVert=\max\{1,\lVert A\rVert\}`. □

_A remark on the spectrum._ Neither $`T` nor $`T^*` has an eigenvalue, since an eigenvector would
span a non-trivial closed invariant subspace. Hence, for every $`\zeta\in\overline{\mathbb D}`, the
operator $`T-\zeta I` is injective and has dense range (the orthogonal complement of its range is
the kernel of $`T^*-\bar\zeta I`), but it is not bounded below, by Proposition
{bpref "prop:tower-spectrum"}[5.7]. Thus the whole spectrum of $`T` is continuous spectrum.

# AI disclosure
%%%
number := false
%%%

The authors used several large language models to study the coupled-block construction and to
develop its adaptation to the invariant subset problem. The first counterexamples to the invariant
subset problem were obtained independently by Lua Viana Reis and Catalin Badea using Claude and
ChatGPT. A Lean 4 formalization of Lua Viana Reis's counterexample, checked by two independent
kernels, is available in {citep Rei26}[]. The present paper gives a complete, self-contained proof
written for the mathematical reader and the construction presented here is a modified version
designed to establish further properties of the operator, including an optimal estimate of its norm
and an analysis of its adjoint. The authors take full responsibility for all arguments, statements,
and conclusions in the paper.

# Acknowledgements
%%%
number := false
%%%

This work was supported by the CDP C2EMPI and its institutional partners through the project
R-CDP-24-004-C2EMPI, by the EU COST network OC-2025-1-28418 and through the grant #2026/02066-9, São
Paulo Research Foundation (FAPESP).
