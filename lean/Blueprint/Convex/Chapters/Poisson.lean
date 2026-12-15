import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremB

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Poisson averages and Markov's inequality" =>
%%%
tag := "sec:poisson"
htmlSplit := .never
%%%

In this section $`X` is a Banach space over $`\mathbb F=\mathbb R` or $`\mathbb C`.

# Poisson averages of orbits

For $`t\ge0` and $`n\ge0` let $`\pi_n(t)=e^{-t}t^n/n!` be the Poisson weights; they are non-negative
and $`\sum_n\pi_n(t)=1`. Let $`Q` be a quasinilpotent operator on $`X`. For every $`\varepsilon>0`
there is $`C_\varepsilon` with $`\lVert Q^k\rVert\le C_\varepsilon\varepsilon^k` for all $`k\ge0`,
and therefore
$$`\lVert(I+Q)^n\rVert\le\sum_k\binom nk C_\varepsilon\varepsilon^k =C_\varepsilon(1+\varepsilon)^n,
\qquad \lVert e^{zQ}\rVert\le C_\varepsilon e^{\varepsilon|z|}\quad(z\in\mathbb F). \tag{4.1}`
For $`x\in X` and $`x^*\in X^*` put
$$`b_n=\langle(I+Q)^nx,x^*\rangle,\qquad F(z)=\langle e^{zQ}x,x^*\rangle.`
By (4.1) the series below converge absolutely, and for every scalar $`w`
$$`\sum_{n\ge0}\pi_n(t)\,w^n(I+Q)^n=e^{-t}e^{tw(I+Q)}=e^{t(w-1)}e^{twQ}, \qquad
\sum_{n\ge0}\pi_n(t)\,w^nb_n=e^{t(w-1)}F(tw). \tag{4.2}`

{blueprint_decl ConvexISP.poisson (displayLabel := "4.1")}

_Proof._ (a) Choose $`C\ge0` with $`\operatorname{Re}(e^{in\theta}b_n)\le C` for all $`n`, and put
$`u_n=C-\operatorname{Re}(e^{in\theta}b_n)\ge0`. Then
$`e^{-in\theta}u_n=Ce^{-in\theta}-\frac12b_n-\frac12e^{-2in\theta}\overline{b_n}`. Since the weights
are real, (4.2) gives
$$`\begin{align*} \sum_n\pi_n(t)e^{-in\theta}u_n &=Ce^{t(e^{-i\theta}-1)}-\tfrac12F(t) -\tfrac12\,\overline{e^{t(e^{2i\theta}-1)}F(te^{2i\theta})},
\\ \sum_n\pi_n(t)u_n&=C-\operatorname{Re}\bigl(e^{t(e^{i\theta}-1)}F(te^{i\theta})\bigr).
\end{align*}`
As $`u_n\ge0`, the modulus of the first sum is at most the second sum. Using
$`|e^{t(e^{i\vartheta}-1)}|=e^{-t(1-\cos\vartheta)}` for real $`\vartheta` we obtain
$$`|F(t)|\le4C+2e^{-t(1-\cos\theta)}|F(te^{i\theta})| +e^{-t(1-\cos2\theta)}|F(te^{2i\theta})| .`
Because $`\theta\notin\pi\mathbb Z`, the numbers $`1-\cos\theta` and $`1-\cos2\theta` are positive.
By (4.1), $`|F(z)|\le C_\varepsilon\lVert x\rVert\lVert x^*\rVert e^{\varepsilon|z|}` for every
$`\varepsilon>0`. So the last two terms tend to $`0` as $`t\to\infty`, and $`F` is bounded on
$`[0,\infty)`.

(b) Choose $`C\ge0` with $`(-1)^nb_n\le C` for all $`n`, and put $`u_n=C-(-1)^nb_n\ge0`. Then
$`(-1)^nu_n=(-1)^nC-b_n`, and (4.2), with $`w=1` and $`w=-1`, gives
$$`\sum_n\pi_n(t)(-1)^nu_n=Ce^{-2t}-F(t),\qquad \sum_n\pi_n(t)u_n=C-e^{-2t}F(-t).`
As $`u_n\ge0`, the modulus of the first sum is at most the second sum, and hence
$`|F(t)|\le2C+e^{-2t}|F(-t)|`, which is bounded on $`[0,\infty)` by (4.1). □

*Remark 4.2 (The excluded angles).* The proof of (a) needs $`1-\cos\theta>0`, that is,
$`\theta\notin2\pi\mathbb Z`, and $`1-\cos2\theta>0`, that is, $`\theta\notin\pi\mathbb Z`. The
second condition comes from the term with $`\overline{b_n}`, which appears because only the real
part of $`e^{in\theta}b_n` is controlled. For $`\theta=0` the factor $`e^{-t(1-\cos\theta)}` does
not decay. For $`\theta=\pi` the factor $`e^{-t(1-\cos2\theta)}` equals $`1` and
$`F(te^{2i\theta})=F(t)`, so that the inequality becomes vacuous. In the real case (b) the numbers
$`b_n` are real, no conjugate term appears, and $`\theta=\pi` is allowed. This is why negative real
scalars can be treated on real spaces (Corollary {bpref "cor:B2"}[B2]), but not by part (a) on
complex spaces (compare Proposition {bpref "prop:negative"}[6.5]), and why positive real scalars are
not covered at all (Section {ref "sec:real-scalars"}[6.b]).

*Remark 4.3 (Comparison with Theorem {bpref "thm:half-bounded"}[3.1]).* Let $`S=\lambda(I+Q)` with
$`\lambda\ne0`. The generating function $`f(z)=\sum_n\langle S^nx,x^*\rangle
z^n=\langle(I-zS)^{-1}x,x^*\rangle` is holomorphic on $`\mathbb C\setminus\{1/\lambda\}` and tends
to $`0` at infinity. So $`1/\lambda` is its only possible singularity, and, by Liouville's theorem,
it is a genuine singularity unless $`f` vanishes identically. Suppose that $`|\lambda|>1`, with
$`\lambda\notin\mathbb R` if $`X` is complex and $`\lambda<-1` if $`X` is real, and that the real
parts of the coefficients $`\langle S^nx,x^*\rangle` are bounded above by $`C`. Then Theorem
{bpref "thm:half-bounded"}[3.1](b) forces all the coefficients to vanish. In the complex case,
Pringsheim's theorem, applied to the series with non-negative coefficients
$`C-\operatorname{Re}\langle S^nx,x^*\rangle`, first shows that the Taylor series of the symmetrised
function $`\frac12(f+f^\#)` converges on the unit disc; reflection then continues $`f` across
$`1/\lambda`, and Liouville's theorem gives $`f=0`. The restriction on $`\lambda` is needed. On
$`X=\mathbb C`, with $`Q=0` and $`x=1`, the functional $`x^*(z)=-z` gives the coefficients $`-2^n`
for $`\lambda=2`, which are bounded above and do not vanish; and $`x^*(z)=iz` gives the coefficients
$`i(-2)^n` for $`\lambda=-2`, whose real parts vanish. If $`|\lambda|=1`, the point $`1/\lambda`
lies on the circle of convergence, and nothing of this survives. Lemma {bpref "lem:poisson"}[4.1]
uses instead the nature of the singularity: the averages $`e^{t(w-1)}F(tw)` decay along $`|w|=1`,
$`w\ne1`, because $`F` has exponential type zero. The price is that the conclusion is only
boundedness of $`F` on a half-line. The twist by $`e^{-in\theta}` is what isolates $`F(t)`. Without
it ($`\theta=0`) one only obtains the one-sided bound $`\operatorname{Re} F(t)\le C`, which carries
no information on the size of the Taylor coefficients of $`F`; see Section
{ref "sec:real-scalars"}[6.b].

# Super-fast nilpotent approximation

{blueprint_decl ConvexISP.SA (displayLabel := "4.4")}

{blueprint_decl ConvexISP.IsSAData.properties (displayLabel := "4.5")}

_Proof._ (a) Since $`d_j\ge1`, we have $`\ell_j\ge\ell_j/d_j^{\,2}\to\infty`, and (4.3) gives
$`\lVert T-N_j\rVert\le1/\ell_j`.

(b) If $`M=0`, then $`T=0`. Let $`M>0`. For every $`j`,
$$`T^{d_j}=T^{d_j}-N_j^{d_j}=\sum_{k=0}^{d_j-1}T^k(T-N_j)N_j^{d_j-1-k},`
and therefore, by (4.3),
$$`\lVert T^{d_j}\rVert\le d_jM^{d_j-1}\lVert T-N_j\rVert
\le\frac{d_jM^{d_j-1}e^{-M\ell_j}}{\ell_j}.`
For the indices $`j` with $`\ell_j\ge1` we take $`d_j`th roots, and use $`d^{1/d}\le2` for all
integers $`d\ge1` and $`M^{(d-1)/d}\le\max\{1,M\}`:
$$`\lVert T^{d_j}\rVert^{1/d_j}\le2\max\{1,M\}\exp\Bigl(-M\,\frac{\ell_j}{d_j}\Bigr).`
Since $`\ell_j/d_j\ge\ell_j/d_j^{\,2}\to\infty`, the right-hand side tends to $`0` as $`j\to\infty`.
As $`r(T)=\inf_{k\ge1}\lVert T^k\rVert^{1/k}\le\lVert T^{d_j}\rVert^{1/d_j}` for every $`j`, we
obtain $`r(T)=0`. No monotonicity of the integers $`d_j` is needed.

(c) Let $`\kappa=\lVert V\rVert\lVert V^{-1}\rVert\ge1`. The operators $`cVN_jV^{-1}` are nilpotent,
with $`(cVN_jV^{-1})^{d_j}=0`, and the constant $`|c|\kappa M` and the numbers $`\ell_j/(|c|\kappa)`
satisfy (4.3) for $`cVTV^{-1}`, because $`\lVert cVTV^{-1}-cVN_jV^{-1}\rVert\le|c|\kappa\lVert
T-N_j\rVert`. □

{blueprint_decl ConvexISP.powStar_lemma (displayLabel := "4.6")}

_Proof._ (a) Along a sequence $`d\to\infty` we have $`\lVert T^d\rVert^{1/d}\le d^{-2}`, and
$`r(T)=\inf_k\lVert T^k\rVert^{1/k}`.

(b) A nilpotent operator satisfies ($`\ast`) trivially. Let $`N_j,d_j,M,\ell_j` be as in Definition
{bpref "def:SA"}[4.4]. If $`M=0`, then $`T=0`. Let $`M>0`. If some integer $`d` equals $`d_j` for
infinitely many $`j`, then $`\lVert T^d\rVert\le dM^{d-1}\lVert T-N_j\rVert\to0` along these $`j`,
as in the proof of Lemma {bpref "lem:SA-qn"}[4.5](b), and $`T^d=0`. Otherwise $`d_j\to\infty`, and
the estimate in the proof of Lemma {bpref "lem:SA-qn"}[4.5](b) gives, for large $`j`,
$$`d_j^{\,2}\lVert T^{d_j}\rVert^{1/d_j}
\le2\max\{1,M\}\,d_j^{\,2}\exp\Bigl(-M\,\frac{\ell_j}{d_j^{\,2}}\,d_j\Bigr)
\le2\max\{1,M\}\,d_j^{\,2}e^{-Md_j}\longrightarrow0,`
because $`\ell_j/d_j^{\,2}\ge1` for large $`j`.

(c) We have $`\lVert W^d\rVert=\sup_k\prod_{i=k}^{k+d-1}i^{-3}=(d!)^{-3}`, and $`(d/e)^d\le d!\le
d^d`. Hence $`d^{\,2}\lVert W^d\rVert^{1/d}\le d^{\,2}(e/d)^3\to0`, and $`\lVert W^d\rVert^{1/d}\ge
d^{-3}` for all $`d`. If $`W` belonged to $`\mathcal{SA}(\ell^2)`, then, as $`W` is not nilpotent,
the proof of (b) would give $`d_j\to\infty` and $`\lVert
W^{d_j}\rVert^{1/d_j}\le2\max\{1,M\}e^{-Md_j}` for large $`j`, with $`M>0`, which contradicts
$`\lVert W^{d_j}\rVert^{1/d_j}\ge d_j^{-3}`. □

The operator $`W` in (c) has non-trivial invariant subspaces; it only shows that ($`\ast`) is a
weaker condition than super-fast approximation.

{blueprint_decl ConvexISP.markov (displayLabel := "4.7")}

_Proof._ For a polynomial $`q` of degree at most $`m` with real coefficients, A. A. Markov's
inequality $`\max_{[-1,1]}|q'|\le m^2\max_{[-1,1]}|q|` (see {citep BE95}[Theorem 5.1.8]),
transported to $`[0,L]` by an affine change of variable, gives
$`\max_{[0,L]}|q'|\le(2m^2/L)\max_{[0,L]}|q|`. The same inequality holds for $`p`. Indeed, let
$`t_0\in[0,L]`, and choose $`\alpha\in\mathbb C` with $`|\alpha|=1` and $`\alpha p'(t_0)=|p'(t_0)|`.
The function $`q(t)=\operatorname{Re}(\alpha p(t))`, $`t\in\mathbb R`, is a polynomial of degree at
most $`m` with real coefficients, and $`q'(t_0)=|p'(t_0)|` and $`|q|\le|p|`. Iterating the
inequality $`k` times, using that $`p^{(j)}` has degree at most $`m`, gives the assertion. □

{blueprint_decl ConvexISP.prop_markov (displayLabel := "4.8")}

_Proof._ Let $`N_j,d_j,M,\ell_j` be as in Definition {bpref "def:SA"}[4.4], and put $`F(t)=\langle
e^{t\omega T}x,x^*\rangle` and
$$`p_j(t)=\langle e^{t\omega N_j}x,x^*\rangle =\sum_{k<d_j}\frac{t^k\omega^k}{k!}\langle
N_j^kx,x^*\rangle ;`
$`p_j` is a polynomial of degree less than $`d_j`. For operators $`A,B` of norm at most $`M`,
Duhamel's formula $`e^{zA}-e^{zB}=\int_0^1e^{szA}\,z(A-B)\,e^{(1-s)zB}\,ds` gives $`\lVert
e^{zA}-e^{zB}\rVert\le|z|e^{M|z|}\lVert A-B\rVert`. Hence, by (4.3),
$$`|F(t)-p_j(t)|\le te^{Mt}\lVert T-N_j\rVert\lVert x\rVert\lVert x^*\rVert \le\lVert x\rVert\lVert
x^*\rVert\qquad(0\le t\le\ell_j).`
If $`|F|\le C` on $`[0,\infty)`, then $`|p_j|\le C'=C+\lVert x\rVert\lVert x^*\rVert` on
$`[0,\ell_j]`, and Lemma {bpref "lem:markov"}[4.7] gives, for $`k\ge1`,
$$`\bigl|\langle N_j^kx,x^*\rangle\bigr|=|p_j^{(k)}(0)| \le
C'\Bigl(\frac{2d_j^{\,2}}{\ell_j}\Bigr)^k\longrightarrow0 \qquad(j\to\infty).`
Since $`N_j\to T` in norm and $`\lVert N_j\rVert\le M`, the left-hand side tends to $`|\langle
T^kx,x^*\rangle|`. So $`\langle T^kx,x^*\rangle=0`. □

{blueprint_decl ConvexISP.prop_markov_star (displayLabel := "4.9")}

_Proof._ Let $`F(t)=\langle e^{t\omega T}x,x^*\rangle` and $`C_0=\sup_{t\ge0}|F(t)|`. If $`T` is
nilpotent, then $`F` is a polynomial which is bounded on $`[0,\infty)`; so it is constant, and its
derivatives at $`0`, which are the numbers $`\omega^k\langle T^kx,x^*\rangle`, vanish for $`k\ge1`.
Let $`T` be not nilpotent, and put $`C=\max\{1,\lVert T\rVert\}` and $`a_d=\lVert
T^d\rVert^{1/(2d)}>0`. By ($`\ast`) there is a sequence of integers $`d\to\infty` along which
$`d^{\,2}a_d^{\,2}\to0`, hence $`da_d\to0`; we may assume that $`a_d\le1` along it. For such $`d`
and $`k\ge d`, write $`k=md+r` with $`m\ge1` and $`0\le r<d`. Then $`2md\ge md+r=k`, and
$$`\lVert T^k\rVert\le\lVert T^d\rVert^m\lVert T\rVert^r=a_d^{\,2md}\lVert T\rVert^r\le(Ca_d)^k .`
Put $`L_d=d/(2eCa_d)`. For $`0\le t\le L_d`, using $`k!\ge(k/e)^k`,
$$`\Bigl\lVert e^{t\omega T}-\sum_{k<d}\frac{(t\omega T)^k}{k!}\Bigr\rVert \le\sum_{k\ge
d}\frac{(L_dCa_d)^k}{k!} \le\sum_{k\ge d}\Bigl(\frac{eL_dCa_d}k\Bigr)^k =\sum_{k\ge d}\Bigl(\frac
d{2k}\Bigr)^k\le2^{1-d}\le1 .`
So the polynomial $`p_d(t)=\sum_{k<d}\frac{t^k\omega^k}{k!}\langle T^kx,x^*\rangle`, of degree less
than $`d`, satisfies $`|p_d|\le C_0+\lVert x\rVert\lVert x^*\rVert` on $`[0,L_d]`. Let $`k\ge1`. For
$`d>k`, Lemma {bpref "lem:markov"}[4.7] gives
$$`\bigl|\langle T^kx,x^*\rangle\bigr|=|p_d^{(k)}(0)| \le\bigl(C_0+\lVert x\rVert\lVert
x^*\rVert\bigr)\Bigl(\frac{2d^{\,2}}{L_d}\Bigr)^k =\bigl(C_0+\lVert x\rVert\lVert
x^*\rVert\bigr)\bigl(4eC\,da_d\bigr)^k ,`
and the right-hand side tends to $`0` along the sequence. Hence $`\langle T^kx,x^*\rangle=0`. □

# Proofs of Theorem B and Corollaries B1 and B2

_Proof of Theorem {bpref "thm:B"}[B]._ The operator $`T` is quasinilpotent by Lemma
{bpref "lem:SA-qn"}[4.5](b), respectively by Lemma {bpref "lem:star"}[4.6](a), and $`F_{x,x^*}` is
an entire function which coincides with $`z\mapsto\langle e^{zT}x,x^*\rangle` on $`\mathbb F`. Let
$`x\ne0` and $`x^*\ne0`, and suppose that $`F_{x,x^*}` is bounded on a half-line
$`\{z_0+t\omega:t\ge0\}`. Put $`x'=e^{z_0T}x`; it is non-zero because $`e^{z_0T}` is invertible. As
$`F_{x,x^*}(z_0+t\omega)=\langle e^{t\omega T}x',x^*\rangle`, Proposition
{bpref "prop:markov"}[4.8], respectively Proposition {bpref "prop:markov-star"}[4.9], gives
$`\langle T^kx',x^*\rangle=0` for $`k\ge1`. The closed linear span $`Z` of $`\{T^kx':k\ge1\}` is
invariant under $`T` and contained in $`\ker x^*\ne X`, so $`Z=\{0\}` and $`Tx'=0`. Then $`\ker T`
is a non-zero invariant subspace, hence $`\ker T=X` and $`T=0`. This is impossible, because
$`\operatorname{Lat}(0)` is not trivial when $`\dim X\ge2`. □

_Proof of Corollary {bpref "cor:B1"}[B1]._ Write $`\lambda=\rho e^{i\theta}` with $`\rho\ge1` and
$`\theta\in\mathbb R\setminus\pi\mathbb Z`, and put $`S=\lambda(I+wT)` and $`Q=wT`, which is
quasinilpotent. Suppose that $`S` has a non-trivial closed invariant convex set. By Lemma
{bpref "lem:convex-basic"}[2.1] there are non-zero $`x`, $`x^*` and $`C\ge0` with
$`\operatorname{Re}\langle S^nx,x^*\rangle\le C` for all $`n`. With
$`b_n=\langle(I+Q)^nx,x^*\rangle` this reads $`\operatorname{Re}(e^{in\theta}b_n)\le C\rho^{-n}\le
C`. By Lemma {bpref "lem:poisson"}[4.1](a), the function $`t\mapsto\langle
e^{twT}x,x^*\rangle=F_{x,x^*}(tw)` is bounded on $`[0,\infty)`; that is, $`F_{x,x^*}` is bounded on
the half-line $`\{t\,w/|w|:t\ge0\}`. This contradicts Theorem {bpref "thm:B"}[B]. The equivalent
formulation is Lemma {bpref "lem:convex-basic"}[2.1](iii), and the assertion about $`S^*` follows
from Lemma {bpref "lem:necessary"}[2.2](c). □

_Proof of Corollary {bpref "cor:B2"}[B2]._ Put $`S=-\rho(I+wT)` and
$`b_n=\langle(I+wT)^nx,x^*\rangle`, which is real. As above, a non-trivial closed invariant convex
set would give non-zero $`x`, $`x^*` and $`C\ge0` with $`(-1)^nb_n\le C\rho^{-n}\le C` for all $`n`.
By Lemma {bpref "lem:poisson"}[4.1](b), $`F_{x,x^*}` is bounded on the half-line
$`\{t\,w/|w|:t\ge0\}` of $`\mathbb R`, contrary to Theorem {bpref "thm:B"}[B]. □

# Orbit hulls on the unit circle

The argument of Corollaries {bpref "cor:B1"}[B1] and {bpref "cor:B2"}[B2] does not need the lattice
of $`T` to be trivial. Without this assumption it determines the closed convex hulls of the orbits.
For $`\lambda\in\mathbb C` with $`|\lambda|=1` let
$$`D_\lambda=\overline{\operatorname{conv}}\,\{\lambda^n:n\ge0\}\subset\mathbb C .`
If $`\lambda=e^{i\theta}` with $`\theta/\pi` irrational, then $`D_\lambda` is the closed unit disc;
if $`\lambda` is a root of unity, $`D_\lambda` is the convex polygon with vertices $`\lambda^n`; and
$`D_{-1}=[-1,1]`.

{blueprint_decl ConvexISP.orbit_hull_theorem (displayLabel := "4.10")}

_Proof._ The set $`D_\lambda x` is compact and $`Y_x` is a closed subspace, so the right-hand side
$`R_x` of (4.4) is closed and convex. By the binomial formula, $`S^nx=\lambda^nx+\sum_{k=1}^n\binom
nk\lambda^nw^kT^kx\in\lambda^nx+Y_x`. Hence the left-hand side is contained in $`R_x`. Suppose that
some $`v=cx+y`, with $`c\in D_\lambda` and $`y\in Y_x`, does not belong to the left-hand side. By
the Hahn–Banach separation theorem there is a continuous real-linear functional $`\varphi` on $`X`
with $`\varphi(v)>M=\sup_n\varphi(S^nx)`. Write $`\varphi=\operatorname{Re} x^*` with $`x^*\in X^*`
if $`\mathbb F=\mathbb C`, and $`\varphi=x^*` if $`\mathbb F=\mathbb R`, and let
$`b_n=\langle(I+wT)^nx,x^*\rangle`.

If $`\mathbb F=\mathbb C`, write $`\lambda=e^{i\theta}` with $`\theta\notin\pi\mathbb Z`. Then
$`\operatorname{Re}(e^{in\theta}b_n)\le M` for all $`n`, and Lemma {bpref "lem:poisson"}[4.1](a),
applied to the quasinilpotent operator $`Q=wT`, shows that $`t\mapsto\langle e^{tw T}x,x^*\rangle`
is bounded on $`[0,\infty)`. If $`\mathbb F=\mathbb R`, then $`(-1)^nb_n\le M`, and Lemma
{bpref "lem:poisson"}[4.1](b) gives the same conclusion. In both cases Proposition
{bpref "prop:markov"}[4.8] or {bpref "prop:markov-star"}[4.9], applied with $`\omega=w/|w|`, gives
$`\langle T^kx,x^*\rangle=0` for $`k\ge1`. Thus $`x^*`, and hence $`\varphi`, vanishes on $`Y_x`,
and $`\varphi(S^nx)=\operatorname{Re}(\lambda^n\langle x,x^*\rangle)=\varphi(\lambda^nx)` for all
$`n`. The supremum of the continuous real-linear functional $`c'\mapsto\varphi(c'x)` over
$`D_\lambda` equals its supremum over the points $`\lambda^n`. Therefore
$`\varphi(v)=\varphi(cx)\le\sup_n\varphi(\lambda^nx)=M`, a contradiction.

For the second assertion, let $`L_T` be the left multiplication $`B\mapsto TB` on the Banach space
$`\mathcal B(X)`. Then $`L_T^d=L_{T^d}` and $`\lVert L_B\rVert=\lVert B\rVert` for every
$`B\in\mathcal B(X)`. So $`L_T` satisfies ($`\ast`) if $`T` does, and $`L_T\in\mathcal{SA}(\mathcal
B(X))`, with the nilpotent operators $`L_{N_j}`, if $`T\in\mathcal{SA}(X)` with the nilpotent
operators $`N_j`. Apply (4.4) to $`L_T` and the vector $`I`; the orbit of $`I` under
$`\lambda(I+wL_T)` is $`\{S^n:n\ge0\}`, and $`Y_I` is the closed span of $`\{T^k:k\ge1\}`. □

If $`\dim X\ge2` and $`\operatorname{Lat}(T)` is trivial, then $`T` is injective and $`Y_x` is a
non-zero closed invariant subspace for every $`x\ne0`, so that $`Y_x=X`. Then (4.4) says that the
orbit of every non-zero vector has a dense convex hull; this gives again Corollaries
{bpref "cor:B1"}[B1] and {bpref "cor:B2"}[B2] for $`|\lambda|=1` and $`\rho=1`.
