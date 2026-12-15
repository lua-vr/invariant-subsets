import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremC
import Convex.TowerRealConstruction

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Towers with super-decay" =>
%%%
tag := "sec:towers"
htmlSplit := .never
%%%

In this section we recall the towers of the coupled-block construction, following
{citep Bad26a}[Sections 3, 5 and 6] and {citep Bad26b}[Sections 2 and 3], and we state precisely
which of their properties we use. We then show that the limit operators of towers satisfying (T6)
belong to $`\mathcal{SA}(H)`, and we prove Theorem C.

# Blocks and slots

A _block_ is a pair $`(K,t)`, where $`K` is a complex Hilbert space of finite dimension $`d\ge1` and
$`t` is a nilpotent operator on $`K` with a cyclic vector $`e`. Then $`e,te,\dots,t^{d-1}e` is a
basis of $`K`, so that $`t^d=0`, the operators $`I,t,\dots,t^{d-1}` are linearly independent, and
the minimal polynomial of $`t` is $`z^d`. The block is _real_ if $`K=K_{\mathbb R}\oplus iK_{\mathbb
R}` for a real Hilbert space $`K_{\mathbb R}`, the _real subspace_, and $`t` maps $`K_{\mathbb R}`
into itself. We put
$$`\mathcal I(t)=\{t^2p(t):p\in\mathbb C[z]\},\qquad \mathcal I_1(t)=\{A\in\mathcal I(t):\lVert
A\rVert\le1\}.`
Every $`A\in\mathcal I(t)` is $`A=q_A(t)` for a unique polynomial $`q_A(z)=\sum_{j=2}^{d-1}a_jz^j`,
and
$$`L(t)=\max\Bigl\{1,\ \sup_{A\in\mathcal I_1(t)}\sum_{j=2}^{d-1}j\,|a_j|\Bigr\}`
is finite, because $`\mathcal I(t)` is finite-dimensional.

Let $`D\ge3`. The orthogonal sum $`K^D` of $`D` copies of $`K` consists of the vectors
$`v=(v_0,\dots,v_{D-1})` with $`v_s\in K`; the $`s`th copy is _slot_ $`s`. For $`b\in K` we write
$`[b]_s` for the vector with $`b` in slot $`s` and $`0` elsewhere. For $`A\in\mathcal B(K)` the
operator $`A\otimes I_D` acts as $`A` in every slot. Let $`\iota_-b=[b]_0` and
$`\iota_+b=[b]_{D-1}`, let $`E_\pm=\iota_\pm\iota_\pm^*` be the orthogonal projections onto the
first and the last slot, and put
$$`\iota=\tfrac1{\sqrt2}(\iota_-+\iota_+),\qquad V_\pm=\sqrt2\,\iota_\pm^*,\qquad
A_-\oplus0\oplus\cdots\oplus0\oplus A_+ =\iota_-A_-\iota_-^*+\iota_+A_+\iota_+^*`
for $`A_\pm\in\mathcal B(K)`. Thus $`\iota\colon K\to K^D` is an isometry with $`(A\otimes
I_D)\iota=\iota A`, and $`V_\pm\iota=I_K`.

# Towers and the limit operator

{blueprint_decl ConvexISP.Tower (displayLabel := "5.1")}

Here $`\tau_n` bounds the perturbation made at level $`n`, $`\mu_n` is a _Reach constant_ of the
block $`(K_n,t_n)`, and $`\Gamma_n` bounds the error of Split at level $`n`. Since $`\dim K_0\ge1`
and $`D_n\ge3`, we have $`d_n=d_0D_1\cdots D_n\ge3^n`. Besides (T5), we use the condition (T6) of
Section {ref "sec:intro"}[1]:

(T6) _Super-decay._ $`\tau_{n+1}\le\exp(-2n\,d_n^{\,2})` for every $`n\ge1`.

_The limit space._ The maps $`\iota` of the slots of $`K_n` give isometries $`K_{n-1}\to K_n`, and
we identify $`K_{n-1}` with its image. The limit space $`H` is the completion of $`\bigcup_nK_n`; it
is a separable infinite-dimensional complex Hilbert space. In a real tower the closure $`H_{\mathbb
R}` of $`\bigcup_nK_{n,\mathbb R}` is a real Hilbert space, and $`H=H_{\mathbb R}\oplus iH_{\mathbb
R}`.

_Amplification._ For $`A\in\mathcal B(K_n)` the operators $`A\otimes I_{D_{n+1}}\otimes\cdots\otimes
I_{D_m}` on $`K_m`, $`m\ge n`, are compatible with the inclusions and define an operator $`\widehat
A` on $`H`, the _amplification_ of $`A`. The map $`A\mapsto\widehat A` is a unital isometric
$`*`-homomorphism of $`\mathcal B(K_n)` into $`\mathcal B(H)`, and $`\widehat{A\otimes
I_{D_{n+1}}}=\widehat A`. In a real tower, $`\widehat A` maps $`H_{\mathbb R}` into itself if $`A`
maps $`K_{n,\mathbb R}` into itself. See {citep Bad26a}[Section 6] and {citep Bad26b}[Section 2].

_The limit operator._ By (T1), $`\lVert\widehat t_{n+1}-\widehat t_n\rVert =\lVert
t_{n+1}-t_n\otimes I_{D_{n+1}}\rVert\le\tau_{n+1}`, and $`\sum_{m>n}\tau_m\le2\tau_{n+1}`. Hence the
operators $`\widehat t_n` converge in norm to an operator $`T` on $`H`, the _limit operator_, and
$$`\lVert T\rVert\le1,\qquad\lVert\widehat t_n\rVert\le1,\qquad \widehat t_n^{\,d_n}=0,\qquad \lVert
T-\widehat t_n\rVert\le2\tau_{n+1}\qquad(n\ge0). \tag{5.1}`
In a real tower, $`T` maps $`H_{\mathbb R}` into itself, and $`T=(T_{\mathbb R})_{\mathbb C}`.

{blueprint_decl ConvexISP.Tower.tower_theorem (displayLabel := "5.2")}

The first assertion uses only (T1)–(T4). The second follows at once from (5.1): as $`T` and
$`\widehat t_n` are contractions and $`\widehat t_n^{\,d_n}=0`,
$$`\lVert T^{d_n}\rVert=\lVert T^{d_n}-\widehat t_n^{\,d_n}\rVert \le d_n\lVert T-\widehat
t_n\rVert\le2d_n\tau_{n+1}\le2^{-nd_n}`
by (T5), so that $`r(T)\le\lVert T^{d_n}\rVert^{1/d_n}\le2^{-n}` for every $`n`. We shall use the
stronger condition (T6), which gives super-fast nilpotent approximation (Proposition
{bpref "prop:tower-SA"}[5.5]).

# The step and the order of choices

Towers are constructed inductively by the following perturbation step. We state the properties which
we use; in {citep Bad26a}[] they are contained in Proposition 5.1 and in Step 1 of its proof, and in
{citep Bad26b}[] in Proposition 3.2 and its proof.

{blueprint_decl ConvexISP.step (displayLabel := "5.3")}

The integer $`D`, the operator $`R` and the bound $`c_{\mathrm{step}}L\tau` in (c) do not depend on
$`\varepsilon`; only the block $`S_\varepsilon` and the Reach constant $`\mu(\varepsilon)` do. The
value of $`c_{\mathrm{step}}` plays no role: we use only $`c_{\mathrm{step}}\ge2`. The explicit form
of $`R` is not needed here; see {citep Bad26a}[Section 5] and {citep Bad26b}[Section 3].

{blueprint_decl ConvexISP.construction (displayLabel := "5.4")}

_Proof._ This is the construction of {citep Bad26a}[Proposition 6.2] and {citep Bad26b}[Proposition 3.3];
the latter already allows prescribed upper bounds $`b_n` of this kind. We recall the construction in
order to make the order of the choices explicit. Suppose that the tower has been constructed up to
level $`n\ge0`, with $`\lVert t_n\rVert\le\lVert t_0\rVert+\tau_1+\cdots+\tau_n`. Choose
$`\tau_{n+1}>0` such that
$$`\begin{gather*} \tau_{n+1}\le b_n;\qquad \tau_1\le\tfrac12(1-\lVert t_0\rVert)\ \text{if
}n=0,\qquad \tau_{n+1}\le\tfrac12\tau_n\ \text{if }n\ge1; \\
c_{\mathrm{step}}L(t_n)\tau_{n+1}\le2^{-n-3}\min_{1\le m\le n}\mu_m\ \text{if }n\ge1. \end{gather*}`
These are finitely many positive upper bounds, which depend only on the tower up to level $`n`. Then
$`\lVert t_n\rVert+\tau_{n+1}\le\lVert t_0\rVert+2\tau_1\le1`, so Proposition
{bpref "prop:step"}[5.3] applies to $`(K_n,t_n)` with $`\tau=\tau_{n+1}`. It gives $`D_{n+1}=D` and
$`R`. Now choose any $`\varepsilon_{n+1}>0` with $`\varepsilon_{n+1}\lVert R\rVert\le\tau_{n+1}`,
and put
$$`K_{n+1}=K_n^{D_{n+1}},\qquad t_{n+1}=S_{\varepsilon_{n+1}},\qquad
\mu_{n+1}=\mu(\varepsilon_{n+1}),\qquad \Gamma_{n+1}=c_{\mathrm{step}}L(t_n)\tau_{n+1}.`
Then $`\lVert t_{n+1}\rVert\le\lVert t_n\rVert+\tau_{n+1}`, which continues the induction.
Conditions (T1), (T2) and (T3) at level $`n+1` follow from Proposition {bpref "prop:step"}[5.3];
note that $`\Gamma_{n+1}` does not depend on $`\varepsilon_{n+1}`. The first half of (T4) holds
because $`c_{\mathrm{step}}\ge2`. For the second half, let $`m>n\ge1`; the bound chosen at stage
$`m-1\ge n` gives $`\Gamma_m=c_{\mathrm{step}}L(t_{m-1})\tau_m\le2^{-m-2}\mu_n`, and so
$`\sum_{m>n}\Gamma_m\le2^{-n-2}\mu_n\le\mu_n/4`.

The quantities which depend on $`\varepsilon_{n+1}`, namely $`t_{n+1}`, the Reach constant
$`\mu_{n+1}` and the coefficient bound $`L(t_{n+1})`, enter only into the bounds for
$`\tau_{n+2},\tau_{n+3},\dots`, which are chosen afterwards; this is the order of choices of
{citep Bad26a}[Remark 6.3]. In particular, it does no harm that $`L(t_{n+1})` may be very large when
$`\varepsilon_{n+1}` is small. For the last assertion take $`b_0=1/(2d_0)` and
$`b_n=\min\{2^{-nd_n}/(2d_n),\exp(-2n\,d_n^{\,2})\}` for $`n\ge1`. □

# Super-fast approximation

{blueprint_decl ConvexISP.Tower.tower_SA (displayLabel := "5.5")}

_Proof._ By (5.1) and (T6),
$$`\ell_ne^{\ell_n}\lVert T-\widehat t_n\rVert \le2n\,d_n^{\,2}\,e^{nd_n^2}e^{-2nd_n^2}
=2n\,d_n^{\,2}\,e^{-nd_n^2}\le\frac2e<1 \qquad(n\ge1),`
and $`\ell_n/d_n^{\,2}=n\to\infty`; also $`\lVert T\rVert\le1`, $`\lVert\widehat t_n\rVert\le1` and
$`\widehat t_n^{\,d_n}=0`. So $`T\in\mathcal{SA}(H)`, and $`T` is quasinilpotent by Lemma
{bpref "lem:SA-qn"}[4.5](b). The lattice of $`T` is trivial by Theorem {bpref "thm:tower"}[5.2]. In
a real tower the operators $`\widehat t_n` and $`T` map $`H_{\mathbb R}` into itself, and
restriction to $`H_{\mathbb R}` does not increase norms; so the same estimates hold for the
restrictions, and $`T_{\mathbb R}\in\mathcal{SA}(H_{\mathbb R})`. Since $`(T_{\mathbb R})_{\mathbb
C}=T`, the operator $`T_{\mathbb R}` is quasinilpotent and $`\operatorname{Lat}((T_{\mathbb
R})_{\mathbb C})` is trivial; that is, $`T_{\mathbb R}\in\mathcal Q_{\mathrm{triv}}(H_{\mathbb R})`.
□

Condition (T6) implies (T5) for $`n\ge1`: since $`\ln(2d)<d` for $`d\ge1`, we have
$`\ln(2d_n)+nd_n\ln2<2n\,d_n^{\,2}`, that is, $`2d_n\exp(-2n\,d_n^{\,2})<2^{-nd_n}`. The case $`n=0`
of (T5) plays no role in quasinilpotence, so (T5) need not be assumed separately in Theorem
C.

# Proof of Theorem C

_Proof of Theorem C._ (a) By Proposition {bpref "prop:tower-SA"}[5.5],
$`T\in\mathcal{SA}(H)` and $`\operatorname{Lat}(T)=\{\{0\},H\}`. As $`\dim H\ge2` and $`H` is
reflexive, Corollary {bpref "cor:B1"}[B1] applies.

(b) By Proposition {bpref "prop:tower-SA"}[5.5], $`T_{\mathbb R}\in\mathcal{SA}(H_{\mathbb
R})\cap\mathcal Q_{\mathrm{triv}}(H_{\mathbb R})`. The lattice of $`T_{\mathbb R}` is trivial,
because the complexification of a closed invariant subspace of $`T_{\mathbb R}` is a closed
invariant subspace of $`T`. So the first assertion follows from Corollary {bpref "cor:B2"}[B2]. For
the second, let $`w\in\mathbb R\setminus\{0\}`. If $`\lambda\notin\mathbb R` and $`|\lambda|\ge1`,
apply (a). If $`|\lambda|<1`, then $`r(\lambda(I+wT))=|\lambda|<1`, and Lemma
{bpref "lem:necessary"}[2.2](b) applies. If $`\lambda\in\mathbb R`, then $`\lambda(I+wT)` maps the
real Hilbert space $`H_{\mathbb R}` into itself, since $`T` does and $`\lambda,w` are real; then
$`H_{\mathbb R}` is a non-trivial closed invariant convex set (Remark
{bpref "rem:realification"}[2.3]). □

*Remark 5.6 (Operators near an amplified nilpotent matrix).* Operators to which Theorem
{bpref "thm:B"}[B] applies can also be obtained directly from the statement of
{citep Bad26b}[Theorem A]. Let $`N` be a nilpotent operator on a non-zero finite-dimensional Hilbert
space $`K` over $`\mathbb F`, let $`\delta>0`, and let $`(a_k)_{k\ge1}` be a sequence of positive
numbers. By {citep Bad26b}[Theorem A] there are an operator $`T\in\mathcal
Q_{\mathrm{triv}}(K\otimes\ell^2(\mathbb N,\mathbb F))` with $`\lVert T-N\otimes I\rVert<\delta` and
a strictly increasing sequence of integers $`d_n` with $`\lVert T^{d_n}\rVert\le a_{d_n}` for every
$`n`. For $`a_k=e^{-k^2}` we obtain $`d_n^{\,2}\lVert T^{d_n}\rVert^{1/d_n}\le
d_n^{\,2}e^{-d_n}\to0`, so that $`T` satisfies ($`\ast`). As $`T\in\mathcal Q_{\mathrm{triv}}`, the
lattices of $`T` and of $`T_{\mathbb C}` are trivial, and $`T_{\mathbb C}` satisfies ($`\ast`) as
well, because $`\lVert T_{\mathbb C}^{\,d}\rVert=\lVert T^d\rVert`. Hence Corollaries
{bpref "cor:B1"}[B1] and {bpref "cor:B2"}[B2] apply. If $`\mathbb F=\mathbb C`, the operator
$`\lambda(I+wT)` has no non-trivial closed invariant convex set for all $`\lambda\in\mathbb
C\setminus\mathbb R` with $`|\lambda|\ge1` and all $`w\ne0`. If $`\mathbb F=\mathbb R`, the same
holds for $`-\rho(I+wT)` with $`\rho\ge1` and $`w\in\mathbb R\setminus\{0\}`, and for
$`\lambda(I+wT_{\mathbb C})` with $`\lambda\in\mathbb C\setminus\mathbb R`, $`|\lambda|\ge1` and
$`w\in\mathbb C\setminus\{0\}`; moreover, as in Theorem C(b), for real $`w\ne0` the
operator $`\lambda(I+wT_{\mathbb C})` has no non-trivial closed invariant convex set if and only if
$`\lambda\notin\mathbb R` and $`|\lambda|\ge1`.
