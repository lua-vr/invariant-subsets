import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremC

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

-- TODO: once `Convex/TheoremC.lean` builds past its `#exit`, replace the prose statement of
-- Theorem C by `{blueprint_decl ConvexISP.Tower.theoremC (displayLabel := "C")}` and link to it
-- with `{bpref "thm:C"}[C]`, here and in the other chapters.
#doc (Manual) "Introduction and main results" =>
%%%
tag := "sec:intro"
htmlSplit := .never
%%%

# Four kinds of invariant sets

Let $`H` be a separable infinite-dimensional Hilbert space, real or complex, and let $`S` be a
bounded linear operator on $`H`. A set $`F\subset H` is _invariant_ under $`S` if $`S(F)\subset F`,
and a non-void closed invariant set is _non-trivial_ if it is different from $`\{0\}` and $`H`. We
consider four kinds of closed invariant sets: closed subspaces, closed convex sets, weakly closed
sets and closed sets. Since closed convex sets are weakly closed,
$$`\text{closed subspaces}\ \subset\ \text{closed convex sets}\ \subset\ \text{weakly closed sets}\
\subset\ \text{closed sets}.`
For $`x\in H`, the smallest invariant set of each kind which contains $`x` is, respectively, the
closed linear span, the closed convex hull, the weak closure and the norm closure of the _orbit_
$$`\mathcal O_S(x)=\{S^nx:n\ge0\}.`
Hence $`S` has no non-trivial closed invariant set of the respective kind if and only if every
non-zero vector is _cyclic_, _convex-cyclic_ {citep Rez13 BBF16 FM17}[] (the convex hull of its
orbit is dense), _weakly hypercyclic_ {citep CS04}[] (its orbit is weakly dense), or _hypercyclic_
(its orbit is dense). Convexity always refers to real convex combinations, also on complex spaces.

The invariant subspace problem asks whether every operator on a separable infinite-dimensional
complex Hilbert space has a non-trivial closed invariant subspace, and the invariant subset problem
asks the same question for closed invariant subsets. A counterexample is an operator with the first,
respectively the last, of the properties above. On the space $`\ell^1`, Read {citep Rea88}[]
constructed an operator for which every non-zero vector is hypercyclic. This gives a counterexample
to the invariant subset problem, and hence to the three other problems, on a Banach space.

On Hilbert space, an example by Claude (Anthropic) of an operator on a separable complex Hilbert
space for which every non-zero vector is cyclic has recently been given in {citep Cla26}[]. See also
{citep Bad26a}[] for an exposition of the construction and the fact that the operator can be taken
quasinilpotent, and {citep Bad26b}[], where the construction is carried out on real Hilbert spaces.
A solution of the invariant subset problem has been obtained independently by the first and fourth
authors in conversations with several LLMs; a Lean formalisation of the counterexample from Claude
(Anthropic) is now available {citep Rei26}[]. A human-digested and human-written proof of the
construction by the present four authors will be released soon.

In this paper we study the intermediate problem: operators without non-trivial closed invariant
convex sets, the second kind of sets in the list above. We believe that the methods developed in
this paper merit publication independently of the construction of a Hilbert space operator with no
non-trivial closed invariant subset. Our operators have the form
$$`\lambda(I+wQ)\qquad(\lambda,w\ \text{scalars}),`
where $`Q` is a quasinilpotent operator without non-trivial closed invariant subspaces. Away from
the unit circle the convex problem reduces to the subspace problem (Theorem {bpref "thm:A"}[A]); in
particular, the invariant subspace problem can be stated in terms of convex sets (Corollary
{bpref "cor:affine"}[3.10]). The argument, based on Pringsheim's theorem, fails on the unit circle.
There we combine Poisson averages of orbits with Markov's inequality (Theorem {bpref "thm:B"}[B]),
and we apply the result to the quasinilpotent operators of the coupled-block construction (Theorem
C).

_The role of the unit circle._ If the spectral radius of $`S` is less than one, then every non-zero
orbit of $`S` is bounded, and its closed convex hull is a non-trivial closed invariant convex set.
Every component of the spectrum of a hypercyclic operator meets the unit circle (Kitai
{citep Kit82}[]), and the same holds for weakly hypercyclic operators (Dilworth and Troitsky
{citep DT03}[Theorem 3]). Since the spectrum of $`\lambda(I+wQ)` is $`\{\lambda\}`, the convex
property requires $`|\lambda|\ge1`, and the two stronger properties require $`|\lambda|=1`. The
cases $`|\lambda|>1` and $`|\lambda|=1` require different methods. We also note that Müller
{citep Mul05}[] studied the existence of non-trivial closed invariant cones for linear operators.

# Notation

Operators are bounded and linear, $`I` denotes the identity operator, and, unless the contrary is
stated, subspaces are closed linear subspaces. We write $`\mathcal B(X)` for the algebra of
operators on a Banach space $`X`, $`X^*` for its dual, and $`\langle u,x^*\rangle=x^*(u)` for $`u\in
X` and $`x^*\in X^*`; on a Hilbert space this is the inner product, which is linear in the first
variable. For $`S\in\mathcal B(X)` the adjoint operator $`S^*\in\mathcal B(X^*)` is defined by
$`\langle u,S^*x^*\rangle=\langle Su,x^*\rangle`. On a Hilbert space $`H` the same symbol denotes
the Hilbert space adjoint, defined by $`\langle u,S^*v\rangle=\langle Su,v\rangle` for $`u,v\in H`;
it corresponds to the Banach space adjoint under the conjugate-linear Riesz identification of $`H^*`
with $`H`. On a complex space every continuous real-linear functional $`f` has the form
$`\operatorname{Re} x^*` for a unique $`x^*\in X^*`, namely $`x^*(u)=f(u)-if(iu)`. The lattice of
invariant subspaces of $`S\in\mathcal B(X)` is $`\operatorname{Lat}(S)`. We write
$$`\mathcal L_{\mathrm{triv}}(X)=\{S\in\mathcal B(X):\operatorname{Lat}(S)=\{\{0\},X\}\},`
and $`\mathcal C_{\mathrm{triv}}(X)` for the set of the operators on $`X` which have no non-trivial
closed invariant convex set. The spectrum of $`S` is $`\sigma(S)`, and $`r(S)` is its spectral
radius; for an operator on a real space both refer to the complexification. An operator $`S` is
_quasinilpotent_ if $`r(S)=0`, that is, if $`\lVert S^n\rVert^{1/n}\to0`. We write $`\mathbb
D=\{z\in\mathbb C:|z|<1\}`, and $`\overline{\mathbb D}` for its closure. For $`E\subset\mathbb C` we
put $`\widetilde E=\{\overline z:z\in E\}`, and, if $`0\notin E`, $`E^{-1}=\{1/z:z\in E\}`.

_Complexification and restriction of scalars._ For a real Banach space $`Y` we let $`Y_{\mathbb
C}=Y\oplus iY`, with the norm $`\lVert x+iy\rVert=\sup_\theta\lVert x\cos\theta+y\sin\theta\rVert`,
and for $`T\in\mathcal B(Y)` we put $`T_{\mathbb C}(x+iy)=Tx+iTy`; then $`\lVert T_{\mathbb
C}\rVert=\lVert T\rVert`. If $`Y` is a Hilbert space, $`Y_{\mathbb C}` carries the Hilbert space
norm $`\lVert x+iy\rVert^2=\lVert x\rVert^2+\lVert y\rVert^2`, which is equivalent. Conversely, if
$`H` is a complex Hilbert space of the form $`H=H_{\mathbb R}\oplus iH_{\mathbb R}` for a real
Hilbert space $`H_{\mathbb R}`, and $`T` maps $`H_{\mathbb R}` into itself, we write $`T_{\mathbb
R}` for the restriction of $`T` to $`H_{\mathbb R}`; then $`T=(T_{\mathbb R})_{\mathbb C}`. For a
complex space $`X` we write $`X_{\mathrm r}` for $`X` regarded as a real space, and $`S_{\mathrm r}`
for an operator $`S` on $`X` regarded as an operator on $`X_{\mathrm r}`. We write $`\mathcal
Q_{\mathrm{triv}}(Y)` for the set of quasinilpotent operators $`T` on a real or complex Hilbert
space $`Y` such that $`\operatorname{Lat}(T_{\mathbb C})` is trivial, where $`T_{\mathbb C}=T` if
$`Y` is complex.

# Convex sets away from the unit circle

Our first result concerns an arbitrary operator on a Banach space.

{blueprint_decl ConvexISP.theoremA (displayLabel := "A")}

We now discuss the hypotheses of the theorem and the significance of the result.

_The hypothesis_ (A$`_{\mathbb C}`). This is the condition used in the proof. It implies
$`\sigma(A)\cap\overline{\mathbb D}=\emptyset`, since $`\sigma(A)^{-1}\subset K\subset\mathbb D`; so
this assumption is needed only in the real case. The generating function of an orbit is holomorphic
off $`\sigma(A)^{-1}`, and its reflection in the real axis is holomorphic off
$`\widetilde{\sigma(A)^{-1}}`; condition (A$`_{\mathbb C}`) allows us to combine the two functions
on the connected set $`\mathbb C\setminus(K\cup\widetilde K)` (Section {ref "sec:pringsheim"}[3]).
Two special cases are easy to check.

(i) _Half-planes._ If $`\sigma(A)\cap\overline{\mathbb D}=\emptyset` and $`\sigma(A)` lies in one of
the two open half-planes bounded by the real axis, then (A$`_{\mathbb C}`) holds, with $`K` the
closed convex hull of $`\sigma(A)^{-1}` (Lemma {bpref "lem:half-plane"}[3.2]).

(ii) _Finite spectrum._ Let $`\sigma(A)=\{\lambda_1,\dots,\lambda_n\}`. Since
$`\overline{1/\lambda}=1/\overline\lambda`, the set $`K=\sigma(A)^{-1}` satisfies
$$`K\cap\widetilde K=\emptyset\iff \lambda_j\ne\overline{\lambda_k}\quad\text{for all }j,k ;`
for $`j=k` this excludes real spectral values. The complement of the finite set $`K\cup\widetilde K`
is connected, and $`K\subset\mathbb D` if and only if $`|\lambda_j|>1` for all $`j`. Conversely, if
(A$`_{\mathbb C}`) holds for some $`K`, then $`\sigma(A)^{-1}\subset K` and
$`\widetilde{\sigma(A)^{-1}}\subset\widetilde K` are disjoint. Thus, for a finite spectrum,
(A$`_{\mathbb C}`) holds if and only if $`|\lambda_j|>1` and $`\lambda_j\ne\overline{\lambda_k}` for
all $`j,k`.

For instance, $`\sigma(A)=\{2i,-3i\}` is allowed by (ii), but not by (i). The example
$`A=\mathrm{diag}(2i,-2i)` on $`\mathbb C^2`, which leaves invariant the real subspace
$`\{(a,\overline a):a\in\mathbb C\}`, shows that the condition $`K\cap\widetilde K=\emptyset` cannot
be dropped. The connectedness of $`\mathbb C\setminus(K\cup\widetilde K)` cannot be dropped either,
even when $`\sigma(A)\cap\widetilde{\sigma(A)}=\emptyset` (Remark {bpref "rem:annulus"}[3.7]).

_Finite dimensions._ In finite dimensions the hypotheses of Theorem {bpref "thm:A"}[A] are also
necessary. A real square matrix leaves invariant a non-empty convex set which is not a linear
subspace if and only if it has an eigenvalue $`\mu` with $`\mu\ge0` or $`|\mu|\le1` (Elsner
{citep Els82}[Theorem 1]). Elsner's theorem concerns convex sets which need not be closed; since in
finite dimensions the closure of a convex set which is not a linear subspace is not a linear
subspace either {citep Els82}[], it also describes the closed invariant convex sets. A complex
$`n\times n` matrix has all its non-empty closed invariant convex sets equal to subspaces if and
only if its eigenvalues $`\lambda_1,\dots,\lambda_n` lie outside $`\overline{\mathbb D}\cup\mathbb
R` and satisfy $`\lambda_j\ne\overline{\lambda_k}` for all $`j,k` (Feldman and McGuire
{citep FM17}[Theorem 1.3]); by (ii), this is condition (A$`_{\mathbb C}`). Theorem
{bpref "thm:A"}[A] thus extends the sufficiency parts of these results to operators on Banach
spaces. For multiplication operators on real function spaces, Feldman and McGuire {citep FM15}[]
obtained such results by approximation by convex polynomials; Theorem {bpref "thm:A"}[A] also yields
an operator-norm version of its own conclusion (Corollary {bpref "cor:norm"}[3.8]).

_Special cases._ Two special cases deserve to be stated separately (Corollaries
{bpref "cor:translate"}[3.9] and {bpref "cor:affine"}[3.10]). First, let $`Q` be a quasinilpotent
operator with $`\operatorname{Lat}(Q)=\{\{0\},X\}` on a complex Banach space $`X`, and let
$`\lambda` be non-real with $`|\lambda|>1`. Then $`\lambda I+Q` has no non-trivial closed invariant
convex set, although $`\lVert(\lambda I+Q)^nx\rVert\to\infty` for every $`x\ne0`. On a real space
the same holds for real $`\lambda<-1`. Secondly, let $`B` be an operator on a complex Banach space,
and let $`c>r(B)+1`. Then the non-empty closed invariant convex sets of $`B+icI` are exactly the
closed invariant subspaces of $`B`. Thus the invariant subspace problem for $`B` is equivalent to
the question whether the translate $`B+icI` has a closed invariant convex set other than
$`\emptyset`, $`\{0\}` and the whole space.

_About the proof._ Theorem {bpref "thm:A"}[A] rests on a statement about continuous real-linear
functionals which are bounded above on an orbit (Theorem {bpref "thm:half-bounded"}[3.1]). Its proof
uses Pringsheim's theorem on power series with non-negative coefficients, also known as the
Vivanti–Pringsheim theorem. This theorem is a basic tool in the spectral theory of positive
operators and positive $`C_0`-semigroups; here it is applied to the generating functions of orbits.
Part of Theorem {bpref "thm:half-bounded"}[3.1] does not need the hypothesis
$`\sigma(A)\cap\overline{\mathbb D}=\emptyset`: it shows that the closed convex _cone_ generated by
an orbit is its closed linear span. This leads to a result on closed invariant sets $`F` with
$`F+F\subset F`: if $`Q` is quasinilpotent with trivial lattice, then $`\lambda I+Q` has no
non-trivial closed invariant set of this kind for every non-real $`\lambda`, also inside the unit
disc (Theorem {bpref "thm:additive"}[3.11]).

# The unit circle

When $`|\lambda|=1` the method fails: the point $`1/\lambda`, the only possible singularity of the
generating function $`z\mapsto\sum_n\langle(\lambda(I+Q))^nx,x^*\rangle z^n`, lies on the circle of
convergence, and Pringsheim's theorem gives no information there. We replace it by an analytic
statement about operators which are approximable by nilpotent operators at a sufficiently fast rate.
An operator $`T` on a Banach space $`X` is _super-fast approximable by nilpotents_,
$`T\in\mathcal{SA}(X)`, if there are nilpotent operators $`N_j` with $`N_j^{d_j}=0` and numbers
$`\ell_j>0` such that
$$`\ell_je^{M\ell_j}\lVert T-N_j\rVert\le1\quad(j\ge1)\qquad\text{and}\qquad
\ell_j/d_j^{\,2}\to\infty,`
where $`M\ge\sup_j\max\{\lVert T\rVert,\lVert N_j\rVert\}` (Definition {bpref "def:SA"}[4.4]). A
simpler condition, which involves only the powers of $`T`, is
$$`\liminf_{d\to\infty}d^{\,2}\lVert T^d\rVert^{1/d}=0 . \tag{$\ast$}`
Every $`T\in\mathcal{SA}(X)` satisfies ($`\ast`), but not conversely (Lemma
{bpref "lem:star"}[4.6]).

{blueprint_decl ConvexISP.thmB (displayLabel := "B")}

The two consequences for convex sets concern complex and real scalars.

{blueprint_decl ConvexISP.corollaryB1 (displayLabel := "B1")}

{blueprint_decl ConvexISP.corB2 (displayLabel := "B2")}

For $`|\lambda|>1` in Corollary {bpref "cor:B1"}[B1] and $`\rho>1` in Corollary
{bpref "cor:B2"}[B2], the conclusions hold for every quasinilpotent operator with trivial lattice,
by Theorem {bpref "thm:A"}[A]. Theorem {bpref "thm:B"}[B] is needed only on the unit circle, that
is, for $`\lambda=e^{i\theta}` with $`\theta\in\mathbb R\setminus\pi\mathbb Z` and for $`\rho=1`.
Positive real scalars are not covered by our methods (Remark 4.2 and Section
{ref "sec:real-scalars"}[6.b]).

On the unit circle the argument gives more: it determines the closed convex hulls of the orbits,
without any assumption on the lattice of $`T`. If $`T\in\mathcal{SA}(X)` or $`T` satisfies
($`\ast`), $`w\ne0`, and $`\lambda\in\mathbb C\setminus\mathbb R` with $`|\lambda|=1` (or
$`\lambda=-1` if $`\mathbb F=\mathbb R`), then $`S=\lambda(I+wT)` satisfies
$$`\overline{\operatorname{conv}}\,\{S^nx:n\ge0\} =D_\lambda
x+\overline{\operatorname{span}}\,\{T^kx:k\ge1\} \qquad(x\in X),`
where $`D_\lambda` is the closed convex hull of $`\{\lambda^n:n\ge0\}` (Theorem
{bpref "thm:hull"}[4.10]). With a trivial lattice the second summand is $`X` for $`x\ne0`, and
Corollaries {bpref "cor:B1"}[B1] and {bpref "cor:B2"}[B2] follow again on the unit circle.

Operators as in Theorem {bpref "thm:B"}[B] come from the coupled-block construction used in the
recent counter-example to the invariant subspace problem. A _tower_ consists of three kinds of data:
finite-dimensional complex Hilbert spaces $`K_n`, $`n\ge0`, with $`\dim K_0\ge1`, where for $`n\ge1`
the space $`K_n` is the orthogonal sum of $`D_n\ge3` copies of $`K_{n-1}`; cyclic nilpotent
operators $`t_n` on $`K_n` of norm at most one; and positive numbers $`\tau_n,\mu_n,\Gamma_n`. These
satisfy the conditions (T1)–(T4) recalled in Definition {bpref "def:tower"}[5.1]. The numbers
$`\tau_n` bound the perturbations made at the successive levels. With a tower come a Hilbert space
$`H`, the _limit space_, and an operator $`T` on $`H`, the _limit operator_, which has no
non-trivial closed invariant subspace (Theorem {bpref "thm:tower"}[5.2]). If the tower is real, in
the sense of Definition {bpref "def:tower"}[5.1], then $`H=H_{\mathbb R}\oplus iH_{\mathbb R}` for a
real Hilbert space $`H_{\mathbb R}`, and $`T` maps $`H_{\mathbb R}` into itself. Let $`d_n=\dim
K_n`. We use the following condition:

(T6) _Super-decay._ $`\tau_{n+1}\le\exp(-2n\,d_n^{\,2})` for every $`n\ge1`.

This is an upper bound for $`\tau_{n+1}` in terms of the levels up to $`n`. We show in Lemma
{bpref "lem:construction"}[5.4] that such a bound can be imposed in the inductive construction of a
tower. Hence towers with (T6) exist, real or not, and they can start from any block of norm less
than one.

*Theorem C (Towers with super-decay).* Let $`T` be the limit operator, on the limit space $`H`, of
a tower satisfying (T6).

(a) $`T\in\mathcal{SA}(H)` and $`\operatorname{Lat}(T)=\{\{0\},H\}`. Consequently, for every
$`\lambda\in\mathbb C\setminus\mathbb R` with $`|\lambda|\ge1` and every $`w\in\mathbb
C\setminus\{0\}`, neither $`\lambda(I+wT)` nor its adjoint has a non-trivial closed invariant convex
set.

(b) If the tower is real, then $`T_{\mathbb R}\in\mathcal{SA}(H_{\mathbb R})\cap\mathcal
Q_{\mathrm{triv}}(H_{\mathbb R})`, and $`-\rho(I+wT_{\mathbb R})` has no non-trivial closed
invariant convex set for $`\rho\ge1` and $`w\in\mathbb R\setminus\{0\}`. Moreover, for $`w\in\mathbb
R\setminus\{0\}` and $`\lambda\in\mathbb C`, the operator $`\lambda(I+wT)` has no non-trivial closed
invariant convex set if and only if $`\lambda\notin\mathbb R` and $`|\lambda|\ge1`.

The last assertion shows that, for real towers and real $`w`, the range of $`\lambda` in Corollary
{bpref "cor:B1"}[B1] cannot be enlarged. For non-real $`w`, or for other operators, real values of
$`\lambda` are not excluded. For instance, if $`T\in\mathcal{SA}(H)` and the realification
$`T_{\mathrm r}` has trivial lattice, then the values $`\lambda\le-1` are allowed for real $`w\ne0`
(Proposition {bpref "prop:negative"}[6.5]); such operators are obtained from towers with a non-real
phase. Operators with trivial lattice which satisfy ($`\ast`), on real or complex Hilbert spaces and
within any prescribed distance of an amplified nilpotent matrix, are also provided directly by
{citep Bad26b}[Theorem A] (Remark 5.6).

_The idea of the proof._ Suppose that $`S=\lambda(I+T)`, with $`\lambda=\rho e^{i\theta}`, has a
non-trivial closed invariant convex set. By the Hahn–Banach theorem there are non-zero vectors $`x`,
$`x^*` and a constant $`C` with $`\operatorname{Re}\langle S^nx,x^*\rangle\le C` for all $`n`. With
$`b_n=\langle(I+T)^nx,x^*\rangle` this gives $`\operatorname{Re}(e^{in\theta}b_n)\le C`, and we may
take $`C\ge0`. We average the non-negative numbers $`u_n=C-\operatorname{Re}(e^{in\theta}b_n)` with
the Poisson weights $`\pi_n(t)=e^{-t}t^n/n!`, with and without the phases $`e^{-in\theta}`. The
averages of the orbit produce the operators $`e^{tT}`. Since $`e^{zT}` grows subexponentially, all
the terms except $`F_{x,x^*}(t)` and the constant $`C` carry factors which decay exponentially in
$`t` when $`\theta\notin\pi\mathbb Z`, and
$$`\sum_n\pi_n(t)u_n=C+o(1),\qquad \sum_n\pi_n(t)e^{-in\theta}u_n=-\tfrac12F_{x,x^*}(t)+o(1)
\qquad(t\to\infty).`
As $`u_n\ge0`, the modulus of the second sum is at most the first. Hence $`F_{x,x^*}` is bounded on
$`[0,\infty)` (Lemma {bpref "lem:poisson"}[4.1]), contrary to Theorem {bpref "thm:B"}[B]. To prove
Theorem {bpref "thm:B"}[B], we compare $`F_{x,x^*}` on the interval $`[0,\ell_j]` with the
polynomial $`t\mapsto\langle e^{tN_j}x,x^*\rangle`, of degree less than $`d_j`. Markov's inequality
for polynomials then shows that the derivatives at $`0` of these polynomials tend to zero. In the
limit, $`\langle T^kx,x^*\rangle=0` for every $`k\ge1`, which contradicts the triviality of the
lattice of $`T` (Proposition {bpref "prop:markov"}[4.8]). Thus Poisson averages replace Pringsheim's
theorem on the circle of convergence. When $`|\lambda|>1`, Pringsheim's theorem forces the offending
matrix coefficients to vanish outright; when $`|\lambda|=1`, the averages only give boundedness of
$`F_{x,x^*}` on a half-line, and super-fast approximation converts this into vanishing. Under
($`\ast`) one compares $`F_{x,x^*}` instead with its Taylor polynomials of degree less than $`d` on
intervals of length much larger than $`d^2` (Proposition {bpref "prop:markov-star"}[4.9]). For
towers, the nilpotent operators $`N_j` are the amplifications of the blocks $`t_j`, and (T6) gives
the required rate.

# Organisation

Section {ref "sec:basic"}[2] collects elementary facts on invariant convex sets. Section
{ref "sec:pringsheim"}[3] proves Theorem {bpref "thm:A"}[A], its operator-norm version, and the
result on closed invariant sets which are stable under addition. Section {ref "sec:poisson"}[4]
contains the Poisson averaging and the Markov inequality argument; it proves Theorem
{bpref "thm:B"}[B] and its corollaries, and determines the closed convex hulls of the orbits on the
unit circle. Section {ref "sec:towers"}[5] recalls the axioms of towers and the construction of
towers, and proves Theorem C. Section {ref "sec:beyond"}[6] discusses weakly closed
invariant sets, in terms of intersections of two and three half-spaces, and real scalars.

The towers are those of the coupled-block construction of {citep Cla26}[], in the form given in
{citep Bad26a}[] for complex blocks and in {citep Bad26b}[] for real blocks. From these works we use
the tower theorem, the perturbation step which produces the blocks level by level, and the
construction of towers from the step. The axioms and the statements which we use are recalled in
Section {ref "sec:towers"}[5]. Otherwise only classical facts are used: the Hahn–Banach theorem,
Pringsheim's theorem on power series (proved in Lemma {bpref "lem:pringsheim"}[3.3]), and Markov's
inequality for polynomials.
