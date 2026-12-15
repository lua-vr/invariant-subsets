import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.RealScalars
import Convex.TwoHalfSpaces

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Weakly closed invariant sets and real scalars" =>
%%%
tag := "sec:beyond"
htmlSplit := .never
%%%

# Weakly closed invariant sets

Let $`Q` be a quasinilpotent operator with trivial lattice. Then $`Q` itself is as far from the
fourth property of Section {ref "sec:intro"}[1] as possible: $`Q^nx\to0` for every $`x`, so the
closure of the orbit of $`x\ne0` is the compact countable set $`\{0\}\cup\{Q^nx:n\ge0\}`, although
its closed linear span is the whole space. The operators of Corollary {bpref "cor:B1"}[B1] and
Theorem C lie between the second and the fourth property. To compare them with the
third one, let $`H\ne\{0\}` be a complex Hilbert space and $`S\in\mathcal B(H)`, and recall from
Lemma {bpref "lem:convex-basic"}[2.1] that $`S\in\mathcal C_{\mathrm{triv}}(H)` if and only if every
non-zero orbit of $`S` meets every _open real half-space_ $`\{u\in H:\operatorname{Re}\langle
u,y\rangle>c\}`, where $`y\ne0` and $`c\in\mathbb R`. For $`m\ge1` we say that $`S` has _property
$`(R_m)`_ if every non-zero orbit of $`S` meets every non-empty intersection of $`m` open real
half-spaces.

{blueprint_decl ConvexISP.lemma_R (displayLabel := "6.1")}

_Proof._ (a) is Lemma {bpref "lem:convex-basic"}[2.1](iii). (b) Every finite intersection of open
half-spaces is weakly open. Conversely, every non-empty weakly open set contains a set
$`\{u:|\operatorname{Re}\langle u-u_0,y_j\rangle|<\varepsilon,\ |\operatorname{Im}\langle
u-u_0,y_j\rangle|<\varepsilon, \ j\le m\}`, where we may assume that $`y_j\ne0` for all $`j`, since
the conditions with $`y_j=0` are void (if no condition remains, the set is $`H`). This set is an
intersection of $`4m` open half-spaces, because $`\operatorname{Im}\langle
u,y\rangle=\operatorname{Re}\langle u,iy\rangle`. (On a real Hilbert space one obtains $`2m`
half-spaces.) So $`(R_m)` for all $`m` means that every non-zero orbit is weakly dense. Since $`S`
is weakly continuous, the weak closure of an orbit is a weakly closed invariant set, and the last
equivalence follows as in Lemma {bpref "lem:convex-basic"}[2.1]. □

For operators which come from a real structure there is a simple obstruction to the third property.

{blueprint_decl ConvexISP.real_forms (displayLabel := "6.2")}

_Proof._ Invariance is clear: $`cB(c'u)=(cc')Bu` with $`Bu\in H_{\mathbb R}`. Write $`v=p+iq` with
$`p,q\in H_{\mathbb R}`. Then $`v\in E` if and only if $`p` and $`q` are linearly dependent over
$`\mathbb R`, that is, if and only if
$$`\langle q,b\rangle\langle p,b'\rangle-\langle p,b\rangle\langle q,b'\rangle=0\qquad\text{for all
}b,b'\in H_{\mathbb R} .`
For $`b\in H_{\mathbb R}` we have $`\langle p,b\rangle=\operatorname{Re}\langle v,b\rangle` and
$`\langle q,b\rangle=\operatorname{Im}\langle v,b\rangle`, which are weakly continuous functions of
$`v`. So $`E` is weakly closed. It contains $`H_{\mathbb R}\ne\{0\}`, and it is not $`H`: since
$`\dim H_{\mathbb R}\ge2`, there are orthonormal vectors $`a,b\in H_{\mathbb R}`, and $`a+ib\notin
E`.

For $`v=p+iq` put
$$`X(v)=\langle p,a\rangle,\quad Y(v)=\langle q,b\rangle,\quad U(v)=\langle p,b\rangle,\quad
V(v)=\langle q,a\rangle, \quad Z=\tfrac12(U+V).`
These are real-linear functionals of the form $`v\mapsto\operatorname{Re}\langle v,y\rangle`, since
$`\langle p,a\rangle=\operatorname{Re}\langle v,a\rangle`, $`\langle
q,b\rangle=\operatorname{Im}\langle v,b\rangle=\operatorname{Re}\langle v,ib\rangle`, and so on; the
same holds for $`X-Z`, $`Y-Z` and $`Z`, which do not vanish identically. If $`v\in E`, then $`p` and
$`q` are linearly dependent, so $`XY-UV=0`, and hence $`XY=UV\le Z^2`. (This holds for arbitrary
$`a,b\in H_{\mathbb R}`; orthonormality is used only to exhibit a point of the intersection below.)
The three open real half-spaces
$$`X-Z>0,\qquad Y-Z>0,\qquad Z>0`
have a non-empty intersection: it contains $`v=2a+b+i(a+2b)`, for which $`X=Y=2` and $`U=V=Z=1`. On
this intersection $`X>Z>0` and $`Y>Z>0`, so $`XY>Z^2`, and $`v\notin E`. Any $`x\in E\setminus\{0\}`
has its orbit in $`E`, and this orbit misses the intersection. □

Three is the least number of half-spaces with this property.

{blueprint_decl ConvexISP.realCone_meets_two (displayLabel := "6.3")}

_Proof._ Let $`L\colon H\to\mathbb R^2` be the real-linear map $`L(v)=(\operatorname{Re}\langle
v,y_1\rangle,\operatorname{Re}\langle v,y_2\rangle)`. Then $`W_1\cap W_2=L^{-1}(G)` with
$`G=\{(s,t):s>c_1,\ t>c_2\}`, so it suffices to show that $`L(E)=L(H)`. Since $`H=H_{\mathbb
R}+iH_{\mathbb R}`, we have $`L(H)=L(H_{\mathbb R})+L(iH_{\mathbb R})`. If $`L(H_{\mathbb R})=L(H)`
or $`L(iH_{\mathbb R})=L(H)`, we are done, because $`H_{\mathbb R}` and $`iH_{\mathbb R}` are
contained in $`E`. Otherwise $`L(H_{\mathbb R})` and $`L(iH_{\mathbb R})` are proper subspaces of
$`L(H)` whose sum is $`L(H)`; hence $`L(H)=\mathbb R^2`, and $`L(H_{\mathbb R})` and $`L(iH_{\mathbb
R})` are two distinct lines. The kernels of the real-linear maps $`u\mapsto L(u)` and $`u\mapsto
L(iu)` on $`H_{\mathbb R}` are proper subspaces, and a real vector space is not the union of two
proper subspaces. So there is $`u\in H_{\mathbb R}` with $`L(u)\ne0` and $`L(iu)\ne0`. These vectors
lie on the two distinct lines, so they are linearly independent, and $`L(\mathbb C u)=\mathbb R^2`.
Since $`\mathbb C u\subset E`, we obtain $`L(E)=L(H)`. □

Thus the set $`E` gives no obstruction to $`(R_2)`. For particular operators there are other
obstructions.

{blueprint_decl ConvexISP.R2_obstructions (displayLabel := "6.4")}

_Proof._ (a) Let $`x,a\in H_{\mathbb R}` be non-zero. Then $`\langle(\lambda
B)^nx,a\rangle=\lambda^n\langle B^nx,a\rangle` lies on the line $`\lambda^n\mathbb R`, and there are
only finitely many such lines. Choose an open sector $`\Sigma=\{re^{i\phi}:r>0,\
\phi_1<\phi<\phi_2\}` with $`0<\phi_2-\phi_1<\pi` which does not meet them. It is the intersection
of two open half-planes bounded by lines through $`0`, so $`W=\{v\in H:\langle
v,a\rangle\in\Sigma\}` is the intersection of two open real half-spaces; note that
$`\operatorname{Re}(\overline\eta\langle v,a\rangle)=\operatorname{Re}\langle v,\eta a\rangle` for
$`\eta\in\mathbb C`. The set $`W` is non-empty, because $`v\mapsto\langle v,a\rangle` maps $`H` onto
$`\mathbb C`, and the orbit of $`x` does not meet $`W`.

(b) Put $`u_n=S^nx`. Then $`\lVert u_n\rVert\ge\lVert x\rVert/\lVert S^{-n}\rVert`, and $`\lVert
S^{-n}\rVert` tends to $`0` geometrically, by the spectral radius formula; so $`a_n=\lVert
u_n\rVert^{-1/2}` satisfies $`\sum_na_n<\infty`. Let $`(\xi_n)_{n\ge0}` be independent random
variables, uniformly distributed in $`[-1,1]`, and put
$$`y=\sum_{n\ge0}a_n\xi_n\frac{u_n}{\lVert u_n\rVert} ;`
the series converges absolutely. Fix $`n`, and condition on the variables $`\xi_k` with $`k\ne n`.
Then $`\operatorname{Re}\langle u_n,y\rangle=\beta+\xi_n/a_n`, where $`\beta` is fixed, because
$`a_n\lVert u_n\rVert=\lVert u_n\rVert^{1/2}=1/a_n`. So the conditional probability of
$`|\operatorname{Re}\langle u_n,y\rangle|<\delta` is at most $`\delta a_n`, and so is the
probability itself. Choose $`\delta>0` with $`\delta\sum_na_n<1`. With positive probability,
$`|\operatorname{Re}\langle u_n,y\rangle|\ge\delta` for all $`n`; fix such a $`y`. The orbit of $`x`
misses the open strip $`\{v:|\operatorname{Re}\langle v,y\rangle|<\delta\}`, which is a non-empty
intersection of two open real half-spaces. □

Part (b) is a quantitative form, for a single strip, of the lemma of Dilworth and Troitsky
{citep DT03}[Lemma 1]: a sequence whose norms grow geometrically does not have $`0` in its weak
closure.

For real towers and real $`w`, the operators $`\lambda(I+wT)` of Theorem C(a), with
$`\lambda\notin\mathbb R` and $`|\lambda|\ge1`, therefore satisfy $`(R_1)` but not $`(R_3)`; they
have a non-trivial weakly closed invariant set. By Proposition {bpref "prop:R2-obstr"}[6.4], they do
not have $`(R_2)` when $`|\lambda|>1`, or when $`\lambda` is a root of unity. We do not know whether
they have $`(R_2)` when $`|\lambda|=1` and $`\lambda` is not a root of unity; Proposition
{bpref "prop:R2"}[6.3] shows that the set $`E` does not decide this question.

# Real scalars and positivity
%%%
tag := "sec:real-scalars"
%%%

For $`\lambda=1` the operators $`I+wT` are not covered by Corollary {bpref "cor:B1"}[B1]. By Remark 4.3,
a bound $`\operatorname{Re}\langle(I+T)^nx,y\rangle\le C` only gives $`\operatorname{Re} F_{x,y}\le
C` on $`[0,\infty)`. One-sided bounds do not control Taylor coefficients: for $`A>0` the polynomial
$`p(t)=C-(1-At)^2` satisfies $`p\le C` on $`[0,\infty)` and $`p(0)=C-1`, while $`p'(0)=2A` is as
large as we please. Markov's inequality needs a two-sided bound. There are also genuine
obstructions. If $`T` leaves invariant a closed convex cone other than $`\{0\}` and $`H` (for
instance, the cone of vectors with non-negative coordinates, if $`T` has a matrix with non-negative
entries with respect to some orthonormal basis), then that cone is a non-trivial closed invariant
convex set for $`I+T`. If $`T` is the complexification of a real operator, then $`\lambda(I+wT)`
leaves $`H_{\mathbb R}` invariant for all real $`\lambda` and $`w` (Theorem C(b)).

More generally, Remark {bpref "rem:realification"}[2.3] shows that for an operator $`T` on a complex
space $`X` and real numbers $`\lambda` and $`w`, the operator $`\lambda(I+wT)` has no non-trivial
closed invariant convex set if and only if its realification $`\lambda(I+wT_{\mathrm r})` has none;
in particular $`T_{\mathrm r}` must have trivial lattice. The following complement to Theorem
C(b) shows that this condition suffices for $`\lambda\le-1` if, in addition,
$`T\in\mathcal{SA}(X)`.

{blueprint_decl ConvexISP.prop_negative (displayLabel := "6.5")}

_Proof._ Every closed complex subspace is a closed real subspace, so
$`\operatorname{Lat}(T)\subset\operatorname{Lat}(T_{\mathrm r})` is trivial, and $`T` is
quasinilpotent by Lemma {bpref "lem:SA-qn"}[4.5](b). Let $`N_j` be nilpotent operators as in
Definition {bpref "def:SA"}[4.4] for $`T`. The operators $`(N_j)_{\mathrm r}` are nilpotent, and
they have the same norms and the same distances to $`T_{\mathrm r}`; so $`T_{\mathrm
r}\in\mathcal{SA}(H_{\mathrm r})`. Let $`w\in\mathbb R\setminus\{0\}`. If $`\lambda\notin\mathbb R`
and $`|\lambda|\ge1`, Corollary {bpref "cor:B1"}[B1] applies. If $`\lambda=-\rho` with $`\rho\ge1`,
Corollary {bpref "cor:B2"}[B2], applied to $`T_{\mathrm r}` on the real Banach space $`H_{\mathrm
r}`, shows that $`-\rho(I+wT_{\mathrm r})` has no non-trivial closed invariant convex set; this
operator is the realification of $`-\rho(I+wT)`, and Remark {bpref "rem:realification"}[2.3] gives
the assertion. If $`|\lambda|<1`, Lemma {bpref "lem:necessary"}[2.2](b) applies. □

_Existence._ Operators as in Proposition {bpref "prop:negative"}[6.5] exist. In
{citep Bad26b}[Theorem B] a tower is constructed which starts from the zero block on $`\mathbb C`.
Every block is obtained from the previous one by the phase version of the real companion step
{citep Bad26b}[Proposition 3.2(e)], with the phase $`\lambda_0=e^{i\pi/4}`, so that
$$`t_{n+1}^{\,d_n}=\lambda_0\varepsilon_{n+1}Y_{n+1},\qquad \lVert Y_{n+1}\rVert\le1,\qquad \lVert
Y_{n+1}-Z_{n+1}\rVert\le2\tau_{n+1} \qquad(n\ge0) \tag{6.1}`
for numbers $`\varepsilon_{n+1}>0` and operators $`Y_{n+1}` on $`K_{n+1}`, where
$`Z_{n+1}=(t_n\otimes I_{D_{n+1}})(E_+-E_-)`. In this construction $`\tau_{n+1}` may be chosen below
any positive bound which depends only on the tower up to level $`n` {citep Bad26b}[Proposition 3.3].
If we impose in addition the bounds $`\tau_{n+1}\le\exp(-2n\,d_n^{\,2})` for $`n\ge1`, the tower
satisfies (T6), and $`T\in\mathcal{SA}(H)` by Proposition {bpref "prop:tower-SA"}[5.5].

The proof of {citep Bad26b}[Theorem B] shows that the limit operator $`T` of such a tower satisfies
$`\operatorname{Lat}(T_{\mathrm r})=\{\{0\},H\}`. It uses only the axioms (T1)–(T4), the estimate
(5.1) and the relations (6.1), through the following estimates (see {citep Bad26b}[(2.5), (4.2) and
(4.3)]). Let
$$`p_n(z)=\varepsilon_{n+1}^{-2}z^{2d_n} .`
By (6.1), $`A_n=p_n(t_{n+1})=\lambda_0^2Y_{n+1}^2=iY_{n+1}^2`. This operator has norm at most one
and belongs to $`\mathcal I(t_{n+1})`, as $`2d_n\ge2`; since $`2d_n<d_{n+1}`, its canonical
polynomial is $`p_n`, and therefore $`2d_n\varepsilon_{n+1}^{-2}\le L(t_{n+1})`. As $`T` and
$`\widehat t_{n+1}` are contractions, $`\lVert T^j-\widehat t_{n+1}^{\,j}\rVert\le j\lVert
T-\widehat t_{n+1}\rVert\le 2j\tau_{n+2}`, and (T4) gives
$$`\lVert p_n(T)-\widehat{A_n}\rVert \le2L(t_{n+1})\tau_{n+2}\le\Gamma_{n+2} .`
This is why the large factor $`\varepsilon_{n+1}^{-2}` is harmless: it is absorbed in $`L(t_{n+1})`,
which is known before $`\tau_{n+2}` is chosen. Now let $`u\in K_n`, regarded as a vector of
$`K_{n+1}`. Then $`\widehat{A_n}u=iY_{n+1}^2u` and $`Z_{n+1}^2u=t_n^2u=\widehat t_n^{\,2}u`, because
$`Z_{n+1}^2=(t_n^2\otimes I_{D_{n+1}})(E_++E_-)`. Moreover $`\lVert
Y_{n+1}^2-Z_{n+1}^2\rVert\le4\tau_{n+1}` and $`\lVert\widehat t_n^{\,2}-T^2\rVert\le2\lVert\widehat
t_n-T\rVert\le4\tau_{n+1}`. Hence
$$`\lVert(p_n(T)-iT^2)u\rVert\le(\Gamma_{n+2}+8\tau_{n+1})\lVert u\rVert \qquad(u\in K_n).`
As the operators $`p_n(T)` are uniformly bounded and $`\bigcup_nK_n` is dense in $`H`, it follows
that $`p_n(T)\to iT^2` in the strong operator topology. The polynomials $`p_n` have real
coefficients. So, if $`M` is a closed real-linear subspace of $`H` which is invariant under $`T`,
then $`iT^2M\subset M`. If $`M\ne\{0\}` and $`x\in M\setminus\{0\}`, then $`T^2x\ne0`, because $`T`
is injective, and $`T^2x=-i(iT^2x)` belongs to $`M\cap iM`. The set $`M\cap iM` is a closed complex
subspace which is invariant under $`T`; hence it is $`H`, and $`M=H`.

For such an operator $`T` and real $`w\ne0`, the values $`\lambda\in[1,\infty)` remain undecided by
our arguments.

# AI use
%%%
number := false
%%%

Large language models were used to help understand the counterexample to the invariant subspace
problem {citep Cla26}[] and to explore and refine modifications of that construction, including some
of those presented here. Several of the ideas developed in this paper, including the use of
Pringsheim's theorem, Poisson averages and Markov’s inequality for polynomials, are due to the
authors. The authors take full responsibility for all statements, proofs, and conclusions in the
paper.

# Acknowledgements
%%%
number := false
%%%

The work of the first author was supported by the CDP C2EMPI and its institutional partners through
the project R-CDP-24-004-C2EMPI and by the EU COST network OC-2025-1-28418.
