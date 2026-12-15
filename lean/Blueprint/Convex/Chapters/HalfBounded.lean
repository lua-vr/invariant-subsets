import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.Additive

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Functionals which are bounded above on an orbit" =>
%%%
tag := "sec:pringsheim"
htmlSplit := .never
%%%

# The theorem

The results away from the unit circle rest on the following theorem. Recall that $`\widetilde
E=\{\overline z:z\in E\}` and $`E^{-1}=\{1/z:z\in E\}` for $`E\subset\mathbb C` with $`0\notin E`.

{blueprint_decl ConvexISP.half_bounded (displayLabel := "3.1")}

The hypotheses of part (b) are those of Theorem {bpref "thm:A"}[A]; in the complex case
$`K\subset\mathbb D` implies $`\sigma(A)\cap\overline{\mathbb D}=\emptyset`, since
$`\sigma(A)^{-1}\subset K`. In the complex case $`K` contains no real number, since a real number in
$`K` would also lie in $`\widetilde K`. The following lemma gives the half-plane case (i) of Section
{ref "sec:intro"}[1].

{blueprint_decl ConvexISP.half_plane_lemma (displayLabel := "3.2")}

_Proof._ If $`E=\emptyset`, then $`K=\emptyset`, and there is nothing to prove; let
$`E\ne\emptyset`. The closed convex hull of a compact set in $`\mathbb C` is compact, and it is
contained in every closed convex set which contains $`E`. Since $`E` is compact, it lies in a closed
half-plane $`\{\operatorname{Im} z\le-\delta\}` with $`\delta>0`, and so does $`K`. Hence $`K` lies
in the open lower half-plane, $`\widetilde K` in the open upper half-plane, and $`K\cap\widetilde
K=\emptyset`. If $`E\subset\mathbb D`, then $`E` lies in a closed disc $`\{|z|\le r\}` with $`r<1`,
and so does $`K`.

Let $`\rho=\max\{|w|:w\in K\}`. We show that every point $`z` of $`G=\mathbb
C\setminus(K\cup\widetilde K)` can be joined to the real axis by a path in $`G`; since the real axis
is a connected subset of $`G`, this proves that $`G` is connected. If $`\operatorname{Im} z=0` there
is nothing to prove. Let $`\operatorname{Im} z<0`, so that $`z\notin K`. By the Hahn–Banach
separation theorem in $`\mathbb C=\mathbb R^2`, there are a real-linear functional $`\ell` and a
number $`c` with $`\ell(z)>c\ge\ell(w)` for all $`w\in K`. Choose $`\epsilon\in\{1,-1\}` with
$`\epsilon\,\ell(1)\ge0`. Then $`\ell(z+\epsilon s)\ge\ell(z)>c` for $`s\ge0`, so the horizontal
half-line $`\{z+\epsilon s:s\ge0\}` does not meet $`K`; it does not meet $`\widetilde K` either,
because it lies in the lower half-plane. Follow it until $`|\operatorname{Re}(z+\epsilon s)|>\rho`,
and then move vertically to the real axis. The vertical segment stays in $`\{|\operatorname{Re}
w|>\rho\}`, which does not meet $`K\cup\widetilde K`. If $`\operatorname{Im} z>0`, apply the same
argument to $`\overline z` and reflect the path.

For the last assertion note that $`1/w=\overline w/|w|^2`, so that $`\sigma(A)^{-1}` lies in the
open lower half-plane if $`\sigma(A)` lies in the open upper half-plane, and
$`\sigma(A)^{-1}\subset\mathbb D` if $`\sigma(A)\cap\overline{\mathbb D}=\emptyset`. □

# Pringsheim's theorem, and the proof of Theorem 3.1

The proof of Theorem {bpref "thm:half-bounded"}[3.1] uses a classical theorem of Pringsheim
{citep Rem91}[p. 235], which we recall with its short proof.

{blueprint_decl ConvexISP.pringsheim (displayLabel := "3.3")}

_Proof._ Suppose that such a continuation $`\widetilde h` exists on $`W=D(0,R)\cup
D(R,\varepsilon)`. The closed disc $`\overline D(R/2,R/2)` meets the circle $`|z|=R` only at the
point $`R`, so it is contained in $`W`. By compactness, there is $`s>0` such that the open disc
$`D(R/2,R/2+2s)` is also contained in $`W`. Hence the Taylor series of $`\widetilde h` at the point
$`R/2` converges on this disc, in particular at $`R+s`. The derivatives of $`h` at $`R/2` are
$`h^{(k)}(R/2)=\sum_{n\ge k}n(n-1)\cdots(n-k+1)c_n(R/2)^{n-k}`. Hence
$$`\sum_{k\ge0}\frac{h^{(k)}(R/2)}{k!}\Bigl(\frac R2+s\Bigr)^k =\sum_{k\ge0}\sum_{n\ge k}\binom
nkc_n\Bigl(\frac R2\Bigr)^{n-k} \Bigl(\frac R2+s\Bigr)^k =\sum_{n\ge0}c_n(R+s)^n .`
The interchange of the summations is allowed because all terms are non-negative. So
$`\sum_nc_n(R+s)^n<\infty`, which contradicts the definition of $`R`. □

We use the lemma in the following form.

{blueprint_decl ConvexISP.pringsheim_use (displayLabel := "3.4")}

_Proof._ Suppose that it is $`R`. The series $`h(z)=\sum_n(M-b_n)z^n` has non-negative coefficients.
Its radius of convergence is also $`R`, because the series $`\sum_nMz^n` is zero or has radius
$`1>R`. Near $`0`, $`h` coincides with $`M/(1-z)-g(z)`, where the term $`M/(1-z)` is absent if
$`M=0`. For small $`\varepsilon>0` this function is holomorphic on the stadium
$`N=\{z:\operatorname{dist}(z,[0,R])<\varepsilon\}`, which is contained in $`G` and, if $`M\ne0`,
does not contain the point $`1`. The set $`D(0,R)\cap N` is convex, hence connected, and it contains
$`0`. By the identity theorem, $`h=M/(1-z)-g` on $`D(0,R)\cap N`. Thus $`h` has a holomorphic
continuation to $`D(0,R)\cup N`, which contradicts Lemma {bpref "lem:pringsheim"}[3.3]. □

We also need an elementary topological fact.

{blueprint_decl ConvexISP.topology (displayLabel := "3.5")}

_Proof._ Choose $`r<1` with $`L\subset\{|z|\le r\}`. The annulus $`\{r<|z|<1\}` is connected and
contained in $`\mathbb D\setminus L`. Let $`U` be a component of $`\mathbb D\setminus L`, and
suppose that $`U` does not meet the annulus. Then the closure of $`U` does not meet the unit circle,
so every boundary point of $`U` lies in $`L`. Hence $`U` is open and closed in $`\mathbb C\setminus
L`, and so $`U=\mathbb C\setminus L`, which is absurd since $`U` is bounded. Thus every component of
$`\mathbb D\setminus L` meets the annulus, and there is only one. □

_Proof of Theorem {bpref "thm:half-bounded"}[3.1]._ _The complex case._ Write
$`\varphi=\operatorname{Re} x^*` with $`x^*\in X^*`, and put $`b_n=\operatorname{Re}\langle
A^nx,x^*\rangle`. In (a) we put $`M=0`, and in (b) we let $`M` be an upper bound for the numbers
$`b_n`; thus $`b_n\le M` in both cases. The function
$$`f(z)=\langle(I-zA)^{-1}x,x^*\rangle`
is holomorphic on $`\mathbb C\setminus K`, because $`I-zA` is invertible when $`z=0` or
$`1/z\notin\sigma(A)`. Near $`0` it has the expansion $`f(z)=\sum_{n\ge0}\langle A^nx,x^*\rangle
z^n`. Moreover $`f(z)\to0` as $`z\to\infty`: the operator $`A` is invertible, and
$`(I-zA)^{-1}=-z^{-1}(A-z^{-1}I)^{-1}`. The reflected function $`f^\#(z)=\overline{f(\overline z)}`
is holomorphic on $`\mathbb C\setminus\widetilde K`. Hence
$$`g=\tfrac12(f+f^\#)\quad\text{is holomorphic on } G=\mathbb C\setminus\bigl(K\cup\widetilde
K\bigr),\qquad g(z)=\sum_{n\ge0}b_nz^n\ \text{ near }0 .`
Let $`R>0` be the radius of convergence of the series $`\sum_nb_nz^n`, and let $`g_0` be its sum on
the disc $`|z|<R`.

We claim that $`R=\infty` in case (a) and $`R\ge1` in case (b). Otherwise $`R` is finite, and $`R<1`
in case (b). Since $`K\cup\widetilde K` contains no real number, the open set $`G` contains the
segment $`[0,R]`, and Lemma {bpref "lem:pringsheim-use"}[3.4] gives a contradiction.

Put $`\Omega=\mathbb C` in case (a) and $`\Omega=\mathbb D` in case (b). By the claim, $`g_0` is
holomorphic on $`\Omega`. The open set $`\Omega\setminus(K\cup\widetilde K)` is connected: in case
(a) by hypothesis, and in case (b) by Lemma {bpref "lem:topology"}[3.5], applied to
$`L=K\cup\widetilde K\subset\mathbb D`. It contains a neighbourhood of $`0`. By the identity
theorem, $`g_0=g` on this set; that is,
$$`f=2g_0-f^\#\qquad\text{on }\Omega\setminus\bigl(K\cup\widetilde K\bigr).`
The right-hand side is holomorphic on $`\Omega\setminus\widetilde K`, which contains $`K`, because
$`K\cap\widetilde K=\emptyset` and $`K\subset\Omega`. Hence $`f` extends to a holomorphic function
on $`(\mathbb C\setminus K)\cup(\Omega\setminus\widetilde K)=\mathbb C`. This entire function tends
to $`0` at infinity, so it vanishes identically by Liouville's theorem. Therefore all the Taylor
coefficients $`\langle A^nx,x^*\rangle` of $`f` at $`0` vanish.

_The real case._ Let $`A_{\mathbb C}` and $`\varphi_{\mathbb C}` be the complexifications of $`A`
and $`\varphi`, and put $`K=\sigma(A)^{-1}`. This is a compact set, symmetric with respect to the
real axis, and it does not meet $`[0,\infty)`. The function $`f(z)=\varphi_{\mathbb
C}((I-zA_{\mathbb C})^{-1}x)` is holomorphic on $`\mathbb C\setminus K`, it tends to $`0` at
infinity, and its Taylor coefficients at $`0` are the real numbers $`b_n=\varphi(A^nx)`. Let $`M` be
as above, let $`R` be the radius of convergence of $`\sum_nb_nz^n`, and let $`g_0` be its sum. Since
$`[0,\infty)\subset \mathbb C\setminus K`, Lemma {bpref "lem:pringsheim-use"}[3.4], applied with
$`g=f`, shows that $`R=\infty` in case (a) and $`R\ge1` in case (b).

Put $`\Omega=\mathbb C` in case (a) and $`\Omega=\mathbb D` in case (b); then $`g_0` is holomorphic
on $`\Omega`. In case (b), $`K\subset\mathbb D` because $`\sigma(A)\cap\overline{\mathbb
D}=\emptyset`. So in both cases there is $`r>0`, with $`r<1` in case (b), such that
$`K\subset\{|z|\le r\}`, and the connected set $`\Omega_r=\{z\in\Omega:|z|>r\}` lies in
$`\Omega\setminus K`. Let $`W` be the component of the open set $`\Omega\setminus K` which contains
$`0`. It contains the connected set $`[0,\infty)\cap\Omega`, which meets $`\Omega_r`; hence
$`\Omega_r\subset W`. By the identity theorem, $`g_0=f` on $`W`, and in particular on $`\Omega_r`.
Hence $`g_0` on $`\Omega` and $`f` on $`\{|z|>r\}` together define an entire function, which tends
to $`0` at infinity. It vanishes identically, and all $`b_n` vanish. □

# Convex hulls of orbits, and the proof of Theorem A

{blueprint_decl ConvexISP.hull (displayLabel := "3.6")}

_Proof._ Let $`E` be the closed linear span of the orbit over $`\mathbb F`, and let $`C\subset E` be
the closed convex cone, respectively the closed convex hull, generated by the orbit. Suppose that
some $`y\in E` does not belong to $`C`. By the Hahn–Banach separation theorem, applied in $`X`
regarded as a real Banach space, there are a continuous real-linear functional $`\varphi` and a real
number $`M` such that $`\varphi\le M` on $`C` and $`\varphi(y)>M`. In (a) we may take $`M=0`, since
$`C` is a cone. In (b) we have $`M\ge\varphi(x)`. We claim that $`\varphi` vanishes on $`E`. In the
real case, Theorem {bpref "thm:half-bounded"}[3.1] gives $`\varphi(A^nx)=0` for all $`n`, and $`E`
is the closed real span of the orbit. In the complex case this is not enough: a real-linear
functional which vanishes at $`A^nx` need not vanish at $`iA^nx`, and $`E` is the closed _complex_
span. Here we use the stronger conclusion of Theorem {bpref "thm:half-bounded"}[3.1]: writing
$`\varphi=\operatorname{Re} x^*`, we have $`\langle A^nx,x^*\rangle=0` for all $`n`, so that $`x^*`,
and hence $`\varphi`, vanishes on all complex linear combinations of the vectors $`A^nx`, and by
continuity on $`E`. This proves the claim. It gives $`M\ge0` and $`\varphi(y)=0`, a contradiction. □

_Proof of Theorem {bpref "thm:A"}[A]._ The hypotheses of Theorem {bpref "thm:A"}[A] are those of
Theorem {bpref "thm:half-bounded"}[3.1](b). Part (a) is therefore Corollary
{bpref "cor:hull"}[3.6](b). For (b), let $`C` be a non-empty closed convex invariant set. For $`x\in
C` let $`E_x` be the closed linear span of the orbit of $`x`. By part (a), $`E_x` is the closed
convex hull of the orbit, so $`E_x\subset C`. Thus $`C` is a union of linear subspaces. So $`C`
contains $`0` and is stable under multiplication by scalars; being convex, it is then stable under
addition, because $`x+y=2\cdot\frac12(x+y)`. Hence $`C` is a closed invariant subspace. The converse
is clear. □

{blueprint_decl ConvexISP.connectedness_example (displayLabel := "3.7")}

{blueprint_decl ConvexISP.norm_hull (displayLabel := "3.8")}

_Proof._ Let $`L_A` be the left multiplication $`B\mapsto AB` on the Banach space $`\mathcal B(X)`.
If $`X` is complex and $`\mu\notin\sigma(A)`, then $`L_A-\mu I=L_{A-\mu I}` has the inverse
$`L_{(A-\mu I)^{-1}}`; so $`\sigma(L_A)\subset\sigma(A)`. If $`X` is real, the map $`B+iC\mapsto
B_{\mathbb C}+iC_{\mathbb C}` is a linear isomorphism of $`\mathcal B(X)_{\mathbb C}` onto
$`\mathcal B(X_{\mathbb C})`, because every complex-linear operator $`W` on $`X_{\mathbb C}` is
$`B_{\mathbb C}+iC_{\mathbb C}`, with $`Bu=\operatorname{Re} Wu` and $`Cu=\operatorname{Im} Wu` for
$`u\in X`. It carries $`(L_A)_{\mathbb C}` to $`L_{A_{\mathbb C}}`, and therefore again
$`\sigma(L_A)\subset\sigma(A)`. Hence $`L_A` satisfies the hypotheses that $`A` satisfies, with the
same set $`K` in the complex case. The orbit of the vector $`I` under $`L_A` is $`\{A^n:n\ge0\}`,
and its closed linear span is the closure of $`\mathbb F[A]`. Corollary {bpref "cor:hull"}[3.6],
applied to $`L_A` and $`I`, gives both assertions. □

Evaluation at a vector $`x` gives back the conclusion of Corollary {bpref "cor:hull"}[3.6] for each
orbit. For multiplication operators Corollary {bpref "cor:norm"}[3.8] contains a convex
Stone–Weierstrass theorem. Let $`K_0\subset(-\infty,-1)` be compact, and let $`A=M_t` be the
multiplication by the coordinate on the real space $`C(K_0)`. Then $`\sigma(A)=K_0`, the hypothesis
(A$`_{\mathbb R}`) holds, $`\lVert p(A)\rVert=\max_{K_0}|p|`, and the real polynomials are dense in
$`C(K_0)`. So the convex polynomials, that is, the convex combinations of the monomials
$`1,t,t^2,\dots`, are uniformly dense in $`C(K_0)`. For intervals $`K_0=[a,b]` this is the
sufficiency part of the convex Stone–Weierstrass theorem of Feldman and McGuire {citep FM15}[Theorem 6.3],
which states that the convex polynomials are dense in $`C([a,b])` if and only if $`b<-1`. In the
same way, if $`K_0\subset\mathbb C` is compact, does not meet $`\overline{\mathbb D}` and lies in
one of the open half-planes bounded by the real axis, then the convex polynomials are uniformly
dense in the closure of the polynomials in $`C(K_0)`. For multiplication operators on $`L^2_{\mathbb
R}(\mu)`, Feldman and McGuire {citep FM15}[Theorem 8.1] showed that the closed invariant convex sets
are the closed invariant subspaces if and only if $`\mu([-1,\infty))=0`; this includes measures
whose support contains $`-1`, a case on the unit circle which is not covered by Theorem
{bpref "thm:A"}[A].

# Translates of operators

{blueprint_decl ConvexISP.translate (displayLabel := "3.9")}

_Proof._ Here $`\sigma(S)=\{\lambda\}`, and Theorem {bpref "thm:A"}[A] applies, with
$`K=\{1/\lambda\}` in the complex case. The operators $`S` and $`Q` have the same invariant
subspaces, so the only closed invariant convex sets of $`S` are $`\emptyset`, $`\{0\}` and $`X`.
Moreover $`r(S^{-1})=1/|\lambda|<1`, and
$$`\frac{\lVert x\rVert}{\lVert S^{-n}\rVert}\le\lVert S^nx\rVert\le\lVert S^n\rVert\lVert x\rVert
.`
Both bounds have $`n`th roots which tend to $`|\lambda|`. □

For an arbitrary quasinilpotent operator $`Q` and $`S=\lambda I+Q` as above, Theorem
{bpref "thm:A"}[A] says that the non-empty closed invariant convex sets of $`S` are exactly the
closed invariant subspaces of $`Q`. The next statement extends this to every operator.

{blueprint_decl ConvexISP.affine (displayLabel := "3.10")}

_Proof._ By the spectral mapping theorem, $`\sigma(S)` is contained in the closed disc with centre
$`ic`, respectively $`-c`, and radius $`r(B)`. Every $`w` in this disc satisfies $`|w|\ge c-r(B)>1`.
In the complex case $`\operatorname{Im} w\ge c-r(B)>0`, so Lemma {bpref "lem:half-plane"}[3.2] gives
(A$`_{\mathbb C}`); in the real case $`\operatorname{Re} w\le r(B)-c<0`, so (A$`_{\mathbb R}`)
holds. Thus Theorem {bpref "thm:A"}[A] applies to $`S`, and $`S` and $`B` have the same invariant
subspaces. □

More generally, the same conclusion holds whenever $`\sigma(B)+ic` lies in the open upper half-plane
and outside $`\overline{\mathbb D}`, respectively whenever $`\sigma(B)-c` does not meet
$`\overline{\mathbb D}\cup[0,\infty)`. Thus the invariant subspace problem for an operator $`B` on a
complex Banach space is equivalent to the problem whether the translate $`B+icI` has a closed
invariant convex set other than $`\emptyset`, $`\{0\}` and the whole space.

# Closed invariant sets which are stable under addition

The cone version, Corollary {bpref "cor:hull"}[3.6](a), needs no condition on the size of the
spectrum. It gives the following result, in which no condition on $`|\lambda|` is imposed.

{blueprint_decl ConvexISP.additive (displayLabel := "3.11")}

_Proof._ _Step 1: a polynomial with non-negative integer coefficients._ The polynomial $`P`
constructed below has real coefficients, so that $`P(\overline\lambda)=\overline{P(\lambda)}`;
replacing $`\lambda` by $`\overline\lambda` if necessary, we may assume that
$`0<\theta=\arg\lambda<\pi`. Let $`k=\lfloor\pi/\theta\rfloor\ge1`. Then
$`k\theta\le\pi<(k+1)\theta`, and the rays through $`\lambda^k` and $`\lambda^{k+1}` enclose an
angle $`\theta<\pi` which contains the negative real axis. Hence there are real numbers $`a,b\ge0`
with
$$`-1=a\lambda^k+b\lambda^{k+1}.`
Let $`N\ge1` be an integer. Divide $`[0,1)^2` into $`N^2` half-open squares of side $`1/N`. Two of
the $`N^2+1` points $`(ja-\lfloor ja\rfloor,\,jb-\lfloor jb\rfloor)`, $`0\le j\le N^2`, lie in the
same square. Subtracting the one with the smaller index from the other, we obtain integers $`q\ge1`
and $`m,n` with $`|qa-m|<1/N` and $`|qb-n|<1/N`; as $`qa,qb\ge0`, we have $`m,n\ge0`. Put
$`P(z)=q+mz^k+nz^{k+1}`. Then
$$`P(\lambda)=q\bigl(1+a\lambda^k+b\lambda^{k+1}\bigr) +(m-qa)\lambda^k+(n-qb)\lambda^{k+1},\qquad |P(\lambda)|<\frac{|\lambda|^k+|\lambda|^{k+1}}N<1`
if $`N` is large enough, which we assume. Thus $`P` has non-negative integer coefficients, its
constant term is $`q\ge1`, and $`P` is not constant, since otherwise $`|P(\lambda)|=q\ge1`.

_Step 2: $`F` is a group._ Put $`L=P(S)`. If $`u\in F`, then $`Lu=qu+mS^ku+nS^{k+1}u` is a sum of
$`q+m+n\ge1` vectors of $`F`, so $`L(F)\subset F`. By the spectral mapping theorem,
$`\sigma(L)=\{P(\lambda)\}`, and $`r(L)<1`. The operator $`Q` is injective, because $`\ker Q` is an
invariant subspace and $`Q\ne0`, as $`\operatorname{Lat}(0)` is not trivial when $`\dim X\ge2`.
Write $`P(\lambda+z)=z^sh(z)` with a polynomial $`h` such that $`h(0)\ne0`; then $`L=Q^sh(Q)`, where
$`h(Q)` is invertible because $`\sigma(h(Q))=\{h(0)\}`. So $`L` is injective. Now let $`u\in F` and
$`j\ge1`. The polynomial $`P^j-1` is non-zero and has non-negative integer coefficients, since
$`P^j` is not constant and has constant term $`q^j\ge1`. Hence $`L^ju-u=(P^j-1)(S)u` is a non-empty
finite sum of vectors $`S^ru\in F`, and so belongs to $`F`. As $`j\to\infty`, $`L^ju\to0`, because
$`r(L)<1`. Since $`F` is closed, $`-u\in F`. So, if $`F\ne\emptyset`, then $`F` is a closed additive
subgroup of $`X`, and $`0\in F`.

_Step 3: density._ Suppose that $`F` contains a vector $`x\ne0`. Let $`d\ge1` be the degree of $`P`,
write $`P(z)=\sum_{r=0}^dp_rz^r` with $`p_d\ge1`, and for $`N\ge0` let $`V_N` be the closed
real-linear span of the vectors $`S^rL^jx` with $`0\le r<d` and $`j\ge N`. This space is invariant
under $`S`: for $`r+1<d` this is clear, and
$$`S^dL^jx=\frac1{p_d}\Bigl(L^{j+1}x-\sum_{r<d}p_rS^rL^jx\Bigr)\in V_N .`
It contains $`L^Nx`, which is non-zero because $`L` is injective. Hence $`V_N` contains the closed
convex cone generated by the orbit of $`L^Nx` under $`S`. By Corollary {bpref "cor:hull"}[3.6](a),
applied to $`S`, with $`K=\{1/\lambda\}`, this cone is the closed complex linear span of the orbit.
That span is a non-zero closed invariant subspace of $`S`, hence of $`Q`, and so it is $`X`. Thus
$`V_N=X` for every $`N`.

Choose $`q'` with $`r(L)<q'<1`. By the spectral radius formula, $`\lVert L^j\rVert\le q'^{\,j}` for
all large $`j`, so the numbers $`\epsilon_N=\sum_{j\ge N}\sum_{r<d}\lVert S^rL^jx\rVert` are finite
and tend to $`0` as $`N\to\infty`. Let $`v\in X` and $`\eta>0`. Choose $`N` with $`\epsilon_N<\eta`,
and then, as $`V_N=X`, a finite combination $`\sum c_{r,j}S^rL^jx` with real coefficients and $`j\ge
N` such that $`\lVert v-\sum c_{r,j}S^rL^jx\rVert<\eta`. Let $`m_{r,j}` be an integer with
$`|c_{r,j}-m_{r,j}|\le\frac12`. Then $`u=\sum m_{r,j}S^rL^jx` satisfies $`\lVert
v-u\rVert<\eta+\epsilon_N<2\eta`, and $`u\in F`, because $`F` is an additive group which is
invariant under $`S` and $`L`. Hence $`F` is dense in $`X`, and $`F=X`. □

For $`\lambda=2i` one may take $`P(z)=z^2+4`, for which $`P(2i)=0`. The hypothesis $`\dim X\ge2`
cannot be omitted: on $`X=\mathbb C`, where $`Q=0`, the lattice $`\mathbb Z+2i\mathbb Z` is a
non-trivial closed set which is stable under addition and invariant under multiplication by $`2i`.
For closed invariant convex sets, on the other hand, the condition $`|\lambda|\ge1` is necessary
(Lemma {bpref "lem:necessary"}[2.2](b)).

*Remark 3.12 (Connected invariant sets).* Connectedness alone is a weaker requirement. Let $`Q` be
as in Theorem {bpref "thm:additive"}[3.11], let $`S=2iI+Q` and $`x\ne0`, and let $`L` be the segment
with end points $`x` and $`Sx`. It does not contain $`0`: otherwise $`(1-s)x+sSx=0` for some
$`s\in(0,1]`, and $`s\ne1` because $`S` is invertible, so that $`-(1-s)/s<0` would be an eigenvalue
of $`S`, whereas $`\sigma(S)=\{2i\}`. The segments $`S^nL`, $`n\ge0`, are joined end to end, and
$`\min_{v\in L}\lVert S^nv\rVert\ge\min_{v\in L}\lVert v\rVert/\lVert S^{-n}\rVert\to\infty`. So
their union is a locally finite union of compact sets. It is a closed, connected, invariant set
which does not contain $`0`, although $`S` has no non-trivial closed invariant convex set.
