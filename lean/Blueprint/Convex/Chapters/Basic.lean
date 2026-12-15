import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.RealScalars

open Verso.Genre Informal
open Verso.Genre.Manual (ref)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Invariant convex sets and half-spaces" =>
%%%
tag := "sec:basic"
htmlSplit := .never
%%%

Throughout this section $`X` is a Banach space over $`\mathbb F=\mathbb R` or $`\mathbb C` and
$`S\in\mathcal B(X)`. On a real space the real parts below are omitted. The equivalence of (ii) and
(iii) in the next lemma, for a single vector $`x`, is the Hahn–Banach characterisation of
convex-cyclic vectors of Bermúdez, Bonilla and Feldman {citep BBF16}[Corollary 2.2].

{blueprint_decl ConvexISP.convex_basic (displayLabel := "2.1")}

_Proof._ (i)$`\Rightarrow`(ii). The closure of $`\operatorname{conv}\mathcal O_S(x)` is closed and
convex, and it is invariant, because $`S(\operatorname{conv}\mathcal
O_S(x))=\operatorname{conv}\mathcal O_S(Sx)\subset\operatorname{conv}\mathcal O_S(x)` and $`S` is
continuous. It contains $`x\ne0`, so it is $`X`.

(ii)$`\Rightarrow`(iii). If $`\operatorname{Re}\langle S^nx,x^*\rangle\le c` for all $`n`, then
$`\operatorname{Re} x^*\le c` on the closure of $`\operatorname{conv}\mathcal O_S(x)`, which is
therefore not $`X`, as $`x^*\ne0`.

(iii)$`\Rightarrow`(i). Let $`C` be a closed invariant convex set other than $`\emptyset`, $`\{0\}`
and $`X`, and pick $`x\in C\setminus\{0\}`. By the Hahn–Banach separation theorem, applied to $`C`
and a point of $`X\setminus C`, there are $`x^*\ne0` and $`c\in\mathbb R` with $`\operatorname{Re}
x^*\le c` on $`C`. Then $`\operatorname{Re}\langle S^nx,x^*\rangle\le c` for all $`n`, contrary to
(iii). □

{blueprint_decl ConvexISP.necessary (displayLabel := "2.2")}

_Proof._ (a) Subspaces are convex. If $`\dim X\ge2`, the line spanned by an eigenvector is a
non-trivial closed invariant subspace. (b) A bounded orbit has a bounded closed convex hull, which
is not $`X`. If $`r(S)<1`, then $`S^n\to0` in norm, and all orbits are bounded. (c) Let $`J\colon
X\to X^{**}` be the canonical embedding, so that $`\langle x^*,Jx\rangle=\langle x,x^*\rangle`. For
$`x\in X` and $`x^*\in X^*`,
$$`\langle S^{*n}x^*,Jx\rangle=\langle x,S^{*n}x^*\rangle=\langle S^nx,x^*\rangle\qquad(n\ge0).`
As $`X` is reflexive, every non-zero element of $`X^{**}` is $`Jx` for some $`x\ne0`. Hence
condition (iii) of Lemma {bpref "lem:convex-basic"}[2.1] for $`S` on $`X` gives the same condition
for $`S^*` on $`X^*`. For the Hilbert space adjoint we have directly $`\operatorname{Re}\langle
S^{*n}y,x\rangle=\operatorname{Re}\overline{\langle x,S^{*n}y\rangle}=\operatorname{Re}\langle
S^nx,y\rangle`, and the same argument applies. □

In (a) the restriction to eigenvalues in $`\mathbb F` matters. On $`X=\mathbb R^2` let
$`S(u_1,u_2)=(-2u_2,2u_1)`, that is, $`2` times the rotation by $`\pi/2`. For $`x\ne0` the vectors
$`x` and $`Sx` are linearly independent, and the orbit of $`x` contains $`x`, $`Sx`, $`S^2x=-4x` and
$`S^3x=-4Sx`; so the closed convex hull $`C` of the orbit contains a disc about $`0`. As
$`S(C)\subset C` and $`S` multiplies norms by $`2`, we get $`C=\mathbb R^2`. So $`S\in\mathcal
C_{\mathrm{triv}}(\mathbb R^2)`, although $`S_{\mathbb C}` has the eigenvalues $`\pm2i`.

{blueprint_decl ConvexISP.realification (displayLabel := "2.3")}
