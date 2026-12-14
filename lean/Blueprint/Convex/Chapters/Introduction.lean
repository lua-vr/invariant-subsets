import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremC

open Verso.Genre Informal
open Verso.Genre.Manual (docstring)
open Verso.Genre.Manual.InlineLean (name)
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

-- TODO: once `Convex/TheoremC.lean` builds past its `#exit`, replace the prose statement of
-- Theorem C by `{blueprint_decl Tower.theoremC}`.
#doc (Manual) "Introduction and main results" =>
%%%
htmlSplit := .never
%%%

This blueprint accompanies the paper _Invariant convex sets for operators without non-trivial
invariant subspaces_ by C. Badea, F. Calderaro, W. Noor and L. Viana Reis. Its statements are the
docstrings of the Lean declarations in `Convex/`; the chapters follow the sections of the paper.

# Four kinds of invariant sets

Let $`S` be a bounded linear operator on a Banach space $`X` over $`\mathbb F = \mathbb R` or
$`\mathbb C`.

In Lean: {name}`ConvexISP.IsInvariant`, {name}`IsNontrivialClosedInvariant`, {name}`orbit`.

{docstring ConvexISP.IsInvariant}

{docstring IsNontrivialClosedInvariant}

{docstring orbit}

We consider four kinds of closed invariant sets: closed subspaces, closed convex sets, weakly closed
sets and closed sets. Since closed convex sets are weakly closed, each kind contains the previous
one. For $`x \in X`, the smallest invariant set of each kind which contains $`x` is, respectively,
the closed linear span, the closed convex hull, the weak closure and the norm closure of the orbit
$`\mathcal O_S(x)`. Hence $`S` has no non-trivial closed invariant set of the respective kind if and
only if every non-zero vector is _cyclic_, _convex-cyclic_ {citep Rez13 BBF16 FM17}[], _weakly
hypercyclic_ {citep CS04}[] or _hypercyclic_. Convexity always refers to real convex combinations,
also on complex spaces.

In Lean: {name}`ConvexISP.IsCyclic`, {name}`IsConvexCyclic`, {name}`ConvexISP.Lat`, {name}`Ltriv`, {name}`Ctriv`.

{docstring ConvexISP.IsCyclic}

{docstring IsConvexCyclic}

{docstring ConvexISP.Lat}

{docstring Ltriv}

{docstring Ctriv}

The invariant subspace problem asks whether every operator on a separable infinite-dimensional
complex Hilbert space has a non-trivial closed invariant subspace, and the invariant subset problem
asks the same for closed invariant subsets. On $`\ell^1`, {citet Rea88}[] constructed an
operator for which every non-zero vector is hypercyclic. On Hilbert space, an operator for which
every non-zero vector is cyclic was given in {citet Cla26}[]; see {citet Bad26a}[] for an exposition
of the construction and the fact that the operator can be taken quasinilpotent, and
{citet Bad26b}[], where the construction is carried out on real Hilbert spaces. A Lean formalization
of an operator on $`\ell^2` for which every non-zero vector is hypercyclic is {citet Rei26}[].

The paper studies the intermediate problem: operators without non-trivial closed invariant convex
sets. The operators have the form $`\lambda(I + wQ)`, where $`\lambda, w` are scalars and $`Q` is a
quasinilpotent operator without non-trivial closed invariant subspaces. If the spectral radius of
$`S` is less than one, every non-zero orbit is bounded, and its closed convex hull is a non-trivial
closed invariant convex set ({bpref "lem:necessary"}[]). Every component of the spectrum of a
hypercyclic operator meets the unit circle ({citet Kit82}[]), and so does the spectrum of a
weakly hypercyclic operator ({citet DT03}[]). Since the spectrum of
$`\lambda(I + wQ)` is $`\{\lambda\}`, the convex property requires $`|\lambda| \ge 1`, and the two
stronger properties require $`|\lambda| = 1`. The cases $`|\lambda| > 1` and $`|\lambda| = 1` require
different methods. {citet Mul05}[] studied the existence of non-trivial closed invariant
cones.

# Notation

Operators are bounded and linear, $`I` is the identity, and subspaces are closed linear subspaces.
We write $`\mathcal B(X)` for the algebra of operators on $`X`, $`X^*` for its dual, and
$`\langle u, x^* \rangle = x^*(u)`; on a Hilbert space this is the inner product, linear in the
first variable.

In Lean: {name}`adj`.

{docstring adj}

An operator $`S` is quasinilpotent if its spectral radius $`r(S)` vanishes. In Lean, $`r(S)` is
defined by Gelfand's formula, which also makes sense on real spaces.

In Lean: {name}`Quasinilpotent`, {name}`ConvexISP.gelfandRadius`, {name}`gelfandRadius_eq_spectralRadius`, {name}`quasinilpotent_iff_spectralRadius`, {name}`gelfandRadius_eq_spectralRadius_complexify`, {name}`quasinilpotent_iff_spectralRadius_complexify`, {name}`𝔻`, {name}`𝔻bar`, {name}`tilde`, {name}`invSet`.

{docstring Quasinilpotent}

{docstring ConvexISP.gelfandRadius}

{docstring gelfandRadius_eq_spectralRadius}

{docstring quasinilpotent_iff_spectralRadius}

{docstring gelfandRadius_eq_spectralRadius_complexify}

{docstring quasinilpotent_iff_spectralRadius_complexify}

{docstring 𝔻}

{docstring 𝔻bar}

{docstring tilde}

{docstring invSet}

For a real Banach space $`Y` and $`T \in \mathcal B(Y)` we use the complexifications $`Y_\mathbb C`
and $`T_\mathbb C`; the spectrum of an operator on a real space is that of its complexification.

In Lean: {name}`Cx`, {name}`Cx.complexify`, {name}`Cx.norm_complexify`, {name}`Cx.dualCx`, {name}`σℝ`.

{docstring Cx}

{docstring Cx.complexify}

{docstring Cx.norm_complexify}

{docstring Cx.dualCx}

{docstring σℝ}

For a complex space $`X`, $`X_{\mathrm{rl}}` is $`X` regarded as a real space and $`S_{\mathrm{rl}}`
is $`S` regarded as an operator on $`X_{\mathrm{rl}}`. In Lean these are restrictions of scalars and
need no definition.

# Convex sets away from the unit circle

{blueprint_decl theoremA}

The hypothesis $`(\mathrm A_\mathbb C)` implies $`\sigma(A) \cap \overline{\mathbb D} = \emptyset`.
The generating function $`z \mapsto \langle (I - zA)^{-1}x, x^* \rangle` of an orbit is holomorphic
off $`\sigma(A)^{-1}`, and its reflection in the real axis is holomorphic off
$`\widetilde{\sigma(A)^{-1}}`; $`(\mathrm A_\mathbb C)` allows the two functions to be combined on the
connected set $`\mathbb C \setminus (K \cup \widetilde K)`. Two special cases are easy to check.
If $`\sigma(A)` lies outside $`\overline{\mathbb D}` and in one of the two open half-planes bounded by
the real axis, then $`(\mathrm A_\mathbb C)` holds with $`K` the closed convex hull of
$`\sigma(A)^{-1}` ({bpref "lem:half-plane"}[]). If $`\sigma(A) = \{\lambda_1, \dots, \lambda_n\}` is
finite, then $`(\mathrm A_\mathbb C)` holds if and only if $`|\lambda_j| > 1` and
$`\lambda_j \ne \overline{\lambda_k}` for all $`j, k`. The example $`A = \operatorname{diag}(2i, -2i)`
on $`\mathbb C^2`, which leaves invariant the real subspace $`\{(a, \overline a) : a \in \mathbb C\}`,
shows that the condition $`K \cap \widetilde K = \emptyset` cannot be dropped, and the connectedness
of $`\mathbb C \setminus (K \cup \widetilde K)` cannot be dropped either
({bpref "rem:annulus"}[]).

In finite dimensions the hypotheses of Theorem A are also necessary: by {citet Els82}[] for
real matrices and by {citet FM17}[] for complex matrices. Theorem A extends the
sufficiency parts of these results to operators on Banach spaces.

Two special cases are stated separately ({bpref "cor:translate"}[] and {bpref "cor:affine"}[]).
If $`Q` is quasinilpotent with trivial lattice and $`\lambda` is non-real with $`|\lambda| > 1`, then
$`\lambda I + Q` has no non-trivial closed invariant convex set, although $`\|(\lambda I + Q)^nx\| \to
\infty` for every $`x \ne 0`. If $`B` is any operator on a complex Banach space and $`c > r(B) + 1`,
then the non-empty closed invariant convex sets of $`B + icI` are exactly the closed invariant
subspaces of $`B`; thus the invariant subspace problem can be stated in terms of convex sets.

Theorem A rests on a statement about continuous real-linear functionals which are bounded above on
an orbit ({bpref "thm:half-bounded"}[]), whose proof applies Pringsheim's theorem on power series with
non-negative coefficients to the generating functions of orbits. Part of it does not need
$`\sigma(A) \cap \overline{\mathbb D} = \emptyset`: the closed convex _cone_ generated by an orbit is
its closed linear span. This leads to a result on closed invariant sets $`F` with $`F + F \subset F`
({bpref "thm:additive"}[]).

# The unit circle

When $`|\lambda| = 1`, the point $`1/\lambda`, the only possible singularity of the generating
function of an orbit of $`\lambda(I + Q)`, lies on the circle of convergence, and Pringsheim's theorem
gives no information. It is replaced by an analytic statement about operators which are
_super-fast approximable by nilpotents_, $`T \in \mathrm{SA}(X)` ({bpref "def:SA"}[]), or which
satisfy the simpler condition
$$`\liminf_{d \to \infty} d^2\|T^d\|^{1/d} = 0. \qquad (\ast)`
Every $`T \in \mathrm{SA}(X)` satisfies $`(\ast)`, but not conversely
({bpref "lem:star"}[]).

{blueprint_decl thmB}

{blueprint_decl corollaryB1}

{blueprint_decl corB2}

For $`|\lambda| > 1` in Corollary B1 and $`\rho > 1` in Corollary B2 the conclusions hold for every
quasinilpotent operator with trivial lattice, by Theorem A. Theorem B is needed only on the unit
circle. Positive real scalars are not covered by these methods (chapter "Weakly closed invariant
sets and real scalars"). On the unit circle the argument also determines the closed convex hulls
of the orbits, without any assumption on the lattice of $`T` ({bpref "thm:hull"}[]).

Operators as in Theorem B come from the coupled-block construction of {citet Cla26}[]. A _tower_
({bpref "def:tower"}[]) consists of finite-dimensional complex Hilbert spaces $`K_n`, where
$`K_n` is the orthogonal sum of $`D_n \ge 3` copies of $`K_{n-1}`, of cyclic nilpotent operators
$`t_n` on $`K_n` of norm at most one, and of positive numbers $`\tau_n, \mu_n, \Gamma_n`. With a tower
come a Hilbert space $`H`, the _limit space_, and an operator $`T` on $`H`, the _limit operator_, which
has no non-trivial closed invariant subspace ({bpref "thm:tower"}[]). With $`d_n = \dim K_n`, the
condition used here is

(T6) _Super-decay._ $`\tau_{n+1} \le \exp(-2n\,d_n^2)` for every $`n \ge 1`.

Such a bound can be imposed in the inductive construction of a tower
({bpref "lem:construction"}[]).

_Theorem C (towers with super-decay)._ Let $`T` be the limit operator, on the limit space $`H`, of a
tower satisfying (T6).
(a) $`T \in \mathrm{SA}(H)` and $`\operatorname{Lat}(T) = \{\{0\}, H\}`. Consequently, for every
$`\lambda \in \mathbb C \setminus \mathbb R` with $`|\lambda| \ge 1` and every
$`w \in \mathbb C \setminus \{0\}`, neither $`\lambda(I + wT)` nor its adjoint has a non-trivial
closed invariant convex set.
(b) If the tower is real, then
$`T_\mathbb R \in \mathrm{SA}(H_\mathbb R) \cap \mathcal Q_{\mathrm{triv}}(H_\mathbb R)`, and
$`-\rho(I + wT_\mathbb R)` has no non-trivial closed invariant convex set for $`\rho \ge 1` and
$`w \in \mathbb R \setminus \{0\}`. Moreover, for $`w \in \mathbb R \setminus \{0\}` and
$`\lambda \in \mathbb C`, the operator $`\lambda(I + wT)` has no non-trivial closed invariant convex
set if and only if $`\lambda \notin \mathbb R` and $`|\lambda| \ge 1`.

The last assertion shows that, for real towers and real $`w`, the range of $`\lambda` in Corollary
B1 cannot be enlarged. For non-real $`w`, or for other operators, real values of $`\lambda` are not
excluded ({bpref "prop:negative"}[]).

# The idea of the proof

Suppose that $`S = \lambda(I + T)`, with $`\lambda = \rho e^{i\theta}`, has a non-trivial closed
invariant convex set. By the Hahn–Banach theorem there are non-zero $`x, x^*` and $`C \ge 0` with
$`\operatorname{Re}\langle S^nx, x^* \rangle \le C` for all $`n`. With
$`b_n = \langle (I + T)^nx, x^* \rangle` this gives $`\operatorname{Re}(e^{in\theta}b_n) \le C`.
Averaging the non-negative numbers $`u_n = C - \operatorname{Re}(e^{in\theta}b_n)` with the Poisson
weights $`\pi_n(t) = e^{-t}t^n/n!`, with and without the phases $`e^{-in\theta}`, produces the
operators $`e^{tT}`. Since $`e^{zT}` grows subexponentially, all terms except
$`F_{x,x^*}(t) = \langle e^{tT}x, x^* \rangle` and the constant $`C` decay exponentially in $`t` when
$`\theta \notin \pi\mathbb Z`, and the comparison of the two averages shows that $`F_{x,x^*}` is
bounded on $`[0, \infty)` ({bpref "lem:poisson"}[]), contrary to Theorem B. To prove Theorem B,
$`F_{x,x^*}` is compared on $`[0, \ell_j]` with the polynomial $`t \mapsto \langle e^{tN_j}x, x^* \rangle`
of degree less than $`d_j`; Markov's inequality then shows that the derivatives at $`0` of these
polynomials tend to zero, so that $`\langle T^kx, x^* \rangle = 0` for $`k \ge 1`, which contradicts
the triviality of the lattice of $`T` ({bpref "prop:markov"}[]). Under $`(\ast)` one compares
$`F_{x,x^*}` with its Taylor polynomials of degree less than $`d` on intervals of length much larger
than $`d^2` ({bpref "prop:markov-star"}[]). For towers, the nilpotent operators $`N_j` are the
amplifications of the blocks $`t_j`, and (T6) gives the required rate.

The towers are those of the coupled-block construction of {citet Cla26}[], in the form given in
{citet Bad26a}[] for complex blocks and in {citet Bad26b}[] for real blocks. From these works the
paper uses the tower theorem, the perturbation step, and the construction of towers from the step.
In the formalization, the tower theorem and the complex step come from the development `Minimal/`
of {citet ISP26}[]; the real companion step is a cited statement.
