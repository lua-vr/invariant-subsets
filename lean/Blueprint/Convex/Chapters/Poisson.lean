import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremB

open Verso.Genre Informal
open ConvexISP

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Poisson averages and Markov's inequality" =>
%%%
htmlSplit := .never
%%%

In this chapter $`X` is a Banach space over $`\mathbb F = \mathbb R` or $`\mathbb C`.

# Poisson averages of orbits

For $`t \ge 0` and $`n \ge 0` let $`\pi_n(t) = e^{-t}t^n/n!` be the Poisson weights; they are
non-negative and $`\sum_n \pi_n(t) = 1`. If $`Q` is quasinilpotent, then for every $`\varepsilon > 0`
there is $`C_\varepsilon` with $`\|Q^k\| \le C_\varepsilon\varepsilon^k` for all $`k`, and the binomial
formula and the exponential series give growth bounds.

{blueprint_decl Quasinilpotent.exists_bound}

{blueprint_decl Quasinilpotent.growth}

{blueprint_decl norm_one_add_pow_le}

{blueprint_decl norm_exp_smul_le}

{blueprint_decl norm_F_le}

For $`x \in X` and $`x^* \in X^*` put $`b_n = \langle (I + Q)^nx, x^* \rangle` and
$`F(z) = \langle e^{zQ}x, x^* \rangle`. The Poisson average of $`w^nb_n` is $`e^{t(w-1)}F(tw)`; in
Lean the identities are stated without the factor $`e^{-t}`.

{blueprint_decl hasSum_poisson_identity}

{blueprint_decl exp_smul_one_add}

{blueprint_decl hasSum_poisson}

{blueprint_decl hasSum_poisson_complex}

{blueprint_decl poisson}

For (a), choose $`C \ge 0` with $`\operatorname{Re}(e^{in\theta}b_n) \le C` and put
$`u_n = C - \operatorname{Re}(e^{in\theta}b_n) \ge 0`. The Poisson averages of $`e^{-in\theta}u_n` and of
$`u_n` are computed by the identities above with $`w = 1, e^{i\theta}, e^{2i\theta}`. As $`u_n \ge 0`,
the modulus of the first average is at most the second, which gives the inequality below. Since
$`\theta \notin \pi\mathbb Z`, the factors $`e^{-t(1 - \cos\theta)}` and $`e^{-t(1 - \cos 2\theta)}` decay
exponentially, while $`F` has exponential type zero; so $`F` is bounded on $`[0, \infty)`. Part (b)
is the same argument with $`w = \pm 1`.

{blueprint_decl poisson_ineq_complex}

{blueprint_decl poisson_a}

{blueprint_decl poisson_ineq_real}

{blueprint_decl poisson_b}

The proof of (a) needs $`\theta \notin \pi\mathbb Z`. For $`\theta = 0` the factor
$`e^{-t(1 - \cos\theta)}` does not decay. For $`\theta = \pi` the term with $`\overline{b_n}`, which
appears because only the real part of $`e^{in\theta}b_n` is controlled, makes the inequality vacuous.
In the real case no conjugate term appears, and $`\theta = \pi` is allowed. This is why negative real
scalars can be treated on real spaces, and why positive real scalars are not covered at all.

# Super-fast nilpotent approximation

{blueprint_decl IsSAData}

{blueprint_decl SA}

{blueprint_decl IsSAData.properties}

Part (a) follows from $`\ell_j \ge \ell_j/d_j^2`. For (b), the telescoping identity
$`T^{d_j} = T^{d_j} - N_j^{d_j} = \sum_k T^k(T - N_j)N_j^{d_j - 1 - k}` gives
$`\|T^{d_j}\| \le d_jM^{d_j - 1}\|T - N_j\| \le d_jM^{d_j-1}e^{-M\ell_j}/\ell_j`, and hence
$`\|T^{d_j}\|^{1/d_j} \le 2\max\{1, M\}\exp(-M\ell_j/d_j) \to 0`. No monotonicity of the $`d_j` is
needed. For (c), the nilpotent operators $`cVN_jV^{-1}` work, with the constant $`|c|\kappa M` and the
numbers $`\ell_j/(|c|\kappa)`, where $`\kappa = \|V\|\|V^{-1}\|`.

{blueprint_decl IsSAData.lemma_a}

{blueprint_decl IsSAData.tendsto_N}

{blueprint_decl norm_pow_sub_pow_le}

{blueprint_decl IsSAData.norm_pow_le}

{blueprint_decl Quasinilpotent.of_forall_exists_pow_le}

{blueprint_decl SA.quasinilpotent}

{blueprint_decl SA.smul_conj}

A simpler condition, which involves only the powers of $`T`, is $`(\ast)`.

{blueprint_decl PowStar}

{blueprint_decl powStar_lemma}

Part (a) holds since $`r(T) = \inf_k \|T^k\|^{1/k}`. Part (b) follows from the estimate in the proof
of {bpref "lem:SA-qn"}[](b). For (c), $`\|W^d\| = (d!)^{-3}`, and $`(d/e)^d \le d! \le d^d` gives
$`d^2\|W^d\|^{1/d} \to 0` and $`\|W^d\|^{1/d} \ge d^{-3}`, which is incompatible with the exponential
decay forced by $`\mathrm{SA}`. The operator $`W` has non-trivial invariant subspaces; it only shows
that $`(\ast)` is weaker than super-fast approximation.

{blueprint_decl PowStar.frequently_lt}

{blueprint_decl PowStar.quasinilpotent}

{blueprint_decl PowStar.of_forall_exists}

{blueprint_decl SA.powStar}

{blueprint_decl norm_invCubeShift_pow}

{blueprint_decl powStar_invCubeShift}

{blueprint_decl not_sa_invCubeShift}

# Markov's inequality

{blueprint_decl markov}

The paper iterates A. A. Markov's inequality $`\max_{[-1,1]}|q'| \le m^2\max_{[-1,1]}|q|`
(Borwein and Erdélyi, _Polynomials and Polynomial Inequalities_, Theorem 5.1.8). The formalization
uses instead V. Markov's estimate at the endpoint of the interval, $`|P^{(k)}(1)| \le T_m^{(k)}(1)`
with the Chebyshev polynomial $`T_m`, which gives the bound $`m^{2k}` directly. The complex case
follows from the real one applied to $`\operatorname{Re}(\alpha p)` with $`|\alpha| = 1`.

{blueprint_decl abs_iterate_derivative_eval_one_le}

{blueprint_decl markov_real}

{blueprint_decl markov_of_bound}

{blueprint_decl prop_markov}

Put $`F(t) = \langle e^{t\omega T}x, x^* \rangle` and $`p_j(t) = \langle e^{t\omega N_j}x, x^* \rangle`, a
polynomial of degree less than $`d_j`. Since $`\|e^{zA} - e^{zB}\| \le |z|e^{M|z|}\|A - B\|` for
$`\|A\|, \|B\| \le M`, the definition of $`\mathrm{SA}` gives $`|F - p_j| \le \|x\|\|x^*\|` on
$`[0, \ell_j]`. If $`|F| \le C` on $`[0, \infty)`, Markov's inequality gives
$`|\langle N_j^kx, x^* \rangle| \le (C + \|x\|\|x^*\|)(2d_j^2/\ell_j)^k \to 0` for $`k \ge 1`, and
$`N_j \to T`. The paper obtains the exponential estimate from Duhamel's formula; the formalization
derives it from the power series and the telescoping estimate.

{blueprint_decl norm_exp_smul_sub_exp_smul_le}

{blueprint_decl apply_exp_smul_of_pow_eq_zero}

{blueprint_decl norm_le_of_taylor_bound}

{blueprint_decl prop_markov_star}

Under $`(\ast)`, put $`C = \max\{1, \|T\|\}` and $`a_d = \|T^d\|^{1/(2d)}`; along a sequence
$`d \to \infty` we have $`da_d \to 0`, and $`\|T^k\| \le (Ca_d)^k` for $`k \ge d`. On the interval
$`[0, L_d]` with $`L_d = d/(2eCa_d)`, the function $`F` differs from its Taylor polynomial $`p_d` of
degree less than $`d` by at most $`\|x\|\|x^*\|`, and Markov's inequality gives
$`|\langle T^kx, x^* \rangle| \le (C_0 + \|x\|\|x^*\|)(4eC\,da_d)^k \to 0`.

{blueprint_decl norm_apply_exp_sub_taylor_le}

# Proofs of Theorem B and Corollaries B1 and B2

The proof of {bpref "thm:B"}[]: $`T` is quasinilpotent by {bpref "lem:SA-qn"}[](b), respectively
{bpref "lem:star"}[](a). If $`F_{x,x^*}` is bounded on $`\{z_0 + t\omega : t \ge 0\}`, put
$`x' = e^{z_0T}x \ne 0`. Then {bpref "prop:markov"}[], respectively {bpref "prop:markov-star"}[],
gives $`\langle T^kx', x^* \rangle = 0` for $`k \ge 1`. The closed span of $`\{T^kx' : k \ge 1\}` is
invariant and contained in $`\ker x^* \ne X`, so it is $`\{0\}`, and $`Tx' = 0`. Then $`\ker T` is a
non-zero invariant subspace, so $`T = 0`, which is impossible as $`\operatorname{Lat}(0)` is not
trivial when $`\dim X \ge 2`.

{blueprint_decl Quasinilpotent.smul}

The proof of {bpref "cor:B1"}[]: write $`\lambda = \rho e^{i\theta}` with $`\rho \ge 1` and
$`\theta \notin \pi\mathbb Z`, and $`Q = wT`. A non-trivial closed invariant convex set of
$`S = \lambda(I + Q)` gives, by {bpref "lem:convex-basic"}[], non-zero $`x, x^*` and $`C \ge 0` with
$`\operatorname{Re}(e^{in\theta}b_n) \le C\rho^{-n} \le C`. By {bpref "lem:poisson"}[](a),
$`F_{x,x^*}` is bounded on the half-line $`\{tw/|w| : t \ge 0\}`, contrary to Theorem B. The adjoint
is handled by {bpref "lem:necessary"}[](c).

{blueprint_decl corB1_condIII}

{blueprint_decl corB1}

{blueprint_decl corB1_adj}

{blueprint_decl corB1_adjoint}

The proof of {bpref "cor:B2"}[] is the same, with {bpref "lem:poisson"}[](b).

{blueprint_decl corB2_condIII}

# Orbit hulls on the unit circle

The argument does not need the lattice of $`T` to be trivial. Without this assumption it determines
the closed convex hulls of the orbits.

{blueprint_decl powHull}

{blueprint_decl powHull_exp_of_irrational}

{blueprint_decl powHull_of_pow_eq_one}

{blueprint_decl powHull_neg_one}

{blueprint_decl orbitTail}

{blueprint_decl orbit_hull_theorem}

{blueprint_decl orbit_hull}

The right-hand side $`R_x = D_\lambda x + Y_x` is closed and convex, and $`S^nx \in \lambda^nx + Y_x`
by the binomial formula. Conversely, if $`v = cx + y \in R_x` is separated from the orbit by
$`\varphi = \operatorname{Re} x^*` with $`\varphi(v) > \sup_n \varphi(S^nx)`, then
{bpref "lem:poisson"}[] and {bpref "prop:markov"}[] or {bpref "prop:markov-star"}[] give
$`\langle T^kx, x^* \rangle = 0` for $`k \ge 1`. So $`\varphi` vanishes on $`Y_x` and
$`\varphi(S^nx) = \varphi(\lambda^nx)`, whence $`\varphi(v) = \varphi(cx) \le \sup_n
\varphi(\lambda^nx)`, a contradiction.

{blueprint_decl closedConvexHull_orbit_eq}

{blueprint_decl vanish_of_bddAbove_complex}

{blueprint_decl orbit_hull_complex}

{blueprint_decl vanish_of_bddAbove_real}

{blueprint_decl orbit_hull_real}

The operator-norm assertion is the first one for the left multiplication $`L_T` on $`\mathcal B(X)`
and the vector $`I`.

{blueprint_decl SA.lmul}

{blueprint_decl PowStar.lmul}

{blueprint_decl orbit_hull_norm_complex}

{blueprint_decl orbit_hull_norm_real}

If $`\dim X \ge 2` and $`\operatorname{Lat}(T)` is trivial, then $`Y_x = X` for every $`x \ne 0`, and
the theorem gives again Corollaries B1 and B2 on the unit circle.

{blueprint_decl orbitTail_eq_top}

{blueprint_decl condII_of_orbit_hull_complex}

{blueprint_decl condII_of_orbit_hull_real}
