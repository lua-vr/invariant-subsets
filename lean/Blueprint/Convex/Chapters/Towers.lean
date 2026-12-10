import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Convex.Bibliography
import Convex.TheoremC
import Convex.TowerRealConstruction

open Verso.Genre Informal
open ConvexISP ConvexISP.Tower

set_option verso.blueprint.foldCodeBlocks true

-- TODO: once `Convex/TheoremC.lean` builds past its `#exit`, write `{bpref "thm:C"}[]` for
-- "Theorem C", and place `two_le_rank` and `thmC_a` after the proof of (a), and
-- `RealStr.two_le_rank_HR`, `thmC_b` and `thmC_b_iff` after the proof of (b).

#doc (Manual) "Towers with super-decay" =>
%%%
htmlSplit := .never
%%%

This chapter recalls the towers of the coupled-block construction, following {citet Bad26a}[] and
{citet Bad26b}[], states which of their properties are used, shows that the limit operators of
towers satisfying (T6) belong to $`\mathrm{SA}(H)`, and proves Theorem C.

# Blocks and slots

A _block_ is a pair $`(K, t)` of a complex Hilbert space $`K` of finite dimension $`d \ge 1` and a
nilpotent operator $`t` on $`K` with a cyclic vector; then $`t^d = 0`. In Lean blocks are those of the
development `Minimal/` of {citet ISP26}[]. We put $`\mathcal I(t) = \{t^2p(t) : p \in \mathbb C[z]\}`
and $`\mathcal I_1(t) = \{A \in \mathcal I(t) : \|A\| \le 1\}`. Every $`A \in \mathcal I(t)` is
$`q_A(t)` for a unique polynomial $`q_A(z) = \sum_{j=2}^{d-1} a_jz^j`, and the coefficient bound of the
block is finite because $`\mathcal I(t)` is finite-dimensional.

{blueprint_decl Lset}

{blueprint_decl L}

For $`D \ge 3`, the orthogonal sum $`K^D` of $`D` copies of $`K` consists of the vectors
$`(v_0, \dots, v_{D-1})`; the $`s`th copy is _slot_ $`s`. Let $`\iota_-` and $`\iota_+` be the
inclusions of $`K` as the first and the last slot.

{blueprint_decl slotLift}

{blueprint_decl slotι}

{blueprint_decl slotLift_slotι}

{blueprint_decl slotVm}

{blueprint_decl slotVp}

{blueprint_decl slotSep}

# Towers and the limit operator

{blueprint_decl Tower}

Here $`\tau_n` bounds the perturbation made at level $`n`, $`\mu_n` is a _Reach constant_ of the block
$`(K_n, t_n)`, and $`\Gamma_n` bounds the error of Split at level $`n`. Besides the condition (T5) of
fast towers we use the condition (T6).

{blueprint_decl T5}

{blueprint_decl T6}

{blueprint_decl three_pow_le_d}

The maps $`\iota` give isometries $`K_{n-1} \to K_n`, and the limit space $`H` is the completion of
$`\bigcup_n K_n`. For $`A \in \mathcal B(K_n)` the operators $`A \otimes I_{D_{n+1}} \otimes \cdots
\otimes I_{D_m}` on $`K_m` are compatible with the inclusions and define the _amplification_
$`\widehat A` on $`H`.

{blueprint_decl exists_hat}

{blueprint_decl hat}

{blueprint_decl hat_amp1}

By (T1), $`\|\widehat t_{n+1} - \widehat t_n\| \le \tau_{n+1}`, and $`\sum_{m > n}\tau_m \le
2\tau_{n+1}`. Hence the operators $`\widehat t_n` converge in norm to the _limit operator_ $`T`.

{blueprint_decl norm_hat_succ_sub_le}

{blueprint_decl limitOp}

{blueprint_decl limitOp_estimates}

{blueprint_decl tower_theorem}

The first assertion uses only (T1)–(T4); in Lean it is the main theorem of `Minimal/`. The second
follows from the estimates above and (T5):
$`\|T^{d_n}\| = \|T^{d_n} - \widehat t_n^{\,d_n}\| \le d_n\|T - \widehat t_n\| \le 2^{-nd_n}`.

{blueprint_decl no_invariant_subspace}

{blueprint_decl thm_tower}

{blueprint_decl thm_tower_fast}

# The step and the order of choices

Towers are constructed inductively by the following perturbation step; in {citet Bad26a}[] its
properties are contained in Proposition 5.1 and Step 1 of its proof, and in {citet Bad26b}[] in
Proposition 3.2. The integer $`D`, the operator $`R` and the bound in Split do not depend on
$`\varepsilon`; only the block $`S_\varepsilon` and the Reach constant $`\mu(\varepsilon)` do.

{blueprint_decl step}

{blueprint_decl Seps}

{blueprint_decl IsStep'}

{blueprint_decl IsStep}

The complex step is formalized with the constant $`c_{\mathrm{step}} = 24` of `Minimal/`. The
statements with the constants $`18` of {citet Bad26a}[] and $`7` of the real companion step of
{citet Bad26b}[] are cited, not formalized. The value of $`c_{\mathrm{step}}` plays no role: only
$`c_{\mathrm{step}} \ge 2` is used.

{blueprint_decl prop_step'}

{blueprint_decl prop_step}

{blueprint_decl prop_step_Exp}

{blueprint_decl prop_step_real}

{blueprint_decl construction}

Suppose that the tower has been constructed up to level $`n`. One chooses $`\tau_{n+1} > 0` below
$`b_n`, below $`\frac12\tau_n` (or $`\frac12(1 - \|t_0\|)` if $`n = 0`), and so small that
$`c_{\mathrm{step}}L(t_n)\tau_{n+1} \le 2^{-n-3}\min_{1 \le m \le n}\mu_m`. These are finitely many
positive bounds which depend only on the tower up to level $`n`. The step then gives $`D_{n+1}` and
$`R`; one chooses any admissible $`\varepsilon_{n+1}` and puts $`t_{n+1} = S_{\varepsilon_{n+1}}`,
$`\mu_{n+1} = \mu(\varepsilon_{n+1})` and $`\Gamma_{n+1} = c_{\mathrm{step}}L(t_n)\tau_{n+1}`. The
quantities which depend on $`\varepsilon_{n+1}` enter only into the bounds for
$`\tau_{n+2}, \tau_{n+3}, \dots`, which are chosen afterwards. For the last assertion one takes
$`b_n = \min\{2^{-nd_n}/(2d_n), \exp(-2n\,d_n^2)\}`.

{blueprint_decl HasStep}

{blueprint_decl lem_construction}

{blueprint_decl bT56}

{blueprint_decl exists_tower_T5_T6}

{blueprint_decl HasStepReal}

{blueprint_decl lem_construction_real}

{blueprint_decl exists_real_tower_T5_T6}

# Real towers

A block is _real_ if $`K = K_\mathbb R \oplus iK_\mathbb R` for a real Hilbert space $`K_\mathbb R` and
$`t` maps $`K_\mathbb R` into itself. In a real tower the closure $`H_\mathbb R` of
$`\bigcup_n K_{n,\mathbb R}` satisfies $`H = H_\mathbb R \oplus iH_\mathbb R`, and $`T` maps
$`H_\mathbb R` into itself.

{blueprint_decl IsRealForm}

{blueprint_decl cxToE}

{blueprint_decl restrictR}

{blueprint_decl norm_restrictR_le}

{blueprint_decl RealStr}

{blueprint_decl RealStr.HR}

{blueprint_decl RealStr.hat_mem}

{blueprint_decl RealStr.limitOp_mem}

{blueprint_decl RealStr.limitOpR}

{blueprint_decl RealStr.hatR}

{blueprint_decl QtrivR}

{blueprint_decl ltriv_of_ltriv_complexify}

# Super-fast approximation

{blueprint_decl tower_SA}

By the estimates for the limit operator and (T6),
$$`\ell_ne^{\ell_n}\|T - \widehat t_n\| \le 2n\,d_n^2e^{nd_n^2}e^{-2nd_n^2} \le \frac2e < 1 \qquad (n \ge 1),`
and $`\ell_n/d_n^2 = n \to \infty`; also $`\|T\| \le 1`, $`\|\widehat t_n\| \le 1` and
$`\widehat t_n^{\,d_n} = 0`. In a real tower, restriction to $`H_\mathbb R` does not increase norms,
so the same estimates hold for the restrictions.

{blueprint_decl ell}

{blueprint_decl ell_mul_exp_mul_norm_le}

{blueprint_decl isSAData}

{blueprint_decl prop_tower_SA}

{blueprint_decl prop_tower_quasinilpotent}

{blueprint_decl prop_tower_Ltriv}

{blueprint_decl RealStr.isSAData}

{blueprint_decl RealStr.prop_tower_SA}

{blueprint_decl RealStr.prop_tower_Qtriv}

Condition (T6) implies (T5) for $`n \ge 1`, so (T5) need not be assumed separately in Theorem C.

{blueprint_decl T6_imp_T5}

# Proof of Theorem C

For (a), {bpref "prop:tower-SA"}[] gives $`T \in \mathrm{SA}(H)` with trivial lattice, and as
$`\dim H \ge 2` and $`H` is reflexive, {bpref "cor:B1"}[] applies.

For (b), $`T_\mathbb R \in \mathrm{SA}(H_\mathbb R) \cap \mathcal Q_{\mathrm{triv}}(H_\mathbb R)`, and
the lattice of $`T_\mathbb R` is trivial since the complexification of a closed invariant subspace of
$`T_\mathbb R` is a closed invariant subspace of $`T`; so {bpref "cor:B2"}[] applies. For the last
assertion, let $`w \in \mathbb R \setminus \{0\}`. If $`\lambda \notin \mathbb R` and
$`|\lambda| \ge 1`, apply (a). If $`|\lambda| < 1`, then $`r(\lambda(I + wT)) < 1`, and
{bpref "lem:necessary"}[](b) applies. If $`\lambda \in \mathbb R`, then $`\lambda(I + wT)` maps
$`H_\mathbb R` into itself, and $`H_\mathbb R` is a non-trivial closed invariant convex set
({bpref "rem:realification"}[]).

{blueprint_decl not_ctriv_of_norm_lt_one}

{blueprint_decl realStr_nontrivial_invariant}

Operators to which Theorem B applies can also be obtained directly from Theorem A of {citet Bad26b}[],
which provides, within any prescribed distance of an amplified nilpotent matrix, operators
$`T \in \mathcal Q_{\mathrm{triv}}` with $`\|T^{d_n}\| \le e^{-d_n^2}` along a sequence $`d_n`; these
satisfy $`(\ast)`. This remark is not formalized.
