import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Statement
import Solution

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "Introduction" =>
%%%
htmlSplit := .never
%%%

# The problem

Let $`X` be a separable infinite-dimensional complex Banach space and $`T` a bounded linear operator
on $`X`. A closed set $`C \subseteq X` is _invariant_ if $`T(C) \subseteq C`, and _non-trivial_ if
$`C \notin \{\emptyset, \{0\}, X\}`. The _invariant subspace problem_ asks whether every $`T` has a
non-trivial closed invariant linear subspace; the _invariant subset problem_ asks the same for closed
invariant sets. The closure of the orbit $`\operatorname{Orb}(T,x) = \{T^nx : n \ge 0\}` is the
smallest closed invariant set containing $`x`. Hence $`T` has no non-trivial closed invariant subset
if and only if every non-zero vector is _hypercyclic_, that is, has a dense orbit, and $`T` has no
non-trivial closed invariant subspace if and only if every non-zero vector is _cyclic_, that is, the
linear span of its orbit is dense.

For Banach spaces both problems have negative answers. Enflo {citep Enf87}[] and Read
{citep Rea84 Rea85}[] constructed operators without non-trivial closed invariant subspaces, and
Read {citep Rea88}[] constructed an operator on $`\ell^1` for which every non-zero vector is
hypercyclic. Grivaux and Roginskaya {citep GR14}[] gave a unified treatment of the
constructions of Read's type; see also {citet GR20}[]. These constructions use the
geometry of $`\ell^1`-like or non-reflexive spaces in an essential way. On Hilbert space, a
counterexample to the invariant subspace problem was given in {citet ISP26}[], together with a
formalization in Lean.

The statements of the formalization are in the file `Statement.lean`, which imports only Mathlib,
so that they can be read independently of the proof. Throughout, $`\ell^2 = \ell^2(\mathbb N, \mathbb C)`.

:::definition "Statement.AllHypercyclic" (lean := "Statement.AllHypercyclic")
There is a bounded linear operator $`T` on $`\ell^2` such that the orbit of every non-zero vector is
dense.
:::

:::definition "Statement.OnL2" (lean := "Statement.OnL2")
There is a bounded linear operator $`T` on $`\ell^2` whose only closed invariant subsets are
$`\emptyset`, $`\{0\}` and $`\ell^2`.
:::

# Result

{blueprint_decl Hyp.exists_all_hypercyclic}

{blueprint_decl Hyp.exists_no_invariant_subset}

The second theorem follows from the first by {bpref "Hyp.no_invariant_subset_of"}[]: if a closed
invariant set $`C` contains some $`x \ne 0`, then
$`C \supseteq \overline{\operatorname{Orb}}(T,x) = \ell^2`; otherwise $`C \subseteq \{0\}`. Since a
closed subspace is a closed set, $`T` has no non-trivial closed invariant subspace either, so the
main theorem strengthens the main theorem of {citet ISP26}[]. The operator satisfies
$`\|T\| \le 3`; a hypercyclic operator cannot be a contraction, because a contraction leaves every
closed ball centred at $`0` invariant.

The file `Solution.lean` proves the two statements of `Statement.lean` from these two theorems.

{blueprint_decl Solution.allHypercyclic}

{blueprint_decl Solution.onL2}

# Status of the proof

The proof was found and written by an AI system (Claude, Anthropic), working with a proof assistant,
at the request of a user who suggested combining the ideas of {citet ISP26}[] and
{citet Rea88}[]. Every statement in this blueprint is attached to a declaration of the Lean
development, which compiles without `sorry` and uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`. The informal statements and the prose of this blueprint are an account of the
mathematics behind the formal proof; neither they nor the formal development have been reviewed by a
human expert.

# Idea of the proof

The proof has three parts.

_A criterion_ (chapter "The hypercyclicity criterion"). If the space is infinite-dimensional, every
non-zero vector is cyclic for $`T`, and $`Tq(T)x \in \overline{\operatorname{Orb}}(T,x)` for all $`x`
and all polynomials $`q`, then every non-zero vector is hypercyclic ({bpref "Hyp.dense_orbit_of"}[]):
for $`x \ne 0` also $`Tx \ne 0`, and the vectors $`q(T)Tx` are dense by cyclicity of $`Tx`. This
reduces hypercyclicity to cyclicity plus the statement that the operators $`N(T)` with $`N(0) = 0`
are, on each vector, limits of _powers_ of $`T`, with norms bounded in terms of $`N`. Conditions of this kind are at the heart of Read's construction
{citep Rea88}[] and of its analysis in {citet GR14}[].

_A tower_ (chapters "Generalized towers" and "From a tower to the operator"). As in
{citet ISP26}[], $`T` is the limit of nilpotent operators $`T_n` with cyclic vectors on
finite-dimensional spaces $`K_0 \subset K_1 \subset \cdots`, and cyclicity of every non-zero vector is
proved by contradiction from two properties of the steps, _Reach_ and _Split_. The operators of
{citet ISP26}[] are contractions, so a tower with growth is needed, and the argument of
{citet ISP26}[], which uses contractivity to control polynomials of $`T` on the far part of the
space, has to be reorganised. The class of admissible polynomials $`q(T_n)` at level $`n` now carries
a bound $`\theta_n` on the $`\ell^1` norm of the coefficients of $`q`, and each step is required to
control all polynomials of degree less than $`\dim K_n` in terms of that $`\ell^1` norm. The steps
come in three kinds, in periodic order: a two-ended step that provides Reach, a two-ended step that
makes $`\theta_n` very small, and a one-ended _conversion step_, in which a power $`T_{n+1}^{c}` of
norm at most $`\|N_n(T_n)\| + 2` acts on $`K_n` as $`N_n(T_n)` up to a small error, where the
polynomials $`N_n` with $`N_n(0) = 0` run through a dense sequence.

_The steps_ (chapters "Row systems" to "The recursion"). Both kinds of step are instances of one
finite-dimensional construction, a _row system_. The new space is $`\mathbb C^{R \times \pi}`, the
new operator $`S` is a nilpotent shift along an explicitly prescribed basis (the _chain_), and the
chain is designed so that $`S` is a tiny perturbation of the direct sum of copies of the old operator
and of weighted shifts with weights between $`1` and $`2^{1/d}`, while $`S^\pi` maps each row to the
next one. The freedom in prescribing how the chain vectors of a row are expressed through those of
the previous row gives $`S^\pi` the required form.

# Notation

Inner products are linear in the second variable. Operator norms are denoted $`\|\cdot\|`. For a
polynomial we write:

:::definition "IspMinimal.l1" (lean := "IspMinimal.l1")
For a polynomial $`p = \sum_k p_kX^k \in \mathbb C[X]`, the $`\ell^1` norm of its coefficients is
$`\|p\|_1 = \sum_k |p_k|`.
:::

:::definition "IspMinimal.IsBlock" (lean := "IspMinimal.IsBlock")
A _block_ of size $`d \ge 1` is a pair $`(K, t)` of a $`d`-dimensional complex Hilbert space $`K` and
a nilpotent operator $`t` on $`K` with a cyclic vector $`e`; thus $`e, te, \dots, t^{d-1}e` is a basis
of $`K` and $`t^d = 0`. In Lean, $`t` has a cyclic vector whose annihilating ideal is generated by
$`X^d`.
:::

:::definition "IspMinimal.Alg2" (lean := "IspMinimal.Alg2")
For an operator $`t`, the set $`t^2\mathbb C[t]` of the operators $`q(t)` with $`X^2 \mid q`.
:::

These three notions come from the formalization of {citet ISP26}[] (the directory `Minimal/`),
which the present development includes and builds on.
