import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Bibliography
import Hyp.Criterion

open Verso.Genre Informal

set_option verso.blueprint.foldCodeBlocks true

#doc (Manual) "The hypercyclicity criterion" =>
%%%
htmlSplit := .never
%%%

Throughout this chapter $`T` is a bounded operator on a complex Hilbert space $`H`.

{blueprint_decl Hyp.orbit}

The proof of the criterion considers the set of operators that map every vector into the closure of
its orbit. Since each $`T^n` is continuous and maps $`\operatorname{Orb}(T,x)` into itself, the
closure of the orbit of a point of $`\overline{\operatorname{Orb}}(T,x)` stays inside
$`\overline{\operatorname{Orb}}(T,x)`:

{blueprint_decl Hyp.closure_orbit_subset_of_mem_closure}

{blueprint_decl Hyp.orbitMonoid}

The second hypothesis of the criterion places all operators $`\alpha + \beta T` with
$`|\alpha| + |\beta| \le 2` in $`\mathcal A`. Taking $`\beta = 0` gives all constants of modulus at
most $`2`, and since every $`c \in \mathbb C` is a product of such constants, all constants lie in
$`\mathcal A`. For $`\lambda \in \mathbb C` with $`|\lambda| \le 1` the operator $`T - \lambda` lies in
$`\mathcal A` directly; for $`|\lambda| > 1`, the operator $`\lambda^{-1}T - 1` lies in $`\mathcal A`,
and multiplying by the constant $`\lambda` gives $`T - \lambda`. Every non-zero polynomial is a
constant times a product of factors $`X - \lambda`.

{blueprint_decl Hyp.aeval_mem_orbitMonoid}

Now let $`x \ne 0`. The closed set $`\overline{\operatorname{Orb}}(T,x)` contains the linear subspace
$`\{p(T)x : p \in \mathbb C[X]\}`, hence its closure $`M`. If $`M \ne H`, there is a non-zero $`y`
orthogonal to $`M`, which contradicts the first hypothesis. This proves the criterion.

{blueprint_decl Hyp.dense_orbit_of}

The criterion involves constants $`\alpha` of modulus larger than $`1`, and this is necessary: if
$`\|T\| \le 1`, then every closed ball centred at $`0` is invariant, and more generally a
hypercyclic operator has unbounded powers. Conditions of the form "$`\alpha + \beta T` is a strong
limit of powers of $`T` of bounded norm" are central in Read's construction {citep Rea88}[] and in its
analysis by {citet GR14}[].

Finally, hypercyclicity of every non-zero vector is the absence of non-trivial closed invariant
subsets.

{blueprint_decl Hyp.no_invariant_subset_of}
