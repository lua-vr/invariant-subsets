import VersoManual
import VersoBlueprint
import Blueprint.Commands
import Blueprint.Hyp.Bibliography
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
its orbit. A closed set mapped into itself by $`T` contains the orbit closure of each of its points.
Since $`T` is continuous and maps $`\operatorname{Orb}(T,x)` into itself, it maps
$`\overline{\operatorname{Orb}}(T,x)` into itself, and therefore:

{blueprint_decl Hyp.closure_orbit_subset_of_mem_closure}

{blueprint_decl Hyp.orbitMonoid}

Since $`p \mapsto p(T)` is multiplicative, the polynomials $`p` with $`p(T) \in \mathcal A` form a
submonoid of $`\mathbb C[X]`. By the second hypothesis of the criterion it contains
$`\alpha + \beta X` whenever $`|\alpha| + |\beta| \le 2`. Choosing $`n` with
$`|\alpha| + |\beta| < 2^n` and writing
$`\alpha + \beta X = 2^n (2^{-n}\alpha + 2^{-n}\beta X)` shows that it contains every polynomial of
degree at most $`1`. Since $`\mathbb C` is algebraically closed, these generate $`\mathbb C[X]` as a
monoid; in Mathlib this is the definition of `Polynomial.Splits`.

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
