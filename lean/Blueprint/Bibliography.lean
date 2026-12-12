import VersoManual.Bibliography
import VersoBlueprint.Cite

/-!
The references cited by all blueprints. Each blueprint's bibliography page lists every `@[bib]`
entry its `Index` module imports, so the references shared by two blueprints are in
`Blueprint/Bibliography/`, and the others in each blueprint's own `Bibliography.lean`.
-/

open Verso.Genre Manual Informal Bibliography

@[bib "ISP26"]
def isp2026 : Citable := .article
  { title := inlines!"A counterexample to the invariant subspace problem on ℓ², with a Lean \
      formalization"
  , authors := #[inlines!"Claude (Anthropic)"]
  , journal := inlines!"GitHub repository anthropics/formal-math, directory isp-hilbert-spaces"
  , year := 2026
  , month := none
  , volume := .empty
  , number := .empty
  , url := some "https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces"
  }

@[bib "Rea88"]
def read1988 : Citable := .article
  { title := inlines!"The invariant subspace problem for a class of Banach spaces, 2: \
      hypercyclic operators"
  , authors := #[inlines!"C. J. Read"]
  , journal := inlines!"Israel Journal of Mathematics"
  , year := 1988
  , month := none
  , volume := inlines!"63"
  , number := .empty
  , pages := some (1, 40)
  }
