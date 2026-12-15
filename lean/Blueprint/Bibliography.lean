import VersoManual.Bibliography
import VersoBlueprint.Cite

/-!
The references cited by both blueprints. Each blueprint's bibliography page lists every `@[bib]`
entry its `Index` module imports, so the others are in each blueprint's own `Bibliography.lean`.
-/

open Verso.Genre Manual Informal Bibliography

@[bib "Bad26a"]
def badea2026a : Citable := .article
  { title := inlines!"A Hilbert space operator without non-trivial closed invariant subspaces: \
      the coupled-block construction explained"
  , authors := #[inlines!"C. Badea"]
  , journal := inlines!"Hexagon preprint 2612.00458v1"
  , year := 2026
  , month := none
  , volume := .empty
  , number := .empty
  , url := some "https://hexagonmath.org/2612.00458v1"
  }

@[bib "Bad26b"]
def badea2026b : Citable := .arXiv
  { title := inlines!"Quasinilpotent and quasidiagonal operators without invariant subspaces on \
      real and complex Hilbert spaces"
  , authors := #[inlines!"C. Badea"]
  , year := 2026
  , id := "2612.11974"
  }

@[bib "Cla26"]
def claude2026 : Citable := .article
  { title := inlines!"A counterexample to the invariant subspace problem on ℓ²"
  , authors := #[inlines!"Claude (Anthropic)"]
  , journal := inlines!"Hexagon preprint 2612.00240v1"
  , year := 2026
  , month := none
  , volume := .empty
  , number := .empty
  , url := some "https://hexagonmath.org/2612.00240v1"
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

@[bib "Rei26"]
def reis2026 : Citable := .article
  { title := inlines!"A bounded operator on ℓ² with no non-trivial closed invariant subset"
  , authors := #[inlines!"L. Viana Reis"]
  , journal := inlines!"Palomar Registry, record PALOMAR-2026-12-05-000022"
  , year := 2026
  , month := none
  , volume := .empty
  , number := .empty
  , url := some "https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000022&version=1"
  }
