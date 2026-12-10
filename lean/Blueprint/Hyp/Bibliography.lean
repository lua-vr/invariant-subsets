import Blueprint.Bibliography

/-! The references cited only by the Hyp blueprint. -/

open Verso.Genre Manual Informal Bibliography

@[bib "Enf87"]
def enflo1987 : Citable := .article
  { title := inlines!"On the invariant subspace problem for Banach spaces"
  , authors := #[inlines!"P. Enflo"]
  , journal := inlines!"Acta Mathematica"
  , year := 1987
  , month := none
  , volume := inlines!"158"
  , number := .empty
  , pages := some (213, 313)
  }

@[bib "GR14"]
def grivauxRoginskaya2014 : Citable := .article
  { title := inlines!"A general approach to Read's type constructions of operators without \
      non-trivial invariant closed subspaces"
  , authors := #[inlines!"S. Grivaux", inlines!"M. Roginskaya"]
  , journal := inlines!"Proceedings of the London Mathematical Society (3)"
  , year := 2014
  , month := none
  , volume := inlines!"109"
  , number := .empty
  , url := some "https://arxiv.org/abs/1301.6143"
  }

@[bib "GR20"]
def grivauxRoginskaya2020 : Citable := .arXiv
  { title := inlines!"On the Hypercyclicity Criterion for operators of Read's type"
  , authors := #[inlines!"S. Grivaux", inlines!"M. Roginskaya"]
  , year := 2019
  , id := "1908.06712"
  }

@[bib "Rea84"]
def read1984 : Citable := .article
  { title := inlines!"A solution to the invariant subspace problem"
  , authors := #[inlines!"C. J. Read"]
  , journal := inlines!"Bulletin of the London Mathematical Society"
  , year := 1984
  , month := none
  , volume := inlines!"16"
  , number := .empty
  , pages := some (337, 401)
  }

@[bib "Rea85"]
def read1985 : Citable := .article
  { title := inlines!"A solution to the invariant subspace problem on the space ℓ₁"
  , authors := #[inlines!"C. J. Read"]
  , journal := inlines!"Bulletin of the London Mathematical Society"
  , year := 1985
  , month := none
  , volume := inlines!"17"
  , number := .empty
  , pages := some (305, 317)
  }
