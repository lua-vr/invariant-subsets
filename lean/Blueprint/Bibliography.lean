import VersoManual.Bibliography
import VersoBlueprint.Cite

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
