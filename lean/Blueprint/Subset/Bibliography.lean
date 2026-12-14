import Blueprint.Bibliography

/-! The references cited only by the Subset blueprint. -/

open Verso.Genre Manual Informal Bibliography

@[bib "AM04"]
def ambrozieMuller2004 : Citable := .article
  { title := inlines!"Invariant subspaces for polynomially bounded operators"
  , authors := #[inlines!"C. Ambrozie", inlines!"V. Müller"]
  , journal := inlines!"Journal of Functional Analysis"
  , year := 2004
  , month := none
  , volume := inlines!"213"
  , number := .empty
  , pages := some (321, 345)
  , url := some "https://doi.org/10.1016/j.jfa.2003.12.004"
  }

@[bib "BCP88"]
def brownChevreauPearcy1988 : Citable := .article
  { title := inlines!"On the structure of contraction operators. II"
  , authors := #[inlines!"S. W. Brown", inlines!"B. Chevreau", inlines!"C. Pearcy"]
  , journal := inlines!"Journal of Functional Analysis"
  , year := 1988
  , month := none
  , volume := inlines!"76"
  , number := .empty
  , pages := some (30, 55)
  , url := some "https://doi.org/10.1016/0022-1236(88)90047-X"
  }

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

@[bib "GR08"]
def grivauxRoginskaya2008 : Citable := .article
  { title := inlines!"On Read's type operators on Hilbert spaces"
  , authors := #[inlines!"S. Grivaux", inlines!"M. Roginskaya"]
  , journal := inlines!"International Mathematics Research Notices IMRN"
  , year := 2008
  , month := none
  , volume := .empty
  , number := .empty
  , url := some "https://doi.org/10.1093/imrn/rnn083"
  }

@[bib "GR13"]
def grivauxRoginskaya2013 : Citable := .article
  { title := inlines!"An example of a minimal action of the free semi-group 𝔽₂⁺ on the Hilbert space"
  , authors := #[inlines!"S. Grivaux", inlines!"M. Roginskaya"]
  , journal := inlines!"Mathematical Research Letters"
  , year := 2013
  , month := none
  , volume := inlines!"20"
  , number := .empty
  , pages := some (695, 704)
  , url := some "https://arxiv.org/abs/1301.6144"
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

@[bib "Her91"]
def herrero1991 : Citable := .article
  { title := inlines!"Limits of hypercyclic and supercyclic operators"
  , authors := #[inlines!"D. A. Herrero"]
  , journal := inlines!"Journal of Functional Analysis"
  , year := 1991
  , month := none
  , volume := inlines!"99"
  , number := .empty
  , pages := some (179, 190)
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

@[bib "Sal91"]
def salas1991 : Citable := .article
  { title := inlines!"A hypercyclic operator whose adjoint is also hypercyclic"
  , authors := #[inlines!"H. Salas"]
  , journal := inlines!"Proceedings of the American Mathematical Society"
  , year := 1991
  , month := none
  , volume := inlines!"112"
  , number := .empty
  , pages := some (765, 770)
  }
