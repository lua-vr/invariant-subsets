import Blueprint.Bibliography.HypSubset
import Blueprint.Bibliography.ConvexSubset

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
