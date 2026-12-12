import Blueprint.Bibliography.HypSubset

/-! The references cited only by the Hyp blueprint. -/

open Verso.Genre Manual Informal Bibliography

@[bib "GR20"]
def grivauxRoginskaya2020 : Citable := .arXiv
  { title := inlines!"On the Hypercyclicity Criterion for operators of Read's type"
  , authors := #[inlines!"S. Grivaux", inlines!"M. Roginskaya"]
  , year := 2019
  , id := "1908.06712"
  }
