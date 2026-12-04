/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Positivity.AmpleModulo
public import PaperLib.Geometry.Euclidean.RationalDistance.UnitCircle

import PaperLib.Meta.Megatheorem

/-!
# Ascher--Braune--Turchet Conditional Uniformity Pillar for Planar Rational-Distance Sets

This module declares the canonical missing-pillar `megatheorem` for the conditional uniformity
statement of Ascher, Braune, and Turchet (*Bull. Lond. Math. Soc.* **52**(6), 2020, Theorem 1.4)
on large finite planar rational-distance point sets under the Bombieri--Lang Conjecture
(`PaperLib.AlgebraicGeometry.BombieriLangConjecture`), proves its `@[megatheorem_corollary]`
threshold-strengthening, general-position, concyclicity, and Erdős--Ulam consequences, and records
unconditional base-case and hypothesis/branch sharpness results under standard Lean axioms.

## Main results

* `PaperLib.EuclideanGeometry.ascherBrauneTurchet_uniform_rationalDistance`: the canonical
  `megatheorem` stating that under `PaperLib.AlgebraicGeometry.BombieriLangConjecture`, there
  exists `N ≥ 1` such that every finite rational-distance set `S ⊆ ℝ²` with `N ≤ S.card` has
  either all but at most `4` points collinear or all but at most `3` points cospherical.
* `PaperLib.EuclideanGeometry.ascherBrauneTurchet_uniform_rationalDistance_ge`:
  `@[megatheorem_corollary]` arbitrary-threshold strengthening producing `N ≥ M` for any
  prescribed `M : ℕ`.
* `PaperLib.EuclideanGeometry.ascherBrauneTurchet_not_inLineCircleGeneralPosition`:
  `@[megatheorem_corollary]` uniform failure of
  `PaperLib.EuclideanGeometry.InLineCircleGeneralPosition` for finite planar rational-distance
  sets of cardinality at least `N ≥ 7`.
* `PaperLib.EuclideanGeometry.ascherBrauneTurchet_cospherical_of_no_three_collinear`:
  `@[megatheorem_corollary]` concyclicity of all but at most `3` points for sufficiently large
  finite planar rational-distance sets with no three distinct collinear points.
* `PaperLib.EuclideanGeometry.erdosUlamConjecture_of_bombieriLangConjecture`,
  `PaperLib.EuclideanGeometry.erdosUlamConjecture_of_strongBombieriLangConjecture`:
  `@[megatheorem_corollary]` conditional derivations of
  `PaperLib.EuclideanGeometry.ErdosUlamConjecture` from
  `PaperLib.AlgebraicGeometry.BombieriLangConjecture` and
  `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture`.
* Unconditional base case in `PaperLib.EuclideanGeometry`:
  `exists_collinear_sdiff_le_four_or_cospherical_sdiff_le_three_of_card_le_six`:
  unconditional `S.card ≤ 6` base case of the dichotomy under standard Lean axioms.
* `PaperLib.EuclideanGeometry.not_uniform_collinear_or_cospherical_without_rationalDistance`,
  `PaperLib.EuclideanGeometry.not_uniform_cospherical_of_isRationalDistanceSet`,
  `PaperLib.EuclideanGeometry.not_uniform_collinear_of_isRationalDistanceSet`:
  sharpness theorems under standard Lean axioms showing that neither the rational-distance
  hypothesis nor either branch of the collinear/cospherical dichotomy can be dropped.

## Implementation notes

The Bombieri--Lang hypotheses `PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}` and
`PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture.{u}` are left universe-polymorphic in `u`
rather than pinned to universe `0`, since every smooth proper variety over a number field admits a
universe-lifted model in any universe `u`. The unconditional base-case and sharpness theorems are
proved directly under standard Lean axioms using the constructions in
`PaperLib.Geometry.Euclidean.RationalDistance.Basic` and
`PaperLib.Geometry.Euclidean.RationalDistance.UnitCircle`.

## References

* K. Ascher, L. Braune, and A. Turchet, *The Erdős--Ulam problem, Lang's conjecture and
  uniformity*, Bull. Lond. Math. Soc. **52**(6), 2020, 1053--1063,
  DOI `10.1112/blms.12381`.
* J. Shaffaf, *A Solution of the Erdős--Ulam Problem on Rational Distance Sets Assuming the
  Bombieri--Lang Conjecture*, Discrete Comput. Geom. **60**(1), 2018, 283--293,
  DOI `10.1007/s00454-018-0003-3`.
* H. Pasten, *Definability of Frobenius orbits and a result on rational distance sets*,
  Monatsh. Math. **182**(1), 2017, 99--126, DOI `10.1007/s00605-016-0973-2`.
* J. Solymosi and F. de Zeeuw, *On a Question of Erdős and Ulam*, Discrete Comput. Geom.
  **43**(2), 2010, 393--401, DOI `10.1007/s00454-009-9179-x`.
-/

public section

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

universe u

/-- **Ascher--Braune--Turchet Uniformity Theorem** (K. Ascher, L. Braune, and A. Turchet,
*The Erdős--Ulam problem, Lang's conjecture and uniformity*, *Bull. Lond. Math. Soc.*
**52**(6), 2020, 1053--1063, Theorem 1.4, DOI `10.1112/blms.12381`): assuming the Bombieri--Lang
Conjecture for smooth proper geometrically integral varieties of general type over number fields,
there exists a uniform threshold `N ≥ 1` such that every finite rational-distance point set `S`
in the Euclidean plane of cardinality `N ≤ S.card` has either all but at most `4` points
collinear or all but at most `3` points cospherical. -/
megatheorem ascherBrauneTurchet_uniform_rationalDistance
    (hBL : PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∃ T ⊆ S, (S \ T).card ≤ 4 ∧
            Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∨
          (∃ T ⊆ S, (S \ T).card ≤ 3 ∧
            Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))))

/-- Arbitrary-threshold strengthening of the Ascher--Braune--Turchet uniformity theorem: assuming
`PaperLib.AlgebraicGeometry.BombieriLangConjecture`, for every `M : ℕ` there exists a threshold
`N ≥ M` such that every finite planar rational-distance point set `S` with `N ≤ S.card` has either
all but at most `4` points collinear or all but at most `3` points cospherical. -/
@[megatheorem_corollary]
theorem ascherBrauneTurchet_uniform_rationalDistance_ge
    (hBL : PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∃ T ⊆ S, (S \ T).card ≤ 4 ∧
            Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∨
          (∃ T ⊆ S, (S \ T).card ≤ 3 ∧
            Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨N₀, -, hN₀⟩ := ascherBrauneTurchet_uniform_rationalDistance hBL
  exact ⟨max N₀ M, le_max_right N₀ M, fun S hS hRat ↦ hN₀ S ((le_max_left N₀ M).trans hS) hRat⟩

/-- Assuming `PaperLib.AlgebraicGeometry.BombieriLangConjecture`, there exists a uniform threshold
`N ≥ 7` such that no finite planar rational-distance point set `S` with `N ≤ S.card` is in
line--circle general position. -/
@[megatheorem_corollary]
theorem ascherBrauneTurchet_not_inLineCircleGeneralPosition
    (hBL : PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}) :
    ∃ N : ℕ, 7 ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        ¬ InLineCircleGeneralPosition S := by
  obtain ⟨N, hN, hABT⟩ := ascherBrauneTurchet_uniform_rationalDistance_ge hBL 7
  exact ⟨N, hN, fun S hScard hRat ↦ not_inLineCircleGeneralPosition_iff.mpr (hABT S hScard hRat)⟩

/-- Assuming `PaperLib.AlgebraicGeometry.BombieriLangConjecture`, for every `M : ℕ` there exists a
uniform threshold `N ≥ M` such that every finite planar rational-distance point set `S` with
`N ≤ S.card` and no three distinct collinear points has all but at most `3` points cospherical. -/
@[megatheorem_corollary]
theorem ascherBrauneTurchet_cospherical_of_no_three_collinear
    (hBL : PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
          ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∃ T ⊆ S, (S \ T).card ≤ 3 ∧
          Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨N, hN, hABT⟩ := ascherBrauneTurchet_uniform_rationalDistance_ge hBL (max M 7)
  refine ⟨N, (le_max_left M 7).trans hN, fun S hScard hRat hNo3 ↦ ?_⟩
  rcases hABT S hScard hRat with ⟨T, hTS, hsdiff, hcol⟩ | hcosph
  · have hN7 : 7 ≤ N := (le_max_right M 7).trans hN
    have hcard_eq := Finset.card_sdiff_add_card_eq_card hTS
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 3) (by omega)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT'c
    have hsub : ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (T : Set _) := by
      rintro p (rfl | rfl | rfl) <;> exact hT'T (by simp)
    exact False.elim (hNo3 (hTS (hT'T (by simp))) (hTS (hT'T (by simp)))
      (hTS (hT'T (by simp))) hxy hxz hyz (hcol.subset hsub))
  · exact hcosph

/-- Conditional resolution of the Erdős--Ulam Conjecture under the Bombieri--Lang Conjecture
(Tao 2014; Shaffaf 2018; Ascher--Braune--Turchet 2020): assuming
`PaperLib.AlgebraicGeometry.BombieriLangConjecture`, no dense subset of the Euclidean plane is a
rational-distance set. -/
@[megatheorem_corollary]
theorem erdosUlamConjecture_of_bombieriLangConjecture
    (hBL : PaperLib.AlgebraicGeometry.BombieriLangConjecture.{u}) : ErdosUlamConjecture := by
  rw [erdosUlamConjecture_iff]
  rintro ⟨D, hD, hRat⟩
  obtain ⟨N, hN, hABT⟩ := ascherBrauneTurchet_not_inLineCircleGeneralPosition hBL
  obtain ⟨S, hSD, hScard, hGP⟩ :=
    Dense.exists_finset_card_eq_inLineCircleGeneralPosition hD hN
  exact hABT S hScard.ge (hRat.subset hSD) hGP

/-- Conditional resolution of the Erdős--Ulam Conjecture under the Strong Bombieri--Lang
Conjecture: assuming `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture`,
`ErdosUlamConjecture` holds. -/
@[megatheorem_corollary]
theorem erdosUlamConjecture_of_strongBombieriLangConjecture
    (hSBL : PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture.{u}) : ErdosUlamConjecture :=
  erdosUlamConjecture_of_bombieriLangConjecture hSBL.bombieriLangConjecture

/-! ### Unconditional Base Case and Hypothesis Sharpness -/

/-- Unconditional base case of the Ascher--Braune--Turchet dichotomy: every finite planar point
set `S` with `S.card ≤ 6` (without assuming `IsRationalDistanceSet` or the Bombieri--Lang
Conjecture) has either all but at most `4` points collinear or all but at most `3` points
cospherical. -/
theorem exists_collinear_sdiff_le_four_or_cospherical_sdiff_le_three_of_card_le_six
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.card ≤ 6) :
    (∃ T ⊆ S, (S \ T).card ≤ 4 ∧
        Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ T ⊆ S, (S \ T).card ≤ 3 ∧
        Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) :=
  not_inLineCircleGeneralPosition_iff.mp (not_inLineCircleGeneralPosition_of_card_le_six hS)

/-- Sharpness of the rational-distance hypothesis in
`ascherBrauneTurchet_uniform_rationalDistance`: without `IsRationalDistanceSet`, no uniform
threshold `N ≥ 1` exists, as demonstrated by arbitrarily large finite subsets of the parabola
`y = x²`. -/
theorem not_uniform_collinear_or_cospherical_without_rationalDistance :
    ¬ ∃ N : ℕ, 1 ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        (∃ T ⊆ S, (S \ T).card ≤ 4 ∧
            Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) ∨
          (∃ T ⊆ S, (S \ T).card ≤ 3 ∧
            Cospherical (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rintro ⟨N, -, hN⟩
  have hM : 7 ≤ max N 7 := le_max_right N 7
  have hcard : N ≤ (parabolaNatFinset (max N 7)).card := by
    rw [card_parabolaNatFinset]
    exact le_max_left N 7
  exact not_inLineCircleGeneralPosition_iff.mpr (hN _ hcard)
    (inLineCircleGeneralPosition_parabolaNatFinset hM)

/-- Sharpness of the collinear branch in `ascherBrauneTurchet_uniform_rationalDistance`: for
arbitrarily large finite planar rational-distance sets, the cospherical branch alone does not hold
uniformly (refuted by integer points on the horizontal axis). -/
theorem not_uniform_cospherical_of_isRationalDistanceSet :
    ¬ ∃ N : ℕ, 1 ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ T ⊆ S, (S \ T).card ≤ 3 ∧
          Cospherical (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨N, -, hN⟩
  have hM : 6 ≤ max N 6 := le_max_right N 6
  have hcard : N ≤ (intAxisFinset (max N 6)).card := by
    rw [card_intAxisFinset]
    exact le_max_left N 6
  obtain ⟨T, hTS, hdiff, hcosph⟩ :=
    hN _ hcard (isRationalDistanceSet_intAxisFinset (max N 6))
  exact absurd hdiff (not_le.mpr
    (three_lt_card_sdiff_intAxisFinset_of_cospherical hM hTS hcosph))

/-- Sharpness of the cospherical branch in `ascherBrauneTurchet_uniform_rationalDistance`: for
arbitrarily large finite planar rational-distance sets, the collinear branch alone does not hold
uniformly (refuted by rational-distance points on the unit circle). -/
theorem not_uniform_collinear_of_isRationalDistanceSet :
    ¬ ∃ N : ℕ, 1 ≤ N ∧
      ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ S.card →
        IsRationalDistanceSet (S : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ T ⊆ S, (S \ T).card ≤ 4 ∧
          Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨N, -, hN⟩
  have hM : 7 ≤ max N 7 := le_max_right N 7
  have hcard : N ≤ (unitCirclePosNatFinset (max N 7)).card := by
    rw [card_unitCirclePosNatFinset]
    exact le_max_left N 7
  obtain ⟨T, hTS, hdiff, hcol⟩ :=
    hN _ hcard (isRationalDistanceSet_unitCirclePosNatFinset (max N 7))
  exact absurd hdiff (not_le.mpr
    (four_lt_card_sdiff_unitCirclePosNatFinset_of_collinear hM hTS hcol))

end PaperLib.EuclideanGeometry
