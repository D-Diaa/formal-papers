/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coordinate Equivalence and Haar Measure Identification for Finite-Dimensional Normed Spaces

Identifies `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` with any finite-dimensional real normed
space `E` via the canonical coordinate basis `Module.finBasis ℝ E`, and proves under standard Lean
axioms that the pushforward of Euclidean Lebesgue measure `volume` along this equivalence equals
`(Module.finBasis ℝ E).addHaar`.

## Main declarations

* `PaperLib.MeasureTheory.finBasisEquiv`: continuous linear equivalence
  `EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E` sending the standard basis vectors to
  `Module.finBasis ℝ E`.
* `PaperLib.MeasureTheory.finBasisEquiv_single`,
  `PaperLib.MeasureTheory.finBasisEquiv_apply_basisFun`,
  `PaperLib.MeasureTheory.finBasisEquiv_symm_finBasis`: basis evaluation identities.
* `PaperLib.MeasureTheory.map_volume_eq_finBasis_addHaar`,
  `PaperLib.MeasureTheory.map_finBasis_addHaar_eq_volume`,
  `PaperLib.MeasureTheory.measurePreserving_finBasisEquiv`: pushforward and measure-preserving
  identifications between Euclidean Lebesgue `volume` and `(Module.finBasis ℝ E).addHaar`.

## References

* V. I. Bogachev, *Measure Theory. Vol. I*, Springer-Verlag, Berlin, 2007.
-/

public section

noncomputable section

open MeasureTheory

namespace PaperLib.MeasureTheory

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` with
`E` via `Module.finBasis ℝ E`. -/
def finBasisEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
  ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv
    (Module.finBasis ℝ E) (Equiv.refl _)).toContinuousLinearEquiv

/-- Evaluating `finBasisEquiv E` on the `k`-th standard unit vector gives
`Module.finBasis ℝ E k`. -/
@[simp]
theorem finBasisEquiv_single (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    finBasisEquiv E (EuclideanSpace.single k 1) = Module.finBasis ℝ E k := by
  have h1 : EuclideanSpace.single k (1 : ℝ) =
      (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis k := by
    simp [EuclideanSpace.basisFun_apply]
  rw [h1]
  change ((EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis.equiv
    (Module.finBasis ℝ E) (Equiv.refl _)) _ = _
  rw [Module.Basis.equiv_apply]
  rfl

/-- Evaluating `finBasisEquiv E` on `EuclideanSpace.basisFun _ ℝ k` gives
`Module.finBasis ℝ E k`. -/
theorem finBasisEquiv_apply_basisFun (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    finBasisEquiv E (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) =
      Module.finBasis ℝ E k := by
  rw [EuclideanSpace.basisFun_apply]
  exact finBasisEquiv_single E k

/-- Evaluating `(finBasisEquiv E).symm` on `Module.finBasis ℝ E k` gives
`EuclideanSpace.single k 1`. -/
@[simp]
theorem finBasisEquiv_symm_finBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    (finBasisEquiv E).symm (Module.finBasis ℝ E k) = EuclideanSpace.single k 1 :=
  (finBasisEquiv E).symm_apply_eq.mpr (finBasisEquiv_single E k).symm

/-- Pushforward of Lebesgue measure on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` along
`finBasisEquiv E` equals `(Module.finBasis ℝ E).addHaar`. -/
theorem map_volume_eq_finBasis_addHaar (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (finBasisEquiv E)
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
      (Module.finBasis ℝ E).addHaar := by
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume,
    Module.Basis.map_addHaar _ (finBasisEquiv E)]
  congr 1
  ext k
  exact finBasisEquiv_apply_basisFun E k

/-- Pushforward of `(Module.finBasis ℝ E).addHaar` along `(finBasisEquiv E).symm` equals
Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))`. -/
theorem map_finBasis_addHaar_eq_volume (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.map (finBasisEquiv E).symm (Module.finBasis ℝ E).addHaar =
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  rw [← map_volume_eq_finBasis_addHaar E,
    Measure.map_map (finBasisEquiv E).symm.continuous.measurable
      (finBasisEquiv E).continuous.measurable]
  simp

/-- `finBasisEquiv E` is measure-preserving from Euclidean Lebesgue `volume` to
`(Module.finBasis ℝ E).addHaar`. -/
theorem measurePreserving_finBasisEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving (finBasisEquiv E)
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (Module.finBasis ℝ E).addHaar :=
  ⟨(finBasisEquiv E).continuous.measurable, map_volume_eq_finBasis_addHaar E⟩

end PaperLib.MeasureTheory

end
