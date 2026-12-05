/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.PDCode.Benchmarks
public import TauCeti.KnotTheory.Khovanov.EulerCharacteristic
public import TauCeti.KnotTheory.Khovanov.Resolution.Reindex

/-!
# Resolution Equivalences, Planar Diagram Symmetries, and Sublink Orientation Shifts

Writhe–crossing balance and bigraded transport of normalized Khovanov cochain complexes, cohomology
modules, and graded Euler characteristics along resolution equivalences
`TauCeti.PDCode.ResolutionEquiv` between planar oriented link diagrams over any commutative ring.

## Main declarations

* `PaperLib.KnotTheory.Khovanov.negativeCrossingShift`: negative-crossing shift
  `n₋(D₂) - n₋(D₁) : ℤ`.
* `PaperLib.KnotTheory.Khovanov.ResolutionEquiv.card_crossing_eq`,
  `PaperLib.KnotTheory.Khovanov.writhe_sub_writhe_eq_two_mul_negativeCrossingShift`,
  `PaperLib.KnotTheory.Khovanov.bracket_quantum_degree_sub_three_mul_negativeCrossingShift`:
  writhe–crossing balance and normalized degree alignment.
* `PaperLib.KnotTheory.Khovanov.khovanovComplexShiftTransportIso`,
  `PaperLib.KnotTheory.Khovanov.khovanovHomologyShiftTransportIso`,
  `PaperLib.KnotTheory.Khovanov.khovanovEulerChar_eq_negOnePow_smul_T_mul`: shifted transport and
  unconditional graded Euler characteristic shift law along `ResolutionEquiv`.
* `PaperLib.KnotTheory.Khovanov.khovanovComplexIsoOfNegEq`,
  `PaperLib.KnotTheory.Khovanov.khovanovHomologyIsoOfNegEq`: strict functorial unshifted transport
  when `n₋(D₁) = n₋(D₂)`, instantiated for `relabel`, `rotateCrossing`, and `reverse`.
* `PaperLib.KnotTheory.Khovanov.hopfLinkAntiparallelPDCode`,
  `PaperLib.KnotTheory.Khovanov.khovanovComplexHopfLinkShiftIso`,
  `PaperLib.KnotTheory.Khovanov.khovanovHomologyHopfLinkShiftIso`,
  `PaperLib.KnotTheory.Khovanov.khovanovEulerChar_hopfLinkPDCode_ne_antiparallel`: two-crossing
  Hopf link sublink-reversal shift witness built directly on
  `TauCeti.OrientedPDCode.hopfLinkPDCode`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex LaurentPolynomial Finset
open Equiv Equiv.Perm TauCeti TauCeti.OrientedPDCode

namespace PaperLib.KnotTheory.Khovanov

universe u

section CrossingCountsAndShift

variable {n n₁ n₂ n₃ : ℕ}

/-- A resolution equivalence between unoriented diagrams induces equality of crossing counts
(`\label{lem:khovanov-writhe-negative-shift}`). -/
theorem ResolutionEquiv.card_crossing_eq {n₁ n₂ : ℕ} {P₁ : PDCode n₁} {P₂ : PDCode n₂}
    (E : P₁.ResolutionEquiv P₂) : n₁ = n₂ := by simpa using Fintype.card_congr E.crossingEquiv

/-- Rotating the starting slot of crossing `c` preserves `positiveCrossingCount`. -/
@[simp] theorem positiveCrossingCount_rotateCrossing (D : OrientedPDCode n) (c : Fin n) :
    (D.rotateCrossing c).positiveCrossingCount = D.positiveCrossingCount := by
  simp [positiveCrossingCount_def]

/-- Rotating the starting slot of crossing `c` preserves `negativeCrossingCount`. -/
@[simp] theorem negativeCrossingCount_rotateCrossing (D : OrientedPDCode n) (c : Fin n) :
    (D.rotateCrossing c).negativeCrossingCount = D.negativeCrossingCount := by
  simp [negativeCrossingCount_def]

/-- Adjoining an oriented crossing-free circle preserves `positiveCrossingCount`. -/
@[simp] theorem positiveCrossingCount_adjoinCircle (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).positiveCrossingCount = D.positiveCrossingCount := by
  simp [positiveCrossingCount_def]

/-- Adjoining an oriented crossing-free circle preserves `negativeCrossingCount`. -/
@[simp] theorem negativeCrossingCount_adjoinCircle (D : OrientedPDCode n) (o : Bool) :
    (D.adjoinCircle o).negativeCrossingCount = D.negativeCrossingCount := by
  simp [negativeCrossingCount_def]

/-- **Negative-crossing shift** `Δn₋(D₁, D₂) = n₋(D₂) - n₋(D₁)` from `D₁` to `D₂`
(`\label{def:khovanov-normalized-complex-and-shift}`). -/
def negativeCrossingShift (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂) : ℤ :=
  (D₂.negativeCrossingCount : ℤ) - D₁.negativeCrossingCount

/-- Defining formula for `PaperLib.KnotTheory.Khovanov.negativeCrossingShift`. -/
theorem negativeCrossingShift_def (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift D₁ D₂ = (D₂.negativeCrossingCount : ℤ) - D₁.negativeCrossingCount :=
  (rfl)

/-- The negative-crossing shift from a diagram to itself vanishes. -/
@[simp, grind =] theorem negativeCrossingShift_self (D : OrientedPDCode n) :
    negativeCrossingShift D D = 0 := sub_self _

/-- Swapping the two diagrams negates `negativeCrossingShift`. -/
theorem negativeCrossingShift_swap (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift D₂ D₁ = -negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, neg_sub]

/-- Cocycle additivity of `negativeCrossingShift` across three oriented diagrams. -/
@[simp] theorem negativeCrossingShift_add (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂)
    (D₃ : OrientedPDCode n₃) :
    negativeCrossingShift D₁ D₂ + negativeCrossingShift D₂ D₃ = negativeCrossingShift D₁ D₃ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, negativeCrossingShift_def]; ring

/-- The negative-crossing shift vanishes iff `n₋(D₁) = n₋(D₂)`. -/
theorem negativeCrossingShift_eq_zero_iff (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift D₁ D₂ = 0 ↔
      D₁.negativeCrossingCount = D₂.negativeCrossingCount := by
  rw [negativeCrossingShift_def, sub_eq_zero, Nat.cast_inj, eq_comm]

/-- Relabelling the source diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_relabel_left {m : ℕ} (D₁ : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift (D₁.relabel half cross) D₂ = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def,
    OrientedPDCode.negativeCrossingCount_relabel]

/-- Relabelling the target diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_relabel_right {m : ℕ} (D₁ : OrientedPDCode n₁)
    (D₂ : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    negativeCrossingShift D₁ (D₂.relabel half cross) = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def,
    OrientedPDCode.negativeCrossingCount_relabel]

/-- Rotating a crossing in the source diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_rotateCrossing_left (D₁ : OrientedPDCode n) (c : Fin n)
    (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift (D₁.rotateCrossing c) D₂ = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, negativeCrossingCount_rotateCrossing]

/-- Rotating a crossing in the target diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_rotateCrossing_right (D₁ : OrientedPDCode n₁)
    (D₂ : OrientedPDCode n) (c : Fin n) :
    negativeCrossingShift D₁ (D₂.rotateCrossing c) = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, negativeCrossingCount_rotateCrossing]

/-- Reversing all orientations of the source diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_reverse_left (D₁ : OrientedPDCode n₁)
    (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift D₁.reverse D₂ = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def,
    OrientedPDCode.negativeCrossingCount_reverse]

/-- Reversing all orientations of the target diagram leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_reverse_right (D₁ : OrientedPDCode n₁)
    (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift D₁ D₂.reverse = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def,
    OrientedPDCode.negativeCrossingCount_reverse]

/-- Adjoining a crossing-free circle to the source leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_adjoinCircle_left (D₁ : OrientedPDCode n₁) (o : Bool)
    (D₂ : OrientedPDCode n₂) :
    negativeCrossingShift (D₁.adjoinCircle o) D₂ = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, negativeCrossingCount_adjoinCircle]

/-- Adjoining a crossing-free circle to the target leaves `negativeCrossingShift` unchanged. -/
@[simp] theorem negativeCrossingShift_adjoinCircle_right (D₁ : OrientedPDCode n₁)
    (D₂ : OrientedPDCode n₂) (o : Bool) :
    negativeCrossingShift D₁ (D₂.adjoinCircle o) = negativeCrossingShift D₁ D₂ := by
  rw [negativeCrossingShift_def, negativeCrossingShift_def, negativeCrossingCount_adjoinCircle]

end CrossingCountsAndShift

section WritheAndIndexAlignment

variable {n n₁ n₂ : ℕ}

/-- The writhe of an `n`-crossing oriented diagram equals `n - 2 n₋`. -/
theorem writhe_eq_crossing_sub_two_mul_negativeCrossingCount (D : OrientedPDCode n) :
    D.writhe = (n : ℤ) - 2 * D.negativeCrossingCount := by
  have := D.positiveCrossingCount_add_negativeCrossingCount
  rw [D.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount]; omega

/-- **Writhe–crossing balance** (`\label{lem:khovanov-writhe-negative-shift}`):
`w(D₁) - w(D₂) = 2 Δn₋(D₁, D₂)` for two `n`-crossing oriented diagrams. -/
theorem writhe_sub_writhe_eq_two_mul_negativeCrossingShift (D₁ D₂ : OrientedPDCode n) :
    D₁.writhe - D₂.writhe = 2 * negativeCrossingShift D₁ D₂ := by
  rw [writhe_eq_crossing_sub_two_mul_negativeCrossingCount D₁,
    writhe_eq_crossing_sub_two_mul_negativeCrossingCount D₂, negativeCrossingShift_def]; ring

/-- Writhe–crossing balance across any resolution equivalence between `D₁` and `D₂`. -/
theorem writhe_sub_writhe_eq_two_mul_negativeCrossingShift_of_resolutionEquiv
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode) :
    D₁.writhe - D₂.writhe = 2 * negativeCrossingShift D₁ D₂ := by
  obtain rfl := ResolutionEquiv.card_crossing_eq E
  exact writhe_sub_writhe_eq_two_mul_negativeCrossingShift D₁ D₂

/-- Two `n`-crossing oriented diagrams have equal writhe iff `Δn₋(D₁, D₂) = 0`. -/
theorem writhe_eq_iff_negativeCrossingShift_eq_zero (D₁ D₂ : OrientedPDCode n) :
    D₁.writhe = D₂.writhe ↔ negativeCrossingShift D₁ D₂ = 0 := by
  have := writhe_sub_writhe_eq_two_mul_negativeCrossingShift D₁ D₂; omega

/-- Two `n`-crossing oriented diagrams have equal writhe iff `n₋(D₁) = n₋(D₂)`. -/
theorem writhe_eq_iff_negativeCrossingCount_eq (D₁ D₂ : OrientedPDCode n) :
    D₁.writhe = D₂.writhe ↔ D₁.negativeCrossingCount = D₂.negativeCrossingCount := by
  rw [writhe_eq_iff_negativeCrossingShift_eq_zero, negativeCrossingShift_eq_zero_iff]

/-- For `n`-crossing oriented diagrams, `n₋(D₁) = n₋(D₂)` holds iff `n₊(D₁) = n₊(D₂)`. -/
theorem negativeCrossingCount_eq_iff_positiveCrossingCount_eq (D₁ D₂ : OrientedPDCode n) :
    D₁.negativeCrossingCount = D₂.negativeCrossingCount ↔
      D₁.positiveCrossingCount = D₂.positiveCrossingCount := by
  have := D₁.positiveCrossingCount_add_negativeCrossingCount
  have := D₂.positiveCrossingCount_add_negativeCrossingCount; omega

/-- Two `n`-crossing oriented diagrams have equal writhe iff `n₊(D₁) = n₊(D₂)`. -/
theorem writhe_eq_iff_positiveCrossingCount_eq (D₁ D₂ : OrientedPDCode n) :
    D₁.writhe = D₂.writhe ↔ D₁.positiveCrossingCount = D₂.positiveCrossingCount := by
  rw [writhe_eq_iff_negativeCrossingCount_eq, negativeCrossingCount_eq_iff_positiveCrossingCount_eq]

/-- Across a resolution equivalence `E`, equal writhe is equivalent to `n₋(D₁) = n₋(D₂)`. -/
theorem writhe_eq_iff_negativeCrossingCount_eq_of_resolutionEquiv
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode) :
    D₁.writhe = D₂.writhe ↔ D₁.negativeCrossingCount = D₂.negativeCrossingCount := by
  obtain rfl := ResolutionEquiv.card_crossing_eq E
  exact writhe_eq_iff_negativeCrossingCount_eq D₁ D₂

/-- **Cochain cube-height alignment** (`\label{lem:khovanov-writhe-negative-shift}`):
`(i - Δn₋) + n₋(D₂) = i + n₋(D₁)`. -/
theorem cochain_height_sub_negativeCrossingShift
    (D₁ : OrientedPDCode n₁) (D₂ : OrientedPDCode n₂) (i : ℤ) :
    (i - negativeCrossingShift D₁ D₂) + D₂.negativeCrossingCount =
      i + D₁.negativeCrossingCount := by rw [negativeCrossingShift_def]; ring

/-- **Bracket quantum-degree alignment** (`\label{lem:khovanov-writhe-negative-shift}`):
`(j - 3 Δn₋) - n₊(D₂) + 2 n₋(D₂) = j - n₊(D₁) + 2 n₋(D₁)`. -/
theorem bracket_quantum_degree_sub_three_mul_negativeCrossingShift
    (D₁ D₂ : OrientedPDCode n) (j : ℤ) :
    (j - 3 * negativeCrossingShift D₁ D₂) - D₂.positiveCrossingCount +
        2 * D₂.negativeCrossingCount =
      j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount := by
  have := D₁.positiveCrossingCount_add_negativeCrossingCount
  have := D₂.positiveCrossingCount_add_negativeCrossingCount
  rw [negativeCrossingShift_def]; omega

/-- Bracket quantum-degree alignment across any resolution equivalence between `D₁` and `D₂`. -/
theorem bracket_quantum_degree_sub_three_mul_negativeCrossingShift_of_resolutionEquiv
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode) (j : ℤ) :
    (j - 3 * negativeCrossingShift D₁ D₂) - D₂.positiveCrossingCount +
        2 * D₂.negativeCrossingCount =
      j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount := by
  obtain rfl := ResolutionEquiv.card_crossing_eq E
  exact bracket_quantum_degree_sub_three_mul_negativeCrossingShift D₁ D₂ j

/-- Equal negative crossing counts across `E` align the unnormalized bracket quantum indices. -/
theorem bracket_index_eq_of_neg_eq {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂}
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount) (j : ℤ) :
    j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount =
      j - D₂.positiveCrossingCount + 2 * D₂.negativeCrossingCount := by
  have := ResolutionEquiv.card_crossing_eq E
  have := D₁.positiveCrossingCount_add_negativeCrossingCount
  have := D₂.positiveCrossingCount_add_negativeCrossingCount; omega

end WritheAndIndexAlignment

section ResolutionEquivTransport

variable {n₁ n₂ n₃ : ℕ} {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂} {D₃ : OrientedPDCode n₃}

/-- **Shifted transport of normalized Khovanov cochain complexes**
(`\label{thm:khovanov-resolution-equiv-transport}`): `E` induces
`C^{•, j}(D₁; R) ≅ C^{•, j - 3 Δn₋}(D₂; R)[-Δn₋]` in every quantum degree `j`. -/
def khovanovComplexShiftTransportIso (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode) (R : Type u) [CommRing R] (j : ℤ) :
    D₁.khovanovComplex hD₁ R j ≅
      (D₂.khovanovComplex hD₂ R (j - 3 * negativeCrossingShift D₁ D₂))⟦
        -negativeCrossingShift D₁ D₂⟧ :=
  let k₁ := j - (D₁.positiveCrossingCount : ℤ) + 2 * D₁.negativeCrossingCount
  let k₂ := (j - 3 * negativeCrossingShift D₁ D₂) - D₂.positiveCrossingCount +
    2 * D₂.negativeCrossingCount
  have hk : k₁ = k₂ :=
    (bracket_quantum_degree_sub_three_mul_negativeCrossingShift_of_resolutionEquiv E j).symm
  have hshift : (D₂.negativeCrossingCount : ℤ) + (-negativeCrossingShift D₁ D₂) =
      D₁.negativeCrossingCount := by rw [negativeCrossingShift_def]; ring
  D₁.khovanovComplexShiftIso hD₁ R j ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ)
      (D₁.negativeCrossingCount : ℤ)).mapIso
      (Pi.isoApp (E.khovanovBracketIso hD₁ hD₂ R) k₁ ≪≫
        eqToIso (congrArg (D₂.toPDCode.khovanovBracket hD₂ R) hk)) ≪≫
    (CategoryTheory.shiftFunctorAdd' (CochainComplex (ModuleCat.{u} R) ℤ)
      (D₂.negativeCrossingCount : ℤ) (-negativeCrossingShift D₁ D₂)
      (D₁.negativeCrossingCount : ℤ) hshift).app (D₂.toPDCode.khovanovBracket hD₂ R k₂) ≪≫
    (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ)
      (-negativeCrossingShift D₁ D₂)).mapIso
      (D₂.khovanovComplexShiftIso hD₂ R (j - 3 * negativeCrossingShift D₁ D₂)).symm

/-- **Shifted transport of normalized Khovanov cohomology**
(`\label{thm:khovanov-resolution-equiv-transport}`): `E` induces an `R`-module isomorphism
`Kh^{i, j}(D₁; R) ≅ Kh^{i - Δn₋, j - 3 Δn₋}(D₂; R)` in every bidegree `(i, j)`. -/
def khovanovHomologyShiftTransportIso (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode) (R : Type u) [CommRing R] (i j : ℤ) :
    D₁.khovanovHomology hD₁ R i j ≅
      D₂.khovanovHomology hD₂ R
        (i - negativeCrossingShift D₁ D₂) (j - 3 * negativeCrossingShift D₁ D₂) :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (khovanovComplexShiftTransportIso hD₁ hD₂ E R j) ≪≫
  (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R)
    (-negativeCrossingShift D₁ D₂) i (i - negativeCrossingShift D₁ D₂) (by ring)).app
    (D₂.khovanovComplex hD₂ R (j - 3 * negativeCrossingShift D₁ D₂))

/-- Linear equivalence `Kh^{i, j}(D₁; R) ≃ₗ[R] Kh^{i - Δn₋, j - 3 Δn₋}(D₂; R)` induced by `E`. -/
def khovanovHomologyShiftTransportLinearEquiv (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (R : Type u) [CommRing R] (i j : ℤ) :
    (D₁.khovanovHomology hD₁ R i j) ≃ₗ[R] (D₂.khovanovHomology hD₂ R
      (i - negativeCrossingShift D₁ D₂) (j - 3 * negativeCrossingShift D₁ D₂)) :=
  (khovanovHomologyShiftTransportIso hD₁ hD₂ E R i j).toLinearEquiv

/-- Forward evaluation of `khovanovHomologyShiftTransportLinearEquiv`. -/
@[simp] theorem khovanovHomologyShiftTransportLinearEquiv_apply (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (R : Type u) [CommRing R] (i j : ℤ) (x : D₁.khovanovHomology hD₁ R i j) :
    khovanovHomologyShiftTransportLinearEquiv hD₁ hD₂ E R i j x =
      (khovanovHomologyShiftTransportIso hD₁ hD₂ E R i j).hom x := (rfl)

/-- Inverse evaluation of `khovanovHomologyShiftTransportLinearEquiv`. -/
@[simp] theorem khovanovHomologyShiftTransportLinearEquiv_symm_apply (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (R : Type u) [CommRing R] (i j : ℤ)
    (x : D₂.khovanovHomology hD₂ R
      (i - negativeCrossingShift D₁ D₂) (j - 3 * negativeCrossingShift D₁ D₂)) :
    (khovanovHomologyShiftTransportLinearEquiv hD₁ hD₂ E R i j).symm x =
      (khovanovHomologyShiftTransportIso hD₁ hD₂ E R i j).inv x := (rfl)

/-- Equality of Khovanov cohomology `R`-ranks (`Module.finrank`) under `(-Δn₋, -3 Δn₋)` shift. -/
theorem finrank_khovanovHomology_eq_of_resolutionEquiv (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (R : Type u) [CommRing R] (i j : ℤ) :
    Module.finrank R (D₁.khovanovHomology hD₁ R i j) = Module.finrank R (D₂.khovanovHomology hD₂ R
      (i - negativeCrossingShift D₁ D₂) (j - 3 * negativeCrossingShift D₁ D₂)) :=
  (khovanovHomologyShiftTransportLinearEquiv hD₁ hD₂ E R i j).finrank_eq

/-- **Graded Khovanov Euler characteristic shift law**
(`\label{thm:khovanov-resolution-equiv-transport}`): over any nontrivial commutative ring `R`,
`χ_q Kh(D₁; R) = (-1)^{Δn₋} q^{3 Δn₋} χ_q Kh(D₂; R)`. -/
theorem khovanovEulerChar_eq_negOnePow_smul_T_mul (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (R : Type u) [CommRing R] [Nontrivial R] :
    D₁.khovanovEulerChar hD₁ R =
      ((negativeCrossingShift D₁ D₂).negOnePow : ℤ) •
        T (3 * negativeCrossingShift D₁ D₂) * D₂.khovanovEulerChar hD₂ R := by
  have := ResolutionEquiv.card_crossing_eq E
  have := D₁.positiveCrossingCount_add_negativeCrossingCount
  have := D₂.positiveCrossingCount_add_negativeCrossingCount
  set s := negativeCrossingShift D₁ D₂ with hs_def
  have hs : s = (D₂.negativeCrossingCount : ℤ) - D₁.negativeCrossingCount := rfl
  ext j
  rw [D₁.coeff_khovanovEulerChar_eq_sum hD₁ R j, smul_mul_assoc, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    neg_add_eq_sub, D₂.coeff_khovanovEulerChar_eq_sum hD₂ R (j - 3 * s), Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ i - s)
    (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ heq ↦ by linarith)
    (fun i' hi' ↦ ⟨i' + s, by simp only [Finset.mem_Icc] at hi' ⊢; omega, by ring⟩)
    fun i _ ↦ ?_
  rw [finrank_khovanovHomology_eq_of_resolutionEquiv hD₁ hD₂ E R i j, ← hs_def]
  have hsign : (i.negOnePow : ℤ) = (s.negOnePow : ℤ) * ((i - s).negOnePow : ℤ) := by
    conv_lhs => rw [show i = s + (i - s) by ring, Int.negOnePow_add, Units.val_mul]
  rw [hsign, mul_assoc]

private def khovanovComplexXReindexIso (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (j i : ℤ) :
    (D₁.khovanovComplex hD₁ R j).X i ≅ (D₂.khovanovComplex hD₂ R j).X i :=
  eqToIso (D₁.khovanovComplex_X hD₁ R j i) ≪≫
    ((HomologicalComplex.eval (ModuleCat.{u} R) _ (i + D₁.negativeCrossingCount)).mapIso
      ((D₁.toPDCode.resolutionCube hD₁ R
          (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount)).cubeComplexReindexIso
        E.crossingEquiv
        (E.resolutionCubeIso hD₁ hD₂ R
          (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount))
        (E.isCubeReindexCompatible hD₁ hD₂ R
          (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount)))) ≪≫
    eqToIso (show (D₂.toPDCode.resolutionCube hD₂ R
        (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount)).cubeComplex.X
        (i + D₁.negativeCrossingCount) = (D₂.khovanovComplex hD₂ R j).X i by
      rw [D₂.khovanovComplex_X hD₂ R j i, bracket_index_eq_of_neg_eq E hneg j, hneg])

/-- **Unshifted functorial transport of normalized Khovanov complexes**
(`\label{thm:khovanov-resolution-equiv-transport}`): when `n₋(D₁) = n₋(D₂)`, reindexing cube terms
at height `i + n₋` produces a strict isomorphism of quantum-graded Khovanov cochain complexes. -/
def khovanovComplexIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount) (R : Type u) [CommRing R] :
    D₁.khovanovComplex hD₁ R ≅ D₂.khovanovComplex hD₂ R :=
  GradedObject.isoMk _ _ fun j ↦
    HomologicalComplex.Hom.isoOfComponents (khovanovComplexXReindexIso hD₁ hD₂ E hneg R j)
      fun i l hrel ↦ by
        obtain rfl : i + 1 = l := hrel
        let k₁ := j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount
        dsimp only [khovanovComplexXReindexIso, Iso.trans_hom, Functor.mapIso_hom,
          HomologicalComplex.eval_map, eqToIso.hom]
        rw [D₁.khovanovComplex_d hD₁ R j i (i + 1), D₂.khovanovComplex_d hD₂ R j i (i + 1)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hcomm := ((D₁.toPDCode.resolutionCube hD₁ R k₁).cubeComplexReindexIso E.crossingEquiv
          (E.resolutionCubeIso hD₁ hD₂ R k₁) (E.isCubeReindexCompatible hD₁ hD₂ R k₁)).hom.comm
          (i + D₁.negativeCrossingCount) (i + 1 + D₁.negativeCrossingCount)
        rw [← reassoc_of% hcomm]; congr 2
        have hd : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (m₁ m₂ : ℕ) (hm : m₁ = m₂),
            eqToHom (show (D₂.toPDCode.resolutionCube hD₂ R k₁).cubeComplex.X (i + m₁) =
                (D₂.toPDCode.resolutionCube hD₂ R k₂).cubeComplex.X (i + m₂) by rw [hk, hm]) ≫
              (D₂.toPDCode.resolutionCube hD₂ R k₂).cubeComplex.d (i + m₂) (i + 1 + m₂) =
            (D₂.toPDCode.resolutionCube hD₂ R k₁).cubeComplex.d (i + m₁) (i + 1 + m₁) ≫
              eqToHom (show (D₂.toPDCode.resolutionCube hD₂ R k₁).cubeComplex.X (i + 1 + m₁) =
                  (D₂.toPDCode.resolutionCube hD₂ R k₂).cubeComplex.X (i + 1 + m₂) by
                rw [hk, hm]) := by rintro _ _ rfl _ _ rfl; simp
        simpa only [Category.assoc, eqToHom_trans] using
          (hd _ _ (bracket_index_eq_of_neg_eq E hneg j) _ _ hneg) =≫
            eqToHom (D₂.khovanovComplex_X hD₂ R j (i + 1)).symm

/-- Action of `khovanovComplexIsoOfNegEq` on a normalized state-vertex summand `S`. -/
@[reassoc] theorem khovanovComplexι_comp_khovanovComplexIsoOfNegEq_hom_f
    (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount) (R : Type u) [CommRing R] (j i : ℤ)
    (S : {S : Finset (Fin n₁) // (#S : ℤ) = i + D₁.negativeCrossingCount}) :
    D₁.khovanovComplexι hD₁ R j S ≫ ((khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg R).hom j).f i =
      (-1 : ℤ) ^ #(S.1.inversions E.crossingEquiv) •
        (E.resolutionCubeIso hD₁ hD₂ R
          (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount) S.1).hom ≫
        eqToHom (congrArg (fun k ↦ (D₂.toPDCode.resolutionCube hD₂ R k).obj
          (S.1.map E.crossingEquiv.toEmbedding)) (bracket_index_eq_of_neg_eq E hneg j)) ≫
        D₂.khovanovComplexι hD₂ R j
          ⟨S.1.map E.crossingEquiv.toEmbedding, by rw [card_map, S.2, hneg]⟩ := by
  change D₁.khovanovComplexι hD₁ R j S ≫ (khovanovComplexXReindexIso hD₁ hD₂ E hneg R j i).hom = _
  dsimp only [khovanovComplexXReindexIso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.eval_map, eqToIso.hom]
  rw [khovanovComplexι_def, khovanovComplexι_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Functor.ι_cubeComplexReindexIso_hom_f_assoc, Preadditive.zsmul_comp]; congr 2
  have hk := bracket_index_eq_of_neg_eq E hneg j
  have hι : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂) (m₁ m₂ : ℕ) (hm : m₁ = m₂) (T : Finset (Fin n₂))
      (hT₁ : (#T : ℤ) = i + m₁) (hT₂ : (#T : ℤ) = i + m₂)
      (hX : (D₂.toPDCode.resolutionCube hD₂ R k₁).cubeComplex.X (i + m₁) =
        (D₂.toPDCode.resolutionCube hD₂ R k₂).cubeComplex.X (i + m₂)),
      (D₂.toPDCode.resolutionCube hD₂ R k₁).cubeComplexι ⟨T, hT₁⟩ ≫ eqToHom hX =
      eqToHom (congrArg (fun k ↦ (D₂.toPDCode.resolutionCube hD₂ R k).obj T) hk) ≫
        (D₂.toPDCode.resolutionCube hD₂ R k₂).cubeComplexι ⟨T, hT₂⟩ := by
    rintro _ _ rfl _ _ rfl _ _ _ _; simp
  have hsplit : eqToHom (show (D₂.toPDCode.resolutionCube hD₂ R
        (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount)).cubeComplex.X
        (i + D₁.negativeCrossingCount) = (D₂.khovanovComplex hD₂ R j).X i by
      rw [D₂.khovanovComplex_X hD₂ R j i, hk, hneg]) =
      eqToHom (by rw [hk, hneg]) ≫ eqToHom (D₂.khovanovComplex_X hD₂ R j i).symm := by simp
  rw [hsplit, ← Category.assoc, hι _ _ hk _ _ hneg, Category.assoc]

/-- Identity law for `khovanovComplexIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
@[simp] theorem refl_khovanovComplexIsoOfNegEq {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] :
    khovanovComplexIsoOfNegEq hD hD (PDCode.ResolutionEquiv.refl D.toPDCode) rfl R =
      Iso.refl _ := by
  ext j i : 3; refine D.khovanovComplex_hom_ext hD R j fun S ↦ ?_
  rw [khovanovComplexι_comp_khovanovComplexIsoOfNegEq_hom_f,
    PDCode.ResolutionEquiv.refl_resolutionCubeIso hD R _ S.1]
  have hinv : S.1.inversions (PDCode.ResolutionEquiv.refl D.toPDCode).crossingEquiv = ∅ := by
    rw [PDCode.ResolutionEquiv.refl_crossingEquiv, Equiv.coe_refl, inversions_id]
  change _ = _ ≫ 𝟙 _
  rw [hinv, card_empty, pow_zero, one_smul, Category.comp_id, eqToIso.hom, eqToHom_refl,
    Category.id_comp, khovanovComplexι_def, khovanovComplexι_def,
    Functor.eqToHom_comp_cubeComplexι_assoc (h := by simp)]

/-- Composition law for `khovanovComplexIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
theorem trans_khovanovComplexIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (hD₃ : D₃.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (F : D₂.toPDCode.ResolutionEquiv D₃.toPDCode)
    (hneg₁₂ : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (hneg₂₃ : D₂.negativeCrossingCount = D₃.negativeCrossingCount) (R : Type u) [CommRing R] :
    khovanovComplexIsoOfNegEq hD₁ hD₃ (E.trans F) (hneg₁₂.trans hneg₂₃) R =
      khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg₁₂ R ≪≫
        khovanovComplexIsoOfNegEq hD₂ hD₃ F hneg₂₃ R := by
  ext j i : 3; refine D₁.khovanovComplex_hom_ext hD₁ R j fun S ↦ ?_
  change _ = _ ≫ ((khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg₁₂ R).hom j).f i ≫
    ((khovanovComplexIsoOfNegEq hD₂ hD₃ F hneg₂₃ R).hom j).f i
  rw [khovanovComplexι_comp_khovanovComplexIsoOfNegEq_hom_f,
    khovanovComplexι_comp_khovanovComplexIsoOfNegEq_hom_f_assoc]
  have hsign := neg_one_pow_card_inversions_comp (R := ℤ) E.crossingEquiv.toEmbedding
    F.crossingEquiv.injective S.1
  simp only [Equiv.coe_toEmbedding] at hsign
  have htrans := E.trans_resolutionCubeIso hD₁ hD₂ R
    (j - D₁.positiveCrossingCount + 2 * D₁.negativeCrossingCount) F hD₃ S.1
  have hk₁₂ := bracket_index_eq_of_neg_eq E hneg₁₂ j
  have hk₂₃ := bracket_index_eq_of_neg_eq F hneg₂₃ j
  have hsecond := khovanovComplexι_comp_khovanovComplexIsoOfNegEq_hom_f hD₂ hD₃ F hneg₂₃ R j i
    ⟨S.1.map E.crossingEquiv.toEmbedding, by rw [card_map, S.2, hneg₁₂]⟩
  simp only [Preadditive.zsmul_comp, Category.assoc] at hsecond ⊢; rw [hsecond]
  simp only [Preadditive.comp_zsmul, smul_smul, PDCode.ResolutionEquiv.trans_crossingEquiv,
    Equiv.coe_trans, hsign, htrans, Iso.trans_hom, eqToIso.hom, Category.assoc]
  congr 1; rw [Iso.cancel_iso_hom_left]
  have hnat : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂),
      (F.resolutionCubeIso hD₂ hD₃ R k₁ (S.1.map E.crossingEquiv.toEmbedding)).hom ≫
        eqToHom (congrArg (fun k ↦ (D₃.toPDCode.resolutionCube hD₃ R k).obj
          ((S.1.map E.crossingEquiv.toEmbedding).map F.crossingEquiv.toEmbedding)) hk) =
      eqToHom (congrArg (fun k ↦ (D₂.toPDCode.resolutionCube hD₂ R k).obj _) hk) ≫
        (F.resolutionCubeIso hD₂ hD₃ R k₂ _).hom := by rintro _ _ rfl; simp
  rw [← reassoc_of% (hnat _ _ hk₁₂)]; congr 1; rw [khovanovComplexι_def, khovanovComplexι_def]
  have htail : ∀ (k₁ k₂ k₃ : ℤ) (h₁₂ : k₁ = k₂) (h₂₃ : k₂ = k₃) (T₁ T₂ : Finset (Fin n₃))
      (hT : T₁ = T₂) (hS₁ : (#T₁ : ℤ) = i + D₃.negativeCrossingCount)
      (hS₂ : (#T₂ : ℤ) = i + D₃.negativeCrossingCount),
      eqToHom (congrArg ((D₃.toPDCode.resolutionCube hD₃ R k₁).obj) hT) ≫
        eqToHom (congrArg (fun k ↦ (D₃.toPDCode.resolutionCube hD₃ R k).obj T₂) (h₁₂.trans h₂₃)) ≫
        (D₃.toPDCode.resolutionCube hD₃ R k₃).cubeComplexι ⟨T₂, hS₂⟩ =
      eqToHom (congrArg (fun k ↦ (D₃.toPDCode.resolutionCube hD₃ R k).obj T₁) h₁₂) ≫
        eqToHom (congrArg (fun k ↦ (D₃.toPDCode.resolutionCube hD₃ R k).obj T₁) h₂₃) ≫
        (D₃.toPDCode.resolutionCube hD₃ R k₃).cubeComplexι ⟨T₁, hS₁⟩ := by
    rintro _ _ _ rfl rfl _ _ rfl _ _; simp
  have hmap : (S.1.map E.crossingEquiv.toEmbedding).map F.crossingEquiv.toEmbedding =
      S.1.map (E.trans F).crossingEquiv.toEmbedding := by simp [map_map]
  simpa only [Category.assoc] using
    (htail _ _ _ hk₁₂ hk₂₃ _ _ hmap _ _) =≫ eqToHom (D₃.khovanovComplex_X hD₃ R j i).symm

/-- Inverse law for `khovanovComplexIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
theorem symm_khovanovComplexIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount) (R : Type u) [CommRing R] :
    khovanovComplexIsoOfNegEq hD₂ hD₁ E.symm hneg.symm R =
      (khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg R).symm := by
  have h := trans_khovanovComplexIsoOfNegEq hD₁ hD₂ hD₁ E E.symm hneg hneg.symm R
  have hrefl : khovanovComplexIsoOfNegEq hD₁ hD₁ (E.trans E.symm) (hneg.trans hneg.symm) R =
      Iso.refl _ := by rw [PDCode.ResolutionEquiv.self_trans_symm, refl_khovanovComplexIsoOfNegEq]
  rw [hrefl] at h; exact Iso.ext (Iso.inv_ext' (congrArg Iso.hom h).symm)

/-- **Unshifted functorial transport of Khovanov cohomology**
(`\label{thm:khovanov-resolution-equiv-transport}`): when `n₋(D₁) = n₋(D₂)`, `E` induces a
functorial isomorphism `Kh^{i, j}(D₁; R) ≅ Kh^{i, j}(D₂; R)` in every bidegree `(i, j)`. -/
def khovanovHomologyIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) :
    D₁.khovanovHomology hD₁ R i j ≅ D₂.khovanovHomology hD₂ R i j :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (Pi.isoApp (khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg R) j)

/-- Identity law for `khovanovHomologyIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
@[simp] theorem refl_khovanovHomologyIsoOfNegEq {n : ℕ} {D : OrientedPDCode n}
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (i j : ℤ) :
    khovanovHomologyIsoOfNegEq hD hD (PDCode.ResolutionEquiv.refl D.toPDCode) rfl R i j =
      Iso.refl _ := by
  dsimp only [khovanovHomologyIsoOfNegEq]
  rw [refl_khovanovComplexIsoOfNegEq, Pi.isoApp_refl, Functor.mapIso_refl]; rfl

/-- Composition law for `khovanovHomologyIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
theorem trans_khovanovHomologyIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (hD₃ : D₃.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (F : D₂.toPDCode.ResolutionEquiv D₃.toPDCode)
    (hneg₁₂ : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (hneg₂₃ : D₂.negativeCrossingCount = D₃.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) :
    khovanovHomologyIsoOfNegEq hD₁ hD₃ (E.trans F) (hneg₁₂.trans hneg₂₃) R i j =
      khovanovHomologyIsoOfNegEq hD₁ hD₂ E hneg₁₂ R i j ≪≫
        khovanovHomologyIsoOfNegEq hD₂ hD₃ F hneg₂₃ R i j := by
  dsimp only [khovanovHomologyIsoOfNegEq]
  rw [trans_khovanovComplexIsoOfNegEq hD₁ hD₂ hD₃ E F hneg₁₂ hneg₂₃ R, Pi.isoApp_trans,
    Functor.mapIso_trans]

/-- Inverse law for `khovanovHomologyIsoOfNegEq`
(`\label{thm:khovanov-resolution-equiv-transport}`). -/
theorem symm_khovanovHomologyIsoOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) :
    khovanovHomologyIsoOfNegEq hD₂ hD₁ E.symm hneg.symm R i j =
      (khovanovHomologyIsoOfNegEq hD₁ hD₂ E hneg R i j).symm := by
  dsimp only [khovanovHomologyIsoOfNegEq]
  rw [symm_khovanovComplexIsoOfNegEq hD₁ hD₂ E hneg R, Pi.isoApp_symm, Functor.mapIso_symm]

/-- Unshifted `R`-linear equivalence `Kh^{i, j}(D₁; R) ≃ₗ[R] Kh^{i, j}(D₂; R)` when
`n₋(D₁) = n₋(D₂)`. -/
def khovanovHomologyLinearEquivOfNegEq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) :
    (D₁.khovanovHomology hD₁ R i j) ≃ₗ[R] (D₂.khovanovHomology hD₂ R i j) :=
  (khovanovHomologyIsoOfNegEq hD₁ hD₂ E hneg R i j).toLinearEquiv

/-- Forward evaluation of `khovanovHomologyLinearEquivOfNegEq`. -/
@[simp] theorem khovanovHomologyLinearEquivOfNegEq_apply (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) (x : D₁.khovanovHomology hD₁ R i j) :
    khovanovHomologyLinearEquivOfNegEq hD₁ hD₂ E hneg R i j x =
      (khovanovHomologyIsoOfNegEq hD₁ hD₂ E hneg R i j).hom x := (rfl)

/-- Inverse evaluation of `khovanovHomologyLinearEquivOfNegEq`. -/
@[simp] theorem khovanovHomologyLinearEquivOfNegEq_symm_apply (hD₁ : D₁.toPDCode.IsPlanar)
    (hD₂ : D₂.toPDCode.IsPlanar) (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] (i j : ℤ) (x : D₂.khovanovHomology hD₂ R i j) :
    (khovanovHomologyLinearEquivOfNegEq hD₁ hD₂ E hneg R i j).symm x =
      (khovanovHomologyIsoOfNegEq hD₁ hD₂ E hneg R i j).inv x := (rfl)

/-- When `n₋(D₁) = n₋(D₂)`, a resolution equivalence preserves `χ_q Kh` over every nontrivial
commutative ring `R` (`\label{thm:khovanov-resolution-equiv-transport}`). -/
theorem khovanovEulerChar_eq_of_neg_eq (hD₁ : D₁.toPDCode.IsPlanar) (hD₂ : D₂.toPDCode.IsPlanar)
    (E : D₁.toPDCode.ResolutionEquiv D₂.toPDCode)
    (hneg : D₁.negativeCrossingCount = D₂.negativeCrossingCount)
    (R : Type u) [CommRing R] [Nontrivial R] :
    D₁.khovanovEulerChar hD₁ R = D₂.khovanovEulerChar hD₂ R := by
  have hs : negativeCrossingShift D₁ D₂ = 0 := (negativeCrossingShift_eq_zero_iff D₁ D₂).mpr hneg
  rw [khovanovEulerChar_eq_negOnePow_smul_T_mul hD₁ hD₂ E R, hs]; simp

end ResolutionEquivTransport

section PlanarSymmetries

variable {n m : ℕ} (D : OrientedPDCode n)

private def relabelResolutionEquiv (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    D.toPDCode.ResolutionEquiv (D.relabel half cross).toPDCode :=
  (PDCode.ResolutionEquiv.relabel D.toPDCode half cross).trans
    (PDCode.ResolutionEquiv.ofEq (D.relabel_toPDCode half cross).symm)

/-- Canonical bigraded isomorphism of normalized Khovanov complexes under `relabel`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovComplexRelabelIso (hD : D.toPDCode.IsPlanar)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (R : Type u) [CommRing R] :
    D.khovanovComplex hD R ≅
      (D.relabel half cross).khovanovComplex (by simpa using hD) R :=
  khovanovComplexIsoOfNegEq hD _ (relabelResolutionEquiv D half cross)
    (D.negativeCrossingCount_relabel half cross).symm R

/-- Canonical bigraded Khovanov cohomology isomorphism under `relabel`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovHomologyRelabelIso (hD : D.toPDCode.IsPlanar)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (R : Type u) [CommRing R] (i j : ℤ) :
    D.khovanovHomology hD R i j ≅
      (D.relabel half cross).khovanovHomology (by simpa using hD) R i j :=
  khovanovHomologyIsoOfNegEq hD _ (relabelResolutionEquiv D half cross)
    (D.negativeCrossingCount_relabel half cross).symm R i j

/-- Relabelling half-edges and crossings preserves the graded Khovanov Euler characteristic. -/
@[simp] theorem khovanovEulerChar_relabel (hD : D.toPDCode.IsPlanar)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (R : Type u) [CommRing R] [Nontrivial R] :
    (D.relabel half cross).khovanovEulerChar (by simpa using hD) R =
      D.khovanovEulerChar hD R :=
  (khovanovEulerChar_eq_of_neg_eq hD _ (relabelResolutionEquiv D half cross)
    (D.negativeCrossingCount_relabel half cross).symm R).symm

private def rotateCrossingResolutionEquiv (c : Fin n) :
    D.toPDCode.ResolutionEquiv (D.rotateCrossing c).toPDCode :=
  (PDCode.ResolutionEquiv.rotateCrossing D.toPDCode c).trans
    (PDCode.ResolutionEquiv.ofEq (D.toPDCode_rotateCrossing c).symm)

/-- Canonical bigraded isomorphism of normalized Khovanov complexes under `rotateCrossing`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovComplexRotateCrossingIso (hD : D.toPDCode.IsPlanar) (c : Fin n)
    (R : Type u) [CommRing R] :
    D.khovanovComplex hD R ≅
      (D.rotateCrossing c).khovanovComplex (by simpa using hD) R :=
  khovanovComplexIsoOfNegEq hD _ (rotateCrossingResolutionEquiv D c)
    (negativeCrossingCount_rotateCrossing D c).symm R

/-- Canonical bigraded Khovanov cohomology isomorphism under `rotateCrossing`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovHomologyRotateCrossingIso (hD : D.toPDCode.IsPlanar) (c : Fin n)
    (R : Type u) [CommRing R] (i j : ℤ) :
    D.khovanovHomology hD R i j ≅
      (D.rotateCrossing c).khovanovHomology (by simpa using hD) R i j :=
  khovanovHomologyIsoOfNegEq hD _ (rotateCrossingResolutionEquiv D c)
    (negativeCrossingCount_rotateCrossing D c).symm R i j

/-- Rotating the starting slot of crossing `c` preserves the graded Khovanov Euler
characteristic. -/
@[simp] theorem khovanovEulerChar_rotateCrossing (hD : D.toPDCode.IsPlanar) (c : Fin n)
    (R : Type u) [CommRing R] [Nontrivial R] :
    (D.rotateCrossing c).khovanovEulerChar (by simpa using hD) R =
      D.khovanovEulerChar hD R :=
  (khovanovEulerChar_eq_of_neg_eq hD _ (rotateCrossingResolutionEquiv D c)
    (negativeCrossingCount_rotateCrossing D c).symm R).symm

/-- Canonical bigraded isomorphism `C^{•, *}(D.reverse; R) ≅ C^{•, *}(D; R)` under global
orientation reversal (`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovComplexReverseIso (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] :
    D.reverse.khovanovComplex (by simpa using hD) R ≅ D.khovanovComplex hD R :=
  khovanovComplexIsoOfNegEq (by simpa using hD) hD
    (PDCode.ResolutionEquiv.ofEq D.reverse_toPDCode) D.negativeCrossingCount_reverse R

/-- Canonical bigraded Khovanov cohomology isomorphism `Kh^{i, j}(D.reverse; R) ≅ Kh^{i, j}(D; R)`
under global orientation reversal (`\label{cor:khovanov-relabel-rotate-reverse}`). -/
def khovanovHomologyReverseIso (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (i j : ℤ) :
    D.reverse.khovanovHomology (by simpa using hD) R i j ≅ D.khovanovHomology hD R i j :=
  khovanovHomologyIsoOfNegEq (by simpa using hD) hD
    (PDCode.ResolutionEquiv.ofEq D.reverse_toPDCode) D.negativeCrossingCount_reverse R i j

/-- Global orientation reversal preserves `χ_q Kh` over every nontrivial commutative ring `R`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
@[simp] theorem khovanovEulerChar_reverse (hD : D.toPDCode.IsPlanar)
    (R : Type u) [CommRing R] [Nontrivial R] :
    D.reverse.khovanovEulerChar (by simpa using hD) R = D.khovanovEulerChar hD R :=
  khovanovEulerChar_eq_of_neg_eq (by simpa using hD) hD
    (PDCode.ResolutionEquiv.ofEq D.reverse_toPDCode) D.negativeCrossingCount_reverse R

end PlanarSymmetries

section HopfLink

open OrientedPDCode

private def hopfAntiparallelOrient (p : Fin 2 × Fin 4) : Bool :=
  Bool.xor (decide (p.2 = 1 ∨ p.2 = 2)) (Bool.xor (decide (p.1 = 1)) (decide (p.2.val % 2 = 1)))

/-- **Antiparallel (negative) Hopf link diagram** `H_-`
(`\label{cor:khovanov-relabel-rotate-reverse}`): obtained from the canonical positive Hopf link
`TauCeti.OrientedPDCode.hopfLinkPDCode` (`PaperLib.KnotTheory.PDCode.Benchmarks`) by reversing
the orientation of one component while keeping the exact same underlying unoriented `PDCode`,
giving `n₊ = 0`, `n₋ = 2`, and `w = -2`. -/
def hopfLinkAntiparallelPDCode : OrientedPDCode 2 where
  toPDCode := hopfLinkPDCode.toPDCode
  orientation h := hopfAntiparallelOrient ((PDCode.crossingSlotEquiv 2).symm h)
  orientation_edgePair h := by
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
    rw [edgePair_hopfLinkPDCode_apply, symm_apply_apply, symm_apply_apply]
    fin_cases c <;> fin_cases s <;> decide
  orientation_oppositeCrossingSlot c s := by
    have hh : hopfLinkPDCode.toPDCode.halfEdge = 1 := by
      rw [hopfLinkPDCode_def]; exact BraidWord.halfEdge_closure _
    rw [hh, one_apply, one_apply, symm_apply_apply, symm_apply_apply]
    fin_cases c <;> fin_cases s <;> simp [hopfAntiparallelOrient, PDCode.oppositeCrossingSlot_apply]
  crossinglessComponents := 0
  card_crossinglessComponents := by simp [crossinglessComponentCount_hopfLinkPDCode]

/-- Underlying unoriented diagram of `hopfLinkAntiparallelPDCode` equals
`hopfLinkPDCode.toPDCode`. -/
@[simp] theorem hopfLinkAntiparallelPDCode_toPDCode :
    hopfLinkAntiparallelPDCode.toPDCode = hopfLinkPDCode.toPDCode := (rfl)

/-- Planarity of `hopfLinkAntiparallelPDCode`, inherited directly from `isPlanar_hopfLinkPDCode`. -/
theorem isPlanar_hopfLinkAntiparallelPDCode : hopfLinkAntiparallelPDCode.toPDCode.IsPlanar :=
  isPlanar_hopfLinkPDCode

/-- Orientation assignment of `hopfLinkAntiparallelPDCode` at crossing `c` and slot `s`. -/
@[simp] theorem hopfLinkAntiparallelPDCode_orientation_crossing (c : Fin 2) (s : Fin 4) :
    hopfLinkAntiparallelPDCode.orientation (PDCode.crossingSlotEquiv 2 (c, s)) =
      Bool.xor (decide (s = 1 ∨ s = 2)) (Bool.xor (decide (c = 1)) (decide (s.val % 2 = 1))) := by
  simp [hopfLinkAntiparallelPDCode, hopfAntiparallelOrient]

/-- The positive Hopf link `hopfLinkPDCode` has `2` positive crossings. -/
@[simp] theorem positiveCrossingCount_hopfLinkPDCode :
    hopfLinkPDCode.positiveCrossingCount = 2 := by
  have h1 := hopfLinkPDCode.positiveCrossingCount_add_negativeCrossingCount
  have h2 := hopfLinkPDCode.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount
  rw [writhe_hopfLinkPDCode] at h2; omega

/-- The positive Hopf link `hopfLinkPDCode` has `0` negative crossings. -/
@[simp] theorem negativeCrossingCount_hopfLinkPDCode :
    hopfLinkPDCode.negativeCrossingCount = 0 := by
  have h1 := hopfLinkPDCode.positiveCrossingCount_add_negativeCrossingCount
  have h2 := positiveCrossingCount_hopfLinkPDCode; omega

/-- Every crossing of `hopfLinkAntiparallelPDCode` has negative sign `-1`. -/
@[simp] theorem crossingSign_hopfLinkAntiparallelPDCode (c : Fin 2) :
    hopfLinkAntiparallelPDCode.crossingSign c = -1 := by
  rw [crossingSign_eq_neg_one_iff]
  have hh : hopfLinkPDCode.toPDCode.halfEdge = 1 := by
    rw [hopfLinkPDCode_def]; exact BraidWord.halfEdge_closure _
  have ho : hopfLinkPDCode.toPDCode.overPair c = true := by
    rw [hopfLinkPDCode_def, BraidWord.overPair_closure]; fin_cases c <;> decide
  simp only [PDCode.crossing_apply, hopfLinkAntiparallelPDCode_toPDCode, hh, one_apply, ho,
    hopfLinkAntiparallelPDCode_orientation_crossing]
  fin_cases c <;> decide

/-- `hopfLinkAntiparallelPDCode` has `0` positive crossings. -/
@[simp] theorem positiveCrossingCount_hopfLinkAntiparallelPDCode :
    hopfLinkAntiparallelPDCode.positiveCrossingCount = 0 := by
  simp [positiveCrossingCount_def]

/-- `hopfLinkAntiparallelPDCode` has `2` negative crossings. -/
@[simp] theorem negativeCrossingCount_hopfLinkAntiparallelPDCode :
    hopfLinkAntiparallelPDCode.negativeCrossingCount = 2 := by
  simp [negativeCrossingCount_def]

/-- `hopfLinkAntiparallelPDCode` has writhe `-2`. -/
@[simp] theorem writhe_hopfLinkAntiparallelPDCode : hopfLinkAntiparallelPDCode.writhe = -2 := by
  simp [writhe_def]

/-- Reversing one component of `hopfLinkPDCode` gives `Δn₋(H_+, H_-) = 2`. -/
@[simp] theorem negativeCrossingShift_hopfLinkPDCode_antiparallel :
    negativeCrossingShift hopfLinkPDCode hopfLinkAntiparallelPDCode = 2 := by
  rw [negativeCrossingShift_def, negativeCrossingCount_hopfLinkAntiparallelPDCode,
    negativeCrossingCount_hopfLinkPDCode]; norm_num

/-- Non-vanishing of `Δn₋(H_+, H_-)` under single-component orientation reversal. -/
theorem negativeCrossingShift_hopfLinkPDCode_antiparallel_ne_zero :
    negativeCrossingShift hopfLinkPDCode hopfLinkAntiparallelPDCode ≠ 0 := by
  rw [negativeCrossingShift_hopfLinkPDCode_antiparallel]; decide

/-- **Shifted Khovanov cochain-complex isomorphism on the Hopf link**
(`\label{cor:khovanov-relabel-rotate-reverse}`): `C^{•, j}(H_+; R) ≅ C^{•, j - 6}(H_-; R)[-2]`. -/
def khovanovComplexHopfLinkShiftIso (R : Type u) [CommRing R] (j : ℤ) :
    hopfLinkPDCode.khovanovComplex isPlanar_hopfLinkPDCode R j ≅
      (hopfLinkAntiparallelPDCode.khovanovComplex isPlanar_hopfLinkAntiparallelPDCode R (j - 6))⟦
        (-2 : ℤ)⟧ :=
  khovanovComplexShiftTransportIso isPlanar_hopfLinkPDCode isPlanar_hopfLinkAntiparallelPDCode
    (PDCode.ResolutionEquiv.refl hopfLinkPDCode.toPDCode) R j ≪≫
    eqToIso (by rw [negativeCrossingShift_hopfLinkPDCode_antiparallel]; norm_num)

/-- **Shifted Khovanov cohomology isomorphism on the Hopf link**
(`\label{cor:khovanov-relabel-rotate-reverse}`): `Kh^{i, j}(H_+; R) ≅ Kh^{i - 2, j - 6}(H_-; R)`. -/
def khovanovHomologyHopfLinkShiftIso (R : Type u) [CommRing R] (i j : ℤ) :
    hopfLinkPDCode.khovanovHomology isPlanar_hopfLinkPDCode R i j ≅
      hopfLinkAntiparallelPDCode.khovanovHomology isPlanar_hopfLinkAntiparallelPDCode R
        (i - 2) (j - 6) :=
  khovanovHomologyShiftTransportIso isPlanar_hopfLinkPDCode isPlanar_hopfLinkAntiparallelPDCode
    (PDCode.ResolutionEquiv.refl hopfLinkPDCode.toPDCode) R i j ≪≫
    eqToIso (by rw [negativeCrossingShift_hopfLinkPDCode_antiparallel]; norm_num)

/-- Over every nontrivial commutative ring `R`, `χ_q Kh(H_+; R) = q⁶ χ_q Kh(H_-; R)`
(`\label{cor:khovanov-relabel-rotate-reverse}`). -/
theorem khovanovEulerChar_hopfLinkPDCode_eq_T_six_mul
    (R : Type u) [CommRing R] [Nontrivial R] :
    hopfLinkPDCode.khovanovEulerChar isPlanar_hopfLinkPDCode R =
      T 6 * hopfLinkAntiparallelPDCode.khovanovEulerChar isPlanar_hopfLinkAntiparallelPDCode R := by
  have h := khovanovEulerChar_eq_negOnePow_smul_T_mul isPlanar_hopfLinkPDCode
    isPlanar_hopfLinkAntiparallelPDCode (PDCode.ResolutionEquiv.refl _) R
  rw [negativeCrossingShift_hopfLinkPDCode_antiparallel,
    show ((2 : ℤ).negOnePow : ℤ) = 1 by decide, one_smul] at h
  simpa only [show (3 * 2 : ℤ) = 6 by norm_num] using h

/-- Over `ℤ`, `χ_q Kh(H_+; ℤ) = 1 + q² + q⁴ + q⁶`. -/
theorem khovanovEulerChar_hopfLinkPDCode_int :
    hopfLinkPDCode.khovanovEulerChar isPlanar_hopfLinkPDCode ℤ =
      1 + T 2 + T 4 + T 6 := by
  rw [hopfLinkPDCode.khovanovEulerChar_eq_mul_eval₂_jonesPolynomial isPlanar_hopfLinkPDCode ℤ
    (by simp [componentCount_hopfLinkPDCode]), jonesPolynomial_hopfLinkPDCode]
  have heval : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-genericUnit ℤ) (-T 1 - T 5) = T 1 + T 5 := by
    simp only [map_sub, map_neg, eval₂_T, Odd.neg_zpow (by decide : Odd (1 : ℤ)),
      Odd.neg_zpow (by decide : Odd (5 : ℤ)), Units.val_neg, genericUnit_zpow_val, neg_neg,
      sub_neg_eq_add]
  rw [heval]; simp only [add_mul, mul_add, ← T_add]; norm_num; ring

/-- Over `ℤ`, `χ_q Kh(H_-; ℤ) = q⁻⁶ + q⁻⁴ + q⁻² + 1`. -/
theorem khovanovEulerChar_hopfLinkAntiparallelPDCode_int :
    hopfLinkAntiparallelPDCode.khovanovEulerChar isPlanar_hopfLinkAntiparallelPDCode ℤ =
      T (-6) + T (-4) + T (-2) + 1 := by
  have h := congrArg (fun p : ℤ[T;T⁻¹] ↦ T (-6) * p)
    (khovanovEulerChar_hopfLinkPDCode_eq_T_six_mul ℤ)
  rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul,
    khovanovEulerChar_hopfLinkPDCode_int] at h
  rw [← h]; simp only [mul_add, mul_one, ← T_add]; norm_num

/-- **Nontriviality of the sublink orientation shift on the Hopf link**
(`\label{cor:khovanov-relabel-rotate-reverse}`): `χ_q Kh(H_+; ℤ) ≠ χ_q Kh(H_-; ℤ)`. -/
theorem khovanovEulerChar_hopfLinkPDCode_ne_antiparallel :
    hopfLinkPDCode.khovanovEulerChar isPlanar_hopfLinkPDCode ℤ ≠
      hopfLinkAntiparallelPDCode.khovanovEulerChar isPlanar_hopfLinkAntiparallelPDCode ℤ := by
  intro h; have h6 := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 6) h
  rw [khovanovEulerChar_hopfLinkPDCode_int,
    khovanovEulerChar_hopfLinkAntiparallelPDCode_int, ← T_zero] at h6
  simp only [AddMonoidAlgebra.coeff_add, T, AddMonoidAlgebra.coeff_single] at h6; norm_num at h6

end HopfLink

end PaperLib.KnotTheory.Khovanov
