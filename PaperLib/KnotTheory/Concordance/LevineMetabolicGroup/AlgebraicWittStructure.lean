module

public import PaperLib.KnotTheory.Concordance.LevineAlgebraicGroup.MetabolicSeifertTristramLevineHom

import PaperLib.KnotTheory.Concordance.LevineMetabolicGroup.WittTransposeCancel

/-!
# Transpose Invariance and Witt Structure on Levine's Algebraic Concordance Group

Extends the canonical `KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix` and
`KnotTheory.ConcordanceTorusVassiliev.AlgebraicConcordanceGroup` carriers with knot Seifert
transposition `knotSeifertTranspose`, proving transpose concordance `[Xᵀ] = [X]` and the inverse
formula `-[X] = [-Xᵀ]` via `WittTransposeCancel` under standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.ConcordanceUnknotLegend.knotSeifertTranspose`: transposition on the
  canonical `KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix` carrier.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `algebraicConcordant_knotSeifertTranspose`, `mk_knotSeifertTranspose`, and
  `neg_mk_eq_neg_knotSeifertTranspose`: transpose invariance `[Xᵀ] = [X]` and `-[X] = [-Xᵀ]` in
  `AlgebraicConcordanceGroup`.
- `isMetabolicSeifertMatrix_figureEight_add_self`: metabolicity of `4₁ ⊕ 4₁`.

## References

- J. Levine, *Knot cobordism groups in codimension two*, Comment. Math. Helv. **44** (1969),
  229–244.
- J. Levine, *Invariants of knot cobordism*, Invent. Math. **8** (1969), 98–110.
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics **175**,
  Springer, 1997, Chapter 8.
-/

public section

open Matrix
open TauCeti.KnotTheory
open KnotTheory.ConcordanceTorusVassiliev (AlgebraicConcordanceGroup mk)

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

/-! ### Transpose Concordance on `AlgebraicConcordanceGroup` -/
section TransposeStructure

/-- Transposition of a canonical `KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix`. -/
def knotSeifertTranspose (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix :=
  ⟨IntegralSquareMatrix.transpose X.val, by
    rcases X with ⟨⟨n, V⟩, hV⟩
    rw [IntegralSquareMatrix.transpose_mk]
    dsimp only
    rw [show Vᵀ - (Vᵀ)ᵀ = -(V - Vᵀ) by ext i j; simp, Matrix.det_neg, Fintype.card_fin,
      (KnotTheory.ConcordanceTorusVassiliev.even_of_det_sub_transpose_eq_one hV).neg_one_pow,
      one_mul, hV]⟩

/-- Underlying integral square matrix of `knotSeifertTranspose X`. -/
@[simp, grind =] theorem knotSeifertTranspose_val
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    (knotSeifertTranspose X).val = IntegralSquareMatrix.transpose X.val := by
  rw [knotSeifertTranspose]

/-- Every canonical knot Seifert matrix is algebraically concordant to its transpose. -/
theorem algebraicConcordant_knotSeifertTranspose
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    IntegralSquareMatrix.AlgebraicallyConcordant X.val (knotSeifertTranspose X).val := by
  rw [knotSeifertTranspose_val]
  exact algebraicallyConcordant_transpose X.val X.det_sub_transpose_ne_zero

/-- Transpose invariance in `AlgebraicConcordanceGroup`: `mk (knotSeifertTranspose X) = mk X`. -/
@[simp, grind =] theorem mk_knotSeifertTranspose
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    mk (knotSeifertTranspose X) = mk X :=
  KnotTheory.ConcordanceTorusVassiliev.mk_eq_mk_iff_algebraicallyConcordant.mpr
    (algebraicConcordant_knotSeifertTranspose X).symm

/-- Negation commutes with transpose in `AlgebraicConcordanceGroup`: `-[X] = [-Xᵀ]`. -/
theorem neg_mk_eq_neg_knotSeifertTranspose
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    -mk X = mk (-knotSeifertTranspose X) := by
  rw [← mk_knotSeifertTranspose X, KnotTheory.ConcordanceTorusVassiliev.mk_neg]

/-- The orthogonal sum `figureEight + figureEight` is metabolic. -/
theorem isMetabolicSeifertMatrix_figureEight_add_self :
    TauCeti.KnotTheory.IsMetabolicSeifertMatrix
      (KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight +
        KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight).val.2 := by
  refine (KnotTheory.ConcordanceTorusVassiliev.mk_eq_zero_iff _).mp ?_
  rw [KnotTheory.ConcordanceTorusVassiliev.mk_add]
  exact KnotTheory.ConcordanceTorusVassiliev.mk_figureEight_add_mk_figureEight

end TransposeStructure

end PaperLib.KnotTheory.ConcordanceUnknotLegend
