module

public import PaperLib.KnotTheory.Concordance.LevineMetabolicGroup.AlgebraicWittGroup
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import TauCeti.KnotTheory.TristramLevine.Averaged

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic
import PaperLib.KnotTheory.Slice.FoxMilnor
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.TristramLevine.Alexander
import TauCeti.KnotTheory.TristramLevine.Basic

/-!
# Levine--Tristram Signature Vanishing and Nullity Additivity on Canonical `𝒢_ℤ`

Extends the canonical `KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom` concordance
homomorphism with orthogonal-sum additivity of Tristram--Levine nullities on canonical
`KnotSeifertMatrix`, metabolic vanishing of both averaged and unaveraged signatures, `S`-equivalence
invariance of nullities, prime-power coincidence, and trefoil/figure-eight separation witnesses
under standard Lean axioms.

## Main results (in `PaperLib.KnotTheory.ConcordanceUnknotLegend`)

- `tristramLevineNullity_knotAdd`: orthogonal-sum additivity of Tristram--Levine nullities on
  `KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix`.
- `averagedTristramLevineSignature_eq_zero_of_isMetabolic` and
  `tristramLevineSignature_eq_zero_of_isMetabolic`: metabolic signature vanishing on canonical
  knot Seifert matrices.
- `levineTristramSignature_metabolicZero_hom`: combined metabolic vanishing, nullity
  invariance/additivity, prime-power homomorphism law, and `3₁`/`4₁` separation.

## References

- J. Levine, *Invariants of knot cobordism*, Invent. Math. **8** (1969), 98–110.
- A. G. Tristram, *Some cobordism invariants for links*, Proc. Cambridge Philos. Soc. **66**
  (1969), 251–264.
- C. Livingston, *A survey of classical knot concordance*, in *Handbook of Knot Theory*,
  Elsevier, 2005, 319–347.
-/

public section

open Matrix LaurentPolynomial
open TauCeti.KnotTheory
open KnotTheory.ConcordanceTorusVassiliev (AlgebraicConcordanceGroup mk
  tristramLevineSignatureHom)

namespace PaperLib.KnotTheory.ConcordanceUnknotLegend

open IntegralSquareMatrix (orthogonalSum_mk)

/-! ### Levine--Tristram signatures and nullity additivity -/
section SignaturesAndNullities

private lemma map_fromBlocks_zero_submatrix_intCast {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) : ((fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm).map ((↑) : ℤ → ℝ) = (fromBlocks (A.map ((↑) : ℤ → ℝ)) 0 0
        (B.map ((↑) : ℤ → ℝ))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp only [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ Int.cast_zero]

/-- Orthogonal-sum additivity of the Tristram–Levine nullity on canonical `KnotSeifertMatrix`. -/
theorem tristramLevineNullity_knotAdd
    (X Y : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : ℂ) :
    tristramLevineNullity ((X + Y).val.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineNullity (X.val.2.map ((↑) : ℤ → ℝ)) ω +
        tristramLevineNullity (Y.val.2.map ((↑) : ℤ → ℝ)) ω := by
  rcases X with ⟨⟨nx, VX⟩, hX⟩; rcases Y with ⟨⟨ny, VY⟩, hY⟩
  rw [KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.add_val]; dsimp only
  rw [orthogonalSum_mk, map_fromBlocks_zero_submatrix_intCast,
    tristramLevineNullity_submatrix_equiv_self, tristramLevineNullity_fromBlocks_zero]

/-- Metabolic vanishing of the averaged Tristram–Levine signature on canonical `KnotSeifertMatrix`.
-/
theorem averagedTristramLevineSignature_eq_zero_of_isMetabolic
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : Circle)
    (hmet : IsMetabolicSeifertMatrix X.val.2) :
    averagedTristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  rw [← KnotTheory.ConcordanceTorusVassiliev.coe_tristramLevineSignatureHom_mk,
    (KnotTheory.ConcordanceTorusVassiliev.mk_eq_zero_iff X).mpr hmet, map_zero, Int.cast_zero]

/-- Metabolic vanishing of the unaveraged Tristram–Levine signature on `KnotSeifertMatrix`. -/
theorem tristramLevineSignature_eq_zero_of_isMetabolic
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : Circle)
    (hω : ω = 1 ∨ eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander X.val.2) ≠ 0)
    (hmet : IsMetabolicSeifertMatrix X.val.2) :
    tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω = 0 :=
  hmet.tristramLevineSignature_map_eq_zero ω hω

/-- **Levine–Tristram Signature Vanishing and Concordance Homomorphism Theorem**:
metabolic vanishing of both unaveraged and averaged signatures, `S`-equivalence invariance and
orthogonal-sum additivity of nullities, homomorphism law and prime-power agreement on
`tristramLevineSignatureHom : 𝒢_ℤ →+ ℤ`, and trefoil/figure-eight separating witnesses. -/
theorem levineTristramSignature_metabolicZero_hom :
    (∀ (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : Circle),
      (ω = 1 ∨ eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander X.val.2) ≠ 0) →
      IsMetabolicSeifertMatrix X.val.2 →
      tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω = 0) ∧
    (∀ (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : Circle),
      IsMetabolicSeifertMatrix X.val.2 →
      averagedTristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω = 0) ∧
    (∀ {X Y : IntegralSquareMatrix}, IntegralSquareMatrix.SEquivalent X Y →
      ∀ {ω : ℂ}, ω ≠ 1 → tristramLevineNullity (X.2.map ((↑) : ℤ → ℝ)) ω =
        tristramLevineNullity (Y.2.map ((↑) : ℤ → ℝ)) ω) ∧
    (∀ (X Y : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) (ω : ℂ),
      tristramLevineNullity ((X + Y).val.2.map ((↑) : ℤ → ℝ)) ω =
        tristramLevineNullity (X.val.2.map ((↑) : ℤ → ℝ)) ω +
          tristramLevineNullity (Y.val.2.map ((↑) : ℤ → ℝ)) ω) ∧
    (∀ (ω : Circle) (x y : AlgebraicConcordanceGroup),
      tristramLevineSignatureHom ω (x + y) =
        tristramLevineSignatureHom ω x + tristramLevineSignatureHom ω y) ∧
    (∀ {p : ℕ}, p.Prime → ∀ (m : ℕ) {ω : Circle}, ω ^ (p ^ m) = 1 →
      ∀ (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix),
        averagedTristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω =
          (tristramLevineSignature (X.val.2.map ((↑) : ℤ → ℝ)) ω : ℚ)) ∧
    (tristramLevineSignatureHom (-1)
        (mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.trefoil) = -2 ∧
      ∀ ω : Circle, tristramLevineSignatureHom ω
        (mk KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.figureEight) = 0) :=
  ⟨tristramLevineSignature_eq_zero_of_isMetabolic,
    averagedTristramLevineSignature_eq_zero_of_isMetabolic,
    fun hXY _ hω ↦ hXY.tristramLevineNullity_eq hω,
    tristramLevineNullity_knotAdd,
    fun ω x y ↦ (tristramLevineSignatureHom ω).map_add x y,
    fun {_} hp m {_} hω X ↦ by
      rw [← KnotTheory.ConcordanceTorusVassiliev.coe_tristramLevineSignatureHom_mk,
        KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_eq_of_pow_prime_pow_eq_one
          hp hω X],
    ⟨KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_neg_one_mk_trefoil,
      KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_mk_figureEight⟩⟩

/-- Two canonical knot Seifert matrices `X, Y` are algebraically concordant if and only if the
difference matrix `X - Y` is metabolic. -/
theorem algebraicConcordant_iff_isMetabolicSeifertMatrix_sub
    (X Y : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix) :
    IntegralSquareMatrix.AlgebraicallyConcordant X.val Y.val ↔
      IsMetabolicSeifertMatrix (X - Y).val.2 := by
  rw [← KnotTheory.ConcordanceTorusVassiliev.metabolicConcordant_iff_algebraicallyConcordant,
    KnotTheory.ConcordanceTorusVassiliev.metabolicConcordant_iff,
    KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.sub_val]

/-- Every canonical negative-amphicheiral matrix `negAmphicheiral a` has metabolic double
`negAmphicheiral a + negAmphicheiral a`. -/
theorem isMetabolicSeifertMatrix_negAmphicheiral_add_self (a : ℤ) :
    IsMetabolicSeifertMatrix
      ((KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral a +
        KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral a).val.2) := by
  refine (KnotTheory.ConcordanceTorusVassiliev.mk_eq_zero_iff _).mp ?_
  rw [KnotTheory.ConcordanceTorusVassiliev.mk_add]
  exact KnotTheory.ConcordanceTorusVassiliev.mk_negAmphicheiral_add_self a

/-- Every canonical negative-amphicheiral matrix `negAmphicheiral a` has vanishing unaveraged
Levine--Tristram signature at `ω = 1` and away from roots of `Δ(ω)`. -/
theorem tristramLevineSignature_negAmphicheiral_eq_zero (a : ℤ) (ω : Circle)
    (hω : ω = 1 ∨ eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
      (alexander (KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral
        a).val.2) ≠ 0) :
    tristramLevineSignature
      ((KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral
        a).val.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  rcases hω with rfl | hΔ
  · exact tristramLevineSignature_one _
  · rw [← KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_eq_of_alexander_ne_zero
      hΔ, KnotTheory.ConcordanceTorusVassiliev.tristramLevineSignatureHom_mk_negAmphicheiral]

/-- Every metabolic knot Seifert matrix maps to `0` under `tristramLevineSignatureHom ω`. -/
theorem levineTristramSignatureHom_eq_zero_of_isMetabolic
    (X : KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix)
    (hmet : IsMetabolicSeifertMatrix X.val.2) (ω : Circle) :
    tristramLevineSignatureHom ω (mk X) = 0 := by
  rw [(KnotTheory.ConcordanceTorusVassiliev.mk_eq_zero_iff X).mpr hmet, map_zero]

-- Non-degenerate witness: `negAmphicheiral 2` has exact order `2`, metabolic double, and
-- determinant `17`.
example :
    addOrderOf (mk (KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral 2)) =
      2 ∧
    IsMetabolicSeifertMatrix
      ((KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral 2 +
        KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral 2).val.2) ∧
    ((KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral 2).val.2 +
      (KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral
        2).val.2ᵀ).det.natAbs = 17 := by
  refine ⟨KnotTheory.ConcordanceTorusVassiliev.addOrderOf_mk_negAmphicheiral (by decide),
    isMetabolicSeifertMatrix_negAmphicheiral_add_self 2, ?_⟩
  rw [KnotTheory.ConcordanceTorusVassiliev.KnotSeifertMatrix.negAmphicheiral_val]
  simpa using KnotTheory.ConcordanceTorusVassiliev.knotDeterminant_negAmphicheiralMatrix 2

end SignaturesAndNullities

end PaperLib.KnotTheory.ConcordanceUnknotLegend
