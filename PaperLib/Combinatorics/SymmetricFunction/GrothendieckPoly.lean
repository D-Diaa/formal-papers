module

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchurGysin
public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns

/-!
# Symmetric Laurent Polynomials and Stable Grothendieck Polynomials

Symmetric Laurent polynomials `PaperLib.Combinatorics.SymmetricFunction.SymmetricLaurent R r`
obtained by localizing `MvPolynomial.symmetricSubalgebra (Fin r) R` away from the determinant
polynomial `detSym R r = ∏ i, X i`, the contragredient dual involution `dualEquiv`
($x_i \mapsto x_i^{-1}$) and dual Schur family `dualSchur`, Littlewood–Richardson closure of the
box-bounded filtration `dualSchurBoxSpan`, and Weyl-type bialternant stable Grothendieck polynomials
`grothendieckSym` with their inverted specializations `grothendieckOneSubInv`
($x_i \mapsto 1 - x_i^{-1}$).

## Main declarations

- `PaperLib.YoungDiagram.rowAddOne`, `PaperLib.YoungDiagram.rowAddOne_def`,
  `PaperLib.YoungDiagram.colLen_zero_rowAddOne_le`,
  `PaperLib.YoungDiagram.rowLen_rowAddOne_of_lt`, `PaperLib.YoungDiagram.rowLen_rowAddOne_of_le`.
- `PaperLib.Combinatorics.SymmetricFunction.detSym`,
  `PaperLib.Combinatorics.SymmetricFunction.SymmetricLaurent`,
  `PaperLib.Combinatorics.SymmetricFunction.ofSym`,
  `PaperLib.Combinatorics.SymmetricFunction.ofSym_injective`,
  `PaperLib.Combinatorics.SymmetricFunction.dualEquiv`,
  `PaperLib.Combinatorics.SymmetricFunction.dualEquiv_dualEquiv`,
  `PaperLib.Combinatorics.SymmetricFunction.dualEquiv_detSym`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchur`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchur_eq_detSym_zpow_mul_boxComplement`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchur_rectangle_eq_invSelf_detSym_pow`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchurBoxSpan`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchurBoxSpan_mono`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchurBoxSpan_mul_mem`,
  `PaperLib.Combinatorics.SymmetricFunction.invSelf_detSym_mul_dualSchur`,
  `PaperLib.Combinatorics.SymmetricFunction.detSym_mul_dualSchur`,
  `PaperLib.Combinatorics.SymmetricFunction.linearIndependent_dualSchur`,
  `PaperLib.Combinatorics.SymmetricFunction.dualSchurBoxBasis`.
- `PaperLib.Combinatorics.SymmetricFunction.grothendieckAlternant`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckAlternant_eq_sum_alternant`,
  `PaperLib.Combinatorics.SymmetricFunction.isRegular_staircaseAlt`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckSym`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckSym_eq_zero_of_lt_colLen`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckSym_mul_staircaseAlt`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckSym_bot`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckSym_one_eq_one_sub_prod`,
  `PaperLib.Combinatorics.SymmetricFunction.schurSymBasis_repr_grothendieckSym_eq_zero`,
  `PaperLib.Combinatorics.SymmetricFunction.symSubstOneSub`,
  `PaperLib.Combinatorics.SymmetricFunction.symSubstOneSub_symSubstOneSub`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_eq_zero_of_lt_colLen`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubSchurCoeff`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_eq_sum_dualSchur_of_rowLen_le`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_eq_sum_dualSchur`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_mem_dualSchurBoxSpan`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_bot`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_one_eq_one_sub_invSelf_detSym`,
  `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv_one_eq_one_sub_dualSchur`.
-/

public section

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram

/-- Adding one box to each of the first `r` rows of a Young diagram `μ` (and truncating any rows
past index `r`). -/
def rowAddOne (r : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin r ↦ μ.rowLen i + 1)
    (fun _ _ hij ↦ Nat.add_le_add_right (μ.rowLen_anti _ _ hij) 1)

/-- Unfolds `PaperLib.YoungDiagram.rowAddOne`. -/
theorem rowAddOne_def (r : ℕ) (μ : YoungDiagram) :
    rowAddOne r μ = ofRowLensFin (fun i : Fin r ↦ μ.rowLen i + 1)
      (fun _ _ hij ↦ Nat.add_le_add_right (μ.rowLen_anti _ _ hij) 1) := (rfl)

/-- `rowAddOne r μ` has at most `r` rows. -/
theorem colLen_zero_rowAddOne_le (r : ℕ) (μ : YoungDiagram) : (rowAddOne r μ).colLen 0 ≤ r :=
  colLen_zero_ofRowLensFin_le _ _

/-- Row `i` of `rowAddOne r μ` has length `μ.rowLen i + 1` for `i < r`. -/
@[simp, grind =]
theorem rowLen_rowAddOne_of_lt (r : ℕ) (μ : YoungDiagram) {i : ℕ} (hi : i < r) :
    (rowAddOne r μ).rowLen i = μ.rowLen i + 1 :=
  rowLen_ofRowLensFin _ _ ⟨i, hi⟩

/-- Rows of `rowAddOne r μ` at index `i ≥ r` are empty. -/
@[simp, grind =]
theorem rowLen_rowAddOne_of_le (r : ℕ) (μ : YoungDiagram) {i : ℕ} (hi : r ≤ i) :
    (rowAddOne r μ).rowLen i = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

end PaperLib.YoungDiagram

namespace PaperLib.Combinatorics.SymmetricFunction

open MvPolynomial Finset
open PaperLib.YoungDiagram

/-! ### Symmetric Laurent Polynomials and Contragredient Schur Duality -/

section SymmetricLaurent

/-- The determinant symmetric polynomial `detSym R r = s_{(1^r)} ∈ Λ_r(R)`, equal to the
product `∏ i, X i`. -/
noncomputable def detSym (R : Type*) [CommRing R] (r : ℕ) : symmetricSubalgebra (Fin r) R :=
  schurSym R r (YoungDiagram.rectangle r 1)

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.detSym`. -/
theorem detSym_def (R : Type*) [CommRing R] (r : ℕ) :
    detSym R r = schurSym R r (YoungDiagram.rectangle r 1) := (rfl)

/-- Coercing `detSym R r` to `MvPolynomial (Fin r) R` gives `∏ i, X i`. -/
@[simp, grind =]
theorem coe_detSym (R : Type*) [CommRing R] (r : ℕ) :
    (detSym R r : MvPolynomial (Fin r) R) = ∏ i : Fin r, X i := by
  rw [detSym_def, coe_schurSym, TauCeti.diagramSchurPoly_rectangle, pow_one]

/-- `detSym R r` coincides with the `r`-th elementary symmetric polynomial in `r` variables. -/
theorem detSym_eq_esymm (R : Type*) [CommRing R] (r : ℕ) :
    detSym R r = ⟨esymm (Fin r) R r, esymm_isSymmetric (Fin r) R r⟩ := by
  apply Subtype.ext
  change (detSym R r : MvPolynomial (Fin r) R) = esymm (Fin r) R r
  have hpow : powersetCard r (univ : Finset (Fin r)) = {univ} := by
    simpa only [Finset.card_fin] using Finset.powersetCard_self (univ : Finset (Fin r))
  rw [coe_detSym, esymm, hpow, Finset.sum_singleton]

/-- `detSym R r` is a regular element (nonzerodivisor) in `symmetricSubalgebra (Fin r) R`. -/
theorem isRegular_detSym (R : Type*) [CommRing R] (r : ℕ) : IsRegular (detSym R r) := by
  have hreg : IsRegular (∏ i : Fin r, (X i : MvPolynomial (Fin r) R)) :=
    IsRegular.prod fun _ _ ↦ isRegular_X
  rw [Commute.isRegular_iff (fun _ ↦ mul_comm _ _)]
  intro a b hab
  apply Subtype.ext
  have hval := congrArg (Subalgebra.val (symmetricSubalgebra (Fin r) R)) hab
  change (detSym R r : MvPolynomial (Fin r) R) * (a : MvPolynomial (Fin r) R) =
    (detSym R r : MvPolynomial (Fin r) R) * (b : MvPolynomial (Fin r) R) at hval
  rw [coe_detSym] at hval; exact hreg.left hval

/-- `detSym R r` belongs to `nonZeroDivisors (symmetricSubalgebra (Fin r) R)`. -/
theorem detSym_mem_nonZeroDivisors (R : Type*) [CommRing R] (r : ℕ) :
    detSym R r ∈ nonZeroDivisors (symmetricSubalgebra (Fin r) R) :=
  isRegular_iff_mem_nonZeroDivisors.mp (isRegular_detSym R r)

/-- The ring `Λ_r(R)[(x_0 ⋯ x_{r-1})⁻¹]` of symmetric Laurent polynomials in `r` variables
over `R`, defined as `Localization.Away (detSym R r)`. -/
abbrev SymmetricLaurent (R : Type*) [CommRing R] (r : ℕ) : Type _ :=
  Localization.Away (detSym R r)

/-- The canonical `R`-algebra embedding `Λ_r(R) →ₐ[R] SymmetricLaurent R r`. -/
noncomputable def ofSym (R : Type*) [CommRing R] (r : ℕ) :
    symmetricSubalgebra (Fin r) R →ₐ[R] SymmetricLaurent R r :=
  IsScalarTower.toAlgHom R (symmetricSubalgebra (Fin r) R) (SymmetricLaurent R r)

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.ofSym`. -/
theorem ofSym_def (R : Type*) [CommRing R] (r : ℕ) (f : symmetricSubalgebra (Fin r) R) :
    ofSym R r f = algebraMap (symmetricSubalgebra (Fin r) R) (SymmetricLaurent R r) f := (rfl)

/-- The canonical map `ofSym R r` is injective because `detSym R r` is a nonzerodivisor. -/
theorem ofSym_injective (R : Type*) [CommRing R] (r : ℕ) :
    Function.Injective (ofSym R r) :=
  IsLocalization.injective (SymmetricLaurent R r)
    (Submonoid.powers_le.mpr (detSym_mem_nonZeroDivisors R r))

private noncomputable def esymmSym (R : Type*) [CommRing R] (r m : ℕ) :
    symmetricSubalgebra (Fin r) R :=
  ⟨esymm (Fin r) R m, esymm_isSymmetric (Fin r) R m⟩

private theorem coe_esymmSym (R : Type*) [CommRing R] (r m : ℕ) :
    (esymmSym R r m : MvPolynomial (Fin r) R) = esymm (Fin r) R m := (rfl)

private theorem esymmSym_zero (R : Type*) [CommRing R] (r : ℕ) : esymmSym R r 0 = 1 :=
  Subtype.ext (esymm_zero (Fin r) R)

private theorem detSym_eq_esymmSym (R : Type*) [CommRing R] (r : ℕ) :
    detSym R r = esymmSym R r r := detSym_eq_esymm R r

private noncomputable def dualSymAlgHom (R : Type*) [CommRing R] (r : ℕ) :
    symmetricSubalgebra (Fin r) R →ₐ[R] SymmetricLaurent R r :=
  (MvPolynomial.aeval fun i : Fin r ↦
    IsLocalization.Away.invSelf (detSym R r) * ofSym R r (esymmSym R r (r - (i.val + 1)))).comp
    (esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom

private theorem dualSymAlgHom_esymmSym (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    dualSymAlgHom R r (esymmSym R r (i.val + 1)) =
      IsLocalization.Away.invSelf (detSym R r) * ofSym R r (esymmSym R r (r - (i.val + 1))) := by
  rw [dualSymAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hsymm : (esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm (esymmSym R r (i.val + 1)) =
      X i := esymmAlgEquiv_symm_apply R (Fintype.card_fin r) i
  rw [hsymm, aeval_X]

private theorem dualSymAlgHom_detSym (R : Type*) [CommRing R] (r : ℕ) :
    dualSymAlgHom R r (detSym R r) = IsLocalization.Away.invSelf (detSym R r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 : detSym R 0 = 1 := by simp [detSym_def]
    have hm : ofSym R 0 (detSym R 0) * IsLocalization.Away.invSelf (detSym R 0) = 1 :=
      IsLocalization.Away.mul_invSelf (detSym R 0)
    have ho : ofSym R 0 (detSym R 0) = 1 := (congrArg (ofSym R 0) h1).trans (map_one _)
    rw [ho, one_mul] at hm
    rw [congrArg (dualSymAlgHom R 0) h1, map_one, hm]
  · let iLast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hi : iLast.val + 1 = r := Nat.sub_add_cancel hr
    have hdet : detSym R r = esymmSym R r (iLast.val + 1) := by
      rw [hi, detSym_eq_esymmSym]
    rw [congrArg (dualSymAlgHom R r) hdet, dualSymAlgHom_esymmSym, hi, Nat.sub_self,
      esymmSym_zero, map_one, mul_one]

private theorem isUnit_dualSymAlgHom_detSym (R : Type*) [CommRing R] (r : ℕ) :
    IsUnit (dualSymAlgHom R r (detSym R r)) := by
  rw [dualSymAlgHom_detSym]
  exact isUnit_iff_exists_inv.mpr
    ⟨ofSym R r (detSym R r), by rw [mul_comm, ofSym_def, IsLocalization.Away.mul_invSelf]⟩

private noncomputable def dualAlgHom (R : Type*) [CommRing R] (r : ℕ) :
    SymmetricLaurent R r →ₐ[R] SymmetricLaurent R r :=
  IsLocalization.Away.liftAlgHom (detSym R r) (isUnit_dualSymAlgHom_detSym R r)

private theorem dualAlgHom_ofSym (R : Type*) [CommRing R] (r : ℕ)
    (f : symmetricSubalgebra (Fin r) R) :
    dualAlgHom R r (ofSym R r f) = dualSymAlgHom R r f := by
  rw [dualAlgHom, ofSym_def, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem dualAlgHom_invSelf (R : Type*) [CommRing R] (r : ℕ) :
    dualAlgHom R r (IsLocalization.Away.invSelf (detSym R r)) = ofSym R r (detSym R r) := by
  have h1 : ofSym R r (detSym R r) * IsLocalization.Away.invSelf (detSym R r) = 1 :=
    IsLocalization.Away.mul_invSelf (detSym R r)
  have h2 := congrArg (dualAlgHom R r) h1
  rw [map_mul, map_one, dualAlgHom_ofSym, dualSymAlgHom_detSym] at h2
  have h3 : ofSym R r (detSym R r) *
      (IsLocalization.Away.invSelf (detSym R r) *
        dualAlgHom R r (IsLocalization.Away.invSelf (detSym R r))) =
      ofSym R r (detSym R r) * 1 := congrArg (ofSym R r (detSym R r) * ·) h2
  rwa [← mul_assoc, ofSym_def, IsLocalization.Away.mul_invSelf, one_mul, mul_one] at h3

private theorem esymmAlgEquiv_X (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    esymmAlgEquiv (Fin r) R (Fintype.card_fin r) (X i) = esymmSym R r (i.val + 1) := by
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply, aeval_X]
  rfl

private theorem dualAlgHom_comp_dualAlgHom (R : Type*) [CommRing R] (r : ℕ) :
    (dualAlgHom R r).comp (dualAlgHom R r) = AlgHom.id R (SymmetricLaurent R r) := by
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (detSym R r)) ?_
  ext f
  change dualAlgHom R r (dualAlgHom R r (ofSym R r f)) = ofSym R r f
  let e := esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
  have hcomp : ((dualAlgHom R r).comp ((dualAlgHom R r).comp (ofSym R r))).comp e.toAlgHom =
      (ofSym R r).comp e.toAlgHom := by
    ext i
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [esymmAlgEquiv_X, dualAlgHom_ofSym, dualSymAlgHom_esymmSym, map_mul, dualAlgHom_invSelf,
      dualAlgHom_ofSym]
    by_cases hlast : i.val + 1 = r
    · rw [hlast, Nat.sub_self, esymmSym_zero, map_one, mul_one, ← detSym_eq_esymmSym]
    · let j : Fin r := ⟨r - (i.val + 1) - 1, by omega⟩
      have hj : j.val + 1 = r - (i.val + 1) := by dsimp [j]; omega
      have hj2 : r - (j.val + 1) = i.val + 1 := by omega
      rw [← hj, dualSymAlgHom_esymmSym, hj2, ← mul_assoc, ofSym_def,
        IsLocalization.Away.mul_invSelf, one_mul]
  have hf := AlgHom.congr_fun hcomp (e.symm f)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hf

/-- The contragredient involution `dualEquiv : SymmetricLaurent R r ≃ₐ[R] SymmetricLaurent R r`
representing $x_i \mapsto x_i^{-1}$, acting on elementary symmetric polynomials by
`e_m ↦ (detSym)⁻¹ · e_{r - m}`. -/
noncomputable def dualEquiv (R : Type*) [CommRing R] (r : ℕ) :
    SymmetricLaurent R r ≃ₐ[R] SymmetricLaurent R r :=
  AlgEquiv.ofAlgHom (dualAlgHom R r) (dualAlgHom R r)
    (dualAlgHom_comp_dualAlgHom R r) (dualAlgHom_comp_dualAlgHom R r)

/-- `(dualEquiv R r).symm` acts identically to `dualEquiv R r`. -/
@[simp, grind =]
theorem dualEquiv_symm_apply (R : Type*) [CommRing R] (r : ℕ) (z : SymmetricLaurent R r) :
    (dualEquiv R r).symm z = dualEquiv R r z := (rfl)

/-- `dualEquiv R r` is an involution. -/
@[simp, grind =]
theorem dualEquiv_dualEquiv (R : Type*) [CommRing R] (r : ℕ) (z : SymmetricLaurent R r) :
    dualEquiv R r (dualEquiv R r z) = z :=
  AlgHom.congr_fun (dualAlgHom_comp_dualAlgHom R r) z

/-- `dualEquiv R r` maps `ofSym R r (detSym R r)` to its inverse. -/
@[simp, grind =]
theorem dualEquiv_detSym (R : Type*) [CommRing R] (r : ℕ) :
    dualEquiv R r (ofSym R r (detSym R r)) = IsLocalization.Away.invSelf (detSym R r) := by
  change dualAlgHom R r (ofSym R r (detSym R r)) = _
  rw [dualAlgHom_ofSym, dualSymAlgHom_detSym]

/-- `dualEquiv R r` maps `invSelf (detSym R r)` back to `ofSym R r (detSym R r)`. -/
@[simp, grind =]
theorem dualEquiv_invSelf_detSym (R : Type*) [CommRing R] (r : ℕ) :
    dualEquiv R r (IsLocalization.Away.invSelf (detSym R r)) = ofSym R r (detSym R r) := by
  change dualAlgHom R r (IsLocalization.Away.invSelf (detSym R r)) = _
  rw [dualAlgHom_invSelf]

/-- Action of `dualEquiv R r` on elementary symmetric polynomials `e_m` (`m ≤ r`). -/
theorem dualEquiv_ofSym_esymm (R : Type*) [CommRing R] {r m : ℕ} (hm : m ≤ r) :
    dualEquiv R r (ofSym R r ⟨esymm (Fin r) R m, esymm_isSymmetric (Fin r) R m⟩) =
      IsLocalization.Away.invSelf (detSym R r) *
        ofSym R r ⟨esymm (Fin r) R (r - m), esymm_isSymmetric (Fin r) R (r - m)⟩ := by
  change dualAlgHom R r (ofSym R r (esymmSym R r m)) =
    IsLocalization.Away.invSelf (detSym R r) * ofSym R r (esymmSym R r (r - m))
  rw [dualAlgHom_ofSym]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [esymmSym_zero, map_one, Nat.sub_zero, ← detSym_eq_esymmSym, mul_comm, ofSym_def,
      IsLocalization.Away.mul_invSelf]
  · let i : Fin r := ⟨m - 1, by omega⟩
    have hi : i.val + 1 = m := Nat.sub_add_cancel hpos
    have h1 : esymmSym R r m = esymmSym R r (i.val + 1) := by rw [hi]
    rw [h1, dualSymAlgHom_esymmSym, hi]

/-- The dual Schur polynomial `dualSchur R r μ = s_μ(x_0⁻¹, …, x_{r-1}⁻¹)` inside
`SymmetricLaurent R r`. -/
noncomputable def dualSchur (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    SymmetricLaurent R r :=
  dualEquiv R r (ofSym R r (schurSym R r μ))

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.dualSchur`. -/
theorem dualSchur_def (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    dualSchur R r μ = dualEquiv R r (ofSym R r (schurSym R r μ)) := (rfl)

/-- The dual Schur polynomial of the empty Young diagram equals `1`. -/
@[simp, grind =]
theorem dualSchur_bot (R : Type*) [CommRing R] (r : ℕ) : dualSchur R r ⊥ = 1 := by
  simp [dualSchur_def]

/-- If `r < μ.colLen 0`, then `dualSchur R r μ = 0`. -/
theorem dualSchur_eq_zero_of_lt_colLen {R : Type*} [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (h : r < μ.colLen 0) : dualSchur R r μ = 0 := by
  rw [dualSchur_def, schurSym_eq_zero_of_lt_colLen h, map_zero, map_zero]

/-- For any `m : ℕ`, `dualSchur R r (YoungDiagram.rectangle r m)` equals
`(detSym R r)⁻¹ ^ m`. -/
@[simp, grind =]
theorem dualSchur_rectangle_eq_invSelf_detSym_pow (R : Type*) [CommRing R] (r m : ℕ) :
    dualSchur R r (YoungDiagram.rectangle r m) =
      (IsLocalization.Away.invSelf (detSym R r)) ^ m := by
  have hschur : schurSym R r (YoungDiagram.rectangle r m) = (detSym R r) ^ m := by
    apply Subtype.ext
    change (schurSym R r (YoungDiagram.rectangle r m) : MvPolynomial (Fin r) R) =
      ((symmetricSubalgebra (Fin r) R).val ((detSym R r) ^ m))
    rw [coe_schurSym, TauCeti.diagramSchurPoly_rectangle, map_pow, Subalgebra.val_apply,
      coe_detSym]
  rw [dualSchur_def, hschur, map_pow, map_pow, dualEquiv_detSym]

/-! #### Embedding into `MvPolynomial` localized away from `∏ i, X i` -/

private abbrev MvLaurent (R : Type*) [CommRing R] (r : ℕ) : Type _ :=
  Localization.Away (∏ i : Fin r, (X i : MvPolynomial (Fin r) R))

private noncomputable def toMvLaurent (R : Type*) [CommRing R] (r : ℕ) :
    SymmetricLaurent R r →ₐ[R] MvLaurent R r :=
  IsLocalization.Away.liftAlgHom (detSym R r) (f :=
    (IsScalarTower.toAlgHom R (MvPolynomial (Fin r) R) (MvLaurent R r)).comp
      (symmetricSubalgebra (Fin r) R).val) (by
    change IsUnit (algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r)
      (detSym R r : MvPolynomial (Fin r) R))
    rw [coe_detSym]
    exact IsLocalization.Away.algebraMap_isUnit _)

private theorem toMvLaurent_ofSym (R : Type*) [CommRing R] (r : ℕ)
    (f : symmetricSubalgebra (Fin r) R) :
    toMvLaurent R r (ofSym R r f) = algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) f.1 := by
  rw [toMvLaurent, ofSym_def, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem toMvLaurent_invSelf (R : Type*) [CommRing R] (r : ℕ) :
    toMvLaurent R r (IsLocalization.Away.invSelf (detSym R r)) =
      IsLocalization.Away.invSelf (∏ i : Fin r, (X i : MvPolynomial (Fin r) R)) := by
  have h1 := congrArg (toMvLaurent R r) (IsLocalization.Away.mul_invSelf (detSym R r))
  rw [map_mul, map_one, ← ofSym_def, toMvLaurent_ofSym, coe_detSym] at h1
  have h2 := congrArg
    (IsLocalization.Away.invSelf (∏ i : Fin r, (X i : MvPolynomial (Fin r) R)) * ·) h1
  rwa [← mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, one_mul, mul_one] at h2

private theorem toMvLaurent_injective (R : Type*) [CommRing R] (r : ℕ) :
    Function.Injective (toMvLaurent R r) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj (detSym R r) z
  have hz' := congrArg (toMvLaurent R r) hf
  rw [map_mul, map_pow, hz, zero_mul, ← ofSym_def, toMvLaurent_ofSym] at hz'
  have hreg : IsRegular (∏ i : Fin r, (X i : MvPolynomial (Fin r) R)) :=
    IsRegular.prod fun _ _ ↦ isRegular_X
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r)) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hreg))
  have hf0 : f = 0 := Subtype.ext (hinj (by simpa using hz'.symm))
  rw [hf0, map_zero] at hf
  have hunit : IsUnit (ofSym R r (detSym R r) ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit (S := SymmetricLaurent R r) (detSym R r)).pow n
  exact hunit.mul_left_eq_zero.mp hf

private noncomputable def invX (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) : MvLaurent R r :=
  algebraMap (MvPolynomial (Fin r) R) _ (∏ k ∈ univ.erase i, (X k : MvPolynomial (Fin r) R)) *
    IsLocalization.Away.invSelf (∏ j : Fin r, (X j : MvPolynomial (Fin r) R))

private theorem X_mul_invX (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X i) * invX R r i = 1 := by
  rw [invX, ← mul_assoc, ← map_mul, Finset.mul_prod_erase univ _ (mem_univ i),
    IsLocalization.Away.mul_invSelf]

private theorem toMvLaurent_dualEquiv_ofSym (R : Type*) [CommRing R] (r : ℕ)
    (f : symmetricSubalgebra (Fin r) R) :
    toMvLaurent R r (dualEquiv R r (ofSym R r f)) = aeval (invX R r) f.1 := by
  let L : symmetricSubalgebra (Fin r) R →ₐ[R] MvLaurent R r :=
    (toMvLaurent R r).comp ((dualEquiv R r).toAlgHom.comp (ofSym R r))
  let R' : symmetricSubalgebra (Fin r) R →ₐ[R] MvLaurent R r :=
    (aeval (invX R r)).comp (symmetricSubalgebra (Fin r) R).val
  change L f = R' f
  let e := esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
  have hcomp : L.comp e.toAlgHom = R'.comp e.toAlgHom := by
    ext i
    simp only [L, R', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.val_apply]
    rw [esymmAlgEquiv_X]
    have hl : dualEquiv R r (ofSym R r (esymmSym R r (i.val + 1))) =
        IsLocalization.Away.invSelf (detSym R r) *
          ofSym R r (esymmSym R r (r - (i.val + 1))) :=
      dualEquiv_ofSym_esymm R (Nat.succ_le_of_lt i.isLt)
    rw [hl, map_mul, toMvLaurent_invSelf, toMvLaurent_ofSym, coe_esymmSym]
    have hprod_mul : algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (∏ j : Fin r, X j) *
          aeval (invX R r) (esymm (Fin r) R (i.val + 1)) =
        algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r)
          (esymm (Fin r) R (r - (i.val + 1))) := by
      conv_lhs => rw [esymm, map_sum, Finset.mul_sum]
      conv_rhs => rw [esymm, map_sum]
      refine Finset.sum_bij (fun t _ ↦ tᶜ)
        (fun t ht ↦ mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp ht).2]⟩)
        (fun _ _ _ _ h ↦ compl_inj_iff.mp h)
        (fun s hs ↦ ⟨sᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
          have := (mem_powersetCard.mp hs).2; rw [card_compl, Fintype.card_fin]; omega⟩,
          compl_compl s⟩)
        fun t _ ↦ ?_
      rw [map_prod, map_prod, map_prod]
      have hsplit : (∏ j : Fin r, algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X j)) =
          (∏ j ∈ t, algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X j)) *
            ∏ j ∈ tᶜ, algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X j) := by
        rw [← Finset.prod_union (disjoint_compl_right : Disjoint t tᶜ), Finset.union_compl]
      rw [hsplit, mul_assoc, mul_comm (∏ j ∈ tᶜ, _), ← mul_assoc,
        ← Finset.prod_mul_distrib]
      have hid : ∏ j ∈ t, algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X j) *
            aeval (R := R) (invX R r) (X j) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [aeval_X, X_mul_invX]
      rw [hid, one_mul]
    have hmul := congrArg
      (IsLocalization.Away.invSelf (∏ j : Fin r, (X j : MvPolynomial (Fin r) R)) * ·) hprod_mul
    rw [← mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf, one_mul] at hmul
    exact hmul.symm
  have hf := AlgHom.congr_fun hcomp (e.symm f)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hf

/-- **Contragredient Schur duality** in `SymmetricLaurent R r`: if `μ` fits inside the `r × k`
rectangle, then `dualSchur R r μ = (detSym R r)⁻¹ ^ k * s_{μ^c}`. -/
theorem dualSchur_eq_detSym_zpow_mul_boxComplement {R : Type*} [CommRing R] {r k : ℕ}
    {μ : YoungDiagram} (hμ : μ.FitsInBox r k) :
    dualSchur R r μ =
      (IsLocalization.Away.invSelf (detSym R r)) ^ k *
        ofSym R r (schurSym R r (μ.boxComplement r k)) := by
  have hle : μ ≤ YoungDiagram.rectangle r k :=
    YoungDiagram.le_rectangle_iff.mpr (YoungDiagram.fitsInBox_iff.mp hμ)
  apply toMvLaurent_injective R r
  rw [dualSchur_def, toMvLaurent_dualEquiv_ofSym, coe_schurSym, map_mul, map_pow,
    toMvLaurent_invSelf, toMvLaurent_ofSym, coe_schurSym]
  have hbox := TauCeti.aeval_diagramSchurPoly_boxComplement_of_mul_eq_one (R := R) hle
    (fun i ↦ algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X i))
    (invX R r) (X_mul_invX R r)
  have heq_alg : MvPolynomial.aeval (fun i : Fin r ↦
        algebraMap (MvPolynomial (Fin r) R) (MvLaurent R r) (X i)) =
      IsScalarTower.toAlgHom R (MvPolynomial (Fin r) R) (MvLaurent R r) := by
    ext i; simp
  rw [← map_prod, AlgHom.congr_fun heq_alg _] at hbox
  have hmul := congrArg
    ((IsLocalization.Away.invSelf (∏ j : Fin r, (X j : MvPolynomial (Fin r) R))) ^ k * ·) hbox
  rw [← mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, one_pow, one_mul] at hmul
  exact hmul.symm

/-! #### Box-bounded Filtration, Littlewood–Richardson Closure, and Basis -/

/-- The `R`-submodule of `SymmetricLaurent R r` spanned by `dualSchur R r μ` for `μ` fitting
inside the `r × l` box. -/
noncomputable def dualSchurBoxSpan (R : Type*) [CommRing R] (r l : ℕ) :
    Submodule R (SymmetricLaurent R r) :=
  Submodule.span R (Set.range fun μ : YoungDiagram.BoxDiagram r l ↦ dualSchur R r μ.1)

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.dualSchurBoxSpan`. -/
theorem dualSchurBoxSpan_def (R : Type*) [CommRing R] (r l : ℕ) :
    dualSchurBoxSpan R r l =
      Submodule.span R (Set.range fun μ : YoungDiagram.BoxDiagram r l ↦ dualSchur R r μ.1) :=
  (rfl)

/-- The filtration `dualSchurBoxSpan R r l` is monotone in the column bound `l`. -/
theorem dualSchurBoxSpan_mono {R : Type*} [CommRing R] {r l m : ℕ} (hlm : l ≤ m) :
    dualSchurBoxSpan R r l ≤ dualSchurBoxSpan R r m := by
  rw [dualSchurBoxSpan_def, dualSchurBoxSpan_def, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  have hfit : μ.1.FitsInBox r m :=
    YoungDiagram.fitsInBox_iff.mpr ⟨μ.colLen_zero_le, (μ.rowLen_le 0).trans hlm⟩
  exact Submodule.subset_span ⟨⟨μ.1, hfit⟩, rfl⟩

private theorem boundedSSYT_weight_le_rowLen_zero {r : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT r μ) (i : Fin r) : T.weight i ≤ μ.rowLen 0 := by
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  have hcard : (μ.cells.filter fun c ↦ T.1 c.1 c.2 = i.1).card ≤
      (Finset.range (μ.rowLen 0)).card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ c.2) ?_ ?_
    · rintro ⟨a, j⟩ hc
      have hmem : (a, j) ∈ μ := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hc).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        ((YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le (μ.rowLen_anti 0 a a.zero_le)))
    · rintro ⟨a₁, j₁⟩ hc₁ ⟨a₂, j₂⟩ hc₂ (rfl : j₁ = j₂)
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      have heq : T.1 a₁ j₁ = T.1 a₂ j₁ := h1.2.trans h2.2.symm
      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (T.1.col_strict hlt ((YoungDiagram.mem_cells _).mp h2.1)))
      · rfl
      · exact absurd heq (ne_of_gt (T.1.col_strict hgt ((YoungDiagram.mem_cells _).mp h1.1)))
  simpa only [Finset.card_range] using hcard

private theorem coeff_diagramSchurPoly_eq_zero_of_rowLen_lt {R : Type*} [CommRing R] {r k : ℕ}
    {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ k) {d : Fin r →₀ ℕ} (i : Fin r)
    (hi : k < d i) :
    (TauCeti.diagramSchurPoly r R μ).coeff d = 0 := by
  classical
  rw [TauCeti.diagramSchurPoly_eq_sum, coeff_sum]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [coeff_monomial, ite_eq_right]
  intro hTd
  have hle := (boundedSSYT_weight_le_rowLen_zero T i).trans hμ
  have hwi : T.weight i = d i := DFunLike.congr_fun hTd i
  omega

private theorem coeff_mul_eq_zero_of_bound {R : Type*} [CommRing R] {r l m : ℕ}
    {f g : MvPolynomial (Fin r) R}
    (hf : ∀ d, f.coeff d ≠ 0 → ∀ i, d i ≤ l)
    (hg : ∀ d, g.coeff d ≠ 0 → ∀ i, d i ≤ m)
    {d : Fin r →₀ ℕ} (i : Fin r) (hi : l + m < d i) :
    (f * g).coeff d = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 i + p.2 i = d i := by
    have := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hp)) i
    simpa only [Finsupp.coe_add, Pi.add_apply] using this
  by_cases hp1 : p.1 i ≤ l
  · have hm : m < p.2 i := by omega
    have h0 : g.coeff p.2 = 0 := by
      by_contra hne; exact absurd (hg p.2 hne i) (not_le.mpr hm)
    rw [h0, mul_zero]
  · have h0 : f.coeff p.1 = 0 := by
      by_contra hne; exact absurd (hf p.1 hne i) hp1
    rw [h0, zero_mul]

private theorem coeff_staircaseAlt_le {R : Type*} [CommRing R] {r : ℕ} {d : Fin r →₀ ℕ}
    (hd : (staircaseAlt R r).coeff d ≠ 0) (i : Fin r) : d i ≤ r - 1 := by
  classical
  rw [staircaseAlt_def, TauCeti.coeff_alternant] at hd
  have hne : (Finset.univ.filter fun τ : Equiv.Perm (Fin r) ↦
      ⇑d ∘ ⇑τ = fun j : Fin r ↦ r - 1 - (j : ℕ)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hd
    exact hd rfl
  obtain ⟨τ, hτ⟩ := hne
  have hcomp := (Finset.mem_filter.mp hτ).2
  have hval := congrFun hcomp (τ.symm i)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
  rw [hval]
  exact Nat.sub_le _ _

/-- **Littlewood–Richardson box closure**: if `x ∈ dualSchurBoxSpan R r l` and
`y ∈ dualSchurBoxSpan R r m`, then `x * y ∈ dualSchurBoxSpan R r (l + m)`. -/
theorem dualSchurBoxSpan_mul_mem {R : Type*} [CommRing R] {r l m : ℕ}
    {x y : SymmetricLaurent R r} (hx : x ∈ dualSchurBoxSpan R r l)
    (hy : y ∈ dualSchurBoxSpan R r m) :
    x * y ∈ dualSchurBoxSpan R r (l + m) := by
  refine Submodule.span_induction (p := fun a _ ↦ a * y ∈ dualSchurBoxSpan R r (l + m))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact (dualSchurBoxSpan R r (l + m)).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [smul_mul_assoc]; exact (dualSchurBoxSpan R r (l + m)).smul_mem c ha) hx
  rintro _ ⟨μ, rfl⟩
  refine Submodule.span_induction
    (p := fun b _ ↦ dualSchur R r μ.1 * b ∈ dualSchurBoxSpan R r (l + m))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact (dualSchurBoxSpan R r (l + m)).add_mem ha hb)
    (fun c _ _ ha ↦ by rw [mul_smul_comm]; exact (dualSchurBoxSpan R r (l + m)).smul_mem c ha) hy
  rintro _ ⟨ν, rfl⟩
  have hrepr : schurSym R r μ.1 * schurSym R r ν.1 =
      ((schurSymBasis R r).repr (schurSym R r μ.1 * schurSym R r ν.1)).sum
        fun κ c ↦ c • schurSym R r κ.1 := by
    simpa only [Finsupp.linearCombination_apply, schurSymBasis_apply] using
      ((schurSymBasis R r).linearCombination_repr (schurSym R r μ.1 * schurSym R r ν.1)).symm
  rw [show dualSchur R r μ.1 * dualSchur R r ν.1 =
      dualEquiv R r (ofSym R r (schurSym R r μ.1 * schurSym R r ν.1)) by
      simp only [dualSchur_def, map_mul], hrepr, Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun κ _ ↦ ?_
  rw [map_smul, map_smul, ← dualSchur_def]
  by_cases hrow : κ.1.rowLen 0 ≤ l + m
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨κ.1, YoungDiagram.fitsInBox_iff.mpr ⟨κ.2, hrow⟩⟩, rfl⟩)
  · have hlt : l + m < κ.1.rowLen 0 := not_le.mp hrow
    have hr : 0 < r :=
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))).trans_le
        κ.2
    have hbd : ∀ (k : ℕ) (ρ : YoungDiagram.BoxDiagram r k) (d : Fin r →₀ ℕ),
        (schurSym R r ρ.1 : MvPolynomial (Fin r) R).coeff d ≠ 0 → ∀ j, d j ≤ k :=
      fun _ ρ _ hd j ↦ by
        by_contra hj
        exact hd (by rw [coe_schurSym]
                     exact coeff_diagramSchurPoly_eq_zero_of_rowLen_lt (ρ.rowLen_le 0) j
                       (not_le.mp hj))
    have hcoeff : (schurSymBasis R r).repr (schurSym R r μ.1 * schurSym R r ν.1) κ = 0 := by
      rw [← coeff_mul_staircaseAlt_eq_schurSymBasis_repr]
      refine coeff_mul_eq_zero_of_bound (l := l + m) (m := r - 1)
        (fun d hd i ↦ by
          by_contra hi
          exact hd (coeff_mul_eq_zero_of_bound (hbd l μ) (hbd m ν) i (not_le.mp hi)))
        (fun _ hd i ↦ coeff_staircaseAlt_le hd i) ⟨0, hr⟩
        (by rw [betaWeight_apply, YoungDiagram.betaNumber_def]; dsimp; omega)
    rw [hcoeff, zero_smul]
    exact Submodule.zero_mem _

/-- Multiplying `dualSchur R r μ` by `(detSym R r)⁻¹` prepends one full column of height `r`
to `μ` (when `μ.colLen 0 ≤ r`). -/
theorem invSelf_detSym_mul_dualSchur {R : Type*} [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ r) :
    IsLocalization.Away.invSelf (detSym R r) * dualSchur R r μ =
      dualSchur R r (rowAddOne r μ) := by
  have hfull : schurSym R r (rowAddOne r μ) = detSym R r * schurSym R r μ := by
    apply Subtype.ext
    change (schurSym R r (rowAddOne r μ) : MvPolynomial (Fin r) R) =
      (detSym R r : MvPolynomial (Fin r) R) * (schurSym R r μ : MvPolynomial (Fin r) R)
    rw [coe_schurSym, coe_detSym, coe_schurSym]
    simpa only [pow_one] using
      TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R hμ
        (colLen_zero_rowAddOne_le r μ)
        fun i hi ↦ rowLen_rowAddOne_of_lt r μ hi
  rw [dualSchur_def, dualSchur_def, hfull, map_mul, map_mul, dualEquiv_detSym]

/-- Multiplying `dualSchur R r (rowAddOne r μ)` by `ofSym R r (detSym R r)` strips the full
leading column of height `r`, returning `dualSchur R r μ`. -/
theorem detSym_mul_dualSchur {R : Type*} [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ r) :
    ofSym R r (detSym R r) * dualSchur R r (rowAddOne r μ) = dualSchur R r μ := by
  rw [← invSelf_detSym_mul_dualSchur hμ, ← mul_assoc, ofSym_def,
    IsLocalization.Away.mul_invSelf, one_mul]

private theorem eq_zero_of_sum_smul_schurSym_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    {s : Finset {μ : YoungDiagram // μ.colLen 0 ≤ r}}
    {c : {μ : YoungDiagram // μ.colLen 0 ≤ r} → R}
    (h0 : ∑ ν ∈ s, c ν • schurSym R r ν.1 = 0)
    {μ : {μ : YoungDiagram // μ.colLen 0 ≤ r}} (hμ : μ ∈ s) : c μ = 0 := by
  classical
  have hval : (∑ ν ∈ s, c ν • (schurSym R r ν.1 : MvPolynomial (Fin r) R)) *
      staircaseAlt R r = 0 := by
    have hs := congrArg (Subalgebra.val (symmetricSubalgebra (Fin r) R)) h0
    rw [map_sum, map_zero] at hs
    have hs' : ∑ ν ∈ s, c ν • (schurSym R r ν.1 : MvPolynomial (Fin r) R) = 0 := by
      simpa only [map_smul, Subalgebra.val_apply] using hs
    rw [hs', zero_mul]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) R ↦ p.coeff (betaWeight r μ.1)) hval
  rw [AddMonoidAlgebra.coeff_zero, Finset.sum_mul, coeff_sum] at hcoeff
  have hterm : ∀ ν ∈ s,
      (c ν • (schurSym R r ν.1 : MvPolynomial (Fin r) R) * staircaseAlt R r).coeff
        (betaWeight r μ.1) = if ν = μ then c ν else 0 := fun ν _ ↦ by
    rw [smul_mul_assoc, coeff_smul, schurSym_mul_staircaseAlt ν.2,
      coeff_alternant_betaNumber_betaWeight ν.2 μ.2, smul_eq_mul]
    by_cases heq : ν = μ
    · simp only [heq, ↓reduceIte, mul_one]
    · have hval_ne : ν.1 ≠ μ.1 := fun h ↦ heq (Subtype.ext h)
      simp only [heq, hval_ne, ↓reduceIte, mul_zero]
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', hμ, ↓reduceIte] at hcoeff
  exact hcoeff

/-- The dual Schur polynomials `{dualSchur R r μ : μ.colLen 0 ≤ r}` are `R`-linearly independent
in `SymmetricLaurent R r`. -/
theorem linearIndependent_dualSchur (R : Type*) [CommRing R] (r : ℕ) :
    LinearIndependent R
      (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ r} ↦ dualSchur R r μ.1) := by
  rw [linearIndependent_iff']
  intro s c hc μ hμ
  have hsum : dualEquiv R r (ofSym R r (∑ ν ∈ s, c ν • schurSym R r ν.1)) =
      ∑ ν ∈ s, c ν • dualSchur R r ν.1 := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, map_smul, ← dualSchur_def]
  have hc' : dualEquiv R r (ofSym R r (∑ ν ∈ s, c ν • schurSym R r ν.1)) =
      dualEquiv R r (ofSym R r 0) := by
    rw [hsum, hc, map_zero, map_zero]
  exact eq_zero_of_sum_smul_schurSym_eq_zero
    (ofSym_injective R r ((dualEquiv R r).injective hc')) hμ

/-- The dual Schur polynomials indexed by `YoungDiagram.BoxDiagram r l` are `R`-linearly
independent in `SymmetricLaurent R r`. -/
theorem linearIndependent_dualSchur_boxDiagram (R : Type*) [CommRing R] (r l : ℕ) :
    LinearIndependent R
      (fun μ : YoungDiagram.BoxDiagram r l ↦ dualSchur R r μ.1) :=
  (linearIndependent_dualSchur R r).comp
    (fun μ : YoungDiagram.BoxDiagram r l ↦
      (⟨μ.1, μ.colLen_zero_le⟩ : {ν : YoungDiagram // ν.colLen 0 ≤ r}))
    fun _ _ h ↦ Subtype.ext
      (congrArg (fun x : {ν : YoungDiagram // ν.colLen 0 ≤ r} ↦ x.1) h)

/-- The dual Schur polynomials `{dualSchur R r μ : μ ∈ BoxDiagram r l}` form an `R`-module basis
of `dualSchurBoxSpan R r l`. -/
noncomputable def dualSchurBoxBasis (R : Type*) [CommRing R] (r l : ℕ) :
    Module.Basis (YoungDiagram.BoxDiagram r l) R (dualSchurBoxSpan R r l) :=
  Module.Basis.span (linearIndependent_dualSchur_boxDiagram R r l)

/-- Evaluates `dualSchurBoxBasis R r l` at `μ : YoungDiagram.BoxDiagram r l`. -/
@[simp]
theorem dualSchurBoxBasis_apply (R : Type*) [CommRing R] (r l : ℕ)
    (μ : YoungDiagram.BoxDiagram r l) :
    (dualSchurBoxBasis R r l μ : SymmetricLaurent R r) = dualSchur R r μ.1 := by
  change ((Module.Basis.span (linearIndependent_dualSchur_boxDiagram R r l) μ :
      Submodule.span R (Set.range fun μ : YoungDiagram.BoxDiagram r l ↦ dualSchur R r μ.1)) :
      SymmetricLaurent R r) = _
  rw [Module.Basis.span_apply]

end SymmetricLaurent

/-! ### Weyl Bialternant Stable Grothendieck Polynomials and Inverted Specializations -/

section GrothendieckPolynomials

/-- The Weyl-type Grothendieck alternant
`det (X i ^ μ.betaNumber r j * (1 - X i) ^ j)_{i, j < r}` in `MvPolynomial (Fin r) R`. -/
noncomputable def grothendieckAlternant (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin r) R :=
  (Matrix.of fun i j : Fin r ↦
    (X i : MvPolynomial (Fin r) R) ^ μ.betaNumber r j * (1 - X i) ^ (j : ℕ)).det

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.grothendieckAlternant`. -/
theorem grothendieckAlternant_def (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    grothendieckAlternant R r μ =
      (Matrix.of fun i j : Fin r ↦
        (X i : MvPolynomial (Fin r) R) ^ μ.betaNumber r j * (1 - X i) ^ (j : ℕ)).det :=
  (rfl)

/-- Expanding `(1 - X i) ^ j` columnwise expresses `grothendieckAlternant R r μ` as a signed
binomial sum of ordinary alternants
`TauCeti.alternant (Fin r) R (fun j ↦ μ.betaNumber r j + k j)`. -/
theorem grothendieckAlternant_eq_sum_alternant (R : Type*) [CommRing R] (r : ℕ)
    (μ : YoungDiagram) :
    grothendieckAlternant R r μ =
      ∑ k ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range ((j : ℕ) + 1)),
        (∏ j : Fin r, (-1 : R) ^ k j * (Nat.choose j (k j) : R)) •
          TauCeti.alternant (Fin r) R (fun j : Fin r ↦ μ.betaNumber r j + k j) := by
  classical
  have hcol_exp : ∀ (i j : Fin r),
      (X i : MvPolynomial (Fin r) R) ^ μ.betaNumber r j * (1 - X i) ^ (j : ℕ) =
        ∑ k ∈ Finset.range ((j : ℕ) + 1),
          ((-1 : R) ^ k * (Nat.choose j k : R)) •
            (X i : MvPolynomial (Fin r) R) ^ (μ.betaNumber r j + k) := by
    intro i j
    rw [sub_eq_add_neg, add_comm 1 (-X i), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow, pow_add, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [grothendieckAlternant_def, ← Matrix.det_transpose]
  let fCol : Fin r → ℕ → Fin r → MvPolynomial (Fin r) R := fun j k i ↦
    ((-1 : R) ^ k * (Nat.choose j k : R)) •
      (X i : MvPolynomial (Fin r) R) ^ (μ.betaNumber r j + k)
  have hmat : (Matrix.of fun i j : Fin r ↦
      (X i : MvPolynomial (Fin r) R) ^ μ.betaNumber r j * (1 - X i) ^ (j : ℕ)).transpose =
      Matrix.of fun j i : Fin r ↦ ∑ k ∈ Finset.range ((j : ℕ) + 1), fCol j k i :=
    Matrix.ext fun j i ↦ by
      change (X i : MvPolynomial (Fin r) R) ^ μ.betaNumber r j * (1 - X i) ^ (j : ℕ) =
        ∑ k ∈ Finset.range ((j : ℕ) + 1), fCol j k i
      exact hcol_exp i j
  rw [hmat, Matrix.det.eq_1]
  have hml := (Matrix.detRowAlternating (R := MvPolynomial (Fin r) R) (n := Fin r)).toMultilinearMap
    |>.map_sum_finset fCol (fun j : Fin r ↦ Finset.range ((j : ℕ) + 1))
  simp only [AlternatingMap.coe_multilinearMap] at hml
  have hfun : (fun j : Fin r ↦ ∑ k ∈ Finset.range ((j : ℕ) + 1), fCol j k) =
      Matrix.of (fun j i : Fin r ↦ ∑ k ∈ Finset.range ((j : ℕ) + 1), fCol j k i) := by
    ext j i; simp [Finset.sum_apply]
  rw [← hfun, hml]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol : Matrix.of (fun j i : Fin r ↦ fCol j (k j) i) =
      Matrix.diagonal (fun j : Fin r ↦
        C ((-1 : R) ^ k j * (Nat.choose j (k j) : R))) *
        Matrix.of (fun j i : Fin r ↦
          (X i : MvPolynomial (Fin r) R) ^ (μ.betaNumber r j + k j)) := by
    ext j i
    simp [fCol, Matrix.diagonal_mul, Algebra.smul_def]
  have hdet : (Matrix.of (fun j i : Fin r ↦ fCol j (k j) i)).det =
      (∏ j : Fin r, (-1 : R) ^ k j * (Nat.choose j (k j) : R)) •
        TauCeti.alternant (Fin r) R (fun j : Fin r ↦ μ.betaNumber r j + k j) := by
    rw [hcol, Matrix.det_mul, Matrix.det_diagonal, TauCeti.alternant_def,
      ← Matrix.det_transpose (Matrix.of fun i j : Fin r ↦ _), Algebra.smul_def, map_prod]
    rfl
  rw [← hdet, Matrix.det.eq_1]
  rfl

private theorem isRegular_X_sub_X {σ R : Type*} [CommRing R] {i j : σ} (hij : i ≠ j) :
    IsRegular ((X i : MvPolynomial σ R) - X j) := by
  classical
  let fwd : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval fun k ↦ if k = i then X i + X j else X k
  let bwd : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval fun k ↦ if k = i then X i - X j else X k
  have hfb : bwd.comp fwd = AlgHom.id R (MvPolynomial σ R) := by
    ext k; by_cases hk : k = i <;> simp [fwd, bwd, hk, hij.symm]
  have hbf : fwd.comp bwd = AlgHom.id R (MvPolynomial σ R) := by
    ext k; by_cases hk : k = i <;> simp [fwd, bwd, hk, hij.symm]
  let e : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R := AlgEquiv.ofAlgHom fwd bwd hbf hfb
  have he : e (X i - X j) = X i := by simp [e, fwd, hij.symm]
  have hreg : IsRegular (X i : MvPolynomial σ R) := isRegular_X
  rw [← he] at hreg
  rw [Commute.isRegular_iff (fun _ ↦ mul_comm _ _)]
  intro a b hab
  apply e.injective; apply hreg.left; simpa only [map_mul] using congrArg e hab

/-- The staircase alternant `staircaseAlt R r` is a regular element (nonzerodivisor) of
`MvPolynomial (Fin r) R` over every commutative ring `R`. -/
theorem isRegular_staircaseAlt (R : Type*) [CommRing R] (r : ℕ) :
    IsRegular (staircaseAlt R r) := by
  have hrev : (fun j : Fin r ↦ r - 1 - (j : ℕ)) =
      (fun j : Fin r ↦ (j : ℕ)) ∘ Fin.revPerm := by
    ext j; simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [staircaseAlt_def, hrev, TauCeti.alternant_comp_perm, TauCeti.alternant_fin_val_eq_vandermonde,
    Units.smul_def, zsmul_eq_mul]
  refine IsRegular.mul ((Units.isUnit _).map (Int.castRingHom _)).isRegular ?_
  refine IsRegular.prod fun i _ ↦ IsRegular.prod fun j hj ↦ ?_
  exact isRegular_X_sub_X (Finset.mem_Ioi.mp hj).ne'

private theorem staircaseAlt_isRegular_sym (R : Type*) [CommRing R] (r : ℕ)
    {a b : symmetricSubalgebra (Fin r) R}
    (h : (a : MvPolynomial (Fin r) R) * staircaseAlt R r =
      (b : MvPolynomial (Fin r) R) * staircaseAlt R r) :
    a = b :=
  Subtype.ext ((isRegular_staircaseAlt R r).right h)

private theorem strictAnti_comp_sortDesc {r : ℕ} {α : Fin r → ℕ}
    (hα : Function.Injective α) :
    StrictAnti (α ∘ Tuple.sortDesc α) := by
  let σ := Tuple.sortDesc α
  intro i j hij
  have hle : α (σ j) ≤ α (σ i) := Tuple.antitone_sortDesc α hij.le
  have hne : α (σ j) ≠ α (σ i) := fun heq ↦ hij.ne (σ.injective (hα heq)).symm
  exact lt_of_le_of_ne hle hne

private theorem sub_le_of_strictAnti {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g) :
    ∀ j : Fin r, r - 1 - (j : ℕ) ≤ g j := by
  intro j
  induction h : r - 1 - (j : ℕ) generalizing j with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hj_succ : (j : ℕ) + 1 < r := by omega
    let j' : Fin r := ⟨(j : ℕ) + 1, hj_succ⟩
    have hjlt : j < j' := Fin.lt_def.mpr (by dsimp [j']; omega)
    have hm : r - 1 - (j' : ℕ) = m := by dsimp [j']; omega
    have h1 := ih j' hm
    have h2 := hg hjlt
    omega

private theorem strictAnti_add_diff_le {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g) :
    ∀ {d : ℕ} {i j : Fin r}, i ≤ j → (j : ℕ) - i = d → g j + d ≤ g i := by
  intro d
  induction d with
  | zero =>
    intro i j hij hsub
    have heq : i = j := Fin.ext (by have : (i : ℕ) ≤ j := hij; omega)
    subst heq; simp
  | succ d ih =>
    intro i j hij hsub
    have hij' : (i : ℕ) ≤ j := hij
    have hj_pos : 0 < (j : ℕ) := by omega
    let jPrev : Fin r := ⟨(j : ℕ) - 1, by omega⟩
    have hjlt : jPrev < j := Fin.lt_def.mpr (by dsimp [jPrev]; omega)
    have hijPrev : i ≤ jPrev := Fin.le_def.mpr (by dsimp [jPrev]; omega)
    have hstep : g j + 1 ≤ g jPrev := hg hjlt
    have hd : (jPrev : ℕ) - (i : ℕ) = d := by dsimp [jPrev]; omega
    have hih := ih hijPrev hd
    omega

private theorem sortedBetaDiagram_anti {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g) :
    Antitone (fun j : Fin r ↦ g j - (r - 1 - (j : ℕ))) := fun i j hij ↦ by
  dsimp only
  have hi := sub_le_of_strictAnti hg i
  have hj := sub_le_of_strictAnti hg j
  have hij' : (i : ℕ) ≤ j := hij
  have hdiff := strictAnti_add_diff_le hg hij (d := (j : ℕ) - i) rfl
  omega

private def sortedBetaDiagram {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun j : Fin r ↦ g j - (r - 1 - (j : ℕ))) (sortedBetaDiagram_anti hg)

private theorem sortedBetaDiagram_colLen {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g) :
    (sortedBetaDiagram hg).colLen 0 ≤ r :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem sortedBetaDiagram_betaNumber {r : ℕ} {g : Fin r → ℕ} (hg : StrictAnti g)
    (j : Fin r) : (sortedBetaDiagram hg).betaNumber r j = g j := by
  rw [YoungDiagram.betaNumber_def]
  dsimp only [sortedBetaDiagram]
  rw [YoungDiagram.rowLen_ofRowLensFin]
  have hle := sub_le_of_strictAnti hg j
  omega

private noncomputable def grothendieckTermSym (R : Type*) [CommRing R] (r : ℕ)
    (μ : YoungDiagram) (k : Fin r → ℕ) : symmetricSubalgebra (Fin r) R :=
  if hα : Function.Injective (fun j : Fin r ↦ μ.betaNumber r j + k j) then
    let σ := Tuple.sortDesc (fun j : Fin r ↦ μ.betaNumber r j + k j)
    let c : R := (∏ j : Fin r, (-1 : R) ^ k j * (Nat.choose j (k j) : R)) *
      ((Equiv.Perm.sign σ : ℤ) : R)
    c • schurSym R r (sortedBetaDiagram (strictAnti_comp_sortDesc hα))
  else 0

private theorem grothendieckTermSym_mul_staircaseAlt (R : Type*) [CommRing R] (r : ℕ)
    (μ : YoungDiagram) (k : Fin r → ℕ) :
    (grothendieckTermSym R r μ k : MvPolynomial (Fin r) R) * staircaseAlt R r =
      (∏ j : Fin r, (-1 : R) ^ k j * (Nat.choose j (k j) : R)) •
        TauCeti.alternant (Fin r) R (fun j : Fin r ↦ μ.betaNumber r j + k j) := by
  by_cases hα : Function.Injective (fun j : Fin r ↦ μ.betaNumber r j + k j)
  · simp only [grothendieckTermSym, hα, ↓reduceDIte, SetLike.val_smul, smul_mul_assoc,
      schurSym_mul_staircaseAlt (sortedBetaDiagram_colLen (strictAnti_comp_sortDesc hα))]
    set σ := Tuple.sortDesc (fun j : Fin r ↦ μ.betaNumber r j + k j)
    have hsort : TauCeti.alternant (Fin r) R
        (fun j : Fin r ↦
          (sortedBetaDiagram (strictAnti_comp_sortDesc hα)).betaNumber r j) =
        Equiv.Perm.sign σ •
          TauCeti.alternant (Fin r) R (fun j : Fin r ↦ μ.betaNumber r j + k j) := by
      have heq : (fun j : Fin r ↦
            (sortedBetaDiagram (strictAnti_comp_sortDesc hα)).betaNumber r j) =
          (fun j : Fin r ↦ μ.betaNumber r j + k j) ∘ σ := by
        ext j; exact sortedBetaDiagram_betaNumber (strictAnti_comp_sortDesc hα) j
      rw [heq, TauCeti.alternant_comp_perm]
    rw [hsort, Units.smul_def, zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul,
      map_intCast, mul_assoc, ← mul_assoc ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r) R),
      ← Int.cast_mul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = 1 := by
      have h : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := by simp
      rw [← Units.val_mul, h, Units.val_one]
    rw [hsq, Int.cast_one, one_mul]
  · simp only [grothendieckTermSym, hα, ↓reduceDIte, ZeroMemClass.coe_zero, zero_mul]
    rw [TauCeti.alternant_eq_zero_of_not_injective hα, smul_zero]

/-- The **stable Grothendieck symmetric polynomial** `grothendieckSym R r μ ∈ Λ_r(R)`,
defined as `0` when `r < μ.colLen 0`, and uniquely characterized for `μ.colLen 0 ≤ r` by the
Weyl-type bialternant identity
`grothendieckSym R r μ * staircaseAlt R r = grothendieckAlternant R r μ`. -/
noncomputable def grothendieckSym (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    symmetricSubalgebra (Fin r) R :=
  if μ.colLen 0 ≤ r then
    ∑ k ∈ Fintype.piFinset (fun j : Fin r ↦ Finset.range ((j : ℕ) + 1)),
      grothendieckTermSym R r μ k
  else 0

/-- If `r < μ.colLen 0`, then `grothendieckSym R r μ = 0`. -/
theorem grothendieckSym_eq_zero_of_lt_colLen {R : Type*} [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (h : r < μ.colLen 0) : grothendieckSym R r μ = 0 := by
  rw [grothendieckSym, ite_eq_right (not_le.mpr h)]

/-- **Weyl bialternant identity for stable Grothendieck polynomials**: for `μ.colLen 0 ≤ r`,
`grothendieckSym R r μ * a_δ = grothendieckAlternant R r μ` over any commutative ring `R`. -/
theorem grothendieckSym_mul_staircaseAlt (R : Type*) [CommRing R] {r : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ r) :
    (grothendieckSym R r μ : MvPolynomial (Fin r) R) * staircaseAlt R r =
      grothendieckAlternant R r μ := by
  rw [grothendieckSym, ite_eq_left hμ, ← Subalgebra.val_apply, map_sum, Finset.sum_mul,
    grothendieckAlternant_eq_sum_alternant]
  refine Finset.sum_congr rfl fun k _ ↦ grothendieckTermSym_mul_staircaseAlt R r μ k

/-- For the empty Young diagram `⊥`, `grothendieckSym R r ⊥ = 1`. -/
@[simp, grind =]
theorem grothendieckSym_bot (R : Type*) [CommRing R] (r : ℕ) :
    grothendieckSym R r ⊥ = 1 := by
  apply staircaseAlt_isRegular_sym R r
  rw [grothendieckSym_mul_staircaseAlt R (by simp), OneMemClass.coe_one, one_mul,
    grothendieckAlternant_def]
  let S : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R) :=
    Matrix.of fun i m ↦ (X i : MvPolynomial (Fin r) R) ^ (r - 1 - (m : ℕ))
  let U : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R) :=
    Matrix.of fun m j ↦
      if (m : ℕ) ≤ j then C ((-1 : R) ^ ((j : ℕ) - m) * (Nat.choose j (j - m) : R)) else 0
  have hSU : S * U = Matrix.of (fun i j : Fin r ↦
      (X i : MvPolynomial (Fin r) R) ^ (YoungDiagram.betaNumber ⊥ r j) *
        (1 - X i) ^ (j : ℕ)) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.of_apply, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot,
      Nat.zero_add, show (1 : MvPolynomial (Fin r) R) - X i = -X i + 1 by ring, add_pow,
      Finset.mul_sum]
    simp only [S, U, Matrix.of_apply, mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun m : Fin r ↦ (j : ℕ) - (m : ℕ))
      (fun m _ ↦ Finset.mem_range.mpr (by omega))
      (fun a ha b hb h ↦ Fin.ext (by
        dsimp only at h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2; omega))
      (fun k hk ↦ ⟨⟨(j : ℕ) - k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); dsimp; omega⟩)
      fun m hm ↦ ?_
    have hm' : (m : ℕ) ≤ j := (Finset.mem_filter.mp hm).2
    rw [show r - 1 - (m : ℕ) = r - 1 - (j : ℕ) + ((j : ℕ) - m) by omega, pow_add, one_pow,
      mul_one, neg_pow (X i : MvPolynomial (Fin r) R), map_mul, map_pow, map_neg, map_one,
      map_natCast]; ring
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun m j hmj ↦ by
      change (if (m : ℕ) ≤ j then C _ else 0) = 0
      rw [ite_eq_right (not_le.mpr (show (j : ℕ) < (m : ℕ) from hmj))])]
    exact Finset.prod_eq_one fun j _ ↦ by simp [U]
  rw [← hSU, Matrix.det_mul, hdetU, mul_one, staircaseAlt_def, TauCeti.alternant_def]

/-- The single-box stable Grothendieck polynomial equals `1 - ∏ i : Fin r, (1 - X i)`. -/
theorem grothendieckSym_one_eq_one_sub_prod (R : Type*) [CommRing R] (r : ℕ) :
    (grothendieckSym R r (YoungDiagram.rectangle 1 1) : MvPolynomial (Fin r) R) =
      1 - ∏ i : Fin r, (1 - X i) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hlt : 0 < (YoungDiagram.rectangle 1 1).colLen 0 := by simp
    simp [grothendieckSym_eq_zero_of_lt_colLen hlt]
  have h1 : (YoungDiagram.rectangle 1 1).colLen 0 ≤ r := by
    simpa using Nat.succ_le_of_lt hr
  apply (isRegular_staircaseAlt R r).right
  dsimp only
  have hbot : staircaseAlt R r = grothendieckAlternant R r ⊥ := by
    simpa only [grothendieckSym_bot, OneMemClass.coe_one, one_mul] using
      grothendieckSym_mul_staircaseAlt R (r := r) (μ := ⊥) (by simp)
  rw [grothendieckSym_mul_staircaseAlt R h1, hbot, grothendieckAlternant_def,
    grothendieckAlternant_def]
  let j0 : Fin r := ⟨0, hr⟩
  let y : Fin r → MvPolynomial (Fin r) R := fun m ↦ 1 - X m
  let P : MvPolynomial (Fin r) R := ∏ m : Fin r, y m
  let c : ℕ → MvPolynomial (Fin r) R := fun k ↦
    (-1) ^ k * ((Nat.choose r k : MvPolynomial (Fin r) R) -
      (1 - P) * (Nat.choose (r - 1) k : MvPolynomial (Fin r) R) -
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), ∏ m ∈ Sᶜ, y m)
  let d : Fin r → MvPolynomial (Fin r) R := fun j ↦
    ∑ k ∈ Finset.Ico 1 ((j : ℕ) + 1),
      c k * (Nat.choose (r - 1 - k) ((j : ℕ) - k) : MvPolynomial (Fin r) R)
  have hc0 : c 0 = 0 := by simp [c, P]
  have hcr : c r = 0 := by
    have hpow : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
      simpa only [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin r))
    simp [c, hpow, Nat.choose_eq_zero_of_lt (show r - 1 < r by omega)]
  have hpow_sub : ∀ (n : ℕ) (t : MvPolynomial (Fin r) R),
      (1 - t) ^ n = ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * (Nat.choose n k : MvPolynomial (Fin r) R) * t ^ k := fun n t ↦ by
    rw [show 1 - t = -t + 1 by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, neg_pow]; ring
  have hpoly : ∀ t : MvPolynomial (Fin r) R,
      (1 - t) ^ r - (1 - P) * (1 - t) ^ (r - 1) - ∏ m : Fin r, (y m - t) =
        ∑ k ∈ Finset.Ico 1 r, c k * t ^ k := fun t ↦ by
    have h2 : (1 - P) * (1 - t) ^ (r - 1) = ∑ k ∈ Finset.range (r + 1),
        (-1) ^ k * ((1 - P) * (Nat.choose (r - 1) k : MvPolynomial (Fin r) R)) * t ^ k := by
      rw [hpow_sub (r - 1) t, Finset.mul_sum, show r - 1 + 1 = r by omega, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∏ m : Fin r, (y m - t) = ∑ k ∈ Finset.range (r + 1), (-1) ^ k *
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
          ∏ m ∈ Sᶜ, y m) * t ^ k := by
      have hpa : ∏ m : Fin r, (y m - t) = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          (∏ _m ∈ S, (-t)) * (∏ m ∈ Sᶜ, y m) := by
        simpa only [sub_eq_add_neg, add_comm (y _), ← Finset.compl_eq_univ_sdiff] using
          Finset.prod_add (fun _ : Fin r ↦ -t) y Finset.univ
      rw [hpa, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))
        (fun S _ ↦ Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le S.card_le_univ))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfil : ((Finset.univ : Finset (Fin r)).powerset.filter fun S ↦ S.card = k) =
          Finset.powersetCard k Finset.univ := by ext S; simp [Finset.mem_powersetCard]
      rw [Finset.mul_sum, Finset.sum_mul, hfil]
      exact Finset.sum_congr rfl fun S hS ↦ by
        rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2, neg_pow]; ring
    rw [hpow_sub r t, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ k, (-1) ^ k * (Nat.choose r k : MvPolynomial (Fin r) R) * t ^ k -
        (-1) ^ k * ((1 - P) * (Nat.choose (r - 1) k : MvPolynomial (Fin r) R)) * t ^ k -
        (-1) ^ k * (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
          ∏ m ∈ Sᶜ, y m) * t ^ k = c k * t ^ k := fun k ↦ by dsimp only [c]; ring
    have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    simp_rw [hterm]
    rw [Finset.sum_range_succ, hcr, zero_mul, add_zero, hrange, Finset.sum_insert (by simp), hc0,
      zero_mul, zero_add]
  have hbern : ∀ t : MvPolynomial (Fin r) R,
      ∑ k ∈ Finset.Ico 1 r, c k * t ^ k =
        ∑ j ∈ Finset.univ.erase j0,
          d j * ((1 - t) ^ (r - 1 - (j : ℕ)) * t ^ (j : ℕ)) := fun t ↦ by
    have hrhs : ∑ j ∈ Finset.univ.erase j0,
          d j * ((1 - t) ^ (r - 1 - (j : ℕ)) * t ^ (j : ℕ)) =
        ∑ k ∈ Finset.Ico 1 r, c k * ∑ j ∈ Finset.univ.erase j0,
          if k ≤ (j : ℕ) then
            (Nat.choose (r - 1 - k) ((j : ℕ) - k) : MvPolynomial (Fin r) R) *
              (1 - t) ^ (r - 1 - (j : ℕ)) * t ^ (j : ℕ)
          else 0 := by
      simp_rw [d, Finset.sum_mul]
      have h1 : ∀ j ∈ Finset.univ.erase j0, ∑ k ∈ Finset.Ico 1 ((j : ℕ) + 1),
            c k * (Nat.choose (r - 1 - k) ((j : ℕ) - k) : MvPolynomial (Fin r) R) *
              ((1 - t) ^ (r - 1 - (j : ℕ)) * t ^ (j : ℕ)) =
          ∑ k ∈ Finset.Ico 1 r, if k ≤ (j : ℕ) then c k *
            ((Nat.choose (r - 1 - k) ((j : ℕ) - k) : MvPolynomial (Fin r) R) *
              (1 - t) ^ (r - 1 - (j : ℕ)) * t ^ (j : ℕ)) else 0 := fun j _ ↦ by
        have hfil : (Finset.Ico 1 r).filter (fun k ↦ k ≤ (j : ℕ)) =
            Finset.Ico 1 ((j : ℕ) + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfil]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hrhs]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg (c k * ·) ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkr : k < r := (Finset.mem_Ico.mp hk).2
    have hpow : t ^ k = ∑ m ∈ Finset.range (r - 1 - k + 1),
        (Nat.choose (r - 1 - k) m : MvPolynomial (Fin r) R) *
          (1 - t) ^ (r - 1 - (k + m)) * t ^ (k + m) := by
      rw [show t ^ k = t ^ k * (t + (1 - t)) ^ (r - 1 - k) by ring, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show r - 1 - k - m = r - 1 - (k + m) by omega, pow_add]; ring
    rw [hpow, ← Finset.sum_filter]
    refine (Finset.sum_nbij (fun j : Fin r ↦ (j : ℕ) - k)
      (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun a ha b hb h ↦ Fin.ext (by
        dsimp only at h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2; omega))
      (fun m hm ↦ ⟨⟨k + m, by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega,
            Finset.mem_univ _⟩,
          by dsimp; omega⟩, by dsimp; omega⟩)
      fun j hj ↦ by rw [Nat.add_sub_of_le (Finset.mem_filter.mp hj).2]).symm
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R) := Matrix.of fun i j ↦
    (X i : MvPolynomial (Fin r) R) ^ (YoungDiagram.betaNumber ⊥ r j) * (1 - X i) ^ (j : ℕ)
  let E : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r) R) := Matrix.of fun k j ↦
    if j = j0 then (if k = j0 then 1 - P else d k) else (if k = j then 1 else 0)
  have hE_tri : E.IsLowerTriangular := fun k j hkj ↦ by
    have hlt : k < j := hkj
    have hj0 : j ≠ j0 := fun h ↦ by subst h; exact Nat.not_lt_zero k.val hlt
    simp [E, hj0, hlt.ne]
  have hdetE : E.det = 1 - P := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
      Finset.prod_eq_one fun j hj ↦ by simp [E, (Finset.mem_erase.mp hj).1]]
    simp [E]
  have hME : M * E = Matrix.of fun i j : Fin r ↦
      (X i : MvPolynomial (Fin r) R) ^ (YoungDiagram.rectangle 1 1).betaNumber r j *
        (1 - X i) ^ (j : ℕ) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hj : j = j0
    · subst hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h0 : M i j0 * E j0 j0 = (1 - P) * (X i : MvPolynomial (Fin r) R) ^ (r - 1) := by
        simp only [M, E, Matrix.of_apply, ↓reduceIte, YoungDiagram.betaNumber_def,
          YoungDiagram.rowLen_bot, j0, Nat.zero_add, Nat.sub_zero, pow_zero, mul_one]; ring
      have hsum : ∑ k ∈ Finset.univ.erase j0, M i k * E k j0 = ∑ k ∈ Finset.univ.erase j0,
          d k * ((X i : MvPolynomial (Fin r) R) ^ (r - 1 - (k : ℕ)) * (1 - X i) ^ (k : ℕ)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          simp only [M, E, Matrix.of_apply, ↓reduceIte, (Finset.mem_erase.mp hk).1,
            YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot, Nat.zero_add]; ring
      have heval := (hpoly (y i)).trans (hbern (y i))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), sub_zero,
        show 1 - y i = (X i : MvPolynomial (Fin r) R) by simp [y]] at heval
      rw [h0, hsum, ← heval]
      simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, j0,
        Nat.zero_lt_one, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one,
        show 1 + (r - 1) = r by omega]
      ring
    · have hjpos : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      rw [show ∑ k : Fin r, M i k * E k j = M i j by simp [E, hj]]
      simp only [M, Matrix.of_apply, YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot,
        YoungDiagram.rowLen_rectangle, Nat.lt_one_iff, hjpos, ↓reduceIte]
  rw [← hME, Matrix.det_mul, hdetE, mul_comm]

/-- Every Schur-basis coefficient of `grothendieckSym R r μ` vanishes at Young diagrams `ν` that
do not fit inside the `r × (μ.rowLen 0)` rectangle. -/
theorem schurSymBasis_repr_grothendieckSym_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    (μ : YoungDiagram) {ν : {κ : YoungDiagram // κ.colLen 0 ≤ r}}
    (hν : ¬ ν.1.FitsInBox r (μ.rowLen 0)) :
    (schurSymBasis R r).repr (grothendieckSym R r μ) ν = 0 := by
  by_cases hμ : μ.colLen 0 ≤ r
  · have hrow_lt : μ.rowLen 0 < ν.1.rowLen 0 := by
      rw [YoungDiagram.fitsInBox_iff, not_and_or, not_le, not_le] at hν
      rcases hν with hcol | hlt
      · exact absurd ν.2 (not_le.mpr hcol)
      · exact hlt
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h00 : (0, 0) ∈ ν.1 := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp h00; have hle := ν.2; omega
    rw [grothendieckSym, ite_eq_left hμ, map_sum]
    refine Finset.sum_induction
      (p := fun f : ({κ : YoungDiagram // κ.colLen 0 ≤ r} →₀ R) ↦ f ν = 0)
      _ (fun a b ha hb ↦ by rw [Finsupp.add_apply, ha, hb, add_zero]) rfl fun k hk ↦ ?_
    have hk_le : ∀ j : Fin r, k j ≤ j := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) j))
    by_cases hα : Function.Injective (fun j : Fin r ↦ μ.betaNumber r j + k j)
    · simp only [grothendieckTermSym, hα, ↓reduceDIte, map_smul, Finsupp.smul_apply, smul_eq_mul]
      set κ := sortedBetaDiagram (strictAnti_comp_sortDesc hα)
      have hκ_le : κ.rowLen 0 ≤ μ.rowLen 0 := by
        let j0 : Fin r := ⟨0, hr⟩
        have hb0 : κ.betaNumber r j0 =
            (μ.betaNumber r (Tuple.sortDesc (fun j ↦ μ.betaNumber r j + k j) j0) +
              k (Tuple.sortDesc (fun j ↦ μ.betaNumber r j + k j) j0)) :=
          sortedBetaDiagram_betaNumber (strictAnti_comp_sortDesc hα) j0
        set i := Tuple.sortDesc (fun j ↦ μ.betaNumber r j + k j) j0
        have hi_bound : μ.betaNumber r i + k i ≤ μ.rowLen 0 + (r - 1) := by
          rw [YoungDiagram.betaNumber_def]
          have h1 := μ.rowLen_anti 0 i i.val.zero_le; have h2 := hk_le i; omega
        rw [YoungDiagram.betaNumber_def] at hb0; dsimp [j0] at hb0; omega
      have hne : (⟨κ, sortedBetaDiagram_colLen _⟩ :
          {κ : YoungDiagram // κ.colLen 0 ≤ r}) ≠ ν := by
        intro heq
        have hrow := congrArg (fun x : {κ : YoungDiagram // κ.colLen 0 ≤ r} ↦ x.1.rowLen 0) heq
        dsimp only at hrow; omega
      rw [← schurSymBasis_apply (R := R) (k := r) ⟨κ, sortedBetaDiagram_colLen _⟩,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · simp [grothendieckTermSym, hα]
  · rw [grothendieckSym_eq_zero_of_lt_colLen (not_le.mp hμ), map_zero, Finsupp.zero_apply]

/-- The `R`-algebra endomorphism `f(x_0, …, x_{r-1}) ↦ f(1 - x_0, …, 1 - x_{r-1})` on
`symmetricSubalgebra (Fin r) R`. -/
@[expose] noncomputable def symSubstOneSub (R : Type*) [CommRing R] (r : ℕ) :
    symmetricSubalgebra (Fin r) R →ₐ[R] symmetricSubalgebra (Fin r) R where
  toFun f := ⟨bind₁ (fun i : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X i) f.1, fun e ↦ by
    conv_rhs => rw [← f.2 e, bind₁_rename]
    rw [rename_bind₁]
    congr 1
    ext i
    simp⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by simp)

/-- Coercing `symSubstOneSub R r f` to `MvPolynomial (Fin r) R`. -/
@[simp, grind =]
theorem coe_symSubstOneSub (R : Type*) [CommRing R] (r : ℕ)
    (f : symmetricSubalgebra (Fin r) R) :
    (symSubstOneSub R r f : MvPolynomial (Fin r) R) =
      bind₁ (fun i : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X i) f.1 :=
  rfl

/-- `symSubstOneSub R r` is an involution. -/
@[simp, grind =]
theorem symSubstOneSub_symSubstOneSub (R : Type*) [CommRing R] (r : ℕ)
    (f : symmetricSubalgebra (Fin r) R) :
    symSubstOneSub R r (symSubstOneSub R r f) = f := by
  apply Subtype.ext
  rw [coe_symSubstOneSub, coe_symSubstOneSub, bind₁_bind₁]
  simpa only [map_sub, map_one, bind₁_X_right, sub_sub_cancel, AlgHom.id_apply] using
    AlgHom.congr_fun (bind₁_X_left (σ := Fin r) (R := R)) f.1

private theorem degreeOf_one_sub_X_le {R : Type*} [CommRing R] (r : ℕ) (i j : Fin r) :
    ((1 : MvPolynomial (Fin r) R) - X j).degreeOf i ≤ if i = j then 1 else 0 := by
  refine degreeOf_le_iff.mpr fun d hd ↦ ?_
  have hd' : (1 : MvPolynomial (Fin r) R).coeff d - (X j : MvPolynomial (Fin r) R).coeff d ≠ 0 :=
    by simpa only [coeff_sub] using mem_support_iff.mp hd
  by_cases h0 : d = 0
  · subst h0; simp
  · have hXj : (X j : MvPolynomial (Fin r) R).coeff d ≠ 0 := by
      intro hxj
      apply hd'
      rw [coeff_one, ite_eq_right (Ne.symm h0), hxj, sub_zero]
    rw [coeff_X] at hXj
    have hdj : d = Finsupp.single j 1 := by
      by_contra hne
      exact hXj (ite_eq_right fun h ↦ hne h.symm)
    subst hdj
    simp [Finsupp.single_apply, eq_comm]

private theorem degreeOf_bind₁_one_sub_le {R : Type*} [CommRing R] {r : ℕ}
    (p : MvPolynomial (Fin r) R) (i : Fin r) :
    (bind₁ (fun j : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X j) p).degreeOf i ≤
      p.degreeOf i := by
  conv_lhs => rw [as_sum p, map_sum]
  refine (degreeOf_sum_le i p.support
    fun d ↦ bind₁ (fun j : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X j)
      (monomial d (p.coeff d))).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  simp_rw [map_pow, bind₁_X_right]
  refine (degreeOf_C_mul_le _ i _).trans
    ((degreeOf_prod_le i Finset.univ
      fun j ↦ ((1 : MvPolynomial (Fin r) R) - X j) ^ d j).trans ?_)
  calc ∑ j : Fin r, (((1 : MvPolynomial (Fin r) R) - X j) ^ d j).degreeOf i
      ≤ ∑ j : Fin r, d j * ((1 : MvPolynomial (Fin r) R) - X j).degreeOf i :=
        Finset.sum_le_sum
          (f := fun j : Fin r ↦ (((1 : MvPolynomial (Fin r) R) - X j) ^ d j).degreeOf i)
          fun j _ ↦ degreeOf_pow_le i _ _
    _ ≤ ∑ j : Fin r, d j * (if i = j then 1 else 0) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (degreeOf_one_sub_X_le r i j)
    _ = d i := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ ≤ p.degreeOf i := monomial_le_degreeOf i hd

private theorem coeff_bind₁_one_sub_eq_zero {R : Type*} [CommRing R] {r k : ℕ}
    {f : MvPolynomial (Fin r) R} (hf : ∀ d, f.coeff d ≠ 0 → ∀ i, d i ≤ k)
    {e : Fin r →₀ ℕ} (j : Fin r) (hj : k < e j) :
    (bind₁ (fun i : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X i) f).coeff e = 0 := by
  have hdeg : f.degreeOf j ≤ k := degreeOf_le_iff.mpr fun d hd ↦ hf d (mem_support_iff.mp hd) j
  have hlt : (bind₁ (fun i : Fin r ↦ (1 : MvPolynomial (Fin r) R) - X i) f).degreeOf j < e j :=
    (degreeOf_bind₁_one_sub_le f j).trans_lt (hdeg.trans_lt hj)
  exact notMem_support_iff.mp (notMem_support_of_degreeOf_lt j hlt)

/-- The inverted one-minus-`x` specialization of the stable Grothendieck polynomial,
`grothendieckOneSubInv R r μ := G_μ(1 - x_0⁻¹, …, 1 - x_{r-1}⁻¹)` inside
`SymmetricLaurent R r`. -/
noncomputable def grothendieckOneSubInv (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    SymmetricLaurent R r :=
  dualEquiv R r (ofSym R r (symSubstOneSub R r (grothendieckSym R r μ)))

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubInv`. -/
theorem grothendieckOneSubInv_def (R : Type*) [CommRing R] (r : ℕ) (μ : YoungDiagram) :
    grothendieckOneSubInv R r μ =
      dualEquiv R r (ofSym R r (symSubstOneSub R r (grothendieckSym R r μ))) :=
  (rfl)

/-- If `r < μ.colLen 0`, then `grothendieckOneSubInv R r μ = 0`. -/
theorem grothendieckOneSubInv_eq_zero_of_lt_colLen {R : Type*} [CommRing R] {r : ℕ}
    {μ : YoungDiagram} (h : r < μ.colLen 0) : grothendieckOneSubInv R r μ = 0 := by
  rw [grothendieckOneSubInv_def, grothendieckSym_eq_zero_of_lt_colLen h, map_zero, map_zero,
    map_zero]

/-- The Schur-basis coefficient of `schurSym R r ν` in `symSubstOneSub R r (grothendieckSym R r μ)`
(equivalently, the coefficient of `dualSchur R r ν` in `grothendieckOneSubInv R r μ`), vanishing
when `r < ν.colLen 0`. -/
noncomputable def grothendieckOneSubSchurCoeff (R : Type*) [CommRing R] (r : ℕ)
    (μ ν : YoungDiagram) : R :=
  if hν : ν.colLen 0 ≤ r then
    (schurSymBasis R r).repr (symSubstOneSub R r (grothendieckSym R r μ)) ⟨ν, hν⟩
  else 0

/-- Unfolds `PaperLib.Combinatorics.SymmetricFunction.grothendieckOneSubSchurCoeff`. -/
theorem grothendieckOneSubSchurCoeff_def (R : Type*) [CommRing R] (r : ℕ) (μ ν : YoungDiagram) :
    grothendieckOneSubSchurCoeff R r μ ν =
      if hν : ν.colLen 0 ≤ r then
        (schurSymBasis R r).repr (symSubstOneSub R r (grothendieckSym R r μ)) ⟨ν, hν⟩
      else 0 :=
  (rfl)

/-- **Dual Schur expansion of `grothendieckOneSubInv`** for any box bound `k` with
`μ.rowLen 0 ≤ k`. -/
theorem grothendieckOneSubInv_eq_sum_dualSchur_of_rowLen_le (R : Type*) [CommRing R] {r k : ℕ}
    {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ k) :
    grothendieckOneSubInv R r μ =
      ∑ ν : YoungDiagram.BoxDiagram r k,
        grothendieckOneSubSchurCoeff R r μ ν.1 • dualSchur R r ν.1 := by
  let g := symSubstOneSub R r (grothendieckSym R r μ)
  have hg_bound : ∀ d : Fin r →₀ ℕ, (g : MvPolynomial (Fin r) R).coeff d ≠ 0 →
      ∀ j : Fin r, d j ≤ k := fun d hd j ↦ by
    by_contra hj
    apply hd
    rw [coe_symSubstOneSub]
    refine coeff_bind₁_one_sub_eq_zero (k := k) (fun d' hd' i ↦ ?_) j (not_le.mp hj)
    by_contra hi; apply hd'
    have hrepr : grothendieckSym R r μ =
        ((schurSymBasis R r).repr (grothendieckSym R r μ)).sum
          fun κ c ↦ c • schurSym R r κ.1 := by
      simpa only [Finsupp.linearCombination_apply, schurSymBasis_apply] using
        ((schurSymBasis R r).linearCombination_repr (grothendieckSym R r μ)).symm
    rw [hrepr, Finsupp.sum, ← Subalgebra.val_apply, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    rw [Subalgebra.val_apply, SetLike.val_smul, coeff_smul]
    by_cases hrow : μ.rowLen 0 < κ.1.rowLen 0
    · rw [schurSymBasis_repr_grothendieckSym_eq_zero μ
        (fun hfit ↦ absurd (YoungDiagram.fitsInBox_iff.mp hfit).2 (not_le.mpr hrow)), zero_smul]
    · rw [coe_schurSym,
        coeff_diagramSchurPoly_eq_zero_of_rowLen_lt ((not_lt.mp hrow).trans hμ) i (not_le.mp hi),
        smul_zero]
  have hvan : ∀ κ : {κ : YoungDiagram // κ.colLen 0 ≤ r},
      k < κ.1.rowLen 0 → (schurSymBasis R r).repr g κ = 0 := fun κ hκ ↦ by
    have hr : 0 < r :=
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))).trans_le
        κ.2
    rw [← coeff_mul_staircaseAlt_eq_schurSymBasis_repr]
    refine coeff_mul_eq_zero_of_bound (l := k) (m := r - 1) hg_bound
      (fun _ hd i ↦ coeff_staircaseAlt_le hd i) ⟨0, hr⟩ ?_
    rw [betaWeight_apply, YoungDiagram.betaNumber_def]; dsimp; omega
  have hg_sum : g = ∑ ν : YoungDiagram.BoxDiagram r k,
      grothendieckOneSubSchurCoeff R r μ ν.1 • schurSym R r ν.1 := by
    have h1' : g = ∑ κ ∈ ((schurSymBasis R r).repr g).support,
        (schurSymBasis R r).repr g κ • schurSym R r κ.1 := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum, schurSymBasis_apply] using
        ((schurSymBasis R r).linearCombination_repr g).symm
    let toIdx : YoungDiagram.BoxDiagram r k → {κ : YoungDiagram // κ.colLen 0 ≤ r} :=
      fun ν ↦ ⟨ν.1, ν.colLen_zero_le⟩
    have hsub :
        ((schurSymBasis R r).repr g).support ⊆ Finset.univ.image toIdx := fun κ hκ ↦ by
      have hrow : κ.1.rowLen 0 ≤ k := by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hκ (hvan κ (not_le.mp hlt))
      exact Finset.mem_image.mpr
        ⟨⟨κ.1, YoungDiagram.fitsInBox_iff.mpr ⟨κ.2, hrow⟩⟩, Finset.mem_univ _, rfl⟩
    rw [h1', Finset.sum_subset hsub fun κ _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul],
      Finset.sum_image (g := toIdx) fun _ _ _ _ h ↦
        Subtype.ext (congrArg (fun x : {κ : YoungDiagram // κ.colLen 0 ≤ r} ↦ x.1) h)]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      simp [toIdx, grothendieckOneSubSchurCoeff, ν.colLen_zero_le, g]
  change dualEquiv R r (ofSym R r g) = _
  rw [hg_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, map_smul, dualSchur_def]

/-- **Dual Schur expansion of `grothendieckOneSubInv`**: for `μ : YoungDiagram.BoxDiagram r k`,
`grothendieckOneSubInv R r μ.1` expands `R`-linearly in `dualSchur R r ν.1` over
`ν : YoungDiagram.BoxDiagram r k`. -/
theorem grothendieckOneSubInv_eq_sum_dualSchur (R : Type*) [CommRing R] {r k : ℕ}
    (μ : YoungDiagram.BoxDiagram r k) :
    grothendieckOneSubInv R r μ.1 =
      ∑ ν : YoungDiagram.BoxDiagram r k,
        grothendieckOneSubSchurCoeff R r μ.1 ν.1 • dualSchur R r ν.1 :=
  grothendieckOneSubInv_eq_sum_dualSchur_of_rowLen_le R (μ.rowLen_le 0)

/-- Every `grothendieckOneSubInv R r μ` belongs to `dualSchurBoxSpan R r l`
whenever `μ.rowLen 0 ≤ l`. -/
theorem grothendieckOneSubInv_mem_dualSchurBoxSpan (R : Type*) [CommRing R] {r l : ℕ}
    {μ : YoungDiagram} (hμ : μ.rowLen 0 ≤ l) :
    grothendieckOneSubInv R r μ ∈ dualSchurBoxSpan R r l := by
  rw [grothendieckOneSubInv_eq_sum_dualSchur_of_rowLen_le R hμ]
  exact Submodule.sum_mem _ fun ν _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

/-- For the empty diagram `⊥`, `grothendieckOneSubInv R r ⊥ = 1`. -/
@[simp, grind =]
theorem grothendieckOneSubInv_bot (R : Type*) [CommRing R] (r : ℕ) :
    grothendieckOneSubInv R r ⊥ = 1 := by
  simp [grothendieckOneSubInv_def]

/-- The single-box inverted Grothendieck polynomial equals
`1 - IsLocalization.Away.invSelf (detSym R r)`. -/
theorem grothendieckOneSubInv_one_eq_one_sub_invSelf_detSym (R : Type*) [CommRing R] (r : ℕ) :
    grothendieckOneSubInv R r (YoungDiagram.rectangle 1 1) =
      1 - IsLocalization.Away.invSelf (detSym R r) := by
  have hsub : symSubstOneSub R r (grothendieckSym R r (YoungDiagram.rectangle 1 1)) =
      1 - detSym R r := by
    apply Subtype.ext
    rw [coe_symSubstOneSub, grothendieckSym_one_eq_one_sub_prod R r, map_sub, map_one, map_prod,
      Subalgebra.coe_sub, OneMemClass.coe_one, coe_detSym]
    simp only [map_sub, map_one, bind₁_X_right, sub_sub_cancel]
  rw [grothendieckOneSubInv_def, hsub, map_sub, map_one, map_sub, map_one, dualEquiv_detSym]

/-- The single-box inverted Grothendieck polynomial equals
`1 - dualSchur R r (YoungDiagram.rectangle r 1)`. -/
theorem grothendieckOneSubInv_one_eq_one_sub_dualSchur (R : Type*) [CommRing R] (r : ℕ) :
    grothendieckOneSubInv R r (YoungDiagram.rectangle 1 1) =
      1 - dualSchur R r (YoungDiagram.rectangle r 1) := by
  rw [grothendieckOneSubInv_one_eq_one_sub_invSelf_detSym R r,
    dualSchur_rectangle_eq_invSelf_detSym_pow R r 1, pow_one]

end GrothendieckPolynomials

end PaperLib.Combinatorics.SymmetricFunction
