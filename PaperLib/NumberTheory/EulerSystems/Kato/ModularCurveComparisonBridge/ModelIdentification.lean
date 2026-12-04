/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PicardFunctor.EllipticJacobian
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurvePicard

import all PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ProperModularCurve
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurvePicard
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInfinityChart
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularProperModel
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality

/-!
# Concrete Scheme Identification Between `xOneScheme` and `ModularProperModel.X1Model`

For every level $L \ge 4$ and prime $p \nmid L$, this module constructs the unconditional scheme
isomorphism identifying the base change of `ModularCurveEtaleRealization.xOneScheme L h4` (defined
over `AwayLevel L = ℤ[1/L]`) along `AwayLevel L →+* ZLocAt p` with
`ModularNewform.ModularProperModel.X1Model L p h4 hpL` (defined over `ZLocAt p = ℤ_{(p)}`), and
extends it to all base-change fibers `xOneFiber L h4 S ≅ X1Fiber L p h4 hpL S`:

1. **Base localization `AwayLevel L →+* ZLocAt p`** (`awayLevelToZLocAt`,
   `isLocalization_zLocAt_over_awayLevel`): shows `ZLocAt p` is the localization of `AwayLevel L`
   at the prime-to-$p$ integers.
2. **Chart-level pushout identifications** (`y1InfToY1InfRing`,
   `isLocalization_y1InfRing_over_y1Inf`, `isPushout_y1CoordRing_zLocAt`,
   `isPushout_y1Inf_zLocAt`): identifies both the affine chart `Y1CoordRing` and the infinity chart
   `Y1Inf` with their `ZLocAt p`-counterparts under base change.
3. **Glued integral-model and fiber scheme isomorphisms** (`xOneSchemeBaseChangeZLocAtIso`,
   `xOneFiberIsoX1Fiber`): glues the chart morphisms into an explicit scheme isomorphism over
   `Spec (ZLocAt p)` intertwining `xOneToProjLine` and `x1ToProjLine`, and pastes pullback squares
   to identify `xOneFiber L h4 S ≅ X1Fiber L p h4 hpL S` for every compatible `ZLocAt p`-algebra
   `S` (in particular every characteristic-`0` field `K`, including `ℚ`, `AlgebraicClosure ℚ`,
   `ℂ`, and `PaperLib.Ω`).
4. **Curve geometry, function-field, Picard, diamond, and Galois transport**
   (`isIntegral_xOneFiber_of_charZero`, `geometricallyConnected_xOneFiber_of_charZero`,
   `xOneFiberFunctionFieldEquiv`, `xOneFiberPicZeroEquivX1FiberPicZero`, `xOneFiberDiamondAut`,
   `xOneFiberGaloisAut`): equips `xOneFiber L h4 K` unconditionally with all smooth proper curve
   and `Pic⁰` structures together with commuting diamond and Galois scheme automorphisms.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TensorProduct
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
  hiding Y1CoordRing Y1FunctionField y1CoordRingMap y1CoordRingMap_algebraMap
  y1CoordRingBaseChangeEquiv y1CoordRingBaseChangeEquiv_tmul
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinityChart
  hiding y1InfT y1InfAwayEquiv
open PaperLib.GaloisRepresentation.ModularNewform.ModularInfinitySmooth
open PaperLib.GaloisRepresentation.ModularNewform.ModularProperModel
  hiding x1GlueInl x1GlueInr isDomain_y1CoordRing_rat
open PaperLib.GaloisRepresentation.ModularNewform.ModularFiberIntegrality
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurvePicard

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge

/-! ### 1. Base Localization `AwayLevel L →+* ZLocAt p` and Characteristic-Zero Towers -/


/-! ### 2. Chart-Level Base-Change Pushouts for `Y1CoordRing` and `Y1Inf` -/

section ChartBaseChange

/-- Equality of the two `y1JInvariant` definitions from `ModularCurveEtaleRealization` and
`ModularNewform.ModularCurveCover`. -/
private theorem y1JInvariant_eq_cover (R : Type) [CommRing R] (L : ℕ) [NeZero L] :
    ModularCurveEtaleRealization.y1JInvariant R L =
      PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover.y1JInvariant R L :=
  (y1JInvariant_eq_j R L).trans
    (PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover.y1JInvariant_eq_curve_j
      R L).symm

/-- Equality of `y1InvJFunc ℚ L` with `(algebraMap (Y1CoordRing ℚ L) _ (y1JInvariant ℚ L))⁻¹`. -/
private theorem y1InvJFunc_eq (L : ℕ) [NeZero L] [IsDomain (Y1CoordRing ℚ L)] :
    y1InvJFunc ℚ L =
      (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L))⁻¹ := by
  rw [y1JInvariant_eq_cover ℚ L]
  rfl


/-- Helper: every finite set of polynomials over `ZLocAt p` has a common prime-to-`p` integer
denominator clearing all coefficients to `ℤ[X]`. -/
private theorem exists_primeCompl_mul_poly_mem_int (p : ℕ) [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (f : ι → (ZLocAt p)[X]) :
    ∃ d : (intPrimeIdeal p).primeCompl, ∀ i ∈ s, ∃ g : ℤ[X],
      g.map (algebraMap ℤ (ZLocAt p)) = Polynomial.C (algebraMap ℤ (ZLocAt p) d.1) * f i := by
  classical
  have hsingle : ∀ P : (ZLocAt p)[X],
      ∃ d : (intPrimeIdeal p).primeCompl, ∃ g : ℤ[X],
        g.map (algebraMap ℤ (ZLocAt p)) = Polynomial.C (algebraMap ℤ (ZLocAt p) d.1) * P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      obtain ⟨d₁, g₁, hg₁⟩ := h₁
      obtain ⟨d₂, g₂, hg₂⟩ := h₂
      refine ⟨d₁ * d₂, Polynomial.C d₂.1 * g₁ + Polynomial.C d₁.1 * g₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hg₁, hg₂,
        Submonoid.coe_mul, map_mul]
      ring
    | monomial n c =>
      obtain ⟨⟨a, d⟩, hcd⟩ := IsLocalization.surj (intPrimeIdeal p).primeCompl c
      refine ⟨d, Polynomial.monomial n a, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm, hcd]
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | @insert a t _ ih =>
    obtain ⟨d₁, g₁, hg₁⟩ := hsingle (f a)
    obtain ⟨d₂, hd₂⟩ := ih
    refine ⟨d₁ * d₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · refine ⟨Polynomial.C d₂.1 * g₁, ?_⟩
      simp only [Polynomial.map_mul, Polynomial.map_C, hg₁, Submonoid.coe_mul, map_mul]
      ring
    · obtain ⟨g, hg⟩ := hd₂ i hit
      refine ⟨Polynomial.C d₁.1 * g, ?_⟩
      simp only [Polynomial.map_mul, Polynomial.map_C, hg, Submonoid.coe_mul, map_mul]
      ring


end ChartBaseChange

/-! ### 3. Glued Integral-Model and Fiber Scheme Isomorphisms -/


/-! ### 4. Curve Geometry, Function-Field, Picard, Diamond, and Galois Transport -/

section CurvePicardDiamondGalois


/-- Transport of `LineBundleClass.picZeroOfHom` along a `K`-scheme isomorphism between smooth
proper geometrically connected curves. -/
def picZeroOfHomEquivOfOverIso {K : Type} [Field K] {X Y : Scheme.{0}}
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [GeometricallyConnected (Y ↘ Spec (.of K))]
    (e : X ≅ Y) (he : e.hom ≫ (Y ↘ Spec (.of K)) = X ↘ Spec (.of K)) :
    LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) ≃+
      LineBundleClass.picZeroOfHom (Y ↘ Spec (.of K)) := by
  have _ : IsIntegral X := isIntegral_of_smoothCurve K X
  have _ : IsIntegral Y := isIntegral_of_smoothCurve K Y
  have _ := isDiscreteValuationRing_stalk_of_smoothCurve K X
  have _ := isDiscreteValuationRing_stalk_of_smoothCurve K Y
  have _ := fact_coheight_le_one_of_smoothCurve K X
  have _ := fact_coheight_le_one_of_smoothCurve K Y
  have _ := finiteDimensional_cohomology_one_of_smoothCurve K X
  have _ := finiteDimensional_cohomology_one_of_smoothCurve K Y
  have _ : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of K))).mp inferInstance
  have _ : CompactSpace Y := (quasiCompact_iff_compactSpace (Y ↘ Spec (.of K))).mp inferInstance
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of K))
  have _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of K))
  have he_inv : e.inv ≫ (X ↘ Spec (.of K)) = Y ↘ Spec (.of K) := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hmem_fwd : ∀ a ∈ LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)),
      (LineBundleClass.pullbackHom e.inv).toAdditive a ∈
        LineBundleClass.picZeroOfHom (Y ↘ Spec (.of K)) := by
    intro a ha
    have hdeg := LineBundleClass.eulerDegree_pullback_of_isIso (k := K) e.inv he_inv a.toMul
    rw [LineBundleClass.picZeroOfHom_over_eq, LineBundleClass.mem_picZero_iff] at ha ⊢
    rw [MonoidHom.coe_toAdditive, Function.comp_apply, Function.comp_apply, toMul_ofMul,
      LineBundleClass.pullbackHom_apply]
    exact hdeg.trans ha
  have hmem_inv : ∀ b ∈ LineBundleClass.picZeroOfHom (Y ↘ Spec (.of K)),
      (LineBundleClass.pullbackHom e.hom).toAdditive b ∈
        LineBundleClass.picZeroOfHom (X ↘ Spec (.of K)) := by
    intro b hb
    have hdeg := LineBundleClass.eulerDegree_pullback_of_isIso (k := K) e.hom he b.toMul
    rw [LineBundleClass.picZeroOfHom_over_eq, LineBundleClass.mem_picZero_iff] at hb ⊢
    rw [MonoidHom.coe_toAdditive, Function.comp_apply, Function.comp_apply, toMul_ofMul,
      LineBundleClass.pullbackHom_apply]
    exact hdeg.trans hb
  exact
    { toFun := fun ⟨a, ha⟩ ↦ ⟨(LineBundleClass.pullbackHom e.inv).toAdditive a, hmem_fwd a ha⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨(LineBundleClass.pullbackHom e.hom).toAdditive b, hmem_inv b hb⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext <| by
        apply Additive.toMul.injective
        dsimp only
        rw [MonoidHom.coe_toAdditive, MonoidHom.coe_toAdditive]
        simp only [Function.comp_apply, toMul_ofMul, LineBundleClass.pullbackHom_apply,
          LineBundleClass.pullback_comp, e.hom_inv_id, LineBundleClass.pullback_id]
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext <| by
        apply Additive.toMul.injective
        dsimp only
        rw [MonoidHom.coe_toAdditive, MonoidHom.coe_toAdditive]
        simp only [Function.comp_apply, toMul_ofMul, LineBundleClass.pullbackHom_apply,
          LineBundleClass.pullback_comp, e.inv_hom_id, LineBundleClass.pullback_id]
      map_add' := fun ⟨a₁, _⟩ ⟨a₂, _⟩ ↦ Subtype.ext (map_add _ a₁ a₂) }


end CurvePicardDiamondGalois

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
