/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalCuspPlace
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeBase
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalHeckeModel

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveAffine
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveDescent
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel

/-!
# Algebraic `ℚ`-Model of `X₁(L)`, Rational Cusp Place, and Complex Kummer/Hecke Compatibility

For every integer $L \ge 5$, this module assembles the complete algebraic $\mathbb{Q}$-model of the
modular curve $X_1(L)$ together with all four non-Igusa ingredients of
`ModularCurveDescent.HasAlgModelAndIgusa`:

1. **Algebraic $\mathbb{Q}$-model and complex comparison**: the rational function field
   `Y1RatFunctionField L` (`IsFunctionField ℚ`, `IsIntegrallyClosedIn ℚ`) and its complex
   comparison isomorphism `y1RatComplexEquiv hL : FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L) ≃ₐ[ℂ]
   ℳ(X1 L)` from `RationalBaseModel`.
2. **$\mathbb{Q}$-rational degree-$1$ cusp place**: `ratCuspPlace L hL : Place ℚ
   (Y1RatFunctionField L)` with `(ratCuspPlace L hL).degree = 1`, obtained by pulling back the
   $q$-adic valuation on $\mathbb{Q}((q))$ along the rational Tate curve $(\mathrm{Tate}(q^L), q)$
   in `RationalCuspPlace`.
3. **$\mathbb{Q}$-defined diamond automorphisms and dual-symbol compatibility**:
   `y1RatDiamondAut hL u : Y1RatFunctionField L ≃ₐ[ℚ] Y1RatFunctionField L`, its complex
   base-change intertwining with `ModularCurveHecke.analyticDiamondAut hL u`, and exact
   compatibility with `ModularSymbolFreeness.cuspidalDiamondDual` under
   `ModularCurveDescent.picZeroComplexEquivDualSymbols`
   (`picZeroComplexEquivDualSymbols_y1RatDiamondAut`).
4. **$\mathbb{Q}$-defined Hecke correspondence spans and dual-symbol compatibility**: for every
   prime $\ell \nmid L$, the rational function field `Y1EllRatFunctionField hL hℓ.two_le` with its
   finite degeneracy embeddings `(y1RatHeckeComap₂ hL hℓ hcop, y1RatHeckeComap₁ hL hℓ hcop)` and
   exact compatibility with `ModularSymbolFreeness.cuspidalHeckeTDual` under
   `ModularCurveDescent.picZeroComplexEquivDualSymbols`
   (`picZeroComplexEquivDualSymbols_y1RatHeckeSpan`).
5. **Top-level reduction to Igusa–Kronecker congruence**:
   `hasAlgModelAndIgusa_of_igusa_congruence` reduces `ModularCurveDescent.HasAlgModelAndIgusa` to
   good-reduction inertia triviality and the Igusa–Kronecker congruence for the explicit
   $\mathbb{Q}$-models `(Y1RatFunctionField L, Y1EllRatFunctionField hL hℓ.two_le)`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Ch. 6–7.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer GTM 228, 2005, Ch. 7.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open PaperLib.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.CorrSpanFunctoriality
open PaperLib.GaloisRepresentation.ModularNewform.HeckeCorrRepresentation
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveAffine
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open PaperLib.GaloisRepresentation.ModularNewform.RationalCuspPlace
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeBase
open PaperLib.GaloisRepresentation.ModularNewform.RationalHeckeModel
open scoped IntermediateField NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.RationalModularModel

/-! ### Section 1: Rational Diamond Automorphisms and Complex Base-Change Intertwining -/

section RationalDiamond

/-- The $\mathbb{Q}$-algebra diamond automorphism of `Y1RatCoordRing L` induced by
$(E, P) \mapsto (E, u \cdot P)$ for $u \in (\mathbb{Z}/L\mathbb{Z})^\times$. -/
def y1RatDiamondCoordAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    Y1RatCoordRing L ≃ₐ[ℚ] Y1RatCoordRing L :=
  AlgEquiv.ofRingEquiv (f := yOneDiamondCoordAut ℚ L (by omega) u)
    (yOneDiamondCoordAut_structureMap ℚ L (by omega) u)

/-- The $\mathbb{Q}$-algebra diamond automorphism of `Y1RatFunctionField L` induced by
$(E, P) \mapsto (E, u \cdot P)$ for $u \in (\mathbb{Z}/L\mathbb{Z})^\times$. -/
def y1RatDiamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    Y1RatFunctionField L ≃ₐ[ℚ] Y1RatFunctionField L :=
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  AlgEquiv.ofRingEquiv (f := yOneDiamondFuncAut ℚ L (by omega) u) fun q ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ (Y1RatCoordRing L) (Y1RatFunctionField L)]
    change fractionRingRingEquiv (yOneDiamondCoordAut ℚ L (by omega) u)
        (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L)
          (((Scheme.ΓSpecIso (.of ℚ)).inv ≫
            (EllObj.yOne specQ L).structureMap.appTop).hom q)) = _
    rw [fractionRingRingEquiv_algebraMap, yOneDiamondCoordAut_structureMap ℚ L (by omega) u q]
    rfl

theorem y1RatDiamondAut_algebraMap {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ)
    (a : Y1RatCoordRing L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    y1RatDiamondAut hL u (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a) =
      algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) (y1RatDiamondCoordAut hL u a) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  exact fractionRingRingEquiv_algebraMap (yOneDiamondCoordAut ℚ L (by omega) u) a

@[simp]
theorem y1RatDiamondAut_one {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    y1RatDiamondAut hL 1 = 1 := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  ext x
  change yOneDiamondFuncAut ℚ L (by omega) 1 x = x
  rw [yOneDiamondFuncAut_one]; rfl

theorem y1RatDiamondAut_mul {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u v : (ZMod L)ˣ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    y1RatDiamondAut hL (u * v) = y1RatDiamondAut hL u * y1RatDiamondAut hL v := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  ext x
  change yOneDiamondFuncAut ℚ L (by omega) (u * v) x =
    yOneDiamondFuncAut ℚ L (by omega) u (yOneDiamondFuncAut ℚ L (by omega) v x)
  rw [yOneDiamondFuncAut_mul]; rfl

@[simp]
theorem y1RatDiamondAut_inv {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    y1RatDiamondAut hL u⁻¹ = (y1RatDiamondAut hL u)⁻¹ := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  apply eq_inv_of_mul_eq_one_left
  rw [← y1RatDiamondAut_mul, inv_mul_cancel, y1RatDiamondAut_one]

/-- Base-change compatibility of the diamond endomorphism between `EllObj.yOne specC L` and
`EllObj.yOne specQ L`. -/
theorem yOneBaseChangeHom_diamondEllHom {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ) :
    forgetBaseEllHom specCtoQ (algDiamondEndo hL u) ≫ yOneBaseChangeHom (by omega) =
      yOneBaseChangeHom (by omega) ≫ yOneDiamondEllHom specQ L (by omega) u := by
  have hord := ModularCurveAffine.isOfNaiveExactOrder_pow_unit
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := specC) (N := L)) u
  refine (EllObj.existsUnique_hom_yOne (B := specQ) (N := L)
    (X := forgetBaseEllObj specCtoQ (EllObj.yOne specC L)) (by omega) hord).unique ?_ ?_
  · rw [pointsPullback_yOneι_comp_gen (by omega), yOneBaseChangeHom_pullback_point (by omega)]
    change EllipticCurveGeom.pointsPullback (algDiamondEndo hL u).isPullback
        (algDiamondEndo hL u).zero_total (EllObj.yOnePoint (B := specC) (N := L)) = _
    rw [pointsPullback_yOnePoint_gen (by omega) (algDiamondEndo hL u), algDiamondEndo_spec hL u]
  · rw [pointsPullback_yOneι_comp_gen (by omega),
      yOneDiamondEllHom_pointsPullback specQ L (by omega) u, map_pow,
      pointsPullback_yOnePoint_gen (by omega) (yOneBaseChangeHom (by omega)),
      yOneBaseChangeHom_pullback_point (by omega)]

/-- The complex base-change coordinate isomorphism `y1RatBaseChangeCoordEquiv` intertwines
`y1RatDiamondCoordAut hL u` with `ModularCurveAffine.algDiamondCoordAut hL u`. -/
theorem y1RatBaseChangeCoordEquiv_diamondCoordAut {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ)
    (c : ℂ) (a : Y1RatCoordRing L) :
    y1RatBaseChangeCoordEquiv (by omega) (c ⊗ₜ[ℚ] y1RatDiamondCoordAut hL u a) =
      algDiamondCoordAut hL u (y1RatBaseChangeCoordEquiv (by omega) (c ⊗ₜ[ℚ] a)) := by
  rw [y1RatBaseChangeCoordEquiv_tmul, y1RatBaseChangeCoordEquiv_tmul, map_mul, AlgEquiv.commutes]
  congr 1
  change ((yOneDiamondEllHom specQ L (by omega) u).base.appTop ≫
      (yOneBaseChangeHom (by omega)).base.appTop) a =
    ((yOneBaseChangeHom (by omega)).base.appTop ≫ (algDiamondEndo hL u).base.appTop) a
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
    ← yOneBaseChangeHom_diamondEllHom hL u, EllObj.comp_base]

private lemma tmul_eq_algebraMap_mul_one_tmul {F : Type} [Field F] [Algebra ℚ F]
    (c : ℂ) (y : F) :
    algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (c ⊗ₜ[ℚ] y) =
      algebraMap ℂ (FractionRing (ℂ ⊗[ℚ] F)) c *
        algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) ((1 : ℂ) ⊗ₜ[ℚ] y) := by
  rw [IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)), ← map_mul]
  congr 1
  change c ⊗ₜ[ℚ] y = (c ⊗ₜ[ℚ] (1 : F)) * ((1 : ℂ) ⊗ₜ[ℚ] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

/-- On pure tensors `c ⊗ₜ x`, `y1RatComplexEquiv hL` intertwines `y1RatDiamondAut hL u` with
`ModularCurveHecke.analyticDiamondAut hL u`. -/
theorem y1RatComplexEquiv_diamondAut_tmul {L : ℕ} (hL : 5 ≤ L) [NeZero L] (u : (ZMod L)ˣ)
    (c : ℂ) (x : Y1RatFunctionField L) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (ℂ ⊗[ℚ] Y1RatFunctionField L) := isDomain_complex_tensorProduct_y1Rat hL
    y1RatComplexEquiv hL
        (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
          (c ⊗ₜ[ℚ] y1RatDiamondAut hL u x)) =
      analyticDiamondAut hL u
        (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
            (c ⊗ₜ[ℚ] x))) := by
  intro _ _
  let emb : Y1RatFunctionField L →+* RiemannSurface.MeromorphicFunction (X1 L) :=
    (y1RatComplexEquiv hL).toRingHom.comp
      ((algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L)
          (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))).comp
        (Algebra.TensorProduct.includeRight (R := ℚ) (A := ℂ)
          (B := Y1RatFunctionField L)).toRingHom)
  have h1 : ∀ y : Y1RatFunctionField L,
      emb (y1RatDiamondAut hL u y) = analyticDiamondAut hL u (emb y) := by
    have hring : emb.comp (y1RatDiamondAut hL u).toRingHom =
        (analyticDiamondAut hL u).toRingHom.comp emb := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Y1RatCoordRing L))
      refine RingHom.ext fun a ↦ ?_
      change y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
            ((1 : ℂ) ⊗ₜ[ℚ] y1RatDiamondAut hL u
              (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a))) =
        analyticDiamondAut hL u (y1RatComplexEquiv hL
          (algebraMap (ℂ ⊗[ℚ] Y1RatFunctionField L) (FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L))
            ((1 : ℂ) ⊗ₜ[ℚ] algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a)))
      rw [y1RatDiamondAut_algebraMap, y1RatComplexEquiv_algebraMap_tmul,
        y1RatComplexEquiv_algebraMap_tmul, y1RatBaseChangeCoordEquiv_diamondCoordAut,
        y1CoordRingToMeromorphicX1_algDiamondCoordAut]
    exact fun y ↦ congrArg (fun ρ : Y1RatFunctionField L →+* _ ↦ ρ y) hring
  rw [tmul_eq_algebraMap_mul_one_tmul c (y1RatDiamondAut hL u x),
    tmul_eq_algebraMap_mul_one_tmul c x, map_mul, map_mul, map_mul, AlgEquiv.commutes,
    AlgEquiv.commutes]
  exact congrArg (algebraMap ℂ _ c * ·) (h1 x)

/-- **Complex base-change intertwining for `y1RatDiamondAut`**: under `y1RatComplexEquiv hL`,
`complexBaseChangeAlgHom` of `y1RatDiamondAut hL u` equals `analyticDiamondAut hL u`. -/
theorem y1RatComplexEquiv_complexBaseChangeAlgHom_diamondAut {L : ℕ} (hL : 5 ≤ L) [NeZero L]
    (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
    ∀ z : FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L),
      y1RatComplexEquiv hL
          (complexBaseChangeAlgHom (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL)
            (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL)
            (y1RatDiamondAut hL u).toAlgHom z) =
        analyticDiamondAut hL u (y1RatComplexEquiv hL z) := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  exact complexBaseChangeAlgHom_intertwine (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1RatFunctionField hL)
    (isIntegrallyClosedIn_y1RatFunctionField hL)
    (y1RatComplexEquiv hL) (y1RatComplexEquiv hL)
    (y1RatDiamondAut hL u).toAlgHom (analyticDiamondAut hL u).toAlgHom
    (fun c x ↦ y1RatComplexEquiv_diamondAut_tmul hL u c x)

end RationalDiamond

/-! ### Section 2: Complex Kummer/Dual-Symbol Compatibility for Diamond and Hecke Spans -/

section DualSymbolsCompatibility

private theorem restrictPicZeroEquivToTorsion_complexSpan
    {F₀ E₀ F' E' : Type} [Field F₀] [Field E₀] [Field F'] [Field E']
    [Algebra ℚ F₀] [Algebra ℚ E₀] [Algebra ℂ F'] [Algebra ℂ E']
    (hF₀ : IsFunctionField ℚ F₀) (hex₀ : IsIntegrallyClosedIn ℚ F₀)
    (hE₀ : IsFunctionField ℚ E₀) (hexE₀ : IsIntegrallyClosedIn ℚ E₀)
    (hF' : IsFunctionField ℂ F') (hE' : IsFunctionField ℂ E')
    (eF : let _ := isDomain_complex_tensorProduct hF₀ hex₀; FractionRing (ℂ ⊗[ℚ] F₀) ≃ₐ[ℂ] F')
    (eE : let _ := isDomain_complex_tensorProduct hE₀ hexE₀; FractionRing (ℂ ⊗[ℚ] E₀) ≃ₐ[ℂ] E')
    (ι₁ ι₂ : F₀ →ₐ[ℚ] E₀) (ι₁' ι₂' : F' →ₐ[ℂ] E')
    [FiniteDimensional ι₁.fieldRange E₀] [FiniteDimensional ι₂.fieldRange E₀]
    [FiniteDimensional ι₁'.fieldRange E'] [FiniteDimensional ι₂'.fieldRange E']
    (hcomm₁ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      let _ := isDomain_complex_tensorProduct hE₀ hexE₀
      ∀ z, eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁ z) = ι₁' (eF z))
    (hcomm₂ : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      let _ := isDomain_complex_tensorProduct hE₀ hexE₀
      ∀ z, eE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂ z) = ι₂' (eF z))
    (n : ℕ)
    (x : let _ := isDomain_complex_tensorProduct hF₀ hex₀
      AddSubgroup.torsionBy
        (Divisor.degreeClass (isFunctionField_complex_tensorProduct hF₀ hex₀)).ker (n : ℤ)) :
    let _ := isDomain_complex_tensorProduct hF₀ hex₀
    restrictPicZeroEquivToTorsion (isFunctionField_complex_tensorProduct hF₀ hex₀) hF' n
        (degreeZeroClassGroupEquivOfAlgEquiv _ hF' eF)
        (complexSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ x) =
      restrictPicZeroEndToTorsion hF' n (spanPicZeroEnd hF' hE' ι₁' ι₂')
        (restrictPicZeroEquivToTorsion (isFunctionField_complex_tensorProduct hF₀ hex₀) hF' n
          (degreeZeroClassGroupEquivOfAlgEquiv _ hF' eF) x) := by
  let _ := isDomain_complex_tensorProduct hF₀ hex₀
  let _ := isDomain_complex_tensorProduct hE₀ hexE₀
  let hCF := isFunctionField_complex_tensorProduct hF₀ hex₀
  let hCE := isFunctionField_complex_tensorProduct hE₀ hexE₀
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₁
  let _ := finiteDimensional_complexBaseChangeAlgHom_fieldRange hF₀ hex₀ hE₀ hexE₀ ι₂
  apply Subtype.ext
  exact (coe_restrictPicZeroEquivToTorsion_apply hCF hF' n
      (degreeZeroClassGroupEquivOfAlgEquiv hCF hF' eF)
      (complexSpanPicZeroTorsionEnd hF₀ hex₀ hE₀ hexE₀ n ι₁ ι₂ x)).trans <|
    (congrArg (degreeZeroClassGroupEquivOfAlgEquiv hCF hF' eF)
      (coe_restrictPicZeroEndToTorsion_apply hCF n
        (spanPicZeroEnd hCF hCE (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
          (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂)) x)).trans <|
    (degreeZeroClassGroupEquivOfAlgEquiv_spanPicZeroEnd hCF hCE hF' hE'
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₁)
      (complexBaseChangeAlgHom hF₀ hex₀ hE₀ hexE₀ ι₂) ι₁' ι₂' eF eE
      (AlgHom.ext hcomm₁) (AlgHom.ext hcomm₂) x.1).trans <|
    ((coe_restrictPicZeroEndToTorsion_apply hF' n (spanPicZeroEnd hF' hE' ι₁' ι₂')
        (restrictPicZeroEquivToTorsion hCF hF' n
          (degreeZeroClassGroupEquivOfAlgEquiv hCF hF' eF) x)).trans
      (congrArg (spanPicZeroEnd hF' hE' ι₁' ι₂')
        (coe_restrictPicZeroEquivToTorsion_apply hCF hF' n
          (degreeZeroClassGroupEquivOfAlgEquiv hCF hF' eF) x))).symm

/-- **Diamond equivariance on `Pic⁰[n]` against dual modular symbols**: matches the diamond
compatibility condition in `ModularCurveDescent.HasAlgModelAndIgusa`. -/
theorem picZeroComplexEquivDualSymbols_y1RatDiamondAut {L n : ℕ} (hL : 5 ≤ L) [NeZero L]
    (hn : 1 ≤ n) (u : (ZMod L)ˣ) :
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
    ∀ x, picZeroComplexEquivDualSymbols (isFunctionField_y1RatFunctionField hL)
        (isIntegrallyClosedIn_y1RatFunctionField hL) hL (y1RatComplexEquiv hL) hn
        (complexAutPicZeroTorsionEnd (isFunctionField_y1RatFunctionField hL)
          (isIntegrallyClosedIn_y1RatFunctionField hL) n (y1RatDiamondAut hL u) x) =
      cuspidalDiamondDual L n u
        (picZeroComplexEquivDualSymbols (isFunctionField_y1RatFunctionField hL)
          (isIntegrallyClosedIn_y1RatFunctionField hL) hL (y1RatComplexEquiv hL) hn x) := by
  intro _ _ x
  let _ := finiteDimensional_algEquiv_fieldRange (y1RatDiamondAut hL u)
  let _ := finiteDimensional_id_fieldRange ℚ (Y1RatFunctionField L)
  let _ := finiteDimensional_algEquiv_fieldRange (analyticDiamondAut hL u)
  let _ := finiteDimensional_id_fieldRange ℂ (RiemannSurface.MeromorphicFunction (X1 L))
  have hid : ∀ z : FractionRing (ℂ ⊗[ℚ] Y1RatFunctionField L),
      y1RatComplexEquiv hL
          (complexBaseChangeAlgHom (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL)
            (isFunctionField_y1RatFunctionField hL)
            (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgHom.id ℚ _) z) =
        AlgHom.id ℂ _ (y1RatComplexEquiv hL z) :=
    complexBaseChangeAlgHom_intertwine (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
      (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
      (y1RatComplexEquiv hL) (y1RatComplexEquiv hL) (AlgHom.id ℚ _) (AlgHom.id ℂ _)
      (fun _ _ ↦ rfl)
  let y := restrictPicZeroEquivToTorsion
    (isFunctionField_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL))
    (isFunctionField_X1 hL) n (degreeZeroClassGroupEquivOfAlgEquiv _ _ (y1RatComplexEquiv hL)) x
  have hstep1 := restrictPicZeroEquivToTorsion_complexSpan
    (isFunctionField_y1RatFunctionField hL) (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1RatFunctionField hL) (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_X1 hL) (isFunctionField_X1 hL)
    (y1RatComplexEquiv hL) (y1RatComplexEquiv hL)
    (y1RatDiamondAut hL u).toAlgHom (AlgHom.id ℚ _)
    (analyticDiamondAut hL u).toAlgHom (AlgHom.id ℂ _)
    (y1RatComplexEquiv_complexBaseChangeAlgHom_diamondAut hL u) hid n x
  have hstep2 := restrictPicZeroEndToTorsion_spanPicZeroEnd_analyticDiamondAut_eq hL u (n := n) y
  have hstep3 := analyticKummerPicardEquiv_analyticDiamondPicZero hL hn u y
  have hstep4 := cuspidalDiamondDual_eq (L := L) (n := n) u (analyticKummerPicardEquiv hL hn y)
  exact ((congrArg (analyticKummerPicardEquiv hL hn) (hstep1.trans hstep2)).trans hstep3).trans
    hstep4.symm

/-- **Hecke span equivariance on `Pic⁰[n]` against dual modular symbols**: matches the Hecke
compatibility condition in `ModularCurveDescent.HasAlgModelAndIgusa`. -/
theorem picZeroComplexEquivDualSymbols_y1RatHeckeSpan {L ℓ n : ℕ} (hL : 5 ≤ L) [NeZero L]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) (hn : 1 ≤ n) :
    let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
    let hcop : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
    let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcop
    let _ := isDomain_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL)
    let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcop
    let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcop
    ∀ x, picZeroComplexEquivDualSymbols (isFunctionField_y1RatFunctionField hL)
        (isIntegrallyClosedIn_y1RatFunctionField hL) hL (y1RatComplexEquiv hL) hn
        (complexSpanPicZeroTorsionEnd (isFunctionField_y1RatFunctionField hL)
          (isIntegrallyClosedIn_y1RatFunctionField hL)
          (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
          (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop) n
          (y1RatHeckeComap₂ hL hℓ hcop) (y1RatHeckeComap₁ hL hℓ hcop) x) =
      cuspidalHeckeTDual L ℓ n
        (picZeroComplexEquivDualSymbols (isFunctionField_y1RatFunctionField hL)
          (isIntegrallyClosedIn_y1RatFunctionField hL) hL (y1RatComplexEquiv hL) hn x) := by
  intro _ hcop _ _ _ _ _ x
  let _ := finiteDimensional_heckeComap₂ hL hcop
  let _ := finiteDimensional_heckeComap₁ hL hcop
  let y := restrictPicZeroEquivToTorsion
    (isFunctionField_complex_tensorProduct (isFunctionField_y1RatFunctionField hL)
      (isIntegrallyClosedIn_y1RatFunctionField hL))
    (isFunctionField_X1 hL) n (degreeZeroClassGroupEquivOfAlgEquiv _ _ (y1RatComplexEquiv hL)) x
  have hstep1 := restrictPicZeroEquivToTorsion_complexSpan
    (isFunctionField_y1RatFunctionField hL) (isIntegrallyClosedIn_y1RatFunctionField hL)
    (isFunctionField_y1EllRatFunctionField hL hℓ hcop)
    (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcop)
    (isFunctionField_X1 hL) (isFunctionField_X1Upper0 hL hcop)
    (y1RatComplexEquiv hL) (y1EllRatComplexEquiv hL hℓ hcop)
    (y1RatHeckeComap₂ hL hℓ hcop) (y1RatHeckeComap₁ hL hℓ hcop)
    (heckeComap₂ hcop) (heckeComap₁ L ℓ)
    (y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₂ hL hℓ hcop)
    (y1EllRatComplexEquiv_complexBaseChangeAlgHom_heckeComap₁ hL hℓ hcop) n x
  have hstep2 := restrictPicZeroEndToTorsion_spanPicZeroEnd_heckeComap_eq hL hℓ hℓL (n := n) y
  have hstep3 := analyticKummerPicardEquiv_analyticHeckeTPicZero hL hn hℓ hℓL y
  have hstep4 := cuspidalHeckeTDual_eq hℓ hℓL (n := n) (analyticKummerPicardEquiv hL hn y)
  exact ((congrArg (analyticKummerPicardEquiv hL hn) (hstep1.trans hstep2)).trans hstep3).trans
    hstep4.symm

end DualSymbolsCompatibility

/-! ### Section 3: Reduction of `ModularCurveDescent.HasAlgModelAndIgusa` to Igusa–Kronecker -/

section Assembly

/-- **Algebraic `ℚ`-model assembly for `ModularCurveDescent.HasAlgModelAndIgusa`**: supplies the
explicit $\mathbb{Q}$-model `Y1RatFunctionField L`, the $\mathbb{Q}$-rational degree-$1$ cusp place
`ratCuspPlace L hL`, the complex comparison `y1RatComplexEquiv hL`, the diamond automorphisms
`y1RatDiamondAut hL`, and the Hecke spans `(Y1EllRatFunctionField hL hℓ.two_le, y1RatHeckeComap₂,
y1RatHeckeComap₁)` together with all complex Kummer/Hecke compatibilities, reducing
`HasAlgModelAndIgusa L s p hL hp` solely to inertia triviality and the Igusa–Kronecker congruence
at primes $\ell \nmid L p$. -/
theorem hasAlgModelAndIgusa_of_igusa_congruence {L s p : ℕ} [NeZero L] (hL : 5 ≤ L) (hp : p.Prime)
    (higusa : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓLp : ¬ ℓ ∣ L * p),
      let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
      let hcopL : Nat.Coprime ℓ L :=
        hℓ.coprime_iff_not_dvd.mpr fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
      let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
      let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcopL
      let _ := finiteDimensional_y1RatHeckeComap₂ hL hℓ hcopL
      let _ := finiteDimensional_y1RatHeckeComap₁ hL hℓ hcopL
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
          (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
            (galoisActionPicZeroTorsion (isFunctionField_y1RatFunctionField hL)
              (isIntegrallyClosedIn_y1RatFunctionField hL) (p ^ s)).ker ∧
        ∀ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), IsArithFrobAt ℤ σ Q → ∀ t,
          Multiplicative.toAdd (galoisActionPicZeroTorsion (isFunctionField_y1RatFunctionField hL)
              (isIntegrallyClosedIn_y1RatFunctionField hL) (p ^ s) σ)
              (Multiplicative.toAdd (galoisActionPicZeroTorsion
                (isFunctionField_y1RatFunctionField hL)
                (isIntegrallyClosedIn_y1RatFunctionField hL) (p ^ s) σ) t) -
            algSpanPicZeroTorsionEnd (isFunctionField_y1RatFunctionField hL)
              (isIntegrallyClosedIn_y1RatFunctionField hL)
              (isFunctionField_y1EllRatFunctionField hL hℓ hcopL)
              (isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcopL) (p ^ s)
              (y1RatHeckeComap₂ hL hℓ hcopL) (y1RatHeckeComap₁ hL hℓ hcopL)
              (Multiplicative.toAdd (galoisActionPicZeroTorsion
                (isFunctionField_y1RatFunctionField hL)
                (isIntegrallyClosedIn_y1RatFunctionField hL) (p ^ s) σ) t) +
            ℓ • algAutPicZeroTorsionEnd (isFunctionField_y1RatFunctionField hL)
              (isIntegrallyClosedIn_y1RatFunctionField hL) (p ^ s)
              (y1RatDiamondAut hL (ZMod.unitOfCoprime ℓ hcopL)) t = 0) :
    HasAlgModelAndIgusa L s p hL hp := by
  let _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
  refine ⟨Y1RatFunctionField L, inferInstance, inferInstance,
    isFunctionField_y1RatFunctionField hL, isIntegrallyClosedIn_y1RatFunctionField hL,
    ratCuspPlace L hL, degree_ratCuspPlace L hL, y1RatComplexEquiv hL, y1RatDiamondAut hL,
    fun u ↦ picZeroComplexEquivDualSymbols_y1RatDiamondAut hL (Nat.one_le_pow s p hp.pos) u,
    fun ℓ hℓ hℓLp ↦ ?_⟩
  have hℓL : ¬ ℓ ∣ L := fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
  have hcopL : Nat.Coprime ℓ L := hℓ.coprime_iff_not_dvd.mpr hℓL
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let _ : IsDomain (Y1EllRatCoordRing hL hℓ.two_le) := isDomain_y1EllRatCoordRing hL hℓ hcopL
  exact ⟨Y1EllRatFunctionField hL hℓ.two_le, inferInstance, inferInstance,
    isFunctionField_y1EllRatFunctionField hL hℓ hcopL,
    isIntegrallyClosedIn_y1EllRatFunctionField hL hℓ hcopL,
    y1RatHeckeComap₂ hL hℓ hcopL, y1RatHeckeComap₁ hL hℓ hcopL,
    finiteDimensional_y1RatHeckeComap₂ hL hℓ hcopL,
    finiteDimensional_y1RatHeckeComap₁ hL hℓ hcopL,
    picZeroComplexEquivDualSymbols_y1RatHeckeSpan hL hℓ hℓL (Nat.one_le_pow s p hp.pos),
    fun Q _ _ ↦ higusa ℓ hℓ hℓLp Q⟩

end Assembly

end PaperLib.GaloisRepresentation.ModularNewform.RationalModularModel
