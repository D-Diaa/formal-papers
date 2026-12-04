/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveAlgebraize
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Fiber

import PaperLib.AlgebraicGeometry.Morphisms.ProperSyntomic
import PaperLib.RingTheory.KrullDimension.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Syntomicity of the Algebraized Formal Curve Deformation

Given the algebraized projective deformation `𝒳 = Proj (formalHomogIdeal L)` over `R = k⟦t⟧` from
`PaperLib.AlgebraicGeometry.BrillNoetherModuli.FormalCurveAlgebraize`, this module proves that
`π : 𝒳 ⟶ Spec k⟦t⟧` is syntomic of relative dimension `1` whenever the special fiber `X` is
syntomic of relative dimension `1` over `k`, by applying the general proper-morphism syntomicity
propagation theorem over discrete valuation rings
(`PaperLib.AlgebraicGeometry.Morphisms.ProperSyntomic`) to the two-chart cover
`D₊(Z₀) ⊔ D₊(Z₁) = ⊤`.

## Main results

* `PaperLib.AlgebraicGeometry.BrillNoetherModuli.syntomicOfRelativeDimension_one_formalCurve`

## References

* A. Grothendieck, *Éléments de géométrie algébrique : IV. Étude locale des schémas et des
  morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  doi:10.1007/bf02684747.
* R. Hartshorne and A. Hirschowitz, *Smoothing algebraic space curves*, Lecture Notes in
  Mathematics 1124, Springer, 1985, pp. 98–131, doi:10.1007/bfb0074998.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren der mathematischen Wissenschaften
  334, Springer, 2006, doi:10.1007/978-3-540-30615-3.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry Opposite TensorProduct
open IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.RingTheory.KrullDimension PaperLib.AlgebraicGeometry.Morphisms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.BrillNoetherModuli

universe u

/-- **Syntomicity of the algebraized projective deformation**: if the special fiber `X` is syntomic
of relative dimension `1` over `k`, then `π : Proj (formalHomogIdeal L) ⟶ Spec k⟦t⟧` is syntomic
of relative dimension `1`. -/
public theorem syntomicOfRelativeDimension_one_formalCurve {k : Type u} [Field k]
    {r : ℕ} [NeZero r] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (hcov :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0) ⊔
        Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1) = ⊤)
    {ξ₀ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 0)).Cotangent →ₗ[_] _}
    {ξ₁ : (RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k
        ((projectiveSpaceUniversalFamily k r).pullback i).lineBundle
        ((projectiveSpaceUniversalFamily k r).pullback i).sections 1)).Cotangent →ₗ[_] _}
    (L : GluedFormalCurveLift _ _ ξ₀ ξ₁) :
    SyntomicOfRelativeDimension 1
      (Proj (formalHomogIdeal L).quotientGrading ↘ Spec (.of (PowerSeries k))) := by
  classical
  let R := PowerSeries k
  let K := FractionRing R
  let J := formalHomogIdeal L
  let 𝒳 : Scheme.{u} := Proj J.quotientGrading
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  obtain ⟨hprop, hflat, hlfp, _, _, hcov_X, _, ⟨e₀, he₀⟩, hcov_K⟩ :=
    formalCurveAlgebraization i hcov L
  let eκ : IsLocalRing.ResidueField R ≃+* k := PowerSeries.residueFieldOfPowerSeries
  let J_K := baseChangeHomogIdeal K J
  have hsyn₀ : SyntomicOfRelativeDimension 1 (specialFiber R π).hom := by
    let eSpec : Spec (.of k) ≅ Spec (.of (IsLocalRing.ResidueField R)) :=
      Scheme.Spec.mapIso eκ.toCommRingCatIso.op
    have hcomp : (specialFiber R π).hom = e₀.hom ≫ (X ↘ Spec (.of k)) ≫ eSpec.hom := by
      have h' := congrArg (· ≫ eSpec.hom) he₀
      rw [Category.assoc] at h'
      have hid : Spec.map (CommRingCat.ofHom eκ.symm.toRingHom) ≫ eSpec.hom =
          𝟙 (Spec (.of (IsLocalRing.ResidueField R))) := by
        change Spec.map (CommRingCat.ofHom eκ.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom eκ.toRingHom) = _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hcomp_id : eκ.symm.toRingHom.comp eκ.toRingHom =
            RingHom.id (IsLocalRing.ResidueField R) := by
          ext x; exact eκ.symm_apply_apply x
        change Spec.map (CommRingCat.ofHom (eκ.symm.toRingHom.comp eκ.toRingHom)) = _
        rw [hcomp_id, CommRingCat.ofHom_id, Spec.map_id]
      rw [Category.assoc ((specialFiber R π).hom)] at h'
      change e₀.hom ≫ (X ↘ Spec (.of k)) ≫ eSpec.hom =
        (specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom) ≫ eSpec.hom at h'
      rw [hid, Category.comp_id] at h'
      exact h'.symm
    rw [hcomp]
    have hsyn_r : SyntomicOfRelativeDimension 1 ((X ↘ Spec (.of k)) ≫ eSpec.hom) :=
      (MorphismProperty.cancel_right_of_respectsIso (P := @SyntomicOfRelativeDimension 1)
        (X ↘ Spec (.of k)) eSpec.hom).mpr inferInstance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension 1)
      e₀.hom ((X ↘ Spec (.of k)) ≫ eSpec.hom)).mpr hsyn_r
  let idx : Fin 2 → Fin (r + 1) := ![0, 1]
  have hfin_K := finite_poly_dehomogenize_of_twoChartCover J_K hcov_K
  refine syntomicOfRelativeDimension_of_isProper_of_specialFiber_of_isDiscreteValuationRing
    1 π hsyn₀
    (fun a : Fin 2 =>
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X (idx a))))
    (fun a : Fin 2 =>
      MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize (idx a)))
    (fun a : Fin 2 => projChartIsoSpec J (idx a))
    (fun a : Fin 2 => projChartIsoSpec_hom_over J (idx a))
    (fun x _ => ?_) (fun a : Fin 2 => ?_)
  · have hx_cov : x ∈
        Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 0)) ⊔
          Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X 1)) := by
      rw [hcov_X]; trivial
    rcases hx_cov with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · let eK : (⊥ : Ideal R).ResidueField ≃ₐ[R] K :=
      IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField K
    let e_fib_K :
        (⊥ : Ideal R).Fiber
          (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize (idx a))) ≃+*
          (K ⊗[R] (MvPolynomial (Fin r) R ⧸ J.toIdeal.map (TauCeti.dehomogenize (idx a)))) :=
      (Algebra.TensorProduct.congr eK AlgEquiv.refl).toRingEquiv
    let e_tot := e_fib_K.trans (projBaseChangeDehomogenizeEquiv K J (idx a)).toRingEquiv
    refine (@ringKrullDim_eq_of_ringEquiv _ _ inferInstance inferInstance e_tot).trans_le ?_
    fin_cases a
    · exact ringKrullDim_le_one_of_finite_polynomial hfin_K.1
    · exact ringKrullDim_le_one_of_finite_polynomial hfin_K.2

end PaperLib.AlgebraicGeometry.BrillNoetherModuli
