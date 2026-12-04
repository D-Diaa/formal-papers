/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialRegular
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.SpanDifferentialAction

import Mathlib.Analysis.Meromorphic.NormalForm
import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
import TauCeti.NumberTheory.ModularForms.Order.AtCusp

/-!
# Kodaira–Spencer Isomorphism $S_2(\Gamma_1(M)) \simeq_{\mathbb{C}} \Omega^1_{\mathrm{reg}}(X_1(M))$

For every integer level $M \ge 5$, this module upgrades the injective Kodaira–Spencer map
`ModularDifferential.cuspFormToRegularDiff` ($F \mapsto g_F \, dj$) to a $\mathbb{C}$-linear
isomorphism
`cuspFormToRegularDiffEquiv : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 ≃ₗ[ℂ] RegularDiff ℂ (ℳ(X1 M))`
under standard Lean axioms:

1. **Level-one valence bounds & ramification of $j$**: bounds the vanishing orders of $E_4$ and
   $E_6$ at every point of $\mathbb{H}$ by $1$, and establishes the exact interior ramification
   formula $e(P / j(P)) - 1 = 2 \,\mathrm{ord}_z(E_4) + \mathrm{ord}_z(E_6)$ on $X_1(M)$.
2. **Constructive inversion via meromorphic normal forms (`cuspFormToRegularDiffReg_surjective`)**:
   given a regular Weil differential $\omega = g \, dj$ on $\mathcal{M}(X_1(M)) / \mathbb{C}$,
   the function $F_{\mathrm{raw}}(z) = -g(z) E_4(z)^2 E_6(z) / \Delta(z)$ has nonnegative
   meromorphic order at every interior point of $\mathbb{H}$ and strictly positive order at every
   cusp; normalizing via `toMeromorphicNFAt` constructs a weight-two cusp form
   $F \in S_2(\Gamma_1(M))$ satisfying $\omega_F = \omega$.
3. **Kodaira–Spencer isomorphism (`cuspFormToRegularDiffEquiv`)**: packages injectivity and
   surjectivity into a $\mathbb{C}$-linear equivalence satisfying
   `regularDiffCoord ... (cuspFormToRegularDiffEquiv hM F) = cuspFormQuotientJ M F`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  **228**, Springer (2005), Ch. 2 and Ch. 3.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press (1971), Ch. 2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Ch. 1 and Ch. 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.ProjectiveSpecialLinearGroup
  Matrix.SpecialLinearGroup MulAction Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.ModularGroup TauCeti.UpperHalfPlane UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
open PaperLib.GaloisRepresentation.ModularNewform.SpanDifferentialAction
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Pointwise Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.KodairaSpencerEquiv

/-! ### 1. Kodaira–Spencer Isomorphism `S₂(Γ₁(M)) ≃ₗ[ℂ] RegularDiff ℂ ℳ(X1 M)` -/

section KodairaSpencerEquiv

private lemma ellipticOrder_le_three (q : orbitRel.Quotient SL(2, ℤ) ℍ) :
    ModularGroup.ellipticOrder q ≤ 3 := by
  induction q using Quotient.inductionOn' with
  | _ z =>
    by_cases hI : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I
    · rw [hI, ModularGroup.ellipticOrder_I]; omega
    · by_cases hρ : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.ρ
      · rw [hρ, ModularGroup.ellipticOrder_ρ]
      · rw [ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hI hρ]; omega

private lemma orderOfVanishingAt_E4_le_one (z : ℍ) :
    TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z ≤ 1 := by
  have hne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
  have hval := TauCeti.ModularForm.twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder
    ModularForm.E₄ hne (Quotient.mk'' z)
  rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk] at hval
  have he : ModularGroup.ellipticOrder (Quotient.mk'' z) ≤ 3 := ellipticOrder_le_three _
  omega

private lemma orderOfVanishingAt_E6_le_one (z : ℍ) :
    TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z ≤ 1 := by
  have hne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
  by_cases hρ : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.ρ
  · have h1 : TauCeti.ModularForm.orderOfVanishingOnOrbit ModularForm.E₆ (Quotient.mk'' z) =
        TauCeti.ModularForm.orderOfVanishingOnOrbit ModularForm.E₆
          (Quotient.mk'' UpperHalfPlane.ρ) := congrArg _ hρ
    rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk,
      TauCeti.ModularForm.orderOfVanishingOnOrbit_mk] at h1
    have hρ0 : TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) UpperHalfPlane.ρ = 0 := by
      rw [TauCeti.orderOfVanishingAt_def]
      have han := UpperHalfPlane.analyticAt_comp_ofComplex
        (ModularFormClass.holo ModularForm.E₆) UpperHalfPlane.ρ.im_pos
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by
        simpa [Function.comp_apply, ofComplex_apply] using TauCeti.ModularForm.E₆_ρ_ne_zero)]
      rfl
    omega
  · have hval := TauCeti.ModularForm.twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder
      ModularForm.E₆ hne (Quotient.mk'' z)
    rw [TauCeti.ModularForm.orderOfVanishingOnOrbit_mk] at hval
    have he : ModularGroup.ellipticOrder (Quotient.mk'' z) ≤ 2 := by
      by_cases hI : (Quotient.mk'' z : orbitRel.Quotient SL(2, ℤ) ℍ) =
          Quotient.mk'' UpperHalfPlane.I
      · rw [hI, ModularGroup.ellipticOrder_I]
      · rw [ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hI hρ]; omega
    omega

private lemma placeEquivX1_restrict_eq' {M : ℕ} (hM : 5 ≤ M) [NeZero M] (x : X1 M) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
    (placeEquivX1 hM x).restrict ℂ (RatFunc ℂ) =
      PaperLib.ModularCurve.spherePlace (jGamma1 M x) := by
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  apply TauCeti.Place.integers_injective; ext r
  rw [TauCeti.Place.mem_integers_restrict_iff, placeEquivX1_apply, integers_placeOfPointX1,
    PaperLib.ModularCurve.mem_integers_spherePlace_iff, algebraMap_ratFuncX1]
  change (ratFuncHomX1 M r) x ≠ (∞ : OnePoint ℂ) ↔ _
  rw [ratFuncHomX1_apply]

private lemma ord_spherePlace_X_sub_C' (c : ℂ) :
    (PaperLib.ModularCurve.spherePlace (c : OnePoint ℂ)).ord (RatFunc.X - RatFunc.C c) = 1 := by
  have hcoord : RiemannSurface.MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C c) =
      RiemannSurface.MeromorphicFunction.coordinate -
        algebraMap ℂ (RiemannSurface.MeromorphicFunction (OnePoint ℂ)) c := by
    rw [map_sub, RiemannSurface.MeromorphicFunction.ratFuncEquiv_X, ← RatFunc.algebraMap_eq_C,
      AlgEquiv.commutes]
  have heval (w : ℂ) : RiemannSurface.MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C c)
      (w : OnePoint ℂ) = ((w - c : ℂ) : OnePoint ℂ) := by
    rw [hcoord, RiemannSurface.MeromorphicFunction.sub_apply (by simp)
      (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]; exact OnePoint.coe_ne_infty _),
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (RiemannSurface.MeromorphicFunction.coordinate_apply (w : OnePoint ℂ)),
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap])]
  have hne : (RatFunc.X - RatFunc.C c : RatFunc ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun r : RatFunc ℂ ↦
      RiemannSurface.MeromorphicFunction.ratFuncEquiv r ((c + 1 : ℂ) : OnePoint ℂ)) h0
    rw [heval (c + 1), map_zero, RiemannSurface.MeromorphicFunction.coe_zero] at this
    have hc : (c + 1 : ℂ) - c = 0 := OnePoint.coe_injective this
    norm_num at hc
  have hpos : 0 < (PaperLib.ModularCurve.spherePlace (c : OnePoint ℂ)).ord
      (RatFunc.X - RatFunc.C c) := by
    have hord := PaperLib.ModularCurve.ord_spherePlace_eq_order (c : OnePoint ℂ) hne
    have hpos' : (0 : WithTop ℤ) < RiemannSurface.MeromorphicFunction.order (c : OnePoint ℂ)
        (RiemannSurface.MeromorphicFunction.ratFuncEquiv (RatFunc.X - RatFunc.C c)) :=
      RiemannSurface.MeromorphicFunction.order_pos_iff.mpr (by rw [heval c, sub_self])
    rw [← hord] at hpos'; exact WithTop.coe_pos.mp hpos'
  rw [TauCeti.Place.ord_X_sub_C_pos_iff.mp hpos]
  exact TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self c

private lemma ord_spherePlace_infty_X' :
    (PaperLib.ModularCurve.spherePlace (∞ : OnePoint ℂ)).ord (RatFunc.X : RatFunc ℂ) = -1 := by
  have hnotmem : (RatFunc.X : RatFunc ℂ) ∉
      (PaperLib.ModularCurve.spherePlace (∞ : OnePoint ℂ)).integers := by
    rw [PaperLib.ModularCurve.mem_integers_spherePlace_iff,
      RiemannSurface.MeromorphicFunction.ratFuncEquiv_X,
      RiemannSurface.MeromorphicFunction.coordinate_apply]
    simp
  have hpeq : PaperLib.ModularCurve.spherePlace (∞ : OnePoint ℂ) = TauCeti.Place.infty ℂ := by
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible
      (PaperLib.ModularCurve.spherePlace (∞ : OnePoint ℂ)) with h | ⟨p, hp, h⟩
    · exact h
    · exfalso; apply hnotmem; rw [h, TauCeti.Place.mem_integers_iff_ord_nonneg]
      rw [← RatFunc.algebraMap_X, TauCeti.Place.ord_adicOfIrreducible_algebraMap hp]
      exact Nat.cast_nonneg _
  rw [hpeq, TauCeti.Place.ord_infty, RatFunc.intDegree_X]

private lemma weilDifferentialOrder_dj_formula' {M : ℕ} (hM : 5 ≤ M) [NeZero M]
    (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
    weilDifferentialOrder (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
      (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).2
      (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField_X1 hM)
        (transcendental_jFuncX1 M)) P =
      (-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
          (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff P +
        ((TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) - 1) := by
  have hord :
      let _ := ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
      weilDifferentialOrder (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).2
        (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField_X1 hM)
          (transcendental_jFuncX1 M)) P =
        (-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
            (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff P +
          ((TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) - 1) := by
    let _ := ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
    let _ := isFunctionField_iff_functionField.mp (isFunctionField_X1 hM)
    let _ := isSeparable_ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
    have _ : CharZero (P.restrict ℂ (RatFunc ℂ)).ResidueField :=
      charZero_of_injective_algebraMap
        (algebraMap ℂ (P.restrict ℂ (RatFunc ℂ)).ResidueField).injective
    have hd : (Divisor.different ℂ (RiemannSurface.MeromorphicFunction (X1 M))
        (IsFunctionField.ratFunc ℂ)).coeff P + 1 =
        (TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) :=
      (Divisor.coeff_different_add_one_eq_ramificationIdx_iff (IsFunctionField.ratFunc ℂ) P).mpr
        (TauCeti.Place.isTame_of_residueField_charZero ℂ (RatFunc ℂ) P)
    rw [← coeff_weilDifferentialDivisor, weilDifferentialDivisor_weilDifferentialOfSeparating,
      AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    omega
  have hram :
      (let _ := ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M)
       TauCeti.Place.ramificationIdx (RatFunc ℂ) P) =
      (let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
       TauCeti.Place.ramificationIdx (RatFunc ℂ) P) := by
    simp only [TauCeti.Place.ramificationIdx_def]
    have halg : (@Algebra.algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) _ _
        (ratFuncAlgebraOfTranscendental (transcendental_jFuncX1 M))) =
        (@Algebra.algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) _ _
        (ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M)) :=
      congrArg (fun A : Algebra (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) ↦
        @Algebra.algebraMap _ _ _ _ A) (ratFuncAlgebraOfTranscendental_jFuncX1_eq M)
    rw [halg]
  exact hord.trans (by rw [hram])

private lemma ramificationIdx_jFuncX1_interior {M : ℕ} (hM : 5 ≤ M) [NeZero M] (z : ℍ) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
    (TauCeti.Place.ramificationIdx (RatFunc ℂ)
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) : ℤ) - 1 =
      2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z +
        TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z := by
  dsimp only
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hstab1 : Nat.card (stabilizer ((Gamma1 M).map sl2zToPSL2R) z) = 1 := by
    rw [TauCeti.stabilizer_Gamma1_map_eq_bot (by omega : 4 ≤ M) z]; simp
  have hΔ_an : AnalyticAt ℂ (ModularForm.discriminant ∘ ofComplex) (z : ℂ) := by
    rw [← CuspForm.coe_discriminant]
    exact UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo CuspForm.discriminant) z.im_pos
  have hΔ0 : meromorphicOrderAt (ModularForm.discriminant ∘ ofComplex) (z : ℂ) = 0 := by
    rw [hΔ_an.meromorphicOrderAt_eq, hΔ_an.analyticOrderAt_eq_zero.mpr (by
      simpa [Function.comp_apply, ofComplex_apply] using ModularForm.discriminant_ne_zero z)]
    rfl
  have hord_eval : ∀ (f : ℍ → ℂ) (_hf : MDiff f) (_hf0 : f ≠ 0),
      ((TauCeti.orderOfVanishingAt f z : ℤ) : WithTop ℤ) =
        meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) := fun f hf hf0 ↦ by
    have hnt : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦ by
      have hacc : AccPt (z : ℂ) (Filter.principal {w : ℂ | 0 < w.im ∧ (f ∘ ofComplex) w = 0}) :=
        accPt_iff_frequently_nhdsNE.mpr <|
          ((meromorphicOrderAt_eq_top_iff.mp ht).frequently.and_eventually
            (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).mono
            fun _ hw ↦ ⟨hw.2, hw.1⟩
      exact TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex hf hf0 z.im_pos hacc
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hnt
    rw [TauCeti.orderOfVanishingAt_def, ← ha, WithTop.untop₀_coe]
  have hord_eq0 : ∀ (f : ℍ → ℂ) (_hf : MDiff f), f z ≠ 0 →
      TauCeti.orderOfVanishingAt f z = 0 := fun f hf hfz ↦ by
    rw [TauCeti.orderOfVanishingAt_def]
    have han := UpperHalfPlane.analyticAt_comp_ofComplex hf z.im_pos
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by
      simpa [Function.comp_apply, ofComplex_apply] using hfz)]
    rfl
  have hord_pos : ∀ (f : ℍ → ℂ) (_hf : MDiff f) (_hf0 : f ≠ 0), f z = 0 →
      1 ≤ TauCeti.orderOfVanishingAt f z := fun f hf hf0 hfz ↦ by
    have hnn : 0 ≤ TauCeti.orderOfVanishingAt f z :=
      TauCeti.orderOfVanishingAt_nonneg hf z
    have hne : TauCeti.orderOfVanishingAt f z ≠ 0 := by
      have han := UpperHalfPlane.analyticAt_comp_ofComplex hf z.im_pos
      have hnt : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤ := by
        rw [← hord_eval f hf hf0]; exact WithTop.coe_ne_top
      have hnt' : analyticOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦
        hnt (by rw [han.meromorphicOrderAt_eq, ht]; rfl)
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt'
      have hn0 : n ≠ 0 := fun h0 ↦
        (han.analyticOrderAt_eq_zero.mp (hn.symm.trans (by simp [h0])))
          (by simpa [Function.comp_apply, ofComplex_apply] using hfz)
      rw [TauCeti.orderOfVanishingAt_def, han.meromorphicOrderAt_eq, ← hn]; simpa using hn0
    omega
  have hram_sub : ∀ (c : ℂ), jGamma1 M (.ofQuotient (Quotient.mk _ z)) = (c : OnePoint ℂ) →
      (TauCeti.Place.ramificationIdx (RatFunc ℂ)
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) : ℤ) =
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
          (jFuncX1 M - algebraMap ℂ _ c) := fun c hc ↦ by
    have hr := TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ)
      (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) (RatFunc.X - RatFunc.C c)
    rw [placeEquivX1_restrict_eq' hM, hc, ord_spherePlace_X_sub_C' c, mul_one, map_sub,
      ← jFuncX1_eq_algebraMap_X M] at hr
    have hC : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M)) (RatFunc.C c) =
        algebraMap ℂ _ c := by
      rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rw [hC] at hr; exact hr.symm
  have hord_j_sub : ∀ (c : ℂ),
      ((placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
          (jFuncX1 M - algebraMap ℂ _ c) : WithTop ℤ) =
        meromorphicOrderAt ((fun w : ℍ ↦ TauCeti.ModularForm.j w - c) ∘ ofComplex) (z : ℂ) :=
    fun c ↦ by
      have hjc_ne : jFuncX1 M - algebraMap ℂ _ c ≠ 0 := fun h0 ↦
        (transcendental_jFuncX1 M) ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap c)
      have hev : ∀ z₀ : ℍ, ∀ᶠ w : ℍ in 𝓝[≠] z₀,
          (jFuncX1 M - algebraMap ℂ _ c) (.ofQuotient (Quotient.mk _ w)) =
            ((TauCeti.ModularForm.j w - c : ℂ) : OnePoint ℂ) := fun _ ↦
        Filter.Eventually.of_forall fun w ↦ by
          have h1 : jFuncX1 M (.ofQuotient (Quotient.mk _ w)) =
              ((TauCeti.ModularForm.j w : ℂ) : OnePoint ℂ) := by
            rw [jFuncX1_apply, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk]
          rw [RiemannSurface.MeromorphicFunction.sub_apply
              (by rw [h1]; exact OnePoint.coe_ne_infty _)
              (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]
                  exact OnePoint.coe_ne_infty _),
            RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe h1,
            RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
              (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap])]
      have ho := order_eq_ord_placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)) hjc_ne
      rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div hev hjc_ne z,
        hstab1, Nat.cast_one, Int.ediv_one] at ho
      have hnt : meromorphicOrderAt ((fun w : ℍ ↦ TauCeti.ModularForm.j w - c) ∘ ofComplex)
          (z : ℂ) ≠ ⊤ := fun ht ↦ by
        have hmd : MDiff (fun w : ℍ ↦ TauCeti.ModularForm.j w - c) :=
          TauCeti.ModularForm.j_mdifferentiable.sub mdifferentiable_const
        have hnz : (fun w : ℍ ↦ TauCeti.ModularForm.j w - c) ≠ 0 := fun h0 ↦ by
          apply hjc_ne
          refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun w ↦ ?_
          have hw := congrFun h0 w
          have h1 : jFuncX1 M (.ofQuotient (Quotient.mk _ w)) =
              ((TauCeti.ModularForm.j w : ℂ) : OnePoint ℂ) := by
            rw [jFuncX1_apply, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk]
          rw [← Quotient.mk''_eq_mk] at h1
          rw [RiemannSurface.MeromorphicFunction.sub_apply
              (by rw [h1]; exact OnePoint.coe_ne_infty _)
              (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]
                  exact OnePoint.coe_ne_infty _),
            RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe h1,
            RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
              (by rw [RiemannSurface.MeromorphicFunction.coe_algebraMap]), hw,
            RiemannSurface.MeromorphicFunction.coe_zero]
          simp
        have hacc : AccPt (z : ℂ)
            (Filter.principal {w : ℂ | 0 < w.im ∧
              ((fun u : ℍ ↦ TauCeti.ModularForm.j u - c) ∘ ofComplex) w = 0}) :=
          accPt_iff_frequently_nhdsNE.mpr <|
            ((meromorphicOrderAt_eq_top_iff.mp ht).frequently.and_eventually
              (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).mono
              fun _ hw ↦ ⟨hw.2, hw.1⟩
        exact TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex hmd hnz z.im_pos hacc
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hnt
      rw [TauCeti.orderOfVanishingAt_def, ← ha, WithTop.untop₀_coe] at ho
      exact ho.symm.trans ha
  have hE4ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
  have hE6ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
  by_cases hE4z : ModularForm.E₄ z = 0
  · have hE6z : ModularForm.E₆ z ≠ 0 := fun h6 ↦ by
      have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
      simp [hE4z, h6, ModularForm.discriminant_ne_zero z] at hΔ
    have h4_le := orderOfVanishingAt_E4_le_one z
    have h4_ge := hord_pos (⇑ModularForm.E₄) (ModularFormClass.holo ModularForm.E₄) hE4ne hE4z
    have h4_eq : TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z = 1 := by omega
    have h6_eq := hord_eq0 (⇑ModularForm.E₆) (ModularFormClass.holo ModularForm.E₆) hE6z
    have hj0 : jGamma1 M (.ofQuotient (Quotient.mk _ z)) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk,
        (TauCeti.ModularForm.j_eq_zero_iff z).mpr hE4z]
    have hram := hram_sub 0 hj0
    have hord0 := hord_j_sub 0
    have hfn : ((fun w : ℍ ↦ TauCeti.ModularForm.j w - 0) ∘ ofComplex) =
        (⇑ModularForm.E₄ ∘ ofComplex) ^ 3 * (ModularForm.discriminant ∘ ofComplex)⁻¹ := by
      funext w; simp [TauCeti.ModularForm.j_apply, div_eq_mul_inv]
    have hE4_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₄) z.im_pos).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul (hE4_m.pow 3) hΔ_an.meromorphicAt.inv,
      meromorphicOrderAt_pow hE4_m, meromorphicOrderAt_inv, hΔ0, neg_zero, add_zero,
      ← hord_eval (⇑ModularForm.E₄) (ModularFormClass.holo ModularForm.E₄) hE4ne, h4_eq] at hord0
    have heq : (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
        (jFuncX1 M - algebraMap ℂ _ (0 : ℂ)) = 3 := WithTop.coe_inj.mp (by simpa using hord0)
    rw [hram, heq, h4_eq, h6_eq]; ring
  · by_cases hE6z : ModularForm.E₆ z = 0
    · have h4_eq := hord_eq0 (⇑ModularForm.E₄) (ModularFormClass.holo ModularForm.E₄) hE4z
      have h6_le := orderOfVanishingAt_E6_le_one z
      have h6_ge := hord_pos (⇑ModularForm.E₆) (ModularFormClass.holo ModularForm.E₆) hE6ne hE6z
      have h6_eq : TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z = 1 := by omega
      have hj1728 : jGamma1 M (.ofQuotient (Quotient.mk _ z)) = ((1728 : ℂ) : OnePoint ℂ) := by
        rw [← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk,
          (TauCeti.ModularForm.j_eq_1728_iff z).mpr hE6z]
      have hram := hram_sub 1728 hj1728
      have hord1728 := hord_j_sub 1728
      have hfn : ((fun w : ℍ ↦ TauCeti.ModularForm.j w - 1728) ∘ ofComplex) =
          (⇑ModularForm.E₆ ∘ ofComplex) ^ 2 * (ModularForm.discriminant ∘ ofComplex)⁻¹ := by
        funext w; simp [TauCeti.ModularForm.j_sub_1728, div_eq_mul_inv]
      have hE6_m := (UpperHalfPlane.analyticAt_comp_ofComplex
        (ModularFormClass.holo ModularForm.E₆) z.im_pos).meromorphicAt
      rw [hfn, meromorphicOrderAt_mul (hE6_m.pow 2) hΔ_an.meromorphicAt.inv,
        meromorphicOrderAt_pow hE6_m, meromorphicOrderAt_inv, hΔ0, neg_zero, add_zero,
        ← hord_eval (⇑ModularForm.E₆) (ModularFormClass.holo ModularForm.E₆) hE6ne,
        h6_eq] at hord1728
      have heq : (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
          (jFuncX1 M - algebraMap ℂ _ (1728 : ℂ)) = 2 :=
        WithTop.coe_inj.mp (by simpa using hord1728)
      rw [hram, heq, h4_eq, h6_eq]; ring
    · have h4_eq := hord_eq0 (⇑ModularForm.E₄) (ModularFormClass.holo ModularForm.E₄) hE4z
      have h6_eq := hord_eq0 (⇑ModularForm.E₆) (ModularFormClass.holo ModularForm.E₆) hE6z
      have hjz : jGamma1 M (.ofQuotient (Quotient.mk _ z)) =
          ((TauCeti.ModularForm.j z : ℂ) : OnePoint ℂ) := by
        rw [← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk]
      have hram := hram_sub (TauCeti.ModularForm.j z) hjz
      have hordz := hord_j_sub (TauCeti.ModularForm.j z)
      have han_j : AnalyticAt ℂ ((fun w : ℍ ↦ TauCeti.ModularForm.j w -
          TauCeti.ModularForm.j z) ∘ ofComplex) (z : ℂ) :=
        (UpperHalfPlane.analyticAt_comp_ofComplex
          TauCeti.ModularForm.j_mdifferentiable z.im_pos).sub analyticAt_const
      have hval0 : ((fun w : ℍ ↦ TauCeti.ModularForm.j w -
          TauCeti.ModularForm.j z) ∘ ofComplex) (z : ℂ) = 0 := by
        simp [Function.comp_apply, ofComplex_apply]
      have hderiv_ne : deriv ((fun w : ℍ ↦ TauCeti.ModularForm.j w -
          TauCeti.ModularForm.j z) ∘ ofComplex) (z : ℂ) ≠ 0 := by
        have hdsub : HasDerivAt ((fun w : ℍ ↦ TauCeti.ModularForm.j w -
            TauCeti.ModularForm.j z) ∘ ofComplex)
            (deriv (TauCeti.ModularForm.j ∘ ofComplex) (z : ℂ)) (z : ℂ) :=
          ((UpperHalfPlane.analyticAt_comp_ofComplex
            TauCeti.ModularForm.j_mdifferentiable z.im_pos).differentiableAt.hasDerivAt).sub_const
            (TauCeti.ModularForm.j z)
        rw [hdsub.deriv]
        have hne_pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdj : deriv (TauCeti.ModularForm.j ∘ ofComplex) (z : ℂ) =
            2 * Real.pi * Complex.I *
              Derivative.normalizedDerivOfComplex TauCeti.ModularForm.j z := by
          rw [Derivative.normalizedDerivOfComplex, mul_inv_cancel_left₀ hne_pi]
        rw [hdj, normalizedDerivOfComplex_j]
        exact mul_ne_zero hne_pi
          (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hE4z) hE6z))
            (ModularForm.discriminant_ne_zero z))
      have han1 : analyticOrderAt ((fun w : ℍ ↦ TauCeti.ModularForm.j w -
          TauCeti.ModularForm.j z) ∘ ofComplex) (z : ℂ) = 1 :=
        han_j.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hval0 hderiv_ne
      rw [han_j.meromorphicOrderAt_eq, han1] at hordz
      have heq : (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
          (jFuncX1 M - algebraMap ℂ _ (TauCeti.ModularForm.j z)) = 1 :=
        WithTop.coe_inj.mp (by simpa using hordz)
      rw [hram, heq, h4_eq, h6_eq]; ring

/-- The Kodaira–Spencer linear map `cuspFormToRegularDiff` valued directly in
`RegularDiff ℂ (RiemannSurface.MeromorphicFunction (X1 M))`. -/
def cuspFormToRegularDiffReg {M : ℕ} (hM : 5 ≤ M) :
    CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ]
      RegularDiff ℂ (RiemannSurface.MeromorphicFunction (X1 M)) :=
  ((weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))).subtype.comp
    (cuspFormToRegularDiff hM)).codRestrict
    (weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))))
    (isRegular_cuspFormToRegularDiff hM)

private lemma levelOne_smul_apply {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F 𝒮ℒ k] (f : F) (a : SL(2, ℤ)) (z : ℍ) :
    f (a • z) = denom (Matrix.SpecialLinearGroup.mapGL ℝ a) z ^ k * f z := by
  let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
  have h := congrFun (SlashInvariantFormClass.slash_action_eq f gₐ ⟨a, rfl⟩) z
  have hdet : 0 < (gₐ.det : ℝ) := by simp [gₐ]
  have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
  rw [ModularForm.slash_apply_of_det_pos k hdet] at h
  simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one] at h
  have hsm : gₐ • z = a • z := rfl
  rw [hsm] at h
  have hne : denom gₐ z ≠ 0 := denom_ne_zero gₐ z
  have h1 : f (a • z) * (denom gₐ z ^ k)⁻¹ = f z := by
    simpa [gₐ, _root_.zpow_neg] using h
  exact ((mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero k hne)).mp h1).trans (mul_comm _ _)

@[simp]
theorem coe_cuspFormToRegularDiffReg {M : ℕ} (hM : 5 ≤ M)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (cuspFormToRegularDiffReg hM F).1 = (cuspFormToRegularDiff hM F).1 := by
  rfl

private lemma analyticAt_finitePart_comp_ofComplex_of_ne_infty {M : ℕ}
    (g : RiemannSurface.MeromorphicFunction (X1 M)) (z : ℍ)
    (hgfin : g (.ofQuotient (Quotient.mk _ z)) ≠ ∞) :
    AnalyticAt ℂ ((fun w : ℍ ↦ g.finitePart (.ofQuotient (Quotient.mk _ w))) ∘ ofComplex)
      (z : ℂ) := by
  let ψ : ℍ → X1 M := fun w ↦ .ofQuotient (Quotient.mk _ w)
  have hψ_md : ∀ w : ℍ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ w := fun w ↦
    (Subgroup.CompactifiedQuotient.mdifferentiable_ofQuotient _).comp w
      (Subgroup.mdifferentiable_quotientMk ((Gamma1 M).map sl2zToPSL2R) w)
  have hcont_gψ : Continuous (fun u : ℍ ↦ g (ψ u)) :=
    g.continuous.comp (Subgroup.CompactifiedQuotient.continuous_ofQuotient.comp
      continuous_quotient_mk')
  let U : Set ℂ := UpperHalfPlane.coe '' {u : ℍ | g (ψ u) ≠ ∞}
  have hU_open : IsOpen U :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (isOpen_ne.preimage hcont_gψ)
  have hzU : (z : ℂ) ∈ U := ⟨z, hgfin, rfl⟩
  refine DifferentiableOn.analyticAt (s := U) (fun w hw ↦ ?_) (hU_open.mem_nhds hzU)
  obtain ⟨u, hu_ne, rfl⟩ := hw
  have hmd_g : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : ℍ ↦ g.finitePart (ψ v)) u :=
    (g.mdifferentiableAt_finitePart hu_ne).comp u (hψ_md u)
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp hmd_g).differentiableWithinAt

theorem cuspFormToRegularDiffReg_injective {M : ℕ} (hM : 5 ≤ M) :
    Function.Injective (cuspFormToRegularDiffReg hM) := fun F₁ F₂ h ↦ by
  have h1 : (cuspFormToRegularDiff hM F₁).1 = (cuspFormToRegularDiff hM F₂).1 := by
    simpa [coe_cuspFormToRegularDiffReg] using congrArg Subtype.val h
  exact cuspFormToRegularDiff_injective hM (Subtype.ext h1)

@[simp]
theorem regularDiffCoord_cuspFormToRegularDiffReg {M : ℕ} (hM : 5 ≤ M) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (transcendental_jFuncX1 M) (cuspFormToRegularDiffReg hM F) =
      cuspFormQuotientJ M F :=
  regularDiffCoord_eq_of_eq_mul_dx (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
    (transcendental_jFuncX1 M) _ _ (by
      change (cuspFormToRegularDiff hM F).1 = _
      rw [cuspFormToRegularDiff_apply hM F, coe_weilDifferentialSpaceMul_apply])

private lemma regularDiff_cusp_isZeroAt {M : ℕ} (hM : 5 ≤ M) [NeZero M]
    (g : RiemannSurface.MeromorphicFunction (X1 M)) (hg0 : g ≠ 0)
    (hω_ord :
      let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
      let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
      ∀ P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 M)),
        0 ≤ P.ord g + ((-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
            (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff P +
          ((TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) - 1)))
    {c : OnePoint ℝ}
    (hc : IsCusp c ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :
    let g_uhp : ℍ → ℂ := fun z ↦ g.finitePart (.ofQuotient (Quotient.mk _ z))
    let F_raw : ℂ → ℂ := fun w ↦
      -(g_uhp (ofComplex w) * (ModularForm.E₄ (ofComplex w) ^ 2 * ModularForm.E₆ (ofComplex w))) /
        ModularForm.discriminant (ofComplex w)
    let F_fun : ℍ → ℂ := fun z ↦ toMeromorphicNFAt F_raw (z : ℂ) (z : ℂ)
    c.IsZeroAt F_fun 2 := by
  dsimp only
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  let g_uhp : ℍ → ℂ := fun z ↦ g.finitePart (.ofQuotient (Quotient.mk _ z))
  let F_raw : ℂ → ℂ := fun w ↦
    -(g_uhp (ofComplex w) * (ModularForm.E₄ (ofComplex w) ^ 2 * ModularForm.E₆ (ofComplex w))) /
      ModularForm.discriminant (ofComplex w)
  let F_fun : ℍ → ℂ := fun z ↦ toMeromorphicNFAt F_raw (z : ℂ) (z : ℂ)
  have hc_psl : ((Gamma1 M).map sl2zToPSL2R).IsCuspPoint c := by
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (Subgroup.map_le_range _ _)
    obtain ⟨a, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    rw [(Gamma1 M).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty]
    exact mem_orbit_iff.mpr ⟨⟨psl2zToPSL2R (a : PSL(2, ℤ)), a, rfl⟩, by
      change psl2zToPSL2R (a : PSL(2, ℤ)) • (∞ : OnePoint ℝ) = _
      rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply, OnePoint.pslMk_smul]
      rfl⟩
  obtain ⟨p, hp⟩ := mem_orbit_iff.mp
    (((Gamma1 M).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty c).mp hc_psl)
  obtain ⟨q, hq⟩ := p.2
  induction q using QuotientGroup.induction_on with
  | H a =>
    have hsc : sl2zToPSL2R a⁻¹ • c = ∞ := by
      rw [map_inv, inv_smul_eq_iff, ← psl2zToPSL2R_mk, hq]; exact hp.symm
    have ha_inf : Matrix.SpecialLinearGroup.mapGL ℝ a • (∞ : OnePoint ℝ) = c := by
      have h1 : sl2zToPSL2R a • (∞ : OnePoint ℝ) = c := by
        rw [← hsc, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      rw [← h1, sl2zToPSL2R_apply, OnePoint.pslMk_smul]; rfl
    rw [OnePoint.isZeroAt_iff ha_inf]
    obtain ⟨D, _hDc, hDσ⟩ := hc_psl.exists_cuspDatum hsc
    obtain ⟨m, hm_pos, hm_eq⟩ : ∃ m : ℕ, 0 < m ∧ D.width = m := by
      have hmem_psl : upperRightHom D.width ∈ psl2zToPSL2R.range := by
        rw [← D.scaling_mul_generator_mul_inv, hDσ]
        exact mul_mem (mul_mem ⟨(a⁻¹ : PSL(2, ℤ)), psl2zToPSL2R_mk _⟩
          ((Gamma1 M).map_sl2zToPSL2R_le_range_psl2zToPSL2R D.generator.2))
          (inv_mem ⟨(a⁻¹ : PSL(2, ℤ)), psl2zToPSL2R_mk _⟩)
      have hstab_inf : (⟨upperRightHom D.width, hmem_psl⟩ : psl2zToPSL2R.range) ∈
          stabilizer psl2zToPSL2R.range (∞ : OnePoint ℝ) := by
        rw [mem_stabilizer_iff, Subgroup.smul_def]; exact upperRightHom_smul_infty D.width
      have hgen := TauCeti.ModularGroup.cuspDatumInfty.zpowers_generator
      rw [TauCeti.ModularGroup.cuspDatumInfty_cusp] at hgen
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ hstab_inf)
      have hn_eq : upperRightHom (n : ℝ) = upperRightHom D.width := by
        have h1 := congrArg Subtype.val hn; rw [Subgroup.coe_zpow] at h1
        have hgen1 : (TauCeti.ModularGroup.cuspDatumInfty.generator : PSL(2, ℝ)) =
            upperRightHom 1 := by
          simpa using TauCeti.ModularGroup.cuspDatumInfty.scaling_mul_generator_mul_inv
        rw [hgen1, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one] at h1
        exact h1
      have hwidth_eq : (n : ℝ) = D.width := by
        have hact := congrArg (fun g : PSL(2, ℝ) ↦ ((g • UpperHalfPlane.I : ℍ) : ℂ).re) hn_eq
        simpa [upperRightHom_smul, coe_vadd, UpperHalfPlane.coe_I] using hact
      have hn_pos : 0 < n := by exact_mod_cast (hwidth_eq ▸ D.width_pos : (0 : ℝ) < (n : ℝ))
      exact ⟨n.toNat, by omega,
        by rw [← hwidth_eq]; exact_mod_cast (Int.toNat_of_nonneg hn_pos.le).symm⟩
    let m' : ℕ+ := ⟨m, hm_pos⟩
    have hm'_eq : D.width = (m' : ℕ) * (1 : ℝ) := by simpa [m'] using hm_eq
    have hj_ord : (placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord (jFuncX1 M) = -(m : ℤ) := by
      have h1 := order_eq_ord_placeEquivX1 hM (.ofCusp D.cuspOrbit)
        (transcendental_jFuncX1 M).ne_zero
      rw [← Subgroup.CompactifiedQuotient.orderTop_laurentQExpansion D (jFuncX1 M)] at h1
      have hL_j : Subgroup.CompactifiedQuotient.laurentQExpansion D (jFuncX1 M) =
          TauCeti.UpperHalfPlane.laurentQExpansion D.width TauCeti.ModularForm.j := by
        rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply]; congr 1; funext z
        have hsmul : D.scaling⁻¹ • z = a • z := by
          rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (by
          rw [jFuncX1_apply, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk, hsmul,
            TauCeti.ModularForm.j_smul_SL2Z])
      have hj_per : Function.Periodic (TauCeti.ModularForm.j ∘ ofComplex) 1 :=
        UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
          have hjT := TauCeti.ModularForm.j_smul_SL2Z _root_.ModularGroup.T z
          rw [modular_T_smul] at hjT; exact hjT
      rw [hL_j, hm'_eq,
        TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hj_per
          TauCeti.ModularForm.meromorphicAt_cuspFunction_j m',
        LaurentSeries.orderTop_expand, TauCeti.ModularForm.orderTop_laurentQExpansion_j] at h1
      change (m' : ℕ) • ((-1 : ℤ) : WithTop ℤ) = _ at h1
      rw [← WithTop.coe_nsmul] at h1
      simpa [m'] using WithTop.coe_inj.mp h1.symm
    have he_eq : (TauCeti.Place.ramificationIdx (RatFunc ℂ)
        (placeEquivX1 hM (.ofCusp D.cuspOrbit)) : ℤ) = m := by
      have hr := TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ)
        (placeEquivX1 hM (.ofCusp D.cuspOrbit)) (RatFunc.X : RatFunc ℂ)
      rw [placeEquivX1_restrict_eq' hM, jGamma1_ofCusp, ord_spherePlace_infty_X',
        ← jFuncX1_eq_algebraMap_X M, hj_ord] at hr
      omega
    have hpole_eq : (Divisor.poles (isFunctionField_X1 hM)
        (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff
          (placeEquivX1 hM (.ofCusp D.cuspOrbit)) = m := by
      rw [Divisor.coeff_poles]
      change max (-(placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord (jFuncX1 M)) 0 = m
      rw [hj_ord, neg_neg]; omega
    have hord_g_ge : (m : ℤ) + 1 ≤ (placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord g := by
      have hreg := hω_ord (placeEquivX1 hM (.ofCusp D.cuspOrbit))
      rw [hpole_eq, he_eq] at hreg; omega
    have hg_cusp_mero : MeromorphicAt (Subgroup.CuspDatum.cuspExtension D g_uhp) 0 :=
      (Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D (fun _ ↦ rfl)).mp
        (g.meromorphicAt_finitePart (.ofCusp D.cuspOrbit))
    have hg_cusp_ord : meromorphicOrderAt (Subgroup.CuspDatum.cuspExtension D g_uhp) 0 =
        ((placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord g : WithTop ℤ) := by
      rw [← Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D (fun _ ↦ rfl),
        ← RiemannSurface.MeromorphicFunction.order_apply,
        order_eq_ord_placeEquivX1 hM (.ofCusp D.cuspOrbit) hg0]
    have hm_per : (m : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      rw [Subgroup.mem_strictPeriods_iff, show (m : ℝ) = m • (1 : ℝ) by simp,
        AddChar.map_nsmul_eq_pow]
      exact Subgroup.pow_mem _ (Subgroup.mem_strictPeriods_iff.mp one_mem_strictPeriods_SL) m
    have hΔ_an : AnalyticAt ℂ (cuspFunction D.width ModularForm.discriminant) 0 := by
      rw [hm_eq, ← CuspForm.coe_discriminant]
      exact ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
        (Nat.cast_pos.mpr hm_pos) hm_per
    have hE4_an : AnalyticAt ℂ (cuspFunction D.width ModularForm.E₄) 0 := by
      rw [hm_eq]
      exact ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄
        (Nat.cast_pos.mpr hm_pos) hm_per
    have hE6_an : AnalyticAt ℂ (cuspFunction D.width ModularForm.E₆) 0 := by
      rw [hm_eq]
      exact ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆
        (Nat.cast_pos.mpr hm_pos) hm_per
    have hord_Δ : meromorphicOrderAt (cuspFunction D.width ModularForm.discriminant) 0 =
        ((m : ℤ) : WithTop ℤ) := by
      have hL := TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hΔ_an.meromorphicAt
      have hΔ1_an : AnalyticAt ℂ (cuspFunction 1 ModularForm.discriminant) 0 := by
        rw [← CuspForm.coe_discriminant]
        exact ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL
      have hΔ1_per : Function.Periodic (ModularForm.discriminant ∘ ofComplex) 1 := by
        rw [← CuspForm.coe_discriminant]
        exact SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL
      rw [← hL, hm'_eq,
        TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hΔ1_per hΔ1_an.meromorphicAt m',
        LaurentSeries.orderTop_expand,
        TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ1_an]
      have hΔ1 : ((qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ)).orderTop = 1 := by
        refine HahnSeries.orderTop_eq_of_le ?_ fun k hk ↦ ?_
        · rw [HahnSeries.mem_support, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
            HahnSeries.ofPowerSeries_apply_coeff, ModularForm.discriminant_qExpansion_coeff_one]
          exact one_ne_zero
        · by_contra hlt; push Not at hlt
          rw [HahnSeries.mem_support] at hk; apply hk
          cases k with
          | ofNat j =>
            rw [Int.ofNat_eq_natCast] at hlt
            have hj0 : j = 0 := by omega
            subst hj0
            rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
              TauCeti.ModularForm.discriminant_qExpansion_coeff_zero]
          | negSucc j =>
            exact (TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩) _
              (Int.negSucc_lt_zero j)
      rw [hΔ1]; change (m' : ℕ) • ((1 : ℤ) : WithTop ℤ) = _
      rw [← WithTop.coe_nsmul]; simp [m']
    let h_cusp : ℂ → ℂ := fun q ↦
      -(Subgroup.CuspDatum.cuspExtension D g_uhp q *
        (cuspFunction D.width ModularForm.E₄ q ^ 2 *
          cuspFunction D.width ModularForm.E₆ q)) /
        cuspFunction D.width ModularForm.discriminant q
    have hh_mero : MeromorphicAt h_cusp 0 :=
      ((hg_cusp_mero.mul ((hE4_an.meromorphicAt.pow 2).mul hE6_an.meromorphicAt)).neg).div
        hΔ_an.meromorphicAt
    have hh_pos : (0 : WithTop ℤ) < meromorphicOrderAt h_cusp 0 := by
      have hfn : h_cusp = (-(Subgroup.CuspDatum.cuspExtension D g_uhp *
          (cuspFunction D.width ModularForm.E₄ ^ 2 *
            cuspFunction D.width ModularForm.E₆))) *
          (cuspFunction D.width ModularForm.discriminant)⁻¹ := by
        funext q; simp [h_cusp, div_eq_mul_inv]
      rw [hfn, meromorphicOrderAt_mul
          (hg_cusp_mero.mul ((hE4_an.meromorphicAt.pow 2).mul hE6_an.meromorphicAt)).neg
          hΔ_an.meromorphicAt.inv,
        ← meromorphicOrderAt_neg,
        meromorphicOrderAt_mul hg_cusp_mero
          ((hE4_an.meromorphicAt.pow 2).mul hE6_an.meromorphicAt),
        meromorphicOrderAt_mul (hE4_an.meromorphicAt.pow 2) hE6_an.meromorphicAt,
        meromorphicOrderAt_pow hE4_an.meromorphicAt, meromorphicOrderAt_inv,
        hg_cusp_ord, hord_Δ]
      have h4nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction D.width ModularForm.E₄) 0 :=
        hE4_an.meromorphicOrderAt_nonneg
      have h6nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction D.width ModularForm.E₆) 0 :=
        hE6_an.meromorphicOrderAt_nonneg
      have hstep : (((placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord g + (-(m : ℤ)) : ℤ) :
            WithTop ℤ) ≤
          ((placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord g : WithTop ℤ) +
            (2 * meromorphicOrderAt (cuspFunction D.width ModularForm.E₄) 0 +
              meromorphicOrderAt (cuspFunction D.width ModularForm.E₆) 0) +
            -((m : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_add, add_right_comm]
        have h24 : (0 : WithTop ℤ) ≤
            2 * meromorphicOrderAt (cuspFunction D.width ModularForm.E₄) 0 +
              meromorphicOrderAt (cuspFunction D.width ModularForm.E₆) 0 := by
          have h2 : (0 : WithTop ℤ) ≤
              2 * meromorphicOrderAt (cuspFunction D.width ModularForm.E₄) 0 := by
            cases h : meromorphicOrderAt (cuspFunction D.width ModularForm.E₄) 0 with
            | top => simp
            | coe k =>
              rw [h] at h4nn
              have hk : 0 ≤ k := WithTop.coe_nonneg.mp h4nn
              change (0 : WithTop ℤ) ≤ ((2 : ℤ) : WithTop ℤ) * (k : WithTop ℤ)
              rw [← WithTop.coe_mul, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
          exact add_nonneg h2 h6nn
        have := add_le_add_left h24
          (((placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord g : WithTop ℤ) + -((m : ℤ) : WithTop ℤ))
        simpa [add_assoc, add_comm, add_left_comm] using this
      refine lt_of_lt_of_le ?_ hstep
      rw [← WithTop.coe_zero, WithTop.coe_lt_coe]; omega
    have hh_tend : Tendsto h_cusp (𝓝[≠] 0) (𝓝 0) := by
      have han0 := hh_mero.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        hh_pos.le
      have hval0 : toMeromorphicNFAt h_cusp 0 0 = 0 :=
        toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero (ne_of_gt hh_pos)
      have ht0 : Tendsto (toMeromorphicNFAt h_cusp 0) (𝓝[≠] 0) (𝓝 0) := by
        simpa [hval0] using han0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ht0.congr' hh_mero.eq_nhdsNE_toMeromorphicNFAt.symm
    have hq_tend : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam D.width (z : ℂ))
        atImInfty (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty D.width_pos,
          Filter.Eventually.of_forall fun z ↦ Complex.exp_ne_zero _⟩
    have hcomp_tend : Tendsto (fun z : ℍ ↦ h_cusp (Function.Periodic.qParam D.width (z : ℂ)))
        atImInfty (𝓝 0) := hh_tend.comp hq_tend
    have hg_fin_ev : ∀ᶠ z : ℍ in atImInfty, g (.ofQuotient (Quotient.mk _ (a • z))) ≠ ∞ := by
      have hfin_q : ∀ᶠ q : ℂ in 𝓝[≠] 0,
          g (.ofQuotient (Quotient.mk _ (D.scaling⁻¹ •
            ofComplex (Function.Periodic.invQParam D.width q)))) ≠ ∞ := by
        have _hg_c_an := hg_cusp_mero.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
          (by rw [hg_cusp_ord]; rw [← WithTop.coe_zero, WithTop.coe_le_coe]; omega)
        have _hord_c : (0 : WithTop ℤ) ≤
            meromorphicOrderAt (Subgroup.CuspDatum.cuspExtension D g_uhp) 0 := by
          rw [hg_cusp_ord, ← WithTop.coe_zero, WithTop.coe_le_coe]; omega
        have hopen : ∀ᶠ x : X1 M in 𝓝[≠] (.ofCusp D.cuspOrbit), g x ≠ ∞ := by
          have _hm := g.meromorphicAt_finitePart (.ofCusp D.cuspOrbit)
          exact (RiemannSurface.MeromorphicFunction.eventually_ne_infty g (.ofCusp D.cuspOrbit))
        have hchart : Tendsto (Subgroup.CompactifiedQuotient.cuspChart D le_rfl).symm
            (𝓝[≠] 0) (𝓝[≠] (.ofCusp D.cuspOrbit)) := by
          have h0t : (0 : ℂ) ∈ (Subgroup.CompactifiedQuotient.cuspChart D le_rfl).target := by
            rw [← Subgroup.CompactifiedQuotient.cuspChart_ofCusp D le_rfl]
            exact (Subgroup.CompactifiedQuotient.cuspChart D le_rfl).map_source
              (Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source D le_rfl)
          have h1 := ((Subgroup.CompactifiedQuotient.cuspChart D le_rfl).continuousAt_symm
            h0t).tendsto
          rw [Subgroup.CompactifiedQuotient.cuspChart_symm_zero] at h1
          refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with q hq0
          rw [Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero D le_rfl hq0]
          simp
        filter_upwards [hchart.eventually hopen, self_mem_nhdsWithin] with q hq hq0
        rwa [Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero D le_rfl hq0] at hq
      have hE_pull := hq_tend.eventually hfin_q
      filter_upwards [hE_pull] with z hz
      have hq0 : Function.Periodic.qParam D.width (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hsmul : D.scaling⁻¹ • z = a • z := by
        rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
      have hinv_eq :
          (Quotient.mk (orbitRel ((Gamma1 M).map sl2zToPSL2R) ℍ)
            (D.scaling⁻¹ • ofComplex (Function.Periodic.invQParam D.width
              (Function.Periodic.qParam D.width (z : ℂ))))) =
          Quotient.mk (orbitRel ((Gamma1 M).map sl2zToPSL2R) ℍ) (a • z) := by
        have hdiff := Function.Periodic.qParam_left_inv_mod_period D.width_pos.ne' (z : ℂ)
        obtain ⟨k, hk⟩ := hdiff
        have hpt : ofComplex (Function.Periodic.invQParam D.width
            (Function.Periodic.qParam D.width (z : ℂ))) =
            upperRightHom (k * D.width) • z := by
          apply UpperHalfPlane.ext
          rw [upperRightHom_smul, coe_vadd]
          have him : 0 < (Function.Periodic.invQParam D.width
              (Function.Periodic.qParam D.width (z : ℂ))).im := by
            rw [hk]; simp [z.im_pos]
          rw [ofComplex_apply_of_im_pos him]
          change Function.Periodic.invQParam D.width (Function.Periodic.qParam D.width (z : ℂ)) = _
          rw [hk]; push_cast; ring
        rw [hpt, ← hsmul]
        apply Quotient.sound
        refine orbitRel_apply.mpr ⟨D.generator ^ k, ?_⟩
        have hgen_conj : (D.generator : PSL(2, ℝ)) =
            D.scaling⁻¹ * upperRightHom D.width * (D.scaling⁻¹)⁻¹ := by
          have h := D.scaling_mul_generator_mul_inv
          rw [inv_inv]
          calc (D.generator : PSL(2, ℝ))
              = D.scaling⁻¹ * (D.scaling * D.generator * D.scaling⁻¹) * D.scaling := by group
            _ = D.scaling⁻¹ * upperRightHom D.width * D.scaling := by rw [h]
        have hpow_conj : ((D.generator ^ k : ((Gamma1 M).map sl2zToPSL2R)) : PSL(2, ℝ)) =
            D.scaling⁻¹ * upperRightHom (k * D.width) * D.scaling := by
          rw [Subgroup.coe_zpow, hgen_conj, conj_zpow, inv_inv,
            ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
        change ((D.generator ^ k : ((Gamma1 M).map sl2zToPSL2R)) : PSL(2, ℝ)) •
            (D.scaling⁻¹ • z) = D.scaling⁻¹ • (upperRightHom (k * D.width) • z)
        rw [hpow_conj, mul_smul, mul_smul, smul_inv_smul]
      rwa [hinv_eq] at hz
    have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
      ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
        ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
    have hF_eq_hcusp : ∀ᶠ z : ℍ in atImInfty,
        (F_fun ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ a) z =
          h_cusp (Function.Periodic.qParam D.width (z : ℂ)) := by
      filter_upwards [hg_fin_ev, hE46_ev] with z hgfin ⟨h4z, h6z⟩
      let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
      have hdet_pos : 0 < (gₐ.det : ℝ) := by simp [gₐ]
      have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
      have hdne : denom gₐ z ≠ 0 := denom_ne_zero gₐ z
      have hE4a := levelOne_smul_apply ModularForm.E₄ a z
      have hE6a := levelOne_smul_apply ModularForm.E₆ a z
      have hΔa : ModularForm.discriminant (a • z) =
          denom gₐ z ^ (12 : ℤ) * ModularForm.discriminant z := by
        simpa [CuspForm.coe_discriminant, gₐ] using
          levelOne_smul_apply CuspForm.discriminant a z
      have hF_at_az : F_fun (a • z) = F_raw ((a • z : ℍ) : ℂ) := by
        have hg_an_az : AnalyticAt ℂ (g_uhp ∘ ofComplex) ((a • z : ℍ) : ℂ) :=
          analyticAt_finitePart_comp_ofComplex_of_ne_infty g (a • z) hgfin
        have hF_an_az : AnalyticAt ℂ F_raw ((a • z : ℍ) : ℂ) := by
          have hE4_an' := UpperHalfPlane.analyticAt_comp_ofComplex
            (ModularFormClass.holo ModularForm.E₄) (a • z).im_pos
          have hE6_an' := UpperHalfPlane.analyticAt_comp_ofComplex
            (ModularFormClass.holo ModularForm.E₆) (a • z).im_pos
          have hΔ_an' := UpperHalfPlane.analyticAt_comp_ofComplex
            (ModularFormClass.holo CuspForm.discriminant) (a • z).im_pos
          have hΔ_nz' : (⇑CuspForm.discriminant ∘ ofComplex) ((a • z : ℍ) : ℂ) ≠ 0 := by
            simpa [Function.comp_apply, ofComplex_apply, CuspForm.coe_discriminant] using
              ModularForm.discriminant_ne_zero (a • z)
          have heq : F_raw = (-(g_uhp ∘ ofComplex * ((⇑ModularForm.E₄ ∘ ofComplex) ^ 2 *
              (⇑ModularForm.E₆ ∘ ofComplex)))) / (⇑CuspForm.discriminant ∘ ofComplex) := by
            funext w; simp [F_raw, CuspForm.coe_discriminant]
          rw [heq]
          exact ((hg_an_az.mul ((hE4_an'.pow 2).mul hE6_an')).neg).div hΔ_an' hΔ_nz'
        change toMeromorphicNFAt F_raw ((a • z : ℍ) : ℂ) ((a • z : ℍ) : ℂ) = _
        exact congrFun (toMeromorphicNFAt_eq_self.mpr hF_an_az.meromorphicNFAt) _
      rw [ModularForm.slash_apply_of_det_pos 2 hdet_pos]
      simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one]
      change F_fun (a • z) * denom gₐ z ^ (-2 : ℤ) = _
      rw [hF_at_az]
      dsimp only [F_raw, h_cusp]
      rw [ofComplex_apply]
      have hper_E4 : Function.Periodic (ModularForm.E₄ ∘ ofComplex) D.width := by
        rw [hm_eq]
        simpa using (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
          one_mem_strictPeriods_SL).nat_mul m
      have hper_E6 : Function.Periodic (ModularForm.E₆ ∘ ofComplex) D.width := by
        rw [hm_eq]
        simpa using (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
          one_mem_strictPeriods_SL).nat_mul m
      have hper_Δ : Function.Periodic (ModularForm.discriminant ∘ ofComplex) D.width := by
        rw [hm_eq, ← CuspForm.coe_discriminant]
        simpa using (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
          one_mem_strictPeriods_SL).nat_mul m
      have hce_g : Subgroup.CuspDatum.cuspExtension D g_uhp
          (Function.Periodic.qParam D.width (z : ℂ)) = g_uhp (a • z) := by
        have hsmul : D.scaling⁻¹ • z = a • z := by
          rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
        have hcoord : Subgroup.CuspDatum.coordinate D (D.scaling⁻¹ • z) =
            Function.Periodic.qParam D.width (z : ℂ) := by
          rw [Subgroup.CuspDatum.coordinate_apply, smul_inv_smul]
        rw [← hsmul, ← hcoord]
        exact Subgroup.CuspDatum.cuspExtension_coordinate D g_uhp (fun γ w ↦ by
          dsimp only [g_uhp]; congr 2; apply Quotient.sound
          exact orbitRel_apply.mpr ⟨γ.1, rfl⟩) (D.scaling⁻¹ • z)
      rw [hce_g,
        UpperHalfPlane.eq_cuspFunction (f := ModularForm.E₄) z D.width_pos.ne' hper_E4,
        UpperHalfPlane.eq_cuspFunction (f := ModularForm.E₆) z D.width_pos.ne' hper_E6,
        UpperHalfPlane.eq_cuspFunction (f := ModularForm.discriminant) z D.width_pos.ne' hper_Δ,
        hE4a, hE6a, hΔa]
      have hpow : (denom gₐ z ^ (4 : ℤ) * ModularForm.E₄ z) ^ 2 *
          (denom gₐ z ^ (6 : ℤ) * ModularForm.E₆ z) =
          denom gₐ z ^ (14 : ℤ) * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by
        rw [mul_pow, ← zpow_natCast (denom gₐ z ^ (4 : ℤ)) 2, ← _root_.zpow_mul]
        calc denom gₐ z ^ ((4 : ℤ) * (2 : ℕ)) * ModularForm.E₄ z ^ 2 *
              (denom gₐ z ^ (6 : ℤ) * ModularForm.E₆ z)
            = (denom gₐ z ^ ((4 : ℤ) * (2 : ℕ)) * denom gₐ z ^ (6 : ℤ)) *
                (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by ring
          _ = denom gₐ z ^ (14 : ℤ) * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) := by
              rw [← zpow_add₀ hdne]; norm_num
      rw [hpow]
      have hΔ0 := ModularForm.discriminant_ne_zero z
      field_simp [hdne, hΔ0]
    exact hcomp_tend.congr' (hF_eq_hcusp.mono fun _ h ↦ h.symm)

/-- **Surjectivity of the Kodaira–Spencer map** `cuspFormToRegularDiffReg hM` for $M \ge 5$:
every regular Weil differential $\omega = g \, dj$ on $\mathcal{M}(X_1(M)) / \mathbb{C}$ arises
from a weight-two cusp form $F \in S_2(\Gamma_1(M))$. -/
theorem cuspFormToRegularDiffReg_surjective {M : ℕ} (hM : 5 ≤ M) :
    Function.Surjective (cuspFormToRegularDiffReg hM) := by
  have _ : NeZero M := ⟨by omega⟩
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  intro ω
  set g : RiemannSurface.MeromorphicFunction (X1 M) :=
    regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
      (transcendental_jFuncX1 M) ω
  by_cases hg0 : g = 0
  · refine ⟨0, regularDiffCoord_injective (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
      (transcendental_jFuncX1 M) ?_⟩
    dsimp only [g] at hg0
    rw [regularDiffCoord_cuspFormToRegularDiffReg, map_zero, hg0]
  have hω_ne : (regularDiffToSpace ω : Module.Dual ℂ ↥(repartitionSpace ℂ
      (RiemannSurface.MeromorphicFunction (X1 M)))) ≠ 0 := fun h0 ↦
    hg0 (by
      have hω0 : ω = 0 := Subtype.ext ((coe_regularDiffToSpace ω).symm.trans h0)
      dsimp only [g]; rw [hω0]
      exact regularDiffCoord_zero (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (transcendental_jFuncX1 M))
  have hω_mul : (regularDiffToSpace ω).1 =
      repartitionDualMul (isFunctionField_X1 hM) g
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).1 :=
    (coe_regularDiffToSpace ω).trans
      (coe_regularDiff_eq_mul_dx (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (transcendental_jFuncX1 M) ω)
  have hω_ord : ∀ P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 M)),
      0 ≤ P.ord g + ((-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
          (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff P +
        ((TauCeti.Place.ramificationIdx (RatFunc ℂ) P : ℤ) - 1)) := fun P ↦ by
    have hreg := (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg
      (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M) (regularDiffToSpace ω).2 hω_ne).mp
      ((coe_regularDiffToSpace ω).symm ▸ ω.2) P
    rw [weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul (isFunctionField_X1 hM)
        (isIntegrallyClosedIn_X1 M) (regularDiffToSpace ω).2 hω_ne
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).2
        (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField_X1 hM)
          (transcendental_jFuncX1 M)) hω_mul P,
      weilDifferentialOrder_dj_formula' hM P] at hreg
    exact hreg
  let g_uhp : ℍ → ℂ := fun z ↦ g.finitePart (.ofQuotient (Quotient.mk _ z))
  let F_raw : ℂ → ℂ := fun w ↦
    -(g_uhp (ofComplex w) * (ModularForm.E₄ (ofComplex w) ^ 2 * ModularForm.E₆ (ofComplex w))) /
      ModularForm.discriminant (ofComplex w)
  have hg_mero : ∀ z : ℍ, MeromorphicAt (g_uhp ∘ ofComplex) (z : ℂ) := fun z ↦ by
    have h1 : RiemannSurface.MeromorphicAt g.finitePart (.ofQuotient (Quotient.mk _ z)) :=
      g.meromorphicAt_finitePart (.ofQuotient (Quotient.mk _ z))
    have h2 := (Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff).mp h1
    exact (TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex).mp h2
  have hg_ord : ∀ z : ℍ, meromorphicOrderAt (g_uhp ∘ ofComplex) (z : ℂ) =
      ((placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord g : WithTop ℤ) := fun z ↦ by
    have hstab1 : Nat.card (stabilizer ((Gamma1 M).map sl2zToPSL2R) z) = 1 := by
      rw [TauCeti.stabilizer_Gamma1_map_eq_bot (by omega : 4 ≤ M) z]; simp
    have h1 := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk g.finitePart z
    rw [hstab1, Nat.cast_one, one_mul, ← RiemannSurface.MeromorphicFunction.order_apply,
      order_eq_ord_placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)) hg0] at h1
    exact (TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex
      (f := g_uhp) (τ := z)).symm.trans h1
  have hF_raw_mero : ∀ z : ℍ, MeromorphicAt F_raw (z : ℂ) := fun z ↦ by
    have hE4_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₄) z.im_pos).meromorphicAt
    have hE6_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₆) z.im_pos).meromorphicAt
    have hΔ_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo CuspForm.discriminant) z.im_pos).meromorphicAt
    have heq : F_raw = (-(g_uhp ∘ ofComplex * ((⇑ModularForm.E₄ ∘ ofComplex) ^ 2 *
        (⇑ModularForm.E₆ ∘ ofComplex)))) / (⇑CuspForm.discriminant ∘ ofComplex) := by
      funext w; simp [F_raw, CuspForm.coe_discriminant]
    rw [heq]
    exact (((hg_mero z).mul ((hE4_m.pow 2).mul hE6_m)).neg).div hΔ_m
  have hF_raw_nonneg : ∀ z : ℍ, 0 ≤ meromorphicOrderAt F_raw (z : ℂ) := fun z ↦ by
    have hE4ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
      TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
    have hE6ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
      TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
    have hord_eval : ∀ (f : ℍ → ℂ) (_hf : MDiff f) (_hf0 : f ≠ 0),
        ((TauCeti.orderOfVanishingAt f z : ℤ) : WithTop ℤ) =
          meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) := fun f hf hf0 ↦ by
      have hnt : meromorphicOrderAt (f ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦ by
        have hacc : AccPt (z : ℂ) (Filter.principal {w : ℂ | 0 < w.im ∧ (f ∘ ofComplex) w = 0}) :=
          accPt_iff_frequently_nhdsNE.mpr <|
            ((meromorphicOrderAt_eq_top_iff.mp ht).frequently.and_eventually
              (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).mono
              fun _ hw ↦ ⟨hw.2, hw.1⟩
        exact TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex hf hf0 z.im_pos hacc
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hnt
      rw [TauCeti.orderOfVanishingAt_def, ← ha, WithTop.untop₀_coe]
    have hE4_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₄) z.im_pos).meromorphicAt
    have hE6_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₆) z.im_pos).meromorphicAt
    have hΔ_an := UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo CuspForm.discriminant) z.im_pos
    have hΔ0 : meromorphicOrderAt (⇑CuspForm.discriminant ∘ ofComplex) (z : ℂ) = 0 := by
      rw [hΔ_an.meromorphicOrderAt_eq, hΔ_an.analyticOrderAt_eq_zero.mpr (by
        simpa [Function.comp_apply, ofComplex_apply, CuspForm.coe_discriminant] using
          ModularForm.discriminant_ne_zero z)]
      rfl
    have heq : F_raw = (-(g_uhp ∘ ofComplex * ((⇑ModularForm.E₄ ∘ ofComplex) ^ 2 *
        (⇑ModularForm.E₆ ∘ ofComplex)))) * (⇑CuspForm.discriminant ∘ ofComplex)⁻¹ := by
      funext w; simp [F_raw, div_eq_mul_inv, CuspForm.coe_discriminant]
    rw [heq, meromorphicOrderAt_mul ((hg_mero z).mul ((hE4_m.pow 2).mul hE6_m)).neg
        hΔ_an.meromorphicAt.inv, meromorphicOrderAt_inv, hΔ0, neg_zero, add_zero,
      ← meromorphicOrderAt_neg, meromorphicOrderAt_mul (hg_mero z) ((hE4_m.pow 2).mul hE6_m),
      meromorphicOrderAt_mul (hE4_m.pow 2) hE6_m, meromorphicOrderAt_pow hE4_m, hg_ord z,
      ← hord_eval (⇑ModularForm.E₄) (ModularFormClass.holo ModularForm.E₄) hE4ne,
      ← hord_eval (⇑ModularForm.E₆) (ModularFormClass.holo ModularForm.E₆) hE6ne]
    have hreg := hω_ord (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)))
    have hj_fin : jFuncX1 M ∈ (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).integers := by
      rw [placeEquivX1_apply, integers_placeOfPointX1, jFuncX1_apply, ← Quotient.mk''_eq_mk,
        jGamma1_ofQuotient_mk]
      exact OnePoint.coe_ne_infty _
    rw [(Divisor.coeff_poles_eq_zero_iff (isFunctionField_X1 hM) _ _).mpr hj_fin,
      mul_zero, zero_add, ramificationIdx_jFuncX1_interior hM z] at hreg
    change (0 : WithTop ℤ) ≤ ((placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord g : WithTop ℤ) +
      (((2 : ℤ) : WithTop ℤ) * (TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z : WithTop ℤ) +
        (TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z : WithTop ℤ))
    rw [← WithTop.coe_mul, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    exact hreg
  let F_fun : ℍ → ℂ := fun z ↦ toMeromorphicNFAt F_raw (z : ℂ) (z : ℂ)
  have hF_fun_ev : ∀ z : ℍ, (F_fun ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] toMeromorphicNFAt F_raw (z : ℂ) := by
    intro z
    have han := (hF_raw_mero z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
      (hF_raw_nonneg z)
    have hne_ev := (hF_raw_mero z).eq_nhdsNE_toMeromorphicNFAt
    rw [Filter.eventuallyEq_iff_exists_mem] at hne_ev
    obtain ⟨S, hS, hSeq⟩ := hne_ev
    obtain ⟨U, hU_nhds, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
    obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hU_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))
        han.eventually_analyticAt)
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    have hw_uhp : 0 < w.im := (hVsub hw).1.2
    have hw_an : AnalyticAt ℂ (toMeromorphicNFAt F_raw (z : ℂ)) w := (hVsub hw).2
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw_uhp, F_fun]
    by_cases hwz : w = (z : ℂ)
    · subst hwz; rfl
    · have hloc : F_raw =ᶠ[𝓝 w] toMeromorphicNFAt F_raw (z : ℂ) := by
        filter_upwards [(hVopen.sdiff isClosed_singleton).mem_nhds ⟨hw, hwz⟩] with u ⟨huV, huz⟩
        exact hSeq (hUsub ⟨(hVsub huV).1.1, huz⟩)
      have hnf := toMeromorphicNFAt_eventuallyEq_nhds_congr (nhdsWithin_le_nhds hloc)
      have hself : toMeromorphicNFAt (toMeromorphicNFAt F_raw (z : ℂ)) w w =
          toMeromorphicNFAt F_raw (z : ℂ) w :=
        congrFun (toMeromorphicNFAt_eq_self.mpr hw_an.meromorphicNFAt) w
      exact hnf.eq_of_nhds.trans hself
  have hF_fun_an : ∀ z : ℍ, AnalyticAt ℂ (F_fun ∘ ofComplex) (z : ℂ) := fun z ↦
    ((hF_raw_mero z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
      (hF_raw_nonneg z)).congr (hF_fun_ev z).symm
  have hF_holo : MDiff F_fun := fun z ↦
    UpperHalfPlane.mdifferentiableAt_iff.mpr (hF_fun_an z).differentiableAt
  have hF_fun_eq_raw : ∀ z : ℍ, (F_fun ∘ ofComplex) =ᶠ[𝓝[≠] (z : ℂ)] F_raw := fun z ↦
    ((hF_fun_ev z).filter_mono nhdsWithin_le_nhds).trans
      (hF_raw_mero z).eq_nhdsNE_toMeromorphicNFAt.symm
  have hF_slash : ∀ γ ∈ (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ),
      F_fun ∣[(2 : ℤ)] γ = F_fun := by
    rintro _ ⟨a, ha, rfl⟩
    let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
    have hdet_pos : 0 < (gₐ.det : ℝ) := by simp [gₐ]
    have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
    funext z
    have hg_cont : ContinuousAt (fun w : ℂ ↦ (F_fun ∣[(2 : ℤ)] gₐ) (ofComplex w)) (z : ℂ) := by
      have hmob : AnalyticAt ℂ (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ)) (z : ℂ) := by
        have hden : ((a 1 0 : ℂ) * (z : ℂ) + (a 1 1 : ℂ)) ≠ 0 := by
          simpa [UpperHalfPlane.denom, gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
            UpperHalfPlane.denom_ne_zero gₐ z
        have hev : (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ)) =ᶠ[𝓝 (z : ℂ)]
            fun w : ℂ ↦ ((a 0 0 : ℂ) * w + (a 0 1 : ℂ)) / ((a 1 0 : ℂ) * w + (a 1 1 : ℂ)) := by
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
          have hgw : ((a • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = ((gₐ • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := rfl
          rw [ofComplex_apply_of_im_pos hw, hgw,
            UpperHalfPlane.coe_smul_of_det_pos hdet_pos, UpperHalfPlane.num, UpperHalfPlane.denom]
          simp [gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
        exact ((analyticAt_const.mul analyticAt_id |>.add analyticAt_const).div
          (analyticAt_const.mul analyticAt_id |>.add analyticAt_const) hden).congr hev.symm
      have hcomp_an : AnalyticAt ℂ (fun w : ℂ ↦ F_fun (a • ofComplex w)) (z : ℂ) := by
        have hval : ((a • ofComplex (z : ℂ) : ℍ) : ℂ) = ((a • z : ℍ) : ℂ) := by
          rw [ofComplex_apply]
        have hcomp : AnalyticAt ℂ ((F_fun ∘ ofComplex) ∘
            (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ))) (z : ℂ) :=
          AnalyticAt.comp (g := F_fun ∘ ofComplex)
            (f := fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ))
            (hval ▸ hF_fun_an (a • z)) hmob
        refine hcomp.congr ?_
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
        simp [Function.comp_apply, ofComplex_apply_of_im_pos hw]
      have hden_an : AnalyticAt ℂ (fun w : ℂ ↦ (denom gₐ (ofComplex w)) ^ (-2 : ℤ)) (z : ℂ) := by
        have hden0 : ((a 1 0 : ℂ) * (z : ℂ) + (a 1 1 : ℂ)) ≠ 0 := by
          simpa [UpperHalfPlane.denom, gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
            UpperHalfPlane.denom_ne_zero gₐ z
        have hev : (fun w : ℂ ↦ (denom gₐ (ofComplex w)) ^ (-2 : ℤ)) =ᶠ[𝓝 (z : ℂ)]
            fun w : ℂ ↦ (((a 1 0 : ℂ) * w + (a 1 1 : ℂ)) ^ 2)⁻¹ := by
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
          rw [ofComplex_apply_of_im_pos hw, _root_.zpow_neg, zpow_ofNat, UpperHalfPlane.denom]
          simp [gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
        exact (((analyticAt_const.mul analyticAt_id |>.add analyticAt_const).pow 2).inv
          (pow_ne_zero 2 hden0)).congr hev.symm
      have hev_sl : (fun w : ℂ ↦ (F_fun ∣[(2 : ℤ)] gₐ) (ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
          fun w : ℂ ↦ F_fun (a • ofComplex w) * (denom gₐ (ofComplex w)) ^ (-2 : ℤ) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w _hw
        rw [ModularForm.slash_apply_of_det_pos 2 hdet_pos]
        simp [hdet1]; rfl
      exact (hcomp_an.mul hden_an).continuousAt.congr hev_sl.symm
    have hEq_nhdsNE : (fun w : ℂ ↦ (F_fun ∣[(2 : ℤ)] gₐ) (ofComplex w)) =ᶠ[𝓝[≠] (z : ℂ)]
        (F_fun ∘ ofComplex) := by
      have hmob_tend : Tendsto (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ))
          (𝓝[≠] (z : ℂ)) (𝓝[≠] ((a • z : ℍ) : ℂ)) := by
        have hden : ((a 1 0 : ℂ) * (z : ℂ) + (a 1 1 : ℂ)) ≠ 0 := by
          simpa [UpperHalfPlane.denom, gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
            UpperHalfPlane.denom_ne_zero gₐ z
        have hev : (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ)) =ᶠ[𝓝 (z : ℂ)]
            fun w : ℂ ↦ ((a 0 0 : ℂ) * w + (a 0 1 : ℂ)) / ((a 1 0 : ℂ) * w + (a 1 1 : ℂ)) := by
          filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
          have hgw : ((a • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = ((gₐ • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := rfl
          rw [ofComplex_apply_of_im_pos hw, hgw,
            UpperHalfPlane.coe_smul_of_det_pos hdet_pos, UpperHalfPlane.num, UpperHalfPlane.denom]
          simp [gₐ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
        have hcont : ContinuousAt (fun w : ℂ ↦ ((a • ofComplex w : ℍ) : ℂ)) (z : ℂ) :=
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
            ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hden).congr
            hev.symm
        refine tendsto_nhdsWithin_iff.mpr ⟨by
          simpa [ofComplex_apply] using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
          self_mem_nhdsWithin] with w hw hwne hmem
        have heq_w : ((a • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) = ((a • z : ℍ) : ℂ) := by
          simpa [ofComplex_apply_of_im_pos hw] using Set.mem_singleton_iff.mp hmem
        exact hwne (Set.mem_singleton_iff.mpr (congrArg UpperHalfPlane.coe
          (MulAction.injective a (UpperHalfPlane.ext heq_w))))
      have hpull_raw := hmob_tend.eventually (hF_fun_eq_raw (a • z))
      filter_upwards [hF_fun_eq_raw z, hpull_raw,
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hwf hwa hw_uhp
      let τ : ℍ := ⟨w, hw_uhp⟩
      have hof : ofComplex w = τ := ofComplex_apply_of_im_pos hw_uhp
      have hfa : F_fun (a • τ) = F_raw ((a • τ : ℍ) : ℂ) := by
        simpa [Function.comp_apply, hof, ofComplex_apply] using hwa
      have hfw : F_fun τ = F_raw w := by simpa [Function.comp_apply, hof] using hwf
      rw [Function.comp_apply, hof, ModularForm.slash_apply_of_det_pos 2 hdet_pos]
      simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one]
      change F_fun (a • τ) * denom gₐ τ ^ (-2 : ℤ) = F_fun τ
      rw [hfa, hfw]
      dsimp only [F_raw]
      rw [hof, ofComplex_apply]
      have hg_inv : g_uhp (a • τ) = g_uhp τ := by
        dsimp only [g_uhp]
        congr 2; apply Quotient.sound
        exact orbitRel_apply.mpr ⟨⟨sl2zToPSL2R a, Subgroup.mem_map_of_mem _ ha⟩,
          UpperHalfPlane.sl2zToPSL2R_smul a τ⟩
      have hE4a := levelOne_smul_apply ModularForm.E₄ a τ
      have hE6a := levelOne_smul_apply ModularForm.E₆ a τ
      have hΔa : ModularForm.discriminant (a • τ) =
          denom gₐ τ ^ (12 : ℤ) * ModularForm.discriminant τ := by
        simpa [CuspForm.coe_discriminant, gₐ] using
          levelOne_smul_apply CuspForm.discriminant a τ
      have hdne : denom gₐ τ ≠ 0 := denom_ne_zero gₐ τ
      rw [hg_inv, hE4a, hE6a, hΔa]
      have hpow : (denom gₐ τ ^ (4 : ℤ) * ModularForm.E₄ τ) ^ 2 *
          (denom gₐ τ ^ (6 : ℤ) * ModularForm.E₆ τ) =
          denom gₐ τ ^ (14 : ℤ) * (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by
        rw [mul_pow, ← zpow_natCast (denom gₐ τ ^ (4 : ℤ)) 2, ← _root_.zpow_mul]
        calc denom gₐ τ ^ ((4 : ℤ) * (2 : ℕ)) * ModularForm.E₄ τ ^ 2 *
              (denom gₐ τ ^ (6 : ℤ) * ModularForm.E₆ τ)
            = (denom gₐ τ ^ ((4 : ℤ) * (2 : ℕ)) * denom gₐ τ ^ (6 : ℤ)) *
                (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by ring
          _ = denom gₐ τ ^ (14 : ℤ) * (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by
              rw [← zpow_add₀ hdne]; norm_num
      rw [hpow]
      have hΔ0 := ModularForm.discriminant_ne_zero τ
      field_simp [hdne, hΔ0]
    have hEq_at := ((hg_cont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hF_fun_an z).continuousAt).mp hEq_nhdsNE).eq_of_nhds
    simpa [Function.comp_apply, ofComplex_apply] using hEq_at
  have hF_zero_cusps : ∀ {c : OnePoint ℝ},
      IsCusp c ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) → c.IsZeroAt F_fun 2 :=
    fun hc ↦ regularDiff_cusp_isZeroAt hM g hg0 hω_ord hc
  let F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    { toFun := F_fun
      slash_action_eq' := fun γ hγ ↦ hF_slash γ hγ
      holo' := hF_holo
      zero_at_cusps' := fun hc ↦ hF_zero_cusps hc }
  refine ⟨F, regularDiffCoord_injective (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
    (transcendental_jFuncX1 M) ?_⟩
  rw [regularDiffCoord_cuspFormToRegularDiffReg]
  have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
      ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
  have hg_fin_inf : ∀ᶠ z : ℍ in atImInfty, g (.ofQuotient (Quotient.mk _ z)) ≠ ∞ := by
    have hopen : ∀ᶠ x : X1 M in 𝓝[≠] (.ofCusp (cuspDatumInftyX1 M).cuspOrbit), g x ≠ ∞ :=
      RiemannSurface.MeromorphicFunction.eventually_ne_infty g _
    have hq_tend : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ))
        atImInfty (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
          Filter.Eventually.of_forall fun z ↦ Complex.exp_ne_zero _⟩
    have hchart : Tendsto (Subgroup.CompactifiedQuotient.cuspChart (cuspDatumInftyX1 M)
        le_rfl).symm (𝓝[≠] 0) (𝓝[≠] (.ofCusp (cuspDatumInftyX1 M).cuspOrbit)) := by
      have h0t : (0 : ℂ) ∈
          (Subgroup.CompactifiedQuotient.cuspChart (cuspDatumInftyX1 M) le_rfl).target := by
        rw [← Subgroup.CompactifiedQuotient.cuspChart_ofCusp (cuspDatumInftyX1 M) le_rfl]
        exact (Subgroup.CompactifiedQuotient.cuspChart (cuspDatumInftyX1 M) le_rfl).map_source
          (Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source (cuspDatumInftyX1 M) le_rfl)
      have h1 := ((Subgroup.CompactifiedQuotient.cuspChart (cuspDatumInftyX1 M)
        le_rfl).continuousAt_symm h0t).tendsto
      rw [Subgroup.CompactifiedQuotient.cuspChart_symm_zero] at h1
      refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with q hq0
      rw [Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero _ le_rfl hq0]; simp
    filter_upwards [(hchart.comp hq_tend).eventually hopen] with z hz
    have hq0 : Function.Periodic.qParam 1 (z : ℂ) ≠ 0 := Complex.exp_ne_zero _
    rw [Function.comp_apply, Subgroup.CompactifiedQuotient.cuspChart_symm_of_ne_zero _ le_rfl hq0,
      cuspDatumInftyX1_scaling, inv_one, one_smul, cuspDatumInftyX1_width] at hz
    have hdiff := Function.Periodic.qParam_left_inv_mod_period one_ne_zero (z : ℂ)
    obtain ⟨k, hk⟩ := hdiff
    have hpt : ofComplex (Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 (z : ℂ))) =
        (_root_.ModularGroup.T ^ k) • z := by
      apply UpperHalfPlane.ext
      have him : 0 < (Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 (z : ℂ))).im := by
        rw [hk]; simp [z.im_pos]
      rw [ofComplex_apply_of_im_pos him]
      change Function.Periodic.invQParam 1 (Function.Periodic.qParam 1 (z : ℂ)) = _
      rw [hk, _root_.ModularGroup.coe_T_zpow_smul_eq]
      push_cast; ring
    rw [hpt] at hz
    have hT_mem : _root_.ModularGroup.T ∈ Gamma1 M := by
      rw [Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩ <;> simp [_root_.ModularGroup.T]
    have hmk : (Quotient.mk (orbitRel ((Gamma1 M).map sl2zToPSL2R) ℍ)
        ((_root_.ModularGroup.T ^ k) • z)) =
        Quotient.mk (orbitRel ((Gamma1 M).map sl2zToPSL2R) ℍ) z := by
      apply Quotient.sound
      refine orbitRel_apply.mpr ⟨⟨sl2zToPSL2R (_root_.ModularGroup.T ^ k),
        Subgroup.mem_map_of_mem _ ((Gamma1 M).zpow_mem hT_mem k)⟩,
        UpperHalfPlane.sl2zToPSL2R_smul _ z⟩
    rwa [hmk] at hz
  have hEq_inf : ∀ᶠ z : ℍ in atImInfty,
      cuspFormQuotientJ M F (.ofQuotient (Quotient.mk _ z)) =
        g (.ofQuotient (Quotient.mk _ z)) := by
    filter_upwards [hE46_ev, hg_fin_inf] with z ⟨h4z, h6z⟩ hgfin
    rw [cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero M F z h4z h6z]
    have hFz : F z = F_raw (z : ℂ) := by
      have hg_an_z : AnalyticAt ℂ (g_uhp ∘ ofComplex) (z : ℂ) :=
        analyticAt_finitePart_comp_ofComplex_of_ne_infty g z hgfin
      have hF_an_z : AnalyticAt ℂ F_raw (z : ℂ) := by
        have hE4_an' := UpperHalfPlane.analyticAt_comp_ofComplex
          (ModularFormClass.holo ModularForm.E₄) z.im_pos
        have hE6_an' := UpperHalfPlane.analyticAt_comp_ofComplex
          (ModularFormClass.holo ModularForm.E₆) z.im_pos
        have hΔ_an' := UpperHalfPlane.analyticAt_comp_ofComplex
          (ModularFormClass.holo CuspForm.discriminant) z.im_pos
        have hΔ_nz' : (⇑CuspForm.discriminant ∘ ofComplex) (z : ℂ) ≠ 0 := by
          simpa [Function.comp_apply, ofComplex_apply, CuspForm.coe_discriminant] using
            ModularForm.discriminant_ne_zero z
        have heq : F_raw = (-(g_uhp ∘ ofComplex * ((⇑ModularForm.E₄ ∘ ofComplex) ^ 2 *
            (⇑ModularForm.E₆ ∘ ofComplex)))) / (⇑CuspForm.discriminant ∘ ofComplex) := by
          funext w; simp [F_raw, CuspForm.coe_discriminant]
        rw [heq]
        exact ((hg_an_z.mul ((hE4_an'.pow 2).mul hE6_an')).neg).div hΔ_an' hΔ_nz'
      change toMeromorphicNFAt F_raw (z : ℂ) (z : ℂ) = _
      exact congrFun (toMeromorphicNFAt_eq_self.mpr hF_an_z.meromorphicNFAt) _
    rw [hFz]
    dsimp only [F_raw]
    rw [ofComplex_apply]
    have hval : (-( -(g_uhp z * (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) /
        ModularForm.discriminant z * ModularForm.discriminant z) /
        (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) = g_uhp z := by
      have hΔ0 := ModularForm.discriminant_ne_zero z
      field_simp [h4z, h6z, hΔ0]
    rw [hval]
    exact RiemannSurface.MeromorphicFunction.coe_finitePart hgfin
  by_contra hne
  have hdiff_ne : cuspFormQuotientJ M F - g ≠ 0 := sub_ne_zero.mpr hne
  have hord_fin : RiemannSurface.MeromorphicFunction.order
      (.ofCusp (cuspDatumInftyX1 M).cuspOrbit) (cuspFormQuotientJ M F - g) ≠ ⊤ := by
    rw [order_eq_ord_placeEquivX1 hM _ hdiff_ne]; exact WithTop.coe_ne_top
  apply hord_fin
  rw [RiemannSurface.MeromorphicFunction.order_apply,
    Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp (cuspDatumInftyX1 M)
      (f := fun z ↦ (cuspFormQuotientJ M F - g).finitePart (.ofQuotient (Quotient.mk _ z)))
      (fun _ ↦ rfl), meromorphicOrderAt_eq_top_iff]
  have hzero_uhp : ∀ᶠ z : ℍ in atImInfty,
      (cuspFormQuotientJ M F - g).finitePart (.ofQuotient (Quotient.mk _ z)) = 0 := by
    filter_upwards [hEq_inf, hg_fin_inf] with z hzeq hgfin
    have hfq : cuspFormQuotientJ M F (.ofQuotient (Quotient.mk _ z)) ≠ ∞ := hzeq ▸ hgfin
    have hsub := RiemannSurface.MeromorphicFunction.sub_apply hfq hgfin
    have hfp : (cuspFormQuotientJ M F).finitePart (.ofQuotient (Quotient.mk _ z)) =
        g.finitePart (.ofQuotient (Quotient.mk _ z)) :=
      RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (hzeq.trans (RiemannSurface.MeromorphicFunction.coe_finitePart hgfin).symm)
    rw [hfp, sub_self] at hsub
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hsub
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp hzero_uhp)
  have hzero_C : ∀ᶠ w : ℂ in Filter.comap Complex.im Filter.atTop,
      (cuspFormQuotientJ M F - g).finitePart (.ofQuotient (Quotient.mk _ (ofComplex w))) = 0 :=
    Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨max A 1, fun y hy w hw ↦ by
      have hw0 : (0 : ℝ) < w.im := by
        have : (1 : ℝ) ≤ w.im := hw ▸ le_trans (le_max_right A 1) hy
        linarith
      have hwA : A ≤ (⟨w, hw0⟩ : ℍ).im := by
        change A ≤ w.im
        exact hw ▸ le_trans (le_max_left A 1) hy
      rw [ofComplex_apply_of_im_pos hw0]
      exact hA _ hwA ⟨w, hw0⟩ rfl⟩)
  have hpull := (Function.Periodic.invQParam_tendsto one_pos).eventually hzero_C
  filter_upwards [hpull, self_mem_nhdsWithin] with q hq hq0
  rw [Subgroup.CuspDatum.cuspExtension_def, cuspDatumInftyX1_width, cuspDatumInftyX1_scaling,
    inv_one, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0, Function.comp_apply, one_smul]
  exact hq

/-- **Kodaira–Spencer isomorphism**: for $M \ge 5$,
`CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 ≃ₗ[ℂ] RegularDiff ℂ (ℳ(X1 M))`. -/
def cuspFormToRegularDiffEquiv {M : ℕ} (hM : 5 ≤ M) :
    CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 ≃ₗ[ℂ]
      RegularDiff ℂ (RiemannSurface.MeromorphicFunction (X1 M)) :=
  LinearEquiv.ofBijective (cuspFormToRegularDiffReg hM)
    ⟨cuspFormToRegularDiffReg_injective hM, cuspFormToRegularDiffReg_surjective hM⟩

@[simp]
theorem regularDiffCoord_cuspFormToRegularDiffEquiv {M : ℕ} (hM : 5 ≤ M) [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    regularDiffCoord (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
        (transcendental_jFuncX1 M) (cuspFormToRegularDiffEquiv hM F) =
      cuspFormQuotientJ M F :=
  regularDiffCoord_cuspFormToRegularDiffReg hM F

end KodairaSpencerEquiv

end PaperLib.GaloisRepresentation.ModularNewform.KodairaSpencerEquiv
