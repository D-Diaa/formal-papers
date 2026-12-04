module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialCore
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison
public import TauCeti.FieldTheory.FunctionField.Differential.LocalOrder

import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One
import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Expansion

/-!
# Regularity of Kodaira–Spencer Differentials of Weight-Two Cusp Forms on $X_1(M)$

Building on `ModularDifferentialCore`, this module attaches to every weight-two cusp form
$F \in S_2(\Gamma_1(M))$ ($M \ge 5$) its Kähler differential `cuspFormToKaehlerDiff` and
Weil differential `cuspFormToRegularDiff` ($\omega_F = g_F \, dj$) on
$\mathcal{M}(X_1(M)) / \mathbb{C}$, establishes its $q$-expansion along any separating parameter
at $\infty$ (`qExpansion_cuspFormToRegularDiff_of_separating`), and proves that $\omega_F$ is
everywhere regular (`weilDifferentialOrder_cuspFormToRegularDiff_nonneg`,
`isRegular_cuspFormToRegularDiff`) at all interior points (including elliptic points over
$j = 0, 1728$) and at all cusps of $X_1(M)$, under standard Lean axioms.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Ch. 2 and Ch. 3.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 1 and Ch. 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.ProjectiveSpecialLinearGroup
  Matrix.SpecialLinearGroup MulAction Subgroup Subgroup.CompactifiedQuotient
  TauCeti TauCeti.ModularGroup TauCeti.UpperHalfPlane UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Pointwise Topology

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

/-! ### 4. Regular Differentials `cuspFormToRegularDiff` on $\mathcal{M}(X_1(M)) / \mathbb{C}$ -/

/-- The Kähler differential $\omega_F = g_F \, dj \in \Omega^1_{\mathcal{M}(X_1(M))/\mathbb{C}}$
attached to a weight-two cusp form $F \in S_2(\Gamma_1(M))$. -/
def cuspFormToKaehlerDiff (M : ℕ) [NeZero M] :
    CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ]
      Ω[RiemannSurface.MeromorphicFunction (X1 M)⁄ℂ] where
  toFun F := cuspFormQuotientJ M F • KaehlerDifferential.D ℂ _ (jFuncX1 M)
  map_add' F₁ F₂ := by rw [map_add, add_smul]
  map_smul' c F := by
    rw [_root_.map_smul, RingHom.id_apply, smul_assoc]

private lemma kaehlerDifferentialEquivWeilDifferentialOfSeparating_smul_D
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] (g : F) :
    kaehlerDifferentialEquivWeilDifferentialOfSeparating hF hex hx
        (g • KaehlerDifferential.D k F x) =
      weilDifferentialSpaceMul hF g (weilDifferentialOfSeparating hF hx) := by
  let _ := weilDifferentialSpaceModule hF
  apply Subtype.ext
  rw [LinearEquiv.map_smul, kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self,
    coe_weilDifferentialSpaceModule_smul, coe_weilDifferentialSpaceMul_apply]

private lemma weilDifferentialSpaceMul_add_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (f g : F) (ω : ↥(weilDifferentialSpace k F)) :
    weilDifferentialSpaceMul hF (f + g) ω =
      weilDifferentialSpaceMul hF f ω + weilDifferentialSpaceMul hF g ω := by
  rw [map_add, LinearMap.add_apply]

private lemma weilDifferentialSpaceMul_smul_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (c : k) (f : F) (ω : ↥(weilDifferentialSpace k F)) :
    weilDifferentialSpaceMul hF (c • f) ω = c • weilDifferentialSpaceMul hF f ω := by
  rw [_root_.map_smul, LinearMap.smul_apply]

/-- **Kodaira–Spencer Weil differential $\omega_F := g_F \, dj$** attached to a weight-two cusp
form $F \in S_2(\Gamma_1(M))$ ($M \ge 5$), as a $\mathbb{C}$-linear map into the space of Weil
differentials of $\mathcal{M}(X_1(M)) / \mathbb{C}$. -/
def cuspFormToRegularDiff {M : ℕ} (hM : 5 ≤ M) :
    CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ]
      ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
  have _ : NeZero M := ⟨by omega⟩
  { toFun := fun F ↦
      weilDifferentialSpaceMul (isFunctionField_X1 hM) (cuspFormQuotientJ M F)
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M))
    map_add' := fun F₁ F₂ ↦
      (congrArg (fun g ↦ weilDifferentialSpaceMul (isFunctionField_X1 hM) g
          (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)))
        ((cuspFormQuotientJ M).map_add F₁ F₂)).trans
        (weilDifferentialSpaceMul_add_apply (isFunctionField_X1 hM) _ _ _)
    map_smul' := fun c F ↦
      (congrArg (fun g ↦ weilDifferentialSpaceMul (isFunctionField_X1 hM) g
          (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)))
        ((cuspFormQuotientJ M).map_smul c F)).trans
        (weilDifferentialSpaceMul_smul_apply (isFunctionField_X1 hM) c _ _) }

/-- Explicit formula for `cuspFormToRegularDiff hM F`. -/
theorem cuspFormToRegularDiff_apply {M : ℕ} [NeZero M] (hM : 5 ≤ M)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    cuspFormToRegularDiff hM F =
      weilDifferentialSpaceMul (isFunctionField_X1 hM) (cuspFormQuotientJ M F)
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)) := by
  rfl

/-- The Kähler–Weil comparison sends `cuspFormToKaehlerDiff M F` to
`cuspFormToRegularDiff hM F`. -/
theorem kaehlerDifferentialEquivWeilDifferentialOfSeparating_cuspFormToKaehlerDiff
    {M : ℕ} (hM : 5 ≤ M)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    have _ : NeZero M := ⟨by omega⟩
    kaehlerDifferentialEquivWeilDifferentialOfSeparating (isFunctionField_X1 hM)
        (isIntegrallyClosedIn_X1 M) (transcendental_jFuncX1 M) (cuspFormToKaehlerDiff M F) =
      cuspFormToRegularDiff hM F := by
  have _ : NeZero M := ⟨by omega⟩
  exact kaehlerDifferentialEquivWeilDifferentialOfSeparating_smul_D (isFunctionField_X1 hM)
    (isIntegrallyClosedIn_X1 M) (transcendental_jFuncX1 M) (cuspFormQuotientJ M F)

/-- `cuspFormToRegularDiff hM` is injective on $S_2(\Gamma_1(M))$. -/
theorem cuspFormToRegularDiff_injective {M : ℕ} (hM : 5 ≤ M) :
    Function.Injective (cuspFormToRegularDiff hM) := by
  have _ : NeZero M := ⟨by omega⟩
  rw [injective_iff_map_eq_zero]; intro F hF
  have hF' : repartitionDualMul (isFunctionField_X1 hM) (cuspFormQuotientJ M F)
      (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).1 = 0 := by
    have hcoe := congrArg Subtype.val hF
    simpa [cuspFormToRegularDiff, coe_weilDifferentialSpaceMul_apply] using hcoe
  by_contra hne
  have hg_ne : cuspFormQuotientJ M F ≠ 0 :=
    (cuspFormQuotientJ_injective M).ne_iff' (map_zero _) |>.mpr hne
  exact repartitionDualMul_ne_zero (isFunctionField_X1 hM) hg_ne
    (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField_X1 hM)
      (transcendental_jFuncX1 M)) hF'

/-- **Uniformizer $q$-expansion identity at $\infty$**: for any separating parameter $t$ of
$\mathcal{M}(X_1(M))/\mathbb{C}$, writing $\omega_F = h_t \, dt$ in Kähler differentials, the
Laurent $q$-expansion satisfies $h_t(q) \cdot t'(q) = q^{-1} f(q)$. -/
theorem qExpansion_cuspFormToRegularDiff_of_separating {M : ℕ} [NeZero M]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {t : RiemannSurface.MeromorphicFunction (X1 M)} (ht : Transcendental ℂ t)
    [Algebra.IsSeparable ℂ⟮t⟯ (RiemannSurface.MeromorphicFunction (X1 M))] :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)
        ((kaehlerBasisOfSeparating ht).coord () (cuspFormToKaehlerDiff M F)) *
      LaurentSeries.derivative ℂ
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) t) =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) * (qExpansion 1 F : LaurentSeries ℂ) := by
  have hD := (derivativeOfSeparating_smul_D ht (jFuncX1 M)).symm
  have hchain := TauCeti.derivative_algHom_eq_mul_of_D_eq_smul
    (e := Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M)) hD
  have hcoord : (kaehlerBasisOfSeparating ht).coord () (cuspFormToKaehlerDiff M F) =
      cuspFormQuotientJ M F * derivativeOfSeparating ht (jFuncX1 M) := by
    simp [cuspFormToKaehlerDiff, _root_.map_smul, smul_eq_mul]
  rw [hcoord, map_mul, mul_assoc, ← hchain, qExpansion_cuspFormToRegularDiff]

/-! #### Regularity of $\omega_F$ at Every Place of $\mathcal{M}(X_1(M)) / \mathbb{C}$ -/

private lemma placeEquivX1_restrict_eq {M : ℕ} (hM : 5 ≤ M) [NeZero M] (x : X1 M) :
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

private lemma weilDifferentialOrder_dj_formula {M : ℕ} (hM : 5 ≤ M) [NeZero M]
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

private lemma ord_spherePlace_X_sub_C (c : ℂ) :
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

private lemma ord_spherePlace_infty_X :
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

private lemma meromorphicOrderAt_comp_ofComplex_ne_top {g : ℍ → ℂ} (hg : MDiff g)
    (hg0 : g ≠ 0) (z : ℍ) : meromorphicOrderAt (g ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦ by
  have hacc : AccPt (z : ℂ) (Filter.principal {w : ℂ | 0 < w.im ∧ (g ∘ ofComplex) w = 0}) :=
    accPt_iff_frequently_nhdsNE.mpr <|
      ((meromorphicOrderAt_eq_top_iff.mp ht).frequently.and_eventually
        (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).mono
        fun _ hw ↦ ⟨hw.2, hw.1⟩
  exact TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex hg hg0 z.im_pos hacc

private lemma orderOfVanishingAt_eq_meromorphicOrderAt {g : ℍ → ℂ} (hg : MDiff g) (hg0 : g ≠ 0)
    (z : ℍ) : ((TauCeti.orderOfVanishingAt g z : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (g ∘ ofComplex) (z : ℂ) := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (meromorphicOrderAt_comp_ofComplex_ne_top hg hg0 z)
  rw [TauCeti.orderOfVanishingAt_def, ← ha, WithTop.untop₀_coe]

private lemma orderOfVanishingAt_nonneg_of_mdiff {g : ℍ → ℂ} (hg : MDiff g) (z : ℍ) :
    0 ≤ TauCeti.orderOfVanishingAt g z := by
  rw [TauCeti.orderOfVanishingAt_def]
  have hm := (UpperHalfPlane.analyticAt_comp_ofComplex hg z.im_pos).meromorphicOrderAt_nonneg
  cases h : meromorphicOrderAt (g ∘ ofComplex) (z : ℂ) using WithTop.recTopCoe with
  | top => simp
  | coe n => rw [h] at hm; simpa using WithTop.coe_nonneg.mp hm

private lemma orderOfVanishingAt_eq_zero_of_ne_zero {g : ℍ → ℂ} (hg : MDiff g) {z : ℍ}
    (hz : g z ≠ 0) : TauCeti.orderOfVanishingAt g z = 0 := by
  rw [TauCeti.orderOfVanishingAt_def]
  have han := UpperHalfPlane.analyticAt_comp_ofComplex hg z.im_pos
  rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (by
    simpa [Function.comp_apply, ofComplex_apply] using hz)]
  rfl

private lemma orderOfVanishingAt_pos_of_eq_zero {g : ℍ → ℂ} (hg : MDiff g) (hg0 : g ≠ 0)
    {z : ℍ} (hz : g z = 0) : 1 ≤ TauCeti.orderOfVanishingAt g z := by
  have hnn := orderOfVanishingAt_nonneg_of_mdiff hg z
  have hne : TauCeti.orderOfVanishingAt g z ≠ 0 := by
    have han := UpperHalfPlane.analyticAt_comp_ofComplex hg z.im_pos
    have hnt : analyticOrderAt (g ∘ ofComplex) (z : ℂ) ≠ ⊤ := fun ht ↦
      meromorphicOrderAt_comp_ofComplex_ne_top hg hg0 z (by rw [han.meromorphicOrderAt_eq, ht]; rfl)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
    have hn0 : n ≠ 0 := fun h0 ↦
      (han.analyticOrderAt_eq_zero.mp (hn.symm.trans (by simp [h0])))
        (by simpa [Function.comp_apply, ofComplex_apply] using hz)
    rw [TauCeti.orderOfVanishingAt_def, han.meromorphicOrderAt_eq, ← hn]; simpa using hn0
  omega

private lemma order_cuspFormQuotientJ_ofQuotient {M : ℕ} (hM : 5 ≤ M) [NeZero M]
    {F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2} (hF : F ≠ 0) (z : ℍ) :
    RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk _ z))
        (cuspFormQuotientJ M F) =
      (((TauCeti.orderOfVanishingAt (⇑F) z -
          (2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z +
            TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z)) : ℤ) : WithTop ℤ) := by
  have hFne : (⇑F : ℍ → ℂ) ≠ 0 := DFunLike.coe_injective.ne hF
  have hE4ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
  have hE6ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
  have hg_ne : cuspFormQuotientJ M F ≠ 0 :=
    (cuspFormQuotientJ_injective M).ne_iff' (map_zero _) |>.mpr hF
  have hstab1 : Nat.card (stabilizer ((Gamma1 M).map sl2zToPSL2R) z) = 1 := by
    rw [TauCeti.stabilizer_Gamma1_map_eq_bot (by omega : 4 ≤ M) z]; simp
  rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div
      (cuspFormQuotientJ_eventuallyEq M F) hg_ne z, hstab1, Nat.cast_one, Int.ediv_one]
  have hF_m :=
    (UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo F) z.im_pos).meromorphicAt
  have hΔ_an := UpperHalfPlane.analyticAt_comp_ofComplex
    (ModularFormClass.holo CuspForm.discriminant) z.im_pos
  have hE4_m := (UpperHalfPlane.analyticAt_comp_ofComplex
    (ModularFormClass.holo ModularForm.E₄) z.im_pos).meromorphicAt
  have hE6_m := (UpperHalfPlane.analyticAt_comp_ofComplex
    (ModularFormClass.holo ModularForm.E₆) z.im_pos).meromorphicAt
  have hΔ0 : meromorphicOrderAt (⇑CuspForm.discriminant ∘ ofComplex) (z : ℂ) = 0 := by
    rw [hΔ_an.meromorphicOrderAt_eq, hΔ_an.analyticOrderAt_eq_zero.mpr (by
      simpa [Function.comp_apply, ofComplex_apply, CuspForm.coe_discriminant] using
        ModularForm.discriminant_ne_zero z)]
    rfl
  have hfn : ((fun w : ℍ ↦ -(F w * ModularForm.discriminant w) /
      (ModularForm.E₄ w ^ 2 * ModularForm.E₆ w)) ∘ ofComplex) =
      (-(⇑F ∘ ofComplex * ⇑CuspForm.discriminant ∘ ofComplex)) *
        ((⇑ModularForm.E₄ ∘ ofComplex * ⇑ModularForm.E₄ ∘ ofComplex) *
          ⇑ModularForm.E₆ ∘ ofComplex)⁻¹ := by
    funext w; simp [div_eq_mul_inv, CuspForm.coe_discriminant, sq]
  have hord_q : meromorphicOrderAt ((fun w : ℍ ↦ -(F w * ModularForm.discriminant w) /
      (ModularForm.E₄ w ^ 2 * ModularForm.E₆ w)) ∘ ofComplex) (z : ℂ) =
      (((TauCeti.orderOfVanishingAt (⇑F) z -
          (2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z +
            TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z)) : ℤ) : WithTop ℤ) := by
    rw [hfn, meromorphicOrderAt_mul (hF_m.mul hΔ_an.meromorphicAt).neg
        ((hE4_m.mul hE4_m).mul hE6_m).inv,
      ← meromorphicOrderAt_neg, meromorphicOrderAt_mul hF_m hΔ_an.meromorphicAt, hΔ0, add_zero,
      meromorphicOrderAt_inv, meromorphicOrderAt_mul (hE4_m.mul hE4_m) hE6_m,
      meromorphicOrderAt_mul hE4_m hE4_m,
      ← orderOfVanishingAt_eq_meromorphicOrderAt (ModularFormClass.holo F) hFne z,
      ← orderOfVanishingAt_eq_meromorphicOrderAt (ModularFormClass.holo ModularForm.E₄) hE4ne z,
      ← orderOfVanishingAt_eq_meromorphicOrderAt (ModularFormClass.holo ModularForm.E₆) hE6ne z]
    norm_cast; ring
  rw [TauCeti.orderOfVanishingAt_def, hord_q, WithTop.untop₀_coe]

private lemma order_j_sub_const_ofQuotient {M : ℕ} (hM : 5 ≤ M) [NeZero M] (z : ℍ) :
    RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk _ z)) (jFuncX1 M) =
      ((3 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z : ℤ) : WithTop ℤ) ∧
    RiemannSurface.MeromorphicFunction.order (.ofQuotient (Quotient.mk _ z))
        (jFuncX1 M - algebraMap ℂ _ (1728 : ℂ)) =
      ((2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z : ℤ) : WithTop ℤ) := by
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
  constructor
  · have hev : ∀ z₀ : ℍ, ∀ᶠ w : ℍ in 𝓝[≠] z₀,
        jFuncX1 M (.ofQuotient (Quotient.mk _ w)) =
          ((TauCeti.ModularForm.j w : ℂ) : OnePoint ℂ) := fun _ ↦
      Filter.Eventually.of_forall fun w ↦ by
        rw [jFuncX1_apply, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk]
    rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div hev
        (transcendental_jFuncX1 M).ne_zero z, hstab1, Nat.cast_one, Int.ediv_one]
    have hE4_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₄) z.im_pos).meromorphicAt
    have hE4ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
      TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
    have hfn : (TauCeti.ModularForm.j ∘ ofComplex) =
        (⇑ModularForm.E₄ ∘ ofComplex) ^ 3 * (ModularForm.discriminant ∘ ofComplex)⁻¹ := by
      funext w; simp [TauCeti.ModularForm.j_apply, div_eq_mul_inv]
    have hord_j : meromorphicOrderAt (TauCeti.ModularForm.j ∘ ofComplex) (z : ℂ) =
        ((3 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z : ℤ) : WithTop ℤ) := by
      rw [hfn, meromorphicOrderAt_mul (hE4_m.pow 3) hΔ_an.meromorphicAt.inv,
        meromorphicOrderAt_pow hE4_m, meromorphicOrderAt_inv, hΔ0, neg_zero, add_zero,
        ← orderOfVanishingAt_eq_meromorphicOrderAt (ModularFormClass.holo ModularForm.E₄) hE4ne z]
      change ((3 : ℤ) : WithTop ℤ) * _ = _
      rw [← WithTop.coe_mul]
    rw [TauCeti.orderOfVanishingAt_def, hord_j, WithTop.untop₀_coe]
  · have hj_ne : jFuncX1 M - algebraMap ℂ _ (1728 : ℂ) ≠ 0 := fun h0 ↦
      (transcendental_jFuncX1 M) ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap (1728 : ℂ))
    have hev : ∀ z₀ : ℍ, ∀ᶠ w : ℍ in 𝓝[≠] z₀,
        (jFuncX1 M - algebraMap ℂ _ (1728 : ℂ)) (.ofQuotient (Quotient.mk _ w)) =
          ((TauCeti.ModularForm.j w - 1728 : ℂ) : OnePoint ℂ) := fun _ ↦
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
    rw [Subgroup.CompactifiedQuotient.order_ofQuotient_mk_eq_div hev hj_ne z, hstab1,
      Nat.cast_one, Int.ediv_one]
    have hE6_m := (UpperHalfPlane.analyticAt_comp_ofComplex
      (ModularFormClass.holo ModularForm.E₆) z.im_pos).meromorphicAt
    have hE6ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
      TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
    have hfn : ((fun w : ℍ ↦ TauCeti.ModularForm.j w - 1728) ∘ ofComplex) =
        (⇑ModularForm.E₆ ∘ ofComplex) ^ 2 * (ModularForm.discriminant ∘ ofComplex)⁻¹ := by
      funext w; simp [TauCeti.ModularForm.j_sub_1728, div_eq_mul_inv]
    have hord_j : meromorphicOrderAt ((fun w : ℍ ↦ TauCeti.ModularForm.j w - 1728) ∘ ofComplex)
        (z : ℂ) = ((2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z : ℤ) : WithTop ℤ) := by
      rw [hfn, meromorphicOrderAt_mul (hE6_m.pow 2) hΔ_an.meromorphicAt.inv,
        meromorphicOrderAt_pow hE6_m, meromorphicOrderAt_inv, hΔ0, neg_zero, add_zero,
        ← orderOfVanishingAt_eq_meromorphicOrderAt (ModularFormClass.holo ModularForm.E₆) hE6ne z]
      change ((2 : ℤ) : WithTop ℤ) * _ = _
      rw [← WithTop.coe_mul]
    rw [TauCeti.orderOfVanishingAt_def, hord_j, WithTop.untop₀_coe]

private lemma levelOne_apply_smul_eq {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [SlashInvariantFormClass F 𝒮ℒ k] (f : F) (a : SL(2, ℤ)) (τ : ℍ) :
    f (Matrix.SpecialLinearGroup.mapGL ℝ a • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ a) τ ^ k * f τ := by
  let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
  have hdet_gₐ : 0 < (gₐ.det : ℝ) := by simp [gₐ]
  have hs := congrFun (SlashInvariantFormClass.slash_action_eq f gₐ ⟨a, rfl⟩) τ
  rw [ModularForm.slash_apply_of_det_pos k hdet_gₐ] at hs
  have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
  simp only [hdet1, abs_one, Complex.ofReal_one, _root_.one_zpow] at hs
  rw [mul_one] at hs
  change f (gₐ • τ) = denom gₐ τ ^ k * f τ
  rw [← hs, mul_comm, mul_assoc, ← zpow_add₀ (denom_ne_zero gₐ τ)]; simp

private lemma weilDifferentialOrder_cuspFormToRegularDiff_ofQuotient {M : ℕ} (hM : 5 ≤ M)
    [NeZero M] {F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2} (hF : F ≠ 0)
    (z : ℍ) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
    0 ≤ (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord (cuspFormQuotientJ M F) +
      ((-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
          (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff
            (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) +
        ((TauCeti.Place.ramificationIdx (RatFunc ℂ)
          (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) : ℤ) - 1)) := by
  dsimp only
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hg_ne : cuspFormQuotientJ M F ≠ 0 :=
    (cuspFormQuotientJ_injective M).ne_iff' (map_zero _) |>.mpr hF
  have hj_fin : jFuncX1 M ∈ (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).integers := by
    rw [placeEquivX1_apply, integers_placeOfPointX1, jFuncX1_apply, ← Quotient.mk''_eq_mk,
      jGamma1_ofQuotient_mk]
    exact OnePoint.coe_ne_infty _
  rw [(Divisor.coeff_poles_eq_zero_iff (isFunctionField_X1 hM) _ _).mpr hj_fin,
    mul_zero, zero_add]
  have hord_g : (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))).ord
      (cuspFormQuotientJ M F) =
      TauCeti.orderOfVanishingAt (⇑F) z -
        (2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z +
          TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z) := by
    have h1 := order_eq_ord_placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)) hg_ne
    rw [order_cuspFormQuotientJ_ofQuotient hM hF z] at h1
    exact WithTop.coe_inj.mp h1.symm
  rw [hord_g]
  have hF_nonneg := orderOfVanishingAt_nonneg_of_mdiff (ModularFormClass.holo F) z
  have hE4ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₄_I_ne_zero (congrFun h UpperHalfPlane.I)
  have hE6ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    TauCeti.ModularForm.E₆_ρ_ne_zero (congrFun h UpperHalfPlane.ρ)
  by_cases hE4z : ModularForm.E₄ z = 0
  · have hE6z : ModularForm.E₆ z ≠ 0 := fun h6 ↦ by
      have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
      simp [hE4z, h6, ModularForm.discriminant_ne_zero z] at hΔ
    have hordE6 :=
      orderOfVanishingAt_eq_zero_of_ne_zero (ModularFormClass.holo ModularForm.E₆) hE6z
    have hordE4_pos := orderOfVanishingAt_pos_of_eq_zero
      (ModularFormClass.holo ModularForm.E₄) hE4ne hE4z
    have he_eq : (TauCeti.Place.ramificationIdx (RatFunc ℂ)
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) : ℤ) =
        3 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₄) z := by
      have hr := TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ)
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) (RatFunc.X - RatFunc.C 0)
      rw [placeEquivX1_restrict_eq hM, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk,
        (TauCeti.ModularForm.j_eq_zero_iff z).mpr hE4z, ord_spherePlace_X_sub_C 0, mul_one,
        map_sub, map_zero, map_zero, sub_zero, ← jFuncX1_eq_algebraMap_X M] at hr
      have ho := order_eq_ord_placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))
        (transcendental_jFuncX1 M).ne_zero
      rw [(order_j_sub_const_ofQuotient hM z).1] at ho
      have hP := WithTop.coe_inj.mp ho
      rw [← hP, Quotient.mk''_eq_mk] at hr; exact hr.symm
    omega
  · by_cases hE6z : ModularForm.E₆ z = 0
    · have hordE4 :=
        orderOfVanishingAt_eq_zero_of_ne_zero (ModularFormClass.holo ModularForm.E₄) hE4z
      have hordE6_pos := orderOfVanishingAt_pos_of_eq_zero
        (ModularFormClass.holo ModularForm.E₆) hE6ne hE6z
      have he_eq : (TauCeti.Place.ramificationIdx (RatFunc ℂ)
          (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) : ℤ) =
          2 * TauCeti.orderOfVanishingAt (⇑ModularForm.E₆) z := by
        have hr := TauCeti.Place.ord_algebraMap_restrict ℂ (RatFunc ℂ)
          (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z))) (RatFunc.X - RatFunc.C 1728)
        rw [placeEquivX1_restrict_eq hM, ← Quotient.mk''_eq_mk, jGamma1_ofQuotient_mk,
          (TauCeti.ModularForm.j_eq_1728_iff z).mpr hE6z, ord_spherePlace_X_sub_C 1728,
          mul_one, map_sub, ← jFuncX1_eq_algebraMap_X M] at hr
        have hC : algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1 M))
            (RatFunc.C (1728 : ℂ)) = algebraMap ℂ _ (1728 : ℂ) := by
          rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
        rw [hC] at hr
        have hj1728_ne : jFuncX1 M - algebraMap ℂ _ (1728 : ℂ) ≠ 0 := fun h0 ↦
          (transcendental_jFuncX1 M)
            ((sub_eq_zero.mp h0) ▸ isAlgebraic_algebraMap (1728 : ℂ))
        have ho := order_eq_ord_placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)) hj1728_ne
        rw [(order_j_sub_const_ofQuotient hM z).2] at ho
        have hP := WithTop.coe_inj.mp ho
        rw [← hP, Quotient.mk''_eq_mk] at hr; exact hr.symm
      omega
    · have hordE4 :=
        orderOfVanishingAt_eq_zero_of_ne_zero (ModularFormClass.holo ModularForm.E₄) hE4z
      have hordE6 :=
        orderOfVanishingAt_eq_zero_of_ne_zero (ModularFormClass.holo ModularForm.E₆) hE6z
      have he_pos := TauCeti.Place.ramificationIdx_pos (RatFunc ℂ)
        (placeEquivX1 hM (.ofQuotient (Quotient.mk _ z)))
      omega

private lemma weilDifferentialOrder_cuspFormToRegularDiff_ofCusp {M : ℕ} (hM : 5 ≤ M)
    [NeZero M] {F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2} (hF : F ≠ 0)
    (C : ((Gamma1 M).map sl2zToPSL2R).CuspOrbit) :
    let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
    let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
    0 ≤ (placeEquivX1 hM (.ofCusp C)).ord (cuspFormQuotientJ M F) +
      ((-2 : ℤ) * (Divisor.poles (isFunctionField_X1 hM)
          (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff
            (placeEquivX1 hM (.ofCusp C)) +
        ((TauCeti.Place.ramificationIdx (RatFunc ℂ)
          (placeEquivX1 hM (.ofCusp C)) : ℤ) - 1)) := by
  dsimp only
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hg_ne : cuspFormQuotientJ M F ≠ 0 :=
    (cuspFormQuotientJ_injective M).ne_iff' (map_zero _) |>.mpr hF
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  have hc_cusp : ((Gamma1 M).map sl2zToPSL2R).IsCuspPoint (c : OnePoint ℝ) :=
    Subgroup.mem_cuspPoints.mp c.2
  obtain ⟨p, hp⟩ := mem_orbit_iff.mp
    (((Gamma1 M).isCuspPoint_map_sl2zToPSL2R_iff_orbit_infty (c : OnePoint ℝ)).mp hc_cusp)
  obtain ⟨q, hq⟩ := p.2
  induction q using QuotientGroup.induction_on with
  | H a =>
    have hsc : sl2zToPSL2R a⁻¹ • (c : OnePoint ℝ) = ∞ := by
      rw [map_inv, inv_smul_eq_iff, ← psl2zToPSL2R_mk, hq]; exact hp.symm
    obtain ⟨D, hDc, hDσ⟩ := hc_cusp.exists_cuspDatum hsc
    have hDO : D.cuspOrbit = ((Gamma1 M).map sl2zToPSL2R).cuspOrbitMk c :=
      Subtype.ext (by simp [hDc])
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
      rw [placeEquivX1_restrict_eq hM, jGamma1_ofCusp, ord_spherePlace_infty_X,
        ← jFuncX1_eq_algebraMap_X M, hj_ord] at hr
      omega
    have hpole_eq : (Divisor.poles (isFunctionField_X1 hM)
        (Units.mk0 (jFuncX1 M) (transcendental_jFuncX1 M).ne_zero)).coeff
          (placeEquivX1 hM (.ofCusp D.cuspOrbit)) = m := by
      rw [Divisor.coeff_poles]
      change max (-(placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord (jFuncX1 M)) 0 = m
      rw [hj_ord, neg_neg]; omega
    let gₐ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ a
    let Γ' : Subgroup (GL (Fin 2) ℝ) :=
      ConjAct.toConjAct gₐ⁻¹ • ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ))
    let F' : CuspForm Γ' 2 := CuspForm.translate F gₐ
    have hdet_gₐ : 0 < (gₐ.det : ℝ) := by simp [gₐ]
    have hw_per : D.width ∈ Γ'.periods := by
      rw [← Subgroup.mem_detOnePSLImage_upperRightHom_iff, ← D.scaling_mul_generator_mul_inv]
      have hgen_det : (D.generator : PSL(2, ℝ)) ∈
          ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).detOnePSLImage := by
        rw [Subgroup.detOnePSLImage_map_mapGL]; exact D.generator.2
      obtain ⟨γ, hγ, hγp⟩ := Subgroup.mem_detOnePSLImage_iff.mp hgen_det
      have hmem' : gₐ⁻¹ * γ * gₐ ∈ Γ' := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv,
          ConjAct.toConjAct_smul]
        simpa [mul_assoc] using hγ
      refine Subgroup.mem_detOnePSLImage_iff.mpr ⟨gₐ⁻¹ * γ * gₐ, hmem',
        eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_⟩
      rw [UpperHalfPlane.glPosToPSL2R_smul, Subgroup.smul_def, mul_smul, mul_smul, hDσ,
        map_inv, inv_inv, ← hγp, mul_smul, mul_smul, ← map_inv, ← map_inv,
        UpperHalfPlane.sl2zToPSL2R_smul, UpperHalfPlane.glPosToPSL2R_smul,
        UpperHalfPlane.sl2zToPSL2R_smul]
      rfl
    have hperF' : Function.Periodic ((⇑F' : ℍ → ℂ) ∘ ofComplex) D.width := by
      rw [Subgroup.periods, Subgroup.mem_strictPeriods_iff,
        Subgroup.mem_adjoinNegOne_iff] at hw_per
      rcases hw_per with hw1 | hw1
      · exact SlashInvariantFormClass.periodic_comp_ofComplex F'
          (Subgroup.mem_strictPeriods_iff.mpr hw1)
      · refine UpperHalfPlane.periodic_comp_ofComplex fun z ↦ ?_
        have hact := congrFun (SlashInvariantFormClass.slash_action_eq F' _ hw1) z
        have hdet_neg : 0 <
            ((-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ).det : ℝ) := by
          simp [Matrix.GeneralLinearGroup.upperRightHom]
        rw [ModularForm.slash_apply_of_det_pos 2 hdet_neg] at hact
        have hsmul_neg : (-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ) • z =
            D.width +ᵥ z := by
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_smul_of_det_pos hdet_neg]
          simp [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom,
            UpperHalfPlane.coe_vadd]
          ring
        have hden_neg : denom
            (-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ) z = -1 := by
          simp [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom]
        have hdet_val :
            ((-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ).det : ℝ) =
              1 := by
          simp [Matrix.GeneralLinearGroup.upperRightHom]
        rw [hsmul_neg, hden_neg, hdet_val] at hact; simpa using hact
    have hF'_zero : IsZeroAtImInfty (⇑F') := by
      have h2w : 2 * D.width ∈ Γ'.strictPeriods := by
        rw [Subgroup.periods, Subgroup.mem_strictPeriods_iff,
          Subgroup.mem_adjoinNegOne_iff] at hw_per
        rw [Subgroup.mem_strictPeriods_iff]
        have hsq : Matrix.GeneralLinearGroup.upperRightHom (2 * D.width) =
            Matrix.GeneralLinearGroup.upperRightHom D.width *
              Matrix.GeneralLinearGroup.upperRightHom D.width := by
          rw [two_mul, AddChar.map_add_eq_mul]
        rcases hw_per with hw1 | hw1
        · rw [hsq]; exact Γ'.mul_mem hw1 hw1
        · have hneg2 : (-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ) *
              (-(Matrix.GeneralLinearGroup.upperRightHom D.width) : GL (Fin 2) ℝ) =
              Matrix.GeneralLinearGroup.upperRightHom (2 * D.width) := by
            rw [neg_mul_neg, hsq]
          rw [← hneg2]; exact Γ'.mul_mem hw1 hw1
      have : Fact (IsCusp (∞ : OnePoint ℝ) Γ') :=
        ⟨Γ'.isCusp_of_mem_strictPeriods (by linarith [D.width_pos]) h2w⟩
      exact CuspFormClass.zero_at_infty F'
    have hF'_an : AnalyticAt ℂ (cuspFunction D.width (⇑F')) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero D.width_pos hperF' (ModularFormClass.holo F')
        hF'_zero.isBoundedAtImInfty
    have hF'_ord_ge1 : ((1 : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (cuspFunction D.width (⇑F')) 0 := by
      rw [hF'_an.meromorphicOrderAt_eq]
      cases hn : analyticOrderAt (cuspFunction D.width (⇑F')) 0 using ENat.recTopCoe with
      | top => exact le_top
      | coe k =>
        have hk : k ≠ 0 := fun h0 ↦
          (hF'_an.analyticOrderAt_eq_zero.mp (hn.trans (by simp [h0])))
            (hF'_zero.cuspFunction_apply_zero D.width_pos)
        exact WithTop.coe_le_coe.mpr (by omega)
    have hcusp_g : cuspFunction D.width (fun z : ℍ ↦
        (cuspFormQuotientJ M F).finitePart (.ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))
        =ᶠ[𝓝[≠] 0]
        cuspFunction D.width (fun z : ℍ ↦
          -(F' z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) := by
      have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
        ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
          ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
      obtain ⟨B, -, hB⟩ := (atImInfty_basis.eventually_iff).mp hE46_ev
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
          (Real.exp_pos (-2 * Real.pi * max B 1 / D.width)))] with q hq0 hqb
      have hlt_exp : ‖q‖ < Real.exp (-2 * Real.pi * max B 1 / D.width) := mem_ball_zero_iff.mp hqb
      have hlt1 : ‖q‖ < 1 := lt_of_lt_of_le hlt_exp (Real.exp_le_one_iff.mpr (by
        have _h1 : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
        have h2 : (0 : ℝ) ≤ 2 * Real.pi * max B 1 / D.width := by
          have := D.width_pos; positivity
        have h3 : -2 * Real.pi * max B 1 / D.width = -(2 * Real.pi * max B 1 / D.width) := by ring
        linarith))
      let τ : ℍ := ⟨Function.Periodic.invQParam D.width q,
        Function.Periodic.im_invQParam_pos_of_norm_lt_one D.width_pos hlt1 hq0⟩
      have hqτ : Function.Periodic.qParam D.width (τ : ℂ) = q :=
        Function.Periodic.qParam_right_inv D.width_pos.ne' hq0
      rw [← hqτ, norm_qParam_eq_exp D.width τ, Real.exp_lt_exp] at hlt_exp
      have hB_le : B ≤ τ.im := by
        have := (div_lt_div_iff_of_pos_right D.width_pos).mp hlt_exp
        exact le_of_lt (lt_of_le_of_lt (le_max_left B 1) (by nlinarith [Real.pi_pos]))
      obtain ⟨h4, h6⟩ := hB hB_le
      have hsmul : D.scaling⁻¹ • τ = gₐ • τ := by
        rw [hDσ, map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]; rfl
      have hE4a := levelOne_apply_smul_eq ModularForm.E₄ a τ
      have hE6a := levelOne_apply_smul_eq ModularForm.E₆ a τ
      have hΔa : ModularForm.discriminant (gₐ • τ) =
          denom gₐ τ ^ (12 : ℤ) * ModularForm.discriminant τ := by
        simpa [CuspForm.coe_discriminant] using levelOne_apply_smul_eq CuspForm.discriminant a τ
      have hF'τ : F' τ = F (gₐ • τ) * denom gₐ τ ^ (-2 : ℤ) := by
        change (⇑F ∣[(2 : ℤ)] gₐ) τ = _
        rw [ModularForm.slash_apply_of_det_pos 2 hdet_gₐ]
        have hdet1 : (gₐ.det : ℝ) = 1 := by simp [gₐ]
        simp [hdet1]
      have hdne : denom gₐ τ ≠ 0 := denom_ne_zero gₐ τ
      have h4a : ModularForm.E₄ (gₐ • τ) ≠ 0 := by
        rw [hE4a]; exact mul_ne_zero (zpow_ne_zero _ hdne) h4
      have h6a : ModularForm.E₆ (gₐ • τ) ≠ 0 := by
        rw [hE6a]; exact mul_ne_zero (zpow_ne_zero _ hdne) h6
      have hof : (ofComplex (Function.Periodic.invQParam D.width q) : ℍ) = τ :=
        ofComplex_apply_of_im_pos τ.im_pos
      rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
        Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
        Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
      simp only [Function.comp_apply, hof, hsmul]
      refine RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe ?_
      rw [cuspFormQuotientJ_apply_ofQuotient_mk_of_ne_zero M F (gₐ • τ) h4a h6a]
      congr 1; rw [hE4a, hE6a, hΔa, hF'τ]
      have h1 : (denom gₐ τ ^ (4 : ℤ) * ModularForm.E₄ τ) ^ 2 *
          (denom gₐ τ ^ (6 : ℤ) * ModularForm.E₆ τ) =
          denom gₐ τ ^ (14 : ℤ) * (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by
        rw [mul_pow, ← zpow_natCast (denom gₐ τ ^ (4 : ℤ)) 2, ← _root_.zpow_mul]
        calc denom gₐ τ ^ ((4 : ℤ) * (2 : ℕ)) * ModularForm.E₄ τ ^ 2 *
              (denom gₐ τ ^ (6 : ℤ) * ModularForm.E₆ τ)
            = (denom gₐ τ ^ ((4 : ℤ) * (2 : ℕ)) * denom gₐ τ ^ (6 : ℤ)) *
                (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by ring
          _ = denom gₐ τ ^ (14 : ℤ) * (ModularForm.E₄ τ ^ 2 * ModularForm.E₆ τ) := by
              rw [← zpow_add₀ hdne]; norm_num
      have h2 : denom gₐ τ ^ (12 : ℤ) = denom gₐ τ ^ (14 : ℤ) * denom gₐ τ ^ (-2 : ℤ) := by
        rw [← zpow_add₀ hdne]; norm_num
      rw [h1, h2]
      field_simp [hdne, h4, h6]
    have hord_g_ge : (m : ℤ) + 1 ≤
        (placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord (cuspFormQuotientJ M F) := by
      have h1 := order_eq_ord_placeEquivX1 hM (.ofCusp D.cuspOrbit) hg_ne
      rw [← Subgroup.CompactifiedQuotient.orderTop_laurentQExpansion D (cuspFormQuotientJ M F),
        Subgroup.CompactifiedQuotient.laurentQExpansion_apply,
        TauCeti.UpperHalfPlane.laurentQExpansion_congr hcusp_g] at h1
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
      have hnum_an : AnalyticAt ℂ (cuspFunction D.width
          (fun z ↦ -(F' z * ModularForm.discriminant z))) 0 := by
        have hev : cuspFunction D.width (fun z ↦ -(F' z * ModularForm.discriminant z))
            =ᶠ[𝓝[≠] 0] fun q ↦ -(cuspFunction D.width (⇑F') q *
              cuspFunction D.width ModularForm.discriminant q) := by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp only [UpperHalfPlane.cuspFunction,
            Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0, Function.comp_apply]
        exact (hF'_an.mul hΔ_an).neg.congr
          (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hev
            (hF'_an.mul hΔ_an).neg.continuousAt).symm
      have hden_an : AnalyticAt ℂ (cuspFunction D.width
          (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) 0 := by
        have hev : cuspFunction D.width (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)
            =ᶠ[𝓝[≠] 0] fun q ↦ cuspFunction D.width ModularForm.E₄ q ^ 2 *
              cuspFunction D.width ModularForm.E₆ q := by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp only [UpperHalfPlane.cuspFunction,
            Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0, Function.comp_apply]
        exact ((hE4_an.pow 2).mul hE6_an).congr
          (TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt hev
            ((hE4_an.pow 2).mul hE6_an).continuousAt).symm
      have hmero_q : _root_.MeromorphicAt (cuspFunction D.width (fun z ↦
          -(F' z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z))) 0 :=
        TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hnum_an.meromorphicAt
          hden_an.meromorphicAt
      rw [TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmero_q] at h1
      have hord_div_eq : meromorphicOrderAt (cuspFunction D.width (fun z ↦
          -(F' z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z))) 0 =
          meromorphicOrderAt (cuspFunction D.width (⇑F')) 0 +
            meromorphicOrderAt (cuspFunction D.width ModularForm.discriminant) 0 -
            meromorphicOrderAt (cuspFunction D.width
              (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) 0 := by
        have hev : cuspFunction D.width (fun z ↦
            -(F' z * ModularForm.discriminant z) / (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z))
            =ᶠ[𝓝[≠] 0]
            (-(cuspFunction D.width (⇑F') * cuspFunction D.width ModularForm.discriminant)) *
              (cuspFunction D.width (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z))⁻¹ := by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp only [Pi.mul_apply, Pi.neg_apply, Pi.inv_apply, UpperHalfPlane.cuspFunction,
            Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0, Function.comp_apply,
            div_eq_mul_inv]
        rw [meromorphicOrderAt_congr hev,
          meromorphicOrderAt_mul (hF'_an.meromorphicAt.mul hΔ_an.meromorphicAt).neg
            hden_an.meromorphicAt.inv,
          ← meromorphicOrderAt_neg,
          meromorphicOrderAt_mul hF'_an.meromorphicAt hΔ_an.meromorphicAt,
          meromorphicOrderAt_inv, sub_eq_add_neg]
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
      have hord_den0 : meromorphicOrderAt (cuspFunction D.width
          (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)) 0 = 0 := by
        have hval : cuspFunction D.width
            (fun z ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) 0 = 1 := by
          have hper : Function.Periodic ((fun z : ℍ ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) ∘
              ofComplex) D.width := by
            rw [hm_eq]
            have h4p := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
              one_mem_strictPeriods_SL
            have h6p := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
              one_mem_strictPeriods_SL
            intro w; simp only [Function.comp_apply]
            have h4m := h4p.nat_mul m w; have h6m := h6p.nat_mul m w
            simp only [Function.comp_apply, Complex.ofReal_one, mul_one] at h4m h6m
            have hcm : ((m : ℝ) : ℂ) = (m : ℂ) := by simp
            rw [hcm, h4m, h6m]
          have hlim : Tendsto (fun z : ℍ ↦ ModularForm.E₄ z ^ 2 * ModularForm.E₆ z)
              atImInfty (𝓝 1) := by
            simpa using ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).pow 2).mul
              (EisensteinSeries.tendsto_E_atImInfty (k := 6))
          exact tendsto_nhds_unique
            (hden_an.continuousAt.tendsto.comp
              (_root_.UpperHalfPlane.qParam_tendsto_atImInfty D.width_pos))
            (hlim.congr fun z ↦
              (UpperHalfPlane.eq_cuspFunction (f := fun w : ℍ ↦ ModularForm.E₄ w ^ 2 *
                ModularForm.E₆ w) z D.width_pos.ne' hper).symm)
        rw [hden_an.meromorphicOrderAt_eq, hden_an.analyticOrderAt_eq_zero.mpr (by
          rw [hval]; exact one_ne_zero)]
        rfl
      rw [hord_div_eq, hord_Δ, hord_den0, sub_zero] at h1
      have hle : (((m : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
          ((placeEquivX1 hM (.ofCusp D.cuspOrbit)).ord (cuspFormQuotientJ M F) : WithTop ℤ) := by
        rw [← h1]
        calc
          (((m : ℤ) + 1 : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((m : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add, add_comm]
          _ ≤ meromorphicOrderAt (cuspFunction D.width (⇑F')) 0 + ((m : ℤ) : WithTop ℤ) := by
            gcongr
      exact WithTop.coe_le_coe.mp hle
    rw [← hDO, hpole_eq, he_eq]; omega

/-- **Everywhere-nonnegative order of $\omega_F$**: for $M \ge 5$ and every nonzero weight-two
cusp form $F \in S_2(\Gamma_1(M))$, the Weil differential $\omega_F = g_F \, dj$ has nonnegative
order at every place $P$ of $\mathcal{M}(X_1(M)) / \mathbb{C}$. -/
theorem weilDifferentialOrder_cuspFormToRegularDiff_nonneg {M : ℕ} (hM : 5 ≤ M)
    {F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2} (hF : F ≠ 0)
    (P : TauCeti.Place ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :
    0 ≤ weilDifferentialOrder (isFunctionField_X1 hM) (isIntegrallyClosedIn_X1 M)
      (cuspFormToRegularDiff hM F).2
      (by simpa [ne_eq, ZeroMemClass.coe_eq_zero] using
        (cuspFormToRegularDiff_injective hM).ne_iff' (map_zero _) |>.mpr hF) P := by
  have _ : NeZero M := ⟨by omega⟩
  let _ := ModularCurveModel.instAlgebraRatFuncMeromorphicFunctionX1 M
  let _ := ModularCurveModel.instIsScalarTowerComplexRatFuncMeromorphicFunctionX1 M
  have hω_ne : (cuspFormToRegularDiff hM F :
      Module.Dual ℂ ↥(repartitionSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ≠ 0 := by
    simpa [ne_eq, ZeroMemClass.coe_eq_zero] using
      (cuspFormToRegularDiff_injective hM).ne_iff' (map_zero _) |>.mpr hF
  have hmul_eq : (cuspFormToRegularDiff hM F :
      Module.Dual ℂ ↥(repartitionSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) =
      repartitionDualMul (isFunctionField_X1 hM) (cuspFormQuotientJ M F)
        (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).1 :=
    coe_weilDifferentialSpaceMul_apply (isFunctionField_X1 hM) _ _
  rw [weilDifferentialOrder_eq_ord_add_of_eq_repartitionDualMul (isFunctionField_X1 hM)
      (isIntegrallyClosedIn_X1 M) (cuspFormToRegularDiff hM F).2 hω_ne
      (weilDifferentialOfSeparating (isFunctionField_X1 hM) (transcendental_jFuncX1 M)).2
      (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField_X1 hM) (transcendental_jFuncX1 M))
      hmul_eq P,
    weilDifferentialOrder_dj_formula hM P]
  obtain ⟨x, rfl⟩ := (placeEquivX1 hM).surjective P
  cases x with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z => exact weilDifferentialOrder_cuspFormToRegularDiff_ofQuotient hM hF z
  | ofCusp C => exact weilDifferentialOrder_cuspFormToRegularDiff_ofCusp hM hF C

/-- **Regularity of `cuspFormToRegularDiff`**: for $M \ge 5$ and every weight-two cusp form
$F \in S_2(\Gamma_1(M))$, the Weil differential $\omega_F = g_F \, dj$ is everywhere regular
($\omega_F \in \Omega_{\mathcal{M}(X_1(M))}(0)$). -/
theorem isRegular_cuspFormToRegularDiff {M : ℕ} (hM : 5 ≤ M)
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    (cuspFormToRegularDiff hM F :
        Module.Dual ℂ ↥(repartitionSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) := by
  by_cases hF : F = 0
  · subst hF; simp
  · exact (mem_weilDifferentialFiltration_zero_iff_forall_order_nonneg (isFunctionField_X1 hM)
      (isIntegrallyClosedIn_X1 M) (cuspFormToRegularDiff hM F).2
      (by simpa [ne_eq, ZeroMemClass.coe_eq_zero] using
        (cuspFormToRegularDiff_injective hM).ne_iff' (map_zero _) |>.mpr hF)).mpr
      (weilDifferentialOrder_cuspFormToRegularDiff_nonneg hM hF)

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
