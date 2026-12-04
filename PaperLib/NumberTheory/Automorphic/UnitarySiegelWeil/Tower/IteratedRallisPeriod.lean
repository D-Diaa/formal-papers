/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.Automorphic.UnitarySiegelWeil.Tower.IteratedThetaSeesaw

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Step Iterated Rallis Inner Product Formula and Bessel Period Factorization

Building on `PaperLib.NumberTheory.Automorphic.UnitarySiegelWeil.Tower.IteratedThetaSeesaw`, this
module establishes the $m$-step iterated unitary Rallis inner product formula, Parseval--Rallis
Bessel period factorization over the totally definite terminal space $Y_m$, and multi-step theta
lift nonvanishing from a nonvanishing Bessel period — together with complete independence from
auxiliary staircase Hecke characters — under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitaryWeil.IsDoublingPullbackEigenform`: a.e. eigenform condition for the
  Piatetski-Shapiro--Rallis pullback integral operator `pullbackIntegralOp`.
* `PaperLib.UnitaryWeil.TowerDoublingIntegrableUntw`,
  `PaperLib.UnitaryWeil.TowerDoublingIntegrable`: recursive 3-fold seesaw integrability across all
  upward and downward staircase legs.
* `PaperLib.UnitaryWeil.IsTowerDoublingEigenformUntw`,
  `PaperLib.UnitaryWeil.IsTowerDoublingEigenform`: recursive doubling eigenform condition across
  all upward and downward staircase legs.
* `PaperLib.UnitaryWeil.seesawBesselPeriod`: $m$-step seesaw Bessel period
  $\mathcal{B}_D(\varphi, \phi) = \langle \varphi, (\Theta^{(m)}_D)^*(\phi) \rangle_{Y_0}$.
* `PaperLib.UnitaryWeil.IsOrthonormalTerminalFamily`,
  `PaperLib.UnitaryWeil.ExpandsInTerminalFamily`: finite orthonormal expansion on the totally
  definite terminal quotient $Y_m$.

## Main results

* `PaperLib.UnitaryWeil.iteratedRallisInnerProduct_step_induction`: $m$-step inductive Rallis
  inner product identity $\langle \Theta^{(m)}_D(f_1), \Theta^{(m)}_D(f_2) \rangle_{Y_m} =
  \Lambda^{(m)}(D) \langle f_1, f_2 \rangle_{Y_0}$, with `(m + 1)`-step recurrence,
  auxiliary-character independence, and Lapid--Rallis nonnegativity.
* `PaperLib.UnitaryWeil.iteratedThetaSeesaw_period_factorization`: Parseval--Rallis factorization
  $\sum_{r \in s} \mathcal{B}_D(\varphi_1, \Phi_r)\,\overline{\mathcal{B}_D(\varphi_2, \Phi_r)}
  = \Lambda^{(m)}(D) \langle \varphi_1, \varphi_2 \rangle_{Y_0}$.
* `PaperLib.UnitaryWeil.mStep_thetaLift_nonvanishing_of_besselPeriod`: nonvanishing of
  $\Theta^{(m)}_D(\varphi)$, strict positivity of $\|\Theta^{(m)}_D(\varphi)\|_{Y_m}^2$ and
  $\|\varphi\|_{Y_0}^2$, nonvanishing of every step's Rallis factor, and invariance of
  nonvanishing under arbitrary auxiliary unitary staircase character changes.
* Concrete 0-binder 2-step finite (`twoStepFiniteStaircase_rallis_and_period_eval`) and 1-step
  continuous Lebesgue (`oneStepLebesgueStaircase_rallis_eval`) evaluations plus 5 drop-one
  sharpness counterexamples.

## References

* S. S. Kudla and S. Rallis, *A regularized Siegel-Weil formula: the first term identity*,
  Ann. of Math. (2) **140** (1994), no. 1, 1--80, DOI: 10.2307/2118540, MR1289491.
* W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel-Weil formula (the second term identity)
  and the Rallis inner product formula*, Invent. Math. **198** (2014), no. 3, 739--831,
  DOI: 10.1007/s00222-014-0509-0, MR3279536.
* W. T. Gan and A. Ichino, *Formal degrees and local theta correspondence*, Invent. Math. **195**
  (2014), no. 3, 509--672, DOI: 10.1007/s00222-013-0460-5, MR3169755.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. **196**
  (2014), no. 3, 651--732, DOI: 10.1007/s00222-013-0476-x, MR3190603.
* J.-S. Li, *Non-vanishing theorems for the cohomology of certain arithmetic quotients*,
  J. Reine Angew. Math. **428** (1992), 177--217, DOI: 10.1515/crll.1992.428.177, MR1166512.
* A. Ichino, *A regularized Siegel-Weil formula for unitary groups*, Math. Z. **247** (2004),
  no. 2, 241--277, DOI: 10.1007/s00209-003-0580-5, MR2064052.
-/

noncomputable section

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace PaperLib.UnitaryWeil

open UnitaryShimura.SeesawPetersson.ThetaKernelLift
open UnitaryShimura.SeesawPetersson.SeesawReciprocity

universe u

/-! ### 1. Doubling Pullback Eigenforms and Multi-Step Rallis Inner Product Induction -/

/-- A function `f : X → ℂ` is an a.e. doubling pullback eigenform of kernel `E` with eigenvalue `c`
if `(pullbackIntegralOp μX E f) x₂ = c * f x₂` for `μX`-a.e. `x₂`. -/
@[expose] def IsDoublingPullbackEigenform {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (E : X → X → ℂ) (c : ℂ) (f : X → ℂ) : Prop :=
  ∀ᵐ x₂ ∂μX, pullbackIntegralOp μX E f x₂ = c * f x₂

/-- Zero kernel has eigenvalue `0` on every function. -/
@[scoped simp]
theorem isDoublingPullbackEigenform_zero_kernel {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (f : X → ℂ) :
    IsDoublingPullbackEigenform μX 0 0 f := by
  filter_upwards with x₂
  simp [pullbackIntegralOp_zero_kernel]

/-- **Single-Leg Rallis Inner Product Identity**: combines Kudla--Rallis seesaw reciprocity,
regularized Siegel--Weil pullback, nonvanishing Eisenstein normalizer `b ≠ 0`, and the
Piatetski-Shapiro--Rallis doubling eigenform property on one dual-pair leg `(X, Y)`. -/
theorem rallisInnerProduct_single_leg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μX : Measure X) (μY : Measure Y) [SFinite μX] [SFinite μY]
    (θ : X × Y → ℂ) (g₁ g₂ : X → ℂ) (κ L Z b : ℂ) (E : X → X → ℂ)
    (hb : b ≠ 0)
    (hInt : Integrable
      (fun p : (X × X) × Y ↦
        θ (p.1.1, p.2) * starRingEnd ℂ (θ (p.1.2, p.2)) * g₁ p.1.1 * starRingEnd ℂ (g₂ p.1.2))
      ((μX.prod μX).prod μY))
    (hSW : IsSiegelWeilPullback μX μY θ θ κ E)
    (hEig : IsDoublingPullbackEigenform μX E (L * Z / b) g₁) :
    peterssonPairing μY (thetaLift μX θ g₁) (thetaLift μX θ g₂) =
      (κ * L * Z / b) * peterssonPairing μX g₁ g₂ := by
  have hpull :
      peterssonPairing μY (thetaLift μX θ g₁) (thetaLift μX θ g₂) =
        κ * ∫ p : X × X, E p.1 p.2 * g₁ p.1 * starRingEnd ℂ (g₂ p.2) ∂(μX.prod μX) := by
    rw [peterssonPairing_def]
    exact seesaw_siegelWeil_pullback_pairing μX μY θ θ g₁ g₂ κ E hInt hSW
  rcases eq_or_ne κ 0 with rfl | hκ
  · rw [hpull]; simp
  have hIntProd : Integrable
      (fun q : X × X ↦ (κ * E q.1 q.2) * g₁ q.1 * starRingEnd ℂ (g₂ q.2)) (μX.prod μX) := by
    refine (integrable_doubledThetaIntegral_prod μX μY θ θ g₁ g₂ hInt).congr ?_
    filter_upwards [hSW] with q hq; rw [hq]
  have hIntE : Integrable
      (fun q : X × X ↦ E q.1 q.2 * g₁ q.1 * starRingEnd ℂ (g₂ q.2)) (μX.prod μX) := by
    have heq : (fun q : X × X ↦ E q.1 q.2 * g₁ q.1 * starRingEnd ℂ (g₂ q.2)) =
        fun q ↦ κ⁻¹ * ((κ * E q.1 q.2) * g₁ q.1 * starRingEnd ℂ (g₂ q.2)) := by
      ext q; field_simp [hκ]
    rw [heq]; exact hIntProd.const_mul κ⁻¹
  have hFub :
      ∫ p : X × X, E p.1 p.2 * g₁ p.1 * starRingEnd ℂ (g₂ p.2) ∂(μX.prod μX) =
        doublePeterssonPairing μX E g₁ g₂ := by
    rw [integral_prod_symm _ hIntE]
    congr 1; ext x₂; dsimp only; rw [integral_mul_const]; rfl
  have hEigEval : doublePeterssonPairing μX E g₁ g₂ = (L * Z / b) * peterssonPairing μX g₁ g₂ := by
    change (∫ x₂, pullbackIntegralOp μX E g₁ x₂ * starRingEnd ℂ (g₂ x₂) ∂μX) = _
    have hcongr :
        (∫ x₂, pullbackIntegralOp μX E g₁ x₂ * starRingEnd ℂ (g₂ x₂) ∂μX) =
          ∫ x₂, (L * Z / b) * (g₁ x₂ * starRingEnd ℂ (g₂ x₂)) ∂μX := by
      refine integral_congr_ae ?_
      filter_upwards [hEig] with x₂ hx₂; rw [hx₂]; ring
    rw [hcongr, integral_const_mul, ← peterssonPairing_def]
  rw [hpull, hFub, hEigEval]; field_simp [hb]

/-- Recursive 3-fold seesaw integrability across all upward and downward legs of an untwisted
$m$-step staircase. -/
@[expose] def TowerDoublingIntegrableUntw :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m),
      (D.rowSpace 0 → ℂ) → (D.rowSpace 0 → ℂ) → Prop
  | 0, _, _, _ => True
  | _ + 1, D, g₁, g₂ =>
    (let _ := D.rowMeas 0; let _ := D.colMeas 0
     Integrable
       (fun p : (D.rowSpace 0 × D.rowSpace 0) × D.colSpace 0 ↦
         D.upKernel 0 (p.1.1, p.2) * starRingEnd ℂ (D.upKernel 0 (p.1.2, p.2)) *
           g₁ p.1.1 * starRingEnd ℂ (g₂ p.1.2))
       (((D.rowMeasure 0).prod (D.rowMeasure 0)).prod (D.colMeasure 0))) ∧
    (let _ := D.rowMeas 0; let _ := D.colMeas 0; let _ := D.rowMeas (Fin.succ 0)
     Integrable
       (fun p : (D.colSpace 0 × D.colSpace 0) × D.rowSpace (Fin.succ 0) ↦
         D.downKernel 0 (p.1.1, p.2) * starRingEnd ℂ (D.downKernel 0 (p.1.2, p.2)) *
           thetaLift (D.rowMeasure 0) (D.upKernel 0) g₁ p.1.1 *
           starRingEnd ℂ (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₂ p.1.2))
       (((D.colMeasure 0).prod (D.colMeasure 0)).prod (D.rowMeasure (Fin.succ 0)))) ∧
    TowerDoublingIntegrableUntw D.tail
      (D.untwistedStepThetaLift 0 g₁) (D.untwistedStepThetaLift 0 g₂)

/-- Recursive 3-fold seesaw integrability across all steps of a twisted staircase `D` applied to
forms `f₁, f₂` on $Y_0$. -/
@[expose] def TowerDoublingIntegrable {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (f₁ f₂ : D.rowSpace 0 → ℂ) : Prop :=
  TowerDoublingIntegrableUntw D
    (fun y ↦ starRingEnd ℂ (D.rowTwistChar 0 y) * f₁ y)
    (fun y ↦ starRingEnd ℂ (D.rowTwistChar 0 y) * f₂ y)

/-- Recursive doubling pullback eigenform condition across all upward and downward legs of an
untwisted $m$-step staircase. -/
@[expose] def IsTowerDoublingEigenformUntw :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m), (D.rowSpace 0 → ℂ) → Prop
  | 0, _, _ => True
  | _ + 1, D, g₁ =>
    (let _ := D.rowMeas 0
     IsDoublingPullbackEigenform (D.rowMeasure 0) (D.upDoublingKernel 0)
       (D.upGlobalDoublingL 0 * D.upLocalDoublingZeta 0 / D.upNormalizer 0) g₁) ∧
    (let _ := D.rowMeas 0; let _ := D.colMeas 0
     IsDoublingPullbackEigenform (D.colMeasure 0) (D.downDoublingKernel 0)
       (D.downGlobalDoublingL 0 * D.downLocalDoublingZeta 0 / D.downNormalizer 0)
       (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₁)) ∧
    IsTowerDoublingEigenformUntw D.tail (D.untwistedStepThetaLift 0 g₁)

/-- Recursive doubling pullback eigenform condition for a form `f₁` on $Y_0$ along a twisted
staircase `D`. -/
@[expose] def IsTowerDoublingEigenform {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (f₁ : D.rowSpace 0 → ℂ) : Prop :=
  IsTowerDoublingEigenformUntw D (fun y ↦ starRingEnd ℂ (D.rowTwistChar 0 y) * f₁ y)

private lemma towerDoublingIntegrableUntw_withCharacters :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
      (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
      (g₁ g₂ : D.rowSpace 0 → ℂ),
      TowerDoublingIntegrableUntw (D.withCharacters χ' ψ') g₁ g₂ ↔
        TowerDoublingIntegrableUntw D g₁ g₂
  | 0, _, _, _, _, _ => Iff.rfl
  | _ + 1, D, χ', ψ', g₁, g₂ => by
    unfold TowerDoublingIntegrableUntw
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (towerDoublingIntegrableUntw_withCharacters D.tail
        (fun j ↦ χ' j.succ) (fun j ↦ ψ' j.succ)
        (D.untwistedStepThetaLift 0 g₁) (D.untwistedStepThetaLift 0 g₂)))

private lemma isTowerDoublingEigenformUntw_withCharacters :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
      (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
      (g₁ : D.rowSpace 0 → ℂ),
      IsTowerDoublingEigenformUntw (D.withCharacters χ' ψ') g₁ ↔
        IsTowerDoublingEigenformUntw D g₁
  | 0, _, _, _, _ => Iff.rfl
  | _ + 1, D, χ', ψ', g₁ => by
    unfold IsTowerDoublingEigenformUntw
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (isTowerDoublingEigenformUntw_withCharacters D.tail
        (fun j ↦ χ' j.succ) (fun j ↦ ψ' j.succ) (D.untwistedStepThetaLift 0 g₁)))

/-- `TowerDoublingIntegrable` is invariant under replacing all intermediate and column twist
characters when $\chi'_0 = \chi_0$. -/
theorem towerDoublingIntegrable_withCharacters_iff {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hχ0 : χ' 0 = D.rowTwistChar 0) (f₁ f₂ : D.rowSpace 0 → ℂ) :
    TowerDoublingIntegrable (D.withCharacters χ' ψ') f₁ f₂ ↔
      TowerDoublingIntegrable D f₁ f₂ := by
  unfold TowerDoublingIntegrable
  change TowerDoublingIntegrableUntw (D.withCharacters χ' ψ')
      (fun y ↦ starRingEnd ℂ (χ' 0 y) * f₁ y) (fun y ↦ starRingEnd ℂ (χ' 0 y) * f₂ y) ↔ _
  rw [hχ0]
  exact towerDoublingIntegrableUntw_withCharacters D χ' ψ' _ _

/-- `IsTowerDoublingEigenform` is invariant under replacing all intermediate and column twist
characters when $\chi'_0 = \chi_0$. -/
theorem isTowerDoublingEigenform_withCharacters_iff {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hχ0 : χ' 0 = D.rowTwistChar 0) (f₁ : D.rowSpace 0 → ℂ) :
    IsTowerDoublingEigenform (D.withCharacters χ' ψ') f₁ ↔
      IsTowerDoublingEigenform D f₁ := by
  unfold IsTowerDoublingEigenform
  change IsTowerDoublingEigenformUntw (D.withCharacters χ' ψ')
      (fun y ↦ starRingEnd ℂ (χ' 0 y) * f₁ y) ↔ _
  rw [hχ0]
  exact isTowerDoublingEigenformUntw_withCharacters D χ' ψ' _

private lemma iteratedUntwistedRallis_induction :
    ∀ {m : ℕ} {D : UnitarySeesawStaircaseDatum.{u} m}
      (_ : SatisfiesRegularizedSiegelWeil D)
      (g₁ g₂ : D.rowSpace 0 → ℂ)
      (_ : TowerDoublingIntegrableUntw D g₁ g₂)
      (_ : IsTowerDoublingEigenformUntw D g₁),
      D.rowPairing (Fin.last m)
          (iteratedUntwistedThetaLift D g₁) (iteratedUntwistedThetaLift D g₂) =
        D.towerRallisScalar * D.rowPairing 0 g₁ g₂
  | 0, D, _, g₁, g₂, _, _ => by
    rw [towerRallisScalar_zero, one_mul]; rfl
  | k + 1, D, hSW, g₁, g₂, ⟨hIntUp, hIntDn, hIntTail⟩, ⟨hEigUp, hEigDn, hEigTail⟩ => by
    let _ := D.rowMeas 0; let _ := D.colMeas 0; let _ := D.rowMeas (Fin.succ 0)
    have _ := hSW.1 0; have _ := hSW.2.1 0; have _ := hSW.1 (Fin.succ 0)
    have ih := iteratedUntwistedRallis_induction hSW.tail
      (D.untwistedStepThetaLift 0 g₁) (D.untwistedStepThetaLift 0 g₂) hIntTail hEigTail
    have hdn :
        D.rowPairing (Fin.succ 0)
            (D.untwistedStepThetaLift 0 g₁) (D.untwistedStepThetaLift 0 g₂) =
          D.stepRallisDownScalar 0 *
            D.colPairing 0 (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₁)
              (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₂) :=
      rallisInnerProduct_single_leg (D.colMeasure 0) (D.rowMeasure (Fin.succ 0))
        (D.downKernel 0) (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₁)
        (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₂)
        (D.downSiegelWeilConst 0) (D.downGlobalDoublingL 0)
        (D.downLocalDoublingZeta 0) (D.downNormalizer 0) (D.downDoublingKernel 0)
        (hSW.2.2.2.2 0).2 hIntDn (hSW.2.2.2.1 0) hEigDn
    have hup :
        D.colPairing 0 (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₁)
            (thetaLift (D.rowMeasure 0) (D.upKernel 0) g₂) =
          D.stepRallisUpScalar 0 * D.rowPairing 0 g₁ g₂ :=
      rallisInnerProduct_single_leg (D.rowMeasure 0) (D.colMeasure 0)
        (D.upKernel 0) g₁ g₂ (D.upSiegelWeilConst 0) (D.upGlobalDoublingL 0)
        (D.upLocalDoublingZeta 0) (D.upNormalizer 0) (D.upDoublingKernel 0)
        (hSW.2.2.2.2 0).1 hIntUp (hSW.2.2.1 0) hEigUp
    change D.tail.rowPairing (Fin.last k)
        (iteratedUntwistedThetaLift D.tail (D.untwistedStepThetaLift 0 g₁))
        (iteratedUntwistedThetaLift D.tail (D.untwistedStepThetaLift 0 g₂)) = _
    rw [ih, towerRallisScalar_succ]
    change D.tail.towerRallisScalar *
        D.rowPairing (Fin.succ 0)
          (D.untwistedStepThetaLift 0 g₁) (D.untwistedStepThetaLift 0 g₂) = _
    rw [hdn, hup]
    change D.tail.towerRallisScalar *
        (D.stepRallisDownScalar 0 * (D.stepRallisUpScalar 0 * D.rowPairing 0 g₁ g₂)) =
      (D.stepRallisDownScalar 0 * D.stepRallisUpScalar 0) * D.tail.towerRallisScalar *
        D.rowPairing 0 g₁ g₂
    ring

/-- **Multi-Step Iterated Rallis Inner Product Step Induction**:
$\langle \Theta^{(m)}_D(f_1), \Theta^{(m)}_D(f_2) \rangle_{Y_m} = \Lambda^{(m)}(D)
\langle f_1, f_2 \rangle_{Y_0}$. -/
theorem iteratedRallisInnerProduct_step_induction {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (f₁ f₂ : D.rowSpace 0 → ℂ)
    (hInt : TowerDoublingIntegrable D f₁ f₂)
    (hEig : IsTowerDoublingEigenform D f₁) :
    D.rowPairing (Fin.last m) (iteratedThetaLift D f₁) (iteratedThetaLift D f₂) =
      D.towerRallisScalar * D.rowPairing 0 f₁ f₂ := by
  let _ := D.rowMeas (Fin.last m); let _ := D.rowMeas 0
  let g₁ : D.rowSpace 0 → ℂ := fun y ↦ starRingEnd ℂ (D.rowTwistChar 0 y) * f₁ y
  let g₂ : D.rowSpace 0 → ℂ := fun y ↦ starRingEnd ℂ (D.rowTwistChar 0 y) * f₂ y
  have hLHS :
      D.rowPairing (Fin.last m) (iteratedThetaLift D f₁) (iteratedThetaLift D f₂) =
        D.rowPairing (Fin.last m)
          (iteratedUntwistedThetaLift D g₁) (iteratedUntwistedThetaLift D g₂) := by
    change peterssonPairing (D.rowMeasure (Fin.last m)) _ _ =
      peterssonPairing (D.rowMeasure (Fin.last m)) _ _
    rw [peterssonPairing_def, peterssonPairing_def]
    congr 1; ext y
    rw [iteratedThetaLift_eq_twisted_untwisted hU f₁ y,
      iteratedThetaLift_eq_twisted_untwisted hU f₂ y]
    have hχm := hU.star_mul_rowTwistChar (Fin.last m) y
    simp only [map_mul]
    linear_combination
      (iteratedUntwistedThetaLift D g₁ y * starRingEnd ℂ (iteratedUntwistedThetaLift D g₂ y)) * hχm
  have hRHS : D.rowPairing 0 g₁ g₂ = D.rowPairing 0 f₁ f₂ := by
    change peterssonPairing (D.rowMeasure 0) g₁ g₂ = peterssonPairing (D.rowMeasure 0) f₁ f₂
    rw [peterssonPairing_def, peterssonPairing_def]
    congr 1; ext y
    have hχ0 := hU.star_mul_rowTwistChar 0 y
    simp only [g₁, g₂, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination (f₁ y * starRingEnd ℂ (f₂ y)) * hχ0
  rw [hLHS, iteratedUntwistedRallis_induction hSW g₁ g₂ hInt hEig, hRHS]

/-- **One-Step Inductive Recurrence** for `(m + 1)`-step Rallis inner products. -/
theorem iteratedRallisInnerProduct_succ {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} (m + 1)}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (f₁ f₂ : D.rowSpace 0 → ℂ)
    (hInt : TowerDoublingIntegrable D f₁ f₂)
    (hEig : IsTowerDoublingEigenform D f₁) :
    D.rowPairing (Fin.last (m + 1)) (iteratedThetaLift D f₁) (iteratedThetaLift D f₂) =
      D.stepRallisScalar 0 * D.tail.towerRallisScalar * D.rowPairing 0 f₁ f₂ := by
  rw [iteratedRallisInnerProduct_step_induction hU hSW f₁ f₂ hInt hEig, towerRallisScalar_succ]

/-- **Auxiliary-Character Independence of the $m$-Step Rallis Inner Product**. -/
theorem iteratedRallisInnerProduct_withCharacters {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (f₁ f₂ : D.rowSpace 0 → ℂ)
    (hInt : TowerDoublingIntegrable D f₁ f₂)
    (hEig : IsTowerDoublingEigenform D f₁) :
    (D.withCharacters χ' ψ').rowPairing (Fin.last m)
        (iteratedThetaLift (D.withCharacters χ' ψ') f₁)
        (iteratedThetaLift (D.withCharacters χ' ψ') f₂) =
      D.towerRallisScalar * D.rowPairing 0 f₁ f₂ := by
  rw [rowPairing_iteratedThetaLift_withCharacters_eq χ' ψ' hU hU' hχ0 f₁ f₂]
  exact iteratedRallisInnerProduct_step_induction hU hSW f₁ f₂ hInt hEig

/-- **Diagonal Petersson $L^2$-Norm Identity and Lapid--Rallis Nonnegativity**. -/
theorem iteratedRallisNormSq_and_nonneg {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (f : D.rowSpace 0 → ℂ)
    (hInt : TowerDoublingIntegrable D f f)
    (hEig : IsTowerDoublingEigenform D f) :
    (let _ := D.rowMeas (Fin.last m); let _ := D.rowMeas 0
     ∫ y, ‖iteratedThetaLift D f y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) =
       D.towerRallisScalar.re * ∫ y, ‖f y‖ ^ 2 ∂(D.rowMeasure 0)) ∧
    ((let _ := D.rowMeas 0; 0 < ∫ y, ‖f y‖ ^ 2 ∂(D.rowMeasure 0)) →
      D.towerRallisScalar.im = 0 ∧ 0 ≤ D.towerRallisScalar.re) := by
  let _ := D.rowMeas (Fin.last m); let _ := D.rowMeas 0
  have hdiag := iteratedRallisInnerProduct_step_induction hU hSW f f hInt hEig
  have hL : D.rowPairing (Fin.last m) (iteratedThetaLift D f) (iteratedThetaLift D f) =
      ((∫ y, ‖iteratedThetaLift D f y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) : ℝ) : ℂ) :=
    peterssonPairing_self_eq_ofReal_integral_norm_sq (D.rowMeasure (Fin.last m))
      (iteratedThetaLift D f)
  have hR : D.rowPairing 0 f f = ((∫ y, ‖f y‖ ^ 2 ∂(D.rowMeasure 0) : ℝ) : ℂ) :=
    peterssonPairing_self_eq_ofReal_integral_norm_sq (D.rowMeasure 0) f
  rw [hL, hR] at hdiag
  have hre : ∫ y, ‖iteratedThetaLift D f y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) =
      D.towerRallisScalar.re * ∫ y, ‖f y‖ ^ 2 ∂(D.rowMeasure 0) := by
    simpa [Complex.mul_re] using congrArg Complex.re hdiag
  have him : 0 = D.towerRallisScalar.im * ∫ y, ‖f y‖ ^ 2 ∂(D.rowMeasure 0) := by
    simpa [Complex.mul_im] using congrArg Complex.im hdiag
  refine ⟨hre, fun hpos ↦ ⟨?_, ?_⟩⟩
  · rcases mul_eq_zero.mp him.symm with h | h
    · exact h
    · exact absurd h hpos.ne'
  · have hnn : 0 ≤ ∫ y, ‖iteratedThetaLift D f y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hre] at hnn; exact nonneg_of_mul_nonneg_left hnn hpos

/-! ### 2. Seesaw Bessel Periods and Parseval-Rallis Period Factorization -/

/-- The $m$-step seesaw Bessel period $\mathcal{B}_D(\varphi, \phi) =
\langle \varphi, (\Theta^{(m)}_D)^*(\phi) \rangle_{Y_0}$. -/
@[expose] def seesawBesselPeriod {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (φ : D.rowSpace 0 → ℂ) (ϕ : D.rowSpace (Fin.last m) → ℂ) : ℂ :=
  D.rowPairing 0 φ (iteratedDualThetaLift D ϕ)

/-- Vanishing of `seesawBesselPeriod` on the zero source form. -/
@[scoped simp]
theorem seesawBesselPeriod_zero_left {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (ϕ : D.rowSpace (Fin.last m) → ℂ) :
    seesawBesselPeriod D 0 ϕ = 0 := by
  let _ := D.rowMeas 0
  exact peterssonPairing_zero_left (D.rowMeasure 0) (iteratedDualThetaLift D ϕ)

/-- Vanishing of `seesawBesselPeriod` on the zero terminal form. -/
@[scoped simp]
theorem seesawBesselPeriod_zero_right {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (φ : D.rowSpace 0 → ℂ) :
    seesawBesselPeriod D φ 0 = 0 := by
  let _ := D.rowMeas 0
  unfold seesawBesselPeriod
  rw [iteratedDualThetaLift_zero_form]
  exact peterssonPairing_zero_right (D.rowMeasure 0) φ

/-- Transfer of the $m$-step seesaw Bessel period from $Y_0$ to the definite terminal space $Y_m$:
$\mathcal{B}_D(\varphi, \phi) = \langle \Theta^{(m)}_D(\varphi), \phi \rangle_{Y_m}$. -/
theorem seesawBesselPeriod_eq_terminalPairing {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (φ : D.rowSpace 0 → ℂ) (ϕ : D.rowSpace (Fin.last m) → ℂ)
    (hAdj : TowerAdjointIntegrable D φ ϕ) :
    seesawBesselPeriod D φ ϕ = D.rowPairing (Fin.last m) (iteratedThetaLift D φ) ϕ :=
  (iteratedThetaLift_petersson_adjoint hSW.1 hSW.2.1 φ ϕ hAdj).symm

/-- **Auxiliary-Character Independence of Seesaw Bessel Periods**. -/
theorem seesawBesselPeriod_withCharacters_eq {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0)
    (hχm : χ' (Fin.last m) = D.rowTwistChar (Fin.last m))
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (φ : D.rowSpace 0 → ℂ) (ϕ : D.rowSpace (Fin.last m) → ℂ)
    (hAdj : TowerAdjointIntegrable D φ ϕ)
    (hAdj' : TowerAdjointIntegrable (D.withCharacters χ' ψ') φ ϕ) :
    seesawBesselPeriod (D.withCharacters χ' ψ') φ ϕ = seesawBesselPeriod D φ ϕ := by
  rw [seesawBesselPeriod_eq_terminalPairing hSW φ ϕ hAdj,
    seesawBesselPeriod_eq_terminalPairing
      ((SatisfiesRegularizedSiegelWeil.withCharacters χ' ψ').mpr hSW) φ ϕ hAdj',
    iteratedThetaLift_withCharacters_eq χ' ψ' hU hU' hχ0 hχm φ]
  rfl

/-- Standalone predicate asserting that a finite family `Φ` indexed by `s : Finset ι` is
Petersson-orthonormal and pairwise product-integrable on the definite terminal space $Y_m$. -/
@[expose] def IsOrthonormalTerminalFamily {m : ℕ} {ι : Type*} [DecidableEq ι]
    (D : UnitarySeesawStaircaseDatum.{u} m) (s : Finset ι)
    (Φ : ι → D.rowSpace (Fin.last m) → ℂ) : Prop :=
  (∀ r ∈ s, ∀ t ∈ s, D.rowPairing (Fin.last m) (Φ r) (Φ t) = if r = t then 1 else 0) ∧
  (∀ r ∈ s, ∀ t ∈ s,
    let _ := D.rowMeas (Fin.last m)
    Integrable (fun y ↦ Φ r y * starRingEnd ℂ (Φ t y)) (D.rowMeasure (Fin.last m)))

/-- Standalone predicate asserting that `F : Y_m → ℂ` expands as `F y = ∑ r ∈ s, c r * Φ r y`. -/
@[expose] def ExpandsInTerminalFamily {m : ℕ} {ι : Type*}
    (D : UnitarySeesawStaircaseDatum.{u} m) (s : Finset ι)
    (Φ : ι → D.rowSpace (Fin.last m) → ℂ)
    (F : D.rowSpace (Fin.last m) → ℂ) (c : ι → ℂ) : Prop :=
  F = fun y ↦ ∑ r ∈ s, c r * Φ r y

private lemma integrable_finset_sum_complex {Z ι : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Finset ι) (f : ι → Z → ℂ) (hf : ∀ r ∈ s, Integrable (f r) μ) :
    Integrable (fun z ↦ ∑ r ∈ s, f r z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun z ↦ ∑ r ∈ insert a t, f r z) =
        fun z ↦ f a z + ∑ r ∈ t, f r z := by ext z; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma peterssonPairing_finset_sum_left {Z ι : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Finset ι) (h : ι → Z → ℂ) (G : Z → ℂ)
    (hint : ∀ r ∈ s, Integrable (fun z ↦ h r z * starRingEnd ℂ (G z)) μ) :
    peterssonPairing μ (fun z ↦ ∑ r ∈ s, h r z) G = ∑ r ∈ s, peterssonPairing μ (h r) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [peterssonPairing_def]
  | @insert a t ha ih =>
    have ht_int : ∀ r ∈ t, Integrable (fun z ↦ h r z * starRingEnd ℂ (G z)) μ :=
      fun r hr ↦ hint r (Finset.mem_insert_of_mem hr)
    have hsum_int : Integrable (fun z ↦ (∑ r ∈ t, h r z) * starRingEnd ℂ (G z)) μ := by
      simpa only [Finset.sum_mul] using integrable_finset_sum_complex μ t _ ht_int
    have hfun : (fun z ↦ ∑ r ∈ insert a t, h r z) = h a + (fun z ↦ ∑ r ∈ t, h r z) := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun, peterssonPairing_add_left μ (hint a (Finset.mem_insert_self a t)) hsum_int,
      Finset.sum_insert ha, ih ht_int]

private lemma peterssonPairing_finset_sum_right {Z ι : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Finset ι) (F : Z → ℂ) (h : ι → Z → ℂ)
    (hint : ∀ r ∈ s, Integrable (fun z ↦ F z * starRingEnd ℂ (h r z)) μ) :
    peterssonPairing μ F (fun z ↦ ∑ r ∈ s, h r z) = ∑ r ∈ s, peterssonPairing μ F (h r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [peterssonPairing_def]
  | @insert a t ha ih =>
    have ht_int : ∀ r ∈ t, Integrable (fun z ↦ F z * starRingEnd ℂ (h r z)) μ :=
      fun r hr ↦ hint r (Finset.mem_insert_of_mem hr)
    have hsum_int : Integrable (fun z ↦ F z * starRingEnd ℂ (∑ r ∈ t, h r z)) μ := by
      simpa only [map_sum, Finset.mul_sum] using integrable_finset_sum_complex μ t _ ht_int
    have hfun : (fun z ↦ ∑ r ∈ insert a t, h r z) = h a + (fun z ↦ ∑ r ∈ t, h r z) := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun, peterssonPairing_add_right μ (hint a (Finset.mem_insert_self a t)) hsum_int,
      Finset.sum_insert ha, ih ht_int]

/-- **Finite-Dimensional Definite Parseval Identity** on the totally definite terminal space
$Y_m$. -/
theorem terminal_parseval_pairing {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : UnitarySeesawStaircaseDatum.{u} m} {s : Finset ι}
    {Φ : ι → D.rowSpace (Fin.last m) → ℂ}
    {F₁ F₂ : D.rowSpace (Fin.last m) → ℂ} {c₁ c₂ : ι → ℂ}
    (hOrtho : IsOrthonormalTerminalFamily D s Φ)
    (hExp₁ : ExpandsInTerminalFamily D s Φ F₁ c₁)
    (hExp₂ : ExpandsInTerminalFamily D s Φ F₂ c₂) :
    ∑ r ∈ s, D.rowPairing (Fin.last m) F₁ (Φ r) *
        starRingEnd ℂ (D.rowPairing (Fin.last m) F₂ (Φ r)) =
      D.rowPairing (Fin.last m) F₁ F₂ := by
  let _ := D.rowMeas (Fin.last m)
  have hcoeff : ∀ (F : D.rowSpace (Fin.last m) → ℂ) (c : ι → ℂ),
      ExpandsInTerminalFamily D s Φ F c →
      ∀ t ∈ s, D.rowPairing (Fin.last m) F (Φ t) = c t := by
    intro F c hExp t ht
    rw [hExp]
    have hint : ∀ r ∈ s,
        Integrable (fun y ↦ (c r * Φ r y) * starRingEnd ℂ (Φ t y)) (D.rowMeasure (Fin.last m)) := by
      intro r hr
      have heq : (fun y ↦ (c r * Φ r y) * starRingEnd ℂ (Φ t y)) =
          fun y ↦ c r * (Φ r y * starRingEnd ℂ (Φ t y)) := by ext y; ring
      rw [heq]; exact (hOrtho.2 r hr t ht).const_mul (c r)
    change peterssonPairing (D.rowMeasure (Fin.last m)) (fun y ↦ ∑ r ∈ s, c r * Φ r y) (Φ t) = c t
    rw [peterssonPairing_finset_sum_left _ s (fun r y ↦ c r * Φ r y) (Φ t) hint]
    have hterm : ∀ r ∈ s,
        peterssonPairing (D.rowMeasure (Fin.last m)) (fun y ↦ c r * Φ r y) (Φ t) =
          if r = t then c t else 0 := by
      intro r hr; rw [peterssonPairing_const_mul_left]
      have ho : peterssonPairing (D.rowMeasure (Fin.last m)) (Φ r) (Φ t) =
          if r = t then 1 else 0 := hOrtho.1 r hr t ht
      rw [ho]; by_cases hrt : r = t <;> simp [hrt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s t]; simp [ht]
  have hRHS : D.rowPairing (Fin.last m) F₁ F₂ = ∑ r ∈ s, c₁ r * starRingEnd ℂ (c₂ r) := by
    rw [hExp₂]
    have hint : ∀ r ∈ s,
        Integrable (fun y ↦ F₁ y * starRingEnd ℂ (c₂ r * Φ r y)) (D.rowMeasure (Fin.last m)) := by
      intro r hr; rw [hExp₁]
      have heq : (fun y ↦ (∑ t ∈ s, c₁ t * Φ t y) * starRingEnd ℂ (c₂ r * Φ r y)) =
          fun y ↦ ∑ t ∈ s, (c₁ t * starRingEnd ℂ (c₂ r)) * (Φ t y * starRingEnd ℂ (Φ r y)) := by
        ext y; rw [map_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [heq]
      exact integrable_finset_sum_complex _ s _ fun t ht ↦
        (hOrtho.2 t ht r hr).const_mul (c₁ t * starRingEnd ℂ (c₂ r))
    change peterssonPairing (D.rowMeasure (Fin.last m)) F₁ (fun y ↦ ∑ r ∈ s, c₂ r * Φ r y) = _
    rw [peterssonPairing_finset_sum_right _ s F₁ (fun r y ↦ c₂ r * Φ r y) hint]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [peterssonPairing_const_mul_right]
    have hc1 : peterssonPairing (D.rowMeasure (Fin.last m)) F₁ (Φ r) = c₁ r :=
      hcoeff F₁ c₁ hExp₁ r hr
    rw [hc1]; ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hcoeff F₁ c₁ hExp₁ r hr, hcoeff F₂ c₂ hExp₂ r hr]

/-- **Multi-Step Iterated Theta-Seesaw Period Factorization**:
$\sum_{r \in s} \mathcal{B}_D(\varphi_1, \Phi_r)\,\overline{\mathcal{B}_D(\varphi_2, \Phi_r)} =
\Lambda^{(m)}(D) \langle \varphi_1, \varphi_2 \rangle_{Y_0}$. -/
theorem iteratedThetaSeesaw_period_factorization {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : UnitarySeesawStaircaseDatum.{u} m} {s : Finset ι}
    {Φ : ι → D.rowSpace (Fin.last m) → ℂ}
    {φ₁ φ₂ : D.rowSpace 0 → ℂ} {c₁ c₂ : ι → ℂ}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (hInt : TowerDoublingIntegrable D φ₁ φ₂)
    (hEig : IsTowerDoublingEigenform D φ₁)
    (hAdj₁ : ∀ r ∈ s, TowerAdjointIntegrable D φ₁ (Φ r))
    (hAdj₂ : ∀ r ∈ s, TowerAdjointIntegrable D φ₂ (Φ r))
    (hOrtho : IsOrthonormalTerminalFamily D s Φ)
    (hExp₁ : ExpandsInTerminalFamily D s Φ (iteratedThetaLift D φ₁) c₁)
    (hExp₂ : ExpandsInTerminalFamily D s Φ (iteratedThetaLift D φ₂) c₂) :
    ∑ r ∈ s, seesawBesselPeriod D φ₁ (Φ r) * starRingEnd ℂ (seesawBesselPeriod D φ₂ (Φ r)) =
      D.towerRallisScalar * D.rowPairing 0 φ₁ φ₂ := by
  have hsum :
      ∑ r ∈ s, seesawBesselPeriod D φ₁ (Φ r) * starRingEnd ℂ (seesawBesselPeriod D φ₂ (Φ r)) =
        ∑ r ∈ s, D.rowPairing (Fin.last m) (iteratedThetaLift D φ₁) (Φ r) *
          starRingEnd ℂ (D.rowPairing (Fin.last m) (iteratedThetaLift D φ₂) (Φ r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [seesawBesselPeriod_eq_terminalPairing hSW φ₁ (Φ r) (hAdj₁ r hr),
      seesawBesselPeriod_eq_terminalPairing hSW φ₂ (Φ r) (hAdj₂ r hr)]
  rw [hsum, terminal_parseval_pairing hOrtho hExp₁ hExp₂]
  exact iteratedRallisInnerProduct_step_induction hU hSW φ₁ φ₂ hInt hEig

/-- **Auxiliary-Character Independence of Iterated Theta-Seesaw Period Factorization**. -/
theorem iteratedThetaSeesaw_period_factorization_withCharacters {m : ℕ} {ι : Type*} [DecidableEq ι]
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    {s : Finset ι} {Φ : ι → D.rowSpace (Fin.last m) → ℂ}
    {φ₁ φ₂ : D.rowSpace 0 → ℂ} {c₁ c₂ : ι → ℂ}
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0)
    (hχm : χ' (Fin.last m) = D.rowTwistChar (Fin.last m))
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (hInt : TowerDoublingIntegrable D φ₁ φ₂)
    (hEig : IsTowerDoublingEigenform D φ₁)
    (hAdj₁ : ∀ r ∈ s, TowerAdjointIntegrable D φ₁ (Φ r))
    (hAdj₂ : ∀ r ∈ s, TowerAdjointIntegrable D φ₂ (Φ r))
    (hAdj₁' : ∀ r ∈ s, TowerAdjointIntegrable (D.withCharacters χ' ψ') φ₁ (Φ r))
    (hAdj₂' : ∀ r ∈ s, TowerAdjointIntegrable (D.withCharacters χ' ψ') φ₂ (Φ r))
    (hOrtho : IsOrthonormalTerminalFamily D s Φ)
    (hExp₁ : ExpandsInTerminalFamily D s Φ (iteratedThetaLift D φ₁) c₁)
    (hExp₂ : ExpandsInTerminalFamily D s Φ (iteratedThetaLift D φ₂) c₂) :
    ∑ r ∈ s, seesawBesselPeriod (D.withCharacters χ' ψ') φ₁ (Φ r) *
        starRingEnd ℂ (seesawBesselPeriod (D.withCharacters χ' ψ') φ₂ (Φ r)) =
      D.towerRallisScalar * D.rowPairing 0 φ₁ φ₂ := by
  have heq :
      ∑ r ∈ s, seesawBesselPeriod (D.withCharacters χ' ψ') φ₁ (Φ r) *
          starRingEnd ℂ (seesawBesselPeriod (D.withCharacters χ' ψ') φ₂ (Φ r)) =
        ∑ r ∈ s, seesawBesselPeriod D φ₁ (Φ r) * starRingEnd ℂ (seesawBesselPeriod D φ₂ (Φ r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [seesawBesselPeriod_withCharacters_eq χ' ψ' hU hU' hχ0 hχm hSW φ₁ (Φ r)
        (hAdj₁ r hr) (hAdj₁' r hr),
      seesawBesselPeriod_withCharacters_eq χ' ψ' hU hU' hχ0 hχm hSW φ₂ (Φ r)
        (hAdj₂ r hr) (hAdj₂' r hr)]
  rw [heq]
  exact iteratedThetaSeesaw_period_factorization hU hSW hInt hEig hAdj₁ hAdj₂ hOrtho hExp₁ hExp₂

/-! ### 3. Multi-Step Theta-Lift Nonvanishing from a Nonvanishing Bessel Period -/

/-- Cauchy--Schwarz inequality for the Bochner Petersson pairing:
$\|\langle F, G \rangle_\mu\|^2 \le (\int \|F\|^2\,d\mu)(\int \|G\|^2\,d\mu)$. -/
theorem norm_peterssonPairing_sq_le {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (F G : Z → ℂ)
    (hF : Integrable (fun z ↦ ‖F z‖ ^ 2) μ)
    (hG : Integrable (fun z ↦ ‖G z‖ ^ 2) μ)
    (hFG : Integrable (fun z ↦ ‖F z‖ * ‖G z‖) μ) :
    ‖peterssonPairing μ F G‖ ^ 2 ≤ (∫ z, ‖F z‖ ^ 2 ∂μ) * (∫ z, ‖G z‖ ^ 2 ∂μ) := by
  set A : ℝ := ∫ z, ‖F z‖ ^ 2 ∂μ
  set B : ℝ := ∫ z, ‖F z‖ * ‖G z‖ ∂μ
  set C : ℝ := ∫ z, ‖G z‖ ^ 2 ∂μ
  have hnorm_le : ‖peterssonPairing μ F G‖ ≤ B := by
    rw [peterssonPairing_def]
    calc ‖∫ z, F z * starRingEnd ℂ (G z) ∂μ‖ ≤ ∫ z, ‖F z * starRingEnd ℂ (G z)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = B := by congr 1; ext z; rw [norm_mul, Complex.norm_conj]
  have hB_sq : B ^ 2 ≤ A * C := by
    have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := fun t ↦ by
      have hnn : 0 ≤ ∫ z, (t * ‖F z‖ - ‖G z‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun z ↦ (t * ‖F z‖ - ‖G z‖) ^ 2) =
          fun z ↦ (t ^ 2 * ‖F z‖ ^ 2 - 2 * t * (‖F z‖ * ‖G z‖)) + ‖G z‖ ^ 2 := by ext z; ring
      have hsub : Integrable (fun z ↦ t ^ 2 * ‖F z‖ ^ 2 - 2 * t * (‖F z‖ * ‖G z‖)) μ :=
        (hF.const_mul (t ^ 2)).sub (hFG.const_mul (2 * t))
      rw [hexp, integral_add hsub hG, integral_sub (hF.const_mul (t ^ 2)) (hFG.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      linarith
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hA_nn with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have hbad := hquad ((C + 1) / (2 * B))
        rw [← hA0] at hbad
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by field_simp [h2B]; ring
        linarith
      rw [hB0, ← hA0]; norm_num
    · have hdisc := hquad (B / A)
      have hcalc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at hdisc
      have hmul := mul_nonneg hdisc hA_nn
      rw [div_mul_cancel₀ _ hApos.ne'] at hmul; linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hB_sq

private lemma iteratedThetaLift_withCharacters_ne_zero_of_normSq_pos {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m} {φ : D.rowSpace 0 → ℂ}
    (hU : HasUnitaryStaircaseCharacters D)
    (hpos : let _ := D.rowMeas (Fin.last m)
      0 < ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)))
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0) :
    iteratedThetaLift (D.withCharacters χ' ψ') φ ≠ 0 := by
  let _ := D.rowMeas (Fin.last m)
  intro hzero
  have hpair_eq := rowPairing_iteratedThetaLift_withCharacters_eq χ' ψ' hU hU' hχ0 φ φ
  rw [hzero] at hpair_eq
  change peterssonPairing (D.rowMeasure (Fin.last m)) 0 0 =
    peterssonPairing (D.rowMeasure (Fin.last m))
      (iteratedThetaLift D φ) (iteratedThetaLift D φ) at hpair_eq
  rw [peterssonPairing_zero_left, peterssonPairing_self_eq_ofReal_integral_norm_sq] at hpair_eq
  have hre0 := congrArg Complex.re hpair_eq
  simp only [Complex.zero_re, Complex.ofReal_re] at hre0
  linarith

/-- **Multi-Step Theta-Lift Nonvanishing from a Nonvanishing Bessel Period**: a nonvanishing
$m$-step Bessel period $\mathcal{B}_D(\varphi, \phi) \ne 0$ implies $\Theta^{(m)}_D(\varphi) \ne 0$,
strict positivity of $\|\Theta^{(m)}_D(\varphi)\|_{Y_m}^2$ and $\|\varphi\|_{Y_0}^2$, nonvanishing
of $\Lambda^{(m)}(D)$ and every step's Rallis factors, and nonvanishing of
$\Theta^{(m)}_{D(\chi', \psi')}(\varphi)$ for all auxiliary unitary characters with
$\chi'_0 = \chi_0$. -/
theorem mStep_thetaLift_nonvanishing_of_besselPeriod {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    {φ : D.rowSpace 0 → ℂ} {ϕ : D.rowSpace (Fin.last m) → ℂ}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (hAdj : TowerAdjointIntegrable D φ ϕ)
    (hInt : TowerDoublingIntegrable D φ φ)
    (hEig : IsTowerDoublingEigenform D φ)
    (hIntLiftSq :
      let _ := D.rowMeas (Fin.last m)
      Integrable (fun y ↦ ‖iteratedThetaLift D φ y‖ ^ 2) (D.rowMeasure (Fin.last m)))
    (hIntPhiSq :
      let _ := D.rowMeas (Fin.last m)
      Integrable (fun y ↦ ‖ϕ y‖ ^ 2) (D.rowMeasure (Fin.last m)))
    (hIntProd :
      let _ := D.rowMeas (Fin.last m)
      Integrable (fun y ↦ ‖iteratedThetaLift D φ y‖ * ‖ϕ y‖) (D.rowMeasure (Fin.last m)))
    (hBessel : seesawBesselPeriod D φ ϕ ≠ 0) :
    iteratedThetaLift D φ ≠ 0 ∧
    (let _ := D.rowMeas (Fin.last m)
     0 < ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m))) ∧
    D.towerRallisScalar ≠ 0 ∧
    (∀ j : Fin m,
      D.upSiegelWeilConst j ≠ 0 ∧ D.upGlobalDoublingL j ≠ 0 ∧ D.upLocalDoublingZeta j ≠ 0 ∧
      D.downSiegelWeilConst j ≠ 0 ∧ D.downGlobalDoublingL j ≠ 0 ∧ D.downLocalDoublingZeta j ≠ 0) ∧
    (let _ := D.rowMeas 0; 0 < ∫ y, ‖φ y‖ ^ 2 ∂(D.rowMeasure 0)) ∧
    (∀ (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ),
      HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ') →
      χ' 0 = D.rowTwistChar 0 →
      iteratedThetaLift (D.withCharacters χ' ψ') φ ≠ 0) := by
  let _ := D.rowMeas (Fin.last m); let _ := D.rowMeas 0
  have hterm_ne : D.rowPairing (Fin.last m) (iteratedThetaLift D φ) ϕ ≠ 0 := by
    rwa [← seesawBesselPeriod_eq_terminalPairing hSW φ ϕ hAdj]
  have hlift_ne : iteratedThetaLift D φ ≠ 0 := fun h0 ↦ by
    rw [h0] at hterm_ne; exact hterm_ne (peterssonPairing_zero_left (D.rowMeasure (Fin.last m)) ϕ)
  have hprod_pos :
      0 < (∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m))) *
          (∫ y, ‖ϕ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m))) :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hterm_ne))
      (norm_peterssonPairing_sq_le (D.rowMeasure (Fin.last m))
        (iteratedThetaLift D φ) ϕ hIntLiftSq hIntPhiSq hIntProd)
  have hlift_sq_pos : 0 < ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) := by
    have hnn : 0 ≤ ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at hprod_pos; exact absurd hprod_pos (lt_irrefl 0)
    · exact hpos
  have hnorm_eq := (iteratedRallisNormSq_and_nonneg hU hSW φ hInt hEig).1
  have hsrc_sq_pos : 0 < ∫ y, ‖φ y‖ ^ 2 ∂(D.rowMeasure 0) := by
    have hnn : 0 ≤ ∫ y, ‖φ y‖ ^ 2 ∂(D.rowMeasure 0) := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, mul_zero] at hnorm_eq; linarith
    · exact hpos
  have hΛ_ne : D.towerRallisScalar ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re, zero_mul] at hnorm_eq; linarith
  have hfactors : ∀ j : Fin m,
      D.upSiegelWeilConst j ≠ 0 ∧ D.upGlobalDoublingL j ≠ 0 ∧ D.upLocalDoublingZeta j ≠ 0 ∧
      D.downSiegelWeilConst j ≠ 0 ∧ D.downGlobalDoublingL j ≠ 0 ∧
      D.downLocalDoublingZeta j ≠ 0 := by
    intro j
    have hstep_ne : D.stepRallisScalar j ≠ 0 := fun hs0 ↦ hΛ_ne <| by
      change (∏ i : Fin m, D.stepRallisScalar i) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ j) hs0
    have hup_num : D.upSiegelWeilConst j * D.upGlobalDoublingL j * D.upLocalDoublingZeta j ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul hstep_ne)
    have hdn_num :
        D.downSiegelWeilConst j * D.downGlobalDoublingL j * D.downLocalDoublingZeta j ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hstep_ne)
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hup_num),
      right_ne_zero_of_mul (left_ne_zero_of_mul hup_num), right_ne_zero_of_mul hup_num,
      left_ne_zero_of_mul (left_ne_zero_of_mul hdn_num),
      right_ne_zero_of_mul (left_ne_zero_of_mul hdn_num), right_ne_zero_of_mul hdn_num⟩
  exact ⟨hlift_ne, hlift_sq_pos, hΛ_ne, hfactors, hsrc_sq_pos,
    iteratedThetaLift_withCharacters_ne_zero_of_normSq_pos hU hlift_sq_pos⟩

/-- **Converse Rallis Nonvanishing Criterion**: $\|\varphi\|_{Y_0}^2 > 0$ together with
nonvanishing step Rallis factors guarantees $\Theta^{(m)}_D(\varphi) \ne 0$ (independent of
auxiliary characters) and existence of a nonvanishing definite Bessel period. -/
theorem mStep_thetaLift_nonvanishing_of_rallisFactors {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    {φ : D.rowSpace 0 → ℂ}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D)
    (hInt : TowerDoublingIntegrable D φ φ)
    (hEig : IsTowerDoublingEigenform D φ)
    (hSrcPos : let _ := D.rowMeas 0; 0 < ∫ y, ‖φ y‖ ^ 2 ∂(D.rowMeasure 0))
    (hFactors : ∀ j : Fin m,
      D.upSiegelWeilConst j ≠ 0 ∧ D.upGlobalDoublingL j ≠ 0 ∧ D.upLocalDoublingZeta j ≠ 0 ∧
      D.downSiegelWeilConst j ≠ 0 ∧ D.downGlobalDoublingL j ≠ 0 ∧ D.downLocalDoublingZeta j ≠ 0) :
    iteratedThetaLift D φ ≠ 0 ∧
    (let _ := D.rowMeas (Fin.last m)
     0 < ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m))) ∧
    (TowerAdjointIntegrable D φ (iteratedThetaLift D φ) →
      seesawBesselPeriod D φ (iteratedThetaLift D φ) ≠ 0) ∧
    (∀ (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ) (ψ' : ∀ j : Fin m, D.colSpace j → ℂ),
      HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ') →
      χ' 0 = D.rowTwistChar 0 →
      iteratedThetaLift (D.withCharacters χ' ψ') φ ≠ 0) := by
  let _ := D.rowMeas (Fin.last m); let _ := D.rowMeas 0
  have hΛ_ne : D.towerRallisScalar ≠ 0 := by
    change (∏ j : Fin m, D.stepRallisScalar j) ≠ 0
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rcases hFactors j with ⟨h1, h2, h3, h4, h5, h6⟩
    rcases hSW.2.2.2.2 j with ⟨hb1, hb2⟩
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero h4 h5) h6) hb2)
      (div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hb1)
  have hnorm_prop := iteratedRallisNormSq_and_nonneg hU hSW φ hInt hEig
  have ⟨hΛ_im, hΛ_re_nn⟩ := hnorm_prop.2 hSrcPos
  have hΛ_re_pos : 0 < D.towerRallisScalar.re := by
    rcases eq_or_lt_of_le hΛ_re_nn with h0 | hpos
    · exact absurd (Complex.ext h0.symm hΛ_im) hΛ_ne
    · exact hpos
  have hlift_sq_pos : 0 < ∫ y, ‖iteratedThetaLift D φ y‖ ^ 2 ∂(D.rowMeasure (Fin.last m)) := by
    rw [hnorm_prop.1]; exact mul_pos hΛ_re_pos hSrcPos
  have hlift_ne : iteratedThetaLift D φ ≠ 0 := fun h0 ↦ by
    rw [h0] at hlift_sq_pos; simp at hlift_sq_pos
  have hbessel : TowerAdjointIntegrable D φ (iteratedThetaLift D φ) →
      seesawBesselPeriod D φ (iteratedThetaLift D φ) ≠ 0 := by
    intro hAdj h0
    rw [seesawBesselPeriod_eq_terminalPairing hSW φ (iteratedThetaLift D φ) hAdj] at h0
    change peterssonPairing (D.rowMeasure (Fin.last m)) _ _ = 0 at h0
    rw [peterssonPairing_self_eq_ofReal_integral_norm_sq] at h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.ofReal_re, Complex.zero_re] at hre0
    linarith
  exact ⟨hlift_ne, hlift_sq_pos, hbessel,
    iteratedThetaLift_withCharacters_ne_zero_of_normSq_pos hU hlift_sq_pos⟩

/-! ### 4. Concrete 0-Binder Finite and Continuous Lebesgue Ground Realizations -/

private lemma count_fin2_int (h : Fin 2 → ℂ) :
    ∫ x : Fin 2, h x ∂Measure.count = h 0 + h 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [Measure.real]

private lemma fin2_delta_orthonormal :
    IsOrthonormalTerminalFamily twoStepFiniteStaircase Finset.univ
      (fun r y : Fin 2 ↦ if y = r then (1 : ℂ) else 0) := by
  refine ⟨?_, fun _ _ _ _ ↦ Integrable.of_finite⟩
  intro r _ t _
  change peterssonPairing (Measure.count : Measure (Fin 2))
    (fun y : Fin 2 ↦ if y = r then (1 : ℂ) else 0)
    (fun y : Fin 2 ↦ if y = t then (1 : ℂ) else 0) = if r = t then 1 else 0
  rw [peterssonPairing_def, count_fin2_int]
  fin_cases r <;> fin_cases t <;> simp

/-- **0-Binder Ground Evaluation of 2-Step Finite Rallis Formula, Bessel Period Factorization, and
Nonvanishing** on `twoStepFiniteStaircase`. -/
theorem twoStepFiniteStaircase_rallis_and_period_eval :
    let φ : Fin 2 → ℂ := fun y ↦ ((y.val : ℂ) + 1)
    let Φ : Fin 2 → Fin 2 → ℂ := fun r y ↦ if y = r then (1 : ℂ) else 0
    twoStepFiniteStaircase.towerRallisScalar = (390625 : ℂ) ∧
    twoStepFiniteStaircase.rowPairing 0 φ φ = (5 : ℂ) ∧
    twoStepFiniteStaircase.rowPairing (Fin.last 2)
      (iteratedThetaLift twoStepFiniteStaircase φ)
      (iteratedThetaLift twoStepFiniteStaircase φ) = (1953125 : ℂ) ∧
    (∑ r : Fin 2, seesawBesselPeriod twoStepFiniteStaircase φ (Φ r) *
      starRingEnd ℂ (seesawBesselPeriod twoStepFiniteStaircase φ (Φ r))) = (1953125 : ℂ) ∧
    seesawBesselPeriod twoStepFiniteStaircase φ (Φ 0) = (-625 : ℂ) ∧
    seesawBesselPeriod twoStepFiniteStaircase φ (Φ 1) = (-1250 : ℂ) ∧
    iteratedThetaLift twoStepFiniteStaircase φ ≠ 0 := by
  intro φ Φ
  have hEval := twoStepFiniteStaircase_eval
  have hU := hEval.2.1; have hSW := hEval.2.2.1
  have hΛ : twoStepFiniteStaircase.towerRallisScalar = (390625 : ℂ) := by
    rw [towerRallisScalar_succ, towerRallisScalar_succ, towerRallisScalar_zero]
    change ((5 * 5 * 1 / 1) * (5 * 5 * 1 / 1)) *
      (((5 * 5 * 1 / 1) * (5 * 5 * 1 / 1)) * 1) = (390625 : ℂ)
    norm_num
  have hφ_pair : twoStepFiniteStaircase.rowPairing 0 φ φ = (5 : ℂ) := by
    change peterssonPairing (Measure.count : Measure (Fin 2)) φ φ = 5
    rw [peterssonPairing_def, count_fin2_int]
    simp only [φ, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_add, map_one,
      map_zero]; norm_num
  have hInt : TowerDoublingIntegrable twoStepFiniteStaircase φ φ :=
    ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩
  have hEigFun : ∀ (c : ℂ),
      IsDoublingPullbackEigenform (Measure.count : Measure (Fin 2))
        (fun x₁ x₂ : Fin 2 ↦ ((x₁.val : ℂ) + 1) * ((x₂.val : ℂ) + 1)) (5 : ℂ)
        (fun x : Fin 2 ↦ c * ((x.val : ℂ) + 1)) := by
    intro c; filter_upwards with x₂
    change (∫ x₁ : Fin 2, ((x₁.val : ℂ) + 1) * ((x₂.val : ℂ) + 1) *
        (c * ((x₁.val : ℂ) + 1)) ∂Measure.count) = 5 * (c * ((x₂.val : ℂ) + 1))
    rw [count_fin2_int]; simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
  have hlift_poly : ∀ (c : ℂ),
      thetaLift (Measure.count : Measure (Fin 2))
        (fun p : Fin 2 × Fin 2 ↦ ((p.1.val : ℂ) + 1) * ((p.2.val : ℂ) + 1))
        (fun x : Fin 2 ↦ c * ((x.val : ℂ) + 1)) =
      fun y : Fin 2 ↦ (5 * c) * ((y.val : ℂ) + 1) := by
    intro c; ext y; rw [thetaLift_apply, count_fin2_int]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]; ring
  have hEig : IsTowerDoublingEigenform twoStepFiniteStaircase φ := by
    have hg0 : (fun y : Fin 2 ↦ starRingEnd ℂ (twoStepFiniteStaircase.rowTwistChar 0 y) * φ y) =
        fun y : Fin 2 ↦ (1 : ℂ) * ((y.val : ℂ) + 1) := by
      ext y; change starRingEnd ℂ (1 : ℂ) * ((y.val : ℂ) + 1) = _; simp
    have hup0 := by simpa only [mul_one] using hlift_poly 1
    have hstep0 : twoStepFiniteStaircase.untwistedStepThetaLift 0
        (fun y : Fin 2 ↦ (1 : ℂ) * ((y.val : ℂ) + 1)) =
        fun y : Fin 2 ↦ (25 : ℂ) * ((y.val : ℂ) + 1) := by
      change thetaLift (Measure.count : Measure (Fin 2)) _ (thetaLift _ _ _) = _
      rw [hup0]; simpa [show (5 : ℂ) * 5 = 25 by norm_num] using hlift_poly 5
    have hup1 := by simpa [show (5 : ℂ) * 25 = 125 by norm_num] using hlift_poly 25
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · change IsDoublingPullbackEigenform _ _ (5 * 1 / 1) _; rw [hg0]; simpa using hEigFun 1
    · change IsDoublingPullbackEigenform _ _ (5 * 1 / 1) _; rw [hg0, hup0]; simpa using hEigFun 5
    · change IsDoublingPullbackEigenform _ _ (5 * 1 / 1) _
      rw [hg0, hstep0]; simpa using hEigFun 25
    · change IsDoublingPullbackEigenform _ _ (5 * 1 / 1) _
      rw [hg0, hstep0, hup1]; simpa using hEigFun 125
  have hrallis : twoStepFiniteStaircase.rowPairing (Fin.last 2)
      (iteratedThetaLift twoStepFiniteStaircase φ)
      (iteratedThetaLift twoStepFiniteStaircase φ) = (1953125 : ℂ) := by
    rw [iteratedRallisInnerProduct_step_induction hU hSW φ φ hInt hEig, hΛ, hφ_pair]; norm_num
  have hAdj : ∀ r ∈ (Finset.univ : Finset (Fin 2)),
      TowerAdjointIntegrable twoStepFiniteStaircase φ (Φ r) :=
    fun _ _ ↦ ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩
  have hExp : ExpandsInTerminalFamily twoStepFiniteStaircase Finset.univ Φ
      (iteratedThetaLift twoStepFiniteStaircase φ)
      (fun r ↦ iteratedThetaLift twoStepFiniteStaircase φ r) := by
    unfold ExpandsInTerminalFamily; ext y; fin_cases y <;> simp [Φ]
  have hperiod :
      (∑ r : Fin 2, seesawBesselPeriod twoStepFiniteStaircase φ (Φ r) *
        starRingEnd ℂ (seesawBesselPeriod twoStepFiniteStaircase φ (Φ r))) = (1953125 : ℂ) := by
    rw [iteratedThetaSeesaw_period_factorization hU hSW hInt hEig hAdj hAdj
      fin2_delta_orthonormal hExp hExp, hΛ, hφ_pair]; norm_num
  have hB : ∀ r : Fin 2, seesawBesselPeriod twoStepFiniteStaircase φ (Φ r) =
      iteratedThetaLift twoStepFiniteStaircase φ r := fun r ↦ by
    rw [seesawBesselPeriod_eq_terminalPairing hSW φ (Φ r) (hAdj r (Finset.mem_univ r))]
    change peterssonPairing (Measure.count : Measure (Fin 2)) _ (Φ r) = _
    rw [peterssonPairing_def, count_fin2_int]; fin_cases r <;> simp [Φ]
  have hB0 : seesawBesselPeriod twoStepFiniteStaircase φ (Φ 0) = (-625 : ℂ) := by
    rw [hB 0]; exact hEval.2.2.2.2.1
  have hB1 : seesawBesselPeriod twoStepFiniteStaircase φ (Φ 1) = (-1250 : ℂ) := by
    rw [hB 1]; exact hEval.2.2.2.2.2.1
  have hnv := (mStep_thetaLift_nonvanishing_of_besselPeriod hU hSW (hAdj 0 (Finset.mem_univ 0))
    hInt hEig Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (by rw [hB0]; norm_num)).1
  exact ⟨hΛ, hφ_pair, hrallis, hperiod, hB0, hB1, hnv⟩

/-- Explicit 1-step continuous Lebesgue unitary staircase descending from signature $(2, 1)$
($M_0 = 3$) via even column rank $N_0 = 4$ to totally definite $(2, 0)$ ($M_1 = 2$) on
`SeesawReciprocity.unitIntervalMeasure` with kernel `unitIntervalTheta` and continuous non-constant
unitary phase characters $t \mapsto e^{it}$. -/
abbrev oneStepLebesgueStaircase : UnitarySeesawStaircaseDatum.{0} 1 where
  colRank := ![4]
  rowRank := ![3, 2]
  sigPos := ![2, 2]
  sigNeg := ![1, 0]
  rowSpace _ := ℝ
  colSpace _ := ℝ
  rowMeas _ := inferInstance
  colMeas _ := inferInstance
  rowMeasure _ := UnitaryShimura.SeesawPetersson.SeesawReciprocity.unitIntervalMeasure
  colMeasure _ := UnitaryShimura.SeesawPetersson.SeesawReciprocity.unitIntervalMeasure
  upKernel _ := unitIntervalTheta
  downKernel _ := unitIntervalTheta
  rowTwistChar := ![fun _ ↦ (1 : ℂ), fun t ↦ Complex.exp (Complex.I * (t : ℂ))]
  colTwistChar := ![fun t ↦ Complex.exp (Complex.I * (t : ℂ))]
  upSiegelWeilConst _ := (7 / 3 : ℂ)
  downSiegelWeilConst _ := (7 / 3 : ℂ)
  upDoublingKernel _ y₁ y₂ := unitIntervalForm y₁ * starRingEnd ℂ (unitIntervalForm y₂)
  downDoublingKernel _ x₁ x₂ := unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂)
  upLocalDoublingZeta _ := (1 : ℂ)
  downLocalDoublingZeta _ := (1 : ℂ)
  upGlobalDoublingL _ := (7 / 3 : ℂ)
  downGlobalDoublingL _ := (7 / 3 : ℂ)
  upNormalizer _ := (1 : ℂ)
  downNormalizer _ := (1 : ℂ)

private lemma unitIntervalForm_sq_integral :
    ∫ t : ℝ, unitIntervalForm t * unitIntervalForm t ∂
      UnitaryShimura.SeesawPetersson.SeesawReciprocity.unitIntervalMeasure = (7 : ℂ) / 3 := by
  have h0 := seesawThetaLift_unitInterval_eq 0
  rw [seesawThetaLift_def] at h0
  have hval : unitIntervalForm 0 = 1 := by
    change ((0 : ℝ) : ℂ) + 1 = 1; simp
  have hker : ∀ x : ℝ, unitIntervalTheta (x, 0) = unitIntervalForm x := fun x ↦ by
    change unitIntervalForm x * unitIntervalForm 0 = unitIntervalForm x; rw [hval, mul_one]
  simpa [hker, hval] using h0

/-- **0-Binder Continuous Lebesgue Ground Evaluation**: `oneStepLebesgueStaircase` satisfies
Witt-tower step matching, unitary continuous phase characters, regularized Siegel--Weil
($\kappa = 7/3$), and the exact 1-step Rallis identity
$\|\Theta^{(1)}(\mathrm{unitIntervalForm})\|_{Y_1}^2 = 16807/243$. -/
theorem oneStepLebesgueStaircase_rallis_eval :
    SatisfiesWittTowerStepMatching oneStepLebesgueStaircase ∧
    HasUnitaryStaircaseCharacters oneStepLebesgueStaircase ∧
    SatisfiesRegularizedSiegelWeil oneStepLebesgueStaircase ∧
    oneStepLebesgueStaircase.rowPairing (Fin.last 1)
      (iteratedThetaLift oneStepLebesgueStaircase unitIntervalForm)
      (iteratedThetaLift oneStepLebesgueStaircase unitIntervalForm) = (16807 / 243 : ℂ) := by
  let μ := UnitaryShimura.SeesawPetersson.SeesawReciprocity.unitIntervalMeasure
  have hW : SatisfiesWittTowerStepMatching oneStepLebesgueStaircase :=
    ⟨fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide, rfl,
     fun j ↦ by fin_cases j; exact ⟨2, rfl⟩, fun j ↦ by fin_cases j; decide,
     fun j ↦ by fin_cases j; decide, fun j ↦ by fin_cases j; decide⟩
  have hU : HasUnitaryStaircaseCharacters oneStepLebesgueStaircase :=
    ⟨fun j _ ↦ by fin_cases j <;> simp, fun j _ ↦ by fin_cases j; simp⟩
  have hSW : SatisfiesRegularizedSiegelWeil oneStepLebesgueStaircase :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ isSiegelWeilPullback_unitInterval,
      fun _ ↦ isSiegelWeilPullback_unitInterval, fun _ ↦ ⟨one_ne_zero, one_ne_zero⟩⟩
  have hg0 : (fun y : ℝ ↦ starRingEnd ℂ (oneStepLebesgueStaircase.rowTwistChar 0 y) *
      unitIntervalForm y) = unitIntervalForm := by
    ext y; change starRingEnd ℂ (1 : ℂ) * unitIntervalForm y = _; simp
  have hlift0 : thetaLift μ unitIntervalTheta unitIntervalForm =
      fun y : ℝ ↦ ((7 : ℂ) / 3) * unitIntervalForm y := funext seesawThetaLift_unitInterval_eq
  have hInt : TowerDoublingIntegrable oneStepLebesgueStaircase
      unitIntervalForm unitIntervalForm := by
    refine ⟨?_, ?_, trivial⟩
    · rw [hg0]; exact integrable_unitInterval_seesaw
    · rw [hg0, hlift0]
      have hscale :
          (fun p : (ℝ × ℝ) × ℝ ↦ unitIntervalTheta (p.1.1, p.2) *
              starRingEnd ℂ (unitIntervalTheta (p.1.2, p.2)) * (((7 : ℂ) / 3) *
                unitIntervalForm p.1.1) * starRingEnd ℂ (((7 : ℂ) / 3) * unitIntervalForm p.1.2)) =
          fun p ↦ (((7 : ℂ) / 3) * starRingEnd ℂ ((7 : ℂ) / 3)) *
            (unitIntervalTheta (p.1.1, p.2) * starRingEnd ℂ (unitIntervalTheta (p.1.2, p.2)) *
              unitIntervalForm p.1.1 * starRingEnd ℂ (unitIntervalForm p.1.2)) := by
        ext p; simp only [map_mul]; ring
      rw [hscale]; exact integrable_unitInterval_seesaw.const_mul _
  have hconjF : ∀ t : ℝ, starRingEnd ℂ (unitIntervalForm t) = unitIntervalForm t := fun t ↦ by
    change starRingEnd ℂ ((t : ℂ) + 1) = (t : ℂ) + 1; simp
  have hEigBase : ∀ c : ℂ, IsDoublingPullbackEigenform μ
      (fun x₁ x₂ ↦ unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂))
      ((7 : ℂ) / 3) (fun x ↦ c * unitIntervalForm x) := fun c ↦ by
    filter_upwards with x₂
    change (∫ x₁, (unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂)) *
        (c * unitIntervalForm x₁) ∂μ) = _
    have heq : (fun x₁ ↦ (unitIntervalForm x₁ * starRingEnd ℂ (unitIntervalForm x₂)) *
        (c * unitIntervalForm x₁)) =
        fun x₁ ↦ (c * unitIntervalForm x₂) * (unitIntervalForm x₁ * unitIntervalForm x₁) := by
      ext x₁; rw [hconjF x₂]; ring
    rw [heq, integral_const_mul, unitIntervalForm_sq_integral]; ring
  have hEig : IsTowerDoublingEigenform oneStepLebesgueStaircase unitIntervalForm := by
    refine ⟨?_, ?_, trivial⟩
    · change IsDoublingPullbackEigenform μ _ ((7 / 3 : ℂ) * 1 / 1) _
      rw [hg0]; simpa using hEigBase 1
    · change IsDoublingPullbackEigenform μ _ ((7 / 3 : ℂ) * 1 / 1) _
      rw [hg0, hlift0]; simpa using hEigBase (7 / 3)
  have hpair0 : oneStepLebesgueStaircase.rowPairing 0 unitIntervalForm unitIntervalForm =
      (7 / 3 : ℂ) := by
    change peterssonPairing μ unitIntervalForm unitIntervalForm = _
    rw [peterssonPairing_def]; simp_rw [hconjF]; exact unitIntervalForm_sq_integral
  refine ⟨hW, hU, hSW, ?_⟩
  rw [iteratedRallisInnerProduct_step_induction hU hSW unitIntervalForm unitIntervalForm hInt hEig,
    towerRallisScalar_succ, towerRallisScalar_zero, hpair0]
  change (((7 / 3 : ℂ) * (7 / 3) * 1 / 1) * ((7 / 3) * (7 / 3) * 1 / 1) * 1) * (7 / 3) = _
  norm_num

/-! ### 5. Drop-One Sharpness Counterexamples -/

/-- **Drop-One Sharpness (Regularized Siegel--Weil Constant)**: mis-specifying $\kappa_0^\uparrow$
from $5$ to $1$ violates `SatisfiesRegularizedSiegelWeil`, and the Rallis LHS ($1953125$) strictly
disagrees with the RHS ($390625$). -/
theorem not_rallisFormula_without_siegelWeilPullback :
    let D' : UnitarySeesawStaircaseDatum.{0} 2 :=
      { twoStepFiniteStaircase with upSiegelWeilConst := ![1, 5] }
    let φ : Fin 2 → ℂ := fun y ↦ ((y.val : ℂ) + 1)
    ¬ SatisfiesRegularizedSiegelWeil D' ∧
    D'.rowPairing (Fin.last 2) (iteratedThetaLift D' φ) (iteratedThetaLift D' φ) ≠
      D'.towerRallisScalar * D'.rowPairing 0 φ φ := by
  intro D' φ
  have hLHS : D'.rowPairing (Fin.last 2) (iteratedThetaLift D' φ) (iteratedThetaLift D' φ) =
      (1953125 : ℂ) := twoStepFiniteStaircase_rallis_and_period_eval.2.2.1
  have hRHS : D'.towerRallisScalar * D'.rowPairing 0 φ φ = (390625 : ℂ) := by
    have hpair0 : D'.rowPairing 0 φ φ = (5 : ℂ) :=
      twoStepFiniteStaircase_rallis_and_period_eval.2.1
    rw [hpair0, towerRallisScalar_succ, towerRallisScalar_succ, towerRallisScalar_zero]
    change ((5 * 5 * 1 / 1) * (1 * 5 * 1 / 1)) *
      (((5 * 5 * 1 / 1) * (5 * 5 * 1 / 1)) * 1) * 5 = (390625 : ℂ)
    norm_num
  refine ⟨?_, by rw [hLHS, hRHS]; norm_num⟩
  intro hSW'
  have hpt : doubledThetaIntegral (Measure.count : Measure (Fin 2))
      (D'.upKernel 0) (D'.upKernel 0) (0 : Fin 2) (0 : Fin 2) =
      (1 : ℂ) * D'.upDoublingKernel 0 (0 : Fin 2) (0 : Fin 2) := by
    by_contra hbad
    have hzero : (Measure.count.prod Measure.count : Measure (Fin 2 × Fin 2)) {(0, 0)} = 0 :=
      measure_mono_null (fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; exact hbad) (hSW'.2.2.1 0)
    have hpos : (Measure.count.prod Measure.count : Measure (Fin 2 × Fin 2)) {(0, 0)} ≠ 0 := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]; simp
    exact hpos hzero
  rw [doubledThetaIntegral_def, count_fin2_int] at hpt
  simp only [D', Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_mul, map_add,
    map_one, map_zero] at hpt
  norm_num at hpt

/-- **Drop-One Sharpness (Unitarity in Rallis Character Independence)**: replacing
$\psi_0 \equiv -1$ by $\psi_0 \equiv 2$ rescales the 2-step Rallis inner product by $|2|^4 = 16$
($31250000 \ne 1953125$). -/
theorem not_rallisFormula_charIndependent_of_nonUnitary_colChar :
    let D' := twoStepFiniteStaircase.withCharacters
      twoStepFiniteStaircase.rowTwistChar ![fun _ ↦ (2 : ℂ), fun _ ↦ Complex.I]
    let φ : Fin 2 → ℂ := fun y ↦ ((y.val : ℂ) + 1)
    D'.rowPairing (Fin.last 2) (iteratedThetaLift D' φ) (iteratedThetaLift D' φ) ≠
      twoStepFiniteStaircase.rowPairing (Fin.last 2)
        (iteratedThetaLift twoStepFiniteStaircase φ)
        (iteratedThetaLift twoStepFiniteStaircase φ) := by
  intro D' φ
  have hstep0 : D'.stepThetaLift 0 φ =
      (4 : ℂ) • twoStepFiniteStaircase.stepThetaLift 0 φ := by
    have hup : D'.upThetaLift 0 φ = (-2 : ℂ) • twoStepFiniteStaircase.upThetaLift 0 φ := by
      ext x
      change thetaLift (Measure.count : Measure (Fin 2)) (D'.twistedUpKernel 0) φ x =
        (-2 : ℂ) * thetaLift (Measure.count : Measure (Fin 2))
          (twoStepFiniteStaircase.twistedUpKernel 0) φ x
      rw [thetaLift_apply, thetaLift_apply, ← integral_const_mul]
      congr 1; ext y₀
      change starRingEnd ℂ (1 : ℂ) * (2 : ℂ) * _ * _ =
        (-2 : ℂ) * (starRingEnd ℂ (1 : ℂ) * (-1 : ℂ) * _ * _); ring
    ext y
    change thetaLift (Measure.count : Measure (Fin 2)) (D'.twistedDownKernel 0)
        (D'.upThetaLift 0 φ) y =
      (4 : ℂ) * thetaLift (Measure.count : Measure (Fin 2))
        (twoStepFiniteStaircase.twistedDownKernel 0) (twoStepFiniteStaircase.upThetaLift 0 φ) y
    rw [hup, thetaLift_smul, Pi.smul_apply, smul_eq_mul, thetaLift_apply, thetaLift_apply,
      ← integral_const_mul, ← integral_const_mul]
    congr 1; ext x
    change (-2 : ℂ) * (starRingEnd ℂ (2 : ℂ) * Complex.I * _ * _) =
      (4 : ℂ) * (starRingEnd ℂ (-1 : ℂ) * Complex.I * _ * _)
    simp only [map_ofNat, map_neg, map_one]; ring
  have hlift : iteratedThetaLift D' φ = (4 : ℂ) • iteratedThetaLift twoStepFiniteStaircase φ := by
    rw [iteratedThetaLift_succ_eq, hstep0, iteratedThetaLift_succ_eq]
    change thetaLift (Measure.count : Measure (Fin 2))
        (twoStepFiniteStaircase.tail.twistedDownKernel 0)
        (thetaLift (Measure.count : Measure (Fin 2))
          (twoStepFiniteStaircase.tail.twistedUpKernel 0)
          ((4 : ℂ) • twoStepFiniteStaircase.stepThetaLift 0 φ)) =
      (4 : ℂ) • thetaLift (Measure.count : Measure (Fin 2))
        (twoStepFiniteStaircase.tail.twistedDownKernel 0)
        (thetaLift (Measure.count : Measure (Fin 2))
          (twoStepFiniteStaircase.tail.twistedUpKernel 0)
          (twoStepFiniteStaircase.stepThetaLift 0 φ))
    rw [thetaLift_smul, thetaLift_smul]
  rw [hlift]
  change peterssonPairing (Measure.count : Measure (Fin 2)) ((4 : ℂ) • _) ((4 : ℂ) • _) ≠
    peterssonPairing (Measure.count : Measure (Fin 2)) _ _
  rw [peterssonPairing_smul_left, peterssonPairing_smul_right]
  have hr : peterssonPairing (Measure.count : Measure (Fin 2))
      (iteratedThetaLift twoStepFiniteStaircase φ)
      (iteratedThetaLift twoStepFiniteStaircase φ) = (1953125 : ℂ) :=
    twoStepFiniteStaircase_rallis_and_period_eval.2.2.1
  rw [hr]; simp only [map_ofNat]; norm_num

private lemma isDoublingPullbackEigenform_zero_fun {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (E : X → X → ℂ) (c : ℂ) :
    IsDoublingPullbackEigenform μX E c 0 := by
  filter_upwards with x₂; change (∫ x₁, E x₁ x₂ * 0 ∂μX) = c * 0; simp

/-- **Drop-One Sharpness (Nonvanishing Local Doubling Zeta Factor)**: setting $Z_0^\uparrow = 0$
with matching zero step-0 upward kernel and doubling kernel preserves Witt-tower matching,
unitary characters, regularized Siegel--Weil, tower doubling integrability, and the tower
doubling eigenform property, yet kills $\Lambda^{(2)}$, $\Theta^{(2)}(\varphi)$, and every Bessel
period despite $\|\varphi\|_{Y_0}^2 = 5 > 0$. -/
theorem not_nonvanishing_of_zero_localDoublingZeta :
    let D' : UnitarySeesawStaircaseDatum.{0} 2 :=
      { twoStepFiniteStaircase with
          upKernel := ![fun _ ↦ 0, twoStepFiniteStaircase.upKernel 1]
          upDoublingKernel := ![fun _ _ ↦ 0, twoStepFiniteStaircase.upDoublingKernel 1]
          upLocalDoublingZeta := ![0, 1] }
    let φ : Fin 2 → ℂ := fun y ↦ ((y.val : ℂ) + 1)
    SatisfiesWittTowerStepMatching D' ∧
    HasUnitaryStaircaseCharacters D' ∧
    SatisfiesRegularizedSiegelWeil D' ∧
    TowerDoublingIntegrable D' φ φ ∧
    IsTowerDoublingEigenform D' φ ∧
    D'.rowPairing 0 φ φ = (5 : ℂ) ∧
    D'.towerRallisScalar = 0 ∧
    iteratedThetaLift D' φ = 0 ∧
    ∀ ϕ : Fin 2 → ℂ, seesawBesselPeriod D' φ ϕ = 0 := by
  intro D' φ
  have hEval := twoStepFiniteStaircase_eval
  have hW : SatisfiesWittTowerStepMatching D' := hEval.1
  have hU : HasUnitaryStaircaseCharacters D' := hEval.2.1
  have hSW : SatisfiesRegularizedSiegelWeil D' := by
    refine ⟨hEval.2.2.1.1, hEval.2.2.1.2.1, fun j ↦ ?_, hEval.2.2.1.2.2.2.1, hEval.2.2.1.2.2.2.2⟩
    fin_cases j
    · filter_upwards with q
      rw [doubledThetaIntegral_def]
      change (∫ _ : Fin 2, (0 : ℂ) * starRingEnd ℂ 0 ∂Measure.count) = (5 : ℂ) * 0; simp
    · exact hEval.2.2.1.2.2.1 1
  have hInt : TowerDoublingIntegrable D' φ φ :=
    ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩
  have hup0_untw : ∀ g : Fin 2 → ℂ,
      thetaLift (D'.rowMeasure 0) (D'.upKernel 0) g = 0 := fun g ↦ by
    ext x; rw [thetaLift_apply]; change (∫ y : Fin 2, (0 : ℂ) * g y ∂Measure.count) = 0; simp
  have hstep0_untw : ∀ g : Fin 2 → ℂ, D'.untwistedStepThetaLift 0 g = 0 := fun g ↦ by
    change thetaLift (D'.colMeasure 0) (D'.downKernel 0)
      (thetaLift (D'.rowMeasure 0) (D'.upKernel 0) g) = 0
    rw [hup0_untw g, thetaLift_zero]
  have hEig : IsTowerDoublingEigenform D' φ := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · change IsDoublingPullbackEigenform (Measure.count : Measure (Fin 2))
        (0 : Fin 2 → Fin 2 → ℂ) (5 * 0 / 1) _
      rw [show (5 * 0 / 1 : ℂ) = 0 by norm_num]
      exact isDoublingPullbackEigenform_zero_kernel _ _
    · rw [hup0_untw]; exact isDoublingPullbackEigenform_zero_fun _ _ _
    · rw [hstep0_untw]; exact isDoublingPullbackEigenform_zero_fun _ _ _
    · rw [hstep0_untw, thetaLift_zero]; exact isDoublingPullbackEigenform_zero_fun _ _ _
  have hpair0 : D'.rowPairing 0 φ φ = (5 : ℂ) := twoStepFiniteStaircase_rallis_and_period_eval.2.1
  have hΛ0 : D'.towerRallisScalar = 0 := by
    rw [towerRallisScalar_succ]; change ((5 * 5 * 1 / 1) * (5 * 5 * 0 / 1)) * _ = 0; simp
  have hstep0 : D'.stepThetaLift 0 φ = 0 := by
    ext y; rw [stepThetaLift_eq_twisted_untwisted hU 0 φ y, hstep0_untw]; simp
  have hlift0 : iteratedThetaLift D' φ = 0 := by
    rw [iteratedThetaLift_succ_eq, hstep0, iteratedThetaLift_zero_form]
  refine ⟨hW, hU, hSW, hInt, hEig, hpair0, hΛ0, hlift0, fun ϕ ↦ ?_⟩
  rw [seesawBesselPeriod_eq_terminalPairing hSW φ ϕ
    ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩, hlift0]
  exact peterssonPairing_zero_left (Measure.count : Measure (Fin 2)) ϕ

/-- **Drop-One Sharpness (Nonvanishing Bessel Period Hypothesis)**: with the orthogonal eigenform
$\varphi_\perp = (2, -1)$ (eigenvalue $L_0^\uparrow = 0$ on the rank-$1$ doubling kernel of
`twoStepFiniteStaircase`), all remaining hypotheses of
`mStep_thetaLift_nonvanishing_of_besselPeriod` hold with nonzero kernels and
$\|\varphi_\perp\|_{Y_0}^2 = 5 > 0$, yet every Bessel period vanishes and
$\Theta^{(2)}(\varphi_\perp) = 0$. -/
theorem not_nonvanishing_without_besselPeriod :
    let D_orth : UnitarySeesawStaircaseDatum.{0} 2 :=
      { twoStepFiniteStaircase with upGlobalDoublingL := ![0, 5] }
    let φ_orth : Fin 2 → ℂ := ![2, -1]
    SatisfiesWittTowerStepMatching D_orth ∧
    HasUnitaryStaircaseCharacters D_orth ∧
    SatisfiesRegularizedSiegelWeil D_orth ∧
    TowerDoublingIntegrable D_orth φ_orth φ_orth ∧
    IsTowerDoublingEigenform D_orth φ_orth ∧
    (∀ ϕ : Fin 2 → ℂ, TowerAdjointIntegrable D_orth φ_orth ϕ) ∧
    D_orth.rowPairing 0 φ_orth φ_orth = (5 : ℂ) ∧
    (∀ ϕ : Fin 2 → ℂ, seesawBesselPeriod D_orth φ_orth ϕ = 0) ∧
    iteratedThetaLift D_orth φ_orth = 0 := by
  intro D_orth φ_orth
  have hEval := twoStepFiniteStaircase_eval
  have hW : SatisfiesWittTowerStepMatching D_orth := hEval.1
  have hU : HasUnitaryStaircaseCharacters D_orth := hEval.2.1
  have hSW : SatisfiesRegularizedSiegelWeil D_orth := hEval.2.2.1
  have hInt : TowerDoublingIntegrable D_orth φ_orth φ_orth :=
    ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩
  have hAdj : ∀ ϕ : Fin 2 → ℂ, TowerAdjointIntegrable D_orth φ_orth ϕ :=
    fun _ ↦ ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩
  have hpair0 : D_orth.rowPairing 0 φ_orth φ_orth = (5 : ℂ) := by
    change peterssonPairing (Measure.count : Measure (Fin 2)) φ_orth φ_orth = 5
    rw [peterssonPairing_def, count_fin2_int]
    simp only [φ_orth, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_neg, map_one]
    norm_num
  have hup0_untw :
      thetaLift (D_orth.rowMeasure 0) (D_orth.upKernel 0)
        (fun y₀ ↦ starRingEnd ℂ (D_orth.rowTwistChar 0 y₀) * φ_orth y₀) = 0 := by
    ext x; rw [thetaLift_apply, count_fin2_int]
    change (((0 : Fin 2).val : ℂ) + 1) * ((x.val : ℂ) + 1) * (starRingEnd ℂ (1 : ℂ) * φ_orth 0) +
      (((1 : Fin 2).val : ℂ) + 1) * ((x.val : ℂ) + 1) * (starRingEnd ℂ (1 : ℂ) * φ_orth 1) = 0
    simp only [φ_orth, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one]; ring
  have hstep0_untw :
      D_orth.untwistedStepThetaLift 0
        (fun y₀ ↦ starRingEnd ℂ (D_orth.rowTwistChar 0 y₀) * φ_orth y₀) = 0 := by
    change thetaLift (D_orth.colMeasure 0) (D_orth.downKernel 0)
      (thetaLift (D_orth.rowMeasure 0) (D_orth.upKernel 0) _) = 0
    rw [hup0_untw, thetaLift_zero]
  have hEig : IsTowerDoublingEigenform D_orth φ_orth := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · filter_upwards with x₂
      change (∫ x₁ : Fin 2, ((x₁.val : ℂ) + 1) * ((x₂.val : ℂ) + 1) *
          (starRingEnd ℂ (1 : ℂ) * φ_orth x₁) ∂Measure.count) =
        (0 * 1 / 1 : ℂ) * (starRingEnd ℂ (1 : ℂ) * φ_orth x₂)
      rw [count_fin2_int]
      simp only [φ_orth, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_one]; ring
    · rw [hup0_untw]; exact isDoublingPullbackEigenform_zero_fun _ _ _
    · rw [hstep0_untw]; exact isDoublingPullbackEigenform_zero_fun _ _ _
    · rw [hstep0_untw, thetaLift_zero]; exact isDoublingPullbackEigenform_zero_fun _ _ _
  have hstep0 : D_orth.stepThetaLift 0 φ_orth = 0 := by
    ext y
    rw [stepThetaLift_eq_twisted_untwisted hU 0 φ_orth y]
    change D_orth.rowTwistChar (Fin.succ 0) y * D_orth.untwistedStepThetaLift 0
      (fun y₀ ↦ starRingEnd ℂ (D_orth.rowTwistChar 0 y₀) * φ_orth y₀) y = 0
    rw [hstep0_untw]; simp
  have hlift0 : iteratedThetaLift D_orth φ_orth = 0 := by
    rw [iteratedThetaLift_succ_eq, hstep0, iteratedThetaLift_zero_form]
  refine ⟨hW, hU, hSW, hInt, hEig, hAdj, hpair0, fun ϕ ↦ ?_, hlift0⟩
  rw [seesawBesselPeriod_eq_terminalPairing hSW φ_orth ϕ (hAdj ϕ), hlift0]
  exact peterssonPairing_zero_left (Measure.count : Measure (Fin 2)) ϕ

/-- **Drop-One Sharpness (Orthonormality in Period Factorization)**: scaling the terminal basis by
$2$ breaks `IsOrthonormalTerminalFamily` and quadruples the Bessel period sum
($7812500 \ne 1953125$). -/
theorem not_periodFactorization_without_orthonormality :
    let φ : Fin 2 → ℂ := fun y ↦ ((y.val : ℂ) + 1)
    let Ψ : Fin 2 → Fin 2 → ℂ := fun r y ↦ if y = r then (2 : ℂ) else 0
    ¬ IsOrthonormalTerminalFamily twoStepFiniteStaircase Finset.univ Ψ ∧
    (∑ r : Fin 2, seesawBesselPeriod twoStepFiniteStaircase φ (Ψ r) *
      starRingEnd ℂ (seesawBesselPeriod twoStepFiniteStaircase φ (Ψ r))) ≠
      twoStepFiniteStaircase.towerRallisScalar * twoStepFiniteStaircase.rowPairing 0 φ φ := by
  intro φ Ψ
  have hnot_ortho : ¬ IsOrthonormalTerminalFamily twoStepFiniteStaircase Finset.univ Ψ := by
    intro hO; have h00 := hO.1 0 (Finset.mem_univ 0) 0 (Finset.mem_univ 0)
    change peterssonPairing (Measure.count : Measure (Fin 2)) (Ψ 0) (Ψ 0) = 1 at h00
    rw [peterssonPairing_def, count_fin2_int] at h00
    simp only [Ψ, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, map_ofNat, map_zero,
      mul_zero, add_zero] at h00
    norm_num at h00
  have hB : ∀ r : Fin 2, seesawBesselPeriod twoStepFiniteStaircase φ (Ψ r) =
      (2 : ℂ) * iteratedThetaLift twoStepFiniteStaircase φ r := fun r ↦ by
    rw [seesawBesselPeriod_eq_terminalPairing twoStepFiniteStaircase_eval.2.2.1 φ (Ψ r)
      ⟨.of_finite, .of_finite, .of_finite, .of_finite, trivial⟩]
    change peterssonPairing (Measure.count : Measure (Fin 2)) _ (Ψ r) = _
    rw [peterssonPairing_def, count_fin2_int]
    fin_cases r <;> simp [Ψ, map_ofNat, mul_comm]
  refine ⟨hnot_ortho, ?_⟩
  rw [Fin.sum_univ_two, hB 0, hB 1, twoStepFiniteStaircase_eval.2.2.2.2.1,
    twoStepFiniteStaircase_eval.2.2.2.2.2.1, twoStepFiniteStaircase_rallis_and_period_eval.1,
    twoStepFiniteStaircase_rallis_and_period_eval.2.1]
  simp only [map_mul, map_neg, map_ofNat]
  norm_num

end PaperLib.UnitaryWeil

end
