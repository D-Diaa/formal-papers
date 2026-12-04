/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.NumberTheory.UnitaryShimura.SeesawPeterssonPairing.ThetaKernelLift
public import PaperLib.NumberTheory.UnitaryShimura.SeesawPeterssonPairing.SeesawReciprocity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Step Iterated Unitary Theta-Seesaw Staircases

Structural, Witt-tower, and operator-theoretic foundations of $m$-step iterated unitary
theta-seesaw staircases descending from an indefinite Hermitian space $Y_0$ of signature
$(p_0, q_0)$ to a totally definite Hermitian space $Y_m$ of signature $(p_m, 0)$ through $m$
intermediate skew-Hermitian column spaces $X_j$ of even rank $N_j$, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.UnitaryWeil.UnitarySeesawStaircaseDatum`: data-only carrier (zero `Prop` fields) for an
  `m`-step unitary seesaw staircase recording even column ranks $N_j$, row ranks $M_j$, signatures
  $(p_j, q_j)$, quotient measure spaces, upward/downward theta kernels, auxiliary staircase twist
  characters $(\chi_j, \psi_j)$, regularized Siegel-Weil constants, pullback doubling kernels,
  local doubling zeta factors, global doubling $L$-values, and Siegel-Eisenstein normalizers.
* `PaperLib.UnitaryWeil.SatisfiesWittTowerStepMatching`: standalone Witt-tower rank and signature
  descent predicate ($p_j + q_j = M_j$, $p_j > 0$, $q_m = 0$, even $N_j$, $p_{j+1} \le p_j$,
  $q_{j+1} < q_j$, $M_{j+1} \le N_j$, $M_j \le 2 N_j$).
* `PaperLib.UnitaryWeil.HasUnitaryStaircaseCharacters`: standalone unit-circle character predicate.
* `PaperLib.UnitaryWeil.SatisfiesRegularizedSiegelWeil`: standalone regularized Siegel-Weil
  pullback predicate (`IsSiegelWeilPullback`) across all upward and downward staircase legs.
* `PaperLib.UnitaryWeil.iteratedThetaLift`, `PaperLib.UnitaryWeil.iteratedDualThetaLift`:
  $m$-step iterated theta lift and its Petersson adjoint.

## Main results

* `PaperLib.UnitaryWeil.stepThetaLift_petersson_adjoint`: single-step seesaw adjoint transfer.
* `PaperLib.UnitaryWeil.iteratedThetaLift_eq_twisted_untwisted`,
  `PaperLib.UnitaryWeil.iteratedThetaLift_withCharacters_eq`,
  `PaperLib.UnitaryWeil.rowPairing_iteratedThetaLift_withCharacters_eq`: telescoping cancellation
  and independence of auxiliary staircase characters.
* `PaperLib.UnitaryWeil.iteratedThetaLift_petersson_adjoint`: $m$-step tower seesaw adjointness.
* `PaperLib.UnitaryWeil.twistedUpKernel_isSiegelWeilPullback`,
  `PaperLib.UnitaryWeil.twistedDownKernel_isSiegelWeilPullback`: inheritance of regularized
  Siegel-Weil pullbacks by twisted staircase kernels.
* Concrete 0-binder 2-step finite evaluation (`twoStepFiniteStaircase_eval`) and drop-one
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

/-! ### 1. Data-Only Unitary Seesaw Staircase Carrier -/

universe u

/-- Data-only specification of an `m`-step unitary theta-seesaw staircase descending from an
indefinite Hermitian space $Y_0$ to a totally definite Hermitian space $Y_m$ through $m$
intermediate skew-Hermitian column spaces $X_j$ of even rank $N_j$ (zero `Prop` fields). -/
structure UnitarySeesawStaircase (m : ℕ) : Type (u + 1) where
  /-- Column space ranks $N_j$ ($j \in \mathrm{Fin}\, m$). -/
  colRank : Fin m → ℕ
  /-- Row space ranks $M_j$ ($j \in \mathrm{Fin}(m + 1)$). -/
  rowRank : Fin (m + 1) → ℕ
  /-- Positive signature indices $p_j$ of the Hermitian row spaces $Y_j$. -/
  sigPos : Fin (m + 1) → ℕ
  /-- Negative signature indices $q_j$ of the Hermitian row spaces $Y_j$. -/
  sigNeg : Fin (m + 1) → ℕ
  /-- Automorphic quotient spaces modeling $[U(Y_j)]$. -/
  rowSpace : Fin (m + 1) → Type u
  /-- Automorphic quotient spaces modeling $[U(X_j)]$. -/
  colSpace : Fin m → Type u
  /-- Measurable structure on each row quotient $[U(Y_j)]$. -/
  rowMeas : ∀ j : Fin (m + 1), MeasurableSpace (rowSpace j)
  /-- Measurable structure on each column quotient $[U(X_j)]$. -/
  colMeas : ∀ j : Fin m, MeasurableSpace (colSpace j)
  /-- Quotient measure on $[U(Y_j)]$. -/
  rowMeasure : ∀ j : Fin (m + 1), @Measure (rowSpace j) (rowMeas j)
  /-- Quotient measure on $[U(X_j)]$. -/
  colMeasure : ∀ j : Fin m, @Measure (colSpace j) (colMeas j)
  /-- Untwisted upward theta kernels $\theta_j^\uparrow : Y_j \times X_j \to \mathbb{C}$. -/
  upKernel : ∀ j : Fin m, rowSpace j.castSucc × colSpace j → ℂ
  /-- Untwisted downward theta kernels $\theta_j^\downarrow : X_j \times Y_{j+1} \to \mathbb{C}$. -/
  downKernel : ∀ j : Fin m, colSpace j × rowSpace j.succ → ℂ
  /-- Auxiliary staircase splitting characters $\chi_j : Y_j \to \mathbb{C}$. -/
  rowTwistChar : ∀ j : Fin (m + 1), rowSpace j → ℂ
  /-- Auxiliary staircase splitting characters $\psi_j : X_j \to \mathbb{C}$. -/
  colTwistChar : ∀ j : Fin m, colSpace j → ℂ
  /-- Regularized Siegel-Weil constants $\kappa_j^\uparrow$ on upward legs. -/
  upSiegelWeilConst : Fin m → ℂ
  /-- Regularized Siegel-Weil constants $\kappa_j^\downarrow$ on downward legs. -/
  downSiegelWeilConst : Fin m → ℂ
  /-- Pullback Siegel-Eisenstein kernels $E_j^\uparrow : Y_j \to Y_j \to \mathbb{C}$. -/
  upDoublingKernel : ∀ j : Fin m, rowSpace j.castSucc → rowSpace j.castSucc → ℂ
  /-- Pullback Siegel-Eisenstein kernels $E_j^\downarrow : X_j \to X_j \to \mathbb{C}$. -/
  downDoublingKernel : ∀ j : Fin m, colSpace j → colSpace j → ℂ
  /-- Local doubling zeta factors $Z_j^\uparrow$ on upward legs. -/
  upLocalDoublingZeta : Fin m → ℂ
  /-- Local doubling zeta factors $Z_j^\downarrow$ on downward legs. -/
  downLocalDoublingZeta : Fin m → ℂ
  /-- Global partial doubling $L$-values $L_j^\uparrow$ on upward legs. -/
  upGlobalDoublingL : Fin m → ℂ
  /-- Global partial doubling $L$-values $L_j^\downarrow$ on downward legs. -/
  downGlobalDoublingL : Fin m → ℂ
  /-- Siegel-Eisenstein normalizing denominators $b_j^\uparrow$ on upward legs. -/
  upNormalizer : Fin m → ℂ
  /-- Siegel-Eisenstein normalizing denominators $b_j^\downarrow$ on downward legs. -/
  downNormalizer : Fin m → ℂ

/-- Canonical datum alias for `UnitarySeesawStaircase`. -/
abbrev UnitarySeesawStaircaseDatum (m : ℕ) : Type (u + 1) :=
  UnitarySeesawStaircase.{u} m

namespace UnitarySeesawStaircase

/-- Restrict an `(m + 1)`-step staircase datum to its tail of `m` steps starting at rung `1`. -/
abbrev tail {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} (m + 1)) :
    UnitarySeesawStaircaseDatum.{u} m where
  colRank j := D.colRank j.succ
  rowRank j := D.rowRank j.succ
  sigPos j := D.sigPos j.succ
  sigNeg j := D.sigNeg j.succ
  rowSpace j := D.rowSpace j.succ
  colSpace j := D.colSpace j.succ
  rowMeas j := D.rowMeas j.succ
  colMeas j := D.colMeas j.succ
  rowMeasure j := D.rowMeasure j.succ
  colMeasure j := D.colMeasure j.succ
  upKernel j := D.upKernel j.succ
  downKernel j := D.downKernel j.succ
  rowTwistChar j := D.rowTwistChar j.succ
  colTwistChar j := D.colTwistChar j.succ
  upSiegelWeilConst j := D.upSiegelWeilConst j.succ
  downSiegelWeilConst j := D.downSiegelWeilConst j.succ
  upDoublingKernel j := D.upDoublingKernel j.succ
  downDoublingKernel j := D.downDoublingKernel j.succ
  upLocalDoublingZeta j := D.upLocalDoublingZeta j.succ
  downLocalDoublingZeta j := D.downLocalDoublingZeta j.succ
  upGlobalDoublingL j := D.upGlobalDoublingL j.succ
  downGlobalDoublingL j := D.downGlobalDoublingL j.succ
  upNormalizer j := D.upNormalizer j.succ
  downNormalizer j := D.downNormalizer j.succ

/-- Replace the auxiliary row and column splitting characters while keeping all spaces, measures,
untwisted kernels, and doubling factors fixed. -/
abbrev withCharacters {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ) :
    UnitarySeesawStaircaseDatum.{u} m :=
  { D with rowTwistChar := χ', colTwistChar := ψ' }

/-- Archimedean Witt index $\min(p_j, q_j)$ of the $j$-th Hermitian row space $Y_j$. -/
@[expose] def wittIndex {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin (m + 1)) : ℕ :=
  min (D.sigPos j) (D.sigNeg j)

/-- Upward doubling Eisenstein evaluation shift $s_j^\uparrow = (N_j - M_j) / 2$. -/
@[expose] def upDoublingShift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m) : ℚ :=
  ((D.colRank j : ℚ) - (D.rowRank j.castSucc : ℚ)) / 2

/-- Downward doubling Eisenstein evaluation shift $s_j^\downarrow = (M_{j+1} - N_j) / 2$. -/
@[expose] def downDoublingShift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (j : Fin m) : ℚ :=
  ((D.rowRank j.succ : ℚ) - (D.colRank j : ℚ)) / 2

/-- Upward-leg Rallis scalar $\lambda_j^\uparrow = \kappa_j^\uparrow L_j^\uparrow Z_j^\uparrow /
b_j^\uparrow$. -/
@[expose] def stepRallisUpScalar {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (j : Fin m) : ℂ :=
  D.upSiegelWeilConst j * D.upGlobalDoublingL j * D.upLocalDoublingZeta j / D.upNormalizer j

/-- Downward-leg Rallis scalar $\lambda_j^\downarrow = \kappa_j^\downarrow L_j^\downarrow
Z_j^\downarrow / b_j^\downarrow$. -/
@[expose] def stepRallisDownScalar {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (j : Fin m) : ℂ :=
  D.downSiegelWeilConst j * D.downGlobalDoublingL j * D.downLocalDoublingZeta j /
    D.downNormalizer j

/-- Composite Rallis scalar $\lambda_j^{\mathrm{step}} = \lambda_j^\downarrow \lambda_j^\uparrow$
for step $j$. -/
@[expose] def stepRallisScalar {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (j : Fin m) : ℂ :=
  D.stepRallisDownScalar j * D.stepRallisUpScalar j

/-- Total $m$-step tower Rallis scalar $\Lambda^{(m)}(D) = \prod_j \lambda_j^{\mathrm{step}}$. -/
@[expose] def towerRallisScalar {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) : ℂ :=
  ∏ j : Fin m, D.stepRallisScalar j

/-- Petersson Hermitian pairing on the $j$-th row quotient $(Y_j, \mu_j^{\mathrm{row}})$. -/
@[expose] def rowPairing {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin (m + 1))
    (f₁ f₂ : D.rowSpace j → ℂ) : ℂ :=
  @peterssonPairing (D.rowSpace j) (D.rowMeas j) (D.rowMeasure j) f₁ f₂

/-- Petersson Hermitian pairing on the $j$-th column quotient $(X_j, \mu_j^{\mathrm{col}})$. -/
@[expose] def colPairing {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (F₁ F₂ : D.colSpace j → ℂ) : ℂ :=
  @peterssonPairing (D.colSpace j) (D.colMeas j) (D.colMeasure j) F₁ F₂

/-- Twisted upward theta kernel
$\tilde\theta_j^\uparrow(y, x) = \overline{\chi_j(y)}\,\psi_j(x)\,\theta_j^\uparrow(y, x)$. -/
@[expose] def twistedUpKernel {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (p : D.rowSpace j.castSucc × D.colSpace j) : ℂ :=
  starRingEnd ℂ (D.rowTwistChar j.castSucc p.1) * D.colTwistChar j p.2 * D.upKernel j p

/-- Twisted downward theta kernel
$\tilde\theta_j^\downarrow(x, y') = \overline{\psi_j(x)}\,\chi_{j+1}(y')\,\theta_j^\downarrow
(x, y')$. -/
@[expose] def twistedDownKernel {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (p : D.colSpace j × D.rowSpace j.succ) : ℂ :=
  starRingEnd ℂ (D.colTwistChar j p.1) * D.rowTwistChar j.succ p.2 * D.downKernel j p

/-- Twisted upward theta lift $\Theta_j^\uparrow : (Y_j \to \mathbb{C}) \to
(X_j \to \mathbb{C})$. -/
@[expose] def upThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (f : D.rowSpace j.castSucc → ℂ) : D.colSpace j → ℂ :=
  @thetaLift (D.rowSpace j.castSucc) (D.colSpace j) (D.rowMeas j.castSucc)
    (D.rowMeasure j.castSucc) (D.twistedUpKernel j) f

/-- Twisted downward theta lift $\Theta_j^\downarrow : (X_j \to \mathbb{C}) \to
(Y_{j+1} \to \mathbb{C})$. -/
@[expose] def downThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (F : D.colSpace j → ℂ) : D.rowSpace j.succ → ℂ :=
  @thetaLift (D.colSpace j) (D.rowSpace j.succ) (D.colMeas j)
    (D.colMeasure j) (D.twistedDownKernel j) F

/-- Adjoint of the twisted upward theta lift $(\Theta_j^\uparrow)^*$. -/
@[expose] def upDualThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (F : D.colSpace j → ℂ) : D.rowSpace j.castSucc → ℂ :=
  @dualThetaLift (D.rowSpace j.castSucc) (D.colSpace j) (D.colMeas j)
    (D.colMeasure j) (D.twistedUpKernel j) F

/-- Adjoint of the twisted downward theta lift $(\Theta_j^\downarrow)^*$. -/
@[expose] def downDualThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (g : D.rowSpace j.succ → ℂ) : D.colSpace j → ℂ :=
  @dualThetaLift (D.colSpace j) (D.rowSpace j.succ) (D.rowMeas j.succ)
    (D.rowMeasure j.succ) (D.twistedDownKernel j) g

/-- Untwisted composite step theta lift $\mathcal{T}_j^{\mathrm{untw}} =
\Theta_{\theta_j^\downarrow} \circ \Theta_{\theta_j^\uparrow}$ from $Y_j$ to $Y_{j+1}$. -/
@[expose] def untwistedStepThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (f : D.rowSpace j.castSucc → ℂ) : D.rowSpace j.succ → ℂ :=
  @thetaLift (D.colSpace j) (D.rowSpace j.succ) (D.colMeas j) (D.colMeasure j) (D.downKernel j)
    (@thetaLift (D.rowSpace j.castSucc) (D.colSpace j) (D.rowMeas j.castSucc)
      (D.rowMeasure j.castSucc) (D.upKernel j) f)

/-- Twisted composite step theta lift $\mathcal{T}_j = \Theta_j^\downarrow \circ \Theta_j^\uparrow$
from $Y_j$ to $Y_{j+1}$. -/
@[expose] def stepThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (f : D.rowSpace j.castSucc → ℂ) : D.rowSpace j.succ → ℂ :=
  D.downThetaLift j (D.upThetaLift j f)

/-- Composite step dual (adjoint) theta lift $\mathcal{T}_j^* = (\Theta_j^\uparrow)^* \circ
(\Theta_j^\downarrow)^*$ from $Y_{j+1}$ to $Y_j$. -/
@[expose] def stepDualThetaLift {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m)
    (g : D.rowSpace j.succ → ℂ) : D.rowSpace j.castSucc → ℂ :=
  D.upDualThetaLift j (D.downDualThetaLift j g)

end UnitarySeesawStaircase

/-- At $m = 0$, the total tower Rallis scalar is $1$. -/
@[scoped simp]
theorem towerRallisScalar_zero (D : UnitarySeesawStaircaseDatum.{u} 0) :
    D.towerRallisScalar = 1 := by
  simp [UnitarySeesawStaircase.towerRallisScalar]

/-- Recursive step factorization of `towerRallisScalar` under peeling off step `0`. -/
theorem towerRallisScalar_succ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} (m + 1)) :
    D.towerRallisScalar = D.stepRallisScalar 0 * D.tail.towerRallisScalar := by
  unfold UnitarySeesawStaircase.towerRallisScalar
  rw [Fin.prod_univ_succ]
  rfl

/-- `towerRallisScalar` is unchanged when replacing the auxiliary staircase characters. -/
theorem towerRallisScalar_withCharacters {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ) :
    (D.withCharacters χ' ψ').towerRallisScalar = D.towerRallisScalar :=
  rfl

/-! ### 2. Standalone Witt-Tower, Character, and Regularized Siegel-Weil Predicates -/

/-- Standalone Witt-tower step-matching predicate for an $m$-step unitary seesaw staircase `D`:
signature-rank consistency $p_j + q_j = M_j$, positive signature $p_j > 0$, totally definite
terminal space $Y_m$ ($q_m = 0$), even column ranks $N_j$, non-increasing $p_j$, strictly
decreasing $q_j$, and Witt-tower rank bracket $M_{j+1} \le N_j$ and $M_j \le 2 N_j$. -/
@[expose] def SatisfiesWittTowerStepMatching {m : ℕ}
    (D : UnitarySeesawStaircaseDatum.{u} m) : Prop :=
  (∀ j : Fin (m + 1), D.sigPos j + D.sigNeg j = D.rowRank j) ∧
  (∀ j : Fin (m + 1), 0 < D.sigPos j) ∧
  (D.sigNeg (Fin.last m) = 0) ∧
  (∀ j : Fin m, Even (D.colRank j)) ∧
  (∀ j : Fin m, D.sigPos j.succ ≤ D.sigPos j.castSucc) ∧
  (∀ j : Fin m, D.sigNeg j.succ < D.sigNeg j.castSucc) ∧
  (∀ j : Fin m, D.rowRank j.succ ≤ D.colRank j ∧ D.rowRank j.castSucc ≤ 2 * D.colRank j)

/-- Standalone unitarity predicate asserting that every auxiliary staircase row character $\chi_j$
and column character $\psi_j$ takes values of modulus $1$. -/
@[expose] def HasUnitaryStaircaseCharacters {m : ℕ}
    (D : UnitarySeesawStaircaseDatum.{u} m) : Prop :=
  (∀ (j : Fin (m + 1)) (y : D.rowSpace j), ‖D.rowTwistChar j y‖ = 1) ∧
  (∀ (j : Fin m) (x : D.colSpace j), ‖D.colTwistChar j x‖ = 1)

/-- Standalone regularized Siegel-Weil predicate across all $m$ steps of a unitary seesaw staircase:
$s$-finite quotient measures, `IsSiegelWeilPullback` on every upward and downward untwisted kernel,
and nonvanishing Siegel-Eisenstein normalizers. -/
@[expose] def SatisfiesRegularizedSiegelWeil {m : ℕ}
    (D : UnitarySeesawStaircaseDatum.{u} m) : Prop :=
  (∀ j : Fin (m + 1), @SFinite (D.rowSpace j) (D.rowMeas j) (D.rowMeasure j)) ∧
  (∀ j : Fin m, @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j)) ∧
  (∀ j : Fin m,
    @IsSiegelWeilPullback (D.rowSpace j.castSucc) (D.colSpace j)
      (D.rowMeas j.castSucc) (D.colMeas j)
      (D.rowMeasure j.castSucc) (D.colMeasure j)
      (D.upKernel j) (D.upKernel j) (D.upSiegelWeilConst j) (D.upDoublingKernel j)) ∧
  (∀ j : Fin m,
    @IsSiegelWeilPullback (D.colSpace j) (D.rowSpace j.succ)
      (D.colMeas j) (D.rowMeas j.succ)
      (D.colMeasure j) (D.rowMeasure j.succ)
      (D.downKernel j) (D.downKernel j) (D.downSiegelWeilConst j) (D.downDoublingKernel j)) ∧
  (∀ j : Fin m, D.upNormalizer j ≠ 0 ∧ D.downNormalizer j ≠ 0)

/-- `SatisfiesWittTowerStepMatching` restricts cleanly to the tail staircase `D.tail`. -/
theorem SatisfiesWittTowerStepMatching.tail {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} (m + 1)}
    (hW : SatisfiesWittTowerStepMatching D) :
    SatisfiesWittTowerStepMatching D.tail := by
  rcases hW with ⟨hsum, hpos, hlast, heven, hpdec, hqdec, hrank⟩
  refine ⟨fun j ↦ hsum j.succ, fun j ↦ hpos j.succ, ?_, fun j ↦ heven j.succ,
    fun j ↦ hpdec j.succ, fun j ↦ hqdec j.succ, fun j ↦ hrank j.succ⟩
  simpa [Fin.succ_last] using hlast

/-- `SatisfiesWittTowerStepMatching` is invariant under replacing auxiliary twist characters. -/
theorem SatisfiesWittTowerStepMatching.withCharacters {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ) :
    SatisfiesWittTowerStepMatching (D.withCharacters χ' ψ') ↔
      SatisfiesWittTowerStepMatching D :=
  Iff.rfl

/-- Along a Witt-tower matched staircase, the row ranks $M_j$ strictly decrease with $j$. -/
theorem SatisfiesWittTowerStepMatching.rowRank_strictAnti {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) :
    StrictAnti D.rowRank := by
  rcases hW with ⟨hsum, _, _, _, hpdec, hqdec, _⟩
  refine Fin.strictAnti_iff_succ_lt.mpr fun j ↦ ?_
  have h1 := hsum j.castSucc; have h2 := hsum j.succ; have hp := hpdec j; have hq := hqdec j
  omega

/-- Along a Witt-tower matched staircase, $m - j \le q_j$ at every rung
$j \in \mathrm{Fin}(m + 1)$. -/
theorem SatisfiesWittTowerStepMatching.sigNeg_ge_sub {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) (j : Fin (m + 1)) :
    m - j.val ≤ D.sigNeg j := by
  induction m with
  | zero => have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt; omega
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · have hstep : D.sigNeg (Fin.succ 0) < D.sigNeg 0 := by simpa using hW.2.2.2.2.2.1 0
      have htail := ih hW.tail 0
      change k - 0 ≤ D.sigNeg (Fin.succ 0) at htail
      omega
    · intro i
      simpa [Fin.val_succ] using ih hW.tail i

/-- Whenever $m > 0$, a Witt-tower matched staircase starts at an indefinite Hermitian space $Y_0$
($p_0 > 0$, $q_0 \ge m > 0$, and positive Witt index). -/
theorem SatisfiesWittTowerStepMatching.indefinite_initial_of_pos {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) (hm : 0 < m) :
    0 < D.sigPos 0 ∧ 0 < D.sigNeg 0 ∧ 0 < D.wittIndex 0 := by
  have hp : 0 < D.sigPos 0 := hW.2.1 0
  have hq : 0 < D.sigNeg 0 := lt_of_lt_of_le hm (by simpa using hW.sigNeg_ge_sub 0)
  exact ⟨hp, hq, lt_min hp hq⟩

/-- At the terminal rung $Y_m$, a Witt-tower matched staircase is totally positive-definite
($p_m > 0$, $q_m = 0$, $M_m = p_m$, and Witt index $0$). -/
theorem SatisfiesWittTowerStepMatching.definite_terminal {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) :
    0 < D.sigPos (Fin.last m) ∧ D.sigNeg (Fin.last m) = 0 ∧
      D.rowRank (Fin.last m) = D.sigPos (Fin.last m) ∧ D.wittIndex (Fin.last m) = 0 := by
  have hp := hW.2.1 (Fin.last m)
  have hq := hW.2.2.1
  have hsum := hW.1 (Fin.last m)
  exact ⟨hp, hq, by omega, by simp [UnitarySeesawStaircase.wittIndex, hq]⟩

/-- Every even column rank $N_j$ along a Witt-tower matched staircase satisfies $2 \le N_j$. -/
theorem SatisfiesWittTowerStepMatching.colRank_ge_two {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) (j : Fin m) :
    2 ≤ D.colRank j := by
  rcases hW.2.2.2.1 j with ⟨r, hr⟩
  have hpos := hW.2.1 j.succ; have hsum := hW.1 j.succ; have hle := (hW.2.2.2.2.2.2 j).1
  omega

/-- At every step $j$, $s_j^\uparrow + s_j^\downarrow = (M_{j+1} - M_j) / 2 < 0$ and
$s_j^\downarrow \le 0$. -/
theorem SatisfiesWittTowerStepMatching.upDoublingShift_add_downDoublingShift {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) (j : Fin m) :
    D.upDoublingShift j + D.downDoublingShift j =
      ((D.rowRank j.succ : ℚ) - (D.rowRank j.castSucc : ℚ)) / 2 ∧
      D.downDoublingShift j ≤ 0 ∧
      D.upDoublingShift j + D.downDoublingShift j < 0 := by
  unfold UnitarySeesawStaircase.upDoublingShift UnitarySeesawStaircase.downDoublingShift
  have hle : (D.rowRank j.succ : ℚ) ≤ (D.colRank j : ℚ) := by
    exact_mod_cast (hW.2.2.2.2.2.2 j).1
  have hlt : (D.rowRank j.succ : ℚ) < (D.rowRank j.castSucc : ℚ) := by
    exact_mod_cast hW.rowRank_strictAnti (Fin.castSucc_lt_succ (i := j))
  exact ⟨by ring, by linarith, by linarith⟩

/-- Telescoping sum of doubling shifts across an $m$-step staircase:
$\sum_{j=0}^{m-1} (s_j^\uparrow + s_j^\downarrow) = (M_m - M_0) / 2$. -/
theorem SatisfiesWittTowerStepMatching.sum_doublingShifts {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hW : SatisfiesWittTowerStepMatching D) :
    ∑ j : Fin m, (D.upDoublingShift j + D.downDoublingShift j) =
      ((D.rowRank (Fin.last m) : ℚ) - (D.rowRank 0 : ℚ)) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, (hW.upDoublingShift_add_downDoublingShift 0).1]
    have htail := ih hW.tail
    change ∑ j : Fin k, (D.upDoublingShift j.succ + D.downDoublingShift j.succ) =
      ((D.rowRank (Fin.last (k + 1)) : ℚ) - (D.rowRank (Fin.succ 0) : ℚ)) / 2 at htail
    rw [htail]
    have hcast : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [hcast]
    ring

/-- `HasUnitaryStaircaseCharacters` restricts cleanly to `D.tail`. -/
theorem HasUnitaryStaircaseCharacters.tail {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} (m + 1)}
    (hU : HasUnitaryStaircaseCharacters D) :
    HasUnitaryStaircaseCharacters D.tail :=
  ⟨fun j y ↦ hU.1 j.succ y, fun j x ↦ hU.2 j.succ x⟩

/-- Unitary cancellation $\overline{\chi_j(y)} \chi_j(y) = 1$ for row twist characters. -/
theorem HasUnitaryStaircaseCharacters.star_mul_rowTwistChar {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D) (j : Fin (m + 1)) (y : D.rowSpace j) :
    starRingEnd ℂ (D.rowTwistChar j y) * D.rowTwistChar j y = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU.1 j y]; norm_num

/-- Unitary cancellation $\overline{\psi_j(x)} \psi_j(x) = 1$ for column twist characters. -/
theorem HasUnitaryStaircaseCharacters.star_mul_colTwistChar {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D) (j : Fin m) (x : D.colSpace j) :
    starRingEnd ℂ (D.colTwistChar j x) * D.colTwistChar j x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU.2 j x]; norm_num

/-- `SatisfiesRegularizedSiegelWeil` restricts cleanly to `D.tail`. -/
theorem SatisfiesRegularizedSiegelWeil.tail {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} (m + 1)}
    (hSW : SatisfiesRegularizedSiegelWeil D) :
    SatisfiesRegularizedSiegelWeil D.tail :=
  ⟨fun j ↦ hSW.1 j.succ, fun j ↦ hSW.2.1 j.succ, fun j ↦ hSW.2.2.1 j.succ,
    fun j ↦ hSW.2.2.2.1 j.succ, fun j ↦ hSW.2.2.2.2 j.succ⟩

/-- `SatisfiesRegularizedSiegelWeil` is invariant under replacing auxiliary twist characters. -/
theorem SatisfiesRegularizedSiegelWeil.withCharacters {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ) :
    SatisfiesRegularizedSiegelWeil (D.withCharacters χ' ψ') ↔
      SatisfiesRegularizedSiegelWeil D :=
  Iff.rfl

/-! ### 3. Step Character Cancellation, Seesaw Adjoint Transfer, and Twisted Siegel-Weil -/

/-- Exact cancellation of the auxiliary column character $\psi_j$ in a single staircase step:
$\mathcal{T}_j(f)(y') = \chi_{j+1}(y') \cdot \mathcal{T}_j^{\mathrm{untw}}(\overline{\chi_j} f)
(y')$. -/
theorem stepThetaLift_eq_twisted_untwisted {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D) (j : Fin m)
    (f : D.rowSpace j.castSucc → ℂ) (y' : D.rowSpace j.succ) :
    D.stepThetaLift j f y' =
      D.rowTwistChar j.succ y' *
        D.untwistedStepThetaLift j
          (fun y ↦ starRingEnd ℂ (D.rowTwistChar j.castSucc y) * f y) y' := by
  let _ := D.rowMeas j.castSucc
  let _ := D.colMeas j
  unfold UnitarySeesawStaircase.stepThetaLift UnitarySeesawStaircase.downThetaLift
    UnitarySeesawStaircase.upThetaLift UnitarySeesawStaircase.untwistedStepThetaLift
    UnitarySeesawStaircase.twistedDownKernel UnitarySeesawStaircase.twistedUpKernel
  simp only [thetaLift_apply]
  have hinner : ∀ x : D.colSpace j,
      (∫ y, starRingEnd ℂ (D.rowTwistChar j.castSucc y) * D.colTwistChar j x *
          D.upKernel j (y, x) * f y ∂D.rowMeasure j.castSucc) =
        D.colTwistChar j x *
          ∫ y, D.upKernel j (y, x) *
            (starRingEnd ℂ (D.rowTwistChar j.castSucc y) * f y) ∂D.rowMeasure j.castSucc := by
    intro x; rw [← integral_const_mul]; congr 1; ext y; ring
  simp_rw [hinner]
  rw [← integral_const_mul]
  congr 1; ext x
  have hψ := hU.star_mul_colTwistChar j x
  linear_combination (D.rowTwistChar j.succ y' * D.downKernel j (x, y') *
    ∫ y, D.upKernel j (y, x) * (starRingEnd ℂ (D.rowTwistChar j.castSucc y) * f y)
      ∂D.rowMeasure j.castSucc) * hψ

/-- Vanishing of `stepThetaLift` on the zero form. -/
@[scoped simp]
theorem stepThetaLift_zero {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m) :
    D.stepThetaLift j 0 = 0 := by
  let _ := D.rowMeas j.castSucc; let _ := D.colMeas j
  unfold UnitarySeesawStaircase.stepThetaLift UnitarySeesawStaircase.downThetaLift
    UnitarySeesawStaircase.upThetaLift
  rw [thetaLift_zero, thetaLift_zero]

/-- Vanishing of `stepDualThetaLift` on the zero form. -/
@[scoped simp]
theorem stepDualThetaLift_zero {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m) (j : Fin m) :
    D.stepDualThetaLift j 0 = 0 := by
  let _ := D.colMeas j; let _ := D.rowMeas j.succ
  unfold UnitarySeesawStaircase.stepDualThetaLift UnitarySeesawStaircase.upDualThetaLift
    UnitarySeesawStaircase.downDualThetaLift
  ext y
  rw [dualThetaLift_apply]
  have h0 : ∀ x, dualThetaLift (D.rowMeasure j.succ) (D.twistedDownKernel j) 0 x = 0 := by
    intro x; rw [dualThetaLift_apply]; simp
  simp [h0]

/-- Single-step independence from $\psi_j$ whenever the endpoint row characters match. -/
theorem stepThetaLift_withCharacters_eq {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (j : Fin m)
    (hχ_src : χ' j.castSucc = D.rowTwistChar j.castSucc)
    (hχ_dst : χ' j.succ = D.rowTwistChar j.succ)
    (f : D.rowSpace j.castSucc → ℂ) :
    (D.withCharacters χ' ψ').stepThetaLift j f = D.stepThetaLift j f := by
  ext y'
  rw [stepThetaLift_eq_twisted_untwisted hU' j f y', stepThetaLift_eq_twisted_untwisted hU j f y']
  change χ' j.succ y' * D.untwistedStepThetaLift j (fun y ↦ starRingEnd ℂ (χ' j.castSucc y) * f y)
      y' = _
  rw [hχ_src, hχ_dst]

/-- **Half-Step Seesaw Adjoint Transfer**: transfers $\langle \mathcal{T}_j(f), g \rangle_{Y_{j+1}}$
to the column pairing $\langle \Theta_j^\uparrow(f), (\Theta_j^\downarrow)^*(g) \rangle_{X_j}$. -/
theorem stepThetaLift_half_adjoint {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (j : Fin m)
    (hμX : @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j))
    (hμY : @SFinite (D.rowSpace j.succ) (D.rowMeas j.succ) (D.rowMeasure j.succ))
    (f : D.rowSpace j.castSucc → ℂ) (g : D.rowSpace j.succ → ℂ)
    (hintDown :
      let _ := D.colMeas j; let _ := D.rowMeas j.succ
      Integrable (fun p : D.colSpace j × D.rowSpace j.succ ↦
        D.twistedDownKernel j p * D.upThetaLift j f p.1 * starRingEnd ℂ (g p.2))
        ((D.colMeasure j).prod (D.rowMeasure j.succ))) :
    D.rowPairing j.succ (D.stepThetaLift j f) g =
      D.colPairing j (D.upThetaLift j f) (D.downDualThetaLift j g) := by
  let _ := D.colMeas j; let _ := D.rowMeas j.succ; have _ := hμX; have _ := hμY
  exact peterssonPairing_thetaLift_eq_dual (D.colMeasure j) (D.rowMeasure j.succ)
    (D.twistedDownKernel j) (D.upThetaLift j f) g hintDown

/-- **Full-Step Seesaw Adjoint Transfer**: establishes
$\langle \mathcal{T}_j(f), g \rangle_{Y_{j+1}} = \langle f, \mathcal{T}_j^*(g) \rangle_{Y_j}$. -/
theorem stepThetaLift_petersson_adjoint {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (j : Fin m)
    (hμY₀ : @SFinite (D.rowSpace j.castSucc) (D.rowMeas j.castSucc) (D.rowMeasure j.castSucc))
    (hμX : @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j))
    (hμY₁ : @SFinite (D.rowSpace j.succ) (D.rowMeas j.succ) (D.rowMeasure j.succ))
    (f : D.rowSpace j.castSucc → ℂ) (g : D.rowSpace j.succ → ℂ)
    (hintDown :
      let _ := D.colMeas j; let _ := D.rowMeas j.succ
      Integrable (fun p : D.colSpace j × D.rowSpace j.succ ↦
        D.twistedDownKernel j p * D.upThetaLift j f p.1 * starRingEnd ℂ (g p.2))
        ((D.colMeasure j).prod (D.rowMeasure j.succ)))
    (hintUp :
      let _ := D.rowMeas j.castSucc; let _ := D.colMeas j
      Integrable (fun p : D.rowSpace j.castSucc × D.colSpace j ↦
        D.twistedUpKernel j p * f p.1 * starRingEnd ℂ (D.downDualThetaLift j g p.2))
        ((D.rowMeasure j.castSucc).prod (D.colMeasure j))) :
    D.rowPairing j.succ (D.stepThetaLift j f) g =
      D.rowPairing j.castSucc f (D.stepDualThetaLift j g) := by
  let _ := D.rowMeas j.castSucc; let _ := D.colMeas j; let _ := D.rowMeas j.succ
  have _ := hμY₀; have _ := hμX; have _ := hμY₁
  rw [stepThetaLift_half_adjoint j hμX hμY₁ f g hintDown]
  exact peterssonPairing_thetaLift_eq_dual (D.rowMeasure j.castSucc) (D.colMeasure j)
    (D.twistedUpKernel j) f (D.downDualThetaLift j g) hintUp

/-- The twisted upward theta kernel inherits the regularized Siegel-Weil pullback identity with
identical constant $\kappa_j^\uparrow$ and complete cancellation of $\psi_j$. -/
theorem twistedUpKernel_isSiegelWeilPullback {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D) (j : Fin m) :
    @IsSiegelWeilPullback (D.rowSpace j.castSucc) (D.colSpace j)
      (D.rowMeas j.castSucc) (D.colMeas j)
      (D.rowMeasure j.castSucc) (D.colMeasure j)
      (D.twistedUpKernel j) (D.twistedUpKernel j) (D.upSiegelWeilConst j)
      (fun y₁ y₂ ↦ starRingEnd ℂ (D.rowTwistChar j.castSucc y₁) *
        D.rowTwistChar j.castSucc y₂ * D.upDoublingKernel j y₁ y₂) := by
  let _ := D.rowMeas j.castSucc; let _ := D.colMeas j
  filter_upwards [hSW.2.2.1 j] with p hp
  have hdoub :
      doubledThetaIntegral (D.colMeasure j) (D.twistedUpKernel j) (D.twistedUpKernel j) p.1 p.2 =
        starRingEnd ℂ (D.rowTwistChar j.castSucc p.1) * D.rowTwistChar j.castSucc p.2 *
          doubledThetaIntegral (D.colMeasure j) (D.upKernel j) (D.upKernel j) p.1 p.2 := by
    rw [doubledThetaIntegral_def, doubledThetaIntegral_def]
    unfold UnitarySeesawStaircase.twistedUpKernel
    rw [← integral_const_mul]; congr 1; ext x
    have hψ := hU.star_mul_colTwistChar j x
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination (starRingEnd ℂ (D.rowTwistChar j.castSucc p.1) *
      D.rowTwistChar j.castSucc p.2 * D.upKernel j (p.1, x) *
      starRingEnd ℂ (D.upKernel j (p.2, x))) * hψ
  rw [hdoub, hp]; ring

/-- The twisted downward theta kernel inherits the regularized Siegel-Weil pullback identity with
identical constant $\kappa_j^\downarrow$ and complete cancellation of $\chi_{j+1}$. -/
theorem twistedDownKernel_isSiegelWeilPullback {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (hU : HasUnitaryStaircaseCharacters D)
    (hSW : SatisfiesRegularizedSiegelWeil D) (j : Fin m) :
    @IsSiegelWeilPullback (D.colSpace j) (D.rowSpace j.succ)
      (D.colMeas j) (D.rowMeas j.succ)
      (D.colMeasure j) (D.rowMeasure j.succ)
      (D.twistedDownKernel j) (D.twistedDownKernel j) (D.downSiegelWeilConst j)
      (fun x₁ x₂ ↦ starRingEnd ℂ (D.colTwistChar j x₁) *
        D.colTwistChar j x₂ * D.downDoublingKernel j x₁ x₂) := by
  let _ := D.colMeas j; let _ := D.rowMeas j.succ
  filter_upwards [hSW.2.2.2.1 j] with p hp
  have hdoub :
      doubledThetaIntegral (D.rowMeasure j.succ)
          (D.twistedDownKernel j) (D.twistedDownKernel j) p.1 p.2 =
        starRingEnd ℂ (D.colTwistChar j p.1) * D.colTwistChar j p.2 *
          doubledThetaIntegral (D.rowMeasure j.succ) (D.downKernel j) (D.downKernel j) p.1 p.2 := by
    rw [doubledThetaIntegral_def, doubledThetaIntegral_def]
    unfold UnitarySeesawStaircase.twistedDownKernel
    rw [← integral_const_mul]; congr 1; ext y'
    have hχ := hU.star_mul_rowTwistChar j.succ y'
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    linear_combination (starRingEnd ℂ (D.colTwistChar j p.1) * D.colTwistChar j p.2 *
      D.downKernel j (p.1, y') * starRingEnd ℂ (D.downKernel j (p.2, y'))) * hχ
  rw [hdoub, hp]; ring

/-! ### 4. Iterated `m`-Step Tower Composition, Character Independence, and Adjoint Transfer -/

/-- Untwisted $m$-step iterated theta lift $\Theta^{(m),\,\mathrm{untw}}_D : (Y_0 \to \mathbb{C})
\to (Y_m \to \mathbb{C})$. -/
@[expose] def iteratedUntwistedThetaLift :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m),
      (D.rowSpace 0 → ℂ) → (D.rowSpace (Fin.last m) → ℂ)
  | 0, _, f => f
  | _ + 1, D, f => iteratedUntwistedThetaLift D.tail (D.untwistedStepThetaLift 0 f)

/-- Twisted $m$-step iterated theta lift $\Theta^{(m)}_D : (Y_0 \to \mathbb{C}) \to
(Y_m \to \mathbb{C})$. -/
@[expose] def iteratedThetaLift :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m),
      (D.rowSpace 0 → ℂ) → (D.rowSpace (Fin.last m) → ℂ)
  | 0, _, f => f
  | _ + 1, D, f => iteratedThetaLift D.tail (D.stepThetaLift 0 f)

/-- Twisted $m$-step iterated dual (adjoint) theta lift $(\Theta^{(m)}_D)^* :
(Y_m \to \mathbb{C}) \to (Y_0 \to \mathbb{C})$. -/
@[expose] def iteratedDualThetaLift :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m),
      (D.rowSpace (Fin.last m) → ℂ) → (D.rowSpace 0 → ℂ)
  | 0, _, g => g
  | _ + 1, D, g => D.stepDualThetaLift 0 (iteratedDualThetaLift D.tail g)

/-- Inductive step decomposition of `iteratedThetaLift`. -/
theorem iteratedThetaLift_succ_eq {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} (m + 1))
    (f : D.rowSpace 0 → ℂ) :
    iteratedThetaLift D f = iteratedThetaLift D.tail (D.stepThetaLift 0 f) :=
  rfl

/-- Inductive step decomposition of `iteratedDualThetaLift`. -/
theorem iteratedDualThetaLift_succ_eq {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} (m + 1))
    (g : D.rowSpace (Fin.last (m + 1)) → ℂ) :
    iteratedDualThetaLift D g = D.stepDualThetaLift 0 (iteratedDualThetaLift D.tail g) :=
  rfl

/-- Vanishing of `iteratedThetaLift` on the zero form. -/
@[scoped simp]
theorem iteratedThetaLift_zero_form :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m), iteratedThetaLift D 0 = 0
  | 0, _ => rfl
  | _ + 1, D => by
    change iteratedThetaLift D.tail (D.stepThetaLift 0 0) = 0
    rw [stepThetaLift_zero]; exact iteratedThetaLift_zero_form D.tail

/-- Vanishing of `iteratedDualThetaLift` on the zero form. -/
@[scoped simp]
theorem iteratedDualThetaLift_zero_form :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m), iteratedDualThetaLift D 0 = 0
  | 0, _ => rfl
  | _ + 1, D => by
    change D.stepDualThetaLift 0 (iteratedDualThetaLift D.tail 0) = 0
    rw [iteratedDualThetaLift_zero_form D.tail]; exact stepDualThetaLift_zero D 0

private lemma iteratedUntwistedThetaLift_withCharacters :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m)
      (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
      (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
      (f : D.rowSpace 0 → ℂ),
      iteratedUntwistedThetaLift (D.withCharacters χ' ψ') f =
        iteratedUntwistedThetaLift D f
  | 0, _, _, _, _ => rfl
  | _ + 1, D, χ', ψ', f =>
      iteratedUntwistedThetaLift_withCharacters D.tail
        (fun j ↦ χ' j.succ) (fun j ↦ ψ' j.succ) (D.untwistedStepThetaLift 0 f)

/-- **Telescoping Auxiliary-Character Cancellation**: all intermediate row characters
$\chi_1, \dots, \chi_{m-1}$ and all column characters $\psi_0, \dots, \psi_{m-1}$ cancel
identically: $\Theta^{(m)}_D(f)(y_m) = \chi_m(y_m) \cdot \Theta^{(m),\,\mathrm{untw}}_D
(\overline{\chi_0} f)(y_m)$. -/
theorem iteratedThetaLift_eq_twisted_untwisted :
    ∀ {m : ℕ} {D : UnitarySeesawStaircaseDatum.{u} m}
      (_ : HasUnitaryStaircaseCharacters D) (f : D.rowSpace 0 → ℂ)
      (y : D.rowSpace (Fin.last m)),
      iteratedThetaLift D f y =
        D.rowTwistChar (Fin.last m) y *
          iteratedUntwistedThetaLift D (fun y₀ ↦ starRingEnd ℂ (D.rowTwistChar 0 y₀) * f y₀) y
  | 0, D, hU, f, y => by
    have h0 := hU.star_mul_rowTwistChar 0 y
    change f y = D.rowTwistChar 0 y * (starRingEnd ℂ (D.rowTwistChar 0 y) * f y)
    linear_combination -(f y) * h0
  | k + 1, D, hU, f, y => by
    rw [iteratedThetaLift_succ_eq]
    have hstep : D.stepThetaLift 0 f =
        fun y₁ ↦ D.rowTwistChar (Fin.succ 0) y₁ *
          D.untwistedStepThetaLift 0
            (fun y₀ ↦ starRingEnd ℂ (D.rowTwistChar 0 y₀) * f y₀) y₁ := by
      ext y₁; simpa using stepThetaLift_eq_twisted_untwisted hU 0 f y₁
    rw [iteratedThetaLift_eq_twisted_untwisted hU.tail (D.stepThetaLift 0 f) y]
    have hcancel :
        (fun y₁ ↦ starRingEnd ℂ (D.tail.rowTwistChar 0 y₁) * D.stepThetaLift 0 f y₁) =
          D.untwistedStepThetaLift 0 (fun y₀ ↦ starRingEnd ℂ (D.rowTwistChar 0 y₀) * f y₀) := by
      ext y₁; rw [hstep]
      change starRingEnd ℂ (D.rowTwistChar (Fin.succ 0) y₁) *
          (D.rowTwistChar (Fin.succ 0) y₁ * _) = _
      rw [← mul_assoc, hU.star_mul_rowTwistChar (Fin.succ 0) y₁, one_mul]
    rw [hcancel]; rfl

/-- **Pointwise Independence of Intermediate Staircase Characters**: replacing all intermediate row
characters $\chi_1, \dots, \chi_{m-1}$ and column characters $\psi_0, \dots, \psi_{m-1}$ leaves
$\Theta^{(m)}_D(f)$ identically unchanged whenever $\chi_0$ and $\chi_m$ match. -/
theorem iteratedThetaLift_withCharacters_eq {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0)
    (hχm : χ' (Fin.last m) = D.rowTwistChar (Fin.last m))
    (f : D.rowSpace 0 → ℂ) :
    iteratedThetaLift (D.withCharacters χ' ψ') f = iteratedThetaLift D f := by
  ext y
  rw [iteratedThetaLift_eq_twisted_untwisted hU' f y,
    iteratedThetaLift_eq_twisted_untwisted hU f y,
    iteratedUntwistedThetaLift_withCharacters D χ' ψ']
  simp only [hχ0, hχm]

/-- **Terminal Petersson Pairing Independence of Auxiliary Characters**:
$\langle \Theta^{(m)}_D(f_1), \Theta^{(m)}_D(f_2) \rangle_{Y_m}$ is independent of all
$\chi_1, \dots, \chi_m$ and $\psi_0, \dots, \psi_{m-1}$. -/
theorem rowPairing_iteratedThetaLift_withCharacters_eq {m : ℕ}
    {D : UnitarySeesawStaircaseDatum.{u} m}
    (χ' : ∀ j : Fin (m + 1), D.rowSpace j → ℂ)
    (ψ' : ∀ j : Fin m, D.colSpace j → ℂ)
    (hU : HasUnitaryStaircaseCharacters D)
    (hU' : HasUnitaryStaircaseCharacters (D.withCharacters χ' ψ'))
    (hχ0 : χ' 0 = D.rowTwistChar 0)
    (f₁ f₂ : D.rowSpace 0 → ℂ) :
    (D.withCharacters χ' ψ').rowPairing (Fin.last m)
        (iteratedThetaLift (D.withCharacters χ' ψ') f₁)
        (iteratedThetaLift (D.withCharacters χ' ψ') f₂) =
      D.rowPairing (Fin.last m) (iteratedThetaLift D f₁) (iteratedThetaLift D f₂) := by
  let _ := D.rowMeas (Fin.last m)
  unfold UnitarySeesawStaircase.rowPairing
  rw [peterssonPairing_def, peterssonPairing_def]
  congr 1; ext y
  rw [iteratedThetaLift_eq_twisted_untwisted hU' f₁ y,
    iteratedThetaLift_eq_twisted_untwisted hU' f₂ y,
    iteratedThetaLift_eq_twisted_untwisted hU f₁ y,
    iteratedThetaLift_eq_twisted_untwisted hU f₂ y,
    iteratedUntwistedThetaLift_withCharacters D χ' ψ',
    iteratedUntwistedThetaLift_withCharacters D χ' ψ']
  have hχm' := hU'.star_mul_rowTwistChar (Fin.last m) y
  have hχm := hU.star_mul_rowTwistChar (Fin.last m) y
  simp only [hχ0, map_mul]
  linear_combination
    (iteratedUntwistedThetaLift D (fun y₀ ↦ starRingEnd ℂ (D.rowTwistChar 0 y₀) * f₁ y₀) y *
      starRingEnd ℂ (iteratedUntwistedThetaLift D
        (fun y₀ ↦ starRingEnd ℂ (D.rowTwistChar 0 y₀) * f₂ y₀) y)) * (hχm' - hχm)

/-- Recursive joint 2-fold Bochner integrability predicate justifying Fubini-Tonelli seesaw
adjoint transfer across all $m$ steps. -/
@[expose] def TowerAdjointIntegrable :
    ∀ {m : ℕ} (D : UnitarySeesawStaircaseDatum.{u} m),
      (D.rowSpace 0 → ℂ) → (D.rowSpace (Fin.last m) → ℂ) → Prop
  | 0, _, _, _ => True
  | _ + 1, D, f, g =>
    (let _ := D.colMeas 0; let _ := D.rowMeas (Fin.succ 0)
     Integrable (fun p : D.colSpace 0 × D.rowSpace (Fin.succ 0) ↦
       D.twistedDownKernel 0 p * D.upThetaLift 0 f p.1 *
         starRingEnd ℂ (iteratedDualThetaLift D.tail g p.2))
       ((D.colMeasure 0).prod (D.rowMeasure (Fin.succ 0)))) ∧
    (let _ := D.rowMeas 0; let _ := D.colMeas 0
     Integrable (fun p : D.rowSpace 0 × D.colSpace 0 ↦
       D.twistedUpKernel 0 p * f p.1 *
         starRingEnd ℂ (D.downDualThetaLift 0 (iteratedDualThetaLift D.tail g) p.2))
       ((D.rowMeasure 0).prod (D.colMeasure 0))) ∧
    TowerAdjointIntegrable D.tail (D.stepThetaLift 0 f) g

/-- **Multi-Step Iterated Seesaw Adjointness**:
$\langle \Theta^{(m)}_D(f), g \rangle_{Y_m} = \langle f, (\Theta^{(m)}_D)^*(g) \rangle_{Y_0}$. -/
theorem iteratedThetaLift_petersson_adjoint :
    ∀ {m : ℕ} {D : UnitarySeesawStaircaseDatum.{u} m}
      (_ : ∀ j : Fin (m + 1), @SFinite (D.rowSpace j) (D.rowMeas j) (D.rowMeasure j))
      (_ : ∀ j : Fin m, @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j))
      (f : D.rowSpace 0 → ℂ) (g : D.rowSpace (Fin.last m) → ℂ)
      (_ : TowerAdjointIntegrable D f g),
      D.rowPairing (Fin.last m) (iteratedThetaLift D f) g =
        D.rowPairing 0 f (iteratedDualThetaLift D g)
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, D, hμR, hμC, f, g, ⟨hDown, hUp, hTail⟩ => by
    have ih := iteratedThetaLift_petersson_adjoint (D := D.tail)
      (fun j ↦ hμR j.succ) (fun j ↦ hμC j.succ) (D.stepThetaLift 0 f) g hTail
    rw [iteratedThetaLift_succ_eq]
    change D.tail.rowPairing (Fin.last _) (iteratedThetaLift D.tail (D.stepThetaLift 0 f)) g =
      D.rowPairing 0 f (D.stepDualThetaLift 0 (iteratedDualThetaLift D.tail g))
    rw [ih]
    exact stepThetaLift_petersson_adjoint (D := D) 0
      (hμR 0) (hμC 0) (hμR (Fin.succ 0)) f (iteratedDualThetaLift D.tail g) hDown hUp

/-! ### 5. Concrete 0-Binder 2-Step Unitary Staircase Realization and Sharpness Counterexamples -/

/-- Explicit 2-step unitary seesaw staircase descending from indefinite signature $(2, 2)$
($M_0 = 4$) via $(2, 1)$ ($M_1 = 3$) to totally definite signature $(2, 0)$ ($M_2 = 2$), with even
column ranks $N_0 = 4, N_1 = 2$, finite counting-measure quotients `Fin 2`, non-constant kernels,
and nontrivial unitary staircase twist characters ($1, i, -1$ on rows; $-1, i$ on columns). -/
abbrev twoStepFiniteStaircase : UnitarySeesawStaircaseDatum.{0} 2 where
  colRank := ![4, 2]
  rowRank := ![4, 3, 2]
  sigPos := ![2, 2, 2]
  sigNeg := ![2, 1, 0]
  rowSpace _ := Fin 2
  colSpace _ := Fin 2
  rowMeas _ := inferInstance
  colMeas _ := inferInstance
  rowMeasure _ := Measure.count
  colMeasure _ := Measure.count
  upKernel _ p := ((p.1.val : ℂ) + 1) * ((p.2.val : ℂ) + 1)
  downKernel _ p := ((p.1.val : ℂ) + 1) * ((p.2.val : ℂ) + 1)
  rowTwistChar := ![fun _ ↦ (1 : ℂ), fun _ ↦ Complex.I, fun _ ↦ (-1 : ℂ)]
  colTwistChar := ![fun _ ↦ (-1 : ℂ), fun _ ↦ Complex.I]
  upSiegelWeilConst _ := (5 : ℂ)
  downSiegelWeilConst _ := (5 : ℂ)
  upDoublingKernel _ y₁ y₂ := ((y₁.val : ℂ) + 1) * ((y₂.val : ℂ) + 1)
  downDoublingKernel _ x₁ x₂ := ((x₁.val : ℂ) + 1) * ((x₂.val : ℂ) + 1)
  upLocalDoublingZeta _ := (1 : ℂ)
  downLocalDoublingZeta _ := (1 : ℂ)
  upGlobalDoublingL _ := (5 : ℂ)
  downGlobalDoublingL _ := (5 : ℂ)
  upNormalizer _ := (1 : ℂ)
  downNormalizer _ := (1 : ℂ)

private lemma count_fin2_integral (h : Fin 2 → ℂ) :
    ∫ x : Fin 2, h x ∂Measure.count = h 0 + h 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp [Measure.real]

private lemma fin2_poly_integral (c : ℂ) (x : Fin 2) :
    (∫ t : Fin 2, ((t.val : ℂ) + 1) * ((x.val : ℂ) + 1) * (c * ((t.val : ℂ) + 1))
      ∂Measure.count) = (5 : ℂ) * c * ((x.val : ℂ) + 1) := by
  rw [count_fin2_integral]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  ring

private lemma fin2_factorized_siegelWeil :
    IsSiegelWeilPullback (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))
      (fun p : Fin 2 × Fin 2 ↦ ((p.1.val : ℂ) + 1) * ((p.2.val : ℂ) + 1))
      (fun p : Fin 2 × Fin 2 ↦ ((p.1.val : ℂ) + 1) * ((p.2.val : ℂ) + 1))
      (5 : ℂ)
      (fun x₁ x₂ : Fin 2 ↦ ((x₁.val : ℂ) + 1) * ((x₂.val : ℂ) + 1)) := by
  have hfac := isSiegelWeilPullback_factorized
    (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))
    (fun x : Fin 2 ↦ ((x.val : ℂ) + 1)) (fun x : Fin 2 ↦ ((x.val : ℂ) + 1))
    (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (fun y : Fin 2 ↦ ((y.val : ℂ) + 1))
  have hconst :
      (∫ y : Fin 2, (((y.val : ℂ) + 1) * starRingEnd ℂ ((y.val : ℂ) + 1)) ∂Measure.count) = 5 := by
    rw [count_fin2_integral]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_add, map_one, map_zero]
    norm_num
  filter_upwards [hfac] with p hp
  have hconj : starRingEnd ℂ ((p.2.val : ℂ) + 1) = (p.2.val : ℂ) + 1 := by simp
  rw [hp, hconst, hconj]

/-- **0-Binder Ground Evaluation of `twoStepFiniteStaircase`**: verifies Witt-tower step matching,
unitary staircase characters, regularized Siegel-Weil pullback, doubling shift sum $-1$, closed
2-step lift values $\Theta^{(2)}(f)(0) = -625$ and $\Theta^{(2)}(f)(1) = -1250$, seesaw adjointness,
and exact auxiliary-character independence. -/
theorem twoStepFiniteStaircase_eval :
    SatisfiesWittTowerStepMatching twoStepFiniteStaircase ∧
    HasUnitaryStaircaseCharacters twoStepFiniteStaircase ∧
    SatisfiesRegularizedSiegelWeil twoStepFiniteStaircase ∧
    (∑ j : Fin 2, (twoStepFiniteStaircase.upDoublingShift j +
      twoStepFiniteStaircase.downDoublingShift j)) = (-1 : ℚ) ∧
    iteratedThetaLift twoStepFiniteStaircase
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (0 : Fin 2) = (-625 : ℂ) ∧
    iteratedThetaLift twoStepFiniteStaircase
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (1 : Fin 2) = (-1250 : ℂ) ∧
    twoStepFiniteStaircase.rowPairing (Fin.last 2)
      (iteratedThetaLift twoStepFiniteStaircase (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)))
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) =
      twoStepFiniteStaircase.rowPairing 0
        (fun y : Fin 2 ↦ ((y.val : ℂ) + 1))
        (iteratedDualThetaLift twoStepFiniteStaircase (fun y : Fin 2 ↦ ((y.val : ℂ) + 1))) ∧
    iteratedThetaLift
      (twoStepFiniteStaircase.withCharacters
        ![fun _ ↦ (1 : ℂ), fun _ ↦ (-Complex.I), fun _ ↦ (-1 : ℂ)]
        ![fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ)])
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) =
      iteratedThetaLift twoStepFiniteStaircase (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) := by
  have hW : SatisfiesWittTowerStepMatching twoStepFiniteStaircase := by
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
  have hU : HasUnitaryStaircaseCharacters twoStepFiniteStaircase := by
    refine ⟨?_, ?_⟩
    · intro j y; fin_cases j <;> simp
    · intro j x; fin_cases j <;> simp
  have hSW : SatisfiesRegularizedSiegelWeil twoStepFiniteStaircase :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ fin2_factorized_siegelWeil,
      fun _ ↦ fin2_factorized_siegelWeil, fun _ ↦ ⟨one_ne_zero, one_ne_zero⟩⟩
  have hsum : (∑ j : Fin 2, (twoStepFiniteStaircase.upDoublingShift j +
      twoStepFiniteStaircase.downDoublingShift j)) = (-1 : ℚ) := by
    rw [hW.sum_doublingShifts]; norm_num
  have hf_lift : ∀ y : Fin 2,
      iteratedThetaLift twoStepFiniteStaircase (fun t : Fin 2 ↦ ((t.val : ℂ) + 1)) y =
        (-625 : ℂ) * ((y.val : ℂ) + 1) := by
    intro y
    rw [iteratedThetaLift_eq_twisted_untwisted hU]
    have hstep0 : twoStepFiniteStaircase.untwistedStepThetaLift 0
        (fun y₀ : Fin 2 ↦ starRingEnd ℂ (twoStepFiniteStaircase.rowTwistChar 0 y₀) *
          ((y₀.val : ℂ) + 1)) =
        fun y₁ : Fin 2 ↦ (25 : ℂ) * ((y₁.val : ℂ) + 1) := by
      ext y₁
      unfold UnitarySeesawStaircase.untwistedStepThetaLift
      simp only [thetaLift_apply, Matrix.cons_val_zero, map_one, one_mul]
      have h1 : ∀ x : Fin 2,
          (∫ t : Fin 2, ((t.val : ℂ) + 1) * ((x.val : ℂ) + 1) * ((t.val : ℂ) + 1)
            ∂Measure.count) = (5 : ℂ) * ((x.val : ℂ) + 1) := by
        intro x; simpa using fin2_poly_integral 1 x
      simp_rw [h1]
      rw [count_fin2_integral]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      ring
    have hstep1 : twoStepFiniteStaircase.tail.untwistedStepThetaLift 0
        (fun y₁ : Fin 2 ↦ (25 : ℂ) * ((y₁.val : ℂ) + 1)) y =
        (625 : ℂ) * ((y.val : ℂ) + 1) := by
      unfold UnitarySeesawStaircase.untwistedStepThetaLift
      simp only [thetaLift_apply]
      have h1 : ∀ x : Fin 2,
          (∫ t : Fin 2, ((t.val : ℂ) + 1) * ((x.val : ℂ) + 1) * ((25 : ℂ) * ((t.val : ℂ) + 1))
            ∂Measure.count) = (125 : ℂ) * ((x.val : ℂ) + 1) := by
        intro x; simpa [show (5 : ℂ) * 25 = 125 by norm_num] using fin2_poly_integral 25 x
      simp_rw [h1]
      rw [count_fin2_integral]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      ring
    change twoStepFiniteStaircase.rowTwistChar (Fin.last 2) y *
      twoStepFiniteStaircase.tail.untwistedStepThetaLift 0
        (twoStepFiniteStaircase.untwistedStepThetaLift 0 _) y = _
    rw [hstep0, hstep1]
    have hlast : twoStepFiniteStaircase.rowTwistChar (Fin.last 2) y = -1 := rfl
    rw [hlast]; ring
  have hadj := iteratedThetaLift_petersson_adjoint hSW.1 hSW.2.1
    (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (fun y : Fin 2 ↦ ((y.val : ℂ) + 1))
    ⟨Integrable.of_finite, Integrable.of_finite,
      Integrable.of_finite, Integrable.of_finite, trivial⟩
  have hU' : HasUnitaryStaircaseCharacters
      (twoStepFiniteStaircase.withCharacters
        ![fun _ ↦ (1 : ℂ), fun _ ↦ (-Complex.I), fun _ ↦ (-1 : ℂ)]
        ![fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ)]) := by
    refine ⟨?_, ?_⟩
    · intro j y; fin_cases j <;> simp
    · intro j x; fin_cases j <;> simp
  have hchar := iteratedThetaLift_withCharacters_eq (D := twoStepFiniteStaircase)
    ![fun _ ↦ (1 : ℂ), fun _ ↦ (-Complex.I), fun _ ↦ (-1 : ℂ)]
    ![fun _ ↦ (1 : ℂ), fun _ ↦ (-1 : ℂ)] hU hU' rfl rfl (fun y : Fin 2 ↦ ((y.val : ℂ) + 1))
  refine ⟨hW, hU, hSW, hsum, ?_, ?_, hadj, hchar⟩
  · rw [hf_lift 0]; norm_num
  · rw [hf_lift 1]; norm_num

/-- **Drop-One Sharpness (Even Column Ranks)**: odd column rank $N_0 = 3$ breaks
`SatisfiesWittTowerStepMatching`. -/
theorem not_wittTowerMatching_of_odd_colRank :
    ¬ SatisfiesWittTowerStepMatching { twoStepFiniteStaircase with colRank := ![3, 2] } :=
  fun hW ↦ Nat.not_even_iff_odd.mpr ⟨1, rfl⟩ (hW.2.2.2.1 0)

/-- **Drop-One Sharpness (Definite Terminal Space)**: indefinite terminal signature ($q_2 = 1$)
breaks `SatisfiesWittTowerStepMatching`. -/
theorem not_wittTowerMatching_of_indefinite_terminal :
    ¬ SatisfiesWittTowerStepMatching
      { twoStepFiniteStaircase with
          colRank := ![4, 4], rowRank := ![5, 4, 3], sigPos := ![2, 2, 2], sigNeg := ![3, 2, 1] } :=
  fun hW ↦ Nat.one_ne_zero hW.2.2.1

/-- **Drop-One Sharpness (Strict Negative-Signature Descent)**: halting descent ($q_0 = q_1 = 1$)
breaks `SatisfiesWittTowerStepMatching`. -/
theorem not_wittTowerMatching_of_nondecreasing_sigNeg :
    ¬ SatisfiesWittTowerStepMatching
      { twoStepFiniteStaircase with
          rowRank := ![3, 3, 2], sigPos := ![2, 2, 2], sigNeg := ![1, 1, 0] } :=
  fun hW ↦ Nat.lt_irrefl 1 (hW.2.2.2.2.2.1 0)

/-- **Drop-One Sharpness (Unitarity of Auxiliary Column Characters)**: replacing $\psi_0 \equiv -1$
by the non-unitary character $\psi_0 \equiv 2$ rescales the step-0 theta lift by $4 \ne 1$. -/
theorem not_stepThetaLift_charIndependent_of_nonUnitary_colChar :
    (twoStepFiniteStaircase.withCharacters
      twoStepFiniteStaircase.rowTwistChar
      ![fun _ ↦ (2 : ℂ), fun _ ↦ Complex.I]).stepThetaLift 0
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (0 : Fin 2) ≠
    twoStepFiniteStaircase.stepThetaLift 0
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (0 : Fin 2) := by
  have hbase : twoStepFiniteStaircase.stepThetaLift 0
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (0 : Fin 2) = (25 : ℂ) * Complex.I := by
    rw [stepThetaLift_eq_twisted_untwisted twoStepFiniteStaircase_eval.2.1 0]
    unfold UnitarySeesawStaircase.untwistedStepThetaLift
    have hχ0 : twoStepFiniteStaircase.rowTwistChar (Fin.castSucc 0) = fun _ ↦ (1 : ℂ) := rfl
    have hχ1 : twoStepFiniteStaircase.rowTwistChar (Fin.succ 0) (0 : Fin 2) = Complex.I := rfl
    rw [hχ0, hχ1]
    simp only [thetaLift_apply, map_one, one_mul]
    have h1 : ∀ x : Fin 2,
        (∫ t : Fin 2, ((t.val : ℂ) + 1) * ((x.val : ℂ) + 1) * ((t.val : ℂ) + 1)
          ∂Measure.count) = (5 : ℂ) * ((x.val : ℂ) + 1) := by
      intro x; simpa using fin2_poly_integral 1 x
    simp_rw [h1]
    rw [count_fin2_integral]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    ring
  have hbad : (twoStepFiniteStaircase.withCharacters
      twoStepFiniteStaircase.rowTwistChar
      ![fun _ ↦ (2 : ℂ), fun _ ↦ Complex.I]).stepThetaLift 0
      (fun y : Fin 2 ↦ ((y.val : ℂ) + 1)) (0 : Fin 2) = (100 : ℂ) * Complex.I := by
    unfold UnitarySeesawStaircase.stepThetaLift UnitarySeesawStaircase.downThetaLift
      UnitarySeesawStaircase.upThetaLift UnitarySeesawStaircase.twistedDownKernel
      UnitarySeesawStaircase.twistedUpKernel
    simp only [thetaLift_apply]
    have h1 : ∀ x : Fin 2,
        (∫ t : Fin 2, starRingEnd ℂ ((![fun _ : Fin 2 ↦ (1 : ℂ), fun _ ↦ Complex.I,
            fun _ ↦ (-1 : ℂ)] : Fin 3 → Fin 2 → ℂ) (Fin.castSucc 0) t) *
          (![fun _ : Fin 2 ↦ (2 : ℂ), fun _ ↦ Complex.I] : Fin 2 → Fin 2 → ℂ) 0 x *
          (((t.val : ℂ) + 1) * ((x.val : ℂ) + 1)) * ((t.val : ℂ) + 1)
          ∂Measure.count) = (10 : ℂ) * ((x.val : ℂ) + 1) := by
      intro x
      rw [count_fin2_integral]
      have h00 : (![fun _ : Fin 2 ↦ (1 : ℂ), fun _ ↦ Complex.I, fun _ ↦ (-1 : ℂ)] :
          Fin 3 → Fin 2 → ℂ) (Fin.castSucc 0) 0 = 1 := rfl
      have h01 : (![fun _ : Fin 2 ↦ (1 : ℂ), fun _ ↦ Complex.I, fun _ ↦ (-1 : ℂ)] :
          Fin 3 → Fin 2 → ℂ) (Fin.castSucc 0) 1 = 1 := rfl
      have hψ0 : (![fun _ : Fin 2 ↦ (2 : ℂ), fun _ ↦ Complex.I] : Fin 2 → Fin 2 → ℂ) 0 x = 2 := rfl
      rw [h00, h01, hψ0]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_one]; ring
    simp_rw [h1]
    rw [count_fin2_integral]
    have hχ1 : (![fun _ : Fin 2 ↦ (1 : ℂ), fun _ ↦ Complex.I, fun _ ↦ (-1 : ℂ)] :
        Fin 3 → Fin 2 → ℂ) (Fin.succ 0) (0 : Fin 2) = Complex.I := rfl
    have hψ0 : ∀ x : Fin 2,
        (![fun _ : Fin 2 ↦ (2 : ℂ), fun _ ↦ Complex.I] : Fin 2 → Fin 2 → ℂ) 0 x = 2 := fun _ ↦ rfl
    rw [hχ1, hψ0 0, hψ0 1]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, map_ofNat]
    ring
  rw [hbad, hbase]
  intro heq
  rcases mul_eq_zero.mp (show (75 : ℂ) * Complex.I = 0 by linear_combination heq) with h | h
  · norm_num at h
  · exact Complex.I_ne_zero h

private lemma integrable_ite_eq_nat (k : ℕ) (c : ℂ) :
    Integrable (fun n : ℕ ↦ if n = k then c else 0) Measure.count := by
  have hEq : (fun n : ℕ ↦ if n = k then c else 0) = Set.indicator {k} (fun _ ↦ c) := by
    ext n; by_cases h : n = k <;> simp [h]
  rw [hEq, integrable_indicator_iff (measurableSet_singleton k)]
  exact integrableOn_singleton (hfx := eNorm_ne_top) (hx := by simp)

private lemma integral_ite_eq_nat (k : ℕ) (c : ℂ) :
    (∫ n : ℕ, (if n = k then c else 0) ∂Measure.count) = c := by
  have hEq : (fun n : ℕ ↦ if n = k then c else 0) = Set.indicator {k} (fun _ ↦ c) := by
    ext n; by_cases h : n = k <;> simp [h]
  rw [hEq, integral_indicator (measurableSet_singleton k)]; simp

private def countStepKernel (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then (1 : ℂ) else if p.1 + 1 = p.2 then (-1 : ℂ) else 0

private lemma countStepKernel_sum_left (n : ℕ) :
    ∫ k : ℕ, countStepKernel (k, n) ∂Measure.count = if n = 0 then (1 : ℂ) else 0 := by
  cases n with
  | zero =>
    have hEq : (fun k : ℕ ↦ countStepKernel (k, 0)) = fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      ext k; simp [countStepKernel]
    rw [hEq, integral_ite_eq_nat]; simp
  | succ m =>
    have hEq : (fun k : ℕ ↦ countStepKernel (k, m + 1)) =
        fun k : ℕ ↦ (if k = m + 1 then (1 : ℂ) else 0) + (if k = m then (-1 : ℂ) else 0) := by
      ext k
      by_cases h1 : k = m + 1
      · simp [countStepKernel, h1]
      · by_cases h2 : k = m
        · simp [countStepKernel, h2]
        · simp [countStepKernel, h1, h2]
    rw [hEq, integral_add (integrable_ite_eq_nat (m + 1) 1) (integrable_ite_eq_nat m (-1)),
      integral_ite_eq_nat, integral_ite_eq_nat]
    simp

private lemma countStepKernel_sum_right (k : ℕ) :
    ∫ n : ℕ, starRingEnd ℂ (countStepKernel (k, n)) ∂Measure.count = 0 := by
  have hEq : (fun n : ℕ ↦ starRingEnd ℂ (countStepKernel (k, n))) =
      fun n : ℕ ↦ (if n = k then (1 : ℂ) else 0) + (if n = k + 1 then (-1 : ℂ) else 0) := by
    ext n
    by_cases h1 : n = k
    · simp [countStepKernel, h1]
    · by_cases h2 : n = k + 1
      · simp [countStepKernel, h2]
      · have h3 : k ≠ n := Ne.symm h1
        have h4 : k + 1 ≠ n := Ne.symm h2
        simp [countStepKernel, h1, h2, h3, h4]
  rw [hEq, integral_add (integrable_ite_eq_nat k 1) (integrable_ite_eq_nat (k + 1) (-1)),
    integral_ite_eq_nat, integral_ite_eq_nat]
  ring

private lemma countStepKernel_int_left (n : ℕ) :
    Integrable (fun k : ℕ ↦ countStepKernel (k, n)) Measure.count := by
  cases n with
  | zero =>
    have hEq : (fun k : ℕ ↦ countStepKernel (k, 0)) = fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      ext k; simp [countStepKernel]
    rw [hEq]; exact integrable_ite_eq_nat 0 1
  | succ m =>
    have hEq : (fun k : ℕ ↦ countStepKernel (k, m + 1)) =
        fun k : ℕ ↦ (if k = m + 1 then (1 : ℂ) else 0) + (if k = m then (-1 : ℂ) else 0) := by
      ext k
      by_cases h1 : k = m + 1
      · simp [countStepKernel, h1]
      · by_cases h2 : k = m
        · simp [countStepKernel, h2]
        · simp [countStepKernel, h1, h2]
    rw [hEq]; exact (integrable_ite_eq_nat (m + 1) 1).add (integrable_ite_eq_nat m (-1))

private lemma countStepKernel_int_right (k : ℕ) :
    Integrable (fun n : ℕ ↦ starRingEnd ℂ (countStepKernel (k, n))) Measure.count := by
  have hEq : (fun n : ℕ ↦ starRingEnd ℂ (countStepKernel (k, n))) =
      fun n : ℕ ↦ (if n = k then (1 : ℂ) else 0) + (if n = k + 1 then (-1 : ℂ) else 0) := by
    ext n
    by_cases h1 : n = k
    · simp [countStepKernel, h1]
    · by_cases h2 : n = k + 1
      · simp [countStepKernel, h2]
      · simp [countStepKernel, h1, h2, Ne.symm h1, Ne.symm h2]
  rw [hEq]; exact (integrable_ite_eq_nat k 1).add (integrable_ite_eq_nat (k + 1) (-1))

/-- **Drop-One Sharpness (Joint Integrability in Seesaw Adjoint Transfer)**: on
$(\mathbb{N}, \mathrm{Measure.count})$, there exists a 1-step $s$-finite unitary staircase whose
pointwise 1D lift slices and outer pairings are all `Integrable`, yet joint integrability
`TowerAdjointIntegrable` fails and seesaw adjoint transfer mismatches ($1 \ne 0$). -/
theorem exists_stepSeesaw_adjoint_mismatch_without_integrability :
    ∃ (D : UnitarySeesawStaircaseDatum.{0} 1)
      (f : D.rowSpace 0 → ℂ) (g : D.rowSpace (Fin.last 1) → ℂ),
      SatisfiesWittTowerStepMatching D ∧
      HasUnitaryStaircaseCharacters D ∧
      (∀ j : Fin 2, @SFinite (D.rowSpace j) (D.rowMeas j) (D.rowMeasure j)) ∧
      (∀ j : Fin 1, @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j)) ∧
      (∀ x : D.colSpace 0, let _ := D.rowMeas 0;
        Integrable (fun y ↦ D.twistedUpKernel 0 (y, x) * f y) (D.rowMeasure 0)) ∧
      (∀ y : D.rowSpace (Fin.succ 0), let _ := D.colMeas 0;
        Integrable (fun x ↦ D.twistedDownKernel 0 (x, y) * D.upThetaLift 0 f x)
          (D.colMeasure 0)) ∧
      (∀ x : D.colSpace 0, let _ := D.rowMeas (Fin.succ 0);
        Integrable (fun y ↦ starRingEnd ℂ (D.twistedDownKernel 0 (x, y)) * g y)
          (D.rowMeasure (Fin.succ 0))) ∧
      (∀ y : D.rowSpace 0, let _ := D.colMeas 0;
        Integrable (fun x ↦ starRingEnd ℂ (D.twistedUpKernel 0 (y, x)) * D.downDualThetaLift 0 g x)
          (D.colMeasure 0)) ∧
      (let _ := D.rowMeas (Fin.last 1);
        Integrable (fun y ↦ iteratedThetaLift D f y * starRingEnd ℂ (g y))
          (D.rowMeasure (Fin.last 1))) ∧
      (let _ := D.rowMeas 0;
        Integrable (fun y ↦ f y * starRingEnd ℂ (iteratedDualThetaLift D g y))
          (D.rowMeasure 0)) ∧
      ¬ TowerAdjointIntegrable D f g ∧
      D.rowPairing (Fin.last 1) (iteratedThetaLift D f) g = 1 ∧
      D.rowPairing 0 f (iteratedDualThetaLift D g) = 0 ∧
      D.rowPairing (Fin.last 1) (iteratedThetaLift D f) g ≠
        D.rowPairing 0 f (iteratedDualThetaLift D g) := by
  let D : UnitarySeesawStaircaseDatum.{0} 1 := {
    colRank := ![2], rowRank := ![3, 2], sigPos := ![2, 2], sigNeg := ![1, 0]
    rowSpace := fun _ ↦ ℕ, colSpace := fun _ ↦ ℕ
    rowMeas := fun _ ↦ inferInstance, colMeas := fun _ ↦ inferInstance
    rowMeasure := fun _ ↦ Measure.count, colMeasure := fun _ ↦ Measure.count
    upKernel := fun _ p ↦ if p.1 = p.2 then (1 : ℂ) else 0
    downKernel := fun _ p ↦ countStepKernel p
    rowTwistChar := fun _ _ ↦ (1 : ℂ), colTwistChar := fun _ _ ↦ (1 : ℂ)
    upSiegelWeilConst := fun _ ↦ 1, downSiegelWeilConst := fun _ ↦ 1
    upDoublingKernel := fun _ _ _ ↦ 0, downDoublingKernel := fun _ _ _ ↦ 0
    upLocalDoublingZeta := fun _ ↦ 1, downLocalDoublingZeta := fun _ ↦ 1
    upGlobalDoublingL := fun _ ↦ 1, downGlobalDoublingL := fun _ ↦ 1
    upNormalizer := fun _ ↦ 1, downNormalizer := fun _ ↦ 1
  }
  have hW : SatisfiesWittTowerStepMatching D :=
    ⟨fun j ↦ by fin_cases j <;> decide, fun j ↦ by fin_cases j <;> decide, rfl,
     fun j ↦ by fin_cases j; exact ⟨1, rfl⟩, fun j ↦ by fin_cases j; decide,
     fun j ↦ by fin_cases j; decide, fun j ↦ by fin_cases j; decide⟩
  have hU : HasUnitaryStaircaseCharacters D := ⟨fun _ _ ↦ by simp [D], fun _ _ ↦ by simp [D]⟩
  have hSRow : ∀ j : Fin 2, @SFinite (D.rowSpace j) (D.rowMeas j) (D.rowMeasure j) :=
    fun _ ↦ inferInstance
  have hSCol : ∀ j : Fin 1, @SFinite (D.colSpace j) (D.colMeas j) (D.colMeasure j) :=
    fun _ ↦ inferInstance
  have hup : ∀ x : ℕ, D.upThetaLift 0 (fun _ ↦ (1 : ℂ)) x = 1 := by
    intro x
    unfold UnitarySeesawStaircase.upThetaLift UnitarySeesawStaircase.twistedUpKernel
    simp only [D, thetaLift_apply, map_one, one_mul, mul_one]
    exact integral_ite_eq_nat x 1
  have hstep : ∀ y : ℕ, iteratedThetaLift D (fun _ ↦ (1 : ℂ)) y =
      if y = 0 then (1 : ℂ) else 0 := by
    intro y
    change D.downThetaLift 0 (D.upThetaLift 0 (fun _ ↦ (1 : ℂ))) y = _
    unfold UnitarySeesawStaircase.downThetaLift UnitarySeesawStaircase.twistedDownKernel
    simp only [thetaLift_apply]; simp_rw [hup]
    simpa [D] using countStepKernel_sum_left y
  have hdownDual : ∀ x : ℕ, D.downDualThetaLift 0 (fun _ ↦ (1 : ℂ)) x = 0 := by
    intro x
    unfold UnitarySeesawStaircase.downDualThetaLift UnitarySeesawStaircase.twistedDownKernel
    simp only [D, dualThetaLift_apply, map_one, one_mul, mul_one]
    exact countStepKernel_sum_right x
  have hdual : ∀ y : ℕ, iteratedDualThetaLift D (fun _ ↦ (1 : ℂ)) y = 0 := by
    intro y
    change D.upDualThetaLift 0 (D.downDualThetaLift 0 (fun _ ↦ (1 : ℂ))) y = 0
    unfold UnitarySeesawStaircase.upDualThetaLift
    simp only [dualThetaLift_apply]; simp_rw [hdownDual]; simp [D]
  have hL : D.rowPairing (Fin.last 1) (iteratedThetaLift D (fun _ ↦ 1)) (fun _ ↦ 1) = 1 := by
    unfold UnitarySeesawStaircase.rowPairing
    rw [peterssonPairing_def]; simp_rw [hstep]; simp only [D, map_one, mul_one]
    exact integral_ite_eq_nat 0 1
  have hR : D.rowPairing 0 (fun _ ↦ 1) (iteratedDualThetaLift D (fun _ ↦ 1)) = 0 := by
    unfold UnitarySeesawStaircase.rowPairing
    rw [peterssonPairing_def]; simp_rw [hdual]; simp [D]
  have hNe : D.rowPairing (Fin.last 1) (iteratedThetaLift D (fun _ ↦ 1)) (fun _ ↦ 1) ≠
      D.rowPairing 0 (fun _ ↦ 1) (iteratedDualThetaLift D (fun _ ↦ 1)) := by
    rw [hL, hR]; exact one_ne_zero
  have hNotAdj : ¬ TowerAdjointIntegrable D (fun _ ↦ 1) (fun _ ↦ 1) :=
    fun hAdj ↦ hNe (iteratedThetaLift_petersson_adjoint hSRow hSCol (fun _ ↦ 1) (fun _ ↦ 1) hAdj)
  have hInt1 : ∀ x : ℕ,
      Integrable (fun y ↦ D.twistedUpKernel 0 (y, x) * (1 : ℂ)) Measure.count := fun x ↦ by
    unfold UnitarySeesawStaircase.twistedUpKernel
    simpa [D] using integrable_ite_eq_nat x 1
  have hInt2 : ∀ y : ℕ,
      Integrable (fun x ↦ D.twistedDownKernel 0 (x, y) * D.upThetaLift 0 (fun _ ↦ 1) x)
        Measure.count := fun y ↦ by
    unfold UnitarySeesawStaircase.twistedDownKernel
    simp_rw [hup]; simpa [D] using countStepKernel_int_left y
  have hInt3 : ∀ x : ℕ,
      Integrable (fun y ↦ starRingEnd ℂ (D.twistedDownKernel 0 (x, y)) * (1 : ℂ))
        Measure.count := fun x ↦ by
    unfold UnitarySeesawStaircase.twistedDownKernel
    simpa [D] using countStepKernel_int_right x
  have hInt4 : ∀ y : ℕ,
      Integrable (fun x ↦ starRingEnd ℂ (D.twistedUpKernel 0 (y, x)) *
        D.downDualThetaLift 0 (fun _ ↦ 1) x) Measure.count := fun y ↦ by
    simp_rw [hdownDual]; simp
  have hIntOutL : Integrable (fun y : ℕ ↦ iteratedThetaLift D (fun _ ↦ 1) y * starRingEnd ℂ 1)
      Measure.count := by
    simp_rw [hstep]; simpa using integrable_ite_eq_nat 0 1
  have hIntOutR : Integrable (fun y : ℕ ↦ (1 : ℂ) * starRingEnd ℂ (iteratedDualThetaLift D
      (fun _ ↦ 1) y)) Measure.count := by
    simp_rw [hdual]; simp
  exact ⟨D, fun _ ↦ 1, fun _ ↦ 1, hW, hU, hSRow, hSCol, hInt1, hInt2, hInt3, hInt4,
    hIntOutL, hIntOutR, hNotAdj, hL, hR, hNe⟩

end PaperLib.UnitaryWeil

end
