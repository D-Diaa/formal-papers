/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Density
public import TauCeti.Probability.Moments.Covariance
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.LinearAlgebra.TensorProduct.Kronecker
public import PaperLib.Probability.Distributions.MultivariateAsymmetricLaplace
public import PaperLib.Probability.Distributions.TensorNormal

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Density

/-!
# Tensor Variance–Gamma Distributions

This module defines the order-`D` tensor variance–gamma (tensor generalized asymmetric Laplace)
distribution `\mathcal{TVG}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \mathcal{A}, \Sigma_0, \dots,
\Sigma_{D-1}, \lambda)` (`ProbabilityTheory.tensorVarianceGammaMeasure`) and its real- and
`ℝ≥0∞`-valued Lebesgue densities (`ProbabilityTheory.tensorVarianceGammaPDFReal`,
`ProbabilityTheory.tensorVarianceGammaPDF`) on `PaperLib.RealTensor D n`, constructed via the
shifted Gamma–Gaussian scale mixture `\mathcal{M} + W \mathcal{A} + \sqrt{W}\,\mathcal{Z}` with
independent `W ~ gammaMeasure lam 1` and `\mathcal{Z} ~ tensorNormalMeasure 0 S`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.tensorVarianceGammaPDFReal`, `ProbabilityTheory.tensorVarianceGammaPDF`:
  real- and `ℝ≥0∞`-valued modified-Bessel Lebesgue densities on `PaperLib.RealTensor D n`.
* `ProbabilityTheory.tensorVarianceGammaMeasure`: shifted Gamma–tensor normal scale-mixture
  measure on `PaperLib.RealTensor D n`.

## Main results

* `ProbabilityTheory.tensorVarianceGammaPDFReal_def`,
  `ProbabilityTheory.tensorVarianceGammaPDF_def`,
  `ProbabilityTheory.tensorVarianceGammaPDF_eq_ofReal`,
  `ProbabilityTheory.tensorVarianceGammaPDFReal_of_posDef`,
  `ProbabilityTheory.tensorVarianceGammaPDFReal_of_not`,
  `ProbabilityTheory.tensorVarianceGammaPDFReal_nonneg`,
  `ProbabilityTheory.tensorVarianceGammaPDFReal_pos`,
  `ProbabilityTheory.tensorVarianceGammaPDF_pos`,
  `ProbabilityTheory.toReal_tensorVarianceGammaPDF`,
  `ProbabilityTheory.tensorVarianceGammaPDF_ne_top`,
  `ProbabilityTheory.tensorVarianceGammaPDF_lt_top`,
  `ProbabilityTheory.measurable_tensorVarianceGammaPDFReal`,
  `ProbabilityTheory.measurable_tensorVarianceGammaPDF`: density unfolding, positivity away from
  `M`, nonnegativity, finiteness, and `@[fun_prop]` measurability APIs.
* `ProbabilityTheory.tensorVarianceGammaMeasure_def`,
  `ProbabilityTheory.tensorVarianceGammaMeasure_of_posSemidef`,
  `ProbabilityTheory.tensorVarianceGammaMeasure_of_not`,
  `ProbabilityTheory.tensorVarianceGammaMeasure_zero_left`,
  `ProbabilityTheory.isProbabilityMeasure_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_tensorVarianceGammaMeasure_iff`,
  `ProbabilityTheory.IndepFun.hasLaw_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.identDistrib_scaleMixture_of_hasLaw_tensorVarianceGammaMeasure`: probability
  measure characterizations and shifted Gamma–tensor normal stochastic representation.
* `ProbabilityTheory.charFun_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.charFun_tensorVarianceGammaMeasure_eq_div`,
  `ProbabilityTheory.hasLaw_tensorVarianceGammaMeasure_iff_charFun`: characteristic function and
  Fourier uniqueness.
* `ProbabilityTheory.memLp_id_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.integrable_id_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.integral_id_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.integral_of_hasLaw_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.covMatrix_tensorVarianceGammaMeasure`: `L²` integrability, mean
  `M + lam • A`, and covariance `lam • (Matrix.piKronecker S + Matrix.vecMulVec A.ofLp A.ofLp)`.
* `ProbabilityTheory.map_vecMeasurableEquiv_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.map_vecMeasurableEquiv_tensorVarianceGammaMeasure_zero_left`: co-lexicographic
  vectorization bridge to `multivariateGenAsymmetricLaplaceMeasure`.
* `ProbabilityTheory.tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal`,
  `ProbabilityTheory.tensorVarianceGammaMeasure_eq_withDensity`,
  `ProbabilityTheory.integrable_tensorVarianceGammaPDFReal`,
  `ProbabilityTheory.lintegral_tensorVarianceGammaPDF_eq_one`,
  `ProbabilityTheory.integral_tensorVarianceGammaPDFReal_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.pdf_eq_tensorVarianceGammaPDF_of_hasLaw_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.rnDeriv_tensorVarianceGammaMeasure`,
  `ProbabilityTheory.hasLaw_tensorVarianceGammaMeasure_iff_pdf`: Lebesgue density identification via
  translation invariance of Lebesgue volume.
* `ProbabilityTheory.witnessTensorVarianceGamma_properties`: concrete `2 × 3 × 2` asymmetric
  non-diagonal witness built from `PaperLib.Matrix.orderThreeKronWitness` and
  `PaperLib.RealTensor.orderThreeKronTensor`.

## References

* P. D. Hoff, "Separable covariance arrays via the Tucker product, with applications to
  multivariate relational data", *Bayesian Analysis* **6** (2011), no. 2, 179–196,
  `doi:10.1214/11-ba606`.
* E. Seneta, "Fitting the variance-gamma model to financial data", *J. Appl. Probab.* **41**
  (2004), no. A, 177–187, `doi:10.1017/s0021900200112288`.
* R. Finlay and E. Seneta, "Stationary-increment Student and variance-gamma processes",
  *J. Appl. Probab.* **43** (2006), no. 2, 441–453, `doi:10.1017/s0021900200001741`.
* S. Kotz, T. J. Kozubowski, and K. Podgórski, *The Laplace Distribution and Generalizations*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0173-1`.
* S. Kotz, N. Balakrishnan, and N. L. Johnson, *Continuous Multivariate Distributions*, Vol. 1,
  Wiley, New York, 2000, `doi:10.1002/0471722065`.

## Tags

tensor variance-gamma distribution, tensor generalized asymmetric Laplace, Kronecker covariance,
scale mixture, Bessel density
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Real Set
open scoped ENNReal Kronecker NNReal RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

open PaperLib (RealTensor)

/-! ### Private algebraic helpers -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rpow_one_div_two_det_piKronecker {D : ℕ} {n : Fin D → ℕ}
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    (Matrix.piKronecker S).det ^ (1 / 2 : ℝ) =
      ∏ i : Fin D, (S i).det ^ (((∏ j : Fin D, n j : ℕ) : ℝ) / (2 * (n i : ℝ))) := by
  set nStar : ℕ := ∏ j : Fin D, n j
  rw [PaperLib.Matrix.det_piKronecker_of_pos hn S,
    finset_prod_rpow Finset.univ _ (fun i _ ↦ pow_nonneg (hS i).det_pos.le _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_natCast ((S i).det) (nStar / n i), ← Real.rpow_mul (hS i).det_pos.le]
  congr 1
  have hdvd : n i ∣ nStar := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have hni : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  rw [Nat.cast_div hdvd hni]
  ring

/-! ### Real- and `ℝ≥0∞`-valued densities -/

/-- The real-valued Lebesgue density of the order-`D` tensor variance–gamma distribution
`\mathcal{TVG}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \mathcal{A}, \Sigma_0, \dots, \Sigma_{D-1},
\lambda)` on `RealTensor D n`, returning `0` unless every mode covariance `S i` is positive
definite, every mode dimension `n i` is positive, and `0 < lam`. -/
@[expose] def tensorVarianceGammaPDFReal {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) : ℝ :=
  @ite ℝ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam) (Classical.propDecidable _)
    (let nStar : ℕ := ∏ i : Fin D, n i
     let invKron := Matrix.piKronecker (fun i ↦ (S i)⁻¹)
     let dX := (X - M).ofLp
     let quadX := dX ⬝ᵥ invKron *ᵥ dX
     let quadA := A.ofLp ⬝ᵥ invKron *ᵥ A.ofLp
     let bil := dX ⬝ᵥ invKron *ᵥ A.ofLp
     2 * Real.exp bil /
       ((2 * Real.pi) ^ ((nStar : ℝ) / 2) * Real.Gamma lam *
         ∏ i : Fin D, (S i).det ^ ((nStar : ℝ) / (2 * (n i : ℝ)))) *
       (quadX / (2 + quadA)) ^ (lam / 2 - (nStar : ℝ) / 4) *
       Real.besselK (lam - (nStar : ℝ) / 2) (Real.sqrt ((2 + quadA) * quadX)))
    0

/-- The `ℝ≥0∞`-valued Lebesgue density of the order-`D` tensor variance–gamma distribution. -/
@[expose] def tensorVarianceGammaPDF {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    ℝ≥0∞ :=
  ENNReal.ofReal (tensorVarianceGammaPDFReal M A S lam X)

/-- Unfolding formula for `tensorVarianceGammaPDFReal`. -/
theorem tensorVarianceGammaPDFReal_def {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    tensorVarianceGammaPDFReal M A S lam X =
      @ite ℝ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam) (Classical.propDecidable _)
        (let nStar : ℕ := ∏ i : Fin D, n i
         let invKron := Matrix.piKronecker (fun i ↦ (S i)⁻¹)
         let dX := (X - M).ofLp
         let quadX := dX ⬝ᵥ invKron *ᵥ dX
         let quadA := A.ofLp ⬝ᵥ invKron *ᵥ A.ofLp
         let bil := dX ⬝ᵥ invKron *ᵥ A.ofLp
         2 * Real.exp bil /
           ((2 * Real.pi) ^ ((nStar : ℝ) / 2) * Real.Gamma lam *
             ∏ i : Fin D, (S i).det ^ ((nStar : ℝ) / (2 * (n i : ℝ)))) *
           (quadX / (2 + quadA)) ^ (lam / 2 - (nStar : ℝ) / 4) *
           Real.besselK (lam - (nStar : ℝ) / 2) (Real.sqrt ((2 + quadA) * quadX)))
        0 := rfl

/-- Unfolding formula for `tensorVarianceGammaPDF`. -/
theorem tensorVarianceGammaPDF_def {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    tensorVarianceGammaPDF M A S lam X =
      ENNReal.ofReal (tensorVarianceGammaPDFReal M A S lam X) := rfl

/-- `tensorVarianceGammaPDF` as `ENNReal.ofReal` of the real density. -/
theorem tensorVarianceGammaPDF_eq_ofReal {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    tensorVarianceGammaPDF M A S lam X =
      ENNReal.ofReal (tensorVarianceGammaPDFReal M A S lam X) := rfl

/-- Closed-form expression for `tensorVarianceGammaPDFReal` when every `S i` is positive definite,
every `n i` is positive, and `0 < lam`. -/
@[simp, grind =]
theorem tensorVarianceGammaPDFReal_of_posDef {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    (X : RealTensor D n) :
    tensorVarianceGammaPDFReal M A S lam X =
      let nStar : ℕ := ∏ i : Fin D, n i
      let invKron := Matrix.piKronecker (fun i ↦ (S i)⁻¹)
      let dX := (X - M).ofLp
      let quadX := dX ⬝ᵥ invKron *ᵥ dX
      let quadA := A.ofLp ⬝ᵥ invKron *ᵥ A.ofLp
      let bil := dX ⬝ᵥ invKron *ᵥ A.ofLp
      2 * Real.exp bil /
        ((2 * Real.pi) ^ ((nStar : ℝ) / 2) * Real.Gamma lam *
          ∏ i : Fin D, (S i).det ^ ((nStar : ℝ) / (2 * (n i : ℝ)))) *
        (quadX / (2 + quadA)) ^ (lam / 2 - (nStar : ℝ) / 4) *
        Real.besselK (lam - (nStar : ℝ) / 2) (Real.sqrt ((2 + quadA) * quadX)) := by
  classical
  exact ite_eq_left ⟨hS, hn, hlam⟩

/-- `tensorVarianceGammaPDFReal` vanishes outside
`(∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam`. -/
@[simp, grind =]
theorem tensorVarianceGammaPDFReal_of_not {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {lam : ℝ}
    (h : ¬ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam)) (X : RealTensor D n) :
    tensorVarianceGammaPDFReal M A S lam X = 0 := by
  classical
  exact ite_eq_right h

/-- Pointwise bridge relating `tensorVarianceGammaPDFReal M A S lam X` to
`multivariateGenAsymmetricLaplacePDFReal A (Matrix.piKronecker S) lam (X - M)`. -/
theorem tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal
    {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    (X : RealTensor D n) :
    tensorVarianceGammaPDFReal M A S lam X =
      multivariateGenAsymmetricLaplacePDFReal A (Matrix.piKronecker S) lam (X - M) := by
  rw [tensorVarianceGammaPDFReal_of_posDef M A hS hn hlam X,
    multivariateGenAsymmetricLaplacePDFReal_of_posDef A (Matrix.PosDef.piKronecker hS) hlam
      (X - M)]
  dsimp only
  rw [PaperLib.Matrix.inv_piKronecker, rpow_one_div_two_det_piKronecker hS hn]
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- `tensorVarianceGammaPDFReal` is everywhere nonnegative. -/
theorem tensorVarianceGammaPDFReal_nonneg {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    0 ≤ tensorVarianceGammaPDFReal M A S lam X := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam
  · rw [tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal
      M A h.1 h.2.1 h.2.2 X]
    exact multivariateGenAsymmetricLaplacePDFReal_nonneg A (Matrix.piKronecker S) lam (X - M)
  · rw [tensorVarianceGammaPDFReal_of_not M A h X]

/-- `tensorVarianceGammaPDFReal` is strictly positive away from `M` whenever every `S i` is
positive definite, every `n i` is positive, and `0 < lam`. -/
theorem tensorVarianceGammaPDFReal_pos {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    {X : RealTensor D n} (hXM : X ≠ M) :
    0 < tensorVarianceGammaPDFReal M A S lam X := by
  rw [tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal M A hS hn hlam X]
  exact multivariateGenAsymmetricLaplacePDFReal_pos A (Matrix.PosDef.piKronecker hS) hlam
    (sub_ne_zero.mpr hXM)

/-- `tensorVarianceGammaPDF` is strictly positive away from `M` whenever every `S i` is
positive definite, every `n i` is positive, and `0 < lam`. -/
theorem tensorVarianceGammaPDF_pos {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    {X : RealTensor D n} (hXM : X ≠ M) :
    0 < tensorVarianceGammaPDF M A S lam X :=
  ENNReal.ofReal_pos.mpr (tensorVarianceGammaPDFReal_pos M A hS hn hlam hXM)

/-- `ENNReal.toReal` recovers `tensorVarianceGammaPDFReal`. -/
@[simp]
theorem toReal_tensorVarianceGammaPDF {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    (tensorVarianceGammaPDF M A S lam X).toReal = tensorVarianceGammaPDFReal M A S lam X :=
  ENNReal.toReal_ofReal (tensorVarianceGammaPDFReal_nonneg M A S lam X)

/-- `tensorVarianceGammaPDF` never takes the value `⊤`. -/
@[simp]
theorem tensorVarianceGammaPDF_ne_top {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    tensorVarianceGammaPDF M A S lam X ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `tensorVarianceGammaPDF` is everywhere finite (`< ⊤`). -/
theorem tensorVarianceGammaPDF_lt_top {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) (X : RealTensor D n) :
    tensorVarianceGammaPDF M A S lam X < ⊤ :=
  ENNReal.ofReal_lt_top

/-- Measurability of `tensorVarianceGammaPDFReal M A S lam`. -/
@[fun_prop]
theorem measurable_tensorVarianceGammaPDFReal {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    Measurable (tensorVarianceGammaPDFReal M A S lam) := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam
  · have hfun : tensorVarianceGammaPDFReal M A S lam =
        (multivariateGenAsymmetricLaplacePDFReal A (Matrix.piKronecker S) lam) ∘
          fun X : RealTensor D n ↦ X - M :=
      funext fun X ↦
        tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal M A h.1 h.2.1 h.2.2 X
    rw [hfun]
    exact (measurable_multivariateGenAsymmetricLaplacePDFReal A (Matrix.piKronecker S) lam).comp
      (by fun_prop)
  · rw [funext (tensorVarianceGammaPDFReal_of_not M A h)]
    exact measurable_const

/-- Measurability of `tensorVarianceGammaPDF M A S lam`. -/
@[fun_prop]
theorem measurable_tensorVarianceGammaPDF {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    Measurable (tensorVarianceGammaPDF M A S lam) :=
  (measurable_tensorVarianceGammaPDFReal M A S lam).ennreal_ofReal

/-! ### Measure and stochastic representation -/

/-- The order-`D` tensor variance–gamma measure
`\mathcal{TVG}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \mathcal{A}, \Sigma_0, \dots, \Sigma_{D-1},
\lambda)` on `RealTensor D n`, defined by shifting
`multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam` by `M` when every `S i` is
positive semidefinite and `0 < lam`, and returning `0` otherwise. -/
@[expose] def tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    Measure (RealTensor D n) :=
  @ite (Measure (RealTensor D n)) ((∀ i, (S i).PosSemidef) ∧ 0 < lam)
    (Classical.propDecidable _)
    ((multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam).map
      (fun Y ↦ M + Y))
    0

/-- Unfolding formula for `tensorVarianceGammaMeasure`. -/
theorem tensorVarianceGammaMeasure_def {D : ℕ} {n : Fin D → ℕ} (M A : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    tensorVarianceGammaMeasure M A S lam =
      @ite (Measure (RealTensor D n)) ((∀ i, (S i).PosSemidef) ∧ 0 < lam)
        (Classical.propDecidable _)
        ((multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam).map
          (fun Y ↦ M + Y))
        0 := rfl

/-- Shifted generalized asymmetric Laplace representation of `tensorVarianceGammaMeasure` when
every `S i` is positive semidefinite and `0 < lam`. -/
@[grind =]
theorem tensorVarianceGammaMeasure_of_posSemidef {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    tensorVarianceGammaMeasure M A S lam =
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam).map
        (fun Y ↦ M + Y) := by
  classical
  exact ite_eq_left ⟨hS, hlam⟩

/-- `tensorVarianceGammaMeasure` is `0` when `¬ ((∀ i, (S i).PosSemidef) ∧ 0 < lam)`. -/
@[simp, grind =]
theorem tensorVarianceGammaMeasure_of_not {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ} {lam : ℝ}
    (h : ¬ ((∀ i, (S i).PosSemidef) ∧ 0 < lam)) :
    tensorVarianceGammaMeasure M A S lam = 0 := by
  classical
  exact ite_eq_right h

/-- At zero location `M = 0`, `tensorVarianceGammaMeasure 0 A S lam` coincides with
`multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam` whenever every mode
covariance `S i` is positive semidefinite. -/
@[simp]
theorem tensorVarianceGammaMeasure_zero_left {D : ℕ} {n : Fin D → ℕ}
    (A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) (lam : ℝ) :
    tensorVarianceGammaMeasure 0 A S lam =
      multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam := by
  by_cases hlam : 0 < lam
  · rw [tensorVarianceGammaMeasure_of_posSemidef 0 A hS hlam]
    simp
  · rw [tensorVarianceGammaMeasure_of_not 0 A (fun h ↦ hlam h.2),
      multivariateGenAsymmetricLaplaceMeasure_of_not A (fun h ↦ hlam h.2)]

/-- `tensorVarianceGammaMeasure M A S lam` is a probability measure whenever every `S i` is
positive semidefinite and `0 < lam`. -/
theorem isProbabilityMeasure_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (tensorVarianceGammaMeasure M A S lam) := by
  rw [tensorVarianceGammaMeasure_of_posSemidef M A hS hlam]
  let _ : IsProbabilityMeasure
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure A
      (Matrix.PosSemidef.piKronecker hS) hlam
  let _ : AEMeasurable (fun Y : RealTensor D n ↦ M + Y)
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) :=
    (by fun_prop : Measurable _).aemeasurable
  infer_instance

/-- Characterization of when `tensorVarianceGammaMeasure M A S lam` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_tensorVarianceGammaMeasure_iff {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    IsProbabilityMeasure (tensorVarianceGammaMeasure M A S lam) ↔
      (∀ i, (S i).PosSemidef) ∧ 0 < lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_tensorVarianceGammaMeasure M A h.1 h.2⟩
  by_contra hnot
  have huniv := h.measure_univ
  rw [tensorVarianceGammaMeasure_of_not M A hnot] at huniv
  simp at huniv

/-- **Stochastic representation of `\mathcal{TVG}`**: if `W ~ gammaMeasure lam 1` (`0 < lam`)
and `Z ~ tensorNormalMeasure 0 S` (`∀ i, (S i).PosSemidef`) are independent (`IndepFun W Z P`),
then `M + W • A + Real.sqrt W • Z` has law `tensorVarianceGammaMeasure M A S lam`. -/
theorem IndepFun.hasLaw_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ} {Z : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {lam : ℝ} (hS : ∀ i, (S i).PosSemidef) (hlam : 0 < lam) (hWZ : IndepFun W Z P)
    (hW : HasLaw W (gammaMeasure lam 1) P) (hZ : HasLaw Z (tensorNormalMeasure 0 S) P) :
    HasLaw (fun ω ↦ M + W ω • A + Real.sqrt (W ω) • Z ω)
      (tensorVarianceGammaMeasure M A S lam) P := by
  have hZ' : HasLaw Z (multivariateGaussian 0 (Matrix.piKronecker S)) P := by
    rwa [tensorNormalMeasure_of_posSemidef 0 hS] at hZ
  have hgal := hWZ.hasLaw_multivariateGenAsymmetricLaplaceMeasure (μ := A)
    (Matrix.PosSemidef.piKronecker hS) hlam hW hZ'
  have hshift := (hasLaw_map
    (show AEMeasurable (fun Y : RealTensor D n ↦ M + Y)
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) from
      (by fun_prop : Measurable _).aemeasurable)).comp hgal
  rw [← tensorVarianceGammaMeasure_of_posSemidef M A hS hlam] at hshift
  refine hshift.congr (ae_of_all _ fun ω ↦ ?_)
  simp [add_assoc]

/-- Any `\mathcal{TVG}` random tensor is identically distributed to the shifted Gamma–tensor
normal scale mixture `M + W • A + Real.sqrt W • Z`. -/
theorem identDistrib_scaleMixture_of_hasLaw_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → RealTensor D n} {W : Ω → ℝ} {Z : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {lam : ℝ} (hS : ∀ i, (S i).PosSemidef) (hlam : 0 < lam)
    (hX : HasLaw X (tensorVarianceGammaMeasure M A S lam) P)
    (hWZ : IndepFun W Z P) (hW : HasLaw W (gammaMeasure lam 1) P)
    (hZ : HasLaw Z (tensorNormalMeasure 0 S) P) :
    IdentDistrib X (fun ω ↦ M + W ω • A + Real.sqrt (W ω) • Z ω) P P :=
  hX.identDistrib (hWZ.hasLaw_tensorVarianceGammaMeasure M A hS hlam hW hZ)

/-! ### Characteristic function, moments, and vectorization -/

/-- **Characteristic function of `tensorVarianceGammaMeasure`**: for `∀ i, (S i).PosSemidef`
and `0 < lam`, `charFun (tensorVarianceGammaMeasure M A S lam) t` equals
`Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) * (1 + (1 / 2 : ℂ) *
(t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) - Complex.I * (⟪A, t⟫ : ℝ)) ^ (-(lam : ℂ))`. -/
theorem charFun_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) (t : RealTensor D n) :
    charFun (tensorVarianceGammaMeasure M A S lam) t =
      Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) *
        (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) -
          Complex.I * (⟪A, t⟫ : ℝ)) ^ (-(lam : ℂ)) := by
  let _ : IsProbabilityMeasure
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure A
      (Matrix.PosSemidef.piKronecker hS) hlam
  rw [charFun_apply, tensorVarianceGammaMeasure_of_posSemidef M A hS hlam,
    integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun Y : RealTensor D n ↦
      Complex.exp ((⟪M + Y, t⟫ : ℝ) * Complex.I)) =
      fun Y ↦ Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) *
        Complex.exp ((⟪Y, t⟫ : ℝ) * Complex.I) := by
    ext Y
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_left]
    push_cast
    ring
  rw [hexp, integral_const_mul, ← charFun_apply t,
    charFun_multivariateGenAsymmetricLaplaceMeasure A (Matrix.PosSemidef.piKronecker hS) hlam t]

/-- Quotient form of the characteristic function of `tensorVarianceGammaMeasure`. -/
theorem charFun_tensorVarianceGammaMeasure_eq_div {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) (t : RealTensor D n) :
    charFun (tensorVarianceGammaMeasure M A S lam) t =
      Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) /
        (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) -
          Complex.I * (⟪A, t⟫ : ℝ)) ^ (lam : ℂ) := by
  rw [charFun_tensorVarianceGammaMeasure M A hS hlam t, Complex.cpow_neg, ← div_eq_mul_inv]

/-- Characteristic-function characterization of
`HasLaw X (tensorVarianceGammaMeasure M A S lam) P`. -/
theorem hasLaw_tensorVarianceGammaMeasure_iff_charFun {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {lam : ℝ} (hS : ∀ i, (S i).PosSemidef) (hlam : 0 < lam) :
    HasLaw X (tensorVarianceGammaMeasure M A S lam) P ↔
      AEMeasurable X P ∧ ∀ t : RealTensor D n,
        ∫ ω, Complex.exp ((⟪X ω, t⟫ : ℝ) * Complex.I) ∂P =
          Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) *
            (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) -
              Complex.I * (⟪A, t⟫ : ℝ)) ^ (-(lam : ℂ)) := by
  constructor
  · intro hX
    refine ⟨hX.aemeasurable, fun t ↦ ?_⟩
    rw [← charFun_tensorVarianceGammaMeasure M A hS hlam t, ← hX.map_eq,
      charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  · rintro ⟨hXm, hcf⟩
    -- Step 1: Evaluating at `t = 0` shows `P` and hence `P.map X` are probability measures.
    have h0 : ∫ ω, Complex.exp ((⟪X ω, 0⟫ : ℝ) * Complex.I) ∂P = 1 := by simpa using hcf 0
    have hPreal : P.real Set.univ = 1 :=
      Complex.ofReal_injective (by simpa [Complex.real_smul] using h0)
    have hPne : P Set.univ ≠ ⊤ := fun htop ↦ by simp [htop, measureReal_def] at hPreal
    let _ : IsProbabilityMeasure P :=
      ⟨by rw [← ENNReal.ofReal_toReal hPne, ← measureReal_def, hPreal, ENNReal.ofReal_one]⟩
    let _ : IsProbabilityMeasure (P.map X) := inferInstance
    let _ : IsProbabilityMeasure (tensorVarianceGammaMeasure M A S lam) :=
      isProbabilityMeasure_tensorVarianceGammaMeasure M A hS hlam
    -- Step 2: Apply Fourier uniqueness on `RealTensor D n`.
    refine ⟨hXm, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_apply, integral_map hXm (by fun_prop), hcf t,
      charFun_tensorVarianceGammaMeasure M A hS hlam t]

/-- The identity on `RealTensor D n` belongs to `L²` under `tensorVarianceGammaMeasure M A S lam`
for all parameters. -/
theorem memLp_id_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    MemLp id 2 (tensorVarianceGammaMeasure M A S lam) := by
  by_cases h : (∀ i, (S i).PosSemidef) ∧ 0 < lam
  · let _ : IsProbabilityMeasure
        (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) :=
      isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure A
        (Matrix.PosSemidef.piKronecker h.1) h.2
    rw [tensorVarianceGammaMeasure_of_posSemidef M A h.1 h.2,
      memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
    exact (memLp_const M).add
      (memLp_id_multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam)
  · rw [tensorVarianceGammaMeasure_of_not M A h]
    simp

private lemma isFiniteMeasure_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    IsFiniteMeasure (tensorVarianceGammaMeasure M A S lam) := by
  by_cases h : (∀ i, (S i).PosSemidef) ∧ 0 < lam
  · let _ := isProbabilityMeasure_tensorVarianceGammaMeasure M A h.1 h.2
    infer_instance
  · rw [tensorVarianceGammaMeasure_of_not M A h]
    infer_instance

/-- The identity on `RealTensor D n` is integrable under `tensorVarianceGammaMeasure M A S lam`
for all parameters. -/
theorem integrable_id_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    Integrable id (tensorVarianceGammaMeasure M A S lam) := by
  let _ := isFiniteMeasure_tensorVarianceGammaMeasure M A S lam
  exact (memLp_id_tensorVarianceGammaMeasure M A S lam).integrable one_le_two

/-- **Mean of `tensorVarianceGammaMeasure`**: when every `S i` is positive semidefinite and
`0 < lam`, `∫ X, X ∂(tensorVarianceGammaMeasure M A S lam) = M + lam • A`. -/
@[simp]
theorem integral_id_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X : RealTensor D n, X ∂(tensorVarianceGammaMeasure M A S lam) = M + lam • A := by
  let _ : IsProbabilityMeasure
      (multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure A
      (Matrix.PosSemidef.piKronecker hS) hlam
  rw [tensorVarianceGammaMeasure_of_posSemidef M A hS hlam]
  change ∫ X : RealTensor D n, id X
      ∂((multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam).map
        (fun Y ↦ M + Y)) = M + lam • A
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  change ∫ Y : RealTensor D n, M + id Y
      ∂(multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam) = M + lam • A
  rw [integral_add (integrable_const M)
      (integrable_id_multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam),
    integral_const, probReal_univ, one_smul]
  simp only [id_eq,
    integral_id_multivariateGenAsymmetricLaplaceMeasure A (Matrix.PosSemidef.piKronecker hS) hlam]

/-- Bochner mean of a random tensor with law `tensorVarianceGammaMeasure M A S lam`. -/
theorem integral_of_hasLaw_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {lam : ℝ} (hS : ∀ i, (S i).PosSemidef) (hlam : 0 < lam)
    (hX : HasLaw X (tensorVarianceGammaMeasure M A S lam) P) :
    ∫ ω, X ω ∂P = M + lam • A := by
  rw [hX.integral_eq, integral_id_tensorVarianceGammaMeasure M A hS hlam]

/-- **Covariance matrix of `tensorVarianceGammaMeasure`**: when every `S i` is positive
semidefinite and `0 < lam`, `TauCeti.covMatrix (tensorVarianceGammaMeasure M A S lam) =
lam • (Matrix.piKronecker S + Matrix.vecMulVec A.ofLp A.ofLp)`. -/
@[simp]
theorem covMatrix_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.covMatrix (tensorVarianceGammaMeasure M A S lam) =
      lam • (Matrix.piKronecker S + Matrix.vecMulVec A.ofLp A.ofLp) := by
  set ν := multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_multivariateGenAsymmetricLaplaceMeasure A
      (Matrix.PosSemidef.piKronecker hS) hlam
  have hint : Integrable id ν :=
    integrable_id_multivariateGenAsymmetricLaplaceMeasure A (Matrix.piKronecker S) lam
  have hcoord : ∀ α : (i : Fin D) → Fin (n i),
      Integrable (fun Y : RealTensor D n ↦ Y α) ν := fun α ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) α).integrable_comp hint
  ext α β
  rw [TauCeti.covMatrix_apply, tensorVarianceGammaMeasure_of_posSemidef M A hS hlam,
    covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  change covariance (fun Y : RealTensor D n ↦ M α + Y α)
      (fun Y : RealTensor D n ↦ M β + Y β) ν = _
  rw [covariance_const_add_left (hcoord α) (M α),
    covariance_const_add_right (hcoord β) (M β), ← TauCeti.covMatrix_apply,
    covMatrix_multivariateGenAsymmetricLaplaceMeasure A (Matrix.PosSemidef.piKronecker hS) hlam]

/-- **Vectorization equivalence for `tensorVarianceGammaMeasure`**: pushing forward
`tensorVarianceGammaMeasure M A S lam` along `PaperLib.RealTensor.vecMeasurableEquiv D n` yields
the shifted generalized asymmetric Laplace law with vectorized location, skewness, and linearized
Kronecker scatter matrix `PaperLib.Matrix.piKroneckerMat S`. -/
theorem map_vecMeasurableEquiv_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (tensorVarianceGammaMeasure M A S lam).map (RealTensor.vecMeasurableEquiv D n) =
      (multivariateGenAsymmetricLaplaceMeasure (RealTensor.vecMeasurableEquiv D n A)
        (PaperLib.Matrix.piKroneckerMat S) lam).map
        (fun y ↦ RealTensor.vecMeasurableEquiv D n M + y) := by
  let e := RealTensor.vecMeasurableEquiv D n
  -- Step 1: Realize `e` via permutation `P` and transport `piKronecker S` to `piKroneckerMat S`.
  let P : Matrix (Fin (∏ i, n i)) ((i : Fin D) → Fin (n i)) ℝ :=
    (1 : Matrix ((i : Fin D) → Fin (n i)) ((i : Fin D) → Fin (n i)) ℝ).submatrix
      (RealTensor.piFinEquivColex D n).symm id
  have hP_lin : (P.toEuclideanLin : RealTensor D n → EuclideanSpace ℝ (Fin (∏ i, n i))) = e := by
    ext x k
    simp [P, e, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hP_cov : P * Matrix.piKronecker S * Pᵀ = PaperLib.Matrix.piKroneckerMat S := by
    ext r c
    simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hlin := map_toEuclideanLin_multivariateGenAsymmetricLaplaceMeasure P A
    (Matrix.PosSemidef.piKronecker hS) hlam
  rw [hP_cov, hP_lin] at hlin
  -- Step 2: Commute `e` past the location shift `Y ↦ M + Y`.
  rw [tensorVarianceGammaMeasure_of_posSemidef M A hS hlam,
    Measure.map_map e.measurable (by fun_prop)]
  have hcomm : (e ∘ fun Y : RealTensor D n ↦ M + Y) =
      (fun y : EuclideanSpace ℝ (Fin (∏ i, n i)) ↦ e M + y) ∘ e := by
    funext Y
    ext k
    simp [e]
  rw [hcomm, ← Measure.map_map (by fun_prop) e.measurable, hlin]

/-- Vectorization equivalence at zero location `M = 0`. -/
theorem map_vecMeasurableEquiv_tensorVarianceGammaMeasure_zero_left {D : ℕ} {n : Fin D → ℕ}
    (A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (tensorVarianceGammaMeasure 0 A S lam).map (RealTensor.vecMeasurableEquiv D n) =
      multivariateGenAsymmetricLaplaceMeasure (RealTensor.vecMeasurableEquiv D n A)
        (PaperLib.Matrix.piKroneckerMat S) lam := by
  rw [map_vecMeasurableEquiv_tensorVarianceGammaMeasure 0 A hS hlam]
  simp

/-! ### Lebesgue density bridge -/

/-- **Lebesgue density of `tensorVarianceGammaMeasure`**: when every mode covariance `S i` is
positive definite, every mode dimension `n i` is positive, and `0 < lam`,
`tensorVarianceGammaMeasure M A S lam` equals
`volume.withDensity (tensorVarianceGammaPDF M A S lam)`. -/
theorem tensorVarianceGammaMeasure_eq_withDensity {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam) :
    tensorVarianceGammaMeasure M A S lam =
      volume.withDensity (tensorVarianceGammaPDF M A S lam) := by
  let _ : Nonempty ((i : Fin D) → Fin (n i)) := ⟨fun i ↦ ⟨0, hn i⟩⟩
  have hS_psd : ∀ i, (S i).PosSemidef := fun i ↦ (hS i).posSemidef
  have hK : (Matrix.piKronecker S).PosDef := Matrix.PosDef.piKronecker hS
  rw [tensorVarianceGammaMeasure_of_posSemidef M A hS_psd hlam,
    multivariateGenAsymmetricLaplaceMeasure_eq_withDensity A hK hlam]
  have he_map : (volume : Measure (RealTensor D n)).map (MeasurableEquiv.addLeft M) = volume :=
    map_add_left_eq_self volume M
  change ((volume : Measure (RealTensor D n)).withDensity
      (multivariateGenAsymmetricLaplacePDF A (Matrix.piKronecker S) lam)).map
        (MeasurableEquiv.addLeft M) =
    volume.withDensity (tensorVarianceGammaPDF M A S lam)
  rw [(MeasurableEquiv.addLeft M).map_withDensity, he_map]
  refine withDensity_congr_ae (ae_of_all _ fun X ↦ ?_)
  dsimp only
  have hsymm : (MeasurableEquiv.addLeft M).symm X = X - M := neg_add_eq_sub M X
  rw [hsymm, multivariateGenAsymmetricLaplacePDF_eq_ofReal, tensorVarianceGammaPDF_eq_ofReal,
    tensorVarianceGammaPDFReal_eq_multivariateGenAsymmetricLaplacePDFReal M A hS hn hlam X]

/-- `tensorVarianceGammaPDFReal M A S lam` is Lebesgue integrable for all parameters. -/
theorem integrable_tensorVarianceGammaPDFReal {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (lam : ℝ) :
    Integrable (tensorVarianceGammaPDFReal M A S lam) := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i) ∧ 0 < lam
  · let _ := isProbabilityMeasure_tensorVarianceGammaMeasure M A
      (fun i ↦ (h.1 i).posSemidef) h.2.2
    exact TauCeti.Probability.integrable_of_eq_withDensity
      (tensorVarianceGammaMeasure_eq_withDensity M A h.1 h.2.1 h.2.2)
      (measurable_tensorVarianceGammaPDFReal M A S lam).aemeasurable
      (ae_of_all _ (tensorVarianceGammaPDFReal_nonneg M A S lam))
  · have heq : tensorVarianceGammaPDFReal M A S lam = 0 :=
      funext fun X ↦ tensorVarianceGammaPDFReal_of_not M A h X
    rw [heq]
    exact integrable_zero _ _ _

/-- Total `ℝ≥0∞` mass of `tensorVarianceGammaPDF M A S lam`. -/
@[simp]
theorem lintegral_tensorVarianceGammaPDF_eq_one {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ X : RealTensor D n, tensorVarianceGammaPDF M A S lam X = 1 := by
  let _ := isProbabilityMeasure_tensorVarianceGammaMeasure M A
    (fun i ↦ (hS i).posSemidef) hlam
  have h : tensorVarianceGammaMeasure M A S lam Set.univ = 1 := measure_univ
  rwa [tensorVarianceGammaMeasure_eq_withDensity M A hS hn hlam,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- `tensorVarianceGammaPDFReal M A S lam` integrates to `1` over `RealTensor D n` when every
`S i` is positive definite, every `n i` is positive, and `0 < lam`. -/
theorem integral_tensorVarianceGammaPDFReal_eq_one {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam) :
    ∫ X : RealTensor D n, tensorVarianceGammaPDFReal M A S lam X = 1 := by
  simp_rw [← toReal_tensorVarianceGammaPDF]
  rw [integral_toReal (measurable_tensorVarianceGammaPDF M A S lam).aemeasurable
      (ae_of_all _ fun X ↦ (tensorVarianceGammaPDF_ne_top M A S lam X).lt_top),
    lintegral_tensorVarianceGammaPDF_eq_one M A hS hn hlam, ENNReal.toReal_one]

/-- A random tensor with law `tensorVarianceGammaMeasure M A S lam` admits a Lebesgue density when
every `S i` is positive definite, every `n i` is positive, and `0 < lam`. -/
theorem hasPDF_of_hasLaw_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    (hX : HasLaw X (tensorVarianceGammaMeasure M A S lam) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_tensorVarianceGammaPDF M A S lam).aemeasurable
    (by rwa [← tensorVarianceGammaMeasure_eq_withDensity M A hS hn hlam])

/-- Identification of `MeasureTheory.pdf` for a random tensor with law
`tensorVarianceGammaMeasure M A S lam`. -/
theorem pdf_eq_tensorVarianceGammaPDF_of_hasLaw_tensorVarianceGammaMeasure
    {D : ℕ} {n : Fin D → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → RealTensor D n} (M A : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam)
    (hX : HasLaw X (tensorVarianceGammaMeasure M A S lam) P) :
    pdf X P =ᵐ[volume] tensorVarianceGammaPDF M A S lam :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_tensorVarianceGammaPDF M A S lam).aemeasurable
    (by rwa [← tensorVarianceGammaMeasure_eq_withDensity M A hS hn hlam])

/-- Radon–Nikodym derivative of `tensorVarianceGammaMeasure M A S lam` with respect to Lebesgue
volume. -/
theorem rnDeriv_tensorVarianceGammaMeasure {D : ℕ} {n : Fin D → ℕ}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam) :
    (tensorVarianceGammaMeasure M A S lam).rnDeriv volume =ᵐ[volume]
      tensorVarianceGammaPDF M A S lam := by
  rw [tensorVarianceGammaMeasure_eq_withDensity M A hS hn hlam]
  exact Measure.rnDeriv_withDensity volume (measurable_tensorVarianceGammaPDF M A S lam)

/-- Density characterization of `HasLaw X (tensorVarianceGammaMeasure M A S lam) P`. -/
theorem hasLaw_tensorVarianceGammaMeasure_iff_pdf {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M A : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) {lam : ℝ} (hlam : 0 < lam) :
    HasLaw X (tensorVarianceGammaMeasure M A S lam) P ↔
      HasPDF X P ∧ pdf X P =ᵐ[volume] tensorVarianceGammaPDF M A S lam := by
  refine ⟨fun hX ↦ ⟨hasPDF_of_hasLaw_tensorVarianceGammaMeasure M A hS hn hlam hX,
      pdf_eq_tensorVarianceGammaPDF_of_hasLaw_tensorVarianceGammaMeasure M A hS hn hlam hX⟩,
    fun ⟨hpdf, heq⟩ ↦ ?_⟩
  have h1 : HasLaw X (volume.withDensity (pdf X P)) P :=
    ⟨hpdf.aemeasurable, map_eq_withDensity_pdf X P volume⟩
  rwa [withDensity_congr_ae heq,
    ← tensorVarianceGammaMeasure_eq_withDensity M A hS hn hlam] at h1

/-! ### Concrete `2 × 3 × 2` asymmetric witness -/

section Witness

private lemma orderThreeKronTensor_witnessIdx_eq :
    RealTensor.orderThreeKronTensor RealTensor.orderThreeWitnessIdx = 8 := by
  have hv := RealTensor.vecMeasurableEquiv_orderThreeKronTensor
  rw [RealTensor.vecMeasurableEquiv_apply, PiLp.toLp_apply, RealTensor.vec_apply] at hv
  have hidx : (RealTensor.piFinEquivColex 3 ![2, 3, 2]).symm ⟨11, by decide⟩ =
      RealTensor.orderThreeWitnessIdx := by
    have hi0 : RealTensor.orderThreeWitnessIdx 0 = ⟨1, Nat.one_lt_two⟩ := rfl
    have hi1 : RealTensor.orderThreeWitnessIdx 1 = ⟨2, Nat.lt_succ_self 2⟩ := rfl
    have hi2 : RealTensor.orderThreeWitnessIdx 2 = ⟨1, Nat.one_lt_two⟩ := rfl
    refine (Equiv.symm_apply_eq _).mpr (Fin.ext ?_)
    rw [RealTensor.piFinEquivColex_succ_val 2 ![2, 3, 2],
      RealTensor.piFinEquivColex_succ_val 1
        (fun i : Fin 2 ↦ (![2, 3, 2] : Fin 3 → ℕ) i.castSucc),
      RealTensor.piFinEquivColex_succ_val 0
        (fun i : Fin 1 ↦ (![2, 3, 2] : Fin 3 → ℕ) i.castSucc.castSucc)]
    change (RealTensor.orderThreeWitnessIdx 0 : ℕ) +
        (![2, 3, 2] : Fin 3 → ℕ) 0 *
          ((RealTensor.orderThreeWitnessIdx 1 : ℕ) +
            (![2, 3, 2] : Fin 3 → ℕ) 1 * (RealTensor.orderThreeWitnessIdx 2 : ℕ)) = 11
    rw [hi0, hi1, hi2]
    norm_num
  rwa [hidx] at hv

/-- Concrete asymmetric order-3 tensor variance–gamma witness on
`PaperLib.RealTensor 3 ![2, 3, 2]` with location `M = PaperLib.RealTensor.orderThreeKronTensor`,
nonzero skewness `A = (2 : ℝ) • PaperLib.RealTensor.orderThreeKronTensor`, mode covariance tuple
`S = PaperLib.Matrix.orderThreeKronWitness`, and shape `lam = 3 / 2`: it is a probability measure
with a Lebesgue density strictly positive at `0 ≠ M`, mean `M + (3 / 2) • A` (whose `(1, 2, 1)`
entry is `32`), covariance `(3 / 2) • (Matrix.piKronecker S + Matrix.vecMulVec A.ofLp A.ofLp)`,
and explicit characteristic function. -/
theorem witnessTensorVarianceGamma_properties :
    let M : RealTensor 3 ![2, 3, 2] := RealTensor.orderThreeKronTensor
    let A : RealTensor 3 ![2, 3, 2] := (2 : ℝ) • RealTensor.orderThreeKronTensor
    let S := PaperLib.Matrix.orderThreeKronWitness
    let ν := tensorVarianceGammaMeasure M A S (3 / 2)
    A ≠ 0 ∧ IsProbabilityMeasure ν ∧ HasPDF id ν ∧
      0 < tensorVarianceGammaPDFReal M A S (3 / 2) 0 ∧
      (∫ X : RealTensor 3 ![2, 3, 2], X ∂ν) = M + (3 / 2 : ℝ) • A ∧
      (∫ X : RealTensor 3 ![2, 3, 2], X ∂ν) RealTensor.orderThreeWitnessIdx = 32 ∧
      TauCeti.covMatrix ν =
        (3 / 2 : ℝ) • (Matrix.piKronecker S + Matrix.vecMulVec A.ofLp A.ofLp) ∧
      (∀ t : RealTensor 3 ![2, 3, 2],
        charFun ν t =
          Complex.exp (Complex.I * (⟪M, t⟫ : ℝ)) *
            (1 + (1 / 2 : ℂ) * (t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) -
              Complex.I * (⟪A, t⟫ : ℝ)) ^ (-(3 / 2 : ℂ))) := by
  intro M A S ν
  have hS : ∀ i : Fin 3, (S i).PosDef := PaperLib.Matrix.posDef_orderThreeKronWitness
  have hS_psd : ∀ i : Fin 3, (S i).PosSemidef := fun i ↦ (hS i).posSemidef
  have hn : ∀ i : Fin 3, 0 < (![2, 3, 2] i) := by decide
  have hlam : (0 : ℝ) < 3 / 2 := by norm_num
  have hMval : M RealTensor.orderThreeWitnessIdx = 8 := orderThreeKronTensor_witnessIdx_eq
  have hMne0 : (0 : RealTensor 3 ![2, 3, 2]) ≠ M := fun h ↦ by
    have h0 := congrArg (fun T : RealTensor 3 ![2, 3, 2] ↦ T RealTensor.orderThreeWitnessIdx) h
    simp [hMval] at h0
  have hAne0 : A ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun T : RealTensor 3 ![2, 3, 2] ↦ T RealTensor.orderThreeWitnessIdx) h
    have hAval : A RealTensor.orderThreeWitnessIdx = 16 := by
      change (2 : ℝ) * M RealTensor.orderThreeWitnessIdx = 16
      rw [hMval]
      norm_num
    simp [hAval] at h0
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tensorVarianceGammaMeasure M A hS_psd hlam
  refine ⟨hAne0, hprob,
    hasPDF_of_hasLaw_tensorVarianceGammaMeasure M A hS hn hlam HasLaw.id,
    tensorVarianceGammaPDFReal_pos M A hS hn hlam hMne0,
    integral_id_tensorVarianceGammaMeasure M A hS_psd hlam,
    ?_,
    covMatrix_tensorVarianceGammaMeasure M A hS_psd hlam,
    fun t ↦ by simpa using charFun_tensorVarianceGammaMeasure M A hS_psd hlam t⟩
  rw [integral_id_tensorVarianceGammaMeasure M A hS_psd hlam]
  change M RealTensor.orderThreeWitnessIdx +
      (3 / 2 : ℝ) * ((2 : ℝ) * M RealTensor.orderThreeWitnessIdx) = 32
  rw [hMval]
  norm_num

end Witness

end ProbabilityTheory

end
