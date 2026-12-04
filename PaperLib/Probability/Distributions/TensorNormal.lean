module

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.MatrixNormal.PDF
public import PaperLib.LinearAlgebra.TensorProduct.Kronecker

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Tensor Normal Distributions

This module defines the order-`D` tensor normal distribution
`\mathcal{TN}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \Sigma_0, \dots, \Sigma_{D-1})`
(`ProbabilityTheory.tensorNormalMeasure`) and its real- and `ℝ≥0∞`-valued Lebesgue densities
(`ProbabilityTheory.tensorNormalPDFReal`, `ProbabilityTheory.tensorNormalPDF`) on the Euclidean
tensor space `PaperLib.RealTensor D n := EuclideanSpace ℝ ((j : Fin D) → Fin (n j))` with separable
Kronecker covariance `Matrix.piKronecker Σ`.

## Main declarations

* `ProbabilityTheory.tensorNormalPDFReal`, `ProbabilityTheory.tensorNormalPDF`: real- and
  `ℝ≥0∞`-valued Lebesgue densities of the tensor normal distribution, with `_def`, `_of_posDef`,
  `_of_not`, positivity, nonnegativity, finiteness, and measurability APIs.
* `ProbabilityTheory.tensorNormalMeasure`: tensor normal probability measure on
  `PaperLib.RealTensor D n`, defined as `multivariateGaussian M (Matrix.piKronecker Σ)` when all
  mode covariances are positive semidefinite and `Measure.dirac M` otherwise.
* `ProbabilityTheory.map_vecMeasurableEquiv_tensorNormalMeasure`,
  `ProbabilityTheory.hasLaw_tensorNormalMeasure_iff_vec`: co-lexicographic vectorization
  equivalence onto `multivariateGaussian (PaperLib.RealTensor.vecMeasurableEquiv D n M)
  (PaperLib.Matrix.piKroneckerMat Σ)`.
* `ProbabilityTheory.tensorNormalPDFReal_eq_multivariateGaussianPDFReal`,
  `ProbabilityTheory.tensorNormalMeasure_eq_withDensity`,
  `ProbabilityTheory.integrable_tensorNormalPDFReal`,
  `ProbabilityTheory.integral_tensorNormalPDFReal_eq_one`,
  `ProbabilityTheory.lintegral_tensorNormalPDF_eq_one`,
  `ProbabilityTheory.hasPDF_of_hasLaw_tensorNormalMeasure`,
  `ProbabilityTheory.pdf_eq_tensorNormalPDF_of_hasLaw_tensorNormalMeasure`,
  `ProbabilityTheory.rnDeriv_tensorNormalMeasure`,
  `ProbabilityTheory.hasLaw_tensorNormalMeasure_iff_pdf`: Lebesgue density identification, unit
  integral, and Radon–Nikodym derivative.
* `ProbabilityTheory.charFun_tensorNormalMeasure`,
  `ProbabilityTheory.integral_id_tensorNormalMeasure`,
  `ProbabilityTheory.covMatrix_tensorNormalMeasure`: characteristic function, mean `M`, and
  Kronecker covariance matrix `Matrix.piKronecker S`.
* `ProbabilityTheory.map_matrixMeasurableEquivTensorTwo_symm_tensorNormalMeasure`,
  `ProbabilityTheory.map_matrixMeasurableEquivTensorTwo_matrixNormalMeasure`,
  `ProbabilityTheory.tensorNormalPDFReal_matrixEquivTensorTwo`: order-2 identification with the
  matrix normal distribution `TauCeti.Probability.matrixNormalMeasure` and its trace-form density.
* `ProbabilityTheory.witnessTensorNormal_properties`: concrete `2 × 3 × 2` non-vacuity witness
  built from `PaperLib.Matrix.orderThreeKronWitness` and `PaperLib.RealTensor.orderThreeKronTensor`.
-/

@[expose] public section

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

private lemma rpow_neg_one_div_two_det_piKronecker {D : ℕ} {n : Fin D → ℕ}
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    (Matrix.piKronecker S).det ^ (-(1 : ℝ) / 2) =
      ∏ i : Fin D, (S i).det ^ (-(((∏ j : Fin D, n j : ℕ) : ℝ) / (2 * (n i : ℝ)))) := by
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

private lemma inner_toEuclideanLin_piKronecker_inv {D : ℕ} {n : Fin D → ℕ}
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (u : RealTensor D n) :
    ⟪u, (Matrix.piKronecker S)⁻¹.toEuclideanLin u⟫ =
      u.ofLp ⬝ᵥ (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ u.ofLp := by
  rw [PaperLib.Matrix.inv_piKronecker]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Real- and `ℝ≥0∞`-valued densities -/

/-- The real-valued Lebesgue density of the order-`D` tensor normal distribution
`\mathcal{TN}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \Sigma_0, \dots, \Sigma_{D-1})` on
`RealTensor D n`, returning `0` unless every mode covariance `S i` is positive definite and every
mode dimension `n i` is positive. -/
def tensorNormalPDFReal {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) : ℝ :=
  @ite ℝ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)) (Classical.propDecidable _)
    (let nStar : ℕ := ∏ i : Fin D, n i
     (2 * Real.pi) ^ (-(nStar : ℝ) / 2) *
       (∏ i : Fin D, (S i).det ^ (-((nStar : ℝ) / (2 * (n i : ℝ))))) *
       Real.exp (-((X - M).ofLp ⬝ᵥ
         (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ (X - M).ofLp) / 2))
    0

/-- The `ℝ≥0∞`-valued Lebesgue density of the order-`D` tensor normal distribution. -/
def tensorNormalPDF {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) : ℝ≥0∞ :=
  ENNReal.ofReal (tensorNormalPDFReal M S X)

/-- Unfolding formula for `tensorNormalPDFReal`. -/
theorem tensorNormalPDFReal_def {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    tensorNormalPDFReal M S X =
      @ite ℝ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)) (Classical.propDecidable _)
        (let nStar : ℕ := ∏ i : Fin D, n i
         (2 * Real.pi) ^ (-(nStar : ℝ) / 2) *
           (∏ i : Fin D, (S i).det ^ (-((nStar : ℝ) / (2 * (n i : ℝ))))) *
           Real.exp (-((X - M).ofLp ⬝ᵥ
             (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ (X - M).ofLp) / 2))
        0 := rfl

/-- Unfolding formula for `tensorNormalPDF`. -/
theorem tensorNormalPDF_def {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    tensorNormalPDF M S X = ENNReal.ofReal (tensorNormalPDFReal M S X) := rfl

/-- `tensorNormalPDF` as `ENNReal.ofReal` of the real density. -/
theorem tensorNormalPDF_eq_ofReal {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    tensorNormalPDF M S X = ENNReal.ofReal (tensorNormalPDFReal M S X) := rfl

/-- Closed-form expression for `tensorNormalPDFReal` when every `S i` is positive definite and
every `n i` is positive. -/
@[simp, grind =]
theorem tensorNormalPDFReal_of_posDef {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) (X : RealTensor D n) :
    tensorNormalPDFReal M S X =
      let nStar : ℕ := ∏ i : Fin D, n i
      (2 * Real.pi) ^ (-(nStar : ℝ) / 2) *
        (∏ i : Fin D, (S i).det ^ (-((nStar : ℝ) / (2 * (n i : ℝ))))) *
        Real.exp (-((X - M).ofLp ⬝ᵥ
          (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ (X - M).ofLp) / 2) := by
  classical
  exact ite_eq_left ⟨hS, hn⟩

/-- `tensorNormalPDFReal` vanishes outside `(∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)`. -/
@[simp, grind =]
theorem tensorNormalPDFReal_of_not {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (h : ¬ ((∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i))) (X : RealTensor D n) :
    tensorNormalPDFReal M S X = 0 := by
  classical
  exact ite_eq_right h

/-- `tensorNormalPDFReal` is everywhere strictly positive when every `S i` is positive definite
and every `n i` is positive. -/
theorem tensorNormalPDFReal_pos {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) (X : RealTensor D n) :
    0 < tensorNormalPDFReal M S X := by
  rw [tensorNormalPDFReal_of_posDef M hS hn X]
  have hprod : 0 < ∏ i : Fin D, (S i).det ^ (-(((∏ j : Fin D, n j : ℕ) : ℝ) / (2 * (n i : ℝ)))) :=
    Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hS i).det_pos _
  positivity

/-- `tensorNormalPDFReal` is everywhere nonnegative. -/
theorem tensorNormalPDFReal_nonneg {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    0 ≤ tensorNormalPDFReal M S X := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)
  · exact (tensorNormalPDFReal_pos M h.1 h.2 X).le
  · rw [tensorNormalPDFReal_of_not M h X]

/-- `tensorNormalPDF` is everywhere strictly positive when every `S i` is positive definite
and every `n i` is positive. -/
theorem tensorNormalPDF_pos {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) (X : RealTensor D n) :
    0 < tensorNormalPDF M S X :=
  ENNReal.ofReal_pos.mpr (tensorNormalPDFReal_pos M hS hn X)

/-- `ENNReal.toReal` recovers `tensorNormalPDFReal`. -/
@[simp]
theorem toReal_tensorNormalPDF {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    (tensorNormalPDF M S X).toReal = tensorNormalPDFReal M S X :=
  ENNReal.toReal_ofReal (tensorNormalPDFReal_nonneg M S X)

/-- `tensorNormalPDF` never takes the value `⊤`. -/
@[simp]
theorem tensorNormalPDF_ne_top {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    tensorNormalPDF M S X ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `tensorNormalPDF` is everywhere finite (`< ⊤`). -/
theorem tensorNormalPDF_lt_top {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) (X : RealTensor D n) :
    tensorNormalPDF M S X < ⊤ :=
  ENNReal.ofReal_lt_top

/-- Measurability of `tensorNormalPDFReal M S`. -/
@[fun_prop]
theorem measurable_tensorNormalPDFReal {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Measurable (tensorNormalPDFReal M S) := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)
  · have hfun : tensorNormalPDFReal M S = fun X : RealTensor D n ↦
        (2 * Real.pi) ^ (-(((∏ i : Fin D, n i : ℕ) : ℝ)) / 2) *
          (∏ i : Fin D, (S i).det ^ (-(((∏ j : Fin D, n j : ℕ) : ℝ) / (2 * (n i : ℝ))))) *
          Real.exp (-((X - M).ofLp ⬝ᵥ
            (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ (X - M).ofLp) / 2) :=
      funext fun X ↦ tensorNormalPDFReal_of_posDef M h.1 h.2 X
    rw [hfun]
    have hquad : Measurable fun X : RealTensor D n ↦
        (X - M).ofLp ⬝ᵥ (Matrix.piKronecker (fun i ↦ (S i)⁻¹)) *ᵥ (X - M).ofLp := by
      simp_rw [dotProduct, Matrix.mulVec]
      fun_prop
    fun_prop
  · rw [funext (tensorNormalPDFReal_of_not M h)]
    exact measurable_const

/-- Measurability of `tensorNormalPDF M S`. -/
@[fun_prop]
theorem measurable_tensorNormalPDF {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Measurable (tensorNormalPDF M S) :=
  (measurable_tensorNormalPDFReal M S).ennreal_ofReal

/-! ### Measure and vectorization equivalence -/

/-- The order-`D` tensor normal measure
`\mathcal{TN}_{n_0, \dots, n_{D-1}}(\mathcal{M}, \Sigma_0, \dots, \Sigma_{D-1})` on
`RealTensor D n`, defined as `multivariateGaussian M (Matrix.piKronecker S)` when all mode
covariances `S i` are positive semidefinite and `Measure.dirac M` otherwise. -/
def tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) : Measure (RealTensor D n) :=
  @ite (Measure (RealTensor D n)) (∀ i, (S i).PosSemidef) (Classical.propDecidable _)
    (multivariateGaussian M (Matrix.piKronecker S))
    (Measure.dirac M)

/-- Unfolding formula for `tensorNormalMeasure`. -/
theorem tensorNormalMeasure_def {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    tensorNormalMeasure M S =
      @ite (Measure (RealTensor D n)) (∀ i, (S i).PosSemidef) (Classical.propDecidable _)
        (multivariateGaussian M (Matrix.piKronecker S))
        (Measure.dirac M) := rfl

/-- Multivariate Gaussian representation of `tensorNormalMeasure` when every mode covariance
`S i` is positive semidefinite. -/
@[grind =]
theorem tensorNormalMeasure_of_posSemidef {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    tensorNormalMeasure M S = multivariateGaussian M (Matrix.piKronecker S) := by
  classical
  exact ite_eq_left hS

/-- Fallback to `Measure.dirac M` when some mode covariance `S i` fails to be positive
semidefinite. -/
@[simp, grind =]
theorem tensorNormalMeasure_of_not {D : ℕ} {n : Fin D → ℕ} (M : RealTensor D n)
    {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ¬ ∀ i, (S i).PosSemidef) :
    tensorNormalMeasure M S = Measure.dirac M := by
  classical
  exact ite_eq_right hS

/-- `tensorNormalMeasure M S` is a probability measure for all parameters. -/
instance isProbabilityMeasure_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    IsProbabilityMeasure (tensorNormalMeasure M S) := by
  by_cases hS : ∀ i, (S i).PosSemidef
  · rw [tensorNormalMeasure_of_posSemidef M hS]
    infer_instance
  · rw [tensorNormalMeasure_of_not M hS]
    infer_instance

/-- **Vectorization equivalence (Gallaugher–Tait–McNicholas Theorem 2.1)**: pushing forward
`tensorNormalMeasure M S` along `PaperLib.RealTensor.vecMeasurableEquiv D n` yields the multivariate
Gaussian with vectorized mean `PaperLib.RealTensor.vecMeasurableEquiv D n M` and linearized
Kronecker covariance `PaperLib.Matrix.piKroneckerMat S`. -/
theorem map_vecMeasurableEquiv_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    (tensorNormalMeasure M S).map (RealTensor.vecMeasurableEquiv D n) =
      multivariateGaussian (RealTensor.vecMeasurableEquiv D n M)
        (PaperLib.Matrix.piKroneckerMat S) := by
  rw [tensorNormalMeasure_of_posSemidef M hS]
  exact TauCeti.Probability.map_comp_multivariateGaussian M (Matrix.PosSemidef.piKronecker hS)
    (RealTensor.piFinEquivColex D n).symm

/-- **Vectorization law equivalence**: a random tensor `X` has law `tensorNormalMeasure M S` if
and only if its co-lexicographic vectorization `PaperLib.RealTensor.vecMeasurableEquiv D n ∘ X` has
law `multivariateGaussian (PaperLib.RealTensor.vecMeasurableEquiv D n M)
(PaperLib.Matrix.piKroneckerMat S)`. -/
theorem hasLaw_tensorNormalMeasure_iff_vec {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    HasLaw X (tensorNormalMeasure M S) P ↔
      HasLaw (fun ω ↦ RealTensor.vecMeasurableEquiv D n (X ω))
        (multivariateGaussian (RealTensor.vecMeasurableEquiv D n M)
          (PaperLib.Matrix.piKroneckerMat S)) P := by
  let e := RealTensor.vecMeasurableEquiv D n
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have hmap := (hasLaw_map e.measurable.aemeasurable).comp hX
    rwa [map_vecMeasurableEquiv_tensorNormalMeasure M hS] at hmap
  · have hXeq : X = e.symm ∘ (fun ω ↦ e (X ω)) := funext fun ω ↦ (e.symm_apply_apply (X ω)).symm
    have hmap := (hasLaw_map e.symm.measurable.aemeasurable).comp hY
    rw [← hXeq, ← map_vecMeasurableEquiv_tensorNormalMeasure M hS,
      Measure.map_map e.symm.measurable e.measurable] at hmap
    simpa using hmap

/-! ### Lebesgue density bridge -/

/-- Pointwise agreement between `tensorNormalPDFReal M S` and
`TauCeti.Probability.multivariateGaussianPDFReal M (Matrix.piKronecker S)` when every `S i` is
positive definite and every `n i` is positive. -/
theorem tensorNormalPDFReal_eq_multivariateGaussianPDFReal {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) (X : RealTensor D n) :
    tensorNormalPDFReal M S X =
      TauCeti.Probability.multivariateGaussianPDFReal M (Matrix.piKronecker S) X := by
  rw [tensorNormalPDFReal_of_posDef M hS hn X,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [rpow_neg_one_div_two_det_piKronecker hS hn,
    inner_toEuclideanLin_piKronecker_inv S (X - M)]
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- **Lebesgue density of `tensorNormalMeasure`**: when every mode covariance `S i` is positive
definite and every mode dimension `n i` is positive, `tensorNormalMeasure M S` equals
`volume.withDensity (tensorNormalPDF M S)`. -/
theorem tensorNormalMeasure_eq_withDensity {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    tensorNormalMeasure M S = volume.withDensity (tensorNormalPDF M S) := by
  have hS_psd : ∀ i, (S i).PosSemidef := fun i ↦ (hS i).posSemidef
  rw [tensorNormalMeasure_of_posSemidef M hS_psd,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.piKronecker hS) M]
  refine withDensity_congr_ae (ae_of_all _ fun X ↦ ?_)
  rw [tensorNormalPDF_eq_ofReal, TauCeti.Probability.multivariateGaussianPDF_def,
    tensorNormalPDFReal_eq_multivariateGaussianPDFReal M hS hn X]

/-- `tensorNormalPDFReal M S` is Lebesgue integrable for all parameters. -/
theorem integrable_tensorNormalPDFReal {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Integrable (tensorNormalPDFReal M S) := by
  by_cases h : (∀ i, (S i).PosDef) ∧ (∀ i, 0 < n i)
  · exact TauCeti.Probability.integrable_of_eq_withDensity
      (tensorNormalMeasure_eq_withDensity M h.1 h.2)
      (measurable_tensorNormalPDFReal M S).aemeasurable
      (ae_of_all _ (tensorNormalPDFReal_nonneg M S))
  · have heq : tensorNormalPDFReal M S = 0 := funext fun X ↦ tensorNormalPDFReal_of_not M h X
    rw [heq]
    exact integrable_zero _ _ _

/-- Total `ℝ≥0∞` mass of `tensorNormalPDF M S`. -/
@[simp]
theorem lintegral_tensorNormalPDF_eq_one {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    ∫⁻ X : RealTensor D n, tensorNormalPDF M S X = 1 := by
  have h : tensorNormalMeasure M S Set.univ = 1 := measure_univ
  rwa [tensorNormalMeasure_eq_withDensity M hS hn, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- `tensorNormalPDFReal M S` integrates to `1` over `RealTensor D n` when every `S i` is
positive definite and every `n i` is positive. -/
theorem integral_tensorNormalPDFReal_eq_one {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    ∫ X : RealTensor D n, tensorNormalPDFReal M S X = 1 := by
  simp_rw [← toReal_tensorNormalPDF]
  rw [integral_toReal (measurable_tensorNormalPDF M S).aemeasurable
      (ae_of_all _ fun X ↦ (tensorNormalPDF_ne_top M S X).lt_top),
    lintegral_tensorNormalPDF_eq_one M hS hn, ENNReal.toReal_one]

/-- A random tensor with law `tensorNormalMeasure M S` admits a Lebesgue density when every
`S i` is positive definite and every `n i` is positive. -/
theorem hasPDF_of_hasLaw_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i)
    (hX : HasLaw X (tensorNormalMeasure M S) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_tensorNormalPDF M S).aemeasurable
    (by rwa [← tensorNormalMeasure_eq_withDensity M hS hn])

/-- Identification of `MeasureTheory.pdf` for a random tensor with law `tensorNormalMeasure M S`. -/
theorem pdf_eq_tensorNormalPDF_of_hasLaw_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i)
    (hX : HasLaw X (tensorNormalMeasure M S) P) :
    pdf X P =ᵐ[volume] tensorNormalPDF M S :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_tensorNormalPDF M S).aemeasurable
    (by rwa [← tensorNormalMeasure_eq_withDensity M hS hn])

/-- Radon–Nikodym derivative of `tensorNormalMeasure M S` with respect to Lebesgue volume. -/
theorem rnDeriv_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    (tensorNormalMeasure M S).rnDeriv volume =ᵐ[volume] tensorNormalPDF M S := by
  rw [tensorNormalMeasure_eq_withDensity M hS hn]
  exact Measure.rnDeriv_withDensity volume (measurable_tensorNormalPDF M S)

/-- Density characterization of `HasLaw X (tensorNormalMeasure M S) P`. -/
theorem hasLaw_tensorNormalMeasure_iff_pdf {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosDef) (hn : ∀ i, 0 < n i) :
    HasLaw X (tensorNormalMeasure M S) P ↔
      HasPDF X P ∧ pdf X P =ᵐ[volume] tensorNormalPDF M S := by
  refine ⟨fun hX ↦ ⟨hasPDF_of_hasLaw_tensorNormalMeasure M hS hn hX,
      pdf_eq_tensorNormalPDF_of_hasLaw_tensorNormalMeasure M hS hn hX⟩,
    fun ⟨hpdf, heq⟩ ↦ ?_⟩
  have h1 : HasLaw X (volume.withDensity (pdf X P)) P :=
    ⟨hpdf.aemeasurable, map_eq_withDensity_pdf X P volume⟩
  rwa [withDensity_congr_ae heq, ← tensorNormalMeasure_eq_withDensity M hS hn] at h1

/-! ### Characteristic function, moments, and order-2 matrix normal bridge -/

/-- **Characteristic function of `tensorNormalMeasure`**: when every `S i` is positive
semidefinite, `charFun (tensorNormalMeasure M S) t` equals
`Complex.exp ((⟪t, M⟫ : ℝ) * Complex.I -
((t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) : ℂ) / 2)`. -/
theorem charFun_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) (t : RealTensor D n) :
    charFun (tensorNormalMeasure M S) t =
      Complex.exp ((⟪t, M⟫ : ℝ) * Complex.I -
        ((t.ofLp ⬝ᵥ Matrix.piKronecker S *ᵥ t.ofLp : ℝ) : ℂ) / 2) := by
  rw [tensorNormalMeasure_of_posSemidef M hS,
    charFun_multivariateGaussian (Matrix.PosSemidef.piKronecker hS) t]

/-- The identity on `RealTensor D n` belongs to `L²` under `tensorNormalMeasure M S`. -/
theorem memLp_id_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    MemLp id 2 (tensorNormalMeasure M S) := by
  by_cases hS : ∀ i, (S i).PosSemidef
  · rw [tensorNormalMeasure_of_posSemidef M hS]
    exact IsGaussian.memLp_two_id
  · rw [tensorNormalMeasure_of_not M hS]
    exact memLp_dirac eNorm_lt_top

/-- The identity on `RealTensor D n` is integrable under `tensorNormalMeasure M S`. -/
theorem integrable_id_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    Integrable id (tensorNormalMeasure M S) :=
  (memLp_id_tensorNormalMeasure M S).integrable one_le_two

/-- **Mean of `tensorNormalMeasure`**: `∫ X, X ∂(tensorNormalMeasure M S) = M` for all
parameters. -/
@[simp]
theorem integral_id_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    ∫ X : RealTensor D n, X ∂(tensorNormalMeasure M S) = M := by
  by_cases hS : ∀ i, (S i).PosSemidef
  · rw [tensorNormalMeasure_of_posSemidef M hS, integral_id_multivariateGaussian]
  · rw [tensorNormalMeasure_of_not M hS, integral_dirac]

/-- Bochner mean of a random tensor with law `tensorNormalMeasure M S`. -/
theorem integral_of_hasLaw_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → RealTensor D n}
    (M : RealTensor D n) (S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hX : HasLaw X (tensorNormalMeasure M S) P) :
    ∫ ω, X ω ∂P = M := by
  rw [hX.integral_eq, integral_id_tensorNormalMeasure M S]

/-- **Covariance matrix of `tensorNormalMeasure`**: when every `S i` is positive semidefinite,
`TauCeti.covMatrix (tensorNormalMeasure M S) = Matrix.piKronecker S`. -/
@[simp]
theorem covMatrix_tensorNormalMeasure {D : ℕ} {n : Fin D → ℕ}
    (M : RealTensor D n) {S : (i : Fin D) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    TauCeti.covMatrix (tensorNormalMeasure M S) = Matrix.piKronecker S := by
  rw [tensorNormalMeasure_of_posSemidef M hS,
    TauCeti.Probability.covMatrix_multivariateGaussian M (Matrix.PosSemidef.piKronecker hS)]

/-- **Order-2 matrix normal bridge**: pushing forward the order-2 tensor normal law
`tensorNormalMeasure (PaperLib.RealTensor.matrixEquivTensorTwo k m M)
(PaperLib.Matrix.matFinTwo U V)` along
`(PaperLib.RealTensor.matrixMeasurableEquivTensorTwo k m).symm` recovers
`TauCeti.Probability.matrixNormalMeasure M U V`. -/
theorem map_matrixMeasurableEquivTensorTwo_symm_tensorNormalMeasure (k m : ℕ)
    (M : Matrix (Fin k) (Fin m) ℝ) {U : Matrix (Fin k) (Fin k) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (tensorNormalMeasure (RealTensor.matrixEquivTensorTwo k m M)
        (PaperLib.Matrix.matFinTwo U V)).map
      (RealTensor.matrixMeasurableEquivTensorTwo k m).symm =
      TauCeti.Probability.matrixNormalMeasure M U V := by
  have hUV : ∀ i : Fin 2, (PaperLib.Matrix.matFinTwo U V i).PosSemidef := fun i ↦ by
    fin_cases i <;> simp [hU, hV]
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (RealTensor.matrixEquivTensorTwo k m M) (Matrix.PosSemidef.piKronecker hUV)
    (RealTensor.prodEquivPiFinTwo k m)
  have hm_eq : (WithLp.toLp 2 fun p : Fin m × Fin k ↦
      (RealTensor.matrixEquivTensorTwo k m M) (RealTensor.prodEquivPiFinTwo k m p)) =
      WithLp.toLp 2 M.vec := by
    ext ⟨j, i⟩
    simp [RealTensor.matrixEquivTensorTwo_apply, Matrix.vec]
  rw [PaperLib.Matrix.piKronecker_two_eq, hm_eq] at hmap
  have hcomp : (fun x : RealTensor 2 ![k, m] ↦
      WithLp.toLp 2 fun p : Fin m × Fin k ↦ x (RealTensor.prodEquivPiFinTwo k m p)) =
      (TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin m) (α := ℝ) 2) ∘
        (RealTensor.matrixMeasurableEquivTensorTwo k m).symm := by
    funext T
    ext ⟨j, i⟩
    simp only [Function.comp_apply, TauCeti.matrixVecMeasurableEquiv_apply,
      RealTensor.matrixMeasurableEquivTensorTwo_symm_apply]
    rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    ← tensorNormalMeasure_of_posSemidef _ hUV] at hmap
  have hsymm := congrArg
    (Measure.map (TauCeti.matrixVecMeasurableEquiv (m := Fin k) (n := Fin m) (α := ℝ) 2).symm)
    hmap
  rw [Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    (TauCeti.matrixVecMeasurableEquiv 2).symm_comp_self, Measure.map_id,
    ← TauCeti.Probability.matrixNormalMeasure_of_posSemidef M hU hV] at hsymm
  exact hsymm

/-- Forward order-2 bridge: pushing forward `TauCeti.Probability.matrixNormalMeasure M U V` along
`PaperLib.RealTensor.matrixMeasurableEquivTensorTwo k m` yields
`tensorNormalMeasure (PaperLib.RealTensor.matrixEquivTensorTwo k m M)
(PaperLib.Matrix.matFinTwo U V)`. -/
theorem map_matrixMeasurableEquivTensorTwo_matrixNormalMeasure (k m : ℕ)
    (M : Matrix (Fin k) (Fin m) ℝ) {U : Matrix (Fin k) (Fin k) ℝ}
    {V : Matrix (Fin m) (Fin m) ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    (TauCeti.Probability.matrixNormalMeasure M U V).map
      (RealTensor.matrixMeasurableEquivTensorTwo k m) =
      tensorNormalMeasure (RealTensor.matrixEquivTensorTwo k m M)
        (PaperLib.Matrix.matFinTwo U V) := by
  rw [← map_matrixMeasurableEquivTensorTwo_symm_tensorNormalMeasure k m M hU hV,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

/-- Pointwise density bridge identifying the order-2 tensor normal density with
`TauCeti.Probability.matrixNormalPDFReal`. -/
theorem tensorNormalPDFReal_matrixEquivTensorTwo (k m : ℕ) (M X : Matrix (Fin k) (Fin m) ℝ)
    {U : Matrix (Fin k) (Fin k) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.PosDef) (hV : V.PosDef) (hk : 0 < k) (hm : 0 < m) :
    tensorNormalPDFReal (RealTensor.matrixEquivTensorTwo k m M) (PaperLib.Matrix.matFinTwo U V)
        (RealTensor.matrixEquivTensorTwo k m X) =
      TauCeti.Probability.matrixNormalPDFReal M U V X := by
  have hUV : ∀ i : Fin 2, (PaperLib.Matrix.matFinTwo U V i).PosDef := fun i ↦ by
    fin_cases i <;> simp [hU, hV]
  have hn : ∀ i : Fin 2, 0 < (![k, m] i) := fun i ↦ by
    fin_cases i <;> simp [hk, hm]
  rw [tensorNormalPDFReal_of_posDef _ hUV hn,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef M X hU hV]
  simp only [Fintype.card_fin]
  have hprod : ∏ i : Fin 2, ![k, m] i = k * m := Fin.prod_univ_two ![k, m]
  rw [hprod, Fin.prod_univ_two]
  simp only [PaperLib.Matrix.matFinTwo_zero, PaperLib.Matrix.matFinTwo_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexpU : -(((k : ℝ) * (m : ℝ)) / (2 * (k : ℝ))) = -(m : ℝ) / 2 := by
    field_simp
  have hexpV : -(((k : ℝ) * (m : ℝ)) / (2 * (m : ℝ))) = -(k : ℝ) / 2 := by
    field_simp
  rw [hexpU, hexpV]
  have hmatInv : (fun i : Fin 2 ↦ (PaperLib.Matrix.matFinTwo U V i)⁻¹) =
      PaperLib.Matrix.matFinTwo U⁻¹ V⁻¹ := by
    ext i a b
    fin_cases i <;> rfl
  have hsub : RealTensor.matrixEquivTensorTwo k m X - RealTensor.matrixEquivTensorTwo k m M =
      RealTensor.matrixEquivTensorTwo k m (X - M) := by
    ext idx
    rfl
  have hquad : (RealTensor.matrixEquivTensorTwo k m X -
      RealTensor.matrixEquivTensorTwo k m M).ofLp ⬝ᵥ
      Matrix.piKronecker (fun i ↦ (PaperLib.Matrix.matFinTwo U V i)⁻¹) *ᵥ
      (RealTensor.matrixEquivTensorTwo k m X - RealTensor.matrixEquivTensorTwo k m M).ofLp =
      (V⁻¹ * (X - M)ᵀ * U⁻¹ * (X - M)).trace := by
    rw [hsub, hmatInv,
      ← RealTensor.inner_piKronecker_two_eq_trace_of_isSymm k m U⁻¹ hV.isHermitian.isSymm.inv
        (X - M) (X - M)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  ac_rfl

/-! ### Concrete `2 × 3 × 2` witness -/

section Witness

/-- Concrete order-3 tensor normal witness on `PaperLib.RealTensor 3 ![2, 3, 2]` built from
`PaperLib.RealTensor.orderThreeKronTensor` and `PaperLib.Matrix.orderThreeKronWitness`: it is a
probability measure with an everywhere positive Lebesgue density, mean
`PaperLib.RealTensor.orderThreeKronTensor` (whose co-lexicographic coordinate `11` equals `8`),
Kronecker covariance `Matrix.piKronecker PaperLib.Matrix.orderThreeKronWitness` of determinant
`3 ^ 6 * 21 ^ 4 * 7 ^ 6`, and vectorized law
`multivariateGaussian (PaperLib.RealTensor.vecMeasurableEquiv 3 ![2, 3, 2] M)
(PaperLib.Matrix.piKroneckerMat PaperLib.Matrix.orderThreeKronWitness)`. -/
theorem witnessTensorNormal_properties :
    let M : RealTensor 3 ![2, 3, 2] := RealTensor.orderThreeKronTensor
    let S := PaperLib.Matrix.orderThreeKronWitness
    let ν := tensorNormalMeasure M S
    IsProbabilityMeasure ν ∧ HasPDF id ν ∧
      (∀ X : RealTensor 3 ![2, 3, 2], 0 < tensorNormalPDFReal M S X) ∧
      (∫ X : RealTensor 3 ![2, 3, 2], X ∂ν) = M ∧
      TauCeti.covMatrix ν = Matrix.piKronecker S ∧
      (TauCeti.covMatrix ν).det = 3 ^ 6 * 21 ^ 4 * 7 ^ 6 ∧
      ν.map (RealTensor.vecMeasurableEquiv 3 ![2, 3, 2]) =
        multivariateGaussian (RealTensor.vecMeasurableEquiv 3 ![2, 3, 2] M)
          (PaperLib.Matrix.piKroneckerMat S) ∧
      RealTensor.vecMeasurableEquiv 3 ![2, 3, 2]
        (∫ X : RealTensor 3 ![2, 3, 2], X ∂ν) ⟨11, by decide⟩ = 8 := by
  intro M S ν
  have hS : ∀ i : Fin 3, (S i).PosDef := PaperLib.Matrix.posDef_orderThreeKronWitness
  have hS_psd : ∀ i : Fin 3, (S i).PosSemidef := fun i ↦ (hS i).posSemidef
  have hn : ∀ i : Fin 3, 0 < (![2, 3, 2] i) := by decide
  refine ⟨inferInstance,
    hasPDF_of_hasLaw_tensorNormalMeasure M hS hn HasLaw.id,
    fun X ↦ tensorNormalPDFReal_pos M hS hn X,
    integral_id_tensorNormalMeasure M S,
    covMatrix_tensorNormalMeasure M hS_psd,
    ?_,
    map_vecMeasurableEquiv_tensorNormalMeasure M hS_psd,
    ?_⟩
  · rw [covMatrix_tensorNormalMeasure M hS_psd]
    exact PaperLib.Matrix.det_piKronecker_orderThreeKronWitness
  · rw [integral_id_tensorNormalMeasure M S]
    exact RealTensor.vecMeasurableEquiv_orderThreeKronTensor

end Witness

end ProbabilityTheory

end
