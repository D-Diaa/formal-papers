/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import PaperLib.Probability.RandomMatrix.SpikedWigner
public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.SherringtonKirkpatrick

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy

/-!
# Normalized GOE Coupling Bridge, Tilted Gibbs Measures, and TAP Free Energy for the SK Model

Finite-volume Thouless–Anderson–Palmer (TAP) functionals, exponentially tilted Gibbs measures, and
coupling bridges for normalized Gaussian Orthogonal Ensemble (GOE) disorder laws in the
Sherrington–Kirkpatrick (SK) spin-glass model:

1. **Normalized GOE coupling bridge**: pushforward identification of `normalizedGoeMatrixMeasure n`
   with `(goeMatrixMeasure n).map skCouplingMatrix` and non-degeneracy of the zero matrix for
   `1 ≤ n`.
2. **Tilted SK Gibbs measures**: exponential-tilt ensembles built on
   `isingGibbsMeasure 1 (β • A) y`, zero-field recovery of `skMatrixPartition` and
   `skGibbsMeasure`, exact `tanh` magnetization at `β = 0`, magnetization bounds in `[-1, 1]`, and
   PSD spin covariances with diagonal $\chi_{i, i} = 1 - m_i^2$.
3. **Spin binary entropy and TAP functional**: spin-coordinate binary entropy and its derivative on
   `(-1, 1)`, TAP free energy and stationarity residual with coordinate-derivative consistency and
   exact `β = 0` tilted-Gibbs stationarity, Onsager reaction shift and trace identity, TAP Hessian
   symmetry, zero-magnetization reductions, and general positive-definiteness criteria via the
   Euclidean operator norm.
4. **Vector magnetization and spin overlaps**: site-averaged magnetization and normalized
   full-system overlap built on `ProbabilityTheory.siteOverlap`.

## Main definitions

* `PaperLib.ProbabilityTheory.tiltedSKPartition`, `PaperLib.ProbabilityTheory.tiltedSKFreeEnergy`,
  `PaperLib.ProbabilityTheory.tiltedSKGibbsMeasure`, `PaperLib.ProbabilityTheory.tiltedSKExpect`,
  `PaperLib.ProbabilityTheory.tiltedSKMagnetization`,
  `PaperLib.ProbabilityTheory.tiltedSKCovariance`: tilted SK partition function, free energy,
  Gibbs measure, expectation, magnetization, and covariance.
* `PaperLib.ProbabilityTheory.spinBinaryEntropy`, `PaperLib.ProbabilityTheory.tapFreeEnergy`,
  `PaperLib.ProbabilityTheory.tapEntropyHessDiag`, `PaperLib.ProbabilityTheory.tapOnsagerShift`,
  `PaperLib.ProbabilityTheory.tapHessian`, `PaperLib.ProbabilityTheory.tapInvHessian`,
  `PaperLib.ProbabilityTheory.tapStationarityResidual`: spin binary entropy, TAP free energy
  functional, Hessian, inverse Hessian, and stationarity residual.
* `PaperLib.ProbabilityTheory.vecMagnetization`, `PaperLib.ProbabilityTheory.spinOverlap`: vector
  magnetization and normalized full-system spin overlap.

## Main results

* `PaperLib.ProbabilityTheory.normalizedGoeMatrixMeasure_eq_map_skCouplingMatrix`,
  `PaperLib.ProbabilityTheory.not_isNormalizedGOEMatrix_zero`: normalized GOE coupling bridge and
  zero-matrix exclusion.
* `PaperLib.ProbabilityTheory.tiltedSKPartition_pos`,
  `PaperLib.ProbabilityTheory.tiltedSKPartition_zero_field`,
  `PaperLib.ProbabilityTheory.tiltedSKGibbsMeasure_zero_field`,
  `PaperLib.ProbabilityTheory.tiltedSKMagnetization_zero_beta`,
  `PaperLib.ProbabilityTheory.abs_tiltedSKMagnetization_le_one`,
  `PaperLib.ProbabilityTheory.posSemidef_tiltedSKCovariance`,
  `PaperLib.ProbabilityTheory.tiltedSKCovariance_diag`: positivity, zero-field recovery,
  zero-temperature decoupling, magnetization bounds, and susceptibility identities.
* `PaperLib.ProbabilityTheory.hasDerivAt_spinBinaryEntropy`,
  `PaperLib.ProbabilityTheory.hasDerivAt_tapFreeEnergy_update`,
  `PaperLib.ProbabilityTheory.tapStationarityResidual_zero_beta_tiltedSKMagnetization`,
  `PaperLib.ProbabilityTheory.tapOnsagerShift_eq_trace_inv_diag`,
  `PaperLib.ProbabilityTheory.tapHessian_isHermitian`,
  `PaperLib.ProbabilityTheory.tapHessian_zero_mag`,
  `PaperLib.ProbabilityTheory.tapHessian_zero_beta_posDef`,
  `PaperLib.ProbabilityTheory.tapHessian_zero_mag_posDef_of_mul_l2_opNorm_lt`,
  `PaperLib.ProbabilityTheory.tapHessian_zero_mag_posDef_of_l2_opNorm_lt`: derivative, stationarity,
  trace, symmetry, and positive-definiteness results for the TAP functional.
* `PaperLib.ProbabilityTheory.vecMagnetization_eq_spinOverlap_ones`,
  `PaperLib.ProbabilityTheory.abs_vecMagnetization_le_one`,
  `PaperLib.ProbabilityTheory.abs_spinOverlap_le_one`,
  `PaperLib.ProbabilityTheory.tapOnsagerShift_eq_one_sub_spinOverlap_self`: vector magnetization
  and overlap identities.

## References

* D. Sherrington and S. Kirkpatrick, *Solvable model of a spin-glass*, Phys. Rev. Lett. **35**
  (1975), 1792–1796.
* D. J. Thouless, P. W. Anderson, and R. G. Palmer, *Solution of 'solvable model of a spin-glass'*,
  Philos. Mag. **35** (1977), 593–601.
* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete 54, Springer, 2011.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section NormalizedGOE

/-- For every dimension `n : ℕ`, the canonical normalized GOE measure
`normalizedGoeMatrixMeasure n` coincides with the pushforward of `goeMatrixMeasure n` under
`skCouplingMatrix`. -/
theorem normalizedGoeMatrixMeasure_eq_map_skCouplingMatrix (n : ℕ) :
    normalizedGoeMatrixMeasure n = (goeMatrixMeasure n).map skCouplingMatrix := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hprob : IsProbabilityMeasure ((goeMatrixMeasure 0).map skCouplingMatrix) :=
      (Measure.isProbabilityMeasure_map_iff measurable_skCouplingMatrix.aemeasurable).2
        inferInstance
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      subst hs
      rw [measure_univ, @measure_univ _ _ _ hprob]
  · rw [normalizedGoeMatrixMeasure_eq_map_goeMatrixMeasure hn]
    congr 1
    funext G
    rw [skCouplingMatrix_def, one_div]

/-- Negative non-degeneracy witness: for `1 ≤ n`, the deterministic zero matrix is never a
normalized GOE matrix under any measure `P`. -/
theorem not_isNormalizedGOEMatrix_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    (P : Measure Ω) :
    ¬ IsNormalizedGOEMatrix (fun _ : Ω ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) P := by
  intro hA
  have hP : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hdiag := hA.hasLaw_diag ⟨0, hn⟩
  have hdirac : P.map (fun _ : Ω ↦ (0 : ℝ)) = gaussianReal 0 0 := by
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  have heq : gaussianReal 0 0 = gaussianReal 0 (2 / (n : ℝ≥0)) := by
    rw [← hdirac]; exact hdiag.map_eq
  have hvar : (0 : ℝ) = (2 : ℝ) / (n : ℝ) := by
    have hv := congrArg NNReal.toReal (gaussianReal_ext_iff.mp heq).2
    simpa using hv
  have hpos : (0 : ℝ) < (2 : ℝ) / (n : ℝ) := div_pos two_pos (Nat.cast_pos.mpr hn)
  linarith

end NormalizedGOE

section TiltedSKGibbs

/-- Tilted Sherrington–Kirkpatrick partition function $Z_{V, \beta, A}(y) = Z_V(1, \beta A, y)$. -/
@[expose] noncomputable def tiltedSKPartition {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : ℝ := isingPartition 1 (β • A) y

/-- Definitional unfolding of `tiltedSKPartition`. -/
theorem tiltedSKPartition_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : tiltedSKPartition β A y = isingPartition 1 (β • A) y := rfl

/-- Tilted Sherrington–Kirkpatrick log-partition free energy $\Psi_{V, \beta, A}(y)$. -/
@[expose] noncomputable def tiltedSKFreeEnergy {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : ℝ := isingPressure 1 (β • A) y

/-- Definitional unfolding of `tiltedSKFreeEnergy`. -/
theorem tiltedSKFreeEnergy_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : tiltedSKFreeEnergy β A y = isingPressure 1 (β • A) y := rfl

/-- Tilted Sherrington–Kirkpatrick Gibbs probability measure on `V → Bool`. -/
@[expose] noncomputable def tiltedSKGibbsMeasure {V : Type*} [Fintype V] (β : ℝ)
    (A : Matrix V V ℝ) (y : V → ℝ) : Measure (V → Bool) := isingGibbsMeasure 1 (β • A) y

/-- Definitional unfolding of `tiltedSKGibbsMeasure`. -/
theorem tiltedSKGibbsMeasure_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : tiltedSKGibbsMeasure β A y = isingGibbsMeasure 1 (β • A) y := rfl

/-- Expectation of an observable $g : (V \to \mathrm{Bool}) \to \mathbb{R}$ under
`tiltedSKGibbsMeasure β A y`. -/
@[expose] noncomputable def tiltedSKExpect {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (g : (V → Bool) → ℝ) : ℝ := isingExpect 1 (β • A) y g

/-- Definitional unfolding of `tiltedSKExpect`. -/
theorem tiltedSKExpect_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (g : (V → Bool) → ℝ) :
    tiltedSKExpect β A y g = isingExpect 1 (β • A) y g := rfl

/-- Local magnetization $m_i(\beta, A, y) = \langle s(\omega_i) \rangle_{\beta, A, y}$ under
`tiltedSKGibbsMeasure β A y`. -/
@[expose] noncomputable def tiltedSKMagnetization {V : Type*} [Fintype V] (β : ℝ)
    (A : Matrix V V ℝ) (y : V → ℝ) (i : V) : ℝ :=
  tiltedSKExpect β A y (fun ω ↦ isingSpin (ω i))

/-- Definitional unfolding of `tiltedSKMagnetization` as a site vector. -/
theorem tiltedSKMagnetization_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) :
    tiltedSKMagnetization β A y = fun i ↦ tiltedSKExpect β A y (fun ω ↦ isingSpin (ω i)) := rfl

/-- Coordinate evaluation of `tiltedSKMagnetization`. -/
@[simp, grind =]
theorem tiltedSKMagnetization_apply {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (i : V) :
    tiltedSKMagnetization β A y i = tiltedSKExpect β A y (fun ω ↦ isingSpin (ω i)) := rfl

/-- Spin susceptibility / covariance matrix
$\chi_{i, j}(\beta, A, y) = \mathrm{Cov}_{1, \beta A, y}(\{i\}, \{j\})$. -/
@[expose] noncomputable def tiltedSKCovariance {V : Type*} [Fintype V] (β : ℝ)
    (A : Matrix V V ℝ) (y : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ isingSpinCov 1 (β • A) y {i} {j}

/-- Definitional unfolding of `tiltedSKCovariance`. -/
theorem tiltedSKCovariance_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) :
    tiltedSKCovariance β A y = Matrix.of fun i j ↦ isingSpinCov 1 (β • A) y {i} {j} := rfl

/-- Entrywise evaluation of `tiltedSKCovariance`. -/
@[simp, grind =]
theorem tiltedSKCovariance_apply {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (i j : V) :
    tiltedSKCovariance β A y i j = isingSpinCov 1 (β • A) y {i} {j} := rfl

/-- The tilted SK partition function is strictly positive for all finite vertex types `V`. -/
theorem tiltedSKPartition_pos {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : 0 < tiltedSKPartition β A y := isingPartition_pos 1 (β • A) y

/-- The tilted SK Gibbs measure is a probability measure for all parameters. -/
instance instIsProbabilityMeasureTiltedSKGibbsMeasure {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (y : V → ℝ) :
    IsProbabilityMeasure (tiltedSKGibbsMeasure β A y) :=
  instIsProbabilityMeasureIsingGibbsMeasure 1 (β • A) y

private lemma isingBoltzmannWeight_one_smul_zero {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (ω : V → Bool) :
    isingBoltzmannWeight 1 (β • A) 0 ω = skBoltzmannWeight β A ω := by
  rw [isingBoltzmannWeight_def, skBoltzmannWeight_def, isingHamiltonian_def,
    skMatrixHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Matrix.smul_apply,
    smul_eq_mul, neg_mul, one_mul, neg_neg]
  congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- At zero tilt `y = 0`, `tiltedSKPartition β A 0` equals `skMatrixPartition β A`. -/
@[simp, grind =]
theorem tiltedSKPartition_zero_field {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ) :
    tiltedSKPartition β A 0 = skMatrixPartition β A := by
  rw [tiltedSKPartition_def, isingPartition_def, skMatrixPartition_def]
  exact Finset.sum_congr rfl fun ω _ ↦ isingBoltzmannWeight_one_smul_zero β A ω

/-- At zero tilt `y = 0`, `tiltedSKGibbsMeasure β A 0` equals `skGibbsMeasure β A`. -/
@[simp, grind =]
theorem tiltedSKGibbsMeasure_zero_field {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ) :
    tiltedSKGibbsMeasure β A 0 = skGibbsMeasure β A := by
  rw [tiltedSKGibbsMeasure_def, isingGibbsMeasure_def, skGibbsMeasure_def]
  congr 1; funext ω; exact isingBoltzmannWeight_one_smul_zero β A ω

/-- At zero inverse temperature `β = 0`, the tilted SK spins decouple and the local magnetization
equals `Real.tanh (y i)`. -/
theorem tiltedSKMagnetization_zero_beta {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (y : V → ℝ) (i : V) :
    tiltedSKMagnetization 0 A y i = Real.tanh (y i) := by
  classical
  rw [tiltedSKMagnetization_apply, tiltedSKExpect_def, isingExpect_eq_tsum,
    isingPartition_eq_tsum, zero_smul, tsum_fintype, tsum_fintype]
  have hw : ∀ ω : V → Bool,
      isingBoltzmannWeight 1 (0 : Matrix V V ℝ) y ω =
        ∏ j : V, Real.exp (y j * isingSpin (ω j)) := fun ω ↦ by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    simp [Real.exp_sum]
  have hden : ∑ ω : V → Bool, isingBoltzmannWeight 1 (0 : Matrix V V ℝ) y ω =
      ∏ j : V, (2 * Real.cosh (y j)) := by
    simp_rw [hw]
    rw [← Fintype.prod_sum (fun j (b : Bool) ↦ Real.exp (y j * isingSpin b))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.cosh_eq]
    ring
  have hnum : ∑ ω : V → Bool, isingBoltzmannWeight 1 (0 : Matrix V V ℝ) y ω * isingSpin (ω i) =
      (2 * Real.sinh (y i)) * ∏ j ∈ Finset.univ.erase i, (2 * Real.cosh (y j)) := by
    have hterm : ∀ ω : V → Bool,
        isingBoltzmannWeight 1 (0 : Matrix V V ℝ) y ω * isingSpin (ω i) =
          ∏ j : V, (if j = i then Real.exp (y j * isingSpin (ω j)) * isingSpin (ω j)
            else Real.exp (y j * isingSpin (ω j))) := fun ω ↦ by
      rw [hw ω, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest :
          ∏ j ∈ Finset.univ.erase i,
              (if j = i then Real.exp (y j * isingSpin (ω j)) * isingSpin (ω j)
                else Real.exp (y j * isingSpin (ω j))) =
            ∏ j ∈ Finset.univ.erase i, Real.exp (y j * isingSpin (ω j)) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun j (b : Bool) ↦ if j = i then Real.exp (y j * isingSpin b) * isingSpin b
        else Real.exp (y j * isingSpin b)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp only [↓reduceIte, Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.sinh_eq]
      ring
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, Fintype.sum_bool, isingSpin_true,
        isingSpin_false, Real.cosh_eq]
      ring
  rw [hnum, hden, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod_ne : (∏ j ∈ Finset.univ.erase i, (2 * Real.cosh (y j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity [Real.cosh_pos (y j)]
  rw [mul_div_mul_right _ _ hprod_ne, mul_div_mul_left _ _ two_ne_zero, Real.tanh_eq_sinh_div_cosh]

/-- Every local magnetization under the tilted SK Gibbs measure has absolute value at most `1`.
-/
theorem abs_tiltedSKMagnetization_le_one {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (i : V) : |tiltedSKMagnetization β A y i| ≤ 1 := by
  rw [tiltedSKMagnetization_apply, tiltedSKExpect_def, isingExpect_def, ← tiltedSKGibbsMeasure_def]
  calc |∫ ω, isingSpin (ω i) ∂tiltedSKGibbsMeasure β A y|
      ≤ ∫ ω, |isingSpin (ω i)| ∂tiltedSKGibbsMeasure β A y := abs_integral_le_integral_abs
    _ = ∫ _ : V → Bool, (1 : ℝ) ∂tiltedSKGibbsMeasure β A y := by simp_rw [abs_isingSpin]
    _ = 1 := by simp [integral_const, probReal_univ]

/-- Every local magnetization under the tilted SK Gibbs measure lies in `[-1, 1]`. -/
theorem tiltedSKMagnetization_mem_Icc {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (i : V) : tiltedSKMagnetization β A y i ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_tiltedSKMagnetization_le_one β A y i)

/-- Transposition invariance of `tiltedSKCovariance`. -/
theorem tiltedSKCovariance_transpose {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : (tiltedSKCovariance β A y)ᵀ = tiltedSKCovariance β A y := by
  ext i j; simp [tiltedSKCovariance_apply, isingSpinCov_comm]

/-- Symmetry (`IsHermitian` over `ℝ`) of `tiltedSKCovariance`. -/
theorem isHermitian_tiltedSKCovariance {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : (tiltedSKCovariance β A y).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  simp [tiltedSKCovariance_apply, isingSpinCov_comm]

/-- Positive-semidefiniteness of `tiltedSKCovariance`. -/
theorem posSemidef_tiltedSKCovariance {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) : (tiltedSKCovariance β A y).PosSemidef :=
  posSemidef_isingSpinCov_matrix 1 (β • A) y

/-- Exact diagonal identity for the tilted SK spin covariance matrix:
$\chi_{i, i}(\beta, A, y) = 1 - m_i(\beta, A, y)^2$. -/
theorem tiltedSKCovariance_diag {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) (i : V) :
    tiltedSKCovariance β A y i i = 1 - (tiltedSKMagnetization β A y i) ^ 2 := by
  rw [tiltedSKCovariance_apply, isingSpinCov_def]
  have hfirst :
      isingExpect 1 (β • A) y (fun ω ↦ isingSpinProd {i} ω * isingSpinProd {i} ω) = 1 := by
    simp only [isingSpinProd_singleton, ← sq, isingSpin_sq, one_pow, isingExpect_def,
      ← tiltedSKGibbsMeasure_def, integral_const, probReal_univ, smul_eq_mul]
  have hprod : isingSpinProd ({i} : Finset V) = fun ω ↦ isingSpin (ω i) :=
    funext fun ω ↦ isingSpinProd_singleton i ω
  have hsecond :
      isingExpect 1 (β • A) y (isingSpinProd {i}) = tiltedSKMagnetization β A y i := by
    rw [hprod]; simp only [tiltedSKMagnetization_apply, tiltedSKExpect_def]
  rw [hfirst, hsecond, sq]

end TiltedSKGibbs

section SpinEntropyAndTAP

/-- Binary entropy in Ising spin coordinates $x \in [-1, 1]$:
$S(x) = H_2^{\mathrm{nat}}\!\left(\frac{1 + x}{2}\right)$. -/
@[expose] noncomputable def spinBinaryEntropy (x : ℝ) : ℝ := Real.binEntropy ((1 + x) / 2)

/-- Definitional unfolding of `spinBinaryEntropy`. -/
theorem spinBinaryEntropy_def (x : ℝ) :
    spinBinaryEntropy x = Real.binEntropy ((1 + x) / 2) := rfl

private lemma spinBinaryEntropy_eq_realBinaryEntropy (x : ℝ) :
    spinBinaryEntropy x = InformationTheory.realBinaryEntropy ((1 + x) / 2) :=
  (InformationTheory.realBinaryEntropy_eq_binEntropy _).symm

/-- At zero magnetization `x = 0`, `spinBinaryEntropy 0 = Real.log 2`. -/
@[simp, grind =]
theorem spinBinaryEntropy_zero : spinBinaryEntropy 0 = Real.log 2 := by
  rw [spinBinaryEntropy_eq_realBinaryEntropy]; norm_num [InformationTheory.realBinaryEntropy_half]

/-- At full positive polarization `x = 1`, `spinBinaryEntropy 1 = 0`. -/
@[simp, grind =]
theorem spinBinaryEntropy_one : spinBinaryEntropy 1 = 0 := by
  rw [spinBinaryEntropy_eq_realBinaryEntropy]; norm_num

/-- At full negative polarization `x = -1`, `spinBinaryEntropy (-1) = 0`. -/
@[grind =]
theorem spinBinaryEntropy_neg_one : spinBinaryEntropy (-1) = 0 := by
  rw [spinBinaryEntropy_eq_realBinaryEntropy]; norm_num

/-- Even spin-flip symmetry `spinBinaryEntropy (-x) = spinBinaryEntropy x`. -/
@[simp, grind =]
theorem spinBinaryEntropy_neg (x : ℝ) : spinBinaryEntropy (-x) = spinBinaryEntropy x := by
  rw [spinBinaryEntropy_eq_realBinaryEntropy, spinBinaryEntropy_eq_realBinaryEntropy,
    show (1 + -x) / 2 = 1 - (1 + x) / 2 by ring, InformationTheory.realBinaryEntropy_one_sub]

/-- Nonnegativity of `spinBinaryEntropy` on `[-1, 1]`. -/
theorem spinBinaryEntropy_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ spinBinaryEntropy x := by
  rw [spinBinaryEntropy_eq_realBinaryEntropy]
  exact InformationTheory.realBinaryEntropy_nonneg (by linarith [hx.1]) (by linarith [hx.2])

/-- Exact first derivative of `spinBinaryEntropy` on `(-1, 1)`:
$S'(x) = -\frac{1}{2}\log\frac{1 + x}{1 - x}$. -/
theorem hasDerivAt_spinBinaryEntropy {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt spinBinaryEntropy (-(1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))) x := by
  have hfn : spinBinaryEntropy = fun t ↦ InformationTheory.realBinaryEntropy ((1 + t) / 2) :=
    funext spinBinaryEntropy_eq_realBinaryEntropy
  rw [hfn]
  have hp0 : 0 < (1 + x) / 2 := by linarith [hx.1]
  have hp1 : (1 + x) / 2 < 1 := by linarith [hx.2]
  have houter := InformationTheory.hasDerivAt_realBinaryEntropy hp0 hp1
  have hinner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2 : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  refine (houter.comp x hinner).congr_deriv ?_
  have h1mx : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1px : (0 : ℝ) < 1 + x := by linarith [hx.1]
  have hratio : (1 - (1 + x) / 2) / ((1 + x) / 2) = ((1 + x) / (1 - x))⁻¹ := by
    field_simp [h1mx.ne', h1px.ne']; ring
  rw [hratio, Real.log_inv]; ring

/-- Classical finite-volume Thouless–Anderson–Palmer (TAP) free energy functional
$F_{\mathrm{TAP}}(\beta, A, m, y) = -\frac{\beta}{2}\langle m, A m\rangle - \langle y, m\rangle -
\sum_{i \in V} S(m_i) - \frac{1}{4}|V|\beta^2 (1 - \frac{1}{|V|}\sum_{i \in V} m_i^2)^2$,
matching the positive-exponent external tilt $+\langle y, s\rangle$ in `tiltedSKGibbsMeasure`. -/
@[expose] noncomputable def tapFreeEnergy {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (m y : V → ℝ) : ℝ :=
  -(β / 2) * (m ⬝ᵥ (A *ᵥ m)) - (y ⬝ᵥ m) - ∑ i : V, spinBinaryEntropy (m i) -
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 *
      (1 - (Fintype.card V : ℝ)⁻¹ * ∑ i : V, m i ^ 2) ^ 2

/-- Definitional unfolding of `tapFreeEnergy`. -/
theorem tapFreeEnergy_def {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (m y : V → ℝ) :
    tapFreeEnergy β A m y =
      -(β / 2) * (m ⬝ᵥ (A *ᵥ m)) - (y ⬝ᵥ m) - ∑ i : V, spinBinaryEntropy (m i) -
        (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 *
          (1 - (Fintype.card V : ℝ)⁻¹ * ∑ i : V, m i ^ 2) ^ 2 := rfl

/-- Evaluation of `tapFreeEnergy` at zero magnetization `m = 0`:
$F_{\mathrm{TAP}}(\beta, A, 0, y) = -|V| \log 2 - \frac{1}{4}|V|\beta^2$. -/
@[simp, grind =]
theorem tapFreeEnergy_zero_mag {V : Type*} [Fintype V] (β : ℝ) (A : Matrix V V ℝ)
    (y : V → ℝ) :
    tapFreeEnergy β A 0 y =
      -(Fintype.card V : ℝ) * Real.log 2 - (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 := by
  simp [tapFreeEnergy_def]

/-- Diagonal matrix of second derivatives of the negated spin entropy:
$D(m)_{i, i} = (1 - m_i^2)^{-1}$. -/
@[expose] noncomputable def tapEntropyHessDiag {V : Type*} [DecidableEq V] (m : V → ℝ) :
    Matrix V V ℝ := Matrix.diagonal fun i ↦ (1 - m i ^ 2)⁻¹

/-- Definitional unfolding of `tapEntropyHessDiag`. -/
theorem tapEntropyHessDiag_def {V : Type*} [DecidableEq V] (m : V → ℝ) :
    tapEntropyHessDiag m = Matrix.diagonal fun i ↦ (1 - m i ^ 2)⁻¹ := rfl

/-- Entrywise evaluation of `tapEntropyHessDiag`. -/
@[simp, grind =]
theorem tapEntropyHessDiag_apply {V : Type*} [DecidableEq V] (m : V → ℝ) (i j : V) :
    tapEntropyHessDiag m i j = if i = j then (1 - m i ^ 2)⁻¹ else 0 :=
  Matrix.diagonal_apply _ i j

/-- `tapEntropyHessDiag m` is symmetric (`IsHermitian` over `ℝ`). -/
theorem tapEntropyHessDiag_isHermitian {V : Type*} [DecidableEq V] (m : V → ℝ) :
    (tapEntropyHessDiag m).IsHermitian := Matrix.isHermitian_diagonal _

/-- At zero magnetization `m = 0`, `tapEntropyHessDiag 0` equals the identity matrix `1`. -/
@[simp, grind =]
theorem tapEntropyHessDiag_zero {V : Type*} [DecidableEq V] :
    tapEntropyHessDiag (0 : V → ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Positive definiteness of `tapEntropyHessDiag m` for every strictly interior magnetization
`∀ i, |m i| < 1`. -/
theorem tapEntropyHessDiag_posDef {V : Type*} [DecidableEq V] {m : V → ℝ}
    (hm : ∀ i, |m i| < 1) : (tapEntropyHessDiag m).PosDef := by
  rw [tapEntropyHessDiag_def, Matrix.posDef_diagonal_iff]
  intro i
  have hsq : m i ^ 2 < 1 := by rw [← sq_abs (m i)]; nlinarith [abs_nonneg (m i), hm i]
  exact inv_pos.mpr (by linarith)

/-- TAP Onsager reaction shift
$b(\beta, m) = \beta^2 \left(1 - \frac{1}{|V|}\sum_{i \in V} m_i^2\right)$. -/
@[expose] noncomputable def tapOnsagerShift {V : Type*} [Fintype V] (β : ℝ) (m : V → ℝ) : ℝ :=
  β ^ 2 * (1 - (Fintype.card V : ℝ)⁻¹ * ∑ i : V, m i ^ 2)

/-- Definitional unfolding of `tapOnsagerShift`. -/
theorem tapOnsagerShift_def {V : Type*} [Fintype V] (β : ℝ) (m : V → ℝ) :
    tapOnsagerShift β m = β ^ 2 * (1 - (Fintype.card V : ℝ)⁻¹ * ∑ i : V, m i ^ 2) := rfl

/-- At zero magnetization `m = 0`, `tapOnsagerShift β 0 = β ^ 2`. -/
@[simp, grind =]
theorem tapOnsagerShift_zero {V : Type*} [Fintype V] (β : ℝ) :
    tapOnsagerShift β (0 : V → ℝ) = β ^ 2 := by simp [tapOnsagerShift_def]

/-- At inverse temperature `β = 0`, `tapOnsagerShift 0 m = 0`. -/
@[simp, grind =]
theorem tapOnsagerShift_zero_beta {V : Type*} [Fintype V] (m : V → ℝ) :
    tapOnsagerShift 0 m = 0 := by simp [tapOnsagerShift_def]

/-- Nonnegativity of `tapOnsagerShift β m` whenever `|m i| ≤ 1` for all `i : V`. -/
theorem tapOnsagerShift_nonneg_of_abs_le_one {V : Type*} [Fintype V] (β : ℝ) {m : V → ℝ}
    (hm : ∀ i, |m i| ≤ 1) : 0 ≤ tapOnsagerShift β m := by
  rw [tapOnsagerShift_def]
  refine mul_nonneg (sq_nonneg β) (sub_nonneg.mpr ?_)
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hsq : ∀ i : V, m i ^ 2 ≤ 1 := fun i ↦ by
      rw [← sq_abs (m i)]; nlinarith [abs_nonneg (m i), hm i]
    have hsum : ∑ i : V, m i ^ 2 ≤ (Fintype.card V : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ hsq i).trans_eq (by simp)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
    rwa [inv_mul_cancel₀ hpos.ne'] at hmul

/-- Trace representation of the Onsager reaction shift for nonempty `V` and interior
magnetization `∀ i, |m i| < 1`:
$b(\beta, m) = \frac{\beta^2}{|V|} \mathrm{tr}\!\left(D(m)^{-1}\right)$. -/
theorem tapOnsagerShift_eq_trace_inv_diag {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (β : ℝ) {m : V → ℝ} (hm : ∀ i, |m i| < 1) :
    tapOnsagerShift β m =
      (β ^ 2 / (Fintype.card V : ℝ)) * (tapEntropyHessDiag m)⁻¹.trace := by
  have hne : ∀ i : V, 1 - m i ^ 2 ≠ 0 := fun i ↦ by
    have hsq : m i ^ 2 < 1 := by rw [← sq_abs (m i)]; nlinarith [abs_nonneg (m i), hm i]
    linarith
  have hmul_one : tapEntropyHessDiag m * Matrix.diagonal (fun i ↦ 1 - m i ^ 2) = 1 := by
    rw [tapEntropyHessDiag_def, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i : V ↦ (1 - m i ^ 2)⁻¹ * (1 - m i ^ 2)) = fun _ ↦ 1 :=
      funext fun i ↦ inv_mul_cancel₀ (hne i)
    rw [hdiag, Matrix.diagonal_one]
  have hinv : (tapEntropyHessDiag m)⁻¹ = Matrix.diagonal (fun i ↦ 1 - m i ^ 2) :=
    Matrix.inv_eq_right_inv hmul_one
  rw [hinv, Matrix.trace_diagonal, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, tapOnsagerShift_def]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- Hessian of the finite-volume TAP free energy at magnetization `m : V → ℝ`:
$\nabla^2_m F_{\mathrm{TAP}}(\beta, A, m) = -\beta A + D(m) + b(\beta, m) I -
\frac{2\beta^2}{|V|} m m^\top$. -/
@[expose] noncomputable def tapHessian {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (A : Matrix V V ℝ) (m : V → ℝ) : Matrix V V ℝ :=
  -(β • A) + tapEntropyHessDiag m + tapOnsagerShift β m • (1 : Matrix V V ℝ) -
    ((2 * β ^ 2) / (Fintype.card V : ℝ)) • Matrix.vecMulVec m m

/-- Definitional unfolding of `tapHessian`. -/
theorem tapHessian_def {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (A : Matrix V V ℝ) (m : V → ℝ) :
    tapHessian β A m =
      -(β • A) + tapEntropyHessDiag m + tapOnsagerShift β m • (1 : Matrix V V ℝ) -
        ((2 * β ^ 2) / (Fintype.card V : ℝ)) • Matrix.vecMulVec m m := rfl

/-- Symmetry (`IsHermitian` over `ℝ`) of `tapHessian β A m` whenever `A.IsHermitian`. -/
theorem tapHessian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {A : Matrix V V ℝ} (hA : A.IsHermitian) (m : V → ℝ) :
    (tapHessian β A m).IsHermitian := by
  have hvec : (Matrix.vecMulVec m m).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by simp [Matrix.vecMulVec_apply, mul_comm]
  rw [tapHessian_def]
  exact (((hA.smul (IsSelfAdjoint.all β)).neg.add (tapEntropyHessDiag_isHermitian m)).add
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (tapOnsagerShift β m)))).sub
    (hvec.smul (IsSelfAdjoint.all ((2 * β ^ 2) / (Fintype.card V : ℝ))))

/-- Evaluation of the TAP Hessian at zero inverse temperature `β = 0`:
$\nabla^2_m F_{\mathrm{TAP}}(0, A, m) = D(m)$. -/
@[simp, grind =]
theorem tapHessian_zero_beta {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (m : V → ℝ) :
    tapHessian 0 A m = tapEntropyHessDiag m := by
  simp [tapHessian_def]

/-- Positive definiteness of the TAP Hessian at zero inverse temperature `β = 0` for every
strictly interior magnetization `∀ i, |m i| < 1`. -/
theorem tapHessian_zero_beta_posDef {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {m : V → ℝ} (hm : ∀ i, |m i| < 1) :
    (tapHessian 0 A m).PosDef := by
  rw [tapHessian_zero_beta]
  exact tapEntropyHessDiag_posDef hm

/-- Evaluation of the TAP Hessian at zero magnetization `m = 0`:
$\nabla^2_m F_{\mathrm{TAP}}(\beta, A, 0) = -\beta A + (1 + \beta^2) I$. -/
@[simp, grind =]
theorem tapHessian_zero_mag {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (A : Matrix V V ℝ) :
    tapHessian β A 0 = -(β • A) + (1 + β ^ 2) • (1 : Matrix V V ℝ) := by
  have hvec : Matrix.vecMulVec (0 : V → ℝ) (0 : V → ℝ) = 0 := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [tapHessian_def, tapEntropyHessDiag_zero, tapOnsagerShift_zero, hvec, smul_zero, sub_zero,
    add_assoc]
  congr 1; rw [add_smul, one_smul]

open scoped Matrix.Norms.L2Operator in
/-- Positive definiteness of the TAP Hessian at zero magnetization `m = 0` whenever `A` is
symmetric and $|\beta| \|A\|_{\mathrm{op}} < 1 + \beta^2$. -/
theorem tapHessian_zero_mag_posDef_of_mul_l2_opNorm_lt {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {A : Matrix V V ℝ} (hA : A.IsHermitian) (hβA : |β| * ‖A‖ < 1 + β ^ 2) :
    (tapHessian β A 0).PosDef := by
  have hH : (tapHessian β A 0).IsHermitian := tapHessian_isHermitian β hA 0
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv (congrArg WithLp.ofLp hx0)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hx_sq : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    simpa only [dotProduct, ← sq] using (EuclideanSpace.real_norm_sq_eq x).symm
  have hcs : |v ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * ‖x‖ ^ 2 := by
    let y : EuclideanSpace ℝ V := WithLp.toLp 2 (A *ᵥ v)
    have hinner : v ⬝ᵥ (A *ᵥ v) = @inner ℝ _ _ x y := by
      simp only [x, y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hy : ‖y‖ ≤ ‖A‖ * ‖x‖ := by
      let T := (Matrix.toEuclideanLin (𝕜 := ℝ) ≪≫ₗ LinearMap.toContinuousLinearMap) A
      have hmap : y = T x := rfl
      rw [hmap, Matrix.l2_opNorm_def]
      exact T.le_opNorm x
    calc |v ⬝ᵥ (A *ᵥ v)| = |@inner ℝ _ _ x y| := by rw [hinner]
      _ ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
  have hquad : star v ⬝ᵥ (tapHessian β A 0 *ᵥ v) =
      (1 + β ^ 2) * ‖x‖ ^ 2 - β * (v ⬝ᵥ (A *ᵥ v)) := by
    rw [tapHessian_zero_mag, star_trivial, add_mulVec, neg_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hx_sq]
    ring
  have hbound : β * (v ⬝ᵥ (A *ᵥ v)) ≤ |β| * (‖A‖ * ‖x‖ ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcs (abs_nonneg β)
  rw [hquad]
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- High-temperature positive definiteness of the TAP Hessian at zero magnetization `m = 0`: for
every symmetric coupling matrix `A` and `0 < β` with `‖A‖ < β + β⁻¹`, `tapHessian β A 0` is
positive definite. -/
theorem tapHessian_zero_mag_posDef_of_l2_opNorm_lt {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 < β) {A : Matrix V V ℝ} (hA : A.IsHermitian) (hnorm : ‖A‖ < β + β⁻¹) :
    (tapHessian β A 0).PosDef := by
  refine tapHessian_zero_mag_posDef_of_mul_l2_opNorm_lt β hA ?_
  rw [abs_of_pos hβ]
  have hmul : β * ‖A‖ < β * (β + β⁻¹) := mul_lt_mul_of_pos_left hnorm hβ
  have hcancel : β * (β + β⁻¹) = 1 + β ^ 2 := by
    rw [mul_add, mul_inv_cancel₀ hβ.ne', ← sq, add_comm]
  rwa [hcancel] at hmul

/-- Matrix inverse of the TAP Hessian: $H_{\mathrm{TAP}}(\beta, A, m)^{-1}$. -/
@[expose] noncomputable def tapInvHessian {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (A : Matrix V V ℝ) (m : V → ℝ) : Matrix V V ℝ := (tapHessian β A m)⁻¹

/-- Definitional unfolding of `tapInvHessian`. -/
theorem tapInvHessian_def {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (A : Matrix V V ℝ) (m : V → ℝ) :
    tapInvHessian β A m = (tapHessian β A m)⁻¹ := rfl

/-- Symmetry (`IsHermitian` over `ℝ`) of `tapInvHessian β A m` whenever `A.IsHermitian`. -/
theorem tapInvHessian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {A : Matrix V V ℝ} (hA : A.IsHermitian) (m : V → ℝ) :
    (tapInvHessian β A m).IsHermitian := by
  rw [tapInvHessian_def]; exact (tapHessian_isHermitian β hA m).inv

/-- Coordinatewise TAP stationarity residual:
$r_i(\beta, A, m, y) = -\beta (A m)_i - y_i + \frac{1}{2}\log\frac{1 + m_i}{1 - m_i} +
b(\beta, m) m_i$,
the partial derivative $\partial_{m_i} F_{\mathrm{TAP}}(\beta, A, m, y)$ on $(-1, 1)^V$. -/
@[expose] noncomputable def tapStationarityResidual {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (m y : V → ℝ) (i : V) : ℝ :=
  -(β * (A *ᵥ m) i) - y i + (1 / 2 : ℝ) * Real.log ((1 + m i) / (1 - m i)) +
    tapOnsagerShift β m * m i

/-- Definitional unfolding of `tapStationarityResidual` as a site vector. -/
theorem tapStationarityResidual_def {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (m y : V → ℝ) :
    tapStationarityResidual β A m y = fun i ↦
      -(β * (A *ᵥ m) i) - y i + (1 / 2 : ℝ) * Real.log ((1 + m i) / (1 - m i)) +
        tapOnsagerShift β m * m i := rfl

/-- Coordinate evaluation of `tapStationarityResidual`. -/
@[simp, grind =]
theorem tapStationarityResidual_apply {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (m y : V → ℝ) (i : V) :
    tapStationarityResidual β A m y i =
      -(β * (A *ᵥ m) i) - y i + (1 / 2 : ℝ) * Real.log ((1 + m i) / (1 - m i)) +
        tapOnsagerShift β m * m i := rfl

/-- At zero magnetization `m = 0`, the TAP stationarity residual equals the negated external
tilt `-y`. -/
@[simp, grind =]
theorem tapStationarityResidual_zero_mag {V : Type*} [Fintype V]
    (β : ℝ) (A : Matrix V V ℝ) (y : V → ℝ) :
    tapStationarityResidual β A 0 y = -y := by
  ext i; simp [tapStationarityResidual_apply]

/-- Consistency between `tiltedSKMagnetization` and `tapStationarityResidual` at zero inverse
temperature `β = 0`: the exact decoupled tilted magnetization `tiltedSKMagnetization 0 A y`
annihilates `tapStationarityResidual 0 A · y`. -/
theorem tapStationarityResidual_zero_beta_tiltedSKMagnetization {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (y : V → ℝ) :
    tapStationarityResidual 0 A (tiltedSKMagnetization 0 A y) y = 0 := by
  ext i
  rw [tapStationarityResidual_apply, tiltedSKMagnetization_zero_beta, Pi.zero_apply]
  simp only [zero_mul, neg_zero, zero_sub, tapOnsagerShift_zero_beta, add_zero]
  have hexp_pos : 0 < Real.exp (y i) + Real.exp (-(y i)) := by positivity
  have hratio : (1 + Real.tanh (y i)) / (1 - Real.tanh (y i)) = Real.exp (2 * y i) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (y i) * Real.exp (-(y i)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (2 * y i) = Real.exp (y i) * Real.exp (y i) := by
      rw [two_mul, Real.exp_add]
    rw [h2]
    have he_ne : Real.exp (-(y i)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp_pos.ne', he_ne]
    nlinarith [h1]
  rw [hratio, Real.log_exp]
  ring

/-- Coordinate derivative identity for the TAP free energy: for symmetric `A` and interior
coordinate `m i ∈ (-1, 1)`, the partial derivative of `tapFreeEnergy β A · y` with respect to
coordinate `i` equals `tapStationarityResidual β A m y i`. -/
theorem hasDerivAt_tapFreeEnergy_update {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {A : Matrix V V ℝ} (hA : A.IsHermitian) (m y : V → ℝ) {i : V}
    (hmi : m i ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t ↦ tapFreeEnergy β A (Function.update m i t) y)
      (tapStationarityResidual β A m y i) (m i) := by
  have hquad_eq : ∀ t : ℝ,
      Function.update m i t ⬝ᵥ (A *ᵥ Function.update m i t) =
        A i i * t ^ 2 +
          (2 * ∑ k ∈ Finset.univ.erase i, A i k * m k) * t +
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k) := by
    intro t
    have hsym : ∀ j : V, A j i = A i j := fun j ↦ by
      simpa [star_trivial] using (hA.apply j i).symm
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have houter :
        ∑ j ∈ Finset.univ.erase i, ∑ k : V,
            Function.update m i t j * (A j k * Function.update m i t k) =
          (∑ j ∈ Finset.univ.erase i, A i j * m j) * t +
            ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k) := by
      have hinner : ∀ j ∈ Finset.univ.erase i,
          ∑ k : V, Function.update m i t j * (A j k * Function.update m i t k) =
            (A i j * m j) * t + ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k) := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self, Function.update_of_ne hji]
        have hrest :
            ∑ k ∈ Finset.univ.erase i, m j * (A j k * Function.update m i t k) =
              ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, hsym j]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_mul]
    rw [houter, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hfirst :
        ∑ k ∈ Finset.univ.erase i, t * (A i k * Function.update m i t k) =
          (∑ k ∈ Finset.univ.erase i, A i k * m k) * t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; ring
    rw [hfirst, ← Finset.mul_sum]
    ring
  have hquad_deriv :
      HasDerivAt (fun t ↦ -(β / 2) * (Function.update m i t ⬝ᵥ (A *ᵥ Function.update m i t)))
        (-(β * (A *ᵥ m) i)) (m i) := by
    have hfn : (fun t ↦ -(β / 2) * (Function.update m i t ⬝ᵥ (A *ᵥ Function.update m i t))) =
        fun t ↦ -(β / 2) * (A i i * t ^ 2 +
          (2 * ∑ k ∈ Finset.univ.erase i, A i k * m k) * t +
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k)) :=
      funext fun t ↦ by rw [hquad_eq t]
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ ↦ A i i * t ^ 2) (A i i * (2 * m i)) (m i) := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 (m i)).const_mul (A i i))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * ∑ k ∈ Finset.univ.erase i, A i k * m k) * t)
        (2 * ∑ k ∈ Finset.univ.erase i, A i k * m k) (m i) := by
      simpa using (hasDerivAt_id (m i)).const_mul (2 * ∑ k ∈ Finset.univ.erase i, A i k * m k)
    have hd3 := (hd1.add hd2).add_const
      (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, m j * (A j k * m k))
    refine (hd3.const_mul (-(β / 2))).congr_deriv ?_
    have hAm : (A *ᵥ m) i = A i i * m i + ∑ k ∈ Finset.univ.erase i, A i k * m k := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [hAm]; ring
  have hlin_deriv :
      HasDerivAt (fun t ↦ y ⬝ᵥ Function.update m i t) (y i) (m i) := by
    have hfn : (fun t ↦ y ⬝ᵥ Function.update m i t) =
        fun t ↦ y i * t + ∑ j ∈ Finset.univ.erase i, y j * m j := by
      funext t
      simp only [dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfn]
    simpa using ((hasDerivAt_id (m i)).const_mul (y i)).add_const
      (∑ j ∈ Finset.univ.erase i, y j * m j)
  have hent_deriv :
      HasDerivAt (fun t ↦ ∑ j : V, spinBinaryEntropy (Function.update m i t j))
        (-(1 / 2 : ℝ) * Real.log ((1 + m i) / (1 - m i))) (m i) := by
    have hfn : (fun t ↦ ∑ j : V, spinBinaryEntropy (Function.update m i t j)) =
        fun t ↦ spinBinaryEntropy t + ∑ j ∈ Finset.univ.erase i, spinBinaryEntropy (m j) := by
      funext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfn]
    exact (hasDerivAt_spinBinaryEntropy hmi).add_const _
  have hons_deriv :
      HasDerivAt
        (fun t ↦ (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 *
          (1 - (Fintype.card V : ℝ)⁻¹ * ∑ j : V, Function.update m i t j ^ 2) ^ 2)
        (-(tapOnsagerShift β m * m i)) (m i) := by
    have hsum_eq : ∀ t : ℝ,
        ∑ j : V, Function.update m i t j ^ 2 = t ^ 2 + ∑ j ∈ Finset.univ.erase i, m j ^ 2 := by
      intro t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hfn :
        (fun t ↦ (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 *
          (1 - (Fintype.card V : ℝ)⁻¹ * ∑ j : V, Function.update m i t j ^ 2) ^ 2) =
        fun t ↦ (1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2 *
          (1 - (Fintype.card V : ℝ)⁻¹ * (t ^ 2 + ∑ j ∈ Finset.univ.erase i, m j ^ 2)) ^ 2 :=
      funext fun t ↦ by rw [hsum_eq t]
    rw [hfn]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ∑ j ∈ Finset.univ.erase i, m j ^ 2)
        (2 * m i) (m i) := by
      simpa using (hasDerivAt_pow 2 (m i)).add_const (∑ j ∈ Finset.univ.erase i, m j ^ 2)
    have hu : HasDerivAt
        (fun t : ℝ ↦ 1 - (Fintype.card V : ℝ)⁻¹ * (t ^ 2 + ∑ j ∈ Finset.univ.erase i, m j ^ 2))
        (-((Fintype.card V : ℝ)⁻¹ * (2 * m i))) (m i) :=
      (hsq.const_mul (Fintype.card V : ℝ)⁻¹).const_sub 1
    have hu2 := (hu.pow 2).const_mul ((1 / 4 : ℝ) * (Fintype.card V : ℝ) * β ^ 2)
    refine hu2.congr_deriv ?_
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by
      have : Nonempty V := ⟨i⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_m : m i ^ 2 + ∑ j ∈ Finset.univ.erase i, m j ^ 2 = ∑ j : V, m j ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [hsum_m, tapOnsagerShift_def]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hcard]
    ring
  have hall := ((hquad_deriv.sub hlin_deriv).sub hent_deriv).sub hons_deriv
  refine hall.congr_deriv ?_
  rw [tapStationarityResidual_apply]
  ring

end SpinEntropyAndTAP

section VectorMagnetizationAndOverlap

/-- Site-averaged magnetization $M(\sigma) = \frac{1}{|V|} \sum_{i \in V} \sigma_i$ of a real
spin configuration $\sigma : V \to \mathbb{R}$. -/
@[expose] noncomputable def vecMagnetization {V : Type*} [Fintype V] (σ : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, σ i

/-- Definitional unfolding of `vecMagnetization`. -/
theorem vecMagnetization_def {V : Type*} [Fintype V] (σ : V → ℝ) :
    vecMagnetization σ = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, σ i := rfl

/-- Normalized full-system overlap $R(\sigma, \tau) = \frac{1}{|V|} \sum_{i \in V} \sigma_i \tau_i$
of two real spin configurations $\sigma, \tau : V \to \mathbb{R}$, defined via `siteOverlap`. -/
@[expose] noncomputable def spinOverlap {V : Type*} [Fintype V] (σ τ : V → ℝ) : ℝ :=
  siteOverlap Finset.univ σ τ

/-- Definitional unfolding of `spinOverlap`. -/
theorem spinOverlap_def {V : Type*} [Fintype V] (σ τ : V → ℝ) :
    spinOverlap σ τ = siteOverlap Finset.univ σ τ := rfl

/-- `vecMagnetization σ` equals the overlap of `σ` with the all-ones configuration `fun _ ↦ 1`.
-/
theorem vecMagnetization_eq_spinOverlap_ones {V : Type*} [Fintype V] (σ : V → ℝ) :
    vecMagnetization σ = spinOverlap σ (fun _ ↦ 1) := by
  simp [vecMagnetization_def, spinOverlap_def, siteOverlap_def]

/-- If `|σ i| ≤ 1` for all `i : V`, then `|vecMagnetization σ| ≤ 1`. -/
theorem abs_vecMagnetization_le_one {V : Type*} [Fintype V] {σ : V → ℝ}
    (hσ : ∀ i, |σ i| ≤ 1) : |vecMagnetization σ| ≤ 1 := by
  rw [vecMagnetization_eq_spinOverlap_ones, spinOverlap_def]
  exact abs_le.mpr (siteOverlap_mem_Icc (fun i _ ↦ abs_le.mp (hσ i))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩))

/-- Symmetry of the normalized spin overlap `spinOverlap σ τ = spinOverlap τ σ`. -/
theorem spinOverlap_comm {V : Type*} [Fintype V] (σ τ : V → ℝ) :
    spinOverlap σ τ = spinOverlap τ σ := siteOverlap_comm Finset.univ σ τ

/-- If `|σ i| ≤ 1` and `|τ i| ≤ 1` for all `i : V`, then `|spinOverlap σ τ| ≤ 1`. -/
theorem abs_spinOverlap_le_one {V : Type*} [Fintype V] {σ τ : V → ℝ}
    (hσ : ∀ i, |σ i| ≤ 1) (hτ : ∀ i, |τ i| ≤ 1) : |spinOverlap σ τ| ≤ 1 :=
  abs_le.mpr (siteOverlap_mem_Icc (fun i _ ↦ abs_le.mp (hσ i)) (fun i _ ↦ abs_le.mp (hτ i)))

/-- Expresses `tapOnsagerShift β m` in terms of the self-overlap `spinOverlap m m`:
$b(\beta, m) = \beta^2 (1 - R(m, m))$. -/
theorem tapOnsagerShift_eq_one_sub_spinOverlap_self {V : Type*} [Fintype V]
    (β : ℝ) (m : V → ℝ) :
    tapOnsagerShift β m = β ^ 2 * (1 - spinOverlap m m) := by
  simp only [tapOnsagerShift_def, spinOverlap_def, siteOverlap_def, Finset.card_univ, ← sq]

end VectorMagnetizationAndOverlap

end PaperLib.ProbabilityTheory
