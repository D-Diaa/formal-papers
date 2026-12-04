/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Block Projections, Row-Orthonormal Stiefel Haar Measure, and Jiang's Block Density

In Lean with standard axioms, this module defines:

1. **Block projections and row-orthonormal Stiefel Haar measure**:
   `Matrix.upperLeftBlock`, `Matrix.leftColsBlock`, and `Matrix.stiefelRowHaarProb`, together with
   unit-mass row-orthonormality (`Matrix.stiefelRowHaarProb_orthonormalRows`), right `O(N)`
   invariance (`Matrix.map_mul_right_stiefelRowHaarProb`), and exact agreement of upper-left
   orthogonal block marginals with left-column Stiefel block marginals
   (`Matrix.map_leftColsBlock_stiefelRowHaarProb_eq_map_upperLeftBlock_orthogonalHaarProb`).
2. **Jiang's marginal block density**: `TauCeti.Probability.haarBlockPDFReal` and
   `TauCeti.Probability.haarBlockPDF`, together with the operator-norm / positive-definiteness
   equivalence `(1 - A * Aᵀ).PosDef ↔ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1`
   (`TauCeti.Probability.posDef_one_sub_mul_transpose_iff_norm_lt_one`), nonnegativity,
   piecewise evaluation formulas, and Borel measurability.

## Main declarations

- `Matrix.upperLeftBlock`, `Matrix.upperLeftBlock_def`, `Matrix.upperLeftBlock_apply`,
  `Matrix.continuous_upperLeftBlock`, `Matrix.measurable_upperLeftBlock`.
- `Matrix.leftColsBlock`, `Matrix.leftColsBlock_def`, `Matrix.leftColsBlock_apply`,
  `Matrix.continuous_leftColsBlock`, `Matrix.measurable_leftColsBlock`, `Matrix.leftColsBlock_mul`.
- `Matrix.stiefelRowHaarProb`, `Matrix.stiefelRowHaarProb_def`,
  `Matrix.stiefelRowHaarProb_orthonormalRows`, `Matrix.map_mul_right_stiefelRowHaarProb`,
  `Matrix.map_leftColsBlock_stiefelRowHaarProb_eq_map_upperLeftBlock_orthogonalHaarProb`.
- `TauCeti.Probability.posSemidef_mul_transpose_self`,
  `TauCeti.Probability.haarBlockPDFReal`, `TauCeti.Probability.haarBlockPDFReal_def`,
  `TauCeti.Probability.haarBlockPDF`, `TauCeti.Probability.haarBlockPDF_def`,
  `TauCeti.Probability.posDef_one_sub_mul_transpose_iff_norm_lt_one`,
  `TauCeti.Probability.haarBlockPDFReal_nonneg`, `TauCeti.Probability.haarBlockPDFReal_of_norm_lt`,
  `TauCeti.Probability.haarBlockPDFReal_of_not_norm_lt`,
  `TauCeti.Probability.toReal_haarBlockPDF`,
  `TauCeti.Probability.measurable_haarBlockPDFReal`, `TauCeti.Probability.measurable_haarBlockPDF`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal

namespace Matrix

/-! ### 1. Block Projections and Row-Orthonormal Stiefel Haar Measure -/

section BlockProjections

/-- Extraction of the upper-left `m × k` submatrix of an `N × N` real matrix (`m ≤ N`, `k ≤ N`). -/
def upperLeftBlock {N : ℕ} (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j => A (Fin.castLE hm i) (Fin.castLE hk j)

/-- Definitional unfolding of `Matrix.upperLeftBlock`. -/
theorem upperLeftBlock_def {N : ℕ} (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    upperLeftBlock m k hm hk A = Matrix.of fun i j => A (Fin.castLE hm i) (Fin.castLE hk j) := rfl

/-- Entrywise evaluation of `Matrix.upperLeftBlock`. -/
@[simp, grind =]
theorem upperLeftBlock_apply {N : ℕ} (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin m) (j : Fin k) :
    upperLeftBlock m k hm hk A i j = A (Fin.castLE hm i) (Fin.castLE hk j) := rfl

/-- Continuity of `Matrix.upperLeftBlock`. -/
@[fun_prop]
theorem continuous_upperLeftBlock {N : ℕ} (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N) :
    Continuous (upperLeftBlock m k hm hk) :=
  continuous_matrix fun i j => (continuous_apply (Fin.castLE hk j)).comp
    (continuous_apply (Fin.castLE hm i))

/-- Borel measurability of `Matrix.upperLeftBlock`. -/
@[fun_prop]
theorem measurable_upperLeftBlock {N : ℕ} (m k : ℕ) (hm : m ≤ N) (hk : k ≤ N) :
    Measurable (upperLeftBlock m k hm hk) := (continuous_upperLeftBlock m k hm hk).measurable

/-- Extraction of the leftmost `k` columns of an `m × N` real matrix (`k ≤ N`). -/
def leftColsBlock {m N : ℕ} (k : ℕ) (hk : k ≤ N)
    (V : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j => V i (Fin.castLE hk j)

/-- Definitional unfolding of `Matrix.leftColsBlock`. -/
theorem leftColsBlock_def {m N : ℕ} (k : ℕ) (hk : k ≤ N) (V : Matrix (Fin m) (Fin N) ℝ) :
    leftColsBlock k hk V = Matrix.of fun i j => V i (Fin.castLE hk j) := rfl

/-- Entrywise evaluation of `Matrix.leftColsBlock`. -/
@[simp, grind =]
theorem leftColsBlock_apply {m N : ℕ} (k : ℕ) (hk : k ≤ N)
    (V : Matrix (Fin m) (Fin N) ℝ) (i : Fin m) (j : Fin k) :
    leftColsBlock k hk V i j = V i (Fin.castLE hk j) := rfl

/-- Continuity of `Matrix.leftColsBlock`. -/
@[fun_prop]
theorem continuous_leftColsBlock {m N : ℕ} (k : ℕ) (hk : k ≤ N) :
    Continuous (leftColsBlock (m := m) k hk) :=
  continuous_matrix fun i j => (continuous_apply (Fin.castLE hk j)).comp (continuous_apply i)

/-- Borel measurability of `Matrix.leftColsBlock`. -/
@[fun_prop]
theorem measurable_leftColsBlock {m N : ℕ} (k : ℕ) (hk : k ≤ N) :
    Measurable (leftColsBlock (m := m) k hk) := (continuous_leftColsBlock k hk).measurable

/-- Left matrix multiplication commutes with `Matrix.leftColsBlock`. -/
theorem leftColsBlock_mul {p m N : ℕ} (k : ℕ) (hk : k ≤ N)
    (M : Matrix (Fin p) (Fin m) ℝ) (V : Matrix (Fin m) (Fin N) ℝ) :
    leftColsBlock k hk (M * V) = M * leftColsBlock k hk V := by
  ext i j; simp [Matrix.mul_apply]

/-- Row-orthonormal Stiefel Haar probability measure on `Matrix (Fin m) (Fin N) ℝ` (`m ≤ N`),
defined as the leading-`m`-rows pushforward of `MeasureTheory.orthogonalHaarProbMeasure N`. -/
noncomputable def stiefelRowHaarProb (m N : ℕ) (hm : m ≤ N) :
    Measure (Matrix (Fin m) (Fin N) ℝ) :=
  (MeasureTheory.orthogonalHaarProbMeasure N).map
    fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
      (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id

/-- Definitional unfolding of `Matrix.stiefelRowHaarProb`. -/
theorem stiefelRowHaarProb_def (m N : ℕ) (hm : m ≤ N) :
    stiefelRowHaarProb m N hm = (MeasureTheory.orthogonalHaarProbMeasure N).map
      fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id := rfl

private lemma continuous_rowStiefelProj {m N : ℕ} (hm : m ≤ N) :
    Continuous (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
      (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id) :=
  continuous_matrix fun i j =>
    (continuous_apply j).comp ((continuous_apply (Fin.castLE hm i)).comp
      (continuous_subtype_val :
        Continuous (fun g : Matrix.orthogonalGroup (Fin N) ℝ => (g : Matrix (Fin N) (Fin N) ℝ))))

/-- `Matrix.stiefelRowHaarProb m N hm` is a Borel probability measure. -/
instance instIsProbabilityMeasureStiefelRowHaarProb (m N : ℕ) (hm : m ≤ N) :
    IsProbabilityMeasure (stiefelRowHaarProb m N hm) where
  measure_univ := by
    rw [stiefelRowHaarProb_def,
      Measure.map_apply (continuous_rowStiefelProj hm).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- `Matrix.stiefelRowHaarProb m N hm` assigns mass `1` to the row-orthonormal Stiefel manifold
`{V | V * Vᵀ = 1}`. -/
theorem stiefelRowHaarProb_orthonormalRows (m N : ℕ) (hm : m ≤ N) :
    stiefelRowHaarProb m N hm {V : Matrix (Fin m) (Fin N) ℝ | V * Vᵀ = 1} = 1 := by
  have hmeas : MeasurableSet {V : Matrix (Fin m) (Fin N) ℝ | V * Vᵀ = 1} :=
    (isClosed_eq (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id))
      continuous_const).measurableSet
  have hpre : (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
      (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id) ⁻¹'
      {V : Matrix (Fin m) (Fin N) ℝ | V * Vᵀ = 1} = Set.univ := by
    ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hg : (g : Matrix (Fin N) (Fin N) ℝ) * (g : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.mem_unitaryGroup_iff.mp g.2)
    ext i₁ i₂
    have h12 := congrFun (congrFun hg (Fin.castLE hm i₁)) (Fin.castLE hm i₂)
    simpa [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      (Fin.castLE_injective hm).eq_iff] using h12
  rw [stiefelRowHaarProb_def,
    Measure.map_apply (continuous_rowStiefelProj hm).measurable hmeas, hpre, measure_univ]

/-- Right `O(N)`-invariance of `Matrix.stiefelRowHaarProb m N hm`. -/
theorem map_mul_right_stiefelRowHaarProb {m N : ℕ} (hm : m ≤ N)
    (Q : Matrix.orthogonalGroup (Fin N) ℝ) :
    (stiefelRowHaarProb m N hm).map (fun V => V * (Q : Matrix (Fin N) (Fin N) ℝ)) =
      stiefelRowHaarProb m N hm := by
  have hcomm : (fun V : Matrix (Fin m) (Fin N) ℝ => V * (Q : Matrix (Fin N) (Fin N) ℝ)) ∘
      (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id) =
      (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id) ∘
        (fun g => g * Q) := by
    funext g; ext i j
    simp [Function.comp_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [stiefelRowHaarProb_def,
    Measure.map_map (by fun_prop) (continuous_rowStiefelProj hm).measurable, hcomm,
    ← Measure.map_map (continuous_rowStiefelProj hm).measurable (by fun_prop),
    map_mul_right_eq_self (MeasureTheory.orthogonalHaarProbMeasure N) Q]

/-- The marginal law of the left `m × k` block under `Matrix.stiefelRowHaarProb m N hm` agrees with
the marginal law of the upper-left `m × k` block under
`MeasureTheory.orthogonalHaarProbMeasure N`. -/
theorem map_leftColsBlock_stiefelRowHaarProb_eq_map_upperLeftBlock_orthogonalHaarProb
    {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ N) :
    (stiefelRowHaarProb m N hm).map (leftColsBlock k hk) =
      (MeasureTheory.orthogonalHaarProbMeasure N).map (fun g => upperLeftBlock m k hm hk g.1) := by
  have hcomp : leftColsBlock k hk ∘
      (fun g : Matrix.orthogonalGroup (Fin N) ℝ =>
        (g : Matrix (Fin N) (Fin N) ℝ).submatrix (Fin.castLE hm) id) =
      fun g : Matrix.orthogonalGroup (Fin N) ℝ => upperLeftBlock m k hm hk g.1 := by
    funext g; ext i j; simp [Function.comp_apply]
  rw [stiefelRowHaarProb_def, Measure.map_map (measurable_leftColsBlock k hk)
    (continuous_rowStiefelProj hm).measurable, hcomp]

end BlockProjections

end Matrix

namespace TauCeti.Probability

/-! ### 2. Jiang's Marginal Block Density -/

section HaarBlockPDF

/-- Positive semidefiniteness of the Gram matrix `A * Aᵀ` for any real `m × k` matrix `A`. -/
theorem posSemidef_mul_transpose_self {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (A * Aᵀ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h

/-- Real-valued marginal density of an `m × k` block of an `N × N` Haar orthogonal (or
row-orthonormal `m × N` Stiefel) matrix (`m + k ≤ N`), supported on
`{A | ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1}`. -/
def haarBlockPDFReal (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  if m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1 then
    TauCeti.multivariateGamma m ((N : ℝ) / 2) /
      (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
        TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
      (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2)
  else 0

/-- Definitional unfolding of `TauCeti.Probability.haarBlockPDFReal`. -/
theorem haarBlockPDFReal_def (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) :
    haarBlockPDFReal N m k A =
      if m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1 then
        TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2)
      else 0 := rfl

/-- Extended nonnegative marginal density `ENNReal.ofReal ∘ haarBlockPDFReal N m k`. -/
def haarBlockPDF (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (haarBlockPDFReal N m k A)

/-- Definitional unfolding of `TauCeti.Probability.haarBlockPDF`. -/
theorem haarBlockPDF_def (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) :
    haarBlockPDF N m k A = ENNReal.ofReal (haarBlockPDFReal N m k A) := rfl

/-- For any real matrix `A : Matrix (Fin m) (Fin k) ℝ`, `1 - A * Aᵀ` is positive definite if and
only if the Euclidean operator norm of `A * Aᵀ` is strictly less than `1`. -/
theorem posDef_one_sub_mul_transpose_iff_norm_lt_one {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) :
    (1 - A * Aᵀ).PosDef ↔ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hAA : (A * Aᵀ).PosSemidef := posSemidef_mul_transpose_self A
  have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ = ‖hAA.isHermitian.eigenvalues‖ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, hAA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  have hpencil : (1 - A * Aᵀ).PosDef ↔ ∀ j : Fin m, hAA.isHermitian.eigenvalues j < 1 := by
    simpa only [one_smul, one_mul] using hAA.isHermitian.posDef_one_sub_smul_iff 1
  rw [hpencil, hnorm_eq, Pi.norm_def, ← NNReal.coe_one, NNReal.coe_lt_coe,
    Finset.sup_lt_iff zero_lt_one]
  refine forall_congr' fun j => ?_
  simp only [Finset.mem_univ, true_implies, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (hAA.eigenvalues_nonneg j)]

/-- Unconditional nonnegativity of `TauCeti.Probability.haarBlockPDFReal`. -/
theorem haarBlockPDFReal_nonneg (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) :
    0 ≤ haarBlockPDFReal N m k A := by
  classical
  rw [haarBlockPDFReal_def]
  split_ifs with h
  · have hm_r : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_trans (Nat.le_add_right m k) h.1)
    have hmk_r : (m : ℝ) + (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.1
    have hposDef := (posDef_one_sub_mul_transpose_iff_norm_lt_one A).mpr h.2
    exact mul_nonneg (div_nonneg (TauCeti.multivariateGamma_pos (by linarith)).le
      (mul_nonneg (Real.rpow_nonneg pi_pos.le _) (TauCeti.multivariateGamma_pos (by linarith)).le))
      (Real.rpow_nonneg hposDef.det_pos.le _)
  · exact le_rfl

/-- Evaluation of `TauCeti.Probability.haarBlockPDFReal` on the interior of its support. -/
theorem haarBlockPDFReal_of_norm_lt {N m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    (hmk : m + k ≤ N) (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1) :
    haarBlockPDFReal N m k A =
      TauCeti.multivariateGamma m ((N : ℝ) / 2) /
        (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
          TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
        (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2) := by
  classical
  rw [haarBlockPDFReal_def, ite_eq_left ⟨hmk, hnorm⟩]

/-- Vanishing of `TauCeti.Probability.haarBlockPDFReal` outside its support. -/
theorem haarBlockPDFReal_of_not_norm_lt {N m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    (h : ¬ (m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1)) :
    haarBlockPDFReal N m k A = 0 := by
  classical
  rw [haarBlockPDFReal_def, ite_eq_right h]

/-- `toReal` of `TauCeti.Probability.haarBlockPDF` equals `TauCeti.Probability.haarBlockPDFReal`. -/
@[simp]
theorem toReal_haarBlockPDF (N m k : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) :
    (haarBlockPDF N m k A).toReal = haarBlockPDFReal N m k A :=
  ENNReal.toReal_ofReal (haarBlockPDFReal_nonneg N m k A)

private lemma continuous_norm_mul_transpose_clm (m k : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin k) ℝ =>
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖) :=
  continuous_norm.comp ((Matrix.continuous_toEuclideanCLM (ι := Fin m) (𝕜 := ℝ)).comp
    (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id)))

/-- Borel measurability of `TauCeti.Probability.haarBlockPDFReal`. -/
@[fun_prop]
theorem measurable_haarBlockPDFReal (N m k : ℕ) : Measurable (haarBlockPDFReal N m k) := by
  have hcond : MeasurableSet {A : Matrix (Fin m) (Fin k) ℝ |
      m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1} := by
    by_cases hmk : m + k ≤ N
    · simp only [hmk, true_and]
      exact (isOpen_lt (continuous_norm_mul_transpose_clm m k) continuous_const).measurableSet
    · simp only [hmk, false_and, Set.ofPred_false, MeasurableSet.empty]
  have hdet : Continuous (fun A : Matrix (Fin m) (Fin k) ℝ => (1 - A * Aᵀ).det) :=
    Continuous.matrix_det (continuous_const.sub
      (continuous_id.matrix_mul (Continuous.matrix_transpose continuous_id)))
  have heq : haarBlockPDFReal N m k = fun A : Matrix (Fin m) (Fin k) ℝ =>
      if m + k ≤ N ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ < 1 then
        TauCeti.multivariateGamma m ((N : ℝ) / 2) /
          (Real.pi ^ (((m : ℝ) * (k : ℝ)) / 2) *
            TauCeti.multivariateGamma m (((N : ℝ) - (k : ℝ)) / 2)) *
          (1 - A * Aᵀ).det ^ (((N : ℝ) - (k : ℝ) - (m : ℝ) - 1) / 2)
      else 0 := funext (haarBlockPDFReal_def N m k)
  rw [heq]
  exact Measurable.ite hcond ((hdet.measurable.pow_const _).const_mul _) measurable_const

/-- Borel measurability of `TauCeti.Probability.haarBlockPDF`. -/
@[fun_prop]
theorem measurable_haarBlockPDF (N m k : ℕ) : Measurable (haarBlockPDF N m k) :=
  (measurable_haarBlockPDFReal N m k).ennreal_ofReal

end HaarBlockPDF

end TauCeti.Probability
