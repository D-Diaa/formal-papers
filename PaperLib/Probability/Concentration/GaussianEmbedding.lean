/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian Oblivious Subspace Embeddings, Spectral Bounds, and Symmetric Rank Preservation

This module develops oblivious subspace embedding measures (`Matrix.IsSubspaceEmbeddingMeasure`) and
non-asymptotic concentration and rank-preservation theorems for scaled real Gaussian sketching
matrices `TauCeti.Probability.scaledGaussianMatrix l d σ`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Oblivious subspace embedding measures (`Matrix.IsSubspaceEmbeddingMeasure`)**: closedness
   and measurability of `{S | S.IsSubspaceEmbedding Y ε}`, parameter monotonicity, and
   column-range specialization via `Matrix.rank_eq_finrank_range_toEuclideanLin`.
2. **Bridge to `jlGaussianMatrixMeasure`**: measure-preserving identification with
   `TauCeti.Probability.stdGaussianMatrix l d` and the chi-squared law of
   `(l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2` for unit vectors `u`.
3. **Woodruff sphere-net Gaussian OSE (`C_l = 72`)**: Gaussian oblivious subspace embedding bound
   with failure probability `exp (-l * ε ^ 2 / 72 + m)` and fixed-rank range corollary.
4. **Scaled Gaussian spectral and single-vector tails**: Gordon–Chevet spectral norm tail
   `P(‖S‖₂ > 4 + √(d / l)) ≤ 1 / 16` and uniform lower tail
   `P(‖S v‖² ≤ ‖v‖² / 3840) ≤ 1 / 16` for all `l ≥ 1`.
5. **Almost-sure symmetric congruence rank preservation**: `(S * H * Sᵀ).rank = min l H.rank` a.s.
   for `σ ≠ 0` and symmetric `H`, via spectral diagonalization and polynomial zero-locus nullity.
6. **Non-vacuity and sharpness checks**: concrete `1 ≤ m < l < d` Gaussian OSE check and
   skew-symmetric `Fin 2` failure of congruence rank preservation.

## Main definitions

* `Matrix.IsSubspaceEmbeddingMeasure`: `(m, ε, δ)`-oblivious subspace embedding predicate for a
  measure on real `l × d` sketching matrices.

## Main results

* `Matrix.isSubspaceEmbeddingMeasure_def`, `Matrix.isSubspaceEmbeddingMeasure_iff`,
  `Matrix.IsSubspaceEmbeddingMeasure.mono`, `Matrix.IsSubspaceEmbeddingMeasure.mono_eps`,
  `Matrix.IsSubspaceEmbeddingMeasure.mono_delta`, `Matrix.isClosed_isSubspaceEmbedding`,
  `Matrix.measurableSet_isSubspaceEmbedding`,
  `Matrix.IsSubspaceEmbeddingMeasure.measureReal_range_le`.
* `ProbabilityTheory.map_of_jlGaussianMatrixMeasure`,
  `ProbabilityTheory.measurePreserving_toRows_stdGaussianMatrix`,
  `ProbabilityTheory.hasLaw_norm_sq_scaledGaussianMatrix`.
* `ProbabilityTheory.isObliviousSubspaceEmbedding_scaledGaussianMatrix`,
  `ProbabilityTheory.measureReal_isSubspaceEmbedding_range_scaledGaussianMatrix`.
* `ProbabilityTheory.measureReal_opNorm_scaledGaussianMatrix_gt_le`,
  `ProbabilityTheory.measureReal_norm_sq_scaledGaussianMatrix_le_div_le`,
  `ProbabilityTheory.ae_rank_mul_mul_transpose_scaledGaussianMatrix`.
* `ProbabilityTheory.exists_nontrivial_gaussian_ose_witness`,
  `ProbabilityTheory.exists_not_ae_rank_mul_mul_transpose_of_skew`.

## References

* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Found. Trends Theor. Comput.
  Sci. 10 (2014), no. 1–2, 1–157, doi:10.1561/0400000060.
* Y. Gordon, *Some inequalities for Gaussian processes and applications*, Israel J. Math. 50
  (1985), no. 4, 265–289, doi:10.1007/bf02759761.
* S. Dasgupta and A. Gupta, *An elementary proof of a theorem of Johnson and Lindenstrauss*, Random
  Structures Algorithms 22 (2002), no. 1, 60–65, doi:10.1002/rsa.10073.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.
* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019,
  doi:10.1017/9781108627771.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal InnerProductSpace

/-! ### 1. Oblivious subspace embeddings and measurability -/

namespace Matrix

section ObliviousSubspaceEmbedding

/-- A measure `μ` on real `l × d` sketching matrices is an `(m, ε, δ)`-*oblivious subspace
embedding* if every subspace `Y ≤ EuclideanSpace ℝ (Fin d)` of dimension at most `m` is
`ε`-embedded by `S ~ μ` with probability at least `1 - δ`. -/
@[expose]
def IsSubspaceEmbeddingMeasure {l d : ℕ} (μ : Measure (Matrix (Fin l) (Fin d) ℝ))
    (m : ℕ) (ε δ : ℝ) : Prop :=
  ∀ Y : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Y ≤ m →
    1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε}

/-- Definitional unfolding of `Matrix.IsSubspaceEmbeddingMeasure`. -/
theorem isSubspaceEmbeddingMeasure_def {l d : ℕ} (μ : Measure (Matrix (Fin l) (Fin d) ℝ))
    (m : ℕ) (ε δ : ℝ) :
    IsSubspaceEmbeddingMeasure μ m ε δ ↔
      ∀ Y : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Y ≤ m →
        1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsSubspaceEmbeddingMeasure`. -/
@[simp, grind =]
theorem isSubspaceEmbeddingMeasure_iff {l d : ℕ} {μ : Measure (Matrix (Fin l) (Fin d) ℝ)}
    {m : ℕ} {ε δ : ℝ} :
    IsSubspaceEmbeddingMeasure μ m ε δ ↔
      ∀ Y : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Y ≤ m →
        1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} :=
  Iff.rfl

/-- Monotonicity of an oblivious subspace embedding in the target subspace dimension `m' ≤ m`. -/
theorem IsSubspaceEmbeddingMeasure.mono {l d : ℕ} {μ : Measure (Matrix (Fin l) (Fin d) ℝ)}
    {m m' : ℕ} {ε δ : ℝ} (hμ : IsSubspaceEmbeddingMeasure μ m ε δ) (hm : m' ≤ m) :
    IsSubspaceEmbeddingMeasure μ m' ε δ :=
  fun Y hY ↦ hμ Y (hY.trans hm)

/-- Monotonicity of an oblivious subspace embedding in the distortion parameter `ε ≤ ε' < 1`. -/
theorem IsSubspaceEmbeddingMeasure.mono_eps {l d : ℕ} {μ : Measure (Matrix (Fin l) (Fin d) ℝ)}
    [IsFiniteMeasure μ] {m : ℕ} {ε ε' δ : ℝ}
    (hμ : IsSubspaceEmbeddingMeasure μ m ε δ) (hε : ε ≤ ε') (hε' : ε' < 1) :
    IsSubspaceEmbeddingMeasure μ m ε' δ :=
  fun Y hY ↦ (hμ Y hY).trans (measureReal_mono fun _ hS ↦ hS.mono_eps hε hε')

/-- Monotonicity of an oblivious subspace embedding in the failure probability `δ ≤ δ'`. -/
theorem IsSubspaceEmbeddingMeasure.mono_delta {l d : ℕ} {μ : Measure (Matrix (Fin l) (Fin d) ℝ)}
    {m : ℕ} {ε δ δ' : ℝ} (hμ : IsSubspaceEmbeddingMeasure μ m ε δ) (hδ : δ ≤ δ') :
    IsSubspaceEmbeddingMeasure μ m ε δ' :=
  fun Y hY ↦ (sub_le_sub_left hδ 1).trans (hμ Y hY)

/-- The subspace-embedding event `{S | S.IsSubspaceEmbedding Y ε}` is closed in the product
topology on `Matrix (Fin l) (Fin d) ℝ`. -/
theorem isClosed_isSubspaceEmbedding {l d : ℕ} (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) :
    IsClosed {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} := by
  by_cases hε : 0 ≤ ε ∧ ε < 1
  · have hset : {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} =
        ⋂ y : Y, {S : Matrix (Fin l) (Fin d) ℝ |
          (1 - ε) * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ ‖S.toEuclideanLin y‖ ^ 2 ∧
            ‖S.toEuclideanLin y‖ ^ 2 ≤ (1 + ε) * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2} := by
      ext S
      simp only [Matrix.isSubspaceEmbedding_iff, Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h y ↦ h.2.2 y y.2, fun h ↦ ⟨hε.1, hε.2, fun y hy ↦ h ⟨y, hy⟩⟩⟩
    rw [hset]
    refine isClosed_iInter fun y ↦ ?_
    have hnorm_eq : (fun S : Matrix (Fin l) (Fin d) ℝ ↦ ‖S.toEuclideanLin y‖ ^ 2) =
        fun S ↦ ∑ i : Fin l, (∑ j : Fin d, S i j * (y : EuclideanSpace ℝ (Fin d)) j) ^ 2 := by
      funext S; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    have hcont : Continuous fun S : Matrix (Fin l) (Fin d) ℝ ↦ ‖S.toEuclideanLin y‖ ^ 2 := by
      rw [hnorm_eq]; fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  · have hempty : {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} = ∅ := by
      ext S
      simp only [Matrix.isSubspaceEmbedding_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      exact fun h ↦ hε ⟨h.1, h.2.1⟩
    rw [hempty]; exact isClosed_empty

/-- The subspace-embedding event `{S | S.IsSubspaceEmbedding Y ε}` is measurable. -/
theorem measurableSet_isSubspaceEmbedding {l d : ℕ} (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) :
    MeasurableSet {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} :=
  (isClosed_isSubspaceEmbedding Y ε).measurableSet

/-- Specialization of an oblivious subspace embedding to the column space
`LinearMap.range B.toEuclideanLin` of any matrix `B` with `B.rank ≤ m`. -/
theorem IsSubspaceEmbeddingMeasure.measureReal_range_le {l d k m : ℕ}
    {μ : Measure (Matrix (Fin l) (Fin d) ℝ)} {ε δ : ℝ}
    (hμ : IsSubspaceEmbeddingMeasure μ m ε δ)
    {B : Matrix (Fin d) (Fin k) ℝ} (hB : B.rank ≤ m) :
    1 - δ ≤ μ.real {S : Matrix (Fin l) (Fin d) ℝ |
      S.IsSubspaceEmbedding (LinearMap.range B.toEuclideanLin) ε} :=
  hμ (LinearMap.range B.toEuclideanLin) (B.rank_eq_finrank_range_toEuclideanLin ▸ hB)

end ObliviousSubspaceEmbedding

end Matrix

/-! ### 2. Bridge to `jlGaussianMatrixMeasure` and chi-squared law -/

namespace ProbabilityTheory

section GaussianBridge

/-- Pushing `jlGaussianMatrixMeasure l d` forward under `Matrix.of` yields
`TauCeti.Probability.stdGaussianMatrix l d`. -/
theorem map_of_jlGaussianMatrixMeasure (l d : ℕ) :
    (jlGaussianMatrixMeasure l d).map (fun x : Fin l → Fin d → ℝ ↦ Matrix.of x) =
      TauCeti.Probability.stdGaussianMatrix l d := by
  have hunc_meas : Measurable
      (fun x : Fin l → Fin d → ℝ ↦ fun p : Fin l × Fin d ↦ x p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hunc : (jlGaussianMatrixMeasure l d).map
      (fun x : Fin l → Fin d → ℝ ↦ fun p : Fin l × Fin d ↦ x p.1 p.2) =
      Measure.pi fun _ : Fin l × Fin d ↦ gaussianReal (0 : ℝ) 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
    have hpre : (fun x : Fin l → Fin d → ℝ ↦ fun p : Fin l × Fin d ↦ x p.1 p.2) ⁻¹'
        Set.univ.pi s = Set.univ.pi fun i : Fin l ↦ Set.univ.pi fun j : Fin d ↦ s (i, j) := by
      ext x; simp [Set.mem_pi]
    rw [hpre, jlGaussianMatrixMeasure_def, Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  have hmp := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix l d
  have hcomp : (fun x : Fin l → Fin d → ℝ ↦ Matrix.of x) =
      (fun y : Fin l × Fin d → ℝ ↦ Matrix.of fun i j ↦ y (i, j)) ∘
        (fun x : Fin l → Fin d → ℝ ↦ fun p : Fin l × Fin d ↦ x p.1 p.2) := by
    funext x; ext i j; rfl
  rw [hcomp, ← Measure.map_map hmp.measurable hunc_meas, hunc, hmp.map_eq]

/-- Reading a matrix `G : Matrix (Fin l) (Fin d) ℝ` row-by-row preserves measure from
`TauCeti.Probability.stdGaussianMatrix l d` to `jlGaussianMatrixMeasure l d`. -/
theorem measurePreserving_toRows_stdGaussianMatrix (l d : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin l) (Fin d) ℝ ↦ fun i j ↦ G i j)
      (TauCeti.Probability.stdGaussianMatrix l d) (jlGaussianMatrixMeasure l d) := by
  have hmeas : Measurable (fun G : Matrix (Fin l) (Fin d) ℝ ↦ fun i j ↦ G i j) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  refine ⟨hmeas, ?_⟩
  rw [← map_of_jlGaussianMatrixMeasure l d, Measure.map_map hmeas]
  · simp [Function.comp_def]
  · exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma norm_sq_smul_toEuclideanLin {l d : ℕ} (c : ℝ) (G : Matrix (Fin l) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖(c • G).toEuclideanLin u‖ ^ 2 = c ^ 2 * ∑ i : Fin l, (∑ j : Fin d, G i j * u j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin l, ‖((c • G).toEuclideanLin u) i‖ ^ 2 =
      c ^ 2 * (∑ j : Fin d, G i j * u j) ^ 2 := fun i ↦ by
    have hcoord : ((c • G).toEuclideanLin u) i = c * ∑ j : Fin d, G i j * u j := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma measurable_norm_sq_toEuclideanLin {l d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun S : Matrix (Fin l) (Fin d) ℝ ↦ ‖S.toEuclideanLin u‖ ^ 2) := by
  have heq : (fun S : Matrix (Fin l) (Fin d) ℝ ↦ ‖S.toEuclideanLin u‖ ^ 2) =
      fun S ↦ ∑ i : Fin l, (∑ j : Fin d, S i j * u j) ^ 2 := by
    funext S
    simpa [one_pow] using norm_sq_smul_toEuclideanLin 1 S u
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun _ _ ↦ ?_
  exact (Finset.measurable_sum Finset.univ fun _ _ ↦
    Matrix.measurable_apply.mul measurable_const).pow_const 2

private lemma eighteen_le_exp_three : (18 : ℝ) ≤ Real.exp 3 := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 3
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

/-- For `1 ≤ l` and any unit vector `u : EuclideanSpace ℝ (Fin d)`, the rescaled squared norm
`S ↦ (l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2` has law `TauCeti.Probability.chiSquaredMeasure l` under
`TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)`. -/
theorem hasLaw_norm_sq_scaledGaussianMatrix {l d : ℕ} (hl : 1 ≤ l)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    HasLaw (fun S : Matrix (Fin l) (Fin d) ℝ ↦ (l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure l)
      (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hmeas_S : Measurable
      (fun S : Matrix (Fin l) (Fin d) ℝ ↦ (l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2) :=
    measurable_const.mul (measurable_norm_sq_toEuclideanLin u)
  refine ⟨hmeas_S.aemeasurable, ?_⟩
  rw [TauCeti.Probability.scaledGaussianMatrix_def,
    Measure.map_map hmeas_S (continuous_const_smul _).measurable]
  have hcomp : ((fun S : Matrix (Fin l) (Fin d) ℝ ↦ (l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2) ∘
      fun G : Matrix (Fin l) (Fin d) ℝ ↦ (1 / Real.sqrt l) • G) =
      (fun X : Fin l → Fin d → ℝ ↦ ∑ i : Fin l, (∑ j : Fin d, X i j * u j) ^ 2) ∘
        (fun G : Matrix (Fin l) (Fin d) ℝ ↦ fun i j ↦ G i j) := by
    funext G
    simp only [Function.comp_apply]
    rw [norm_sq_smul_toEuclideanLin, one_div, inv_pow,
      Real.sq_sqrt hl_pos.le, ← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul]
  have hsum_meas : Measurable
      (fun X : Fin l → Fin d → ℝ ↦ ∑ i : Fin l, (∑ j : Fin d, X i j * u j) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).mul measurable_const).pow_const 2
  have hmp := measurePreserving_toRows_stdGaussianMatrix l d
  rw [hcomp, ← Measure.map_map hsum_meas hmp.measurable, hmp.map_eq]
  exact (hasLaw_sum_sq_gaussianMatrixMeasure hu).map_eq

end GaussianBridge

/-! ### 3. Woodruff sphere-net Gaussian OSE (`C_l = 72`) -/

section WoodruffGaussianOSE

private def sketchErrorOp {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Y →L[ℝ] Y :=
  let _ : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let A : Y →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    S.toEuclideanLin.toContinuousLinearMap ∘L Y.subtypeL
  A.adjoint ∘L A - ContinuousLinearMap.id ℝ Y

private lemma inner_sketchErrorOp {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x y : Y) :
    ⟪x, sketchErrorOp S Y y⟫_ℝ =
      ⟪S.toEuclideanLin x, S.toEuclideanLin y⟫_ℝ -
        ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  let _ : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  let A : Y →L[ℝ] EuclideanSpace ℝ (Fin l) :=
    S.toEuclideanLin.toContinuousLinearMap ∘L Y.subtypeL
  change ⟪x, (A.adjoint ∘L A - ContinuousLinearMap.id ℝ Y) y⟫_ℝ = _
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma sketchErrorOp_symm {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x y : Y) :
    ⟪sketchErrorOp S Y x, y⟫_ℝ = ⟪x, sketchErrorOp S Y y⟫_ℝ := by
  rw [real_inner_comm, inner_sketchErrorOp, inner_sketchErrorOp, real_inner_comm,
    real_inner_comm (S.toEuclideanLin y), real_inner_comm (y : EuclideanSpace ℝ (Fin d))]

private lemma inner_sketchErrorOp_self {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (y : Y) :
    ⟪y, sketchErrorOp S Y y⟫_ℝ =
      ‖S.toEuclideanLin y‖ ^ 2 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [inner_sketchErrorOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma abs_inner_sketchErrorOp_unit_le {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    {Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {N : Finset Y} (hN_sub : (N : Set Y) ⊆ Metric.sphere (0 : Y) 1)
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : Y) 1) N)
    (hnet : ∀ u ∈ N, |‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1| ≤ ε / 2)
    {y : Y} (hy : ‖y‖ = 1) :
    |⟪y, sketchErrorOp S Y y⟫_ℝ| ≤ ε / 2 + (1 / 2) * ‖sketchErrorOp S Y‖ := by
  let T := sketchErrorOp S Y
  obtain ⟨u, huN, hyu⟩ := hcov (mem_sphere_zero_iff_norm.mpr hy)
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub huN)
  have hid : ⟪y, T y⟫_ℝ - ⟪u, T u⟫_ℝ = ⟪y - u, T (y + u)⟫_ℝ := by
    have hmid : ⟪u, T y⟫_ℝ = ⟪y, T u⟫_ℝ := by rw [real_inner_comm, sketchErrorOp_symm]
    simp only [inner_sub_left, map_add, inner_add_right, hmid]
    ring
  have hdiff : |⟪y, T y⟫_ℝ - ⟪u, T u⟫_ℝ| ≤ (1 / 2) * ‖T‖ := by
    rw [hid]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hTy : ‖T (y + u)‖ ≤ ‖T‖ * 2 := (T.le_opNorm (y + u)).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le y u).trans (by linarith)) (norm_nonneg T))
    have hyu' : ‖y - u‖ ≤ 1 / 4 := by
      rw [← dist_eq_norm, dist_edist]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top hyu).trans_eq (by norm_num)
    calc ‖y - u‖ * ‖T (y + u)‖ ≤ (1 / 4) * (‖T‖ * 2) :=
          mul_le_mul hyu' hTy (norm_nonneg _) (by positivity)
      _ = (1 / 2) * ‖T‖ := by ring
  have hu_q : |⟪u, T u⟫_ℝ| ≤ ε / 2 := by
    have hun' : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := hunorm
    dsimp only [T]
    rw [inner_sketchErrorOp_self, hun', one_pow]
    exact hnet u huN
  linarith [abs_sub_abs_le_abs_sub ⟪y, T y⟫_ℝ ⟪u, T u⟫_ℝ]

private lemma abs_inner_le_of_unit_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : Y →L[ℝ] Y) {C : ℝ} (hunit : ∀ y : Y, ‖y‖ = 1 → |⟪y, T y⟫_ℝ| ≤ C) (z : Y) :
    |⟪z, T z⟫_ℝ| ≤ C * ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let y : Y := ‖z‖⁻¹ • z
    have hy : ‖y‖ = 1 := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos]
      exact inv_mul_cancel₀ hz_pos.ne'
    have hscale : ⟪z, T z⟫_ℝ = ‖z‖ ^ 2 * ⟪y, T y⟫_ℝ := by
      have hz_eq : z = ‖z‖ • y := by
        simp only [y, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      conv_lhs => rw [hz_eq]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hunit y hy) (sq_nonneg _)

private lemma abs_bilinear_le_of_quadratic_bound {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (T : Y →L[ℝ] Y) (hsymm : ∀ x y : Y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hquad : ∀ z : Y, |⟪z, T z⟫_ℝ| ≤ C * ‖z‖ ^ 2)
    {a b : Y} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |⟪a, T b⟫_ℝ| ≤ C := by
  have hpol : 4 * ⟪a, T b⟫_ℝ = ⟪a + b, T (a + b)⟫_ℝ - ⟪a - b, T (a - b)⟫_ℝ := by
    have hba : ⟪b, T a⟫_ℝ = ⟪a, T b⟫_ℝ := by rw [real_inner_comm, hsymm]
    simp only [inner_add_left, inner_sub_left, map_add, map_sub, inner_add_right,
      inner_sub_right, hba]
    ring
  have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    linarith [norm_add_sq_real a b, norm_sub_sq_real a b]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hb2 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg b]
  have h4 : 4 * |⟪a, T b⟫_ℝ| ≤ 4 * C :=
    calc 4 * |⟪a, T b⟫_ℝ| = |(4 : ℝ)| * |⟪a, T b⟫_ℝ| := by norm_num
      _ = |4 * ⟪a, T b⟫_ℝ| := (abs_mul 4 _).symm
      _ = |⟪a + b, T (a + b)⟫_ℝ - ⟪a - b, T (a - b)⟫_ℝ| := by rw [hpol]
      _ ≤ |⟪a + b, T (a + b)⟫_ℝ| + |⟪a - b, T (a - b)⟫_ℝ| := abs_sub _ _
      _ ≤ C * ‖a + b‖ ^ 2 + C * ‖a - b‖ ^ 2 := add_le_add (hquad (a + b)) (hquad (a - b))
      _ = C * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by ring
      _ ≤ C * 4 := by
          rw [hpara]
          exact mul_le_mul_of_nonneg_left (by linarith) hC
      _ = 4 * C := by ring
  linarith

private lemma opNorm_le_of_bilinear_bound {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : Y →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hbilin : ∀ a b : Y, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |⟪a, T b⟫_ℝ| ≤ C) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun b hb ↦ ?_
  by_cases hTb : T b = 0
  · rw [hTb, norm_zero]
    exact hC
  · let a : Y := ‖T b‖⁻¹ • T b
    have ha : ‖a‖ = 1 := by simp [a, norm_smul, hTb]
    have hinner : ⟪a, T b⟫_ℝ = ‖T b‖ := by
      have hpos : 0 < ‖T b‖ := norm_pos_iff.mpr hTb
      dsimp only [a]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    simpa [hinner, abs_of_nonneg (norm_nonneg _)] using hbilin a b ha.le hb.le

private lemma isSubspaceEmbedding_of_sphere_net {l d : ℕ} (S : Matrix (Fin l) (Fin d) ℝ)
    {Y : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {N : Finset Y} (hN_sub : (N : Set Y) ⊆ Metric.sphere (0 : Y) 1)
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : Y) 1) N)
    (hnet : ∀ u ∈ N, |‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1| ≤ ε / 2) :
    S.IsSubspaceEmbedding Y ε := by
  let T : Y →L[ℝ] Y := sketchErrorOp S Y
  -- Step 1: Bound the quadratic form on the unit sphere and scale to all of `Y`.
  have hquad : ∀ z : Y, |⟪z, T z⟫_ℝ| ≤ (ε / 2 + (1 / 2) * ‖T‖) * ‖z‖ ^ 2 :=
    abs_inner_le_of_unit_bound T fun _ hy ↦
      abs_inner_sketchErrorOp_unit_le S hN_sub hcov hnet hy
  -- Step 2: Polarize to bilinear bounds on unit balls and solve `‖T‖ ≤ ε / 2 + ‖T‖ / 2`.
  have hbilin : ∀ a b : Y, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |⟪a, T b⟫_ℝ| ≤ ε / 2 + (1 / 2) * ‖T‖ :=
    fun _ _ ha hb ↦ abs_bilinear_le_of_quadratic_bound T (sketchErrorOp_symm S Y)
      (by positivity) hquad ha hb
  have hT_le : ‖T‖ ≤ ε := by
    have hop : ‖T‖ ≤ ε / 2 + (1 / 2) * ‖T‖ :=
      opNorm_le_of_bilinear_bound T (by positivity) hbilin
    linarith
  -- Step 3: Translate `‖T‖ ≤ ε` back to the two-sided subspace-embedding bounds.
  refine ⟨hε0, hε1, fun y hy ↦ ?_⟩
  let y' : Y := ⟨y, hy⟩
  have hdiff : |‖S.toEuclideanLin y‖ ^ 2 - ‖y‖ ^ 2| ≤ ε * ‖y‖ ^ 2 := by
    rw [← inner_sketchErrorOp_self S Y y']
    calc |⟪y', T y'⟫_ℝ| ≤ ‖y'‖ * ‖T y'‖ := abs_real_inner_le_norm y' (T y')
      _ ≤ ‖y'‖ * (‖T‖ * ‖y'‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y') (norm_nonneg y')
      _ = ‖T‖ * ‖y‖ ^ 2 := by change ‖y‖ * (‖T‖ * ‖y‖) = _; ring
      _ ≤ ε * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hT_le (sq_nonneg _)
  exact (abs_sub_le_iff.mp hdiff).elim (fun _ _ ↦ ⟨by linarith, by linarith⟩)

private lemma exp_union_bound_ose {l m : ℕ} {ε : ℝ} (hm : 1 ≤ m)
    (hml : (m : ℝ) < (l : ℝ) * ε ^ 2 / 72) :
    (9 : ℝ) ^ m * (2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24)) ≤
      Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ)) := by
  have h18m : (2 : ℝ) * (9 : ℝ) ^ m ≤ Real.exp (3 * (m : ℝ)) := by
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
    calc (2 : ℝ) * (9 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (9 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h2m (by positivity)
      _ = (18 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      _ ≤ (Real.exp 3) ^ m := pow_le_pow_left₀ (by norm_num) eighteen_le_exp_three m
      _ = Real.exp (3 * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_mon := Real.exp_le_exp.mpr
    (by linarith : 3 * (m : ℝ) ≤ (l : ℝ) * ε ^ 2 / 24 - (l : ℝ) * ε ^ 2 / 72 + (m : ℝ))
  have hmul := mul_le_mul_of_nonneg_right (h18m.trans hexp_mon)
    (Real.exp_pos (-(l : ℝ) * ε ^ 2 / 24)).le
  rw [← Real.exp_add] at hmul
  calc (9 : ℝ) ^ m * (2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24))
      = (2 * (9 : ℝ) ^ m) * Real.exp (-(l : ℝ) * ε ^ 2 / 24) := by ring
    _ ≤ Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ)) := by
        refine hmul.trans_eq ?_
        congr 1
        ring

/-- **Woodruff Gaussian oblivious subspace embedding theorem (`C_l = 72`)**: for every `l, d, m`
and `0 ≤ ε < 1`, `TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)` is an
`(m, ε, exp (-l * ε ^ 2 / 72 + m))`-oblivious subspace embedding. -/
theorem isObliviousSubspaceEmbedding_scaledGaussianMatrix (l d m : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Matrix.IsSubspaceEmbeddingMeasure
      (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)) m ε
      (Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ))) := by
  let μ := TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)
  intro Y hY
  by_cases hfin : Module.finrank ℝ Y = 0
  · have huniv : {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε} = Set.univ := by
      ext S
      simp [Matrix.isSubspaceEmbedding_iff, hε0, hε1, Submodule.finrank_eq_zero.mp hfin]
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ))]
  · have hm_pos : 1 ≤ m := lt_of_lt_of_le (Nat.pos_of_ne_zero hfin) hY
    by_cases htriv : (l : ℝ) * ε ^ 2 / 72 ≤ (m : ℝ)
    · exact (sub_nonpos.mpr (Real.one_le_exp (by linarith))).trans measureReal_nonneg
    · -- Step 1: Extract a `(1 / 4)`-net `N` of the unit sphere of `Y` with `|N| ≤ 9 ^ m`.
      have hml : (m : ℝ) < (l : ℝ) * ε ^ 2 / 72 := lt_of_not_ge htriv
      have hl_pos_real : (0 : ℝ) < (l : ℝ) := by
        by_contra hl0
        have hl_eq : (l : ℝ) = 0 := le_antisymm (le_of_not_gt hl0) (Nat.cast_nonneg l)
        rw [hl_eq] at hml
        linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
      have hl : 1 ≤ l := Nat.succ_le_of_lt (Nat.cast_pos.mp hl_pos_real)
      obtain ⟨N, hN_sub, hcov, hN_card⟩ :=
        TauCeti.exists_finset_isCover_sphere (E := Y) (η := 1 / 4) (by norm_num)
      have hcard_le : (N.card : ℝ) ≤ (9 : ℝ) ^ m := by
        rw [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hN_card
        exact hN_card.trans (pow_le_pow_right₀ (by norm_num) hY)
      -- Step 2: Reduce failure on `Y` to `ε / 2`-distortion on `N` and bound each net point.
      let bad : Y → Set (Matrix (Fin l) (Fin d) ℝ) := fun u ↦
        {S | ε / 2 < |‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1|}
      have hbad_compl : {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε}ᶜ ⊆
          ⋃ u ∈ N, bad u := by
        intro S hS
        rw [Set.mem_iUnion₂]
        by_contra hnot
        push Not at hnot
        exact hS (isSubspaceEmbedding_of_sphere_net S hε0 hε1 hN_sub hcov
          fun u hu ↦ by simpa [bad] using hnot u hu)
      have hpoint : ∀ u ∈ N, μ.real (bad u) ≤ 2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24) := by
        intro u hu
        have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by
          simpa [mem_sphere_zero_iff_norm] using hN_sub hu
        have hchi := (hasLaw_norm_sq_scaledGaussianMatrix (d := d) hl
          hu_norm).chiSquared_div_two_sided_le_exp hl_pos_real (η := ε / 2)
          (by linarith) (by linarith)
        have hbad_eq : bad u =
            {S : Matrix (Fin l) (Fin d) ℝ |
              ((l : ℝ) * ‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) / (l : ℝ) <
                1 - ε / 2 ∨ 1 + ε / 2 <
                ((l : ℝ) * ‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) / (l : ℝ)} := by
          ext S
          have hdiv : ((l : ℝ) * ‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2) /
              (l : ℝ) = ‖S.toEuclideanLin (u : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
            field_simp [hl_pos_real.ne']
          simp only [bad, Set.mem_ofPred_eq, hdiv, lt_abs]
          constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
        rw [hbad_eq]
        refine hchi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
        have hpoly : ε ^ 2 / 24 ≤ ((ε / 2) ^ 2 / 2 - (ε / 2) ^ 3 / 3) / 2 := by
          nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
        linarith [mul_le_mul_of_nonneg_left hpoly hl_pos_real.le]
      -- Step 3: Union-bound over `N` and pass to the complement.
      have hbad_le : μ.real {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε}ᶜ ≤
          Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ)) :=
        calc μ.real {S : Matrix (Fin l) (Fin d) ℝ | S.IsSubspaceEmbedding Y ε}ᶜ
            ≤ μ.real (⋃ u ∈ N, bad u) := measureReal_mono hbad_compl (measure_ne_top _ _)
          _ ≤ ∑ u ∈ N, μ.real (bad u) := measureReal_biUnion_finset_le N bad
          _ ≤ ∑ _u ∈ N, (2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24)) :=
              Finset.sum_le_sum fun u hu ↦ hpoint u hu
          _ = (N.card : ℝ) * (2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 : ℝ) ^ m * (2 * Real.exp (-(l : ℝ) * ε ^ 2 / 24)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ ≤ Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ)) := exp_union_bound_ose hm_pos hml
      rw [measureReal_compl (Matrix.measurableSet_isSubspaceEmbedding Y ε), probReal_univ]
        at hbad_le
      linarith

/-- Matrix-range specialization of `isObliviousSubspaceEmbedding_scaledGaussianMatrix`: for any
`B : Matrix (Fin d) (Fin k) ℝ` with `B.rank ≤ m`, `scaledGaussianMatrix l d (1 / Real.sqrt l)`
is an `ε`-subspace embedding on `LinearMap.range B.toEuclideanLin` with probability at least
`1 - exp (-l * ε ^ 2 / 72 + m)`. -/
theorem measureReal_isSubspaceEmbedding_range_scaledGaussianMatrix (l : ℕ) {d k m : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {B : Matrix (Fin d) (Fin k) ℝ} (hB : B.rank ≤ m) :
    1 - Real.exp (-(l : ℝ) * ε ^ 2 / 72 + (m : ℝ)) ≤
      (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ |
          S.IsSubspaceEmbedding (LinearMap.range B.toEuclideanLin) ε} :=
  (isObliviousSubspaceEmbedding_scaledGaussianMatrix l d m hε0 hε1).measureReal_range_le hB

end WoodruffGaussianOSE

/-! ### 4. Spectral norm tail and uniform single-vector lower tail -/

section SpectralAndCoordinateTails

private lemma opNorm_toEuclideanLin_smul {l d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (G : Matrix (Fin l) (Fin d) ℝ) :
    ‖(c • G).toEuclideanLin.toContinuousLinearMap‖ =
      c * ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
  have hclm : (c • G).toEuclideanLin.toContinuousLinearMap =
      c • G.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hclm, norm_smul, Real.norm_of_nonneg hc]

private lemma opNorm_one_toEuclideanLin {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  have hclm : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext v i; simp
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      simpa [EuclideanSpace.single] using
        congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) h⟩⟩
  rw [hclm, ContinuousLinearMap.norm_id]

/-- **Scaled Gaussian spectral norm upper tail**: for all `l, d : ℕ`,
`P(‖S‖₂ > 4 + √(d / l)) ≤ 1 / 16` under `scaledGaussianMatrix l d (1 / Real.sqrt l)`. -/
theorem measureReal_opNorm_scaledGaussianMatrix_gt_le (l d : ℕ) :
    (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ |
          4 + Real.sqrt ((d : ℝ) / (l : ℝ)) < ‖S.toEuclideanLin.toContinuousLinearMap‖} ≤
      1 / 16 := by
  by_cases hld : l = 0 ∨ d = 0
  · have hzero : ∀ S : Matrix (Fin l) (Fin d) ℝ,
        ‖S.toEuclideanLin.toContinuousLinearMap‖ = 0 := fun S ↦ by
      rcases hld with rfl | rfl
      · rw [show S.toEuclideanLin.toContinuousLinearMap = 0 from by ext v i; exact Fin.elim0 i,
          norm_zero]
      · rw [show S.toEuclideanLin.toContinuousLinearMap = 0 from by
            ext v i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply],
          norm_zero]
    have hempty : {S : Matrix (Fin l) (Fin d) ℝ |
        4 + Real.sqrt ((d : ℝ) / (l : ℝ)) < ‖S.toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext S
      simp only [hzero S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hempty, measureReal_empty]
    norm_num
  · -- Step 1: Apply Gordon–Chevet to the unscaled standard Gaussian matrix `G`.
    push Not at hld
    have hl : 1 ≤ l := Nat.pos_of_ne_zero hld.1
    have hd : 1 ≤ d := Nat.pos_of_ne_zero hld.2
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    have hsqrt_l_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hl_pos
    let Iₗ : Matrix (Fin l) (Fin l) ℝ := 1
    let I_d : Matrix (Fin d) (Fin d) ℝ := 1
    have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
      Iₗ I_d (u := 3 * Real.sqrt (l : ℝ)) (by positivity)
    simp only [Iₗ, I_d, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one,
      Fintype.card_fin, opNorm_one_toEuclideanLin hl, opNorm_one_toEuclideanLin hd] at htail
    -- Step 2: Pull the scaled event back under `G ↦ l⁻¹/² • G`.
    have hcont : Continuous fun S : Matrix (Fin l) (Fin d) ℝ ↦
        ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
      let φ : Matrix (Fin l) (Fin d) ℝ →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) :=
        (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
      exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)
    have hmap : (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ |
          4 + Real.sqrt ((d : ℝ) / (l : ℝ)) < ‖S.toEuclideanLin.toContinuousLinearMap‖} =
        (TauCeti.Probability.stdGaussianMatrix l d).real
          {G : Matrix (Fin l) (Fin d) ℝ |
            1 * Real.sqrt (d : ℝ) + Real.sqrt (l : ℝ) * 1 + (3 * Real.sqrt (l : ℝ)) * 1 * 1 <
              ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
      rw [TauCeti.Probability.scaledGaussianMatrix_def, Measure.real, Measure.real,
        Measure.map_apply (continuous_const_smul _).measurable
          (isOpen_lt continuous_const hcont).measurableSet]
      congr 2
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        opNorm_toEuclideanLin_smul (by positivity : 0 ≤ 1 / Real.sqrt (l : ℝ))]
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hsqrt_l_pos, add_mul,
        ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg d) hl_pos.le),
        div_mul_cancel₀ _ hl_pos.ne']
      constructor <;> intro h <;> linarith
    -- Step 3: Bound `exp (-9l / 2) ≤ exp (-4) ≤ 1 / 16`.
    rw [hmap]
    refine htail.trans ?_
    have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
      have h4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      exact h4
    have hsq_ge : 4 ≤ (3 * Real.sqrt (l : ℝ)) ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt hl_pos.le]
      linarith [show (1 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl]
    calc Real.exp (-(3 * Real.sqrt (l : ℝ)) ^ 2 / 2) ≤ Real.exp (-4) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp4
      _ = 1 / 16 := by norm_num

private lemma measureReal_Icc_gaussianReal_zero_one_le :
    (gaussianReal (0 : ℝ) 1).real (Set.Icc (-1 / 16 : ℝ) (1 / 16)) ≤ 1 / 16 := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have hpdf_le : ∀ x ∈ Set.Icc (-1 / 16 : ℝ) (1 / 16), gaussianPDFReal 0 1 x ≤ (1 / 2 : ℝ) := by
    intro x _
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hsqrt_pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num) hsqrt_pi
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans (by linarith)
  have hint_le : ∫ x in Set.Icc (-1 / 16 : ℝ) (1 / 16), gaussianPDFReal 0 1 x ≤
      ∫ _x in Set.Icc (-1 / 16 : ℝ) (1 / 16), (1 / 2 : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpdf_le
  refine hint_le.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  norm_num

private lemma measureReal_norm_sq_scaledGaussianMatrix_le_div_le_of_sixteen_le {l d : ℕ}
    (hl16 : 16 ≤ l) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} ≤
      1 / 16 := by
  have hl : 1 ≤ l := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hchi := (hasLaw_norm_sq_scaledGaussianMatrix (d := d) hl
    hu).chiSquared_div_le_le_exp_sq hl_pos (η := 3839 / 3840) (by norm_num) (by norm_num)
  have hsub_eq : {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} =
      {S : Matrix (Fin l) (Fin d) ℝ |
        ((l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2) / (l : ℝ) ≤ 1 - 3839 / 3840} := by
    ext S
    have hdiv : ((l : ℝ) * ‖S.toEuclideanLin u‖ ^ 2) / (l : ℝ) =
        ‖S.toEuclideanLin u‖ ^ 2 := by
      field_simp [hl_pos.ne']
    simp only [Set.mem_ofPred_eq, hdiv]
    norm_num
  rw [hsub_eq]
  refine hchi.trans ?_
  have hl16_real : (16 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl16
  have hexp_le : -(l : ℝ) * (3839 / 3840 : ℝ) ^ 2 / 4 ≤ -3 := by nlinarith
  have he3 : (16 : ℝ) ≤ Real.exp 3 := by linarith [eighteen_le_exp_three]
  calc Real.exp (-(l : ℝ) * (3839 / 3840 : ℝ) ^ 2 / 4) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr hexp_le
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
    _ = 1 / 16 := by norm_num

private lemma measureReal_norm_sq_scaledGaussianMatrix_le_div_le_of_le_fifteen {l d : ℕ}
    (hl : 1 ≤ l) (hl15 : l ≤ 15) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} ≤
      1 / 16 := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hl_le15 : (l : ℝ) ≤ 15 := by exact_mod_cast hl15
  let i₀ : Fin l := ⟨0, hl⟩
  let Z₀ : Matrix (Fin l) (Fin d) ℝ → ℝ := fun G ↦ ∑ j : Fin d, G i₀ j * u j
  have hZ₀_law :
      HasLaw Z₀ (gaussianReal (0 : ℝ) 1) (TauCeti.Probability.stdGaussianMatrix l d) := by
    have hdot := hasLaw_dotProduct_pi_gaussianReal u
    have hu_nn : ‖u‖₊ ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      simp [coe_nnNorm, hu]
    rw [hu_nn] at hdot
    have heval_mp := measurePreserving_eval
      (fun _ : Fin l ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) i₀
    have hrow_mp : MeasurePreserving (fun G : Matrix (Fin l) (Fin d) ℝ ↦ fun i j ↦ G i j)
        (TauCeti.Probability.stdGaussianMatrix l d)
        (Measure.pi fun _ : Fin l ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1) := by
      simpa only [jlGaussianMatrixMeasure_def] using
        measurePreserving_toRows_stdGaussianMatrix l d
    simpa [Z₀, Function.comp_def] using hdot.comp (heval_mp.comp hrow_mp).hasLaw
  have hms_S :
      MeasurableSet {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} :=
    measurableSet_le (measurable_norm_sq_toEuclideanLin u) measurable_const
  have hmap_pre : (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
      {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} =
      (TauCeti.Probability.stdGaussianMatrix l d).real
        {G : Matrix (Fin l) (Fin d) ℝ |
          ‖((1 / Real.sqrt l) • G).toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} := by
    rw [TauCeti.Probability.scaledGaussianMatrix_def, Measure.real, Measure.real,
      Measure.map_apply (continuous_const_smul _).measurable hms_S]
    rfl
  have hsub : {G : Matrix (Fin l) (Fin d) ℝ |
      ‖((1 / Real.sqrt l) • G).toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} ⊆
      Z₀ ⁻¹' Set.Icc (-1 / 16 : ℝ) (1 / 16) := by
    intro G hG
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc] at hG ⊢
    rw [norm_sq_smul_toEuclideanLin, one_div, inv_pow, Real.sq_sqrt hl_pos.le] at hG
    have hi₀ : Z₀ G ^ 2 ≤ ∑ i : Fin l, (∑ j : Fin d, G i j * u j) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin l ↦ (∑ j : Fin d, G i j * u j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have h1 : (l : ℝ)⁻¹ * Z₀ G ^ 2 ≤ 1 / 3840 :=
      (mul_le_mul_of_nonneg_left hi₀ (by positivity)).trans hG
    have h2 : Z₀ G ^ 2 ≤ (l : ℝ) / 3840 := by
      have := mul_le_mul_of_nonneg_left h1 hl_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hl_pos.ne', one_mul, mul_one_div] at this
    have hsq_le : Z₀ G ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have habs := (sq_le_sq.mp hsq_le).trans_eq
      (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16))
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by linarith, hhi⟩
  rw [hmap_pre]
  calc (TauCeti.Probability.stdGaussianMatrix l d).real _
      ≤ (TauCeti.Probability.stdGaussianMatrix l d).real
          (Z₀ ⁻¹' Set.Icc (-1 / 16 : ℝ) (1 / 16)) := measureReal_mono hsub (measure_ne_top _ _)
    _ = (gaussianReal (0 : ℝ) 1).real (Set.Icc (-1 / 16 : ℝ) (1 / 16)) := by
        rw [Measure.real, Measure.real, ← hZ₀_law.map_eq,
          Measure.map_apply_of_aemeasurable hZ₀_law.aemeasurable measurableSet_Icc]
    _ ≤ 1 / 16 := measureReal_Icc_gaussianReal_zero_one_le

/-- **Uniform single-vector lower tail**: for ALL `l ≥ 1` and every nonzero vector
`v : EuclideanSpace ℝ (Fin d)`,
`P(‖S v‖² ≤ (1 / 3840) * ‖v‖²) ≤ 1 / 16` under `scaledGaussianMatrix l d (1 / Real.sqrt l)`. -/
theorem measureReal_norm_sq_scaledGaussianMatrix_le_div_le {l d : ℕ} (hl : 1 ≤ l)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)).real
        {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin v‖ ^ 2 ≤ (1 / 3840 : ℝ) * ‖v‖ ^ 2} ≤
      1 / 16 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv_pos.ne']
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, hv_pos.ne']
  have hset_eq : {S : Matrix (Fin l) (Fin d) ℝ |
      ‖S.toEuclideanLin v‖ ^ 2 ≤ (1 / 3840 : ℝ) * ‖v‖ ^ 2} =
      {S : Matrix (Fin l) (Fin d) ℝ | ‖S.toEuclideanLin u‖ ^ 2 ≤ 1 / 3840} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    have hnorm_v : ‖S.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 * ‖S.toEuclideanLin u‖ ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le, mul_pow]
    rw [hnorm_v]
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    constructor <;> intro h <;> nlinarith
  rw [hset_eq]
  by_cases hl16 : 16 ≤ l
  · exact measureReal_norm_sq_scaledGaussianMatrix_le_div_le_of_sixteen_le hl16 hu
  · exact measureReal_norm_sq_scaledGaussianMatrix_le_div_le_of_le_fifteen hl (by omega) hu

end SpectralAndCoordinateTails

/-! ### 5. Symmetric congruence almost-sure rank preservation -/

section SymmetricRankPreservation

private lemma exists_witness_submatrix_det_ne_zero {l d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) :
    ∃ G₀ : Matrix (Fin l) (Fin d) ℝ,
      ((G₀ * H * G₀ᵀ).submatrix (Fin.castLE (Nat.min_le_left l H.rank))
        (Fin.castLE (Nat.min_le_left l H.rank))).det ≠ 0 := by
  classical
  let p : ℕ := min l H.rank
  have hp_l : p ≤ l := Nat.min_le_left l H.rank
  have hHherm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hcard : Fintype.card (Fin p) ≤ Fintype.card {j : Fin d // hHherm.eigenvalues j ≠ 0} := by
    rw [Fintype.card_fin, ← hHherm.rank_eq_card_non_zero_eigs]
    exact Nat.min_le_right l H.rank
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hcard
  let e : Fin p ↪ Fin d := e'.trans (Function.Embedding.subtype _)
  let U : Matrix (Fin d) (Fin d) ℝ := hHherm.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hHherm.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal hHherm.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hHherm.spectral_theorem
  let B : Matrix (Fin l) (Fin d) ℝ :=
    Matrix.of fun i j ↦ ∑ k : Fin p, if Fin.castLE hp_l k = i ∧ e k = j then (1 : ℝ) else 0
  have hB_row : ∀ (k₀ : Fin p) (j : Fin d),
      B (Fin.castLE hp_l k₀) j = if e k₀ = j then 1 else 0 := fun k₀ j ↦ by
    simp only [B, Matrix.of_apply]
    have hcast_inj : Function.Injective (Fin.castLE hp_l) := fun a b h ↦ by
      have hv : (Fin.castLE hp_l a).1 = (Fin.castLE hp_l b).1 := congrArg Fin.val h
      exact Fin.ext hv
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk; simp [hcast_inj.ne hk]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  refine ⟨B * Uᵀ, ?_⟩
  have hprod : B * Uᵀ * H * (B * Uᵀ)ᵀ = B * Matrix.diagonal hHherm.eigenvalues * Bᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc B * Uᵀ * H * (U * Bᵀ)
        = B * Uᵀ * (U * Matrix.diagonal hHherm.eigenvalues * Uᵀ) * (U * Bᵀ) := by
            conv_lhs => rw [hspec]
      _ = B * (Uᵀ * U) * Matrix.diagonal hHherm.eigenvalues * (Uᵀ * U) * Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = B * Matrix.diagonal hHherm.eigenvalues * Bᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.mul_one]
  have hsub : (B * Uᵀ * H * (B * Uᵀ)ᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l) =
      Matrix.diagonal (fun k : Fin p ↦ hHherm.eigenvalues (e k)) := by
    rw [hprod]
    ext k₁ k₂
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hB_row]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj1 : e k₁ = j
      · have hj2 : e k₂ ≠ j := fun h ↦ hk (e.injective (hj1.trans h.symm))
        simp [hj2]
      · simp [hj1]
  rw [hsub, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact fun k _ ↦ (e' k).2

/-- **Symmetric congruence almost-sure rank preservation**: for every `l, d : ℕ`, every nonzero
scale `σ ≠ 0`, and every real symmetric matrix `H : Matrix (Fin d) (Fin d) ℝ`,
`(S * H * Sᵀ).rank = min l H.rank` almost surely under `scaledGaussianMatrix l d σ`. -/
theorem ae_rank_mul_mul_transpose_scaledGaussianMatrix {l d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) :
    ∀ᵐ S ∂TauCeti.Probability.scaledGaussianMatrix l d σ,
      (S * H * Sᵀ).rank = min l H.rank := by
  let p : ℕ := min l H.rank
  have hp_l : p ≤ l := Nat.min_le_left l H.rank
  -- Step 1: Realize the leading `p × p` minor as a multivariate polynomial `P` and check `P ≠ 0`.
  let Xmat : Matrix (Fin l) (Fin d) (MvPolynomial (Fin l × Fin d) ℝ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let Mpoly := (Xmat * H.map MvPolynomial.C * Xmatᵀ).submatrix
    (Fin.castLE hp_l) (Fin.castLE hp_l)
  let P : MvPolynomial (Fin l × Fin d) ℝ := Mpoly.det
  have heval : ∀ G : Matrix (Fin l) (Fin d) ℝ,
      MvPolynomial.eval (Function.uncurry G) P =
        ((G * H * Gᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det := fun G ↦ by
    let φ := MvPolynomial.eval (Function.uncurry G)
    change φ Mpoly.det = _
    rw [RingHom.map_det φ]
    congr 1
    ext k₁ k₂
    simp only [RingHom.mapMatrix_apply, Mpoly, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul, Xmat, Matrix.of_apply,
      φ, MvPolynomial.eval_X, MvPolynomial.eval_C, Function.uncurry]
  have hP_ne : P ≠ 0 := by
    obtain ⟨G₀, hG₀⟩ := exists_witness_submatrix_det_ne_zero (l := l) hH
    intro h0
    have hval := congrArg (MvPolynomial.eval (Function.uncurry G₀)) h0
    rw [heval G₀, map_zero] at hval
    exact hG₀ hval
  -- Step 2: Deduce a.s. nonvanishing under `stdGaussianMatrix l d` via Gaussian density AC.
  have hpi_ac : (Measure.pi fun _ : Fin l × Fin d ↦ gaussianReal (0 : ℝ) 1) ≪
      (volume : Measure (Fin l × Fin d → ℝ)) := by
    rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hpi_null : (Measure.pi fun _ : Fin l × Fin d ↦ gaussianReal (0 : ℝ) 1)
      {x : Fin l × Fin d → ℝ | MvPolynomial.eval x P = 0} = 0 :=
    hpi_ac (MvPolynomial.volume_setOfPred_eval_eq_zero P hP_ne)
  have hG_null : (TauCeti.Probability.stdGaussianMatrix l d)
      {G : Matrix (Fin l) (Fin d) ℝ |
        ((G * H * Gᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det = 0} = 0 := by
    have hpre : (fun G : Matrix (Fin l) (Fin d) ℝ ↦ fun q : Fin l × Fin d ↦ G q.1 q.2) ⁻¹'
        {x : Fin l × Fin d → ℝ | MvPolynomial.eval x P = 0} =
        {G : Matrix (Fin l) (Fin d) ℝ |
          ((G * H * Gᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det = 0} := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact iff_of_eq (congrArg (· = 0) (heval G))
    rw [← hpre,
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix l d).measure_preimage]
    · exact hpi_null
    · exact (MvPolynomial.measurableSet_setOfPred_eval_eq_zero P).nullMeasurableSet
  have hae_G : ∀ᵐ G ∂TauCeti.Probability.stdGaussianMatrix l d,
      ((G * H * Gᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det ≠ 0 :=
    ae_iff.mpr (by simpa only [Classical.not_not] using hG_null)
  -- Step 3: Push forward under `G ↦ σ • G` using `σ ≠ 0`.
  have hcont_det : Continuous fun S : Matrix (Fin l) (Fin d) ℝ ↦
      ((S * H * Sᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hae_S : ∀ᵐ S ∂TauCeti.Probability.scaledGaussianMatrix l d σ,
      ((S * H * Sᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det ≠ 0 := by
    have hset : ∀ᵐ S ∂Measure.map (fun G : Matrix (Fin l) (Fin d) ℝ ↦ σ • G)
        (TauCeti.Probability.stdGaussianMatrix l d),
        ((S * H * Sᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).det ∈ {y : ℝ | y ≠ 0} := by
      rw [ae_map_iff (continuous_const_smul σ).measurable.aemeasurable
        (isOpen_ne.preimage hcont_det).measurableSet]
      filter_upwards [hae_G] with G hG
      have hmat : ((σ • G) * H * (σ • G)ᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l) =
          (σ ^ 2) • ((G * H * Gᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)) := by
        ext k₁ k₂
        simp only [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.submatrix_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hσ)) hG
    rw [TauCeti.Probability.scaledGaussianMatrix_def]
    exact hset
  -- Step 4: Match the deterministic rank upper bound `p` with the `p × p` minor lower bound.
  filter_upwards [hae_S] with S hdet
  have hup : (S * H * Sᵀ).rank ≤ p := le_min (Matrix.rank_le_height (S * H * Sᵀ))
    ((Matrix.rank_mul_le_left (S * H) Sᵀ).trans (Matrix.rank_mul_le_right S H))
  have hlo : p ≤ (S * H * Sᵀ).rank := by
    have hsub_rank : ((S * H * Sᵀ).submatrix (Fin.castLE hp_l) (Fin.castLE hp_l)).rank = p := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    exact hsub_rank ▸ Matrix.rank_submatrix_le (S * H * Sᵀ) (Fin.castLE hp_l) (Fin.castLE hp_l)
  exact le_antisymm hup hlo

end SymmetricRankPreservation

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive dimension-reducing Gaussian OSE witness: for `l = 500`, `d = 1000`, `m = 1`, and
`ε = 1 / 2`, `1 - δ > 0` holds strictly with `1 ≤ m < l < d`. -/
theorem exists_nontrivial_gaussian_ose_witness :
    ∃ (l d m : ℕ) (ε δ : ℝ),
      1 ≤ m ∧ m < l ∧ l < d ∧ 0 < ε ∧ ε < 1 ∧ 0 < 1 - δ ∧
      Matrix.IsSubspaceEmbeddingMeasure
        (TauCeti.Probability.scaledGaussianMatrix l d (1 / Real.sqrt l)) m ε δ := by
  refine ⟨500, 1000, 1, 1 / 2, Real.exp (-(500 : ℝ) * (1 / 2 : ℝ) ^ 2 / 72 + (1 : ℕ)),
    le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    isObliviousSubspaceEmbedding_scaledGaussianMatrix 500 1000 1 (by norm_num) (by norm_num)⟩
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(500 : ℝ) * (1 / 2 : ℝ) ^ 2 / 72 + (1 : ℕ) < 0)]

/-- Sharpness witness for `ae_rank_mul_mul_transpose_scaledGaussianMatrix`: the skew-symmetric
`2 × 2` matrix `H = [[0, 1], [-1, 0]]` has rank `2`, yet `S * H * Sᵀ = 0` for every `1 × 2`
matrix `S`, so almost-sure rank preservation fails without symmetry `H.IsSymm`. -/
theorem exists_not_ae_rank_mul_mul_transpose_of_skew :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ), ¬ H.IsSymm ∧ H.rank = 2 ∧
      ¬ (∀ᵐ S ∂TauCeti.Probability.scaledGaussianMatrix 1 2 1,
        (S * H * Sᵀ).rank = min 1 H.rank) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0
  have hrankH : H.rank = 2 := by
    have hdet : H.det ≠ 0 := by simp [H, Matrix.det_fin_two]
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  refine ⟨H, fun hsymm ↦ ?_, hrankH, fun hae ↦ ?_⟩
  · have h01 := congrFun (congrFun hsymm 0) 1
    simp [H] at h01
    norm_num at h01
  · obtain ⟨S, hS⟩ := hae.exists
    have hzero : S * H * Sᵀ = 0 := by
      ext i j; fin_cases i; fin_cases j
      simp [H, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [hzero, Matrix.rank_zero, hrankH] at hS; norm_num at hS

end Witnesses

end ProbabilityTheory
