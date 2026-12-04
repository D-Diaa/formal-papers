module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Discrete Brownian Bridge Covariance, Tridiagonal Precision, and Matrix-Normal Sampling Law

This module develops the finite-dimensional matrix algebra and Gaussian sampling theory of
discrete-time Brownian bridges sampled on the interior integer grid `{1, ..., T - 1}` of `[0, T]`
(`T : ℕ`, `2 ≤ T`):

1. **Discrete Brownian bridge covariance and precision matrices
   (`ProbabilityTheory.bridgeCovMatrix`, `ProbabilityTheory.bridgePrecisionMatrix`)**:
   explicit `(T - 1) × (T - 1)` real covariance matrix with `(i, j)` entry
   `min(i + 1, j + 1) * (T - max(i + 1, j + 1)) / T` and symmetric tridiagonal precision matrix
   with diagonal entries `2` and super/sub-diagonal entries `-1`.
2. **Exact inverse, determinant, and positive definiteness (`2 ≤ T`)**:
   proves `bridgePrecisionMatrix T * bridgeCovMatrix T = 1`, exact inverses
   `(bridgeCovMatrix T)⁻¹ = bridgePrecisionMatrix T` and
   `(bridgePrecisionMatrix T)⁻¹ = bridgeCovMatrix T`, determinant formulas
   `det (bridgePrecisionMatrix T) = T` and `det (bridgeCovMatrix T) = 1 / T`, the sum-of-squares
   quadratic form identity `xᵀ (bridgePrecisionMatrix T) x = x_0² + ∑ (x_{i+1} - x_i)² + x_{T-2}²`,
   positive definiteness of `bridgePrecisionMatrix T`, `bridgeCovMatrix T`, and every injective
   principal submatrix `(bridgeCovMatrix T).submatrix t t`.
3. **Bridge to `brownianBridge` and `IsIndepPreBrownian`
   (`ProbabilityTheory.covariance_brownianBridge_nat_grid`,
   `ProbabilityTheory.indepBrownianBridgeMatrix`,
   `ProbabilityTheory.hasLaw_indepBrownianBridgeMatrix`,
   `ProbabilityTheory.hasLaw_affine_indepBrownianBridgeMatrix`)**:
   identifies the integer-grid covariance of `brownianBridge T W` with `bridgeCovMatrix T`, proves
   that sampling `d` independent Brownian bridges on `{1, ..., T - 1}` produces a random
   `d × (T - 1)` matrix with law `matrixNormalMeasure 0 1 (bridgeCovMatrix T)`, and derives the
   general affine matrix-normal law `matrixNormalMeasure M (A * Aᵀ) (bridgeCovMatrix T)` for
   `M + A * indepBrownianBridgeMatrix T d W`.
4. **Domain-authentic positive and negative witnesses**:
   explicit `T = 3` (`2 × 2`) covariance, precision, inverse, and determinant evaluations,
   instantiation on `piGluedWienerProcess (Fin 2)` under `piGluedWienerMeasure (Fin 2)`, and a
   negative witness showing that repeating a grid index (`t = ![0, 0]`) destroys positive
   definiteness of the principal submatrix.

## Main declarations

* `ProbabilityTheory.bridgeCovMatrix`, `ProbabilityTheory.bridgeCovMatrix_def`,
  `ProbabilityTheory.bridgeCovMatrix_apply`, `ProbabilityTheory.bridgeCovMatrix_apply_of_le`,
  `ProbabilityTheory.bridgeCovMatrix_comm`, `ProbabilityTheory.isSymm_bridgeCovMatrix`,
  `ProbabilityTheory.isHermitian_bridgeCovMatrix`.
* `ProbabilityTheory.bridgePrecisionMatrix`, `ProbabilityTheory.bridgePrecisionMatrix_def`,
  `ProbabilityTheory.bridgePrecisionMatrix_apply`, `ProbabilityTheory.bridgePrecisionMatrix_comm`,
  `ProbabilityTheory.isSymm_bridgePrecisionMatrix`,
  `ProbabilityTheory.isHermitian_bridgePrecisionMatrix`.
* `ProbabilityTheory.bridgePrecisionMatrix_mul_bridgeCovMatrix`,
  `ProbabilityTheory.bridgeCovMatrix_mul_bridgePrecisionMatrix`,
  `ProbabilityTheory.isUnit_det_bridgePrecisionMatrix`,
  `ProbabilityTheory.isUnit_det_bridgeCovMatrix`,
  `ProbabilityTheory.bridgeCovMatrix_inv`, `ProbabilityTheory.bridgePrecisionMatrix_inv`,
  `ProbabilityTheory.det_bridgePrecisionMatrix`, `ProbabilityTheory.det_bridgeCovMatrix`.
* `ProbabilityTheory.dotProduct_bridgePrecisionMatrix_mulVec`,
  `ProbabilityTheory.bridgePrecisionMatrix_posDef`, `ProbabilityTheory.bridgeCovMatrix_posDef`,
  `ProbabilityTheory.posSemidef_bridgePrecisionMatrix`,
  `ProbabilityTheory.posSemidef_bridgeCovMatrix`,
  `ProbabilityTheory.posDef_bridgeCovMatrix_submatrix`,
  `ProbabilityTheory.posDef_bridgeCovMatrix_submatrix_of_strictMono`.
* `ProbabilityTheory.covariance_brownianBridge_nat_grid`,
  `ProbabilityTheory.indepBrownianBridgeMatrix`,
  `ProbabilityTheory.indepBrownianBridgeMatrix_def`,
  `ProbabilityTheory.indepBrownianBridgeMatrix_apply`,
  `ProbabilityTheory.hasLaw_indepBrownianBridgeMatrix`,
  `ProbabilityTheory.hasLaw_affine_indepBrownianBridgeMatrix`.
* `ProbabilityTheory.bridgeCovMatrix_three`, `ProbabilityTheory.bridgePrecisionMatrix_three`,
  `ProbabilityTheory.bridgeCovMatrix_three_inv`,
  `ProbabilityTheory.det_bridgePrecisionMatrix_three`,
  `ProbabilityTheory.det_bridgeCovMatrix_three`,
  `ProbabilityTheory.hasLaw_indepBrownianBridgeMatrix_piGluedWiener`,
  `ProbabilityTheory.not_posDef_bridgeCovMatrix_three_dup`,
  `ProbabilityTheory.discreteBridge_positive_and_negative_witnesses`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Discrete Brownian bridge covariance and precision matrices -/

section MatrixDefs

/-- Covariance matrix of a standard Brownian bridge on `[0, T]` sampled at the interior integer
grid points `1, 2, ..., T - 1`: entry `(i, j)` is
`min(i + 1, j + 1) * (T - max(i + 1, j + 1)) / T`. -/
def bridgeCovMatrix (T : ℕ) : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ :=
  fun i j ↦
    (min (i.1 + 1) (j.1 + 1) : ℝ) * ((T : ℝ) - (max (i.1 + 1) (j.1 + 1) : ℝ)) / (T : ℝ)

/-- Definitional unfolding of `bridgeCovMatrix`. -/
theorem bridgeCovMatrix_def (T : ℕ) :
    bridgeCovMatrix T = fun i j ↦
      (min (i.1 + 1) (j.1 + 1) : ℝ) * ((T : ℝ) - (max (i.1 + 1) (j.1 + 1) : ℝ)) / (T : ℝ) :=
  rfl

/-- Entrywise evaluation of `bridgeCovMatrix T`. -/
@[simp, grind =]
theorem bridgeCovMatrix_apply (T : ℕ) (i j : Fin (T - 1)) :
    bridgeCovMatrix T i j =
      (min (i.1 + 1) (j.1 + 1) : ℝ) * ((T : ℝ) - (max (i.1 + 1) (j.1 + 1) : ℝ)) / (T : ℝ) :=
  rfl

/-- Entrywise formula for `bridgeCovMatrix T i j` when `i ≤ j`. -/
theorem bridgeCovMatrix_apply_of_le (T : ℕ) {i j : Fin (T - 1)} (hij : i ≤ j) :
    bridgeCovMatrix T i j = ((i.1 + 1 : ℝ) * ((T : ℝ) - (j.1 + 1 : ℝ))) / (T : ℝ) := by
  have hij' : (i.1 + 1 : ℝ) ≤ (j.1 + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
  simp only [bridgeCovMatrix_apply, min_eq_left hij', max_eq_right hij']

/-- Symmetry of the entries of `bridgeCovMatrix T`. -/
theorem bridgeCovMatrix_comm (T : ℕ) (i j : Fin (T - 1)) :
    bridgeCovMatrix T i j = bridgeCovMatrix T j i := by
  simp only [bridgeCovMatrix_apply, min_comm, max_comm]

/-- `bridgeCovMatrix T` is a symmetric real matrix. -/
theorem isSymm_bridgeCovMatrix (T : ℕ) : (bridgeCovMatrix T).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ bridgeCovMatrix_comm T j i

/-- `bridgeCovMatrix T` is a Hermitian matrix. -/
theorem isHermitian_bridgeCovMatrix (T : ℕ) : (bridgeCovMatrix T).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bridgeCovMatrix T)

/-- Precision (inverse covariance) matrix of a discrete Brownian bridge on `{1, ..., T - 1}`:
tridiagonal with `2` on the main diagonal, `-1` on the first super- and sub-diagonals, and `0`
elsewhere. -/
def bridgePrecisionMatrix (T : ℕ) : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ :=
  fun i j ↦ if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional unfolding of `bridgePrecisionMatrix`. -/
theorem bridgePrecisionMatrix_def (T : ℕ) :
    bridgePrecisionMatrix T =
      fun i j ↦ if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 :=
  rfl

/-- Entrywise evaluation of `bridgePrecisionMatrix T`. -/
@[simp, grind =]
theorem bridgePrecisionMatrix_apply (T : ℕ) (i j : Fin (T - 1)) :
    bridgePrecisionMatrix T i j =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 :=
  rfl

/-- Symmetry of the entries of `bridgePrecisionMatrix T`. -/
theorem bridgePrecisionMatrix_comm (T : ℕ) (i j : Fin (T - 1)) :
    bridgePrecisionMatrix T i j = bridgePrecisionMatrix T j i := by
  simp only [bridgePrecisionMatrix_apply, eq_comm, or_comm]

/-- `bridgePrecisionMatrix T` is a symmetric real matrix. -/
theorem isSymm_bridgePrecisionMatrix (T : ℕ) : (bridgePrecisionMatrix T).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ bridgePrecisionMatrix_comm T j i

/-- `bridgePrecisionMatrix T` is a Hermitian matrix. -/
theorem isHermitian_bridgePrecisionMatrix (T : ℕ) : (bridgePrecisionMatrix T).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bridgePrecisionMatrix T)

end MatrixDefs

/-! ### Exact inverse, determinant, and positive definiteness -/

section InverseDeterminantPosDef

private def bridgeCovAux (T : ℕ) (u v : ℝ) : ℝ :=
  min u v * ((T : ℝ) - max u v) / (T : ℝ)

private lemma bridgeCovMatrix_eq_aux (T : ℕ) (i j : Fin (T - 1)) :
    bridgeCovMatrix T i j = bridgeCovAux T (i.1 + 1 : ℝ) (j.1 + 1 : ℝ) :=
  rfl

private lemma bridgeCovAux_zero_left (T : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    bridgeCovAux T 0 v = 0 := by
  simp [bridgeCovAux, min_eq_left hv]

private lemma bridgeCovAux_self_left (T : ℕ) {v : ℝ} (hv : v ≤ (T : ℝ)) :
    bridgeCovAux T (T : ℝ) v = 0 := by
  simp [bridgeCovAux, max_eq_left hv]

private lemma sum_pred_bridgeCovMatrix (T : ℕ) (i j : Fin (T - 1)) :
    (∑ k : Fin (T - 1), if k.1 + 1 = i.1 then bridgeCovMatrix T k j else 0) =
      bridgeCovAux T (i.1 : ℝ) (j.1 + 1 : ℝ) := by
  by_cases hi : 0 < i.1
  · let k₀ : Fin (T - 1) := ⟨i.1 - 1, by omega⟩
    have huniq : ∀ k : Fin (T - 1), k.1 + 1 = i.1 ↔ k = k₀ := fun k ↦ by
      rw [Fin.ext_iff]; dsimp [k₀]; omega
    rw [Finset.sum_eq_single k₀]
    · simp only [huniq k₀, ↓reduceIte, bridgeCovMatrix_eq_aux, k₀]
      have hk₀ : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hi
      rw [hk₀]
    · intro k _ hk
      simp [(huniq k).not.mpr hk]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  · have hi0 : i.1 = 0 := by omega
    have hzero : (∑ k : Fin (T - 1), if k.1 + 1 = i.1 then bridgeCovMatrix T k j else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    rw [hzero, hi0, Nat.cast_zero, bridgeCovAux_zero_left T (by positivity)]

private lemma sum_succ_bridgeCovMatrix {T : ℕ} (hT : 2 ≤ T) (i j : Fin (T - 1)) :
    (∑ k : Fin (T - 1), if i.1 + 1 = k.1 then bridgeCovMatrix T k j else 0) =
      bridgeCovAux T ((i.1 : ℝ) + 2) (j.1 + 1 : ℝ) := by
  by_cases hi : i.1 + 1 < T - 1
  · let k₁ : Fin (T - 1) := ⟨i.1 + 1, hi⟩
    have huniq : ∀ k : Fin (T - 1), i.1 + 1 = k.1 ↔ k = k₁ := fun k ↦ by
      rw [Fin.ext_iff]; dsimp [k₁]; omega
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte, bridgeCovMatrix_eq_aux, k₁, Nat.cast_add, Nat.cast_one]
      ring_nf
    · intro k _ hk
      simp [(huniq k).not.mpr hk]
    · intro hk
      exact absurd (Finset.mem_univ k₁) hk
  · have hiT : i.1 + 2 = T := by omega
    have hzero : (∑ k : Fin (T - 1), if i.1 + 1 = k.1 then bridgeCovMatrix T k j else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hne : i.1 + 1 ≠ k.1 := by omega
        simp [hne]
    have hcast : (i.1 : ℝ) + 2 = (T : ℝ) := by exact_mod_cast hiT
    have hjT : (j.1 + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ T by omega)
    rw [hzero, hcast, bridgeCovAux_self_left T hjT]

/-- `bridgePrecisionMatrix T` is a left inverse of `bridgeCovMatrix T` for `2 ≤ T`. -/
theorem bridgePrecisionMatrix_mul_bridgeCovMatrix {T : ℕ} (hT : 2 ≤ T) :
    bridgePrecisionMatrix T * bridgeCovMatrix T = 1 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  rw [Matrix.mul_apply]
  have hsplit : ∀ k : Fin (T - 1),
      bridgePrecisionMatrix T i k * bridgeCovMatrix T k j =
        (if k = i then 2 * bridgeCovMatrix T i j else 0) -
          (if k.1 + 1 = i.1 then bridgeCovMatrix T k j else 0) -
          (if i.1 + 1 = k.1 then bridgeCovMatrix T k j else 0) := by
    intro k
    simp only [bridgePrecisionMatrix_apply]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := Ne.symm hki
      by_cases h1 : k.1 + 1 = i.1
      · have h2 : ¬ (i.1 + 1 = k.1) := by omega
        simp [hki, hik, h1, h2]
      · by_cases h2 : i.1 + 1 = k.1
        · simp [hki, hik, h1, h2]
        · simp [hki, hik, h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_pred_bridgeCovMatrix T i j, sum_succ_bridgeCovMatrix hT i j, bridgeCovMatrix_eq_aux]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have hij : i ≠ j := fun h ↦ hlt.ne (congrArg Fin.val h)
    have h1 : (i.1 : ℝ) ≤ (j.1 + 1 : ℝ) := by exact_mod_cast (show i.1 ≤ j.1 + 1 by omega)
    have h2 : (i.1 + 1 : ℝ) ≤ (j.1 + 1 : ℝ) := by exact_mod_cast (show i.1 + 1 ≤ j.1 + 1 by omega)
    have h3 : (i.1 : ℝ) + 2 ≤ (j.1 + 1 : ℝ) := by exact_mod_cast (show i.1 + 2 ≤ j.1 + 1 by omega)
    simp only [Matrix.one_apply, hij, ↓reduceIte, bridgeCovAux,
      min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2,
      min_eq_left h3, max_eq_right h3]
    field_simp [hT_ne]
    ring
  · have hij : i = j := Fin.ext heq
    subst hij
    have h1 : (i.1 : ℝ) ≤ (i.1 + 1 : ℝ) := by linarith
    have h2 : (i.1 + 1 : ℝ) ≤ (i.1 : ℝ) + 2 := by linarith
    simp only [Matrix.one_apply_eq, bridgeCovAux,
      min_eq_left h1, max_eq_right h1, min_self, max_self,
      min_eq_right h2, max_eq_left h2]
    field_simp [hT_ne]
    ring
  · have hij : i ≠ j := fun h ↦ hgt.ne' (congrArg Fin.val h)
    have h1 : (j.1 + 1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ i.1 by omega)
    have h2 : (j.1 + 1 : ℝ) ≤ (i.1 + 1 : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ i.1 + 1 by omega)
    have h3 : (j.1 + 1 : ℝ) ≤ (i.1 : ℝ) + 2 := by exact_mod_cast (show j.1 + 1 ≤ i.1 + 2 by omega)
    simp only [Matrix.one_apply, hij, ↓reduceIte, bridgeCovAux,
      min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2,
      min_eq_right h3, max_eq_left h3]
    field_simp [hT_ne]
    ring

/-- `bridgePrecisionMatrix T` is a right inverse of `bridgeCovMatrix T` for `2 ≤ T`. -/
theorem bridgeCovMatrix_mul_bridgePrecisionMatrix {T : ℕ} (hT : 2 ≤ T) :
    bridgeCovMatrix T * bridgePrecisionMatrix T = 1 :=
  mul_eq_one_comm.mp (bridgePrecisionMatrix_mul_bridgeCovMatrix hT)

/-- The determinant of `bridgePrecisionMatrix T` is a unit for `2 ≤ T`. -/
theorem isUnit_det_bridgePrecisionMatrix {T : ℕ} (hT : 2 ≤ T) :
    IsUnit (bridgePrecisionMatrix T).det :=
  Matrix.isUnit_det_of_right_inverse (bridgePrecisionMatrix_mul_bridgeCovMatrix hT)

/-- The determinant of `bridgeCovMatrix T` is a unit for `2 ≤ T`. -/
theorem isUnit_det_bridgeCovMatrix {T : ℕ} (hT : 2 ≤ T) :
    IsUnit (bridgeCovMatrix T).det :=
  Matrix.isUnit_det_of_left_inverse (bridgePrecisionMatrix_mul_bridgeCovMatrix hT)

/-- The matrix inverse of `bridgeCovMatrix T` is `bridgePrecisionMatrix T` for `2 ≤ T`. -/
theorem bridgeCovMatrix_inv {T : ℕ} (hT : 2 ≤ T) :
    (bridgeCovMatrix T)⁻¹ = bridgePrecisionMatrix T :=
  Matrix.inv_eq_left_inv (bridgePrecisionMatrix_mul_bridgeCovMatrix hT)

/-- The matrix inverse of `bridgePrecisionMatrix T` is `bridgeCovMatrix T` for `2 ≤ T`. -/
theorem bridgePrecisionMatrix_inv {T : ℕ} (hT : 2 ≤ T) :
    (bridgePrecisionMatrix T)⁻¹ = bridgeCovMatrix T :=
  Matrix.inv_eq_right_inv (bridgePrecisionMatrix_mul_bridgeCovMatrix hT)

private def triDiagTwo (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

private lemma triDiagTwo_submatrix_succ_succ (m : ℕ) :
    (triDiagTwo (m + 1)).submatrix Fin.succ Fin.succ = triDiagTwo m := by
  ext a b
  simp only [Matrix.submatrix_apply, triDiagTwo, Fin.succ_inj, Fin.val_succ, add_left_inj]

private lemma det_triDiagTwo : ∀ m : ℕ, (triDiagTwo m).det = (m : ℝ) + 1
  | 0 => by simp
  | 1 => by
    rw [Matrix.det_fin_one]
    simp only [triDiagTwo, ↓reduceIte, Nat.cast_one]
    norm_num
  | k + 2 => by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h00 : triDiagTwo (k + 2) 0 0 = 2 := by simp [triDiagTwo]
    have hsub0 : (triDiagTwo (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
        triDiagTwo (k + 1) := by
      ext a b
      simp [triDiagTwo]
    have h01 : triDiagTwo (k + 2) 0 (0 : Fin (k + 1)).succ = -1 := by
      simp [triDiagTwo]
    let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (triDiagTwo (k + 2)).submatrix Fin.succ (0 : Fin (k + 1)).succ.succAbove
    have hM₁00 : M₁ 0 0 = -1 := by
      have hsa : (0 : Fin (k + 1)).succ.succAbove (0 : Fin (k + 1)) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Fin.castSucc_zero]
      simp [M₁, triDiagTwo]
    have hM₁_col0 : ∀ a : Fin k, M₁ a.succ 0 = 0 := by
      intro a
      have hsa : (0 : Fin (k + 1)).succ.succAbove (0 : Fin (k + 1)) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, Fin.castSucc_zero]
      have hne1 : a.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
      have hne2 : ¬ (a.succ.succ.1 + 1 = 0 ∨ 0 + 1 = a.succ.succ.1) := by
        simp only [Fin.val_succ]; omega
      simp [M₁, triDiagTwo, hne1]
    have hM₁_sub : M₁.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = triDiagTwo k := by
      ext a b
      have hle : (0 : Fin (k + 1)).succ ≤ b.succ.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_zero, Fin.val_castSucc, Fin.val_succ]
        omega
      have hsa : (0 : Fin (k + 1)).succ.succAbove b.succ = b.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ hle
      simp only [M₁, Matrix.submatrix_apply, Fin.succAbove_zero, hsa, triDiagTwo,
        Fin.succ_inj, Fin.val_succ, add_left_inj]
    have hdetM₁ : M₁.det = -((k : ℝ) + 1) := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, hM₁00, hM₁_sub, det_triDiagTwo k,
        hM₁_col0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      ring
    have htail : (∑ x : Fin k,
        (-1 : ℝ) ^ x.succ.succ.1 * triDiagTwo (k + 2) 0 x.succ.succ *
          ((triDiagTwo (k + 2)).submatrix Fin.succ x.succ.succ.succAbove).det) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne1 : (0 : Fin (k + 2)) ≠ x.succ.succ := (Fin.succ_ne_zero _).symm
      have hne2 : ¬ ((0 : Fin (k + 2)).1 + 1 = x.succ.succ.1 ∨
          x.succ.succ.1 + 1 = (0 : Fin (k + 2)).1) := by
        simp only [Fin.val_zero, Fin.val_succ]; omega
      simp [triDiagTwo, hne1]
    change (-1 : ℝ) ^ (0 : Fin (k + 2)).1 * triDiagTwo (k + 2) 0 0 *
        ((triDiagTwo (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det +
      ((-1 : ℝ) ^ (0 : Fin (k + 1)).succ.1 * triDiagTwo (k + 2) 0 (0 : Fin (k + 1)).succ *
        M₁.det + _) = (↑(k + 2) : ℝ) + 1
    rw [h00, hsub0, det_triDiagTwo (k + 1), h01, hdetM₁, htail]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, add_zero]
    push_cast
    ring

/-- The determinant of the `(T - 1) × (T - 1)` Brownian bridge precision matrix is `T` for
`2 ≤ T`. -/
theorem det_bridgePrecisionMatrix {T : ℕ} (hT : 2 ≤ T) :
    (bridgePrecisionMatrix T).det = (T : ℝ) := by
  change (triDiagTwo (T - 1)).det = (T : ℝ)
  rw [det_triDiagTwo (T - 1)]
  have hcast : ((T - 1 : ℕ) : ℝ) + 1 = (T : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  exact hcast

/-- The determinant of the `(T - 1) × (T - 1)` Brownian bridge covariance matrix is `1 / T` for
`2 ≤ T`. -/
theorem det_bridgeCovMatrix {T : ℕ} (hT : 2 ≤ T) :
    (bridgeCovMatrix T).det = 1 / (T : ℝ) := by
  have hmul : (bridgePrecisionMatrix T).det * (bridgeCovMatrix T).det = 1 := by
    rw [← Matrix.det_mul, bridgePrecisionMatrix_mul_bridgeCovMatrix hT, Matrix.det_one]
  rw [det_bridgePrecisionMatrix hT] at hmul
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_one_div_of_mul_eq_one_right hmul

private lemma dotProduct_triDiagTwo_succ_mulVec (m : ℕ) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (triDiagTwo (m + 1) *ᵥ x) =
      x 0 ^ 2 + (∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2) + x (Fin.last m) ^ 2 := by
  have hrow : ∀ i : Fin (m + 1),
      (triDiagTwo (m + 1) *ᵥ x) i =
        2 * x i - (if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 < m then x ⟨i.1 + 1, by omega⟩ else 0) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∀ k : Fin (m + 1),
        triDiagTwo (m + 1) i k * x k =
          (if k = i then 2 * x i else 0) -
            (if k.1 + 1 = i.1 then x k else 0) -
            (if i.1 + 1 = k.1 then x k else 0) := by
      intro k
      simp only [triDiagTwo]
      by_cases hki : k = i
      · subst hki; simp
      · have hik : i ≠ k := Ne.symm hki
        by_cases h1 : k.1 + 1 = i.1
        · have h2 : ¬ (i.1 + 1 = k.1) := by omega
          simp [hki, hik, h1, h2]
        · by_cases h2 : i.1 + 1 = k.1
          · simp [hki, hik, h1, h2]
          · simp [hki, hik, h1, h2]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hpred : (∑ k : Fin (m + 1), if k.1 + 1 = i.1 then x k else 0) =
        if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0 := by
      split_ifs with hi
      · let k₀ : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
        have huniq : ∀ k : Fin (m + 1), k.1 + 1 = i.1 ↔ k = k₀ := fun k ↦ by
          rw [Fin.ext_iff]; dsimp [k₀]; omega
        rw [Finset.sum_eq_single k₀]
        · simp only [(huniq k₀).mpr rfl, ↓reduceIte]
          rfl
        · intro k _ hk; simp [(huniq k).not.mpr hk]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : k.1 + 1 ≠ i.1 := by omega
        simp [hne]
    have hsucc : (∑ k : Fin (m + 1), if i.1 + 1 = k.1 then x k else 0) =
        if h : i.1 < m then x ⟨i.1 + 1, by omega⟩ else 0 := by
      split_ifs with hi
      · let k₁ : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
        have huniq : ∀ k : Fin (m + 1), i.1 + 1 = k.1 ↔ k = k₁ := fun k ↦ by
          rw [Fin.ext_iff]; dsimp [k₁]; omega
        rw [Finset.sum_eq_single k₁]
        · simp only [(huniq k₁).mpr rfl, ↓reduceIte]
        · intro k _ hk; simp [(huniq k).not.mpr hk]
        · intro hk; exact absurd (Finset.mem_univ k₁) hk
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i.1 + 1 ≠ k.1 := by omega
        simp [hne]
    rw [hpred, hsucc]
  rw [dotProduct]
  simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
  have hdiag : (∑ i : Fin (m + 1), x i * (2 * x i)) =
      x 0 ^ 2 + (∑ i : Fin m, x i.succ ^ 2) +
        (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 := by
    have h1 : (∑ i : Fin (m + 1), x i ^ 2) = x 0 ^ 2 + ∑ i : Fin m, x i.succ ^ 2 :=
      Fin.sum_univ_succ fun i ↦ x i ^ 2
    have h2 : (∑ i : Fin (m + 1), x i ^ 2) = (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 :=
      Fin.sum_univ_castSucc fun i ↦ x i ^ 2
    have h2x : (∑ i : Fin (m + 1), x i * (2 * x i)) =
        (∑ i : Fin (m + 1), x i ^ 2) + ∑ i : Fin (m + 1), x i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2x]; linarith
  have hsub1 : (∑ i : Fin (m + 1), x i * if h : 0 < i.1 then x ⟨i.1 - 1, by omega⟩ else 0) =
      ∑ i : Fin m, x i.succ * x i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, add_tsub_cancel_right]
    rfl
  have hsub2 : (∑ i : Fin (m + 1), x i * if h : i.1 < m then x ⟨i.1 + 1, by omega⟩ else 0) =
      ∑ i : Fin m, x i.castSucc * x i.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
    rfl
  rw [hdiag, hsub1, hsub2]
  have hsq : (∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2) =
      (∑ i : Fin m, x i.succ ^ 2) + (∑ i : Fin m, x i.castSucc ^ 2) -
        (∑ i : Fin m, x i.succ * x i.castSucc) - (∑ i : Fin m, x i.castSucc * x i.succ) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Sum-of-squares expansion of the discrete Brownian bridge precision quadratic form for `2 ≤ T`:
`xᵀ (bridgePrecisionMatrix T) x = x_0² + ∑_{i=0}^{T-3} (x_{i+1} - x_i)² + x_{T-2}²`. -/
theorem dotProduct_bridgePrecisionMatrix_mulVec {T : ℕ} (hT : 2 ≤ T) (x : Fin (T - 1) → ℝ) :
    x ⬝ᵥ (bridgePrecisionMatrix T *ᵥ x) =
      x ⟨0, by omega⟩ ^ 2 +
        (∑ i : Fin (T - 2), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 2) +
        x ⟨T - 2, by omega⟩ ^ 2 := by
  let e : Fin ((T - 2) + 1) ≃ Fin (T - 1) := finCongr (by omega)
  let y : Fin ((T - 2) + 1) → ℝ := x ∘ e
  have hquad : x ⬝ᵥ (bridgePrecisionMatrix T *ᵥ x) = y ⬝ᵥ (triDiagTwo ((T - 2) + 1) *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.sum_comp]
    refine congrArg (x (e i) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hij : e i = e j ↔ i = j := e.injective.eq_iff
    have hval : ∀ a : Fin ((T - 2) + 1), (e a).1 = a.1 := fun _ ↦ rfl
    simp only [bridgePrecisionMatrix_apply, triDiagTwo, hij, hval, y, Function.comp_apply]
  rw [hquad, dotProduct_triDiagTwo_succ_mulVec]
  rfl

/-- `bridgePrecisionMatrix T` is positive definite for `2 ≤ T`. -/
theorem bridgePrecisionMatrix_posDef {T : ℕ} (hT : 2 ≤ T) :
    (bridgePrecisionMatrix T).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_bridgePrecisionMatrix T) fun x hx ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ x ⬝ᵥ (bridgePrecisionMatrix T *ᵥ x) := by
    rw [dotProduct_bridgePrecisionMatrix_mulVec hT x]
    positivity
  refine lt_of_le_of_ne' hnonneg fun hzero ↦ hx ?_
  rw [dotProduct_bridgePrecisionMatrix_mulVec hT x] at hzero
  have hsum_nonneg : 0 ≤ ∑ i : Fin (T - 2), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx0_sq : x ⟨0, by omega⟩ ^ 2 = 0 := by
    linarith [sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨T - 2, by omega⟩)]
  have hx0 : x ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp hx0_sq
  have hdiff_sum : (∑ i : Fin (T - 2), (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩) ^ 2) = 0 := by
    linarith [sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨T - 2, by omega⟩)]
  have hstep : ∀ i : Fin (T - 2), x ⟨i.1 + 1, by omega⟩ = x ⟨i.1, by omega⟩ := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hdiff_sum i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hall : ∀ (k : ℕ) (hk : k < T - 1), x ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hx0
    | succ k ih =>
      intro hk
      exact (hstep ⟨k, by omega⟩).trans (ih (by omega))
  ext ⟨k, hk⟩
  exact hall k hk

/-- `bridgeCovMatrix T` is positive definite for `2 ≤ T`. -/
theorem bridgeCovMatrix_posDef {T : ℕ} (hT : 2 ≤ T) :
    (bridgeCovMatrix T).PosDef := by
  rw [← bridgePrecisionMatrix_inv hT]
  exact (bridgePrecisionMatrix_posDef hT).inv

/-- `bridgePrecisionMatrix T` is positive semidefinite for all `T : ℕ`. -/
theorem posSemidef_bridgePrecisionMatrix (T : ℕ) :
    (bridgePrecisionMatrix T).PosSemidef := by
  by_cases hT : 2 ≤ T
  · exact (bridgePrecisionMatrix_posDef hT).posSemidef
  · refine ⟨isHermitian_bridgePrecisionMatrix T, fun x ↦ ?_⟩
    have hx : x = 0 := Finsupp.ext fun i ↦ by have := i.2; omega
    rw [hx]; simp

/-- `bridgeCovMatrix T` is positive semidefinite for all `T : ℕ`. -/
theorem posSemidef_bridgeCovMatrix (T : ℕ) :
    (bridgeCovMatrix T).PosSemidef := by
  by_cases hT : 2 ≤ T
  · exact (bridgeCovMatrix_posDef hT).posSemidef
  · refine ⟨isHermitian_bridgeCovMatrix T, fun x ↦ ?_⟩
    have hx : x = 0 := Finsupp.ext fun i ↦ by have := i.2; omega
    rw [hx]; simp

/-- Every principal submatrix of `bridgeCovMatrix T` indexed by an injective grid selection
`t : Fin k → Fin (T - 1)` is positive definite for `2 ≤ T`. -/
theorem posDef_bridgeCovMatrix_submatrix {T k : ℕ} (hT : 2 ≤ T) {t : Fin k → Fin (T - 1)}
    (ht : Function.Injective t) :
    ((bridgeCovMatrix T).submatrix t t).PosDef :=
  (bridgeCovMatrix_posDef hT).submatrix ht

/-- Every principal submatrix of `bridgeCovMatrix T` indexed by a strictly increasing grid
selection `t : Fin k → Fin (T - 1)` is positive definite for `2 ≤ T`. -/
theorem posDef_bridgeCovMatrix_submatrix_of_strictMono {T k : ℕ} (hT : 2 ≤ T)
    {t : Fin k → Fin (T - 1)} (ht : StrictMono t) :
    ((bridgeCovMatrix T).submatrix t t).PosDef :=
  posDef_bridgeCovMatrix_submatrix hT ht.injective

end InverseDeterminantPosDef

/-! ### Bridge to `brownianBridge` and `IsIndepPreBrownian` -/

section MatrixNormalLaw

/-- On the interior integer grid `{1, ..., T - 1}`, the covariance of `brownianBridge T W` under
any pre-Brownian motion `W` equals `bridgeCovMatrix T`. -/
theorem covariance_brownianBridge_nat_grid {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {T : ℕ} (hT : 2 ≤ T)
    (i j : Fin (T - 1)) :
    cov[brownianBridge T W (i.1 + 1), brownianBridge T W (j.1 + 1); P] =
      bridgeCovMatrix T i j := by
  have hT_pos : (0 : ℝ≥0) < (T : ℝ≥0) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi_le : ((i.1 : ℝ≥0) + 1) ≤ (T : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact_mod_cast (show i.1 + 1 ≤ T by omega)
  have hj_le : ((j.1 : ℝ≥0) + 1) ≤ (T : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact_mod_cast (show j.1 + 1 ≤ T by omega)
  rw [covariance_brownianBridge_of_le hW hT_pos hi_le hj_le]
  push_cast
  simp only [bridgeCovMatrix_apply]
  rcases le_total (i.1 : ℝ) (j.1 : ℝ) with hij | hji
  · have hij1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) + 1 := by linarith
    rw [min_eq_left hij1, max_eq_right hij1]
    field_simp [hT_ne]
  · have hji1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) + 1 := by linarith
    rw [min_eq_right hji1, max_eq_left hji1]
    field_simp [hT_ne]

/-- The `d × (T - 1)` random matrix obtained by sampling `d` independent Brownian bridges
`brownianBridge T (W k)` at the interior integer grid points `1, 2, ..., T - 1`. -/
def indepBrownianBridgeMatrix {Ω : Type*} (T d : ℕ) (W : Fin d → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Matrix (Fin d) (Fin (T - 1)) ℝ :=
  fun k j ↦ brownianBridge T (W k) (j.1 + 1) ω

/-- Definitional unfolding of `indepBrownianBridgeMatrix`. -/
theorem indepBrownianBridgeMatrix_def {Ω : Type*} (T d : ℕ) (W : Fin d → ℝ≥0 → Ω → ℝ) :
    indepBrownianBridgeMatrix T d W =
      fun ω k j ↦ brownianBridge T (W k) (j.1 + 1) ω :=
  rfl

/-- Entrywise evaluation of `indepBrownianBridgeMatrix`. -/
@[simp, grind =]
theorem indepBrownianBridgeMatrix_apply {Ω : Type*} (T d : ℕ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (ω : Ω) (k : Fin d) (j : Fin (T - 1)) :
    indepBrownianBridgeMatrix T d W ω k j = brownianBridge T (W k) (j.1 + 1) ω :=
  rfl

private lemma isGaussianProcess_uncurry_brownianBridge {T d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) :
    IsGaussianProcess
      (fun (p : Fin (T - 1) × Fin d) ω ↦ brownianBridge T (W p.2) (p.1.1 + 1) ω) P := by
  classical
  refine hW.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦ ?_
  by_cases ht : ((p.1.1 : ℝ≥0) + 1) < (T : ℝ≥0)
  · exact ⟨{(p.2, (p.1.1 : ℝ≥0) + 1), (p.2, (T : ℝ≥0))},
      { toFun x := x ⟨(p.2, (p.1.1 : ℝ≥0) + 1), by simp⟩ -
          (((p.1.1 : ℝ≥0) + 1 : ℝ≥0) : ℝ) / ((T : ℝ≥0) : ℝ) * x ⟨(p.2, (T : ℝ≥0)), by simp⟩
        map_add' _ _ := by simp; ring
        map_smul' _ _ := by simp; ring },
      fun ω ↦ by simp [brownianBridge_of_lt ht]⟩
  · exact ⟨∅, 0, fun ω ↦ by simp [brownianBridge_of_ge (le_of_not_gt ht)]⟩

private lemma measurable_brownianBridge_eval (T : ℕ) (t : ℝ≥0) :
    Measurable fun g : ℝ≥0 → ℝ ↦
      if t < (T : ℝ≥0) then g t - (t : ℝ) / ((T : ℝ≥0) : ℝ) * g (T : ℝ≥0) else 0 := by
  by_cases ht : t < (T : ℝ≥0)
  · simp only [ht, ↓reduceIte]
    exact (measurable_pi_apply t).sub (measurable_const.mul (measurable_pi_apply (T : ℝ≥0)))
  · simp only [ht, ↓reduceIte]
    exact measurable_const

/-- Under `IsIndepPreBrownian W P` and `2 ≤ T`, the `d × (T - 1)` matrix of sampled Brownian
bridges has the centered matrix-normal law `matrixNormalMeasure 0 1 (bridgeCovMatrix T)`. -/
theorem hasLaw_indepBrownianBridgeMatrix {T d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T) :
    HasLaw (indepBrownianBridgeMatrix T d W)
      (TauCeti.Probability.matrixNormalMeasure 0 1 (bridgeCovMatrix T)) P := by
  have := hW.isProbabilityMeasure
  let Z : Fin (T - 1) × Fin d → Ω → ℝ :=
    fun p ω ↦ brownianBridge T (W p.2) (p.1.1 + 1) ω
  have hZ : IsGaussianProcess Z P := isGaussianProcess_uncurry_brownianBridge hW
  have haemeas_mat : AEMeasurable (indepBrownianBridgeMatrix T d W) P :=
    .of_eval fun k ↦ .of_eval fun j ↦ hZ.aemeasurable (j, k)
  let L : (Finset.univ → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (T - 1) × Fin d) :=
    { toFun x := WithLp.toLp 2 fun p ↦ x ⟨p, Finset.mem_univ p⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let vecMap : Ω → EuclideanSpace ℝ (Fin (T - 1) × Fin d) :=
    fun ω ↦ WithLp.toLp 2 (indepBrownianBridgeMatrix T d W ω).vec
  have hvec_eq : vecMap = L ∘ (fun ω ↦ Finset.univ.restrict (Z · ω)) := by
    ext ω p
    rfl
  have hgauss_lhs : HasGaussianLaw vecMap P := by
    rw [hvec_eq]
    exact (hZ.hasGaussianLaw Finset.univ).map L
  have := hgauss_lhs.isGaussian_map
  have hcov_pos : (bridgeCovMatrix T).PosSemidef := (bridgeCovMatrix_posDef hT).posSemidef
  have hrhs_map : (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin d) (Fin (T - 1)) ℝ)
        1 (bridgeCovMatrix T)).map
        (fun X ↦ (WithLp.toLp 2 X.vec : EuclideanSpace ℝ (Fin (T - 1) × Fin d))) =
      multivariateGaussian
        (WithLp.toLp 2 (0 : Matrix (Fin d) (Fin (T - 1)) ℝ).vec)
        (bridgeCovMatrix T ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    TauCeti.Probability.map_vec_matrixNormalMeasure 0 Matrix.PosSemidef.one hcov_pos
  have hgauss_eq : P.map vecMap =
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin d) (Fin (T - 1)) ℝ)
        1 (bridgeCovMatrix T)).map
        (fun X ↦ (WithLp.toLp 2 X.vec : EuclideanSpace ℝ (Fin (T - 1) × Fin d))) := by
    rw [hrhs_map]
    apply IsGaussian.ext
    · change ∫ x, id x ∂P.map vecMap = ∫ x, x ∂multivariateGaussian _ _
      rw [integral_id_multivariateGaussian,
        integral_map hgauss_lhs.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq]
      rw [← (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (T - 1) × Fin d ↦ ℝ)).injective.eq_iff,
        ← ContinuousLinearEquiv.integral_comp_comm _ vecMap]
      ext p
      have hfun : (fun x ↦ (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (T - 1) × Fin d ↦ ℝ)) (vecMap x)) = fun x q ↦ Z q x := by
        ext x q; rfl
      rw [hfun, eval_integral fun q ↦ (hZ.hasGaussianLaw_eval q).integrable]
      simpa [Z] using integral_brownianBridge (hW.coord p.2) T (p.1.1 + 1)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis
        (EuclideanSpace.basisFun (Fin (T - 1) × Fin d) ℝ).toBasis fun p q ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov, covariance_map,
        covarianceBilin_multivariateGaussian (hcov_pos.kronecker Matrix.PosSemidef.one)]
      · have hproj : ∀ r : Fin (T - 1) × Fin d,
            ((fun u : EuclideanSpace ℝ (Fin (T - 1) × Fin d) ↦
                ⟪(EuclideanSpace.basisFun (Fin (T - 1) × Fin d) ℝ).toBasis r, u⟫) ∘
              vecMap) = Z r := by
          intro r; ext ω; simp [PiLp.inner_apply, vecMap, Z]
        rw [hproj p, hproj q]
        have hrhs_val :
            ((EuclideanSpace.basisFun (Fin (T - 1) × Fin d) ℝ).toBasis p) ⬝ᵥ
              (bridgeCovMatrix T ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
              ((EuclideanSpace.basisFun (Fin (T - 1) × Fin d) ℝ).toBasis q) =
              bridgeCovMatrix T p.1 q.1 * (1 : Matrix (Fin d) (Fin d) ℝ) p.2 q.2 := by
          simp [dotProduct, Matrix.mulVec, Matrix.kroneckerMap]
        rw [hrhs_val]
        dsimp only [Z]
        by_cases hkk : p.2 = q.2
        · rw [hkk, Matrix.one_apply_eq, mul_one]
          exact covariance_brownianBridge_nat_grid (hW.coord q.2) hT p.1 q.1
        · rw [Matrix.one_apply_ne hkk, mul_zero]
          have hind_proc : IndepFun (fun ω t ↦ W p.2 t ω) (fun ω t ↦ W q.2 t ω) P :=
            hW.iIndepFun.indepFun hkk
          have heq1 : (fun ω ↦ brownianBridge T (W p.2) (p.1.1 + 1) ω) =
              (fun g : ℝ≥0 → ℝ ↦
                if ((p.1.1 : ℝ≥0) + 1) < (T : ℝ≥0) then
                  g ((p.1.1 : ℝ≥0) + 1) -
                    (((p.1.1 : ℝ≥0) + 1 : ℝ≥0) : ℝ) / ((T : ℝ≥0) : ℝ) * g (T : ℝ≥0)
                else 0) ∘ (fun ω t ↦ W p.2 t ω) := by
            ext ω; simp [brownianBridge_def]
          have heq2 : (fun ω ↦ brownianBridge T (W q.2) (q.1.1 + 1) ω) =
              (fun g : ℝ≥0 → ℝ ↦
                if ((q.1.1 : ℝ≥0) + 1) < (T : ℝ≥0) then
                  g ((q.1.1 : ℝ≥0) + 1) -
                    (((q.1.1 : ℝ≥0) + 1 : ℝ≥0) : ℝ) / ((T : ℝ≥0) : ℝ) * g (T : ℝ≥0)
                else 0) ∘ (fun ω t ↦ W q.2 t ω) := by
            ext ω; simp [brownianBridge_def]
          have hind_Z : IndepFun (fun ω ↦ brownianBridge T (W p.2) (p.1.1 + 1) ω)
              (fun ω ↦ brownianBridge T (W q.2) (q.1.1 + 1) ω) P := by
            rw [heq1, heq2]
            exact hind_proc.comp (measurable_brownianBridge_eval T _)
              (measurable_brownianBridge_eval T _)
          exact hind_Z.covariance_eq_zero
            (memLp_brownianBridge (hW.coord p.2) T _ (by simp))
            (memLp_brownianBridge (hW.coord q.2) T _ (by simp))
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact hgauss_lhs.aemeasurable
      · exact IsGaussian.hasGaussianLaw_id.memLp_two
  refine ⟨haemeas_mat, ?_⟩
  apply (TauCeti.matrixVecMeasurableEquiv (m := Fin d) (n := Fin (T - 1))
    (α := ℝ) 2).map_measurableEquiv_injective
  have hvec_fn : ⇑(TauCeti.matrixVecMeasurableEquiv (m := Fin d) (n := Fin (T - 1)) (α := ℝ) 2) =
      fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
        (WithLp.toLp 2 X.vec : EuclideanSpace ℝ (Fin (T - 1) × Fin d)) :=
    funext fun X ↦ TauCeti.matrixVecMeasurableEquiv_apply 2 X
  rw [hvec_fn, AEMeasurable.map_map_of_aemeasurable (by fun_prop) haemeas_mat]
  exact hgauss_eq

/-- Under `IsIndepPreBrownian W P` and `2 ≤ T`, the affine matrix transformation
`M + A * indepBrownianBridgeMatrix T d W` has matrix-normal law
`matrixNormalMeasure M (A * Aᵀ) (bridgeCovMatrix T)`. -/
theorem hasLaw_affine_indepBrownianBridgeMatrix {T d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (hT : 2 ≤ T)
    (M : Matrix (Fin d) (Fin (T - 1)) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    HasLaw (fun ω ↦ M + A * indepBrownianBridgeMatrix T d W ω)
      (TauCeti.Probability.matrixNormalMeasure M (A * Aᵀ) (bridgeCovMatrix T)) P := by
  let f : Matrix (Fin d) (Fin (T - 1)) ℝ → Matrix (Fin d) (Fin (T - 1)) ℝ :=
    fun X ↦ A * X * (1 : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) + M
  have hf_meas : Measurable f := by
    change Measurable fun X : Matrix (Fin d) (Fin (T - 1)) ℝ ↦
      A * X * (1 : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) + M
    fun_prop
  have hlaw_f : HasLaw f
      (TauCeti.Probability.matrixNormalMeasure M (A * Aᵀ) (bridgeCovMatrix T))
      (TauCeti.Probability.matrixNormalMeasure 0 1 (bridgeCovMatrix T)) := by
    refine ⟨hf_meas.aemeasurable, ?_⟩
    rw [TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one
      (bridgeCovMatrix_posDef hT).posSemidef A
      (1 : Matrix (Fin (T - 1)) (Fin (T - 1)) ℝ) M]
    simp
  have hcomp := hlaw_f.fun_comp (hasLaw_indepBrownianBridgeMatrix hW hT)
  have heq : (fun ω ↦ f (indepBrownianBridgeMatrix T d W ω)) =
      fun ω ↦ M + A * indepBrownianBridgeMatrix T d W ω := by
    ext ω i j
    simp [f, add_comm]
  rwa [heq] at hcomp

end MatrixNormalLaw

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Explicit `2 × 2` discrete Brownian bridge covariance matrix at `T = 3`. -/
theorem bridgeCovMatrix_three :
    bridgeCovMatrix 3 = !![(2 : ℝ) / 3, 1 / 3; 1 / 3, 2 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bridgeCovMatrix_apply]

/-- Explicit `2 × 2` discrete Brownian bridge precision matrix at `T = 3`. -/
theorem bridgePrecisionMatrix_three :
    bridgePrecisionMatrix 3 = !![(2 : ℝ), -1; -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bridgePrecisionMatrix_apply]

/-- Explicit inverse of `bridgeCovMatrix 3`. -/
theorem bridgeCovMatrix_three_inv :
    (bridgeCovMatrix 3)⁻¹ = !![(2 : ℝ), -1; -1, 2] := by
  rw [bridgeCovMatrix_inv (by omega), bridgePrecisionMatrix_three]

/-- Exact determinant `3` of `bridgePrecisionMatrix 3`. -/
theorem det_bridgePrecisionMatrix_three :
    (bridgePrecisionMatrix 3).det = 3 := by
  simpa using det_bridgePrecisionMatrix (T := 3) (by omega)

/-- Exact determinant `1 / 3` of `bridgeCovMatrix 3`. -/
theorem det_bridgeCovMatrix_three :
    (bridgeCovMatrix 3).det = 1 / 3 := by
  simpa using det_bridgeCovMatrix (T := 3) (by omega)

/-- Positive witness on `[Nontrivial]` canonical Wiener path space: two independent glued Wiener
processes sampled on `{1, 2}` for `T = 3` have the matrix-normal law
`matrixNormalMeasure 0 1 (bridgeCovMatrix 3)`. -/
theorem hasLaw_indepBrownianBridgeMatrix_piGluedWiener :
    HasLaw (indepBrownianBridgeMatrix 3 2 (piGluedWienerProcess (Fin 2)))
      (TauCeti.Probability.matrixNormalMeasure 0 1 (bridgeCovMatrix 3))
      (piGluedWienerMeasure (Fin 2)) :=
  hasLaw_indepBrownianBridgeMatrix (isIndepPreBrownian_piGluedWienerProcess (Fin 2)) (by omega)

/-- Negative witness: repeating a grid index (`t = ![0, 0]`) yields a singular principal submatrix
of `bridgeCovMatrix 3` that is not positive definite. -/
theorem not_posDef_bridgeCovMatrix_three_dup :
    ¬ ((bridgeCovMatrix 3).submatrix
      (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))).PosDef := by
  intro hpos
  let x : Fin 2 → ℝ := ![1, -1]
  have hx : x ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [x] at h00
  have hlt := hpos.dotProduct_mulVec_pos hx
  rw [star_trivial] at hlt
  have hzero : x ⬝ᵥ (((bridgeCovMatrix 3).submatrix
      (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))) *ᵥ x) = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, bridgeCovMatrix_apply, x]
  linarith

/-- Combined domain-authentic positive and negative witnesses for `bridgeCovMatrix 3`,
`bridgePrecisionMatrix 3`, canonical Wiener-space matrix-normal sampling, and duplicate-index
failure of positive definiteness. -/
theorem discreteBridge_positive_and_negative_witnesses :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      bridgeCovMatrix 3 = !![(2 : ℝ) / 3, 1 / 3; 1 / 3, 2 / 3] ∧
      (bridgeCovMatrix 3)⁻¹ = !![(2 : ℝ), -1; -1, 2] ∧
      (bridgeCovMatrix 3).det = 1 / 3 ∧
      HasLaw (indepBrownianBridgeMatrix 3 2 (piGluedWienerProcess (Fin 2)))
        (TauCeti.Probability.matrixNormalMeasure 0 1 (bridgeCovMatrix 3))
        (piGluedWienerMeasure (Fin 2)) ∧
      ¬ ((bridgeCovMatrix 3).submatrix
        (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (0 : Fin 2))).PosDef :=
  ⟨inferInstance, bridgeCovMatrix_three, bridgeCovMatrix_three_inv, det_bridgeCovMatrix_three,
    hasLaw_indepBrownianBridgeMatrix_piGluedWiener, not_posDef_bridgeCovMatrix_three_dup⟩

end Witnesses

end ProbabilityTheory
