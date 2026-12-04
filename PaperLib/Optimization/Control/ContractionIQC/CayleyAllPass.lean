module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Real Cayley & Householder Parameterizations and Dynamic All-Pass State-Space Systems

Unconstrained Cayley and Householder orthogonal matrix parameterizations in `PaperLib.Matrix`
together with discrete-time dynamic orthogonal (all-pass) state-space systems in
`PaperLib.Optimization`:

- **Real Cayley transform (`PaperLib.Matrix.cayleySkew`, `PaperLib.Matrix.cayleyOrthogonal`)**:
  skew-symmetric part `Zᵀ - Z`, quadratic-form vanishing `v ⬝ᵥ (cayleySkew Z *ᵥ v) = 0`,
  invertibility of `I - cayleySkew Z` and `I + cayleySkew Z`, commutativity of
  `(I + cayleySkew Z)` with `(I - cayleySkew Z)⁻¹`, orthogonality
  `cayleyOrthogonal Z ∈ Matrix.orthogonalGroup (Fin m) ℝ`, and positive determinant
  `(cayleyOrthogonal Z).det = 1` via continuity and the Intermediate Value Theorem along
  `t ↦ det (I - t • cayleySkew Z)`.
- **Householder reflections (`PaperLib.Matrix.householderMatrix`)**: rank-one symmetric orthogonal
  reflections `I - 2 • vecMulVec z z` for unit vectors `z ⬝ᵥ z = 1`, determinant `-1` via
  rank-one determinant expansion, and orientation-reversing products
  `cayleyOrthogonal Z * householderMatrix z` covering the determinant-`-1` component of `O(m)`.
- **Dynamic orthogonal state-space systems (`PaperLib.Optimization.OrthogonalLayer`)**: Euclidean
  action `PaperLib.Optimization.matAct`, affine orthogonal layers `(A, B, C, D, bx, by_)` with
  `fromBlocks A B C D ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin m) ℝ`, unconstrained Cayley and
  Householder layer constructors (`OrthogonalLayer.ofCayley`,
  `OrthogonalLayer.ofCayleyHouseholder`), state and output rollouts (`OrthogonalLayer.stateSeq`,
  `OrthogonalLayer.outputSeq`), step and finite-horizon incremental energy conservation
  (`OrthogonalLayer.step_energy_eq`, `OrthogonalLayer.sum_norm_sq_output_add_state`), truncated
  `ℓ²` 1-Lipschitzness (`OrthogonalLayer.truncNorm_output_sub_le`), anti-causal reverse-time
  state/input reconstruction (`OrthogonalLayer.antiCausal_step`), frequency-domain all-pass
  transfer identities (`OrthogonalLayer.transfer_allPass`), real DC orthogonality
  (`OrthogonalLayer.dcTransfer_mem_orthogonalGroup`), and explicit unit-delay and `2 × 2` Cayley
  witnesses (`PaperLib.Optimization.unitDelayOrthogonalLayer`,
  `PaperLib.Optimization.exampleCayleyOrthogonal`).

## Main declarations

- `PaperLib.Matrix.cayleySkew`, `PaperLib.Matrix.cayleySkew_transpose`,
  `PaperLib.Matrix.dotProduct_cayleySkew_mulVec_self`,
  `PaperLib.Matrix.isUnit_one_sub_cayleySkew`, `PaperLib.Matrix.isUnit_one_add_cayleySkew`,
  `PaperLib.Matrix.commute_one_add_one_sub_inv_cayleySkew`, `PaperLib.Matrix.cayleyOrthogonal`,
  `PaperLib.Matrix.cayleyOrthogonal_mem_orthogonalGroup`,
  `PaperLib.Matrix.det_one_sub_cayleySkew_pos`, `PaperLib.Matrix.det_cayleyOrthogonal_eq_one`,
  `PaperLib.Matrix.cayleyOrthogonal_mem_specialOrthogonalGroup`.
- `PaperLib.Matrix.householderMatrix`, `PaperLib.Matrix.householderMatrix_transpose`,
  `PaperLib.Matrix.householderMatrix_mul_self`,
  `PaperLib.Matrix.householderMatrix_mem_orthogonalGroup`, `PaperLib.Matrix.det_householderMatrix`,
  `PaperLib.Matrix.det_cayleyOrthogonal_mul_householderMatrix`.
- `PaperLib.Optimization.matAct`, `PaperLib.Optimization.matAct_add`,
  `PaperLib.Optimization.matAct_sub`, `PaperLib.Optimization.matAct_smul`,
  `PaperLib.Optimization.inner_matAct_left`, `PaperLib.Optimization.matAct_mul`,
  `PaperLib.Optimization.norm_sq_matAct_add_sq_of_orthogonal`.
- `PaperLib.Optimization.OrthogonalLayer`,
  `PaperLib.Optimization.OrthogonalLayer.ofOrthogonalMatrix`,
  `PaperLib.Optimization.OrthogonalLayer.ofCayley`,
  `PaperLib.Optimization.OrthogonalLayer.ofCayleyHouseholder`,
  `PaperLib.Optimization.OrthogonalLayer.stateSeq`,
  `PaperLib.Optimization.OrthogonalLayer.outputSeq`,
  `PaperLib.Optimization.OrthogonalLayer.step_energy_eq`,
  `PaperLib.Optimization.OrthogonalLayer.sum_norm_sq_output_add_state`,
  `PaperLib.Optimization.OrthogonalLayer.truncNorm_output_sub_le`,
  `PaperLib.Optimization.OrthogonalLayer.antiCausal_step_eq`,
  `PaperLib.Optimization.OrthogonalLayer.antiCausal_step`,
  `PaperLib.Optimization.OrthogonalLayer.transfer`,
  `PaperLib.Optimization.OrthogonalLayer.transfer_allPass`,
  `PaperLib.Optimization.OrthogonalLayer.conjTranspose_transfer_mul_transfer`,
  `PaperLib.Optimization.OrthogonalLayer.dcTransfer`,
  `PaperLib.Optimization.OrthogonalLayer.dcTransfer_mem_orthogonalGroup`,
  `PaperLib.Optimization.unitDelayOrthogonalLayer`,
  `PaperLib.Optimization.exampleCayleyOrthogonal`,
  `PaperLib.Optimization.exampleCayleyOrthogonalLayer`,
  `PaperLib.Optimization.exampleHouseholderOrthogonal`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Real Matrix Cayley Transform -/

section RealCayley

/-- Skew-symmetric part `Zᵀ - Z` of a square real matrix `Z`. -/
def cayleySkew {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Zᵀ - Z

/-- Definitional expansion of `PaperLib.Matrix.cayleySkew`. -/
theorem cayleySkew_def {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleySkew Z = Zᵀ - Z := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.cayleySkew`. -/
@[simp, grind =]
theorem cayleySkew_apply {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    cayleySkew Z i j = Z j i - Z i j := by rfl

/-- The skew-symmetric part of the zero matrix vanishes. -/
@[simp]
theorem cayleySkew_zero {m : ℕ} :
    cayleySkew (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  ext i j
  simp

/-- Scalar multiplication commutes with `PaperLib.Matrix.cayleySkew`. -/
@[simp]
theorem cayleySkew_smul {m : ℕ} (t : ℝ) (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleySkew (t • Z) = t • cayleySkew Z := by
  ext i j
  simp
  ring

/-- The skew-symmetric part satisfies `(cayleySkew Z)ᵀ = -cayleySkew Z`. -/
@[simp]
theorem cayleySkew_transpose {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    (cayleySkew Z)ᵀ = -cayleySkew Z := by
  ext i j
  simp

/-- Quadratic form of a skew-symmetric part vanishes identically: `v ⬝ᵥ (cayleySkew Z *ᵥ v) = 0`. -/
@[simp]
theorem dotProduct_cayleySkew_mulVec_self {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    dotProduct v (cayleySkew Z *ᵥ v) = 0 := by
  have h : dotProduct v (cayleySkew Z *ᵥ v) = -dotProduct v (cayleySkew Z *ᵥ v) := by
    calc
      dotProduct v (cayleySkew Z *ᵥ v)
          = dotProduct v ((cayleySkew Z)ᵀ *ᵥ v) :=
              (dotProduct_transpose_mulVec (cayleySkew Z) v v).symm
      _ = dotProduct v ((-cayleySkew Z) *ᵥ v) := by rw [cayleySkew_transpose]
      _ = -dotProduct v (cayleySkew Z *ᵥ v) := by
            rw [neg_mulVec, dotProduct_neg]
  linarith

/-- Quadratic form of `1 - cayleySkew Z` agrees with the Euclidean squared norm `v ⬝ᵥ v`. -/
theorem dotProduct_one_sub_cayleySkew_mulVec_self {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    dotProduct v ((1 - cayleySkew Z) *ᵥ v) = dotProduct v v := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_cayleySkew_mulVec_self, sub_zero]

/-- For any real matrix `Z`, `1 - cayleySkew Z` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_cayleySkew {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (1 - cayleySkew Z) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hv : (1 - cayleySkew Z) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  have hdot : dotProduct (x - y) (x - y) = 0 := by
    rw [← dotProduct_one_sub_cayleySkew_mulVec_self Z (x - y), hv, dotProduct_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- Transpose identity `(1 - cayleySkew Z)ᵀ = 1 + cayleySkew Z`. -/
theorem one_sub_cayleySkew_transpose {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    (1 - cayleySkew Z)ᵀ = 1 + cayleySkew Z := by
  rw [transpose_sub, transpose_one, cayleySkew_transpose, sub_neg_eq_add]

/-- For any real matrix `Z`, `1 + cayleySkew Z` is invertible (`IsUnit`). -/
theorem isUnit_one_add_cayleySkew {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    IsUnit (1 + cayleySkew Z) := by
  rw [← one_sub_cayleySkew_transpose, Matrix.isUnit_transpose]
  exact isUnit_one_sub_cayleySkew Z

/-- `1 + cayleySkew Z` commutes with `(1 - cayleySkew Z)⁻¹`. -/
theorem commute_one_add_one_sub_inv_cayleySkew {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    Commute (1 + cayleySkew Z) (1 - cayleySkew Z)⁻¹ := by
  set S := cayleySkew Z
  have hdet : IsUnit (1 - S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_cayleySkew Z)
  have hL : (1 - S)⁻¹ * (1 - S) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR : (1 - S) * (1 - S)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcomm : (1 + S) * (1 - S) = (1 - S) * (1 + S) := by noncomm_ring
  change (1 + S) * (1 - S)⁻¹ = (1 - S)⁻¹ * (1 + S)
  calc
    (1 + S) * (1 - S)⁻¹
        = ((1 - S)⁻¹ * (1 - S)) * ((1 + S) * (1 - S)⁻¹) := by
            rw [hL, Matrix.one_mul]
    _ = (1 - S)⁻¹ * ((1 - S) * (1 + S)) * (1 - S)⁻¹ := by
            simp only [Matrix.mul_assoc]
    _ = (1 - S)⁻¹ * ((1 + S) * (1 - S)) * (1 - S)⁻¹ := by
            rw [hcomm]
    _ = (1 - S)⁻¹ * (1 + S) * ((1 - S) * (1 - S)⁻¹) := by
            simp only [Matrix.mul_assoc]
    _ = (1 - S)⁻¹ * (1 + S) := by
            rw [hR, Matrix.mul_one]

/-- Real matrix Cayley orthogonal transform `(1 + cayleySkew Z) * (1 - cayleySkew Z)⁻¹`. -/
noncomputable def cayleyOrthogonal {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 + cayleySkew Z) * (1 - cayleySkew Z)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.cayleyOrthogonal`. -/
theorem cayleyOrthogonal_def {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleyOrthogonal Z = (1 + cayleySkew Z) * (1 - cayleySkew Z)⁻¹ := by rfl

/-- The Cayley transform of the zero matrix is the identity matrix. -/
@[simp]
theorem cayleyOrthogonal_zero {m : ℕ} :
    cayleyOrthogonal (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [cayleyOrthogonal_def]

private lemma transpose_one_sub_cayleySkew_inv {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    ((1 - cayleySkew Z)⁻¹)ᵀ = (1 + cayleySkew Z)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, one_sub_cayleySkew_transpose]

/-- Left orthogonality identity `(cayleyOrthogonal Z)ᵀ * cayleyOrthogonal Z = 1`. -/
@[simp]
theorem transpose_mul_cayleyOrthogonal {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    (cayleyOrthogonal Z)ᵀ * cayleyOrthogonal Z = 1 := by
  set S := cayleySkew Z
  have hAdet : IsUnit (1 + S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_cayleySkew Z)
  have hBdet : IsUnit (1 - S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_cayleySkew Z)
  have hAT : (1 + S)ᵀ = 1 - S := by
    rw [← one_sub_cayleySkew_transpose, Matrix.transpose_transpose]
  calc
    ((1 + S) * (1 - S)⁻¹)ᵀ * ((1 + S) * (1 - S)⁻¹)
        = (((1 - S)⁻¹)ᵀ * (1 + S)ᵀ) * ((1 + S) * (1 - S)⁻¹) := by
            rw [Matrix.transpose_mul]
    _ = ((1 + S)⁻¹ * (1 - S)) * ((1 - S)⁻¹ * (1 + S)) := by
            rw [transpose_one_sub_cayleySkew_inv, hAT, commute_one_add_one_sub_inv_cayleySkew]
    _ = (1 + S)⁻¹ * ((1 - S) * (1 - S)⁻¹) * (1 + S) := by
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hAdet]

/-- Right orthogonality identity `cayleyOrthogonal Z * (cayleyOrthogonal Z)ᵀ = 1`. -/
@[simp]
theorem cayleyOrthogonal_mul_transpose {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleyOrthogonal Z * (cayleyOrthogonal Z)ᵀ = 1 := by
  set S := cayleySkew Z
  have hAdet : IsUnit (1 + S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_cayleySkew Z)
  have hBdet : IsUnit (1 - S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_cayleySkew Z)
  have hAT : (1 + S)ᵀ = 1 - S := by
    rw [← one_sub_cayleySkew_transpose, Matrix.transpose_transpose]
  calc
    ((1 + S) * (1 - S)⁻¹) * ((1 + S) * (1 - S)⁻¹)ᵀ
        = ((1 + S) * (1 - S)⁻¹) * (((1 - S)⁻¹)ᵀ * (1 + S)ᵀ) := by
            rw [Matrix.transpose_mul]
    _ = ((1 - S)⁻¹ * (1 + S)) * ((1 + S)⁻¹ * (1 - S)) := by
            rw [commute_one_add_one_sub_inv_cayleySkew, transpose_one_sub_cayleySkew_inv, hAT]
    _ = (1 - S)⁻¹ * ((1 + S) * (1 + S)⁻¹) * (1 - S) := by
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hBdet]

/-- Every real Cayley transform lies in `Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem cayleyOrthogonal_mem_orthogonalGroup {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleyOrthogonal Z ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).mpr (cayleyOrthogonal_mul_transpose Z)

/-- Along the straight-line homotopy `t ↦ 1 - t • cayleySkew Z`, the determinant never vanishes. -/
theorem det_one_sub_smul_cayleySkew_ne_zero {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (1 - t • cayleySkew Z).det ≠ 0 := by
  rw [← cayleySkew_smul]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_cayleySkew (t • Z))).ne_zero

/-- The denominator `1 - cayleySkew Z` of the real Cayley transform has strictly positive
determinant. -/
theorem det_one_sub_cayleySkew_pos {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    0 < (1 - cayleySkew Z).det := by
  let f : ℝ → ℝ := fun t => (1 - t • cayleySkew Z).det
  have hf_cont : Continuous f := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hf0 : f 0 = 1 := by
    simp [f]
  have hf1 : f 1 = (1 - cayleySkew Z).det := by
    simp [f]
  by_contra! hle
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1.symm ▸ hle, by linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
  exact det_one_sub_smul_cayleySkew_ne_zero Z t (by simpa [f] using ht)

/-- Every real Cayley transform has determinant `+1`. -/
@[simp]
theorem det_cayleyOrthogonal_eq_one {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    (cayleyOrthogonal Z).det = 1 := by
  have hpos : 0 < (1 - cayleySkew Z).det := det_one_sub_cayleySkew_pos Z
  have hnum : (1 + cayleySkew Z).det = (1 - cayleySkew Z).det := by
    rw [← one_sub_cayleySkew_transpose, Matrix.det_transpose]
  rw [cayleyOrthogonal_def, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hnum]
  exact mul_inv_cancel₀ hpos.ne'

/-- Every real Cayley transform lies in `Matrix.specialOrthogonalGroup (Fin m) ℝ`. -/
theorem cayleyOrthogonal_mem_specialOrthogonalGroup {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    cayleyOrthogonal Z ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ :=
  ⟨cayleyOrthogonal_mem_orthogonalGroup Z, det_cayleyOrthogonal_eq_one Z⟩

end RealCayley

/-! ### 2. Real Householder Reflections -/

section Householder

/-- Real Householder reflection matrix `I - 2 z zᵀ` associated with a vector `z : Fin m → ℝ`. -/
def householderMatrix {m : ℕ} (z : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec z z

/-- Definitional expansion of `PaperLib.Matrix.householderMatrix`. -/
theorem householderMatrix_def {m : ℕ} (z : Fin m → ℝ) :
    householderMatrix z = 1 - (2 : ℝ) • Matrix.vecMulVec z z := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.householderMatrix`. -/
@[simp, grind =]
theorem householderMatrix_apply {m : ℕ} (z : Fin m → ℝ) (i j : Fin m) :
    householderMatrix z i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j - 2 * z i * z j := by
  simp only [householderMatrix_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- The Householder matrix of the zero vector is the identity matrix. -/
@[simp]
theorem householderMatrix_zero {m : ℕ} :
    householderMatrix (0 : Fin m → ℝ) = 1 := by
  simp [householderMatrix_def]

/-- Every real Householder matrix is symmetric: `(householderMatrix z)ᵀ = householderMatrix z`. -/
@[simp]
theorem householderMatrix_transpose {m : ℕ} (z : Fin m → ℝ) :
    (householderMatrix z)ᵀ = householderMatrix z := by
  simp only [householderMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- For a unit vector `dotProduct z z = 1`, `householderMatrix z` is an involution. -/
theorem householderMatrix_mul_self {m : ℕ} {z : Fin m → ℝ} (hz : dotProduct z z = 1) :
    householderMatrix z * householderMatrix z = 1 := by
  have hvec : (2 : ℝ) • Matrix.vecMulVec z z = Matrix.vecMulVec ((2 : ℝ) • z) z := by
    rw [Matrix.smul_vecMulVec]
  have hdot : dotProduct z ((2 : ℝ) • z) = 1 + 1 := by
    rw [dotProduct_smul, hz, smul_eq_mul]
    ring
  rw [householderMatrix_def, hvec, TauCeti.one_sub_vecMulVec_mul_self (1 : ℝ) hdot]
  simp

/-- For a unit vector `dotProduct z z = 1`, `householderMatrix z` is orthogonal. -/
theorem householderMatrix_mem_orthogonalGroup {m : ℕ} {z : Fin m → ℝ}
    (hz : dotProduct z z = 1) :
    householderMatrix z ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, householderMatrix_transpose, householderMatrix_mul_self hz]

/-- For a unit vector `dotProduct z z = 1`, `(householderMatrix z).det = -1`. -/
theorem det_householderMatrix {m : ℕ} {z : Fin m → ℝ} (hz : dotProduct z z = 1) :
    (householderMatrix z).det = -1 := by
  have hvec : (2 : ℝ) • Matrix.vecMulVec z z = Matrix.vecMulVec ((2 : ℝ) • z) z := by
    rw [Matrix.smul_vecMulVec]
  rw [householderMatrix_def, hvec, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, hz, smul_eq_mul]
  ring

/-- Multiplying a real Cayley transform by a unit-vector Householder reflection gives an orthogonal
matrix. -/
theorem cayleyOrthogonal_mul_householderMatrix_mem_orthogonalGroup {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℝ) {z : Fin m → ℝ} (hz : dotProduct z z = 1) :
    cayleyOrthogonal Z * householderMatrix z ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  Submonoid.mul_mem _
    (cayleyOrthogonal_mem_orthogonalGroup Z) (householderMatrix_mem_orthogonalGroup hz)

/-- Multiplying a real Cayley transform by a unit-vector Householder reflection has determinant
`-1`. -/
theorem det_cayleyOrthogonal_mul_householderMatrix {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ)
    {z : Fin m → ℝ} (hz : dotProduct z z = 1) :
    (cayleyOrthogonal Z * householderMatrix z).det = -1 := by
  rw [Matrix.det_mul, det_cayleyOrthogonal_eq_one, det_householderMatrix hz, one_mul]

end Householder

end PaperLib.Matrix

namespace PaperLib.Optimization

open _root_.Matrix
open scoped InnerProductSpace

/-! ### 3. Euclidean Matrix Action and Dynamic Orthogonal Layers -/

section MatAct

/-- Action of a real `p × q` matrix `M` on `EuclideanSpace ℝ (Fin q)`. -/
def matAct {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (M *ᵥ x)

/-- Definitional expansion of `PaperLib.Optimization.matAct`. -/
theorem matAct_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matAct M x = WithLp.toLp 2 (M *ᵥ x) := by rfl

/-- Coordinate evaluation of `PaperLib.Optimization.matAct`. -/
@[simp, grind =]
theorem matAct_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    matAct M x i = (M *ᵥ x) i := by rfl

/-- `matAct M` maps `0` to `0`. -/
@[simp]
theorem matAct_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matAct M 0 = 0 := by
  ext i
  simp

/-- Action of the zero matrix vanishes identically. -/
@[simp]
theorem zero_matAct {p q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    matAct (0 : Matrix (Fin p) (Fin q) ℝ) x = 0 := by
  ext i
  simp

/-- Action of the identity matrix is the identity map. -/
@[simp]
theorem one_matAct {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    matAct (1 : Matrix (Fin p) (Fin p) ℝ) x = x := by
  ext i
  simp

/-- `matAct M` distributes over vector addition. -/
@[simp]
theorem matAct_add {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matAct M (x + y) = matAct M x + matAct M y := by
  ext i
  simp [mulVec_add]

/-- `matAct M` distributes over vector subtraction. -/
@[simp]
theorem matAct_sub {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matAct M (x - y) = matAct M x - matAct M y := by
  ext i
  simp [mulVec_sub]

/-- `matAct M` commutes with negation. -/
@[simp]
theorem matAct_neg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matAct M (-x) = -matAct M x := by
  ext i
  simp [mulVec_neg]

/-- `matAct M` commutes with real scalar multiplication. -/
@[simp]
theorem matAct_smul {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matAct M (c • x) = c • matAct M x := by
  ext i
  simp [mulVec_smul]

/-- Adjoint identity `⟪matAct M x, y⟫_ℝ = ⟪x, matAct Mᵀ y⟫_ℝ`. -/
@[simp]
theorem inner_matAct_left {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪matAct M x, y⟫_ℝ = ⟪x, matAct Mᵀ y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matAct_def]
  rw [← dotProduct_transpose_mulVec, dotProduct_comm]

/-- Composition of matrix actions corresponds to matrix multiplication. -/
@[simp]
theorem matAct_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    matAct (M * N) x = matAct M (matAct N x) := by
  ext i
  simp [matAct_def, mulVec_mulVec]

/-- Sum of actions of two matrices equals the action of their sum. -/
theorem add_matAct {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matAct M x + matAct N x = matAct (M + N) x := by
  ext i
  simp [add_mulVec]

private lemma norm_sq_euclideanSpace {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ^ 2 = dotProduct (WithLp.ofLp v) (WithLp.ofLp v) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Block-orthogonal energy preservation: whenever `fromBlocks A B C D` is orthogonal,
`‖matAct A x + matAct B u‖² + ‖matAct C x + matAct D u‖² = ‖x‖² + ‖u‖²`. -/
@[simp]
theorem norm_sq_matAct_add_sq_of_orthogonal {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Matrix.fromBlocks A B C D ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ‖matAct A x + matAct B u‖ ^ 2 + ‖matAct C x + matAct D u‖ ^ 2 = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
  calc
    ‖matAct A x + matAct B u‖ ^ 2 + ‖matAct C x + matAct D u‖ ^ 2
        = (A *ᵥ x + B *ᵥ u) ⬝ᵥ (A *ᵥ x + B *ᵥ u) +
            (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) := by
            simp only [norm_sq_euclideanSpace, WithLp.ofLp_add, matAct_def]
    _ = Sum.elim (A *ᵥ x + B *ᵥ u) (C *ᵥ x + D *ᵥ u) ⬝ᵥ
            Sum.elim (A *ᵥ x + B *ᵥ u) (C *ᵥ x + D *ᵥ u) :=
            (sumElim_dotProduct_sumElim _ _ _ _).symm
    _ = (Matrix.fromBlocks A B C D *ᵥ Sum.elim x u) ⬝ᵥ
            (Matrix.fromBlocks A B C D *ᵥ Sum.elim x u) := by
            simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    _ = Sum.elim x u ⬝ᵥ Sum.elim x u := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
              (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.one_mulVec]
    _ = ‖x‖ ^ 2 + ‖u‖ ^ 2 := by
            rw [sumElim_dotProduct_sumElim]
            simp only [norm_sq_euclideanSpace]

end MatAct

/-! ### 4. Discrete-Time Dynamic Orthogonal (All-Pass) State-Space Layers -/

/-- Discrete-time affine state-space system `(A, B, C, D, bx, by_)` whose joint state-input to
next-state-output linear map `fromBlocks A B C D` belongs to
`Matrix.orthogonalGroup (Fin n ⊕ Fin m) ℝ`. -/
@[ext]
structure OrthogonalLayer (n m : ℕ) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input-to-state matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State-to-output matrix `C ∈ ℝ^{m × n}`. -/
  C : Matrix (Fin m) (Fin n) ℝ
  /-- Direct feedthrough matrix `D ∈ ℝ^{m × m}`. -/
  D : Matrix (Fin m) (Fin m) ℝ
  /-- State affine bias `bx ∈ ℝ^n`. -/
  bx : EuclideanSpace ℝ (Fin n)
  /-- Output affine bias `by_ ∈ ℝ^m`. -/
  by_ : EuclideanSpace ℝ (Fin m)
  /-- Joint orthogonality of the block system matrix `fromBlocks A B C D`. -/
  orth : Matrix.fromBlocks A B C D ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin m) ℝ

namespace OrthogonalLayer

section BlockIdentities

variable {n m : ℕ} (L : OrthogonalLayer n m)

private lemma fromBlocks_transpose_mul_self :
    Matrix.fromBlocks L.Aᵀ L.Cᵀ L.Bᵀ L.Dᵀ * Matrix.fromBlocks L.A L.B L.C L.D =
      Matrix.fromBlocks 1 0 0 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp L.orth
  rw [Matrix.fromBlocks_transpose] at h
  simpa [Matrix.fromBlocks_one] using h

private lemma fromBlocks_mul_transpose_self :
    Matrix.fromBlocks L.A L.B L.C L.D * Matrix.fromBlocks L.Aᵀ L.Cᵀ L.Bᵀ L.Dᵀ =
      Matrix.fromBlocks 1 0 0 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp L.orth
  rw [Matrix.fromBlocks_transpose] at h
  simpa [Matrix.fromBlocks_one] using h

private lemma block_eq_from_fromBlocks {R : Type*} {p q : Type*}
    {A₁ A₂ : Matrix p p R} {B₁ B₂ : Matrix p q R}
    {C₁ C₂ : Matrix q p R} {D₁ D₂ : Matrix q q R}
    (h : Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · exact congrFun₂ h (Sum.inl i) (Sum.inl j)
  · exact congrFun₂ h (Sum.inl i) (Sum.inr j)
  · exact congrFun₂ h (Sum.inr i) (Sum.inl j)
  · exact congrFun₂ h (Sum.inr i) (Sum.inr j)

/-- Column-orthogonality block identity `Aᵀ A + Cᵀ C = I`. -/
theorem transpose_A_mul_A_add_transpose_C_mul_C :
    L.Aᵀ * L.A + L.Cᵀ * L.C = 1 := by
  have h := L.fromBlocks_transpose_mul_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).1

/-- Column-orthogonality block identity `Aᵀ B + Cᵀ D = 0`. -/
theorem transpose_A_mul_B_add_transpose_C_mul_D :
    L.Aᵀ * L.B + L.Cᵀ * L.D = 0 := by
  have h := L.fromBlocks_transpose_mul_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.1

/-- Column-orthogonality block identity `Bᵀ A + Dᵀ C = 0`. -/
theorem transpose_B_mul_A_add_transpose_D_mul_C :
    L.Bᵀ * L.A + L.Dᵀ * L.C = 0 := by
  have h := L.fromBlocks_transpose_mul_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.2.1

/-- Column-orthogonality block identity `Bᵀ B + Dᵀ D = I`. -/
theorem transpose_B_mul_B_add_transpose_D_mul_D :
    L.Bᵀ * L.B + L.Dᵀ * L.D = 1 := by
  have h := L.fromBlocks_transpose_mul_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.2.2

/-- Row-orthogonality block identity `A Aᵀ + B Bᵀ = I`. -/
theorem A_mul_transpose_A_add_B_mul_transpose_B :
    L.A * L.Aᵀ + L.B * L.Bᵀ = 1 := by
  have h := L.fromBlocks_mul_transpose_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).1

/-- Row-orthogonality block identity `A Cᵀ + B Dᵀ = 0`. -/
theorem A_mul_transpose_C_add_B_mul_transpose_D :
    L.A * L.Cᵀ + L.B * L.Dᵀ = 0 := by
  have h := L.fromBlocks_mul_transpose_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.1

/-- Row-orthogonality block identity `C Aᵀ + D Bᵀ = 0`. -/
theorem C_mul_transpose_A_add_D_mul_transpose_B :
    L.C * L.Aᵀ + L.D * L.Bᵀ = 0 := by
  have h := L.fromBlocks_mul_transpose_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.2.1

/-- Row-orthogonality block identity `C Cᵀ + D Dᵀ = I`. -/
theorem C_mul_transpose_C_add_D_mul_transpose_D :
    L.C * L.Cᵀ + L.D * L.Dᵀ = 1 := by
  have h := L.fromBlocks_mul_transpose_self
  rw [Matrix.fromBlocks_multiply] at h
  exact (block_eq_from_fromBlocks h).2.2.2

end BlockIdentities

section Constructors

/-- Construct an `OrthogonalLayer n m` from any `(n + m) × (n + m)` orthogonal matrix `Q` by
partitioning along `finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)`. -/
def ofOrthogonalMatrix {n m : ℕ} (Q : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + m)) ℝ)
    (bx : EuclideanSpace ℝ (Fin n)) (by_ : EuclideanSpace ℝ (Fin m)) :
    OrthogonalLayer n m :=
  let Q' := Q.submatrix finSumFinEquiv finSumFinEquiv
  { A := Q'.toBlocks₁₁
    B := Q'.toBlocks₁₂
    C := Q'.toBlocks₂₁
    D := Q'.toBlocks₂₂
    bx := bx
    by_ := by_
    orth := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_toBlocks]
      change Q' * Q'ᵀ = 1
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        (Matrix.mem_orthogonalGroup_iff _ _).mp hQ, Matrix.submatrix_one_equiv] }

/-- Unconstrained Cayley parameterization of `OrthogonalLayer n m`: every real
`(n + m) × (n + m)` parameter matrix `Z` defines a valid `OrthogonalLayer n m`. -/
noncomputable def ofCayley {n m : ℕ} (Z : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (bx : EuclideanSpace ℝ (Fin n)) (by_ : EuclideanSpace ℝ (Fin m)) :
    OrthogonalLayer n m :=
  ofOrthogonalMatrix (PaperLib.Matrix.cayleyOrthogonal Z)
    (PaperLib.Matrix.cayleyOrthogonal_mem_orthogonalGroup Z) bx by_

/-- Unconstrained Cayley–Householder parameterization of `OrthogonalLayer n m` covering the
determinant-`-1` orthogonal component via a unit vector `dotProduct z z = 1`. -/
noncomputable def ofCayleyHouseholder {n m : ℕ} (Z : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    {z : Fin (n + m) → ℝ} (hz : dotProduct z z = 1)
    (bx : EuclideanSpace ℝ (Fin n)) (by_ : EuclideanSpace ℝ (Fin m)) :
    OrthogonalLayer n m :=
  ofOrthogonalMatrix (PaperLib.Matrix.cayleyOrthogonal Z * PaperLib.Matrix.householderMatrix z)
    (PaperLib.Matrix.cayleyOrthogonal_mul_householderMatrix_mem_orthogonalGroup Z hz) bx by_

end Constructors

/-! ### 5. State/Output Rollouts, Energy Conservation, and 1-Lipschitzness -/

section RolloutEnergy

/-- Discrete-time state trajectory `x_{t+1} = A x_t + B u_t + bx` of an `OrthogonalLayer`. -/
def stateSeq {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => matAct L.A (L.stateSeq x₀ u t) + matAct L.B (u t) + L.bx

/-- Initial state of `OrthogonalLayer.stateSeq`. -/
@[simp, grind =]
theorem stateSeq_zero {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    L.stateSeq x₀ u 0 = x₀ := by rfl

/-- One-step recurrence of `OrthogonalLayer.stateSeq`. -/
@[simp, grind =]
theorem stateSeq_succ {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    L.stateSeq x₀ u (t + 1) = matAct L.A (L.stateSeq x₀ u t) + matAct L.B (u t) + L.bx := by rfl

/-- Discrete-time output trajectory `y_t = C x_t + D u_t + by_` of an `OrthogonalLayer`. -/
def outputSeq {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  matAct L.C (L.stateSeq x₀ u t) + matAct L.D (u t) + L.by_

/-- Evaluation of `OrthogonalLayer.outputSeq`. -/
@[simp, grind =]
theorem outputSeq_apply {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    L.outputSeq x₀ u t = matAct L.C (L.stateSeq x₀ u t) + matAct L.D (u t) + L.by_ := by rfl

/-- Stepwise incremental energy identity:
`‖x'_{t+1} - x_{t+1}‖² - ‖x'_t - x_t‖² = ‖u'_t - u_t‖² - ‖y'_t - y_t‖²`. -/
theorem step_energy_eq {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (u u' : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    ‖L.stateSeq x₀' u' (t + 1) - L.stateSeq x₀ u (t + 1)‖ ^ 2 -
        ‖L.stateSeq x₀' u' t - L.stateSeq x₀ u t‖ ^ 2 =
      ‖u' t - u t‖ ^ 2 - ‖L.outputSeq x₀' u' t - L.outputSeq x₀ u t‖ ^ 2 := by
  have hx : L.stateSeq x₀' u' (t + 1) - L.stateSeq x₀ u (t + 1) =
      matAct L.A (L.stateSeq x₀' u' t - L.stateSeq x₀ u t) + matAct L.B (u' t - u t) := by
    simp only [stateSeq_succ, matAct_sub]
    abel
  have hy : L.outputSeq x₀' u' t - L.outputSeq x₀ u t =
      matAct L.C (L.stateSeq x₀' u' t - L.stateSeq x₀ u t) + matAct L.D (u' t - u t) := by
    simp only [outputSeq_apply, matAct_sub]
    abel
  have horth := norm_sq_matAct_add_sq_of_orthogonal L.orth
    (L.stateSeq x₀' u' t - L.stateSeq x₀ u t) (u' t - u t)
  rw [← hx, ← hy] at horth
  linarith

/-- Finite-horizon incremental energy conservation over `t ∈ {0, ..., T}`:
`∑_{t=0}^T ‖y'_t - y_t‖² + ‖x'_{T+1} - x_{T+1}‖² = ∑_{t=0}^T ‖u'_t - u_t‖² + ‖x'_0 - x_0‖²`. -/
theorem sum_norm_sq_output_add_state {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (u u' : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), ‖L.outputSeq x₀' u' t - L.outputSeq x₀ u t‖ ^ 2) +
        ‖L.stateSeq x₀' u' (T + 1) - L.stateSeq x₀ u (T + 1)‖ ^ 2 =
      (∑ t ∈ Finset.range (T + 1), ‖u' t - u t‖ ^ 2) + ‖x₀' - x₀‖ ^ 2 := by
  induction T with
  | zero =>
    have hstep := L.step_energy_eq x₀ x₀' u u' 0
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, stateSeq_zero] at hstep ⊢
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ (k + 1)]
    have hstep := L.step_energy_eq x₀ x₀' u u' (k + 1)
    linarith

/-- Truncated `ℓ²`-norm 1-Lipschitzness of an `OrthogonalLayer` starting from a common initial
state `x₀`:
`√(∑_{t=0}^T ‖y'_t - y_t‖²) ≤ √(∑_{t=0}^T ‖u'_t - u_t‖²)`. -/
theorem truncNorm_output_sub_le {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u u' : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖L.outputSeq x₀ u' t - L.outputSeq x₀ u t‖ ^ 2) ≤
      Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖u' t - u t‖ ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  have hcons := L.sum_norm_sq_output_add_state x₀ x₀ u u' T
  have hx0 : ‖x₀ - x₀‖ ^ 2 = 0 := by simp
  have hxT : 0 ≤ ‖L.stateSeq x₀ u' (T + 1) - L.stateSeq x₀ u (T + 1)‖ ^ 2 := sq_nonneg _
  linarith

end RolloutEnergy

/-! ### 6. Anti-Causal Reverse-Time Reconstruction -/

section AntiCausal

/-- Single-step anti-causal inversion: if `xNext = A x + B u + bx` and `y = C x + D u + by_`,
then `x = Aᵀ (xNext - bx) + Cᵀ (y - by_)` and `u = Bᵀ (xNext - bx) + Dᵀ (y - by_)`. -/
theorem antiCausal_step_eq {n m : ℕ} (L : OrthogonalLayer n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (xNext : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (hx : xNext = matAct L.A x + matAct L.B u + L.bx)
    (hy : y = matAct L.C x + matAct L.D u + L.by_) :
    x = matAct L.Aᵀ (xNext - L.bx) + matAct L.Cᵀ (y - L.by_) ∧
      u = matAct L.Bᵀ (xNext - L.bx) + matAct L.Dᵀ (y - L.by_) := by
  have hx' : xNext - L.bx = matAct L.A x + matAct L.B u := sub_eq_of_eq_add hx
  have hy' : y - L.by_ = matAct L.C x + matAct L.D u := sub_eq_of_eq_add hy
  refine ⟨?_, ?_⟩
  · rw [hx', hy']
    simp only [matAct_add, ← matAct_mul]
    calc
      x = matAct 1 x + matAct 0 u := by simp
      _ = matAct (L.Aᵀ * L.A + L.Cᵀ * L.C) x + matAct (L.Aᵀ * L.B + L.Cᵀ * L.D) u := by
            rw [L.transpose_A_mul_A_add_transpose_C_mul_C,
              L.transpose_A_mul_B_add_transpose_C_mul_D]
      _ = (matAct (L.Aᵀ * L.A) x + matAct (L.Aᵀ * L.B) u) +
            (matAct (L.Cᵀ * L.C) x + matAct (L.Cᵀ * L.D) u) := by
            simp only [← add_matAct]
            abel
  · rw [hx', hy']
    simp only [matAct_add, ← matAct_mul]
    calc
      u = matAct 0 x + matAct 1 u := by simp
      _ = matAct (L.Bᵀ * L.A + L.Dᵀ * L.C) x + matAct (L.Bᵀ * L.B + L.Dᵀ * L.D) u := by
            rw [L.transpose_B_mul_A_add_transpose_D_mul_C,
              L.transpose_B_mul_B_add_transpose_D_mul_D]
      _ = (matAct (L.Bᵀ * L.A) x + matAct (L.Bᵀ * L.B) u) +
            (matAct (L.Dᵀ * L.C) x + matAct (L.Dᵀ * L.D) u) := by
            simp only [← add_matAct]
            abel

/-- Anti-causal reverse-time state and input reconstruction along any trajectory of an
`OrthogonalLayer`:
`x_t = Aᵀ (x_{t+1} - bx) + Cᵀ (y_t - by_)` and `u_t = Bᵀ (x_{t+1} - bx) + Dᵀ (y_t - by_)`. -/
theorem antiCausal_step {n m : ℕ} (L : OrthogonalLayer n m)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    L.stateSeq x₀ u t =
        matAct L.Aᵀ (L.stateSeq x₀ u (t + 1) - L.bx) +
          matAct L.Cᵀ (L.outputSeq x₀ u t - L.by_) ∧
      u t =
        matAct L.Bᵀ (L.stateSeq x₀ u (t + 1) - L.bx) +
          matAct L.Dᵀ (L.outputSeq x₀ u t - L.by_) :=
  L.antiCausal_step_eq (L.stateSeq x₀ u t) (u t)
    (L.stateSeq x₀ u (t + 1)) (L.outputSeq x₀ u t) rfl rfl

end AntiCausal

/-! ### 7. Frequency-Domain All-Pass Transfer Identity and Real DC Orthogonality -/

section TransferAllPass

/-- Complex frequency-domain transfer matrix `G(w) = C (w I - A)⁻¹ B + D` of an
`OrthogonalLayer`. -/
noncomputable def transfer {n m : ℕ} (L : OrthogonalLayer n m) (w : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  L.C.map Complex.ofReal *
      (w • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)⁻¹ *
      L.B.map Complex.ofReal +
    L.D.map Complex.ofReal

/-- Definitional expansion of `OrthogonalLayer.transfer`. -/
theorem transfer_def {n m : ℕ} (L : OrthogonalLayer n m) (w : ℂ) :
    L.transfer w =
      L.C.map Complex.ofReal *
          (w • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)⁻¹ *
          L.B.map Complex.ofReal +
        L.D.map Complex.ofReal := by rfl

/-- Real DC (steady-state `w = 1`) transfer matrix `C (I - A)⁻¹ B + D` of an
`OrthogonalLayer`. -/
noncomputable def dcTransfer {n m : ℕ} (L : OrthogonalLayer n m) :
    Matrix (Fin m) (Fin m) ℝ :=
  L.C * (1 - L.A)⁻¹ * L.B + L.D

/-- Definitional expansion of `OrthogonalLayer.dcTransfer`. -/
theorem dcTransfer_def {n m : ℕ} (L : OrthogonalLayer n m) :
    L.dcTransfer = L.C * (1 - L.A)⁻¹ * L.B + L.D := by rfl

private lemma resolvent_orth_cancel {n : ℕ} {R : Type*} [CommRing R]
    (A P₁ P₂ R₁ S₂ : Matrix (Fin n) (Fin n) R) (z w : R) (hzw : z * w = 1)
    (hP₁ : P₁ = z • (1 : Matrix (Fin n) (Fin n) R) - A)
    (hP₂ : P₂ = w • (1 : Matrix (Fin n) (Fin n) R) - Aᵀ)
    (hR₁ : P₁ * R₁ = 1) (hS₂ : S₂ * P₂ = 1) :
    S₂ * (1 - Aᵀ * A) * R₁ - S₂ * Aᵀ - A * R₁ - 1 = 0 := by
  have hA : A = z • (1 : Matrix (Fin n) (Fin n) R) - P₁ := by rw [hP₁]; abel
  have hAT : Aᵀ = w • (1 : Matrix (Fin n) (Fin n) R) - P₂ := by rw [hP₂]; abel
  have hmid : (1 : Matrix (Fin n) (Fin n) R) - Aᵀ * A =
      w • P₁ + z • P₂ - P₂ * P₁ := by
    calc
      (1 : Matrix (Fin n) (Fin n) R) - Aᵀ * A
          = 1 - (w • 1 - P₂) * (z • 1 - P₁) := by
              conv_lhs => rhs; lhs; rw [hAT]
              conv_lhs => rhs; rhs; rw [hA]
      _ = 1 - ((w * z) • (1 : Matrix (Fin n) (Fin n) R) - w • P₁ - z • P₂ + P₂ * P₁) := by
              simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
                Matrix.mul_one, smul_smul]
              rw [mul_comm z w]
              abel
      _ = w • P₁ + z • P₂ - P₂ * P₁ := by
              rw [mul_comm w z, hzw, one_smul]
              abel
  have h1 : S₂ * (1 - Aᵀ * A) * R₁ = w • S₂ + z • R₁ - 1 := by
    rw [hmid]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [Matrix.mul_assoc S₂ P₁ R₁, hR₁, Matrix.mul_one,
      hS₂, Matrix.one_mul, ← Matrix.mul_assoc S₂ P₂ P₁, hS₂, Matrix.one_mul, hR₁]
  have h2 : S₂ * Aᵀ = w • S₂ - 1 := by
    rw [hAT, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hS₂]
  have h3 : A * R₁ = z • R₁ - 1 := by
    rw [hA, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hR₁]
  rw [h1, h2, h3]
  abel

private lemma block_orth_transfer_mul_eq_one {n m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin m) (Fin m) R)
    (hCC : Aᵀ * A + Cᵀ * C = 1) (hCD : Aᵀ * B + Cᵀ * D = 0)
    (hDC : Bᵀ * A + Dᵀ * C = 0) (hDD : Bᵀ * B + Dᵀ * D = 1)
    (R₁ R₂ : Matrix (Fin n) (Fin n) R) (z w : R) (hzw : z * w = 1)
    (hR₁ : (z • (1 : Matrix (Fin n) (Fin n) R) - A) * R₁ = 1)
    (hR₂ : (w • (1 : Matrix (Fin n) (Fin n) R) - A) * R₂ = 1) :
    (C * R₂ * B + D)ᵀ * (C * R₁ * B + D) = 1 := by
  have hS₂ : R₂ᵀ * (w • (1 : Matrix (Fin n) (Fin n) R) - Aᵀ) = 1 := by
    have hT := congrArg Matrix.transpose hR₂
    simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one] using hT
  have hcan := resolvent_orth_cancel A (z • 1 - A) (w • 1 - Aᵀ) R₁ R₂ᵀ z w hzw rfl rfl hR₁ hS₂
  have hCC' : Cᵀ * C = 1 - Aᵀ * A := eq_sub_of_add_eq' hCC
  have hCD' : Cᵀ * D = -(Aᵀ * B) := eq_neg_of_add_eq_zero_right hCD
  have hDC' : Dᵀ * C = -(Bᵀ * A) := eq_neg_of_add_eq_zero_right hDC
  have hDD' : Dᵀ * D = 1 - Bᵀ * B := eq_sub_of_add_eq' hDD
  have hexp : (C * R₂ * B + D)ᵀ * (C * R₁ * B + D) =
      1 + Bᵀ * (R₂ᵀ * (1 - Aᵀ * A) * R₁ - R₂ᵀ * Aᵀ - A * R₁ - 1) * B := by
    calc
      (C * R₂ * B + D)ᵀ * (C * R₁ * B + D)
          = Bᵀ * R₂ᵀ * (Cᵀ * C) * R₁ * B + Bᵀ * R₂ᵀ * (Cᵀ * D) +
              (Dᵀ * C) * R₁ * B + Dᵀ * D := by
              simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
                Matrix.mul_add, Matrix.mul_assoc]
              abel
      _ = Bᵀ * R₂ᵀ * (1 - Aᵀ * A) * R₁ * B + Bᵀ * R₂ᵀ * (-(Aᵀ * B)) +
              (-(Bᵀ * A)) * R₁ * B + (1 - Bᵀ * B) := by
              rw [hCC', hCD', hDC', hDD']
      _ = 1 + Bᵀ * (R₂ᵀ * (1 - Aᵀ * A) * R₁ - R₂ᵀ * Aᵀ - A * R₁ - 1) * B := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_one, Matrix.mul_assoc]
              abel
  rw [hexp, hcan, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private lemma map_ofReal_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_block_identities {n m : ℕ} (L : OrthogonalLayer n m) :
    let Ac := L.A.map Complex.ofReal
    let Bc := L.B.map Complex.ofReal
    let Cc := L.C.map Complex.ofReal
    let Dc := L.D.map Complex.ofReal
    (Acᵀ * Ac + Ccᵀ * Cc = 1 ∧ Acᵀ * Bc + Ccᵀ * Dc = 0 ∧
      Bcᵀ * Ac + Dcᵀ * Cc = 0 ∧ Bcᵀ * Bc + Dcᵀ * Dc = 1) ∧
    (Ac * Acᵀ + Bc * Bcᵀ = 1 ∧ Ac * Ccᵀ + Bc * Dcᵀ = 0 ∧
      Cc * Acᵀ + Dc * Bcᵀ = 0 ∧ Cc * Ccᵀ + Dc * Dcᵀ = 1) := by
  have hmap : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      (M.map Complex.ofReal)ᵀ = Mᵀ.map Complex.ofReal := fun _ => rfl
  have hadd : ∀ {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ),
      (M + N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by
    intro p q M N; ext i j; simp
  have hone : ∀ {p : ℕ}, (1 : Matrix (Fin p) (Fin p) ℝ).map Complex.ofReal = 1 := by
    intro p; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hzero : ∀ {p q : ℕ}, (0 : Matrix (Fin p) (Fin q) ℝ).map Complex.ofReal = 0 := by
    intro p q; ext _ _; simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hone] using
      congrArg (Matrix.map · Complex.ofReal) L.transpose_A_mul_A_add_transpose_C_mul_C
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hzero] using
      congrArg (Matrix.map · Complex.ofReal) L.transpose_A_mul_B_add_transpose_C_mul_D
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hzero] using
      congrArg (Matrix.map · Complex.ofReal) L.transpose_B_mul_A_add_transpose_D_mul_C
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hone] using
      congrArg (Matrix.map · Complex.ofReal) L.transpose_B_mul_B_add_transpose_D_mul_D
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hone] using
      congrArg (Matrix.map · Complex.ofReal) L.A_mul_transpose_A_add_B_mul_transpose_B
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hzero] using
      congrArg (Matrix.map · Complex.ofReal) L.A_mul_transpose_C_add_B_mul_transpose_D
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hzero] using
      congrArg (Matrix.map · Complex.ofReal) L.C_mul_transpose_A_add_D_mul_transpose_B
  · simpa only [hmap, ← map_ofReal_mul, ← hadd, hone] using
      congrArg (Matrix.map · Complex.ofReal) L.C_mul_transpose_C_add_D_mul_transpose_D

/-- Frequency-domain all-pass transfer identity: for any nonzero `z : ℂ` such that
`z • I - A` and `z⁻¹ • I - A` are invertible, the complex transfer matrix
`G(w) = C (w I - A)⁻¹ B + D` satisfies `G(z⁻¹)ᵀ G(z) = I` and `G(z) G(z⁻¹)ᵀ = I`. -/
theorem transfer_allPass {n m : ℕ} (L : OrthogonalLayer n m) {z : ℂ}
    (hz : z ≠ 0)
    (hz₁ : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal))
    (hz₂ : IsUnit (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)) :
    (L.transfer z⁻¹)ᵀ * L.transfer z = 1 ∧ L.transfer z * (L.transfer z⁻¹)ᵀ = 1 := by
  set Ac := L.A.map Complex.ofReal
  set Bc := L.B.map Complex.ofReal
  set Cc := L.C.map Complex.ofReal
  set Dc := L.D.map Complex.ofReal
  set R₁ := (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Ac)⁻¹
  set R₂ := (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - Ac)⁻¹
  have hR₁ : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Ac) * R₁ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz₁)
  have hR₂ : (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - Ac) * R₂ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hz₂)
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4⟩⟩ := map_ofReal_block_identities L
  refine ⟨?_, ?_⟩
  · exact block_orth_transfer_mul_eq_one Ac Bc Cc Dc h1 h2 h3 h4 R₁ R₂ z z⁻¹
      (mul_inv_cancel₀ hz) hR₁ hR₂
  · have hR₁T : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Acᵀ) * R₁ᵀ = 1 := by
      have hL := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hz₁)
      have hT := congrArg Matrix.transpose hL
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one] using hT
    have hR₂T : (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - Acᵀ) * R₂ᵀ = 1 := by
      have hL := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hz₂)
      have hT := congrArg Matrix.transpose hL
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one] using hT
    have hswap : (Cc * R₁ * Bc + Dc) * (Cc * R₂ * Bc + Dc)ᵀ =
        (Bcᵀ * R₁ᵀ * Ccᵀ + Dcᵀ)ᵀ * (Bcᵀ * R₂ᵀ * Ccᵀ + Dcᵀ) := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    rw [transfer_def, transfer_def, hswap]
    exact block_orth_transfer_mul_eq_one Acᵀ Ccᵀ Bcᵀ Dcᵀ
      (by simpa using g1) (by simpa using g2) (by simpa using g3) (by simpa using g4)
      R₂ᵀ R₁ᵀ z⁻¹ z (inv_mul_cancel₀ hz) hR₂T hR₁T

/-- Unitary transfer identity on the complex unit circle `‖z‖ = 1`: when `z • I - A` is
invertible and `‖z‖ = 1`, `(L.transfer z)ᴴ * L.transfer z = 1`. -/
theorem conjTranspose_transfer_mul_transfer {n m : ℕ} (L : OrthogonalLayer n m) {z : ℂ}
    (hzNorm : ‖z‖ = 1)
    (hz₁ : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)) :
    (L.transfer z)ᴴ * L.transfer z = 1 := by
  have hz_ne : z ≠ 0 := fun h => by simp [h] at hzNorm
  have hzinv : star z = z⁻¹ := by
    have hmul : z * star z = 1 := by
      change z * starRingEnd ℂ z = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hzNorm, one_pow, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hstar_map : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
      (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ := fun M => by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hconj_mat : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)ᴴ =
      (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)ᵀ := by
    ext i j
    by_cases hij : j = i <;> simp [Matrix.conjTranspose_apply, hzinv, hij]
  have hconj : (L.transfer z)ᴴ = (L.transfer z⁻¹)ᵀ := by
    have hR : ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)⁻¹)ᴴ =
        (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal)⁻¹ᵀ := by
      rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv, hconj_mat]
    simp only [transfer_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.transpose_add, Matrix.transpose_mul, hstar_map, hR, Matrix.mul_assoc]
  have hz₂ : IsUnit (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - L.A.map Complex.ofReal) := by
    rw [← Matrix.isUnit_transpose, ← hconj_mat, Matrix.isUnit_conjTranspose]
    exact hz₁
  rw [hconj]
  exact (L.transfer_allPass hz_ne hz₁ hz₂).1

/-- Real DC orthogonality: whenever `I - A` is invertible, the steady-state transfer matrix
`L.dcTransfer = C (I - A)⁻¹ B + D` lies in `Matrix.orthogonalGroup (Fin m) ℝ`. -/
theorem dcTransfer_mem_orthogonalGroup {n m : ℕ} (L : OrthogonalLayer n m)
    (hA : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) - L.A)) :
    L.dcTransfer ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hR : ((1 : Matrix (Fin n) (Fin n) ℝ) - L.A) * (1 - L.A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)
  rw [dcTransfer_def]
  exact block_orth_transfer_mul_eq_one L.A L.B L.C L.D
    L.transpose_A_mul_A_add_transpose_C_mul_C
    L.transpose_A_mul_B_add_transpose_C_mul_D
    L.transpose_B_mul_A_add_transpose_D_mul_C
    L.transpose_B_mul_B_add_transpose_D_mul_D
    (1 - L.A)⁻¹ (1 - L.A)⁻¹ (1 : ℝ) (1 : ℝ) (mul_one 1)
    (by simpa using hR) (by simpa using hR)

end TransferAllPass

end OrthogonalLayer

/-! ### 8. Concrete Benchmark Witnesses -/

section Witnesses

/-- Concrete `Fin 1` unit-delay dynamic orthogonal system (`A = 0, B = 1, C = 1, D = 0, bx = 0,
by_ = 0`), implementing `x_{t+1} = u_t` and `y_t = x_t`. -/
def unitDelayOrthogonalLayer : OrthogonalLayer 1 1 where
  A := 0
  B := 1
  C := 1
  D := 0
  bx := 0
  by_ := 0
  orth := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]

/-- State update of `unitDelayOrthogonalLayer` equals the previous input: `x_{t+1} = u_t`. -/
theorem unitDelayOrthogonalLayer_stateSeq_succ (x₀ : EuclideanSpace ℝ (Fin 1))
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    unitDelayOrthogonalLayer.stateSeq x₀ u (t + 1) = u t := by
  simp [unitDelayOrthogonalLayer]

/-- Initial output of `unitDelayOrthogonalLayer` equals the initial state `x₀`. -/
theorem unitDelayOrthogonalLayer_outputSeq_zero (x₀ : EuclideanSpace ℝ (Fin 1))
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    unitDelayOrthogonalLayer.outputSeq x₀ u 0 = x₀ := by
  simp [unitDelayOrthogonalLayer]

/-- Output of `unitDelayOrthogonalLayer` at time `t + 1` is the delayed input `u t`. -/
theorem unitDelayOrthogonalLayer_outputSeq_succ (x₀ : EuclideanSpace ℝ (Fin 1))
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    unitDelayOrthogonalLayer.outputSeq x₀ u (t + 1) = u t := by
  simp [unitDelayOrthogonalLayer]

/-- Steady-state DC transfer of `unitDelayOrthogonalLayer` is the `1 × 1` identity. -/
@[simp]
theorem unitDelayOrthogonalLayer_dcTransfer :
    unitDelayOrthogonalLayer.dcTransfer = 1 := by
  simp [OrthogonalLayer.dcTransfer_def, unitDelayOrthogonalLayer]

/-- Frequency-domain transfer function of `unitDelayOrthogonalLayer` at `w ≠ 0` is `w⁻¹ • 1`. -/
theorem unitDelayOrthogonalLayer_transfer {w : ℂ} (hw : w ≠ 0) :
    unitDelayOrthogonalLayer.transfer w = w⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hinv : (w • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = w⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hw, one_smul]
  simp [OrthogonalLayer.transfer_def, unitDelayOrthogonalLayer, hinv]

/-- Concrete `2 × 2` real Cayley orthogonal witness generated by
`Z = Matrix.of ![![0, 2], ![0, 0]]`, yielding the rational special orthogonal rotation matrix
`Matrix.of ![![-(3 / 5), -(4 / 5)], ![4 / 5, -(3 / 5)]]`. -/
noncomputable def exampleCayleyOrthogonal : Matrix (Fin 2) (Fin 2) ℝ :=
  PaperLib.Matrix.cayleyOrthogonal (Matrix.of ![![(0 : ℝ), 2], ![0, 0]])

/-- Explicit entrywise rational form of `exampleCayleyOrthogonal`. -/
theorem exampleCayleyOrthogonal_eq :
    exampleCayleyOrthogonal =
      Matrix.of ![![-(3 / 5 : ℝ), -(4 / 5 : ℝ)], ![(4 / 5 : ℝ), -(3 / 5 : ℝ)]] := by
  set Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 2], ![0, 0]]
  have hinv : (1 - PaperLib.Matrix.cayleySkew Z)⁻¹ =
      Matrix.of ![![(1 / 5 : ℝ), -(2 / 5 : ℝ)], ![(2 / 5 : ℝ), (1 / 5 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [exampleCayleyOrthogonal, PaperLib.Matrix.cayleyOrthogonal_def, hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `exampleCayleyOrthogonal` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exampleCayleyOrthogonal_mem_orthogonalGroup :
    exampleCayleyOrthogonal ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  PaperLib.Matrix.cayleyOrthogonal_mem_orthogonalGroup _

/-- `exampleCayleyOrthogonal` has determinant `+1`. -/
theorem det_exampleCayleyOrthogonal :
    exampleCayleyOrthogonal.det = 1 :=
  PaperLib.Matrix.det_cayleyOrthogonal_eq_one _

/-- Concrete `OrthogonalLayer 1 1` induced by `exampleCayleyOrthogonal` with zero biases. -/
noncomputable def exampleCayleyOrthogonalLayer : OrthogonalLayer 1 1 :=
  OrthogonalLayer.ofOrthogonalMatrix exampleCayleyOrthogonal
    exampleCayleyOrthogonal_mem_orthogonalGroup 0 0

/-- Steady-state DC transfer of `exampleCayleyOrthogonalLayer` equals `-1 ∈ O(1)`. -/
theorem exampleCayleyOrthogonalLayer_dcTransfer :
    exampleCayleyOrthogonalLayer.dcTransfer = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hA : exampleCayleyOrthogonalLayer.A = Matrix.of (fun _ _ ↦ -(3 / 5 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    change exampleCayleyOrthogonal
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0))
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0)) = -(3 / 5 : ℝ)
    rw [exampleCayleyOrthogonal_eq]; norm_num
  have hB : exampleCayleyOrthogonalLayer.B = Matrix.of (fun _ _ ↦ -(4 / 5 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    change exampleCayleyOrthogonal
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0))
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0)) = -(4 / 5 : ℝ)
    rw [exampleCayleyOrthogonal_eq]; norm_num
  have hC : exampleCayleyOrthogonalLayer.C = Matrix.of (fun _ _ ↦ (4 / 5 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    change exampleCayleyOrthogonal
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0))
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0)) = (4 / 5 : ℝ)
    rw [exampleCayleyOrthogonal_eq]; norm_num
  have hD : exampleCayleyOrthogonalLayer.D = Matrix.of (fun _ _ ↦ -(3 / 5 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    change exampleCayleyOrthogonal
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0))
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0)) = -(3 / 5 : ℝ)
    rw [exampleCayleyOrthogonal_eq]; norm_num
  have hinv : (1 - exampleCayleyOrthogonalLayer.A)⁻¹ = Matrix.of (fun _ _ ↦ (5 / 8 : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  rw [OrthogonalLayer.dcTransfer_def, hinv, hB, hC, hD]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply]
  norm_num

/-- Concrete `2 × 2` real Householder reflection witness generated by unit vector `![3/5, 4/5]`. -/
noncomputable def exampleHouseholderOrthogonal : Matrix (Fin 2) (Fin 2) ℝ :=
  PaperLib.Matrix.householderMatrix ![(3 / 5 : ℝ), 4 / 5]

private lemma exampleHouseholder_unit :
    dotProduct ![(3 / 5 : ℝ), 4 / 5] ![(3 / 5 : ℝ), 4 / 5] = 1 := by
  simp [dotProduct, Fin.sum_univ_two]
  norm_num

/-- `exampleHouseholderOrthogonal` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exampleHouseholderOrthogonal_mem_orthogonalGroup :
    exampleHouseholderOrthogonal ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  PaperLib.Matrix.householderMatrix_mem_orthogonalGroup exampleHouseholder_unit

/-- `exampleHouseholderOrthogonal` has determinant `-1`. -/
theorem det_exampleHouseholderOrthogonal :
    exampleHouseholderOrthogonal.det = -1 :=
  PaperLib.Matrix.det_householderMatrix exampleHouseholder_unit

/-- Product `exampleCayleyOrthogonal * exampleHouseholderOrthogonal` has determinant `-1`. -/
theorem det_exampleCayley_mul_householder :
    (exampleCayleyOrthogonal * exampleHouseholderOrthogonal).det = -1 :=
  PaperLib.Matrix.det_cayleyOrthogonal_mul_householderMatrix _ exampleHouseholder_unit

end Witnesses

end PaperLib.Optimization
