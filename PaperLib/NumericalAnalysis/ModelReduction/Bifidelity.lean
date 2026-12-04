module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.NumericalAnalysis.ModelReduction.Quasimatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Bi-Fidelity Snapshot Reconstruction and Greedy Kolmogorov-Width Error Bounds

Numerical analysis infrastructure for bi-fidelity reduced-order modeling,
Gram-eigenvalue coefficient stability, Bochner $L^2(\pi; H)$ error bounds, and greedy
Kolmogorov $n$-width convergence guarantees:

1. **Bi-fidelity Gram matrix, normal equations, and nodal exactness**: `bifidelityLowBasis`,
   `bifidelityHighBasis`, `bifidelityGram`, `bifidelityRhs`, `bifidelityCoeff`,
   `bifidelityLowProj`, and `bifidelitySurrogate`; normal-equation solvability, identification
   with `Submodule.starProjection`, Pythagorean/best-approximation identities, and nodal recovery.
2. **Three-term error splitting, Gram eigenvalue stability, and Bochner $L^2$ bounds**:
   `bifidelityModelDiff`, `bifidelityProjErr`, `bifidelityCoefErr`, `bifidelityGramMinEig`, and
   `bochnerL2Norm` (with Minkowski's inequality, `MemLp` bridges, probability/density measures).
3. **Greedy max-residual selection and Kolmogorov $n$-width decay (BMPPT / NGX)**:
   `IsGreedySequenceOn`, finite training-set existence, `greedyWorstError_two_mul_le`,
   `greedyWorstError_le_of_kolmogorovWidth_decay` for all `K : ℕ`, and discretization transfer.
4. **Concrete non-vacuity and sharpness witnesses** in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations (in `PaperLib.ReducedOrder`)

- `bifidelityLowBasis`, `bifidelityHighBasis`, `bifidelityGram`, `bifidelityRhs`,
  `bifidelityCoeff`, `bifidelityLowProj`, `bifidelitySurrogate`,
  `bifidelityGram_mulVec_eq_bifidelityRhs_iff`, `bifidelityLowProj_eq_starProjection`,
  `bifidelitySurrogate_node`.
- `bifidelityModelDiff`, `bifidelityProjErr`, `bifidelityCoefErr`,
  `sub_bifidelitySurrogate_eq_splitting`, `bifidelityGramMinEig`,
  `bifidelityGramMinEig_pos_iff_posDef`, `sum_sq_bifidelityCoeff_le`, `norm_bifidelityCoefErr_le`,
  `bochnerL2Norm`, `bochnerL2Norm_add_le`, `bochnerL2Norm_sub_bifidelitySurrogate_le`,
  `bochnerL2Norm_bifidelityCoefErr_le`.
- `IsGreedySequenceOn`, `exists_isGreedySequenceOn_finset`, `exists_greedyNodes_finset`,
  `greedyWorstError_two_mul_le`, `greedyWorstError_le_of_kolmogorovWidth_decay`,
  `worstApproxError_le_worstApproxError_add_of_dense`, `bifidelity_nonvacuity_witness_fin_two`,
  `bifidelity_nongreedy_sharpness_witness_fin_two`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace BigOperators Matrix

namespace PaperLib.ReducedOrder

/-! ### 1. Bi-Fidelity Gram Matrix, Normal Equations, and Surrogate -/

section BifidelityBasis
variable {H_L H_H Z : Type*} {K : ℕ}
/-- Low-fidelity snapshot basis quasimatrix $\Phi^L = (u^L(\gamma_k))_{k < K}$. -/
def bifidelityLowBasis (uL : Z → H_L) (γ : Fin K → Z) : Fin K → H_L := uL ∘ γ
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityLowBasis`. -/
theorem bifidelityLowBasis_def (uL : Z → H_L) (γ : Fin K → Z) :
    bifidelityLowBasis uL γ = uL ∘ γ := by rfl
/-- Coordinate evaluation of `PaperLib.ReducedOrder.bifidelityLowBasis`. -/
@[simp, grind =] theorem bifidelityLowBasis_apply (uL : Z → H_L) (γ : Fin K → Z) (k : Fin K) :
    bifidelityLowBasis uL γ k = uL (γ k) := by rfl
/-- High-fidelity snapshot basis quasimatrix $\Phi^H = (u^H(\gamma_k))_{k < K}$. -/
def bifidelityHighBasis (uH : Z → H_H) (γ : Fin K → Z) : Fin K → H_H := uH ∘ γ
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityHighBasis`. -/
theorem bifidelityHighBasis_def (uH : Z → H_H) (γ : Fin K → Z) :
    bifidelityHighBasis uH γ = uH ∘ γ := by rfl
/-- Coordinate evaluation of `PaperLib.ReducedOrder.bifidelityHighBasis`. -/
@[simp, grind =] theorem bifidelityHighBasis_apply (uH : Z → H_H) (γ : Fin K → Z) (k : Fin K) :
    bifidelityHighBasis uH γ k = uH (γ k) := by rfl
end BifidelityBasis

section BifidelityBasic
variable {H_L H_H Z : Type*} [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L]
  [NormedAddCommGroup H_H] [InnerProductSpace ℝ H_H] {K : ℕ}

/-- Low-fidelity snapshot Gram matrix $G^L = (\Phi^L)^{\mathsf{T}} \Phi^L$. -/
def bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) : Matrix (Fin K) (Fin K) ℝ :=
  quasimatrixInner (uL ∘ γ) (uL ∘ γ)
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityGram`. -/
theorem bifidelityGram_def (uL : Z → H_L) (γ : Fin K → Z) :
    bifidelityGram uL γ = quasimatrixInner (uL ∘ γ) (uL ∘ γ) := by rfl
/-- Entrywise inner-product evaluation of `PaperLib.ReducedOrder.bifidelityGram`. -/
@[simp, grind =] theorem bifidelityGram_apply (uL : Z → H_L) (γ : Fin K → Z) (i j : Fin K) :
    bifidelityGram uL γ i j = ⟪uL (γ i), uL (γ j)⟫_ℝ := by
  simp [bifidelityGram_def]
/-- Symmetry of `bifidelityGram uL γ`. -/
theorem isSymm_bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) : (bifidelityGram uL γ).IsSymm :=
  isSymm_quasimatrixInner_self (uL ∘ γ)
/-- Hermiticity of `bifidelityGram uL γ`. -/
theorem isHermitian_bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) :
    (bifidelityGram uL γ).IsHermitian := isHermitian_quasimatrixInner_self (uL ∘ γ)
/-- Positive semidefiniteness of `bifidelityGram uL γ`. -/
theorem posSemidef_bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) :
    (bifidelityGram uL γ).PosSemidef := posSemidef_quasimatrixInner_self (uL ∘ γ)
/-- Quadratic form identity `c ⬝ᵥ (bifidelityGram uL γ *ᵥ c) = ‖∑ k, c k • uL (γ k)‖ ^ 2`. -/
theorem dotProduct_mulVec_bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) (c : Fin K → ℝ) :
    c ⬝ᵥ (bifidelityGram uL γ *ᵥ c) = ‖∑ k : Fin K, c k • uL (γ k)‖ ^ 2 :=
  dotProduct_mulVec_quasimatrixInner_self (uL ∘ γ) c
/-- Linear independence of `uL ∘ γ` is equivalent to `(bifidelityGram uL γ).PosDef`. -/
theorem linearIndependent_iff_posDef_bifidelityGram (uL : Z → H_L) (γ : Fin K → Z) :
    LinearIndependent ℝ (uL ∘ γ) ↔ (bifidelityGram uL γ).PosDef :=
  linearIndependent_iff_posDef_quasimatrixInner
/-- Linear independence of `uL ∘ γ` is equivalent to `(bifidelityGram uL γ).det ≠ 0`. -/
theorem linearIndependent_iff_det_bifidelityGram_ne_zero (uL : Z → H_L) (γ : Fin K → Z) :
    LinearIndependent ℝ (uL ∘ γ) ↔ (bifidelityGram uL γ).det ≠ 0 :=
  linearIndependent_iff_det_quasimatrixInner_ne_zero

/-- Low-fidelity normal-equation right-hand side $b^L(z) = (\Phi^L)^{\mathsf{T}} u^L(z)$. -/
def bifidelityRhs (uL : Z → H_L) (γ : Fin K → Z) (z : Z) : Fin K → ℝ :=
  quasimatrixVecInner (uL ∘ γ) (uL z)
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityRhs`. -/
theorem bifidelityRhs_def (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelityRhs uL γ z = quasimatrixVecInner (uL ∘ γ) (uL z) := by rfl
/-- Coordinate evaluation of `PaperLib.ReducedOrder.bifidelityRhs`. -/
@[simp, grind =] theorem bifidelityRhs_apply (uL : Z → H_L) (γ : Fin K → Z) (z : Z)
    (k : Fin K) : bifidelityRhs uL γ z k = ⟪uL (γ k), uL z⟫_ℝ := by
  simp [bifidelityRhs_def]
@[simp, grind =] theorem bifidelityRhs_zero_map (γ : Fin K → Z) (z : Z) :
    bifidelityRhs (0 : Z → H_L) γ z = 0 := by ext k; simp
/-- At node `γ j`, `bifidelityRhs uL γ (γ j) = bifidelityGram uL γ *ᵥ Pi.single j 1`. -/
theorem bifidelityRhs_node_eq_mulVec_single (uL : Z → H_L) (γ : Fin K → Z) (j : Fin K) :
    bifidelityRhs uL γ (γ j) = bifidelityGram uL γ *ᵥ Pi.single j 1 := by
  ext i; rw [bifidelityRhs_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply, bifidelityGram_apply]

/-- Bi-fidelity reconstruction coefficient vector $c(z) = (G^L)^{-1} b^L(z)$. -/
noncomputable def bifidelityCoeff (uL : Z → H_L) (γ : Fin K → Z) (z : Z) : Fin K → ℝ :=
  (bifidelityGram uL γ)⁻¹ *ᵥ bifidelityRhs uL γ z
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityCoeff`. -/
theorem bifidelityCoeff_def (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelityCoeff uL γ z = (bifidelityGram uL γ)⁻¹ *ᵥ bifidelityRhs uL γ z := by rfl
/-- Coordinate evaluation of `PaperLib.ReducedOrder.bifidelityCoeff`. -/
theorem bifidelityCoeff_apply (uL : Z → H_L) (γ : Fin K → Z) (z : Z) (k : Fin K) :
    bifidelityCoeff uL γ z k = ((bifidelityGram uL γ)⁻¹ *ᵥ bifidelityRhs uL γ z) k := by rfl
@[simp, grind =] theorem bifidelityCoeff_zero_map (γ : Fin K → Z) (z : Z) :
    bifidelityCoeff (0 : Z → H_L) γ z = 0 := by simp [bifidelityCoeff_def]
/-- When `uL z = 0`, the bi-fidelity coefficient vector vanishes. -/
theorem bifidelityCoeff_eq_zero_of_eq_zero {uL : Z → H_L} (γ : Fin K → Z) {z : Z}
    (hz : uL z = 0) : bifidelityCoeff uL γ z = 0 := by
  have hrhs : bifidelityRhs uL γ z = 0 := by ext k; simp [hz]
  simp [bifidelityCoeff_def, hrhs]

/-- Low-fidelity orthogonal projection approximant $\Pi_{\Phi^L} u^L(z) = \Phi^L c(z)$. -/
noncomputable def bifidelityLowProj (uL : Z → H_L) (γ : Fin K → Z) (z : Z) : H_L :=
  quasimatrixMulVec (uL ∘ γ) (bifidelityCoeff uL γ z)
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityLowProj`. -/
theorem bifidelityLowProj_def (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelityLowProj uL γ z = quasimatrixMulVec (uL ∘ γ) (bifidelityCoeff uL γ z) := by rfl
/-- Sum expansion of `PaperLib.ReducedOrder.bifidelityLowProj`. -/
theorem bifidelityLowProj_apply (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelityLowProj uL γ z = ∑ k : Fin K, bifidelityCoeff uL γ z k • uL (γ k) := by
  simp [bifidelityLowProj_def, quasimatrixMulVec_def]
@[simp, grind =] theorem bifidelityLowProj_zero_map (γ : Fin K → Z) (z : Z) :
    bifidelityLowProj (0 : Z → H_L) γ z = 0 := by simp [bifidelityLowProj_def]
/-- Membership of `bifidelityLowProj uL γ z` in the low-fidelity snapshot span. -/
theorem bifidelityLowProj_mem_span (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelityLowProj uL γ z ∈ Submodule.span ℝ (Set.range (uL ∘ γ)) := by
  rw [bifidelityLowProj_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Bi-fidelity surrogate reconstruction $u^B(z) = \Phi^H c(z)$. -/
noncomputable def bifidelitySurrogate (uL : Z → H_L) (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    H_H := quasimatrixMulVec (uH ∘ γ) (bifidelityCoeff uL γ z)
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelitySurrogate`. -/
theorem bifidelitySurrogate_def (uL : Z → H_L) (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    bifidelitySurrogate uL uH γ z = quasimatrixMulVec (uH ∘ γ) (bifidelityCoeff uL γ z) := by rfl
/-- Sum expansion of `PaperLib.ReducedOrder.bifidelitySurrogate`. -/
theorem bifidelitySurrogate_apply (uL : Z → H_L) (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    bifidelitySurrogate uL uH γ z = ∑ k : Fin K, bifidelityCoeff uL γ z k • uH (γ k) := by
  simp [bifidelitySurrogate_def, quasimatrixMulVec_def]
@[simp, grind =] theorem bifidelitySurrogate_zero_low (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    bifidelitySurrogate (0 : Z → H_L) uH γ z = 0 := by simp [bifidelitySurrogate_def]
@[simp, grind =] theorem bifidelitySurrogate_zero_high (uL : Z → H_L) (γ : Fin K → Z) (z : Z) :
    bifidelitySurrogate uL (0 : Z → H_H) γ z = 0 := by simp [bifidelitySurrogate_def]
/-- Membership of `bifidelitySurrogate uL uH γ z` in the high-fidelity snapshot span. -/
theorem bifidelitySurrogate_mem_span (uL : Z → H_L) (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    bifidelitySurrogate uL uH γ z ∈ Submodule.span ℝ (Set.range (uH ∘ γ)) := by
  rw [bifidelitySurrogate_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

section NormalEquations
variable {uL : Z → H_L} {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
include hG

/-- Normal-equation solvability: `G^L *ᵥ bifidelityCoeff uL γ z = bifidelityRhs uL γ z`. -/
theorem bifidelityGram_mulVec_bifidelityCoeff (z : Z) :
    bifidelityGram uL γ *ᵥ bifidelityCoeff uL γ z = bifidelityRhs uL γ z := by
  rw [bifidelityCoeff_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.one_mulVec]
/-- Unique solvability of the normal equations under Gram positive definiteness. -/
theorem bifidelityGram_mulVec_eq_bifidelityRhs_iff (z : Z) (c : Fin K → ℝ) :
    bifidelityGram uL γ *ᵥ c = bifidelityRhs uL γ z ↔ c = bifidelityCoeff uL γ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bifidelityGram_mulVec_bifidelityCoeff hG z⟩
  have h1 := congrArg ((bifidelityGram uL γ)⁻¹ *ᵥ ·) h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG.det_pos.ne'.isUnit,
    Matrix.one_mulVec] at h1
/-- Normal-equation inner-product preservation on basis snapshots `uL (γ k)`. -/
theorem inner_bifidelityLowProj_basis (z : Z) (k : Fin K) :
    ⟪uL (γ k), bifidelityLowProj uL γ z⟫_ℝ = ⟪uL (γ k), uL z⟫_ℝ := by
  rw [bifidelityLowProj_apply, inner_sum]
  have hrow : (∑ j : Fin K, ⟪uL (γ k), bifidelityCoeff uL γ z j • uL (γ j)⟫_ℝ) =
      (bifidelityGram uL γ *ᵥ bifidelityCoeff uL γ z) k := by
    simp only [Matrix.mulVec, dotProduct, real_inner_smul_right, bifidelityGram_apply, mul_comm]
  rw [hrow, bifidelityGram_mulVec_bifidelityCoeff hG z, bifidelityRhs_apply]
/-- Orthogonality of `uL z - bifidelityLowProj uL γ z` to every nodal snapshot `uL (γ k)`. -/
theorem inner_sub_bifidelityLowProj_basis (z : Z) (k : Fin K) :
    ⟪uL z - bifidelityLowProj uL γ z, uL (γ k)⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_comm (uL (γ k)) (uL z),
    real_inner_comm (uL (γ k)) (bifidelityLowProj uL γ z),
    inner_bifidelityLowProj_basis hG z k, sub_self]
/-- Orthogonality of `uL z - bifidelityLowProj uL γ z` to `Submodule.span ℝ (Set.range (uL ∘ γ))`.
-/
theorem inner_sub_bifidelityLowProj_mem_span (z : Z) {w : H_L}
    (hw : w ∈ Submodule.span ℝ (Set.range (uL ∘ γ))) :
    ⟪uL z - bifidelityLowProj uL γ z, w⟫_ℝ = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ ⟪uL z - bifidelityLowProj uL γ z, w⟫_ℝ = 0)
    ?_ (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
  rintro _ ⟨k, rfl⟩; exact inner_sub_bifidelityLowProj_basis hG z k
/-- Exact identification of `bifidelityLowProj uL γ z` with `Submodule.starProjection`. -/
theorem bifidelityLowProj_eq_starProjection (z : Z) :
    let W := Submodule.span ℝ (Set.range (uL ∘ γ))
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    bifidelityLowProj uL γ z = W.starProjection (uL z) := by
  intro W _; exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (bifidelityLowProj_mem_span uL γ z) fun w hw ↦
      inner_sub_bifidelityLowProj_mem_span hG z hw).symm
/-- Pythagorean identity for the low-fidelity bi-fidelity projection. -/
theorem norm_sq_eq_norm_bifidelityLowProj_sq_add_norm_sub_sq (z : Z) :
    ‖uL z‖ ^ 2 = ‖bifidelityLowProj uL γ z‖ ^ 2 + ‖uL z - bifidelityLowProj uL γ z‖ ^ 2 := by
  have horth : ⟪bifidelityLowProj uL γ z, uL z - bifidelityLowProj uL γ z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_sub_bifidelityLowProj_mem_span hG z (bifidelityLowProj_mem_span uL γ z)
  have hsplit : uL z = bifidelityLowProj uL γ z + (uL z - bifidelityLowProj uL γ z) := by abel
  conv_lhs => rw [hsplit]
  rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
/-- Non-expansiveness of `bifidelityLowProj`: `‖bifidelityLowProj uL γ z‖ ≤ ‖uL z‖`. -/
theorem norm_bifidelityLowProj_le (z : Z) : ‖bifidelityLowProj uL γ z‖ ≤ ‖uL z‖ := by
  nlinarith [norm_sq_eq_norm_bifidelityLowProj_sq_add_norm_sub_sq hG z,
    sq_nonneg ‖uL z - bifidelityLowProj uL γ z‖,
    norm_nonneg (bifidelityLowProj uL γ z), norm_nonneg (uL z)]
/-- Residual contraction bound `‖uL z - bifidelityLowProj uL γ z‖ ≤ ‖uL z‖`. -/
theorem norm_sub_bifidelityLowProj_le (z : Z) : ‖uL z - bifidelityLowProj uL γ z‖ ≤ ‖uL z‖ := by
  nlinarith [norm_sq_eq_norm_bifidelityLowProj_sq_add_norm_sub_sq hG z,
    sq_nonneg ‖bifidelityLowProj uL γ z‖,
    norm_nonneg (uL z - bifidelityLowProj uL γ z), norm_nonneg (uL z)]
/-- Best-approximation optimality: `‖uL z - bifidelityLowProj uL γ z‖ = infDist (uL z) span`. -/
theorem norm_sub_bifidelityLowProj_eq_infDist (z : Z) :
    ‖uL z - bifidelityLowProj uL γ z‖ =
      Metric.infDist (uL z) (Submodule.span ℝ (Set.range (uL ∘ γ)) : Set H_L) := by
  let W := Submodule.span ℝ (Set.range (uL ∘ γ))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  rw [bifidelityLowProj_eq_starProjection hG z, Metric.infDist_eq_norm_sub_starProjection W (uL z)]
/-- Best-approximation inequality over all vectors `w` in the low-fidelity snapshot span. -/
theorem norm_sub_bifidelityLowProj_le_of_mem_span (z : Z) {w : H_L}
    (hw : w ∈ Submodule.span ℝ (Set.range (uL ∘ γ))) :
    ‖uL z - bifidelityLowProj uL γ z‖ ≤ ‖uL z - w‖ := by
  rw [norm_sub_bifidelityLowProj_eq_infDist hG z, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hw
/-- Best-approximation inequality over all coefficient vectors `c : Fin K → ℝ`. -/
theorem norm_sub_bifidelityLowProj_le_quasimatrixMulVec (z : Z) (c : Fin K → ℝ) :
    ‖uL z - bifidelityLowProj uL γ z‖ ≤ ‖uL z - quasimatrixMulVec (uL ∘ γ) c‖ := by
  refine norm_sub_bifidelityLowProj_le_of_mem_span hG z ?_
  rw [quasimatrixMulVec_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
/-- Nodal coefficient exactness: `bifidelityCoeff uL γ (γ k) = Pi.single k 1`. -/
@[simp] theorem bifidelityCoeff_node (k : Fin K) :
    bifidelityCoeff uL γ (γ k) = Pi.single k 1 :=
  ((bifidelityGram_mulVec_eq_bifidelityRhs_iff hG (γ k) (Pi.single k 1)).mp
    (bifidelityRhs_node_eq_mulVec_single uL γ k).symm).symm
/-- Nodal low-fidelity exactness: `bifidelityLowProj uL γ (γ k) = uL (γ k)`. -/
@[simp] theorem bifidelityLowProj_node (k : Fin K) :
    bifidelityLowProj uL γ (γ k) = uL (γ k) := by
  rw [bifidelityLowProj_def, bifidelityCoeff_node hG k, quasimatrixMulVec_single, one_smul,
    Function.comp_apply]
/-- Nodal surrogate exactness: `bifidelitySurrogate uL uH γ (γ k) = uH (γ k)`. -/
@[simp] theorem bifidelitySurrogate_node (uH : Z → H_H) (k : Fin K) :
    bifidelitySurrogate uL uH γ (γ k) = uH (γ k) := by
  rw [bifidelitySurrogate_def, bifidelityCoeff_node hG k, quasimatrixMulVec_single, one_smul,
    Function.comp_apply]
end NormalEquations
end BifidelityBasic

/-! ### 2. Three-Term Error Splitting, Gram Eigenvalue Stability, and Bochner $L^2$ Bounds -/

section ModelDiff
variable {H Z : Type*} [AddCommGroup H]
/-- Pointwise model-discrepancy component $\delta_{HL}(z) = u^H(z) - u^L(z)$. -/
def bifidelityModelDiff (uH uL : Z → H) (z : Z) : H := uH z - uL z
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityModelDiff`. -/
theorem bifidelityModelDiff_def (uH uL : Z → H) (z : Z) :
    bifidelityModelDiff uH uL z = uH z - uL z := by rfl
/-- Coordinate evaluation of `PaperLib.ReducedOrder.bifidelityModelDiff`. -/
@[simp, grind =] theorem bifidelityModelDiff_apply (uH uL : Z → H) (z : Z) :
    bifidelityModelDiff uH uL z = uH z - uL z := by rfl
/-- Self-discrepancy vanishes identically. -/
@[grind =] theorem bifidelityModelDiff_self (u : Z → H) (z : Z) :
    bifidelityModelDiff u u z = 0 := by simp
end ModelDiff

section ErrorSplitting
variable {H_L H_H H Z : Type*} [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L]
  [NormedAddCommGroup H_H] [InnerProductSpace ℝ H_H]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}

/-- Exact three-term error splitting for a general bounded linear lift `J : H_L →L[ℝ] H_H`. -/
theorem sub_bifidelitySurrogate_eq_lift_splitting (J : H_L →L[ℝ] H_H) (uL : Z → H_L)
    (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    uH z - bifidelitySurrogate uL uH γ z =
      (uH z - J (uL z)) + J (uL z - bifidelityLowProj uL γ z) +
        ∑ k : Fin K, bifidelityCoeff uL γ z k • (J (uL (γ k)) - uH (γ k)) := by
  rw [bifidelitySurrogate_apply, map_sub, bifidelityLowProj_apply, map_sum]
  simp only [map_smul, smul_sub, Finset.sum_sub_distrib]; abel
/-- Pointwise norm bound from the lifted three-term bi-fidelity error splitting. -/
theorem norm_sub_bifidelitySurrogate_le_lift (J : H_L →L[ℝ] H_H) (uL : Z → H_L)
    (uH : Z → H_H) (γ : Fin K → Z) (z : Z) :
    ‖uH z - bifidelitySurrogate uL uH γ z‖ ≤
      ‖uH z - J (uL z)‖ + ‖J‖ * ‖uL z - bifidelityLowProj uL γ z‖ +
        ‖∑ k : Fin K, bifidelityCoeff uL γ z k • (J (uL (γ k)) - uH (γ k))‖ := by
  rw [sub_bifidelitySurrogate_eq_lift_splitting J uL uH γ z]
  refine (norm_add_le _ _).trans ?_
  gcongr; exact (norm_add_le _ _).trans (by gcongr; exact J.le_opNorm _)
/-- Pointwise low-fidelity projection error $e_{\mathrm{proj}}(z) = u^L(z) - \Pi_{\Phi^L} u^L(z)$.
-/
noncomputable def bifidelityProjErr (uL : Z → H) (γ : Fin K → Z) (z : Z) : H :=
  uL z - bifidelityLowProj uL γ z
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityProjErr`. -/
theorem bifidelityProjErr_def (uL : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityProjErr uL γ z = uL z - bifidelityLowProj uL γ z := by rfl
/-- Pointwise evaluation of `PaperLib.ReducedOrder.bifidelityProjErr`. -/
theorem bifidelityProjErr_apply (uL : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityProjErr uL γ z = uL z - bifidelityLowProj uL γ z := by rfl
@[simp, grind =] theorem bifidelityProjErr_zero_map (γ : Fin K → Z) (z : Z) :
    bifidelityProjErr (0 : Z → H) γ z = 0 := by simp [bifidelityProjErr_def]
/-- Pointwise coefficient-amplified nodal model-mismatch error
$e_{\mathrm{coef}}(z) = \sum_{k < K} c_k(z) (u^L(\gamma_k) - u^H(\gamma_k))$. -/
noncomputable def bifidelityCoefErr (uH uL : Z → H) (γ : Fin K → Z) (z : Z) : H :=
  ∑ k : Fin K, bifidelityCoeff uL γ z k • (uL (γ k) - uH (γ k))
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityCoefErr`. -/
theorem bifidelityCoefErr_def (uH uL : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityCoefErr uH uL γ z =
      ∑ k : Fin K, bifidelityCoeff uL γ z k • (uL (γ k) - uH (γ k)) := by rfl
/-- Sum evaluation of `PaperLib.ReducedOrder.bifidelityCoefErr`. -/
theorem bifidelityCoefErr_apply (uH uL : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityCoefErr uH uL γ z =
      ∑ k : Fin K, bifidelityCoeff uL γ z k • (uL (γ k) - uH (γ k)) := by rfl
@[simp, grind =] theorem bifidelityCoefErr_zero_low (uH : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityCoefErr uH (0 : Z → H) γ z = 0 := by simp [bifidelityCoefErr_def]
@[simp, grind =] theorem bifidelityCoefErr_self (u : Z → H) (γ : Fin K → Z) (z : Z) :
    bifidelityCoefErr u u γ z = 0 := by simp [bifidelityCoefErr_def]
/-- Exact three-term pointwise bi-fidelity error splitting in a shared Hilbert space `H`. -/
theorem sub_bifidelitySurrogate_eq_splitting (uH uL : Z → H) (γ : Fin K → Z) (z : Z) :
    uH z - bifidelitySurrogate uL uH γ z =
      bifidelityModelDiff uH uL z + bifidelityProjErr uL γ z + bifidelityCoefErr uH uL γ z := by
  simpa [bifidelityModelDiff_def, bifidelityProjErr_def, bifidelityCoefErr_def] using
    sub_bifidelitySurrogate_eq_lift_splitting (ContinuousLinearMap.id ℝ H) uL uH γ z
/-- Pointwise triangle inequality for the three-term bi-fidelity error splitting. -/
theorem norm_sub_bifidelitySurrogate_le (uH uL : Z → H) (γ : Fin K → Z) (z : Z) :
    ‖uH z - bifidelitySurrogate uL uH γ z‖ ≤
      ‖bifidelityModelDiff uH uL z‖ + ‖bifidelityProjErr uL γ z‖ +
        ‖bifidelityCoefErr uH uL γ z‖ := by
  rw [sub_bifidelitySurrogate_eq_splitting]
  exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
end ErrorSplitting

section GramMinEig
variable {H_L H_H H Z : Type*} [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L]
  [NormedAddCommGroup H_H] [InnerProductSpace ℝ H_H]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : ℕ}

/-- Minimum eigenvalue $\lambda_0(G^L)$ of `bifidelityGram uL γ` for `K ≥ 1` (`0` if `K = 0`). -/
noncomputable def bifidelityGramMinEig (uL : Z → H_L) (γ : Fin K → Z) : ℝ :=
  if hK : 0 < K then
    Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (isHermitian_bifidelityGram uL γ).eigenvalues
  else 0
/-- Definitional formula for `PaperLib.ReducedOrder.bifidelityGramMinEig`. -/
theorem bifidelityGramMinEig_def (uL : Z → H_L) (γ : Fin K → Z) :
    bifidelityGramMinEig uL γ =
      if hK : 0 < K then
        Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (isHermitian_bifidelityGram uL γ).eigenvalues
      else 0 := by rfl
@[simp, grind =] theorem bifidelityGramMinEig_zero (uL : Z → H_L) (γ : Fin 0 → Z) :
    bifidelityGramMinEig uL γ = 0 := by simp [bifidelityGramMinEig_def]
/-- Positive-dimension formula for `PaperLib.ReducedOrder.bifidelityGramMinEig`. -/
theorem bifidelityGramMinEig_eq_inf' (hK : 0 < K) (uL : Z → H_L) (γ : Fin K → Z) :
    bifidelityGramMinEig uL γ = Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (isHermitian_bifidelityGram uL γ).eigenvalues := by simp [bifidelityGramMinEig_def, hK]
/-- Nonnegativity of `bifidelityGramMinEig uL γ`. -/
theorem bifidelityGramMinEig_nonneg (uL : Z → H_L) (γ : Fin K → Z) :
    0 ≤ bifidelityGramMinEig uL γ := by
  by_cases hK : 0 < K
  · rw [bifidelityGramMinEig_eq_inf' hK]
    exact Finset.le_inf' _ _ fun i _ ↦ (posSemidef_bifidelityGram uL γ).eigenvalues_nonneg i
  · simp [bifidelityGramMinEig_def, hK]
/-- Every eigenvalue of `bifidelityGram uL γ` is at least `bifidelityGramMinEig uL γ`. -/
theorem bifidelityGramMinEig_le_eigenvalue (uL : Z → H_L) (γ : Fin K → Z) (i : Fin K) :
    bifidelityGramMinEig uL γ ≤ (isHermitian_bifidelityGram uL γ).eigenvalues i := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  rw [bifidelityGramMinEig_eq_inf' hK]; exact Finset.inf'_le _ (Finset.mem_univ i)
/-- For `K ≥ 1`, `0 < bifidelityGramMinEig uL γ` if and only if `(bifidelityGram uL γ).PosDef`. -/
theorem bifidelityGramMinEig_pos_iff_posDef (hK : 0 < K) (uL : Z → H_L) (γ : Fin K → Z) :
    0 < bifidelityGramMinEig uL γ ↔ (bifidelityGram uL γ).PosDef := by
  rw [(isHermitian_bifidelityGram uL γ).posDef_iff_eigenvalues_pos]
  refine ⟨fun h i ↦ lt_of_lt_of_le h (bifidelityGramMinEig_le_eigenvalue uL γ i), fun h ↦ ?_⟩
  rw [bifidelityGramMinEig_eq_inf' hK]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (isHermitian_bifidelityGram uL γ).eigenvalues
  simpa [hi] using h i
/-- Rayleigh quotient lower bound: `λ₀ * ∑ k, c k ^ 2 ≤ c ⬝ᵥ (bifidelityGram uL γ *ᵥ c)`. -/
theorem bifidelityGramMinEig_mul_sum_sq_le (uL : Z → H_L) (γ : Fin K → Z) (c : Fin K → ℝ) :
    bifidelityGramMinEig uL γ * ∑ k : Fin K, c k ^ 2 ≤ c ⬝ᵥ (bifidelityGram uL γ *ᵥ c) := by
  let G := bifidelityGram uL γ; let hH := isHermitian_bifidelityGram uL γ
  let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 c
  have hquad : c ⬝ᵥ (G *ᵥ c) = ⟪x, G.toEuclideanLin x⟫_ℝ := by
    simp [x, PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
  have hspec : ⟪x, G.toEuclideanLin x⟫_ℝ =
      ∑ j : Fin K, hH.eigenvalues j * ‖hH.eigenvectorBasis.repr x j‖ ^ 2 := by
    conv_lhs => rw [← hH.eigenvectorBasis.sum_repr x]
    simpa using hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis
      (fun j ↦ hH.eigenvectorBasis.repr x j)
  have hnorm : ∑ k : Fin K, c k ^ 2 = ∑ j : Fin K, ‖hH.eigenvectorBasis.repr x j‖ ^ 2 := by
    calc ∑ k : Fin K, c k ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
      _ = ‖hH.eigenvectorBasis.repr x‖ ^ 2 :=
            congrArg (· ^ 2) (hH.eigenvectorBasis.repr.norm_map x).symm
      _ = ∑ j : Fin K, ‖hH.eigenvectorBasis.repr x j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [hquad, hspec, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (bifidelityGramMinEig_le_eigenvalue uL γ j) (sq_nonneg _)
/-- Energy identity `c(z) ⬝ᵥ (G^L *ᵥ c(z)) = ‖bifidelityLowProj uL γ z‖ ^ 2`. -/
theorem dotProduct_mulVec_bifidelityGram_bifidelityCoeff {uL : Z → H_L} {γ : Fin K → Z} (z : Z) :
    bifidelityCoeff uL γ z ⬝ᵥ (bifidelityGram uL γ *ᵥ bifidelityCoeff uL γ z) =
      ‖bifidelityLowProj uL γ z‖ ^ 2 := by
  rw [dotProduct_mulVec_bifidelityGram, ← bifidelityLowProj_apply]
/-- Rayleigh diagonal upper bound: `bifidelityGramMinEig uL γ ≤ ‖uL (γ k)‖ ^ 2`. -/
theorem bifidelityGramMinEig_le_norm_sq (uL : Z → H_L) (γ : Fin K → Z) (k : Fin K) :
    bifidelityGramMinEig uL γ ≤ ‖uL (γ k)‖ ^ 2 := by
  let e : Fin K → ℝ := Pi.single k 1
  have h := bifidelityGramMinEig_mul_sum_sq_le uL γ e
  have hsum : ∑ j : Fin K, e j ^ 2 = 1 := by
    rw [Finset.sum_eq_single k (fun _ _ hjk ↦ by simp [e, Pi.single_eq_of_ne hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp [e]
  have hdot : e ⬝ᵥ (bifidelityGram uL γ *ᵥ e) = ‖uL (γ k)‖ ^ 2 := by
    rw [dotProduct_mulVec_bifidelityGram, Finset.sum_eq_single k
      (fun _ _ hjk ↦ by simp [e, Pi.single_eq_of_ne hjk]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [e]
  rwa [hsum, mul_one, hdot] at h
/-- Pointwise squared $\ell^2$ bound on `bifidelityCoeff`:
`∑ k, bifidelityCoeff uL γ z k ^ 2 ≤ ‖uL z‖ ^ 2 / bifidelityGramMinEig uL γ`. -/
theorem sum_sq_bifidelityCoeff_le {uL : Z → H_L} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) (z : Z) :
    ∑ k : Fin K, bifidelityCoeff uL γ z k ^ 2 ≤ ‖uL z‖ ^ 2 / bifidelityGramMinEig uL γ := by
  by_cases hK : 0 < K
  · rw [le_div_iff₀' ((bifidelityGramMinEig_pos_iff_posDef hK uL γ).mpr hG)]
    calc bifidelityGramMinEig uL γ * ∑ k : Fin K, bifidelityCoeff uL γ z k ^ 2
          ≤ bifidelityCoeff uL γ z ⬝ᵥ (bifidelityGram uL γ *ᵥ bifidelityCoeff uL γ z) :=
            bifidelityGramMinEig_mul_sum_sq_le uL γ (bifidelityCoeff uL γ z)
      _ = ‖bifidelityLowProj uL γ z‖ ^ 2 := dotProduct_mulVec_bifidelityGram_bifidelityCoeff z
      _ ≤ ‖uL z‖ ^ 2 := by
            have hle := norm_bifidelityLowProj_le hG z
            nlinarith [norm_nonneg (bifidelityLowProj uL γ z), norm_nonneg (uL z)]
  · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK; simp
/-- Lifted Cauchy–Schwarz propagation bound on the coefficient-amplified nodal model mismatch. -/
theorem norm_liftCoefErr_le (J : H_L →L[ℝ] H_H) {uL : Z → H_L} {uH : Z → H_H} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) {M_node : ℝ}
    (hM : ∀ k : Fin K, ‖uH (γ k) - J (uL (γ k))‖ ≤ M_node) (z : Z) :
    ‖∑ k : Fin K, bifidelityCoeff uL γ z k • (J (uL (γ k)) - uH (γ k))‖ ≤
      Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ * M_node := by
  by_cases hK : 0 < K
  · have hM_nn : 0 ≤ M_node := (norm_nonneg _).trans (hM ⟨0, hK⟩)
    have htri : ‖∑ k : Fin K, bifidelityCoeff uL γ z k • (J (uL (γ k)) - uH (γ k))‖ ≤
        (∑ k : Fin K, |bifidelityCoeff uL γ z k|) * M_node := by
      rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hM k) (abs_nonneg _)
    have hcs : (∑ k : Fin K, |bifidelityCoeff uL γ z k|) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K, bifidelityCoeff uL γ z k ^ 2 := by
      simpa [sq_abs, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin K)) (fun _ ↦ (1 : ℝ)) (fun k ↦ |bifidelityCoeff uL γ z k|)
    have hprod : (K : ℝ) * ∑ k : Fin K, bifidelityCoeff uL γ z k ^ 2 ≤
        ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (sum_sq_bifidelityCoeff_le hG z) (Nat.cast_nonneg K)).trans_eq
        (by ring)
    have hsqrt_le : ∑ k : Fin K, |bifidelityCoeff uL γ z k| ≤
        Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        ← Real.sqrt_sq (norm_nonneg (uL z)),
        ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg K) (bifidelityGramMinEig_nonneg uL γ))]
      exact Real.sqrt_le_sqrt (hcs.trans hprod)
    exact htri.trans (mul_le_mul_of_nonneg_right hsqrt_le hM_nn)
  · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK; simp
/-- Pointwise Cauchy–Schwarz propagation bound on `bifidelityCoefErr uH uL γ z`. -/
theorem norm_bifidelityCoefErr_le {uH uL : Z → H} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) {M_node : ℝ}
    (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node) (z : Z) :
    ‖bifidelityCoefErr uH uL γ z‖ ≤
      Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ * M_node := by
  simpa [bifidelityCoefErr_def] using norm_liftCoefErr_le (ContinuousLinearMap.id ℝ H) hG hM z
/-- Complete pointwise three-term bi-fidelity stability bound in a shared Hilbert space `H`. -/
theorem norm_sub_bifidelitySurrogate_stability_le {uH uL : Z → H} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) {M_node : ℝ}
    (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node) (z : Z) :
    ‖uH z - bifidelitySurrogate uL uH γ z‖ ≤
      ‖bifidelityModelDiff uH uL z‖ + ‖bifidelityProjErr uL γ z‖ +
        Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ * M_node :=
  (norm_sub_bifidelitySurrogate_le uH uL γ z).trans
    (by gcongr; exact norm_bifidelityCoefErr_le hG hM z)
end GramMinEig

section BochnerL2
variable {Z H : Type*} [MeasurableSpace Z] [NormedAddCommGroup H]

/-- Bochner $L^2(\mu; H)$ root-mean-square norm $\left(\int_Z \|F(z)\|^2 \, d\mu(z)\right)^{1/2}$.
-/
noncomputable def bochnerL2Norm (μ : Measure Z) (F : Z → H) : ℝ := Real.sqrt (∫ z, ‖F z‖ ^ 2 ∂μ)
/-- Definitional formula for `PaperLib.ReducedOrder.bochnerL2Norm`. -/
theorem bochnerL2Norm_def (μ : Measure Z) (F : Z → H) :
    bochnerL2Norm μ F = Real.sqrt (∫ z, ‖F z‖ ^ 2 ∂μ) := by rfl
/-- Nonnegativity of `PaperLib.ReducedOrder.bochnerL2Norm`. -/
theorem bochnerL2Norm_nonneg (μ : Measure Z) (F : Z → H) : 0 ≤ bochnerL2Norm μ F :=
  Real.sqrt_nonneg _
/-- Squaring `bochnerL2Norm` recovers $\int_Z \|F(z)\|^2 \, d\mu(z)$. -/
@[simp, grind =] theorem sq_bochnerL2Norm (μ : Measure Z) (F : Z → H) :
    bochnerL2Norm μ F ^ 2 = ∫ z, ‖F z‖ ^ 2 ∂μ :=
  Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
@[simp, grind =] theorem bochnerL2Norm_zero (μ : Measure Z) :
    bochnerL2Norm μ (0 : Z → H) = 0 := by simp [bochnerL2Norm_def]
@[simp, grind =] theorem bochnerL2Norm_neg (μ : Measure Z) (F : Z → H) :
    bochnerL2Norm μ (-F) = bochnerL2Norm μ F := by simp [bochnerL2Norm_def]
@[simp, grind =] theorem bochnerL2Norm_smul [NormedSpace ℝ H] (μ : Measure Z) (c : ℝ)
    (F : Z → H) : bochnerL2Norm μ (c • F) = |c| * bochnerL2Norm μ F := by
  have h : (fun z ↦ ‖(c • F) z‖ ^ 2) = fun z ↦ c ^ 2 * ‖F z‖ ^ 2 := by
    ext z; simp [norm_smul, mul_pow]
  rw [bochnerL2Norm_def, h, MeasureTheory.integral_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, bochnerL2Norm_def]
/-- Pointwise norm domination implies `bochnerL2Norm` domination when the majorant is in $L^2$. -/
theorem bochnerL2Norm_le_of_norm_le {H' : Type*} [NormedAddCommGroup H'] (μ : Measure Z)
    {F : Z → H} {G : Z → H'} (hG : Integrable (fun z ↦ ‖G z‖ ^ 2) μ)
    (hle : ∀ z, ‖F z‖ ≤ ‖G z‖) : bochnerL2Norm μ F ≤ bochnerL2Norm μ G := by
  by_cases hF : Integrable (fun z ↦ ‖F z‖ ^ 2) μ
  · exact Real.sqrt_le_sqrt (MeasureTheory.integral_mono hF hG fun z ↦
      pow_le_pow_left₀ (norm_nonneg _) (hle z) 2)
  · rw [bochnerL2Norm_def, MeasureTheory.integral_undef hF, Real.sqrt_zero]
    exact bochnerL2Norm_nonneg μ G
/-- Pointwise quadratic norm domination `‖F z‖ ^ 2 ≤ C * ‖G z‖ ^ 2` (`0 ≤ C`). -/
theorem bochnerL2Norm_le_sqrt_mul_of_norm_sq_le {H' : Type*} [NormedAddCommGroup H']
    (μ : Measure Z) {F : Z → H} {G : Z → H'} (hG : Integrable (fun z ↦ ‖G z‖ ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ z, ‖F z‖ ^ 2 ≤ C * ‖G z‖ ^ 2) :
    bochnerL2Norm μ F ≤ Real.sqrt C * bochnerL2Norm μ G := by
  by_cases hF : Integrable (fun z ↦ ‖F z‖ ^ 2) μ
  · have hint : ∫ z, ‖F z‖ ^ 2 ∂μ ≤ C * ∫ z, ‖G z‖ ^ 2 ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_mono hF (hG.const_mul C) hle
    exact (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_mul hC _)
  · rw [bochnerL2Norm_def, MeasureTheory.integral_undef hF, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg C) (bochnerL2Norm_nonneg μ G)

private lemma aestronglyMeasurable_norm_of_integrable_sq (μ : Measure Z) {F : Z → H}
    (hF : Integrable (fun z ↦ ‖F z‖ ^ 2) μ) : AEStronglyMeasurable (fun z ↦ ‖F z‖) μ := by
  have hsq : (fun z ↦ ‖F z‖) = fun z ↦ Real.sqrt (‖F z‖ ^ 2) := by
    ext z; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hsq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable

private lemma sq_integral_mul_le_of_integrable_sq (μ : Measure Z) {f g : Z → ℝ}
    (hf : Integrable (fun z ↦ f z ^ 2) μ) (hg : Integrable (fun z ↦ g z ^ 2) μ)
    (hfg : Integrable (fun z ↦ f z * g z) μ) :
    (∫ z, f z * g z ∂μ) ^ 2 ≤ (∫ z, f z ^ 2 ∂μ) * (∫ z, g z ^ 2 ∂μ) := by
  have hquad : ∀ c : ℝ,
      0 ≤ (∫ z, f z ^ 2 ∂μ) + 2 * c * (∫ z, f z * g z ∂μ) + c ^ 2 * (∫ z, g z ^ 2 ∂μ) := fun c ↦ by
    have h0 : 0 ≤ ∫ z, (f z + c * g z) ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have h_eq : (fun z ↦ (f z + c * g z) ^ 2) =
        fun z ↦ f z ^ 2 + 2 * c * (f z * g z) + c ^ 2 * g z ^ 2 := by ext z; ring
    rw [h_eq, MeasureTheory.integral_add (f := fun z ↦ f z ^ 2 + 2 * c * (f z * g z))
      (hf.add (hfg.const_mul (2 * c))) (hg.const_mul (c ^ 2)), MeasureTheory.integral_add
      (f := fun z ↦ f z ^ 2) hf (hfg.const_mul (2 * c)), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h0
    exact h0
  set a := ∫ z, g z ^ 2 ∂μ; set b := ∫ z, f z * g z ∂μ; set d := ∫ z, f z ^ 2 ∂μ
  have ha : 0 ≤ a := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hd : 0 ≤ d := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rcases ha.eq_or_lt with ha0 | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb_ne; have h1 := hquad (-(d + 1) / (2 * b))
      rw [← ha0, show 2 * (-(d + 1) / (2 * b)) * b = -(d + 1) by field_simp [hb_ne]] at h1
      nlinarith
    rw [hb0, zero_pow two_ne_zero]; exact mul_nonneg hd ha
  · have hmin := hquad (-b / a)
    rw [show d + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (d * a - b ^ 2) / a by
      field_simp [ne_of_gt ha_pos]; ring, div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Minkowski triangle inequality for the Bochner $L^2(\mu; H)$ norm. -/
theorem bochnerL2Norm_add_le (μ : Measure Z) {F G : Z → H}
    (hF : Integrable (fun z ↦ ‖F z‖ ^ 2) μ) (hG : Integrable (fun z ↦ ‖G z‖ ^ 2) μ) :
    bochnerL2Norm μ (F + G) ≤ bochnerL2Norm μ F + bochnerL2Norm μ G := by
  by_cases hFG : Integrable (fun z ↦ ‖(F + G) z‖ ^ 2) μ
  · have hFG_prod : Integrable (fun z ↦ ‖F z‖ * ‖G z‖) μ := by
      refine (hF.add hG).mono' ((aestronglyMeasurable_norm_of_integrable_sq μ hF).mul
        (aestronglyMeasurable_norm_of_integrable_sq μ hG)) (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (norm_nonneg _))]; nlinarith [sq_nonneg (‖F z‖ - ‖G z‖)]
    have hcs := sq_integral_mul_le_of_integrable_sq μ hF hG hFG_prod
    have h_abs : ∫ z, ‖F z‖ * ‖G z‖ ∂μ ≤ bochnerL2Norm μ F * bochnerL2Norm μ G := by
      have h1 : 0 ≤ ∫ z, ‖F z‖ * ‖G z‖ ∂μ :=
        MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h2 := mul_nonneg (bochnerL2Norm_nonneg μ F) (bochnerL2Norm_nonneg μ G)
      rw [← sq_bochnerL2Norm μ F, ← sq_bochnerL2Norm μ G, ← mul_pow] at hcs; nlinarith
    have hint_le : ∫ z, ‖(F + G) z‖ ^ 2 ∂μ ≤ (bochnerL2Norm μ F + bochnerL2Norm μ G) ^ 2 := by
      calc ∫ z, ‖(F + G) z‖ ^ 2 ∂μ
            ≤ ∫ z, (‖F z‖ ^ 2 + 2 * (‖F z‖ * ‖G z‖) + ‖G z‖ ^ 2) ∂μ := by
              refine MeasureTheory.integral_mono hFG ((hF.add (hFG_prod.const_mul 2)).add hG)
                fun z ↦ ?_
              have htri := norm_add_le (F z) (G z); dsimp only [Pi.add_apply]
              nlinarith [norm_nonneg (F z + G z), norm_nonneg (F z), norm_nonneg (G z)]
        _ = (∫ z, ‖F z‖ ^ 2 ∂μ) + 2 * (∫ z, ‖F z‖ * ‖G z‖ ∂μ) + (∫ z, ‖G z‖ ^ 2 ∂μ) := by
              rw [MeasureTheory.integral_add (f := fun z ↦ ‖F z‖ ^ 2 + 2 * (‖F z‖ * ‖G z‖))
                (hF.add (hFG_prod.const_mul 2)) hG, MeasureTheory.integral_add
                (f := fun z ↦ ‖F z‖ ^ 2) hF (hFG_prod.const_mul 2),
                MeasureTheory.integral_const_mul]
        _ ≤ (bochnerL2Norm μ F + bochnerL2Norm μ G) ^ 2 := by
              rw [add_sq, sq_bochnerL2Norm, sq_bochnerL2Norm]; linarith
    exact (Real.sqrt_le_sqrt hint_le).trans_eq
      (Real.sqrt_sq (add_nonneg (bochnerL2Norm_nonneg μ F) (bochnerL2Norm_nonneg μ G)))
  · rw [bochnerL2Norm_def, MeasureTheory.integral_undef hFG, Real.sqrt_zero]
    exact add_nonneg (bochnerL2Norm_nonneg μ F) (bochnerL2Norm_nonneg μ G)

/-- Three-term Minkowski triangle inequality in `bochnerL2Norm`. -/
theorem bochnerL2Norm_three_add_le (μ : Measure Z) {F₁ F₂ F₃ : Z → H}
    (h1 : Integrable (fun z ↦ ‖F₁ z‖ ^ 2) μ) (h2 : Integrable (fun z ↦ ‖F₂ z‖ ^ 2) μ)
    (h3 : Integrable (fun z ↦ ‖F₃ z‖ ^ 2) μ) :
    bochnerL2Norm μ (F₁ + F₂ + F₃) ≤
      bochnerL2Norm μ F₁ + bochnerL2Norm μ F₂ + bochnerL2Norm μ F₃ := by
  let g₁ : Z → ℝ := fun z ↦ ‖F₁ z‖; let g₂ : Z → ℝ := fun z ↦ ‖F₂ z‖
  let g₃ : Z → ℝ := fun z ↦ ‖F₃ z‖
  have hg1 : Integrable (fun z ↦ ‖g₁ z‖ ^ 2) μ := by simpa [g₁] using h1
  have hg2 : Integrable (fun z ↦ ‖g₂ z‖ ^ 2) μ := by simpa [g₂] using h2
  have hg3 : Integrable (fun z ↦ ‖g₃ z‖ ^ 2) μ := by simpa [g₃] using h3
  have hg1_m := aestronglyMeasurable_norm_of_integrable_sq μ h1
  have hg2_m := aestronglyMeasurable_norm_of_integrable_sq μ h2
  have hg3_m := aestronglyMeasurable_norm_of_integrable_sq μ h3
  have hg12 : Integrable (fun z ↦ ‖(g₁ + g₂) z‖ ^ 2) μ := by
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' ((hg1_m.add hg2_m).norm.pow 2)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _))]; nlinarith [sq_nonneg (‖F₁ z‖ - ‖F₂ z‖)]
  have hg123 : Integrable (fun z ↦ ‖(g₁ + g₂ + g₃) z‖ ^ 2) μ := by
    refine ((hg12.const_mul 2).add (hg3.const_mul 2)).mono'
      (((hg1_m.add hg2_m).add hg3_m).norm.pow 2) (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply, g₁, g₂, g₃]; rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
        (norm_nonneg _)), Real.norm_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _)
          (norm_nonneg _)) (norm_nonneg _))]; nlinarith [sq_nonneg (‖F₁ z‖ + ‖F₂ z‖ - ‖F₃ z‖)]
  have hnorm_le : ∀ z, ‖(F₁ + F₂ + F₃) z‖ ≤ ‖(g₁ + g₂ + g₃) z‖ := fun z ↦ by
    dsimp only [Pi.add_apply, g₁, g₂, g₃]; rw [Real.norm_of_nonneg (add_nonneg (add_nonneg
      (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  calc bochnerL2Norm μ (F₁ + F₂ + F₃)
        ≤ bochnerL2Norm μ (g₁ + g₂ + g₃) := bochnerL2Norm_le_of_norm_le μ hg123 hnorm_le
    _ ≤ bochnerL2Norm μ (g₁ + g₂) + bochnerL2Norm μ g₃ := bochnerL2Norm_add_le μ hg12 hg3
    _ ≤ (bochnerL2Norm μ g₁ + bochnerL2Norm μ g₂) + bochnerL2Norm μ g₃ := by
          gcongr; exact bochnerL2Norm_add_le μ hg1 hg2
    _ = bochnerL2Norm μ F₁ + bochnerL2Norm μ F₂ + bochnerL2Norm μ F₃ := by
          simp [bochnerL2Norm_def, g₁, g₂, g₃]

section BifidelityL2
variable [InnerProductSpace ℝ H] {K : ℕ}
/-- Three-term Bochner $L^2(\mu; H)$ error splitting bound for bi-fidelity reconstruction. -/
theorem bochnerL2Norm_sub_bifidelitySurrogate_le (μ : Measure Z) {uH uL : Z → H} {γ : Fin K → Z}
    (hδ : Integrable (fun z ↦ ‖bifidelityModelDiff uH uL z‖ ^ 2) μ)
    (hproj : Integrable (fun z ↦ ‖bifidelityProjErr uL γ z‖ ^ 2) μ)
    (hcoef : Integrable (fun z ↦ ‖bifidelityCoefErr uH uL γ z‖ ^ 2) μ) :
    bochnerL2Norm μ (fun z ↦ uH z - bifidelitySurrogate uL uH γ z) ≤
      bochnerL2Norm μ (bifidelityModelDiff uH uL) + bochnerL2Norm μ (bifidelityProjErr uL γ) +
        bochnerL2Norm μ (bifidelityCoefErr uH uL γ) := by
  have heq : (fun z ↦ uH z - bifidelitySurrogate uL uH γ z) =
      bifidelityModelDiff uH uL + bifidelityProjErr uL γ + bifidelityCoefErr uH uL γ := by
    ext z; exact sub_bifidelitySurrogate_eq_splitting uH uL γ z
  rw [heq]; exact bochnerL2Norm_three_add_le μ hδ hproj hcoef
/-- Integrated coefficient stability bound over `(Z, μ)`. -/
theorem sum_integral_sq_bifidelityCoeff_le (μ : Measure Z) {uL : Z → H} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) (huL : Integrable (fun z ↦ ‖uL z‖ ^ 2) μ) :
    (∑ k : Fin K, ∫ z, bifidelityCoeff uL γ z k ^ 2 ∂μ) ≤
      bochnerL2Norm μ uL ^ 2 / bifidelityGramMinEig uL γ := by
  classical
  by_cases hK : 0 < K
  · let S : Finset (Fin K) := Finset.univ.filter fun k ↦
      Integrable (fun z ↦ bifidelityCoeff uL γ z k ^ 2) μ
    have hsplit : (∑ k : Fin K, ∫ z, bifidelityCoeff uL γ z k ^ 2 ∂μ) =
        ∑ k ∈ S, ∫ z, bifidelityCoeff uL γ z k ^ 2 ∂μ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hkS ↦
        MeasureTheory.integral_undef (by simpa [S] using hkS)
    rw [hsplit, ← MeasureTheory.integral_finsetSum S (fun k hk ↦ (Finset.mem_filter.mp hk).2),
      sq_bochnerL2Norm, ← MeasureTheory.integral_div]
    refine MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum S fun k hk ↦
      (Finset.mem_filter.mp hk).2) (huL.div_const _) fun z ↦ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ Finset.univ) fun _ _ _ ↦ sq_nonneg _).trans
          (sum_sq_bifidelityCoeff_le hG z)
  · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK; simp
/-- Bochner $L^2(\mu; H)$ bound on `bifidelityCoefErr uH uL γ`. -/
theorem bochnerL2Norm_bifidelityCoefErr_le (μ : Measure Z) {uH uL : Z → H} {γ : Fin K → Z}
    (hG : (bifidelityGram uL γ).PosDef) (huL : Integrable (fun z ↦ ‖uL z‖ ^ 2) μ)
    {M_node : ℝ} (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node) :
    bochnerL2Norm μ (bifidelityCoefErr uH uL γ) ≤
      Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * bochnerL2Norm μ uL * M_node := by
  by_cases hK : 0 < K
  · have hM_nn : 0 ≤ M_node := (norm_nonneg _).trans (hM ⟨0, hK⟩)
    have hK_div_nn : 0 ≤ (K : ℝ) / bifidelityGramMinEig uL γ :=
      div_nonneg (Nat.cast_nonneg K) (bifidelityGramMinEig_nonneg uL γ)
    let C : ℝ := ((K : ℝ) / bifidelityGramMinEig uL γ) * M_node ^ 2
    have hsq : ∀ z, ‖bifidelityCoefErr uH uL γ z‖ ^ 2 ≤ C * ‖uL z‖ ^ 2 := fun z ↦ by
      calc ‖bifidelityCoefErr uH uL γ z‖ ^ 2
            ≤ (Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ * M_node) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_bifidelityCoefErr_le hG hM z) 2
        _ = C * ‖uL z‖ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hK_div_nn]; dsimp [C]; ring
    have hbound := bochnerL2Norm_le_sqrt_mul_of_norm_sq_le μ huL
      (mul_nonneg hK_div_nn (sq_nonneg _)) hsq
    rw [Real.sqrt_mul hK_div_nn, Real.sqrt_sq hM_nn] at hbound; linarith [hbound]
  · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK
    rw [bochnerL2Norm_def]; simp [bifidelityCoefErr_def]
/-- Combined Bochner $L^2(\mu; H)$ three-term stability bound. -/
theorem bochnerL2Norm_sub_bifidelitySurrogate_stability_le (μ : Measure Z) {uH uL : Z → H}
    {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    (huL : Integrable (fun z ↦ ‖uL z‖ ^ 2) μ)
    (hδ : Integrable (fun z ↦ ‖bifidelityModelDiff uH uL z‖ ^ 2) μ)
    (hproj : Integrable (fun z ↦ ‖bifidelityProjErr uL γ z‖ ^ 2) μ)
    (hcoef : Integrable (fun z ↦ ‖bifidelityCoefErr uH uL γ z‖ ^ 2) μ)
    {M_node : ℝ} (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node) :
    bochnerL2Norm μ (fun z ↦ uH z - bifidelitySurrogate uL uH γ z) ≤
      bochnerL2Norm μ (bifidelityModelDiff uH uL) + bochnerL2Norm μ (bifidelityProjErr uL γ) +
        Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * bochnerL2Norm μ uL * M_node :=
  (bochnerL2Norm_sub_bifidelitySurrogate_le μ hδ hproj hcoef).trans
    (by gcongr; exact bochnerL2Norm_bifidelityCoefErr_le μ hG huL hM)
/-- `MemLp` convenience bridge deriving the Bochner $L^2(\mu; H)$ stability bound directly from
`MemLp uH 2 μ` and `MemLp uL 2 μ`. -/
theorem bochnerL2Norm_sub_bifidelitySurrogate_stability_le_of_memLp (μ : Measure Z)
    {uH uL : Z → H} {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    (huH : MemLp uH 2 μ) (huL : MemLp uL 2 μ)
    {M_node : ℝ} (hM : ∀ k : Fin K, ‖uH (γ k) - uL (γ k)‖ ≤ M_node) :
    bochnerL2Norm μ (fun z ↦ uH z - bifidelitySurrogate uL uH γ z) ≤
      bochnerL2Norm μ (bifidelityModelDiff uH uL) + bochnerL2Norm μ (bifidelityProjErr uL γ) +
        Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * bochnerL2Norm μ uL * M_node := by
  have huL_sq := huL.norm.integrable_sq
  have hδ_sq : Integrable (fun z ↦ ‖bifidelityModelDiff uH uL z‖ ^ 2) μ :=
    (huH.sub huL).norm.integrable_sq
  have hcoeff_m : ∀ k : Fin K, AEStronglyMeasurable (fun z ↦ bifidelityCoeff uL γ z k) μ :=
    fun k ↦ by
      have heq : (fun z ↦ bifidelityCoeff uL γ z k) =
          fun z ↦ ∑ j : Fin K, (bifidelityGram uL γ)⁻¹ k j * ⟪uL (γ j), uL z⟫_ℝ := by
        ext z; simp [bifidelityCoeff_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ aestronglyMeasurable_const.mul
        ((innerSL ℝ (uL (γ j))).continuous.comp_aestronglyMeasurable huL.aestronglyMeasurable)
  have hproj_m : AEStronglyMeasurable (bifidelityProjErr uL γ) μ := by
    have heq : bifidelityProjErr uL γ =
        fun z ↦ uL z - ∑ k : Fin K, bifidelityCoeff uL γ z k • uL (γ k) := by
      ext z; rw [bifidelityProjErr_apply, bifidelityLowProj_apply]
    rw [heq]
    exact huL.aestronglyMeasurable.sub (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (hcoeff_m k).smul aestronglyMeasurable_const)
  have hproj_sq : Integrable (fun z ↦ ‖bifidelityProjErr uL γ z‖ ^ 2) μ :=
    huL_sq.mono' (hproj_m.norm.pow 2) (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_bifidelityLowProj_le hG z) 2)
  have hcoef_m : AEStronglyMeasurable (bifidelityCoefErr uH uL γ) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (hcoeff_m k).smul aestronglyMeasurable_const
  have hcoef_sq : Integrable (fun z ↦ ‖bifidelityCoefErr uH uL γ z‖ ^ 2) μ := by
    by_cases hK : 0 < K
    · let C : ℝ := ((K : ℝ) / bifidelityGramMinEig uL γ) * M_node ^ 2
      refine (huL_sq.const_mul C).mono' (hcoef_m.norm.pow 2)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hK_div_nn : 0 ≤ (K : ℝ) / bifidelityGramMinEig uL γ :=
        div_nonneg (Nat.cast_nonneg K) (bifidelityGramMinEig_nonneg uL γ)
      calc ‖bifidelityCoefErr uH uL γ z‖ ^ 2
            ≤ (Real.sqrt ((K : ℝ) / bifidelityGramMinEig uL γ) * ‖uL z‖ * M_node) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_bifidelityCoefErr_le hG hM z) 2
        _ = C * ‖uL z‖ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hK_div_nn]; dsimp [C]; ring
    · obtain rfl : K = 0 := Nat.eq_zero_of_not_pos hK
      have h0 : bifidelityCoefErr uH uL γ = 0 := by ext z; simp [bifidelityCoefErr_def]
      simp [h0]
  exact bochnerL2Norm_sub_bifidelitySurrogate_stability_le μ hG huL_sq hδ_sq hproj_sq hcoef_sq hM
end BifidelityL2

section MeasureSpecializations
/-- On a probability space, `bochnerL2Norm μ (fun _ ↦ c) = ‖c‖`. -/
theorem bochnerL2Norm_const (μ : Measure Z) [IsProbabilityMeasure μ] (c : H) :
    bochnerL2Norm μ (fun _ ↦ c) = ‖c‖ := by
  rw [bochnerL2Norm_def, MeasureTheory.integral_const, probReal_univ, one_smul,
    Real.sqrt_sq (norm_nonneg c)]
/-- On a probability space, any pointwise bound `‖F z‖ ≤ B` (`0 ≤ B`) gives `bochnerL2Norm μ F ≤ B`.
-/
theorem bochnerL2Norm_le_of_forall_norm_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {F : Z → H} {B : ℝ} (hB : 0 ≤ B) (hF : ∀ z, ‖F z‖ ≤ B) : bochnerL2Norm μ F ≤ B := by
  by_cases hint : Integrable (fun z ↦ ‖F z‖ ^ 2) μ
  · have hint_le : ∫ z, ‖F z‖ ^ 2 ∂μ ≤ B ^ 2 := by
      calc ∫ z, ‖F z‖ ^ 2 ∂μ ≤ ∫ _ : Z, B ^ 2 ∂μ := MeasureTheory.integral_mono hint
            (integrable_const _) fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hF z) 2
        _ = B ^ 2 := by simp
    exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hB)
  · rw [bochnerL2Norm_def, MeasureTheory.integral_undef hint, Real.sqrt_zero]; exact hB
/-- Weighted density specialization of `bochnerL2Norm` for nonnegative weights `π : Z → ℝ`. -/
theorem bochnerL2Norm_withDensity_ofReal (μ : Measure Z) {π : Z → ℝ}
    (hπ_meas : AEMeasurable π μ) (hπ_nn : ∀ z, 0 ≤ π z) (F : Z → H) :
    bochnerL2Norm (μ.withDensity (fun z ↦ ENNReal.ofReal (π z))) F =
      Real.sqrt (∫ z, π z * ‖F z‖ ^ 2 ∂μ) := by
  have htop : ∀ᵐ z ∂μ, ENNReal.ofReal (π z) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [bochnerL2Norm_def,
    _root_.integral_withDensity_eq_integral_toReal_smul₀ hπ_meas.ennreal_ofReal htop]
  congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hπ_nn z), smul_eq_mul]
end MeasureSpecializations
end BochnerL2

/-! ### 3. Greedy Max-Residual Node Selection and Kolmogorov $n$-Width Decay -/

section GreedyKolmogorov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite sequence `u : Fin K → H` is a *greedy max-residual sequence* on `S : Set H` if every
`u j ∈ S` maximizes `Metric.infDist · (span {u i | i < j})` over `S`. -/
def IsGreedySequenceOn {K : ℕ} (S : Set H) (u : Fin K → H) : Prop :=
  (∀ j : Fin K, u j ∈ S) ∧
    ∀ (j : Fin K) (v : H), v ∈ S →
      Metric.infDist v (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H) ≤
        Metric.infDist (u j) (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H)
/-- Definitional characterization of `PaperLib.ReducedOrder.IsGreedySequenceOn`. -/
theorem isGreedySequenceOn_def {K : ℕ} (S : Set H) (u : Fin K → H) :
    IsGreedySequenceOn S u ↔
      (∀ j : Fin K, u j ∈ S) ∧
        ∀ (j : Fin K) (v : H), v ∈ S →
          Metric.infDist v (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H) ≤
            Metric.infDist (u j) (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H) := Iff.rfl
/-- Characterization of `PaperLib.ReducedOrder.IsGreedySequenceOn`. -/
@[grind =] theorem isGreedySequenceOn_iff {K : ℕ} (S : Set H) (u : Fin K → H) :
    IsGreedySequenceOn S u ↔
      (∀ j : Fin K, u j ∈ S) ∧
        ∀ (j : Fin K) (v : H), v ∈ S →
          Metric.infDist v (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H) ≤
            Metric.infDist (u j) (Submodule.span ℝ (u '' {i : Fin K | i < j}) : Set H) := Iff.rfl

/-- Existence of a greedy max-residual sequence of any length `K : ℕ` on any nonempty finset. -/
theorem exists_isGreedySequenceOn_finset :
    ∀ (K : ℕ) (S : Finset H), S.Nonempty → ∃ u : Fin K → H, IsGreedySequenceOn (S : Set H) u
  | 0, _, _ => ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | K + 1, S, hS => by
      obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := exists_isGreedySequenceOn_finset K S hS
      let W_K := Submodule.span ℝ (Set.range u₀)
      obtain ⟨v_max, hv_mem, hv_max⟩ :=
        S.exists_max_image (fun v ↦ Metric.infDist v (W_K : Set H)) hS
      refine ⟨Fin.snoc u₀ v_max,
        Fin.lastCases (by simpa using hv_mem) (fun j₀ ↦ by simpa using hu₀_mem j₀), fun j v hv ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have himg : Fin.snoc u₀ v_max '' {i : Fin (K + 1) | i < Fin.last K} = Set.range u₀ := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          refine ⟨?_, fun ⟨i₀, hi₀⟩ ↦ ⟨Fin.castSucc i₀, i₀.isLt, by simp [hi₀]⟩⟩
          rintro ⟨i, hi, rfl⟩; refine ⟨⟨i.val, hi⟩, ?_⟩
          conv_rhs => rw [show i = Fin.castSucc ⟨i.val, hi⟩ from Fin.ext rfl, Fin.snoc_castSucc]
        simpa [himg, W_K] using hv_max v hv
      · have himg : Fin.snoc u₀ v_max '' {i : Fin (K + 1) | i < Fin.castSucc j₀} =
            u₀ '' {i₀ : Fin K | i₀ < j₀} := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
          refine ⟨?_, fun ⟨i₀, hi₀, h⟩ ↦
            ⟨Fin.castSucc i₀, Fin.castSucc_lt_castSucc_iff.mpr hi₀, by simp [h]⟩⟩
          rintro ⟨i, hi, rfl⟩; have hi_lt : i.val < K := lt_trans hi j₀.isLt
          refine ⟨⟨i.val, hi_lt⟩, hi, ?_⟩
          conv_rhs =>
            rw [show i = Fin.castSucc ⟨i.val, hi_lt⟩ from Fin.ext rfl, Fin.snoc_castSucc]
        simpa [himg] using hu₀_max j₀ v hv

/-- Existence of greedy parameter nodes `γ : Fin K → Z` on any nonempty finite parameter set. -/
theorem exists_greedyNodes_finset {Z : Type*} (K : ℕ) (uL : Z → H) (Γ : Finset Z)
    (hΓ : Γ.Nonempty) :
    ∃ γ : Fin K → Z, (∀ k : Fin K, γ k ∈ Γ) ∧
      IsGreedySequenceOn (uL '' (Γ : Set Z)) (uL ∘ γ) := by
  classical
  obtain ⟨u, hu⟩ := exists_isGreedySequenceOn_finset K (Γ.image uL) (hΓ.image uL)
  have hpick : ∀ k : Fin K, ∃ z ∈ Γ, uL z = u k := fun k ↦ by
    simpa [Finset.mem_coe, Finset.mem_image] using hu.1 k
  choose γ hγ_mem hγ_eq using hpick
  exact ⟨γ, hγ_mem, by rw [show uL ∘ γ = u from funext hγ_eq, ← Finset.coe_image]; exact hu⟩
/-- Taking a prefix of length `K' ≤ K` preserves `IsGreedySequenceOn`. -/
theorem IsGreedySequenceOn.prefix {K K' : ℕ} (hK : K' ≤ K) {S : Set H} {u : Fin K → H}
    (hu : IsGreedySequenceOn S u) :
    IsGreedySequenceOn S (fun j : Fin K' ↦ u (Fin.castLE hK j)) := by
  refine ⟨fun j ↦ hu.1 _, fun j v hv ↦ ?_⟩
  have himg : (fun i : Fin K' ↦ u (Fin.castLE hK i)) '' {i : Fin K' | i < j} =
      u '' {i' : Fin K | i' < Fin.castLE hK j} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨Fin.castLE hK i, hi, h⟩,
      fun ⟨i', hi', h⟩ ↦ ⟨⟨i'.val, lt_trans hi' j.isLt⟩, hi', h⟩⟩
  simpa [himg] using hu.2 (Fin.castLE hK j) v hv
/-- On a bounded subset `S`, the first greedy vector achieves `‖u 0‖ = kolmogorovWidth ℝ S 0`. -/
theorem norm_zero_eq_kolmogorovWidth_zero {K : ℕ} (hK : 0 < K) {S : Set H}
    (hS_bdd : Bornology.IsBounded S) {u : Fin K → H} (hu : IsGreedySequenceOn S u) :
    ‖u ⟨0, hK⟩‖ = Metric.kolmogorovWidth ℝ S 0 := by
  rw [Metric.kolmogorovWidth_zero ℝ hS_bdd]
  have hempty : {i : Fin K | i < ⟨0, hK⟩} = ∅ := by ext i; simp [Fin.lt_def]
  have hbot : Submodule.span ℝ (u '' {i : Fin K | i < ⟨0, hK⟩}) = ⊥ := by simp [hempty]
  have hbdd_norm : BddAbove (norm '' S) := by
    simpa [Metric.worstApproxError_bot] using
      Metric.bddAbove_image_infDist_of_isBounded hS_bdd (⊥ : Submodule ℝ H)
  refine le_antisymm (le_csSup hbdd_norm ⟨u ⟨0, hK⟩, hu.1 ⟨0, hK⟩, rfl⟩)
    (Real.sSup_le ?_ (norm_nonneg _))
  rintro _ ⟨v, hv, rfl⟩
  simpa [hbot, Metric.infDist_singleton, dist_zero_right] using hu.2 ⟨0, hK⟩ v hv
section BmpptCore
private lemma span_prefix_eq_gramSchmidt {n : ℕ} (u p e : Fin n → H)
    (W_j : Fin n → Submodule ℝ H)
    (hW_def : ∀ j : Fin n, W_j j = Submodule.span ℝ (u '' {i : Fin n | i < j}))
    (hp_mem : ∀ j : Fin n, p j ∈ W_j j)
    (σ : Fin n → ℝ) (hσ_pos : ∀ j : Fin n, 0 < σ j)
    (he_def : ∀ j : Fin n, e j = (σ j)⁻¹ • (u j - p j)) :
    ∀ m : ℕ, m ≤ n → Submodule.span ℝ (u '' {i : Fin n | i.val < m}) =
      Submodule.span ℝ (e '' {i : Fin n | i.val < m})
  | 0, _ => by simp
  | m + 1, hm => by
      have ih := span_prefix_eq_gramSchmidt u p e W_j hW_def hp_mem σ hσ_pos he_def m
        (Nat.le_of_succ_le hm)
      let j : Fin n := ⟨m, hm⟩
      have hWj : W_j j = Submodule.span ℝ (u '' {i : Fin n | i.val < m}) := by rw [hW_def j]; rfl
      have hsub_u : Submodule.span ℝ (u '' {i : Fin n | i.val < m}) ≤
          Submodule.span ℝ (u '' {i : Fin n | i.val < m + 1}) :=
        Submodule.span_mono (Set.image_mono fun _ hi ↦ Nat.lt_succ_of_lt hi)
      have hsub_e : Submodule.span ℝ (e '' {i : Fin n | i.val < m}) ≤
          Submodule.span ℝ (e '' {i : Fin n | i.val < m + 1}) :=
        Submodule.span_mono (Set.image_mono fun _ hi ↦ Nat.lt_succ_of_lt hi)
      have hej_mem : e j ∈ Submodule.span ℝ (u '' {i : Fin n | i.val < m + 1}) := by
        rw [he_def j]; refine Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span ⟨j, Nat.lt_succ_self m, rfl⟩) (hsub_u ?_))
        simpa [← hWj] using hp_mem j
      have huj_mem : u j ∈ Submodule.span ℝ (e '' {i : Fin n | i.val < m + 1}) := by
        have hp' : p j ∈ Submodule.span ℝ (e '' {i : Fin n | i.val < m + 1}) :=
          hsub_e (ih ▸ hWj ▸ hp_mem j)
        rw [show u j = p j + σ j • e j by
          rw [he_def j, smul_inv_smul₀ (hσ_pos j).ne']; abel]
        exact Submodule.add_mem _ hp'
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Nat.lt_succ_self m, rfl⟩))
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, hi, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
        · exact hsub_e (ih ▸ Submodule.subset_span ⟨i, hi_lt, rfl⟩)
        · have hij : i = j := Fin.ext hi_eq; simpa [hij] using huj_mem
      · rintro _ ⟨i, hi, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
        · exact hsub_u (ih.symm ▸ Submodule.subset_span ⟨i, hi_lt, rfl⟩)
        · have hij : i = j := Fin.ext hi_eq; simpa [hij] using hej_mem

private lemma exists_subspace_sup_finrank_eq {n r : ℕ} (hr : r ≤ n)
    (Y₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hY₀ : Module.finrank ℝ Y₀ ≤ r) :
    ∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Y₀ ≤ Y ∧ Module.finrank ℝ Y = r := by
  let E := EuclideanSpace ℝ (Fin n)
  have hsum : Module.finrank ℝ Y₀ + Module.finrank ℝ Y₀ᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using Y₀.finrank_add_finrank_orthogonal
  set k : ℕ := r - Module.finrank ℝ Y₀; have hk_le : k ≤ Module.finrank ℝ Y₀ᗮ := by omega
  let b := stdOrthonormalBasis ℝ Y₀ᗮ
  let Y₁ : Submodule ℝ E :=
    Submodule.span ℝ (Set.range fun i : Fin k ↦ (b (Fin.castLE hk_le i) : E))
  have hdisj : Disjoint Y₀ Y₁ := Y₀.orthogonal_disjoint.mono_right
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.coe_mem _)
  have hli : LinearIndependent ℝ (fun i : Fin k ↦ (b (Fin.castLE hk_le i) : E)) :=
    (b.toBasis.linearIndependent.comp _ (Fin.castLE_injective hk_le)).map' Y₀ᗮ.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  refine ⟨Y₀ ⊔ Y₁, le_sup_left, ?_⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq Y₀ Y₁
  rw [hdisj.eq_bot, finrank_bot, add_zero, show Module.finrank ℝ Y₁ = k by
    simpa using finrank_span_eq_card hli] at hmod; omega

private lemma transpose_mul_of_orthonormal_cols {n : ℕ} {ι : Type*} [DecidableEq ι]
    (w : ι → EuclideanSpace ℝ (Fin n)) (hw : Orthonormal ℝ w) :
    (Matrix.of fun i p ↦ w p i)ᵀ * (Matrix.of fun i p ↦ w p i) = 1 := by
  ext p q
  have hinner : ∑ i : Fin n, w p i * w q i = ⟪w p, w q⟫_ℝ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [Matrix.mul_apply]; change ∑ i : Fin n, w p i * w q i = (1 : Matrix ι ι ℝ) p q
  rw [hinner, Matrix.one_apply]
  split_ifs with hpq
  · subst hpq; rw [real_inner_self_eq_norm_sq, hw.1 p, one_pow]
  · exact hw.2 hpq

private lemma fischer_det_of_orthonormal_split {n r : ℕ} (hn : r + r = n)
    (L : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin r → EuclideanSpace ℝ (Fin n))
    (hw : Orthonormal ℝ (Sum.elim w₁ w₂)) :
    let U₁ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ w₁ k i
    let U₂ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ w₂ k i
    L.det ^ 2 ≤ ((L * U₁)ᵀ * (L * U₁)).det * ((L * U₂)ᵀ * (L * U₂)).det := by
  intro U₁ U₂; let U_sum := Matrix.fromCols U₁ U₂
  have he_sum : Fin r ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  let U : Matrix (Fin n) (Fin n) ℝ := U_sum.submatrix id he_sum.symm
  have hU_sum_eq : U_sum = Matrix.of fun i p ↦ Sum.elim w₁ w₂ p i := by ext i (p | p) <;> rfl
  have hU_sum_orth : U_sumᵀ * U_sum = 1 := by
    rw [hU_sum_eq]; exact transpose_mul_of_orthonormal_cols (Sum.elim w₁ w₂) hw
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hU_sum_orth (he_sum.symm i)) (he_sum.symm j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq] at hij
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
  have hU_det_sq : U.det ^ 2 = 1 := by
    have hdet : (Uᵀ * U).det = 1 := by rw [hU_orth, Matrix.det_one]
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet
  let B₁ := L * U₁; let B₂ := L * U₂; let B_sum := Matrix.fromCols B₁ B₂
  have hBU : ∀ k t, B_sum k t = (L * U) k (he_sum t) := fun k t ↦ by
    have h1 : B_sum k t = (L * U_sum) k t := by rw [Matrix.mul_fromCols L U₁ U₂]
    rw [h1]; simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [U]
  have hsub : B_sumᵀ * B_sum = ((L * U)ᵀ * (L * U)).submatrix he_sum he_sum := by
    ext p q; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hBU]
  have hB_gram_det : (B_sumᵀ * B_sum).det = L.det ^ 2 := by
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_mul, ← sq, mul_pow, hU_det_sq, mul_one]
  have hB_blocks : B_sumᵀ * B_sum =
      Matrix.fromBlocks (B₁ᵀ * B₁) (B₁ᵀ * B₂) (B₁ᵀ * B₂)ᴴ (B₂ᵀ * B₂) := by
    have h2 : (B₁ᵀ * B₂)ᴴ = B₂ᵀ * B₁ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    rw [Matrix.transpose_fromCols B₁ B₂, Matrix.fromRows_mul_fromCols, h2]
  have hB_psd : (Matrix.fromBlocks (B₁ᵀ * B₁) (B₁ᵀ * B₂) (B₁ᵀ * B₂)ᴴ (B₂ᵀ * B₂)).PosSemidef := by
    rw [← hB_blocks, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self B_sum
  rw [← hB_gram_det, hB_blocks]; exact hB_psd.det_fromBlocks_le

private lemma trace_transpose_mul_le_of_orthonormal {n r : ℕ} (hr : 0 < r)
    (B : Matrix (Fin n) (Fin r) ℝ) (f : Fin n → EuclideanSpace ℝ (Fin n))
    (b : Fin r → EuclideanSpace ℝ (Fin n)) (hb : Orthonormal ℝ b)
    (hB : ∀ j k, B j k = ⟪f j, b k⟫_ℝ) {M : ℝ} (hf : ∀ j, ‖f j‖ ≤ M) :
    (Bᵀ * B).trace / r ≤ ((n : ℝ) / r) * M ^ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [div_le_iff₀ hr_pos, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  rw [Finset.sum_comm]
  calc ∑ j : Fin n, ∑ k : Fin r, B j k ^ 2
        = ∑ j : Fin n, ∑ k : Fin r, ⟪f j, b k⟫_ℝ ^ 2 := by simp_rw [hB]
    _ ≤ ∑ j : Fin n, ‖f j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ sum_sq_inner_le hb (f j)
    _ ≤ ∑ _j : Fin n, M ^ 2 := Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf j) 2
    _ = ((n : ℝ) / r * M ^ 2) * r := by simp; field_simp [hr_pos.ne']

/-- **Buffa–Maday–Patera–Prud'homme–Turinici (2012) / Narayan–Gittelson–Xiu (2014) greedy
Kolmogorov-width theorem**: for `1 ≤ r`, any bounded `S : Set H`, and any greedy sequence
`u : Fin (2 * r) → H` on `S`,
`Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤ √(2 * ‖u 0‖ * d_r(S))`. -/
theorem greedyWorstError_two_mul_le {r : ℕ} (hr : 1 ≤ r) {S : Set H}
    (hS_bdd : Bornology.IsBounded S) {u : Fin (2 * r) → H} (hu : IsGreedySequenceOn S u) :
    Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤
      Real.sqrt (2 * ‖u ⟨0, by omega⟩‖ * Metric.kolmogorovWidth ℝ S r) := by
  let n : ℕ := 2 * r; have hn_pos : 0 < n := by omega
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  let σ_fin : ℝ := Metric.worstApproxError S W
  rcases le_or_gt σ_fin 0 with hσ_le0 | hσ_fin_pos
  · exact hσ_le0.trans (Real.sqrt_nonneg _)
  let W_j : Fin n → Submodule ℝ H := fun j ↦ Submodule.span ℝ (u '' {i : Fin n | i < j})
  have hWj_fin : ∀ j : Fin n, FiniteDimensional ℝ (W_j j) := fun j ↦
    FiniteDimensional.span_of_finite ℝ ((Set.toFinite _).image u)
  let σ : Fin n → ℝ := fun j ↦ Metric.infDist (u j) (W_j j : Set H)
  have hσ_ge : ∀ j : Fin n, σ_fin ≤ σ j := fun j ↦
    (Metric.worstApproxError_anti_subspace (Submodule.span_mono (Set.image_subset_range u _))
      (Metric.bddAbove_image_infDist_of_isBounded hS_bdd _)).trans
      (Metric.worstApproxError_le Metric.infDist_nonneg fun v hv ↦ hu.2 j v hv)
  have hσ_pos : ∀ j : Fin n, 0 < σ j := fun j ↦ lt_of_lt_of_le hσ_fin_pos (hσ_ge j)
  let p : Fin n → H := fun j ↦ (W_j j).starProjection (u j)
  let e : Fin n → H := fun j ↦ (σ j)⁻¹ • (u j - p j)
  have hWj_e : ∀ j : Fin n, W_j j = Submodule.span ℝ (e '' {i : Fin n | i < j}) := fun j ↦
    span_prefix_eq_gramSchmidt u p e W_j (fun _ ↦ rfl)
      (fun j ↦ Submodule.starProjection_apply_mem _ _) σ hσ_pos (fun _ ↦ rfl) j.val j.isLt.le
  have he_orth : Orthonormal ℝ e := by
    refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · have heq : ‖u j - p j‖ = σ j :=
        (Metric.infDist_eq_norm_sub_starProjection (W_j j) (u j)).symm
      rw [norm_smul, Real.norm_eq_abs, heq, abs_of_pos (inv_pos.mpr (hσ_pos j)),
        inv_mul_cancel₀ (hσ_pos j).ne']
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
          (Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal _)) (e i)
          (hWj_e j ▸ Submodule.subset_span ⟨i, hlt, rfl⟩)
      · exact (Submodule.mem_orthogonal' _ _).mp
          (Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal _)) (e j)
          (hWj_e i ▸ Submodule.subset_span ⟨j, hgt, rfl⟩)
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i ↦ ⟪u j, e i⟫_ℝ
  have hL_tri : L.IsLowerTriangular := fun j i hji ↦ by
    dsimp only [L]; rw [Matrix.of_apply, real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      (Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal _)) (u j)
      (Submodule.subset_span ⟨j, hji, rfl⟩)
  have hL_diag : ∀ j : Fin n, L j j = σ j := fun j ↦ by
    have h1 : ⟪p j, e j⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
        (Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal _)) _
        (Submodule.starProjection_apply_mem _ _)
    have hsig : u j = p j + σ j • e j := by
      have : σ j • e j = u j - p j := by dsimp only [e]; rw [smul_inv_smul₀ (hσ_pos j).ne']
      rw [this]; abel
    dsimp only [L]; rw [Matrix.of_apply]; conv_lhs => rw [hsig]
    rw [inner_add_left, h1, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he_orth.1 j, one_pow, mul_one]
  have hσ_pow_le_det : σ_fin ^ n ≤ L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri, Finset.prod_congr rfl fun j _ ↦ hL_diag j]
    calc σ_fin ^ n = ∏ _j : Fin n, σ_fin := by simp [n]
      _ ≤ ∏ j : Fin n, σ j := Finset.prod_le_prod₀ (fun _ _ ↦ hσ_fin_pos.le) fun j _ ↦ hσ_ge j
  have hu_le_u0 : ∀ j : Fin n, ‖u j‖ ≤ ‖u ⟨0, hn_pos⟩‖ := fun j ↦ by
    have hempty : {i : Fin n | i < ⟨0, hn_pos⟩} = ∅ := by ext i; simp [Fin.lt_def]
    have h0 := hu.2 ⟨0, hn_pos⟩ (u j) (hu.1 j)
    rwa [hempty, Set.image_empty, Submodule.span_empty, Submodule.bot_coe,
      Metric.infDist_singleton, dist_zero_right, Metric.infDist_singleton, dist_zero_right] at h0
  let Φ : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := {
        toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪x, e i⟫_ℝ)
        map_add' := fun x y ↦ by ext i; simp [inner_add_left]
        map_smul' := fun c x ↦ by ext i; simp [real_inner_smul_left] }
      cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        have hc : (fun x : H ↦ ⟪x, e i⟫_ℝ) = fun x ↦ ⟪e i, x⟫_ℝ :=
          funext fun x ↦ real_inner_comm _ _
        rw [hc]; exact (innerSL ℝ (e i)).continuous) }
  have hΦ_norm_le : ∀ x : H, ‖Φ x‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖Φ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; dsimp only [Φ]; exact sum_sq_inner_le he_orth x
    nlinarith [norm_nonneg (Φ x), norm_nonneg x]
  have h_eps : ∀ ε > 0,
      σ_fin ≤ Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + ε)) := by
    intro ε hε
    have hlt' : sInf { ρ : ℝ | ∃ V : Submodule ℝ H, Module.rank ℝ V ≤ r ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set H)) '' S) ∧
        Metric.worstApproxError S V = ρ } < Metric.kolmogorovWidth ℝ S r + ε := by
      rw [← Metric.kolmogorovWidth_def]; exact lt_add_of_pos_right _ hε
    have hne : { ρ : ℝ | ∃ V : Submodule ℝ H, Module.rank ℝ V ≤ r ∧
        BddAbove ((fun x ↦ Metric.infDist x (V : Set H)) '' S) ∧
        Metric.worstApproxError S V = ρ }.Nonempty :=
      ⟨Metric.worstApproxError S (⊥ : Submodule ℝ H), ⊥, by simp,
        Metric.bddAbove_image_infDist_of_isBounded hS_bdd ⊥, rfl⟩
    obtain ⟨ρ, ⟨V, hV_rank, _, rfl⟩, hρ_lt⟩ := exists_lt_of_csInf_lt hne hlt'
    have hV_fin : FiniteDimensional ℝ V :=
      Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hV_rank (Cardinal.natCast_lt_aleph0 (n := r)))
    have hV_finrank : Module.finrank ℝ V ≤ r := by
      rw [← Module.finrank_eq_rank] at hV_rank; exact_mod_cast hV_rank
    obtain ⟨Y, hY₀Y, hY_dim⟩ := exists_subspace_sup_finrank_eq (by omega : r ≤ n)
      (V.map Φ.toLinearMap) ((Submodule.finrank_map_le _ _).trans hV_finrank)
    have hYp_dim : Module.finrank ℝ Yᗮ = r := by
      have hsum := Y.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin, hY_dim] at hsum; omega
    let b₁ : OrthonormalBasis (Fin r) ℝ Y := (stdOrthonormalBasis ℝ Y).reindex (finCongr hY_dim)
    let b₂ : OrthonormalBasis (Fin r) ℝ Yᗮ := (stdOrthonormalBasis ℝ Yᗮ).reindex (finCongr hYp_dim)
    let w₁ : Fin r → EuclideanSpace ℝ (Fin n) := fun k ↦ (b₁ k : EuclideanSpace ℝ (Fin n))
    let w₂ : Fin r → EuclideanSpace ℝ (Fin n) := fun k ↦ (b₂ k : EuclideanSpace ℝ (Fin n))
    have hb₁_orth : Orthonormal ℝ w₁ :=
      ⟨fun k ↦ by rw [show ‖w₁ k‖ = ‖b₁ k‖ from rfl, b₁.orthonormal.1 k],
        fun i j hij ↦ by simpa only [Submodule.coe_inner] using b₁.orthonormal.2 hij⟩
    have hb₂_orth : Orthonormal ℝ w₂ :=
      ⟨fun k ↦ by rw [show ‖w₂ k‖ = ‖b₂ k‖ from rfl, b₂.orthonormal.1 k],
        fun i j hij ↦ by simpa only [Submodule.coe_inner] using b₂.orthonormal.2 hij⟩
    have hw_orth : Orthonormal ℝ (Sum.elim w₁ w₂) := by
      refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
      · rcases p with p | p; exacts [hb₁_orth.1 p, hb₂_orth.1 p]
      · rcases p with p | p <;> rcases q with q | q
        · exact hb₁_orth.2 fun h ↦ hpq (congrArg Sum.inl h)
        · rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
            (Submodule.coe_mem (b₂ q)) _ (Submodule.coe_mem (b₁ p))
        · exact (Submodule.mem_orthogonal' _ _).mp
            (Submodule.coe_mem (b₂ p)) _ (Submodule.coe_mem (b₁ q))
        · exact hb₂_orth.2 fun h ↦ hpq (congrArg Sum.inr h)
    have h_fischer := fischer_det_of_orthonormal_split (by omega : r + r = n) L w₁ w₂ hw_orth
    let U₁ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ w₁ k i
    let U₂ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ w₂ k i
    let B₁ := L * U₁; let B₂ := L * U₂
    have hB₁_psd : (B₁ᵀ * B₁).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self B₁
    have hB₂_psd : (B₂ᵀ * B₂).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self B₂
    have htr₁ : (B₁ᵀ * B₁).trace / r ≤ 2 * ‖u ⟨0, hn_pos⟩‖ ^ 2 := by
      have hle := trace_transpose_mul_le_of_orthonormal (by omega : 0 < r) B₁
        (fun j ↦ Φ (u j)) w₁ hb₁_orth
        (fun j k ↦ by simp [B₁, U₁, Matrix.mul_apply, L, Φ, PiLp.inner_apply, mul_comm])
        (fun j ↦ (hΦ_norm_le (u j)).trans (hu_le_u0 j))
      simpa [n, Nat.cast_mul, show (2 * (r : ℝ)) / r = 2 by field_simp] using hle
    have htr₂ : (B₂ᵀ * B₂).trace / r ≤ 2 * (Metric.kolmogorovWidth ℝ S r + ε) ^ 2 := by
      have hle := trace_transpose_mul_le_of_orthonormal (by omega : 0 < r) B₂
        (fun j ↦ Φ (u j - V.starProjection (u j))) w₂ hb₂_orth
        (fun j k ↦ by
          have horth_V : ⟪Φ (V.starProjection (u j)), w₂ k⟫_ℝ = 0 := by
            rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
              (Submodule.coe_mem (b₂ k)) _
              (hY₀Y ⟨V.starProjection (u j), Submodule.starProjection_apply_mem _ _, rfl⟩)
          have hB2jk : B₂ j k = ⟪Φ (u j), w₂ k⟫_ℝ := by
            simp [B₂, U₂, Matrix.mul_apply, L, Φ, PiLp.inner_apply, mul_comm]
          rw [hB2jk, map_sub, inner_sub_left, horth_V, sub_zero])
        (fun j ↦ (hΦ_norm_le _).trans (by
          rw [← Metric.infDist_eq_norm_sub_starProjection V (u j)]
          exact (Metric.infDist_le_worstApproxError
            (Metric.bddAbove_image_infDist_of_isBounded hS_bdd V) (hu.1 j)).trans hρ_lt.le))
      simpa [n, Nat.cast_mul, show (2 * (r : ℝ)) / r = 2 by field_simp] using hle
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hB₁_det : (B₁ᵀ * B₁).det ≤ (2 * ‖u ⟨0, hn_pos⟩‖ ^ 2) ^ r :=
      (hB₁_psd.det_le_trace_div_card_pow.trans_eq (by simp [Fintype.card_fin])).trans
        (pow_le_pow_left₀ (div_nonneg hB₁_psd.trace_nonneg hr_pos.le) htr₁ r)
    have hB₂_det : (B₂ᵀ * B₂).det ≤ (2 * (Metric.kolmogorovWidth ℝ S r + ε) ^ 2) ^ r :=
      (hB₂_psd.det_le_trace_div_card_pow.trans_eq (by simp [Fintype.card_fin])).trans
        (pow_le_pow_left₀ (div_nonneg hB₂_psd.trace_nonneg hr_pos.le) htr₂ r)
    have hdr_nn : 0 ≤ Metric.kolmogorovWidth ℝ S r + ε :=
      add_nonneg (Metric.kolmogorovWidth_nonneg ℝ S r) hε.le
    have hpow_le : σ_fin ^ (4 * r) ≤
        (Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + ε))) ^ (4 * r) := by
      have h1 : σ_fin ^ (4 * r) ≤ L.det ^ 2 := by
        rw [show 4 * r = n * 2 by simp [n]; ring, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hσ_fin_pos.le n) hσ_pow_le_det 2
      have h2 := mul_le_mul hB₁_det hB₂_det hB₂_psd.det_nonneg (pow_nonneg (by positivity) r)
      have h3 : (2 * ‖u ⟨0, hn_pos⟩‖ ^ 2) ^ r * (2 * (Metric.kolmogorovWidth ℝ S r + ε) ^ 2) ^ r =
          (Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + ε))) ^ (4 * r) := by
        rw [← mul_pow, show (2 * ‖u ⟨0, hn_pos⟩‖ ^ 2) * (2 * (Metric.kolmogorovWidth ℝ S r + ε) ^ 2)
          = ((Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + ε))) ^ 2) ^ 2 by
          rw [Real.sq_sqrt (by positivity)]; ring, ← pow_mul, ← pow_mul,
          show 2 * (2 * r) = 4 * r by ring]
      exact h1.trans (h_fischer.trans (h2.trans_eq h3))
    exact (pow_le_pow_iff_left₀ hσ_fin_pos.le (Real.sqrt_nonneg _) (by omega : 4 * r ≠ 0)).mp
      hpow_le
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hcont : Continuous fun t : ℝ ↦
      Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + t)) := by fun_prop
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) δ hδ
  have hlt_η : dist (η / 2) 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη
  have hbound := h_eps (η / 2) (half_pos hη)
  have hdist : |Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * (Metric.kolmogorovWidth ℝ S r + η / 2)) -
      Real.sqrt (2 * ‖u ⟨0, hn_pos⟩‖ * Metric.kolmogorovWidth ℝ S r)| < δ := by
    simpa [Real.dist_eq, add_zero] using hball hlt_η
  linarith [(abs_lt.mp hdist).2]
/-- Greedy Kolmogorov-width bound written in terms of `Metric.kolmogorovWidth ℝ S 0`. -/
theorem greedyWorstError_two_mul_le_width_zero {r : ℕ} (hr : 1 ≤ r) {S : Set H}
    (hS_bdd : Bornology.IsBounded S) {u : Fin (2 * r) → H} (hu : IsGreedySequenceOn S u) :
    Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤
      Real.sqrt (2 * Metric.kolmogorovWidth ℝ S 0 * Metric.kolmogorovWidth ℝ S r) := by
  have h0 := norm_zero_eq_kolmogorovWidth_zero (by omega : 0 < 2 * r) hS_bdd hu
  simpa [h0] using greedyWorstError_two_mul_le hr hS_bdd hu
/-- **Algebraic Kolmogorov-width decay corollary for greedy bases of arbitrary length `K : ℕ`**:
if `d_m(S) ≤ C₀ / (m + 1) ^ q`, then any `K`-step greedy sequence `u : Fin K → H` on `S` satisfies
`worstApproxError S (span (range u)) ≤ (√2 * (3 / 2) ^ (q / 2) * C₀) / (K / 2 + 1) ^ (q / 2)`. -/
theorem greedyWorstError_le_of_kolmogorovWidth_decay {K : ℕ} {S : Set H}
    (hS_bdd : Bornology.IsBounded S) {C₀ q : ℝ} (hC₀ : 0 ≤ C₀) (hq : 0 < q)
    (hdecay : ∀ m : ℕ, Metric.kolmogorovWidth ℝ S m ≤ C₀ / ((m : ℝ) + 1) ^ q)
    {u : Fin K → H} (hu : IsGreedySequenceOn S u) :
    Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀) / ((K : ℝ) / 2 + 1) ^ (q / 2) := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hd0 : Metric.worstApproxError S (⊥ : Submodule ℝ H) ≤ C₀ := by
    rw [Metric.worstApproxError_bot, ← Metric.kolmogorovWidth_zero ℝ hS_bdd]; simpa using hdecay 0
  rcases Nat.lt_trichotomy K 1 with hK0 | rfl | hK2
  · obtain rfl : K = 0 := Nat.lt_one_iff.mp hK0
    have hpow32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (q / 2) := Real.one_le_rpow (by norm_num) (by linarith)
    rw [show Submodule.span ℝ (Set.range u) = ⊥ by simp [Set.range_eq_empty]]
    simp only [Nat.cast_zero, zero_div, zero_add, Real.one_rpow, div_one]
    calc Metric.worstApproxError S (⊥ : Submodule ℝ H) ≤ C₀ := hd0
      _ = 1 * 1 * C₀ := by ring
      _ ≤ Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀ := by gcongr
  · have hanti : Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤ C₀ :=
      (Metric.worstApproxError_anti_subspace bot_le
        (Metric.bddAbove_image_infDist_of_isBounded hS_bdd ⊥)).trans hd0
    have h32_pos : (0 : ℝ) < (3 / 2 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [show ((1 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) by norm_num,
      show (Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀) / (3 / 2 : ℝ) ^ (q / 2) =
        Real.sqrt 2 * C₀ by field_simp [h32_pos.ne']]
    exact hanti.trans (by nlinarith)
  · set r : ℕ := K / 2; have h2r : 2 * r ≤ K := Nat.mul_div_le K 2
    let u' : Fin (2 * r) → H := fun j ↦ u (Fin.castLE h2r j)
    have hanti : Metric.worstApproxError S (Submodule.span ℝ (Set.range u)) ≤
        Metric.worstApproxError S (Submodule.span ℝ (Set.range u')) :=
      Metric.worstApproxError_anti_subspace (Submodule.span_mono (Set.range_comp_subset_range _ u))
        (Metric.bddAbove_image_infDist_of_isBounded hS_bdd _)
    have hbmppt := greedyWorstError_two_mul_le_width_zero (by omega : 1 ≤ r) hS_bdd (hu.prefix h2r)
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hprod_le : 2 * Metric.kolmogorovWidth ℝ S 0 * Metric.kolmogorovWidth ℝ S r ≤
        (2 * C₀ ^ 2) / ((r : ℝ) + 1) ^ q :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (by simpa using hdecay 0) zero_le_two) (hdecay r)
        (Metric.kolmogorovWidth_nonneg ℝ S r) (by positivity)).trans_eq (by ring)
    have hsqrt_le : Real.sqrt (2 * Metric.kolmogorovWidth ℝ S 0 * Metric.kolmogorovWidth ℝ S r) ≤
        (Real.sqrt 2 * C₀) / ((r : ℝ) + 1) ^ (q / 2) := by
      calc Real.sqrt (2 * Metric.kolmogorovWidth ℝ S 0 * Metric.kolmogorovWidth ℝ S r)
            ≤ Real.sqrt ((2 * C₀ ^ 2) / ((r : ℝ) + 1) ^ q) := Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt (2 * C₀ ^ 2) / Real.sqrt (((r : ℝ) + 1) ^ q) :=
            Real.sqrt_div (by positivity) _
        _ = (Real.sqrt 2 * C₀) / ((r : ℝ) + 1) ^ (q / 2) := by
              rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hC₀]; nth_rw 2 [Real.sqrt_eq_rpow]
              rw [← Real.rpow_mul hr1_pos.le, show q * (1 / 2 : ℝ) = q / 2 by ring]
    have hK_le_2r1 : (K : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ 2 * r + 1)
    have hK_half_le : (K : ℝ) / 2 + 1 ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
    have hK_half_pos : (0 : ℝ) < (K : ℝ) / 2 + 1 := by positivity
    have hinv_le : 1 / ((r : ℝ) + 1) ^ (q / 2) ≤
        (3 / 2 : ℝ) ^ (q / 2) / ((K : ℝ) / 2 + 1) ^ (q / 2) := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hr1_pos _) (Real.rpow_pos_of_pos hK_half_pos _),
        one_mul]
      exact (Real.rpow_le_rpow hK_half_pos.le hK_half_le (by linarith)).trans_eq
        (Real.mul_rpow (by norm_num) hr1_pos.le)
    calc Metric.worstApproxError S (Submodule.span ℝ (Set.range u))
          ≤ (Real.sqrt 2 * C₀) / ((r : ℝ) + 1) ^ (q / 2) := hanti.trans (hbmppt.trans hsqrt_le)
      _ = (Real.sqrt 2 * C₀) * (1 / ((r : ℝ) + 1) ^ (q / 2)) := (mul_one_div _ _).symm
      _ ≤ (Real.sqrt 2 * C₀) * ((3 / 2 : ℝ) ^ (q / 2) / ((K : ℝ) / 2 + 1) ^ (q / 2)) :=
            mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (Real.sqrt_nonneg _) hC₀)
      _ = (Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀) / ((K : ℝ) / 2 + 1) ^ (q / 2) := by ring
end BmpptCore
/-- **Training-set discretization transfer**: if `S_train` is `ε_train`-dense in `M`
(`0 ≤ ε_train`), then `worstApproxError M W ≤ worstApproxError S_train W + ε_train`. -/
theorem worstApproxError_le_worstApproxError_add_of_dense {M S_train : Set H}
    (W : Submodule ℝ H) {ε_train : ℝ} (hε : 0 ≤ ε_train)
    (hbdd : BddAbove ((fun x ↦ Metric.infDist x (W : Set H)) '' S_train))
    (hdense : ∀ w ∈ M, ∃ v ∈ S_train, ‖w - v‖ ≤ ε_train) :
    Metric.worstApproxError M W ≤ Metric.worstApproxError S_train W + ε_train := by
  refine Metric.worstApproxError_le (add_nonneg (Metric.worstApproxError_nonneg S_train W) hε) ?_
  intro w hw; obtain ⟨v, hv, hdist⟩ := hdense w hw
  calc Metric.infDist w (W : Set H) ≤ Metric.infDist v (W : Set H) + dist w v :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ Metric.worstApproxError S_train W + ε_train := by
      rw [dist_eq_norm]; exact add_le_add (Metric.infDist_le_worstApproxError hbdd hv) hdist
/-- Bounded-set version of `worstApproxError_le_worstApproxError_add_of_dense`. -/
theorem worstApproxError_le_worstApproxError_add_of_isBounded_dense {M S_train : Set H}
    (W : Submodule ℝ H) (hS_bdd : Bornology.IsBounded S_train) {ε_train : ℝ}
    (hε : 0 ≤ ε_train) (hdense : ∀ w ∈ M, ∃ v ∈ S_train, ‖w - v‖ ≤ ε_train) :
    Metric.worstApproxError M W ≤ Metric.worstApproxError S_train W + ε_train :=
  worstApproxError_le_worstApproxError_add_of_dense W hε
    (Metric.bddAbove_image_infDist_of_isBounded hS_bdd W) hdense
/-- Pointwise low-fidelity projection error bound transferred from an `ε_train`-dense training set
with greedy node selection and Kolmogorov-width decay. -/
theorem norm_bifidelityProjErr_le_of_greedy_dense {Z : Type*} {K : ℕ}
    {uL : Z → H} {γ : Fin K → Z} (hG : (bifidelityGram uL γ).PosDef)
    {M S_train : Set H} (hS_bdd : Bornology.IsBounded S_train)
    {C₀ q ε_train : ℝ} (hC₀ : 0 ≤ C₀) (hq : 0 < q) (hε : 0 ≤ ε_train)
    (hdecay : ∀ m : ℕ, Metric.kolmogorovWidth ℝ S_train m ≤ C₀ / ((m : ℝ) + 1) ^ q)
    (hgreedy : IsGreedySequenceOn S_train (uL ∘ γ))
    (hdense : ∀ w ∈ M, ∃ v ∈ S_train, ‖w - v‖ ≤ ε_train)
    (hM_bdd : BddAbove ((fun x ↦ Metric.infDist x
      (Submodule.span ℝ (Set.range (uL ∘ γ)) : Set H)) '' M))
    {z : Z} (hz : uL z ∈ M) :
    ‖bifidelityProjErr uL γ z‖ ≤
      (Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀) / ((K : ℝ) / 2 + 1) ^ (q / 2) + ε_train := by
  let W := Submodule.span ℝ (Set.range (uL ∘ γ))
  rw [bifidelityProjErr_apply, norm_sub_bifidelityLowProj_eq_infDist hG z]
  calc Metric.infDist (uL z) (W : Set H) ≤ Metric.worstApproxError M W :=
      Metric.infDist_le_worstApproxError hM_bdd hz
    _ ≤ Metric.worstApproxError S_train W + ε_train :=
      worstApproxError_le_worstApproxError_add_of_isBounded_dense W hS_bdd hε hdense
    _ ≤ (Real.sqrt 2 * (3 / 2 : ℝ) ^ (q / 2) * C₀) / ((K : ℝ) / 2 + 1) ^ (q / 2) + ε_train :=
      add_le_add_left (greedyWorstError_le_of_kolmogorovWidth_decay hS_bdd hC₀ hq
        hdecay hgreedy) ε_train
end GreedyKolmogorov

/-! ### 4. Concrete Non-Vacuity and Non-Greedy Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: exhibits a non-diagonal
positive-definite `2 × 2` Gram matrix (`0 < bifidelityGramMinEig`), exact nodal high-fidelity
recovery `u^B(γ k) = u^H(γ k)`, and strict off-node error improvement. -/
theorem bifidelity_nonvacuity_witness_fin_two :
    ∃ (uL uH : ℝ → EuclideanSpace ℝ (Fin 2)) (γ : Fin 2 → ℝ),
      (bifidelityGram uL γ).PosDef ∧ 0 < bifidelityGramMinEig uL γ ∧
      (∀ k : Fin 2, bifidelitySurrogate uL uH γ (γ k) = uH (γ k)) ∧
      ‖uH (1 / 2) - bifidelitySurrogate uL uH γ (1 / 2)‖ < ‖uH (1 / 2) - uL (1 / 2)‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let uL : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ e₀ + z • e₁
  let uH : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (2 : ℝ) • e₀ + (3 * z + (1 / 4 : ℝ) * z * (1 - z)) • e₁
  let γ : Fin 2 → ℝ := ![0, 1]
  have hli : LinearIndependent ℝ (uL ∘ γ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    have hc1 := congr_fun (congr_arg WithLp.ofLp hc) 1
    rw [Fin.sum_univ_two] at hc0 hc1
    simp only [Function.comp_apply, uL, γ, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, smul_eq_mul] at hc0 hc1
    norm_num at hc0 hc1; fin_cases i <;> dsimp <;> linarith
  have hG := (linearIndependent_iff_posDef_bifidelityGram uL γ).mp hli
  have hlam := (bifidelityGramMinEig_pos_iff_posDef (by norm_num : 0 < 2) uL γ).mpr hG
  have hc_half : bifidelityCoeff uL γ (1 / 2) = ![(1 / 2 : ℝ), (1 / 2 : ℝ)] := by
    refine ((bifidelityGram_mulVec_eq_bifidelityRhs_iff hG (1 / 2) ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).mp
      ?_).symm
    ext i; fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bifidelityGram_apply,
        bifidelityRhs_apply, uL, γ, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_left, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]; norm_num
  have herr_B : ‖uH (1 / 2) - bifidelitySurrogate uL uH γ (1 / 2)‖ = 1 / 16 := by
    have hsub : uH (1 / 2) - bifidelitySurrogate uL uH γ (1 / 2) = (1 / 16 : ℝ) • e₁ := by
      rw [bifidelitySurrogate_apply, hc_half, Fin.sum_univ_two]
      simp only [uH, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e₁‖ = 1 by
      simp [e₁, PiLp.norm_single], mul_one]
  have herr_L : (1 : ℝ) ≤ ‖uH (1 / 2) - uL (1 / 2)‖ := by
    have h0 : (uH (1 / 2) - uL (1 / 2)) 0 = 1 := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, uH, uL, e₀, e₁,
        PiLp.single_apply, Fin.isValue]; norm_num
    calc (1 : ℝ) = ‖(uH (1 / 2) - uL (1 / 2)) 0‖ := by rw [h0, norm_one]
      _ ≤ ‖uH (1 / 2) - uL (1 / 2)‖ := PiLp.norm_apply_le _ 0
  exact ⟨uL, uH, γ, hG, hlam, fun k ↦ bifidelitySurrogate_node hG uH k, by linarith⟩

/-- Concrete sharpness counterexample for non-greedy selection in `EuclideanSpace ℝ (Fin 2)`:
on `M = Metric.closedBall 0 1` (`kolmogorovWidth ℝ M m = 0` for `m ≥ 2`), choosing `γ` from an
incomplete slice `Γ ⊂ M` gives a positive-definite `1 × 1` Gram matrix yet fails
`IsGreedySequenceOn M` and leaves `worstApproxError M (span (uL '' range γ)) ≥ 1`. -/
theorem bifidelity_nongreedy_sharpness_witness_fin_two :
    ∃ (M Γ : Set (EuclideanSpace ℝ (Fin 2))) (uL : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) (γ : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Γ ⊂ M ∧ (∀ k : Fin 1, γ k ∈ Γ) ∧
      (∀ m : ℕ, 2 ≤ m → Metric.kolmogorovWidth ℝ M m = 0) ∧
      (bifidelityGram uL γ).PosDef ∧ ¬ IsGreedySequenceOn M (uL ∘ γ) ∧
      1 ≤ Metric.worstApproxError M (Submodule.span ℝ (uL '' Set.range γ)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let M : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Γ : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ 0 ((1 / 2 : ℝ) • e₀)
  let γ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (1 / 2 : ℝ) • e₀
  have hΓ_sub : Γ ⊆ M := by
    rintro x hx; dsimp only [Γ] at hx; rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp only [M, Metric.mem_closedBall, dist_zero_right, zero_add, sub_zero, norm_smul,
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm,
      mul_one]; linarith [ht.2]
  have he₁_M : e₁ ∈ M := by simp [M, he₁_norm]
  have he₁_nmem_Γ : e₁ ∉ Γ := fun h ↦ by
    dsimp only [Γ] at h; rw [segment_eq_image'] at h; rcases h with ⟨t, _, ht⟩
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
    simp only [zero_add, sub_zero, PiLp.smul_apply, e₀, e₁, PiLp.single_apply, Fin.isValue]
      at hcoord; norm_num at hcoord
  have hli : LinearIndependent ℝ (id ∘ γ) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simp only [Fin.sum_univ_one, Function.comp_apply, id_eq, γ, PiLp.smul_apply, e₀,
      PiLp.single_apply, Fin.isValue, PiLp.zero_apply, smul_eq_mul] at hc0
    norm_num at hc0; fin_cases k; exact hc0
  have hnot_greedy : ¬ IsGreedySequenceOn M ((id : EuclideanSpace ℝ (Fin 2) → _) ∘ γ) := fun h ↦ by
    have hempty : {i : Fin 1 | i < 0} = ∅ := by ext i; simp
    have h0 := h.2 0 e₁ he₁_M
    simp only [hempty, Set.image_empty, Submodule.span_empty, Submodule.bot_coe,
      Metric.infDist_singleton, dist_zero_right, Function.comp_apply, id_eq, γ, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he₀_norm, he₁_norm, mul_one] at h0
    norm_num at h0
  let W := Submodule.span ℝ ((id : EuclideanSpace ℝ (Fin 2) → _) '' Set.range γ)
  have herr : 1 ≤ Metric.worstApproxError M W := by
    have hbdd := Metric.bddAbove_image_infDist_of_isBounded
      (Metric.isBounded_closedBall : Bornology.IsBounded M) W
    have hinf : Metric.infDist e₁ (W : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
      have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ
        ((Set.finite_range γ).image id)
      rw [Metric.infDist_eq_norm_sub_starProjection W e₁]
      have hproj0 : W.starProjection e₁ = 0 := by
        refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero W.zero_mem fun w hw ↦ ?_
        rw [sub_zero]
        refine Submodule.span_induction (p := fun w _ ↦ ⟪e₁, w⟫_ℝ = 0) ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun c _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        simp [γ, e₀, e₁, real_inner_smul_right, EuclideanSpace.inner_single_right]
      rw [hproj0, sub_zero, he₁_norm]
    exact hinf.symm.le.trans (Metric.infDist_le_worstApproxError hbdd he₁_M)
  exact ⟨M, Γ, id, γ, ⟨hΓ_sub, fun hsub ↦ he₁_nmem_Γ (hsub he₁_M)⟩,
    fun _ ↦ right_mem_segment ℝ 0 ((1 / 2 : ℝ) • e₀),
    fun m hm ↦ Metric.kolmogorovWidth_eq_zero_of_finrank_le ℝ M
      (by rw [finrank_euclideanSpace_fin]; exact hm),
    (linearIndependent_iff_posDef_bifidelityGram id γ).mp hli, hnot_greedy, herr⟩
end Witnesses
end PaperLib.ReducedOrder
