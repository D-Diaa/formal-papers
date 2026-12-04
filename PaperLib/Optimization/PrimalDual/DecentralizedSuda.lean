/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.FirstOrder.DecentralizedGradientTracking
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Primal-Dual SUDA Framework, Decentralized Scheme Realizations, and Modal Spectral Contractions

This module develops the primal-dual SUDA (Symmetric Unified Decentralized Algorithm) framework
over an arbitrary finite agent network `V` and real inner product space `E`, its gradient-tracking
coordinate reformulation, exact two-step reductions and trajectory equivalences for standard
decentralized optimization methods (ED, EXTRA, ATC-GT, Semi-ATC-GT, and Non-ATC-GT), and explicit
$2 \times 2$ modal fiber similarity diagonalizations and operator-norm contraction bounds:

1. **SUDA step, gradient-tracking transform, and Kronecker linearity**:
   `Optimization.PrimalDual.sudaStep`, `Optimization.PrimalDual.sudaTrack`, continuous Kronecker
   linearity lemmas (`kronIdCLM_id`, `kronIdCLM_mul`, `kronIdCLM_sub`, `kronIdCLM_add`,
   `kronIdCLM_smul`), exact coordinate-transformed step identities (`sudaTrackStep_fst`,
   `sudaTrackStep_snd`), empirical mean preservation (`nodeMean_sudaStep_fst`), initialization
   (`sudaStep_init_fst`), and two-step primal recurrence (`sudaStep_twoStep_fst`).
2. **Realizations of standard decentralized schemes**:
   Laplacian positive semidefiniteness `one_sub_posSemidef_of_isDoublyStochastic_isSymm`,
   CFC square-root identity `cfc_sqrt_one_sub_sq`, the five-scheme classification
   `SudaScheme` with coefficient matrices `sudaMatA`, `sudaMatB`, `sudaMatC`, exact two-step
   reductions for ED, EXTRA, ATC-GT, Semi-ATC-GT, and Non-ATC-GT, and full trajectory
   equivalences with `(x_k, h_k)` gradient-tracking iterations.
3. **$2 \times 2$ modal error fiber and spectral contraction bounds**:
   `sudaFiber`, explicit characteristic polynomial `charpoly_sudaFiber`, similarity to
   `Matrix.realModalBlock` for ED/EXTRA with exact contraction `√λ < 1` and operator-norm bounds
   `‖O‖ ≤ √2`, `‖O⁻¹‖ ≤ √(2 / λ)`, upper-triangular similarity for GT on `0 ≤ λ ≤ ρ < 1` with
   contraction `≤ (1 + ρ) / 2 < 1` and explicit `O(1)` conditioning bounds, and general GT
   contraction on `-1 < λ < 1` with rate `≤ (1 + |λ|) / 2 < 1`.
4. **Nontrivial witnesses and sharpness counterexamples**:
   a positive `Fin 2` witness satisfying all PSD, doubly stochastic, and contraction properties,
   refutation of the two-step identity when `B = (1 - W) ^ 2` (`gt_squared_b_counterexample`),
   and modal non-contractibility of ED when `W` has a negative eigenvalue
   (`ed_non_psd_not_contraction`).

## Main declarations

- **SUDA step & coordinate transform**: `Optimization.PrimalDual.kronIdCLM_id`,
  `Optimization.PrimalDual.kronIdCLM_mul`, `Optimization.PrimalDual.kronIdCLM_sub`,
  `Optimization.PrimalDual.kronIdCLM_add`, `Optimization.PrimalDual.kronIdCLM_smul`,
  `Optimization.PrimalDual.sudaStep`, `Optimization.PrimalDual.sudaTrack` (with `_def`, `@[simp]`
  `_apply`, `_fst`, `_snd`), `Optimization.PrimalDual.sudaTrackStep_fst`,
  `Optimization.PrimalDual.sudaTrackStep_snd`, `Optimization.PrimalDual.nodeMean_sudaStep_fst`,
  `Optimization.PrimalDual.nodeMean_sudaStep_fst_of_isDoublyStochastic`,
  `Optimization.PrimalDual.sudaStep_init_fst`, `Optimization.PrimalDual.sudaStep_twoStep_fst`.
- **Scheme realizations & GT equivalences**:
  `Optimization.PrimalDual.one_sub_posSemidef_of_isDoublyStochastic_isSymm`,
  `Optimization.PrimalDual.cfc_sqrt_one_sub_sq`, `Optimization.PrimalDual.SudaScheme`,
  `Optimization.PrimalDual.sudaMatA`, `Optimization.PrimalDual.sudaMatB`,
  `Optimization.PrimalDual.sudaMatC` (with `_def`, `_apply`, and per-constructor `@[simp]`
  lemmas), `Optimization.PrimalDual.ed_twoStep_fst`, `Optimization.PrimalDual.extra_twoStep_fst`,
  `Optimization.PrimalDual.atcGt_twoStep_fst`, `Optimization.PrimalDual.semiAtcGt_twoStep_fst`,
  `Optimization.PrimalDual.nonAtcGt_twoStep_fst`, `Optimization.PrimalDual.sudaTrajectory`,
  `Optimization.PrimalDual.atcGtIter`, `Optimization.PrimalDual.semiAtcGtIter`,
  `Optimization.PrimalDual.nonAtcGtIter` (with `_def`, `_apply`, and `@[simp]` `_zero`, `_succ`),
  `Optimization.PrimalDual.suda_atcGt_eq_atcGtIter`,
  `Optimization.PrimalDual.suda_semiAtcGt_eq_semiAtcGtIter`,
  `Optimization.PrimalDual.suda_nonAtcGt_eq_nonAtcGtIter`.
- **Modal error fiber & contraction bounds**: `Optimization.PrimalDual.sudaFiber`,
  `Optimization.PrimalDual.charpoly_sudaFiber`, `Optimization.PrimalDual.edTransform`,
  `Optimization.PrimalDual.isUnit_det_edTransform`, `Optimization.PrimalDual.ed_fiber_similarity`,
  `Optimization.PrimalDual.ed_fiber_contraction`,
  `Optimization.PrimalDual.l2_opNorm_edTransform_le`,
  `Optimization.PrimalDual.l2_opNorm_inv_edTransform_le`, `Optimization.PrimalDual.gtTransform`,
  `Optimization.PrimalDual.isUnit_det_gtTransform`, `Optimization.PrimalDual.gt_fiber_similarity`,
  `Optimization.PrimalDual.gt_fiber_contraction`,
  `Optimization.PrimalDual.l2_opNorm_gtTransform_le`,
  `Optimization.PrimalDual.l2_opNorm_inv_gtTransform_le`,
  `Optimization.PrimalDual.gtGeneralTransform`,
  `Optimization.PrimalDual.isUnit_det_gtGeneralTransform`,
  `Optimization.PrimalDual.gt_fiber_similarity_general`,
  `Optimization.PrimalDual.gt_fiber_contraction_general`,
  `Optimization.PrimalDual.l2_opNorm_gtGeneralTransform_le` (with `_def` and `@[simp]` `_apply`).
- **Witnesses & counterexamples**: `Optimization.PrimalDual.finTwo_suda_positive_witness`,
  `Optimization.PrimalDual.gt_squared_b_counterexample`,
  `Optimization.PrimalDual.ed_non_psd_not_contraction`,
  `Optimization.PrimalDual.ed_fiber_neg_one_third_not_contraction`.
-/

@[expose] public section

open Matrix Optimization Polynomial
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

namespace Optimization.PrimalDual

/-! ### 1. Primal-Dual SUDA Step and Gradient-Tracking Coordinate Transform -/

section KroneckerAndSudaStep

variable {V ι ι' ι'' E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Identity law for `Matrix.kronIdCLM`: `kronIdCLM 1 = ContinuousLinearMap.id ℝ _`. -/
theorem kronIdCLM_id [Fintype V] [DecidableEq V] :
    kronIdCLM (E := E) (1 : Matrix V V ℝ) = ContinuousLinearMap.id ℝ (PiLp 2 fun _ : V ↦ E) := by
  ext x i
  simp [kronIdCLM_apply]

/-- Multiplicative composition law for `Matrix.kronIdCLM`. -/
theorem kronIdCLM_mul [Fintype ι] [Fintype ι'] [Fintype ι'']
    (A : Matrix ι'' ι' ℝ) (B : Matrix ι' ι ℝ) :
    kronIdCLM (E := E) (A * B) = (kronIdCLM A).comp (kronIdCLM B) := by
  ext x i''
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, kronIdCLM_apply]
  rw [← LinearMap.comp_apply, ← kronIdMap_mul]

/-- Subtractivity of `Matrix.kronIdCLM` in the matrix argument. -/
theorem kronIdCLM_sub [Fintype ι] [Fintype ι'] (A B : Matrix ι' ι ℝ) :
    kronIdCLM (E := E) (A - B) = kronIdCLM A - kronIdCLM B := by
  ext x i'
  simp only [sub_apply, kronIdCLM_apply]
  rw [kronIdMap_sub, LinearMap.sub_apply]

/-- Additivity of `Matrix.kronIdCLM` in the matrix argument. -/
theorem kronIdCLM_add [Fintype ι] [Fintype ι'] (A B : Matrix ι' ι ℝ) :
    kronIdCLM (E := E) (A + B) = kronIdCLM A + kronIdCLM B := by
  ext x i'
  simp only [add_apply, kronIdCLM_apply]
  rw [kronIdMap_add, LinearMap.add_apply]

/-- Scalar homogeneity of `Matrix.kronIdCLM` in the matrix argument. -/
theorem kronIdCLM_smul [Fintype ι] [Fintype ι'] (c : ℝ) (A : Matrix ι' ι ℝ) :
    kronIdCLM (E := E) (c • A) = c • kronIdCLM A := by
  ext x i'
  simp only [smul_apply, kronIdCLM_apply]
  rw [kronIdMap_smul, LinearMap.smul_apply]

/-- One primal-dual SUDA iteration `(x⁺, d⁺)` with communication matrices `A B C`, stepsize `α`,
gradient vector `g`, primal state `x`, and dual accumulator `d`. -/
noncomputable def sudaStep [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x d : PiLp 2 fun _ : V ↦ E) : (PiLp 2 fun _ : V ↦ E) × (PiLp 2 fun _ : V ↦ E) :=
  (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d,
    d + kronIdCLM B (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d))

/-- Definitional expansion of `Optimization.PrimalDual.sudaStep`. -/
theorem sudaStep_def [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x d : PiLp 2 fun _ : V ↦ E) :
    sudaStep A B C α g x d =
      (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d,
        d + kronIdCLM B (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d)) := rfl

/-- Evaluation formula for `Optimization.PrimalDual.sudaStep`. -/
@[simp, grind =]
theorem sudaStep_apply [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x d : PiLp 2 fun _ : V ↦ E) :
    sudaStep A B C α g x d =
      (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d,
        d + kronIdCLM B (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d)) := rfl

/-- Primal component of `Optimization.PrimalDual.sudaStep`. -/
theorem sudaStep_fst [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x d : PiLp 2 fun _ : V ↦ E) :
    (sudaStep A B C α g x d).1 = kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d := rfl

/-- Dual component of `Optimization.PrimalDual.sudaStep`. -/
theorem sudaStep_snd [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x d : PiLp 2 fun _ : V ↦ E) :
    (sudaStep A B C α g x d).2 = d + kronIdCLM B (sudaStep A B C α g x d).1 := rfl

/-- Gradient-tracking coordinate transform `B (d - B x) + α A gRef` associated with SUDA. -/
noncomputable def sudaTrack [Fintype V] (B A : Matrix V V ℝ) (α : ℝ)
    (gRef x d : PiLp 2 fun _ : V ↦ E) : PiLp 2 fun _ : V ↦ E :=
  kronIdCLM B (d - kronIdCLM B x) + α • kronIdCLM A gRef

/-- Definitional expansion of `Optimization.PrimalDual.sudaTrack`. -/
theorem sudaTrack_def [Fintype V] (B A : Matrix V V ℝ) (α : ℝ)
    (gRef x d : PiLp 2 fun _ : V ↦ E) :
    sudaTrack B A α gRef x d = kronIdCLM B (d - kronIdCLM B x) + α • kronIdCLM A gRef := rfl

/-- Evaluation formula for `Optimization.PrimalDual.sudaTrack`. -/
@[simp, grind =]
theorem sudaTrack_apply [Fintype V] (B A : Matrix V V ℝ) (α : ℝ)
    (gRef x d : PiLp 2 fun _ : V ↦ E) :
    sudaTrack B A α gRef x d = kronIdCLM B (d - kronIdCLM B x) + α • kronIdCLM A gRef := rfl

/-- Transformed primal update identity for `sudaStep` in terms of `sudaTrack`. -/
theorem sudaTrackStep_fst [Fintype V] [DecidableEq V] {A B C : Matrix V V ℝ} {α : ℝ}
    {gObs gRef x d xNext dNext : PiLp 2 fun _ : V ↦ E}
    (hstep : (xNext, dNext) = sudaStep A B C α gObs x d) :
    xNext = kronIdCLM (C - B ^ 2) x - sudaTrack B A α gRef x d -
      α • kronIdCLM A (gObs - gRef) := by
  have hx : xNext = kronIdCLM C x - α • kronIdCLM A gObs - kronIdCLM B d := by
    simpa [sudaStep_apply] using congrArg Prod.fst hstep
  rw [hx, sq, kronIdCLM_sub, kronIdCLM_mul, sub_apply,
    ContinuousLinearMap.comp_apply, sudaTrack_apply, map_sub, map_sub, smul_sub]
  abel

/-- Transformed tracker update identity for `sudaTrack` across one `sudaStep`. -/
theorem sudaTrackStep_snd [Fintype V] [DecidableEq V] {A B C : Matrix V V ℝ} {α : ℝ}
    {gObs gRef gRefNext x d xNext dNext : PiLp 2 fun _ : V ↦ E}
    (hstep : (xNext, dNext) = sudaStep A B C α gObs x d) :
    sudaTrack B A α gRefNext xNext dNext =
      sudaTrack B A α gRef x d + kronIdCLM (B ^ 2) x + α • kronIdCLM A (gRefNext - gRef) := by
  have hx : xNext = kronIdCLM C x - α • kronIdCLM A gObs - kronIdCLM B d := by
    simpa [sudaStep_apply] using congrArg Prod.fst hstep
  have hd : dNext = d + kronIdCLM B xNext := by
    simpa [sudaStep_apply, hx] using congrArg Prod.snd hstep
  rw [sudaTrack_apply, hd, add_sub_cancel_right, sudaTrack_apply, sq, kronIdCLM_mul,
    ContinuousLinearMap.comp_apply, map_sub, map_sub, smul_sub]
  abel

private lemma sum_kronIdCLM_of_colSum_eq_one [Fintype V] {M : Matrix V V ℝ}
    (hM : ∀ j, ∑ i, M i j = 1) (x : PiLp 2 fun _ : V ↦ E) :
    ∑ i, (kronIdCLM M x).ofLp i = ∑ j, x.ofLp j := by
  simp only [kronIdCLM_apply, kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hM j, one_smul]

private lemma nodeMean_kronIdCLM_of_vecMul_one [Fintype V] {M : Matrix V V ℝ}
    (hM : (1 : V → ℝ) ᵥ* M = 1) (x : PiLp 2 fun _ : V ↦ E) :
    nodeMean (kronIdCLM M x).ofLp = nodeMean x.ofLp := by
  have hcol : ∀ j, ∑ i, M i j = 1 := fun j ↦ by
    simpa [vecMul, dotProduct] using congrFun hM j
  rw [nodeMean_apply, sum_kronIdCLM_of_colSum_eq_one hcol x, ← nodeMean_apply]

private lemma nodeMean_kronIdCLM_of_vecMul_zero [Fintype V] {M : Matrix V V ℝ}
    (hM : (1 : V → ℝ) ᵥ* M = 0) (x : PiLp 2 fun _ : V ↦ E) :
    nodeMean (kronIdCLM M x).ofLp = 0 := by
  have hcol : ∀ j, ∑ i, M i j = 0 := fun j ↦ by
    simpa [vecMul, dotProduct] using congrFun hM j
  rw [nodeMean_apply]
  have hsum : ∑ i, (kronIdCLM M x).ofLp i = 0 := by
    simp only [kronIdCLM_apply, kronIdMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_smul, hcol j, zero_smul]
  rw [hsum, smul_zero]

/-- Empirical mean preservation of `sudaStep` under column-sum conditions `(1 ᵥ* A = 1)`,
`(1 ᵥ* C = 1)`, and `(1 ᵥ* B = 0)`. -/
theorem nodeMean_sudaStep_fst [Fintype V] {A B C : Matrix V V ℝ}
    (hA : (1 : V → ℝ) ᵥ* A = 1) (hC : (1 : V → ℝ) ᵥ* C = 1) (hB : (1 : V → ℝ) ᵥ* B = 0)
    (α : ℝ) (g x d : PiLp 2 fun _ : V ↦ E) :
    nodeMean (sudaStep A B C α g x d).1.ofLp = nodeMean x.ofLp - α • nodeMean g.ofLp := by
  rw [sudaStep_fst]
  have hsub1 : (kronIdCLM C x - α • kronIdCLM A g - kronIdCLM B d).ofLp =
      (kronIdCLM C x).ofLp - α • (kronIdCLM A g).ofLp - (kronIdCLM B d).ofLp := rfl
  rw [hsub1, nodeMean_sub, nodeMean_sub, nodeMean_smul,
    nodeMean_kronIdCLM_of_vecMul_one hC x, nodeMean_kronIdCLM_of_vecMul_one hA g,
    nodeMean_kronIdCLM_of_vecMul_zero hB d, sub_zero]

/-- Empirical mean preservation of `sudaStep` when `A` and `C` are doubly stochastic and `B` has
zero column sums. -/
theorem nodeMean_sudaStep_fst_of_isDoublyStochastic [Fintype V]
    {A B C : Matrix V V ℝ} (hA : A.IsDoublyStochastic) (hC : C.IsDoublyStochastic)
    (hB : ∀ j, ∑ i, B i j = 0) (α : ℝ) (g x d : PiLp 2 fun _ : V ↦ E) :
    nodeMean (sudaStep A B C α g x d).1.ofLp = nodeMean x.ofLp - α • nodeMean g.ofLp := by
  refine nodeMean_sudaStep_fst ?_ ?_ ?_ α g x d <;> ext j
  · simpa [vecMul, dotProduct] using hA.colSum_eq_one j
  · simpa [vecMul, dotProduct] using hC.colSum_eq_one j
  · simpa [vecMul, dotProduct] using hB j

/-- First primal update when initialized at `d = 0`. -/
theorem sudaStep_init_fst [Fintype V] (A B C : Matrix V V ℝ) (α : ℝ)
    (g x : PiLp 2 fun _ : V ↦ E) :
    (sudaStep A B C α g x 0).1 = kronIdCLM C x - α • kronIdCLM A g := by
  simp [sudaStep_apply]

/-- Two-step primal recurrence obtained by eliminating the dual accumulator between two
consecutive `sudaStep` updates. -/
theorem sudaStep_twoStep_fst [Fintype V] [DecidableEq V] {A B C : Matrix V V ℝ} {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) = sudaStep A B C α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) = sudaStep A B C α g₁ x₁ d₁) :
    x₂ = kronIdCLM (1 - B ^ 2 + C) x₁ - kronIdCLM C x₀ - α • kronIdCLM A (g₁ - g₀) := by
  have hx₁ : x₁ = kronIdCLM C x₀ - α • kronIdCLM A g₀ - kronIdCLM B d₀ := by
    simpa [sudaStep_apply] using congrArg Prod.fst h₁
  have hd₁ : d₁ = d₀ + kronIdCLM B x₁ := by
    simpa [sudaStep_apply, hx₁] using congrArg Prod.snd h₁
  have hx₂ : x₂ = kronIdCLM C x₁ - α • kronIdCLM A g₁ - kronIdCLM B d₁ := by
    simpa [sudaStep_apply] using congrArg Prod.fst h₂
  have hBd₀ : kronIdCLM B d₀ = kronIdCLM C x₀ - α • kronIdCLM A g₀ - x₁ := by
    rw [hx₁]; abel
  rw [hx₂, hd₁, map_add, hBd₀, kronIdCLM_add, kronIdCLM_sub, kronIdCLM_id, sq, kronIdCLM_mul]
  simp only [add_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_sub, smul_sub]
  abel

end KroneckerAndSudaStep

/-! ### 2. Realizations of Standard Decentralized Schemes (ED, EXTRA, GT Variants) -/

section SchemeRealizations

variable {V E : Type*}

/-- If `W` is symmetric and doubly stochastic, then the normalized Laplacian `1 - W` is positive
semidefinite. -/
theorem one_sub_posSemidef_of_isDoublyStochastic_isSymm [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) (hDS : W.IsDoublyStochastic) :
    (1 - W).PosSemidef := by
  have hHerm : (1 - W).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one,
      hSymm.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hid : v ⬝ᵥ ((1 - W) *ᵥ v) = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (v i - v j) ^ 2 := by
    have hsplit : ∑ i, ∑ j, W i j * (v i - v j) ^ 2 =
        (∑ i, (∑ j, W i j) * v i ^ 2) - 2 * (∑ i, ∑ j, W i j * v i * v j) +
          (∑ j, (∑ i, W i j) * v j ^ 2) := by
      have hterm : ∀ i j : V,
          W i j * (v i - v j) ^ 2 =
            W i j * v i ^ 2 - 2 * (W i j * v i * v j) + W i j * v j ^ 2 := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i : V, ∑ j : V, W i j * v i ^ 2 =
          ∑ i : V, (∑ j : V, W i j) * v i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      have h2 : ∑ i : V, ∑ j : V, 2 * (W i j * v i * v j) =
          2 * ∑ i : V, ∑ j : V, W i j * v i * v j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      have h3 : ∑ i : V, ∑ j : V, W i j * v j ^ 2 =
          ∑ j : V, (∑ i : V, W i j) * v j ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      rw [h1, h2, h3]
    rw [hsplit]
    simp_rw [hDS.rowSum_eq_one, hDS.colSum_eq_one, one_mul]
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
    simp only [dotProduct, Matrix.mulVec]
    have hsq : ∑ x : V, v x * v x = ∑ x : V, v x ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    have hcross : ∑ x : V, v x * ∑ x_1 : V, W x x_1 * v x_1 =
        ∑ i : V, ∑ j : V, W i j * v i * v j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq, hcross]
    ring
  rw [star_trivial, hid]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hDS.nonneg i j) (sq_nonneg _))

/-- If `1 - W` is positive semidefinite, then its CFC square root satisfies
`(CFC.sqrt (1 - W)) ^ 2 = 1 - W`. -/
theorem cfc_sqrt_one_sub_sq [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hpsd : (1 - W).PosSemidef) :
    (CFC.sqrt (1 - W)) ^ 2 = 1 - W := by
  rw [sq]
  exact CFC.sqrt_mul_sqrt_self (1 - W) hpsd.nonneg

/-- Standard decentralized primal-dual optimization schemes realized as SUDA instances. -/
inductive SudaScheme : Type
  | /-- Exact Diffusion (ED). -/
    ed
  | /-- Exact First-Order Algorithm (EXTRA). -/
    extra
  | /-- Adapt-Then-Combine Gradient Tracking (ATC-GT). -/
    atcGt
  | /-- Semi-ATC Gradient Tracking (Semi-ATC-GT). -/
    semiAtcGt
  | /-- Non-ATC Gradient Tracking (Non-ATC-GT). -/
    nonAtcGt
  deriving DecidableEq, Repr

/-- Gradient mixing matrix `A` for a `SudaScheme`. -/
noncomputable def sudaMatA [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    Matrix V V ℝ :=
  match s with
  | .ed => W
  | .extra => 1
  | .atcGt => W ^ 2
  | .semiAtcGt => W
  | .nonAtcGt => 1

/-- Definitional expansion of `Optimization.PrimalDual.sudaMatA`. -/
theorem sudaMatA_def [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    sudaMatA s W = match s with
      | .ed => W | .extra => 1 | .atcGt => W ^ 2 | .semiAtcGt => W | .nonAtcGt => 1 := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.sudaMatA`. -/
@[simp, grind =]
theorem sudaMatA_apply [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) (i j : V) :
    sudaMatA s W i j =
      (match s with
        | .ed => W | .extra => 1 | .atcGt => W ^ 2 | .semiAtcGt => W | .nonAtcGt => 1) i j := rfl

/-- Dual mixing matrix `B` for a `SudaScheme`. -/
noncomputable def sudaMatB [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    Matrix V V ℝ :=
  match s with
  | .ed => CFC.sqrt (1 - W)
  | .extra => CFC.sqrt (1 - W)
  | .atcGt => 1 - W
  | .semiAtcGt => 1 - W
  | .nonAtcGt => 1 - W

/-- Definitional expansion of `Optimization.PrimalDual.sudaMatB`. -/
theorem sudaMatB_def [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    sudaMatB s W = match s with
      | .ed => CFC.sqrt (1 - W) | .extra => CFC.sqrt (1 - W)
      | .atcGt => 1 - W | .semiAtcGt => 1 - W | .nonAtcGt => 1 - W := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.sudaMatB`. -/
@[simp, grind =]
theorem sudaMatB_apply [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) (i j : V) :
    sudaMatB s W i j =
      (match s with
        | .ed => CFC.sqrt (1 - W) | .extra => CFC.sqrt (1 - W)
        | .atcGt => 1 - W | .semiAtcGt => 1 - W | .nonAtcGt => 1 - W) i j := rfl

/-- Primal mixing matrix `C` for a `SudaScheme`. -/
noncomputable def sudaMatC [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    Matrix V V ℝ :=
  match s with
  | .ed => W
  | .extra => W
  | .atcGt => W ^ 2
  | .semiAtcGt => W ^ 2
  | .nonAtcGt => W ^ 2

/-- Definitional expansion of `Optimization.PrimalDual.sudaMatC`. -/
theorem sudaMatC_def [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) :
    sudaMatC s W = match s with
      | .ed => W | .extra => W | .atcGt => W ^ 2 | .semiAtcGt => W ^ 2 | .nonAtcGt => W ^ 2 := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.sudaMatC`. -/
@[simp, grind =]
theorem sudaMatC_apply [Fintype V] [DecidableEq V] (s : SudaScheme) (W : Matrix V V ℝ) (i j : V) :
    sudaMatC s W i j =
      (match s with
        | .ed => W | .extra => W | .atcGt => W ^ 2 | .semiAtcGt => W ^ 2 | .nonAtcGt => W ^ 2)
        i j := rfl

private lemma ed_twoStep_coeff [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hpsd : (1 - W).PosSemidef) :
    1 - (CFC.sqrt (1 - W)) ^ 2 + W = (2 : ℝ) • W := by
  rw [cfc_sqrt_one_sub_sq hpsd, two_smul]
  abel

private lemma gt_twoStep_coeff [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    1 - (1 - W) ^ 2 + W ^ 2 = (2 : ℝ) • W := by
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one, two_smul]
  abel

section TrajectoryDefs

variable [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multi-step trajectory generated by `sudaStep` along a gradient sequence `g : ℕ → PiLp 2 _`. -/
noncomputable def sudaTrajectory (A B C : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ d₀ : PiLp 2 fun _ : V ↦ E) :
    ℕ → (PiLp 2 fun _ : V ↦ E) × (PiLp 2 fun _ : V ↦ E)
  | 0 => (x₀, d₀)
  | k + 1 =>
      let cur := sudaTrajectory A B C α g x₀ d₀ k
      sudaStep A B C α (g k) cur.1 cur.2

/-- Definitional formula for `Optimization.PrimalDual.sudaTrajectory`. -/
theorem sudaTrajectory_def (A B C : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ d₀ : PiLp 2 fun _ : V ↦ E) :
    sudaTrajectory A B C α g x₀ d₀ =
      Nat.rec (x₀, d₀) (fun k cur ↦ sudaStep A B C α (g k) cur.1 cur.2) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [sudaTrajectory, ih]

/-- Pointwise evaluation formula for `Optimization.PrimalDual.sudaTrajectory`. -/
@[simp, grind =]
theorem sudaTrajectory_apply (A B C : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ d₀ : PiLp 2 fun _ : V ↦ E) (k : ℕ) :
    sudaTrajectory A B C α g x₀ d₀ k =
      Nat.rec (x₀, d₀) (fun m cur ↦ sudaStep A B C α (g m) cur.1 cur.2) k :=
  congrFun (sudaTrajectory_def A B C α g x₀ d₀) k

/-- Initial state of `sudaTrajectory`. -/
theorem sudaTrajectory_zero (A B C : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ d₀ : PiLp 2 fun _ : V ↦ E) :
    sudaTrajectory A B C α g x₀ d₀ 0 = (x₀, d₀) := rfl

/-- Recursive step of `sudaTrajectory`. -/
theorem sudaTrajectory_succ (A B C : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ d₀ : PiLp 2 fun _ : V ↦ E) (k : ℕ) :
    sudaTrajectory A B C α g x₀ d₀ (k + 1) =
      sudaStep A B C α (g k) (sudaTrajectory A B C α g x₀ d₀ k).1
        (sudaTrajectory A B C α g x₀ d₀ k).2 := rfl

/-- ATC-GT trajectory `(x_k, h_k)` with `x_{k+1} = W (x_k - α h_k)` and
`h_{k+1} = W (h_k + g_{k+1} - g_k)`. -/
noncomputable def atcGtIter (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    ℕ → (PiLp 2 fun _ : V ↦ E) × (PiLp 2 fun _ : V ↦ E)
  | 0 => (x₀, h₀)
  | k + 1 =>
      let cur := atcGtIter W α g x₀ h₀ k
      (kronIdCLM W (cur.1 - α • cur.2), kronIdCLM W (cur.2 + (g (k + 1) - g k)))

/-- Definitional formula for `Optimization.PrimalDual.atcGtIter`. -/
theorem atcGtIter_def (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    atcGtIter W α g x₀ h₀ =
      Nat.rec (x₀, h₀) (fun k cur ↦
        (kronIdCLM W (cur.1 - α • cur.2), kronIdCLM W (cur.2 + (g (k + 1) - g k)))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [atcGtIter, ih]

/-- Pointwise evaluation formula for `Optimization.PrimalDual.atcGtIter`. -/
@[simp, grind =]
theorem atcGtIter_apply (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) (k : ℕ) :
    atcGtIter W α g x₀ h₀ k =
      Nat.rec (x₀, h₀) (fun m cur ↦
        (kronIdCLM W (cur.1 - α • cur.2), kronIdCLM W (cur.2 + (g (m + 1) - g m)))) k :=
  congrFun (atcGtIter_def W α g x₀ h₀) k

/-- Semi-ATC-GT trajectory `(x_k, h_k)` with `x_{k+1} = W x_k - α h_k` and
`h_{k+1} = W (h_k + g_{k+1} - g_k)`. -/
noncomputable def semiAtcGtIter (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    ℕ → (PiLp 2 fun _ : V ↦ E) × (PiLp 2 fun _ : V ↦ E)
  | 0 => (x₀, h₀)
  | k + 1 =>
      let cur := semiAtcGtIter W α g x₀ h₀ k
      (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W (cur.2 + (g (k + 1) - g k)))

/-- Definitional formula for `Optimization.PrimalDual.semiAtcGtIter`. -/
theorem semiAtcGtIter_def (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    semiAtcGtIter W α g x₀ h₀ =
      Nat.rec (x₀, h₀) (fun k cur ↦
        (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W (cur.2 + (g (k + 1) - g k)))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [semiAtcGtIter, ih]

/-- Pointwise evaluation formula for `Optimization.PrimalDual.semiAtcGtIter`. -/
@[simp, grind =]
theorem semiAtcGtIter_apply (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) (k : ℕ) :
    semiAtcGtIter W α g x₀ h₀ k =
      Nat.rec (x₀, h₀) (fun m cur ↦
        (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W (cur.2 + (g (m + 1) - g m)))) k :=
  congrFun (semiAtcGtIter_def W α g x₀ h₀) k

/-- Non-ATC-GT trajectory `(x_k, h_k)` with `x_{k+1} = W x_k - α h_k` and
`h_{k+1} = W h_k + (g_{k+1} - g_k)`. -/
noncomputable def nonAtcGtIter (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    ℕ → (PiLp 2 fun _ : V ↦ E) × (PiLp 2 fun _ : V ↦ E)
  | 0 => (x₀, h₀)
  | k + 1 =>
      let cur := nonAtcGtIter W α g x₀ h₀ k
      (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W cur.2 + (g (k + 1) - g k))

/-- Definitional formula for `Optimization.PrimalDual.nonAtcGtIter`. -/
theorem nonAtcGtIter_def (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) :
    nonAtcGtIter W α g x₀ h₀ =
      Nat.rec (x₀, h₀) (fun k cur ↦
        (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W cur.2 + (g (k + 1) - g k))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [nonAtcGtIter, ih]

/-- Pointwise evaluation formula for `Optimization.PrimalDual.nonAtcGtIter`. -/
@[simp, grind =]
theorem nonAtcGtIter_apply (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) (x₀ h₀ : PiLp 2 fun _ : V ↦ E) (k : ℕ) :
    nonAtcGtIter W α g x₀ h₀ k =
      Nat.rec (x₀, h₀) (fun m cur ↦
        (kronIdCLM W cur.1 - α • cur.2, kronIdCLM W cur.2 + (g (m + 1) - g m))) k :=
  congrFun (nonAtcGtIter_def W α g x₀ h₀) k

end TrajectoryDefs

section TwoStepAndTrajectory

variable [Fintype V] [DecidableEq V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact two-step primal recurrence for Exact Diffusion (ED) when `(1 - W).PosSemidef`. -/
theorem ed_twoStep_fst {W : Matrix V V ℝ} (hpsd : (1 - W).PosSemidef) {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) = sudaStep (sudaMatA .ed W) (sudaMatB .ed W) (sudaMatC .ed W) α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) = sudaStep (sudaMatA .ed W) (sudaMatB .ed W) (sudaMatC .ed W) α g₁ x₁ d₁) :
    x₂ = kronIdCLM ((2 : ℝ) • W) x₁ - kronIdCLM W x₀ - α • kronIdCLM W (g₁ - g₀) := by
  have htwo := sudaStep_twoStep_fst h₁ h₂
  simpa only [sudaMatA_def, sudaMatB_def, sudaMatC_def, ed_twoStep_coeff hpsd] using htwo

/-- Exact two-step primal recurrence for EXTRA when `(1 - W).PosSemidef`. -/
theorem extra_twoStep_fst {W : Matrix V V ℝ} (hpsd : (1 - W).PosSemidef) {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) =
      sudaStep (sudaMatA .extra W) (sudaMatB .extra W) (sudaMatC .extra W) α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) =
      sudaStep (sudaMatA .extra W) (sudaMatB .extra W) (sudaMatC .extra W) α g₁ x₁ d₁) :
    x₂ = kronIdCLM ((2 : ℝ) • W) x₁ - kronIdCLM W x₀ - α • (g₁ - g₀) := by
  have htwo := sudaStep_twoStep_fst h₁ h₂
  simpa only [sudaMatA_def, sudaMatB_def, sudaMatC_def, ed_twoStep_coeff hpsd, kronIdCLM_id,
    ContinuousLinearMap.id_apply] using htwo

/-- Exact two-step primal recurrence for Adapt-Then-Combine Gradient Tracking (ATC-GT). -/
theorem atcGt_twoStep_fst {W : Matrix V V ℝ} {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) =
      sudaStep (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W) α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) =
      sudaStep (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W) α g₁ x₁ d₁) :
    x₂ = kronIdCLM ((2 : ℝ) • W) x₁ - kronIdCLM (W ^ 2) x₀ - α • kronIdCLM (W ^ 2) (g₁ - g₀) := by
  have htwo := sudaStep_twoStep_fst h₁ h₂
  simpa only [sudaMatA_def, sudaMatB_def, sudaMatC_def, gt_twoStep_coeff W] using htwo

/-- Exact two-step primal recurrence for Semi-ATC Gradient Tracking (Semi-ATC-GT). -/
theorem semiAtcGt_twoStep_fst {W : Matrix V V ℝ} {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) =
      sudaStep (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W) (sudaMatC .semiAtcGt W)
        α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) =
      sudaStep (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W) (sudaMatC .semiAtcGt W)
        α g₁ x₁ d₁) :
    x₂ = kronIdCLM ((2 : ℝ) • W) x₁ - kronIdCLM (W ^ 2) x₀ - α • kronIdCLM W (g₁ - g₀) := by
  have htwo := sudaStep_twoStep_fst h₁ h₂
  simpa only [sudaMatA_def, sudaMatB_def, sudaMatC_def, gt_twoStep_coeff W] using htwo

/-- Exact two-step primal recurrence for Non-ATC Gradient Tracking (Non-ATC-GT). -/
theorem nonAtcGt_twoStep_fst {W : Matrix V V ℝ} {α : ℝ}
    {g₀ g₁ x₀ d₀ x₁ d₁ x₂ d₂ : PiLp 2 fun _ : V ↦ E}
    (h₁ : (x₁, d₁) =
      sudaStep (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W) (sudaMatC .nonAtcGt W)
        α g₀ x₀ d₀)
    (h₂ : (x₂, d₂) =
      sudaStep (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W) (sudaMatC .nonAtcGt W)
        α g₁ x₁ d₁) :
    x₂ = kronIdCLM ((2 : ℝ) • W) x₁ - kronIdCLM (W ^ 2) x₀ - α • (g₁ - g₀) := by
  have htwo := sudaStep_twoStep_fst h₁ h₂
  simpa only [sudaMatA_def, sudaMatB_def, sudaMatC_def, gt_twoStep_coeff W, kronIdCLM_id,
    ContinuousLinearMap.id_apply] using htwo

private lemma gt_coord_step (W A : Matrix V V ℝ) (α : ℝ)
    (g₀ g₁ x d : PiLp 2 fun _ : V ↦ E) :
    let step := sudaStep A (1 - W) (W ^ 2) α g₀ x d
    let u := kronIdCLM (1 - W) (kronIdCLM W x + d) + α • kronIdCLM A g₀
    step.1 = kronIdCLM W x - u ∧
      kronIdCLM (1 - W) (kronIdCLM W step.1 + step.2) + α • kronIdCLM A g₁ =
        kronIdCLM W u + α • kronIdCLM A (g₁ - g₀) := by
  dsimp only
  have h1W_x : kronIdCLM (1 - W) (kronIdCLM W x) = kronIdCLM W x - kronIdCLM (W ^ 2) x := by
    rw [kronIdCLM_sub, kronIdCLM_id, sq, kronIdCLM_mul, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have hfst : (sudaStep A (1 - W) (W ^ 2) α g₀ x d).1 =
      kronIdCLM W x - (kronIdCLM (1 - W) (kronIdCLM W x + d) + α • kronIdCLM A g₀) := by
    rw [sudaStep_fst, map_add, h1W_x]
    abel
  have hsnd : (sudaStep A (1 - W) (W ^ 2) α g₀ x d).2 =
      d + kronIdCLM (1 - W) (sudaStep A (1 - W) (W ^ 2) α g₀ x d).1 := rfl
  refine ⟨hfst, ?_⟩
  have hadd : ∀ z : PiLp 2 fun _ : V ↦ E, kronIdCLM W z + kronIdCLM (1 - W) z = z := fun z ↦ by
    rw [kronIdCLM_sub, kronIdCLM_id, sub_apply, ContinuousLinearMap.id_apply]
    abel
  have h1Wd : kronIdCLM (1 - W) d = d - kronIdCLM W d := by
    rw [kronIdCLM_sub, kronIdCLM_id, sub_apply, ContinuousLinearMap.id_apply]
  have hsum : kronIdCLM W (sudaStep A (1 - W) (W ^ 2) α g₀ x d).1 +
      (sudaStep A (1 - W) (W ^ 2) α g₀ x d).2 =
      kronIdCLM W (kronIdCLM W x + d) - α • kronIdCLM A g₀ := by
    rw [hsnd, ← add_assoc, add_comm (kronIdCLM W _), add_assoc, add_comm d, hadd,
      sudaStep_fst, sq, kronIdCLM_mul, ContinuousLinearMap.comp_apply, map_add, h1Wd]
    abel
  have hcomm : kronIdCLM (1 - W) (kronIdCLM W (kronIdCLM W x + d)) =
      kronIdCLM W (kronIdCLM (1 - W) (kronIdCLM W x + d)) := by
    rw [← ContinuousLinearMap.comp_apply, ← kronIdCLM_mul, ← ContinuousLinearMap.comp_apply,
      ← kronIdCLM_mul, sub_mul, mul_sub, one_mul, mul_one]
  have h1Wg : kronIdCLM (1 - W) (α • kronIdCLM A g₀) =
      α • kronIdCLM A g₀ - α • kronIdCLM W (kronIdCLM A g₀) := by
    rw [map_smul, kronIdCLM_sub, kronIdCLM_id, sub_apply, ContinuousLinearMap.id_apply, smul_sub]
  have hWu : kronIdCLM W (kronIdCLM (1 - W) (kronIdCLM W x + d) + α • kronIdCLM A g₀) =
      kronIdCLM W (kronIdCLM (1 - W) (kronIdCLM W x + d)) + α • kronIdCLM W (kronIdCLM A g₀) := by
    rw [map_add, map_smul]
  have hAg : kronIdCLM A (g₁ - g₀) = kronIdCLM A g₁ - kronIdCLM A g₀ := map_sub _ _ _
  rw [hsum, map_sub, hcomm, h1Wg, hWu, hAg, smul_sub]
  abel

/-- Equivalence between `atcGt` SUDA iterations (from `d₀ = 0`, `kronIdCLM W x₀ = x₀`) and the
ATC-GT `(x_k, h_k)` sequence initialized at `h₀ = kronIdCLM W g₀`. -/
theorem suda_atcGt_eq_atcGtIter (W : Matrix V V ℝ) (α : ℝ) (g : ℕ → PiLp 2 fun _ : V ↦ E)
    {x₀ : PiLp 2 fun _ : V ↦ E} (hx₀ : kronIdCLM W x₀ = x₀) (k : ℕ) :
    let traj := sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W)
      (sudaMatC .atcGt W) α g x₀ 0 k
    let gt := atcGtIter W α g x₀ (kronIdCLM W (g 0)) k
    traj.1 = gt.1 ∧
      kronIdCLM (1 - W) (kronIdCLM W traj.1 + traj.2) + α • kronIdCLM (W ^ 2) (g k) =
        α • kronIdCLM W gt.2 := by
  induction k with
  | zero =>
      dsimp only
      have h0 : atcGtIter W α g x₀ (kronIdCLM W (g 0)) 0 = (x₀, kronIdCLM W (g 0)) := rfl
      rw [sudaTrajectory_zero, h0]
      refine ⟨rfl, ?_⟩
      simp only [add_zero, hx₀, kronIdCLM_sub, kronIdCLM_id, sub_apply,
        ContinuousLinearMap.id_apply, sub_self, zero_add, sq, kronIdCLM_mul,
        ContinuousLinearMap.comp_apply]
  | succ k ih =>
      obtain ⟨ihx, ihu⟩ := ih
      dsimp only at ihx ihu ⊢
      have hcoord := gt_coord_step W (W ^ 2) α (g k) (g (k + 1))
        (sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W) α g x₀ 0 k).1
        (sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W) α g x₀ 0 k).2
      dsimp only at hcoord
      have hsucc1 : sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W)
          (sudaMatC .atcGt W) α g x₀ 0 (k + 1) =
          sudaStep (W ^ 2) (1 - W) (W ^ 2) α (g k)
            (sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W)
              α g x₀ 0 k).1
            (sudaTrajectory (sudaMatA .atcGt W) (sudaMatB .atcGt W) (sudaMatC .atcGt W)
              α g x₀ 0 k).2 := rfl
      have hsucc2 : atcGtIter W α g x₀ (kronIdCLM W (g 0)) (k + 1) =
          (kronIdCLM W ((atcGtIter W α g x₀ (kronIdCLM W (g 0)) k).1 -
              α • (atcGtIter W α g x₀ (kronIdCLM W (g 0)) k).2),
            kronIdCLM W ((atcGtIter W α g x₀ (kronIdCLM W (g 0)) k).2 + (g (k + 1) - g k))) :=
        rfl
      rw [hsucc1, hsucc2]
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [hcoord.1, ihu, ihx, map_sub, map_smul]
      · rw [hcoord.2, ihu, sq, kronIdCLM_mul, ContinuousLinearMap.comp_apply, map_smul, map_add,
          ← smul_add, ← map_add]

/-- Equivalence between `semiAtcGt` SUDA iterations (from `d₀ = 0`, `kronIdCLM W x₀ = x₀`) and
the Semi-ATC-GT `(x_k, h_k)` sequence initialized at `h₀ = kronIdCLM W g₀`. -/
theorem suda_semiAtcGt_eq_semiAtcGtIter (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) {x₀ : PiLp 2 fun _ : V ↦ E} (hx₀ : kronIdCLM W x₀ = x₀)
    (k : ℕ) :
    let traj := sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
      (sudaMatC .semiAtcGt W) α g x₀ 0 k
    let gt := semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) k
    traj.1 = gt.1 ∧
      kronIdCLM (1 - W) (kronIdCLM W traj.1 + traj.2) + α • kronIdCLM W (g k) =
        α • gt.2 := by
  induction k with
  | zero =>
      dsimp only
      have h0 : semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) 0 = (x₀, kronIdCLM W (g 0)) := rfl
      rw [sudaTrajectory_zero, h0]
      refine ⟨rfl, ?_⟩
      simp only [add_zero, hx₀, kronIdCLM_sub, kronIdCLM_id, sub_apply,
        ContinuousLinearMap.id_apply, sub_self, zero_add]
  | succ k ih =>
      obtain ⟨ihx, ihu⟩ := ih
      dsimp only at ihx ihu ⊢
      have hcoord := gt_coord_step W W α (g k) (g (k + 1))
        (sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
          (sudaMatC .semiAtcGt W) α g x₀ 0 k).1
        (sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
          (sudaMatC .semiAtcGt W) α g x₀ 0 k).2
      dsimp only at hcoord
      have hsucc1 : sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
          (sudaMatC .semiAtcGt W) α g x₀ 0 (k + 1) =
          sudaStep W (1 - W) (W ^ 2) α (g k)
            (sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
              (sudaMatC .semiAtcGt W) α g x₀ 0 k).1
            (sudaTrajectory (sudaMatA .semiAtcGt W) (sudaMatB .semiAtcGt W)
              (sudaMatC .semiAtcGt W) α g x₀ 0 k).2 := rfl
      have hsucc2 : semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) (k + 1) =
          (kronIdCLM W (semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) k).1 -
              α • (semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) k).2,
            kronIdCLM W ((semiAtcGtIter W α g x₀ (kronIdCLM W (g 0)) k).2 +
              (g (k + 1) - g k))) := rfl
      rw [hsucc1, hsucc2]
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [hcoord.1, ihu, ihx]
      · rw [hcoord.2, ihu, map_smul, ← smul_add, map_add]

/-- Equivalence between `nonAtcGt` SUDA iterations (from `d₀ = 0`, `kronIdCLM W x₀ = x₀`) and the
Non-ATC-GT `(x_k, h_k)` sequence initialized at `h₀ = g₀`. -/
theorem suda_nonAtcGt_eq_nonAtcGtIter (W : Matrix V V ℝ) (α : ℝ)
    (g : ℕ → PiLp 2 fun _ : V ↦ E) {x₀ : PiLp 2 fun _ : V ↦ E} (hx₀ : kronIdCLM W x₀ = x₀)
    (k : ℕ) :
    let traj := sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
      (sudaMatC .nonAtcGt W) α g x₀ 0 k
    let gt := nonAtcGtIter W α g x₀ (g 0) k
    traj.1 = gt.1 ∧
      kronIdCLM (1 - W) (kronIdCLM W traj.1 + traj.2) + α • g k = α • gt.2 := by
  induction k with
  | zero =>
      dsimp only
      have h0 : nonAtcGtIter W α g x₀ (g 0) 0 = (x₀, g 0) := rfl
      rw [sudaTrajectory_zero, h0]
      refine ⟨rfl, ?_⟩
      simp only [add_zero, hx₀, kronIdCLM_sub, kronIdCLM_id, sub_apply,
        ContinuousLinearMap.id_apply, sub_self, zero_add]
  | succ k ih =>
      obtain ⟨ihx, ihu⟩ := ih
      dsimp only at ihx ihu ⊢
      have hcoord := gt_coord_step W 1 α (g k) (g (k + 1))
        (sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
          (sudaMatC .nonAtcGt W) α g x₀ 0 k).1
        (sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
          (sudaMatC .nonAtcGt W) α g x₀ 0 k).2
      dsimp only at hcoord
      rw [kronIdCLM_id, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply] at hcoord
      have hsucc1 : sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
          (sudaMatC .nonAtcGt W) α g x₀ 0 (k + 1) =
          sudaStep 1 (1 - W) (W ^ 2) α (g k)
            (sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
              (sudaMatC .nonAtcGt W) α g x₀ 0 k).1
            (sudaTrajectory (sudaMatA .nonAtcGt W) (sudaMatB .nonAtcGt W)
              (sudaMatC .nonAtcGt W) α g x₀ 0 k).2 := rfl
      have hsucc2 : nonAtcGtIter W α g x₀ (g 0) (k + 1) =
          (kronIdCLM W (nonAtcGtIter W α g x₀ (g 0) k).1 -
              α • (nonAtcGtIter W α g x₀ (g 0) k).2,
            kronIdCLM W (nonAtcGtIter W α g x₀ (g 0) k).2 + (g (k + 1) - g k)) := rfl
      rw [hsucc1, hsucc2]
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [hcoord.1, ihu, ihx]
      · rw [hcoord.2, ihu, map_smul, smul_add, ContinuousLinearMap.id_apply]

end TwoStepAndTrajectory

end SchemeRealizations

/-! ### 3. `2 × 2` Modal Error Fiber and Spectral Contraction Bounds -/

section ModalFiber

/-- The $2 \times 2$ primal-dual SUDA modal error fiber `![![lc - lb ^ 2, -lb], ![lb, 1]]`. -/
def sudaFiber (lc lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lc - lb ^ 2, -lb], ![lb, 1]]

/-- Definitional expansion of `Optimization.PrimalDual.sudaFiber`. -/
theorem sudaFiber_def (lc lb : ℝ) :
    sudaFiber lc lb = Matrix.of ![![lc - lb ^ 2, -lb], ![lb, 1]] := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.sudaFiber`. -/
@[simp, grind =]
theorem sudaFiber_apply (lc lb : ℝ) (i j : Fin 2) :
    sudaFiber lc lb i j = ![![lc - lb ^ 2, -lb], ![lb, 1]] i j := rfl

/-- Explicit characteristic polynomial of `sudaFiber lc lb` computed via `det_fin_two`. -/
theorem charpoly_sudaFiber (lc lb : ℝ) :
    (sudaFiber lc lb).charpoly = X ^ 2 - C (lc - lb ^ 2 + 1) * X + C lc := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), sudaFiber_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_pow, map_one, map_neg]
  ring

private lemma l2_opNorm_fin_two_le_frobenius (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ≤ Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) := by
  refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs]
    nlinarith [sq_nonneg (A 0 0 * x 1 - A 0 1 * x 0), sq_nonneg (A 1 0 * x 1 - A 1 1 * x 0)]
  exact le_of_sq_le_sq (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))

private lemma l2_opNorm_upperUnitNilpotent_le :
    ‖Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖ ≤ 1 := by
  refine (l2_opNorm_fin_two_le_frobenius _).trans ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Similarity transformation matrix `O = ![![1, 0], ![-√(1 - λ), -√λ]]` for ED / EXTRA modal
error fibers. -/
noncomputable def edTransform (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-Real.sqrt (1 - lam), -Real.sqrt lam]]

/-- Definitional expansion of `Optimization.PrimalDual.edTransform`. -/
theorem edTransform_def (lam : ℝ) :
    edTransform lam = Matrix.of ![![1, 0], ![-Real.sqrt (1 - lam), -Real.sqrt lam]] := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.edTransform`. -/
@[simp, grind =]
theorem edTransform_apply (lam : ℝ) (i j : Fin 2) :
    edTransform lam i j = ![![1, 0], ![-Real.sqrt (1 - lam), -Real.sqrt lam]] i j := rfl

/-- Invertibility of `edTransform lam` for `0 < lam`. -/
theorem isUnit_det_edTransform {lam : ℝ} (hlam : 0 < lam) : IsUnit (edTransform lam).det := by
  rw [Matrix.det_fin_two]
  simp only [edTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [one_mul, zero_mul, sub_zero]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (Real.sqrt_pos.mpr hlam).ne')

private lemma edTransform_inv {lam : ℝ} (hlam : 0 < lam) :
    (edTransform lam)⁻¹ =
      Matrix.of ![![1, 0], ![-Real.sqrt (1 - lam) / Real.sqrt lam, -(Real.sqrt lam)⁻¹]] := by
  have hs0 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  refine Matrix.inv_eq_right_inv ?_
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, edTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one, edTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one.symm, edTransform_apply]
    field_simp
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, edTransform_apply]
    field_simp
    ring

/-- Exact similarity of the ED/EXTRA modal fiber `sudaFiber lam (√(1 - lam))` to
`Matrix.realModalBlock lam (√(lam * (1 - lam)))` for `0 < lam < 1`. -/
theorem ed_fiber_similarity {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (edTransform lam)⁻¹ * sudaFiber lam (Real.sqrt (1 - lam)) * edTransform lam =
      Matrix.realModalBlock lam (Real.sqrt (lam * (1 - lam))) := by
  have hs0 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr h1.le
  rw [edTransform_inv h0]
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sudaFiber_apply, edTransform_apply, Matrix.realModalBlock_apply]
  · ring
  · rw [Real.sqrt_mul h0.le]
    ring
  · rw [Real.sqrt_mul h0.le]
    field_simp
    ring_nf
    rw [Real.sq_sqrt h0.le]
  · field_simp
    ring_nf
    rw [Real.sq_sqrt h1lam]
    ring

/-- Exact spectral contraction of the conjugated ED/EXTRA modal fiber on `0 < lam < 1`:
its `ℓ₂` operator norm equals `√lam < 1`. -/
theorem ed_fiber_contraction {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ‖(edTransform lam)⁻¹ * sudaFiber lam (Real.sqrt (1 - lam)) * edTransform lam‖ =
        Real.sqrt lam ∧
      ‖(edTransform lam)⁻¹ * sudaFiber lam (Real.sqrt (1 - lam)) * edTransform lam‖ < 1 := by
  rw [ed_fiber_similarity h0 h1, Matrix.l2_opNorm_realModalBlock]
  have hnorm : Real.sqrt (lam ^ 2 + Real.sqrt (lam * (1 - lam)) ^ 2) = Real.sqrt lam := by
    rw [Real.sq_sqrt (mul_nonneg h0.le (sub_nonneg.mpr h1.le))]
    congr 1
    ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt h0.le h1

/-- Conditioning bound `‖edTransform lam‖ ≤ √2` for `0 ≤ lam ≤ 1`. -/
theorem l2_opNorm_edTransform_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖edTransform lam‖ ≤ Real.sqrt 2 := by
  refine (l2_opNorm_fin_two_le_frobenius _).trans_eq ?_
  simp only [edTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq,
    Real.sq_sqrt (sub_nonneg.mpr h1), Real.sq_sqrt h0]
  congr 1
  ring

/-- Conditioning bound `‖(edTransform lam)⁻¹‖ ≤ √(2 / lam)` for `0 < lam ≤ 1`. -/
theorem l2_opNorm_inv_edTransform_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ‖(edTransform lam)⁻¹‖ ≤ Real.sqrt (2 / lam) := by
  rw [edTransform_inv h0]
  refine (l2_opNorm_fin_two_le_frobenius _).trans_eq ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq, div_pow, inv_pow,
    Real.sq_sqrt (sub_nonneg.mpr h1), Real.sq_sqrt h0.le]
  congr 1
  have hlam0 : lam ≠ 0 := h0.ne'
  field_simp
  ring

/-- Constant similarity matrix `O = ![![1, 0], ![-1, 1 / 2]]` for nonnegative GT modal error
fibers. -/
noncomputable def gtTransform : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, (1 / 2 : ℝ)]]

/-- Definitional expansion of `Optimization.PrimalDual.gtTransform`. -/
theorem gtTransform_def : gtTransform = Matrix.of ![![1, 0], ![-1, (1 / 2 : ℝ)]] := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.gtTransform`. -/
@[simp, grind =]
theorem gtTransform_apply (i j : Fin 2) :
    gtTransform i j = ![![1, 0], ![-1, (1 / 2 : ℝ)]] i j := rfl

/-- Invertibility of `gtTransform`. -/
theorem isUnit_det_gtTransform : IsUnit gtTransform.det := by
  rw [Matrix.det_fin_two]
  simp only [gtTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma gtTransform_inv :
    gtTransform⁻¹ = Matrix.of ![![1, 0], ![2, 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, gtTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one, gtTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one.symm, gtTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, gtTransform_apply]
    norm_num

/-- Upper-triangular similarity of `sudaFiber (lam ^ 2) (1 - lam)` under `gtTransform`. -/
theorem gt_fiber_similarity (lam : ℝ) :
    gtTransform⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtTransform =
      Matrix.of ![![lam, -(1 - lam) / 2], ![0, lam]] := by
  rw [gtTransform_inv]
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sudaFiber_apply, gtTransform_apply] <;>
    ring

/-- Operator-norm contraction bound for the GT modal block on `0 ≤ lam ≤ ρ < 1`:
`‖gtTransform⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtTransform‖ ≤ (1 + ρ) / 2 < 1`. -/
theorem gt_fiber_contraction {lam ρ : ℝ} (h0 : 0 ≤ lam) (hle : lam ≤ ρ) (hρ : ρ < 1) :
    ‖gtTransform⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtTransform‖ ≤ (1 + ρ) / 2 ∧
      (1 + ρ) / 2 < 1 := by
  rw [gt_fiber_similarity]
  have hdec : Matrix.of ![![lam, -(1 - lam) / 2], ![0, lam]] =
      lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (-(1 - lam) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1lam : 0 ≤ 1 - lam := by linarith
  have hnorm_le : ‖Matrix.of ![![lam, -(1 - lam) / 2], ![0, lam]]‖ ≤ (1 + ρ) / 2 := by
    rw [hdec]
    calc ‖lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (-(1 - lam) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖
        ≤ ‖lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            ‖(-(1 - lam) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖ := norm_add_le _ _
      _ = |lam| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            |-(1 - lam) / 2| * ‖Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ lam * 1 + ((1 - lam) / 2) * 1 := by
          have hlam_abs : |lam| = lam := abs_of_nonneg h0
          have hhalf_abs : |-(1 - lam) / 2| = (1 - lam) / 2 := by
            rw [show -(1 - lam) / 2 = -((1 - lam) / 2) by ring, abs_neg,
              abs_of_nonneg (by linarith)]
          rw [hlam_abs, hhalf_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_left l2_opNorm_one_le h0)
            (mul_le_mul_of_nonneg_left l2_opNorm_upperUnitNilpotent_le (by linarith))
      _ = (1 + lam) / 2 := by ring
      _ ≤ (1 + ρ) / 2 := by linarith
  exact ⟨hnorm_le, by linarith⟩

/-- Conditioning bound `‖gtTransform‖ ≤ 3 / 2`. -/
theorem l2_opNorm_gtTransform_le : ‖gtTransform‖ ≤ (3 : ℝ) / 2 := by
  refine (l2_opNorm_fin_two_le_frobenius _).trans ?_
  simp only [gtTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 : ℝ) ^ 2 + 0 ^ 2 + (-1) ^ 2 + (1 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Conditioning bound `‖gtTransform⁻¹‖ ≤ 3`. -/
theorem l2_opNorm_inv_gtTransform_le : ‖gtTransform⁻¹‖ ≤ 3 := by
  rw [gtTransform_inv]
  refine (l2_opNorm_fin_two_le_frobenius _).trans ?_
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 : ℝ) ^ 2 + 0 ^ 2 + 2 ^ 2 + 2 ^ 2 = (3 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Similarity transformation matrix `O = ![![1, 0], ![-1, (1 - |λ|) / (2 * (1 - λ))]]` for
general GT modal error fibers on `-1 < λ < 1`. -/
noncomputable def gtGeneralTransform (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-1, (1 - |lam|) / (2 * (1 - lam))]]

/-- Definitional expansion of `Optimization.PrimalDual.gtGeneralTransform`. -/
theorem gtGeneralTransform_def (lam : ℝ) :
    gtGeneralTransform lam = Matrix.of ![![1, 0], ![-1, (1 - |lam|) / (2 * (1 - lam))]] := rfl

/-- Entrywise evaluation formula for `Optimization.PrimalDual.gtGeneralTransform`. -/
@[simp, grind =]
theorem gtGeneralTransform_apply (lam : ℝ) (i j : Fin 2) :
    gtGeneralTransform lam i j = ![![1, 0], ![-1, (1 - |lam|) / (2 * (1 - lam))]] i j := rfl

/-- Invertibility of `gtGeneralTransform lam` for `-1 < lam < 1`. -/
theorem isUnit_det_gtGeneralTransform {lam : ℝ} (hm1 : -1 < lam) (h1 : lam < 1) :
    IsUnit (gtGeneralTransform lam).det := by
  rw [Matrix.det_fin_two]
  simp only [gtGeneralTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [one_mul, zero_mul, sub_zero]
  have hnum : 0 < 1 - |lam| := sub_pos.mpr (abs_lt.mpr ⟨hm1, h1⟩)
  have hden : 0 < 2 * (1 - lam) := by linarith
  exact isUnit_iff_ne_zero.mpr (div_pos hnum hden).ne'

private lemma gtGeneralTransform_inv {lam : ℝ} (hm1 : -1 < lam) (h1 : lam < 1) :
    (gtGeneralTransform lam)⁻¹ =
      let c := (1 - |lam|) / (2 * (1 - lam))
      Matrix.of ![![1, 0], ![c⁻¹, c⁻¹]] := by
  have h1lam : 1 - lam ≠ 0 := by linarith
  have habs : 1 - |lam| ≠ 0 := (sub_pos.mpr (abs_lt.mpr ⟨hm1, h1⟩)).ne'
  refine Matrix.inv_eq_right_inv ?_
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, gtGeneralTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one, gtGeneralTransform_apply]
    norm_num
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne Fin.zero_ne_one.symm, gtGeneralTransform_apply]
    field_simp
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_eq, gtGeneralTransform_apply]
    field_simp
    ring

/-- Upper-triangular similarity of `sudaFiber (lam ^ 2) (1 - lam)` under `gtGeneralTransform lam`
for all `-1 < lam < 1`. -/
theorem gt_fiber_similarity_general {lam : ℝ} (hm1 : -1 < lam) (h1 : lam < 1) :
    (gtGeneralTransform lam)⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtGeneralTransform lam =
      Matrix.of ![![lam, -(1 - |lam|) / 2], ![0, lam]] := by
  have h1lam : 1 - lam ≠ 0 := by linarith
  have habs : 1 - |lam| ≠ 0 := (sub_pos.mpr (abs_lt.mpr ⟨hm1, h1⟩)).ne'
  rw [gtGeneralTransform_inv hm1 h1]
  refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sudaFiber_apply, gtGeneralTransform_apply]
  · ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- General GT modal fiber contraction on `-1 < lam < 1`:
`‖(gtGeneralTransform lam)⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtGeneralTransform lam‖ ≤
(1 + |lam|) / 2 < 1`. -/
theorem gt_fiber_contraction_general {lam : ℝ} (hm1 : -1 < lam) (h1 : lam < 1) :
    ‖(gtGeneralTransform lam)⁻¹ * sudaFiber (lam ^ 2) (1 - lam) * gtGeneralTransform lam‖ ≤
        (1 + |lam|) / 2 ∧
      (1 + |lam|) / 2 < 1 := by
  rw [gt_fiber_similarity_general hm1 h1]
  have habs_lt : |lam| < 1 := abs_lt.mpr ⟨hm1, h1⟩
  have hdec : Matrix.of ![![lam, -(1 - |lam|) / 2], ![0, lam]] =
      lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (-(1 - |lam|) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hnorm_le : ‖Matrix.of ![![lam, -(1 - |lam|) / 2], ![0, lam]]‖ ≤ (1 + |lam|) / 2 := by
    rw [hdec]
    calc ‖lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (-(1 - |lam|) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖
        ≤ ‖lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            ‖(-(1 - |lam|) / 2) • Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖ := norm_add_le _ _
      _ = |lam| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
            |-(1 - |lam|) / 2| * ‖Matrix.of ![![(0 : ℝ), 1], ![0, 0]]‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |lam| * 1 + ((1 - |lam|) / 2) * 1 := by
          have hhalf_abs : |-(1 - |lam|) / 2| = (1 - |lam|) / 2 := by
            rw [show -(1 - |lam|) / 2 = -((1 - |lam|) / 2) by ring, abs_neg,
              abs_of_nonneg (by linarith)]
          rw [hhalf_abs]
          exact add_le_add
            (mul_le_mul_of_nonneg_left l2_opNorm_one_le (abs_nonneg lam))
            (mul_le_mul_of_nonneg_left l2_opNorm_upperUnitNilpotent_le (by linarith))
      _ = (1 + |lam|) / 2 := by ring
  exact ⟨hnorm_le, by linarith⟩

/-- Conditioning bounds for `gtGeneralTransform lam` on `-1 < lam < 1`. -/
theorem l2_opNorm_gtGeneralTransform_le {lam : ℝ} (hm1 : -1 < lam) (h1 : lam < 1) :
    ‖gtGeneralTransform lam‖ ≤ Real.sqrt (2 + ((1 - |lam|) / (2 * (1 - lam))) ^ 2) ∧
      ‖(gtGeneralTransform lam)⁻¹‖ ≤
        Real.sqrt (1 + 2 * ((2 * (1 - lam)) / (1 - |lam|)) ^ 2) := by
  refine ⟨?_, ?_⟩
  · refine (l2_opNorm_fin_two_le_frobenius _).trans_eq ?_
    simp only [gtGeneralTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq]
    congr 1
    ring
  · rw [gtGeneralTransform_inv hm1 h1]
    refine (l2_opNorm_fin_two_le_frobenius _).trans_eq ?_
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_div]
    congr 1
    ring

end ModalFiber

/-! ### 4. Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive `Fin 2` SUDA witness: `W = Matrix.of ![![3/4, 1/4], ![1/4, 3/4]]` is symmetric,
doubly stochastic, satisfies `(1 - W).PosSemidef`, has nontrivial eigenvalue `1 / 2`, and
realizes strictly contractive ED and GT modal fibers. -/
theorem finTwo_suda_positive_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 4, 1 / 4], ![1 / 4, 3 / 4]]
    Nontrivial (Fin 2) ∧ W.IsSymm ∧ W.IsDoublyStochastic ∧ (1 - W).PosSemidef ∧
      (CFC.sqrt (1 - W)) ^ 2 = 1 - W ∧
      W *ᵥ ![(1 : ℝ), -1] = (1 / 2 : ℝ) • ![(1 : ℝ), -1] ∧
      ‖(edTransform (1 / 2))⁻¹ * sudaFiber (1 / 2) (Real.sqrt (1 - 1 / 2)) *
          edTransform (1 / 2)‖ < 1 ∧
      ‖gtTransform⁻¹ * sudaFiber ((1 / 2 : ℝ) ^ 2) (1 - 1 / 2) * gtTransform‖ < 1 := by
  intro W
  have hSymm : W.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hDS : W.IsDoublyStochastic := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have hpsd := one_sub_posSemidef_of_isDoublyStochastic_isSymm hSymm hDS
  have heig : W *ᵥ ![(1 : ℝ), -1] = (1 / 2 : ℝ) • ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hed := (ed_fiber_contraction (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2
  have hgt := gt_fiber_contraction (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨inferInstance, hSymm, hDS, hpsd, cfc_sqrt_one_sub_sq hpsd, heig, hed,
    hgt.1.trans_lt hgt.2⟩

/-- Counterexample showing that squaring `B = (1 - W) ^ 2` breaks the GT two-step identity
`1 - B ^ 2 + C = 2 • W` even on `W = Matrix.of ![![3/4, 1/4], ![1/4, 3/4]]`. -/
theorem gt_squared_b_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 - W) ^ 2
    let C : Matrix (Fin 2) (Fin 2) ℝ := W ^ 2
    1 - B ^ 2 + C ≠ (2 : ℝ) • W := by
  intro W B C hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp only [B, C, W, sq, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte,
    Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00
  norm_num at h00

private lemma eigvec_sudaFiber_root {lam μ : ℝ} (h1 : lam < 1)
    (hroot : μ ^ 2 - 2 * lam * μ + lam = 0) :
    let v : Fin 2 → ℝ := ![μ - 1, Real.sqrt (1 - lam)]
    v ≠ 0 ∧ sudaFiber lam (Real.sqrt (1 - lam)) *ᵥ v = μ • v := by
  intro v
  have h1lam : 0 < 1 - lam := sub_pos.mpr h1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1v := congrFun hv0 1
    simp only [v, Matrix.cons_val_one] at h1v
    exact (Real.sqrt_pos.mpr h1lam).ne' h1v
  refine ⟨hv_ne, ?_⟩
  ext i
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sudaFiber_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [Real.sq_sqrt h1lam.le]
    linarith
  · simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sudaFiber_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    ring

/-- Sharpness counterexample for ED spectral contraction when `W` has a negative eigenvalue:
`W = Matrix.of ![![1/8, 7/8], ![7/8, 1/8]]` is symmetric, entrywise nonnegative, and doubly
stochastic with nontrivial spectrum `{1, -3/4}` (`ρ = 3/4 < 1`), yet `¬ W.PosSemidef`, and the ED
modal fiber `sudaFiber (-3/4) (√(1 - (-3/4)))` has a real eigenvalue `μ < -1`, ruling out any
invertible real similarity achieving operator norm `< 1`. -/
theorem ed_non_psd_not_contraction :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 8, 7 / 8], ![7 / 8, 1 / 8]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := sudaFiber (-3 / 4) (Real.sqrt (1 - (-3 / 4)))
    W.IsSymm ∧ (∀ i j, 0 ≤ W i j) ∧ W.IsDoublyStochastic ∧
      W *ᵥ ![(1 : ℝ), 1] = ![(1 : ℝ), 1] ∧
      W *ᵥ ![(1 : ℝ), -1] = (-3 / 4 : ℝ) • ![(1 : ℝ), -1] ∧
      ¬ W.PosSemidef ∧
      (∃ μ : ℝ, μ < -1 ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v) ∧
      ¬ ∃ O : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ ‖O⁻¹ * M * O‖ < 1 := by
  intro W M
  have hSymm : W.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W]
  have hnn : ∀ i j, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hDS : W.IsDoublyStochastic := by
    refine ⟨hnn, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [W, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [W, Fin.sum_univ_two] <;> norm_num
  have h1 : W *ᵥ ![(1 : ℝ), 1] = ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h2 : W *ᵥ ![(1 : ℝ), -1] = (-3 / 4 : ℝ) • ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hnpsd : ¬ W.PosSemidef := fun hpsd ↦ by
    have hq := hpsd.dotProduct_mulVec_nonneg ![(1 : ℝ), -1]
    simp [star_trivial, h2, dotProduct, Fin.sum_univ_two] at hq
    norm_num at hq
  let μ : ℝ := (-3 - Real.sqrt 21) / 4
  have hsqrt21 : (4 : ℝ) < Real.sqrt 21 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hμ_lt : μ < -1 := by
    dsimp only [μ]
    linarith
  have hroot : μ ^ 2 - 2 * (-3 / 4 : ℝ) * μ + (-3 / 4 : ℝ) = 0 := by
    dsimp only [μ]
    have hsq : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hsq]
    norm_num
  obtain ⟨hv_ne, heig⟩ := eigvec_sudaFiber_root (by norm_num : (-3 / 4 : ℝ) < 1) hroot
  refine ⟨hSymm, hnn, hDS, h1, h2, hnpsd, ⟨μ, hμ_lt, _, hv_ne, heig⟩, ?_⟩
  rintro ⟨O, hO, hnorm⟩
  have hOinv : IsUnit (O⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hO.ringInverse
  have hle := Matrix.abs_eigenvalue_le_singleMetricStretching hOinv hv_ne heig
  rw [Matrix.singleMetricStretching_def, Matrix.nonsing_inv_nonsing_inv O hO] at hle
  have habs : 1 < |μ| := by
    rw [abs_of_neg (by linarith)]
    linarith
  dsimp only [M] at hnorm
  linarith

/-- Boundary failure of ED spectral contraction at `λ = -1 / 3`:
`sudaFiber (-1 / 3) (√(1 - (-1 / 3)))` has real eigenvalue `-1`, so no invertible real similarity
achieves operator norm `< 1`. -/
theorem ed_fiber_neg_one_third_not_contraction :
    let M : Matrix (Fin 2) (Fin 2) ℝ := sudaFiber (-1 / 3) (Real.sqrt (1 - (-1 / 3)))
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = (-1 : ℝ) • v) ∧
      ¬ ∃ O : Matrix (Fin 2) (Fin 2) ℝ, IsUnit O.det ∧ ‖O⁻¹ * M * O‖ < 1 := by
  intro M
  have hroot : (-1 : ℝ) ^ 2 - 2 * (-1 / 3 : ℝ) * (-1) + (-1 / 3 : ℝ) = 0 := by norm_num
  obtain ⟨hv_ne, heig⟩ := eigvec_sudaFiber_root (by norm_num : (-1 / 3 : ℝ) < 1) hroot
  refine ⟨⟨_, hv_ne, heig⟩, ?_⟩
  rintro ⟨O, hO, hnorm⟩
  have hOinv : IsUnit (O⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hO.ringInverse
  have hle := Matrix.abs_eigenvalue_le_singleMetricStretching hOinv hv_ne heig
  rw [Matrix.singleMetricStretching_def, Matrix.nonsing_inv_nonsing_inv O hO] at hle
  rw [abs_neg, abs_one] at hle
  dsimp only [M] at hnorm
  linarith

end Witnesses

end Optimization.PrimalDual
