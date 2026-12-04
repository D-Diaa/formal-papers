/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Topology.Metrizable.Basic

/-!
# Sparse Deep ReLU Feedforward Neural Networks and Compactness

Develops the mathematical foundation for deep feedforward ReLU neural networks with bounded
entrywise weights/shifts, $\ell_0$ sparsity constraints, and uniform output bounds:

1. **Shifted vector ReLU activation (`shiftedReluVec`)**:
   coordinatewise shifted rectified linear unit $y \mapsto \max(0, y - v)$ on $\mathbb{R}^r$,
   together with $1$-Lipschitzness (`lipschitzWith_shiftedReluVec`) under the $\ell^\infty$ norm
   and joint continuity (`continuous_shiftedReluVec_uncurry`).
2. **Feedforward network parameter spaces (`ReLUNetworkParams`)**:
   parameter tuples `(W, v)` of depth $L$ and layer-width profile $p : \mathrm{Fin}(L + 2) \to
   \mathbb{N}$ consisting of weight matrices $W_j \in \mathbb{R}^{p_{j+1} \times p_j}$
   ($0 \le j \le L$) and hidden shift vectors $v_j \in \mathbb{R}^{p_{j+1}}$ ($0 \le j < L$),
   equipped via flattening (`ReLUNetworkParams.flattenEquiv`) with `AddCommGroup`, `Module ℝ`,
   `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, and `ProperSpace` structures.
3. **Recursive and forward network evaluation (`evalNet`, `evalLayer`)**:
   evaluation $x \mapsto W_L \sigma_{v_{L-1}} \cdots \sigma_{v_0} W_0 x$, prefix truncation
   `initParams`, zero-network vanishing (`evalNet_zero`), global Lipschitzness
   (`lipschitzWith_evalNet`, using `Matrix.maxRowL1Norm` from
   `PaperLib.Analysis.Matrix.OperatorNormSchur`), continuity and Borel measurability in the
   input (`continuous_evalNet`, `measurable_evalNet`), and parameter continuity
   (`continuous_evalNet_param`).
4. **Entrywise maximum norm, $\ell_0$ sparsity, closedness, and Heine–Borel compactness**:
   entrywise supremum norm `maxEntryNorm` (identifying with the induced parameter norm), $\ell_0$
   nonzero-entry count `sparsity` with lower semicontinuity (`isClosed_sparsity_le`), closedness
   of uniform output bounds (`isClosed_evalNet_bound`), Heine–Borel compactness of the sparse
   bounded parameter set `sparseReLUParams` (`isCompact_sparseReLUParams`), function classes
   `sparseReLUNetworkClass` and `sparseReLUScalarClass`, Weierstrass empirical-risk attainment,
   countable dense infimum representation (`exists_countable_dense_iInf_sparseReLUParams`) with
   Borel measurability of infimal losses, and concrete non-vacuity witnesses.

## Main declarations

* `SparseReLUNetwork.shiftedReluVec`, `SparseReLUNetwork.shiftedReluVec_def`,
  `SparseReLUNetwork.shiftedReluVec_apply`, `SparseReLUNetwork.shiftedReluVec_zero`,
  `SparseReLUNetwork.lipschitzWith_shiftedReluVec`, `SparseReLUNetwork.continuous_shiftedReluVec`,
  `SparseReLUNetwork.continuous_shiftedReluVec_uncurry`.
* `SparseReLUNetwork.ReLUNetworkParams`, `SparseReLUNetwork.FlatParams`,
  `SparseReLUNetwork.ReLUNetworkParams.flattenEquiv`,
  `SparseReLUNetwork.ReLUNetworkParams.flattenIsometryEquiv`,
  `SparseReLUNetwork.ReLUNetworkParams.isometry_flattenEquiv`,
  `SparseReLUNetwork.ReLUNetworkParams.initParams`,
  `SparseReLUNetwork.ReLUNetworkParams.evalLayerAux`,
  `SparseReLUNetwork.ReLUNetworkParams.evalLayer`,
  `SparseReLUNetwork.ReLUNetworkParams.evalNet`,
  `SparseReLUNetwork.ReLUNetworkParams.evalNet_zero_depth`,
  `SparseReLUNetwork.ReLUNetworkParams.evalNet_succ_depth`,
  `SparseReLUNetwork.ReLUNetworkParams.evalNet_eq_evalLayer_last`,
  `SparseReLUNetwork.ReLUNetworkParams.evalNet_zero`.
* `SparseReLUNetwork.ReLUNetworkParams.maxEntryNorm`,
  `SparseReLUNetwork.ReLUNetworkParams.maxEntryNorm_eq_norm`,
  `SparseReLUNetwork.ReLUNetworkParams.maxEntryNorm_nonneg`,
  `SparseReLUNetwork.ReLUNetworkParams.maxEntryNorm_zero`,
  `SparseReLUNetwork.ReLUNetworkParams.abs_weightMat_le_maxEntryNorm`,
  `SparseReLUNetwork.ReLUNetworkParams.abs_shiftVec_le_maxEntryNorm`,
  `SparseReLUNetwork.ReLUNetworkParams.maxEntryNorm_le_iff`,
  `SparseReLUNetwork.ReLUNetworkParams.sparsity`,
  `SparseReLUNetwork.ReLUNetworkParams.sparsity_def`,
  `SparseReLUNetwork.ReLUNetworkParams.sparsity_zero`,
  `SparseReLUNetwork.ReLUNetworkParams.sparsity_nonneg`,
  `SparseReLUNetwork.ReLUNetworkParams.sparsity_le_of_entrywise`.
* `SparseReLUNetwork.ReLUNetworkParams.evalLipschitzConst`,
  `SparseReLUNetwork.ReLUNetworkParams.lipschitzWith_evalNet`,
  `SparseReLUNetwork.ReLUNetworkParams.exists_lipschitzWith_evalNet`,
  `SparseReLUNetwork.ReLUNetworkParams.continuous_evalNet`,
  `SparseReLUNetwork.ReLUNetworkParams.measurable_evalNet`,
  `SparseReLUNetwork.ReLUNetworkParams.continuous_initParams`,
  `SparseReLUNetwork.ReLUNetworkParams.continuous_evalNet_uncurry`,
  `SparseReLUNetwork.ReLUNetworkParams.continuous_evalNet_param`,
  `SparseReLUNetwork.ReLUNetworkParams.continuous_maxEntryNorm`,
  `SparseReLUNetwork.ReLUNetworkParams.isClosed_maxEntryNorm_le`,
  `SparseReLUNetwork.ReLUNetworkParams.isCompact_maxEntryNorm_le`,
  `SparseReLUNetwork.ReLUNetworkParams.isClosed_sparsity_le`,
  `SparseReLUNetwork.ReLUNetworkParams.isClosed_evalNet_bound`.
* `SparseReLUNetwork.sparseReLUParams`, `SparseReLUNetwork.sparseReLUNetworkClass`,
  `SparseReLUNetwork.sparseReLUScalarClass`, `SparseReLUNetwork.zero_mem_sparseReLUParams`,
  `SparseReLUNetwork.nonempty_sparseReLUParams`, `SparseReLUNetwork.sparseReLUParams_mono`,
  `SparseReLUNetwork.isCompact_sparseReLUParams`,
  `SparseReLUNetwork.zero_mem_sparseReLUNetworkClass`,
  `SparseReLUNetwork.norm_le_of_mem_sparseReLUNetworkClass`,
  `SparseReLUNetwork.zero_mem_sparseReLUScalarClass`,
  `SparseReLUNetwork.abs_le_of_mem_sparseReLUScalarClass`,
  `SparseReLUNetwork.mem_sparseReLUScalarClass_iff_exists_mem_sparseReLUNetworkClass`,
  `SparseReLUNetwork.exists_minimizer_on_sparseReLUParams`,
  `SparseReLUNetwork.exists_minimizer_on_sparseReLUNetworkClass`,
  `SparseReLUNetwork.exists_empiricalRisk_minimizer_on_sparseReLUParams`,
  `SparseReLUNetwork.exists_countable_dense_iInf_sparseReLUParams`,
  `SparseReLUNetwork.measurable_sInf_sparseReLUParams`,
  `SparseReLUNetwork.measurable_iInf_sparseReLUParams`,
  `SparseReLUNetwork.witness_nonvacuity_sparseReLUParams`,
  `SparseReLUNetwork.witness_nonconstant_sparseReLUParams`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace SparseReLUNetwork

/-! ### 1. Shifted Vector ReLU Activation -/

section ShiftedReLU

/-- Coordinatewise shifted ReLU activation `y ↦ (Real.relu (y i - v i))_i` on `Fin r → ℝ`. -/
def shiftedReluVec {r : ℕ} (v : Fin r → ℝ) (y : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ Real.relu (y i - v i)

/-- Definitional expansion of `SparseReLUNetwork.shiftedReluVec`. -/
theorem shiftedReluVec_def {r : ℕ} (v y : Fin r → ℝ) :
    shiftedReluVec v y = fun i ↦ Real.relu (y i - v i) := rfl

/-- Coordinatewise evaluation of `SparseReLUNetwork.shiftedReluVec`. -/
@[simp, grind =] theorem shiftedReluVec_apply {r : ℕ} (v y : Fin r → ℝ) (i : Fin r) :
    shiftedReluVec v y i = Real.relu (y i - v i) := rfl

/-- Evaluating `shiftedReluVec v` at `v` yields `0`. -/
@[simp, grind =] theorem shiftedReluVec_zero {r : ℕ} (v : Fin r → ℝ) :
    shiftedReluVec v v = 0 := by
  ext i
  simp

/-- `shiftedReluVec v` is `1`-Lipschitz with respect to the supremum norm on `Fin r → ℝ`. -/
theorem lipschitzWith_shiftedReluVec {r : ℕ} (v : Fin r → ℝ) :
    LipschitzWith 1 (shiftedReluVec v) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [shiftedReluVec_apply, shiftedReluVec_apply, Real.dist_eq]
  refine (Real.abs_relu_sub_relu_le _ _).trans ?_
  rw [show y₁ i - v i - (y₂ i - v i) = y₁ i - y₂ i by ring, ← Real.dist_eq]
  exact dist_le_pi_dist y₁ y₂ i

/-- Continuity of `shiftedReluVec v` on `Fin r → ℝ`. -/
@[fun_prop] theorem continuous_shiftedReluVec {r : ℕ} (v : Fin r → ℝ) :
    Continuous (shiftedReluVec v) :=
  (lipschitzWith_shiftedReluVec v).continuous

/-- Joint continuity of `(v, y) ↦ shiftedReluVec v y` on `(Fin r → ℝ) × (Fin r → ℝ)`. -/
theorem continuous_shiftedReluVec_uncurry {r : ℕ} :
    Continuous (fun q : (Fin r → ℝ) × (Fin r → ℝ) ↦ shiftedReluVec q.1 q.2) := by
  refine continuous_pi fun i ↦ Real.continuous_relu.comp ?_
  exact ((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst)

end ShiftedReLU

/-! ### 2. Feedforward ReLU Network Parameter Spaces -/

section Parameters

/-- Parameters of a depth-`L` feedforward ReLU neural network with layer-width profile
`p : Fin (L + 2) → ℕ`: weight matrices `weightMat j ∈ ℝ^{p_{j+1} × p_j}` (`0 ≤ j ≤ L`) and
hidden shift vectors `shiftVec j ∈ ℝ^{p_{j+1}}` (`0 ≤ j < L`). -/
@[ext]
structure ReLUNetworkParams (L : ℕ) (p : Fin (L + 2) → ℕ) where
  /-- Layerwise weight matrices `W_j ∈ ℝ^{p_{j+1} × p_j}`. -/
  weightMat : (j : Fin (L + 1)) → Matrix (Fin (p j.succ)) (Fin (p j.castSucc)) ℝ
  /-- Hidden-layer shift vectors `v_j ∈ ℝ^{p_{j+1}}`. -/
  shiftVec : (j : Fin L) → Fin (p j.succ.castSucc) → ℝ

/-- Flat Cartesian product of real arrays representing `ReLUNetworkParams L p` under the
entrywise supremum norm. -/
abbrev FlatParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Type :=
  ((j : Fin (L + 1)) → Fin (p j.succ) → Fin (p j.castSucc) → ℝ) ×
    ((j : Fin L) → Fin (p j.succ.castSucc) → ℝ)

namespace ReLUNetworkParams

variable {L : ℕ} {p : Fin (L + 2) → ℕ}

/-- Default zero parameter tuple for `ReLUNetworkParams L p`. -/
instance instInhabited : Inhabited (ReLUNetworkParams L p) :=
  ⟨{ weightMat := 0, shiftVec := 0 }⟩

/-- Entrywise additive commutative group structure on `ReLUNetworkParams L p`. -/
instance instAddCommGroup : AddCommGroup (ReLUNetworkParams L p) where
  zero := { weightMat := 0, shiftVec := 0 }
  add θ₁ θ₂ :=
    { weightMat := θ₁.weightMat + θ₂.weightMat, shiftVec := θ₁.shiftVec + θ₂.shiftVec }
  neg θ := { weightMat := -θ.weightMat, shiftVec := -θ.shiftVec }
  sub θ₁ θ₂ :=
    { weightMat := θ₁.weightMat - θ₂.weightMat, shiftVec := θ₁.shiftVec - θ₂.shiftVec }
  nsmul n θ := { weightMat := n • θ.weightMat, shiftVec := n • θ.shiftVec }
  zsmul z θ := { weightMat := z • θ.weightMat, shiftVec := z • θ.shiftVec }
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Entrywise real scalar module structure on `ReLUNetworkParams L p`. -/
instance instModule : Module ℝ (ReLUNetworkParams L p) where
  smul c θ := { weightMat := c • θ.weightMat, shiftVec := c • θ.shiftVec }
  one_smul _ := ReLUNetworkParams.ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := ReLUNetworkParams.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ReLUNetworkParams.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ReLUNetworkParams.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ReLUNetworkParams.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ReLUNetworkParams.ext (zero_smul ℝ _) (zero_smul ℝ _)

/-- Weight matrices of the zero parameter tuple vanish. -/
@[simp, grind =] theorem zero_weightMat : (0 : ReLUNetworkParams L p).weightMat = 0 := rfl

/-- Shift vectors of the zero parameter tuple vanish. -/
@[simp, grind =] theorem zero_shiftVec : (0 : ReLUNetworkParams L p).shiftVec = 0 := rfl

/-- Weight matrices of a sum equal the sum of the weight matrices. -/
@[simp, grind =] theorem add_weightMat (θ₁ θ₂ : ReLUNetworkParams L p) :
    (θ₁ + θ₂).weightMat = θ₁.weightMat + θ₂.weightMat := rfl

/-- Shift vectors of a sum equal the sum of the shift vectors. -/
@[simp, grind =] theorem add_shiftVec (θ₁ θ₂ : ReLUNetworkParams L p) :
    (θ₁ + θ₂).shiftVec = θ₁.shiftVec + θ₂.shiftVec := rfl

/-- Weight matrices of `-θ` equal `-θ.weightMat`. -/
@[simp, grind =] theorem neg_weightMat (θ : ReLUNetworkParams L p) :
    (-θ).weightMat = -θ.weightMat := rfl

/-- Shift vectors of `-θ` equal `-θ.shiftVec`. -/
@[simp, grind =] theorem neg_shiftVec (θ : ReLUNetworkParams L p) :
    (-θ).shiftVec = -θ.shiftVec := rfl

/-- Weight matrices of `θ₁ - θ₂` equal `θ₁.weightMat - θ₂.weightMat`. -/
@[simp, grind =] theorem sub_weightMat (θ₁ θ₂ : ReLUNetworkParams L p) :
    (θ₁ - θ₂).weightMat = θ₁.weightMat - θ₂.weightMat := rfl

/-- Shift vectors of `θ₁ - θ₂` equal `θ₁.shiftVec - θ₂.shiftVec`. -/
@[simp, grind =] theorem sub_shiftVec (θ₁ θ₂ : ReLUNetworkParams L p) :
    (θ₁ - θ₂).shiftVec = θ₁.shiftVec - θ₂.shiftVec := rfl

/-- Weight matrices of `c • θ` equal `c • θ.weightMat`. -/
@[simp, grind =] theorem smul_weightMat (c : ℝ) (θ : ReLUNetworkParams L p) :
    (c • θ).weightMat = c • θ.weightMat := rfl

/-- Shift vectors of `c • θ` equal `c • θ.shiftVec`. -/
@[simp, grind =] theorem smul_shiftVec (c : ℝ) (θ : ReLUNetworkParams L p) :
    (c • θ).shiftVec = c • θ.shiftVec := rfl

variable (L p) in
/-- Linear equivalence flattening `ReLUNetworkParams L p` into the finite product space
`FlatParams L p`. -/
def flattenEquiv : ReLUNetworkParams L p ≃ₗ[ℝ] FlatParams L p where
  toFun θ := (fun j r c ↦ θ.weightMat j r c, fun j r ↦ θ.shiftVec j r)
  invFun q := { weightMat := fun j ↦ Matrix.of (q.1 j), shiftVec := q.2 }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := by ext <;> rfl
  right_inv q := by rcases q with ⟨w, v⟩; rfl

/-- First component evaluation of `flattenEquiv L p θ` recovers the weight matrix entries. -/
@[simp, grind =] theorem flattenEquiv_apply_fst (θ : ReLUNetworkParams L p)
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    (flattenEquiv L p θ).1 j r c = θ.weightMat j r c := rfl

/-- Second component evaluation of `flattenEquiv L p θ` recovers the shift vector entries. -/
@[simp, grind =] theorem flattenEquiv_apply_snd (θ : ReLUNetworkParams L p)
    (j : Fin L) (r : Fin (p j.succ.castSucc)) :
    (flattenEquiv L p θ).2 j r = θ.shiftVec j r := rfl

/-- Weight matrices of `(flattenEquiv L p).symm q` are given by `Matrix.of (q.1 j)`. -/
@[simp, grind =] theorem flattenEquiv_symm_apply_weightMat (q : FlatParams L p)
    (j : Fin (L + 1)) :
    ((flattenEquiv L p).symm q).weightMat j = Matrix.of (q.1 j) := rfl

/-- Shift vectors of `(flattenEquiv L p).symm q` are given by `q.2 j`. -/
@[simp, grind =] theorem flattenEquiv_symm_apply_shiftVec (q : FlatParams L p)
    (j : Fin L) :
    ((flattenEquiv L p).symm q).shiftVec j = q.2 j := rfl

/-- Induced supremum-normed additive commutative group structure on `ReLUNetworkParams L p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ReLUNetworkParams L p) :=
  NormedAddCommGroup.induced (ReLUNetworkParams L p) (FlatParams L p)
    (flattenEquiv L p) (flattenEquiv L p).injective

/-- Induced real normed space structure on `ReLUNetworkParams L p`. -/
instance instNormedSpace : NormedSpace ℝ (ReLUNetworkParams L p) :=
  NormedSpace.induced ℝ (ReLUNetworkParams L p) (FlatParams L p) (flattenEquiv L p)

/-- Finite-dimensionality of `ReLUNetworkParams L p` over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (ReLUNetworkParams L p) :=
  FiniteDimensional.of_injective (flattenEquiv L p).toLinearMap (flattenEquiv L p).injective

/-- Heine–Borel properness of `ReLUNetworkParams L p`. -/
instance instProperSpace : ProperSpace (ReLUNetworkParams L p) :=
  FiniteDimensional.proper ℝ (ReLUNetworkParams L p)

/-- The parameter norm `‖θ‖` coincides with the supremum norm of `flattenEquiv L p θ`. -/
theorem norm_eq_norm_flattenEquiv (θ : ReLUNetworkParams L p) :
    ‖θ‖ = ‖flattenEquiv L p θ‖ := rfl

/-- `flattenEquiv L p` is an isometry onto `FlatParams L p`. -/
theorem isometry_flattenEquiv (L : ℕ) (p : Fin (L + 2) → ℕ) :
    Isometry (flattenEquiv L p) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

variable (L p) in
/-- Linear isometric equivalence between `ReLUNetworkParams L p` and `FlatParams L p`. -/
def flattenIsometryEquiv : ReLUNetworkParams L p ≃ₗᵢ[ℝ] FlatParams L p where
  __ := flattenEquiv L p
  norm_map' _ := rfl

/-- Underlying evaluation of `flattenIsometryEquiv` coincides with `flattenEquiv`. -/
@[simp, grind =] theorem flattenIsometryEquiv_apply (θ : ReLUNetworkParams L p) :
    flattenIsometryEquiv L p θ = flattenEquiv L p θ := rfl

end ReLUNetworkParams

end Parameters

/-! ### 3. Network Evaluation, Entrywise Norm, and $\ell_0$ Sparsity -/

section EvaluationAndNorms

namespace ReLUNetworkParams

/-- Drop the final layer of `θ : ReLUNetworkParams (L + 1) p` to obtain the depth-`L` prefix
network on `fun k ↦ p k.castSucc`. -/
def initParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : ReLUNetworkParams (L + 1) p) :
    ReLUNetworkParams L (fun k ↦ p k.castSucc) where
  weightMat j := θ.weightMat j.castSucc
  shiftVec j := θ.shiftVec j.castSucc

/-- Weight matrix projection for the prefix truncation `initParams`. -/
@[simp, grind =] theorem initParams_weightMat {L : ℕ} {p : Fin (L + 3) → ℕ}
    (θ : ReLUNetworkParams (L + 1) p) (j : Fin (L + 1)) :
    θ.initParams.weightMat j = θ.weightMat j.castSucc := rfl

/-- Shift vector projection for the prefix truncation `initParams`. -/
@[simp, grind =] theorem initParams_shiftVec {L : ℕ} {p : Fin (L + 3) → ℕ}
    (θ : ReLUNetworkParams (L + 1) p) (j : Fin L) :
    θ.initParams.shiftVec j = θ.shiftVec j.castSucc := rfl

/-- Prefix truncation of the zero parameter tuple is zero. -/
@[simp, grind =] theorem initParams_zero {L : ℕ} {p : Fin (L + 3) → ℕ} :
    (0 : ReLUNetworkParams (L + 1) p).initParams = 0 := by
  ext <;> simp

/-- Auxiliary recursion for `evalLayer` over layer index `k < L + 1`. -/
def evalLayerAux {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : ReLUNetworkParams L p)
    (x : Fin (p 0) → ℝ) :
    (k : ℕ) → (hk : k < L + 1) → Fin (p ⟨k + 1, Nat.succ_lt_succ hk⟩) → ℝ
  | 0, hk => (θ.weightMat ⟨0, hk⟩).mulVec x
  | k + 1, hk =>
      (θ.weightMat ⟨k + 1, hk⟩).mulVec
        (shiftedReluVec (θ.shiftVec ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
          (evalLayerAux θ x k (Nat.lt_of_succ_lt hk)))

/-- Forward layer-by-layer pre-activation state `evalLayer θ x j` after `j + 1` affine maps. -/
def evalLayer {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : ReLUNetworkParams L p)
    (x : Fin (p 0) → ℝ) (j : Fin (L + 1)) : Fin (p j.succ) → ℝ :=
  evalLayerAux θ x j.val j.isLt

/-- Initial layer evaluation `evalLayer θ x 0` applies `(θ.weightMat 0).mulVec x`. -/
@[simp, grind =] theorem evalLayer_zero {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : ReLUNetworkParams L p) (x : Fin (p 0) → ℝ) :
    θ.evalLayer x 0 = (θ.weightMat 0).mulVec x := by
  simp only [evalLayer, Fin.val_zero]
  rfl

/-- Successor layer step for `evalLayer` via `shiftedReluVec` and `weightMat j.succ`. -/
@[simp, grind =] theorem evalLayer_succ {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : ReLUNetworkParams L p) (x : Fin (p 0) → ℝ) (j : Fin L) :
    θ.evalLayer x j.succ =
      (θ.weightMat j.succ).mulVec (shiftedReluVec (θ.shiftVec j) (θ.evalLayer x j.castSucc)) := by
  simp only [evalLayer, Fin.val_succ, Fin.val_castSucc]
  rfl

private lemma mulVec_castSucc_zero {L : ℕ} {p : Fin (L + 3) → ℕ}
    (A : Matrix (Fin (p (0 : Fin (L + 2)).succ)) (Fin (p (0 : Fin (L + 2)).castSucc)) ℝ)
    (x : Fin (p 0) → ℝ) :
    A.mulVec (x ∘ Fin.cast (congrArg p Fin.castSucc_zero)) = A.mulVec x := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rfl

private lemma evalLayerAux_initParams {L : ℕ} {p : Fin (L + 3) → ℕ}
    (θ : ReLUNetworkParams (L + 1) p) (x : Fin (p 0) → ℝ) :
    ∀ (k : ℕ) (hk : k < L + 1),
      evalLayerAux θ.initParams (x ∘ Fin.cast (congrArg p Fin.castSucc_zero)) k hk =
        evalLayerAux θ x k (Nat.lt_succ_of_lt hk)
  | 0, hk => mulVec_castSucc_zero (θ.weightMat 0) x
  | k + 1, hk => by
      rw [evalLayerAux, evalLayerAux, evalLayerAux_initParams θ x k (Nat.lt_of_succ_lt hk)]
      rfl

private lemma evalLayer_initParams {L : ℕ} {p : Fin (L + 3) → ℕ}
    (θ : ReLUNetworkParams (L + 1) p) (x : Fin (p 0) → ℝ) (j : Fin (L + 1)) :
    θ.initParams.evalLayer (x ∘ Fin.cast (congrArg p Fin.castSucc_zero)) j =
      θ.evalLayer x j.castSucc :=
  evalLayerAux_initParams θ x j.val j.isLt

/-- Feedforward ReLU network realization `x ↦ W_L σ_{v_{L-1}} ⋯ σ_{v_0} W_0 x`. -/
def evalNet : {L : ℕ} → {p : Fin (L + 2) → ℕ} → ReLUNetworkParams L p →
    (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)
  | 0, _, θ, x => (θ.weightMat 0).mulVec x
  | L + 1, _, θ, x =>
      (θ.weightMat (Fin.last (L + 1))).mulVec
        (shiftedReluVec (θ.shiftVec (Fin.last L)) (θ.initParams.evalNet x))

/-- Depth-`0` network evaluation reduces to multiplying by `θ.weightMat 0`. -/
theorem evalNet_zero_depth {p : Fin 2 → ℕ} (θ : ReLUNetworkParams 0 p) (x : Fin (p 0) → ℝ) :
    θ.evalNet x = (θ.weightMat 0).mulVec x := rfl

/-- Recursive unfolding of `evalNet` at depth `L + 1` in terms of `initParams`. -/
theorem evalNet_succ_depth {L : ℕ} {p : Fin (L + 3) → ℕ}
    (θ : ReLUNetworkParams (L + 1) p) (x : Fin (p 0) → ℝ) :
    θ.evalNet x =
      (θ.weightMat (Fin.last (L + 1))).mulVec
        (shiftedReluVec (θ.shiftVec (Fin.last L))
          (θ.initParams.evalNet (x ∘ Fin.cast (congrArg p Fin.castSucc_zero)))) := rfl

/-- Recursive network evaluation `evalNet` agrees with the final forward layer `evalLayer`. -/
theorem evalNet_eq_evalLayer_last {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : ReLUNetworkParams L p) (x : Fin (p 0) → ℝ) :
    θ.evalNet x = θ.evalLayer x (Fin.last L) := by
  induction L with
  | zero =>
      rw [evalNet_zero_depth]
      exact (evalLayer_zero θ x).symm
  | succ L ih =>
      rw [evalNet_succ_depth, ih, evalLayer_initParams]
      exact (evalLayer_succ θ x (Fin.last L)).symm

/-- The zero parameter tuple evaluates identically to `0`. -/
@[simp, grind =] theorem evalNet_zero {L : ℕ} {p : Fin (L + 2) → ℕ} (x : Fin (p 0) → ℝ) :
    (0 : ReLUNetworkParams L p).evalNet x = 0 := by
  induction L with
  | zero =>
      rw [evalNet_zero_depth, zero_weightMat, Pi.zero_apply, Matrix.zero_mulVec]
  | succ L ih =>
      rw [evalNet_succ_depth, initParams_zero, ih, zero_shiftVec, Pi.zero_apply,
        shiftedReluVec_zero, zero_weightMat, Pi.zero_apply, Matrix.zero_mulVec]

section MaxEntryAndSparsity

variable {L : ℕ} {p : Fin (L + 2) → ℕ}

/-- Entrywise maximum norm `max_{j, r, c} |W_j(r, c)| ∨ max_{j, r} |v_j(r)|` (with empty suprema
evaluating to `0`). -/
def maxEntryNorm (θ : ReLUNetworkParams L p) : ℝ :=
  ((max
    (Finset.univ.sup fun j : Fin (L + 1) ↦
      Finset.univ.sup fun r : Fin (p j.succ) ↦
        Finset.univ.sup fun c : Fin (p j.castSucc) ↦ ‖θ.weightMat j r c‖₊)
    (Finset.univ.sup fun j : Fin L ↦
      Finset.univ.sup fun r : Fin (p j.succ.castSucc) ↦ ‖θ.shiftVec j r‖₊) : ℝ≥0) : ℝ)

/-- `maxEntryNorm θ` equals the induced parameter norm `‖θ‖`. -/
theorem maxEntryNorm_eq_norm (θ : ReLUNetworkParams L p) : θ.maxEntryNorm = ‖θ‖ := by
  rw [norm_eq_norm_flattenEquiv, Prod.norm_def, Pi.norm_def, Pi.norm_def]
  simp only [maxEntryNorm, Pi.nnNorm_def, flattenEquiv_apply_fst, flattenEquiv_apply_snd,
    NNReal.coe_max]

/-- `maxEntryNorm θ` is always nonnegative. -/
theorem maxEntryNorm_nonneg (θ : ReLUNetworkParams L p) : 0 ≤ θ.maxEntryNorm := by
  rw [maxEntryNorm_eq_norm]
  exact norm_nonneg θ

/-- The zero parameter tuple has `maxEntryNorm` equal to `0`. -/
@[simp, grind =] theorem maxEntryNorm_zero : (0 : ReLUNetworkParams L p).maxEntryNorm = 0 := by
  rw [maxEntryNorm_eq_norm, norm_zero]

/-- Every weight matrix entry is bounded in absolute value by `θ.maxEntryNorm`. -/
theorem abs_weightMat_le_maxEntryNorm (θ : ReLUNetworkParams L p)
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    |θ.weightMat j r c| ≤ θ.maxEntryNorm := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, maxEntryNorm]
  refine NNReal.coe_le_coe.mpr (le_max_of_le_left ?_)
  exact (Finset.le_sup (Finset.mem_univ c)).trans
    ((Finset.le_sup (f := fun r ↦ Finset.univ.sup fun c ↦ ‖θ.weightMat j r c‖₊)
      (Finset.mem_univ r)).trans
      (Finset.le_sup (f := fun j ↦ Finset.univ.sup fun r ↦
        Finset.univ.sup fun c ↦ ‖θ.weightMat j r c‖₊) (Finset.mem_univ j)))

/-- Every shift vector entry is bounded in absolute value by `θ.maxEntryNorm`. -/
theorem abs_shiftVec_le_maxEntryNorm (θ : ReLUNetworkParams L p)
    (j : Fin L) (r : Fin (p j.succ.castSucc)) :
    |θ.shiftVec j r| ≤ θ.maxEntryNorm := by
  rw [← Real.norm_eq_abs, ← coe_nnNorm, maxEntryNorm]
  refine NNReal.coe_le_coe.mpr (le_max_of_le_right ?_)
  exact (Finset.le_sup (Finset.mem_univ r)).trans
    (Finset.le_sup (f := fun j ↦ Finset.univ.sup fun r ↦ ‖θ.shiftVec j r‖₊)
      (Finset.mem_univ j))

/-- Characterization of `θ.maxEntryNorm ≤ B` for `0 ≤ B` by entrywise bounds on weights and
shifts. -/
theorem maxEntryNorm_le_iff (θ : ReLUNetworkParams L p) {B : ℝ} (hB : 0 ≤ B) :
    θ.maxEntryNorm ≤ B ↔
      (∀ j r c, |θ.weightMat j r c| ≤ B) ∧ (∀ j r, |θ.shiftVec j r| ≤ B) := by
  constructor
  · intro h
    exact ⟨fun j r c ↦ (abs_weightMat_le_maxEntryNorm θ j r c).trans h,
      fun j r ↦ (abs_shiftVec_le_maxEntryNorm θ j r).trans h⟩
  · rintro ⟨hw, hs⟩
    lift B to ℝ≥0 using hB
    rw [maxEntryNorm, NNReal.coe_le_coe, max_le_iff]
    refine ⟨Finset.sup_le fun j _ ↦ Finset.sup_le fun r _ ↦ Finset.sup_le fun c _ ↦ ?_,
      Finset.sup_le fun j _ ↦ Finset.sup_le fun r _ ↦ ?_⟩
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hw j r c
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hs j r

/-- Number of nonzero scalar entries (`ℓ₀` sparsity count) across all weight matrices and shift
vectors of `θ`. -/
def sparsity (θ : ReLUNetworkParams L p) : ℕ := by
  classical
  exact
    (∑ j : Fin (L + 1),
      (Finset.univ.filter (fun rc : Fin (p j.succ) × Fin (p j.castSucc) ↦
        θ.weightMat j rc.1 rc.2 ≠ 0)).card) +
    (∑ j : Fin L,
      (Finset.univ.filter (fun r : Fin (p j.succ.castSucc) ↦ θ.shiftVec j r ≠ 0)).card)

/-- Definitional expansion of `ReLUNetworkParams.sparsity` for any `Decidable` instances. -/
theorem sparsity_def (θ : ReLUNetworkParams L p)
    [∀ j (rc : Fin (p j.succ) × Fin (p j.castSucc)), Decidable (θ.weightMat j rc.1 rc.2 ≠ 0)]
    [∀ j (r : Fin (p j.succ.castSucc)), Decidable (θ.shiftVec j r ≠ 0)] :
    θ.sparsity =
      (∑ j : Fin (L + 1),
        (Finset.univ.filter (fun rc : Fin (p j.succ) × Fin (p j.castSucc) ↦
          θ.weightMat j rc.1 rc.2 ≠ 0)).card) +
      (∑ j : Fin L,
        (Finset.univ.filter (fun r : Fin (p j.succ.castSucc) ↦ θ.shiftVec j r ≠ 0)).card) := by
  classical
  unfold sparsity
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> congr 1 <;>
    exact Finset.filter_congr_decidable _ _ _

/-- The zero parameter tuple has `ℓ₀` sparsity `0`. -/
@[simp, grind =] theorem sparsity_zero : (0 : ReLUNetworkParams L p).sparsity = 0 := by
  classical
  rw [sparsity_def]
  simp

/-- `θ.sparsity` is always nonnegative. -/
theorem sparsity_nonneg (θ : ReLUNetworkParams L p) : 0 ≤ θ.sparsity :=
  Nat.zero_le _

/-- Monotonicity of `sparsity` under entrywise support inclusion. -/
theorem sparsity_le_of_entrywise (θ₁ θ₂ : ReLUNetworkParams L p)
    (hw : ∀ j r c, θ₁.weightMat j r c ≠ 0 → θ₂.weightMat j r c ≠ 0)
    (hs : ∀ j r, θ₁.shiftVec j r ≠ 0 → θ₂.shiftVec j r ≠ 0) :
    θ₁.sparsity ≤ θ₂.sparsity := by
  classical
  rw [sparsity_def, sparsity_def]
  refine Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ Finset.card_le_card ?_)
    (Finset.sum_le_sum fun j _ ↦ Finset.card_le_card ?_)
  · intro rc hrc
    rw [Finset.mem_filter] at hrc ⊢
    exact ⟨hrc.1, hw j rc.1 rc.2 hrc.2⟩
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hs j r hr.2⟩

end MaxEntryAndSparsity

end ReLUNetworkParams

end EvaluationAndNorms

/-! ### 4. Lipschitz Regularity, Continuity, Measurability, and Closedness -/

section RegularityAndClosedness

private lemma lipschitzWith_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith ⟨Matrix.maxRowL1Norm A, Matrix.maxRowL1Norm_nonneg A⟩ A.mulVec := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← Matrix.mulVec_sub]
  exact Matrix.norm_mulVec_le_maxRowL1Norm_mul A (x - y)

private lemma lipschitzWith_comp_finCast {m n : ℕ} (h : m = n) :
    LipschitzWith 1 (fun x : Fin n → ℝ ↦ x ∘ Fin.cast h) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y (i.cast h)

namespace ReLUNetworkParams

/-- Explicit product Lipschitz constant `∏_{j=0}^L Matrix.maxRowL1Norm (θ.weightMat j)` for
`θ.evalNet`. -/
def evalLipschitzConst : {L : ℕ} → {p : Fin (L + 2) → ℕ} → ReLUNetworkParams L p → ℝ≥0
  | 0, _, θ => ⟨Matrix.maxRowL1Norm (θ.weightMat 0), Matrix.maxRowL1Norm_nonneg _⟩
  | _ + 1, _, θ =>
      ⟨Matrix.maxRowL1Norm (θ.weightMat (Fin.last _)), Matrix.maxRowL1Norm_nonneg _⟩ *
        θ.initParams.evalLipschitzConst

/-- Every ReLU network `θ.evalNet` is globally Lipschitz with constant `θ.evalLipschitzConst`. -/
theorem lipschitzWith_evalNet {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : ReLUNetworkParams L p) :
    LipschitzWith θ.evalLipschitzConst θ.evalNet := by
  induction L with
  | zero =>
      exact lipschitzWith_mulVec (θ.weightMat 0)
  | succ L ih =>
      have heq :
          θ.evalNet =
            ((θ.weightMat (Fin.last (L + 1))).mulVec ∘
              shiftedReluVec (θ.shiftVec (Fin.last L)) ∘
              θ.initParams.evalNet ∘
              (fun x : Fin (p 0) → ℝ ↦ x ∘ Fin.cast (congrArg p Fin.castSucc_zero))) := rfl
      have hcomp :=
        (lipschitzWith_mulVec (θ.weightMat (Fin.last (L + 1)))).comp
          ((lipschitzWith_shiftedReluVec (θ.shiftVec (Fin.last L))).comp
            ((ih θ.initParams).comp (lipschitzWith_comp_finCast (congrArg p Fin.castSucc_zero))))
      rw [heq]
      simpa only [one_mul, mul_one, evalLipschitzConst] using hcomp

/-- Every ReLU network `θ.evalNet` admits a global Lipschitz constant `K : ℝ≥0`. -/
theorem exists_lipschitzWith_evalNet {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : ReLUNetworkParams L p) :
    ∃ K : ℝ≥0, LipschitzWith K θ.evalNet :=
  ⟨θ.evalLipschitzConst, θ.lipschitzWith_evalNet⟩

/-- Continuity of `θ.evalNet` in the input vector `x`. -/
@[fun_prop] theorem continuous_evalNet {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : ReLUNetworkParams L p) :
    Continuous θ.evalNet :=
  θ.lipschitzWith_evalNet.continuous

/-- Borel measurability of `θ.evalNet` in the input vector `x`. -/
@[fun_prop] theorem measurable_evalNet {L : ℕ} {p : Fin (L + 2) → ℕ}
    (θ : ReLUNetworkParams L p) :
    Measurable θ.evalNet :=
  θ.continuous_evalNet.measurable

private lemma continuous_weightMat_entry {L : ℕ} {p : Fin (L + 2) → ℕ}
    (j : Fin (L + 1)) (r : Fin (p j.succ)) (c : Fin (p j.castSucc)) :
    Continuous (fun θ : ReLUNetworkParams L p ↦ θ.weightMat j r c) := by
  have h1 : Continuous (flattenEquiv L p) := (isometry_flattenEquiv L p).continuous
  exact (continuous_apply c).comp ((continuous_apply r).comp ((continuous_apply j).comp
    (continuous_fst.comp h1)))

private lemma continuous_shiftVec {L : ℕ} {p : Fin (L + 2) → ℕ} (j : Fin L) :
    Continuous (fun θ : ReLUNetworkParams L p ↦ θ.shiftVec j) := by
  have h1 : Continuous (flattenEquiv L p) := (isometry_flattenEquiv L p).continuous
  exact (continuous_apply j).comp (continuous_snd.comp h1)

/-- Prefix truncation `θ ↦ θ.initParams` is continuous. -/
@[fun_prop] theorem continuous_initParams {L : ℕ} {p : Fin (L + 3) → ℕ} :
    Continuous (initParams (L := L) (p := p)) := by
  rw [(isometry_flattenEquiv L (fun k ↦ p k.castSucc)).isUniformInducing.isInducing.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun j ↦ continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    exact continuous_weightMat_entry j.castSucc r c
  · refine continuous_pi fun j ↦ continuous_pi fun r ↦ ?_
    exact (continuous_apply r).comp (continuous_shiftVec j.castSucc)

/-- Joint continuity of `(θ, x) ↦ θ.evalNet x` in parameters and inputs. -/
theorem continuous_evalNet_uncurry {L : ℕ} {p : Fin (L + 2) → ℕ} :
    Continuous (fun q : ReLUNetworkParams L p × (Fin (p 0) → ℝ) ↦ q.1.evalNet q.2) := by
  induction L with
  | zero =>
      refine continuous_pi fun r ↦ ?_
      change Continuous (fun q : ReLUNetworkParams 0 p × (Fin (p 0) → ℝ) ↦
        ∑ c : Fin (p (0 : Fin 1).castSucc), q.1.weightMat 0 r c * q.2 c)
      have hterm : ∀ c : Fin (p (0 : Fin 1).castSucc),
          Continuous (fun q : ReLUNetworkParams 0 p × (Fin (p 0) → ℝ) ↦
            q.1.weightMat 0 r c * q.2 c) := fun c ↦
        ((continuous_weightMat_entry 0 r c).comp continuous_fst).mul
          ((continuous_apply c).comp continuous_snd)
      fun_prop
  | succ L ih =>
      have hcast :
          Continuous (fun q : ReLUNetworkParams (L + 1) p × (Fin (p 0) → ℝ) ↦
            q.2 ∘ Fin.cast (congrArg p Fin.castSucc_zero)) :=
        continuous_pi fun i ↦ (continuous_apply (i.cast (congrArg p Fin.castSucc_zero))).comp
          continuous_snd
      have hprev :
          Continuous (fun q : ReLUNetworkParams (L + 1) p × (Fin (p 0) → ℝ) ↦
            q.1.initParams.evalNet (q.2 ∘ Fin.cast (congrArg p Fin.castSucc_zero))) :=
        ih.comp ((continuous_initParams.comp continuous_fst).prodMk hcast)
      have hact :
          Continuous (fun q : ReLUNetworkParams (L + 1) p × (Fin (p 0) → ℝ) ↦
            shiftedReluVec (q.1.shiftVec (Fin.last L))
              (q.1.initParams.evalNet (q.2 ∘ Fin.cast (congrArg p Fin.castSucc_zero)))) :=
        continuous_shiftedReluVec_uncurry.comp
          (((continuous_shiftVec (Fin.last L)).comp continuous_fst).prodMk hprev)
      refine continuous_pi fun r ↦ ?_
      change Continuous (fun q : ReLUNetworkParams (L + 1) p × (Fin (p 0) → ℝ) ↦
        ∑ c : Fin (p (Fin.last (L + 1)).castSucc),
          q.1.weightMat (Fin.last (L + 1)) r c *
            shiftedReluVec (q.1.shiftVec (Fin.last L))
              (q.1.initParams.evalNet (q.2 ∘ Fin.cast (congrArg p Fin.castSucc_zero))) c)
      have hterm : ∀ c : Fin (p (Fin.last (L + 1)).castSucc),
          Continuous (fun q : ReLUNetworkParams (L + 1) p × (Fin (p 0) → ℝ) ↦
            q.1.weightMat (Fin.last (L + 1)) r c *
              shiftedReluVec (q.1.shiftVec (Fin.last L))
                (q.1.initParams.evalNet (q.2 ∘ Fin.cast (congrArg p Fin.castSucc_zero))) c) :=
        fun c ↦
          ((continuous_weightMat_entry (Fin.last (L + 1)) r c).comp continuous_fst).mul
            ((continuous_apply c).comp hact)
      fun_prop

/-- For every fixed input `x`, parameter evaluation `θ ↦ θ.evalNet x` is continuous. -/
@[fun_prop] theorem continuous_evalNet_param {L : ℕ} {p : Fin (L + 2) → ℕ} (x : Fin (p 0) → ℝ) :
    Continuous (fun θ : ReLUNetworkParams L p ↦ θ.evalNet x) :=
  continuous_evalNet_uncurry.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `maxEntryNorm` on `ReLUNetworkParams L p`. -/
@[fun_prop] theorem continuous_maxEntryNorm {L : ℕ} {p : Fin (L + 2) → ℕ} :
    Continuous (maxEntryNorm (L := L) (p := p)) := by
  simpa only [funext maxEntryNorm_eq_norm] using continuous_norm

/-- The entrywise norm sublevel set `{θ | θ.maxEntryNorm ≤ B}` is closed. -/
theorem isClosed_maxEntryNorm_le {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsClosed {θ : ReLUNetworkParams L p | θ.maxEntryNorm ≤ B} :=
  isClosed_le continuous_maxEntryNorm continuous_const

/-- The entrywise norm sublevel set `{θ | θ.maxEntryNorm ≤ B}` is compact. -/
theorem isCompact_maxEntryNorm_le {L : ℕ} {p : Fin (L + 2) → ℕ} (B : ℝ) :
    IsCompact {θ : ReLUNetworkParams L p | θ.maxEntryNorm ≤ B} := by
  have heq : {θ : ReLUNetworkParams L p | θ.maxEntryNorm ≤ B} = Metric.closedBall 0 B := by
    ext θ
    simp [Metric.mem_closedBall, maxEntryNorm_eq_norm]
  rw [heq]
  exact isCompact_closedBall 0 B

/-- Lower semicontinuity of `ℓ₀` sparsity: `{θ | θ.sparsity ≤ s}` is closed. -/
theorem isClosed_sparsity_le {L : ℕ} {p : Fin (L + 2) → ℕ} (s : ℕ) :
    IsClosed {θ : ReLUNetworkParams L p | θ.sparsity ≤ s} := by
  classical
  rw [← isOpen_compl_iff]
  have hcompl : ({θ : ReLUNetworkParams L p | θ.sparsity ≤ s}ᶜ) =
      {θ : ReLUNetworkParams L p | s < θ.sparsity} := by
    ext θ
    simp
  rw [hcompl, isOpen_iff_mem_nhds]
  intro θ₀ hθ₀
  let W₀ : (j : Fin (L + 1)) → Finset (Fin (p j.succ) × Fin (p j.castSucc)) :=
    fun j ↦ Finset.univ.filter fun rc ↦ θ₀.weightMat j rc.1 rc.2 ≠ 0
  let V₀ : (j : Fin L) → Finset (Fin (p j.succ.castSucc)) :=
    fun j ↦ Finset.univ.filter fun r ↦ θ₀.shiftVec j r ≠ 0
  let U : Set (ReLUNetworkParams L p) :=
    (⋂ j : Fin (L + 1), ⋂ rc ∈ W₀ j, {θ | θ.weightMat j rc.1 rc.2 ≠ 0}) ∩
      (⋂ j : Fin L, ⋂ r ∈ V₀ j, {θ | θ.shiftVec j r ≠ 0})
  have hU_open : IsOpen U := by
    refine IsOpen.inter (isOpen_iInter_of_finite fun j ↦ ?_) (isOpen_iInter_of_finite fun j ↦ ?_)
    · exact isOpen_biInter_finset fun rc _ ↦
        isOpen_compl_singleton.preimage (continuous_weightMat_entry j rc.1 rc.2)
    · exact isOpen_biInter_finset fun r _ ↦
        isOpen_compl_singleton.preimage ((continuous_apply r).comp (continuous_shiftVec j))
  have hθ₀U : θ₀ ∈ U := by
    simp only [U, W₀, V₀, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_ofPred_eq]
    exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hθ₀U) fun θ hθ ↦ ?_
  simp only [U, W₀, V₀, mem_inter_iff, mem_iInter, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_ofPred_eq] at hθ
  have hle : θ₀.sparsity ≤ θ.sparsity :=
    sparsity_le_of_entrywise θ₀ θ (fun j r c h ↦ hθ.1 j (r, c) h) hθ.2
  exact lt_of_lt_of_le hθ₀ hle

/-- The uniform output-bound set `{θ | ∀ x, ‖θ.evalNet x‖ ≤ F}` is closed. -/
theorem isClosed_evalNet_bound {L : ℕ} {p : Fin (L + 2) → ℕ} (F : ℝ) :
    IsClosed {θ : ReLUNetworkParams L p | ∀ x, ‖θ.evalNet x‖ ≤ F} := by
  have heq : {θ : ReLUNetworkParams L p | ∀ x, ‖θ.evalNet x‖ ≤ F} =
      ⋂ x : Fin (p 0) → ℝ, {θ : ReLUNetworkParams L p | ‖θ.evalNet x‖ ≤ F} := by
    ext θ
    simp
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_le (continuous_norm.comp (continuous_evalNet_param x))
    continuous_const

end ReLUNetworkParams

end RegularityAndClosedness

/-! ### 5. Sparse Bounded ReLU Classes, Compactness, Attainment, and Measurability -/

section SparseClasses

/-- Sparse bounded feedforward ReLU parameter class: entrywise norm at most `1`, `ℓ₀` sparsity
at most `s`, and uniform output norm at most `F` on `Fin (p 0) → ℝ`. -/
def sparseReLUParams (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    Set (ReLUNetworkParams L p) :=
  {θ | θ.maxEntryNorm ≤ 1 ∧ θ.sparsity ≤ s ∧ ∀ x, ‖θ.evalNet x‖ ≤ F}

/-- Definitional expansion of `sparseReLUParams`. -/
theorem sparseReLUParams_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    sparseReLUParams L p s F =
      {θ | θ.maxEntryNorm ≤ 1 ∧ θ.sparsity ≤ s ∧ ∀ x, ‖θ.evalNet x‖ ≤ F} := rfl

/-- Membership characterization for `sparseReLUParams L p s F`. -/
@[simp, grind =] theorem mem_sparseReLUParams {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {θ : ReLUNetworkParams L p} :
    θ ∈ sparseReLUParams L p s F ↔
      θ.maxEntryNorm ≤ 1 ∧ θ.sparsity ≤ s ∧ ∀ x, ‖θ.evalNet x‖ ≤ F := Iff.rfl

/-- The zero parameter tuple belongs to `sparseReLUParams L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_sparseReLUParams {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : ReLUNetworkParams L p) ∈ sparseReLUParams L p s F := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [ReLUNetworkParams.maxEntryNorm_zero]
    exact zero_le_one
  · rw [ReLUNetworkParams.sparsity_zero]
    exact Nat.zero_le s
  · rw [ReLUNetworkParams.evalNet_zero, norm_zero]
    exact hF

/-- `sparseReLUParams L p s F` is nonempty whenever `0 ≤ F`. -/
theorem nonempty_sparseReLUParams {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (sparseReLUParams L p s F).Nonempty :=
  ⟨0, zero_mem_sparseReLUParams hF⟩

/-- Monotonicity of `sparseReLUParams` in the sparsity budget `s` and output bound `F`. -/
theorem sparseReLUParams_mono {L : ℕ} {p : Fin (L + 2) → ℕ} {s₁ s₂ : ℕ} {F₁ F₂ : ℝ}
    (hs : s₁ ≤ s₂) (hF : F₁ ≤ F₂) :
    sparseReLUParams L p s₁ F₁ ⊆ sparseReLUParams L p s₂ F₂ := by
  intro θ hθ
  exact ⟨hθ.1, hθ.2.1.trans hs, fun x ↦ (hθ.2.2 x).trans hF⟩

/-- **Heine–Borel compactness** of `sparseReLUParams L p s F` in `ReLUNetworkParams L p`. -/
theorem isCompact_sparseReLUParams (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    IsCompact (sparseReLUParams L p s F) := by
  have heq : sparseReLUParams L p s F =
      ({θ : ReLUNetworkParams L p | θ.maxEntryNorm ≤ 1} ∩
        {θ : ReLUNetworkParams L p | θ.sparsity ≤ s}) ∩
        {θ : ReLUNetworkParams L p | ∀ x, ‖θ.evalNet x‖ ≤ F} := by
    ext θ
    simp [sparseReLUParams, and_assoc]
  rw [heq]
  exact ((ReLUNetworkParams.isCompact_maxEntryNorm_le 1).inter_right
    (ReLUNetworkParams.isClosed_sparsity_le s)).inter_right
    (ReLUNetworkParams.isClosed_evalNet_bound F)

/-- Function class realized by `sparseReLUParams L p s F` truncated via `Set.indicator K` to
a domain `K : Set (Fin (p 0) → ℝ)`. -/
def sparseReLUNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (K : Set (Fin (p 0) → ℝ)) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {Set.indicator K θ.evalNet | θ ∈ sparseReLUParams L p s F}

/-- Definitional expansion of `sparseReLUNetworkClass`. -/
theorem sparseReLUNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (K : Set (Fin (p 0) → ℝ)) :
    sparseReLUNetworkClass L p s F K =
      {Set.indicator K θ.evalNet | θ ∈ sparseReLUParams L p s F} := rfl

/-- Membership characterization for `sparseReLUNetworkClass L p s F K`. -/
@[simp, grind =] theorem mem_sparseReLUNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    {F : ℝ} {K : Set (Fin (p 0) → ℝ)}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ sparseReLUNetworkClass L p s F K ↔
      ∃ θ ∈ sparseReLUParams L p s F, Set.indicator K θ.evalNet = f := Iff.rfl

/-- The zero function belongs to `sparseReLUNetworkClass L p s F K` whenever `0 ≤ F`. -/
theorem zero_mem_sparseReLUNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) (K : Set (Fin (p 0) → ℝ)) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈
      sparseReLUNetworkClass L p s F K := by
  refine ⟨0, zero_mem_sparseReLUParams hF, ?_⟩
  ext x i
  by_cases hx : x ∈ K <;> simp [hx]

/-- Pointwise norm bound `‖f x‖ ≤ F` for every `f ∈ sparseReLUNetworkClass L p s F K`
when `0 ≤ F`. -/
theorem norm_le_of_mem_sparseReLUNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {K : Set (Fin (p 0) → ℝ)}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)}
    (hf : f ∈ sparseReLUNetworkClass L p s F K) (x : Fin (p 0) → ℝ) :
    ‖f x‖ ≤ F := by
  obtain ⟨θ, hθ, rfl⟩ := hf
  by_cases hx : x ∈ K
  · simpa [Set.indicator_of_mem hx] using hθ.2.2 x
  · simpa [Set.indicator_of_notMem hx] using hF

/-- Scalar-valued specialization of `sparseReLUNetworkClass` when the output width
`p (Fin.last (L + 1))` equals `1`. -/
def sparseReLUScalarClass (L : ℕ) (p : Fin (L + 2) → ℕ)
    (hp : p (Fin.last (L + 1)) = 1) (s : ℕ) (F : ℝ) (K : Set (Fin (p 0) → ℝ)) :
    Set ((Fin (p 0) → ℝ) → ℝ) :=
  {Set.indicator K (fun x ↦ θ.evalNet x ⟨0, by omega⟩) | θ ∈ sparseReLUParams L p s F}

/-- Definitional expansion of `sparseReLUScalarClass`. -/
theorem sparseReLUScalarClass_def (L : ℕ) (p : Fin (L + 2) → ℕ)
    (hp : p (Fin.last (L + 1)) = 1) (s : ℕ) (F : ℝ) (K : Set (Fin (p 0) → ℝ)) :
    sparseReLUScalarClass L p hp s F K =
      {Set.indicator K (fun x ↦ θ.evalNet x ⟨0, by omega⟩) | θ ∈ sparseReLUParams L p s F} :=
  rfl

/-- Membership characterization for `sparseReLUScalarClass L p hp s F K`. -/
@[simp, grind =] theorem mem_sparseReLUScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} {K : Set (Fin (p 0) → ℝ)}
    {f : (Fin (p 0) → ℝ) → ℝ} :
    f ∈ sparseReLUScalarClass L p hp s F K ↔
      ∃ θ ∈ sparseReLUParams L p s F,
        Set.indicator K (fun x ↦ θ.evalNet x ⟨0, by omega⟩) = f := Iff.rfl

/-- The zero scalar function belongs to `sparseReLUScalarClass L p hp s F K` whenever `0 ≤ F`. -/
theorem zero_mem_sparseReLUScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} (hF : 0 ≤ F)
    (K : Set (Fin (p 0) → ℝ)) :
    (0 : (Fin (p 0) → ℝ) → ℝ) ∈ sparseReLUScalarClass L p hp s F K := by
  refine ⟨0, zero_mem_sparseReLUParams hF, ?_⟩
  ext x
  simp

/-- Pointwise absolute-value bound `|f x| ≤ F` for `f ∈ sparseReLUScalarClass L p hp s F K`
when `0 ≤ F`. -/
theorem abs_le_of_mem_sparseReLUScalarClass {L : ℕ} {p : Fin (L + 2) → ℕ}
    {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ} (hF : 0 ≤ F)
    {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → ℝ}
    (hf : f ∈ sparseReLUScalarClass L p hp s F K) (x : Fin (p 0) → ℝ) :
    |f x| ≤ F := by
  obtain ⟨θ, hθ, rfl⟩ := hf
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (θ.evalNet x) ⟨0, by omega⟩).trans (hθ.2.2 x)
  · simpa [Set.indicator_of_notMem hx] using hF

/-- Relationship between `sparseReLUScalarClass` and `sparseReLUNetworkClass` via evaluation at
the unique output coordinate `⟨0, _⟩`. -/
theorem mem_sparseReLUScalarClass_iff_exists_mem_sparseReLUNetworkClass
    {L : ℕ} {p : Fin (L + 2) → ℕ} {hp : p (Fin.last (L + 1)) = 1} {s : ℕ} {F : ℝ}
    {K : Set (Fin (p 0) → ℝ)} {f : (Fin (p 0) → ℝ) → ℝ} :
    f ∈ sparseReLUScalarClass L p hp s F K ↔
      ∃ g ∈ sparseReLUNetworkClass L p s F K, ∀ x, f x = g x ⟨0, by omega⟩ := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨Set.indicator K θ.evalNet, ⟨θ, hθ, rfl⟩, fun x ↦ ?_⟩
    by_cases hx : x ∈ K <;> simp [hx]
  · rintro ⟨g, ⟨θ, hθ, rfl⟩, hg⟩
    refine ⟨θ, hθ, ?_⟩
    ext x
    rw [hg x]
    by_cases hx : x ∈ K <;> simp [hx]

/-- **Continuous empirical-risk attainment** on `sparseReLUParams L p s F`: any real-valued
objective continuous on `sparseReLUParams L p s F` attains its global minimum on the class
whenever `0 ≤ F`. -/
theorem exists_minimizer_on_sparseReLUParams {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {loss : ReLUNetworkParams L p → ℝ}
    (hcont : ContinuousOn loss (sparseReLUParams L p s F)) :
    ∃ θ₀ ∈ sparseReLUParams L p s F, ∀ θ ∈ sparseReLUParams L p s F, loss θ₀ ≤ loss θ :=
  (isCompact_sparseReLUParams L p s F).exists_isMinOn (nonempty_sparseReLUParams hF) hcont

/-- **Continuous objective attainment** on `sparseReLUNetworkClass L p s F K`: any functional `J`
whose pullback `θ ↦ J (Set.indicator K θ.evalNet)` is continuous on `sparseReLUParams L p s F`
attains its minimum in `sparseReLUNetworkClass L p s F K` whenever `0 ≤ F`. -/
theorem exists_minimizer_on_sparseReLUNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hF : 0 ≤ F) {K : Set (Fin (p 0) → ℝ)}
    {J : ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) → ℝ}
    (hcont : ContinuousOn (fun θ : ReLUNetworkParams L p ↦ J (Set.indicator K θ.evalNet))
      (sparseReLUParams L p s F)) :
    ∃ f₀ ∈ sparseReLUNetworkClass L p s F K,
      ∀ f ∈ sparseReLUNetworkClass L p s F K, J f₀ ≤ J f := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := exists_minimizer_on_sparseReLUParams hF hcont
  refine ⟨Set.indicator K θ₀.evalNet, ⟨θ₀, hθ₀, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact hmin θ hθ

/-- **Finite-sample empirical-risk attainment**: for any sample points
`x : Fin n → (Fin (p 0) → ℝ)` and pointwise continuous losses
`ℓ : Fin n → (Fin (p (Fin.last (L + 1))) → ℝ) → ℝ`, the empirical risk
`θ ↦ ∑ i : Fin n, ℓ i (θ.evalNet (x i))` attains its global minimum on
`sparseReLUParams L p s F` whenever `0 ≤ F`. -/
theorem exists_empiricalRisk_minimizer_on_sparseReLUParams {L n : ℕ} {p : Fin (L + 2) → ℕ}
    {s : ℕ} {F : ℝ} (hF : 0 ≤ F) (x : Fin n → (Fin (p 0) → ℝ))
    (ℓ : Fin n → (Fin (p (Fin.last (L + 1))) → ℝ) → ℝ)
    (hℓ : ∀ i, Continuous (ℓ i)) :
    ∃ θ₀ ∈ sparseReLUParams L p s F,
      ∀ θ ∈ sparseReLUParams L p s F,
        (∑ i : Fin n, ℓ i (θ₀.evalNet (x i))) ≤ ∑ i : Fin n, ℓ i (θ.evalNet (x i)) := by
  refine exists_minimizer_on_sparseReLUParams hF (Continuous.continuousOn ?_)
  have hterm : ∀ i : Fin n, Continuous (fun θ : ReLUNetworkParams L p ↦ ℓ i (θ.evalNet (x i))) :=
    fun i ↦ (hℓ i).comp (ReLUNetworkParams.continuous_evalNet_param (x i))
  fun_prop

/-- **Separable countable-infimum representation**: there exists a fixed countable dense subset
`D ⊆ sparseReLUParams L p s F` along which the infimum of every continuous objective over
`sparseReLUParams L p s F` is unchanged. -/
theorem exists_countable_dense_iInf_sparseReLUParams (L : ℕ) (p : Fin (L + 2) → ℕ)
    (s : ℕ) (F : ℝ) :
    ∃ D : Set (ReLUNetworkParams L p),
      D ⊆ sparseReLUParams L p s F ∧ D.Countable ∧ sparseReLUParams L p s F ⊆ closure D ∧
      ∀ loss : ReLUNetworkParams L p → ℝ,
        ContinuousOn loss (sparseReLUParams L p s F) →
        sInf (loss '' sparseReLUParams L p s F) = sInf (loss '' D) ∧
          (⨅ θ : sparseReLUParams L p s F, loss θ) = (⨅ θ : D, loss θ) := by
  obtain ⟨D, hDS, hDc, hScl⟩ := (isCompact_sparseReLUParams L p s F).exists_countable_dense_subset
  refine ⟨D, hDS, hDc, hScl, fun loss hcont ↦ ?_⟩
  have hsInf_eq : sInf (loss '' sparseReLUParams L p s F) = sInf (loss '' D) := by
    rcases (sparseReLUParams L p s F).eq_empty_or_nonempty with hS | hS
    · have hD : D = ∅ := Set.eq_empty_of_subset hDS hS
      simp [hS, hD]
    · have hD_ne : D.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hD
        rw [hD, closure_empty, Set.subset_empty_iff] at hScl
        exact hS.ne_empty hScl
      have hS_bdd : BddBelow (loss '' sparseReLUParams L p s F) :=
        (isCompact_sparseReLUParams L p s F).bddBelow_image hcont
      have hD_bdd : BddBelow (loss '' D) := hS_bdd.mono (Set.image_mono hDS)
      refine le_antisymm ?_ ?_
      · exact csInf_le_csInf hS_bdd (hD_ne.image loss) (Set.image_mono hDS)
      · refine le_csInf (hS.image loss) ?_
        rintro _ ⟨θ, hθS, rfl⟩
        obtain ⟨u, huD, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp (hScl hθS)
        have hcont_at : ContinuousWithinAt loss (sparseReLUParams L p s F) θ := hcont θ hθS
        have hu_nhds : Tendsto u atTop (𝓝[sparseReLUParams L p s F] θ) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
            (Eventually.of_forall fun n ↦ hDS (huD n))
        have hloss_tendsto : Tendsto (loss ∘ u) atTop (𝓝 (loss θ)) :=
          hcont_at.tendsto.comp hu_nhds
        exact ge_of_tendsto hloss_tendsto (Eventually.of_forall fun n ↦
          csInf_le hD_bdd ⟨u n, huD n, rfl⟩)
  refine ⟨hsInf_eq, ?_⟩
  rw [iInf, iInf, ← Set.image_eq_range, ← Set.image_eq_range]
  exact hsInf_eq

/-- **Borel measurability of infimal losses**: for any measurable space `Ω` and any loss
`loss : Ω → ReLUNetworkParams L p → ℝ` that is measurable in `ω` for each parameter `θ` and
continuous in `θ` on `sparseReLUParams L p s F` for each `ω`, the infimal loss
`ω ↦ sInf ((loss ω) '' sparseReLUParams L p s F)` is `Measurable`. -/
theorem measurable_sInf_sparseReLUParams {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (loss : Ω → ReLUNetworkParams L p → ℝ)
    (hmeas : ∀ θ ∈ sparseReLUParams L p s F, Measurable fun ω ↦ loss ω θ)
    (hcont : ∀ ω, ContinuousOn (loss ω) (sparseReLUParams L p s F)) :
    Measurable fun ω ↦ sInf ((loss ω) '' sparseReLUParams L p s F) := by
  obtain ⟨D, hDS, hDc, _, hEq⟩ := exists_countable_dense_iInf_sparseReLUParams L p s F
  have hfun : (fun ω ↦ sInf ((loss ω) '' sparseReLUParams L p s F)) =
      (fun ω ↦ sInf ((loss ω) '' D)) :=
    funext fun ω ↦ (hEq (loss ω) (hcont ω)).1
  rw [hfun]
  exact Measurable.sInf hDc fun θ hθ ↦ hmeas θ (hDS hθ)

/-- Indexed infimum version of `measurable_sInf_sparseReLUParams`. -/
theorem measurable_iInf_sparseReLUParams {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ)
    (loss : Ω → ReLUNetworkParams L p → ℝ)
    (hmeas : ∀ θ ∈ sparseReLUParams L p s F, Measurable fun ω ↦ loss ω θ)
    (hcont : ∀ ω, ContinuousOn (loss ω) (sparseReLUParams L p s F)) :
    Measurable fun ω ↦ ⨅ θ : sparseReLUParams L p s F, loss ω θ := by
  have hfun : (fun ω ↦ ⨅ θ : sparseReLUParams L p s F, loss ω θ) =
      (fun ω ↦ sInf ((loss ω) '' sparseReLUParams L p s F)) := by
    funext ω
    rw [iInf, ← Set.image_eq_range]
  rw [hfun]
  exact measurable_sInf_sparseReLUParams L p s F loss hmeas hcont

end SparseClasses

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def witnessNet : ReLUNetworkParams 1 ![2, 2, 1] where
  weightMat :=
    Fin.cases (motive := fun j : Fin 2 ↦
        Matrix (Fin (![2, 2, 1] j.succ)) (Fin (![2, 2, 1] j.castSucc)) ℝ)
      (Matrix.of ![![1, 0], ![0, 0]])
      (Fin.cases (motive := fun j : Fin 1 ↦
          Matrix (Fin (![2, 2, 1] j.succ.succ)) (Fin (![2, 2, 1] j.succ.castSucc)) ℝ)
        (Matrix.of ![![0, 1]])
        (fun j0 ↦ j0.elim0))
  shiftVec :=
    Fin.cases (motive := fun j : Fin 1 ↦ Fin (![2, 2, 1] j.succ.castSucc) → ℝ)
      (![-1, -1] : Fin 2 → ℝ)
      (fun j0 ↦ j0.elim0)

private lemma witnessNet_weightMat_zero :
    (witnessNet.weightMat 0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 0]] := rfl

private lemma witnessNet_weightMat_one :
    (witnessNet.weightMat 1 : Matrix (Fin 1) (Fin 2) ℝ) = Matrix.of ![![0, 1]] := rfl

private lemma witnessNet_shiftVec_zero :
    (witnessNet.shiftVec 0 : Fin 2 → ℝ) = ![-1, -1] := rfl

private def evalNet121 (W0 : Matrix (Fin 2) (Fin 2) ℝ) (v0 : Fin 2 → ℝ)
    (W1 : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  W1.mulVec (shiftedReluVec v0 (W0.mulVec x))

private lemma witnessNet_evalNet_eq (x : Fin (![2, 2, 1] 0) → ℝ) :
    witnessNet.evalNet x =
      evalNet121 (Matrix.of ![![1, 0], ![0, 0]]) ![-1, -1] (Matrix.of ![![0, 1]])
        (x : Fin 2 → ℝ) := rfl

private lemma witnessNet_evalNet (x : Fin (![2, 2, 1] 0) → ℝ) :
    witnessNet.evalNet x = fun _ : Fin (![2, 2, 1] (Fin.last 2)) ↦ 1 := by
  rw [witnessNet_evalNet_eq x]
  ext i
  fin_cases i
  simp [evalNet121, Matrix.mulVec, dotProduct, shiftedReluVec_apply, Real.relu_def]

private lemma witnessNet_maxEntryNorm : witnessNet.maxEntryNorm ≤ 1 := by
  rw [ReLUNetworkParams.maxEntryNorm_le_iff _ zero_le_one]
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [witnessNet_weightMat_zero]
      intro r c
      fin_cases r <;> fin_cases c <;> simp
    · rw [witnessNet_weightMat_one]
      intro r c
      fin_cases r; fin_cases c <;> simp
  · rw [Fin.forall_fin_one, witnessNet_shiftVec_zero]
    intro r
    fin_cases r <;> simp

private lemma witnessNet_sparsity : witnessNet.sparsity ≤ 4 := by
  classical
  rw [ReLUNetworkParams.sparsity_def, Fin.sum_univ_two, Fin.sum_univ_one]
  have h0 : (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessNet.weightMat 0 rc.1 rc.2 ≠ 0)) ⊆ {(0, 0)} := by
    rw [witnessNet_weightMat_zero]
    intro rc hrc
    rw [Finset.mem_filter] at hrc
    rcases rc with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp_all
  have h1 : (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
      witnessNet.weightMat 1 rc.1 rc.2 ≠ 0)) ⊆ {(0, 1)} := by
    rw [witnessNet_weightMat_one]
    intro rc hrc
    rw [Finset.mem_filter] at hrc
    rcases rc with ⟨r, c⟩
    fin_cases r; fin_cases c <;> simp_all
  have h2 : (Finset.univ.filter (fun r : Fin 2 ↦ witnessNet.shiftVec 0 r ≠ 0)).card ≤ 2 :=
    (Finset.card_le_univ _).trans_eq (by simp)
  have hc0 : (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessNet.weightMat 0 rc.1 rc.2 ≠ 0)).card ≤ 1 :=
    (Finset.card_le_card h0).trans_eq (by simp)
  have hc1 : (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
      witnessNet.weightMat 1 rc.1 rc.2 ≠ 0)).card ≤ 1 :=
    (Finset.card_le_card h1).trans_eq (by simp)
  change (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessNet.weightMat 0 rc.1 rc.2 ≠ 0)).card +
    (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
      witnessNet.weightMat 1 rc.1 rc.2 ≠ 0)).card +
    (Finset.univ.filter (fun r : Fin 2 ↦ witnessNet.shiftVec 0 r ≠ 0)).card ≤ 4
  omega

/-- **Concrete non-vacuity witness** (`L = 1`, `p = ![2, 2, 1]`, `s = 4`, `F = 2`): exhibits a
nonzero network parameter tuple `θ ∈ sparseReLUParams 1 ![2, 2, 1] 4 2` realizing a nonzero
network function `θ.evalNet ≠ 0` on `ℝ²`. -/
theorem witness_nonvacuity_sparseReLUParams :
    ∃ θ ∈ sparseReLUParams 1 ![2, 2, 1] 4 2, θ ≠ 0 ∧ θ.evalNet ≠ 0 := by
  refine ⟨witnessNet, ⟨witnessNet_maxEntryNorm, witnessNet_sparsity, fun x ↦ ?_⟩, ?_, ?_⟩
  · rw [witnessNet_evalNet x, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp
  · intro h0
    have hval := congrFun (congrFun (congrArg ReLUNetworkParams.weightMat h0) 0) (0 : Fin 2)
    have h00 := congrFun hval (0 : Fin 2)
    rw [witnessNet_weightMat_zero] at h00
    change (1 : ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h00
    simp at h00
  · intro h0
    have hval := congrFun (congrFun h0 0) (0 : Fin 1)
    rw [witnessNet_evalNet 0] at hval
    change (1 : ℝ) = (0 : Fin 1 → ℝ) 0 at hval
    simp at hval

private def witnessRampNet : ReLUNetworkParams 1 ![2, 2, 1] where
  weightMat :=
    Fin.cases (motive := fun j : Fin 2 ↦
        Matrix (Fin (![2, 2, 1] j.succ)) (Fin (![2, 2, 1] j.castSucc)) ℝ)
      (Matrix.of ![![1, 0], ![1, 0]])
      (Fin.cases (motive := fun j : Fin 1 ↦
          Matrix (Fin (![2, 2, 1] j.succ.succ)) (Fin (![2, 2, 1] j.succ.castSucc)) ℝ)
        (Matrix.of ![![1, -1]])
        (fun j0 ↦ j0.elim0))
  shiftVec :=
    Fin.cases (motive := fun j : Fin 1 ↦ Fin (![2, 2, 1] j.succ.castSucc) → ℝ)
      (![0, 1] : Fin 2 → ℝ)
      (fun j0 ↦ j0.elim0)

private lemma witnessRampNet_weightMat_zero :
    (witnessRampNet.weightMat 0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![1, 0]] := rfl

private lemma witnessRampNet_weightMat_one :
    (witnessRampNet.weightMat 1 : Matrix (Fin 1) (Fin 2) ℝ) = Matrix.of ![![1, -1]] := rfl

private lemma witnessRampNet_shiftVec_zero :
    (witnessRampNet.shiftVec 0 : Fin 2 → ℝ) = ![0, 1] := rfl

private lemma witnessRampNet_evalNet_eq (x : Fin (![2, 2, 1] 0) → ℝ) :
    witnessRampNet.evalNet x =
      evalNet121 (Matrix.of ![![1, 0], ![1, 0]]) ![0, 1] (Matrix.of ![![1, -1]])
        (x : Fin 2 → ℝ) := rfl

private lemma witnessRampNet_evalNet (x : Fin (![2, 2, 1] 0) → ℝ) :
    witnessRampNet.evalNet x =
      fun _ : Fin (![2, 2, 1] (Fin.last 2)) ↦
        Real.relu (x (0 : Fin 2)) - Real.relu (x (0 : Fin 2) - 1) := by
  rw [witnessRampNet_evalNet_eq x]
  ext i
  fin_cases i
  simp [evalNet121, Matrix.mulVec, dotProduct, shiftedReluVec_apply, sub_eq_add_neg]

private lemma witnessRampNet_maxEntryNorm : witnessRampNet.maxEntryNorm ≤ 1 := by
  rw [ReLUNetworkParams.maxEntryNorm_le_iff _ zero_le_one]
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [witnessRampNet_weightMat_zero]
      intro r c
      fin_cases r <;> fin_cases c <;> simp
    · rw [witnessRampNet_weightMat_one]
      intro r c
      fin_cases r; fin_cases c <;> simp
  · rw [Fin.forall_fin_one, witnessRampNet_shiftVec_zero]
    intro r
    fin_cases r <;> simp

private lemma witnessRampNet_sparsity : witnessRampNet.sparsity ≤ 5 := by
  classical
  rw [ReLUNetworkParams.sparsity_def, Fin.sum_univ_two, Fin.sum_univ_one]
  have h1 : (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
      witnessRampNet.weightMat 1 rc.1 rc.2 ≠ 0)).card ≤ 2 :=
    (Finset.card_le_univ _).trans_eq (by simp)
  have h2 : (Finset.univ.filter (fun r : Fin 2 ↦
      witnessRampNet.shiftVec 0 r ≠ 0)) ⊆ {1} := by
    rw [witnessRampNet_shiftVec_zero]
    intro r hr
    rw [Finset.mem_filter] at hr
    fin_cases r <;> simp_all
  have hc2 : (Finset.univ.filter (fun r : Fin 2 ↦
      witnessRampNet.shiftVec 0 r ≠ 0)).card ≤ 1 :=
    (Finset.card_le_card h2).trans_eq (by simp)
  have h0_tight : (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessRampNet.weightMat 0 rc.1 rc.2 ≠ 0)) ⊆ {(0, 0), (1, 0)} := by
    rw [witnessRampNet_weightMat_zero]
    intro rc hrc
    rw [Finset.mem_filter] at hrc
    rcases rc with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp_all
  have hc0 : (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessRampNet.weightMat 0 rc.1 rc.2 ≠ 0)).card ≤ 2 :=
    (Finset.card_le_card h0_tight).trans (le_trans (Finset.card_insert_le _ _) (by simp))
  change (Finset.univ.filter (fun rc : Fin 2 × Fin 2 ↦
      witnessRampNet.weightMat 0 rc.1 rc.2 ≠ 0)).card +
    (Finset.univ.filter (fun rc : Fin 1 × Fin 2 ↦
      witnessRampNet.weightMat 1 rc.1 rc.2 ≠ 0)).card +
    (Finset.univ.filter (fun r : Fin 2 ↦ witnessRampNet.shiftVec 0 r ≠ 0)).card ≤ 5
  omega

/-- **Non-constant piecewise-linear ramp witness** (`L = 1`, `p = ![2, 2, 1]`, `s = 5`, `F = 1`):
exhibits `θ ∈ sparseReLUParams 1 ![2, 2, 1] 5 1` realizing the globally bounded non-constant ramp
`x ↦ Real.relu (x 0) - Real.relu (x 0 - 1)`. -/
theorem witness_nonconstant_sparseReLUParams :
    ∃ θ ∈ sparseReLUParams 1 ![2, 2, 1] 5 1,
      θ.evalNet ![0, 0] ≠ θ.evalNet ![1, 0] := by
  refine ⟨witnessRampNet, ⟨witnessRampNet_maxEntryNorm, witnessRampNet_sparsity, fun x ↦ ?_⟩, ?_⟩
  · rw [witnessRampNet_evalNet x, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have h1 : 0 ≤ Real.relu (x (0 : Fin 2)) := Real.relu_nonneg (x (0 : Fin 2))
    have h2 : 0 ≤ Real.relu (x (0 : Fin 2) - 1) := Real.relu_nonneg (x (0 : Fin 2) - 1)
    have h3 : Real.relu (x (0 : Fin 2)) - Real.relu (x (0 : Fin 2) - 1) ≤ 1 := by
      rcases le_total (x (0 : Fin 2)) 0 with hx0 | hx0
      · rw [Real.relu_of_nonpos hx0, Real.relu_of_nonpos (by linarith)]
        norm_num
      · rcases le_total (x (0 : Fin 2)) 1 with hx1 | hx1
        · rw [Real.relu_of_nonneg hx0, Real.relu_of_nonpos (by linarith)]
          linarith
        · rw [Real.relu_of_nonneg hx0, Real.relu_of_nonneg (by linarith)]
          norm_num
    have h4 : -1 ≤ Real.relu (x (0 : Fin 2)) - Real.relu (x (0 : Fin 2) - 1) := by
      have hmono : Real.relu (x (0 : Fin 2) - 1) ≤ Real.relu (x (0 : Fin 2)) :=
        Real.relu_mono (by linarith)
      linarith
    exact ⟨h4, h3⟩
  · intro heq
    have hval := congrFun heq (0 : Fin 1)
    rw [witnessRampNet_evalNet ![0, 0], witnessRampNet_evalNet ![1, 0]] at hval
    simp [Real.relu_def] at hval

end Witnesses

end SparseReLUNetwork
