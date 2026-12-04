/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.PrimalDual.LinearizedADMM.GlobalConvergence

/-!
# Matrix Proximal Splitting, Column $\ell_{2,1}$ Shrinkage, and Skinny-SVD Low-Rank Representation

This module specializes Hilbert-space linearized ADMM to Frobenius matrix spaces for low-rank
representation (`min_{Z, E} ‖Z‖_* + μ ‖E‖_{2,1}` subject to `X * Z + E = X`):

- the column-wise Frobenius Hilbert isomorphism `PaperLib.Optimization.matrixColEquiv` between
  `Matrix d n ℝ` and `PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ d)`, column $\ell_{2,1}$ norm
  (`PaperLib.Optimization.colL21Norm`), column $\ell_{2,1}$ shrinkage
  (`PaperLib.Optimization.colL21Shrinkage`), and exact `TauCeti.proximalMap` identifications for
  `μ * colL21Norm` and `Matrix.nuclearNorm`;
- the Frobenius left-multiplication operator (`PaperLib.Optimization.leftMulColCLM`), its Hilbert
  adjoint `Xᵀ * ·`, and exact equality between its Frobenius operator norm and the spectral
  operator norm `‖X.toEuclideanLin.toContinuousLinearMap‖`;
- compact SVD associative matrix-product identities, positive-threshold skinny SVD truncation
  (`PaperLib.Optimization.compactSVDThresholdTruncate`) of exact inner dimension equal to the
  thresholded rank, explicit `Matrix`-valued low-rank representation iterations
  (`PaperLib.Optimization.lrrStep`, `PaperLib.Optimization.lrrTrajectory`), and unconditional
  global KKT and primal-optimality convergence (`PaperLib.Optimization.lrr_ladmap_tendsto_kkt`).

## Main definitions

- `PaperLib.Optimization.MatrixColHilbert`, `PaperLib.Optimization.matrixColEquiv`,
  `PaperLib.Optimization.frobeniusNorm`: column-wise Frobenius Hilbert model and norm.
- `PaperLib.Optimization.colL21Norm`, `PaperLib.Optimization.colL21Shrinkage`: column-wise
  $\ell_{2,1}$ norm and radial column shrinkage operator.
- `PaperLib.Optimization.leftMulColCLM`: Frobenius left-multiplication continuous linear map.
- `PaperLib.Optimization.compactSVDThresholdTruncate`: positive-threshold skinny SVD truncation.
- `PaperLib.Optimization.lrrStep`, `PaperLib.Optimization.lrrTrajectory`: explicit `Matrix`-level
  low-rank representation Gauss-Seidel linearized ADMM step and trajectory.

## Main results

- `PaperLib.Optimization.frobeniusNorm_le_colL21Norm`,
  `PaperLib.Optimization.convexOn_mul_colL21Norm`,
  `PaperLib.Optimization.continuous_mul_colL21Norm`,
  `PaperLib.Optimization.isMinOn_colL21Shrinkage_iff`,
  `PaperLib.Optimization.proximalMap_mul_colL21Norm`: column-wise $\ell_{2,1}$ norm bounds,
  shrinkage optimality, and proximal operator identification.
- `PaperLib.Optimization.proximalMap_nuclearNorm`: `TauCeti.proximalMap` identification for
  `Matrix.nuclearNorm` via `Matrix.singularValueThreshold`.
- `PaperLib.Optimization.leftMulColCLM_adjoint`, `PaperLib.Optimization.norm_leftMulColCLM_le`,
  `PaperLib.Optimization.norm_leftMulColCLM_eq`: Frobenius left-multiplication adjoint and spectral
  operator norm equality.
- `PaperLib.Optimization.compactSVD_leftMul_eval`,
  `PaperLib.Optimization.isCompactSVD_compactSVDThresholdTruncate`: associative low-rank
  multiplication and exactness of positive-threshold skinny SVD truncation.
- `PaperLib.Optimization.lrrTrajectory_eq_ladmapTrajectory`,
  `PaperLib.Optimization.lrr_ladmap_tendsto_kkt`: exact Hilbert-space intertwining and
  unconditional global KKT convergence for low-rank representation.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, doi:10.1007/978-3-319-48311-5.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013,
  doi:10.1007/978-0-8176-4948-7.
- G. Liu, Z. Lin, S. Yan, J. Sun, Y. Yu, and Y. Ma, *Robust recovery of subspace structures by
  low-rank representation*, IEEE Trans. Pattern Anal. Mach. Intell. **35** (2013), 171–184,
  doi:10.1109/TPAMI.2012.88.
-/

public section

noncomputable section

open Filter Set Topology Optimization
open scoped NNReal InnerProductSpace InnerProduct Matrix

namespace PaperLib.Optimization

/-! ### 1. Column-wise Frobenius Hilbert model, $\ell_{2,1}$ shrinkage, and proximal maps -/

section ColL21AndNuclearProx

/-- Hilbert direct sum of Euclidean column spaces `PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ d)`
modeling `d × n` real matrices with the Frobenius inner product and norm. -/
abbrev MatrixColHilbert (d n : Type*) :=
  PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ d)

/-- Definitional expansion of `PaperLib.Optimization.MatrixColHilbert`. -/
theorem matrixColHilbert_def (d n : Type*) :
    MatrixColHilbert d n = PiLp 2 (fun _ : n ↦ EuclideanSpace ℝ d) := by
  rfl

/-- Continuous linear equivalence between `Matrix d n ℝ` and `MatrixColHilbert d n` (equipped with
the Frobenius Hilbert norm and product topology). -/
def matrixColEquiv (d n : Type*) [Fintype d] [Fintype n] :
    Matrix d n ℝ ≃L[ℝ] MatrixColHilbert d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M ↦ WithLp.toLp 2 (fun j : n ↦ WithLp.toLp 2 (fun i : d ↦ M i j))
      invFun := fun x ↦ Matrix.of (fun i j ↦ (x j).ofLp i)
      left_inv := fun M ↦ by ext i j; rfl
      right_inv := fun x ↦ by ext j i; rfl
      map_add' := fun M₁ M₂ ↦ by ext j i; rfl
      map_smul' := fun r M ↦ by ext j i; rfl }

/-- Definitional expansion of `PaperLib.Optimization.matrixColEquiv` on matrices. -/
theorem matrixColEquiv_def (d n : Type*) [Fintype d] [Fintype n] (M : Matrix d n ℝ) :
    matrixColEquiv d n M = WithLp.toLp 2 (fun j : n ↦ WithLp.toLp 2 (fun i : d ↦ M i j)) := by
  rfl

/-- Inverse evaluation of `PaperLib.Optimization.matrixColEquiv`. -/
@[simp]
theorem matrixColEquiv_symm_apply {d n : Type*} [Fintype d] [Fintype n]
    (x : MatrixColHilbert d n) (i : d) (j : n) :
    (matrixColEquiv d n).symm x i j = (x j).ofLp i := by
  rfl

/-- Column norm of `matrixColEquiv d n M` at column `j`. -/
theorem norm_matrixColEquiv_col {d n : Type*} [Fintype d] [Fintype n]
    (M : Matrix d n ℝ) (j : n) :
    ‖(matrixColEquiv d n M) j‖ = Real.sqrt (∑ i : d, M i j ^ 2) := by
  rw [matrixColEquiv_def]
  change ‖WithLp.toLp 2 (fun i : d ↦ M i j)‖ = _
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sq_abs (M i j)

/-- Squared norm of `matrixColEquiv d n M` equals the sum of squared entries. -/
theorem norm_sq_matrixColEquiv {d n : Type*} [Fintype d] [Fintype n] (M : Matrix d n ℝ) :
    ‖matrixColEquiv d n M‖ ^ 2 = ∑ i : d, ∑ j : n, M i j ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ j : n, ‖(matrixColEquiv d n M) j‖ ^ 2
      = ∑ j : n, ∑ i : d, M i j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ EuclideanSpace.real_norm_sq_eq _
    _ = ∑ i : d, ∑ j : n, M i j ^ 2 := Finset.sum_comm

/-- Inner product on `MatrixColHilbert d n` equals `Matrix.frobeniusBilin d n` (`(Aᵀ * B).trace`).
-/
theorem inner_matrixColEquiv {d n : Type*} [Fintype d] [Fintype n] (A B : Matrix d n ℝ) :
    ⟪matrixColEquiv d n A, matrixColEquiv d n B⟫_ℝ = Matrix.frobeniusBilin d n A B := by
  rw [PiLp.inner_apply, Matrix.frobeniusBilin_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, matrixColEquiv_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Explicit Frobenius norm `√(∑ i, ∑ j, M i j ^ 2)` on `Matrix d n ℝ`. -/
def frobeniusNorm {d n : Type*} [Fintype d] [Fintype n] (M : Matrix d n ℝ) : ℝ :=
  ‖matrixColEquiv d n M‖

/-- Definitional expansion of `PaperLib.Optimization.frobeniusNorm`. -/
theorem frobeniusNorm_def {d n : Type*} [Fintype d] [Fintype n] (M : Matrix d n ℝ) :
    frobeniusNorm M = ‖matrixColEquiv d n M‖ := by
  rfl

/-- Squared Frobenius norm formula `frobeniusNorm M ^ 2 = ∑ i, ∑ j, M i j ^ 2`. -/
theorem frobeniusNorm_sq {d n : Type*} [Fintype d] [Fintype n] (M : Matrix d n ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : d, ∑ j : n, M i j ^ 2 := by
  rw [frobeniusNorm_def, norm_sq_matrixColEquiv]

/-- Bound `frobeniusNorm Z ≤ Matrix.nuclearNorm Z`. -/
theorem frobeniusNorm_le_nuclearNorm {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (Z : Matrix d n ℝ) :
    frobeniusNorm Z ≤ Matrix.nuclearNorm Z := by
  open scoped Matrix.Norms.Frobenius in
  have hle := Matrix.frobenius_norm_le_nuclearNorm Z
  open scoped Matrix.Norms.Frobenius in
  have heq : frobeniusNorm Z = ‖Z‖ := by
    refine (sq_eq_sq₀ (by rw [frobeniusNorm_def]; exact norm_nonneg _) (norm_nonneg Z)).mp ?_
    rw [frobeniusNorm_sq, ← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  rwa [heq]

/-- Column-wise $\ell_{2,1}$ norm `∑ j, √(∑ i, E i j ^ 2)` of a matrix `E : Matrix d n ℝ`. -/
def colL21Norm {d n : Type*} [Fintype d] [Fintype n] (E : Matrix d n ℝ) : ℝ :=
  ∑ j : n, Real.sqrt (∑ i : d, E i j ^ 2)

/-- Definitional expansion of `PaperLib.Optimization.colL21Norm`. -/
theorem colL21Norm_def {d n : Type*} [Fintype d] [Fintype n] (E : Matrix d n ℝ) :
    colL21Norm E = ∑ j : n, Real.sqrt (∑ i : d, E i j ^ 2) := by
  rfl

/-- Evaluating `colL21Norm` at `0` gives `0`. -/
@[simp]
theorem colL21Norm_zero (d n : Type*) [Fintype d] [Fintype n] :
    colL21Norm (0 : Matrix d n ℝ) = 0 := by
  simp [colL21Norm_def]

/-- Nonnegativity of `PaperLib.Optimization.colL21Norm`. -/
theorem colL21Norm_nonneg {d n : Type*} [Fintype d] [Fintype n] (E : Matrix d n ℝ) :
    0 ≤ colL21Norm E :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Exact identification of `μ * colL21Norm E` with `weightedGroupL21 μ (matrixColEquiv d n E)`. -/
theorem mul_colL21Norm_eq_weightedGroupL21 {d n : Type*} [Fintype d] [Fintype n]
    (μ : ℝ) (E : Matrix d n ℝ) :
    μ * colL21Norm E = weightedGroupL21 μ (matrixColEquiv d n E) := by
  rw [colL21Norm_def, weightedGroupL21_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (norm_matrixColEquiv_col E j).symm

/-- Column-wise $\ell_{2,1}$ shrinkage operator shrinking each column `j` radially by
`max (1 - θ / √(∑ i, M i j ^ 2)) 0`. -/
def colL21Shrinkage {d n : Type*} [Fintype d] (θ : ℝ) (M : Matrix d n ℝ) : Matrix d n ℝ :=
  Matrix.of fun i j ↦ max (1 - θ / Real.sqrt (∑ r : d, M r j ^ 2)) 0 * M i j

/-- Definitional expansion of `PaperLib.Optimization.colL21Shrinkage`. -/
theorem colL21Shrinkage_def {d n : Type*} [Fintype d] (θ : ℝ) (M : Matrix d n ℝ) :
    colL21Shrinkage θ M =
      Matrix.of fun i j ↦ max (1 - θ / Real.sqrt (∑ r : d, M r j ^ 2)) 0 * M i j := by
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.colL21Shrinkage`. -/
@[simp]
theorem colL21Shrinkage_apply {d n : Type*} [Fintype d]
    (θ : ℝ) (M : Matrix d n ℝ) (i : d) (j : n) :
    colL21Shrinkage θ M i j = max (1 - θ / Real.sqrt (∑ r : d, M r j ^ 2)) 0 * M i j := by
  rfl

/-- Intertwining identity
`matrixColEquiv (colL21Shrinkage θ M) = blockSoftThreshold θ (matrixColEquiv M)`. -/
theorem matrixColEquiv_colL21Shrinkage {d n : Type*} [Fintype d] [Fintype n]
    (θ : ℝ) (M : Matrix d n ℝ) :
    matrixColEquiv d n (colL21Shrinkage θ M) = blockSoftThreshold θ (matrixColEquiv d n M) := by
  ext j i
  have hcol := norm_matrixColEquiv_col M j
  rw [blockSoftThreshold_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcol]
  rw [matrixColEquiv_def, matrixColEquiv_def]
  simp [colL21Shrinkage_apply]

/-- **Frobenius norm bound `frobeniusNorm E ≤ colL21Norm E`**. -/
theorem frobeniusNorm_le_colL21Norm {d n : Type*} [Fintype d] [Fintype n] (E : Matrix d n ℝ) :
    frobeniusNorm E ≤ colL21Norm E := by
  refine le_of_sq_le_sq ?_ (colL21Norm_nonneg E)
  rw [frobeniusNorm_def, PiLp.norm_sq_eq_of_L2, colL21Norm_def]
  have hcols : ∑ j : n, ‖(matrixColEquiv d n E) j‖ ^ 2 =
      ∑ j : n, (Real.sqrt (∑ i : d, E i j ^ 2)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_matrixColEquiv_col]
  rw [hcols]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ Real.sqrt_nonneg _

/-- Convexity of `E ↦ μ * colL21Norm E` for `0 ≤ μ`. -/
theorem convexOn_mul_colL21Norm {d n : Type*} [Fintype d] [Fintype n] {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ (Set.univ : Set (Matrix d n ℝ)) (fun E ↦ μ * colL21Norm E) := by
  refine ⟨convex_univ, fun E₁ _ E₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, mul_colL21Norm_eq_weightedGroupL21, map_add, map_smul]
  exact (convexOn_weightedGroupL21 hμ).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Continuity of `E ↦ μ * colL21Norm E` on `Matrix d n ℝ`. -/
theorem continuous_mul_colL21Norm {d n : Type*} [Fintype d] [Fintype n] (μ : ℝ) :
    Continuous (fun E : Matrix d n ℝ ↦ μ * colL21Norm E) := by
  have heq : (fun E : Matrix d n ℝ ↦ μ * colL21Norm E) =
      (weightedGroupL21 μ) ∘ (matrixColEquiv d n) :=
    funext (mul_colL21Norm_eq_weightedGroupL21 μ)
  rw [heq]
  exact (continuous_weightedGroupL21 μ).comp (matrixColEquiv d n).continuous

/-- **Unique global proximal optimality of `colL21Shrinkage (μ / β)`**: for `0 ≤ μ`, `0 < β`, and
`M E₀ : Matrix d n ℝ`, `E₀` globally minimizes
`E ↦ μ * colL21Norm E + (β / 2) * frobeniusNorm (E - M) ^ 2` iff `E₀ = colL21Shrinkage (μ / β) M`.
-/
theorem isMinOn_colL21Shrinkage_iff {d n : Type*} [Fintype d] [Fintype n]
    {μ β : ℝ} (hμ : 0 ≤ μ) (hβ : 0 < β) (M E₀ : Matrix d n ℝ) :
    IsMinOn (fun E : Matrix d n ℝ ↦ μ * colL21Norm E + (β / 2) * frobeniusNorm (E - M) ^ 2)
        Set.univ E₀ ↔
      E₀ = colL21Shrinkage (μ / β) M := by
  have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hiff := isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold hβ_inv hμ
    (matrixColEquiv d n M) (matrixColEquiv d n E₀)
  rw [show β⁻¹ * μ = μ / β by ring, ← matrixColEquiv_colL21Shrinkage,
    (matrixColEquiv d n).injective.eq_iff] at hiff
  rw [← hiff, isMinOn_univ_iff, isMinOn_univ_iff]
  have hterm (E : Matrix d n ℝ) :
      μ * colL21Norm E + (β / 2) * frobeniusNorm (E - M) ^ 2 =
        (1 / (2 * β⁻¹)) * ‖matrixColEquiv d n E - matrixColEquiv d n M‖ ^ 2 +
          weightedGroupL21 μ (matrixColEquiv d n E) := by
    rw [frobeniusNorm_def, map_sub, ← mul_colL21Norm_eq_weightedGroupL21]
    have hne : β ≠ 0 := hβ.ne'
    field_simp [hne]
    ring
  refine ⟨fun h y ↦ ?_, fun h E ↦ ?_⟩
  · have hE := h ((matrixColEquiv d n).symm y)
    rwa [hterm E₀, hterm ((matrixColEquiv d n).symm y),
      ContinuousLinearEquiv.apply_symm_apply] at hE
  · rw [hterm E₀, hterm E]
    exact h (matrixColEquiv d n E)

/-- **Exact `TauCeti.proximalMap` formula on `MatrixColHilbert d n` for `μ * colL21Norm`**: for
`0 ≤ μ` and `0 < τ`, the Hilbert proximal operator evaluates `colL21Shrinkage ((τ : ℝ) * μ)`. -/
theorem proximalMap_mul_colL21Norm {d n : Type*} [Fintype d] [Fintype n]
    {μ : ℝ} (hμ : 0 ≤ μ) {τ : ℝ≥0} (hτ : 0 < τ) (M : Matrix d n ℝ) :
    TauCeti.proximalMap
        (fun x : MatrixColHilbert d n ↦
          ((μ * colL21Norm ((matrixColEquiv d n).symm x) : ℝ) : EReal))
        τ (matrixColEquiv d n M) =
      matrixColEquiv d n (colL21Shrinkage ((τ : ℝ) * μ) M) := by
  have hfunc : (fun x : MatrixColHilbert d n ↦
      ((μ * colL21Norm ((matrixColEquiv d n).symm x) : ℝ) : EReal)) =
      fun x ↦ (weightedGroupL21 μ x : EReal) := by
    funext x
    rw [mul_colL21Norm_eq_weightedGroupL21, ContinuousLinearEquiv.apply_symm_apply]
  rw [hfunc, proximalMap_weightedGroupL21 hμ hτ, matrixColEquiv_colL21Shrinkage]

/-- **Exact `TauCeti.proximalMap` formula on `MatrixColHilbert n q` for `Matrix.nuclearNorm`**:
for `0 < τ`, the Hilbert proximal operator evaluates `Matrix.singularValueThreshold (τ : ℝ)`. -/
theorem proximalMap_nuclearNorm {n q : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    {τ : ℝ≥0} (hτ : 0 < τ) (N : Matrix n q ℝ) :
    TauCeti.proximalMap
        (fun z : MatrixColHilbert n q ↦
          (Matrix.nuclearNorm ((matrixColEquiv n q).symm z) : EReal))
        τ (matrixColEquiv n q N) =
      matrixColEquiv n q (Matrix.singularValueThreshold (τ : ℝ) N) := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  let ψ : MatrixColHilbert n q → EReal :=
    fun z ↦ (Matrix.nuclearNorm ((matrixColEquiv n q).symm z) : EReal)
  have hcvx_real : ConvexOn ℝ Set.univ
      (fun z : MatrixColHilbert n q ↦ Matrix.nuclearNorm ((matrixColEquiv n q).symm z)) :=
    ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, map_add, map_smul]
      exact Matrix.convexOn_nuclearNorm.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hproper : TauCeti.IsProper ψ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : MatrixColHilbert n q × ℝ | ψ p.1 ≤ p.2} := by
    convert hcvx_real.convex_epigraph using 1
    ext ⟨x, r⟩
    simp [ψ, EReal.coe_le_coe_iff]
  have hlsc : LowerSemicontinuous ψ :=
    lowerSemicontinuous_coe_of_convexOn_univ hcvx_real
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hproper hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
  dsimp only [ψ]
  rw [ContinuousLinearEquiv.symm_apply_apply, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  set Z := (matrixColEquiv n q).symm z
  have hz_eq : z = matrixColEquiv n q Z := by simp [Z]
  have hmin := Matrix.isMin_nuclearProxObj_singularValueThreshold hτ_pos.le N Z
  rw [Matrix.nuclearProxObj_def, Matrix.nuclearProxObj_def] at hmin
  have hnorm_S :
      ‖matrixColEquiv n q N - matrixColEquiv n q (Matrix.singularValueThreshold (τ : ℝ) N)‖ ^ 2 =
      open scoped Matrix.Norms.Frobenius in ‖Matrix.singularValueThreshold (τ : ℝ) N - N‖ ^ 2 := by
    rw [norm_sub_rev, ← map_sub, norm_sq_matrixColEquiv]
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  have hnorm_Z : ‖matrixColEquiv n q N - z‖ ^ 2 =
      open scoped Matrix.Norms.Frobenius in ‖Z - N‖ ^ 2 := by
    rw [hz_eq, norm_sub_rev, ← map_sub, norm_sq_matrixColEquiv]
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sq _
  rw [hnorm_S, hnorm_Z]
  have hdiv := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hτ_pos.le)
  have hne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
  open scoped Matrix.Norms.Frobenius in
  have hlhs : (τ : ℝ)⁻¹ * ((τ : ℝ) * Matrix.nuclearNorm (Matrix.singularValueThreshold (τ : ℝ) N) +
      (1 / 2) * ‖Matrix.singularValueThreshold (τ : ℝ) N - N‖ ^ 2) =
      Matrix.nuclearNorm (Matrix.singularValueThreshold (τ : ℝ) N) +
        ‖Matrix.singularValueThreshold (τ : ℝ) N - N‖ ^ 2 / (2 * (τ : ℝ)) := by
    field_simp [hne]
  open scoped Matrix.Norms.Frobenius in
  have hrhs : (τ : ℝ)⁻¹ * ((τ : ℝ) * Matrix.nuclearNorm Z + (1 / 2) * ‖Z - N‖ ^ 2) =
      Matrix.nuclearNorm Z + ‖Z - N‖ ^ 2 / (2 * (τ : ℝ)) := by
    field_simp [hne]
  linarith

end ColL21AndNuclearProx

/-! ### 2. Frobenius left-multiplication operator, adjoint, and spectral norm equality -/

section LeftMulOperator

/-- Continuous linear left-multiplication operator `z ↦ X * z` on Frobenius column Hilbert spaces.
-/
def leftMulColCLM {d n : Type*} [Fintype d] [Fintype n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] :
    MatrixColHilbert n q →L[ℝ] MatrixColHilbert d q :=
  (matrixColEquiv d q).toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap
      { toFun := fun Z : Matrix n q ℝ ↦ X * Z
        map_add' := Matrix.mul_add X
        map_smul' := fun r Z ↦ by simp [Matrix.mul_smul] }).comp
      (matrixColEquiv n q).symm.toContinuousLinearMap)

/-- Definitional action of `leftMulColCLM X q` on `matrixColEquiv n q Z`. -/
@[simp]
theorem leftMulColCLM_matrixColEquiv {d n : Type*} [Fintype d] [Fintype n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] (Z : Matrix n q ℝ) :
    leftMulColCLM X q (matrixColEquiv n q Z) = matrixColEquiv d q (X * Z) := by
  simp [leftMulColCLM]

/-- Definitional expansion of `PaperLib.Optimization.leftMulColCLM`. -/
theorem leftMulColCLM_def {d n : Type*} [Fintype d] [Fintype n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] (z : MatrixColHilbert n q) :
    leftMulColCLM X q z = matrixColEquiv d q (X * (matrixColEquiv n q).symm z) := by
  rfl

/-- Columnwise action `(leftMulColCLM X q z) j = X.toEuclideanLin (z j)`. -/
theorem leftMulColCLM_col {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] (z : MatrixColHilbert n q) (j : q) :
    (leftMulColCLM X q z) j = X.toEuclideanLin.toContinuousLinearMap (z j) := by
  ext i
  rw [leftMulColCLM_def, matrixColEquiv_def]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Frobenius Hilbert adjoint of `leftMulColCLM X q` is `leftMulColCLM Xᵀ q`**. -/
theorem leftMulColCLM_adjoint {d n : Type*} [Fintype d] [Fintype n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] :
    (leftMulColCLM X q).adjoint = leftMulColCLM Xᵀ q := by
  ext1 w
  refine ext_inner_left ℝ fun z ↦ ?_
  set W := (matrixColEquiv d q).symm w
  set Z := (matrixColEquiv n q).symm z
  have hw : w = matrixColEquiv d q W := by simp [W]
  have hz : z = matrixColEquiv n q Z := by simp [Z]
  rw [hw, hz, ContinuousLinearMap.adjoint_inner_right, leftMulColCLM_matrixColEquiv,
    leftMulColCLM_matrixColEquiv, inner_matrixColEquiv, inner_matrixColEquiv,
    Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Operator-norm upper bound `‖leftMulColCLM X q‖ ≤ ‖X‖_{2 → 2}`**. -/
theorem norm_leftMulColCLM_le {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] :
    ‖leftMulColCLM X q‖ ≤ ‖X.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg z))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [leftMulColCLM_col]
  have hle := X.toEuclideanLin.toContinuousLinearMap.le_opNorm (z j)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rwa [mul_pow] at hsq

/-- **Exact operator-norm equality `‖leftMulColCLM X q‖ = ‖X‖_{2 → 2}`** whenever `q` is nonempty.
-/
theorem norm_leftMulColCLM_eq {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (q : Type*) [Fintype q] [Nonempty q] :
    ‖leftMulColCLM X q‖ = ‖X.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  refine le_antisymm (norm_leftMulColCLM_le X q) ?_
  obtain ⟨j₀⟩ := ‹Nonempty q›
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let z : MatrixColHilbert n q := WithLp.toLp 2 fun j ↦ if j = j₀ then v else 0
  have hz_norm : ‖z‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [z, hj])]
    simp [z]
  have hXz_norm : ‖leftMulColCLM X q z‖ = ‖X.toEuclideanLin.toContinuousLinearMap v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_eq_single j₀ (fun j hj ↦ ?_)]
    · rw [leftMulColCLM_col]; simp [z]
    · rw [leftMulColCLM_col]; simp [z, hj]
  calc ‖X.toEuclideanLin.toContinuousLinearMap v‖
      = ‖leftMulColCLM X q z‖ := hXz_norm.symm
    _ ≤ ‖leftMulColCLM X q‖ * ‖z‖ := (leftMulColCLM X q).le_opNorm z
    _ = ‖leftMulColCLM X q‖ * ‖v‖ := by rw [hz_norm]

end LeftMulOperator

/-! ### 3. Skinny-SVD truncation and unconditional global low-rank representation convergence -/

section SkinnySVDAndLRR

/-- Associative reduced-rank matrix product `((X * D.U) * diagonal D.s) * D.Vᵀ = X * D.eval`. -/
theorem compactSVD_leftMul_eval {d n q r : ℕ}
    (X : Matrix (Fin d) (Fin n) ℝ) (D : Matrix.CompactSVD n q r) :
    ((X * D.U) * Matrix.diagonal D.s) * D.Vᵀ = X * D.eval := by
  rw [Matrix.CompactSVD.eval_def]
  simp only [Matrix.mul_assoc]

/-- Positive-threshold skinny SVD truncation retaining only singular components with `ν < D.s i` and
shifting singular values by `-ν`. -/
def compactSVDThresholdTruncate {n q r : ℕ} (ν : ℝ) (D : Matrix.CompactSVD n q r) :
    Matrix.CompactSVD n q (Finset.univ.filter fun i : Fin r ↦ ν < D.s i).card :=
  let S := Finset.univ.filter fun i : Fin r ↦ ν < D.s i
  let emb := S.orderIsoOfFin rfl
  { U := D.U.submatrix id fun j ↦ (emb j).1
    s := fun j ↦ D.s (emb j).1 - ν
    V := D.V.submatrix id fun j ↦ (emb j).1 }

/-- Definitional expansion of `PaperLib.Optimization.compactSVDThresholdTruncate`. -/
theorem compactSVDThresholdTruncate_def {n q r : ℕ} (ν : ℝ) (D : Matrix.CompactSVD n q r) :
    compactSVDThresholdTruncate ν D =
      let S := Finset.univ.filter fun i : Fin r ↦ ν < D.s i
      let emb := S.orderIsoOfFin rfl
      { U := D.U.submatrix id fun j ↦ (emb j).1
        s := fun j ↦ D.s (emb j).1 - ν
        V := D.V.submatrix id fun j ↦ (emb j).1 } := by
  rfl

/-- **Exactness of skinny-SVD thresholding truncation**: for any compact SVD `D` of `N` and `0 ≤ ν`,
`compactSVDThresholdTruncate ν D` is a compact SVD of `Matrix.singularValueThreshold ν N` with
strictly positive singular values and inner dimension equal to
`(Matrix.singularValueThreshold ν N).rank`. -/
theorem isCompactSVD_compactSVDThresholdTruncate {n q r : ℕ}
    {D : Matrix.CompactSVD n q r} {N : Matrix (Fin n) (Fin q) ℝ}
    (hD : D.IsCompactSVD N) {ν : ℝ} (hν : 0 ≤ ν) :
    (compactSVDThresholdTruncate ν D).IsCompactSVD (Matrix.singularValueThreshold ν N) ∧
      (∀ j, 0 < (compactSVDThresholdTruncate ν D).s j) ∧
      (Finset.univ.filter fun i : Fin r ↦ ν < D.s i).card =
        (Matrix.singularValueThreshold ν N).rank := by
  obtain ⟨hU, hV, hs, hN⟩ := (Matrix.CompactSVD.isCompactSVD_iff D N).mp hD
  set S := Finset.univ.filter fun i : Fin r ↦ ν < D.s i
  set emb := S.orderIsoOfFin rfl
  have hemb_inj : Function.Injective (fun j ↦ (emb j).1) :=
    Subtype.val_injective.comp emb.injective
  have hsub_orth {p : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
      (Q.submatrix id fun j ↦ (emb j).1)ᵀ * (Q.submatrix id fun j ↦ (emb j).1) = 1 := by
    ext a b
    have hEntry := congrFun (congrFun hQ (emb a).1) (emb b).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hemb_inj.eq_iff] at hEntry ⊢
    exact hEntry
  have hs_pos : ∀ j, 0 < (compactSVDThresholdTruncate ν D).s j := fun j ↦ by
    rw [compactSVDThresholdTruncate_def]
    have hj : ν < D.s (emb j).1 := (Finset.mem_filter.mp (emb j).2).2
    exact sub_pos.mpr hj
  refine ⟨(Matrix.CompactSVD.isCompactSVD_iff _ _).mpr
    ⟨by rw [compactSVDThresholdTruncate_def]; exact hsub_orth hU,
     by rw [compactSVDThresholdTruncate_def]; exact hsub_orth hV,
     fun j ↦ (hs_pos j).le, ?_⟩,
    hs_pos, (hD.rank_singularValueThreshold_eq hν).symm⟩
  rw [Matrix.singularValueThreshold_eq_of_svd hU hV hs (hN.trans (Matrix.CompactSVD.eval_def D)) hν]
  ext a b
  rw [compactSVDThresholdTruncate_def, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
  have hsum_full :
      ∑ i : Fin r, (D.U * Matrix.diagonal (Matrix.nonnegVecShrinkage ν D.s)) a i * D.Vᵀ i b =
        ∑ i ∈ S, D.U a i * (D.s i - ν) * D.V b i := by
    have hcongr : ∑ i : Fin r,
        (D.U * Matrix.diagonal (Matrix.nonnegVecShrinkage ν D.s)) a i * D.Vᵀ i b =
        ∑ i : Fin r, D.U a i * Matrix.nonnegVecShrinkage ν D.s i * D.V b i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hcongr, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hgt : ν < D.s i := (Finset.mem_filter.mp hi).2
      rw [Matrix.nonnegVecShrinkage_of_ge hgt.le]
    · intro i _ hiS
      have hle : D.s i ≤ ν :=
        not_lt.mp fun hgt ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      rw [Matrix.nonnegVecShrinkage_of_le hle, mul_zero, zero_mul]
  rw [hsum_full, ← S.sum_coe_sort (fun i ↦ D.U a i * (D.s i - ν) * D.V b i)]
  exact (Equiv.sum_comp emb.toEquiv (fun x : S ↦ D.U a x.1 * (D.s x.1 - ν) * D.V b x.1)).symm

/-- Explicit `Matrix`-level Low-Rank Representation Gauss-Seidel linearized ADMM step
`(E, Z, Λ) ↦ (ENext, ZNext, ΛNext)` at penalty `β`. -/
def lrrStep {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (μ ηX β : ℝ)
    (w : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) :
    Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ :=
  let ENext := colL21Shrinkage (μ / β) (-X * w.2.1 + X - β⁻¹ • w.2.2)
  let ZNext := Matrix.singularValueThreshold (β * ηX)⁻¹
    (w.2.1 - ηX⁻¹ • (Xᵀ * (X * w.2.1 + ENext - X + β⁻¹ • w.2.2)))
  let ΛNext := w.2.2 + β • (ENext + X * ZNext - X)
  (ENext, ZNext, ΛNext)

/-- Definitional expansion of `PaperLib.Optimization.lrrStep`. -/
theorem lrrStep_def {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (μ ηX β : ℝ)
    (w : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) :
    lrrStep X μ ηX β w =
      let ENext := colL21Shrinkage (μ / β) (-X * w.2.1 + X - β⁻¹ • w.2.2)
      let ZNext := Matrix.singularValueThreshold (β * ηX)⁻¹
        (w.2.1 - ηX⁻¹ • (Xᵀ * (X * w.2.1 + ENext - X + β⁻¹ • w.2.2)))
      (ENext, ZNext, w.2.2 + β • (ENext + X * ZNext - X)) := by
  rfl

/-- Explicit `Matrix`-level Low-Rank Representation trajectory driven by penalty sequence `β`. -/
def lrrTrajectory {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (μ ηX : ℝ) (β : ℕ → ℝ)
    (w₀ : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) :
    ℕ → Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ
  | 0 => w₀
  | k + 1 => lrrStep X μ ηX (β k) (lrrTrajectory X μ ηX β w₀ k)

/-- Definitional recursion of `PaperLib.Optimization.lrrTrajectory`. -/
theorem lrrTrajectory_def {d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) (μ ηX : ℝ) (β : ℕ → ℝ)
    (w₀ : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) :
    lrrTrajectory X μ ηX β w₀ 0 = w₀ ∧
      ∀ k, lrrTrajectory X μ ηX β w₀ (k + 1) =
        lrrStep X μ ηX (β k) (lrrTrajectory X μ ηX β w₀ k) := by
  exact ⟨rfl, fun _ ↦ rfl⟩

/-- **Exact Intertwining of `lrrTrajectory` and Hilbert-Space `ladmapTrajectory`**: under
`matrixColEquiv`, `lrrTrajectory X μ ηX β w₀` is the exact semi-linearized ADMM trajectory with
`A = id`, `B = leftMulColCLM X n`, `c = matrixColEquiv d n X`, `ηA = 1`, and `ηB = ηX`. -/
theorem lrrTrajectory_eq_ladmapTrajectory {d n : Type*} [Fintype d]
    [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) {μ ηX : ℝ} (hμ : 0 ≤ μ) (hηX : 0 < ηX)
    {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (w₀ : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) (k : ℕ) :
    let φE : MatrixColHilbert d n → EReal :=
      fun e ↦ ((μ * colL21Norm ((matrixColEquiv d n).symm e) : ℝ) : EReal)
    let ψZ : MatrixColHilbert n n → EReal :=
      fun z ↦ (Matrix.nuclearNorm ((matrixColEquiv n n).symm z) : EReal)
    let wH := ladmapTrajectory φE ψZ (ContinuousLinearMap.id ℝ (MatrixColHilbert d n))
      (leftMulColCLM X n) (matrixColEquiv d n X) 1 ηX β
      (matrixColEquiv d n w₀.1, matrixColEquiv n n w₀.2.1, matrixColEquiv d n w₀.2.2) k
    lrrTrajectory X μ ηX β w₀ k =
      ((matrixColEquiv d n).symm wH.1, (matrixColEquiv n n).symm wH.2.1,
        (matrixColEquiv d n).symm wH.2.2) := by
  classical
  intro φE ψZ
  induction k with
  | zero =>
      simp [(lrrTrajectory_def X μ ηX β w₀).1]
  | succ k ih =>
      dsimp only at ih ⊢
      rw [(lrrTrajectory_def X μ ηX β w₀).2 k, ladmapTrajectory_succ]
      set wH := ladmapTrajectory φE ψZ (ContinuousLinearMap.id ℝ (MatrixColHilbert d n))
        (leftMulColCLM X n) (matrixColEquiv d n X) 1 ηX β
        (matrixColEquiv d n w₀.1, matrixColEquiv n n w₀.2.1, matrixColEquiv d n w₀.2.2) k
      rw [ih]
      set Ek := (matrixColEquiv d n).symm wH.1
      set Zk := (matrixColEquiv n n).symm wH.2.1
      set Λk := (matrixColEquiv d n).symm wH.2.2
      have hwH_eq : wH = (matrixColEquiv d n Ek, matrixColEquiv n n Zk, matrixColEquiv d n Λk) := by
        ext <;> simp [Ek, Zk, Λk]
      rw [hwH_eq, lrrStep_def]
      have hadj_id : (ContinuousLinearMap.id ℝ (MatrixColHilbert d n)).adjoint =
          ContinuousLinearMap.id ℝ (MatrixColHilbert d n) := by
        ext1 u; refine ext_inner_left ℝ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right]; rfl
      have hE_step : ladmapStepX φE (ContinuousLinearMap.id ℝ (MatrixColHilbert d n))
          (leftMulColCLM X n) (matrixColEquiv d n X) 1 (β k)
          (matrixColEquiv d n Ek) (matrixColEquiv n n Zk) (matrixColEquiv d n Λk) =
          matrixColEquiv d n (colL21Shrinkage (μ / β k) (-X * Zk + X - (β k)⁻¹ • Λk)) := by
        rw [ladmapStepX_def, hadj_id, ladmapTildeLam_def]
        simp only [ContinuousLinearMap.id_apply, leftMulColCLM_matrixColEquiv]
        have harg : matrixColEquiv d n Ek - (β k * 1)⁻¹ •
            (matrixColEquiv d n Λk + β k •
              (matrixColEquiv d n Ek + matrixColEquiv d n (X * Zk) - matrixColEquiv d n X)) =
            matrixColEquiv d n (-X * Zk + X - (β k)⁻¹ • Λk) := by
          rw [mul_one, ← map_add, ← map_sub, ← map_smul, ← map_add, ← map_smul, ← map_sub]
          congr 1
          rw [smul_add, smul_smul, inv_mul_cancel₀ (hβ k).ne', one_smul, Matrix.neg_mul]
          abel
        rw [harg, proximalMap_mul_colL21Norm hμ (ladmapProxParam_pos (hβ k) zero_lt_one),
          coe_ladmapProxParam (hβ k).le zero_le_one, show (β k * 1)⁻¹ * μ = μ / β k by ring]
      set ENext := colL21Shrinkage (μ / β k) (-X * Zk + X - (β k)⁻¹ • Λk)
      have hZ_step : ladmapStepY ψZ (ContinuousLinearMap.id ℝ (MatrixColHilbert d n))
          (leftMulColCLM X n) (matrixColEquiv d n X) ηX (β k)
          (matrixColEquiv d n ENext) (matrixColEquiv n n Zk) (matrixColEquiv d n Λk) =
          matrixColEquiv n n (Matrix.singularValueThreshold (β k * ηX)⁻¹
            (Zk - ηX⁻¹ • (Xᵀ * (X * Zk + ENext - X + (β k)⁻¹ • Λk)))) := by
        rw [ladmapStepY_def, leftMulColCLM_adjoint, ladmapHatLam_def]
        simp only [ContinuousLinearMap.id_apply, leftMulColCLM_matrixColEquiv]
        have harg : matrixColEquiv n n Zk - (β k * ηX)⁻¹ •
            leftMulColCLM Xᵀ n (matrixColEquiv d n Λk + β k •
              (matrixColEquiv d n ENext + matrixColEquiv d n (X * Zk) - matrixColEquiv d n X)) =
            matrixColEquiv n n (Zk - ηX⁻¹ • (Xᵀ * (X * Zk + ENext - X + (β k)⁻¹ • Λk))) := by
          rw [← (matrixColEquiv d n).map_add, ← (matrixColEquiv d n).map_sub,
            ← (matrixColEquiv d n).map_smul, ← (matrixColEquiv d n).map_add,
            leftMulColCLM_matrixColEquiv, ← (matrixColEquiv n n).map_smul,
            ← (matrixColEquiv n n).map_sub]
          congr 1; congr 1
          have hlin : Λk + β k • (ENext + X * Zk - X) =
              β k • (X * Zk + ENext - X + (β k)⁻¹ • Λk) := by
            rw [smul_add, smul_smul, mul_inv_cancel₀ (hβ k).ne', one_smul]; abel
          rw [hlin, Matrix.mul_smul, smul_smul]
          congr 1; field_simp [(hβ k).ne', hηX.ne']
        rw [harg, proximalMap_nuclearNorm (ladmapProxParam_pos (hβ k) hηX),
          coe_ladmapProxParam (hβ k).le hηX.le]
      set ZNext := Matrix.singularValueThreshold (β k * ηX)⁻¹
        (Zk - ηX⁻¹ • (Xᵀ * (X * Zk + ENext - X + (β k)⁻¹ • Λk)))
      have hΛ_step : ladmapStepLam (ContinuousLinearMap.id ℝ (MatrixColHilbert d n))
          (leftMulColCLM X n) (matrixColEquiv d n X) (β k)
          (matrixColEquiv d n ENext) (matrixColEquiv n n ZNext) (matrixColEquiv d n Λk) =
          matrixColEquiv d n (Λk + β k • (ENext + X * ZNext - X)) := by
        rw [ladmapStepLam_def, ContinuousLinearMap.id_apply, leftMulColCLM_matrixColEquiv,
          ← (matrixColEquiv d n).map_add, ← (matrixColEquiv d n).map_sub,
          ← (matrixColEquiv d n).map_smul, ← (matrixColEquiv d n).map_add]
      rw [ladmapStep_fst, ladmapStep_snd_fst, ladmapStep_snd_snd, hE_step, hZ_step, hΛ_step,
        ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]

/-- **Unconditional Global KKT & Primal-Optimality Convergence for Low-Rank Representation**:
for any `X : Matrix d n ℝ`, `0 < μ`, `‖X‖_{2 → 2} ^ 2 < ηX`, `0 < β₀ ≤ β k ≤ β (k + 1) ≤ βMax`, and
initial `(E₀, Z₀, Λ₀)`, `lrrTrajectory X μ ηX β (E₀, Z₀, Λ₀)` converges in `Matrix` space to
`(E∞, Z∞, Λ∞)` satisfying `X * Z∞ + E∞ = X`, `-(Xᵀ * Λ∞) ∈ Matrix.nuclearNormSubdiff Z∞`, column
$\ell_{2,1}$ subgradient optimality at `E∞`, and global LRR optimality
`∀ Z E, X * Z + E = X → nuclearNorm Z∞ + μ * colL21Norm E∞ ≤ nuclearNorm Z + μ * colL21Norm E`. -/
theorem lrr_ladmap_tendsto_kkt {d n : Type*} [Fintype d]
    [Fintype n] [DecidableEq n]
    (X : Matrix d n ℝ) {μ ηX : ℝ} (hμ : 0 < μ)
    (hηX : ‖X.toEuclideanLin.toContinuousLinearMap‖ ^ 2 < ηX)
    {β : ℕ → ℝ} {β₀ βMax : ℝ} (hβ₀ : 0 < β₀) (hβ_lo : ∀ k, β₀ ≤ β k)
    (hβ_mono : ∀ k, β k ≤ β (k + 1)) (hβ_max : ∀ k, β k ≤ βMax)
    (w₀ : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ) :
    ∃ wInf : Matrix d n ℝ × Matrix n n ℝ × Matrix d n ℝ,
      X * wInf.2.1 + wInf.1 = X ∧
      (∀ E : Matrix d n ℝ,
        μ * colL21Norm wInf.1 + Matrix.frobeniusBilin d n (E - wInf.1) (-wInf.2.2) ≤
          μ * colL21Norm E) ∧
      (-(Xᵀ * wInf.2.2) ∈ Matrix.nuclearNormSubdiff wInf.2.1) ∧
      (∀ (Z : Matrix n n ℝ) (E : Matrix d n ℝ),
        X * Z + E = X →
          Matrix.nuclearNorm wInf.2.1 + μ * colL21Norm wInf.1 ≤
            Matrix.nuclearNorm Z + μ * colL21Norm E) ∧
      Tendsto (lrrTrajectory X μ ηX β w₀) atTop (𝓝 wInf) := by
  classical
  let fH : MatrixColHilbert d n → ℝ := fun e ↦ μ * colL21Norm ((matrixColEquiv d n).symm e)
  let gH : MatrixColHilbert n n → ℝ := fun z ↦ Matrix.nuclearNorm ((matrixColEquiv n n).symm z)
  have hf_cvx : ConvexOn ℝ Set.univ fH :=
    ⟨convex_univ, fun e₁ _ e₂ _ a b ha hb hab ↦ by
      simp only [fH, smul_eq_mul, map_add, map_smul]
      exact (convexOn_mul_colL21Norm hμ.le).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hg_cvx : ConvexOn ℝ Set.univ gH :=
    ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
      simp only [gH, smul_eq_mul, map_add, map_smul]
      exact Matrix.convexOn_nuclearNorm.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hB_lt : ‖leftMulColCLM X n‖ ^ 2 < ηX :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_leftMulColCLM_le X n) 2).trans_lt hηX
  have hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ z : MatrixColHilbert n n,
      R < ‖z‖ → M < fH (matrixColEquiv d n X - leftMulColCLM X n z) + gH z := fun M ↦ by
    refine ⟨max M 0, fun z hz ↦ ?_⟩
    set Z := (matrixColEquiv n n).symm z
    have hnorm : ‖z‖ = frobeniusNorm Z := by simp [frobeniusNorm_def, Z]
    have hMZ : M < frobeniusNorm Z := (le_max_left M 0).trans_lt (hnorm ▸ hz)
    have hle := frobeniusNorm_le_nuclearNorm Z
    have hf_nn : 0 ≤ fH (matrixColEquiv d n X - leftMulColCLM X n z) :=
      mul_nonneg hμ.le (colL21Norm_nonneg _)
    dsimp only [gH, Z] at hle ⊢
    linarith
  obtain ⟨wH_inf, hkkt, hopt, hlim⟩ := ladmap_semilinear_tendsto_kkt_of_coercive
    hf_cvx hg_cvx (leftMulColCLM X n) (matrixColEquiv d n X) hcoercive le_rfl hB_lt
    hβ₀ hβ_lo hβ_mono hβ_max
    (matrixColEquiv d n w₀.1, matrixColEquiv n n w₀.2.1, matrixColEquiv d n w₀.2.2)
  let EInf := (matrixColEquiv d n).symm wH_inf.1
  let ZInf := (matrixColEquiv n n).symm wH_inf.2.1
  let ΛInf := (matrixColEquiv d n).symm wH_inf.2.2
  have hwH_inf : wH_inf = (matrixColEquiv d n EInf, matrixColEquiv n n ZInf,
      matrixColEquiv d n ΛInf) := by ext <;> simp [EInf, ZInf, ΛInf]
  obtain ⟨hfeasH, hsubE, hsubZ⟩ := isTwoBlockKKT_coe_iff.mp hkkt
  obtain ⟨_, hminH⟩ := isTwoBlockOpt_coe_iff.mp hopt
  refine ⟨(EInf, ZInf, ΛInf), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwH_inf, ContinuousLinearMap.id_apply, leftMulColCLM_matrixColEquiv, ← map_add,
      (matrixColEquiv d n).injective.eq_iff] at hfeasH
    rw [add_comm]; exact hfeasH
  · intro E
    have h := hsubE (matrixColEquiv d n E)
    have hadj_id : (ContinuousLinearMap.id ℝ (MatrixColHilbert d n)).adjoint =
        ContinuousLinearMap.id ℝ (MatrixColHilbert d n) := by
      ext1 u; refine ext_inner_left ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]; rfl
    rw [hwH_inf, hadj_id, ContinuousLinearMap.id_apply, ← map_sub, ← map_neg,
      inner_matrixColEquiv] at h
    simpa [fH] using h
  · rw [Matrix.mem_nuclearNormSubdiff_iff]
    intro Z
    have h := hsubZ (matrixColEquiv n n Z)
    rw [hwH_inf, leftMulColCLM_adjoint, leftMulColCLM_matrixColEquiv, ← map_sub, ← map_neg,
      inner_matrixColEquiv, Matrix.frobeniusBilin_symm,
      Matrix.frobeniusBilin_eq_trace_transpose_mul] at h
    simpa [gH] using h
  · intro Z E hZE
    have h := hminH (matrixColEquiv d n E) (matrixColEquiv n n Z) (by
      rw [ContinuousLinearMap.id_apply, leftMulColCLM_matrixColEquiv, ← map_add, add_comm E, hZE])
    rw [hwH_inf] at h
    dsimp only [fH, gH] at h
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    linarith
  · have hηX_pos : 0 < ηX := (sq_nonneg _).trans_lt hηX
    have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_lo k)
    have hmap_cont : Continuous (fun q : MatrixColHilbert d n × MatrixColHilbert n n ×
        MatrixColHilbert d n ↦ ((matrixColEquiv d n).symm q.1, (matrixColEquiv n n).symm q.2.1,
          (matrixColEquiv d n).symm q.2.2)) :=
      ((matrixColEquiv d n).symm.continuous.comp continuous_fst).prodMk
        (((matrixColEquiv n n).symm.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          ((matrixColEquiv d n).symm.continuous.comp (continuous_snd.comp continuous_snd)))
    have hlimM := (hmap_cont.tendsto wH_inf).comp hlim
    refine hlimM.congr fun k ↦ ?_
    exact (lrrTrajectory_eq_ladmapTrajectory X hμ.le hηX_pos hβ_pos w₀ k).symm

/-- Non-vacuity witness for `MatrixSplitting` on `Matrix (Fin 2) (Fin 2) ℝ`: nontriviality
and strict shrinkage of a nonzero matrix by `colL21Shrinkage`. -/
theorem exists_nontrivial_colL21Shrinkage_fin_two :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        M ≠ 0 ∧ colL21Shrinkage 1 M ≠ 0 ∧ colL21Shrinkage 1 M ≠ M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
  have hcol0 : Real.sqrt (∑ r : Fin 2, M r 0 ^ 2) = 2 := by
    have hsum : (∑ r : Fin 2, M r 0 ^ 2) = (2 : ℝ) ^ 2 := by
      simp only [M, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hS00 : colL21Shrinkage 1 M 0 0 = 1 := by
    rw [colL21Shrinkage_apply, hcol0]
    simp [M]
    norm_num
  refine ⟨inferInstance, M, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [M] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; rw [hS00] at h0; norm_num at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; rw [hS00] at h0; simp [M] at h0

end SkinnySVDAndLRR

end PaperLib.Optimization
