module

public import PaperLib.Statistics.GaussianProcess.Calibration
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Sequential Kriging Kernels and Hilbert-Space Orthogonal Projection Realization

This module develops the deterministic kernel and Hilbert-space foundations of sequential Gaussian
process conditioning (kriging):

1. **Kernel Gram Matrices, Kriging Conditional Moments, and Bridges**:
   `ProbabilityTheory.kernelGramMatrix`, `ProbabilityTheory.gpKrigingMean`,
   `ProbabilityTheory.gpKrigingCov`, and `ProbabilityTheory.gpKrigingStd`, with `@[simp, grind =]`
   evaluation/zero/empty lemmas and exact bridges to `ProbabilityTheory.simpleKrigingPredMean` /
   `ProbabilityTheory.simpleKrigingPredCov` (when positive definite) and
   `EuclideanSpace.gaussianCondMean` / `Matrix.gaussianCondCov`.
2. **Hilbert-Space Orthogonal Projection Realization**: realization of `gpKrigingCov` as the
   inner product of orthogonal projections onto the orthogonal complement of sampled feature vectors
   via `Matrix.PosSemidef.sqrt` and `Matrix.PosSemidef.toBlocks₁₂_mul_covariancePseudoInverse_mul`,
   deducing `ProbabilityTheory.gpKrigingCov_nonneg`, `ProbabilityTheory.gpKrigingCov_le_prior`,
   `ProbabilityTheory.gpKrigingStd_nonneg`, `ProbabilityTheory.gpKrigingStd_le_prior`,
   `ProbabilityTheory.gpKrigingCov_symm`, `ProbabilityTheory.gpKrigingCov_sq_le_mul_diag`, and
   `ProbabilityTheory.isCovarianceKernel_gpKrigingCov`.

## Main declarations

* `ProbabilityTheory.kernelGramMatrix`, `ProbabilityTheory.gpKrigingMean`,
  `ProbabilityTheory.gpKrigingCov`, `ProbabilityTheory.gpKrigingStd`: Gram matrices and
  pseudoinverse-based Gaussian process conditional mean, covariance, and standard deviation.
* `ProbabilityTheory.gpKrigingMean_eq_simpleKrigingPredMean`,
  `ProbabilityTheory.gpKrigingCov_eq_simpleKrigingPredCov`,
  `ProbabilityTheory.gpKrigingMean_eq_gaussianCondMean`,
  `ProbabilityTheory.gpKrigingCov_eq_gaussianCondCov`: exact algebraic bridges.
* `ProbabilityTheory.gpKrigingCov_nonneg`, `ProbabilityTheory.gpKrigingCov_le_prior`,
  `ProbabilityTheory.gpKrigingStd_nonneg`, `ProbabilityTheory.gpKrigingStd_le_prior`,
  `ProbabilityTheory.gpKrigingCov_symm`, `ProbabilityTheory.gpKrigingCov_sq_le_mul_diag`,
  `ProbabilityTheory.isCovarianceKernel_gpKrigingCov`: fundamental conditional covariance bounds and
  Cauchy–Schwarz inequality.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Kernel Gram matrices, kriging conditional moments, and bridges -/

section Definitions

variable {T : Type*}

/-- Finite Gram matrix `(K (x i) (x j))_{i, j}` of a kernel `K : T → T → ℝ` at sites
`x : ι → T`. -/
def kernelGramMatrix {ι : Type*} (K : T → T → ℝ) (x : ι → T) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ K (x i) (x j)

/-- Unfolding equation for `ProbabilityTheory.kernelGramMatrix`. -/
theorem kernelGramMatrix_def {ι : Type*} (K : T → T → ℝ) (x : ι → T) :
    kernelGramMatrix K x = Matrix.of fun i j ↦ K (x i) (x j) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.kernelGramMatrix`. -/
@[simp, grind =]
theorem kernelGramMatrix_apply {ι : Type*} (K : T → T → ℝ) (x : ι → T) (i j : ι) :
    kernelGramMatrix K x i j = K (x i) (x j) := rfl

/-- Pullback of `kernelGramMatrix` along a reindexing map `f : κ → ι`. -/
theorem kernelGramMatrix_submatrix {ι κ : Type*} (K : T → T → ℝ) (x : ι → T) (f : κ → ι) :
    (kernelGramMatrix K x).submatrix f f = kernelGramMatrix K (x ∘ f) := rfl

/-- Every kernel Gram matrix of a covariance kernel `K` is positive semidefinite. -/
theorem IsCovarianceKernel.posSemidef_kernelGramMatrix {ι : Type*} [Finite ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) :
    (kernelGramMatrix K x).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have h := (hK.comp x Finset.univ).submatrix (fun i : ι ↦ ⟨i, Finset.mem_univ i⟩)
  have heq : kernelGramMatrix K x =
      (Matrix.of fun i j : Finset.univ ↦ K (x i.1) (x j.1)).submatrix
        (fun i : ι ↦ ⟨i, Finset.mem_univ i⟩) (fun i : ι ↦ ⟨i, Finset.mem_univ i⟩) := rfl
  exact heq ▸ h

/-- Every kernel Gram matrix of a covariance kernel `K` is symmetric. -/
theorem IsCovarianceKernel.isSymm_kernelGramMatrix {ι : Type*} [Finite ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) :
    (kernelGramMatrix K x).IsSymm :=
  (hK.posSemidef_kernelGramMatrix x).isHermitian.isSymm

/-- Every kernel Gram matrix of a covariance kernel `K` is Hermitian. -/
theorem IsCovarianceKernel.isHermitian_kernelGramMatrix {ι : Type*} [Finite ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) :
    (kernelGramMatrix K x).IsHermitian :=
  (hK.posSemidef_kernelGramMatrix x).isHermitian

section FiniteCond

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian process conditional mean at target point `s : T` given observations `y : ι → ℝ` at
locations `x : ι → T` under prior mean `m : T → ℝ` and kernel `K : T → T → ℝ`, using the
covariance pseudoinverse `(kernelGramMatrix K x).covariancePseudoInverse`. -/
noncomputable def gpKrigingMean (m : T → ℝ) (K : T → T → ℝ) (x : ι → T) (y : ι → ℝ)
    (s : T) : ℝ :=
  m s + (fun i ↦ K s (x i)) ⬝ᵥ
    ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i))

/-- Unfolding equation for `ProbabilityTheory.gpKrigingMean`. -/
theorem gpKrigingMean_def (m : T → ℝ) (K : T → T → ℝ) (x : ι → T) (y : ι → ℝ) (s : T) :
    gpKrigingMean m K x y s =
      m s + (fun i ↦ K s (x i)) ⬝ᵥ
        ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) := rfl

/-- When the observations equal the prior mean `m ∘ x`, `gpKrigingMean` returns `m s`. -/
@[simp, grind =]
theorem gpKrigingMean_self_obs (m : T → ℝ) (K : T → T → ℝ) (x : ι → T) (s : T) :
    gpKrigingMean m K x (m ∘ x) s = m s := by
  have h0 : (fun i ↦ (m ∘ x) i - m (x i)) = 0 := funext fun i ↦ sub_self _
  rw [gpKrigingMean_def, h0, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- When all cross-covariances `K s (x i)` vanish, `gpKrigingMean` returns `m s`. -/
@[simp, grind =]
theorem gpKrigingMean_zero_cross (m : T → ℝ) (K : T → T → ℝ) (x : ι → T) (y : ι → ℝ)
    {s : T} (hs : ∀ i, K s (x i) = 0) :
    gpKrigingMean m K x y s = m s := by
  simp [gpKrigingMean_def, hs]

/-- On an empty observation index type, `gpKrigingMean` returns the prior mean `m s`. -/
theorem gpKrigingMean_isEmpty [IsEmpty ι] (m : T → ℝ) (K : T → T → ℝ) (x : ι → T)
    (y : ι → ℝ) (s : T) :
    gpKrigingMean m K x y s = m s := by
  rw [gpKrigingMean_def]
  simp

/-- Gaussian process conditional covariance between `s, t : T` given observations at `x : ι → T`
under kernel `K : T → T → ℝ`. -/
noncomputable def gpKrigingCov (K : T → T → ℝ) (x : ι → T) (s t : T) : ℝ :=
  K s t - (fun i ↦ K s (x i)) ⬝ᵥ
    ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun j ↦ K (x j) t)

/-- Unfolding equation for `ProbabilityTheory.gpKrigingCov`. -/
theorem gpKrigingCov_def (K : T → T → ℝ) (x : ι → T) (s t : T) :
    gpKrigingCov K x s t =
      K s t - (fun i ↦ K s (x i)) ⬝ᵥ
        ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun j ↦ K (x j) t) := rfl

/-- When `K s (x i) = 0` for all `i`, `gpKrigingCov K x s t = K s t`. -/
@[simp, grind =]
theorem gpKrigingCov_zero_cross_left (K : T → T → ℝ) (x : ι → T) {s t : T}
    (hs : ∀ i, K s (x i) = 0) :
    gpKrigingCov K x s t = K s t := by
  simp [gpKrigingCov_def, hs]

/-- When `K (x j) t = 0` for all `j`, `gpKrigingCov K x s t = K s t`. -/
@[simp, grind =]
theorem gpKrigingCov_zero_cross_right (K : T → T → ℝ) (x : ι → T) {s t : T}
    (ht : ∀ j, K (x j) t = 0) :
    gpKrigingCov K x s t = K s t := by
  have h0 : (fun j ↦ K (x j) t) = 0 := funext ht
  rw [gpKrigingCov_def, h0, Matrix.mulVec_zero, dotProduct_zero, sub_zero]

/-- On an empty observation index type, `gpKrigingCov` equals the prior covariance `K s t`. -/
theorem gpKrigingCov_isEmpty [IsEmpty ι] (K : T → T → ℝ) (x : ι → T) (s t : T) :
    gpKrigingCov K x s t = K s t := by
  rw [gpKrigingCov_def]
  simp

/-- Gaussian process conditional standard deviation `√(gpKrigingCov K x s s)` at `s : T`. -/
noncomputable def gpKrigingStd (K : T → T → ℝ) (x : ι → T) (s : T) : ℝ :=
  √(gpKrigingCov K x s s)

/-- Unfolding equation for `ProbabilityTheory.gpKrigingStd`. -/
theorem gpKrigingStd_def (K : T → T → ℝ) (x : ι → T) (s : T) :
    gpKrigingStd K x s = √(gpKrigingCov K x s s) := rfl

/-- On an empty observation index type, `gpKrigingStd` equals `√(K s s)`. -/
theorem gpKrigingStd_isEmpty [IsEmpty ι] (K : T → T → ℝ) (x : ι → T) (s : T) :
    gpKrigingStd K x s = √(K s s) := by
  simp [gpKrigingStd_def]

/-- When `K s (x i) = 0` for all `i`, `gpKrigingStd K x s = √(K s s)`. -/
@[simp, grind =]
theorem gpKrigingStd_zero_cross (K : T → T → ℝ) (x : ι → T) {s : T}
    (hs : ∀ i, K s (x i) = 0) :
    gpKrigingStd K x s = √(K s s) := by
  simp [gpKrigingStd_def, hs]

/-- Bridge between `gpKrigingMean` and `simpleKrigingPredMean` when `(kernelGramMatrix K x).PosDef`.
-/
theorem gpKrigingMean_eq_simpleKrigingPredMean (m : T → ℝ) (K : T → T → ℝ) (x : ι → T)
    (hpd : (kernelGramMatrix K x).PosDef) (y : ι → ℝ) (s : T) :
    gpKrigingMean m K x y s =
      simpleKrigingPredMean (kernelGramMatrix K x)
        (Matrix.of fun (_ : Unit) j ↦ K s (x j)) y (m ∘ x) (fun _ ↦ m s) () := by
  rw [gpKrigingMean_def, simpleKrigingPredMean_apply, Matrix.covariancePseudoInverse_of_posDef hpd]
  rfl

/-- Bridge between `gpKrigingCov` and `simpleKrigingPredCov` when
`(kernelGramMatrix K x).PosDef` and `K` is a covariance kernel. -/
theorem gpKrigingCov_eq_simpleKrigingPredCov {κ : Type*} {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) (u : κ → T) (x : ι → T)
    (hpd : (kernelGramMatrix K x).PosDef) (a b : κ) :
    gpKrigingCov K x (u a) (u b) =
      simpleKrigingPredCov (kernelGramMatrix K u)
        (Matrix.of fun c i ↦ K (u c) (x i)) (kernelGramMatrix K x) a b := by
  rw [gpKrigingCov_def, simpleKrigingPredCov_apply, Matrix.covariancePseudoInverse_of_posDef hpd]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hK.symm (u b) (x i)]
  ring

/-- Bridge between `gpKrigingMean` and `EuclideanSpace.gaussianCondMean` on arbitrary finite
target tuples `u : κ → T`. -/
theorem gpKrigingMean_eq_gaussianCondMean {κ : Type*} [Fintype κ] (m : T → ℝ) (K : T → T → ℝ)
    (u : κ → T) (x : ι → T) (y : ι → ℝ) (a : κ) :
    gpKrigingMean m K x y (u a) =
      EuclideanSpace.gaussianCondMean
        (WithLp.toLp 2 (Sum.elim (m ∘ u) (m ∘ x)))
        (kernelGramMatrix K (Sum.elim u x))
        (WithLp.toLp 2 y) a := by
  rw [gpKrigingMean_def, EuclideanSpace.gaussianCondMean_def]
  set A := (kernelGramMatrix K (Sum.elim u x)).submatrix Sum.inl Sum.inr *
    ((kernelGramMatrix K (Sum.elim u x)).submatrix Sum.inr Sum.inr).covariancePseudoInverse
  set v := WithLp.toLp 2 y -
    (EuclideanSpace.sumEquivProd (WithLp.toLp 2 (Sum.elim (m ∘ u) (m ∘ x)))).2
  have happly : (A.toEuclideanLin v) a = (A *ᵥ v.ofLp) a := by
    simp [Matrix.toLin'_apply]
  have hsub22 : (kernelGramMatrix K (Sum.elim u x)).submatrix Sum.inr Sum.inr =
      kernelGramMatrix K x := rfl
  change m (u a) + (fun i ↦ K (u a) (x i)) ⬝ᵥ
      ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun i ↦ y i - m (x i)) =
    m (u a) + (A.toEuclideanLin v) a
  rw [happly]
  congr 1
  simp only [A, hsub22, Matrix.mulVec, Matrix.mul_apply, Matrix.submatrix_apply,
    kernelGramMatrix_apply, Sum.elim_inl, Sum.elim_inr, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hvi : v.ofLp i = y i - m (x i) := rfl
  rw [hvi]
  ring

/-- Bridge between `gpKrigingCov` and `Matrix.gaussianCondCov` on arbitrary finite target tuples
`u : κ → T`. -/
theorem gpKrigingCov_eq_gaussianCondCov {κ : Type*} (K : T → T → ℝ) (u : κ → T)
    (x : ι → T) (a b : κ) :
    gpKrigingCov K x (u a) (u b) =
      Matrix.gaussianCondCov (kernelGramMatrix K (Sum.elim u x)) a b := by
  have hsub22 : (kernelGramMatrix K (Sum.elim u x)).submatrix Sum.inr Sum.inr =
      kernelGramMatrix K x := rfl
  rw [gpKrigingCov_def, Matrix.gaussianCondCov_def, hsub22]
  simp only [Matrix.sub_apply, Matrix.submatrix_apply, kernelGramMatrix_apply, Sum.elim_inl,
    Matrix.mul_apply, Sum.elim_inr, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end FiniteCond

end Definitions

/-! ### 2. Hilbert-space orthogonal projection realization and kernel bounds -/

section HilbertRealization

variable {T : Type*}

/-- Column-space identity `G *ᵥ G⁺ *ᵥ k = k` for kernel Gram matrices `G = kernelGramMatrix K x`
and cross-covariance vector `k i = K s (x i)`. -/
theorem kernelGramMatrix_mulVec_covariancePseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) (x : ι → T) (s : T) :
    kernelGramMatrix K x *ᵥ ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ fun j ↦ K s (x j)) =
      fun i ↦ K s (x i) := by
  have hGp_symm : (kernelGramMatrix K x).covariancePseudoInverse.IsSymm :=
    (Matrix.posSemidef_covariancePseudoInverse _).isHermitian.isSymm
  let S := kernelGramMatrix K (Sum.elim (fun _ : Unit ↦ s) x)
  have hS : S.PosSemidef := hK.posSemidef_kernelGramMatrix _
  have hc := congrArg (fun M : Matrix Unit ι ℝ ↦ M ())
    hS.toBlocks₁₂_mul_covariancePseudoInverse_mul
  have hsub22 : S.submatrix Sum.inr Sum.inr = kernelGramMatrix K x := rfl
  rw [Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks₂₂_eq_submatrix, hsub22] at hc
  ext i
  have hci := congrFun hc i
  simp only [S, Matrix.mul_apply, Matrix.submatrix_apply, kernelGramMatrix_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_mul] at hci
  simp only [Matrix.mulVec, kernelGramMatrix_apply, dotProduct, Finset.mul_sum]
  convert hci using 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hj : (kernelGramMatrix K x).covariancePseudoInverse j l =
      (kernelGramMatrix K x).covariancePseudoInverse l j :=
    (hGp_symm.apply j l).symm
  rw [hj, hK.symm (x i) (x j)]
  ring

/-- Hilbert-space orthogonal projection realization of Gaussian process conditional covariance:
for any covariance kernel `K : T → T → ℝ`, target tuple `u : κ → T`, and observation tuple
`x : ι → T`, there exist feature vectors `φ : κ ⊕ ι → EuclideanSpace ℝ (κ ⊕ ι)` with Gram inner
products `⟪φ p, φ q⟫ = K (Sum.elim u x p) (Sum.elim u x q)` such that `gpKrigingCov K x (u a) (u b)`
equals the inner product of the orthogonal projections onto `(span (range (φ ∘ Sum.inr)))ᗮ`. -/
theorem gpKrigingCov_eq_inner_starProjection {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (u : κ → T) (x : ι → T) :
    ∃ (φ : κ ⊕ ι → EuclideanSpace ℝ (κ ⊕ ι))
      (W : Submodule ℝ (EuclideanSpace ℝ (κ ⊕ ι))),
      W = Submodule.span ℝ (Set.range fun i : ι ↦ φ (Sum.inr i)) ∧
      (∀ p q, ⟪φ p, φ q⟫ = K (Sum.elim u x p) (Sum.elim u x q)) ∧
      (∀ a : κ, W.starProjection (φ (Sum.inl a)) =
        ∑ i : ι, ((kernelGramMatrix K x).covariancePseudoInverse *ᵥ
          fun j ↦ K (u a) (x j)) i • φ (Sum.inr i)) ∧
      (∀ a b : κ, ⟪Wᗮ.starProjection (φ (Sum.inl a)),
        Wᗮ.starProjection (φ (Sum.inl b))⟫ = gpKrigingCov K x (u a) (u b)) := by
  classical
  let S : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := kernelGramMatrix K (Sum.elim u x)
  have hS : S.PosSemidef := hK.posSemidef_kernelGramMatrix (Sum.elim u x)
  let R : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ := CFC.sqrt S
  have hRR : R * Rᵀ = S := hS.sqrt_mul_transpose_sqrt
  let φ : κ ⊕ ι → EuclideanSpace ℝ (κ ⊕ ι) := fun p ↦ WithLp.toLp 2 fun k ↦ R p k
  let W : Submodule ℝ (EuclideanSpace ℝ (κ ⊕ ι)) :=
    Submodule.span ℝ (Set.range fun i : ι ↦ φ (Sum.inr i))
  have hinner : ∀ p q, ⟪φ p, φ q⟫ = K (Sum.elim u x p) (Sum.elim u x q) := by
    intro p q
    have hpq : (R * Rᵀ) p q = S p q := congrArg (fun M : Matrix _ _ ℝ ↦ M p q) hRR
    simpa [φ, S, PiLp.inner_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hpq
  let G : Matrix ι ι ℝ := kernelGramMatrix K x
  have hproj : ∀ a : κ, W.starProjection (φ (Sum.inl a)) =
      ∑ i : ι, (G.covariancePseudoInverse *ᵥ fun j ↦ K (u a) (x j)) i • φ (Sum.inr i) := by
    intro a
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
    rw [Submodule.mem_orthogonal']
    intro v hv
    dsimp only [W] at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_left, sum_inner, hinner (Sum.inl a) (Sum.inr i),
      Sum.elim_inl, Sum.elim_inr]
    have h0 := congrFun (kernelGramMatrix_mulVec_covariancePseudoInverse hK x (u a)) i
    simp only [Matrix.mulVec, kernelGramMatrix_apply, dotProduct] at h0
    have hsub : ∑ j : ι,
        ⟪(G.covariancePseudoInverse *ᵥ fun l ↦ K (u a) (x l)) j • φ (Sum.inr j),
          φ (Sum.inr i)⟫ = K (u a) (x i) := by
      simp only [real_inner_smul_left, hinner (Sum.inr _) (Sum.inr i), Sum.elim_inr]
      convert h0 using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hK.symm (x i) (x j), mul_comm]
      rfl
    rw [hsub, sub_self, mul_zero]
  refine ⟨φ, W, rfl, hinner, hproj, fun a b ↦ ?_⟩
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val]
  have horth : ⟪W.starProjection (φ (Sum.inl a)),
      φ (Sum.inl b) - W.starProjection (φ (Sum.inl b))⟫ = 0 :=
    (W.mem_orthogonal _).1 (W.sub_starProjection_mem_orthogonal _) _ (Submodule.coe_mem _)
  calc
    ⟪φ (Sum.inl a) - W.starProjection (φ (Sum.inl a)),
        φ (Sum.inl b) - W.starProjection (φ (Sum.inl b))⟫
      = ⟪φ (Sum.inl a), φ (Sum.inl b)⟫ -
          ⟪φ (Sum.inl a), W.starProjection (φ (Sum.inl b))⟫ := by
        rw [inner_sub_left, horth, sub_zero, inner_sub_right]
    _ = gpKrigingCov K x (u a) (u b) := by
        rw [hproj b, inner_sum, hinner (Sum.inl a) (Sum.inl b), Sum.elim_inl]
        simp only [real_inner_smul_right, hinner (Sum.inl a) (Sum.inr _), Sum.elim_inl,
          Sum.elim_inr, gpKrigingCov_def, dotProduct, Matrix.mulVec]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hK.symm (u b) (x j)]
        ring

section KernelBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : T → T → ℝ}

/-- Conditional variance `gpKrigingCov K x s s` is nonnegative for every covariance kernel `K`. -/
theorem gpKrigingCov_nonneg (hK : IsCovarianceKernel K) (x : ι → T) (s : T) :
    0 ≤ gpKrigingCov K x s s := by
  obtain ⟨φ, W, _, _, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun _ : Unit ↦ s) x
  have h := hcov () ()
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  exact sq_nonneg _

/-- Conditioning does not increase variance: `gpKrigingCov K x s s ≤ K s s`. -/
theorem gpKrigingCov_le_prior (hK : IsCovarianceKernel K) (x : ι → T) (s : T) :
    gpKrigingCov K x s s ≤ K s s := by
  obtain ⟨φ, W, _, hinner, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun _ : Unit ↦ s) x
  rw [← hcov () (), real_inner_self_eq_norm_sq]
  have hle : ‖Wᗮ.starProjection (φ (Sum.inl ()))‖ ≤ ‖φ (Sum.inl ())‖ :=
    Submodule.norm_starProjection_apply_le _ _
  have hsq : ‖φ (Sum.inl ())‖ ^ 2 = K s s := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    rfl
  rw [← hsq]
  exact sq_le_sq' (by linarith [norm_nonneg (Wᗮ.starProjection (φ (Sum.inl ())))]) hle

/-- Conditional standard deviation `gpKrigingStd K x s` is nonnegative. -/
theorem gpKrigingStd_nonneg (K : T → T → ℝ) (x : ι → T) (s : T) :
    0 ≤ gpKrigingStd K x s :=
  Real.sqrt_nonneg _

/-- Conditioning does not increase standard deviation: `gpKrigingStd K x s ≤ √(K s s)`. -/
theorem gpKrigingStd_le_prior (hK : IsCovarianceKernel K) (x : ι → T) (s : T) :
    gpKrigingStd K x s ≤ √(K s s) :=
  Real.sqrt_le_sqrt (gpKrigingCov_le_prior hK x s)

/-- Squaring `gpKrigingStd` recovers `gpKrigingCov K x s s`. -/
theorem gpKrigingStd_sq (hK : IsCovarianceKernel K) (x : ι → T) (s : T) :
    gpKrigingStd K x s ^ 2 = gpKrigingCov K x s s :=
  Real.sq_sqrt (gpKrigingCov_nonneg hK x s)

/-- Conditional covariance `gpKrigingCov K x` is symmetric in its two target arguments. -/
theorem gpKrigingCov_symm (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    gpKrigingCov K x s t = gpKrigingCov K x t s := by
  obtain ⟨φ, W, _, _, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : Fin 2 ↦ if i = 0 then s else t) x
  have h01 := hcov 0 1
  have h10 := hcov 1 0
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h01 h10
  rw [← h01, ← h10, real_inner_comm]

/-- Cauchy–Schwarz inequality for conditional covariance:
`|gpKrigingCov K x s t| ^ 2 ≤ gpKrigingCov K x s s * gpKrigingCov K x t t`. -/
theorem gpKrigingCov_sq_le_mul_diag (hK : IsCovarianceKernel K) (x : ι → T) (s t : T) :
    |gpKrigingCov K x s t| ^ 2 ≤ gpKrigingCov K x s s * gpKrigingCov K x t t := by
  obtain ⟨φ, W, _, _, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : Fin 2 ↦ if i = 0 then s else t) x
  have h01 := hcov 0 1
  have h00 := hcov 0 0
  have h11 := hcov 1 1
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h01 h00 h11
  rw [← h01, ← h00, ← h11, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hcs := abs_real_inner_le_norm (Wᗮ.starProjection (φ (Sum.inl 0)))
    (Wᗮ.starProjection (φ (Sum.inl 1)))
  calc
    |⟪Wᗮ.starProjection (φ (Sum.inl 0)), Wᗮ.starProjection (φ (Sum.inl 1))⟫| ^ 2
      ≤ (‖Wᗮ.starProjection (φ (Sum.inl 0))‖ * ‖Wᗮ.starProjection (φ (Sum.inl 1))‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖Wᗮ.starProjection (φ (Sum.inl 0))‖ ^ 2 * ‖Wᗮ.starProjection (φ (Sum.inl 1))‖ ^ 2 :=
        mul_pow _ _ 2

/-- For every covariance kernel `K` and observation tuple `x : ι → T`, the conditional covariance
`gpKrigingCov K x` is itself a covariance kernel on `T`. -/
theorem isCovarianceKernel_gpKrigingCov (hK : IsCovarianceKernel K) (x : ι → T) :
    IsCovarianceKernel (gpKrigingCov K x) := by
  classical
  intro I
  obtain ⟨φ, W, _, _, _, hcov⟩ :=
    gpKrigingCov_eq_inner_starProjection hK (fun i : I ↦ i.1) x
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [gpKrigingCov_symm hK x j.1 i.1]) fun c ↦ ?_
  have hinner : star c ⬝ᵥ ((Matrix.of fun i j : I ↦ gpKrigingCov K x i.1 j.1) *ᵥ c) =
      ⟪∑ i : I, c i • Wᗮ.starProjection (φ (Sum.inl i)),
        ∑ j : I, c j • Wᗮ.starProjection (φ (Sum.inl j))⟫ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hcov, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [gpKrigingCov_symm hK x j.1 i.1]
      ring
  exact hinner ▸ real_inner_self_nonneg

end KernelBounds

end HilbertRealization

end ProbabilityTheory
