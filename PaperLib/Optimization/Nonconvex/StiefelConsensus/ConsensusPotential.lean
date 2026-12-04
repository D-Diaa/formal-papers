module

public import PaperLib.Optimization.Nonconvex.StiefelConsensus.InducedMean
public import PaperLib.Optimization.Nonconvex.StiefelConsensus.NetworkContraction

import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
import PaperLib.Optimization.Nonconvex.StiefelConsensus.PolarPerturbation

/-!
# Multi-Step Stiefel Consensus Potential, Gradients, and One-Step Shift Bounds

This module defines the multi-step quadratic consensus potential `Matrix.stiefelConsensusPotential`
on `Matrix.stiefelMatrixSet d r`, its local Euclidean and Riemannian partial gradients
`Matrix.stiefelConsensusEuclidGrad` and `Matrix.stiefelConsensusRiemannianGrad`, and the perturbed
and unperturbed Decentralized Riemannian Consensus on the Stiefel manifold (DRCS) updates
`Matrix.stiefelPerturbedDRCSStep`, `Matrix.stiefelDRCSStep`, and `Matrix.drcsSeq` inside
`namespace Matrix`.

We prove the explicit tangent-gradient decomposition, the shift-invariant quadratic-form identity
for `Matrix.stiefelConsensusPotential`, global and local bounds on the Riemannian consensus
gradient (sum norm, total squared norm against the potential and against consensus dispersion, and
uniform bound on `stiefelLinfConsensusBall`), and one-step Euclidean-mean and polar induced
arithmetic mean (IAM) shift bounds under arbitrary tangent perturbations.

## Main declarations

* Consensus potential, gradients, and DRCS updates: `Matrix.stiefelConsensusPotential`,
  `Matrix.stiefelConsensusPotential_nonneg`, `Matrix.stiefelConsensusEuclidGrad`,
  `Matrix.stiefelConsensusEuclidGrad_eq_sum_sub`, `Matrix.stiefelConsensusEuclidGrad_sub_const`,
  `Matrix.sum_stiefelConsensusEuclidGrad_eq_zero`, `Matrix.stiefelConsensusRiemannianGrad`,
  `Matrix.stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace`,
  `Matrix.stiefelConsensusRiemannianGrad_eq_neg_stiefelTangentProj_sum`,
  `Matrix.stiefelConsensusRiemannianGrad_eq_explicit`,
  `Matrix.two_mul_stiefelConsensusPotential_eq_sum_inner`, `Matrix.stiefelPerturbedDRCSStep`,
  `Matrix.stiefelPerturbedDRCSStep_mem_stiefelMatrixSet`, `Matrix.stiefelDRCSStep`,
  `Matrix.stiefelDRCSStep_eq_perturbed`, `Matrix.stiefelDRCSStep_mem_stiefelMatrixSet`,
  `Matrix.drcsSeq`, `Matrix.drcsSeq_mem_stiefelMatrixSet`.
* Gradient, Poincaré, and one-step mean / IAM shift bounds:
  `Matrix.norm_sum_stiefelConsensusRiemannianGrad_le_two_mul_potential`,
  `Matrix.two_mul_stiefelConsensusPotential_le`,
  `Matrix.norm_sum_stiefelConsensusRiemannianGrad_le`,
  `Matrix.sum_norm_sq_stiefelConsensusRiemannianGrad_le_two_mul_potential`,
  `Matrix.sum_norm_sq_stiefelConsensusRiemannianGrad_le`,
  `Matrix.norm_stiefelConsensusRiemannianGrad_le_two_mul`,
  `Matrix.sum_inner_stiefelConsensusRiemannianGrad_eq`,
  `Matrix.consensusSpectralGap_mul_sum_sub_mean_sq_le_two_mul_potential`,
  `Matrix.sum_norm_sub_stiefelPolarIAM_sq_le`,
  `Matrix.norm_stiefelTupleMean_perturbedDRCS_sub_le`,
  `Matrix.norm_stiefelPolarIAM_sub_perturbedDRCS_le`,
  `Matrix.norm_stiefelPolarIAM_sub_perturbedDRCS_le_of_le_inv`.
-/

public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

open WithLp
open PaperLib.Optimization.StiefelConsensus

/-! ### Private Frobenius, tangent-projection, and spectral helpers -/

section PrivateHelpers

private lemma real_frobenius_inner_eq_trace {d r : Type*} [Fintype d] [Fintype r]
    (A B : Matrix d r ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_inner_smul_right {d r : Type*} [Fintype d] [Fintype r]
    (c : ℝ) (A B : Matrix d r ℝ) : ⟪A, c • B⟫ = c * ⟪A, B⟫ := by
  rw [real_frobenius_inner_eq_trace, real_frobenius_inner_eq_trace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

private lemma frobenius_norm_sq_eq_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖A‖ ^ 2 = ∑ a : d, ∑ b : r, (A a b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_transpose_mul_self_le {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖Aᵀ * A‖ ≤ ‖A‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  have hrow (b₁ b₂ : r) : ((Aᵀ * A) b₁ b₂) ^ 2 ≤
      (∑ a : d, A a b₁ ^ 2) * (∑ a : d, A a b₂ ^ 2) := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d) (fun a ↦ A a b₁) (fun a ↦ A a b₂)
  calc ∑ b₁ : r, ∑ b₂ : r, ((Aᵀ * A) b₁ b₂) ^ 2
      ≤ ∑ b₁ : r, ∑ b₂ : r, (∑ a : d, A a b₁ ^ 2) * (∑ a : d, A a b₂ ^ 2) :=
        Finset.sum_le_sum fun b₁ _ ↦ Finset.sum_le_sum fun b₂ _ ↦ hrow b₁ b₂
    _ = (∑ b : r, ∑ a : d, A a b ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = (∑ a : d, ∑ b : r, A a b ^ 2) ^ 2 := by rw [Finset.sum_comm]

private lemma smul_add_smul_mem_stiefelTangentSubspace {d r : Type*} [Fintype d] [Fintype r]
    {Z D₁ D₂ : Matrix d r ℝ} (a b : ℝ) (h₁ : D₁ ∈ stiefelTangentSubspace Z)
    (h₂ : D₂ ∈ stiefelTangentSubspace Z) :
    a • D₁ + b • D₂ ∈ stiefelTangentSubspace Z := by
  rw [mem_stiefelTangentSubspace_iff] at h₁ h₂ ⊢
  calc (a • D₁ + b • D₂)ᵀ * Z + Zᵀ * (a • D₁ + b • D₂)
      = a • (D₁ᵀ * Z + Zᵀ * D₁) + b • (D₂ᵀ * Z + Zᵀ * D₂) := by
        simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_add]; abel
    _ = 0 := by rw [h₁, h₂, smul_zero, smul_zero, add_zero]

private lemma norm_stiefelTangentProj_sq_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {Z : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r)
    (Y : Matrix d r ℝ) : ‖stiefelTangentProj Z Y‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  have horth : ⟪stiefelTangentProj Z Y, Y - stiefelTangentProj Z Y⟫ = 0 :=
    inner_eq_zero_of_mem_stiefelTangentSubspace_of_mem_stiefelNormalSubspace
      (stiefelTangentProj_mem_stiefelTangentSubspace hZ Y)
      (sub_stiefelTangentProj_mem_stiefelNormalSubspace Z Y)
  have hpyth : ‖Y‖ ^ 2 = ‖stiefelTangentProj Z Y‖ ^ 2 + ‖Y - stiefelTangentProj Z Y‖ ^ 2 := by
    have hadd : Y = stiefelTangentProj Z Y + (Y - stiefelTangentProj Z Y) := by abel
    conv_lhs => rw [hadd]
    rw [norm_add_sq_real, horth]; ring
  linarith [sq_nonneg ‖Y - stiefelTangentProj Z Y‖]

private lemma norm_stiefelTangentProj_le {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] {Z : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r)
    (Y : Matrix d r ℝ) : ‖stiefelTangentProj Z Y‖ ≤ ‖Y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_stiefelTangentProj_sq_le hZ Y)

private lemma stiefelTangentProj_sum_right {ι d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq d] (Z : Matrix d r ℝ) (s : Finset ι) (f : ι → Matrix d r ℝ) :
    stiefelTangentProj Z (∑ i ∈ s, f i) = ∑ i ∈ s, stiefelTangentProj Z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stiefelTangentProj_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, stiefelTangentProj_add_right, ih]

private lemma norm_toEuclideanLin_sq_le_spectralNorm_mul_inner {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hpsd : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ spectralNorm A * ⟪x, A.toEuclideanLin x⟫ := by
  have heig (k : ι) : ⟪hA.eigenvectorBasis k, A.toEuclideanLin x⟫ =
      hA.eigenvalues k * ⟪hA.eigenvectorBasis k, x⟫ := by
    have htr : ⟪A.toEuclideanLin (hA.eigenvectorBasis k), x⟫ =
        ⟪hA.eigenvectorBasis k, Aᵀ.toEuclideanLin x⟫ := by
      have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    have hav : A.toEuclideanLin (hA.eigenvectorBasis k) =
        hA.eigenvalues k • hA.eigenvectorBasis k := by
      ext i; rw [toLpLin_apply]; simpa using congrFun (hA.mulVec_eigenvectorBasis k) i
    rw [hA.isSymm] at htr
    rw [← htr, hav, inner_smul_left, conj_trivial]
  have hnorm : ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ k : ι, hA.eigenvalues k ^ 2 * ⟪hA.eigenvectorBasis k, x⟫ ^ 2 := by
    rw [← hA.eigenvectorBasis.sum_sq_inner_right (A.toEuclideanLin x)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [heig k, mul_pow]
  have hinner : ⟪x, A.toEuclideanLin x⟫ =
      ∑ k : ι, hA.eigenvalues k * ⟪hA.eigenvectorBasis k, x⟫ ^ 2 := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_inner_mul_inner x (A.toEuclideanLin x)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [heig k, real_inner_comm x]; ring
  have hle : ∀ k, hA.eigenvalues k ≤ spectralNorm A := fun k ↦ by
    have habs := ((spectralNorm_le_iff_abs_eigenvalues_le hA (spectralNorm_nonneg A)).mp le_rfl) k
    exact (le_abs_self _).trans habs
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : hA.eigenvalues k ^ 2 ≤ spectralNorm A * hA.eigenvalues k := by
    nlinarith [hle k, hpsd.eigenvalues_nonneg k]
  have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ⟪hA.eigenvectorBasis k, x⟫)
  linarith

end PrivateHelpers

/-! ### 1. Multi-step consensus potential, gradients, and perturbed DRCS step -/

section ConsensusPotential

/-- Multi-step quadratic consensus potential
`φ^t(X) = (1 / 4) * ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2`. -/
noncomputable def stiefelConsensusPotential {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] (W : Matrix ι ι ℝ) (t : ℕ) (X : ι → Matrix d r ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2

theorem stiefelConsensusPotential_def {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] (W : Matrix ι ι ℝ) (t : ℕ) (X : ι → Matrix d r ℝ) :
    stiefelConsensusPotential W t X =
      (1 / 4 : ℝ) * ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2 := by rfl

/-- The multi-step consensus potential is nonnegative for any doubly stochastic matrix `W`. -/
theorem stiefelConsensusPotential_nonneg {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ)
    (X : ι → Matrix d r ℝ) : 0 ≤ stiefelConsensusPotential W t X := by
  rw [stiefelConsensusPotential_def]
  have hWt := pow_mem_doublyStochastic hW t
  exact mul_nonneg (by norm_num) <| Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (nonneg_of_mem_doublyStochastic hWt) (sq_nonneg _)

/-- Local Euclidean partial gradient `∇_i φ^t(X) = X i - ∑ j, (W ^ t) i j • X j`. -/
noncomputable def stiefelConsensusEuclidGrad {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (t : ℕ) (X : ι → Matrix d r ℝ) (i : ι) : Matrix d r ℝ :=
  X i - ∑ j, (W ^ t) i j • X j

theorem stiefelConsensusEuclidGrad_def {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (t : ℕ) (X : ι → Matrix d r ℝ) (i : ι) :
    stiefelConsensusEuclidGrad W t X i = X i - ∑ j, (W ^ t) i j • X j := by rfl

/-- For doubly stochastic `W`,
`stiefelConsensusEuclidGrad W t X i = ∑ j, (W ^ t) i j • (X i - X j)`. -/
theorem stiefelConsensusEuclidGrad_eq_sum_sub {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) (X : ι → Matrix d r ℝ) (i : ι) :
    stiefelConsensusEuclidGrad W t X i = ∑ j, (W ^ t) i j • (X i - X j) := by
  have hrow := sum_row_of_mem_doublyStochastic (pow_mem_doublyStochastic hW t) i
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  rfl

/-- Shift invariance of `stiefelConsensusEuclidGrad` under subtracting any constant matrix `Z`. -/
theorem stiefelConsensusEuclidGrad_sub_const {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) (X : ι → Matrix d r ℝ)
    (Z : Matrix d r ℝ) (i : ι) :
    stiefelConsensusEuclidGrad W t X i = (X i - Z) - ∑ j, (W ^ t) i j • (X j - Z) := by
  have hrow := sum_row_of_mem_doublyStochastic (pow_mem_doublyStochastic hW t) i
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
  rw [stiefelConsensusEuclidGrad_def]; abel

/-- For doubly stochastic `W`, the local Euclidean consensus gradients sum to zero. -/
theorem sum_stiefelConsensusEuclidGrad_eq_zero {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) (X : ι → Matrix d r ℝ) :
    ∑ i, stiefelConsensusEuclidGrad W t X i = 0 := by
  have hWt := pow_mem_doublyStochastic hW t
  simp_rw [stiefelConsensusEuclidGrad_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hcol : ∑ j : ι, ∑ i : ι, (W ^ t) i j • X j = ∑ j : ι, X j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hWt j, one_smul]
  rw [hcol, sub_self]

/-- Local Riemannian partial gradient
`grad_i φ^t(X) = stiefelTangentProj (X i) (stiefelConsensusEuclidGrad W t X i)`. -/
noncomputable def stiefelConsensusRiemannianGrad {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] [DecidableEq d] (W : Matrix ι ι ℝ) (t : ℕ)
    (X : ι → Matrix d r ℝ) (i : ι) : Matrix d r ℝ :=
  stiefelTangentProj (X i) (stiefelConsensusEuclidGrad W t X i)

theorem stiefelConsensusRiemannianGrad_def {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] [DecidableEq d] (W : Matrix ι ι ℝ) (t : ℕ)
    (X : ι → Matrix d r ℝ) (i : ι) :
    stiefelConsensusRiemannianGrad W t X i =
      stiefelTangentProj (X i) (stiefelConsensusEuclidGrad W t X i) := by rfl

/-- Every local Riemannian consensus gradient lies in `stiefelTangentSubspace (X i)`. -/
theorem stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace {ι d r : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    (W : Matrix ι ι ℝ) (t : ℕ) {X : ι → Matrix d r ℝ} {i : ι}
    (hXi : X i ∈ stiefelMatrixSet d r) :
    stiefelConsensusRiemannianGrad W t X i ∈ stiefelTangentSubspace (X i) :=
  stiefelTangentProj_mem_stiefelTangentSubspace hXi _

/-- Since `X i ∈ stiefelNormalSubspace (X i)`, the local Riemannian consensus gradient equals
`-stiefelTangentProj (X i) (∑ j, (W ^ t) i j • X j)`. -/
theorem stiefelConsensusRiemannianGrad_eq_neg_stiefelTangentProj_sum {ι d r : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    (W : Matrix ι ι ℝ) (t : ℕ) {X : ι → Matrix d r ℝ} {i : ι}
    (hXi : X i ∈ stiefelMatrixSet d r) :
    stiefelConsensusRiemannianGrad W t X i =
      -stiefelTangentProj (X i) (∑ j, (W ^ t) i j • X j) := by
  have hzero : stiefelTangentProj (X i) (X i) = 0 := by
    rw [stiefelTangentProj_eq_zero_iff_mem_stiefelNormalSubspace hXi, mem_stiefelNormalSubspace_iff]
    exact ⟨1, isSymm_one, (Matrix.mul_one _).symm⟩
  rw [stiefelConsensusRiemannianGrad_def, stiefelConsensusEuclidGrad_def,
    stiefelTangentProj_sub_right, hzero, zero_sub]

/-- Explicit decomposition of the local Riemannian consensus gradient on `stiefelMatrixSet d r`. -/
theorem stiefelConsensusRiemannianGrad_eq_explicit {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (i : ι) :
    stiefelConsensusRiemannianGrad W t X i =
      X i - ∑ j, (W ^ t) i j • X j -
        (1 / 2 : ℝ) • (X i * ∑ j, (W ^ t) i j • ((X i - X j)ᵀ * (X i - X j))) := by
  rw [stiefelConsensusRiemannianGrad_def, stiefelConsensusEuclidGrad_eq_sum_sub hW,
    stiefelTangentProj_sum_right]
  have hterm (j : ι) : stiefelTangentProj (X i) ((W ^ t) i j • (X i - X j)) =
      (W ^ t) i j • (X i - X j) -
        (1 / 2 : ℝ) • (X i * ((W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))) := by
    have hneg : X i - X j = -(X j - X i) := by abel
    rw [stiefelTangentProj_smul_right, hneg, stiefelTangentProj_neg_right,
      stiefelTangentProj_sub_eq (hX i) (hX j), neg_add, ← hneg, smul_add, smul_neg,
      ← sub_eq_add_neg, Matrix.mul_smul, smul_comm]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Matrix.mul_sum]
  rw [← stiefelConsensusEuclidGrad_eq_sum_sub hW, stiefelConsensusEuclidGrad_def]

/-- Quadratic-form identity: for doubly stochastic `W` and any shift `Z : Matrix d r ℝ`,
`2 * stiefelConsensusPotential W t X = ∑ i, ⟪X i - Z, stiefelConsensusEuclidGrad W t X i⟫`. -/
theorem two_mul_stiefelConsensusPotential_eq_sum_inner {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ)
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    2 * stiefelConsensusPotential W t X =
      ∑ i, ⟪X i - Z, stiefelConsensusEuclidGrad W t X i⟫ := by
  have hWt := pow_mem_doublyStochastic hW t
  have hZ : ∑ i, ⟪Z, stiefelConsensusEuclidGrad W t X i⟫ = 0 := by
    rw [← inner_sum, sum_stiefelConsensusEuclidGrad_eq_zero hW, inner_zero_right]
  have hshift : ∑ i, ⟪X i - Z, stiefelConsensusEuclidGrad W t X i⟫ =
      ∑ i, ⟪X i, stiefelConsensusEuclidGrad W t X i⟫ := by
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, hZ, sub_zero]
  rw [hshift, stiefelConsensusPotential_def]
  have hrow : ∑ i, ∑ j, (W ^ t) i j * ‖X i‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hWt i, one_mul]
  have hcol : ∑ i, ∑ j, (W ^ t) i j * ‖X j‖ ^ 2 = ∑ j, ‖X j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hWt j, one_mul]
  have hcross : ∑ i, ∑ j, (W ^ t) i j * (2 * ⟪X i, X j⟫) =
      2 * ∑ i, ⟪X i, ∑ j, (W ^ t) i j • X j⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [frobenius_inner_smul_right]; ring
  have hexp : ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2 =
      2 * ∑ i, ⟪X i, stiefelConsensusEuclidGrad W t X i⟫ := by
    calc ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2
        = ∑ i, ∑ j, ((W ^ t) i j * ‖X i‖ ^ 2 - (W ^ t) i j * (2 * ⟪X i, X j⟫) +
            (W ^ t) i j * ‖X j‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_sub_sq_real]; ring
      _ = (∑ i, ∑ j, (W ^ t) i j * ‖X i‖ ^ 2) - (∑ i, ∑ j, (W ^ t) i j * (2 * ⟪X i, X j⟫)) +
            (∑ i, ∑ j, (W ^ t) i j * ‖X j‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 2 * (∑ i, (‖X i‖ ^ 2 - ⟪X i, ∑ j, (W ^ t) i j • X j⟫)) := by
          rw [hrow, hcol, hcross, Finset.sum_sub_distrib]; ring
      _ = 2 * ∑ i, ⟪X i, stiefelConsensusEuclidGrad W t X i⟫ := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [stiefelConsensusEuclidGrad_def, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hexp]; ring

section DRCSDefs

variable {ι d r : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [Fintype r]
  [DecidableEq d] [DecidableEq r]

/-- Perturbed Decentralized Riemannian Consensus on Stiefel (DRCS) step with polar retraction:
`X⁺ i = stiefelPolarFactor (X i + (-α • stiefelConsensusRiemannianGrad W t X i + β • u i))`. -/
noncomputable def stiefelPerturbedDRCSStep (W : Matrix ι ι ℝ) (t : ℕ) (α β : ℝ)
    (X u : ι → Matrix d r ℝ) (i : ι) : Matrix d r ℝ :=
  stiefelPolarFactor (X i + (-α • stiefelConsensusRiemannianGrad W t X i + β • u i))

theorem stiefelPerturbedDRCSStep_def (W : Matrix ι ι ℝ) (t : ℕ) (α β : ℝ)
    (X u : ι → Matrix d r ℝ) (i : ι) :
    stiefelPerturbedDRCSStep W t α β X u i =
      stiefelPolarFactor (X i + (-α • stiefelConsensusRiemannianGrad W t X i + β • u i)) := by rfl

/-- The perturbed DRCS step maps `stiefelMatrixSet d r` into itself under tangent perturbations. -/
theorem stiefelPerturbedDRCSStep_mem_stiefelMatrixSet (W : Matrix ι ι ℝ) (t : ℕ) (α β : ℝ)
    {X u : ι → Matrix d r ℝ} {i : ι} (hXi : X i ∈ stiefelMatrixSet d r)
    (hui : u i ∈ stiefelTangentSubspace (X i)) :
    stiefelPerturbedDRCSStep W t α β X u i ∈ stiefelMatrixSet d r := by
  have hD := smul_add_smul_mem_stiefelTangentSubspace (-α) β
    (stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace W t hXi) hui
  exact stiefelPolarFactor_add_mem_stiefelMatrixSet hXi hD

/-- Unperturbed DRCS step with polar retraction:
`X⁺ i = stiefelPolarFactor (X i + -α • stiefelConsensusRiemannianGrad W t X i)`. -/
noncomputable def stiefelDRCSStep (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ)
    (X : ι → Matrix d r ℝ) (i : ι) : Matrix d r ℝ :=
  stiefelPolarFactor (X i + -α • stiefelConsensusRiemannianGrad W t X i)

theorem stiefelDRCSStep_def (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ) (X : ι → Matrix d r ℝ) (i : ι) :
    stiefelDRCSStep W t α X i =
      stiefelPolarFactor (X i + -α • stiefelConsensusRiemannianGrad W t X i) := by rfl

theorem stiefelDRCSStep_eq_perturbed (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ)
    (X u : ι → Matrix d r ℝ) :
    stiefelDRCSStep W t α X = stiefelPerturbedDRCSStep W t α 0 X u := by
  funext i; simp [stiefelDRCSStep_def, stiefelPerturbedDRCSStep_def]

/-- The unperturbed DRCS update preserves membership in `stiefelMatrixSet d r`. -/
theorem stiefelDRCSStep_mem_stiefelMatrixSet (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ)
    {X : ι → Matrix d r ℝ} {i : ι} (hXi : X i ∈ stiefelMatrixSet d r) :
    stiefelDRCSStep W t α X i ∈ stiefelMatrixSet d r := by
  rw [stiefelDRCSStep_eq_perturbed W t α X 0]
  exact stiefelPerturbedDRCSStep_mem_stiefelMatrixSet W t α 0 hXi (Submodule.zero_mem _)

/-- Recursive sequence of unperturbed DRCS iterates initialized at `X₀`. -/
noncomputable def drcsSeq (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ) (X₀ : ι → Matrix d r ℝ) :
    ℕ → ι → Matrix d r ℝ
  | 0 => X₀
  | k + 1 => stiefelDRCSStep W t α (drcsSeq W t α X₀ k)

@[simp]
theorem drcsSeq_zero (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ) (X₀ : ι → Matrix d r ℝ) :
    drcsSeq W t α X₀ 0 = X₀ := by rfl

@[simp]
theorem drcsSeq_succ (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ) (X₀ : ι → Matrix d r ℝ) (k : ℕ) :
    drcsSeq W t α X₀ (k + 1) = stiefelDRCSStep W t α (drcsSeq W t α X₀ k) := by rfl

/-- Every iterate of `drcsSeq` stays in `stiefelMatrixSet d r` when `X₀` does. -/
theorem drcsSeq_mem_stiefelMatrixSet (W : Matrix ι ι ℝ) (t : ℕ) (α : ℝ)
    {X₀ : ι → Matrix d r ℝ} (hX₀ : ∀ i, X₀ i ∈ stiefelMatrixSet d r) (k : ℕ) (i : ι) :
    drcsSeq W t α X₀ k i ∈ stiefelMatrixSet d r := by
  induction k with
  | zero => exact hX₀ i
  | succ k ih => exact stiefelDRCSStep_mem_stiefelMatrixSet W t α ih

end DRCSDefs

end ConsensusPotential

/-! ### 2. Gradient bounds and one-step mean / IAM shift estimates -/

section GradientAndShiftBounds

private lemma euclidGrad_entry_eq_toEuclideanLin {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) (X : ι → Matrix d r ℝ)
    (Z : Matrix d r ℝ) (i : ι) (a : d) (b : r) :
    stiefelConsensusEuclidGrad W t X i a b =
      ((1 - W ^ t).toEuclideanLin (toLp 2 fun j ↦ (X j - Z) a b)) i := by
  rw [stiefelConsensusEuclidGrad_sub_const hW t X Z i]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toLpLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]

private lemma sum_inner_euclidGrad_eq_entry_sum {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ)
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    ∑ i, ⟪X i - Z, stiefelConsensusEuclidGrad W t X i⟫ =
      ∑ a : d, ∑ b : r,
        ⟪(toLp 2 fun i ↦ (X i - Z) a b : EuclideanSpace ℝ ι),
          (1 - W ^ t).toEuclideanLin (toLp 2 fun i ↦ (X i - Z) a b)⟫ := by
  simp_rw [frobenius_real_inner_eq_sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [euclidGrad_entry_eq_toEuclideanLin hW t X Z i a b, mul_comm]

private lemma sum_norm_sq_euclidGrad_eq_entry_sum {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ)
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    ∑ i, ‖stiefelConsensusEuclidGrad W t X i‖ ^ 2 =
      ∑ a : d, ∑ b : r,
        ‖(1 - W ^ t).toEuclideanLin (toLp 2 fun i ↦ (X i - Z) a b)‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [euclidGrad_entry_eq_toEuclideanLin hW t X Z i a b, Real.norm_eq_abs, sq_abs]

private lemma sum_norm_sub_sq_eq_entry_sum {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    ∑ i, ‖X i - Z‖ ^ 2 =
      ∑ a : d, ∑ b : r, ‖(toLp 2 fun i ↦ (X i - Z) a b : EuclideanSpace ℝ ι)‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Twice the consensus potential is bounded by `consensusLipConst W t * ∑ i, ‖X i - Z‖ ^ 2`. -/
theorem two_mul_stiefelConsensusPotential_le {ι d r : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ)
    (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    2 * stiefelConsensusPotential W t X ≤ consensusLipConst W t * ∑ i, ‖X i - Z‖ ^ 2 := by
  rw [two_mul_stiefelConsensusPotential_eq_sum_inner hW t X Z,
    sum_inner_euclidGrad_eq_entry_sum hW t X Z, sum_norm_sub_sq_eq_entry_sum X Z,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  set v : EuclideanSpace ℝ ι := toLp 2 fun i ↦ (X i - Z) a b
  calc ⟪v, (1 - W ^ t).toEuclideanLin v⟫
      ≤ ‖v‖ * ‖(1 - W ^ t).toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (consensusLipConst W t * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ v) (norm_nonneg v)
    _ = consensusLipConst W t * ‖v‖ ^ 2 := by ring

section GradBounds

variable {ι d r : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [Fintype r]
  [DecidableEq d] [DecidableEq r]

/-- The norm of the summed Riemannian consensus gradient is bounded by twice the potential. -/
theorem norm_sum_stiefelConsensusRiemannianGrad_le_two_mul_potential {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) :
    ‖∑ i, stiefelConsensusRiemannianGrad W t X i‖ ≤ 2 * stiefelConsensusPotential W t X := by
  have hWt := pow_mem_doublyStochastic hW t
  have hsum : ∑ i, stiefelConsensusRiemannianGrad W t X i =
      -(1 / 2 : ℝ) • ∑ i, ∑ j, (W ^ t) i j • (X i * ((X i - X j)ᵀ * (X i - X j))) := by
    have hpt : ∀ i, stiefelConsensusRiemannianGrad W t X i =
        stiefelConsensusEuclidGrad W t X i -
          (1 / 2 : ℝ) • ∑ j, (W ^ t) i j • (X i * ((X i - X j)ᵀ * (X i - X j))) := fun i ↦ by
      rw [stiefelConsensusRiemannianGrad_eq_explicit hW t hX i, stiefelConsensusEuclidGrad_def,
        Matrix.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mul_smul _ _ _
    simp_rw [hpt, Finset.sum_sub_distrib, sum_stiefelConsensusEuclidGrad_eq_zero hW, zero_sub,
      ← Finset.smul_sum, neg_smul]
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    stiefelConsensusPotential_def]
  have hle : ‖∑ i, ∑ j, (W ^ t) i j • (X i * ((X i - X j)ᵀ * (X i - X j)))‖ ≤
      ∑ i, ∑ j, (W ^ t) i j * ‖X i - X j‖ ^ 2 := by
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hWt),
      (mem_stiefelMatrixSet_iff.mp (hX i)).frobenius_norm_mul_left_eq]
    exact mul_le_mul_of_nonneg_left (frobenius_norm_transpose_mul_self_le _)
      (nonneg_of_mem_doublyStochastic hWt)
  linarith

/-- **Gradient sum bound**: for doubly stochastic `W`, `∀ i, X i ∈ stiefelMatrixSet d r`, and
any reference matrix `Z : Matrix d r ℝ`,
`‖∑ i, stiefelConsensusRiemannianGrad W t X i‖ ≤ consensusLipConst W t * ∑ i, ‖X i - Z‖ ^ 2`. -/
theorem norm_sum_stiefelConsensusRiemannianGrad_le {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (Z : Matrix d r ℝ) :
    ‖∑ i, stiefelConsensusRiemannianGrad W t X i‖ ≤
      consensusLipConst W t * ∑ i, ‖X i - Z‖ ^ 2 :=
  (norm_sum_stiefelConsensusRiemannianGrad_le_two_mul_potential hW t hX).trans
    (two_mul_stiefelConsensusPotential_le hW t X Z)

/-- **Squared Riemannian gradient bound via consensus potential**: for symmetric doubly stochastic
`W` and `∀ i, X i ∈ stiefelMatrixSet d r`,
`∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤`
`2 * consensusLipConst W t * stiefelConsensusPotential W t X`. -/
theorem sum_norm_sq_stiefelConsensusRiemannianGrad_le_two_mul_potential {W : Matrix ι ι ℝ}
    (hWs : W.IsSymm) (hWds : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) :
    ∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤
      2 * consensusLipConst W t * stiefelConsensusPotential W t X := by
  have hproj : ∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤
      ∑ i, ‖stiefelConsensusEuclidGrad W t X i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ norm_stiefelTangentProj_sq_le (hX i) _
  refine hproj.trans ?_
  rw [sum_norm_sq_euclidGrad_eq_entry_sum hWds t X 0,
    show 2 * consensusLipConst W t * stiefelConsensusPotential W t X =
      consensusLipConst W t * (2 * stiefelConsensusPotential W t X) by ring,
    two_mul_stiefelConsensusPotential_eq_sum_inner hWds t X 0,
    sum_inner_euclidGrad_eq_entry_sum hWds t X 0, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦
    norm_toEuclideanLin_sq_le_spectralNorm_mul_inner (isHermitian_one_sub_pow hWs t)
      (posSemidef_one_sub_pow_of_mem_doublyStochastic hWs hWds t) _

/-- **Total squared Riemannian gradient bound**: for doubly stochastic `W`,
`∀ i, X i ∈ stiefelMatrixSet d r`, and any `Z : Matrix d r ℝ`,
`∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤`
`consensusLipConst W t ^ 2 * ∑ i, ‖X i - Z‖ ^ 2`. -/
theorem sum_norm_sq_stiefelConsensusRiemannianGrad_le {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (Z : Matrix d r ℝ) :
    ∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤
      consensusLipConst W t ^ 2 * ∑ i, ‖X i - Z‖ ^ 2 := by
  have hproj : ∑ i, ‖stiefelConsensusRiemannianGrad W t X i‖ ^ 2 ≤
      ∑ i, ‖stiefelConsensusEuclidGrad W t X i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ norm_stiefelTangentProj_sq_le (hX i) _
  refine hproj.trans ?_
  rw [sum_norm_sq_euclidGrad_eq_entry_sum hW t X Z, sum_norm_sub_sq_eq_entry_sum X Z,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  set v : EuclideanSpace ℝ ι := toLp 2 fun i ↦ (X i - Z) a b
  have h := norm_toEuclideanLin_le_spectralNorm (1 - W ^ t) v
  rw [← consensusLipConst_def] at h
  calc ‖(1 - W ^ t).toEuclideanLin v‖ ^ 2
      ≤ (consensusLipConst W t * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = consensusLipConst W t ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2

/-- **Uniform gradient bound on `stiefelLinfConsensusBall`**: if `W ∈ doublyStochastic ℝ ι` and
`X ∈ stiefelLinfConsensusBall δ₂`, then `‖stiefelConsensusRiemannianGrad W t X i‖ ≤ 2 * δ₂` for
all `i`. -/
theorem norm_stiefelConsensusRiemannianGrad_le_two_mul {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {δ₂ : ℝ} {X : ι → Matrix d r ℝ}
    (hX : X ∈ stiefelLinfConsensusBall δ₂) (i : ι) :
    ‖stiefelConsensusRiemannianGrad W t X i‖ ≤ 2 * δ₂ := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨hX_mem, hN2⟩ := mem_stiefelLinfConsensusBall_iff.mp hX
  obtain ⟨xBar, hxBar⟩ := stiefelIAMSet_nonempty_of_mem hX_mem
  have hWt := pow_mem_doublyStochastic hW t
  refine (norm_stiefelTangentProj_le (hX_mem i) _).trans ?_
  rw [stiefelConsensusEuclidGrad_eq_sum_sub hW t X i]
  calc ‖∑ j, (W ^ t) i j • (X i - X j)‖
      ≤ ∑ j, ‖(W ^ t) i j • (X i - X j)‖ := norm_sum_le _ _
    _ = ∑ j, (W ^ t) i j * ‖X i - X j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hWt)]
    _ ≤ ∑ j, (W ^ t) i j * (2 * δ₂) := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (by
          have htri : ‖X i - X j‖ ≤ ‖X i - xBar‖ + ‖X j - xBar‖ := by
            simpa [sub_sub_sub_cancel_right] using norm_sub_le (X i - xBar) (X j - xBar)
          linarith [hN2 xBar hxBar i, hN2 xBar hxBar j]) (nonneg_of_mem_doublyStochastic hWt)
    _ = 2 * δ₂ := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hWt i, one_mul]

/-- **One-step Euclidean mean shift under perturbed DRCS**: for doubly stochastic `W`,
`1 / 2 ≤ M`, `0 ≤ α`, any `β : ℝ`, tangent perturbations `u i ∈ stiefelTangentSubspace (X i)`,
and any reference `Z : Matrix d r ℝ`, the mean displacement from `stiefelTupleMean X + β •`
`stiefelTupleMean u` satisfies a quadratic consensus-plus-perturbation bound. -/
theorem norm_stiefelTupleMean_perturbedDRCS_sub_le {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {M α : ℝ} (β : ℝ) (hM : 1 / 2 ≤ M) (hα : 0 ≤ α)
    {X u : ι → Matrix d r ℝ} (hX : ∀ i, X i ∈ stiefelMatrixSet d r)
    (hu : ∀ i, u i ∈ stiefelTangentSubspace (X i)) (Z : Matrix d r ℝ) :
    ‖stiefelTupleMean (stiefelPerturbedDRCSStep W t α β X u) -
        (stiefelTupleMean X + β • stiefelTupleMean u)‖ ≤
      ((2 * consensusLipConst W t ^ 2 * M * α ^ 2 + consensusLipConst W t * α) /
          (Fintype.card ι : ℝ)) * ∑ i, ‖X i - Z‖ ^ 2 +
        (2 * M * β ^ 2 / (Fintype.card ι : ℝ)) * ∑ i, ‖u i‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [stiefelTupleMean_def]
  | inr hne =>
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hM_nn : 0 ≤ M := by linarith
    let g := stiefelConsensusRiemannianGrad W t X
    let D : ι → Matrix d r ℝ := fun i ↦ -α • g i + β • u i
    let Xnext := stiefelPerturbedDRCSStep W t α β X u
    have hD_tan : ∀ i, D i ∈ stiefelTangentSubspace (X i) := fun i ↦
      smul_add_smul_mem_stiefelTangentSubspace (-α) β
        (stiefelConsensusRiemannianGrad_mem_stiefelTangentSubspace W t (hX i)) (hu i)
    have hdecomp : stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u) =
        n⁻¹ • (∑ i, (Xnext i - (X i + D i))) - (α / n) • (∑ i, g i) := by
      simp only [stiefelTupleMean_def, D, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        neg_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, smul_sub, smul_add, smul_neg,
        smul_smul]
      have h1 : α / n = n⁻¹ * α := by ring
      have h2 : β * (Fintype.card ι : ℝ)⁻¹ = n⁻¹ * β := by simp [n, mul_comm]
      rw [h1, h2]
      change n⁻¹ • ∑ i, Xnext i - (n⁻¹ • ∑ i, X i + (n⁻¹ * β) • ∑ i, u i) =
        n⁻¹ • ∑ i, Xnext i -
          (n⁻¹ • ∑ i, X i + (-((n⁻¹ * α) • ∑ i, g i) + (n⁻¹ * β) • ∑ i, u i)) -
          (n⁻¹ * α) • ∑ i, g i
      abel
    have htri : ‖stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u)‖ ≤
        n⁻¹ * (∑ i, ‖Xnext i - (X i + D i)‖) + (α / n) * ‖∑ i, g i‖ := by
      rw [hdecomp]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα hn_pos.le)]
    have hret : ∑ i, ‖Xnext i - (X i + D i)‖ ≤
        2 * M * α ^ 2 * (∑ i, ‖g i‖ ^ 2) + 2 * M * β ^ 2 * (∑ i, ‖u i‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpol : ‖Xnext i - (X i + D i)‖ ≤ (1 / 2 : ℝ) * ‖D i‖ ^ 2 :=
        norm_stiefelPolarFactor_add_sub_add_le (hX i) (hD_tan i)
      have hD_sq : ‖D i‖ ^ 2 ≤ 2 * α ^ 2 * ‖g i‖ ^ 2 + 2 * β ^ 2 * ‖u i‖ ^ 2 := by
        have h1 : ‖D i‖ ≤ α * ‖g i‖ + |β| * ‖u i‖ := by
          refine (norm_add_le (-α • g i) (β • u i)).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg hα]
        have h2 : (α * ‖g i‖ + |β| * ‖u i‖) ^ 2 ≤
            2 * (α * ‖g i‖) ^ 2 + 2 * (|β| * ‖u i‖) ^ 2 := by
          nlinarith [sq_nonneg (α * ‖g i‖ - |β| * ‖u i‖)]
        have h3 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
        rw [mul_pow, mul_pow, sq_abs] at h3
        linarith
      nlinarith [sq_nonneg ‖D i‖]
    have hg_sq := sum_norm_sq_stiefelConsensusRiemannianGrad_le hW t hX Z
    have hg_sum := norm_sum_stiefelConsensusRiemannianGrad_le hW t hX Z
    have hstep1 : n⁻¹ * (∑ i, ‖Xnext i - (X i + D i)‖) ≤
        (2 * consensusLipConst W t ^ 2 * M * α ^ 2 / n) * (∑ i, ‖X i - Z‖ ^ 2) +
          (2 * M * β ^ 2 / n) * (∑ i, ‖u i‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hret (inv_nonneg.mpr hn_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hg_sq
        (show 0 ≤ n⁻¹ * (2 * M * α ^ 2) by positivity)
      have h3 : n⁻¹ * (2 * M * α ^ 2 * (∑ i, ‖g i‖ ^ 2) + 2 * M * β ^ 2 * (∑ i, ‖u i‖ ^ 2)) =
          n⁻¹ * (2 * M * α ^ 2) * (∑ i, ‖g i‖ ^ 2) + (2 * M * β ^ 2 / n) * (∑ i, ‖u i‖ ^ 2) := by
        ring
      have h4 : n⁻¹ * (2 * M * α ^ 2) * (consensusLipConst W t ^ 2 * ∑ i, ‖X i - Z‖ ^ 2) =
          (2 * consensusLipConst W t ^ 2 * M * α ^ 2 / n) * ∑ i, ‖X i - Z‖ ^ 2 := by ring
      linarith
    have hstep2 : (α / n) * ‖∑ i, g i‖ ≤
        (consensusLipConst W t * α / n) * ∑ i, ‖X i - Z‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hg_sum (div_nonneg hα hn_pos.le)
      linarith [show (α / n) * (consensusLipConst W t * ∑ i, ‖X i - Z‖ ^ 2) =
        (consensusLipConst W t * α / n) * ∑ i, ‖X i - Z‖ ^ 2 by ring]
    linarith [show ((2 * consensusLipConst W t ^ 2 * M * α ^ 2 + consensusLipConst W t * α) / n) *
        ∑ i, ‖X i - Z‖ ^ 2 = (2 * consensusLipConst W t ^ 2 * M * α ^ 2 / n) * ∑ i, ‖X i - Z‖ ^ 2 +
        (consensusLipConst W t * α / n) * ∑ i, ‖X i - Z‖ ^ 2 by ring]

/-- **Sharp one-step polar IAM shift bound under perturbed DRCS** (using the global polar
retraction constant `1 / 2`). -/
theorem norm_stiefelPolarIAM_sub_perturbedDRCS_le [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {δ₁ α β : ℝ} (hα : 0 ≤ α) (hδ₁ : 2 * δ₁ ^ 2 < 1)
    {X u : ι → Matrix d r ℝ} (hX : X ∈ stiefelL2ConsensusBall δ₁)
    (hXnext : stiefelPerturbedDRCSStep W t α β X u ∈ stiefelL2ConsensusBall δ₁)
    (hu : ∀ i, u i ∈ stiefelTangentSubspace (X i)) :
    ‖stiefelPolarIAM X - stiefelPolarIAM (stiefelPerturbedDRCSStep W t α β X u)‖ ≤
      (1 - 2 * δ₁ ^ 2)⁻¹ *
        (((consensusLipConst W t ^ 2 * α ^ 2 + consensusLipConst W t * α) /
            (Fintype.card ι : ℝ)) * ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 +
          |β| * ‖stiefelTupleMean u‖ +
          (β ^ 2 / (Fintype.card ι : ℝ)) * ∑ i, ‖u i‖ ^ 2) := by
  set Xnext := stiefelPerturbedDRCSStep W t α β X u
  have hlip : ‖stiefelPolarIAM X - stiefelPolarIAM Xnext‖ ≤
      (1 - 2 * δ₁ ^ 2)⁻¹ * ‖stiefelTupleMean X - stiefelTupleMean Xnext‖ :=
    (norm_stiefelPolarIAM_sub_le_inv_one_sub_half hX hXnext (by linarith)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith [sq_nonneg δ₁]))
        (norm_nonneg _))
  have hmean : ‖stiefelTupleMean X - stiefelTupleMean Xnext‖ ≤
      ‖stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u)‖ +
        |β| * ‖stiefelTupleMean u‖ := by
    rw [norm_sub_rev]
    have hrew : stiefelTupleMean Xnext - stiefelTupleMean X =
        (stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u)) +
          β • stiefelTupleMean u := by abel
    rw [hrew]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hshift := norm_stiefelTupleMean_perturbedDRCS_sub_le hW t β (le_refl (1 / 2 : ℝ)) hα
    hX.1 hu (stiefelPolarIAM X)
  have hcoeff1 : 2 * consensusLipConst W t ^ 2 * (1 / 2 : ℝ) * α ^ 2 =
      consensusLipConst W t ^ 2 * α ^ 2 := by ring
  have hcoeff2 : 2 * (1 / 2 : ℝ) * β ^ 2 = β ^ 2 := by ring
  rw [hcoeff1, hcoeff2] at hshift
  refine hlip.trans <| mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
  linarith

/-- **One-step polar IAM shift bound for general retraction bound `1 / 2 ≤ M` with `α ≤ M⁻¹`**:
eliminates `α ^ 2` via `M * α ^ 2 ≤ α`. -/
theorem norm_stiefelPolarIAM_sub_perturbedDRCS_le_of_le_inv [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {δ₁ M α β : ℝ} (hM : 1 / 2 ≤ M) (hα₀ : 0 ≤ α)
    (hαM : α ≤ M⁻¹) (hδ₁ : 2 * δ₁ ^ 2 < 1) {X u : ι → Matrix d r ℝ}
    (hX : X ∈ stiefelL2ConsensusBall δ₁)
    (hXnext : stiefelPerturbedDRCSStep W t α β X u ∈ stiefelL2ConsensusBall δ₁)
    (hu : ∀ i, u i ∈ stiefelTangentSubspace (X i)) :
    ‖stiefelPolarIAM X - stiefelPolarIAM (stiefelPerturbedDRCSStep W t α β X u)‖ ≤
      (1 - 2 * δ₁ ^ 2)⁻¹ *
        (((2 * consensusLipConst W t ^ 2 * α + consensusLipConst W t * α) /
            (Fintype.card ι : ℝ)) * ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 +
          |β| * ‖stiefelTupleMean u‖ +
          (2 * M * β ^ 2 / (Fintype.card ι : ℝ)) * ∑ i, ‖u i‖ ^ 2) := by
  set Xnext := stiefelPerturbedDRCSStep W t α β X u
  have hM_pos : 0 < M := by linarith
  have hMα : M * α ^ 2 ≤ α := by
    have h1 : M * α ≤ 1 := by
      simpa [mul_inv_cancel₀ hM_pos.ne'] using mul_le_mul_of_nonneg_left hαM hM_pos.le
    calc M * α ^ 2 = (M * α) * α := by ring
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right h1 hα₀
      _ = α := one_mul α
  have hlip : ‖stiefelPolarIAM X - stiefelPolarIAM Xnext‖ ≤
      (1 - 2 * δ₁ ^ 2)⁻¹ * ‖stiefelTupleMean X - stiefelTupleMean Xnext‖ :=
    (norm_stiefelPolarIAM_sub_le_inv_one_sub_half hX hXnext (by linarith)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith [sq_nonneg δ₁]))
        (norm_nonneg _))
  have hmean : ‖stiefelTupleMean X - stiefelTupleMean Xnext‖ ≤
      ‖stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u)‖ +
        |β| * ‖stiefelTupleMean u‖ := by
    rw [norm_sub_rev]
    have hrew : stiefelTupleMean Xnext - stiefelTupleMean X =
        (stiefelTupleMean Xnext - (stiefelTupleMean X + β • stiefelTupleMean u)) +
          β • stiefelTupleMean u := by abel
    rw [hrew]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs]
  have hshift := norm_stiefelTupleMean_perturbedDRCS_sub_le hW t β hM hα₀ hX.1 hu
    (stiefelPolarIAM X)
  have hsum_nn : 0 ≤ ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoef_le : 2 * consensusLipConst W t ^ 2 * M * α ^ 2 ≤ 2 * consensusLipConst W t ^ 2 * α :=
    by
      have := mul_le_mul_of_nonneg_left hMα (by positivity : 0 ≤ 2 * consensusLipConst W t ^ 2)
      linarith
  have hdiv_le :
      (2 * consensusLipConst W t ^ 2 * M * α ^ 2 + consensusLipConst W t * α) /
          (Fintype.card ι : ℝ) ≤
        (2 * consensusLipConst W t ^ 2 * α + consensusLipConst W t * α) /
          (Fintype.card ι : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hterm_le := mul_le_mul_of_nonneg_right hdiv_le hsum_nn
  refine hlip.trans <| mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
  linarith

/-- **Exact Riemannian consensus inner-product identity**: for doubly stochastic `W`,
`∀ i, X i ∈ stiefelMatrixSet d r`, and `Y ∈ stiefelMatrixSet d r`,
`∑ i, ⟪X i - Y, stiefelConsensusRiemannianGrad W t X i⟫ = 2 * stiefelConsensusPotential W t X -`
`(1 / 4) * ∑ i, ∑ j, (W ^ t) i j * (((X i - Y)ᵀ * (X i - Y)) * ((X i - X j)ᵀ * (X i - X j))).trace`.
-/
theorem sum_inner_stiefelConsensusRiemannianGrad_eq {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (t : ℕ) {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r) :
    ∑ i, ⟪X i - Y, stiefelConsensusRiemannianGrad W t X i⟫ =
      2 * stiefelConsensusPotential W t X -
        (1 / 4 : ℝ) * ∑ i, ∑ j, (W ^ t) i j *
          (((X i - Y)ᵀ * (X i - Y)) * ((X i - X j)ᵀ * (X i - X j))).trace := by
  have hY_orth : Yᵀ * Y = 1 := isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hY)
  have htr_pair (i j : ι) :
      ⟪X i - Y, X i * ((X i - X j)ᵀ * (X i - X j))⟫ =
        (1 / 2 : ℝ) * (((X i - Y)ᵀ * (X i - Y)) * ((X i - X j)ᵀ * (X i - X j))).trace := by
    set B := (X i - X j)ᵀ * (X i - X j)
    have hB_symm : Bᵀ = B := by simp [B]
    have hXi_orth : (X i)ᵀ * X i = 1 :=
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp (hX i))
    have hsym_part : (X i - Y)ᵀ * X i + (X i)ᵀ * (X i - Y) = (X i - Y)ᵀ * (X i - Y) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hXi_orth, hY_orth]; abel
    have htr_swap : (((X i - Y)ᵀ * X i) * B).trace = (((X i)ᵀ * (X i - Y)) * B).trace := by
      rw [← Matrix.trace_transpose (((X i - Y)ᵀ * X i) * B), transpose_mul, hB_symm,
        transpose_mul, transpose_transpose, Matrix.trace_mul_comm]
    rw [real_frobenius_inner_eq_trace, ← Matrix.mul_assoc]
    have h2 : 2 * (((X i - Y)ᵀ * X i) * B).trace = (((X i - Y)ᵀ * (X i - Y)) * B).trace := by
      rw [← hsym_part, Matrix.add_mul, Matrix.trace_add, ← htr_swap]; ring
    linarith
  have hpt (i : ι) : ⟪X i - Y, stiefelConsensusRiemannianGrad W t X i⟫ =
      ⟪X i - Y, stiefelConsensusEuclidGrad W t X i⟫ -
        (1 / 4 : ℝ) * ∑ j, (W ^ t) i j *
          (((X i - Y)ᵀ * (X i - Y)) * ((X i - X j)ᵀ * (X i - X j))).trace := by
    rw [stiefelConsensusRiemannianGrad_eq_explicit hW t hX i, ← stiefelConsensusEuclidGrad_def,
      inner_sub_right, frobenius_inner_smul_right, Matrix.mul_sum, inner_sum]
    congr 1
    have hsum_j : ∑ j, ⟪X i - Y, X i * ((W ^ t) i j • ((X i - X j)ᵀ * (X i - X j)))⟫ =
        (1 / 2 : ℝ) * ∑ j, (W ^ t) i j *
          (((X i - Y)ᵀ * (X i - Y)) * ((X i - X j)ᵀ * (X i - X j))).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, frobenius_inner_smul_right, htr_pair i j]; ring
    rw [hsum_j]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
    two_mul_stiefelConsensusPotential_eq_sum_inner hW t X Y]

end GradBounds

/-- **Spectral-gap Poincaré bound for the consensus potential**: for doubly stochastic `W`,
`consensusSpectralGap W t * ∑ i, ‖X i - stiefelTupleMean X‖ ^ 2 ≤`
`2 * stiefelConsensusPotential W t X`. -/
theorem consensusSpectralGap_mul_sum_sub_mean_sq_le_two_mul_potential {ι d r : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype d] [Fintype r] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (t : ℕ) (X : ι → Matrix d r ℝ) :
    consensusSpectralGap W t * ∑ i, ‖X i - stiefelTupleMean X‖ ^ 2 ≤
      2 * stiefelConsensusPotential W t X := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [stiefelConsensusPotential_def]
  | inr hne =>
    rw [two_mul_stiefelConsensusPotential_eq_sum_inner hW t X (stiefelTupleMean X),
      sum_inner_euclidGrad_eq_entry_sum hW t X (stiefelTupleMean X),
      sum_norm_sub_sq_eq_entry_sum X (stiefelTupleMean X), Finset.mul_sum]
    have hbdd : BddBelow { r : ℝ | ∃ x : EuclideanSpace ℝ ι,
        ‖x‖ = 1 ∧ (∑ i, x i = 0) ∧ r = ⟪x, (1 - W ^ t).toEuclideanLin x⟫ } := by
      refine ⟨-consensusLipConst W t, ?_⟩
      rintro _ ⟨x, hx, _, rfl⟩
      have hcs : |⟪x, (1 - W ^ t).toEuclideanLin x⟫| ≤ consensusLipConst W t := by
        calc |⟪x, (1 - W ^ t).toEuclideanLin x⟫|
            ≤ ‖x‖ * ‖(1 - W ^ t).toEuclideanLin x‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖x‖ * (consensusLipConst W t * ‖x‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ x) (norm_nonneg x)
          _ = consensusLipConst W t := by rw [hx]; ring
      exact (abs_le.mp hcs).1
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    set v : EuclideanSpace ℝ ι := toLp 2 fun i ↦ (X i - stiefelTupleMean X) a b
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_sum : ∑ i, v i = 0 := by
        have h := congrFun (congrFun (sum_sub_stiefelTupleMean X) a) b
        simpa only [v, Matrix.sum_apply, Matrix.zero_apply] using h
      let u : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hu_sum : ∑ i, u i = 0 := by simp [u, ← Finset.mul_sum, hv_sum]
      have hinf : consensusSpectralGap W t ≤ ⟪u, (1 - W ^ t).toEuclideanLin u⟫ :=
        csInf_le hbdd ⟨u, hu_norm, hu_sum, rfl⟩
      have hu_inner : ⟪u, (1 - W ^ t).toEuclideanLin u⟫ =
          (‖v‖ ^ 2)⁻¹ * ⟪v, (1 - W ^ t).toEuclideanLin v⟫ := by
        simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hu_inner] at hinf
      have hmul := mul_le_mul_of_nonneg_right hinf (sq_nonneg ‖v‖)
      have hcancel : (‖v‖ ^ 2)⁻¹ * ⟪v, (1 - W ^ t).toEuclideanLin v⟫ * ‖v‖ ^ 2 =
          ⟪v, (1 - W ^ t).toEuclideanLin v⟫ := by
        rw [mul_comm (‖v‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hv_pos.ne'), mul_one]
      linarith

private lemma frobenius_norm_sq_diagonal {k : Type*} [Fintype k] [DecidableEq k] (σ : k → ℝ) :
    ‖Matrix.diagonal σ‖ ^ 2 = ∑ j : k, (σ j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace, diagonal_transpose,
    diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (σ j)).symm

/-- **Unconditional dispersion minimality of the canonical polar IAM**: for any family
`X : ι → Matrix d r ℝ` on `stiefelMatrixSet d r` and any `Y ∈ stiefelMatrixSet d r`,
`∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 ≤ ∑ i, ‖X i - Y‖ ^ 2` (even when `stiefelTupleMean X` is
rank-deficient). -/
theorem sum_norm_sub_stiefelPolarIAM_sq_le {ι d r : Type*} [Fintype ι] [Fintype d]
    [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ} (hX : ∀ i, X i ∈ stiefelMatrixSet d r)
    {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r) :
    ∑ i, ‖X i - stiefelPolarIAM X‖ ^ 2 ≤ ∑ i, ‖X i - Y‖ ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr hne =>
    have i₀ : ι := Classical.arbitrary ι
    have hcard := (mem_stiefelMatrixSet_iff.mp (hX i₀)).card_le
    set A := stiefelTupleMean X
    set T := A.toEuclideanLin
    let σ : Fin (Fintype.card r) → ℝ := fun k ↦ T.singularValues k
    obtain ⟨U, V, hU, hV, hVVt, hSVD, hpolar⟩ := exists_thinSVD_of_card_le hcard A
    let p : Fin (Fintype.card r) → ℝ := fun k ↦ if σ k = 0 then 0 else 1
    have hP_eq : stiefelPolarFactor A = U * Matrix.diagonal p * Vᵀ := by
      apply toEuclideanLin.injective
      rw [toEuclideanLin_stiefelPolarFactor]
      have hv_orth : ∀ k : Fin (Fintype.card r),
          Vᵀ *ᵥ (toLp 2 (V.col k) : EuclideanSpace ℝ r).ofLp =
            fun l ↦ if l = k then 1 else 0 := fun k ↦ funext fun l ↦ by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm] using
          congrFun (congrFun (isOrthonormalCols_iff.mp hV) l) k
      have hcol : ∀ k : Fin (Fintype.card r),
          T.polarFactor (toLp 2 (V.col k)) =
            (U * Matrix.diagonal p * Vᵀ).toEuclideanLin (toLp 2 (V.col k)) := fun k ↦ by
        have hrhs : (U * Matrix.diagonal p * Vᵀ).toEuclideanLin (toLp 2 (V.col k)) =
            p k • toLp 2 (U.col k) := by
          ext a
          change ((U * Matrix.diagonal p * Vᵀ) *ᵥ (V.col k)) a = p k * U a k
          rw [← Matrix.mulVec_mulVec, hv_orth k]
          simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [hrhs]
        by_cases hσ : σ k = 0
        · have hσ' : (toEuclideanLin A).singularValues k = 0 := hσ
          have hker : (toLp 2 (V.col k) : EuclideanSpace ℝ r) ∈ LinearMap.ker T := by
            rw [LinearMap.mem_ker]; ext a
            change (A *ᵥ V.col k) a = 0
            rw [hSVD, ← Matrix.mulVec_mulVec, hv_orth k]
            simp [Matrix.mulVec, dotProduct, hσ']
          simp [p, hσ, LinearMap.polarFactor_apply_of_mem_ker T hker]
        · have hpos : 0 < (toEuclideanLin A).singularValues k :=
            lt_of_le_of_ne (T.singularValues_nonneg k) (Ne.symm hσ)
          rw [← hpolar k hpos]; simp [p, hσ]
      refine LinearMap.ext fun x ↦ ?_
      have hx_eq : x = ∑ k : Fin (Fintype.card r),
          (Vᵀ *ᵥ x.ofLp) k • (toLp 2 (V.col k) : EuclideanSpace ℝ r) := by
        ext b
        have h1 := congrFun (congrArg (fun M : Matrix r r ℝ ↦ M *ᵥ x.ofLp) hVVt) b
        rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h1
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h1.symm
      conv_lhs => rw [hx_eq]
      conv_rhs => rw [hx_eq]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]
    have hdiff_sq : ‖stiefelPolarFactor A - A‖ ^ 2 =
        ∑ k : Fin (Fintype.card r), (p k - σ k) ^ 2 := by
      have hsub : stiefelPolarFactor A - A =
          U * (Matrix.diagonal (fun k ↦ p k - σ k) * Vᵀ) := by
        rw [hP_eq, hSVD, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
        congr 2; ext k₁ k₂; by_cases h : k₁ = k₂ <;> simp [h, σ, T]
      rw [hsub, hU.frobenius_norm_mul_left_eq, hV.frobenius_norm_mul_transpose_right,
        frobenius_norm_sq_diagonal]
    obtain ⟨xBar, hxBar⟩ := stiefelIAMSet_nonempty_of_mem hX
    have hnorm_le : ‖stiefelPolarIAM X - A‖ ^ 2 ≤ ‖xBar - A‖ ^ 2 := by
      rw [stiefelPolarIAM_def, hdiff_sq,
        norm_sub_stiefelTupleMean_sq_eq_sum_one_sub_singularValues_sq hX hxBar]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hσ : σ k = 0 <;> simp [p, σ, T, A, hσ]
    have hiam_le : ∑ i, ‖X i - xBar‖ ^ 2 ≤ ∑ i, ‖X i - Y‖ ^ 2 :=
      sum_norm_sub_sq_le_of_mem_stiefelIAMSet hxBar hY
    have hpyth₁ := sum_norm_sub_stiefelTupleMean_sq_eq X (stiefelPolarIAM X)
    have hpyth₂ := sum_norm_sub_stiefelTupleMean_sq_eq X xBar
    rw [norm_sub_rev (stiefelTupleMean X)] at hpyth₁ hpyth₂
    have hn_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith

end GradientAndShiftBounds

end Matrix
