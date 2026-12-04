/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# Subset Strong Convexity, Smoothness, and Hard-Thresholding Robust Regression

Subset Gram matrices, Subset Strong Convexity (SSC), Subset Strong Smoothness (SSS),
smallest-residual hard thresholding, subset ordinary least squares, and the iterative
hard-thresholding robust regression (`TORRENT`) convergence and exact-recovery theory of Bhatia,
Jain, and Kar (2015), *Robust Regression via Hard Thresholding* (NeurIPS 28, pp. 721–729).
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.subsetGram`: subset Gram matrix $G_S(X) = X_S^{\mathsf{T}} X_S$ over `S : Finset ι`.
* `Matrix.HasSubsetStrongConvexity`: uniform lower spectral bound (SSC) on all `m`-row subset
  Gram matrices.
* `Matrix.HasSubsetStrongSmoothness`: uniform upper spectral bound (SSS) on all `k`-row subset
  Gram matrices.
* `ProbabilityTheory.IsSmallestResidualSet`, `ProbabilityTheory.smallestResidualSet`:
  smallest-`m`-residual hard-thresholding active-set predicate and canonical selector.
* `ProbabilityTheory.subsetOls`: subset ordinary least-squares estimator over an active set `S`.
* `ProbabilityTheory.torrentActiveSet`, `ProbabilityTheory.torrentEstimate`: active-set and
  parameter-iterate sequences of the `TORRENT` algorithm.

## Main results

* `Matrix.isSymm_subsetGram`, `Matrix.isHermitian_subsetGram`, `Matrix.posSemidef_subsetGram`,
  `Matrix.dotProduct_subsetGram_mulVec`, `Matrix.subsetGram_mono`: symmetry, positive
  semidefiniteness, quadratic-form identity, and monotonicity of subset Gram matrices.
* `Matrix.hasSubsetStrongConvexity_iff_forall_minEigenvalue`,
  `Matrix.hasSubsetStrongSmoothness_iff_forall_maxEigenvalue`: extremal-eigenvalue
  characterizations of SSC and SSS.
* `Matrix.HasSubsetStrongConvexity.posDef_subsetGram`,
  `Matrix.HasSubsetStrongSmoothness.sum_mulVec_sq_le`,
  `Matrix.HasSubsetStrongSmoothness.dotProduct_sum_smul_row_le`,
  `Matrix.seventeen_mul_lt_card_of_ssc_sss`: positive definiteness, sparse forward/dual
  quadratic bounds, and the $17 k < N$ breakdown sparsity bound.
* `ProbabilityTheory.norm_subsetOls_sub_le`,
  `ProbabilityTheory.sqrt_sum_sq_le_of_isSmallestResidualSet`,
  `ProbabilityTheory.sqrt_sum_sq_torrentActiveSet_le`,
  `ProbabilityTheory.sqrt_sum_sq_torrentActiveSet_le_exp`,
  `ProbabilityTheory.norm_torrentEstimate_sub_le_exp_log_four`,
  `ProbabilityTheory.norm_torrentEstimate_sub_le_of_card_scale`,
  `ProbabilityTheory.torrentActiveSet_disjoint_support_of_lt_min`,
  `ProbabilityTheory.torrentEstimate_eq_of_lt_min`: one-step error and residual contraction
  bounds, global geometric convergence, and finite-step exact parameter recovery of `TORRENT`.
* `ProbabilityTheory.torrentActiveSet_smul_design`,
  `ProbabilityTheory.torrentEstimate_smul_design_sub`,
  `ProbabilityTheory.exists_torrent_exact_recovery_witness`,
  `ProbabilityTheory.exists_scaled_design_torrentEstimate_gt`: design-scale equivariance,
  exact-recovery witness, and sharpness of the $\sqrt{\lambda_m}$ denominator.

## References

* K. Bhatia, P. Jain, and P. Kar (2015), *Robust Regression via Hard Thresholding*,
  Advances in Neural Information Processing Systems 28 (NeurIPS), pp. 721–729,
  `arXiv:1506.02428`.
* I. Diakonikolas and D. M. Kane (2023), *Algorithmic High-Dimensional Robust Statistics*,
  Cambridge University Press, `doi:10.1017/9781108943161`.
-/

public section

open scoped Matrix

private lemma exists_subset_card_eq_and_forall_le {ι : Type*} (U : Finset ι) (f : ι → ℝ) :
    ∀ {m : ℕ}, m ≤ U.card → ∃ S ⊆ U, S.card = m ∧ ∀ i ∈ S, ∀ j ∈ U, j ∉ S → f i ≤ f j
  | 0, _ => ⟨∅, Finset.empty_subset U, Finset.card_empty, fun _ hi ↦ False.elim (by simp at hi)⟩
  | m + 1, hm => by
      classical
      obtain ⟨S₀, hS₀U, hS₀card, hS₀le⟩ :=
        exists_subset_card_eq_and_forall_le U f (Nat.le_of_succ_le hm)
      obtain ⟨i₀, hi₀mem, hi₀min⟩ := Finset.exists_min_image (U \ S₀) f
        (Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hS₀U]; omega))
      rw [Finset.mem_sdiff] at hi₀mem
      refine ⟨insert i₀ S₀, Finset.insert_subset_iff.mpr ⟨hi₀mem.1, hS₀U⟩,
        by rw [Finset.card_insert_of_notMem hi₀mem.2, hS₀card], fun i hi j hjU hjS ↦ ?_⟩
      have hjnotS₀ : j ∉ S₀ := fun h ↦ hjS (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hi with rfl | hiS₀
      · exact hi₀min j (Finset.mem_sdiff.mpr ⟨hjU, hjnotS₀⟩)
      · exact hS₀le i hiS₀ j hjU hjnotS₀

private lemma card_mul_sum_le_card_mul_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (hle : ∀ i ∈ s, ∀ j ∈ t, f i ≤ g j) :
    (t.card : ℝ) * (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ j ∈ t, g j := by
  have h1 : (t.card : ℝ) * ∑ i ∈ s, f i = ∑ i ∈ s, ∑ _j ∈ t, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ t, ∑ _i ∈ s, g j = (s.card : ℝ) * ∑ j ∈ t, g j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
  exact h1.trans_le ((Finset.sum_le_sum fun i hi ↦
    Finset.sum_le_sum fun j hj ↦ hle i hi j hj).trans_eq (Finset.sum_comm.trans h2))

private lemma dotProduct_self_nonneg {κ : Type*} [Fintype κ] (v : κ → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa only [dotProduct, sq] using
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ mul_self_nonneg (v j)

private lemma dotProduct_le_sqrt_mul_sqrt {κ : Type*} [Fintype κ] (u z : κ → ℝ) :
    u ⬝ᵥ z ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (z ⬝ᵥ z) := by
  have h1 := Real.sqrt_le_sqrt (by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z :
      (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (dotProduct_self_nonneg u)] at h1
  exact (le_abs_self _).trans h1

private lemma sqrt_sum_add_sq_le {α : Type*} (s : Finset α) (f g : α → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) + Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
    have h := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s f g)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hf] at h
    exact (le_abs_self _).trans h
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) + 2 * (∑ i ∈ s, f i * g i) + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ s) ↦ (by ring : (f i + g i) ^ 2 =
      f i ^ 2 + 2 * (f i * g i) + g i ^ 2)]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  nlinarith [Real.sq_sqrt hf, Real.sq_sqrt hg]

namespace Matrix

/-! ### 1. Subset Gram Matrices, Subset Strong Convexity, and Subset Strong Smoothness -/

section SubsetGram

variable {ι κ : Type*}

/-- Subset Gram matrix $G_S(X) = X_S^{\mathsf{T}} X_S$ over a finite row subset `S : Finset ι`. -/
def subsetGram (X : Matrix ι κ ℝ) (S : Finset ι) : Matrix κ κ ℝ :=
  (X.submatrix (Subtype.val : S → ι) id)ᵀ * X.submatrix (Subtype.val : S → ι) id

theorem subsetGram_def (X : Matrix ι κ ℝ) (S : Finset ι) :
    subsetGram X S =
      (X.submatrix (Subtype.val : S → ι) id)ᵀ * X.submatrix (Subtype.val : S → ι) id := by
  rfl

@[simp, grind =] theorem subsetGram_apply (X : Matrix ι κ ℝ) (S : Finset ι) (j l : κ) :
    subsetGram X S j l = ∑ i ∈ S, X i j * X i l := by
  rw [subsetGram_def, Matrix.mul_apply, Finset.univ_eq_attach]
  exact S.sum_attach fun i ↦ X i j * X i l

/-- Every subset Gram matrix `subsetGram X S` is symmetric. -/
theorem isSymm_subsetGram (X : Matrix ι κ ℝ) (S : Finset ι) : (subsetGram X S).IsSymm := by
  rw [IsSymm, subsetGram_def, transpose_mul, transpose_transpose]

@[simp, grind =] theorem transpose_subsetGram (X : Matrix ι κ ℝ) (S : Finset ι) :
    (subsetGram X S)ᵀ = subsetGram X S := by
  rw [subsetGram_def, transpose_mul, transpose_transpose]

/-- Every subset Gram matrix `subsetGram X S` over `ℝ` is Hermitian. -/
theorem isHermitian_subsetGram (X : Matrix ι κ ℝ) (S : Finset ι) :
    (subsetGram X S).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_subsetGram]

@[simp, grind =] theorem subsetGram_empty (X : Matrix ι κ ℝ) : subsetGram X ∅ = 0 := by
  ext j l
  simp

/-- Over a `Fintype` row index `ι`, `subsetGram X Finset.univ = Xᵀ * X`. -/
@[simp, grind =] theorem subsetGram_univ [Fintype ι] (X : Matrix ι κ ℝ) :
    subsetGram X Finset.univ = Xᵀ * X := by
  ext j l
  rw [subsetGram_apply, Matrix.mul_apply]
  simp only [transpose_apply]

/-- Scaling `X` by `c : ℝ` scales every subset Gram matrix by `c ^ 2`. -/
theorem subsetGram_smul (c : ℝ) (X : Matrix ι κ ℝ) (S : Finset ι) :
    subsetGram (c • X) S = c ^ 2 • subsetGram X S := by
  ext j l
  rw [subsetGram_apply, Matrix.smul_apply, subsetGram_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- Every subset Gram matrix `subsetGram X S` is positive semidefinite. -/
theorem posSemidef_subsetGram (X : Matrix ι κ ℝ) (S : Finset ι) :
    (subsetGram X S).PosSemidef := by
  simpa only [subsetGram_def, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (X.submatrix (Subtype.val : S → ι) id)

end SubsetGram

section SubsetGramQuadratic

variable {ι κ : Type*} [Fintype κ]

/-- Quadratic-form identity $v^{\mathsf{T}} G_S(X) v = \sum_{i \in S} (X v)_i^2$. -/
theorem dotProduct_subsetGram_mulVec (X : Matrix ι κ ℝ) (S : Finset ι) (v : κ → ℝ) :
    v ⬝ᵥ (subsetGram X S *ᵥ v) = ∑ i ∈ S, (X *ᵥ v) i ^ 2 := by
  rw [subsetGram_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hsub : X.submatrix (Subtype.val : S → ι) id *ᵥ v = fun i : S ↦ (X *ᵥ v) i.1 := by
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [hsub, dotProduct, Finset.univ_eq_attach]
  simp_rw [← sq]
  exact S.sum_attach fun i ↦ (X *ᵥ v) i ^ 2

/-- Monotonicity of subset Gram quadratic forms with respect to `S₁ ⊆ S₂`. -/
theorem subsetGram_mono (X : Matrix ι κ ℝ) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (v : κ → ℝ) :
    v ⬝ᵥ (subsetGram X S₁ *ᵥ v) ≤ v ⬝ᵥ (subsetGram X S₂ *ᵥ v) := by
  rw [dotProduct_subsetGram_mulVec, dotProduct_subsetGram_mulVec]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ sq_nonneg _

/-- **Subset Strong Convexity (SSC)** at subset cardinality `m` with parameter `lam`. -/
def HasSubsetStrongConvexity (X : Matrix ι κ ℝ) (m : ℕ) (lam : ℝ) : Prop :=
  ∀ S : Finset ι, S.card = m → ∀ v : κ → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (subsetGram X S *ᵥ v)

theorem hasSubsetStrongConvexity_def (X : Matrix ι κ ℝ) (m : ℕ) (lam : ℝ) :
    HasSubsetStrongConvexity X m lam =
      (∀ S : Finset ι, S.card = m → ∀ v : κ → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (subsetGram X S *ᵥ v)) := by
  rfl

@[simp, grind =] theorem hasSubsetStrongConvexity_iff {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ} :
    HasSubsetStrongConvexity X m lam ↔
      ∀ S : Finset ι, S.card = m → ∀ v : κ → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (subsetGram X S *ᵥ v) := by
  rfl

/-- **Subset Strong Smoothness (SSS)** at subset cardinality `k` with parameter `Lam`. -/
def HasSubsetStrongSmoothness (X : Matrix ι κ ℝ) (k : ℕ) (Lam : ℝ) : Prop :=
  ∀ S : Finset ι, S.card = k → ∀ v : κ → ℝ, v ⬝ᵥ (subsetGram X S *ᵥ v) ≤ Lam * (v ⬝ᵥ v)

theorem hasSubsetStrongSmoothness_def (X : Matrix ι κ ℝ) (k : ℕ) (Lam : ℝ) :
    HasSubsetStrongSmoothness X k Lam =
      (∀ S : Finset ι, S.card = k → ∀ v : κ → ℝ, v ⬝ᵥ (subsetGram X S *ᵥ v) ≤ Lam * (v ⬝ᵥ v)) := by
  rfl

@[simp, grind =] theorem hasSubsetStrongSmoothness_iff {X : Matrix ι κ ℝ} {k : ℕ} {Lam : ℝ} :
    HasSubsetStrongSmoothness X k Lam ↔
      ∀ S : Finset ι, S.card = k → ∀ v : κ → ℝ, v ⬝ᵥ (subsetGram X S *ᵥ v) ≤ Lam * (v ⬝ᵥ v) := by
  rfl

/-- Under SSC at `(m, lam)`, `lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (subsetGram X S *ᵥ v)` whenever `m ≤ S.card`. -/
theorem HasSubsetStrongConvexity.dotProduct_le_subsetGram {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ}
    (hSSC : HasSubsetStrongConvexity X m lam) {S : Finset ι} (hm : m ≤ S.card) (v : κ → ℝ) :
    lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (subsetGram X S *ᵥ v) := by
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hm
  exact (hSSC S₀ hS₀card v).trans (subsetGram_mono X hS₀sub v)

/-- Under SSC at `(m, lam)` (`0 < lam`), `subsetGram X S` is positive definite for `m ≤ S.card`. -/
theorem HasSubsetStrongConvexity.posDef_subsetGram {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ}
    (hSSC : HasSubsetStrongConvexity X m lam) (hlam : 0 < lam) {S : Finset ι} (hm : m ≤ S.card) :
    (subsetGram X S).PosDef := by
  classical
  rw [(posSemidef_subsetGram X S).posDef_iff_isUnit, ← mulVec_injective_iff_isUnit]
  intro u w huw
  suffices hd : u - w = 0 from sub_eq_zero.mp hd
  by_contra hne
  obtain ⟨j, hj0⟩ := Function.ne_iff.mp hne
  have hvpos : 0 < (u - w) ⬝ᵥ (u - w) := (mul_self_pos.mpr hj0).trans_le
    (Finset.single_le_sum (fun l _ ↦ mul_self_nonneg ((u - w) l)) (Finset.mem_univ j))
  have hle := hSSC.dotProduct_le_subsetGram hm (u - w)
  rw [mulVec_sub, huw, sub_self, dotProduct_zero] at hle
  linarith [mul_pos hlam hvpos]

/-- Scaling `X` by `c : ℝ` scales its SSC parameter by `c ^ 2`. -/
theorem HasSubsetStrongConvexity.smul {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ}
    (hSSC : HasSubsetStrongConvexity X m lam) (c : ℝ) :
    HasSubsetStrongConvexity (c • X) m (c ^ 2 * lam) := fun S hS v ↦ by
  rw [subsetGram_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hSSC S hS v) (sq_nonneg c)

/-- Scaling `X` by `c : ℝ` scales its SSS parameter by `c ^ 2`. -/
theorem HasSubsetStrongSmoothness.smul {X : Matrix ι κ ℝ} {k : ℕ} {Lam : ℝ}
    (hSSS : HasSubsetStrongSmoothness X k Lam) (c : ℝ) :
    HasSubsetStrongSmoothness (c • X) k (c ^ 2 * Lam) := fun S hS v ↦ by
  rw [subsetGram_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hSSS S hS v) (sq_nonneg c)

end SubsetGramQuadratic

section EigenvalueBridges

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma eigenvectorBasis_dotProduct_eq {A : Matrix κ κ ℝ} (hA : A.IsHermitian) (j : κ) :
    (hA.eigenvectorBasis j).ofLp ⬝ᵥ (hA.eigenvectorBasis j).ofLp = 1 ∧
      (hA.eigenvectorBasis j).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis j).ofLp) = hA.eigenvalues j := by
  set u := hA.eigenvectorBasis j
  have hu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [← hsq, hA.eigenvectorBasis.norm_eq_one j, one_pow]
  exact ⟨hu, by rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hu, mul_one]⟩

variable [Nonempty κ]

/-- On nonempty `κ`, SSC at `(m, lam)` holds iff every `m`-row `minEigenvalue` is at least `lam`. -/
theorem hasSubsetStrongConvexity_iff_forall_minEigenvalue (X : Matrix ι κ ℝ) (m : ℕ) (lam : ℝ) :
    HasSubsetStrongConvexity X m lam ↔
      ∀ S : Finset ι, S.card = m → lam ≤ (isHermitian_subsetGram X S).minEigenvalue := by
  refine ⟨fun hSSC S hS ↦ ?_, fun hEig S hS v ↦ ?_⟩
  · obtain ⟨j, hj⟩ := (isHermitian_subsetGram X S).isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨hu1, hu2⟩ := eigenvectorBasis_dotProduct_eq (isHermitian_subsetGram X S) j
    have hle := hSSC S hS ((isHermitian_subsetGram X S).eigenvectorBasis j).ofLp
    rwa [hu1, mul_one, hu2, hj] at hle
  · exact (mul_le_mul_of_nonneg_right (hEig S hS) (dotProduct_self_nonneg v)).trans
      ((isHermitian_subsetGram X S).minEigenvalue_mul_dotProduct_le v)

/-- On nonempty `κ`, SSS at `(k, Lam)` holds iff every `k`-row `maxEigenvalue` is at most `Lam`. -/
theorem hasSubsetStrongSmoothness_iff_forall_maxEigenvalue (X : Matrix ι κ ℝ) (k : ℕ) (Lam : ℝ) :
    HasSubsetStrongSmoothness X k Lam ↔
      ∀ S : Finset ι, S.card = k → (isHermitian_subsetGram X S).maxEigenvalue ≤ Lam := by
  refine ⟨fun hSSS S hS ↦ ?_, fun hEig S hS v ↦ ?_⟩
  · obtain ⟨j, hj⟩ := (isHermitian_subsetGram X S).isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨hu1, hu2⟩ := eigenvectorBasis_dotProduct_eq (isHermitian_subsetGram X S) j
    have hle := hSSS S hS ((isHermitian_subsetGram X S).eigenvectorBasis j).ofLp
    rwa [hu1, mul_one, hu2, hj] at hle
  · exact ((isHermitian_subsetGram X S).dotProduct_le_maxEigenvalue_mul v).trans
      (mul_le_mul_of_nonneg_right (hEig S hS) (dotProduct_self_nonneg v))

end EigenvalueBridges

section SparseBoundsAndBreakdown

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Under SSS at `(k, Lam)` with `k ≤ Fintype.card ι`, `∑ i ∈ J, (X *ᵥ v) i ^ 2 ≤ Lam * (v ⬝ᵥ v)`
whenever `J.card ≤ k`. -/
theorem HasSubsetStrongSmoothness.sum_mulVec_sq_le {X : Matrix ι κ ℝ} {k : ℕ} {Lam : ℝ}
    (hSSS : HasSubsetStrongSmoothness X k Lam) {J : Finset ι} (hJ : J.card ≤ k)
    (hk : k ≤ Fintype.card ι) (v : κ → ℝ) : ∑ i ∈ J, (X *ᵥ v) i ^ 2 ≤ Lam * (v ⬝ᵥ v) := by
  obtain ⟨W, hJW, -, hWk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ J) hJ
    (by simpa only [Finset.card_univ] using hk)
  rw [← dotProduct_subsetGram_mulVec]
  exact (subsetGram_mono X hJW v).trans (hSSS W hWk v)

/-- Dual sparse row-combination bound `(∑ i ∈ J, u i • X i) ⬝ᵥ (∑ i ∈ J, u i • X i) ≤ Lam * ∑ u_i^2`
under SSS at `(k, Lam)` with `0 ≤ Lam`, `J.card ≤ k`, and `k ≤ Fintype.card ι`. -/
theorem HasSubsetStrongSmoothness.dotProduct_sum_smul_row_le {X : Matrix ι κ ℝ} {k : ℕ} {Lam : ℝ}
    (hSSS : HasSubsetStrongSmoothness X k Lam) (hLam : 0 ≤ Lam) {J : Finset ι} (hJ : J.card ≤ k)
    (hk : k ≤ Fintype.card ι) (u : ι → ℝ) :
    (∑ i ∈ J, u i • X i) ⬝ᵥ (∑ i ∈ J, u i • X i) ≤ Lam * ∑ i ∈ J, u i ^ 2 := by
  set w : κ → ℝ := ∑ i ∈ J, u i • X i
  have hw_eq : w ⬝ᵥ w = ∑ i ∈ J, u i * (X *ᵥ w) i := by
    calc w ⬝ᵥ w = ∑ j : κ, (∑ i ∈ J, u i * X i j) * w j := by
            simp only [dotProduct, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : κ, ∑ i ∈ J, u i * (X i j * w j) := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i ∈ J, u i * ∑ j : κ, X i j * w j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ J, u i * (X *ᵥ w) i := rfl
  have hu_nonneg : 0 ≤ ∑ i ∈ J, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (w ⬝ᵥ w) ^ 2 ≤ (Lam * ∑ i ∈ J, u i ^ 2) * (w ⬝ᵥ w) := by
    calc (w ⬝ᵥ w) ^ 2 = (∑ i ∈ J, u i * (X *ᵥ w) i) ^ 2 := by rw [hw_eq]
      _ ≤ (∑ i ∈ J, u i ^ 2) * ∑ i ∈ J, (X *ᵥ w) i ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq J u (X *ᵥ w)
      _ ≤ (∑ i ∈ J, u i ^ 2) * (Lam * (w ⬝ᵥ w)) :=
          mul_le_mul_of_nonneg_left (hSSS.sum_mulVec_sq_le hJ hk w) hu_nonneg
      _ = (Lam * ∑ i ∈ J, u i ^ 2) * (w ⬝ᵥ w) := by ring
  rcases (dotProduct_self_nonneg w).eq_or_lt with hw0 | hwpos
  · rw [← hw0]
    exact mul_nonneg hLam hu_nonneg
  · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hwpos

/-- **Breakdown sparsity bound**: if `[Nonempty κ]`, `0 < m`, `m + k = Fintype.card ι`, `0 < lam`,
`0 ≤ Lam`, SSC at `(m, lam)`, SSS at `(k, Lam)`, and `4 * √Lam / √lam < 1`, then
`17 * k < Fintype.card ι`. -/
theorem seventeen_mul_lt_card_of_ssc_sss [Nonempty κ] {X : Matrix ι κ ℝ} {m k : ℕ} {lam Lam : ℝ}
    (hm : 0 < m) (hmk : m + k = Fintype.card ι) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hSSC : HasSubsetStrongConvexity X m lam) (hSSS : HasSubsetStrongSmoothness X k Lam)
    (hη : 4 * Real.sqrt Lam / Real.sqrt lam < 1) : 17 * k < Fintype.card ι := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  classical
  -- Step 1: Fix a nonzero vector `v = 1` and partition `ι` into `m` smallest rows `S` and `T`.
  let v : κ → ℝ := fun _ ↦ 1
  let f : ι → ℝ := fun i ↦ (X *ᵥ v) i ^ 2
  have hvpos : 0 < v ⬝ᵥ v := by
    rw [show v ⬝ᵥ v = Fintype.card κ by simp [v, dotProduct]]
    exact_mod_cast Fintype.card_pos (α := κ)
  obtain ⟨S, -, hScard, hSle⟩ := exists_subset_card_eq_and_forall_le (m := m) Finset.univ f
    (by rw [Finset.card_univ]; omega)
  set T : Finset ι := Finset.univ \ S
  have hTcard : T.card = k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
    omega
  -- Step 2: Compare SSC on `S` against SSS on `T` to obtain `k * lam ≤ m * Lam`.
  have hcross : (k : ℝ) * (∑ i ∈ S, f i) ≤ (m : ℝ) * ∑ j ∈ T, f j := by
    simpa only [hTcard, hScard] using card_mul_sum_le_card_mul_sum S T f f
      fun i hi j hj ↦ hSle i hi j (Finset.mem_univ j) (Finset.mem_sdiff.mp hj).2
  have hS_lb : lam * (v ⬝ᵥ v) ≤ ∑ i ∈ S, f i := by
    simpa only [dotProduct_subsetGram_mulVec, f] using hSSC S hScard v
  have hT_ub : ∑ j ∈ T, f j ≤ Lam * (v ⬝ᵥ v) := by
    simpa only [dotProduct_subsetGram_mulVec, f] using hSSS T hTcard v
  have hklam : (k : ℝ) * lam ≤ (m : ℝ) * Lam := le_of_mul_le_mul_right (by
    calc (k : ℝ) * lam * (v ⬝ᵥ v) = (k : ℝ) * (lam * (v ⬝ᵥ v)) := by ring
      _ ≤ (k : ℝ) * ∑ i ∈ S, f i := mul_le_mul_of_nonneg_left hS_lb (Nat.cast_nonneg k)
      _ ≤ (m : ℝ) * ∑ j ∈ T, f j := hcross
      _ ≤ (m : ℝ) * (Lam * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hT_ub (Nat.cast_nonneg m)
      _ = (m : ℝ) * Lam * (v ⬝ᵥ v) := by ring) hvpos
  -- Step 3: Combine `16 * Lam < lam` from `hη` with `k * lam ≤ m * Lam`.
  have h16 : 16 * Lam < lam := by
    have hsq_lt := pow_lt_pow_left₀ ((div_lt_one (Real.sqrt_pos.mpr hlam)).mp hη)
      (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hLam, Real.sq_sqrt hlam.le] at hsq_lt
    linarith
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hLam_pos : 0 < Lam := by
    rcases hLam.eq_or_lt with rfl | hpos
    · exfalso
      linarith [mul_pos hk_real hlam]
    · exact hpos
  have hmul : 16 * (k : ℝ) * Lam < (m : ℝ) * Lam :=
    (by ring_nf : 16 * (k : ℝ) * Lam = (k : ℝ) * (16 * Lam)).trans_lt
      ((mul_lt_mul_of_pos_left h16 hk_real).trans_le hklam)
  have h16k_nat : 16 * k < m := by
    exact_mod_cast (lt_of_mul_lt_mul_right hmul hLam_pos.le : 16 * (k : ℝ) < (m : ℝ))
  omega

end SparseBoundsAndBreakdown

end Matrix

namespace ProbabilityTheory

/-! ### 2. Smallest-Residual Hard Thresholding, Subset OLS, and TORRENT -/

section SmallestResidual

/-- `S : Finset ι` is a smallest-`m`-residual set for `r` if `S.card = m` and `|r i| ≤ |r j|` for
all `i ∈ S` and `j ∉ S`. -/
def IsSmallestResidualSet {ι : Type*} (r : ι → ℝ) (m : ℕ) (S : Finset ι) : Prop :=
  S.card = m ∧ ∀ i ∈ S, ∀ j ∉ S, |r i| ≤ |r j|

theorem isSmallestResidualSet_def {ι : Type*} (r : ι → ℝ) (m : ℕ) (S : Finset ι) :
    IsSmallestResidualSet r m S = (S.card = m ∧ ∀ i ∈ S, ∀ j ∉ S, |r i| ≤ |r j|) := by
  rfl

@[simp, grind =] theorem isSmallestResidualSet_iff {ι : Type*} {r : ι → ℝ} {m : ℕ} {S : Finset ι} :
    IsSmallestResidualSet r m S ↔ S.card = m ∧ ∀ i ∈ S, ∀ j ∉ S, |r i| ≤ |r j| := by
  rfl

private lemma exists_isSmallestResidualSet {ι : Type*} [Fintype ι] (r : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) : ∃ S : Finset ι, IsSmallestResidualSet r m S := by
  obtain ⟨S, -, hScard, hSle⟩ := exists_subset_card_eq_and_forall_le Finset.univ (fun i ↦ |r i|)
    (by simpa only [Finset.card_univ] using hm)
  exact ⟨S, hScard, fun i hi j hj ↦ hSle i hi j (Finset.mem_univ j) hj⟩

/-- Canonical hard-thresholding selector choosing `m` indices of smallest `|r i|` when
`m ≤ Fintype.card ι` (and returning `Finset.univ` otherwise). -/
noncomputable def smallestResidualSet {ι : Type*} [Fintype ι] (r : ι → ℝ) (m : ℕ) : Finset ι :=
  if hm : m ≤ Fintype.card ι then (exists_isSmallestResidualSet r hm).choose else Finset.univ

/-- Whenever `m ≤ Fintype.card ι`, `smallestResidualSet r m` satisfies `IsSmallestResidualSet`. -/
theorem isSmallestResidualSet_smallestResidualSet {ι : Type*} [Fintype ι] (r : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) : IsSmallestResidualSet r m (smallestResidualSet r m) := by
  unfold smallestResidualSet
  split_ifs
  exact (exists_isSmallestResidualSet r hm).choose_spec

/-- Whenever `m ≤ Fintype.card ι`, `smallestResidualSet r m` has cardinality `m`. -/
theorem card_smallestResidualSet {ι : Type*} [Fintype ι] (r : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) : (smallestResidualSet r m).card = m :=
  (isSmallestResidualSet_smallestResidualSet r hm).1

@[simp, grind =] theorem smallestResidualSet_zero {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    smallestResidualSet r 0 = ∅ :=
  Finset.card_eq_zero.mp (card_smallestResidualSet r (Nat.zero_le _))

end SmallestResidual

section SubsetOlsAndTorrent

private lemma sum_mulVec_smul_row_eq {ι κ : Type*} [Fintype κ] (X : Matrix ι κ ℝ) (S : Finset ι)
    (w : κ → ℝ) : ∑ i ∈ S, (X *ᵥ w) i • X i = Matrix.subsetGram X S *ᵥ w := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.subsetGram_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Subset ordinary least-squares estimator `(Matrix.subsetGram X S)⁻¹ *ᵥ ∑ i ∈ S, y i • X i`. -/
noncomputable def subsetOls (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Finset ι) : κ → ℝ :=
  (Matrix.subsetGram X S)⁻¹ *ᵥ ∑ i ∈ S, y i • X i

theorem subsetOls_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Finset ι) :
    subsetOls X y S = (Matrix.subsetGram X S)⁻¹ *ᵥ ∑ i ∈ S, y i • X i := by
  rfl

@[simp, grind =] theorem subsetOls_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (S : Finset ι) (j : κ) :
    subsetOls X y S j = ((Matrix.subsetGram X S)⁻¹ *ᵥ ∑ i ∈ S, y i • X i) j := by
  rfl

/-- Exact noiseless parameter recovery of `subsetOls` when `Matrix.subsetGram X S` is
positive definite. -/
theorem subsetOls_mulVec_of_posDef {X : Matrix ι κ ℝ} {S : Finset ι}
    (hPD : (Matrix.subsetGram X S).PosDef) (w : κ → ℝ) : subsetOls X (X *ᵥ w) S = w := by
  have hdet : IsUnit (Matrix.subsetGram X S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  rw [subsetOls_def, sum_mulVec_smul_row_eq, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Linear error decomposition
`subsetOls X (X *ᵥ w + b) S - w = (Matrix.subsetGram X S)⁻¹ *ᵥ ∑_S b_i X_i` when
`Matrix.subsetGram X S` is positive definite. -/
theorem subsetOls_mulVec_add_sub {X : Matrix ι κ ℝ} {S : Finset ι}
    (hPD : (Matrix.subsetGram X S).PosDef) (w : κ → ℝ) (b : ι → ℝ) :
    subsetOls X (X *ᵥ w + b) S - w = (Matrix.subsetGram X S)⁻¹ *ᵥ ∑ i ∈ S, b i • X i := by
  have hsplit : ∑ i ∈ S, ((X *ᵥ w + b) i) • X i =
      (∑ i ∈ S, (X *ᵥ w) i • X i) + ∑ i ∈ S, b i • X i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_smul ((X *ᵥ w) i) (b i) (X i)
  rw [subsetOls_def, hsplit, Matrix.mulVec_add, ← subsetOls_def,
    subsetOls_mulVec_of_posDef hPD, add_sub_cancel_left]

variable [Fintype ι]

/-- Active-set sequence $(S_t)_{t \ge 0}$ of the `TORRENT` hard-thresholding algorithm. -/
noncomputable def torrentActiveSet (X : Matrix ι κ ℝ) (y : ι → ℝ) (m : ℕ) : ℕ → Finset ι
  | 0 => Finset.univ
  | t + 1 => smallestResidualSet (y - X *ᵥ subsetOls X y (torrentActiveSet X y m t)) m

theorem torrentActiveSet_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (m t : ℕ) :
    torrentActiveSet X y m t = match t with
      | 0 => Finset.univ
      | s + 1 => smallestResidualSet (y - X *ᵥ subsetOls X y (torrentActiveSet X y m s)) m := by
  cases t <;> rfl

@[simp, grind =] theorem torrentActiveSet_zero (X : Matrix ι κ ℝ) (y : ι → ℝ) (m : ℕ) :
    torrentActiveSet X y m 0 = Finset.univ := by
  rfl

@[simp, grind =] theorem torrentActiveSet_succ (X : Matrix ι κ ℝ) (y : ι → ℝ) (m t : ℕ) :
    torrentActiveSet X y m (t + 1) =
      smallestResidualSet (y - X *ᵥ subsetOls X y (torrentActiveSet X y m t)) m := by
  rfl

/-- Parameter iterate sequence $(w^t)_{t \ge 0}$ of the `TORRENT` algorithm. -/
noncomputable def torrentEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (m t : ℕ) : κ → ℝ :=
  subsetOls X y (torrentActiveSet X y m t)

theorem torrentEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (m t : ℕ) :
    torrentEstimate X y m t = subsetOls X y (torrentActiveSet X y m t) := by
  rfl

@[simp, grind =] theorem torrentEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (m t : ℕ) (j : κ) :
    torrentEstimate X y m t j = subsetOls X y (torrentActiveSet X y m t) j := by
  rfl

/-- Every positive `TORRENT` step produces an active set of cardinality `m` (`m ≤ card ι`). -/
theorem card_torrentActiveSet_succ (X : Matrix ι κ ℝ) (y : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) (t : ℕ) :
    (torrentActiveSet X y m (t + 1)).card = m := card_smallestResidualSet _ hm

/-- For every `t : ℕ`, `m ≤ (torrentActiveSet X y m t).card` when `m ≤ Fintype.card ι`. -/
theorem le_card_torrentActiveSet (X : Matrix ι κ ℝ) (y : ι → ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) : ∀ t : ℕ, m ≤ (torrentActiveSet X y m t).card
  | 0 => by simpa only [torrentActiveSet_zero, Finset.card_univ] using hm
  | t + 1 => (card_torrentActiveSet_succ X y hm t).ge

end SubsetOlsAndTorrent

/-! ### 3. Contraction, Geometric Convergence, and Finite-Step Exact Recovery -/

section TorrentConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma norm_inv_mulVec_le_div {A : Matrix κ κ ℝ} {lam : ℝ} (hPD : A.PosDef) (hlam : 0 < lam)
    (hcoer : ∀ u : κ → ℝ, lam * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) (z : κ → ℝ) :
    Real.sqrt ((A⁻¹ *ᵥ z) ⬝ᵥ (A⁻¹ *ᵥ z)) ≤ Real.sqrt (z ⬝ᵥ z) / lam := by
  set u : κ → ℝ := A⁻¹ *ᵥ z
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hPD.isUnit
  have hAu : A *ᵥ u = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have h1 : lam * (Real.sqrt (u ⬝ᵥ u)) ^ 2 ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (z ⬝ᵥ z) := by
    rw [Real.sq_sqrt (dotProduct_self_nonneg u)]
    exact (hcoer u).trans (hAu ▸ dotProduct_le_sqrt_mul_sqrt u z)
  rcases (Real.sqrt_nonneg (u ⬝ᵥ u)).eq_or_lt with hu0 | hupos
  · rw [← hu0]
    positivity
  · exact (le_div_iff₀' hlam).mpr (le_of_mul_le_mul_right
      (by simpa only [sq, mul_assoc, mul_comm (Real.sqrt (u ⬝ᵥ u))] using h1) hupos)

private lemma two_mul_div_le_eta_and_quarter {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hη : 4 * Real.sqrt Lam / Real.sqrt lam < 1) :
    2 * Lam / lam ≤ 4 * Real.sqrt Lam / Real.sqrt lam ∧ 2 * Lam / lam ≤ 1 / 4 := by
  set ρ : ℝ := Real.sqrt Lam / Real.sqrt lam
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 / 4 := by
    have h4 : 4 * ρ < 1 := by simpa only [ρ, mul_div_assoc] using hη
    linarith
  have hconv : 2 * Lam / lam = 2 * ρ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hLam, Real.sq_sqrt hlam.le]
    ring
  refine ⟨?_, ?_⟩
  · rw [hconv, show 4 * Real.sqrt Lam / Real.sqrt lam = 4 * ρ by rw [mul_div_assoc]]
    nlinarith
  · rw [hconv]
    nlinarith

section SharedModel

variable {X : Matrix ι κ ℝ} {y : ι → ℝ} {wStar : κ → ℝ} {b : ι → ℝ} {m k : ℕ} {lam Lam : ℝ}
  (hy : y = X *ᵥ wStar + b) (hb : (Finset.univ.filter fun i ↦ b i ≠ 0).card ≤ k)
  (hmk : m + k ≤ Fintype.card ι) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
  (hSSC : Matrix.HasSubsetStrongConvexity X m lam)
  (hSSS : Matrix.HasSubsetStrongSmoothness X k Lam)
include hy hb hmk hlam hLam hSSC hSSS

/-- **One-step subset OLS error bound**: for `m ≤ S.card`,
`‖subsetOls X y S - wStar‖_2 ≤ (√Lam / lam) * √(∑ i ∈ S, b i ^ 2)`. -/
theorem norm_subsetOls_sub_le {S : Finset ι} (hm : m ≤ S.card) :
    Real.sqrt ((subsetOls X y S - wStar) ⬝ᵥ (subsetOls X y S - wStar)) ≤
      (Real.sqrt Lam / lam) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  classical
  have hPD := hSSC.posDef_subsetGram hlam hm
  rw [hy, subsetOls_mulVec_add_sub hPD]
  set J : Finset ι := S.filter fun i ↦ b i ≠ 0
  have hJcard : J.card ≤ k :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans hb
  have hk : k ≤ Fintype.card ι := le_trans (Nat.le_add_left k m) hmk
  have hsum_eq : ∑ i ∈ S, b i • X i = ∑ i ∈ J, b i • X i :=
    (Finset.sum_subset (Finset.filter_subset _ S) fun i hiS hinotJ ↦ by
      rw [show b i = 0 by simpa [J, hiS] using hinotJ, zero_smul]).symm
  have hsq_eq : ∑ i ∈ J, b i ^ 2 = ∑ i ∈ S, b i ^ 2 :=
    Finset.sum_subset (Finset.filter_subset _ S) fun i hiS hinotJ ↦ by
      rw [show b i = 0 by simpa [J, hiS] using hinotJ, sq, mul_zero]
  rw [hsum_eq]
  have hinv := norm_inv_mulVec_le_div hPD hlam (hSSC.dotProduct_le_subsetGram hm)
    (∑ i ∈ J, b i • X i)
  have hrow := Real.sqrt_le_sqrt (hSSS.dotProduct_sum_smul_row_le hLam hJcard hk b)
  rw [Real.sqrt_mul hLam, hsq_eq] at hrow
  exact hinv.trans ((div_le_div_of_nonneg_right hrow hlam.le).trans_eq (by ring))

/-- **One-step active-residual contraction**: if `m ≤ S.card` and `S'` is a smallest-`m`-residual
set for `y - X *ᵥ subsetOls X y S`, then `√(∑_S' b_i^2) ≤ (2 * Lam / lam) * √(∑_S b_i^2)`. -/
theorem sqrt_sum_sq_le_of_isSmallestResidualSet {S S' : Finset ι} (hm : m ≤ S.card)
    (hS' : IsSmallestResidualSet (y - X *ᵥ subsetOls X y S) m S') :
    Real.sqrt (∑ i ∈ S', b i ^ 2) ≤ (2 * Lam / lam) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  classical
  -- Step 1: Rewrite residuals `r = b - X u` and extend `S' ∩ G` to a clean `m`-set `Sc ⊆ G`.
  set u : κ → ℝ := subsetOls X y S - wStar
  set r : ι → ℝ := y - X *ᵥ subsetOls X y S
  have hr_eq : ∀ i : ι, r i = b i - (X *ᵥ u) i := fun i ↦ by
    simp only [r, u, hy, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  set K : Finset ι := Finset.univ.filter fun i ↦ b i ≠ 0
  set G : Finset ι := Finset.univ \ K
  have hGcard : m ≤ G.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]
    have : K.card ≤ k := hb
    omega
  obtain ⟨Sc, hS'G_Sc, hSc_G, hSc_card⟩ := Finset.exists_subsuperset_card_eq
    Finset.inter_subset_right ((Finset.card_le_card Finset.inter_subset_left).trans hS'.1.le) hGcard
  have hAB_card : (S' \ Sc).card = (Sc \ S').card := by
    have h1 := Finset.card_sdiff_add_card_inter S' Sc
    have h2 := Finset.card_sdiff_add_card_inter Sc S'
    rw [Finset.inter_comm] at h2
    have h3 : S'.card = Sc.card := hS'.1.trans hSc_card.symm
    omega
  -- Step 2: Partition into `A = S' \ Sc` (corrupted) and `B = Sc \ S'` (clean).
  set A : Finset ι := S' \ Sc
  set B : Finset ι := Sc \ S'
  have hb_zero_of_mem_G : ∀ i ∈ G, b i = 0 := fun i hi ↦ by
    have hnot : i ∉ K := (Finset.mem_sdiff.mp hi).2
    simpa [K] using hnot
  have hAcard : A.card ≤ k := (Finset.card_le_card (s := A) (t := K) fun i hi ↦ by
    obtain ⟨hiS', hinotSc⟩ := Finset.mem_sdiff.mp hi
    by_contra hinotK
    exact hinotSc (hS'G_Sc (Finset.mem_inter.mpr
      ⟨hiS', Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hinotK⟩⟩))).trans hb
  have hBcard : B.card ≤ k := hAB_card ▸ hAcard
  have hk : k ≤ Fintype.card ι := le_trans (Nat.le_add_left k m) hmk
  have hb_S'_eq_A : ∑ i ∈ S', b i ^ 2 = ∑ i ∈ A, b i ^ 2 :=
    (Finset.sum_subset Finset.sdiff_subset fun i hiS' hinotA ↦ by
      have hiSc : i ∈ Sc := by
        by_contra h
        exact hinotA (Finset.mem_sdiff.mpr ⟨hiS', h⟩)
      rw [hb_zero_of_mem_G i (hSc_G hiSc), sq, mul_zero]).symm
  -- Step 3: Compare residuals on `A` and `B` using the smallest-residual property `hS'`.
  have hrA_le_rB : ∑ i ∈ A, r i ^ 2 ≤ ∑ j ∈ B, r j ^ 2 := by
    rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
    · rw [Finset.card_eq_zero.mp hA0, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hApos)
      have hc := card_mul_sum_le_card_mul_sum A B (fun i ↦ r i ^ 2) (fun j ↦ r j ^ 2)
        fun i hi j hj ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (hS'.2 i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2) 2
      rwa [show B.card = A.card from hAB_card.symm] at hc
  have hrB_eq : ∑ j ∈ B, r j ^ 2 = ∑ j ∈ B, (X *ᵥ u) j ^ 2 := Finset.sum_congr rfl fun j hj ↦ by
    rw [hr_eq j, hb_zero_of_mem_G j (hSc_G (Finset.mem_sdiff.mp hj).1)]
    ring
  -- Step 4: Bound `‖b_A‖_2 ≤ ‖r_A‖_2 + ‖(X u)_A‖_2 ≤ 2 √Lam ‖u‖_2` via OLS error bound.
  have hbA_tri : Real.sqrt (∑ i ∈ A, b i ^ 2) ≤
      Real.sqrt (∑ i ∈ A, r i ^ 2) + Real.sqrt (∑ i ∈ A, (X *ᵥ u) i ^ 2) := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ A) ↦ (by rw [hr_eq i]; ring :
      b i ^ 2 = (r i + (X *ᵥ u) i) ^ 2)]
    exact sqrt_sum_add_sq_le A r (X *ᵥ u)
  have h1 : Real.sqrt (∑ i ∈ A, r i ^ 2) ≤ Real.sqrt Lam * Real.sqrt (u ⬝ᵥ u) := by
    rw [← Real.sqrt_mul hLam]
    exact Real.sqrt_le_sqrt ((hrA_le_rB.trans_eq hrB_eq).trans (hSSS.sum_mulVec_sq_le hBcard hk u))
  have h2 : Real.sqrt (∑ i ∈ A, (X *ᵥ u) i ^ 2) ≤ Real.sqrt Lam * Real.sqrt (u ⬝ᵥ u) := by
    rw [← Real.sqrt_mul hLam]
    exact Real.sqrt_le_sqrt (hSSS.sum_mulVec_sq_le hAcard hk u)
  have hu_bound := norm_subsetOls_sub_le hy hb hmk hlam hLam hSSC hSSS hm
  rw [hb_S'_eq_A]
  exact ((by linarith : Real.sqrt (∑ i ∈ A, b i ^ 2) ≤ 2 * Real.sqrt Lam * Real.sqrt (u ⬝ᵥ u)).trans
    (mul_le_mul_of_nonneg_left hu_bound (by positivity))).trans_eq
      (by rw [show 2 * Real.sqrt Lam * ((Real.sqrt Lam / lam) * Real.sqrt (∑ i ∈ S, b i ^ 2)) =
            (2 * (Real.sqrt Lam ^ 2) / lam) * Real.sqrt (∑ i ∈ S, b i ^ 2) by ring,
          Real.sq_sqrt hLam])

private lemma sqrt_sum_sq_torrentActiveSet_le_pow_two_mul_div :
    ∀ t : ℕ, Real.sqrt (∑ i ∈ torrentActiveSet X y m t, b i ^ 2) ≤
      (2 * Lam / lam) ^ t * Real.sqrt (b ⬝ᵥ b)
  | 0 => by
      have heq : ∑ i ∈ (Finset.univ : Finset ι), b i ^ 2 = b ⬝ᵥ b := by simp [dotProduct, sq]
      simp only [torrentActiveSet_zero, pow_zero, one_mul, heq, le_rfl]
  | t + 1 => by
      have hm_univ : m ≤ Fintype.card ι := le_trans (Nat.le_add_right m k) hmk
      have hS' := isSmallestResidualSet_smallestResidualSet
        (y - X *ᵥ subsetOls X y (torrentActiveSet X y m t)) hm_univ
      have hstep := sqrt_sum_sq_le_of_isSmallestResidualSet hy hb hmk hlam hLam hSSC hSSS
        (le_card_torrentActiveSet X y hm_univ t) hS'
      exact hstep.trans ((mul_le_mul_of_nonneg_left
        (sqrt_sum_sq_torrentActiveSet_le_pow_two_mul_div t) (by positivity)).trans_eq
          (by rw [pow_succ', mul_assoc]))

section UnderContraction

variable (hη : 4 * Real.sqrt Lam / Real.sqrt lam < 1)
include hη

/-- **Geometric corruption decay across `TORRENT` active sets** (`4 * √Lam / √lam < 1`). -/
theorem sqrt_sum_sq_torrentActiveSet_le (t : ℕ) :
    Real.sqrt (∑ i ∈ torrentActiveSet X y m t, b i ^ 2) ≤
      (4 * Real.sqrt Lam / Real.sqrt lam) ^ t * Real.sqrt (b ⬝ᵥ b) := by
  have hpow := pow_le_pow_left₀ (by positivity) (two_mul_div_le_eta_and_quarter hlam hLam hη).1 t
  exact (sqrt_sum_sq_torrentActiveSet_le_pow_two_mul_div hy hb hmk hlam hLam hSSC hSSS t).trans
    (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))

/-- **Exponential corruption bound across `TORRENT` active sets**. -/
theorem sqrt_sum_sq_torrentActiveSet_le_exp (t : ℕ) :
    Real.sqrt (∑ i ∈ torrentActiveSet X y m t, b i ^ 2) ≤
      Real.exp (-(1 - 4 * Real.sqrt Lam / Real.sqrt lam) * t) * Real.sqrt (b ⬝ᵥ b) := by
  set η : ℝ := 4 * Real.sqrt Lam / Real.sqrt lam
  have hη_exp : η ≤ Real.exp (-(1 - η)) := by linarith [Real.add_one_le_exp (-(1 - η))]
  have hpow : η ^ t ≤ Real.exp (-(1 - η) * t) :=
    (pow_le_pow_left₀ (by positivity) hη_exp t).trans_eq
      ((Real.exp_nat_mul (-(1 - η)) t).symm.trans (by rw [mul_comm]))
  exact (sqrt_sum_sq_torrentActiveSet_le hy hb hmk hlam hLam hSSC hSSS hη t).trans
    (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _))

/-- **Global geometric parameter convergence of `TORRENT`**: under `4 * √Lam / √lam < 1`,
`‖w^t - wStar‖_2 ≤ exp(-(log 4) * t) * (√(b ⬝ᵥ b) / √lam)` for all `t : ℕ`. -/
theorem norm_torrentEstimate_sub_le_exp_log_four (t : ℕ) :
    Real.sqrt ((torrentEstimate X y m t - wStar) ⬝ᵥ (torrentEstimate X y m t - wStar)) ≤
      Real.exp (-(Real.log 4) * t) * (Real.sqrt (b ⬝ᵥ b) / Real.sqrt lam) := by
  have hm_t := le_card_torrentActiveSet X y (le_trans (Nat.le_add_right m k) hmk) t
  have hols := norm_subsetOls_sub_le hy hb hmk hlam hLam hSSC hSSS hm_t
  have hres := sqrt_sum_sq_torrentActiveSet_le_pow_two_mul_div hy hb hmk hlam hLam hSSC hSSS t
  have hq := pow_le_pow_left₀ (by positivity) (two_mul_div_le_eta_and_quarter hlam hLam hη).2 t
  have hexp : (1 / 4 : ℝ) ^ t = Real.exp (-(Real.log 4) * t) := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul, mul_comm]
  have hfactor : Real.sqrt Lam / lam ≤ 1 / Real.sqrt lam := by
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hlt : Real.sqrt Lam < Real.sqrt lam := by
      linarith [(div_lt_one hsqrt_pos).mp hη, Real.sqrt_nonneg Lam]
    conv_lhs => rw [← Real.mul_self_sqrt hlam.le, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hsqrt_pos).mpr hlt.le) hsqrt_pos.le
  exact hols.trans ((mul_le_mul hfactor
    (hres.trans (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (by rw [hexp]; ring))

/-- **Sample-size normalized parameter convergence** when `0 < μ₀` and `μ₀ * card ι ≤ lam`. -/
theorem norm_torrentEstimate_sub_le_of_card_scale {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hμ : μ₀ * Fintype.card ι ≤ lam) (t : ℕ) :
    Real.sqrt ((torrentEstimate X y m t - wStar) ⬝ᵥ (torrentEstimate X y m t - wStar)) ≤
      Real.exp (-(Real.log 4) * t) * (Real.sqrt (b ⬝ᵥ b) / Real.sqrt (μ₀ * Fintype.card ι)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Subsingleton.elim (torrentEstimate X y m t - wStar) 0, dotProduct_zero, Real.sqrt_zero]
    positivity
  · have hcard_pos : 0 < Fintype.card ι := by
      by_contra h0
      have hm0 : m = 0 := by
        have := Nat.eq_zero_of_not_pos h0
        omega
      have h1 := hSSC ∅ (by simp [hm0]) (fun _ ↦ 1)
      simp only [Matrix.subsetGram_empty, Matrix.zero_mulVec, dotProduct_zero] at h1
      rw [show ((fun _ : κ ↦ (1 : ℝ)) ⬝ᵥ fun _ : κ ↦ (1 : ℝ)) = Fintype.card κ by
        simp [dotProduct]] at h1
      linarith [mul_pos hlam (Nat.cast_pos.mpr (Fintype.card_pos (α := κ)))]
    have hdiv := div_le_div_of_nonneg_left (Real.sqrt_nonneg (b ⬝ᵥ b))
      (Real.sqrt_pos.mpr (mul_pos hμ₀ (Nat.cast_pos.mpr hcard_pos))) (Real.sqrt_le_sqrt hμ)
    exact (norm_torrentEstimate_sub_le_exp_log_four hy hb hmk hlam hLam hSSC hSSS hη t).trans
      (mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _))

/-- **Active-set support elimination**: if `∀ i, b i ≠ 0 → bMin ≤ |b i|` and
`exp(-(1 - 4 * √Lam / √lam) * T) * √(b ⬝ᵥ b) < bMin`, then `b i = 0` for all `i ∈ S_T`. -/
theorem torrentActiveSet_disjoint_support_of_lt_min {T : ℕ} {bMin : ℝ}
    (hbMin : ∀ i : ι, b i ≠ 0 → bMin ≤ |b i|)
    (hT : Real.exp (-(1 - 4 * Real.sqrt Lam / Real.sqrt lam) * T) * Real.sqrt (b ⬝ᵥ b) < bMin)
    {i : ι} (hi : i ∈ torrentActiveSet X y m T) : b i = 0 := by
  by_contra hne
  have h1 : |b i| ≤ Real.sqrt (∑ j ∈ torrentActiveSet X y m T, b j ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (b i)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) hi)
  linarith [hbMin i hne, sqrt_sum_sq_torrentActiveSet_le_exp hy hb hmk hlam hLam hSSC hSSS hη T]

/-- **Finite-step exact parameter recovery of `TORRENT`** under support elimination at step `T`. -/
theorem torrentEstimate_eq_of_lt_min {T : ℕ} {bMin : ℝ}
    (hbMin : ∀ i : ι, b i ≠ 0 → bMin ≤ |b i|)
    (hT : Real.exp (-(1 - 4 * Real.sqrt Lam / Real.sqrt lam) * T) * Real.sqrt (b ⬝ᵥ b) < bMin) :
    torrentEstimate X y m T = wStar := by
  have hm_T := le_card_torrentActiveSet X y (le_trans (Nat.le_add_right m k) hmk) T
  have hPD := hSSC.posDef_subsetGram hlam (hy ▸ hm_T)
  refine sub_eq_zero.mp ?_
  rw [torrentEstimate_def, hy, subsetOls_mulVec_add_sub hPD, Finset.sum_eq_zero fun i hi ↦ by
    rw [torrentActiveSet_disjoint_support_of_lt_min hy hb hmk hlam hLam hSSC hSSS hη hbMin hT
      (hy ▸ hi), zero_smul], Matrix.mulVec_zero]

end UnderContraction

end SharedModel

end TorrentConvergence

/-! ### 4. Design-Scale Equivariance, Exact-Recovery Witness, and Scale-Sensitivity Sharpness -/

section ScaleEquivarianceAndWitnesses

private lemma subsetOls_smul_design_sub {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hSSC : Matrix.HasSubsetStrongConvexity X m lam) {S : Finset ι} (hm : m ≤ S.card)
    {ε : ℝ} (hε : 0 < ε) (wStar : κ → ℝ) (b : ι → ℝ) :
    subsetOls (ε • X) ((ε • X) *ᵥ wStar + b) S - wStar =
      ε⁻¹ • (subsetOls X (X *ᵥ wStar + b) S - wStar) := by
  have hPD := hSSC.posDef_subsetGram hlam hm
  have hPD_ε := (hSSC.smul ε).posDef_subsetGram (mul_pos (sq_pos_of_pos hε) hlam) hm
  have hdet : IsUnit (Matrix.subsetGram X S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hinv_smul :
      (ε ^ 2 • Matrix.subsetGram X S)⁻¹ = (ε ^ 2)⁻¹ • (Matrix.subsetGram X S)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 2 hε.ne'),
        one_smul, Matrix.nonsing_inv_mul _ hdet])
  have hsum_smul : ∑ i ∈ S, b i • (ε • X) i = ε • ∑ i ∈ S, b i • X i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [subsetOls_mulVec_add_sub hPD_ε, subsetOls_mulVec_add_sub hPD, Matrix.subsetGram_smul,
    hinv_smul, hsum_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  congr 1
  field_simp [hε.ne']

section ScaleEquivariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Scale invariance of `TORRENT` active sets** under `X ↦ ε • X` (`ε > 0`). -/
theorem torrentActiveSet_smul_design {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ}
    (hm : m ≤ Fintype.card ι) (hlam : 0 < lam) (hSSC : Matrix.HasSubsetStrongConvexity X m lam)
    {ε : ℝ} (hε : 0 < ε) (wStar : κ → ℝ) (b : ι → ℝ) :
    ∀ t : ℕ, torrentActiveSet (ε • X) ((ε • X) *ᵥ wStar + b) m t =
      torrentActiveSet X (X *ᵥ wStar + b) m t
  | 0 => rfl
  | t + 1 => by
      simp only [torrentActiveSet_succ, torrentActiveSet_smul_design hm hlam hSSC hε wStar b t]
      set S := torrentActiveSet X (X *ᵥ wStar + b) m t
      have hw := eq_add_of_sub_eq' (subsetOls_smul_design_sub hlam hSSC
        (le_card_torrentActiveSet X (X *ᵥ wStar + b) hm t) hε wStar b)
      congr 1
      rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec,
        Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
      ring

/-- **Inverse-scale equivariance of `TORRENT` parameter error** under `X ↦ ε • X` (`ε > 0`). -/
theorem torrentEstimate_smul_design_sub {X : Matrix ι κ ℝ} {m : ℕ} {lam : ℝ}
    (hm : m ≤ Fintype.card ι) (hlam : 0 < lam) (hSSC : Matrix.HasSubsetStrongConvexity X m lam)
    {ε : ℝ} (hε : 0 < ε) (wStar : κ → ℝ) (b : ι → ℝ) (t : ℕ) :
    torrentEstimate (ε • X) ((ε • X) *ᵥ wStar + b) m t - wStar =
      ε⁻¹ • (torrentEstimate X (X *ᵥ wStar + b) m t - wStar) := by
  rw [torrentEstimate_def, torrentEstimate_def, torrentActiveSet_smul_design hm hlam hSSC hε]
  exact subsetOls_smul_design_sub hlam hSSC
    (le_card_torrentActiveSet X (X *ᵥ wStar + b) hm t) hε wStar b

end ScaleEquivariance

private def blockTwoDesign (half : ℕ) : Matrix (Fin (2 * half)) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val < half then (if j.val = 0 then 1 else 0) else (if j.val = 1 then 1 else 0)

private lemma blockTwoDesign_mulVec (half : ℕ) (v : Fin 2 → ℝ) (i : Fin (2 * half)) :
    (blockTwoDesign half *ᵥ v) i = if i.val < half then v 0 else v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases hi : i.val < half <;> simp [blockTwoDesign, hi]

private lemma blockTwoDesign_gram (half : ℕ) (S : Finset (Fin (2 * half))) :
    Matrix.subsetGram (blockTwoDesign half) S 0 0 = (S.filter fun i ↦ i.val < half).card ∧
      Matrix.subsetGram (blockTwoDesign half) S 1 1 = (S.filter fun i ↦ ¬ i.val < half).card ∧
      Matrix.subsetGram (blockTwoDesign half) S 0 1 = 0 ∧
      Matrix.subsetGram (blockTwoDesign half) S 1 0 = 0 := by
  have hoff : ∀ j l : Fin 2, j ≠ l →
      Matrix.subsetGram (blockTwoDesign half) S j l = 0 := fun j l hjl ↦ by
    rw [Matrix.subsetGram_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    fin_cases j <;> fin_cases l
    · exact False.elim (hjl rfl)
    · by_cases hi : i.val < half <;> simp [blockTwoDesign, hi]
    · by_cases hi : i.val < half <;> simp [blockTwoDesign, hi]
    · exact False.elim (hjl rfl)
  refine ⟨?_, ?_, hoff 0 1 (by decide), hoff 1 0 (by decide)⟩ <;>
    rw [Matrix.subsetGram_apply, ← Finset.sum_filter_add_sum_filter_not S (fun i ↦ i.val < half)]
  · have h0 := Finset.sum_congr (s₁ := S.filter fun i ↦ i.val < half) rfl fun i hi ↦
      (by simp [blockTwoDesign, (Finset.mem_filter.mp hi).2] :
        blockTwoDesign half i 0 * blockTwoDesign half i 0 = 1)
    have h1 := Finset.sum_eq_zero (s := S.filter fun i ↦ ¬ i.val < half) fun i hi ↦
      (by simp [blockTwoDesign, (Finset.mem_filter.mp hi).2] :
        blockTwoDesign half i 0 * blockTwoDesign half i 0 = 0)
    rw [h0, h1, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  · have h0 := Finset.sum_eq_zero (s := S.filter fun i ↦ i.val < half) fun i hi ↦
      (by simp [blockTwoDesign, (Finset.mem_filter.mp hi).2] :
        blockTwoDesign half i 1 * blockTwoDesign half i 1 = 0)
    have h1 := Finset.sum_congr (s₁ := S.filter fun i ↦ ¬ i.val < half) rfl fun i hi ↦
      (by simp [blockTwoDesign, (Finset.mem_filter.mp hi).2] :
        blockTwoDesign half i 1 * blockTwoDesign half i 1 = 1)
    rw [h0, h1, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma blockTwoDesign_ssc {half r : ℕ}
    (hB₀ : (Finset.univ.filter fun i : Fin (2 * half) ↦ i.val < half).card = half)
    (hB₁ : (Finset.univ.filter fun i : Fin (2 * half) ↦ ¬ i.val < half).card = half) :
    Matrix.HasSubsetStrongConvexity (blockTwoDesign half) (2 * half - r) (half - r : ℕ) := by
  intro S hS v
  obtain ⟨hg00, hg11, hg01, hg10⟩ := blockTwoDesign_gram half S
  have hquad : v ⬝ᵥ (Matrix.subsetGram (blockTwoDesign half) S *ᵥ v) =
      ((S.filter fun i ↦ i.val < half).card : ℝ) * v 0 ^ 2 +
        ((S.filter fun i ↦ ¬ i.val < half).card : ℝ) * v 1 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg00, hg11, hg01, hg10]
    ring
  have hcf : ∀ (p : Fin (2 * half) → Prop) [DecidablePred p],
      (Finset.univ.filter p).card = half → half - r ≤ (S.filter p).card := fun p _ hp ↦ by
    have heq : S.filter p = S ∩ Finset.univ.filter p := by
      ext x
      simp
    have hc := Finset.card_union_add_card_inter S (Finset.univ.filter p)
    have hu := (Finset.card_le_univ (S ∪ Finset.univ.filter p)).trans_eq
      (Fintype.card_fin (2 * half))
    rw [heq]
    omega
  rw [hquad, show v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 by rw [dotProduct, Fin.sum_univ_two]; ring, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcf _ hB₀)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcf _ hB₁)) (sq_nonneg _))

private lemma blockTwoDesign_sss (half k : ℕ) :
    Matrix.HasSubsetStrongSmoothness (blockTwoDesign half) k k := fun S hS v ↦ by
  rw [Matrix.dotProduct_subsetGram_mulVec]
  have hv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_two]
    ring
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [Finset.sum_const, hS, nsmul_eq_mul])
  rw [blockTwoDesign_mulVec, hv]
  split_ifs <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- **Concrete intended-domain witness**: a $36 \times 2$ design matrix satisfying `SSC(35, 17)` and
`SSS(1, 1)` with `4 * √1 / √17 < 1`, nonzero `wStar : Fin 2 → ℝ`, and nonzero $1$-sparse corruption
`b : Fin 36 → ℝ` for which `TORRENT` recovers `wStar` exactly (`T = 7`). -/
theorem exists_torrent_exact_recovery_witness :
    ∃ (X : Matrix (Fin 36) (Fin 2) ℝ) (wStar : Fin 2 → ℝ) (b : Fin 36 → ℝ),
      wStar ≠ 0 ∧ b ≠ 0 ∧ (Finset.univ.filter fun i ↦ b i ≠ 0).card ≤ 1 ∧
      Matrix.HasSubsetStrongConvexity X 35 17 ∧ Matrix.HasSubsetStrongSmoothness X 1 1 ∧
      4 * Real.sqrt 1 / Real.sqrt 17 < 1 ∧ torrentEstimate X (X *ᵥ wStar + b) 35 7 = wStar := by
  let X : Matrix (Fin 36) (Fin 2) ℝ := blockTwoDesign 18
  let wStar : Fin 2 → ℝ := ![3, -5]
  let b : Fin 36 → ℝ := fun i ↦ if i = 0 then 18 else 0
  have hb_supp : (Finset.univ.filter fun i : Fin 36 ↦ b i ≠ 0).card ≤ 1 :=
    (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b] at hi
      by_cases h0 : i = 0
      · exact Finset.mem_singleton.mpr h0
      · exfalso
        simp [h0] at hi).trans_eq (Finset.card_singleton 0)
  have hSSC : Matrix.HasSubsetStrongConvexity X 35 17 := by
    simpa using blockTwoDesign_ssc (half := 18) (r := 1) (by decide) (by decide)
  have hSSS : Matrix.HasSubsetStrongSmoothness X 1 1 := by simpa using blockTwoDesign_sss 18 1
  have hη : 4 * Real.sqrt 1 / Real.sqrt 17 < 1 := by
    rw [Real.sqrt_one, mul_one, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hb_norm : Real.sqrt (b ⬝ᵥ b) = 18 := by
    rw [show b ⬝ᵥ b = 18 ^ 2 by
      rw [dotProduct, Finset.sum_eq_single (0 : Fin 36)]
      · simp [b]
        ring
      · intro i _ hi0
        simp [b, hi0]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0)), Real.sqrt_sq (by norm_num)]
  have hb_min : ∀ i : Fin 36, b i ≠ 0 → (18 : ℝ) ≤ |b i| := fun i hi ↦ by
    by_cases hi0 : i = 0
    · subst hi0
      norm_num [b]
    · exfalso
      exact hi (by simp [b, hi0])
  have hT : Real.exp (-(1 - 4 * Real.sqrt 1 / Real.sqrt 17) * (7 : ℕ)) * Real.sqrt (b ⬝ᵥ b) <
      18 := by
    rw [hb_norm]
    linarith [Real.exp_lt_one_iff.mpr
      (by nlinarith : -(1 - 4 * Real.sqrt 1 / Real.sqrt 17) * (7 : ℕ) < 0)]
  exact ⟨X, wStar, b, fun h ↦ by have h0 := congrFun h 0; norm_num [wStar] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [b] at h0, hb_supp, hSSC, hSSS, hη,
    torrentEstimate_eq_of_lt_min rfl hb_supp (by decide) (by norm_num) (by norm_num) hSSC hSSS
      hη hb_min hT⟩

/-- **Scale-sensitivity sharpness witness**: without a lower bound on `lam`, no denominator-free
bound `‖w^1 - wStar‖_2 ≤ M * ‖b‖_2` holds uniformly under `4 * √Lam / √lam < 1`. -/
theorem exists_scaled_design_torrentEstimate_gt (M : ℝ) :
    ∃ (X : Matrix (Fin 70) (Fin 2) ℝ) (lam Lam : ℝ) (wStar : Fin 2 → ℝ) (b : Fin 70 → ℝ),
      0 < lam ∧ 0 ≤ Lam ∧ b ≠ 0 ∧ (Finset.univ.filter fun i ↦ b i ≠ 0).card ≤ 2 ∧
      Matrix.HasSubsetStrongConvexity X 68 lam ∧ Matrix.HasSubsetStrongSmoothness X 2 Lam ∧
      4 * Real.sqrt Lam / Real.sqrt lam < 1 ∧ M * Real.sqrt (b ⬝ᵥ b) <
        Real.sqrt ((torrentEstimate X (X *ᵥ wStar + b) 68 1 - wStar) ⬝ᵥ
          (torrentEstimate X (X *ᵥ wStar + b) 68 1 - wStar)) := by
  -- Step 1: Build the unscaled `70 × 2` block design `X₁` with `SSC(68, 33)` and `SSS(2, 2)`.
  let X₁ : Matrix (Fin 70) (Fin 2) ℝ := blockTwoDesign 35
  let wStar : Fin 2 → ℝ := 0
  let i₀ : Fin 70 := ⟨0, by omega⟩
  let i₃₅ : Fin 70 := ⟨35, by omega⟩
  let b : Fin 70 → ℝ := fun i ↦ if i = i₀ then 35 else if i = i₃₅ then 1 / 2 else 0
  have hb_supp : (Finset.univ.filter fun i : Fin 70 ↦ b i ≠ 0).card ≤ 2 :=
    (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b] at hi
      by_cases h1 : i = i₀
      · simp [h1]
      · by_cases h2 : i = i₃₅
        · simp [h2]
        · exfalso
          simp [h1, h2] at hi).trans (Finset.card_insert_le i₀ {i₃₅})
  have hB₀_card : (Finset.univ.filter fun i : Fin 70 ↦ i.val < 35).card = 35 := by decide
  have hB₁_card : (Finset.univ.filter fun i : Fin 70 ↦ ¬ i.val < 35).card = 35 := by decide
  have hSSC₁ : Matrix.HasSubsetStrongConvexity X₁ 68 33 := by
    simpa using blockTwoDesign_ssc (half := 35) (r := 2) hB₀_card hB₁_card
  have hSSS₁ : Matrix.HasSubsetStrongSmoothness X₁ 2 2 := by simpa using blockTwoDesign_sss 35 2
  -- Step 2: Compute the initial OLS iterate `w⁰ = (1, 1 / 70)` and bound blockwise residuals.
  have hw₀ : subsetOls X₁ b Finset.univ = ![1, 1 / 70] := by
    have hPD_u := hSSC₁.posDef_subsetGram (by norm_num) (by decide : 68 ≤ Finset.univ.card)
    have hdet_u := (Matrix.isUnit_iff_isUnit_det _).mp hPD_u.isUnit
    have hnorm_eq :
        Matrix.subsetGram X₁ Finset.univ *ᵥ subsetOls X₁ b Finset.univ = ![35, 1 / 2] := by
      rw [subsetOls_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u,
        Matrix.one_mulVec,
        ← Finset.sum_subset (Finset.subset_univ ({i₀, i₃₅} : Finset (Fin 70)))]
      · rw [Finset.sum_pair (by decide : i₀ ≠ i₃₅)]
        ext j
        fin_cases j <;> norm_num [b, i₀, i₃₅, X₁, blockTwoDesign]
      · intro i _ hinot
        simp [b, show i ≠ i₀ from fun h ↦ hinot (by simp [h]),
          show i ≠ i₃₅ from fun h ↦ hinot (by simp [h])]
    obtain ⟨hg00, hg11, hg01, hg10⟩ := blockTwoDesign_gram 35 Finset.univ
    rw [hB₀_card] at hg00
    rw [hB₁_card] at hg11
    have hrow0 := congrFun hnorm_eq 0
    have hrow1 := congrFun hnorm_eq 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg00, hg01] at hrow0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11] at hrow1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_ofNat] at hrow0 hrow1
    ext j
    fin_cases j
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero] using
        (by linarith : subsetOls X₁ b Finset.univ 0 = 1)
    · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] using
        (by linarith : subsetOls X₁ b Finset.univ 1 = 1 / 70)
  set S₁ : Finset (Fin 70) := torrentActiveSet X₁ (X₁ *ᵥ wStar + b) 68 1
  set r₀ : Fin 70 → ℝ := b - X₁ *ᵥ subsetOls X₁ b Finset.univ
  have hS₁_is : IsSmallestResidualSet r₀ 68 S₁ := by
    simpa only [S₁, torrentActiveSet_succ, torrentActiveSet_zero, wStar, Matrix.mulVec_zero,
      zero_add, r₀] using isSmallestResidualSet_smallestResidualSet r₀ (m := 68) (by decide)
  have hr₀_top : ∀ i : Fin 70, i.val < 35 → 1 ≤ |r₀ i| := fun i hi ↦ by
    change 1 ≤ |b i - (X₁ *ᵥ subsetOls X₁ b Finset.univ) i|
    rw [hw₀, blockTwoDesign_mulVec]
    simp only [hi, ↓reduceIte, Matrix.cons_val_zero]
    by_cases h0 : i = i₀
    · subst h0
      norm_num [b, i₀]
    · simp [b, h0, show i ≠ i₃₅ from fun h ↦ by subst h; simp [i₃₅] at hi]
  have hr₀_bot : ∀ j : Fin 70, ¬ j.val < 35 → |r₀ j| ≤ 17 / 35 := fun j hj ↦ by
    change |b j - (X₁ *ᵥ subsetOls X₁ b Finset.univ) j| ≤ 17 / 35
    rw [hw₀, blockTwoDesign_mulVec]
    simp only [hj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hne0 : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hj
    by_cases h35 : j = i₃₅
    · subst h35
      norm_num [b, i₀, i₃₅]
    · simp [b, hne0, h35]
      norm_num
  -- Step 3: Show `S₁` contains the entire second block, so `(w¹(X₁) - wStar) 1 = 1 / 70`.
  have hB₁_sub_S₁ : (Finset.univ.filter fun j : Fin 70 ↦ ¬ j.val < 35) ⊆ S₁ := fun j hj ↦ by
    by_contra hjnot
    have hS₁B₁ : (S₁.filter fun x ↦ ¬ x.val < 35).card ≤ 34 := by
      have hc := Finset.card_le_card (s := S₁.filter fun x ↦ ¬ x.val < 35)
        (t := (Finset.univ.filter fun x : Fin 70 ↦ ¬ x.val < 35).erase j) fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxj ↦ hjnot (hxj ▸ (Finset.mem_filter.mp hx).1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩⟩
      rw [Finset.card_erase_of_mem hj, hB₁_card] at hc
      omega
    have hpart : (S₁.filter fun x ↦ x.val < 35).card +
        (S₁.filter fun x ↦ ¬ x.val < 35).card = S₁.card := by
      simpa only [Finset.card_eq_sum_ones] using
        Finset.sum_filter_add_sum_filter_not S₁ (fun x ↦ x.val < 35) (fun _ ↦ 1)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hS₁_is.1] at hpart; omega :
      0 < (S₁.filter fun x ↦ x.val < 35).card)
    linarith [hS₁_is.2 i (Finset.mem_filter.mp hi).1 j hjnot,
      hr₀_top i (Finset.mem_filter.mp hi).2, hr₀_bot j (Finset.mem_filter.mp hj).2]
  have hu₁_coord : (torrentEstimate X₁ (X₁ *ᵥ wStar + b) 68 1 - wStar) 1 = 1 / 70 := by
    have hPD₁ := hSSC₁.posDef_subsetGram (by norm_num) hS₁_is.1.ge
    have hdet₁ := (Matrix.isUnit_iff_isUnit_det _).mp hPD₁.isUnit
    set u₁ := torrentEstimate X₁ (X₁ *ᵥ wStar + b) 68 1 - wStar
    have hnorm₁ : Matrix.subsetGram X₁ S₁ *ᵥ u₁ = ∑ i ∈ S₁, b i • X₁ i := by
      change Matrix.subsetGram X₁ S₁ *ᵥ (subsetOls X₁ (X₁ *ᵥ wStar + b) S₁ - wStar) = _
      rw [subsetOls_mulVec_add_sub hPD₁, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet₁, Matrix.one_mulVec]
    obtain ⟨-, hg11, -, hg10⟩ := blockTwoDesign_gram 35 S₁
    have hB₁_eq : (S₁.filter fun i ↦ ¬ i.val < 35) =
        Finset.univ.filter fun i : Fin 70 ↦ ¬ i.val < 35 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ hx.2,
        fun hx ↦ ⟨hB₁_sub_S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩), hx⟩⟩
    rw [hB₁_eq, hB₁_card] at hg11
    have hrhs1 : (∑ i ∈ S₁, b i • X₁ i) 1 = 1 / 2 := by
      rw [Finset.sum_apply, Finset.sum_eq_single i₃₅]
      · norm_num [b, i₀, i₃₅, X₁, blockTwoDesign]
      · intro i _ hi_ne
        by_cases hi0 : i = i₀
        · subst hi0
          simp [X₁, blockTwoDesign, i₀]
        · simp [b, hi0, hi_ne]
      · intro hnot
        exact False.elim (hnot (hB₁_sub_S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [i₃₅]⟩)))
    have hrow1 := congrFun hnorm₁ 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10, hg11, hrhs1] at hrow1
    norm_num at hrow1
    linarith
  -- Step 4: Rescale `X₁` by `ε > 0` so `‖w¹(ε X₁) - wStar‖_2 ≥ target > M * ‖b‖_2`.
  set Bnorm := Real.sqrt (b ⬝ᵥ b)
  set target := max (M * Bnorm) 0 + 1
  have htarget_pos : 0 < target := by positivity
  let ε : ℝ := 1 / (70 * target)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε • X₁, ε ^ 2 * 33, ε ^ 2 * 2, wStar, b, by positivity, by positivity,
    fun h ↦ by have h0 := congrFun h i₀; norm_num [b, i₀] at h0,
    hb_supp, hSSC₁.smul ε, hSSS₁.smul ε, ?_, ?_⟩
  · rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le,
      show 4 * (ε * Real.sqrt 2) / (ε * Real.sqrt 33) = 4 * Real.sqrt 2 / Real.sqrt 33 by
        field_simp [hε_pos.ne'], div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  · rw [torrentEstimate_smul_design_sub (by decide) (by norm_num) hSSC₁ hε_pos wStar b 1]
    set uε := ε⁻¹ • (torrentEstimate X₁ (X₁ *ᵥ wStar + b) 68 1 - wStar)
    have huε_coord : uε 1 = target := by
      simp only [uε, Pi.smul_apply, smul_eq_mul, hu₁_coord, ε]
      field_simp [htarget_pos.ne']
    have hle_norm : target ≤ Real.sqrt (uε ⬝ᵥ uε) := by
      rw [← Real.sqrt_sq htarget_pos.le, ← huε_coord]
      exact Real.sqrt_le_sqrt (by rw [dotProduct, Fin.sum_univ_two]; linarith [sq_nonneg (uε 0)])
    exact ((le_max_left (M * Bnorm) 0).trans_lt (lt_add_one _)).trans_le hle_norm

end ScaleEquivarianceAndWitnesses

end ProbabilityTheory
