module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.StiefelTangent

import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
import PaperLib.Optimization.Nonconvex.StiefelConsensus.PolarPerturbation

/-!
# Induced Arithmetic Mean and Consensus Geometry on the Real Stiefel Manifold

This module develops the Euclidean tuple average `stiefelTupleMean`, the Sarlette--Sepulchre
induced arithmetic mean (IAM) set `stiefelIAMSet` and polar IAM `stiefelPolarIAM`, the consensus
set `stiefelConsensusSet` and squared consensus distance `stiefelConsensusDistSq`, and the local
consensus balls `stiefelL2ConsensusBall`, `stiefelLinfConsensusBall`, and `stiefelConsensusRegion`
on `Matrix.stiefelMatrixSet d r` inside `namespace PaperLib.Optimization.StiefelConsensus`, proved
under standard Lean axioms.

We establish the Pythagorean decomposition around `stiefelTupleMean`, variational equivalence
between Frobenius projection of the Euclidean mean and sum-of-squares minimization, the exact
singular-value dispersion identity, thin-SVD polar factor characterization of `stiefelIAMSet`,
full-rank uniqueness below the dispersion threshold `2`, unconditional quadratic bounds on the
Euclidean-to-IAM gap, the sharp dimension-free variance lower bound on `stiefelL2ConsensusBall`,
two-configuration IAM Lipschitz continuity via R.-C. Li's polar factor perturbation bound, and
general-dimension antipodal non-uniqueness theorems.

## Main declarations

* Induced arithmetic mean and consensus balls: `stiefelTupleMean`, `stiefelTupleMean_const`,
  `sum_norm_sub_stiefelTupleMean_sq_eq`, `stiefelIAMSet`, `stiefelIAMSet_nonempty`,
  `mem_stiefelIAMSet_iff_forall_sum_norm_sub_sq_le`, `stiefelPolarIAM`, `stiefelPolarIAM_const`,
  `stiefelConsensusSet`, `stiefelConsensusDistSq`,
  `stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet`, `stiefelConsensusDistSq_eq_zero_iff`,
  `stiefelL2ConsensusBall`, `mem_stiefelL2ConsensusBall_iff_exists`, `stiefelLinfConsensusBall`,
  `stiefelConsensusRegion`, `stiefelConsensusSet_subset_stiefelConsensusRegion`.
* Dispersion identity, uniqueness, mean-gap, variance, and Lipschitz stability:
  `singularValues_stiefelTupleMean_le_one`, `mem_stiefelIAMSet_iff_exists_thinSVD`,
  `sum_norm_sub_sq_eq_two_mul_sum_one_sub_singularValues`,
  `stiefelConsensusDistSq_eq_two_mul_sum_one_sub_singularValues`,
  `one_sub_div_two_le_singularValues_stiefelTupleMean`,
  `rank_stiefelTupleMean_eq_card_of_stiefelConsensusDistSq_lt_two`,
  `stiefelIAMSet_eq_singleton_stiefelPolarIAM`, `stiefelPolarIAM_mem_stiefelMatrixSet`,
  `stiefelConsensusDistSq_eq_inv_card_mul_sum_stiefelPolarIAM`,
  `norm_sub_stiefelTupleMean_le_half_sum_sq`,
  `norm_sub_stiefelTupleMean_le_of_mem_stiefelL2ConsensusBall`,
  `mul_sum_norm_sub_sq_le_sum_norm_sub_stiefelTupleMean_sq`,
  `norm_stiefelPolarIAM_sub_le_inv_one_sub_half`,
  `norm_sub_le_of_mem_stiefelIAMSet_of_mem_stiefelL2ConsensusBall`.
* Antipodal non-uniqueness: `stiefelTupleMean_antipodal`, `stiefelIAMSet_antipodal`,
  `stiefelConsensusDistSq_antipodal`, `not_unique_stiefelIAMSet_antipodal`,
  `stiefelPolarIAM_antipodal_not_mem`.

## References

* A. Sarlette and R. Sepulchre, *Consensus optimization on manifolds*, SIAM J. Control Optim.
  48 (2009), 56--76.
* A. Edelman, T. A. Arias, and S. T. Smith, *The geometry of algorithms with orthogonality
  constraints*, SIAM J. Matrix Anal. Appl. 20 (1998), 303--353.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, Cambridge University Press,
  2023.
-/

public section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

namespace PaperLib.Optimization.StiefelConsensus

open Matrix WithLp

/-! ### Private Frobenius, spectral, and thin-SVD helpers -/

section PrivateHelpers

private lemma real_frobenius_inner_eq_trace {d r : Type*} [Fintype d] [Fintype r]
    (A B : Matrix d r ℝ) : ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frobenius_norm_sq_eq_sum_sq {d r : Type*} [Fintype d] [Fintype r]
    (A : Matrix d r ℝ) : ‖A‖ ^ 2 = ∑ i : d, ∑ j : r, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_sq_diagonal {k : Type*} [Fintype k] [DecidableEq k] (σ : k → ℝ) :
    ‖Matrix.diagonal σ‖ ^ 2 = ∑ j : k, (σ j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_frobenius_inner_eq_trace, diagonal_transpose,
    diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (σ j)).symm

private lemma norm_toLp_col_eq_one {d k : Type*} [Fintype d] [DecidableEq k] {U : Matrix d k ℝ}
    (hU : U.IsOrthonormalCols) (j : k) : ‖(toLp 2 (U.col j) : EuclideanSpace ℝ d)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, one_pow]
  simpa [Matrix.mul_apply, sq] using congr_fun (congr_fun (isOrthonormalCols_iff.mp hU) j) j

private lemma trace_transpose_mul_of_thinSVD {d r k : Type*} [Fintype d] [Fintype r] [Fintype k]
    [DecidableEq k] {A B : Matrix d r ℝ} {U : Matrix d k ℝ} {V : Matrix r k ℝ} {σ : k → ℝ}
    (hA : A = U * Matrix.diagonal σ * Vᵀ) :
    Matrix.trace (Bᵀ * A) =
      ∑ j : k, σ j * ⟪(toLp 2 (B *ᵥ V.col j) : EuclideanSpace ℝ d),
        (toLp 2 (U.col j) : EuclideanSpace ℝ d)⟫ := by
  rw [hA, ← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ,
    Matrix.trace_mul_comm (Bᵀ * U * diagonal σ) Vᵀ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  calc ∑ l : r, V l j * ∑ x : k, (∑ i : d, B i l * U i x) * diagonal σ x j
      = ∑ l : r, V l j * ((∑ i : d, B i l * U i j) * σ j) :=
        Finset.sum_congr rfl fun l _ ↦ congrArg (V l j * ·) (by
          simpa [Matrix.mul_apply] using
            show ((Bᵀ * U) * diagonal σ) l j = (∑ i : d, B i l * U i j) * σ j by
              rw [Matrix.mul_diagonal]; simp [Matrix.mul_apply])
    _ = ∑ i : d, σ j * (U.col j i * (B *ᵥ V.col j) i) := by
        simp_rw [Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma spectralNorm_sum_le {ι d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (s : Finset ι) (f : ι → Matrix d r ℝ) :
    spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spectralNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (spectralNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma sum_sq_le_sq_sum_of_nonneg {k : Type*} [Fintype k] {a : k → ℝ}
    (ha : ∀ j : k, 0 ≤ a j) : ∑ j : k, (a j) ^ 2 ≤ (∑ j : k, a j) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (f := fun l ↦ a j * a l)
    (fun l _ ↦ mul_nonneg (ha j) (ha l)) (Finset.mem_univ j)

private lemma rank_eq_card_of_pos_singularValues {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {A : Matrix d r ℝ}
    (hpos : ∀ k : Fin (Fintype.card r), 0 < A.toEuclideanLin.singularValues k) :
    A.rank = Fintype.card r := by
  refine le_antisymm A.rank_le_card_width ?_
  by_contra hlt
  have h0 := hpos ⟨A.rank, lt_of_not_ge hlt⟩
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin] at h0
  exact (lt_irrefl A.rank) h0

end PrivateHelpers

/-! ### 1. Induced arithmetic mean, consensus set, and consensus balls -/

section InducedMeanDefs

/-- The Euclidean arithmetic mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, X i` of a finite family of
real `d × r` matrices `X : ι → Matrix d r ℝ`. -/
@[expose] noncomputable def stiefelTupleMean {ι d r : Type*} [Fintype ι] (X : ι → Matrix d r ℝ) :
    Matrix d r ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, X i

/-- Definitional expansion of `stiefelTupleMean`. -/
theorem stiefelTupleMean_def {ι d r : Type*} [Fintype ι] (X : ι → Matrix d r ℝ) :
    stiefelTupleMean X = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, X i := rfl

@[simp, grind =]
theorem stiefelTupleMean_apply {ι d r : Type*} [Fintype ι] (X : ι → Matrix d r ℝ)
    (a : d) (b : r) :
    stiefelTupleMean X a b = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, X i a b := by
  rw [stiefelTupleMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply a b Finset.univ X]

/-- `stiefelTupleMean` commutes with pointwise addition. -/
theorem stiefelTupleMean_add {ι d r : Type*} [Fintype ι] (X Y : ι → Matrix d r ℝ) :
    stiefelTupleMean (X + Y) = stiefelTupleMean X + stiefelTupleMean Y := by
  simp [stiefelTupleMean_def, Finset.sum_add_distrib, smul_add]

/-- `stiefelTupleMean` commutes with pointwise subtraction. -/
theorem stiefelTupleMean_sub {ι d r : Type*} [Fintype ι] (X Y : ι → Matrix d r ℝ) :
    stiefelTupleMean (X - Y) = stiefelTupleMean X - stiefelTupleMean Y := by
  simp [stiefelTupleMean_def, Finset.sum_sub_distrib, smul_sub]

/-- `stiefelTupleMean` commutes with real scalar multiplication. -/
@[simp]
theorem stiefelTupleMean_smul {ι d r : Type*} [Fintype ι] (c : ℝ) (X : ι → Matrix d r ℝ) :
    stiefelTupleMean (c • X) = c • stiefelTupleMean X := by
  rw [stiefelTupleMean_def, stiefelTupleMean_def, Pi.smul_def, ← Finset.smul_sum, smul_comm _ c]

/-- On a nonempty index type, the Euclidean mean of a constant tuple `fun _ ↦ Z` equals `Z`. -/
@[simp]
theorem stiefelTupleMean_const {ι d r : Type*} [Fintype ι] [Nonempty ι] (Z : Matrix d r ℝ) :
    stiefelTupleMean (fun _ : ι ↦ Z) = Z := by
  ext a b; simp

/-- The deviations `X i - stiefelTupleMean X` sum to `0` when `Nonempty ι`. -/
theorem sum_sub_stiefelTupleMean {ι d r : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Matrix d r ℝ) : ∑ i : ι, (X i - stiefelTupleMean X) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    stiefelTupleMean_def, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- Triangle inequality for the Frobenius norm of `stiefelTupleMean`. -/
theorem norm_stiefelTupleMean_le {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    (X : ι → Matrix d r ℝ) :
    ‖stiefelTupleMean X‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i‖ := by
  rw [stiefelTupleMean_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ X) (by positivity)

/-- **Pythagorean decomposition around `stiefelTupleMean`**: for `Nonempty ι` and any
`X : ι → Matrix d r ℝ` and `Z : Matrix d r ℝ`,
`∑ i, ‖X i - Z‖ ^ 2 = ∑ i, ‖X i - stiefelTupleMean X‖ ^ 2 +`
`(Fintype.card ι : ℝ) * ‖stiefelTupleMean X - Z‖ ^ 2`. -/
theorem sum_norm_sub_stiefelTupleMean_sq_eq {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    ∑ i : ι, ‖X i - Z‖ ^ 2 =
      (∑ i : ι, ‖X i - stiefelTupleMean X‖ ^ 2) +
        (Fintype.card ι : ℝ) * ‖stiefelTupleMean X - Z‖ ^ 2 := by
  have hcross : ∑ i : ι, ⟪X i - stiefelTupleMean X, stiefelTupleMean X - Z⟫ = 0 := by
    simp_rw [frobenius_real_inner_eq_sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
    have h0 : ∑ i : ι, (X i - stiefelTupleMean X) a b = 0 := by
      rw [← Matrix.sum_apply a b Finset.univ, sum_sub_stiefelTupleMean]; rfl
    rw [← Finset.sum_mul, h0, zero_mul]
  have hstep : ∀ i : ι, ‖X i - Z‖ ^ 2 = ‖X i - stiefelTupleMean X‖ ^ 2 +
      2 * ⟪X i - stiefelTupleMean X, stiefelTupleMean X - Z⟫ +
      ‖stiefelTupleMean X - Z‖ ^ 2 := fun i ↦ by
    rw [show X i - Z = (X i - stiefelTupleMean X) + (stiefelTupleMean X - Z) by abel,
      norm_add_sq_real]
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Normalized Pythagorean decomposition around `stiefelTupleMean` for `Nonempty ι`. -/
theorem inv_card_mul_sum_norm_sub_stiefelTupleMean_sq_eq {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] (X : ι → Matrix d r ℝ) (Z : Matrix d r ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - Z‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, ‖X i - stiefelTupleMean X‖ ^ 2) +
        ‖stiefelTupleMean X - Z‖ ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_norm_sub_stiefelTupleMean_sq_eq X Z, mul_add, ← mul_assoc, inv_mul_cancel₀ hcard,
    one_mul]

/-- The **induced arithmetic mean (IAM) set** of `X : ι → Matrix d r ℝ` on the Stiefel manifold,
defined as the Frobenius metric projection set of `stiefelTupleMean X` onto
`Matrix.stiefelMatrixSet d r`. -/
@[expose] noncomputable def stiefelIAMSet {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) : Set (Matrix d r ℝ) :=
  NormedSpace.metricProjSet (stiefelMatrixSet d r) (stiefelTupleMean X)

/-- Definitional expansion of `stiefelIAMSet`. -/
theorem stiefelIAMSet_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r] [DecidableEq r]
    (X : ι → Matrix d r ℝ) :
    stiefelIAMSet X = NormedSpace.metricProjSet (stiefelMatrixSet d r) (stiefelTupleMean X) := rfl

@[simp, grind =]
theorem mem_stiefelIAMSet_iff {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r] [DecidableEq r]
    {X : ι → Matrix d r ℝ} {Y : Matrix d r ℝ} :
    Y ∈ stiefelIAMSet X ↔
      Y ∈ NormedSpace.metricProjSet (stiefelMatrixSet d r) (stiefelTupleMean X) := Iff.rfl

/-- Every induced arithmetic mean belongs to `Matrix.stiefelMatrixSet d r`. -/
theorem stiefelIAMSet_subset_stiefelMatrixSet {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) : stiefelIAMSet X ⊆ stiefelMatrixSet d r :=
  NormedSpace.metricProjSet_subset (stiefelMatrixSet d r) (stiefelTupleMean X)

/-- When `Fintype.card r ≤ Fintype.card d`, `stiefelIAMSet X` is nonempty. -/
theorem stiefelIAMSet_nonempty {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r] [DecidableEq r]
    (hcard : Fintype.card r ≤ Fintype.card d) (X : ι → Matrix d r ℝ) :
    (stiefelIAMSet X).Nonempty :=
  metricProjSet_stiefelMatrixSet_nonempty hcard (stiefelTupleMean X)

/-- When `Nonempty ι` and `∀ i, X i ∈ stiefelMatrixSet d r`, `stiefelIAMSet X` is nonempty. -/
theorem stiefelIAMSet_nonempty_of_mem {ι d r : Type*} [Fintype ι] [Nonempty ι] [Fintype d]
    [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ} (hX : ∀ i, X i ∈ stiefelMatrixSet d r) :
    (stiefelIAMSet X).Nonempty :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  stiefelIAMSet_nonempty (mem_stiefelMatrixSet_iff.mp (hX i₀)).card_le X

/-- **Variational characterization of `stiefelIAMSet`**: for `Nonempty ι`, `Y` lies in
`stiefelIAMSet X` if and only if `Y ∈ stiefelMatrixSet d r` and `Y` minimizes `∑ i, ‖Y - X i‖ ^ 2`
over `stiefelMatrixSet d r`. -/
theorem mem_stiefelIAMSet_iff_forall_sum_norm_sub_sq_le {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ} {Y : Matrix d r ℝ} :
    Y ∈ stiefelIAMSet X ↔
      Y ∈ stiefelMatrixSet d r ∧
        ∀ Z ∈ stiefelMatrixSet d r, ∑ i : ι, ‖Y - X i‖ ^ 2 ≤ ∑ i : ι, ‖Z - X i‖ ^ 2 := by
  by_cases hY : Y ∈ stiefelMatrixSet d r
  · rw [mem_stiefelIAMSet_iff, NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨Y, hY⟩]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine and_congr_right fun _ ↦ forall₂_congr fun Z _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← mul_le_mul_iff_of_pos_left hpos,
      ← add_le_add_iff_left (∑ i : ι, ‖X i - stiefelTupleMean X‖ ^ 2),
      ← sum_norm_sub_stiefelTupleMean_sq_eq X Y, ← sum_norm_sub_stiefelTupleMean_sq_eq X Z]
    simp_rw [norm_sub_rev (X _) Y, norm_sub_rev (X _) Z]
  · exact iff_of_false (fun hmem ↦ hY (stiefelIAMSet_subset_stiefelMatrixSet X hmem))
      (fun h ↦ hY h.1)

/-- Every `xBar ∈ stiefelIAMSet X` minimizes `∑ i, ‖X i - Z‖ ^ 2` over `Z ∈ stiefelMatrixSet d r`
when `Nonempty ι`. -/
theorem sum_norm_sub_sq_le_of_mem_stiefelIAMSet {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ} {xBar Z : Matrix d r ℝ}
    (hxBar : xBar ∈ stiefelIAMSet X) (hZ : Z ∈ stiefelMatrixSet d r) :
    ∑ i : ι, ‖X i - xBar‖ ^ 2 ≤ ∑ i : ι, ‖X i - Z‖ ^ 2 := by
  simpa only [norm_sub_rev] using
    (mem_stiefelIAMSet_iff_forall_sum_norm_sub_sq_le.mp hxBar).2 Z hZ

/-- The **polar induced arithmetic mean** `stiefelPolarFactor (stiefelTupleMean X)`. -/
@[expose] noncomputable def stiefelPolarIAM {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) : Matrix d r ℝ :=
  stiefelPolarFactor (stiefelTupleMean X)

/-- Definitional expansion of `stiefelPolarIAM`. -/
theorem stiefelPolarIAM_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r] [DecidableEq r]
    (X : ι → Matrix d r ℝ) : stiefelPolarIAM X = stiefelPolarFactor (stiefelTupleMean X) := rfl

/-- For `Nonempty ι` and `Z ∈ stiefelMatrixSet d r`, the polar IAM of `fun _ ↦ Z` is `Z`. -/
theorem stiefelPolarIAM_const {ι d r : Type*} [Fintype ι] [Nonempty ι] [Fintype d] [Fintype r]
    [DecidableEq r] {Z : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r) :
    stiefelPolarIAM (fun _ : ι ↦ Z) = Z := by
  rw [stiefelPolarIAM_def, stiefelTupleMean_const, stiefelPolarFactor_self hZ]

/-- For `Nonempty ι` and `Z ∈ stiefelMatrixSet d r`, `stiefelIAMSet (fun _ ↦ Z) = {Z}`. -/
theorem stiefelIAMSet_const {ι d r : Type*} [Fintype ι] [Nonempty ι] [Fintype d] [Fintype r]
    [DecidableEq r] {Z : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r) :
    stiefelIAMSet (fun _ : ι ↦ Z) = {Z} := by
  rw [stiefelIAMSet_def, stiefelTupleMean_const,
    metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor
      (mem_stiefelMatrixSet_iff.mp hZ).rank_eq_card,
    ← stiefelPolarFactor_def, stiefelPolarFactor_self hZ]

/-- The **Stiefel consensus set** of tuples `X : ι → Matrix d r ℝ` whose entries lie in
`Matrix.stiefelMatrixSet d r` and agree pairwise (`∀ i j, X i = X j`). -/
@[expose] def stiefelConsensusSet (ι d r : Type*) [Fintype d] [DecidableEq r] :
    Set (ι → Matrix d r ℝ) :=
  {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ ∀ i j, X i = X j}

/-- Definitional expansion of `stiefelConsensusSet`. -/
theorem stiefelConsensusSet_def (ι d r : Type*) [Fintype d] [DecidableEq r] :
    stiefelConsensusSet ι d r = {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ ∀ i j, X i = X j} := rfl

@[grind =]
theorem mem_stiefelConsensusSet_iff {ι d r : Type*} [Fintype d] [DecidableEq r]
    {X : ι → Matrix d r ℝ} :
    X ∈ stiefelConsensusSet ι d r ↔
      (∀ i, X i ∈ stiefelMatrixSet d r) ∧ ∀ i j, X i = X j := Iff.rfl

/-- When `Nonempty ι`, `X ∈ stiefelConsensusSet ι d r` if and only if `X` is a constant tuple of
some Stiefel matrix `Z ∈ stiefelMatrixSet d r`. -/
theorem mem_stiefelConsensusSet_iff_exists_const {ι d r : Type*} [Nonempty ι] [Fintype d]
    [DecidableEq r] {X : ι → Matrix d r ℝ} :
    X ∈ stiefelConsensusSet ι d r ↔ ∃ Z ∈ stiefelMatrixSet d r, X = fun _ ↦ Z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun ⟨hX, heq⟩ ↦ ⟨X i₀, hX i₀, funext fun i ↦ heq i i₀⟩,
    fun ⟨Z, hZ, hX⟩ ↦ hX ▸ ⟨fun _ ↦ hZ, fun _ _ ↦ rfl⟩⟩

/-- The **squared Frobenius consensus distance**
`sInf ((fun Y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖Y - X i‖ ^ 2) '' stiefelMatrixSet d r)`. -/
@[expose] noncomputable def stiefelConsensusDistSq {ι d r : Type*} [Fintype ι] [Fintype d]
    [Fintype r] [DecidableEq r] (X : ι → Matrix d r ℝ) : ℝ :=
  sInf ((fun Y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖Y - X i‖ ^ 2) '' stiefelMatrixSet d r)

/-- Definitional expansion of `stiefelConsensusDistSq`. -/
theorem stiefelConsensusDistSq_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) :
    stiefelConsensusDistSq X =
      sInf ((fun Y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖Y - X i‖ ^ 2) '' stiefelMatrixSet d r) :=
  rfl

private lemma bddBelow_stiefelConsensusDistSq_image {ι d r : Type*} [Fintype ι] [Fintype d]
    [Fintype r] [DecidableEq r] (X : ι → Matrix d r ℝ) :
    BddBelow ((fun Y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖Y - X i‖ ^ 2) '' stiefelMatrixSet d r) :=
  ⟨0, by rintro _ ⟨Y, -, rfl⟩; positivity⟩

/-- `stiefelConsensusDistSq` is nonnegative. -/
theorem stiefelConsensusDistSq_nonneg {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) : 0 ≤ stiefelConsensusDistSq X := by
  rw [stiefelConsensusDistSq_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Y, -, rfl⟩; positivity

/-- Upper bound on `stiefelConsensusDistSq X` by any test point `Y ∈ stiefelMatrixSet d r`. -/
theorem stiefelConsensusDistSq_le_of_mem {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (X : ι → Matrix d r ℝ) {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r) :
    stiefelConsensusDistSq X ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - Y‖ ^ 2 := by
  rw [stiefelConsensusDistSq_def]
  refine (csInf_le (bddBelow_stiefelConsensusDistSq_image X) ⟨Y, hY, rfl⟩).trans_eq ?_
  simp_rw [norm_sub_rev Y (X _)]

/-- When `Nonempty ι`, every `xBar ∈ stiefelIAMSet X` attains `stiefelConsensusDistSq X`:
`stiefelConsensusDistSq X = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖X i - xBar‖ ^ 2`. -/
theorem stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ} {xBar : Matrix d r ℝ}
    (hxBar : xBar ∈ stiefelIAMSet X) :
    stiefelConsensusDistSq X = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - xBar‖ ^ 2 := by
  have hxBar_st := stiefelIAMSet_subset_stiefelMatrixSet X hxBar
  refine le_antisymm (stiefelConsensusDistSq_le_of_mem X hxBar_st) ?_
  rw [stiefelConsensusDistSq_def]
  refine le_csInf ⟨_, ⟨xBar, hxBar_st, rfl⟩⟩ ?_
  rintro _ ⟨Y, hY, rfl⟩
  simp_rw [norm_sub_rev Y (X _)]
  exact mul_le_mul_of_nonneg_left (sum_norm_sub_sq_le_of_mem_stiefelIAMSet hxBar hY) (by positivity)

/-- At any constant Stiefel tuple `fun _ ↦ Z` (`Z ∈ stiefelMatrixSet d r`),
`stiefelConsensusDistSq` vanishes. -/
theorem stiefelConsensusDistSq_const {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] {Z : Matrix d r ℝ} (hZ : Z ∈ stiefelMatrixSet d r) :
    stiefelConsensusDistSq (fun _ : ι ↦ Z) = 0 := by
  refine le_antisymm ?_ (stiefelConsensusDistSq_nonneg _)
  simpa using stiefelConsensusDistSq_le_of_mem (fun _ : ι ↦ Z) hZ

/-- **Zero-consensus-distance criterion**: when `Nonempty ι` and
`Fintype.card r ≤ Fintype.card d`, `stiefelConsensusDistSq X = 0` if and only if
`X ∈ stiefelConsensusSet ι d r`. -/
theorem stiefelConsensusDistSq_eq_zero_iff {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] (hcard : Fintype.card r ≤ Fintype.card d)
    {X : ι → Matrix d r ℝ} :
    stiefelConsensusDistSq X = 0 ↔ X ∈ stiefelConsensusSet ι d r := by
  obtain ⟨xBar, hxBar⟩ := stiefelIAMSet_nonempty hcard X
  have hxBar_st := stiefelIAMSet_subset_stiefelMatrixSet X hxBar
  refine ⟨fun h0 ↦ ?_, fun hcons ↦ ?_⟩
  · rw [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hxBar] at h0
    have hinv_ne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum0 : ∑ i : ι, ‖X i - xBar‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hinv_ne
    have hXi : ∀ i : ι, X i = xBar := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖X j - xBar‖).mp
        hsum0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
    exact ⟨fun i ↦ hXi i ▸ hxBar_st, fun i j ↦ (hXi i).trans (hXi j).symm⟩
  · rcases mem_stiefelConsensusSet_iff_exists_const.mp hcons with ⟨Z, hZ, rfl⟩
    exact stiefelConsensusDistSq_const hZ

/-- Specialization of `stiefelConsensusDistSq_eq_zero_iff` to Stiefel tuples
`∀ i, X i ∈ stiefelMatrixSet d r`. -/
theorem stiefelConsensusDistSq_eq_zero_iff_of_mem {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) :
    stiefelConsensusDistSq X = 0 ↔ X ∈ stiefelConsensusSet ι d r :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  stiefelConsensusDistSq_eq_zero_iff (mem_stiefelMatrixSet_iff.mp (hX i₀)).card_le

/-- The `ℓ_2`-type local Stiefel consensus ball
`{X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ stiefelConsensusDistSq X ≤ δ₁ ^ 2}`. -/
@[expose] def stiefelL2ConsensusBall {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₁ : ℝ) : Set (ι → Matrix d r ℝ) :=
  {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ stiefelConsensusDistSq X ≤ δ₁ ^ 2}

/-- Definitional expansion of `stiefelL2ConsensusBall`. -/
theorem stiefelL2ConsensusBall_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₁ : ℝ) :
    stiefelL2ConsensusBall (ι := ι) (d := d) (r := r) δ₁ =
      {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ stiefelConsensusDistSq X ≤ δ₁ ^ 2} := rfl

@[grind =]
theorem mem_stiefelL2ConsensusBall_iff {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] {δ₁ : ℝ} {X : ι → Matrix d r ℝ} :
    X ∈ stiefelL2ConsensusBall δ₁ ↔
      (∀ i, X i ∈ stiefelMatrixSet d r) ∧ stiefelConsensusDistSq X ≤ δ₁ ^ 2 := Iff.rfl

/-- When `Nonempty ι`, `X ∈ stiefelL2ConsensusBall δ₁` if and only if every `X i` lies in
`stiefelMatrixSet d r` and there exists `xBar ∈ stiefelIAMSet X` with
`∑ i, ‖X i - xBar‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ₁ ^ 2`. -/
theorem mem_stiefelL2ConsensusBall_iff_exists {ι d r : Type*} [Fintype ι] [Nonempty ι] [Fintype d]
    [Fintype r] [DecidableEq r] {δ₁ : ℝ} {X : ι → Matrix d r ℝ} :
    X ∈ stiefelL2ConsensusBall δ₁ ↔
      (∀ i, X i ∈ stiefelMatrixSet d r) ∧
        ∃ xBar ∈ stiefelIAMSet X, ∑ i : ι, ‖X i - xBar‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ₁ ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_stiefelL2ConsensusBall_iff]
  refine and_congr_right fun hX ↦ ⟨fun hle ↦ ?_, fun ⟨xBar, hxBar, hle⟩ ↦ ?_⟩
  · obtain ⟨xBar, hxBar⟩ := stiefelIAMSet_nonempty_of_mem hX
    rw [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hxBar, inv_mul_le_iff₀ hpos] at hle
    exact ⟨xBar, hxBar, hle⟩
  · rw [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hxBar, inv_mul_le_iff₀ hpos]
    exact hle

/-- For `Nonempty ι`, `X ∈ stiefelL2ConsensusBall δ₁`, and any `xBar ∈ stiefelIAMSet X`,
`∑ i, ‖X i - xBar‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ₁ ^ 2`. -/
theorem sum_norm_sub_sq_le_of_mem_stiefelL2ConsensusBall {ι d r : Type*} [Fintype ι] [Nonempty ι]
    [Fintype d] [Fintype r] [DecidableEq r] {δ₁ : ℝ} {X : ι → Matrix d r ℝ} {xBar : Matrix d r ℝ}
    (hX : X ∈ stiefelL2ConsensusBall δ₁) (hxBar : xBar ∈ stiefelIAMSet X) :
    ∑ i : ι, ‖X i - xBar‖ ^ 2 ≤ (Fintype.card ι : ℝ) * δ₁ ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hle := hX.2
  rwa [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hxBar, inv_mul_le_iff₀ hpos] at hle

/-- The `ℓ_∞`-type local Stiefel consensus ball
`{X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ ∀ xBar ∈ stiefelIAMSet X, ∀ i, ‖X i - xBar‖ ≤ δ₂}`. -/
@[expose] def stiefelLinfConsensusBall {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₂ : ℝ) : Set (ι → Matrix d r ℝ) :=
  {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧ ∀ xBar ∈ stiefelIAMSet X, ∀ i, ‖X i - xBar‖ ≤ δ₂}

/-- Definitional expansion of `stiefelLinfConsensusBall`. -/
theorem stiefelLinfConsensusBall_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₂ : ℝ) :
    stiefelLinfConsensusBall (ι := ι) (d := d) (r := r) δ₂ =
      {X | (∀ i, X i ∈ stiefelMatrixSet d r) ∧
        ∀ xBar ∈ stiefelIAMSet X, ∀ i, ‖X i - xBar‖ ≤ δ₂} := rfl

@[grind =]
theorem mem_stiefelLinfConsensusBall_iff {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] {δ₂ : ℝ} {X : ι → Matrix d r ℝ} :
    X ∈ stiefelLinfConsensusBall δ₂ ↔
      (∀ i, X i ∈ stiefelMatrixSet d r) ∧
        ∀ xBar ∈ stiefelIAMSet X, ∀ i, ‖X i - xBar‖ ≤ δ₂ := Iff.rfl

/-- The combined local Stiefel consensus region
`stiefelL2ConsensusBall δ₁ ∩ stiefelLinfConsensusBall δ₂`. -/
@[expose] def stiefelConsensusRegion {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₁ δ₂ : ℝ) : Set (ι → Matrix d r ℝ) :=
  stiefelL2ConsensusBall δ₁ ∩ stiefelLinfConsensusBall δ₂

/-- Definitional expansion of `stiefelConsensusRegion`. -/
theorem stiefelConsensusRegion_def {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] (δ₁ δ₂ : ℝ) :
    stiefelConsensusRegion (ι := ι) (d := d) (r := r) δ₁ δ₂ =
      stiefelL2ConsensusBall δ₁ ∩ stiefelLinfConsensusBall δ₂ := rfl

@[simp, grind =]
theorem mem_stiefelConsensusRegion_iff {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r]
    [DecidableEq r] {δ₁ δ₂ : ℝ} {X : ι → Matrix d r ℝ} :
    X ∈ stiefelConsensusRegion δ₁ δ₂ ↔
      X ∈ stiefelL2ConsensusBall δ₁ ∧ X ∈ stiefelLinfConsensusBall δ₂ :=
  Iff.rfl

/-- Every consensus configuration lies in `stiefelConsensusRegion δ₁ δ₂` whenever `0 ≤ δ₂`. -/
theorem stiefelConsensusSet_subset_stiefelConsensusRegion {ι d r : Type*} [Fintype ι] [Fintype d]
    [Fintype r] [DecidableEq r] {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) :
    stiefelConsensusSet ι d r ⊆ stiefelConsensusRegion δ₁ δ₂ := by
  intro X ⟨hX, heq⟩
  refine ⟨⟨hX, ?_⟩, ⟨hX, fun xBar hxBar i ↦ ?_⟩⟩
  · by_cases hne : Nonempty ι
    · rcases mem_stiefelConsensusSet_iff_exists_const.mp ⟨hX, heq⟩ with ⟨Z, hZ, rfl⟩
      rw [stiefelConsensusDistSq_const hZ]; exact sq_nonneg δ₁
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      rw [stiefelConsensusDistSq_def]
      have hzero : (fun Y : Matrix d r ℝ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖Y - X i‖ ^ 2) =
          fun _ ↦ 0 := funext fun _ ↦ by simp
      rw [hzero]
      by_cases hs : (stiefelMatrixSet d r).Nonempty
      · rw [hs.image_const, csInf_singleton]; exact sq_nonneg δ₁
      · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Real.sInf_empty]
        exact sq_nonneg δ₁
  · have : Nonempty ι := ⟨i⟩
    rcases mem_stiefelConsensusSet_iff_exists_const.mp ⟨hX, heq⟩ with ⟨Z, hZ, rfl⟩
    rw [stiefelIAMSet_const hZ, Set.mem_singleton_iff] at hxBar
    subst hxBar; simpa using hδ₂

end InducedMeanDefs

/-! ### 2. Dispersion identity, full-rank uniqueness, mean-gap, and IAM Lipschitz bounds -/

section DispersionAndStability

private lemma trace_transpose_mul_eq_sum_singularValues_of_mem_metricProjSet {d r : Type*}
    [Fintype d] [Fintype r] [DecidableEq r] (hcard : Fintype.card r ≤ Fintype.card d)
    {A B : Matrix d r ℝ} (hB : B ∈ NormedSpace.metricProjSet (stiefelMatrixSet d r) A) :
    (Bᵀ * A).trace = ∑ k : Fin (Fintype.card r), A.toEuclideanLin.singularValues k := by
  obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le hcard A
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ A.toEuclideanLin.singularValues k
  have hσ : ∀ k, 0 ≤ σ k := fun k ↦ A.toEuclideanLin.singularValues_nonneg k
  obtain ⟨_, hact⟩ :=
    (mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD hU hV hVVt hσ hA).mp hB
  rw [trace_transpose_mul_of_thinSVD hA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < σ k
  · rw [hact k hk, real_inner_self_eq_norm_sq, norm_toLp_col_eq_one hU k, one_pow, mul_one]
  · simp [σ, le_antisymm (not_lt.mp hk) (hσ k)]

variable {ι d r : Type*} [Fintype ι] [Fintype d] [Fintype r] [DecidableEq r]

/-- **Thin-SVD polar factor characterization of `stiefelIAMSet`**: when
`Fintype.card r ≤ Fintype.card d`, `xBar ∈ stiefelIAMSet X` if and only if `xBar = U * Vᵀ` for
some thin singular value decomposition `stiefelTupleMean X = U * diagonal σ * Vᵀ` with
`U.IsOrthonormalCols`, `V.IsOrthonormalCols`, and `V * Vᵀ = 1`. -/
theorem mem_stiefelIAMSet_iff_exists_thinSVD (hcard : Fintype.card r ≤ Fintype.card d)
    {X : ι → Matrix d r ℝ} {xBar : Matrix d r ℝ} :
    xBar ∈ stiefelIAMSet X ↔
      ∃ (U : Matrix d (Fin (Fintype.card r)) ℝ) (V : Matrix r (Fin (Fintype.card r)) ℝ),
        U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧
          stiefelTupleMean X = U * Matrix.diagonal (fun k : Fin (Fintype.card r) ↦
            (stiefelTupleMean X).toEuclideanLin.singularValues k) * Vᵀ ∧
          xBar = U * Vᵀ := by
  let A := stiefelTupleMean X
  let σ : Fin (Fintype.card r) → ℝ := fun k ↦ A.toEuclideanLin.singularValues k
  have hσ : ∀ k, 0 ≤ σ k := fun k ↦ A.toEuclideanLin.singularValues_nonneg k
  refine ⟨fun hxBar ↦ ?_, fun ⟨U, V, hU, hV, hVVt, hSVD, hxBar⟩ ↦ ?_⟩
  · obtain ⟨U, V, hU, hV, hVVt, hA, _⟩ := exists_thinSVD_of_card_le hcard A
    obtain ⟨hxBar_st, hact⟩ :=
      (mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD hU hV hVVt hσ hA).mp hxBar
    let U' : Matrix d (Fin (Fintype.card r)) ℝ := xBar * V
    have hU' : U'.IsOrthonormalCols := by
      rw [isOrthonormalCols_iff, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc xBarᵀ xBar V,
        isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hxBar_st), Matrix.one_mul,
        isOrthonormalCols_iff.mp hV]
    have hU'_diag : U' * Matrix.diagonal σ = U * Matrix.diagonal σ := by
      ext i k; rw [mul_diagonal, mul_diagonal]
      by_cases hk : 0 < σ k
      · have hcol : U' i k = U i k := by
          simpa [U', Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (hact k hk) i
        rw [hcol]
      · simp [le_antisymm (not_lt.mp hk) (hσ k)]
    exact ⟨U', V, hU', hV, hVVt, by rw [hU'_diag, ← hA],
      by dsimp only [U']; rw [Matrix.mul_assoc, hVVt, Matrix.mul_one]⟩
  · rw [mem_stiefelIAMSet_iff, hxBar]
    exact mul_transpose_mem_metricProjSet_stiefelMatrixSet hU hV hVVt hσ hSVD

variable [Nonempty ι]

/-- For `Nonempty ι` and `∀ i, X i ∈ stiefelMatrixSet d r`, the Euclidean mean
`stiefelTupleMean X` has spectral norm at most `1`. -/
theorem spectralNorm_stiefelTupleMean_le_one {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) : spectralNorm (stiefelTupleMean X) ≤ 1 := by
  rw [stiefelTupleMean_def, spectralNorm_smul, abs_of_nonneg (by positivity)]
  calc (Fintype.card ι : ℝ)⁻¹ * spectralNorm (∑ i : ι, X i)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, spectralNorm (X i) :=
        mul_le_mul_of_nonneg_left (spectralNorm_sum_le Finset.univ X) (by positivity)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ (mem_stiefelMatrixSet_iff.mp (hX i)).spectralNorm_le_one)
          (by positivity)
    _ = 1 := by simp

/-- Every singular value of `stiefelTupleMean X` for a Stiefel tuple (`Nonempty ι`,
`∀ i, X i ∈ stiefelMatrixSet d r`) is at most `1`. -/
theorem singularValues_stiefelTupleMean_le_one {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (k : Fin (Fintype.card r)) :
    (stiefelTupleMean X).toEuclideanLin.singularValues k ≤ 1 :=
  ((stiefelTupleMean X).singularValue_antitone (Nat.zero_le k)).trans <|
    (singularValue_zero_eq_spectralNorm _).trans_le (spectralNorm_stiefelTupleMean_le_one hX)

/-- Average squared distance from a Stiefel tuple `X` (`Nonempty ι`) to any
`Y ∈ stiefelMatrixSet d r` reduces to `2 * |r| - 2 * (Yᵀ * stiefelTupleMean X).trace`. -/
theorem inv_card_mul_sum_norm_sub_sq_eq {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) {Y : Matrix d r ℝ} (hY : Y ∈ stiefelMatrixSet d r) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - Y‖ ^ 2 =
      2 * (Fintype.card r : ℝ) - 2 * (Yᵀ * stiefelTupleMean X).trace := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : ι, ‖X i - Y‖ ^ 2 =
      2 * (Fintype.card r : ℝ) - 2 * (Yᵀ * X i).trace := fun i ↦ by
    rw [frobenius_dist_sq_eq_of_stiefelMatrixSet (X i) hY,
      frobenius_norm_sq_of_mem_stiefelMatrixSet (hX i)]
    ring
  have htr : (Yᵀ * stiefelTupleMean X).trace =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (Yᵀ * X i).trace := by
    rw [stiefelTupleMean_def, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, htr]
  field_simp [hcard]; rw [← Finset.mul_sum]; ring

/-- **Exact singular-value dispersion identity**: for `Nonempty ι`,
`∀ i, X i ∈ stiefelMatrixSet d r`, and any `xBar ∈ stiefelIAMSet X`,
`(Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖X i - xBar‖ ^ 2 =`
`2 * ∑ k, (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k)`. -/
theorem sum_norm_sub_sq_eq_two_mul_sum_one_sub_singularValues {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) {xBar : Matrix d r ℝ}
    (hxBar : xBar ∈ stiefelIAMSet X) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - xBar‖ ^ 2 =
      2 * ∑ k : Fin (Fintype.card r),
        (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard := (mem_stiefelMatrixSet_iff.mp (hX i₀)).card_le
  rw [inv_card_mul_sum_norm_sub_sq_eq hX (stiefelIAMSet_subset_stiefelMatrixSet X hxBar),
    trace_transpose_mul_eq_sum_singularValues_of_mem_metricProjSet hcard hxBar,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Exact singular-value formula for `stiefelConsensusDistSq`**: for `Nonempty ι` and
`∀ i, X i ∈ stiefelMatrixSet d r`,
`stiefelConsensusDistSq X =`
`2 * ∑ k, (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k)`. -/
theorem stiefelConsensusDistSq_eq_two_mul_sum_one_sub_singularValues {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) :
    stiefelConsensusDistSq X =
      2 * ∑ k : Fin (Fintype.card r),
        (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k) := by
  obtain ⟨xBar, hxBar⟩ := stiefelIAMSet_nonempty_of_mem hX
  rw [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hxBar,
    sum_norm_sub_sq_eq_two_mul_sum_one_sub_singularValues hX hxBar]

/-- **Singular-value lower bound via `stiefelConsensusDistSq`**: for `Nonempty ι` and
`∀ i, X i ∈ stiefelMatrixSet d r`, every singular value of `stiefelTupleMean X` satisfies
`1 - stiefelConsensusDistSq X / 2 ≤ (stiefelTupleMean X).toEuclideanLin.singularValues k`. -/
theorem one_sub_half_stiefelConsensusDistSq_le_singularValues {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (k : Fin (Fintype.card r)) :
    1 - stiefelConsensusDistSq X / 2 ≤
      (stiefelTupleMean X).toEuclideanLin.singularValues k := by
  have hsingle : 1 - (stiefelTupleMean X).toEuclideanLin.singularValues k ≤
      ∑ j : Fin (Fintype.card r),
        (1 - (stiefelTupleMean X).toEuclideanLin.singularValues j) :=
    Finset.single_le_sum
      (f := fun j : Fin (Fintype.card r) ↦
        1 - (stiefelTupleMean X).toEuclideanLin.singularValues j)
      (fun j _ ↦ sub_nonneg.mpr (singularValues_stiefelTupleMean_le_one hX j))
      (Finset.mem_univ k)
  linarith [stiefelConsensusDistSq_eq_two_mul_sum_one_sub_singularValues hX]

/-- If `stiefelConsensusDistSq X ≤ c`, then every singular value of `stiefelTupleMean X` is at
least `1 - c / 2`. -/
theorem one_sub_div_two_le_singularValues_stiefelTupleMean {X : ι → Matrix d r ℝ} {c : ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hc : stiefelConsensusDistSq X ≤ c)
    (k : Fin (Fintype.card r)) :
    1 - c / 2 ≤ (stiefelTupleMean X).toEuclideanLin.singularValues k :=
  (by linarith : 1 - c / 2 ≤ 1 - stiefelConsensusDistSq X / 2).trans
    (one_sub_half_stiefelConsensusDistSq_le_singularValues hX k)

/-- **Full column rank of `stiefelTupleMean X` below the dispersion threshold `2`**: when
`Nonempty ι`, `∀ i, X i ∈ stiefelMatrixSet d r`, and `stiefelConsensusDistSq X < 2`,
`(stiefelTupleMean X).rank = Fintype.card r`. -/
theorem rank_stiefelTupleMean_eq_card_of_stiefelConsensusDistSq_lt_two {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hlt : stiefelConsensusDistSq X < 2) :
    (stiefelTupleMean X).rank = Fintype.card r :=
  rank_eq_card_of_pos_singularValues fun k ↦
    lt_of_lt_of_le (by linarith) (one_sub_half_stiefelConsensusDistSq_le_singularValues hX k)

/-- **Uniqueness of the induced arithmetic mean below the dispersion threshold `2`**: when
`Nonempty ι`, `∀ i, X i ∈ stiefelMatrixSet d r`, and `stiefelConsensusDistSq X < 2`,
`stiefelIAMSet X = {stiefelPolarIAM X}`. -/
theorem stiefelIAMSet_eq_singleton_stiefelPolarIAM {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hlt : stiefelConsensusDistSq X < 2) :
    stiefelIAMSet X = {stiefelPolarIAM X} := by
  rw [stiefelIAMSet_def, stiefelPolarIAM_def, stiefelPolarFactor_def]
  exact metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor
    (rank_stiefelTupleMean_eq_card_of_stiefelConsensusDistSq_lt_two hX hlt)

/-- Below the dispersion threshold `2`, `stiefelPolarIAM X` belongs to `stiefelMatrixSet d r`. -/
theorem stiefelPolarIAM_mem_stiefelMatrixSet {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hlt : stiefelConsensusDistSq X < 2) :
    stiefelPolarIAM X ∈ stiefelMatrixSet d r := by
  refine stiefelIAMSet_subset_stiefelMatrixSet X ?_
  rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX hlt]; exact Set.mem_singleton _

/-- Below the dispersion threshold `2`, every `xBar ∈ stiefelIAMSet X` equals `stiefelPolarIAM X`.
-/
theorem eq_stiefelPolarIAM_of_mem_stiefelIAMSet {X : ι → Matrix d r ℝ} {xBar : Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hlt : stiefelConsensusDistSq X < 2)
    (hxBar : xBar ∈ stiefelIAMSet X) : xBar = stiefelPolarIAM X := by
  rwa [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX hlt, Set.mem_singleton_iff] at hxBar

/-- Below the dispersion threshold `2`, `stiefelConsensusDistSq X` is attained at
`stiefelPolarIAM X`. -/
theorem stiefelConsensusDistSq_eq_inv_card_mul_sum_stiefelPolarIAM {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) (hlt : stiefelConsensusDistSq X < 2) :
    stiefelConsensusDistSq X =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖X i - stiefelPolarIAM X‖ ^ 2 := by
  refine stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet ?_
  rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX hlt]; exact Set.mem_singleton _

/-- **Exact squared Frobenius gap between any IAM and the Euclidean mean**: for `Nonempty ι`,
`∀ i, X i ∈ stiefelMatrixSet d r`, and `xBar ∈ stiefelIAMSet X`,
`‖xBar - stiefelTupleMean X‖ ^ 2 =`
`∑ k, (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k) ^ 2`. -/
theorem norm_sub_stiefelTupleMean_sq_eq_sum_one_sub_singularValues_sq {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) {xBar : Matrix d r ℝ}
    (hxBar : xBar ∈ stiefelIAMSet X) :
    ‖xBar - stiefelTupleMean X‖ ^ 2 =
      ∑ k : Fin (Fintype.card r),
        (1 - (stiefelTupleMean X).toEuclideanLin.singularValues k) ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard := (mem_stiefelMatrixSet_iff.mp (hX i₀)).card_le
  obtain ⟨U, V, hU, hV, _, hA, _⟩ := exists_thinSVD_of_card_le hcard (stiefelTupleMean X)
  have hnormA : ‖stiefelTupleMean X‖ ^ 2 =
      ∑ k : Fin (Fintype.card r),
        ((stiefelTupleMean X).toEuclideanLin.singularValues k) ^ 2 := by
    conv_lhs => rw [hA]
    rw [Matrix.mul_assoc, hU.frobenius_norm_mul_left_eq,
      hV.frobenius_norm_mul_transpose_right, frobenius_norm_sq_diagonal]
  rw [norm_sub_rev,
    frobenius_dist_sq_eq_of_stiefelMatrixSet _ (stiefelIAMSet_subset_stiefelMatrixSet X hxBar),
    hnormA, trace_transpose_mul_eq_sum_singularValues_of_mem_metricProjSet hcard hxBar]
  have hcard_sum : (Fintype.card r : ℝ) = ∑ _k : Fin (Fintype.card r), (1 : ℝ) := by simp
  rw [hcard_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Sharp unconditional quadratic mean-gap bound**: for `Nonempty ι`,
`∀ i, X i ∈ stiefelMatrixSet d r`, and every `xBar ∈ stiefelIAMSet X`,
`‖xBar - stiefelTupleMean X‖ ≤ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i, ‖X i - xBar‖ ^ 2`. -/
theorem norm_sub_stiefelTupleMean_le_half_sum_sq {X : ι → Matrix d r ℝ}
    (hX : ∀ i, X i ∈ stiefelMatrixSet d r) {xBar : Matrix d r ℝ}
    (hxBar : xBar ∈ stiefelIAMSet X) :
    ‖xBar - stiefelTupleMean X‖ ≤
      (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ‖X i - xBar‖ ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let a : Fin (Fintype.card r) → ℝ :=
    fun k ↦ 1 - (stiefelTupleMean X).toEuclideanLin.singularValues k
  have ha : ∀ k, 0 ≤ a k :=
    fun k ↦ sub_nonneg.mpr (singularValues_stiefelTupleMean_le_one hX k)
  have hdisp : ∑ k : Fin (Fintype.card r), a k =
      (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ‖X i - xBar‖ ^ 2 := by
    have h := (inv_mul_eq_iff_eq_mul₀ hcard).mp
      (sum_norm_sub_sq_eq_two_mul_sum_one_sub_singularValues hX hxBar)
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero two_ne_zero hcard)]; linarith
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sub_stiefelTupleMean_sq_eq_sum_one_sub_singularValues_sq hX hxBar, ← hdisp]
  exact sum_sq_le_sq_sum_of_nonneg ha

/-- On `stiefelL2ConsensusBall δ₁` (`Nonempty ι`), every `xBar ∈ stiefelIAMSet X` satisfies
`‖xBar - stiefelTupleMean X‖ ≤ δ₁ ^ 2 / 2`. -/
theorem norm_sub_stiefelTupleMean_le_of_mem_stiefelL2ConsensusBall {δ₁ : ℝ} {X : ι → Matrix d r ℝ}
    {xBar : Matrix d r ℝ} (hX : X ∈ stiefelL2ConsensusBall δ₁) (hxBar : xBar ∈ stiefelIAMSet X) :
    ‖xBar - stiefelTupleMean X‖ ≤ δ₁ ^ 2 / 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ‖xBar - stiefelTupleMean X‖
      ≤ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ‖X i - xBar‖ ^ 2 :=
        norm_sub_stiefelTupleMean_le_half_sum_sq hX.1 hxBar
    _ ≤ (2 * (Fintype.card ι : ℝ))⁻¹ * ((Fintype.card ι : ℝ) * δ₁ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_norm_sub_sq_le_of_mem_stiefelL2ConsensusBall hX hxBar)
          (by positivity)
    _ = δ₁ ^ 2 / 2 := by field_simp [hcard]

/-- **Sharp dimension-free variance lower bound around `stiefelTupleMean` on
`stiefelL2ConsensusBall`**: for `Nonempty ι`, `X ∈ stiefelL2ConsensusBall δ₁`, and
`xBar ∈ stiefelIAMSet X`,
`(1 - δ₁ ^ 2 / 4) * ∑ i, ‖X i - xBar‖ ^ 2 ≤ ∑ i, ‖X i - stiefelTupleMean X‖ ^ 2`. -/
theorem mul_sum_norm_sub_sq_le_sum_norm_sub_stiefelTupleMean_sq {δ₁ : ℝ} {X : ι → Matrix d r ℝ}
    {xBar : Matrix d r ℝ} (hX : X ∈ stiefelL2ConsensusBall δ₁) (hxBar : xBar ∈ stiefelIAMSet X) :
    (1 - δ₁ ^ 2 / 4) * ∑ i : ι, ‖X i - xBar‖ ^ 2 ≤
      ∑ i : ι, ‖X i - stiefelTupleMean X‖ ^ 2 := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set S : ℝ := ∑ i : ι, ‖X i - xBar‖ ^ 2
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS_le : n⁻¹ * S ≤ δ₁ ^ 2 := by
    rw [inv_mul_le_iff₀ hn_pos]; exact sum_norm_sub_sq_le_of_mem_stiefelL2ConsensusBall hX hxBar
  have hgap : ‖stiefelTupleMean X - xBar‖ ≤ (2 * n)⁻¹ * S := by
    rw [norm_sub_rev]
    exact norm_sub_stiefelTupleMean_le_half_sum_sq hX.1 hxBar
  have hgap_sq : n * ‖stiefelTupleMean X - xBar‖ ^ 2 ≤ (δ₁ ^ 2 / 4) * S := by
    calc n * ‖stiefelTupleMean X - xBar‖ ^ 2
        ≤ n * ((2 * n)⁻¹ * S) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgap 2) hn_pos.le
      _ = (1 / 4) * (n * n⁻¹) * (n⁻¹ * S) * S := by rw [mul_inv]; ring
      _ = (1 / 4) * (n⁻¹ * S) * S := by rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
      _ ≤ (1 / 4) * δ₁ ^ 2 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le (by norm_num)) hS_nn
      _ = (δ₁ ^ 2 / 4) * S := by ring
  linarith [sum_norm_sub_stiefelTupleMean_sq_eq X xBar]

/-- **Sharp two-configuration IAM Lipschitz bound on `stiefelL2ConsensusBall`**: if `Nonempty ι`,
`X ∈ stiefelL2ConsensusBall δ₁`, `Y ∈ stiefelL2ConsensusBall δ₁`, and `δ₁ ^ 2 < 2`, then
`‖stiefelPolarIAM X - stiefelPolarIAM Y‖ ≤ (1 - δ₁ ^ 2 / 2)⁻¹ *`
`‖stiefelTupleMean X - stiefelTupleMean Y‖`. -/
theorem norm_stiefelPolarIAM_sub_le_inv_one_sub_half {δ₁ : ℝ} {X Y : ι → Matrix d r ℝ}
    (hX : X ∈ stiefelL2ConsensusBall δ₁) (hY : Y ∈ stiefelL2ConsensusBall δ₁) (hδ : δ₁ ^ 2 < 2) :
    ‖stiefelPolarIAM X - stiefelPolarIAM Y‖ ≤
      (1 - δ₁ ^ 2 / 2)⁻¹ * ‖stiefelTupleMean X - stiefelTupleMean Y‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard := (mem_stiefelMatrixSet_iff.mp (hX.1 i₀)).card_le
  have hα : 0 < 1 - δ₁ ^ 2 / 2 := by linarith
  have hli := norm_stiefelPolarFactor_sub_le hcard hα hα
    (one_sub_div_two_le_singularValues_stiefelTupleMean hX.1 hX.2)
    (one_sub_div_two_le_singularValues_stiefelTupleMean hY.1 hY.2)
  have hcoeff : 2 / ((1 - δ₁ ^ 2 / 2) + (1 - δ₁ ^ 2 / 2)) = (1 - δ₁ ^ 2 / 2)⁻¹ := by
    field_simp [hα.ne']; ring
  simpa only [stiefelPolarIAM_def, hcoeff] using hli

/-- Two-configuration IAM Lipschitz bound phrased directly for arbitrary members
`xBar ∈ stiefelIAMSet X` and `yBar ∈ stiefelIAMSet Y` when `X, Y ∈ stiefelL2ConsensusBall δ₁` and
`δ₁ ^ 2 < 2`. -/
theorem norm_sub_le_of_mem_stiefelIAMSet_of_mem_stiefelL2ConsensusBall {δ₁ : ℝ}
    {X Y : ι → Matrix d r ℝ} {xBar yBar : Matrix d r ℝ}
    (hX : X ∈ stiefelL2ConsensusBall δ₁) (hY : Y ∈ stiefelL2ConsensusBall δ₁)
    (hδ : δ₁ ^ 2 < 2) (hxBar : xBar ∈ stiefelIAMSet X) (hyBar : yBar ∈ stiefelIAMSet Y) :
    ‖xBar - yBar‖ ≤ (1 - δ₁ ^ 2 / 2)⁻¹ * ‖stiefelTupleMean X - stiefelTupleMean Y‖ := by
  have hltX : stiefelConsensusDistSq X < 2 := lt_of_le_of_lt hX.2 hδ
  have hltY : stiefelConsensusDistSq Y < 2 := lt_of_le_of_lt hY.2 hδ
  rw [eq_stiefelPolarIAM_of_mem_stiefelIAMSet hX.1 hltX hxBar,
    eq_stiefelPolarIAM_of_mem_stiefelIAMSet hY.1 hltY hyBar]
  exact norm_stiefelPolarIAM_sub_le_inv_one_sub_half hX hY hδ

end DispersionAndStability

/-! ### 3. General-dimension antipodal non-uniqueness and non-vacuity examples -/

section AntipodalNonUniqueness

/-- The Euclidean mean of the antipodal pair `(Q, -Q)` vanishes in any dimension. -/
theorem stiefelTupleMean_antipodal {d r : Type*} (Q : Matrix d r ℝ) :
    stiefelTupleMean (fun k : Fin 2 ↦ if k = 0 then Q else -Q) = 0 := by
  rw [stiefelTupleMean_def, Fin.sum_univ_two]
  simp

/-- The induced arithmetic mean set of the antipodal pair `(Q, -Q)` is the entire Stiefel manifold
`Matrix.stiefelMatrixSet d r`. -/
theorem stiefelIAMSet_antipodal {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (Q : Matrix d r ℝ) :
    stiefelIAMSet (fun k : Fin 2 ↦ if k = 0 then Q else -Q) = stiefelMatrixSet d r := by
  ext Y
  rw [mem_stiefelIAMSet_iff, stiefelTupleMean_antipodal]
  refine ⟨fun hY ↦ NormedSpace.metricProjSet_subset _ _ hY, fun hY ↦ ?_⟩
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨Y, hY⟩]
  refine ⟨hY, fun Z hZ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, zero_sub, zero_sub, norm_neg, norm_neg]
  exact le_of_eq <| (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (frobenius_norm_sq_of_mem_stiefelMatrixSet hY).trans
      (frobenius_norm_sq_of_mem_stiefelMatrixSet hZ).symm

/-- The squared consensus distance of an antipodal Stiefel pair `(Q, -Q)` equals
`2 * (Fintype.card r : ℝ)`. In particular, for `Fintype.card r = 1` it attains the uniqueness
threshold `2`. -/
theorem stiefelConsensusDistSq_antipodal {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) :
    stiefelConsensusDistSq (fun k : Fin 2 ↦ if k = 0 then Q else -Q) =
      2 * (Fintype.card r : ℝ) := by
  have hQ_iam : Q ∈ stiefelIAMSet (fun k : Fin 2 ↦ if k = 0 then Q else -Q) := by
    rw [stiefelIAMSet_antipodal]; exact hQ
  rw [stiefelConsensusDistSq_eq_of_mem_stiefelIAMSet hQ_iam, Fin.sum_univ_two]
  have h0 : (if (0 : Fin 2) = 0 then Q else -Q) - Q = 0 := by simp
  have h1 : (if (1 : Fin 2) = 0 then Q else -Q) - Q = (-2 : ℝ) • Q := by
    ext i j; simp; ring
  rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
    frobenius_norm_sq_of_mem_stiefelMatrixSet hQ, Fintype.card_fin]
  push_cast
  ring

/-- For `[Nonempty r]` and `Q ∈ stiefelMatrixSet d r`, the antipodal pair `(Q, -Q)` has no unique
induced arithmetic mean (both `Q` and `-Q` are distinct IAMs). -/
theorem not_unique_stiefelIAMSet_antipodal {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    [Nonempty r] {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) :
    ¬ ∃! Y, Y ∈ stiefelIAMSet (fun k : Fin 2 ↦ if k = 0 then Q else -Q) := by
  have hmQ : -Q ∈ stiefelMatrixSet d r := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    exact isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hQ)
  have hQ_iam : Q ∈ stiefelIAMSet (fun k : Fin 2 ↦ if k = 0 then Q else -Q) := by
    rw [stiefelIAMSet_antipodal]; exact hQ
  have hmQ_iam : -Q ∈ stiefelIAMSet (fun k : Fin 2 ↦ if k = 0 then Q else -Q) := by
    rw [stiefelIAMSet_antipodal]; exact hmQ
  have hne : Q ≠ -Q := by
    intro heq
    have hQ0 : Q = 0 := by
      ext i j
      have hij := congr_fun (congr_fun heq i) j
      simp only [Matrix.neg_apply] at hij
      simp only [Matrix.zero_apply]
      linarith
    have hnorm := frobenius_norm_sq_of_mem_stiefelMatrixSet hQ
    rw [hQ0, norm_zero, zero_pow two_ne_zero] at hnorm
    have hpos : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  rintro ⟨_, _, huniq⟩
  exact hne ((huniq Q hQ_iam).trans (huniq (-Q) hmQ_iam).symm)

/-- For `[Nonempty r]`, the polar IAM of the antipodal pair `(Q, -Q)` is `0` and therefore does not
belong to `Matrix.stiefelMatrixSet d r`. -/
theorem stiefelPolarIAM_antipodal_not_mem {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    [Nonempty r] (Q : Matrix d r ℝ) :
    stiefelPolarIAM (fun k : Fin 2 ↦ if k = 0 then Q else -Q) ∉ stiefelMatrixSet d r := by
  rw [stiefelPolarIAM_def, stiefelTupleMean_antipodal, stiefelPolarFactor_zero]
  intro h0
  have hnorm := frobenius_norm_sq_of_mem_stiefelMatrixSet h0
  rw [norm_zero, zero_pow two_ne_zero] at hnorm
  have hpos : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  linarith

private lemma mem_stiefel_col_fin2_fin1 {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then a else b) ∈
      stiefelMatrixSet (Fin 2) (Fin 1) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j
  change ∑ k : Fin 2, (if k = 0 then a else b) * (if k = 0 then a else b) = 1
  simp [Fin.sum_univ_two]; nlinarith [hab]

private lemma stiefelPolarFactor_pos_smul_of_mem {d r : Type*} [Fintype d] [Fintype r]
    [DecidableEq r] {Q : Matrix d r ℝ} (hQ : Q ∈ stiefelMatrixSet d r) {c : ℝ} (hc : 0 < c) :
    stiefelPolarFactor (c • Q) = Q := by
  have hpos : ∀ k : Fin (Fintype.card r), 0 < (c • Q).toEuclideanLin.singularValues k := fun k ↦ by
    let T := (c • Q).toEuclideanLin
    let ik : Fin (Module.finrank ℝ (EuclideanSpace ℝ r)) := ⟨k.1, by simp [finrank_euclideanSpace]⟩
    have hv := T.norm_apply_rightSingularBasis ik
    have hTx : T (T.rightSingularBasis ik) = c • Q.toEuclideanLin (T.rightSingularBasis ik) := by
      ext i; change ((c • Q) *ᵥ _) i = c * (Q *ᵥ _) i; rw [Matrix.smul_mulVec]; rfl
    rw [hTx, norm_smul, Real.norm_of_nonneg hc.le,
      (mem_stiefelMatrixSet_iff.mp hQ).norm_toEuclideanLin,
      T.rightSingularBasis.norm_eq_one ik, mul_one] at hv
    exact hv ▸ hc
  have hrank : (c • Q).rank = Fintype.card r := rank_eq_card_of_pos_singularValues hpos
  have hSVD : c • Q = Q * Matrix.diagonal (fun _ : r ↦ c) * (1 : Matrix r r ℝ)ᵀ := by
    rw [transpose_one, Matrix.mul_one]; ext i j; simp [mul_diagonal, mul_comm]
  have hmem := mul_transpose_mem_metricProjSet_stiefelMatrixSet (mem_stiefelMatrixSet_iff.mp hQ)
    isOrthonormalCols_one (by simp) (fun _ ↦ hc.le) hSVD
  rw [transpose_one, Matrix.mul_one, metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hrank,
    Set.mem_singleton_iff, ← stiefelPolarFactor_def] at hmem
  exact hmem.symm

-- Concrete antipodal sharpness check on `Fin 2 → Matrix (Fin 2) (Fin 1) ℝ` attaining threshold `2`.
example :
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then e₀ else -e₀
    (∀ k, X k ∈ stiefelMatrixSet (Fin 2) (Fin 1)) ∧ stiefelTupleMean X = 0 ∧
      stiefelConsensusDistSq X = 2 ∧ e₀ ∈ stiefelIAMSet X ∧ -e₀ ∈ stiefelIAMSet X ∧ e₀ ≠ -e₀ ∧
      (¬ ∃! Y, Y ∈ stiefelIAMSet X) ∧ stiefelPolarIAM X = 0 ∧
      stiefelPolarIAM X ∉ stiefelMatrixSet (Fin 2) (Fin 1) := by
  intro e₀ X
  have he₀ : e₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_col_fin2_fin1 (by norm_num)
  have hme₀ : -e₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    exact isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp he₀)
  have hX : ∀ k, X k ∈ stiefelMatrixSet (Fin 2) (Fin 1) := fun k ↦ by
    fin_cases k <;> simp [X, he₀, hme₀]
  have hmean : stiefelTupleMean X = 0 := stiefelTupleMean_antipodal e₀
  have hiam : stiefelIAMSet X = stiefelMatrixSet (Fin 2) (Fin 1) := stiefelIAMSet_antipodal e₀
  have hdist : stiefelConsensusDistSq X = 2 := by
    simpa [X] using stiefelConsensusDistSq_antipodal he₀
  have hne : e₀ ≠ -e₀ := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [e₀] at h00; linarith
  have hpolar : stiefelPolarIAM X = 0 := by rw [stiefelPolarIAM_def, hmean, stiefelPolarFactor_zero]
  exact ⟨hX, hmean, hdist, hiam.symm ▸ he₀, hiam.symm ▸ hme₀, hne,
    not_unique_stiefelIAMSet_antipodal he₀, hpolar, stiefelPolarIAM_antipodal_not_mem e₀⟩

-- Concrete non-vacuity and mean-gap sharpness check on `Fin 2 → Matrix (Fin 2) (Fin 1) ℝ`.
example :
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let uPos : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 1860 / 1861 else 61 / 1861
    let uNeg : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 1860 / 1861 else -61 / 1861
    let X : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then uPos else uNeg
    X ∈ stiefelConsensusRegion (1 / 30) (1 / 6) ∧
      X ∉ stiefelConsensusSet (Fin 2) (Fin 2) (Fin 1) ∧
      stiefelTupleMean X = (1860 / 1861 : ℝ) • e₀ ∧ stiefelPolarIAM X = e₀ ∧
      stiefelIAMSet X = {e₀} ∧ stiefelConsensusDistSq X = 2 / 1861 ∧
      ‖stiefelPolarIAM X - stiefelTupleMean X‖ =
        (2 * (Fintype.card (Fin 2) : ℝ))⁻¹ * ∑ k : Fin 2, ‖X k - stiefelPolarIAM X‖ ^ 2 := by
  intro e₀ uPos uNeg X
  have he₀ : e₀ ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_col_fin2_fin1 (by norm_num)
  have huPos : uPos ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_col_fin2_fin1 (by norm_num)
  have huNeg : uNeg ∈ stiefelMatrixSet (Fin 2) (Fin 1) := mem_stiefel_col_fin2_fin1 (by norm_num)
  have hX : ∀ k, X k ∈ stiefelMatrixSet (Fin 2) (Fin 1) := fun k ↦ by
    fin_cases k <;> simp [X, huPos, huNeg]
  have hnot_cons : X ∉ stiefelConsensusSet (Fin 2) (Fin 2) (Fin 1) := fun ⟨_, heq⟩ ↦ by
    have h10 := congr_fun (congr_fun (heq 0 1) 1) 0
    simp [X, uPos, uNeg] at h10; norm_num at h10
  have hmean : stiefelTupleMean X = (1860 / 1861 : ℝ) • e₀ := by
    ext i j; fin_cases j; rw [stiefelTupleMean_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [X, uPos, uNeg, e₀] <;> norm_num
  have hpolar : stiefelPolarIAM X = e₀ := by
    rw [stiefelPolarIAM_def, hmean]; exact stiefelPolarFactor_pos_smul_of_mem he₀ (by norm_num)
  have hn0 : ‖X 0 - e₀‖ ^ 2 = 2 / 1861 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [X, uPos, e₀]; norm_num
  have hn1 : ‖X 1 - e₀‖ ^ 2 = 2 / 1861 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [X, uNeg, e₀]; norm_num
  have hdist_le : stiefelConsensusDistSq X ≤ 2 / 1861 := by
    refine (stiefelConsensusDistSq_le_of_mem X he₀).trans_eq ?_
    rw [Fin.sum_univ_two, hn0, hn1]; norm_num
  have hdist_lt2 : stiefelConsensusDistSq X < 2 := lt_of_le_of_lt hdist_le (by norm_num)
  have hiam : stiefelIAMSet X = {e₀} := by
    rw [stiefelIAMSet_eq_singleton_stiefelPolarIAM hX hdist_lt2, hpolar]
  have hdist : stiefelConsensusDistSq X = 2 / 1861 := by
    rw [stiefelConsensusDistSq_eq_inv_card_mul_sum_stiefelPolarIAM hX hdist_lt2, hpolar,
      Fin.sum_univ_two, hn0, hn1]; norm_num
  have hL2 : X ∈ stiefelL2ConsensusBall (1 / 30) := by
    rw [mem_stiefelL2ConsensusBall_iff, hdist]; exact ⟨hX, by norm_num⟩
  have hLinf : X ∈ stiefelLinfConsensusBall (1 / 6) := by
    rw [mem_stiefelLinfConsensusBall_iff, hiam]
    refine ⟨hX, fun xBar hxBar k ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hxBar; subst hxBar
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    fin_cases k
    · simpa only [Fin.zero_eta, hn0] using (by norm_num : (2 / 1861 : ℝ) ≤ (1 / 6) ^ 2)
    · simpa only [Fin.mk_one, hn1] using (by norm_num : (2 / 1861 : ℝ) ≤ (1 / 6) ^ 2)
  have hgap_eq : ‖stiefelPolarIAM X - stiefelTupleMean X‖ =
      (2 * (Fintype.card (Fin 2) : ℝ))⁻¹ * ∑ k : Fin 2, ‖X k - stiefelPolarIAM X‖ ^ 2 := by
    rw [hpolar, hmean, Fin.sum_univ_two, hn0, hn1]
    have hsub : e₀ - (1860 / 1861 : ℝ) • e₀ = (1 / 1861 : ℝ) • e₀ := by
      rw [show (1 / 1861 : ℝ) = 1 - 1860 / 1861 by norm_num, sub_smul, one_smul]
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq := frobenius_norm_sq_of_mem_stiefelMatrixSet he₀
      simp only [Fintype.card_fin, Nat.cast_one] at hsq
      nlinarith [norm_nonneg e₀]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]; norm_num
  exact ⟨⟨hL2, hLinf⟩, hnot_cons, hmean, hpolar, hiam, hdist, hgap_eq⟩

end AntipodalNonUniqueness

end PaperLib.Optimization.StiefelConsensus
