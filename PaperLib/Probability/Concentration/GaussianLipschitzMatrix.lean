module

public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Concentration for Nonlinear Lipschitz Matrices and Gaussian Sup-Norms

This module develops four reusable concentration and matrix-algebra tools for Gaussian random
matrices and vectors under standard Lean axioms:

1. **Hadamard–rank-one matrix identity**: for any matrix `M` and vectors `a, b` over a commutative
   semiring, `M ⊙ vecMulVec a b = diagonal a * M * diagonal b` (and its `replicateCol` /
   `replicateRow` forms).
2. **Gaussian matrix operator-norm concentration**: the Euclidean operator norm on real `m × n`
   matrices is `1`-Lipschitz in the Frobenius (`ℓ²`) metric, has standard Gaussian expectation at
   most `√m + √n`, and satisfies sharp Gaussian concentration above `√m + √n` (and `1 + √(n / d)`
   after `1 / √d` scaling).
3. **Covering-net vector concentration and nonlinear Lipschitz matrix concentration**: volumetric
   `(1 / 4)`-nets of cardinality at most `9 ^ d` on the Euclidean unit sphere yield exponential
   Euclidean-norm tail bounds for vectors of independent sub-Gaussian coordinates, and a
   three-event conditioning argument proves operator-norm concentration for entrywise Lipschitz
   nonlinear transforms `(1 / √N) • σ(W * Z)` around their deterministic expectation.
4. **Standard Gaussian sup-norm tail and stochastic domination**: union bounds give the tail
   `2 * N * exp (-u ^ 2 / 2)` for `‖g‖_∞` under `stdGaussian (EuclideanSpace ℝ (Fin N))`, yielding
   the uniform stochastic domination `‖g‖_∞ ≺ √(2 * log N)`.

## Main declarations

* `Matrix.hadamard_vecMulVec`, `Matrix.hadamard_replicateCol_mul_replicateRow`,
  `Matrix.hadamard_col_mul_row`.
* `ProbabilityTheory.lipschitzWith_one_opNorm_stdGaussianMatrix`,
  `ProbabilityTheory.integral_opNorm_stdGaussianMatrix_le`,
  `ProbabilityTheory.measureReal_opNorm_stdGaussianMatrix_ge_le`,
  `ProbabilityTheory.measureReal_opNorm_scaledGaussianMatrix_ge_le`.
* `ProbabilityTheory.exists_finset_isCover_sphere_quarter`,
  `ProbabilityTheory.measureReal_norm_toLp_gt_le_of_iIndepFun`,
  `ProbabilityTheory.measureReal_norm_toLp_ge_le_of_iIndepFun`,
  `ProbabilityTheory.centeredNonlinearFeatureMatrix`,
  `ProbabilityTheory.centeredNonlinearFeatureMatrix_def`,
  `ProbabilityTheory.centeredNonlinearFeatureMatrix_apply`,
  `ProbabilityTheory.integral_scaled_entrywise_eq_const`,
  `ProbabilityTheory.measureReal_opNorm_entrywise_lipschitz_gaussianMatrix_gt_le`,
  `ProbabilityTheory.measureReal_opNorm_entrywise_lipschitz_gaussianMatrix_ge_le`.
* `ProbabilityTheory.measureReal_supAbs_stdGaussian_gt_le`,
  `ProbabilityTheory.measureReal_supAbs_stdGaussian_ge_le`,
  `ProbabilityTheory.isAsymptoticallyDominated_supAbs_stdGaussian`.
-/

public section

noncomputable section

/-! ### 1. Hadamard–Rank-One Matrix Identity -/

namespace Matrix

open scoped Matrix

/-- **Hadamard–rank-one identity (`vecMulVec` form)**: entrywise multiplication by the outer
product `vecMulVec a b` equals left and right multiplication by `diagonal a` and `diagonal b`. -/
theorem hadamard_vecMulVec {m n α : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring α]
    (M : Matrix m n α) (a : m → α) (b : n → α) :
    M ⊙ vecMulVec a b = diagonal a * M * diagonal b := by
  ext i j
  simp [hadamard_apply, vecMulVec_apply, diagonal_mul, mul_diagonal, mul_assoc, mul_left_comm]

/-- **Hadamard–rank-one identity (`replicateCol`–`replicateRow` form)**: entrywise multiplication
by `replicateCol ι a * replicateRow ι b` equals `diagonal a * M * diagonal b` for any unique
index type `ι`. -/
theorem hadamard_replicateCol_mul_replicateRow {m n ι α : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Unique ι] [DecidableEq m] [DecidableEq n] [CommSemiring α]
    (M : Matrix m n α) (a : m → α) (b : n → α) :
    M ⊙ (replicateCol ι a * replicateRow ι b) = diagonal a * M * diagonal b := by
  rw [← hadamard_vecMulVec M a b]
  congr 1
  ext i j
  simp [vecMulVec_apply, Matrix.mul_apply]

/-- **Hadamard–rank-one identity (`replicateCol` transpose form)**: entrywise multiplication by
`replicateCol ι a * (replicateCol ι b)ᵀ` equals `diagonal a * M * diagonal b` for any unique
index type `ι`. -/
theorem hadamard_col_mul_row {m n ι α : Type*} [Fintype m] [Fintype n]
    [Fintype ι] [Unique ι] [DecidableEq m] [DecidableEq n] [CommSemiring α]
    (M : Matrix m n α) (a : m → α) (b : n → α) :
    M ⊙ (replicateCol ι a * (replicateCol ι b)ᵀ) = diagonal a * M * diagonal b := by
  rw [transpose_replicateCol]
  exact hadamard_replicateCol_mul_replicateRow M a b

end Matrix

/-! ### 2. Gaussian Matrix Operator-Norm Concentration -/

namespace ProbabilityTheory

open MeasureTheory Real Set TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix NNReal RealInnerProductSpace

section GaussianMatrixConcentration

private lemma continuous_opNorm_toEuclideanLin (m n : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      ‖A.toEuclideanLin.toContinuousLinearMap‖) := by
  let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional φ)

private lemma measurable_opNorm_toEuclideanLin_of {α : Type*} [MeasurableSpace α] {m n : ℕ}
    {f : α → Fin m → Fin n → ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ ‖(Matrix.of (f a)).toEuclideanLin.toContinuousLinearMap‖) :=
  (continuous_opNorm_toEuclideanLin m n).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hf i j)

private lemma opNorm_toEuclideanLin_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤
      √(∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖A.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) * ‖x‖ ^ 2 := by
    change ‖A.toEuclideanLin x‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖(A.toEuclideanLin x) i‖ ^ 2
        = ∑ i : Fin m, (∑ j : Fin n, A i j * x j) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : Fin m, (∑ j : Fin n, A i j ^ 2) * ∑ j : Fin n, x j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
      _ = (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) * ∑ j : Fin n, ‖x j‖ ^ 2 := by
          rw [← Finset.sum_mul]; simp [Real.norm_eq_abs]
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt hnn]))

/-- The Euclidean operator norm on `m × n` real matrices is `1`-Lipschitz as a function of the
vectorized entries in `EuclideanSpace ℝ (Fin m × Fin n)`. -/
theorem lipschitzWith_one_opNorm_stdGaussianMatrix (m n : ℕ) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦
      ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ v (i, j)
  let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ w (i, j)
  have hdiff : ‖A.toEuclideanLin.toContinuousLinearMap - B.toEuclideanLin.toContinuousLinearMap‖ =
      ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
    congr 1; ext x i; simp [Matrix.toLpLin_apply]
  refine ((abs_norm_sub_norm_le _ _).trans_eq hdiff).trans
    ((opNorm_toEuclideanLin_le_frobenius (A - B)).trans_eq ?_)
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [A, B, Real.norm_eq_abs]

/-- **Expected operator norm of a standard Gaussian matrix**: for all `m, n : ℕ`,
`∫ G, ‖G‖_op ∂(stdGaussianMatrix m n) ≤ √m + √n`. -/
theorem integral_opNorm_stdGaussianMatrix_le (m n : ℕ) :
    ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n) ≤
      Real.sqrt m + Real.sqrt n := by
  have h := integral_opNorm_mul_mul_stdGaussianMatrix_le
    (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1m : ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2_opNorm_def] using (Matrix.l2_opNorm_one_le (n := Fin m) (𝕜 := ℝ))
  have h1n : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    simpa [Matrix.l2_opNorm_def] using (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
  have h1G (G : Matrix (Fin m) (Fin n) ℝ) :
      (1 : Matrix (Fin m) (Fin m) ℝ) * G * (1 : Matrix (Fin n) (Fin n) ℝ) = G := by simp
  simp_rw [h1G, Matrix.transpose_one, mul_one, Matrix.trace_one, Fintype.card_fin] at h
  exact h.trans (by linarith [mul_le_mul_of_nonneg_right h1m (Real.sqrt_nonneg n),
    mul_le_mul_of_nonneg_left h1n (Real.sqrt_nonneg m)])

/-- **Operator-norm upper tail of a standard Gaussian matrix**: for all `m, n : ℕ` and `0 ≤ t`,
`(stdGaussianMatrix m n).real {G | √m + √n + t ≤ ‖G‖_op} ≤ exp (-t ^ 2 / 2)`. -/
theorem measureReal_opNorm_stdGaussianMatrix_ge_le (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix m n).real
        {G : Matrix (Fin m) (Fin n) ℝ |
          Real.sqrt m + Real.sqrt n + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  let f : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun v ↦
    ‖(Matrix.of fun i j ↦ v (i, j)).toEuclideanLin.toContinuousLinearMap‖
  let toE : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun G ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix m n
  have hf_lip : LipschitzWith 1 f := lipschitzWith_one_opNorm_stdGaussianMatrix m n
  have hcomp (G : Matrix (Fin m) (Fin n) ℝ) :
      f (toE G) = ‖G.toEuclideanLin.toContinuousLinearMap‖ := rfl
  have hint_eq : ∫ v, f v ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin n)) =
      ∫ G, ‖G.toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix m n) := by
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hf_lip.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hcomp)
  have hint_le : ∫ v, f v ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin n)) ≤ √m + √n :=
    hint_eq.trans_le (integral_opNorm_stdGaussianMatrix_le m n)
  have hsub : {G : Matrix (Fin m) (Fin n) ℝ |
        √m + √n + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆
      toE ⁻¹' {v | t ≤ f v - ∫ w, f w ∂stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))} := by
    intro G hG; simp only [mem_preimage, mem_ofPred_eq] at hG ⊢; rw [hcomp G]; linarith
  refine (measureReal_mono hsub).trans ((hmp.measureReal_preimage
    (measurableSet_le measurable_const
      (hf_lip.continuous.measurable.sub measurable_const)).nullMeasurableSet).trans_le ?_)
  simpa using measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hf_lip ht

/-- **Operator-norm upper tail of a `1 / √d`-scaled Gaussian matrix**: for all `d, n : ℕ` and
`0 ≤ t`, `(scaledGaussianMatrix d n (1 / √d)).real {G | 1 + √(n / d) + t / √d ≤ ‖G‖_op} ≤
exp (-t ^ 2 / 2)`. -/
theorem measureReal_opNorm_scaledGaussianMatrix_ge_le (d n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d n (1 / Real.sqrt d)).real
        {G : Matrix (Fin d) (Fin n) ℝ |
          1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d ≤
            ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : {G : Matrix (Fin 0) (Fin n) ℝ |
        1 + √((n : ℝ) / (0 : ℕ)) + t / √(0 : ℕ) ≤
          ‖G.toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
      ext G
      have h0 : G.toEuclideanLin.toContinuousLinearMap = 0 := by ext v i; exact Fin.elim0 i
      simp [h0]
    rw [hempty, measureReal_empty]; positivity
  · have hd_pos : (0 : ℝ) < Real.sqrt d :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))
    have hnorm (G : Matrix (Fin d) (Fin n) ℝ) :
        ‖((1 / Real.sqrt d) • G).toEuclideanLin.toContinuousLinearMap‖ =
          (1 / Real.sqrt d) * ‖G.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [show ((1 / Real.sqrt d) • G).toEuclideanLin.toContinuousLinearMap =
          (1 / Real.sqrt d) • G.toEuclideanLin.toContinuousLinearMap by
        ext v i; simp [Matrix.toLpLin_apply],
        norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hd_pos.le)]
    have hpre : (fun G : Matrix (Fin d) (Fin n) ℝ ↦ (1 / Real.sqrt d) • G) ⁻¹'
          {H | 1 + √((n : ℝ) / d) + t / √d ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖} =
        {G | √d + √n + t ≤ ‖G.toEuclideanLin.toContinuousLinearMap‖} := by
      ext G; simp only [mem_preimage, mem_ofPred_eq, hnorm]
      have hid : 1 + √((n : ℝ) / d) + t / √d = (1 / Real.sqrt d) * (√d + √n + t) := by
        rw [Real.sqrt_div (Nat.cast_nonneg n) d]; field_simp [hd_pos.ne']
      rw [hid, mul_le_mul_iff_right₀ (one_div_pos.mpr hd_pos)]
    rw [scaledGaussianMatrix_def, map_measureReal_apply
      (continuous_const_smul (1 / Real.sqrt d)).measurable
      (measurableSet_le measurable_const (continuous_opNorm_toEuclideanLin d n).measurable), hpre]
    exact measureReal_opNorm_stdGaussianMatrix_ge_le d n ht

end GaussianMatrixConcentration

/-! ### 3. Covering-Net Vector Concentration and Nonlinear Lipschitz Matrix Concentration -/

section SubgaussianVectorConcentration

/-- **Volumetric `(1 / 4)`-net on the Euclidean unit sphere**: `EuclideanSpace ℝ (Fin d)` admits
a `(1 / 4)`-cover of the unit sphere consisting of at most `9 ^ d` points of the sphere. -/
theorem exists_finset_isCover_sphere_quarter (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N ∧
      (N.card : ℝ) ≤ (9 : ℝ) ^ d := by
  obtain ⟨N, hsub, hcov, hcard⟩ := TauCeti.exists_finset_isCover_sphere
    (E := EuclideanSpace ℝ (Fin d)) (η := (1 / 4 : ℝ≥0)) (by norm_num)
  refine ⟨N, hsub, hcov, hcard.trans_eq ?_⟩
  rw [finrank_euclideanSpace_fin]; norm_num

private lemma nine_pow_mul_exp_neg_le_one (n : ℕ) :
    (9 : ℝ) ^ n * Real.exp (-(9 / 2 : ℝ) * n) ≤ 1 := by
  have hexp92 : (9 : ℝ) ≤ Real.exp (9 / 2) := by
    have hsq := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (9 / 4 : ℝ)] : (13 / 4 : ℝ) ≤ Real.exp (9 / 4)) 2
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
  have hbase : (9 : ℝ) * Real.exp (-(9 / 2 : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hexp92
  exact (le_of_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)).trans
    ((pow_le_pow_left₀ (by positivity) hbase n).trans_eq (one_pow n))

private lemma exists_inner_ge_of_quarter_cover_unit {n : ℕ}
    {N : Finset (EuclideanSpace ℝ (Fin n))}
    (hcov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) N)
    {v : EuclideanSpace ℝ (Fin n)} (hv : 0 < ‖v‖) :
    ∃ u ∈ N, (3 / 4 : ℝ) * ‖v‖ ≤ ⟪u, v⟫_ℝ := by
  let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hv)
  obtain ⟨u, huN, hwu⟩ := hcov.exists_norm_sub_le hw
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have hinner_wu : ⟪w - u, w⟫_ℝ ≤ 1 / 4 :=
    (real_inner_le_norm (w - u) w).trans (by rw [hw_norm, mul_one]; simpa using hwu)
  have huw : (3 / 4 : ℝ) ≤ ⟪u, w⟫_ℝ := by
    have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    have hsub : ⟪w - u, w⟫_ℝ = ⟪w, w⟫_ℝ - ⟪u, w⟫_ℝ := inner_sub_left w u w
    linarith
  have huv : ⟪u, v⟫_ℝ = ‖v‖ * ⟪u, w⟫_ℝ := by
    have hv_eq : v = ‖v‖ • w := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
    conv_lhs => rw [hv_eq, real_inner_smul_right]
  exact ⟨u, huN, by rw [huv]; nlinarith [norm_nonneg v]⟩

private lemma hasSubgaussianMGF_inner_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) {K : ℝ≥0}
    (hX : ∀ j, HasSubgaussianMGF (X j) (K ^ 2) P) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, u j * X j ω) (K ^ 2) P := by
  have hindep_mul : iIndepFun (fun j ω ↦ u j * X j ω) P :=
    hindep.comp (fun j x ↦ u j * x) (fun _ ↦ measurable_const.mul measurable_id)
  let w : Fin n → ℝ≥0 := fun j ↦ NNReal.mk ((u j) ^ 2) (sq_nonneg _)
  have hsub := HasSubgaussianMGF.sum_of_iIndepFun hindep_mul (s := Finset.univ)
    (c := fun j ↦ w j * K ^ 2) fun j _ ↦ (hX j).const_mul (u j)
  have hsum_c : (∑ j : Fin n, w j * K ^ 2) = K ^ 2 := by
    rw [← Finset.sum_mul]
    have hw1 : (∑ j : Fin n, w j) = 1 := by
      apply NNReal.coe_injective
      simp only [w, NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_one]
      have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      have hsq := EuclideanSpace.norm_sq_eq u; rw [hu1, one_pow] at hsq
      simpa [Real.norm_eq_abs] using hsq.symm
    rw [hw1, one_mul]
  rwa [hsum_c] at hsub

/-- **Sub-Gaussian Euclidean vector-norm concentration (nonstrict tail, `0 < K`)**:
if `X : Fin n → Ω → ℝ` are mutually independent with `HasSubgaussianMGF (X j) (K ^ 2) P` and
`0 < K`, then for all `t ≥ 0`,
`P.real {ω | 4 * K * (√n + t) ≤ ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ≤ 2 * exp (-(9 / 2) * t ^ 2)`. -/
theorem measureReal_norm_toLp_ge_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) {K : ℝ≥0} (hK : 0 < K)
    (hX : ∀ j, HasSubgaussianMGF (X j) (K ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 4 * (K : ℝ) * (Real.sqrt n + t) ≤ ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ≤
      2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hn : n = 0
  · subst hn
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact measureReal_le_one.trans (by norm_num)
    · have hempty : {ω | 4 * (K : ℝ) * (√(0 : ℕ) + t) ≤
          ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} = ∅ := by
        ext ω; have hKpos : (0 : ℝ) < K := hK
        have h0 : ‖WithLp.toLp 2 (fun j : Fin 0 ↦ X j ω)‖ = 0 := by
          rw [show (fun j : Fin 0 ↦ X j ω) = 0 from Subsingleton.elim _ 0]; simp
        simp only [Nat.cast_zero, Real.sqrt_zero, zero_add, mem_ofPred_eq, h0,
          mem_empty_iff_false, iff_false, not_le]; positivity
      rw [hempty, measureReal_empty]; positivity
  · have hKpos : (0 : ℝ) < K := hK
    obtain ⟨N, hNsub, hNcov, hNcard⟩ := exists_finset_isCover_sphere_quarter n
    let ε : ℝ := 4 * (K : ℝ) * (√n + t)
    have hε_pos : 0 < ε := by
      have : (0 : ℝ) < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      positivity
    have hsub : {ω | ε ≤ ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ⊆
        ⋃ u ∈ N, {ω | (3 / 4 : ℝ) * ε ≤ ∑ j : Fin n, u j * X j ω} := by
      intro ω hω; rw [mem_ofPred_eq] at hω
      obtain ⟨u, huN, hu⟩ := exists_inner_ge_of_quarter_cover_unit hNcov (lt_of_lt_of_le hε_pos hω)
      refine mem_iUnion₂.mpr ⟨u, huN, ?_⟩; rw [mem_ofPred_eq]
      have hinner : ⟪u, WithLp.toLp 2 (fun j ↦ X j ω)⟫_ℝ = ∑ j : Fin n, u j * X j ω := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
      linarith
    have hterm (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ N) :
        P.real {ω | (3 / 4 : ℝ) * ε ≤ ∑ j : Fin n, u j * X j ω} ≤
          Real.exp (-(9 / 2 : ℝ) * n) * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
      have htail := (hasSubgaussianMGF_inner_unit hindep hX (hNsub hu)).measure_ge_le
        (show 0 ≤ (3 / 4 : ℝ) * ε by positivity)
      have hexp : -((3 / 4 : ℝ) * ε) ^ 2 / (2 * ((K ^ 2 : ℝ≥0) : ℝ)) ≤
          -(9 / 2 : ℝ) * n + -(9 / 2 : ℝ) * t ^ 2 := by
        have hstep : -((3 / 4 : ℝ) * ε) ^ 2 / (2 * ((K ^ 2 : ℝ≥0) : ℝ)) =
            -(9 / 2 : ℝ) * (√n + t) ^ 2 := by dsimp [ε]; field_simp [hKpos.ne']; ring
        have hsq : (n : ℝ) + t ^ 2 ≤ (√n + t) ^ 2 := by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n, ht]
        rw [hstep]; linarith
      exact htail.trans ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _))
    have hsum : P.real {ω | ε ≤ ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ≤
        (N.card : ℝ) * (Real.exp (-(9 / 2 : ℝ) * n) * Real.exp (-(9 / 2 : ℝ) * t ^ 2)) :=
      (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le N _).trans
        ((Finset.sum_le_sum fun u hu ↦ hterm u hu).trans_eq (by simp)))
    have h2 : (9 : ℝ) ^ n * (Real.exp (-(9 / 2 : ℝ) * n) * Real.exp (-(9 / 2 : ℝ) * t ^ 2)) ≤
        2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (nine_pow_mul_exp_neg_le_one n) (by positivity)).trans
        (by linarith only [Real.exp_pos (-(9 / 2 : ℝ) * t ^ 2)])
    exact hsum.trans ((mul_le_mul_of_nonneg_right hNcard (by positivity)).trans h2)

/-- **Sub-Gaussian Euclidean vector-norm concentration (strict tail, valid for all `K ≥ 0`)**:
if `X : Fin n → Ω → ℝ` are mutually independent with `HasSubgaussianMGF (X j) (K ^ 2) P`, then
for all `t ≥ 0`,
`P.real {ω | 4 * K * (√n + t) < ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ≤ 2 * exp (-(9 / 2) * t ^ 2)`. -/
theorem measureReal_norm_toLp_gt_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) {K : ℝ≥0}
    (hX : ∀ j, HasSubgaussianMGF (X j) (K ^ 2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 4 * (K : ℝ) * (Real.sqrt n + t) < ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} ≤
      2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hK : K = 0
  · subst hK
    have hae : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (fun j ↦ X j ω)‖ = 0 := by
      filter_upwards [ae_all_iff.mpr fun j ↦ by
        have hj := hX j; rw [sq, zero_mul] at hj; exact hj.ae_eq_zero_of_hasSubgaussianMGF_zero]
        with ω hω
      rw [show (fun j ↦ X j ω) = 0 from funext hω]; simp
    have hnull : P.real {ω | 4 * ((0 : ℝ≥0) : ℝ) * (√n + t) <
        ‖WithLp.toLp 2 (fun j ↦ X j ω)‖} = 0 :=
      measureReal_mono_null (fun ω hω ↦ by
        simp only [NNReal.coe_zero, mul_zero, zero_mul, mem_ofPred_eq] at hω; exact hω.ne')
        ((measureReal_eq_zero_iff (measure_ne_top P _)).mpr (ae_iff.mp hae)) (measure_ne_top P _)
    rw [hnull]; positivity
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
      (measureReal_norm_toLp_ge_le_of_iIndepFun hindep (pos_iff_ne_zero.mpr hK) hX ht)

end SubgaussianVectorConcentration

section NonlinearMatrixConcentration

open scoped Matrix.Norms.L2Operator

/-- Centered entrywise nonlinear random feature matrix
`(1 / √N) • σ(W * Z) - E[(1 / √N) • σ(W * Z)]` under `W ~ stdGaussianMatrix N d` and
`Z ~ scaledGaussianMatrix d n (1 / √d)`. -/
def centeredNonlinearFeatureMatrix (σ : ℝ → ℝ) (N d n : ℕ)
    (p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  (1 / Real.sqrt N) • Matrix.of (fun i j ↦ σ ((p.1 * p.2) i j)) -
    ∫ q, (1 / Real.sqrt N) • Matrix.of (fun i j ↦ σ ((q.1 * q.2) i j))
      ∂((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d)))

/-- Definitional unfolding of `centeredNonlinearFeatureMatrix`. -/
theorem centeredNonlinearFeatureMatrix_def (σ : ℝ → ℝ) (N d n : ℕ)
    (p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :
    centeredNonlinearFeatureMatrix σ N d n p =
      (1 / Real.sqrt N) • Matrix.of (fun i j ↦ σ ((p.1 * p.2) i j)) -
        ∫ q, (1 / Real.sqrt N) • Matrix.of (fun i j ↦ σ ((q.1 * q.2) i j))
          ∂((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))) := (rfl)

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma measurePreserving_submatrix_swap_rows_stdGaussianMatrix (m k : ℕ) (i i' : Fin m) :
    MeasurePreserving (fun W : Matrix (Fin m) (Fin k) ℝ ↦ W.submatrix (Equiv.swap i i') id)
      (stdGaussianMatrix m k) (stdGaussianMatrix m k) := by
  let e : (Fin m × Fin k) ≃ (Fin m × Fin k) := (Equiv.swap i i').prodCongr (Equiv.refl (Fin k))
  have hpi := measurePreserving_piCongrLeft (fun _ : Fin m × Fin k ↦ gaussianReal 0 1) e
  have hcomp := ((measurePreserving_of_pi_stdGaussianMatrix m k).comp hpi).comp
    (measurePreserving_entry_stdGaussianMatrix m k)
  convert hcomp using 1
  funext W; ext a b
  simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
    Equiv.symm_swap]

private lemma measurePreserving_submatrix_swap_cols_scaledGaussianMatrix (k n : ℕ) (c : ℝ)
    (j j' : Fin n) :
    MeasurePreserving (fun Z : Matrix (Fin k) (Fin n) ℝ ↦ Z.submatrix id (Equiv.swap j j'))
      (scaledGaussianMatrix k n c) (scaledGaussianMatrix k n c) := by
  let e : (Fin k × Fin n) ≃ (Fin k × Fin n) := (Equiv.refl (Fin k)).prodCongr (Equiv.swap j j')
  have hpi := measurePreserving_piCongrLeft (fun _ : Fin k × Fin n ↦ gaussianReal 0 1) e
  have hstd : MeasurePreserving
      (fun G : Matrix (Fin k) (Fin n) ℝ ↦ G.submatrix id (Equiv.swap j j'))
      (stdGaussianMatrix k n) (stdGaussianMatrix k n) := by
    convert ((measurePreserving_of_pi_stdGaussianMatrix k n).comp hpi).comp
      (measurePreserving_entry_stdGaussianMatrix k n) using 1
    funext G; ext a b
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
      Equiv.symm_swap]
  have hm : Measurable (fun Z : Matrix (Fin k) (Fin n) ℝ ↦ Z.submatrix id (Equiv.swap j j')) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hsmul : Measurable (fun G : Matrix (Fin k) (Fin n) ℝ ↦ c • G) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul Matrix.measurable_apply
  refine ⟨hm, ?_⟩
  rw [scaledGaussianMatrix_def, Measure.map_map hm hsmul,
    show ((fun Z : Matrix (Fin k) (Fin n) ℝ ↦ Z.submatrix id (Equiv.swap j j')) ∘
      (fun G ↦ c • G)) = (fun G ↦ c • G) ∘ (fun G ↦ G.submatrix id (Equiv.swap j j')) by
      funext G; ext a b; simp,
    ← Measure.map_map hsmul hstd.measurable, hstd.map_eq]

/-- Entrywise evaluation of `centeredNonlinearFeatureMatrix`. -/
@[simp]
theorem centeredNonlinearFeatureMatrix_apply (σ : ℝ → ℝ) (N d n : ℕ)
    (p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) (i : Fin N) (j : Fin n) :
    centeredNonlinearFeatureMatrix σ N d n p i j =
      (1 / Real.sqrt N) * σ ((p.1 * p.2) i j) -
        ∫ q, (1 / Real.sqrt N) * σ ((q.1 * q.2) i j)
          ∂((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))) := by
  let P : Measure (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    (stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))
  let F : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ → Matrix (Fin N) (Fin n) ℝ :=
    fun q ↦ (1 / Real.sqrt N) • Matrix.of (fun a b ↦ σ ((q.1 * q.2) a b))
  rw [centeredNonlinearFeatureMatrix_def]
  change (1 / Real.sqrt N) * σ ((p.1 * p.2) i j) - matrixEntryCLM i j (∫ q, F q ∂P) = _
  by_cases hint : Integrable (fun q ↦ (1 / Real.sqrt N) * σ ((q.1 * q.2) i j)) P
  · have hentry (a : Fin N) (b : Fin n) :
        Integrable (fun q ↦ (1 / Real.sqrt N) * σ ((q.1 * q.2) a b)) P := by
      let sw : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ →
          Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ :=
        fun q ↦ (q.1.submatrix (Equiv.swap a i) id, q.2.submatrix id (Equiv.swap b j))
      have hmp : MeasurePreserving sw P P :=
        (measurePreserving_submatrix_swap_rows_stdGaussianMatrix N d a i).prod
          (measurePreserving_submatrix_swap_cols_scaledGaussianMatrix d n (1 / Real.sqrt d) b j)
      rw [show (fun q ↦ (1 / Real.sqrt N) * σ ((q.1 * q.2) a b)) =
          (fun q ↦ (1 / Real.sqrt N) * σ ((q.1 * q.2) i j)) ∘ sw from
        funext fun q ↦ by simp [sw, Matrix.mul_apply, Matrix.submatrix_apply]]
      exact hmp.integrable_comp_of_integrable hint
    have hintF : Integrable F P := by
      have hsum : F = fun q ↦ ∑ a : Fin N, ∑ b : Fin n,
          ((1 / Real.sqrt N) * σ ((q.1 * q.2) a b)) • Matrix.single a b (1 : ℝ) :=
        funext fun q ↦ (Matrix.matrix_eq_sum_single (F q)).trans <|
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            ext r s; by_cases hr : r = a <;> by_cases hs : s = b <;>
              simp [F, Matrix.single_apply, hr, hs]
      rw [hsum]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hentry a b).smul_const _
    rw [← (matrixEntryCLM i j).integral_comp_comm hintF]; rfl
  · have hnotF : ¬ Integrable F P := fun hF ↦ hint ((matrixEntryCLM i j).integrable_comp hF)
    rw [integral_undef hnotF, integral_undef hint, map_zero]

private lemma measurePreserving_rows_stdGaussianMatrix (m k : ℕ) :
    MeasurePreserving (fun W : Matrix (Fin m) (Fin k) ℝ ↦ fun i : Fin m ↦ WithLp.toLp 2 (W i))
      (stdGaussianMatrix m k)
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  let e : ((_ : Fin m) × Fin k) ≃ Fin m × Fin k := Equiv.sigmaEquivProd (Fin m) (Fin k)
  have h1 := measurePreserving_piCongrLeft
    (fun _ : ((_ : Fin m) × Fin k) ↦ gaussianReal 0 1) e.symm
  have h2 := TauCeti.measurePreserving_piCurry
    (X := fun (_ : Fin m) (_ : Fin k) ↦ ℝ) (fun _ _ ↦ gaussianReal 0 1)
  have h3 := measurePreserving_pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)
    (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin k)))
    (fun _ ↦ ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩)
  have hcomp := (h3.comp (h2.comp h1)).comp (measurePreserving_entry_stdGaussianMatrix m k)
  convert hcomp using 1
  funext W i; ext j
  simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
    MeasurableEquiv.piCurry_apply, Sigma.curry]

private lemma measurePreserving_cols_stdGaussianMatrix (k n : ℕ) :
    MeasurePreserving
      (fun G : Matrix (Fin k) (Fin n) ℝ ↦ fun j : Fin n ↦ WithLp.toLp 2 fun r : Fin k ↦ G r j)
      (stdGaussianMatrix k n)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hT : MeasurePreserving (Matrix.transpose : Matrix (Fin k) (Fin n) ℝ → _)
      (stdGaussianMatrix k n) (stdGaussianMatrix n k) :=
    ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply,
      map_transpose_stdGaussianMatrix k n⟩
  exact (measurePreserving_rows_stdGaussianMatrix n k).comp hT

private lemma measurePreserving_row_col_prod (N d n : ℕ) (i : Fin N) (j : Fin n) :
    MeasurePreserving
      (fun q : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
        (WithLp.toLp 2 (q.1 i), WithLp.toLp 2 (fun k : Fin d ↦ q.2 k j)))
      ((stdGaussianMatrix N d).prod (stdGaussianMatrix d n))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
  ((measurePreserving_eval (fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).comp
    (measurePreserving_rows_stdGaussianMatrix N d)).prod
    ((measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) j).comp
      (measurePreserving_cols_stdGaussianMatrix d n))

/-- **Deterministic expectation of the scaled nonlinear feature matrix**: for any measurable
`σ : ℝ → ℝ`, the expectation of `(1 / √N) • σ(W * Z)` is `(m_d / √N) • (1_N * 1_nᵀ)` where
`m_d = 𝔼[σ(⟪w, (1 / √d) • z⟫)]` over independent `w, z ~ stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem integral_scaled_entrywise_eq_const {σ : ℝ → ℝ} (hσ : Measurable σ) (N d n : ℕ) :
    (∫ q, (1 / Real.sqrt N) • Matrix.of (fun i j ↦ σ ((q.1 * q.2) i j))
      ∂((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d)))) =
      ((∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ
          ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin d))))) / Real.sqrt N) •
        Matrix.of (fun (_ : Fin N) (_ : Fin n) ↦ (1 : ℝ)) := by
  let P : Measure (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    (stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))
  let E := EuclideanSpace ℝ (Fin d)
  let m_d : ℝ := ∫ p : E × E, σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ
    ∂((stdGaussian E).prod (stdGaussian E))
  have hscale : MeasurePreserving
      (fun q : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
        (q.1, (1 / Real.sqrt d) • q.2))
      ((stdGaussianMatrix N d).prod (stdGaussianMatrix d n)) P :=
    (MeasurePreserving.id (stdGaussianMatrix N d)).prod
      ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
          measurable_const.mul Matrix.measurable_apply,
        (scaledGaussianMatrix_def d n (1 / Real.sqrt d)).symm⟩
  ext i j
  have hcent : (∫ q, (1 / Real.sqrt N) • Matrix.of (fun a b ↦ σ ((q.1 * q.2) a b)) ∂P) i j =
      ∫ q, (1 / Real.sqrt N) * σ ((q.1 * q.2) i j) ∂P := by
    have happly := centeredNonlinearFeatureMatrix_apply σ N d n 0 i j
    rw [centeredNonlinearFeatureMatrix_def] at happly
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at happly
    linarith
  rw [hcent, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    show m_d / Real.sqrt N = (1 / Real.sqrt N) * m_d by ring, integral_const_mul]
  congr 1
  have hmul_meas : Measurable fun q : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      (q.1 * q.2) i j := by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have hL : ∫ q, σ ((q.1 * q.2) i j) ∂P =
      ∫ q, σ ⟪WithLp.toLp 2 (q.1 i), (1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ q.2 k j)⟫_ℝ
        ∂((stdGaussianMatrix N d).prod (stdGaussianMatrix d n)) := by
    rw [← hscale.map_eq, integral_map hscale.measurable.aemeasurable]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; congr 1
      rw [Matrix.mul_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [RCLike.inner_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · exact (hσ.comp hmul_meas).aestronglyMeasurable
  have hR : ∫ q, σ ⟪WithLp.toLp 2 (q.1 i), (1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ q.2 k j)⟫_ℝ
        ∂((stdGaussianMatrix N d).prod (stdGaussianMatrix d n)) = m_d := by
    have hmp := measurePreserving_row_col_prod N d n i j
    dsimp only [m_d]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    exact (hσ.comp (continuous_fst.inner
      ((continuous_const_smul (1 / Real.sqrt d)).comp continuous_snd)).measurable
      ).aestronglyMeasurable
  exact hL.trans hR

private noncomputable def condMeanScalar (σ : ℝ → ℝ) (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin d), σ ⟪w, z⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

private noncomputable def condMeanScalarPair (σ : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ
    ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin d))))

private noncomputable def nfmTerm1 (σ : ℝ → ℝ) (N d n : ℕ)
    (W : Matrix (Fin N) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  (1 / Real.sqrt N) • Matrix.of fun i j ↦
    σ ((W * Z) i j) - condMeanScalar σ d (WithLp.toLp 2 fun k : Fin d ↦ Z k j)

private noncomputable def nfmTerm2 (σ : ℝ → ℝ) (N d n : ℕ)
    (Z : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  (1 / Real.sqrt N) • Matrix.of fun (_ : Fin N) (j : Fin n) ↦
    condMeanScalar σ d (WithLp.toLp 2 fun k : Fin d ↦ Z k j) - condMeanScalarPair σ d

private lemma integrable_condMeanScalar_arg {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ σ ⟪w, z⟫_ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ σ ⟪w, z⟫_ℝ) :=
    hσ.continuous.comp (continuous_id.inner continuous_const)
  have hnorm : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm
  refine ((hnorm.const_mul ((L : ℝ) * ‖z‖)).add (integrable_const |σ 0|)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
  have hlip : |σ ⟪w, z⟫_ℝ - σ 0| ≤ (L : ℝ) * |⟪w, z⟫_ℝ| := by
    simpa [Real.dist_eq] using hσ.dist_le_mul ⟪w, z⟫_ℝ 0
  have htri : |σ ⟪w, z⟫_ℝ| ≤ |σ ⟪w, z⟫_ℝ - σ 0| + |σ 0| := by
    simpa [sub_add_cancel] using abs_add_le (σ ⟪w, z⟫_ℝ - σ 0) (σ 0)
  have hcs : |⟪w, z⟫_ℝ| ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
  rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left hcs L.coe_nonneg,
    show (L : ℝ) * ‖z‖ * ‖w‖ = (L : ℝ) * (‖w‖ * ‖z‖) by ring]

private lemma lipschitzWith_condMeanScalar {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (d : ℕ) : LipschitzWith L (condMeanScalar σ d) := by
  refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  let E := EuclideanSpace ℝ (Fin d)
  have hdiff : condMeanScalar σ d z - condMeanScalar σ d z' =
      ∫ w : E, (σ ⟪w, z⟫_ℝ - σ ⟪w, z'⟫_ℝ) ∂(stdGaussian E) :=
    (integral_sub (integrable_condMeanScalar_arg hσ d z)
      (integrable_condMeanScalar_arg hσ d z')).symm
  have habs_int : |∫ w : E, (σ ⟪w, z⟫_ℝ - σ ⟪w, z'⟫_ℝ) ∂(stdGaussian E)| ≤
      ∫ w : E, |σ ⟪w, z⟫_ℝ - σ ⟪w, z'⟫_ℝ| ∂(stdGaussian E) := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun w : E ↦ σ ⟪w, z⟫_ℝ - σ ⟪w, z'⟫_ℝ)
  have hpt : (fun w : E ↦ |σ ⟪w, z⟫_ℝ - σ ⟪w, z'⟫_ℝ|) ≤
      fun w : E ↦ (L : ℝ) * |⟪z - z', w⟫_ℝ| := fun w ↦ by
    simpa [Real.dist_eq, inner_sub_right, real_inner_comm] using
      hσ.dist_le_mul ⟪w, z⟫_ℝ ⟪w, z'⟫_ℝ
  have hmem : MemLp (fun w : E ↦ |⟪z - z', w⟫_ℝ|) 2 (stdGaussian E) :=
    (memLp_inner_stdGaussian (z - z') 2 (by simp)).abs
  have hL1L2 : ∫ w : E, |⟪z - z', w⟫_ℝ| ∂(stdGaussian E) ≤ ‖z - z'‖ := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem (memLp_const (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul,
      integral_sq_inner_stdGaussian] at hcs
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg _)).mp hcs
  exact hdiff ▸ habs_int.trans (((integral_mono ((integrable_condMeanScalar_arg hσ d z).sub
    (integrable_condMeanScalar_arg hσ d z')).abs ((hmem.integrable one_le_two).const_mul _) hpt
    ).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hL1L2 L.coe_nonneg))

private lemma opNorm_rankOne_const_row_le {N n : ℕ} (v : Fin n → ℝ) :
    ‖((1 / Real.sqrt N) • Matrix.of (fun (_ : Fin N) (j : Fin n) ↦ v j)
        ).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖WithLp.toLp 2 v‖ := by
  by_cases hN : N = 0
  · subst hN
    have h0 : ((1 / Real.sqrt (0 : ℕ)) • Matrix.of (fun (_ : Fin 0) (j : Fin n) ↦ v j)
        ).toEuclideanLin.toContinuousLinearMap = 0 := by ext x i; exact Fin.elim0 i
    rw [h0, norm_zero]; exact norm_nonneg _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsq : ‖((1 / Real.sqrt N) • Matrix.of (fun (_ : Fin N) (j : Fin n) ↦ v j)
        ).toEuclideanLin x‖ ^ 2 ≤ (‖WithLp.toLp 2 v‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord (i : Fin N) :
          ‖(((1 / Real.sqrt N) •
            Matrix.of (fun (_ : Fin N) (j : Fin n) ↦ v j)).toEuclideanLin x) i‖ ^ 2 =
            (1 / (N : ℝ)) * ⟪WithLp.toLp 2 v, x⟫_ℝ ^ 2 := by
        rw [show (((1 / Real.sqrt N) • Matrix.of (fun (_ : Fin N) (j : Fin n) ↦ v j)
            ).toEuclideanLin x) i = (1 / Real.sqrt N) * ⟪WithLp.toLp 2 v, x⟫_ℝ by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
            Matrix.of_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
          Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow, Real.sq_sqrt hN_pos.le]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul]
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (abs_real_inner_le_norm _ _) 2)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma opNorm_transpose_toEuclideanLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have h := Matrix.l2_opNorm_conjTranspose M
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma lipschitzWith_sum_mul_sigma_inner {d n : ℕ} {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (Z : Matrix (Fin d) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    LipschitzWith (L * ‖Z.toEuclideanLin.toContinuousLinearMap‖₊)
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ∑ j : Fin n, x j * σ ⟪w, WithLp.toLp 2 fun k : Fin d ↦ Z k j⟫_ℝ) := by
  let colZ (j : Fin n) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k : Fin d ↦ Z k j
  refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hsum_lip : |∑ j : Fin n, x j * σ ⟪w, colZ j⟫_ℝ -
      ∑ j : Fin n, x j * σ ⟪w', colZ j⟫_ℝ| ≤
      (L : ℝ) * ∑ j : Fin n, |x j| * |⟪w - w', colZ j⟫_ℝ| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    rw [← mul_sub, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq, inner_sub_left] using hσ.dist_le_mul _ _) (abs_nonneg _)
  have hcs_j : ∑ j : Fin n, |x j| * |⟪w - w', colZ j⟫_ℝ| ≤
      ‖Z.toEuclideanLin.toContinuousLinearMap‖ * ‖w - w'‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ |x j|) (fun j ↦ |⟪w - w', colZ j⟫_ℝ|)
    have hx_sq : ∑ j : Fin n, |x j| ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x; rw [hx1, one_pow] at h
      simpa [Real.norm_eq_abs] using h.symm
    have hZ_sq : ∑ j : Fin n, |⟪w - w', colZ j⟫_ℝ| ^ 2 = ‖Zᵀ.toEuclideanLin (w - w')‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq_abs, Real.norm_eq_abs, sq_abs,
        show ⟪w - w', colZ j⟫_ℝ = (Zᵀ.toEuclideanLin (w - w')) j by
          rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, colZ,
            RCLike.inner_apply]]
    rw [hx_sq, one_mul, hZ_sq] at hcs
    have hZop := (Zᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm (w - w')).trans_eq
      (by rw [opNorm_transpose_toEuclideanLin Z])
    have hsum_nn : 0 ≤ ∑ j : Fin n, |x j| * |⟪w - w', colZ j⟫_ℝ| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (sq_le_sq₀ hsum_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (hcs.trans (pow_le_pow_left₀ (norm_nonneg _) hZop 2))
  exact (hsum_lip.trans (mul_le_mul_of_nonneg_left hcs_j L.coe_nonneg)).trans_eq
    (by simp [NNReal.coe_mul, mul_assoc])

private lemma iIndepFun_comp_measurePreserving_pi {Ω E ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : ι → Measure E}
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (μ i)] {g : Ω → ι → E}
    (hg : MeasurePreserving g P (Measure.pi μ)) {F : E → ℝ} (hF : Measurable F) :
    iIndepFun (fun i ω ↦ F (g ω i)) P := by
  have hm (i : ι) : Measurable fun ω ↦ F (g ω i) :=
    hF.comp ((measurable_pi_apply i).comp hg.measurable)
  have hm1 : Measurable fun (x : ι → E) i ↦ F (x i) :=
    measurable_pi_iff.mpr fun i ↦ hF.comp (measurable_pi_apply i)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm i).aemeasurable).mpr ?_
  have hmap : Measure.map (fun ω i ↦ F (g ω i)) P = Measure.pi fun i ↦ (μ i).map F := by
    rw [show (fun ω i ↦ F (g ω i)) = (fun x i ↦ F (x i)) ∘ g from rfl,
      ← Measure.map_map hm1 hg.measurable, hg.map_eq, Measure.pi_map_pi fun _ ↦ hF.aemeasurable]
  have hcoord (i : ι) : Measure.map (fun ω ↦ F (g ω i)) P = (μ i).map F := by
    rw [show (fun ω ↦ F (g ω i)) = F ∘ (fun x : ι → E ↦ x i) ∘ g from rfl,
      ← Measure.map_map hF ((measurable_pi_apply i).comp hg.measurable),
      ← Measure.map_map (measurable_pi_apply i) hg.measurable, hg.map_eq,
      (measurePreserving_eval μ i).map_eq]
  simpa only [hcoord] using hmap

private lemma measureReal_T1_slice_le {N d n : ℕ} (hN : 0 < N) {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (Z : Matrix (Fin d) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianMatrix N d).real
        {W | 6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ *
            (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) <
          ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
  let αW : ℝ := 1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N
  let P_W := stdGaussianMatrix N d
  let E := EuclideanSpace ℝ (Fin d)
  let colZ (j : Fin n) : E := WithLp.toLp 2 fun k : Fin d ↦ Z k j
  let KZ : ℝ≥0 := L * ‖Z.toEuclideanLin.toContinuousLinearMap‖₊
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : {W : Matrix (Fin N) (Fin d) ℝ |
        6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ * αW <
          ‖(nfmTerm1 σ N d 0 W Z).toEuclideanLin.toContinuousLinearMap‖} = ∅ := by ext W; simp
    rw [hempty, measureReal_empty]; positivity
  · by_cases hKZ : KZ = 0
    · have hempty : {W : Matrix (Fin N) (Fin d) ℝ |
          6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ * αW <
            ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖} = ∅ := by
        ext W
        have hT1_zero : nfmTerm1 σ N d n W Z = 0 := by
          ext i j
          simp only [nfmTerm1, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
          rcases mul_eq_zero.mp hKZ with rfl | hZ0
          · have hconst (a b : ℝ) : σ a = σ b := by
              have hdist := hσ.dist_le_mul a b
              simp [Real.dist_eq] at hdist; linarith [abs_nonneg (σ a - σ b)]
            simp [condMeanScalar, hconst ((W * Z) i j) 0, hconst _ 0]
          · have hZmat : Z = 0 := by
              have hclm : Z.toEuclideanLin.toContinuousLinearMap = 0 := by simpa using hZ0
              ext r s
              have hcol := congrArg (fun f ↦ (f (WithLp.toLp 2 (Pi.single s 1))).ofLp r)
                (congrArg DFunLike.coe hclm)
              simpa [Matrix.toLpLin_apply, Matrix.mulVec_single] using hcol
            have hcol0 : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) = 0 := rfl
            simp [hZmat, condMeanScalar, hcol0, probReal_univ]
        simp only [mem_ofPred_eq, hT1_zero, map_zero, norm_zero,
          mem_empty_iff_false, iff_false, not_lt]; positivity
      rw [hempty, measureReal_empty]; positivity
    · have hKZ_pos : (0 : ℝ) < KZ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hKZ)
      obtain ⟨Nn, hNn_sub, hNn_cov, hNn_card⟩ := exists_finset_isCover_sphere_quarter n
      obtain ⟨NN, hNN_sub, hNN_cov, hNN_card⟩ := exists_finset_isCover_sphere_quarter N
      let u : ℝ := 3 * (KZ : ℝ) * αW
      have hu_pos : 0 < u := by positivity
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hsub_net : {W : Matrix (Fin N) (Fin d) ℝ |
            6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ * αW <
              ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖} ⊆
          ⋃ p ∈ Nn ×ˢ NN, {W | u ≤ |⟪p.2, (nfmTerm1 σ N d n W Z).toEuclideanLin p.1⟫_ℝ|} := by
        intro W hW; by_contra hnot
        simp only [mem_iUnion, exists_prop, not_exists, not_and, mem_ofPred_eq, not_le] at hnot
        have hop := ContinuousLinearMap.opNorm_le_of_isCover_sphere
          (nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap (η := (1 / 4 : ℝ≥0))
          (by norm_num) hu_pos.le (hNN_sub.trans Metric.sphere_subset_closedBall)
          (fun x hx y hy ↦ (hnot (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)).le) hNn_cov hNN_cov
        have hfac : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ * u =
            6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ * αW := by
          dsimp [u, KZ]; norm_num; ring
        rw [hfac] at hop; exact (not_lt.mpr hop) hW
      have hmp_rows := measurePreserving_rows_stdGaussianMatrix N d
      have hpair (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Nn)
          (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ NN) :
          P_W.real {W | u ≤ |⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ|} ≤
            2 * Real.exp (-(9 / 2 : ℝ) * N) * Real.exp (-(9 / 2 : ℝ) * n) *
              Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
        let Fx : E → ℝ := fun w ↦ ∑ j : Fin n, x j * σ ⟪w, colZ j⟫_ℝ
        have hFx_lip : LipschitzWith KZ Fx := lipschitzWith_sum_mul_sigma_inner hσ Z (hNn_sub hx)
        have hFx_mean : ∫ w : E, Fx w ∂(stdGaussian E) =
            ∑ j : Fin n, x j * condMeanScalar σ d (colZ j) := by
          dsimp [Fx, condMeanScalar]
          rw [integral_finsetSum Finset.univ fun j _ ↦
            (integrable_condMeanScalar_arg hσ d (colZ j)).const_mul (x j)]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        have hindep_W : iIndepFun (fun i (W : Matrix (Fin N) (Fin d) ℝ) ↦
            Fx (WithLp.toLp 2 (W i)) - ∫ w : E, Fx w ∂(stdGaussian E)) P_W :=
          iIndepFun_comp_measurePreserving_pi hmp_rows
            (hFx_lip.continuous.sub continuous_const).measurable
        have hrow_subG (i : Fin N) : HasSubgaussianMGF (fun W : Matrix (Fin N) (Fin d) ℝ ↦
            Fx (WithLp.toLp 2 (W i)) - ∫ w : E, Fx w ∂(stdGaussian E)) (KZ ^ 2) P_W := by
          have hmp_i : MeasurePreserving
              (fun W : Matrix (Fin N) (Fin d) ℝ ↦ WithLp.toLp 2 (W i)) P_W (stdGaussian E) :=
            (measurePreserving_eval (fun _ : Fin N ↦ stdGaussian E) i).comp hmp_rows
          exact (show HasSubgaussianMGF (fun x ↦ Fx x - ∫ w : E, Fx w ∂(stdGaussian E)) (KZ ^ 2)
            (P_W.map fun W : Matrix (Fin N) (Fin d) ℝ ↦ WithLp.toLp 2 (W i)) from by
            rw [hmp_i.map_eq]
            exact hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hFx_lip).of_map
            hmp_i.measurable.aemeasurable
        let cN : ℝ≥0 := NNReal.mk ((KZ : ℝ) ^ 2 / N) (by positivity)
        have hsum_subG : HasSubgaussianMGF
            (fun W : Matrix (Fin N) (Fin d) ℝ ↦ ⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ)
            cN P_W := by
          have hlin_eq (W : Matrix (Fin N) (Fin d) ℝ) :
              ⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ = ∑ i : Fin N, (y i / Real.sqrt N) *
                (Fx (WithLp.toLp 2 (W i)) - ∫ w : E, Fx w ∂(stdGaussian E)) := by
            rw [hFx_mean, PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [nfmTerm1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
              Matrix.of_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Fx]
            have hdot (j : Fin n) : (W * Z) i j = ⟪WithLp.toLp 2 (W i), colZ j⟫_ℝ := by
              rw [Matrix.mul_apply, PiLp.inner_apply]
              exact Finset.sum_congr rfl fun k _ ↦ by simp [colZ, RCLike.inner_apply, mul_comm]
            simp_rw [hdot, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hindep_y := hindep_W.comp (fun i a ↦ (y i / Real.sqrt N) * a)
            fun i ↦ measurable_const.mul measurable_id
          let wᵢ : Fin N → ℝ≥0 := fun i ↦ NNReal.mk ((y i / Real.sqrt N) ^ 2) (sq_nonneg _)
          have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_y (s := Finset.univ)
            (c := fun i ↦ wᵢ i * KZ ^ 2) fun i _ ↦ (hrow_subG i).const_mul (y i / Real.sqrt N)
          have hcsum : (∑ i : Fin N, wᵢ i * KZ ^ 2) = cN := by
            apply NNReal.coe_injective; rw [← Finset.sum_mul]
            simp only [wᵢ, cN, NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_pow]
            have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hNN_sub hy
            have hnorm_sq : ∑ i : Fin N, y i ^ 2 = 1 := by
              have hsq := EuclideanSpace.norm_sq_eq y; rw [hy1, one_pow] at hsq
              simpa [Real.norm_eq_abs] using hsq.symm
            simp_rw [div_pow, Real.sq_sqrt hN_pos.le, ← Finset.sum_div, hnorm_sq]; ring
          rw [hcsum] at hsum
          exact hsum.congr (Filter.Eventually.of_forall fun W ↦ (hlin_eq W).symm)
        have htwo : P_W.real {W | u ≤ |⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ|} ≤
            2 * Real.exp (-u ^ 2 / (2 * (cN : ℝ))) := by
          have hset : {W | u ≤ |⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ|} ⊆
              {W | u ≤ ⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ} ∪
                {W | u ≤ -⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ} :=
            fun W (hW : u ≤ |⟪y, (nfmTerm1 σ N d n W Z).toEuclideanLin x⟫_ℝ|) ↦ le_abs.mp hW
          refine (measureReal_mono hset (measure_ne_top P_W _)).trans
            ((measureReal_union_le _ _).trans ?_)
          exact (add_le_add (hsum_subG.measure_ge_le hu_pos.le)
            (hsum_subG.neg.measure_ge_le hu_pos.le)).trans_eq (two_mul _).symm
        have hexp_le : -u ^ 2 / (2 * (cN : ℝ)) ≤
            -(9 / 2 : ℝ) * N + (-(9 / 2 : ℝ) * n + -(9 / 2 : ℝ) * t ^ 2) := by
          have hval : -u ^ 2 / (2 * (cN : ℝ)) = -(9 / 2 : ℝ) * N * αW ^ 2 := by
            dsimp [u, cN]; field_simp [hKZ_pos.ne', hN_pos.ne']; ring
          have hαW_sq : 1 + (n : ℝ) / N + t ^ 2 / N ≤ αW ^ 2 := by
            dsimp [αW]
            nlinarith [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hN_pos.le),
              Real.sqrt_nonneg ((n : ℝ) / N), div_nonneg ht (Real.sqrt_nonneg N),
              show (t / Real.sqrt N) ^ 2 = t ^ 2 / N by rw [div_pow, Real.sq_sqrt hN_pos.le]]
          have hmul : (N : ℝ) + n + t ^ 2 ≤ N * αW ^ 2 :=
            (show (N : ℝ) + n + t ^ 2 = N * (1 + (n : ℝ) / N + t ^ 2 / N) by
              field_simp [hN_pos.ne']).trans_le (mul_le_mul_of_nonneg_left hαW_sq hN_pos.le)
          rw [hval]; linarith
        refine htwo.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
          zero_le_two).trans_eq ?_)
        rw [Real.exp_add, Real.exp_add]; ring
      have hsum_nn :
          P_W.real {W | 6 * (L : ℝ) * ‖Z.toEuclideanLin.toContinuousLinearMap‖ * αW <
              ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖} ≤
            ((9 : ℝ) ^ n * (9 : ℝ) ^ N) * (2 * Real.exp (-(9 / 2 : ℝ) * N) *
              Real.exp (-(9 / 2 : ℝ) * n) * Real.exp (-(9 / 2 : ℝ) * t ^ 2)) := by
        refine (measureReal_mono hsub_net (measure_ne_top P_W _)).trans
          ((measureReal_biUnion_finset_le _ _).trans ?_)
        refine (Finset.sum_le_sum fun p hp ↦ hpair p.1 (Finset.mem_product.mp hp).1
          p.2 (Finset.mem_product.mp hp).2).trans ?_
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hNn_card hNN_card (by positivity)
          (by positivity)) (by positivity)
      have h9 : 2 * ((9 : ℝ) ^ N * Real.exp (-(9 / 2 : ℝ) * N)) *
          ((9 : ℝ) ^ n * Real.exp (-(9 / 2 : ℝ) * n)) * Real.exp (-(9 / 2 : ℝ) * t ^ 2) ≤
          2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
        have hprod := mul_le_mul (nine_pow_mul_exp_neg_le_one N) (nine_pow_mul_exp_neg_le_one n)
          (by positivity) (by positivity)
        have hsc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod zero_le_two)
          (Real.exp_pos (-(9 / 2 : ℝ) * t ^ 2)).le
        linarith only [hsc]
      exact (hsum_nn.trans_eq (by ring)).trans h9

private lemma measurableSet_T2_gt {N d n : ℕ} {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (t : ℝ) :
    MeasurableSet {Z : Matrix (Fin d) (Fin n) ℝ |
      4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) <
        ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖} := by
  refine measurableSet_lt measurable_const (measurable_opNorm_toEuclideanLin_of fun _ j ↦ ?_)
  have hcol : Measurable fun Z : Matrix (Fin d) (Fin n) ℝ ↦
      (WithLp.toLp 2 fun k : Fin d ↦ Z k j : EuclideanSpace ℝ (Fin d)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  exact measurable_const.mul
    (((lipschitzWith_condMeanScalar hσ d).continuous.measurable.comp hcol).sub measurable_const)

private lemma measureReal_T2_slice_le {N d : ℕ} (hd : 0 < d) (n : ℕ) {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) {t : ℝ} (ht : 0 ≤ t) :
    (scaledGaussianMatrix d n (1 / Real.sqrt d)).real
        {Z | 4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) <
          ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let m_d : ℝ := condMeanScalarPair σ d
  have hm_d_eq : m_d = ∫ g : E, condMeanScalar σ d ((1 / Real.sqrt d) • g) ∂(stdGaussian E) := by
    have hint_prod : Integrable (fun p : E × E ↦ σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ)
        ((stdGaussian E).prod (stdGaussian E)) := by
      have hcont : Continuous (fun p : E × E ↦ σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ) :=
        hσ.continuous.comp (continuous_fst.inner
          ((continuous_const_smul (1 / Real.sqrt d)).comp continuous_snd))
      have h1 : Integrable (fun p : E ↦ ‖p‖) (stdGaussian E) :=
        (IsGaussian.integrable_id (μ := stdGaussian E)).norm
      refine (((h1.mul_prod h1).const_mul ((L : ℝ) * |1 / Real.sqrt d|)).add
        (integrable_const |σ 0|)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hlip : |σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ - σ 0| ≤
          (L : ℝ) * |⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ| := by
        simpa [Real.dist_eq] using hσ.dist_le_mul _ 0
      have htri : |σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ| ≤
          |σ ⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ - σ 0| + |σ 0| := by
        simpa [sub_add_cancel] using abs_add_le (σ _ - σ 0) (σ 0)
      have hcs : |⟪p.1, (1 / Real.sqrt d) • p.2⟫_ℝ| ≤ |1 / Real.sqrt d| * (‖p.1‖ * ‖p.2‖) := by
        rw [real_inner_smul_right, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
      linarith [mul_le_mul_of_nonneg_left hcs L.coe_nonneg,
        show (L : ℝ) * (|1 / Real.sqrt d| * (‖p.1‖ * ‖p.2‖)) =
          (L : ℝ) * |1 / Real.sqrt d| * (‖p.1‖ * ‖p.2‖) by ring]
    dsimp only [m_d, condMeanScalarPair]; rw [integral_prod_symm _ hint_prod]; rfl
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let K2 : ℝ≥0 := NNReal.mk ((L : ℝ) / Real.sqrt d) (by positivity)
  have hlip_comp : LipschitzWith K2 (fun g : E ↦ condMeanScalar σ d ((1 / Real.sqrt d) • g)) := by
    let c : ℝ≥0 := NNReal.mk (1 / Real.sqrt d) (by positivity)
    have h2 : LipschitzWith c (fun g : E ↦ (1 / Real.sqrt d) • g) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        rfl
    have hcomp := (lipschitzWith_condMeanScalar hσ d).comp h2
    rwa [show L * c = K2 from NNReal.coe_injective (by rw [NNReal.coe_mul]; dsimp [c, K2]; ring)]
      at hcomp
  have hmp_cols := measurePreserving_cols_stdGaussianMatrix d n
  have hindep_cols : iIndepFun (fun (j : Fin n) (G : Matrix (Fin d) (Fin n) ℝ) ↦
      condMeanScalar σ d ((1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j)) - m_d)
      (stdGaussianMatrix d n) :=
    iIndepFun_comp_measurePreserving_pi hmp_cols
      (hlip_comp.continuous.sub continuous_const).measurable
  have hsubG (j : Fin n) : HasSubgaussianMGF
      (fun G : Matrix (Fin d) (Fin n) ℝ ↦
        condMeanScalar σ d ((1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j)) - m_d)
      (K2 ^ 2) (stdGaussianMatrix d n) := by
    have hmp_j : MeasurePreserving
        (fun G : Matrix (Fin d) (Fin n) ℝ ↦ WithLp.toLp 2 fun k ↦ G k j)
        (stdGaussianMatrix d n) (stdGaussian E) :=
      (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian E) j).comp hmp_cols
    exact (show HasSubgaussianMGF (fun g ↦ condMeanScalar σ d ((1 / Real.sqrt d) • g) - m_d)
      (K2 ^ 2) ((stdGaussianMatrix d n).map
        fun G : Matrix (Fin d) (Fin n) ℝ ↦ WithLp.toLp 2 fun k ↦ G k j) from by
      rw [hmp_j.map_eq, hm_d_eq]
      exact hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith hlip_comp).of_map
      hmp_j.measurable.aemeasurable
  have hvec := measureReal_norm_toLp_gt_le_of_iIndepFun hindep_cols hsubG ht
  have hsmul_mp : MeasurePreserving (fun G : Matrix (Fin d) (Fin n) ℝ ↦ (1 / Real.sqrt d) • G)
      (stdGaussianMatrix d n) (scaledGaussianMatrix d n (1 / Real.sqrt d)) :=
    ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_const.mul Matrix.measurable_apply,
      (scaledGaussianMatrix_def d n (1 / Real.sqrt d)).symm⟩
  have hpre_eq : ((fun G : Matrix (Fin d) (Fin n) ℝ ↦ (1 / Real.sqrt d) • G) ⁻¹'
      {Z : Matrix (Fin d) (Fin n) ℝ |
        4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) <
          ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖}) ⊆
      {G : Matrix (Fin d) (Fin n) ℝ | 4 * (K2 : ℝ) * (Real.sqrt n + t) <
          ‖WithLp.toLp 2 (fun j ↦ condMeanScalar σ d
            ((1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j)) - m_d)‖} := by
    intro G hG; simp only [mem_preimage, mem_ofPred_eq] at hG ⊢
    have hcol_eq (j : Fin n) :
        (WithLp.toLp 2 fun k : Fin d ↦ ((1 / Real.sqrt d) • G) k j : E) =
          (1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j) := by ext k; simp
    have hT2_le :
        ‖(nfmTerm2 σ N d n ((1 / Real.sqrt d) • G)).toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖WithLp.toLp 2 (fun j ↦ condMeanScalar σ d
          ((1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j)) - m_d)‖ := by
      simpa only [nfmTerm2, hcol_eq] using opNorm_rankOne_const_row_le (N := N)
        (fun j ↦ condMeanScalar σ d ((1 / Real.sqrt d) • WithLp.toLp 2 (fun k ↦ G k j)) - m_d)
    have hthresh : 4 * (K2 : ℝ) * (Real.sqrt n + t) =
        4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) := by
      dsimp [K2]; rw [Real.sqrt_div (Nat.cast_nonneg n) d]; ring
    linarith
  rw [← hsmul_mp.measureReal_preimage (measurableSet_T2_gt hσ t).nullMeasurableSet]
  exact (measureReal_mono hpre_eq (measure_ne_top _ _)).trans hvec

private lemma centeredNonlinearFeatureMatrix_eq_add {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (N d n : ℕ)
    (W : Matrix (Fin N) (Fin d) ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    centeredNonlinearFeatureMatrix σ N d n (W, Z) =
      nfmTerm1 σ N d n W Z + nfmTerm2 σ N d n Z := by
  rw [centeredNonlinearFeatureMatrix_def,
    integral_scaled_entrywise_eq_const hσ.continuous.measurable N d n]
  ext i j; simp [nfmTerm1, nfmTerm2, condMeanScalarPair, mul_sub]; ring

private lemma measurableSet_nfm_B3 {N d n : ℕ} {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (αW : ℝ) :
    MeasurableSet {p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
      6 * (L : ℝ) * ‖p.2.toEuclideanLin.toContinuousLinearMap‖ * αW <
        ‖(nfmTerm1 σ N d n p.1 p.2).toEuclideanLin.toContinuousLinearMap‖} := by
  refine measurableSet_lt
    ((measurable_const.mul ((measurable_opNorm_toEuclideanLin_of fun _ _ ↦
      Matrix.measurable_apply).comp measurable_snd)).mul measurable_const)
    (measurable_opNorm_toEuclideanLin_of fun i j ↦ measurable_const.mul ?_)
  have hmul : Measurable fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      (p.1 * p.2) i j := by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have hcol : Measurable fun p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ ↦
      (WithLp.toLp 2 fun k : Fin d ↦ p.2 k j : EuclideanSpace ℝ (Fin d)) :=
    (WithLp.measurable_toLp 2 _).comp
      ((measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).comp measurable_snd)
  exact (hσ.continuous.measurable.comp hmul).sub
    ((lipschitzWith_condMeanScalar hσ d).continuous.measurable.comp hcol)

private lemma measureReal_nfm_B3_le {N d : ℕ} (hN : 0 < N) (n : ℕ) {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))).real
        {p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
          6 * (L : ℝ) * ‖p.2.toEuclideanLin.toContinuousLinearMap‖ *
              (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) <
            ‖(nfmTerm1 σ N d n p.1 p.2).toEuclideanLin.toContinuousLinearMap‖} ≤
      2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
  let P_W := stdGaussianMatrix N d
  let P_Z := scaledGaussianMatrix d n (1 / Real.sqrt d)
  let αW : ℝ := 1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N
  let B3 : Set (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    {p | 6 * (L : ℝ) * ‖p.2.toEuclideanLin.toContinuousLinearMap‖ * αW <
      ‖(nfmTerm1 σ N d n p.1 p.2).toEuclideanLin.toContinuousLinearMap‖}
  rw [measureReal_def, Measure.prod_apply_symm (measurableSet_nfm_B3 hσ αW)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((lintegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2)))
      fun Z ↦ by
        have hle := measureReal_T1_slice_le hN hσ Z ht; rw [measureReal_def] at hle
        exact (ENNReal.ofReal_toReal (measure_ne_top P_W _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hle)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one]))

/-- **Nonlinear Lipschitz Gaussian matrix concentration (strict tail, valid for all `L ≥ 0`)**:
let `σ : ℝ → ℝ` be `L`-Lipschitz and
`P = (stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / √d))`.
For all `N, d > 0`, `n : ℕ`, and `t ≥ 0`,
`P.real {p | 10 * L * α_Z * α_W < ‖centeredNonlinearFeatureMatrix σ N d n p‖_op} ≤ 6 * exp (-t²/2)`
where `α_Z = 1 + √(n / d) + t / √d` and `α_W = 1 + √(n / N) + t / √N`. -/
theorem measureReal_opNorm_entrywise_lipschitz_gaussianMatrix_gt_le
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (n : ℕ) {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))).real
        {p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
          10 * (L : ℝ) * (1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) *
              (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) <
            ‖(centeredNonlinearFeatureMatrix σ N d n p).toEuclideanLin.toContinuousLinearMap‖} ≤
      6 * Real.exp (-t ^ 2 / 2) := by
  let P_W := stdGaussianMatrix N d
  let P_Z := scaledGaussianMatrix d n (1 / Real.sqrt d)
  let P := P_W.prod P_Z
  let αZ : ℝ := 1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d
  let αW : ℝ := 1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N
  have hαZ_ge : 1 ≤ αZ := by
    dsimp [αZ]; linarith only [Real.sqrt_nonneg ((n : ℝ) / d), div_nonneg ht (Real.sqrt_nonneg d)]
  have hαW_ge : 1 ≤ αW := by
    dsimp [αW]; linarith only [Real.sqrt_nonneg ((n : ℝ) / N), div_nonneg ht (Real.sqrt_nonneg N)]
  let B1 : Set (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    {p | αZ < ‖p.2.toEuclideanLin.toContinuousLinearMap‖}
  have hB1 : P.real B1 ≤ Real.exp (-t ^ 2 / 2) := by
    have hm : MeasurableSet {Z : Matrix (Fin d) (Fin n) ℝ |
        αZ < ‖Z.toEuclideanLin.toContinuousLinearMap‖} :=
      measurableSet_lt measurable_const (measurable_opNorm_toEuclideanLin_of fun _ _ ↦
        Matrix.measurable_apply)
    have hmp : (P.map Prod.snd) = P_Z := by simp [P, Measure.map_snd_prod]
    rw [show B1 = Prod.snd ⁻¹' {Z | αZ < ‖Z.toEuclideanLin.toContinuousLinearMap‖} from rfl,
      ← map_measureReal_apply measurable_snd hm, hmp]
    exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)
      (measure_ne_top P_Z _)).trans (measureReal_opNorm_scaledGaussianMatrix_ge_le d n ht)
  let B2 : Set (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    {p | 4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) <
      ‖(nfmTerm2 σ N d n p.2).toEuclideanLin.toContinuousLinearMap‖}
  have hB2 : P.real B2 ≤ 2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) := by
    have hmp : (P.map Prod.snd) = P_Z := by simp [P, Measure.map_snd_prod]
    rw [show B2 = Prod.snd ⁻¹' {Z | 4 * (L : ℝ) * (Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) <
        ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖} from rfl,
      ← map_measureReal_apply measurable_snd (measurableSet_T2_gt hσ t), hmp]
    exact measureReal_T2_slice_le hd n hσ ht
  let B3 : Set (Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ) :=
    {p | 6 * (L : ℝ) * ‖p.2.toEuclideanLin.toContinuousLinearMap‖ * αW <
      ‖(nfmTerm1 σ N d n p.1 p.2).toEuclideanLin.toContinuousLinearMap‖}
  have hB3 : P.real B3 ≤ 2 * Real.exp (-(9 / 2 : ℝ) * t ^ 2) :=
    measureReal_nfm_B3_le hN n hσ ht
  have hcover : {p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
        10 * (L : ℝ) * αZ * αW <
          ‖(centeredNonlinearFeatureMatrix σ N d n p).toEuclideanLin.toContinuousLinearMap‖} ⊆
      B1 ∪ (B2 ∪ B3) := by
    rintro ⟨W, Z⟩ hp; by_contra hnot
    simp only [mem_union, not_or, mem_ofPred_eq, not_lt, B1, B2, B3] at hnot hp
    rcases hnot with ⟨hZ, hT2, hT1⟩
    have htri :
        ‖(centeredNonlinearFeatureMatrix σ N d n (W, Z)).toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖ +
            ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖ := by
      rw [centeredNonlinearFeatureMatrix_eq_add hσ N d n W Z, map_add, map_add]
      exact norm_add_le _ _
    have h6L : 0 ≤ 6 * (L : ℝ) := mul_nonneg (by norm_num) L.coe_nonneg
    have h4L : 0 ≤ 4 * (L : ℝ) := mul_nonneg (by norm_num) L.coe_nonneg
    have hαW0 : 0 ≤ αW := zero_le_one.trans hαW_ge
    have hT1_bound :
        ‖(nfmTerm1 σ N d n W Z).toEuclideanLin.toContinuousLinearMap‖ ≤ 6 * (L : ℝ) * αZ * αW :=
      hT1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ h6L) hαW0)
    have hαZ_sub : Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d ≤ αZ := by
      dsimp [αZ]; linarith only []
    have hT2_bound :
        ‖(nfmTerm2 σ N d n Z).toEuclideanLin.toContinuousLinearMap‖ ≤ 4 * (L : ℝ) * αZ * αW :=
      hT2.trans ((mul_le_mul_of_nonneg_left hαZ_sub h4L).trans
        (le_mul_of_one_le_right (mul_nonneg h4L (zero_le_one.trans hαZ_ge)) hαW_ge))
    exact (htri.trans ((add_le_add hT1_bound hT2_bound).trans_eq (by ring))).not_gt hp
  have hexp_cmp : Real.exp (-(9 / 2 : ℝ) * t ^ 2) ≤ Real.exp (-t ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by have ht2 : 0 ≤ t ^ 2 := sq_nonneg t; linarith only [ht2])
  exact ((measureReal_mono hcover (measure_ne_top P _)).trans
    ((measureReal_union_le B1 (B2 ∪ B3)).trans
      (add_le_add hB1 ((measureReal_union_le B2 B3).trans (add_le_add hB2 hB3))))).trans
    (by have hpos := Real.exp_pos (-t ^ 2 / 2); linarith only [hexp_cmp, hpos])

/-- **Nonlinear Lipschitz Gaussian matrix concentration (nonstrict tail, `0 < L`)**:
for `0 < L`, `N, d > 0`, `n : ℕ`, and `t ≥ 0`,
`P.real {p | 20 * L * α_Z * α_W ≤ ‖centeredNonlinearFeatureMatrix σ N d n p‖_op} ≤ 6 * exp (-t²/2)`
where `α_Z = 1 + √(n / d) + t / √d` and `α_W = 1 + √(n / N) + t / √N`. -/
theorem measureReal_opNorm_entrywise_lipschitz_gaussianMatrix_ge_le
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (n : ℕ) {L : ℝ≥0} (hL : 0 < L) {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussianMatrix N d).prod (scaledGaussianMatrix d n (1 / Real.sqrt d))).real
        {p : Matrix (Fin N) (Fin d) ℝ × Matrix (Fin d) (Fin n) ℝ |
          20 * (L : ℝ) * (1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) *
              (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) ≤
            ‖(centeredNonlinearFeatureMatrix σ N d n p).toEuclideanLin.toContinuousLinearMap‖} ≤
      6 * Real.exp (-t ^ 2 / 2) := by
  have hLpos : (0 : ℝ) < L := hL
  have hstrict :
      10 * (L : ℝ) * (1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) *
          (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) <
        20 * (L : ℝ) * (1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) *
          (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) := by
    have : 0 < (L : ℝ) * (1 + Real.sqrt ((n : ℝ) / d) + t / Real.sqrt d) *
        (1 + Real.sqrt ((n : ℝ) / N) + t / Real.sqrt N) := by positivity
    linarith
  refine (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hp ↦
    lt_of_lt_of_le hstrict hp)).trans
    (measureReal_opNorm_entrywise_lipschitz_gaussianMatrix_gt_le hN hd n hσ ht)

end NonlinearMatrixConcentration

/-! ### 4. Standard Gaussian Sup-Norm Tail and Stochastic Domination -/

section GaussianSupNorm

/-- **Gaussian `‖g‖_∞` nonstrict tail bound (for `0 < N`)**: for all `0 < N` and `0 ≤ u`,
`(stdGaussian (EuclideanSpace ℝ (Fin N))).real {g | u ≤ ‖g.ofLp‖} ≤ 2 * N * exp (-u ^ 2 / 2)`. -/
theorem measureReal_supAbs_stdGaussian_ge_le {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {g : EuclideanSpace ℝ (Fin N) | u ≤ ‖g.ofLp‖} ≤
      2 * (N : ℝ) * Real.exp (-u ^ 2 / 2) := by
  have hsub : {g : EuclideanSpace ℝ (Fin N) | u ≤ ‖g.ofLp‖} ⊆
      ⋃ i : Fin N, {g : EuclideanSpace ℝ (Fin N) | u ≤ |g i|} := by
    intro g hg; rw [mem_ofPred_eq] at hg
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun i : Fin N ↦ ‖g.ofLp i‖₊)
    have hgi : ‖g.ofLp‖ = |g i| := by
      rw [Pi.norm_def, hi]; simp only [coe_nnNorm, Real.norm_eq_abs]
    exact mem_iUnion.mpr ⟨i, by rw [mem_ofPred_eq]; linarith⟩
  have hcoord (i : Fin N) :
      (stdGaussian (EuclideanSpace ℝ (Fin N))).real {g | u ≤ |g i|} ≤
        2 * Real.exp (-u ^ 2 / 2) := by
    let φ : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) := EuclideanSpace.proj i
    have hlip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [φ, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
    have hconc := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hlip hu
    rw [integral_strongDual_stdGaussian φ] at hconc
    simpa only [show ∀ g, φ g = g.ofLp i from fun _ ↦ rfl, sub_zero, NNReal.coe_one, one_pow,
      mul_one] using hconc
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)))

/-- **Gaussian `‖g‖_∞` strict tail bound**: for all `N : ℕ` and `0 ≤ u`,
`(stdGaussian (EuclideanSpace ℝ (Fin N))).real {g | u < ‖g.ofLp‖} ≤ 2 * N * exp (-u ^ 2 / 2)`. -/
theorem measureReal_supAbs_stdGaussian_gt_le (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {g : EuclideanSpace ℝ (Fin N) | u < ‖g.ofLp‖} ≤
      2 * (N : ℝ) * Real.exp (-u ^ 2 / 2) := by
  by_cases hN : N = 0
  · subst hN
    have hempty : {g : EuclideanSpace ℝ (Fin 0) | u < ‖g.ofLp‖} = ∅ := by
      ext g
      have h0 : ‖g.ofLp‖ = 0 := by rw [Subsingleton.elim g.ofLp 0, norm_zero]
      simp only [mem_ofPred_eq, h0, mem_empty_iff_false, iff_false, not_lt]; exact hu
    rw [hempty, measureReal_empty]; positivity
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
      (measureReal_supAbs_stdGaussian_ge_le (Nat.pos_of_ne_zero hN) hu)

/-- **Uniform stochastic domination for standard Gaussian sup-norm**:
`‖g‖_∞ ≺ √(2 * log N)` for `g ~ stdGaussian (EuclideanSpace ℝ (Fin N))`. -/
theorem isAsymptoticallyDominated_supAbs_stdGaussian :
    IsAsymptoticallyDominated (fun N ↦ stdGaussian (EuclideanSpace ℝ (Fin N)))
      (fun _ : ℕ ↦ (Set.univ : Set Unit))
      (fun _ _ g ↦ ‖g.ofLp‖)
      (fun N _ _ ↦ Real.sqrt (2 * Real.log N)) := by
  rw [isAsymptoticallyDominated_iff]
  intro ε hε D _hD
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((D + 2) ^ (1 / (2 * ε)))
  refine ⟨max 2 N₁, fun N hN _ _ ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  let u : ℝ := (N : ℝ) ^ ε * Real.sqrt (2 * Real.log N)
  have hu : 0 ≤ u := by positivity
  have hset : {g : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) ^ ε * Real.sqrt (2 * Real.log N) < ‖‖g.ofLp‖‖} =
      {g : EuclideanSpace ℝ (Fin N) | u < ‖g.ofLp‖} := by ext g; simp [u]
  have hu_sq : -u ^ 2 / 2 = -(N : ℝ) ^ (2 * ε) * Real.log N := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((N : ℝ) ^ ε) 2,
      ← Real.rpow_mul hN_pos.le]
    ring_nf
  have hexp_rpow : Real.exp (-u ^ 2 / 2) = (N : ℝ) ^ (-(N : ℝ) ^ (2 * ε)) := by
    rw [hu_sq]; nth_rw 2 [Real.rpow_def_of_pos hN_pos]; congr 1; ring
  have hpow_ge : D + 2 ≤ (N : ℝ) ^ (2 * ε) := by
    have hgt : (D + 2) ^ (1 / (2 * ε)) < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have hpow := Real.rpow_le_rpow (by positivity) hgt.le (mul_pos two_pos hε).le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (mul_pos two_pos hε).ne',
      Real.rpow_one] at hpow
  have hexp_le : (N : ℝ) ^ (-(N : ℝ) ^ (2 * ε)) ≤ (N : ℝ) ^ (-(D + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h2N : 2 * (N : ℝ) * (N : ℝ) ^ (-(D + 2)) ≤ (N : ℝ) ^ (-D) := by
    rw [show -(D + 2) = -D + (-1 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hN_pos,
      Real.rpow_add hN_pos, Real.rpow_neg_one,
      show 2 * (N : ℝ) * ((N : ℝ) ^ (-D) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹) =
        (2 * (N : ℝ)⁻¹) * ((N : ℝ) * (N : ℝ)⁻¹) * (N : ℝ) ^ (-D) by ring,
      mul_inv_cancel₀ hN_pos.ne', mul_one]
    have h2le : (2 : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
      linarith [inv_anti₀ zero_lt_two (by exact_mod_cast hN2 : (2 : ℝ) ≤ N)]
    nlinarith [Real.rpow_nonneg hN_pos.le (-D)]
  rw [hset]
  exact (measureReal_supAbs_stdGaussian_gt_le N hu).trans (by
    rw [hexp_rpow]; exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans h2N)

end GaussianSupNorm

end ProbabilityTheory
