module

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.NormSubgaussianVector.SumConcentration
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Empirical Covariance Concentration for Bounded Random Vectors

This module establishes non-asymptotic `ℓ²` operator-norm concentration for the empirical covariance
matrix of i.i.d. norm-bounded random vectors in `EuclideanSpace ℝ (Fin d)` around the population
covariance matrix `TauCeti.covMatrix (P.map (Y 0))`:

1. **Rank-one outer products and empirical covariance API**: defines `Matrix.vecOuterProd`,
   `Matrix.empiricalMean`, and `Matrix.empiricalCovariance`, proves symmetry, Hermitianness,
   positive semidefiniteness, the rank-one action `Matrix.vecOuterProd_mulVec`, the exact `ℓ²`
   operator norm `Matrix.l2_opNorm_vecOuterProd_self`, the bias-variance decomposition
   `Matrix.empiricalCovariance_add_outerProd_sub`, and deterministic operator-norm bounds
   `Matrix.l2_opNorm_empiricalCovariance_le` and `Matrix.l2_opNorm_covMatrix_le`.
2. **Non-asymptotic empirical covariance concentration**: proves
   `ProbabilityTheory.iIndepFun.measureReal_l2_opNorm_empiricalCovariance_sub_le` by decomposing the
   centered empirical second moment into a zero-mean independent matrix sum bounded via classic
   Matrix Bernstein (`Matrix.matrix_bernstein_norm_eq`) and a rank-one mean-deviation error bounded
   via dimension-free norm-sub-Gaussian average concentration
   (`ProbabilityTheory.iIndepFun.measureReal_norm_avg_gt_le_of_hasNormSubgaussian`).
3. **Positive and quadratic-scaling sharpness witnesses**: constructs a concrete full-rank
   `EuclideanSpace ℝ (Fin 2)` witness on a product of Rademacher laws
   (`ProbabilityTheory.exists_nontrivial_empiricalCovariance_concentration_witness`) and a
   `EuclideanSpace ℝ (Fin 1)` counterexample on a two-point sample space showing that the `r ^ 2`
   radius scaling cannot be weakened to linear scaling `κ * r`
   (`ProbabilityTheory.exists_counterexample_linear_radius_empiricalCovariance`).

## Main declarations

* `Matrix.vecOuterProd`, `Matrix.vecOuterProd_apply`, `Matrix.isSymm_vecOuterProd`,
  `Matrix.isHermitian_vecOuterProd`, `Matrix.posSemidef_vecOuterProd`,
  `Matrix.vecOuterProd_mulVec`, `Matrix.l2_opNorm_vecOuterProd_self`.
* `Matrix.empiricalMean`, `Matrix.empiricalMean_def`, `Matrix.empiricalCovariance`,
  `Matrix.empiricalCovariance_def`, `Matrix.isSymm_empiricalCovariance`,
  `Matrix.isHermitian_empiricalCovariance`, `Matrix.posSemidef_empiricalCovariance`,
  `Matrix.empiricalCovariance_add_outerProd_sub`, `Matrix.l2_opNorm_empiricalCovariance_le`,
  `Matrix.l2_opNorm_covMatrix_le`.
* `ProbabilityTheory.iIndepFun.measureReal_l2_opNorm_empiricalCovariance_sub_le`.
* `ProbabilityTheory.exists_nontrivial_empiricalCovariance_concentration_witness`,
  `ProbabilityTheory.exists_counterexample_linear_radius_empiricalCovariance`.

## Source correspondence

* R. Vershynin (2018), *High-Dimensional Probability*, Cambridge Univ. Press, Section 4.7 and
  Theorem 5.4.1.
* C. Jin, P. Netrapalli, R. Ge, S. M. Kakade, and M. I. Jordan (2019), *A Short Note on
  Concentration Inequalities for Random Vectors with SubGaussian Norm*.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Rank-One Outer Products and Empirical Covariance API -/

namespace Matrix

section OuterProdAndEmpirical

/-- Rank-one outer product `u vᵀ : Matrix (Fin d) (Fin d) ℝ` of two vectors in
`EuclideanSpace ℝ (Fin d)`. -/
def vecOuterProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `Matrix.vecOuterProd`. -/
@[simp, grind =]
theorem vecOuterProd_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    vecOuterProd u v i j = u i * v j :=
  rfl

/-- The self outer product `vecOuterProd u u` is symmetric. -/
theorem isSymm_vecOuterProd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (vecOuterProd u u).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The self outer product `vecOuterProd u u` is Hermitian. -/
theorem isHermitian_vecOuterProd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (vecOuterProd u u).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_vecOuterProd u)

/-- The self outer product `vecOuterProd u u` is positive semidefinite. -/
theorem posSemidef_vecOuterProd {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (vecOuterProd u u).PosSemidef := by
  have h : vecOuterProd u u = vecMulVec u.ofLp (star u.ofLp) := by
    ext i j
    simp [vecMulVec_apply]
  rw [h]
  exact posSemidef_vecMulVec_self_star u.ofLp

/-- Action of `Matrix.vecOuterProd u v` on a vector `w.ofLp`. -/
theorem vecOuterProd_mulVec {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    (vecOuterProd u v) *ᵥ w.ofLp = (⟪v, w⟫_ℝ) • u.ofLp := by
  ext i
  simp only [mulVec, dotProduct, vecOuterProd_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Empirical mean `m⁻¹ • ∑ k, y k` of a finite sample `y : Fin m → EuclideanSpace ℝ (Fin d)`. -/
def empiricalMean {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, y k

/-- Empirical covariance matrix `m⁻¹ • ∑ k, vecOuterProd (y k - ȳ) (y k - ȳ)` of a finite
sample `y : Fin m → EuclideanSpace ℝ (Fin d)`. -/
def empiricalCovariance {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, vecOuterProd (y k - empiricalMean y) (y k - empiricalMean y)

/-- Definitional unfolding of `Matrix.empiricalMean`. -/
theorem empiricalMean_def {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMean y = (m : ℝ)⁻¹ • ∑ k : Fin m, y k :=
  rfl

/-- Definitional unfolding of `Matrix.empiricalCovariance`. -/
theorem empiricalCovariance_def {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalCovariance y = (m : ℝ)⁻¹ •
      ∑ k : Fin m, vecOuterProd (y k - empiricalMean y) (y k - empiricalMean y) :=
  rfl

/-- The empirical covariance matrix is symmetric. -/
theorem isSymm_empiricalCovariance {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    (empiricalCovariance y).IsSymm := by
  rw [empiricalCovariance_def]
  exact (Finset.sum_induction _ Matrix.IsSymm (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSymm_zero
    fun k _ ↦ isSymm_vecOuterProd (y k - empiricalMean y)).smul _

/-- The empirical covariance matrix is Hermitian. -/
theorem isHermitian_empiricalCovariance {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    (empiricalCovariance y).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_empiricalCovariance y)

/-- The empirical covariance matrix is positive semidefinite. -/
theorem posSemidef_empiricalCovariance {m d : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d)) :
    (empiricalCovariance y).PosSemidef := by
  rw [empiricalCovariance_def]
  exact (posSemidef_sum Finset.univ fun k _ ↦
    posSemidef_vecOuterProd (y k - empiricalMean y)).smul (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Parallel-axis identity decomposing the uncentered second-moment matrix around `μ` into the
empirical covariance plus the rank-one outer product of `μ - empiricalMean y`. -/
theorem empiricalCovariance_add_outerProd_sub {m d : ℕ} (hm : 1 ≤ m)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) :
    (m : ℝ)⁻¹ • ∑ k : Fin m, vecOuterProd (y k - μ) (y k - μ) =
      empiricalCovariance y + vecOuterProd (μ - empiricalMean y) (μ - empiricalMean y) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let yBar : EuclideanSpace ℝ (Fin d) := empiricalMean y
  have hsum_diff : ∑ k : Fin m, (y k - yBar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [yBar, empiricalMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul, sub_self]
  have hi0 (i : Fin d) : (∑ k : Fin m, (y k - yBar) i) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hsum_diff
    simpa [Finset.sum_apply] using h
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, vecOuterProd_apply,
    empiricalCovariance_def, smul_eq_mul]
  have h_expand (k : Fin m) :
      ((y k - μ) i) * ((y k - μ) j) =
        ((y k - yBar) i) * ((y k - yBar) j) +
        ((y k - yBar) i) * ((yBar - μ) j) +
        ((yBar - μ) i) * ((y k - yBar) j) +
        ((μ - yBar) i) * ((μ - yBar) j) := by
    simp only [PiLp.sub_apply]
    ring
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hi0 i, hi0 j, zero_mul, mul_zero, add_zero, add_zero]
  change (m : ℝ)⁻¹ * (∑ k : Fin m, (y k - yBar) i * (y k - yBar) j +
      (m : ℝ) * (μ - yBar) i * (μ - yBar) j) =
    (m : ℝ)⁻¹ * ∑ k : Fin m, (y k - yBar) i * (y k - yBar) j + (μ - yBar) i * (μ - yBar) j
  field_simp [hm_ne]

end OuterProdAndEmpirical

section L2OpNormBounds

open scoped Matrix.Norms.L2Operator

/-- The `ℓ²` operator norm of the rank-one matrix `vecOuterProd u u` equals `‖u‖ ^ 2`. -/
theorem l2_opNorm_vecOuterProd_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖vecOuterProd u u‖ = ‖u‖ ^ 2 := by
  rw [← l2_opNorm_toEuclideanCLM]
  set T := toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (vecOuterProd u u)
  have hT_apply (w : EuclideanSpace ℝ (Fin d)) : T w = (⟪u, w⟫_ℝ) • u := by
    apply WithLp.ofLp_injective 2
    simp only [T, ofLp_toEuclideanCLM, vecOuterProd_mulVec, WithLp.ofLp_smul]
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (sq_nonneg ‖u‖) fun w ↦ ?_
    rw [hT_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪u, w⟫_ℝ| * ‖u‖
        ≤ (‖u‖ * ‖w‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg u)
      _ = ‖u‖ ^ 2 * ‖w‖ := by ring
  · by_cases hu : u = 0
    · subst hu
      simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hTu : ‖T u‖ = ‖u‖ ^ 2 * ‖u‖ := by
        rw [hT_apply, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
      have hle : ‖u‖ ^ 2 * ‖u‖ ≤ ‖T‖ * ‖u‖ := hTu ▸ T.le_opNorm u
      exact le_of_mul_le_mul_right hle hu_pos

/-- Deterministic `ℓ²` operator-norm bound `‖empiricalCovariance y‖ ≤ 4 * r ^ 2` when every sample
vector has norm at most `r`. -/
theorem l2_opNorm_empiricalCovariance_le {m d : ℕ} (hm : 1 ≤ m)
    {y : Fin m → EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) (hy : ∀ k, ‖y k‖ ≤ r) :
    ‖empiricalCovariance y‖ ≤ 4 * r ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmean : ‖empiricalMean y‖ ≤ r := by
    rw [empiricalMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    calc (m : ℝ)⁻¹ * ‖∑ k : Fin m, y k‖
        ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖y k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ y) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hy k)
              (inv_nonneg.mpr hm_pos.le)
      _ = r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hm_pos.ne', one_mul]
  rw [empiricalCovariance_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc (m : ℝ)⁻¹ * ‖∑ k : Fin m, vecOuterProd (y k - empiricalMean y) (y k - empiricalMean y)‖
      ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, ‖vecOuterProd (y k - empiricalMean y) (y k - empiricalMean y)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ _) (inv_nonneg.mpr hm_pos.le)
    _ = (m : ℝ)⁻¹ * ∑ k : Fin m, ‖y k - empiricalMean y‖ ^ 2 := by
          simp_rw [l2_opNorm_vecOuterProd_self]
    _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (2 * r) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (inv_nonneg.mpr hm_pos.le)
          have hsub : ‖y k - empiricalMean y‖ ≤ 2 * r :=
            (norm_sub_le (y k) (empiricalMean y)).trans (by linarith [hy k, hmean])
          rw [sq, sq]
          exact mul_le_mul hsub hsub (norm_nonneg _) (mul_nonneg zero_le_two hr)
    _ = 4 * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hm_pos.ne', one_mul]
          ring

/-- Population covariance operator-norm bound `‖TauCeti.covMatrix (P.map Y)‖ ≤ r ^ 2` when `Y` is
a.e. strongly measurable under a probability measure `P` and satisfies `‖Y ω‖ ≤ r` a.e. -/
theorem l2_opNorm_covMatrix_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : AEStronglyMeasurable Y P) {r : ℝ} (hr : 0 ≤ r)
    (hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ r) :
    ‖TauCeti.covMatrix (P.map Y)‖ ≤ r ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : TauCeti.covMatrix (P.map Y) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, sq]
    exact mul_nonneg hr hr
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hY_memLp : MemLp Y 2 P := MemLp.of_bound hY_meas r hY_bdd
    have hmap : MemLp id 2 (P.map Y) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hY_meas.aemeasurable).2 hY_memLp
    set covMat := TauCeti.covMatrix (P.map Y)
    have hcov_psd : covMat.PosSemidef := TauCeti.posSemidef_covMatrix (P.map Y) hmap
    let hH := hcov_psd.isHermitian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    let i₀ := e ⟨0, Fintype.card_pos⟩
    let v := hH.eigenvectorBasis i₀
    have hi : hH.eigenvalues i₀ = ‖covMat‖ := by
      rw [hcov_psd.l2_opNorm_eq_eigenvalues₀_zero]
      simp [IsHermitian.eigenvalues, i₀, e]
    have hv : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
    have heig : covMat.toEuclideanLin v = ‖covMat‖ • v := by
      apply WithLp.ofLp_injective 2
      have hmul := hH.mulVec_eigenvectorBasis i₀
      rw [hi, RCLike.real_smul_eq_coe_smul (K := ℝ)] at hmul
      exact hmul
    have hnorm_eq : ‖covMat‖ = ⟪v, covMat.toEuclideanLin v⟫_ℝ := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    let Z : Ω → ℝ := fun ω ↦ ⟪v, Y ω⟫_ℝ
    have hZ_meas : AEStronglyMeasurable Z P :=
      (innerSL ℝ v).continuous.comp_aestronglyMeasurable hY_meas
    have hZ_memLp : MemLp Z 2 P := (innerSL ℝ v).comp_memLp' hY_memLp
    have hvar : ⟪v, covMat.toEuclideanLin v⟫_ℝ = Var[Z; P] := by
      rw [← TauCeti.covarianceBilin_eq_covMatrix (P.map Y) hmap v v,
        ProbabilityTheory.covarianceBilin_self hmap v]
      change Var[(innerSL ℝ v); P.map Y] = Var[Z; P]
      rw [ProbabilityTheory.variance_map (innerSL ℝ v).continuous.aemeasurable
        hY_meas.aemeasurable]
      rfl
    have hle_sq : Var[Z; P] ≤ ∫ ω, Z ω ^ 2 ∂P :=
      ProbabilityTheory.variance_le_expectation_sq hZ_meas
    have hae_sq : ∀ᵐ ω ∂P, Z ω ^ 2 ≤ r ^ 2 := by
      filter_upwards [hY_bdd] with ω hω
      have habs : |Z ω| ≤ r := by
        simpa [Z, hv] using (abs_real_inner_le_norm v (Y ω)).trans
          (mul_le_mul_of_nonneg_left hω (norm_nonneg v))
      rw [← sq_abs (Z ω), sq, sq]
      exact mul_le_mul habs habs (abs_nonneg _) hr
    have hint_sq : Integrable (fun ω ↦ Z ω ^ 2) P := hZ_memLp.integrable_sq
    calc ‖covMat‖ = Var[Z; P] := hnorm_eq.trans hvar
      _ ≤ ∫ ω, Z ω ^ 2 ∂P := hle_sq
      _ ≤ ∫ _ : Ω, r ^ 2 ∂P := integral_mono_ae hint_sq (integrable_const _) hae_sq
      _ = r ^ 2 := by simp

end L2OpNormBounds

end Matrix

/-! ### 2. Non-Asymptotic Empirical Covariance Concentration -/

namespace ProbabilityTheory

section EmpiricalCovarianceConcentration

open scoped Matrix.Norms.L2Operator

private lemma integrable_vecOuterProd_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 P)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ Matrix.vecOuterProd (Y ω - μ) (Y ω - μ)) P := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecOuterProd (y - μ) (y - μ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.vecOuterProd_apply, PiLp.sub_apply]
    exact ((EuclideanSpace.proj i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj j).continuous.sub continuous_const)
  have hsub_lp : MemLp (fun ω ↦ Y ω - μ) 2 P := hY.sub (memLp_const μ)
  have hsub_sq : Integrable (fun ω ↦ ‖Y ω - μ‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).1 hsub_lp
  exact hsub_sq.mono' (hc.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by rw [Matrix.l2_opNorm_vecOuterProd_self])

private lemma integral_vecOuterProd_sub_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 P) :
    ∫ ω, Matrix.vecOuterProd (Y ω - ∫ ω', Y ω' ∂P) (Y ω - ∫ ω', Y ω' ∂P) ∂P =
      TauCeti.covMatrix (P.map Y) := by
  let μ := ∫ ω', Y ω' ∂P
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hμ_coord (i : Fin d) : μ i = ∫ ω', Y ω' i ∂P := by
    simpa [μ] using ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      hY_int).symm
  have hmat_int : Integrable (fun ω ↦ Matrix.vecOuterProd (Y ω - μ) (Y ω - μ)) P :=
    integrable_vecOuterProd_sub hY μ
  let coordCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖
        rw [one_mul]
        exact Matrix.norm_apply_le_l2_opNorm M i j)
  ext i j
  have h_entry :
      (∫ ω, Matrix.vecOuterProd (Y ω - μ) (Y ω - μ) ∂P) i j =
        ∫ ω, (Y ω i - μ i) * (Y ω j - μ j) ∂P := by
    change coordCLM i j (∫ ω, Matrix.vecOuterProd (Y ω - μ) (Y ω - μ) ∂P) =
      ∫ ω, coordCLM i j (Matrix.vecOuterProd (Y ω - μ) (Y ω - μ)) ∂P
    exact ((coordCLM i j).integral_comp_comm hmat_int).symm
  rw [h_entry]
  simp_rw [hμ_coord]
  change cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] = TauCeti.covMatrix (P.map Y) i j
  rw [TauCeti.covMatrix_apply,
    ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop)
      hY.aestronglyMeasurable.aemeasurable]

private lemma ae_norm_integral_le_of_norm_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Ω → E} {r : ℝ} (hX_int : Integrable X P) (hX_bdd : ∀ᵐ ω ∂P, ‖X ω‖ ≤ r) :
    ‖∫ ω, X ω ∂P‖ ≤ r :=
  (norm_integral_le_integral_norm X).trans
    ((integral_mono_ae hX_int.norm (integrable_const r) hX_bdd).trans (by simp))

private lemma measureReal_matrix_centered_secondMoment_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {Y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y P)
    (h_meas : ∀ k, Measurable (Y k)) (h_ident : ∀ k, IdentDistrib (Y k) (Y ⟨0, hm⟩) P P)
    {r γ : ℝ} (hr_pos : 0 < r) (h_bdd : ∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let μ := ∫ ω, Y ⟨0, hm⟩ ω ∂P
    let covMat := TauCeti.covMatrix (P.map (Y ⟨0, hm⟩))
    let u := (d : ℝ) + Real.log (4 / γ)
    let t := 16 * r ^ 2 * max (Real.sqrt (u / m)) (u / m)
    P.real {ω | t ≤ ‖(m : ℝ)⁻¹ •
      ∑ k : Fin m, (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat)‖} ≤ γ / 2 := by
  have : NeZero m := ⟨by omega⟩
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_pos : 0 < Real.log (4 / γ) :=
    Real.log_pos (by rw [one_lt_div hγ0]; linarith)
  set μ := ∫ ω, Y ⟨0, hm⟩ ω ∂P
  set covMat := TauCeti.covMatrix (P.map (Y ⟨0, hm⟩))
  set u := (d : ℝ) + Real.log (4 / γ)
  have hu_pos : 0 < u := by positivity
  set w := max (Real.sqrt (u / m)) (u / m)
  have hw_pos : 0 < w := lt_of_lt_of_le (div_pos hu_pos hm_pos) (le_max_right _ _)
  set t := 16 * r ^ 2 * w
  have ht_nn : 0 ≤ t := by positivity
  have hY_memLp (k : Fin m) : MemLp (Y k) 2 P :=
    MemLp.of_bound (h_meas k).aestronglyMeasurable r (h_bdd k)
  have hμ_norm : ‖μ‖ ≤ r :=
    ae_norm_integral_le_of_norm_le ((hY_memLp ⟨0, hm⟩).integrable one_le_two) (h_bdd ⟨0, hm⟩)
  have hcov_norm : ‖covMat‖ ≤ r ^ 2 :=
    Matrix.l2_opNorm_covMatrix_le (h_meas ⟨0, hm⟩).aestronglyMeasurable hr_pos.le (h_bdd ⟨0, hm⟩)
  have hcov_symm : covMat.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (TauCeti.isHermitian_covMatrix (P.map (Y ⟨0, hm⟩)))
  let g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ (m : ℝ)⁻¹ • (Matrix.vecOuterProd (y - μ) (y - μ) - covMat)
  have hg_cont : Continuous g := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [g, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecOuterProd_apply,
      PiLp.sub_apply, smul_eq_mul]
    exact continuous_const.mul
      ((((EuclideanSpace.proj i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj j).continuous.sub continuous_const)).sub continuous_const)
  let Z : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω ↦ g (Y k ω)
  have hZ_indep : iIndepFun Z P := h_indep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hZ_meas (k : Fin m) : AEMeasurable (Z k) P :=
    (hg_cont.measurable.comp (h_meas k)).aemeasurable
  have hZ_symm (k : Fin m) (_ : k ∈ Finset.univ) : ∀ᵐ ω ∂P, (Z k ω).IsSymm :=
    Filter.Eventually.of_forall fun ω ↦
      ((Matrix.isSymm_vecOuterProd (Y k ω - μ)).sub hcov_symm).smul _
  have hZ_mean (k : Fin m) (_ : k ∈ Finset.univ) : ∫ ω, Z k ω ∂P = 0 := by
    have hmap_eq : P.map (Y k) = P.map (Y ⟨0, hm⟩) := (h_ident k).map_eq
    have hmean_k : ∫ ω, Y k ω ∂P = μ := (h_ident k).integral_eq
    have h_int_outer :
        ∫ ω, Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) ∂P = covMat := by
      simpa [μ, covMat, hmean_k, hmap_eq] using
        integral_vecOuterProd_sub_eq_covMatrix (hY_memLp k)
    simp only [Z, g]
    rw [integral_smul, integral_sub (integrable_vecOuterProd_sub (hY_memLp k) μ)
      (integrable_const covMat), h_int_outer, integral_const, probReal_univ, one_smul, sub_self,
      smul_zero]
  let M : ℝ := 8 * r ^ 2 / m
  have hM_nn : 0 ≤ M := by positivity
  have hZ_bdd (k : Fin m) (_ : k ∈ Finset.univ) : ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ M := by
    filter_upwards [h_bdd k] with ω hω
    have hdiff : ‖Y k ω - μ‖ ≤ 2 * r :=
      (norm_sub_le (Y k ω) μ).trans (by linarith)
    have houter : ‖Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ)‖ ≤ 4 * r ^ 2 := by
      rw [Matrix.l2_opNorm_vecOuterProd_self, sq]
      calc ‖Y k ω - μ‖ * ‖Y k ω - μ‖
          ≤ (2 * r) * (2 * r) := mul_le_mul hdiff hdiff (norm_nonneg _) (by positivity)
        _ = 4 * r ^ 2 := by ring
    have hsub : ‖Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat‖ ≤ 8 * r ^ 2 := by
      calc ‖Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat‖
          ≤ ‖Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ)‖ + ‖covMat‖ := norm_sub_le _ _
        _ ≤ 4 * r ^ 2 + r ^ 2 := add_le_add houter hcov_norm
        _ ≤ 8 * r ^ 2 := by linarith [sq_nonneg r]
    simp only [Z, g, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    dsimp only [M]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)
  have hbern := Matrix.matrix_bernstein_norm_eq hZ_indep hZ_meas (s := Finset.univ) hM_nn
    hZ_symm hZ_mean hZ_bdd ht_nn
  have hsum_eq (ω : Ω) :
      ∑ k : Fin m, Z k ω =
        (m : ℝ)⁻¹ • ∑ k : Fin m, (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat) := by
    simp [Z, g, ← Finset.smul_sum]
  simp_rw [hsum_eq] at hbern
  let V := ∑ k ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (Z k ω) ^ 2 ∂P
  have hV_norm : ‖V‖ ≤ 64 * r ^ 4 / m := by
    have hterm (k : Fin m) : ‖∫ ω, (Z k ω) ^ 2 ∂P‖ ≤ M ^ 2 := by
      have hae_sq : ∀ᵐ ω ∂P, ‖(Z k ω) ^ 2‖ ≤ M ^ 2 := by
        filter_upwards [hZ_bdd k (Finset.mem_univ k)] with ω hω
        exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)
      exact ae_norm_integral_le_of_norm_le
        (Integrable.of_bound ((hZ_meas k).pow_const 2).aestronglyMeasurable (M ^ 2) hae_sq) hae_sq
    calc ‖V‖ ≤ ∑ k : Fin m, ‖∫ ω, (Z k ω) ^ 2 ∂P‖ := norm_sum_le Finset.univ _
      _ ≤ ∑ _k : Fin m, M ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (m : ℝ) * (8 * r ^ 2 / m) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 64 * r ^ 4 / m := by field_simp [hm_pos.ne']; ring
  have hu_le_wsq : u / m ≤ w ^ 2 :=
    (Real.sq_sqrt (div_nonneg hu_pos.le hm_pos.le)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  have hu_le_w : u / m ≤ w := le_max_right _ _
  have hdenom_pos : 0 < ‖V‖ + M * t / 3 := by
    have hMt : 0 < M * t / 3 := by positivity
    linarith [norm_nonneg V]
  have hdenom_le : ‖V‖ + M * t / 3 ≤ 128 * r ^ 4 * w ^ 2 / u := by
    have hV_le : ‖V‖ ≤ 64 * r ^ 4 * w ^ 2 / u :=
      hV_norm.trans ((by field_simp [hu_pos.ne'] : 64 * r ^ 4 / m =
        64 * r ^ 4 * (u / m) / u).trans_le (by gcongr))
    have hMt_le : M * t / 3 ≤ (128 / 3 : ℝ) * r ^ 4 * w ^ 2 / u := by
      calc M * t / 3 = (128 / 3 : ℝ) * r ^ 4 * w * (u / m) / u := by
            dsimp only [M, t]; field_simp [hm_pos.ne', hu_pos.ne']; ring
        _ ≤ (128 / 3 : ℝ) * r ^ 4 * w * w / u := by gcongr
        _ = (128 / 3 : ℝ) * r ^ 4 * w ^ 2 / u := by ring
    calc ‖V‖ + M * t / 3
        ≤ 64 * r ^ 4 * w ^ 2 / u + (128 / 3 : ℝ) * r ^ 4 * w ^ 2 / u := add_le_add hV_le hMt_le
      _ = (320 / 3 : ℝ) * (r ^ 4 * w ^ 2 / u) := by ring
      _ ≤ 128 * (r ^ 4 * w ^ 2 / u) := by gcongr; norm_num
      _ = 128 * r ^ 4 * w ^ 2 / u := by ring
  have hexp_le : -(t ^ 2 / 2) / (‖V‖ + M * t / 3) ≤ -u := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdenom_pos, show t ^ 2 / 2 = 128 * r ^ 4 * w ^ 2 by
      dsimp only [t]; ring]
    exact (mul_le_mul_of_nonneg_left hdenom_le hu_pos.le).trans_eq (mul_div_cancel₀ _ hu_pos.ne')
  have hpref : 2 * (Fintype.card (Fin d) : ℝ) * Real.exp (-u) ≤ γ / 2 := by
    rw [Fintype.card_fin]; dsimp only [u]
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc 2 * (d : ℝ) * ((Real.exp (d : ℝ))⁻¹ * (γ / 4))
        = (γ / 2) * ((d : ℝ) / Real.exp (d : ℝ)) := by ring
      _ ≤ (γ / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (d : ℝ)]))
            (by positivity)
      _ = γ / 2 := mul_one _
  exact hbern.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
    (by positivity)).trans hpref)

private lemma measureReal_mean_sub_sq_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {Y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y P)
    (h_meas : ∀ k, Measurable (Y k)) (h_ident : ∀ k, IdentDistrib (Y k) (Y ⟨0, hm⟩) P P)
    {r γ : ℝ} (hr_pos : 0 < r) (h_bdd : ∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h_small : (d : ℝ) * Real.log (4 / γ) / m ≤ 1) :
    let μ := ∫ ω, Y ⟨0, hm⟩ ω ∂P
    P.real {ω | 576 * r ^ 2 * Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) <
      ‖μ - Matrix.empiricalMean (fun k ↦ Y k ω)‖ ^ 2} ≤ γ / 2 := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (4 / γ) :=
    (Real.log_pos (by rw [one_lt_div hγ0]; linarith)).le
  set μ := ∫ ω, Y ⟨0, hm⟩ ω ∂P
  have hY0_int : Integrable (Y ⟨0, hm⟩) P :=
    Integrable.of_bound (h_meas ⟨0, hm⟩).aestronglyMeasurable r (h_bdd ⟨0, hm⟩)
  have hμ_norm : ‖μ‖ ≤ r := ae_norm_integral_le_of_norm_le hY0_int (h_bdd ⟨0, hm⟩)
  let X : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ Y k ω - μ
  have hX_indep : iIndepFun X P :=
    h_indep.comp (fun _ y ↦ y - μ) (fun _ ↦ (continuous_id.sub continuous_const).measurable)
  have hX_meas (k : Fin m) (_ : k ∈ Finset.univ) : AEStronglyMeasurable (X k) P :=
    (h_meas k).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hX_mean (k : Fin m) (_ : k ∈ Finset.univ) : ∫ ω, X k ω ∂P = 0 := by
    have hint_k : Integrable (Y k) P :=
      Integrable.of_bound (h_meas k).aestronglyMeasurable r (h_bdd k)
    rw [integral_sub hint_k (integrable_const μ), (h_ident k).integral_eq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hX_nsg (k : Fin m) (_ : k ∈ Finset.univ) : HasNormSubgaussian (X k) (2 * r) P := by
    refine HasNormSubgaussian.of_norm_le (by positivity) (hX_meas k (Finset.mem_univ k)) ?_
    filter_upwards [h_bdd k] with ω hω
    exact (norm_sub_le (Y k ω) μ).trans (by linarith)
  have hnsg := hX_indep.measureReal_norm_avg_gt_le_of_hasNormSubgaussian
    (s := Finset.univ) (σ := 2 * r) (δ := γ / 2)
    hX_meas hX_mean hX_nsg (by simpa using hm) (by positivity) (by linarith)
  have havg_eq (ω : Ω) :
      (#(Finset.univ : Finset (Fin m)) : ℝ)⁻¹ • ∑ k : Fin m, X k ω =
        Matrix.empiricalMean (fun k ↦ Y k ω) - μ := by
    simp only [Finset.card_univ, Fintype.card_fin, X, Finset.sum_sub_distrib,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hm_pos.ne', one_smul, Matrix.empiricalMean_def]
  have hrad_eq :
      12 * Real.sqrt (((2 * r) ^ 2 / (#(Finset.univ : Finset (Fin m)) : ℝ)) *
          Real.log (2 / (γ / 2))) =
        12 * Real.sqrt ((4 * r ^ 2 / m) * Real.log (4 / γ)) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    congr 1
    apply congrArg Real.sqrt
    congr 1
    · ring
    · congr 1
      field_simp
      norm_num
  rw [hrad_eq] at hnsg
  simp_rw [havg_eq] at hnsg
  have hsub :
      {ω | 576 * r ^ 2 * Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) <
        ‖μ - Matrix.empiricalMean (fun k ↦ Y k ω)‖ ^ 2} ⊆
      {ω | 12 * Real.sqrt ((4 * r ^ 2 / m) * Real.log (4 / γ)) <
        ‖Matrix.empiricalMean (fun k ↦ Y k ω) - μ‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hnorm_rev : ‖μ - Matrix.empiricalMean (fun k ↦ Y k ω)‖ =
        ‖Matrix.empiricalMean (fun k ↦ Y k ω) - μ‖ := norm_sub_rev _ _
    rw [hnorm_rev] at hω
    have hlog_le : Real.log (4 / γ) / m ≤ Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) := by
      have h1 : Real.log (4 / γ) / m ≤ (d : ℝ) * Real.log (4 / γ) / m := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (div_nonneg hlog_nn hm_pos.le) hd_ge
      have h2 : (d : ℝ) * Real.log (4 / γ) / m ≤ Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hx_nn : 0 ≤ (d : ℝ) * Real.log (4 / γ) / m := by positivity
        nlinarith
      exact h1.trans h2
    have hsq_eq :
        (12 * Real.sqrt ((4 * r ^ 2 / m) * Real.log (4 / γ))) ^ 2 =
          576 * r ^ 2 * (Real.log (4 / γ) / m) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hsq_lt :
        (12 * Real.sqrt ((4 * r ^ 2 / m) * Real.log (4 / γ))) ^ 2 <
          ‖Matrix.empiricalMean (fun k ↦ Y k ω) - μ‖ ^ 2 := by
      rw [hsq_eq]
      exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_lt hω
    nlinarith [norm_nonneg (Matrix.empiricalMean (fun k ↦ Y k ω) - μ),
      show 0 ≤ 12 * Real.sqrt ((4 * r ^ 2 / m) * Real.log (4 / γ)) by positivity]
  exact (measureReal_mono hsub).trans hnsg

/-- **Non-asymptotic empirical covariance concentration inequality.** For `m ≥ 1` i.i.d. random
vectors `Y 0, ..., Y (m - 1)` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with `‖Y k ω‖ ≤ r` a.s.,
with probability at least `1 - γ` (`0 < γ ≤ 1`), the `ℓ²` operator-norm distance between the
empirical covariance matrix and `TauCeti.covMatrix (P.map (Y ⟨0, hm⟩))` is at most
`576 * r ^ 2 * (max (√u) u + √(d * log (4 / γ) / m))`, where `u = (d + log (4 / γ)) / m`. -/
theorem iIndepFun.measureReal_l2_opNorm_empiricalCovariance_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {Y : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y P)
    (h_meas : ∀ k, Measurable (Y k)) (h_ident : ∀ k, IdentDistrib (Y k) (Y ⟨0, hm⟩) P P)
    {r γ : ℝ} (hr : 0 ≤ r) (h_bdd : ∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let covMat := TauCeti.covMatrix (P.map (Y ⟨0, hm⟩))
    1 - γ ≤ P.real {ω | ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat‖ ≤
      576 * r ^ 2 * (max (Real.sqrt (((d : ℝ) + Real.log (4 / γ)) / m))
        (((d : ℝ) + Real.log (4 / γ)) / m) +
        Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m))} := by
  intro covMat
  have : NeZero m := ⟨by omega⟩
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set μ := ∫ ω, Y ⟨0, hm⟩ ω ∂P
  set u := (d : ℝ) + Real.log (4 / γ)
  set w := max (Real.sqrt (u / m)) (u / m)
  set rad := 576 * r ^ 2 * (w + Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m))
  have hae_all : ∀ᵐ ω ∂P, ∀ k : Fin m, ‖Y k ω‖ ≤ r := ae_all_iff.mpr h_bdd
  have hcov_norm : ‖covMat‖ ≤ r ^ 2 :=
    Matrix.l2_opNorm_covMatrix_le (h_meas ⟨0, hm⟩).aestronglyMeasurable hr (h_bdd ⟨0, hm⟩)
  by_cases h_triv : r = 0 ∨ 1 < (d : ℝ) * Real.log (4 / γ) / m
  · have hae_mem : ∀ᵐ ω ∂P, ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat‖ ≤ rad := by
      filter_upwards [hae_all] with ω hω
      have hemp : ‖Matrix.empiricalCovariance (fun k ↦ Y k ω)‖ ≤ 4 * r ^ 2 :=
        Matrix.l2_opNorm_empiricalCovariance_le hm hr hω
      rcases h_triv with rfl | h_large
      · simp only [rad, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul]
        exact (norm_sub_le _ _).trans (by linarith [show ‖covMat‖ ≤ 0 by simpa using hcov_norm])
      · have hsqrt1 : 1 ≤ Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) :=
          Real.le_sqrt_of_sq_le (by linarith)
        have hw_nn : 0 ≤ w := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
        have hrad_ge : 5 * r ^ 2 ≤ rad := by dsimp only [rad]; nlinarith [sq_nonneg r]
        exact ((norm_sub_le _ _).trans (by linarith)).trans hrad_ge
    have hae_eq : {ω | ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat‖ ≤ rad} =ᵐ[P]
        Set.univ := by
      filter_upwards [hae_mem] with ω hω
      simp [hω]
    rw [measureReal_congr hae_eq, probReal_univ]
    linarith
  · rw [not_or, not_lt] at h_triv
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm h_triv.1)
    have h_small : (d : ℝ) * Real.log (4 / γ) / m ≤ 1 := h_triv.2
    let E₁ : Set Ω := {ω | 16 * r ^ 2 * w ≤ ‖(m : ℝ)⁻¹ •
        ∑ k : Fin m, (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat)‖}
    let E₂ : Set Ω := {ω | 576 * r ^ 2 * Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) <
        ‖μ - Matrix.empiricalMean (fun k ↦ Y k ω)‖ ^ 2}
    let G : Set Ω := {ω | ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat‖ ≤ rad}
    have hE₁ := measureReal_matrix_centered_secondMoment_gt_le hm hd h_indep h_meas h_ident
      hr_pos h_bdd hγ0 hγ1
    have hE₂ := measureReal_mean_sub_sq_gt_le hm hd h_indep h_meas h_ident hr_pos h_bdd hγ0 hγ1
      h_small
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h_decomp (ω : Ω) :
        Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat =
          ((m : ℝ)⁻¹ • ∑ k : Fin m, (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat)) -
            Matrix.vecOuterProd (μ - Matrix.empiricalMean (fun k ↦ Y k ω))
              (μ - Matrix.empiricalMean (fun k ↦ Y k ω)) := by
      have hax := Matrix.empiricalCovariance_add_outerProd_sub hm (fun k ↦ Y k ω) μ
      have hsum_sub :
          (m : ℝ)⁻¹ • ∑ k : Fin m, (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat) =
            ((m : ℝ)⁻¹ • ∑ k : Fin m, Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ)) - covMat := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
      rw [hsum_sub, hax]
      abel
    have hsub_compl : Gᶜ ⊆ E₁ ∪ E₂ := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨h1, h2⟩
      simp only [E₁, Set.mem_ofPred_eq, not_le] at h1
      simp only [E₂, Set.mem_ofPred_eq, not_lt] at h2
      have hw_nn : 0 ≤ w := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
      have h1' : ‖(m : ℝ)⁻¹ • ∑ k : Fin m,
          (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat)‖ ≤ 576 * r ^ 2 * w :=
        h1.le.trans (by nlinarith [sq_nonneg r])
      have hnorm_le : ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - covMat‖ ≤ rad := by
        rw [h_decomp ω]
        refine (norm_sub_le _ _).trans ?_
        rw [Matrix.l2_opNorm_vecOuterProd_self]
        calc ‖(m : ℝ)⁻¹ • ∑ k : Fin m,
                (Matrix.vecOuterProd (Y k ω - μ) (Y k ω - μ) - covMat)‖ +
              ‖μ - Matrix.empiricalMean (fun k ↦ Y k ω)‖ ^ 2
            ≤ 576 * r ^ 2 * w +
                576 * r ^ 2 * Real.sqrt ((d : ℝ) * Real.log (4 / γ) / m) := add_le_add h1' h2
          _ = rad := by dsimp only [rad]; ring
      exact hω hnorm_le
    have hG_compl : P.real Gᶜ ≤ γ :=
      (measureReal_mono hsub_compl).trans ((measureReal_union_le E₁ E₂).trans (by linarith))
    have huniv : (1 : ℝ) ≤ P.real G + P.real Gᶜ :=
      probReal_univ.symm.trans_le ((congrArg P.real (Set.union_compl_self G).symm).trans_le
        (measureReal_union_le G Gᶜ))
    linarith

end EmpiricalCovarianceConcentration

/-! ### 3. Positive and Quadratic-Scaling Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma ae_rademacher_fin2_coord (j : Fin 2) :
    ∀ᵐ x : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure),
      x j = 1 ∨ x j = -1 :=
  (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
    j).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id)

private lemma ae_rademacher_fin2_norm_le :
    ∀ᵐ x : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure),
      ‖WithLp.toLp 2 x‖ ≤ Real.sqrt 2 := by
  filter_upwards [ae_rademacher_fin2_coord 0, ae_rademacher_fin2_coord 1] with x hx0 hx1
  have hsq0 : (x 0) ^ 2 = 1 := by rcases hx0 with h | h <;> rw [h] <;> norm_num
  have hsq1 : (x 1) ^ 2 = 1 := by rcases hx1 with h | h <;> rw [h] <;> norm_num
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, hsq0, hsq1]
  norm_num

/-- Positive `EuclideanSpace ℝ (Fin 2)` witness on a product of independent Rademacher laws:
two i.i.d. Rademacher coordinate vectors in `ℝ²` satisfy all hypotheses of
`ProbabilityTheory.iIndepFun.measureReal_l2_opNorm_empiricalCovariance_sub_le` with mean `0`,
population covariance `1`, and a strictly positive confidence lower bound `1 / 2 > 0`. -/
theorem exists_nontrivial_empiricalCovariance_concentration_witness :
    ∃ (P : Measure (Fin 2 → Fin 2 → ℝ))
      (Y : Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure P ∧
        iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧
        (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
        (∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ Real.sqrt 2) ∧
        ∫ ω, Y 0 ω ∂P = 0 ∧
        TauCeti.covMatrix (P.map (Y 0)) = 1 ∧
        (0 : ℝ) < 1 - (1 / 2 : ℝ) ∧
        (1 / 2 : ℝ) ≤ P.real {ω |
          ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) -
            TauCeti.covMatrix (P.map (Y 0))‖ ≤
          576 * (Real.sqrt 2) ^ 2 *
            (max (Real.sqrt (((2 : ℝ) + Real.log (4 / (1 / 2))) / 2))
              (((2 : ℝ) + Real.log (4 / (1 / 2))) / 2) +
              Real.sqrt ((2 : ℝ) * Real.log (4 / (1 / 2)) / 2))} := by
  let Q : Measure (Fin 2 → ℝ) :=
    Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
  let P : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ Q)
  let toEuc : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 x
  have htoEuc_cont : Continuous toEuc := PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
  let Y : Fin 2 → (Fin 2 → Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ toEuc (ω k)
  have h_indep : iIndepFun Y P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ Q) (X := fun _ ↦ toEuc)
      (fun _ ↦ htoEuc_cont.measurable.aemeasurable)
  have h_meas (k : Fin 2) : Measurable (Y k) :=
    htoEuc_cont.measurable.comp (measurable_pi_apply k)
  have h_eval_k (k : Fin 2) : MeasurePreserving (fun ω : Fin 2 → Fin 2 → ℝ ↦ ω k) P Q :=
    measurePreserving_eval (fun _ : Fin 2 ↦ Q) k
  have hmap (j : Fin 2) : P.map (Y j) = Q.map toEuc := by
    change P.map (toEuc ∘ fun ω : Fin 2 → Fin 2 → ℝ ↦ ω j) = Q.map toEuc
    rw [← Measure.map_map htoEuc_cont.measurable (h_eval_k j).measurable, (h_eval_k j).map_eq]
  have h_ident (k : Fin 2) : IdentDistrib (Y k) (Y 0) P P :=
    ⟨(h_meas k).aemeasurable, (h_meas 0).aemeasurable, (hmap k).trans (hmap 0).symm⟩
  have h_bdd (k : Fin 2) : ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ Real.sqrt 2 :=
    (h_eval_k k).quasiMeasurePreserving.ae ae_rademacher_fin2_norm_le
  let hmp (j : Fin 2) : MeasurePreserving (fun x : Fin 2 → ℝ ↦ x j) Q
      TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) j
  have h_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    have h_int_Q : ∫ ω, Y 0 ω ∂P = ∫ x, toEuc x ∂Q := by
      change ∫ ω, toEuc (ω 0) ∂P = ∫ x, toEuc x ∂Q
      rw [← (h_eval_k 0).map_eq,
        integral_map (h_eval_k 0).measurable.aemeasurable htoEuc_cont.aestronglyMeasurable]
    rw [h_int_Q]
    ext j
    have hj_eval := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm
      (Integrable.of_bound htoEuc_cont.aestronglyMeasurable (Real.sqrt 2)
        ae_rademacher_fin2_norm_le)).symm
    have hj_rad : ∫ x : Fin 2 → ℝ, x j ∂Q = 0 := by
      rw [← integral_map (f := fun x : ℝ ↦ x) (hmp j).measurable.aemeasurable
        measurable_id.aestronglyMeasurable, (hmp j).map_eq]
      exact TauCeti.Probability.integral_id_rademacherMeasure
    simpa [toEuc] using hj_eval.trans hj_rad
  have h_cov : TauCeti.covMatrix (P.map (Y 0)) = 1 := by
    have hQ_memLp (i : Fin 2) : MemLp (fun x : Fin 2 → ℝ ↦ x i) 2 Q := by
      refine MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 ?_
      filter_upwards [ae_rademacher_fin2_coord i] with x hx
      rcases hx with h | h <;> rw [h] <;> norm_num
    ext i j
    rw [TauCeti.covMatrix_apply, hmap 0,
      ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop)
        htoEuc_cont.measurable.aemeasurable]
    simp only [toEuc]
    by_cases hij : i = j
    · subst hij
      have hvar_i : Var[fun x : Fin 2 → ℝ ↦ x i; Q] = 1 := by
        rw [← TauCeti.Probability.variance_id_rademacherMeasure, ← (hmp i).map_eq,
          ProbabilityTheory.variance_id_map (hmp i).measurable.aemeasurable]
      rw [ProbabilityTheory.covariance_self (measurable_pi_apply i).aemeasurable, hvar_i]
      simp
    · have hindep_ij : (fun x : Fin 2 → ℝ ↦ x i) ⟂ᵢ[Q] (fun x : Fin 2 → ℝ ↦ x j) :=
        (iIndepFun_pi (μ := fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
          (X := fun _ (r : ℝ) ↦ r) (fun _ ↦ aemeasurable_id)).indepFun hij
      rw [hindep_ij.covariance_eq_zero (hQ_memLp i) (hQ_memLp j)]
      simp [hij]
  have hconc := h_indep.measureReal_l2_opNorm_empiricalCovariance_sub_le
    (hm := by decide) (hd := by decide) h_meas h_ident
    (r := Real.sqrt 2) (γ := 1 / 2) (Real.sqrt_nonneg 2) h_bdd (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hconc
  exact ⟨P, Y, inferInstance, inferInstance, h_indep, h_meas, h_ident, h_bdd, h_mean, h_cov,
    by norm_num, hconc⟩

private lemma exists_counterexample_linear_radius_aux
    (hP_prob : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 2)))
    {κ γ : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let P : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
    ∃ r > 0, ∃ Y : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1),
      iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧
      (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
      (∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r) ∧
      γ < P.real {ω | κ * r *
        (max (Real.sqrt (((1 : ℝ) + Real.log (4 / γ)) / 1))
          (((1 : ℝ) + Real.log (4 / γ)) / 1) +
          Real.sqrt ((1 : ℝ) * Real.log (4 / γ) / 1)) <
        ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) -
          TauCeti.covMatrix (P.map (Y 0))‖} := by
  intro P
  let factor : ℝ :=
    max (Real.sqrt (((1 : ℝ) + Real.log (4 / γ)) / 1))
      (((1 : ℝ) + Real.log (4 / γ)) / 1) +
      Real.sqrt ((1 : ℝ) * Real.log (4 / γ) / 1)
  let r : ℝ := κ * factor + 1
  have hfactor_nn : 0 ≤ factor :=
    add_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hr_pos : 0 < r := by positivity
  let y₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if ω = 0 then r else -r)
  let Y : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y₀
  have h_meas (k : Fin 1) : Measurable (Y k) := measurable_of_finite (Y k)
  have h_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS1 : S = {0} := by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Fin.eq_zero i, fun hi ↦ by obtain ⟨j, _⟩ := hSne; rwa [hi, ← Fin.eq_zero j]⟩
      subst hS1; simp
  have h_ident (k : Fin 1) : IdentDistrib (Y k) (Y 0) P P := by
    rw [Subsingleton.elim k 0]; exact IdentDistrib.refl (h_meas 0).aemeasurable
  have h_bdd (k : Fin 1) : ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [EuclideanSpace.norm_eq]
    fin_cases ω <;> simp [Y, y₀, hr_pos.le]
  have hemp_zero (ω : Fin 2) : Matrix.empiricalCovariance (fun k ↦ Y k ω) = 0 := by
    have hmean : Matrix.empiricalMean (fun k : Fin 1 ↦ Y k ω) = Y 0 ω := by
      simp [Matrix.empiricalMean_def]
    ext i j; simp [Matrix.empiricalCovariance_def, hmean]
  have hcov_entry : TauCeti.covMatrix (P.map (Y 0)) 0 0 = r ^ 2 := by
    rw [TauCeti.covMatrix_apply,
      ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop) (h_meas 0).aemeasurable]
    let f : Fin 2 → ℝ := fun ω ↦ (Y 0 ω) 0
    have hf_mean : ∫ ω, f ω ∂P = 0 := by
      rw [integral_fintype Integrable.of_finite]; simp [P, Fin.sum_univ_two, f, Y, y₀]
    have hf_memLp : MemLp f 2 P :=
      MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable r
        (Filter.Eventually.of_forall fun ω ↦ by fin_cases ω <;> simp [f, Y, y₀, abs_of_pos hr_pos])
    change cov[f, f; P] = r ^ 2
    rw [ProbabilityTheory.covariance_eq_sub hf_memLp hf_memLp,
      hf_mean, mul_zero, sub_zero, integral_fintype (Integrable.of_finite (f := f * f))]
    simp [P, Fin.sum_univ_two, f, Y, y₀]; ring
  have hcov_norm : ‖TauCeti.covMatrix (P.map (Y 0))‖ = r ^ 2 := by
    have hdiag : TauCeti.covMatrix (P.map (Y 0)) = Matrix.diagonal (fun _ : Fin 1 ↦ r ^ 2) := by
      ext i j; fin_cases i; fin_cases j; simpa using hcov_entry
    rw [hdiag, Matrix.l2_opNorm_diagonal]; simp [Pi.norm_def]
  have hevent : {ω : Fin 2 | κ * r * factor <
      ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) - TauCeti.covMatrix (P.map (Y 0))‖} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hemp_zero, zero_sub, norm_neg, hcov_norm]
    have hlt : κ * factor < r := by dsimp only [r]; linarith
    nlinarith
  refine ⟨r, hr_pos, Y, h_indep, h_meas, h_ident, h_bdd, ?_⟩
  rw [hevent, probReal_univ]; exact hγ1

/-- Quadratic-scaling sharpness witness on `EuclideanSpace ℝ (Fin 1)` over a two-point `Fin 2`
sample space: for every `κ > 0` and every `γ ∈ (0, 1)` (and specifically at `γ = 1 / 2`), there
exists `r > 0` and an i.i.d. bounded sample violating the linear-in-`r` bound
`‖empiricalCovariance (Y · ω) - Σ‖ ≤ κ * r * (...)` with probability `1 > γ`. -/
theorem exists_counterexample_linear_radius_empiricalCovariance :
    ∃ (P : Measure (Fin 2)), IsProbabilityMeasure P ∧
      (∀ {κ γ : ℝ}, 0 < κ → 0 < γ → γ < 1 →
        ∃ r > 0, ∃ Y : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1),
          iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧
          (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
          (∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r) ∧
          γ < P.real {ω | κ * r *
            (max (Real.sqrt (((1 : ℝ) + Real.log (4 / γ)) / 1))
              (((1 : ℝ) + Real.log (4 / γ)) / 1) +
              Real.sqrt ((1 : ℝ) * Real.log (4 / γ) / 1)) <
            ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) -
              TauCeti.covMatrix (P.map (Y 0))‖}) ∧
      (∀ {κ : ℝ}, 0 < κ →
        ∃ r > 0, ∃ Y : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1),
          iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧
          (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
          (∀ k, ∀ᵐ ω ∂P, ‖Y k ω‖ ≤ r) ∧
          (1 / 2 : ℝ) < P.real {ω | κ * r *
            (max (Real.sqrt (((1 : ℝ) + Real.log (4 / (1 / 2 : ℝ))) / 1))
              (((1 : ℝ) + Real.log (4 / (1 / 2 : ℝ))) / 1) +
              Real.sqrt ((1 : ℝ) * Real.log (4 / (1 / 2 : ℝ)) / 1)) <
            ‖Matrix.empiricalCovariance (fun k ↦ Y k ω) -
              TauCeti.covMatrix (P.map (Y 0))‖}) := by
  let P : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by dsimp only [P]
        rw [smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
        exact ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num)⟩
  exact ⟨P, hP_prob,
    fun hκ hγ0 hγ1 ↦ exists_counterexample_linear_radius_aux hP_prob hκ hγ0 hγ1,
    fun hκ ↦ exists_counterexample_linear_radius_aux hP_prob hκ (by norm_num) (by norm_num)⟩

end Witnesses

end ProbabilityTheory
