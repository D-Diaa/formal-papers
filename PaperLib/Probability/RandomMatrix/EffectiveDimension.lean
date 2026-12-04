module

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Matrix Effective Dimension, Real PSD Resolvent Calculus, and Weak Spectral Trace Convergence

This module develops deterministic matrix-analytic and weak-convergence foundations for
sample-covariance resolvents and ridge regularization:

1. **Matrix effective dimension** (`Matrix.effectiveDim`): for a square real matrix `Σ` and
   scalar `lam`, `Σ.effectiveDim lam = (Σ * (Σ + lam • 1)⁻¹).trace`. For positive-semidefinite
   `Σ` and `0 < lam`, we express `effectiveDim` in terms of the resolvent trace, eigenvalues,
   and spectral measure, prove monotonicity in `lam` and bounds `0 ≤ d_eff(Σ, lam) ≤ card ι`
   (strict when `Nonempty ι`), and bridge `Matrix.effectiveDim` to
   `ContinuousLinearMap.effectiveDim` on `EuclideanSpace ℝ ι`.
2. **Real PSD resolvent calculus** (`Matrix.PosSemidef`): invertibility, positive definiteness,
   Euclidean operator-norm bounds (`‖(1 - z • S)⁻¹‖ ≤ 1`, `‖(S + lam • 1)⁻¹‖ ≤ lam⁻¹`,
   `‖(c • S + lam • 1)⁻¹ * (c • S)‖ ≤ 1`), trace bounds, coercivity lower bounds on matrix
   products, and the real symmetric Sherman–Morrison rank-one resolvent update at `z ≤ 0`.
3. **Spectral CDF convergence to weak and uniform trace convergence** (`ProbabilityTheory`):
   almost-everywhere convergence of spectral CDFs on `[0, ∞)` implies weak convergence of
   empirical spectral measures; weak convergence of probability measures on `ℝ` yields uniform
   convergence of `∫ (1 + c * max t 0)⁻¹ dμ_k` (and `∫ (1 + c * t)⁻¹ dμ_k` when supported on
   `[0, ∞)`) on compact intervals `[a, b] ⊂ (0, ∞)` and asymptotic convergence of the normalized
   effective dimension `d_eff(Σ_k, lam) / n_k`.

## Main declarations

* `Matrix.effectiveDim`, `Matrix.effectiveDim_def`, `Matrix.effectiveDim_zero`,
  `Matrix.effectiveDim_one`, `Matrix.effectiveDim_eq_card_sub_smul_trace_inv`,
  `Matrix.effectiveDim_eq_sum_eigenvalues`, `Matrix.effectiveDim_nonneg`,
  `Matrix.effectiveDim_le_card`, `Matrix.effectiveDim_lt_card_of_nonempty`,
  `Matrix.effectiveDim_antitone_lam`,
  `Matrix.effectiveDim_eq_card_mul_integral_spectralMeasure`,
  `Matrix.effectiveDim_eq_clm_effectiveDim`: matrix effective dimension and its spectral,
  monotonicity, and operator-theoretic bridge API.
* `Matrix.PosSemidef.posDef_one_sub_smul`, `Matrix.PosSemidef.isUnit_one_sub_smul`,
  `Matrix.PosSemidef.posDef_add_smul_one`,
  `Matrix.PosSemidef.l2_opNorm_inv_one_sub_smul_le_one`,
  `Matrix.PosSemidef.l2_opNorm_inv_add_smul_one_le`,
  `Matrix.PosSemidef.l2_opNorm_inv_add_smul_one_mul_le_one`,
  `Matrix.PosSemidef.trace_inv_one_sub_smul_nonneg`,
  `Matrix.PosSemidef.trace_inv_one_sub_smul_pos`,
  `Matrix.PosSemidef.trace_inv_one_sub_smul_le_card`,
  `Matrix.PosSemidef.minEig_mul_norm_le_l2_opNorm_mul`,
  `Matrix.PosSemidef.l2_opNorm_inv_add_smul_one_mul_ge`,
  `Matrix.PosSemidef.one_sub_mul_dotProduct_inv_pos`,
  `Matrix.PosSemidef.inv_one_sub_smul_add_vecMulVec`,
  `Matrix.PosSemidef.inv_one_sub_smul_add_vecMulVec_mulVec`,
  `Matrix.PosSemidef.one_add_mul_dotProduct_inv_one_sub_smul_add_eq`,
  `Matrix.PosSemidef.one_add_mul_dotProduct_inv_one_sub_smul_add_mem_Ioc`,
  `Matrix.PosSemidef.inv_one_sub_smul_add_vecMulVec_mulVec_eq`: real positive-semidefinite
  resolvent bounds and rank-one Sherman–Morrison update calculus.
* `ProbabilityTheory.tendsto_spectralMeasure_of_ae_cdf`,
  `ProbabilityTheory.tendsto_uniform_integral_inv_one_add_mul_of_tendsto_spectralMeasure`,
  `ProbabilityTheory.tendsto_uniform_integral_inv_one_add_mul_of_measure_Iio_eq_zero`,
  `ProbabilityTheory.effectiveDim_div_tendsto_of_tendsto`: weak convergence from a.e. spectral
  CDF convergence, uniform resolvent-trace convergence on compact positive intervals, and
  normalized effective dimension limits.
* `Matrix.effectiveDim_diagonal_finTwo`: concrete `Fin 2` non-vacuity witness on
  `Matrix.diagonal ![1, 3]`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

/-! ### Real PSD resolvent calculus -/

namespace Matrix.PosSemidef

section PosDefBasic

variable {ι : Type*} [DecidableEq ι]

/-- For a real positive-semidefinite matrix `S` and `z ≤ 0`, the shifted matrix `1 - z • S` is
positive definite. -/
theorem posDef_one_sub_smul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {z : ℝ} (hz : z ≤ 0) :
    (1 - z • S).PosDef := by
  have h1 : (1 - z • S) = 1 + (-z) • S := by
    rw [sub_eq_add_neg, neg_smul]
  rw [h1]
  exact PosDef.one.add_posSemidef (hS.smul (neg_nonneg.mpr hz))

/-- For a real positive-semidefinite matrix `S` and `0 < lam`, `S + lam • 1` is positive
definite. -/
theorem posDef_add_smul_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (S + lam • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [add_comm]
  exact (PosDef.one.smul hlam).add_posSemidef hS

end PosDefBasic

section Resolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive-semidefinite matrix `S` and `z ≤ 0`, `1 - z • S` is invertible. -/
theorem isUnit_one_sub_smul {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {z : ℝ} (hz : z ≤ 0) :
    IsUnit (1 - z • S) :=
  (hS.posDef_one_sub_smul hz).isUnit

private lemma isUnit_add_smul_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) : IsUnit (S + lam • (1 : Matrix ι ι ℝ)) :=
  (hS.posDef_add_smul_one hlam).isUnit

private lemma notMem_spectrum_neg_of_posSemidef {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) : -lam ∉ spectrum ℝ S := by
  rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro ⟨i, hi⟩
  linarith [hS.eigenvalues_nonneg i]

private lemma inv_add_smul_one_eq_conjStarAlgAut {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (S + lam • (1 : Matrix ι ι ℝ))⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hS.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (hS.isHermitian.eigenvalues j + lam)⁻¹) := by
  have hsub : S + lam • (1 : Matrix ι ι ℝ) = S - (-lam) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hsub, hS.isHermitian.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
    (notMem_spectrum_neg_of_posSemidef hS hlam)]
  congr 2
  ext j
  simp [sub_neg_eq_add]

private lemma inv_one_sub_smul_eq_conjStarAlgAut {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) :
    (1 - z • S)⁻¹ =
      Unitary.conjStarAlgAut ℝ _ hS.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (1 - z * hS.isHermitian.eigenvalues j)⁻¹) := by
  have hne (j : ι) : 1 - z * hS.isHermitian.eigenvalues j ≠ 0 := by
    have : 0 ≤ (-z) * hS.isHermitian.eigenvalues j :=
      mul_nonneg (neg_nonneg.mpr hz) (hS.eigenvalues_nonneg j)
    linarith
  refine Matrix.inv_eq_right_inv ?_
  have h1 : 1 - z • S =
      Unitary.conjStarAlgAut ℝ _ hS.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ 1 - z * hS.isHermitian.eigenvalues j) := by
    have hdiag : (diagonal fun j ↦ 1 - z * hS.isHermitian.eigenvalues j) =
        1 - z • diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) := by
      simp [← diagonal_one, ← diagonal_sub, ← diagonal_smul, Pi.smul_def]
    rw [hdiag, map_sub, map_one, map_smul, ← hS.isHermitian.spectral_theorem]
  rw [h1, ← map_mul, diagonal_mul_diagonal]
  simp [mul_inv_cancel₀ (hne _)]

/-- For a real positive-semidefinite matrix `S` and `z ≤ 0`, the Euclidean operator norm of
`(1 - z • S)⁻¹` is at most `1`. -/
theorem l2_opNorm_inv_one_sub_smul_le_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) : ‖(1 - z • S)⁻¹‖ ≤ 1 := by
  rw [inv_one_sub_smul_eq_conjStarAlgAut hS hz, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
  have hden : 1 ≤ 1 - z * hS.isHermitian.eigenvalues j := by
    have : 0 ≤ (-z) * hS.isHermitian.eigenvalues j :=
      mul_nonneg (neg_nonneg.mpr hz) (hS.eigenvalues_nonneg j)
    linarith
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hden))]
  exact inv_le_one_of_one_le₀ hden

/-- For a real positive-semidefinite matrix `S` and `0 < lam`, the Euclidean operator norm of
`(S + lam • 1)⁻¹` is at most `lam⁻¹`. -/
theorem l2_opNorm_inv_add_smul_one_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) : ‖(S + lam • (1 : Matrix ι ι ℝ))⁻¹‖ ≤ lam⁻¹ := by
  rw [inv_add_smul_one_eq_conjStarAlgAut hS hlam, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlam.le)).2 fun j ↦ ?_
  have hj : 0 ≤ hS.isHermitian.eigenvalues j := hS.eigenvalues_nonneg j
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ hlam (by linarith)

/-- For a real positive-semidefinite matrix `S`, `0 ≤ c`, and `0 < lam`, the shrinkage operator
`(c • S + lam • 1)⁻¹ * (c • S)` has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_inv_add_smul_one_mul_le_one {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) :
    ‖(c • S + lam • (1 : Matrix ι ι ℝ))⁻¹ * (c • S)‖ ≤ 1 := by
  have hcS : (c • S).PosSemidef := hS.smul hc
  have hprod : (c • S + lam • (1 : Matrix ι ι ℝ))⁻¹ * (c • S) =
      Unitary.conjStarAlgAut ℝ _ hcS.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (hcS.isHermitian.eigenvalues j + lam)⁻¹ *
          hcS.isHermitian.eigenvalues j) := by
    rw [inv_add_smul_one_eq_conjStarAlgAut hcS hlam]
    conv_lhs => rhs; rw [hcS.isHermitian.spectral_theorem]
    rw [← map_mul, diagonal_mul_diagonal]
    rfl
  rw [hprod, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
  have hj : 0 ≤ hcS.isHermitian.eigenvalues j := hcS.eigenvalues_nonneg j
  have hden : 0 < hcS.isHermitian.eigenvalues j + lam := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hden.le) hj), inv_mul_le_iff₀ hden, mul_one]
  linarith

/-- For a real positive-semidefinite matrix `S` and `z ≤ 0`, `trace ((1 - z • S)⁻¹) ≥ 0`. -/
theorem trace_inv_one_sub_smul_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) : 0 ≤ (1 - z • S)⁻¹.trace := by
  rw [inv_one_sub_smul_eq_conjStarAlgAut hS hz, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hS.isHermitian.eigenvectorUnitary.2, one_mul, trace_diagonal]
  refine Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr ?_
  have : 0 ≤ (-z) * hS.isHermitian.eigenvalues j :=
    mul_nonneg (neg_nonneg.mpr hz) (hS.eigenvalues_nonneg j)
  linarith

/-- For a nonempty real positive-semidefinite matrix `S` and `z ≤ 0`,
`0 < trace ((1 - z • S)⁻¹)`. -/
theorem trace_inv_one_sub_smul_pos [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) : 0 < (1 - z • S)⁻¹.trace := by
  rw [inv_one_sub_smul_eq_conjStarAlgAut hS hz, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hS.isHermitian.eigenvectorUnitary.2, one_mul, trace_diagonal]
  refine Finset.sum_pos (fun j _ ↦ inv_pos.mpr ?_) Finset.univ_nonempty
  have : 0 ≤ (-z) * hS.isHermitian.eigenvalues j :=
    mul_nonneg (neg_nonneg.mpr hz) (hS.eigenvalues_nonneg j)
  linarith

/-- For a real positive-semidefinite matrix `S` and `z ≤ 0`,
`trace ((1 - z • S)⁻¹) ≤ card ι`. -/
theorem trace_inv_one_sub_smul_le_card {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z : ℝ} (hz : z ≤ 0) : (1 - z • S)⁻¹.trace ≤ Fintype.card ι := by
  rw [inv_one_sub_smul_eq_conjStarAlgAut hS hz, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hS.isHermitian.eigenvectorUnitary.2, one_mul, trace_diagonal]
  calc ∑ j : ι, (1 - z * hS.isHermitian.eigenvalues j)⁻¹
      ≤ ∑ _j : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ inv_le_one_of_one_le₀ ?_
        have : 0 ≤ (-z) * hS.isHermitian.eigenvalues j :=
          mul_nonneg (neg_nonneg.mpr hz) (hS.eigenvalues_nonneg j)
        linarith
    _ = Fintype.card ι := by simp

/-- If a real positive-semidefinite matrix `A` satisfies the coercivity bound
`σ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ` with `0 ≤ σ`, then `σ * ‖B‖ ≤ ‖A * B‖` for every square matrix `B`. -/
theorem minEig_mul_norm_le_l2_opNorm_mul {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {σ : ℝ}
    (hσ : 0 ≤ σ) (hcoer : ∀ v : EuclideanSpace ℝ ι, σ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ)
    (B : Matrix ι ι ℝ) : σ * ‖B‖ ≤ ‖A * B‖ := by
  have heig : ∀ i : ι, σ ≤ hA.isHermitian.eigenvalues i := fun i ↦ by
    let v := hA.isHermitian.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.norm_eq_one i
    have hAv : A.toEuclideanLin v = (hA.isHermitian.eigenvalues i) • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul, v] using
        hA.isHermitian.mulVec_eigenvectorBasis i
    have h := hcoer v
    rw [hAv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] at h
    simpa using h
  rw [← Matrix.l2_opNorm_toEuclideanCLM B, ← Matrix.l2_opNorm_toEuclideanCLM (A * B)]
  have hvec : ∀ v : EuclideanSpace ℝ ι, σ * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := fun v ↦ by
    have hsq : σ ^ 2 * ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
      let b := hA.isHermitian.eigenvectorBasis
      have hnv : ‖v‖ ^ 2 = ∑ i : ι, ‖b.repr v i‖ ^ 2 := by
        rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
      have hAv_repr : ∀ i : ι, b.repr (A.toEuclideanLin v) i =
          hA.isHermitian.eigenvalues i * b.repr v i := fun i ↦ by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
        have hbi : A.toEuclideanLin (b i) = (hA.isHermitian.eigenvalues i) • b i := by
          apply WithLp.ofLp_injective 2
          simpa only [toLpLin_apply, WithLp.ofLp_smul, b] using
            hA.isHermitian.mulVec_eigenvectorBasis i
        have hsym : ⟪b i, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin (b i), v⟫_ℝ := by
          have := LinearMap.adjoint_inner_right (A.toEuclideanLin) v (b i)
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq] at this
          rw [real_inner_comm (A.toEuclideanLin v) (b i), ← this, real_inner_comm]
        rw [hsym, hbi, real_inner_smul_left]
      have hnAv : ‖A.toEuclideanLin v‖ ^ 2 =
          ∑ i : ι, (hA.isHermitian.eigenvalues i) ^ 2 * ‖b.repr v i‖ ^ 2 := by
        rw [← b.repr.norm_map (A.toEuclideanLin v), PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hAv_repr i, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hnv, hnAv, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ (heig i) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (A.toEuclideanLin v), mul_nonneg hσ (norm_nonneg v)]
  have hbound : ∀ x : EuclideanSpace ℝ ι,
      σ * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) B) x‖ ≤
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B)) x‖ := fun x ↦ by
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B)) x =
        A.toEuclideanLin ((Matrix.toEuclideanCLM (𝕜 := ℝ) B) x) := by
      rw [map_mul, mul_apply_eq_comp, Matrix.toEuclideanCLM_apply]
    rw [hmul]
    exact hvec _
  rcases eq_or_lt_of_le hσ with rfl | hσpos
  · simp [norm_nonneg]
  · rw [← le_div_iff₀' hσpos]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hσ) fun x ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hσpos]
    exact (hbound x).trans (ContinuousLinearMap.le_opNorm _ x)

/-- If `A` is real positive semidefinite with `‖A‖ ≤ σMax` and `0 < lam`, then
`(σMax + lam)⁻¹ * ‖B‖ ≤ ‖(A + lam • 1)⁻¹ * B‖` for any matrix `B`. -/
theorem l2_opNorm_inv_add_smul_one_mul_ge {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {σMax lam : ℝ} (hAmax : ‖A‖ ≤ σMax) (hlam : 0 < lam) (B : Matrix ι ι ℝ) :
    (σMax + lam)⁻¹ * ‖B‖ ≤ ‖(A + lam • (1 : Matrix ι ι ℝ))⁻¹ * B‖ := by
  have hσnn : 0 ≤ σMax := (norm_nonneg A).trans hAmax
  have hpos : 0 < σMax + lam := by linarith
  have hnorm_shift : ‖A + lam • (1 : Matrix ι ι ℝ)‖ ≤ σMax + lam := by
    calc ‖A + lam • (1 : Matrix ι ι ℝ)‖
        ≤ ‖A‖ + ‖lam • (1 : Matrix ι ι ℝ)‖ := norm_add_le _ _
      _ = ‖A‖ + |lam| * ‖(1 : Matrix ι ι ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ σMax + lam * 1 := by
          rw [abs_of_pos hlam]
          exact add_le_add hAmax (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hlam.le)
      _ = σMax + lam := by ring
  have hB : B = (A + lam • (1 : Matrix ι ι ℝ)) * ((A + lam • (1 : Matrix ι ι ℝ))⁻¹ * B) := by
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hA.isUnit_add_smul_one hlam)),
      Matrix.one_mul]
  have hmul : ‖B‖ ≤ (σMax + lam) * ‖(A + lam • (1 : Matrix ι ι ℝ))⁻¹ * B‖ := by
    conv_lhs => rw [hB]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hnorm_shift (norm_nonneg _))
  rw [inv_mul_le_iff₀ hpos]
  exact hmul

/-- For a real positive-semidefinite matrix `S`, `z ≤ 0`, `0 ≤ c`, and vector `u : ι → ℝ`,
the Sherman–Morrison denominator `1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u))` is strictly
positive. -/
theorem one_sub_mul_dotProduct_inv_pos {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    0 < 1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)) := by
  have hR : (1 - z • S)⁻¹.PosDef := (hS.posDef_one_sub_smul hz).inv
  have hq : 0 ≤ u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u) := by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg u
  have hprod : 0 ≤ (-z) * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hz) hc) hq
  linarith

/-- Real symmetric Sherman–Morrison rank-one resolvent update at `z ≤ 0`: for `S.PosSemidef`,
`0 ≤ c`, `u : ι → ℝ`, and `R = (1 - z • S)⁻¹`,
`(1 - z • (S + c • vecMulVec u u))⁻¹ =
  R + (z * c / (1 - z * c * (u ⬝ᵥ (R *ᵥ u)))) • vecMulVec (R *ᵥ u) (R *ᵥ u)`. -/
theorem inv_one_sub_smul_add_vecMulVec {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    (1 - z • (S + c • vecMulVec u u))⁻¹ =
      (1 - z • S)⁻¹ +
        (z * c / (1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)))) •
          vecMulVec ((1 - z • S)⁻¹ *ᵥ u) ((1 - z • S)⁻¹ *ᵥ u) := by
  set R := (1 - z • S)⁻¹
  have hA : IsUnit (1 - z • S) := hS.isUnit_one_sub_smul hz
  have hden_pos : 0 < 1 - z * c * (u ⬝ᵥ (R *ᵥ u)) :=
    hS.one_sub_mul_dotProduct_inv_pos hz hc u
  have hrew : 1 - z • (S + c • vecMulVec u u) =
      (1 - z • S) + vecMulVec ((-z * c) • u) u := by
    rw [smul_add, sub_add_eq_sub_sub, smul_smul, smul_vecMulVec, sub_eq_add_neg,
      ← neg_smul, neg_mul]
  have hq : 1 + u ⬝ᵥ (R *ᵥ ((-z * c) • u)) = 1 - z * c * (u ⬝ᵥ (R *ᵥ u)) := by
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hd : IsUnit (1 + u ⬝ᵥ (R *ᵥ ((-z * c) • u))) := by
    rw [hq]
    exact isUnit_iff_ne_zero.mpr hden_pos.ne'
  have hsym : u ᵥ* R = R *ᵥ u := by
    have hRt : Rᵀ = R := (hS.posDef_one_sub_smul hz).inv.isHermitian.eq
    rw [← mulVec_transpose, hRt]
  have hsm := Matrix.inv_add_vecMulVec (1 - z • S) hA ((-z * c) • u) u hd
  rw [← hrew] at hsm
  rw [hsm, hq, hsym, Ring.inverse_eq_inv', mulVec_smul, smul_vecMulVec, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  rw [div_eq_mul_inv]
  ring

omit [DecidableEq ι] in
private lemma vecMulVec_mulVec_eq (v w x : ι → ℝ) :
    vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of the updated resolvent `(1 - z • (S + c • u uᵀ))⁻¹` on the perturbation vector `u`:
`R' *ᵥ u = (1 - z * c * (u ⬝ᵥ (R *ᵥ u)))⁻¹ • (R *ᵥ u)`. -/
theorem inv_one_sub_smul_add_vecMulVec_mulVec {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    (1 - z • (S + c • vecMulVec u u))⁻¹ *ᵥ u =
      (1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)))⁻¹ • ((1 - z • S)⁻¹ *ᵥ u) := by
  rw [hS.inv_one_sub_smul_add_vecMulVec hz hc u, add_mulVec, smul_mulVec,
    vecMulVec_mulVec_eq, dotProduct_comm ((1 - z • S)⁻¹ *ᵥ u) u, smul_smul]
  set R := (1 - z • S)⁻¹
  set q := u ⬝ᵥ (R *ᵥ u)
  have hden : 1 - z * c * q ≠ 0 := (hS.one_sub_mul_dotProduct_inv_pos hz hc u).ne'
  calc R *ᵥ u + (z * c / (1 - z * c * q) * q) • (R *ᵥ u)
      = (1 : ℝ) • (R *ᵥ u) + (z * c / (1 - z * c * q) * q) • (R *ᵥ u) := by rw [one_smul]
    _ = (1 + z * c / (1 - z * c * q) * q) • (R *ᵥ u) := (add_smul _ _ _).symm
    _ = (1 - z * c * q)⁻¹ • (R *ᵥ u) := by
        congr 1
        field_simp [hden]
        ring

/-- Reciprocal identity relating the Sherman–Morrison factors of `R' = (1 - z • (S + c u uᵀ))⁻¹`
and `R = (1 - z • S)⁻¹`:
`1 + z * c * (u ⬝ᵥ (R' *ᵥ u)) = (1 - z * c * (u ⬝ᵥ (R *ᵥ u)))⁻¹`. -/
theorem one_add_mul_dotProduct_inv_one_sub_smul_add_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    1 + z * c * (u ⬝ᵥ ((1 - z • (S + c • vecMulVec u u))⁻¹ *ᵥ u)) =
      (1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)))⁻¹ := by
  rw [hS.inv_one_sub_smul_add_vecMulVec_mulVec hz hc u, dotProduct_smul, smul_eq_mul]
  set q := u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)
  have hden : 1 - z * c * q ≠ 0 := (hS.one_sub_mul_dotProduct_inv_pos hz hc u).ne'
  field_simp [hden]
  ring

/-- The updated Sherman–Morrison factor `1 + z * c * (u ⬝ᵥ (R' *ᵥ u))` lies in `(0, 1]`. -/
theorem one_add_mul_dotProduct_inv_one_sub_smul_add_mem_Ioc {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    1 + z * c * (u ⬝ᵥ ((1 - z • (S + c • vecMulVec u u))⁻¹ *ᵥ u)) ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [hS.one_add_mul_dotProduct_inv_one_sub_smul_add_eq hz hc u]
  have hR : (1 - z • S)⁻¹.PosDef := (hS.posDef_one_sub_smul hz).inv
  have hq : 0 ≤ u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u) := by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg u
  have hge : 1 ≤ 1 - z * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)) := by
    have : 0 ≤ (-z) * c * (u ⬝ᵥ ((1 - z • S)⁻¹ *ᵥ u)) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hz) hc) hq
    linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hge), inv_le_one_of_one_le₀ hge⟩

/-- Self-consistent rank-one resolvent action:
`R' *ᵥ u = (1 + z * c * (u ⬝ᵥ (R' *ᵥ u))) • (R *ᵥ u)`. -/
theorem inv_one_sub_smul_add_vecMulVec_mulVec_eq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {z c : ℝ} (hz : z ≤ 0) (hc : 0 ≤ c) (u : ι → ℝ) :
    (1 - z • (S + c • vecMulVec u u))⁻¹ *ᵥ u =
      (1 + z * c * (u ⬝ᵥ ((1 - z • (S + c • vecMulVec u u))⁻¹ *ᵥ u))) • ((1 - z • S)⁻¹ *ᵥ u) := by
  rw [hS.one_add_mul_dotProduct_inv_one_sub_smul_add_eq hz hc u,
    hS.inv_one_sub_smul_add_vecMulVec_mulVec hz hc u]

end Resolvent

end Matrix.PosSemidef

/-! ### Matrix effective dimension -/

namespace Matrix

section EffectiveDimension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **effective dimension** (ridge degrees of freedom) of a square real matrix `S` at
regularization parameter `lam`, defined by `d_eff(S, lam) = tr(S (S + lam • 1)⁻¹)`. -/
def effectiveDim (S : Matrix ι ι ℝ) (lam : ℝ) : ℝ :=
  (S * (S + lam • (1 : Matrix ι ι ℝ))⁻¹).trace

/-- Definitional unfolding of `Matrix.effectiveDim`. -/
theorem effectiveDim_def (S : Matrix ι ι ℝ) (lam : ℝ) :
    S.effectiveDim lam = (S * (S + lam • (1 : Matrix ι ι ℝ))⁻¹).trace := by
  rfl

/-- The effective dimension of the zero matrix is `0`. -/
@[simp, grind =]
theorem effectiveDim_zero (lam : ℝ) : (0 : Matrix ι ι ℝ).effectiveDim lam = 0 := by
  rw [effectiveDim_def, Matrix.zero_mul, trace_zero]

/-- The effective dimension of the identity matrix at `lam` is `card ι * (1 + lam)⁻¹`. -/
@[simp, grind =]
theorem effectiveDim_one (lam : ℝ) :
    (1 : Matrix ι ι ℝ).effectiveDim lam = (Fintype.card ι : ℝ) * (1 + lam)⁻¹ := by
  rw [effectiveDim_def, Matrix.one_mul]
  have h1 : (1 : Matrix ι ι ℝ) + lam • (1 : Matrix ι ι ℝ) = (1 + lam) • (1 : Matrix ι ι ℝ) := by
    rw [add_smul, one_smul]
  rw [h1]
  by_cases h : 1 + lam = 0
  · simp [h]
  · have hinv : ((1 + lam) • (1 : Matrix ι ι ℝ))⁻¹ = (1 + lam)⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h, one_smul]
    rw [hinv, trace_smul, trace_one, smul_eq_mul, mul_comm]

/-- For a real positive-semidefinite matrix `S` and `0 < lam`,
`S.effectiveDim lam = card ι - lam * tr((S + lam • 1)⁻¹)`. -/
theorem effectiveDim_eq_card_sub_smul_trace_inv {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    S.effectiveDim lam = (Fintype.card ι : ℝ) - lam * (S + lam • (1 : Matrix ι ι ℝ))⁻¹.trace := by
  have hu : IsUnit (S + lam • (1 : Matrix ι ι ℝ)) := hS.isUnit_add_smul_one hlam
  have hsplit : S * (S + lam • (1 : Matrix ι ι ℝ))⁻¹ =
      1 - lam • (S + lam • (1 : Matrix ι ι ℝ))⁻¹ := by
    have hmul : (S + lam • (1 : Matrix ι ι ℝ)) * (S + lam • (1 : Matrix ι ι ℝ))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu)
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
    exact eq_sub_of_add_eq hmul
  rw [effectiveDim_def, hsplit, trace_sub, trace_one, trace_smul, smul_eq_mul]

/-- Eigenvalue expansion of `Matrix.effectiveDim`: for `S.PosSemidef` and `0 < lam`,
`S.effectiveDim lam = ∑ i, λ_i / (λ_i + lam)`. -/
theorem effectiveDim_eq_sum_eigenvalues {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    S.effectiveDim lam =
      ∑ i : ι, hS.isHermitian.eigenvalues i / (hS.isHermitian.eigenvalues i + lam) := by
  have hsub : S + lam • (1 : Matrix ι ι ℝ) = S - (-lam) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  have hnotmem : -lam ∉ spectrum ℝ S := by
    rw [hS.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro ⟨i, hi⟩
    linarith [hS.eigenvalues_nonneg i]
  have htr : (S + lam • (1 : Matrix ι ι ℝ))⁻¹.trace =
      ∑ i : ι, (hS.isHermitian.eigenvalues i + lam)⁻¹ := by
    rw [hsub, hS.isHermitian.trace_inv_sub_smul_one hnotmem]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sub_neg_eq_add]
  rw [effectiveDim_eq_card_sub_smul_trace_inv hS hlam, htr, Finset.mul_sum]
  have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : hS.isHermitian.eigenvalues i + lam ≠ 0 := by linarith [hS.eigenvalues_nonneg i]
  field_simp [hden]
  ring

/-- For a real positive-semidefinite matrix `S` and `0 < lam`, `0 ≤ S.effectiveDim lam`. -/
theorem effectiveDim_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ S.effectiveDim lam := by
  rw [effectiveDim_eq_sum_eigenvalues hS hlam]
  refine Finset.sum_nonneg fun i _ ↦ div_nonneg (hS.eigenvalues_nonneg i) ?_
  linarith [hS.eigenvalues_nonneg i]

/-- For a real positive-semidefinite matrix `S` and `0 < lam`, `S.effectiveDim lam ≤ card ι`. -/
theorem effectiveDim_le_card {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    S.effectiveDim lam ≤ Fintype.card ι := by
  rw [effectiveDim_eq_sum_eigenvalues hS hlam]
  calc ∑ i : ι, hS.isHermitian.eigenvalues i / (hS.isHermitian.eigenvalues i + lam)
      ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpos : 0 < hS.isHermitian.eigenvalues i + lam := by linarith [hS.eigenvalues_nonneg i]
        rw [div_le_one hpos]
        linarith
    _ = Fintype.card ι := by simp

/-- On a nonempty finite index type, for `S.PosSemidef` and `0 < lam`,
`S.effectiveDim lam < card ι`. -/
theorem effectiveDim_lt_card_of_nonempty [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) : S.effectiveDim lam < Fintype.card ι := by
  rw [effectiveDim_eq_sum_eigenvalues hS hlam]
  calc ∑ i : ι, hS.isHermitian.eigenvalues i / (hS.isHermitian.eigenvalues i + lam)
      < ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        have hpos : 0 < hS.isHermitian.eigenvalues i + lam := by linarith [hS.eigenvalues_nonneg i]
        rw [div_lt_one hpos]
        linarith
    _ = Fintype.card ι := by simp

/-- Effective dimension is antitone in the positive regularization parameter `lam`:
if `0 < lam₁ ≤ lam₂`, then `S.effectiveDim lam₂ ≤ S.effectiveDim lam₁`. -/
theorem effectiveDim_antitone_lam {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    S.effectiveDim lam₂ ≤ S.effectiveDim lam₁ := by
  have h2 : 0 < lam₂ := h1.trans_le hle
  rw [effectiveDim_eq_sum_eigenvalues hS h1, effectiveDim_eq_sum_eigenvalues hS h2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : 0 ≤ hS.isHermitian.eigenvalues i := hS.eigenvalues_nonneg i
  exact div_le_div_of_nonneg_left hi (by linarith) (by linarith)

/-- Spectral-measure integral representation of `Matrix.effectiveDim`: on a nonempty index type,
`S.effectiveDim lam = card ι * ∫ t, t / (t + lam) dL_S(t)`. -/
theorem effectiveDim_eq_card_mul_integral_spectralMeasure [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    S.effectiveDim lam =
      (Fintype.card ι : ℝ) *
        ∫ t, t / (t + lam) ∂(S.spectralMeasure hS.isHermitian : Measure ℝ) := by
  rw [Matrix.integral_spectralMeasure, smul_eq_mul, effectiveDim_eq_sum_eigenvalues hS hlam]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- Bridge to operator effective dimension: for a real positive-semidefinite matrix `S` and
`0 < lam`, `S.effectiveDim lam` equals `ContinuousLinearMap.effectiveDim` of the induced
positive operator `S.toEuclideanCLM` on `EuclideanSpace ℝ ι`. -/
theorem effectiveDim_eq_clm_effectiveDim {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ hT : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).IsPositive,
      S.effectiveDim lam =
        ContinuousLinearMap.effectiveDim (Matrix.toEuclideanCLM (𝕜 := ℝ) S) hT hlam := by
  have hT : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', Matrix.adjoint_toEuclideanCLM,
        hS.isHermitian.eq]
    · have hquad := hS.dotProduct_mulVec_nonneg v.ofLp
      have hinner : ⟪(Matrix.toEuclideanCLM (𝕜 := ℝ) S) v, v⟫_ℝ =
          star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
        rw [Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
        simp only [Matrix.toLpLin_apply, RCLike.inner_apply', star_trivial, dotProduct,
          mul_comm, mulVec]
        rfl
      rw [hinner]
      exact hquad
  refine ⟨hT, ?_⟩
  rw [ContinuousLinearMap.effectiveDim_eq_trace]
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  set R : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    ContinuousLinearMap.posAddSmulEquiv T hT hlam
  have hinv : R.symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (S + lam • (1 : Matrix ι ι ℝ))⁻¹ := by
    refine ContinuousLinearMap.ext fun v ↦ R.injective ?_
    rw [ContinuousLinearEquiv.coe_coe, R.apply_symm_apply,
      ContinuousLinearMap.posAddSmulEquiv_apply]
    have hshift : T (Matrix.toEuclideanCLM (𝕜 := ℝ) (S + lam • (1 : Matrix ι ι ℝ))⁻¹ v) +
        lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (S + lam • (1 : Matrix ι ι ℝ))⁻¹ v =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((S + lam • (1 : Matrix ι ι ℝ)) * (S + lam • (1 : Matrix ι ι ℝ))⁻¹) v := by
      simp only [T, map_mul, map_add, map_smul, map_one, mul_apply_eq_comp,
        add_apply, smul_apply, one_apply_eq_self]
    rw [hshift,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one hlam)),
      map_one, one_apply_eq_self]
  have hcomp : ((T.comp R.symm.toContinuousLinearMap :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanLin (S * (S + lam • (1 : Matrix ι ι ℝ))⁻¹) := by
    ext v i
    rw [hinv, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ← mul_apply_eq_comp, ← map_mul, Matrix.toEuclideanCLM_apply]
  rw [hcomp, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, effectiveDim_def]

/-- Concrete `Fin 2` non-vacuity witness: for `S = diagonal ![1, 3]` and `lam = 1`,
`S` is positive semidefinite and `S.effectiveDim 1 = 5 / 4`. -/
theorem effectiveDim_diagonal_finTwo :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    S.PosSemidef ∧ S.effectiveDim 1 = 5 / 4 := by
  intro S
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  refine ⟨hS, ?_⟩
  have hinv : (S + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (4 : ℝ)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [effectiveDim_def, hinv]
  simp only [S, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end EffectiveDimension

end Matrix

/-! ### Spectral CDF convergence to weak and uniform trace convergence -/

namespace ProbabilityTheory

section WeakTraceConvergence

/-- If `Sn k` is a sequence of nonempty real positive-semidefinite matrices of sizes `d k × d k`,
`FS` is a probability measure on `ℝ` with no mass on `(-∞, 0)`, and the spectral CDFs converge
Lebesgue-a.e. on `[0, ∞)` to `cdf FS`, then the empirical spectral measures converge weakly to
`FS`. -/
theorem tendsto_spectralMeasure_of_ae_cdf {d : ℕ → ℕ} [∀ k, NeZero (d k)]
    (Sn : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hS : ∀ k, (Sn k).PosSemidef)
    (FS : ProbabilityMeasure ℝ) (hFS : (FS : Measure ℝ) (Set.Iio 0) = 0)
    (hcdf : ∀ᵐ u ∂(volume.restrict (Set.Ici (0 : ℝ))),
      Tendsto (fun k ↦ cdf ((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) u)
        atTop (𝓝 (cdf (FS : Measure ℝ) u))) :
    Tendsto (fun k ↦ (Sn k).spectralMeasure (hS k).isHermitian) atTop (𝓝 FS) := by
  let D : Set ℝ :=
    {u : ℝ | Tendsto (fun k ↦ cdf ((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) u)
      atTop (𝓝 (cdf (FS : Measure ℝ) u))}
  refine ProbabilityMeasure.tendsto_of_tendsto_cdf_of_dense (D := D) ?_ (fun x hx ↦ hx)
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨a, b, hxab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hxU)
  by_cases hneg : a < 0
  · let y : ℝ := (a + min b 0) / 2
    have hya : a < y := by
      have hmin : a < min b 0 := lt_min (hxab.1.trans hxab.2) hneg
      dsimp only [y]
      linarith
    have hyb : y < b := by
      have h1 : min b 0 ≤ b := min_le_left b 0
      have h2 : a < b := hxab.1.trans hxab.2
      dsimp only [y]
      linarith
    have hy0 : y < 0 := by
      have h1 : min b 0 ≤ 0 := min_le_right b 0
      dsimp only [y]
      linarith
    refine ⟨y, habU ⟨hya, hyb⟩, ?_⟩
    have hF0 : cdf (FS : Measure ℝ) y = 0 :=
      Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (FS : Measure ℝ) hFS hy0
    have hSk0 (k : ℕ) :
        cdf ((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) y = 0 := by
      have hIio : ((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) (Set.Iio 0) = 0 := by
        have hae := (hS k).ae_mem_Ici_spectralMeasure
        rw [ae_iff] at hae
        simpa [Set.Iio, Set.Ici] using hae
      exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ hIio hy0
    change Tendsto (fun k ↦ cdf ((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) y)
      atTop (𝓝 (cdf (FS : Measure ℝ) y))
    simp only [hF0, hSk0]
    exact tendsto_const_nhds
  · have ha0 : 0 ≤ a := not_lt.mp hneg
    have hab : a < b := hxab.1.trans hxab.2
    have hIoo_sub : Set.Ioo a b ⊆ Set.Ici (0 : ℝ) := fun t ht ↦ ha0.trans ht.1.le
    have hpos : 0 < (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo a b) := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hnull : (volume.restrict (Set.Ici (0 : ℝ))) Dᶜ = 0 := ae_iff.mp hcdf
    have hdiff : 0 < (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo a b ∩ D) := by
      have hsplit : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo a b) ≤
          (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo a b ∩ D) +
            (volume.restrict (Set.Ici (0 : ℝ))) Dᶜ := by
        calc (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo a b)
            ≤ (volume.restrict (Set.Ici (0 : ℝ))) ((Set.Ioo a b ∩ D) ∪ Dᶜ) :=
              measure_mono fun t ht ↦ by
                by_cases htD : t ∈ D
                · exact Or.inl ⟨ht, htD⟩
                · exact Or.inr htD
          _ ≤ _ := measure_union_le _ _
      rw [hnull, add_zero] at hsplit
      exact hpos.trans_le hsplit
    have hne : (Set.Ioo a b ∩ D).Nonempty := nonempty_of_measure_ne_zero hdiff.ne'
    obtain ⟨y, hyIoo, hyD⟩ := hne
    exact ⟨y, habU hyIoo, hyD⟩

private def invOneAddMulBC (c : ℝ) (hc : 0 < c) : BoundedContinuousFunction ℝ ℝ where
  toFun t := (1 + c * max t 0)⁻¹
  continuous_toFun := by
    have hpos : ∀ t : ℝ, 1 + c * max t 0 ≠ 0 := fun t ↦ by
      have : 0 ≤ c * max t 0 := mul_nonneg hc.le (le_max_right t 0)
      linarith
    exact Continuous.inv₀
      (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))) hpos
  map_bounded' := by
    refine ⟨2, fun x y ↦ ?_⟩
    have h01 (t : ℝ) : 0 ≤ (1 + c * max t 0)⁻¹ ∧ (1 + c * max t 0)⁻¹ ≤ 1 := by
      have hge : 1 ≤ 1 + c * max t 0 := by
        have : 0 ≤ c * max t 0 := mul_nonneg hc.le (le_max_right t 0)
        linarith
      exact ⟨inv_nonneg.mpr (zero_le_one.trans hge), inv_le_one_of_one_le₀ hge⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(h01 x).1, (h01 x).2, (h01 y).1, (h01 y).2]

private lemma abs_inv_one_add_mul_sub_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (t : ℝ) :
    |(1 + c₁ * max t 0)⁻¹ - (1 + c₂ * max t 0)⁻¹| ≤ |c₁ - c₂| / min c₁ c₂ := by
  set u := max t 0
  have hu : 0 ≤ u := le_max_right t 0
  have h1 : 0 < 1 + c₁ * u := by positivity
  have h2 : 0 < 1 + c₂ * u := by positivity
  have hmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hdiff : (1 + c₁ * u)⁻¹ - (1 + c₂ * u)⁻¹ =
      (c₂ - c₁) * u / ((1 + c₁ * u) * (1 + c₂ * u)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hu, abs_of_pos (mul_pos h1 h2), abs_sub_comm]
  have hden : min c₁ c₂ * u ≤ (1 + c₁ * u) * (1 + c₂ * u) := by
    have hle : min c₁ c₂ * u ≤ c₁ * u := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hu
    have h1ge : 1 ≤ 1 + c₂ * u := by linarith [mul_nonneg hc₂.le hu]
    calc min c₁ c₂ * u ≤ c₁ * u := hle
      _ ≤ 1 + c₁ * u := by linarith
      _ = (1 + c₁ * u) * 1 := (mul_one _).symm
      _ ≤ (1 + c₁ * u) * (1 + c₂ * u) := mul_le_mul_of_nonneg_left h1ge h1.le
  rw [div_le_div_iff₀ (mul_pos h1 h2) hmin]
  calc |c₁ - c₂| * u * min c₁ c₂
      = |c₁ - c₂| * (min c₁ c₂ * u) := by ring
    _ ≤ |c₁ - c₂| * ((1 + c₁ * u) * (1 + c₂ * u)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)

/-- Weak convergence of probability measures on `ℝ` implies uniform convergence of the
resolvent integrals `∫ t, (1 + c * max t 0)⁻¹ dμ_k(t)` over every compact positive interval
`c ∈ [a, b]` with `0 < a`. -/
theorem tendsto_uniform_integral_inv_one_add_mul_of_tendsto_spectralMeasure
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ)) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun k c ↦ ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ))
      (fun c ↦ ∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ))
      atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Equicontinuity: `c ↦ ∫ (1 + c * max t 0)⁻¹ dν` is `a⁻¹`-Lipschitz on `[a, b]`.
  have hlip (ν : ProbabilityMeasure ℝ) {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc a b)
      (hc₂ : c₂ ∈ Set.Icc a b) :
      |∫ t, (1 + c₁ * max t 0)⁻¹ ∂(ν : Measure ℝ) -
        ∫ t, (1 + c₂ * max t 0)⁻¹ ∂(ν : Measure ℝ)| ≤ |c₁ - c₂| / a := by
    have hc1pos : 0 < c₁ := ha.trans_le hc₁.1
    have hc2pos : 0 < c₂ := ha.trans_le hc₂.1
    have hI1 : Integrable (fun t ↦ (1 + c₁ * max t 0)⁻¹) (ν : Measure ℝ) :=
      (invOneAddMulBC c₁ hc1pos).integrable (ν : Measure ℝ)
    have hI2 : Integrable (fun t ↦ (1 + c₂ * max t 0)⁻¹) (ν : Measure ℝ) :=
      (invOneAddMulBC c₂ hc2pos).integrable (ν : Measure ℝ)
    rw [← integral_sub hI1 hI2]
    calc |∫ t, ((1 + c₁ * max t 0)⁻¹ - (1 + c₂ * max t 0)⁻¹) ∂(ν : Measure ℝ)|
        ≤ ∫ t, |(1 + c₁ * max t 0)⁻¹ - (1 + c₂ * max t 0)⁻¹| ∂(ν : Measure ℝ) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun t ↦ (1 + c₁ * max t 0)⁻¹ - (1 + c₂ * max t 0)⁻¹)
      _ ≤ ∫ _t, |c₁ - c₂| / a ∂(ν : Measure ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun t ↦ ?_)
          exact (abs_inv_one_add_mul_sub_le hc1pos hc2pos t).trans
            (div_le_div_of_nonneg_left (abs_nonneg _) ha (le_min hc₁.1 hc₂.1))
      _ = |c₁ - c₂| / a := by simp
  -- Pointwise convergence at each `c > 0` by Portmanteau / weak convergence.
  have hpt (c : ℝ) (hc : 0 < c) :
      Tendsto (fun k ↦ ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ)) atTop
        (𝓝 (∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ))) := by
    simpa only [invOneAddMulBC, BoundedContinuousFunction.coe_mk] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (invOneAddMulBC c hc)
  -- Cover the compact set `[a, b]` by finitely many balls of radius `δ = ε * a / 3`.
  let δ : ℝ := ε * a / 3
  have hδ : 0 < δ := by positivity
  have hcov : Set.Icc a b ⊆ ⋃ c ∈ Set.Icc a b, Metric.ball c δ := fun c hc ↦
    Set.mem_biUnion hc (Metric.mem_ball_self hδ)
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun c _ ↦ Metric.isOpen_ball) hcov
  have hev : ∀ c ∈ hs_fin.toFinset, ∀ᶠ k in atTop,
      |∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ) -
        ∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ)| < ε / 3 := by
    intro c hc
    have hcIcc : c ∈ Set.Icc a b := hs_sub (hs_fin.mem_toFinset.mp hc)
    have hdist := (Metric.tendsto_atTop.mp (hpt c (ha.trans_le hcIcc.1))) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := hdist
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    simpa only [Real.dist_eq] using hN k hk
  have hall : ∀ᶠ k in atTop, ∀ c ∈ hs_fin.toFinset,
      |∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ) -
        ∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ)| < ε / 3 :=
    (Filter.eventually_all_finset hs_fin.toFinset).mpr hev
  filter_upwards [hall] with k hk c hc
  obtain ⟨c₀, hc₀s, hcc₀⟩ := Set.mem_iUnion₂.mp (hs_cov hc)
  have hc₀Icc : c₀ ∈ Set.Icc a b := hs_sub hc₀s
  have hdist_c : |c - c₀| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hcc₀
  have h1 : |∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ) -
      ∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ)| < ε / 3 := by
    calc _ ≤ |c - c₀| / a := hlip μ hc hc₀Icc
      _ < δ / a := div_lt_div_of_pos_right hdist_c ha
      _ = ε / 3 := by dsimp [δ]; field_simp [ha.ne']
  have h2 : |∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μs k : Measure ℝ) -
      ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ)| < ε / 3 := by
    rw [abs_sub_comm]
    calc _ ≤ |c - c₀| / a := hlip (μs k) hc hc₀Icc
      _ < δ / a := div_lt_div_of_pos_right hdist_c ha
      _ = ε / 3 := by dsimp [δ]; field_simp [ha.ne']
  have h3 : |∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ) -
      ∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μs k : Measure ℝ)| < ε / 3 := by
    rw [abs_sub_comm]
    exact hk c₀ (hs_fin.mem_toFinset.mpr hc₀s)
  rw [Real.dist_eq]
  calc |∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ) -
          ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ)|
      ≤ |∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ) -
          ∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ)| +
        |∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ) -
          ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ)| := abs_sub_le _ _ _
    _ ≤ |∫ t, (1 + c * max t 0)⁻¹ ∂(μ : Measure ℝ) -
          ∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ)| +
        (|∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μ : Measure ℝ) -
          ∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μs k : Measure ℝ)| +
        |∫ t, (1 + c₀ * max t 0)⁻¹ ∂(μs k : Measure ℝ) -
          ∫ t, (1 + c * max t 0)⁻¹ ∂(μs k : Measure ℝ)|) :=
          add_le_add_right (abs_sub_le _ _ _) _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- When the probability measures `μs k` and `μ` put no mass on `(-∞, 0)` and `μs → μ` weakly,
the unclipped resolvent integrals `∫ t, (1 + c * t)⁻¹ dμ_k(t)` converge uniformly to
`∫ t, (1 + c * t)⁻¹ dμ(t)` on every compact positive interval `c ∈ [a, b]` (`0 < a`). -/
theorem tendsto_uniform_integral_inv_one_add_mul_of_measure_Iio_eq_zero
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ k, (μs k : Measure ℝ) (Set.Iio 0) = 0)
    (hμ : (μ : Measure ℝ) (Set.Iio 0) = 0)
    (htend : Tendsto μs atTop (𝓝 μ)) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun k c ↦ ∫ t, (1 + c * t)⁻¹ ∂(μs k : Measure ℝ))
      (fun c ↦ ∫ t, (1 + c * t)⁻¹ ∂(μ : Measure ℝ))
      atTop (Set.Icc a b) := by
  have hae (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) (Set.Iio 0) = 0) :
      ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ (0 : ℝ) ≤ t} = Set.Iio 0 := by ext t; simp
    rw [hset]
    exact hν
  have heq (ν : ProbabilityMeasure ℝ) (hν : (ν : Measure ℝ) (Set.Iio 0) = 0) (c : ℝ) :
      ∫ t, (1 + c * t)⁻¹ ∂(ν : Measure ℝ) =
        ∫ t, (1 + c * max t 0)⁻¹ ∂(ν : Measure ℝ) := by
    refine integral_congr_ae ((hae ν hν).mono fun t ht ↦ ?_)
    dsimp only
    rw [max_eq_left ht]
  simpa only [fun k c ↦ heq (μs k) (hμs k) c, fun c ↦ heq μ hμ c] using
    tendsto_uniform_integral_inv_one_add_mul_of_tendsto_spectralMeasure htend ha (b := b)

private def invAddLamBC (lam : ℝ) (hlam : 0 < lam) : BoundedContinuousFunction ℝ ℝ where
  toFun t := (max t 0 + lam)⁻¹
  continuous_toFun := by
    have hpos : ∀ t : ℝ, max t 0 + lam ≠ 0 := fun t ↦ by
      linarith [le_max_right t 0]
    exact Continuous.inv₀ ((continuous_id.max continuous_const).add continuous_const) hpos
  map_bounded' := by
    refine ⟨2 * lam⁻¹, fun x y ↦ ?_⟩
    have hb (t : ℝ) : 0 ≤ (max t 0 + lam)⁻¹ ∧ (max t 0 + lam)⁻¹ ≤ lam⁻¹ := by
      have hge : lam ≤ max t 0 + lam := by linarith [le_max_right t 0]
      exact ⟨inv_nonneg.mpr (hlam.le.trans hge), inv_anti₀ hlam hge⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hb x).1, (hb x).2, (hb y).1, (hb y).2]

/-- Asymptotic limit of the normalized effective dimension: if `d k / n k → y`, the empirical
spectral measures of positive-semidefinite matrices `Sn k` converge weakly to `FS` supported on
`[0, ∞)`, and `0 < lam`, then
`(Sn k).effectiveDim lam / n k → y - lam * y * ∫ t, (t + lam)⁻¹ dFS(t)`. -/
theorem effectiveDim_div_tendsto_of_tendsto {d : ℕ → ℕ} [∀ k, NeZero (d k)] {n : ℕ → ℝ} {y : ℝ}
    (Sn : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hS : ∀ k, (Sn k).PosSemidef)
    (FS : ProbabilityMeasure ℝ) (hFS : (FS : Measure ℝ) (Set.Iio 0) = 0)
    (hdn : Tendsto (fun k ↦ (d k : ℝ) / n k) atTop (𝓝 y))
    (hspec : Tendsto (fun k ↦ (Sn k).spectralMeasure (hS k).isHermitian) atTop (𝓝 FS))
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k ↦ (Sn k).effectiveDim lam / n k) atTop
      (𝓝 (y - lam * y * ∫ t, (t + lam)⁻¹ ∂(FS : Measure ℝ))) := by
  have hint_tend :
      Tendsto (fun k ↦ ∫ t, (max t 0 + lam)⁻¹ ∂((Sn k).spectralMeasure (hS k).isHermitian :
        Measure ℝ)) atTop (𝓝 (∫ t, (max t 0 + lam)⁻¹ ∂(FS : Measure ℝ))) := by
    simpa only [invAddLamBC, BoundedContinuousFunction.coe_mk] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hspec) (invAddLamBC lam hlam)
  have hFS_ae : ∀ᵐ t ∂(FS : Measure ℝ), 0 ≤ t := by
    rw [ae_iff]
    have hset : {t : ℝ | ¬ (0 : ℝ) ≤ t} = Set.Iio 0 := by
      ext t
      simp
    rw [hset]
    exact hFS
  have hlim_eq : ∫ t, (max t 0 + lam)⁻¹ ∂(FS : Measure ℝ) =
      ∫ t, (t + lam)⁻¹ ∂(FS : Measure ℝ) := by
    refine integral_congr_ae (hFS_ae.mono fun t ht ↦ ?_)
    dsimp only
    rw [max_eq_left ht]
  rw [hlim_eq] at hint_tend
  have hterm (k : ℕ) :
      (Sn k).effectiveDim lam / n k =
        (d k : ℝ) / n k -
          lam * ((d k : ℝ) / n k) *
            ∫ t, (max t 0 + lam)⁻¹ ∂((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) := by
    have hcard : (Fintype.card (Fin (d k)) : ℝ) = (d k : ℝ) := by simp
    have hcard_ne : (d k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (d k)
    have htr : ((Sn k) + lam • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ))⁻¹.trace =
        (d k : ℝ) *
          ∫ t, (max t 0 + lam)⁻¹ ∂((Sn k).spectralMeasure (hS k).isHermitian : Measure ℝ) := by
      rw [Matrix.integral_spectralMeasure, smul_eq_mul, hcard, ← mul_assoc,
        mul_inv_cancel₀ hcard_ne, one_mul]
      have hsub : Sn k + lam • (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) = Sn k - (-lam) • 1 := by
        rw [neg_smul, sub_neg_eq_add]
      have hnotmem : -lam ∉ spectrum ℝ (Sn k) := by
        rw [(hS k).isHermitian.spectrum_real_eq_range_eigenvalues]
        rintro ⟨i, hi⟩
        linarith [(hS k).eigenvalues_nonneg i]
      rw [hsub, (hS k).isHermitian.trace_inv_sub_smul_one hnotmem]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [max_eq_left ((hS k).eigenvalues_nonneg i)]
      simp [sub_neg_eq_add]
    rw [Matrix.effectiveDim_eq_card_sub_smul_trace_inv (hS k) hlam, hcard, htr]
    ring
  simp_rw [hterm]
  exact hdn.sub ((tendsto_const_nhds.mul hdn).mul hint_tend)

end WeakTraceConvergence

end ProbabilityTheory
