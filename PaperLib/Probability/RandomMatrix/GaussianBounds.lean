module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.RandomMatrix.QuadraticForm
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Gaussian Fourth-Moment and Quadratic-Form Variance Bounds

This module establishes directional fourth-moment identities and quadratic-form variance bounds
for standard Gaussian vectors, centered multivariate Gaussian vectors with positive-semidefinite
covariance, and general random vectors with independent centered `L⁴` coordinates, together with a
concrete `Fin 2` non-vacuity and sharpness witness.

## Main declarations

* `ProbabilityTheory.integral_inner_pow_four_stdGaussian`,
  `ProbabilityTheory.integral_inner_pow_four_multivariateGaussian`,
  `ProbabilityTheory.integral_inner_pow_four_multivariateGaussian_le`,
  `ProbabilityTheory.HasLaw.integral_inner_pow_four_le_of_multivariateGaussian`: fourth
  directional moments `3 * ‖c‖ ^ 4`, `3 * ⟪e, S.toEuclideanLin e⟫_ℝ ^ 2`, and `3 * ‖S‖ ^ 2`.
* `ProbabilityTheory.variance_dotProduct_mulVec_stdGaussian`,
  `ProbabilityTheory.variance_dotProduct_mulVec_stdGaussian_le`: exact symmetrized trace
  variance `2 * (B_s * B_s).trace` and bound `2 * card ι * ‖B‖ ^ 2` for arbitrary `B`.
* `ProbabilityTheory.variance_dotProduct_mulVec_multivariateGaussian`,
  `ProbabilityTheory.variance_dotProduct_mulVec_multivariateGaussian_le`,
  `ProbabilityTheory.variance_dotProduct_mulVec_div_card_multivariateGaussian_le`,
  `ProbabilityTheory.HasLaw.variance_dotProduct_mulVec_div_card_le_of_multivariateGaussian`:
  exact covariance-weighted trace variance `2 * (B_s * S * B_s * S).trace` and normalized
  variance bound `2 * ‖S‖ ^ 2 / card ι` for `‖B‖ ≤ 1`.
* `ProbabilityTheory.variance_dotProduct_mulVec_of_indepFun`,
  `ProbabilityTheory.variance_dotProduct_mulVec_div_card_le_of_indepFun`: heterogeneous
  independent-coordinate symmetric variance identity and `M / card ι` bound for `d ≥ 2`.
* `ProbabilityTheory.gaussianBounds_finTwo_witness`: concrete `Fin 2` Gaussian and Rademacher
  non-vacuity and sharpness witness.
-/

public section

open MeasureTheory Matrix
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Deterministic matrix symmetrization and trace-operator bounds -/

section MatrixHelpers

private lemma isSymm_symmetrize {ι : Type*} (B : Matrix ι ι ℝ) :
    ((1 / 2 : ℝ) • (B + Bᵀ)).IsSymm :=
  (Matrix.isSymm_add_transpose_self B).smul (1 / 2 : ℝ)

private lemma dotProduct_mulVec_symmetrize {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (B + Bᵀ)) *ᵥ x) = x ⬝ᵥ (B *ᵥ x) := by
  have htr : x ⬝ᵥ (Bᵀ *ᵥ x) = x ⬝ᵥ (B *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
  ring

private lemma trace_mul_self_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j, sq]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_symmetrize_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    ‖(1 / 2 : ℝ) • (B + Bᵀ)‖ ≤ ‖B‖ := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have htr : ‖Bᵀ‖ = ‖B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  calc
    ‖(1 / 2 : ℝ) • (B + Bᵀ)‖ ≤ ‖(1 / 2 : ℝ)‖ * ‖B + Bᵀ‖ := norm_smul_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖B‖ + ‖Bᵀ‖) := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_add_le B Bᵀ) (by positivity)
    _ = ‖B‖ := by rw [htr]; ring

open scoped Matrix.Norms.L2Operator in
private lemma sum_sum_sq_le_card_mul_l2_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (∑ i, ∑ j, A i j ^ 2) ≤ (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by
  have htr : (∑ i, ∑ j, A i j ^ 2) = (A * Aᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm : ‖A * Aᵀ‖ ≤ ‖A‖ ^ 2 := by
    have htr_norm : ‖Aᵀ‖ = ‖A‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose A
    calc
      ‖A * Aᵀ‖ ≤ ‖A‖ * ‖Aᵀ‖ := Matrix.l2_opNorm_mul A Aᵀ
      _ = ‖A‖ ^ 2 := by rw [htr_norm, sq]
  calc
    (∑ i, ∑ j, A i j ^ 2) = (A * Aᵀ).trace := htr
    _ ≤ ‖(A * Aᵀ).trace‖ := le_abs_self _
    _ ≤ (Fintype.card ι : ℝ) * ‖A * Aᵀ‖ := Matrix.norm_trace_le_card_mul_l2_opNorm (A * Aᵀ)
    _ ≤ (Fintype.card ι : ℝ) * ‖A‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)

end MatrixHelpers

/-! ### Gaussian directional fourth moments and quadratic-form variance bounds -/

section GaussianMomentsAndVariance

/-- The directional fourth moment of a standard Gaussian vector on `EuclideanSpace ℝ ι` is
`3 * ‖c‖ ^ 4`. -/
theorem integral_inner_pow_four_stdGaussian {ι : Type*} [Fintype ι]
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x⟫_ℝ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ ι)) = 3 * ‖c‖ ^ 4 :=
  TauCeti.Probability.integral_pow_four_inner_stdGaussian c

/-- The directional fourth moment of a centered multivariate Gaussian vector on
`EuclideanSpace ℝ ι` with positive-semidefinite covariance `S` equals
`3 * ⟪e, S.toEuclideanLin e⟫_ℝ ^ 2`. -/
theorem integral_inner_pow_four_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : EuclideanSpace ℝ ι) :
    ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) = 3 * ⟪e, S.toEuclideanLin e⟫_ℝ ^ 2 := by
  have hS_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hinner (y : EuclideanSpace ℝ ι) :
      ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) y⟫_ℝ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) e, y⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM, hS_herm.eq]
  have hsq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) e‖ ^ 2 = ⟪e, S.toEuclideanLin e⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hinner (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) e),
      ← Matrix.toEuclideanCLM_apply, ← mul_apply_eq_comp, ← map_mul,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.toEuclideanCLM_apply]
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hinner]
  rw [integral_inner_pow_four_stdGaussian, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]

open scoped Matrix.Norms.L2Operator in
/-- For a positive-semidefinite covariance matrix `S` and a vector `e` with `‖e‖ ≤ 1`, the
directional fourth moment under `multivariateGaussian 0 S` is at most `3 * ‖S‖ ^ 2`. -/
theorem integral_inner_pow_four_multivariateGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {e : EuclideanSpace ℝ ι} (he : ‖e‖ ≤ 1) :
    ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) ≤ 3 * ‖S‖ ^ 2 := by
  rw [integral_inner_pow_four_multivariateGaussian hS e]
  have hquad : ‖⟪e, S.toEuclideanLin e⟫_ℝ‖ ≤ ‖S‖ := by
    have hmul : ‖S.toEuclideanLin e‖ ≤ ‖S‖ * ‖e‖ := S.l2_opNorm_mulVec e
    calc
      ‖⟪e, S.toEuclideanLin e⟫_ℝ‖ ≤ ‖e‖ * ‖S.toEuclideanLin e‖ := norm_inner_le_norm e _
      _ ≤ ‖e‖ * (‖S‖ * ‖e‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg e)
      _ ≤ 1 * (‖S‖ * 1) :=
          mul_le_mul he (mul_le_mul_of_nonneg_left he (norm_nonneg S)) (by positivity) zero_le_one
      _ = ‖S‖ := by ring
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hquad 2) (by positivity)

open scoped Matrix.Norms.L2Operator in
/-- `HasLaw` counterpart of `integral_inner_pow_four_multivariateGaussian_le`: for any random
vector `X` with law `multivariateGaussian 0 S` (`S` positive semidefinite) and any `e` with
`‖e‖ ≤ 1`, `∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ 3 * ‖S‖ ^ 2`. -/
theorem HasLaw.integral_inner_pow_four_le_of_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ ≤ 1) :
    ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ 3 * ‖S‖ ^ 2 := by
  rw [show (∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P) = ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) from
    hX.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ ⟪e, x⟫_ℝ ^ 4) (by fun_prop)]
  exact integral_inner_pow_four_multivariateGaussian_le hS he

private lemma aemeasurable_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (B : Matrix ι ι ℝ) :
    AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) μ := by
  refine Measurable.aemeasurable ?_
  simp only [dotProduct, mulVec]
  exact Finset.measurable_sum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).measurable.mul
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (PiLp.continuous_apply 2 _ j).measurable)

/-- Exact variance of a possibly non-symmetric real quadratic form `x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)`
under `stdGaussian (EuclideanSpace ℝ ι)`: it equals `2 * (B_s * B_s).trace`, where
`B_s = (1 / 2 : ℝ) • (B + Bᵀ)` is the symmetric part of `B`. -/
theorem variance_dotProduct_mulVec_stdGaussian {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp);
        stdGaussian (EuclideanSpace ℝ ι)] =
      2 * (((1 / 2 : ℝ) • (B + Bᵀ)) * ((1 / 2 : ℝ) • (B + Bᵀ))).trace := by
  classical
  let Bs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmap : stdGaussian (EuclideanSpace ℝ ι) = μ.map (WithLp.toLp 2) :=
    map_pi_eq_stdGaussian.symm
  have hcomp :
      (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) ∘ (WithLp.toLp 2) =
        fun y : ι → ℝ ↦ y ⬝ᵥ (Bs *ᵥ y) :=
    funext fun y ↦ (dotProduct_mulVec_symmetrize B y).symm
  rw [hmap, variance_map (aemeasurable_dotProduct_mulVec _ B)
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).aemeasurable, hcomp]
  let Y : ι → (ι → ℝ) → ℝ := fun i y ↦ y i
  have hY_law (i : ι) : HasLaw (Y i) (gaussianReal 0 1) μ :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw
  have hindep : iIndepFun Y μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmem (i : ι) : MemLp (Y i) 4 μ := (hY_law i).memLp (memLp_id_gaussianReal 4)
  have hmean (i : ι) : ∫ y, Y i y ∂μ = 0 := by rw [(hY_law i).integral_eq, integral_id_gaussianReal]
  have hvar (i : ι) : ∫ y, Y i y ^ 2 ∂μ = 1 := by
    rw [show (∫ y, Y i y ^ 2 ∂μ) = ∫ y, ((fun t : ℝ ↦ t ^ 2) ∘ Y i) y ∂μ from rfl,
      (hY_law i).integral_comp (by fun_prop), TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  have hm4 (i : ι) : ∫ y, Y i y ^ 4 ∂μ = 3 := by
    rw [show (∫ y, Y i y ^ 4 ∂μ) = ∫ y, ((fun t : ℝ ↦ t ^ 4) ∘ Y i) y ∂μ from rfl,
      (hY_law i).integral_comp (by fun_prop)]
    simpa only [sub_zero, NNReal.coe_one, one_pow, mul_one] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [variance_dotProduct_mulVec_eq hindep hmem hmean hvar hm4 (isSymm_symmetrize B),
    trace_mul_self_of_isSymm (isSymm_symmetrize B)]
  have hsum : (∑ i, Bs i i ^ 2) + (∑ i, ∑ j ∈ Finset.univ.erase i, Bs i j ^ 2) =
      ∑ i, ∑ j, Bs i j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.add_sum_erase _ (fun j ↦ Bs i j ^ 2)
      (Finset.mem_univ i)
  linarith [hsum]

open scoped Matrix.Norms.L2Operator in
/-- Variance bound for a possibly non-symmetric quadratic form under
`stdGaussian (EuclideanSpace ℝ ι)`:
`Var[fun x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp); stdGaussian (EuclideanSpace ℝ ι)] ≤ 2 * card ι * ‖B‖ ^ 2`.
-/
theorem variance_dotProduct_mulVec_stdGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp);
        stdGaussian (EuclideanSpace ℝ ι)] ≤
      2 * (Fintype.card ι : ℝ) * ‖B‖ ^ 2 := by
  let Bs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  rw [variance_dotProduct_mulVec_stdGaussian B, trace_mul_self_of_isSymm (isSymm_symmetrize B)]
  have hle : (∑ i, ∑ j, Bs i j ^ 2) ≤ (Fintype.card ι : ℝ) * ‖B‖ ^ 2 :=
    (sum_sum_sq_le_card_mul_l2_opNorm_sq Bs).trans <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_symmetrize_le B) 2) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq (by ring)

/-- Exact variance of a possibly non-symmetric quadratic form `x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)`
under `multivariateGaussian 0 S` (`S` positive semidefinite): it equals
`2 * (B_s * S * B_s * S).trace`, where `B_s = (1 / 2 : ℝ) • (B + Bᵀ)`. -/
theorem variance_dotProduct_mulVec_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp); multivariateGaussian 0 S] =
      2 * (((1 / 2 : ℝ) • (B + Bᵀ)) * S * ((1 / 2 : ℝ) • (B + Bᵀ)) * S).trace := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  let Bs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  have hR_symm : R.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hcomp :
      (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) ∘
          (Matrix.toEuclideanCLM (𝕜 := ℝ) R) =
        fun y : EuclideanSpace ℝ ι ↦ y.ofLp ⬝ᵥ ((R * B * R) *ᵥ y.ofLp) := by
    ext y
    have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) R y).ofLp = R *ᵥ y.ofLp := rfl
    simp only [Function.comp_apply, hmul]
    nth_rw 1 [← hR_symm.eq]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  have hsymm_eq : (1 / 2 : ℝ) • (R * B * R + (R * B * R)ᵀ) = R * Bs * R := by
    simp only [Bs, Matrix.transpose_mul, hR_symm.eq, Matrix.mul_assoc, smul_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    variance_map (aemeasurable_dotProduct_mulVec _ B)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.aemeasurable,
    hcomp, variance_dotProduct_mulVec_stdGaussian (R * B * R), hsymm_eq,
    hS.trace_sqrt_mul_mul_sqrt_mul_self Bs]

open scoped Matrix.Norms.L2Operator in
/-- Variance bound for a possibly non-symmetric quadratic form under `multivariateGaussian 0 S`
(`S` positive semidefinite):
`Var[fun x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp); multivariateGaussian 0 S] ≤ 2 * card ι * ‖B‖ ^ 2 * ‖S‖ ^ 2`.
-/
theorem variance_dotProduct_mulVec_multivariateGaussian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp); multivariateGaussian 0 S] ≤
      2 * (Fintype.card ι : ℝ) * ‖B‖ ^ 2 * ‖S‖ ^ 2 := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  let Bs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  have hR_symm : R.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hR_norm_sq : ‖R‖ * ‖R‖ = ‖S‖ := by
    calc
      ‖R‖ * ‖R‖ = ‖Rᴴ * R‖ := (Matrix.l2_opNorm_conjTranspose_mul_self R).symm
      _ = ‖R * R‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm.eq]
      _ = ‖S‖ := by rw [CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hRBR_norm : ‖R * Bs * R‖ ≤ ‖B‖ * ‖S‖ := calc
    ‖R * Bs * R‖ ≤ ‖R * Bs‖ * ‖R‖ := Matrix.l2_opNorm_mul (R * Bs) R
    _ ≤ (‖R‖ * ‖Bs‖) * ‖R‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul R Bs) (norm_nonneg R)
    _ = ‖Bs‖ * (‖R‖ * ‖R‖) := by ring
    _ ≤ ‖B‖ * ‖S‖ := by
        rw [hR_norm_sq]
        exact mul_le_mul_of_nonneg_right (l2_opNorm_symmetrize_le B) (norm_nonneg S)
  rw [variance_dotProduct_mulVec_multivariateGaussian hS B,
    ← hS.trace_sqrt_mul_mul_sqrt_mul_self Bs, trace_mul_self_of_isSymm (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hR_symm.eq,
        (isSymm_symmetrize B).eq, Matrix.mul_assoc])]
  have hle : (∑ i, ∑ j, (R * Bs * R) i j ^ 2) ≤ (Fintype.card ι : ℝ) * (‖B‖ * ‖S‖) ^ 2 :=
    (sum_sum_sq_le_card_mul_l2_opNorm_sq (R * Bs * R)).trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRBR_norm 2)
        (Nat.cast_nonneg _)
  calc
    2 * ∑ i, ∑ j, (R * Bs * R) i j ^ 2 ≤ 2 * ((Fintype.card ι : ℝ) * (‖B‖ * ‖S‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hle zero_le_two
    _ = 2 * (Fintype.card ι : ℝ) * ‖B‖ ^ 2 * ‖S‖ ^ 2 := by ring

open scoped Matrix.Norms.L2Operator in
/-- Normalized quadratic-form variance bound under `multivariateGaussian 0 S` (`S` positive
semidefinite) for any matrix `B` with `‖B‖ ≤ 1`:
`Var[fun x ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / card ι; multivariateGaussian 0 S] ≤ 2 * ‖S‖ ^ 2 / card ι`.
-/
theorem variance_dotProduct_mulVec_div_card_multivariateGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {B : Matrix ι ι ℝ} (hB : ‖B‖ ≤ 1) :
    Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / (Fintype.card ι : ℝ);
        multivariateGaussian 0 S] ≤
      2 * ‖S‖ ^ 2 / (Fintype.card ι : ℝ) := by
  have hraw : Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp);
      multivariateGaussian 0 S] ≤ 2 * (Fintype.card ι : ℝ) * ‖S‖ ^ 2 :=
    (variance_dotProduct_mulVec_multivariateGaussian_le hS B).trans <| by
      have hBsq : ‖B‖ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg B) hB 2
      have hmul : 2 * (Fintype.card ι : ℝ) * ‖B‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hBsq (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖S‖)
  rw [show (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / (Fintype.card ι : ℝ)) =
      fun x ↦ (x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) * (Fintype.card ι : ℝ)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _, variance_mul_const]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
    exact (mul_le_mul_of_nonneg_right hraw (sq_nonneg _)).trans_eq (by field_simp [hd.ne'])

open scoped Matrix.Norms.L2Operator in
/-- `HasLaw` counterpart of `variance_dotProduct_mulVec_div_card_multivariateGaussian_le`: for
any random vector `X` with law `multivariateGaussian 0 S` (`S` positive semidefinite) and any
matrix `B` with `‖B‖ ≤ 1`,
`Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / card ι; P] ≤ 2 * ‖S‖ ^ 2 / card ι`. -/
theorem HasLaw.variance_dotProduct_mulVec_div_card_le_of_multivariateGaussian
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef)
    {B : Matrix ι ι ℝ} (hB : ‖B‖ ≤ 1) :
    Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / (Fintype.card ι : ℝ); P] ≤
      2 * ‖S‖ ^ 2 / (Fintype.card ι : ℝ) := by
  rw [show (fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / (Fintype.card ι : ℝ)) =
      (fun x : EuclideanSpace ℝ ι ↦
        x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / (Fintype.card ι : ℝ)) ∘ X from rfl,
    ← variance_map ((aemeasurable_dotProduct_mulVec (P.map X) B).div_const _) hX.aemeasurable,
    hX.map_eq]
  exact variance_dotProduct_mulVec_div_card_multivariateGaussian_le hS hB

end GaussianMomentsAndVariance

/-! ### Independent-component quadratic-form variance bound (`d ≥ 2`) -/

section IndepQuadFormVariance

private lemma memLp_two_mul_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma memLp_two_sq_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P := by
  simpa only [sq] using memLp_two_mul_real hf hf

private lemma integrable_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ f ω ^ 2) P :=
  ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).congr
    (.of_forall fun ω ↦ by simp only [Real.norm_eq_abs, sq_abs])

private lemma integrable_pow_four_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 4) P :=
  (integrable_sq_of_memLp_two (memLp_two_sq_real hf)).congr
    (.of_forall fun ω ↦ by dsimp only; ring)

private lemma integral_mul_eq_zero_of_not_mem_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (S : Finset ι) {t : ι} (ht : t ∉ S)
    (g : (S → ℝ) → ℝ) (hg : Measurable g) (hmean_t : ∫ ω, Y t ω ∂P = 0) :
    ∫ ω, g (fun k : S ↦ Y k.1 ω) * Y t ω ∂P = 0 := by
  classical
  have ht_proj : Measurable (fun u : ({t} : Finset ι) → ℝ ↦
      u ⟨t, Finset.mem_singleton_self t⟩) := measurable_pi_apply _
  have hind : IndepFun (fun ω ↦ g (fun k : S ↦ Y k.1 ω)) (Y t) P :=
    (hindep.indepFun_finset₀ S {t} (Finset.disjoint_singleton_right.mpr ht) hY_meas).comp
      hg ht_proj
  rw [hind.integral_fun_mul_eq_mul_integral
    (hg.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ hY_meas k.1))
    (hY_meas t).aestronglyMeasurable, hmean_t, mul_zero]

private lemma integral_pow_mul_pow_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : IndepFun f g P) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (a b : ℕ) :
    ∫ ω, f ω ^ a * g ω ^ b ∂P = (∫ ω, f ω ^ a ∂P) * ∫ ω, g ω ^ b ∂P := by
  have hind := hfg.comp (measurable_id.pow_const a) (measurable_id.pow_const b)
  calc
    ∫ ω, f ω ^ a * g ω ^ b ∂P = ∫ ω, ((fun x : ℝ ↦ id x ^ a) ∘ f) ω *
        ((fun x : ℝ ↦ id x ^ b) ∘ g) ω ∂P := rfl
    _ = (∫ ω, f ω ^ a ∂P) * ∫ ω, g ω ^ b ∂P :=
        hind.integral_fun_mul_eq_mul_integral (hf.pow_const a).aestronglyMeasurable
          (hg.pow_const b).aestronglyMeasurable

private lemma integral_pow_mul_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : IndepFun f g P) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hg0 : ∫ ω, g ω ∂P = 0) (a : ℕ) :
    ∫ ω, f ω ^ a * g ω ∂P = 0 := by
  simpa only [pow_one, hg0, mul_zero] using integral_pow_mul_pow_of_indepFun hfg hf hg a 1

private lemma ortho_diag_monom_real {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (s : ι → ℝ) (B : Matrix ι ι ℝ) (i a b : ι) (hab : a ≠ b) :
    ∫ ω, (B i i * (Y i ω ^ 2 - s i)) * (B a b * (Y a ω * Y b ω)) ∂P = 0 := by
  classical
  by_cases hai : a = i
  · let g : (({i} : Finset ι) → ℝ) → ℝ := fun u ↦
      (B i i * (u ⟨i, by simp⟩ ^ 2 - s i)) * (B i b * u ⟨i, by simp⟩)
    rw [show (fun ω ↦ (B i i * (Y i ω ^ 2 - s i)) * (B a b * (Y a ω * Y b ω))) =
        fun ω ↦ g (fun k : ({i} : Finset ι) ↦ Y k.1 ω) * Y b ω from funext fun ω ↦ by
      subst hai; dsimp only [g]; ring]
    exact integral_mul_eq_zero_of_not_mem_real hindep hY_meas {i}
      (by simp [show b ≠ i from fun h ↦ hab (hai.trans h.symm)]) g (by dsimp only [g]; fun_prop)
      (hmean b)
  · let g : (({i, b} : Finset ι) → ℝ) → ℝ := fun u ↦
      (B i i * (u ⟨i, by simp⟩ ^ 2 - s i)) * (B a b * u ⟨b, by simp⟩)
    rw [show (fun ω ↦ (B i i * (Y i ω ^ 2 - s i)) * (B a b * (Y a ω * Y b ω))) =
        fun ω ↦ g (fun k : ({i, b} : Finset ι) ↦ Y k.1 ω) * Y a ω from funext fun ω ↦ by
      dsimp only [g]; ring]
    exact integral_mul_eq_zero_of_not_mem_real hindep hY_meas {i, b} (by simp [hai, hab]) g
      (by dsimp only [g]; fun_prop) (hmean a)

private lemma ortho_monom_right_real {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY_meas : ∀ i, AEMeasurable (Y i) P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (a b c e : ι) (hce : c ≠ e) (hnot : e ∉ ({a, b} : Finset ι) ∨ c ∉ ({a, b} : Finset ι))
    (c1 c2 : ℝ) :
    ∫ ω, (c1 * (Y a ω * Y b ω)) * (c2 * (Y c ω * Y e ω)) ∂P = 0 := by
  rcases hnot with he_ab | hc_ab
  · let g : (({a, b, c} : Finset ι) → ℝ) → ℝ := fun u ↦
      (c1 * (u ⟨a, by simp⟩ * u ⟨b, by simp⟩)) * (c2 * u ⟨c, by simp⟩)
    have hfn : (fun ω ↦ (c1 * (Y a ω * Y b ω)) * (c2 * (Y c ω * Y e ω))) =
        fun ω ↦ g (fun k : ({a, b, c} : Finset ι) ↦ Y k.1 ω) * Y e ω :=
      funext fun ω ↦ by dsimp only [g]; ring
    rw [hfn]; exact integral_mul_eq_zero_of_not_mem_real hindep hY_meas {a, b, c} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_ab ⊢
      exact ⟨he_ab.1, he_ab.2, hce.symm⟩) g (by dsimp only [g]; fun_prop) (hmean e)
  · let g : (({a, b, e} : Finset ι) → ℝ) → ℝ := fun u ↦
      (c1 * (u ⟨a, by simp⟩ * u ⟨b, by simp⟩)) * (c2 * u ⟨e, by simp⟩)
    have hfn : (fun ω ↦ (c1 * (Y a ω * Y b ω)) * (c2 * (Y c ω * Y e ω))) =
        fun ω ↦ g (fun k : ({a, b, e} : Finset ι) ↦ Y k.1 ω) * Y c ω :=
      funext fun ω ↦ by dsimp only [g]; ring
    rw [hfn]; exact integral_mul_eq_zero_of_not_mem_real hindep hY_meas {a, b, e} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_ab ⊢
      exact ⟨hc_ab.1, hc_ab.2, hce⟩) g (by dsimp only [g]; fun_prop) (hmean c)

private lemma sum_offDiag_eq_sum_erase_real {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (f : ι × ι → M) :
    ∑ p ∈ Finset.univ.offDiag, f p = ∑ i, ∑ j ∈ Finset.univ.erase i, f (i, j) := by
  have heq : (Finset.univ : Finset ι).offDiag = Finset.univ.biUnion fun i ↦
      (Finset.univ.erase i).image (Prod.mk i) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    exact ⟨fun hab ↦ ⟨a, b, ⟨hab.symm, trivial⟩, rfl, rfl⟩, fun ⟨_, _, h, rfl, rfl⟩ ↦ h.1.symm⟩
  rw [heq, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  · exact fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩; exact hij (Prod.mk.inj h2).1.symm

private lemma integral_diag_sum_sq_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {Y : ι → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmem : ∀ i, MemLp (Y i) 4 P) (B : Matrix ι ι ℝ) :
    ∫ ω, (∑ i, B i i * (Y i ω ^ 2 - ∫ ω', Y i ω' ^ 2 ∂P)) ^ 2 ∂P =
      ∑ i, B i i ^ 2 * ((∫ ω, Y i ω ^ 4 ∂P) - (∫ ω, Y i ω ^ 2 ∂P) ^ 2) := by
  classical
  let s : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 2 ∂P
  let D : ι → Ω → ℝ := fun i ω ↦ B i i * (Y i ω ^ 2 - s i)
  have hD_mem (i : ι) : MemLp (D i) 2 P :=
    ((memLp_two_sq_real (hmem i)).sub (memLp_const (s i))).const_mul (B i i)
  have hD_sum_sq : ∫ ω, (∑ i, D i ω) ^ 2 ∂P = ∑ i, ∫ ω, D i ω ^ 2 ∂P := by
    simp_rw [show ∀ ω, (∑ i, D i ω) ^ 2 = ∑ i, ∑ j, D i ω * D j ω from fun ω ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
    rw [integral_finsetSum (f := fun i ω ↦ ∑ j, D i ω * D j ω) _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hD_mem i).integrable_mul (hD_mem j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (f := fun j ω ↦ D i ω * D j ω) _ fun j _ ↦
      (hD_mem i).integrable_mul (hD_mem j), Finset.sum_eq_single i]
    · exact integral_congr_ae (.of_forall fun ω ↦ (sq _).symm)
    · intro j _ hji
      have hind : IndepFun (D i) (D j) P := (hindep.indepFun hji.symm).comp
        (by fun_prop : Measurable fun t : ℝ ↦ B i i * (t ^ 2 - s i))
        (by fun_prop : Measurable fun t : ℝ ↦ B j j * (t ^ 2 - s j))
      have hmean_Dj : ∫ ω, D j ω ∂P = 0 := by
        dsimp only [D]
        rw [integral_const_mul, integral_sub ((memLp_two_sq_real (hmem j)).integrable one_le_two)
          (integrable_const _), integral_const, probReal_univ, one_smul, sub_self, mul_zero]
      rw [hind.integral_fun_mul_eq_mul_integral (hD_mem i).aestronglyMeasurable
        (hD_mem j).aestronglyMeasurable, hmean_Dj, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hD_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [D]
  have h4 := integrable_pow_four_real (hmem i)
  have h2 := (memLp_two_sq_real (hmem i)).integrable one_le_two
  simp_rw [show ∀ ω, (B i i * (Y i ω ^ 2 - s i)) ^ 2 =
      B i i ^ 2 * ((Y i ω ^ 4 - 2 * s i * Y i ω ^ 2) + s i ^ 2) from fun ω ↦ by ring,
    integral_const_mul]
  congr 1
  rw [integral_add (f := fun ω ↦ Y i ω ^ 4 - 2 * s i * Y i ω ^ 2) (g := fun _ ↦ s i ^ 2)
      (h4.sub (h2.const_mul (2 * s i))) (integrable_const (s i ^ 2)),
    integral_sub h4 (h2.const_mul (2 * s i)), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  change (∫ ω, Y i ω ^ 4 ∂P) - 2 * s i * s i + s i ^ 2 = (∫ ω, Y i ω ^ 4 ∂P) - s i ^ 2
  ring

private lemma integral_offDiag_sum_sq_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P)
    (hmem : ∀ i, MemLp (Y i) 4 P) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    ∫ ω, (∑ p ∈ Finset.univ.offDiag, B p.1 p.2 * (Y p.1 ω * Y p.2 ω)) ^ 2 ∂P =
      2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
        B i j ^ 2 * ((∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P)) := by
  let s : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 2 ∂P
  let M : ι × ι → Ω → ℝ := fun p ω ↦ B p.1 p.2 * (Y p.1 ω * Y p.2 ω)
  have hY_meas (i : ι) : AEMeasurable (Y i) P := (hmem i).aestronglyMeasurable.aemeasurable
  have hM_mem (p : ι × ι) : MemLp (M p) 2 P :=
    (memLp_two_mul_real (hmem p.1) (hmem p.2)).const_mul (B p.1 p.2)
  have hO_sum : ∫ ω, (∑ p ∈ Finset.univ.offDiag, M p ω) ^ 2 ∂P = ∑ p ∈ Finset.univ.offDiag,
      ((∫ ω, M p ω * M p ω ∂P) + ∫ ω, M p ω * M p.swap ω ∂P) := by
    simp_rw [show ∀ ω, (∑ p ∈ Finset.univ.offDiag, M p ω) ^ 2 =
        ∑ p ∈ Finset.univ.offDiag, ∑ q ∈ Finset.univ.offDiag, M p ω * M q ω from fun ω ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
    rw [integral_finsetSum (f := fun p ω ↦ ∑ q ∈ Finset.univ.offDiag, M p ω * M q ω) _
      fun p _ ↦ integrable_finsetSum _ fun q _ ↦ (hM_mem p).integrable_mul (hM_mem q)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hsub : ({p, p.swap} : Finset (ι × ι)) ⊆ Finset.univ.offDiag := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hp
      · rw [Finset.mem_singleton.mp hq']; simp [Finset.mem_offDiag, hp_ne.symm]
    rw [integral_finsetSum (f := fun q ω ↦ M p ω * M q ω) _ fun q _ ↦
        (hM_mem p).integrable_mul (hM_mem q),
      ← Finset.sum_subset hsub, Finset.sum_pair (fun h ↦ hp_ne (congrArg Prod.fst h))]
    intro q hq hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    refine ortho_monom_right_real hindep hY_meas hmean p.1 p.2 q.1 q.2
      (Finset.mem_offDiag.mp hq).2.2 ?_ _ _
    by_contra h; push Not at h; obtain ⟨hq2, hq1⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · exact (Finset.mem_offDiag.mp hq).2.2 (h1.trans h2.symm)
    · exact hnot.1 (Prod.ext h1 h2)
    · exact hnot.2 (Prod.ext h1 h2)
    · exact (Finset.mem_offDiag.mp hq).2.2 (h1.trans h2.symm)
  rw [hO_sum, sum_offDiag_eq_sum_erase_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hprod : ∫ ω, Y i ω ^ 2 * Y j ω ^ 2 ∂P = s i * s j :=
    integral_pow_mul_pow_of_indepFun (hindep.indepFun hij) (hY_meas i) (hY_meas j) 2 2
  have h1 : ∫ ω, M (i, j) ω * M (i, j) ω ∂P = B i j ^ 2 * (s i * s j) := by
    simp_rw [show ∀ ω, M (i, j) ω * M (i, j) ω = B i j ^ 2 * (Y i ω ^ 2 * Y j ω ^ 2)
      from fun ω ↦ by dsimp only [M]; ring, integral_const_mul, hprod]
  have h2 : ∫ ω, M (i, j) ω * M (i, j).swap ω ∂P = B i j ^ 2 * (s i * s j) := by
    simp_rw [show ∀ ω, M (i, j) ω * M (i, j).swap ω = (B i j * B j i) * (Y i ω ^ 2 * Y j ω ^ 2)
      from fun ω ↦ by dsimp only [M, Prod.swap_prod_mk]; ring, integral_const_mul, hprod,
      hB.apply j i, sq]
  rw [h1, h2]; ring

/-- **Exact heterogeneous variance identity for real symmetric quadratic forms.** For mutually
independent centered real random variables `Y i ∈ L⁴(P)` (without requiring identical second or
fourth moments across coordinates) and any symmetric matrix `B : Matrix ι ι ℝ`,
`Var[Y ⬝ᵥ (B *ᵥ Y); P]` equals
`∑ i, B i i ^ 2 * (E[Y i ^ 4] - E[Y i ^ 2] ^ 2) +`
`2 * ∑_{i ≠ j} B i j ^ 2 * E[Y i ^ 2] * E[Y j ^ 2]`. -/
theorem variance_dotProduct_mulVec_of_indepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hmem : ∀ i, MemLp (Y i) 4 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω); P] =
      (∑ i, B i i ^ 2 * ((∫ ω, Y i ω ^ 4 ∂P) - (∫ ω, Y i ω ^ 2 ∂P) ^ 2)) +
        2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
          B i j ^ 2 * ((∫ ω, Y i ω ^ 2 ∂P) * (∫ ω, Y j ω ^ 2 ∂P)) := by
  let s : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 2 ∂P
  let Q : Ω → ℝ := fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (B *ᵥ fun i ↦ Y i ω)
  let D : ι → Ω → ℝ := fun i ω ↦ B i i * (Y i ω ^ 2 - s i)
  let M : ι × ι → Ω → ℝ := fun p ω ↦ B p.1 p.2 * (Y p.1 ω * Y p.2 ω)
  let Dsum : Ω → ℝ := fun ω ↦ ∑ i, D i ω
  let Osum : Ω → ℝ := fun ω ↦ ∑ p ∈ Finset.univ.offDiag, M p ω
  have hY_meas (i : ι) : AEMeasurable (Y i) P := (hmem i).aestronglyMeasurable.aemeasurable
  have hD_mem (i : ι) : MemLp (D i) 2 P :=
    ((memLp_two_sq_real (hmem i)).sub (memLp_const (s i))).const_mul (B i i)
  have hM_mem (p : ι × ι) : MemLp (M p) 2 P :=
    (memLp_two_mul_real (hmem p.1) (hmem p.2)).const_mul (B p.1 p.2)
  have hDsum_mem : MemLp Dsum 2 P := (memLp_finsetSum' Finset.univ fun i _ ↦ hD_mem i).ae_eq
    (.of_forall fun ω ↦ by simp [Dsum, Finset.sum_apply])
  have hOsum_mem : MemLp Osum 2 P :=
    (memLp_finsetSum' Finset.univ.offDiag fun p _ ↦ hM_mem p).ae_eq
      (.of_forall fun ω ↦ by simp [Osum, Finset.sum_apply])
  have hQ_eq (ω : Ω) : Q ω = (∑ i, B i i * Y i ω ^ 2) + ∑ p ∈ Finset.univ.offDiag, M p ω := by
    rw [sum_offDiag_eq_sum_erase_real]
    simp only [Q, M, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hQ_mem : MemLp Q 2 P :=
    ((memLp_finsetSum' Finset.univ fun i _ ↦ (memLp_two_sq_real (hmem i)).const_mul (B i i)).add
      (memLp_finsetSum' Finset.univ.offDiag fun p _ ↦ hM_mem p)).ae_eq
      (.of_forall fun ω ↦ by simp [hQ_eq ω, Finset.sum_apply])
  have hQ_mean : ∫ ω, Q ω ∂P = ∑ i, B i i * s i := by
    simp_rw [hQ_eq]
    have hd (i : ι) : Integrable (fun ω ↦ B i i * Y i ω ^ 2) P :=
      ((memLp_two_sq_real (hmem i)).const_mul (B i i)).integrable one_le_two
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hd i)
        (integrable_finsetSum _ fun p _ ↦ (hM_mem p).integrable one_le_two),
      integral_finsetSum _ (fun i _ ↦ hd i),
      integral_finsetSum _ (fun p _ ↦ (hM_mem p).integrable one_le_two)]
    have hz : ∑ p ∈ Finset.univ.offDiag, ∫ ω, M p ω ∂P = 0 := Finset.sum_eq_zero fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      dsimp only [M]
      rw [integral_const_mul, (hindep.indepFun hne).integral_fun_mul_eq_mul_integral
        (hY_meas p.1).aestronglyMeasurable (hY_meas p.2).aestronglyMeasurable,
        hmean p.1, zero_mul, mul_zero]
    rw [hz, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hsub_eq (ω : Ω) : Q ω - ∫ ω', Q ω' ∂P = Dsum ω + Osum ω := by
    rw [hQ_mean, hQ_eq]; simp only [Dsum, D, Osum, mul_sub, Finset.sum_sub_distrib]; ring
  have hortho_DO : ∫ ω, Dsum ω * Osum ω ∂P = 0 := by
    simp_rw [show ∀ ω, Dsum ω * Osum ω = ∑ i, ∑ p ∈ Finset.univ.offDiag, D i ω * M p ω from
      fun ω ↦ by
        dsimp only [Dsum, Osum]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
    rw [integral_finsetSum (f := fun i ω ↦ ∑ p ∈ Finset.univ.offDiag, D i ω * M p ω) _
      fun i _ ↦ integrable_finsetSum _ fun p _ ↦ (hD_mem i).integrable_mul (hM_mem p)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum (f := fun p ω ↦ D i ω * M p ω) _ fun p _ ↦
      (hD_mem i).integrable_mul (hM_mem p)]
    exact Finset.sum_eq_zero fun p hp ↦
      ortho_diag_monom_real hindep hY_meas hmean s B i p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
  rw [variance_eq_integral hQ_mem.aemeasurable]
  simp_rw [hsub_eq, add_sq]
  have hD_sq := integrable_sq_of_memLp_two hDsum_mem
  have hO_sq := integrable_sq_of_memLp_two hOsum_mem
  have hDO : Integrable (fun ω ↦ 2 * Dsum ω * Osum ω) P :=
    ((hDsum_mem.integrable_mul hOsum_mem).const_mul 2).congr
      (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  rw [integral_add (f := fun ω ↦ Dsum ω ^ 2 + 2 * Dsum ω * Osum ω) (g := fun ω ↦ Osum ω ^ 2)
      (hD_sq.add hDO) hO_sq,
    integral_add (f := fun ω ↦ Dsum ω ^ 2) (g := fun ω ↦ 2 * Dsum ω * Osum ω) hD_sq hDO,
    show (∫ ω, 2 * Dsum ω * Osum ω ∂P) = 2 * ∫ ω, Dsum ω * Osum ω ∂P from by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by ring),
    hortho_DO, mul_zero, add_zero,
    integral_diag_sum_sq_real hindep hmem B, integral_offDiag_sum_sq_real hindep hmem hmean hB]

private lemma two_mul_integral_sq_mul_le_of_unit_fourth_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun (fun i ω ↦ (X ω).ofLp i) P)
    (hmem : ∀ i, MemLp (fun ω ↦ (X ω).ofLp i) 4 P)
    (hmean : ∀ i, ∫ ω, (X ω).ofLp i ∂P = 0) {M : ℝ}
    (h4 : ∀ e : EuclideanSpace ℝ ι, ‖e‖ = 1 → ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ M)
    {i j : ι} (hij : i ≠ j) :
    2 * ((∫ ω, (X ω).ofLp i ^ 2 ∂P) * (∫ ω, (X ω).ofLp j ^ 2 ∂P)) ≤ M := by
  classical
  let Y : ι → Ω → ℝ := fun k ω ↦ (X ω).ofLp k
  let s : ι → ℝ := fun k ↦ ∫ ω, Y k ω ^ 2 ∂P
  let m4 : ι → ℝ := fun k ↦ ∫ ω, Y k ω ^ 4 ∂P
  have hs_sq_le (k : ι) : s k ^ 2 ≤ m4 k := by
    have hv := variance_nonneg (fun ω ↦ Y k ω ^ 2) P
    rw [variance_eq_sub (memLp_two_sq_real (hmem k))] at hv
    have hm : (∫ ω, (Y k ω ^ 2) ^ 2 ∂P) = m4 k :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only [m4]; ring)
    dsimp only [s, m4]
    simpa only [Y, Pi.pow_apply, hm, sub_nonneg] using hv
  let c : ℝ := (Real.sqrt 2)⁻¹
  let e : EuclideanSpace ℝ ι :=
    c • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  have hc_sq : c ^ 2 = 1 / 2 := by simp only [c, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hs : (∑ k : ι, ‖e.ofLp k‖ ^ 2) = ‖e.ofLp i‖ ^ 2 + ‖e.ofLp j‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.sum_eq_zero (fun k hk ↦ by
            simp [e, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
              (Finset.mem_erase.mp hk).1]), add_zero]
      rw [hs, show e.ofLp i = c by simp [e, hij.symm], show e.ofLp j = c by simp [e, hij],
        Real.norm_eq_abs, sq_abs, hc_sq]; ring
    nlinarith [norm_nonneg e]
  have he_expand (ω : Ω) :
      ⟪e, X ω⟫_ℝ ^ 4 = (1 / 4 : ℝ) * (((Y i ω ^ 4 + Y j ω ^ 4) +
        6 * (Y i ω ^ 2 * Y j ω ^ 2)) + (4 * (Y i ω ^ 3 * Y j ω) + 4 * (Y i ω * Y j ω ^ 3))) := by
    have hc4 : c ^ 4 = 1 / 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hc_sq]; ring
    have hlin : ⟪e, X ω⟫_ℝ = c * (Y i ω + Y j ω) := by
      simp only [e, Y, inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
    rw [hlin, mul_pow, hc4]; ring
  have hYm (k : ι) : AEMeasurable (Y k) P := (hmem k).aestronglyMeasurable.aemeasurable
  have h4i := integrable_pow_four_real (hmem i)
  have h4j := integrable_pow_four_real (hmem j)
  have h22 := (memLp_two_sq_real (hmem i)).integrable_mul (memLp_two_sq_real (hmem j))
  have h31 : Integrable (fun ω ↦ Y i ω ^ 3 * Y j ω) P :=
    ((memLp_two_sq_real (hmem i)).integrable_mul (memLp_two_mul_real (hmem i) (hmem j))).congr
      (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; dsimp only [Y]; ring)
  have h13 : Integrable (fun ω ↦ Y i ω * Y j ω ^ 3) P :=
    ((memLp_two_mul_real (hmem i) (hmem j)).integrable_mul (memLp_two_sq_real (hmem j))).congr
      (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; dsimp only [Y]; ring)
  have h31z : ∫ ω, Y i ω ^ 3 * Y j ω ∂P = 0 :=
    integral_pow_mul_eq_zero_of_indepFun (hindep.indepFun hij) (hYm i) (hYm j) (hmean j) 3
  have h13z : ∫ ω, Y i ω * Y j ω ^ 3 ∂P = 0 := by
    simp_rw [mul_comm (Y i _)]
    exact integral_pow_mul_eq_zero_of_indepFun (hindep.indepFun hij).symm (hYm j) (hYm i)
      (hmean i) 3
  have h22e : ∫ ω, Y i ω ^ 2 * Y j ω ^ 2 ∂P = s i * s j :=
    integral_pow_mul_pow_of_indepFun (hindep.indepFun hij) (hYm i) (hYm j) 2 2
  have he_int : ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P = (1 / 4 : ℝ) * (m4 i + 6 * (s i * s j) + m4 j) := by
    simp_rw [he_expand, integral_const_mul]
    rw [integral_add
        (f := fun ω ↦ (Y i ω ^ 4 + Y j ω ^ 4) + 6 * (Y i ω ^ 2 * Y j ω ^ 2))
        (g := fun ω ↦ 4 * (Y i ω ^ 3 * Y j ω) + 4 * (Y i ω * Y j ω ^ 3))
        ((h4i.add h4j).add (h22.const_mul 6)) ((h31.const_mul 4).add (h13.const_mul 4)),
      integral_add (f := fun ω ↦ Y i ω ^ 4 + Y j ω ^ 4) (g := fun ω ↦ 6 * (Y i ω ^ 2 * Y j ω ^ 2))
        (h4i.add h4j) (h22.const_mul 6),
      integral_add h4i h4j, integral_add (h31.const_mul 4) (h13.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, h31z, h13z, h22e]
    dsimp only [m4]; ring
  have hb := h4 e he_norm
  rw [he_int] at hb
  nlinarith [hs_sq_le i, hs_sq_le j, sq_nonneg (s i - s j)]

open scoped Matrix.Norms.L2Operator in
/-- **Independent-component quadratic-form variance bound (`d ≥ 2`).** If `2 ≤ Fintype.card ι`,
`X : Ω → EuclideanSpace ℝ ι` has mutually independent centered `L⁴(P)` coordinates, and every
unit vector `e` satisfies `∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ M` (with `0 ≤ M`), then for any matrix
`B : Matrix ι ι ℝ` (not necessarily symmetric) with `‖B‖ ≤ 1`,
`Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / card ι; P] ≤ M / card ι`. -/
theorem variance_dotProduct_mulVec_div_card_le_of_indepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] (hd : 2 ≤ Fintype.card ι) {X : Ω → EuclideanSpace ℝ ι}
    (hindep : iIndepFun (fun i ω ↦ (X ω).ofLp i) P)
    (hmem : ∀ i, MemLp (fun ω ↦ (X ω).ofLp i) 4 P)
    (hmean : ∀ i, ∫ ω, (X ω).ofLp i ∂P = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (h4 : ∀ e : EuclideanSpace ℝ ι, ‖e‖ = 1 → ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ M)
    {B : Matrix ι ι ℝ} (hB : ‖B‖ ≤ 1) :
    Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / (Fintype.card ι : ℝ); P] ≤
      M / (Fintype.card ι : ℝ) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ (X ω).ofLp i
  let s : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 2 ∂P
  let m4 : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 4 ∂P
  let Bs : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  have hdiag (i : ι) : m4 i - s i ^ 2 ≤ M := by
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have hm : m4 i ≤ M := by
      simpa only [e, Y, EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
        h4 e (by simp [e, PiLp.norm_single])
    linarith [sq_nonneg (s i)]
  have hQ_eq : (fun ω ↦ (X ω).ofLp ⬝ᵥ (B *ᵥ (X ω).ofLp) / (Fintype.card ι : ℝ)) =
      fun ω ↦ ((fun i ↦ Y i ω) ⬝ᵥ (Bs *ᵥ fun i ↦ Y i ω)) * (Fintype.card ι : ℝ)⁻¹ :=
    funext fun ω ↦ by rw [dotProduct_mulVec_symmetrize B (X ω).ofLp, div_eq_mul_inv]
  have hvar_raw : Var[fun ω ↦ (fun i ↦ Y i ω) ⬝ᵥ (Bs *ᵥ fun i ↦ Y i ω); P] ≤
      M * (Fintype.card ι : ℝ) := by
    rw [variance_dotProduct_mulVec_of_indepFun hindep hmem hmean (isSymm_symmetrize B)]
    have h1 : (∑ i, Bs i i ^ 2 * (m4 i - s i ^ 2)) ≤ ∑ i, Bs i i ^ 2 * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
    have h2 : 2 * (∑ i, ∑ j ∈ Finset.univ.erase i, Bs i j ^ 2 * (s i * s j)) ≤
        ∑ i, ∑ j ∈ Finset.univ.erase i, Bs i j ^ 2 * M := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hcr := two_mul_integral_sq_mul_le_of_unit_fourth_bound hindep hmem hmean h4
        (Finset.ne_of_mem_erase hj).symm
      calc 2 * (Bs i j ^ 2 * (s i * s j)) = Bs i j ^ 2 * (2 * (s i * s j)) := by ring
        _ ≤ Bs i j ^ 2 * M := mul_le_mul_of_nonneg_left hcr (sq_nonneg _)
    have hsum : (∑ i, Bs i i ^ 2 * M) + (∑ i, ∑ j ∈ Finset.univ.erase i, Bs i j ^ 2 * M) =
        M * (∑ i, ∑ j, Bs i j ^ 2) := by
      simp_rw [mul_comm _ M]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.add_sum_erase _ (fun j ↦ M * Bs i j ^ 2) (Finset.mem_univ i)]
    have hfrob : (∑ i, ∑ j, Bs i j ^ 2) ≤ (Fintype.card ι : ℝ) := by
      have hBs : ‖Bs‖ ^ 2 ≤ 1 := by
        simpa only [one_pow] using
          pow_le_pow_left₀ (norm_nonneg Bs) ((l2_opNorm_symmetrize_le B).trans hB) 2
      exact (sum_sum_sq_le_card_mul_l2_opNorm_sq Bs).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hBs (Nat.cast_nonneg _)
    exact (add_le_add h1 h2).trans_eq hsum |>.trans (mul_le_mul_of_nonneg_left hfrob hM)
  have hd_pos : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hd
  rw [hQ_eq, variance_mul_const]
  exact (mul_le_mul_of_nonneg_right hvar_raw (sq_nonneg _)).trans_eq (by field_simp [hd_pos.ne'])

end IndepQuadFormVariance

/-! ### Concrete `Fin 2` non-vacuity and sharpness witness -/

section Witness

open scoped Matrix.Norms.L2Operator in
private lemma finTwo_opNorm_le_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((A *ᵥ x.ofLp) 0) ^ 2 + ((A *ᵥ x.ofLp) 1) ^ 2 ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :
    ‖A‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using h x
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A x), norm_nonneg x]

open scoped Matrix.Norms.L2Operator in
private lemma finTwo_gauss_witness :
    ∃ (S B : Matrix (Fin 2) (Fin 2) ℝ) (e : EuclideanSpace ℝ (Fin 2)),
      S.PosSemidef ∧ B ≠ Bᵀ ∧ ‖B‖ ≤ 1 ∧ ‖e‖ = 1 ∧
      ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) = 12 ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2;
        multivariateGaussian 0 S] = 1 / 2 ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2;
        multivariateGaussian 0 S] ≠ 0 := by
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal w
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num [w]
  have hB_asym : B ≠ Bᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [B] at h01
  have hB_norm : ‖B‖ ≤ 1 := finTwo_opNorm_le_one B fun x ↦ by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, B, of_apply]; norm_num; exact sq_nonneg _
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have h4_eq : ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) = 12 := by
    rw [integral_inner_pow_four_multivariateGaussian hS e]
    simp [e, S, w, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]; norm_num
  have hvar_eq :
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2;
        multivariateGaussian 0 S] = 1 / 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2) =
        fun x ↦ (x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) * (2⁻¹ : ℝ) from funext fun _ ↦ div_eq_mul_inv _ _,
      variance_mul_const, variance_dotProduct_mulVec_multivariateGaussian hS B]
    have htr : (((1 / 2 : ℝ) • (B + Bᵀ)) * S * ((1 / 2 : ℝ) • (B + Bᵀ)) * S).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        smul_eq_mul, B, S, w]; norm_num
    rw [htr]; norm_num
  exact ⟨S, B, e, hS, hB_asym, hB_norm, he_norm, h4_eq, hvar_eq, by rw [hvar_eq]; norm_num⟩

open scoped Matrix.Norms.L2Operator in
private lemma finTwo_rad_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) (B' : Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun (fun i ω ↦ (X ω).ofLp i) P ∧ (∀ i, MemLp (fun ω ↦ (X ω).ofLp i) 4 P) ∧
      (∀ i, ∫ ω, (X ω).ofLp i ∂P = 0) ∧
      (∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ 2) ∧
      ‖B'‖ ≤ 1 ∧ Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2; P] = 1 ∧
      Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2; P] ≠ 0 := by
  let μ0 : Measure Bool := uniformOn Set.univ
  let _ : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ μ0
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 fun i ↦ rad (ω i)
  let B' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hrad_meas : Measurable rad := measurable_of_finite rad
  have hindep : iIndepFun (fun i ω ↦ (X ω).ofLp i) P := iIndepFun_pi fun _ ↦ hrad_meas.aemeasurable
  have hmem : ∀ i, MemLp (fun ω ↦ (X ω).ofLp i) 4 P := fun _ ↦ MemLp.of_discrete
  have heval (i : Fin 2) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ ω, g ((X ω).ofLp i) ∂P = (2 : ℝ)⁻¹ * (g 1 + g (-1)) := by
    have h1 := integral_map (μ := P) (φ := fun ω : Fin 2 → Bool ↦ ω i) (f := fun b ↦ g (rad b))
      (measurable_pi_apply i).aemeasurable (hg.comp hrad_meas).aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ ↦ μ0) i).map_eq] at h1
    change (∫ ω, g (rad (ω i)) ∂P) = (2 : ℝ)⁻¹ * (g 1 + g (-1))
    rw [← h1, TauCeti.Probability.integral_uniformOn_univ]
    simp only [Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
    rw [show (∑ b : Bool, g (rad b)) = g (-1) + g 1 by simp [rad]; ring]; ring
  have hmean (i : Fin 2) : ∫ ω, (X ω).ofLp i ∂P = 0 := by
    simpa using (heval i id measurable_id).trans (by norm_num)
  have hvar_i (i : Fin 2) : ∫ ω, (X ω).ofLp i ^ 2 ∂P = 1 :=
    (heval i (· ^ 2) (measurable_id.pow_const 2)).trans (by norm_num)
  have hm4_i (i : Fin 2) : ∫ ω, (X ω).ofLp i ^ 4 ∂P = 1 :=
    (heval i (· ^ 4) (measurable_id.pow_const 4)).trans (by norm_num)
  have h4_le : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ 2 := by
    intro e he
    let Y0 : (Fin 2 → Bool) → ℝ := fun ω ↦ (X ω).ofLp 0
    let Y1 : (Fin 2 → Bool) → ℝ := fun ω ↦ (X ω).ofLp 1
    have hind01 : IndepFun Y0 Y1 P := hindep.indepFun (by decide : (0 : Fin 2) ≠ 1)
    have hm0 := (hmem 0).aestronglyMeasurable.aemeasurable
    have hm1 := (hmem 1).aestronglyMeasurable.aemeasurable
    have he_sq : e.ofLp 0 ^ 2 + e.ofLp 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) he
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs] at this; exact this
    have hexp (ω : Fin 2 → Bool) : ⟪e, X ω⟫_ℝ ^ 4 =
        e.ofLp 0 ^ 4 * Y0 ω ^ 4 + 4 * e.ofLp 0 ^ 3 * e.ofLp 1 * (Y0 ω ^ 3 * Y1 ω) +
          6 * e.ofLp 0 ^ 2 * e.ofLp 1 ^ 2 * (Y0 ω ^ 2 * Y1 ω ^ 2) +
          4 * e.ofLp 0 * e.ofLp 1 ^ 3 * (Y0 ω * Y1 ω ^ 3) + e.ofLp 1 ^ 4 * Y1 ω ^ 4 := by
      have hin : ⟪e, X ω⟫_ℝ = e.ofLp 0 * Y0 ω + e.ofLp 1 * Y1 ω := by
        simp [PiLp.inner_apply, Fin.sum_univ_two, Y0, Y1]; ring
      rw [hin]; ring
    have hint31 := integral_pow_mul_eq_zero_of_indepFun hind01 hm0 hm1 (hmean 1) 3
    have hint13 : ∫ ω, Y0 ω * Y1 ω ^ 3 ∂P = 0 := by
      simp_rw [mul_comm (Y0 _)]
      exact integral_pow_mul_eq_zero_of_indepFun hind01.symm hm1 hm0 (hmean 0) 3
    have hint22 : ∫ ω, Y0 ω ^ 2 * Y1 ω ^ 2 ∂P = 1 :=
      (integral_pow_mul_pow_of_indepFun hind01 hm0 hm1 2 2).trans
        (by rw [hvar_i 0, hvar_i 1, mul_one])
    have hint_add {f g : (Fin 2 → Bool) → ℝ} : ∫ ω, f ω + g ω ∂P = (∫ ω, f ω ∂P) + ∫ ω, g ω ∂P :=
      integral_add (MemLp.integrable one_le_two MemLp.of_discrete)
        (MemLp.integrable one_le_two MemLp.of_discrete)
    have h_int_eq : ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P =
        e.ofLp 0 ^ 4 + 6 * e.ofLp 0 ^ 2 * e.ofLp 1 ^ 2 + e.ofLp 1 ^ 4 := by
      simp_rw [hexp, hint_add, integral_const_mul]; dsimp only [Y0, Y1]
      rw [hm4_i 0, hm4_i 1, show ∫ ω, (X ω).ofLp 0 ^ 3 * (X ω).ofLp 1 ∂P = 0 from hint31,
        show ∫ ω, (X ω).ofLp 0 * (X ω).ofLp 1 ^ 3 ∂P = 0 from hint13,
        show ∫ ω, (X ω).ofLp 0 ^ 2 * (X ω).ofLp 1 ^ 2 ∂P = 1 from hint22]
      ring
    rw [h_int_eq]; nlinarith [sq_nonneg (e.ofLp 0 ^ 2 - e.ofLp 1 ^ 2), he_sq]
  have hB'_norm : ‖B'‖ ≤ 1 := finTwo_opNorm_le_one B' fun x ↦ by
    simp [mulVec, dotProduct, Fin.sum_univ_two, B', add_comm]
  have hB'_symm : B'.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [B', eq_comm]
  have hvar_eq : Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2; P] = 1 := by
    have hvar_raw : Var[fun ω ↦ (fun i ↦ (X ω).ofLp i) ⬝ᵥ (B' *ᵥ fun i ↦ (X ω).ofLp i); P] = 4 := by
      rw [variance_dotProduct_mulVec_of_indepFun hindep hmem hmean hB'_symm]
      simp only [hvar_i, hm4_i, B', of_apply, Fin.sum_univ_two, ↓reduceIte,
        zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
        show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
        show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide]
      norm_num
    rw [show (fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2) =
        fun ω ↦ ((fun i ↦ (X ω).ofLp i) ⬝ᵥ (B' *ᵥ fun i ↦ (X ω).ofLp i)) * (2⁻¹ : ℝ) from
      funext fun _ ↦ div_eq_mul_inv _ _, variance_mul_const, hvar_raw]
    norm_num
  exact ⟨P, inferInstance, X, B', hindep, hmem, hmean, h4_le, hB'_norm, hvar_eq,
    by rw [hvar_eq]; norm_num⟩

open scoped Matrix.Norms.L2Operator in
/-- **Concrete `Fin 2` non-vacuity and sharpness witness.**
1. On `EuclideanSpace ℝ (Fin 2)` with the anisotropic diagonal covariance `S = diag(2, 1)` and
   the non-symmetric nilpotent matrix `B` with `B 0 1 = 1` and other entries `0` (`B ≠ Bᵀ`,
   `‖B‖ ≤ 1`), the directional fourth moment at `e₀` equals `3 * 2 ^ 2 = 12 ≠ 0` and the
   normalized quadratic-form variance under `multivariateGaussian 0 S` equals `1 / 2 ≠ 0`
   (strictly below `2 * ‖S‖ ^ 2 / 2 = 4`).
2. On `Fin 2 → Bool` with the uniform product measure and Rademacher vector
   `X ω = (±1, ±1)`, every unit directional fourth moment is at most `2` while the normalized
   quadratic form of the swap matrix `B'` (`‖B'‖ ≤ 1`) attains the sharp bound
   `Var[X ⬝ᵥ (B' *ᵥ X) / 2; P] = 1 = 2 / 2 ≠ 0`. -/
theorem gaussianBounds_finTwo_witness :
    (∃ (S B : Matrix (Fin 2) (Fin 2) ℝ) (e : EuclideanSpace ℝ (Fin 2)),
      S.PosSemidef ∧ B ≠ Bᵀ ∧ ‖B‖ ≤ 1 ∧ ‖e‖ = 1 ∧
      ∫ x, ⟪e, x⟫_ℝ ^ 4 ∂(multivariateGaussian 0 S) = 12 ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2;
        multivariateGaussian 0 S] = 1 / 2 ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) / 2;
        multivariateGaussian 0 S] ≠ 0) ∧
    (∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
        (X : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2)) (B' : Matrix (Fin 2) (Fin 2) ℝ),
      iIndepFun (fun i ω ↦ (X ω).ofLp i) P ∧
      (∀ i, MemLp (fun ω ↦ (X ω).ofLp i) 4 P) ∧
      (∀ i, ∫ ω, (X ω).ofLp i ∂P = 0) ∧
      (∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∫ ω, ⟪e, X ω⟫_ℝ ^ 4 ∂P ≤ 2) ∧
      ‖B'‖ ≤ 1 ∧
      Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2; P] = 1 ∧
      Var[fun ω ↦ (X ω).ofLp ⬝ᵥ (B' *ᵥ (X ω).ofLp) / 2; P] ≠ 0) :=
  ⟨finTwo_gauss_witness, finTwo_rad_witness⟩

end Witness

end ProbabilityTheory
