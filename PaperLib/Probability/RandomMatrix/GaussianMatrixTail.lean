module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.RandomMatrix.Hermitization
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Matrix Gaussian Series Laplace Transform and Operator-Norm Tail Bounds

Exponential moment (Laplace transform) inequalities and sub-Gaussian operator-norm tail bounds for
finite real symmetric and rectangular Gaussian matrix series `S(g) = ∑ i, g i • A i`, where
`g : ι → ℝ` has i.i.d. standard normal coordinates, together with specializations to i.i.d.
Gaussian random matrices (`TauCeti.Probability.scaledGaussianMatrix` and product Gaussian laws).

Following Tropp (2012), *User-Friendly Tail Bounds for Sums of Random Matrices*, Foundations of
Computational Mathematics 12(4), 389–434, Theorem 4.1.1, the proof combines iterated Lieb
concavity on symmetrically truncated Gaussian coordinates, spectral diagonalization of the
one-dimensional matrix MGF, Fatou's lemma to remove the truncation, and Hermitian dilation
(`PaperLib.Matrix.hermitize`) for rectangular series.

## Main declarations

* `ProbabilityTheory.integrable_trace_exp_gaussianMatrixSeries`: integrability of
  `g ↦ tr(exp(θ • ∑ i, g i • A i))` under the standard product Gaussian measure.
* `ProbabilityTheory.integral_trace_exp_gaussianMatrixSeries_le_trace_exp`: Tropp's Loewner-level
  trace-exponential bound `𝔼[tr(exp(θ • S(g)))] ≤ tr(exp((θ² / 2) • ∑ i, A i * A i))`.
* `ProbabilityTheory.integral_trace_exp_gaussianMatrixSeries_le`: spectral-norm form
  `𝔼[tr(exp(θ • S(g)))] ≤ |κ| * exp(θ² * ‖∑ i, A i * A i‖₂ / 2)`.
* `ProbabilityTheory.measureReal_lambdaMax_gaussianMatrixSeries_ge_le`: one-sided largest
  eigenvalue tail bound `ℙ(λ_max(S(g)) ≥ t) ≤ |κ| * exp(-t² / (2 ν))`.
* `ProbabilityTheory.measureReal_opNorm_gaussianMatrixSeries_ge_le`: two-sided symmetric
  operator-norm tail bound `ℙ(‖S(g)‖₂ ≥ t) ≤ 2 |κ| * exp(-t² / (2 ν))`.
* `ProbabilityTheory.measureReal_opNorm_rectGaussianMatrixSeries_ge_le`: rectangular operator-norm
  tail bound `ℙ(‖∑ i, g i • B i‖₂ ≥ t) ≤ (|d₁| + |d₂|) * exp(-t² / (2 ν))` via Hermitian dilation.
* `ProbabilityTheory.measureReal_spectralNorm_scaledGaussianMatrix_gt_le` and
  `ProbabilityTheory.measureReal_spectralNorm_scaledGaussianMatrix_square_gt_le`: operator-norm
  tail bounds for `TauCeti.Probability.scaledGaussianMatrix m n σ` (and the square `d × d` case).
* `ProbabilityTheory.measureReal_spectralNorm_pi_gaussianReal_gt_le`: product-measure formulation
  on `Measure.pi (fun _ : Fin m × Fin n ↦ gaussianReal 0 v)`.
* `ProbabilityTheory.gaussianMatrixTail_witness_fin_one`,
  `ProbabilityTheory.gaussianMatrixTail_witness_fin_two`, and
  `ProbabilityTheory.scaledGaussianMatrix_tail_zero_scale`: sharpness and non-vacuity witnesses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory NormedSpace Set Topology
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### 1. Spectral Exponential Helpers and Symmetric Truncation -/

section Helpers

private def truncReal (R x : ℝ) : ℝ :=
  if |x| ≤ R then x else 0

private lemma measurable_truncReal (R : ℝ) : Measurable (truncReal R) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

private lemma abs_truncReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |truncReal R x| ≤ R := by
  dsimp only [truncReal]; split_ifs with h
  · exact h
  · simpa using hR

private lemma exp_truncReal_add_neg_le (R c x : ℝ) :
    Real.exp (c * truncReal R x) + Real.exp (c * truncReal R (-x)) ≤
      Real.exp (c * x) + Real.exp (c * (-x)) := by
  dsimp only [truncReal]; simp only [abs_neg]; split_ifs
  · exact le_rfl
  · simp only [mul_zero, Real.exp_zero, mul_neg, Real.exp_neg]
    have hpos : 0 < Real.exp (c * x) := Real.exp_pos _
    have hmul : 2 * Real.exp (c * x) ≤
        (Real.exp (c * x) + (Real.exp (c * x))⁻¹) * Real.exp (c * x) := by
      rw [add_mul, inv_mul_cancel₀ hpos.ne']; nlinarith [sq_nonneg (Real.exp (c * x) - 1)]
    exact le_of_mul_le_mul_right (by linarith : (1 + 1) * Real.exp (c * x) ≤ _) hpos

private lemma integral_exp_mul_truncReal_le (R c : ℝ) (hR : 0 ≤ R) :
    ∫ x : ℝ, Real.exp (c * truncReal R x) ∂(gaussianReal 0 1) ≤ Real.exp (c ^ 2 / 2) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) γ γ :=
    ⟨(MeasurableEquiv.neg ℝ).measurable,
      by simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have hbdd (x : ℝ) : ‖Real.exp (c * truncReal R x)‖ ≤ Real.exp (|c| * R) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_truncReal_le hR x) (abs_nonneg c)
  have hint_pos : Integrable (fun x : ℝ ↦ Real.exp (c * truncReal R x)) γ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_truncReal R))).aestronglyMeasurable
      (Real.exp (|c| * R)) (Eventually.of_forall hbdd)
  have hint_neg : Integrable (fun x : ℝ ↦ Real.exp (c * truncReal R (-x))) γ :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_truncReal R).comp measurable_neg))).aestronglyMeasurable
      (Real.exp (|c| * R)) (Eventually.of_forall fun x ↦ hbdd (-x))
  have hEq_trunc :
      ∫ x : ℝ, Real.exp (c * truncReal R (-x)) ∂γ = ∫ x : ℝ, Real.exp (c * truncReal R x) ∂γ :=
    hmp.integral_comp' (g := fun x : ℝ ↦ Real.exp (c * truncReal R x))
  have hint_g1 : Integrable (fun x : ℝ ↦ Real.exp (c * x)) γ := integrable_exp_mul_gaussianReal c
  have hint_g2 : Integrable (fun x : ℝ ↦ Real.exp (c * (-x))) γ := by
    simpa only [mul_neg, neg_mul] using integrable_exp_mul_gaussianReal (-c)
  have hle := integral_mono (hint_pos.add hint_neg) (hint_g1.add hint_g2)
    (fun x ↦ exp_truncReal_add_neg_le R c x)
  change ∫ x : ℝ, (Real.exp (c * truncReal R x) + Real.exp (c * truncReal R (-x))) ∂γ ≤
    ∫ x : ℝ, (Real.exp (c * x) + Real.exp (c * (-x))) ∂γ at hle
  rw [integral_add hint_pos hint_neg, hEq_trunc, integral_add hint_g1 hint_g2,
    TauCeti.Probability.gaussian_exp_integral c] at hle
  have hg2 : ∫ x : ℝ, Real.exp (c * (-x)) ∂γ = Real.exp (c ^ 2 / 2) := by
    simpa only [mul_neg, neg_mul, neg_sq] using TauCeti.Probability.gaussian_exp_integral (-c)
  linarith

private lemma exp_diagonal_real {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℝ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun k ↦ Real.exp (v k)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  congr 1; funext k; exact (congrFun Real.exp_eq_exp_ℝ (v k)).symm

private lemma exp_isHermitian_eq_conj_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    let U : Matrix κ κ ℝ := (hM.eigenvectorUnitary : Matrix κ κ ℝ)
    NormedSpace.exp M = U * Matrix.diagonal (fun k ↦ Real.exp (hM.eigenvalues k)) * Uᴴ := by
  intro U
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hUU⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * U⁻¹ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [U, hU_inv, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using h
  calc NormedSpace.exp M
      = NormedSpace.exp (U * Matrix.diagonal hM.eigenvalues * U⁻¹) := by conv_lhs => rw [hspec]
    _ = U * NormedSpace.exp (Matrix.diagonal hM.eigenvalues) * U⁻¹ :=
          Matrix.exp_conj U _ hU_unit
    _ = U * Matrix.diagonal (fun k ↦ Real.exp (hM.eigenvalues k)) * Uᴴ := by
          rw [exp_diagonal_real, hU_inv]

private lemma trace_exp_eq_sum_exp_eigenvalues {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsHermitian) :
    (NormedSpace.exp M).trace = ∑ k : κ, Real.exp (hM.eigenvalues k) := by
  rw [exp_isHermitian_eq_conj_diagonal hM]
  set U : Matrix κ κ ℝ := (hM.eigenvectorUnitary : Matrix κ κ ℝ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

private lemma trace_exp_nonneg_of_isSymm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) : 0 ≤ (NormedSpace.exp M).trace := by
  rw [trace_exp_eq_sum_exp_eigenvalues (Matrix.isHermitian_iff_isSymm.mpr hM)]
  exact sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

private lemma continuous_exp_matrix_real {κ : Type*} [Fintype κ] [DecidableEq κ] :
    Continuous (NormedSpace.exp : Matrix κ κ ℝ → Matrix κ κ ℝ) := by
  let _ : NormedAlgebra ℝ (Matrix κ κ ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix κ κ ℝ) := .restrictScalars ℚ ℝ (Matrix κ κ ℝ)
  exact NormedSpace.exp_continuous

private lemma isSymm_sum_smul {ι κ : Type*} [Fintype ι] {A : ι → Matrix κ κ ℝ}
    (hA : ∀ i, (A i).IsSymm) (c : ι → ℝ) : (∑ i : ι, c i • A i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hA i).eq]

private lemma isSymm_sum_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) : (∑ i : ι, A i * A i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_mul, (hA i).eq]

private lemma integral_exp_truncReal_smul_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsSymm) (θ R : ℝ) (hR : 0 ≤ R) :
    ∫ x : ℝ, NormedSpace.exp ((θ * truncReal R x) • B) ∂(gaussianReal 0 1) ≤
      NormedSpace.exp ((θ ^ 2 / 2) • (B * B)) := by
  set γ : Measure ℝ := gaussianReal 0 1
  have hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  set U : Matrix κ κ ℝ := (hH.eigenvectorUnitary : Matrix κ κ ℝ)
  set ev : κ → ℝ := hH.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hUU⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU
  have hspec : B = U * Matrix.diagonal ev * Uᴴ := by
    have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [U, ev, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using h
  let Φ : (κ → ℝ) →L[ℝ] Matrix κ κ ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ U * Matrix.diagonal w * Uᴴ
      map_add' := fun w₁ w₂ ↦ by
        rw [show Matrix.diagonal (w₁ + w₂) = Matrix.diagonal w₁ + Matrix.diagonal w₂ by
          ext a b; simp [Matrix.diagonal_apply]; split_ifs <;> ring, mul_add, add_mul]
      map_smul' := fun c w ↦ by
        dsimp only [RingHom.id_apply]
        rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul] }
  have hexp_smul (s : ℝ) : NormedSpace.exp (s • B) = Φ (fun k ↦ Real.exp (s * ev k)) := by
    have hsmul : s • B = U * Matrix.diagonal (fun k ↦ s * ev k) * U⁻¹ := by
      rw [hspec, hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
    rw [hsmul, Matrix.exp_conj U _ hU_unit, exp_diagonal_real, hU_inv]; rfl
  have hexp_sq :
      NormedSpace.exp ((θ ^ 2 / 2) • (B * B)) = Φ (fun k ↦ Real.exp ((θ * ev k) ^ 2 / 2)) := by
    have hBB : B * B = U * Matrix.diagonal (fun k ↦ ev k * ev k) * Uᴴ := by
      have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      calc B * B = U * Matrix.diagonal ev * (Uᴴ * U) * Matrix.diagonal ev * Uᴴ := by
              rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * Uᴴ := by
              rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k ↦ ev k * ev k) * Uᴴ := by rw [Matrix.diagonal_mul_diagonal]
    have hsmul : (θ ^ 2 / 2) • (B * B) =
        U * Matrix.diagonal (fun k ↦ (θ * ev k) ^ 2 / 2) * U⁻¹ := by
      rw [hBB, hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 2; ext k j; simp only [Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsmul, Matrix.exp_conj U _ hU_unit, exp_diagonal_real, hU_inv]; rfl
  let F : ℝ → κ → ℝ := fun x k ↦ Real.exp ((θ * ev k) * truncReal R x)
  have hF_int : Integrable F γ := integrable_pi_iff.mpr fun k ↦
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_truncReal R))).aestronglyMeasurable
      (Real.exp (|θ * ev k| * R)) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_truncReal_le hR x) (abs_nonneg _))
  have hint_eq :
      ∫ x : ℝ, NormedSpace.exp ((θ * truncReal R x) • B) ∂γ =
        Φ (fun k ↦ ∫ x : ℝ, Real.exp ((θ * ev k) * truncReal R x) ∂γ) := by
    have hpt : (fun x : ℝ ↦ NormedSpace.exp ((θ * truncReal R x) • B)) = fun x ↦ Φ (F x) := by
      funext x; rw [hexp_smul]; congr 1; funext k; dsimp only [F]; ring_nf
    rw [hpt, Φ.integral_comp_comm hF_int]
    congr 1; funext k; exact eval_integral (integrable_pi_iff.mp hF_int) k
  rw [hint_eq, hexp_sq, Matrix.le_iff, ← map_sub]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun k ↦
    sub_nonneg.mpr (integral_exp_mul_truncReal_le R (θ * ev k) hR)).mul_mul_conjTranspose_same U

private lemma integral_trace_exp_trunc_gaussianMatrixSeries_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (θ : ℝ) (n : ℕ) :
    ∫ g : ι → ℝ, (NormedSpace.exp (θ • ∑ i : ι, truncReal (n : ℝ) (g i) • A i)).trace
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (NormedSpace.exp ((θ ^ 2 / 2) • ∑ i : ι, A i * A i)).trace := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set R : ℝ := (n : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg n
  let Z : ι → (ι → ℝ) → Matrix κ κ ℝ := fun i g ↦ (θ * truncReal R (g i)) • A i
  have hZ_eq (g : ι → ℝ) : θ • ∑ i : ι, truncReal R (g i) • A i = ∑ i : ι, Z i g := by
    rw [smul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp only [Z]; rw [smul_smul]
  have hX_meas (i : ι) : Measurable (fun x : ℝ ↦ (θ * truncReal R x) • A i) :=
    (measurable_const.mul (measurable_truncReal R)).smul_const (A i)
  have hZ_ind : iIndepFun Z μ :=
    iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) fun i ↦ (hX_meas i).aemeasurable
  have hZ_meas (i : ι) : AEMeasurable (Z i) μ :=
    ((hX_meas i).comp (measurable_pi_apply i)).aemeasurable
  have hZ_symm (i : ι) (_ : i ∈ Finset.univ) : ∀ᵐ g ∂μ, (Z i g).IsSymm :=
    Eventually.of_forall fun g ↦ (hA i).smul _
  set b : ℝ := |θ| * R * ∑ j : ι, ‖A j‖
  have hZ_bdd (i : ι) (_ : i ∈ Finset.univ) : ∀ᵐ g ∂μ, ‖Z i g‖ ≤ b :=
    Eventually.of_forall fun g ↦ by
      dsimp only [Z]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hAi : ‖A i‖ ≤ ∑ j : ι, ‖A j‖ :=
        single_le_sum (f := fun j ↦ ‖A j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      calc |θ| * |truncReal R (g i)| * ‖A i‖
          ≤ |θ| * R * ‖A i‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_truncReal_le hR (g i)) (abs_nonneg θ)) (norm_nonneg _)
        _ ≤ b := mul_le_mul_of_nonneg_left hAi (by positivity)
  have hmaster :=
    Matrix.integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd Matrix.isSymm_zero
  simp only [zero_add] at hmaster
  have hterm (i : ι) (_ : i ∈ Finset.univ) :
      cfc Real.log (∫ g, NormedSpace.exp (Z i g) ∂μ) ≤ (θ ^ 2 / 2) • (A i * A i) := by
    have hpd : (∫ g, NormedSpace.exp (Z i g) ∂μ).PosDef :=
      Matrix.posDef_integral_exp_real (hZ_meas i) (hZ_symm i (Finset.mem_univ i))
        (hZ_bdd i (Finset.mem_univ i))
    have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
    have hsm : AEStronglyMeasurable
        (fun x : ℝ ↦ NormedSpace.exp ((θ * truncReal R x) • A i)) (gaussianReal 0 1) :=
      (continuous_exp_matrix_real.measurable.comp (hX_meas i)).aestronglyMeasurable
    have heval : ∫ g, NormedSpace.exp (Z i g) ∂μ =
        ∫ x : ℝ, NormedSpace.exp ((θ * truncReal R x) • A i) ∂(gaussianReal 0 1) := by
      have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsm)
      rw [hmp.map_eq] at hmap; exact hmap.symm
    have hsq_herm : ((θ ^ 2 / 2) • (A i * A i)).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, (hA i).eq])
    exact (Matrix.cfc_log_le_cfc_log_of_le hpd
      (heval ▸ integral_exp_truncReal_smul_le (hA i) θ R hR)).trans_eq hsq_herm.cfc_log_exp
  have hsum_le : ∑ i : ι, cfc Real.log (∫ g, NormedSpace.exp (Z i g) ∂μ) ≤
      (θ ^ 2 / 2) • ∑ i : ι, A i * A i := by
    rw [smul_sum]; exact sum_le_sum hterm
  have hsum_symm : (∑ i : ι, cfc Real.log (∫ g, NormedSpace.exp (Z i g) ∂μ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact sum_congr rfl fun i _ ↦ (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))).eq
  simpa only [hZ_eq] using hmaster.trans (Matrix.trace_exp_le_of_le_real hsum_symm hsum_le)

private lemma lintegral_trace_exp_gaussianMatrixSeries_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (θ : ℝ) :
    ∫⁻ g : ι → ℝ,
        ENNReal.ofReal (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (NormedSpace.exp ((θ ^ 2 / 2) • ∑ i : ι, A i * A i)).trace := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let f : (ι → ℝ) → ℝ := fun g ↦ (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace
  let fn : ℕ → (ι → ℝ) → ℝ := fun n g ↦
    (NormedSpace.exp (θ • ∑ i : ι, truncReal (n : ℝ) (g i) • A i)).trace
  have htr_cont : Continuous (Matrix.trace : Matrix κ κ ℝ → ℝ) := by
    change Continuous fun M : Matrix κ κ ℝ ↦ ∑ k : κ, M k k; fun_prop
  have hfn_meas (n : ℕ) : Measurable (fn n) :=
    htr_cont.measurable.comp (continuous_exp_matrix_real.measurable.comp
      ((continuous_const_smul θ).measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_truncReal (n : ℝ)).comp (measurable_pi_apply i)).smul_const (A i))))
  have hfn_nonneg (n : ℕ) (g : ι → ℝ) : 0 ≤ fn n g :=
    trace_exp_nonneg_of_isSymm ((isSymm_sum_smul hA _).smul θ)
  have hfn_int (n : ℕ) : Integrable (fn n) μ := by
    set R : ℝ := (n : ℝ)
    set B : ℝ := |θ| * R * ∑ j : ι, ‖A j‖
    refine Integrable.of_bound (hfn_meas n).aestronglyMeasurable
      ((Fintype.card κ : ℝ) * Real.exp B) (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (hfn_nonneg n g)]
    set M : Matrix κ κ ℝ := θ • ∑ i : ι, truncReal R (g i) • A i
    have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr ((isSymm_sum_smul hA _).smul θ)
    have hM_norm : ‖M‖ ≤ B := by
      dsimp only [M]; rw [norm_smul, Real.norm_eq_abs]
      calc |θ| * ‖∑ i : ι, truncReal R (g i) • A i‖
          ≤ |θ| * ∑ i : ι, ‖truncReal R (g i) • A i‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg θ)
        _ ≤ |θ| * ∑ i : ι, R * ‖A i‖ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (abs_truncReal_le (Nat.cast_nonneg n) (g i)) (norm_nonneg _)) (abs_nonneg θ)
        _ = B := by rw [← mul_sum]; ring
    rw [show fn n g = (NormedSpace.exp M).trace from rfl, trace_exp_eq_sum_exp_eigenvalues hM]
    calc ∑ k : κ, Real.exp (hM.eigenvalues k)
        ≤ ∑ _k : κ, Real.exp B := sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr <|
            (le_abs_self _).trans <|
              ((by rw [hM.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hM.eigenvalues k :
                |hM.eigenvalues k| ≤ ‖M‖).trans hM_norm)
      _ = (Fintype.card κ : ℝ) * Real.exp B := by simp
  have hevent (g : ι → ℝ) :
      (fun _ : ℕ ↦ ENNReal.ofReal (f g)) =ᶠ[atTop] fun n ↦ ENNReal.ofReal (fn n g) := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (∑ i : ι, |g i|))] with n hn
    congr 1; dsimp only [fn, f]; congr 3
    refine sum_congr rfl fun i _ ↦ ?_
    have hle : |g i| ≤ (n : ℝ) :=
      (single_le_sum (f := fun j ↦ |g j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    simp [truncReal, hle]
  have hlim (g : ι → ℝ) :
      liminf (fun n ↦ ENNReal.ofReal (fn n g)) atTop = ENNReal.ofReal (f g) :=
    (tendsto_const_nhds.congr' (hevent g)).liminf_eq
  calc ∫⁻ g, ENNReal.ofReal (f g) ∂μ
      = ∫⁻ g, liminf (fun n ↦ ENNReal.ofReal (fn n g)) atTop ∂μ := by simp_rw [hlim]
    _ ≤ liminf (fun n ↦ ∫⁻ g, ENNReal.ofReal (fn n g) ∂μ) atTop :=
          lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp (hfn_meas n)
    _ ≤ ENNReal.ofReal (NormedSpace.exp ((θ ^ 2 / 2) • ∑ i : ι, A i * A i)).trace := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
          rw [← ofReal_integral_eq_lintegral_ofReal (hfn_int n)
            (Eventually.of_forall (hfn_nonneg n))]
          exact ENNReal.ofReal_le_ofReal (integral_trace_exp_trunc_gaussianMatrixSeries_le hA θ n)

end Helpers

/-! ### 2. Tropp's Matrix Gaussian Series Laplace Transform Bounds -/

section LaplaceBounds

/-- Integrability of `g ↦ tr(exp(θ • ∑ i, g i • A i))` under the standard product Gaussian law
for any finite family of real symmetric matrices. -/
theorem integrable_trace_exp_gaussianMatrixSeries
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (θ : ℝ) :
    Integrable (fun g : ι → ℝ ↦ (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have htr_cont : Continuous (Matrix.trace : Matrix κ κ ℝ → ℝ) := by
    change Continuous fun M : Matrix κ κ ℝ ↦ ∑ k : κ, M k k; fun_prop
  have hcont : Continuous (fun g : ι → ℝ ↦ (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace) :=
    htr_cont.comp (continuous_exp_matrix_real.comp (by fun_prop))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun g ↦ trace_exp_nonneg_of_isSymm ((isSymm_sum_smul hA g).smul θ))]
  exact (lintegral_trace_exp_gaussianMatrixSeries_le hA θ).trans_lt ENNReal.ofReal_lt_top

/-- **Tropp's Matrix Gaussian Series Laplace transform bound (Loewner form).** For a finite family
`A` of real symmetric `κ × κ` matrices and any `θ : ℝ`,
`𝔼[tr(exp(θ • ∑ i, g i • A i))] ≤ tr(exp((θ² / 2) • ∑ i, A i * A i))`. -/
theorem integral_trace_exp_gaussianMatrixSeries_le_trace_exp
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (θ : ℝ) :
    ∫ g : ι → ℝ, (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (NormedSpace.exp ((θ ^ 2 / 2) • ∑ i : ι, A i * A i)).trace := by
  have hnonneg :
      ∀ᵐ g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1),
        0 ≤ (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace :=
    Eventually.of_forall fun g ↦ trace_exp_nonneg_of_isSymm ((isSymm_sum_smul hA g).smul θ)
  have hC_nonneg : 0 ≤ (NormedSpace.exp ((θ ^ 2 / 2) • ∑ i : ι, A i * A i)).trace :=
    trace_exp_nonneg_of_isSymm ((isSymm_sum_mul_self hA).smul _)
  have hle := lintegral_trace_exp_gaussianMatrixSeries_le hA θ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_trace_exp_gaussianMatrixSeries hA θ)
    hnonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC_nonneg).mp hle

/-- **Tropp's Matrix Gaussian Series Laplace transform bound (spectral-norm form).** For a finite
family `A` of real symmetric `κ × κ` matrices and any `θ : ℝ`,
`𝔼[tr(exp(θ • ∑ i, g i • A i))] ≤ |κ| * exp(θ² * ‖∑ i, A i * A i‖₂ / 2)`. -/
theorem integral_trace_exp_gaussianMatrixSeries_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm) (θ : ℝ) :
    ∫ g : ι → ℝ, (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      (Fintype.card κ : ℝ) *
        Real.exp (θ ^ 2 * Matrix.spectralNorm (∑ i : ι, A i * A i) / 2) := by
  refine (integral_trace_exp_gaussianMatrixSeries_le_trace_exp hA θ).trans ?_
  set V : Matrix κ κ ℝ := ∑ i : ι, A i * A i
  have hcV : ((θ ^ 2 / 2) • V).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_sum_mul_self hA).smul _)
  rw [trace_exp_eq_sum_exp_eigenvalues hcV]
  have hnorm_smul : ‖(θ ^ 2 / 2) • V‖ = (θ ^ 2 / 2) * Matrix.spectralNorm V := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Matrix.spectralNorm_eq_l2OpNorm]
  calc ∑ k : κ, Real.exp (hcV.eigenvalues k)
      ≤ ∑ _k : κ, Real.exp (θ ^ 2 * Matrix.spectralNorm V / 2) :=
        sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr <| by
          have hk : |hcV.eigenvalues k| ≤ ‖(θ ^ 2 / 2) • V‖ := by
            rw [hcV.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hcV.eigenvalues k
          linarith [(le_abs_self _).trans (hk.trans_eq hnorm_smul)]
    _ = (Fintype.card κ : ℝ) * Real.exp (θ ^ 2 * Matrix.spectralNorm V / 2) := by simp

end LaplaceBounds

/-! ### 3. Symmetric and Rectangular Matrix Gaussian Tail Bounds -/

section TailBounds

/-- **One-sided Matrix Gaussian Series tail bound.** For a finite family `A` of real symmetric
`κ × κ` matrices (`[Nonempty κ]`), `0 ≤ t`, `0 < ν`, and `Matrix.spectralNorm (∑ i, A i * A i) ≤ ν`,
`ℙ(λ_max(∑ i, g i • A i) ≥ t) ≤ |κ| * exp(-t² / (2 ν))`. -/
theorem measureReal_lambdaMax_gaussianMatrixSeries_ge_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    {t ν : ℝ} (ht : 0 ≤ t) (hν : 0 < ν)
    (hvar : Matrix.spectralNorm (∑ i : ι, A i * A i) ≤ ν) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g | t ≤ (∑ i : ι, g i • A i).lambdaMax} ≤
      (Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set θ : ℝ := t / ν
  have hθ : 0 ≤ θ := div_nonneg ht hν.le
  let f : (ι → ℝ) → ℝ := fun g ↦ (NormedSpace.exp (θ • ∑ i : ι, g i • A i)).trace
  have hsub : {g : ι → ℝ | t ≤ (∑ i : ι, g i • A i).lambdaMax} ⊆
      {g : ι → ℝ | Real.exp (θ * t) ≤ f g} := fun g hg ↦ by
    set M : Matrix κ κ ℝ := ∑ i : ι, g i • A i
    have hM_symm : M.IsSymm := isSymm_sum_smul hA g
    have hθM : (θ • M).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hM_symm.smul θ)
    obtain ⟨k₀, hk₀⟩ := hθM.exists_eigenvalues_eq_lambdaMax
    change Real.exp (θ * t) ≤ (NormedSpace.exp (θ • M)).trace
    rw [trace_exp_eq_sum_exp_eigenvalues hθM]
    calc Real.exp (θ * t)
        ≤ Real.exp (hθM.eigenvalues k₀) := Real.exp_le_exp.mpr <| by
            rw [hk₀, hM_symm.lambdaMax_smul hθ]; exact mul_le_mul_of_nonneg_left hg hθ
      _ ≤ ∑ k : κ, Real.exp (hθM.eigenvalues k) :=
            single_le_sum (f := fun k ↦ Real.exp (hθM.eigenvalues k))
              (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have hmarkov :
      Real.exp (θ * t) * μ.real {g | t ≤ (∑ i : ι, g i • A i).lambdaMax} ≤
        (Fintype.card κ : ℝ) * Real.exp (θ ^ 2 * ν / 2) :=
    calc Real.exp (θ * t) * μ.real {g | t ≤ (∑ i : ι, g i • A i).lambdaMax}
        ≤ Real.exp (θ * t) * μ.real {g | Real.exp (θ * t) ≤ f g} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le
      _ ≤ ∫ g, f g ∂μ := mul_meas_ge_le_integral_of_nonneg
            (Eventually.of_forall fun g ↦
              trace_exp_nonneg_of_isSymm ((isSymm_sum_smul hA g).smul θ))
            (integrable_trace_exp_gaussianMatrixSeries hA θ) _
      _ ≤ (Fintype.card κ : ℝ) *
            Real.exp (θ ^ 2 * Matrix.spectralNorm (∑ i : ι, A i * A i) / 2) :=
            integral_trace_exp_gaussianMatrixSeries_le hA θ
      _ ≤ (Fintype.card κ : ℝ) * Real.exp (θ ^ 2 * ν / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg θ])) (Nat.cast_nonneg _)
  have hmul :
      Real.exp (θ * t) * μ.real {g | t ≤ (∑ i : ι, g i • A i).lambdaMax} ≤
        Real.exp (θ * t) * ((Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν))) := by
    refine hmarkov.trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [θ]; field_simp [hν.ne']; ring
  exact le_of_mul_le_mul_left hmul (Real.exp_pos _)

/-- **Two-sided symmetric Matrix Gaussian Series tail bound.** For a finite family `A` of real
symmetric `κ × κ` matrices (`[Nonempty κ]`), `0 ≤ t`, `0 < ν`, and
`Matrix.spectralNorm (∑ i, A i * A i) ≤ ν`,
`ℙ(‖∑ i, g i • A i‖₂ ≥ t) ≤ 2 |κ| * exp(-t² / (2 ν))`. -/
theorem measureReal_opNorm_gaussianMatrixSeries_ge_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ i, (A i).IsSymm)
    {t ν : ℝ} (ht : 0 ≤ t) (hν : 0 < ν)
    (hvar : Matrix.spectralNorm (∑ i : ι, A i * A i) ≤ ν) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g | t ≤ Matrix.spectralNorm (∑ i : ι, g i • A i)} ≤
      2 * (Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hsub :
      {g : ι → ℝ | t ≤ Matrix.spectralNorm (∑ i : ι, g i • A i)} ⊆
        {g | t ≤ (∑ i : ι, g i • A i).lambdaMax} ∪
          {g | t ≤ (∑ i : ι, g i • (-A i)).lambdaMax} := fun g hg ↦ by
    dsimp only [Set.mem_ofPred_eq] at hg
    have hsymm : (∑ i : ι, g i • A i).IsSymm := isSymm_sum_smul hA g
    rw [Matrix.spectralNorm_eq_l2OpNorm, hsymm.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hg
    have h1 : t ≤ (∑ i : ι, g i • A i).lambdaMax ∨
        t ≤ (∑ i : ι, g i • (-A i)).lambdaMax := by
      simpa only [smul_neg, Finset.sum_neg_distrib] using hg
    exact h1
  have hvar_neg : Matrix.spectralNorm (∑ i : ι, (-A i) * (-A i)) ≤ ν := by
    simpa only [neg_mul_neg] using hvar
  calc μ.real {g | t ≤ Matrix.spectralNorm (∑ i : ι, g i • A i)}
      ≤ μ.real ({g | t ≤ (∑ i : ι, g i • A i).lambdaMax} ∪
          {g | t ≤ (∑ i : ι, g i • (-A i)).lambdaMax}) := measureReal_mono hsub
    _ ≤ μ.real {g | t ≤ (∑ i : ι, g i • A i).lambdaMax} +
          μ.real {g | t ≤ (∑ i : ι, g i • (-A i)).lambdaMax} := measureReal_union_le _ _
    _ ≤ (Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) +
          (Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := add_le_add
            (measureReal_lambdaMax_gaussianMatrixSeries_ge_le hA ht hν hvar)
            (measureReal_lambdaMax_gaussianMatrixSeries_ge_le (fun i ↦ (hA i).neg) ht hν hvar_neg)
    _ = 2 * (Fintype.card κ : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := by ring

private lemma hermitize_finsetSum {ι d₁ d₂ : Type*} (s : Finset ι)
    (f : ι → Matrix d₁ d₂ ℝ) :
    PaperLib.Matrix.hermitize (∑ i ∈ s, f i) = ∑ i ∈ s, PaperLib.Matrix.hermitize (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [PaperLib.Matrix.hermitize_zero]
  | @insert a s' ha ih => rw [sum_insert ha, sum_insert ha, PaperLib.Matrix.hermitize_add, ih]

private lemma lambdaMax_hermitize_eq_spectralNorm
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    [Nonempty (d₁ ⊕ d₂)] (X : Matrix d₁ d₂ ℝ) :
    (PaperLib.Matrix.hermitize X).lambdaMax = Matrix.spectralNorm X := by
  set H : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := PaperLib.Matrix.hermitize X
  have hH_symm : H.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (PaperLib.Matrix.isHermitian_hermitize X)
  set J : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := PaperLib.Matrix.chiralGrading d₁ d₂ ℝ
  have hJ_herm : Jᴴ = J := (PaperLib.Matrix.isHermitian_chiralGrading d₁ d₂ ℝ).eq
  have hJJ : J * J = 1 := PaperLib.Matrix.chiralGrading_mul_self d₁ d₂ ℝ
  have hJHJ : J * H * J = -H := PaperLib.Matrix.chiralGrading_mul_hermitize_mul_chiralGrading X
  have hle_iff (s : ℝ) : H ≤ s • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) ↔ -H ≤ s • 1 := by
    have hstep (M : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ) (hM : J * M * J = -M)
        (hle : M ≤ s • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ)) : -M ≤ s • 1 := by
      rw [Matrix.le_iff] at hle ⊢
      have hconj := hle.conjTranspose_mul_mul_same J
      rwa [hJ_herm, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hJJ,
        hM] at hconj
    exact ⟨hstep H hJHJ, fun h ↦ by
      simpa only [neg_neg] using
        hstep (-H) (by rw [Matrix.mul_neg, Matrix.neg_mul, hJHJ, neg_neg]) h⟩
  have hlam_eq : (-H).lambdaMax = H.lambdaMax := le_antisymm
    (by rw [hH_symm.neg.lambdaMax_le_iff_le_smul_one, ← hle_iff,
      ← hH_symm.lambdaMax_le_iff_le_smul_one])
    (by rw [hH_symm.lambdaMax_le_iff_le_smul_one, hle_iff,
      ← hH_symm.neg.lambdaMax_le_iff_le_smul_one])
  calc H.lambdaMax = max H.lambdaMax (-H).lambdaMax := by rw [hlam_eq, max_self]
    _ = ‖H‖ := hH_symm.l2_opNorm_eq_max_lambdaMax.symm
    _ = ‖X‖ := PaperLib.Matrix.l2_opNorm_hermitize X
    _ = Matrix.spectralNorm X := (Matrix.spectralNorm_eq_l2OpNorm X).symm

private lemma spectralNorm_fromBlocks_diag_le
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (P : Matrix d₁ d₁ ℝ) (Q : Matrix d₂ d₂ ℝ) :
    Matrix.spectralNorm (Matrix.fromBlocks P 0 0 Q) ≤
      max (Matrix.spectralNorm P) (Matrix.spectralNorm Q) := by
  set M : ℝ := max (Matrix.spectralNorm P) (Matrix.spectralNorm Q)
  have hM : 0 ≤ M := le_trans (Matrix.spectralNorm_nonneg P) (le_max_left _ _)
  refine (Matrix.spectralNorm_le_iff hM).mpr fun w ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg w))).mp ?_
  have hnorm_sum (z : EuclideanSpace ℝ (d₁ ⊕ d₂)) :
      ‖z‖ ^ 2 =
        ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inl)‖ ^ 2 + ‖WithLp.toLp 2 (z.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  let u : EuclideanSpace ℝ d₁ := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let v : EuclideanSpace ℝ d₂ := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have happly : ((Matrix.fromBlocks P 0 0 Q).toEuclideanLin w).ofLp =
      Sum.elim (P *ᵥ u.ofLp) (Q *ᵥ v.ofLp) := by
    simp [u, v, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]
  have hu : ‖P.toEuclideanLin u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.norm_toEuclideanLin_le_spectralNorm P u).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))) 2
  have hv : ‖Q.toEuclideanLin v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.norm_toEuclideanLin_le_spectralNorm Q v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))) 2
  calc ‖(Matrix.fromBlocks P 0 0 Q).toEuclideanLin w‖ ^ 2
      = ‖P.toEuclideanLin u‖ ^ 2 + ‖Q.toEuclideanLin v‖ ^ 2 := by
          rw [hnorm_sum, happly]; simp [Matrix.toLpLin_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    _ ≤ M ^ 2 * ‖u‖ ^ 2 + M ^ 2 * ‖v‖ ^ 2 := add_le_add hu hv
    _ = (M * ‖w‖) ^ 2 := by rw [← mul_add, ← hnorm_sum w, mul_pow]

/-- **Rectangular Matrix Gaussian Series tail bound.** For a finite family `B` of real
`d₁ × d₂` matrices with `[Nonempty (d₁ ⊕ d₂)]`, `0 ≤ t`, `0 < ν`,
`Matrix.spectralNorm (∑ i, B i * (B i)ᵀ) ≤ ν`, and `Matrix.spectralNorm (∑ i, (B i)ᵀ * B i) ≤ ν`,
`ℙ(‖∑ i, g i • B i‖₂ ≥ t) ≤ (|d₁| + |d₂|) * exp(-t² / (2 ν))`. -/
theorem measureReal_opNorm_rectGaussianMatrixSeries_ge_le
    {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    [Nonempty (d₁ ⊕ d₂)] {B : ι → Matrix d₁ d₂ ℝ}
    {t ν : ℝ} (ht : 0 ≤ t) (hν : 0 < ν)
    (hvar₁ : Matrix.spectralNorm (∑ i : ι, B i * (B i)ᵀ) ≤ ν)
    (hvar₂ : Matrix.spectralNorm (∑ i : ι, (B i)ᵀ * B i) ≤ ν) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {g | t ≤ Matrix.spectralNorm (∑ i : ι, g i • B i)} ≤
      ((Fintype.card d₁ + Fintype.card d₂ : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := by
  let A : ι → Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := fun i ↦ PaperLib.Matrix.hermitize (B i)
  have hA : ∀ i, (A i).IsSymm := fun i ↦
    Matrix.isHermitian_iff_isSymm.mp (PaperLib.Matrix.isHermitian_hermitize (B i))
  have hsum_A (g : ι → ℝ) :
      ∑ i : ι, g i • A i = PaperLib.Matrix.hermitize (∑ i : ι, g i • B i) := by
    rw [hermitize_finsetSum]
    exact sum_congr rfl fun i _ ↦ (PaperLib.Matrix.hermitize_real_smul (g i) (B i)).symm
  have hsq : ∑ i : ι, A i * A i =
      Matrix.fromBlocks (∑ i : ι, B i * (B i)ᵀ) 0 0 (∑ i : ι, (B i)ᵀ * B i) := by
    have hterm (i : ι) : A i * A i = Matrix.fromBlocks (B i * (B i)ᵀ) 0 0 ((B i)ᵀ * B i) := by
      rw [← sq, show A i = PaperLib.Matrix.hermitize (B i) from rfl,
        PaperLib.Matrix.hermitize_sq]
      rfl
    simp_rw [hterm]
    ext (r | r) (c | c) <;> simp [Matrix.sum_apply]
  have hvar : Matrix.spectralNorm (∑ i : ι, A i * A i) ≤ ν :=
    hsq ▸ (spectralNorm_fromBlocks_diag_le _ _).trans (max_le hvar₁ hvar₂)
  have hset : {g : ι → ℝ | t ≤ Matrix.spectralNorm (∑ i : ι, g i • B i)} =
      {g : ι → ℝ | t ≤ (∑ i : ι, g i • A i).lambdaMax} := by
    ext g; simp only [Set.mem_ofPred_eq, hsum_A g, lambdaMax_hermitize_eq_spectralNorm]
  rw [hset]
  simpa only [Fintype.card_sum] using
    measureReal_lambdaMax_gaussianMatrixSeries_ge_le hA ht hν hvar

end TailBounds

/-! ### 4. Specialization to i.i.d. Gaussian Random Matrices -/

section ScaledGaussianMatrix

private lemma measurableSet_spectralNorm_gt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (t : ℝ) : MeasurableSet {S : Matrix m n ℝ | t < Matrix.spectralNorm S} := by
  have heq : (fun S : Matrix m n ℝ ↦ Matrix.spectralNorm S) = fun S ↦ ‖S‖ :=
    funext Matrix.spectralNorm_eq_l2OpNorm
  refine measurableSet_lt measurable_const ?_
  change Measurable fun S : Matrix m n ℝ ↦ Matrix.spectralNorm S
  rw [heq]; exact continuous_norm.measurable

private lemma sum_smul_single_eq_smul_of {m n : ℕ} (σ : ℝ) (g : Fin m × Fin n → ℝ) :
    ∑ p : Fin m × Fin n, g p • (σ • Matrix.single p.1 p.2 (1 : ℝ)) =
      σ • Matrix.of fun i j ↦ g (i, j) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ sum_eq_zero fun _ _ ↦ by simp [hai])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [mul_comm]

private lemma sum_single_mul_transpose_eq {m n : ℕ} (σ : ℝ) :
    ∑ p : Fin m × Fin n,
        (σ • Matrix.single p.1 p.2 (1 : ℝ)) * (σ • Matrix.single p.1 p.2 (1 : ℝ))ᵀ =
      ((n : ℝ) * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext r r'
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp only [Matrix.transpose_smul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hrr : r = r'
  · subst hrr; simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single r (fun i _ hir ↦ sum_eq_zero fun _ _ ↦ by simp [hir])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    have hinner (j : Fin n) :
        ∑ k : Fin n, (σ * if True ∧ j = k then 1 else 0) * (σ * if True ∧ j = k then 1 else 0) =
          σ * σ := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    simp_rw [hinner]; simp [sq]
  · simp only [hrr, ↓reduceIte, mul_zero]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun k _ ↦ ?_
    by_cases hir : i = r
    · subst hir; simp [hrr]
    · simp [hir]

private lemma sum_transpose_mul_single_eq {m n : ℕ} (σ : ℝ) :
    ∑ p : Fin m × Fin n,
        (σ • Matrix.single p.1 p.2 (1 : ℝ))ᵀ * (σ • Matrix.single p.1 p.2 (1 : ℝ)) =
      ((m : ℝ) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← sum_single_mul_transpose_eq (m := n) (n := m) σ,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ext a b
  simp [Matrix.single_apply, Matrix.mul_apply, and_comm]

/-- **Spectral-norm tail bound for i.i.d. scaled Gaussian rectangular matrices.** For `1 ≤ m`,
`1 ≤ n`, any `σ : ℝ`, and `0 ≤ t`,
`(scaledGaussianMatrix m n σ).real {S | t < Matrix.spectralNorm S} ≤
  (m + n) * exp(-t² / (2 * max(m, n) * σ²))`. -/
theorem measureReal_spectralNorm_scaledGaussianMatrix_gt_le
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.scaledGaussianMatrix m n σ).real
        {S | t < Matrix.spectralNorm S} ≤
      ((m + n : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * (max m n : ℝ) * σ ^ 2)) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [TauCeti.Probability.scaledGaussianMatrix_zero]
    have hnot : (0 : Matrix (Fin m) (Fin n) ℝ) ∉ {S | t < Matrix.spectralNorm S} := by
      simp only [Set.mem_ofPred_eq, Matrix.spectralNorm_zero, not_lt]; exact ht
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_spectralNorm_gt t),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    positivity
  · have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
    set μ : Measure (Fin m × Fin n → ℝ) := Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1
    set ν : ℝ := (max m n : ℝ) * σ ^ 2
    have hmax_pos : (0 : ℝ) < (max m n : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mp (le_trans hm (le_max_left m n)))
    have hν : 0 < ν := mul_pos hmax_pos (sq_pos_of_ne_zero hσ)
    let B : Fin m × Fin n → Matrix (Fin m) (Fin n) ℝ := fun p ↦ σ • Matrix.single p.1 p.2 1
    have hvar₁ : Matrix.spectralNorm (∑ p : Fin m × Fin n, B p * (B p)ᵀ) ≤ ν := by
      rw [show (∑ p : Fin m × Fin n, B p * (B p)ᵀ) =
            ((n : ℝ) * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) from sum_single_mul_transpose_eq σ,
        Matrix.spectralNorm_smul, abs_of_nonneg (by positivity), Matrix.spectralNorm_eq_l2OpNorm]
      refine ((mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)).trans_eq
        (mul_one _)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ))
      rw [← Nat.cast_max]; exact Nat.cast_le.mpr (le_max_right m n)
    have hvar₂ : Matrix.spectralNorm (∑ p : Fin m × Fin n, (B p)ᵀ * B p) ≤ ν := by
      rw [show (∑ p : Fin m × Fin n, (B p)ᵀ * B p) =
            ((m : ℝ) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from sum_transpose_mul_single_eq σ,
        Matrix.spectralNorm_smul, abs_of_nonneg (by positivity), Matrix.spectralNorm_eq_l2OpNorm]
      refine ((mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)).trans_eq
        (mul_one _)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ))
      rw [← Nat.cast_max]; exact Nat.cast_le.mpr (le_max_left m n)
    have hmp_of :
        MeasurePreserving (fun g : Fin m × Fin n → ℝ ↦ σ • Matrix.of fun i j ↦ g (i, j))
          μ (TauCeti.Probability.scaledGaussianMatrix m n σ) := by
      rw [TauCeti.Probability.scaledGaussianMatrix_def]
      exact (⟨(continuous_const_smul σ).measurable, rfl⟩ : MeasurePreserving _ _ _).comp
        (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m n)
    have hpre :
        (TauCeti.Probability.scaledGaussianMatrix m n σ).real {S | t < Matrix.spectralNorm S} =
          μ.real {g | t < Matrix.spectralNorm (∑ p : Fin m × Fin n, g p • B p)} := by
      rw [← hmp_of.measureReal_preimage (measurableSet_spectralNorm_gt t).nullMeasurableSet]
      congr 1; ext g; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, sum_smul_single_eq_smul_of]
    have htail := measureReal_opNorm_rectGaussianMatrixSeries_ge_le (B := B) ht hν hvar₁ hvar₂
    simp only [Fintype.card_fin] at htail
    calc (TauCeti.Probability.scaledGaussianMatrix m n σ).real {S | t < Matrix.spectralNorm S}
        = μ.real {g | t < Matrix.spectralNorm (∑ p : Fin m × Fin n, g p • B p)} := hpre
      _ ≤ μ.real {g | t ≤ Matrix.spectralNorm (∑ p : Fin m × Fin n, g p • B p)} :=
            measureReal_mono fun _ hg ↦ le_of_lt (show t < _ from hg)
      _ ≤ ((m + n : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * ν)) := htail
      _ = ((m + n : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * (max m n : ℝ) * σ ^ 2)) := by
            simp only [ν, mul_assoc]

/-- **Spectral-norm tail bound for i.i.d. scaled square Gaussian matrices.** For `1 ≤ d`,
any `σ : ℝ`, and `0 ≤ t`,
`(scaledGaussianMatrix d d σ).real {S | t < Matrix.spectralNorm S} ≤
  2 * d * exp(-t² / (2 * d * σ²))`. -/
theorem measureReal_spectralNorm_scaledGaussianMatrix_square_gt_le
    {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.scaledGaussianMatrix d d σ).real
        {S | t < Matrix.spectralNorm S} ≤
      2 * (d : ℝ) * Real.exp (- t ^ 2 / (2 * (d : ℝ) * σ ^ 2)) := by
  simpa only [max_self, Nat.cast_add, two_mul] using
    measureReal_spectralNorm_scaledGaussianMatrix_gt_le hd hd σ ht

/-- **Product-measure formulation of the i.i.d. Gaussian matrix tail bound.** For `1 ≤ m`,
`1 ≤ n`, entry variance `v : ℝ≥0`, and `0 ≤ t`,
`(Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v).real
  {x | t < Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))} ≤
  (m + n) * exp(-t² / (2 * max(m, n) * v))`. -/
theorem measureReal_spectralNorm_pi_gaussianReal_gt_le
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v).real
        {x | t < Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))} ≤
      ((m + n : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * (max m n : ℝ) * (v : ℝ))) := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hcoord :
      MeasurePreserving (fun r : ℝ ↦ σ * r) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨measurable_const_mul σ, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [hσ_sq]
  have hpi :
      MeasurePreserving (fun g : Fin m × Fin n → ℝ ↦ fun p ↦ σ * g p)
        (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v) :=
    measurePreserving_pi _ _ fun _ ↦ hcoord
  have hof_meas : Measurable (fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) := by
    fun_prop
  have hmap_eq :
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v).map
          (fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)) =
        TauCeti.Probability.scaledGaussianMatrix m n σ := by
    rw [← hpi.map_eq, Measure.map_map hof_meas hpi.measurable,
      TauCeti.Probability.scaledGaussianMatrix_def,
      ← (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m n).map_eq,
      Measure.map_map (continuous_const_smul σ).measurable hof_meas]
    congr 1
  have hmp :
      MeasurePreserving (fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j))
        (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v)
        (TauCeti.Probability.scaledGaussianMatrix m n σ) := ⟨hof_meas, hmap_eq⟩
  rw [show {x : Fin m × Fin n → ℝ | t < Matrix.spectralNorm (Matrix.of fun i j ↦ x (i, j))} =
        (fun x ↦ Matrix.of fun i j ↦ x (i, j)) ⁻¹' {S | t < Matrix.spectralNorm S} from rfl,
    hmp.measureReal_preimage (measurableSet_spectralNorm_gt t).nullMeasurableSet, ← hσ_sq]
  exact measureReal_spectralNorm_scaledGaussianMatrix_gt_le hm hn σ ht

end ScaledGaussianMatrix

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **One-dimensional sharpness witness:** for `d = 1` and `A _ = (1 : Matrix (Fin 1) (Fin 1) ℝ)`,
Tropp's Matrix Gaussian Series Laplace transform inequality holds with exact equality for every
`θ : ℝ`. -/
theorem gaussianMatrixTail_witness_fin_one (θ : ℝ) :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∫ g : Fin 1 → ℝ, (NormedSpace.exp (θ • ∑ i : Fin 1, g i • A i)).trace
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) =
      (Fintype.card (Fin 1) : ℝ) *
        Real.exp (θ ^ 2 * Matrix.spectralNorm (∑ i : Fin 1, A i * A i) / 2) := by
  intro A
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    refine le_antisymm (by rw [Matrix.spectralNorm_eq_l2OpNorm]; exact Matrix.l2_opNorm_one_le) ?_
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) e
    have hnorm : ‖e‖ = 1 := by simp [e, PiLp.norm_eq_of_L2]
    have hlin : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e = e := by ext i; simp [e]
    rw [hlin, hnorm, mul_one] at h; exact h
  have hsum_sq : ∑ i : Fin 1, A i * A i = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [A]
  rw [hsum_sq, h1, Fintype.card_fin, Nat.cast_one, one_mul, mul_one]
  have hpt (g : Fin 1 → ℝ) :
      (NormedSpace.exp (θ • ∑ i : Fin 1, g i • A i)).trace = Real.exp (θ * g 0) := by
    have hdiag : θ • ∑ i : Fin 1, g i • A i = Matrix.diagonal (fun _ : Fin 1 ↦ θ * g 0) := by
      ext i j; fin_cases i; fin_cases j; simp [A]
    rw [hdiag, exp_diagonal_real, Matrix.trace_diagonal]; simp
  simp_rw [hpt]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hsm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (θ * x)) (gaussianReal 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsm)
  rw [hmp.map_eq] at hmap
  exact hmap.symm.trans (TauCeti.Probability.gaussian_exp_integral θ)

/-- **Two-dimensional non-commuting non-vacuity witness:** the Pauli matrices `σ_z` and `σ_x` on
`Fin 2` are real symmetric, do not commute, satisfy `σ_z² + σ_x² = 2 • 1` with spectral norm `2`,
and obey the concrete Gaussian matrix tail bound `ℙ(‖g₀ σ_z + g₁ σ_x‖₂ ≥ 2) ≤ 4 exp(-1)`. -/
theorem gaussianMatrixTail_witness_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i ↦ if i = 0 then !![1, 0; 0, -1] else !![0, 1; 1, 0]
    A 0 * A 1 ≠ A 1 * A 0 ∧
      (∀ i, (A i).IsSymm) ∧
      Matrix.spectralNorm (∑ i : Fin 2, A i * A i) = 2 ∧
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
          {g | (2 : ℝ) ≤ Matrix.spectralNorm (∑ i : Fin 2, g i • A i)} ≤
        4 * Real.exp (-1) := by
  intro A
  have hnc : A 0 * A 1 ≠ A 1 * A 0 := by
    intro h; have h01 := congrFun (congrFun h 0) 1
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hsymm : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp [A])
  have hsum_sq : ∑ i : Fin 2, A i * A i = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A, Fin.sum_univ_two] <;> norm_num
  have h1 : Matrix.spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    refine le_antisymm (by rw [Matrix.spectralNorm_eq_l2OpNorm]; exact Matrix.l2_opNorm_one_le) ?_
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h := Matrix.norm_toEuclideanLin_le_spectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) e
    have hnorm : ‖e‖ = 1 := by simp [e, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hlin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e = e := by
      ext i; fin_cases i <;> simp [e]
    rw [hlin, hnorm, mul_one] at h; exact h
  have hnorm_sq : Matrix.spectralNorm (∑ i : Fin 2, A i * A i) = 2 := by
    rw [hsum_sq, Matrix.spectralNorm_smul, h1]; norm_num
  have htail := measureReal_opNorm_gaussianMatrixSeries_ge_le hsymm
    (t := 2) (ν := 2) (by norm_num) (by norm_num) hnorm_sq.le
  refine ⟨hnc, hsymm, hnorm_sq, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    htail.trans_eq (by congr 1 <;> norm_num)

/-- **Degenerate scale boundary check (`σ = 0`):** for `1 ≤ m`, `1 ≤ n`, and `0 ≤ t`,
`scaledGaussianMatrix m n 0` assigns measure `0` to `{S | t < Matrix.spectralNorm S}` while the
tail upper bound remains strictly positive. -/
theorem scaledGaussianMatrix_tail_zero_scale
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.scaledGaussianMatrix m n 0).real
        {S | t < Matrix.spectralNorm S} = 0 ∧
      0 < ((m + n : ℕ) : ℝ) * Real.exp (- t ^ 2 / (2 * (max m n : ℝ) * (0 : ℝ) ^ 2)) := by
  have hnot : (0 : Matrix (Fin m) (Fin n) ℝ) ∉ {S | t < Matrix.spectralNorm S} := by
    simp only [Set.mem_ofPred_eq, Matrix.spectralNorm_zero, not_lt]; exact ht
  refine ⟨?_, mul_pos (by exact_mod_cast (by omega : 0 < m + n)) (Real.exp_pos _)⟩
  rw [TauCeti.Probability.scaledGaussianMatrix_zero, Measure.real,
    Measure.dirac_apply' _ (measurableSet_spectralNorm_gt t),
    Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

end Witnesses

end ProbabilityTheory
