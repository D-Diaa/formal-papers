module

public import PaperLib.InformationTheory.MutualInformation.TotalCorrelation.Basic
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Gaussian Total Correlation and Conditional Total Correlation

Closed-form log-determinant formulas for the total correlation and conditional total correlation
of nondegenerate multivariate Gaussian laws $\mathcal{N}(m, \Sigma)$, together with correlation
determinant identities and log-determinant concavity tangent inequalities for positive-definite
matrices.

## Main declarations

* `PaperLib.Matrix.det_covToCorr`, `PaperLib.Matrix.neg_half_log_det_covToCorr`: determinant and
  log-determinant identities for the correlation matrix `Matrix.covToCorr S`.
* `PaperLib.Matrix.PosDef.log_det_le_trace_sub_card`,
  `PaperLib.Matrix.PosDef.log_det_sub_le_trace_inv_mul_sub`,
  `PaperLib.Matrix.PosSemidef.det_one_add`,
  `PaperLib.Matrix.PosSemidef.zero_le_log_det_one_add_le_trace`:
  log-determinant concavity tangent and eigenvalue product identities.
* `PaperLib.InformationTheory.integrable_quad_form_of_memLp`,
  `PaperLib.InformationTheory.integral_quad_form_sub_of_memLp`: integrability and expectation of
  shifted Hermitian quadratic forms.
* `PaperLib.InformationTheory.multiInfo_multivariateGaussian_ne_top`,
  `PaperLib.InformationTheory.toReal_multiInfo_multivariateGaussian`,
  `PaperLib.InformationTheory.toReal_multiInfo_multivariateGaussian_eq_neg_half_log_det_covToCorr`:
  closed-form total correlation of $\mathcal{N}(m, \Sigma)$ ($\Sigma \succ 0$).
* `PaperLib.InformationTheory.condMultiInfoRV_sumEquivProd_multivariateGaussian_ne_top`,
  `PaperLib.InformationTheory.toReal_condMultiInfoRV_sumEquivProd_multivariateGaussian`:
  closed-form conditional total correlation of jointly Gaussian blocks via the Schur complement.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-- Determinant identity `det (covToCorr S) = (∏ i, S i i)⁻¹ * det S` when `∀ i, 0 ≤ S i i`. -/
theorem det_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hdiag : ∀ i, 0 ≤ S i i) :
    (covToCorr S).det = (∏ i, S i i)⁻¹ * S.det := by
  rw [covToCorr_def, varDiagInvSqrt_def, det_mul, det_mul, det_diagonal]
  have hprod : (∏ i, (Real.sqrt (S i i))⁻¹) * (∏ i, (Real.sqrt (S i i))⁻¹) =
      (∏ i, S i i)⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv, Real.mul_self_sqrt (hdiag i)]
  calc
    (∏ i, (Real.sqrt (S i i))⁻¹) * S.det * (∏ i, (Real.sqrt (S i i))⁻¹) =
        ((∏ i, (Real.sqrt (S i i))⁻¹) * (∏ i, (Real.sqrt (S i i))⁻¹)) * S.det := by ring
    _ = (∏ i, S i i)⁻¹ * S.det := by rw [hprod]

/-- Log-determinant identity
`-(1/2) * log det (covToCorr S) = (1/2) * (∑ i, log (S ii) - log det S)`
for positive definite `S`. -/
theorem neg_half_log_det_covToCorr {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    -(1 / 2 : ℝ) * Real.log (covToCorr S).det =
      (1 / 2 : ℝ) * (∑ i, Real.log (S i i) - Real.log S.det) := by
  have hprod_pos : 0 < ∏ i, S i i := Finset.prod_pos fun i _ ↦ hS.diag_pos
  rw [det_covToCorr (fun i ↦ hS.diag_pos.le),
    Real.log_mul (inv_pos.2 hprod_pos).ne' hS.det_pos.ne',
    Real.log_inv, Real.log_prod (fun i _ ↦ hS.diag_pos.ne')]
  ring

/-- Log-determinant upper bound `log det M ≤ tr M - |m|` for positive definite `M`. -/
theorem PosDef.log_det_le_trace_sub_card {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace - Fintype.card m := by
  have heig : ∀ i, 0 < hM.isHermitian.eigenvalues i := fun i ↦ by
    simpa using hM.eigenvalues_pos i
  rw [hM.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ ↦ (heig i).ne'), hM.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc
    ∑ i, Real.log (hM.isHermitian.eigenvalues i) ≤
        ∑ i, (hM.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (heig i)
    _ = ∑ i, hM.isHermitian.eigenvalues i - Fintype.card m := by
      simp [Finset.sum_sub_distrib]

/-- Concavity tangent inequality `log det B - log det A ≤ tr(A⁻¹ (B - A))` for positive definite
matrices `A` and `B`. -/
theorem PosDef.log_det_sub_le_trace_inv_mul_sub {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * (B - A)).trace := by
  let R : Matrix m m ℝ := (CFC.sqrt A)⁻¹
  have hR_unit : IsUnit R :=
    isUnit_nonsing_inv_iff.2 (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hR_herm : Rᴴ = R := by
    rw [conjTranspose_nonsing_inv, (LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hRR : R * R = A⁻¹ := by
    have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    rw [← Matrix.mul_inv_rev, hsq]
  let M : Matrix m m ℝ := R * B * R
  have hM : M.PosDef := by
    have h1 : (R * B * Rᴴ).PosDef :=
      hB.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hR_unit)
    rwa [hR_herm] at h1
  have hM_det : Real.log M.det = Real.log B.det - Real.log A.det := by
    have hdet_eq : M.det = B.det * A.det⁻¹ := by
      calc
        M.det = R.det * B.det * R.det := by simp [M, det_mul]
        _ = B.det * (R * R).det := by rw [det_mul]; ring
        _ = B.det * A⁻¹.det := by rw [hRR]
        _ = B.det * A.det⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv]
    rw [hdet_eq, Real.log_mul hB.det_pos.ne' (inv_pos.2 hA.det_pos).ne', Real.log_inv,
      sub_eq_add_neg]
  have hM_tr : M.trace - Fintype.card m = (A⁻¹ * (B - A)).trace := by
    have htr1 : M.trace = (A⁻¹ * B).trace := by
      calc
        M.trace = (R * B * R).trace := rfl
        _ = (R * R * B).trace := trace_mul_cycle R B R
        _ = (A⁻¹ * B).trace := by rw [hRR]
    have htr2 : (A⁻¹ * A).trace = Fintype.card m := by
      let _ := hA.isUnit.invertible
      rw [Matrix.inv_mul_of_invertible, trace_one]
    rw [htr1, ← htr2, ← trace_sub, Matrix.mul_sub]
  linarith [PosDef.log_det_le_trace_sub_card hM]

/-- Determinant of `1 + M` for a real positive-semidefinite matrix `M` as the product of
`1 + λᵢ(M)` over sorted eigenvalues. -/
theorem PosSemidef.det_one_add {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) :
    (1 + M).det = ∏ i : Fin (Fintype.card m), (1 + hM.isHermitian.eigenvalues₀ i) := by
  let U : Matrix.unitaryGroup m ℝ := star hM.isHermitian.eigenvectorUnitary
  let c := Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U
  have hadd : c (1 + M) = 1 + diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
    rw [map_add, map_one]
    exact congrArg (1 + ·) hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag : (1 + diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) : Matrix m m ℝ) =
      diagonal (fun i ↦ 1 + hM.isHermitian.eigenvalues i) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq]
    split_ifs <;> simp
  have hdet_conj : (c (1 + M)).det = (1 + M).det := by
    simp only [c, Unitary.conjStarAlgAut_apply, det_mul]
    calc
      (U : Matrix m m ℝ).det * (1 + M).det * (star U : Matrix m m ℝ).det =
          ((U : Matrix m m ℝ) * (star U : Matrix m m ℝ)).det * (1 + M).det := by
        rw [det_mul]; ring
      _ = (1 + M).det := by
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self, det_one, one_mul]
  rw [← hdet_conj, hadd, hdiag, det_diagonal]
  symm
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))) _ _
    fun i ↦ by rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]

/-- Nonnegativity and trace upper bound `0 ≤ log det (1 + M) ≤ tr M` for positive semidefinite
matrices `M`. -/
theorem PosSemidef.zero_le_log_det_one_add_le_trace {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) :
    0 ≤ Real.log (1 + M).det ∧ Real.log (1 + M).det ≤ M.trace := by
  have h1M : (1 + M).PosDef := PosDef.one.add_posSemidef hM
  constructor
  · have hdet : 1 ≤ (1 + M).det := by
      rw [PosSemidef.det_one_add hM]
      exact Finset.prod_induction (p := fun x : ℝ ↦ 1 ≤ x)
        (fun i ↦ 1 + hM.isHermitian.eigenvalues₀ i)
        (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun i _ ↦ by linarith [hM.eigenvalues₀_nonneg i])
    exact Real.log_nonneg hdet
  · have h := PosDef.log_det_le_trace_sub_card h1M
    have htr : (1 + M).trace = Fintype.card m + M.trace := by
      rw [trace_add, trace_one]
    linarith

end PaperLib.Matrix

namespace PaperLib.InformationTheory

open _root_.InformationTheory PaperLib.Matrix

section GaussianKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrability of a quadratic form `x ↦ ⟪B(x - c), x - c⟫` under a probability measure with
finite second moment. -/
theorem integrable_quad_form_of_memLp {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (B : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪B.toEuclideanLin (x - c), x - c⟫) μ := by
  simpa only [real_inner_comm] using
    integrable_inner_toEuclideanLin_sub_of_memLp_two hμ B c

/-- Expectation of a shifted Hermitian quadratic form `x ↦ ⟪B(x - c), x - c⟫` under a
probability measure with finite second moment. -/
theorem integral_quad_form_sub_of_memLp {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪B.toEuclideanLin (x - c), x - c⟫ ∂μ =
      (B * covMatrix μ).trace + ⟪B.toEuclideanLin (∫ y, y ∂μ - c), ∫ y, y ∂μ - c⟫ := by
  have hcomm : (fun x : EuclideanSpace ℝ ι ↦ ⟪B.toEuclideanLin (x - c), x - c⟫) =
      fun x ↦ ⟪x - c, B.toEuclideanLin (x - c)⟫ := funext fun x ↦ real_inner_comm _ _
  rw [hcomm, integral_inner_toEuclideanLin_sub_eq_trace_add hμ hB c,
    real_inner_comm (∫ y, y ∂μ - c)]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h1 := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h1

private lemma pi_gaussianReal_eq_map_diagonal (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Measure.pi fun i : ι ↦ gaussianReal (m i) ⟨S i i, hS.diag_pos.le⟩) =
      (multivariateGaussian m (Matrix.diagonal (fun i ↦ S i i))).map WithLp.ofLp := by
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (S i i))
  have hD_cov : D * (1 : Matrix ι ι ℝ) * Dᵀ = Matrix.diagonal (fun i ↦ S i i) := by
    rw [Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · exact Real.mul_self_sqrt hS.diag_pos.le
    · rfl
  have hgauss : multivariateGaussian m (Matrix.diagonal (fun i ↦ S i i)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun x ↦ D.toEuclideanLin x + m) := by
    rw [map_affine_multivariateGaussian 0 Matrix.PosSemidef.one D m, map_zero, zero_add, hD_cov]
  rw [hgauss, multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hmeas : ∀ i : ι, AEMeasurable (fun t : ℝ ↦ Real.sqrt (S i i) * t + m i)
      (gaussianReal 0 1) := fun _ ↦ by fun_prop
  have hpi : (Measure.pi fun i : ι ↦ gaussianReal (m i) ⟨S i i, hS.diag_pos.le⟩) =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun x : ι → ℝ ↦ fun i : ι ↦ Real.sqrt (S i i) * x i + m i) := by
    rw [Measure.pi_map_pi hmeas]
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    have hcomp : (fun t : ℝ ↦ Real.sqrt (S i i) * t + m i) =
        (fun t : ℝ ↦ t + m i) ∘ (fun t : ℝ ↦ Real.sqrt (S i i) * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    refine NNReal.coe_injective ?_
    change S i i = Real.sqrt (S i i) ^ 2 * 1
    rw [mul_one, Real.sq_sqrt hS.diag_pos.le]
  rw [hpi]
  refine congrArg (fun f ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map f) (funext fun x ↦ ?_)
  ext i
  simp [D, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private lemma map_eval_ofLp_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) :
    ((multivariateGaussian m S).map WithLp.ofLp).map (Function.eval i) =
      gaussianReal (m i) ⟨S i i, hS.diag_pos.le⟩ := by
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  have hfun : (Function.eval i ∘ WithLp.ofLp : EuclideanSpace ℝ ι → ℝ) =
      fun x ↦ ⟪EuclideanSpace.single i 1, x⟫ := by
    funext x
    simp [EuclideanSpace.inner_single_left]
  rw [hfun, map_inner_multivariateGaussian m (EuclideanSpace.single i 1) hS.posSemidef]
  have hq : ⟪EuclideanSpace.single i (1 : ℝ),
      S.toEuclideanLin (EuclideanSpace.single i 1)⟫ = S i i := by
    simp [EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]
  congr 1
  · simp [EuclideanSpace.inner_single_left]
  · refine NNReal.coe_injective ?_
    rw [hq]
    exact Real.coe_toNNReal (S i i) hS.diag_pos.le

/-- Total correlation (multi-information) of a nondegenerate multivariate Gaussian law is
finite. -/
theorem multiInfo_multivariateGaussian_ne_top (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multiInfo ((multivariateGaussian m S).map WithLp.ofLp) ≠ ∞ := by
  let V : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ S i i)
  have hV : V.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ hS.diag_pos
  rw [multiInfo_def]
  simp_rw [map_eval_ofLp_multivariateGaussian m hS]
  rw [pi_gaussianReal_eq_map_diagonal m hS]
  have heq := klDiv_map_measurableEquiv (multivariateGaussian m S)
    (multivariateGaussian m V) (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  change klDiv ((multivariateGaussian m S).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm)
    ((multivariateGaussian m V).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm) ≠ ∞
  rw [heq]
  exact klDiv_multivariateGaussian_ne_top hS hV

/-- Closed-form total correlation of a nondegenerate multivariate Gaussian law:
$$(I_{\mathrm{tot}}(\mathcal{N}(m, S)))_{\mathbb{R}} =
  \frac{1}{2}\Bigl(\sum_{i \in \iota} \log S_{ii} - \log\det S\Bigr).$$ -/
theorem toReal_multiInfo_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multiInfo ((multivariateGaussian m S).map WithLp.ofLp)).toReal =
      (1 / 2 : ℝ) * (∑ i, Real.log (S i i) - Real.log S.det) := by
  let V : Matrix ι ι ℝ := Matrix.diagonal (fun i ↦ S i i)
  have hV : V.PosDef := Matrix.posDef_diagonal_iff.2 fun i ↦ hS.diag_pos
  rw [multiInfo_def]
  simp_rw [map_eval_ofLp_multivariateGaussian m hS]
  rw [pi_gaussianReal_eq_map_diagonal m hS]
  have heq := klDiv_map_measurableEquiv (multivariateGaussian m S)
    (multivariateGaussian m V) (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  change (klDiv ((multivariateGaussian m S).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm)
    ((multivariateGaussian m V).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)).symm)).toReal = _
  rw [heq, toReal_klDiv_multivariateGaussian m m hS hV,
    Real.log_div hV.det_pos.ne' hS.det_pos.ne']
  have hV_det : Real.log V.det = ∑ i, Real.log (S i i) := by
    rw [Matrix.det_diagonal, Real.log_prod (fun i _ ↦ hS.diag_pos.ne')]
  have hVinv : V⁻¹ = Matrix.diagonal (fun i ↦ (S i i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ hS.diag_pos.ne'
    · rfl
  have hV_tr : (V⁻¹ * S).trace = Fintype.card ι := by
    rw [hVinv, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, inv_mul_cancel₀ hS.diag_pos.ne',
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hV_det, hV_tr]
  simp only [sub_self, map_zero, inner_zero_right, add_zero]
  ring

/-- Closed-form total correlation of a nondegenerate multivariate Gaussian law in terms of its
correlation matrix $R = \mathrm{covToCorr}(S)$:
$$(I_{\mathrm{tot}}(\mathcal{N}(m, S)))_{\mathbb{R}} =
  -\frac{1}{2}\log\det \mathrm{covToCorr}(S).$$ -/
theorem toReal_multiInfo_multivariateGaussian_eq_neg_half_log_det_covToCorr
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (multiInfo ((multivariateGaussian m S).map WithLp.ofLp)).toReal =
      -(1 / 2 : ℝ) * Real.log (Matrix.covToCorr S).det := by
  rw [toReal_multiInfo_multivariateGaussian m hS, PaperLib.Matrix.neg_half_log_det_covToCorr hS]

/-- Conditional total correlation of jointly Gaussian coordinate blocks
$(Y, W) \sim \mathcal{N}(m, S)$ is finite when $S \succ 0$. -/
theorem condMultiInfoRV_sumEquivProd_multivariateGaussian_ne_top {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (hS : S.PosDef) :
    condMultiInfoRV (fun (i : ι) (ω : Ω) ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P ≠ ∞ := by
  let Y₁ : Ω → EuclideanSpace ℝ ι := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  let W : Ω → EuclideanSpace ℝ κ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  have hsum_meas : Measurable (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) := by fun_prop
  have hY₁ : AEMeasurable Y₁ P := hsum_meas.fst.comp_aemeasurable hZ.aemeasurable
  have hW : AEMeasurable W P := hsum_meas.snd.comp_aemeasurable hZ.aemeasurable
  have hcd_vec := condDistrib_multivariateGaussian Z m hZ hS.posSemidef
  have hcd_pi : condDistrib (fun ω i ↦ Y₁ ω i) W P =ᵐ[P.map W]
      fun w ↦ (m.gaussianCondKernel S w).map WithLp.ofLp := by
    have hcomp := condDistrib_comp hW hY₁
      (by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)))
    filter_upwards [hcomp, hcd_vec] with w hw1 hw2
    change (condDistrib (WithLp.ofLp ∘ Y₁) W P) w = _
    rw [hw1, Kernel.map_apply _ (by fun_prop), hw2]
  rw [condMultiInfoRV_def]
  have hae : (fun w ↦ multiInfo (condDistrib (fun ω i ↦ Y₁ ω i) W P w)) =ᵐ[P.map W]
      fun w ↦ multiInfo ((m.gaussianCondKernel S w).map WithLp.ofLp) := by
    filter_upwards [hcd_pi] with w hw
    rw [hw]
  rw [lintegral_congr_ae hae]
  have hconst : ∀ w, multiInfo ((m.gaussianCondKernel S w).map WithLp.ofLp) =
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (Matrix.covToCorr S.gaussianCondCov).det) := by
    intro w
    rw [EuclideanSpace.gaussianCondKernel_apply]
    have hfin := multiInfo_multivariateGaussian_ne_top (m.gaussianCondMean S w) hS.gaussianCondCov
    rw [← ENNReal.ofReal_toReal hfin,
      toReal_multiInfo_multivariateGaussian_eq_neg_half_log_det_covToCorr _ hS.gaussianCondCov]
  simp_rw [hconst]
  rw [lintegral_const, Measure.map_apply_of_aemeasurable hW MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]
  exact ENNReal.ofReal_ne_top

/-- Closed-form conditional total correlation of jointly Gaussian coordinate blocks
$(Y, W) \sim \mathcal{N}(m, S)$ ($S \succ 0$) via the Schur complement conditional covariance
$\Sigma_{Y \mid W} = S_{\iota\iota} - S_{\iota\kappa} S_{\kappa\kappa}^{-1} S_{\kappa\iota}$:
$$(I_{\mathrm{tot}, P}(Y \mid W))_{\mathbb{R}} =
  -\frac{1}{2}\log\det \mathrm{covToCorr}(\Sigma_{Y \mid W}).$$ -/
theorem toReal_condMultiInfoRV_sumEquivProd_multivariateGaussian {Ω κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (ι ⊕ κ)} {m : EuclideanSpace ℝ (ι ⊕ κ)}
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hZ : HasLaw Z (multivariateGaussian m S) P)
    (hS : S.PosDef) :
    (condMultiInfoRV (fun (i : ι) (ω : Ω) ↦ (EuclideanSpace.sumEquivProd (Z ω)).1 i)
      (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P).toReal =
      -(1 / 2 : ℝ) * Real.log (Matrix.covToCorr S.gaussianCondCov).det := by
  let Y₁ : Ω → EuclideanSpace ℝ ι := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1
  let W : Ω → EuclideanSpace ℝ κ := fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2
  have hsum_meas : Measurable (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) := by fun_prop
  have hY₁ : AEMeasurable Y₁ P := hsum_meas.fst.comp_aemeasurable hZ.aemeasurable
  have hW : AEMeasurable W P := hsum_meas.snd.comp_aemeasurable hZ.aemeasurable
  have hcd_vec := condDistrib_multivariateGaussian Z m hZ hS.posSemidef
  have hcd_pi : condDistrib (fun ω i ↦ Y₁ ω i) W P =ᵐ[P.map W]
      fun w ↦ (m.gaussianCondKernel S w).map WithLp.ofLp := by
    have hcomp := condDistrib_comp hW hY₁
      (by fun_prop : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)))
    filter_upwards [hcomp, hcd_vec] with w hw1 hw2
    change (condDistrib (WithLp.ofLp ∘ Y₁) W P) w = _
    rw [hw1, Kernel.map_apply _ (by fun_prop), hw2]
  rw [condMultiInfoRV_def]
  have hae : (fun w ↦ multiInfo (condDistrib (fun ω i ↦ Y₁ ω i) W P w)) =ᵐ[P.map W]
      fun w ↦ multiInfo ((m.gaussianCondKernel S w).map WithLp.ofLp) := by
    filter_upwards [hcd_pi] with w hw
    rw [hw]
  rw [lintegral_congr_ae hae]
  have hconst : ∀ w, multiInfo ((m.gaussianCondKernel S w).map WithLp.ofLp) =
      ENNReal.ofReal (-(1 / 2 : ℝ) * Real.log (Matrix.covToCorr S.gaussianCondCov).det) := by
    intro w
    rw [EuclideanSpace.gaussianCondKernel_apply]
    have hfin := multiInfo_multivariateGaussian_ne_top (m.gaussianCondMean S w) hS.gaussianCondCov
    rw [← ENNReal.ofReal_toReal hfin,
      toReal_multiInfo_multivariateGaussian_eq_neg_half_log_det_covToCorr _ hS.gaussianCondCov]
  simp_rw [hconst]
  rw [lintegral_const, Measure.map_apply_of_aemeasurable hW MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one, ENNReal.toReal_ofReal]
  rw [← toReal_multiInfo_multivariateGaussian_eq_neg_half_log_det_covToCorr 0 hS.gaussianCondCov]
  exact ENNReal.toReal_nonneg

end GaussianKL

end PaperLib.InformationTheory
