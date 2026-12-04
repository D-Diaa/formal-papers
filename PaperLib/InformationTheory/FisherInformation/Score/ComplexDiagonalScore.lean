module

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.GaussianLocationScale
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Diagonal Proper Complex Gaussian Location–Scale Scores and Fisher Information

Parametric quadratic-mean scores, product decomposition, exact $L^2$ inner products via
polarization, quadratic-mean differentiability (`HasScoreAt` / `HasLinearScoreOpAt`), Fisher
information matrices, and the zero-variance Dirac singularity for diagonal proper circularly
symmetric complex Gaussian families $\mathcal{CN}(\mu(\theta), \mathrm{diag}(v(\theta)))$ under
standard Lean axioms.

## Main declarations

* `InformationTheory.properComplexGaussianDiagScoreFun`,
  `InformationTheory.properComplexGaussianDiagScore`: pointwise and $L^2$ score elements for
  diagonal proper complex Gaussian location–scale families.
* `InformationTheory.properComplexGaussianMeasure_diagonal_eq_map`,
  `InformationTheory.hasScoreAt_properComplexGaussian_diag`,
  `InformationTheory.fisherInfo_properComplexGaussian_diag`,
  `InformationTheory.toReal_fisherInfo_properComplexGaussian_diag`: product decomposition, QMD, and
  Fisher information in the diagonal case.
* `InformationTheory.norm_sq_properComplexGaussianDiagScore`,
  `InformationTheory.inner_properComplexGaussianDiagScore`: exact $L^2$ norm and inner product by
  polarization.
* `InformationTheory.properComplexGaussianDiagScoreOp`,
  `InformationTheory.hasLinearScoreOpAt_properComplexGaussian_diag`,
  `InformationTheory.fisherBilin_properComplexGaussianDiagScoreOp`,
  `InformationTheory.fisherMatrix_properComplexGaussianDiagScoreOp`: multi-parameter score
  operator and coordinate Fisher matrix in the diagonal case.
* `InformationTheory.fisherInfo_properComplexGaussian_diag_zero_var_eq_top`: zero-variance Dirac
  singularity when $v(\theta)_{i_0} = 0$ and $m'_{i_0} \neq 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace InformationTheory

/-! ### Diagonal Complex Gaussian Score and Product Decomposition -/

section DiagonalScore

private lemma memLp_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] (s : Finset α)
    {f : α → Ω → ℝ} {p : ℝ≥0∞} {μ : Measure Ω} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
      exact ((hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).ae_eq
          (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert hi])

private lemma memLp_sub_coord_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i - m i) p (properComplexGaussianMeasure m C) :=
  (memLp_apply_properComplexGaussianMeasure m C i p hp).sub (memLp_const (m i))

private lemma memLp_norm_sq_sub_coord_properComplexGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : ι → ℂ) (C : Matrix ι ι ℂ) (i : ι) :
    MemLp (fun z : ι → ℂ ↦ ‖z i - m i‖ ^ 2) 2 (properComplexGaussianMeasure m C) := by
  have h4 := memLp_sub_coord_properComplexGaussian m C i 4 (by norm_num)
  have hre := Complex.reCLM.comp_memLp' h4
  have him := Complex.imCLM.comp_memLp' h4
  let _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hmul_re : MemLp (fun z : ι → ℂ ↦ (z i - m i).re * (z i - m i).re) 2
      (properComplexGaussianMeasure m C) := hre.fun_mul hre
  have hmul_im : MemLp (fun z : ι → ℂ ↦ (z i - m i).im * (z i - m i).im) 2
      (properComplexGaussianMeasure m C) := him.fun_mul him
  refine (hmul_re.add hmul_im).ae_eq (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

/-- Pointwise score function for a diagonal proper complex Gaussian family
`CN(m, diag(v))` along tangent `(m', v')`. -/
def properComplexGaussianDiagScoreFun {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i : ι, (2 * (star (m' i) * (z i - m i)).re / v i +
    v' i * (‖z i - m i‖ ^ 2 / v i - 1) / v i)

/-- Definitional unfolding of `properComplexGaussianDiagScoreFun`. -/
lemma properComplexGaussianDiagScoreFun_def {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    properComplexGaussianDiagScoreFun m m' v v' =
      fun z ↦ ∑ i : ι, (2 * (star (m' i) * (z i - m i)).re / v i +
        v' i * (‖z i - m i‖ ^ 2 / v i - 1) / v i) := by rfl

/-- Evaluation of `properComplexGaussianDiagScoreFun` at `z`. -/
@[simp, grind =]
theorem properComplexGaussianDiagScoreFun_apply {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) (z : ι → ℂ) :
    properComplexGaussianDiagScoreFun m m' v v' z =
      ∑ i : ι, (2 * (star (m' i) * (z i - m i)).re / v i +
        v' i * (‖z i - m i‖ ^ 2 / v i - 1) / v i) := by rfl

/-- Continuity of `properComplexGaussianDiagScoreFun m m' v v'`. -/
@[fun_prop]
theorem continuous_properComplexGaussianDiagScoreFun {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    Continuous (properComplexGaussianDiagScoreFun m m' v v') := by
  rw [properComplexGaussianDiagScoreFun_def]; fun_prop

/-- Measurability of `properComplexGaussianDiagScoreFun m m' v v'`. -/
@[fun_prop]
theorem measurable_properComplexGaussianDiagScoreFun {ι : Type*} [Fintype ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    Measurable (properComplexGaussianDiagScoreFun m m' v v') :=
  (continuous_properComplexGaussianDiagScoreFun m m' v v').measurable

/-- `properComplexGaussianDiagScoreFun m m' v v'` lies in `L^2(CN(m, diag(v)))`. -/
theorem memLp_properComplexGaussianDiagScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    MemLp (properComplexGaussianDiagScoreFun m m' v v') 2
      (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (v i : ℂ)
  refine memLp_finset_sum_real Finset.univ fun i _ ↦ ?_
  have h1 : MemLp (fun z : ι → ℂ ↦ 2 * (star (m' i) * (z i - m i)).re / v i) 2
      (properComplexGaussianMeasure m C) :=
    ((Complex.reCLM.comp_memLp'
      ((memLp_sub_coord_properComplexGaussian m C i 2 (by norm_num)).const_mul
        (star (m' i)))).const_mul (2 / v i)).ae_eq
      (ae_of_all _ fun z ↦ by
        simp only [Function.comp_apply, Complex.reCLM_apply, mul_sub, Complex.sub_re]
        ring)
  have h2 : MemLp (fun z : ι → ℂ ↦ v' i * (‖z i - m i‖ ^ 2 / v i - 1) / v i) 2
      (properComplexGaussianMeasure m C) :=
    ((((memLp_norm_sq_sub_coord_properComplexGaussian m C i).const_mul (v i)⁻¹).sub
      (memLp_const (1 : ℝ))).const_mul (v' i / v i)).ae_eq
      (ae_of_all _ fun z ↦ by
        simp only [Pi.sub_apply]
        ring)
  exact h1.add h2

/-- $L^2(\mathcal{CN}(m, \mathrm{diag}(v)))$ score element of
`properComplexGaussianDiagScoreFun`. -/
def properComplexGaussianDiagScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    Lp ℝ 2 (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))) :=
  (memLp_properComplexGaussianDiagScoreFun m m' v v').toLp
    (properComplexGaussianDiagScoreFun m m' v v')

/-- Definitional unfolding of `properComplexGaussianDiagScore`. -/
lemma properComplexGaussianDiagScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    properComplexGaussianDiagScore m m' v v' =
      (memLp_properComplexGaussianDiagScoreFun m m' v v').toLp
        (properComplexGaussianDiagScoreFun m m' v v') := by rfl

/-- Almost-everywhere evaluation of `properComplexGaussianDiagScore`. -/
theorem coeFn_properComplexGaussianDiagScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m' : ι → ℂ) (v v' : ι → ℝ) :
    (properComplexGaussianDiagScore m m' v v' : (ι → ℂ) → ℝ) =ᵐ[
      properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))]
      properComplexGaussianDiagScoreFun m m' v v' :=
  (memLp_properComplexGaussianDiagScoreFun m m' v v').coeFn_toLp

/-- Additivity of `properComplexGaussianDiagScore` in the tangent parameters `(m', v')`. -/
theorem properComplexGaussianDiagScore_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m₁' m₂' : ι → ℂ) (v v₁' v₂' : ι → ℝ) :
    properComplexGaussianDiagScore m (m₁' + m₂') v (v₁' + v₂') =
      properComplexGaussianDiagScore m m₁' v v₁' +
        properComplexGaussianDiagScore m m₂' v v₂' := by
  refine Lp.ext (by
    filter_upwards [coeFn_properComplexGaussianDiagScore m (m₁' + m₂') v (v₁' + v₂'),
      Lp.coeFn_add (properComplexGaussianDiagScore m m₁' v v₁') _,
      coeFn_properComplexGaussianDiagScore m m₁' v v₁',
      coeFn_properComplexGaussianDiagScore m m₂' v v₂'] with z hsum hadd h1 h2
    rw [hsum, hadd, Pi.add_apply, h1, h2]
    simp only [properComplexGaussianDiagScoreFun_apply, Pi.add_apply, star_add, add_mul,
      Complex.add_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Scalar homogeneity of `properComplexGaussianDiagScore` in `(m', v')`. -/
theorem properComplexGaussianDiagScore_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (m m' : ι → ℂ) (v v' : ι → ℝ) :
    properComplexGaussianDiagScore m (c • m') v (c • v') =
      c • properComplexGaussianDiagScore m m' v v' := by
  refine Lp.ext (by
    filter_upwards [coeFn_properComplexGaussianDiagScore m (c • m') v (c • v'),
      Lp.coeFn_smul c (properComplexGaussianDiagScore m m' v v'),
      coeFn_properComplexGaussianDiagScore m m' v v'] with z hsm hcoe h1
    rw [hsm, hcoe, Pi.smul_apply, smul_eq_mul, h1]
    simp only [properComplexGaussianDiagScoreFun_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      show star (m' i) * (c : ℂ) * (z i - m i) = (c : ℂ) * (star (m' i) * (z i - m i)) by ring,
      Complex.re_ofReal_mul]
    ring)

end DiagonalScore

/-! ### Product Measure Representation, Diagonal QMD, and Polarization -/

section DiagonalQMD

private def realPairEquivComplex (ι : Type*) : (ι → ℝ × ℝ) ≃ᵐ (ι → ℂ) where
  toFun x i := ⟨(x i).1, (x i).2⟩
  invFun z i := ((z i).re, (z i).im)
  left_inv x := by funext i; exact Prod.ext rfl rfl
  right_inv z := by funext i; exact Complex.eta (z i)
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable fun x : ι → ℝ × ℝ ↦ (⟨(x i).1, (x i).2⟩ : ℂ)
    rw [show (fun x : ι → ℝ × ℝ ↦ (⟨(x i).1, (x i).2⟩ : ℂ)) =
        fun x ↦ ((x i).1 : ℂ) + ((x i).2 : ℂ) * Complex.I from
      funext fun x ↦ Complex.ext (by simp) (by simp)]
    fun_prop
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    exact (Complex.continuous_re.measurable.comp (measurable_pi_apply i)).prodMk
      (Complex.continuous_im.measurable.comp (measurable_pi_apply i))

private lemma charFun_prod_gaussianReal (m : ℂ) {v : ℝ} (hv : 0 ≤ v) (a b : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp ((a * p.1 + b * p.2 : ℝ) * Complex.I)
        ∂((gaussianReal m.re (v / 2).toNNReal).prod (gaussianReal m.im (v / 2).toNNReal)) =
      Complex.exp (((a * m.re + b * m.im : ℝ) : ℂ) * Complex.I -
        ((v / 2) * (a ^ 2 + b ^ 2) / 2 : ℝ)) := by
  have hexp : ∀ p : ℝ × ℝ,
      Complex.exp ((a * p.1 + b * p.2 : ℝ) * Complex.I) =
        Complex.exp ((a * p.1 : ℝ) * Complex.I) * Complex.exp ((b * p.2 : ℝ) * Complex.I) := by
    intro p; push_cast; rw [add_mul, Complex.exp_add]
  simp_rw [hexp]
  rw [integral_prod_mul (fun x : ℝ ↦ Complex.exp ((a * x : ℝ) * Complex.I))
    (fun y : ℝ ↦ Complex.exp ((b * y : ℝ) * Complex.I))]
  have h1 : ∫ x : ℝ, Complex.exp ((a * x : ℝ) * Complex.I)
      ∂gaussianReal m.re (v / 2).toNNReal =
      Complex.exp ((a * m.re : ℂ) * Complex.I - (v / 2) * a ^ 2 / 2) := by
    have := charFun_gaussianReal (μ := m.re) (v := (v / 2).toNNReal) a
    rw [charFun_apply_real] at this
    simpa [Real.coe_toNNReal (v / 2) (by positivity)] using this
  have h2 : ∫ y : ℝ, Complex.exp ((b * y : ℝ) * Complex.I)
      ∂gaussianReal m.im (v / 2).toNNReal =
      Complex.exp ((b * m.im : ℂ) * Complex.I - (v / 2) * b ^ 2 / 2) := by
    have := charFun_gaussianReal (μ := m.im) (v := (v / 2).toNNReal) b
    rw [charFun_apply_real] at this
    simpa [Real.coe_toNNReal (v / 2) (by positivity)] using this
  rw [h1, h2, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Decomposition of a diagonal proper complex Gaussian `CN(m, diag(v))` as the pushforward
of independent coordinate real-imaginary Gaussians `N((m i).re, v i / 2) ⊗ N((m i).im, v i / 2)`. -/
theorem properComplexGaussianMeasure_diagonal_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ)) =
      (Measure.pi fun i : ι ↦
        (gaussianReal (m i).re (v i / 2).toNNReal).prod
          (gaussianReal (m i).im (v i / 2).toNNReal)).map
        (fun (x : ι → ℝ × ℝ) (i : ι) ↦ (⟨(x i).1, (x i).2⟩ : ℂ)) := by
  let e : (ι → ℝ × ℝ) ≃ᵐ (ι → ℂ) := realPairEquivComplex ι
  let Lc := complexToRealEuclidean ι
  let c : (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) := Lc.toHomeomorph.toMeasurableEquiv
  let μpi : Measure (ι → ℝ × ℝ) := Measure.pi fun i : ι ↦
    (gaussianReal (m i).re (v i / 2).toNNReal).prod (gaussianReal (m i).im (v i / 2).toNNReal)
  change properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ)) = μpi.map e
  have hC_psd : (Matrix.diagonal fun i ↦ (v i : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (hv i)
  have hchar : (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))).map c =
      (μpi.map e).map c := by
    apply Measure.ext_of_charFun; funext t
    have hmapL : (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))).map c =
        multivariateGaussian (complexToRealEuclidean ι m)
          (complexGaussianRealCovariance (Matrix.diagonal fun i ↦ (v i : ℂ))) :=
      map_complexToRealEuclidean_properComplexGaussianMeasure _ _
    rw [hmapL, charFun_multivariateGaussian ((posSemidef_complexGaussianRealCovariance_iff _).mpr
      hC_psd), Measure.map_map c.measurable e.measurable, charFun_apply,
      integral_map (c.measurable.comp e.measurable).aemeasurable (by fun_prop)]
    have h_inner_pi : ∀ x : ι → ℝ × ℝ,
        ⟪c (e x), t⟫_ℝ = ∑ i : ι, (t (Sum.inl i) * (x i).1 + t (Sum.inr i) * (x i).2) := by
      intro x
      simp only [c, Lc, e, realPairEquivComplex, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, star_trivial, Fintype.sum_sum_type, complexToRealEuclidean_apply, Sum.elim_inl,
        Sum.elim_inr, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, ← Finset.sum_add_distrib]
    have hexp_pi : ∀ x : ι → ℝ × ℝ,
        Complex.exp (⟪c (e x), t⟫_ℝ * Complex.I) =
          ∏ i : ι, Complex.exp ((t (Sum.inl i) * (x i).1 + t (Sum.inr i) * (x i).2 : ℝ) *
            Complex.I) := by
      intro x; rw [h_inner_pi]; push_cast; rw [Finset.sum_mul, Complex.exp_sum]
    simp_rw [Function.comp_apply, hexp_pi]
    dsimp only [μpi]
    rw [integral_fintype_prod_eq_prod (f := fun i (p : ℝ × ℝ) ↦
      Complex.exp (((t (Sum.inl i) * p.1 + t (Sum.inr i) * p.2 : ℝ) : ℂ) * Complex.I))]
    simp_rw [fun i ↦ charFun_prod_gaussianReal (m i) (hv i) (t (Sum.inl i)) (t (Sum.inr i)),
      ← Complex.exp_sum]
    congr 1
    have hinner_m : ⟪t, complexToRealEuclidean ι m⟫_ℝ =
        ∑ i : ι, (t (Sum.inl i) * (m i).re + t (Sum.inr i) * (m i).im) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Fintype.sum_sum_type, complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad : t ⬝ᵥ (complexGaussianRealCovariance (Matrix.diagonal fun i ↦ (v i : ℂ))) *ᵥ t =
        ∑ i : ι, (v i / 2) * (t (Sum.inl i) ^ 2 + t (Sum.inr i) ^ 2) := by
      have hsum (f : ι → ℝ) (i : ι) :
          (∑ j : ι, (if i = j then v i else 0) / 2 * f j) = (v i / 2) * f i := by
        rw [Finset.sum_eq_single i] <;> [simp; (intro b _ h; simp [h.symm]); simp]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.diagonal_apply, apply_ite Complex.re, apply_ite Complex.im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.zero_im, ite_self, neg_zero, zero_div,
        zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      simp_rw [hsum (fun j ↦ t.ofLp (Sum.inl j)), hsum (fun j ↦ t.ofLp (Sum.inr j)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner_m, hquad, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
  simpa [Measure.map_map c.symm.measurable c.measurable, Function.comp_def] using
    congrArg (fun ν ↦ ν.map c.symm) hchar

private lemma measurePreserving_symm_map_loc {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (μ : Measure Ω₁) (e : Ω₁ ≃ᵐ Ω₂) :
    MeasurePreserving e.symm (μ.map e) μ :=
  ⟨e.symm.measurable, by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩

private lemma memLp_pi_sum_hetero_sb {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {P : ι → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)) :
    MemLp (fun ω : ι → Ω ↦ ∑ i : ι, u i (ω i)) 2 (Measure.pi fun i ↦ P i θ) := by
  classical
  have : ∀ i, IsProbabilityMeasure (P i θ) := fun i ↦ (hP i).isProbabilityMeasure
  suffices ∀ s : Finset ι,
      MemLp (fun ω : ι → Ω ↦ ∑ i ∈ s, u i (ω i)) 2 (Measure.pi fun i ↦ P i θ) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      exact (((Lp.memLp (u i)).comp_measurePreserving
        (measurePreserving_eval (fun j ↦ P j θ) i)).add ih).ae_eq
          (ae_of_all _ fun _ ↦ by simp [Finset.sum_insert hi])

private lemma hasScoreAt_pi_hetero_equiv_sb {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [Fintype α] [Fintype β] {P : β → ℝ → Measure Ω} {θ : ℝ} {u : ∀ j, Lp ℝ 2 (P j θ)}
    (hP : ∀ j, HasScoreAt (P j) θ (u j)) (e : α ≃ β)
    (ih : HasScoreAt (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ
      ((memLp_pi_sum_hetero_sb fun i : α ↦ hP (e i)).toLp
        (fun ω ↦ ∑ i : α, u (e i) (ω i)))) :
    HasScoreAt (fun t ↦ Measure.pi fun j : β ↦ P j t) θ
      ((memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ j : β, u j (ω j))) ∧
    fisherInfo (fun t ↦ Measure.pi fun j : β ↦ P j t) θ =
      fisherInfo (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ := by
  have : ∀ j, IsProbabilityMeasure (P j θ) := fun j ↦ (hP j).isProbabilityMeasure
  let em : (α → Ω) ≃ᵐ (β → Ω) := MeasurableEquiv.piCongrLeft (fun _ : β ↦ Ω) e
  have hw_score := ih.map_measurableEquiv em
  have h_fam : (fun t ↦ (Measure.pi fun i : α ↦ P (e i) t).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun j : β ↦ P j t := by
    filter_upwards [eventually_all.mpr fun j : β ↦ (hP j).eventually_nhds_isProbabilityMeasure]
      with s hs
    have : ∀ j, IsProbabilityMeasure (P j s) := hs
    exact Measure.pi_map_piCongrLeft e (fun j : β ↦ P j s)
  have hθ_eq : (Measure.pi fun i : α ↦ P (e i) θ).map em = Measure.pi fun j : β ↦ P j θ :=
    h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun j : β ↦ P j t) θ =
      fisherInfo (fun t ↦ Measure.pi fun i : α ↦ P (e i) t) θ := by
    rw [← fisherInfo_congr_nhds h_fam, ih.fisherInfo_map_measurableEquiv em]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  let u_sum := (memLp_pi_sum_hetero_sb fun i : α ↦ hP (e i)).toLp
    (fun x : α → Ω ↦ ∑ i : α, u (e i) (x i))
  have hmp := measurePreserving_symm_map_loc (Measure.pi fun i : α ↦ P (e i) θ) em
  have hpull : (fun ω : β → Ω ↦ u_sum (em.symm ω)) =ᵐ[(Measure.pi fun i : α ↦ P (e i) θ).map em]
      fun ω : β → Ω ↦ ∑ j : β, u j (ω j) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb fun i : α ↦ hP (e i)))] with ω hω
    change u_sum (em.symm ω) = ∑ i : α, u (e i) (em.symm ω i) at hω
    have hsymm_i : ∀ i : α, em.symm ω i = ω (e i) := fun _ ↦ rfl
    rw [hω, Finset.sum_congr rfl fun i _ ↦ congrArg (u (e i)) (hsymm_i i)]
    exact e.sum_comp fun j ↦ u j (ω j)
  let g_rhs : (β → Ω) → ℝ := (memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ j : β, u j (ω j))
  have hrhs : (fun ω : β → Ω ↦ ∑ j : β, u j (ω j)) =ᵐ[(Measure.pi fun i : α ↦ P (e i) θ).map em]
      g_rhs := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb hP)).symm
  exact (coeFn_scoreMapMeasurableEquiv _ em u_sum).trans (hpull.trans hrhs)

private lemma hasScoreAt_pi_hetero_option_sb {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    [Fintype α] {P : Option α → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i))
    (ih : HasScoreAt (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ
      ((memLp_pi_sum_hetero_sb fun a : α ↦ hP (some a)).toLp
        (fun ω ↦ ∑ a : α, u (some a) (ω a)))) :
    HasScoreAt (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ
      ((memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ i : Option α, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ =
      fisherInfo (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ + fisherInfo (P none) θ := by
  have : ∀ i, IsProbabilityMeasure (P i θ) := fun i ↦ (hP i).isProbabilityMeasure
  let em : ((α → Ω) × Ω) ≃ᵐ (Option α → Ω) :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option α ↦ Ω)).symm
  have hprod := ih.prod (hP none)
  have hw_score := hprod.map_measurableEquiv em
  have h_fam : (fun t ↦ ((Measure.pi fun a : α ↦ P (some a) t).prod (P none t)).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun i : Option α ↦ P i t := by
    filter_upwards [eventually_all.mpr fun i : Option α ↦
      (hP i).eventually_nhds_isProbabilityMeasure] with s hs
    have : ∀ i, IsProbabilityMeasure (P i s) := hs
    exact Measure.pi_map_piOptionEquivProd (fun i : Option α ↦ P i s)
  have hθ_eq : ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em =
      Measure.pi fun i : Option α ↦ P i θ := h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun i : Option α ↦ P i t) θ =
      fisherInfo (fun t ↦ Measure.pi fun a : α ↦ P (some a) t) θ + fisherInfo (P none) θ := by
    rw [← fisherInfo_congr_nhds h_fam, hprod.fisherInfo_map_measurableEquiv em,
      ih.fisherInfo_prod (hP none)]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  let u_sum := (memLp_pi_sum_hetero_sb fun a : α ↦ hP (some a)).toLp
    (fun x : α → Ω ↦ ∑ a : α, u (some a) (x a))
  let u_prod := (ih.memLp_prod_add (hP none)).toLp
    (fun z : (α → Ω) × Ω ↦ u_sum z.1 + u none z.2)
  have hmp := measurePreserving_symm_map_loc
    ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)) em
  have hprod_ae : (u_prod : ((α → Ω) × Ω) → ℝ) =ᵐ[
      (Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)]
      fun z ↦ (∑ a : α, u (some a) (z.1 a)) + u none z.2 := by
    filter_upwards [MemLp.coeFn_toLp (ih.memLp_prod_add (hP none)),
      measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb fun a : α ↦ hP (some a)))] with z hz₁ hz₂
    rw [hz₁]; exact congrArg (· + u none z.2) hz₂
  have hpull : (fun ω : Option α → Ω ↦ u_prod (em.symm ω)) =ᵐ[
      ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em]
      fun ω : Option α → Ω ↦ ∑ i : Option α, u i (ω i) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hprod_ae] with ω hω
    change u_prod (em.symm ω) = (∑ a : α, u (some a) ((em.symm ω).1 a)) + u none (em.symm ω).2
      at hω
    rw [hω]
    have h1 : ∀ a : α, (em.symm ω).1 a = ω (some a) := fun _ ↦ rfl
    have h2 : (em.symm ω).2 = ω none := rfl
    rw [Finset.sum_congr rfl fun a _ ↦ congrArg (u (some a)) (h1 a), h2, Fintype.sum_option,
      add_comm]
  let g_rhs_opt : (Option α → Ω) → ℝ :=
    (memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ i : Option α, u i (ω i))
  have hrhs : (fun ω : Option α → Ω ↦ ∑ i : Option α, u i (ω i)) =ᵐ[
      ((Measure.pi fun a : α ↦ P (some a) θ).prod (P none θ)).map em] g_rhs_opt := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb hP)).symm
  exact (coeFn_scoreMapMeasurableEquiv _ em u_prod).trans (hpull.trans hrhs)

private lemma hasScoreAt_pi_hetero_fin_sb {Ω : Type*} [MeasurableSpace Ω] : ∀ (n : ℕ)
    {P : Fin n → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)),
    HasScoreAt (fun t ↦ Measure.pi fun i : Fin n ↦ P i t) θ
      ((memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ i : Fin n, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : Fin n ↦ P i t) θ = ∑ i : Fin n, fisherInfo (P i) θ
  | 0, P, θ, u, hP => by
      have h_fam : (fun _ : ℝ ↦ Measure.dirac (Fin.elim0 : Fin 0 → Ω)) =ᶠ[𝓝 θ]
          fun t ↦ Measure.pi fun i : Fin 0 ↦ P i t :=
        Eventually.of_forall fun t ↦ (Measure.pi_of_empty (fun i : Fin 0 ↦ P i t) Fin.elim0).symm
      have hθ_eq : Measure.dirac (Fin.elim0 : Fin 0 → Ω) = Measure.pi fun i : Fin 0 ↦ P i θ :=
        h_fam.self_of_nhds
      have hrhs : (0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.dirac (Fin.elim0 : Fin 0 → Ω)]
          (memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ i : Fin 0, u i (ω i)) := by
        rw [hθ_eq]
        filter_upwards [MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb hP)] with ω hω
        rw [hω]; simp
      refine ⟨(HasScoreAt.const (Measure.dirac (Fin.elim0 : Fin 0 → Ω)) θ).congr_nhds h_fam
        ((Lp.coeFn_zero ℝ 2 _).trans hrhs), ?_⟩
      rw [← fisherInfo_congr_nhds h_fam, fisherInfo_const]; simp
  | n + 1, P, θ, u, hP => by
      let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
      obtain ⟨ih_s, ih_f⟩ := hasScoreAt_pi_hetero_fin_sb n (fun a : Fin n ↦ hP (e (some a)))
      obtain ⟨hopt_s, hopt_f⟩ := hasScoreAt_pi_hetero_option_sb (fun o : Option (Fin n) ↦ hP (e o))
        ih_s
      obtain ⟨hfin_s, hfin_f⟩ := hasScoreAt_pi_hetero_equiv_sb hP e hopt_s
      refine ⟨hfin_s, ?_⟩
      rw [hfin_f, hopt_f, ih_f, ← e.sum_comp (fun j ↦ fisherInfo (P j) θ), Fintype.sum_option,
        add_comm]

private lemma hasScoreAt_and_fisherInfo_pi_hetero_sb {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] {P : ι → ℝ → Measure Ω} {θ : ℝ} {u : ∀ i, Lp ℝ 2 (P i θ)}
    (hP : ∀ i, HasScoreAt (P i) θ (u i)) :
    HasScoreAt (fun t ↦ Measure.pi fun i : ι ↦ P i t) θ
      ((memLp_pi_sum_hetero_sb hP).toLp (fun ω ↦ ∑ i : ι, u i (ω i))) ∧
    fisherInfo (fun t ↦ Measure.pi fun i : ι ↦ P i t) θ = ∑ i : ι, fisherInfo (P i) θ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨hs, hf⟩ := hasScoreAt_pi_hetero_fin_sb (Fintype.card ι) (fun k ↦ hP (e k))
  obtain ⟨hs', hf'⟩ := hasScoreAt_pi_hetero_equiv_sb hP e hs
  exact ⟨hs', hf'.trans (hf.trans (e.sum_comp fun i ↦ fisherInfo (P i) θ))⟩

private lemma loc_score_pair_sum_eq (m m' : ℂ) {v : ℝ} (hv : v ≠ 0) (v' : ℝ) (x y : ℝ) :
    gaussianRealLocationScaleScoreFun m.re m'.re (v / 2) (v' / 2) x +
        gaussianRealLocationScaleScoreFun m.im m'.im (v / 2) (v' / 2) y =
      2 * (star m' * (⟨x, y⟩ - m)).re / v +
        v' * (‖⟨x, y⟩ - m‖ ^ 2 / v - 1) / v := by
  rw [gaussianRealLocationScaleScoreFun_apply, gaussianRealLocationScaleScoreFun_apply,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  field_simp [hv]; ring

private lemma loc_fisher_pair_sum_eq (m' : ℂ) {v : ℝ} (hv : v ≠ 0) (v' : ℝ) :
    (m'.re ^ 2 / (v / 2) + (v' / 2) ^ 2 / (2 * (v / 2) ^ 2)) +
        (m'.im ^ 2 / (v / 2) + (v' / 2) ^ 2 / (2 * (v / 2) ^ 2)) =
      2 * ‖m'‖ ^ 2 / v + v' ^ 2 / v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp [hv]; ring

private lemma hasScoreAt_and_fisherInfo_diag_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    HasScoreAt
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ
      (properComplexGaussianDiagScore (m θ) m' (v θ) v') ∧
    fisherInfo
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ =
      ENNReal.ofReal (∑ i : ι, (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2)) := by
  have hhv_pos : ∀ᶠ t in 𝓝 θ, ∀ i : ι, 0 < v t i :=
    eventually_all.mpr fun i ↦ (hv i).continuousAt.tendsto.eventually (lt_mem_nhds (hv_pos i))
  have hm_re (i : ι) : HasDerivAt (fun t ↦ (m t i).re) (m' i).re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hm i)
  have hm_im (i : ι) : HasDerivAt (fun t ↦ (m t i).im) (m' i).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ (hm i)
  let P_re : ι → ℝ → Measure ℝ := fun i t ↦ gaussianReal (m t i).re (v t i / 2).toNNReal
  let P_im : ι → ℝ → Measure ℝ := fun i t ↦ gaussianReal (m t i).im (v t i / 2).toNNReal
  let P_pair : ι → ℝ → Measure (ℝ × ℝ) := fun i t ↦ (P_re i t).prod (P_im i t)
  have hsc_re (i : ι) : HasScoreAt (P_re i) θ
      (gaussianRealLocationScaleScore (m θ i).re (m' i).re (v θ i / 2) (v' i / 2)) :=
    hasScoreAt_gaussianReal_locationScale (hm_re i) ((hv i).div_const 2) (half_pos (hv_pos i))
  have hsc_im (i : ι) : HasScoreAt (P_im i) θ
      (gaussianRealLocationScaleScore (m θ i).im (m' i).im (v θ i / 2) (v' i / 2)) :=
    hasScoreAt_gaussianReal_locationScale (hm_im i) ((hv i).div_const 2) (half_pos (hv_pos i))
  have hsc_pair (i : ι) : HasScoreAt (P_pair i) θ _ := (hsc_re i).prod (hsc_im i)
  obtain ⟨hpi_s, hpi_f⟩ := hasScoreAt_and_fisherInfo_pi_hetero_sb hsc_pair
  let e : (ι → ℝ × ℝ) ≃ᵐ (ι → ℂ) := realPairEquivComplex ι
  have hpush := hpi_s.map_measurableEquiv e
  have h_fam : (fun t ↦ (Measure.pi fun i : ι ↦ P_pair i t).map e) =ᶠ[𝓝 θ]
      fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ)) := by
    filter_upwards [hhv_pos] with t ht
    exact (properComplexGaussianMeasure_diagonal_eq_map (m t) fun i ↦ (ht i).le).symm
  have hθ_eq : (Measure.pi fun i : ι ↦ P_pair i θ).map e =
      properComplexGaussianMeasure (m θ) (Matrix.diagonal fun i ↦ (v θ i : ℂ)) :=
    h_fam.self_of_nhds
  have hfi : fisherInfo
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ =
      ENNReal.ofReal (∑ i : ι, (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2)) := by
    rw [← fisherInfo_congr_nhds h_fam, hpi_s.fisherInfo_map_measurableEquiv e, hpi_f]
    have hterm (i : ι) :
        fisherInfo (P_pair i) θ = ENNReal.ofReal (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2) :=
      by
      have hre_f : fisherInfo (P_re i) θ =
          ENNReal.ofReal ((m' i).re ^ 2 / (v θ i / 2) + (v' i / 2) ^ 2 / (2 * (v θ i / 2) ^ 2)) :=
        fisherInfo_gaussianReal_locationScale (hm_re i) ((hv i).div_const 2) (half_pos (hv_pos i))
      have him_f : fisherInfo (P_im i) θ =
          ENNReal.ofReal ((m' i).im ^ 2 / (v θ i / 2) + (v' i / 2) ^ 2 / (2 * (v θ i / 2) ^ 2)) :=
        fisherInfo_gaussianReal_locationScale (hm_im i) ((hv i).div_const 2) (half_pos (hv_pos i))
      have hv_nn : 0 ≤ v θ i / 2 := (half_pos (hv_pos i)).le
      rw [(hsc_re i).fisherInfo_prod (hsc_im i), hre_f, him_f,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        loc_fisher_pair_sum_eq (m' i) (hv_pos i).ne' (v' i)]
    simp_rw [hterm]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := (hv_pos i).le; positivity]
  refine ⟨hpush.congr_nhds h_fam ?_, hfi⟩
  let u_pair := fun i : ι ↦ ((hsc_re i).memLp_prod_add (hsc_im i)).toLp
    (fun p : ℝ × ℝ ↦
      gaussianRealLocationScaleScore (m θ i).re (m' i).re (v θ i / 2) (v' i / 2) p.1 +
      gaussianRealLocationScaleScore (m θ i).im (m' i).im (v θ i / 2) (v' i / 2) p.2)
  let upi := (memLp_pi_sum_hetero_sb hsc_pair).toLp
    (fun ω : ι → ℝ × ℝ ↦ ∑ i : ι, u_pair i (ω i))
  have hcoord : ∀ᶠ ω in ae (Measure.pi fun j : ι ↦ P_pair j θ), ∀ i : ι,
      u_pair i (ω i) = gaussianRealLocationScaleScoreFun (m θ i).re (m' i).re (v θ i / 2)
        (v' i / 2) (ω i).1 + gaussianRealLocationScaleScoreFun (m θ i).im (m' i).im
          (v θ i / 2) (v' i / 2) (ω i).2 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hp_ae : (u_pair i : ℝ × ℝ → ℝ) =ᵐ[P_pair i θ] fun p : ℝ × ℝ ↦
        gaussianRealLocationScaleScoreFun (m θ i).re (m' i).re (v θ i / 2) (v' i / 2) p.1 +
          gaussianRealLocationScaleScoreFun (m θ i).im (m' i).im (v θ i / 2) (v' i / 2) p.2 := by
      have hre_ae := (measurePreserving_fst (μ := P_re i θ)
        (ν := P_im i θ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_gaussianRealLocationScaleScore (m θ i).re (m' i).re (v θ i / 2) (v' i / 2))
      have him_ae := (measurePreserving_snd (μ := P_re i θ)
        (ν := P_im i θ)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_gaussianRealLocationScaleScore (m θ i).im (m' i).im (v θ i / 2) (v' i / 2))
      filter_upwards [MemLp.coeFn_toLp ((hsc_re i).memLp_prod_add (hsc_im i)),
        hre_ae, him_ae] with p hp0 hp1 hp2
      simp only [Function.comp_apply] at hp1 hp2
      rw [hp0, hp1, hp2, gaussianRealLocationScaleScoreFun_apply,
        gaussianRealLocationScaleScoreFun_apply]
    exact (measurePreserving_eval (fun j : ι ↦ P_pair j θ)
      i).quasiMeasurePreserving.ae_eq_comp hp_ae
  have hupi_ae : (upi : (ι → ℝ × ℝ) → ℝ) =ᵐ[Measure.pi fun i : ι ↦ P_pair i θ]
      fun ω : ι → ℝ × ℝ ↦ ∑ i : ι,
        (2 * (star (m' i) * (⟨(ω i).1, (ω i).2⟩ - m θ i)).re / v θ i +
          v' i * (‖⟨(ω i).1, (ω i).2⟩ - m θ i‖ ^ 2 / v θ i - 1) / v θ i) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_pi_sum_hetero_sb hsc_pair), hcoord] with ω h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦
      (h2 i).trans (loc_score_pair_sum_eq (m θ i) (m' i) (hv_pos i).ne' (v' i) (ω i).1 (ω i).2)
  have hmp := measurePreserving_symm_map_loc (Measure.pi fun i : ι ↦ P_pair i θ) e
  have hpull : (scoreMapMeasurableEquiv _ e upi : (ι → ℂ) → ℝ) =ᵐ[
      (Measure.pi fun i : ι ↦ P_pair i θ).map e]
      properComplexGaussianDiagScoreFun (m θ) m' (v θ) v' := by
    filter_upwards [coeFn_scoreMapMeasurableEquiv _ e upi,
      hmp.quasiMeasurePreserving.ae_eq_comp hupi_ae] with z hz1 hz2
    dsimp only [Function.comp_apply] at hz2
    rw [hz1, hz2, properComplexGaussianDiagScoreFun_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzi : (⟨(e.symm z i).1, (e.symm z i).2⟩ : ℂ) = z i := Complex.eta (z i)
    rw [hzi]
  have hrhs : properComplexGaussianDiagScoreFun (m θ) m' (v θ) v' =ᵐ[
      (Measure.pi fun i : ι ↦ P_pair i θ).map e]
      properComplexGaussianDiagScore (m θ) m' (v θ) v' := by
    rw [hθ_eq]; exact (coeFn_properComplexGaussianDiagScore (m θ) m' (v θ) v').symm
  exact hpull.trans hrhs

/-- Quadratic-mean differentiability (`HasScoreAt`) for a diagonal proper complex Gaussian family
`t ↦ CN(m t, diag(v t))` whenever `0 < v θ i` for all `i`. -/
theorem hasScoreAt_properComplexGaussian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    HasScoreAt
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ
      (properComplexGaussianDiagScore (m θ) m' (v θ) v') :=
  (hasScoreAt_and_fisherInfo_diag_aux hm hv hv_pos).1

/-- Extended-real Fisher information for a diagonal proper complex Gaussian family
`t ↦ CN(m t, diag(v t))` at `θ` (`0 < v θ i`):
`∑ i, (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2)`. -/
theorem fisherInfo_properComplexGaussian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    fisherInfo
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ =
      ENNReal.ofReal (∑ i : ι, (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2)) :=
  (hasScoreAt_and_fisherInfo_diag_aux hm hv hv_pos).2

/-- Real-valued Fisher information of a diagonal proper complex Gaussian curve. -/
theorem toReal_fisherInfo_properComplexGaussian_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ → ι → ℂ} {m' : ι → ℂ} {v : ℝ → ι → ℝ} {v' : ι → ℝ} {θ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ)
    (hv : ∀ i : ι, HasDerivAt (fun t ↦ v t i) (v' i) θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    (fisherInfo
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ)))
      θ).toReal = ∑ i : ι, (2 * ‖m' i‖ ^ 2 / v θ i + v' i ^ 2 / v θ i ^ 2) := by
  rw [fisherInfo_properComplexGaussian_diag hm hv hv_pos,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by have := (hv_pos i).le; positivity)]

private lemma norm_properComplexGaussianDiagScore_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m' : ι → ℂ} {v₁ v₂ v' : ι → ℝ} (hm : m₁ = m₂) (hv : v₁ = v₂) :
    ‖properComplexGaussianDiagScore m₁ m' v₁ v'‖ = ‖properComplexGaussianDiagScore m₂ m' v₂ v'‖ :=
  by subst hm hv; rfl

/-- Squared $L^2(\mathcal{CN}(m, \mathrm{diag}(v)))$ norm of `properComplexGaussianDiagScore`
when `∀ i, 0 < v i`. -/
theorem norm_sq_properComplexGaussianDiagScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m m' : ι → ℂ} {v v' : ι → ℝ} (hv : ∀ i : ι, 0 < v i) :
    ‖properComplexGaussianDiagScore m m' v v'‖ ^ 2 =
      ∑ i : ι, (2 * ‖m' i‖ ^ 2 / v i + v' i ^ 2 / v i ^ 2) := by
  let mt : ℝ → ι → ℂ := fun t ↦ m + t • m'
  let vt : ℝ → ι → ℝ := fun t ↦ v + t • v'
  have hm_d (i : ι) : HasDerivAt (fun t ↦ mt t i) (m' i) 0 := by
    simpa [mt] using ((Complex.ofRealCLM.hasDerivAt (x := 0)).smul_const (m' i)).const_add (m i)
  have hv_d (i : ι) : HasDerivAt (fun t ↦ vt t i) (v' i) 0 := by
    simpa [vt] using ((hasDerivAt_id (0 : ℝ)).smul_const (v' i)).const_add (v i)
  have hv0 : ∀ i : ι, 0 < vt 0 i := fun i ↦ by simpa [vt] using hv i
  have hm_eq : mt 0 = m := by simp [mt]
  have hv_eq : vt 0 = v := by simp [vt]
  have h1 := (hasScoreAt_properComplexGaussian_diag hm_d hv_d hv0).fisherInfo_eq
  have h2 := fisherInfo_properComplexGaussian_diag hm_d hv_d hv0
  rw [h1, norm_properComplexGaussianDiagScore_congr hm_eq hv_eq] at h2
  simp only [vt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ by have := (hv i).le; positivity)).mp h2

/-- Exact $L^2(\mathcal{CN}(m, \mathrm{diag}(v)))$ inner product of two diagonal complex
Gaussian scores via polarization (`∀ i, 0 < v i`). -/
theorem inner_properComplexGaussianDiagScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m m₁' m₂' : ι → ℂ} {v v₁' v₂' : ι → ℝ} (hv : ∀ i : ι, 0 < v i) :
    ⟪properComplexGaussianDiagScore m m₁' v v₁',
        properComplexGaussianDiagScore m m₂' v v₂'⟫_ℝ =
      ∑ i : ι, (2 * (star (m₁' i) * m₂' i).re / v i + v₁' i * v₂' i / v i ^ 2) := by
  let u₁ := properComplexGaussianDiagScore m m₁' v v₁'
  let u₂ := properComplexGaussianDiagScore m m₂' v v₂'
  have hadd : u₁ + u₂ = properComplexGaussianDiagScore m (m₁' + m₂') v (v₁' + v₂') :=
    (properComplexGaussianDiagScore_add m m₁' m₂' v v₁' v₂').symm
  have hsub : u₁ - u₂ = properComplexGaussianDiagScore m (m₁' - m₂') v (v₁' - v₂') := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ u₂,
      ← neg_one_smul ℝ m₂', ← neg_one_smul ℝ v₂', ← properComplexGaussianDiagScore_smul (-1),
      ← properComplexGaussianDiagScore_add]
  have hpol : 4 * ⟪u₁, u₂⟫_ℝ = ‖u₁ + u₂‖ ^ 2 - ‖u₁ - u₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  rw [hadd, hsub, norm_sq_properComplexGaussianDiagScore hv,
    norm_sq_properComplexGaussianDiagScore hv, ← Finset.sum_sub_distrib] at hpol
  have hsum : (∑ i : ι, ((2 * ‖(m₁' + m₂') i‖ ^ 2 / v i + (v₁' + v₂') i ^ 2 / v i ^ 2) -
      (2 * ‖(m₁' - m₂') i‖ ^ 2 / v i + (v₁' - v₂') i ^ 2 / v i ^ 2))) =
      4 * ∑ i : ι, (2 * (star (m₁' i) * m₂' i).re / v i + v₁' i * v₂' i / v i ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp [(hv i).ne']; ring
  linarith

/-- Continuous linear score operator in the diagonal proper complex Gaussian case. -/
def properComplexGaussianDiagScoreOp {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (v : ι → ℝ)
    (m' : E →L[ℝ] (ι → ℂ)) (v' : E →L[ℝ] (ι → ℝ)) :
    E →L[ℝ] Lp ℝ 2 (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))) :=
  ∑ i : ι,
    (((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
      m').smulRight (properComplexGaussianDiagScore m (Pi.single i 1) v 0) +
    ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
      m').smulRight (properComplexGaussianDiagScore m (Pi.single i Complex.I) v 0) +
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp v').smulRight
      (properComplexGaussianDiagScore m 0 v (Pi.single i 1)))

/-- Definitional unfolding of `properComplexGaussianDiagScoreOp`. -/
lemma properComplexGaussianDiagScoreOp_def {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (v : ι → ℝ)
    (m' : E →L[ℝ] (ι → ℂ)) (v' : E →L[ℝ] (ι → ℝ)) :
    properComplexGaussianDiagScoreOp m v m' v' =
      ∑ i : ι,
        (((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
          m').smulRight (properComplexGaussianDiagScore m (Pi.single i 1) v 0) +
        ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)).comp
          m').smulRight (properComplexGaussianDiagScore m (Pi.single i Complex.I) v 0) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp v').smulRight
          (properComplexGaussianDiagScore m 0 v (Pi.single i 1))) := by rfl

private lemma properComplexGaussianDiagScore_zero_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) (v : ι → ℝ) :
    properComplexGaussianDiagScore m 0 v 0 = 0 := by
  simpa using properComplexGaussianDiagScore_smul (0 : ℝ) m 0 v 0

/-- Evaluation of `properComplexGaussianDiagScoreOp` on `d : E`. -/
@[simp, grind =]
theorem properComplexGaussianDiagScoreOp_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ι → ℂ) (v : ι → ℝ)
    (m' : E →L[ℝ] (ι → ℂ)) (v' : E →L[ℝ] (ι → ℝ)) (d : E) :
    properComplexGaussianDiagScoreOp m v m' v' d =
      properComplexGaussianDiagScore m (m' d) v (v' d) := by
  rw [properComplexGaussianDiagScoreOp_def, FunLike.coe_sum, Finset.sum_apply]
  let f : ι → Lp ℝ 2 (properComplexGaussianMeasure m (Matrix.diagonal fun i ↦ (v i : ℂ))) :=
    fun i ↦ properComplexGaussianDiagScore m (Pi.single i (m' d i)) v (Pi.single i (v' d i))
  have hterm (i : ι) :
      ((m' d i).re • properComplexGaussianDiagScore m (Pi.single i 1) v 0 +
        (m' d i).im • properComplexGaussianDiagScore m (Pi.single i Complex.I) v 0 +
        v' d i • properComplexGaussianDiagScore m 0 v (Pi.single i 1)) = f i := by
    rw [← properComplexGaussianDiagScore_smul, ← properComplexGaussianDiagScore_smul,
      ← properComplexGaussianDiagScore_smul, ← properComplexGaussianDiagScore_add,
      ← properComplexGaussianDiagScore_add]
    congr 1
    · ext j; by_cases hj : j = i
      · subst hj; simp [Complex.real_smul, Complex.re_add_im]
      · simp [hj]
    · ext j; by_cases hj : j = i <;> simp [hj]
  change (∑ i : ι, ((m' d i).re • properComplexGaussianDiagScore m (Pi.single i 1) v 0 +
      (m' d i).im • properComplexGaussianDiagScore m (Pi.single i Complex.I) v 0 +
      v' d i • properComplexGaussianDiagScore m 0 v (Pi.single i 1))) = _
  simp_rw [hterm]
  suffices ∀ s : Finset ι, (∑ i ∈ s, f i) =
      properComplexGaussianDiagScore m (fun j ↦ if j ∈ s then m' d j else 0) v
        (fun j ↦ if j ∈ s then v' d j else 0) by
    simpa using this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using (properComplexGaussianDiagScore_zero_tangent m v).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← properComplexGaussianDiagScore_add]
    congr 1 <;> ext j <;> by_cases hj : j = i <;> simp [hj, Finset.mem_insert, hi]

private lemma hasDirectionalScoreAt_of_diag_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Measure (ι → ℂ)} {m₀ m₁ m' : ι → ℂ} {v₀ v₁ v' : ι → ℝ} (hm : m₀ = m₁)
    (hv : v₀ = v₁)
    (h : IsProbabilityMeasure
        (properComplexGaussianMeasure m₀ (Matrix.diagonal fun i ↦ (v₀ i : ℂ))) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq
          (properComplexGaussianMeasure m₀ (Matrix.diagonal fun i ↦ (v₀ i : ℂ))) (Q t) t
          (properComplexGaussianDiagScore m₀ m' v₀ v')) (𝓝[≠] 0) (𝓝 0)) :
    IsProbabilityMeasure (properComplexGaussianMeasure m₁ (Matrix.diagonal fun i ↦ (v₁ i : ℂ))) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t)) ∧ Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 *
        MeasureTheory.dqmRemainderSq
          (properComplexGaussianMeasure m₁ (Matrix.diagonal fun i ↦ (v₁ i : ℂ))) (Q t) t
          (properComplexGaussianDiagScore m₁ m' v₁ v')) (𝓝[≠] 0) (𝓝 0) := by
  subst hm hv; exact h

/-- Multi-parameter `HasLinearScoreOpAt` for a Fréchet-differentiable diagonal proper complex
Gaussian family `x ↦ CN(m x, diag(v x))` whenever `∀ i, 0 < v θ i`. -/
theorem hasLinearScoreOpAt_properComplexGaussian_diag {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → ι → ℂ} {m' : E →L[ℝ] (ι → ℂ)}
    {v : E → ι → ℝ} {v' : E →L[ℝ] (ι → ℝ)} {θ : E}
    (hm : HasFDerivAt m m' θ) (hv : HasFDerivAt v v' θ) (hv_pos : ∀ i : ι, 0 < v θ i) :
    HasLinearScoreOpAt
      (fun x ↦ properComplexGaussianMeasure (m x) (Matrix.diagonal fun i ↦ (v x i : ℂ))) θ
      (properComplexGaussianDiagScoreOp (m θ) (v θ) m' v') := by
  rw [hasLinearScoreOpAt_iff]; intro d
  have hline : HasDerivAt (fun t : ℝ ↦ θ + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add θ
  have hm_d (i : ι) : HasDerivAt (fun t : ℝ ↦ m (θ + t • d) i) (m' d i) (0 : ℝ) :=
    hasDerivAt_pi.mp (hm.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) i
  have hv_d (i : ι) : HasDerivAt (fun t : ℝ ↦ v (θ + t • d) i) (v' d i) (0 : ℝ) :=
    hasDerivAt_pi.mp (hv.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) i
  have hsc := hasScoreAt_iff.mp
    (hasScoreAt_properComplexGaussian_diag hm_d hv_d (fun i ↦ by simpa using hv_pos i))
  rw [hasDirectionalScoreAt_iff, properComplexGaussianDiagScoreOp_apply]
  exact hasDirectionalScoreAt_of_diag_eq (congrArg m (by simp)) (congrArg v (by simp))
    ⟨hsc.1, by simpa only [zero_add] using hsc.2.1, by simpa only [zero_add] using hsc.2.2⟩

/-- Closed-form Fisher bilinear form of `properComplexGaussianDiagScoreOp` (`∀ i, 0 < v i`). -/
theorem fisherBilin_properComplexGaussianDiagScoreOp {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ι → ℂ} {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i)
    (m' : E →L[ℝ] (ι → ℂ)) (v' : E →L[ℝ] (ι → ℝ)) (d₁ d₂ : E) :
    fisherBilin (properComplexGaussianDiagScoreOp m v m' v') d₁ d₂ =
      ∑ i : ι, (2 * (star (m' d₁ i) * m' d₂ i).re / v i + v' d₁ i * v' d₂ i / v i ^ 2) := by
  rw [fisherBilin_apply, properComplexGaussianDiagScoreOp_apply,
    properComplexGaussianDiagScoreOp_apply, inner_properComplexGaussianDiagScore hv]

/-- Closed-form coordinate Fisher information matrix of `properComplexGaussianDiagScoreOp`. -/
theorem fisherMatrix_properComplexGaussianDiagScoreOp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {m : ι → ℂ} {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i)
    (m' : (κ → ℝ) →L[ℝ] (ι → ℂ)) (v' : (κ → ℝ) →L[ℝ] (ι → ℝ)) (a b : κ) :
    fisherMatrix (properComplexGaussianDiagScoreOp m v m' v') a b =
      ∑ i : ι, (2 * (star (m' (Pi.single a 1) i) * m' (Pi.single b 1) i).re / v i +
        v' (Pi.single a 1) i * v' (Pi.single b 1) i / v i ^ 2) := by
  rw [fisherMatrix_apply, properComplexGaussianDiagScoreOp_apply,
    properComplexGaussianDiagScoreOp_apply, inner_properComplexGaussianDiagScore hv]

end DiagonalQMD

/-! ### Zero-Variance Dirac Singularity -/

section ZeroVarianceSingularity

/-- Zero-variance Dirac singularity for diagonal proper complex Gaussians: if `v θ i₀ = 0` and
`m' i₀ ≠ 0`, then `t ↦ CN(m t, diag(v t))` has infinite Fisher information at `θ`. -/
theorem fisherInfo_properComplexGaussian_diag_zero_var_eq_top {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℝ → ι → ℂ} {m' : ι → ℂ} {v : ℝ → ι → ℝ} {θ : ℝ}
    (hm : ∀ i : ι, HasDerivAt (fun t ↦ m t i) (m' i) θ) {i₀ : ι}
    (hm' : m' i₀ ≠ 0) (hv : v θ i₀ = 0) :
    fisherInfo
      (fun t ↦ properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ = ∞ :=
  by
  refine fisherInfo_of_not_exists_hasScoreAt fun ⟨u, hu⟩ ↦ ?_
  let S_set : Set (ι → ℂ) := {z | z i₀ = m θ i₀}
  have hS : MeasurableSet S_set := measurableSet_eq_fun (measurable_pi_apply i₀) measurable_const
  let f : (ι → ℂ) → ℝ := S_set.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hf_bdd : ∃ M : ℝ, ∀ z, |f z| ≤ M := ⟨1, fun z ↦ by
    dsimp [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num⟩
  have hcont : ContinuousAt (fun t ↦ ∫ z, f z ∂
      properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ))) θ :=
    (hu.hasDerivAt_integral_of_bdd hf_meas hf_bdd).continuousAt
  have h_ae_eq_dirac (t : ℝ) (ht : v t i₀ = 0)
      (hpsd : (Matrix.diagonal fun i ↦ (v t i : ℂ)).PosSemidef) :
      ∫ z, f z ∂properComplexGaussianMeasure (m t) (Matrix.diagonal fun i ↦ (v t i : ℂ)) =
        if m t i₀ = m θ i₀ then 1 else 0 := by
    let p : (ι → ℂ) → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![(z i₀).re, (z i₀).im]
    let wθ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(m θ i₀).re, (m θ i₀).im]
    let wt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(m t i₀).re, (m t i₀).im]
    let q_ind : EuclideanSpace ℝ (Fin 2) → ℝ := ({wθ} : Set _).indicator 1
    have hfq (z : ι → ℂ) : f z = q_ind (p z) := by
      have heq : z i₀ = m θ i₀ ↔ p z = wθ := by
        refine ⟨fun hz ↦ by simp [p, wθ, hz], fun hz ↦ Complex.ext ?_ ?_⟩
        · simpa [p, wθ] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
        · simpa [p, wθ] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hz
      simp only [f, q_ind, S_set, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Pi.one_apply, heq]
    simp_rw [hfq]
    have hq_meas : Measurable q_ind :=
      measurable_const.indicator (measurableSet_singleton _)
    have hp_meas : Measurable p := by fun_prop
    rw [← integral_map hp_meas.aemeasurable hq_meas.aestronglyMeasurable,
      map_finTwo_re_im_eval_properComplexGaussianMeasure (m t) hpsd i₀]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, ht, zero_div, zero_smul,
      multivariateGaussian_zero_right]
    rw [integral_dirac' q_ind wt hq_meas.stronglyMeasurable]
    have hmt_iff : m t i₀ = m θ i₀ ↔ wt = wθ := by
      refine ⟨fun h ↦ by simp [wt, wθ, h], fun h ↦ Complex.ext ?_ ?_⟩
      · simpa [wt, wθ] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
      · simpa [wt, wθ] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp only [q_ind, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, hmt_iff]
  have hval_θ : ∫ z, f z ∂properComplexGaussianMeasure (m θ)
      (Matrix.diagonal fun i ↦ (v θ i : ℂ)) = 1 := by
    by_cases hpsd : (Matrix.diagonal fun i ↦ (v θ i : ℂ)).PosSemidef
    · simp [h_ae_eq_dirac θ hv hpsd]
    · rw [properComplexGaussianMeasure_of_not_posSemidef _ hpsd,
        integral_dirac' f _ hf_meas.stronglyMeasurable]
      simp [f, S_set]
  have hlim₁ : Tendsto (fun t ↦ ∫ z, f z ∂properComplexGaussianMeasure (m t)
      (Matrix.diagonal fun i ↦ (v t i : ℂ))) (𝓝[≠] θ) (𝓝 1) :=
    hval_θ ▸ hcont.continuousWithinAt
  have hne_slope := (hasDerivAt_iff_tendsto_slope.mp (hm i₀)).eventually_ne hm'
  have hlim₀ : Tendsto (fun t ↦ ∫ z, f z ∂properComplexGaussianMeasure (m t)
      (Matrix.diagonal fun i ↦ (v t i : ℂ))) (𝓝[≠] θ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne_slope] with t ht
    have hmt : m t i₀ ≠ m θ i₀ := fun heq ↦ ht (by simp [slope_def_module, heq])
    by_cases hpsd : (Matrix.diagonal fun i ↦ (v t i : ℂ)).PosSemidef
    · have hvt : 0 ≤ v t i₀ := by
        simpa [Complex.nonneg_iff] using
          (Matrix.posSemidef_diagonal_iff.mp hpsd i₀)
      rcases eq_or_lt_of_le hvt with hv0 | hv_gt
      · simp [h_ae_eq_dirac t hv0.symm hpsd, hmt]
      · let p : (ι → ℂ) → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![(z i₀).re, (z i₀).im]
        let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(m θ i₀).re, (m θ i₀).im]
        let q_ind : EuclideanSpace ℝ (Fin 2) → ℝ := ({w₀} : Set _).indicator 1
        have hfq (z : ι → ℂ) : f z = q_ind (p z) := by
          have heq : z i₀ = m θ i₀ ↔ p z = w₀ := by
            refine ⟨fun hz ↦ by simp [p, w₀, hz], fun hz ↦ Complex.ext ?_ ?_⟩
            · simpa [p, w₀] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
            · simpa [p, w₀] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hz
          simp only [f, S_set, q_ind, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Pi.one_apply, heq]
        have hq_meas : Measurable q_ind :=
          measurable_const.indicator (measurableSet_singleton _)
        have hS_pos : (((v t i₀ / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
          Matrix.PosDef.one.smul (half_pos hv_gt)
        have hsing : (multivariateGaussian (WithLp.toLp 2 ![(m t i₀).re, (m t i₀).im])
            (((v t i₀ / 2) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) {w₀} = 0 := by
          rw [multivariateGaussian_eq_withDensity hS_pos,
            withDensity_apply _ (measurableSet_singleton w₀)]
          exact setLIntegral_measure_zero {w₀} _ (measure_singleton w₀)
        simp_rw [hfq]
        rw [← integral_map (by fun_prop) hq_meas.aestronglyMeasurable,
          map_finTwo_re_im_eval_properComplexGaussianMeasure (m t) hpsd i₀,
          Matrix.diagonal_apply_eq, Complex.ofReal_re]
        dsimp only [q_ind]
        rw [integral_indicator_one (measurableSet_singleton w₀)]
        simp [Measure.real, hsing]
    · rw [properComplexGaussianMeasure_of_not_posSemidef _ hpsd,
        integral_dirac' f _ hf_meas.stronglyMeasurable]
      simp [f, S_set, hmt]
  exact one_ne_zero (tendsto_nhds_unique hlim₁ hlim₀)

end ZeroVarianceSingularity

end InformationTheory

end
