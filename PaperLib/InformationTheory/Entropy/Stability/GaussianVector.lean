module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Multivariate Gaussian Entropy, Characteristic-Function Pinsker Bounds, and Additive Channels

This module establishes the core multivariate Gaussian differential entropy and mutual information
identities underlying entropy stability and soft-doubling arguments:

1. **Multivariate Gaussian differential entropy**: integrability of `p * log ∘ p` and exact closed
   form `shannonDiffEntropy (multivariateGaussianPDFReal m Q) = (1 / 2) * log ((2πe)^d * det Q)`
   for any positive-definite covariance matrix `Q`.
2. **Pinsker-to-characteristic-function bounds**: total-variation control of bounded Bochner
   integrals, exact `L¹` density formula for `etvDist` between two density-presented measures (and
   between a joint density and the product of its marginal densities), and the Pinsker-to-`charFun`
   inequality in both unconditional `ℝ≥0∞` and guarded `ℝ` forms.
3. **Additive Gaussian channel mutual information and entropy monotonicity**: integrability of
   `p_Y * log ∘ p_Y` for `Y = X + Z` with `X ∈ L²` independent of `Z ~ N(0, Q_Z)` (`Q_Z > 0`),
   the identity `I(X; X + Z) = h(X + Z) - h(Z)`, convolution differential-entropy monotonicity
   `shannonDiffEntropy_conv_ge_left` via Jensen's inequality on `t ↦ t * log t`, and noise-addition
   mutual-information contraction `mutualInfoRV_add_noise_le`.

## Main results

- `PaperLib.InformationTheory.isProbabilityDensity_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.integrable_mul_log_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.shannonDiffEntropy_multivariateGaussianPDFReal_fintype`,
  `PaperLib.InformationTheory.shannonDiffEntropy_multivariateGaussianPDFReal`.
- `PaperLib.InformationTheory.norm_integral_sub_integral_le_mul_etvDist`,
  `PaperLib.InformationTheory.etvDist_withDensity_ofReal_eq_integral_abs_sub`,
  `PaperLib.InformationTheory.etvDist_prod_density_eq_integral_abs_sub`,
  `PaperLib.InformationTheory.etvDist_prod_volume_eq_integral_abs_sub`,
  `PaperLib.InformationTheory.norm_charFun_sub_mul_le_etvDist`,
  `PaperLib.InformationTheory.ofReal_sq_norm_charFun_sub_mul_le_two_mul_mutualInfo`,
  `PaperLib.InformationTheory.norm_charFun_sub_mul_le_sqrt_two_mul_mutualInfo`.
- `PaperLib.InformationTheory.isProbabilityDensity_integral_sub`,
  `PaperLib.InformationTheory.integrable_mul_log_conv_multivariateGaussianPDFReal`,
  `PaperLib.InformationTheory.mutualInfoRV_add_gaussian_eq_shannonDiffEntropy_sub`,
  `PaperLib.InformationTheory.shannonDiffEntropy_add_gaussian_ge`,
  `PaperLib.InformationTheory.shannonDiffEntropy_conv_ge_left`,
  `PaperLib.InformationTheory.mutualInfoRV_add_noise_le_of_indepFun`,
  `PaperLib.InformationTheory.mutualInfoRV_add_noise_le`.

## References

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006 (ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`).
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007
  (ISBN `978-3-540-34513-8`, DOI `10.1007/978-3-540-34514-5`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. Multivariate Gaussian differential entropy -/

section MultivariateGaussianEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma multivariateGaussian_eq_withDensity_ofReal (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    multivariateGaussian m Q =
      volume.withDensity fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal m Q x) := by
  rw [multivariateGaussian_eq_withDensity hQ m, multivariateGaussianPDF_def]

/-- For a positive-definite covariance matrix `Q`, `multivariateGaussianPDFReal m Q` is a Lebesgue
probability density on `EuclideanSpace ℝ ι`. -/
theorem isProbabilityDensity_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    IsProbabilityDensity (multivariateGaussianPDFReal m Q) := by
  have hmeas : AEMeasurable (multivariateGaussianPDFReal m Q) volume :=
    (measurable_multivariateGaussianPDFReal m Q).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal m Q :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg m Q)
  have hlaw := multivariateGaussian_eq_withDensity_ofReal m hQ
  refine ⟨multivariateGaussianPDFReal_nonneg m Q,
    TauCeti.Probability.integrable_of_eq_withDensity hlaw hmeas hnn, ?_⟩
  have h1 : ∫ _, (1 : ℝ) ∂(multivariateGaussian m Q) = 1 := by simp
  rw [hlaw, TauCeti.Probability.integral_withDensity_ofReal hmeas hnn] at h1
  simpa using h1

private lemma mul_log_multivariateGaussianPDFReal_eq (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m Q x * Real.log (multivariateGaussianPDFReal m Q x) =
      (-((Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log Q.det)) *
          multivariateGaussianPDFReal m Q x -
        2⁻¹ * (⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x) := by
  have hdet : 0 < Q.det := hQ.det_pos
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow (by positivity), Real.log_rpow hdet, Real.log_exp]
  ring

private lemma integrable_quad_mul_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable
      (fun x ↦ ⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x)
      volume := by
  have hmeas : AEMeasurable (multivariateGaussianPDFReal m Q) volume :=
    (measurable_multivariateGaussianPDFReal m Q).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal m Q :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg m Q)
  have hquad_P : Integrable (fun x ↦ ⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫)
      (multivariateGaussian m Q) :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id Q⁻¹ m
  rw [multivariateGaussian_eq_withDensity_ofReal m hQ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn] at hquad_P
  exact hquad_P.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])

/-- For a positive-definite covariance matrix `Q`, `p * log ∘ p` is Lebesgue-integrable for
`p = multivariateGaussianPDFReal m Q`. -/
theorem integrable_mul_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal m Q x * Real.log (multivariateGaussianPDFReal m Q x)) volume := by
  have hquad_vol := integrable_quad_mul_multivariateGaussianPDFReal m hQ
  have hdens := isProbabilityDensity_multivariateGaussianPDFReal m hQ
  have hrew : (fun x ↦ multivariateGaussianPDFReal m Q x *
        Real.log (multivariateGaussianPDFReal m Q x)) =
      fun x ↦ (-((Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log Q.det)) *
          multivariateGaussianPDFReal m Q x -
        2⁻¹ * (⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x) :=
    funext (mul_log_multivariateGaussianPDFReal_eq m hQ)
  rw [hrew]
  exact (hdens.integrable.const_mul _).sub (hquad_vol.const_mul _)

/-- Closed-form Euclidean Shannon differential entropy of a nondegenerate multivariate Gaussian on
`EuclideanSpace ℝ ι`. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal_fintype (m : EuclideanSpace ℝ ι)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    shannonDiffEntropy (multivariateGaussianPDFReal m Q) =
      (1 / 2 : ℝ) * Real.log ((2 * π * Real.exp 1) ^ Fintype.card ι * Q.det) := by
  have hmeas : AEMeasurable (multivariateGaussianPDFReal m Q) volume :=
    (measurable_multivariateGaussianPDFReal m Q).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal m Q :=
    ae_of_all _ (multivariateGaussianPDFReal_nonneg m Q)
  have hdens := isProbabilityDensity_multivariateGaussianPDFReal m hQ
  have hquad_vol := integrable_quad_mul_multivariateGaussianPDFReal m hQ
  have htrace : ∫ x, ⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x =
      (Fintype.card ι : ℝ) := by
    have hint_eq : ∫ x, ⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x =
        ∫ x, ⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ ∂(multivariateGaussian m Q) := by
      rw [multivariateGaussian_eq_withDensity_ofReal m hQ,
        TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [smul_eq_mul, mul_comm]
    rw [hint_eq,
      integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hQ.inv.isHermitian m,
      integral_id_multivariateGaussian, covMatrix_multivariateGaussian m hQ.posSemidef,
      Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'), Matrix.trace_one,
      sub_self, map_zero, inner_zero_right, add_zero]
  have hrew : (fun x ↦ multivariateGaussianPDFReal m Q x *
        Real.log (multivariateGaussianPDFReal m Q x)) =
      fun x ↦ (-((Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log Q.det)) *
          multivariateGaussianPDFReal m Q x -
        2⁻¹ * (⟪x - m, Q⁻¹.toEuclideanLin (x - m)⟫ * multivariateGaussianPDFReal m Q x) :=
    funext (mul_log_multivariateGaussianPDFReal_eq m hQ)
  rw [shannonDiffEntropy_def, hrew,
    integral_sub (hdens.integrable.const_mul _) (hquad_vol.const_mul _),
    integral_const_mul, integral_const_mul, hdens.integral_eq_one, htrace, mul_one]
  have hdet : 0 < Q.det := hQ.det_pos
  rw [Real.log_mul (by positivity) hdet.ne', Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Closed-form Euclidean Shannon differential entropy of a nondegenerate multivariate Gaussian on
`EuclideanSpace ℝ (Fin d)`. -/
theorem shannonDiffEntropy_multivariateGaussianPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    shannonDiffEntropy (multivariateGaussianPDFReal m Q) =
      (1 / 2 : ℝ) * Real.log ((2 * π * Real.exp 1) ^ d * Q.det) := by
  simpa using shannonDiffEntropy_multivariateGaussianPDFReal_fintype m hQ

end MultivariateGaussianEntropy

/-! ### 2. Total-variation and Pinsker-to-characteristic-function bounds -/

section PinskerCharFun

/-- Total variation distance bounds the norm difference of Bochner integrals of any bounded
measurable function between two finite measures:
`‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ C * (etvDist μ ν).toReal`. -/
theorem norm_integral_sub_integral_le_mul_etvDist {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → F}
    (hfμ : AEStronglyMeasurable f μ) (hfν : AEStronglyMeasurable f ν)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ C * (etvDist μ ν).toReal := by
  let r := μ.rnDeriv ν
  let s := μ.singularPart ν
  have hrs : μ = ν.withDensity r + s := (Measure.rnDeriv_add_singularPart μ ν).symm
  have hs_le : s ≤ μ := Measure.singularPart_le μ ν
  have hr_le : ν.withDensity r ≤ μ := Measure.withDensity_rnDeriv_le μ ν
  have hf_wd : AEStronglyMeasurable f (ν.withDensity r) := hfμ.mono_measure hr_le
  have hf_s : AEStronglyMeasurable f s := hfμ.mono_measure hs_le
  have hfin_wd : IsFiniteMeasure (ν.withDensity r) := isFiniteMeasure_of_le μ hr_le
  have hfin_s : IsFiniteMeasure s := isFiniteMeasure_of_le μ hs_le
  have hint_wd : Integrable f (ν.withDensity r) :=
    Integrable.of_bound hf_wd C (ae_of_all _ hC)
  have hint_s : Integrable f s := Integrable.of_bound hf_s C (ae_of_all _ hC)
  have hint_ν : Integrable f ν := Integrable.of_bound hfν C (ae_of_all _ hC)
  have h_r_lt : ∀ᵐ x ∂ν, r x < ⊤ := Measure.rnDeriv_lt_top μ ν
  have h_r_int : Integrable (fun x ↦ ((r x).toReal - 1) • f x) ν := by
    have hnorm : Integrable (fun x ↦ |(r x).toReal - 1| * C) ν :=
      ((Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs).mul_const C
    refine Integrable.mono' hnorm ?_ ?_
    · exact ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.sub
        measurable_const).aestronglyMeasurable.smul hfν
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have hint_eq : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, ((r x).toReal - 1) • f x ∂ν + ∫ x, f x ∂s := by
    conv_lhs => rw [hrs]
    rw [integral_add_measure hint_wd hint_s,
      integral_withDensity_eq_integral_toReal_smul₀ (Measure.measurable_rnDeriv μ ν).aemeasurable
        h_r_lt]
    have hsub : ∫ x, (r x).toReal • f x ∂ν - ∫ x, f x ∂ν =
        ∫ x, ((r x).toReal - 1) • f x ∂ν := by
      have hwd_int : Integrable (fun x ↦ (r x).toReal • f x) ν := by
        rw [← integrable_withDensity_iff_integrable_smul₀'
          (Measure.measurable_rnDeriv μ ν).aemeasurable h_r_lt]
        exact hint_wd
      rw [← integral_sub hwd_int hint_ν]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [sub_smul, one_smul]
    rw [add_sub_right_comm, hsub]
  rw [hint_eq]
  have h1 : ‖∫ x, ((r x).toReal - 1) • f x ∂ν‖ ≤ C * ∫ x, |1 - (r x).toReal| ∂ν := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_ fun x ↦ ?_
    · exact h_r_int.norm
    · exact ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs.const_mul C
    · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm (r x).toReal 1, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  have h2 : ‖∫ x, f x ∂s‖ ≤ C * s.real Set.univ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst : Integrable (fun _ : α ↦ C) s := integrable_const C
    refine (integral_mono hint_s.norm hconst hC).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  calc ‖∫ x, ((r x).toReal - 1) • f x ∂ν + ∫ x, f x ∂s‖
      ≤ ‖∫ x, ((r x).toReal - 1) • f x ∂ν‖ + ‖∫ x, f x ∂s‖ := norm_add_le _ _
    _ ≤ C * ∫ x, |1 - (r x).toReal| ∂ν + C * s.real Set.univ := add_le_add h1 h2
    _ = C * (∫ x, |1 - (r x).toReal| ∂ν + s.real Set.univ) := by ring
    _ = C * (etvDist μ ν).toReal := by
      rw [← tvDist_eq_integral_abs_rnDeriv_add_singularPart, tvDist]

/-- The real total variation distance between two finite measures presented by nonnegative
integrable real densities equals the `L¹` distance between their densities. -/
theorem etvDist_withDensity_ofReal_eq_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f g : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : Integrable f ν) (hg : Integrable g ν) :
    (etvDist (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x))).toReal = ∫ x, |f x - g x| ∂ν := by
  let f' : α → ℝ := fun x ↦ max (hf.aestronglyMeasurable.mk f x) 0
  let g' : α → ℝ := fun x ↦ max (hg.aestronglyMeasurable.mk g x) 0
  have hf'_m : Measurable f' :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hg'_m : Measurable g' :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf_ae : f =ᵐ[ν] f' := hf.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [f']; rw [← hx, max_eq_left (hf_nn x)]
  have hg_ae : g =ᵐ[ν] g' := hg.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [g']; rw [← hx, max_eq_left (hg_nn x)]
  have hf'_int : Integrable f' ν := hf.congr hf_ae
  have hg'_int : Integrable g' ν := hg.congr hg_ae
  have hf'_nn : ∀ x, 0 ≤ f' x := fun _ ↦ le_max_right _ _
  have hg'_nn : ∀ x, 0 ≤ g' x := fun _ ↦ le_max_right _ _
  let μ₁ := ν.withDensity fun x ↦ ENNReal.ofReal (f' x)
  let μ₂ := ν.withDensity fun x ↦ ENNReal.ofReal (g' x)
  have hμ₁_eq : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) = μ₁ :=
    withDensity_congr_ae (hf_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hμ₂_eq : ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) = μ₂ :=
    withDensity_congr_ae (hg_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hfin₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf'_int (ae_of_all _ hf'_nn)]
    exact ENNReal.ofReal_lt_top
  have hfin₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg'_int (ae_of_all _ hg'_nn)]
    exact ENNReal.ofReal_lt_top
  let s : Set α := {x | f' x ≤ g' x}
  have hs : MeasurableSet s := measurableSet_le hf'_m hg'_m
  have h_hahn : IsHahnDecomposition μ₁ μ₂ s := by
    refine ⟨hs, ?_, ?_⟩
    · refine Measure.le_iff.mpr fun A hA ↦ ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        withDensity_apply _ (hA.inter hs), withDensity_apply _ (hA.inter hs)]
      refine setLIntegral_mono' (hA.inter hs) fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2
    · refine Measure.le_iff.mpr fun A hA ↦ ?_
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
        withDensity_apply _ (hA.inter hs.compl), withDensity_apply _ (hA.inter hs.compl)]
      refine setLIntegral_mono' (hA.inter hs.compl) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      exact le_of_not_ge hx.2
  have hμ₁_real : ∀ t, MeasurableSet t → μ₁.real t = ∫ x in t, f' x ∂ν := fun t ht ↦
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun x ↦ hf'_nn x) ht
      hf'_m.aemeasurable
  have hμ₂_real : ∀ t, MeasurableSet t → μ₂.real t = ∫ x in t, g' x ∂ν := fun t ht ↦
    TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ fun x ↦ hg'_nn x) ht
      hg'_m.aemeasurable
  rw [hμ₁_eq, hμ₂_eq]
  change tvDist μ₁ μ₂ = _
  rw [h_hahn.tvDist_eq, hμ₂_real s hs, hμ₁_real s hs, hμ₁_real sᶜ hs.compl, hμ₂_real sᶜ hs.compl,
    ← integral_sub hg'_int.integrableOn hf'_int.integrableOn,
    ← integral_sub hf'_int.integrableOn hg'_int.integrableOn]
  have hs_abs : ∫ x in s, (g' x - f' x) ∂ν = ∫ x in s, |f' x - g' x| ∂ν := by
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
  have hsc_abs : ∫ x in sᶜ, (f' x - g' x) ∂ν = ∫ x in sᶜ, |f' x - g' x| ∂ν := by
    refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
  have hadd := integral_add_compl hs (hf'_int.sub hg'_int).abs
  simp only [Pi.sub_apply] at hadd
  rw [hs_abs, hsc_abs, hadd]
  refine integral_congr_ae ?_
  filter_upwards [hf_ae, hg_ae] with x hfx hgx
  rw [hfx, hgx]

/-- When a joint probability measure `ρ` on `α₁ × α₂` and its marginals `ρ.fst`, `ρ.snd` have
real densities `p₁₂`, `p₁`, `p₂` with respect to `m₁.prod m₂`, `m₁`, `m₂`, the total variation
distance `(etvDist ρ (ρ.fst.prod ρ.snd)).toReal` equals `∫ z, |p₁₂ z - p₁ z.1 * p₂ z.2|`. -/
theorem etvDist_prod_density_eq_integral_abs_sub {α₁ α₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] {m₁ : Measure α₁} {m₂ : Measure α₂} [SigmaFinite m₂]
    {ρ : Measure (α₁ × α₂)} {p₁₂ : α₁ × α₂ → ℝ} {p₁ : α₁ → ℝ} {p₂ : α₂ → ℝ}
    (hp₁₂_nn : ∀ z, 0 ≤ p₁₂ z) (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₁₂ : Integrable p₁₂ (m₁.prod m₂)) (hp₁ : Integrable p₁ m₁) (hp₂ : Integrable p₂ m₂)
    (hρ : ρ = (m₁.prod m₂).withDensity fun z ↦ ENNReal.ofReal (p₁₂ z))
    (h₁ : ρ.fst = m₁.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    (h₂ : ρ.snd = m₂.withDensity fun y ↦ ENNReal.ofReal (p₂ y)) :
    (etvDist ρ (ρ.fst.prod ρ.snd)).toReal = ∫ z, |p₁₂ z - p₁ z.1 * p₂ z.2| ∂(m₁.prod m₂) := by
  let f₁ : α₁ → ℝ := fun x ↦ max (hp₁.aestronglyMeasurable.mk p₁ x) 0
  let f₂ : α₂ → ℝ := fun y ↦ max (hp₂.aestronglyMeasurable.mk p₂ y) 0
  have hf₁_m : Measurable f₁ :=
    hp₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf₂_m : Measurable f₂ :=
    hp₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf₁_ae : p₁ =ᵐ[m₁] f₁ := hp₁.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    dsimp only [f₁]; rw [← hx, max_eq_left (hp₁_nn x)]
  have hf₂_ae : p₂ =ᵐ[m₂] f₂ := hp₂.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by
    dsimp only [f₂]; rw [← hy, max_eq_left (hp₂_nn y)]
  have hprod_eq : ρ.fst.prod ρ.snd =
      (m₁.prod m₂).withDensity fun z ↦ ENNReal.ofReal (p₁ z.1 * p₂ z.2) := by
    rw [h₁, h₂, withDensity_congr_ae (hf₁_ae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
      withDensity_congr_ae (hf₂_ae.mono fun _ hy ↦ congrArg ENNReal.ofReal hy),
      prod_withDensity hf₁_m.ennreal_ofReal hf₂_m.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    have h1_ae : (fun z : α₁ × α₂ ↦ f₁ z.1) =ᵐ[m₁.prod m₂] fun z ↦ p₁ z.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := m₁) (ν := m₂)).ae_eq_comp hf₁_ae.symm
    have h2_ae : (fun z : α₁ × α₂ ↦ f₂ z.2) =ᵐ[m₁.prod m₂] fun z ↦ p₂ z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := m₁) (ν := m₂)).ae_eq_comp hf₂_ae.symm
    filter_upwards [h1_ae, h2_ae] with z hz₁ hz₂
    rw [← hz₁, ← hz₂, ← ENNReal.ofReal_mul (le_max_right _ _)]
  rw [hprod_eq, hρ]
  exact etvDist_withDensity_ofReal_eq_integral_abs_sub hp₁₂_nn
    (fun z ↦ mul_nonneg (hp₁_nn z.1) (hp₂_nn z.2)) hp₁₂ (hp₁.mul_prod hp₂)

/-- Volume specialization of `etvDist_prod_density_eq_integral_abs_sub` on a product measure space
`E₁ × E₂` equipped with `volume = volume.prod volume`. -/
theorem etvDist_prod_volume_eq_integral_abs_sub {E₁ E₂ : Type*}
    [MeasureSpace E₁] [MeasureSpace E₂] [SigmaFinite (volume : Measure E₂)]
    {ρ : Measure (E₁ × E₂)} {p₁₂ : E₁ × E₂ → ℝ} {p₁ : E₁ → ℝ} {p₂ : E₂ → ℝ}
    (hp₁₂_nn : ∀ z, 0 ≤ p₁₂ z) (hp₁_nn : ∀ x, 0 ≤ p₁ x) (hp₂_nn : ∀ y, 0 ≤ p₂ y)
    (hp₁₂ : Integrable p₁₂ volume) (hp₁ : Integrable p₁ volume) (hp₂ : Integrable p₂ volume)
    (hρ : ρ = volume.withDensity fun z ↦ ENNReal.ofReal (p₁₂ z))
    (h₁ : ρ.fst = volume.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
    (h₂ : ρ.snd = volume.withDensity fun y ↦ ENNReal.ofReal (p₂ y)) :
    (etvDist ρ (ρ.fst.prod ρ.snd)).toReal = ∫ z, |p₁₂ z - p₁ z.1 * p₂ z.2| ∂volume := by
  have hvol : (volume : Measure (E₁ × E₂)) = volume.prod volume := Measure.volume_eq_prod E₁ E₂
  rw [hvol] at hp₁₂ hρ ⊢
  exact etvDist_prod_density_eq_integral_abs_sub hp₁₂_nn hp₁_nn hp₂_nn hp₁₂ hp₁ hp₂ hρ h₁ h₂

section CharFunBounds

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [MeasurableSpace E₁] [OpensMeasurableSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]

omit [OpensMeasurableSpace E₁] [OpensMeasurableSpace E₂] in
private lemma charFun_map_toLp_apply (ρ : Measure (E₁ × E₂)) (t₁ : E₁) (t₂ : E₂) :
    charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) =
      ∫ z : E₁ × E₂, Complex.exp (((⟪z.1, t₁⟫ + ⟪z.2, t₂⟫ : ℝ) : ℂ) * Complex.I) ∂ρ := by
  rw [charFun_apply, ← MeasurableEquiv.coe_toLp 2 (E₁ × E₂), integral_map_equiv]
  simp only [MeasurableEquiv.coe_toLp, WithLp.prod_inner_apply, Complex.ofReal_add]

/-- **Total-variation bound on characteristic-function factorization**: for any probability measure
`ρ` on `E₁ × E₂` and any `(t₁, t₂) : E₁ × E₂`,
`‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) - charFun ρ.fst t₁ * charFun ρ.snd t₂‖`
is at most `(etvDist ρ (ρ.fst.prod ρ.snd)).toReal`. -/
theorem norm_charFun_sub_mul_le_etvDist (ρ : Measure (E₁ × E₂)) [IsProbabilityMeasure ρ]
    (t₁ : E₁) (t₂ : E₂) :
    ‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
        charFun ρ.fst t₁ * charFun ρ.snd t₂‖ ≤
      (etvDist ρ (ρ.fst.prod ρ.snd)).toReal := by
  have hprod : charFun ρ.fst t₁ * charFun ρ.snd t₂ =
      charFun ((ρ.fst.prod ρ.snd).map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) := by
    rw [charFun_prod, WithLp.ofLp_toLp]
  rw [hprod, charFun_map_toLp_apply, charFun_map_toLp_apply]
  let f : E₁ × E₂ → ℂ := fun z ↦ Complex.exp (((⟪z.1, t₁⟫ + ⟪z.2, t₂⟫ : ℝ) : ℂ) * Complex.I)
  have hf_meas : Measurable f := by
    have h1 : Measurable fun z : E₁ × E₂ ↦ ⟪z.1, t₁⟫ :=
      (continuous_id.inner continuous_const).measurable.comp measurable_fst
    have h2 : Measurable fun z : E₁ × E₂ ↦ ⟪z.2, t₂⟫ :=
      (continuous_id.inner continuous_const).measurable.comp measurable_snd
    exact ((Complex.measurable_ofReal.comp (h1.add h2)).mul_const Complex.I).cexp
  have hbound : ∀ z : E₁ × E₂, ‖f z‖ ≤ (1 : ℝ) := fun z ↦ by
    dsimp only [f]
    rw [Complex.norm_exp]
    simp
  simpa only [one_mul] using norm_integral_sub_integral_le_mul_etvDist
    hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable hbound

/-- Unconditional `ℝ≥0∞` **Pinsker-to-characteristic-function bound**: for any probability measure
`ρ` on `E₁ × E₂` and any `(t₁, t₂)`,
`ENNReal.ofReal (‖φ_{1,2}(t₁, t₂) - φ₁(t₁) φ₂(t₂)‖ ^ 2) ≤ 2 * mutualInfo ρ`. -/
theorem ofReal_sq_norm_charFun_sub_mul_le_two_mul_mutualInfo (ρ : Measure (E₁ × E₂))
    [IsProbabilityMeasure ρ] (t₁ : E₁) (t₂ : E₂) :
    ENNReal.ofReal (‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
        charFun ρ.fst t₁ * charFun ρ.snd t₂‖ ^ 2) ≤ 2 * mutualInfo ρ := by
  have htv := norm_charFun_sub_mul_le_etvDist ρ t₁ t₂
  have hsq : ‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
        charFun ρ.fst t₁ * charFun ρ.snd t₂‖ ^ 2 ≤
      (etvDist ρ (ρ.fst.prod ρ.snd)).toReal ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
      charFun ρ.fst t₁ * charFun ρ.snd t₂)]) htv
  calc ENNReal.ofReal (‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
          charFun ρ.fst t₁ * charFun ρ.snd t₂‖ ^ 2)
      ≤ ENNReal.ofReal ((etvDist ρ (ρ.fst.prod ρ.snd)).toReal ^ 2) := ENNReal.ofReal_le_ofReal hsq
    _ = etvDist ρ (ρ.fst.prod ρ.snd) ^ 2 := by
        rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (etvDist_ne_top ρ (ρ.fst.prod ρ.snd))]
    _ ≤ 2 * mutualInfo ρ := by
        rw [mutualInfo_def]
        exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- Guarded real **Pinsker-to-characteristic-function bound**: assuming `mutualInfo ρ ≠ ⊤`,
`‖φ_{1,2}(t₁, t₂) - φ₁(t₁) φ₂(t₂)‖ ≤ √(2 * (mutualInfo ρ).toReal)`. -/
theorem norm_charFun_sub_mul_le_sqrt_two_mul_mutualInfo {ρ : Measure (E₁ × E₂)}
    [IsProbabilityMeasure ρ] (hfin : mutualInfo ρ ≠ ⊤) (t₁ : E₁) (t₂ : E₂) :
    ‖charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t₁, t₂)) -
        charFun ρ.fst t₁ * charFun ρ.snd t₂‖ ≤
      Real.sqrt (2 * (mutualInfo ρ).toReal) := by
  have h2fin : 2 * mutualInfo ρ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hfin
  have hle := (ENNReal.ofReal_le_iff_le_toReal h2fin).mp
    (ofReal_sq_norm_charFun_sub_mul_le_two_mul_mutualInfo ρ t₁ t₂)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle
  exact Real.le_sqrt_of_sq_le hle

end CharFunBounds

end PinskerCharFun

/-! ### 3. Additive Gaussian channel mutual information and entropy identities -/

section AdditiveGaussianChannel

section ConvMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma measurePreserving_sub_fst_prod (μ : Measure E) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2)) (volume.prod μ) (volume.prod μ) := by
  have hmeas : Measurable (fun p : E × E ↦ (p.1 - p.2, p.2)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have _ : SFinite (volume : Measure E) := inferInstance
  have _ : SFinite μ := inferInstance
  rw [Measure.prod_apply_symm ((hs.prod ht).preimage hmeas)]
  have hinner : ∀ x : E, volume ((fun y ↦ (y, x)) ⁻¹' ((fun p : E × E ↦ (p.1 - p.2, p.2)) ⁻¹'
      (s ×ˢ t))) = t.indicator (fun _ ↦ volume s) x := fun x ↦ by
    by_cases hx : x ∈ t
    · have hset : (fun y ↦ (y, x)) ⁻¹' ((fun p : E × E ↦ (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) =
          (fun y ↦ y - x) ⁻¹' s := by
        ext y; simp [hx]
      rw [Set.indicator_of_mem hx, hset, ← Measure.map_apply (measurable_sub_const x) hs,
        map_sub_right_eq_self]
    · have hset : (fun y ↦ (y, x)) ⁻¹' ((fun p : E × E ↦ (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hx]
      rw [Set.indicator_of_notMem hx, hset, measure_empty]
  rw [lintegral_congr hinner, lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ]

/-- Convolving a Lebesgue probability density `f` with any probability measure `μ` on `E` yields
a Lebesgue probability density `y ↦ ∫ x, f (y - x) ∂μ`. -/
theorem isProbabilityDensity_integral_sub {f : E → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] (hf : IsProbabilityDensity f) :
    IsProbabilityDensity (fun y ↦ ∫ x, f (y - x) ∂μ) := by
  have hnn : ∀ y, 0 ≤ ∫ x, f (y - x) ∂μ := fun y ↦ integral_nonneg fun x ↦ hf.nonneg _
  have hf_prod : Integrable (fun p : E × E ↦ f p.1) (volume.prod μ) :=
    (measurePreserving_fst (μ := (volume : Measure E)) (ν := μ)).integrable_comp_of_integrable
      hf.integrable
  have hprod_int : Integrable (fun p : E × E ↦ f (p.1 - p.2)) (volume.prod μ) :=
    (measurePreserving_sub_fst_prod μ).integrable_comp_of_integrable hf_prod
  have hint : Integrable (fun y ↦ ∫ x, f (y - x) ∂μ) volume := hprod_int.integral_prod_left
  have hmass : ∫ y, ∫ x, f (y - x) ∂μ = 1 := by
    rw [integral_integral_swap hprod_int]
    have hinner (x : E) : ∫ y, f (y - x) = 1 := by
      rw [integral_sub_right_eq_self f x, hf.integral_eq_one]
    simp_rw [hinner, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact ⟨hnn, hint, hmass⟩

/-- **Gaussian / convolution differential-entropy monotonicity**: for any bounded measurable
Lebesgue probability density `f` with integrable `f * log ∘ f` and any probability measure `μ` on
`E`, if the convolved density `p_conv y = ∫ x, f (y - x) ∂μ` has integrable `p_conv * log ∘ p_conv`,
then `shannonDiffEntropy f ≤ shannonDiffEntropy p_conv`. -/
theorem shannonDiffEntropy_conv_ge_left {f : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hf : IsProbabilityDensity f) (hfm : Measurable f) {M : ℝ} (hf_bdd : ∀ x, f x ≤ M)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hconv_log : Integrable (fun y ↦ (∫ x, f (y - x) ∂μ) * Real.log (∫ x, f (y - x) ∂μ)) volume) :
    shannonDiffEntropy f ≤ shannonDiffEntropy (fun y ↦ ∫ x, f (y - x) ∂μ) := by
  have hM_nn : 0 ≤ M := (hf.nonneg 0).trans (hf_bdd 0)
  have hf_int_μ (y : E) : Integrable (fun x ↦ f (y - x)) μ :=
    Integrable.of_bound ((hfm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) M
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf.nonneg _)]; exact hf_bdd _)
  have hlog_bdd : ∀ t : ℝ, 0 ≤ t → t ≤ M → |t * Real.log t| ≤ 1 + M * |Real.log M| := by
    intro t ht0 htM
    rcases le_or_gt t 1 with ht1 | ht1
    · have h0 : -(1 : ℝ) ≤ t * Real.log t := by
        have hle := Real.mul_log_sub_mul_log_ge (a := Real.exp (-1)) (u := t) (Real.exp_pos _) ht0
        rw [Real.log_exp] at hle
        have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      have h1 : t * Real.log t ≤ 0 := Real.mul_log_nonpos ht0 ht1
      rw [abs_of_nonpos h1]
      linarith [mul_nonneg hM_nn (abs_nonneg (Real.log M))]
    · have h0 : 0 ≤ t * Real.log t := Real.mul_log_nonneg ht1.le
      have h1 : t * Real.log t ≤ M * Real.log M :=
        mul_le_mul htM (Real.log_le_log (zero_lt_one.trans ht1) htM) (Real.log_nonneg ht1.le) hM_nn
      rw [abs_of_nonneg h0]
      linarith [le_abs_self (Real.log M),
        mul_le_mul_of_nonneg_left (le_abs_self (Real.log M)) hM_nn]
  have hflog_int_μ (y : E) : Integrable (fun x ↦ f (y - x) * Real.log (f (y - x))) μ :=
    Integrable.of_bound
      ((Real.continuous_mul_log.measurable.comp
        (hfm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (1 + M * |Real.log M|)
      (ae_of_all _ fun x ↦ hlog_bdd _ (hf.nonneg _) (hf_bdd _))
  have hjensen (y : E) :
      (∫ x, f (y - x) ∂μ) * Real.log (∫ x, f (y - x) ∂μ) ≤
        ∫ x, f (y - x) * Real.log (f (y - x)) ∂μ :=
    Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn isClosed_Ici
      (ae_of_all _ fun x ↦ Set.mem_Ici.mpr (hf.nonneg _)) (hf_int_μ y) (hflog_int_μ y)
  have hf_prod : Integrable (fun p : E × E ↦ f p.1 * Real.log (f p.1)) (volume.prod μ) :=
    (measurePreserving_fst (μ := (volume : Measure E)) (ν := μ)).integrable_comp_of_integrable
      hf_log
  have hprod_int : Integrable (fun p : E × E ↦ f (p.1 - p.2) * Real.log (f (p.1 - p.2)))
      (volume.prod μ) :=
    (measurePreserving_sub_fst_prod μ).integrable_comp_of_integrable hf_prod
  have hint_mono : ∫ y, (∫ x, f (y - x) ∂μ) * Real.log (∫ x, f (y - x) ∂μ) ≤
      ∫ y, ∫ x, f (y - x) * Real.log (f (y - x)) ∂μ :=
    integral_mono hconv_log hprod_int.integral_prod_left hjensen
  have hfub : ∫ y, ∫ x, f (y - x) * Real.log (f (y - x)) ∂μ = ∫ y, f y * Real.log (f y) := by
    rw [integral_integral_swap hprod_int]
    have hinner (x : E) : ∫ y, f (y - x) * Real.log (f (y - x)) = ∫ y, f y * Real.log (f y) :=
      integral_sub_right_eq_self (fun y ↦ f y * Real.log (f y)) x
    simp_rw [hinner]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hfub] at hint_mono
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
  linarith

end ConvMonotonicity

section GaussianChannelMI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ}

omit [IsProbabilityMeasure P] in
private lemma memLp_two_of_hasLaw_multivariateGaussian {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hZ : HasLaw Z (multivariateGaussian 0 Q_Z) P) :
    MemLp Z 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp
    (hZ.map_eq ▸ IsGaussian.memLp_two_id)

private lemma multivariateGaussianPDFReal_zero_le_const (Q_Z : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q_Z.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 Q_Z z ≤ (2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2) := by
  have hdet := hQ.det_pos
  set M := (2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
  have hM_pos : 0 < M := by positivity
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hquad : 0 ≤ ⟪z - 0, Q_Z⁻¹.toEuclideanLin (z - 0)⟫ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, dotProduct_comm] using
      hQ.inv.posSemidef.dotProduct_mulVec_nonneg (z - 0).ofLp
  have hexp : Real.exp (-⟪z - 0, Q_Z⁻¹.toEuclideanLin (z - 0)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hM_eq : (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2) = M := by
    simp [M]
  rw [hM_eq]
  exact mul_le_of_le_one_right hM_pos.le hexp

private lemma conv_multivariateGaussianPDFReal_continuous_and_bdd
    (μ_X : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ_X]
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hQ : Q_Z.PosDef) :
    let φ := multivariateGaussianPDFReal 0 Q_Z
    let p_Y : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, φ (y - x) ∂μ_X
    Continuous p_Y ∧ (∀ y, 0 < p_Y y) ∧
      (∀ y, p_Y y ≤ (2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)) := by
  intro φ p_Y
  set M := (2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    rw [multivariateGaussianPDFReal_def]
    fun_prop
  have hφ_bdd : ∀ z, φ z ≤ M := multivariateGaussianPDFReal_zero_le_const Q_Z hQ
  have hp_cont : Continuous p_Y := by
    refine continuous_of_dominated (F := fun y x ↦ φ (y - x)) (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · exact fun y ↦ (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact fun y ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg 0 Q_Z _)]
        exact hφ_bdd _
    · exact integrable_const M
    · exact ae_of_all _ fun x ↦ hφ_cont.comp (continuous_id.sub continuous_const)
  have hp_pos (y : EuclideanSpace ℝ (Fin d)) : 0 < p_Y y := by
    have hint : Integrable (fun x ↦ φ (y - x)) μ_X :=
      Integrable.of_bound (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg 0 Q_Z _)]; exact hφ_bdd _)
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦
      multivariateGaussianPDFReal_nonneg 0 Q_Z _) hint).mpr ?_
    have hsupp : Function.support (fun x ↦ φ (y - x)) = Set.univ := by
      ext x; simp [φ, (multivariateGaussianPDFReal_pos hQ.det_pos 0 (y - x)).ne']
    rw [hsupp]
    simp
  have hp_bdd (y : EuclideanSpace ℝ (Fin d)) : p_Y y ≤ M := by
    calc p_Y y = ∫ x, φ (y - x) ∂μ_X := rfl
      _ ≤ ∫ _, M ∂μ_X := integral_mono (Integrable.of_bound
          (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg 0 Q_Z _)]; exact hφ_bdd _))
          (integrable_const M) (fun x ↦ hφ_bdd _)
      _ = M := by simp
  exact ⟨hp_cont, hp_pos, hp_bdd⟩

private lemma map_add_gaussian_law_and_joint {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hX : AEMeasurable X P)
    (hZ : HasLaw Z (multivariateGaussian 0 Q_Z) P) (hXZ : X ⟂ᵢ[P] Z) (hQ : Q_Z.PosDef) :
    let μ_X := P.map X
    let φ := multivariateGaussianPDFReal 0 Q_Z
    let p_Y : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ x, φ (y - x) ∂μ_X
    P.map (fun ω ↦ (X ω, X ω + Z ω)) =
        (μ_X.prod volume).withDensity (fun p ↦ ENNReal.ofReal (φ (p.2 - p.1))) ∧
      P.map (fun ω ↦ X ω + Z ω) = volume.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)) := by
  intro μ_X φ p_Y
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    rw [multivariateGaussianPDFReal_def]; fun_prop
  have hjoint_XZ : P.map (fun ω ↦ (X ω, Z ω)) = μ_X.prod (multivariateGaussian 0 Q_Z) := by
    rw [← hZ.map_eq]
    exact hXZ.map_prod_eq_prod_map_map hX hZ.aemeasurable
  let e : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun p ↦ (p.1, p.2 - p.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  have hmap_e : P.map (fun ω ↦ (X ω, X ω + Z ω)) =
      (μ_X.prod (multivariateGaussian 0 Q_Z)).map e := by
    rw [← hjoint_XZ, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hX.prodMk hZ.aemeasurable)]
    rfl
  have hprod_wd : μ_X.prod (multivariateGaussian 0 Q_Z) =
      (μ_X.prod volume).withDensity (fun p ↦ ENNReal.ofReal (φ p.2)) := by
    rw [multivariateGaussian_eq_withDensity hQ 0, multivariateGaussianPDF_def]
    exact prod_withDensity_right (measurable_multivariateGaussianPDFReal 0 Q_Z).ennreal_ofReal
  have hmp_e : (μ_X.prod (volume : Measure (EuclideanSpace ℝ (Fin d)))).map e =
      μ_X.prod volume := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply e.measurable (hs.prod ht)]
    have _ : SFinite μ_X := inferInstance
    have _ : SFinite (volume : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
    rw [Measure.prod_apply ((hs.prod ht).preimage e.measurable)]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Prod.mk x ⁻¹' (⇑e ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ volume t) x := fun x ↦ by
      by_cases hx : x ∈ s
      · have hset : Prod.mk x ⁻¹' (⇑e ⁻¹' (s ×ˢ t)) = (fun z ↦ x + z) ⁻¹' t := by
          ext z; simp [e, hx]
        rw [Set.indicator_of_mem hx, hset, ← Measure.map_apply (measurable_const_add x) ht,
          map_add_left_eq_self]
      · have hset : Prod.mk x ⁻¹' (⇑e ⁻¹' (s ×ˢ t)) = ∅ := by
          ext z; simp [e, hx]
        rw [Set.indicator_of_notMem hx, hset, measure_empty]
    rw [lintegral_congr hinner, lintegral_indicator hs, lintegral_const,
      Measure.restrict_apply_univ, mul_comm]
  have hjoint_wd : P.map (fun ω ↦ (X ω, X ω + Z ω)) =
      (μ_X.prod volume).withDensity (fun p ↦ ENNReal.ofReal (φ (p.2 - p.1))) := by
    rw [hmap_e, hprod_wd, e.map_withDensity, hmp_e]
    rfl
  have hsnd_wd : P.map (fun ω ↦ X ω + Z ω) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)) := by
    have hXY_meas : AEMeasurable (fun ω ↦ (X ω, X ω + Z ω)) P :=
      hX.prodMk (hX.add hZ.aemeasurable)
    have hsnd : P.map (fun ω ↦ X ω + Z ω) = (P.map (fun ω ↦ (X ω, X ω + Z ω))).snd := by
      rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXY_meas]
      rfl
    rw [hsnd, Measure.snd, hjoint_wd]
    ext B hB
    rw [Measure.map_apply measurable_snd hB, withDensity_apply _ (measurable_snd hB),
      withDensity_apply _ hB]
    have hset : (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)) ⁻¹' B = Set.univ ×ˢ B := by ext p; simp
    rw [hset, ← Measure.prod_restrict Set.univ B, lintegral_prod_symm _ (by fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    have hnn : 0 ≤ᵐ[μ_X] fun x ↦ φ (y - x) :=
      ae_of_all _ fun x ↦ multivariateGaussianPDFReal_nonneg 0 Q_Z (y - x)
    have hint_φ : Integrable (fun x ↦ φ (y - x)) μ_X :=
      Integrable.of_bound (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        ((2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg 0 Q_Z _)]
          exact multivariateGaussianPDFReal_zero_le_const Q_Z hQ _)
    rw [Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hint_φ hnn).symm
  exact ⟨hjoint_wd, hsnd_wd⟩

/-- For `X ∈ L²` independent of `Z ~ N(0, Q_Z)` (`Q_Z > 0`), the convolved output density
`p_Y y = ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂(P.map X)` satisfies
`Integrable (fun y ↦ p_Y y * Real.log (p_Y y)) volume`. -/
theorem integrable_mul_log_conv_multivariateGaussianPDFReal {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hX : MemLp X 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 Q_Z) P) (hXZ : X ⟂ᵢ[P] Z) (hQ : Q_Z.PosDef) :
    let μ_X := P.map X
    let p_Y : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ_X
    Integrable (fun y ↦ p_Y y * Real.log (p_Y y)) volume := by
  intro μ_X p_Y
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  obtain ⟨hp_cont, hp_pos, hp_bdd⟩ := conv_multivariateGaussianPDFReal_continuous_and_bdd μ_X hQ
  obtain ⟨_, hY_law⟩ := map_add_gaussian_law_and_joint hX_meas hZ hXZ hQ
  have hp_dens : IsProbabilityDensity p_Y :=
    isProbabilityDensity_integral_sub (isProbabilityDensity_multivariateGaussianPDFReal 0 hQ)
  have hY_mem : MemLp (fun ω ↦ X ω + Z ω) 2 P :=
    hX.add (memLp_two_of_hasLaw_multivariateGaussian hZ)
  have hY_id_mem : MemLp id 2 (P.map (fun ω ↦ X ω + Z ω)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_meas.add hZ.aemeasurable)).mpr hY_mem
  have hY_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (P.map (fun ω ↦ X ω + Z ω)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hY_id_mem
  rw [hY_law, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_cont.measurable.aemeasurable
    (ae_of_all _ fun y ↦ (hp_pos y).le)] at hY_sq
  have hnorm_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * p_Y y) volume :=
    hY_sq.congr (ae_of_all _ fun y ↦ by dsimp only [p_Y]; simp [smul_eq_mul, mul_comm])
  set g := multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ)
  have hg_dens : IsProbabilityDensity g :=
    isProbabilityDensity_multivariateGaussianPDFReal 0 Matrix.PosDef.one
  have hg_log : ∀ y, g y = (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := fun y ↦ by
    simp [g, multivariateGaussianPDFReal_def]
  set M := (2 * π) ^ (-(d : ℝ) / 2) * Q_Z.det ^ (-(1 : ℝ) / 2)
  set L : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ p_Y y * (-(d : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * ‖y‖ ^ 2) + (p_Y y - g y)
  set U : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (Real.log M) 0 * p_Y y
  have hL_int : Integrable L volume := by
    have h1 : Integrable (fun y ↦ p_Y y * (-(d : ℝ) / 2 * Real.log (2 * π))) volume :=
      hp_dens.integrable.mul_const _
    have h2 : Integrable (fun y ↦ p_Y y * (2⁻¹ * ‖y‖ ^ 2)) volume :=
      (hnorm_sq.const_mul 2⁻¹).congr (ae_of_all _ fun y ↦ by ring)
    have hrew : L = fun y ↦
        (p_Y y * (-(d : ℝ) / 2 * Real.log (2 * π)) - p_Y y * (2⁻¹ * ‖y‖ ^ 2)) +
          (p_Y y - g y) := funext fun y ↦ by dsimp only [L]; ring
    rw [hrew]
    exact (h1.sub h2).add (hp_dens.integrable.sub hg_dens.integrable)
  have hU_int : Integrable U volume := hp_dens.integrable.const_mul _
  refine Integrable.mono' (hL_int.abs.add hU_int.abs)
    (Real.continuous_mul_log.comp hp_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hlow : L y ≤ p_Y y * Real.log (p_Y y) := by
    have hklein := Real.sub_le_mul_log_sub_mul_log (hp_pos y).le
      (multivariateGaussianPDFReal_nonneg 0 1 y)
      fun h0 ↦ absurd h0 (multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 y).ne'
    have hlogg : Real.log (g y) = -(d : ℝ) / 2 * Real.log (2 * π) - 2⁻¹ * ‖y‖ ^ 2 := by
      rw [hg_log y, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp]; ring
    rw [hlogg] at hklein
    dsimp only [L]
    linarith
  have hup : p_Y y * Real.log (p_Y y) ≤ U y := by
    have hlogp : Real.log (p_Y y) ≤ max (Real.log M) 0 :=
      (Real.log_le_log (hp_pos y) (hp_bdd y)).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hlogp (hp_pos y).le
    dsimp only [U]
    linarith
  rw [Real.norm_eq_abs, abs_le]
  rw [Pi.add_apply]
  constructor <;> [linarith [neg_abs_le (L y), abs_nonneg (U y)];
    linarith [le_abs_self (U y), abs_nonneg (L y)]]

/-- **Additive Gaussian channel mutual information identity**: for `X ∈ L²(P)` independent of
`Z ~ N(0, Q_Z)` (`Q_Z > 0`),
`mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
  ENNReal.ofReal (shannonDiffEntropy p_Y - shannonDiffEntropy φ_Z)`. -/
theorem mutualInfoRV_add_gaussian_eq_shannonDiffEntropy_sub {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hX : MemLp X 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 Q_Z) P) (hXZ : X ⟂ᵢ[P] Z) (hQ : Q_Z.PosDef) :
    let μ_X := P.map X
    let p_Y : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ_X
    mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
      ENNReal.ofReal (shannonDiffEntropy p_Y -
        shannonDiffEntropy (multivariateGaussianPDFReal 0 Q_Z)) := by
  intro μ_X p_Y
  have hX_meas : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ X ω + Z ω) P := hX_meas.add hZ.aemeasurable
  have hXY_meas : AEMeasurable (fun ω ↦ (X ω, X ω + Z ω)) P := hX_meas.prodMk hY_meas
  let φ := multivariateGaussianPDFReal 0 Q_Z
  let ρ := P.map (fun ω ↦ (X ω, X ω + Z ω))
  obtain ⟨hp_cont, hp_pos, _⟩ := conv_multivariateGaussianPDFReal_continuous_and_bdd μ_X hQ
  obtain ⟨hjoint_wd, hY_law⟩ := map_add_gaussian_law_and_joint hX_meas hZ hXZ hQ
  have hfst : ρ.fst = μ_X := Measure.fst_map_prodMk₀ hX_meas hY_meas
  have hsnd : ρ.snd = volume.withDensity (fun y ↦ ENNReal.ofReal (p_Y y)) := by
    rw [Measure.snd_map_prodMk₀ hX_meas hY_meas, hY_law]
  have hprod_wd : ρ.fst.prod ρ.snd =
      (μ_X.prod volume).withDensity (fun p ↦ ENNReal.ofReal (p_Y p.2)) := by
    rw [hfst, hsnd]
    exact prod_withDensity_right hp_cont.measurable.ennreal_ofReal
  have hφ_pos : ∀ z, 0 < φ z := multivariateGaussianPDFReal_pos hQ.det_pos 0
  have hφ_meas : Measurable φ := measurable_multivariateGaussianPDFReal 0 Q_Z
  have hnum_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (φ (p.2 - p.1))) :=
    (hφ_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  have hden_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (p_Y p.2)) :=
    (hp_cont.measurable.comp measurable_snd).ennreal_ofReal
  have hac_base : μ_X.prod volume ≪ ρ.fst.prod ρ.snd := by
    rw [hprod_wd]
    exact absolutelyContinuous_withDensity_ofReal
      ((hp_cont.measurable.comp measurable_snd).aemeasurable)
      (ae_of_all _ fun p ↦ hp_pos p.2)
  have hρ_ac : ρ ≪ μ_X.prod volume := by
    dsimp only [ρ]; rw [hjoint_wd]; exact withDensity_absolutelyContinuous _ _
  have hac : ρ ≪ ρ.fst.prod ρ.snd := hρ_ac.trans hac_base
  have hrn : ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[ρ]
      fun p ↦ ENNReal.ofReal (φ (p.2 - p.1) / p_Y p.2) := by
    have hdiv : ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[μ_X.prod volume]
        fun p ↦ ρ.rnDeriv (μ_X.prod volume) p / (ρ.fst.prod ρ.snd).rnDeriv (μ_X.prod volume) p := by
      refine hac_base.ae_le (Measure.rnDeriv_eq_div hρ_ac ?_)
      rw [hprod_wd]; exact withDensity_absolutelyContinuous _ _
    have hrn1 : ρ.rnDeriv (μ_X.prod volume) =ᵐ[μ_X.prod volume]
        fun p ↦ ENNReal.ofReal (φ (p.2 - p.1)) := by
      dsimp only [ρ]; rw [hjoint_wd]; exact Measure.rnDeriv_withDensity _ hnum_meas
    have hrn2 : (ρ.fst.prod ρ.snd).rnDeriv (μ_X.prod volume) =ᵐ[μ_X.prod volume]
        fun p ↦ ENNReal.ofReal (p_Y p.2) := by
      rw [hprod_wd]; exact Measure.rnDeriv_withDensity _ hden_meas
    have hae_base : ρ.rnDeriv (ρ.fst.prod ρ.snd) =ᵐ[μ_X.prod volume]
        fun p ↦ ENNReal.ofReal (φ (p.2 - p.1) / p_Y p.2) := by
      filter_upwards [hdiv, hrn1, hrn2] with p hdp h1 h2
      rw [hdp, h1, h2, ← ENNReal.ofReal_div_of_pos (hp_pos p.2)]
    exact hρ_ac.ae_le hae_base
  have hllr : llr ρ (ρ.fst.prod ρ.snd) =ᵐ[ρ]
      fun p ↦ Real.log (φ (p.2 - p.1)) - Real.log (p_Y p.2) := by
    filter_upwards [hrn] with p hp
    rw [llr, hp, ENNReal.toReal_ofReal (div_pos (hφ_pos _) (hp_pos _)).le,
      Real.log_div (hφ_pos _).ne' (hp_pos _).ne']
  have hφ_int_log :=
    integrable_mul_log_multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) hQ
  have hpY_int_log := integrable_mul_log_conv_multivariateGaussianPDFReal hX hZ hXZ hQ
  have hφ_log_int : Integrable (fun z ↦ Real.log (φ z)) (multivariateGaussian 0 Q_Z) := by
    rw [multivariateGaussian_eq_withDensity hQ 0, multivariateGaussianPDF_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hφ_meas.aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 Q_Z))]
    exact hφ_int_log.congr (ae_of_all _ fun z ↦ by simp [φ, smul_eq_mul])
  have hlaw_diff : ρ.map (fun p ↦ p.2 - p.1) = multivariateGaussian 0 Q_Z := by
    have hdiff_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 - p.1) := measurable_snd.sub measurable_fst
    have hsub : ρ.map (fun p ↦ p.2 - p.1) = P.map Z := by
      dsimp only [ρ]
      rw [AEMeasurable.map_map_of_aemeasurable hdiff_meas.aemeasurable hXY_meas]
      congr 1
      funext ω
      simp
    exact hsub.trans hZ.map_eq
  have hterm1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.log (φ (p.2 - p.1))) ρ := by
    rw [← hlaw_diff] at hφ_log_int
    exact hφ_log_int.comp_measurable (measurable_snd.sub measurable_fst)
  have hterm1_val : ∫ p, Real.log (φ (p.2 - p.1)) ∂ρ = -shannonDiffEntropy φ := by
    have heq : ∫ p, Real.log (φ (p.2 - p.1)) ∂ρ =
        ∫ z, Real.log (φ z) ∂(ρ.map (fun p ↦ p.2 - p.1)) :=
      (integral_map (measurable_snd.sub measurable_fst).aemeasurable
        hφ_meas.log.aestronglyMeasurable).symm
    rw [heq, hlaw_diff, multivariateGaussian_eq_withDensity hQ 0, multivariateGaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal hφ_meas.aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg 0 Q_Z)), shannonDiffEntropy_def]
    simp [smul_eq_mul]
  have hpY_log_int : Integrable (fun y ↦ Real.log (p_Y y)) ρ.snd := by
    rw [hsnd, TauCeti.Probability.integrable_withDensity_ofReal_iff hp_cont.measurable.aemeasurable
      (ae_of_all _ fun y ↦ (hp_pos y).le)]
    change Integrable (fun y ↦ p_Y y * Real.log (p_Y y)) volume at hpY_int_log
    exact hpY_int_log.congr (ae_of_all _ fun y ↦ by simp only [smul_eq_mul]; rfl)
  have hterm2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.log (p_Y p.2)) ρ := by
    have hsnd' : ρ.snd = ρ.map Prod.snd := rfl
    rw [hsnd'] at hpY_log_int
    exact hpY_log_int.comp_measurable measurable_snd
  have hterm2_val : ∫ p, Real.log (p_Y p.2) ∂ρ = -shannonDiffEntropy p_Y := by
    have heq : ∫ p, Real.log (p_Y p.2) ∂ρ = ∫ y, Real.log (p_Y y) ∂ρ.snd :=
      (integral_map measurable_snd.aemeasurable hp_cont.measurable.log.aestronglyMeasurable).symm
    rw [heq, hsnd, TauCeti.Probability.integral_withDensity_ofReal hp_cont.measurable.aemeasurable
      (ae_of_all _ fun y ↦ (hp_pos y).le), shannonDiffEntropy_def]
    dsimp only [p_Y]
    simp [smul_eq_mul]
  have hllr_int : Integrable (llr ρ (ρ.fst.prod ρ.snd)) ρ :=
    (hterm1_int.sub hterm2_int).congr hllr.symm
  rw [mutualInfoRV_def, mutualInfo_def, klDiv_of_ac_of_integrable hac hllr_int,
    integral_congr_ae hllr, integral_sub hterm1_int hterm2_int, hterm1_val, hterm2_val]
  simp only [probReal_univ, φ]
  congr 1
  ring

/-- **Gaussian additive differential-entropy monotonicity**: for `X ∈ L²(P)` independent of
`Z ~ N(0, Q_Z)` (`Q_Z > 0`), the output density `p_Y` satisfies
`shannonDiffEntropy (multivariateGaussianPDFReal 0 Q_Z) ≤ shannonDiffEntropy p_Y`. -/
theorem shannonDiffEntropy_add_gaussian_ge {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    {Q_Z : Matrix (Fin d) (Fin d) ℝ} (hX : MemLp X 2 P)
    (hZ : HasLaw Z (multivariateGaussian 0 Q_Z) P) (hXZ : X ⟂ᵢ[P] Z) (hQ : Q_Z.PosDef) :
    let μ_X := P.map X
    let p_Y : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ ∫ x, multivariateGaussianPDFReal 0 Q_Z (y - x) ∂μ_X
    shannonDiffEntropy (multivariateGaussianPDFReal 0 Q_Z) ≤ shannonDiffEntropy p_Y :=
  shannonDiffEntropy_conv_ge_left (isProbabilityDensity_multivariateGaussianPDFReal 0 hQ)
    (measurable_multivariateGaussianPDFReal 0 Q_Z)
    (multivariateGaussianPDFReal_zero_le_const Q_Z hQ)
    (integrable_mul_log_multivariateGaussianPDFReal 0 hQ)
    (integrable_mul_log_conv_multivariateGaussianPDFReal hX hZ hXZ hQ)

end GaussianChannelMI

section NoiseAdditionInequality

/-- **Noise-addition mutual information contraction** (pairwise independence form): if `X` is
independent of `(Z₁, Z₂)` under `P`, then
`I(X + Z₁ + Z₂ ; Z₁) ≤ I(Z₁ + Z₂ ; Z₁)`. -/
theorem mutualInfoRV_add_noise_le_of_indepFun {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {X Z₁ Z₂ : Ω → E} (hX : AEMeasurable X P) (hZ₁ : AEMeasurable Z₁ P)
    (hZ₂ : AEMeasurable Z₂ P) (hInd : IndepFun X (fun ω ↦ (Z₁ ω, Z₂ ω)) P) :
    mutualInfoRV (fun ω ↦ X ω + Z₁ ω + Z₂ ω) Z₁ P ≤
      mutualInfoRV (fun ω ↦ Z₁ ω + Z₂ ω) Z₁ P := by
  let U : Ω → E := fun ω ↦ Z₁ ω + Z₂ ω
  have hU : AEMeasurable U P := hZ₁.add hZ₂
  have hInd' : IndepFun X (fun ω ↦ (U ω, Z₁ ω)) P :=
    hInd.comp measurable_id (measurable_fst.add measurable_snd |>.prodMk measurable_fst)
  have hdpi : mutualInfoRV (fun ω ↦ X ω + U ω) Z₁ P ≤
      mutualInfoRV (fun ω ↦ (X ω, U ω)) Z₁ P := by
    have hcomp := mutualInfoRV_comp_le (X := fun ω ↦ (X ω, U ω)) (Y := Z₁) (P := P)
      (f := fun p : E × E ↦ p.1 + p.2) (g := id) (hX.prodMk hU) hZ₁ measurable_add measurable_id
    simpa [Function.comp_def] using hcomp
  have hpair_eq : (fun ω ↦ X ω + Z₁ ω + Z₂ ω) = fun ω ↦ X ω + U ω := by
    funext ω; simp [U, add_assoc]
  rw [hpair_eq]
  refine hdpi.trans_eq ?_
  let μ_X := P.map X
  let μ_U := P.map U
  let μ_Z := P.map Z₁
  let μ_UZ := P.map (fun ω ↦ (U ω, Z₁ ω))
  let e : E × (E × E) ≃ᵐ (E × E) × E := MeasurableEquiv.prodAssoc.symm
  have hjoint_eq : P.map (fun ω ↦ ((X ω, U ω), Z₁ ω)) = (μ_X.prod μ_UZ).map e := by
    have h1 : P.map (fun ω ↦ (X ω, (U ω, Z₁ ω))) = μ_X.prod μ_UZ :=
      hInd'.map_prod_eq_prod_map_map hX (hU.prodMk hZ₁)
    rw [← h1, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hX.prodMk (hU.prodMk hZ₁))]
    rfl
  have hfst_eq : P.map (fun ω ↦ (X ω, U ω)) = μ_X.prod μ_U :=
    (hInd.comp measurable_id (measurable_fst.add measurable_snd)).map_prod_eq_prod_map_map hX hU
  have hprod_eq : (P.map (fun ω ↦ (X ω, U ω))).prod μ_Z =
      (μ_X.prod (μ_U.prod μ_Z)).map e := by
    rw [hfst_eq, ← Measure.prodAssoc_prod (μ := μ_X) (ν := μ_U) (τ := μ_Z)]
    exact (MeasurableEquiv.map_symm_map e.symm).symm
  have hfst_marg : (P.map (fun ω ↦ ((X ω, U ω), Z₁ ω))).fst = P.map (fun ω ↦ (X ω, U ω)) :=
    Measure.fst_map_prodMk₀ (hX.prodMk hU) hZ₁
  have hsnd_marg : (P.map (fun ω ↦ ((X ω, U ω), Z₁ ω))).snd = μ_Z :=
    Measure.snd_map_prodMk₀ (hX.prodMk hU) hZ₁
  rw [mutualInfoRV_def, mutualInfoRV_def, mutualInfo_def, mutualInfo_def, hfst_marg, hsnd_marg,
    hjoint_eq, hprod_eq]
  have hkl_map : klDiv ((μ_X.prod μ_UZ).map e) ((μ_X.prod (μ_U.prod μ_Z)).map e) =
      klDiv (μ_X.prod μ_UZ) (μ_X.prod (μ_U.prod μ_Z)) := by
    refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
    have h := klDiv_map_le ((μ_X.prod μ_UZ).map e) ((μ_X.prod (μ_U.prod μ_Z)).map e)
      e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  rw [hkl_map, Measure.klDiv_prod_right]
  have hfst_UZ : μ_UZ.fst = μ_U := Measure.fst_map_prodMk₀ hU hZ₁
  have hsnd_UZ : μ_UZ.snd = μ_Z := Measure.snd_map_prodMk₀ hU hZ₁
  rw [hfst_UZ, hsnd_UZ, measure_univ, one_mul]

/-- **Noise-addition mutual information contraction**: for mutually independent random variables
`X, Z₁, Z₂` under `P`, `mutualInfoRV (fun ω ↦ X ω + Z₁ ω + Z₂ ω) Z₁ P ≤
  mutualInfoRV (fun ω ↦ Z₁ ω + Z₂ ω) Z₁ P`. -/
theorem mutualInfoRV_add_noise_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
    {X Z₁ Z₂ : Ω → E} (hX : AEMeasurable X P) (hZ₁ : AEMeasurable Z₁ P)
    (hZ₂ : AEMeasurable Z₂ P) (hInd : iIndepFun ![X, Z₁, Z₂] P) :
    mutualInfoRV (fun ω ↦ X ω + Z₁ ω + Z₂ ω) Z₁ P ≤
      mutualInfoRV (fun ω ↦ Z₁ ω + Z₂ ω) Z₁ P := by
  have hmeas : ∀ i : Fin 3, AEMeasurable (![X, Z₁, Z₂] i) P := fun i ↦ by
    fin_cases i <;> assumption
  have hInd_pair : IndepFun X (fun ω ↦ (Z₁ ω, Z₂ ω)) P :=
    (hInd.indepFun_prodMk₀ hmeas 1 2 0 (by decide) (by decide)).symm
  exact mutualInfoRV_add_noise_le_of_indepFun hX hZ₁ hZ₂ hInd_pair

end NoiseAdditionInequality

end AdditiveGaussianChannel

end PaperLib.InformationTheory
