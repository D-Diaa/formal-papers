module

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.Moments.TvCovariance
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Total-Variation Bounds for Shifted Multivariate Gaussians

This module proves Pinsker-derived upper bounds on the total-variation distance between
mean-shifted multivariate Gaussian measures on `EuclideanSpace ℝ ι` and extends them by kernel
disintegration to additive random shifts independent of standard multivariate Gaussian noise,
all under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.probTvDist_multivariateGaussian_same_cov_le`: equal-covariance Pinsker bound
  `probTvDist (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) ≤`
  `(1 / 2) * √⟪m₂ - m₁, S⁻¹ (m₂ - m₁)⟫` for any positive-definite covariance matrix `S`.
* `ProbabilityTheory.probTvDist_multivariateGaussian_one_le`,
  `ProbabilityTheory.probTvDist_multivariateGaussian_shift_le`: unit-covariance shift bounds
  `probTvDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤ (1 / 2) * ‖m₂ - m₁‖`
  and `≤ ‖m₂ - m₁‖`.
* `ProbabilityTheory.tvDist_multivariateGaussian_one_le`,
  `ProbabilityTheory.etvDist_multivariateGaussian_one_le`: unnormalized and extended
  total-variation bounds between `multivariateGaussian m₁ 1` and `multivariateGaussian m₂ 1`.
* `ProbabilityTheory.probTvDist_add_gaussian_shift_half_le`,
  `ProbabilityTheory.probTvDist_add_gaussian_shift_le`: total-variation bounds for
  `X + A + B` against `X + B` when `X` has standard Gaussian law `multivariateGaussian 0 1`
  independent of `(A, B)` and `‖A ·‖` is integrable, bounded by `(1 / 2) * ∫ ω, ‖A ω‖ ∂P` and
  `∫ ω, ‖A ω‖ ∂P`.
* `ProbabilityTheory.probTvDist_gaussian_add_shift_half_le`,
  `ProbabilityTheory.probTvDist_gaussian_add_shift_le`: specializations for `X + A` against `X`
  when `X` is independent of `A`.
* `ProbabilityTheory.exists_nontrivial_gaussian_shift_tv_witness`: non-vacuity witness on
  `Fin 2` with non-constant shift `A`, non-degenerate `B`, and strictly positive total-variation
  distance bounded above by `(1 / 2) * ∫ ω, ‖A ω‖ ∂P`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Fixed Mean-Shift Total-Variation Bounds -/

section FixedShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equal-covariance Pinsker bound in normalized `[0, 1]` total variation: for a positive-definite
covariance matrix `S`, `probTvDist (multivariateGaussian m₁ S) (multivariateGaussian m₂ S)` is at
most `(1 / 2 : ℝ) * √⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫`. -/
theorem probTvDist_multivariateGaussian_same_cov_le (m₁ m₂ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    probTvDist (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) ≤
      (1 / 2 : ℝ) * √⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
  have hfin : klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) ≠ ∞ :=
    klDiv_multivariateGaussian_ne_top hS hS
  have hpinsker := probTvDist_le_sqrt_half_klDiv hfin
  rw [toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ hS] at hpinsker
  have hdiv : 2⁻¹ * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ / 2 =
      (1 / 2 : ℝ) ^ 2 * ⟪m₂ - m₁, S⁻¹.toEuclideanLin (m₂ - m₁)⟫ := by
    ring
  rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at hpinsker
  exact hpinsker

/-- Normalized `[0, 1]` total-variation bound between two unit-covariance multivariate Gaussians
with means `m₁` and `m₂`: `probTvDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤
(1 / 2 : ℝ) * ‖m₂ - m₁‖`. -/
theorem probTvDist_multivariateGaussian_one_le (m₁ m₂ : EuclideanSpace ℝ ι) :
    probTvDist (multivariateGaussian m₁ (1 : Matrix ι ι ℝ))
      (multivariateGaussian m₂ (1 : Matrix ι ι ℝ)) ≤ (1 / 2 : ℝ) * ‖m₂ - m₁‖ := by
  have h := probTvDist_multivariateGaussian_same_cov_le m₁ m₂ Matrix.PosDef.one
  simpa [inv_one, Matrix.toLpLin_one, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg (m₂ - m₁))] using h

/-- Coarse normalized total-variation shift bound between two unit-covariance multivariate
Gaussians: `probTvDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤ ‖m₂ - m₁‖`. -/
theorem probTvDist_multivariateGaussian_shift_le (m₁ m₂ : EuclideanSpace ℝ ι) :
    probTvDist (multivariateGaussian m₁ (1 : Matrix ι ι ℝ))
      (multivariateGaussian m₂ (1 : Matrix ι ι ℝ)) ≤ ‖m₂ - m₁‖ :=
  (probTvDist_multivariateGaussian_one_le m₁ m₂).trans (by
    have hnorm : 0 ≤ ‖m₂ - m₁‖ := norm_nonneg _
    linarith)

/-- Unnormalized total-variation bound between two unit-covariance multivariate Gaussians:
`tvDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤ ‖m₂ - m₁‖`. -/
theorem tvDist_multivariateGaussian_one_le (m₁ m₂ : EuclideanSpace ℝ ι) :
    tvDist (multivariateGaussian m₁ (1 : Matrix ι ι ℝ))
      (multivariateGaussian m₂ (1 : Matrix ι ι ℝ)) ≤ ‖m₂ - m₁‖ := by
  have h := probTvDist_multivariateGaussian_one_le m₁ m₂
  rw [probTvDist_def] at h
  linarith

/-- Extended total-variation bound between two unit-covariance multivariate Gaussians:
`etvDist (multivariateGaussian m₁ 1) (multivariateGaussian m₂ 1) ≤ ENNReal.ofReal ‖m₂ - m₁‖`. -/
theorem etvDist_multivariateGaussian_one_le (m₁ m₂ : EuclideanSpace ℝ ι) :
    etvDist (multivariateGaussian m₁ (1 : Matrix ι ι ℝ))
      (multivariateGaussian m₂ (1 : Matrix ι ι ℝ)) ≤ ENNReal.ofReal ‖m₂ - m₁‖ := by
  rw [← ofReal_tvDist]
  exact ENNReal.ofReal_le_ofReal (tvDist_multivariateGaussian_one_le m₁ m₂)

end FixedShift

/-! ### 2. Random Additive Gaussian Shift Bounds via Kernel Disintegration -/

section RandomShift

private def gaussianShiftKernel {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (g : α → EuclideanSpace ℝ ι) (hg : Measurable g) :
    Kernel α (EuclideanSpace ℝ ι) :=
  ⟨fun y ↦ multivariateGaussian (g y) (1 : Matrix ι ι ℝ),
    measurable_multivariateGaussian.comp (hg.prodMk measurable_const)⟩

private lemma gaussianShiftKernel_apply {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] (g : α → EuclideanSpace ℝ ι) (hg : Measurable g) (y : α) :
    gaussianShiftKernel g hg y = multivariateGaussian (g y) (1 : Matrix ι ι ℝ) := rfl

private instance instIsMarkovKernelGaussianShiftKernel
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (g : α → EuclideanSpace ℝ ι) (hg : Measurable g) :
    IsMarkovKernel (gaussianShiftKernel g hg) :=
  ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (g y) 1))⟩

private lemma map_add_comp_eq_comp_gaussianShiftKernel
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → α}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P)
    (hY : AEMeasurable Y P) (hIndep : IndepFun X Y P)
    {g : α → EuclideanSpace ℝ ι} (hg : Measurable g) :
    P.map (fun ω ↦ X ω + g (Y ω)) = gaussianShiftKernel g hg ∘ₘ P.map Y := by
  let φ : EuclideanSpace ℝ ι × α → EuclideanSpace ℝ ι := fun q ↦ q.1 + g q.2
  have hφ : Measurable φ := measurable_fst.add (hg.comp measurable_snd)
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) =
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).prod (P.map Y) := by
    rw [hIndep.map_prod_eq_prod_map_map hX.aemeasurable hY, hX.map_eq]
  have hmap : P.map (fun ω ↦ X ω + g (Y ω)) =
      ((multivariateGaussian 0 (1 : Matrix ι ι ℝ)).prod (P.map Y)).map φ := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hX.aemeasurable.prodMk hY)]
    rfl
  rw [hmap]
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.bind_apply hs (gaussianShiftKernel g hg).aemeasurable,
    Measure.prod_apply_symm (hs.preimage hφ)]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (Prod.mk · y) ⁻¹' (φ ⁻¹' s) = (fun x ↦ g y + x) ⁻¹' s := by
    ext x
    simp [φ, add_comm]
  rw [hpre, ← Measure.map_apply (f := fun x ↦ g y + x) (by fun_prop) hs]
  have hshift := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (g y) 1
  simp only [one_pow, one_smul, smul_zero, add_zero] at hshift
  rw [hshift, gaussianShiftKernel_apply]

/-- **Half-norm total-variation bound for an independent additive Gaussian shift**: if `X` has
standard Gaussian law `multivariateGaussian 0 1` independent of `(A, B)`, `A` and `B` are
`P`-a.e. measurable, and `‖A ·‖` is integrable under `P`, then
`probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω))` is bounded by
`(1 / 2) * ∫ ω, ‖A ω‖ ∂P`. -/
theorem probTvDist_add_gaussian_shift_half_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X A B : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P)
    (hA_meas : AEMeasurable A P) (hB_meas : AEMeasurable B P)
    (hIndep : IndepFun X (fun ω ↦ (A ω, B ω)) P)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖) P) :
    probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
      (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P := by
  let g₁ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ p.1 + p.2
  let g₂ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p ↦ p.2
  have hg₁ : Measurable g₁ := measurable_fst.add measurable_snd
  have hg₂ : Measurable g₂ := measurable_snd
  let κ := gaussianShiftKernel g₁ hg₁
  let η := gaussianShiftKernel g₂ hg₂
  let μ := P.map (fun ω ↦ (A ω, B ω))
  have hAB : AEMeasurable (fun ω ↦ (A ω, B ω)) P := hA_meas.prodMk hB_meas
  have hmap₁ : P.map (fun ω ↦ X ω + A ω + B ω) = κ ∘ₘ μ := by
    have hfun : (fun ω ↦ X ω + A ω + B ω) = fun ω ↦ X ω + g₁ (A ω, B ω) := by
      funext ω; simp [g₁, add_assoc]
    rw [hfun]
    exact map_add_comp_eq_comp_gaussianShiftKernel hX hAB hIndep hg₁
  have hmap₂ : P.map (fun ω ↦ X ω + B ω) = η ∘ₘ μ :=
    map_add_comp_eq_comp_gaussianShiftKernel hX hAB hIndep hg₂
  have hetv : etvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
      ∫⁻ p, ENNReal.ofReal ‖p.1‖ ∂μ := by
    rw [hmap₁, hmap₂]
    refine (etvDist_comp_le_lintegral κ η μ).trans (lintegral_mono fun p ↦ ?_)
    rw [gaussianShiftKernel_apply, gaussianShiftKernel_apply]
    have hpt := etvDist_multivariateGaussian_one_le (g₁ p) (g₂ p)
    have hdiff : g₂ p - g₁ p = -p.1 := by simp [g₁, g₂]
    rwa [hdiff, norm_neg] at hpt
  have hlin : ∫⁻ p, ENNReal.ofReal ‖p.1‖ ∂μ = ENNReal.ofReal (∫ ω, ‖A ω‖ ∂P) := by
    have hm : Measurable fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal ‖p.1‖ :=
      ENNReal.measurable_ofReal.comp measurable_fst.norm
    rw [lintegral_map' hm.aemeasurable hAB]
    exact (ofReal_integral_eq_lintegral_ofReal hA_int
      (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (A ω))).symm
  have htv : tvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
      ∫ ω, ‖A ω‖ ∂P := by
    have hle := hetv.trans_eq hlin
    rw [tvDist]
    exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun ω ↦ norm_nonneg (A ω)) hle
  rw [probTvDist_def]
  linarith

/-- **Total-variation bound for an independent additive Gaussian shift**: under the hypotheses of
`ProbabilityTheory.probTvDist_add_gaussian_shift_half_le`,
`probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤ ∫ ω, ‖A ω‖ ∂P`. -/
theorem probTvDist_add_gaussian_shift_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X A B : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P)
    (hA_meas : AEMeasurable A P) (hB_meas : AEMeasurable B P)
    (hIndep : IndepFun X (fun ω ↦ (A ω, B ω)) P)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖) P) :
    probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
      ∫ ω, ‖A ω‖ ∂P :=
  (probTvDist_add_gaussian_shift_half_le hX hA_meas hB_meas hIndep hA_int).trans (by
    have hint : 0 ≤ ∫ ω, ‖A ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg (A ω)
    linarith)

/-- Specialization of `ProbabilityTheory.probTvDist_add_gaussian_shift_half_le` with `B = 0`:
if `X` has law `multivariateGaussian 0 1` independent of `A` and `‖A ·‖` is integrable under `P`,
then `probTvDist (P.map (fun ω ↦ X ω + A ω)) (P.map X) ≤ (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P`. -/
theorem probTvDist_gaussian_add_shift_half_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X A : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P)
    (hA_meas : AEMeasurable A P) (hIndep : IndepFun X A P)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖) P) :
    probTvDist (P.map (fun ω ↦ X ω + A ω)) (P.map X) ≤ (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P := by
  have hIndep' : IndepFun X (fun ω ↦ (A ω, (0 : EuclideanSpace ℝ ι))) P :=
    hIndep.comp measurable_id (measurable_id.prodMk measurable_const)
  simpa using probTvDist_add_gaussian_shift_half_le hX hA_meas aemeasurable_const hIndep' hA_int

/-- Coarse specialization of `ProbabilityTheory.probTvDist_add_gaussian_shift_le` with `B = 0`:
`probTvDist (P.map (fun ω ↦ X ω + A ω)) (P.map X) ≤ ∫ ω, ‖A ω‖ ∂P`. -/
theorem probTvDist_gaussian_add_shift_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X A : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P)
    (hA_meas : AEMeasurable A P) (hIndep : IndepFun X A P)
    (hA_int : Integrable (fun ω ↦ ‖A ω‖) P) :
    probTvDist (P.map (fun ω ↦ X ω + A ω)) (P.map X) ≤ ∫ ω, ‖A ω‖ ∂P :=
  (probTvDist_gaussian_add_shift_half_le hX hA_meas hIndep hA_int).trans (by
    have hint : 0 ≤ ∫ ω, ‖A ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg (A ω)
    linarith)

end RandomShift

/-! ### 3. Non-Vacuity Witness -/

section Witness

private lemma prod_gaussian_witness_spec
    (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure γ]
    (hγ_mean : ∫ x, x ∂γ = 0) (hγ_int : Integrable id γ) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure P)
      (X A B : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      HasLaw X γ P ∧
      Measurable A ∧ Measurable B ∧ IndepFun X (fun ω ↦ (A ω, B ω)) P ∧
      Integrable A P ∧ (∃ ω₁ ω₂, A ω₁ ≠ A ω₂) ∧ (∃ ω₁ ω₂, B ω₁ ≠ B ω₂) ∧
      0 < probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ∧
      (γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) →
        probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
          (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P) := by
  let P := γ.prod γ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let X : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Prod.fst
  let B : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Prod.snd
  let A : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ e₀ + (2⁻¹ : ℝ) • ω.2
  have hX : HasLaw X γ P := measurePreserving_fst.hasLaw
  have hB : HasLaw B γ P := measurePreserving_snd.hasLaw
  have hA_meas : Measurable A := by fun_prop
  have hB_meas : Measurable B := measurable_snd
  have hIndep0 : IndepFun X B P := indepFun_prod measurable_id measurable_id
  have hIndep : IndepFun X (fun ω ↦ (A ω, B ω)) P :=
    hIndep0.comp measurable_id (by fun_prop : Measurable fun y ↦ (e₀ + (2⁻¹ : ℝ) • y, y))
  have hX_int : Integrable X P := hX.integrable hγ_int
  have hB_int : Integrable B P := hB.integrable hγ_int
  have hA_int : Integrable A P := (integrable_const e₀).add (hB_int.smul (2⁻¹ : ℝ))
  have hAB_neq : ∃ ω₁ ω₂, A ω₁ ≠ A ω₂ := by
    refine ⟨(0, 0), (0, e₀), fun h ↦ ?_⟩
    have h' : (2⁻¹ : ℝ) • e₀ = 0 := by
      have hsub := congrArg (fun v ↦ v - e₀) h
      simpa [A] using hsub.symm
    have he₀ : e₀ ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [e₀] at hc
    rcases smul_eq_zero.mp h' with hc | hv
    · norm_num at hc
    · exact he₀ hv
  have hB_neq : ∃ ω₁ ω₂, B ω₁ ≠ B ω₂ := by
    refine ⟨(0, 0), (0, e₀), fun h ↦ ?_⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [B, e₀] at hc
  have hmap_ne : P.map (fun ω ↦ X ω + A ω + B ω) ≠ P.map (fun ω ↦ X ω + B ω) := by
    intro heq
    have hint_eq : ∫ x, x ∂(P.map (fun ω ↦ X ω + A ω + B ω)) =
        ∫ x, x ∂(P.map (fun ω ↦ X ω + B ω)) := by
      rw [heq]
    have hLHS : ∫ x, x ∂(P.map (fun ω ↦ X ω + A ω + B ω)) = ∫ ω, (X ω + A ω + B ω) ∂P := by
      simpa using integral_map (φ := fun ω ↦ X ω + A ω + B ω) (f := id)
        ((hX.aemeasurable.add hA_meas.aemeasurable).add hB_meas.aemeasurable)
        aestronglyMeasurable_id
    have hRHS : ∫ x, x ∂(P.map (fun ω ↦ X ω + B ω)) = ∫ ω, (X ω + B ω) ∂P := by
      simpa using integral_map (φ := fun ω ↦ X ω + B ω) (f := id)
        (hX.aemeasurable.add hB_meas.aemeasurable) aestronglyMeasurable_id
    rw [hLHS, hRHS] at hint_eq
    have h1 : ∫ ω, (X ω + A ω + B ω) ∂P =
        (∫ ω, X ω ∂P) + (∫ ω, A ω ∂P) + ∫ ω, B ω ∂P := by
      rw [integral_add (f := fun ω ↦ X ω + A ω) (g := B) (hX_int.add hA_int) hB_int,
        integral_add (f := X) (g := A) hX_int hA_int]
    have h2 : ∫ ω, (X ω + B ω) ∂P = (∫ ω, X ω ∂P) + ∫ ω, B ω ∂P :=
      integral_add (f := X) (g := B) hX_int hB_int
    have hA0 : ∫ ω, A ω ∂P = 0 := by
      have hlin : (∫ ω, X ω ∂P) + (∫ ω, A ω ∂P) + ∫ ω, B ω ∂P =
          (∫ ω, X ω ∂P) + ∫ ω, B ω ∂P := h1.symm.trans (hint_eq.trans h2)
      rw [add_right_comm] at hlin
      conv_rhs at hlin => rw [← add_zero ((∫ ω, X ω ∂P) + ∫ ω, B ω ∂P)]
      exact add_left_cancel hlin
    have hB_mean : ∫ ω, B ω ∂P = 0 := by
      rw [hB.integral_eq, hγ_mean]
    have hA_mean : ∫ ω, A ω ∂P = e₀ := by
      change ∫ ω, (e₀ + (2⁻¹ : ℝ) • B ω) ∂P = e₀
      rw [integral_add (f := fun _ ↦ e₀) (g := fun ω ↦ (2⁻¹ : ℝ) • B ω)
          (integrable_const e₀) (hB_int.smul (2⁻¹ : ℝ)),
        integral_const, probReal_univ, one_smul, integral_smul, hB_mean, smul_zero, add_zero]
    have he0 : e₀ = 0 := hA_mean.symm.trans hA0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) he0
    simp [e₀] at hcoord
  have hpos : 0 < probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) := by
    have htv_ne : tvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≠ 0 :=
      fun h0 ↦ hmap_ne (tvDist_eq_zero_iff.mp h0)
    have hprob_ne :
        probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≠ 0 := by
      rw [probTvDist_def]
      intro h0
      rcases mul_eq_zero.mp h0 with hc | ht
      · norm_num at hc
      · exact htv_ne ht
    exact lt_of_le_of_ne (probTvDist_nonneg _ _) hprob_ne.symm
  have hbound : ∀ (hγ : γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
        (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P := fun hγ ↦
    probTvDist_add_gaussian_shift_half_le (hγ ▸ hX) hA_meas.aemeasurable hB_meas.aemeasurable
      hIndep hA_int.norm
  exact ⟨P, inferInstance, X, A, B, hX, hA_meas, hB_meas, hIndep, hA_int,
    hAB_neq, hB_neq, hpos, hbound⟩

/-- Non-vacuity witness on `Fin 2`: there exist a probability measure `P` on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`, a standard Gaussian vector `X`, and
measurable random vectors `A, B` (both non-constant) such that `X` is independent of `(A, B)`,
`A` is integrable, the shifted total-variation distance is strictly positive, and the bound
`probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
(1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P` holds nontrivially. -/
theorem exists_nontrivial_gaussian_shift_tv_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure P)
      (X A B : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      Measurable A ∧ Measurable B ∧ IndepFun X (fun ω ↦ (A ω, B ω)) P ∧
      Integrable A P ∧ (∃ ω₁ ω₂, A ω₁ ≠ A ω₂) ∧ (∃ ω₁ ω₂, B ω₁ ≠ B ω₂) ∧
      0 < probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ∧
      probTvDist (P.map (fun ω ↦ X ω + A ω + B ω)) (P.map (fun ω ↦ X ω + B ω)) ≤
        (1 / 2 : ℝ) * ∫ ω, ‖A ω‖ ∂P := by
  obtain ⟨P, hP, X, A, B, hX, hA, hB, hIndep, hA_int, hAB_neq, hB_neq, hpos, hbound⟩ :=
    prod_gaussian_witness_spec (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      integral_id_multivariateGaussian IsGaussian.integrable_id
  exact ⟨P, hP, X, A, B, hX, hA, hB, hIndep, hA_int, hAB_neq, hB_neq, hpos, hbound rfl⟩

end Witness

end ProbabilityTheory
