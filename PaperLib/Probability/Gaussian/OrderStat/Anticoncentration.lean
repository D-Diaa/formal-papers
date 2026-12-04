module

public import PaperLib.Probability.Gaussian.OrderStat.Density
public import PaperLib.Probability.Gaussian.OrderStat.TieBreaking
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics

This module establishes dimension-free anticoncentration (Lévy concentration) bounds for the `k`-th
largest entry `Statistics.descOrderStat` of a finite family of jointly Gaussian random variables
with unit marginal variances and arbitrary correlation structure and mean:

1. **Mills' ratio reciprocal bound (`ProbabilityTheory.inv_millsRatio_lt_one_add_max`,
   `ProbabilityTheory.inv_millsRatio_le_one_add_max`)**:
   `(millsRatio u)⁻¹ < 1 + max u 0` for every `u : ℝ`, proved via monotonicity and `R(0) = √(π/2)`
   for `u ≤ 0` and Birnbaum's inequality for `u > 0`.
2. **Supremum-norm integrability and centering inequality
   (`ProbabilityTheory.integrable_norm_sub`, `ProbabilityTheory.integrable_norm`,
   `ProbabilityTheory.integral_norm_sub_mean_le_integral_norm`)**:
   integrability of `‖X - c‖` and `‖X‖` on `ι → ℝ` for any jointly Gaussian vector `X`, together
   with the symmetry bound `𝔼[‖X - 𝔼[X]‖] ≤ 𝔼[‖X‖]` via negation invariance of centered Gaussian
   laws.
3. **Pointwise density bound (`ProbabilityTheory.kTildeMaxDensity_le`)**:
   `kTildeMaxDensity P X k y ≤ 1 + 𝔼[‖X - 𝔼[X]‖]` uniformly in `y : ℝ` for jointly Gaussian `X`
   with unit marginal variances.
4. **Dimension-free anticoncentration inequalities**:
   interval concentration bounds for `kTildeMax`
   (`ProbabilityTheory.measureReal_kTildeMax_mem_Icc_le`) and measurability-free bounds for
   `Statistics.descOrderStat`
   (`ProbabilityTheory.measureReal_descOrderStat_mem_Icc_le_sub_mean`,
   `ProbabilityTheory.measureReal_descOrderStat_mem_Icc_le`,
   `ProbabilityTheory.iSup_measureReal_descOrderStat_mem_Icc_le`), specialized to
   `multivariateGaussian`
   (`ProbabilityTheory.measureReal_descOrderStat_mem_Icc_multivariateGaussian_le`,
   `ProbabilityTheory.iSup_measureReal_descOrderStat_mem_Icc_multivariateGaussian_le`) and
   witnessed on a non-diagonal rank-2 correlation matrix
   (`ProbabilityTheory.anticoncentrationWitness_finThree`).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory

/-! ### 1. Mills' Ratio Reciprocal Bound -/

section MillsRatioBound

/-- Strict reciprocal bound for Mills' ratio: `(millsRatio u)⁻¹ < 1 + max u 0` for all `u : ℝ`. -/
theorem inv_millsRatio_lt_one_add_max (u : ℝ) : (millsRatio u)⁻¹ < 1 + max u 0 := by
  rcases le_or_gt u 0 with hu | hu
  · have hmax : max u 0 = 0 := max_eq_right hu
    have h1 : (1 : ℝ) < Real.sqrt (Real.pi / 2) := by
      rw [Real.lt_sqrt zero_le_one, one_pow]
      linarith [Real.pi_gt_three]
    have h2 : (1 : ℝ) < millsRatio u := by
      calc (1 : ℝ) < Real.sqrt (Real.pi / 2) := h1
        _ = millsRatio 0 := millsRatio_zero.symm
        _ ≤ millsRatio u := antitone_millsRatio hu
    rw [hmax, add_zero]
    exact inv_lt_one_of_one_lt₀ h2
  · have hmax : max u 0 = u := max_eq_left hu.le
    have hpos_den : 0 < Real.sqrt (u ^ 2 + 4) + u := by positivity
    have hbirn : 2 / (Real.sqrt (u ^ 2 + 4) + u) < millsRatio u :=
      birnbaum_eq_two_div u ▸ birnbaum_lt_millsRatio u
    have hinv : (millsRatio u)⁻¹ < (Real.sqrt (u ^ 2 + 4) + u) / 2 := by
      have h := inv_strictAnti₀ (by positivity : 0 < 2 / (Real.sqrt (u ^ 2 + 4) + u)) hbirn
      rwa [inv_div] at h
    have hsqrt : Real.sqrt (u ^ 2 + 4) < u + 2 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    rw [hmax]
    linarith

/-- Reciprocal bound for Mills' ratio: `(millsRatio u)⁻¹ ≤ 1 + max u 0` for all `u : ℝ`. -/
theorem inv_millsRatio_le_one_add_max (u : ℝ) : (millsRatio u)⁻¹ ≤ 1 + max u 0 :=
  (inv_millsRatio_lt_one_add_max u).le

end MillsRatioBound

/-! ### 2. Supremum-Norm Integrability and Centering Inequality -/

section NormCentering

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- For a jointly Gaussian family `X : Ω → ι → ℝ` and any shift `c : ι → ℝ`, the supremum norm
`‖fun l ↦ X ω l - c l‖` on `ι → ℝ` is integrable. -/
theorem integrable_norm_sub {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (c : ι → ℝ) :
    Integrable (fun ω ↦ ‖fun l ↦ X ω l - c l‖) P := by
  have := hX.isProbabilityMeasure
  exact (hX.integrable.sub (integrable_const c)).norm

/-- For a jointly Gaussian family `X : Ω → ι → ℝ`, the supremum norm `‖X ω‖` is integrable. -/
theorem integrable_norm {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ‖X ω‖) P := by
  have := hX.isProbabilityMeasure
  exact hX.integrable.norm

/-- Symmetry centering inequality for the supremum norm of a jointly Gaussian family:
`∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P ≤ ∫ ω, ‖X ω‖ ∂P`. -/
theorem integral_norm_sub_mean_le_integral_norm {P : Measure Ω} {X : Ω → ι → ℝ}
    (hX : HasGaussianLaw X P) :
    ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P ≤ ∫ ω, ‖X ω‖ ∂P := by
  have := hX.isProbabilityMeasure
  let μ : ι → ℝ := fun l ↦ ∫ ω', X ω' l ∂P
  let ν : Measure (ι → ℝ) := (P.map X).map (fun x : ι → ℝ ↦ x - μ)
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have : IsGaussian ν := inferInstance
  have hν_mean : ∫ z : ι → ℝ, z ∂ν = 0 := by
    ext i
    let πi : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
    have hπ := πi.integral_comp_id_comm (IsGaussian.integrable_id (μ := ν))
    change πi (∫ z : ι → ℝ, z ∂ν) = 0
    rw [← hπ]
    have h1 : ∫ z : ι → ℝ, πi z ∂ν = ∫ y : ι → ℝ, (y i - μ i) ∂(P.map X) :=
      integral_map (continuous_id.sub continuous_const).measurable.aemeasurable
        (measurable_pi_apply i).aestronglyMeasurable
    have h2 : ∫ y : ι → ℝ, (y i - μ i) ∂(P.map X) = ∫ ω, (X ω i - μ i) ∂P :=
      integral_map hX.aemeasurable
        ((measurable_pi_apply i).sub measurable_const).aestronglyMeasurable
    have hXi : Integrable (fun ω ↦ X ω i) P :=
      (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX i).integrable
    rw [h1, h2, integral_sub hXi (integrable_const (μ i)), integral_const]
    simp [μ]
  have hν_neg : ν.map (fun z : ι → ℝ ↦ -z) = ν := IsGaussian.map_neg_eq_self ν hν_mean
  have hX_eq : ∫ ω, ‖fun l ↦ X ω l - μ l‖ ∂P = ∫ z : ι → ℝ, ‖z‖ ∂ν := by
    have h1 : ∫ z : ι → ℝ, ‖z‖ ∂ν = ∫ y : ι → ℝ, ‖y - μ‖ ∂(P.map X) :=
      integral_map (continuous_id.sub continuous_const).measurable.aemeasurable
        continuous_norm.measurable.aestronglyMeasurable
    have h2 : ∫ y : ι → ℝ, ‖y - μ‖ ∂(P.map X) = ∫ ω, ‖X ω - μ‖ ∂P :=
      integral_map hX.aemeasurable (continuous_norm.measurable.comp
        (continuous_id.sub continuous_const).measurable).aestronglyMeasurable
    exact (h1.trans h2).symm
  have hpos_eq : ∫ z : ι → ℝ, ‖z + μ‖ ∂ν = ∫ ω, ‖X ω‖ ∂P := by
    have h1 : ∫ z : ι → ℝ, ‖z + μ‖ ∂ν = ∫ y : ι → ℝ, ‖(y - μ) + μ‖ ∂(P.map X) :=
      integral_map (continuous_id.sub continuous_const).measurable.aemeasurable
        (continuous_norm.measurable.comp
          (continuous_id.add continuous_const).measurable).aestronglyMeasurable
    have h2 : ∫ y : ι → ℝ, ‖(y - μ) + μ‖ ∂(P.map X) = ∫ y : ι → ℝ, ‖y‖ ∂(P.map X) := by
      simp
    have h3 : ∫ y : ι → ℝ, ‖y‖ ∂(P.map X) = ∫ ω, ‖X ω‖ ∂P :=
      integral_map hX.aemeasurable continuous_norm.measurable.aestronglyMeasurable
    exact h1.trans (h2.trans h3)
  have hneg_eq : ∫ z : ι → ℝ, ‖-z + μ‖ ∂ν = ∫ ω, ‖X ω‖ ∂P := by
    have hmap : ∫ z : ι → ℝ, ‖z + μ‖ ∂(ν.map (fun z : ι → ℝ ↦ -z)) =
        ∫ z : ι → ℝ, ‖-z + μ‖ ∂ν :=
      integral_map continuous_neg.measurable.aemeasurable
        (continuous_norm.measurable.comp
          (continuous_id.add continuous_const).measurable).aestronglyMeasurable
    rw [hν_neg] at hmap
    exact hmap.symm.trans hpos_eq
  have hν_gauss : HasGaussianLaw (id : (ι → ℝ) → (ι → ℝ)) ν :=
    IsGaussian.hasGaussianLaw_id (μ := ν)
  have hint_z : Integrable (fun z : ι → ℝ ↦ ‖z‖) ν := integrable_norm hν_gauss
  have hint_pos : Integrable (fun z : ι → ℝ ↦ ‖z + μ‖) ν :=
    (hν_gauss.integrable.add (integrable_const μ)).norm
  have hint_neg : Integrable (fun z : ι → ℝ ↦ ‖-z + μ‖) ν :=
    (hν_gauss.neg.integrable.add (integrable_const μ)).norm
  have hpt : ∀ z : ι → ℝ, 2 * ‖z‖ ≤ ‖z + μ‖ + ‖-z + μ‖ := by
    intro z
    rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2),
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro l
    rw [Real.norm_eq_abs, le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
    have htri : 2 * |z l| ≤ |z l + μ l| + |-z l + μ l| := by
      have h2 : 2 * z l = (z l + μ l) - (-z l + μ l) := by ring
      calc 2 * |z l| = |2 * z l| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |(z l + μ l) - (-z l + μ l)| := by rw [h2]
        _ ≤ |z l + μ l| + |-z l + μ l| := abs_sub _ _
    have hle1 : |z l + μ l| ≤ ‖z + μ‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (z + μ) l
    have hle2 : |-z l + μ l| ≤ ‖-z + μ‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (-z + μ) l
    linarith
  have hint_le : ∫ z : ι → ℝ, 2 * ‖z‖ ∂ν ≤ ∫ z : ι → ℝ, (‖z + μ‖ + ‖-z + μ‖) ∂ν :=
    integral_mono (hint_z.const_mul 2) (hint_pos.add hint_neg) hpt
  rw [integral_const_mul, integral_add hint_pos hint_neg, hpos_eq, hneg_eq, ← hX_eq] at hint_le
  linarith

end NormCentering

/-! ### 3. Pointwise Density Bound -/

section DensityBound

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Uniform pointwise upper bound on the tie-broken order-statistic density:
`kTildeMaxDensity P X k y ≤ 1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P`. -/
theorem kTildeMaxDensity_le {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) :
    kTildeMaxDensity P X k y ≤
      1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P := by
  have := hX.isProbabilityMeasure
  let μ : ι → ℝ := fun l ↦ ∫ ω', X ω' l ∂P
  have hL2 : ∀ i : ι, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX i).memLp_two
  have hint_norm : Integrable (fun ω ↦ 1 + ‖fun l ↦ X ω l - μ l‖) P :=
    (integrable_const (1 : ℝ)).add (integrable_norm_sub hX μ)
  have hint_rhs : ∀ j : ι,
      Integrable (fun ω ↦ (1 + ‖fun l ↦ X ω l - μ l‖) *
        tieInclusionWeight k (X ω) j) P := by
    intro j
    have hmeas : AEMeasurable
        (fun ω ↦ (1 + ‖fun l ↦ X ω l - μ l‖) * tieInclusionWeight k (X ω) j) P := by
      refine AEMeasurable.mul (aemeasurable_const.add ?_)
        ((measurable_tieInclusionWeight k j).comp_aemeasurable hX.aemeasurable)
      exact continuous_norm.measurable.comp_aemeasurable
        ((continuous_id.sub continuous_const).measurable.comp_aemeasurable hX.aemeasurable)
    refine hint_norm.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn1 : 0 ≤ 1 + ‖fun l ↦ X ω l - μ l‖ := by
      linarith [norm_nonneg (fun l ↦ X ω l - μ l)]
    have hnn2 : 0 ≤ tieInclusionWeight k (X ω) j := tieInclusionWeight_nonneg k (X ω) j
    rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
    exact mul_le_of_le_one_right hnn1 (tieInclusionWeight_le_one k (X ω) j)
  have hterm : ∀ j : ι,
      gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y ≤
        ∫ ω, (1 + ‖fun l ↦ X ω l - μ l‖) * tieInclusionWeight k (X ω) j ∂P := by
    intro j
    have hpdf_eq : gaussianPDFReal (μ j) 1 y = gaussianPDFReal 0 1 (y - μ j) := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      simp
    have hIoi_eq : ∫ t in Set.Ioi y, gaussianPDFReal (μ j) 1 t =
        millsRatio (y - μ j) * gaussianPDFReal (μ j) 1 y := by
      rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf (μ j) one_ne_zero y]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      rw [show μ j - y = -(y - μ j) by ring, ← gaussianQ_eq_cdf_neg,
        gaussianQ_eq_millsRatio_mul_gaussianPDFReal, hpdf_eq]
    have hmills_pos : 0 < millsRatio (y - μ j) := millsRatio_pos (y - μ j)
    have hterm_eq : gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y =
        (millsRatio (y - μ j))⁻¹ *
          ∫ t in Set.Ioi y,
            gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j y := by
      rw [integral_mul_const, hIoi_eq, ← mul_assoc, inv_mul_cancel_left₀ hmills_pos.ne']
    have hint_g : IntegrableOn
        (fun t ↦ gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t)
        (Set.Ioi y) volume := by
      refine Integrable.integrableOn ?_
      refine (integrable_gaussianPDFReal (μ j) 1).mono' ?_
        (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact ((measurable_gaussianPDFReal _ _).mul
          (measurable_gaussianOrderStatSliceWeight P X k j)).aestronglyMeasurable
      · have hnn : 0 ≤ gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t :=
          mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianOrderStatSliceWeight_nonneg P X k j t)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
          (gaussianOrderStatSliceWeight_le_one P X k j t)
    have hmono_int :
        ∫ t in Set.Ioi y, gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j y ≤
          ∫ t in Set.Ioi y, gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t := by
      refine setIntegral_mono_on ((integrable_gaussianPDFReal (μ j) 1).mul_const _).integrableOn
        hint_g measurableSet_Ioi fun t ht ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (monotone_gaussianOrderStatSliceWeight hk hkp hL2 hvar j ht.le)
        (gaussianPDFReal_nonneg _ _ _)
    have hIoi_nonneg : 0 ≤ ∫ t in Set.Ioi y,
        gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ ↦
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianOrderStatSliceWeight_nonneg P X k j t)
    have hstep1 : gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y ≤
        (1 + max (y - μ j) 0) *
          ∫ ω, (Set.Ioi y).indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P := by
      calc gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y
          = (millsRatio (y - μ j))⁻¹ *
              ∫ t in Set.Ioi y,
                gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j y := hterm_eq
        _ ≤ (millsRatio (y - μ j))⁻¹ *
              ∫ t in Set.Ioi y,
                gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t :=
            mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hmills_pos.le)
        _ ≤ (1 + max (y - μ j) 0) *
              ∫ t in Set.Ioi y,
                gaussianPDFReal (μ j) 1 t * gaussianOrderStatSliceWeight P X k j t :=
            mul_le_mul_of_nonneg_right (inv_millsRatio_le_one_add_max (y - μ j)) hIoi_nonneg
        _ = (1 + max (y - μ j) 0) *
              ∫ ω, (Set.Ioi y).indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P := by
            rw [integral_indicator_mul_tieInclusionWeight_eq hX hvar k j measurableSet_Ioi]
    have hXj_aem : AEMeasurable (fun ω ↦ X ω j) P :=
      (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX j).aemeasurable
    have hint_lhs : Integrable
        (fun ω ↦ (1 + max (y - μ j) 0) *
          ((Set.Ioi y).indicator 1 (X ω j) * tieInclusionWeight k (X ω) j)) P := by
      refine Integrable.const_mul ?_ _
      have hmeas : AEMeasurable
          (fun ω ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) (X ω j) *
            tieInclusionWeight k (X ω) j) P :=
        ((measurable_one.indicator measurableSet_Ioi).comp_aemeasurable hXj_aem).mul
          ((measurable_tieInclusionWeight k j).comp_aemeasurable hX.aemeasurable)
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have h1 : 0 ≤ (Set.Ioi y).indicator (1 : ℝ → ℝ) (X ω j) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [Real.norm_of_nonneg (mul_nonneg h1 (tieInclusionWeight_nonneg _ _ _))]
      have h1_le : (Set.Ioi y).indicator (1 : ℝ → ℝ) (X ω j) ≤ 1 := by
        by_cases h : X ω j ∈ Set.Ioi y <;> simp [h]
      exact (mul_le_mul_of_nonneg_left (tieInclusionWeight_le_one _ _ _) h1).trans (by linarith)
    have hpt : ∀ ω : Ω,
        (1 + max (y - μ j) 0) *
          ((Set.Ioi y).indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) ≤
        (1 + ‖fun l ↦ X ω l - μ l‖) * tieInclusionWeight k (X ω) j := by
      intro ω
      have hw_nn : 0 ≤ tieInclusionWeight k (X ω) j := tieInclusionWeight_nonneg k (X ω) j
      by_cases hmem : X ω j ∈ Set.Ioi y
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
        have hlt : y < X ω j := hmem
        have hle_norm : max (y - μ j) 0 ≤ ‖fun l ↦ X ω l - μ l‖ := by
          refine max_le ?_ (norm_nonneg _)
          calc y - μ j ≤ X ω j - μ j := by linarith
            _ ≤ |X ω j - μ j| := le_abs_self _
            _ ≤ ‖fun l ↦ X ω l - μ l‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun l ↦ X ω l - μ l) j
        exact mul_le_mul_of_nonneg_right (by linarith) hw_nn
      · simp only [Set.indicator_of_notMem hmem, zero_mul, mul_zero]
        exact mul_nonneg (by linarith [norm_nonneg (fun l ↦ X ω l - μ l)]) hw_nn
    refine hstep1.trans ?_
    rw [← integral_const_mul]
    exact integral_mono hint_lhs (hint_rhs j) hpt
  have hsum_le :
      ∑ j : ι, gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y ≤
        (k : ℝ) * (1 + ∫ ω, ‖fun l ↦ X ω l - μ l‖ ∂P) := by
    calc ∑ j : ι, gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y
        ≤ ∑ j : ι, ∫ ω, (1 + ‖fun l ↦ X ω l - μ l‖) *
            tieInclusionWeight k (X ω) j ∂P := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ∫ ω, ∑ j : ι, (1 + ‖fun l ↦ X ω l - μ l‖) *
            tieInclusionWeight k (X ω) j ∂P :=
          (integral_finsetSum Finset.univ fun j _ ↦ hint_rhs j).symm
      _ = ∫ ω, (1 + ‖fun l ↦ X ω l - μ l‖) * (k : ℝ) ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [← Finset.mul_sum, sum_tieInclusionWeight hkp (X ω)]
      _ = (k : ℝ) * (1 + ∫ ω, ‖fun l ↦ X ω l - μ l‖ ∂P) := by
          rw [integral_mul_const, integral_add (integrable_const (1 : ℝ))
            (integrable_norm_sub hX μ), integral_const]
          simp [mul_comm]
  rw [kTildeMaxDensity_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (k : ℝ)⁻¹ * ∑ j : ι, gaussianPDFReal (μ j) 1 y * gaussianOrderStatSliceWeight P X k j y
      ≤ (k : ℝ)⁻¹ * ((k : ℝ) * (1 + ∫ ω, ‖fun l ↦ X ω l - μ l‖ ∂P)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 + ∫ ω, ‖fun l ↦ X ω l - μ l‖ ∂P := inv_mul_cancel_left₀ hk_pos.ne' _

end DensityBound

/-! ### 4. Anticoncentration Bounds -/

section AnticoncentrationBounds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

/-- Dimension-free anticoncentration bound for the randomized tie-broken order statistic
`kTildeMax` over an arbitrary closed interval `[y, y + ε]`. -/
theorem measureReal_kTildeMax_mem_Icc_le {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P) (hXm : Measurable X)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ Set.Icc y (y + ε)} ≤
      ε * (1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P) := by
  have := hX.isProbabilityMeasure
  let C : ℝ := 1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P
  rw [measureReal_kTildeMax_mem_eq_setIntegral hk hkp hX hXm hvar measurableSet_Icc]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ C) (Set.Icc y (y + ε)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmono : ∫ t in Set.Icc y (y + ε), kTildeMaxDensity P X k t ∂volume ≤
      ∫ _t in Set.Icc y (y + ε), C ∂volume :=
    setIntegral_mono_on (integrable_kTildeMaxDensity P X k).integrableOn hint_const
      measurableSet_Icc fun t _ ↦ kTildeMaxDensity_le hk hkp hX hvar t
  have hconst_eq : ∫ _t in Set.Icc y (y + ε), C ∂volume = ε * C := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hε),
      add_sub_cancel_left]
  exact hmono.trans_eq hconst_eq

/-- Dimension-free anticoncentration bound for the `k`-th largest entry `Statistics.descOrderStat`
in terms of the centered supremum norm, without assuming measurability of `X` beyond
`HasGaussianLaw`. -/
theorem measureReal_descOrderStat_mem_Icc_le_sub_mean {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)} ≤
      (k : ℝ) * ε * (1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P) := by
  have := hX.isProbabilityMeasure
  let X' : Ω → ι → ℝ := hX.aemeasurable.mk X
  have hX'_meas : Measurable X' := hX.aemeasurable.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hX' : HasGaussianLaw X' P := hX.congr hXX'
  have hvar' : ∀ j, Var[fun ω ↦ X' ω j; P] = 1 := fun j ↦ by
    rw [variance_congr (hXX'.symm.mono fun ω hω ↦ congrArg (fun f : ι → ℝ ↦ f j) hω), hvar j]
  have hmean' : ∀ j, ∫ ω', X' ω' j ∂P = ∫ ω', X ω' j ∂P := fun j ↦
    integral_congr_ae (hXX'.symm.mono fun ω hω ↦ congrArg (fun f : ι → ℝ ↦ f j) hω)
  have hint_eq : ∫ ω, ‖fun l ↦ X' ω l - ∫ ω', X' ω' l ∂P‖ ∂P =
      ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P := by
    refine integral_congr_ae (hXX'.symm.mono fun ω hω ↦ ?_)
    simp [hω, hmean']
  have hmeas_eq : P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)} =
      P.real {ω | Statistics.descOrderStat (X' ω) k ∈ Set.Icc y (y + ε)} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact measure_congr (hXX'.mono fun ω hω ↦ by simp [hω])
  have hcoupl := measureReal_descOrderStat_mem_le_mul_kTildeMax P hk hkp hX'_meas
    (B := Set.Icc y (y + ε)) measurableSet_Icc
  have htilde := measureReal_kTildeMax_mem_Icc_le hk hkp hX' hX'_meas hvar' y hε
  rw [hmeas_eq]
  calc P.real {ω | Statistics.descOrderStat (X' ω) k ∈ Set.Icc y (y + ε)}
      ≤ (k : ℝ) *
          (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X' p.1) p.2 ∈ Set.Icc y (y + ε)} :=
        hcoupl
    _ ≤ (k : ℝ) * (ε * (1 + ∫ ω, ‖fun l ↦ X' ω l - ∫ ω', X' ω' l ∂P‖ ∂P)) :=
        mul_le_mul_of_nonneg_left htilde (Nat.cast_nonneg k)
    _ = (k : ℝ) * ε * (1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P) := by
        rw [hint_eq, mul_assoc]

/-- Dimension-free anticoncentration bound for `Statistics.descOrderStat` in terms of
`1 + 𝔼[‖X‖]`. -/
theorem measureReal_descOrderStat_mem_Icc_le {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)} ≤
      2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) := by
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcent := integral_norm_sub_mean_le_integral_norm hX
  have hint_nn : 0 ≤ ∫ ω, ‖X ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg (X ω)
  have hnonneg : 0 ≤ ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) :=
    mul_nonneg (mul_nonneg hε hk_nn) (by linarith)
  calc P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)}
      ≤ (k : ℝ) * ε * (1 + ∫ ω, ‖fun l ↦ X ω l - ∫ ω', X ω' l ∂P‖ ∂P) :=
        measureReal_descOrderStat_mem_Icc_le_sub_mean hk hkp hX hvar y hε
    _ ≤ (k : ℝ) * ε * (1 + ∫ ω, ‖X ω‖ ∂P) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hk_nn hε)
    _ = 1 * (ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P)) := by ring
    _ ≤ 2 * (ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = 2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) := by ring

/-- Uniform (supremum over `y : ℝ`) dimension-free anticoncentration bound for
`Statistics.descOrderStat`. -/
theorem iSup_measureReal_descOrderStat_mem_Icc_le {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P)
    (hvar : ∀ j, Var[fun ω ↦ X ω j; P] = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ y : ℝ, P.real {ω | Statistics.descOrderStat (X ω) k ∈ Set.Icc y (y + ε)}) ≤
      2 * ε * (k : ℝ) * (1 + ∫ ω, ‖X ω‖ ∂P) :=
  ciSup_le fun y ↦ measureReal_descOrderStat_mem_Icc_le hk hkp hX hvar y hε

/-- Dimension-free anticoncentration bound for `Statistics.descOrderStat` under
`multivariateGaussian μ S`. -/
theorem measureReal_descOrderStat_mem_Icc_multivariateGaussian_le [DecidableEq ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    (y : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (multivariateGaussian μ S).real {x | Statistics.descOrderStat x.ofLp k ∈ Set.Icc y (y + ε)} ≤
      2 * ε * (k : ℝ) * (1 + ∫ x, ‖x.ofLp‖ ∂multivariateGaussian μ S) := by
  have hX : HasGaussianLaw (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) (multivariateGaussian μ S) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_equiv
      (EuclideanSpace.equiv ι ℝ)
  have hvar : ∀ i : ι,
      Var[fun x : EuclideanSpace ℝ ι ↦ x.ofLp i; multivariateGaussian μ S] = 1 := fun i ↦ by
    rw [variance_eval_multivariateGaussian hS i, hdiag i]
  exact measureReal_descOrderStat_mem_Icc_le hk hkp hX hvar y hε

/-- Uniform (supremum over `y : ℝ`) dimension-free anticoncentration bound for
`Statistics.descOrderStat` under `multivariateGaussian μ S`. -/
theorem iSup_measureReal_descOrderStat_mem_Icc_multivariateGaussian_le [DecidableEq ι]
    {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ y : ℝ, (multivariateGaussian μ S).real
        {x | Statistics.descOrderStat x.ofLp k ∈ Set.Icc y (y + ε)}) ≤
      2 * ε * (k : ℝ) * (1 + ∫ x, ‖x.ofLp‖ ∂multivariateGaussian μ S) :=
  ciSup_le fun y ↦ measureReal_descOrderStat_mem_Icc_multivariateGaussian_le hk hkp hS hdiag y hε

end AnticoncentrationBounds

/-! ### 5. Non-Vacuity Intended-Domain Witness -/

section Witness

/-- Non-vacuity witness on a non-diagonal, rank-2 positive semidefinite `3 × 3` correlation
matrix `S = B * Bᵀ` (with `B` having rows `![1, 0]`, `![3/5, 4/5]`, `![0, 1]`), verifying that
`iSup_measureReal_descOrderStat_mem_Icc_multivariateGaussian_le` applies at `k = 2`, `μ = 0`. -/
theorem anticoncentrationWitness_finThree :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      S.PosSemidef ∧ (∀ i, S i i = 1) ∧ S 0 1 ≠ 0 ∧
        Nontrivial (Fin 3) ∧ 1 ≤ 2 ∧ 2 ≤ Fintype.card (Fin 3) ∧
        ∀ {ε : ℝ}, 0 ≤ ε →
          (⨆ y : ℝ,
            (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S).real
              {x | Statistics.descOrderStat x.ofLp 2 ∈ Set.Icc y (y + ε)}) ≤
            2 * ε * (2 : ℝ) *
              (1 + ∫ x, ‖x.ofLp‖
                ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) S) := by
  let B : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![3 / 5, 4 / 5], ![0, 1]]
  let S : Matrix (Fin 3) (Fin 3) ℝ := B * B.transpose
  have hS : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hdiag : ∀ i : Fin 3, S i i = 1 := by
    intro i
    dsimp only [S]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp_rw [Matrix.transpose_apply]
    fin_cases i <;> simp [B]
    norm_num
  have h01 : S 0 1 ≠ 0 := by
    dsimp only [S]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp_rw [Matrix.transpose_apply]
    simp [B]
  refine ⟨S, hS, hdiag, h01, inferInstance, by norm_num, by simp, fun hε ↦ ?_⟩
  exact iSup_measureReal_descOrderStat_mem_Icc_multivariateGaussian_le
    (hk := by norm_num) (hkp := by simp) hS hdiag hε

end Witness

end ProbabilityTheory
