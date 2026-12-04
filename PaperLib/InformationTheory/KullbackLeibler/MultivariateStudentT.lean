module

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Probability.Distributions.LogBeta
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.MultivariateT.PDF
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Mutual Information of Multivariate Student-$t$ Distributions

This module defines the closed-form mutual information `studentTMutualInfo` and its excess term
`studentTMutualInfoExcess` over the Gaussian mutual information for bivariate Student-$t$
distributions, proves digamma log-moment identities for chi-squared and univariate Student-$t$
laws, and establishes the exact Kullback-Leibler mutual information formula for non-degenerate
bivariate Student-$t$ vectors.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

public section

namespace InformationTheory

/-! ### Closed-Form Bivariate Student-$t$ Mutual Information -/

/-- Excess mutual information of a bivariate Student-$t$ distribution with `α` degrees of freedom
over a bivariate Gaussian distribution with the same correlation. -/
noncomputable def studentTMutualInfoExcess (α : ℝ) : ℝ :=
  -2 / α + Real.log α + 2 * Real.log (ProbabilityTheory.beta (α / 2) (1 / 2)) +
    (α + 1) * (Real.digamma ((α + 1) / 2) - Real.digamma (α / 2)) - 1 - Real.log (2 * Real.pi)

/-- Definition of `studentTMutualInfoExcess`. -/
theorem studentTMutualInfoExcess_def (α : ℝ) :
    studentTMutualInfoExcess α =
      -2 / α + Real.log α + 2 * Real.log (ProbabilityTheory.beta (α / 2) (1 / 2)) +
        (α + 1) * (Real.digamma ((α +
          1) / 2) - Real.digamma (α / 2)) - 1 - Real.log (2 * Real.pi) := by
  rw [studentTMutualInfoExcess]

/-- Closed-form mutual information between the two coordinates of a bivariate Student-$t$
distribution with `α` degrees of freedom and correlation `ρ`. -/
noncomputable def studentTMutualInfo (α ρ : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - ρ ^ 2) + studentTMutualInfoExcess α

/-- Definition of `studentTMutualInfo`. -/
theorem studentTMutualInfo_def (α ρ : ℝ) :
    studentTMutualInfo α ρ = -(1 / 2) * Real.log (1 - ρ ^ 2) + studentTMutualInfoExcess α := by
  rw [studentTMutualInfo]

/-! ### Invariance Under Measurable Equivalences -/

/-- Mutual information of random variables is invariant under post-composition with measurable
equivalences. -/
theorem mutualInfoRV_comp_measurableEquiv {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY e₁.measurable e₂.measurable) ?_
  have h1 : e₁.symm ∘ (e₁ ∘ X) = X := by ext ω; simp
  have h2 : e₂.symm ∘ (e₂ ∘ Y) = Y := by ext ω; simp
  simpa only [h1, h2] using mutualInfoRV_comp_le (e₁.measurable.comp_aemeasurable hX)
    (e₂.measurable.comp_aemeasurable hY) e₁.symm.measurable e₂.symm.measurable

/-! ### Digamma Log-Moment Identities for Chi-Squared and Student-$t$ Laws -/

private lemma map_div_add_swap_chiSquared {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ((TauCeti.Probability.chiSquaredMeasure k).prod
        (TauCeti.Probability.chiSquaredMeasure α)).map (fun z : ℝ × ℝ ↦ z.2 / (z.2 + z.1)) =
      betaMeasure (α / 2) (k / 2) := by
  have hk2 : 0 < k / 2 := by positivity
  have hα2 : 0 < α / 2 := by positivity
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hm : Measurable (fun w : ℝ × ℝ ↦ w.1 / (w.1 + w.2)) :=
    measurable_fst.div (measurable_fst.add measurable_snd)
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hk,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hα]
  have hcomp : (fun z : ℝ × ℝ ↦ z.2 / (z.2 + z.1)) =
      (fun w : ℝ × ℝ ↦ w.1 / (w.1 + w.2)) ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map hm measurable_swap, Measure.prod_swap,
    TauCeti.Probability.map_div_add_gammaMeasure hα2 hk2 hhalf]

private lemma ae_log_one_add_div_eq_neg_log_chiSquared {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ∀ᵐ z : ℝ × ℝ ∂((TauCeti.Probability.chiSquaredMeasure k).prod
      (TauCeti.Probability.chiSquaredMeasure α)),
      Real.log (1 + z.1 / z.2) = -Real.log (z.2 / (z.2 + z.1)) := by
  have hz1 : ∀ᵐ z : ℝ × ℝ ∂((TauCeti.Probability.chiSquaredMeasure k).prod
      (TauCeti.Probability.chiSquaredMeasure α)), 0 < z.1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_pos_chiSquaredMeasure hk)
  have hz2 : ∀ᵐ z : ℝ × ℝ ∂((TauCeti.Probability.chiSquaredMeasure k).prod
      (TauCeti.Probability.chiSquaredMeasure α)), 0 < z.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_chiSquaredMeasure hα)
  filter_upwards [hz1, hz2] with z h1 h2
  have hsum : 0 < z.2 + z.1 := by linarith
  have hinv : (z.2 / (z.2 + z.1))⁻¹ = 1 + z.1 / z.2 := by
    field_simp [h2.ne', hsum.ne']
  rw [← hinv, Real.log_inv]

/-- Integrability of `z ↦ log (1 + z.1 / z.2)` under the product of independent chi-squared
distributions with degrees of freedom `k > 0` and `α > 0`. -/
theorem integrable_log_one_add_div_chiSquared {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log (1 + z.1 / z.2))
      ((TauCeti.Probability.chiSquaredMeasure k).prod
        (TauCeti.Probability.chiSquaredMeasure α)) := by
  have hβ_int : Integrable Real.log (betaMeasure (α / 2) (k / 2)) :=
    integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_log_betaMeasure (by positivity) (by positivity))
  have hφ : Measurable (fun z : ℝ × ℝ ↦ z.2 / (z.2 + z.1)) :=
    measurable_snd.div (measurable_snd.add measurable_fst)
  rw [← map_div_add_swap_chiSquared hk hα] at hβ_int
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ -Real.log (z.2 / (z.2 + z.1)))
      ((TauCeti.Probability.chiSquaredMeasure k).prod
        (TauCeti.Probability.chiSquaredMeasure α)) :=
    (hβ_int.comp_measurable hφ).neg
  exact hcomp.congr ((ae_log_one_add_div_eq_neg_log_chiSquared hk hα).mono fun _ h ↦ h.symm)

/-- Exact expectation of `z ↦ log (1 + z.1 / z.2)` under the product of independent chi-squared
distributions: `E[log (1 + U / V)] = ψ((α + k) / 2) - ψ(α / 2)`. -/
theorem integral_log_one_add_div_chiSquared {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    ∫ z : ℝ × ℝ, Real.log (1 + z.1 / z.2)
      ∂((TauCeti.Probability.chiSquaredMeasure k).prod
        (TauCeti.Probability.chiSquaredMeasure α)) =
      Real.digamma ((α + k) / 2) - Real.digamma (α / 2) := by
  have hφ : Measurable (fun z : ℝ × ℝ ↦ z.2 / (z.2 + z.1)) :=
    measurable_snd.div (measurable_snd.add measurable_fst)
  rw [integral_congr_ae (ae_log_one_add_div_eq_neg_log_chiSquared hk hα), integral_neg,
    ← integral_map hφ.aemeasurable Real.measurable_log.aestronglyMeasurable,
    map_div_add_swap_chiSquared hk hα,
    integral_log_betaMeasure (by positivity) (by positivity)]
  have hsum : α / 2 + k / 2 = (α + k) / 2 := by ring
  rw [hsum]
  ring

private lemma map_sq_prod_id_gaussian_chiSquared {α : ℝ} (hα : 0 < α) :
    ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)).map
      (Prod.map (fun x : ℝ ↦ x ^ 2) id) =
      (TauCeti.Probability.chiSquaredMeasure 1).prod
        (TauCeti.Probability.chiSquaredMeasure α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hα.le
  have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  rw [← Measure.map_prod_map (gaussianReal 0 1) (TauCeti.Probability.chiSquaredMeasure α)
      hsq measurable_id,
    TauCeti.Probability.gaussianReal_map_sq, Measure.map_id]

private lemma ae_log_studentT_repr_eq {α : ℝ} (hα : 0 < α) :
    ∀ᵐ z : ℝ × ℝ ∂((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)),
      Real.log (1 + (z.1 / √(z.2 / α)) ^ 2 / α) = Real.log (1 + z.1 ^ 2 / z.2) := by
  have hz2 : ∀ᵐ z : ℝ × ℝ ∂((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)),
      0 < z.2 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_chiSquaredMeasure hα)
  filter_upwards [hz2] with z h2
  have hsq : √(z.2 / α) ^ 2 = z.2 / α := Real.sq_sqrt (by positivity)
  congr 2
  rw [div_pow, hsq]
  field_simp [hα.ne', h2.ne']

/-- Integrability of `t ↦ log (1 + t ^ 2 / α)` under the univariate Student-$t$ distribution
with `α > 0` degrees of freedom. -/
theorem integrable_log_one_add_sq_div_studentT {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ Real.log (1 + t ^ 2 / α)) (TauCeti.Probability.studentTMeasure α) := by
  have h1 := integrable_log_one_add_div_chiSquared zero_lt_one hα
  rw [← map_sq_prod_id_gaussian_chiSquared hα] at h1
  have hmap1 : Measurable (Prod.map (fun x : ℝ ↦ x ^ 2) (id : ℝ → ℝ)) :=
    (measurable_id.pow_const 2).prodMap measurable_id
  have h2 : Integrable (fun z : ℝ × ℝ ↦ Real.log (1 + z.1 ^ 2 / z.2))
      ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)) :=
    h1.comp_measurable hmap1
  have h3 : Integrable (fun z : ℝ × ℝ ↦ Real.log (1 + (z.1 / √(z.2 / α)) ^ 2 / α))
      ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)) :=
    h2.congr ((ae_log_studentT_repr_eq hα).mono fun _ h ↦ h.symm)
  have hψ : Measurable (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / α)) :=
    measurable_fst.div ((measurable_snd.div_const α).sqrt)
  have hlog : AEStronglyMeasurable (fun t : ℝ ↦ Real.log (1 + t ^ 2 / α))
      (((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)).map
        (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / α))) :=
    (Real.measurable_log.comp
      (measurable_const.add ((measurable_id.pow_const 2).div_const α))).aestronglyMeasurable
  rw [← TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hα]
  exact (integrable_map_measure hlog hψ.aemeasurable).mpr h3

/-- Exact expectation of `t ↦ log (1 + t ^ 2 / α)` under the univariate Student-$t$ distribution:
`E[log (1 + T ^ 2 / α)] = ψ((α + 1) / 2) - ψ(α / 2)`. -/
theorem integral_log_one_add_sq_div_studentT {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, Real.log (1 + t ^ 2 / α) ∂(TauCeti.Probability.studentTMeasure α) =
      Real.digamma ((α + 1) / 2) - Real.digamma (α / 2) := by
  have hψ : Measurable (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / α)) :=
    measurable_fst.div ((measurable_snd.div_const α).sqrt)
  have hlog : AEStronglyMeasurable (fun t : ℝ ↦ Real.log (1 + t ^ 2 / α))
      (((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)).map
        (fun z : ℝ × ℝ ↦ z.1 / √(z.2 / α))) :=
    (Real.measurable_log.comp
      (measurable_const.add ((measurable_id.pow_const 2).div_const α))).aestronglyMeasurable
  have hmap1 : Measurable (Prod.map (fun x : ℝ ↦ x ^ 2) (id : ℝ → ℝ)) :=
    (measurable_id.pow_const 2).prodMap measurable_id
  have hlog1 : AEStronglyMeasurable (fun w : ℝ × ℝ ↦ Real.log (1 + w.1 / w.2))
      (((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)).map
        (Prod.map (fun x : ℝ ↦ x ^ 2) id)) :=
    (Real.measurable_log.comp
      (measurable_const.add (measurable_fst.div measurable_snd))).aestronglyMeasurable
  have hstep :
      ∫ z : ℝ × ℝ, Real.log (1 + z.1 ^ 2 / z.2)
        ∂((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)) =
      ∫ w : ℝ × ℝ, Real.log (1 + w.1 / w.2)
        ∂(((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure α)).map
          (Prod.map (fun x : ℝ ↦ x ^ 2) id)) :=
    (integral_map hmap1.aemeasurable hlog1).symm
  rw [← TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hα,
    integral_map hψ.aemeasurable hlog,
    integral_congr_ae (ae_log_studentT_repr_eq hα), hstep,
    map_sq_prod_id_gaussian_chiSquared hα,
    integral_log_one_add_div_chiSquared zero_lt_one hα]

/-! ### Bivariate Student-$t$ Mutual Information -/

private noncomputable def bivCoordEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma bivCoordEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bivCoordEquiv.symm x = (x 0, x 1) :=
  rfl

private lemma volumePreserving_bivCoordEquiv_symm :
    MeasurePreserving bivCoordEquiv.symm volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

private lemma map_withDensity_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (hmap : μ.map e = ν) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← hmap, e.restrict_map, lintegral_map_equiv]
  simp

private lemma posDef_equicorr_fin_two {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (Matrix.equicorr (Fin 2) ρ).PosDef := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]
    norm_num
    exact hρ
  exact Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'

private lemma det_equicorr_fin_two (ρ : ℝ) :
    (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_equicorr]
  simp only [Fintype.card_fin]
  ring

private lemma log_bivariateTPDF_div_prod_studentTPDF {α ρ : ℝ} (hα : 0 < α)
    (hρ : ρ ∈ Set.Ioo (-1) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.log (TauCeti.Probability.multivariateTPDFReal 0 (Matrix.equicorr (Fin 2) ρ) α x /
      (TauCeti.Probability.studentTPDFReal α (x 0) *
        TauCeti.Probability.studentTPDFReal α (x 1))) =
      Real.log α + 2 * Real.log (ProbabilityTheory.beta (α / 2) (1 / 2)) -
        Real.log (2 * Real.pi) - (1 / 2) * Real.log (1 - ρ ^ 2) +
        ((α + 1) / 2) * Real.log (1 + x 0 ^ 2 / α) +
        ((α + 1) / 2) * Real.log (1 + x 1 ^ 2 / α) -
        ((α + 2) / 2) * Real.log (1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) := by
  have hR : (Matrix.equicorr (Fin 2) ρ).PosDef := posDef_equicorr_fin_two hρ
  have hdet : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := det_equicorr_fin_two ρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hαπ : 0 < α * Real.pi := mul_pos hα Real.pi_pos
  have hG1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma ((α + 2) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hq_nonneg : 0 ≤ ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ := by
    have hinv_psd : (Matrix.equicorr (Fin 2) ρ)⁻¹.PosSemidef := hR.inv.posSemidef
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hinv_psd.re_dotProduct_nonneg x.ofLp
  have hbase0 : 0 < 1 + x 0 ^ 2 / α := by positivity
  have hbase1 : 0 < 1 + x 1 ^ 2 / α := by positivity
  have hbaseq : 0 < 1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α := by positivity
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef 0 hα hR x,
    TauCeti.Probability.studentTPDFReal_of_pos hα (x 0),
    TauCeti.Probability.studentTPDFReal_of_pos hα (x 1)]
  simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, hdet]
  have hpow1 : (α * Real.pi) ^ ((2 : ℝ) / 2) = α * Real.pi := by norm_num
  have hsqrt_sq : √(α * Real.pi) ^ 2 = α * Real.pi := Real.sq_sqrt hαπ.le
  have hGamma_step : Real.Gamma ((α + 2) / 2) = (α / 2) * Real.Gamma (α / 2) := by
    have harg : (α + 2) / 2 = α / 2 + 1 := by ring
    rw [harg, Real.Gamma_add_one (by positivity)]
  have hbeta_eq : ProbabilityTheory.beta (α / 2) (1 / 2) =
      Real.Gamma (α / 2) * √Real.pi / Real.Gamma ((α + 1) / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    have harg : α / 2 + 1 / 2 = (α + 1) / 2 := by ring
    rw [harg]
  have hβ_pos : 0 < ProbabilityTheory.beta (α / 2) (1 / 2) :=
    ProbabilityTheory.beta_pos (by positivity) (by norm_num)
  have hratio :
      (Real.Gamma ((α +
        2) / 2) / (Real.Gamma (α / 2) * (α * Real.pi) ^ ((2 : ℝ) / 2) * √(1 - ρ ^ 2)) *
        (1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) ^ (-((α + 2) / 2))) /
      ((Real.Gamma ((α + 1) / 2) / (√(α * Real.pi) * Real.Gamma (α / 2)) *
          (1 + x 0 ^ 2 / α) ^ (-((α + 1) / 2))) *
        (Real.Gamma ((α + 1) / 2) / (√(α * Real.pi) * Real.Gamma (α / 2)) *
          (1 + x 1 ^ 2 / α) ^ (-((α + 1) / 2)))) =
      (α * ProbabilityTheory.beta (α / 2) (1 / 2) ^ 2 / (2 * Real.pi * √(1 - ρ ^ 2))) *
        ((1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) ^ (-((α + 2) / 2)) /
          ((1 + x 0 ^ 2 / α) ^ (-((α + 1) / 2)) * (1 + x 1 ^ 2 / α) ^ (-((α + 1) / 2)))) := by
    rw [hpow1, hGamma_step, hbeta_eq]
    have hpi_sq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc
      ((α / 2) * Real.Gamma (α / 2) / (Real.Gamma (α / 2) * (α * Real.pi) * √(1 - ρ ^ 2)) *
          (1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) ^ (-((α + 2) / 2))) /
        ((Real.Gamma ((α + 1) / 2) / (√(α * Real.pi) * Real.Gamma (α / 2)) *
            (1 + x 0 ^ 2 / α) ^ (-((α + 1) / 2))) *
          (Real.Gamma ((α + 1) / 2) / (√(α * Real.pi) * Real.Gamma (α / 2)) *
            (1 + x 1 ^ 2 / α) ^ (-((α + 1) / 2))))
        = (((α / 2) * Real.Gamma (α / 2) * (√(α * Real.pi) * Real.Gamma (α / 2)) *
              (√(α * Real.pi) * Real.Gamma (α / 2))) /
            (Real.Gamma (α / 2) * (α * Real.pi) * √(1 - ρ ^ 2) *
              Real.Gamma ((α + 1) / 2) * Real.Gamma ((α + 1) / 2))) *
          ((1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) ^ (-((α + 2) / 2)) /
            ((1 + x 0 ^ 2 / α) ^ (-((α + 1) / 2)) * (1 + x 1 ^ 2 / α) ^ (-((α + 1) / 2)))) := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]
          ring
      _ = (α * (Real.Gamma (α / 2) * √Real.pi / Real.Gamma ((α + 1) / 2)) ^ 2 /
            (2 * Real.pi * √(1 - ρ ^ 2))) *
          ((1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α) ^ (-((α + 2) / 2)) /
            ((1 + x 0 ^ 2 / α) ^ (-((α + 1) / 2)) * (1 + x 1 ^ 2 / α) ^ (-((α + 1) / 2)))) := by
          congr 1
          calc
            ((α / 2) * Real.Gamma (α / 2) * (√(α * Real.pi) * Real.Gamma (α / 2)) *
                  (√(α * Real.pi) * Real.Gamma (α / 2))) /
                (Real.Gamma (α / 2) * (α * Real.pi) * √(1 - ρ ^ 2) *
                  Real.Gamma ((α + 1) / 2) * Real.Gamma ((α + 1) / 2))
              = ((α / 2) * Real.Gamma (α / 2) ^ 3 * √(α * Real.pi) ^ 2) /
                  (Real.Gamma (α / 2) * (α * Real.pi) * √(1 - ρ ^ 2) *
                    Real.Gamma ((α + 1) / 2) ^ 2) := by ring
            _ = ((α / 2) * Real.Gamma (α / 2) ^ 3 * (α * Real.pi)) /
                  (Real.Gamma (α / 2) * (α * Real.pi) * √(1 - ρ ^ 2) *
                    Real.Gamma ((α + 1) / 2) ^ 2) := by rw [hsqrt_sq]
            _ = (α * (Real.Gamma (α / 2) ^ 2 * Real.pi)) /
                  (2 * Real.pi * √(1 - ρ ^ 2) * Real.Gamma ((α + 1) / 2) ^ 2) := by
                field_simp [hG1.ne', hG2.ne', hαπ.ne', Real.pi_pos.ne',
                  (Real.sqrt_pos.mpr h1ρ).ne']
            _ = α * (Real.Gamma (α / 2) * √Real.pi / Real.Gamma ((α + 1) / 2)) ^ 2 /
                  (2 * Real.pi * √(1 - ρ ^ 2)) := by
                rw [div_pow, mul_pow, hpi_sq]
                ring
  rw [hratio,
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hα.ne' (pow_ne_zero 2 hβ_pos.ne'),
    Real.log_pow,
    Real.log_mul (by positivity) (Real.sqrt_pos.mpr h1ρ).ne',
    Real.log_sqrt h1ρ.le,
    Real.log_div (Real.rpow_pos_of_pos hbaseq _).ne'
      (mul_pos (Real.rpow_pos_of_pos hbase0 _) (Real.rpow_pos_of_pos hbase1 _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hbase0 _).ne' (Real.rpow_pos_of_pos hbase1 _).ne',
    Real.log_rpow hbaseq, Real.log_rpow hbase0, Real.log_rpow hbase1]
  norm_num
  ring

private noncomputable def cholEquicorrFinTwo (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; ρ, √(1 - ρ ^ 2)]

private lemma cholEquicorrFinTwo_mul_transpose {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    cholEquicorrFinTwo ρ * (cholEquicorrFinTwo ρ).transpose = Matrix.equicorr (Fin 2) ρ := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cholEquicorrFinTwo, Matrix.equicorr_apply, Matrix.mul_apply, Real.mul_self_sqrt h1ρ]
  ring

private lemma inner_inv_equicorr_cholEquicorrFinTwo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1)
    (y : Fin 2 → ℝ) :
    ⟪(cholEquicorrFinTwo ρ).toEuclideanLin (WithLp.toLp 2 y),
      (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin
        ((cholEquicorrFinTwo ρ).toEuclideanLin (WithLp.toLp 2 y))⟫ =
      ∑ i : Fin 2, y i ^ 2 := by
  have h1 : 1 - ρ ≠ 0 := by linarith [hρ.2]
  have h2 : 1 + ((Fintype.card (Fin 2) : ℝ) - 1) * ρ ≠ 0 := by
    rw [Fintype.card_fin]
    norm_num
    linarith [hρ.1]
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have hsqrt : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  rw [Matrix.inv_equicorr h1 h2]
  simp only [Fintype.card_fin, Nat.cast_ofNat, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, cholEquicorrFinTwo, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  have hdenom : (1 - ρ) * (1 + ρ) = 1 - ρ ^ 2 := by ring
  rw [hdenom]
  field_simp [h1, h1ρ]
  linear_combination (1 - ρ) * y 1 ^ 2 * hsqrt

private lemma map_inner_inv_equicorr_multivariateGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)).map
      (fun g : EuclideanSpace ℝ (Fin 2) ↦
        ⟪g, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin g⟫) =
      TauCeti.Probability.chiSquaredMeasure 2 := by
  have hchol := cholEquicorrFinTwo_mul_transpose hρ
  have hmapL :
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (cholEquicorrFinTwo ρ).toEuclideanLin =
        multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ) := by
    simpa [hchol] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one) (cholEquicorrFinTwo ρ) 0
  have hquad_cont : Continuous (fun g : EuclideanSpace ℝ (Fin 2) ↦
      ⟪g, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin g⟫) :=
    continuous_id.inner (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  have hL_cont : Continuous ((cholEquicorrFinTwo ρ).toEuclideanLin :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    (cholEquicorrFinTwo ρ).toEuclideanLin.continuous_of_finiteDimensional
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  rw [← hmapL, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hquad_cont.measurable hL_cont.measurable,
    Measure.map_map (hquad_cont.comp hL_cont).measurable htoLp_meas]
  have hcomp : ((fun g : EuclideanSpace ℝ (Fin 2) ↦
        ⟪g, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin g⟫) ∘
      ((cholEquicorrFinTwo ρ).toEuclideanLin ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → _))) =
      fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 := by
    ext y
    exact inner_inv_equicorr_cholEquicorrFinTwo hρ y
  rw [Function.comp_assoc, hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) 1

private lemma integrable_and_integral_log_one_add_inner_inv_equicorr {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.log (1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α))
      (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α) ∧
    ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.log (1 + ⟪x, (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin x⟫ / α)
      ∂(TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α) =
      2 / α := by
  set R := Matrix.equicorr (Fin 2) ρ
  have hR_psd : R.PosSemidef := (posDef_equicorr_fin_two hρ).posSemidef
  have hquad_meas : Measurable (fun g : EuclideanSpace ℝ (Fin 2) ↦
      ⟪g, R⁻¹.toEuclideanLin g⟫) :=
    (continuous_id.inner R⁻¹.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hprod_map :
      ((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)).map
        (Prod.map (fun g : EuclideanSpace ℝ (Fin 2) ↦ ⟪g, R⁻¹.toEuclideanLin g⟫) id) =
        (TauCeti.Probability.chiSquaredMeasure 2).prod
          (TauCeti.Probability.chiSquaredMeasure α) := by
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure α) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hα.le
    rw [← Measure.map_prod_map (multivariateGaussian 0 R) (TauCeti.Probability.chiSquaredMeasure α)
        hquad_meas measurable_id,
      map_inner_inv_equicorr_multivariateGaussian hρ, Measure.map_id]
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) × ℝ
      ∂((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)),
      Real.log (1 + ⟪0 + √(α / z.2) • z.1, R⁻¹.toEuclideanLin (0 + √(α / z.2) • z.1)⟫ / α) =
        Real.log (1 + ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ / z.2) := by
    have hz2 : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) × ℝ
        ∂((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)), 0 < z.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (TauCeti.Probability.ae_pos_chiSquaredMeasure hα)
    filter_upwards [hz2] with z h2
    have hsq : √(α / z.2) ^ 2 = α / z.2 := Real.sq_sqrt (by positivity)
    congr 2
    simp only [zero_add, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hmul : √(α / z.2) * (√(α / z.2) * ⟪z.1, R⁻¹.toEuclideanLin z.1⟫) =
        (α / z.2) * ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ := by
      calc
        √(α / z.2) * (√(α / z.2) * ⟪z.1, R⁻¹.toEuclideanLin z.1⟫)
          = √(α / z.2) ^ 2 * ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ := by ring
        _ = (α / z.2) * ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ := by rw [hsq]
    rw [hmul]
    field_simp [hα.ne', h2.ne']
  have h1 := integrable_log_one_add_div_chiSquared zero_lt_two hα
  rw [← hprod_map] at h1
  have hmap_prod : Measurable
      (Prod.map (fun g : EuclideanSpace ℝ (Fin 2) ↦ ⟪g, R⁻¹.toEuclideanLin g⟫) (id : ℝ → ℝ)) :=
    hquad_meas.prodMap measurable_id
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.log (1 + ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ / z.2))
      ((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)) :=
    h1.comp_measurable hmap_prod
  have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.log (1 + ⟪0 + √(α / z.2) • z.1, R⁻¹.toEuclideanLin (0 + √(α / z.2) • z.1)⟫ / α))
      ((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)) :=
    h2.congr (hae.mono fun _ h ↦ h.symm)
  have hψ : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (0 : EuclideanSpace ℝ (Fin 2)) + √(α / z.2) • z.1) :=
    measurable_const.add (((measurable_const.div measurable_snd).sqrt).smul measurable_fst)
  have hlog_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (1 + ⟪x, R⁻¹.toEuclideanLin x⟫ / α)) :=
    Real.measurable_log.comp (measurable_const.add (hquad_meas.div_const α))
  have hlog_prod : AEStronglyMeasurable (fun w : ℝ × ℝ ↦ Real.log (1 + w.1 / w.2))
      (((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)).map
        (Prod.map (fun g : EuclideanSpace ℝ (Fin 2) ↦ ⟪g, R⁻¹.toEuclideanLin g⟫) id)) :=
    (Real.measurable_log.comp
      (measurable_const.add (measurable_fst.div measurable_snd))).aestronglyMeasurable
  have hstep :
      ∫ z : EuclideanSpace ℝ (Fin 2) × ℝ,
        Real.log (1 + ⟪z.1, R⁻¹.toEuclideanLin z.1⟫ / z.2)
          ∂((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)) =
      ∫ w : ℝ × ℝ, Real.log (1 + w.1 / w.2)
        ∂(((multivariateGaussian 0 R).prod (TauCeti.Probability.chiSquaredMeasure α)).map
          (Prod.map (fun g : EuclideanSpace ℝ (Fin 2) ↦ ⟪g, R⁻¹.toEuclideanLin g⟫) id)) :=
    (integral_map hmap_prod.aemeasurable hlog_prod).symm
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.multivariateTMeasure_of_posSemidef 0 hα hR_psd]
    exact (integrable_map_measure hlog_meas.aestronglyMeasurable hψ.aemeasurable).mpr h3
  · rw [TauCeti.Probability.multivariateTMeasure_of_posSemidef 0 hα hR_psd,
      integral_map hψ.aemeasurable hlog_meas.aestronglyMeasurable,
      integral_congr_ae hae, hstep, hprod_map,
      integral_log_one_add_div_chiSquared zero_lt_two hα]
    have hdig : Real.digamma ((α + 2) / 2) = Real.digamma (α / 2) + 2 / α := by
      have harg : (α + 2) / 2 = α / 2 + 1 := by ring
      rw [harg, Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
      field_simp [hα.ne']
    linarith

private lemma map_bivariateTMeasure_eq_withDensity {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        bivCoordEquiv.symm =
      volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateTPDFReal 0 (Matrix.equicorr (Fin 2) ρ) α
          (bivCoordEquiv p))) := by
  have hR : (Matrix.equicorr (Fin 2) ρ).PosDef := posDef_equicorr_fin_two hρ
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hα hR,
    map_withDensity_measurableEquiv bivCoordEquiv.symm
      volumePreserving_bivCoordEquiv_symm.map_eq]
  congr 1
  ext p
  simp [TauCeti.Probability.multivariateTPDF_eq_ofReal]

private lemma map_eval_bivariateTMeasure {α ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) (i : Fin 2) :
    (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
      TauCeti.Probability.studentTMeasure α := by
  have hR_psd : (Matrix.equicorr (Fin 2) ρ).PosSemidef := (posDef_equicorr_fin_two hρ).posSemidef
  rw [TauCeti.Probability.map_eval_multivariateTMeasure 0 hR_psd α i]
  simp [Matrix.equicorr_apply]

private lemma fst_map_bivariateTMeasure {α ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    ((TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        bivCoordEquiv.symm).fst =
      TauCeti.Probability.studentTMeasure α := by
  have hcomp : Prod.fst ∘ bivCoordEquiv.symm = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := rfl
  rw [Measure.fst, Measure.map_map measurable_fst bivCoordEquiv.symm.measurable, hcomp]
  exact map_eval_bivariateTMeasure hρ 0

private lemma snd_map_bivariateTMeasure {α ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) :
    ((TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        bivCoordEquiv.symm).snd =
      TauCeti.Probability.studentTMeasure α := by
  have hcomp : Prod.snd ∘ bivCoordEquiv.symm = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := rfl
  rw [Measure.snd, Measure.map_map measurable_snd bivCoordEquiv.symm.measurable, hcomp]
  exact map_eval_bivariateTMeasure hρ 1

private lemma prod_marginals_map_bivariateTMeasure_eq_withDensity {α ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1) 1) :
    let Q := (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
      bivCoordEquiv.symm
    Q.fst.prod Q.snd =
      volume.withDensity (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (TauCeti.Probability.studentTPDFReal α p.1 *
          TauCeti.Probability.studentTPDFReal α p.2)) := by
  dsimp only
  rw [fst_map_bivariateTMeasure hρ, snd_map_bivariateTMeasure hρ,
    TauCeti.Probability.studentTMeasure_def,
    MeasureTheory.prod_withDensity (TauCeti.Probability.measurable_studentTPDF α)
      (TauCeti.Probability.measurable_studentTPDF α)]
  congr 1
  ext p
  simp [TauCeti.Probability.studentTPDF_eq_ofReal,
    ENNReal.ofReal_mul (TauCeti.Probability.studentTPDFReal_nonneg α p.1)]

private lemma integrable_and_integral_log_one_add_coord_sq_div_bivariateT {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Ioo (-1) 1) (i : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + x i ^ 2 / α))
      (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α) ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.log (1 + x i ^ 2 / α)
      ∂(TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α) =
      Real.digamma ((α + 1) / 2) - Real.digamma (α / 2) := by
  have heval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hm := map_eval_bivariateTMeasure (α := α) hρ i
  have hint := integrable_log_one_add_sq_div_studentT hα
  rw [← hm] at hint
  have hlog : AEStronglyMeasurable (fun t : ℝ ↦ Real.log (1 + t ^ 2 / α))
      ((TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        fun x ↦ x i) :=
    (Real.measurable_log.comp
      (measurable_const.add ((measurable_id.pow_const 2).div_const α))).aestronglyMeasurable
  refine ⟨hint.comp_measurable heval, ?_⟩
  rw [← integral_map heval.aemeasurable hlog, hm, integral_log_one_add_sq_div_studentT hα]

private lemma integrable_and_integral_bivariateT_llr {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    let f : ℝ × ℝ → ℝ := fun p ↦
      TauCeti.Probability.multivariateTPDFReal 0 (Matrix.equicorr (Fin 2) ρ) α (bivCoordEquiv p)
    let g : ℝ × ℝ → ℝ := fun p ↦
      TauCeti.Probability.studentTPDFReal α p.1 * TauCeti.Probability.studentTPDFReal α p.2
    Integrable (fun p ↦ f p * Real.log (f p / g p)) volume ∧
      ∫ p, f p * Real.log (f p / g p) ∂volume = studentTMutualInfo α ρ := by
  intro f g
  set R := Matrix.equicorr (Fin 2) ρ
  set P₀ := TauCeti.Probability.multivariateTMeasure 0 R α
  have hR_psd : R.PosSemidef := (posDef_equicorr_fin_two hρ).posSemidef
  have : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 hα hR_psd
  have hf_meas : Measurable f :=
    (TauCeti.Probability.measurable_multivariateTPDFReal 0 R α).comp bivCoordEquiv.measurable
  have hf0 : ∀ p, 0 ≤ f p := fun p ↦
    TauCeti.Probability.multivariateTPDFReal_nonneg 0 R α (bivCoordEquiv p)
  have hQ_eq := map_bivariateTMeasure_eq_withDensity hα hρ
  have h_t0 := integrable_and_integral_log_one_add_coord_sq_div_bivariateT hα hρ 0
  have h_t1 := integrable_and_integral_log_one_add_coord_sq_div_bivariateT hα hρ 1
  have h_tq := integrable_and_integral_log_one_add_inner_inv_equicorr hα hρ
  set c₀ := Real.log α + 2 * Real.log (ProbabilityTheory.beta (α / 2) (1 / 2)) -
    Real.log (2 * Real.pi) - (1 / 2) * Real.log (1 - ρ ^ 2)
  have h_x_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (f (bivCoordEquiv.symm x) / g (bivCoordEquiv.symm x))) =
      fun x ↦ c₀ + ((α + 1) / 2) * Real.log (1 + x 0 ^ 2 / α) +
        ((α + 1) / 2) * Real.log (1 + x 1 ^ 2 / α) -
        ((α + 2) / 2) * Real.log (1 + ⟪x, R⁻¹.toEuclideanLin x⟫ / α) := by
    ext x
    dsimp only [f, g, R]
    rw [bivCoordEquiv.apply_symm_apply, bivCoordEquiv_symm_apply,
      log_bivariateTPDF_div_prod_studentTPDF hα hρ x]
  have h_c0_t0_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      c₀ + ((α + 1) / 2) * Real.log (1 + x 0 ^ 2 / α)) P₀ :=
    (integrable_const c₀).add (h_t0.1.const_mul ((α + 1) / 2))
  have h_lhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      c₀ + ((α + 1) / 2) * Real.log (1 + x 0 ^ 2 / α) +
        ((α + 1) / 2) * Real.log (1 + x 1 ^ 2 / α)) P₀ :=
    h_c0_t0_int.add (h_t1.1.const_mul ((α + 1) / 2))
  have h_x_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (f (bivCoordEquiv.symm x) / g (bivCoordEquiv.symm x))) P₀ := by
    rw [h_x_eq]
    exact h_lhs_int.sub (h_tq.1.const_mul ((α + 2) / 2))
  have hg_meas : Measurable g :=
    ((TauCeti.Probability.measurable_studentTPDFReal α).comp measurable_fst).mul
      ((TauCeti.Probability.measurable_studentTPDFReal α).comp measurable_snd)
  have hllr_meas : Measurable (fun p : ℝ × ℝ ↦ Real.log (f p / g p)) :=
    Real.measurable_log.comp (hf_meas.div hg_meas)
  have h_p_int :
      Integrable (fun p : ℝ × ℝ ↦ Real.log (f p / g p)) (P₀.map bivCoordEquiv.symm) :=
    (integrable_map_measure hllr_meas.aestronglyMeasurable
      bivCoordEquiv.symm.measurable.aemeasurable).mpr h_x_int
  have h_vol_int : Integrable (fun p : ℝ × ℝ ↦ f p * Real.log (f p / g p)) volume := by
    rw [hQ_eq, integrable_withDensity_iff_integrable_smul' hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_p_int
    exact h_p_int.congr (ae_of_all _ fun p ↦ by simp [ENNReal.toReal_ofReal (hf0 p)])
  refine ⟨h_vol_int, ?_⟩
  have h_int_eq1 : ∫ p, f p * Real.log (f p / g p) ∂volume =
      ∫ p, Real.log (f p / g p) ∂(P₀.map bivCoordEquiv.symm) := by
    rw [hQ_eq, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [ENNReal.toReal_ofReal (hf0 p)])
  rw [h_int_eq1,
    integral_map bivCoordEquiv.symm.measurable.aemeasurable hllr_meas.aestronglyMeasurable,
    h_x_eq,
    integral_sub h_lhs_int (h_tq.1.const_mul ((α + 2) / 2)),
    integral_add h_c0_t0_int (h_t1.1.const_mul ((α + 1) / 2)),
    integral_add (integrable_const c₀) (h_t0.1.const_mul ((α + 1) / 2)),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    h_t0.2, h_t1.2, h_tq.2, studentTMutualInfo_def, studentTMutualInfoExcess_def]
  dsimp only [c₀]
  field_simp [hα.ne']
  ring

private lemma mutualInfoRV_bivariateStudentT_reduce {α σ₁ σ₂ ρ : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : ρ ∈ Set.Ioo (-1) 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (fun x ↦ x 1)
      (TauCeti.Probability.multivariateTMeasure μ
        (Matrix.diagonal ![σ₁, σ₂] * Matrix.equicorr (Fin 2) ρ * Matrix.diagonal ![σ₁, σ₂]) α) =
      mutualInfo ((TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
        bivCoordEquiv.symm) := by
  set R := Matrix.equicorr (Fin 2) ρ
  set D := Matrix.diagonal ![σ₁, σ₂]
  have hR_psd : R.PosSemidef := (posDef_equicorr_fin_two hρ).posSemidef
  have : IsProbabilityMeasure (TauCeti.Probability.multivariateTMeasure 0 R α) :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 hα hR_psd
  have hmap :
      (TauCeti.Probability.multivariateTMeasure 0 R α).map (fun x ↦ D.toEuclideanLin x + μ) =
        TauCeti.Probability.multivariateTMeasure μ (D * R * D) α := by
    have hD_tr : D.transpose = D := Matrix.diagonal_transpose ![σ₁, σ₂]
    simpa [hD_tr] using TauCeti.Probability.map_affine_multivariateTMeasure 0 hR_psd α D μ
  let e₁ : ℝ ≃ᵐ ℝ :=
    (Homeomorph.mulLeft₀ σ₁ hσ₁.ne').toMeasurableEquiv.trans
      (Homeomorph.addRight (μ 0)).toMeasurableEquiv
  let e₂ : ℝ ≃ᵐ ℝ :=
    (Homeomorph.mulLeft₀ σ₂ hσ₂.ne').toMeasurableEquiv.trans
      (Homeomorph.addRight (μ 1)).toMeasurableEquiv
  have h_eval0 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h_eval1 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have h_aff_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ D.toEuclideanLin x + μ) :=
    (D.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  rw [← hmap, mutualInfoRV_def, Measure.map_map (h_eval0.prodMk h_eval1) h_aff_meas]
  have hcomp :
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ fun x ↦ D.toEuclideanLin x + μ) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((e₁ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x,
            (e₂ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x) := by
    ext x <;>
      simp [e₁, e₂, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
  rw [hcomp, ← mutualInfoRV_def,
    mutualInfoRV_comp_measurableEquiv h_eval0.aemeasurable h_eval1.aemeasurable e₁ e₂,
    mutualInfoRV_def]
  rfl

private lemma klDiv_bivariateT_marginals {α ρ : ℝ}
    (hα : 0 < α) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    let Q := (TauCeti.Probability.multivariateTMeasure 0 (Matrix.equicorr (Fin 2) ρ) α).map
      bivCoordEquiv.symm
    klDiv Q (Q.fst.prod Q.snd) ≠ ⊤ ∧
      (klDiv Q (Q.fst.prod Q.snd)).toReal = studentTMutualInfo α ρ := by
  dsimp only
  set R := Matrix.equicorr (Fin 2) ρ
  set P₀ := TauCeti.Probability.multivariateTMeasure 0 R α
  have hR_psd : R.PosSemidef := (posDef_equicorr_fin_two hρ).posSemidef
  have : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 hα hR_psd
  have hQ_eq := map_bivariateTMeasure_eq_withDensity hα hρ
  have hprod_eq := prod_marginals_map_bivariateTMeasure_eq_withDensity (α := α) hρ
  have : IsProbabilityMeasure (volume.withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateTPDFReal 0 R α (bivCoordEquiv p)))) := by
    rw [← hQ_eq]; infer_instance
  have : IsProbabilityMeasure (volume.withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (TauCeti.Probability.studentTPDFReal α p.1 *
        TauCeti.Probability.studentTPDFReal α p.2))) := by
    rw [← hprod_eq]; infer_instance
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦
      TauCeti.Probability.multivariateTPDFReal 0 R α (bivCoordEquiv p)) :=
    (TauCeti.Probability.measurable_multivariateTPDFReal 0 R α).comp bivCoordEquiv.measurable
  have hg_meas : Measurable (fun p : ℝ × ℝ ↦
      TauCeti.Probability.studentTPDFReal α p.1 * TauCeti.Probability.studentTPDFReal α p.2) :=
    ((TauCeti.Probability.measurable_studentTPDFReal α).comp measurable_fst).mul
      ((TauCeti.Probability.measurable_studentTPDFReal α).comp measurable_snd)
  have hf0 : ∀ p : ℝ × ℝ,
      0 ≤ TauCeti.Probability.multivariateTPDFReal 0 R α (bivCoordEquiv p) := fun p ↦
    TauCeti.Probability.multivariateTPDFReal_nonneg 0 R α (bivCoordEquiv p)
  have hg_pos : ∀ p : ℝ × ℝ,
      0 < TauCeti.Probability.studentTPDFReal α p.1 *
        TauCeti.Probability.studentTPDFReal α p.2 := fun p ↦
    mul_pos (TauCeti.Probability.studentTPDFReal_pos hα p.1)
      (TauCeti.Probability.studentTPDFReal_pos hα p.2)
  have hllr := integrable_and_integral_bivariateT_llr hα hρ
  rw [hprod_eq, hQ_eq]
  refine ⟨klDiv_withDensity_ne_top hf_meas hg_meas hf0 hg_pos hllr.1, ?_⟩
  rw [toReal_klDiv_withDensity_eq_densityKLDiv hf_meas hg_meas hf0 hg_pos hllr.1,
    densityKLDiv_def, hllr.2]

/-- Finiteness of mutual information between the two coordinates of any non-degenerate
bivariate Student-$t$ vector. -/
theorem mutualInfoRV_bivariateStudentT_ne_top {α σ₁ σ₂ ρ : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : ρ ∈ Set.Ioo (-1) 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (fun x ↦ x 1)
      (TauCeti.Probability.multivariateTMeasure μ
        (Matrix.diagonal ![σ₁, σ₂] * Matrix.equicorr (Fin 2) ρ * Matrix.diagonal ![σ₁, σ₂]) α) ≠
      ⊤ := by
  rw [mutualInfoRV_bivariateStudentT_reduce hα hσ₁ hσ₂ hρ μ, mutualInfo_def]
  exact (klDiv_bivariateT_marginals hα hρ).1

/-- Exact mutual information between the two coordinates of a non-degenerate bivariate
Student-$t$ vector with degrees of freedom `α > 0`, location `μ`, marginal scales `σ₁, σ₂ > 0`,
and correlation `ρ ∈ (-1, 1)`. -/
theorem toReal_mutualInfoRV_bivariateStudentT {α σ₁ σ₂ ρ : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : ρ ∈ Set.Ioo (-1) 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (mutualInfoRV (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (fun x ↦ x 1)
      (TauCeti.Probability.multivariateTMeasure μ
        (Matrix.diagonal ![σ₁, σ₂] * Matrix.equicorr (Fin 2) ρ * Matrix.diagonal ![σ₁, σ₂])
        α)).toReal =
      studentTMutualInfo α ρ := by
  rw [mutualInfoRV_bivariateStudentT_reduce hα hσ₁ hσ₂ hρ μ, mutualInfo_def]
  exact (klDiv_bivariateT_marginals hα hρ).2

/-! ### Exact Evaluations and Positivity at `α = 2` and `α = 1` -/

private lemma digamma_one_half_sub_digamma_one :
    Real.digamma (1 / 2) - Real.digamma 1 = -2 * Real.log 2 := by
  have hd_lhs : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) x +
      (Real.log ∘ Real.Gamma) (x + 1 / 2))
      (Real.digamma (1 / 2) + Real.digamma 1) (1 / 2) := by
    have h1 := Real.hasDerivAt_log_Gamma (x := 1 / 2)
      (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (x + 1 / 2))
        (Real.digamma 1) (1 / 2) := by
      have h2' : HasDerivAt ((Real.log ∘ Real.Gamma) ∘ fun x : ℝ ↦ x + 1 / 2)
          (Real.digamma ((1 / 2 : ℝ) + 1 / 2) * 1) (1 / 2) :=
        HasDerivAt.comp (1 / 2 : ℝ)
          (Real.hasDerivAt_log_Gamma (x := (1 / 2 : ℝ) + 1 / 2)
            (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]))
          ((hasDerivAt_id' (1 / 2 : ℝ)).add_const (1 / 2))
      have h2'' : Real.digamma ((1 / 2 : ℝ) + 1 / 2) * 1 = Real.digamma 1 := by norm_num
      rw [h2''] at h2'
      exact h2'
    exact h1.add h2
  have hd_rhs : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (2 * x) +
      Real.log √Real.pi + (1 - 2 * x) * Real.log 2)
      (Real.digamma 1 * 2 + 0 + (-2) * Real.log 2) (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (2 * x))
        (Real.digamma 1 * 2) (1 / 2) := by
      have h1' := (Real.hasDerivAt_log_Gamma (x := 2 * (1 / 2 : ℝ))
        (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).comp (1 / 2 : ℝ)
        ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2)
      have h1'' : Real.digamma (2 * (1 / 2 : ℝ)) * (2 * 1) = Real.digamma 1 * 2 := by norm_num
      rw [h1''] at h1'
      exact h1'
    have h3 : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) * Real.log 2) ((-2) * Real.log 2) (1 / 2) := by
      simpa using (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1).mul_const (Real.log 2)
    exact (h1.add (hasDerivAt_const (1 / 2 : ℝ) (Real.log √Real.pi))).add h3
  have hev : (fun x : ℝ ↦ (Real.log ∘ Real.Gamma) x + (Real.log ∘ Real.Gamma) (x + 1 / 2))
      =ᶠ[nhds (1 / 2)]
      fun x : ℝ ↦ (Real.log ∘ Real.Gamma) (2 * x) + Real.log √Real.pi +
        (1 - 2 * x) * Real.log 2 := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hdup := Real.Gamma_mul_Gamma_add_half x
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
    have hGxh : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hG2x : 0 < Real.Gamma (2 * x) := Real.Gamma_pos_of_pos (by positivity)
    simp only [Function.comp_apply]
    rw [← Real.log_mul hGx.ne' hGxh.ne', hdup,
      Real.log_mul (mul_pos hG2x (Real.rpow_pos_of_pos zero_lt_two _)).ne'
        (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_mul hG2x.ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
      Real.log_rpow zero_lt_two]
    ring
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

/-- Closed-form excess mutual information at `α = 2` degrees of freedom:
`studentTMutualInfoExcess 2 = 4 - 4 * log 2 - log π`. -/
theorem studentTMutualInfoExcess_two_eq :
    studentTMutualInfoExcess 2 = 4 - 4 * Real.log 2 - Real.log Real.pi := by
  rw [studentTMutualInfoExcess_def]
  have hbeta : ProbabilityTheory.beta (2 / 2) (1 / 2) = 2 := by
    rw [ProbabilityTheory.beta]
    have harg : (2 : ℝ) / 2 + 1 / 2 = 1 / 2 + 1 := by ring
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [harg, h1, Real.Gamma_one, Real.Gamma_add_one (by norm_num)]
    have hGh : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hGh]
  have hdig : Real.digamma ((2 + 1) / 2) - Real.digamma (2 / 2) = 2 - 2 * Real.log 2 := by
    have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by ring
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [harg, h1, Real.digamma_apply_add_one (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])]
    have hsub := digamma_one_half_sub_digamma_one
    linarith
  rw [hbeta, hdig, Real.log_mul (by norm_num) Real.pi_pos.ne']
  ring

/-- Strict positivity of the excess mutual information at `α = 2` degrees of freedom. -/
theorem studentTMutualInfoExcess_two_pos : 0 < studentTMutualInfoExcess 2 := by
  rw [studentTMutualInfoExcess_two_eq]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have h16pi : 16 * Real.pi < Real.exp 4 := by
    have hpow : (2.7182818283 : ℝ) ^ 4 < Real.exp 4 := by
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      gcongr
    nlinarith
  have hlog : Real.log (16 * Real.pi) < 4 := by
    calc
      Real.log (16 * Real.pi) < Real.log (Real.exp 4) := Real.log_lt_log (by positivity) h16pi
      _ = 4 := Real.log_exp 4
  have hlog_eq : Real.log (16 * Real.pi) = 4 * Real.log 2 + Real.log Real.pi := by
    have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', h16, Real.log_pow]
    norm_num
  linarith

/-- Closed-form excess mutual information at `α = 1` degree of freedom (bivariate Cauchy):
`studentTMutualInfoExcess 1 = 3 * log 2 + log π - 3`. -/
theorem studentTMutualInfoExcess_one_eq :
    studentTMutualInfoExcess 1 = 3 * Real.log 2 + Real.log Real.pi - 3 := by
  rw [studentTMutualInfoExcess_def]
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta]
    have harg : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    rw [harg, Real.Gamma_one, Real.Gamma_one_half_eq, div_one, Real.mul_self_sqrt Real.pi_pos.le]
  have hdig : Real.digamma ((1 + 1) / 2) - Real.digamma (1 / 2) = 2 * Real.log 2 := by
    have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [h1]
    linarith [digamma_one_half_sub_digamma_one]
  rw [hbeta, hdig, Real.log_one, Real.log_mul (by norm_num) Real.pi_pos.ne']
  ring

/-- Strict positivity of the excess mutual information at `α = 1` degree of freedom. -/
theorem studentTMutualInfoExcess_one_pos : 0 < studentTMutualInfoExcess 1 := by
  rw [studentTMutualInfoExcess_one_eq]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp3 : Real.exp 3 < 8 * Real.pi := by
    have hpow : Real.exp 3 < (2.7182818286 : ℝ) ^ 3 := by
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      gcongr
    nlinarith
  have hlog : 3 < Real.log (8 * Real.pi) := by
    calc
      (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log (8 * Real.pi) := Real.log_lt_log (Real.exp_pos 3) hexp3
  have hlog_eq : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne', h8, Real.log_pow]
    norm_num
  linarith

end InformationTheory
