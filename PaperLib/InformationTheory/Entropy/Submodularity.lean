module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Mathlib.Probability.Independence.Basic

import PaperLib.InformationTheory.Renyi.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Convolution Monotonicity and Submodularity of Differential Entropy

Convolution monotonicity and Madiman's differential entropy submodularity inequality for Shannon
differential entropy (`shannonDiffEntropy`) on finite-dimensional real inner product spaces `E`,
proved under standard Lean axioms.

## Main declarations

- `shannonDiffEntropy_congr_ae`: a.e. invariance of `shannonDiffEntropy`.
- `densityConv_comm`, `densityConv_assoc_ae`: commutativity and a.e. associativity of Euclidean
  density convolution `densityConv`.
- `densityConv_isotropicGaussianPDF`: exact convolution law
  `densityConv (isotropicGaussianPDF σ₁) (isotropicGaussianPDF σ₂) =`
  `isotropicGaussianPDF (σ₁ + σ₂)`.
- `shannonDiffEntropy_le_convMeasure`: convolution monotonicity
  `shannonDiffEntropy f ≤ shannonDiffEntropy (fun x ↦ ∫ y, f (x - y) ∂ν)` for a probability
  density `f` and probability measure `ν`.
- `shannonDiffEntropy_le_densityConv_right`, `shannonDiffEntropy_le_densityConv_left`: density
  convolution monotonicity `shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g)` and
  `shannonDiffEntropy g ≤ shannonDiffEntropy (densityConv f g)`.
- `shannonDiffEntropy_submodularity`: Madiman's differential entropy submodularity inequality
  `shannonDiffEntropy (densityConv (densityConv p₁ p₂) p₃) + shannonDiffEntropy p₁ ≤`
  `shannonDiffEntropy (densityConv p₁ p₂) + shannonDiffEntropy (densityConv p₁ p₃)`.
- `integrable_mul_log_of_gaussianBound`, `densityConv_gaussianBound`,
  `shannonDiffEntropy_submodularity_of_gaussianBound`: automatic entropy integrability and
  submodularity for probability densities dominated by a Gaussian envelope
  `C * exp (-ε * ‖x‖^2)`.
- `shannonDiffEntropy_submodularity_iIndepFun`,
  `shannonDiffEntropy_submodularity_iIndepFun_of_gaussianBound`: formulations for three mutually
  independent `E`-valued random variables `X₁, X₂, X₃` whose laws have Lebesgue probability
  densities.
- `shannonDiffEntropy_submodularity_isotropicGaussianPDF_lt`: strict-inequality witness for
  three isotropic Gaussian densities in positive dimension.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace InformationTheory

section BasicAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Almost-everywhere equal densities have equal Shannon differential entropy. -/
theorem shannonDiffEntropy_congr_ae {f g : E → ℝ} (h : f =ᵐ[volume] g) :
    shannonDiffEntropy f = shannonDiffEntropy g := by
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
  congr 1
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Commutativity of Euclidean density convolution: `densityConv f g = densityConv g f`. -/
theorem densityConv_comm (f g : E → ℝ) : densityConv f g = densityConv g f := by
  funext x
  rw [densityConv_apply, densityConv_apply,
    ← integral_sub_left_eq_self (fun y : E ↦ f y * g (x - y)) volume x]
  congr 1; funext y; rw [sub_sub_cancel, mul_comm]

/-- Almost-everywhere associativity of Euclidean density convolution for probability densities. -/
theorem densityConv_assoc_ae {f g h : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g) (hh : IsProbabilityDensity h) :
    densityConv (densityConv f g) h =ᵐ[volume] densityConv f (densityConv g h) := by
  have hL : ∀ (a b c : ℝ),
      ContinuousLinearMap.lsmul ℝ ℝ (ContinuousLinearMap.lsmul ℝ ℝ a b) c =
        ContinuousLinearMap.lsmul ℝ ℝ a (ContinuousLinearMap.lsmul ℝ ℝ b c) := fun a b c ↦ by
    simp [mul_assoc]
  have hfg := hf.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
    hg.integrable
  have hgk_norm : ∀ᵐ x : E ∂volume,
      ConvolutionExistsAt (fun y ↦ ‖g y‖) (fun y ↦ ‖h y‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hg.integrable.norm.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hh.integrable.norm
  have hgk_int : Integrable ((fun y ↦ ‖g y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun y ↦ ‖h y‖) volume :=
    hg.integrable.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hh.integrable.norm
  have hfgk : ∀ᵐ x : E ∂volume,
      ConvolutionExistsAt (fun y ↦ ‖f y‖)
        ((fun y ↦ ‖g y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun y ↦ ‖h y‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hf.integrable.norm.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hgk_int
  filter_upwards [hfgk] with x hx
  exact MeasureTheory.convolution_assoc (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) hL hf.integrable.aestronglyMeasurable
    hg.integrable.aestronglyMeasurable hh.integrable.aestronglyMeasurable hfg hgk_norm hx

/-- Exact convolution law for isotropic Gaussian densities:
`densityConv (isotropicGaussianPDF σ₁) (isotropicGaussianPDF σ₂) = isotropicGaussianPDF (σ₁ + σ₂)`
for all `σ₁ > 0` and `σ₂ > 0`. -/
theorem densityConv_isotropicGaussianPDF {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    densityConv (isotropicGaussianPDF σ₁ : E → ℝ) (isotropicGaussianPDF σ₂) =
      isotropicGaussianPDF (σ₁ + σ₂) := by
  funext x
  have h1 : (isotropicGaussianPDF σ₁ : E → ℝ) = TauCeti.heatKernel (σ₁ / 2) :=
    funext (isotropicGaussianPDF_of_pos hσ₁)
  have h2 : (isotropicGaussianPDF σ₂ : E → ℝ) = TauCeti.heatKernel (σ₂ / 2) :=
    funext (isotropicGaussianPDF_of_pos hσ₂)
  have h12 : (isotropicGaussianPDF (σ₁ + σ₂) : E → ℝ) =
      TauCeti.heatKernel (σ₁ / 2 + σ₂ / 2) := funext fun y ↦ by
    rw [isotropicGaussianPDF_of_pos (add_pos hσ₁ hσ₂), add_div]
  change ((isotropicGaussianPDF σ₁ : E → ℝ) ⋆ (isotropicGaussianPDF σ₂)) x = _
  rw [h1, h2, h12, TauCeti.heatKernel_convolution_heatKernel (half_pos hσ₁) (half_pos hσ₂)]

end BasicAlgebra

section ConvolutionMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Convolution monotonicity of Shannon differential entropy (general measure)**: convolving a
Lebesgue probability density `f` with any Borel probability measure `ν` does not decrease its
Shannon differential entropy. -/
theorem shannonDiffEntropy_le_convMeasure {f : E → ℝ} (hf : IsProbabilityDensity f)
    (hlog_f : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hlog_g : Integrable (fun x ↦ (∫ y, f (x - y) ∂ν) * Real.log (∫ y, f (x - y) ∂ν)) volume) :
    shannonDiffEntropy f ≤ shannonDiffEntropy (fun x ↦ ∫ y, f (x - y) ∂ν) := by
  let f₀ : E → ℝ := fun x ↦ max (hf.integrable.aestronglyMeasurable.mk f x) 0
  have hf₀_meas : Measurable f₀ :=
    hf.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun _ ↦ le_max_right _ _
  have hf_ae : f =ᵐ[volume] f₀ :=
    hf.integrable.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
      dsimp only [f₀]; rw [← hx, max_eq_left (hf.nonneg x)]
  have hf₀_int : Integrable f₀ volume := hf.integrable.congr hf_ae
  have hf₀_prob : IsProbabilityDensity f₀ :=
    ⟨hf₀_nn, hf₀_int, by rw [← integral_congr_ae hf_ae, hf.integral_eq_one]⟩
  set μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have _ : IsProbabilityMeasure μ := hf₀_prob.isProbabilityMeasure_withDensity
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hrn_μ : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f₀ x) :=
    Measure.rnDeriv_withDensity volume hf₀_meas.ennreal_ofReal
  have hrn_μ_real : (fun x ↦ (μ.rnDeriv volume x).toReal) =ᵐ[volume] f := by
    filter_upwards [hrn_μ, hf_ae] with x hx hfx
    rw [hx, ENNReal.toReal_ofReal (hf₀_nn x), ← hfx]
  have hconv_eq : μ ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν :=
    conv_withDensity_left hf₀_meas.ennreal_ofReal ν
  have hG_meas : Measurable fun z : E ↦ ∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν :=
    ((hf₀_meas.ennreal_ofReal).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hμν_ac : μ ∗ ν ≪ volume := hconv_eq ▸ withDensity_absolutelyContinuous volume _
  have hrn_μν : (μ ∗ ν).rnDeriv volume =ᵐ[volume]
      fun z ↦ ∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν := by
    rw [hconv_eq]; exact Measure.rnDeriv_withDensity volume hG_meas
  have hG_lt_top : ∀ᵐ z ∂volume, (∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν) < ⊤ := by
    refine ae_lt_top hG_meas ?_
    have hprob : (volume.withDensity fun z ↦ ∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν) univ = 1 := by
      rw [← hconv_eq]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    rw [hprob]; exact ENNReal.one_ne_top
  have hsub_ae : ∀ᵐ z ∂volume, (fun y ↦ f (z - y)) =ᵐ[ν] fun y ↦ f₀ (z - y) := by
    have hprod_ae : ∀ᵐ p : E × E ∂(volume.prod ν), f (p.1 - p.2) = f₀ (p.1 - p.2) := by
      have hqmp : QuasiMeasurePreserving (fun p : E × E ↦ p.1 - p.2) (volume.prod ν) volume :=
        Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod (volume : Measure E) ν).quasiMeasurePreserving
      exact hqmp.ae_eq_comp hf_ae
    exact Measure.ae_ae_of_ae_prod hprod_ae
  have hg_ae : (fun z ↦ ((μ ∗ ν).rnDeriv volume z).toReal) =ᵐ[volume]
      fun z ↦ ∫ y, f (z - y) ∂ν := by
    filter_upwards [hrn_μν, hG_lt_top, hsub_ae] with z hz hGfin hfae
    rw [hz]
    have hslice_int : Integrable (fun y ↦ f₀ (z - y)) ν := by
      refine ⟨(hf₀_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦ hf₀_nn (z - y))]
      exact hGfin
    rw [← ofReal_integral_eq_lintegral_ofReal hslice_int
        (Eventually.of_forall fun y ↦ hf₀_nn (z - y)),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hf₀_nn (z - y))]
    exact (integral_congr_ae hfae).symm
  have hlog_rn_μ : Integrable (fun x ↦ (μ.rnDeriv volume x).toReal *
      Real.log (μ.rnDeriv volume x).toReal) volume :=
    hlog_f.congr (hrn_μ_real.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hlog_rn_μν : Integrable (fun x ↦ ((μ ∗ ν).rnDeriv volume x).toReal *
      Real.log ((μ ∗ ν).rnDeriv volume x).toReal) volume :=
    hlog_g.congr (hg_ae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hB_μ : TauCeti.boltzmannEntropy volume μ =
      ((∫ x, f x * Real.log (f x) : ℝ) : EReal) := by
    rw [TauCeti.boltzmannEntropy_of_integrable hμ_ac hlog_rn_μ]
    congr 1
    exact integral_congr_ae (hrn_μ_real.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hB_μν : TauCeti.boltzmannEntropy volume (μ ∗ ν) =
      ((∫ x, (∫ y, f (x - y) ∂ν) * Real.log (∫ y, f (x - y) ∂ν) : ℝ) : EReal) := by
    rw [TauCeti.boltzmannEntropy_of_integrable hμν_ac hlog_rn_μν]
    congr 1
    exact integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  have hmono := boltzmannEntropy_conv_le_left μ ν
  rw [hB_μ, hB_μν, EReal.coe_le_coe_iff] at hmono
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
  linarith

/-- **Convolution monotonicity of Shannon differential entropy (right factor)**:
for probability densities `f` and `g` with finite entropy on `f` and `densityConv f g`,
`shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g)`. -/
theorem shannonDiffEntropy_le_densityConv_right {f g : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g)
    (hlog_f : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hlog_fg : Integrable (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) volume) :
    shannonDiffEntropy f ≤ shannonDiffEntropy (densityConv f g) := by
  let g₀ : E → ℝ := fun x ↦ max (hg.integrable.aestronglyMeasurable.mk g x) 0
  have hg₀_meas : Measurable g₀ :=
    hg.integrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun _ ↦ le_max_right _ _
  have hg_ae : g =ᵐ[volume] g₀ :=
    hg.integrable.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
      dsimp only [g₀]; rw [← hx, max_eq_left (hg.nonneg x)]
  have hg₀_prob : IsProbabilityDensity g₀ :=
    ⟨hg₀_nn, hg.integrable.congr hg_ae, by rw [← integral_congr_ae hg_ae, hg.integral_eq_one]⟩
  set ν : Measure E := volume.withDensity fun y ↦ ENNReal.ofReal (g₀ y)
  have _ : IsProbabilityMeasure ν := hg₀_prob.isProbabilityMeasure_withDensity
  have hconv_eq : (fun x : E ↦ ∫ y, f (x - y) ∂ν) = densityConv f g := by
    funext x
    rw [integral_withDensity_eq_integral_toReal_smul hg₀_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hg₀_nn _), smul_eq_mul]
    have h1 : ∫ y : E, g₀ y * f (x - y) = ∫ y : E, g y * f (x - y) :=
      integral_congr_ae (hg_ae.symm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    rw [h1, ← densityConv_apply, densityConv_comm]
  have hlog_ν : Integrable (fun x ↦ (∫ y, f (x - y) ∂ν) * Real.log (∫ y, f (x - y) ∂ν)) volume :=
    hlog_fg.congr (Eventually.of_forall fun x ↦ by
      have hx := congrFun hconv_eq x; dsimp only at hx ⊢; rw [hx])
  simpa [hconv_eq] using shannonDiffEntropy_le_convMeasure hf hlog_f ν hlog_ν

/-- **Convolution monotonicity of Shannon differential entropy (left factor)**:
`shannonDiffEntropy g ≤ shannonDiffEntropy (densityConv f g)`. -/
theorem shannonDiffEntropy_le_densityConv_left {f g : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g)
    (hlog_g : Integrable (fun x ↦ g x * Real.log (g x)) volume)
    (hlog_fg : Integrable (fun x ↦ densityConv f g x * Real.log (densityConv f g x)) volume) :
    shannonDiffEntropy g ≤ shannonDiffEntropy (densityConv f g) := by
  rw [densityConv_comm f g] at hlog_fg ⊢
  exact shannonDiffEntropy_le_densityConv_right hg hf hlog_g hlog_fg

end ConvolutionMonotonicity

/-! ### Madiman's Differential Entropy Submodularity Inequality -/

section Submodularity

/-- Product Lebesgue measure on `E × (E × E)`. -/
private abbrev vol3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : Measure (E × E × E) :=
  (volume : Measure E).prod ((volume : Measure E).prod (volume : Measure E))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Measure-preserving shear on `E × E × E`: `(x₁, x₂, x₃) ↦ (x₁ + x₂, x₁ + x₃, x₁ + x₂ + x₃)`. -/
private def submodShear : E × E × E ≃ᵐ E × E × E where
  toFun p := (p.1 + p.2.1, p.1 + p.2.2, p.1 + p.2.1 + p.2.2)
  invFun y := (y.1 + y.2.1 - y.2.2, y.2.2 - y.2.1, y.2.2 - y.1)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel
  right_inv y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> abel
  measurable_toFun :=
    (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_fst.add (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_fst.add (measurable_fst.comp measurable_snd)).add
          (measurable_snd.comp measurable_snd)))
  measurable_invFun :=
    ((measurable_fst.add (measurable_fst.comp measurable_snd)).sub
      (measurable_snd.comp measurable_snd)).prodMk
      (((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_snd).sub measurable_fst))

private lemma measurePreserving_prodAssoc_symm :
    MeasurePreserving (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E)).symm
      (vol3 E) (((volume : Measure E).prod volume).prod volume) :=
  (measurePreserving_prodAssoc (volume : Measure E) volume volume).symm
    (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E))

private lemma measurePreserving_submodShear :
    MeasurePreserving (submodShear (E := E)) (vol3 E) (vol3 E) := by
  have h1 : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.1, p.2.2 + p.1))
      (vol3 E) (vol3 E) := by
    refine MeasurePreserving.skew_product
      (f := id) (g := fun (a : E) (b : E × E) ↦ (b.1, b.2 + a))
      (MeasurePreserving.id (volume : Measure E))
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).add measurable_fst))
      (Eventually.of_forall fun a ↦ ?_)
    exact ((MeasurePreserving.id (volume : Measure E)).prod
      (measurePreserving_add_right (volume : Measure E) a)).map_eq
  have h4 : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.1, p.2.2 + p.2.1))
      (vol3 E) (vol3 E) :=
    (MeasurePreserving.id (volume : Measure E)).prod
      (measurePreserving_prod_add_right (volume : Measure E) volume)
  have hA : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.1, p.2.2 + (p.1 + p.2.1)))
      (vol3 E) (vol3 E) := by
    convert h4.comp h1 using 1
    ext ⟨x₁, x₂, x₃⟩ <;> simp [add_comm, add_left_comm]
  have hB : MeasurePreserving (fun p : E × E × E ↦ (p.1, p.2.2 - p.2.1, p.2.2))
      (vol3 E) (vol3 E) := by
    have hsub_neg : MeasurePreserving (fun q : E × E ↦ (q.2 - q.1, q.2))
        ((volume : Measure E).prod volume) (volume.prod volume) := by
      have hneg := (Measure.measurePreserving_neg (volume : Measure E)).prod
        (MeasurePreserving.id (volume : Measure E))
      have hadd := measurePreserving_add_prod (volume : Measure E) volume
      convert hadd.comp hneg using 1
      ext ⟨a, b⟩ <;> simp [sub_eq_neg_add]
    exact (MeasurePreserving.id (volume : Measure E)).prod hsub_neg
  have hC : MeasurePreserving (fun p : E × E × E ↦ (p.1 + (p.2.2 - p.2.1), p.2.1, p.2.2))
      (vol3 E) (vol3 E) := by
    have hswap1 : MeasurePreserving (fun p : E × E × E ↦ (p.2, p.1))
        (vol3 E) (((volume : Measure E).prod volume).prod volume) :=
      Measure.measurePreserving_swap
    have hskew : MeasurePreserving (fun q : (E × E) × E ↦ (q.1, q.2 + (q.1.2 - q.1.1)))
        (((volume : Measure E).prod volume).prod volume)
        (((volume : Measure E).prod volume).prod volume) :=
      MeasurePreserving.skew_product
        (f := id) (g := fun (a : E × E) (b : E) ↦ b + (a.2 - a.1))
        (MeasurePreserving.id ((volume : Measure E).prod volume))
        (measurable_snd.add ((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst)))
        (Eventually.of_forall fun a : E × E ↦
          (measurePreserving_add_right (volume : Measure E) (a.2 - a.1)).map_eq)
    have hswap2 : MeasurePreserving (fun q : (E × E) × E ↦ (q.2, q.1))
        (((volume : Measure E).prod volume).prod volume) (vol3 E) :=
      Measure.measurePreserving_swap
    exact hswap2.comp (hskew.comp hswap1)
  have hcomp := hC.comp (hB.comp hA)
  convert hcomp using 1
  ext ⟨x₁, x₂, x₃⟩ <;> dsimp [submodShear] <;> abel

/-- For a measurable density weight `ψ : E → ℝ` applied to a partial sum of independent densities:
`∫ (x₁, x₂, x₃), p₁ x₁ * p₂ x₂ * p₃ x₃ * ψ (x₁ + x₂) = ∫ u, densityConv p₁ p₂ u * ψ u`. -/
private lemma integral_prod3_mul_add12 {p₁ p₂ p₃ ψ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃)
    (hψ : Integrable (fun u : E ↦ densityConv p₁ p₂ u * ψ u) volume)
    (hψ_meas : AEStronglyMeasurable ψ volume) :
    Integrable (fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1)) (vol3 E) ∧
      ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1) ∂(vol3 E) =
        ∫ u : E, densityConv p₁ p₂ u * ψ u := by
  have h12_int : Integrable (fun q : E × E ↦ p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2))
      ((volume : Measure E).prod volume) := by
    have hmp : MeasurePreserving (fun q : E × E ↦ (q.1, q.2 - q.1))
        ((volume : Measure E).prod volume) (volume.prod volume) :=
      measurePreserving_prod_sub volume volume
    let e : E × E ≃ᵐ E × E :=
      { toFun := fun q ↦ (q.1, q.2 - q.1)
        invFun := fun q ↦ (q.1, q.2 + q.1)
        left_inv := fun q ↦ Prod.ext rfl (sub_add_cancel q.2 q.1)
        right_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_right q.2 q.1)
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
    have he_mp : MeasurePreserving e
        ((volume : Measure E).prod volume) (volume.prod volume) := hmp
    refine (he_mp.integrable_comp_emb e.measurableEmbedding).mp ?_
    have hfun : (fun q : E × E ↦ p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2)) ∘ e =
        fun q : E × E ↦ p₁ q.1 * p₂ (q.2 - q.1) * ψ q.2 := funext fun q ↦ by
      simp [e, add_sub_cancel]
    rw [hfun]
    have hmeas : AEStronglyMeasurable (fun q : E × E ↦ p₁ q.1 * p₂ (q.2 - q.1) * ψ q.2)
        ((volume : Measure E).prod volume) := by
      have hp1m := hp₁.integrable.aestronglyMeasurable.comp_fst (ν := (volume : Measure E))
      have hp2m : AEStronglyMeasurable (fun q : E × E ↦ p₂ (q.2 - q.1))
          ((volume : Measure E).prod volume) :=
        hp₂.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp
            (measurePreserving_prod_sub (volume : Measure E) volume).quasiMeasurePreserving)
      exact (hp1m.mul hp2m).mul (hψ_meas.comp_snd)
    rw [integrable_prod_iff' hmeas]
    have hconv_ae : ∀ᵐ y : E ∂volume, Integrable (fun x : E ↦ p₁ x * p₂ (y - x)) volume := by
      have hc := hp₁.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hp₂.integrable
      exact hc.mono fun y hy ↦ by
        simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hy
    refine ⟨hconv_ae.mono fun y hy ↦ hy.mul_const (ψ y), ?_⟩
    have hnorm : (fun y : E ↦ ∫ x : E, ‖p₁ x * p₂ (y - x) * ψ y‖) =
        fun y : E ↦ ‖densityConv p₁ p₂ y * ψ y‖ := funext fun y ↦ by
      simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₁.nonneg _),
        abs_of_nonneg (hp₂.nonneg _), abs_of_nonneg (densityConv_nonneg hp₁.nonneg hp₂.nonneg y),
        integral_mul_const, densityConv_apply]
    rw [hnorm]
    exact hψ.norm
  have h12_val : ∫ q : E × E, p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2) ∂(volume.prod volume) =
      ∫ u : E, densityConv p₁ p₂ u * ψ u := by
    let e : E × E ≃ᵐ E × E :=
      { toFun := fun q ↦ (q.1, q.2 - q.1)
        invFun := fun q ↦ (q.1, q.2 + q.1)
        left_inv := fun q ↦ Prod.ext rfl (sub_add_cancel q.2 q.1)
        right_inv := fun q ↦ Prod.ext rfl (add_sub_cancel_right q.2 q.1)
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
    have he_mp : MeasurePreserving e ((volume : Measure E).prod volume) (volume.prod volume) :=
      measurePreserving_prod_sub volume volume
    have hfun : (fun q : E × E ↦ p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2)) ∘ e =
        fun q : E × E ↦ p₁ q.1 * p₂ (q.2 - q.1) * ψ q.2 := funext fun q ↦ by
      simp [e, add_sub_cancel]
    have hcomp_int : Integrable (fun q : E × E ↦ p₁ q.1 * p₂ (q.2 - q.1) * ψ q.2)
        ((volume : Measure E).prod volume) :=
      hfun ▸ (he_mp.integrable_comp_emb e.measurableEmbedding).mpr h12_int
    calc ∫ q : E × E, p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2) ∂(volume.prod volume)
        = ∫ q : E × E, ((fun r : E × E ↦ p₁ r.1 * p₂ r.2 * ψ (r.1 + r.2)) ∘ e) q
            ∂(volume.prod volume) := (he_mp.integral_comp e.measurableEmbedding _).symm
      _ = ∫ q : E × E, p₁ q.1 * p₂ (q.2 - q.1) * ψ q.2 ∂(volume.prod volume) := by rw [hfun]
      _ = ∫ u : E, ∫ x : E, p₁ x * p₂ (u - x) * ψ u := integral_prod_symm _ hcomp_int
      _ = ∫ u : E, densityConv p₁ p₂ u * ψ u := by
          congr 1; funext u; rw [integral_mul_const, densityConv_apply]
  have hassoc := measurePreserving_prodAssoc_symm (E := E)
  let eA := (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E)).symm
  have h3_int : Integrable (fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1))
      (vol3 E) := by
    have hprod := h12_int.mul_prod hp₃.integrable
    refine ((hassoc.integrable_comp_emb eA.measurableEmbedding).mpr hprod).congr
      (Eventually.of_forall fun t ↦ ?_)
    change (p₁ t.1 * p₂ t.2.1 * ψ (t.1 + t.2.1)) * p₃ t.2.2 =
      p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1)
    ring
  refine ⟨h3_int, ?_⟩
  calc ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1) ∂(vol3 E)
      = ∫ t : E × E × E,
          ((fun s : (E × E) × E ↦ (p₁ s.1.1 * p₂ s.1.2 * ψ (s.1.1 + s.1.2)) * p₃ s.2) ∘ eA) t
          ∂(vol3 E) := integral_congr_ae (Eventually.of_forall fun t ↦ by
            change p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1) =
              (p₁ t.1 * p₂ t.2.1 * ψ (t.1 + t.2.1)) * p₃ t.2.2
            ring)
    _ = ∫ s : (E × E) × E, (p₁ s.1.1 * p₂ s.1.2 * ψ (s.1.1 + s.1.2)) * p₃ s.2
          ∂((volume.prod volume).prod volume) :=
        hassoc.integral_comp eA.measurableEmbedding
          (fun s : (E × E) × E ↦ (p₁ s.1.1 * p₂ s.1.2 * ψ (s.1.1 + s.1.2)) * p₃ s.2)
    _ = (∫ q : E × E, p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2) ∂(volume.prod volume)) * ∫ x₃, p₃ x₃ :=
        integral_prod_mul (μ := (volume : Measure E).prod volume) (ν := (volume : Measure E))
          (fun q : E × E ↦ p₁ q.1 * p₂ q.2 * ψ (q.1 + q.2)) p₃
    _ = ∫ u : E, densityConv p₁ p₂ u * ψ u := by rw [h12_val, hp₃.integral_eq_one, mul_one]

/-- Analogous integral identity for `ψ (x₁ + x₃)`. -/
private lemma integral_prod3_mul_add13 {p₁ p₂ p₃ ψ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃)
    (hψ : Integrable (fun u : E ↦ densityConv p₁ p₃ u * ψ u) volume)
    (hψ_meas : AEStronglyMeasurable ψ volume) :
    Integrable (fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.2)) (vol3 E) ∧
      ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.2) ∂(vol3 E) =
        ∫ u : E, densityConv p₁ p₃ u * ψ u := by
  let e : E × E × E ≃ᵐ E × E × E := (MeasurableEquiv.refl E).prodCongr (MeasurableEquiv.prodComm)
  have he_mp : MeasurePreserving e (vol3 E) (vol3 E) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  obtain ⟨hint, hval⟩ := integral_prod3_mul_add12 hp₁ hp₃ hp₂ hψ hψ_meas
  have hcomp : (fun t : E × E × E ↦ p₁ t.1 * p₃ t.2.1 * p₂ t.2.2 * ψ (t.1 + t.2.1)) ∘ e =
      fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.2) := funext fun t ↦ by
    change p₁ t.1 * p₃ t.2.2 * p₂ t.2.1 * ψ (t.1 + t.2.2) =
      p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.2)
    ring
  refine ⟨hcomp ▸ (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint, ?_⟩
  calc ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.2) ∂(vol3 E)
      = ∫ t : E × E × E,
          ((fun s : E × E × E ↦ p₁ s.1 * p₃ s.2.1 * p₂ s.2.2 * ψ (s.1 + s.2.1)) ∘ e) t
          ∂(vol3 E) := by rw [hcomp]
    _ = ∫ s : E × E × E, p₁ s.1 * p₃ s.2.1 * p₂ s.2.2 * ψ (s.1 + s.2.1) ∂(vol3 E) :=
        he_mp.integral_comp e.measurableEmbedding
          (fun s : E × E × E ↦ p₁ s.1 * p₃ s.2.1 * p₂ s.2.2 * ψ (s.1 + s.2.1))
    _ = ∫ u : E, densityConv p₁ p₃ u * ψ u := hval

/-- Analogous integral identity for `ψ (x₁ + x₂ + x₃)`. -/
private lemma integral_prod3_mul_add123 {p₁ p₂ p₃ ψ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃)
    (hψ : Integrable (fun u : E ↦ densityConv (densityConv p₁ p₂) p₃ u * ψ u) volume)
    (hψ_meas : AEStronglyMeasurable ψ volume) :
    Integrable (fun t : E × E × E ↦
        p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2)) (vol3 E) ∧
      ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2) ∂(vol3 E) =
        ∫ u : E, densityConv (densityConv p₁ p₂) p₃ u * ψ u := by
  have h12 : IsProbabilityDensity (densityConv p₁ p₂) := isProbabilityDensity_densityConv hp₁ hp₂
  let e : E × E × E ≃ᵐ E × E × E :=
    { toFun := fun t ↦ (t.1, t.2.1 - t.1, t.2.2 - t.2.1)
      invFun := fun s ↦ (s.1, s.2.1 + s.1, s.2.2 + (s.2.1 + s.1))
      left_inv := fun t ↦ by refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> abel
      right_inv := fun s ↦ by refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> abel
      measurable_toFun := measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)))
      measurable_invFun := measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).add
            ((measurable_fst.comp measurable_snd).add measurable_fst))) }
  have he_mp : MeasurePreserving e (vol3 E) (vol3 E) := by
    have h1 : MeasurePreserving (fun t : E × E × E ↦ (t.1, t.2.1, t.2.2 - t.2.1))
        (vol3 E) (vol3 E) :=
      (MeasurePreserving.id volume).prod (measurePreserving_prod_sub volume volume)
    have h2 : MeasurePreserving (fun t : E × E × E ↦ (t.1, t.2.1 - t.1, t.2.2))
        (vol3 E) (vol3 E) :=
      MeasurePreserving.skew_product
        (f := id) (g := fun (a : E) (b : E × E) ↦ (b.1 - a, b.2))
        (MeasurePreserving.id (volume : Measure E))
        (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))
        (Eventually.of_forall fun a ↦
          ((measurePreserving_sub_right (volume : Measure E) a).prod
            (MeasurePreserving.id volume)).map_eq)
    have hfun : (e : E × E × E → E × E × E) =
        (fun t : E × E × E ↦ (t.1, t.2.1 - t.1, t.2.2)) ∘
          (fun t : E × E × E ↦ (t.1, t.2.1, t.2.2 - t.2.1)) := funext fun _ ↦ rfl
    rw [hfun]
    exact h2.comp h1
  have hcomp : (fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2)) ∘ e =
      fun s : E × E × E ↦ p₁ s.1 * p₂ (s.2.1 - s.1) * p₃ (s.2.2 - s.2.1) * ψ s.2.2 :=
    funext fun s ↦ by dsimp [e]; congr 2; abel
  let eRot : E × E × E ≃ᵐ E × E × E :=
    { toFun := fun t ↦ (t.2.2, t.2.1, t.1)
      invFun := fun s ↦ (s.2.2, s.2.1, s.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
      measurable_invFun := (measurable_snd.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_snd).prodMk measurable_fst) }
  have heRot_mp : MeasurePreserving eRot (vol3 E) (vol3 E) := by
    have hA := measurePreserving_prodAssoc_symm (E := E)
    have hS1 := Measure.measurePreserving_swap
      (μ := (volume : Measure E).prod (volume : Measure E)) (ν := (volume : Measure E))
    have hS2 := (MeasurePreserving.id (volume : Measure E)).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure E)))
    have hfun : (eRot : E × E × E → E × E × E) =
        (Prod.map id Prod.swap) ∘ Prod.swap ∘
          (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E)).symm := funext fun _ ↦ rfl
    rw [hfun]
    exact hS2.comp (hS1.comp hA)
  have hmeas_rot : AEStronglyMeasurable
      (fun r : E × E × E ↦ p₁ r.2.2 * p₂ (r.2.1 - r.2.2) * p₃ (r.1 - r.2.1) * ψ r.1)
      (vol3 E) := by
    have hp1m : AEStronglyMeasurable (fun r : E × E × E ↦ p₁ r.2.2) (vol3 E) :=
      hp₁.integrable.aestronglyMeasurable.comp_snd.comp_snd
    have hp2m : AEStronglyMeasurable (fun r : E × E × E ↦ p₂ (r.2.1 - r.2.2)) (vol3 E) :=
      (hp₂.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving))
        |>.comp_snd
    have hp3m : AEStronglyMeasurable (fun r : E × E × E ↦ p₃ (r.1 - r.2.1)) (vol3 E) := by
      have hq : QuasiMeasurePreserving (fun r : E × E × E ↦ r.1 - r.2.1) (vol3 E) volume := by
        have hproj : QuasiMeasurePreserving (fun r : E × E × E ↦ (r.1, r.2.1)) (vol3 E)
            ((volume : Measure E).prod volume) :=
          Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_prodAssoc_symm (E := E)).quasiMeasurePreserving
        have hsub := Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving
        exact hsub.comp hproj
      exact hp₃.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    exact ((hp1m.mul hp2m).mul hp3m).mul hψ_meas.comp_fst
  have hrot_int : Integrable
      (fun r : E × E × E ↦ p₁ r.2.2 * p₂ (r.2.1 - r.2.2) * p₃ (r.1 - r.2.1) * ψ r.1)
      (vol3 E) := by
    rw [integrable_prod_iff hmeas_rot]
    have hconv123_ae : ∀ᵐ z : E ∂volume,
        Integrable (fun u : E ↦ densityConv p₁ p₂ u * p₃ (z - u)) volume := by
      have hc := h12.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hp₃.integrable
      exact hc.mono fun z hz ↦ by
        simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hz
    have hconv12_ae : ∀ᵐ u : E ∂volume, Integrable (fun x : E ↦ p₁ x * p₂ (u - x)) volume := by
      have hc := hp₁.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hp₂.integrable
      exact hc.mono fun u hu ↦ by
        simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hu
    have hslice : ∀ᵐ z : E ∂volume,
        Integrable (fun q : E × E ↦ p₁ q.2 * p₂ (q.1 - q.2) * p₃ (z - q.1) * ψ z)
          ((volume : Measure E).prod volume) ∧
        (∫ q : E × E, ‖p₁ q.2 * p₂ (q.1 - q.2) * p₃ (z - q.1) * ψ z‖ ∂(volume.prod volume)) =
          ‖densityConv (densityConv p₁ p₂) p₃ z * ψ z‖ := by
      filter_upwards [hconv123_ae] with z hz
      have hqm : AEStronglyMeasurable
          (fun q : E × E ↦ p₁ q.2 * p₂ (q.1 - q.2) * p₃ (z - q.1) * ψ z)
          ((volume : Measure E).prod volume) := by
        have hp1q := hp₁.integrable.aestronglyMeasurable.comp_snd (μ := (volume : Measure E))
        have hp2q := hp₂.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving)
        have hp3q := (hp₃.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving).comp_fst
          (ν := (volume : Measure E))
        exact ((hp1q.mul hp2q).mul hp3q).mul aestronglyMeasurable_const
      have hq_int : Integrable (fun q : E × E ↦ p₁ q.2 * p₂ (q.1 - q.2) * p₃ (z - q.1) * ψ z)
          ((volume : Measure E).prod volume) := by
        rw [integrable_prod_iff hqm]
        refine ⟨hconv12_ae.mono fun u hu ↦ (hu.mul_const (p₃ (z - u))).mul_const (ψ z), ?_⟩
        have hrew : (fun u : E ↦ ∫ x : E, ‖p₁ x * p₂ (u - x) * p₃ (z - u) * ψ z‖) =
            fun u : E ↦ ‖densityConv p₁ p₂ u * p₃ (z - u) * ψ z‖ := funext fun u ↦ by
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₁.nonneg _),
            abs_of_nonneg (hp₂.nonneg _), abs_of_nonneg (hp₃.nonneg _),
            abs_of_nonneg (densityConv_nonneg hp₁.nonneg hp₂.nonneg u),
            integral_mul_const, densityConv_apply]
        rw [hrew]
        exact (hz.mul_const (ψ z)).norm
      refine ⟨hq_int, ?_⟩
      rw [integral_prod _ hq_int.norm]
      simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp₁.nonneg _),
        abs_of_nonneg (hp₂.nonneg _), abs_of_nonneg (hp₃.nonneg _),
        abs_of_nonneg (densityConv_nonneg h12.nonneg hp₃.nonneg z),
        integral_mul_const, ← densityConv_apply]
    refine ⟨hslice.mono fun z hz ↦ hz.1, ?_⟩
    exact hψ.norm.congr (hslice.mono fun z hz ↦ hz.2.symm)
  have hrot_val : ∫ r : E × E × E, p₁ r.2.2 * p₂ (r.2.1 - r.2.2) * p₃ (r.1 - r.2.1) * ψ r.1
      ∂(vol3 E) = ∫ z : E, densityConv (densityConv p₁ p₂) p₃ z * ψ z := by
    rw [integral_prod _ hrot_int]
    refine integral_congr_ae ?_
    have hslice_int : ∀ᵐ z : E ∂volume,
        Integrable (fun q : E × E ↦ p₁ q.2 * p₂ (q.1 - q.2) * p₃ (z - q.1) * ψ z)
          ((volume : Measure E).prod volume) := hrot_int.prod_right_ae
    filter_upwards [hslice_int] with z hz
    rw [integral_prod _ hz]
    simp_rw [integral_mul_const, ← densityConv_apply]
  have hfinal_int : Integrable
      (fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2)) (vol3 E) := by
    have hstep1 : Integrable
        (fun s : E × E × E ↦ p₁ s.1 * p₂ (s.2.1 - s.1) * p₃ (s.2.2 - s.2.1) * ψ s.2.2) (vol3 E) :=
      (heRot_mp.integrable_comp_emb eRot.measurableEmbedding).mpr hrot_int
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mp (hcomp.symm ▸ hstep1)
  refine ⟨hfinal_int, ?_⟩
  calc ∫ t : E × E × E, p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2) ∂(vol3 E)
      = ∫ s : E × E × E,
          ((fun t : E × E × E ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 * ψ (t.1 + t.2.1 + t.2.2)) ∘ e) s
          ∂(vol3 E) := (he_mp.integral_comp e.measurableEmbedding _).symm
    _ = ∫ s : E × E × E, p₁ s.1 * p₂ (s.2.1 - s.1) * p₃ (s.2.2 - s.2.1) * ψ s.2.2 ∂(vol3 E) := by
        rw [hcomp]
    _ = ∫ r : E × E × E, p₁ r.2.2 * p₂ (r.2.1 - r.2.2) * p₃ (r.1 - r.2.1) * ψ r.1 ∂(vol3 E) :=
        heRot_mp.integral_comp eRot.measurableEmbedding
          (fun r : E × E × E ↦ p₁ r.2.2 * p₂ (r.2.1 - r.2.2) * p₃ (r.1 - r.2.1) * ψ r.1)
    _ = ∫ z : E, densityConv (densityConv p₁ p₂) p₃ z * ψ z := hrot_val

/-- Integral of the reference density
`r(x₁, x₂, x₃) = f₁₂(x₁ + x₂) * p₃(x₃) * f₁₃(x₁ + x₃) * p₂(x₂) / f₁₂₃(x₁ + x₂ + x₃)`
over `E × E × E` is `1`. -/
private lemma integrable_and_integral_submodRef {p₁ p₂ p₃ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃) :
    let f₁₂ := densityConv p₁ p₂
    let f₁₃ := densityConv p₁ p₃
    let f₁₂₃ := densityConv f₁₂ p₃
    let r : E × E × E → ℝ := fun t ↦
      f₁₂ (t.1 + t.2.1) * p₃ t.2.2 * f₁₃ (t.1 + t.2.2) * p₂ t.2.1 /
        f₁₂₃ (t.1 + t.2.1 + t.2.2)
    Integrable r (vol3 E) ∧ ∫ t : E × E × E, r t ∂(vol3 E) = 1 := by
  intro f₁₂ f₁₃ f₁₂₃ r
  have hf₁₂ : IsProbabilityDensity f₁₂ := isProbabilityDensity_densityConv hp₁ hp₂
  have hf₁₃ : IsProbabilityDensity f₁₃ := isProbabilityDensity_densityConv hp₁ hp₃
  have hf₁₂₃ : IsProbabilityDensity f₁₂₃ := isProbabilityDensity_densityConv hf₁₂ hp₃
  let e := (submodShear (E := E)).symm
  have he_mp : MeasurePreserving e (vol3 E) (vol3 E) :=
    measurePreserving_submodShear.symm (submodShear (E := E))
  have hcomp : r ∘ e = fun y : E × E × E ↦
      (f₁₂ y.1 * p₃ (y.2.2 - y.1)) * (f₁₃ y.2.1 * p₂ (y.2.2 - y.2.1)) / f₁₂₃ y.2.2 := by
    funext ⟨y₁, y₂, y₃⟩
    dsimp [r, e, submodShear]
    have h1 : y₁ + y₂ - y₃ + (y₃ - y₂) = y₁ := by abel
    have h2 : y₁ + y₂ - y₃ + (y₃ - y₁) = y₂ := by abel
    have h3 : y₁ + (y₃ - y₁) = y₃ := by abel
    rw [h1, h2, h3]; ring
  let eRot : E × E × E ≃ᵐ E × E × E :=
    { toFun := fun s ↦ (s.2.1, s.2.2, s.1)
      invFun := fun y ↦ (y.2.2, y.1, y.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
      measurable_invFun := (measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) }
  have heRot_mp : MeasurePreserving eRot (vol3 E) (vol3 E) := by
    have hA := measurePreserving_prodAssoc (volume : Measure E) (volume : Measure E)
      (volume : Measure E)
    have hS := Measure.measurePreserving_swap (μ := (volume : Measure E))
      (ν := (volume : Measure E).prod (volume : Measure E))
    have hfun : (eRot : E × E × E → E × E × E) =
        (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E)) ∘ Prod.swap := funext fun _ ↦ rfl
    rw [hfun]
    exact hA.comp hS
  have hcomm_assoc : densityConv f₁₃ p₂ =ᵐ[volume] f₁₂₃ := by
    have ha1 := densityConv_assoc_ae hp₁ hp₃ hp₂
    have ha2 := densityConv_assoc_ae hp₁ hp₂ hp₃
    have h23 : densityConv p₃ p₂ = densityConv p₂ p₃ := densityConv_comm p₃ p₂
    rw [h23] at ha1
    exact ha1.trans ha2.symm
  let g : E × E × E → ℝ := fun s ↦
    (f₁₂ s.2.1 * p₃ (s.1 - s.2.1)) * (f₁₃ s.2.2 * p₂ (s.1 - s.2.2)) / f₁₂₃ s.1
  have hg_meas : AEStronglyMeasurable g (vol3 E) := by
    have hm1 : AEStronglyMeasurable (fun s : E × E × E ↦ f₁₂ s.2.1) (vol3 E) :=
      hf₁₂.integrable.aestronglyMeasurable.comp_fst.comp_snd
    have hm2 : AEStronglyMeasurable (fun s : E × E × E ↦ p₃ (s.1 - s.2.1)) (vol3 E) := by
      have hq : QuasiMeasurePreserving (fun s : E × E × E ↦ s.1 - s.2.1) (vol3 E) volume :=
        (Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving).comp
          (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_prodAssoc_symm (E := E)).quasiMeasurePreserving)
      exact hp₃.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    have hm3 : AEStronglyMeasurable (fun s : E × E × E ↦ f₁₃ s.2.2) (vol3 E) :=
      hf₁₃.integrable.aestronglyMeasurable.comp_snd.comp_snd
    have hm4 : AEStronglyMeasurable (fun s : E × E × E ↦ p₂ (s.1 - s.2.2)) (vol3 E) := by
      have hq : QuasiMeasurePreserving (fun s : E × E × E ↦ s.1 - s.2.2) (vol3 E) volume := by
        have hproj : QuasiMeasurePreserving (fun s : E × E × E ↦ (s.1, s.2.2)) (vol3 E)
            ((volume : Measure E).prod volume) := by
          have hsw := ((MeasurePreserving.id (volume : Measure E)).prod
            (Measure.measurePreserving_swap (μ := (volume : Measure E))
              (ν := (volume : Measure E)))).quasiMeasurePreserving
          exact (Measure.quasiMeasurePreserving_fst.comp
            (measurePreserving_prodAssoc_symm (E := E)).quasiMeasurePreserving).comp hsw
        have hsub := Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving
        exact hsub.comp hproj
      exact hp₂.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    have hm5 : AEStronglyMeasurable (fun s : E × E × E ↦ (f₁₂₃ s.1)⁻¹) (vol3 E) :=
      (hf₁₂₃.integrable.aestronglyMeasurable.aemeasurable.inv.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).aestronglyMeasurable
    have hg_eq : g = fun s : E × E × E ↦
        ((f₁₂ s.2.1 * p₃ (s.1 - s.2.1)) * (f₁₃ s.2.2 * p₂ (s.1 - s.2.2))) * (f₁₂₃ s.1)⁻¹ :=
      funext fun s ↦ div_eq_mul_inv _ _
    rw [hg_eq]
    exact ((hm1.mul hm2).mul (hm3.mul hm4)).mul hm5
  have hconvA : ∀ᵐ z : E ∂volume, Integrable (fun y₁ : E ↦ f₁₂ y₁ * p₃ (z - y₁)) volume := by
    have hc := hf₁₂.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hp₃.integrable
    exact hc.mono fun z hz ↦ by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hz
  have hconvB : ∀ᵐ z : E ∂volume, Integrable (fun y₂ : E ↦ f₁₃ y₂ * p₂ (z - y₂)) volume := by
    have hc := hf₁₃.integrable.ae_convolution_exists (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hp₂.integrable
    exact hc.mono fun z hz ↦ by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] using hz
  have hslice : ∀ᵐ z : E ∂volume,
      Integrable (fun q : E × E ↦ g (z, q)) ((volume : Measure E).prod volume) ∧
      (∫ q : E × E, g (z, q) ∂(volume.prod volume)) = f₁₂₃ z ∧
      (∫ q : E × E, ‖g (z, q)‖ ∂(volume.prod volume)) = f₁₂₃ z := by
    filter_upwards [hconvA, hconvB, hcomm_assoc] with z hA hB hcz
    have hprod_int : Integrable
        (fun q : E × E ↦ (f₁₂ q.1 * p₃ (z - q.1)) * (f₁₃ q.2 * p₂ (z - q.2)))
        ((volume : Measure E).prod volume) := hA.mul_prod hB
    have hdiv_int : Integrable (fun q : E × E ↦ g (z, q)) ((volume : Measure E).prod volume) := by
      simpa [g, div_eq_mul_inv] using hprod_int.mul_const (f₁₂₃ z)⁻¹
    have hnn : ∀ q : E × E, 0 ≤ g (z, q) := fun q ↦
      div_nonneg (mul_nonneg (mul_nonneg (hf₁₂.nonneg _) (hp₃.nonneg _))
        (mul_nonneg (hf₁₃.nonneg _) (hp₂.nonneg _))) (hf₁₂₃.nonneg _)
    have hval : ∫ q : E × E, g (z, q) ∂(volume.prod volume) = f₁₂₃ z := by
      dsimp only [g]
      rw [integral_div, integral_prod_mul (fun y₁ ↦ f₁₂ y₁ * p₃ (z - y₁))
        (fun y₂ ↦ f₁₃ y₂ * p₂ (z - y₂)), ← densityConv_apply, ← densityConv_apply, hcz]
      rcases (hf₁₂₃.nonneg z).eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact mul_div_cancel_right₀ (f₁₂₃ z) hpos.ne'
    have hnorm : ∫ q : E × E, ‖g (z, q)‖ ∂(volume.prod volume) = f₁₂₃ z := by
      rw [integral_congr_ae (Eventually.of_forall fun q ↦ Real.norm_of_nonneg (hnn q)), hval]
    exact ⟨hdiv_int, hval, hnorm⟩
  have hg_int : Integrable g (vol3 E) := by
    rw [integrable_prod_iff hg_meas]
    exact ⟨hslice.mono fun z hz ↦ hz.1,
      hf₁₂₃.integrable.congr (hslice.mono fun z hz ↦ hz.2.2.symm)⟩
  have hg_val : ∫ s : E × E × E, g s ∂(vol3 E) = 1 := by
    rw [integral_prod _ hg_int, integral_congr_ae (hslice.mono fun z hz ↦ hz.2.1),
      hf₁₂₃.integral_eq_one]
  have hcomp_full : r ∘ (e ∘ eRot) = g := by
    funext s
    have h1 := congrFun hcomp (eRot s)
    simpa [Function.comp_apply, eRot, g] using h1
  have hmp_full : MeasurePreserving (e ∘ eRot) (vol3 E) (vol3 E) := he_mp.comp heRot_mp
  have hemb_full : MeasurableEmbedding (e ∘ eRot) :=
    e.measurableEmbedding.comp eRot.measurableEmbedding
  refine ⟨(hmp_full.integrable_comp_emb hemb_full).mp (hcomp_full.symm ▸ hg_int), ?_⟩
  calc ∫ t : E × E × E, r t ∂(vol3 E)
      = ∫ s : E × E × E, (r ∘ (e ∘ eRot)) s ∂(vol3 E) :=
        (hmp_full.integral_comp hemb_full r).symm
    _ = ∫ s : E × E × E, g s ∂(vol3 E) := by rw [hcomp_full]
    _ = 1 := hg_val

/-- If `densityConv f g` vanishes on a set, then `f(x₁) * g(x₂) = 0` almost everywhere on the
preimage of that zero set under `(x₁, x₂) ↦ x₁ + x₂`. -/
private lemma ae_zero_of_densityConv_eq_zero {p₁ p₂ p₃ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃) :
    (∀ᵐ t : E × E × E ∂(vol3 E),
      densityConv p₁ p₂ (t.1 + t.2.1) = 0 → p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 = 0) ∧
    (∀ᵐ t : E × E × E ∂(vol3 E),
      densityConv p₁ p₃ (t.1 + t.2.2) = 0 → p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 = 0) ∧
    (∀ᵐ t : E × E × E ∂(vol3 E),
      densityConv (densityConv p₁ p₂) p₃ (t.1 + t.2.1 + t.2.2) = 0 →
        p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 = 0) := by
  have hhelper : ∀ (f : E → ℝ) (q : E × E × E → ℝ) (S : E × E × E → E),
      (∀ t, 0 ≤ q t) →
      (Integrable (fun t ↦ q t * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) (S t))
        (vol3 E)) →
      (∫ t : E × E × E, q t * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) (S t) ∂(vol3 E) =
        ∫ u : E, f u * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) u) →
      ∀ᵐ t : E × E × E ∂(vol3 E), f (S t) = 0 → q t = 0 := by
    intro f q S hq_nn hint heq
    have hzero : ∫ u : E, f u * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) u = 0 := by
      have h0 : (fun u : E ↦ f u * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) u) =
          fun _ ↦ 0 := funext fun u ↦ by by_cases hu : f u = 0 <;> simp [hu]
      rw [h0, integral_zero]
    rw [hzero] at heq
    have hae := (integral_eq_zero_iff_of_nonneg (fun t ↦ mul_nonneg (hq_nn t)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hint).mp heq
    exact hae.mono fun t ht hft ↦ by
      dsimp only [Pi.zero_apply] at ht
      have hmem : S t ∈ {u : E | f u = 0} := hft
      rw [Set.indicator_of_mem hmem, mul_one] at ht
      exact ht
  have h12 : IsProbabilityDensity (densityConv p₁ p₂) := isProbabilityDensity_densityConv hp₁ hp₂
  have h13 : IsProbabilityDensity (densityConv p₁ p₃) := isProbabilityDensity_densityConv hp₁ hp₃
  have h123 : IsProbabilityDensity (densityConv (densityConv p₁ p₂) p₃) :=
    isProbabilityDensity_densityConv h12 hp₃
  have hnn : ∀ t : E × E × E, 0 ≤ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2 := fun t ↦
    mul_nonneg (mul_nonneg (hp₁.nonneg _) (hp₂.nonneg _)) (hp₃.nonneg _)
  have hind_meas : ∀ {f : E → ℝ}, Integrable f volume →
      AEStronglyMeasurable (Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ))) volume := by
    intro f hf
    let f₀ := hf.aestronglyMeasurable.mk f
    have hf₀_m : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hf_ae : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    refine ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator
      (hf₀_m (measurableSet_singleton (0 : ℝ)))).congr ?_
    exact hf_ae.symm.mono fun u hu ↦ by
      by_cases h0 : f₀ u = 0
      · simp [Set.indicator, h0, ← hu]
      · simp [Set.indicator, h0, ← hu]
  have hind_int : ∀ {f : E → ℝ}, IsProbabilityDensity f →
      Integrable (fun u : E ↦ f u * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) u)
        volume := by
    intro f hf
    have h0 : (fun u : E ↦ f u * Set.indicator {u : E | f u = 0} (fun _ ↦ (1 : ℝ)) u) = 0 := by
      funext u; by_cases hu : f u = 0 <;> simp [hu]
    rw [h0]; exact integrable_zero _ _ _
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hint, heq⟩ := integral_prod3_mul_add12 hp₁ hp₂ hp₃
      (hind_int h12) (hind_meas h12.integrable)
    exact hhelper (densityConv p₁ p₂) _ _ hnn hint heq
  · obtain ⟨hint, heq⟩ := integral_prod3_mul_add13 hp₁ hp₂ hp₃
      (hind_int h13) (hind_meas h13.integrable)
    exact hhelper (densityConv p₁ p₃) _ _ hnn hint heq
  · obtain ⟨hint, heq⟩ := integral_prod3_mul_add123 hp₁ hp₂ hp₃
      (hind_int h123) (hind_meas h123.integrable)
    exact hhelper (densityConv (densityConv p₁ p₂) p₃) _ _ hnn hint heq

/-- **Madiman's differential entropy submodularity inequality** (Madiman, 2008):
for Lebesgue probability densities `p₁, p₂, p₃` on a finite-dimensional real inner product
space `E` such that `p₁`, `p₁ ⋆ p₂`, `p₁ ⋆ p₃`, and `(p₁ ⋆ p₂) ⋆ p₃` all have finite differential
entropy,
`shannonDiffEntropy (densityConv (densityConv p₁ p₂) p₃) + shannonDiffEntropy p₁ ≤`
`shannonDiffEntropy (densityConv p₁ p₂) + shannonDiffEntropy (densityConv p₁ p₃)`. -/
theorem shannonDiffEntropy_submodularity {p₁ p₂ p₃ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃)
    (hlog₁ : Integrable (fun x ↦ p₁ x * Real.log (p₁ x)) volume)
    (hlog₁₂ : Integrable (fun x ↦ densityConv p₁ p₂ x * Real.log (densityConv p₁ p₂ x)) volume)
    (hlog₁₃ : Integrable (fun x ↦ densityConv p₁ p₃ x * Real.log (densityConv p₁ p₃ x)) volume)
    (hlog₁₂₃ : Integrable
      (fun x ↦ densityConv (densityConv p₁ p₂) p₃ x *
        Real.log (densityConv (densityConv p₁ p₂) p₃ x)) volume) :
    shannonDiffEntropy (densityConv (densityConv p₁ p₂) p₃) + shannonDiffEntropy p₁ ≤
      shannonDiffEntropy (densityConv p₁ p₂) + shannonDiffEntropy (densityConv p₁ p₃) := by
  set f₁₂ := densityConv p₁ p₂
  set f₁₃ := densityConv p₁ p₃
  set f₁₂₃ := densityConv f₁₂ p₃
  have hf₁₂ : IsProbabilityDensity f₁₂ := isProbabilityDensity_densityConv hp₁ hp₂
  have hf₁₃ : IsProbabilityDensity f₁₃ := isProbabilityDensity_densityConv hp₁ hp₃
  have hf₁₂₃ : IsProbabilityDensity f₁₂₃ := isProbabilityDensity_densityConv hf₁₂ hp₃
  let q : E × E × E → ℝ := fun t ↦ p₁ t.1 * p₂ t.2.1 * p₃ t.2.2
  let r : E × E × E → ℝ := fun t ↦
    f₁₂ (t.1 + t.2.1) * p₃ t.2.2 * f₁₃ (t.1 + t.2.2) * p₂ t.2.1 / f₁₂₃ (t.1 + t.2.1 + t.2.2)
  have hq_nn : ∀ t, 0 ≤ q t := fun t ↦
    mul_nonneg (mul_nonneg (hp₁.nonneg _) (hp₂.nonneg _)) (hp₃.nonneg _)
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf₁₂.nonneg _) (hp₃.nonneg _))
      (hf₁₃.nonneg _)) (hp₂.nonneg _)) (hf₁₂₃.nonneg _)
  have hq_int : Integrable q (vol3 E) := by
    have h23 : Integrable (fun s : E × E ↦ p₂ s.1 * p₃ s.2) ((volume : Measure E).prod volume) :=
      hp₂.integrable.mul_prod hp₃.integrable
    exact (hp₁.integrable.mul_prod h23).congr (Eventually.of_forall fun t ↦ by dsimp [q]; ring)
  have hq_val : ∫ t : E × E × E, q t ∂(vol3 E) = 1 := by
    have hrew : q = fun t : E × E × E ↦ p₁ t.1 * (p₂ t.2.1 * p₃ t.2.2) :=
      funext fun t ↦ by dsimp [q]; ring
    rw [hrew, integral_prod_mul p₁ (fun s : E × E ↦ p₂ s.1 * p₃ s.2),
      integral_prod_mul p₂ p₃, hp₁.integral_eq_one, hp₂.integral_eq_one, hp₃.integral_eq_one,
      mul_one, mul_one]
  obtain ⟨hr_int, hr_val⟩ := integrable_and_integral_submodRef hp₁ hp₂ hp₃
  have hT1_int : Integrable (fun t : E × E × E ↦ q t * Real.log (p₁ t.1)) (vol3 E) := by
    have h23 : Integrable (fun s : E × E ↦ p₂ s.1 * p₃ s.2) ((volume : Measure E).prod volume) :=
      hp₂.integrable.mul_prod hp₃.integrable
    exact (hlog₁.mul_prod h23).congr (Eventually.of_forall fun t ↦ by dsimp [q]; ring)
  have hT1_val : ∫ t : E × E × E, q t * Real.log (p₁ t.1) ∂(vol3 E) =
      ∫ x, p₁ x * Real.log (p₁ x) := by
    have hrew : (fun t : E × E × E ↦ q t * Real.log (p₁ t.1)) =
        fun t : E × E × E ↦ (p₁ t.1 * Real.log (p₁ t.1)) * (p₂ t.2.1 * p₃ t.2.2) :=
      funext fun t ↦ by dsimp [q]; ring
    rw [hrew, integral_prod_mul (fun x ↦ p₁ x * Real.log (p₁ x))
        (fun s : E × E ↦ p₂ s.1 * p₃ s.2),
      integral_prod_mul p₂ p₃, hp₂.integral_eq_one, hp₃.integral_eq_one, mul_one, mul_one]
  have hlog_meas : ∀ {f : E → ℝ}, Integrable f volume →
      AEStronglyMeasurable (fun x : E ↦ Real.log (f x)) volume := fun hf ↦
    (Real.measurable_log.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  obtain ⟨hT12_int, hT12_val⟩ := integral_prod3_mul_add12 hp₁ hp₂ hp₃ hlog₁₂
    (hlog_meas hf₁₂.integrable)
  obtain ⟨hT13_int, hT13_val⟩ := integral_prod3_mul_add13 hp₁ hp₂ hp₃ hlog₁₃
    (hlog_meas hf₁₃.integrable)
  obtain ⟨hT123_int, hT123_val⟩ := integral_prod3_mul_add123 hp₁ hp₂ hp₃ hlog₁₂₃
    (hlog_meas hf₁₂₃.integrable)
  obtain ⟨hZ12, hZ13, hZ123⟩ := ae_zero_of_densityConv_eq_zero hp₁ hp₂ hp₃
  have hpt : ∀ᵐ t : E × E × E ∂(vol3 E),
      q t - r t ≤
        (q t * Real.log (p₁ t.1) + q t * Real.log (f₁₂₃ (t.1 + t.2.1 + t.2.2))) -
        (q t * Real.log (f₁₂ (t.1 + t.2.1)) + q t * Real.log (f₁₃ (t.1 + t.2.2))) := by
    filter_upwards [hZ12, hZ13, hZ123] with t hz12 hz13 hz123
    rcases (hq_nn t).eq_or_lt with hq0 | hq_pos
    · have hq_eq : q t = 0 := hq0.symm
      rw [hq_eq]
      have := hr_nn t
      linarith
    · have hq_ne : q t ≠ 0 := hq_pos.ne'
      have hp1_pos : 0 < p₁ t.1 := (hp₁.nonneg t.1).lt_of_ne' fun h0 ↦ hq_ne (by simp [q, h0])
      have hp2_pos : 0 < p₂ t.2.1 := (hp₂.nonneg t.2.1).lt_of_ne' fun h0 ↦ hq_ne (by simp [q, h0])
      have hp3_pos : 0 < p₃ t.2.2 := (hp₃.nonneg t.2.2).lt_of_ne' fun h0 ↦ hq_ne (by simp [q, h0])
      have hf12_pos : 0 < f₁₂ (t.1 + t.2.1) :=
        (hf₁₂.nonneg _).lt_of_ne' fun h0 ↦ hq_ne (hz12 h0)
      have hf13_pos : 0 < f₁₃ (t.1 + t.2.2) :=
        (hf₁₃.nonneg _).lt_of_ne' fun h0 ↦ hq_ne (hz13 h0)
      have hf123_pos : 0 < f₁₂₃ (t.1 + t.2.1 + t.2.2) :=
        (hf₁₂₃.nonneg _).lt_of_ne' fun h0 ↦ hq_ne (hz123 h0)
      have hr_pos : 0 < r t :=
        div_pos (mul_pos (mul_pos (mul_pos hf12_pos hp3_pos) hf13_pos) hp2_pos) hf123_pos
      have hgibbs :=
        Real.sub_le_mul_log_sub_mul_log (hq_nn t) (hr_nn t) fun h ↦ absurd h hr_pos.ne'
      have hlog_q : Real.log (q t) =
          Real.log (p₁ t.1) + Real.log (p₂ t.2.1) + Real.log (p₃ t.2.2) := by
        dsimp [q]
        rw [Real.log_mul (mul_pos hp1_pos hp2_pos).ne' hp3_pos.ne',
          Real.log_mul hp1_pos.ne' hp2_pos.ne']
      have hlog_r : Real.log (r t) =
          Real.log (f₁₂ (t.1 + t.2.1)) + Real.log (p₃ t.2.2) +
            Real.log (f₁₃ (t.1 + t.2.2)) + Real.log (p₂ t.2.1) -
            Real.log (f₁₂₃ (t.1 + t.2.1 + t.2.2)) := by
        dsimp [r]
        rw [Real.log_div (mul_pos (mul_pos (mul_pos hf12_pos hp3_pos) hf13_pos) hp2_pos).ne'
            hf123_pos.ne',
          Real.log_mul (mul_pos (mul_pos hf12_pos hp3_pos) hf13_pos).ne' hp2_pos.ne',
          Real.log_mul (mul_pos hf12_pos hp3_pos).ne' hf13_pos.ne',
          Real.log_mul hf12_pos.ne' hp3_pos.ne']
      rw [hlog_q, hlog_r] at hgibbs
      linarith
  have hL1_int : Integrable
      (fun t : E × E × E ↦ q t * Real.log (p₁ t.1) + q t * Real.log (f₁₂₃ (t.1 + t.2.1 + t.2.2)))
      (vol3 E) := hT1_int.add hT123_int
  have hL2_int : Integrable
      (fun t : E × E × E ↦
        q t * Real.log (f₁₂ (t.1 + t.2.1)) + q t * Real.log (f₁₃ (t.1 + t.2.2)))
      (vol3 E) := hT12_int.add hT13_int
  have hmono := integral_mono_ae (hq_int.sub hr_int) (hL1_int.sub hL2_int) hpt
  have hlhs_val : ∫ t : E × E × E, (q t - r t) ∂(vol3 E) = 0 := by
    rw [integral_sub hq_int hr_int, hq_val, hr_val, sub_self]
  have hrhs_val : ∫ t : E × E × E,
      ((q t * Real.log (p₁ t.1) + q t * Real.log (f₁₂₃ (t.1 + t.2.1 + t.2.2))) -
      (q t * Real.log (f₁₂ (t.1 + t.2.1)) + q t * Real.log (f₁₃ (t.1 + t.2.2)))) ∂(vol3 E) =
      ((∫ x, p₁ x * Real.log (p₁ x)) + ∫ x, f₁₂₃ x * Real.log (f₁₂₃ x)) -
      ((∫ x, f₁₂ x * Real.log (f₁₂ x)) + ∫ x, f₁₃ x * Real.log (f₁₃ x)) := by
    rw [integral_sub hL1_int hL2_int, integral_add hT1_int hT123_int,
      integral_add hT12_int hT13_int, hT1_val, hT123_val, hT12_val, hT13_val]
  change ∫ t : E × E × E, (q t - r t) ∂(vol3 E) ≤
      ∫ t : E × E × E,
        ((q t * Real.log (p₁ t.1) + q t * Real.log (f₁₂₃ (t.1 + t.2.1 + t.2.2))) -
        (q t * Real.log (f₁₂ (t.1 + t.2.1)) + q t * Real.log (f₁₃ (t.1 + t.2.2)))) ∂(vol3 E)
    at hmono
  rw [hlhs_val, hrhs_val] at hmono
  rw [shannonDiffEntropy_def, shannonDiffEntropy_def, shannonDiffEntropy_def,
    shannonDiffEntropy_def]
  linarith

end Submodularity

/-! ### Rapidly Decaying Densities, Independent Random Variables, and Gaussian Witness -/

section GaussianDecayAndRV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Any Lebesgue probability density bounded above by a Gaussian envelope `C * exp (-ε * ‖x‖^2)`
(`C > 0`, `ε > 0`) has integrable entropy integrand `x ↦ f x * Real.log (f x)`. -/
theorem integrable_mul_log_of_gaussianBound {f : E → ℝ} (hf : IsProbabilityDensity f)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hbound : ∀ x : E, f x ≤ C * Real.exp (-ε * ‖x‖ ^ 2)) :
    Integrable (fun x : E ↦ f x * Real.log (f x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ f x * Real.log (f x)) volume :=
    hf.integrable.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        hf.integrable.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  set σ : ℝ := 1 / ε
  have hσ : 0 < σ := one_div_pos.mpr hε
  set K₁ : ℝ := max (Real.log C) 0
  set K₂ : ℝ := 2 * Real.sqrt C * (2 * π * σ) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hdom_int : Integrable (fun x : E ↦ K₁ * f x + K₂ * isotropicGaussianPDF σ x) volume :=
    (hf.integrable.const_mul K₁).add ((integrable_isotropicGaussianPDF σ).const_mul K₂)
  refine hdom_int.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hfx_nn : 0 ≤ f x := hf.nonneg x
  have hfx_le_C : f x ≤ C :=
    (hbound x).trans (mul_le_of_le_one_right hC.le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])))
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le hfx_nn with h0 | hpos
  · rw [← h0, zero_mul, abs_zero]
    exact add_nonneg (mul_nonneg (le_max_right _ _) le_rfl)
      (mul_nonneg (by positivity) (isotropicGaussianPDF_nonneg σ x))
  · by_cases h1 : 1 ≤ f x
    · have hlog_nn : 0 ≤ Real.log (f x) := Real.log_nonneg h1
      have hlog_le : Real.log (f x) ≤ K₁ :=
        (Real.log_le_log hpos hfx_le_C).trans (le_max_left _ _)
      rw [abs_of_nonneg (mul_nonneg hpos.le hlog_nn)]
      have h2 : 0 ≤ K₂ * isotropicGaussianPDF σ x :=
        mul_nonneg (by positivity) (isotropicGaussianPDF_nonneg σ x)
      nlinarith
    · rw [not_le] at h1
      have hlog_np : Real.log (f x) ≤ 0 := Real.log_nonpos hpos.le h1.le
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le hlog_np)]
      have hsq_pos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hpos
      have hlog_inv : -Real.log (f x) ≤ 2 / Real.sqrt (f x) := by
        have hstep := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
        rw [Real.log_inv, Real.log_sqrt hpos.le, inv_eq_one_div] at hstep
        have h2div : 2 * (1 / Real.sqrt (f x)) = 2 / Real.sqrt (f x) := by ring
        linarith
      have hmul_bound : -(f x * Real.log (f x)) ≤ 2 * Real.sqrt (f x) := by
        have h1' : -(f x * Real.log (f x)) = f x * (-Real.log (f x)) := by ring
        rw [h1']
        calc f x * (-Real.log (f x))
            ≤ f x * (2 / Real.sqrt (f x)) := mul_le_mul_of_nonneg_left hlog_inv hpos.le
          _ = 2 * Real.sqrt (f x) := by
              have hsq : Real.sqrt (f x) * Real.sqrt (f x) = f x := Real.mul_self_sqrt hpos.le
              field_simp [hsq_pos.ne']; linarith
      have hsqrt_le : Real.sqrt (f x) ≤ Real.sqrt C * Real.exp (-(ε / 2) * ‖x‖ ^ 2) := by
        calc Real.sqrt (f x)
            ≤ Real.sqrt (C * Real.exp (-ε * ‖x‖ ^ 2)) := Real.sqrt_le_sqrt (hbound x)
          _ = Real.sqrt C * Real.sqrt (Real.exp (-ε * ‖x‖ ^ 2)) := Real.sqrt_mul hC.le _
          _ = Real.sqrt C * Real.exp (-(ε / 2) * ‖x‖ ^ 2) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
              congr 1; ring
      have hgauss_eq : K₂ * isotropicGaussianPDF σ x =
          2 * Real.sqrt C * Real.exp (-(ε / 2) * ‖x‖ ^ 2) := by
        dsimp only [K₂]
        rw [isotropicGaussianPDF_apply hσ, mul_assoc, ← mul_assoc ((2 * π * σ) ^ _),
          ← Real.rpow_add (by positivity : 0 < 2 * π * σ)]
        have hexp0 : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
        rw [hexp0, Real.rpow_zero, one_mul]
        congr 2; dsimp only [σ]; field_simp [hε.ne']
      have hterm1 : 0 ≤ K₁ * f x := mul_nonneg (le_max_right _ _) hpos.le
      rw [hgauss_eq]
      linarith

/-- Convolution of two probability densities with Gaussian upper envelopes again satisfies a
Gaussian upper envelope (with exponent `min ε₁ ε₂ / 4`). -/
theorem densityConv_gaussianBound {f g : E → ℝ} (hf : IsProbabilityDensity f)
    (hg : IsProbabilityDensity g) {C₁ ε₁ C₂ ε₂ : ℝ} (hC₁ : 0 < C₁) (hε₁ : 0 < ε₁)
    (hC₂ : 0 < C₂) (hε₂ : 0 < ε₂)
    (hbf : ∀ x : E, f x ≤ C₁ * Real.exp (-ε₁ * ‖x‖ ^ 2))
    (hbg : ∀ x : E, g x ≤ C₂ * Real.exp (-ε₂ * ‖x‖ ^ 2)) :
    ∃ C > 0, ∃ ε > 0, ∀ x : E, densityConv f g x ≤ C * Real.exp (-ε * ‖x‖ ^ 2) := by
  set ε : ℝ := min ε₁ ε₂ / 4
  have hε : 0 < ε := by positivity
  have hε_le₁ : 4 * ε ≤ ε₁ := by dsimp [ε]; linarith [min_le_left ε₁ ε₂]
  have hε_le₂ : 4 * ε ≤ ε₂ := by dsimp [ε]; linarith [min_le_right ε₁ ε₂]
  refine ⟨C₁ + C₂, by positivity, ε, hε, fun x ↦ ?_⟩
  rw [densityConv_apply]
  have hpt : ∀ y : E, f y * g (x - y) ≤
      (C₁ * g (x - y) + C₂ * f y) * Real.exp (-ε * ‖x‖ ^ 2) := fun y ↦ by
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa [add_sub_cancel] using norm_add_le y (x - y)
    by_cases hy : ‖x‖ / 2 ≤ ‖y‖
    · have hsq : ‖x‖ ^ 2 / 4 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
      have hfy : f y ≤ C₁ * Real.exp (-ε * ‖x‖ ^ 2) :=
        (hbf y).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])) hC₁.le)
      have hterm : f y * g (x - y) ≤ C₁ * g (x - y) * Real.exp (-ε * ‖x‖ ^ 2) := by
        nlinarith [hg.nonneg (x - y)]
      have h2 : 0 ≤ C₂ * f y * Real.exp (-ε * ‖x‖ ^ 2) :=
        mul_nonneg (mul_nonneg hC₂.le (hf.nonneg y)) (Real.exp_pos _).le
      linarith
    · have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith
      have hsq : ‖x‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg (x - y)]
      have hgxy : g (x - y) ≤ C₂ * Real.exp (-ε * ‖x‖ ^ 2) :=
        (hbg (x - y)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x - y‖])) hC₂.le)
      have hterm : f y * g (x - y) ≤ C₂ * f y * Real.exp (-ε * ‖x‖ ^ 2) := by
        nlinarith [hf.nonneg y]
      have h1 : 0 ≤ C₁ * g (x - y) * Real.exp (-ε * ‖x‖ ^ 2) :=
        mul_nonneg (mul_nonneg hC₁.le (hg.nonneg (x - y))) (Real.exp_pos _).le
      linarith
  have hdom_int : Integrable (fun y : E ↦
      (C₁ * g (x - y) + C₂ * f y) * Real.exp (-ε * ‖x‖ ^ 2)) volume :=
    (((hg.integrable.comp_sub_left x).const_mul C₁).add (hf.integrable.const_mul C₂)).mul_const _
  have hfg_int : Integrable (fun y : E ↦ f y * g (x - y)) volume := by
    refine hdom_int.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact hf.integrable.aestronglyMeasurable.mul
        (hg.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    · rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg y) (hg.nonneg (x - y)))]
      exact hpt y
  calc ∫ y : E, f y * g (x - y)
      ≤ ∫ y : E, (C₁ * g (x - y) + C₂ * f y) * Real.exp (-ε * ‖x‖ ^ 2) :=
        integral_mono hfg_int hdom_int hpt
    _ = (C₁ * (∫ y : E, g (x - y)) + C₂ * (∫ y : E, f y)) * Real.exp (-ε * ‖x‖ ^ 2) := by
        rw [integral_mul_const, integral_add ((hg.integrable.comp_sub_left x).const_mul C₁)
          (hf.integrable.const_mul C₂), integral_const_mul, integral_const_mul]
    _ = (C₁ + C₂) * Real.exp (-ε * ‖x‖ ^ 2) := by
        rw [integral_sub_left_eq_self g volume x, hg.integral_eq_one, hf.integral_eq_one]; ring

/-- **Madiman's differential entropy submodularity inequality for rapidly decaying densities**:
when `p₁, p₂, p₃` each admit a Gaussian upper envelope `Cᵢ * exp (-εᵢ * ‖x‖²)`, all convolution
integrability and finite-entropy hypotheses are discharged automatically. -/
theorem shannonDiffEntropy_submodularity_of_gaussianBound {p₁ p₂ p₃ : E → ℝ}
    (hp₁ : IsProbabilityDensity p₁) (hp₂ : IsProbabilityDensity p₂)
    (hp₃ : IsProbabilityDensity p₃)
    (hb₁ : ∃ C > 0, ∃ ε > 0, ∀ x : E, p₁ x ≤ C * Real.exp (-ε * ‖x‖ ^ 2))
    (hb₂ : ∃ C > 0, ∃ ε > 0, ∀ x : E, p₂ x ≤ C * Real.exp (-ε * ‖x‖ ^ 2))
    (hb₃ : ∃ C > 0, ∃ ε > 0, ∀ x : E, p₃ x ≤ C * Real.exp (-ε * ‖x‖ ^ 2)) :
    shannonDiffEntropy (densityConv (densityConv p₁ p₂) p₃) + shannonDiffEntropy p₁ ≤
      shannonDiffEntropy (densityConv p₁ p₂) + shannonDiffEntropy (densityConv p₁ p₃) := by
  rcases hb₁ with ⟨C₁, hC₁, ε₁, hε₁, h₁⟩
  rcases hb₂ with ⟨C₂, hC₂, ε₂, hε₂, h₂⟩
  rcases hb₃ with ⟨C₃, hC₃, ε₃, hε₃, h₃⟩
  have hlog₁ := integrable_mul_log_of_gaussianBound hp₁ hC₁ hε₁ h₁
  obtain ⟨C₁₂, hC₁₂, ε₁₂, hε₁₂, h₁₂⟩ := densityConv_gaussianBound hp₁ hp₂ hC₁ hε₁ hC₂ hε₂ h₁ h₂
  obtain ⟨C₁₃, hC₁₃, ε₁₃, hε₁₃, h₁₃⟩ := densityConv_gaussianBound hp₁ hp₃ hC₁ hε₁ hC₃ hε₃ h₁ h₃
  have hf₁₂ : IsProbabilityDensity (densityConv p₁ p₂) := isProbabilityDensity_densityConv hp₁ hp₂
  have hf₁₃ : IsProbabilityDensity (densityConv p₁ p₃) := isProbabilityDensity_densityConv hp₁ hp₃
  obtain ⟨C₁₂₃, hC₁₂₃, ε₁₂₃, hε₁₂₃, h₁₂₃⟩ :=
    densityConv_gaussianBound hf₁₂ hp₃ hC₁₂ hε₁₂ hC₃ hε₃ h₁₂ h₃
  have hf₁₂₃ : IsProbabilityDensity (densityConv (densityConv p₁ p₂) p₃) :=
    isProbabilityDensity_densityConv hf₁₂ hp₃
  exact shannonDiffEntropy_submodularity hp₁ hp₂ hp₃ hlog₁
    (integrable_mul_log_of_gaussianBound hf₁₂ hC₁₂ hε₁₂ h₁₂)
    (integrable_mul_log_of_gaussianBound hf₁₃ hC₁₃ hε₁₃ h₁₃)
    (integrable_mul_log_of_gaussianBound hf₁₂₃ hC₁₂₃ hε₁₂₃ h₁₂₃)

/-- Helper identifying the a.e. densities of pairwise and triple sums of three mutually
independent `E`-valued random variables whose laws have Lebesgue densities `p 0, p 1, p 2`. -/
private lemma ae_eq_densityConv_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ i : Fin 3, AEMeasurable (X i) P)
    {p : Fin 3 → E → ℝ} (hp : ∀ i : Fin 3, IsProbabilityDensity (p i))
    (hlaw : ∀ i : Fin 3, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    {q₁₂ q₁₃ q₁₂₃ : E → ℝ}
    (hq₁₂ : IsProbabilityDensity q₁₂) (hq₁₃ : IsProbabilityDensity q₁₃)
    (hq₁₂₃ : IsProbabilityDensity q₁₂₃)
    (hlaw₁₂ : P.map (fun ω ↦ X 0 ω + X 1 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂ x))
    (hlaw₁₃ : P.map (fun ω ↦ X 0 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₃ x))
    (hlaw₁₂₃ : P.map (fun ω ↦ X 0 ω + X 1 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂₃ x)) :
    q₁₂ =ᵐ[volume] densityConv (p 0) (p 1) ∧
    q₁₃ =ᵐ[volume] densityConv (p 0) (p 2) ∧
    q₁₂₃ =ᵐ[volume] densityConv (densityConv (p 0) (p 1)) (p 2) := by
  have hwd_ae : ∀ {f g : E → ℝ}, IsProbabilityDensity f → IsProbabilityDensity g →
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) → f =ᵐ[volume] g := by
    intro f g hf hg hwd
    have hae := (withDensity_eq_iff_of_sigmaFinite
      hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hg.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp hwd
    exact hae.mono fun x hx ↦ by
      dsimp only at hx
      exact (ENNReal.ofReal_eq_ofReal_iff (hf.nonneg x) (hg.nonneg x)).mp hx
  have hHasLaw (i : Fin 3) :
      ProbabilityTheory.HasLaw (X i) (volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) P :=
    ⟨hX_meas i, hlaw i⟩
  have hprob (i : Fin 3) :
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) :=
    (hp i).isProbabilityMeasure_withDensity
  have h01 : X 0 ⟂ᵢ[P] X 1 := hIndep.indepFun (by decide)
  have h02 : X 0 ⟂ᵢ[P] X 2 := hIndep.indepFun (by decide)
  have hlaw_conv12 : P.map (fun ω ↦ X 0 ω + X 1 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (densityConv (p 0) (p 1) x) := by
    have hl := h01.hasLaw_fun_add (hHasLaw 0) (hHasLaw 1)
    rw [hl.map_eq, withDensity_densityConv (hp 0) (hp 1)]
  have hlaw_conv13 : P.map (fun ω ↦ X 0 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (densityConv (p 0) (p 2) x) := by
    have hl := h02.hasLaw_fun_add (hHasLaw 0) (hHasLaw 2)
    rw [hl.map_eq, withDensity_densityConv (hp 0) (hp 2)]
  have hlaw_conv123 : P.map (fun ω ↦ X 0 ω + X 1 ω + X 2 ω) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (densityConv (densityConv (p 0) (p 1)) (p 2) x) := by
    let μ : Fin 3 → Measure E := fun i ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p i x)
    have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := hprob
    have hinit_prob : ∀ i : Fin 2, IsProbabilityMeasure (Fin.init μ i) :=
      fun i ↦ hμ_prob i.castSucc
    have hsum := hasLaw_sum_of_iIndepFun hIndep hHasLaw
    have hfun : (fun ω ↦ ∑ i : Fin 3, X i ω) = fun ω ↦ X 0 ω + X 1 ω + X 2 ω := by
      funext ω; simp [Fin.sum_univ_three]
    have hpi : piMeasureConv μ = (μ 0 ∗ μ 1) ∗ μ 2 := by
      rw [piMeasureConv_fin_succ_succ μ, piMeasureConv_fin_two (Fin.init μ)]
      rfl
    rw [← hfun, hsum.map_eq]
    change piMeasureConv μ = _
    rw [hpi]
    dsimp only [μ]
    rw [withDensity_densityConv (hp 0) (hp 1),
      withDensity_densityConv (isProbabilityDensity_densityConv (hp 0) (hp 1)) (hp 2)]
  exact ⟨hwd_ae hq₁₂ (isProbabilityDensity_densityConv (hp 0) (hp 1))
      (hlaw₁₂.symm.trans hlaw_conv12),
    hwd_ae hq₁₃ (isProbabilityDensity_densityConv (hp 0) (hp 2))
      (hlaw₁₃.symm.trans hlaw_conv13),
    hwd_ae hq₁₂₃
      (isProbabilityDensity_densityConv (isProbabilityDensity_densityConv (hp 0) (hp 1)) (hp 2))
      (hlaw₁₂₃.symm.trans hlaw_conv123)⟩

/-- **Independent random-variable formulation of Madiman's submodularity inequality**:
if `X : Fin 3 → Ω → E` are mutually independent random variables under a measure `P` (necessarily
a probability measure since `P.map (X 0)` has total mass `1`) whose marginal laws have Lebesgue
probability densities `p 0, p 1, p 2` (and the sum laws of `X 0 + X 1`, `X 0 + X 2`,
`X 0 + X 1 + X 2` have Lebesgue densities `q₁₂, q₁₃, q₁₂₃` with finite entropy), then
`shannonDiffEntropy q₁₂₃ + shannonDiffEntropy (p 0) ≤`
`shannonDiffEntropy q₁₂ + shannonDiffEntropy q₁₃`. -/
theorem shannonDiffEntropy_submodularity_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ i : Fin 3, AEMeasurable (X i) P)
    {p : Fin 3 → E → ℝ} (hp : ∀ i : Fin 3, IsProbabilityDensity (p i))
    (hlaw : ∀ i : Fin 3, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    {q₁₂ q₁₃ q₁₂₃ : E → ℝ}
    (hq₁₂ : IsProbabilityDensity q₁₂) (hq₁₃ : IsProbabilityDensity q₁₃)
    (hq₁₂₃ : IsProbabilityDensity q₁₂₃)
    (hlaw₁₂ : P.map (fun ω ↦ X 0 ω + X 1 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂ x))
    (hlaw₁₃ : P.map (fun ω ↦ X 0 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₃ x))
    (hlaw₁₂₃ : P.map (fun ω ↦ X 0 ω + X 1 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂₃ x))
    (hlog₀ : Integrable (fun x ↦ p 0 x * Real.log (p 0 x)) volume)
    (hlog₁₂ : Integrable (fun x ↦ q₁₂ x * Real.log (q₁₂ x)) volume)
    (hlog₁₃ : Integrable (fun x ↦ q₁₃ x * Real.log (q₁₃ x)) volume)
    (hlog₁₂₃ : Integrable (fun x ↦ q₁₂₃ x * Real.log (q₁₂₃ x)) volume) :
    shannonDiffEntropy q₁₂₃ + shannonDiffEntropy (p 0) ≤
      shannonDiffEntropy q₁₂ + shannonDiffEntropy q₁₃ := by
  obtain ⟨hq12_ae, hq13_ae, hq123_ae⟩ := ae_eq_densityConv_of_iIndepFun hIndep hX_meas hp hlaw
    hq₁₂ hq₁₃ hq₁₂₃ hlaw₁₂ hlaw₁₃ hlaw₁₂₃
  rw [shannonDiffEntropy_congr_ae hq123_ae, shannonDiffEntropy_congr_ae hq12_ae,
    shannonDiffEntropy_congr_ae hq13_ae]
  exact shannonDiffEntropy_submodularity (hp 0) (hp 1) (hp 2) hlog₀
    (hlog₁₂.congr (hq12_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
    (hlog₁₃.congr (hq13_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
    (hlog₁₂₃.congr (hq123_ae.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- **Independent random-variable formulation under Gaussian upper envelopes**:
when three mutually independent `E`-valued random variables `X 0, X 1, X 2` under a measure `P`
have marginal Lebesgue densities `p 0, p 1, p 2` bounded above by Gaussian envelopes, any
densities `q₁₂, q₁₃, q₁₂₃` of `X 0 + X 1`, `X 0 + X 2`, and `X 0 + X 1 + X 2` automatically
satisfy finite-entropy integrability and Madiman's submodularity inequality. -/
theorem shannonDiffEntropy_submodularity_iIndepFun_of_gaussianBound {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ i : Fin 3, AEMeasurable (X i) P)
    {p : Fin 3 → E → ℝ} (hp : ∀ i : Fin 3, IsProbabilityDensity (p i))
    (hbound : ∀ i : Fin 3, ∃ C > 0, ∃ ε > 0, ∀ x : E, p i x ≤ C * Real.exp (-ε * ‖x‖ ^ 2))
    (hlaw : ∀ i : Fin 3, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    {q₁₂ q₁₃ q₁₂₃ : E → ℝ}
    (hq₁₂ : IsProbabilityDensity q₁₂) (hq₁₃ : IsProbabilityDensity q₁₃)
    (hq₁₂₃ : IsProbabilityDensity q₁₂₃)
    (hlaw₁₂ : P.map (fun ω ↦ X 0 ω + X 1 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂ x))
    (hlaw₁₃ : P.map (fun ω ↦ X 0 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₃ x))
    (hlaw₁₂₃ : P.map (fun ω ↦ X 0 ω + X 1 ω + X 2 ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (q₁₂₃ x)) :
    shannonDiffEntropy q₁₂₃ + shannonDiffEntropy (p 0) ≤
      shannonDiffEntropy q₁₂ + shannonDiffEntropy q₁₃ := by
  obtain ⟨hq12_ae, hq13_ae, hq123_ae⟩ := ae_eq_densityConv_of_iIndepFun hIndep hX_meas hp hlaw
    hq₁₂ hq₁₃ hq₁₂₃ hlaw₁₂ hlaw₁₃ hlaw₁₂₃
  rw [shannonDiffEntropy_congr_ae hq123_ae, shannonDiffEntropy_congr_ae hq12_ae,
    shannonDiffEntropy_congr_ae hq13_ae]
  exact shannonDiffEntropy_submodularity_of_gaussianBound (hp 0) (hp 1) (hp 2)
    (hbound 0) (hbound 1) (hbound 2)

/-- **Non-trivial Gaussian witness showing strict submodularity**:
for isotropic Gaussian densities with variances `σ₁, σ₂, σ₃ > 0` in positive dimension `n > 0`,
`shannonDiffEntropy (densityConv (densityConv M_{σ₁} M_{σ₂}) M_{σ₃}) +`
`shannonDiffEntropy M_{σ₁} <`
`shannonDiffEntropy (densityConv M_{σ₁} M_{σ₂}) + shannonDiffEntropy (densityConv M_{σ₁} M_{σ₃})`.
-/
theorem shannonDiffEntropy_submodularity_isotropicGaussianPDF_lt
    (hdim : 0 < Module.finrank ℝ E) {σ₁ σ₂ σ₃ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hσ₃ : 0 < σ₃) :
    shannonDiffEntropy
        (densityConv (densityConv (isotropicGaussianPDF σ₁ : E → ℝ) (isotropicGaussianPDF σ₂))
          (isotropicGaussianPDF σ₃)) +
      shannonDiffEntropy (isotropicGaussianPDF σ₁ : E → ℝ) <
      shannonDiffEntropy
          (densityConv (isotropicGaussianPDF σ₁ : E → ℝ) (isotropicGaussianPDF σ₂)) +
        shannonDiffEntropy
          (densityConv (isotropicGaussianPDF σ₁ : E → ℝ) (isotropicGaussianPDF σ₃)) := by
  rw [densityConv_isotropicGaussianPDF hσ₁ hσ₂, densityConv_isotropicGaussianPDF hσ₁ hσ₃,
    densityConv_isotropicGaussianPDF (add_pos hσ₁ hσ₂) hσ₃,
    shannonDiffEntropy_isotropicGaussianPDF (add_pos (add_pos hσ₁ hσ₂) hσ₃),
    shannonDiffEntropy_isotropicGaussianPDF hσ₁,
    shannonDiffEntropy_isotropicGaussianPDF (add_pos hσ₁ hσ₂),
    shannonDiffEntropy_isotropicGaussianPDF (add_pos hσ₁ hσ₃)]
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) / 2 := by positivity
  rw [← mul_add, ← mul_add, mul_lt_mul_iff_right₀ hn_pos,
    ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_lt_log (by positivity) ?_
  have hprod : (σ₁ + σ₂ + σ₃) * σ₁ < (σ₁ + σ₂) * (σ₁ + σ₃) := by nlinarith
  have hc : 0 < (2 * π * Real.exp 1) ^ 2 := by positivity
  nlinarith

end GaussianDecayAndRV

end InformationTheory
