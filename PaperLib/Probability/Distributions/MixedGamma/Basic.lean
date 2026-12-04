module

public import PaperLib.Probability.Distributions.GammaConvolution
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Mixed Gamma and Mixed Erlang Distributions

Measure-theoretic foundations of mixed Gamma laws `ProbabilityTheory.mixedGammaMeasure ν θ`
(mixing the shape `α` of `ProbabilityTheory.gammaScaleMeasure α θ` against `ν` at scale `θ > 0`)
and their countable and finite Erlang specializations (`ProbabilityTheory.mixedErlangMeasure` and
`ProbabilityTheory.finMixedErlangMeasure`).

## Main declarations

* `ProbabilityTheory.mixedGammaMeasure`: shape mixture `ν.bind (fun α ↦ gammaScaleMeasure α θ)`
  with measurability, probability, positive support, Dirac, and scaling API.
* `ProbabilityTheory.mixedGammaPDF`, `ProbabilityTheory.mixedGammaPDFReal`: extended and real
  densities, integral formula, `withDensity` presentation, and `HasPDF` transfer.
* `ProbabilityTheory.cdf_mixedGammaMeasure`, `ProbabilityTheory.charFun_mixedGammaMeasure`,
  `ProbabilityTheory.laplace_mixedGammaMeasure`, `ProbabilityTheory.mgf_id_mixedGammaMeasure`:
  CDF (`TauCeti.regularizedGamma`), characteristic function, Laplace transform, and MGF.
* `ProbabilityTheory.integral_indicator_Ico_pow_gammaScaleMeasure`,
  `ProbabilityTheory.integral_indicator_Ici_pow_gammaScaleMeasure`,
  `ProbabilityTheory.integrable_pow_mixedGammaMeasure`,
  `ProbabilityTheory.integral_pow_mixedGammaMeasure`,
  `ProbabilityTheory.integral_indicator_Ico_pow_mixedGammaMeasure`,
  `ProbabilityTheory.integral_indicator_Ici_pow_mixedGammaMeasure`: raw and boxed moments.
* `ProbabilityTheory.erlangMixingMeasure`, `ProbabilityTheory.finErlangMixingMeasure`,
  `ProbabilityTheory.mixedErlangMeasure`, `ProbabilityTheory.finMixedErlangMeasure`,
  `ProbabilityTheory.finMixedErlangPDFReal`: countable/finite mixed Erlang laws,
  `TauCeti.Probability.finiteMixtureMeasure` bridge, density, CDF, and boxed/raw moments.
* Positive 2-component Erlang and negative zero-support/negative-scale sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Private Helpers -/

private lemma ae_pos_of_Iic_zero {ν : Measure ℝ} (hν : ν (Iic 0) = 0) : ∀ᵐ α ∂ν, 0 < α :=
  ae_iff.mpr (measure_mono_null (fun _ hα ↦ not_lt.mp hα) hν)

private lemma gammaPDFReal_of_neg_aux {a r x : ℝ} (hx : x < 0) : gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)]

private lemma measurable_gammaPDF_param (θ x : ℝ) :
    Measurable fun α : ℝ ↦ gammaPDF α θ⁻¹ x :=
  TauCeti.Probability.measurable_uncurry_gammaPDF.comp
    ((measurable_id.prodMk measurable_const).prodMk measurable_const)

private lemma measurable_gammaPDF_uncurry (θ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gammaPDF p.1 θ⁻¹ p.2) :=
  TauCeti.Probability.measurable_uncurry_gammaPDF.comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

private lemma gammaScaleMeasure_ae_eq_withDensity (ν : Measure ℝ) (θ : ℝ) :
    (fun α ↦ gammaScaleMeasure α θ) =ᵐ[ν] fun α ↦ volume.withDensity (gammaPDF α θ⁻¹) :=
  ae_of_all _ fun α ↦ by dsimp only; rw [gammaScaleMeasure_def, gammaMeasure]

private lemma gammaPDFReal_mul_pow {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    gammaPDFReal α θ⁻¹ x * x ^ k =
      (θ ^ k * (Real.Gamma (α + k) / Real.Gamma α)) * gammaPDFReal (α + k) θ⁻¹ x := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have hpow : x ^ (α - 1) * x ^ k = x ^ (α + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_add hx]; congr 1; ring
  have hrpow : (θ⁻¹) ^ (α + (k : ℝ)) = (θ⁻¹) ^ α * (θ⁻¹) ^ k := by
    rw [Real.rpow_add (inv_pos.mpr hθ), Real.rpow_natCast]
  have hG1 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hG2 : Real.Gamma (α + k) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  rw [hrpow, ← hpow, inv_pow]; field_simp

private lemma gammaPDFReal_mul_pow_ae {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ) :
    (fun x : ℝ ↦ gammaPDFReal α θ⁻¹ x * x ^ k) =ᵐ[volume]
      fun x : ℝ ↦ (θ ^ k * (Real.Gamma (α + k) / Real.Gamma α)) *
        gammaPDFReal (α + k) θ⁻¹ x := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp [gammaPDFReal_of_neg_aux hx]
  · exact gammaPDFReal_mul_pow hα hθ k hx

private lemma nat_gamma_ratio_eq_factorial {i k : ℕ} :
    Real.Gamma (((i : ℕ) + 1 : ℝ) + k) / Real.Gamma ((i : ℕ) + 1 : ℝ) =
      ((i + k).factorial : ℝ) / (i.factorial : ℝ) := by
  have h1 : (((i : ℕ) + 1 : ℝ) + k) = ((i + k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((i : ℕ) + 1 : ℝ) = ((i : ℕ) : ℝ) + 1 := rfl
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-! ### Section 1: General Mixed Gamma Laws -/

section MixedGamma

/-- The mixed Gamma law mixing the shape `α` of `gammaScaleMeasure α θ` against `ν` at scale `θ`. -/
def mixedGammaMeasure (ν : Measure ℝ) (θ : ℝ) : Measure ℝ := ν.bind (fun α ↦ gammaScaleMeasure α θ)

/-- Definitional unfolding of `mixedGammaMeasure` as a kernel bind. -/
theorem mixedGammaMeasure_def (ν : Measure ℝ) (θ : ℝ) :
    mixedGammaMeasure ν θ = ν.bind (fun α ↦ gammaScaleMeasure α θ) := rfl

/-- Joint measurability of `gammaScaleMeasure` in its shape and scale parameters. -/
@[fun_prop]
theorem measurable_gammaScaleMeasure : Measurable fun p : ℝ × ℝ ↦ gammaScaleMeasure p.1 p.2 := by
  have hm : Measurable fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2⁻¹ :=
    Measurable.comp (g := fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2)
      (f := fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) TauCeti.Probability.measurable_gammaMeasure
      (measurable_fst.prodMk measurable_snd.inv)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h1 : (fun p : ℝ × ℝ ↦ gammaScaleMeasure p.1 p.2 s) =
      fun p : ℝ × ℝ ↦ gammaMeasure p.1 p.2⁻¹ s :=
    funext fun p ↦ congrArg (fun μ : Measure ℝ ↦ μ s) (gammaScaleMeasure_def p.1 p.2)
  rw [h1]; exact (Measure.measurable_coe hs).comp hm

/-- `mixedGammaMeasure ν θ` is a probability measure when `ν` is supported on `(0, ∞)` and `0 < θ`.
-/
theorem isProbabilityMeasure_mixedGammaMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (mixedGammaMeasure ν θ) :=
  isProbabilityMeasure_bind (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable
    ((ae_pos_of_Iic_zero hν).mono fun _ hα ↦ isProbabilityMeasure_gammaScaleMeasure hα hθ)

/-- If `ν` is a finite measure on `(0, ∞)` and `0 < θ`, then `mixedGammaMeasure ν θ` is finite. -/
theorem isFiniteMeasure_mixedGammaMeasure {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) : IsFiniteMeasure (mixedGammaMeasure ν θ) := by
  refine ⟨?_⟩
  rw [mixedGammaMeasure_def, Measure.bind_apply MeasurableSet.univ
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable,
    lintegral_congr_ae ((ae_pos_of_Iic_zero hν).mono fun α hα ↦
      (isProbabilityMeasure_gammaScaleMeasure hα hθ).measure_univ), lintegral_one]
  exact measure_lt_top ν univ

/-- Every `mixedGammaMeasure ν θ` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem mixedGammaMeasure_Iic_zero (ν : Measure ℝ) (θ : ℝ) :
    mixedGammaMeasure ν θ (Iic 0) = 0 := by
  rw [mixedGammaMeasure_def, Measure.bind_apply measurableSet_Iic
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable]
  simp [gammaScaleMeasure_Iic_zero]

/-- Mixing `gammaScaleMeasure · θ` against `Measure.dirac α` recovers `gammaScaleMeasure α θ`. -/
@[simp]
theorem mixedGammaMeasure_dirac (α θ : ℝ) :
    mixedGammaMeasure (Measure.dirac α) θ = gammaScaleMeasure α θ :=
  Measure.dirac_bind (by fun_prop) α

/-- Positive scaling of `mixedGammaMeasure ν θ` by `a > 0` scales the parameter `θ` to `a * θ`. -/
@[simp]
theorem mixedGammaMeasure_map_const_mul (ν : Measure ℝ) (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    (mixedGammaMeasure ν θ).map (a * ·) = mixedGammaMeasure ν (a * θ) := by
  have hmul : Measurable (fun x : ℝ ↦ a * x) := measurable_const_mul a
  ext s hs
  rw [Measure.map_apply hmul hs, mixedGammaMeasure_def, mixedGammaMeasure_def,
    Measure.bind_apply (hmul hs)
      (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable,
    Measure.bind_apply hs
      (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α (a * θ)).aemeasurable]
  refine lintegral_congr fun α ↦ ?_
  rw [← gammaScaleMeasure_map_const_mul (b := α) (c := θ) ha, Measure.map_apply hmul hs]

end MixedGamma

/-! ### Section 2: Densities, CDF, and Integral Transforms -/

section DensityCdfTransforms

/-- The `ℝ≥0∞`-valued Lebesgue density of `mixedGammaMeasure ν θ`. -/
def mixedGammaPDF (ν : Measure ℝ) (θ x : ℝ) : ℝ≥0∞ := ∫⁻ α, gammaPDF α θ⁻¹ x ∂ν

/-- Definitional unfolding of `mixedGammaPDF` as a function of `x`. -/
theorem mixedGammaPDF_def (ν : Measure ℝ) (θ : ℝ) :
    mixedGammaPDF ν θ = fun x ↦ ∫⁻ α, gammaPDF α θ⁻¹ x ∂ν := rfl

/-- Pointwise evaluation of `mixedGammaPDF`. -/
theorem mixedGammaPDF_apply (ν : Measure ℝ) (θ x : ℝ) :
    mixedGammaPDF ν θ x = ∫⁻ α, gammaPDF α θ⁻¹ x ∂ν := rfl

/-- Measurability of `mixedGammaPDF ν θ` for any s-finite mixing measure `ν`. -/
@[fun_prop]
theorem measurable_mixedGammaPDF (ν : Measure ℝ) [SFinite ν] (θ : ℝ) :
    Measurable (mixedGammaPDF ν θ) := by
  simpa only [mixedGammaPDF_def] using (measurable_gammaPDF_uncurry θ).lintegral_prod_left'

/-- `mixedGammaPDF ν θ` vanishes on the negative half-line. -/
@[simp]
theorem mixedGammaPDF_of_neg (ν : Measure ℝ) (θ : ℝ) {x : ℝ} (hx : x < 0) :
    mixedGammaPDF ν θ x = 0 := by simp [mixedGammaPDF_apply, gammaPDF_of_neg hx]

/-- The real-valued Lebesgue density of `mixedGammaMeasure ν θ`. -/
def mixedGammaPDFReal (ν : Measure ℝ) (θ x : ℝ) : ℝ := (mixedGammaPDF ν θ x).toReal

/-- Definitional unfolding of `mixedGammaPDFReal` as a function of `x`. -/
theorem mixedGammaPDFReal_def (ν : Measure ℝ) (θ : ℝ) :
    mixedGammaPDFReal ν θ = fun x ↦ (mixedGammaPDF ν θ x).toReal := rfl

/-- Pointwise evaluation of `mixedGammaPDFReal`. -/
theorem mixedGammaPDFReal_apply (ν : Measure ℝ) (θ x : ℝ) :
    mixedGammaPDFReal ν θ x = (mixedGammaPDF ν θ x).toReal := rfl

/-- Measurability of `mixedGammaPDFReal ν θ` for any s-finite mixing measure `ν`. -/
@[fun_prop]
theorem measurable_mixedGammaPDFReal (ν : Measure ℝ) [SFinite ν] (θ : ℝ) :
    Measurable (mixedGammaPDFReal ν θ) := (measurable_mixedGammaPDF ν θ).ennreal_toReal

/-- `mixedGammaPDFReal` is nonnegative everywhere. -/
theorem mixedGammaPDFReal_nonneg (ν : Measure ℝ) (θ x : ℝ) :
    0 ≤ mixedGammaPDFReal ν θ x := ENNReal.toReal_nonneg

/-- `mixedGammaPDFReal ν θ` vanishes on the negative half-line. -/
@[simp]
theorem mixedGammaPDFReal_of_neg (ν : Measure ℝ) (θ : ℝ) {x : ℝ} (hx : x < 0) :
    mixedGammaPDFReal ν θ x = 0 := by
  rw [mixedGammaPDFReal_apply, mixedGammaPDF_of_neg ν θ hx, ENNReal.toReal_zero]

/-- Integral representation of `mixedGammaPDFReal ν θ x` when `ν` is carried by `(0, ∞)`,
`0 < θ`, and `α ↦ gammaPDFReal α θ⁻¹ x` is `ν`-integrable. -/
theorem mixedGammaPDFReal_eq_integral_of_integrable {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hint : Integrable (fun α ↦ gammaPDFReal α θ⁻¹ x) ν) :
    mixedGammaPDFReal ν θ x = ∫ α, gammaPDFReal α θ⁻¹ x ∂ν := by
  have hnn : 0 ≤ᵐ[ν] fun α ↦ gammaPDFReal α θ⁻¹ x :=
    (ae_pos_of_Iic_zero hν).mono fun α hα ↦ gammaPDFReal_nonneg hα (inv_pos.mpr hθ) x
  have hlint : mixedGammaPDF ν θ x = ENNReal.ofReal (∫ α, gammaPDFReal α θ⁻¹ x ∂ν) := by
    rw [mixedGammaPDF_apply]; simp_rw [gammaPDF]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  rw [mixedGammaPDFReal_apply, hlint, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Presentation of `mixedGammaMeasure ν θ` as `volume.withDensity (mixedGammaPDF ν θ)`. -/
theorem mixedGammaMeasure_eq_withDensity (ν : Measure ℝ) [SFinite ν] (θ : ℝ) :
    mixedGammaMeasure ν θ = volume.withDensity (mixedGammaPDF ν θ) := by
  have hbind := Measure.bind_withDensity ν volume (f := fun α x ↦ gammaPDF α θ⁻¹ x)
    (measurable_gammaPDF_uncurry θ)
  simpa only [mixedGammaMeasure_def, gammaScaleMeasure_def, gammaMeasure,
    mixedGammaPDF_def] using hbind

/-- Presentation of `mixedGammaMeasure ν θ` via `ENNReal.ofReal ∘ mixedGammaPDFReal ν θ` when `ν`
is finite on `(0, ∞)` and `0 < θ`. -/
theorem mixedGammaMeasure_eq_withDensity_ofReal {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    mixedGammaMeasure ν θ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (mixedGammaPDFReal ν θ x)) := by
  have _ : IsFiniteMeasure (mixedGammaMeasure ν θ) := isFiniteMeasure_mixedGammaMeasure hν hθ
  have hlt : ∫⁻ x, mixedGammaPDF ν θ x ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← mixedGammaMeasure_eq_withDensity]; exact measure_ne_top _ _
  have hae : mixedGammaPDF ν θ =ᵐ[volume] fun x ↦ ENNReal.ofReal (mixedGammaPDFReal ν θ x) :=
    (ae_lt_top (measurable_mixedGammaPDF ν θ) hlt).mono fun x hx ↦ by
      dsimp only; rw [mixedGammaPDFReal_apply, ENNReal.ofReal_toReal hx.ne]
  rw [mixedGammaMeasure_eq_withDensity, withDensity_congr_ae hae]

/-- Every `mixedGammaMeasure ν θ` with an s-finite mixing measure has null singletons. -/
instance nullSingletonClass_mixedGammaMeasure (ν : Measure ℝ) [SFinite ν] (θ : ℝ) :
    NullSingletonClass (mixedGammaMeasure ν θ) := by
  rw [mixedGammaMeasure_eq_withDensity]; infer_instance

/-- A random variable distributed as `mixedGammaMeasure ν θ` (`[SFinite ν]`) has a density. -/
theorem hasPDF_of_hasLaw_mixedGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} [SFinite ν] {θ : ℝ} {X : Ω → ℝ}
    (hX : HasLaw X (mixedGammaMeasure ν θ) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_bind_withDensity (measurable_gammaPDF_uncurry θ)
    (gammaScaleMeasure_ae_eq_withDensity ν θ) hX

/-- Cumulative distribution function of `gammaScaleMeasure α θ` (`0 < α`, `0 < θ`). -/
@[simp]
theorem cdf_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (x : ℝ) :
    cdf (gammaScaleMeasure α θ) x = TauCeti.regularizedGamma α (x / θ) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.cdf_gammaMeasure_eq hα (inv_pos.mpr hθ) x,
    inv_mul_eq_div]

/-- The cumulative distribution function of `mixedGammaMeasure ν θ` for a probability mixing
measure `ν` on `(0, ∞)` and `0 < θ`. -/
theorem cdf_mixedGammaMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    cdf (mixedGammaMeasure ν θ) x = ∫ α, TauCeti.regularizedGamma α (x / θ) ∂ν := by
  have hprob : ∀ᵐ α ∂ν, IsProbabilityMeasure (gammaScaleMeasure α θ) :=
    (ae_pos_of_Iic_zero hν).mono fun _ hα ↦ isProbabilityMeasure_gammaScaleMeasure hα hθ
  rw [mixedGammaMeasure_def, Measure.cdf_bind ν (fun α ↦ gammaScaleMeasure α θ)
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable hprob x]
  exact integral_congr_ae ((ae_pos_of_Iic_zero hν).mono fun α hα ↦ cdf_gammaScaleMeasure hα hθ x)

/-- The characteristic function of `mixedGammaMeasure ν θ` for a finite mixing measure `ν` on
`(0, ∞)` and `0 < θ`. -/
theorem charFun_mixedGammaMeasure {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iic 0) = 0) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    charFun (mixedGammaMeasure ν θ) t =
      ∫ α, (1 - Complex.I * (t : ℂ) * (θ : ℂ)) ^ (-(α : ℂ)) ∂ν := by
  have hfin : IsFiniteMeasure (ν.bind fun α ↦ gammaScaleMeasure α θ) := by
    rw [← mixedGammaMeasure_def]; exact isFiniteMeasure_mixedGammaMeasure hν hθ
  rw [mixedGammaMeasure_def, Measure.charFun_bind ν
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable t]
  exact integral_congr_ae
    ((ae_pos_of_Iic_zero hν).mono fun α hα ↦ charFun_gammaScaleMeasure hα hθ t)

/-- The real Laplace transform of `mixedGammaMeasure ν θ` at `lam ≥ 0` for a finite mixing
measure `ν` on `(0, ∞)` and `0 < θ`. -/
theorem laplace_mixedGammaMeasure {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iic 0) = 0) {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 ≤ lam) :
    ∫ x, Real.exp (-(lam * x)) ∂mixedGammaMeasure ν θ =
      ∫ α, (1 + lam * θ) ^ (-α) ∂ν := by
  have _ : IsFiniteMeasure (mixedGammaMeasure ν θ) := isFiniteMeasure_mixedGammaMeasure hν hθ
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(lam * x))) (mixedGammaMeasure ν θ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_pos_of_Iic_zero (mixedGammaMeasure_Iic_zero ν θ)] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam hx.le))
  rw [mixedGammaMeasure_def, Measure.integral_bind
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable hint]
  exact integral_congr_ae ((ae_pos_of_Iic_zero hν).mono fun α hα ↦
    laplace_gammaScaleMeasure hα hθ (by linarith [inv_pos.mpr hθ]))

/-- Exponential integrability under `mixedGammaMeasure ν θ` for `t < θ⁻¹` when
`α ↦ (1 - θ * t) ^ (-α)` is `ν`-integrable. -/
theorem integrable_exp_mul_id_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ t : ℝ} (hθ : 0 < θ) (ht : t < θ⁻¹)
    (hint : Integrable (fun α ↦ (1 - θ * t) ^ (-α)) ν) :
    Integrable (fun x ↦ Real.exp (t * x)) (mixedGammaMeasure ν θ) := by
  rw [mixedGammaMeasure_def, Measure.integrable_bind_iff (by fun_prop) (by fun_prop)]
  refine ⟨(ae_pos_of_Iic_zero hν).mono fun α hα ↦ ?_, hint.congr ?_⟩
  · rw [gammaScaleMeasure_def]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα (inv_pos.mpr hθ) ht
  · filter_upwards [ae_pos_of_Iic_zero hν] with α hα
    have hmgf := mgf_id_gammaScaleMeasure hα hθ ht
    rw [mgf] at hmgf
    simpa only [id_eq, Real.norm_of_nonneg (Real.exp_pos _).le] using hmgf.symm

/-- Moment-generating function of `mixedGammaMeasure ν θ` for `t < θ⁻¹` when
`α ↦ (1 - θ * t) ^ (-α)` is `ν`-integrable. -/
theorem mgf_id_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ t : ℝ} (hθ : 0 < θ) (ht : t < θ⁻¹)
    (hint : Integrable (fun α ↦ (1 - θ * t) ^ (-α)) ν) :
    mgf id (mixedGammaMeasure ν θ) t = ∫ α, (1 - θ * t) ^ (-α) ∂ν := by
  rw [mgf, mixedGammaMeasure_def, Measure.integral_bind
    (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable]
  · refine integral_congr_ae ?_
    filter_upwards [ae_pos_of_Iic_zero hν] with α hα
    have hmgf := mgf_id_gammaScaleMeasure hα hθ ht
    rw [mgf] at hmgf
    exact hmgf
  · simpa only [id_eq, ← mixedGammaMeasure_def] using
      integrable_exp_mul_id_mixedGammaMeasure hν hθ ht hint

end DensityCdfTransforms

/-! ### Section 3: Boxed and Raw Moments -/

section Moments

/-- The `k`-th raw moment of `gammaScaleMeasure α θ` is `θ ^ k * (Γ(α + k) / Γ(α))`. -/
theorem integral_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ) :
    ∫ x, x ^ k ∂gammaScaleMeasure α θ = θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) := by
  rw [gammaScaleMeasure_def, TauCeti.Probability.integral_pow_gammaMeasure hα (inv_pos.mpr hθ) k,
    inv_pow, div_mul_eq_div_div, div_inv_eq_mul]; ring

/-- General measurable-set `k`-th moment identity for `gammaScaleMeasure α θ`. -/
theorem integral_set_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, x ^ k ∂gammaScaleMeasure α θ =
      θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) * (gammaScaleMeasure (α + k) θ).real s := by
  have hαk : 0 < α + k := by positivity
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hmeas_ind : ∫ x in s, x ^ k ∂gammaScaleMeasure α θ =
      ∫ x, gammaPDFReal α θ⁻¹ x * s.indicator (fun x : ℝ ↦ x ^ k) x := by
    rw [← integral_indicator hs, gammaScaleMeasure_def,
      TauCeti.Probability.integral_gammaMeasure_eq hα hr]; rfl
  have hind_mul : (fun x : ℝ ↦ gammaPDFReal α θ⁻¹ x * s.indicator (fun x : ℝ ↦ x ^ k) x) =
      s.indicator (fun x : ℝ ↦ gammaPDFReal α θ⁻¹ x * x ^ k) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hdens : (gammaScaleMeasure (α + k) θ).real s = ∫ x in s, gammaPDFReal (α + k) θ⁻¹ x := by
    rw [gammaScaleMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun _ ↦ gammaPDFReal_nonneg hαk hr _) hs
      (TauCeti.Probability.integrable_gammaPDFReal hαk hr).aemeasurable.restrict
  rw [hmeas_ind, hind_mul, integral_indicator hs, setIntegral_congr_ae hs
    ((gammaPDFReal_mul_pow_ae hα hθ k).mono fun _ h _ ↦ h), integral_const_mul, hdens]

/-- Boxed `k`-th moment of `gammaScaleMeasure α θ` on `[a, b)` for `a ≤ b`. -/
theorem integral_indicator_Ico_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∫ x in Ico a b, x ^ k ∂gammaScaleMeasure α θ = θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) *
      (TauCeti.regularizedGamma (α + k) (b / θ) - TauCeti.regularizedGamma (α + k) (a / θ)) := by
  rw [integral_set_pow_gammaScaleMeasure hα hθ k measurableSet_Ico,
    measureReal_congr (Ico_ae_eq_Ioc : (Ico a b : Set ℝ) =ᵐ[gammaScaleMeasure (α + k) θ] Ioc a b),
    gammaScaleMeasure_def, TauCeti.Probability.measureReal_Ioc_gammaMeasure (by positivity)
      (inv_pos.mpr hθ) hab, inv_mul_eq_div, inv_mul_eq_div]

/-- `Set.indicator` form of `integral_indicator_Ico_pow_gammaScaleMeasure`. -/
theorem integral_setIndicator_Ico_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∫ x, (Ico a b).indicator (fun x : ℝ ↦ x ^ k) x ∂gammaScaleMeasure α θ =
      θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) *
        (TauCeti.regularizedGamma (α + k) (b / θ) - TauCeti.regularizedGamma (α + k) (a / θ)) :=
  (integral_indicator measurableSet_Ico).trans
    (integral_indicator_Ico_pow_gammaScaleMeasure hα hθ hab k)

/-- Upper-tail boxed `k`-th moment of `gammaScaleMeasure α θ` on `[a, ∞)`. -/
theorem integral_indicator_Ici_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (a : ℝ) (k : ℕ) :
    ∫ x in Ici a, x ^ k ∂gammaScaleMeasure α θ =
      θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) *
        (1 - TauCeti.regularizedGamma (α + k) (a / θ)) := by
  rw [integral_set_pow_gammaScaleMeasure hα hθ k measurableSet_Ici,
    measureReal_congr Ioi_ae_eq_Ici.symm, gammaScaleMeasure_def,
    TauCeti.Probability.measureReal_Ioi_gammaMeasure (by positivity) (inv_pos.mpr hθ) a,
    inv_mul_eq_div]

/-- `Set.indicator` form of `integral_indicator_Ici_pow_gammaScaleMeasure`. -/
theorem integral_setIndicator_Ici_pow_gammaScaleMeasure {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (a : ℝ) (k : ℕ) :
    ∫ x, (Ici a).indicator (fun x : ℝ ↦ x ^ k) x ∂gammaScaleMeasure α θ =
      θ ^ k * (Real.Gamma (α + k) / Real.Gamma α) *
        (1 - TauCeti.regularizedGamma (α + k) (a / θ)) :=
  (integral_indicator measurableSet_Ici).trans
    (integral_indicator_Ici_pow_gammaScaleMeasure hα hθ a k)

private lemma integrable_pow_gammaScaleMeasure_aux {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gammaScaleMeasure α θ) := by
  simpa only [gammaScaleMeasure_def, Real.rpow_natCast] using
    (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hα (inv_pos.mpr hθ) (k : ℝ)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- If `ν` is carried by `(0, ∞)`, `0 < θ`, and `α ↦ Γ(α + k) / Γ(α)` is `ν`-integrable, then
`x ↦ x ^ k` is integrable under `mixedGammaMeasure ν θ`. -/
theorem integrable_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    Integrable (fun x : ℝ ↦ x ^ k) (mixedGammaMeasure ν θ) := by
  rw [mixedGammaMeasure_def, Measure.integrable_bind_iff (by fun_prop) (by fun_prop)]
  refine ⟨(ae_pos_of_Iic_zero hν).mono fun α hα ↦ integrable_pow_gammaScaleMeasure_aux hα hθ k,
    (hint.const_mul (θ ^ k)).congr ?_⟩
  filter_upwards [ae_pos_of_Iic_zero hν] with α hα
  have hae : (fun x : ℝ ↦ ‖x ^ k‖) =ᵐ[gammaScaleMeasure α θ] fun x : ℝ ↦ x ^ k :=
    (ae_pos_of_Iic_zero (gammaScaleMeasure_Iic_zero α θ)).mono fun x hx ↦
      Real.norm_of_nonneg (pow_nonneg hx.le k)
  rw [integral_congr_ae hae, integral_pow_gammaScaleMeasure hα hθ k]

/-- The `k`-th raw moment of `mixedGammaMeasure ν θ`. -/
theorem integral_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    ∫ x, x ^ k ∂mixedGammaMeasure ν θ =
      θ ^ k * ∫ α, Real.Gamma (α + k) / Real.Gamma α ∂ν := by
  rw [mixedGammaMeasure_def, Measure.integral_bind (by fun_prop)
    (integrable_pow_mixedGammaMeasure hν hθ hint), ← integral_const_mul]
  exact integral_congr_ae
    ((ae_pos_of_Iic_zero hν).mono fun α hα ↦ integral_pow_gammaScaleMeasure hα hθ k)

private lemma integral_set_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ x in s, x ^ k ∂mixedGammaMeasure ν θ =
      ∫ α, ∫ x in s, x ^ k ∂gammaScaleMeasure α θ ∂ν := by
  have hint_ind : Integrable (fun x : ℝ ↦ s.indicator (fun x : ℝ ↦ x ^ k) x)
      (mixedGammaMeasure ν θ) := (integrable_pow_mixedGammaMeasure hν hθ hint).indicator hs
  rw [← integral_indicator hs, mixedGammaMeasure_def, Measure.integral_bind (by fun_prop) hint_ind]
  exact integral_congr_ae (ae_of_all _ fun α ↦ integral_indicator hs)

/-- Boxed `k`-th moment of `mixedGammaMeasure ν θ` on `[a, b)` for `a ≤ b`. -/
theorem integral_indicator_Ico_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (hab : a ≤ b) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    ∫ x in Ico a b, x ^ k ∂mixedGammaMeasure ν θ = θ ^ k * ∫ α, (Real.Gamma (α + k) /
      Real.Gamma α) * (TauCeti.regularizedGamma (α + k) (b / θ) -
        TauCeti.regularizedGamma (α + k) (a / θ)) ∂ν := by
  rw [integral_set_pow_mixedGammaMeasure hν hθ hint measurableSet_Ico, ← integral_const_mul]
  exact integral_congr_ae ((ae_pos_of_Iic_zero hν).mono fun _ hα ↦
    (integral_indicator_Ico_pow_gammaScaleMeasure hα hθ hab k).trans (mul_assoc _ _ _))

/-- `Set.indicator` form of `integral_indicator_Ico_pow_mixedGammaMeasure`. -/
theorem integral_setIndicator_Ico_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (hab : a ≤ b) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    ∫ x, (Ico a b).indicator (fun x : ℝ ↦ x ^ k) x ∂mixedGammaMeasure ν θ =
      θ ^ k * ∫ α, (Real.Gamma (α + k) / Real.Gamma α) *
        (TauCeti.regularizedGamma (α + k) (b / θ) -
          TauCeti.regularizedGamma (α + k) (a / θ)) ∂ν :=
  (integral_indicator measurableSet_Ico).trans
    (integral_indicator_Ico_pow_mixedGammaMeasure hν hθ hab hint)

/-- Upper-tail boxed `k`-th moment of `mixedGammaMeasure ν θ` on `[a, ∞)`. -/
theorem integral_indicator_Ici_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) (a : ℝ) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    ∫ x in Ici a, x ^ k ∂mixedGammaMeasure ν θ = θ ^ k * ∫ α, (Real.Gamma (α + k) /
      Real.Gamma α) * (1 - TauCeti.regularizedGamma (α + k) (a / θ)) ∂ν := by
  rw [integral_set_pow_mixedGammaMeasure hν hθ hint measurableSet_Ici, ← integral_const_mul]
  exact integral_congr_ae ((ae_pos_of_Iic_zero hν).mono fun _ hα ↦
    (integral_indicator_Ici_pow_gammaScaleMeasure hα hθ a k).trans (mul_assoc _ _ _))

/-- `Set.indicator` form of `integral_indicator_Ici_pow_mixedGammaMeasure`. -/
theorem integral_setIndicator_Ici_pow_mixedGammaMeasure {ν : Measure ℝ} (hν : ν (Iic 0) = 0)
    {θ : ℝ} (hθ : 0 < θ) (a : ℝ) {k : ℕ}
    (hint : Integrable (fun α ↦ Real.Gamma (α + k) / Real.Gamma α) ν) :
    ∫ x, (Ici a).indicator (fun x : ℝ ↦ x ^ k) x ∂mixedGammaMeasure ν θ =
      θ ^ k * ∫ α, (Real.Gamma (α + k) / Real.Gamma α) *
        (1 - TauCeti.regularizedGamma (α + k) (a / θ)) ∂ν :=
  (integral_indicator measurableSet_Ici).trans
    (integral_indicator_Ici_pow_mixedGammaMeasure hν hθ a hint)

end Moments

/-! ### Section 4: Discrete and Finite Mixed Erlang Distributions -/

section MixedErlang

/-- Countable Erlang mixing measure supported on `{k + 1 | k : ℕ}` with weights `ω k`. -/
def erlangMixingMeasure (ω : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (ω k) • Measure.dirac ((k + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `erlangMixingMeasure`. -/
theorem erlangMixingMeasure_def (ω : ℕ → ℝ) : erlangMixingMeasure ω =
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal (ω k) • Measure.dirac ((k + 1 : ℕ) : ℝ) := rfl

/-- Finite Erlang mixing measure supported on `{1, …, n}` with weights `ω i` (`i : Fin n`). -/
def finErlangMixingMeasure {n : ℕ} (ω : Fin n → ℝ) : Measure ℝ :=
  ∑ i : Fin n, ENNReal.ofReal (ω i) • Measure.dirac ((i : ℕ) + 1 : ℝ)

/-- Definitional unfolding of `finErlangMixingMeasure`. -/
theorem finErlangMixingMeasure_def {n : ℕ} (ω : Fin n → ℝ) : finErlangMixingMeasure ω =
    ∑ i : Fin n, ENNReal.ofReal (ω i) • Measure.dirac ((i : ℕ) + 1 : ℝ) := rfl

/-- Countable mixed Erlang law with weights `ω : ℕ → ℝ` and scale `θ`. -/
def mixedErlangMeasure (ω : ℕ → ℝ) (θ : ℝ) : Measure ℝ :=
  mixedGammaMeasure (erlangMixingMeasure ω) θ

/-- Definitional unfolding of `mixedErlangMeasure`. -/
theorem mixedErlangMeasure_def (ω : ℕ → ℝ) (θ : ℝ) :
    mixedErlangMeasure ω θ = mixedGammaMeasure (erlangMixingMeasure ω) θ := rfl

/-- Finite mixed Erlang law with weights `ω : Fin n → ℝ` and scale `θ`. -/
def finMixedErlangMeasure {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) : Measure ℝ :=
  mixedGammaMeasure (finErlangMixingMeasure ω) θ

/-- Definitional unfolding of `finMixedErlangMeasure`. -/
theorem finMixedErlangMeasure_def {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) :
    finMixedErlangMeasure ω θ = mixedGammaMeasure (finErlangMixingMeasure ω) θ := rfl

/-- Real-valued Lebesgue density of the finite mixed Erlang distribution. -/
def finMixedErlangPDFReal {n : ℕ} (ω : Fin n → ℝ) (θ x : ℝ) : ℝ :=
  ∑ i : Fin n, ω i * gammaPDFReal ((i : ℕ) + 1) θ⁻¹ x

/-- Definitional unfolding of `finMixedErlangPDFReal` as a function of `x`. -/
theorem finMixedErlangPDFReal_def {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) : finMixedErlangPDFReal ω θ =
    fun x ↦ ∑ i : Fin n, ω i * gammaPDFReal ((i : ℕ) + 1) θ⁻¹ x := rfl

/-- Pointwise evaluation of `finMixedErlangPDFReal`. -/
theorem finMixedErlangPDFReal_apply {n : ℕ} (ω : Fin n → ℝ) (θ x : ℝ) :
    finMixedErlangPDFReal ω θ x = ∑ i : Fin n, ω i * gammaPDFReal ((i : ℕ) + 1) θ⁻¹ x := rfl

/-- Nonnegativity of `finMixedErlangPDFReal` for nonnegative weights `ω` and `0 < θ`. -/
theorem finMixedErlangPDFReal_nonneg {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ finMixedErlangPDFReal ω θ x := by
  rw [finMixedErlangPDFReal_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hω i) (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hθ) x)

/-- `finMixedErlangPDFReal` vanishes on the negative half-line. -/
@[simp]
theorem finMixedErlangPDFReal_of_neg {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) {x : ℝ} (hx : x < 0) :
    finMixedErlangPDFReal ω θ x = 0 := by
  rw [finMixedErlangPDFReal_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [gammaPDFReal_of_neg_aux hx, mul_zero]

/-- Explicit Erlang polynomial--exponential formula for `finMixedErlangPDFReal` on `[0, ∞)`. -/
theorem finMixedErlangPDFReal_of_nonneg {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    finMixedErlangPDFReal ω θ x = ∑ i : Fin n, ω i *
      ((θ⁻¹) ^ ((i : ℕ) + 1) / (i : ℕ).factorial * x ^ (i : ℕ) * Real.exp (-(θ⁻¹ * x))) := by
  rw [finMixedErlangPDFReal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : ((i : ℕ) + 1 : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, TauCeti.Probability.gammaPDFReal_nat_eq (Nat.succ_pos (i : ℕ)) hx]
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]

/-- Every `erlangMixingMeasure ω` is s-finite. -/
instance sFinite_erlangMixingMeasure (ω : ℕ → ℝ) : SFinite (erlangMixingMeasure ω) := by
  rw [erlangMixingMeasure_def]
  have _ : ∀ k : ℕ, SFinite (ENNReal.ofReal (ω k) • Measure.dirac ((k + 1 : ℕ) : ℝ)) :=
    fun _ ↦ inferInstance
  infer_instance

/-- Every `finErlangMixingMeasure ω` is a finite measure. -/
instance isFiniteMeasure_finErlangMixingMeasure {n : ℕ} (ω : Fin n → ℝ) :
    IsFiniteMeasure (finErlangMixingMeasure ω) := by
  rw [finErlangMixingMeasure_def]; refine ⟨?_⟩; rw [_root_.sum_apply, ENNReal.sum_lt_top]
  intro i _; simp

/-- When `ω` is nonnegative and sums to `1`, `erlangMixingMeasure ω` is a probability measure. -/
theorem isProbabilityMeasure_erlangMixingMeasure {ω : ℕ → ℝ} (hω_nonneg : ∀ k, 0 ≤ ω k)
    (hω_sum : HasSum ω 1) : IsProbabilityMeasure (erlangMixingMeasure ω) := by
  rw [erlangMixingMeasure_def]; exact hω_sum.isProbabilityMeasure_sum_dirac hω_nonneg

/-- `erlangMixingMeasure ω` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem erlangMixingMeasure_Iic_zero (ω : ℕ → ℝ) : erlangMixingMeasure ω (Iic 0) = 0 := by
  rw [erlangMixingMeasure_def, Measure.sum_apply _ measurableSet_Iic, tsum_eq_zero_iff]
  intro k
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_of_notMem (not_le.mpr hpos), smul_zero]

/-- When `IsProbDist ω`, `finErlangMixingMeasure ω` is a probability measure. -/
theorem isProbabilityMeasure_finErlangMixingMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsProbDist ω) : IsProbabilityMeasure (finErlangMixingMeasure ω) := by
  have hs : HasSum ω 1 := by simpa only [← hω.sum_eq_one] using hasSum_fintype ω
  rw [finErlangMixingMeasure_def, ← Measure.sum_fintype]
  exact hs.isProbabilityMeasure_sum_dirac hω.nonneg

/-- `finErlangMixingMeasure ω` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem finErlangMixingMeasure_Iic_zero {n : ℕ} (ω : Fin n → ℝ) :
    finErlangMixingMeasure ω (Iic 0) = 0 := by
  rw [finErlangMixingMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hpos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
  simp [not_le.mpr hpos]

/-- When `ω` is nonnegative, sums to `1`, and `0 < θ`, `mixedErlangMeasure ω θ` is a probability
measure. -/
theorem isProbabilityMeasure_mixedErlangMeasure {ω : ℕ → ℝ} (hω_nonneg : ∀ k, 0 ≤ ω k)
    (hω_sum : HasSum ω 1) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (mixedErlangMeasure ω θ) := by
  have _ : IsProbabilityMeasure (erlangMixingMeasure ω) :=
    isProbabilityMeasure_erlangMixingMeasure hω_nonneg hω_sum
  rw [mixedErlangMeasure_def]
  exact isProbabilityMeasure_mixedGammaMeasure (erlangMixingMeasure_Iic_zero ω) hθ

/-- Every `mixedErlangMeasure ω θ` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem mixedErlangMeasure_Iic_zero (ω : ℕ → ℝ) (θ : ℝ) :
    mixedErlangMeasure ω θ (Iic 0) = 0 := mixedGammaMeasure_Iic_zero _ _

/-- Series representation of `mixedErlangMeasure ω θ` as a `Measure.sum` of weighted Erlang
laws. -/
theorem mixedErlangMeasure_eq_sum (ω : ℕ → ℝ) (θ : ℝ) :
    mixedErlangMeasure ω θ =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (ω k) • gammaScaleMeasure ((k + 1 : ℕ) : ℝ) θ := by
  ext s hs
  rw [mixedErlangMeasure_def, mixedGammaMeasure_def,
    Measure.bind_apply hs (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable,
    erlangMixingMeasure_def, lintegral_sum_measure, Measure.sum_apply _ hs]
  have hm : Measurable (fun α : ℝ ↦ gammaScaleMeasure α θ s) :=
    (Measure.measurable_coe hs).comp (by fun_prop)
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hm, _root_.smul_apply, smul_eq_mul]

/-- When `IsProbDist ω` and `0 < θ`, `finMixedErlangMeasure ω θ` is a probability measure. -/
theorem isProbabilityMeasure_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsProbDist ω) {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (finMixedErlangMeasure ω θ) := by
  have _ : IsProbabilityMeasure (finErlangMixingMeasure ω) :=
    isProbabilityMeasure_finErlangMixingMeasure hω
  rw [finMixedErlangMeasure_def]
  exact isProbabilityMeasure_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ

/-- Every `finMixedErlangMeasure ω θ` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem finMixedErlangMeasure_Iic_zero {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) :
    finMixedErlangMeasure ω θ (Iic 0) = 0 := mixedGammaMeasure_Iic_zero _ _

/-- Finite-sum representation of `finMixedErlangMeasure ω θ`. -/
theorem finMixedErlangMeasure_eq_sum {n : ℕ} (ω : Fin n → ℝ) (θ : ℝ) :
    finMixedErlangMeasure ω θ =
      ∑ i : Fin n, ENNReal.ofReal (ω i) • gammaScaleMeasure ((i : ℕ) + 1 : ℝ) θ := by
  ext s hs
  rw [finMixedErlangMeasure_def, mixedGammaMeasure_def,
    Measure.bind_apply hs (by fun_prop : Measurable fun α ↦ gammaScaleMeasure α θ).aemeasurable,
    finErlangMixingMeasure_def, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype,
    _root_.sum_apply]
  have hm : Measurable (fun α : ℝ ↦ gammaScaleMeasure α θ s) :=
    (Measure.measurable_coe hs).comp (by fun_prop)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hm, _root_.smul_apply, smul_eq_mul]

/-- Conversion of `IsProbDist p` into `Convexity.StdSimplex NNReal X`. -/
def IsProbDist.toStdSimplexNNReal {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    Convexity.StdSimplex NNReal X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ (p x).toNNReal
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.coe_equivFunOnFinite_symm]
    ext; push_cast; simp_rw [Real.coe_toNNReal _ (hp.nonneg _)]; exact hp.sum_eq_one

/-- Unfolding formula for `IsProbDist.toStdSimplexNNReal` weights. -/
theorem IsProbDist.toStdSimplexNNReal_def {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    hp.toStdSimplexNNReal.weights = Finsupp.equivFunOnFinite.symm fun x ↦ (p x).toNNReal := rfl

/-- Pointwise evaluation of the weights of `IsProbDist.toStdSimplexNNReal`. -/
@[simp]
theorem IsProbDist.weights_toStdSimplexNNReal_apply {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (x : X) : hp.toStdSimplexNNReal.weights x = (p x).toNNReal := by
  simp [IsProbDist.toStdSimplexNNReal_def]

/-- Bridge identifying `finMixedErlangMeasure ω θ` (`IsProbDist ω`) with
`TauCeti.Probability.finiteMixtureMeasure`. -/
theorem finMixedErlangMeasure_eq_finiteMixtureMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsProbDist ω) (θ : ℝ) :
    finMixedErlangMeasure ω θ = TauCeti.Probability.finiteMixtureMeasure hω.toStdSimplexNNReal
      (fun i ↦ gammaScaleMeasure ((i : ℕ) + 1 : ℝ) θ) := by
  rw [finMixedErlangMeasure_eq_sum, TauCeti.Probability.finiteMixtureMeasure_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [IsProbDist.weights_toStdSimplexNNReal_apply, ← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  rfl

/-- Pointwise evaluation of `mixedGammaPDFReal` at `finErlangMixingMeasure ω`. -/
theorem mixedGammaPDFReal_finErlangMixingMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    mixedGammaPDFReal (finErlangMixingMeasure ω) θ x = finMixedErlangPDFReal ω θ x := by
  have hlint : mixedGammaPDF (finErlangMixingMeasure ω) θ x =
      ENNReal.ofReal (finMixedErlangPDFReal ω θ x) := by
    rw [mixedGammaPDF_apply, finErlangMixingMeasure_def, ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype, finMixedErlangPDFReal_apply,
      ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_gammaPDF_param θ x),
        smul_eq_mul, ENNReal.ofReal_mul (hω i), gammaPDF]
    · exact fun i _ ↦ mul_nonneg (hω i) (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hθ) x)
  rw [mixedGammaPDFReal_apply, hlint,
    ENNReal.toReal_ofReal (finMixedErlangPDFReal_nonneg hω hθ x)]

/-- Presentation of `finMixedErlangMeasure ω θ` via `finMixedErlangPDFReal ω θ`. -/
theorem finMixedErlangMeasure_eq_withDensity {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {θ : ℝ} (hθ : 0 < θ) : finMixedErlangMeasure ω θ =
    volume.withDensity (fun x ↦ ENNReal.ofReal (finMixedErlangPDFReal ω θ x)) := by
  rw [finMixedErlangMeasure_def,
    mixedGammaMeasure_eq_withDensity_ofReal (finErlangMixingMeasure_Iic_zero ω) hθ]
  simp_rw [mixedGammaPDFReal_finErlangMixingMeasure hω hθ]

private lemma integrable_finErlangMixingMeasure {n : ℕ} (ω : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (finErlangMixingMeasure ω) := by
  rw [finErlangMixingMeasure_def, integrable_finsetSum_measure]
  exact fun i _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_finErlangMixingMeasure {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (f : ℝ → ℝ) : ∫ α, f α ∂finErlangMixingMeasure ω = ∑ i : Fin n, ω i * f ((i : ℕ) + 1 : ℝ) := by
  rw [finErlangMixingMeasure_def, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hω i), integral_dirac, smul_eq_mul]

/-- The cumulative distribution function of `finMixedErlangMeasure ω θ` (`IsProbDist ω`, `0 < θ`).
-/
theorem cdf_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ} (hω : IsProbDist ω)
    {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : cdf (finMixedErlangMeasure ω θ) x =
    ∑ i : Fin n, ω i * TauCeti.regularizedGamma ((i : ℕ) + 1 : ℝ) (x / θ) := by
  have _ : IsProbabilityMeasure (finErlangMixingMeasure ω) :=
    isProbabilityMeasure_finErlangMixingMeasure hω
  rw [finMixedErlangMeasure_def, cdf_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ x,
    integral_finErlangMixingMeasure hω.nonneg]

/-- Every natural power `x ↦ x ^ k` is integrable under `finMixedErlangMeasure ω θ` (`0 < θ`). -/
theorem integrable_pow_finMixedErlangMeasure {n : ℕ} (ω : Fin n → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (finMixedErlangMeasure ω θ) :=
  integrable_pow_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ
    (integrable_finErlangMixingMeasure ω _)

/-- Boxed `k`-th moment of `finMixedErlangMeasure ω θ` on `[a, b)` for `a ≤ b`. -/
theorem integral_indicator_Ico_pow_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∫ x in Ico a b, x ^ k ∂finMixedErlangMeasure ω θ =
      θ ^ k * ∑ i : Fin n, ω i * ((((i : ℕ) + k).factorial : ℝ) / ((i : ℕ).factorial : ℝ)) *
        (TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (b / θ) -
          TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (a / θ)) := by
  rw [finMixedErlangMeasure_def,
    integral_indicator_Ico_pow_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ hab
      (integrable_finErlangMixingMeasure ω _), integral_finErlangMixingMeasure hω]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [nat_gamma_ratio_eq_factorial, mul_assoc]

/-- `Set.indicator` form of `integral_indicator_Ico_pow_finMixedErlangMeasure`. -/
theorem integral_setIndicator_Ico_pow_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {θ : ℝ} (hθ : 0 < θ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    ∫ x, (Ico a b).indicator (fun x : ℝ ↦ x ^ k) x ∂finMixedErlangMeasure ω θ =
      θ ^ k * ∑ i : Fin n, ω i * ((((i : ℕ) + k).factorial : ℝ) / ((i : ℕ).factorial : ℝ)) *
        (TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (b / θ) -
          TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (a / θ)) :=
  (integral_indicator measurableSet_Ico).trans
    (integral_indicator_Ico_pow_finMixedErlangMeasure hω hθ hab k)

/-- Upper-tail boxed `k`-th moment of `finMixedErlangMeasure ω θ` on `[a, ∞)`. -/
theorem integral_indicator_Ici_pow_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (k : ℕ) :
    ∫ x in Ici a, x ^ k ∂finMixedErlangMeasure ω θ =
      θ ^ k * ∑ i : Fin n, ω i * ((((i : ℕ) + k).factorial : ℝ) / ((i : ℕ).factorial : ℝ)) *
        (1 - TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (a / θ)) := by
  rw [finMixedErlangMeasure_def,
    integral_indicator_Ici_pow_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ a
      (integrable_finErlangMixingMeasure ω _), integral_finErlangMixingMeasure hω]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [nat_gamma_ratio_eq_factorial, mul_assoc]

/-- `Set.indicator` form of `integral_indicator_Ici_pow_finMixedErlangMeasure`. -/
theorem integral_setIndicator_Ici_pow_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ}
    (hω : ∀ i, 0 ≤ ω i) {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (k : ℕ) :
    ∫ x, (Ici a).indicator (fun x : ℝ ↦ x ^ k) x ∂finMixedErlangMeasure ω θ =
      θ ^ k * ∑ i : Fin n, ω i * ((((i : ℕ) + k).factorial : ℝ) / ((i : ℕ).factorial : ℝ)) *
        (1 - TauCeti.regularizedGamma ((i : ℕ) + 1 + k) (a / θ)) :=
  (integral_indicator measurableSet_Ici).trans
    (integral_indicator_Ici_pow_finMixedErlangMeasure hω hθ a k)

/-- The `k`-th raw moment of `finMixedErlangMeasure ω θ`. -/
theorem integral_pow_finMixedErlangMeasure {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∫ x, x ^ k ∂finMixedErlangMeasure ω θ =
      θ ^ k * ∑ i : Fin n, ω i * ((((i : ℕ) + k).factorial : ℝ) / ((i : ℕ).factorial : ℝ)) := by
  rw [finMixedErlangMeasure_def,
    integral_pow_mixedGammaMeasure (finErlangMixingMeasure_Iic_zero ω) hθ
      (integrable_finErlangMixingMeasure ω _), integral_finErlangMixingMeasure hω]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [nat_gamma_ratio_eq_factorial]

end MixedErlang

/-! ### Section 5: Positive and Sharpness Negative Witnesses -/

section Witnesses

/-- The 2-point weight vector `![1 / 3, 2 / 3]` is a finite probability distribution. -/
theorem isProbDist_twoThirds : IsProbDist (![1 / 3, 2 / 3] : Fin 2 → ℝ) := by
  rw [isProbDist_iff, Fin.sum_univ_two]; refine ⟨fun i ↦ ?_, by norm_num⟩; fin_cases i <;> norm_num

/-- **Positive witness**: `finMixedErlangMeasure ![1 / 3, 2 / 3] 1` is a probability measure. -/
theorem isProbabilityMeasure_finMixedErlangMeasure_witness :
    IsProbabilityMeasure (finMixedErlangMeasure (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1) :=
  isProbabilityMeasure_finMixedErlangMeasure isProbDist_twoThirds one_pos

/-- **Positive witness (mean)**: `finMixedErlangMeasure ![1 / 3, 2 / 3] 1` has mean `5 / 3`. -/
theorem integral_id_finMixedErlangMeasure_witness :
    ∫ x, x ∂finMixedErlangMeasure (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1 = 5 / 3 := by
  have h := integral_pow_finMixedErlangMeasure isProbDist_twoThirds.nonneg one_pos 1
  simp only [pow_one, one_mul, Fin.sum_univ_two] at h; norm_num at h; exact h

/-- **Positive witness (nontriviality)**: `finMixedErlangMeasure ![1 / 3, 2 / 3] 1` is distinct
from `gammaScaleMeasure 1 1`. -/
theorem finMixedErlangMeasure_witness_ne_gammaScaleMeasure :
    finMixedErlangMeasure (![1 / 3, 2 / 3] : Fin 2 → ℝ) 1 ≠ gammaScaleMeasure 1 1 := by
  intro heq; have h1 := integral_id_finMixedErlangMeasure_witness
  rw [heq, integral_id_gammaScaleMeasure one_pos one_pos] at h1; norm_num at h1

/-- **Negative sharpness witness (support at zero)**: mixing at `Measure.dirac 0` (violating
`ν (Iic 0) = 0`) collapses `mixedGammaMeasure` to `0`. -/
theorem mixedGammaMeasure_dirac_zero : mixedGammaMeasure (Measure.dirac 0) 1 = 0 := by
  rw [mixedGammaMeasure_dirac, gammaScaleMeasure_def, gammaMeasure]
  have h0 : gammaPDF 0 (1 : ℝ)⁻¹ = 0 := by
    ext x; by_cases hx : 0 ≤ x
    · simp [gammaPDF, gammaPDFReal, hx, Real.Gamma_zero]
    · simp [gammaPDF_of_neg (not_le.mp hx)]
  rw [h0, withDensity_zero]

/-- **Negative sharpness witness**: `mixedGammaMeasure (Measure.dirac 0) 1` is not a probability
measure, demonstrating sharpness of `ν (Iic 0) = 0`. -/
theorem not_isProbabilityMeasure_mixedGammaMeasure_dirac_zero :
    ¬ IsProbabilityMeasure (mixedGammaMeasure (Measure.dirac 0) 1) := by
  intro hprob; have huniv : mixedGammaMeasure (Measure.dirac 0) 1 univ = 1 := hprob.measure_univ
  rw [mixedGammaMeasure_dirac_zero] at huniv; simp at huniv

end Witnesses

end ProbabilityTheory
