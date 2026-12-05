module

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Probability.Distributions.Benford.Basic
public import PaperLib.Probability.Distributions.Benford.DensityFourier
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier
import TauCeti.Probability.Density

/-!
# Mellin–Fourier Product Theory, Quantitative Circle Density, and Benford Limits

Mellin characteristic coefficients on $(0, \infty)$, Fourier circle density and `Int.fract`
discrepancy bounds, multiplicative-convolution density identities, and Benford product limit
theorems (with $L^2((0, 1])$ and compact-support criteria) under standard Lean axioms.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory
open _root_.CircleMethod (stdExp)

private noncomputable abbrev ioiDens (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal ((Ioi 0).indicator f t)

private lemma measurable_stdExp_logb (b c : ℝ) :
    Measurable fun x ↦ stdExp (c * Real.logb b x) :=
  CircleMethod.continuous_stdExp.measurable.comp
    (measurable_const.mul (Real.measurable_log.div_const _))

private lemma aemeasurable_logb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (b : ℝ)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) : AEMeasurable (fun ω ↦ Real.logb b (Z ω)) P :=
  (Real.measurable_log.div_const _).comp_aemeasurable hZ

private lemma aemeasurable_scale_prod {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (V : ℝ) :
    AEMeasurable (fun ω ↦ V * ∏ i ∈ s, X i ω) P :=
  aemeasurable_const.mul (Finset.aemeasurable_fun_prod s fun i _ ↦ hX i)

private lemma summable_int_iff_ne_zero {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℤ → E) : Summable f ↔ Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ f ℓ.1) :=
  (summable_subtype_and_compl (f := f) (s := ({0} : Set ℤ))).symm.trans
    (and_iff_right ((finite_singleton 0).summable f))

private lemma ae_nonneg_indicator_Ioi {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    0 ≤ᵐ[volume] (Ioi 0).indicator f :=
  ((ae_restrict_iff' measurableSet_Ioi).mp hf_nn).mono fun t ht ↦
    if hm : t ∈ Ioi 0 then by simpa [hm] using ht hm else by simp [hm]

private lemma integrableOn_Ioi_of_integral_eq_one {f : ℝ → ℝ} (hf : ∫ t in Ioi 0, f t = 1) :
    IntegrableOn f (Ioi 0) volume := by by_contra h; linarith [integral_undef h]

/-! ### Section 1: Mellin–Fourier Density Bridge -/

section MellinBridge
/-- Mellin-logarithmic characteristic coefficient `mellin (f · : ℂ) (1 - 2πiℓ / log b)`. -/
noncomputable def mellinLogCharCoeff (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) : ℂ :=
  mellin (fun t : ℝ ↦ (f t : ℂ)) (1 - 2 * Real.pi * Complex.I * (ℓ : ℂ) / Real.log b)

/-- Unapplied definitional equality for `mellinLogCharCoeff`. -/
theorem mellinLogCharCoeff_def : mellinLogCharCoeff = fun (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) ↦
    mellin (fun t : ℝ ↦ (f t : ℂ)) (1 - 2 * Real.pi * Complex.I * (ℓ : ℂ) / Real.log b) := by
  ext f b ℓ; rw [mellinLogCharCoeff]

/-- Pointwise evaluation equation for `mellinLogCharCoeff`. -/
@[simp, grind =] theorem mellinLogCharCoeff_apply (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) :
    mellinLogCharCoeff f b ℓ = mellin (fun t : ℝ ↦ (f t : ℂ))
      (1 - 2 * Real.pi * Complex.I * (ℓ : ℂ) / Real.log b) := by rw [mellinLogCharCoeff]

/-- At `ℓ = 0`, `mellinLogCharCoeff f b 0 = (∫ t in Ioi 0, f t : ℂ)`. -/
theorem mellinLogCharCoeff_zero (f : ℝ → ℝ) (b : ℝ) :
    mellinLogCharCoeff f b 0 = ((∫ t in Ioi 0, f t : ℝ) : ℂ) := by
  simp only [mellinLogCharCoeff_apply, Int.cast_zero, mul_zero, zero_div, sub_zero, mellin,
    sub_self, Complex.cpow_zero, one_smul]; exact integral_ofReal

/-- Conjugation symmetry: `mellinLogCharCoeff f b (-ℓ) = star (mellinLogCharCoeff f b ℓ)`. -/
theorem mellinLogCharCoeff_neg (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) :
    mellinLogCharCoeff f b (-ℓ) = star (mellinLogCharCoeff f b ℓ) := by
  rw [mellinLogCharCoeff_apply, mellinLogCharCoeff_apply, mellin, mellin, Complex.star_def,
    ← integral_conj]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le, ← Complex.exp_conj]
  congr 2; simp only [map_mul, map_sub, map_one, map_div₀, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_ofNat, Int.cast_neg]; ring

/-- Negating the frequency preserves the norm of `mellinLogCharCoeff`. -/
theorem norm_mellinLogCharCoeff_neg (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) :
    ‖mellinLogCharCoeff f b (-ℓ)‖ = ‖mellinLogCharCoeff f b ℓ‖ := by
  rw [mellinLogCharCoeff_neg, norm_star]

/-- Unconditional $L^1((0, \infty))$ norm bound `‖mellinLogCharCoeff f b ℓ‖ ≤ ∫_{Ioi 0} |f|`. -/
theorem norm_mellinLogCharCoeff_le (f : ℝ → ℝ) (b : ℝ) (ℓ : ℤ) :
    ‖mellinLogCharCoeff f b ℓ‖ ≤ ∫ t in Ioi 0, |f t| := by
  rw [mellinLogCharCoeff_apply, mellin]
  set s : ℂ := 1 - 2 * Real.pi * Complex.I * (ℓ : ℂ) / Real.log b
  by_cases hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (f t : ℂ)) (Ioi 0)
  · refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
      fun t ht ↦ by rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        show (s - 1).re = 0 by simp [s, div_eq_mul_inv, Complex.mul_re], Real.rpow_zero, one_mul,
        Complex.norm_real, Real.norm_eq_abs])
  · rw [integral_undef hint, norm_zero]
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _

/-- For `b > 1`, `mellinLogCharCoeff f b ℓ = ∫ t in Ioi 0, (f t : ℂ) * stdExp (-ℓ log_b t)`. -/
theorem mellinLogCharCoeff_eq_integral_stdExp {b : ℝ} (hb : 1 < b) (f : ℝ → ℝ) (ℓ : ℤ) :
    mellinLogCharCoeff f b ℓ = ∫ t in Ioi 0, (f t : ℂ) * stdExp (-(ℓ : ℝ) * Real.logb b t) := by
  rw [mellinLogCharCoeff_apply, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [smul_eq_mul, mul_comm, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, CircleMethod.stdExp_def]
  congr 2; simp only [Real.logb]; push_cast; field_simp [(Real.log_pos hb).ne']; ring

section DensityExpectation
variable {Ω : Type*} [MeasurableSpace Ω]

section SingleDensity
variable {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} {b : ℝ} (hb : 1 < b) (hX : AEMeasurable X P)
  (hf_meas : AEMeasurable f (volume.restrict (Ioi 0))) (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f)
  (hmap : P.map X = volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator f t)))
include hb hX hf_meas hf_nn hmap
/-- If `X` has density `f` on $(0, \infty)$, `𝔼[e(-ℓ log_b X)] = mellinLogCharCoeff f b ℓ`. -/
theorem integral_stdExp_neg_logb_eq_mellin (ℓ : ℤ) :
    ∫ ω, stdExp (-(ℓ : ℝ) * Real.logb b (X ω)) ∂P = mellinLogCharCoeff f b ℓ := by
  rw [← integral_map hX (measurable_stdExp_logb b (-(ℓ : ℝ))).aestronglyMeasurable, hmap,
    TauCeti.Probability.integral_withDensity_ofReal ((aemeasurable_indicator_iff
      measurableSet_Ioi).mpr hf_meas) (ae_nonneg_indicator_Ioi hf_nn),
    mellinLogCharCoeff_eq_integral_stdExp hb f ℓ, ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae <| ae_of_all _ fun t ↦ by
    by_cases ht : t ∈ Ioi 0 <;> simp [ht, Complex.real_smul]

/-- Conjugate form: `𝔼[e(ℓ log_b X)] = star (mellinLogCharCoeff f b ℓ)`. -/
theorem integral_stdExp_logb_eq_star_mellin (ℓ : ℤ) :
    ∫ ω, stdExp ((ℓ : ℝ) * Real.logb b (X ω)) ∂P = star (mellinLogCharCoeff f b ℓ) := by
  rw [← mellinLogCharCoeff_neg]; simpa only [Int.cast_neg, neg_neg] using
    integral_stdExp_neg_logb_eq_mellin hb hX hf_meas hf_nn hmap (-ℓ)
end SingleDensity

/-- Law of an a.s. positive `HasPDF` variable as `withDensity` of its `Ioi 0`-truncated `pdf`. -/
theorem map_eq_withDensity_indicator_pdf_of_ae_pos {P : Measure Ω} {X : Ω → ℝ}
    (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) [IsFiniteMeasure P] [HasPDF X P volume] :
    P.map X = volume.withDensity
      (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (fun u ↦ (pdf X P volume u).toReal) t)) := by
  have hz : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))ᶜ), pdf X P volume t = 0 :=
    (lintegral_eq_zero_iff (measurable_pdf X P volume)).mp <| by
      rw [← withDensity_apply _ measurableSet_Ioi.compl, ← map_eq_withDensity_pdf X P volume,
        Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X P volume)
          measurableSet_Ioi.compl]; exact ae_iff.mp hX_pos
  rw [map_eq_withDensity_pdf X P volume]; refine withDensity_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi.compl).mp hz, (pdf.ofReal_toReal_ae_eq :
    (fun x ↦ ENNReal.ofReal (pdf X P volume x).toReal) =ᵐ[volume] pdf X P volume)] with t h0 h1
  exact if hm : t ∈ Ioi (0 : ℝ) then by simp [hm, h1] else by simp [hm, h0 hm]

/-- `HasPDF` variant of `integral_stdExp_neg_logb_eq_mellin`. -/
theorem integral_stdExp_neg_logb_eq_mellin_of_hasPDF {P : Measure Ω} {X : Ω → ℝ} {b : ℝ}
    (hb : 1 < b) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) [IsFiniteMeasure P] [HasPDF X P volume] (ℓ : ℤ) :
    ∫ ω, stdExp (-(ℓ : ℝ) * Real.logb b (X ω)) ∂P =
      mellinLogCharCoeff (fun t ↦ (pdf X P volume t).toReal) b ℓ :=
  integral_stdExp_neg_logb_eq_mellin hb (HasPDF.aemeasurable X P volume)
    (measurable_pdf X P volume).ennreal_toReal.aemeasurable.restrict
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (map_eq_withDensity_indicator_pdf_of_ae_pos hX_pos) ℓ

section FinsetProd
variable {ι : Type*} {P : Measure Ω} {X : ι → Ω → ℝ} (hIndep : iIndepFun X P)
include hIndep
/-- Factorization of logarithmic Fourier expectations for independent positive finite products. -/
theorem integral_stdExp_scale_finsetProd_of_iIndepFun (hX : ∀ i, AEMeasurable (X i) P)
    (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) (s : Finset ι) {b V : ℝ} (hV : 0 < V) (c : ℝ) :
    ∫ ω, stdExp (c * Real.logb b (V * ∏ i ∈ s, X i ω)) ∂P =
      stdExp (c * Real.logb b V) * ∏ i ∈ s, ∫ ω, stdExp (c * Real.logb b (X i ω)) ∂P := by
  have hae : (fun ω ↦ stdExp (c * Real.logb b (V * ∏ i ∈ s, X i ω))) =ᵐ[P]
      fun ω ↦ stdExp (c * Real.logb b V) * ∏ i ∈ s, stdExp (c * Real.logb b (X i ω)) := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦ hX_pos i] with ω hω
    rw [Real.logb_mul hV.ne' (Finset.prod_pos hω).ne', Real.logb_prod s (fun i ↦ X i ω)
      fun i hi ↦ (hω i hi).ne', mul_add, CircleMethod.stdExp_add, Finset.mul_sum]
    simp only [CircleMethod.stdExp_def, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [integral_congr_ae hae, integral_const_mul]; congr 1
  simpa only [← Finset.prod_coe_sort s] using (hIndep.precomp (g := ((↑) : s → ι))
    Subtype.val_injective).integral_fun_prod_comp (f := fun _ x ↦ stdExp (c * Real.logb b x))
    (fun i ↦ hX i.1) (fun _ ↦ (measurable_stdExp_logb b c).aestronglyMeasurable)

/-- Mellin factorization of `𝔼[e(-ℓ log_b (V * ∏ i ∈ s, X_i))]` for densities `f i`. -/
theorem integral_stdExp_neg_logb_scale_finsetProd_eq_mellin (hX : ∀ i, AEMeasurable (X i) P)
    (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) (s : Finset ι) {b V : ℝ} (hb : 1 < b) (hV : 0 < V)
    (f : ι → ℝ → ℝ) (hf_meas : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioi 0)))
    (hf_nn : ∀ i ∈ s, 0 ≤ᵐ[volume.restrict (Ioi 0)] f i) (hmap : ∀ i ∈ s, P.map (X i) =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (f i) t))) (ℓ : ℤ) :
    ∫ ω, stdExp (-(ℓ : ℝ) * Real.logb b (V * ∏ i ∈ s, X i ω)) ∂P =
      stdExp (-(ℓ : ℝ) * Real.logb b V) * ∏ i ∈ s, mellinLogCharCoeff (f i) b ℓ := by
  rw [integral_stdExp_scale_finsetProd_of_iIndepFun hIndep hX hX_pos s hV]
  exact congrArg _ (Finset.prod_congr rfl fun i hi ↦
    integral_stdExp_neg_logb_eq_mellin hb (hX i) (hf_meas i hi) (hf_nn i hi) (hmap i hi) ℓ)

/-- `HasPDF` variant of `integral_stdExp_neg_logb_scale_finsetProd_eq_mellin`. -/
theorem integral_stdExp_neg_logb_scale_finsetProd_eq_mellin_of_hasPDF [IsProbabilityMeasure P]
    [∀ i, HasPDF (X i) P volume] (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) (s : Finset ι)
    {b V : ℝ} (hb : 1 < b) (hV : 0 < V) (ℓ : ℤ) :
    ∫ ω, stdExp (-(ℓ : ℝ) * Real.logb b (V * ∏ i ∈ s, X i ω)) ∂P =
      stdExp (-(ℓ : ℝ) * Real.logb b V) *
        ∏ i ∈ s, mellinLogCharCoeff (fun t ↦ (pdf (X i) P volume t).toReal) b ℓ :=
  integral_stdExp_neg_logb_scale_finsetProd_eq_mellin hIndep
    (fun i ↦ HasPDF.aemeasurable (X i) P volume) hX_pos s hb hV _
    (fun i _ ↦ (measurable_pdf (X i) P volume).ennreal_toReal.aemeasurable.restrict)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (fun i _ ↦ map_eq_withDensity_indicator_pdf_of_ae_pos (hX_pos i)) ℓ
end FinsetProd
end DensityExpectation

/-- Strict contraction `‖mellinLogCharCoeff f b ℓ‖ < 1` for `ℓ ≠ 0` and density `f` ($b > 1$). -/
theorem norm_mellinLogCharCoeff_lt_one {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) (hf_int : ∫ t in Ioi 0, f t = 1)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) : ‖mellinLogCharCoeff f b ℓ‖ < 1 := by
  have hf_on := integrableOn_Ioi_of_integral_eq_one hf_int
  have _ : IsProbabilityMeasure (ioiDens f) := ⟨by
    rw [ioiDens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ←
      ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff measurableSet_Ioi).mpr hf_on)
        (ae_nonneg_indicator_Ioi hf_nn), integral_indicator measurableSet_Ioi, hf_int,
      ENNReal.ofReal_one]⟩
  have hμ_pos : ∀ᵐ t ∂(ioiDens f), 0 < t := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = (Ioi (0 : ℝ))ᶜ from rfl, ioiDens,
      withDensity_apply _ measurableSet_Ioi.compl]
    exact setLIntegral_eq_zero measurableSet_Ioi.compl fun t ht ↦ by simp [show t ∉ Ioi 0 from ht]
  rw [← integral_stdExp_neg_logb_eq_mellin hb aemeasurable_id
    hf_on.aestronglyMeasurable.aemeasurable hf_nn Measure.map_id ℓ]
  simpa only [Int.cast_neg, neg_mul, id_eq] using norm_integral_stdExp_logb_lt_one_of_ac
    (withDensity_absolutelyContinuous _ _) hb hμ_pos (neg_ne_zero.mpr hℓ)
end MellinBridge

/-! ### Section 2: Quantitative Fourier-Series Density and Discrepancy on `UnitAddCircle` -/

section CircleDiscrepancy
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reconstructed continuous Fourier-series density on `UnitAddCircle` for `Y : Ω → ℝ`. -/
noncomputable def fourierCircleDensity (P : Measure Ω) (Y : Ω → ℝ) (t : UnitAddCircle) : ℝ :=
  (∑' ℓ : ℤ, (∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P) * fourier (T := (1 : ℝ)) ℓ t).re

/-- Unapplied definitional equality for `fourierCircleDensity`. -/
theorem fourierCircleDensity_def (P : Measure Ω) (Y : Ω → ℝ) : fourierCircleDensity P Y =
    fun t : UnitAddCircle ↦
      (∑' ℓ : ℤ, (∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P) * fourier (T := (1 : ℝ)) ℓ t).re := by
  ext t; rw [fourierCircleDensity]

/-- Pointwise evaluation equation for `fourierCircleDensity`. -/
@[simp, grind =] theorem fourierCircleDensity_apply (P : Measure Ω) (Y : Ω → ℝ)
    (t : UnitAddCircle) : fourierCircleDensity P Y t =
      (∑' ℓ : ℤ, (∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P) * fourier (T := (1 : ℝ)) ℓ t).re := by
  rw [fourierCircleDensity]

private lemma norm_fourier_unit (ℓ : ℤ) (t : UnitAddCircle) :
    ‖fourier (T := (1 : ℝ)) ℓ t‖ = 1 := by
  induction t using QuotientAddGroup.induction_on with
  | H x => rw [← CircleMethod.stdExp_int_mul_eq_fourier, CircleMethod.norm_stdExp]

private lemma integrable_circle {ν : Measure UnitAddCircle} [IsFiniteMeasure ν] {E : Type*}
    [NormedAddCommGroup E] {f : UnitAddCircle → E} (hf : Continuous f) :
    Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma fourierCoeff_circle_series {P : Measure Ω} {Y : Ω → ℝ}
    (hsumm : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖)) :
    let c : ℤ → ℂ := fun ℓ ↦ ∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P
    let G : UnitAddCircle → ℂ := fun t ↦ ∑' ℓ : ℤ, c ℓ * fourier (T := (1 : ℝ)) ℓ t
    Summable (fun ℓ : ℤ ↦ ‖c ℓ‖) ∧ Continuous G ∧
      (∀ t, G t = (fourierCircleDensity P Y t : ℂ)) := by
  intro c G; have hc : Summable (fun ℓ : ℤ ↦ ‖c ℓ‖) := (summable_int_iff_ne_zero _).mpr hsumm
  have hGc : Continuous G := continuous_tsum
    (fun ℓ ↦ continuous_const.mul (fourier (T := (1 : ℝ)) ℓ).continuous) hc
    fun ℓ t ↦ by rw [norm_mul, norm_fourier_unit, mul_one]
  have hc_neg (ℓ : ℤ) : c (-ℓ) = star (c ℓ) := by
    simp only [c, Complex.star_def, ← integral_conj]; exact integral_congr_ae <|
      Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Int.cast_neg, neg_mul, ← CircleMethod.star_stdExp]; rfl
  refine ⟨hc, hGc, fun t ↦ Complex.ext rfl ?_⟩
  have hGr : G t = star (G t) := ((Equiv.neg ℤ).tsum_eq _).symm.trans <|
    (tsum_congr fun ℓ ↦ by rw [Equiv.neg_apply, hc_neg ℓ, fourier_neg]; simp).trans
      (Complex.conjCLE.map_tsum (f := fun ℓ : ℤ ↦ c ℓ * fourier (T := (1 : ℝ)) ℓ t)).symm
  have h := congrArg Complex.im hGr
  simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at h ⊢; linarith

/-- Continuity of `fourierCircleDensity P Y` under summability of the nonzero Fourier moments. -/
theorem continuous_fourierCircleDensity {P : Measure Ω} {Y : Ω → ℝ}
    (hsumm : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖)) :
    Continuous (fourierCircleDensity P Y) :=
  Complex.continuous_re.comp (fourierCoeff_circle_series hsumm).2.1

private lemma map_equivIco_haarAddCircle : (AddCircle.haarAddCircle : Measure UnitAddCircle).map
    (fun t ↦ (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)) = volume.restrict (Ico (0 : ℝ) 1) := by
  let ψ : UnitAddCircle → ℝ := fun t ↦ (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  have hψ : Measurable ψ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) =
      (volume.restrict (Ico (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, show (AddCircle.haarAddCircle :
      Measure UnitAddCircle) = volume from by simpa using
        (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm]
    simpa only [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq.symm
  have hid : (ψ ∘ ((↑) : ℝ → UnitAddCircle)) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] id :=
    (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by
      simp [ψ, AddCircle.coe_equivIco_mk_apply, Int.fract_eq_self.mpr hx]
  rw [hhaar, Measure.map_map hψ AddCircle.measurable_mk', Measure.map_congr hid, Measure.map_id]

section CircleMeasures
variable {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
  (hsumm : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖))
include hsumm
/-- Uniform sup-norm deviation bound `|g(t) - 1| ≤ ∑' ℓ ≠ 0, ‖𝔼[e(-ℓ Y)]‖`. -/
theorem abs_fourierCircleDensity_sub_one_le (t : UnitAddCircle) :
    |fourierCircleDensity P Y t - 1| ≤
      ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖ := by
  let f : ℤ → ℂ := fun ℓ ↦ (∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P) * fourier (T := (1 : ℝ)) ℓ t
  have hst : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖f ℓ.1‖) :=
    hsumm.congr fun ℓ ↦ by rw [norm_mul, norm_fourier_unit, mul_one]
  have h0 : ∑' x : ({0} : Set ℤ), f x.1 = 1 := (tsum_eq_single ⟨0, mem_singleton 0⟩ fun x hx ↦
    absurd (Subtype.ext (mem_singleton_iff.mp x.2)) hx).trans (by simp [f])
  have hG : (fourierCircleDensity P Y t : ℂ) = ∑' ℓ : ℤ, f ℓ :=
    ((fourierCoeff_circle_series hsumm).2.2 t).symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_one,
    show (fourierCircleDensity P Y t : ℂ) = 1 + ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, f ℓ.1 by
      rw [hG, ← ((finite_singleton 0).summable f).tsum_add_tsum_compl hst.of_norm, h0]; congr 1,
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hst).trans_eq <| tsum_congr fun ℓ ↦ by
    rw [norm_mul, norm_fourier_unit, mul_one]

include hY
private lemma integral_mul_fourierCircleDensity_eq_complex (φ : C(UnitAddCircle, ℂ)) :
    ∫ t : UnitAddCircle, φ t * (fourierCircleDensity P Y t : ℂ) ∂AddCircle.haarAddCircle =
      ∫ t : UnitAddCircle, φ t ∂(P.map (fun ω ↦ (Y ω : UnitAddCircle))) := by
  let c : ℤ → ℂ := fun ℓ ↦ ∫ ω, stdExp (-(ℓ : ℝ) * Y ω) ∂P; let F := fourier (T := (1 : ℝ))
  let G : UnitAddCircle → ℂ := fun t ↦ ∑' ℓ : ℤ, c ℓ * F ℓ t
  let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
  let μ := P.map (fun ω ↦ (Y ω : UnitAddCircle)); let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨hc, hGc, hGe⟩ := fourierCoeff_circle_series hsumm
  have hYc : AEMeasurable (fun ω ↦ (Y ω : UnitAddCircle)) P :=
    AddCircle.measurable_mk'.comp_aemeasurable hY
  have hL_bd (ψ : C(UnitAddCircle, ℂ)) :
      ‖(∫ t, ψ t * G t ∂haar) - ∫ t, ψ t ∂μ‖ ≤ ((∫ t, ‖G t‖ ∂haar) + 1) * ‖ψ‖ := by
    have h1 := norm_integral_le_of_norm_le (integrable_circle (ν := haar)
      (hGc.norm.const_mul ‖ψ‖)) (Eventually.of_forall fun t ↦ (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm t) (norm_nonneg _)))
    have h2 := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ ψ.norm_coe_le_norm)
    simp only [integral_const_mul, probReal_univ, mul_one] at h1 h2
    linarith [norm_sub_le (∫ t, ψ t * G t ∂haar) (∫ t, ψ t ∂μ)]
  let L : C(UnitAddCircle, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun ψ ↦ (∫ t, ψ t * G t ∂haar) - ∫ t, ψ t ∂μ
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        rw [integral_add (f := fun t ↦ ψ₁ t * G t) (g := fun t ↦ ψ₂ t * G t)
          (integrable_circle (ψ₁.continuous.mul hGc)) (integrable_circle (ψ₂.continuous.mul
            hGc)), integral_add (integrable_circle ψ₁.continuous) (integrable_circle
              ψ₂.continuous)]; ring
      map_smul' := fun a ψ ↦ by simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_assoc, RingHom.id_apply, integral_const_mul, mul_sub] }
    ((∫ t : UnitAddCircle, ‖G t‖ ∂haar) + 1) hL_bd
  have hGc_eq : fourierCoeff G = c := by
    rw [show G = fun t ↦ ∑' ℓ : ℤ, F ℓ t • c ℓ from funext fun t ↦ tsum_congr fun ℓ ↦
      by rw [smul_eq_mul, mul_comm]]; exact fourierCoeff_tsum_fourier_smul hc
  have hF (k : ℤ) : L (F k) = 0 := sub_eq_zero.mpr <| by
    have hk := congr_fun hGc_eq (-k); rw [fourierCoeff] at hk
    refine (by simpa [F, haar, smul_eq_mul] using hk : ∫ t, F k t * G t ∂haar = c (-k)).trans ?_
    rw [integral_map hYc (F k).continuous.aestronglyMeasurable]
    exact (integral_congr_ae <| Eventually.of_forall fun ω ↦ by
      rw [← CircleMethod.stdExp_int_mul_eq_fourier]; simp).symm
  have htop := (Submodule.span ℂ (range F)).topologicalClosure_minimal (t := LinearMap.ker
    L.toLinearMap) (Submodule.span_le.mpr <| by rintro _ ⟨k, rfl⟩; simp [LinearMap.mem_ker, hF k])
    (isClosed_eq L.continuous continuous_const)
  rw [span_fourier_closure_eq_top] at htop
  have hGf : G = fun t ↦ (fourierCircleDensity P Y t : ℂ) := funext hGe
  have heq : L φ = 0 := LinearMap.mem_ker.mp (htop Submodule.mem_top)
  simpa only [L, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, hGf,
    sub_eq_zero] using heq

/-- Nonnegativity of `fourierCircleDensity P Y` everywhere on `UnitAddCircle`. -/
theorem fourierCircleDensity_nonneg (t : UnitAddCircle) : 0 ≤ fourierCircleDensity P Y t := by
  by_contra hneg; push Not at hneg
  let g := fourierCircleDensity P Y; let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
  let φ : UnitAddCircle → ℝ := fun x ↦ max (-g x) 0
  have hg := continuous_fourierCircleDensity hsumm
  have hφ : Continuous φ := hg.neg.max continuous_const
  have hC := congrArg Complex.re (integral_mul_fourierCircleDensity_eq_complex hY hsumm
    ⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp hφ⟩)
  simp only [ContinuousMap.coe_mk, ← Complex.ofReal_mul] at hC
  rw [show (∫ t, ((φ t * g t : ℝ) : ℂ) ∂haar) = ((∫ t, φ t * g t ∂haar : ℝ) : ℂ) from
      integral_ofReal, show (∫ t, ((φ t : ℝ) : ℂ) ∂(P.map fun ω ↦ (Y ω : UnitAddCircle))) =
      ((∫ t, φ t ∂(P.map fun ω ↦ (Y ω : UnitAddCircle)) : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_re, Complex.ofReal_re] at hC
  have hhaar_nn : 0 ≤ ∫ x, φ x * g x ∂haar := hC ▸ integral_nonneg fun _ ↦ le_max_right _ _
  have hneg_nn (x : UnitAddCircle) : 0 ≤ -(φ x * g x) := by
    by_cases hx : 0 ≤ g x <;> [simp [φ, hx];
      (rw [show φ x = -g x from max_eq_left (by linarith)]; nlinarith)]
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hpos_int : 0 < ∫ x, -(φ x * g x) ∂haar := (hφ.mul hg).neg
    |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
      hneg_nn (show -(φ t * g t) ≠ 0 by
        rw [show φ t = -g t from max_eq_left (by linarith)]; nlinarith)
  rw [integral_neg] at hpos_int; linarith

/-- Exact pushforward density identity on `UnitAddCircle`. -/
theorem map_coe_unitAddCircle_eq_withDensity :
    P.map (fun ω ↦ (Y ω : UnitAddCircle)) = AddCircle.haarAddCircle.withDensity
      (fun t ↦ ENNReal.ofReal (fourierCircleDensity P Y t)) := by
  let g := fourierCircleDensity P Y; let haar : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hg := continuous_fourierCircleDensity hsumm; have hnn := fourierCircleDensity_nonneg hY hsumm
  have h1 := integral_mul_fourierCircleDensity_eq_complex hY hsumm 1
  simp only [ContinuousMap.coe_one, Pi.one_apply, one_mul, integral_const, probReal_univ,
    one_smul] at h1
  rw [show (∫ t, ((g t : ℝ) : ℂ) ∂haar) = ((∫ t, g t ∂haar : ℝ) : ℂ) from integral_ofReal] at h1
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have _ : IsProbabilityMeasure (haar.withDensity fun t ↦ ENNReal.ofReal (g t)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_circle hg) (Eventually.of_forall hnn),
      Complex.ofReal_inj.mp h1, ENNReal.ofReal_one]⟩
  refine (Measure.toProbabilityMeasure_inj _ _).mp
    (ProbabilityMeasure.ext_of_forall_integral_fourier_eq fun k ↦ ?_)
  simp only [Measure.coe_toProbabilityMeasure, TauCeti.Probability.integral_withDensity_ofReal
    hg.measurable.aemeasurable (Eventually.of_forall hnn), Complex.real_smul]
  simpa only [g, mul_comm (fourierCircleDensity P Y _ : ℂ)] using
    (integral_mul_fourierCircleDensity_eq_complex hY hsumm (fourier (T := (1 : ℝ)) k)).symm

/-- Existential density formulation on `UnitAddCircle`. -/
theorem exists_continuous_density_map_unitAddCircle :
    ∃ g : UnitAddCircle → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, |g t - 1| ≤
      ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖) ∧
      P.map (fun ω ↦ (Y ω : UnitAddCircle)) =
        AddCircle.haarAddCircle.withDensity (fun t ↦ ENNReal.ofReal (g t)) :=
  ⟨fourierCircleDensity P Y, continuous_fourierCircleDensity hsumm,
    fourierCircleDensity_nonneg hY hsumm, abs_fourierCircleDensity_sub_one_le hsumm,
    map_coe_unitAddCircle_eq_withDensity hY hsumm⟩

/-- General quantitative discrepancy bound for `Int.fract (Y ω)` on any measurable set `S ⊆ ℝ`. -/
theorem abs_map_fract_sub_volume_le {S : Set ℝ} (hS : MeasurableSet S) :
    |(P.map (fun ω ↦ Int.fract (Y ω))).real S - volume.real (S ∩ Ico 0 1)| ≤
      volume.real (S ∩ Ico 0 1) *
        ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖ := by
  let g := fourierCircleDensity P Y; let haar := (AddCircle.haarAddCircle : Measure UnitAddCircle)
  let ψ : UnitAddCircle → ℝ := fun t ↦ (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  have hψ : Measurable ψ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hg_int := integrable_circle (ν := haar) (continuous_fourierCircleDensity hsumm)
  have hvol : volume.real (S ∩ Ico 0 1) = haar.real (ψ ⁻¹' S) := by
    rw [show volume.real (S ∩ Ico 0 1) = (volume.restrict (Ico 0 1)).real S by
        rw [Measure.real, Measure.real, Measure.restrict_apply hS],
      ← map_equivIco_haarAddCircle, Measure.real, Measure.real, Measure.map_apply hψ hS]
  rw [show (P.map (fun ω ↦ Int.fract (Y ω))).real S - volume.real (S ∩ Ico 0 1) =
      ∫ t in ψ ⁻¹' S, (g t - 1) ∂haar by
    rw [show (fun ω ↦ Int.fract (Y ω)) = ψ ∘ (fun ω ↦ (Y ω : UnitAddCircle)) from funext fun ω ↦
        by simp [ψ, AddCircle.coe_equivIco_mk_apply],
      ← AEMeasurable.map_map_of_aemeasurable (f := fun ω ↦ (Y ω : UnitAddCircle)) (g := ψ)
        hψ.aemeasurable (AddCircle.measurable_mk'.comp_aemeasurable hY),
      map_coe_unitAddCircle_eq_withDensity hY hsumm, Measure.real, Measure.map_apply hψ hS, ←
      Measure.real_def, TauCeti.Probability.measureReal_withDensity_ofReal (Eventually.of_forall
        (fourierCircleDensity_nonneg hY hsumm)) (hψ hS)
        (continuous_fourierCircleDensity hsumm).measurable.aemeasurable, hvol, integral_sub
        hg_int.integrableOn (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul,
      mul_one]]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_ae (hg_int.integrableOn.sub
    (integrableOn_const (by simp))).abs (integrableOn_const (by simp))
    (Eventually.of_forall (abs_fourierCircleDensity_sub_one_le hsumm))).trans_eq ?_)
  rw [setIntegral_const, smul_eq_mul, hvol]

/-- Quantitative discrepancy bound on closed subintervals `Icc c d` ($0 \le c \le d \le 1$). -/
theorem abs_map_fract_Icc_sub_le {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    |(P.map (fun ω ↦ Int.fract (Y ω))).real (Icc c d) - (d - c)| ≤
      (d - c) * ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖ := by
  have hle : volume (Ico c d) ≤ volume (Icc c d ∩ Ico 0 1) :=
    measure_mono fun x hx ↦ ⟨⟨hx.1, hx.2.le⟩, hc.trans hx.1, hx.2.trans_le hd⟩
  have hge : volume (Icc c d ∩ Ico 0 1) ≤ volume (Icc c d) := measure_mono inter_subset_left
  rw [Real.volume_Ico] at hle; rw [Real.volume_Icc] at hge
  have hv : volume.real (Icc c d ∩ Ico 0 1) = d - c := by
    rw [measureReal_def, le_antisymm hge hle, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  simpa only [hv] using abs_map_fract_sub_volume_le hY hsumm (measurableSet_Icc (a := c) (b := d))

/-- Quantitative discrepancy bound on half-open intervals `Ico c d` ($0 \le c \le d \le 1$). -/
theorem abs_map_fract_Ico_sub_le {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    |(P.map (fun ω ↦ Int.fract (Y ω))).real (Ico c d) - (d - c)| ≤
      (d - c) * ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Y ω) ∂P‖ := by
  have hv : volume.real (Ico c d ∩ Ico 0 1) = d - c := by
    rw [inter_eq_self_of_subset_left (s := Ico c d) (t := Ico 0 1)
      fun _ hx ↦ ⟨hc.trans hx.1, hx.2.trans_le hd⟩, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
  simpa only [hv] using abs_map_fract_sub_volume_le hY hsumm (measurableSet_Ico (a := c) (b := d))
end CircleMeasures

private lemma tsum_norm_scale_finsetProd_eq {ι : Type*} {P : Measure Ω} {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω)
    (s : Finset ι) {b V : ℝ} (hb : 1 < b) (hV : 0 < V) (f : ι → ℝ → ℝ)
    (hf_meas : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioi 0)))
    (hf_nn : ∀ i ∈ s, 0 ≤ᵐ[volume.restrict (Ioi 0)] f i) (hmap : ∀ i ∈ s, P.map (X i) =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (f i) t))) :
    (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (V * ∏ i ∈ s, X i ω)) ∂P‖) =
    (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖∏ i ∈ s, mellinLogCharCoeff (f i) b ℓ.1‖) := by
  ext ℓ; rw [integral_stdExp_neg_logb_scale_finsetProd_eq_mellin hIndep hX hX_pos s hb hV f
    hf_meas hf_nn hmap ℓ.1, norm_mul, CircleMethod.norm_stdExp, one_mul]

private lemma map_mantissa_Iic_eq_map_fract_logb_Icc {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : AEMeasurable Z P) {b a : ℝ} (hb : 1 < b) (ha1 : 1 ≤ a) :
    P.map (fun ω ↦ PaperLib.Real.mantissa b (Z ω)) (Iic a) =
      P.map (fun ω ↦ Int.fract (Real.logb b (Z ω))) (Icc 0 (Real.logb b a)) := by
  rw [Measure.map_apply_of_aemeasurable (f := fun ω ↦ PaperLib.Real.mantissa b (Z ω))
      ((PaperLib.Real.measurable_mantissa b).comp_aemeasurable hZ) measurableSet_Iic,
    Measure.map_apply_of_aemeasurable (f := fun ω ↦ Int.fract (Real.logb b (Z ω)))
      (measurable_fract.comp_aemeasurable (aemeasurable_logb b hZ)) measurableSet_Icc]
  congr 1; ext ω; simp only [mem_preimage, mem_Iic, mem_Icc, Int.fract_nonneg, true_and,
    PaperLib.Real.mantissa_def]; exact (Real.le_logb_iff_rpow_le hb (zero_lt_one.trans_le ha1)).symm

private lemma logb_le_one {b a : ℝ} (hb : 1 < b) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    Real.logb b a ≤ 1 :=
  (Real.logb_le_logb_of_le hb (zero_lt_one.trans_le ha1) hab).trans_eq (Real.logb_self_eq_one hb)

section ScaleFinsetProd
variable {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
  (hIndep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) (hX_pos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω)
  (s : Finset ι) {b V : ℝ} (hb : 1 < b) (hV : 0 < V) (f : ι → ℝ → ℝ)
  (hf_meas : ∀ i ∈ s, AEMeasurable (f i) (volume.restrict (Ioi 0)))
  (hf_nn : ∀ i ∈ s, 0 ≤ᵐ[volume.restrict (Ioi 0)] f i) (hmap : ∀ i ∈ s, P.map (X i) =
    volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (f i) t)))
  (hsumm : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ ‖∏ i ∈ s, mellinLogCharCoeff (f i) b ℓ.1‖))
include hIndep hX hX_pos hb hV hf_meas hf_nn hmap hsumm
/-- Quantitative `Int.fract (log_b (V * ∏ i ∈ s, X_i))` discrepancy bound on `Icc c d`. -/
theorem abs_map_fract_logb_scale_finsetProd_sub_le {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1) :
    |(P.map (fun ω ↦ Int.fract (Real.logb b (V * ∏ i ∈ s, X i ω)))).real (Icc c d) -
        (d - c)| ≤
      (d - c) * ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∏ i ∈ s, mellinLogCharCoeff (f i) b ℓ.1‖ := by
  have heq := tsum_norm_scale_finsetProd_eq hIndep hX hX_pos s hb hV f hf_meas hf_nn hmap
  have h := abs_map_fract_Icc_sub_le (aemeasurable_logb b (aemeasurable_scale_prod hX s V))
    (heq ▸ hsumm) hc hcd hd; rwa [heq] at h

/-- Quantitative mantissa cumulative discrepancy bound on `Iic a` ($1 \le a \le b$). -/
theorem abs_map_mantissa_Iic_scale_finsetProd_sub_le {a : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    |(P.map (fun ω ↦ PaperLib.Real.mantissa b (V * ∏ i ∈ s, X i ω))).real (Iic a) - Real.logb b a| ≤
      Real.logb b a * ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖∏ i ∈ s, mellinLogCharCoeff (f i) b ℓ.1‖ := by
  rw [show (P.map (fun ω ↦ PaperLib.Real.mantissa b (V * ∏ i ∈ s, X i ω))).real (Iic a) =
    (P.map (fun ω ↦ Int.fract (Real.logb b (V * ∏ i ∈ s, X i ω)))).real (Icc 0 (Real.logb b a))
      by simp only [Measure.real, map_mantissa_Iic_eq_map_fract_logb_Icc
        (aemeasurable_scale_prod hX s V) hb ha1]]
  simpa only [sub_zero] using abs_map_fract_logb_scale_finsetProd_sub_le hIndep hX hX_pos s hb hV
    f hf_meas hf_nn hmap hsumm le_rfl (Real.logb_nonneg hb ha1) (logb_le_one hb ha1 hab)
end ScaleFinsetProd
end CircleDiscrepancy

/-! ### Section 3: General Mellin Product Benford Theorems, Convolution, and $L^2$ Sufficiency -/

section ProductBenford
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_ennreal_ofReal_tsum_of_real {α : Type*} {F : ℕ → α → ℝ}
    (hF : ∀ n i, 0 ≤ F n i) (hs : ∀ᶠ n in atTop, Summable (F n))
    (hl : Tendsto (fun n ↦ ∑' i, F n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (F n i)) atTop (𝓝 0) :=
  (Tendsto.congr' (hs.mono fun n hn ↦ ENNReal.ofReal_tsum_of_nonneg (hF n) hn)) <| by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl

private lemma eventually_summable_and_tendsto_real_of_ennreal {α : Type*} {F : ℕ → α → ℝ}
    (hF : ∀ n i, 0 ≤ F n i) (hl : Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (F n i)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, Summable (F n)) ∧ Tendsto (fun n ↦ ∑' i, F n i) atTop (𝓝 0) := by
  have hs : ∀ᶠ n in atTop, Summable (F n) := (hl.eventually (Iio_mem_nhds
    ENNReal.zero_lt_top)).mono fun n hn ↦ by
      simpa [Real.coe_toNNReal _ (hF n _)] using
        NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hn.ne)
  exact ⟨hs, ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl).congr'
    (hs.mono fun n hn ↦ by simp [← ENNReal.ofReal_tsum_of_nonneg (hF n) hn,
      tsum_nonneg (hF n)])⟩

/-- Fourier-series Benford convergence (`ENNReal` `tsum` hypothesis). -/
theorem tendsToBenford_of_tendsto_tsum_ennreal_norm_fourier {b : ℝ} (hb : 1 < b)
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖) atTop (𝓝 0)) :
    TendsToBenford b Z P := by
  rw [tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero_int hb hZ]; intro h hh
  have h0 : Tendsto (fun n ↦
      ENNReal.ofReal ‖∫ ω, stdExp ((h : ℝ) * Real.logb b (Z n ω)) ∂P‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    simpa only [show (h : ℝ) = -((-h : ℤ) : ℝ) by simp] using le_tsum (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ENNReal.ofReal ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖)
      ⟨-h, neg_ne_zero.mpr hh⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (norm_nonneg _)]
      using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0

/-- Fourier-series Benford convergence (real `tsum` + eventual summability hypothesis). -/
theorem tendsToBenford_of_tendsto_tsum_norm_fourier {b : ℝ} (hb : 1 < b)
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P)
    (hsumm : ∀ᶠ n in atTop, Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖))
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖) atTop (𝓝 0)) :
    TendsToBenford b Z P :=
  tendsToBenford_of_tendsto_tsum_ennreal_norm_fourier hb hZ
    (tendsto_ennreal_ofReal_tsum_of_real (fun _ _ ↦ norm_nonneg _) hsumm hlim)

/-- Convergence of `Int.fract (log_b (Z_n))` on `[c, d] ⊆ [0, 1]` (`ENNReal` tail limit). -/
theorem tendsto_map_fract_Icc_of_tendsto_tsum_ennreal_norm_fourier {b : ℝ}
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖) atTop (𝓝 0))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Tendsto (fun n ↦ (P.map (fun ω ↦ Int.fract (Real.logb b (Z n ω)))).real (Icc c d))
      atTop (𝓝 (d - c)) := by
  obtain ⟨hsumm, hreal⟩ :=
    eventually_summable_and_tendsto_real_of_ennreal (fun _ _ ↦ norm_nonneg _) hlim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hsumm.mono fun n hn ↦ by
      simpa only [Real.norm_eq_abs] using abs_map_fract_Icc_sub_le (aemeasurable_logb b (hZ n))
        hn hc hcd hd) (by simpa only [mul_zero] using hreal.const_mul (d - c)))

/-- Real-`tsum` variant of `tendsto_map_fract_Icc_of_tendsto_tsum_ennreal_norm_fourier`. -/
theorem tendsto_map_fract_Icc_of_tendsto_tsum_norm_fourier {b : ℝ}
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hZ : ∀ n, AEMeasurable (Z n) P)
    (hsumm : ∀ᶠ n in atTop, Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖))
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ‖∫ ω, stdExp (-(ℓ.1 : ℝ) * Real.logb b (Z n ω)) ∂P‖) atTop (𝓝 0))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Tendsto (fun n ↦ (P.map (fun ω ↦ Int.fract (Real.logb b (Z n ω)))).real (Icc c d))
      atTop (𝓝 (d - c)) :=
  tendsto_map_fract_Icc_of_tendsto_tsum_ennreal_norm_fourier hZ
    (tendsto_ennreal_ofReal_tsum_of_real (fun _ _ ↦ norm_nonneg _) hsumm hlim) hc hcd hd

section MellinFinsetProd
variable {ι : Type*} {b : ℝ} (hb : 1 < b) {P : Measure Ω} [IsProbabilityMeasure P]
  {s : ℕ → Finset ι} {X : ℕ → ι → Ω → ℝ} (hIndep : ∀ n, iIndepFun (X n) P)
  (hX : ∀ n k, AEMeasurable (X n k) P) (hX_pos : ∀ n k, ∀ᵐ ω ∂P, 0 < X n k ω)
  (f : ℕ → ι → ℝ → ℝ) (hf_meas : ∀ n, ∀ k ∈ s n, AEMeasurable (f n k) (volume.restrict (Ioi 0)))
  (hf_nn : ∀ n, ∀ k ∈ s n, 0 ≤ᵐ[volume.restrict (Ioi 0)] f n k)
  (hmap : ∀ n, ∀ k ∈ s n, P.map (X n k) =
    volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (f n k) t)))
include hb hIndep hX hX_pos hf_meas hf_nn hmap

omit [IsProbabilityMeasure P] in
private lemma tendsto_ennreal_fourier_of_mellin {V : ℕ → ℝ} (hV : ∀ n, 0 < V n)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ENNReal.ofReal ‖∫ ω,
      stdExp (-(ℓ.1 : ℝ) * Real.logb b (V n * ∏ k ∈ s n, X n k ω)) ∂P‖) atTop (𝓝 0) :=
  hlim.congr fun n ↦ tsum_congr fun ℓ ↦ congrArg ENNReal.ofReal (congrFun
    (tsum_norm_scale_finsetProd_eq (hIndep n) (hX n) (hX_pos n) (s n) hb (hV n) (f n)
      (hf_meas n) (hf_nn n) (hmap n)) ℓ).symm

/-- General Mellin product Benford theorem for `Z n ω = V n * ∏ k ∈ s n, X n k ω`. -/
theorem tendsToBenford_scale_finsetProd_of_mellin {V : ℕ → ℝ} (hV : ∀ n, 0 < V n)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0)) :
    TendsToBenford b (fun n ω ↦ V n * ∏ k ∈ s n, X n k ω) P :=
  tendsToBenford_of_tendsto_tsum_ennreal_norm_fourier hb
    (fun n ↦ aemeasurable_scale_prod (hX n) (s n) (V n))
    (tendsto_ennreal_fourier_of_mellin hb hIndep hX hX_pos f hf_meas hf_nn hmap hV hlim)

/-- Unscaled (`V = 1`) Mellin product Benford theorem for `∏ k ∈ s n, X n k ω`. -/
theorem tendsToBenford_finsetProd_of_mellin
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0)) :
    TendsToBenford b (fun n ω ↦ ∏ k ∈ s n, X n k ω) P := by
  simpa only [one_mul] using tendsToBenford_scale_finsetProd_of_mellin hb hIndep hX hX_pos f
    hf_meas hf_nn hmap (V := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hlim

/-- Real-`tsum` Mellin product Benford theorem for `∏ k ∈ s n, X n k ω`. -/
theorem tendsToBenford_finsetProd_of_mellin_real
    (hsumm : ∀ᶠ n in atTop, Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖))
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0)) :
    TendsToBenford b (fun n ω ↦ ∏ k ∈ s n, X n k ω) P :=
  tendsToBenford_finsetProd_of_mellin hb hIndep hX hX_pos f hf_meas hf_nn hmap
    (tendsto_ennreal_ofReal_tsum_of_real (fun _ _ ↦ norm_nonneg _) hsumm hlim)

/-- Convergence of `Int.fract (log_b (V_n * ∏ k ∈ s_n, X_{n,k}))` on `[c, d] ⊆ [0, 1]`. -/
theorem tendsto_map_fract_logb_Icc_finsetProd_of_mellin {V : ℕ → ℝ} (hV : ∀ n, 0 < V n)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Tendsto (fun n ↦ (P.map (fun ω ↦
      Int.fract (Real.logb b (V n * ∏ k ∈ s n, X n k ω)))).real (Icc c d)) atTop (𝓝 (d - c)) :=
  tendsto_map_fract_Icc_of_tendsto_tsum_ennreal_norm_fourier
    (fun n ↦ aemeasurable_scale_prod (hX n) (s n) (V n))
    (tendsto_ennreal_fourier_of_mellin hb hIndep hX hX_pos f hf_meas hf_nn hmap hV hlim) hc hcd hd

/-- Convergence of `P(mantissa b (V_n * ∏ k ∈ s_n, X_{n,k}) ≤ a) → log_b a` ($1 \le a \le b$). -/
theorem tendsto_map_mantissa_Iic_finsetProd_of_mellin {V : ℕ → ℝ} (hV : ∀ n, 0 < V n)
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ s n, mellinLogCharCoeff (f n k) b ℓ.1‖) atTop (𝓝 0))
    {a : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n ↦ (P.map (fun ω ↦
      PaperLib.Real.mantissa b (V n * ∏ k ∈ s n,
        X n k ω))).real (Iic a)) atTop (𝓝 (Real.logb b a)) := by
  have h := tendsto_map_fract_logb_Icc_finsetProd_of_mellin hb hIndep hX hX_pos f hf_meas hf_nn
    hmap hV hlim le_rfl (Real.logb_nonneg hb ha1) (logb_le_one hb ha1 hab)
  rw [sub_zero] at h; refine h.congr fun n ↦ ?_
  simpa only [Measure.real] using congrArg ENNReal.toReal (map_mantissa_Iic_eq_map_fract_logb_Icc
    (aemeasurable_scale_prod (hX n) (s n) (V n)) hb ha1).symm
end MellinFinsetProd

/-- Running-product Mellin Benford theorem for `∏ k ∈ Finset.range n, X k ω`. -/
theorem tendsToBenford_range_prod_of_mellin {b : ℝ} (hb : 1 < b)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P)
    (hX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < X k ω) (f : ℕ → ℝ → ℝ)
    (hf_meas : ∀ k, AEMeasurable (f k) (volume.restrict (Ioi 0)))
    (hf_nn : ∀ k, 0 ≤ᵐ[volume.restrict (Ioi 0)] f k) (hmap : ∀ k, P.map (X k) =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (f k) t)))
    (hlim : Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ENNReal.ofReal ‖∏ k ∈ Finset.range n, mellinLogCharCoeff (f k) b ℓ.1‖) atTop (𝓝 0)) :
    TendsToBenford b (fun n ω ↦ ∏ k ∈ Finset.range n, X k ω) P :=
  tendsToBenford_finsetProd_of_mellin hb (fun _ ↦ hIndep) (fun _ ↦ hX) (fun _ ↦ hX_pos)
    (fun _ ↦ f) (fun _ k _ ↦ hf_meas k) (fun _ k _ ↦ hf_nn k) (fun _ k _ ↦ hmap k) hlim

/-! #### Multiplicative Convolution Bridge (`MeasureTheory.mellinMulConv`) -/

private lemma mellinConvergent_ofReal_at_one {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0) volume) :
    MellinConvergent (fun t : ℝ ↦ (f t : ℂ)) 1 := by
  rw [MellinConvergent, IntegrableOn]; simpa only [Function.comp_def, Complex.ofRealCLM_apply,
    sub_self, Complex.cpow_zero, one_smul] using Complex.ofRealCLM.integrable_comp hf

private lemma integral_ofReal_mellinMulConv (f g : ℝ → ℝ) (x : ℝ) :
    mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x =
      ((∫ t in Ioi 0, t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) := by
  rw [mellinMulConv_eq_integral, show (fun t : ℝ ↦ t⁻¹ • ((f (x / t) : ℂ) * (g t : ℂ))) =
    fun t : ℝ ↦ ((t⁻¹ * (f (x / t) * g t) : ℝ) : ℂ) from by ext t; simp [Complex.real_smul]]
  exact integral_ofReal

/-- Real-valuedness of `mellinMulConv (fun t ↦ (f t : ℂ)) (fun t ↦ (g t : ℂ))`. -/
theorem ofReal_re_mellinMulConv (f g : ℝ → ℝ) (x : ℝ) :
    ((mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re : ℂ) =
      mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x := by
  rw [integral_ofReal_mellinMulConv, Complex.ofReal_re]

/-- Integrability on $(0, \infty)$ of `(mellinMulConv f g).re` for $f, g \in L^1((0, \infty))$. -/
theorem integrableOn_re_mellinMulConv {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) :
    IntegrableOn (fun x ↦
      (mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re) (Ioi 0) volume := by
  rw [IntegrableOn]; exact Complex.reCLM.integrable_comp <| by
    simpa only [MellinConvergent, IntegrableOn, sub_self, Complex.cpow_zero, one_smul] using
      (mellinConvergent_ofReal_at_one hf).mellinMulConv (mellinConvergent_ofReal_at_one hg)

private lemma eq_re_mellinMulConv_of_ae_eq {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf_ae : f₁ =ᵐ[volume.restrict (Ioi 0)] f₂) (hg_ae : g₁ =ᵐ[volume.restrict (Ioi 0)] g₂)
    {x : ℝ} (hx : 0 < x) :
    (mellinMulConv (fun t : ℝ ↦ (f₁ t : ℂ)) (fun t : ℝ ↦ (g₁ t : ℂ)) x).re =
      (mellinMulConv (fun t : ℝ ↦ (f₂ t : ℂ)) (fun t : ℝ ↦ (g₂ t : ℂ)) x).re := by
  have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (s := Ioi 0 ∩ {u : ℝ | f₁ u ≠ f₂ u}) (fun _ hu ↦ ((differentiableAt_const x).div
      differentiableAt_id hu.1.ne').differentiableWithinAt)
    (by rwa [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi, ← ae_iff])
  have hf_div : (fun t : ℝ ↦ f₁ (x / t)) =ᵐ[volume.restrict (Ioi 0)] fun t ↦ f₂ (x / t) := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioi]
    refine measure_mono_null ?_ himg; rintro t ⟨h1, h2⟩
    exact ⟨x / t, ⟨div_pos hx h2, h1⟩, div_div_cancel₀ hx.ne'⟩
  rw [mellinMulConv_eq_integral, mellinMulConv_eq_integral]
  exact congrArg Complex.re <| integral_congr_ae <| by
    filter_upwards [hf_div, hg_ae] with t hft hgt; rw [hft, hgt]

/-- Nonnegativity on $(0, \infty)$ of `(mellinMulConv f g x).re` for nonnegative densities. -/
theorem nonneg_re_mellinMulConv_of_Ioi {f g : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f)
    (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g) {x : ℝ} (hx : 0 < x) :
    0 ≤ (mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re := by
  rw [eq_re_mellinMulConv_of_ae_eq (hf_nn.mono fun _ ht ↦ (max_eq_left ht).symm)
    (hg_nn.mono fun _ ht ↦ (max_eq_left ht).symm) hx, integral_ofReal_mellinMulConv,
    Complex.ofReal_re]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (le_max_right _ _) (le_max_right _ _))

/-- Multiplicativity of `mellinLogCharCoeff` under `MeasureTheory.mellinMulConv`. -/
theorem mellinLogCharCoeff_re_mellinMulConv {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) (b : ℝ) (ℓ : ℤ) :
    mellinLogCharCoeff (fun x ↦
        (mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re) b ℓ =
      mellinLogCharCoeff f b ℓ * mellinLogCharCoeff g b ℓ := by
  set s : ℂ := 1 - 2 * Real.pi * Complex.I * (ℓ : ℂ) / Real.log b
  have hsre : (s.re : ℂ) = 1 := by simp [s, div_eq_mul_inv, Complex.mul_re]
  have hc1 := mellinConvergent_iff_re.mpr (hsre ▸ mellinConvergent_ofReal_at_one hf)
  have hc2 := mellinConvergent_iff_re.mpr (hsre ▸ mellinConvergent_ofReal_at_one hg)
  rw [mellinLogCharCoeff_apply, mellinLogCharCoeff_apply, mellinLogCharCoeff_apply,
    ← mellin_mellinMulConv hc1 hc2]
  exact congrArg (mellin · s) (funext fun x ↦ ofReal_re_mellinMulConv f g x)

private lemma exists_measurable_nonneg_ae_eq {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    ∃ f' : ℝ → ℝ, Measurable f' ∧ (∀ t, 0 ≤ f' t) ∧ f' =ᵐ[volume.restrict (Ioi 0)] f :=
  ⟨fun t ↦ max (hf.mk f t) 0, hf.measurable_mk.max measurable_const, fun _ ↦ le_max_right _ _, by
    filter_upwards [hf.ae_eq_mk, hnn] with t h1 h2; simp [← h1, show 0 ≤ f t from h2]⟩

private lemma ioiDens_congr_ae {h m : ℝ → ℝ} (hae : h =ᵐ[volume.restrict (Ioi 0)] m) :
    ioiDens m = ioiDens h :=
  withDensity_congr_ae (((ae_restrict_iff' measurableSet_Ioi).mp hae).mono fun t ht ↦ by
    by_cases hm : t ∈ Ioi 0 <;> simp [hm, ht])

private lemma withDensity_Ioi_prod_mul_eq {f g : ℝ → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_nn : ∀ t, 0 ≤ f t) {S : Set ℝ} (hS : MeasurableSet S) :
    ((ioiDens f).prod (ioiDens g)) {p : ℝ × ℝ | p.1 * p.2 ∈ S} =
    ∫⁻ u in Ioi 0, S.indicator 1 u * ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * (f (u / y) * g y)) := by
  let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((Ioi 0).indicator g t)
  have hG : Measurable G :=
    ENNReal.continuous_ofReal.measurable.comp (hg_meas.indicator measurableSet_Ioi)
  rw [show {p : ℝ × ℝ | p.1 * p.2 ∈ S} = (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' S from rfl,
    Measure.prod_apply_symm (hS.preimage (by fun_prop))]
  have hinner (y : ℝ) : (ioiDens f) ((fun x ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' S)) =
      ∫⁻ x in Ioi 0, S.indicator 1 (x * y) * ENNReal.ofReal (f x) := by
    have hs : MeasurableSet {x : ℝ | x * y ∈ S} := hS.preimage (measurable_id'.mul_const y)
    rw [show ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' S)) = {x | x * y ∈ S}
      from rfl, ioiDens, withDensity_apply _ hs, ← lintegral_indicator hs,
      ← lintegral_indicator measurableSet_Ioi]
    congr 1 with x; by_cases hx0 : x ∈ Ioi 0 <;> by_cases hxy : x * y ∈ S <;> simp [hx0, hxy]
  have hm_in : Measurable fun y : ℝ ↦
      ∫⁻ x in Ioi 0, S.indicator 1 (x * y) * ENNReal.ofReal (f x) :=
    Measurable.lintegral_prod_left' (((measurable_const.indicator hS).comp
      (measurable_fst.mul measurable_snd)).mul ((ENNReal.continuous_ofReal.measurable.comp
        hf_meas).comp measurable_fst))
  have hswap : ∫⁻ y, (G * fun y ↦ ∫⁻ x in Ioi 0, S.indicator 1 (x * y) * ENNReal.ofReal (f x)) y =
      ∫⁻ y in Ioi 0, ∫⁻ u in Ioi 0,
        S.indicator 1 u * ENNReal.ofReal (y⁻¹ * (f (u / y) * g y)) := by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ioi 0
    · simp only [Pi.mul_apply, G, indicator_of_mem hy]
      have hch := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ)))
        (fun x _ ↦ ((hasDerivAt_id x).mul_const y).hasDerivWithinAt)
        (mul_left_injective₀ hy.ne').injOn
        (fun u ↦ S.indicator 1 u * ENNReal.ofReal (y⁻¹ * (f (u / y) * g y)))
      dsimp only [id_eq] at hch
      rw [show (fun x : ℝ ↦ x * y) '' Ioi 0 = Ioi 0 from ext fun u ↦ ⟨fun ⟨_, hx, e⟩ ↦
        e ▸ mul_pos hx hy, fun hu ↦ ⟨u / y, div_pos hu hy, div_mul_cancel₀ _ hy.ne'⟩⟩] at hch
      rw [hch, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [one_mul, abs_of_pos hy, mul_div_cancel_right₀ x hy.ne', mul_left_comm (ENNReal.ofReal y),
        ← ENNReal.ofReal_mul hy.le, mul_inv_cancel_left₀ hy.ne', ENNReal.ofReal_mul (hf_nn x),
        mul_comm (ENNReal.ofReal (f x)), mul_left_comm]
    · simp [G, hy]
  rw [lintegral_congr hinner, lintegral_withDensity_eq_lintegral_mul _ hG hm_in, hswap,
    lintegral_lintegral_swap]
  · exact setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      lintegral_const_mul' _ _ (by by_cases hu : u ∈ S <;> simp [hu])
  · exact (((measurable_const.indicator hS).comp measurable_snd).mul
      (ENNReal.continuous_ofReal.measurable.comp ((measurable_inv.comp measurable_fst).mul
        ((hf_meas.comp (measurable_snd.div measurable_fst)).mul
          (hg_meas.comp measurable_fst))))).aemeasurable

/-- Law of `X * Y` for independent densities `f, g` on `(0, ∞)` via `mellinMulConv`. -/
theorem map_mul_eq_withDensity_mellinMulConv {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f g : ℝ → ℝ} (hf_meas : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg_meas : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) (hg_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hX_map : P.map X = volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator f t)))
    (hY_map : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator g t))) :
    P.map (fun ω ↦ X ω * Y ω) = volume.withDensity (fun u ↦ ENNReal.ofReal ((Ioi 0).indicator
      (fun x ↦ (mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re) u)) := by
  let μ0 := volume.restrict (Ioi (0 : ℝ)); let conv : ℝ → ℝ :=
    fun x ↦ (mellinMulConv (fun t : ℝ ↦ (f t : ℂ)) (fun t : ℝ ↦ (g t : ℂ)) x).re
  obtain ⟨f', hf'_m, hf'_nn, hf'_ae⟩ := exists_measurable_nonneg_ae_eq hf_meas hf_nn
  obtain ⟨g', hg'_m, hg'_nn, hg'_ae⟩ := exists_measurable_nonneg_ae_eq hg_meas hg_nn
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (ioiDens f').prod (ioiDens g') := by
    rw [← ioiDens_congr_ae hf'_ae, ← ioiDens_congr_ae hg'_ae]
    change _ = (volume.withDensity _).prod (volume.withDensity _)
    rw [← hX_map, ← hY_map]; exact (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY
  have htot : ∫⁻ u in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * (f' (u / y) * g' y)) < ⊤ := by
    have h1 := withDensity_Ioi_prod_mul_eq hf'_m hg'_m hf'_nn MeasurableSet.univ
    simp only [indicator_univ, Pi.one_apply, one_mul, mem_univ, ofPred_true] at h1
    rw [← hprod, Measure.map_apply_of_aemeasurable (hX.prodMk hY) MeasurableSet.univ,
      preimage_univ] at h1; exact h1 ▸ measure_lt_top P univ
  have hconv : (fun u : ℝ ↦ ∫⁻ y in Ioi 0, ENNReal.ofReal (y⁻¹ * (f' (u / y) * g' y)))
      =ᵐ[μ0] fun u : ℝ ↦ ENNReal.ofReal (conv u) := by
    filter_upwards [ae_lt_top ((ENNReal.continuous_ofReal.measurable.comp
      ((measurable_inv.comp measurable_snd).mul ((hf'_m.comp (measurable_fst.div
        measurable_snd)).mul (hg'_m.comp measurable_snd)))).lintegral_prod_right') htot.ne,
      ae_restrict_mem measurableSet_Ioi] with u hu_fin hu_pos
    have hq_nn : 0 ≤ᵐ[μ0] fun y : ℝ ↦ y⁻¹ * (f' (u / y) * g' y) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦
        mul_nonneg (inv_nonneg.mpr hy.le) (mul_nonneg (hf'_nn _) (hg'_nn _))
    have hq_int : IntegrableOn (fun y : ℝ ↦ y⁻¹ * (f' (u / y) * g' y)) (Ioi 0) volume :=
      ⟨(measurable_inv.mul ((hf'_m.comp (measurable_const.div measurable_id)).mul
        hg'_m)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hq_nn).mpr hu_fin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int hq_nn]; congr 1
    rw [← Complex.ofReal_re (∫ y in Ioi 0, y⁻¹ * (f' (u / y) * g' y)),
      ← integral_ofReal_mellinMulConv f' g' u]
    exact eq_re_mellinMulConv_of_ae_eq hf'_ae hg'_ae hu_pos
  ext S hS
  rw [Measure.map_apply_of_aemeasurable (f := fun ω ↦ X ω * Y ω) (hX.mul hY) hS,
    show (fun ω ↦ X ω * Y ω) ⁻¹' S =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' S) from rfl,
    ← Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hS.preimage (by fun_prop)),
    show ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' S) = {p : ℝ × ℝ | p.1 * p.2 ∈ S} from rfl, hprod,
    withDensity_Ioi_prod_mul_eq hf'_m hg'_m hf'_nn hS, withDensity_apply _ hS,
    lintegral_congr_ae (hconv.mono fun u hu ↦ by dsimp only at hu; rw [hu]),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hS]
  dsimp only [conv]; exact lintegral_congr fun u ↦ by
    by_cases huS : u ∈ S <;> by_cases hu0 : u ∈ Ioi 0 <;> simp [huS, hu0]

/-! #### Finite-Index $L^2((0, 1])$ and Compact-Support Sufficiency Criteria -/

/-- Logarithmic-coordinate periodized density of `g` (`mantissaLogDensity ∘ periodized`). -/
noncomputable def logbPeriodizedDensity (b : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  mantissaLogDensity b (mantissaPeriodizedDensity b g) u

/-- Unapplied definitional equality for `logbPeriodizedDensity`. -/
theorem logbPeriodizedDensity_def (b : ℝ) (g : ℝ → ℝ) :
    logbPeriodizedDensity b g = mantissaLogDensity b (mantissaPeriodizedDensity b g) := by
  ext u; rw [logbPeriodizedDensity]

/-- Pointwise evaluation equation for `logbPeriodizedDensity`. -/
@[simp, grind =] theorem logbPeriodizedDensity_apply (b : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    logbPeriodizedDensity b g u = b ^ u * Real.log b * ∑' m : ℤ, b ^ m * g (b ^ m * b ^ u) := by
  rw [logbPeriodizedDensity_def, mantissaLogDensity_def, mantissaPeriodizedDensity_def]

/-- Fourier coefficients on `[0, 1)` of `logbPeriodizedDensity b g` equal `mellinLogCharCoeff`. -/
theorem fourierCoeffOn_logbPeriodizedDensity {b : ℝ} (hb : 1 < b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0) volume) (ℓ : ℤ) :
    fourierCoeffOn zero_lt_one (fun u : ℝ ↦ (logbPeriodizedDensity b g u : ℂ)) ℓ =
      mellinLogCharCoeff g b ℓ := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, intervalIntegral.integral_of_le
    zero_le_one, ← MeasureTheory.integral_Ico_eq_integral_Ioc, show ∫ u in Ico (0 : ℝ) 1,
      fourier (T := (1 : ℝ)) (-ℓ) (u : UnitAddCircle) • (logbPeriodizedDensity b g u : ℂ) =
      ∫ u in Ico (0 : ℝ) 1, (mantissaLogDensity b (mantissaPeriodizedDensity b g) u : ℂ) *
        stdExp ((-(ℓ : ℝ)) * u) from setIntegral_congr_fun measurableSet_Ico fun u _ ↦ by
      rw [smul_eq_mul, mul_comm, logbPeriodizedDensity_def, fourier_coe_apply,
        CircleMethod.stdExp_def]; congr 2; simp only [Int.cast_neg]; push_cast; ring]
  have h1 := integral_stdExp_logb_Ico_eq_mantissaLogDensity hb (mantissaPeriodizedDensity b g) (-ℓ)
  have h2 := integral_stdExp_logb_eq_integral_mantissaPeriodizedDensity hb hg (-ℓ)
  rw [Int.cast_neg] at h1 h2
  exact h1.symm.trans (h2.symm.trans (mellinLogCharCoeff_eq_integral_stdExp hb g ℓ).symm)

/-- Finite-index $L^2((0, 1])$ sufficiency criterion for Mellin product Benford convergence. -/
theorem tendsto_tsum_norm_prod_of_finite_memLp_two {I : Type*} [Finite I] {b : ℝ} (hb : 1 < b)
    {g : I → ℝ → ℝ} (hg_nn : ∀ i, 0 ≤ᵐ[volume.restrict (Ioi 0)] g i)
    (hg_unit : ∀ i, ∫ t in Ioi 0, g i t = 1)
    (hg_L2 : ∀ i, MemLp (logbPeriodizedDensity b (g i)) 2 (volume.restrict (Ioc 0 1)))
    (p : ℕ → I) :
    (∀ n, 2 ≤ n → Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∏ m ∈ Finset.range n, mellinLogCharCoeff (g (p m)) b ℓ.1‖)) ∧
    Tendsto (fun n ↦ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ENNReal.ofReal
      ‖∏ m ∈ Finset.range n, mellinLogCharCoeff (g (p m)) b ℓ.1‖) atTop (𝓝 0) := by
  let _ : Fintype I := Fintype.ofFinite I
  let c : I → ℤ → ℂ := fun i ℓ ↦ mellinLogCharCoeff (g i) b ℓ
  have hsq (i : I) : Summable (fun ℓ : ℤ ↦ ‖c i ℓ‖ ^ 2) := by
    simpa only [c, Function.comp_def, Complex.ofRealCLM_apply, fourierCoeffOn_logbPeriodizedDensity
      hb (integrableOn_Ioi_of_integral_eq_one (hg_unit i))] using
      (hasSum_sq_fourierCoeffOn zero_lt_one (Complex.ofRealCLM.comp_memLp' (hg_L2 i))).summable
  have hfin (i : I) : {ℓ : ℤ | (1 / 2 : ℝ) < ‖c i ℓ‖}.Finite :=
    (mem_cofinite.mp ((hsq i).tendsto_cofinite_zero.eventually (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 4)))).subset fun ℓ hℓ hlt ↦ by
        nlinarith [mem_ofPred.mp hℓ, mem_ofPred.mp hlt]
  let r : I → ℝ≥0 := fun i ↦ ((hfin i).toFinset.filter (· ≠ 0)).sup fun ℓ ↦ ‖c i ℓ‖₊
  let ρ₀ : ℝ≥0 := max (1 / 2 : ℝ≥0) (Finset.univ.sup r)
  have hρ1 : (ρ₀ : ℝ) < 1 := NNReal.coe_lt_one.mpr <| max_lt (by norm_num)
    ((Finset.sup_lt_iff zero_lt_one).mpr fun i _ ↦ (Finset.sup_lt_iff zero_lt_one).mpr fun ℓ hℓ ↦
      norm_mellinLogCharCoeff_lt_one hb (hg_nn i) (hg_unit i) (Finset.mem_filter.mp hℓ).2)
  have hρ_bd (i : I) (ℓ : {ℓ : ℤ // ℓ ≠ 0}) : ‖c i ℓ.1‖ ≤ (ρ₀ : ℝ) := by
    by_cases hgt : (1 / 2 : ℝ) < ‖c i ℓ.1‖
    · exact NNReal.coe_le_coe.mpr <| (Finset.le_sup (f := fun ℓ ↦ ‖c i ℓ‖₊) (Finset.mem_filter.mpr
        ⟨(hfin i).mem_toFinset.mpr (mem_ofPred.mpr hgt), ℓ.2⟩)).trans
        ((Finset.le_sup (f := r) (Finset.mem_univ i)).trans (le_max_right _ _))
    · exact (not_lt.mp hgt).trans (le_trans (by norm_num) (NNReal.coe_le_coe.mpr (le_max_left _ _)))
  let W : ℤ → ℝ := fun ℓ ↦ ∑ i : I, ‖c i ℓ‖ ^ 2
  have hW : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ W ℓ.1) :=
    (summable_int_iff_ne_zero W).mp (summable_sum fun i _ ↦ hsq i)
  have hprod_le : ∀ n, 2 ≤ n → ∀ ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ‖∏ m ∈ Finset.range n, c (p m) ℓ.1‖ ≤ W ℓ.1 * (ρ₀ : ℝ) ^ (n - 2) := fun n hn ℓ ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [norm_prod, Finset.prod_range_succ, Finset.prod_range_one, Nat.sub_self, pow_zero, mul_one]
      nlinarith [Finset.single_le_sum (f := fun i : I ↦ ‖c i ℓ.1‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (p 0)), Finset.single_le_sum (f := fun i : I ↦ ‖c i ℓ.1‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (p 1)),
        sq_nonneg (‖c (p 0) ℓ.1‖ - ‖c (p 1) ℓ.1‖)]
    | succ k hk ih =>
      rw [show k + 1 - 2 = k - 2 + 1 by omega, norm_prod, Finset.prod_range_succ, ← norm_prod,
        pow_succ, ← mul_assoc]
      exact mul_le_mul ih (hρ_bd _ ℓ) (norm_nonneg _)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (pow_nonneg ρ₀.coe_nonneg _))
  have hsumm_n : ∀ n, 2 ≤ n → Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ‖∏ m ∈ Finset.range n, c (p m) ℓ.1‖) := fun n hn ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hprod_le n hn) (hW.mul_right _)
  refine ⟨hsumm_n, tendsto_ennreal_ofReal_tsum_of_real (fun _ _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 2).mono hsumm_n) (squeeze_zero'
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 2).mono fun n hn ↦ (Summable.tsum_le_tsum (hprod_le n hn)
        (hsumm_n n hn) (hW.mul_right _)).trans_eq tsum_mul_right) ?_)⟩
  simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
    ρ₀.coe_nonneg hρ1).comp (tendsto_sub_atTop_nat 2)).const_mul (∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, W ℓ.1)

/-- `TendsToBenford` consequence of `tendsto_tsum_norm_prod_of_finite_memLp_two`. -/
theorem tendsToBenford_range_prod_of_finite_memLp_two {I : Type*} [Finite I] {b : ℝ} (hb : 1 < b)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ k, AEMeasurable (X k) P) (hX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < X k ω)
    {g : I → ℝ → ℝ} (p : ℕ → I) (hg_meas : ∀ i, AEMeasurable (g i) (volume.restrict (Ioi 0)))
    (hg_nn : ∀ i, 0 ≤ᵐ[volume.restrict (Ioi 0)] g i) (hg_unit : ∀ i, ∫ t in Ioi 0, g i t = 1)
    (hg_L2 : ∀ i, MemLp (logbPeriodizedDensity b (g i)) 2 (volume.restrict (Ioc 0 1)))
    (hmap : ∀ k, P.map (X k) =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (g (p k)) t))) :
    TendsToBenford b (fun n ω ↦ ∏ k ∈ Finset.range n, X k ω) P :=
  tendsToBenford_range_prod_of_mellin hb hIndep hX hX_pos (fun k ↦ g (p k))
    (fun k ↦ hg_meas (p k)) (fun k ↦ hg_nn (p k)) hmap
    (tendsto_tsum_norm_prod_of_finite_memLp_two hb hg_nn hg_unit hg_L2 p).2

/-- `L²((0, 1])` membership of `logbPeriodizedDensity` for vanishing continuous `g`. -/
theorem memLp_two_logbPeriodizedDensity_of_continuousOn_vanishing {b : ℝ} (hb : 1 < b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) {R : ℝ} (hg_van : ∀ t ≥ R, g t = 0) :
    MemLp (logbPeriodizedDensity b g) 2 (volume.restrict (Ioc 0 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans hb; let m₁ : ℤ := ⌈Real.logb b (max R 1)⌉ + 1
  have hR'_lt : max R 1 < b ^ m₁ := by
    rw [← Real.rpow_intCast]; refine (Real.logb_lt_iff_lt_rpow hb (by positivity)).mp ?_
    have := Int.le_ceil (Real.logb b (max R 1)); push_cast [m₁]; linarith
  obtain ⟨C, hC_bd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b ^ m₁ * b)).exists_bound_of_continuousOn
    (hg_cont.mono fun _ ht ↦ mem_Ici.mpr ht.1)
  let f_trunc : ℤ → ℝ → ℝ := fun m u ↦ if m ≤ m₁ then b ^ m * g (b ^ m * b ^ u) else 0
  have hbound_norm (m : ℤ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖f_trunc m u‖ ≤ if m ≤ m₁ then b ^ m * max C 0 else 0 := by
    by_cases hm : m ≤ m₁
    · simp only [f_trunc, hm, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos hb0 m)]
      exact mul_le_mul_of_nonneg_left ((hC_bd _ ⟨mul_nonneg (zpow_nonneg hb0.le m)
        (Real.rpow_nonneg hb0.le u), mul_le_mul (zpow_le_zpow_right₀ hb.le hm)
        (by simpa using Real.rpow_le_rpow_of_exponent_le hb.le hu.2) (Real.rpow_nonneg hb0.le u)
        (zpow_nonneg hb0.le m₁)⟩).trans (le_max_left C 0)) (zpow_nonneg hb0.le m)
    · simp [f_trunc, hm]
  have hsumm_u : Summable (fun m : ℤ ↦ if m ≤ m₁ then b ^ m * max C 0 else 0) :=
    ((⟨fun k : ℕ ↦ m₁ - k, fun _ _ h ↦ Nat.cast_injective (sub_right_inj.mp h)⟩ : ℕ ↪ ℤ)
      |>.injective.summable_iff fun m hm ↦ by
        by_cases h : m ≤ m₁
        · exact absurd ⟨(m₁ - m).toNat, by change m₁ - ((m₁ - m).toNat : ℤ) = m; omega⟩ hm
        · simp [h]).mp <| ((summable_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hb)).mul_left (b ^ m₁ * max C 0)).congr fun k ↦ by
        simp [sub_eq_add_neg, zpow_add₀ hb0.ne', zpow_neg]; ring
  have hcont_m (m : ℤ) : Continuous fun u : ℝ ↦ b ^ m * g (b ^ m * b ^ u) :=
    continuous_const.mul (hg_cont.comp_continuous (continuous_const.mul
      (Real.continuous_const_rpow hb0.ne')) fun u ↦
        (mul_pos (zpow_pos hb0 m) (Real.rpow_pos_of_pos hb0 u)).le)
  have hcont_trunc : ContinuousOn (fun u : ℝ ↦ ∑' m : ℤ, f_trunc m u) (Icc (0 : ℝ) 1) :=
    continuousOn_tsum (fun m ↦ if hm : m ≤ m₁ then by
      simpa [f_trunc, hm] using (hcont_m m).continuousOn else by simpa [f_trunc, hm] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1)))
      hsumm_u hbound_norm
  have hcont_per : ContinuousOn (logbPeriodizedDensity b g) (Icc (0 : ℝ) 1) :=
    ((((Real.continuous_const_rpow hb0.ne').mul (continuous_const :
      Continuous fun _ : ℝ ↦ Real.log b)).continuousOn).mul hcont_trunc).congr fun u hu ↦ by
        rw [logbPeriodizedDensity_apply]; congr 1; refine tsum_congr fun m ↦ ?_
        by_cases hm : m ≤ m₁
        · simp [f_trunc, hm]
        · exact by simp [f_trunc, hm, hg_van _ (le_trans (le_max_left R 1) (hR'_lt.le.trans <| by
            simpa only [mul_one] using mul_le_mul (zpow_le_zpow_right₀ hb.le (not_le.mp hm).le)
              (Real.one_le_rpow hb.le hu.1) zero_le_one (zpow_nonneg hb0.le _)))]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_per
  exact memLp_of_bounded (a := -B) (b := B) ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
    abs_le.mp (by simpa only [Real.norm_eq_abs] using hB u (Ioc_subset_Icc_self hu)))
    ((hcont_per.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) 2

/-- Compactly supported continuous densities on `[0, ∞)` lie in `L²((0, 1])` after periodizing. -/
theorem memLp_two_logbPeriodizedDensity_of_continuousOn_compactSupport {b : ℝ} (hb : 1 < b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_supp : HasCompactSupport g) :
    MemLp (logbPeriodizedDensity b g) 2 (volume.restrict (Ioc 0 1)) := by
  obtain ⟨R, hR⟩ := hg_supp.isCompact.bddAbove
  exact memLp_two_logbPeriodizedDensity_of_continuousOn_vanishing hb hg_cont (R := R + 1)
    fun t ht ↦ by by_contra hne; linarith [hR (subset_tsupport g (Function.mem_support.mpr hne))]

/-- Benford product theorem for a finite family of compactly supported continuous densities. -/
theorem tendsToBenford_range_prod_of_finite_continuousOn_compactSupport {I : Type*} [Finite I]
    {b : ℝ} (hb : 1 < b) {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hX : ∀ k, AEMeasurable (X k) P) (hX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < X k ω)
    {g : I → ℝ → ℝ} (p : ℕ → I) (hg_cont : ∀ i, ContinuousOn (g i) (Ici 0))
    (hg_supp : ∀ i, HasCompactSupport (g i)) (hg_nn : ∀ i, 0 ≤ᵐ[volume.restrict (Ioi 0)] g i)
    (hg_unit : ∀ i, ∫ t in Ioi 0, g i t = 1) (hmap : ∀ k, P.map (X k) =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((Ioi 0).indicator (g (p k)) t))) :
    TendsToBenford b (fun n ω ↦ ∏ k ∈ Finset.range n, X k ω) P :=
  tendsToBenford_range_prod_of_finite_memLp_two hb hIndep hX hX_pos p
    (fun i ↦ ((hg_cont i).mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi)
    hg_nn hg_unit (fun i ↦ memLp_two_logbPeriodizedDensity_of_continuousOn_compactSupport hb
      (hg_cont i) (hg_supp i)) hmap

end ProductBenford
end PaperLib.ProbabilityTheory
