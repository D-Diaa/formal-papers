module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_1.Weight
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scale Inclusions, Duality, and Frequency-Side `L^1` Embedding for LCA Sobolev Spaces

This module develops the functional-analytic operators on the frequency-side Sobolev Hilbert spaces
`LCASobolevSpace μDual w s := Lp ℂ 2 (sobolevMeasure μDual w s)`:

* `MeasureTheory.sobolevInclusionCLM`: for `s ≤ s'`, the contractive injective inclusion
  `LCASobolevSpace μDual w s' →L[ℂ] LCASobolevSpace μDual w s`.
* `MeasureTheory.sobolevToL2DualCLM`: for `0 ≤ s`, the contractive injective inclusion
  `LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 2 μDual`.
* `MeasureTheory.sobolevShiftEquiv`: the unitary weight-shift isomorphism
  `LCASobolevSpace μDual w s ≃ₗᵢ[ℂ] LCASobolevSpace μDual w t` multiplying by
  `(1 + w ^ 2) ^ ((s - t) / 4)`.
* `MeasureTheory.sobolevBilinPairingCLM`, `MeasureTheory.sobolevStrongDualEquiv`, and
  `MeasureTheory.sobolevStrongDualConjEquiv`: the continuous bilinear pairing
  `H_w^s × H_w^{-s} → ℂ` and the isometric duality isomorphisms
  `StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ[ℂ] LCASobolevSpace μDual w (-s)` and
  `StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ⋆[ℂ] LCASobolevSpace μDual w (-s)`.
* `MeasureTheory.sobolevToL1DualCLM`: under `Integrable (sobolevFactor w (-s)) μDual`, the
  continuous injective inclusion `LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 1 μDual` with explicit norm
  bound `√(∫ χ, (1 + (w χ) ^ 2) ^ (-s / 2) ∂μDual)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace (PontryaginDual G)] (μDual : Measure (PontryaginDual G))

/-! ### Continuous scale inclusions `H_w^{s'} ↪ H_w^s` (`s ≤ s'`) and `H_w^s ↪ L^2(Ĝ)` (`0 ≤ s`) -/

section ScaleInclusions

/-- Linear inclusion `H_w^{s'} →ₗ[ℂ] H_w^s` for `s ≤ s'`. -/
def sobolevInclusionLM {w : PontryaginDual G → ℝ} {s s' : ℝ} (h : s ≤ s') :
    LCASobolevSpace μDual w s' →ₗ[ℂ] LCASobolevSpace μDual w s where
  toFun f := ((Lp.memLp f).mono_measure (sobolevMeasure_mono μDual w h)).toLp f
  map_add' f g := by
    apply Lp.ext
    have hle := sobolevMeasure_mono μDual w h
    have hfg : (f + g : LCASobolevSpace μDual w s') =ᵐ[sobolevMeasure μDual w s]
        fun χ ↦ f χ + g χ :=
      (Lp.coeFn_add f g).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (Measure.absolutelyContinuous_of_le hle))
    have h1 := ((Lp.memLp (f + g)).mono_measure hle).coeFn_toLp
    have h2 := ((Lp.memLp f).mono_measure hle).coeFn_toLp
    have h3 := ((Lp.memLp g).mono_measure hle).coeFn_toLp
    have hadd := Lp.coeFn_add (((Lp.memLp f).mono_measure hle).toLp f)
      (((Lp.memLp g).mono_measure hle).toLp g)
    filter_upwards [h1, h2, h3, hadd, hfg] with χ h1 h2 h3 hadd h4
    rw [h1, hadd, Pi.add_apply, h2, h3, h4]
  map_smul' c f := by
    apply Lp.ext
    have hle := sobolevMeasure_mono μDual w h
    have hcf : (c • f : LCASobolevSpace μDual w s') =ᵐ[sobolevMeasure μDual w s]
        fun χ ↦ c • f χ :=
      (Lp.coeFn_smul c f).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (Measure.absolutelyContinuous_of_le hle))
    have h1 := ((Lp.memLp (c • f)).mono_measure hle).coeFn_toLp
    have h2 := ((Lp.memLp f).mono_measure hle).coeFn_toLp
    have hsmul := Lp.coeFn_smul c (((Lp.memLp f).mono_measure hle).toLp f)
    filter_upwards [h1, h2, hsmul, hcf] with χ h1 h2 hsmul h3
    simp only [RingHom.id_apply] at *
    rw [h1, hsmul, Pi.smul_apply, h2, h3]

/-- For `s ≤ s'`, the contractive continuous linear inclusion
`LCASobolevSpace μDual w s' →L[ℂ] LCASobolevSpace μDual w s`. -/
def sobolevInclusionCLM {w : PontryaginDual G → ℝ} {s s' : ℝ} (h : s ≤ s') :
    LCASobolevSpace μDual w s' →L[ℂ] LCASobolevSpace μDual w s :=
  (sobolevInclusionLM μDual h).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    change ‖((Lp.memLp f).mono_measure (sobolevMeasure_mono μDual w h)).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure f (sobolevMeasure_mono μDual w h))

theorem sobolevInclusionCLM_coeFn [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s s' : ℝ}
    (h : s ≤ s') (f : LCASobolevSpace μDual w s') :
    (sobolevInclusionCLM μDual h f : PontryaginDual G → ℂ) =ᵐ[μDual] f := by
  have h1 : (sobolevInclusionCLM μDual h f : PontryaginDual G → ℂ) =ᵐ[sobolevMeasure μDual w s]
      f := ((Lp.memLp f).mono_measure (sobolevMeasure_mono μDual w h)).coeFn_toLp
  exact (ae_sobolevMeasure_iff μDual hw s).mp h1

/-- Norm monotonicity: for `s ≤ s'`, `‖f‖_{H_w^s} ≤ ‖f‖_{H_w^{s'}}`. -/
theorem norm_sobolevInclusionCLM_le {w : PontryaginDual G → ℝ} {s s' : ℝ}
    (h : s ≤ s') (f : LCASobolevSpace μDual w s') :
    ‖sobolevInclusionCLM μDual h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure (sobolevMeasure_mono μDual w h)).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure f (sobolevMeasure_mono μDual w h))

theorem opNorm_sobolevInclusionCLM_le {w : PontryaginDual G → ℝ} {s s' : ℝ} (h : s ≤ s') :
    ‖sobolevInclusionCLM μDual (w := w) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_sobolevInclusionCLM_le μDual h f

theorem sobolevInclusionCLM_injective [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s s' : ℝ} (h : s ≤ s') :
    Function.Injective (sobolevInclusionCLM μDual (w := w) h) := by
  intro f g hfg
  apply Lp.ext
  have h0 : (sobolevInclusionCLM μDual h f : PontryaginDual G → ℂ) =ᵐ[μDual]
      sobolevInclusionCLM μDual h g :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : LCASobolevSpace μDual w s ↦ (u : _ → ℂ)) hfg)
  have hμ : (f : PontryaginDual G → ℂ) =ᵐ[μDual] g :=
    (sobolevInclusionCLM_coeFn μDual hw h f).symm.trans
      (h0.trans (sobolevInclusionCLM_coeFn μDual hw h g))
  exact (ae_sobolevMeasure_iff μDual hw s').mpr hμ

/-- Linear inclusion `H_w^s →ₗ[ℂ] L^2(PontryaginDual G, μDual)` for `0 ≤ s`. -/
def sobolevToL2DualLM {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    LCASobolevSpace μDual w s →ₗ[ℂ] Lp ℂ 2 μDual where
  toFun f := ((Lp.memLp f).mono_measure (le_sobolevMeasure μDual w hs)).toLp f
  map_add' f g := by
    apply Lp.ext
    have hle := le_sobolevMeasure μDual w hs
    have hfg : (f + g : LCASobolevSpace μDual w s) =ᵐ[μDual] fun χ ↦ f χ + g χ :=
      (Lp.coeFn_add f g).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (Measure.absolutelyContinuous_of_le hle))
    have h1 := ((Lp.memLp (f + g)).mono_measure hle).coeFn_toLp
    have h2 := ((Lp.memLp f).mono_measure hle).coeFn_toLp
    have h3 := ((Lp.memLp g).mono_measure hle).coeFn_toLp
    have hadd := Lp.coeFn_add (((Lp.memLp f).mono_measure hle).toLp f)
      (((Lp.memLp g).mono_measure hle).toLp g)
    filter_upwards [h1, h2, h3, hadd, hfg] with χ h1 h2 h3 hadd h4
    rw [h1, hadd, Pi.add_apply, h2, h3, h4]
  map_smul' c f := by
    apply Lp.ext
    have hle := le_sobolevMeasure μDual w hs
    have hcf : (c • f : LCASobolevSpace μDual w s) =ᵐ[μDual] fun χ ↦ c • f χ :=
      (Lp.coeFn_smul c f).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr (Measure.absolutelyContinuous_of_le hle))
    have h1 := ((Lp.memLp (c • f)).mono_measure hle).coeFn_toLp
    have h2 := ((Lp.memLp f).mono_measure hle).coeFn_toLp
    have hsmul := Lp.coeFn_smul c (((Lp.memLp f).mono_measure hle).toLp f)
    filter_upwards [h1, h2, hsmul, hcf] with χ h1 h2 hsmul h3
    simp only [RingHom.id_apply] at *
    rw [h1, hsmul, Pi.smul_apply, h2, h3]

/-- Frequency-side inclusion `H_w^s →L[ℂ] L^2(PontryaginDual G, μDual)` for `0 ≤ s`. -/
def sobolevToL2DualCLM {w : PontryaginDual G → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 2 μDual :=
  (sobolevToL2DualLM μDual hs).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    change ‖((Lp.memLp f).mono_measure (le_sobolevMeasure μDual w hs)).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_measure f (le_sobolevMeasure μDual w hs))

theorem sobolevToL2DualCLM_coeFn {w : PontryaginDual G → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (f : LCASobolevSpace μDual w s) :
    (sobolevToL2DualCLM μDual hs f : PontryaginDual G → ℂ) =ᵐ[μDual] f :=
  ((Lp.memLp f).mono_measure (le_sobolevMeasure μDual w hs)).coeFn_toLp

theorem norm_sobolevToL2DualCLM_le {w : PontryaginDual G → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (f : LCASobolevSpace μDual w s) :
    ‖sobolevToL2DualCLM μDual hs f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure (le_sobolevMeasure μDual w hs)).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure f (le_sobolevMeasure μDual w hs))

theorem sobolevToL2DualCLM_injective [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sobolevToL2DualCLM μDual (w := w) hs) := by
  intro f g hfg
  apply Lp.ext
  have h0 : (sobolevToL2DualCLM μDual hs f : PontryaginDual G → ℂ) =ᵐ[μDual]
      sobolevToL2DualCLM μDual hs g :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 μDual ↦ (u : _ → ℂ)) hfg)
  exact (ae_sobolevMeasure_iff μDual hw s).mpr
    ((sobolevToL2DualCLM_coeFn μDual hs f).symm.trans
      (h0.trans (sobolevToL2DualCLM_coeFn μDual hs g)))

end ScaleInclusions

/-! ### Unitary weight-shift isomorphism `H_w^s ≃ₗᵢ[ℂ] H_w^t` and Sobolev duality -/

section WeightShiftAndDuality

variable [OpensMeasurableSpace (PontryaginDual G)]

/-- Pointwise multiplication by `(1 + (w χ) ^ 2) ^ ((s - t) / 4)` maps `H_w^s` isometrically into
`H_w^t`. -/
theorem memLp_sobolevShift_mul {w : PontryaginDual G → ℝ} (hw : Continuous w) (s t : ℝ)
    (f : LCASobolevSpace μDual w s) :
    MemLp (fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ) 2
      (sobolevMeasure μDual w t) ∧
      eLpNorm (fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ) 2
        (sobolevMeasure μDual w t) = eLpNorm f 2 (sobolevMeasure μDual w s) := by
  have hmeas_fac : Measurable fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_sobolevFactor hw _)
  have hf_meas : AEStronglyMeasurable f (sobolevMeasure μDual w t) :=
    (Lp.aestronglyMeasurable f).mono_ac
      ((sobolevMeasure_absolutelyContinuous μDual w t).trans
        (absolutelyContinuous_sobolevMeasure μDual hw s))
  have hprod_meas :
      AEStronglyMeasurable (fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ)
        (sobolevMeasure μDual w t) :=
    hmeas_fac.aestronglyMeasurable.mul hf_meas
  have heLp : eLpNorm (fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ) 2
      (sobolevMeasure μDual w t) = eLpNorm f 2 (sobolevMeasure μDual w s) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hprod_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable f)]
    congr 1
    simp only [ENNReal.toReal_ofNat]
    have ht : ∫⁻ χ, ‖((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ‖ₑ ^ (2 : ℝ)
        ∂sobolevMeasure μDual w t =
        ∫⁻ χ, ENNReal.ofReal (sobolevFactor w t χ) *
          ‖((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ‖ₑ ^ (2 : ℝ) ∂μDual :=
      lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_ofReal_sobolevFactor hw t).aemeasurable
        (hprod_meas.eNorm.pow_const (2 : ℝ))
    have hs : ∫⁻ χ, ‖f χ‖ₑ ^ (2 : ℝ) ∂sobolevMeasure μDual w s =
        ∫⁻ χ, ENNReal.ofReal (sobolevFactor w s χ) * ‖f χ‖ₑ ^ (2 : ℝ) ∂μDual :=
      lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_ofReal_sobolevFactor hw s).aemeasurable
        ((Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ))
    rw [ht, hs]
    refine lintegral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    have hnorm : ‖((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (sobolevFactor w (s - t) χ) * ‖f χ‖ₑ ^ (2 : ℝ) := by
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      have hreal : ‖((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (sobolevFactor w ((s - t) / 2) χ) := by
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (sobolevFactor_nonneg w _ χ)]
      rw [hreal, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (sobolevFactor_nonneg w _ χ),
        sobolevFactor_sq]
    rw [hnorm, ← mul_assoc, mul_comm (ENNReal.ofReal (sobolevFactor w t χ)),
      ← ENNReal.ofReal_mul (sobolevFactor_nonneg w (s - t) χ),
      ← sobolevFactor_add, sub_add_cancel]
  exact ⟨heLp.trans_lt (Lp.eLpNorm_lt_top f), heLp⟩

/-- The **unitary weight-shift isomorphism**
`LCASobolevSpace μDual w s ≃ₗᵢ[ℂ] LCASobolevSpace μDual w t`
multiplying a function by `(1 + w ^ 2) ^ ((s - t) / 4)`. -/
@[expose]
def sobolevShiftEquiv {w : PontryaginDual G → ℝ} (hw : Continuous w) (s t : ℝ) :
    LCASobolevSpace μDual w s ≃ₗᵢ[ℂ] LCASobolevSpace μDual w t :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ (memLp_sobolevShift_mul μDual hw s t f).1.toLp _
      invFun := fun g ↦ (memLp_sobolevShift_mul μDual hw t s g).1.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hfg : (f + g : LCASobolevSpace μDual w s) =ᵐ[sobolevMeasure μDual w t]
            fun χ ↦ f χ + g χ :=
          (ae_sobolevMeasure_iff μDual hw t).mpr
            ((ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_add f g))
        have h1 := (memLp_sobolevShift_mul μDual hw s t (f + g)).1.coeFn_toLp
        have h2 := (memLp_sobolevShift_mul μDual hw s t f).1.coeFn_toLp
        have h3 := (memLp_sobolevShift_mul μDual hw s t g).1.coeFn_toLp
        have hadd := Lp.coeFn_add ((memLp_sobolevShift_mul μDual hw s t f).1.toLp _)
          ((memLp_sobolevShift_mul μDual hw s t g).1.toLp _)
        filter_upwards [h1, h2, h3, hadd, hfg] with χ h1 h2 h3 hadd h4
        rw [h1, hadd, Pi.add_apply, h2, h3, h4, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hcf : (c • f : LCASobolevSpace μDual w s) =ᵐ[sobolevMeasure μDual w t]
            fun χ ↦ c • f χ :=
          (ae_sobolevMeasure_iff μDual hw t).mpr
            ((ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_smul c f))
        have h1 := (memLp_sobolevShift_mul μDual hw s t (c • f)).1.coeFn_toLp
        have h2 := (memLp_sobolevShift_mul μDual hw s t f).1.coeFn_toLp
        have hsmul := Lp.coeFn_smul c ((memLp_sobolevShift_mul μDual hw s t f).1.toLp _)
        filter_upwards [h1, h2, hsmul, hcf] with χ h1 h2 hsmul h3
        simp only [RingHom.id_apply, smul_eq_mul] at *
        rw [h1, hsmul, Pi.smul_apply, h2, h3, smul_eq_mul, mul_left_comm]
      left_inv := fun f ↦ by
        apply Lp.ext
        have h1 := (ae_sobolevMeasure_iff μDual hw s).mpr
          ((ae_sobolevMeasure_iff μDual hw t).mp
            (memLp_sobolevShift_mul μDual hw s t f).1.coeFn_toLp)
        filter_upwards [(memLp_sobolevShift_mul μDual hw t s _).1.coeFn_toLp, h1] with χ h2 h1χ
        rw [h2, h1χ, ← mul_assoc, ← Complex.ofReal_mul, ← sobolevFactor_add]
        have hzero : (t - s) / 2 + (s - t) / 2 = 0 := by ring
        rw [hzero, sobolevFactor_zero, Complex.ofReal_one, one_mul]
      right_inv := fun g ↦ by
        apply Lp.ext
        have h1 := (ae_sobolevMeasure_iff μDual hw t).mpr
          ((ae_sobolevMeasure_iff μDual hw s).mp
            (memLp_sobolevShift_mul μDual hw t s g).1.coeFn_toLp)
        filter_upwards [(memLp_sobolevShift_mul μDual hw s t _).1.coeFn_toLp, h1] with χ h2 h1χ
        rw [h2, h1χ, ← mul_assoc, ← Complex.ofReal_mul, ← sobolevFactor_add]
        have hzero : (s - t) / 2 + (t - s) / 2 = 0 := by ring
        rw [hzero, sobolevFactor_zero, Complex.ofReal_one, one_mul] }
    (fun f ↦ by
      change ‖(memLp_sobolevShift_mul μDual hw s t f).1.toLp _‖ ≤ ‖f‖
      rw [Lp.norm_toLp, (memLp_sobolevShift_mul μDual hw s t f).2, Lp.norm_def])
    (fun g ↦ by
      change ‖(memLp_sobolevShift_mul μDual hw t s g).1.toLp _‖ ≤ ‖g‖
      rw [Lp.norm_toLp, (memLp_sobolevShift_mul μDual hw t s g).2, Lp.norm_def])

theorem sobolevShiftEquiv_coeFn {w : PontryaginDual G → ℝ} (hw : Continuous w) (s t : ℝ)
    (f : LCASobolevSpace μDual w s) :
    (sobolevShiftEquiv μDual hw s t f : PontryaginDual G → ℂ) =ᵐ[μDual]
      fun χ ↦ ((sobolevFactor w ((s - t) / 2) χ : ℝ) : ℂ) * f χ :=
  (ae_sobolevMeasure_iff μDual hw t).mp (memLp_sobolevShift_mul μDual hw s t f).1.coeFn_toLp

theorem sobolevShiftEquiv_symm {w : PontryaginDual G → ℝ} (hw : Continuous w) (s t : ℝ) :
    (sobolevShiftEquiv μDual hw s t).symm = sobolevShiftEquiv μDual hw t s := by
  ext f : 1
  rfl

/-- Pointwise complex conjugation as a conjugate-linear isometric involution on any `Lp ℂ 2 ν`. -/
@[expose]
def lpConjEquiv {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    Lp ℂ 2 ν ≃ₗᵢ⋆[ℂ] Lp ℂ 2 ν :=
  LinearIsometryEquiv.ofBounds
    { toFun := star
      invFun := star
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_star (f + g), Lp.coeFn_add f g,
          Lp.coeFn_add (star f) (star g), Lp.coeFn_star f, Lp.coeFn_star g] with x h1 h2 h3 h4 h5
        simp only [Pi.star_apply, Pi.add_apply] at *
        rw [h1, h2, h3, h4, h5, star_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul (starRingEnd ℂ c) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
        simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul] at *
        rw [h1, h2, h3, h4, star_mul', RCLike.star_def, mul_comm]
      left_inv := star_star
      right_inv := star_star }
    (fun f ↦ by
      change ‖star f‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal ?_)
      rw [eLpNorm_congr_ae (Lp.coeFn_star f),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f).star,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f)]
      congr 1
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Pi.star_apply, ← ofReal_norm, ← ofReal_norm, norm_star])
    (fun f ↦ by
      change ‖star f‖ ≤ ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal ?_)
      rw [eLpNorm_congr_ae (Lp.coeFn_star f),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f).star,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f)]
      congr 1
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Pi.star_apply, ← ofReal_norm, ← ofReal_norm, norm_star])

@[simp]
theorem lpConjEquiv_apply {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : Lp ℂ 2 ν) :
    lpConjEquiv ν f = star f :=
  rfl

@[simp]
theorem lpConjEquiv_symm_apply {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : Lp ℂ 2 ν) :
    (lpConjEquiv ν).symm f = star f :=
  rfl

/-- Pointwise integrability of the product `φ * ψ` for `φ ∈ H_w^s` and `ψ ∈ H_w^{-s}`. -/
theorem integrable_mul_of_lcaSobolevSpace {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (φ : LCASobolevSpace μDual w s) (ψ : LCASobolevSpace μDual w (-s)) :
    Integrable (fun χ ↦ φ χ * ψ χ) μDual := by
  let ψ' : LCASobolevSpace μDual w s := lpConjEquiv _ (sobolevShiftEquiv μDual hw (-s) s ψ)
  have hint : Integrable (fun χ ↦ ⟪ψ' χ, φ χ⟫_ℂ)
      (μDual.withDensity fun χ ↦ ENNReal.ofReal (sobolevFactor w s χ)) :=
    L2.integrable_inner ψ' φ
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_ofReal_sobolevFactor hw s) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine hint.congr ?_
  have hstar : (ψ' : PontryaginDual G → ℂ) =ᵐ[μDual]
      star (sobolevShiftEquiv μDual hw (-s) s ψ : PontryaginDual G → ℂ) :=
    (ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_star (sobolevShiftEquiv μDual hw (-s) s ψ))
  have hψ' : (ψ' : PontryaginDual G → ℂ) =ᵐ[μDual]
      fun χ ↦ ((sobolevFactor w (-s) χ : ℝ) : ℂ) * star (ψ χ) := by
    filter_upwards [hstar, sobolevShiftEquiv_coeFn μDual hw (-s) s ψ] with χ h1 h2
    rw [h1, Pi.star_apply, h2, star_mul', RCLike.star_def, Complex.conj_ofReal]
    have harg : (-s - s) / 2 = -s := by ring
    rw [harg, mul_comm]
  filter_upwards [hψ'] with χ hχ
  rw [ENNReal.toReal_ofReal (sobolevFactor_nonneg w s χ), Complex.real_smul,
    RCLike.inner_apply, hχ, map_mul, Complex.conj_ofReal, RCLike.star_def, starRingEnd_self_apply]
  have hmul : (sobolevFactor w s χ : ℂ) * (sobolevFactor w (-s) χ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, sobolevFactor_mul_neg, Complex.ofReal_one]
  calc (sobolevFactor w s χ : ℂ) * (φ χ * ((sobolevFactor w (-s) χ : ℂ) * ψ χ))
      = ((sobolevFactor w s χ : ℂ) * (sobolevFactor w (-s) χ : ℂ)) * (φ χ * ψ χ) := by ring
    _ = φ χ * ψ χ := by rw [hmul, one_mul]

/-- The **Sobolev bilinear pairing** `⟨φ, ψ⟩_{s,w} = ∫ χ, φ χ * ψ χ ∂μDual` between
`LCASobolevSpace μDual w s` and `LCASobolevSpace μDual w (-s)`. -/
@[expose]
def sobolevBilinPairing {w : PontryaginDual G → ℝ} (s : ℝ)
    (φ : LCASobolevSpace μDual w s) (ψ : LCASobolevSpace μDual w (-s)) : ℂ :=
  ∫ χ, φ χ * ψ χ ∂μDual

/-- Key identity connecting the bilinear pairing `∫ φ * ψ ∂μDual` to the Hilbert inner product on
`LCASobolevSpace μDual w s`. -/
theorem sobolevBilinPairing_eq_inner {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (φ : LCASobolevSpace μDual w s) (ψ : LCASobolevSpace μDual w (-s)) :
    sobolevBilinPairing μDual s φ ψ =
      ⟪lpConjEquiv (sobolevMeasure μDual w s) (sobolevShiftEquiv μDual hw (-s) s ψ), φ⟫_ℂ := by
  rw [sobolevBilinPairing, lcaSobolevSpace_inner_eq μDual hw s]
  have hstar :
      ((lpConjEquiv (sobolevMeasure μDual w s) (sobolevShiftEquiv μDual hw (-s) s ψ) :
          LCASobolevSpace μDual w s) : PontryaginDual G → ℂ) =ᵐ[μDual]
        star (sobolevShiftEquiv μDual hw (-s) s ψ : PontryaginDual G → ℂ) :=
    (ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_star (sobolevShiftEquiv μDual hw (-s) s ψ))
  refine integral_congr_ae ?_
  filter_upwards [hstar, sobolevShiftEquiv_coeFn μDual hw (-s) s ψ] with χ h1 h2
  rw [h1, Pi.star_apply, star_star, h2]
  have harg : (-s - s) / 2 = -s := by ring
  rw [harg]
  have hmul : (sobolevFactor w (-s) χ : ℂ) * (sobolevFactor w s χ : ℂ) = 1 := by
    rw [mul_comm, ← Complex.ofReal_mul, sobolevFactor_mul_neg, Complex.ofReal_one]
  calc φ χ * ψ χ = ((sobolevFactor w (-s) χ : ℂ) * (sobolevFactor w s χ : ℂ)) * (φ χ * ψ χ) := by
        rw [hmul, one_mul]
    _ = ((sobolevFactor w (-s) χ : ℂ) * ψ χ) * φ χ * (sobolevFactor w s χ : ℂ) := by ring

/-- Cauchy–Schwarz bound for the Sobolev bilinear pairing:
`‖⟨φ, ψ⟩_{s,w}‖ ≤ ‖φ‖_{H_w^s} * ‖ψ‖_{H_w^{-s}}`. -/
theorem norm_sobolevBilinPairing_le {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (φ : LCASobolevSpace μDual w s) (ψ : LCASobolevSpace μDual w (-s)) :
    ‖sobolevBilinPairing μDual s φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [sobolevBilinPairing_eq_inner μDual hw s φ ψ]
  calc ‖⟪lpConjEquiv (sobolevMeasure μDual w s) (sobolevShiftEquiv μDual hw (-s) s ψ), φ⟫_ℂ‖
      ≤ ‖lpConjEquiv (sobolevMeasure μDual w s) (sobolevShiftEquiv μDual hw (-s) s ψ)‖ * ‖φ‖ :=
        norm_inner_le_norm _ _
    _ = ‖ψ‖ * ‖φ‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    _ = ‖φ‖ * ‖ψ‖ := mul_comm _ _

/-- The **ℂ-linear isometric isomorphism**
`LCASobolevSpace μDual w (-s) ≃ₗᵢ[ℂ] StrongDual ℂ (LCASobolevSpace μDual w s)`
sending `ψ ∈ H_w^{-s}` to the continuous linear functional `φ ↦ ∫ χ, φ χ * ψ χ ∂μDual`. -/
@[expose]
def sobolevToStrongDualEquiv {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    LCASobolevSpace μDual w (-s) ≃ₗᵢ[ℂ] StrongDual ℂ (LCASobolevSpace μDual w s) :=
  ((sobolevShiftEquiv μDual hw (-s) s).trans
    (lpConjEquiv (sobolevMeasure μDual w s))).trans
    (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s))

/-- The **Sobolev duality isometric isomorphism**
`StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ[ℂ] LCASobolevSpace μDual w (-s)`:
every continuous linear functional `T ∈ (H_w^s)'` is represented by a unique `ψ₀ ∈ H_w^{-s}` via
`T φ = ∫ χ, φ χ * ψ₀ χ ∂μDual`, with `‖ψ₀‖_{H_w^{-s}} = ‖T‖`. -/
@[expose]
def sobolevStrongDualEquiv {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ[ℂ] LCASobolevSpace μDual w (-s) :=
  (sobolevToStrongDualEquiv μDual hw s).symm

theorem sobolevToStrongDualEquiv_apply {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (ψ : LCASobolevSpace μDual w (-s)) (φ : LCASobolevSpace μDual w s) :
    sobolevToStrongDualEquiv μDual hw s ψ φ = sobolevBilinPairing μDual s φ ψ := by
  rw [sobolevBilinPairing_eq_inner μDual hw s φ ψ]
  rfl

theorem sobolevStrongDualEquiv_pairing {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (T : StrongDual ℂ (LCASobolevSpace μDual w s)) (φ : LCASobolevSpace μDual w s) :
    T φ = sobolevBilinPairing μDual s φ (sobolevStrongDualEquiv μDual hw s T) := by
  rw [← sobolevToStrongDualEquiv_apply μDual hw s]
  simp [sobolevStrongDualEquiv]

/-- The Sobolev bilinear pairing as a continuous bilinear map
`LCASobolevSpace μDual w s →L[ℂ] LCASobolevSpace μDual w (-s) →L[ℂ] ℂ`. -/
@[expose]
def sobolevBilinPairingCLM {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    LCASobolevSpace μDual w s →L[ℂ] LCASobolevSpace μDual w (-s) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ sobolevBilinPairing μDual s φ ψ
          map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [sobolevBilinPairing_eq_inner μDual hw s, map_add, inner_add_left]
          map_smul' := fun c ψ ↦ by
            simp only [sobolevBilinPairing_eq_inner μDual hw s, map_smul, map_smulₛₗ,
              RingHom.id_apply, inner_smul_left, starRingEnd_self_apply, smul_eq_mul] }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          sobolevBilinPairing_eq_inner μDual hw s, inner_add_right]
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          sobolevBilinPairing_eq_inner μDual hw s, inner_smul_right, smul_eq_mul] }
    1 fun φ ψ ↦ by
      rw [one_mul]
      exact norm_sobolevBilinPairing_le μDual hw s φ ψ

@[simp]
theorem sobolevBilinPairingCLM_apply {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (φ : LCASobolevSpace μDual w s) (ψ : LCASobolevSpace μDual w (-s)) :
    sobolevBilinPairingCLM μDual hw s φ ψ = ∫ χ, φ χ * ψ χ ∂μDual :=
  rfl

/-- Explicit identification of the duality map with the Riesz representative:
if `T = InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s) ψ`, then `sobolevStrongDualEquiv T`
is a.e. equal to `(1 + w ^ 2) ^ (s / 2) * star ψ` in `H_w^{-s}`, with
`‖sobolevStrongDualEquiv T‖ = ‖ψ‖ = ‖T‖`. -/
theorem sobolevStrongDualEquiv_toDual_coeFn {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (ψ : LCASobolevSpace μDual w s) :
    (sobolevStrongDualEquiv μDual hw s
        (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s) ψ) :
        PontryaginDual G → ℂ) =ᵐ[μDual]
      fun χ ↦ ((sobolevFactor w s χ : ℝ) : ℂ) * star (ψ χ) := by
  have hval : sobolevStrongDualEquiv μDual hw s
      (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s) ψ) =
      sobolevShiftEquiv μDual hw s (-s) (star ψ) := by
    apply (sobolevToStrongDualEquiv μDual hw s).injective
    rw [sobolevStrongDualEquiv, LinearIsometryEquiv.apply_symm_apply,
      sobolevToStrongDualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      ← sobolevShiftEquiv_symm μDual hw (-s) s, LinearIsometryEquiv.apply_symm_apply,
      lpConjEquiv_apply, star_star]
  rw [hval]
  have hstar : ((star ψ : LCASobolevSpace μDual w s) : PontryaginDual G → ℂ) =ᵐ[μDual]
      star (ψ : PontryaginDual G → ℂ) :=
    (ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_star ψ)
  filter_upwards [sobolevShiftEquiv_coeFn μDual hw s (-s) (star ψ), hstar] with χ h1 h2
  rw [h1, h2, Pi.star_apply]
  have harg : (s - -s) / 2 = s := by ring
  rw [harg]

/-- The **conjugate-linear isometric isomorphism**
`StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ⋆[ℂ] LCASobolevSpace μDual w (-s)`
sending the Riesz functional `T = ⟪ψ, ·⟫_{H_w^s}` directly to `(1 + w ^ 2) ^ (s / 2) * ψ`,
matching the sesquilinear pairing `⟨φ, ψ₀⟩ = ∫ star ψ₀ * φ ∂μDual` of Section 9.1.1 (9.1.1.17). -/
def sobolevStrongDualConjEquiv {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ) :
    StrongDual ℂ (LCASobolevSpace μDual w s) ≃ₗᵢ⋆[ℂ] LCASobolevSpace μDual w (-s) :=
  (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s)).symm.trans
    (sobolevShiftEquiv μDual hw s (-s))

theorem sobolevStrongDualConjEquiv_toDual_coeFn {w : PontryaginDual G → ℝ} (hw : Continuous w)
    (s : ℝ) (ψ : LCASobolevSpace μDual w s) :
    (sobolevStrongDualConjEquiv μDual hw s
        (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s) ψ) :
        PontryaginDual G → ℂ) =ᵐ[μDual]
      fun χ ↦ ((sobolevFactor w s χ : ℝ) : ℂ) * ψ χ := by
  simp only [sobolevStrongDualConjEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  filter_upwards [sobolevShiftEquiv_coeFn μDual hw s (-s) ψ] with χ hχ
  rw [hχ]
  have harg : (s - -s) / 2 = s := by ring
  rw [harg]

theorem sobolevStrongDualConjEquiv_pairing {w : PontryaginDual G → ℝ} (hw : Continuous w) (s : ℝ)
    (T : StrongDual ℂ (LCASobolevSpace μDual w s)) (φ : LCASobolevSpace μDual w s) :
    T φ = ∫ χ, star (sobolevStrongDualConjEquiv μDual hw s T χ) * φ χ ∂μDual := by
  set ψ := (InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s)).symm T
  have hT : T = InnerProductSpace.toDual ℂ (LCASobolevSpace μDual w s) ψ := by simp [ψ]
  rw [hT, InnerProductSpace.toDual_apply_apply, lcaSobolevSpace_inner_eq μDual hw s]
  refine integral_congr_ae ?_
  filter_upwards [sobolevStrongDualConjEquiv_toDual_coeFn μDual hw s ψ] with χ hχ
  rw [hχ, star_mul', RCLike.star_def, Complex.conj_ofReal]
  ring

end WeightShiftAndDuality

/-! ### Frequency-side `L^1` inclusion under `(1 + w^2)^{-s/2} ∈ L^1(Ĝ, μDual)` -/

section FrequencyL1Embedding

/-- Under the Sobolev integrability condition `Integrable (sobolevFactor w (-s)) μDual`,
every `f ∈ LCASobolevSpace μDual w s` belongs to `L^1(PontryaginDual G, μDual)` with
`∫ χ, ‖f χ‖ ∂μDual ≤ √(∫ χ, (1 + (w χ) ^ 2) ^ (-s / 2) ∂μDual) * ‖f‖`. -/
theorem integrable_of_lcaSobolevSpace [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) (f : LCASobolevSpace μDual w s) :
    Integrable f μDual ∧
      ∫ χ, ‖f χ‖ ∂μDual ≤ Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual) * ‖f‖ := by
  let g : PontryaginDual G → ℝ := fun χ ↦ ‖f χ‖ * sobolevFactor w (s / 2) χ
  let h : PontryaginDual G → ℝ := fun χ ↦ sobolevFactor w (-s / 2) χ
  have hf_meas : AEStronglyMeasurable f μDual :=
    (Lp.aestronglyMeasurable f).mono_ac (absolutelyContinuous_sobolevMeasure μDual hw s)
  have hg_meas : AEStronglyMeasurable g μDual :=
    hf_meas.norm.mul (measurable_sobolevFactor hw (s / 2)).aestronglyMeasurable
  have hg_mem : MemLp g 2 μDual := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas]
    have hlt := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt ⊢
    refine (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ?_
    have hlt' : ∫⁻ χ, ‖f χ‖ₑ ^ (2 : ℝ) ∂sobolevMeasure μDual w s < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt
    have hs : ∫⁻ χ, ‖f χ‖ₑ ^ (2 : ℝ) ∂sobolevMeasure μDual w s =
        ∫⁻ χ, ENNReal.ofReal (sobolevFactor w s χ) * ‖f χ‖ₑ ^ (2 : ℝ) ∂μDual :=
      lintegral_withDensity_eq_lintegral_mul₀'
        (measurable_ofReal_sobolevFactor hw s).aemeasurable
        ((Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ))
    rw [hs] at hlt'
    refine (le_of_eq ?_).trans_lt hlt'
    refine lintegral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only [g]
    rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (sobolevFactor_nonneg w _ χ)),
      ENNReal.rpow_ofNat, ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (sobolevFactor_nonneg w _ χ)),
      mul_pow, sobolevFactor_sq, ENNReal.ofReal_mul (sq_nonneg _), mul_comm,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hh_meas : AEStronglyMeasurable h μDual :=
    (measurable_sobolevFactor hw (-s / 2)).aestronglyMeasurable
  have hh_mem : MemLp h 2 μDual := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh_meas]
    simp only [ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mpr ?_
    have hlt := hint.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine (le_of_eq ?_).trans_lt hlt
    refine lintegral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only [h]
    rw [Real.eNorm_eq_ofReal (sobolevFactor_nonneg w _ χ), ENNReal.rpow_ofNat,
      ← ENNReal.ofReal_pow (sobolevFactor_nonneg w _ χ),
      show -s / 2 = (-s) / 2 by ring, sobolevFactor_sq,
      Real.eNorm_eq_ofReal (sobolevFactor_nonneg w (-s) χ)]
  have hprod_int : Integrable (fun χ ↦ g χ * h χ) μDual :=
    hg_mem.integrable_mul hh_mem
  have hprod_eq : ∀ χ, g χ * h χ = ‖f χ‖ := fun χ ↦ by
    dsimp only [g, h]
    rw [mul_assoc, ← sobolevFactor_add,
      show s / 2 + -s / 2 = 0 by ring, sobolevFactor_zero, mul_one]
  have hf_int : Integrable f μDual :=
    (integrable_norm_iff hf_meas).mp (hprod_int.congr (.of_forall hprod_eq))
  refine ⟨hf_int, ?_⟩
  have hcs := real_inner_le_norm (hh_mem.toLp h) (hg_mem.toLp g)
  have hinner_eq : ⟪hh_mem.toLp h, hg_mem.toLp g⟫_ℝ = ∫ χ, ‖f χ‖ ∂μDual := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp, hg_mem.coeFn_toLp] with χ h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      hprod_eq χ]
  have hnorm_h : ‖hh_mem.toLp h‖ = Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual) := by
    have hsq : ‖hh_mem.toLp h‖ ^ 2 = ∫ χ, sobolevFactor w (-s) χ ∂μDual := by
      have h1 : ‖hh_mem.toLp h‖ ^ 2 = ⟪hh_mem.toLp h, hh_mem.toLp h⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp] with χ h1
      rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      dsimp only [h]
      rw [show -s / 2 = (-s) / 2 by ring, sobolevFactor_sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_g : ‖hg_mem.toLp g‖ = ‖f‖ := by
    have hsq : ‖hg_mem.toLp g‖ ^ 2 = ‖f‖ ^ 2 := by
      have h1 : ‖hg_mem.toLp g‖ ^ 2 = ⟪hg_mem.toLp g, hg_mem.toLp g⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, L2.inner_def, lcaSobolevSpace_norm_sq μDual hw s f]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with χ h1
      rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      dsimp only [g]
      rw [mul_pow, sobolevFactor_sq]
    nlinarith [norm_nonneg (hg_mem.toLp g), norm_nonneg f]
  rw [hinner_eq, hnorm_h, hnorm_g] at hcs
  exact hcs

/-- Linear inclusion `LCASobolevSpace μDual w s →ₗ[ℂ] Lp ℂ 1 μDual` under
`Integrable (sobolevFactor w (-s)) μDual`. -/
def sobolevToL1DualLM [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    LCASobolevSpace μDual w s →ₗ[ℂ] Lp ℂ 1 μDual where
  toFun f :=
    (memLp_one_iff_integrable.mpr (integrable_of_lcaSobolevSpace μDual hw hint f).1).toLp f
  map_add' f g := by
    apply Lp.ext
    have hfg : (f + g : LCASobolevSpace μDual w s) =ᵐ[μDual] fun χ ↦ f χ + g χ :=
      (ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_add f g)
    have h1 := (memLp_one_iff_integrable.mpr
      (integrable_of_lcaSobolevSpace μDual hw hint (f + g)).1).coeFn_toLp
    have h2 := (memLp_one_iff_integrable.mpr
      (integrable_of_lcaSobolevSpace μDual hw hint f).1).coeFn_toLp
    have h3 := (memLp_one_iff_integrable.mpr
      (integrable_of_lcaSobolevSpace μDual hw hint g).1).coeFn_toLp
    have hadd := Lp.coeFn_add
      ((memLp_one_iff_integrable.mpr (integrable_of_lcaSobolevSpace μDual hw hint f).1).toLp f)
      ((memLp_one_iff_integrable.mpr (integrable_of_lcaSobolevSpace μDual hw hint g).1).toLp g)
    filter_upwards [h1, h2, h3, hadd, hfg] with χ h1 h2 h3 hadd h4
    rw [h1, hadd, Pi.add_apply, h2, h3, h4]
  map_smul' c f := by
    apply Lp.ext
    have hcf : (c • f : LCASobolevSpace μDual w s) =ᵐ[μDual] fun χ ↦ c • f χ :=
      (ae_sobolevMeasure_iff μDual hw s).mp (Lp.coeFn_smul c f)
    have h1 := (memLp_one_iff_integrable.mpr
      (integrable_of_lcaSobolevSpace μDual hw hint (c • f)).1).coeFn_toLp
    have h2 := (memLp_one_iff_integrable.mpr
      (integrable_of_lcaSobolevSpace μDual hw hint f).1).coeFn_toLp
    have hsmul := Lp.coeFn_smul c
      ((memLp_one_iff_integrable.mpr (integrable_of_lcaSobolevSpace μDual hw hint f).1).toLp f)
    filter_upwards [h1, h2, hsmul, hcf] with χ h1 h2 hsmul h3
    simp only [RingHom.id_apply] at *
    rw [h1, hsmul, Pi.smul_apply, h2, h3]

/-- Under `Integrable (sobolevFactor w (-s)) μDual`, the continuous linear inclusion
`LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 1 μDual` with explicit operator norm bound
`√(∫ χ, (1 + (w χ) ^ 2) ^ (-s / 2) ∂μDual)`. -/
def sobolevToL1DualCLM [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    LCASobolevSpace μDual w s →L[ℂ] Lp ℂ 1 μDual :=
  (sobolevToL1DualLM μDual hw hint).mkContinuous
    (Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual)) fun f ↦ by
      have hf_meas : AEStronglyMeasurable f μDual :=
        (Lp.aestronglyMeasurable f).mono_ac (absolutelyContinuous_sobolevMeasure μDual hw s)
      change ‖(memLp_one_iff_integrable.mpr
        (integrable_of_lcaSobolevSpace μDual hw hint f).1).toLp f‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hf_meas,
        ← integral_norm_eq_lintegral_eNorm hf_meas]
      exact (integrable_of_lcaSobolevSpace μDual hw hint f).2

theorem sobolevToL1DualCLM_coeFn [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) (f : LCASobolevSpace μDual w s) :
    (sobolevToL1DualCLM μDual hw hint f : PontryaginDual G → ℂ) =ᵐ[μDual] f :=
  (memLp_one_iff_integrable.mpr (integrable_of_lcaSobolevSpace μDual hw hint f).1).coeFn_toLp

theorem norm_sobolevToL1DualCLM_le [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) (f : LCASobolevSpace μDual w s) :
    ‖sobolevToL1DualCLM μDual hw hint f‖ ≤
      Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual) * ‖f‖ := by
  have hf_meas : AEStronglyMeasurable f μDual :=
    (Lp.aestronglyMeasurable f).mono_ac (absolutelyContinuous_sobolevMeasure μDual hw s)
  change ‖(memLp_one_iff_integrable.mpr
    (integrable_of_lcaSobolevSpace μDual hw hint f).1).toLp f‖ ≤ _
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hf_meas,
    ← integral_norm_eq_lintegral_eNorm hf_meas]
  exact (integrable_of_lcaSobolevSpace μDual hw hint f).2

theorem sobolevToL1DualCLM_injective [OpensMeasurableSpace (PontryaginDual G)]
    {w : PontryaginDual G → ℝ} (hw : Continuous w) {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) :
    Function.Injective (sobolevToL1DualCLM μDual hw hint) := by
  intro f g hfg
  apply Lp.ext
  have h0 : (sobolevToL1DualCLM μDual hw hint f : PontryaginDual G → ℂ) =ᵐ[μDual]
      sobolevToL1DualCLM μDual hw hint g :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 1 μDual ↦ (u : _ → ℂ)) hfg)
  exact (ae_sobolevMeasure_iff μDual hw s).mpr
    ((sobolevToL1DualCLM_coeFn μDual hw hint f).symm.trans
      (h0.trans (sobolevToL1DualCLM_coeFn μDual hw hint g)))

/-- The Sobolev embedding constant `√(∫ χ, (1 + (w χ) ^ 2) ^ (-s / 2) ∂μDual)` is strictly positive
whenever `μDual` is nonzero (e.g., a Haar/Plancherel measure). -/
theorem sqrt_integral_sobolevFactor_pos {w : PontryaginDual G → ℝ} {s : ℝ}
    (hint : Integrable (sobolevFactor w (-s)) μDual) (hμ : μDual ≠ 0) :
    0 < Real.sqrt (∫ χ, sobolevFactor w (-s) χ ∂μDual) := by
  refine Real.sqrt_pos.mpr ?_
  rw [integral_pos_iff_support_of_nonneg (sobolevFactor_nonneg w (-s)) hint]
  have hsupp : Function.support (sobolevFactor w (-s)) = Set.univ := by
    ext χ
    simp [sobolevFactor_ne_zero w (-s) χ]
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr hμ

end FrequencyL1Embedding

end MeasureTheory
