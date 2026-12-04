/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicCylinder.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Mixed Fourier–Lebesgue Spaces and Multiplier Estimates on the Cylinder

Mixed Fourier–Lebesgue spaces `B_{x₃} Lᵖ_{x̃}` on `Cyl3 = ℝ² × AddCircle (2π)`, product Hölder
inequalities, mixed-to-isotropic interpolation, Morrey embeddings, and Mikhlin–Hörmander
Riesz / Biot–Savart bounds.

## Main declarations

* `PeriodicCylinder.cyl3FourierCoeff`, `PeriodicCylinder.bzLpNorm`, `PeriodicCylinder.MemBzLp`:
  vertical Fourier modes, mixed seminorm, membership, and `Lᵖ` comparisons
  (`eLpNorm_slice_le_bzLpNorm`, `eLpNorm_cyl3Measure_le_bzLpNorm`).
* `PeriodicCylinder.fourierCoeff_mul_eq_tsum`, `PeriodicCylinder.bzLpNorm_smul_le`,
  `PeriodicCylinder.bzLpNorm_mul_le`: product Hölder inequalities in `B_{x₃} Lᵖ_{x̃}`.
* `PeriodicCylinder.eLpNorm_fourierCoeff_count_le`,
  `PeriodicCylinder.exists_bzLpNorm_le_eLpNorm_cyl3Measure`: Hausdorff–Young on `AddCircle` and
  mixed-to-isotropic interpolation for `1 < p ≤ 2`.
* `PeriodicCylinder.exists_cyl3MorreyNorm_le_bzLpNorm`: embedding
  `B_{x₃} L^q_{x̃} ↪ M^{3q/2}_q(Cyl3)`.
* `PeriodicCylinder.cyl3RieszSymbol`, `PeriodicCylinder.cyl3RieszModeCLM`,
  `PeriodicCylinder.cyl3RieszModeLpCLM`, `PeriodicCylinder.exists_bzLpNorm_cyl3Riesz_le`,
  `PeriodicCylinder.exists_eLpNorm_four_le_eLpNorm_fderiv_four_thirds`,
  `PeriodicCylinder.cyl3BiotSavartSymbol`,
  `PeriodicCylinder.exists_bzLpNorm_four_le_of_fderiv_cyl3Riesz`: uniform-in-`ζ` 3D Riesz bounds,
  2D `W^{1, 4/3} ↪ L⁴` Sobolev embedding, and Biot–Savart bounds.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real ComplexConjugate Topology ContDiff FourierTransform
open MeasureTheory Metric Filter ContinuousLinearMap Module AddCircle

namespace PeriodicCylinder

/-- Positivity of the vertical period `2π` on `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosMixedFourierLp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Mixed Fourier–Lebesgue Space `B_{x₃} Lᵖ_{x̃}` -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `ζ`-th vertical Fourier coefficient of `f : Cyl3 → F` at `x ∈ ℝ²` with respect to
the normalized Haar measure on `AddCircle (2π)`. -/
def cyl3FourierCoeff (f : Cyl3 → F) (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) ζ

theorem cyl3FourierCoeff_def (f : Cyl3 → F) (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    cyl3FourierCoeff f ζ x = fourierCoeff (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) ζ := rfl

/-- The mixed Fourier–Lebesgue seminorm `‖f‖_{B_{x₃} Lᵖ_{x̃}} = ∑_{ζ ∈ ℤ} ‖f̂(·, ζ)‖_{Lᵖ(ℝ²)}`. -/
def bzLpNorm (p : ℝ≥0∞) (f : Cyl3 → F) : ℝ≥0∞ :=
  ∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff f ζ) p volume

theorem bzLpNorm_def (p : ℝ≥0∞) (f : Cyl3 → F) :
    bzLpNorm p f = ∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff f ζ) p volume := rfl

/-- Membership in `B_{x₃} Lᵖ_{x̃}`: every vertical Fourier mode is a.e. strongly measurable on `ℝ²`
and `bzLpNorm p f < ∞`. -/
def MemBzLp (p : ℝ≥0∞) (f : Cyl3 → F) : Prop :=
  (∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume) ∧ bzLpNorm p f < (∞ : ℝ≥0∞)

theorem memBzLp_def (p : ℝ≥0∞) (f : Cyl3 → F) :
    MemBzLp p f ↔
      (∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume) ∧ bzLpNorm p f < (∞ : ℝ≥0∞) := .rfl

@[simp] theorem cyl3FourierCoeff_zero (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    cyl3FourierCoeff (0 : Cyl3 → F) ζ x = 0 := by simp [cyl3FourierCoeff_def, fourierCoeff]

@[simp] theorem cyl3FourierCoeff_neg (f : Cyl3 → F) (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    cyl3FourierCoeff (-f) ζ x = -cyl3FourierCoeff f ζ x := by
  simp [cyl3FourierCoeff_def, fourierCoeff, integral_neg]

@[simp] theorem cyl3FourierCoeff_const_smul (c : ℂ) (f : Cyl3 → F) (ζ : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : cyl3FourierCoeff (c • f) ζ x = c • cyl3FourierCoeff f ζ x :=
  fourierCoeff.const_smul (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) c ζ

theorem cyl3FourierCoeff_add {f g : Cyl3 → F} (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2))
    (hf : Integrable (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) haarAddCircle)
    (hg : Integrable (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) haarAddCircle) :
    cyl3FourierCoeff (f + g) ζ x = cyl3FourierCoeff f ζ x + cyl3FourierCoeff g ζ x :=
  congrFun (fourierCoeff.add hf hg) ζ

@[simp] theorem bzLpNorm_zero (p : ℝ≥0∞) : bzLpNorm p (0 : Cyl3 → F) = 0 := by
  simp [bzLpNorm_def, show ∀ ζ, cyl3FourierCoeff (0 : Cyl3 → F) ζ = 0 from fun _ ↦ funext fun _ ↦
    cyl3FourierCoeff_zero _ _]

@[simp] theorem bzLpNorm_neg (p : ℝ≥0∞) (f : Cyl3 → F) : bzLpNorm p (-f) = bzLpNorm p f :=
  tsum_congr fun ζ ↦ by
    rw [show cyl3FourierCoeff (-f) ζ = -cyl3FourierCoeff f ζ from funext (cyl3FourierCoeff_neg f ζ),
      eLpNorm_neg]

@[simp] theorem bzLpNorm_const_smul (p : ℝ≥0∞) (c : ℂ) (f : Cyl3 → F) :
    bzLpNorm p (c • f) = ‖c‖ₑ * bzLpNorm p f := by
  rw [bzLpNorm_def, bzLpNorm_def, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun ζ ↦ by
    rw [show cyl3FourierCoeff (c • f) ζ = c • cyl3FourierCoeff f ζ from
      funext (cyl3FourierCoeff_const_smul c f ζ), eLpNorm_const_smul]

theorem eLpNorm_cyl3FourierCoeff_le_bzLpNorm (p : ℝ≥0∞) (f : Cyl3 → F) (ζ : ℤ) :
    eLpNorm (cyl3FourierCoeff f ζ) p volume ≤ bzLpNorm p f :=
  le_tsum (fun k ↦ eLpNorm (cyl3FourierCoeff f k) p volume) ζ

theorem bzLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Cyl3 → F}
    (hf_int : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) haarAddCircle)
    (hg_int : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) haarAddCircle) :
    bzLpNorm p (f + g) ≤ bzLpNorm p f + bzLpNorm p g := by
  rw [bzLpNorm_def, bzLpNorm_def, bzLpNorm_def, ← tsum_add]
  refine tsum_le_tsum fun ζ ↦ (eLpNorm_congr_ae ?_).le.trans (eLpNorm_add_le hp)
  filter_upwards [hf_int, hg_int] with x hfx hgx using cyl3FourierCoeff_add ζ x hfx hgx

theorem MemBzLp.zero (p : ℝ≥0∞) : MemBzLp p (0 : Cyl3 → F) :=
  ⟨fun ζ ↦ (show cyl3FourierCoeff (0 : Cyl3 → F) ζ = 0 from funext (cyl3FourierCoeff_zero ζ)) ▸
    aestronglyMeasurable_zero, by simp⟩

theorem MemBzLp.neg {p : ℝ≥0∞} {f : Cyl3 → F} (hf : MemBzLp p f) : MemBzLp p (-f) :=
  ⟨fun ζ ↦ (show cyl3FourierCoeff (-f) ζ = -cyl3FourierCoeff f ζ from
    funext (cyl3FourierCoeff_neg f ζ)) ▸ (hf.1 ζ).neg, by simpa using hf.2⟩

theorem MemBzLp.const_smul {p : ℝ≥0∞} {f : Cyl3 → F} (c : ℂ) (hf : MemBzLp p f) :
    MemBzLp p (c • f) :=
  ⟨fun ζ ↦ (show cyl3FourierCoeff (c • f) ζ = c • cyl3FourierCoeff f ζ from
    funext (cyl3FourierCoeff_const_smul c f ζ)) ▸ (hf.1 ζ).const_smul c, by
      rw [bzLpNorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemBzLp.add {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Cyl3 → F} (hf : MemBzLp p f) (hg : MemBzLp p g)
    (hf_int : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) haarAddCircle)
    (hg_int : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) haarAddCircle) :
    MemBzLp p (f + g) := by
  refine ⟨fun ζ ↦ ((hf.1 ζ).add (hg.1 ζ)).congr ?_,
    (bzLpNorm_add_le hp hf_int hg_int).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩
  filter_upwards [hf_int, hg_int] with x hfx hgx using (cyl3FourierCoeff_add ζ x hfx hgx).symm

end

private theorem enorm_fourier {T : ℝ} (ζ : ℤ) (z : AddCircle T) :
    ‖fourier ζ z‖ₑ = 1 := by
  rw [← ofReal_norm, fourier_apply, Circle.norm_coe, ENNReal.ofReal_one]

private theorem aestronglyMeasurable_slice_left {F : Type*} [NormedAddCommGroup F] {f : Cyl3 → F}
    (hf : AEStronglyMeasurable f cyl3Measure) :
    ∀ᵐ z : AddCircle (2 * Real.pi) ∂volume, AEStronglyMeasurable (fun x ↦ f (x, z)) volume := by
  rw [cyl3Measure_def] at hf
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk)] with z hz
  exact (hf.stronglyMeasurable_mk.comp_measurable
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable.congr (hz.mono fun _ h ↦ h.symm)

private theorem eLpNorm_le_tsum_eLpNorm {α ι G H : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] [Countable ι] [NormedAddCommGroup G] [NormedAddCommGroup H] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : α → G} {h : ι → α → H} (hg : AEStronglyMeasurable g μ)
    (hh : ∀ n, AEStronglyMeasurable (h n) μ) (hle : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ ∑' n, ‖h n x‖ₑ) :
    eLpNorm g p μ ≤ ∑' n, eLpNorm (h n) p μ := by
  rcases eq_or_ne p (∞ : ℝ≥0∞) with rfl | hp_top
  · rw [eLpNorm_exponent_top hg]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hall : ∀ᵐ x ∂μ, ∀ n, ‖h n x‖ₑ ≤ eLpNorm (h n) ∞ μ :=
      ae_all_iff.mpr fun n ↦ by rw [eLpNorm_exponent_top (hh n)]; exact ae_le_eLpNormEssSup
    filter_upwards [hle, hall] with x hx hxn using hx.trans (tsum_le_tsum hxn)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hpr
    let _ : MeasurableSpace ι := ⊤
    have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
    have hF_meas : AEMeasurable (Function.uncurry fun x (n : ι) ↦ ‖h n x‖ₑ)
        (μ.prod (Measure.count : Measure ι)) := by
      refine ⟨fun z : α × ι ↦ (hh z.2).eNorm.mk _ z.1,
        measurable_from_prod_countable_left (fun n ↦ (hh n).eNorm.measurable_mk), ?_⟩
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_all_iff.mpr fun n ↦ (hh n).eNorm.ae_eq_mk)] with z hz using hz z.2
    have h1 : eLpNorm g p μ ≤
        (∫⁻ x, (∫⁻ n : ι, ‖h n x‖ₑ ∂Measure.count) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg]
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hle.mono fun x hx ↦ ?_))
        (one_div_nonneg.mpr hp_pos.le)
      rw [lintegral_count]; exact ENNReal.rpow_le_rpow hx hp_pos.le
    refine h1.trans ((TauCeti.lintegral_Lp_lintegral_le hF_meas hpr).trans_eq ?_)
    rw [lintegral_count]
    exact tsum_congr fun n ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hh n)).symm

/-- Uniform-in-`z` `Lᵖ(ℝ²)` slice bound from the mixed Fourier–Lebesgue norm. -/
theorem eLpNorm_slice_le_bzLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Cyl3 → F}
    (hf_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume)
    (z : AddCircle (2 * Real.pi)) (hfz : AEStronglyMeasurable (fun x ↦ f (x, z)) volume)
    (hsum : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      HasSum (fun ζ : ℤ ↦ fourier ζ z • cyl3FourierCoeff f ζ x) (f (x, z))) :
    eLpNorm (fun x ↦ f (x, z)) p volume ≤ bzLpNorm p f := by
  refine eLpNorm_le_tsum_eLpNorm hp hfz hf_m ?_
  filter_upwards [hsum] with x hx
  rw [← hx.tsum_eq]
  exact eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun ζ ↦ by
    rw [eNorm_smul, enorm_fourier, one_mul])

/-- Pointwise Fourier-series representation on cylinder slices for continuous `f(x, ·)` with
summable Fourier coefficients. -/
theorem ae_hasSum_fourier_cyl3FourierCoeff_complex {f : Cyl3 → ℂ}
    (hf_cont : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Continuous (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)))
    (hf_sum : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      Summable (fun ζ : ℤ ↦ cyl3FourierCoeff f ζ x)) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ z : AddCircle (2 * Real.pi),
      HasSum (fun ζ : ℤ ↦ fourier ζ z • cyl3FourierCoeff f ζ x) (f (x, z)) := by
  filter_upwards [hf_cont, hf_sum] with x hcx hsx z
  simpa [cyl3FourierCoeff_def, smul_eq_mul, mul_comm] using
    has_pointwise_sum_fourier_series_of_summable (f := (⟨fun w ↦ f (x, w), hcx⟩ : C(_, ℂ))) hsx z

/-- Isotropic `Lᵖ(Cyl3)` comparison: `‖f‖_{Lᵖ(Cyl3)} ≤ (2π)^{1/p} ‖f‖_{B_{x₃} Lᵖ_{x̃}}`. -/
theorem eLpNorm_cyl3Measure_le_bzLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Cyl3 → F}
    (hf_meas : AEStronglyMeasurable f cyl3Measure)
    (hf_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume)
    (hsum : ∀ᵐ y : Cyl3 ∂cyl3Measure,
      HasSum (fun ζ : ℤ ↦ fourier ζ y.2 • cyl3FourierCoeff f ζ y.1) (f y)) :
    eLpNorm f p cyl3Measure ≤ ENNReal.ofReal (2 * Real.pi) ^ p.toReal⁻¹ * bzLpNorm p f := by
  rcases eq_or_ne p (∞ : ℝ≥0∞) with rfl | hp_top
  · simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    rw [eLpNorm_exponent_top hf_meas]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hall : ∀ᵐ y : Cyl3 ∂cyl3Measure, ∀ ζ : ℤ,
        ‖cyl3FourierCoeff f ζ y.1‖ₑ ≤ eLpNorm (cyl3FourierCoeff f ζ) ∞ volume :=
      ae_all_iff.mpr fun ζ ↦ by
        rw [cyl3Measure_def]
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (show ∀ᵐ x ∂volume, ‖cyl3FourierCoeff f ζ x‖ₑ ≤ eLpNorm (cyl3FourierCoeff f ζ) ∞ volume
            by rw [eLpNorm_exponent_top (hf_m ζ)]; exact ae_le_eLpNormEssSup)
    filter_upwards [hsum, hall] with y hy hyζ
    rw [← hy.tsum_eq]
    exact (eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun ζ ↦ by
      rw [eNorm_smul, enorm_fourier, one_mul])).trans (tsum_le_tsum hyζ)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hslice_meas := aestronglyMeasurable_slice_left hf_meas
    have hslice : ∀ᵐ z : AddCircle (2 * Real.pi) ∂volume,
        eLpNorm (fun x ↦ f (x, z)) p volume ≤ bzLpNorm p f := by
      filter_upwards [hslice_meas, Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          (by rwa [← cyl3Measure_def]))] with z hzm hz
      exact eLpNorm_slice_le_bzLpNorm hp hf_m z hzm hz
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_meas, one_div, cyl3Measure_def,
      lintegral_prod_symm _ (hf_meas.eNorm.pow_const p.toReal)]
    have hbd : ∫⁻ z : AddCircle (2 * Real.pi),
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖f (x, z)‖ₑ ^ p.toReal ∂volume ∂volume ≤
        ENNReal.ofReal (2 * Real.pi) * bzLpNorm p f ^ p.toReal := by
      refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, volume_univ_addCircle_two_pi,
        mul_comm])
      filter_upwards [hslice_meas, hslice] with z hzm hz
      have hz' := ENNReal.rpow_le_rpow hz hp_pos.le
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hzm, one_div,
        ENNReal.rpow_inv_rpow hp_pos.ne'] at hz'
    refine (ENNReal.rpow_le_rpow hbd (inv_nonneg.mpr hp_pos.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le), ENNReal.rpow_rpow_inv hp_pos.ne']

/-! ### Section 2: Product Hölder Inequality in `B_{x₃} Lᵖ_{x̃}` -/

/-- Convolution formula for Fourier coefficients of a product of two `L²` functions on
`AddCircle T`: `(f * g)^∧(ζ) = ∑_{η ∈ ℤ} f̂(ζ - η) ĝ(η)`. -/
theorem fourierCoeff_mul_eq_tsum {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle) (ζ : ℤ) :
    fourierCoeff (fun z ↦ f z * g z) ζ =
      ∑' η : ℤ, fourierCoeff f (ζ - η) * fourierCoeff g η := by
  have h1 : MemLp (fun z ↦ conj (f z) * fourier ζ z) 2 haarAddCircle :=
    hf.norm.mono' ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable).mul (fourier ζ).continuous.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_conj])
  let u : Lp ℂ 2 (haarAddCircle (T := T)) := h1.toLp _
  let v : Lp ℂ 2 (haarAddCircle (T := T)) := hg.toLp _
  have hinner : fourierCoeff (fun z ↦ f z * g z) ζ = inner ℂ u v := by
    rw [MeasureTheory.L2.inner_def, fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, hg.coeFn_toLp] with z hu hv
    rw [hu, hv, RCLike.inner_apply', map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, ← fourier_neg, smul_eq_mul]; ring
  have hparseval : inner ℂ u v = ∑' η : ℤ, conj (fourierCoeff u η) * fourierCoeff v η := by
    have h2 := (innerSL ℂ u).hasSum (hasSum_fourier_series_L2 v)
    change inner ℂ u v = _
    rw [← innerSL_apply_apply (𝕜 := ℂ) u v, ← h2.tsum_eq]
    exact tsum_congr fun η ↦ by
      rw [innerSL_apply_apply, inner_smul_right, ← coe_fourierBasis, ← inner_conj_symm,
        ← HilbertBasis.repr_apply_apply, fourierBasis_repr]; ring
  rw [hinner, hparseval]
  refine tsum_congr fun η ↦ ?_
  rw [congrFun (fourierCoeff_congr_ae hg.coeFn_toLp) η]
  congr 1
  change conj (∫ z : AddCircle T, fourier (-η) z * u z ∂haarAddCircle) = _
  rw [← integral_conj, fourierCoeff]
  refine integral_congr_ae (h1.coeFn_toLp.mono fun z hz ↦ ?_)
  dsimp only [u]
  rw [hz, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← fourier_neg, neg_neg, ← fourier_neg, smul_eq_mul, ← mul_rotate', ← mul_assoc,
    ← fourier_add, show -ζ + η = -(ζ - η) by abel]

/-- Product Hölder inequality in `B_{x₃} Lᵖ_{x̃}` for scalar-vector multiplication:
`‖f • g‖_{B_{x₃} L^q} ≤ ‖f‖_{B_{x₃} L^{p₁}} ‖g‖_{B_{x₃} L^{p₂}}`. -/
theorem bzLpNorm_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p₁ p₂ q : ℝ≥0∞} (hq : 1 ≤ q) [ENNReal.HolderTriple p₁ p₂ q]
    {f : Cyl3 → ℂ} {g : Cyl3 → F}
    (hf_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume)
    (hg_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff g ζ) volume)
    (hfg_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff (fun y ↦ f y • g y) ζ) volume)
    (hconv : ∀ ζ, ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      cyl3FourierCoeff (fun y ↦ f y • g y) ζ x =
        ∑' η : ℤ, cyl3FourierCoeff f (ζ - η) x • cyl3FourierCoeff g η x) :
    bzLpNorm q (fun y ↦ f y • g y) ≤ bzLpNorm p₁ f * bzLpNorm p₂ g := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [bzLpNorm_def, bzLpNorm_def, bzLpNorm_def]
  calc ∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff (fun y ↦ f y • g y) ζ) q volume
      ≤ ∑' ζ : ℤ, ∑' η : ℤ,
          eLpNorm (fun x ↦ cyl3FourierCoeff f (ζ - η) x • cyl3FourierCoeff g η x) q volume :=
        tsum_le_tsum fun ζ ↦ eLpNorm_le_tsum_eLpNorm hq (hfg_m ζ)
          (fun η ↦ (hf_m (ζ - η)).smul (hg_m η))
          ((hconv ζ).mono fun x hx ↦ by rw [hx]; exact eNorm_tsum_le_tsum_eNorm)
    _ ≤ ∑' ζ : ℤ, ∑' η : ℤ,
          eLpNorm (cyl3FourierCoeff f (ζ - η)) p₁ volume *
            eLpNorm (cyl3FourierCoeff g η) p₂ volume :=
        tsum_le_tsum fun _ ↦ tsum_le_tsum fun _ ↦ eLpNorm_smul_le_mul_eLpNorm_of_pos hq_pos
    _ = ∑' η : ℤ, ∑' ζ : ℤ,
          eLpNorm (cyl3FourierCoeff f (ζ - η)) p₁ volume *
            eLpNorm (cyl3FourierCoeff g η) p₂ volume := tsum_comm
    _ = (∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff f ζ) p₁ volume) *
          ∑' η : ℤ, eLpNorm (cyl3FourierCoeff g η) p₂ volume := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun η ↦ by
          rw [ENNReal.tsum_mul_right]; congr 1
          exact Equiv.tsum_eq (Equiv.subRight η) (fun k ↦ eLpNorm (cyl3FourierCoeff f k) p₁ volume)

/-- Product Hölder inequality in `B_{x₃} Lᵖ_{x̃}` for complex-valued functions with `L²` vertical
slices: `‖f * g‖_{B_{x₃} L^q} ≤ ‖f‖_{B_{x₃} L^{p₁}} ‖g‖_{B_{x₃} L^{p₂}}`. -/
theorem bzLpNorm_mul_le {p₁ p₂ q : ℝ≥0∞} (hq : 1 ≤ q) [ENNReal.HolderTriple p₁ p₂ q]
    {f g : Cyl3 → ℂ}
    (hf_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff f ζ) volume)
    (hg_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff g ζ) volume)
    (hfg_m : ∀ ζ, AEStronglyMeasurable (cyl3FourierCoeff (fun y ↦ f y * g y) ζ) volume)
    (hf_L2 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      MemLp (fun z : AddCircle (2 * Real.pi) ↦ f (x, z)) 2 haarAddCircle)
    (hg_L2 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      MemLp (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) 2 haarAddCircle) :
    bzLpNorm q (fun y ↦ f y * g y) ≤ bzLpNorm p₁ f * bzLpNorm p₂ g :=
  bzLpNorm_smul_le hq hf_m hg_m hfg_m fun ζ ↦ by
    filter_upwards [hf_L2, hg_L2] with x hfx hgx using fourierCoeff_mul_eq_tsum hfx hgx ζ

/-! ### Section 3: Mixed-to-Isotropic Interpolation (`1 < p ≤ 2`) -/

/-- Integration by parts for vertical Fourier coefficients on `AddCircle (2π)`:
`(∂_{x₃} f)^∧(x, ζ) = (i ζ) f̂(x, ζ)`. -/
theorem cyl3FourierCoeff_deriv_eq {f df : Cyl3 → ℂ} (x : EuclideanSpace ℝ (Fin 2))
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x, (s : AddCircle (2 * Real.pi))))
      (df (x, (t : AddCircle (2 * Real.pi)))) t)
    (hdf_int : IntervalIntegrable
      (fun s : ℝ ↦ df (x, (s : AddCircle (2 * Real.pi)))) volume 0 (2 * Real.pi))
    (ζ : ℤ) : cyl3FourierCoeff df ζ x = (Complex.I * ζ) * cyl3FourierCoeff f ζ x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfc_eq : ∀ g : Cyl3 → ℂ, cyl3FourierCoeff g ζ x =
      fourierCoeffOn h2pi (fun s : ℝ ↦ g (x, (s : AddCircle (2 * Real.pi)))) ζ := fun g ↦ by
    rw [cyl3FourierCoeff_def, fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  have hper : ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      ((0 : ℝ) : AddCircle (2 * Real.pi)) := by simp
  rw [hfc_eq f, hfc_eq df]
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp only [Int.cast_zero, mul_zero, zero_mul, fourierCoeffOn_eq_integral, neg_zero,
      fourier_zero, one_smul, sub_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hdf_int, hper,
      sub_self, smul_zero]
  · have hibp := fourierCoeffOn_of_hasDerivAt h2pi hζ (fun t _ ↦ hderiv t) hdf_int
    rw [hper, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (ζ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hζ)
    have h1 := congrArg (fun w : ℂ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (ζ : ℂ)) * w) hibp
    rw [← mul_assoc, mul_one_div_cancel hden, one_mul] at h1
    refine (mul_left_cancel₀ (mul_ne_zero (show (-2 : ℂ) ≠ 0 by norm_num) hpi) ?_).symm
    push_cast at h1; linear_combination h1

private theorem enorm_rpow_two {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

private theorem memLp_fourierCoeff_count {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (haarAddCircle (T := T))) :
    MemLp (fourierCoeff (u : AddCircle T → ℂ)) 2 Measure.count := by
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_count]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  simp_rw [enorm_rpow_two]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hasSum_sq_fourierCoeff u).summable]
  exact ENNReal.ofReal_ne_top

private def circleFourierL2CLM (T : ℝ) [Fact (0 < T)] :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure ℤ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_fourierCoeff_count u).toLp _
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_fourierCoeff_count (u + v)).coeFn_toLp,
          (memLp_fourierCoeff_count u).coeFn_toLp, (memLp_fourierCoeff_count v).coeFn_toLp,
          Lp.coeFn_add ((memLp_fourierCoeff_count u).toLp _)
            ((memLp_fourierCoeff_count v).toLp _)] with ζ h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, congrFun (fourierCoeff_congr_ae (Lp.coeFn_add u v)) ζ,
          congrFun (fourierCoeff.add ((Lp.memLp u).integrable one_le_two)
            ((Lp.memLp v).integrable one_le_two)) ζ]; rfl
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_fourierCoeff_count (c • u)).coeFn_toLp,
          (memLp_fourierCoeff_count u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_fourierCoeff_count u).toLp _)] with ζ h1 h2 h3
        rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2,
          congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c u)) ζ]
        exact fourierCoeff.const_smul (u : AddCircle T → ℂ) c ζ }
    1
    (fun u ↦ by
      change ‖(memLp_fourierCoeff_count u).toLp _‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_fourierCoeff_count u).coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (measurable_of_countable _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, lintegral_count]
      simp_rw [enorm_rpow_two]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hasSum_sq_fourierCoeff u).summable,
        ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).norm.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _), tsum_sq_fourierCoeff u])

private theorem circleFourierL2CLM_apply {T : ℝ} [Fact (0 < T)]
    (u : Lp ℂ 2 (haarAddCircle (T := T))) (ζ : ℤ) :
    (circleFourierL2CLM T u : ℤ → ℂ) ζ = fourierCoeff (u : AddCircle T → ℂ) ζ := by
  by_contra hne
  exact (by simp : (0 : ℝ≥0∞) < Measure.count {ζ}).ne' (le_antisymm
    ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans
      (ae_iff.mp (memLp_fourierCoeff_count u).coeFn_toLp).le) zero_le)

/-- **Hausdorff–Young inequality on `AddCircle T`**: for `1 ≤ p ≤ 2` and Hölder conjugate `q`,
`‖f̂‖_{ℓ^q(ℤ)} ≤ ‖f‖_{Lᵖ(haarAddCircle)}`, via Riesz–Thorin interpolation. -/
theorem eLpNorm_fourierCoeff_count_le {T : ℝ} [Fact (0 < T)] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] (hq : 2 ≤ q) {f : AddCircle T → ℂ}
    (hf : MemLp f p haarAddCircle) :
    eLpNorm (fourierCoeff f) q Measure.count ≤ eLpNorm f p haarAddCircle := by
  have hFop_norm : ‖circleFourierL2CLM T‖ ≤ (1 : ℝ≥0) :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hFop_L1 : ∀ u : Lp ℂ 2 (haarAddCircle (T := T)), Integrable u haarAddCircle →
      eLpNorm (circleFourierL2CLM T u) ∞ Measure.count ≤
        (1 : ℝ≥0) * eLpNorm u 1 haarAddCircle := fun u _ ↦ by
    rw [ENNReal.coe_one, one_mul, eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ζ ↦ ?_)
    rw [circleFourierL2CLM_apply u ζ, fourierCoeff]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z ↦ by
      rw [eNorm_smul, enorm_fourier, one_mul])
  have hL2 : ∀ u : AddCircle T → ℂ, MemLp u 2 haarAddCircle → MemLp u p haarAddCircle →
      eLpNorm (fourierCoeff u) q Measure.count ≤ eLpNorm u p haarAddCircle := fun u hu2 hup ↦ by
    let uL2 : Lp ℂ 2 (haarAddCircle (T := T)) := hu2.toLp u
    have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
      (circleFourierL2CLM T) hFop_L1 hFop_norm hq uL2 (hup.ae_eq hu2.coeFn_toLp.symm)
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at hRT
    have hfc_eq : (circleFourierL2CLM T uL2 : ℤ → ℂ) = fourierCoeff u := funext fun ζ ↦ by
      rw [circleFourierL2CLM_apply uL2 ζ]; exact congrFun (fourierCoeff_congr_ae hu2.coeFn_toLp) ζ
    rwa [hfc_eq, eLpNorm_congr_ae hu2.coeFn_toLp] at hRT
  let g : AddCircle T → ℂ := hf.aestronglyMeasurable.mk f
  have hgm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hgae : f =ᵐ[haarAddCircle] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgp : MemLp g p haarAddCircle := hf.ae_eq hgae
  let fn : ℕ → AddCircle T → ℂ := fun n ↦ {z | ‖g z‖ ≤ (n : ℝ)}.indicator g
  have hfn_sm : ∀ n, StronglyMeasurable (fn n) := fun n ↦
    hgm.indicator (measurableSet_le hgm.norm.measurable measurable_const)
  have hfn_norm_le : ∀ n z, ‖fn n z‖ ≤ ‖g z‖ := fun n z ↦ by
    by_cases hz : ‖g z‖ ≤ (n : ℝ) <;> simp [fn, hz]
  have htend : ∀ ζ : ℤ, Tendsto (fun n ↦ fourierCoeff (fn n) ζ) atTop (𝓝 (fourierCoeff f ζ)) := by
    intro ζ
    rw [congrFun (fourierCoeff_congr_ae hgae) ζ]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖g z‖)
      (fun n ↦ (fourier (-ζ)).continuous.aestronglyMeasurable.smul (hfn_sm n).aestronglyMeasurable)
      (hgp.integrable (ENNReal.HolderConjugate.one_le p q)).norm
      (fun n ↦ ae_of_all _ fun z ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]; exact hfn_norm_le n z)
      (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' <|
        (Filter.eventually_ge_atTop (Nat.ceil ‖g z‖)).mono fun n hn ↦ by
          have hle : ‖g z‖ ≤ (n : ℝ) := (Nat.le_ceil ‖g z‖).trans (Nat.cast_le.mpr hn)
          simp [fn, hle])
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := (Measure.count : Measure ℤ)) (p := q)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (fourierCoeff f) (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ htend)).trans (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))
  have hfn_L2 : MemLp (fn n) 2 haarAddCircle :=
    (memLp_top_of_bound (hfn_sm n).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun z ↦ by
      by_cases hz : ‖g z‖ ≤ (n : ℝ) <;> simp [fn, hz])).mono_exponent le_top
  have hfn_Lp : MemLp (fn n) p haarAddCircle :=
    hgp.norm.mono' (hfn_sm n).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hfn_norm_le n z)
  exact (hL2 (fn n) hfn_L2 hfn_Lp).trans
    ((eLpNorm_mono (hfn_sm n).aestronglyMeasurable (hfn_norm_le n)).trans_eq
      (eLpNorm_congr_ae hgae.symm))

private theorem tsum_nat_rpow_neg_gt_le {p : ℝ} (hp1 : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, if N < k then ENNReal.ofReal ((k : ℝ) ^ (-p)) else 0) ≤
      ENNReal.ofReal ((N : ℝ) ^ (1 - p) / (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ m : ℕ, ENNReal.ofReal (((N + m + 1 : ℕ) : ℝ) ^ (-p)) ≤
      ∫⁻ t : ℝ in Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ),
        ENNReal.ofReal (t ^ (-p)) ∂volume := fun m ↦ by
    have hvol : volume (Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) = 1 := by
      rw [Real.volume_Ioc]; push_cast; simp
    calc ENNReal.ofReal (((N + m + 1 : ℕ) : ℝ) ^ (-p))
        = ∫⁻ _ in Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ),
            ENNReal.ofReal (((N + m + 1 : ℕ) : ℝ) ^ (-p)) ∂volume := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos ((Nat.cast_pos.mpr (by omega)).trans ht.1) ht.2
            (neg_nonpos.mpr hp_pos.le))
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
      Set.Ioc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
    have : ((N + i + 1 : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + i + 1 ≤ N + j)
    linarith [hti.2, htj.1]
  have hsum_eq : (∑' k : ℕ, if N < k then ENNReal.ofReal ((k : ℝ) ^ (-p)) else 0) =
      ∑' m : ℕ, ENNReal.ofReal (((N + m + 1 : ℕ) : ℝ) ^ (-p)) := by
    let e : ℕ ≃ {k : ℕ // k ∈ {k : ℕ | N < k}} :=
      ⟨fun m ↦ ⟨N + m + 1, by simp⟩, fun k ↦ k.1 - N - 1,
        fun m ↦ by dsimp only; omega, fun k ↦ by ext; dsimp only; have : N < k.1 := k.2; omega⟩
    rw [← tsum_subtype_eq_of_support_subset (s := {k : ℕ | N < k}) (fun k hk ↦ by
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hk ⊢
      by_contra h; exact hk (by simp [h])), ← Equiv.tsum_eq e]
    exact tsum_congr fun m ↦ by simp [e]
  rw [hsum_eq]
  refine ((tsum_le_tsum hstep).trans <|
    (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj _).symm.trans_le <|
      lintegral_mono_set (Set.iUnion_subset (t := Set.Ioi (N : ℝ)) fun m t ht ↦
        (show (N : ℝ) ≤ ((N + m : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right N m).trans_lt
          ht.1)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
      Real.rpow_nonneg (hN_pos.trans ht).le _),
    integral_Ioi_rpow_of_lt (a := -p) (c := (N : ℝ)) (by linarith) hN_pos]
  exact ENNReal.ofReal_le_ofReal (le_of_eq <| by
    rw [show -p + 1 = 1 - p by ring, show 1 - p = -(p - 1) by ring, div_neg, neg_div, neg_neg])

private theorem cyl3_hy_minkowski {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {g : Cyl3 → ℂ}
    (hg_meas : AEStronglyMeasurable g cyl3Measure) :
    (∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff g ζ) (ENNReal.ofReal p) volume ^ Real.conjExponent p) ^
        (1 / Real.conjExponent p) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-p⁻¹)) * eLpNorm g (ENNReal.ofReal p) cyl3Measure := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set p' := Real.conjExponent p
  have hconjR : Real.HolderConjugate p p' := Real.HolderConjugate.conjExponent hp1
  have hp'_pos : 0 < p' := hconjR.symm.pos
  have hp'_ge2 : 2 ≤ p' := (inv_le_inv₀ hp'_pos zero_lt_two).mp
    (by linarith [hconjR.inv_add_inv_eq_one, inv_anti₀ hp_pos hp2])
  set pE := ENNReal.ofReal p; set p'E := ENNReal.ofReal p'
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp'E0 : p'E ≠ 0 := (ENNReal.ofReal_pos.mpr hp'_pos).ne'
  have hconjE : ENNReal.HolderConjugate pE p'E := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos hp'_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hp'_pos.le),
      hconjR.inv_add_inv_eq_one, ENNReal.ofReal_one]
  rcases eq_or_ne (eLpNorm g pE cyl3Measure) (∞ : ℝ≥0∞) with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos Real.two_pi_pos _)).ne']; exact le_top
  have hvol_cyl : cyl3Measure =
      ENNReal.ofReal (2 * Real.pi) • (volume.prod (haarAddCircle (T := 2 * Real.pi))) := by
    rw [cyl3Measure_def, volume_eq_smul_haarAddCircle, Measure.prod_smul_right]
  have hlint_fin : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ∫⁻ z : AddCircle (2 * Real.pi), ‖g (x, z)‖ₑ ^ p ∂volume ∂volume < (∞ : ℝ≥0∞) := by
    rw [← lintegral_prod _ (hg_meas.eNorm.pow_const p)]
    have h1 : eLpNorm g pE cyl3Measure < (∞ : ℝ≥0∞) := hfin.lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hg_meas,
      ENNReal.toReal_ofReal hp_pos.le, one_div] at h1
    have h2 := ENNReal.rpow_lt_top_of_nonneg hp_pos.le h1.ne
    rw [ENNReal.rpow_inv_rpow hp_pos.ne'] at h2; simpa [cyl3Measure_def] using h2
  have hslice_m : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      AEStronglyMeasurable (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) volume := by
    rw [cyl3Measure_def] at hg_meas
    filter_upwards [Measure.ae_ae_of_ae_prod hg_meas.ae_eq_mk] with x hx
    exact (hg_meas.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr (hx.mono fun _ h ↦ h.symm)
  have hslice_Lp : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      MemLp (fun z : AddCircle (2 * Real.pi) ↦ g (x, z)) pE haarAddCircle := by
    filter_upwards [hslice_m,
      ae_lt_top' (hg_meas.eNorm.pow_const p).lintegral_prod_right' hlint_fin.ne] with x hxm hxf
    refine (memLp_haarAddCircle_iff (T := 2 * Real.pi)).mpr ?_
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hxm,
      ENNReal.toReal_ofReal hp_pos.le, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp_pos.le) hxf.ne
  have hcoeff_m : ∀ ζ : ℤ, AEStronglyMeasurable (cyl3FourierCoeff g ζ) volume := fun ζ ↦
    (((fourier (-ζ)).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).smul ((hvol_cyl ▸ hg_meas).mono_ac
        (Measure.absolutelyContinuous_smul
          (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'))).integral_prod_right'
  have hF_meas : AEMeasurable
      (Function.uncurry fun (ζ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) ↦
        ‖cyl3FourierCoeff g ζ x‖ₑ ^ p)
      ((Measure.count : Measure ℤ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨fun w ↦ ((hcoeff_m w.1).eNorm.pow_const p).mk _ w.2,
      measurable_from_prod_countable_right
        (fun ζ ↦ ((hcoeff_m ζ).eNorm.pow_const p).measurable_mk), ?_⟩
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_all_iff.mpr fun ζ ↦ ((hcoeff_m ζ).eNorm.pow_const p).ae_eq_mk)] with w hw using hw w.1
  have hMink := TauCeti.lintegral_Lp_lintegral_le hF_meas
    ((one_le_div hp_pos).mpr (hp2.trans hp'_ge2))
  rw [lintegral_count] at hMink
  have hLHS_eq : (∑' ζ : ℤ, eLpNorm (cyl3FourierCoeff g ζ) pE volume ^ p') ^ (1 / p') =
      ((∑' ζ : ℤ, (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ‖cyl3FourierCoeff g ζ x‖ₑ ^ p ∂volume) ^ (p' / p)) ^ (1 / (p' / p))) ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, show 1 / (p' / p) * (1 / p) = 1 / p' by field_simp]
    exact congrArg (· ^ (1 / p')) (tsum_congr fun ζ ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top (hcoeff_m ζ),
        ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div])
  rw [hLHS_eq]
  refine (ENNReal.rpow_le_rpow hMink (one_div_nonneg.mpr hp_pos.le)).trans ?_
  have hinner_le : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      (∫⁻ ζ : ℤ, (‖cyl3FourierCoeff g ζ x‖ₑ ^ p) ^ (p' / p) ∂Measure.count) ^ (1 / (p' / p)) ≤
        ENNReal.ofReal (2 * Real.pi) ^ (-1 : ℝ) *
          ∫⁻ z : AddCircle (2 * Real.pi), ‖g (x, z)‖ₑ ^ p ∂volume := by
    filter_upwards [hslice_Lp, hslice_m] with x hxLp hxm
    have hHY_pow := ENNReal.rpow_le_rpow (eLpNorm_fourierCoeff_count_le (p := pE) (q := p'E)
      (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          exact ENNReal.ofReal_le_ofReal hp'_ge2) hxLp) hp_pos.le
    have hxm_haar : AEStronglyMeasurable (fun z : AddCircle (2 * Real.pi) ↦ g (x, z))
        haarAddCircle := hxm.mono_ac (by
      have h := Measure.absolutelyContinuous_smul (μ := haarAddCircle (T := 2 * Real.pi))
        (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      rwa [← volume_eq_smul_haarAddCircle] at h)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'E0 ENNReal.ofReal_ne_top
        (measurable_of_countable _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hxm_haar,
      ENNReal.toReal_ofReal hp'_pos.le, ENNReal.toReal_ofReal hp_pos.le,
      one_div p, one_div p', ENNReal.rpow_inv_rpow hp_pos.ne', ← ENNReal.rpow_mul] at hHY_pow
    simp_rw [show ∀ ζ : ℤ, (‖cyl3FourierCoeff g ζ x‖ₑ ^ p) ^ (p' / p) =
      ‖fourierCoeff (fun z ↦ g (x, z)) ζ‖ₑ ^ p' from fun ζ ↦ by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', cyl3FourierCoeff_def]]
    rw [show (1 / (p' / p)) = p'⁻¹ * p by field_simp]
    refine hHY_pow.trans_eq ?_
    rw [volume_eq_smul_haarAddCircle, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.rpow_neg_one, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top, one_mul]
  have h2pi_ne_top : ENNReal.ofReal (2 * Real.pi) ^ (-1 : ℝ) ≠ (∞ : ℝ≥0∞) := by
    rw [ENNReal.rpow_neg_one]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae hinner_le)
    (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
  rw [lintegral_const_mul' _ _ h2pi_ne_top, ← lintegral_prod _ (hg_meas.eNorm.pow_const p),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le), ← ENNReal.rpow_mul,
    ← cyl3Measure_def, show (-1 : ℝ) * (1 / p) = -p⁻¹ by ring,
    ENNReal.ofReal_rpow_of_pos Real.two_pi_pos,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 ENNReal.ofReal_ne_top hg_meas,
    ENNReal.toReal_ofReal hp_pos.le]

/-- **Mixed-to-isotropic interpolation (`1 < p ≤ 2`)**: there exists `C > 0` depending only on `p`
such that for any `f, df : Cyl3 → ℂ` with `(df)^∧(x, ζ) = (i ζ) f̂(x, ζ)` a.e. in `x`,
`‖f‖_{B_{x₃} Lᵖ} ≤ C (‖f‖_{Lᵖ(Cyl3)}^{1 - 1/p} ‖df‖_{Lᵖ(Cyl3)}^{1/p} + ‖f‖_{Lᵖ(Cyl3)})`. -/
theorem exists_bzLpNorm_le_eLpNorm_cyl3Measure {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f df : Cyl3 → ℂ),
      AEStronglyMeasurable f cyl3Measure → AEStronglyMeasurable df cyl3Measure →
      (∀ ζ : ℤ, ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
        cyl3FourierCoeff df ζ x = (Complex.I * ζ) * cyl3FourierCoeff f ζ x) →
      bzLpNorm (ENNReal.ofReal p) f ≤
        ENNReal.ofReal C *
          (eLpNorm f (ENNReal.ofReal p) cyl3Measure ^ (1 - 1 / p) *
            eLpNorm df (ENNReal.ofReal p) cyl3Measure ^ (1 / p) +
          eLpNorm f (ENNReal.ofReal p) cyl3Measure) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hconjR : Real.HolderConjugate p (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent hp1
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  let c_pi : ℝ := (2 * Real.pi) ^ (-p⁻¹)
  let c_lo : ℝ := (3 : ℝ) ^ (1 / p) * c_pi
  let c_hi : ℝ := (2 / (p - 1)) ^ (1 / p) * c_pi
  let C : ℝ := 2 * max c_lo c_hi + c_lo
  have hc_pi_pos : 0 < c_pi := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hc_lo_pos : 0 < c_lo := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hc_pi_pos
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hc_hi_pos : 0 < c_hi := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hc_pi_pos
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f df hf_meas hdf_meas hderiv ↦ ?_⟩
  set A : ℝ≥0∞ := eLpNorm f pE cyl3Measure; set B : ℝ≥0∞ := eLpNorm df pE cyl3Measure
  have hsplit : ∀ N : ℕ, 1 ≤ N →
      bzLpNorm pE f ≤
        ENNReal.ofReal (c_lo * (N : ℝ) ^ (1 / p)) * A +
          ENNReal.ofReal (c_hi * (N : ℝ) ^ (1 / p - 1)) * B := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let a : ℤ → ℝ≥0∞ := fun ζ ↦ eLpNorm (cyl3FourierCoeff f ζ) pE volume
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    rw [show bzLpNorm pE f = (∑' ζ : ℤ, if ζ ∈ S then a ζ else 0) +
        (∑' ζ : ℤ, if ζ ∉ S then a ζ else 0) by
      rw [bzLpNorm_def, ← tsum_add]
      exact tsum_congr fun ζ ↦ by by_cases hζ : ζ ∈ S <;> simp [a, hζ]]
    refine add_le_add ?_ ?_
    · rw [show (∑' ζ : ℤ, if ζ ∈ S then a ζ else 0) =
          ∫⁻ ζ : ℤ, (if ζ ∈ S then (1 : ℝ≥0∞) else 0) * a ζ ∂Measure.count by
        rw [lintegral_count]; exact tsum_congr fun ζ ↦ by by_cases hζ : ζ ∈ S <;> simp [hζ]]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (Measure.count : Measure ℤ)) hconjR
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable).trans ?_
      rw [lintegral_count, lintegral_count]
      have hcard : (∑' ζ : ℤ, (if ζ ∈ S then (1 : ℝ≥0∞) else 0) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (1 / p) * (N : ℝ) ^ (1 / p)) := by
        have hsum1 : ∑' ζ : ℤ, (if ζ ∈ S then (1 : ℝ≥0∞) else 0) ^ p = (S.card : ℝ≥0∞) := by
          rw [tsum_eq_sum (s := S) (fun ζ hζ ↦ by simp [hζ, ENNReal.zero_rpow_of_pos hp_pos]),
            Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) (fun _ hx ↦ by simp [hx]),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hScard : (S.card : ℝ) ≤ 3 * (N : ℝ) := by
          have hc : S.card = 2 * N + 1 := by simp only [S, Int.card_Icc]; omega
          rw [hc]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN; push_cast; linarith
        rw [hsum1, show (S.card : ℝ≥0∞) = ENNReal.ofReal (S.card : ℝ) by simp,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp_pos.le)]
        exact ENNReal.ofReal_le_ofReal <|
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hScard (one_div_nonneg.mpr hp_pos.le)).trans_eq
            (Real.mul_rpow (by norm_num) hN_pos.le)
      refine (mul_le_mul' hcard (cyl3_hy_minkowski hp1 hp2 hf_meas)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; simp only [c_lo]; ring
    · let b : ℤ → ℝ≥0∞ := fun ζ ↦ eLpNorm (cyl3FourierCoeff df ζ) pE volume
      have hab : ∀ ζ : ℤ, ζ ≠ 0 → a ζ = ENNReal.ofReal (|(ζ : ℝ)|⁻¹) * b ζ := fun ζ hζ ↦ by
        have hb_eq : b ζ = ENNReal.ofReal |(ζ : ℝ)| * a ζ := by
          simp only [b, a]
          rw [eLpNorm_congr_ae (hderiv ζ)]
          change eLpNorm ((Complex.I * (ζ : ℂ)) • cyl3FourierCoeff f ζ) pE volume = _
          rw [eLpNorm_const_smul, ← ofReal_norm, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_intCast]
        rw [hb_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hζ)), ENNReal.ofReal_one, one_mul]
      rw [show (∑' ζ : ℤ, if ζ ∉ S then a ζ else 0) =
          ∫⁻ ζ : ℤ, (if ζ ∉ S then ENNReal.ofReal (|(ζ : ℝ)|⁻¹) else 0) * b ζ ∂Measure.count by
        rw [lintegral_count]
        refine tsum_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ S
        · simp [hζ]
        · exact by simp [hζ, hab ζ (fun h0 ↦ hζ (h0 ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (Measure.count : Measure ℤ)) hconjR
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable).trans ?_
      rw [lintegral_count, lintegral_count]
      have htail : (∑' ζ : ℤ, (if ζ ∉ S then ENNReal.ofReal (|(ζ : ℝ)|⁻¹) else 0) ^ p) ^ (1 / p) ≤
          ENNReal.ofReal ((2 / (p - 1)) ^ (1 / p) * (N : ℝ) ^ (1 / p - 1)) := by
        let gZ : ℤ → ℝ≥0∞ := fun ζ ↦ if ζ ∉ S then ENNReal.ofReal (|(ζ : ℝ)| ^ (-p)) else 0
        have hsplitZ : (∑' ζ : ℤ, (if ζ ∉ S then ENNReal.ofReal (|(ζ : ℝ)|⁻¹) else 0) ^ p) ≤
            2 * ∑' k : ℕ, if N < k then ENNReal.ofReal ((k : ℝ) ^ (-p)) else 0 := by
          simp_rw [show ∀ ζ : ℤ, (if ζ ∉ S then ENNReal.ofReal (|(ζ : ℝ)|⁻¹) else 0) ^ p = gZ ζ
            from fun ζ ↦ by
              by_cases hζ : ζ ∈ S
              · simp [gZ, hζ, ENNReal.zero_rpow_of_pos hp_pos]
              · simp only [gZ, hζ, not_false_eq_true, ↓reduceIte]
                rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (abs_nonneg _)) hp_pos.le,
                  Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]]
          have hpos_eq : (∑' ζ : ℤ, if 0 ≤ ζ then gZ ζ else 0) = ∑' k : ℕ, gZ (k : ℤ) := by
            rw [← tsum_subtype_eq_of_support_subset (s := Set.range ((↑) : ℕ → ℤ)) (fun ζ hζ ↦ by
              simp only [Function.mem_support, ne_eq] at hζ
              by_cases h0 : 0 ≤ ζ
              · exact ⟨ζ.toNat, Int.toNat_of_nonneg h0⟩
              · exact False.elim (hζ (by simp [h0]))),
              ← Equiv.tsum_eq (Equiv.ofInjective ((↑) : ℕ → ℤ) Int.ofNat_injective)]
            exact tsum_congr fun k ↦ by simp
          have hneg_eq : (∑' ζ : ℤ, if ζ < 0 then gZ ζ else 0) =
              ∑' ζ : ℤ, if 0 < ζ then gZ ζ else 0 := by
            rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
            exact tsum_congr fun ζ ↦ by
              have hsym : (-ζ ∈ S) ↔ (ζ ∈ S) := by simp only [S, Finset.mem_Icc]; omega
              by_cases h0 : 0 < ζ
              · by_cases hS : ζ ∈ S <;> simp [gZ, h0, hS, hsym.mpr, mt hsym.mp]
              · simp [h0]
          have h1 : (∑' k : ℕ, gZ (k : ℤ)) ≤
              ∑' k : ℕ, if N < k then ENNReal.ofReal ((k : ℝ) ^ (-p)) else 0 :=
            tsum_le_tsum fun k ↦ by
              by_cases hk : N < k
              · simp [gZ, hk, show (k : ℤ) ∉ S by simp only [S, Finset.mem_Icc]; omega,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
              · simp [gZ, hk, show (k : ℤ) ∈ S by simp only [S, Finset.mem_Icc]; omega]
          rw [show ∑' ζ : ℤ, gZ ζ = (∑' ζ : ℤ, if 0 ≤ ζ then gZ ζ else 0) +
              (∑' ζ : ℤ, if ζ < 0 then gZ ζ else 0) by
            rw [← tsum_add]; exact tsum_congr fun ζ ↦ by
              by_cases h0 : 0 ≤ ζ
              · simp [h0, not_lt.mpr h0]
              · simp [h0, lt_of_not_ge h0], hneg_eq, two_mul]
          exact add_le_add (hpos_eq ▸ h1)
            ((tsum_le_tsum fun ζ ↦ by by_cases h0 : 0 < ζ <;> simp [h0, le_of_lt]).trans
              (hpos_eq ▸ h1))
        refine (ENNReal.rpow_le_rpow (hsplitZ.trans (mul_le_mul_right
          (tsum_nat_rpow_neg_gt_le hp1 hN) 2)) (one_div_nonneg.mpr hp_pos.le)).trans ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp_pos.le)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [show (2 : ℝ) * ((N : ℝ) ^ (1 - p) / (p - 1)) = (2 / (p - 1)) * (N : ℝ) ^ (1 - p) by
          ring, Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
          ← Real.rpow_mul hN_pos.le]
        congr 2; field_simp
      refine (mul_le_mul' htail (cyl3_hy_minkowski hp1 hp2 hdf_meas)).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; simp only [c_hi]; ring
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hA0' : eLpNorm f pE (ENNReal.ofReal (2 * Real.pi) •
        volume.prod (haarAddCircle (T := 2 * Real.pi))) = 0 := by
      rwa [← Measure.prod_smul_right, ← volume_eq_smul_haarAddCircle, ← cyl3Measure_def]
    have hf0' : f =ᵐ[volume.prod (haarAddCircle (T := 2 * Real.pi))] 0 :=
      (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne').ae_eq
        ((eLpNorm_eq_zero_iff hpE0).mp hA0')
    have hA_zero : bzLpNorm pE f = 0 := tsum_eq_zero_iff.mpr fun ζ ↦ by
      have hfc0 : cyl3FourierCoeff f ζ =ᵐ[volume] 0 := by
        filter_upwards [Measure.ae_ae_of_ae_prod hf0'] with x hx
        rw [cyl3FourierCoeff_def, congrFun (fourierCoeff_congr_ae hx) ζ]; simp [fourierCoeff]
      rw [eLpNorm_congr_ae hfc0, eLpNorm_zero]
    rw [hA_zero]; exact zero_le
  rcases eq_or_ne A (∞ : ℝ≥0∞) with hAtop | hAtop
  · rw [hAtop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  rcases eq_or_ne B (∞ : ℝ≥0∞) with hBtop | hBtop
  · rw [hBtop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos),
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne',
      top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  set aR := A.toReal; set bR := B.toReal
  have haR_pos : 0 < aR := ENNReal.toReal_pos hA0 hAtop
  have hbR_nonneg : 0 ≤ bR := ENNReal.toReal_nonneg
  have hA_eq : A = ENNReal.ofReal aR := (ENNReal.ofReal_toReal hAtop).symm
  have hB_eq : B = ENNReal.ofReal bR := (ENNReal.ofReal_toReal hBtop).symm
  have h1p_nonneg : 0 ≤ 1 - 1 / p := by linarith [(div_le_one hp_pos).mpr hp1.le]
  have hRHS_eq : ENNReal.ofReal C * (A ^ (1 - 1 / p) * B ^ (1 / p) + A) =
      ENNReal.ofReal (C * (aR ^ (1 - 1 / p) * bR ^ (1 / p) + aR)) := by
    rw [hA_eq, hB_eq, ENNReal.ofReal_rpow_of_pos haR_pos,
      ENNReal.ofReal_rpow_of_nonneg hbR_nonneg (one_div_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg haR_pos.le _),
      ← ENNReal.ofReal_add (by positivity) haR_pos.le, ← ENNReal.ofReal_mul hC_pos.le]
  by_cases hratio : bR ≤ aR
  · refine (hsplit 1 le_rfl).trans ?_
    rw [hRHS_eq, hA_eq, hB_eq]; simp only [Nat.cast_one, Real.one_rpow, mul_one]
    rw [← ENNReal.ofReal_mul hc_lo_pos.le, ← ENNReal.ofReal_mul hc_hi_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : c_lo + c_hi ≤ C := by
      simp only [C]; linarith [le_max_left c_lo c_hi, le_max_right c_lo c_hi]
    have : 0 ≤ aR ^ (1 - 1 / p) * bR ^ (1 / p) := by positivity
    nlinarith
  · push Not at hratio
    set r : ℝ := bR / aR; set N : ℕ := Nat.floor r
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr
      (Nat.floor_pos.mpr ((one_lt_div haR_pos).mpr hratio).le).ne'
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    refine (hsplit N hN1).trans ?_
    rw [hRHS_eq, hA_eq, hB_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hterm1 : (N : ℝ) ^ (1 / p) * aR ≤ aR ^ (1 - 1 / p) * bR ^ (1 / p) :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hN_pos.le (Nat.floor_le (by positivity))
        (one_div_nonneg.mpr hp_pos.le)) haR_pos.le).trans_eq (by
        rw [show r = bR / aR from rfl, Real.div_rpow hbR_nonneg haR_pos.le,
          Real.rpow_sub haR_pos, Real.rpow_one]; ring)
    have hterm2 : (N : ℝ) ^ (1 / p - 1) * bR ≤ 2 * (aR ^ (1 - 1 / p) * bR ^ (1 / p)) := by
      have hr_pos : 0 < r := div_pos (haR_pos.trans hratio) haR_pos
      have hN_ge : r / 2 ≤ (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have h2 : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
        linarith
      have hN_pow : (N : ℝ) ^ (1 / p - 1) ≤ (r / 2) ^ (1 / p - 1) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hr_pos) hN_ge (by linarith)
      have h2pow : (2 : ℝ) ^ (1 - 1 / p) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [one_div_nonneg.mpr hp_pos.le])).trans_eq (Real.rpow_one 2)
      have hrf : (r / 2) ^ (1 / p - 1) * bR =
          (2 : ℝ) ^ (1 - 1 / p) * (aR ^ (1 - 1 / p) * bR ^ (1 / p)) := by
        rw [Real.div_rpow (by positivity) zero_le_two,
          show r ^ (1 / p - 1) = (bR / aR) ^ (1 / p - 1) from rfl,
          Real.div_rpow hbR_nonneg haR_pos.le, div_eq_mul_inv, div_eq_mul_inv,
          show ((2 : ℝ) ^ (1 / p - 1))⁻¹ = (2 : ℝ) ^ (1 - 1 / p) by
            rw [← Real.rpow_neg zero_le_two]; congr 1; ring,
          show (aR ^ (1 / p - 1))⁻¹ = aR ^ (1 - 1 / p) by
            rw [← Real.rpow_neg haR_pos.le]; congr 1; ring]
        have hb_mul : bR ^ (1 / p - 1) * bR = bR ^ (1 / p) := by
          nth_rw 2 [← Real.rpow_one bR]
          rw [← Real.rpow_add (haR_pos.trans hratio)]; congr 1; ring
        calc bR ^ (1 / p - 1) * aR ^ (1 - 1 / p) * 2 ^ (1 - 1 / p) * bR
            = 2 ^ (1 - 1 / p) * (aR ^ (1 - 1 / p) * (bR ^ (1 / p - 1) * bR)) := by ring
          _ = _ := by rw [hb_mul]
      exact (mul_le_mul_of_nonneg_right hN_pow hbR_nonneg).trans
        (hrf.trans_le (mul_le_mul_of_nonneg_right h2pow (by positivity)))
    have : c_lo + 2 * c_hi ≤ C := by simp only [C]; linarith [le_max_right c_lo c_hi]
    have : 0 ≤ aR ^ (1 - 1 / p) * bR ^ (1 / p) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hterm1 hc_lo_pos.le,
      mul_le_mul_of_nonneg_left hterm2 hc_hi_pos.le]

/-! ### Section 4: Morrey Embedding `B_{x₃} L^q_{x̃} ↪ M^{3q/2}_q(ℝ² × 𝕋)` -/

/-- **Morrey embedding for mixed Fourier–Lebesgue spaces**: for `1 ≤ q`, there exists `C > 0`
such that `‖f‖_{M^{3q/2}_q(Cyl3)} ≤ C ‖f‖_{B_{x₃} L^q}` whenever horizontal slices satisfy
`‖f(·, z)‖_{L^q(ℝ²)} ≤ ‖f‖_{B_{x₃} L^q}` a.e. -/
theorem exists_cyl3MorreyNorm_le_bzLpNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Cyl3 → F,
      AEStronglyMeasurable f cyl3Measure →
      (∀ᵐ z : AddCircle (2 * Real.pi) ∂volume,
        eLpNorm (fun x ↦ f (x, z)) (ENNReal.ofReal q) volume ≤ bzLpNorm (ENNReal.ofReal q) f) →
      cyl3MorreyNorm (3 * q / 2) q f ≤ ENNReal.ofReal C * bzLpNorm (ENNReal.ofReal q) f := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let C : ℝ := (2 * Real.sqrt 2 / Real.pi) ^ (1 / (3 * q)) * (2 : ℝ) ^ (1 / q)
  refine ⟨C, by positivity, fun f hf_meas hslice ↦ ?_⟩
  rw [cyl3MorreyNorm_le_iff]; intro y l hl
  rw [show 1 / (3 * q / 2) - 1 / q = -(1 / (3 * q)) by field_simp; ring]
  have hqE0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hsub : cyl3Ball y l ⊆ Set.univ ×ˢ Metric.ball y.2 l := fun w hw ↦
    ⟨trivial, by rw [Metric.mem_ball, dist_comm]; exact (dist_snd_le_cyl3Dist y w).trans_lt hw⟩
  have hloc : eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l)) ≤
      ENNReal.ofReal (min (2 * Real.pi) (2 * l)) ^ (1 / q) * bzLpNorm (ENNReal.ofReal q) f := by
    refine (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE0 ENNReal.ofReal_ne_top hf_meas.restrict,
      ENNReal.toReal_ofReal hq_pos.le, cyl3Measure_def, ← Measure.prod_restrict,
      Measure.restrict_univ, lintegral_prod_symm _
        ((hf_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).eNorm.pow_const
          q)]
    have hbd : ∫⁻ z : AddCircle (2 * Real.pi) in Metric.ball y.2 l,
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖f (x, z)‖ₑ ^ q ∂volume ∂volume ≤
        ENNReal.ofReal (min (2 * Real.pi) (2 * l)) * bzLpNorm (ENNReal.ofReal q) f ^ q := by
      refine (lintegral_mono_ae (ae_restrict_of_ae ?_)).trans_eq (by
        rw [setLIntegral_const, ← measure_congr AddCircle.closedBall_ae_eq_ball,
          AddCircle.volume_closedBall, mul_comm])
      filter_upwards [aestronglyMeasurable_slice_left hf_meas, hslice] with z hzm hz
      have hz' := ENNReal.rpow_le_rpow hz hq_pos.le
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE0 ENNReal.ofReal_ne_top hzm,
        ENNReal.toReal_ofReal hq_pos.le, one_div, ENNReal.rpow_inv_rpow hq_pos.ne'] at hz'
    refine (ENNReal.rpow_le_rpow hbd (one_div_nonneg.mpr hq_pos.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
      one_div, ENNReal.rpow_rpow_inv hq_pos.ne']
  have hgeom : cyl3Measure (cyl3Ball y l) ^ (-(1 / (3 * q))) *
      ENNReal.ofReal (min (2 * Real.pi) (2 * l)) ^ (1 / q) ≤ ENNReal.ofReal C := by
    have hpow_le : cyl3Measure (cyl3Ball y l) ^ (-(1 / (3 * q))) ≤
        (ENNReal.ofReal (Real.pi * (l ^ 2 / 2)) *
          ENNReal.ofReal (min (2 * Real.pi) (Real.sqrt 2 * l))) ^ (-(1 / (3 * q))) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (le_cyl3Measure_cyl3Ball hl.le y)
        (by positivity))
    set A : ℝ := Real.pi * (l ^ 2 / 2) * min (2 * Real.pi) (Real.sqrt 2 * l)
    set B : ℝ := min (2 * Real.pi) (2 * l)
    have hA_pos : 0 < A := mul_pos (by positivity) (lt_min Real.two_pi_pos (by positivity))
    have hB_pos : 0 < B := lt_min Real.two_pi_pos (by positivity)
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hAB_real : A ^ (-(1 / (3 * q))) * B ^ (1 / q) ≤ C := by
      have hB_le_2m : B ≤ 2 * min (2 * Real.pi) (Real.sqrt 2 * l) := by
        rcases le_total (2 * Real.pi) (Real.sqrt 2 * l) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith [Real.two_pi_pos])
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by nlinarith)
      have hB3 : B ^ 3 ≤ (2 * Real.sqrt 2 / Real.pi) * (2 ^ 3) * A := by
        have h3 : B ^ 3 ≤ (2 * l) ^ 2 * (2 * min (2 * Real.pi) (Real.sqrt 2 * l)) := by
          rw [show B ^ 3 = B ^ 2 * B by ring]
          exact mul_le_mul (pow_le_pow_left₀ hB_pos.le (min_le_right _ _) 2) hB_le_2m
            hB_pos.le (by positivity)
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have heq : (2 * Real.sqrt 2 / Real.pi) * 2 ^ 3 * A =
            (8 * Real.sqrt 2) * (l ^ 2 * min (2 * Real.pi) (Real.sqrt 2 * l)) := by
          simp only [A]; field_simp; ring
        have hm_nn : 0 ≤ l ^ 2 * min (2 * Real.pi) (Real.sqrt 2 * l) :=
          mul_nonneg (sq_nonneg l) (le_min Real.two_pi_pos.le (by positivity))
        linarith [h3, heq, mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 8 * Real.sqrt 2 by linarith)
          hm_nn]
      rw [show B ^ (1 / q) = (B ^ (3 : ℕ)) ^ (1 / (3 * q)) by
        rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB_pos.le]; congr 1; push_cast; field_simp,
        Real.rpow_neg hA_pos.le, inv_mul_eq_div,
        ← Real.div_rpow (pow_nonneg hB_pos.le 3) hA_pos.le]
      refine (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hA_pos).mpr hB3)
        (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul zero_le_two]
      simp only [C]; congr 2; push_cast; field_simp
    calc cyl3Measure (cyl3Ball y l) ^ (-(1 / (3 * q))) * ENNReal.ofReal B ^ (1 / q)
        ≤ ENNReal.ofReal A ^ (-(1 / (3 * q))) * ENNReal.ofReal B ^ (1 / q) := by
          rw [show ENNReal.ofReal A = ENNReal.ofReal (Real.pi * (l ^ 2 / 2)) *
            ENNReal.ofReal (min (2 * Real.pi) (Real.sqrt 2 * l)) from
            ENNReal.ofReal_mul (by positivity)]; gcongr
      _ = ENNReal.ofReal (A ^ (-(1 / (3 * q))) * B ^ (1 / q)) := by
          rw [ENNReal.ofReal_rpow_of_pos hA_pos, ENNReal.ofReal_rpow_of_pos hB_pos,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hAB_real
  calc cyl3Measure (cyl3Ball y l) ^ (-(1 / (3 * q))) *
          eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l))
      ≤ (cyl3Measure (cyl3Ball y l) ^ (-(1 / (3 * q))) *
          ENNReal.ofReal (min (2 * Real.pi) (2 * l)) ^ (1 / q)) *
          bzLpNorm (ENNReal.ofReal q) f := by rw [mul_assoc]; gcongr
    _ ≤ ENNReal.ofReal C * bzLpNorm (ENNReal.ofReal q) f := by gcongr

/-! ### Section 5: Uniform-in-`ζ` Riesz Transforms and Biot–Savart Estimates -/

/-- The 3D frequency vector `(ξ₁, ξ₂, ζ) ∈ ℝ³` attached to horizontal frequency
`ξ ∈ ℝ²` and vertical Fourier mode `ζ ∈ ℤ`. -/
def cyl3Freq3 (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ξ 0, ξ 1, (ζ : ℝ)]

theorem cyl3Freq3_norm_sq (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖cyl3Freq3 ζ ξ‖ ^ 2 = ‖ξ‖ ^ 2 + (ζ : ℝ) ^ 2 := by
  simp [cyl3Freq3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]

theorem norm_le_norm_cyl3Freq3 (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖ξ‖ ≤ ‖cyl3Freq3 ζ ξ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [cyl3Freq3_norm_sq]; linarith [sq_nonneg (ζ : ℝ)])

/-- The frequency-mode 2D Riesz multiplier symbol on `ℝ²` at vertical mode `ζ ∈ ℤ`:
`m_{i,j,ζ}(ξ) = -(ξ_3D)_i (ξ_3D)_j / (‖ξ‖² + ζ²)`. -/
def cyl3RieszSymbol (i j : Fin 3) (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -(((cyl3Freq3 ζ ξ i * cyl3Freq3 ζ ξ j) / (‖ξ‖ ^ 2 + (ζ : ℝ) ^ 2) : ℝ) : ℂ)

theorem cyl3RieszSymbol_def (i j : Fin 3) (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    cyl3RieszSymbol i j ζ ξ =
      -(((cyl3Freq3 ζ ξ i * cyl3Freq3 ζ ξ j) / (‖ξ‖ ^ 2 + (ζ : ℝ) ^ 2) : ℝ) : ℂ) := rfl

private def cyl3RieszSymbol3D (i j : Fin 3) (η : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -((η i * η j / ‖η‖ ^ 2 : ℝ) : ℂ)

private theorem cyl3RieszSymbol_eq_comp (i j : Fin 3) (ζ : ℤ) :
    cyl3RieszSymbol i j ζ = fun ξ ↦ cyl3RieszSymbol3D i j (cyl3Freq3 ζ ξ) :=
  funext fun ξ ↦ by simp only [cyl3RieszSymbol, cyl3RieszSymbol3D, cyl3Freq3_norm_sq]

theorem norm_cyl3RieszSymbol_le (i j : Fin 3) (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖cyl3RieszSymbol i j ζ ξ‖ ≤ 1 := by
  rw [cyl3RieszSymbol_eq_comp]
  simp only [cyl3RieszSymbol3D, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  set η := cyl3Freq3 ζ ξ
  rcases eq_or_ne η 0 with h0 | h0
  · simp [h0]
  · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖η‖), div_le_one (by positivity)]
    have hi : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
    have hj : |η j| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η j
    nlinarith [abs_nonneg (η i), abs_nonneg (η j)]

private def horizEmbed : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.mk
    { toFun := fun ξ ↦ WithLp.toLp 2 ![ξ 0, ξ 1, 0]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }
    (fun ξ ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs])

private theorem cyl3Freq3_eq_horizEmbed_add (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    cyl3Freq3 ζ ξ = horizEmbed ξ + WithLp.toLp 2 ![0, 0, (ζ : ℝ)] := by
  ext k; fin_cases k <;> simp [cyl3Freq3, horizEmbed]

theorem measurable_cyl3RieszSymbol (i j : Fin 3) (ζ : ℤ) :
    Measurable (cyl3RieszSymbol i j ζ) := by
  rw [cyl3RieszSymbol_eq_comp]
  have h1 : Measurable (cyl3Freq3 ζ) := by
    rw [show cyl3Freq3 ζ = fun ξ ↦ horizEmbed ξ + WithLp.toLp 2 ![0, 0, (ζ : ℝ)] from
      funext (cyl3Freq3_eq_horizEmbed_add ζ)]
    exact (horizEmbed.continuous.add continuous_const).measurable
  exact (show Measurable (cyl3RieszSymbol3D i j) by unfold cyl3RieszSymbol3D; fun_prop).comp h1

theorem memLp_cyl3RieszSymbol (i j : Fin 3) (ζ : ℤ) :
    MemLp (cyl3RieszSymbol i j ζ) (∞ : ℝ≥0∞) volume :=
  memLp_top_of_bound (measurable_cyl3RieszSymbol i j ζ).aestronglyMeasurable 1
    (.of_forall (norm_cyl3RieszSymbol_le i j ζ))

/-- The frequency-mode Riesz symbol as an element of `L^∞(ℝ²)`. -/
def cyl3RieszSymbolLp (i j : Fin 3) (ζ : ℤ) :
    Lp ℂ (∞ : ℝ≥0∞) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_cyl3RieszSymbol i j ζ).toLp _

/-- The 2D Fourier multiplier operator on `L²(ℝ², F)` at vertical mode `ζ` with symbol
`cyl3RieszSymbol i j ζ`. -/
def cyl3RieszModeCLM (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i j : Fin 3) (ζ : ℤ) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Lp.fourierMultiplierCLM F (cyl3RieszSymbolLp i j ζ)

private theorem contDiffOn_cyl3RieszSymbol3D (i j : Fin 3) :
    ContDiffOn ℝ ∞ (cyl3RieszSymbol3D i j) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn <|
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).contDiffOn).div
      (contDiff_norm_sq ℝ).contDiffOn fun _ hη ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hη)).neg

theorem contDiffOn_cyl3RieszSymbol (i j : Fin 3) (ζ : ℤ) :
    ContDiffOn ℝ ∞ (cyl3RieszSymbol i j ζ) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [cyl3RieszSymbol_eq_comp]
  have haff : ContDiff ℝ ∞ (cyl3Freq3 ζ) := by
    rw [show cyl3Freq3 ζ = fun ξ ↦ horizEmbed ξ + WithLp.toLp 2 ![0, 0, (ζ : ℝ)] from
      funext (cyl3Freq3_eq_horizEmbed_add ζ)]
    exact horizEmbed.toContinuousLinearMap.contDiff.add contDiff_const
  refine (contDiffOn_cyl3RieszSymbol3D i j).comp haff.contDiffOn fun ξ hξ h0 ↦
    hξ (norm_eq_zero.mp (le_antisymm
      ((norm_le_norm_cyl3Freq3 ζ ξ).trans (by rw [Set.mem_singleton_iff.mp h0, norm_zero]))
      (norm_nonneg _)))

/-- **Uniform-in-`ζ` Mikhlin–Hörmander symbol estimate**: there exists `A : ℝ≥0` independent of `ζ`
such that `‖D^k (cyl3RieszSymbol i j ζ) ξ‖ ≤ A / ‖ξ‖^k` for all `k ≤ 2` and `ξ ≠ 0`. -/
theorem exists_norm_iteratedFDeriv_cyl3RieszSymbol_le (i j : Fin 3) :
    ∃ A : ℝ≥0, ∀ (ζ : ℤ) (k : ℕ), k ≤ 2 → ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k (cyl3RieszSymbol i j ζ) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  have hhom : ∀ t : ℝ, 0 < t → ∀ η : EuclideanSpace ℝ (Fin 3),
      cyl3RieszSymbol3D i j (t • η) = cyl3RieszSymbol3D i j η := fun t ht η ↦ by
    simp only [cyl3RieszSymbol3D, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht.le]
    congr 2
    rw [show t * η i * (t * η j) / (t * ‖η‖) ^ 2 = (t ^ 2 * (η i * η j)) / (t ^ 2 * ‖η‖ ^ 2) by
      ring, mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
  obtain ⟨A, hA⟩ := TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := 2)
    ((contDiffOn_cyl3RieszSymbol3D i j).of_le (by simp)) hhom
  refine ⟨A, fun ζ k hk ξ hξ ↦ ?_⟩
  let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (ζ : ℝ)]
  let g : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ cyl3RieszSymbol3D i j (w + e₃)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {w | w + e₃ ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have hU_pre : IsOpen (horizEmbed.toContinuousLinearMap ⁻¹' U) :=
    hU_open.preimage horizEmbed.continuous
  have hη0 : cyl3Freq3 ζ ξ ≠ 0 := fun h0 ↦
    hξ (norm_eq_zero.mp (le_antisymm ((norm_le_norm_cyl3Freq3 ζ ξ).trans (by simp [h0]))
      (norm_nonneg _)))
  have hmem : horizEmbed.toContinuousLinearMap ξ ∈ U := by
    change horizEmbed ξ + e₃ ≠ 0; rwa [← cyl3Freq3_eq_horizEmbed_add]
  have hD_within := horizEmbed.toContinuousLinearMap.iteratedFDerivWithin_comp_right
    (((contDiffOn_cyl3RieszSymbol3D i j).of_le (by simp)).comp
      (contDiff_id.add contDiff_const).contDiffOn fun _ hw ↦ hw)
    hU_open.uniqueDiffOn hU_pre.uniqueDiffOn hmem (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hU_pre hmem,
    iteratedFDerivWithin_of_isOpen k hU_open hmem] at hD_within
  change iteratedFDeriv ℝ k (g ∘ horizEmbed.toContinuousLinearMap) ξ =
    (iteratedFDeriv ℝ k g (horizEmbed.toContinuousLinearMap ξ)).compContinuousLinearMap
      (fun _ ↦ horizEmbed.toContinuousLinearMap) at hD_within
  rw [show cyl3RieszSymbol i j ζ = g ∘ horizEmbed.toContinuousLinearMap by
    rw [cyl3RieszSymbol_eq_comp]; ext w; simp [g, cyl3Freq3_eq_horizEmbed_add, e₃], hD_within]
  have hnorm_le :
      ‖(iteratedFDeriv ℝ k g (horizEmbed.toContinuousLinearMap ξ)).compContinuousLinearMap
        (fun _ ↦ horizEmbed.toContinuousLinearMap)‖ ≤
      ‖iteratedFDeriv ℝ k (cyl3RieszSymbol3D i j) (cyl3Freq3 ζ ξ)‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _ : Fin k, ‖horizEmbed.toContinuousLinearMap‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [horizEmbed.norm_map])
    change ‖iteratedFDeriv ℝ k (fun w ↦ cyl3RieszSymbol3D i j (w + e₃)) (horizEmbed ξ)‖ * _ ≤ _
    rw [iteratedFDeriv_comp_add_right, ← cyl3Freq3_eq_horizEmbed_add]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  exact hnorm_le.trans ((hA k hk (cyl3Freq3 ζ ξ) hη0).trans <|
    div_le_div_of_nonneg_left A.2 (pow_pos (norm_pos_iff.mpr hξ) k)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_cyl3Freq3 ζ ξ) k))

/-- **Uniform-in-`ζ` `Lᵖ(ℝ²)` boundedness** of the 3D Riesz frequency-mode multiplier
(`1 < p < ∞`), via Mikhlin–Hörmander. -/
theorem exists_eLpNorm_cyl3RieszModeCLM_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i j : Fin 3) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ζ : ℤ) (g : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      eLpNorm (cyl3RieszModeCLM F i j ζ g) p volume ≤ C * eLpNorm g p volume := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) < 2 * 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
    (V := EuclideanSpace ℝ (Fin 2)) (F := F) hdim hp hp_top
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_cyl3RieszSymbol_le i j
  refine ⟨C₀ * A + 1, by positivity, fun ζ g ↦ ?_⟩
  refine (hC₀ (contDiffOn_cyl3RieszSymbol i j ζ) (hA ζ) (cyl3RieszSymbolLp i j ζ)
    (memLp_cyl3RieszSymbol i j ζ).coeFn_toLp g).trans ?_
  gcongr; exact_mod_cast le_self_add

/-- **Boundedness of 3D Riesz transforms on `B_{x₃} Lᵖ`** (`1 < p < ∞`):
`‖g‖_{B_{x₃} Lᵖ} ≤ C ‖f‖_{B_{x₃} Lᵖ}` when `ĝ_ζ = R_{i,j,ζ}(f̂_ζ)` modewise. -/
theorem exists_bzLpNorm_cyl3Riesz_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i j : Fin 3) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (f g : Cyl3 → F)
      (hf2 : ∀ ζ : ℤ, MemLp (cyl3FourierCoeff f ζ) 2 volume),
      (∀ ζ : ℤ, cyl3FourierCoeff g ζ =ᵐ[volume] cyl3RieszModeCLM F i j ζ ((hf2 ζ).toLp _)) →
      bzLpNorm p g ≤ C * bzLpNorm p f := by
  obtain ⟨C, hCpos, hC⟩ := exists_eLpNorm_cyl3RieszModeCLM_le (F := F) i j hp hp_top
  refine ⟨C, hCpos, fun f g hf2 hmode ↦ ?_⟩
  rw [bzLpNorm_def, bzLpNorm_def, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun ζ ↦ by
    rw [eLpNorm_congr_ae (hmode ζ)]
    exact (hC ζ ((hf2 ζ).toLp _)).trans_eq (by rw [eLpNorm_congr_ae (hf2 ζ).coeFn_toLp])

/-- Modewise extension of the 3D Riesz operator to `Lᵖ(ℝ², F)` (`1 < p < ∞`) via
`strongTypeExtension`. -/
def cyl3RieszModeLpCLM (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i j : Fin 3) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (ζ : ℤ) :
    Lp F p (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp F p (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (cyl3RieszModeCLM F i j ζ).restrictScalars ℝ |>.strongTypeExtension
    (exists_eLpNorm_cyl3RieszModeCLM_le (F := F) i j hp hp_top).choose
    (fun g _ ↦ (exists_eLpNorm_cyl3RieszModeCLM_le (F := F) i j hp hp_top).choose_spec.2 ζ g)
    hp_top

theorem exists_eLpNorm_cyl3RieszModeLpCLM_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (i j : Fin 3) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (ζ : ℤ)
      (g : Lp F p (volume : Measure (EuclideanSpace ℝ (Fin 2)))),
      eLpNorm (cyl3RieszModeLpCLM F i j hp hp_top ζ g) p volume ≤ C * eLpNorm g p volume := by
  let h := exists_eLpNorm_cyl3RieszModeCLM_le (F := F) i j hp hp_top
  refine ⟨h.choose, h.choose_spec.1, fun ζ g ↦ ?_⟩
  have hnorm := ContinuousLinearMap.norm_strongTypeExtension_le
    ((cyl3RieszModeCLM F i j ζ).restrictScalars ℝ) h.choose (fun u _ ↦ h.choose_spec.2 ζ u) hp_top
  have hle : ‖cyl3RieszModeLpCLM F i j hp hp_top ζ g‖ ≤ (h.choose : ℝ) * ‖g‖ :=
    (ContinuousLinearMap.le_opNorm _ g).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg g))
  rw [Lp.norm_def, Lp.norm_def] at hle
  rw [← ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_mul h.choose.2)

/-- **2D Gagliardo–Nirenberg–Sobolev embedding `W^{1, 4/3}(ℝ²) ↪ L^4(ℝ²)`**:
`‖u‖_{L⁴(ℝ²)} ≤ C ‖Du‖_{L^{4/3}(ℝ²)}` for `C¹` functions in `L² ∩ L⁴(ℝ², F)`. -/
theorem exists_eLpNorm_four_le_eLpNorm_fderiv_four_thirds
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin 2) → F,
      ContDiff ℝ 1 u → MemLp u 2 volume → MemLp u (ENNReal.ofReal 4) volume →
      eLpNorm u (ENNReal.ofReal 4) volume ≤
        ENNReal.ofReal C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (4 / 3)) volume := by
  have hconj2 : NNReal.HolderConjugate (finrank ℝ (EuclideanSpace ℝ (Fin 2))) (2 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin, NNReal.holderConjugate_iff]; norm_num
  set C₀ : ℝ≥0 := eLpNormLESNormFDerivOneConst (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2
  have hC₀_pos : 0 < C₀ := TauCeti.eLpNormLESNormFDerivOneConst_pos volume hconj2
  refine ⟨2 * (C₀ : ℝ), by positivity, fun u hu hu2 hu4 ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hv_cd : ContDiff ℝ 1 v := (contDiff_norm_sq ℝ).comp hu
  have hgns := TauCeti.eLpNorm_le_eLpNorm_fderiv_one_of_integrable volume hv_cd
    hu2.norm.integrable_sq hconj2
  have hv2_eq : eLpNorm v (2 : ℝ≥0) volume = eLpNorm u (ENNReal.ofReal 4) volume ^ (2 : ℝ) := by
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 from rfl,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hv_cd.continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
        hu.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num), ← ENNReal.rpow_mul,
      show (1 / (4 : ℝ)) * 2 = 1 / 2 by norm_num]
    exact congrArg (· ^ (1 / (2 : ℝ))) (lintegral_congr fun x ↦ by
      rw [show ‖v x‖ₑ = ‖u x‖ₑ ^ (2 : ℝ) by
        simp only [v, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two],
        ← ENNReal.rpow_mul]; norm_num)
  have hfv_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ v x‖ ≤ 2 * (‖u x‖ * ‖fderiv ℝ u x‖) := fun x ↦ by
    have hd1 : HasFDerivAt (fun y : F ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u x)) (u x) := by
      rw [show ((2 : ℝ) • innerSL ℝ (u x)) = (2 : ℕ) • innerSL ℝ (u x) by rw [two_smul, two_smul],
        ← fderiv_norm_sq_apply]
      exact ((contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero (u x)).hasFDerivAt
    change ‖fderiv ℝ ((fun y : F ↦ ‖y‖ ^ 2) ∘ u) x‖ ≤ _
    rw [(hd1.comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, innerSL_apply_norm]; ring_nf; exact le_rfl
  have hDf_m : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hconj4 : Real.HolderConjugate 4 (4 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hDv_le : eLpNorm (fderiv ℝ v) 1 volume ≤
      2 * (eLpNorm u (ENNReal.ofReal 4) volume *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal (4 / 3)) volume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hv_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    calc ∫⁻ x, ‖fderiv ℝ v x‖ₑ ∂volume
        ≤ ∫⁻ x, ENNReal.ofReal 2 * (‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ) ∂volume :=
          lintegral_mono fun x ↦ by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
            exact ENNReal.ofReal_le_ofReal (hfv_le x)
      _ = 2 * ∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; simp
      _ ≤ 2 * ((∫⁻ x, ‖u x‖ₑ ^ (4 : ℝ) ∂volume) ^ (1 / (4 : ℝ)) *
            (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (4 / 3 : ℝ) ∂volume) ^ (1 / (4 / 3 : ℝ))) := by
          gcongr; exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj4
            hu.continuous.aestronglyMeasurable.eNorm hDf_m.eNorm
      _ = _ := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
              hu.continuous.aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hDf_m,
            ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  set U := eLpNorm u (ENNReal.ofReal 4) volume
  set D := eLpNorm (fderiv ℝ u) (ENNReal.ofReal (4 / 3)) volume
  have hsq : U * U ≤ ENNReal.ofReal (2 * (C₀ : ℝ)) * D * U := by
    rw [← sq, ← ENNReal.rpow_two, ← hv2_eq]
    refine hgns.trans ((mul_le_mul_right hDv_le (C₀ : ℝ≥0∞)).trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal,
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]; ring
  rcases eq_or_ne U 0 with hU0 | hU0
  · rw [hU0]; exact zero_le
  · have h := mul_le_mul_left hsq U⁻¹
    rwa [mul_assoc, ENNReal.mul_inv_cancel hU0 hu4.eLpNorm_ne_top, mul_one,
      mul_assoc, ENNReal.mul_inv_cancel hU0 hu4.eLpNorm_ne_top, mul_one] at h

/-- The 3D frequency-mode Biot–Savart matrix symbol on `ℝ²` at vertical mode `ζ ∈ ℤ`:
`B_ζ(ξ)_{a, b} = i (∑_c ε_{a,c,b} (ξ_3D)_c) / (‖ξ‖² + ζ²)`. -/
def cyl3BiotSavartSymbol (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2)) (a b : Fin 3) : ℂ :=
  let η := cyl3Freq3 ζ ξ
  let d : ℝ := ‖ξ‖ ^ 2 + (ζ : ℝ) ^ 2
  let num : ℝ :=
    match a, b with
    | 0, 1 => -η 2 | 0, 2 => η 1 | 1, 0 => η 2
    | 1, 2 => -η 0 | 2, 0 => -η 1 | 2, 1 => η 0 | _, _ => 0
  Complex.I * ((num / d : ℝ) : ℂ)

/-- Horizontal derivative identity for `cyl3BiotSavartSymbol`: multiplying by
`i (cyl3Freq3 ζ ξ k)` (`k : Fin 2`) produces a signed `cyl3RieszSymbol`. -/
theorem cyl3Freq3_mul_cyl3BiotSavartSymbol (ζ : ℤ) (ξ : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) (a b : Fin 3) :
    (Complex.I * ((cyl3Freq3 ζ ξ k.castSucc : ℝ) : ℂ)) * cyl3BiotSavartSymbol ζ ξ a b =
      match a, b with
      | 0, 1 => -cyl3RieszSymbol k.castSucc 2 ζ ξ | 0, 2 => cyl3RieszSymbol k.castSucc 1 ζ ξ
      | 1, 0 => cyl3RieszSymbol k.castSucc 2 ζ ξ | 1, 2 => -cyl3RieszSymbol k.castSucc 0 ζ ξ
      | 2, 0 => -cyl3RieszSymbol k.castSucc 1 ζ ξ | 2, 1 => cyl3RieszSymbol k.castSucc 0 ζ ξ
      | _, _ => 0 := by
  fin_cases a <;> fin_cases b <;>
    simp only [cyl3BiotSavartSymbol, cyl3RieszSymbol_def, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, zero_div, Complex.ofReal_zero, mul_zero] <;>
    (rw [← mul_assoc, mul_right_comm Complex.I, Complex.I_mul_I]; push_cast; ring)

/-- **Biot–Savart estimate in mixed Fourier–Lebesgue spaces (`B_{x₃} L^{4/3} → B_{x₃} L^4`)**:
`‖v‖_{B_{x₃} L⁴} ≤ C ‖w‖_{B_{x₃} L^{4/3}}` when horizontal partials of `v̂_ζ` are controlled by the
3D Riesz transforms of `ŵ_ζ`. -/
theorem exists_bzLpNorm_four_le_of_fderiv_cyl3Riesz
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    ∃ C : ℝ, 0 < C ∧ ∀ (v w : Cyl3 → F)
      (hw2 : ∀ ζ : ℤ, MemLp (cyl3FourierCoeff w ζ) 2 volume),
      (∀ ζ : ℤ, ContDiff ℝ 1 (cyl3FourierCoeff v ζ) ∧
        MemLp (cyl3FourierCoeff v ζ) 2 volume ∧
        MemLp (cyl3FourierCoeff v ζ) (ENNReal.ofReal 4) volume) →
      (∀ (ζ : ℤ) (k : Fin 2), ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
        ‖fderiv ℝ (cyl3FourierCoeff v ζ) x (EuclideanSpace.single k 1)‖ ≤
          ∑ j : Fin 3, ‖cyl3RieszModeCLM F k.castSucc j ζ ((hw2 ζ).toLp _) x‖) →
      bzLpNorm (ENNReal.ofReal 4) v ≤
        ENNReal.ofReal C * bzLpNorm (ENNReal.ofReal (4 / 3)) w := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ :=
    exists_eLpNorm_four_le_eLpNorm_fderiv_four_thirds (F := F)
  have h43_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  choose C_r hC_r_pos hC_r using fun (k : Fin 2) (j : Fin 3) ↦
    exists_eLpNorm_cyl3RieszModeCLM_le (F := F) k.castSucc j h43_gt1 ENNReal.ofReal_ne_top
  set M : ℝ≥0 := ∑ k : Fin 2, ∑ j : Fin 3, C_r k j
  have hM_pos : (0 : ℝ) < M := by
    exact_mod_cast Finset.sum_pos (fun k _ ↦ Finset.sum_pos (fun j _ ↦ hC_r_pos k j)
      Finset.univ_nonempty) Finset.univ_nonempty
  refine ⟨C_sob * (M : ℝ), mul_pos hC_sob_pos hM_pos, fun v w hw2 hv_reg hderiv ↦ ?_⟩
  rw [bzLpNorm_def, bzLpNorm_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ζ ↦ ?_
  obtain ⟨hcd, hv2, hv4⟩ := hv_reg ζ
  have hDf_le : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      ‖fderiv ℝ (cyl3FourierCoeff v ζ) x‖ ≤
        ∑ k : Fin 2, ∑ j : Fin 3, ‖cyl3RieszModeCLM F k.castSucc j ζ ((hw2 ζ).toLp _) x‖ := by
    filter_upwards [ae_all_iff.mpr (hderiv ζ)] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun u ↦ ?_
    have hu_eq : u = ∑ k : Fin 2, u k • EuclideanSpace.single k (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_two, EuclideanSpace.single]
    rw [Finset.sum_mul]
    calc ‖fderiv ℝ (cyl3FourierCoeff v ζ) x u‖
        = ‖∑ k : Fin 2, fderiv ℝ (cyl3FourierCoeff v ζ) x (u k • EuclideanSpace.single k 1)‖ := by
          conv_lhs => rw [hu_eq, map_sum]
      _ ≤ ∑ k : Fin 2, ‖fderiv ℝ (cyl3FourierCoeff v ζ) x (u k • EuclideanSpace.single k 1)‖ :=
          norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            have huk : |u k| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u k
            exact (mul_le_mul_of_nonneg_right huk (norm_nonneg _)).trans
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hx k) (norm_nonneg _))
  have hDf_eLp : eLpNorm (fderiv ℝ (cyl3FourierCoeff v ζ)) (ENNReal.ofReal (4 / 3)) volume ≤
      (M : ℝ≥0∞) * eLpNorm (cyl3FourierCoeff w ζ) (ENNReal.ofReal (4 / 3)) volume := by
    refine (eLpNorm_le_tsum_eLpNorm (ι := Fin 2 × Fin 3) h43_gt1.le
      (hcd.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (fun p ↦ Lp.aestronglyMeasurable (cyl3RieszModeCLM F p.1.castSucc p.2 ζ ((hw2 ζ).toLp _)))
      (hDf_le.mono fun x hx ↦ ?_)).trans ?_
    · rw [tsum_fintype, Fintype.sum_prod_type, ← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact Finset.sum_congr rfl fun j _ ↦ ofReal_norm _
    · rw [tsum_fintype, Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
        (hC_r k j ζ ((hw2 ζ).toLp _)).trans_eq
          (by rw [eLpNorm_congr_ae (hw2 ζ).coeFn_toLp])).trans_eq ?_
      simp_rw [← Finset.sum_mul, M]; push_cast; rfl
  refine (hSob (cyl3FourierCoeff v ζ) hcd hv2 hv4).trans ?_
  rw [ENNReal.ofReal_mul hC_sob_pos.le, ENNReal.ofReal_coe_nnreal, mul_assoc]
  exact mul_le_mul_right hDf_eLp _

/-! ### Section 6: Positive and Negative `[Nontrivial]` Witnesses for `MemBzLp` -/

/-- **Positive witness**: for any nontrivial complex Banach space `F` and `p ≥ 1`, there exists
`f ∈ B_{x₃} Lᵖ_{x̃}` with `bzLpNorm p f ≠ 0`. -/
theorem exists_memBzLp_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ f : Cyl3 → F, MemBzLp p f ∧ bzLpNorm p f ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let f : Cyl3 → F := fun y ↦ s.indicator (fun _ ↦ v) y.1
  have hfc : ∀ ζ : ℤ, cyl3FourierCoeff f ζ =
      if ζ = 0 then s.indicator (fun _ ↦ v) else 0 := fun ζ ↦ funext fun x ↦ by
    have h := congrFun (fourierCoeff_const (T := 2 * Real.pi) (s.indicator (fun _ ↦ v) x)) ζ
    rw [cyl3FourierCoeff_def]
    change fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ s.indicator (fun _ ↦ v) x) ζ = _
    rw [h, Pi.single_apply]; by_cases hζ : ζ = 0 <;> simp [hζ]
  have hs_lt : (volume : Measure (EuclideanSpace ℝ (Fin 2))) s ≠ (∞ : ℝ≥0∞) := by
    change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ (∞ : ℝ≥0∞)
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hmem_ind : MemLp (s.indicator (fun _ ↦ v)) p volume :=
    memLp_indicator_const p measurableSet_ball.nullMeasurableSet v (Or.inr hs_lt)
  have hnorm_eq : bzLpNorm p f = eLpNorm (s.indicator (fun _ ↦ v)) p volume := by
    rw [bzLpNorm_def, tsum_eq_single (0 : ℤ)]
    · rw [hfc 0]; simp
    · intro ζ hζ; rw [hfc ζ]; simp [hζ]
  refine ⟨f, ⟨fun ζ ↦ ?_, hnorm_eq ▸ hmem_ind.eLpNorm_lt_top⟩, fun h0 ↦ ?_⟩
  · rw [hfc ζ]; split_ifs
    · exact hmem_ind.aestronglyMeasurable
    · exact aestronglyMeasurable_zero
  · rw [hnorm_eq] at h0
    have hae := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').mp h0
    refine (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 2))) 0
      zero_lt_one).ne' (le_antisymm ((measure_mono fun x hx ↦ ?_).trans (ae_iff.mp hae).le) zero_le)
    change s.indicator (fun _ ↦ v) x ≠ 0
    rw [Set.indicator_of_mem (show x ∈ s from hx)]
    exact hv

/-- **Negative witness**: for any nontrivial complex Banach space `F` and `0 < p < ∞`, a nonzero
constant function on `Cyl3` does not belong to `B_{x₃} Lᵖ_{x̃}`. -/
theorem exists_not_memBzLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ f : Cyl3 → F, ¬ MemBzLp p f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨fun _ ↦ v, fun hmem ↦ ?_⟩
  have h0 : cyl3FourierCoeff (fun _ ↦ v) 0 = fun _ ↦ v := funext fun _ ↦ by
    simpa [cyl3FourierCoeff_def, Pi.single_apply] using
      congrFun (fourierCoeff_const (T := 2 * Real.pi) v) 0
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = (∞ : ℝ≥0∞) := by
    rw [eq_top_iff]; refine le_of_forall_lt fun c hc ↦ ?_
    set r : ℝ := max 1 (Real.sqrt (c.toReal / Real.pi) + 1)
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_univ
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)))
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_toReal hc.ne,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hsq : c.toReal / Real.pi < r ^ 2 :=
      (Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg Real.pi_pos.le)).symm.trans_lt
        (pow_lt_pow_left₀ (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
          (Real.sqrt_nonneg _) two_ne_zero)
    exact (div_lt_iff₀ Real.pi_pos).mp hsq
  have hinf : eLpNorm (cyl3FourierCoeff (fun _ ↦ v) 0) p volume = (∞ : ℝ≥0∞) := by
    rw [h0, eLpNorm_const v hp0 (by intro hμ; rw [hμ] at huniv; simp at huniv), huniv]
    simp [hv, ENNReal.mul_top,
      ENNReal.top_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos hp0 hp_top))]
  have hlt := (eLpNorm_cyl3FourierCoeff_le_bzLpNorm p (fun _ ↦ v) 0).trans_lt hmem.2
  rw [hinf] at hlt; exact lt_irrefl _ hlt

end PeriodicCylinder
