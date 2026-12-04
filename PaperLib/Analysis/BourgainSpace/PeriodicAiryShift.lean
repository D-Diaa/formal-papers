/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicXsb

import PaperLib.Analysis.BourgainSpace.BracketCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Airy Time-Translation Isometries and Interval Restriction Norms

Time-translation linear isometries on $X^{s, b}_{\alpha, L}$, $Y^s_{\alpha, L}$, and
$Z^s_{\alpha, L}$, together with time-interval restriction norms $\|u\|_{Y^s([a, b])}$ and
$\|u\|_{X^{s, 1/2}([a, b])}$ on $[a, b] \subset \mathbb{R}$ and their positive non-vacuity
witnesses.

## Main declarations

* `MeasureTheory.timeShiftXsb`, `MeasureTheory.fourier_timeShiftXsb`,
  `MeasureTheory.timeShiftXsb_zero`, `MeasureTheory.timeShiftXsb_add`,
  `MeasureTheory.hasZeroMean_timeShiftXsb`, `MeasureTheory.isRealValued_timeShiftXsb`.
* `MeasureTheory.timeShiftY`, `MeasureTheory.evalTimeAt_timeShiftY`,
  `MeasureTheory.timeShiftY_zero`, `MeasureTheory.timeShiftY_add`,
  `MeasureTheory.hasZeroMean_timeShiftY`, `MeasureTheory.isRealValued_timeShiftY`.
* `MeasureTheory.timeShiftZ`, `MeasureTheory.fourier_timeShiftZ`,
  `MeasureTheory.timeShiftZ_zero`, `MeasureTheory.timeShiftZ_add`,
  `MeasureTheory.hasZeroMean_timeShiftZ`, `MeasureTheory.isRealValued_timeShiftZ`.
* `MeasureTheory.restrictNormY`, `MeasureTheory.restrictNormXHalf`,
  `MeasureTheory.norm_evalTimeAt_le_restrictNormY`, `MeasureTheory.restrictNormY_shift`,
  `MeasureTheory.restrictNormXHalf_shift`, `MeasureTheory.restrictNormXHalf_le_restrictNormY`,
  `MeasureTheory.exists_restrictNormY_pos`, `MeasureTheory.exists_restrictNormXHalf_pos`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal

/-! ### Time-translation isometries on `PeriodicXsb`, `PeriodicY`, and `PeriodicZ` -/

section TimeShift

private theorem norm_cexp_I_mul_mul_shift (t τ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private def timeShiftRaw (t₀ : ℝ) (u : ℤ → ℝ → ℂ) (k : ℤ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u k τ

private theorem aestronglyMeasurable_timeShiftRaw {α L s b : ℝ} (t₀ : ℝ)
    (u : PeriodicXsb α L s b) (k : ℤ) :
    AEStronglyMeasurable (timeShiftRaw t₀ u.fourier k) volume :=
  (by fun_prop : Continuous fun τ : ℝ ↦
    Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ))).aestronglyMeasurable.mul
    (u.aestronglyMeasurable_fourier k)

private theorem periodicXsbENorm_timeShiftRaw (α L s b t₀ : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s b (timeShiftRaw t₀ u) = periodicXsbENorm α L s b u := by
  simp only [periodicXsbENorm_def]; congr 3; ext k; refine lintegral_congr fun τ ↦ ?_
  simp only [timeShiftRaw, eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_I_mul_mul_shift,
    ENNReal.ofReal_one, one_mul]

private theorem periodicXsbENorm_timeShiftRaw_ne_top {α L s b : ℝ} (t₀ : ℝ)
    (u : PeriodicXsb α L s b) :
    periodicXsbENorm α L s b (timeShiftRaw t₀ u.fourier) ≠ ⊤ := by
  rw [periodicXsbENorm_timeShiftRaw, PeriodicXsb.periodicXsbENorm_fourier]
  exact ENNReal.ofReal_ne_top

private def timeShiftXsbFun (α L s b t₀ : ℝ) (u : PeriodicXsb α L s b) : PeriodicXsb α L s b :=
  PeriodicXsb.ofFun (timeShiftRaw t₀ u.fourier) (aestronglyMeasurable_timeShiftRaw t₀ u)
    (periodicXsbENorm_timeShiftRaw_ne_top t₀ u)

private theorem fourier_timeShiftXsbFun (α L s b t₀ : ℝ) (u : PeriodicXsb α L s b) (k : ℤ) :
    (timeShiftXsbFun α L s b t₀ u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u.fourier k τ :=
  PeriodicXsb.fourier_ofFun ..

private theorem timeShiftXsbFun_comp (α L s b t₁ t₂ : ℝ) (u : PeriodicXsb α L s b) :
    timeShiftXsbFun α L s b t₁ (timeShiftXsbFun α L s b t₂ u) =
      timeShiftXsbFun α L s b (t₁ + t₂) u :=
  PeriodicXsb.ext_fourier fun k ↦ by
    filter_upwards [fourier_timeShiftXsbFun α L s b t₁ (timeShiftXsbFun α L s b t₂ u) k,
      fourier_timeShiftXsbFun α L s b t₂ u k, fourier_timeShiftXsbFun α L s b (t₁ + t₂) u k]
      with τ h1 h2 h3
    rw [h1, h2, h3, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private theorem timeShiftXsbFun_zero (α L s b : ℝ) (u : PeriodicXsb α L s b) :
    timeShiftXsbFun α L s b 0 u = u :=
  PeriodicXsb.ext_fourier fun k ↦
    (fourier_timeShiftXsbFun α L s b 0 u k).mono fun τ hτ ↦ by
      simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using hτ

/-- Time-translation isometry on $X^{s, b}_{\alpha, L}$, multiplying the spacetime Fourier
transform by $e^{i t_0 \tau}$ (corresponding to $t \mapsto u(t + t_0)$). -/
def timeShiftXsb (α L s b t₀ : ℝ) : PeriodicXsb α L s b ≃ₗᵢ[ℂ] PeriodicXsb α L s b where
  toFun := timeShiftXsbFun α L s b t₀
  map_add' u v := PeriodicXsb.ext_fourier fun k ↦ by
    filter_upwards [fourier_timeShiftXsbFun α L s b t₀ (u + v) k,
      PeriodicXsb.fourier_add u v k,
      PeriodicXsb.fourier_add (timeShiftXsbFun α L s b t₀ u) (timeShiftXsbFun α L s b t₀ v) k,
      fourier_timeShiftXsbFun α L s b t₀ u k, fourier_timeShiftXsbFun α L s b t₀ v k]
      with τ h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c u := PeriodicXsb.ext_fourier fun k ↦ by
    filter_upwards [fourier_timeShiftXsbFun α L s b t₀ (c • u) k,
      PeriodicXsb.fourier_smul c u k,
      PeriodicXsb.fourier_smul c (timeShiftXsbFun α L s b t₀ u) k,
      fourier_timeShiftXsbFun α L s b t₀ u k] with τ h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, h3, h4]; ring
  invFun := timeShiftXsbFun α L s b (-t₀)
  left_inv u := by rw [timeShiftXsbFun_comp, neg_add_cancel, timeShiftXsbFun_zero]
  right_inv u := by rw [timeShiftXsbFun_comp, add_neg_cancel, timeShiftXsbFun_zero]
  norm_map' u := by
    change ‖timeShiftXsbFun α L s b t₀ u‖ = ‖u‖
    rw [timeShiftXsbFun, PeriodicXsb.norm_ofFun, periodicXsbENorm_timeShiftRaw,
      PeriodicXsb.periodicXsbENorm_fourier, ENNReal.toReal_ofReal (norm_nonneg u)]

/-- Fourier-side action of `timeShiftXsb`: multiplication by $e^{i t_0 \tau}$. -/
theorem fourier_timeShiftXsb (α L s b t₀ : ℝ) (u : PeriodicXsb α L s b) (k : ℤ) :
    (timeShiftXsb α L s b t₀ u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u.fourier k τ :=
  fourier_timeShiftXsbFun α L s b t₀ u k

/-- Zero shift acts as the identity on $X^{s, b}_{\alpha, L}$. -/
@[simp] theorem timeShiftXsb_zero (α L s b : ℝ) (u : PeriodicXsb α L s b) :
    timeShiftXsb α L s b 0 u = u := timeShiftXsbFun_zero α L s b u

/-- Additive group-action law for `timeShiftXsb`. -/
theorem timeShiftXsb_add (α L s b t₁ t₂ : ℝ) (u : PeriodicXsb α L s b) :
    timeShiftXsb α L s b (t₁ + t₂) u =
      timeShiftXsb α L s b t₁ (timeShiftXsb α L s b t₂ u) :=
  (timeShiftXsbFun_comp α L s b t₁ t₂ u).symm

/-- Inverse of `timeShiftXsb t₀` is `timeShiftXsb (-t₀)`. -/
@[simp] theorem timeShiftXsb_symm (α L s b t₀ : ℝ) :
    (timeShiftXsb α L s b t₀).symm = timeShiftXsb α L s b (-t₀) := by ext; rfl

/-- Zero-mean characterization under `timeShiftXsb`. -/
theorem hasZeroMean_timeShiftXsb_iff (α L s b t₀ : ℝ) (u : PeriodicXsb α L s b) :
    (timeShiftXsb α L s b t₀ u).HasZeroMean ↔ u.HasZeroMean := by
  simp only [PeriodicXsb.hasZeroMean_iff]
  constructor
  · intro h
    filter_upwards [h, fourier_timeShiftXsb α L s b t₀ u 0] with τ h1 h2
    exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left (Complex.exp_ne_zero _)
  · intro h
    filter_upwards [h, fourier_timeShiftXsb α L s b t₀ u 0] with τ h1 h2
    change (timeShiftXsb α L s b t₀ u).fourier 0 τ = 0
    rw [h2, h1, Pi.zero_apply, mul_zero]

/-- Zero-mean preservation under `timeShiftXsb`. -/
theorem hasZeroMean_timeShiftXsb {α L s b : ℝ} (t₀ : ℝ) {u : PeriodicXsb α L s b}
    (hu : u.HasZeroMean) : (timeShiftXsb α L s b t₀ u).HasZeroMean :=
  (hasZeroMean_timeShiftXsb_iff α L s b t₀ u).2 hu

/-- Reality characterization under `timeShiftXsb`. -/
theorem isRealValued_timeShiftXsb_iff (α L s b t₀ : ℝ) (u : PeriodicXsb α L s b) :
    (timeShiftXsb α L s b t₀ u).IsRealValued ↔ u.IsRealValued := by
  simp only [PeriodicXsb.isRealValued_iff]
  have hconj (τ : ℝ) :
      Complex.exp (Complex.I * (t₀ : ℂ) * ((-τ : ℝ) : ℂ)) =
        star (Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ))) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]; congr 1; ring
  constructor
  · intro h k
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (fourier_timeShiftXsb α L s b t₀ u (-k))
    filter_upwards [h k, hneg, fourier_timeShiftXsb α L s b t₀ u k] with τ h1 h2 h3
    rw [h2, h3, star_mul', ← hconj τ] at h1
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1
  · intro h k
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      (fourier_timeShiftXsb α L s b t₀ u (-k))
    filter_upwards [h k, hneg, fourier_timeShiftXsb α L s b t₀ u k] with τ h1 h2 h3
    rw [h2, h3, h1, star_mul', ← hconj τ]

/-- Reality preservation under `timeShiftXsb`. -/
theorem isRealValued_timeShiftXsb {α L s b : ℝ} (t₀ : ℝ) {u : PeriodicXsb α L s b}
    (hu : u.IsRealValued) : (timeShiftXsb α L s b t₀ u).IsRealValued :=
  (isRealValued_timeShiftXsb_iff α L s b t₀ u).2 hu

private theorem memLp_one_shift (t₀ : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    MemLp (fun τ : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * (f : ℝ → ℂ) τ) 1 volume :=
  (Lp.memLp f).norm.mono'
    ((by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f))
    (.of_forall fun τ ↦ by rw [norm_mul, norm_cexp_I_mul_mul_shift, one_mul])

private def shiftL1Mode (t₀ : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    Lp ℂ 1 (volume : Measure ℝ) :=
  (memLp_one_shift t₀ f).toLp _

private theorem norm_shiftL1Mode (t₀ : ℝ) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    ‖shiftL1Mode t₀ f‖ = ‖f‖ := by
  dsimp only [shiftL1Mode]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_one_shift t₀ f).coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      (memLp_one_shift t₀ f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      (Lp.aestronglyMeasurable f)]
  congr 2; refine lintegral_congr fun τ ↦ ?_
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_I_mul_mul_shift, ENNReal.ofReal_one,
    one_mul]

private def shiftL2L1 (t₀ : ℝ) (y : lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2) :
    lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2 :=
  ⟨fun k ↦ shiftL1Mode t₀ (y k), (lp.memℓp y).mono' fun k ↦ by rw [norm_shiftL1Mode]⟩

private theorem norm_shiftL2L1 (t₀ : ℝ) (y : lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2) :
    ‖shiftL2L1 t₀ y‖ = ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (shiftL2L1 t₀ y)
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) y
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  exact h1.unique (by convert h2 using 2 with k; exact (norm_shiftL1Mode t₀ (y k)).symm ▸ rfl)

private def timeShiftBourgainL1Fun {α L s b : ℝ} {m : ℤ → ℝ → ℝ} (t₀ : ℝ)
    (u : PeriodicBourgainL1 α L s b m) : PeriodicBourgainL1 α L s b m where
  toXsb := timeShiftXsb α L s b t₀ u.toXsb
  toL2L1 := shiftL2L1 t₀ u.toL2L1
  compat k := by
    filter_upwards [(memLp_one_shift t₀ (u.toL2L1 k)).coeFn_toLp, u.compat k,
      fourier_timeShiftXsb α L s b t₀ u.toXsb k] with τ h1 h2 h3
    change ((memLp_one_shift t₀ (u.toL2L1 k)).toLp _ : ℝ → ℂ) τ = _
    rw [h1, h2, h3, Complex.real_smul, Complex.real_smul]; ring

private def timeShiftBourgainL1 (α L s b : ℝ) (m : ℤ → ℝ → ℝ) (t₀ : ℝ) :
    PeriodicBourgainL1 α L s b m ≃ₗᵢ[ℂ] PeriodicBourgainL1 α L s b m where
  toFun := timeShiftBourgainL1Fun t₀
  map_add' u v := PeriodicBourgainL1.ext ((timeShiftXsb α L s b t₀).map_add u.toXsb v.toXsb)
  map_smul' c u := PeriodicBourgainL1.ext ((timeShiftXsb α L s b t₀).map_smul c u.toXsb)
  invFun := timeShiftBourgainL1Fun (-t₀)
  left_inv u := PeriodicBourgainL1.ext ((timeShiftXsb α L s b t₀).left_inv u.toXsb)
  right_inv u := PeriodicBourgainL1.ext ((timeShiftXsb α L s b t₀).right_inv u.toXsb)
  norm_map' u := by
    rw [PeriodicBourgainL1.norm_eq_add, PeriodicBourgainL1.norm_eq_add]
    change ‖timeShiftXsb α L s b t₀ u.toXsb‖ + ‖shiftL2L1 t₀ u.toL2L1‖ = ‖u.toXsb‖ + ‖u.toL2L1‖
    rw [(timeShiftXsb α L s b t₀).norm_map, norm_shiftL2L1]

/-- Time-translation isometry on $Y^s_{\alpha, L}$ satisfying
`(timeShiftY α L s t₀ u).evalTimeAt t = u.evalTimeAt (t + t₀)`. -/
def timeShiftY (α L s t₀ : ℝ) : PeriodicY α L s ≃ₗᵢ[ℂ] PeriodicY α L s :=
  timeShiftBourgainL1 α L s (1 / 2) (fun _ _ ↦ 1) t₀

/-- Time-translation isometry on $Z^s_{\alpha, L}$. -/
def timeShiftZ (α L s t₀ : ℝ) : PeriodicZ α L s ≃ₗᵢ[ℂ] PeriodicZ α L s :=
  timeShiftBourgainL1 α L s (-(1 / 2)) (fun k τ ↦ (japBracket (airyMod α L k τ))⁻¹) t₀

/-- Compatibility of `timeShiftY` with the underlying $X^{s, 1/2}_{\alpha, L}$ component. -/
@[simp] theorem toXsb_timeShiftY (α L s t₀ : ℝ) (u : PeriodicY α L s) :
    (timeShiftY α L s t₀ u).toXsb = timeShiftXsb α L s (1 / 2) t₀ u.toXsb := by
  simp [timeShiftY, timeShiftBourgainL1, timeShiftBourgainL1Fun]

/-- Fourier-side action of `timeShiftY`: multiplication by $e^{i t_0 \tau}$. -/
theorem fourier_timeShiftY (α L s t₀ : ℝ) (u : PeriodicY α L s) (k : ℤ) :
    (timeShiftY α L s t₀ u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u.fourier k τ := by
  change (timeShiftY α L s t₀ u).toXsb.fourier k =ᵐ[volume] _
  rw [toXsb_timeShiftY]
  exact fourier_timeShiftXsb α L s (1 / 2) t₀ u.toXsb k

/-- Time-slice shift identity: `(timeShiftY α L s t₀ u).evalTimeAt t = u.evalTimeAt (t + t₀)`. -/
@[simp] theorem evalTimeAt_timeShiftY (α L s t₀ : ℝ) (u : PeriodicY α L s) (t : ℝ) :
    (timeShiftY α L s t₀ u).evalTimeAt t = u.evalTimeAt (t + t₀) := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [PeriodicY.coeff_evalTimeAt, PeriodicY.coeff_evalTimeAt]; congr 1
  refine integral_congr_ae ((fourier_timeShiftY α L s t₀ u k).mono fun τ hτ ↦ ?_)
  change Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * (timeShiftY α L s t₀ u).fourier k τ = _
  rw [hτ, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Zero shift acts as the identity on $Y^s_{\alpha, L}$. -/
@[simp] theorem timeShiftY_zero (α L s : ℝ) (u : PeriodicY α L s) : timeShiftY α L s 0 u = u :=
  PeriodicBourgainL1.ext (by rw [toXsb_timeShiftY, timeShiftXsb_zero])

/-- Additive group-action law for `timeShiftY`. -/
theorem timeShiftY_add (α L s t₁ t₂ : ℝ) (u : PeriodicY α L s) :
    timeShiftY α L s (t₁ + t₂) u = timeShiftY α L s t₁ (timeShiftY α L s t₂ u) :=
  PeriodicBourgainL1.ext (by simp only [toXsb_timeShiftY, timeShiftXsb_add])

/-- Inverse of `timeShiftY t₀` is `timeShiftY (-t₀)`. -/
@[simp] theorem timeShiftY_symm (α L s t₀ : ℝ) :
    (timeShiftY α L s t₀).symm = timeShiftY α L s (-t₀) := by ext; rfl

/-- Zero-mean characterization under `timeShiftY`. -/
theorem hasZeroMean_timeShiftY_iff (α L s t₀ : ℝ) (u : PeriodicY α L s) :
    (timeShiftY α L s t₀ u).HasZeroMean ↔ u.HasZeroMean := by
  rw [PeriodicBourgainL1.hasZeroMean_iff, PeriodicBourgainL1.hasZeroMean_iff]
  change (timeShiftY α L s t₀ u).toXsb.fourier 0 =ᵐ[volume] 0 ↔ u.toXsb.fourier 0 =ᵐ[volume] 0
  rw [toXsb_timeShiftY, ← PeriodicXsb.hasZeroMean_iff, ← PeriodicXsb.hasZeroMean_iff]
  exact hasZeroMean_timeShiftXsb_iff α L s (1 / 2) t₀ u.toXsb

/-- Zero-mean preservation under `timeShiftY`. -/
theorem hasZeroMean_timeShiftY {α L s : ℝ} (t₀ : ℝ) {u : PeriodicY α L s} (hu : u.HasZeroMean) :
    (timeShiftY α L s t₀ u).HasZeroMean := (hasZeroMean_timeShiftY_iff α L s t₀ u).2 hu

/-- Reality characterization under `timeShiftY`. -/
theorem isRealValued_timeShiftY_iff (α L s t₀ : ℝ) (u : PeriodicY α L s) :
    (timeShiftY α L s t₀ u).IsRealValued ↔ u.IsRealValued := by
  rw [PeriodicBourgainL1.isRealValued_iff, PeriodicBourgainL1.isRealValued_iff]
  change (∀ k : ℤ, (fun τ : ℝ ↦ (timeShiftY α L s t₀ u).toXsb.fourier (-k) (-τ)) =ᵐ[volume]
      fun τ : ℝ ↦ star ((timeShiftY α L s t₀ u).toXsb.fourier k τ)) ↔
    ∀ k : ℤ, (fun τ : ℝ ↦ u.toXsb.fourier (-k) (-τ)) =ᵐ[volume]
      fun τ : ℝ ↦ star (u.toXsb.fourier k τ)
  rw [toXsb_timeShiftY, ← PeriodicXsb.isRealValued_iff, ← PeriodicXsb.isRealValued_iff]
  exact isRealValued_timeShiftXsb_iff α L s (1 / 2) t₀ u.toXsb

/-- Reality preservation under `timeShiftY`. -/
theorem isRealValued_timeShiftY {α L s : ℝ} (t₀ : ℝ) {u : PeriodicY α L s} (hu : u.IsRealValued) :
    (timeShiftY α L s t₀ u).IsRealValued := (isRealValued_timeShiftY_iff α L s t₀ u).2 hu

/-- Compatibility of `timeShiftZ` with the underlying $X^{s, -1/2}_{\alpha, L}$ component. -/
@[simp] theorem toXsb_timeShiftZ (α L s t₀ : ℝ) (u : PeriodicZ α L s) :
    (timeShiftZ α L s t₀ u).toXsb = timeShiftXsb α L s (-(1 / 2)) t₀ u.toXsb := by
  simp [timeShiftZ, timeShiftBourgainL1, timeShiftBourgainL1Fun]

/-- Fourier-side action of `timeShiftZ`: multiplication by $e^{i t_0 \tau}$. -/
theorem fourier_timeShiftZ (α L s t₀ : ℝ) (u : PeriodicZ α L s) (k : ℤ) :
    (timeShiftZ α L s t₀ u).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u.fourier k τ := by
  change (timeShiftZ α L s t₀ u).toXsb.fourier k =ᵐ[volume] _
  rw [toXsb_timeShiftZ]
  exact fourier_timeShiftXsb α L s (-(1 / 2)) t₀ u.toXsb k

/-- Zero shift acts as the identity on $Z^s_{\alpha, L}$. -/
@[simp] theorem timeShiftZ_zero (α L s : ℝ) (u : PeriodicZ α L s) : timeShiftZ α L s 0 u = u :=
  PeriodicBourgainL1.ext (by rw [toXsb_timeShiftZ, timeShiftXsb_zero])

/-- Additive group-action law for `timeShiftZ`. -/
theorem timeShiftZ_add (α L s t₁ t₂ : ℝ) (u : PeriodicZ α L s) :
    timeShiftZ α L s (t₁ + t₂) u = timeShiftZ α L s t₁ (timeShiftZ α L s t₂ u) :=
  PeriodicBourgainL1.ext (by simp only [toXsb_timeShiftZ, timeShiftXsb_add])

/-- Inverse of `timeShiftZ t₀` is `timeShiftZ (-t₀)`. -/
@[simp] theorem timeShiftZ_symm (α L s t₀ : ℝ) :
    (timeShiftZ α L s t₀).symm = timeShiftZ α L s (-t₀) := by ext; rfl

/-- Zero-mean characterization under `timeShiftZ`. -/
theorem hasZeroMean_timeShiftZ_iff (α L s t₀ : ℝ) (u : PeriodicZ α L s) :
    (timeShiftZ α L s t₀ u).HasZeroMean ↔ u.HasZeroMean := by
  rw [PeriodicBourgainL1.hasZeroMean_iff, PeriodicBourgainL1.hasZeroMean_iff]
  change (timeShiftZ α L s t₀ u).toXsb.fourier 0 =ᵐ[volume] 0 ↔ u.toXsb.fourier 0 =ᵐ[volume] 0
  rw [toXsb_timeShiftZ, ← PeriodicXsb.hasZeroMean_iff, ← PeriodicXsb.hasZeroMean_iff]
  exact hasZeroMean_timeShiftXsb_iff α L s (-(1 / 2)) t₀ u.toXsb

/-- Zero-mean preservation under `timeShiftZ`. -/
theorem hasZeroMean_timeShiftZ {α L s : ℝ} (t₀ : ℝ) {u : PeriodicZ α L s} (hu : u.HasZeroMean) :
    (timeShiftZ α L s t₀ u).HasZeroMean := (hasZeroMean_timeShiftZ_iff α L s t₀ u).2 hu

/-- Reality characterization under `timeShiftZ`. -/
theorem isRealValued_timeShiftZ_iff (α L s t₀ : ℝ) (u : PeriodicZ α L s) :
    (timeShiftZ α L s t₀ u).IsRealValued ↔ u.IsRealValued := by
  rw [PeriodicBourgainL1.isRealValued_iff, PeriodicBourgainL1.isRealValued_iff]
  change (∀ k : ℤ, (fun τ : ℝ ↦ (timeShiftZ α L s t₀ u).toXsb.fourier (-k) (-τ)) =ᵐ[volume]
      fun τ : ℝ ↦ star ((timeShiftZ α L s t₀ u).toXsb.fourier k τ)) ↔
    ∀ k : ℤ, (fun τ : ℝ ↦ u.toXsb.fourier (-k) (-τ)) =ᵐ[volume]
      fun τ : ℝ ↦ star (u.toXsb.fourier k τ)
  rw [toXsb_timeShiftZ, ← PeriodicXsb.isRealValued_iff, ← PeriodicXsb.isRealValued_iff]
  exact isRealValued_timeShiftXsb_iff α L s (-(1 / 2)) t₀ u.toXsb

/-- Reality preservation under `timeShiftZ`. -/
theorem isRealValued_timeShiftZ {α L s : ℝ} (t₀ : ℝ) {u : PeriodicZ α L s} (hu : u.IsRealValued) :
    (timeShiftZ α L s t₀ u).IsRealValued := (isRealValued_timeShiftZ_iff α L s t₀ u).2 hu

end TimeShift

/-! ### Restriction norms on time intervals `[a, b]` -/

section RestrictionNorms

private def restrictNormOf {α L s : ℝ} (N : PeriodicY α L s → ℝ) (a b : ℝ)
    (u : PeriodicY α L s) : ℝ :=
  sInf {r : ℝ | ∃ v : PeriodicY α L s,
    (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = N v}

private theorem restrictNormOf_nonneg {α L s : ℝ} {N : PeriodicY α L s → ℝ}
    (hN : ∀ v, 0 ≤ N v) (a b : ℝ) (u : PeriodicY α L s) : 0 ≤ restrictNormOf N a b u :=
  le_csInf ⟨N u, u, fun _ _ ↦ rfl, rfl⟩ (by rintro _ ⟨v, _, rfl⟩; exact hN v)

private theorem restrictNormOf_le {α L s : ℝ} {N : PeriodicY α L s → ℝ}
    (hN : ∀ v, 0 ≤ N v) (a b : ℝ) {u v : PeriodicY α L s}
    (h : ∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) : restrictNormOf N a b u ≤ N v :=
  csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact hN w⟩ ⟨v, h, rfl⟩

private theorem le_restrictNormOf_of_forall {α L s a b c : ℝ} {N : PeriodicY α L s → ℝ}
    {u : PeriodicY α L s}
    (h : ∀ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) → c ≤ N v) :
    c ≤ restrictNormOf N a b u :=
  le_csInf ⟨N u, u, fun _ _ ↦ rfl, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

private theorem restrictNormOf_congr {α L s a b : ℝ} {N : PeriodicY α L s → ℝ}
    {u₁ u₂ : PeriodicY α L s} (h : ∀ t ∈ Set.Icc a b, u₁.evalTimeAt t = u₂.evalTimeAt t) :
    restrictNormOf N a b u₁ = restrictNormOf N a b u₂ := by
  dsimp only [restrictNormOf]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, fun t ht ↦ (hv t ht).trans (h t ht), rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, fun t ht ↦ (hv t ht).trans (h t ht).symm, rfl⟩

private theorem restrictNormOf_shift {α L s a b t₀ : ℝ} {N : PeriodicY α L s → ℝ}
    (hshift : ∀ (τ : ℝ) (v : PeriodicY α L s), N (timeShiftY α L s τ v) = N v)
    (u : PeriodicY α L s) :
    restrictNormOf N a b (timeShiftY α L s t₀ u) = restrictNormOf N (a + t₀) (b + t₀) u := by
  dsimp only [restrictNormOf]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨timeShiftY α L s (-t₀) v, fun t ht ↦ ?_, (hshift (-t₀) v).symm⟩
    have h1 := hv (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [evalTimeAt_timeShiftY, sub_add_cancel] at h1
    simpa only [evalTimeAt_timeShiftY, ← sub_eq_add_neg] using h1
  · rintro ⟨v, hv, rfl⟩
    refine ⟨timeShiftY α L s t₀ v, fun t ht ↦ ?_, (hshift t₀ v).symm⟩
    simpa only [evalTimeAt_timeShiftY] using hv (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem restrictNormOf_mono {α L s a₁ b₁ a₂ b₂ : ℝ} {N : PeriodicY α L s → ℝ}
    (hN : ∀ v, 0 ≤ N v) (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) (u : PeriodicY α L s) :
    restrictNormOf N a₁ b₁ u ≤ restrictNormOf N a₂ b₂ u :=
  le_restrictNormOf_of_forall fun _ hv ↦ restrictNormOf_le hN a₁ b₁ fun t ht ↦ hv t (hsub ht)

private theorem exists_extension_le_of_restrictNormOf {α L s a b ε : ℝ} {N : PeriodicY α L s → ℝ}
    (u : PeriodicY α L s) (hε : 0 < ε) :
    ∃ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧
      N v < restrictNormOf N a b u + ε := by
  have hne : {r : ℝ | ∃ v : PeriodicY α L s,
      (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = N v}.Nonempty :=
    ⟨N u, u, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (restrictNormOf N a b u) hε)
  exact ⟨v, hv, hr⟩

private theorem restrictNormOf_add_le {α L s a b : ℝ} {N : PeriodicY α L s → ℝ}
    (hN : ∀ v, 0 ≤ N v) (hadd : ∀ v₁ v₂, N (v₁ + v₂) ≤ N v₁ + N v₂)
    (u₁ u₂ : PeriodicY α L s) :
    restrictNormOf N a b (u₁ + u₂) ≤ restrictNormOf N a b u₁ + restrictNormOf N a b u₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨v₁, hv₁, hlt₁⟩ := exists_extension_le_of_restrictNormOf (N := N) (a := a) (b := b) u₁
    (half_pos hε)
  obtain ⟨v₂, hv₂, hlt₂⟩ := exists_extension_le_of_restrictNormOf (N := N) (a := a) (b := b) u₂
    (half_pos hε)
  have hmatch : ∀ t ∈ Set.Icc a b, (v₁ + v₂).evalTimeAt t = (u₁ + u₂).evalTimeAt t := fun t ht ↦ by
    rw [← PeriodicY.evalTimeAtCLM_apply, ← PeriodicY.evalTimeAtCLM_apply, map_add, map_add,
      PeriodicY.evalTimeAtCLM_apply, PeriodicY.evalTimeAtCLM_apply,
      PeriodicY.evalTimeAtCLM_apply, PeriodicY.evalTimeAtCLM_apply, hv₁ t ht, hv₂ t ht]
  exact ((restrictNormOf_le hN a b hmatch).trans (hadd v₁ v₂)).trans (by linarith)

/-- Interval restriction norm on $Y^s_{\alpha, L}$ over $[a, b]$:
$\|u\|_{Y^s([a, b])} = \inf \{ \|v\|_{Y^s} : v(t) = u(t) \ \forall t \in [a, b] \}$. -/
def restrictNormY (α L s a b : ℝ) (u : PeriodicY α L s) : ℝ :=
  sInf {r : ℝ | ∃ v : PeriodicY α L s,
    (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = ‖v‖}

/-- Definition of `restrictNormY` as an infimum over extensions matching on $[a, b]$. -/
theorem restrictNormY_def (α L s a b : ℝ) (u : PeriodicY α L s) :
    restrictNormY α L s a b u =
      sInf {r : ℝ | ∃ v : PeriodicY α L s,
        (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = ‖v‖} := by rfl

/-- Interval restriction norm on $X^{s, 1/2}_{\alpha, L}$ over $[a, b]$ for $u \in Y^s_{\alpha, L}$:
$\|u\|_{X^{s, 1/2}([a, b])} = \inf \{ \|v\|_{X^{s, 1/2}} : v \in Y^s,\ v(t) = u(t) \ \forall t \in
[a, b] \}$. -/
def restrictNormXHalf (α L s a b : ℝ) (u : PeriodicY α L s) : ℝ :=
  sInf {r : ℝ | ∃ v : PeriodicY α L s,
    (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = ‖v.toXsb‖}

/-- Definition of `restrictNormXHalf` as an infimum over extensions in $Y^s_{\alpha, L}$. -/
theorem restrictNormXHalf_def (α L s a b : ℝ) (u : PeriodicY α L s) :
    restrictNormXHalf α L s a b u =
      sInf {r : ℝ | ∃ v : PeriodicY α L s,
        (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧ r = ‖v.toXsb‖} := by rfl

/-- Nonnegativity of `restrictNormY`. -/
theorem restrictNormY_nonneg (α L s a b : ℝ) (u : PeriodicY α L s) :
    0 ≤ restrictNormY α L s a b u := restrictNormOf_nonneg norm_nonneg a b u

/-- Any global representative $v \in Y^s_{\alpha, L}$ agreeing with $u$ on $[a, b]$ bounds
`restrictNormY` above. -/
theorem restrictNormY_le (α L s a b : ℝ) {u v : PeriodicY α L s}
    (h : ∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) :
    restrictNormY α L s a b u ≤ ‖v‖ := restrictNormOf_le norm_nonneg a b h

/-- `restrictNormY` is bounded above by the global $Y^s_{\alpha, L}$ norm. -/
theorem restrictNormY_le_norm (α L s a b : ℝ) (u : PeriodicY α L s) :
    restrictNormY α L s a b u ≤ ‖u‖ := restrictNormY_le α L s a b fun _ _ ↦ rfl

/-- Greatest-lower-bound principle for `restrictNormY`. -/
theorem le_restrictNormY_of_forall {α L s a b c : ℝ} {u : PeriodicY α L s}
    (h : ∀ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) → c ≤ ‖v‖) :
    c ≤ restrictNormY α L s a b u := le_restrictNormOf_of_forall h

/-- Pointwise $H^s(\mathbb{T}_L)$ time-slice bound on $[a, b]$ in terms of `restrictNormY`. -/
theorem norm_evalTimeAt_le_restrictNormY (α L s a b : ℝ) (u : PeriodicY α L s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖u.evalTimeAt t‖ ≤ (2 * Real.pi)⁻¹ * restrictNormY α L s a b u := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [← mul_le_mul_iff_right₀ h2pi, ← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul]
  refine le_restrictNormY_of_forall fun v hv ↦ ?_
  have hle := v.norm_evalTimeAt_le t; rw [hv t ht] at hle
  exact (mul_le_mul_of_nonneg_left hle h2pi.le).trans_eq
    (by rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul])

/-- Congruence of `restrictNormY` under pointwise equality of time slices on $[a, b]$. -/
theorem restrictNormY_congr {α L s a b : ℝ} {u₁ u₂ : PeriodicY α L s}
    (h : ∀ t ∈ Set.Icc a b, u₁.evalTimeAt t = u₂.evalTimeAt t) :
    restrictNormY α L s a b u₁ = restrictNormY α L s a b u₂ := restrictNormOf_congr h

/-- Time-translation covariance of `restrictNormY`. -/
theorem restrictNormY_shift (α L s a b t₀ : ℝ) (u : PeriodicY α L s) :
    restrictNormY α L s a b (timeShiftY α L s t₀ u) =
      restrictNormY α L s (a + t₀) (b + t₀) u :=
  restrictNormOf_shift (fun τ v ↦ (timeShiftY α L s τ).norm_map v) u

/-- Interval monotonicity of `restrictNormY`. -/
theorem restrictNormY_mono {α L s a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂)
    (u : PeriodicY α L s) : restrictNormY α L s a₁ b₁ u ≤ restrictNormY α L s a₂ b₂ u :=
  restrictNormOf_mono norm_nonneg hsub u

/-- Existence of an $\varepsilon$-near-optimal global extension for `restrictNormY`. -/
theorem exists_extension_le_of_restrictNormY (α L s a b : ℝ) (u : PeriodicY α L s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧
      ‖v‖ < restrictNormY α L s a b u + ε :=
  exists_extension_le_of_restrictNormOf (N := norm) (a := a) (b := b) u hε

/-- `restrictNormY` of zero vanishes. -/
@[simp] theorem restrictNormY_zero (α L s a b : ℝ) : restrictNormY α L s a b 0 = 0 :=
  le_antisymm ((restrictNormY_le_norm α L s a b 0).trans_eq norm_zero)
    (restrictNormY_nonneg α L s a b 0)

/-- Subadditivity of `restrictNormY`. -/
theorem restrictNormY_add_le (α L s a b : ℝ) (u₁ u₂ : PeriodicY α L s) :
    restrictNormY α L s a b (u₁ + u₂) ≤
      restrictNormY α L s a b u₁ + restrictNormY α L s a b u₂ :=
  restrictNormOf_add_le norm_nonneg norm_add_le u₁ u₂

/-- Nonnegativity of `restrictNormXHalf`. -/
theorem restrictNormXHalf_nonneg (α L s a b : ℝ) (u : PeriodicY α L s) :
    0 ≤ restrictNormXHalf α L s a b u :=
  restrictNormOf_nonneg (fun v ↦ norm_nonneg v.toXsb) a b u

/-- Any global representative $v \in Y^s_{\alpha, L}$ agreeing with $u$ on $[a, b]$ bounds
`restrictNormXHalf` above by $\|v\|_{X^{s, 1/2}}$. -/
theorem restrictNormXHalf_le (α L s a b : ℝ) {u v : PeriodicY α L s}
    (h : ∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) :
    restrictNormXHalf α L s a b u ≤ ‖v.toXsb‖ :=
  restrictNormOf_le (fun w ↦ norm_nonneg w.toXsb) a b h

/-- `restrictNormXHalf` is bounded above by the global $X^{s, 1/2}_{\alpha, L}$ norm. -/
theorem restrictNormXHalf_le_norm (α L s a b : ℝ) (u : PeriodicY α L s) :
    restrictNormXHalf α L s a b u ≤ ‖u.toXsb‖ := restrictNormXHalf_le α L s a b fun _ _ ↦ rfl

/-- Greatest-lower-bound principle for `restrictNormXHalf`. -/
theorem le_restrictNormXHalf_of_forall {α L s a b c : ℝ} {u : PeriodicY α L s}
    (h : ∀ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) →
      c ≤ ‖v.toXsb‖) : c ≤ restrictNormXHalf α L s a b u :=
  le_restrictNormOf_of_forall h

/-- Congruence of `restrictNormXHalf` under pointwise equality of time slices on $[a, b]$. -/
theorem restrictNormXHalf_congr {α L s a b : ℝ} {u₁ u₂ : PeriodicY α L s}
    (h : ∀ t ∈ Set.Icc a b, u₁.evalTimeAt t = u₂.evalTimeAt t) :
    restrictNormXHalf α L s a b u₁ = restrictNormXHalf α L s a b u₂ := restrictNormOf_congr h

/-- Time-translation covariance of `restrictNormXHalf`. -/
theorem restrictNormXHalf_shift (α L s a b t₀ : ℝ) (u : PeriodicY α L s) :
    restrictNormXHalf α L s a b (timeShiftY α L s t₀ u) =
      restrictNormXHalf α L s (a + t₀) (b + t₀) u :=
  restrictNormOf_shift (fun τ v ↦ by
    rw [toXsb_timeShiftY]; exact (timeShiftXsb α L s (1 / 2) τ).norm_map v.toXsb) u

/-- Interval monotonicity of `restrictNormXHalf`. -/
theorem restrictNormXHalf_mono {α L s a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂)
    (u : PeriodicY α L s) :
    restrictNormXHalf α L s a₁ b₁ u ≤ restrictNormXHalf α L s a₂ b₂ u :=
  restrictNormOf_mono (fun v ↦ norm_nonneg v.toXsb) hsub u

/-- Existence of an $\varepsilon$-near-optimal global extension for `restrictNormXHalf`. -/
theorem exists_extension_le_of_restrictNormXHalf (α L s a b : ℝ) (u : PeriodicY α L s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : PeriodicY α L s, (∀ t ∈ Set.Icc a b, v.evalTimeAt t = u.evalTimeAt t) ∧
      ‖v.toXsb‖ < restrictNormXHalf α L s a b u + ε :=
  exists_extension_le_of_restrictNormOf (N := fun v ↦ ‖v.toXsb‖) (a := a) (b := b) u hε

/-- Dominance `restrictNormXHalf ≤ restrictNormY`. -/
theorem restrictNormXHalf_le_restrictNormY (α L s a b : ℝ) (u : PeriodicY α L s) :
    restrictNormXHalf α L s a b u ≤ restrictNormY α L s a b u :=
  le_restrictNormY_of_forall fun v hv ↦
    (restrictNormXHalf_le α L s a b hv).trans v.periodicXsbNorm_le_periodicYNorm

/-- `restrictNormXHalf` of zero vanishes. -/
@[simp] theorem restrictNormXHalf_zero (α L s a b : ℝ) : restrictNormXHalf α L s a b 0 = 0 :=
  le_antisymm ((restrictNormXHalf_le_norm α L s a b 0).trans_eq norm_zero)
    (restrictNormXHalf_nonneg α L s a b 0)

/-- Subadditivity of `restrictNormXHalf`. -/
theorem restrictNormXHalf_add_le (α L s a b : ℝ) (u₁ u₂ : PeriodicY α L s) :
    restrictNormXHalf α L s a b (u₁ + u₂) ≤
      restrictNormXHalf α L s a b u₁ + restrictNormXHalf α L s a b u₂ :=
  restrictNormOf_add_le (fun v ↦ norm_nonneg v.toXsb) (fun v₁ v₂ ↦ norm_add_le v₁.toXsb v₂.toXsb)
    u₁ u₂

/-! ### Non-vacuity witnesses -/

private def unitModeFun (k : ℤ) (τ : ℝ) : ℂ := if k = 0 ∧ |τ| ≤ 1 then 1 else 0

private theorem aestronglyMeasurable_unitModeFun (k : ℤ) :
    AEStronglyMeasurable (unitModeFun k) volume := by
  by_cases hk : k = 0
  · subst hk
    exact (AEStronglyMeasurable.indicator (f := fun _ : ℝ ↦ (1 : ℂ)) (s := Set.Icc (-1 : ℝ) 1)
      aestronglyMeasurable_const measurableSet_Icc).congr (.of_forall fun τ ↦ by
        simp [unitModeFun, Set.indicator_apply, abs_le])
  · exact (aestronglyMeasurable_const (b := (0 : ℂ))).congr
      (.of_forall fun τ ↦ by simp [unitModeFun, hk])

private theorem periodicYENorm_unitModeFun_ne_top (α L s : ℝ) :
    periodicYENorm α L s unitModeFun ≠ ⊤ := by
  rw [periodicYENorm_def]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [periodicXsbENorm_def]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [unitModeFun, hk]]
    have hint : IntegrableOn (fun τ : ℝ ↦ (periodicXsbWeight α L s (1 / 2) 0 τ) ^ 2)
        (Set.Icc (-1 : ℝ) 1) volume :=
      ((continuous_periodicXsbWeight α L s (1 / 2) 0).pow 2).integrableOn_Icc
    have hle : ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) 0 τ) *
          ‖unitModeFun 0 τ‖ₑ) ^ (2 : ℝ) ≤
        ∫⁻ τ in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal ((periodicXsbWeight α L s (1 / 2) 0 τ) ^ 2) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun τ ↦ ?_
      by_cases hτ : |τ| ≤ 1
      · simp only [unitModeFun, hτ, and_self, ↓reduceIte, eNorm_one, mul_one,
          Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hτ))]
        rw [ENNReal.ofReal_pow (periodicXsbWeight_nonneg ..), ← ENNReal.rpow_natCast,
          Nat.cast_ofNat]
      · simp [unitModeFun, hτ]
    exact ne_top_of_le_ne_top (by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_ne_top) hle
  · rw [periodicL2L1ENorm_def]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
    rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [unitModeFun, hk]]
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    have hle : ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s 0 * 1) * ‖unitModeFun 0 τ‖ₑ ≤
        ∫⁻ _ in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (scaledFreqWeight L s 0) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun τ ↦ ?_
      by_cases hτ : |τ| ≤ 1
      · simp [unitModeFun, hτ, Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hτ))]
      · simp [unitModeFun, hτ]
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private def unitModeY (α L s : ℝ) : PeriodicY α L s :=
  PeriodicY.ofFun unitModeFun aestronglyMeasurable_unitModeFun
    (periodicYENorm_unitModeFun_ne_top α L s)

private theorem coeff_zero_unitModeY (α L s t : ℝ) :
    ((unitModeY α L s).evalTimeAt t).coeff 0 =
      ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) := by
  rw [PeriodicY.coeff_evalTimeAt, ← integral_indicator measurableSet_Icc]
  congr 1; refine integral_congr_ae ?_
  refine (PeriodicY.fourier_ofFun unitModeFun aestronglyMeasurable_unitModeFun
    (periodicYENorm_unitModeFun_ne_top α L s) 0).mono fun τ hτ ↦ ?_
  change Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * (unitModeY α L s).fourier 0 τ = _
  dsimp only [unitModeY]; rw [hτ]
  by_cases h : |τ| ≤ 1
  · simp [unitModeFun, h, Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 h))]
  · have hnot : τ ∉ Set.Icc (-1 : ℝ) 1 := fun hm ↦ h (abs_le.2 hm)
    simp [unitModeFun, h, Set.indicator_of_notMem hnot]

private theorem re_coeff_unitModeY_ge (α L s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos 1 / Real.pi ≤ (((unitModeY α L s).evalTimeAt t).coeff 0).re := by
  rw [coeff_zero_unitModeY, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hint : IntegrableOn (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)))
      (Set.Icc (-1 : ℝ) 1) volume :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).integrableOn_Icc
  have hre : (∫ τ in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).re =
      ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
    change (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).re = Real.cos (t * τ)
    rw [show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hlow : 2 * Real.cos 1 ≤ ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) := by
    have hconst : 2 * Real.cos 1 = ∫ _ in Set.Icc (-1 : ℝ) 1, Real.cos 1 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_neg_eq_add,
        show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.toReal_ofReal zero_le_two, smul_eq_mul]
    rw [hconst]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      (by fun_prop : Continuous fun τ : ℝ ↦ Real.cos (t * τ)).integrableOn_Icc measurableSet_Icc
      fun τ hτ ↦ ?_
    have habs : |t * τ| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (abs_le.2 hτ) (abs_nonneg τ) zero_le_one).trans_eq (one_mul 1)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [← Real.cos_abs (t * τ)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hpi⟩ ⟨zero_le_one, hpi⟩ habs
  calc Real.cos 1 / Real.pi = (2 * Real.pi)⁻¹ * (2 * Real.cos 1) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * ∫ τ in Set.Icc (-1 : ℝ) 1, Real.cos (t * τ) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

private theorem norm_integral_cexp_Icc_le {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (τ : ℝ) :
    ‖∫ t in Set.Icc (0 : ℝ) T, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ ≤
      4 / absBracket τ := by
  rw [le_div_iff₀ (absBracket_pos τ)]
  rcases le_or_gt |τ| 1 with hle | hgt
  · have h1 : ‖∫ t in Set.Icc (0 : ℝ) T, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ ≤ 1 := by
      refine ((norm_integral_le_integral_norm _).trans_eq ?_).trans hT1
      rw [setIntegral_congr_fun measurableSet_Icc (fun t _ ↦ norm_cexp_I_mul_mul_shift t τ),
        setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT0,
        smul_eq_mul, mul_one]
    have hab : absBracket τ ≤ 2 := by rw [absBracket_apply]; linarith
    nlinarith [absBracket_nonneg τ, norm_nonneg (∫ t in Set.Icc (0 : ℝ) T,
      Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)))]
  · have hτ : τ ≠ 0 := fun h0 ↦ by simp [h0] at hgt; linarith
    have habs : 0 < |τ| := abs_pos.2 hτ
    have hden : Complex.I * (τ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hτ)
    have heval : ∫ t in Set.Icc (0 : ℝ) T, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) =
        (Complex.exp (Complex.I * (T : ℂ) * (τ : ℂ)) - 1) / (Complex.I * (τ : ℂ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT0]
      let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) / (Complex.I * (τ : ℂ))
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) t := fun t _ ↦ by
        have h1 := (((hasDerivAt_id' t).ofReal_comp).const_mul Complex.I).mul_const (τ : ℂ)
        convert h1.cexp.div_const (Complex.I * (τ : ℂ)) using 1
        simp only [Complex.ofReal_one, mul_one]
        exact (mul_div_cancel_right₀ _ hden).symm
      have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
      dsimp only [F]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
      field_simp [hden]
    have h2 :
        ‖∫ t in Set.Icc (0 : ℝ) T, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ ≤ 2 / |τ| := by
      rw [heval, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ?_ habs.le
      exact (norm_sub_le _ _).trans_eq (by rw [norm_cexp_I_mul_mul_shift, norm_one]; norm_num)
    have hab : absBracket τ ≤ 2 * |τ| := by rw [absBracket_apply]; linarith
    calc _ ≤ (2 / |τ|) * (2 * |τ|) := mul_le_mul h2 hab (absBracket_nonneg τ)
          (div_nonneg zero_le_two habs.le)
      _ = 4 := by field_simp [habs.ne']; norm_num

/-- Positive non-vacuity witness for `restrictNormXHalf` on any non-degenerate interval $[a, b]$. -/
theorem exists_restrictNormXHalf_pos (α L s : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ u : PeriodicY α L s, 0 < restrictNormXHalf α L s a b u := by
  set T : ℝ := min (b - a) 1
  have hT0 : 0 < T := lt_min (sub_pos.2 hab) zero_lt_one
  have hT1 : T ≤ 1 := min_le_right _ _
  have h2piL : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  let M : ℝ := (2 * Real.pi)⁻¹ * (4 * Real.sqrt 2) * (2 * Real.pi * posScale L) ^ (1 / 2 : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h0T_lb : T * (Real.cos 1 / Real.pi) / M ≤ restrictNormXHalf α L s 0 T (unitModeY α L s) := by
    refine le_restrictNormXHalf_of_forall fun v hv ↦ ?_
    rw [div_le_iff₀ hM_pos]
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    let F : ℝ → ℝ → ℂ := fun t τ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * v.fourier 0 τ
    have hjoint : Integrable (Function.uncurry F)
        ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry F)
          ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable.mul
          (v.toXsb.aestronglyMeasurable_fourier 0).comp_snd
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * ‖v.fourier 0 p.2‖)
          ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) :=
        (integrable_const (1 : ℝ)).mul_prod (v.integrable_fourier 0).norm
      refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, F]; rw [norm_mul, norm_cexp_I_mul_mul_shift, one_mul]
    have hI_eq : ∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0 =
        ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ,
          (∫ t in Set.Icc (0 : ℝ) T, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) *
            v.fourier 0 τ := by
      have h1 : ∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0 =
          ((2 * Real.pi)⁻¹ : ℝ) * ∫ t in Set.Icc (0 : ℝ) T, ∫ τ : ℝ, F t τ := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ PeriodicY.coeff_evalTimeAt v t 0
      rw [h1, integral_integral_swap hjoint]
      congr 1
      exact integral_congr_ae (.of_forall fun τ ↦ by dsimp only [F]; rw [integral_mul_const])
    have hupper : ‖∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0‖ ≤ M * ‖v.toXsb‖ := by
      have hen : ‖∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0‖ₑ ≤
          ENNReal.ofReal (M * ‖v.toXsb‖) := by
        rw [hI_eq, eNorm_mul, ← ofReal_norm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
        have hker_le : ∫⁻ τ : ℝ, ‖(∫ t in Set.Icc (0 : ℝ) T,
              Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) * v.fourier 0 τ‖ₑ ≤
            ∫⁻ τ : ℝ, ENNReal.ofReal (4 * absBracket (τ - 0) ^ (-1 : ℝ)) * ‖v.fourier 0 τ‖ₑ := by
          refine lintegral_mono fun τ ↦ ?_
          rw [eNorm_mul]; gcongr
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [sub_zero, Real.rpow_neg_one, div_eq_mul_inv] using
            norm_integral_cexp_Icc_le hT0.le hT1 τ
        have hmeas_ker : Measurable (fun τ : ℝ ↦
            ENNReal.ofReal (4 * absBracket (τ - 0) ^ (-1 : ℝ))) :=
          ENNReal.measurable_ofReal.comp (Continuous.measurable (continuous_const.mul
            ((continuous_absBracket.comp (continuous_id.sub continuous_const)).rpow_const
              fun _ ↦ Or.inl (absBracket_ne_zero _))))
        have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (volume : Measure ℝ))
          Real.HolderConjugate.two_two hmeas_ker.aemeasurable
          (v.toXsb.aestronglyMeasurable_fourier 0).eNorm
        have hA : (∫⁻ τ : ℝ, ENNReal.ofReal (4 * absBracket (τ - 0) ^ (-1 : ℝ)) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) = ENNReal.ofReal (4 * Real.sqrt 2) := by
          have hsq (τ : ℝ) : ENNReal.ofReal (4 * absBracket (τ - 0) ^ (-1 : ℝ)) ^ (2 : ℝ) =
              ENNReal.ofReal 16 * ENNReal.ofReal (absBracket (τ - 0) ^ (-2 : ℝ)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg
              (mul_nonneg zero_le_four (absBracket_rpow_nonneg _ _)) (by norm_num : (0 : ℝ) ≤ 2),
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
            congr 1
            rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (absBracket _ ^ (-1 : ℝ)),
              ← Real.rpow_mul (absBracket_nonneg _)]
            norm_num
          simp_rw [hsq]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_absBracket_rpow_neg (p := 2) (by norm_num) 0,
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
            ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 * (2 / (2 - 1)))
              (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          congr 1; rw [show (16 : ℝ) * (2 / (2 - 1)) = (4 * Real.sqrt 2) ^ 2 by
            rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hB : (∫⁻ τ : ℝ, ‖v.fourier 0 τ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖v.toXsb‖ := by
          rw [← PeriodicXsb.periodicXsbENorm_fourier v.toXsb, periodicXsbENorm_def]
          have h1 : ∫⁻ τ : ℝ, ‖v.fourier 0 τ‖ₑ ^ (2 : ℝ) ≤
              ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) 0 τ) *
                ‖v.fourier 0 τ‖ₑ) ^ (2 : ℝ) := by
            refine lintegral_mono fun τ ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)
            have hw1 : (1 : ℝ) ≤ periodicXsbWeight α L s (1 / 2) 0 τ := by
              rw [periodicXsbWeight_apply, scaledFreqWeight_apply, scaledFreq_zero, japBracket_zero,
                Real.one_rpow, one_mul]
              exact Real.one_le_rpow (one_le_japBracket _) (by norm_num)
            calc ‖v.fourier 0 τ‖ₑ = 1 * ‖v.fourier 0 τ‖ₑ := (one_mul _).symm
              _ ≤ ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) 0 τ) * ‖v.fourier 0 τ‖ₑ := by
                  gcongr; exact ENNReal.one_le_ofReal.2 hw1
          have h2 := h1.trans (le_tsum (fun k : ℤ ↦ ∫⁻ τ : ℝ,
            (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k τ) *
              ‖v.fourier k τ‖ₑ) ^ (2 : ℝ)) 0)
          have hinv : ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ ^ (1 / 2 : ℝ) = 1 := by
            rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 h2piL.le)
                (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg h2piL.le _), Real.inv_rpow h2piL.le,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos h2piL _).ne', ENNReal.ofReal_one]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, hinv, one_mul]
          exact ENNReal.rpow_le_rpow h2 (by norm_num)
        calc ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ‖∫ τ : ℝ, (∫ t in Set.Icc (0 : ℝ) T,
                Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) * v.fourier 0 τ‖ₑ
            ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ∫⁻ τ : ℝ, ‖(∫ t in Set.Icc (0 : ℝ) T,
                  Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))) * v.fourier 0 τ‖ₑ := by
              gcongr; exact eNorm_integral_le_lintegral_eNorm _
          _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
                ((∫⁻ τ : ℝ, ENNReal.ofReal (4 * absBracket (τ - 0) ^ (-1 : ℝ)) ^ (2 : ℝ)) ^
                  (1 / 2 : ℝ) * (∫⁻ τ : ℝ, ‖v.fourier 0 τ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
              gcongr; exact hker_le.trans hcs
          _ ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ *
                (ENNReal.ofReal (4 * Real.sqrt 2) *
                  (ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (1 / 2 : ℝ)) *
                    ENNReal.ofReal ‖v.toXsb‖)) := by rw [hA]; gcongr
          _ = ENNReal.ofReal (M * ‖v.toXsb‖) := by
              dsimp only [M]
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      rw [← ofReal_norm] at hen
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le (norm_nonneg _))).1 hen
    have hcoeff_cont : Continuous (fun t : ℝ ↦ ((unitModeY α L s).evalTimeAt t).coeff 0) := by
      simp_rw [coeff_zero_unitModeY]
      refine continuous_const.mul (continuous_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
        (fun t ↦ (by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).aestronglyMeasurable)
        (fun t ↦ .of_forall fun τ ↦ by rw [norm_cexp_I_mul_mul_shift])
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (.of_forall fun τ ↦ by fun_prop))
    have hlower : T * (Real.cos 1 / Real.pi) ≤
        ‖∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0‖ := by
      have hcongr : ∫ t in Set.Icc (0 : ℝ) T, (v.evalTimeAt t).coeff 0 =
          ∫ t in Set.Icc (0 : ℝ) T, ((unitModeY α L s).evalTimeAt t).coeff 0 :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hv t ht]
      rw [hcongr]
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hcoeff_cont.integrableOn_Icc]
      have hconst : T * (Real.cos 1 / Real.pi) =
          ∫ _ in Set.Icc (0 : ℝ) T, Real.cos 1 / Real.pi := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
      rw [hconst]
      exact setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (Complex.continuous_re.comp hcoeff_cont).integrableOn_Icc measurableSet_Icc
        fun t ht ↦ re_coeff_unitModeY_ge α L s ⟨ht.1, ht.2.trans hT1⟩
    exact (hlower.trans hupper).trans_eq (mul_comm M ‖v.toXsb‖)
  refine ⟨timeShiftY α L s (-a) (unitModeY α L s), ?_⟩
  have hshift : restrictNormXHalf α L s 0 T (unitModeY α L s) =
      restrictNormXHalf α L s a (a + T) (timeShiftY α L s (-a) (unitModeY α L s)) := by
    rw [restrictNormXHalf_shift, show a + -a = 0 by ring, show a + T + -a = T by ring]
  have hmono : restrictNormXHalf α L s a (a + T) (timeShiftY α L s (-a) (unitModeY α L s)) ≤
      restrictNormXHalf α L s a b (timeShiftY α L s (-a) (unitModeY α L s)) :=
    restrictNormXHalf_mono (Set.Icc_subset_Icc_right (by linarith [min_le_left (b - a) 1])) _
  have hpos_lb : 0 < T * (Real.cos 1 / Real.pi) / M :=
    div_pos (mul_pos hT0 (div_pos hcos_pos Real.pi_pos)) hM_pos
  linarith

/-- Positive non-vacuity witness for `restrictNormY` on any nonempty interval $[a, b]$. -/
theorem exists_restrictNormY_pos (α L s : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∃ u : PeriodicY α L s, 0 < restrictNormY α L s a b u := by
  refine ⟨timeShiftY α L s (-a) (unitModeY α L s), ?_⟩
  have hle := norm_evalTimeAt_le_restrictNormY α L s a b
    (timeShiftY α L s (-a) (unitModeY α L s)) ⟨le_rfl, hab⟩
  rw [evalTimeAt_timeShiftY, add_neg_cancel] at hle
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcoeff_ne : ((unitModeY α L s).evalTimeAt 0).coeff 0 ≠ 0 := by
    have hre := re_coeff_unitModeY_ge α L s ⟨le_rfl, zero_le_one⟩
    intro h0; simp only [h0, Complex.zero_re] at hre; linarith [div_pos hcos_pos Real.pi_pos]
  have hnorm_pos : 0 < ‖(unitModeY α L s).evalTimeAt 0‖ :=
    norm_pos_iff.2 fun h0 ↦ hcoeff_ne (by simp [h0])
  have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
  nlinarith

end RestrictionNorms

end MeasureTheory
