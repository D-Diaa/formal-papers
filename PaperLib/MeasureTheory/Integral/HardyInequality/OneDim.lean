module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# One-Dimensional Classical Hardy Inequalities

Sharp one-dimensional classical Hardy averaging inequalities for `1 < p` in both extended
nonnegative (`ℝ≥0∞`) and real Bochner (`ℝ`) settings, on `(0, ∞)` and on finite intervals
`(0, b)` and `[0, 1]`, together with strict inequalities for nontrivial nonnegative functions in
`L^p` and explicit non-vacuity and constant-sharpness witnesses.

## Main declarations

- Averaging operators & API: `PaperLib.MeasureTheory.eHardyAverage`,
  `PaperLib.MeasureTheory.hardyAverage`, `PaperLib.MeasureTheory.eHardyAverage_def`,
  `PaperLib.MeasureTheory.hardyAverage_def`,
  `PaperLib.MeasureTheory.eHardyAverage_eq_inv_mul_lintegral`,
  `PaperLib.MeasureTheory.hardyAverage_eq_inv_mul_hardyOp`,
  `PaperLib.MeasureTheory.eHardyAverage_zero`, `PaperLib.MeasureTheory.eHardyAverage_of_nonpos`,
  `PaperLib.MeasureTheory.hardyAverage_zero`, `PaperLib.MeasureTheory.hardyAverage_of_zero`,
  `PaperLib.MeasureTheory.eHardyAverage_mono`, `PaperLib.MeasureTheory.eHardyAverage_mono_ae`,
  `PaperLib.MeasureTheory.eHardyAverage_congr_ae`,
  `PaperLib.MeasureTheory.measurable_eHardyAverage`,
  `PaperLib.MeasureTheory.enorm_hardyAverage_le_eHardyAverage_enorm`,
  `PaperLib.MeasureTheory.eHardyAverage_eq_lintegral_Ioo_unit`,
  `PaperLib.MeasureTheory.hardyAverage_eq_integral_Ioo_unit`
- Sharp `ℝ≥0∞` Hardy inequalities: `PaperLib.MeasureTheory.lintegral_eHardyAverage_rpow_le`,
  `PaperLib.MeasureTheory.lintegral_eHardyAverage_rpow_Ioo_le`,
  `PaperLib.MeasureTheory.lintegral_eHardyAverage_rpow_Icc_unit_le`
- Local integrability & Bochner Hardy inequalities:
  `PaperLib.MeasureTheory.integrableOn_Ioo_of_integrableOn_rpow_Ioi`,
  `PaperLib.MeasureTheory.integrableOn_Ioo_of_integrableOn_rpow_Ioo`,
  `PaperLib.MeasureTheory.integrableOn_hardyAverage_rpow_Ioi`,
  `PaperLib.MeasureTheory.integral_hardyAverage_rpow_Ioi_le`,
  `PaperLib.MeasureTheory.integrableOn_hardyAverage_rpow_Ioo`,
  `PaperLib.MeasureTheory.integral_hardyAverage_rpow_Ioo_le`
- Strict 1D Hardy inequalities: `PaperLib.MeasureTheory.integral_hardyAverage_rpow_Ioi_lt`,
  `PaperLib.MeasureTheory.integral_hardyAverage_rpow_Ioo_lt`
- Non-vacuity & sharpness witnesses:
  `PaperLib.MeasureTheory.integral_indicator_Ioo_unit_rpow_Ioo`,
  `PaperLib.MeasureTheory.integral_hardyAverage_indicator_Ioo_unit_rpow_Ioo`,
  `PaperLib.MeasureTheory.integral_hardyAverage_indicator_Ioo_unit_rpow_Ioi`,
  `PaperLib.MeasureTheory.hardyAverage_indicator_Ioo_unit_lt_Ioo`,
  `PaperLib.MeasureTheory.hardyAverage_indicator_Ioo_unit_lt_Ioi`,
  `PaperLib.MeasureTheory.exists_not_hardyAverage_rpow_Ioo_of_lt`,
  `PaperLib.MeasureTheory.exists_not_hardyAverage_rpow_Ioi_of_lt`

## Source correspondence

Standalone measure-theoretic module complementing
`PaperLib.MeasureTheory.Integral.TwoWeightHardy` with the sharp classical 1D Hardy constant
`(p / (p - 1)) ^ p` (`1 < p`) via Minkowski's integral inequality
(`TauCeti.lintegral_Lp_lintegral_le`), scaling `s = t * x`, and Hölder equality characterization
(`integral_abs_mul_eq_rpow_mul_rpow_iff_nonneg`).
-/

public section
namespace PaperLib.MeasureTheory
open Filter _root_.MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Classical Hardy Averaging Operators and Basic API -/

/-- Extended-nonnegative Hardy averaging operator `(A f)(x) = x⁻¹ * ∫⁻ s in (0, x), f s`. -/
noncomputable def eHardyAverage (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal x)⁻¹ * eHardyOp f x

/-- Real-valued Hardy averaging operator `(A f)(x) = x⁻¹ * ∫ s in 0..x, f s`. -/
noncomputable def hardyAverage (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x⁻¹ * ∫ s in (0 : ℝ)..x, f s

/-- Definitional unfolding of `eHardyAverage`. -/
theorem eHardyAverage_def (f : ℝ → ℝ≥0∞) (x : ℝ) :
    eHardyAverage f x = (ENNReal.ofReal x)⁻¹ * eHardyOp f x := by rfl

/-- Definitional unfolding of `hardyAverage`. -/
theorem hardyAverage_def (f : ℝ → ℝ) (x : ℝ) :
    hardyAverage f x = x⁻¹ * ∫ s in (0 : ℝ)..x, f s := by rfl

/-- Expresses `eHardyAverage` directly via the set Lebesgue integral on `(0, x)`. -/
theorem eHardyAverage_eq_inv_mul_lintegral (f : ℝ → ℝ≥0∞) (x : ℝ) :
    eHardyAverage f x = (ENNReal.ofReal x)⁻¹ * ∫⁻ s in Ioo 0 x, f s := by
  rw [eHardyAverage_def, eHardyOp_def]

/-- For `0 ≤ x`, expresses `hardyAverage` in terms of the half-line operator `hardyOp`. -/
theorem hardyAverage_eq_inv_mul_hardyOp (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hardyAverage f x = x⁻¹ * hardyOp f x := by
  rw [hardyAverage_def, hardyOp_def, intervalIntegral.integral_of_le hx,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

@[simp] theorem eHardyAverage_zero (x : ℝ) : eHardyAverage 0 x = 0 := by simp [eHardyAverage_def]

@[simp] theorem eHardyAverage_of_nonpos (f : ℝ → ℝ≥0∞) {x : ℝ} (hx : x ≤ 0) :
    eHardyAverage f x = 0 := by simp [eHardyAverage_def, eHardyOp_of_nonpos f hx]

@[simp] theorem hardyAverage_zero (x : ℝ) : hardyAverage 0 x = 0 := by simp [hardyAverage_def]

@[simp] theorem hardyAverage_of_zero (f : ℝ → ℝ) : hardyAverage f 0 = 0 := by
  simp [hardyAverage_def]

/-- Pointwise monotonicity of `eHardyAverage`. -/
theorem eHardyAverage_mono {f g : ℝ → ℝ≥0∞} (hfg : f ≤ g) (x : ℝ) :
    eHardyAverage f x ≤ eHardyAverage g x := by
  rw [eHardyAverage_def, eHardyAverage_def]; exact mul_le_mul_right (eHardyOp_mono hfg x) _

/-- Almost-everywhere monotonicity of `eHardyAverage` on `(0, ∞)`. -/
theorem eHardyAverage_mono_ae {f g : ℝ → ℝ≥0∞}
    (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s ≤ g s) (x : ℝ) :
    eHardyAverage f x ≤ eHardyAverage g x := by
  rw [eHardyAverage_def, eHardyAverage_def]; exact mul_le_mul_right (eHardyOp_mono_ae hfg x) _

/-- Almost-everywhere congruence of `eHardyAverage` on `(0, ∞)`. -/
theorem eHardyAverage_congr_ae {f g : ℝ → ℝ≥0∞}
    (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = g s) (x : ℝ) :
    eHardyAverage f x = eHardyAverage g x := by
  rw [eHardyAverage_def, eHardyAverage_def, eHardyOp_congr_ae hfg x]

/-- Measurability of `eHardyAverage f` for every `f : ℝ → ℝ≥0∞`. -/
theorem measurable_eHardyAverage (f : ℝ → ℝ≥0∞) : Measurable (eHardyAverage f) := by
  have hfun : eHardyAverage f = fun x ↦ (ENNReal.ofReal x)⁻¹ * eHardyOp f x :=
    funext (eHardyAverage_def f)
  rw [hfun]; exact ENNReal.measurable_ofReal.inv.mul (measurable_eHardyOp f)

/-- Extended-norm domination of `hardyAverage f x` by `eHardyAverage (fun s ↦ ‖f s‖ₑ) x`
for `0 ≤ x`. -/
theorem enorm_hardyAverage_le_eHardyAverage_enorm (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖hardyAverage f x‖ₑ ≤ eHardyAverage (fun s ↦ ‖f s‖ₑ) x := by
  rw [hardyAverage_eq_inv_mul_hardyOp f hx, eHardyAverage_def, eNorm_mul,
    Real.eNorm_eq_ofReal (inv_nonneg.mpr hx)]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [ENNReal.ofReal_inv_of_pos hx_pos]
    exact mul_le_mul_right (enorm_hardyOp_le_eHardyOp_enorm f x) _

private lemma image_mul_left_Ioo_zero {a b : ℝ} (ha : 0 < a) :
    (fun y : ℝ ↦ a * y) '' Ioo 0 b = Ioo 0 (a * b) := by
  ext s; refine ⟨fun ⟨_, ⟨hy0, hyb⟩, h⟩ ↦ h ▸ ⟨mul_pos ha hy0, mul_lt_mul_of_pos_left hyb ha⟩,
    fun ⟨hs0, hsab⟩ ↦ ⟨s / a, ⟨div_pos hs0 ha,
      (div_lt_iff₀ ha).mpr (by simpa [mul_comm] using hsab)⟩, mul_div_cancel₀ s ha.ne'⟩⟩

private lemma image_mul_right_Ioo_unit {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ ↦ t * x) '' Ioo 0 1 = Ioo 0 x := by
  simpa only [mul_comm, mul_one] using image_mul_left_Ioo_zero (b := 1) hx

private lemma image_mul_left_Ioi_zero {t : ℝ} (ht : 0 < t) :
    (fun x : ℝ ↦ t * x) '' Ioi (0 : ℝ) = Ioi 0 := by
  ext s; refine ⟨fun ⟨_, hx0, h⟩ ↦ h ▸ mul_pos ht hx0,
    fun hs0 ↦ ⟨s / t, div_pos hs0 ht, mul_div_cancel₀ s ht.ne'⟩⟩

/-- Scaling identity on `(0, ∞)`: for `0 < x`, `eHardyAverage f x = ∫⁻ t in (0, 1), f (t * x)`. -/
theorem eHardyAverage_eq_lintegral_Ioo_unit (f : ℝ → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    eHardyAverage f x = ∫⁻ t in Ioo 0 1, f (t * x) := by
  rw [eHardyAverage_eq_inv_mul_lintegral, ← image_mul_right_Ioo_unit hx,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t _ ↦ ((hasDerivAt_id' t).mul_const x).hasDerivWithinAt)
      (mul_left_injective₀ hx.ne').injOn f]
  simp_rw [one_mul, abs_of_pos hx]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Scaling identity on `(0, ∞)` for the real Hardy average: for `0 < x`,
`hardyAverage f x = ∫ t in (0, 1), f (t * x)`. -/
theorem hardyAverage_eq_integral_Ioo_unit (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    hardyAverage f x = ∫ t in Ioo 0 1, f (t * x) := by
  rw [hardyAverage_def, intervalIntegral.integral_of_le hx.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← image_mul_right_Ioo_unit hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ ((hasDerivAt_id' t).mul_const x).hasDerivWithinAt)
      (mul_left_injective₀ hx.ne').injOn f]
  simp_rw [one_mul, abs_of_pos hx, smul_eq_mul]
  rw [integral_const_mul, inv_mul_cancel_left₀ hx.ne']

/-! ### Section 2: Sharp `L^p` Hardy Inequalities in `ℝ≥0∞` -/

private lemma lintegral_Ioi_comp_mul_left (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in Ioi (0 : ℝ), g (t * x) = (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Ioi (0 : ℝ), g s := by
  have hsc : ∫⁻ s in Ioi (0 : ℝ), g s = ENNReal.ofReal t * ∫⁻ x in Ioi (0 : ℝ), g (t * x) := by
    conv_lhs => rw [← image_mul_left_Ioi_zero ht]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun x _ ↦ ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt)
      (mul_right_injective₀ ht.ne').injOn g]
    simp_rw [mul_one, abs_of_pos ht]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hsc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma ae_comp_mul_of_sub {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a : ℝ} (ha : a ≠ 0) (hst : ∀ x ∈ t, a * x ∈ s) {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict s, P y) : ∀ᵐ x ∂volume.restrict t, P (a * x) := by
  obtain ⟨N, hN_sub, _, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  set M := N ∩ s
  have hM_vol : volume M = 0 := by rwa [← Measure.restrict_apply' hs]
  rw [ae_iff, Measure.restrict_apply' ht]
  refine measure_mono_null (t := (fun x ↦ a * x) ⁻¹' M)
    (fun x ⟨hxP, hxt⟩ ↦ ⟨hN_sub hxP, hst x hxt⟩) ?_
  rw [Real.volume_preimage_mul_left ha, hM_vol, mul_zero]

private lemma ae_comp_mul_prod_Ioi_Ioo {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), P s) :
    ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      P (z.2 * z.1) := by
  obtain ⟨N, hN_sub, hN_m, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  set M := N ∩ Ioi (0 : ℝ)
  have hM_vol : volume M = 0 := by rwa [← Measure.restrict_apply' measurableSet_Ioi]
  set E : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ∈ Ioi (0 : ℝ) ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ z.2 * z.1 ∈ M}
  have hE_m : MeasurableSet E := (measurable_fst measurableSet_Ioi).inter
    ((measurable_snd measurableSet_Ioo).inter ((measurable_snd.mul measurable_fst)
      (hN_m.inter measurableSet_Ioi)))
  have hE_null :
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) E = 0 := by
    rw [Measure.prod_apply_symm hE_m]; refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine le_antisymm ?_ bot_le
    calc (volume.restrict (Ioi (0 : ℝ))) ((fun x ↦ (x, t)) ⁻¹' E)
        = volume ((fun x ↦ (x, t)) ⁻¹' E ∩ Ioi (0 : ℝ)) :=
          Measure.restrict_apply' measurableSet_Ioi
      _ ≤ volume ((fun x ↦ t * x) ⁻¹' M) := measure_mono fun _ h ↦ h.1.2.2
      _ = 0 := by rw [Real.volume_preimage_mul_left ht.1.ne', hM_vol, mul_zero]
  have hE_ae : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      z ∉ E := by rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hE_null
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo), hE_ae]
    with z hz1 hz2 hzE
  by_contra hnot; exact hzE ⟨hz1, hz2, hN_sub hnot, mul_pos hz2.1 hz1⟩

private lemma integral_Ioo_unit_rpow {r : ℝ} (hr : -1 < r) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ r = (r + 1)⁻¹ := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    _root_.integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith),
    sub_zero, one_div]

private lemma lintegral_Ioo_unit_rpow {p : ℝ} (hp : 1 < p) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / p))) = ENNReal.ofReal (p / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : -1 < -(1 / p) := by linarith [(div_lt_one hp0).mpr hp]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / p))) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' hr).1
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le _),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_Ioo_unit_rpow hr]
  congr 1; field_simp [hp0.ne', hp1.ne', show (-1 : ℝ) + p ≠ 0 by linarith]; ring

/-- **Sharp 1D classical Hardy inequality on `(0, ∞)` in `ℝ≥0∞`**:
for `1 < p` and any a.e. measurable `f : ℝ → ℝ≥0∞` on `(0, ∞)`, the `L^p` Lebesgue integral of
`eHardyAverage f` is bounded by `ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p`. -/
theorem lintegral_eHardyAverage_rpow_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi (0 : ℝ)))) :
    ∫⁻ x in Ioi (0 : ℝ), (eHardyAverage f x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi (0 : ℝ), f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set μ := volume.restrict (Ioi (0 : ℝ)); set ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hf_prod : AEMeasurable (Function.uncurry fun x t ↦ f (t * x)) (μ.prod ν) :=
    ⟨fun z ↦ hf.mk f (z.2 * z.1), hf.measurable_mk.comp (measurable_snd.mul measurable_fst),
      ae_comp_mul_prod_Ioi_Ioo hf.ae_eq_mk⟩
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := ν) hf_prod hp.le
  have hLHS : ∫⁻ x, (∫⁻ t, f (t * x) ∂ν) ^ p ∂μ = ∫⁻ x, (eHardyAverage f x) ^ p ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [eHardyAverage_eq_lintegral_Ioo_unit f hx]
  have hRHS : ∫⁻ t, (∫⁻ x, f (t * x) ^ p ∂μ) ^ (1 / p) ∂ν =
      ENNReal.ofReal (p / (p - 1)) * (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) := by
    have hcongr : ∫⁻ t, (∫⁻ x, f (t * x) ^ p ∂μ) ^ (1 / p) ∂ν =
        ∫⁻ t, ENNReal.ofReal (t ^ (-(1 / p))) * (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [lintegral_Ioi_comp_mul_left (fun s ↦ f s ^ p) ht.1,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le]
      congr 1; rw [← ENNReal.ofReal_inv_of_pos ht.1,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr ht.1), Real.inv_rpow ht.1.le,
        Real.rpow_neg ht.1.le]
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 / p))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
    rw [hcongr, lintegral_mul_const _ hm, lintegral_Ioo_unit_rpow hp]
  rw [hLHS, hRHS, one_div, ENNReal.rpow_inv_le_iff hp0,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos (div_pos hp0 hp1),
    ENNReal.rpow_inv_rpow hp0.ne'] at hmink
  exact hmink

private lemma lintegral_eHardyAverage_rpow_Ioo_unit_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫⁻ x in Ioo (0 : ℝ) 1, (eHardyAverage f x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioo (0 : ℝ) 1, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let g : ℝ → ℝ≥0∞ := (Ioo 0 1).indicator f
  have hg_m : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    ((aemeasurable_indicator_iff measurableSet_Ioo).mpr hf).mono_measure Measure.restrict_le_self
  have hLHS : ∫⁻ x in Ioo (0 : ℝ) 1, (eHardyAverage f x) ^ p ≤
      ∫⁻ x in Ioi (0 : ℝ), (eHardyAverage g x) ^ p := by
    calc ∫⁻ x in Ioo (0 : ℝ) 1, (eHardyAverage f x) ^ p
        = ∫⁻ x in Ioo (0 : ℝ) 1, (eHardyAverage g x) ^ p := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          congr 1; rw [eHardyAverage_eq_inv_mul_lintegral, eHardyAverage_eq_inv_mul_lintegral]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
            (indicator_of_mem (⟨hs.1, hs.2.trans hx.2⟩ : s ∈ Ioo 0 1) f).symm
      _ ≤ ∫⁻ x in Ioi (0 : ℝ), (eHardyAverage g x) ^ p := lintegral_mono_set Ioo_subset_Ioi_self
  have hRHS : ∫⁻ x in Ioi (0 : ℝ), g x ^ p = ∫⁻ x in Ioo (0 : ℝ) 1, f x ^ p := by
    have hpow : (fun x ↦ g x ^ p) = (Ioo 0 1).indicator (fun x ↦ f x ^ p) := by
      ext x; by_cases hx : x ∈ Ioo 0 1 <;> simp [g, hx, ENNReal.zero_rpow_of_pos hp0]
    rw [hpow, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
  exact hLHS.trans ((lintegral_eHardyAverage_rpow_le hp hg_m).trans_eq (by rw [hRHS]))

/-- **Sharp 1D classical Hardy inequality on `(0, b)` in `ℝ≥0∞`**:
for `1 < p`, `0 < b`, and any a.e. measurable `f : ℝ → ℝ≥0∞` on `(0, b)`. -/
theorem lintegral_eHardyAverage_rpow_Ioo_le {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioo 0 b))) :
    ∫⁻ x in Ioo 0 b, (eHardyAverage f x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioo 0 b, f x ^ p := by
  let f_b : ℝ → ℝ≥0∞ := fun y ↦ f (b * y)
  have hfb_m : AEMeasurable f_b (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨fun y ↦ hf.mk f (b * y), hf.measurable_mk.comp (measurable_const_mul b),
      ae_comp_mul_of_sub measurableSet_Ioo measurableSet_Ioo hb.ne'
        (fun _ hy ↦ ⟨mul_pos hb hy.1, by simpa using mul_lt_mul_of_pos_left hy.2 hb⟩) hf.ae_eq_mk⟩
  have hsc (g : ℝ → ℝ≥0∞) :
      ∫⁻ x in Ioo 0 b, g x = ENNReal.ofReal b * ∫⁻ y in Ioo (0 : ℝ) 1, g (b * y) := by
    rw [← mul_one b, ← image_mul_left_Ioo_zero hb,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun y _ ↦ ((hasDerivAt_id' y).const_mul b).hasDerivWithinAt)
        (mul_right_injective₀ hb.ne').injOn g]
    simp_rw [mul_one, abs_of_pos hb]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hsc (fun x ↦ (eHardyAverage f x) ^ p), hsc (fun x ↦ f x ^ p), mul_left_comm]
  have hL_eq : ∫⁻ y in Ioo (0 : ℝ) 1, (eHardyAverage f (b * y)) ^ p =
      ∫⁻ y in Ioo (0 : ℝ) 1, (eHardyAverage f_b y) ^ p := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    congr 1; rw [eHardyAverage_eq_lintegral_Ioo_unit f (mul_pos hb hy.1),
      eHardyAverage_eq_lintegral_Ioo_unit f_b hy.1]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp only [f_b]; ring_nf
  rw [hL_eq]; exact mul_le_mul_right (lintegral_eHardyAverage_rpow_Ioo_unit_le hp hfb_m) _

/-- **Sharp 1D classical Hardy inequality on `[0, 1]` in `ℝ≥0∞`**. -/
theorem lintegral_eHardyAverage_rpow_Icc_unit_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Icc 0 1))) :
    ∫⁻ x in Icc (0 : ℝ) 1, (eHardyAverage f x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Icc (0 : ℝ) 1, f x ^ p := by
  have hrest : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [← hrest] at hf ⊢; exact lintegral_eHardyAverage_rpow_Ioo_unit_le hp hf

/-! ### Section 3: Local Integrability and Bochner `L^p` Hardy Inequalities -/

private lemma aestronglyMeasurable_of_nonneg_rpow {s : Set ℝ} {f : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hf_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) s) : AEStronglyMeasurable f (volume.restrict s) :=
  ((hf_Lp.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).congr
    (hf_nn.mono fun _ hx ↦ Real.rpow_rpow_inv hx hp0.ne')).aestronglyMeasurable

private lemma integrableOn_Ioo_of_nonneg_rpow_sub {s : Set ℝ} {x : ℝ} (hx : Ioo 0 x ⊆ s)
    {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} (hf_nn : ∀ᵐ y ∂volume.restrict s, 0 ≤ f y)
    (hf_Lp : IntegrableOn (fun y ↦ f y ^ p) s) : IntegrableOn f (Ioo 0 x) := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [Ioo_eq_empty_of_le hx0]; exact integrableOn_empty
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 x)) :=
    (aestronglyMeasurable_of_nonneg_rpow (zero_lt_one.trans hp) hf_nn hf_Lp).mono_set hx
  have hf_abs_Lp : IntegrableOn (fun y ↦ |f y| ^ p) (Ioo 0 x) :=
    (hf_Lp.mono_set hx).congr ((ae_restrict_of_ae_restrict_of_subset hx hf_nn).mono fun y hy ↦ by
      dsimp only; rw [abs_of_nonneg hy])
  have h1_Lp : IntegrableOn (fun _ : ℝ ↦ |(1 : ℝ)| ^ (p / (p - 1))) (Ioo 0 x) :=
    integrableOn_const (by simp)
  exact (integrable_abs_mul_of_integrable_rpow (.conjExponent hp) hf_m aestronglyMeasurable_const
    hf_abs_Lp h1_Lp).mono' hf_m (Eventually.of_forall fun y ↦ by simp)

/-- Automatic local integrability on `(0, x)` for nonnegative functions in `L^p(0, ∞)`
(`1 < p`). -/
theorem integrableOn_Ioo_of_integrableOn_rpow_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) (x : ℝ) : IntegrableOn f (Ioo 0 x) :=
  integrableOn_Ioo_of_nonneg_rpow_sub Ioo_subset_Ioi_self hp hf_nn hf_Lp

/-- Automatic `L^1` integrability on `(0, b)` for nonnegative functions in `L^p(0, b)`
(`1 < p`). -/
theorem integrableOn_Ioo_of_integrableOn_rpow_Ioo {p b : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) : IntegrableOn f (Ioo 0 b) :=
  integrableOn_Ioo_of_nonneg_rpow_sub Subset.rfl hp hf_nn hf_Lp

private lemma hardyAverage_nonneg_of_sub {s : Set ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ y ∂volume.restrict s, 0 ≤ f y) {x : ℝ} (hx0 : 0 ≤ x) (hx_sub : Ioo 0 x ⊆ s) :
    0 ≤ hardyAverage f x := by
  rw [hardyAverage_eq_inv_mul_hardyOp f hx0, hardyOp_def]
  exact mul_nonneg (inv_nonneg.mpr hx0)
    (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hx_sub hf_nn))

private lemma ofReal_hardyAverage_eq_eHardyAverage {s : Set ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ y ∂volume.restrict s, 0 ≤ f y) {x : ℝ} (hx0 : 0 ≤ x) (hx_sub : Ioo 0 x ⊆ s)
    (hf_int : IntegrableOn f (Ioo 0 x)) :
    ENNReal.ofReal (hardyAverage f x) = eHardyAverage (fun y ↦ ENNReal.ofReal (f y)) x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rw [hardyAverage_eq_inv_mul_hardyOp f hx0, hardyOp_def, eHardyAverage_eq_inv_mul_lintegral,
    ENNReal.ofReal_mul (inv_nonneg.mpr hx0), ENNReal.ofReal_inv_of_pos hx_pos,
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_ae_restrict_of_subset hx_sub hf_nn)]

private lemma aestronglyMeasurable_hardyAverage_of_sub {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ)) (hs_down : ∀ x ∈ s, Ioo 0 x ⊆ s) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ y ∂volume.restrict s, 0 ≤ f y) (hf_loc : ∀ x ∈ s, IntegrableOn f (Ioo 0 x)) :
    AEStronglyMeasurable (hardyAverage f) (volume.restrict s) := by
  have hm : Measurable fun x ↦ (eHardyAverage (fun y ↦ ENNReal.ofReal (f y)) x).toReal :=
    (measurable_eHardyAverage _).ennreal_toReal
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [← ofReal_hardyAverage_eq_eHardyAverage hf_nn (hs_pos hx).le (hs_down x hx) (hf_loc x hx),
    ENNReal.toReal_ofReal (hardyAverage_nonneg_of_sub hf_nn (hs_pos hx).le (hs_down x hx))]

private lemma integrableOn_hardyAverage_rpow_of_sub {s : Set ℝ} (hs : MeasurableSet s)
    (hs_pos : s ⊆ Ioi (0 : ℝ)) (hs_down : ∀ x ∈ s, Ioo 0 x ⊆ s) {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) s) (hf_loc : ∀ x ∈ s, IntegrableOn f (Ioo 0 x))
    (h_enn : ∫⁻ x in s, (eHardyAverage (fun y ↦ ENNReal.ofReal (f y)) x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in s, (ENNReal.ofReal (f x)) ^ p) :
    IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) s ∧
      ∫ x in s, (hardyAverage f x) ^ p ≤ (p / (p - 1)) ^ p * ∫ x in s, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc_nn : 0 ≤ (p / (p - 1)) ^ p := Real.rpow_nonneg (div_pos hp0 (sub_pos.mpr hp)).le p
  have hF_m : AEStronglyMeasurable (fun x ↦ (hardyAverage f x) ^ p) (volume.restrict s) :=
    ((aestronglyMeasurable_hardyAverage_of_sub hs hs_pos hs_down hf_nn
      hf_loc).aemeasurable.pow_const p).aestronglyMeasurable
  have hf_enn_eq : ∫⁻ x in s, (ENNReal.ofReal (f x)) ^ p = ENNReal.ofReal (∫ x in s, f x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_Lp (hf_nn.mono fun x hx ↦ Real.rpow_nonneg hx p)]
    exact lintegral_congr_ae (hf_nn.mono fun x hx ↦ by
      dsimp only; rw [ENNReal.ofReal_rpow_of_nonneg hx hp0.le])
  have hF_ofReal : ∫⁻ x in s, ENNReal.ofReal ((hardyAverage f x) ^ p) =
      ∫⁻ x in s, (eHardyAverage (fun y ↦ ENNReal.ofReal (f y)) x) ^ p := by
    refine setLIntegral_congr_fun hs fun x hx ↦ ?_
    have hnn := hardyAverage_nonneg_of_sub hf_nn (hs_pos hx).le (hs_down x hx)
    rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp0.le,
      ofReal_hardyAverage_eq_eHardyAverage hf_nn (hs_pos hx).le (hs_down x hx) (hf_loc x hx)]
  have hF_fin : HasFiniteIntegral (fun x ↦ (hardyAverage f x) ^ p) (volume.restrict s) := by
    rw [HasFiniteIntegral, show ∫⁻ x in s, ‖(hardyAverage f x) ^ p‖ₑ =
        ∫⁻ x in s, ENNReal.ofReal ((hardyAverage f x) ^ p) from
      setLIntegral_congr_fun hs fun x hx ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg
        (hardyAverage_nonneg_of_sub hf_nn (hs_pos hx).le (hs_down x hx)) p), hF_ofReal]
    exact h_enn.trans_lt (by
      rw [hf_enn_eq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hF_int : IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) s := ⟨hF_m, hF_fin⟩
  refine ⟨hF_int, ?_⟩
  have hF_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ (hardyAverage f x) ^ p :=
    (ae_restrict_mem hs).mono fun x hx ↦
      Real.rpow_nonneg (hardyAverage_nonneg_of_sub hf_nn (hs_pos hx).le (hs_down x hx)) p
  have hf_int_nn : 0 ≤ ∫ x in s, f x ^ p :=
    integral_nonneg_of_ae (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx p)
  have h_ofReal : ENNReal.ofReal (∫ x in s, (hardyAverage f x) ^ p) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ x in s, f x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int hF_nn, hF_ofReal, ENNReal.ofReal_mul hc_nn,
      ← hf_enn_eq]; exact h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_nn hf_int_nn)).mp h_ofReal

private lemma hardyAverage_rpow_of_sub_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) :
    IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p ≤
        (p / (p - 1)) ^ p * ∫ x in Ioi (0 : ℝ), f x ^ p :=
  integrableOn_hardyAverage_rpow_of_sub measurableSet_Ioi Subset.rfl
    (fun _ _ ↦ Ioo_subset_Ioi_self) hp hf_nn hf_Lp
    (fun x _ ↦ integrableOn_Ioo_of_integrableOn_rpow_Ioi hp hf_nn hf_Lp x)
    (lintegral_eHardyAverage_rpow_le hp (aestronglyMeasurable_of_nonneg_rpow
      (zero_lt_one.trans hp) hf_nn hf_Lp).aemeasurable.ennreal_ofReal)

private lemma hardyAverage_rpow_of_sub_Ioo {p b : ℝ} (hp : 1 < p) (hb : 0 < b) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) :
    IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) (Ioo 0 b) ∧
      ∫ x in Ioo 0 b, (hardyAverage f x) ^ p ≤
        (p / (p - 1)) ^ p * ∫ x in Ioo 0 b, f x ^ p :=
  integrableOn_hardyAverage_rpow_of_sub measurableSet_Ioo Ioo_subset_Ioi_self
    (fun _ hx ↦ Ioo_subset_Ioo_right hx.2.le) hp hf_nn hf_Lp
    (fun _ hx ↦ (integrableOn_Ioo_of_integrableOn_rpow_Ioo hp hf_nn hf_Lp).mono_set
      (Ioo_subset_Ioo_right hx.2.le))
    (lintegral_eHardyAverage_rpow_Ioo_le hp hb (aestronglyMeasurable_of_nonneg_rpow
      (zero_lt_one.trans hp) hf_nn hf_Lp).aemeasurable.ennreal_ofReal)

/-- **Automatic `L^p` integrability of the Hardy average on `(0, ∞)`** (`1 < p`). -/
theorem integrableOn_hardyAverage_rpow_Ioi {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) :
    IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) (Ioi 0) :=
  (hardyAverage_rpow_of_sub_Ioi hp hf_nn hf_Lp).1

/-- **Sharp 1D classical Bochner Hardy inequality on `(0, ∞)`** (`1 < p`). -/
theorem integral_hardyAverage_rpow_Ioi_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p ≤
      (p / (p - 1)) ^ p * ∫ x in Ioi (0 : ℝ), f x ^ p :=
  (hardyAverage_rpow_of_sub_Ioi hp hf_nn hf_Lp).2

/-- **Automatic `L^p` integrability of the Hardy average on `(0, b)`** (`1 < p`, `0 < b`). -/
theorem integrableOn_hardyAverage_rpow_Ioo {p b : ℝ} (hp : 1 < p) (hb : 0 < b) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) :
    IntegrableOn (fun x ↦ (hardyAverage f x) ^ p) (Ioo 0 b) :=
  (hardyAverage_rpow_of_sub_Ioo hp hb hf_nn hf_Lp).1

/-- **Sharp 1D classical Bochner Hardy inequality on `(0, b)`** (`1 < p`, `0 < b`). -/
theorem integral_hardyAverage_rpow_Ioo_le {p b : ℝ} (hp : 1 < p) (hb : 0 < b) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) :
    ∫ x in Ioo 0 b, (hardyAverage f x) ^ p ≤
      (p / (p - 1)) ^ p * ∫ x in Ioo 0 b, f x ^ p :=
  (hardyAverage_rpow_of_sub_Ioo hp hb hf_nn hf_Lp).2

/-! ### Section 4: Strict Classical 1D Hardy Inequalities (`1 < p`) -/

private lemma integrableOn_Ioi_comp_mul_left {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ioi (0 : ℝ))) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ h (t * x)) (Ioi (0 : ℝ)) := by
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt)
    (mul_right_injective₀ ht.ne').injOn h).mp (by rwa [image_mul_left_Ioi_zero ht])
  exact (h1.const_mul t⁻¹).congr (Eventually.of_forall fun x ↦ by
    simp only [mul_one, abs_of_pos ht, smul_eq_mul, inv_mul_cancel_left₀ ht.ne'])

private lemma integral_Ioi_comp_mul_left (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), h (t * x) = t⁻¹ * ∫ s in Ioi (0 : ℝ), h s := by
  conv_rhs => rw [← image_mul_left_Ioi_zero ht]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ ↦ ((hasDerivAt_id' x).const_mul t).hasDerivWithinAt)
    (mul_right_injective₀ ht.ne').injOn h]
  simp_rw [mul_one, abs_of_pos ht, smul_eq_mul]
  rw [integral_const_mul, inv_mul_cancel_left₀ ht.ne']

private lemma exists_two_lt_of_ae_Ioo_unit {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), P t) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ P a ∧ P b := by
  have hne : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun m : Measure ℝ ↦ m univ) h0; simp at this
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨hne⟩
  obtain ⟨t₁, ht₁P, ht₁m⟩ := (hP.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hne_t₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), t ≠ t₁ := by
    rw [ae_iff]
    exact measure_mono_null (fun t ht ↦ show t ∈ ({t₁} : Set ℝ) from not_not.mp ht)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton t₁)) bot_le)
  obtain ⟨t₂, ht₂P, ht₂m, ht₂ne⟩ :=
    (hP.and ((ae_restrict_mem measurableSet_Ioo).and hne_t₁)).exists
  rcases lt_or_gt_of_ne ht₂ne with hlt | hlt
  · exact ⟨t₂, t₁, ht₂m.1, hlt, ht₁m.2, ht₂P, ht₁P⟩
  · exact ⟨t₁, t₂, ht₁m.1, hlt, ht₂m.2, ht₁P, ht₂P⟩

private lemma integral_Ioi_eq_zero_of_scale_invariant {f : ℝ → ℝ} {p α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf_Lp : IntegrableOn (fun y ↦ f y ^ p) (Ioi 0))
    (h_scale : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), f (α * y) ^ p = α⁻¹ * f y ^ p) :
    ∫ y in Ioi (0 : ℝ), f y ^ p = 0 := by
  let Φ : ℝ → ℝ := fun x ↦ ∫ y in Ioo 0 x, f y ^ p
  have hΦ_step : ∀ z : ℝ, 0 < z → Φ (α * z) = Φ z := fun z _ ↦ by
    dsimp only [Φ]
    rw [← image_mul_left_Ioo_zero hα0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w _ ↦ ((hasDerivAt_id' w).const_mul α).hasDerivWithinAt)
      (mul_right_injective₀ hα0.ne').injOn (fun y ↦ f y ^ p)]
    simp_rw [mul_one, abs_of_pos hα0, smul_eq_mul]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h_scale).mono
      fun w hw ↦ by dsimp only; rw [hw, mul_inv_cancel_left₀ hα0.ne'])
  have hΦ_pow : ∀ (n : ℕ) {x : ℝ}, 0 < x → Φ (α ^ n * x) = Φ x := by
    intro n; induction n with
    | zero => intro x _; simp
    | succ n ih =>
        intro x hx; rw [pow_succ', mul_assoc, hΦ_step _ (mul_pos (pow_pos hα0 n) hx), ih hx]
  have hΦ_zero : ∀ {x : ℝ}, 0 < x → Φ x = 0 := fun {x} hx ↦ by
    have hlim := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun n y ↦ (Ioo 0 (α ^ n * x)).indicator (fun y ↦ f y ^ p) y) (f := fun _ ↦ (0 : ℝ))
      (fun y ↦ ‖f y ^ p‖) (fun _ ↦ hf_Lp.aestronglyMeasurable.indicator measurableSet_Ioo)
      hf_Lp.norm (fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hα_lim : Tendsto (fun n : ℕ ↦ α ^ n * x) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const x
        refine tendsto_const_nhds.congr' ((hα_lim.eventually (gt_mem_nhds hy)).mono fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_notMem (fun (hmem : y ∈ Ioo 0 (α ^ n * x)) ↦ (hmem.2.trans hn).false)])
    have hconst : (fun n : ℕ ↦ ∫ y in Ioi (0 : ℝ),
        (Ioo 0 (α ^ n * x)).indicator (fun y ↦ f y ^ p) y) = fun _ ↦ Φ x := by
      ext n; rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
      exact hΦ_pow n hx
    simpa [hconst] using hlim
  have hlim_top := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n y ↦ (Ioo 0 ((n : ℝ) + 1)).indicator (fun y ↦ f y ^ p) y) (f := fun y ↦ f y ^ p)
    (fun y ↦ ‖f y ^ p‖) (fun _ ↦ hf_Lp.aestronglyMeasurable.indicator measurableSet_Ioo)
    hf_Lp.norm (fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      obtain ⟨N, hN⟩ := exists_nat_gt y
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have hlt : y < (n : ℝ) + 1 :=
        hN.trans_le (by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn])
      dsimp only; rw [indicator_of_mem (⟨hy, hlt⟩ : y ∈ Ioo 0 ((n : ℝ) + 1))])
  have hzero : (fun n : ℕ ↦ ∫ y in Ioi (0 : ℝ),
      (Ioo 0 ((n : ℝ) + 1)).indicator (fun y ↦ f y ^ p) y) = fun _ ↦ 0 := by
    ext n; rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    exact hΦ_zero (by positivity)
  exact (by simpa [hzero] using hlim_top : (0 : ℝ) = ∫ y in Ioi (0 : ℝ), f y ^ p).symm

private lemma hardyAverage_comp_mul_Ioi_holder_aux {p t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) :
    AEStronglyMeasurable (fun x ↦ f (t * x)) (volume.restrict (Ioi (0 : ℝ))) ∧
      Integrable (fun x ↦ |f (t * x)| ^ p) (volume.restrict (Ioi (0 : ℝ))) ∧
      ∫ x in Ioi (0 : ℝ), |f (t * x)| ^ p = t⁻¹ * ∫ x in Ioi (0 : ℝ), f x ^ p := by
  have hft_nn := ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioi ht.ne'
    (fun _ hx ↦ mul_pos ht hx) hf_nn
  refine ⟨⟨fun x ↦ hf_m.mk f (t * x),
      hf_m.stronglyMeasurable_mk.comp_measurable (measurable_const_mul t),
      ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioi ht.ne'
        (fun _ hx ↦ mul_pos ht hx) hf_m.ae_eq_mk⟩, ?_, ?_⟩
  · exact (integrableOn_Ioi_comp_mul_left hf_Lp ht).congr
      (hft_nn.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])
  · rw [← integral_Ioi_comp_mul_left (fun s ↦ f s ^ p) ht]
    exact integral_congr_ae (hft_nn.mono fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx])

private lemma scale_relation_of_holder_equality {p t : ℝ} (hp : 1 < p) (ht : 0 < t)
    {f g : ℝ → ℝ} (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0)) (hf_pos : 0 < ∫ x in Ioi (0 : ℝ), f x ^ p)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hgq : Integrable (fun x ↦ |g x| ^ (p / (p - 1))) (volume.restrict (Ioi (0 : ℝ))))
    (hIF_pos : 0 < ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p)
    (hg_eq : ∀ x ∈ Ioi (0 : ℝ), |g x| ^ (p / (p - 1)) = (hardyAverage f x) ^ p)
    (h_eq : ∫ x in Ioi (0 : ℝ), |f (t * x) * g x| =
      t ^ (-(1 / p)) * ((∫ x in Ioi (0 : ℝ), f x ^ p) ^ (1 / p) *
        (∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p) ^ (1 / (p / (p - 1))))) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), t * f (t * x) ^ p =
      ((∫ x in Ioi (0 : ℝ), f x ^ p) / (∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p)) *
        (hardyAverage f x) ^ p := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set I_f := ∫ x in Ioi (0 : ℝ), f x ^ p; set I_F := ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p
  have hpq : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  obtain ⟨hft_m, hft_Lp, hft_int⟩ := hardyAverage_comp_mul_Ioi_holder_aux ht hf_nn hf_m hf_Lp
  have hIg_eq : ∫ x in Ioi (0 : ℝ), |g x| ^ (p / (p - 1)) = I_F :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hg_eq)
  have hHold_eq : ∫ x in Ioi (0 : ℝ), |f (t * x) * g x| =
      (∫ x in Ioi (0 : ℝ), |f (t * x)| ^ p) ^ (1 / p) *
        (∫ x in Ioi (0 : ℝ), |g x| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
    rw [h_eq, hft_int, hIg_eq, Real.mul_rpow (inv_nonneg.mpr ht.le) hf_pos.le,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, mul_assoc]
  obtain ⟨A, B, hA, _, hAB, hae⟩ :=
    (integral_abs_mul_eq_rpow_mul_rpow_iff_nonneg hpq hft_m hg_m hft_Lp hgq).mp hHold_eq
  have hae' : ∀ᵐ x ∂μ, A * f (t * x) ^ p = B * (hardyAverage f x) ^ p := by
    filter_upwards [hae, ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioi ht.ne'
      (fun _ hx ↦ mul_pos ht hx) hf_nn, ae_restrict_mem measurableSet_Ioi] with x hx hfx hx0
    rwa [abs_of_nonneg hfx, hg_eq x hx0] at hx
  have hint_eq : A * (t⁻¹ * I_f) = B * I_F := by
    calc A * (t⁻¹ * I_f) = ∫ x, A * f (t * x) ^ p ∂μ := by
          rw [integral_const_mul, ← integral_Ioi_comp_mul_left (fun s ↦ f s ^ p) ht]
      _ = ∫ x, B * (hardyAverage f x) ^ p ∂μ := integral_congr_ae hae'
      _ = B * I_F := integral_const_mul B _
  have hA_ne : A ≠ 0 := fun hA0 ↦ by
    rw [hA0, zero_mul] at hint_eq
    exact hAB (Prod.ext hA0 ((mul_eq_zero.mp hint_eq.symm).resolve_right hIF_pos.ne'))
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA_ne)
  filter_upwards [hae'] with x hx
  calc t * f (t * x) ^ p = (t / A) * (A * f (t * x) ^ p) := by field_simp [hA_pos.ne']
    _ = ((t * B) / A) * (hardyAverage f x) ^ p := by rw [hx]; ring
    _ = (I_f / I_F) * (hardyAverage f x) ^ p := by
        congr 1; field_simp [hA_pos.ne', hIF_pos.ne']
        have ht_mul : A * I_f = t * B * I_F := by field_simp [ht.ne'] at hint_eq; linarith
        linarith

/-- **Strict 1D classical Hardy inequality on `(0, ∞)`**: for `1 < p` and any nonnegative
`f` on `(0, ∞)` with `f ^ p ∈ L^1(0, ∞)` and `0 < ∫ x in (0, ∞), f x ^ p`, strict inequality
`∫ x in (0, ∞), (hardyAverage f x) ^ p < (p / (p - 1)) ^ p * ∫ x in (0, ∞), f x ^ p` holds. -/
theorem integral_hardyAverage_rpow_Ioi_lt {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioi 0))
    (hf_pos : 0 < ∫ x in Ioi (0 : ℝ), f x ^ p) :
    ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p <
      (p / (p - 1)) ^ p * ∫ x in Ioi (0 : ℝ), f x ^ p := by
  refine lt_of_le_of_ne (integral_hardyAverage_rpow_Ioi_le hp hf_nn hf_Lp) fun heq ↦ ?_
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q := p / (p - 1); have hpq : p.HolderConjugate q := .conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  set μ := volume.restrict (Ioi (0 : ℝ)); set ν := volume.restrict (Ioo (0 : ℝ) 1)
  set F : ℝ → ℝ := hardyAverage f; set g : ℝ → ℝ := fun x ↦ F x ^ (p - 1)
  set I_f := ∫ x, f x ^ p ∂μ; set I_F := ∫ x, F x ^ p ∂μ
  have hIF_pos : 0 < I_F := heq ▸ mul_pos (Real.rpow_pos_of_pos hq0 p) hf_pos
  have hf_m : AEStronglyMeasurable f μ := aestronglyMeasurable_of_nonneg_rpow hp0 hf_nn hf_Lp
  have hf_loc := integrableOn_Ioo_of_integrableOn_rpow_Ioi hp hf_nn hf_Lp
  have hF_int := integrableOn_hardyAverage_rpow_Ioi hp hf_nn hf_Lp
  have hF_m : AEStronglyMeasurable F μ := aestronglyMeasurable_hardyAverage_of_sub measurableSet_Ioi
    Subset.rfl (fun _ _ ↦ Ioo_subset_Ioi_self) hf_nn (fun x _ ↦ hf_loc x)
  have hF_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F x := fun x hx ↦
    hardyAverage_nonneg_of_sub hf_nn hx.le Ioo_subset_Ioi_self
  have hg_m : AEStronglyMeasurable g μ := (hF_m.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
  have hg_eq : ∀ x ∈ Ioi (0 : ℝ), |g x| ^ q = F x ^ p := fun x hx ↦ by
    dsimp only [g, q]; rw [abs_of_nonneg (Real.rpow_nonneg (hF_nn x hx) _),
      ← Real.rpow_mul (hF_nn x hx), show (p - 1) * (p / (p - 1)) = p by field_simp [hp1.ne']]
  have hgq : Integrable (fun x ↦ |g x| ^ q) μ :=
    hF_int.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hg_eq x hx).symm)
  have hF_mul_g : ∀ x ∈ Ioi (0 : ℝ), F x * g x = F x ^ p := fun x hx ↦ by
    change F x * F x ^ (p - 1) = F x ^ p; nth_rw 1 [← Real.rpow_one (F x)]
    rw [← Real.rpow_add' (hF_nn x hx) (by linarith), add_sub_cancel]
  have hf_prod : AEStronglyMeasurable (Function.uncurry fun x t ↦ f (t * x)) (μ.prod ν) :=
    ⟨fun z ↦ hf_m.mk f (z.2 * z.1),
      hf_m.stronglyMeasurable_mk.comp_measurable (measurable_snd.mul measurable_fst),
      ae_comp_mul_prod_Ioi_Ioo hf_m.ae_eq_mk⟩
  have hH_m : AEStronglyMeasurable (Function.uncurry fun x t ↦ f (t * x) * g x) (μ.prod ν) :=
    (hf_prod.mul hg_m.comp_fst).congr (Eventually.of_forall fun _ ↦ rfl)
  have hH_int : Integrable (Function.uncurry fun x t ↦ f (t * x) * g x) (μ.prod ν) := by
    refine (integrable_prod_iff hH_m).mpr ⟨?_, hF_int.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ ((hasDerivAt_id' t).mul_const x).hasDerivWithinAt)
        (mul_left_injective₀ hx.ne').injOn f).mp
        (by rw [image_mul_right_Ioo_unit hx]; exact hf_loc x)
      have h2 : Integrable (fun t ↦ f (t * x)) ν :=
        (h1.const_mul x⁻¹).congr (Eventually.of_forall fun t ↦ by
          simp only [one_mul, abs_of_pos hx, smul_eq_mul, inv_mul_cancel_left₀ hx.ne'])
      simpa only [Function.uncurry_apply_pair] using h2.mul_const (g x)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hft_nn : ∀ᵐ t ∂ν, 0 ≤ f (t * x) := by
        simpa only [mul_comm x] using ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioo
          hx.ne' (fun _ ht ↦ mul_pos hx ht.1) hf_nn
      have h_eq : ∫ t, ‖f (t * x) * g x‖ ∂ν = ∫ t, f (t * x) * g x ∂ν :=
        integral_congr_ae (hft_nn.mono fun t ht ↦
          Real.norm_of_nonneg (mul_nonneg ht (Real.rpow_nonneg (hF_nn x hx) _)))
      simp only [Function.uncurry_apply_pair]
      rw [h_eq, integral_mul_const, ← hardyAverage_eq_integral_Ioo_unit f hx]
      exact (hF_mul_g x hx).symm
  have hswap : I_F = ∫ t, ∫ x, f (t * x) * g x ∂μ ∂ν := by
    calc I_F = ∫ x, F x * g x ∂μ := integral_congr_ae
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hF_mul_g x hx).symm)
      _ = ∫ x, ∫ t, f (t * x) * g x ∂ν ∂μ := integral_congr_ae
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
              dsimp only [F]; rw [hardyAverage_eq_integral_Ioo_unit f hx, integral_mul_const])
      _ = ∫ t, ∫ x, f (t * x) * g x ∂μ ∂ν := integral_integral_swap hH_int
  let L : ℝ → ℝ := fun t ↦ ∫ x, |f (t * x) * g x| ∂μ
  let R : ℝ → ℝ := fun t ↦ t ^ (-(1 / p)) * (I_f ^ (1 / p) * I_F ^ (1 / q))
  have hL_eq : ∀ᵐ t ∂ν, L t = ∫ x, f (t * x) * g x ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine integral_congr_ae ?_
    filter_upwards [ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioi ht.1.ne'
      (fun _ hx ↦ mul_pos ht.1 hx) hf_nn, ae_restrict_mem measurableSet_Ioi] with x hfx hx
    exact abs_of_nonneg (mul_nonneg hfx (Real.rpow_nonneg (hF_nn x hx) _))
  have hL_int : Integrable L ν :=
    hH_int.integral_prod_right.congr (hL_eq.mono fun _ h ↦ h.symm)
  have hr_gt : -1 < -(1 / p) := by linarith [(div_lt_one hp0).mpr hp]
  have hR_int : Integrable R ν :=
    ((intervalIntegral.intervalIntegrable_rpow' hr_gt).1.mono_set Ioo_subset_Ioc_self).mul_const _
  have hR_eq_IF : ∫ t, R t ∂ν = I_F := by
    rw [integral_mul_const, integral_Ioo_unit_rpow hr_gt, show (-(1 / p) + 1)⁻¹ = q by
        dsimp only [q]; field_simp [hp0.ne', hp1.ne', show (-1 : ℝ) + p ≠ 0 by linarith]; ring,
      ← mul_assoc, show q * I_f ^ (1 / p) = I_F ^ (1 / p) by
        rw [one_div p, ← Real.rpow_rpow_inv hq0.le hp0.ne',
          ← Real.mul_rpow (Real.rpow_nonneg hq0.le p) hf_pos.le, ← heq],
      ← Real.rpow_add hIF_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hLR_le : ∀ t ∈ Ioo (0 : ℝ) 1, L t ≤ R t := fun t ht ↦ by
    obtain ⟨hft_m, hft_Lp, hft_int⟩ := hardyAverage_comp_mul_Ioi_holder_aux ht.1 hf_nn hf_m hf_Lp
    have hIg_eq : ∫ x, |g x| ^ q ∂μ = I_F :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hg_eq)
    refine (integral_abs_mul_le_rpow_mul_rpow hpq hft_m hg_m hft_Lp hgq).trans_eq ?_
    rw [hft_int, hIg_eq, Real.mul_rpow (inv_nonneg.mpr ht.1.le) hf_pos.le,
      Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le, mul_assoc]
  have h_ae_eq : ∀ᵐ t ∂ν, L t = R t := by
    have h_diff0 : ∫ t, (R t - L t) ∂ν = 0 := by
      rw [integral_sub hR_int hL_int, hR_eq_IF, integral_congr_ae hL_eq, ← hswap, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ sub_nonneg.mpr (hLR_le t ht))
      (hR_int.sub hL_int)).mp h_diff0).mono fun t ht ↦ (sub_eq_zero.mp ht).symm
  have hP : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, t * f (t * x) ^ p = (I_f / I_F) * F x ^ p := by
    filter_upwards [h_ae_eq, ae_restrict_mem measurableSet_Ioo] with t ht_eq ht
    exact scale_relation_of_holder_equality hp ht.1 hf_nn hf_m hf_Lp hf_pos hg_m hgq
      hIF_pos hg_eq ht_eq
  obtain ⟨a, b, ha0, hab, _, hPa, hPb⟩ := exists_two_lt_of_ae_Ioo_unit hP
  have hb0 : 0 < b := ha0.trans hab; set α := a / b
  have h_scale_x : ∀ᵐ x ∂μ, f (a * x) ^ p = α⁻¹ * f (b * x) ^ p := by
    filter_upwards [hPa, hPb] with x hxa hxb
    calc f (a * x) ^ p = a⁻¹ * (a * f (a * x) ^ p) := by rw [inv_mul_cancel_left₀ ha0.ne']
      _ = a⁻¹ * (b * f (b * x) ^ p) := by rw [hxa.trans hxb.symm]
      _ = α⁻¹ * f (b * x) ^ p := by dsimp only [α]; rw [inv_div]; ring
  have h_scale : ∀ᵐ y ∂μ, f (α * y) ^ p = α⁻¹ * f y ^ p := by
    filter_upwards [ae_comp_mul_of_sub measurableSet_Ioi measurableSet_Ioi (inv_ne_zero hb0.ne')
      (fun _ hy ↦ mul_pos (inv_pos.mpr hb0) hy) h_scale_x] with y hy
    rwa [show a * (b⁻¹ * y) = α * y by dsimp only [α]; rw [div_eq_mul_inv, mul_assoc],
      mul_inv_cancel_left₀ hb0.ne'] at hy
  exact hf_pos.ne' (integral_Ioi_eq_zero_of_scale_invariant (div_pos ha0 hb0)
    ((div_lt_one hb0).mpr hab) hf_Lp h_scale)

private lemma ae_nonneg_indicator_Ioo_Ioi {b : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (Ioo 0 b).indicator f x := by
  have h1 := hf_nn; rw [ae_restrict_iff' measurableSet_Ioo] at h1
  refine ae_restrict_of_ae (h1.mono fun x hx ↦ ?_)
  by_cases hmem : x ∈ Ioo 0 b
  · simpa [hmem] using hx hmem
  · simp [hmem]

private lemma integrableOn_indicator_Ioo_rpow_Ioi {p b : ℝ} (hp0 : 0 < p) {f : ℝ → ℝ}
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) :
    IntegrableOn (fun x ↦ ((Ioo 0 b).indicator f x) ^ p) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), ((Ioo 0 b).indicator f x) ^ p = ∫ x in Ioo 0 b, f x ^ p := by
  have hpow : (fun x ↦ ((Ioo 0 b).indicator f x) ^ p) =
      (Ioo 0 b).indicator (fun x ↦ f x ^ p) := by
    ext x; by_cases hmem : x ∈ Ioo 0 b <;> simp [hmem, Real.zero_rpow hp0.ne']
  rw [hpow, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
  refine ⟨hf_Lp, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]

private lemma setIntegral_hardyAverage_Ioo_le_Ioi_indicator {p b : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b)) :
    ∫ x in Ioo 0 b, (hardyAverage f x) ^ p ≤
      ∫ x in Ioi (0 : ℝ), (hardyAverage ((Ioo 0 b).indicator f) x) ^ p := by
  let g : ℝ → ℝ := (Ioo 0 b).indicator f
  have hg_nn := ae_nonneg_indicator_Ioo_Ioi hf_nn
  have hg_Lp := (integrableOn_indicator_Ioo_rpow_Ioi (zero_lt_one.trans hp) hf_Lp).1
  calc ∫ x in Ioo 0 b, (hardyAverage f x) ^ p
      = ∫ x in Ioo 0 b, (hardyAverage g x) ^ p := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        congr 1; rw [hardyAverage_eq_inv_mul_hardyOp f hx.1.le,
          hardyAverage_eq_inv_mul_hardyOp g hx.1.le, hardyOp_def, hardyOp_def]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          (indicator_of_mem (⟨hs.1, hs.2.trans hx.2⟩ : s ∈ Ioo 0 b) f).symm
    _ ≤ ∫ x in Ioi (0 : ℝ), (hardyAverage g x) ^ p := by
        refine setIntegral_mono_set (integrableOn_hardyAverage_rpow_Ioi hp hg_nn hg_Lp) ?_
          (Eventually.of_forall Ioo_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact Real.rpow_nonneg (hardyAverage_nonneg_of_sub hg_nn hx.le Ioo_subset_Ioi_self) p

/-- **Strict 1D classical Hardy inequality on `(0, b)`** (`1 < p`): deduced from the half-line
strict inequality `integral_hardyAverage_rpow_Ioi_lt` applied to `(Ioo 0 b).indicator f`. -/
theorem integral_hardyAverage_rpow_Ioo_lt {p b : ℝ} (hp : 1 < p) {f : ℝ → ℝ}
    (hf_nn : ∀ᵐ x ∂volume.restrict (Ioo 0 b), 0 ≤ f x)
    (hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b))
    (hf_pos : 0 < ∫ x in Ioo 0 b, f x ^ p) :
    ∫ x in Ioo 0 b, (hardyAverage f x) ^ p <
      (p / (p - 1)) ^ p * ∫ x in Ioo 0 b, f x ^ p := by
  obtain ⟨hg_Lp, hg_eq⟩ := integrableOn_indicator_Ioo_rpow_Ioi (zero_lt_one.trans hp) hf_Lp
  have hIoi_lt := integral_hardyAverage_rpow_Ioi_lt hp (ae_nonneg_indicator_Ioo_Ioi hf_nn) hg_Lp
    (by rwa [hg_eq])
  exact (setIntegral_hardyAverage_Ioo_le_Ioi_indicator hp hf_nn hf_Lp).trans_lt
    (hIoi_lt.trans_eq (by rw [hg_eq]))

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

private lemma hardyAverage_indicator_Ioo_unit_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x = 1 := by
  rw [hardyAverage_eq_inv_mul_hardyOp _ hx0.le, hardyOp_def]
  have hcongr : ∫ s in Ioo 0 x, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) s =
      ∫ _ in Ioo 0 x, (1 : ℝ) := setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    indicator_of_mem (⟨hs.1, hs.2.trans_le hx1⟩ : s ∈ Ioo 0 1) _
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo_of_le hx0.le, sub_zero, inv_mul_cancel₀ hx0.ne']

private lemma hardyAverage_indicator_Ioo_unit_of_one_lt {x : ℝ} (hx1 : 1 < x) :
    hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x = x⁻¹ := by
  rw [hardyAverage_eq_inv_mul_hardyOp _ (zero_lt_one.trans hx1).le, hardyOp_def,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hx1.le),
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
    mul_one]

/-- Exact `L^p` evaluation on `(0, 1)` for `f = (Ioo 0 1).indicator 1`. -/
theorem integral_indicator_Ioo_unit_rpow_Ioo (p : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^ p = 1 := by
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^ p =
      ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [indicator_of_mem hx]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one,
    sub_zero]

/-- Exact `L^p` evaluation on `(0, 1)` of `hardyAverage ((Ioo 0 1).indicator 1)`: equals `1`. -/
theorem integral_hardyAverage_indicator_Ioo_unit_rpow_Ioo (p : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1,
      (hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x) ^ p = 1 := by
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
      (hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x) ^ p =
      ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [hardyAverage_indicator_Ioo_unit_of_le_one hx.1 hx.2.le, Real.one_rpow]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one,
    sub_zero]

/-- Exact `L^p` evaluation on `(0, ∞)` of `hardyAverage ((Ioo 0 1).indicator 1)`: equals
`p / (p - 1)` for `1 < p`. -/
theorem integral_hardyAverage_indicator_Ioo_unit_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    ∫ x in Ioi (0 : ℝ),
      (hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x) ^ p = p / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let u : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hu_nn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x :=
    Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hu_Lp : IntegrableOn (fun x ↦ u x ^ p) (Ioi (0 : ℝ)) :=
    (integrableOn_indicator_Ioo_rpow_Ioi (zero_lt_one.trans hp)
      (by simp : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ p) (Ioo 0 1))).1
  have h_int := integrableOn_hardyAverage_rpow_Ioi hp hu_nn hu_Lp
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (h_int.mono_set Ioc_subset_Ioi_self) (h_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h1 : ∫ x in Ioc (0 : ℝ) 1, (hardyAverage u x) ^ p = 1 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact integral_hardyAverage_indicator_Ioo_unit_rpow_Ioo p
  have h2 : ∫ x in Ioi (1 : ℝ), (hardyAverage u x) ^ p = 1 / (p - 1) := by
    have hcongr : ∫ x in Ioi (1 : ℝ), (hardyAverage u x) ^ p = ∫ x in Ioi (1 : ℝ), x ^ (-p) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [hardyAverage_indicator_Ioo_unit_of_one_lt hx,
          Real.inv_rpow (zero_lt_one.trans hx).le, ← Real.rpow_neg (zero_lt_one.trans hx).le]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    field_simp [hp1.ne', show -p + 1 ≠ 0 by linarith]; ring
  rw [h1, h2]; field_simp [hp1.ne']; ring

/-- Concrete non-vacuity and strict-inequality witness on `(0, 1)` at
`f = (Ioo 0 1).indicator 1`. -/
theorem hardyAverage_indicator_Ioo_unit_lt_Ioo {p : ℝ} (hp : 1 < p) :
    ∫ x in Ioo (0 : ℝ) 1,
      (hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x) ^ p <
      (p / (p - 1)) ^ p *
        ∫ x in Ioo (0 : ℝ) 1, ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^ p := by
  rw [integral_hardyAverage_indicator_Ioo_unit_rpow_Ioo, integral_indicator_Ioo_unit_rpow_Ioo,
    mul_one]
  exact Real.one_lt_rpow ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith)) (zero_lt_one.trans hp)

/-- Concrete non-vacuity and strict-inequality witness on `(0, ∞)` at
`f = (Ioo 0 1).indicator 1`: `p / (p - 1) < (p / (p - 1)) ^ p`. -/
theorem hardyAverage_indicator_Ioo_unit_lt_Ioi {p : ℝ} (hp : 1 < p) :
    ∫ x in Ioi (0 : ℝ),
      (hardyAverage ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) x) ^ p <
      (p / (p - 1)) ^ p *
        ∫ x in Ioi (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^ p := by
  have h1 : ∫ x in Ioi (0 : ℝ), ((Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) ^ p = 1 := by
    have hpow := (integrableOn_indicator_Ioo_rpow_Ioi (zero_lt_one.trans hp)
      (by simp : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ) ^ p) (Ioo 0 1))).2
    simpa [integral_indicator_Ioo_unit_rpow_Ioo] using hpow
  rw [integral_hardyAverage_indicator_Ioo_unit_rpow_Ioi hp, h1, mul_one]
  calc p / (p - 1) = (p / (p - 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < (p / (p - 1)) ^ p :=
        Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith)) hp

/-- **Sharpness of the classical Hardy constant `(p / (p - 1)) ^ p` on `(0, b)`**:
for every `1 < p`, `0 < b`, and `C < (p / (p - 1)) ^ p`, there exists `f ≥ 0` in `L^p(0, b)`
for which `C * ∫ x in (0, b), f x ^ p < ∫ x in (0, b), (hardyAverage f x) ^ p`. -/
theorem exists_not_hardyAverage_rpow_Ioo_of_lt {p b C : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hC : C < (p / (p - 1)) ^ p) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b) ∧
      C * ∫ x in Ioo 0 b, f x ^ p < ∫ x in Ioo 0 b, (hardyAverage f x) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h_tend : Tendsto (fun ε : ℝ ↦ (1 - 1 / p + ε) ^ (-p)) (𝓝 0) (𝓝 ((p / (p - 1)) ^ p)) := by
    have hlim : (1 - 1 / p + 0) ^ (-p) = (p / (p - 1)) ^ p := by
      rw [add_zero, show (1 - 1 / p) = ((p / (p - 1))⁻¹) by field_simp [hp0.ne', hp1.ne'],
        Real.inv_rpow (div_pos hp0 hp1).le, Real.rpow_neg (div_pos hp0 hp1).le, inv_inv]
    rw [← hlim]
    exact ((continuousAt_id.const_add (1 - 1 / p)).rpow continuousAt_const (Or.inl (by
      simpa using (sub_pos.mpr ((div_lt_one hp0).mpr hp)).ne'))).tendsto
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhds_nhds.mp h_tend _ (sub_pos.mpr hC)
  let ε : ℝ := δ / 2; have hε0 : 0 < ε := half_pos hδ0
  have hC_lt : C < (1 - 1 / p + ε) ^ (-p) := by
    have hd := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact half_lt_self hδ0)
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  let α : ℝ := -(1 / p) + ε
  have hα_gt : -1 < α := by dsimp only [α]; linarith [(div_lt_one hp0).mpr hp]
  have hα1_pos : 0 < α + 1 := by linarith
  have hαp : -1 < α * p := by
    have : α * p = -1 + ε * p := by simp [α]; field_simp [hp0.ne']
    linarith [mul_pos hε0 hp0]
  let f : ℝ → ℝ := (Ioo 0 b).indicator (fun x ↦ x ^ α)
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦
    indicator_nonneg (fun y (hy : y ∈ Ioo 0 b) ↦ Real.rpow_nonneg hy.1.le _) x
  have hf_Lp : IntegrableOn (fun x ↦ f x ^ p) (Ioo 0 b) :=
    ((intervalIntegral.intervalIntegrable_rpow' hαp (a := 0) (b := b)).1.mono_set
      Ioo_subset_Ioc_self).congr_fun (fun x hx ↦ by
        dsimp only [f]; rw [indicator_of_mem hx, ← Real.rpow_mul hx.1.le]) measurableSet_Ioo
  have hf_pos : 0 < ∫ x in Ioo 0 b, f x ^ p := by
    have hcongr : ∫ x in Ioo 0 b, f x ^ p = ∫ x in (0 : ℝ)..b, x ^ (α * p) := by
      rw [intervalIntegral.integral_of_le hb.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [f]; rw [indicator_of_mem hx, ← Real.rpow_mul hx.1.le]
    rw [hcongr, _root_.integral_rpow (Or.inl hαp), Real.zero_rpow (by linarith), sub_zero]
    exact div_pos (Real.rpow_pos_of_pos hb _) (by linarith)
  have havg_eq : ∀ x ∈ Ioo 0 b, hardyAverage f x = (α + 1)⁻¹ * f x := fun x hx ↦ by
    rw [hardyAverage_eq_inv_mul_hardyOp f hx.1.le, hardyOp_def]
    have hcongr : ∫ s in Ioo 0 x, f s = ∫ s in (0 : ℝ)..x, s ^ α := by
      rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        indicator_of_mem (⟨hs.1, hs.2.trans hx.2⟩ : s ∈ Ioo 0 b) _
    rw [hcongr, _root_.integral_rpow (Or.inl hα_gt), Real.zero_rpow hα1_pos.ne', sub_zero,
      div_eq_mul_inv, Real.rpow_add hx.1, Real.rpow_one]
    simp only [f, indicator_of_mem hx]; field_simp [hx.1.ne', hα1_pos.ne']
  have hLHS : ∫ x in Ioo 0 b, (hardyAverage f x) ^ p =
      (1 - 1 / p + ε) ^ (-p) * ∫ x in Ioo 0 b, f x ^ p := by
    have hcongr : ∫ x in Ioo 0 b, (hardyAverage f x) ^ p =
        ∫ x in Ioo 0 b, (1 - 1 / p + ε) ^ (-p) * f x ^ p :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [havg_eq x hx, Real.mul_rpow (inv_nonneg.mpr hα1_pos.le) (hf_nn x),
          Real.inv_rpow hα1_pos.le, ← Real.rpow_neg hα1_pos.le, show α + 1 = 1 - 1 / p + ε by ring]
    rw [hcongr, integral_const_mul]
  refine ⟨f, hf_nn, hf_Lp, ?_⟩
  rw [hLHS]; exact mul_lt_mul_of_pos_right hC_lt hf_pos

/-- **Sharpness of the classical Hardy constant `(p / (p - 1)) ^ p` on `(0, ∞)`**:
for every `1 < p` and `C < (p / (p - 1)) ^ p`, there exists `f ≥ 0` in `L^p(0, ∞)`
for which `C * ∫ x in (0, ∞), f x ^ p < ∫ x in (0, ∞), (hardyAverage f x) ^ p`. -/
theorem exists_not_hardyAverage_rpow_Ioi_of_lt {p C : ℝ} (hp : 1 < p)
    (hC : C < (p / (p - 1)) ^ p) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ IntegrableOn (fun x ↦ f x ^ p) (Ioi 0) ∧
      C * ∫ x in Ioi (0 : ℝ), f x ^ p < ∫ x in Ioi (0 : ℝ), (hardyAverage f x) ^ p := by
  obtain ⟨g, hg_nn, hg_Lp, hlt⟩ := exists_not_hardyAverage_rpow_Ioo_of_lt hp zero_lt_one hC
  obtain ⟨hf_Lp, hf_eq⟩ := integrableOn_indicator_Ioo_rpow_Ioi (zero_lt_one.trans hp) hg_Lp
  refine ⟨(Ioo 0 1).indicator g, fun x ↦ indicator_nonneg (fun y _ ↦ hg_nn y) x, hf_Lp, ?_⟩
  rw [hf_eq]
  exact hlt.trans_le (setIntegral_hardyAverage_Ioo_le_Ioi_indicator hp
    (Eventually.of_forall hg_nn) hg_Lp)

end PaperLib.MeasureTheory
