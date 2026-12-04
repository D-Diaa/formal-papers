/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.FractionalRenewal
public import PaperLib.Analysis.KineticTransport.MeerschaertGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Oscillatory Symbol Match and Spatial Divergence of the Meerschaert Gradient

Complex-analytic oscillatory Marchaud integral identity, exact plane-wave Fourier symbol match for
`directionalFracDerivComplex` and `meerschaertGrad`, Fréchet differentiability under the Marchaud
integral, isotropic hypersingular representation of the spatial divergence of `meerschaertGrad`,
and exact cosine eigenfunction identity matching the fractional Laplacian Fourier symbol.

## Main declarations

- `marchaud_oscillatory_integral`, `directionalFracDerivComplex_cexp_eq`,
  `meerschaertGrad_cexp_eq_symbol`.
- `hasFDerivAt_directionalFracDeriv`, `hasFDerivAt_meerschaertGrad`,
  `sum_fderiv_meerschaertGrad_eq_hypersingular`, `sum_fderiv_meerschaertGrad_cos_eq`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace KineticTransport

private theorem integrable_sphere_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitSphere n → E} (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_sphere_unitSphereEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : UnitSphere n → E) :
    ∫ v, f (e.unitSphereEquiv v) ∂sphereMeasure n = ∫ v, f v ∂sphereMeasure n := by
  let me : UnitSphere n ≃ᵐ UnitSphere n := e.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : UnitSphere n → UnitSphere n) = e.unitSphereEquiv :=
    funext fun v ↦ Subtype.ext (by simp [me])
  simpa only [hcoe] using (hcoe ▸ measurePreserving_unitSphereEquiv e :
    MeasurePreserving me (sphereMeasure n) (sphereMeasure n)).integral_comp' f

/-! ### 1. Plane-Wave Symbol Match -/

private theorem norm_one_sub_cexp_neg_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(1 : ℂ) - Complex.exp (-z)‖ ≤ ‖z‖ ∧ ‖(1 : ℂ) - Complex.exp (-z)‖ ≤ 2 := by
  have hexp_le_one : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (-(t : ℂ) * z)‖ ≤ 1 := fun t ht ↦ by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    nlinarith
  refine ⟨?_, (norm_sub_le _ _).trans (by
    have h1 := hexp_le_one 1 zero_le_one; simp only [Complex.ofReal_one, neg_one_mul] at h1
    simpa [show (2 : ℝ) = 1 + 1 by norm_num] using add_le_add_left h1 1)⟩
  have hftc : ∫ t in (0 : ℝ)..1, z * Complex.exp (-(t : ℂ) * z) = 1 - Complex.exp (-z) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Complex.exp (-(t : ℂ) * z))
          (z * Complex.exp (-(t : ℂ) * z)) t := fun t _ ↦
      (((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).fun_neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [neg_mul])).cexp).fun_neg).congr_deriv
          (by simp [Complex.ofRealCLM_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp (-(t : ℂ) * z)).intervalIntegrable
        0 1)]
    simp; ring
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ z * Complex.exp (-(t : ℂ) * z)) (C := ‖z‖) fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      simpa only [norm_mul] using mul_le_of_le_one_right (norm_nonneg z) (hexp_le_one t ht.1.le)
  exact hbd.trans_eq (by norm_num)

private theorem marchaud_real_integral {α : ℝ} (h1 : 1 < α) (h2 : α < 2) {r : ℝ} (hr : 0 < r) :
    ((α - 1) / Real.Gamma (2 - α)) *
        ∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(r * s))) / s ^ α = r ^ (α - 1) := by
  have hGamma_int : ∫ s in Set.Ioi (0 : ℝ), r * Real.exp (-(r * s)) * s ^ (1 - α) =
      r ^ (α - 1) * Real.Gamma (2 - α) := by
    have hcongr : ∫ s in Set.Ioi (0 : ℝ), r * Real.exp (-(r * s)) * s ^ (1 - α) =
        r * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 - α - 1) * Real.exp (-(r * s)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [show (2 : ℝ) - α - 1 = 1 - α by ring]; ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr, one_div,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, show -(2 - α) = α - 2 by ring, ← mul_assoc,
      ← Real.rpow_one_add' hr.le (by linarith : (1 : ℝ) + (α - 2) ≠ 0)]
    congr 2; ring
  let g : ℝ → ℝ := fun s ↦ -((1 - Real.exp (-(r * s))) * s ^ (1 - α)) / (α - 1)
  let f1 : ℝ → ℝ := fun s ↦ (1 - Real.exp (-(r * s))) / s ^ α
  let f2 : ℝ → ℝ := fun s ↦ (r * Real.exp (-(r * s)) * s ^ (1 - α)) / (α - 1)
  have hf1_int : IntegrableOn f1 (Set.Ioi 0) :=
    (integrableOn_marchaudDomEnvelope h1 h2 r 2).mono'
      (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).measurable.div
          (measurable_id.pow_const α)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
        norm_div_rpow_le_marchaudDomEnvelope h1 hs
          (by rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
              linarith [Real.add_one_le_exp (-(r * s))])
          (by rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
              linarith [Real.exp_pos (-(r * s))]))
  have hf2_int : IntegrableOn f2 (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2 - α) (by linarith) hr).const_mul r)
        |>.div_const (α - 1))
      (fun s _ ↦ by dsimp only [f2]; rw [show (2 : ℝ) - α - 1 = 1 - α by ring]; ring)
      measurableSet_Ioi
  have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f1 s - f2 s) s := fun s (hs : 0 < s) ↦ by
    have hd_exp :
        HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(r * t))) (r * Real.exp (-(r * s))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul r).fun_neg).exp.const_sub 1
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * s ^ (-α)) s := by
      simpa [show (1 : ℝ) - α - 1 = -α by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hs.ne')
    refine (((hd_exp.mul hd_pow).fun_neg).div_const (α - 1)).congr_deriv ?_
    dsimp only [f1, f2]
    rw [div_eq_mul_inv (1 - Real.exp (-(r * s))) (s ^ α), ← Real.rpow_neg hs.le]
    field_simp [show α - 1 ≠ 0 by linarith]; ring
  have hg0_val : g 0 = 0 := by simp [g, Real.zero_rpow (by linarith : (1 : ℝ) - α ≠ 0)]
  have hg_zero : ContinuousWithinAt g (Set.Ici 0) 0 := by
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0)); rw [hg0_val]
    have hcont := (Real.continuousAt_rpow_const 0 (2 - α) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hcont
    refine squeeze_zero_norm' ?_
      (by simpa using (hcont.mono_left nhdsWithin_le_nhds).const_mul (r / (α - 1)))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [g]
    have h1_sub : |1 - Real.exp (-(r * s))| ≤ r * s := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      linarith [Real.add_one_le_exp (-(r * s))]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_pos (by linarith : 0 < α - 1)]
    calc |1 - Real.exp (-(r * s))| * s ^ (1 - α) / (α - 1)
        ≤ (r * s) * s ^ (1 - α) / (α - 1) := by gcongr
      _ = (r / (α - 1)) * s ^ (2 - α) := by
          rw [show (r * s) * s ^ (1 - α) / (α - 1) = (r / (α - 1)) * (s * s ^ (1 - α)) by ring,
            ← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + (1 - α) ≠ 0)]; congr 2; ring
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1)).const_mul (1 / (α - 1)))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [g]
    have h1_sub : |1 - Real.exp (-(r * s))| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      linarith [Real.exp_pos (-(r * s))]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_pos (by linarith : 0 < α - 1)]
    exact (show |1 - Real.exp (-(r * s))| * s ^ (1 - α) / (α - 1) ≤
      1 * s ^ (1 - α) / (α - 1) by gcongr).trans_eq
        (by rw [show (1 : ℝ) - α = -(α - 1) by ring]; ring)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hg_zero hg_deriv (hf1_int.sub hf2_int) hg_top
  rw [hg0_val, sub_zero, integral_sub hf1_int hf2_int] at hibp
  have hf1_eq : ∫ s in Set.Ioi (0 : ℝ), f1 s = ∫ s in Set.Ioi (0 : ℝ), f2 s := by linarith
  dsimp only [f1, f2] at hf1_eq
  rw [hf1_eq, integral_div, hGamma_int]
  field_simp [show α - 1 ≠ 0 by linarith, (Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)).ne']

/-- **Complex-analytic Marchaud oscillatory integral identity**:
for `α ∈ (1, 2)` and `w ∈ ℂ` with `0 ≤ w.re`,
`((α - 1) / Γ(2 - α)) * ∫₀^∞ (1 - exp (-w s)) / s ^ α ds = w ^ (α - 1)`. -/
theorem marchaud_oscillatory_integral {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {w : ℂ} (hw : 0 ≤ w.re) :
    (((α - 1) / Real.Gamma (2 - α) : ℝ) : ℂ) *
        (∫ s in Set.Ioi (0 : ℝ), (1 - Complex.exp (-w * (s : ℂ))) / ((s ^ α : ℝ) : ℂ)) =
      w ^ ((α - 1 : ℝ) : ℂ) := by
  set cα : ℂ := (((α - 1) / Real.Gamma (2 - α) : ℝ) : ℂ)
  let F : ℂ → ℝ → ℂ := fun z s ↦ (1 - Complex.exp (-z * (s : ℂ))) / ((s ^ α : ℝ) : ℂ)
  let I : ℂ → ℂ := fun z ↦ ∫ s in Set.Ioi (0 : ℝ), F z s
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := fun z ↦
    (((continuous_const.sub (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).measurable).div
        (Complex.continuous_ofReal.measurable.comp
          (measurable_id.pow_const α))).aestronglyMeasurable
  have hF_bound : ∀ {z : ℂ}, 0 ≤ z.re → ∀ {R : ℝ}, ‖z‖ ≤ R →
      ∀ s : ℝ, 0 < s → ‖F z s‖ ≤ marchaudDomEnvelope α R 2 s := fun {z} hz {R} hzR s hs ↦ by
    obtain ⟨hn1, hn2⟩ := norm_one_sub_cexp_neg_le (z := z * (s : ℂ))
      (by rw [mul_comm, Complex.re_ofReal_mul]; exact mul_nonneg hs.le hz)
    have hdom := norm_div_rpow_le_marchaudDomEnvelope (A := R) (B := 2) h1 hs
      (num := ‖(1 : ℂ) - Complex.exp (-(z * (s : ℂ)))‖)
      (by
        have h1_le : ‖(1 : ℂ) - Complex.exp (-(z * (s : ℂ)))‖ ≤ R * s :=
          hn1.trans (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
            exact mul_le_mul_of_nonneg_right hzR hs.le)
        rwa [abs_of_nonneg (norm_nonneg _)])
      (by rwa [abs_of_nonneg (norm_nonneg _)])
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos hs α)] at hdom
    simpa only [F, neg_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.le α)] using hdom
  have hI_holo : DifferentiableOn ℂ I {z : ℂ | 0 < z.re} := fun z₀ (hz₀_pos : 0 < z₀.re) ↦ by
    set δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀_pos
    have hb_int : IntegrableOn (fun s ↦ s ^ (1 - α) * Real.exp (-(δ * s))) (Set.Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2 - α) (by linarith) hδ).congr_fun
        (fun s _ ↦ by dsimp only; rw [show (2 : ℝ) - α - 1 = 1 - α by ring]) measurableSet_Ioi
    let F' : ℂ → ℝ → ℂ := fun z s ↦ ((s ^ (1 - α) : ℝ) : ℂ) * Complex.exp (-z * (s : ℂ))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (ball_mem_nhds z₀ hδ) (.of_forall hF_meas)
      ((integrableOn_marchaudDomEnvelope h1 h2 ‖z₀‖ 2).mono' (hF_meas z₀)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hF_bound hz₀_pos.le le_rfl s hs))
      (((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (1 - α))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) z hz ↦ by
        have hdist : ‖z - z₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
        have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        have h1_abs := (abs_le.mp (hre_le.trans hdist.le)).1
        have hge : δ ≤ z.re := by dsimp only [δ] at h1_abs ⊢; linarith
        dsimp only [F']
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _),
          Complex.norm_exp, neg_mul, Complex.neg_re, mul_comm z (s : ℂ), Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (Real.rpow_nonneg hs.le _)) hb_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) z _ ↦ by
        have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (s : ℂ)) (-(s : ℂ)) z :=
          ((((hasDerivAt_id z).mul_const (s : ℂ)).fun_neg).congr_of_eventuallyEq
            (Eventually.of_forall fun w : ℂ ↦ by simp [neg_mul])).congr_deriv (by ring)
        refine (((hd1.cexp.const_sub 1).div_const ((s ^ α : ℝ) : ℂ)).congr_deriv ?_)
        dsimp only [F']
        rw [show -(Complex.exp (-z * (s : ℂ)) * -(s : ℂ)) / ((s ^ α : ℝ) : ℂ) =
          ((s : ℂ) / ((s ^ α : ℝ) : ℂ)) * Complex.exp (-z * (s : ℂ)) by ring]
        congr 1; norm_cast
        rw [div_eq_mul_inv, ← Real.rpow_neg hs.le,
          ← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + -α ≠ 0), sub_eq_add_neg]))
      |>.2.differentiableAt.differentiableWithinAt
  have h_open_eq : ∀ z : ℂ, 0 < z.re → cα * I z = z ^ ((α - 1 : ℝ) : ℂ) := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hcpow_holo : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ ((α - 1 : ℝ) : ℂ)) {z : ℂ | 0 < z.re} :=
      fun z (hz : 0 < z.re) ↦
        ((Complex.hasStrictDerivAt_cpow_const (Or.inl hz)).hasDerivAt.differentiableAt)
          |>.differentiableWithinAt
    intro z hz
    refine ((hI_holo.const_mul cα).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
      (hcpow_holo.analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp) ?_ hz
    refine (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)),
      Eventually.of_forall fun k : ℕ ↦ by
        simp only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]⟩).frequently
      (Frequently.of_forall fun k ↦ ?_)
    set r : ℝ := 1 + ((k : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    have hint_r : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-(r * s))) / s ^ α) (Set.Ioi 0) :=
      (integrableOn_marchaudDomEnvelope h1 h2 r 2).mono'
        (((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).measurable.div
            (measurable_id.pow_const α)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
          norm_div_rpow_le_marchaudDomEnvelope h1 hs
            (by rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
                linarith [Real.add_one_le_exp (-(r * s))])
            (by rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
                linarith [Real.exp_pos (-(r * s))]))
    have hcomm := (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    simp only [Complex.ofRealCLM_apply] at hcomm
    have hI_real : I (r : ℂ) =
        ((∫ s in Set.Ioi (0 : ℝ), (1 - Real.exp (-(r * s))) / s ^ α : ℝ) : ℂ) := by
      dsimp only [I]; rw [hcomm]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp [F, Complex.ofReal_exp, neg_mul]
    rw [hI_real, ← Complex.ofReal_mul, marchaud_real_integral h1 h2 hr, Complex.ofReal_cpow hr.le]
  rcases eq_or_lt_of_le hw with hw0 | hw_pos
  · let seq : ℕ → ℂ := fun k ↦ w + (((k : ℝ) + 1)⁻¹ : ℂ)
    have hseq_tendsto : Tendsto seq atTop (𝓝 w) := by
      simpa [seq] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have hseq_re : ∀ k, 0 < (seq k).re := fun k ↦ by
      simp only [seq, Complex.add_re, ← hw0, zero_add]
      exact_mod_cast (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    have hseq_norm : ∀ k, ‖seq k‖ ≤ ‖w‖ + 1 := fun k ↦
      (norm_add_le _ _).trans (by
        have hre : ((k : ℝ) : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        have h1_le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [norm_inv, hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact add_le_add_right (inv_le_one_of_one_le₀ h1_le) ‖w‖)
    have hL_tendsto : Tendsto (fun k ↦ cα * I (seq k)) atTop (𝓝 (cα * I w)) :=
      Tendsto.const_mul cα (tendsto_integral_filter_of_dominated_convergence
        (marchaudDomEnvelope α (‖w‖ + 1) 2)
        (Eventually.of_forall fun k ↦ hF_meas (seq k))
        (Eventually.of_forall fun k ↦ (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          hF_bound (hseq_re k).le (hseq_norm k) s hs)
        (integrableOn_marchaudDomEnvelope h1 h2 (‖w‖ + 1) 2)
        ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦
          (((continuous_const.sub (Complex.continuous_exp.comp
            ((continuous_id.neg).mul continuous_const))).div_const _).continuousAt
              (x := w)).tendsto.comp hseq_tendsto))
    have hR_tendsto : Tendsto (fun k ↦ (seq k) ^ ((α - 1 : ℝ) : ℂ)) atTop
        (𝓝 (w ^ ((α - 1 : ℝ) : ℂ))) := by
      rcases eq_or_ne w 0 with rfl | hw_ne
      · rw [Complex.zero_cpow (by exact_mod_cast (by linarith : α - 1 ≠ 0))]
        refine squeeze_zero_norm (a := fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ (α - 1)) (fun k ↦ ?_) ?_
        · have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          rw [show seq k = (((k : ℝ) + 1)⁻¹ : ℝ) by simp [seq], ← Complex.ofReal_cpow hk_pos.le,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
        · simpa only [Function.comp_def, one_div, Real.zero_rpow (by linarith : α - 1 ≠ 0)] using
            (Real.continuousAt_rpow_const 0 (α - 1) (Or.inr (by linarith))).tendsto.comp
              tendsto_one_div_add_atTop_nhds_zero_nat
      · exact (Complex.hasStrictDerivAt_cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ hw_ne (Complex.ext hw0.symm him))))
          |>.hasDerivAt.continuousAt.tendsto.comp hseq_tendsto
    exact tendsto_nhds_unique hL_tendsto
      (hR_tendsto.congr fun k ↦ (h_open_eq (seq k) (hseq_re k)).symm)
  · exact h_open_eq w hw_pos

/-- **Exact plane-wave eigenfunction identity for `directionalFracDerivComplex`**:
`directionalFracDerivComplex α v (fun y ↦ exp (2π i ⟪y, ξ⟫)) x =
  directionalFracSymbol α v ξ * exp (2π i ⟪x, ξ⟫)`. -/
theorem directionalFracDerivComplex_cexp_eq {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (v ξ x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDerivComplex α v
        (fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) x =
      directionalFracSymbol α v ξ *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
  set w : ℂ := 2 * Real.pi * Complex.I * (⟪v, ξ⟫_ℝ : ℂ)
  have hw_re : w.re = 0 := by
    rw [show w = ((2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_re]; simp
  rw [directionalFracDerivComplex_def, directionalFracSymbol_def]
  have hfactor : (∫ s in Set.Ioi (0 : ℝ),
        (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (⟪x - s • v, ξ⟫_ℝ : ℂ))) / ((s ^ α : ℝ) : ℂ)) =
      (∫ s in Set.Ioi (0 : ℝ), (1 - Complex.exp (-w * (s : ℂ))) / ((s ^ α : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show Complex.exp (2 * Real.pi * Complex.I * (⟪x - s • v, ξ⟫_ℝ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * Complex.exp (-w * (s : ℂ)) by
      rw [← Complex.exp_add, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      congr 1; push_cast [w]; ring]; ring
  rw [hfactor, ← mul_assoc, marchaud_oscillatory_integral h1 h2 (by linarith [hw_re]),
    show ((α - 1 : ℝ) : ℂ) = (α : ℂ) - 1 by push_cast; ring]

/-- **Exact plane-wave symbol match for `meerschaertGrad`**: on real and imaginary parts of
`e_ξ(x) = exp (2π i ⟪x, ξ⟫)`, `meerschaertGrad α` reproduces `meerschaertGradSymbol n α ξ * e_ξ(x)`
coordinatewise for every `ξ, x ∈ ℝⁿ` and `α ∈ (1, 2)`. -/
theorem meerschaertGrad_cexp_eq_symbol {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (ξ x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ((meerschaertGrad α (fun y ↦ Real.cos (2 * Real.pi * ⟪y, ξ⟫_ℝ)) x).ofLp j : ℂ) +
        Complex.I *
          ((meerschaertGrad α (fun y ↦ Real.sin (2 * Real.pi * ⟪y, ξ⟫_ℝ)) x).ofLp j : ℂ) =
      meerschaertGradSymbol n α ξ j *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := by
  let uC : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.cos (2 * Real.pi * ⟪y, ξ⟫_ℝ)
  let uS : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.sin (2 * Real.pi * ⟪y, ξ⟫_ℝ)
  let eξ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))
  have heξ_eq : ∀ y, eξ y = (uC y : ℂ) + Complex.I * (uS y : ℂ) := fun y ↦ by
    dsimp only [eξ, uC, uS]
    rw [show 2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ) =
      ((2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  set K : ℝ≥0 := ⟨2 * Real.pi * ‖ξ‖, by positivity⟩
  have hlip_lin : LipschitzWith K (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 * Real.pi * ⟪y, ξ⟫_ℝ) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos, ← inner_sub_left,
        dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (y₁ - y₂) ξ)
        Real.two_pi_pos.le).trans_eq
        (by change 2 * Real.pi * (‖y₁ - y₂‖ * ‖ξ‖) = (2 * Real.pi * ‖ξ‖) * ‖y₁ - y₂‖; ring)
  have hlip_C : LipschitzWith K uC := one_mul K ▸ Real.lipschitzWith_cos.comp hlip_lin
  have hlip_S : LipschitzWith K uS := one_mul K ▸ Real.lipschitzWith_sin.comp hlip_lin
  have hbdd_C : ∀ y, |uC y| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hbdd_S : ∀ y, |uS y| ≤ 1 := fun _ ↦ Real.abs_sin_le_one _
  have hcoord : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 u x) →
      (meerschaertGrad α u x).ofLp j =
        ∫ v : UnitSphere n, directionalFracDeriv α v.1 u x * v.1.ofLp j ∂sphereMeasure n := by
    intro u hcont
    have hinner := inner_sphereFirstMoment (integrable_sphere_of_continuous hcont)
      (EuclideanSpace.single j 1)
    rw [meerschaertGrad_def]
    simpa [PiLp.inner_apply] using hinner
  rw [hcoord uC (continuous_directionalFracDeriv_sphere h1 h2 hlip_C hbdd_C x),
    hcoord uS (continuous_directionalFracDeriv_sphere h1 h2 hlip_S hbdd_S x)]
  have hv_coord_cont : Continuous (fun v : UnitSphere n ↦ v.1.ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hint_C : Integrable (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 uC x * v.1.ofLp j)
      (sphereMeasure n) :=
    integrable_sphere_of_continuous
      ((continuous_directionalFracDeriv_sphere h1 h2 hlip_C hbdd_C x).mul hv_coord_cont)
  have hint_S : Integrable (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 uS x * v.1.ofLp j)
      (sphereMeasure n) :=
    integrable_sphere_of_continuous
      ((continuous_directionalFracDeriv_sphere h1 h2 hlip_S hbdd_S x).mul hv_coord_cont)
  have hC_comm := (Complex.ofRealCLM.integral_comp_comm hint_C).symm
  have hS_comm := (Complex.ofRealCLM.integral_comp_comm hint_S).symm
  simp only [Complex.ofRealCLM_apply] at hC_comm hS_comm
  rw [hC_comm, hS_comm, ← integral_const_mul, ← integral_add
    (by simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hint_C)
    (by simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integrable_comp hint_S).const_mul Complex.I)]
  have hray : ∀ v : UnitSphere n,
      ((directionalFracDeriv α v.1 uC x * v.1.ofLp j : ℝ) : ℂ) +
          Complex.I * ((directionalFracDeriv α v.1 uS x * v.1.ofLp j : ℝ) : ℂ) =
        (v.1.ofLp j : ℂ) * (directionalFracSymbol α v.1 ξ * eξ x) := fun v ↦ by
    rw [← directionalFracDerivComplex_cexp_eq h1 h2 v.1 ξ x]
    have h1_int := integrableOn_directionalFracIntegrand h1 h2 v.1 hlip_C hbdd_C x
    have h2_int := integrableOn_directionalFracIntegrand h1 h2 v.1 hlip_S hbdd_S x
    push_cast
    rw [show (directionalFracDeriv α v.1 uC x : ℂ) * (v.1.ofLp j : ℂ) +
          Complex.I * ((directionalFracDeriv α v.1 uS x : ℂ) * (v.1.ofLp j : ℂ)) =
        (v.1.ofLp j : ℂ) * ((directionalFracDeriv α v.1 uC x : ℂ) +
          Complex.I * (directionalFracDeriv α v.1 uS x : ℂ)) by ring]
    congr 1
    rw [directionalFracDeriv_def, directionalFracDeriv_def, directionalFracDerivComplex_def,
      Complex.ofReal_mul, Complex.ofReal_mul, ← mul_assoc Complex.I, mul_comm Complex.I,
      mul_assoc _ Complex.I, ← mul_add]
    congr 1
    have h1_c := (Complex.ofRealCLM.integral_comp_comm h1_int).symm
    have h2_c := (Complex.ofRealCLM.integral_comp_comm h2_int).symm
    simp only [Complex.ofRealCLM_apply] at h1_c h2_c
    rw [h1_c, h2_c, ← integral_const_mul, ← integral_add
      (by simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp h1_int)
      (by simpa only [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.integrable_comp h2_int).const_mul Complex.I)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    change ((directionalFracIntegrand α v.1 uC x s : ℝ) : ℂ) +
        Complex.I * ((directionalFracIntegrand α v.1 uS x s : ℝ) : ℂ) =
      (eξ x - eξ (x - s • v.1)) / ((s ^ α : ℝ) : ℂ)
    simp only [directionalFracIntegrand_def, heξ_eq, Complex.ofReal_div, Complex.ofReal_sub]; ring
  simp_rw [hray]
  rw [meerschaertGradSymbol_def, ← sphereMeasure_def, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all (sphereMeasure n) fun v ↦ by dsimp only [eξ]; ring)

/-! ### 2. Spatial Fréchet Derivative and Hypersingular Divergence -/

private theorem lipschitz_of_contDiff_two {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₁ M₂ : ℝ} (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) :
    Differentiable ℝ u ∧ Differentiable ℝ (fderiv ℝ u) ∧ Continuous (fderiv ℝ u) ∧
      LipschitzWith (Real.toNNReal M₁) u ∧
      LipschitzWith (Real.toNNReal M₂) (fderiv ℝ u) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu'_diff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine ⟨hu_diff, hu'_diff, hu.continuous_fderiv (by norm_num),
    lipschitzWith_of_nnNorm_fderiv_le hu_diff fun y ↦ ?_,
    lipschitzWith_of_nnNorm_fderiv_le hu'_diff fun y ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hb₁ y).trans (le_max_left _ _)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact (hb₂ y).trans (le_max_left _ _)

private theorem norm_fderiv_marchaud_le {n : ℕ} {α : ℝ} (h1 : 1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) {M₁ M₂ : ℝ}
    (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    (z w : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    ‖(s ^ α)⁻¹ • (fderiv ℝ u z - fderiv ℝ u (z - s • w))‖ ≤
      marchaudDomEnvelope α (max M₂ 0 * ‖w‖) (2 * max M₁ 0) s := by
  obtain ⟨_, _, _, _, hlip_du⟩ := lipschitz_of_contDiff_two hu hb₁ hb₂
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hs α).le),
    ← div_eq_inv_mul]
  have hnear : |‖fderiv ℝ u z - fderiv ℝ u (z - s • w)‖| ≤ (max M₂ 0 * ‖w‖) * s := by
    rw [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact (hlip_du.dist_le_mul _ _).trans_eq (by
      rw [Real.coe_toNNReal', dist_eq_norm, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg hs.le]; ring)
  have hfar : |‖fderiv ℝ u z - fderiv ℝ u (z - s • w)‖| ≤ 2 * max M₁ 0 := by
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le (fderiv ℝ u z) (fderiv ℝ u (z - s • w)),
      (hb₁ z).trans (le_max_left M₁ 0), (hb₁ (z - s • w)).trans (le_max_left M₁ 0)]
  have hd := norm_div_rpow_le_marchaudDomEnvelope h1 hs hnear hfar
  rwa [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _),
    abs_of_pos (Real.rpow_pos_of_pos hs α)] at hd

private theorem integrableOn_fderiv_marchaud {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) {M₁ M₂ : ℝ}
    (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    (z w : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun s : ℝ ↦ (s ^ α)⁻¹ • (fderiv ℝ u z - fderiv ℝ u (z - s • w))) (Set.Ioi 0) :=
  (integrableOn_marchaudDomEnvelope h1 h2 (max M₂ 0 * ‖w‖) (2 * max M₁ 0)).mono'
    ((((measurable_id.pow_const α).inv).smul
      ((continuous_const.sub ((hu.continuous_fderiv (by norm_num)).comp
        (continuous_const.sub
          (continuous_id.smul continuous_const)))).measurable)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs ↦
      norm_fderiv_marchaud_le h1 hu hb₁ hb₂ z w hs)

/-- Spatial Fréchet derivative of `directionalFracDeriv α v u` for bounded `C²` `u` with bounded
first and second derivatives (`α ∈ (1, 2)`): differentiation commutes with the Marchaud integral. -/
theorem hasFDerivAt_directionalFracDeriv {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (v : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (directionalFracDeriv α v u)
      (((α - 1) / Real.Gamma (2 - α)) •
        ∫ s in Set.Ioi (0 : ℝ), (s ^ α)⁻¹ • (fderiv ℝ u x - fderiv ℝ u (x - s • v))) x := by
  obtain ⟨hu_diff, _, _, hlip_u, _⟩ := lipschitz_of_contDiff_two hu hb₁ hb₂
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z s ↦ directionalFracIntegrand α v u z s
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun z s ↦
    (s ^ α)⁻¹ • (fderiv ℝ u z - fderiv ℝ u (z - s • v))
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := fun z ↦
    ((continuous_const.sub (hu.continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const)))).measurable.div
        (measurable_id.pow_const α)).aestronglyMeasurable
  have hderiv_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (bound := marchaudDomEnvelope α (max M₂ 0 * ‖v‖) (2 * max M₁ 0))
    (ball_mem_nhds x zero_lt_one) (Eventually.of_forall hF_meas)
    (integrableOn_directionalFracIntegrand h1 h2 v hlip_u hb₀ x)
    (integrableOn_fderiv_marchaud h1 h2 hu hb₁ hb₂ x v).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs z _ ↦
      norm_fderiv_marchaud_le h1 hu hb₁ hb₂ z v hs)
    (integrableOn_marchaudDomEnvelope h1 h2 (max M₂ 0 * ‖v‖) (2 * max M₁ 0))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s _ z _ ↦ by
      have hd_sub := (hu_diff z).hasFDerivAt.fun_sub
        ((hu_diff (z - s • v)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (s • v)))
      simp only [ContinuousLinearMap.comp_id] at hd_sub
      exact (hd_sub.const_smul (s ^ α)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp only [F]; rw [directionalFracIntegrand_def]; simp [div_eq_inv_mul]))
  exact (hderiv_int.const_smul ((α - 1) / Real.Gamma (2 - α))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [directionalFracDeriv_def, Pi.smul_apply, smul_eq_mul])

private theorem continuous_fderiv_directionalFracDeriv_sphere {n : ℕ} {α : ℝ}
    (h1 : 1 < α) (h2 : α < 2) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u)
    {M₀ M₁ M₂ : ℝ} (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun v : UnitSphere n ↦ fderiv ℝ (directionalFracDeriv α v.1 u) x) := by
  have hdu_cont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hfun : (fun v : UnitSphere n ↦ fderiv ℝ (directionalFracDeriv α v.1 u) x) =
      fun v ↦ ((α - 1) / Real.Gamma (2 - α)) •
        ∫ s in Set.Ioi (0 : ℝ), (s ^ α)⁻¹ • (fderiv ℝ u x - fderiv ℝ u (x - s • v.1)) :=
    funext fun v ↦ (hasFDerivAt_directionalFracDeriv h1 h2 v.1 hu hb₀ hb₁ hb₂ x).fderiv
  rw [hfun]
  have hcont_int : Continuous (fun v : UnitSphere n ↦
      ∫ s in Set.Ioi (0 : ℝ), (s ^ α)⁻¹ • (fderiv ℝ u x - fderiv ℝ u (x - s • v.1))) :=
    MeasureTheory.continuous_of_dominated
      (F := fun (v : UnitSphere n) (s : ℝ) ↦
        (s ^ α)⁻¹ • (fderiv ℝ u x - fderiv ℝ u (x - s • v.1)))
      (bound := marchaudDomEnvelope α (max M₂ 0) (2 * max M₁ 0))
      (fun v ↦ (integrableOn_fderiv_marchaud h1 h2 hu hb₁ hb₂ x v.1).aestronglyMeasurable)
      (fun v ↦ (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        simpa [mem_sphere_zero_iff_norm.mp v.2] using
          norm_fderiv_marchaud_le h1 hu hb₁ hb₂ x v.1 hs)
      (integrableOn_marchaudDomEnvelope h1 h2 (max M₂ 0) (2 * max M₁ 0))
      ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ by
        have h1_c : Continuous (fun v : UnitSphere n ↦ x - s • v.1) :=
          continuous_const.sub ((continuous_const (y := s)).smul continuous_subtype_val)
        exact (continuous_const (y := (s ^ α)⁻¹)).smul
          (continuous_const.sub (hdu_cont.comp h1_c)))
  exact (continuous_const (y := (α - 1) / Real.Gamma (2 - α))).smul hcont_int

/-- Spatial Fréchet derivative of `meerschaertGrad α u` for bounded `C²` `u` with bounded first
and second derivatives (`α ∈ (1, 2)`). -/
theorem hasFDerivAt_meerschaertGrad {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (meerschaertGrad α u)
      (∫ v : UnitSphere n,
        ContinuousLinearMap.smulRight (fderiv ℝ (directionalFracDeriv α v.1 u) x) v.1
          ∂sphereMeasure n) x := by
  obtain ⟨_, _, _, hlip_u, _⟩ := lipschitz_of_contDiff_two hu hb₁ hb₂
  let G : EuclideanSpace ℝ (Fin n) → UnitSphere n → EuclideanSpace ℝ (Fin n) :=
    fun z v ↦ directionalFracDeriv α v.1 u z • v.1
  let G' : EuclideanSpace ℝ (Fin n) → UnitSphere n →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun z v ↦ ContinuousLinearMap.smulRight (fderiv ℝ (directionalFracDeriv α v.1 u) z) v.1
  let B := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hG'_cont : Continuous (G' x) :=
    (B.continuous.comp
      (continuous_fderiv_directionalFracDeriv_sphere h1 h2 hu hb₀ hb₁ hb₂ x)).clm_apply
        continuous_subtype_val
  set C : ℝ := |(α - 1) / Real.Gamma (2 - α)| *
    ∫ s in Set.Ioi (0 : ℝ), marchaudDomEnvelope α (max M₂ 0) (2 * max M₁ 0) s
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := G') (bound := fun _ : UnitSphere n ↦ C)
    (ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦ ((continuous_directionalFracDeriv_sphere h1 h2 hlip_u hb₀ z).smul
      continuous_subtype_val).aestronglyMeasurable)
    (integrable_sphere_of_continuous
      ((continuous_directionalFracDeriv_sphere h1 h2 hlip_u hb₀ x).smul continuous_subtype_val))
    hG'_cont.aestronglyMeasurable
    (ae_of_all _ fun v z _ ↦ by
      dsimp only [G']
      rw [ContinuousLinearMap.norm_smulRight_apply, mem_sphere_zero_iff_norm.mp v.2, mul_one,
        (hasFDerivAt_directionalFracDeriv h1 h2 v.1 hu hb₀ hb₁ hb₂ z).fderiv,
        norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le
          (integrableOn_marchaudDomEnvelope h1 h2 (max M₂ 0) (2 * max M₁ 0))
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)) (abs_nonneg _)
      simpa [mem_sphere_zero_iff_norm.mp v.2] using
        norm_fderiv_marchaud_le h1 hu hb₁ hb₂ z v.1 hs)
    (integrable_const C)
    (ae_of_all _ fun v z _ ↦ by
      dsimp only [G, G']
      have hd := hasFDerivAt_directionalFracDeriv h1 h2 v.1 hu hb₀ hb₁ hb₂ z
      rw [hd.fderiv]; exact hd.smul_const v.1)
  exact hderiv.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [meerschaertGrad_def, sphereFirstMoment_def])

/-- **Exact spatial divergence of `meerschaertGrad` as an isotropic hypersingular integral**:
for bounded `C²` `u` with bounded first and second derivatives and `α ∈ (1, 2)`, the divergence
equals `-(α * (α - 1) / (2 * Γ(2 - α)))` times the spherical integral of
`∫₀^∞ (2 u(x) - u(x + s v) - u(x - s v)) / s ^ (α + 1) ds`. -/
theorem sum_fderiv_meerschaertGrad_eq_hypersingular {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) {M₀ M₁ M₂ : ℝ}
    (hb₀ : ∀ y, |u y| ≤ M₀) (hb₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁)
    (hb₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n,
        (fderiv ℝ (meerschaertGrad α u) x (EuclideanSpace.single i 1)).ofLp i) =
      -(α * (α - 1) / (2 * Real.Gamma (2 - α))) *
        ∫ v : UnitSphere n,
          (∫ s in Set.Ioi (0 : ℝ),
            (2 * u x - u (x + s • v.1) - u (x - s • v.1)) / s ^ (α + 1)) ∂sphereMeasure n := by
  rw [(hasFDerivAt_meerschaertGrad h1 h2 hu hb₀ hb₁ hb₂ x).fderiv]
  obtain ⟨hu_diff, _, hdu_c, _, hlip_du⟩ := lipschitz_of_contDiff_two hu hb₁ hb₂
  let L_tr : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    ∑ i : Fin n, (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1))
  have hL_tr_apply : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      L_tr A = ∑ i : Fin n, (A (EuclideanSpace.single i 1)).ofLp i := fun A ↦ by
    simp [L_tr, EuclideanSpace.proj]
  let B := ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  have hint_A : Integrable (fun v : UnitSphere n ↦
      ContinuousLinearMap.smulRight (fderiv ℝ (directionalFracDeriv α v.1 u) x) v.1)
      (sphereMeasure n) :=
    integrable_sphere_of_continuous ((B.continuous.comp
      (continuous_fderiv_directionalFracDeriv_sphere h1 h2 hu hb₀ hb₁ hb₂ x)).clm_apply
        continuous_subtype_val)
  rw [← hL_tr_apply, ← L_tr.integral_comp_comm hint_A]
  have htr_smul : ∀ v : UnitSphere n,
      L_tr (ContinuousLinearMap.smulRight (fderiv ℝ (directionalFracDeriv α v.1 u) x) v.1) =
        fderiv ℝ (directionalFracDeriv α v.1 u) x v.1 := fun v ↦ by
    rw [hL_tr_apply]
    have hv_sum : ∑ i : Fin n, v.1.ofLp i • EuclideanSpace.single i (1 : ℝ) = v.1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ i : Fin n, ((fderiv ℝ (directionalFracDeriv α v.1 u) x (EuclideanSpace.single i 1)) •
            v.1).ofLp i
        = ∑ i : Fin n, fderiv ℝ (directionalFracDeriv α v.1 u) x
            (v.1.ofLp i • EuclideanSpace.single i 1) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [PiLp.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul]
      _ = fderiv ℝ (directionalFracDeriv α v.1 u) x v.1 := by rw [← map_sum, hv_sum]
  simp_rw [htr_smul]
  let H : UnitSphere n → ℝ := fun v ↦ fderiv ℝ (directionalFracDeriv α v.1 u) x v.1
  have hH_cont : Continuous H :=
    (continuous_fderiv_directionalFracDeriv_sphere h1 h2 hu hb₀ hb₁ hb₂ x).clm_apply
      continuous_subtype_val
  have hH_symm : ∫ v : UnitSphere n, H v ∂sphereMeasure n =
      (1 / 2 : ℝ) * ∫ v : UnitSphere n, (H v + H (-v)) ∂sphereMeasure n := by
    have hneg : ∫ v : UnitSphere n, H (-v) ∂sphereMeasure n =
        ∫ v : UnitSphere n, H v ∂sphereMeasure n := by
      have hfun : (fun v : UnitSphere n ↦ H ((LinearIsometryEquiv.neg ℝ).unitSphereEquiv v)) =
          fun v ↦ H (-v) := funext fun v ↦ congrArg H (Subtype.ext (by simp))
      simpa only [hfun] using integral_sphere_unitSphereEquiv (LinearIsometryEquiv.neg ℝ) H
    have hint1 : Integrable H (sphereMeasure n) := integrable_sphere_of_continuous hH_cont
    have hint2 : Integrable (fun v ↦ H (-v)) (sphereMeasure n) :=
      integrable_sphere_of_continuous (hH_cont.comp continuous_neg)
    rw [integral_add hint1 hint2, hneg]; ring
  rw [show (∫ v : UnitSphere n, fderiv ℝ (directionalFracDeriv α v.1 u) x v.1 ∂sphereMeasure n) =
      ∫ v : UnitSphere n, H v ∂sphereMeasure n from rfl, hH_symm]
  have hHv : ∀ w : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (directionalFracDeriv α w u) x w =
        ((α - 1) / Real.Gamma (2 - α)) *
          ∫ s in Set.Ioi (0 : ℝ), (fderiv ℝ u x w - fderiv ℝ u (x - s • w) w) / s ^ α := fun w ↦ by
    rw [(hasFDerivAt_directionalFracDeriv h1 h2 w hu hb₀ hb₁ hb₂ x).fderiv, smul_apply, smul_eq_mul]
    congr 1
    have hcomm := ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
      (integrableOn_fderiv_marchaud h1 h2 hu hb₁ hb₂ x w)).symm
    simp only [ContinuousLinearMap.apply_apply] at hcomm
    exact hcomm.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [div_eq_inv_mul])
  have hint_ray : ∀ w : EuclideanSpace ℝ (Fin n),
      IntegrableOn (fun s : ℝ ↦ (fderiv ℝ u x w - fderiv ℝ u (x - s • w) w) / s ^ α) (Set.Ioi 0) :=
    fun w ↦ IntegrableOn.congr_fun
      ((ContinuousLinearMap.apply ℝ ℝ w).integrable_comp
        (integrableOn_fderiv_marchaud h1 h2 hu hb₁ hb₂ x w))
      (fun s _ ↦ by simp [div_eq_inv_mul]) measurableSet_Ioi
  have h_ibp_ray : ∀ v : UnitSphere n, H v + H (-v) =
      -(α * (α - 1) / Real.Gamma (2 - α)) *
        ∫ s in Set.Ioi (0 : ℝ),
          (2 * u x - u (x + s • v.1) - u (x - s • v.1)) / s ^ (α + 1) := fun v ↦ by
    dsimp only [H]
    rw [show (-v : UnitSphere n).1 = -v.1 from rfl, hHv v.1, hHv (-v.1), ← mul_add]
    let φ : ℝ → ℝ := fun s ↦ 2 * u x - u (x + s • v.1) - u (x - s • v.1)
    let dφ : ℝ → ℝ := fun s ↦ -(fderiv ℝ u (x + s • v.1) v.1 - fderiv ℝ u (x - s • v.1) v.1)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (dφ s) s := fun s ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ u (x + t • v.1)) (fderiv ℝ u (x + s • v.1) v.1) s :=
        (((hu_diff (x + s • v.1)).hasFDerivAt.comp_hasDerivAt s
          (by simpa using ((hasDerivAt_id s).smul_const v.1).const_add x)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl))
      have hm : HasDerivAt (fun t : ℝ ↦ u (x - t • v.1)) (-fderiv ℝ u (x - s • v.1) v.1) s :=
        (((hu_diff (x - s • v.1)).hasFDerivAt.comp_hasDerivAt s
          (by simpa using ((hasDerivAt_id s).smul_const v.1).const_sub x)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [map_neg])
      exact (((hp.const_sub (2 * u x)).fun_sub hm).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [dφ]; ring)
    have hφ_quad : ∀ s : ℝ, 0 ≤ s → |φ s| ≤ max M₂ 0 * s ^ 2 := fun s hs ↦ by
      have hcont_d : Continuous dφ := by
        let ev := ContinuousLinearMap.apply ℝ ℝ v.1
        exact ((ev.continuous.comp (hdu_c.comp (continuous_const.add
          (continuous_id.smul continuous_const)))).sub
            (ev.continuous.comp (hdu_c.comp (continuous_const.sub
              (continuous_id.smul continuous_const))))).neg
      have hftc : ∫ t in (0 : ℝ)..s, dφ t = φ s := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
          (hcont_d.intervalIntegrable 0 s), show φ 0 = 0 by simp [φ]; ring, sub_zero]
      rw [← hftc, ← Real.norm_eq_abs]
      have h_lin_int : IntervalIntegrable (fun t : ℝ ↦ 2 * max M₂ 0 * t) volume 0 s :=
        (by fun_prop : Continuous fun t : ℝ ↦ 2 * max M₂ 0 * t).intervalIntegrable 0 s
      calc ‖∫ t in (0 : ℝ)..s, dφ t‖
          ≤ ∫ t in (0 : ℝ)..s, 2 * max M₂ 0 * t :=
            intervalIntegral.norm_integral_le_of_norm_le hs (ae_of_all _ fun t ht ↦ by
              dsimp only [dφ]; rw [norm_neg, ← sub_apply]
              calc ‖(fderiv ℝ u (x + t • v.1) - fderiv ℝ u (x - t • v.1)) v.1‖
                  ≤ dist (fderiv ℝ u (x + t • v.1)) (fderiv ℝ u (x - t • v.1)) := by
                    simpa [mem_sphere_zero_iff_norm.mp v.2, dist_eq_norm] using
                      ContinuousLinearMap.le_opNorm
                        (fderiv ℝ u (x + t • v.1) - fderiv ℝ u (x - t • v.1)) v.1
                _ ≤ max M₂ 0 * dist (x + t • v.1) (x - t • v.1) := hlip_du.dist_le_mul _ _
                _ = 2 * max M₂ 0 * t := by
                    rw [dist_eq_norm,
                      show (x + t • v.1) - (x - t • v.1) = (2 * t) • v.1 by module,
                      norm_smul, mem_sphere_zero_iff_norm.mp v.2, mul_one,
                      Real.norm_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)]; ring) h_lin_int
        _ = max M₂ 0 * s ^ 2 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
              ((hasDerivAt_pow 2 t).const_mul (max M₂ 0)).congr_deriv (by ring)) h_lin_int]; simp
    have hφ_bdd : ∀ s : ℝ, |φ s| ≤ 4 * max M₀ 0 := fun s ↦ by
      dsimp only [φ]
      have h2x : |2 * u x| ≤ 2 * max M₀ 0 := by
        rw [abs_mul, abs_of_pos zero_lt_two]; linarith [(hb₀ x).trans (le_max_left M₀ 0)]
      linarith [abs_sub (2 * u x - u (x + s • v.1)) (u (x - s • v.1)),
        abs_sub (2 * u x) (u (x + s • v.1)),
        (hb₀ (x + s • v.1)).trans (le_max_left M₀ 0),
        (hb₀ (x - s • v.1)).trans (le_max_left M₀ 0)]
    have hint_hyper : IntegrableOn (fun s : ℝ ↦ φ s / s ^ (α + 1)) (Set.Ioi 0) := by
      refine (integrableOn_marchaudDomEnvelope h1 h2 (max M₂ 0) (4 * max M₀ 0)).mono'
        (((continuous_const.sub (hu.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))).sub
            (hu.continuous.comp (continuous_const.sub
              (continuous_id.smul continuous_const)))).measurable.div
                (measurable_id.pow_const (α + 1))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦ ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs _),
        marchaudDomEnvelope_def]
      split_ifs with hs1
      · calc |φ s| / s ^ (α + 1) ≤ (max M₂ 0 * s ^ 2) / s ^ (α + 1) :=
              div_le_div_of_nonneg_right (hφ_quad s hs.le) (Real.rpow_pos_of_pos hs _).le
          _ = max M₂ 0 * s ^ (1 - α) := by
              rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast s 2, Nat.cast_ofNat,
                ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; congr 2; ring
      · calc |φ s| / s ^ (α + 1) ≤ |φ s| / s ^ α :=
              div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hs α)
                (Real.rpow_le_rpow_of_exponent_le (not_le.mp hs1).le (by linarith))
          _ ≤ (4 * max M₀ 0) / s ^ α :=
              div_le_div_of_nonneg_right (hφ_bdd s) (Real.rpow_pos_of_pos hs α).le
          _ = (4 * max M₀ 0) * s ^ (-α) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]
    let ψ : ℝ → ℝ := fun s ↦ φ s * s ^ (-α)
    have hψ0 : ψ 0 = 0 := by simp [ψ, φ, Real.zero_rpow (by linarith : -α ≠ 0)]
    have hψ_cont' : ContinuousWithinAt ψ (Set.Ici 0) 0 := by
      have h_ioi : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) := by
        rw [hψ0]
        have h_lim : Tendsto (fun s : ℝ ↦ max M₂ 0 * s ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
          have hcont := (Real.continuousAt_rpow_const 0 (2 - α) (Or.inr (by linarith))).tendsto
          rw [Real.zero_rpow (by linarith)] at hcont
          simpa using (hcont.mono_left nhdsWithin_le_nhds).const_mul (max M₂ 0)
        refine squeeze_zero_norm' ?_ h_lim
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        dsimp only [ψ]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
        calc |φ s| * s ^ (-α) ≤ (max M₂ 0 * s ^ 2) * s ^ (-α) :=
              mul_le_mul_of_nonneg_right (hφ_quad s hs.le) (Real.rpow_pos_of_pos hs _).le
          _ = max M₂ 0 * s ^ (2 - α) := by
              rw [mul_assoc, ← Real.rpow_natCast s 2, Nat.cast_ofNat, ← Real.rpow_add hs,
                sub_eq_add_neg]
      exact continuousWithinAt_Ioi_iff_Ici.mp h_ioi
    have hψ_top : Tendsto ψ atTop (𝓝 0) := by
      have h_lim_top : Tendsto (fun s : ℝ ↦ (4 * max M₀ 0) * s ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < α)).const_mul (4 * max M₀ 0)
      refine squeeze_zero_norm' ?_ h_lim_top
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      dsimp only [ψ]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)]
      exact mul_le_mul_of_nonneg_right (hφ_bdd s) (Real.rpow_pos_of_pos hs _).le
    have hψ_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt ψ (dφ s / s ^ α - α * (φ s / s ^ (α + 1))) s := fun s (hs : 0 < s) ↦
      ((hφ_deriv s).mul (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hs.ne'))).congr_deriv (by
        rw [Real.rpow_neg hs.le, show -α - 1 = -(α + 1) by ring, Real.rpow_neg hs.le]; ring)
    have hdφ_eq : ∀ s : ℝ, dφ s / s ^ α =
        -(((fderiv ℝ u x v.1 - fderiv ℝ u (x - s • v.1) v.1) / s ^ α) +
          ((fderiv ℝ u x (-v.1) - fderiv ℝ u (x - s • (-v.1)) (-v.1)) / s ^ α)) := fun s ↦ by
      dsimp only [dφ]
      rw [show x - s • (-v.1) = x + s • v.1 by rw [smul_neg, sub_neg_eq_add], map_neg, map_neg]
      ring
    have hint_dφ : IntegrableOn (fun s : ℝ ↦ dφ s / s ^ α) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((hint_ray v.1).add (hint_ray (-v.1))).neg
        (fun s _ ↦ (hdφ_eq s).symm) measurableSet_Ioi
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hψ_cont' hψ_deriv
      (hint_dφ.sub (hint_hyper.const_mul α)) hψ_top
    rw [hψ0, sub_zero, integral_sub hint_dφ (hint_hyper.const_mul α), integral_const_mul] at hibp
    have hsum_int : (∫ s in Set.Ioi (0 : ℝ),
          (fderiv ℝ u x v.1 - fderiv ℝ u (x - s • v.1) v.1) / s ^ α) +
        (∫ s in Set.Ioi (0 : ℝ),
          (fderiv ℝ u x (-v.1) - fderiv ℝ u (x - s • (-v.1)) (-v.1)) / s ^ α) =
        -∫ s in Set.Ioi (0 : ℝ), dφ s / s ^ α := by
      rw [← integral_add (hint_ray v.1) (hint_ray (-v.1)), ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
        (neg_eq_iff_eq_neg.mpr (hdφ_eq s)).symm
    have hdφ_val : ∫ s in Set.Ioi (0 : ℝ), dφ s / s ^ α =
        α * ∫ s in Set.Ioi (0 : ℝ), φ s / s ^ (α + 1) := by linarith
    rw [hsum_int, hdφ_val]; dsimp only [φ]; ring
  simp_rw [h_ibp_ray]
  rw [integral_const_mul]; ring

/-- **Exact spatial divergence of `meerschaertGrad` on real cosine plane waves**:
for `α ∈ (1, 2)` and `ξ, x ∈ ℝⁿ`,
`∇ · (meerschaertGrad α (fun y ↦ cos (2π ⟪y, ξ⟫)))(x) =
  meerschaertDivergenceConst n α * fractionalLaplacianSymbol (α / 2) ξ * cos (2π ⟪x, ξ⟫)`. -/
theorem sum_fderiv_meerschaertGrad_cos_eq {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (ξ x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n,
        (fderiv ℝ (meerschaertGrad α (fun y ↦ Real.cos (2 * Real.pi * ⟪y, ξ⟫_ℝ))) x
          (EuclideanSpace.single j 1)).ofLp j) =
      meerschaertDivergenceConst n α * TauCeti.PDE.fractionalLaplacianSymbol (α / 2) ξ *
        Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
  let Lξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (2 * Real.pi) • (innerSL ℝ ξ)
  have hLξ_apply : ∀ y, Lξ y = 2 * Real.pi * ⟪y, ξ⟫_ℝ := fun y ↦ by
    simp [Lξ, real_inner_comm]
  let uC : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.cos (2 * Real.pi * ⟪y, ξ⟫_ℝ)
  let uS : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.sin (2 * Real.pi * ⟪y, ξ⟫_ℝ)
  have huC_eq : uC = Real.cos ∘ Lξ := funext fun y ↦ by simp [uC, hLξ_apply]
  have huS_eq : uS = Real.sin ∘ Lξ := funext fun y ↦ by simp [uS, hLξ_apply]
  have huC_cd : ContDiff ℝ 2 uC := huC_eq ▸ Real.contDiff_cos.comp Lξ.contDiff
  have huS_cd : ContDiff ℝ 2 uS := huS_eq ▸ Real.contDiff_sin.comp Lξ.contDiff
  have hduC : fderiv ℝ uC = fun y ↦ (-Real.sin (Lξ y)) • Lξ := funext fun y ↦ by
    rw [huC_eq]
    exact ((Real.hasDerivAt_cos (Lξ y)).comp_hasFDerivAt y Lξ.hasFDerivAt).fderiv
  have hduS : fderiv ℝ uS = fun y ↦ (Real.cos (Lξ y)) • Lξ := funext fun y ↦ by
    rw [huS_eq]
    exact ((Real.hasDerivAt_sin (Lξ y)).comp_hasFDerivAt y Lξ.hasFDerivAt).fderiv
  have hbC1 : ∀ y, ‖fderiv ℝ uC y‖ ≤ ‖Lξ‖ := fun y ↦ by
    rw [hduC, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hbS1 : ∀ y, ‖fderiv ℝ uS y‖ ≤ ‖Lξ‖ := fun y ↦ by
    rw [hduS, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsmul_right : ∀ a : ℝ, (a • Lξ).smulRight Lξ = a • (Lξ.smulRight Lξ) := fun a ↦ by
    ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul]
  have hbC2 : ∀ y, ‖fderiv ℝ (fderiv ℝ uC) y‖ ≤ ‖Lξ.smulRight Lξ‖ := fun y ↦ by
    have hd2 : HasFDerivAt (fun z ↦ (-Real.sin (Lξ z)) • Lξ)
        (((-Real.cos (Lξ y)) • Lξ).smulRight Lξ) y := by
      simpa only [Function.comp_def] using
        (((Real.hasDerivAt_sin (Lξ y)).fun_neg.comp_hasFDerivAt y Lξ.hasFDerivAt).smul_const Lξ)
    rw [hduC, hd2.fderiv, hsmul_right, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hbS2 : ∀ y, ‖fderiv ℝ (fderiv ℝ uS) y‖ ≤ ‖Lξ.smulRight Lξ‖ := fun y ↦ by
    have hd2 : HasFDerivAt (fun z ↦ (Real.cos (Lξ z)) • Lξ)
        (((-Real.sin (Lξ y)) • Lξ).smulRight Lξ) y := by
      simpa only [Function.comp_def] using
        (((Real.hasDerivAt_cos (Lξ y)).comp_hasFDerivAt y Lξ.hasFDerivAt).smul_const Lξ)
    rw [hduS, hd2.fderiv, hsmul_right, norm_smul, Real.norm_eq_abs, abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hdC := hasFDerivAt_meerschaertGrad h1 h2 huC_cd (fun _ ↦ Real.abs_cos_le_one _) hbC1 hbC2 x
  have hdS := hasFDerivAt_meerschaertGrad h1 h2 huS_cd (fun _ ↦ Real.abs_sin_le_one _) hbS1 hbS2 x
  have hcoord_deriv : ∀ j : Fin n,
      (((fderiv ℝ (meerschaertGrad α uC) x (EuclideanSpace.single j 1)).ofLp j : ℝ) : ℂ) +
        Complex.I *
          (((fderiv ℝ (meerschaertGrad α uS) x (EuclideanSpace.single j 1)).ofLp j : ℝ) : ℂ) =
      ((2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) * meerschaertGradSymbol n α ξ j) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := fun j ↦ by
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • ej
    have hγ : HasDerivAt γ ej 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add x
    have hd_lhsC : HasDerivAt (fun t : ℝ ↦ (meerschaertGrad α uC (γ t)).ofLp j)
        ((fderiv ℝ (meerschaertGrad α uC) x ej).ofLp j) 0 := by
      have h1_d := ((EuclideanSpace.proj j).hasFDerivAt.comp (γ 0)
        (by simpa [γ] using hdC)).comp_hasDerivAt 0 hγ
      simpa [Function.comp_def, EuclideanSpace.proj, hdC.fderiv] using h1_d
    have hd_lhsS : HasDerivAt (fun t : ℝ ↦ (meerschaertGrad α uS (γ t)).ofLp j)
        ((fderiv ℝ (meerschaertGrad α uS) x ej).ofLp j) 0 := by
      have h1_d := ((EuclideanSpace.proj j).hasFDerivAt.comp (γ 0)
        (by simpa [γ] using hdS)).comp_hasDerivAt 0 hγ
      simpa [Function.comp_def, EuclideanSpace.proj, hdS.fderiv] using h1_d
    have hd_lhs : HasDerivAt (fun t : ℝ ↦
        ((meerschaertGrad α uC (γ t)).ofLp j : ℂ) +
          Complex.I * ((meerschaertGrad α uS (γ t)).ofLp j : ℂ))
        ((((fderiv ℝ (meerschaertGrad α uC) x ej).ofLp j : ℝ) : ℂ) +
          Complex.I * (((fderiv ℝ (meerschaertGrad α uS) x ej).ofLp j : ℝ) : ℂ)) 0 := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_lhsC
      have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_lhsS
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        hc.fun_add (hs.const_mul Complex.I)
    have hphase : ∀ t : ℝ, 2 * Real.pi * Complex.I * (⟪γ t, ξ⟫_ℝ : ℂ) =
        2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) +
          (t : ℂ) * (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) := fun t ↦ by
      have hinner : ⟪ej, ξ⟫_ℝ = ξ.ofLp j := by simp [ej, EuclideanSpace.inner_single_left]
      simp only [γ, inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner]
      push_cast; ring
    have hd_rhs : HasDerivAt (fun t : ℝ ↦
        meerschaertGradSymbol n α ξ j *
          Complex.exp (2 * Real.pi * Complex.I * (⟪γ t, ξ⟫_ℝ : ℂ)))
        (((2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) * meerschaertGradSymbol n α ξ j) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦
          2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) +
            (t : ℂ) * (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)))
          (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ)) 0 := by
        simpa [Complex.ofRealCLM_apply] using
          ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
            (2 * Real.pi * Complex.I * (ξ.ofLp j : ℂ))).const_add
              (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))
      refine ((hlin.cexp.const_mul (meerschaertGradSymbol n α ξ j)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [hphase t])).congr_deriv ?_
      simp; ring
    exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [uC, uS]; exact meerschaertGrad_cexp_eq_symbol h1 h2 ξ (γ t) j))
  have hsum := congrArg Complex.re
    (Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦ hcoord_deriv j)
  rw [← Finset.sum_mul, sum_meerschaertGradSymbol_eq_fractionalLaplacianSymbol h1 ξ] at hsum
  have hre_lhs : (∑ j : Fin n,
      ((((fderiv ℝ (meerschaertGrad α uC) x (EuclideanSpace.single j 1)).ofLp j : ℝ) : ℂ) +
        Complex.I *
          (((fderiv ℝ (meerschaertGrad α uS) x (EuclideanSpace.single j 1)).ofLp j : ℝ) : ℂ))).re =
      ∑ j : Fin n,
        (fderiv ℝ (meerschaertGrad α uC) x (EuclideanSpace.single j 1)).ofLp j := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hre_rhs : (((meerschaertDivergenceConst n α : ℂ) *
        (TauCeti.PDE.fractionalLaplacianSymbol (α / 2) ξ : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).re =
      meerschaertDivergenceConst n α * TauCeti.PDE.fractionalLaplacianSymbol (α / 2) ξ *
        Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul,
      show 2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) =
        ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [← hre_lhs, hsum, hre_rhs]

end KineticTransport
