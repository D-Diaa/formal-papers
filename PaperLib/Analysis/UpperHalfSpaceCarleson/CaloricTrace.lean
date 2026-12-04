module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricLittlewoodPaley
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricShift
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTrace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Forward Caloric Carleson Bound and Parabolic Duality Estimates

This module proves the forward direction of the caloric Carleson–Campanato trace theorem
(`\label{thm:uhc-caloric-trace}` part (i)) on an arbitrary nontrivial finite-dimensional real
inner product space `E`, together with the parabolic off-diagonal and Tonelli estimates used by the
converse Campanato bound and boundary trace characterization in
`PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTraceConverse`:

1. **Parabolic heat-kernel bounds and forward caloric Carleson bound**
   (`exists_norm_iteratedFDeriv_heatKernel_le_parabolic`,
   `caloricCarlesonSeminorm_heatExtension_le`, `memCaloricCarleson_heatExtension`): for every
   `α < 1` and `f ∈ ℒ_{2, n + 2α}(E)`,
   `caloricCarlesonSeminorm α (heatExtension f) ≤`
   `ENNReal.ofReal C * squareCampanatoSeminorm α f`.
2. **Parabolic off-diagonal cancellation and weight estimates**
   (`exists_norm_gradient_heatExtension_zero_mean_le`,
   `exists_integral_exterior_parabolic_weight_le`,
   `exists_lintegral_heatKernel_mul_parabolic_weight_le`): zero-mean Gaussian Hessian cancellation
   and exterior parabolic-weight integrability used in `CaloricTraceConverse`.

## Main declarations

* `MeasureTheory.exists_norm_iteratedFDeriv_heatKernel_le_parabolic`: parabolic scale-invariant
  bound `‖D^m K_t(z)‖ ≤ C * (‖z‖ + √t)^{-(n + m)}`.
* `MeasureTheory.caloricCarlesonSeminorm_heatExtension_le`: forward caloric Carleson bound for
  `α < 1`.
* `MeasureTheory.memCaloricCarleson_heatExtension`:
  `f ∈ ℒ_{2, n + 2α} → heatExtension f ∈ T^{α, 2}`.
* `MeasureTheory.exists_norm_gradient_heatExtension_zero_mean_le`: off-diagonal Gaussian Hessian
  cancellation for mean-zero `L²` test functions supported in a ball.
* `MeasureTheory.exists_integral_exterior_parabolic_weight_le`: exterior parabolic weight estimate
  for `α ∈ (-1, 1)`.
* `MeasureTheory.exists_lintegral_heatKernel_mul_parabolic_weight_le`: Tonelli kernel-weight
  estimate dominating radial truncations.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Parabolic Heat-Kernel Bounds and Forward Caloric Carleson Bound -/

section CaloricTraceForward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Parabolic scale-invariant bound for the `m`-th spatial derivative of the heat kernel:
`‖D^m K_t(z)‖ ≤ C * (‖z‖ + √t)^{-(n + m)}` for all `t > 0` and `z : E`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le_parabolic (m : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ z : E,
      ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖ ≤
        C * (‖z‖ + Real.sqrt t) ^ (-((finrank ℝ E : ℝ) + m)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m
      (show 0 ≤ n + m by linarith)
  set A₁ : ℝ := max C₁ 1 * (2 : ℝ) ^ (n + m)
  set A₂ : ℝ := C₂ * (16 * Real.pi) ^ (-n / 2) * (2 : ℝ) ^ (n + m)
  refine ⟨max A₁ A₂, by positivity, fun {t} ht z ↦ ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  by_cases hz : ‖z‖ ≤ Real.sqrt t
  · have hsum : ‖z‖ + Real.sqrt t ≤ 2 * Real.sqrt t := by linarith
    have hexp : Real.exp (-‖z‖ ^ 2 / (8 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖z‖])
        (by positivity))
    have ht_eq : t ^ (-(n + m) / 2) = (Real.sqrt t) ^ (-(n + m)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
    have hrpow : (Real.sqrt t) ^ (-(n + m)) ≤
        (2 : ℝ) ^ (n + m) * (‖z‖ + Real.sqrt t) ^ (-(n + m)) := by
      have h1 : (2 * Real.sqrt t) ^ (-(n + m)) ≤ (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsum (by linarith)
      rw [Real.mul_rpow zero_le_two hst.le] at h1
      calc (Real.sqrt t) ^ (-(n + m))
        _ = (2 : ℝ) ^ (n + m) * ((2 : ℝ) ^ (-(n + m)) * (Real.sqrt t) ^ (-(n + m))) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (n + m) * (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖
      _ ≤ C₁ * t ^ (-(n + m) / 2) * Real.exp (-‖z‖ ^ 2 / (8 * t)) := hC₁ t ht z
      _ ≤ max C₁ 1 * t ^ (-(n + m) / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))
            hexp (Real.exp_pos _).le (by positivity)
      _ = max C₁ 1 * (Real.sqrt t) ^ (-(n + m)) := by rw [mul_one, ht_eq]
      _ ≤ A₁ * (‖z‖ + Real.sqrt t) ^ (-(n + m)) := by
          dsimp only [A₁]
          linarith [mul_le_mul_of_nonneg_left hrpow (show 0 ≤ max C₁ 1 by positivity)]
      _ ≤ max A₁ A₂ * (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hz_gt : Real.sqrt t < ‖z‖ := lt_of_not_ge hz
    have hz_pos : 0 < ‖z‖ := hst.trans hz_gt
    have hsum : ‖z‖ + Real.sqrt t ≤ 2 * ‖z‖ := by linarith
    have hK4 : TauCeti.heatKernel (4 * t) z ≤
        (16 * Real.pi) ^ (-n / 2) * t ^ (-n / 2) := by
      refine (TauCeti.heatKernel_le (by positivity) z).trans_eq ?_
      rw [show 4 * Real.pi * (4 * t) = (16 * Real.pi) * t by ring,
        Real.mul_rpow (by positivity) ht.le]
    have hstep : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖ * ‖z‖ ^ (n + m) ≤
        C₂ * (16 * Real.pi) ^ (-n / 2) := by
      have h1 := hC₂ t ht z
      have htexp : t ^ ((n + m - m) / 2) * t ^ (-n / 2) = 1 := by
        rw [← Real.rpow_add ht]; convert Real.rpow_zero t; ring
      calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖ * ‖z‖ ^ (n + m)
        _ ≤ C₂ * t ^ ((n + m - m) / 2) * ((16 * Real.pi) ^ (-n / 2) * t ^ (-n / 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left hK4 (by positivity))
        _ = C₂ * (16 * Real.pi) ^ (-n / 2) * (t ^ ((n + m - m) / 2) * t ^ (-n / 2)) := by
            ring
        _ = C₂ * (16 * Real.pi) ^ (-n / 2) := by rw [htexp, mul_one]
    have hdiv : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖ ≤
        C₂ * (16 * Real.pi) ^ (-n / 2) * ‖z‖ ^ (-(n + m)) := by
      rw [Real.rpow_neg hz_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hz_pos _)]
      exact hstep
    have hrpow : ‖z‖ ^ (-(n + m)) ≤
        (2 : ℝ) ^ (n + m) * (‖z‖ + Real.sqrt t) ^ (-(n + m)) := by
      have h1 : (2 * ‖z‖) ^ (-(n + m)) ≤ (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsum (by linarith)
      rw [Real.mul_rpow zero_le_two hz_pos.le] at h1
      calc ‖z‖ ^ (-(n + m))
        _ = (2 : ℝ) ^ (n + m) * ((2 : ℝ) ^ (-(n + m)) * ‖z‖ ^ (-(n + m))) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (n + m) * (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖
      _ ≤ A₂ * (‖z‖ + Real.sqrt t) ^ (-(n + m)) := by
          dsimp only [A₂]
          calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) z‖
            _ ≤ C₂ * (16 * Real.pi) ^ (-n / 2) * ‖z‖ ^ (-(n + m)) := hdiv
            _ ≤ C₂ * (16 * Real.pi) ^ (-n / 2) *
                  ((2 : ℝ) ^ (n + m) * (‖z‖ + Real.sqrt t) ^ (-(n + m))) :=
                mul_le_mul_of_nonneg_left hrpow (by positivity)
            _ = _ := by ring
      _ ≤ max A₁ A₂ * (‖z‖ + Real.sqrt t) ^ (-(n + m)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform spatial gradient decay `‖fderiv (heatKernel t) z‖ ≤ C ‖z‖^{-(n + 1)}` for `z ≠ 0`,
`t > 0`. -/
theorem exists_norm_fderiv_heatKernel_le_rpow :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ {z : E}, z ≠ 0 →
      ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z‖ ≤
        C * ‖z‖ ^ (-((finrank ℝ E : ℝ) + 1)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_iteratedFDeriv_heatKernel_le_parabolic (E := E) 1
  refine ⟨C, hC, fun {t} ht {z} hz ↦ ?_⟩
  have h1 := hbd ht z
  rw [norm_iteratedFDeriv_one, Nat.cast_one] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz)
    (le_add_of_nonneg_right (Real.sqrt_nonneg t))
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])

/-- Tail integrability of `f - c` whenever `f` has algebraic tail integrability. -/
theorem integrable_tail_sub_const {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) (c : ℝ) :
    Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - c|) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  refine (hf_tail.add (integrable_one_add_norm_rpow_neg_heat.const_mul |c|)).mono'
    (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
      (hf_meas.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change (1 + ‖y‖) ^ (-(n + 1)) * |f y - c| ≤
    (1 + ‖y‖) ^ (-(n + 1)) * |f y| + |c| * (1 + ‖y‖) ^ (-(n + 1))
  have htri : |f y - c| ≤ |f y| + |c| := abs_sub _ _
  have hpos : 0 ≤ (1 + ‖y‖) ^ (-(n + 1)) := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- Pointwise gradient splitting for `f - c = floc + ffar`. -/
private lemma spatialGradNormSq_heatExtension_split {f floc ffar : E → ℝ} {c : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hloc_meas : AEStronglyMeasurable floc volume)
    (hloc_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |floc y|) volume)
    (hfar_meas : AEStronglyMeasurable ffar volume)
    (hfar_tail : Integrable (fun y : E ↦
      (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |ffar y|) volume)
    (hsum : ∀ y : E, floc y + ffar y = f y - c) (x : E) {t : ℝ} (ht : 0 < t) :
    spatialGradNormSq (heatExtension f) x t ≤
      2 * spatialGradNormSq (heatExtension floc) x t +
        2 * spatialGradNormSq (heatExtension ffar) x t := by
  have heq : (fun z : E ↦ heatExtension f z t) =
      fun z : E ↦ (heatExtension floc z t + heatExtension ffar z t) + c := by
    ext z
    have h1 := heatExtension_sub_const_of_tail hf_meas hf_tail c z ht
    have h2 : heatExtension (fun y ↦ f y - c) z t =
        heatExtension floc z t + heatExtension ffar z t := by
      simp only [heatExtension_def]
      rw [← integral_add (integrable_heatKernel_mul_of_tail hloc_meas hloc_tail z ht)
        (integrable_heatKernel_mul_of_tail hfar_meas hfar_tail z ht)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [← mul_add, hsum y]
    linarith
  have hd1 :=
    (hasFDerivAt_heatExtension_spatial_of_tail hloc_meas hloc_tail x ht).2.differentiableAt
  have hd2 :=
    (hasFDerivAt_heatExtension_spatial_of_tail hfar_meas hfar_tail x ht).2.differentiableAt
  rw [spatialGradNormSq_def, spatialGradNormSq_def, spatialGradNormSq_def, heq,
    fderiv_add_const, fderiv_fun_add hd1 hd2]
  set a := fderiv ℝ (fun z ↦ heatExtension floc z t) x
  set b := fderiv ℝ (fun z ↦ heatExtension ffar z t) x
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Local Carleson box estimate for `floc ∈ L²(E)`. -/
private lemma lintegral_box_spatialGradNormSq_loc [Nontrivial E] {floc : E → ℝ}
    (hfloc : MemLp floc 2 volume) (x₀ : E) (r : ℝ) :
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (heatExtension floc) x t) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : E, floc x ^ 2) := by
  have hlp := integral_spatialGradNormSq_heatExtension hfloc
  have hlp_int := integrable_spatialGradNormSq_heatExtension hfloc
  calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
          ENNReal.ofReal (spatialGradNormSq (heatExtension floc) x t)
    _ ≤ ∫⁻ x : E, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (spatialGradNormSq (heatExtension floc) x t) :=
        (setLIntegral_le_lintegral _ _).trans
          (lintegral_mono fun _ ↦ lintegral_mono_set Ioo_subset_Ioi_self)
    _ = ∫⁻ p : E × ℝ, ENNReal.ofReal (spatialGradNormSq (heatExtension floc) p.1 p.2)
          ∂((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) :=
        (lintegral_prod _ hlp_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
    _ = ENNReal.ofReal (∫ p : E × ℝ, spatialGradNormSq (heatExtension floc) p.1 p.2
          ∂((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ))))) :=
        (ofReal_integral_eq_lintegral_ofReal hlp_int
          (.of_forall fun p ↦ spatialGradNormSq_nonneg _ p.1 p.2)).symm
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : E, floc x ^ 2) := by
        rw [integral_prod _ hlp_int, hlp]

/-- Pointwise far-field gradient bound on `ball x₀ r × (0, ∞)` for
`ffar = 1_{(2B)ᶜ}(f - c2B)`. -/
private lemma spatialGradNormSq_heatExtension_far_le [Nontrivial E] {α : ℝ} (hα_lt : α < 1)
    {C_d C_t : ℝ} (hC_d : 0 < C_d)
    (hbd_d : ∀ {t : ℝ}, 0 < t → ∀ {z : E}, z ≠ 0 →
      ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z‖ ≤ C_d * ‖z‖ ^ (-((finrank ℝ E : ℝ) + 1)))
    (hbd_t : ∀ {f : E → ℝ}, MemSquareCampanato α f → ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ,
          ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - ⨍ z in ball x₀ (2 * r), f z| ≤
        C_t * r ^ (α - 1) * (squareCampanatoSeminorm α f).toReal)
    {f : E → ℝ} (hf : MemSquareCampanato α f) (x₀ : E) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∈ ball x₀ r) {t : ℝ} (ht : 0 < t) :
    spatialGradNormSq (heatExtension
        ((ball x₀ (2 * r))ᶜ.indicator (fun y ↦ f y - ⨍ z in ball x₀ (2 * r), f z))) x t ≤
      (C_d * (2 : ℝ) ^ ((finrank ℝ E : ℝ) + 1) * C_t * r ^ (α - 1) *
        (squareCampanatoSeminorm α f).toReal) ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
  set ffar : E → ℝ := (ball x₀ (2 * r))ᶜ.indicator (fun y ↦ f y - c2B)
  have hf_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hf
  have hf_sub_tail := integrable_tail_sub_const hf.1.aestronglyMeasurable hf_tail c2B
  have hffar_meas : AEStronglyMeasurable ffar volume :=
    (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator measurableSet_ball.compl
  have hffar_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |ffar y|) volume := by
    refine hf_sub_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
      hffar_meas.norm) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ <;> simp [ffar, hy]
  have hint_tail : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      (ball x₀ (2 * r))ᶜ volume := by
    set M : ℝ := (1 + ‖x₀‖ + 2 * r) / (2 * r)
    have hM : 0 < M := by positivity
    have hcont_w : ContinuousOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1))) (ball x₀ (2 * r))ᶜ :=
      ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun y hy ↦
        Or.inl <| by
          have hge : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
          change ‖y - x₀‖ ≠ 0; linarith)
    refine ((hf_sub_tail.const_mul (M ^ (n + 1))).integrableOn).mono'
      ((hcont_w.aestronglyMeasurable measurableSet_ball.compl).mul
        ((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm))
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ ?_)
    have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
    have h1y : 1 + ‖y‖ ≤ M * ‖y - x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add y x₀
      have hM1 : 1 ≤ M := (one_le_div (by positivity)).mpr (by linarith [norm_nonneg x₀])
      have hMr : 1 + ‖x₀‖ + 2 * r = M * (2 * r) := (div_mul_cancel₀ _ (by positivity)).symm
      nlinarith [norm_nonneg (y - x₀)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hM).mpr h1y)
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM.le,
      ← Real.rpow_neg hM.le, neg_neg]
  have hfd := hasFDerivAt_heatExtension_spatial_of_tail hffar_meas hffar_tail x ht
  rw [spatialGradNormSq_def, hfd.2.fderiv]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖∫ y : E, ffar y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
    _ ≤ ∫ y : E, ‖ffar y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in (ball x₀ (2 * r))ᶜ,
          |f y - c2B| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ := by
        rw [← integral_indicator measurableSet_ball.compl]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ <;> simp [ffar, hy, norm_smul]
    _ ≤ ∫ y in (ball x₀ (2 * r))ᶜ,
          (C_d * (2 : ℝ) ^ (n + 1)) * (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) := by
        refine setIntegral_mono_on ?_ (hint_tail.const_mul _) measurableSet_ball.compl
          fun y hy ↦ ?_
        · exact hfd.1.norm.integrableOn.congr_fun (fun y hy ↦ by simp [ffar, hy, norm_smul])
            measurableSet_ball.compl
        · have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
          have hxr : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
          have hlow : (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖x - y‖ := by
            have htri := norm_le_norm_sub_add (y - x₀) (x - x₀)
            rw [show y - x₀ - (x - x₀) = y - x by abel, norm_sub_rev y x] at htri
            linarith
          have hxy_ne : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          have hker : ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
              C_d * (2 : ℝ) ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1)) := by
            refine (hbd_d ht hxy_ne).trans ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hC_d.le
            refine (Real.rpow_le_rpow_of_nonpos (by linarith) hlow
              (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
            rw [Real.mul_rpow (by positivity) (by positivity), one_div,
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
          calc |f y - c2B| * ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)‖
            _ ≤ |f y - c2B| * (C_d * (2 : ℝ) ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1))) :=
                mul_le_mul_of_nonneg_left hker (abs_nonneg _)
            _ = _ := by ring
    _ = (C_d * (2 : ℝ) ^ (n + 1)) *
          ∫ y in (ball x₀ (2 * r))ᶜ, ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B| :=
        integral_const_mul _ _
    _ ≤ (C_d * (2 : ℝ) ^ (n + 1)) *
          (C_t * r ^ (α - 1) * (squareCampanatoSeminorm α f).toReal) :=
        mul_le_mul_of_nonneg_left (hbd_t hf x₀ hr) (by positivity)
    _ = _ := by ring

/-- Abstract subadditivity of iterated `lintegral` under `a ≤ 2 b + 2 c`. -/
private lemma lintegral_box_le_two_mul_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {A B C : α → β → ℝ≥0∞}
    (hB_meas : AEMeasurable (Function.uncurry B) (μ.prod ν))
    (hB_slice : ∀ x : α, AEMeasurable (B x) ν)
    (hsplit : ∀ x : α, ∀ᵐ t ∂ν, A x t ≤ 2 * B x t + 2 * C x t) :
    ∫⁻ x, ∫⁻ t, A x t ∂ν ∂μ ≤
      2 * (∫⁻ x, ∫⁻ t, B x t ∂ν ∂μ) + 2 * (∫⁻ x, ∫⁻ t, C x t ∂ν ∂μ) := by
  have hstep (x : α) :
      ∫⁻ t, A x t ∂ν ≤ 2 * (∫⁻ t, B x t ∂ν) + 2 * (∫⁻ t, C x t ∂ν) := by
    calc ∫⁻ t, A x t ∂ν
      _ ≤ ∫⁻ t, (2 * B x t + 2 * C x t) ∂ν := lintegral_mono_ae (hsplit x)
      _ = (∫⁻ t, 2 * B x t ∂ν) + ∫⁻ t, 2 * C x t ∂ν :=
          lintegral_add_left' ((hB_slice x).const_mul 2) _
      _ = 2 * (∫⁻ t, B x t ∂ν) + 2 * (∫⁻ t, C x t ∂ν) := by
          rw [lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
  calc ∫⁻ x, ∫⁻ t, A x t ∂ν ∂μ
    _ ≤ ∫⁻ x, (2 * (∫⁻ t, B x t ∂ν) + 2 * (∫⁻ t, C x t ∂ν)) ∂μ := lintegral_mono hstep
    _ = (∫⁻ x, 2 * ∫⁻ t, B x t ∂ν ∂μ) + ∫⁻ x, 2 * ∫⁻ t, C x t ∂ν ∂μ :=
        lintegral_add_left' (hB_meas.lintegral_prod_right'.const_mul 2) _
    _ = 2 * (∫⁻ x, ∫⁻ t, B x t ∂ν ∂μ) + 2 * (∫⁻ x, ∫⁻ t, C x t ∂ν ∂μ) := by
        rw [lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]

/-- Subadditivity of the parabolic box `lintegral` under the `2 a + 2 b` gradient split. -/
private lemma lintegral_box_split_two {u v w : E → ℝ → ℝ}
    (hv : IsCaloricOnUpperHalfSpace v) (x₀ : E) (r : ℝ)
    (hsplit : ∀ x : E, ∀ {t : ℝ}, 0 < t →
      spatialGradNormSq u x t ≤ 2 * spatialGradNormSq v x t + 2 * spatialGradNormSq w x t) :
    ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x t) ≤
      2 * (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq v x t)) +
      2 * (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq w x t)) := by
  have hcont_p : ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq v p.1 p.2)
      (Set.univ ×ˢ Ioo (0 : ℝ) (r ^ 2)) :=
    (continuousOn_spatialGradNormSq_of_caloric hv).mono
      (Set.prod_mono Subset.rfl Ioo_subset_Ioi_self)
  have hmeas_p : AEMeasurable
      (Function.uncurry fun x t ↦ ENNReal.ofReal (spatialGradNormSq v x t))
      ((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) (r ^ 2)))) := by
    have h1 := (hcont_p.aestronglyMeasurable
      (μ := (volume : Measure E).prod (volume : Measure ℝ))
      (MeasurableSet.univ.prod measurableSet_Ioo)).aemeasurable.ennreal_ofReal
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact h1.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmeas_slice (x : E) : AEMeasurable
      (fun t ↦ ENNReal.ofReal (spatialGradNormSq v x t)) (volume.restrict (Ioo (0 : ℝ) (r ^ 2))) :=
    ((hcont_p.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨mem_univ x, ht⟩).aestronglyMeasurable
      measurableSet_Ioo).aemeasurable.ennreal_ofReal
  refine lintegral_box_le_two_mul_add hmeas_p hmeas_slice fun x ↦
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  refine (ENNReal.ofReal_le_ofReal (hsplit x ht.1)).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (spatialGradNormSq_nonneg _ _ _))
      (mul_nonneg zero_le_two (spatialGradNormSq_nonneg _ _ _)),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **Forward caloric Carleson–Campanato bound** (`\label{thm:uhc-caloric-trace}`(i)):
for `[Nontrivial E]` and `α < 1`, there exists `C > 0` depending only on `E` and `α` such that
every `f ∈ ℒ_{2, n + 2α}(E)` satisfies
`caloricCarlesonSeminorm α (heatExtension f) ≤ ENNReal.ofReal C * squareCampanatoSeminorm α f`. -/
theorem caloricCarlesonSeminorm_heatExtension_le [Nontrivial E] {α : ℝ} (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemSquareCampanato α f →
      caloricCarlesonSeminorm α (heatExtension f) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm α f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_fderiv_heatKernel_le_rpow (E := E)
  obtain ⟨C_t, hC_t, hbd_t⟩ := setIntegral_dyadic_tail_le_of_memSquareCampanato (E := E) hα_lt
  set C_sq : ℝ := (2 : ℝ) ^ (n + 2 * α) + 2 * vB * (C_d * (2 : ℝ) ^ (n + 1) * C_t) ^ 2
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {f} hf ↦ ?_⟩
  set S : ℝ := (squareCampanatoSeminorm α f).toReal
  have hS_eq : squareCampanatoSeminorm α f = ENNReal.ofReal S :=
    (ENNReal.ofReal_toReal hf.2.ne).symm
  rw [hS_eq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), caloricCarlesonSeminorm_def]
  refine (ENNReal.rpow_le_rpow (y := ENNReal.ofReal (C_sq * S ^ 2))
    (iSup₂_le fun x₀ r ↦ iSup_le fun hr ↦ ?_) (by positivity)).trans_eq ?_
  · set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
    set floc : E → ℝ := (ball x₀ (2 * r)).indicator (fun y ↦ f y - c2B)
    set ffar : E → ℝ := (ball x₀ (2 * r))ᶜ.indicator (fun y ↦ f y - c2B)
    have hf_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hf
    have hf_sub_tail := integrable_tail_sub_const hf.1.aestronglyMeasurable hf_tail c2B
    have hball_sq : ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((f y - c2B) ^ 2) ≤
        ENNReal.ofReal ((2 * r) ^ (n + 2 * α) * S ^ 2) := by
      have hle := le_squareCampanatoSeminorm_sq_ball (α := α) (f := f) x₀
        (by positivity : 0 < 2 * r)
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal ((2 * r) ^ (n + 2 * α)))) hle
      have hcancel : ENNReal.ofReal ((2 * r) ^ (n + 2 * α)) *
          ENNReal.ofReal ((2 * r) ^ (-(n + 2 * α))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul, hS_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at hmul
      refine (lintegral_mono fun y ↦ ?_).trans hmul
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
    have hfloc_mem2 : MemLp floc 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        ((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator
          measurableSet_ball)).mpr ?_
      refine ⟨(((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator
          measurableSet_ball).norm.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
      have heq : (fun y : E ↦ ENNReal.ofReal (‖floc y‖ ^ 2)) =
          (ball x₀ (2 * r)).indicator (fun y ↦ ENNReal.ofReal ((f y - c2B) ^ 2)) := by
        ext y; by_cases hy : y ∈ ball x₀ (2 * r)
        · simp [floc, hy, Real.norm_eq_abs, sq_abs]
        · simp [floc, hy]
      change ∫⁻ y : E, ENNReal.ofReal (‖floc y‖ ^ 2) < (⊤ : ℝ≥0∞)
      rw [heq, lintegral_indicator measurableSet_ball]
      exact lt_of_le_of_lt hball_sq ENNReal.ofReal_lt_top
    have hfloc_tail := integrable_algebraic_tail_of_memLp_two hfloc_mem2
    have hffar_meas : AEStronglyMeasurable ffar volume :=
      (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).indicator
        measurableSet_ball.compl
    have hffar_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |ffar y|) volume := by
      refine hf_sub_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
        hffar_meas.norm) (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
      by_cases hy : y ∈ (ball x₀ (2 * r))ᶜ <;> simp [ffar, hy]
    have hloc_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (heatExtension floc) x t) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r) ^ (n + 2 * α) * S ^ 2) := by
      refine (lintegral_box_spatialGradNormSq_loc hfloc_mem2 x₀ r).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hfloc_L2 : ∫ x : E, floc x ^ 2 ≤ (2 * r) ^ (n + 2 * α) * S ^ 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
          ofReal_integral_eq_lintegral_ofReal hfloc_mem2.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
        have heq : (fun y : E ↦ ENNReal.ofReal (floc y ^ 2)) =
            (ball x₀ (2 * r)).indicator (fun y ↦ ENNReal.ofReal ((f y - c2B) ^ 2)) := by
          ext y; by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [floc, hy]
        rw [heq, lintegral_indicator measurableSet_ball]
        exact hball_sq
      linarith [mul_le_mul_of_nonneg_left hfloc_L2 (show (0 : ℝ) ≤ 1 / 2 by positivity)]
    have hfar_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (heatExtension ffar) x t) ≤
        ENNReal.ofReal (vB * (C_d * (2 : ℝ) ^ (n + 1) * C_t) ^ 2 * r ^ (n + 2 * α) * S ^ 2) := by
      set M_far : ℝ := (C_d * (2 : ℝ) ^ (n + 1) * C_t * r ^ (α - 1) * S) ^ 2
      have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ n * vB) := by
        rw [Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.ofReal_mul (by positivity),
          show r ^ n = r ^ finrank ℝ E from Real.rpow_natCast r (finrank ℝ E),
          show ENNReal.ofReal vB = volume (ball (0 : E) 1) from by
            dsimp only [vB]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
      calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal (spatialGradNormSq (heatExtension ffar) x t)
        _ ≤ ∫⁻ _ in ball x₀ r, ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal M_far :=
            setLIntegral_mono' measurableSet_ball fun x hx ↦
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                ENNReal.ofReal_le_ofReal
                  (spatialGradNormSq_heatExtension_far_le hα_lt hC_d hbd_d hbd_t hf x₀ hr hx ht.1)
        _ = ENNReal.ofReal M_far * ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ n * vB) := by
            rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, sub_zero, hvol]
        _ = ENNReal.ofReal (vB * (C_d * (2 : ℝ) ^ (n + 1) * C_t) ^ 2 *
              r ^ (n + 2 * α) * S ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hrp : (r ^ (α - 1)) ^ 2 * r ^ 2 * r ^ n = r ^ (n + 2 * α) := by
              rw [← Real.rpow_natCast (r ^ (α - 1)) 2, ← Real.rpow_mul hr.le,
                ← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr]
              congr 1; push_cast; ring
            calc M_far * r ^ 2 * (r ^ n * vB)
              _ = vB * (C_d * (2 : ℝ) ^ (n + 1) * C_t) ^ 2 *
                    ((r ^ (α - 1)) ^ 2 * r ^ 2 * r ^ n) * S ^ 2 := by dsimp [M_far]; ring
              _ = _ := by rw [hrp]
    have hsplit : ∀ x : E, ∀ {t : ℝ}, 0 < t →
        spatialGradNormSq (heatExtension f) x t ≤
          2 * spatialGradNormSq (heatExtension floc) x t +
            2 * spatialGradNormSq (heatExtension ffar) x t :=
      fun x {_} ht ↦ spatialGradNormSq_heatExtension_split (c := c2B)
        hf.1.aestronglyMeasurable hf_tail hfloc_mem2.aestronglyMeasurable hfloc_tail
        hffar_meas hffar_tail
        (fun y ↦ by by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [floc, ffar, hy]) x ht
    have hcomb : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
        ENNReal.ofReal (spatialGradNormSq (heatExtension f) x t) ≤
        ENNReal.ofReal (C_sq * r ^ (n + 2 * α) * S ^ 2) := by
      refine (lintegral_box_split_two
        (isCaloricOnUpperHalfSpace_heatExtension_of_tail hfloc_mem2.aestronglyMeasurable hfloc_tail)
        x₀ r hsplit).trans ?_
      have h2l : 2 * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (heatExtension floc) x t) ≤
          2 * ENNReal.ofReal ((1 / 2 : ℝ) * (2 * r) ^ (n + 2 * α) * S ^ 2) :=
        mul_le_mul_right hloc_le 2
      have h2f : 2 * ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (heatExtension ffar) x t) ≤
          2 * ENNReal.ofReal (vB * (C_d * (2 : ℝ) ^ (n + 1) * C_t) ^ 2 *
            r ^ (n + 2 * α) * S ^ 2) :=
        mul_le_mul_right hfar_le 2
      refine (add_le_add h2l h2f).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [Real.mul_rpow zero_le_two hr.le]; dsimp only [C_sq]; ring
    calc ENNReal.ofReal (r ^ (-(2 * α + n))) *
          ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (heatExtension f) x t)
      _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
            ENNReal.ofReal (C_sq * r ^ (n + 2 * α) * S ^ 2) := mul_le_mul_right hcomb _
      _ = ENNReal.ofReal (C_sq * S ^ 2) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 1
          have hcancel : r ^ (-(2 * α + n)) * r ^ (n + 2 * α) = 1 := by
            rw [← Real.rpow_add hr, show -(2 * α + n) + (n + 2 * α) = 0 by ring, Real.rpow_zero]
          calc r ^ (-(2 * α + n)) * (C_sq * r ^ (n + 2 * α) * S ^ 2)
            _ = C_sq * (r ^ (-(2 * α + n)) * r ^ (n + 2 * α)) * S ^ 2 := by ring
            _ = C_sq * S ^ 2 := by rw [hcancel, mul_one]
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow hC_sq.le (sq_nonneg S), ← Real.sqrt_eq_rpow,
      ← Real.rpow_natCast S 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    push_cast; norm_num; rfl

/-- **Forward caloric Carleson membership**: for `[Nontrivial E]` and `α < 1`,
`f ∈ ℒ_{2, n + 2α}(E)` implies `heatExtension f ∈ T^{α, 2}(E × (0, ∞))`. -/
theorem memCaloricCarleson_heatExtension [Nontrivial E] {α : ℝ} (hα_lt : α < 1)
    {f : E → ℝ} (hf : MemSquareCampanato α f) :
    MemCaloricCarleson α (heatExtension f) := by
  refine ⟨isCaloricOnUpperHalfSpace_heatExtension hα_lt hf, ?_⟩
  obtain ⟨C, _, hle⟩ := caloricCarlesonSeminorm_heatExtension_le (E := E) hα_lt
  exact lt_of_le_of_lt (hle hf) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)

end CaloricTraceForward

/-! ### 2. Parabolic Off-Diagonal Cancellation and Weight Estimates -/

section ParabolicDualityEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `MemLp f 2 (volume.restrict (ball x₀ r))` implies `IntegrableOn f (ball x₀ r) volume`. -/
theorem integrableOn_ball_of_memLp_two {f : E → ℝ} {x₀ : E} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball x₀ r))) :
    IntegrableOn f (ball x₀ r) volume := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact hf.integrable one_le_two

/-- Cauchy–Schwarz inequality for nonnegative `L²` functions on an arbitrary measure space. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ a, f a * g a ∂μ ≤ Real.sqrt (∫ a, f a ^ 2 ∂μ) * Real.sqrt (∫ a, g a ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate (2 : ℝ) (2 : ℝ) := Real.HolderConjugate.two_two
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf2 hg2
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h

/-- Parabolic off-diagonal cancellation for a zero-mean test function `φ ∈ L²(E)` supported in
`ball x₀ r`: outside `ball x₀ (2r) × (0, 4r²)`,
`‖∇_x (heatExtension φ · t) x‖ ≤ C * r * (‖x - x₀‖ + √t)^{-(n + 2)} * ∫_{B(x₀, r)} |φ|`. -/
theorem exists_norm_gradient_heatExtension_zero_mean_le :
    ∃ C > 0, ∀ {φ : E → ℝ}, MemLp φ 2 volume → ∀ (x₀ : E) {r : ℝ}, 0 < r →
      (∀ y ∉ ball x₀ r, φ y = 0) → (∫ y : E, φ y = 0) →
      ∀ (x : E) {t : ℝ}, 0 < t → (x, t) ∉ ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2) →
        ‖∇ (fun z ↦ heatExtension φ z t) x‖ ≤
          C * r * (‖x - x₀‖ + Real.sqrt t) ^ (-((finrank ℝ E : ℝ) + 2)) *
            ∫ y in ball x₀ r, |φ y| := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_iteratedFDeriv_heatKernel_le_parabolic (E := E) 2
  refine ⟨C₂ * (2 : ℝ) ^ (n + 2), by positivity,
    fun {φ} hφ x₀ {r} hr hsupp hmean x {t} ht hout ↦ ?_⟩
  have hφ_tail := integrable_algebraic_tail_of_memLp_two hφ
  have hφ_int : Integrable φ volume := by
    have h1 : IntegrableOn φ (ball x₀ r) volume :=
      integrableOn_ball_of_memLp_two (hφ.restrict (ball x₀ r))
    refine (h1.integrable_indicator measurableSet_ball).congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ r
    · simp [hy]
    · simp [hy, hsupp y hy]
  have hfd := hasFDerivAt_heatExtension_spatial_of_tail hφ.aestronglyMeasurable hφ_tail x ht
  rw [gradient, LinearIsometryEquiv.norm_map, hfd.2.fderiv]
  set L₀ : E →L[ℝ] ℝ := fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - x₀)
  have hzero : ∫ y : E, φ y • L₀ = 0 := by
    rw [integral_smul_const, hmean, zero_smul]
  have hsub_eq : ∫ y : E, φ y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) =
      ∫ y in ball x₀ r, φ y • (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀) := by
    have h1 : ∫ y : E, φ y • (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀) =
        (∫ y : E, φ y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) -
          ∫ y : E, φ y • L₀ := by
      simp_rw [smul_sub]
      exact integral_sub hfd.1 (hφ_int.smul_const L₀)
    rw [hzero, sub_zero] at h1
    rw [← h1, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ r <;> simp [hy, hsupp]
  rw [hsub_eq]
  have hdiff_bound (y : E) (hy : y ∈ ball x₀ r) :
      ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀‖ ≤
        C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) := by
    have hyr : ‖y - x₀‖ < r := mem_ball_iff_norm.mp hy
    have hseg : ∀ w ∈ segment ℝ (x - x₀) (x - y),
        (1 / 2 : ℝ) * (‖x - x₀‖ + Real.sqrt t) ≤ ‖w‖ + Real.sqrt t := by
      intro w hw
      rw [segment_eq_image] at hw
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hw
      dsimp only
      have hw_eq : (1 - s) • (x - x₀) + s • (x - y) = (x - x₀) - s • (y - x₀) := by
        module
      rw [hw_eq]
      have hs_le : ‖s • (y - x₀)‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg hs0]
        calc s * ‖y - x₀‖ ≤ 1 * r := mul_le_mul hs1 hyr.le (norm_nonneg _) zero_le_one
          _ = r := one_mul r
      have htri : ‖x - x₀‖ - r ≤ ‖(x - x₀) - s • (y - x₀)‖ := by
        have h1 := norm_sub_norm_le (x - x₀) (s • (y - x₀))
        linarith
      have hout' : 2 * r ≤ ‖x - x₀‖ ∨ 4 * r ^ 2 ≤ t := by
        by_contra h
        push Not at h
        exact hout ⟨mem_ball_iff_norm.mpr h.1, ht, h.2⟩
      rcases hout' with hx_out | ht_out
      · linarith [Real.sqrt_nonneg t]
      · have h2r : 2 * r ≤ Real.sqrt t := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        linarith [norm_nonneg ((x - x₀) - s • (y - x₀))]
    have hK_diff : ∀ w ∈ segment ℝ (x - x₀) (x - y),
        DifferentiableAt ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) w := fun w _ ↦
      ((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero w
    have hM_bd : ∀ w ∈ segment ℝ (x - x₀) (x - y),
        ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) w‖ ≤
          C₂ * (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) := by
      intro w hw
      have h2 := hbd₂ ht w
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, Nat.cast_ofNat] at h2
      refine h2.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₂.le
      have hpos_half : 0 < (1 / 2 : ℝ) * (‖x - x₀‖ + Real.sqrt t) := by
        have := Real.sqrt_pos.mpr ht; positivity
      refine (Real.rpow_le_rpow_of_nonpos hpos_half (hseg w hw) (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), one_div,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := segment ℝ (x - x₀) (x - y)) (f := fderiv ℝ (TauCeti.heatKernel t : E → ℝ))
      (fun w hw ↦ hK_diff w hw) hM_bd (convex_segment _ _)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    have hsub_vec : (x - y) - (x - x₀) = -(y - x₀) := by abel
    rw [hsub_vec, norm_neg] at hmvt
    calc ‖fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀‖
      _ ≤ C₂ * (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) * ‖y - x₀‖ := hmvt
      _ ≤ C₂ * (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) * r :=
          mul_le_mul_of_nonneg_left hyr.le (by positivity)
      _ = _ := by ring
  calc ‖∫ y in ball x₀ r, φ y • (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀)‖
    _ ≤ ∫ y in ball x₀ r, ‖φ y • (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) - L₀)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in ball x₀ r,
          (C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2))) * |φ y| := by
        refine setIntegral_mono_on ?_ (hφ_int.norm.integrableOn.const_mul _) measurableSet_ball
          fun y hy ↦ ?_
        · exact (hfd.1.sub (hφ_int.smul_const L₀)).norm.integrableOn.congr_fun
            (fun y _ ↦ by simp [smul_sub]) measurableSet_ball
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hdiff_bound y hy) (abs_nonneg _)
    _ = _ := by rw [integral_const_mul]

/-- Spatial integral of `(‖x - x₀‖ + s)^{-(n + 2)}` over `E` equals `c * s^{-2}` for `s > 0`. -/
private lemma exists_integral_norm_add_rpow_neg_add_two :
    ∃ C > 0, ∀ (x₀ : E) {s : ℝ}, 0 < s →
      Integrable (fun x : E ↦ (‖x - x₀‖ + s) ^ (-((finrank ℝ E : ℝ) + 2))) volume ∧
      ∫ x : E, (‖x - x₀‖ + s) ^ (-((finrank ℝ E : ℝ) + 2)) = C * s ^ (-2 : ℝ) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hint1 : Integrable (fun z : E ↦ (‖z‖ + 1) ^ (-(n + 2))) volume := by
    have hjp : Integrable (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)) volume := by
      simpa only [one_pow] using TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E)
        one_ne_zero (show n < n + 2 by linarith)
    refine hjp.mono' (((continuous_norm.add continuous_const).rpow_const fun z ↦
      Or.inl (show (0 : ℝ) < ‖z‖ + 1 by positivity).ne').aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (‖z‖ + 1) ^ (-(n + 2)) = ((‖z‖ + 1) ^ 2) ^ (-(n + 2) / 2) := by
      rw [← Real.rpow_natCast (‖z‖ + 1) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg z]) (by linarith)
  set C : ℝ := ∫ z : E, (‖z‖ + 1) ^ (-(n + 2))
  have hC : 0 < C := integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E))
    ((continuous_norm.add continuous_const).rpow_const fun z ↦
      Or.inl (show (0 : ℝ) < ‖z‖ + 1 by positivity).ne') hint1
    (fun z ↦ Real.rpow_nonneg (by positivity) _) (by simp)
  refine ⟨C, hC, fun x₀ {s} hs ↦ ?_⟩
  have hscale_eq (z : E) :
      (‖s • z‖ + s) ^ (-(n + 2)) = s ^ (-(n + 2)) * (‖z‖ + 1) ^ (-(n + 2)) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le,
      show s * ‖z‖ + s = s * (‖z‖ + 1) by ring, Real.mul_rpow hs.le (by positivity)]
  have hint_zero : Integrable (fun z : E ↦ (‖z‖ + s) ^ (-(n + 2))) volume := by
    have h1 : Integrable (fun z : E ↦ (‖s • z‖ + s) ^ (-(n + 2))) volume := by
      simp_rw [hscale_eq]; exact hint1.const_mul _
    exact (integrable_comp_smul_iff (volume : Measure E)
      (fun z : E ↦ (‖z‖ + s) ^ (-(n + 2))) hs.ne').mp h1
  refine ⟨hint_zero.comp_sub_right x₀, ?_⟩
  rw [integral_sub_right_eq_self (fun z : E ↦ (‖z‖ + s) ^ (-(n + 2))) x₀]
  have hsm := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun z : E ↦ (‖z‖ + s) ^ (-(n + 2))) s (hR := hs.le)
  rw [smul_eq_mul] at hsm
  have hpow_ne : s ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hs.ne'
  have h1 : ∫ x : E, (‖s • x‖ + s) ^ (-(n + 2)) = s ^ (-(n + 2)) * C := by
    simp_rw [hscale_eq, integral_const_mul]; rfl
  rw [h1] at hsm
  have h2 : ∫ x : E, (‖x‖ + s) ^ (-(n + 2)) = s ^ finrank ℝ E * (s ^ (-(n + 2)) * C) := by
    have hinv := congrArg (s ^ finrank ℝ E * ·) hsm
    rw [mul_inv_cancel_left₀ hpow_ne] at hinv
    exact hinv.symm
  rw [h2, ← Real.rpow_natCast s (finrank ℝ E)]
  calc s ^ n * (s ^ (-(n + 2)) * C)
    _ = C * (s ^ n * s ^ (-(n + 2))) := by ring
    _ = C * s ^ (-2 : ℝ) := by rw [← Real.rpow_add hs]; congr 2; ring

/-- Exterior integral of `t^{(α - 1)/2} (‖x - x₀‖ + √t)^{-(n + 2)}` over
`(E × (0, ∞)) \ (ball x₀ (2r) × (0, 4r²))` is `≤ C r^{α - 1}` for `-1 < α < 1`. -/
theorem exists_integral_exterior_parabolic_weight_le {α : ℝ} (hα_gt : -1 < α)
    (hα_lt : α < 1) :
    ∃ C > 0, ∀ (x₀ : E) {r : ℝ}, 0 < r →
      IntegrableOn (fun p : E × ℝ ↦
          p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-((finrank ℝ E : ℝ) + 2)))
        ((Set.univ ×ˢ Ioi (0 : ℝ)) \ (ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2)))
        (volume.prod volume) ∧
      ∫ p in ((Set.univ ×ˢ Ioi (0 : ℝ)) \ (ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2))),
          p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-((finrank ℝ E : ℝ) + 2))
        ∂(volume.prod volume) ≤ C * r ^ (α - 1) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C_x, hC_x, hbd_x⟩ := exists_integral_norm_add_rpow_neg_add_two (E := E)
  have h1_int_x (x₀ : E) {r : ℝ} (hr : 0 < r) :
      IntegrableOn (fun x : E ↦ ‖x - x₀‖ ^ (-(n + 2))) (ball x₀ (2 * r))ᶜ volume ∧
      ∫ x in (ball x₀ (2 * r))ᶜ, ‖x - x₀‖ ^ (-(n + 2)) ≤
        C_x * (2 : ℝ) ^ (n + 2) * (2 * r) ^ (-2 : ℝ) := by
    have hcomp := (hbd_x x₀ (show 0 < 2 * r by positivity)).1
    have hcont : ContinuousOn (fun x : E ↦ ‖x - x₀‖ ^ (-(n + 2))) (ball x₀ (2 * r))ᶜ :=
      ((continuous_id.sub continuous_const).norm.continuousOn.rpow_const fun x hx ↦
        Or.inl <| by
          have hge : 2 * r ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hx
          change ‖x - x₀‖ ≠ 0; linarith)
    have hdom (x : E) (hx : x ∈ (ball x₀ (2 * r))ᶜ) :
        ‖x - x₀‖ ^ (-(n + 2)) ≤ (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + 2 * r) ^ (-(n + 2)) := by
      have hge : 2 * r ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hx
      have hsum : ‖x - x₀‖ + 2 * r ≤ 2 * ‖x - x₀‖ := by linarith
      have h1 : (2 * ‖x - x₀‖) ^ (-(n + 2)) ≤ (‖x - x₀‖ + 2 * r) ^ (-(n + 2)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hsum (by linarith)
      rw [Real.mul_rpow zero_le_two (by linarith)] at h1
      calc ‖x - x₀‖ ^ (-(n + 2))
        _ = (2 : ℝ) ^ (n + 2) * ((2 : ℝ) ^ (-(n + 2)) * ‖x - x₀‖ ^ (-(n + 2))) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + 2 * r) ^ (-(n + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hint_c : IntegrableOn (fun x : E ↦ ‖x - x₀‖ ^ (-(n + 2))) (ball x₀ (2 * r))ᶜ volume :=
      (hcomp.const_mul _).integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_ball.compl)
        (ae_restrict_of_forall_mem measurableSet_ball.compl fun x hx ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hdom x hx)
    refine ⟨hint_c, ?_⟩
    calc ∫ x in (ball x₀ (2 * r))ᶜ, ‖x - x₀‖ ^ (-(n + 2))
      _ ≤ ∫ x in (ball x₀ (2 * r))ᶜ, (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + 2 * r) ^ (-(n + 2)) :=
          setIntegral_mono_on hint_c (hcomp.const_mul _).integrableOn measurableSet_ball.compl hdom
      _ ≤ ∫ x : E, (2 : ℝ) ^ (n + 2) * (‖x - x₀‖ + 2 * r) ^ (-(n + 2)) :=
          setIntegral_le_integral (hcomp.const_mul _) (.of_forall fun _ ↦ by positivity)
      _ = (2 : ℝ) ^ (n + 2) * (C_x * (2 * r) ^ (-2 : ℝ)) := by
          rw [integral_const_mul, (hbd_x x₀ (by positivity)).2]
      _ = _ := by ring
  set K₁ : ℝ := C_x * (2 : ℝ) ^ (α - 1) / ((1 - α) / 2)
  set K₂ : ℝ := (2 : ℝ) ^ (α + 1) / ((α + 1) / 2) *
    (C_x * (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (-2 : ℝ))
  have hK₁ : 0 < K₁ := by
    have : 0 < (1 - α) / 2 := by linarith
    positivity
  have hK₂ : 0 < K₂ := by
    have : 0 < (α + 1) / 2 := by linarith
    positivity
  refine ⟨K₁ + K₂, by positivity, fun x₀ {r} hr ↦ ?_⟩
  set F : E × ℝ → ℝ := fun p ↦ p.2 ^ ((α - 1) / 2) * (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))
  set S₁ : Set (E × ℝ) := Set.univ ×ˢ Ici (4 * r ^ 2)
  set S₂ : Set (E × ℝ) := (ball x₀ (2 * r))ᶜ ×ˢ Ioo (0 : ℝ) (4 * r ^ 2)
  set Ω : Set (E × ℝ) :=
    (Set.univ ×ˢ Ioi (0 : ℝ)) \ (ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (4 * r ^ 2))
  have hΩ_sub : Ω ⊆ S₁ ∪ S₂ := by
    rintro ⟨x, t⟩ ⟨⟨_, ht⟩, hnot⟩
    by_cases ht4 : 4 * r ^ 2 ≤ t
    · exact Or.inl ⟨mem_univ x, ht4⟩
    · refine Or.inr ⟨fun hx ↦ hnot ⟨hx, ht, lt_of_not_ge ht4⟩, ht, lt_of_not_ge ht4⟩
  have hF_nn_on : ∀ p ∈ Set.univ ×ˢ Ioi (0 : ℝ), 0 ≤ F p := fun p hp ↦
    mul_nonneg (Real.rpow_nonneg hp.2.le _) (Real.rpow_nonneg (by positivity) _)
  have hF_cont : ContinuousOn F (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun p : E × ℝ ↦ p.2 ^ ((α - 1) / 2)) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      continuousOn_snd.rpow_const fun p hp ↦ Or.inl hp.2.ne'
    have hden : ContinuousOn (fun p : E × ℝ ↦ ‖p.1 - x₀‖ + Real.sqrt p.2)
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      ((continuous_fst.sub continuous_const).norm.add
        (Real.continuous_sqrt.comp continuous_snd)).continuousOn
    refine h1.mul (hden.rpow_const fun p hp ↦ Or.inl ?_)
    have hst : 0 < Real.sqrt p.2 := Real.sqrt_pos.mpr hp.2
    exact (add_pos_of_nonneg_of_pos (norm_nonneg (p.1 - x₀)) hst).ne'
  have hS1_sub : S₁ ⊆ Set.univ ×ˢ Ioi (0 : ℝ) :=
    Set.prod_mono Subset.rfl fun t (ht : 4 * r ^ 2 ≤ t) ↦
      show (0 : ℝ) < t by nlinarith [sq_pos_of_pos hr]
  have hS2_sub : S₂ ⊆ Set.univ ×ˢ Ioi (0 : ℝ) :=
    Set.prod_mono (subset_univ _) Ioo_subset_Ioi_self
  have hS1_int : IntegrableOn F S₁ (volume.prod volume) ∧
      ∫ p in S₁, F p ∂(volume.prod volume) ≤ K₁ * r ^ (α - 1) := by
    have hmeas1 : AEStronglyMeasurable F ((volume.prod volume).restrict S₁) :=
      (hF_cont.mono hS1_sub).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ici)
    have hprod_eq : (volume.prod volume).restrict S₁ =
        (volume : Measure E).prod (volume.restrict (Ici (4 * r ^ 2))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ ((α - 3) / 2)) (Ici (4 * r ^ 2)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
    have ht_val : ∫ t in Ici (4 * r ^ 2), t ^ ((α - 3) / 2) =
        ((4 * r ^ 2) ^ ((α - 1) / 2)) / ((1 - α) / 2) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
        integral_Ioi_rpow_of_lt (by linarith) (by positivity),
        show (α - 3) / 2 + 1 = (α - 1) / 2 by ring]
      have hne1 : α - 1 ≠ 0 := by linarith
      have hne2 : 1 - α ≠ 0 := by linarith
      field_simp; ring
    have hslice (t : ℝ) (ht : 4 * r ^ 2 ≤ t) :
        Integrable (fun x : E ↦ F (x, t)) volume ∧
        ∫ x : E, F (x, t) = C_x * t ^ ((α - 3) / 2) := by
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hx := hbd_x x₀ hst
      refine ⟨?_, ?_⟩
      · dsimp only [F]; exact hx.1.const_mul (t ^ ((α - 1) / 2))
      · dsimp only [F]
        rw [integral_const_mul, hx.2, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        have hexp : (1 / 2 : ℝ) * (-2 : ℝ) = -1 := by norm_num
        rw [hexp, ← mul_assoc, mul_comm (t ^ ((α - 1) / 2)) C_x, mul_assoc, ← Real.rpow_add ht0]
        congr 2; ring
    have hF_int1 : IntegrableOn F S₁ (volume.prod volume) := by
      rw [IntegrableOn, hprod_eq]
      rw [integrable_prod_iff' (by rwa [← hprod_eq])]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ (hslice t ht).1, ?_⟩
      refine (ht_int.const_mul C_x).congr
        (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ ?_)
      have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
      dsimp only
      rw [← (hslice t ht).2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact (Real.norm_of_nonneg (hF_nn_on (x, t) ⟨mem_univ x, ht0⟩)).symm
    refine ⟨hF_int1, le_of_eq ?_⟩
    rw [hprod_eq, integral_prod_symm _ (by rwa [← hprod_eq])]
    calc ∫ t in Ici (4 * r ^ 2), ∫ x : E, F (x, t)
      _ = ∫ t in Ici (4 * r ^ 2), C_x * t ^ ((α - 3) / 2) :=
          setIntegral_congr_fun measurableSet_Ici fun t ht ↦ (hslice t ht).2
      _ = C_x * (((4 * r ^ 2) ^ ((α - 1) / 2)) / ((1 - α) / 2)) := by
          rw [integral_const_mul, ht_val]
      _ = K₁ * r ^ (α - 1) := by
          have h4r : (4 * r ^ 2) ^ ((α - 1) / 2) = (2 : ℝ) ^ (α - 1) * r ^ (α - 1) := by
            rw [show (4 : ℝ) * r ^ 2 = (2 * r) ^ 2 by ring, ← Real.rpow_natCast (2 * r) 2,
              ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * ((α - 1) / 2) = α - 1 by push_cast; ring,
              Real.mul_rpow zero_le_two hr.le]
          rw [h4r]; dsimp only [K₁]; ring
  have hS2_int : IntegrableOn F S₂ (volume.prod volume) ∧
      ∫ p in S₂, F p ∂(volume.prod volume) ≤ K₂ * r ^ (α - 1) := by
    have hprod_eq : (volume.prod volume).restrict S₂ =
        (volume.restrict (ball x₀ (2 * r))ᶜ).prod (volume.restrict (Ioo (0 : ℝ) (4 * r ^ 2))) :=
      (Measure.prod_restrict _ _).symm
    have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ ((α - 1) / 2))
        (Ioo (0 : ℝ) (4 * r ^ 2)) volume := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((α - 1) / 2)) volume 0 (4 * r ^ 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at h1
      exact h1
    have ht_val : ∫ t in Ioo (0 : ℝ) (4 * r ^ 2), t ^ ((α - 1) / 2) =
        (4 * r ^ 2) ^ ((α + 1) / 2) / ((α + 1) / 2) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by positivity),
        integral_rpow (Or.inl (by linarith))]
      have hne : (α - 1) / 2 + 1 ≠ 0 := by linarith
      rw [Real.zero_rpow hne, sub_zero, show (α - 1) / 2 + 1 = (α + 1) / 2 by ring]
    have hdom_int : IntegrableOn (fun p : E × ℝ ↦ ‖p.1 - x₀‖ ^ (-(n + 2)) * p.2 ^ ((α - 1) / 2))
        S₂ (volume.prod volume) := by
      rw [IntegrableOn, hprod_eq]
      exact (h1_int_x x₀ hr).1.mul_prod ht_int
    have hF_int2 : IntegrableOn F S₂ (volume.prod volume) := by
      refine hdom_int.mono' ((hF_cont.mono hS2_sub).aestronglyMeasurable
        (measurableSet_ball.compl.prod measurableSet_Ioo))
        (ae_restrict_of_forall_mem (measurableSet_ball.compl.prod measurableSet_Ioo) fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (hF_nn_on p (hS2_sub hp))]
      dsimp only [F]
      rw [mul_comm]
      have hx_pos : 0 < ‖p.1 - x₀‖ := by
        have hge : 2 * r ≤ ‖p.1 - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hp.1
        linarith
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hx_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (by linarith)) (Real.rpow_nonneg hp.2.1.le _)
    refine ⟨hF_int2, ?_⟩
    calc ∫ p in S₂, F p ∂(volume.prod volume)
      _ ≤ ∫ p in S₂, ‖p.1 - x₀‖ ^ (-(n + 2)) * p.2 ^ ((α - 1) / 2) ∂(volume.prod volume) := by
          refine setIntegral_mono_on hF_int2 hdom_int
            (measurableSet_ball.compl.prod measurableSet_Ioo) fun p hp ↦ ?_
          dsimp only [F]; rw [mul_comm]
          have hx_pos : 0 < ‖p.1 - x₀‖ := by
            have hge : 2 * r ≤ ‖p.1 - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hp.1
            linarith
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hx_pos (le_add_of_nonneg_right (Real.sqrt_nonneg _))
              (by linarith)) (Real.rpow_nonneg hp.2.1.le _)
      _ = (∫ x in (ball x₀ (2 * r))ᶜ, ‖x - x₀‖ ^ (-(n + 2))) *
            (∫ t in Ioo (0 : ℝ) (4 * r ^ 2), t ^ ((α - 1) / 2)) := by
          rw [hprod_eq]
          exact integral_prod_mul (f := fun x : E ↦ ‖x - x₀‖ ^ (-(n + 2)))
            (g := fun t : ℝ ↦ t ^ ((α - 1) / 2))
      _ ≤ (C_x * (2 : ℝ) ^ (n + 2) * (2 * r) ^ (-2 : ℝ)) *
            ((4 * r ^ 2) ^ ((α + 1) / 2) / ((α + 1) / 2)) := by
          rw [ht_val]
          exact mul_le_mul_of_nonneg_right (h1_int_x x₀ hr).2
            (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
      _ = K₂ * r ^ (α - 1) := by
          have h4r : (4 * r ^ 2) ^ ((α + 1) / 2) = (2 : ℝ) ^ (α + 1) * r ^ (α + 1) := by
            rw [show (4 : ℝ) * r ^ 2 = (2 * r) ^ 2 by ring, ← Real.rpow_natCast (2 * r) 2,
              ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * ((α + 1) / 2) = α + 1 by push_cast; ring,
              Real.mul_rpow zero_le_two hr.le]
          have h2r : (2 * r) ^ (-2 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) * r ^ (-2 : ℝ) :=
            Real.mul_rpow zero_le_two hr.le
          have hr_comb : r ^ (-2 : ℝ) * r ^ (α + 1) = r ^ (α - 1) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          rw [h4r, h2r]; dsimp only [K₂]
          calc C_x * (2 : ℝ) ^ (n + 2) * ((2 : ℝ) ^ (-2 : ℝ) * r ^ (-2 : ℝ)) *
                ((2 : ℝ) ^ (α + 1) * r ^ (α + 1) / ((α + 1) / 2))
            _ = ((2 : ℝ) ^ (α + 1) / ((α + 1) / 2) *
                  (C_x * (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (-2 : ℝ))) *
                (r ^ (-2 : ℝ) * r ^ (α + 1)) := by ring
            _ = _ := by rw [hr_comb]
  have hU_int : IntegrableOn F (S₁ ∪ S₂) (volume.prod volume) := hS1_int.1.union hS2_int.1
  refine ⟨hU_int.mono_set hΩ_sub, ?_⟩
  have hS1_meas : MeasurableSet S₁ := MeasurableSet.univ.prod measurableSet_Ici
  have hS2_meas : MeasurableSet S₂ := measurableSet_ball.compl.prod measurableSet_Ioo
  have hU_nn : ∀ᵐ p ∂((volume.prod volume).restrict (S₁ ∪ S₂)), 0 ≤ F p :=
    ae_restrict_of_forall_mem (hS1_meas.union hS2_meas) fun p hp ↦
      hF_nn_on p (hp.elim (fun h ↦ hS1_sub h) (fun h ↦ hS2_sub h))
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ ⟨_, ht1⟩ ⟨_, _, ht2⟩
    exact not_lt.mpr ht1 ht2
  calc ∫ p in Ω, F p ∂(volume.prod volume)
    _ ≤ ∫ p in S₁ ∪ S₂, F p ∂(volume.prod volume) :=
        setIntegral_mono_set hU_int hU_nn (Eventually.of_forall hΩ_sub)
    _ = (∫ p in S₁, F p ∂(volume.prod volume)) + ∫ p in S₂, F p ∂(volume.prod volume) :=
        setIntegral_union hS12_disj hS2_meas hS1_int.1 hS2_int.1
    _ ≤ K₁ * r ^ (α - 1) + K₂ * r ^ (α - 1) := add_le_add hS1_int.2 hS2_int.2
    _ = (K₁ + K₂) * r ^ (α - 1) := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `p ↦ p.2^{-1/2} K_{2 p.2}(p.1 - y) (‖p.1 - x₀‖ + √p.2)^{-(n + 2)}` on
`E × (0, ∞)`. -/
theorem continuousOn_heatKernel_mul_parabolic_weight (x₀ y : E) :
    ContinuousOn (fun p : E × ℝ ↦
        p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
          (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-((finrank ℝ E : ℝ) + 2)))
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hK_c : ContinuousOn (fun p : E × ℝ ↦ TauCeti.heatKernel (2 * p.2) (p.1 - y))
      (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    have hbase : ContinuousOn (fun p : E × ℝ ↦ 4 * Real.pi * (2 * p.2))
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (continuous_const.mul (continuous_const.mul continuous_snd)).continuousOn
    have hnum : ContinuousOn (fun p : E × ℝ ↦ -‖p.1 - y‖ ^ 2) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (((continuous_fst.sub continuous_const).norm.pow 2).neg).continuousOn
    have hden : ContinuousOn (fun p : E × ℝ ↦ 4 * (2 * p.2)) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (continuous_const.mul (continuous_const.mul continuous_snd)).continuousOn
    have h1 : ContinuousOn (fun p : E × ℝ ↦
        (4 * Real.pi * (2 * p.2)) ^ (-n / 2) * Real.exp (-‖p.1 - y‖ ^ 2 / (4 * (2 * p.2))))
        (Set.univ ×ˢ Ioi (0 : ℝ)) :=
      (hbase.rpow_const fun p hp ↦ Or.inl (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (mul_pos two_pos hp.2)).ne').mul
        (Real.continuous_exp.comp_continuousOn
          (hnum.div hden fun p hp ↦ (mul_pos (by norm_num) (mul_pos two_pos hp.2)).ne'))
    exact h1.congr fun p _ ↦ TauCeti.heatKernel_apply (2 * p.2) (p.1 - y)
  have ht_c : ContinuousOn (fun p : E × ℝ ↦ p.2 ^ (-1 / 2 : ℝ)) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
    continuousOn_snd.rpow_const fun p hp ↦ Or.inl hp.2.ne'
  have hden_c : ContinuousOn (fun p : E × ℝ ↦ ‖p.1 - x₀‖ + Real.sqrt p.2)
      (Set.univ ×ˢ Ioi (0 : ℝ)) :=
    ((continuous_fst.sub continuous_const).norm.add
      (Real.continuous_sqrt.comp continuous_snd)).continuousOn
  refine (ht_c.mul hK_c).mul (hden_c.rpow_const fun p hp ↦ Or.inl ?_)
  exact (add_pos_of_nonneg_of_pos (norm_nonneg (p.1 - x₀)) (Real.sqrt_pos.mpr hp.2)).ne'

/-- Tonelli kernel-weight estimate used to dominate the radial-truncation DCT in the converse
Campanato proof: for `y ∉ ball x₀ (4r)`,
`∫_{E × (0, ∞)} t^{-1/2} K_{2t}(x - y) (‖x - x₀‖ + √t)^{-(n + 2)} ≤ C ‖y - x₀‖^{-(n + 1)}`. -/
theorem exists_lintegral_heatKernel_mul_parabolic_weight_le :
    ∃ C > 0, ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {y : E}, y ∉ ball x₀ (4 * r) →
      ∫⁻ p : E × ℝ, ENNReal.ofReal
          (p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
            (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-((finrank ℝ E : ℝ) + 2)))
        ∂((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) ≤
        ENNReal.ofReal (C * ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1))) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C_x, hC_x, hbd_x⟩ := exists_integral_norm_add_rpow_neg_add_two (E := E)
  obtain ⟨C_k, hC_k, hbd_k⟩ := TauCeti.exists_norm_rpow_mul_heatKernel_le (E := E)
    (show 0 ≤ n + 2 by linarith)
  set K_A : ℝ := 2 / (n + 1)
  set K_B : ℝ := (2 : ℝ) ^ (n + 3)
  set K_C : ℝ := 2 * C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
    (2 : ℝ) ^ (n + 2)
  refine ⟨K_A + K_B + K_C, by positivity, fun x₀ {r} hr {y} hy ↦ ?_⟩
  set ρ : ℝ := ‖y - x₀‖
  have hρ4 : 4 * r ≤ ρ := by simpa [ρ, mem_ball, dist_eq_norm] using hy
  have hρ : 0 < ρ := by linarith
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))
  set G : E × ℝ → ℝ := fun p ↦
    p.2 ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * p.2) (p.1 - y) *
      (‖p.1 - x₀‖ + Real.sqrt p.2) ^ (-(n + 2))
  have hG_meas : AEMeasurable (fun p : E × ℝ ↦ ENNReal.ofReal (G p)) μ := by
    have h1 := ((continuousOn_heatKernel_mul_parabolic_weight x₀ y).aestronglyMeasurable
      (μ := volume.prod volume)
      (MeasurableSet.univ.prod measurableSet_Ioi)).aemeasurable.ennreal_ofReal
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  rw [lintegral_prod_symm _ hG_meas]
  have hsplit_t : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (G (x, t)) ≤
      (∫⁻ t in Ici (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t))) +
      (∫⁻ t in Ioo (0 : ℝ) (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t))) := by
    have hsub : Ioi (0 : ℝ) ⊆ Ici (ρ ^ 2) ∪ Ioo (0 : ℝ) (ρ ^ 2) := fun t ht ↦ by
      by_cases h : ρ ^ 2 ≤ t
      · exact Or.inl h
      · exact Or.inr ⟨ht, lt_of_not_ge h⟩
    exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
  have hA : ∫⁻ t in Ici (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t)) ≤
      ENNReal.ofReal (K_A * ρ ^ (-(n + 1))) := by
    have hinner (t : ℝ) (ht : ρ ^ 2 ≤ t) :
        ∫⁻ x : E, ENNReal.ofReal (G (x, t)) ≤ ENNReal.ofReal (t ^ (-(n + 3) / 2)) := by
      have ht0 : 0 < t := lt_of_lt_of_le (sq_pos_of_pos hρ) ht
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have hpt (x : E) : G (x, t) ≤ t ^ (-(n + 3) / 2) * TauCeti.heatKernel (2 * t) (x - y) := by
        dsimp only [G]
        have h1 : (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) ≤ (Real.sqrt t) ^ (-(n + 2)) :=
          Real.rpow_le_rpow_of_nonpos hst (le_add_of_nonneg_left (norm_nonneg _)) (by linarith)
        have h2 : t ^ (-1 / 2 : ℝ) * (Real.sqrt t) ^ (-(n + 2)) = t ^ (-(n + 3) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; ring
        calc t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y) *
              (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2))
          _ ≤ t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y) *
                (Real.sqrt t) ^ (-(n + 2)) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg ht0.le _)
                (TauCeti.heatKernel_pos (by positivity) _).le)
          _ = (t ^ (-1 / 2 : ℝ) * (Real.sqrt t) ^ (-(n + 2))) *
                TauCeti.heatKernel (2 * t) (x - y) := by ring
          _ = _ := by rw [h2]
      have hK_int : Integrable (fun x : E ↦ TauCeti.heatKernel (2 * t) (x - y)) volume :=
        (TauCeti.integrable_heatKernel (by positivity)).comp_sub_right y
      calc ∫⁻ x : E, ENNReal.ofReal (G (x, t))
        _ ≤ ∫⁻ x : E, ENNReal.ofReal (t ^ (-(n + 3) / 2) * TauCeti.heatKernel (2 * t) (x - y)) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)
        _ = ENNReal.ofReal (∫ x : E, t ^ (-(n + 3) / 2) * TauCeti.heatKernel (2 * t) (x - y)) :=
            (ofReal_integral_eq_lintegral_ofReal (hK_int.const_mul _)
              (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg ht0.le _)
                (TauCeti.heatKernel_pos (by positivity) _).le)).symm
        _ = ENNReal.ofReal (t ^ (-(n + 3) / 2)) := by
            rw [integral_const_mul, integral_sub_right_eq_self _ y,
              TauCeti.integral_heatKernel (by positivity), mul_one]
    have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(n + 3) / 2)) (Ici (ρ ^ 2)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
    calc ∫⁻ t in Ici (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t))
      _ ≤ ∫⁻ t in Ici (ρ ^ 2), ENNReal.ofReal (t ^ (-(n + 3) / 2)) :=
          setLIntegral_mono' measurableSet_Ici hinner
      _ = ENNReal.ofReal (∫ t in Ici (ρ ^ 2), t ^ (-(n + 3) / 2)) :=
          (ofReal_integral_eq_lintegral_ofReal ht_int
            (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦
              Real.rpow_nonneg ((sq_nonneg ρ).trans ht) _)).symm
      _ = ENNReal.ofReal (K_A * ρ ^ (-(n + 1))) := by
          congr 1
          rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
            integral_Ioi_rpow_of_lt (by linarith) (by positivity)]
          have h1 : -(n + 3) / 2 + 1 = -(n + 1) / 2 := by ring
          rw [h1, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le,
            show ((2 : ℕ) : ℝ) * (-(n + 1) / 2) = -(n + 1) by push_cast; ring]
          have hne : n + 1 ≠ 0 := by positivity
          dsimp only [K_A]; field_simp
  have hBC : ∫⁻ t in Ioo (0 : ℝ) (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t)) ≤
      ENNReal.ofReal ((K_B + K_C) * ρ ^ (-(n + 1))) := by
    set M_BC : ℝ := (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) +
      C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * (2 : ℝ) ^ (n + 2) *
        ρ ^ (-(n + 2))
    have hinner (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (ρ ^ 2)) :
        ∫⁻ x : E, ENNReal.ofReal (G (x, t)) ≤ ENNReal.ofReal (M_BC * t ^ (-1 / 2 : ℝ)) := by
      have ht0 : 0 < t := ht.1
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      set g₁ : E → ℝ := fun x ↦
        (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) * t ^ (-1 / 2 : ℝ) *
          TauCeti.heatKernel (2 * t) (x - y)
      set g₂ : E → ℝ := fun x ↦
        (C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * (2 : ℝ) ^ (n + 2) *
          ρ ^ (-(n + 2)) * t ^ (1 / 2 : ℝ)) * (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2))
      have hpt (x : E) : G (x, t) ≤ g₁ x + g₂ x := by
        by_cases hx : ρ / 2 ≤ ‖x - x₀‖
        · have hle : G (x, t) ≤ g₁ x := by
            dsimp only [G, g₁]
            have h1 : (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) ≤ (ρ / 2) ^ (-(n + 2)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
            have h2 : (ρ / 2) ^ (-(n + 2)) = (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) := by
              rw [div_eq_mul_inv, Real.mul_rpow hρ.le (by positivity), Real.inv_rpow zero_le_two,
                ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
            rw [h2] at h1
            calc t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y) *
                  (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2))
              _ ≤ t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y) *
                    ((2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2))) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg ht0.le _)
                    (TauCeti.heatKernel_pos (by positivity) _).le)
              _ = _ := by ring
          exact hle.trans (le_add_of_nonneg_right (by dsimp [g₂]; positivity))
        · have hle : G (x, t) ≤ g₂ x := by
            have hx_lt : ‖x - x₀‖ < ρ / 2 := lt_of_not_ge hx
            have hxy_ge : ρ / 2 ≤ ‖x - y‖ := by
              have htri := norm_le_norm_sub_add (y - x₀) (x - x₀)
              rw [show y - x₀ - (x - x₀) = y - x by abel, norm_sub_rev y x] at htri
              linarith
            have hK_bd : TauCeti.heatKernel (2 * t) (x - y) ≤
                C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * (2 : ℝ) ^ (n + 2) *
                  ρ ^ (-(n + 2)) * t := by
              have h1 := hbd_k (2 * t) (by positivity) (x - y)
              have hK4 : TauCeti.heatKernel (2 * (2 * t)) (x - y) ≤
                  (16 * Real.pi) ^ (-n / 2) * t ^ (-n / 2) := by
                refine (TauCeti.heatKernel_le (by positivity) (x - y)).trans_eq ?_
                rw [show 4 * Real.pi * (2 * (2 * t)) = (16 * Real.pi) * t by ring,
                  Real.mul_rpow (by positivity) ht0.le]
              have h2 : ‖x - y‖ ^ (n + 2) * TauCeti.heatKernel (2 * t) (x - y) ≤
                  C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * t := by
                have ht_comb : (2 * t) ^ ((n + 2) / 2) * t ^ (-n / 2) =
                    (2 : ℝ) ^ ((n + 2) / 2) * t := by
                  rw [Real.mul_rpow zero_le_two ht0.le, mul_assoc, ← Real.rpow_add ht0,
                    show (n + 2) / 2 + -n / 2 = 1 by ring, Real.rpow_one]
                calc ‖x - y‖ ^ (n + 2) * TauCeti.heatKernel (2 * t) (x - y)
                  _ ≤ C_k * (2 * t) ^ ((n + 2) / 2) *
                        ((16 * Real.pi) ^ (-n / 2) * t ^ (-n / 2)) :=
                      h1.trans (mul_le_mul_of_nonneg_left hK4 (by positivity))
                  _ = C_k * (16 * Real.pi) ^ (-n / 2) *
                        ((2 * t) ^ ((n + 2) / 2) * t ^ (-n / 2)) := by ring
                  _ = _ := by rw [ht_comb]; ring
              have hxy_pos : 0 < ‖x - y‖ := by linarith
              have hdiv : TauCeti.heatKernel (2 * t) (x - y) ≤
                  C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * t *
                    ‖x - y‖ ^ (-(n + 2)) := by
                rw [Real.rpow_neg hxy_pos.le, ← div_eq_mul_inv,
                  le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos _), mul_comm]
                exact h2
              have hrp : ‖x - y‖ ^ (-(n + 2)) ≤ (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) := by
                refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge
                  (by linarith)).trans_eq ?_
                rw [div_eq_mul_inv, Real.mul_rpow hρ.le (by positivity), Real.inv_rpow zero_le_two,
                  ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
              calc TauCeti.heatKernel (2 * t) (x - y)
                _ ≤ C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * t *
                      ((2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2))) :=
                    hdiv.trans (mul_le_mul_of_nonneg_left hrp (by positivity))
                _ = _ := by ring
            have ht_half : t ^ (-1 / 2 : ℝ) * t = t ^ (1 / 2 : ℝ) := by
              have h1 : t ^ (-1 / 2 : ℝ) * t ^ (1 : ℝ) = t ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add ht0]; congr 1; norm_num
              simpa [Real.rpow_one] using h1
            dsimp only [G, g₂]
            calc t ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (2 * t) (x - y) *
                  (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2))
              _ ≤ t ^ (-1 / 2 : ℝ) *
                    (C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                      (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) * t) *
                    (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) := by gcongr
              _ = (C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                    (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) * (t ^ (-1 / 2 : ℝ) * t)) *
                  (‖x - x₀‖ + Real.sqrt t) ^ (-(n + 2)) := by ring
              _ = _ := by rw [ht_half]
          exact hle.trans (le_add_of_nonneg_left (by
            dsimp [g₁]; exact mul_nonneg (by positivity)
              (TauCeti.heatKernel_pos (by positivity) _).le))
      have hg₁_int : Integrable g₁ volume :=
        ((TauCeti.integrable_heatKernel (by positivity)).comp_sub_right y).const_mul _
      have hg₂_int : Integrable g₂ volume := (hbd_x x₀ hst).1.const_mul _
      calc ∫⁻ x : E, ENNReal.ofReal (G (x, t))
        _ ≤ ∫⁻ x : E, ENNReal.ofReal (g₁ x + g₂ x) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)
        _ = ENNReal.ofReal (∫ x : E, (g₁ x + g₂ x)) :=
            (ofReal_integral_eq_lintegral_ofReal (hg₁_int.add hg₂_int)
              (.of_forall fun x ↦ add_nonneg
                (mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by positivity) _).le)
                (by dsimp [g₂]; positivity))).symm
        _ = ENNReal.ofReal (M_BC * t ^ (-1 / 2 : ℝ)) := by
            congr 1
            rw [integral_add hg₁_int hg₂_int]
            have hI1 : ∫ x : E, g₁ x =
                (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) * t ^ (-1 / 2 : ℝ) := by
              dsimp only [g₁]
              rw [integral_const_mul, integral_sub_right_eq_self _ y,
                TauCeti.integral_heatKernel (by positivity), mul_one]
            have hI2 : ∫ x : E, g₂ x =
                C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                  (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) * t ^ (-1 / 2 : ℝ) := by
              dsimp only [g₂]
              rw [integral_const_mul, (hbd_x x₀ hst).2, Real.sqrt_eq_rpow,
                ← Real.rpow_mul ht0.le]
              have ht_comb : t ^ (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) * (-2 : ℝ)) =
                  t ^ (-1 / 2 : ℝ) := by
                rw [← Real.rpow_add ht0]; congr 1; norm_num
              calc C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) * (2 : ℝ) ^ (n + 2) *
                    ρ ^ (-(n + 2)) * t ^ (1 / 2 : ℝ) * (C_x * t ^ ((1 / 2 : ℝ) * (-2 : ℝ)))
                _ = C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                      (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) *
                    (t ^ (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) * (-2 : ℝ))) := by ring
                _ = _ := by rw [ht_comb]
            rw [hI1, hI2]; dsimp only [M_BC]; ring
    have ht_int : IntegrableOn (fun t : ℝ ↦ M_BC * t ^ (-1 / 2 : ℝ))
        (Ioo (0 : ℝ) (ρ ^ 2)) volume := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) volume 0 (ρ ^ 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg ρ)] at h1
      exact h1.const_mul M_BC
    calc ∫⁻ t in Ioo (0 : ℝ) (ρ ^ 2), ∫⁻ x : E, ENNReal.ofReal (G (x, t))
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) (ρ ^ 2), ENNReal.ofReal (M_BC * t ^ (-1 / 2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) (ρ ^ 2), M_BC * t ^ (-1 / 2 : ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal ht_int
            (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
              mul_nonneg (by dsimp [M_BC]; positivity) (Real.rpow_nonneg ht.1.le _))).symm
      _ = ENNReal.ofReal ((K_B + K_C) * ρ ^ (-(n + 1))) := by
          congr 1
          rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (sq_nonneg ρ),
            integral_rpow (Or.inl (by norm_num))]
          have hhalf : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
          rw [hhalf, Real.zero_rpow (by norm_num), sub_zero, ← Real.rpow_natCast ρ 2,
            ← Real.rpow_mul hρ.le,
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by push_cast; norm_num, Real.rpow_one]
          have hpow : ρ ^ (-(n + 2)) * ρ = ρ ^ (-(n + 1)) := by
            have h1 : ρ ^ (-(n + 2)) * ρ ^ (1 : ℝ) = ρ ^ (-(n + 1)) := by
              rw [← Real.rpow_add hρ]; congr 1; ring
            simpa [Real.rpow_one] using h1
          have h2pow : (2 : ℝ) ^ (n + 2) * 2 = (2 : ℝ) ^ (n + 3) := by
            have h1 : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (n + 3) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            simpa [Real.rpow_one] using h1
          dsimp only [M_BC, K_B, K_C]
          calc ((2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2)) +
                C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                  (2 : ℝ) ^ (n + 2) * ρ ^ (-(n + 2))) * (ρ / (1 / 2 : ℝ))
            _ = ((2 : ℝ) ^ (n + 2) * 2) * (ρ ^ (-(n + 2)) * ρ) +
                (2 * C_x * C_k * (2 : ℝ) ^ ((n + 2) / 2) * (16 * Real.pi) ^ (-n / 2) *
                  (2 : ℝ) ^ (n + 2)) * (ρ ^ (-(n + 2)) * ρ) := by ring
            _ = _ := by rw [hpow, h2pow]; ring
  calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (G (x, t))
    _ ≤ ENNReal.ofReal (K_A * ρ ^ (-(n + 1))) + ENNReal.ofReal ((K_B + K_C) * ρ ^ (-(n + 1))) :=
        hsplit_t.trans (add_le_add hA hBC)
    _ = ENNReal.ofReal ((K_A + K_B + K_C) * ρ ^ (-(n + 1))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end ParabolicDualityEstimates

end MeasureTheory
