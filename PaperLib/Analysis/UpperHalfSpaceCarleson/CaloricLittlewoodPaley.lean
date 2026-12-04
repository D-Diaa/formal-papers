module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricCutoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Caloric Littlewood–Paley Energy and Heat Extension Regularity

This module establishes the heat-extension regularity under algebraic tail integrability and the
exact caloric Littlewood–Paley `L²` identities on an arbitrary nontrivial finite-dimensional real
inner product space `E`:

1. **Heat-extension regularity under algebraic tail integrability**:
   if `f : E → ℝ` is `AEStronglyMeasurable` with `∫ (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞`, then
   `heatExtension f` is caloric on `E × (0, ∞)` (`isCaloricOnUpperHalfSpace_heatExtension_of_tail`),
   with differentiation under the integral sign (`hasFDerivAt_heatExtension_spatial_of_tail`).
2. **Exact caloric Littlewood–Paley `L²` identity and polarized form**:
   for `f, g ∈ L²(E, ℝ)`,
   `∫_E ∫_{Ioi 0} spatialGradNormSq (heatExtension f) x t dt dx = (1 / 2) ∫_E f(x)^2 dx`
   and
   `∫_E ∫_{Ioi 0} ⟪∇_x (heatExtension f · t)(x), ∇_x (heatExtension g · t)(x)⟫ dt dx =
     (1 / 2) ∫_E f(x) g(x) dx`.

The forward and converse caloric Carleson–Campanato trace theorem (`\label{thm:uhc-caloric-trace}`
part (i)) is proved in `PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTrace`.

## Main declarations

* `MeasureTheory.integrable_one_add_norm_rpow_neg_heat`,
  `MeasureTheory.integrable_algebraic_tail_of_memLp_two`,
  `MeasureTheory.integrable_heatKernel_mul_of_tail`,
  `MeasureTheory.heatExtension_sub_const_of_tail`,
  `MeasureTheory.hasFDerivAt_heatExtension_spatial_of_tail`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_heatExtension_of_tail`,
  `MeasureTheory.continuousOn_spatialGradNormSq_of_caloric`,
  `MeasureTheory.spatialGradNormSq_eq_norm_gradient_sq`.
* `MeasureTheory.integrable_and_integral_spatialGradNormSq_heatExtension`,
  `MeasureTheory.integrable_spatialGradNormSq_heatExtension`,
  `MeasureTheory.integral_spatialGradNormSq_heatExtension`,
  `MeasureTheory.integrable_inner_gradient_heatExtension`,
  `MeasureTheory.integral_inner_gradient_heatExtension`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ContDiff ENNReal FourierTransform NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Heat Extension Regularity Under Algebraic Tail Integrability -/

section HeatExtensionRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The algebraic weight `(1 + ‖y‖)^{-(n + 1)}` is integrable on `E`. -/
theorem integrable_one_add_norm_rpow_neg_heat :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hmeas : AEStronglyMeasurable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume :=
    ((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable
  have hjp : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-(n + 1) / 2)) volume := by
    simpa only [one_pow] using
      TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) one_ne_zero (lt_add_one n)
  refine hjp.mono' hmeas (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (1 + ‖y‖) ^ (-(n + 1)) = ((1 + ‖y‖) ^ 2) ^ (-(n + 1) / 2) := by
    rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [h1]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y])
    (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])

/-- Any `f ∈ L²(E, ℝ)` satisfies the algebraic tail condition
`∫ (1 + ‖y‖)^{-(n + 1)} |f(y)| dy < ∞`. -/
theorem integrable_algebraic_tail_of_memLp_two {f : E → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume := by
  have hwt_meas : AEStronglyMeasurable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume :=
    ((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne').aestronglyMeasurable
  have hwt2 : MemLp (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hwt_meas).mpr ?_
    have hjp : Integrable (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (-((finrank ℝ E : ℝ) + 1))) volume := by
      simpa only [one_pow, show -((finrank ℝ E : ℝ) + 1) = -(2 * ((finrank ℝ E : ℝ) + 1)) / 2 by
        ring] using TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E) one_ne_zero
          (show (finrank ℝ E : ℝ) < 2 * ((finrank ℝ E : ℝ) + 1) by
            linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    refine hjp.mono' (hwt_meas.norm.pow 2) (.of_forall fun y ↦ ?_)
    have h1y : 0 < 1 + ‖y‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg h1y.le _),
      ← Real.rpow_natCast ((1 + ‖y‖) ^ _) 2, ← Real.rpow_mul h1y.le,
      show -((finrank ℝ E : ℝ) + 1) * (2 : ℕ) = (2 : ℕ) * -((finrank ℝ E : ℝ) + 1) by ring,
      Real.rpow_mul h1y.le, Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg y])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  exact hwt2.integrable_mul hf.norm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_heatKernel_deriv_le_tail (m : ℕ) (x₀ : E) (R : ℝ) (hR : 0 ≤ R)
    {t_lo t_hi : ℝ} (hlo : 0 < t_lo) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ closedBall x₀ R, ∀ t ∈ Icc t_lo t_hi, ∀ y : E,
      ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
        B * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C₁, hC₁⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := E) m
  obtain ⟨C₂, hC₂0, hC₂⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) m
    (show 0 ≤ n + 1 by linarith)
  set A₁ : ℝ := max C₁ 1 * t_lo ^ (-(n + m) / 2)
  set A₂ : ℝ := C₂ * max (t_lo ^ ((n + 1 - m) / 2)) (t_hi ^ ((n + 1 - m) / 2)) *
    (16 * Real.pi * t_lo) ^ (-n / 2)
  set K_out : ℝ := 1 + ‖x₀‖ + R + 1
  set M_in : ℝ := A₁ * K_out ^ (n + 1)
  set B : ℝ := max M_in (A₂ * K_out ^ (n + 1)) + 1
  refine ⟨B, by positivity, fun x hx t ht y ↦ ?_⟩
  have ht_pos : 0 < t := hlo.trans_le ht.1
  have h1y_pos : 0 < 1 + ‖y‖ := by positivity
  have hx_dist : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
  by_cases hfar : ‖x₀‖ + R + 1 ≤ ‖y‖
  · have htri : ‖y‖ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖x₀‖ := by
      calc ‖y‖ = ‖-(x - y) + (x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖-(x - y) + (x - x₀)‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖x₀‖ := by
            linarith [norm_add_le (-(x - y)) (x - x₀), norm_neg (x - y)]
    have hxy_ge1 : 1 ≤ ‖x - y‖ := by linarith
    have hxy_pos : 0 < ‖x - y‖ := by linarith
    have h1y_le : 1 + ‖y‖ ≤ K_out * ‖x - y‖ := by dsimp only [K_out]; nlinarith [norm_nonneg x₀]
    have hK4 : TauCeti.heatKernel (4 * t) (x - y) ≤ (16 * Real.pi * t_lo) ^ (-n / 2) :=
      (TauCeti.heatKernel_le (by positivity) (x - y)).trans <| by
        rw [show 4 * Real.pi * (4 * t) = 16 * Real.pi * t by ring]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, ht.1])
          (by linarith)
    have htpow : t ^ ((n + 1 - m) / 2) ≤
        max (t_lo ^ ((n + 1 - m) / 2)) (t_hi ^ ((n + 1 - m) / 2)) := by
      rcases le_or_gt 0 ((n + 1 - m) / 2) with hexp | hexp
      · exact (Real.rpow_le_rpow ht_pos.le ht.2 hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hlo ht.1 hexp.le).trans (le_max_left _ _)
    have hstep1 : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤
        A₂ * ‖x - y‖ ^ (-(n + 1)) := by
      rw [Real.rpow_neg hxy_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hxy_pos _)]
      exact (hC₂ t ht_pos (x - y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left htpow hC₂0.le) hK4
        (TauCeti.heatKernel_pos (by positivity) _).le (by positivity))
    have hK_pos : 0 < K_out := by dsimp [K_out]; positivity
    have hrpow : ‖x - y‖ ^ (-(n + 1)) ≤ K_out ^ (n + 1) * (1 + ‖y‖) ^ (-(n + 1)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hK_pos).mpr h1y_le)
        (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK_pos.le,
        ← Real.rpow_neg hK_pos.le, neg_neg]
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) (x - y)‖
      _ ≤ (A₂ * K_out ^ (n + 1)) * (1 + ‖y‖) ^ (-(n + 1)) := by
          linarith [hstep1.trans (mul_le_mul_of_nonneg_left hrpow (by dsimp [A₂]; positivity))]
      _ ≤ B * (1 + ‖y‖) ^ (-(n + 1)) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by dsimp [B]; linarith))
            (by positivity)
  · have h1y_le : 1 + ‖y‖ ≤ K_out := by dsimp [K_out]; linarith [lt_of_not_ge hfar]
    have hbd0 : ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) (x - y)‖ ≤ A₁ := by
      refine (hC₁ t ht_pos (x - y)).trans ?_
      have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (8 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x - y‖])
          (by positivity))
      have ht_pow : t ^ (-(n + m) / 2) ≤ t_lo ^ (-(n + m) / 2) :=
        Real.rpow_le_rpow_of_nonpos hlo ht.1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
      exact (mul_le_mul (mul_le_mul (le_max_left C₁ 1) ht_pow (by positivity) (by positivity))
        hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    have hrpow_low : K_out ^ (-(n + 1)) ≤ (1 + ‖y‖) ^ (-(n + 1)) :=
      Real.rpow_le_rpow_of_nonpos h1y_pos h1y_le (by linarith)
    have hcancel : K_out ^ (n + 1) * K_out ^ (-(n + 1)) = 1 := by
      rw [← Real.rpow_add (by dsimp [K_out]; positivity), add_neg_cancel, Real.rpow_zero]
    calc ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t : E → ℝ) (x - y)‖
      _ ≤ A₁ * (K_out ^ (n + 1) * K_out ^ (-(n + 1))) := by rw [hcancel, mul_one]; exact hbd0
      _ = M_in * K_out ^ (-(n + 1)) := by dsimp only [M_in]; ring
      _ ≤ M_in * (1 + ‖y‖) ^ (-(n + 1)) :=
          mul_le_mul_of_nonneg_left hrpow_low (by dsimp [M_in, A₁, K_out]; positivity)
      _ ≤ B * (1 + ‖y‖) ^ (-(n + 1)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by dsimp [B]; linarith))
            (by positivity)

/-- Pointwise integrability of `y ↦ heatKernel t (x - y) * f y` under algebraic tail
integrability. -/
theorem integrable_heatKernel_mul_of_tail {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * f y) volume := by
  obtain ⟨B, _, hB⟩ := exists_heatKernel_deriv_le_tail 0 x 0 le_rfl (t_hi := t) ht
  refine (hf_tail.const_mul B).mono'
    ((((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas)
    (.of_forall fun y ↦ ?_)
  have h0 := hB x (mem_closedBall_self le_rfl) t ⟨le_rfl, le_rfl⟩ y
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le] at h0
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht _)]
  exact (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans_eq (by ring)

/-- Subtracting a constant commutes with `heatExtension` under algebraic tail integrability. -/
theorem heatExtension_sub_const_of_tail {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (c : ℝ) (x : E) {t : ℝ} (ht : 0 < t) :
    heatExtension (fun y ↦ f y - c) x t = heatExtension f x t - c := by
  have hint_f := integrable_heatKernel_mul_of_tail hf_meas hf_tail x ht
  have hint_c : Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * c) volume :=
    ((TauCeti.integrable_heatKernel ht).comp_sub_left x).mul_const c
  simp only [heatExtension_def, mul_sub]
  rw [integral_sub hint_f hint_c, integral_mul_const, integral_sub_left_eq_self _ volume x,
    TauCeti.integral_heatKernel ht, one_mul]

/-- Spatial derivative under the integral sign for `heatExtension f` under algebraic tail
integrability. -/
theorem hasFDerivAt_heatExtension_spatial_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume ∧
      HasFDerivAt (fun z : E ↦ heatExtension f z t)
        (∫ y : E, f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) x := by
  obtain ⟨B, _, hB⟩ := exists_heatKernel_deriv_le_tail 1 x 1 zero_le_one (t_hi := t) ht
  have hmeas_F : ∀ z : E, AEStronglyMeasurable
      (fun y : E ↦ TauCeti.heatKernel t (z - y) * f y) volume := fun z ↦
    (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas
  have hmeas_F' : AEStronglyMeasurable
      (fun y : E ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume :=
    hf_meas.smul ((((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hbound : ∀ y : E, ∀ z ∈ ball x 1,
      ‖f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y)‖ ≤
        B * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := fun y z hz ↦ by
    have h1 := hB z (ball_subset_closedBall hz) t ⟨le_rfl, le_rfl⟩ y
    rw [norm_iteratedFDeriv_one] at h1
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  have hint_F' : Integrable
      (fun y : E ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y)) volume :=
    (hf_tail.const_mul B).mono' hmeas_F' (.of_forall fun y ↦ hbound y x (mem_ball_self one_pos))
  refine ⟨hint_F', ?_⟩
  simp only [heatExtension_def]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
    (.of_forall hmeas_F) (integrable_heatKernel_mul_of_tail hf_meas hf_tail x ht) hmeas_F'
    (.of_forall hbound) (hf_tail.const_mul B) (.of_forall fun y z _ ↦ by
      have hd : HasFDerivAt (fun w : E ↦ TauCeti.heatKernel t (w - y))
          (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y)) z :=
        ((((TauCeti.contDiff_heatKernel t (k := 1)).differentiable one_ne_zero (z - y)
          ).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y))).congr_fderiv (by ext w; simp)
      simpa [mul_comm] using hd.const_mul (f y))

/-- Joint `C²` smoothness of `toUpperHalfSpace (heatExtension f)` on `E × (0, ∞)` under algebraic
tail integrability. -/
private lemma contDiffOn_heatExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) :
    ContDiffOn ℝ 2 (toUpperHalfSpace (heatExtension f)) (upperHalfSpaceSet E) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set V : Set (WithLp 2 (E × ℝ)) := upperHalfSpaceSet E
  have hV_open : IsOpen V := isOpen_upperHalfSpaceSet E
  have hV_ud : UniqueDiffOn ℝ V := hV_open.uniqueDiffOn
  intro z₀ hz₀
  set x₀ : E := z₀.fst
  set t₀ : ℝ := z₀.snd
  have ht₀ : 0 < t₀ := hz₀
  set r₀ : ℝ := min (t₀ / 3) 1
  have hr₀ : 0 < r₀ := by positivity
  set U : Set (WithLp 2 (E × ℝ)) := ball z₀ r₀
  have hU_open : IsOpen U := isOpen_ball
  have hz₀U : z₀ ∈ U := mem_ball_self hr₀
  have hS_bds : ∀ z ∈ closedBall z₀ r₀,
      z.fst ∈ closedBall x₀ 1 ∧ z.snd ∈ Icc (t₀ / 2) (3 * t₀ / 2) := by
    intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z.fst - x₀‖ ≤ r₀ := (WithLp.norm_fst_le (p := 2) (x := z - z₀)).trans hz
    have h2 : |z.snd - t₀| ≤ r₀ := by
      simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans hz
    exact ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact h1.trans (min_le_right _ _)),
      ⟨by linarith [(abs_le.mp h2).1, min_le_left (t₀ / 3) 1],
       by linarith [(abs_le.mp h2).2, min_le_left (t₀ / 3) 1]⟩⟩
  have hS_sub : closedBall z₀ r₀ ⊆ V := fun z hz ↦ by
    change 0 < z.snd; linarith [(hS_bds z hz).2.1]
  have hU_sub : U ⊆ V := ball_subset_closedBall.trans hS_sub
  set a : WithLp 2 (E × ℝ) → ℝ := fun w ↦ (4 * Real.pi * w.snd) ^ (-n / 2)
  set b : WithLp 2 (E × ℝ) → ℝ := fun w ↦ -(4 * w.snd)⁻¹
  have hsnd_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ w.snd) :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff
  have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞) a V :=
    (contDiffOn_const.mul hsnd_cd.contDiffOn).rpow_const_of_ne fun w hw ↦
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (show 0 < w.snd from hw)).ne'
  have hb_cd : ContDiffOn ℝ (⊤ : ℕ∞) b V :=
    ((contDiffOn_const.mul hsnd_cd.contDiffOn).inv fun w hw ↦
      (mul_pos (by norm_num) (show 0 < w.snd from hw)).ne').neg
  have hbd_unif {g : WithLp 2 (E × ℝ) → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) :
      ∃ M > 0, ∀ i ≤ 2, ∀ z ∈ closedBall z₀ r₀, ‖iteratedFDeriv ℝ i g z‖ ≤ M := by
    have h1 (i : Fin 3) : ∃ M > 0, ∀ z ∈ closedBall z₀ r₀, ‖iteratedFDeriv ℝ (i : ℕ) g z‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₀).exists_bound_of_continuousOn
        (((ContinuousOn.continuousOn_iteratedFDeriv hg hV_open (by simp)).mono hS_sub).norm)
      exact ⟨max M 0 + 1, by positivity, fun z hz ↦ by
        have := hM z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        linarith [le_max_left M 0]⟩
    choose fn hfn_pos hfn_le using h1
    refine ⟨(∑ i : Fin 3, fn i) + 1, by
      have : 0 ≤ ∑ i : Fin 3, fn i := Finset.sum_nonneg fun i _ ↦ (hfn_pos i).le
      linarith, fun i hi z hz ↦ ?_⟩
    have hsum : fn ⟨i, Nat.lt_succ_of_le hi⟩ ≤ ∑ j : Fin 3, fn j :=
      Finset.single_le_sum (fun j _ ↦ (hfn_pos j).le) (Finset.mem_univ _)
    linarith [hfn_le ⟨i, Nat.lt_succ_of_le hi⟩ z hz]
  obtain ⟨Ma, hMa, ha_le⟩ := hbd_unif ha_cd
  obtain ⟨Mb, hMb, hb_le⟩ := hbd_unif hb_cd
  obtain ⟨d, C_ns, _, hns_le⟩ :=
    (Function.hasTemperateGrowth_norm_sq E).norm_iteratedFDeriv_le_uniform 2
  have hfst_le (j : ℕ) (hj : j ≤ 2) (z : WithLp 2 (E × ℝ)) (y : E) :
      ‖iteratedFDeriv ℝ j (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) z‖ ≤
        C_ns * (1 + ‖z.fst - y‖) ^ d := by
    have hcd_v : ContDiff ℝ (⊤ : ℕ∞) (fun v : E ↦ ‖v - y‖ ^ 2) :=
      (Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)
    rw [show (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) =
        (fun v : E ↦ ‖v - y‖ ^ 2) ∘ (WithLp.fstL 2 ℝ E ℝ) from rfl,
      ContinuousLinearMap.iteratedFDeriv_comp_right (WithLp.fstL 2 ℝ E ℝ) hcd_v z (by simp)]
    have hfst_op : ‖WithLp.fstL 2 ℝ E ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun w ↦ by simpa using WithLp.norm_fst_le (p := 2) (x := w)
    have hprod_le : ∏ _ : Fin j, ‖WithLp.fstL 2 ℝ E ℝ‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) hfst_op
    refine ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _))).trans ?_
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := j) (f := fun w : E ↦ ‖w‖ ^ 2) (-y) z.fst
    change ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v - y‖ ^ 2) z.fst‖ ≤ C_ns * (1 + ‖z.fst - y‖) ^ d
    rw [show (fun v : E ↦ ‖v - y‖ ^ 2) = fun v ↦ ‖v + -y‖ ^ 2 from
      funext fun _ ↦ by rw [sub_eq_add_neg], h1, ← sub_eq_add_neg]
    exact hns_le j hj (z.fst - y)
  set Cq : ℝ := 4 * Mb * C_ns
  have hq_le (i : ℕ) (hi : i ≤ 2) (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) (y : E) :
      ‖iteratedFDeriv ℝ i (fun w : WithLp 2 (E × ℝ) ↦ b w * ‖w.fst - y‖ ^ 2) z‖ ≤
        Cq * (1 + ‖z.fst - y‖) ^ d := by
    have hcd_n : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) V :=
      (((Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)).comp
        (WithLp.fstL 2 ℝ E ℝ).contDiff).contDiffOn
    have hmul := norm_iteratedFDerivWithin_mul_le hb_cd hcd_n hV_ud (hU_sub hz) (n := i) (by simp)
    simp_rw [iteratedFDerivWithin_of_isOpen _ hV_open (hU_sub hz)] at hmul
    refine hmul.trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j b z‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) z‖ ≤
          (i.choose j : ℝ) * (Mb * (C_ns * (1 + ‖z.fst - y‖) ^ d)) := fun j hj ↦ by
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (hb_le j (hj_le.trans hi) z (ball_subset_closedBall hz))
        (hfst_le (i - j) ((Nat.sub_le i j).trans hi) z y) (norm_nonneg _) hMb.le)
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have h2i : (2 : ℝ) ^ i ≤ 4 :=
      (pow_le_pow_right₀ one_le_two hi).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right h2i (by positivity)).trans_eq (by dsimp [Cq]; ring)
  obtain ⟨B₀, _, h0⟩ := exists_heatKernel_deriv_le_tail 0 x₀ 1 zero_le_one
    (t_lo := 3 * t₀) (t_hi := 3 * t₀) (by positivity)
  obtain ⟨C_poly, hC_poly, hK_poly⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := E)
    (show 0 < (3 / 2) * t₀ by positivity) (2 * d)
  set C_exp_pref : ℝ := (6 * Real.pi * t₀) ^ (n / 2)
  set C_comb : ℝ := 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref * C_poly * B₀ + 1
  set K_st : WithLp 2 (E × ℝ) → ℝ := fun w ↦ a w * Real.exp (b w * ‖w.fst‖ ^ 2)
  have hK_st_cd : ContDiffOn ℝ (⊤ : ℕ∞) K_st V :=
    ha_cd.mul ((Real.contDiff_exp.of_le le_top).contDiffOn.comp
      (hb_cd.mul (((Function.hasTemperateGrowth_norm_sq E).1.comp
        (WithLp.fstL 2 ℝ E ℝ).contDiff).contDiffOn)) (mapsTo_univ _ _))
  set G_ker : WithLp 2 (E × ℝ) → E → ℝ := fun z y ↦ K_st (z - WithLp.toLp 2 (y, (0 : ℝ))) * f y
  have hK_eq (w : WithLp 2 (E × ℝ)) (y : E) :
      K_st (w - WithLp.toLp 2 (y, (0 : ℝ))) = a w * Real.exp (b w * ‖w.fst - y‖ ^ 2) := by
    simp [K_st, a, b]
  have hK_jet (k : ℕ) (hk : k ≤ 2) (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) (y : E) :
      ‖iteratedFDeriv ℝ k (fun w ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) z‖ ≤
        C_comb * (1 + ‖y‖) ^ (-(n + 1)) := by
    set q : WithLp 2 (E × ℝ) → ℝ := fun w ↦ b w * ‖w.fst - y‖ ^ 2
    rw [show (fun w ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) = fun w ↦ a w * (Real.exp ∘ q) w from
      funext fun w ↦ hK_eq w y]
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q V :=
      hb_cd.mul ((((Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)
        ).comp (WithLp.fstL 2 ℝ E ℝ).contDiff).contDiffOn)
    have hexpq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Real.exp ∘ q) V :=
      (Real.contDiff_exp.of_le le_top).contDiffOn.comp hq_cd (mapsTo_univ _ _)
    have hcomp_bd (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j (Real.exp ∘ q) z‖ ≤
        2 * (1 + Cq) ^ 2 * (1 + ‖z.fst - y‖) ^ (2 * d) * Real.exp (q z) := by
      set D : ℝ := (1 + Cq) * (1 + ‖z.fst - y‖) ^ d
      have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ Cq by positivity])
        (one_le_pow₀ (by linarith [norm_nonneg (z.fst - y)]))
      have hfb := norm_iteratedFDerivWithin_comp_le (Real.contDiff_exp.of_le le_top).contDiffOn
        hq_cd (by simp) uniqueDiffOn_univ hV_ud (mapsTo_univ _ _) (hU_sub hz)
        (n := j) (C := Real.exp (q z)) (D := D)
        (fun i _ ↦ by
          rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
        (fun i hi1 hij ↦ by
          rw [iteratedFDerivWithin_of_isOpen i hV_open (hU_sub hz)]
          exact (hq_le i (hij.trans hj) z hz y).trans
            ((mul_le_mul_of_nonneg_right (by linarith : Cq ≤ 1 + Cq) (by positivity)).trans
              (le_self_pow₀ hD1 (by omega))))
      rw [iteratedFDerivWithin_of_isOpen j hV_open (hU_sub hz)] at hfb
      have hjfac : ((Nat.factorial j) : ℝ) ≤ 2 := by interval_cases j <;> norm_num
      have hD2 : D ^ j ≤ (1 + Cq) ^ 2 * (1 + ‖z.fst - y‖) ^ (2 * d) := by
        calc D ^ j ≤ D ^ 2 := pow_le_pow_right₀ hD1 hj
          _ = (1 + Cq) ^ 2 * (1 + ‖z.fst - y‖) ^ (2 * d) := by
              dsimp [D]; rw [mul_pow, ← pow_mul, mul_comm d 2]
      exact (hfb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hjfac (Real.exp_pos _).le) hD2
        (by positivity) (by positivity))).trans_eq (by ring)
    have hleib := norm_iteratedFDerivWithin_mul_le ha_cd hexpq_cd hV_ud (hU_sub hz)
      (n := k) (by simp)
    simp_rw [iteratedFDerivWithin_of_isOpen _ hV_open (hU_sub hz)] at hleib
    have hsum_le : ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a z‖ *
          ‖iteratedFDeriv ℝ (k - j) (Real.exp ∘ q) z‖ ≤
        8 * Ma * (1 + Cq) ^ 2 * ((1 + ‖z.fst - y‖) ^ (2 * d) * Real.exp (q z)) := by
      have hterm : ∀ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a z‖ *
            ‖iteratedFDeriv ℝ (k - j) (Real.exp ∘ q) z‖ ≤
          (k.choose j : ℝ) * (Ma * (2 * (1 + Cq) ^ 2 *
            (1 + ‖z.fst - y‖) ^ (2 * d) * Real.exp (q z))) := fun j hj ↦ by
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (ha_le j (hj_le.trans hk) z (ball_subset_closedBall hz))
            (hcomp_bd (k - j) ((Nat.sub_le k j).trans hk)) (norm_nonneg _) hMa.le)
          (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      have h2k : (2 : ℝ) ^ k ≤ 4 := (pow_le_pow_right₀ one_le_two hk).trans_eq (by norm_num)
      exact (mul_le_mul_of_nonneg_right h2k (by positivity)).trans_eq (by ring)
    have hz_bds := hS_bds z (ball_subset_closedBall hz)
    have hexp_le : Real.exp (q z) ≤
        C_exp_pref * TauCeti.heatKernel ((3 / 2) * t₀) (z.fst - y) := by
      have hqz : q z ≤ -‖z.fst - y‖ ^ 2 / (6 * t₀) := by
        dsimp only [q, b]; rw [neg_mul]
        have h2 : (6 * t₀)⁻¹ ≤ (4 * z.snd)⁻¹ :=
          inv_anti₀ (by linarith [hz_bds.2.1]) (by linarith [hz_bds.2.2])
        have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z.fst - y‖)
        have h4 : -‖z.fst - y‖ ^ 2 / (6 * t₀) = -((6 * t₀)⁻¹ * ‖z.fst - y‖ ^ 2) := by ring
        rw [h4]; exact neg_le_neg h3
      have hK32 : Real.exp (-‖z.fst - y‖ ^ 2 / (6 * t₀)) =
          C_exp_pref * TauCeti.heatKernel ((3 / 2) * t₀) (z.fst - y) := by
        dsimp only [C_exp_pref, n]
        rw [TauCeti.heatKernel_apply, show 4 * Real.pi * ((3 / 2) * t₀) = 6 * Real.pi * t₀ by ring,
          show 4 * ((3 / 2) * t₀) = 6 * t₀ by ring, ← mul_assoc, ← Real.rpow_add (by positivity),
          show (finrank ℝ E : ℝ) / 2 + -(finrank ℝ E : ℝ) / 2 = 0 by ring,
          Real.rpow_zero, one_mul]
      exact (Real.exp_le_exp.mpr hqz).trans_eq hK32
    have hK3_tail : TauCeti.heatKernel (3 * t₀) (z.fst - y) ≤ B₀ * (1 + ‖y‖) ^ (-(n + 1)) := by
      have h := h0 z.fst hz_bds.1 (3 * t₀) ⟨le_rfl, le_rfl⟩ y
      rwa [norm_iteratedFDeriv_zero,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos (by positivity) _).le] at h
    calc ‖iteratedFDeriv ℝ k (fun w ↦ a w * (Real.exp ∘ q) w) z‖
      _ ≤ 8 * Ma * (1 + Cq) ^ 2 * ((1 + ‖z.fst - y‖) ^ (2 * d) * Real.exp (q z)) :=
          hleib.trans hsum_le
      _ ≤ 8 * Ma * (1 + Cq) ^ 2 * ((1 + ‖z.fst - y‖) ^ (2 * d) *
            (C_exp_pref * TauCeti.heatKernel ((3 / 2) * t₀) (z.fst - y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (by positivity)
      _ = 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref *
            ((1 + ‖z.fst - y‖) ^ (2 * d) * TauCeti.heatKernel ((3 / 2) * t₀) (z.fst - y)) := by
          ring
      _ ≤ 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref *
            (C_poly * TauCeti.heatKernel (2 * ((3 / 2) * t₀)) (z.fst - y)) :=
          mul_le_mul_of_nonneg_left (hK_poly (z.fst - y)) (by positivity)
      _ ≤ (8 * Ma * (1 + Cq) ^ 2 * C_exp_pref * C_poly * B₀) * (1 + ‖y‖) ^ (-(n + 1)) := by
          rw [show 2 * ((3 / 2) * t₀) = 3 * t₀ by ring]
          calc 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref *
                (C_poly * TauCeti.heatKernel (3 * t₀) (z.fst - y))
            _ = 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref * C_poly *
                  TauCeti.heatKernel (3 * t₀) (z.fst - y) := by ring
            _ ≤ 8 * Ma * (1 + Cq) ^ 2 * C_exp_pref * C_poly *
                  (B₀ * (1 + ‖y‖) ^ (-(n + 1))) :=
                mul_le_mul_of_nonneg_left hK3_tail (by positivity)
            _ = _ := by ring
      _ ≤ C_comb * (1 + ‖y‖) ^ (-(n + 1)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_comb]; linarith) (by positivity)
  set p_ser : WithLp 2 (E × ℝ) → E → FormalMultilinearSeries ℝ (WithLp 2 (E × ℝ)) ℝ :=
    fun z y ↦ ftaylorSeriesWithin ℝ (fun w ↦ G_ker w y) U z
  have hG_cd (y : E) : ContDiffOn ℝ (⊤ : ℕ∞) (fun w ↦ G_ker w y) U :=
    (hK_st_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun w hw ↦
      show 0 < (w - WithLp.toLp 2 (y, (0 : ℝ))).snd by simp [show 0 < w.snd from hU_sub hw]
      ).mul contDiffOn_const
  have hp_eq (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) (y : E) (i : ℕ) :
      p_ser z y i = f y • iteratedFDeriv ℝ i
        (fun w : WithLp 2 (E × ℝ) ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) z := by
    dsimp only [p_ser, ftaylorSeriesWithin, G_ker]
    rw [iteratedFDerivWithin_of_isOpen i hU_open hz]
    have hsmul : (fun w : WithLp 2 (E × ℝ) ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ))) * f y) =
        f y • (fun w : WithLp 2 (E × ℝ) ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) :=
      funext fun _ ↦ mul_comm _ _
    rw [hsmul]
    have hcdAt : ContDiffAt ℝ i
        (fun w : WithLp 2 (E × ℝ) ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) z :=
      ((hK_st_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun w hw ↦
        show 0 < (w - WithLp.toLp 2 (y, (0 : ℝ))).snd by simp [show 0 < w.snd from hU_sub hw]
        ).contDiffAt (hU_open.mem_nhds hz)).of_le (by exact_mod_cast le_top)
    exact iteratedFDeriv_const_smul_apply hcdAt
  have hft := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (n := (2 : ℕ∞))
    (F := G_ker) (p := p_ser)
    (bound := fun _ y ↦ C_comb * ((1 + ‖y‖) ^ (-(n + 1)) * |f y|)) hU_open
    (fun z hz i _ ↦ by
      simp_rw [hp_eq z hz _ i]
      have hmap : Continuous (fun y : E ↦ z - WithLp.toLp 2 (y, (0 : ℝ))) :=
        continuous_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
      have hcont := (ContinuousOn.continuousOn_iteratedFDeriv (k := i) hK_st_cd hV_open
        (by exact_mod_cast le_top)).comp_continuous hmap fun y ↦
        show 0 < (z - WithLp.toLp 2 (y, (0 : ℝ))).snd by simp [show 0 < z.snd from hU_sub hz]
      have heq_fn : ∀ y : E, iteratedFDeriv ℝ i K_st (z - WithLp.toLp 2 (y, (0 : ℝ))) =
          iteratedFDeriv ℝ i (fun w ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) z := fun y ↦ by
        have hsub : (fun w ↦ K_st (w - WithLp.toLp 2 (y, (0 : ℝ)))) =
            fun w ↦ K_st (w + -WithLp.toLp 2 (y, (0 : ℝ))) := funext fun _ ↦ by rw [sub_eq_add_neg]
        rw [hsub, iteratedFDeriv_comp_add_right, sub_eq_add_neg]
      exact hf_meas.smul (hcont.aestronglyMeasurable.congr (.of_forall heq_fn)))
    (.of_forall fun y z hz i hi ↦ by
      have hi2 : i ≤ 2 := by exact_mod_cast hi
      rw [hp_eq z hz y i, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hK_jet i hi2 z hz y) (abs_nonneg _)).trans_eq (by ring))
    (fun _ _ ↦ hf_tail.const_mul C_comb)
    (.of_forall fun y ↦
      ((hG_cd y).of_le (by simp)).ftaylorSeriesWithin hU_open.uniqueDiffOn)
  refine ((hft.contDiffOn.contDiffAt (hU_open.mem_nhds hz₀U)).congr_of_eventuallyEq ?_
    ).contDiffWithinAt
  filter_upwards [hU_open.mem_nhds hz₀U] with z hz
  simp only [toUpperHalfSpace_apply, heatExtension_def, G_ker]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hK_eq z y, TauCeti.heatKernel_apply]; dsimp only [a, b]
  rw [show -(4 * z.snd)⁻¹ * ‖z.fst - y‖ ^ 2 = -‖z.fst - y‖ ^ 2 / (4 * z.snd) by ring]

private lemma laplacian_heatExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun z : E ↦ heatExtension f z t) x =
      ∫ y : E, Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * f y := by
  have hfd1 (z : E) : fderiv ℝ (fun w : E ↦ heatExtension f w t) z =
      ∫ y : E, f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y) :=
    (hasFDerivAt_heatExtension_spatial_of_tail hf_meas hf_tail z ht).2.fderiv
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (fun w : E ↦ heatExtension f w t)) x := by
    have hcd := contDiffOn_heatExtension_of_tail hf_meas hf_tail
    have hslice : ContDiff ℝ 2 (fun w : E ↦ heatExtension f w t) := by
      refine contDiff_iff_contDiffAt.mpr fun w ↦ ?_
      have hmap : ContDiff ℝ 2 (fun z : E ↦ WithLp.toLp 2 (z, t)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.contDiff.comp
          (contDiff_id.prodMk contDiff_const)
      change ContDiffAt ℝ 2 (toUpperHalfSpace (heatExtension f) ∘
        fun z : E ↦ WithLp.toLp 2 (z, t)) w
      exact (hcd.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show WithLp.toLp 2 (w, t) ∈ upperHalfSpaceSet E from ht))).comp w hmap.contDiffAt
    exact (hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  obtain ⟨B, _, hB⟩ := exists_heatKernel_deriv_le_tail 2 x 1 zero_le_one (t_hi := t) ht
  set b := stdOrthonormalBasis ℝ E
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2]
  have hdir (i) :
      Integrable (fun y : E ↦
        f y * (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y) (b i) (b i))) volume ∧
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ heatExtension f w t) z (b i)) x (b i) =
        ∫ y : E, f y *
          (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y) (b i) (b i)) := by
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hfeq (z : E) : fderiv ℝ (fun w : E ↦ heatExtension f w t) z (b i) =
        ∫ y : E, f y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y) (b i)) := by
      rw [hfd1 z, ContinuousLinearMap.integral_apply
        (hasFDerivAt_heatExtension_spatial_of_tail hf_meas hf_tail z ht).1 (b i)]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [smul_eq_mul])
    have hmeas_F (z : E) : AEStronglyMeasurable
        (fun y : E ↦ f y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y) (b i))) volume :=
      hf_meas.mul (((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        (((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
    have hK_dir_cd : ContDiff ℝ 1 (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp
        ((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1) (by norm_num))
    have hK_dir_fd (w : E) :
        fderiv ℝ (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b i)) w =
          (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) w).flip (b i) := by
      have hK2 := ((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero w
      ext v
      have hcomp :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp w hK2.hasFDerivAt).fderiv
      change fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b i)) w = _ at hcomp
      rw [hcomp]; rfl
    have hmeas_F' : AEStronglyMeasurable
        (fun y : E ↦ f y •
          fderiv ℝ (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b i)) (x - y)) volume :=
      hf_meas.smul (((hK_dir_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    have hbound (y z : E) (hz : z ∈ ball x 1) :
        ‖f y • fderiv ℝ (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) w (b i)) (z - y)‖ ≤
          B * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by
      have h2 := hB z (ball_subset_closedBall hz) t ⟨le_rfl, le_rfl⟩ y
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
      have hle_op :
          ‖fderiv ℝ (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) w (b i)) (z - y)‖ ≤
            ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y)‖ := by
        rw [hK_dir_fd]
        refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
          fun v ↦ ?_
        calc ‖((fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y)).flip (b i)) v‖
          _ = ‖(fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y) v) (b i)‖ := rfl
          _ ≤ ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y) v‖ * ‖b i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y) v‖ := by
              rw [hbi_norm, mul_one]
          _ ≤ ‖fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (z - y)‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hle_op.trans h2) (abs_nonneg _)).trans_eq (by ring)
    have hint_F' : Integrable (fun y : E ↦
        f y • fderiv ℝ (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) w (b i)) (x - y))
        volume :=
      (hf_tail.const_mul B).mono' hmeas_F' (.of_forall fun y ↦ hbound y x (mem_ball_self one_pos))
    have hint_F : Integrable
        (fun y : E ↦ f y * (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b i))) volume :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp
        (hasFDerivAt_heatExtension_spatial_of_tail hf_meas hf_tail x ht).1).congr
        (.of_forall fun y ↦ by simp [smul_eq_mul])
    have hhas : HasFDerivAt (fun z : E ↦ fderiv ℝ (fun w : E ↦ heatExtension f w t) z (b i))
        (∫ y : E, f y •
          fderiv ℝ (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) w (b i)) (x - y)) x := by
      rw [funext hfeq]
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
        (.of_forall hmeas_F) hint_F hmeas_F' (.of_forall hbound) (hf_tail.const_mul B)
        (.of_forall fun y z _ ↦ by
          have hd : HasFDerivAt
              (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (w - y) (b i))
              (fderiv ℝ (fun w : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) w (b i)) (z - y))
              z := by
            simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
              (hK_dir_cd.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z
                ((hasFDerivAt_id z).sub_const y)
          exact hd.const_mul (f y))
    refine ⟨?_, ?_⟩
    · exact ((ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp hint_F').congr
        (.of_forall fun y ↦ by simp [hK_dir_fd, smul_eq_mul])
    · rw [hhas.fderiv, ContinuousLinearMap.integral_apply hint_F' (b i)]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [hK_dir_fd, smul_eq_mul])
  simp_rw [fun i ↦ (hdir i).2]
  rw [← integral_finsetSum _ fun i _ ↦ (hdir i).1]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  have hK2 := (((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1)
    (by norm_num)).differentiable one_ne_zero (x - y))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hK2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp (x - y) hK2.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b i)) (x - y) = _ at hcomp
  rw [hcomp]; rfl

private lemma hasDerivAt_heatExtension_time_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ heatExtension f x s)
      (Δ (fun z : E ↦ heatExtension f z t) x) t := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨B₀, _, h0⟩ := exists_heatKernel_deriv_le_tail 0 x 0 le_rfl
    (t_lo := t / 2) (t_hi := 4 * t) (half_pos ht)
  obtain ⟨C₂, hC₂, hnorm2⟩ := TauCeti.exists_norm_rpow_mul_heatKernel_le (E := E) zero_le_two
  set M_coef : ℝ := C₂ * (2 / t) + n / t + 1
  have hΔ_bd (s : ℝ) (hs : s ∈ ball t (t / 2)) (y : E) :
      |Δ (TauCeti.heatKernel s : E → ℝ) (x - y)| ≤
        (M_coef * B₀) * (1 + ‖y‖) ^ (-(n + 1)) := by
    rw [mem_ball, Real.dist_eq] at hs
    have hs_lo : t / 2 < s := by linarith [(abs_lt.mp hs).1]
    have hs_hi : s < 3 * t / 2 := by linarith [(abs_lt.mp hs).2]
    have hs_pos : 0 < s := by linarith
    have hK_s : TauCeti.heatKernel s (x - y) ≤ B₀ * (1 + ‖y‖) ^ (-(n + 1)) := by
      have h := h0 x (mem_closedBall_self le_rfl) s ⟨hs_lo.le, by linarith⟩ y
      rwa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs_pos _).le] at h
    have hK_2s : TauCeti.heatKernel (2 * s) (x - y) ≤ B₀ * (1 + ‖y‖) ^ (-(n + 1)) := by
      have h := h0 x (mem_closedBall_self le_rfl) (2 * s) ⟨by linarith, by linarith⟩ y
      rwa [norm_iteratedFDeriv_zero,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos (by positivity) _).le] at h
    rw [TauCeti.laplacian_heatKernel, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs_pos _)]
    have htri : |‖x - y‖ ^ 2 / (4 * s ^ 2) - n / (2 * s)| * TauCeti.heatKernel s (x - y) ≤
        ‖x - y‖ ^ 2 / (4 * s ^ 2) * TauCeti.heatKernel s (x - y) +
          (n / (2 * s)) * TauCeti.heatKernel s (x - y) := by
      have hn_nn : 0 ≤ n := Nat.cast_nonneg (finrank ℝ E)
      have h1 := abs_sub_le (‖x - y‖ ^ 2 / (4 * s ^ 2)) (0 : ℝ) (n / (2 * s))
      rw [sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg ‖x - y‖) (by positivity)),
        abs_of_nonneg (div_nonneg hn_nn (by positivity))] at h1
      nlinarith [TauCeti.heatKernel_pos hs_pos (x - y)]
    have hterm1 : ‖x - y‖ ^ 2 / (4 * s ^ 2) * TauCeti.heatKernel s (x - y) ≤
        (C₂ * (2 / t)) * (B₀ * (1 + ‖y‖) ^ (-(n + 1))) := by
      have hsq := hnorm2 s hs_pos (x - y)
      rw [Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at hsq
      have hdiv : (4 * s ^ 2)⁻¹ * s ≤ 2 / t := by
        rw [show (4 * s ^ 2)⁻¹ * s = 1 / (4 * s) by field_simp,
          div_le_div_iff₀ (by positivity) ht]; linarith
      calc ‖x - y‖ ^ 2 / (4 * s ^ 2) * TauCeti.heatKernel s (x - y)
        _ ≤ (4 * s ^ 2)⁻¹ * (C₂ * s * TauCeti.heatKernel (2 * s) (x - y)) := by
            rw [div_eq_mul_inv, mul_comm (‖x - y‖ ^ 2), mul_assoc]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = C₂ * ((4 * s ^ 2)⁻¹ * s) * TauCeti.heatKernel (2 * s) (x - y) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hdiv hC₂.le) hK_2s
            (TauCeti.heatKernel_pos (by positivity) _).le (by positivity)
    have hterm2 : (n / (2 * s)) * TauCeti.heatKernel s (x - y) ≤
        (n / t) * (B₀ * (1 + ‖y‖) ^ (-(n + 1))) :=
      mul_le_mul (div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht (by linarith)) hK_s
        (TauCeti.heatKernel_pos hs_pos _).le (div_nonneg (Nat.cast_nonneg _) ht.le)
    have hpos_tail : 0 ≤ B₀ * (1 + ‖y‖) ^ (-(n + 1)) := by positivity
    dsimp only [M_coef]; nlinarith
  rw [laplacian_heatExtension_of_tail hf_meas hf_tail x ht]
  simp only [heatExtension_def]
  have hΔ_cont (s : ℝ) : Continuous (fun y : E ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y)) := by
    rw [show (fun y : E ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y)) =
        fun y ↦ (‖x - y‖ ^ 2 / (4 * s ^ 2) - n / (2 * s)) * TauCeti.heatKernel s (x - y) from
      funext fun y ↦ TauCeti.laplacian_heatKernel s (x - y)]
    exact ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const).mul
      ((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
        (continuous_const.sub continuous_id))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos ht))
    (F := fun s y ↦ TauCeti.heatKernel s (x - y) * f y)
    (F' := fun s y ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y) * f y)
    (bound := fun y ↦ (M_coef * B₀) * ((1 + ‖y‖) ^ (-(n + 1)) * |f y|))
    (eventually_of_mem (ball_mem_nhds t (half_pos ht)) fun s _ ↦
      (((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas)
    (integrable_heatKernel_mul_of_tail hf_meas hf_tail x ht)
    ((hΔ_cont t).aestronglyMeasurable.mul hf_meas)
    (.of_forall fun y s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hΔ_bd s hs y) (abs_nonneg _)).trans_eq (by ring))
    (hf_tail.const_mul (M_coef * B₀))
    (.of_forall fun y s hs ↦ by
      have hs0 : 0 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
      exact (TauCeti.hasDerivAt_heatKernel hs0 (x - y)).mul_const (f y))).2

/-- **Caloricity of `heatExtension f`** on `E × (0, ∞)` under algebraic tail integrability. -/
theorem isCaloricOnUpperHalfSpace_heatExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume) :
    IsCaloricOnUpperHalfSpace (heatExtension f) :=
  ⟨contDiffOn_heatExtension_of_tail hf_meas hf_tail,
    fun x {_t} ht ↦ (hasDerivAt_heatExtension_time_of_tail hf_meas hf_tail x ht).deriv⟩

/-- **Caloricity of `heatExtension f`** for `f ∈ ℒ_{2, n + 2α}(E)` with `α < 1`. -/
theorem isCaloricOnUpperHalfSpace_heatExtension [Nontrivial E] {α : ℝ} (hα : α < 1)
    {f : E → ℝ} (hf : MemSquareCampanato α f) :
    IsCaloricOnUpperHalfSpace (heatExtension f) :=
  isCaloricOnUpperHalfSpace_heatExtension_of_tail hf.1.aestronglyMeasurable
    (integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα hf)

end HeatExtensionRegularity

/-! ### 2. Exact Caloric Littlewood–Paley `L²` Energy Identity and Polarized Form -/

section CaloricLittlewoodPaley

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_ofReal_complex_caloric {f : E → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : E ↦ (f x : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' hf

private lemma integrable_spatialFDeriv_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) volume := by
  refine (TauCeti.integrable_iteratedFDeriv_heatKernel ht 1).norm.mono'
    ((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_iteratedFDeriv_one]

private lemma fourier_spatialFDeriv_heatKernel {t : ℝ} (ht : 0 < t) (v ξ : E) :
    𝓕 (fun x : E ↦ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) x v : ℂ)) ξ =
      (2 * Real.pi * Complex.I * ⟪ξ, v⟫_ℝ : ℂ) * Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
  have hd (y : E) : DifferentiableAt ℝ (TauCeti.heatKernel t : E → ℝ) y :=
    (TauCeti.contDiff_heatKernel t (k := 1)).differentiable one_ne_zero y
  have hdiff_c : Differentiable ℝ (fun y : E ↦ (TauCeti.heatKernel t y : ℂ)) := fun y ↦
    Complex.ofRealCLM.differentiableAt.comp y (hd y)
  have hfd_c (y : E) : fderiv ℝ (fun z : E ↦ (TauCeti.heatKernel t z : ℂ)) y =
      Complex.ofRealCLM.comp (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) y) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hd y).hasFDerivAt).fderiv
  have hfd_int : Integrable (fderiv ℝ (fun z : E ↦ (TauCeti.heatKernel t z : ℂ))) volume := by
    rw [show fderiv ℝ (fun z : E ↦ (TauCeti.heatKernel t z : ℂ)) = fun y ↦
        (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM)
          (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) y) from funext hfd_c]
    exact (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).integrable_comp
      (integrable_spatialFDeriv_heatKernel ht)
  have h := TauCeti.fourier_fderiv_apply (TauCeti.integrable_heatKernel ht).ofReal hdiff_c hfd_int
    v ξ
  rw [TauCeti.fourier_heatKernel ht ξ, smul_eq_mul] at h
  convert h using 2
  ext x; rw [hfd_c x]; rfl

private lemma fourier_convolutionLp_ae_eq_caloric {k : E → ℝ} (hk : Integrable k volume)
    (g : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume g) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * (𝓕 g : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hmk_bdd : MemLp (fun ξ : E ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ) (⊤ : ℝ≥0∞) volume :=
    memLp_top_of_bound (hk.ofReal.continuous_fourier.aestronglyMeasurable) (∫ x, ‖(k x : ℂ)‖)
      (.of_forall fun ξ ↦ VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
  set m : Lp ℂ (⊤ : ℝ≥0∞) (volume : Measure E) := hmk_bdd.toLp _
  have hT_eq : (fun u : Lp ℂ 2 (volume : Measure E) ↦
        TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume u) =
      fun u ↦ Lp.fourierMultiplierCLM (E := E) ℂ m u := by
    refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).equalizer
      (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume).continuous
      (Lp.fourierMultiplierCLM (E := E) ℂ m).continuous (funext fun φ ↦ ?_)
    change TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume (φ.toLp 2) =
      Lp.fourierMultiplierCLM (E := E) ℂ m (φ.toLp 2)
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    change 𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume (φ.toLp 2)) =
      𝓕 (Lp.fourierMultiplierCLM (E := E) ℂ m (φ.toLp 2))
    rw [Lp.fourier_fourierMultiplierCLM]
    have hφ_toLp : φ.toLp 2 = (φ.memLp 2).toLp (φ : E → ℂ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2).coeFn_toLp.symm)
    have hconv_eq : (fun x : E ↦ ∫ y : E, k (x - y) • φ y) =
        convolution (fun x : E ↦ (k x : ℂ)) (φ : E → ℂ)
          (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext x; rw [convolution_def]; simp only [ContinuousLinearMap.mul_apply']
      rw [← integral_sub_left_eq_self (fun y ↦ (k y : ℂ) * φ (x - y)) volume x]
      exact integral_congr_ae (.of_forall fun y ↦ by simp [Complex.real_smul, sub_sub_cancel])
    have hconv_int : Integrable (fun x : E ↦ ∫ y : E, k (x - y) • φ y) volume := by
      rw [hconv_eq]
      exact hk.ofReal.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) φ.integrable
    have hconv_ae : (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        (φ.toLp 2) : E → ℂ) =ᵐ[volume] fun x ↦ ∫ y : E, k (x - y) • φ y := by
      rw [hφ_toLp]
      filter_upwards [TauCeti.convolutionLp_ae_eq_convolution (F := ℂ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk (φ.memLp 2)] with x hx
      rw [hx, convolution_lsmul_swap]
    have hconv_memLp2 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) • φ y) 2 volume :=
      (Lp.memLp _).ae_eq hconv_ae
    have hL_ae : ((𝓕 (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        (φ.toLp 2)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * 𝓕 (φ : E → ℂ) ξ := by
      have h1 : TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
          (φ.toLp 2) = hconv_memLp2.toLp _ :=
        Lp.ext (hconv_ae.trans hconv_memLp2.coeFn_toLp.symm)
      rw [h1]
      filter_upwards [hconv_int.coeFn_fourier_toLp hconv_memLp2] with ξ hξ
      rw [hξ, hconv_eq]
      convert Real.fourier_mul_convolution_eq hk.ofReal φ.integrable ξ using 2
    have hR_ae : ((m • 𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (fun x : E ↦ (k x : ℂ)) ξ * 𝓕 (φ : E → ℂ) ξ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (φ.toLp 2)), hmk_bdd.coeFn_toLp,
        (φ.integrable.coeFn_fourier_toLp (φ.memLp 2))] with ξ h1 h2 h3
      rw [h1]; change (m : E → ℂ) ξ * (𝓕 (φ.toLp 2) : Lp ℂ 2 volume) ξ = _
      rw [h2, hφ_toLp, h3]
    exact Lp.ext (hL_ae.trans hR_ae.symm)
  rw [congrFun hT_eq g, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 g), hmk_bdd.coeFn_toLp] with ξ h1 h2
  rw [h1]; change (m : E → ℂ) ξ * (𝓕 g : Lp ℂ 2 volume) ξ = _; rw [h2]

private lemma integral_convolution_mul_convolution_eq_caloric {k₁ k₂ : E → ℝ}
    (hk₁ : Integrable k₁ volume) (hk₂ : Integrable k₂ volume)
    {f g : E → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : E, (∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) =
      (∫ ξ : E, (𝓕 (fun x : E ↦ (k₁ x : ℂ)) ξ *
          (𝓕 ((memLp_ofReal_complex_caloric hf).toLp (fun x ↦ (f x : ℂ))) : Lp ℂ 2 volume) ξ) *
        star (𝓕 (fun x : E ↦ (k₂ x : ℂ)) ξ *
          (𝓕 ((memLp_ofReal_complex_caloric hg).toLp (fun x ↦ (g x : ℂ))) :
            Lp ℂ 2 volume) ξ)).re := by
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex_caloric hf).toLp (fun x ↦ (f x : ℂ))
  set G : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex_caloric hg).toLp (fun x ↦ (g x : ℂ))
  set KF := TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k₁ volume F
  set KG := TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k₂ volume G
  have hconv_ae (k : E → ℝ) (hk : Integrable k volume) (h : E → ℝ) (hh : MemLp h 2 volume) :
      (TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) k volume
        ((memLp_ofReal_complex_caloric hh).toLp (fun x ↦ (h x : ℂ))) : E → ℂ) =ᵐ[volume]
        fun x ↦ ((∫ y : E, k (x - y) * h y : ℝ) : ℂ) := by
    filter_upwards [TauCeti.convolutionLp_ae_eq_convolution (F := ℂ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk (memLp_ofReal_complex_caloric hh)] with x hx
    rw [hx, convolution_lsmul_swap]
    have hfun : (fun y : E ↦ k (x - y) • (h y : ℂ)) =
        fun y : E ↦ Complex.ofRealCLM (k (x - y) * h y) := by ext y; simp [Complex.real_smul]
    rw [hfun]
    by_cases hreal : Integrable (fun y : E ↦ k (x - y) * h y) volume
    · exact Complex.ofRealCLM.integral_comp_comm hreal
    · have hnc : ¬ Integrable (fun y : E ↦ Complex.ofRealCLM (k (x - y) * h y)) volume :=
        fun hc ↦ hreal (by simpa using Complex.reCLM.integrable_comp hc)
      rw [integral_undef hreal, integral_undef hnc, Complex.ofReal_zero]
  have hinner := Lp.inner_fourier_eq KG KF
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : (∫ x : E, ⟪(KG : E → ℂ) x, (KF : E → ℂ) x⟫_ℂ).re =
      ∫ x : E, (∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) := by
    have hcongr : (fun x : E ↦ ⟪(KG : E → ℂ) x, (KF : E → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ (((∫ y : E, k₁ (x - y) * f y) * (∫ y : E, k₂ (x - y) * g y) : ℝ) : ℂ) := by
      filter_upwards [hconv_ae k₁ hk₁ f hf, hconv_ae k₂ hk₂ g hg] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
    rw [integral_congr_ae hcongr, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm ((L2.integrable_inner KG KF).congr hcongr)]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp)
  rw [← hL, ← hinner]; congr 1; refine integral_congr_ae ?_
  filter_upwards [fourier_convolutionLp_ae_eq_caloric hk₁ F,
    fourier_convolutionLp_ae_eq_caloric hk₂ G] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma four_pi_sq_norm_sq_exp_caloric_le {t : ℝ} (ht : 0 < t) (ξ : E) :
    4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) ≤ (2 * t)⁻¹ := by
  have hexp : 8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 ≤
      Real.exp (8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))
      (Real.exp_pos (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  rw [← one_div, le_div_iff₀' (by positivity)]; linarith

private lemma integral_inner_gradient_heatExtension_slice {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦
      ⟪∇ (fun y ↦ heatExtension f y t) x, ∇ (fun y ↦ heatExtension g y t) x⟫_ℝ) volume ∧
    ∫ x : E, ⟪∇ (fun y ↦ heatExtension f y t) x, ∇ (fun y ↦ heatExtension g y t) x⟫_ℝ =
    ∫ ξ : E, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
      ((𝓕 ((memLp_ofReal_complex_caloric hf).toLp (fun x ↦ (f x : ℂ))) : Lp ℂ 2 volume) ξ *
        star ((𝓕 ((memLp_ofReal_complex_caloric hg).toLp (fun x ↦ (g x : ℂ))) :
          Lp ℂ 2 volume) ξ)).re := by
  have hf_tail := integrable_algebraic_tail_of_memLp_two hf
  have hg_tail := integrable_algebraic_tail_of_memLp_two hg
  set b := stdOrthonormalBasis ℝ E
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex_caloric hf).toLp (fun x ↦ (f x : ℂ))
  set G : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex_caloric hg).toLp (fun x ↦ (g x : ℂ))
  have hinner_pt (x : E) :
      ⟪∇ (fun y ↦ heatExtension f y t) x, ∇ (fun y ↦ heatExtension g y t) x⟫_ℝ =
      ∑ j, (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * f y) *
          (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * g y) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (∇ (fun y ↦ heatExtension g y t) x) (b j),
      inner_gradient_left, inner_gradient_left,
      (hasFDerivAt_heatExtension_spatial_of_tail hf.aestronglyMeasurable hf_tail x ht).2.fderiv,
      (hasFDerivAt_heatExtension_spatial_of_tail hg.aestronglyMeasurable hg_tail x ht).2.fderiv,
      ContinuousLinearMap.integral_apply
        (hasFDerivAt_heatExtension_spatial_of_tail hf.aestronglyMeasurable hf_tail x ht).1 (b j),
      ContinuousLinearMap.integral_apply
        (hasFDerivAt_heatExtension_spatial_of_tail hg.aestronglyMeasurable hg_tail x ht).1 (b j)]
    congr 1 <;> exact integral_congr_ae (.of_forall fun y ↦ by simp [smul_apply, mul_comm])
  have hsp_int (j) : Integrable (fun x : E ↦
      (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * f y) *
        (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * g y)) volume := by
    set k : E → ℝ := fun z ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b j)
    have hk : Integrable k volume :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).integrable_comp (integrable_spatialFDeriv_heatKernel ht)
    have hm1 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) * f y) 2 volume :=
      (Lp.memLp _).ae_eq ((TauCeti.convolutionLp_ae_eq_convolution (F := ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk hf).mono fun x hx ↦ by
          rw [hx, convolution_lsmul_swap]; simp [smul_eq_mul])
    have hm2 : MemLp (fun x : E ↦ ∫ y : E, k (x - y) * g y) 2 volume :=
      (Lp.memLp _).ae_eq ((TauCeti.convolutionLp_ae_eq_convolution (F := ℝ)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk hg).mono fun x hx ↦ by
          rw [hx, convolution_lsmul_swap]; simp [smul_eq_mul])
    exact hm1.integrable_mul hm2
  refine ⟨by simpa only [hinner_pt] using integrable_finsetSum _ fun j _ ↦ hsp_int j, ?_⟩
  simp_rw [hinner_pt]
  rw [integral_finsetSum _ fun j _ ↦ hsp_int j]
  have hFG_norm : Integrable (fun ξ : E ↦
      ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖) volume :=
    (Lp.memLp (𝓕 F)).norm.integrable_mul (Lp.memLp (𝓕 G)).norm
  have hsp_eval (j) : ∫ x : E,
      (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * f y) *
        (∫ y : E, fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (x - y) (b j) * g y) =
      ∫ ξ : E, (4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
        ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re := by
    have hk : Integrable (fun z : E ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) z (b j)) volume :=
      (ContinuousLinearMap.apply ℝ ℝ (b j)).integrable_comp (integrable_spatialFDeriv_heatKernel ht)
    rw [integral_convolution_mul_convolution_eq_caloric hk hk hf hg]
    simp_rw [fourier_spatialFDeriv_heatKernel ht (b j)]
    have hint_c : Integrable (fun ξ : E ↦
        (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) * (𝓕 F : Lp ℂ 2 volume) ξ) *
        star (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
            Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) * (𝓕 G : Lp ℂ 2 volume) ξ)) volume := by
      refine (hFG_norm.const_mul (2 * t)⁻¹).mono' ?_ (.of_forall fun ξ ↦ ?_)
      · have hcont : Continuous (fun ξ : E ↦
            (2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
              Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) :=
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
            (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul (continuous_norm.pow 2)).neg)))
        exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul
          ((hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).star)
      · have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
        set mξ : ℂ := (2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))
        have hm_sq : ‖mξ‖ ^ 2 ≤ (2 * t)⁻¹ := by
          have hm_eq : ‖mξ‖ = 2 * Real.pi * |⟪ξ, b j⟫_ℝ| *
              Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
            dsimp only [mξ]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.exp_pos _).le]
          have hin : ⟪ξ, b j⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
            have := abs_real_inner_le_norm ξ (b j); rw [hbj, mul_one] at this
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
          have hexp2 : Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2 =
              Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc ‖mξ‖ ^ 2
            _ = 4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 *
                  Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
                rw [hm_eq, mul_pow, mul_pow, sq_abs, hexp2]; ring
            _ ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
                have : 0 ≤ 4 * Real.pi ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
                  positivity
                nlinarith
            _ ≤ (2 * t)⁻¹ := four_pi_sq_norm_sq_exp_caloric_le ht ξ
        change ‖mξ * (𝓕 F : Lp ℂ 2 volume) ξ * star (mξ * (𝓕 G : Lp ℂ 2 volume) ξ)‖ ≤ _
        rw [norm_mul (mξ * (𝓕 F : Lp ℂ 2 volume) ξ), norm_mul mξ, norm_star, norm_mul mξ]
        rw [sq] at hm_sq
        nlinarith [mul_nonneg (norm_nonneg ((𝓕 F : Lp ℂ 2 volume) ξ))
          (norm_nonneg ((𝓕 G : Lp ℂ 2 volume) ξ))]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [Complex.reCLM_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofNat]
    have hexp2 : Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
        Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) =
        Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hterm : (((2 * Real.pi * Complex.I * ⟪ξ, b j⟫_ℝ : ℂ) *
          Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) * (𝓕 F : Lp ℂ 2 volume) ξ) *
        ((starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ) *
          (Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
            (⟪ξ, b j⟫_ℝ * (-Complex.I * (Real.pi * 2))))) =
        ((4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 *
          Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
          ((𝓕 F : Lp ℂ 2 volume) ξ * (starRingEnd ℂ) ((𝓕 G : Lp ℂ 2 volume) ξ)) := by
      rw [← hexp2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hterm, Complex.re_ofReal_mul]
  simp_rw [hsp_eval]
  have hint_sp (j) : Integrable (fun ξ : E ↦
      (4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
        ((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re) volume := by
    refine (hFG_norm.const_mul (2 * t)⁻¹).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact ((((continuous_const.mul ((continuous_inner.comp
          (continuous_id.prodMk continuous_const)).pow 2)).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2)).neg)).aestronglyMeasurable).mul
        (Complex.reCLM.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _).star)))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
      have hin : ⟪ξ, b j⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have := abs_real_inner_le_norm ξ (b j); rw [hbj, mul_one] at this
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
      have hle : 4 * Real.pi ^ 2 * ⟪ξ, b j⟫_ℝ ^ 2 *
          Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) ≤ (2 * t)⁻¹ :=
        (by have : 0 ≤ 4 * Real.pi ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) := by
              positivity
            nlinarith : _ ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
              Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))).trans
          (four_pi_sq_norm_sq_exp_caloric_le ht ξ)
      have hre : |((𝓕 F : Lp ℂ 2 volume) ξ * star ((𝓕 G : Lp ℂ 2 volume) ξ)).re| ≤
          ‖(𝓕 F : Lp ℂ 2 volume) ξ‖ * ‖(𝓕 G : Lp ℂ 2 volume) ξ‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      exact mul_le_mul hle hre (abs_nonneg _) (by positivity)
  rw [← integral_finsetSum _ fun j _ ↦ hint_sp j]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hsum_b : ∑ j, ⟪ξ, b j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm] using b.sum_sq_inner_right ξ
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_b]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_four_pi_sq_mul_exp_Ioi {ξ : E} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) =
      (1 / 2 : ℝ) := by
  have hc : 0 < 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2)
    zero_lt_one hc
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, Real.rpow_one] at hint
  have hrew : (fun t : ℝ ↦
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) =
      fun t ↦ (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * Real.exp (-(8 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t)) := by
    ext t; ring_nf
  rw [hrew, integral_const_mul, hint]
  field_simp; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- `spatialGradNormSq u x t` equals `‖∇_x (u · t) x‖ ^ 2`. -/
theorem spatialGradNormSq_eq_norm_gradient_sq (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq u x t = ‖∇ (fun y ↦ u y t) x‖ ^ 2 := by
  rw [spatialGradNormSq_def, gradient, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a caloric function `u` on `E × (0, ∞)`, `(x, t) ↦ spatialGradNormSq u x t` is continuous on
`E × (0, ∞)`. -/
theorem continuousOn_spatialGradNormSq_of_caloric {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) :
    ContinuousOn (fun p : E × ℝ ↦ spatialGradNormSq u p.1 p.2) (Set.univ ×ˢ Ioi 0) := by
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
    |>.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hsub : MapsTo (fun p : E × ℝ ↦ WithLp.toLp 2 (p.1, p.2))
      (Set.univ ×ˢ Ioi 0) (upperHalfSpaceSet E) := fun p hp ↦ hp.2
  have hfd_c : ContinuousOn (fun p : E × ℝ ↦
      ‖(fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx‖ ^ 2)
      (Set.univ ×ˢ Ioi 0) :=
    (((((ContinuousLinearMap.compL ℝ E (WithLp 2 (E × ℝ)) ℝ).flip jx).continuous).comp_continuousOn
      ((hu.1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by norm_num)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn hsub)).norm).pow 2
  refine hfd_c.congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2)) :=
    (hu.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds (hsub hp))).differentiableAt
      (by norm_num)
  have hslice : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (y, p.2)) jx p.1 := by
    have h1 := (jx.hasFDerivAt (x := p.1)).fun_add
      (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), p.2)) p.1)
    have hf : (fun y : E ↦ jx y + WithLp.toLp 2 ((0 : E), p.2)) =
        fun y ↦ WithLp.toLp 2 (y, p.2) := funext fun y ↦
      (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext (by simp [jx]) (by simp [jx]))
    rw [hf] at h1; simpa using h1
  rw [spatialGradNormSq_def]
  have hcomp_eq : fderiv ℝ (fun y ↦ u y p.2) p.1 =
      (fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (p.1, p.2))).comp jx := by
    simpa only [Function.comp_def, toUpperHalfSpace_apply, WithLp.toLp_fst, WithLp.toLp_snd] using
      (hd.hasFDerivAt.comp p.1 hslice).fderiv
  rw [hcomp_eq]

/-- Product integrability of `spatialGradNormSq (heatExtension f) x t` on `E × (0, ∞)` for
`f ∈ L²(E, ℝ)`, together with the **exact caloric Littlewood–Paley `L²` identity**. -/
theorem integrable_and_integral_spatialGradNormSq_heatExtension [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2)
        ((volume : Measure E).prod (volume.restrict (Ioi 0))) ∧
      ∫ x : E, ∫ t in Ioi (0 : ℝ), spatialGradNormSq (heatExtension f) x t =
        (1 / 2 : ℝ) * ∫ x : E, f x ^ 2 := by
  set μ : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi 0))
  set F : Lp ℂ 2 (volume : Measure E) := (memLp_ofReal_complex_caloric hf).toLp (fun x ↦ (f x : ℂ))
  set FF : Lp ℂ 2 (volume : Measure E) := 𝓕 F
  have hf_tail := integrable_algebraic_tail_of_memLp_two hf
  have hμ_eq : μ = (volume.prod volume).restrict (Set.univ ×ˢ Ioi 0) := by
    dsimp [μ]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable
      (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2) μ := by
    rw [hμ_eq]
    exact (continuousOn_spatialGradNormSq_of_caloric
      (isCaloricOnUpperHalfSpace_heatExtension_of_tail hf.aestronglyMeasurable
        hf_tail)).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hnonneg : ∀ᵐ p ∂μ, 0 ≤ spatialGradNormSq (heatExtension f) p.1 p.2 :=
    .of_forall fun p ↦ spatialGradNormSq_nonneg _ _ _
  have hfourier_meas : AEStronglyMeasurable (fun p : E × ℝ ↦
      (4 * Real.pi ^ 2 * ‖p.1‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * p.2 * ‖p.1‖ ^ 2))) *
        ‖(FF : E → ℂ) p.1‖ ^ 2) μ :=
    (((continuous_const.mul (continuous_fst.norm.pow 2)).mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_snd).mul
        (continuous_fst.norm.pow 2)).neg)).aestronglyMeasurable).mul
      (((Lp.aestronglyMeasurable FF).norm.pow 2).comp_fst)
  have hplanch_sq : ∫ ξ : E, ‖(FF : E → ℂ) ξ‖ ^ 2 = ∫ x : E, f x ^ 2 := by
    have h1 := Lp.inner_fourier_eq F F
    rw [L2.inner_def, L2.inner_def] at h1
    have hL : (∫ ξ : E, ⟪(FF : E → ℂ) ξ, (FF : E → ℂ) ξ⟫_ℂ).re =
        ∫ ξ : E, ‖(FF : E → ℂ) ξ‖ ^ 2 := by
      have hc : (fun ξ : E ↦ ⟪(FF : E → ℂ) ξ, (FF : E → ℂ) ξ⟫_ℂ) =
          fun ξ ↦ Complex.ofRealCLM (‖(FF : E → ℂ) ξ‖ ^ 2) := by
        ext ξ; rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofRealCLM_apply]; push_cast; rfl
      rw [hc, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        (Complex.ofRealCLM.integrable_comp (Lp.memLp FF).norm.integrable_sq)]
      exact integral_congr_ae (.of_forall fun _ ↦ rfl)
    have hR : (∫ x : E, ⟪(F : E → ℂ) x, (F : E → ℂ) x⟫_ℂ).re = ∫ x : E, f x ^ 2 := by
      have hc : (fun x : E ↦ ⟪(F : E → ℂ) x, (F : E → ℂ) x⟫_ℂ) =ᵐ[volume]
          fun x ↦ Complex.ofRealCLM (f x ^ 2) := by
        filter_upwards [(memLp_ofReal_complex_caloric hf).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, Complex.mul_conj', Complex.norm_real, Real.norm_eq_abs,
          Complex.ofRealCLM_apply, ← Complex.ofReal_pow, sq_abs]
      rw [integral_congr_ae hc, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hf.integrable_sq)]
      exact integral_congr_ae (.of_forall fun _ ↦ rfl)
    rw [← hL, show FF = 𝓕 F from rfl, h1, hR]
  have hlint : ∫⁻ p : E × ℝ,
      ENNReal.ofReal (spatialGradNormSq (heatExtension f) p.1 p.2) ∂μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x : E, f x ^ 2) := by
    rw [lintegral_prod_symm _ hmeas.aemeasurable.ennreal_ofReal]
    have hslice_eq : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        (∫⁻ x : E, ENNReal.ofReal (spatialGradNormSq (heatExtension f) x t)) =
          ∫⁻ ξ : E, ENNReal.ofReal
            ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
              ‖(FF : E → ℂ) ξ‖ ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsp := integral_inner_gradient_heatExtension_slice hf hf ht0
      have hL_int : Integrable (fun x : E ↦ spatialGradNormSq (heatExtension f) x t) volume :=
        hsp.1.congr (.of_forall fun x ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, spatialGradNormSq_eq_norm_gradient_sq])
      have hR_int : Integrable (fun ξ : E ↦
          (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
            ‖(FF : E → ℂ) ξ‖ ^ 2) volume := by
        refine ((Lp.memLp FF).norm.integrable_sq.const_mul (2 * t)⁻¹).mono' ?_
          (.of_forall fun ξ ↦ ?_)
        · exact (((continuous_const.mul (continuous_norm.pow 2)).mul
            (Real.continuous_exp.comp
              (continuous_const.mul (continuous_norm.pow 2)).neg)).aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable FF).norm.pow 2)
        · rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (four_pi_sq_norm_sq_exp_caloric_le ht0 ξ) (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hL_int
          (.of_forall fun x ↦ spatialGradNormSq_nonneg _ _ _),
        ← ofReal_integral_eq_lintegral_ofReal hR_int (.of_forall fun _ ↦ by positivity)]
      congr 1
      have hL_eq : ∫ x : E, spatialGradNormSq (heatExtension f) x t =
          ∫ x : E, ⟪∇ (fun y ↦ heatExtension f y t) x, ∇ (fun y ↦ heatExtension f y t) x⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, spatialGradNormSq_eq_norm_gradient_sq])
      rw [hL_eq, hsp.2]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hre : ((FF : E → ℂ) ξ * star ((FF : E → ℂ) ξ)).re = ‖(FF : E → ℂ) ξ‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      change _ * ((FF : E → ℂ) ξ * star ((FF : E → ℂ) ξ)).re = _; rw [hre]
    rw [lintegral_congr_ae hslice_eq,
      ← lintegral_prod_symm _ hfourier_meas.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hfourier_meas.aemeasurable.ennreal_ofReal]
    have hξ_ae : ∀ᵐ ξ : E ∂volume,
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
          ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) *
            ‖(FF : E → ℂ) ξ‖ ^ 2)) =
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖(FF : E → ℂ) ξ‖ ^ 2) := by
      have hzero : ({(0 : E)} : Set E)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : E)
      filter_upwards [hzero] with ξ hξ
      have hξne : ξ ≠ 0 := hξ
      have h1d_int : IntegrableOn (fun t : ℝ ↦
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)))
          (Ioi 0) volume := by
        set c : ℝ := 8 * Real.pi ^ 2 * ‖ξ‖ ^ 2
        have hc : 0 < c := by positivity
        have heq_fn : (fun t : ℝ ↦
            4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * Real.exp (-(8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2))) =
            fun t ↦ (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * Real.exp (-c * t) := by
          ext t; dsimp [c]; ring_nf
        rw [heq_fn]
        exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal (h1d_int.mul_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity),
        integral_mul_const, integral_four_pi_sq_mul_exp_Ioi hξne]
    rw [lintegral_congr_ae hξ_ae, ← ofReal_integral_eq_lintegral_ofReal
      ((Lp.memLp FF).norm.integrable_sq.const_mul (1 / 2 : ℝ)) (.of_forall fun _ ↦ by positivity),
      integral_const_mul, hplanch_sq]
  have hint_prod : Integrable (fun p : E × ℝ ↦
      spatialGradNormSq (heatExtension f) p.1 p.2) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_prod, ?_⟩
  rw [← integral_prod _ hint_prod]
  have heq := ofReal_integral_eq_lintegral_ofReal hint_prod hnonneg
  rw [hlint] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).mp heq

/-- Product integrability of `spatialGradNormSq (heatExtension f) x t` on `E × (0, ∞)`. -/
theorem integrable_spatialGradNormSq_heatExtension [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    Integrable (fun p : E × ℝ ↦ spatialGradNormSq (heatExtension f) p.1 p.2)
      ((volume : Measure E).prod (volume.restrict (Ioi 0))) :=
  (integrable_and_integral_spatialGradNormSq_heatExtension hf).1

/-- **Exact caloric Littlewood–Paley `L²` identity**: for `[Nontrivial E]` and `f ∈ L²(E, ℝ)`,
`∫_E ∫_{Ioi 0} spatialGradNormSq (heatExtension f) x t dt dx = (1 / 2) ∫_E f(x)^2 dx`. -/
theorem integral_spatialGradNormSq_heatExtension [Nontrivial E] {f : E → ℝ}
    (hf : MemLp f 2 volume) :
    ∫ x : E, ∫ t in Ioi (0 : ℝ), spatialGradNormSq (heatExtension f) x t =
      (1 / 2 : ℝ) * ∫ x : E, f x ^ 2 :=
  (integrable_and_integral_spatialGradNormSq_heatExtension hf).2

private lemma inner_gradient_heatExtension_ae_eq {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (fun p : E × ℝ ↦
      ⟪∇ (fun y ↦ heatExtension f y p.2) p.1, ∇ (fun y ↦ heatExtension g y p.2) p.1⟫_ℝ) =ᵐ[
      (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))]
      fun p : E × ℝ ↦ (1 / 4 : ℝ) * (spatialGradNormSq (heatExtension (f + g)) p.1 p.2 -
        spatialGradNormSq (heatExtension (f - g)) p.1 p.2) := by
  have hf_tail := integrable_algebraic_tail_of_memLp_two hf
  have hg_tail := integrable_algebraic_tail_of_memLp_two hg
  have hμ_eq : (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ_eq]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
  have ht : 0 < p.2 := hp.2
  have hdf := (hasFDerivAt_heatExtension_spatial_of_tail hf.aestronglyMeasurable
    hf_tail p.1 ht).2.differentiableAt
  have hdg := (hasFDerivAt_heatExtension_spatial_of_tail hg.aestronglyMeasurable
    hg_tail p.1 ht).2.differentiableAt
  have hadd_eq : (fun y ↦ heatExtension (f + g) y p.2) =
      fun y ↦ heatExtension f y p.2 + heatExtension g y p.2 := funext fun y ↦ by
    simp only [heatExtension_def, Pi.add_apply, mul_add]
    exact integral_add
      (integrable_heatKernel_mul_of_tail hf.aestronglyMeasurable hf_tail y ht)
      (integrable_heatKernel_mul_of_tail hg.aestronglyMeasurable hg_tail y ht)
  have hsub_eq : (fun y ↦ heatExtension (f - g) y p.2) =
      fun y ↦ heatExtension f y p.2 - heatExtension g y p.2 := funext fun y ↦ by
    simp only [heatExtension_def, Pi.sub_apply, mul_sub]
    exact integral_sub
      (integrable_heatKernel_mul_of_tail hf.aestronglyMeasurable hf_tail y ht)
      (integrable_heatKernel_mul_of_tail hg.aestronglyMeasurable hg_tail y ht)
  rw [spatialGradNormSq_eq_norm_gradient_sq, spatialGradNormSq_eq_norm_gradient_sq,
    hadd_eq, hsub_eq, gradient, gradient, gradient, gradient, fderiv_fun_add hdf hdg,
    fderiv_fun_sub hdf hdg, map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Product integrability of the polarized spatial gradient inner product on `E × (0, ∞)`. -/
theorem integrable_inner_gradient_heatExtension [Nontrivial E] {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun p : E × ℝ ↦
        ⟪∇ (fun y ↦ heatExtension f y p.2) p.1, ∇ (fun y ↦ heatExtension g y p.2) p.1⟫_ℝ)
      ((volume : Measure E).prod (volume.restrict (Ioi 0))) :=
  (((integrable_spatialGradNormSq_heatExtension (hf.add hg)).sub
    (integrable_spatialGradNormSq_heatExtension (hf.sub hg))).const_mul (1 / 4 : ℝ)).congr
    (inner_gradient_heatExtension_ae_eq hf hg).symm

/-- **Polarized caloric Littlewood–Paley `L²` identity**: for `[Nontrivial E]` and
`f, g ∈ L²(E, ℝ)`,
`∫_E ∫_{Ioi 0} ⟪∇_x (heatExtension f · t)(x), ∇_x (heatExtension g · t)(x)⟫ dt dx =
  (1 / 2) ∫_E f(x) g(x) dx`. -/
theorem integral_inner_gradient_heatExtension [Nontrivial E] {f g : E → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : E, ∫ t in Ioi (0 : ℝ),
        ⟪∇ (fun y ↦ heatExtension f y t) x, ∇ (fun y ↦ heatExtension g y t) x⟫_ℝ =
      (1 / 2 : ℝ) * ∫ x : E, f x * g x := by
  have hint_pol := integrable_inner_gradient_heatExtension hf hg
  have hint_add := integrable_spatialGradNormSq_heatExtension (hf.add hg)
  have hint_sub := integrable_spatialGradNormSq_heatExtension (hf.sub hg)
  have hadd := integral_spatialGradNormSq_heatExtension (hf.add hg)
  have hsub := integral_spatialGradNormSq_heatExtension (hf.sub hg)
  rw [← integral_prod _ hint_pol, integral_congr_ae (inner_gradient_heatExtension_ae_eq hf hg),
    integral_const_mul, integral_sub hint_add hint_sub, integral_prod _ hint_add,
    integral_prod _ hint_sub, hadd, hsub]
  have hfg_pol : (fun x : E ↦ (f + g) x ^ 2 - (f - g) x ^ 2) = fun x ↦ 4 * (f x * g x) := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h1 := integral_sub (hf.add hg).integrable_sq (hf.sub hg).integrable_sq
  change ∫ x : E, ((f + g) x ^ 2 - (f - g) x ^ 2) = _ at h1
  rw [hfg_pol, integral_const_mul] at h1
  linarith

end CaloricLittlewoodPaley

end MeasureTheory
