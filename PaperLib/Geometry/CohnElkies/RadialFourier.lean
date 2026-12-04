module

public import PaperLib.Geometry.CohnElkies.GaussianContour

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Viazovska Radial Eigenfunctions of the 24-Dimensional Fourier Transform

This module constructs radial Schwartz `+1` and `-1` eigenfunctions for the 24-dimensional
Euclidean Fourier transform on `EuclideanSpace ℝ (Fin 24)` from upper-half-plane quasimodular and
modular kernels via four-piece contour integral transforms.

## Main declarations

* `EuclideanGeometry.isOpen_lt_re_sq`, `EuclideanGeometry.ofReal_mem_lt_re_sq`,
  `EuclideanGeometry.isConnected_lt_re_sq`, `EuclideanGeometry.differentiable_integral_exp_sq_Ioo`,
  `EuclideanGeometry.differentiableOn_integral_imag_exp_sq_Ioi`.
* `EuclideanGeometry.viazovskaPlusProfile`,
  `EuclideanGeometry.differentiableOn_viazovskaPlusProfile`,
  `EuclideanGeometry.viazovskaPlusProfile_of_two_lt`, `EuclideanGeometry.viazovskaPlusSchwartz`,
  `EuclideanGeometry.fourier_viazovskaPlusSchwartz`.
* `EuclideanGeometry.viazovskaMinusProfile`,
  `EuclideanGeometry.differentiableOn_viazovskaMinusProfile`,
  `EuclideanGeometry.viazovskaMinusProfile_of_two_lt`, `EuclideanGeometry.viazovskaMinusSchwartz`,
  `EuclideanGeometry.fourier_viazovskaMinusSchwartz`,
  `EuclideanGeometry.fourier_upperHalfGaussian24_I`,
  `EuclideanGeometry.exists_radial_plus_eigenfunction24_ne_zero`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set
open scoped FourierTransform Interval Manifold RealInnerProductSpace SchwartzMap Topology
open UpperHalfPlane hiding I

namespace EuclideanGeometry

/-! ### 1. Holomorphic parametric integrals and connected quadratic domains -/

/-- Openness of the quadratic half-domain `{r : ℂ | c < (r ^ 2).re}`. -/
theorem isOpen_lt_re_sq (c : ℝ) : IsOpen {r : ℂ | c < (r ^ 2).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))

/-- Every real point `(x : ℂ)` lies in `{r : ℂ | c < (r ^ 2).re}` whenever `c < 0`. -/
theorem ofReal_mem_lt_re_sq {c : ℝ} (hc : c < 0) (x : ℝ) :
    (x : ℂ) ∈ {r : ℂ | c < (r ^ 2).re} := by
  change c < ((x : ℂ) ^ 2).re; rw [← Complex.ofReal_pow, Complex.ofReal_re]; linarith [sq_nonneg x]

/-- For `c < 0`, `{r : ℂ | c < (r ^ 2).re}` is star-convex at `0` and hence connected. -/
theorem isConnected_lt_re_sq {c : ℝ} (hc : c < 0) : IsConnected {r : ℂ | c < (r ^ 2).re} := by
  have h0 : (0 : ℂ) ∈ {r : ℂ | c < (r ^ 2).re} := by simpa using ofReal_mem_lt_re_sq hc 0
  have hstar : StarConvex ℝ (0 : ℂ) {r : ℂ | c < (r ^ 2).re} := fun r hr a b ha hb hab ↦ by
    simp only [smul_zero, zero_add]; change c < (((b : ℂ) * r) ^ 2).re
    rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hr_gt : c < (r ^ 2).re := hr
    by_cases hsign : 0 ≤ (r ^ 2).re <;> nlinarith [sq_nonneg b]
  exact (hstar.isPathConnected h0).isConnected

/-- Parametric holomorphicity on all of `ℂ` for bounded-curve Gaussian integrals over `(0, 1)`. -/
theorem differentiable_integral_exp_sq_Ioo {w z : ℝ → ℂ} {B : ℝ}
    (hw : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume)
    (hz_meas : AEMeasurable z (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hz_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖z t‖ ≤ B) :
    Differentiable ℂ (fun r : ℂ ↦
      ∫ t in Set.Ioo (0 : ℝ) 1, w t * cexp ((Real.pi : ℂ) * I * r ^ 2 * z t)) := by
  intro r₀; let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let B' := max B 0; let R := ‖r₀‖ + 1
  let F : ℂ → ℝ → ℂ := fun r t ↦ w t * cexp ((Real.pi : ℂ) * I * r ^ 2 * z t)
  let F' : ℂ → ℝ → ℂ := fun r t ↦
    w t * (2 * (Real.pi : ℂ) * I * r * z t * cexp ((Real.pi : ℂ) * I * r ^ 2 * z t))
  let bound : ℝ → ℝ := fun t ↦ ‖w t‖ * (2 * Real.pi * R * B' * Real.exp (Real.pi * R ^ 2 * B'))
  have hae_mem : ∀ᵐ t ∂μ, t ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hF_meas : ∀ r : ℂ, AEStronglyMeasurable (F r) μ := fun r ↦
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦
      p.1 * cexp ((Real.pi : ℂ) * I * r ^ 2 * p.2)).comp_aestronglyMeasurable
      (hw.aestronglyMeasurable.prodMk hz_meas.aestronglyMeasurable)
  have hF'_meas : AEStronglyMeasurable (F' r₀) μ :=
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦
      p.1 * (2 * (Real.pi : ℂ) * I * r₀ * p.2 *
        cexp ((Real.pi : ℂ) * I * r₀ ^ 2 * p.2))).comp_aestronglyMeasurable
      (hw.aestronglyMeasurable.prodMk hz_meas.aestronglyMeasurable)
  have hexp_bd : ∀ (r : ℂ) (t : ℝ), ‖r‖ ≤ R → t ∈ Set.Ioo (0 : ℝ) 1 →
      Real.exp (((Real.pi : ℂ) * I * r ^ 2 * z t).re) ≤ Real.exp (Real.pi * R ^ 2 * B') :=
    fun r t hrR ht ↦ Real.exp_le_exp.mpr <| (Complex.re_le_norm _).trans <| by
      have hzt : ‖z t‖ ≤ B' := (hz_bound t ht).trans (le_max_left B 0)
      exact (by simp [abs_of_pos Real.pi_pos, mul_assoc] :
        ‖(Real.pi : ℂ) * I * r ^ 2 * z t‖ = Real.pi * ‖r‖ ^ 2 * ‖z t‖).le.trans (by gcongr)
  have hF_int : Integrable (F r₀) μ :=
    (hw.norm.mul_const (Real.exp (Real.pi * R ^ 2 * B'))).mono' (hF_meas r₀) <| by
      filter_upwards [hae_mem] with t ht; dsimp only [F]; rw [Complex.norm_mul, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (hexp_bd r₀ t (by dsimp only [R]; linarith) ht)
        (norm_nonneg _)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (s := ball r₀ 1) (ball_mem_nhds r₀ zero_lt_one) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas ?_ (hw.norm.mul_const _) ?_).2).differentiableAt
  · filter_upwards [hae_mem] with t ht r hr
    have hrR : ‖r‖ ≤ R := by
      rw [mem_ball, dist_eq_norm] at hr; dsimp only [R]; linarith [norm_sub_norm_le r r₀]
    have hzt : ‖z t‖ ≤ B' := (hz_bound t ht).trans (le_max_left B 0)
    dsimp only [F', bound]; rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_exp]
    have h1 : ‖2 * (Real.pi : ℂ) * I * r * z t‖ ≤ 2 * Real.pi * R * B' :=
      (by simp [abs_of_pos Real.pi_pos, mul_assoc] :
        ‖2 * (Real.pi : ℂ) * I * r * z t‖ = 2 * Real.pi * ‖r‖ * ‖z t‖).le.trans (by gcongr)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 (hexp_bd r t hrR ht) (Real.exp_pos _).le (by positivity))
      (norm_nonneg _)).trans_eq (by ring)
  · refine Filter.Eventually.of_forall fun t r _ ↦ ?_
    have hd1 : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * I * u ^ 2 * z t)
        (2 * (Real.pi : ℂ) * I * r * z t) r :=
      (((hasDerivAt_pow 2 r).const_mul ((Real.pi : ℂ) * I)).mul_const (z t)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using (hd1.cexp.const_mul (w t))

private lemma integrableOn_t_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hc)) 0).const_mul (2 / c) |>.mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)]
  have ht_le : t ≤ (2 / c) * Real.exp ((c / 2) * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [Real.add_one_le_exp ((c / 2) * t)]
  exact (mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma exists_global_exp_bound_Ioi {w : ℝ → ℂ} {c : ℝ}
    (hw_cont : ContinuousOn w (Set.Ici (1 : ℝ)))
    (hw_decay : ∃ C y₀ : ℝ, 0 < y₀ ∧ ∀ t : ℝ, max 1 y₀ ≤ t → ‖w t‖ ≤ C * Real.exp (-c * t)) :
    ∃ K ≥ 0, ∀ t ∈ Set.Ioi (1 : ℝ), ‖w t‖ ≤ K * Real.exp (-c * t) := by
  obtain ⟨C, y₀, _, hC⟩ := hw_decay; let Y : ℝ := max 1 y₀
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 1) (b := Y)).exists_bound_of_continuousOn
    (hw_cont.mono Icc_subset_Ici_self)
  refine ⟨max 0 (max C (M₀ * Real.exp (|c| * Y))), le_max_left _ _, fun t ht ↦ ?_⟩
  by_cases htY : Y ≤ t
  · exact (hC t htY).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _))
      (Real.exp_pos _).le)
  · have ht_mem : t ∈ Set.Icc (1 : ℝ) Y := ⟨ht.le, (not_le.mp htY).le⟩
    have hexp1 : 1 ≤ Real.exp (|c| * Y) * Real.exp (-c * t) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have h1 : c * t ≤ |c| * t :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (zero_le_one.trans ht_mem.1)
      have h2 : |c| * t ≤ |c| * Y := mul_le_mul_of_nonneg_left ht_mem.2 (abs_nonneg c)
      linarith [show -c * t = -(c * t) by ring]
    calc
      ‖w t‖ ≤ (max 0 M₀ * Real.exp (|c| * Y)) * Real.exp (-c * t) := by
        rw [mul_assoc]; exact ((hM₀ t ht_mem).trans (le_max_right 0 M₀)).trans
          (le_mul_of_one_le_right (le_max_left 0 M₀) hexp1)
      _ ≤ max 0 (max C (M₀ * Real.exp (|c| * Y))) * Real.exp (-c * t) := by
        gcongr; rcases le_total 0 M₀ with hM0 | hM0
        · rw [max_eq_right hM0]; exact le_max_of_le_right (le_max_right _ _)
        · rw [max_eq_left hM0, zero_mul]; exact le_max_left _ _

/-- Parametric holomorphicity on `{r : ℂ | -a < (r ^ 2).re}` for vertical-ray Gaussian integrals
`∫ t in (1, ∞), w t * exp(π i r² (i t))` when `‖w t‖ = O(exp(-a π t))`. -/
theorem differentiableOn_integral_imag_exp_sq_Ioi {w : ℝ → ℂ} {a : ℝ}
    (hw_cont : ContinuousOn w (Set.Ici (1 : ℝ)))
    (hw_decay : ∃ C y₀ : ℝ, 0 < y₀ ∧ ∀ t : ℝ, max 1 y₀ ≤ t →
      ‖w t‖ ≤ C * Real.exp (-a * Real.pi * t)) :
    DifferentiableOn ℂ
      (fun r : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), w t * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ))))
      {r : ℂ | -a < (r ^ 2).re} := by
  intro r₀ hr₀; have hr₀' : -a < (r₀ ^ 2).re := hr₀
  obtain ⟨K, hK0, hw_all⟩ := exists_global_exp_bound_Ioi (c := a * Real.pi) hw_cont
    (by obtain ⟨C, y₀, hy₀, hC⟩ := hw_decay
        exact ⟨C, y₀, hy₀, fun t ht ↦ by simpa [neg_mul, mul_assoc] using hC t ht⟩)
  let δ : ℝ := ((r₀ ^ 2).re + a) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let R : ℝ := ‖r₀‖ + 1
  let U : Set ℂ := {r : ℂ | -a + δ < (r ^ 2).re} ∩ ball r₀ 1
  have hr₀_U : r₀ ∈ U := ⟨by change -a + δ < (r₀ ^ 2).re; dsimp only [δ]; linarith,
    mem_ball_self zero_lt_one⟩
  let μ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun r t ↦ w t * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun r t ↦
    w t * (-2 * (Real.pi : ℂ) * r * (t : ℂ) * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ))))
  let bound : ℝ → ℝ := fun t ↦ (2 * Real.pi * R * K) * (t * Real.exp (-(Real.pi * δ) * t))
  have hae_mem : ∀ᵐ t ∂μ, t ∈ Set.Ioi (1 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hw_meas : AEStronglyMeasurable w μ :=
    (hw_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hF_meas : ∀ r : ℂ, AEStronglyMeasurable (F r) μ := fun r ↦
    hw_meas.mul (by fun_prop : Continuous fun t : ℝ ↦
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r₀) μ :=
    hw_meas.mul (by fun_prop : Continuous fun t : ℝ ↦ -2 * (Real.pi : ℂ) * r₀ * (t : ℂ) *
      cexp ((Real.pi : ℂ) * I * r₀ ^ 2 * (I * (t : ℂ)))).aestronglyMeasurable
  have hexp_re : ∀ (r : ℂ) (t : ℝ),
      ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ))).re = -Real.pi * (r ^ 2).re * t := fun r t ↦ by
    have heq : (Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)) = ((-Real.pi * t : ℝ) : ℂ) * r ^ 2 := by
      push_cast; linear_combination (Real.pi : ℂ) * r ^ 2 * (t : ℂ) * I_sq
    rw [heq, Complex.re_ofReal_mul]; ring
  have hexp_prod : ∀ (r : ℂ) (t : ℝ), -a + δ ≤ (r ^ 2).re → 0 ≤ t →
      Real.exp (-(a * Real.pi) * t) * Real.exp (-Real.pi * (r ^ 2).re * t) ≤
        Real.exp (-(Real.pi * δ) * t) := fun r t hr_re ht0 ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -(a * Real.pi) * t + -Real.pi * (r ^ 2).re * t = (-a - (r ^ 2).re) * (Real.pi * t)
      by ring, show -(Real.pi * δ) * t = -δ * (Real.pi * t) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg Real.pi_pos.le ht0)
  have hF_int : Integrable (F r₀) μ :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos Real.pi_pos hδ)) 1).const_mul K).mono'
      (hF_meas r₀) <| by
        filter_upwards [hae_mem] with t ht
        dsimp only [F]; rw [Complex.norm_mul, Complex.norm_exp, hexp_re]
        exact (mul_le_mul_of_nonneg_right (hw_all t ht) (Real.exp_pos _).le).trans
          ((mul_assoc K _ _).le.trans
            (mul_le_mul_of_nonneg_left (hexp_prod r₀ t hr₀_U.1.le (zero_le_one.trans ht.le)) hK0))
  have hbound_int : Integrable bound μ :=
    ((integrableOn_t_mul_exp_neg_Ioi (mul_pos Real.pi_pos hδ)).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul (2 * Real.pi * R * K)
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
    (((isOpen_lt_re_sq (-a + δ)).inter isOpen_ball).mem_nhds hr₀_U)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_).2)
    |>.differentiableAt.differentiableWithinAt
  · filter_upwards [hae_mem] with t ht r hr
    have hrR : ‖r‖ ≤ R := by
      have hrb : r ∈ ball r₀ 1 := hr.2
      rw [mem_ball, dist_eq_norm] at hrb; dsimp only [R]; linarith [norm_sub_norm_le r r₀]
    have ht0 : 0 < t := zero_lt_one.trans ht; have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    dsimp only [F', bound]; rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_exp, hexp_re]
    have hnorm_fac : ‖-2 * (Real.pi : ℂ) * r * (t : ℂ)‖ ≤ 2 * Real.pi * R * t :=
      (by simp [abs_of_pos Real.pi_pos, abs_of_pos ht0, mul_assoc] :
        ‖-2 * (Real.pi : ℂ) * r * (t : ℂ)‖ = 2 * Real.pi * ‖r‖ * t).le.trans (by gcongr)
    refine ((mul_le_mul (hw_all t ht)
      (mul_le_mul_of_nonneg_right hnorm_fac (Real.exp_pos _).le)
      (by positivity) (by positivity)).trans_eq (by ring : _ = (2 * Real.pi * R * K) * t *
        (Real.exp (-(a * Real.pi) * t) * Real.exp (-Real.pi * (r ^ 2).re * t)))).trans ?_
    exact (mul_le_mul_of_nonneg_left (hexp_prod r t hr.1.le ht0.le) (by positivity)).trans_eq
      (mul_assoc _ _ _)
  · refine Filter.Eventually.of_forall fun t r _ ↦ ?_
    have hd1 : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * I * u ^ 2 * (I * (t : ℂ)))
        (-2 * (Real.pi : ℂ) * r * (t : ℂ)) r :=
      (((hasDerivAt_pow 2 r).const_mul ((Real.pi : ℂ) * I)).mul_const (I * (t : ℂ))).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
            linear_combination 2 * (Real.pi : ℂ) * r * (t : ℂ) * I_sq)
    simpa [F, F', mul_assoc, mul_comm, mul_left_comm] using (hd1.cexp.const_mul (w t))

/-! ### 2. Shared cusp-decay, Schwartz-contour, and vertical-splitting helpers -/

private abbrev CuspDecay (α : ℝ) (f : ℍ → ℂ) : Prop :=
  ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖f z‖ ≤ C * Real.exp (-α * z.im)

private abbrev ZeroDecay (α : ℝ) (w : ℝ → ℂ) : Prop :=
  ∃ C > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖w t‖ ≤ C * Real.exp (-α / t)

private lemma I_pow_ten : (I : ℂ) ^ 10 = -1 := by
  rw [show (10 : ℕ) = 4 * 2 + 2 by rfl, pow_add, pow_mul, I_pow_four, one_pow, one_mul, I_sq]

private lemma I_zpow_neg_twelve : (I : ℂ) ^ (-12 : ℤ) = 1 := by
  rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
    show (I : ℂ) ^ 12 = (I ^ 4) ^ 3 by ring, I_pow_four, one_pow, inv_one]

private lemma modular_S_smul_coe (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]; exact inv_neg

private lemma cexp_pi_I_sq_mul_I (r t : ℝ) :
    cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) =
      (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1; push_cast
  linear_combination (Real.pi : ℂ) * (r : ℂ) ^ 2 * (t : ℂ) * I_sq

private lemma re_pi_I_sq_mul (r : ℝ) (u : ℂ) :
    ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u).re = -Real.pi * r ^ 2 * u.im := by
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

private lemma integrableOn_imag_of_strip_bound {G : ℂ → ℂ} (hG : ContinuousOn G {u : ℂ | 0 < u.im})
    (Y₀ K : ℝ) {α : ℝ} (hα : 0 < α)
    (hbound : ∀ t : ℝ, max 1 Y₀ ≤ t → ‖G (I * (t : ℂ))‖ ≤ K * Real.exp (-α * t)) :
    IntegrableOn (fun t : ℝ ↦ G (I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) volume := by
  let T₁ : ℝ := max 1 Y₀
  have hcont : ContinuousOn (fun t : ℝ ↦ G (I * (t : ℂ)) * I) (Set.Ici 1) :=
    (hG.comp (by fun_prop) fun _ ht ↦ by simpa using zero_lt_one.trans_le ht).mul
      continuousOn_const
  have h2 : IntegrableOn (fun t : ℝ ↦ G (I * (t : ℂ)) * I) (Set.Ioi T₁) volume :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) T₁).const_mul K).mono' ((hcont.mono
      fun _ (ht : _ ∈ Set.Ioi T₁) ↦ (le_max_left 1 Y₀).trans ht.le).aestronglyMeasurable
      measurableSet_Ioi) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_mul, norm_I, mul_one]; exact hbound t ht.le)
  exact ((hcont.mono Icc_subset_Ici_self).integrableOn_Icc.union h2).mono_set fun t ht ↦
    if h : t ≤ T₁ then Or.inl ⟨ht.le, h⟩ else Or.inr (not_le.mp h)

private lemma neg_four_mul_sin_sq_eq (r : ℝ) :
    -4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 =
      cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2) - 2 + cexp (-(Real.pi : ℂ) * I * (r : ℂ) ^ 2) := by
  let θ : ℂ := ((Real.pi * r ^ 2 / 2 : ℝ) : ℂ); rw [Complex.ofReal_sin, Complex.sin]
  have h2θ : 2 * θ * I = (Real.pi : ℂ) * I * (r : ℂ) ^ 2 := by dsimp only [θ]; push_cast; ring
  rw [← h2θ, show -(Real.pi : ℂ) * I * (r : ℂ) ^ 2 = -(2 * θ * I) by rw [h2θ]; ring]
  have hexp_mul : cexp (-θ * I) * cexp (θ * I) = 1 := by
    rw [← Complex.exp_add, show -θ * I + θ * I = 0 by ring, Complex.exp_zero]
  have hsq1 : cexp (-θ * I) ^ 2 = cexp (-(2 * θ * I)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsq2 : cexp (θ * I) ^ 2 = cexp (2 * θ * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  calc
    -4 * ((cexp (-θ * I) - cexp (θ * I)) * I / 2) ^ 2 = -(I ^ 2) *
        (cexp (-θ * I) ^ 2 - 2 * (cexp (-θ * I) * cexp (θ * I)) + cexp (θ * I) ^ 2) := by ring
    _ = cexp (2 * θ * I) - 2 + cexp (-(2 * θ * I)) := by rw [I_sq, hexp_mul, hsq1, hsq2]; ring

private noncomputable def imagRayWeight (f : ℍ → ℂ) (t : ℝ) : ℂ := f (ofComplex (I * (t : ℂ))) * I

private lemma continuousOn_imagRayWeight {f : ℍ → ℂ} (hf : MDiff f) :
    ContinuousOn (imagRayWeight f) (Set.Ici (1 : ℝ)) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn.comp
    (by fun_prop : Continuous fun t : ℝ ↦ I * (t : ℂ)).continuousOn
    fun _ ht ↦ by simpa using zero_lt_one.trans_le ht).mul continuousOn_const

private lemma cusp_decay_imagRayWeight {f : ℍ → ℂ} {α : ℝ} (hf_cusp : CuspDecay α f) :
    ∃ C y₀ : ℝ, 0 < y₀ ∧ ∀ t : ℝ, max 1 y₀ ≤ t → ‖imagRayWeight f t‖ ≤ C * Real.exp (-α * t) := by
  obtain ⟨C, y₀, hy₀, hC⟩ := hf_cusp; refine ⟨C, y₀, hy₀, fun t ht ↦ ?_⟩
  have him : 0 < (I * (t : ℂ)).im := by
    simpa using (zero_lt_one.trans_le (le_max_left 1 y₀)).trans_le ht
  have hzw_im : (⟨I * (t : ℂ), him⟩ : ℍ).im = t := by change (I * (t : ℂ)).im = t; simp
  dsimp only [imagRayWeight]; rw [Complex.norm_mul, norm_I, mul_one, ofComplex_apply_of_im_pos him]
  have h1 := hC ⟨I * (t : ℂ), him⟩ (hzw_im.symm ▸ (le_max_right 1 y₀).trans ht)
  rwa [hzw_im] at h1

private lemma differentiable_oblique_integral (c : ℝ) {w : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hw_cont : ContinuousOn w (Set.Ioi (0 : ℝ))) (hw_cusp : ZeroDecay α w) :
    Differentiable ℂ (fun r : ℂ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, w t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)))) := by
  obtain ⟨C, hC, t₀, ht₀, hcusp⟩ := hw_cusp
  let t₁ : ℝ := min (1 / 2) t₀; have ht₁ : 0 < t₁ := by positivity
  have h1 : IntegrableOn w (Set.Ioo 0 t₁) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      ((hw_cont.mono fun _ (ht : _ ∈ Set.Ioo 0 t₁) ↦ ht.1).aestronglyMeasurable measurableSet_Ioo)
      C (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hcusp t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).trans
          (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht.1.le))))
  have h2 : IntegrableOn w (Set.Icc t₁ 1) volume :=
    (hw_cont.mono fun _ (ht : _ ∈ Set.Icc t₁ 1) ↦ lt_of_lt_of_le ht₁ ht.1).integrableOn_Icc
  have hw_int : IntegrableOn w (Set.Ioo (0 : ℝ) 1) volume := (h1.union h2).mono_set fun t ht ↦
    if h : t < t₁ then Or.inl ⟨ht.1, h⟩ else Or.inr ⟨not_lt.mp h, ht.2.le⟩
  exact differentiable_integral_exp_sq_Ioo (B := |c| + ‖-(c : ℂ) + I‖) hw_int
    (by fun_prop : Continuous _).aemeasurable fun t ht ↦ by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [ht.2, norm_nonneg (-(c : ℂ) + I)]

private lemma neg_four_sin_sq_vertical_split {G₀ : ℂ → ℂ}
    (hG₀ : DifferentiableOn ℂ G₀ {u : ℂ | 0 < u.im}) (r : ℝ)
    (hcusp : ∀ c : ℝ, ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im →
      K ≤ (-1 / (u - (c : ℂ))).im →
      ‖G₀ (u - (c : ℂ)) * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ M)
    (hstrip : ∀ c : ℝ, ∃ Y₀ K : ℝ, ∃ α > 0, ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| →
      ‖G₀ (u - (c : ℂ)) * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ K * Real.exp (-α * u.im)) :
    -4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ), G₀ (I * (t : ℂ)) *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) * I) =
      (∫ t in Set.Ioo (0 : ℝ) 1, G₀ ((1 + I) * (t : ℂ)) * (1 + I) *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (-1 + (1 + I) * (t : ℂ)))) +
      (∫ t in Set.Ioo (0 : ℝ) 1, G₀ ((-1 + I) * (t : ℂ)) * (-1 + I) *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (1 + (-1 + I) * (t : ℂ)))) -
      2 * (∫ t in Set.Ioo (0 : ℝ) 1, G₀ (I * (t : ℂ)) * I *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ)))) +
      ∫ t in Set.Ioi (1 : ℝ),
        (G₀ (I * (t : ℂ) + 1) - 2 * G₀ (I * (t : ℂ)) + G₀ (I * (t : ℂ) - 1)) * I *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) := by
  let G : ℝ → ℂ → ℂ := fun c u ↦ G₀ (u - (c : ℂ)) * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)
  have hG_diff : ∀ c : ℝ, DifferentiableOn ℂ (G c) {u : ℂ | 0 < u.im} := fun c ↦
    (hG₀.comp ((by fun_prop : Differentiable ℂ fun u : ℂ ↦ u - (c : ℂ)).differentiableOn
      (s := {u : ℂ | 0 < u.im})) fun u (hu : 0 < u.im) ↦ by
        change 0 < (u - (c : ℂ)).im; simpa using hu).mul
      (differentiable_id.const_mul ((Real.pi : ℂ) * I * (r : ℂ) ^ 2)).cexp.differentiableOn
  have hray := fun c : ℝ ↦ integral_vertical_ray_eq_oblique_add_imag_ray c (hG_diff c)
    (hcusp c) (hstrip c)
  have hshift_c : ∀ c : ℝ, (∫ t in Set.Ioi (0 : ℝ), G c ((c : ℂ) + I * (t : ℂ)) * I) =
      cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (c : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ), G 0 (I * (t : ℂ)) * I := fun c ↦ by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [G]; rw [Complex.ofReal_zero, sub_zero, add_sub_cancel_left,
      show (Real.pi : ℂ) * I * (r : ℂ) ^ 2 * ((c : ℂ) + I * (t : ℂ)) =
        (Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (c : ℂ) +
          (Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ)) by ring, Complex.exp_add]; ring
  have hint_imag : ∀ c : ℝ, IntegrableOn (fun t : ℝ ↦ G c (I * (t : ℂ)) * I)
      (Set.Ioi (1 : ℝ)) volume := fun c ↦ by
    obtain ⟨Y₀, K, α', hα', hbound⟩ := hstrip c
    exact integrableOn_imag_of_strip_bound (hG_diff c).continuousOn Y₀ K hα' fun t ht ↦ by
      have hb := hbound (I * (t : ℂ)) (by simpa using (le_max_right 1 Y₀).trans ht) (by simp)
      simpa only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        Complex.ofReal_im, Complex.ofReal_re, add_zero, zero_add] using hb
  have himag : (∫ t in Set.Ioi (1 : ℝ), G (-1) (I * (t : ℂ)) * I) -
        2 * (∫ t in Set.Ioi (1 : ℝ), G 0 (I * (t : ℂ)) * I) +
        (∫ t in Set.Ioi (1 : ℝ), G 1 (I * (t : ℂ)) * I) =
      ∫ t in Set.Ioi (1 : ℝ),
        (G₀ (I * (t : ℂ) + 1) - 2 * G₀ (I * (t : ℂ)) + G₀ (I * (t : ℂ) - 1)) * I *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) := by
    rw [← integral_const_mul, ← integral_sub (f := fun t : ℝ ↦ G (-1) (I * (t : ℂ)) * I)
      (g := fun t : ℝ ↦ 2 * (G 0 (I * (t : ℂ)) * I)) (hint_imag (-1))
      ((hint_imag 0).const_mul 2), ← integral_add
      (f := fun t : ℝ ↦ G (-1) (I * (t : ℂ)) * I - 2 * (G 0 (I * (t : ℂ)) * I))
      (g := fun t : ℝ ↦ G 1 (I * (t : ℂ)) * I)
      ((hint_imag (-1)).sub ((hint_imag 0).const_mul 2)) (hint_imag 1)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [G]; simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add,
      Complex.ofReal_zero, sub_zero]; ring
  have hobl : ∀ c : ℝ,
      (∫ t in Set.Ioo (0 : ℝ) 1, G c ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I)) =
      ∫ t in Set.Ioo (0 : ℝ) 1, G₀ ((-(c : ℂ) + I) * (t : ℂ)) * (-(c : ℂ) + I) *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) :=
    fun c ↦ setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp only [G]; rw [add_sub_cancel_left]; ring
  have hmain : -4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ), G 0 (I * (t : ℂ)) * I) =
      (∫ t in Set.Ioi (0 : ℝ), G (-1) (((-1 : ℝ) : ℂ) + I * (t : ℂ)) * I) -
        2 * (∫ t in Set.Ioi (0 : ℝ), G 0 (((0 : ℝ) : ℂ) + I * (t : ℂ)) * I) +
        (∫ t in Set.Ioi (0 : ℝ), G 1 (((1 : ℝ) : ℂ) + I * (t : ℂ)) * I) := by
    rw [hshift_c (-1), hshift_c 0, hshift_c 1, neg_four_mul_sin_sq_eq r]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]; ring
  rw [← (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    dsimp only [G]; simp only [Complex.ofReal_zero, sub_zero] :
      (∫ t in Set.Ioi (0 : ℝ), G 0 (I * (t : ℂ)) * I) = _),
    hmain, hray (-1), hray 0, hray 1, hobl (-1), hobl 0, hobl 1]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero,
    zero_add] at hobl ⊢
  linear_combination himag

private lemma periodic_comp_ofComplex_int {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, f (ModularGroup.T • z) = f z) (u : ℂ) (k : ℤ) :
    f (ofComplex (u + (k : ℂ))) = f (ofComplex u) := by
  have hper1 : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    rw [← UpperHalfPlane.modular_T_smul]; exact hf τ
  rw [show u + (k : ℂ) = u + (k : ℝ) * (1 : ℝ) by push_cast; ring]
  simpa [Function.comp_apply] using (UpperHalfPlane.periodic_comp_ofComplex hper1).int_mul k u

private lemma oblique_cusp_im_ge {c : ℝ} (hc : c ^ 2 ≤ 1) {t : ℝ} (ht : 0 < t) :
    1 / (2 * t) ≤ (-1 / ((-(c : ℂ) + I) * (t : ℂ))).im := by
  have hnsq : Complex.normSq ((-(c : ℂ) + I) * (t : ℂ)) = (c ^ 2 + 1) * t ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_ofReal]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_im, zero_add]; ring
  have hw_im_eq : (-1 / ((-(c : ℂ) + I) * (t : ℂ))).im = 1 / ((c ^ 2 + 1) * t) := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, hnsq,
      show ((-(c : ℂ) + I) * (t : ℂ)).im = t by simp]; field_simp [ht.ne']
  rw [hw_im_eq]
  exact one_div_le_one_div_of_le (mul_pos (by positivity) ht) (by nlinarith)

private lemma horoball_norm_and_exp_le (c r : ℝ) {u : ℂ} (hu : 0 < u.im)
    (h1 : 1 ≤ (-1 / (u - (c : ℂ))).im) :
    ‖u - (c : ℂ)‖ ≤ 1 ∧ ‖cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · let τ : ℂ := -1 / (u - (c : ℂ))
    have hτ_eq : u - (c : ℂ) = -1 / τ := by dsimp only [τ]; rw [div_div_eq_mul_div]; ring
    rw [hτ_eq, norm_div, norm_neg, norm_one]
    exact div_le_one_of_le₀ (h1.trans ((le_abs_self τ.im).trans (Complex.abs_im_le_norm τ)))
      (norm_nonneg τ)
  · rw [Complex.norm_exp, Real.exp_le_one_iff, re_pi_I_sq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg r]) hu.le

/-! ### 3. General Viazovska `+1` radial eigenfunction in dimension 24 -/

private noncomputable def plusWeightCusp (φ : ℍ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  φ (ofComplex (-1 / ((-(c : ℂ) + I) * (t : ℂ)))) *
    ((-(c : ℂ) + I) * (t : ℂ)) ^ 10 * (-(c : ℂ) + I)

/-- Analytic continuation of the Viazovska `+1` radial eigenfunction profile `a(r)` defined by the
four-piece upper-half-plane contour transform of `φ : ℍ → ℂ`. -/
noncomputable def viazovskaPlusProfile (φ : ℍ → ℂ) (r : ℂ) : ℂ :=
  (∫ t in Set.Ioo (0 : ℝ) 1, plusWeightCusp φ (-1) t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (-1 + (1 + I) * (t : ℂ)))) +
    (∫ t in Set.Ioo (0 : ℝ) 1, plusWeightCusp φ 1 t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (1 + (-1 + I) * (t : ℂ)))) -
    2 * (∫ t in Set.Ioo (0 : ℝ) 1, plusWeightCusp φ 0 t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) +
    2 * (∫ t in Set.Ioi (1 : ℝ), imagRayWeight φ t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ))))

/-- Explicit four-contour integral formula for `viazovskaPlusProfile`. -/
theorem viazovskaPlusProfile_def (φ : ℍ → ℂ) (r : ℂ) :
    viazovskaPlusProfile φ r =
      (∫ t in Set.Ioo (0 : ℝ) 1,
        φ (ofComplex (-1 / ((1 + I) * (t : ℂ)))) * ((1 + I) * (t : ℂ)) ^ 10 * (1 + I) *
          cexp ((Real.pi : ℂ) * I * r ^ 2 * (-1 + (1 + I) * (t : ℂ)))) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        φ (ofComplex (-1 / ((-1 + I) * (t : ℂ)))) * ((-1 + I) * (t : ℂ)) ^ 10 * (-1 + I) *
          cexp ((Real.pi : ℂ) * I * r ^ 2 * (1 + (-1 + I) * (t : ℂ)))) -
      2 * (∫ t in Set.Ioo (0 : ℝ) 1,
        φ (ofComplex (-1 / (I * (t : ℂ)))) * (I * (t : ℂ)) ^ 10 * I *
          cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) +
      2 * (∫ t in Set.Ioi (1 : ℝ),
        φ (ofComplex (I * (t : ℂ))) * I * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) := by
  simp only [viazovskaPlusProfile, plusWeightCusp, imagRayWeight, Complex.ofReal_neg,
    Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero, zero_add]

/-- Evenness of `viazovskaPlusProfile φ`. -/
theorem viazovskaPlusProfile_neg (φ : ℍ → ℂ) (r : ℂ) :
    viazovskaPlusProfile φ (-r) = viazovskaPlusProfile φ r := by
  simp only [viazovskaPlusProfile, neg_sq]

private lemma neg_one_div_oblique_im_pos (c : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < (-1 / ((-(c : ℂ) + I) * (t : ℂ))).im := by
  have him : ((-(c : ℂ) + I) * (t : ℂ)).im = t := by simp
  have hne : (-(c : ℂ) + I) * (t : ℂ) ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at him; linarith
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg, him]
  exact div_pos ht (Complex.normSq_pos.mpr hne)

private lemma continuousOn_plusWeightCusp {φ : ℍ → ℂ} (hφ : MDiff φ) (c : ℝ) :
    ContinuousOn (plusWeightCusp φ c) (Set.Ioi (0 : ℝ)) := by
  have hden : Continuous (fun t : ℝ ↦ (-(c : ℂ) + I) * (t : ℂ)) := by fun_prop
  have hdiv : ContinuousOn (fun t : ℝ ↦ -1 / ((-(c : ℂ) + I) * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div hden.continuousOn fun t ht h ↦ by
      have him : ((-(c : ℂ) + I) * (t : ℂ)).im = t := by simp
      rw [h, Complex.zero_im] at him; exact ht.ne him
  exact (((UpperHalfPlane.mdifferentiable_iff.mp hφ).continuousOn.comp hdiv
    fun _ ht ↦ neg_one_div_oblique_im_pos c ht).mul (hden.pow 10).continuousOn).mul
    continuousOn_const

private lemma cusp_decay_plusWeightCusp {φ : ℍ → ℂ}
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (c : ℝ) (hc : c ^ 2 ≤ 1) : ZeroDecay Real.pi (plusWeightCusp φ c) := by
  obtain ⟨C, y₀, hy₀, hC⟩ := hφ_cusp
  let M : ℝ := ‖-(c : ℂ) + I‖ ^ 11
  refine ⟨max 1 (max 0 C * M), by positivity, min 1 (1 / (2 * y₀)), by positivity, fun t ht ↦ ?_⟩
  have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
  have hty : t < 1 / (2 * y₀) := ht.2.trans_le (min_le_right _ _)
  let w : ℂ := -1 / ((-(c : ℂ) + I) * (t : ℂ))
  have hw_im_pos : 0 < w.im := neg_one_div_oblique_im_pos c ht.1
  have hw_im_ge : 1 / (2 * t) ≤ w.im := oblique_cusp_im_ge hc ht.1
  have hy_le : y₀ ≤ w.im := ((le_div_iff₀ (mul_pos zero_lt_two ht.1)).mpr
    (by linarith [(lt_div_iff₀ (mul_pos zero_lt_two hy₀)).mp hty])).trans hw_im_ge
  have hφ_le : ‖φ (ofComplex w)‖ ≤ max 0 C * Real.exp (-Real.pi / t) := by
    rw [ofComplex_apply_of_im_pos hw_im_pos]
    refine (hC ⟨w, hw_im_pos⟩ hy_le).trans (mul_le_mul (le_max_right 0 C) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (le_max_left 0 C))
    have hdiv : -2 * Real.pi * (1 / (2 * t)) = -Real.pi / t := by field_simp
    have hw' : 1 / (2 * t) ≤ (⟨w, hw_im_pos⟩ : ℍ).im := hw_im_ge
    nlinarith [Real.pi_pos, hw']
  have hpow_le : ‖((-(c : ℂ) + I) * (t : ℂ)) ^ 10 * (-(c : ℂ) + I)‖ ≤ M := by
    rw [Complex.norm_mul, norm_pow, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, mul_pow]; dsimp only [M]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ht.1.le ht1)) (norm_nonneg _)).trans_eq (by ring)
  dsimp only [plusWeightCusp]
  change ‖φ (ofComplex w) * ((-(c : ℂ) + I) * (t : ℂ)) ^ 10 * (-(c : ℂ) + I)‖ ≤ _
  rw [mul_assoc, Complex.norm_mul]
  exact ((mul_le_mul hφ_le hpow_le (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma plus_cusp_decay_two_pi {φ : ℍ → ℂ}
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im →
      ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) : CuspDecay (2 * Real.pi) φ := by
  obtain ⟨C, y₀, hy₀, hC⟩ := hφ_cusp
  exact ⟨C, y₀, hy₀, fun z hz ↦ by simpa [neg_mul] using hC z hz⟩

/-- **Holomorphic continuation of `viazovskaPlusProfile`**: if `φ` is holomorphic on `ℍ` with
`O(e^{-2π im z})` cusp decay at `i∞`, then `viazovskaPlusProfile φ` is complex-differentiable on
the connected open neighborhood `{r : ℂ | -2 < (r ^ 2).re}` of `ℝ`. -/
theorem differentiableOn_viazovskaPlusProfile {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im →
      ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) :
    DifferentiableOn ℂ (viazovskaPlusProfile φ) {r : ℂ | -2 < (r ^ 2).re} := by
  have hd_obl := fun (c : ℝ) (hc : c ^ 2 ≤ 1) ↦ (differentiable_oblique_integral c Real.pi_pos
    (continuousOn_plusWeightCusp hφ c) (cusp_decay_plusWeightCusp hφ_cusp c hc)).differentiableOn
    (s := {r : ℂ | -2 < (r ^ 2).re})
  have hd1 := hd_obl (-1) (by norm_num); have hd2 := hd_obl 1 (by norm_num)
  have hd3 := hd_obl 0 (by norm_num)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero,
    zero_add] at hd1 hd2 hd3
  have hd4 := differentiableOn_integral_imag_exp_sq_Ioi (a := 2) (continuousOn_imagRayWeight hφ)
    (by obtain ⟨C, y₀, hy₀, hC⟩ := cusp_decay_imagRayWeight (plus_cusp_decay_two_pi hφ_cusp)
        exact ⟨C, y₀, hy₀, fun t ht ↦ by simpa [neg_mul] using hC t ht⟩)
  exact ((hd1.add hd2).sub (hd3.const_mul 2)).add (hd4.const_mul 2)

private lemma plus_cusp_horoball_bound {φ : ℍ → ℂ}
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (c r : ℝ) :
    ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im →
      ‖φ (ofComplex (-1 / (u - (c : ℂ)))) * (u - (c : ℂ)) ^ 10 *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ M := by
  obtain ⟨C, y₀, _, hC⟩ := hφ_cusp
  refine ⟨max 1 y₀, by positivity, max 0 C, fun u hu hK ↦ ?_⟩
  let τ : ℂ := -1 / (u - (c : ℂ))
  have hτ_ge1 : 1 ≤ τ.im := (le_max_left 1 y₀).trans hK
  have hτ_pos : 0 < τ.im := zero_lt_one.trans_le hτ_ge1
  obtain ⟨hnorm_sub, hexp_u⟩ := horoball_norm_and_exp_le c r hu hτ_ge1
  have hφ_le : ‖φ (ofComplex τ)‖ ≤ max 0 C := by
    rw [ofComplex_apply_of_im_pos hτ_pos]
    exact ((hC ⟨τ, hτ_pos⟩ ((le_max_right 1 y₀).trans hK)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le)).trans
      (mul_le_of_le_one_right (le_max_left 0 C)
        (Real.exp_le_one_iff.mpr (by change -2 * Real.pi * τ.im ≤ 0; nlinarith [Real.pi_pos])))
  rw [Complex.norm_mul, Complex.norm_mul, norm_pow]
  exact (mul_le_mul (mul_le_mul hφ_le (pow_le_one₀ (norm_nonneg _) hnorm_sub)
    (by positivity) (by positivity)) hexp_u (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma quasimodular_poly_id {φ φ₁ φ₂ : ℍ → ℂ}
    (hquasimod : ∀ z : ℍ,
      (z : ℂ) ^ 8 * φ (ModularGroup.S • z) = φ z + φ₁ z / (z : ℂ) + φ₂ z / (z : ℂ) ^ 2)
    {w : ℂ} (hw : 0 < w.im) :
    φ (ofComplex (-1 / w)) * w ^ 10 =
      w ^ 2 * φ (ofComplex w) + w * φ₁ (ofComplex w) + φ₂ (ofComplex w) := by
  let zw : ℍ := ⟨w, hw⟩; have hw_ne : w ≠ 0 := zw.ne_zero
  have hS : ModularGroup.S • zw = ofComplex (-1 / w) := by
    have him : 0 < (-1 / w).im := by
      rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hw (Complex.normSq_pos.mpr hw_ne)
    rw [UpperHalfPlane.modular_S_smul, ofComplex_apply_of_im_pos him]
    ext; simp [zw, neg_div, inv_neg]
  have hq := hquasimod zw
  rw [hS, show (zw : ℂ) = w from rfl, show zw = ofComplex w from
    (ofComplex_apply_of_im_pos hw).symm] at hq
  calc
    φ (ofComplex (-1 / w)) * w ^ 10 = w ^ 2 * (w ^ 8 * φ (ofComplex (-1 / w))) := by ring
    _ = w ^ 2 * (φ (ofComplex w) + φ₁ (ofComplex w) / w + φ₂ (ofComplex w) / w ^ 2) := by rw [hq]
    _ = w ^ 2 * φ (ofComplex w) + w * φ₁ (ofComplex w) + φ₂ (ofComplex w) := by field_simp [hw_ne]

private lemma plus_strip_infty_bound {φ φ₁ φ₂ : ℍ → ℂ}
    (hquasimod : ∀ z : ℍ,
      (z : ℂ) ^ 8 * φ (ModularGroup.S • z) = φ z + φ₁ z / (z : ℂ) + φ₂ z / (z : ℂ) ^ 2)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (hφ₁_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₁ z‖ ≤ C * Real.exp (2 * Real.pi * z.im))
    (hφ₂_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₂ z‖ ≤ C * Real.exp (4 * Real.pi * z.im))
    (c : ℝ) {r : ℝ} (hr : 2 < r) :
    ∃ Y₀ K : ℝ, ∃ α > 0, ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| →
      ‖φ (ofComplex (-1 / (u - (c : ℂ)))) * (u - (c : ℂ)) ^ 10 *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ K * Real.exp (-α * u.im) := by
  obtain ⟨C₀, y₀, _, hC₀⟩ := hφ_cusp; obtain ⟨C₁, y₁, _, hC₁⟩ := hφ₁_cusp
  obtain ⟨C₂, y₂, _, hC₂⟩ := hφ₂_cusp
  let Y₀ : ℝ := max 1 (max y₀ (max y₁ y₂)); let α : ℝ := Real.pi * (r ^ 2 - 4) / 2
  have hα : 0 < α := div_pos (mul_pos Real.pi_pos (by nlinarith : 0 < r ^ 2 - 4)) zero_lt_two
  let S : ℝ := 2 * |c| + 1
  let K : ℝ := (max 0 C₀ * S ^ 2 + max 0 C₁ * S + max 0 C₂) *
    ((2 / min 1 α) ^ 2 * ((2 : ℕ).factorial * Real.exp α))
  refine ⟨Y₀, K, α, hα, fun u hu hre ↦ ?_⟩
  have hu1 : 1 ≤ u.im := (le_max_left 1 _).trans hu
  have hu_pos : 0 < u.im := zero_lt_one.trans_le hu1
  have hw_im : (u - (c : ℂ)).im = u.im := by simp
  have hw_pos : 0 < (u - (c : ℂ)).im := hw_im ▸ hu_pos
  rw [quasimodular_poly_id hquasimod hw_pos]
  have hw_norm : ‖u - (c : ℂ)‖ ≤ S * u.im := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (u - (c : ℂ))
    have h2 : |(u - (c : ℂ)).re| ≤ 2 * |c| := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith [abs_sub u.re c, hre]
    rw [hw_im, abs_of_pos hu_pos] at h1
    dsimp only [S]; linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2 * |c|) hu1]
  have hw_le1 : ‖u - (c : ℂ)‖ ≤ S * (1 + u.im) ^ 2 :=
    hw_norm.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by dsimp only [S]; positivity))
  have hw_le2 : ‖u - (c : ℂ)‖ ^ 2 ≤ S ^ 2 * (1 + u.im) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  let zw : ℍ := ⟨u - (c : ℂ), hw_pos⟩; have hzw_im : zw.im = u.im := hw_im
  have hu_zw : Y₀ ≤ zw.im := hzw_im.symm ▸ hu; rw [ofComplex_apply_of_im_pos hw_pos]
  have h0_le : ‖φ zw‖ ≤ max 0 C₀ * Real.exp (4 * Real.pi * u.im) := by
    have h := hC₀ zw ((le_max_left y₀ _).trans ((le_max_right 1 _).trans hu_zw)); rw [hzw_im] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        (le_max_left 0 C₀))
  have h1_le : ‖φ₁ zw‖ ≤ max 0 C₁ * Real.exp (4 * Real.pi * u.im) := by
    have h := hC₁ zw ((le_max_left y₁ y₂).trans ((le_max_right y₀ _).trans
      ((le_max_right 1 _).trans hu_zw))); rw [hzw_im] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₁) (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
        (le_max_left 0 C₁))
  have h2_le : ‖φ₂ zw‖ ≤ max 0 C₂ * Real.exp (4 * Real.pi * u.im) := by
    have h := hC₂ zw ((le_max_right y₁ y₂).trans ((le_max_right y₀ _).trans
      ((le_max_right 1 _).trans hu_zw))); rw [hzw_im] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₂) (Real.exp_pos _).le)
  have hsum_le : ‖(u - (c : ℂ)) ^ 2 * φ zw + (u - (c : ℂ)) * φ₁ zw + φ₂ zw‖ ≤
      (max 0 C₀ * S ^ 2 + max 0 C₁ * S + max 0 C₂) *
        ((1 + u.im) ^ 2 * Real.exp (4 * Real.pi * u.im)) := by
    refine ((norm_add_le ((u - (c : ℂ)) ^ 2 * φ zw + (u - (c : ℂ)) * φ₁ zw) (φ₂ zw)).trans
      (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [Complex.norm_mul, norm_pow, Complex.norm_mul]
    have ht0 := (mul_le_mul hw_le2 h0_le (norm_nonneg _) (by positivity)).trans_eq
      (by ring : _ = max 0 C₀ * S ^ 2 * ((1 + u.im) ^ 2 * Real.exp (4 * Real.pi * u.im)))
    have ht1 := (mul_le_mul hw_le1 h1_le (norm_nonneg _) (by positivity)).trans_eq
      (by ring : _ = max 0 C₁ * S * ((1 + u.im) ^ 2 * Real.exp (4 * Real.pi * u.im)))
    have ht2 : ‖φ₂ zw‖ ≤ max 0 C₂ * ((1 + u.im) ^ 2 * Real.exp (4 * Real.pi * u.im)) := by
      rw [← mul_assoc]
      exact h2_le.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (le_max_left 0 C₂) (by nlinarith)) (Real.exp_pos _).le)
    linarith
  have hpow_exp := one_add_pow_mul_exp_neg_le (mul_pos zero_lt_two hα) 2 hu_pos.le
  rw [show (2 * α) / 2 = α by ring] at hpow_exp
  rw [Complex.norm_mul, Complex.norm_exp, re_pi_I_sq_mul]
  calc
    ‖(u - (c : ℂ)) ^ 2 * φ zw + (u - (c : ℂ)) * φ₁ zw + φ₂ zw‖ *
        Real.exp (-Real.pi * r ^ 2 * u.im) ≤
      (max 0 C₀ * S ^ 2 + max 0 C₁ * S + max 0 C₂) *
        ((1 + u.im) ^ 2 * Real.exp (-(2 * α) * u.im)) :=
      (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; dsimp only [α]; ring)
    _ ≤ K * Real.exp (-α * u.im) := by
      dsimp only [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)

private lemma differentiableOn_plusKernel {φ : ℍ → ℂ} (hφ : MDiff φ) :
    DifferentiableOn ℂ (fun u : ℂ ↦ φ (ofComplex (-1 / u)) * u ^ 10) {u : ℂ | 0 < u.im} := by
  have hinv : DifferentiableOn ℂ (fun u : ℂ ↦ -1 / u) {u : ℂ | 0 < u.im} :=
    (differentiableOn_const (-1)).div differentiableOn_id fun u (hu : 0 < u.im) h ↦
      hu.ne (by rw [h, Complex.zero_im])
  have hmaps : MapsTo (fun u : ℂ ↦ -1 / u) {u : ℂ | 0 < u.im} {u : ℂ | 0 < u.im} :=
    fun u (hu : 0 < u.im) ↦ by
      have hne : u ≠ 0 := fun h ↦ hu.ne (by rw [h, Complex.zero_im])
      change 0 < (-1 / u).im
      rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hu (Complex.normSq_pos.mpr hne)
  exact ((UpperHalfPlane.mdifferentiable_iff.mp hφ).comp hinv hmaps).mul
    (differentiableOn_id.pow 10)

/-- Vertical-contour representation of `viazovskaPlusProfile φ r` for real `r > 2` under
weight-`-8` depth-`2` quasimodularity and `1`-periodicity. -/
theorem viazovskaPlusProfile_contour_of_two_lt {φ φ₁ φ₂ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_per : ∀ z : ℍ, φ (ModularGroup.T • z) = φ z)
    (hφ₁_per : ∀ z : ℍ, φ₁ (ModularGroup.T • z) = φ₁ z)
    (hφ₂_per : ∀ z : ℍ, φ₂ (ModularGroup.T • z) = φ₂ z)
    (hquasimod : ∀ z : ℍ,
      (z : ℂ) ^ 8 * φ (ModularGroup.S • z) = φ z + φ₁ z / (z : ℂ) + φ₂ z / (z : ℂ) ^ 2)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (hφ₁_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₁ z‖ ≤ C * Real.exp (2 * Real.pi * z.im))
    (hφ₂_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₂ z‖ ≤ C * Real.exp (4 * Real.pi * z.im))
    {r : ℝ} (hr : 2 < r) :
    viazovskaPlusProfile φ (r : ℂ) =
      -4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ), φ (ofComplex (-1 / (I * (t : ℂ)))) * (I * (t : ℂ)) ^ 10 *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) * I := by
  let G₀ : ℂ → ℂ := fun u ↦ φ (ofComplex (-1 / u)) * u ^ 10
  have hsplit := neg_four_sin_sq_vertical_split (G₀ := G₀) (differentiableOn_plusKernel hφ) r
    (fun c ↦ plus_cusp_horoball_bound hφ_cusp c r)
    (fun c ↦ plus_strip_infty_bound hquasimod hφ_cusp hφ₁_cusp hφ₂_cusp c hr)
  have himag : (∫ t in Set.Ioi (1 : ℝ),
        (G₀ (I * (t : ℂ) + 1) - 2 * G₀ (I * (t : ℂ)) + G₀ (I * (t : ℂ) - 1)) * I *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ)))) =
      2 * ∫ t in Set.Ioi (1 : ℝ), imagRayWeight φ t *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hu : 0 < (I * (t : ℂ)).im := by simpa using zero_lt_one.trans ht
    dsimp only [G₀, imagRayWeight]
    rw [quasimodular_poly_id hquasimod (by simpa using hu),
      quasimodular_poly_id hquasimod hu, quasimodular_poly_id hquasimod (by simpa using hu),
      show I * (t : ℂ) - 1 = I * (t : ℂ) + ((-1 : ℤ) : ℂ) by push_cast; ring,
      show I * (t : ℂ) + 1 = I * (t : ℂ) + ((1 : ℤ) : ℂ) by push_cast; ring,
      periodic_comp_ofComplex_int hφ_per _ 1, periodic_comp_ofComplex_int hφ₁_per _ 1,
      periodic_comp_ofComplex_int hφ₂_per _ 1, periodic_comp_ofComplex_int hφ_per _ (-1),
      periodic_comp_ofComplex_int hφ₁_per _ (-1), periodic_comp_ofComplex_int hφ₂_per _ (-1)]
    push_cast; ring
  dsimp only [G₀] at hsplit himag
  rw [hsplit, himag, viazovskaPlusProfile]
  simp only [plusWeightCusp, Complex.ofReal_neg, Complex.ofReal_one, neg_neg,
    Complex.ofReal_zero, neg_zero, zero_add]

/-- **Laplace representation of `viazovskaPlusProfile`** for real `r > 2`:
`a(r) = 4 i sin²(π r² / 2) ∫₀^∞ φ(i / t) t¹⁰ e^{-π r² t} dt`. -/
theorem viazovskaPlusProfile_of_two_lt {φ φ₁ φ₂ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_per : ∀ z : ℍ, φ (ModularGroup.T • z) = φ z)
    (hφ₁_per : ∀ z : ℍ, φ₁ (ModularGroup.T • z) = φ₁ z)
    (hφ₂_per : ∀ z : ℍ, φ₂ (ModularGroup.T • z) = φ₂ z)
    (hquasimod : ∀ z : ℍ,
      (z : ℂ) ^ 8 * φ (ModularGroup.S • z) = φ z + φ₁ z / (z : ℂ) + φ₂ z / (z : ℂ) ^ 2)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (hφ₁_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₁ z‖ ≤ C * Real.exp (2 * Real.pi * z.im))
    (hφ₂_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ₂ z‖ ≤ C * Real.exp (4 * Real.pi * z.im))
    {r : ℝ} (hr : 2 < r) :
    viazovskaPlusProfile φ (r : ℂ) =
      4 * I * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ),
          φ (ofComplex (I / (t : ℂ))) * (t : ℂ) ^ 10 * (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
  rw [viazovskaPlusProfile_contour_of_two_lt hφ hφ_per hφ₁_per hφ₂_per hquasimod
    hφ_cusp hφ₁_cusp hφ₂_cusp hr]
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), φ (ofComplex (-1 / (I * (t : ℂ)))) * (I * (t : ℂ)) ^ 10 *
      cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) * I) =
    -I * ∫ t in Set.Ioi (0 : ℝ),
      φ (ofComplex (I / (t : ℂ))) * (t : ℂ) ^ 10 * (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -1 / (I * (t : ℂ)) = I / (t : ℂ) by
      rw [div_mul_eq_div_div, neg_div, one_div, inv_I, neg_neg], mul_pow, I_pow_ten,
      cexp_pi_I_sq_mul_I]; ring
  rw [hint_eq]; ring

/-- Radial Schwartz function `x ↦ viazovskaPlusProfile φ ‖x‖` on `EuclideanSpace ℝ (Fin 24)`. -/
noncomputable def viazovskaPlusSchwartz {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) :
    𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzObliqueIntegral (-1) (plusWeightCusp φ (-1)) Real.pi_pos
      (continuousOn_plusWeightCusp hφ (-1))
      (cusp_decay_plusWeightCusp hφ_cusp (-1) (by norm_num)) +
    schwartzObliqueIntegral 1 (plusWeightCusp φ 1) Real.pi_pos (continuousOn_plusWeightCusp hφ 1)
      (cusp_decay_plusWeightCusp hφ_cusp 1 (by norm_num)) -
    (2 : ℂ) • schwartzObliqueIntegral 0 (plusWeightCusp φ 0) Real.pi_pos
      (continuousOn_plusWeightCusp hφ 0) (cusp_decay_plusWeightCusp hφ_cusp 0 (by norm_num)) +
    (2 : ℂ) • schwartzImagRayIntegral φ (mul_pos zero_lt_two Real.pi_pos) hφ
      (plus_cusp_decay_two_pi hφ_cusp)

/-- Pointwise evaluation of `viazovskaPlusSchwartz`. -/
@[simp] theorem viazovskaPlusSchwartz_apply {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (x : EuclideanSpace ℝ (Fin 24)) :
    viazovskaPlusSchwartz hφ hφ_cusp x = viazovskaPlusProfile φ (‖x‖ : ℂ) := by
  simp only [viazovskaPlusSchwartz, add_apply, sub_apply, smul_apply, smul_eq_mul,
    schwartzObliqueIntegral_apply, schwartzImagRayIntegral_apply, viazovskaPlusProfile,
    imagRayWeight, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero,
    zero_add]

/-- Unfolding characterization of `viazovskaPlusSchwartz` via coercion to functions. -/
theorem viazovskaPlusSchwartz_def {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) :
    ((viazovskaPlusSchwartz hφ hφ_cusp : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) :
      EuclideanSpace ℝ (Fin 24) → ℂ) = fun x ↦ viazovskaPlusProfile φ (‖x‖ : ℂ) := by
  ext x; exact viazovskaPlusSchwartz_apply hφ hφ_cusp x

private lemma fourier_plusSchwartz_cusp_swap {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_per : ∀ z : ℍ, φ (ModularGroup.T • z) = φ z)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (c : ℝ) (hc : c ^ 2 = 1) (hk : ∃ k : ℤ, (c : ℂ) = (k : ℂ)) (hc1 : c ^ 2 ≤ 1)
    (hnc1 : (-c) ^ 2 ≤ 1) (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzObliqueIntegral c (plusWeightCusp φ c) Real.pi_pos
        (continuousOn_plusWeightCusp hφ c) (cusp_decay_plusWeightCusp hφ_cusp c hc1)) y =
      schwartzObliqueIntegral (-c) (plusWeightCusp φ (-c)) Real.pi_pos
        (continuousOn_plusWeightCusp hφ (-c)) (cusp_decay_plusWeightCusp hφ_cusp (-c) hnc1) y := by
  obtain ⟨k, hkc⟩ := hk; have hcC : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  have hsub_diff : DifferentiableOn ℂ (fun u : ℂ ↦ u - (-(c : ℂ))) {u : ℂ | 0 < u.im} :=
    (by fun_prop : Differentiable ℂ _).differentiableOn
  have hH₀ : DifferentiableOn ℂ
      (fun u : ℂ ↦ φ (ofComplex (-1 / (u - (-(c : ℂ))))) * (u - (-(c : ℂ))) ^ 10)
      {u : ℂ | 0 < u.im} :=
    (differentiableOn_plusKernel hφ).comp hsub_diff fun u (hu : 0 < u.im) ↦ by
      change 0 < (u - (-(c : ℂ))).im; simpa using hu
  simpa only [one_mul] using fourier_schwartzObliqueIntegral_moebius hc 1 Real.pi_pos
    (continuousOn_plusWeightCusp hφ c) (cusp_decay_plusWeightCusp hφ_cusp c hc1) Real.pi_pos
    (continuousOn_plusWeightCusp hφ (-c)) (cusp_decay_plusWeightCusp hφ_cusp (-c) hnc1) hH₀
    (fun r ↦ by simpa only [Complex.ofReal_neg] using plus_cusp_horoball_bound hφ_cusp (-c) r)
    (fun t ht ↦ by
      let z : ℂ := (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)
      have hz_im : 0 < z.im := by dsimp only [z]; simpa using ht.1
      have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hz_im; exact hz_im.ne rfl
      have hzc : z - (c : ℂ) = (-(c : ℂ) + I) * (t : ℂ) := by dsimp only [z]; ring
      have hzc_im : 0 < (z - (c : ℂ)).im := by rw [hzc]; simpa using ht.1
      have hzc_ne : z - (c : ℂ) ≠ 0 := fun h ↦ by
        rw [h, Complex.zero_im] at hzc_im; exact hzc_im.ne rfl
      have hsq2 : ((c : ℂ) * z - 1) ^ 2 = (z - (c : ℂ)) ^ 2 := by
        linear_combination (z ^ 2 - 1) * hcC
      have hcz_ne : (c : ℂ) * z - 1 ≠ 0 := fun h ↦
        pow_ne_zero 2 hzc_ne (hsq2 ▸ by rw [h]; ring)
      have hsub_u : -1 / z - (-(c : ℂ)) = ((c : ℂ) * z - 1) / z := by field_simp [hz_ne]; ring
      have halg_arg : -1 / (z - (c : ℂ)) = -1 / ((-1 / z) - (-(c : ℂ))) + (k : ℂ) := by
        have h1 : -1 * z / ((c : ℂ) * z - 1) + (c : ℂ) * ((c : ℂ) * z - 1) / ((c : ℂ) * z - 1) =
            -(c : ℂ) / ((c : ℂ) * z - 1) := by rw [← add_div]; congr 1; linear_combination z * hcC
        rw [mul_div_cancel_right₀ (c : ℂ) hcz_ne] at h1
        rw [← hkc, hsub_u, div_div_eq_mul_div, h1, div_eq_div_iff hzc_ne hcz_ne]
        linear_combination -hcC
      have hφ_eq : φ (ofComplex (-1 / ((-(c : ℂ) + I) * (t : ℂ)))) =
          φ (ofComplex (-1 / ((-1 / z) - (-(c : ℂ))))) := by
        rw [← hzc, halg_arg, periodic_comp_ofComplex_int hφ_per _ k]
      have hpow10 : ((-1 / z - (-(c : ℂ))) ^ 10) * ((-(c : ℂ) + I) / z ^ 2) =
          ((-(c : ℂ) + I) * (t : ℂ)) ^ 10 * (-(c : ℂ) + I) * z ^ (-12 : ℤ) := by
        rw [hsub_u, div_pow, show ((c : ℂ) * z - 1) ^ 10 = (z - (c : ℂ)) ^ 10 by
          rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, pow_mul, hsq2], hzc,
          show z ^ (-12 : ℤ) = (z ^ 12)⁻¹ by
            rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] ]
        field_simp [hz_ne]
      dsimp only [plusWeightCusp]
      change φ (ofComplex (-1 / ((-(c : ℂ) + I) * (t : ℂ)))) *
          ((-(c : ℂ) + I) * (t : ℂ)) ^ 10 * (-(c : ℂ) + I) * z ^ (-12 : ℤ) =
        φ (ofComplex (-1 / (-1 / z - -(c : ℂ)))) * (-1 / z - -(c : ℂ)) ^ 10 *
          ((-(c : ℂ) + I) / z ^ 2)
      rw [hφ_eq]; linear_combination -φ (ofComplex (-1 / (-1 / z - -(c : ℂ)))) * hpow10)
    (fun t _ ↦ by
      dsimp only [plusWeightCusp]
      simp only [Complex.ofReal_neg, neg_neg, add_sub_cancel_left, one_mul]) y

/-- **Viazovska `+1` radial eigenfunction theorem in dimension 24**: if `φ : ℍ → ℂ` is
`1`-periodic, holomorphic on `ℍ`, and satisfies `‖φ z‖ = O(e^{-2π im z})` as `im z → ∞`, then
`viazovskaPlusSchwartz hφ hφ_cusp` is a `+1` eigenfunction of the 24-dimensional Fourier
transform. -/
theorem fourier_viazovskaPlusSchwartz {φ : ℍ → ℂ} (hφ : MDiff φ)
    (hφ_per : ∀ z : ℍ, φ (ModularGroup.T • z) = φ z)
    (hφ_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖φ z‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) :
    𝓕 (viazovskaPlusSchwartz hφ hφ_cusp) = viazovskaPlusSchwartz hφ hφ_cusp := by
  ext y
  have hrel : ∀ t : ℝ, 0 < t →
      plusWeightCusp φ 0 t = -(t : ℂ) ^ 10 * (φ (ofComplex (I * (t : ℂ)⁻¹)) * I) := by
    intro t _; dsimp only [plusWeightCusp]
    simp only [Complex.ofReal_zero, neg_zero, zero_add]
    rw [show -1 / (I * (t : ℂ)) = I * (t : ℂ)⁻¹ by
      rw [neg_div, one_div, mul_inv, inv_I, neg_mul, neg_neg], mul_pow, I_pow_ten]; ring
  have hs1 := fourier_plusSchwartz_cusp_swap hφ hφ_per hφ_cusp (-1) (by norm_num)
    ⟨-1, by push_cast; rfl⟩ (by norm_num) (by norm_num) y
  have hs2 := fourier_plusSchwartz_cusp_swap hφ hφ_per hφ_cusp 1 (by norm_num)
    ⟨1, by push_cast; rfl⟩ (by norm_num) (by norm_num) y
  simp only [neg_neg] at hs1
  have hs0 := fourier_schwartzObliqueIntegral_zero Real.pi_pos (continuousOn_plusWeightCusp hφ 0)
    (cusp_decay_plusWeightCusp hφ_cusp 0 (by norm_num)) (mul_pos zero_lt_two Real.pi_pos) hφ
    (plus_cusp_decay_two_pi hφ_cusp) hrel y
  have hsinf := fourier_schwartzImagRayIntegral Real.pi_pos (continuousOn_plusWeightCusp hφ 0)
    (cusp_decay_plusWeightCusp hφ_cusp 0 (by norm_num)) (mul_pos zero_lt_two Real.pi_pos) hφ
    (plus_cusp_decay_two_pi hφ_cusp) hrel y
  simp only [viazovskaPlusSchwartz, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  simp only [SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), hs1, hs2, hs0, hsinf]; ring

/-! ### 4. General Viazovska `-1` radial eigenfunction in dimension 24 -/

private noncomputable def minusWeightOblique (f : ℍ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  f (ofComplex ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) * (-(c : ℂ) + I)

/-- Analytic continuation of the Viazovska `-1` radial eigenfunction profile `b(r)` defined by the
four-piece upper-half-plane contour transform of `(ψI, ψS, ψT)`. -/
noncomputable def viazovskaMinusProfile (ψI ψS ψT : ℍ → ℂ) (r : ℂ) : ℂ :=
  (∫ t in Set.Ioo (0 : ℝ) 1, minusWeightOblique ψT (-1) t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (-1 + (1 + I) * (t : ℂ)))) +
    (∫ t in Set.Ioo (0 : ℝ) 1, minusWeightOblique ψT 1 t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (1 + (-1 + I) * (t : ℂ)))) -
    2 * (∫ t in Set.Ioo (0 : ℝ) 1, minusWeightOblique ψI 0 t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) -
    2 * (∫ t in Set.Ioi (1 : ℝ), imagRayWeight ψS t *
      cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ))))

/-- Explicit four-contour integral formula for `viazovskaMinusProfile`. -/
theorem viazovskaMinusProfile_def (ψI ψS ψT : ℍ → ℂ) (r : ℂ) :
    viazovskaMinusProfile ψI ψS ψT r =
      (∫ t in Set.Ioo (0 : ℝ) 1,
        ψT (ofComplex (-1 + (1 + I) * (t : ℂ))) * (1 + I) *
          cexp ((Real.pi : ℂ) * I * r ^ 2 * (-1 + (1 + I) * (t : ℂ)))) +
      (∫ t in Set.Ioo (0 : ℝ) 1,
        ψT (ofComplex (1 + (-1 + I) * (t : ℂ))) * (-1 + I) *
          cexp ((Real.pi : ℂ) * I * r ^ 2 * (1 + (-1 + I) * (t : ℂ)))) -
      2 * (∫ t in Set.Ioo (0 : ℝ) 1,
        ψI (ofComplex (I * (t : ℂ))) * I * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) -
      2 * (∫ t in Set.Ioi (1 : ℝ),
        ψS (ofComplex (I * (t : ℂ))) * I * cexp ((Real.pi : ℂ) * I * r ^ 2 * (I * (t : ℂ)))) := by
  simp only [viazovskaMinusProfile, minusWeightOblique, imagRayWeight, Complex.ofReal_neg,
    Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero, zero_add]

/-- Evenness of `viazovskaMinusProfile ψI ψS ψT`. -/
theorem viazovskaMinusProfile_neg (ψI ψS ψT : ℍ → ℂ) (r : ℂ) :
    viazovskaMinusProfile ψI ψS ψT (-r) = viazovskaMinusProfile ψI ψS ψT r := by
  simp only [viazovskaMinusProfile, neg_sq]

private lemma psiS_slash_S {ψI ψS : ℍ → ℂ}
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z) (z : ℍ) :
    (z : ℂ) ^ 10 * ψS (ModularGroup.S • z) = ψI z := by
  have hSS : ModularGroup.S • (ModularGroup.S • z) = z := by
    ext; rw [modular_S_smul_coe, modular_S_smul_coe, inv_neg, neg_neg, inv_inv]
  have hw := hIS (ModularGroup.S • z)
  rw [hSS, modular_S_smul_coe, neg_pow, show (-1 : ℂ) ^ 10 = ((-1 : ℂ) ^ 2) ^ 5 by ring,
    neg_one_sq, one_pow, one_mul, inv_pow] at hw
  rw [← hw, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 10 z.ne_zero), one_mul]

private lemma psiT_slash_S {ψI ψS ψT : ℍ → ℂ}
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z) (z : ℍ) :
    (z : ℂ) ^ 10 * ψT (ModularGroup.S • z) = -ψT z := by
  linear_combination (z : ℂ) ^ 10 * hsum (ModularGroup.S • z) + hIS z - psiS_slash_S hIS z + hsum z

private lemma psiT_eq_psiI_sub {ψI ψT : ℍ → ℂ}
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    {c : ℝ} (hc : c ^ 2 = 1) {u : ℂ} (hu : 0 < u.im) :
    ψT (ofComplex u) = ψI (ofComplex (u - (c : ℂ))) := by
  rcases sq_eq_one_iff.mp hc with rfl | rfl
  · have hu1 : 0 < (u - 1).im := by simpa using hu
    have hTz : ModularGroup.T • (⟨u - 1, hu1⟩ : ℍ) = ⟨u, hu⟩ := by
      ext; rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
    rw [ofComplex_apply_of_im_pos hu, Complex.ofReal_one, ofComplex_apply_of_im_pos hu1, ← hTz]
    exact hTI ⟨u - 1, hu1⟩
  · have hu1 : 0 < (u - ((-1 : ℝ) : ℂ)).im := by simpa using hu
    have hTz : ModularGroup.T • (⟨u, hu⟩ : ℍ) = ⟨u - ((-1 : ℝ) : ℂ), hu1⟩ := by
      ext; rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
    rw [ofComplex_apply_of_im_pos hu, ofComplex_apply_of_im_pos hu1, ← hTz]
    exact (hIT ⟨u, hu⟩).symm

private lemma mdiff_psiT_and_psiS {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z) : MDiff ψT ∧ MDiff ψS := by
  have hId := UpperHalfPlane.mdifferentiable_iff.mp hψI
  have hTd : DifferentiableOn ℂ (ψT ∘ ofComplex) {u : ℂ | 0 < u.im} :=
    (hId.comp ((by fun_prop : Differentiable ℂ fun u : ℂ ↦ u - ((-1 : ℝ) : ℂ)).differentiableOn
      (s := {u : ℂ | 0 < u.im})) fun u (hu : 0 < u.im) ↦ by
        change 0 < (u - ((-1 : ℝ) : ℂ)).im; simpa using hu).congr
      fun u hu ↦ psiT_eq_psiI_sub hIT hTI (by norm_num : (-1 : ℝ) ^ 2 = 1) hu
  have hSd : DifferentiableOn ℂ (ψS ∘ ofComplex) {u : ℂ | 0 < u.im} :=
    (hId.sub hTd).congr fun u (hu : 0 < u.im) ↦ by
      simp only [Function.comp_apply, Pi.sub_apply, ofComplex_apply_of_im_pos hu]
      linear_combination hsum ⟨u, hu⟩
  exact ⟨UpperHalfPlane.mdifferentiable_iff.mpr hTd, UpperHalfPlane.mdifferentiable_iff.mpr hSd⟩

private lemma psiI_bound_of_im_inv {ψI ψS : ℍ → ℂ}
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    ∃ C > 0, ∃ y₀ > 0, ∀ w : ℂ, 0 < w.im → y₀ ≤ (-1 / w).im →
      ‖ψI (ofComplex w)‖ ≤ C * ‖w‖ ^ 10 * Real.exp (-Real.pi * (-1 / w).im) := by
  obtain ⟨C, y₀, hy₀, hC⟩ := hS_cusp
  refine ⟨max 1 C, by positivity, y₀, hy₀, fun w hw hwy ↦ ?_⟩
  let zw : ℍ := ⟨w, hw⟩
  have hSw_im : (ModularGroup.S • zw).im = (-1 / w).im := by
    change ((ModularGroup.S • zw : ℍ) : ℂ).im = _; rw [modular_S_smul_coe]; simp [zw, neg_div]
  rw [ofComplex_apply_of_im_pos hw, ← psiS_slash_S hIS zw, Complex.norm_mul, norm_pow]
  have hS_le := hC (ModularGroup.S • zw) (hSw_im.symm ▸ hwy); rw [hSw_im] at hS_le
  exact (mul_le_mul_of_nonneg_left
    (hS_le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le))
    (by positivity)).trans_eq (by ring)

private lemma continuousOn_minusWeightOblique {f : ℍ → ℂ} (hf : MDiff f) (c : ℝ) :
    ContinuousOn (minusWeightOblique f c) (Set.Ioi (0 : ℝ)) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn.comp
    ((by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).continuousOn
      (s := Set.Ioi (0 : ℝ))) fun t (ht : 0 < t) ↦ by
        change 0 < ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)).im; simpa using ht).mul continuousOn_const

private lemma cusp_decay_minusWeight_psiT {ψI ψS ψT : ℍ → ℂ}
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (c : ℝ) (hc : c ^ 2 = 1) : ZeroDecay (Real.pi / 2) (minusWeightOblique ψT c) := by
  obtain ⟨C, hC_pos, y₀, hy₀, hI_bd⟩ := psiI_bound_of_im_inv hIS hS_cusp
  let M : ℝ := ‖-(c : ℂ) + I‖ ^ 11
  refine ⟨max 1 (C * M), by positivity, min 1 (1 / (2 * y₀)), by positivity, fun t ht ↦ ?_⟩
  have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
  have h1 := (lt_div_iff₀ (mul_pos zero_lt_two hy₀)).mp (ht.2.trans_le (min_le_right _ _))
  let u : ℂ := (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)
  have hu_im : 0 < u.im := by dsimp only [u]; simpa using ht.1
  have huc : u - (c : ℂ) = (-(c : ℂ) + I) * (t : ℂ) := by dsimp only [u]; ring
  have him_ge : 1 / (2 * t) ≤ (-1 / (u - (c : ℂ))).im := huc ▸ oblique_cusp_im_ge hc.le ht.1
  have hbd := hI_bd (u - (c : ℂ)) (by rw [huc]; simpa using ht.1)
    (((le_div_iff₀ (mul_pos zero_lt_two ht.1)).mpr (by linarith)).trans him_ge)
  rw [← psiT_eq_psiI_sub hIT hTI hc hu_im, huc] at hbd
  have hexp_le : Real.exp (-Real.pi * (-1 / ((-(c : ℂ) + I) * (t : ℂ))).im) ≤
      Real.exp (-(Real.pi / 2) / t) := Real.exp_le_exp.mpr (by
    have hdiv : -Real.pi * (1 / (2 * t)) = -(Real.pi / 2) / t := by ring
    have him' : 1 / (2 * t) ≤ (-1 / ((-(c : ℂ) + I) * (t : ℂ))).im := huc ▸ him_ge
    nlinarith [Real.pi_pos, him'])
  have hpow : ‖(-(c : ℂ) + I) * (t : ℂ)‖ ^ 10 * ‖-(c : ℂ) + I‖ ≤ M := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ht.1.le ht1)) (norm_nonneg _)).trans_eq (by dsimp only [M]; ring)
  dsimp only [minusWeightOblique]; change ‖ψT (ofComplex u) * (-(c : ℂ) + I)‖ ≤ _
  rw [Complex.norm_mul]
  exact ((mul_le_mul_of_nonneg_right
    (hbd.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) (norm_nonneg _)).trans_eq
    (by ring)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_pos.le)
      (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

private lemma cusp_decay_minusWeight_psiI {ψI ψS : ℍ → ℂ}
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    ZeroDecay Real.pi (minusWeightOblique ψI 0) := by
  obtain ⟨C, hC_pos, y₀, hy₀, hI_bd⟩ := psiI_bound_of_im_inv hIS hS_cusp
  refine ⟨C, hC_pos, min 1 (1 / y₀), by positivity, fun t ht ↦ ?_⟩
  have h1 : t * y₀ < 1 := (lt_div_iff₀ hy₀).mp (ht.2.trans_le (min_le_right _ _))
  have him_inv : (-1 / (I * (t : ℂ))).im = 1 / t := by
    rw [div_mul_eq_div_div, neg_div, one_div, inv_I, neg_neg, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_re, zero_add,
      one_div]
  have hbd := hI_bd (I * (t : ℂ)) (by simpa using ht.1)
    (by rw [him_inv]; exact (le_div_iff₀ ht.1).mpr (by linarith))
  rw [him_inv, show -Real.pi * (1 / t) = -Real.pi / t by ring, Complex.norm_mul, norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at hbd
  dsimp only [minusWeightOblique]
  simp only [Complex.ofReal_zero, neg_zero, zero_add, Complex.norm_mul, norm_I, mul_one]
  exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_pos.le
    (pow_le_one₀ ht.1.le (ht.2.le.trans (min_le_left _ _)))) (Real.exp_pos _).le)

/-- **Holomorphic continuation of `viazovskaMinusProfile`**: under the modular `S, T` relations and
`O(e^{-π im z})` cusp decay of `ψS`, `viazovskaMinusProfile ψI ψS ψT` is complex-differentiable on
the connected open neighborhood `{r : ℂ | -1 < (r ^ 2).re}` of `ℝ`. -/
theorem differentiableOn_viazovskaMinusProfile {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    DifferentiableOn ℂ (viazovskaMinusProfile ψI ψS ψT) {r : ℂ | -1 < (r ^ 2).re} := by
  obtain ⟨hψT, hψS⟩ := mdiff_psiT_and_psiS hψI hIT hTI hsum
  have hdT := fun (c : ℝ) (hc : c ^ 2 = 1) ↦ (differentiable_oblique_integral c
    (half_pos Real.pi_pos) (continuousOn_minusWeightOblique hψT c)
    (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp c hc)).differentiableOn
    (s := {r : ℂ | -1 < (r ^ 2).re})
  have hd1 := hdT (-1) (by norm_num); have hd2 := hdT 1 (by norm_num)
  have hd3 := (differentiable_oblique_integral 0 Real.pi_pos
    (continuousOn_minusWeightOblique hψI 0)
    (cusp_decay_minusWeight_psiI hIS hS_cusp)).differentiableOn (s := {r : ℂ | -1 < (r ^ 2).re})
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero,
    zero_add] at hd1 hd2 hd3
  have hd4 := differentiableOn_integral_imag_exp_sq_Ioi (a := 1) (continuousOn_imagRayWeight hψS)
    (by obtain ⟨C, y₀, hy₀, hC⟩ := cusp_decay_imagRayWeight hS_cusp
        exact ⟨C, y₀, hy₀, fun t ht ↦ by simpa [neg_one_mul] using hC t ht⟩)
  exact ((hd1.add hd2).sub (hd3.const_mul 2)).sub (hd4.const_mul 2)

private lemma minus_cusp_horoball_bound {ψI ψS : ℍ → ℂ}
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (c r : ℝ) :
    ∃ K > 0, ∃ M : ℝ, ∀ u : ℂ, 0 < u.im → K ≤ (-1 / (u - (c : ℂ))).im →
      ‖ψI (ofComplex (u - (c : ℂ))) * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ M := by
  obtain ⟨C, hC_pos, y₀, _, hI_bd⟩ := psiI_bound_of_im_inv hIS hS_cusp
  refine ⟨max 1 y₀, by positivity, C, fun u hu hK ↦ ?_⟩
  let τ : ℂ := -1 / (u - (c : ℂ))
  have hτ_ge1 : 1 ≤ τ.im := (le_max_left 1 y₀).trans hK
  have hτ_pos : 0 < τ.im := zero_lt_one.trans_le hτ_ge1
  obtain ⟨hnorm_sub, hexp_u⟩ := horoball_norm_and_exp_le c r hu hτ_ge1
  have hI_le : ‖ψI (ofComplex (u - (c : ℂ)))‖ ≤ C :=
    (hI_bd (u - (c : ℂ)) (by simpa using hu) ((le_max_right 1 y₀).trans hK)).trans
      ((mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by change -Real.pi * τ.im ≤ 0; nlinarith [Real.pi_pos]))).trans
        (mul_le_of_le_one_right hC_pos.le (pow_le_one₀ (norm_nonneg _) hnorm_sub)))
  rw [Complex.norm_mul]
  exact (mul_le_mul hI_le hexp_u (norm_nonneg _) hC_pos.le).trans_eq (mul_one C)

/-- Vertical-contour representation of `viazovskaMinusProfile ψI ψS ψT r` for real `r > 2`. -/
theorem viazovskaMinusProfile_contour_of_two_lt {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (hI_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψI z‖ ≤ C * Real.exp (4 * Real.pi * z.im))
    {r : ℝ} (hr : 2 < r) :
    viazovskaMinusProfile ψI ψS ψT (r : ℂ) =
      -4 * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ), ψI (ofComplex (I * (t : ℂ))) *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) * I := by
  obtain ⟨CI, yI, _, hCI⟩ := hI_cusp
  let α : ℝ := Real.pi * (r ^ 2 - 4); have hα : 0 < α := mul_pos Real.pi_pos (by nlinarith)
  have hstrip : ∀ c : ℝ, ∃ Y₀ K : ℝ, ∃ α' > 0, ∀ u : ℂ, Y₀ ≤ u.im → |u.re| ≤ |c| →
      ‖ψI (ofComplex (u - (c : ℂ))) *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ K * Real.exp (-α' * u.im) := fun c ↦ by
    refine ⟨max 1 yI, max 0 CI, α, hα, fun u hu _ ↦ ?_⟩
    have hw_pos : 0 < (u - (c : ℂ)).im := by
      simpa using zero_lt_one.trans_le ((le_max_left 1 yI).trans hu)
    have hzw_im : (⟨u - (c : ℂ), hw_pos⟩ : ℍ).im = u.im := by change (u - (c : ℂ)).im = u.im; simp
    rw [Complex.norm_mul, ofComplex_apply_of_im_pos hw_pos, Complex.norm_exp, re_pi_I_sq_mul]
    have h1 := hCI ⟨u - (c : ℂ), hw_pos⟩ (hzw_im.symm ▸ (le_max_right 1 yI).trans hu)
    rw [hzw_im] at h1
    exact (mul_le_mul_of_nonneg_right
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_right 0 CI) (Real.exp_pos _).le))
      (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [α]; ring)
  have hsplit := neg_four_sin_sq_vertical_split (G₀ := fun u ↦ ψI (ofComplex u))
    (UpperHalfPlane.mdifferentiable_iff.mp hψI) r
    (fun c ↦ minus_cusp_horoball_bound hIS hS_cusp c r) hstrip
  have hobl : ∀ (c : ℝ), c ^ 2 = 1 →
      (∫ t in Set.Ioo (0 : ℝ) 1, ψI (ofComplex ((-(c : ℂ) + I) * (t : ℂ))) * (-(c : ℂ) + I) *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)))) =
      ∫ t in Set.Ioo (0 : ℝ) 1, minusWeightOblique ψT c t *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * ((c : ℂ) + (-(c : ℂ) + I) * (t : ℂ))) :=
    fun c hc ↦ setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      dsimp only [minusWeightOblique]
      rw [psiT_eq_psiI_sub hIT hTI hc (by simpa using ht.1), add_sub_cancel_left]
  have hobl1 := hobl (-1) (by norm_num); have hobl2 := hobl 1 (by norm_num)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg] at hobl1 hobl2
  have himag : (∫ t in Set.Ioi (1 : ℝ),
        (ψI (ofComplex (I * (t : ℂ) + 1)) - 2 * ψI (ofComplex (I * (t : ℂ))) +
          ψI (ofComplex (I * (t : ℂ) - 1))) * I *
          cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ)))) =
      -(2 * ∫ t in Set.Ioi (1 : ℝ), imagRayWeight ψS t *
        cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ)))) := by
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hu : 0 < (I * (t : ℂ)).im := by simpa using zero_lt_one.trans ht
    have hp1 := psiT_eq_psiI_sub hIT hTI (by norm_num : (-1 : ℝ) ^ 2 = 1) hu
    have hm1 := psiT_eq_psiI_sub hIT hTI (by norm_num : (1 : ℝ) ^ 2 = 1) hu
    simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] at hp1 hm1
    dsimp only [imagRayWeight]; rw [← hp1, ← hm1, ofComplex_apply_of_im_pos hu]
    linear_combination 2 * I * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) *
      hsum ⟨I * (t : ℂ), hu⟩
  rw [hsplit, hobl1, hobl2, himag, viazovskaMinusProfile]
  simp only [minusWeightOblique, Complex.ofReal_zero, neg_zero, zero_add]; ring

/-- **Laplace representation of `viazovskaMinusProfile`** for real `r > 2`:
`b(r) = -4 i sin²(π r² / 2) ∫₀^∞ ψI(i t) e^{-π r² t} dt`. -/
theorem viazovskaMinusProfile_of_two_lt {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (hI_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψI z‖ ≤ C * Real.exp (4 * Real.pi * z.im))
    {r : ℝ} (hr : 2 < r) :
    viazovskaMinusProfile ψI ψS ψT (r : ℂ) =
      -4 * I * (Real.sin (Real.pi * r ^ 2 / 2) : ℂ) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ),
          ψI (ofComplex (I * (t : ℂ))) * (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
  rw [viazovskaMinusProfile_contour_of_two_lt hψI hIT hTI hIS hsum hS_cusp hI_cusp hr]
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), ψI (ofComplex (I * (t : ℂ))) *
      cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * (I * (t : ℂ))) * I) =
    I * ∫ t in Set.Ioi (0 : ℝ),
      ψI (ofComplex (I * (t : ℂ))) * (Real.exp (-Real.pi * r ^ 2 * t) : ℂ) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [cexp_pi_I_sq_mul_I]; ring
  rw [hint_eq]; ring

/-- Radial Schwartz function `x ↦ viazovskaMinusProfile ψI ψS ψT ‖x‖` on
`EuclideanSpace ℝ (Fin 24)`. -/
noncomputable def viazovskaMinusSchwartz {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    𝓢(EuclideanSpace ℝ (Fin 24), ℂ) :=
  schwartzObliqueIntegral (-1) (minusWeightOblique ψT (-1)) (half_pos Real.pi_pos)
      (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 (-1))
      (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp (-1) (by norm_num)) +
    schwartzObliqueIntegral 1 (minusWeightOblique ψT 1) (half_pos Real.pi_pos)
      (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 1)
      (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp 1 (by norm_num)) -
    (2 : ℂ) • schwartzObliqueIntegral 0 (minusWeightOblique ψI 0) Real.pi_pos
      (continuousOn_minusWeightOblique hψI 0) (cusp_decay_minusWeight_psiI hIS hS_cusp) -
    (2 : ℂ) • schwartzImagRayIntegral ψS Real.pi_pos (mdiff_psiT_and_psiS hψI hIT hTI hsum).2
      hS_cusp

/-- Pointwise evaluation of `viazovskaMinusSchwartz`. -/
@[simp] theorem viazovskaMinusSchwartz_apply {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (x : EuclideanSpace ℝ (Fin 24)) :
    viazovskaMinusSchwartz hψI hIT hTI hIS hsum hS_cusp x =
      viazovskaMinusProfile ψI ψS ψT (‖x‖ : ℂ) := by
  simp only [viazovskaMinusSchwartz, add_apply, sub_apply, smul_apply, smul_eq_mul,
    schwartzObliqueIntegral_apply, schwartzImagRayIntegral_apply, viazovskaMinusProfile,
    imagRayWeight, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, Complex.ofReal_zero, neg_zero,
    zero_add]

/-- Unfolding characterization of `viazovskaMinusSchwartz` via coercion to functions. -/
theorem viazovskaMinusSchwartz_def {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    ((viazovskaMinusSchwartz hψI hIT hTI hIS hsum hS_cusp :
      𝓢(EuclideanSpace ℝ (Fin 24), ℂ)) : EuclideanSpace ℝ (Fin 24) → ℂ) =
      fun x ↦ viazovskaMinusProfile ψI ψS ψT (‖x‖ : ℂ) := by
  ext x; exact viazovskaMinusSchwartz_apply hψI hIT hTI hIS hsum hS_cusp x

private lemma fourier_minusSchwartz_cusp_swap {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im))
    (c : ℝ) (hc : c ^ 2 = 1) (hnc : (-c) ^ 2 = 1) (y : EuclideanSpace ℝ (Fin 24)) :
    𝓕 (schwartzObliqueIntegral c (minusWeightOblique ψT c) (half_pos Real.pi_pos)
        (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 c)
        (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp c hc)) y =
      -schwartzObliqueIntegral (-c) (minusWeightOblique ψT (-c)) (half_pos Real.pi_pos)
        (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 (-c))
        (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp (-c) hnc) y := by
  have hTd := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_psiT_and_psiS hψI hIT hTI hsum).1
  simpa only [neg_one_mul] using fourier_schwartzObliqueIntegral_moebius hc (-1)
    (half_pos Real.pi_pos)
    (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 c)
    (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp c hc) (half_pos Real.pi_pos)
    (continuousOn_minusWeightOblique (mdiff_psiT_and_psiS hψI hIT hTI hsum).1 (-c))
    (cusp_decay_minusWeight_psiT hIT hTI hIS hS_cusp (-c) hnc) hTd.neg
    (fun r ↦ by
      obtain ⟨K, hK, M, hM⟩ := minus_cusp_horoball_bound hIS hS_cusp (-c) r
      refine ⟨K, hK, M, fun u hu hKu ↦ ?_⟩
      have hT_eq := psiT_eq_psiI_sub hIT hTI hnc hu
      change ‖-ψT (ofComplex u) * cexp ((Real.pi : ℂ) * I * (r : ℂ) ^ 2 * u)‖ ≤ M
      rw [neg_mul, norm_neg, hT_eq]
      simpa only [Complex.ofReal_neg] using hM u hu (by simpa only [Complex.ofReal_neg] using hKu))
    (fun t ht ↦ by
      let z : ℂ := (c : ℂ) + (-(c : ℂ) + I) * (t : ℂ)
      have hz_im : 0 < z.im := by dsimp only [z]; simpa using ht.1
      have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hz_im; exact hz_im.ne rfl
      have hu_im : 0 < (-1 / z).im := by
        rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos hz_im (Complex.normSq_pos.mpr hz_ne)
      have hSz : ModularGroup.S • (⟨-1 / z, hu_im⟩ : ℍ) = ⟨z, hz_im⟩ := by
        ext; rw [modular_S_smul_coe]; change -(-1 / z)⁻¹ = z; field_simp [hz_ne]
      have hT_S := psiT_slash_S hIS hsum ⟨-1 / z, hu_im⟩; rw [hSz] at hT_S
      change (-1 / z) ^ 10 * ψT ⟨z, hz_im⟩ = -ψT ⟨-1 / z, hu_im⟩ at hT_S
      rw [div_pow, show (-1 : ℂ) ^ 10 = ((-1 : ℂ) ^ 2) ^ 5 by ring, neg_one_sq, one_pow,
        one_div] at hT_S
      have hψT_z : ψT (ofComplex z) = -(z ^ 10 * ψT (ofComplex (-1 / z))) := by
        rw [ofComplex_apply_of_im_pos hz_im, ofComplex_apply_of_im_pos hu_im, ← mul_neg, ← hT_S,
          ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 10 hz_ne), one_mul]
      have hz12 : z ^ (-12 : ℤ) = (z ^ 12)⁻¹ := by
        rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      dsimp only [minusWeightOblique]
      change ψT (ofComplex z) * (-(c : ℂ) + I) * z ^ (-12 : ℤ) =
        -ψT (ofComplex (-1 / z)) * ((-(c : ℂ) + I) / z ^ 2)
      rw [hψT_z, hz12]; field_simp [hz_ne])
    (fun _ _ ↦ by
      dsimp only [minusWeightOblique]
      change -ψT (ofComplex (-(c : ℂ) + ((c : ℂ) + I) * _)) * ((c : ℂ) + I) = _
      simp only [Complex.ofReal_neg, neg_neg]; ring) y

/-- **Viazovska `-1` radial eigenfunction theorem in dimension 24**: under the modular `S, T`
relations and `O(e^{-π im z})` cusp decay of `ψS`, `viazovskaMinusSchwartz` is a `-1`
eigenfunction of the 24-dimensional Fourier transform. -/
theorem fourier_viazovskaMinusSchwartz {ψI ψS ψT : ℍ → ℂ} (hψI : MDiff ψI)
    (hIT : ∀ z : ℍ, ψI (ModularGroup.T • z) = ψT z) (hTI : ∀ z : ℍ, ψT (ModularGroup.T • z) = ψI z)
    (hIS : ∀ z : ℍ, (z : ℂ) ^ 10 * ψI (ModularGroup.S • z) = ψS z)
    (hsum : ∀ z : ℍ, ψS z + ψT z = ψI z)
    (hS_cusp : ∃ C y₀, 0 < y₀ ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖ψS z‖ ≤ C * Real.exp (-Real.pi * z.im)) :
    𝓕 (viazovskaMinusSchwartz hψI hIT hTI hIS hsum hS_cusp) =
      -viazovskaMinusSchwartz hψI hIT hTI hIS hsum hS_cusp := by
  ext y
  have hrel : ∀ t : ℝ, 0 < t →
      minusWeightOblique ψI 0 t = -(t : ℂ) ^ 10 * (ψS (ofComplex (I * (t : ℂ)⁻¹)) * I) :=
    fun t ht ↦ by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hu_pos : 0 < (I * (t : ℂ)⁻¹).im := by
        rw [← Complex.ofReal_inv]; simpa using inv_pos.mpr ht
      have ht_im : 0 < (I * (t : ℂ)).im := by simpa using ht
      have hS_rel := hIS ⟨I * (t : ℂ)⁻¹, hu_pos⟩
      rw [show ModularGroup.S • (⟨I * (t : ℂ)⁻¹, hu_pos⟩ : ℍ) = ⟨I * (t : ℂ), ht_im⟩ by
        ext; rw [modular_S_smul_coe]; change -(I * (t : ℂ)⁻¹)⁻¹ = I * (t : ℂ)
        rw [mul_inv, inv_inv, inv_I, neg_mul, neg_neg] ] at hS_rel
      change (I * (t : ℂ)⁻¹) ^ 10 * ψI ⟨I * (t : ℂ), ht_im⟩ = ψS ⟨I * (t : ℂ)⁻¹, hu_pos⟩ at hS_rel
      rw [mul_pow, I_pow_ten, inv_pow] at hS_rel; dsimp only [minusWeightOblique]
      simp only [Complex.ofReal_zero, neg_zero, zero_add]
      rw [ofComplex_apply_of_im_pos ht_im, ofComplex_apply_of_im_pos hu_pos, ← hS_rel]
      field_simp [ht_ne]
  have hs1 := fourier_minusSchwartz_cusp_swap hψI hIT hTI hIS hsum hS_cusp (-1) (by norm_num)
    (by norm_num) y
  have hs2 := fourier_minusSchwartz_cusp_swap hψI hIT hTI hIS hsum hS_cusp 1 (by norm_num)
    (by norm_num) y
  simp only [neg_neg] at hs1
  have hsI := fourier_schwartzObliqueIntegral_zero Real.pi_pos
    (continuousOn_minusWeightOblique hψI 0) (cusp_decay_minusWeight_psiI hIS hS_cusp) Real.pi_pos
    (mdiff_psiT_and_psiS hψI hIT hTI hsum).2 hS_cusp hrel y
  have hsS := fourier_schwartzImagRayIntegral Real.pi_pos (continuousOn_minusWeightOblique hψI 0)
    (cusp_decay_minusWeight_psiI hIS hS_cusp) Real.pi_pos
    (mdiff_psiT_and_psiS hψI hIT hTI hsum).2 hS_cusp hrel y
  simp only [viazovskaMinusSchwartz, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  simp only [SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), hs1, hs2, hsI, hsS]; ring

/-- Concrete `+1` radial Fourier eigenfunction identity for the standard 24D Gaussian at `i`. -/
theorem fourier_upperHalfGaussian24_I :
    𝓕 (upperHalfGaussian24 ⟨I, by simp⟩) = upperHalfGaussian24 ⟨I, by simp⟩ := by
  ext y; rw [fourier_upperHalfGaussian24_eq_modular_S,
    show ModularGroup.S • (⟨I, by simp⟩ : ℍ) = ⟨I, by simp⟩ by
      ext; rw [modular_S_smul_coe]; change -I⁻¹ = I; rw [inv_I, neg_neg] ]
  change (I : ℂ) ^ (-12 : ℤ) * _ = _; rw [I_zpow_neg_twelve, one_mul]

/-- Non-vanishing witness for `+1` Schwartz eigenfunctions of the 24-dimensional Fourier
transform. -/
theorem exists_radial_plus_eigenfunction24_ne_zero :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin 24), ℂ), f ≠ 0 ∧ 𝓕 f = f :=
  ⟨_, upperHalfGaussian24_ne_zero ⟨I, by simp⟩, fourier_upperHalfGaussian24_I⟩

end EuclideanGeometry
