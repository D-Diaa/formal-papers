module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BallCapDecoupling

import PaperLib.Analysis.NonlinearKineticDecoupling.MultilinearKakeya
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polynomial Spatial Weights and Continuous Weighted $L^q$ Averages

This module introduces scale-invariant polynomial spatial weights
$W_{r, E}(z) = r^{-d} (1 + \|z\| / r)^{-E}$ and continuous weighted $L^q$ averages
$A_{q, r, E}(g)(x) = (\int W_{r, E}(y - x) |g(y)|^q \, dy)^{1/q}$ in `ℝ≥0∞`, together with:
- Exact scale invariance, Peetre's inequality, and self-convolution `W_{r, E} * W_{r, E} ≲ W_{r, E}`
- Exact global Tonelli identity, Hölder monotonicity, log-convexity (`θ`-interpolation), and
  Minkowski's inequality for `finsetL2Norm` of weighted averages.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section PolyWeight

/-- Scale-invariant polynomial spatial weight $W_{r, E}(z) = r^{-d} (1 + \|z\| / r)^{-E}$ on
$\mathbb{R}^d$. -/
noncomputable def polyWeight {d : ℕ} (r E : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r ^ (-(d : ℝ)) * (1 + ‖z‖ / r) ^ (-E)

@[simp]
lemma polyWeight_apply {d : ℕ} (r E : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyWeight r E z = r ^ (-(d : ℝ)) * (1 + ‖z‖ / r) ^ (-E) :=
  rfl

lemma polyWeight_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 < polyWeight r E z := by
  unfold polyWeight
  positivity

lemma polyWeight_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ polyWeight r E z :=
  (polyWeight_pos hr E z).le

lemma polyWeight_neg {d : ℕ} (r E : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyWeight r E (-z) = polyWeight r E z := by
  simp [polyWeight]

lemma continuous_polyWeight {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ) :
    Continuous (polyWeight (d := d) r E) := by
  unfold polyWeight
  refine continuous_const.mul ?_
  exact Continuous.rpow_const (continuous_const.add (continuous_norm.div_const r))
    fun z ↦ Or.inl (by positivity)

lemma polyWeight_scale {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyWeight r E z = r ^ (-(d : ℝ)) * polyWeight 1 E (r⁻¹ • z) := by
  simp only [polyWeight, Real.one_rpow, one_mul, div_one, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hr, inv_mul_eq_div]

lemma one_add_norm_add_div_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x y : EuclideanSpace ℝ (Fin d)) :
    1 + ‖x + y‖ / r ≤ (1 + ‖x‖ / r) * (1 + ‖y‖ / r) := by
  have htri : ‖x + y‖ / r ≤ ‖x‖ / r + ‖y‖ / r := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le x y) hr.le
  have hprod : 0 ≤ (‖x‖ / r) * (‖y‖ / r) := by positivity
  nlinarith

/-- Peetre's inequality for `polyWeight`. -/
lemma polyWeight_peetre {d : ℕ} {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (x y : EuclideanSpace ℝ (Fin d)) :
    polyWeight r E x ≤ (1 + ‖x - y‖ / r) ^ E * polyWeight r E y := by
  unfold polyWeight
  have h1 : 1 + ‖y‖ / r ≤ (1 + ‖x‖ / r) * (1 + ‖x - y‖ / r) := by
    have := one_add_norm_add_div_le hr x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this
  have h2 : (1 + ‖y‖ / r) ^ E ≤ (1 + ‖x‖ / r) ^ E * (1 + ‖x - y‖ / r) ^ E := by
    calc (1 + ‖y‖ / r) ^ E
        ≤ ((1 + ‖x‖ / r) * (1 + ‖x - y‖ / r)) ^ E :=
          Real.rpow_le_rpow (by positivity) h1 hE
      _ = (1 + ‖x‖ / r) ^ E * (1 + ‖x - y‖ / r) ^ E :=
          Real.mul_rpow (by positivity) (by positivity)
  have h3 : (1 + ‖x‖ / r) ^ (-E) ≤ (1 + ‖x - y‖ / r) ^ E * (1 + ‖y‖ / r) ^ (-E) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact h2
  calc r ^ (-(d : ℝ)) * (1 + ‖x‖ / r) ^ (-E)
      ≤ r ^ (-(d : ℝ)) * ((1 + ‖x - y‖ / r) ^ E * (1 + ‖y‖ / r) ^ (-E)) := by gcongr
    _ = (1 + ‖x - y‖ / r) ^ E * (r ^ (-(d : ℝ)) * (1 + ‖y‖ / r) ^ (-E)) := by ring

lemma polyWeight_scale_le {d : ℕ} {r₁ r₂ E : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hE : 0 ≤ E)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyWeight r₁ E z ≤ (r₂ / r₁) ^ (d : ℝ) * polyWeight r₂ E z := by
  have hr₂ : 0 < r₂ := hr₁.trans_le h12
  unfold polyWeight
  have hdiv : ‖z‖ / r₂ ≤ ‖z‖ / r₁ := div_le_div_of_nonneg_left (norm_nonneg z) hr₁ h12
  have hpow : (1 + ‖z‖ / r₁) ^ (-E) ≤ (1 + ‖z‖ / r₂) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hfac : r₁ ^ (-(d : ℝ)) = (r₂ / r₁) ^ (d : ℝ) * r₂ ^ (-(d : ℝ)) := by
    rw [Real.div_rpow hr₂.le hr₁.le, Real.rpow_neg hr₁.le, Real.rpow_neg hr₂.le]
    field_simp [show r₁ ^ (d : ℝ) ≠ 0 by positivity, show r₂ ^ (d : ℝ) ≠ 0 by positivity]
  calc r₁ ^ (-(d : ℝ)) * (1 + ‖z‖ / r₁) ^ (-E)
      = (r₂ / r₁) ^ (d : ℝ) * r₂ ^ (-(d : ℝ)) * (1 + ‖z‖ / r₁) ^ (-E) := by rw [hfac]
    _ = (r₂ / r₁) ^ (d : ℝ) * (r₂ ^ (-(d : ℝ)) * (1 + ‖z‖ / r₁) ^ (-E)) := by ring
    _ ≤ (r₂ / r₁) ^ (d : ℝ) * (r₂ ^ (-(d : ℝ)) * (1 + ‖z‖ / r₂) ^ (-E)) := by gcongr

lemma polyWeight_exp_le {d : ℕ} {r E₁ E₂ : ℝ} (hr : 0 < r) (hE : E₁ ≤ E₂)
    (z : EuclideanSpace ℝ (Fin d)) :
    polyWeight r E₂ z ≤ polyWeight r E₁ z := by
  unfold polyWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg (norm_nonneg z) hr.le])
    (by linarith)

/-- Total mass of the unit-scale polynomial weight `polyWeight 1 E` on $\mathbb{R}^d$. -/
noncomputable def polyWeightMass (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight 1 E z)

@[simp]
lemma polyWeightMass_def (d : ℕ) (E : ℝ) :
    polyWeightMass d E =
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight 1 E z) :=
  rfl

lemma polyWeightMass_pos (d : ℕ) (E : ℝ) : 0 < polyWeightMass d E := by
  unfold polyWeightMass
  have hball_pos : (0 : ℝ≥0∞) < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  let c : ℝ := 2 ^ (-max E 0)
  have hc_pos : 0 < c := by positivity
  have hle : ENNReal.ofReal c * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight 1 E z) := by
    calc ENNReal.ofReal c * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        = ∫⁻ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ENNReal.ofReal c := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
            ENNReal.ofReal (polyWeight 1 E z) := by
          refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          simp only [polyWeight, Real.one_rpow, one_mul, div_one, c]
          calc (2 : ℝ) ^ (-max E 0)
              ≤ (1 + ‖z‖) ^ (-max E 0) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
                  (by linarith [le_max_right E 0])
            _ ≤ (1 + ‖z‖) ^ (-E) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z])
                  (by linarith [le_max_left E 0])
      _ ≤ ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight 1 E z) :=
          setLIntegral_le_lintegral _ _
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hball_pos.ne') hle

lemma polyWeightMass_ne_top {d : ℕ} {E : ℝ} (hE : (d : ℝ) < E) :
    polyWeightMass d E ≠ (∞ : ℝ≥0∞) := by
  unfold polyWeightMass
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < E := by
    simpa [finrank_euclideanSpace_fin] using hE
  have hint := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume) hfin
  have heq : (∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight 1 E z)) =
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖(1 + ‖z‖) ^ (-E)‖ₑ := by
    refine lintegral_congr fun z ↦ ?_
    simp only [polyWeight, Real.one_rpow, one_mul, div_one]
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  rw [heq]
  exact hint.2.ne

/-- Exact scale invariance of the integral of `polyWeight r E`. -/
lemma lintegral_polyWeight {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E z) = polyWeightMass d E := by
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (polyWeight r E z)) =
      fun z ↦ ENNReal.ofReal (r ^ (-(d : ℝ))) * ENNReal.ofReal (polyWeight 1 E (r⁻¹ • z)) := by
    ext z
    rw [polyWeight_scale hr E z, ENNReal.ofReal_mul (by positivity)]
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (polyWeight 1 E (r⁻¹ • z)) :=
    ((continuous_polyWeight zero_lt_one E).comp
      (continuous_const_smul r⁻¹)).measurable.ennreal_ofReal
  rw [hrew, lintegral_const_mul _ hmeas]
  have hdil := lintegral_comp_smul_pos (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (inv_pos.mpr hr) (fun z ↦ ENNReal.ofReal (polyWeight 1 E z))
  rw [finrank_euclideanSpace_fin, inv_pow] at hdil
  rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  exact hdil.symm

lemma lintegral_polyWeight_sub_right {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (y - x)) =
      polyWeightMass d E := by
  rw [lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (polyWeight r E z)) x,
    lintegral_polyWeight hr E]

lemma lintegral_polyWeight_sub_left {d : ℕ} {r : ℝ} (hr : 0 < r) (E : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (polyWeight r E (y - x)) =
      polyWeightMass d E := by
  have hneg : ∀ x, polyWeight r E (y - x) = polyWeight r E (x - y) := fun x ↦ by
    rw [← polyWeight_neg, neg_sub]
  simp_rw [hneg]
  exact lintegral_polyWeight_sub_right hr E y

/-- Self-convolution inequality for `polyWeight` without weight-exponent loss. -/
lemma lintegral_polyWeight_mul_polyWeight {d : ℕ} {r E : ℝ} (hr : 0 < r) (hE : 0 ≤ E)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (polyWeight r E (x - z)) * ENNReal.ofReal (polyWeight r E (z - y)) ≤
      ENNReal.ofReal (2 ^ (E + 1)) * polyWeightMass d E *
        ENNReal.ofReal (polyWeight r E (x - y)) := by
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (polyWeight r E (x - z)) * ENNReal.ofReal (polyWeight r E (z - y)) ≤
        ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (polyWeight r E (x - y)) *
          (ENNReal.ofReal (polyWeight r E (z - y)) + ENNReal.ofReal (polyWeight r E (x - z))) := by
    intro z
    rw [← ENNReal.ofReal_mul (polyWeight_nonneg hr E _),
      ← ENNReal.ofReal_add (polyWeight_nonneg hr E _) (polyWeight_nonneg hr E _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (polyWeight_nonneg hr E _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    by_cases hcase : ‖x - y‖ / 2 ≤ ‖x - z‖
    · have h1 : 1 + ‖x - y‖ / r ≤ 2 * (1 + ‖x - z‖ / r) := by
        have : ‖x - y‖ / r ≤ 2 * (‖x - z‖ / r) := by
          rw [mul_div_assoc']; exact (div_le_div_iff_of_pos_right hr).mpr (by linarith)
        linarith
      have h2 : polyWeight r E (x - z) ≤ 2 ^ E * polyWeight r E (x - y) := by
        unfold polyWeight
        have hp : (1 + ‖x - z‖ / r) ^ (-E) ≤ 2 ^ E * (1 + ‖x - y‖ / r) ^ (-E) := by
          have ha : (1 + ‖x - y‖ / r) ^ E ≤ 2 ^ E * (1 + ‖x - z‖ / r) ^ E := by
            calc (1 + ‖x - y‖ / r) ^ E
                ≤ (2 * (1 + ‖x - z‖ / r)) ^ E := Real.rpow_le_rpow (by positivity) h1 hE
              _ = 2 ^ E * (1 + ‖x - z‖ / r) ^ E := Real.mul_rpow (by norm_num) (by positivity)
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_eq_one_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact ha
        calc r ^ (-(d : ℝ)) * (1 + ‖x - z‖ / r) ^ (-E)
            ≤ r ^ (-(d : ℝ)) * (2 ^ E * (1 + ‖x - y‖ / r) ^ (-E)) := by gcongr
          _ = 2 ^ E * (r ^ (-(d : ℝ)) * (1 + ‖x - y‖ / r) ^ (-E)) := by ring
      calc polyWeight r E (x - z) * polyWeight r E (z - y)
          ≤ (2 ^ E * polyWeight r E (x - y)) * polyWeight r E (z - y) :=
            mul_le_mul_of_nonneg_right h2 (polyWeight_nonneg hr E (z - y))
        _ ≤ (2 ^ E * polyWeight r E (x - y)) *
              (polyWeight r E (z - y) + polyWeight r E (x - z)) :=
            mul_le_mul_of_nonneg_left (by linarith [polyWeight_nonneg hr E (x - z)])
              (mul_nonneg (by positivity) (polyWeight_nonneg hr E (x - y)))
    · have hcase2 : ‖x - y‖ / 2 ≤ ‖z - y‖ := by linarith
      have h1 : 1 + ‖x - y‖ / r ≤ 2 * (1 + ‖z - y‖ / r) := by
        have : ‖x - y‖ / r ≤ 2 * (‖z - y‖ / r) := by
          rw [mul_div_assoc']; exact (div_le_div_iff_of_pos_right hr).mpr (by linarith)
        linarith
      have h2 : polyWeight r E (z - y) ≤ 2 ^ E * polyWeight r E (x - y) := by
        unfold polyWeight
        have hp : (1 + ‖z - y‖ / r) ^ (-E) ≤ 2 ^ E * (1 + ‖x - y‖ / r) ^ (-E) := by
          have ha : (1 + ‖x - y‖ / r) ^ E ≤ 2 ^ E * (1 + ‖z - y‖ / r) ^ E := by
            calc (1 + ‖x - y‖ / r) ^ E
                ≤ (2 * (1 + ‖z - y‖ / r)) ^ E := Real.rpow_le_rpow (by positivity) h1 hE
              _ = 2 ^ E * (1 + ‖z - y‖ / r) ^ E := Real.mul_rpow (by norm_num) (by positivity)
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            inv_eq_one_div, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact ha
        calc r ^ (-(d : ℝ)) * (1 + ‖z - y‖ / r) ^ (-E)
            ≤ r ^ (-(d : ℝ)) * (2 ^ E * (1 + ‖x - y‖ / r) ^ (-E)) := by gcongr
          _ = 2 ^ E * (r ^ (-(d : ℝ)) * (1 + ‖x - y‖ / r) ^ (-E)) := by ring
      calc polyWeight r E (x - z) * polyWeight r E (z - y)
          ≤ polyWeight r E (x - z) * (2 ^ E * polyWeight r E (x - y)) :=
            mul_le_mul_of_nonneg_left h2 (polyWeight_nonneg hr E (x - z))
        _ = (2 ^ E * polyWeight r E (x - y)) * polyWeight r E (x - z) := by ring
        _ ≤ (2 ^ E * polyWeight r E (x - y)) *
              (polyWeight r E (z - y) + polyWeight r E (x - z)) :=
            mul_le_mul_of_nonneg_left (by linarith [polyWeight_nonneg hr E (z - y)])
              (mul_nonneg (by positivity) (polyWeight_nonneg hr E (x - y)))
  have hmeas1 : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (polyWeight r E (z - y)) :=
    ((continuous_polyWeight hr E).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hmeas2 : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (polyWeight r E (x - z)) :=
    ((continuous_polyWeight hr E).comp
      (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (polyWeight r E (x - z)) * ENNReal.ofReal (polyWeight r E (z - y))
      ≤ ∫⁻ z, ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (polyWeight r E (x - y)) *
          (ENNReal.ofReal (polyWeight r E (z - y)) + ENNReal.ofReal (polyWeight r E (x - z))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (polyWeight r E (x - y)) *
          ∫⁻ z, (ENNReal.ofReal (polyWeight r E (z - y)) +
            ENNReal.ofReal (polyWeight r E (x - z))) :=
        lintegral_const_mul _ (hmeas1.add hmeas2)
    _ = ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (polyWeight r E (x - y)) *
          (polyWeightMass d E + polyWeightMass d E) := by
        rw [lintegral_add_left hmeas1, lintegral_polyWeight_sub_right hr E y,
          lintegral_polyWeight_sub_left hr E x]
    _ = ENNReal.ofReal (2 ^ (E + 1)) * polyWeightMass d E *
          ENNReal.ofReal (polyWeight r E (x - y)) := by
        have h2 : polyWeightMass d E + polyWeightMass d E =
            ENNReal.ofReal 2 * polyWeightMass d E := by
          rw [ENNReal.ofReal_ofNat, two_mul]
        rw [h2, Real.rpow_add two_pos, Real.rpow_one, ENNReal.ofReal_mul (by positivity)]
        ring

end PolyWeight

section WeightedAvgLp

/-- Continuous polynomial-weighted $L^q$ average at spatial scale `r` and decay exponent `E`:
$A_{q, r, E}(g)(x) = \bigl(\int_{\mathbb{R}^d} W_{r, E}(y - x)\, |g(y)|^q\, dy\bigr)^{1/q}$. -/
noncomputable def weightedAvgLp {d : ℕ} (q r E : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q)

@[simp]
lemma weightedAvgLp_apply {d : ℕ} (q r E : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E g x =
      (∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q) :=
  rfl

lemma measurable_weightedAvgLp {d : ℕ} {q r E : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Measurable g) :
    Measurable (weightedAvgLp q r E g) := by
  unfold weightedAvgLp
  have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (polyWeight r E (p.2 - p.1)) * ‖g p.2‖ₑ ^ q := by
    refine (((continuous_polyWeight hr E).comp (continuous_snd.sub continuous_fst)
      ).measurable.ennreal_ofReal).mul ?_
    exact (hg.comp measurable_snd).eNorm.pow_const q
  exact (hjoint.lintegral_prod_right').pow_const (1 / q)

lemma weightedAvgLp_rpow_eq {d : ℕ} {q : ℝ} (hq : 0 < q) (r E : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E g x ^ q =
      ∫⁻ y, ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q := by
  unfold weightedAvgLp
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Exact global Tonelli identity for `weightedAvgLp`. -/
lemma lintegral_weightedAvgLp_rpow {d : ℕ} {q r E : ℝ} (hq : 0 < q) (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, weightedAvgLp q r E g x ^ q =
      polyWeightMass d E * eLpNorm g (ENNReal.ofReal q) volume ^ q := by
  simp_rw [weightedAvgLp_rpow_eq hq]
  have hjoint : AEMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q) (volume.prod volume) := by
    have hw : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (polyWeight r E (p.2 - p.1)) :=
      ((continuous_polyWeight hr E).comp (continuous_snd.sub continuous_fst)
        ).measurable.ennreal_ofReal
    have hg' : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖g p.2‖ₑ ^ q) (volume.prod volume) :=
      ((hg.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const q)
    exact hw.aemeasurable.mul hg'
  rw [lintegral_lintegral_swap hjoint]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ x, ENNReal.ofReal (polyWeight r E (y - x)) * ‖g y‖ₑ ^ q =
        polyWeightMass d E * ‖g y‖ₑ ^ q := fun y ↦ by
    have hmy : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (polyWeight r E (y - x)) :=
      ((continuous_polyWeight hr E).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hmy, lintegral_polyWeight_sub_left hr E y]
  simp_rw [hinner]
  rw [lintegral_const_mul'' _ (hg.eNorm.pow_const q)]
  congr 1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

lemma lintegral_weightedAvgLp_rpow_inv {d : ℕ} {q r E : ℝ} (hq : 0 < q) (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x, weightedAvgLp q r E g x ^ q) ^ (1 / q) =
      polyWeightMass d E ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) volume := by
  rw [lintegral_weightedAvgLp_rpow hq hr hg, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

lemma weightedAvgLp_mono {d : ℕ} {q : ℝ} (hq : 0 < q) (r E : ℝ)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ} (h : ∀ y, ‖g₁ y‖ₑ ≤ ‖g₂ y‖ₑ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E g₁ x ≤ weightedAvgLp q r E g₂ x := by
  unfold weightedAvgLp
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (by positivity)
  gcongr
  exact h y

lemma weightedAvgLp_scale_le {d : ℕ} {q r₁ r₂ E : ℝ} (hq : 0 < q) (hr₁ : 0 < r₁)
    (h12 : r₁ ≤ r₂) (hE : 0 ≤ E) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r₁ E g x ≤
      ENNReal.ofReal ((r₂ / r₁) ^ ((d : ℝ) / q)) * weightedAvgLp q r₂ E g x := by
  unfold weightedAvgLp
  have hhr₂ : 0 < r₂ := hr₁.trans_le h12
  have hle : ∫⁻ y, ENNReal.ofReal (polyWeight r₁ E (y - x)) * ‖g y‖ₑ ^ q ≤
      ENNReal.ofReal ((r₂ / r₁) ^ (d : ℝ)) *
        ∫⁻ y, ENNReal.ofReal (polyWeight r₂ E (y - x)) * ‖g y‖ₑ ^ q := by
    rw [← lintegral_const_mul']
    · refine lintegral_mono fun y ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact polyWeight_scale_le hr₁ h12 hE (y - x)
    · exact ENNReal.ofReal_ne_top
  calc (∫⁻ y, ENNReal.ofReal (polyWeight r₁ E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q)
      ≤ (ENNReal.ofReal ((r₂ / r₁) ^ (d : ℝ)) *
          ∫⁻ y, ENNReal.ofReal (polyWeight r₂ E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hle (by positivity)
    _ = ENNReal.ofReal ((r₂ / r₁) ^ (d : ℝ)) ^ (1 / q) *
          (∫⁻ y, ENNReal.ofReal (polyWeight r₂ E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal ((r₂ / r₁) ^ ((d : ℝ) / q)) *
          (∫⁻ y, ENNReal.ofReal (polyWeight r₂ E (y - x)) * ‖g y‖ₑ ^ q) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div]

lemma weightedAvgLp_exp_le {d : ℕ} {q r E₁ E₂ : ℝ} (hq : 0 < q) (hr : 0 < r) (hE : E₁ ≤ E₂)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E₂ g x ≤ weightedAvgLp q r E₁ g x := by
  unfold weightedAvgLp
  refine ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (by positivity)
  gcongr
  exact polyWeight_exp_le hr hE (y - x)

/-- Pointwise Hölder monotonicity of `weightedAvgLp` in the integrability exponent `q`. -/
lemma weightedAvgLp_le_of_le {d : ℕ} {q₁ q₂ r E : ℝ} (hq₁ : 0 < q₁) (h12 : q₁ ≤ q₂)
    (hr : 0 < r) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q₁ r E g x ≤
      polyWeightMass d E ^ (1 / q₁ - 1 / q₂) * weightedAvgLp q₂ r E g x := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  have hq₂ : 0 < q₂ := hq₁.trans hlt
  let p' : ℝ := q₂ / q₁
  let r' : ℝ := q₂ / (q₂ - q₁)
  have hp' : 1 < p' := (one_lt_div hq₁).mpr hlt
  have hconj : p'.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨hp', ?_⟩
    dsimp only [p', r']
    field_simp [hq₂.ne', hq₁.ne', (sub_pos.mpr hlt).ne']
    ring
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (polyWeight r E (y - x))
  have hw_meas : Measurable w :=
    ((continuous_polyWeight hr E).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hsplit : ∀ y, w y * ‖g y‖ₑ ^ q₁ =
      (w y * ‖g y‖ₑ ^ q₂) ^ (1 / p') * w y ^ (1 / r') := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_right_comm,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      ← ENNReal.rpow_mul]
    have h1 : 1 / p' + 1 / r' = 1 := by
      simpa only [one_div] using hconj.inv_add_inv_eq_one
    have h2 : q₂ * (1 / p') = q₁ := by
      dsimp only [p']; field_simp [hq₁.ne', hq₂.ne']
    rw [h1, ENNReal.rpow_one, h2]
  have hfa : AEMeasurable (fun y ↦ (w y * ‖g y‖ₑ ^ q₂) ^ (1 / p')) volume :=
    (hw_meas.aemeasurable.mul (hg.pow_const q₂)).pow_const (1 / p')
  have hfb : AEMeasurable (fun y ↦ w y ^ (1 / r')) volume :=
    (hw_meas.pow_const (1 / r')).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hfa hfb
  have h1p : ∀ y, ((w y * ‖g y‖ₑ ^ q₂) ^ (1 / p')) ^ p' = w y * ‖g y‖ₑ ^ q₂ := fun y ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.pos.ne', ENNReal.rpow_one]
  have h1r : ∀ y, (w y ^ (1 / r')) ^ r' = w y := fun y ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
  simp_rw [h1p, h1r] at hholder
  have hint_w : ∫⁻ y, w y = polyWeightMass d E := lintegral_polyWeight_sub_right hr E x
  rw [hint_w] at hholder
  unfold weightedAvgLp
  calc (∫⁻ y, w y * ‖g y‖ₑ ^ q₁) ^ (1 / q₁)
      = (∫⁻ y, (w y * ‖g y‖ₑ ^ q₂) ^ (1 / p') * w y ^ (1 / r')) ^ (1 / q₁) := by
        congr 1; exact lintegral_congr hsplit
    _ ≤ ((∫⁻ y, w y * ‖g y‖ₑ ^ q₂) ^ (1 / p') * polyWeightMass d E ^ (1 / r')) ^ (1 / q₁) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = ((∫⁻ y, w y * ‖g y‖ₑ ^ q₂) ^ (1 / p')) ^ (1 / q₁) *
          (polyWeightMass d E ^ (1 / r')) ^ (1 / q₁) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = polyWeightMass d E ^ (1 / q₁ - 1 / q₂) *
          (∫⁻ y, w y * ‖g y‖ₑ ^ q₂) ^ (1 / q₂) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
        congr 2
        · dsimp only [r']; field_simp [hq₁.ne', hq₂.ne', (sub_pos.mpr hlt).ne']
        · dsimp only [p']; field_simp [hq₁.ne', hq₂.ne']

/-- Pointwise log-convexity (`θ`-interpolation) of `weightedAvgLp` in the integrability exponent. -/
lemma weightedAvgLp_interp_le {d : ℕ} {q₀ q₁ q θ r E : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (hq : 0 < q) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hinv : 1 / q = (1 - θ) / q₀ + θ / q₁)
    (hr : 0 < r) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : AEMeasurable (fun y ↦ ‖g y‖ₑ) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E g x ≤
      weightedAvgLp q₀ r E g x ^ (1 - θ) * weightedAvgLp q₁ r E g x ^ θ := by
  have hθ0 : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  let a : ℝ := q * (1 - θ) / q₀
  let b : ℝ := q * θ / q₁
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a + b = 1 := by
    dsimp only [a, b]
    have hmul : q * (1 / q) = q * ((1 - θ) / q₀ + θ / q₁) := congrArg (q * ·) hinv
    rw [mul_one_div_cancel hq.ne'] at hmul
    linarith [show q * ((1 - θ) / q₀ + θ / q₁) = q * (1 - θ) / q₀ + q * θ / q₁ by ring]
  let p' : ℝ := 1 / a
  let r' : ℝ := 1 / b
  have hconj : p'.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · dsimp only [p']; rw [one_lt_div ha_pos]; linarith
    · simp only [p', r', one_div, inv_inv]; exact hab
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (polyWeight r E (y - x))
  have hw_meas : Measurable w :=
    ((continuous_polyWeight hr E).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hsplit : ∀ y, w y * ‖g y‖ₑ ^ q =
      (w y * ‖g y‖ₑ ^ q₀) ^ a * (w y * ‖g y‖ₑ ^ q₁) ^ b := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hb_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    calc w y * ‖g y‖ₑ ^ q
        = (w y ^ a * w y ^ b) * (‖g y‖ₑ ^ (q₀ * a) * ‖g y‖ₑ ^ (q₁ * b)) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ ha_pos.le hb_pos.le, hab, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
          congr 2
          dsimp only [a, b]
          field_simp [hq₀.ne', hq₁.ne']
          ring
      _ = w y ^ a * ‖g y‖ₑ ^ (q₀ * a) * (w y ^ b * ‖g y‖ₑ ^ (q₁ * b)) := by ring
  have hfa : AEMeasurable (fun y ↦ (w y * ‖g y‖ₑ ^ q₀) ^ a) volume :=
    (hw_meas.aemeasurable.mul (hg.pow_const q₀)).pow_const a
  have hfb : AEMeasurable (fun y ↦ (w y * ‖g y‖ₑ ^ q₁) ^ b) volume :=
    (hw_meas.aemeasurable.mul (hg.pow_const q₁)).pow_const b
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hfa hfb
  have h1p : ∀ y, ((w y * ‖g y‖ₑ ^ q₀) ^ a) ^ p' = w y * ‖g y‖ₑ ^ q₀ := fun y ↦ by
    rw [← ENNReal.rpow_mul]; dsimp only [p']; rw [mul_one_div_cancel ha_pos.ne', ENNReal.rpow_one]
  have h1r : ∀ y, ((w y * ‖g y‖ₑ ^ q₁) ^ b) ^ r' = w y * ‖g y‖ₑ ^ q₁ := fun y ↦ by
    rw [← ENNReal.rpow_mul]; dsimp only [r']; rw [mul_one_div_cancel hb_pos.ne', ENNReal.rpow_one]
  simp_rw [h1p, h1r] at hholder
  unfold weightedAvgLp
  calc (∫⁻ y, w y * ‖g y‖ₑ ^ q) ^ (1 / q)
      = (∫⁻ y, (w y * ‖g y‖ₑ ^ q₀) ^ a * (w y * ‖g y‖ₑ ^ q₁) ^ b) ^ (1 / q) := by
        congr 1; exact lintegral_congr hsplit
    _ ≤ ((∫⁻ y, w y * ‖g y‖ₑ ^ q₀) ^ (1 / p') *
          (∫⁻ y, w y * ‖g y‖ₑ ^ q₁) ^ (1 / r')) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = ((∫⁻ y, w y * ‖g y‖ₑ ^ q₀) ^ (1 / p')) ^ (1 / q) *
          ((∫⁻ y, w y * ‖g y‖ₑ ^ q₁) ^ (1 / r')) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ((∫⁻ y, w y * ‖g y‖ₑ ^ q₀) ^ (1 / q₀)) ^ (1 - θ) *
          ((∫⁻ y, w y * ‖g y‖ₑ ^ q₁) ^ (1 / q₁)) ^ θ := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · dsimp only [p', a]; field_simp [hq.ne', hq₀.ne']
        · dsimp only [r', b]; field_simp [hq.ne', hq₁.ne']

/-- Discrete Minkowski inequality in `ℝ≥0∞` for finite sums. -/
lemma lintegral_Lp_finsetSum_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 1 ≤ p) (S : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ S, AEMeasurable (f i) μ) :
    (∫⁻ x, (∑ i ∈ S, f i x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ S, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction S using Finset.induction_on with
  | empty => simp [hp0]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    have ha : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, AEMeasurable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      Finset.aemeasurable_fun_sum s hs
    calc (∫⁻ x, (f a x + ∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p)
        ≤ (∫⁻ x, f a x ^ p ∂μ) ^ (1 / p) +
            (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_Lp_add_le ha hsum hp
      _ ≤ (∫⁻ x, f a x ^ p ∂μ) ^ (1 / p) +
            ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) :=
          add_le_add_right (ih hs) _

/-- Minkowski inequality for `finsetL2Norm` of `weightedAvgLp` at any exponent `p ≥ 2`. -/
lemma lintegral_finsetL2Norm_weightedAvgLp_le {d : ℕ} {ι : Type*} {p r E : ℝ}
    (hp : 2 ≤ p) (hr : 0 < r) (S : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ i ∈ S, Measurable (f i)) :
    (∫⁻ x, finsetL2Norm S (fun i ↦ weightedAvgLp p r E (f i) x) ^ p) ^ (1 / p) ≤
      polyWeightMass d E ^ (1 / p) *
        finsetL2Norm S (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) volume) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  have hpow : ∀ x, finsetL2Norm S (fun i ↦ weightedAvgLp p r E (f i) x) ^ p =
      (∑ i ∈ S, weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2) := fun x ↦ by
    simp only [finsetL2Norm_def]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  simp_rw [hpow]
  have hmink := lintegral_Lp_finsetSum_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hp2 S
    (f := fun i x ↦ weightedAvgLp p r E (f i) x ^ 2)
    (fun i hi ↦ ((measurable_weightedAvgLp hr (hf i hi)).pow_const 2).aemeasurable)
  have hterm : ∀ i ∈ S, (∫⁻ x, (weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2)) ^ (1 / (p / 2)) =
      polyWeightMass d E ^ (2 / p) * eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2 := fun i hi ↦ by
    have h1 : ∀ x, (weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2) =
        weightedAvgLp p r E (f i) x ^ p := fun x ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    simp_rw [h1]
    rw [lintegral_weightedAvgLp_rpow hp0 hr (hf i hi).aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      show (1 : ℝ) / (p / 2) = 2 / p by ring,
      ← ENNReal.rpow_mul, show p * (2 / p) = 2 by field_simp [hp0.ne'],
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  calc (∫⁻ x, (∑ i ∈ S, weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2)) ^ (1 / p)
      = ((∫⁻ x, (∑ i ∈ S, weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2)) ^ (1 / (p / 2))) ^
          (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp0.ne']
    _ ≤ (∑ i ∈ S, (∫⁻ x, (weightedAvgLp p r E (f i) x ^ 2) ^ (p / 2)) ^ (1 / (p / 2))) ^
          (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hmink (by norm_num)
    _ = (∑ i ∈ S, polyWeightMass d E ^ (2 / p) *
          eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl hterm
    _ = (polyWeightMass d E ^ (2 / p) *
          ∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Finset.mul_sum]
    _ = polyWeightMass d E ^ (1 / p) *
          finsetL2Norm S (fun i ↦ eLpNorm (f i) (ENNReal.ofReal p) volume) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        congr 2; field_simp [hp0.ne']

/-- Subadditivity of `weightedAvgLp` in the function argument for `1 ≤ q`. -/
lemma weightedAvgLp_sum_le {d : ℕ} {ι : Type*} {q r E : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (S : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ i ∈ S, Measurable (f i))
    (x : EuclideanSpace ℝ (Fin d)) :
    weightedAvgLp q r E (fun y ↦ ∑ i ∈ S, f i y) x ≤
      ∑ i ∈ S, weightedAvgLp q r E (f i) x := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let w : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (polyWeight r E (y - x))
  have hw_meas : Measurable w :=
    ((continuous_polyWeight hr E).comp
      (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hpt : ∀ y, w y * ‖∑ i ∈ S, f i y‖ₑ ^ q ≤
      (∑ i ∈ S, w y ^ (1 / q) * ‖f i y‖ₑ) ^ q := fun y ↦ by
    calc w y * ‖∑ i ∈ S, f i y‖ₑ ^ q
        = (w y ^ (1 / q) * ‖∑ i ∈ S, f i y‖ₑ) ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ (w y ^ (1 / q) * ∑ i ∈ S, ‖f i y‖ₑ) ^ q := by
          gcongr; exact eNorm_sum_le S (fun i ↦ f i y)
      _ = (∑ i ∈ S, w y ^ (1 / q) * ‖f i y‖ₑ) ^ q := by rw [Finset.mul_sum]
  have hmink := lintegral_Lp_finsetSum_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hq S
    (f := fun i y ↦ w y ^ (1 / q) * ‖f i y‖ₑ)
    (fun i hi ↦ ((hw_meas.pow_const (1 / q)).mul (hf i hi).eNorm).aemeasurable)
  unfold weightedAvgLp
  calc (∫⁻ y, w y * ‖∑ i ∈ S, f i y‖ₑ ^ q) ^ (1 / q)
      ≤ (∫⁻ y, (∑ i ∈ S, w y ^ (1 / q) * ‖f i y‖ₑ) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ ≤ ∑ i ∈ S, (∫⁻ y, (w y ^ (1 / q) * ‖f i y‖ₑ) ^ q) ^ (1 / q) := hmink
    _ = ∑ i ∈ S, (∫⁻ y, w y * ‖f i y‖ₑ ^ q) ^ (1 / q) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

end WeightedAvgLp


end MeasureTheory
