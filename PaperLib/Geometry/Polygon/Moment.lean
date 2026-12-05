module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Power Moments of Regular Polygons: Analyticity, Monotonicity, and Hessian Convexity

Analytic continuation `Polygon.regularMoment r a k` of the central `r`-th power moment of a regular
planar `k`-gon of area `a`, its polar-angle integral representation, smoothness, monotonicity,
strict Hessian positivity, joint and perspective convexity, uniform minimum-eigenvalue scaling, and
second-order Taylor lower bounds for finite sums under standard Lean axioms.

## Main declarations

* `Polygon.regularMoment`, `Polygon.regularMoment_def`, `Polygon.regularMoment_of_pos`,
  `Polygon.regularMoment_pos`, `Polygon.regularMoment_mul_area`,
  `Polygon.regularMoment_eq_polarIntegral`.
* `Polygon.contDiffOn_regularMoment_one`, `Polygon.strictMonoOn_regularMoment_area`,
  `Polygon.strictAntiOn_regularMoment_Ioi`, `Polygon.strictAntiOn_regularMoment`,
  `Polygon.convexOn_regularMoment_Ioi`, `Polygon.convexOn_regularMoment`,
  `Polygon.convexOn_perspective_regularMoment`.
* `Polygon.hessianMinEig`, `Polygon.hessianMinEig_def`, `Polygon.hessianMinEig_pos`,
  `Polygon.exists_hessianMinEig_bounds`, `Polygon.sum_regularMoment_ge_add_quad`.
-/

public section

open Filter MeasureTheory Set Topology
open Real (tan cos sin sqrt pi_pos mul_rpow div_rpow rpow_add rpow_le_rpow rpow_lt_rpow
  rpow_pos_of_pos rpow_mul rpow_nonneg rpow_neg rpow_neg_one rpow_natCast rpow_one one_rpow
  rpow_zero rpow_two rpow_add_one rpow_one_add' rpow_sub rpow_sub_one zero_rpow inv_rpow sq_sqrt
  sqrt_pos sqrt_eq_rpow tan_eq_sin_div_cos tan_neg cos_pos_of_mem_Ioo
  tan_pos_of_pos_of_lt_pi_div_two hasDerivAt_tan continuous_cos sin_sq_add_cos_sq
  contDiff_sin contDiff_cos)
open intervalIntegral (integral_mono_on integral_comp_mul_deriv integral_hasDerivAt_right
  integral_add_adjacent_intervals mul_integral_comp_mul_right)
open scoped ContDiff Real

namespace Polygon

/-! ### Section 1: Definition, Positivity, Scaling, and Polar Representation -/

/-- Analytic continuation in `(a, k)` of the central `r`-th power moment `∫_P ‖x - c‖^r dx` of a
regular `k`-gon of area `a > 0` for `r > 0` and `k > 2`, guarded by `0` outside its domain. -/
noncomputable def regularMoment (r a k : ℝ) : ℝ :=
  if 0 < r ∧ 0 < a ∧ 2 < k then (a ^ (r / 2 + 1) / (r / 2 + 1)) * (k * tan (π / k)) ^ (-r / 2) * ∫
    s in (0 : ℝ)..1, (1 + s ^ 2 * tan (π / k) ^ 2) ^ (r / 2)
  else 0

/-- Definitional unfolding of `Polygon.regularMoment`. -/
theorem regularMoment_def (r a k : ℝ) :
    regularMoment r a k =
      if 0 < r ∧ 0 < a ∧ 2 < k then (a ^ (r / 2 + 1) / (r / 2 + 1)) * (k * Real.tan (Real.pi / k))
        ^ (-r / 2) * ∫ s in (0 : ℝ)..1, (1 + s ^ 2 * Real.tan (Real.pi / k) ^ 2) ^ (r / 2)
      else 0 := by rfl

/-- Evaluation of `Polygon.regularMoment` on its positive domain `0 < r`, `0 < a`, `2 < k`. -/
theorem regularMoment_of_pos {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) : regularMoment r a
    k = (a ^ (r / 2 + 1) / (r / 2 + 1)) * (k * Real.tan (Real.pi / k)) ^ (-r / 2) * ∫ s in (0 :
    ℝ)..1, (1 + s ^ 2 * Real.tan (Real.pi / k) ^ 2) ^ (r / 2) := by
  rw [regularMoment_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hr, ha, hk⟩ hc]

/-- Boundary value `regularMoment r a k = 0` when `r ≤ 0`. -/
@[simp] theorem regularMoment_of_nonpos_left {r : ℝ} (hr : r ≤ 0) (a k : ℝ) :
    regularMoment r a k = 0 := by
  rw [regularMoment_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hr)]

/-- Boundary value `regularMoment r a k = 0` when `a ≤ 0`. -/
@[simp] theorem regularMoment_of_nonpos_area {a : ℝ} (ha : a ≤ 0) (r k : ℝ) :
    regularMoment r a k = 0 := by
  rw [regularMoment_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (not_lt.mpr ha)]

/-- Boundary value `regularMoment r a k = 0` when `k ≤ 2`. -/
@[simp] theorem regularMoment_of_le_two {k : ℝ} (hk : k ≤ 2) (r a : ℝ) :
    regularMoment r a k = 0 := by
  rw [regularMoment_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 (not_lt.mpr hk)]

private lemma pi_div_mem_Ioo_of_two_lt {k : ℝ} (hk : 2 < k) : π / k ∈ Ioo (0 : ℝ) (π / 2) :=
  ⟨div_pos pi_pos (by linarith), div_lt_div_of_pos_left pi_pos two_pos hk⟩

private lemma tan_pi_div_pos_of_two_lt {k : ℝ} (hk : 2 < k) : 0 < tan (π / k) :=
  tan_pos_of_pos_of_lt_pi_div_two (pi_div_mem_Ioo_of_two_lt hk).1 (pi_div_mem_Ioo_of_two_lt hk).2

private noncomputable def momentAuxJ (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 + s ^ 2 * t ^ 2) ^ (r / 2)

private lemma continuous_momentIntegrand (r t : ℝ) : Continuous (fun s : ℝ ↦ (1 + s ^ 2 * t ^ 2) ^
  (r / 2)) := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)

private lemma one_le_momentAuxJ {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : 1 ≤ momentAuxJ r t := by
  rw [show (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) by simp, momentAuxJ]; refine integral_mono_on
    zero_le_one (continuous_const.intervalIntegrable _ _) ((continuous_momentIntegrand r
    t).intervalIntegrable _ _) fun s _ ↦ ?_; simpa using rpow_le_rpow zero_le_one
    (by linarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)]) (by positivity : 0 ≤ r / 2)

private lemma momentAuxJ_pos {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : 0 < momentAuxJ r t :=
  lt_of_lt_of_le zero_lt_one (one_le_momentAuxJ hr t)

/-- Strict positivity of `Polygon.regularMoment` for `0 < r`, `0 < a`, and `2 < k`. -/
theorem regularMoment_pos {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) :
    0 < regularMoment r a k := by
  rw [regularMoment_of_pos hr ha hk]
  have hkt : 0 < k * tan (π / k) := mul_pos (by linarith) (tan_pi_div_pos_of_two_lt hk)
  exact mul_pos (mul_pos (div_pos (rpow_pos_of_pos ha _) (by positivity))
    (rpow_pos_of_pos hkt _)) (momentAuxJ_pos hr.le _)

/-- Nonnegativity of `Polygon.regularMoment` for all real arguments. -/
theorem regularMoment_nonneg (r a k : ℝ) : 0 ≤ regularMoment r a k := by
  rw [regularMoment_def]; split_ifs with h
  · rw [← regularMoment_of_pos h.1 h.2.1 h.2.2]; exact (regularMoment_pos h.1 h.2.1 h.2.2).le
  · exact le_rfl

/-- Homogeneous scaling of `Polygon.regularMoment` in the area variable `a`. -/
theorem regularMoment_mul_area {r a k c : ℝ} (hc : 0 < c) :
    regularMoment r (c * a) k = c ^ (r / 2 + 1) * regularMoment r a k := by
  by_cases h : 0 < r ∧ 0 < a ∧ 2 < k
  · rcases h with ⟨hr, ha, hk⟩; rw [regularMoment_of_pos hr (mul_pos hc ha) hk,
      regularMoment_of_pos hr ha hk, mul_rpow hc.le ha.le]; ring
  · have h' : ¬(0 < r ∧ 0 < c * a ∧ 2 < k) := fun ⟨hr, hca, hk⟩ ↦ h ⟨hr, (mul_pos_iff_of_pos_left
      hc).mp hca, hk⟩; rw [regularMoment_def, ite_eq_right_iff.mpr (fun hc' ↦ absurd hc' h'),
      regularMoment_def, ite_eq_right_iff.mpr (fun hc' ↦ absurd hc' h), mul_zero]

/-- Area factorization `regularMoment r a k = a ^ (r / 2 + 1) * regularMoment r 1 k` for `0 < a`. -/
theorem regularMoment_eq_mul_one {r a k : ℝ} (ha : 0 < a) :
    regularMoment r a k = a ^ (r / 2 + 1) * regularMoment r 1 k := by
  simpa using regularMoment_mul_area (r := r) (a := 1) (k := k) ha

/-- Polar-angle integral representation of `Polygon.regularMoment` on `[0, π / k]`. -/
theorem regularMoment_eq_polarIntegral {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) :
    regularMoment r a k = (k / (r / 2 + 1)) * (a / (k * Real.tan (Real.pi / k))) ^ (r / 2 + 1) *
      ∫ θ in (0 : ℝ)..(Real.pi / k), (Real.cos θ) ^ (-(r + 2)) := by
  rw [regularMoment_of_pos hr ha hk]; set γ := π / k; set t := tan γ
  have hγ : γ ∈ Ioo (0 : ℝ) (π / 2) := pi_div_mem_Ioo_of_two_lt hk
  have ht : 0 < t := tan_pi_div_pos_of_two_lt hk; have hk_pos : 0 < k := (by linarith)
  have hcos_pos : ∀ θ ∈ uIcc (0 : ℝ) γ, 0 < cos θ := fun θ hθ ↦ (by
    rw [uIcc_of_le hγ.1.le] at hθ; exact cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos],
      lt_of_le_of_lt hθ.2 hγ.2⟩)
  let g : ℝ → ℝ := fun θ ↦ tan θ / t; let g' : ℝ → ℝ := fun θ ↦ 1 / (t * cos θ ^ 2)
  have hg_deriv : ∀ θ ∈ uIcc (0 : ℝ) γ, HasDerivAt g (g' θ) θ := fun θ hθ ↦ (by
    simpa [g, g', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_tan
      (hcos_pos θ hθ).ne').div_const t)
  have hg'_cont : ContinuousOn g' (uIcc (0 : ℝ) γ) := ContinuousOn.div continuousOn_const
    (continuousOn_const.mul (continuous_cos.continuousOn.pow 2)) fun θ hθ ↦ mul_ne_zero ht.ne'
    (pow_ne_zero 2 (hcos_pos θ hθ).ne')
  have hsub := integral_comp_mul_deriv hg_deriv hg'_cont (continuous_momentIntegrand r t); rw [show
    g 0 = 0 by simp [g], show g γ = 1 from div_self ht.ne'] at hsub
  have hint_eq : (∫ θ in (0 : ℝ)..γ, ((fun s ↦ (1 + s ^ 2 * t ^ 2) ^ (r / 2)) ∘ g) θ * g' θ) =
      t⁻¹ * ∫ θ in (0 : ℝ)..γ, (cos θ) ^ (-(r + 2)) := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hcθ : 0 < cos θ := hcos_pos θ hθ
    have hcos2 : (cos θ ^ 2)⁻¹ = (cos θ) ^ (-2 : ℝ) := (by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hcθ.le, rpow_natCast])
    have hsec : 1 + (g θ) ^ 2 * t ^ 2 = (cos θ) ^ (-2 : ℝ) := by
      rw [show 1 + (g θ) ^ 2 * t ^ 2 = 1 + (g θ * t) ^ 2 by ring, div_mul_cancel₀ _ ht.ne',
        tan_eq_sin_div_cos, div_pow, ← hcos2]; field_simp [hcθ.ne']; linarith [sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, g']; rw [hsec, ← rpow_mul hcθ.le, show -2 * (r / 2) = -r
      by ring, show 1 / (t * cos θ ^ 2) = t⁻¹ * (cos θ ^ 2)⁻¹ by ring, hcos2, ← mul_assoc, mul_comm
      ((cos θ) ^ (-r)) t⁻¹, mul_assoc, ← rpow_add hcθ]; congr 2; ring
  have hkt : 0 < k * t := mul_pos hk_pos ht
  have hkt_pow : (k * t) ^ (-r / 2) * t⁻¹ = k * ((k * t) ^ (r / 2 + 1))⁻¹ := (by
    rw [show (k * t) ^ (-r / 2) * t⁻¹ = k * ((k * t) ^ (-r / 2) * (k * t) ^ (-1 : ℝ))
      by rw [rpow_neg_one]; field_simp [hk_pos.ne', ht.ne'], ← rpow_add hkt, show -r / 2 + -1 = -(r
      / 2 + 1) by ring, rpow_neg hkt.le]); rw [← hsub, hint_eq, div_rpow ha.le hkt.le]
  linear_combination (a ^ (r / 2 + 1) / (r / 2 + 1)) * (∫ θ in (0 : ℝ)..γ, cos θ ^ (-(r + 2))) *
    hkt_pow

/-! ### Section 2: Algebraic ODE, Hessian Positivity, Convexity, and Eigenvalue Decay -/

private lemma momentAuxJ_mul_eq_integral (r t : ℝ) : t * momentAuxJ r t = ∫ u in (0 : ℝ)..t, (1 + u
    ^ 2) ^ (r / 2) := (by have h := mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := t) (f
                            := fun u : ℝ ↦ (1 + u ^ 2) ^ (r / 2)); simpa [momentAuxJ, mul_pow]
                            using h)

private lemma hasDerivAt_momentAuxJ (r : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (momentAuxJ r) (((1 +
    t ^ 2) ^ (r / 2) - momentAuxJ r t) / t) t := by
  let F : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, (1 + y ^ 2) ^ (r / 2)
  have hcont : Continuous (fun y : ℝ ↦ (1 + y ^ 2) ^ (r / 2)) := Continuous.rpow_const
    (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hF : HasDerivAt F ((1 + t ^ 2) ^ (r / 2)) t := integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt; have hev : (fun u ↦ F u / u) =ᶠ[𝓝 t] momentAuxJ r := (by
                          filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u); dsimp only [F];
                            rw [← momentAuxJ_mul_eq_integral r u, mul_div_cancel_left₀ _ hu.ne'])
  refine ((hF.div (hasDerivAt_id t) ht.ne').congr_of_eventuallyEq hev.symm).congr_deriv ?_; dsimp
    only [F, id]; rw [← momentAuxJ_mul_eq_integral r t]; field_simp [ht.ne']

private lemma contDiff_momentAuxJ (r : ℝ) : ContDiff ℝ ∞ (momentAuxJ r) :=
  (ContDiff.rpow_const_of_ne (n := (⊤ : ℕ∞)) (f := fun p : ℝ × ℝ ↦ 1 + p.2 ^ 2 * p.1 ^ 2)
    (by fun_prop) fun _ ↦ (by positivity)).parametric_intervalIntegral (μ := volume)

/-- Smoothness (`C^∞`) of the unit-area regular moment `k ↦ regularMoment r 1 k` on `(2, ∞)`. -/
theorem contDiffOn_regularMoment_one (r : ℝ) :
    ContDiffOn ℝ ∞ (fun k ↦ regularMoment r 1 k) (Ioi 2) := by
  by_cases hr : 0 < r
  · have hcd_div : ContDiffOn ℝ ∞ (fun k : ℝ ↦ π / k) (Ioi 2) :=
      contDiffOn_const.div contDiffOn_id fun _ (hk : 2 < _) ↦ by linarith
    have hcd_tan : ContDiffOn ℝ ∞ (fun k : ℝ ↦ tan (π / k)) (Ioi 2) :=
      (ContDiffOn.div (contDiff_sin.contDiffOn.comp hcd_div (mapsTo_univ _ _))
        (contDiff_cos.contDiffOn.comp hcd_div (mapsTo_univ _ _)) fun _ hk ↦
          (cos_pos_of_mem_Ioo ⟨by linarith [(pi_div_mem_Ioo_of_two_lt hk).1, pi_pos],
            (pi_div_mem_Ioo_of_two_lt hk).2⟩).ne').congr fun _ _ ↦ tan_eq_sin_div_cos _
    have hcd_kt : ContDiffOn ℝ ∞ (fun k : ℝ ↦ (k * tan (π / k)) ^ (-r / 2)) (Ioi 2) :=
      (contDiffOn_id.mul hcd_tan).rpow_const_of_ne fun k hk ↦
        (mul_pos (by dsimp only [id]; linarith [mem_Ioi.mp hk]) (tan_pi_div_pos_of_two_lt hk)).ne'
    refine ((contDiffOn_const (c := 1 / (r / 2 + 1)).mul hcd_kt).mul
      ((contDiff_momentAuxJ r).contDiffOn.comp hcd_tan (mapsTo_univ _ _))).congr fun k hk ↦ ?_
    rw [regularMoment_of_pos hr zero_lt_one hk, one_rpow]; rfl
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun k _ ↦
      regularMoment_of_nonpos_left (not_lt.mp hr) 1 k

private noncomputable def momentAuxQ (r t : ℝ) : ℝ := (1 + t ^ 2) ^ (r / 2 + 1) / momentAuxJ r t

private lemma momentAuxJ_lt_rpow {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    momentAuxJ r t < (1 + t ^ 2) ^ (r / 2) := by
  have hsplit := integral_add_adjacent_intervals (μ := volume)
    ((continuous_momentIntegrand r t).intervalIntegrable (0 : ℝ) (1 / 2))
    ((continuous_momentIntegrand r t).intervalIntegrable (1 / 2 : ℝ) 1)
  have hbnd : ∀ (a b c : ℝ), a ≤ b → (∀ s ∈ Icc a b, s ^ 2 ≤ c) → ∫ s in a..b, (1 + s ^ 2 * t ^ 2)
      ^ (r / 2) ≤ (b - a) * (1 + c * t ^ 2) ^ (r / 2) := fun a b c hab hc ↦ (by
    rw [show (b - a) * (1 + c * t ^ 2) ^ (r / 2) = ∫ _ in a..b, (1 + c * t ^ 2) ^ (r / 2)
      by rw [intervalIntegral.integral_const, smul_eq_mul]]; exact integral_mono_on hab
      ((continuous_momentIntegrand r t).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun s hs ↦ rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right (hc s hs) (sq_nonneg t)]) (by positivity))
  have h1 := hbnd 0 (1 / 2) (1 / 4) (by norm_num) fun s hs ↦ (by nlinarith [hs.1, hs.2])
  have h2 := hbnd (1 / 2) 1 1 (by norm_num) fun s hs ↦ (by nlinarith [hs.1, hs.2])
  have hlt : (1 + (1 / 4) * t ^ 2) ^ (r / 2) < (1 + 1 * t ^ 2) ^ (r / 2) :=
    rpow_lt_rpow (by positivity) (by nlinarith [sq_pos_of_pos ht]) (by positivity)
  rw [one_mul] at h2 hlt; rw [momentAuxJ, ← hsplit]; linarith

private lemma one_add_sq_lt_momentAuxQ {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 1 + t ^ 2 < momentAuxQ
    r t := (by rw [momentAuxQ, lt_div_iff₀ (momentAuxJ_pos hr.le t), show (1 + t ^ 2) ^ (r / 2 + 1)
                 = (1 + t ^ 2) * (1 + t ^ 2) ^ (r / 2)
                 by rw [← rpow_one_add' (by positivity) (by positivity)]; congr 1; ring]; exact
                 mul_lt_mul_of_pos_left (momentAuxJ_lt_rpow hr ht) (by positivity))

private lemma momentAuxQ_lt_upper {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    momentAuxQ r t < 1 + (r + 1) * t ^ 2 := by
  let Φ : ℝ → ℝ := fun u ↦ (1 + (r + 1) * u ^ 2) * momentAuxJ r u - (1 + u ^ 2) ^ (r / 2 + 1)
  have hΦ_diff : Differentiable ℝ Φ := ((ContDiff.mul (by fun_prop) (contDiff_momentAuxJ r)).sub
    (ContDiff.rpow_const_of_ne (n := ∞) (by fun_prop) fun _ ↦ (by positivity))).differentiable
    (by simp)
  have hΦ_zero : Φ 0 = 0 := (by simp [Φ, momentAuxJ])
  have hΦ_d0 : deriv Φ 0 = 0 := (by
    have h0 : HasDerivAt Φ (deriv Φ 0) (-(0 : ℝ)) := (by simpa using (hΦ_diff 0).hasDerivAt)
    have hneg := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)); rw [show Φ ∘ Neg.neg = Φ from funext fun
      u ↦ (by simp [Φ, momentAuxJ]), mul_neg_one] at hneg; linarith [(hΦ_diff 0).hasDerivAt.unique
      hneg])
  have hdslope_cont : ContinuousOn (dslope Φ 0) (Ici 0) := ((continuousOn_dslope univ_mem).mpr
    ⟨hΦ_diff.continuous.continuousOn, hΦ_diff 0⟩).mono (subset_univ _)
  have hdslope_deriv : ∀ u ∈ interior (Ici (0 : ℝ)), 0 < deriv (dslope Φ 0) u := by
    rw [interior_Ici]; intro u (hu : 0 < u)
    have h1 : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2) (2 * u) u := (by
      simpa using (hasDerivAt_pow 2 u).const_add 1)
    have hpow_d : HasDerivAt (fun v : ℝ ↦ (1 + v ^ 2) ^ (r / 2 + 1)) ((r / 2 + 1) * (1 + u ^ 2) ^
      (r / 2) * (2 * u)) u := (h1.rpow_const (p := r / 2 + 1) (Or.inl (by positivity))).congr_deriv
      (by rw [show r / 2 + 1 - 1 = r / 2 by ring]; ring)
    have hlin_d : HasDerivAt (fun v : ℝ ↦ 1 + (r + 1) * v ^ 2) ((r + 1) * (2 * u)) u := (by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 u).const_mul (r + 1)).const_add 1)
    have hdiv := ((hlin_d.mul (hasDerivAt_momentAuxJ r hu)).sub hpow_d).div (hasDerivAt_id u) hu.ne'
    have hev : (fun v ↦ Φ v / v) =ᶠ[𝓝 u] dslope Φ 0 := (by
      filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v); rw [dslope_of_ne _ hv.ne',
        slope_def_field, hΦ_zero, sub_zero, sub_zero])
    rw [(hdiv.congr_of_eventuallyEq hev.symm).deriv]
    have h1u : (1 + u ^ 2) ^ (r / 2 + 1) = (1 + u ^ 2) * (1 + u ^ 2) ^ (r / 2) := (by
      rw [show r / 2 + 1 = 1 + r / 2 by ring, rpow_add (by positivity), rpow_one])
    have hd_eq : (((r + 1) * (2 * u) * momentAuxJ r u + (1 + (r + 1) * u ^ 2) * (((1 + u ^ 2) ^ (r
        / 2) - momentAuxJ r u) / u) - (r / 2 + 1) * (1 + u ^ 2) ^ (r / 2) * (2 * u)) * u - ((1 + (r
        + 1) * u ^ 2) * momentAuxJ r u - (1 + u ^ 2) ^ (r / 2 + 1)) * 1) / u ^ 2 = 2 * ((1 + u ^ 2)
        ^ (r / 2) - momentAuxJ r u) / u ^ 2 := (by rw [h1u]; field_simp [hu.ne']; ring)
    exact (hd_eq.symm ▸ div_pos (mul_pos two_pos (sub_pos.mpr (momentAuxJ_lt_rpow hr hu)))
      (sq_pos_of_pos hu))
  have hpos_t := strictMonoOn_of_deriv_pos (convex_Ici 0) hdslope_cont hdslope_deriv (le_rfl : (0 :
    ℝ) ∈ Ici 0) ht.le ht; rw [dslope_same, hΦ_d0, dslope_of_ne _ ht.ne', slope_def_field, hΦ_zero,
    sub_zero, sub_zero, div_pos_iff_of_pos_right ht] at hpos_t; rw [momentAuxQ, div_lt_iff₀
    (momentAuxJ_pos hr.le t)]; linarith [hpos_t]

private noncomputable def momentLogDerivAux (r γ : ℝ) : ℝ :=
  (r / 2) / γ + (momentAuxQ r (tan γ) - (r / 2 + 1) * (1 + tan γ ^ 2)) / tan γ

private lemma hasDerivAt_tan_eq_one_add_sq {γ : ℝ} (hγ : γ ∈ Ioo (-(π / 2)) (π / 2)) : HasDerivAt
    tan (1 + tan γ ^ 2) γ := by
  have hc : 0 < cos γ := cos_pos_of_mem_Ioo hγ; refine (hasDerivAt_tan hc.ne').congr_deriv ?_
  rw [tan_eq_sin_div_cos, div_pow]; field_simp [hc.ne']; linarith [sin_sq_add_cos_sq γ]

private lemma hasDerivAt_momentAuxQ_tan {r : ℝ} (hr : 0 < r) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) (π / 2))
    : HasDerivAt (fun x ↦ momentAuxQ r (tan x)) (momentAuxQ r (tan γ) * (1 + (r + 3) * tan γ ^ 2 -
    momentAuxQ r (tan γ)) / tan γ) γ := by
  set t := tan γ; set Q := momentAuxQ r t
  have ht : 0 < t := tan_pos_of_pos_of_lt_pi_div_two hγ.1 hγ.2
  have hJ : momentAuxJ r t ≠ 0 := (momentAuxJ_pos hr.le t).ne'
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := (by
    simpa using (hasDerivAt_pow 2 t).const_add 1)
  have hnum_d : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ (r / 2 + 1)) ((r / 2 + 1) * (1 + t ^ 2) ^ (r
    / 2) * (2 * t)) t := (h1.rpow_const (p := r / 2 + 1) (Or.inl (by positivity))).congr_deriv
    (by rw [show r / 2 + 1 - 1 = r / 2 by ring]; ring)
  refine ((hnum_d.div (hasDerivAt_momentAuxJ r ht) hJ).comp γ
    (hasDerivAt_tan_eq_one_add_sq ⟨by linarith [hγ.1, pi_pos], hγ.2⟩)).congr_deriv ?_
  have h1t : (1 + t ^ 2) ^ (r / 2 + 1) = (1 + t ^ 2) * (1 + t ^ 2) ^ (r / 2) := (by
    rw [show r / 2 + 1 = 1 + r / 2 by ring, rpow_add (by positivity), rpow_one])
  have hQJ : (1 + t ^ 2) * (1 + t ^ 2) ^ (r / 2) = Q * momentAuxJ r t := h1t.symm.trans
    (div_mul_cancel₀ _ hJ).symm
  have h1t_ne : (1 + t ^ 2 : ℝ) ≠ 0 := (by positivity)
  rw [h1t, hQJ, show (1 + t ^ 2) ^ (r / 2) = Q * momentAuxJ r t / (1 + t ^ 2)
    by rw [← hQJ, mul_div_cancel_left₀ _ h1t_ne]]
  field_simp [ht.ne', hJ, h1t_ne]; dsimp only [t]; ring

private lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun y : ℝ ↦ c / y)
  (-c / x ^ 2) x := (((hasDerivAt_inv hx).const_mul c).congr_deriv (by ring)).congr_of_eventuallyEq
  (Eventually.of_forall fun y ↦ div_eq_mul_inv c y)

private lemma hasDerivAt_momentLogDerivAux {r : ℝ} (hr : 0 < r)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) (π / 2)) :
    let t := tan γ; let Q := momentAuxQ r t
    HasDerivAt (momentLogDerivAux r) (-(r / 2) / γ ^ 2 +
      (Q * ((r + 2) * t ^ 2 - Q) + (r / 2 + 1) * (1 + t ^ 2) * (1 - t ^ 2)) / t ^ 2) γ := by
  intro t Q; have ht : 0 < t := tan_pos_of_pos_of_lt_pi_div_two hγ.1 hγ.2
  have htan_d : HasDerivAt tan (1 + t ^ 2) γ := hasDerivAt_tan_eq_one_add_sq
    ⟨by linarith [hγ.1, pi_pos], hγ.2⟩
  have hsq_d : HasDerivAt (fun x : ℝ ↦ (r / 2 + 1) * (1 + tan x ^ 2)) ((r / 2 + 1) * (2 * t * (1 +
    t ^ 2))) γ :=
    (by simpa [pow_one, mul_assoc] using ((htan_d.pow 2).const_add 1).const_mul (r / 2 + 1))
  refine ((hasDerivAt_const_div (r / 2) hγ.1.ne').add (((hasDerivAt_momentAuxQ_tan hr hγ).sub
    hsq_d).div htan_d ht.ne')).congr_deriv ?_; have htan_ne : tan γ ≠ 0 := ht.ne'; dsimp
    only [Pi.sub_apply, t, Q]; field_simp [hγ.1.ne', htan_ne]; ring

private lemma momentLogDerivAux_quad_pos {r γ : ℝ} (hr : 0 < r)
    (hγ : γ ∈ Ioo (0 : ℝ) (π / 2)) :
    let t := tan γ; let Q := momentAuxQ r t; let L₁ := momentLogDerivAux r γ
    let L₁' := -(r / 2) / γ ^ 2 +
      (Q * ((r + 2) * t ^ 2 - Q) + (r / 2 + 1) * (1 + t ^ 2) * (1 - t ^ 2)) / t ^ 2
    0 < γ * L₁' + 2 * L₁ - (2 / r) * γ * L₁ ^ 2 := by
  intro t Q L₁ L₁'; have ht : 0 < t := tan_pos_of_pos_of_lt_pi_div_two hγ.1 hγ.2
  have hid : γ * L₁' + 2 * L₁ - (2 / r) * γ * L₁ ^ 2 = (γ * (r + 2) / (r * t ^ 2)) * (1 + (r + 1) *
      t ^ 2 - Q) * (Q - (1 + t ^ 2)) := (by dsimp only [L₁, L₁', momentLogDerivAux, t, Q];
                                              field_simp [hγ.1.ne', ht.ne', hr.ne']; ring)
  have h1 : 0 < 1 + (r + 1) * t ^ 2 - Q := sub_pos.mpr (momentAuxQ_lt_upper hr ht)
  have h2 : 0 < Q - (1 + t ^ 2) := sub_pos.mpr (one_add_sq_lt_momentAuxQ hr ht)
  have hγpos : 0 < γ := hγ.1; rw [hid]; positivity

private lemma momentLogDerivAux_pos {r γ : ℝ} (hr : 0 < r)
    (hγ : γ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < momentLogDerivAux r γ := by
  let ψ : ℝ → ℝ := fun x ↦ (r / 2) * x + (x * cos x / dslope sin 0 x) *
    (momentAuxQ r (tan x) - (r / 2 + 1) * (1 + tan x ^ 2))
  have hdslope_pos : ∀ x ∈ Ico (0 : ℝ) (π / 2), 0 < dslope sin 0 x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [dslope_same, Real.deriv_sin, Real.cos_zero]; exact zero_lt_one
    · rw [dslope_of_ne _ hx_pos.ne', slope_def_field, Real.sin_zero, sub_zero, sub_zero]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, pi_pos])) hx_pos
  have htan_cont : ContinuousOn tan (Ico (0 : ℝ) (π / 2)) := (Real.continuous_sin.continuousOn.div
    continuous_cos.continuousOn fun x (hx : x ∈ Ico (0 : ℝ) (π / 2)) ↦ (cos_pos_of_mem_Ioo
    ⟨by linarith [hx.1, pi_pos], hx.2⟩).ne').congr fun x _ ↦ tan_eq_sin_div_cos x
  have hQ_cont : Continuous (momentAuxQ r) :=
    Continuous.div (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
      (contDiff_momentAuxJ r).continuous fun u ↦ (momentAuxJ_pos hr.le u).ne'
  have hdslope_cont : ContinuousOn (dslope sin 0) (Ico (0 : ℝ) (π / 2)) :=
    ((continuousOn_dslope univ_mem).mpr
      ⟨Real.continuous_sin.continuousOn, Real.differentiable_sin 0⟩).mono (subset_univ _)
  have hψ_cont : ContinuousOn ψ (Ico (0 : ℝ) (π / 2)) := (continuousOn_const.mul
    continuousOn_id).add <| ((continuousOn_id.mul continuous_cos.continuousOn).div hdslope_cont fun
    x hx ↦ (hdslope_pos x hx).ne').mul <| (hQ_cont.comp_continuousOn htan_cont).sub
    (continuousOn_const.mul (continuousOn_const.add (htan_cont.pow 2)))
  have hψ_eq : ∀ x ∈ Ioo (0 : ℝ) (π / 2), ψ x = x ^ 2 * momentLogDerivAux r x := fun x hx ↦ (by
    have hsx := (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])).ne'
    have hcx := (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).ne'; dsimp only [ψ,
      momentLogDerivAux]; rw [dslope_of_ne _ hx.1.ne', slope_def_field, Real.sin_zero, sub_zero,
      sub_zero, show x * cos x / (sin x / x) = x ^ 2 / tan x
      by rw [tan_eq_sin_div_cos]; field_simp [hx.1.ne', hsx, hcx]]; field_simp [hx.1.ne',
      (tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2).ne'])
  have hψ_deriv : ∀ x ∈ interior (Ico (0 : ℝ) (π / 2)), 0 < deriv ψ x := by
    rw [interior_Ico]; intro x hx; have hev : ψ =ᶠ[𝓝 x] (fun y ↦ y ^ 2 * momentLogDerivAux r y) :=
      (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hψ_eq y hy);
      rw [(((hasDerivAt_pow 2 x).mul (hasDerivAt_momentLogDerivAux hr hx)).congr_of_eventuallyEq
      hev).deriv]; have hq := momentLogDerivAux_quad_pos hr hx
    have hnn : 0 ≤ (2 / r) * x * momentLogDerivAux r x ^ 2 := mul_nonneg (mul_nonneg
      (by positivity) hx.1.le) (sq_nonneg _)
    nlinarith [mul_pos hx.1 (by linarith : 0 < x * (-(r / 2) / x ^ 2 +
      (momentAuxQ r (tan x) * ((r + 2) * tan x ^ 2 - momentAuxQ r (tan x)) +
        (r / 2 + 1) * (1 + tan x ^ 2) * (1 - tan x ^ 2)) / tan x ^ 2) +
      2 * momentLogDerivAux r x)]
  have hpos := strictMonoOn_of_deriv_pos (convex_Ico 0 (π / 2)) hψ_cont hψ_deriv ⟨le_rfl,
    by positivity⟩ ⟨hγ.1.le, hγ.2⟩ hγ.1; rw [show ψ 0 = 0 by simp [ψ], hψ_eq γ hγ] at hpos; exact
    (mul_pos_iff_of_pos_left (sq_pos_of_pos hγ.1)).mp hpos

private lemma hasDerivAt_regularMoment_one {r k : ℝ} (hr : 0 < r) (hk : 2 < k) : HasDerivAt (fun x
    ↦ regularMoment r 1 x) (-regularMoment r 1 k * (π / k ^ 2) * momentLogDerivAux r (π / k)) k
    := by
  have hk_pos : 0 < k := (by linarith); set γ := π / k; set t := tan γ
  have hγ : γ ∈ Ioo (0 : ℝ) (π / 2) := pi_div_mem_Ioo_of_two_lt hk
  have ht : 0 < t := tan_pi_div_pos_of_two_lt hk; have hkt : 0 < k * t := mul_pos hk_pos ht
  have hJ_pos : 0 < momentAuxJ r t := momentAuxJ_pos hr.le t
  have hd_tan : HasDerivAt (fun x : ℝ ↦ tan (π / x)) ((1 + t ^ 2) * (-π / k ^ 2)) k :=
    HasDerivAt.comp k (hasDerivAt_tan_eq_one_add_sq ⟨by linarith [hγ.1, pi_pos], hγ.2⟩)
    (hasDerivAt_const_div π hk_pos.ne')
  have hd_kt : HasDerivAt (fun x : ℝ ↦ x * tan (π / x)) (1 * t + k * ((1 + t ^ 2) * (-π / k ^ 2)))
    k := (hasDerivAt_id k).mul hd_tan
  have hd_pow : HasDerivAt (fun x : ℝ ↦ (x * tan (π / x)) ^ (-r / 2)) ((-r / 2) * (k * t) ^ (-r / 2
    - 1) * (1 * t + k * ((1 + t ^ 2) * (-π / k ^ 2)))) k := (hd_kt.rpow_const (p := -r / 2) (Or.inl
    hkt.ne')).congr_deriv (by ring)
  have hd_g := (hd_pow.const_mul (1 / (r / 2 + 1))).mul (HasDerivAt.comp k (hasDerivAt_momentAuxJ r
    ht) hd_tan); have hev : (fun x ↦ regularMoment r 1 x) =ᶠ[𝓝 k] fun x ↦ (1 / (r / 2 + 1)) * (x *
                     tan (π / x)) ^ (-r / 2) * momentAuxJ r (tan (π / x)) := (by
                   filter_upwards [Ioi_mem_nhds hk] with x hx; rw [regularMoment_of_pos hr
                     zero_lt_one hx, one_rpow]; rfl); refine (hd_g.congr_of_eventuallyEq
    hev).congr_deriv ?_; have hM : regularMoment r 1 k = (1 / (r / 2 + 1)) * (k * t) ^ (-r / 2) *
                             momentAuxJ r t := (by rw [regularMoment_of_pos hr zero_lt_one hk,
                                                     one_rpow]; rfl)
  have hrpow_t : (1 + t ^ 2) ^ (r / 2) = momentAuxQ r t * momentAuxJ r t / (1 + t ^ 2) := (by
    have h1t : (1 + t ^ 2) * (1 + t ^ 2) ^ (r / 2) = momentAuxQ r t * momentAuxJ r t := (by
      rw [show (1 + t ^ 2) * (1 + t ^ 2) ^ (r / 2) = (1 + t ^ 2) ^ (r / 2 + 1)
        by rw [← rpow_one_add' (by positivity) (by positivity)]; congr 1; ring]; exact
        (div_mul_cancel₀ _ hJ_pos.ne').symm); rw [← h1t, mul_div_cancel_left₀ _ (by positivity)])
  rw [hM, rpow_sub hkt, rpow_one, hrpow_t]; dsimp only [momentLogDerivAux, t, γ,
    Function.comp_apply]; have h1t_ne : (1 + tan (π / k) ^ 2 : ℝ) ≠ 0 := (by positivity)
  have hr2_ne : (r / 2 + 1 : ℝ) ≠ 0 := (by positivity); have ht_ne : tan (π / k) ≠ 0 := ht.ne'
  field_simp [hk_pos.ne', ht_ne, pi_pos.ne', h1t_ne, hr2_ne]; ring

private lemma deriv_regularMoment_one_neg {r k : ℝ} (hr : 0 < r) (hk : 2 < k) : deriv (fun x ↦
    regularMoment r 1 x) k < 0 := by
  rw [(hasDerivAt_regularMoment_one hr hk).deriv]; linarith [mul_pos (mul_pos (regularMoment_pos hr
    zero_lt_one hk) (div_pos pi_pos (sq_pos_of_pos (by linarith)))) (momentLogDerivAux_pos hr
    (pi_div_mem_Ioo_of_two_lt hk))]

/-- Strict decrease of `k ↦ regularMoment r a k` on `(2, ∞)` for `0 < r` and `0 < a`. -/
theorem strictAntiOn_regularMoment_Ioi {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    StrictAntiOn (regularMoment r a) (Ioi 2) := by
  have h1 : StrictAntiOn (regularMoment r 1) (Ioi 2) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 2) (contDiffOn_regularMoment_one r).continuousOn
      (by rw [interior_Ioi]; exact fun k hk ↦ deriv_regularMoment_one_neg hr hk)
  intro k₁ hk₁ k₂ hk₂ hlt; rw [regularMoment_eq_mul_one ha, regularMoment_eq_mul_one ha]
  exact mul_lt_mul_of_pos_left (h1 hk₁ hk₂ hlt) (rpow_pos_of_pos ha _)

/-- Strict decrease of `k ↦ regularMoment r a k` on `[3, ∞)` for `0 < r` and `0 < a`. -/
theorem strictAntiOn_regularMoment {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    StrictAntiOn (regularMoment r a) (Ici 3) :=
  (strictAntiOn_regularMoment_Ioi hr ha).mono fun _ (hk : 3 ≤ _) ↦ mem_Ioi.mpr (by linarith)

/-- Strict increase of `a ↦ regularMoment r a k` on `(0, ∞)` for `0 < r` and `2 < k`. -/
theorem strictMonoOn_regularMoment_area {r k : ℝ} (hr : 0 < r) (hk : 2 < k) :
    StrictMonoOn (fun a ↦ regularMoment r a k) (Ioi 0) := by
  intro a₁ (ha₁ : 0 < a₁) a₂ (ha₂ : 0 < a₂) hlt; dsimp only; rw [regularMoment_eq_mul_one ha₁,
    regularMoment_eq_mul_one ha₂]; exact mul_lt_mul_of_pos_right (rpow_lt_rpow ha₁.le hlt
    (by positivity)) (regularMoment_pos hr zero_lt_one hk)

private noncomputable def momentHessianA (r k : ℝ) : ℝ :=
  (r / 2 + 1) * (r / 2) * regularMoment r 1 k

private noncomputable def momentHessianB (r k : ℝ) : ℝ :=
  (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) k

private noncomputable def momentHessianC (r k : ℝ) : ℝ :=
  deriv (deriv (fun x ↦ regularMoment r 1 x)) k

private noncomputable def momentHessianDet (r k : ℝ) : ℝ :=
  momentHessianA r k * momentHessianC r k - momentHessianB r k ^ 2

private lemma momentHessianDet_pos {r k : ℝ} (hr : 0 < r) (hk : 2 < k) : 0 < momentHessianDet r k
    := by
  have hk_pos : 0 < k := (by linarith); set γ := π / k; set t := tan γ; set Q := momentAuxQ r t
  have hγ : γ ∈ Ioo (0 : ℝ) (π / 2) := pi_div_mem_Ioo_of_two_lt hk; set L₁ := momentLogDerivAux r γ
  set L₁' := -(r / 2) / γ ^ 2 + (Q * ((r + 2) * t ^ 2 - Q) + (r / 2 + 1) * (1 + t ^ 2) * (1 - t ^
    2)) / t ^ 2; let M : ℝ → ℝ := fun x ↦ regularMoment r 1 x
  let dM : ℝ → ℝ := fun x ↦ -M x * (π / x ^ 2) * momentLogDerivAux r (π / x)
  have hev_dM : deriv M =ᶠ[𝓝 k] dM := (by filter_upwards [Ioi_mem_nhds hk] with x hx using
                                            (hasDerivAt_regularMoment_one hr hx).deriv)
  have hd_pi_sq := ((hasDerivAt_const k π).div (hasDerivAt_pow 2 k) (sq_pos_of_pos
    hk_pos).ne').congr_deriv (show (0 * k ^ 2 - π * (2 * k ^ 1)) / (k ^ 2) ^ 2 = -2 * π / k ^ 3
    by field_simp [hk_pos.ne']; ring)
  have hd_L := HasDerivAt.comp k (hasDerivAt_momentLogDerivAux hr hγ) (hasDerivAt_const_div π
    hk_pos.ne'); have hd_dM := ((hasDerivAt_regularMoment_one hr hk).neg.mul hd_pi_sq).mul hd_L
  have hC : momentHessianC r k = ((-dM k * (π / k ^ 2) + -M k * (-2 * π / k ^ 3)) * L₁ + -M k * (π
    / k ^ 2) * (L₁' * (-π / k ^ 2))) := (hd_dM.congr_of_eventuallyEq hev_dM).deriv
  have hB : momentHessianB r k = (r / 2 + 1) * dM k := (by
    rw [momentHessianB, (hasDerivAt_regularMoment_one hr hk).deriv])
  have hdet_eq : momentHessianDet r k = (r / 2 + 1) * (r / 2) * (M k) ^ 2 * (γ / k ^ 2) * (γ * L₁'
      + 2 * L₁ - (2 / r) * γ * L₁ ^ 2) := (by
    rw [momentHessianDet, momentHessianA, hB, hC]; dsimp only [M, dM]; rw [show momentLogDerivAux r
      (π / k) = L₁ from rfl, show π = γ * k from (div_mul_cancel₀ π hk_pos.ne').symm]
    field_simp [hk_pos.ne', hr.ne']; ring)
  have hM_pos : 0 < M k := regularMoment_pos hr zero_lt_one hk
  have hquad_pos := momentLogDerivAux_quad_pos hr hγ; have hγ_pos : 0 < γ := hγ.1; rw [hdet_eq];
    positivity

private lemma momentHessianC_pos {r k : ℝ} (hr : 0 < r) (hk : 2 < k) : 0 < momentHessianC r k := by
  have hA : 0 < momentHessianA r k := mul_pos (by positivity) (regularMoment_pos hr zero_lt_one hk)
  have hD : 0 < momentHessianA r k * momentHessianC r k - momentHessianB r k ^ 2 :=
    momentHessianDet_pos hr hk
  exact (mul_pos_iff_of_pos_left hA).mp (by linarith [sq_nonneg (momentHessianB r k)])

private lemma contDiffOn_deriv_regularMoment_one (r : ℝ) :
    ContDiffOn ℝ ∞ (deriv (fun k ↦ regularMoment r 1 k)) (Ioi 2) :=
  (contDiffOn_regularMoment_one r).deriv_of_isOpen isOpen_Ioi (by simp)

/-- Smaller eigenvalue of the `2 × 2` Hessian matrix of `(a, k) ↦ regularMoment r a k`. -/
noncomputable def hessianMinEig (r a k : ℝ) : ℝ :=
  let μ_aa := deriv (deriv (fun a' ↦ regularMoment r a' k)) a
  let μ_ak := deriv (fun k' ↦ deriv (fun a' ↦ regularMoment r a' k') a) k
  let μ_kk := deriv (deriv (fun k' ↦ regularMoment r a k')) k
  ((μ_aa + μ_kk) - sqrt ((μ_aa - μ_kk) ^ 2 + 4 * μ_ak ^ 2)) / 2

/-- Definitional unfolding of `Polygon.hessianMinEig`. -/
theorem hessianMinEig_def (r a k : ℝ) :
    hessianMinEig r a k =
      let μ_aa := deriv (deriv (fun a' ↦ regularMoment r a' k)) a
      let μ_ak := deriv (fun k' ↦ deriv (fun a' ↦ regularMoment r a' k') a) k
      let μ_kk := deriv (deriv (fun k' ↦ regularMoment r a k')) k
      ((μ_aa + μ_kk) - sqrt ((μ_aa - μ_kk) ^ 2 + 4 * μ_ak ^ 2)) / 2 := by rfl

private lemma partial_aa_regularMoment {r a k : ℝ} (ha : 0 < a) :
    deriv (deriv (fun a' ↦ regularMoment r a' k)) a = a ^ (r / 2 - 1) * momentHessianA r k := by
  have hd1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun a' ↦ regularMoment r a' k) ((r / 2 + 1) * x ^ (r /
      2) * regularMoment r 1 k) x := fun x (hx : 0 < x) ↦ (by
    have hev : (fun a' ↦ regularMoment r a' k) =ᶠ[𝓝 x] fun a' : ℝ ↦ a' ^ (r / 2 + 1) *
      regularMoment r 1 k :=
      (by filter_upwards [Ioi_mem_nhds hx] with y hy using regularMoment_eq_mul_one hy); exact
      (((Real.hasDerivAt_rpow_const (p := r / 2 + 1) (Or.inl hx.ne')).mul_const _
      ).congr_of_eventuallyEq hev).congr_deriv (by rw [show r / 2 + 1 - 1 = r / 2 by ring]))
  have hev1 : deriv (fun a' ↦ regularMoment r a' k) =ᶠ[𝓝 a] fun x ↦ (r / 2 + 1) * x ^ (r / 2) *
      regularMoment r 1 k := (by filter_upwards [Ioi_mem_nhds ha] with x hx using (hd1 x hx).deriv)
  have hd2 := (((Real.hasDerivAt_rpow_const (x := a) (p := r / 2) (Or.inl ha.ne')).const_mul
    (r / 2 + 1)).mul_const (regularMoment r 1 k)).congr_of_eventuallyEq hev1
  rw [hd2.deriv, momentHessianA]; ring

private lemma partial_ak_regularMoment {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) : deriv
    (fun k' ↦ deriv (fun a' ↦ regularMoment r a' k') a) k = a ^ (r / 2) * momentHessianB r k := by
  have hd1 : ∀ k' : ℝ, deriv (fun a' ↦ regularMoment r a' k') a = (r / 2 + 1) * a ^ (r / 2) *
      regularMoment r 1 k' := fun k' ↦ (by
    have hev : (fun a' ↦ regularMoment r a' k') =ᶠ[𝓝 a] fun a' : ℝ ↦ a' ^ (r / 2 + 1) *
      regularMoment r 1 k' :=
      (by filter_upwards [Ioi_mem_nhds ha] with y hy using regularMoment_eq_mul_one hy)
    rw [(((Real.hasDerivAt_rpow_const (p := r / 2 + 1) (Or.inl ha.ne')).mul_const _
      ).congr_of_eventuallyEq hev).deriv, show r / 2 + 1 - 1 = r / 2 by ring]); simp_rw [hd1]
  rw [((hasDerivAt_regularMoment_one hr hk).const_mul ((r / 2 + 1) * a ^ (r / 2))).deriv,
    momentHessianB, (hasDerivAt_regularMoment_one hr hk).deriv]; ring

private lemma partial_kk_regularMoment {r a k : ℝ} (ha : 0 < a) : deriv (deriv (fun k' ↦
    regularMoment r a k')) k = a ^ (r / 2 + 1) * momentHessianC r k := by
  rw [show (fun k' ↦ regularMoment r a k') = fun k' ↦ a ^ (r / 2 + 1) * regularMoment r 1 k' from
    funext fun _ ↦ regularMoment_eq_mul_one ha, momentHessianC, show deriv (fun k' ↦ a ^ (r / 2 +
    1) * regularMoment r 1 k') = fun x ↦ a ^ (r / 2 + 1) * deriv (fun k' ↦ regularMoment r 1 k') x
    from funext fun _ ↦ deriv_const_mul_field _, deriv_const_mul_field]

private lemma hessianMinEig_eq_rationalized {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) :
    hessianMinEig r a k = a ^ (r / 2 + 1) * (2 * momentHessianDet r k / ((momentHessianA r k + a ^
    2 * momentHessianC r k) + sqrt ((momentHessianA r k - a ^ 2 * momentHessianC r k) ^ 2 + 4 * a ^
    2 * momentHessianB r k ^ 2))) := by
  rw [hessianMinEig_def]; dsimp only; rw [partial_aa_regularMoment ha, partial_ak_regularMoment hr
    ha hk, partial_kk_regularMoment ha]
  set A := momentHessianA r k; set B := momentHessianB r k; set C := momentHessianC r k
  have hA : 0 < A := mul_pos (by positivity) (regularMoment_pos hr zero_lt_one hk)
  have hC : 0 < C := momentHessianC_pos hr hk
  have hc : 0 < a ^ (r / 2 - 1) := rpow_pos_of_pos ha _; rw [show a ^ (r / 2) = a ^ (r / 2 - 1) * a
    by rw [← rpow_add_one ha.ne']; congr 1; ring, show a ^ (r / 2 + 1) = a ^ (r / 2 - 1) * a ^ 2
    by rw [← rpow_natCast a 2, ← rpow_add ha]; congr 1; push_cast; ring, show (a ^ (r / 2 - 1) * A
    - a ^ (r / 2 - 1) * a ^ 2 * C) ^ 2 + 4 * (a ^ (r / 2 - 1) * a * B) ^ 2 = (a ^ (r / 2 - 1)) ^ 2
    * ((A - a ^ 2 * C) ^ 2 + 4 * a ^ 2 * B ^ 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    hc.le]; set S := sqrt ((A - a ^ 2 * C) ^ 2 + 4 * a ^ 2 * B ^ 2)
  have hS_sq : S ^ 2 = (A - a ^ 2 * C) ^ 2 + 4 * a ^ 2 * B ^ 2 := sq_sqrt (by positivity)
  have hden_pos : 0 < (A + a ^ 2 * C) + S := (by positivity); rw [show momentHessianDet r k = A * C
    - B ^ 2 from rfl]; field_simp [hden_pos.ne', hc.ne']; linear_combination -hS_sq

/-- Strict positivity of `Polygon.hessianMinEig` on `(0, ∞) × (2, ∞)` for `0 < r`. -/
theorem hessianMinEig_pos {r a k : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 2 < k) :
    0 < hessianMinEig r a k := by
  rw [hessianMinEig_eq_rationalized hr ha hk]
  have hA : 0 < momentHessianA r k := mul_pos (by positivity) (regularMoment_pos hr zero_lt_one hk)
  have hC : 0 < momentHessianC r k := momentHessianC_pos hr hk
  have hD : 0 < momentHessianDet r k := momentHessianDet_pos hr hk
  have hapow : 0 < a ^ (r / 2 + 1) := rpow_pos_of_pos ha _; positivity

/-- **Uniform Hessian minimum-eigenvalue scaling**: on `(0, ε_K) × [3, K]`, `hessianMinEig r a k`
is uniformly comparable to `a ^ (r / 2 + 1)`. -/
theorem exists_hessianMinEig_bounds {r K : ℝ} (hr : 0 < r) (hK : 3 ≤ K) : ∃ ε_K > 0, ∃ C_K > 0, ∃
    C_K' > 0, ∀ a ∈ Ioo 0 ε_K, ∀ k ∈ Icc 3 K, C_K * a ^ (r / 2 + 1) ≤ hessianMinEig r a k ∧
    hessianMinEig r a k ≤ C_K' * a ^ (r / 2 + 1) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 3 K
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_ne : S.Nonempty := ⟨(0, 3), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hK⟩⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ 2 * momentHessianDet r p.2 / ((momentHessianA r p.2 + p.1 ^ 2 *
    momentHessianC r p.2) + sqrt ((momentHessianA r p.2 - p.1 ^ 2 * momentHessianC r p.2) ^ 2 + 4 *
    p.1 ^ 2 * momentHessianB r p.2 ^ 2))
  have hm : MapsTo Prod.snd S (Ioi 2) := fun p hp ↦ mem_Ioi.mpr (by linarith [hp.2.1])
  have hC_cd : ContDiffOn ℝ ∞ (deriv (deriv (fun k ↦ regularMoment r 1 k))) (Ioi 2) :=
    (contDiffOn_deriv_regularMoment_one r).deriv_of_isOpen isOpen_Ioi (by simp)
  have hA_s : ContinuousOn (fun p : ℝ × ℝ ↦ momentHessianA r p.2) S := ((continuousOn_const (c :=
    (r / 2 + 1) * (r / 2))).mul (contDiffOn_regularMoment_one r).continuousOn).comp
    continuousOn_snd hm
  have hB_s : ContinuousOn (fun p : ℝ × ℝ ↦ momentHessianB r p.2) S := ((continuousOn_const (c := r
    / 2 + 1)).mul (contDiffOn_deriv_regularMoment_one r).continuousOn).comp continuousOn_snd hm
  have hC_s : ContinuousOn (fun p : ℝ × ℝ ↦ momentHessianC r p.2) S := hC_cd.continuousOn.comp
    continuousOn_snd hm; have hden_pos : ∀ p ∈ S, 0 < (momentHessianA r p.2 + p.1 ^ 2 *
                             momentHessianC r p.2) + sqrt ((momentHessianA r p.2 - p.1 ^ 2 *
                             momentHessianC r p.2) ^ 2 + 4 * p.1 ^ 2 * momentHessianB r p.2 ^ 2) :=
                             fun p hp ↦ (by
                           have hA : 0 < momentHessianA r p.2 := mul_pos (by positivity)
                             (regularMoment_pos hr zero_lt_one (hm hp))
                           have hC : 0 < momentHessianC r p.2 := momentHessianC_pos hr (hm hp);
                             positivity)
  have hφ_cont : ContinuousOn φ S := (continuousOn_const.mul ((hA_s.mul hC_s).sub (hB_s.pow
    2))).div ((hA_s.add ((continuousOn_fst.pow 2).mul hC_s)).add
    (Real.continuous_sqrt.comp_continuousOn (((hA_s.sub ((continuousOn_fst.pow 2).mul hC_s)).pow
    2).add ((continuousOn_const.mul (continuousOn_fst.pow 2)).mul (hB_s.pow 2))))) fun p hp ↦
    (hden_pos p hp).ne'; obtain ⟨p_min, hp_min, hmin⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont
  obtain ⟨p_max, hp_max, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hφ_cont
  have hφ_pos : ∀ p ∈ S, 0 < φ p := fun p hp ↦ div_pos (mul_pos two_pos (momentHessianDet_pos hr
    (hm hp))) (hden_pos p hp); refine ⟨1, zero_lt_one, φ p_min, hφ_pos p_min hp_min, φ p_max,
    hφ_pos p_max hp_max, ?_⟩; intro a ha k hk; have hp : (a, k) ∈ S := ⟨⟨ha.1.le, ha.2.le⟩, hk⟩
  rw [hessianMinEig_eq_rationalized hr ha.1 (hm hp), show a ^ (r / 2 + 1) * φ (a, k) = φ (a, k) * a
    ^ (r / 2 + 1) by ring]; have hapow : 0 ≤ a ^ (r / 2 + 1) := rpow_nonneg ha.1.le _; exact
    ⟨mul_le_mul_of_nonneg_right (hmin hp) hapow, mul_le_mul_of_nonneg_right (hmax hp) hapow⟩

private lemma quad_form_ge_minEig (u v w x y : ℝ) : (((u + w) - sqrt ((u - w) ^ 2 + 4 * v ^ 2)) /
    2) * (x ^ 2 + y ^ 2) ≤ u * x ^ 2 + 2 * v * x * y + w * y ^ 2 := by
  set S := sqrt ((u - w) ^ 2 + 4 * v ^ 2); have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = (u - w) ^ 2 + 4 * v ^ 2 := sq_sqrt (by positivity)
  have hSuw_nn : 0 ≤ S + (u - w) := (by
    linarith [Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg v] : (-(u - w)) ^ 2 ≤ (u - w) ^ 2 + 4 * v ^ 2)])
  suffices h : 0 ≤ (S + (u - w)) * x ^ 2 + 4 * v * x * y + (S - (u - w)) * y ^ 2 by linarith
  rcases eq_or_lt_of_le hSuw_nn with h0 | hpos
  · have hv0 : v = 0 := by nlinarith [hS_sq, sq_nonneg v]
    rw [← h0, hv0, show S - (u - w) = 2 * S by linarith]; nlinarith [hS_nn, sq_nonneg y]
  · have hprod : (S + (u - w)) * ((S + (u - w)) * x ^ 2 + 4 * v * x * y +
        (S - (u - w)) * y ^ 2) = ((S + (u - w)) * x + 2 * v * y) ^ 2 := by
      linear_combination y ^ 2 * hS_sq
    exact nonneg_of_mul_nonneg_right (by rw [hprod]; positivity) hpos

private lemma hasDerivAt_segment_regularMoment {r a₀ k₀ da dk t : ℝ} (hr : 0 < r)
    (ha : 0 < a₀ + t * da) (hk : 2 < k₀ + t * dk) :
    let a_t := a₀ + t * da; let k_t := k₀ + t * dk
    HasDerivAt (fun s ↦ regularMoment r (a₀ + s * da) (k₀ + s * dk))
      ((r / 2 + 1) * a_t ^ (r / 2) * regularMoment r 1 k_t * da +
        a_t ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) k_t * dk) t := by
  intro a_t k_t
  have hd_a : HasDerivAt (fun s ↦ a₀ + s * da) da t := (by
    simpa using ((hasDerivAt_id t).mul_const da).const_add a₀)
  have hd_k : HasDerivAt (fun s ↦ k₀ + s * dk) dk t := (by
    simpa using ((hasDerivAt_id t).mul_const dk).const_add k₀)
  have hd_pow : HasDerivAt (fun s ↦ (a₀ + s * da) ^ (r / 2 + 1)) ((r / 2 + 1) * a_t ^ (r / 2) * da)
    t := (hd_a.rpow_const (p := r / 2 + 1) (Or.inl ha.ne')).congr_deriv
    (by rw [show r / 2 + 1 - 1 = r / 2 by ring]; ring)
  have hd_M : HasDerivAt (fun s ↦ regularMoment r 1 (k₀ + s * dk)) (deriv (fun x ↦ regularMoment r
      1 x) k_t * dk) t := (by rw [(hasDerivAt_regularMoment_one hr hk).deriv]; exact
                                (hasDerivAt_regularMoment_one hr hk).comp t hd_k)
  have hev : (fun s ↦ regularMoment r (a₀ + s * da) (k₀ + s * dk)) =ᶠ[𝓝 t] fun s ↦ (a₀ + s * da) ^
      (r / 2 + 1) * regularMoment r 1 (k₀ + s * dk) := (by
    filter_upwards [hd_a.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha)] with s hs using
      regularMoment_eq_mul_one hs)
  exact ((hd_pow.mul hd_M).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_segment_deriv1 {r a₀ k₀ da dk t : ℝ} (hr : 0 < r)
    (ha : 0 < a₀ + t * da) (hk : 2 < k₀ + t * dk) :
    let a_t := a₀ + t * da; let k_t := k₀ + t * dk
    let μ_aa := deriv (deriv (fun a' ↦ regularMoment r a' k_t)) a_t
    let μ_ak := deriv (fun k' ↦ deriv (fun a' ↦ regularMoment r a' k') a_t) k_t
    let μ_kk := deriv (deriv (fun k' ↦ regularMoment r a_t k')) k_t
    HasDerivAt (fun s ↦ (r / 2 + 1) * (a₀ + s * da) ^ (r / 2) * regularMoment r 1 (k₀ + s * dk) *
        da + (a₀ + s * da) ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) (k₀ + s * dk) * dk)
        (μ_aa * da ^ 2 + 2 * μ_ak * da * dk + μ_kk * dk ^ 2) t := by
  intro a_t k_t μ_aa μ_ak μ_kk
  have hd_a : HasDerivAt (fun s ↦ a₀ + s * da) da t := (by
    simpa using ((hasDerivAt_id t).mul_const da).const_add a₀)
  have hd_k : HasDerivAt (fun s ↦ k₀ + s * dk) dk t := (by
    simpa using ((hasDerivAt_id t).mul_const dk).const_add k₀)
  have hd_pow1 : HasDerivAt (fun s ↦ (r / 2 + 1) * (a₀ + s * da) ^ (r / 2))
      ((r / 2 + 1) * (r / 2) * a_t ^ (r / 2 - 1) * da) t :=
    ((hd_a.rpow_const (p := r / 2) (Or.inl ha.ne')).const_mul (r / 2 + 1)).congr_deriv (by ring)
  have hd_pow2 : HasDerivAt (fun s ↦ (a₀ + s * da) ^ (r / 2 + 1)) ((r / 2 + 1) * a_t ^ (r / 2) *
    da) t := (hd_a.rpow_const (p := r / 2 + 1) (Or.inl ha.ne')).congr_deriv
    (by rw [show r / 2 + 1 - 1 = r / 2 by ring]; ring)
  have hd_M : HasDerivAt (fun s ↦ regularMoment r 1 (k₀ + s * dk)) (deriv (fun x ↦ regularMoment r
      1 x) k_t * dk) t := (by rw [(hasDerivAt_regularMoment_one hr hk).deriv]; exact
                                (hasDerivAt_regularMoment_one hr hk).comp t hd_k)
  let dM : ℝ → ℝ := deriv (fun x ↦ regularMoment r 1 x)
  have hdM_diff : DifferentiableAt ℝ dM (k₀ + t * dk) := ((contDiffOn_deriv_regularMoment_one
    r).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hk)
  have hd_dM : HasDerivAt (fun s ↦ dM (k₀ + s * dk)) (deriv dM k_t * dk) t := (by
    change HasDerivAt (dM ∘ fun s ↦ k₀ + s * dk) (deriv dM (k₀ + t * dk) * dk) t; exact
      hdM_diff.hasDerivAt.comp t hd_k); refine (((hd_pow1.mul hd_M).mul_const da).add ((hd_pow2.mul
    hd_dM).mul_const dk)).congr_deriv ?_; dsimp only [μ_aa, μ_ak, μ_kk, dM]
  rw [partial_aa_regularMoment ha, partial_ak_regularMoment hr ha hk, partial_kk_regularMoment ha,
    momentHessianA, momentHessianB, momentHessianC]; ring

private lemma regularMoment_ge_linear_add_quad {r a₀ k₀ a₁ k₁ c : ℝ} (hr : 0 < r) (hp₀ : 0 < a₀ ∧ 2
    < k₀) (hp₁ : 0 < a₁ ∧ 2 < k₁) (hc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ hessianMinEig r ((1 - t) * a₀ + t
    * a₁) ((1 - t) * k₀ + t * k₁)) : regularMoment r a₀ k₀ + (((r / 2 + 1) * a₀ ^ (r / 2) *
    regularMoment r 1 k₀) * (a₁ - a₀) + (a₀ ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) k₀)
    * (k₁ - k₀)) + (1 / 2) * c * ((a₁ - a₀) ^ 2 + (k₁ - k₀) ^ 2) ≤ regularMoment r a₁ k₁ := by
  let da := a₁ - a₀; let dk := k₁ - k₀; let C := c * (da ^ 2 + dk ^ 2)
  have hseg1 : ∀ t : ℝ, a₀ + t * da = (1 - t) * a₀ + t * a₁ := fun t ↦ (by dsimp [da]; ring)
  have hseg2 : ∀ t : ℝ, k₀ + t * dk = (1 - t) * k₀ + t * k₁ := fun t ↦ (by dsimp [dk]; ring)
  have hdom : Convex ℝ (Ioi (0 : ℝ) ×ˢ Ioi (2 : ℝ)) := (convex_Ioi 0).prod (convex_Ioi 2)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 0 < a₀ + t * da ∧ 2 < k₀ + t * dk := fun t ht ↦ (by
    have hpt := hdom (show (a₀, k₀) ∈ Ioi 0 ×ˢ Ioi 2 from hp₀) (show (a₁, k₁) ∈ Ioi 0 ×ˢ Ioi 2 from
      hp₁) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t); simpa [Prod.smul_mk, smul_eq_mul, ←
      hseg1 t, ← hseg2 t] using hpt)
  let q : ℝ → ℝ := fun t ↦ regularMoment r (a₀ + t * da) (k₀ + t * dk) - (1 / 2) * C * t ^ 2
  let dq : ℝ → ℝ := fun t ↦
    ((r / 2 + 1) * (a₀ + t * da) ^ (r / 2) * regularMoment r 1 (k₀ + t * dk) * da +
      (a₀ + t * da) ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) (k₀ + t * dk) * dk) - C * t
  have hq_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt q (dq t) t := fun t ht ↦
    (hasDerivAt_segment_regularMoment hr (hmem t ht).1 (hmem t ht).2).sub
      (((hasDerivAt_pow 2 t).const_mul ((1 / 2) * C)).congr_deriv (by ring))
  have hdq_d : ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt dq v t := fun t ht ↦ (by
    have hd2 := (hasDerivAt_segment_deriv1 hr (hmem t ht).1 (hmem t ht).2).sub (((hasDerivAt_id
      t).const_mul C).congr_deriv (mul_one C)); refine ⟨_, ?_, hd2⟩
    have hc_t : c ≤ hessianMinEig r (a₀ + t * da) (k₀ + t * dk) := (by
      rw [hseg1 t, hseg2 t]; exact hc t ht)
    have hle := le_trans (mul_le_mul_of_nonneg_right hc_t (by positivity)) (quad_form_ge_minEig _ _
      _ da dk); dsimp [C] at hle ⊢; linarith)
  have hdq_mono : MonotoneOn dq (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hdq_d t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun t ht ↦
        (hdq_d t ⟨ht.1.le, ht.2.le⟩).choose_spec.2.differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro t ht; rw [(hdq_d t ⟨ht.1.le, ht.2.le⟩).choose_spec.2.deriv]
    exact (hdq_d t ⟨ht.1.le, ht.2.le⟩).choose_spec.1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope q dq zero_lt_one (fun t ht ↦ (hq_d t
    ht).continuousAt.continuousWithinAt) (fun t ht ↦ hq_d t ⟨ht.1.le, ht.2.le⟩)
  have hdq_le : dq 0 ≤ dq ξ := hdq_mono ⟨le_rfl, zero_le_one⟩ ⟨hξ.1.le, hξ.2.le⟩ hξ.1.le
  have hq1 : q 1 = regularMoment r a₁ k₁ - (1 / 2) * C := (by
    simp only [q, da, dk, one_mul, one_pow, mul_one, add_sub_cancel])
  have hq0 : q 0 = regularMoment r a₀ k₀ := (by simp [q])
  have hdq0 : dq 0 = ((r / 2 + 1) * a₀ ^ (r / 2) * regularMoment r 1 k₀) * da +
      (a₀ ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) k₀) * dk := by simp [dq]
  rw [sub_zero, div_one] at hξ_eq; dsimp [C, da, dk] at hq1 hdq0
  linarith [hξ_eq, hdq_le, hq1, hq0, hdq0]

/-- Joint convexity of `(a, k) ↦ regularMoment r a k` on `(0, ∞) × (2, ∞)` for `0 < r`. -/
theorem convexOn_regularMoment_Ioi {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ (Ioi 0 ×ˢ Ioi 2) (fun p : ℝ × ℝ ↦ regularMoment r p.1 p.2) := by
  have hdom : Convex ℝ (Ioi (0 : ℝ) ×ˢ Ioi (2 : ℝ)) := (convex_Ioi 0).prod (convex_Ioi 2); refine
    ⟨hdom, fun p₀ hp₀ p₁ hp₁ w₀ w₁ hw₀ hw₁ hw ↦ ?_⟩
  let pm := w₀ • p₀ + w₁ • p₁; have hpm : pm ∈ Ioi (0 : ℝ) ×ˢ Ioi (2 : ℝ) := hdom hp₀ hp₁ hw₀ hw₁
    hw; have h0 := regularMoment_ge_linear_add_quad hr hpm hp₀ (c := 0) fun t ht ↦ (by
          have hpt := hdom hpm hp₀ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t); exact
            (hessianMinEig_pos hr hpt.1 hpt.2).le); have h1 := regularMoment_ge_linear_add_quad hr
                                                        hpm hp₁ (c := 0) fun t ht ↦ (by
                                                      have hpt := hdom hpm hp₁ (sub_nonneg.mpr
                                                        ht.2) ht.1 (sub_add_cancel 1 t); exact
                                                        (hessianMinEig_pos hr hpt.1 hpt.2).le)
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 hw₀) (mul_le_mul_of_nonneg_left h1 hw₁)
  have hda : w₀ * (p₀.1 - pm.1) + w₁ * (p₁.1 - pm.1) = 0 := (by
    simp only [pm, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -(w₀ * p₀.1 + w₁ * p₁.1) * hw)
  have hdk : w₀ * (p₀.2 - pm.2) + w₁ * (p₁.2 - pm.2) = 0 := (by
    simp only [pm, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination -(w₀ * p₀.2 + w₁ * p₁.2) * hw)
  simp only [mul_zero, zero_mul, add_zero] at hcomb
  dsimp only [smul_eq_mul]
  linarith [hcomb, congrArg (· * regularMoment r pm.1 pm.2) hw,
    congrArg (((r / 2 + 1) * pm.1 ^ (r / 2) * regularMoment r 1 pm.2) * ·) hda,
    congrArg ((pm.1 ^ (r / 2 + 1) * deriv (fun x ↦ regularMoment r 1 x) pm.2) * ·) hdk]

/-- Joint convexity of `(a, k) ↦ regularMoment r a k` on `(0, ∞) × [3, ∞)` for `0 < r`. -/
theorem convexOn_regularMoment {r : ℝ} (hr : 0 < r) : ConvexOn ℝ (Ioi 0 ×ˢ Ici 3) (fun p : ℝ × ℝ ↦
  regularMoment r p.1 p.2) := (convexOn_regularMoment_Ioi hr).subset (fun _ hp ↦ ⟨hp.1, mem_Ioi.mpr
  (by linarith [mem_Ici.mp hp.2])⟩) ((convex_Ioi 0).prod (convex_Ici 3))

/-- Perspective convexity of `(u, t) ↦ t * regularMoment r (u / t) (1 / t)` on
`(0, ∞) × (0, 1 / 2)` for `0 < r`. -/
theorem convexOn_perspective_regularMoment {r : ℝ} (hr : 0 < r) : ConvexOn ℝ (Ioi 0 ×ˢ Ioo 0 (1 /
    2)) (fun p : ℝ × ℝ ↦ p.2 * regularMoment r (p.1 / p.2) (1 / p.2)) := by
  have hconv := convexOn_regularMoment_Ioi hr; refine ⟨(convex_Ioi 0).prod (convex_Ioo 0 (1 / 2)),
    fun p₀ hp₀ p₁ hp₁ w₀ w₁ hw₀ hw₁ hw ↦ ?_⟩
  have ht₀ : 0 < p₀.2 := hp₀.2.1; have ht₁ : 0 < p₁.2 := hp₁.2.1; set T := w₀ * p₀.2 + w₁ * p₁.2
  have hT : 0 < T := by
    rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos
    · dsimp [T]; rw [zero_mul, zero_add, show w₁ = 1 by linarith, one_mul]; exact ht₁
    · exact add_pos_of_pos_of_nonneg (mul_pos hw₀_pos ht₀) (mul_nonneg hw₁ ht₁.le)
  let α := w₀ * p₀.2 / T; let β := w₁ * p₁.2 / T
  have hz₀ : (p₀.1 / p₀.2, 1 / p₀.2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (2 : ℝ) := ⟨div_pos hp₀.1 ht₀,
    (lt_div_iff₀ ht₀).mpr (by linarith [hp₀.2.2])⟩
  have hz₁ : (p₁.1 / p₁.2, 1 / p₁.2) ∈ Ioi (0 : ℝ) ×ˢ Ioi (2 : ℝ) := ⟨div_pos hp₁.1 ht₁,
    (lt_div_iff₀ ht₁).mpr (by linarith [hp₁.2.2])⟩
  have hmul := mul_le_mul_of_nonneg_left (hconv.2 hz₀ hz₁ (div_nonneg (mul_nonneg hw₀ ht₀.le)
    hT.le) (div_nonneg (mul_nonneg hw₁ ht₁.le) hT.le) (by rw [← add_div, div_self hT.ne'])) hT.le
  have h1 : α * (p₀.1 / p₀.2) + β * (p₁.1 / p₁.2) = (w₀ * p₀.1 + w₁ * p₁.1) / T := (by
    dsimp [α, β]; field_simp [ht₀.ne', ht₁.ne', hT.ne'])
  have h2 : α * (1 / p₀.2) + β * (1 / p₁.2) = 1 / T := (by
    dsimp [α, β]; rw [show w₀ * p₀.2 / T * (1 / p₀.2) + w₁ * p₁.2 / T * (1 / p₁.2) = (w₀ + w₁) / T
      by field_simp [ht₀.ne', ht₁.ne', hT.ne'], hw])
  have h3 : T * (α * regularMoment r (p₀.1 / p₀.2) (1 / p₀.2) + β * regularMoment r (p₁.1 / p₁.2)
    (1 / p₁.2)) = w₀ * (p₀.2 * regularMoment r (p₀.1 / p₀.2) (1 / p₀.2)) + w₁ * (p₁.2 *
    regularMoment r (p₁.1 / p₁.2) (1 / p₁.2)) := (by dsimp [α, β]; field_simp [hT.ne']); simp
    only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmul ⊢; rw [h1, h2] at hmul; exact
    hmul.trans_eq h3

/-- **Second-order Taylor lower bound for finite sums of `Polygon.regularMoment`** around the
empirical mean `(ā, k̄)` in `[a_min, a_max] × [3, K]`. -/
theorem sum_regularMoment_ge_add_quad {ι : Type*} [Fintype ι] [Nonempty ι]
    {r a_min a_max K : ℝ} (hr : 0 < r) (ha_min : 0 < a_min)
    {a k : ι → ℝ} (ha : ∀ i, a i ∈ Icc a_min a_max) (hk : ∀ i, k i ∈ Icc 3 K) :
    let a_bar := (∑ i, a i) / Fintype.card ι; let k_bar := (∑ i, k i) / Fintype.card ι
    let lam_inf := sInf ((fun p : ℝ × ℝ ↦ hessianMinEig r p.1 p.2) '' (Icc a_min a_max ×ˢ Icc 3 K))
    (Fintype.card ι : ℝ) * regularMoment r a_bar k_bar + (1 / 2) * lam_inf * ∑ i, ((a i - a_bar) ^
        2 + (k i - k_bar) ^ 2) ≤ ∑ i, regularMoment r (a i) (k i) := by
  intro a_bar k_bar lam_inf
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have ha_bar : a_bar ∈ Icc a_min a_max := ⟨(le_div_iff₀ hcard_pos).mpr
    (by simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (ha i).1),
    (div_le_iff₀ hcard_pos).mpr
    (by simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (ha i).2)⟩
  have hk_bar : k_bar ∈ Icc 3 K := ⟨(le_div_iff₀ hcard_pos).mpr
    (by simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hk i).1),
    (div_le_iff₀ hcard_pos).mpr
    (by simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hk i).2)⟩
  let S : Set (ℝ × ℝ) := Icc a_min a_max ×ˢ Icc 3 K
  have hS_conv : Convex ℝ S := (convex_Icc a_min a_max).prod (convex_Icc 3 K)
  have hmS : MapsTo Prod.snd S (Ioi 2) := fun p hp ↦ mem_Ioi.mpr (by linarith [hp.2.1])
  have hbdd : BddBelow ((fun p : ℝ × ℝ ↦ hessianMinEig r p.1 p.2) '' S) :=
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hessianMinEig_pos hr (lt_of_lt_of_le ha_min hp.1.1)
      (hmS hp)).le⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ regularMoment_ge_linear_add_quad (a₀
    := a_bar) (k₀ := k_bar) (a₁ := a i) (k₁ := k i) (c := lam_inf) hr ⟨lt_of_lt_of_le ha_min
    ha_bar.1, by linarith [hk_bar.1]⟩ ⟨lt_of_lt_of_le ha_min (ha i).1, by linarith [(hk i).1]⟩ fun
    t ht ↦ csInf_le hbdd ⟨(1 - t) • (a_bar, k_bar) + t • (a i, k i), hS_conv ⟨ha_bar, hk_bar⟩ ⟨ha
    i, hk i⟩ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), by simp [Prod.smul_mk, smul_eq_mul]⟩
  have hsum_da : ∑ i : ι, (a i - a_bar) = 0 := (by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [a_bar];
      field_simp [hcard_pos.ne']; ring)
  have hsum_dk : ∑ i : ι, (k i - k_bar) = 0 := (by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [k_bar];
      field_simp [hcard_pos.ne']; ring); simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_da, hsum_dk, mul_zero, add_zero] at hsum
  rwa [← Finset.sum_add_distrib] at hsum

end Polygon
