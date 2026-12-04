/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.DistortionCoefficient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volume Distortion Coefficient Comparison (`σ ≤ τ`)

Proves the pointwise comparison `TauCeti.distortionSigma K N t θ ≤ TauCeti.distortionTau K N t θ`
for all real parameters `K, θ : ℝ`, `N ≥ 1`, and `t ∈ [0, 1]`, covering both spherical (`K > 0`)
and hyperbolic (`K < 0`) regimes via convexity/concavity of `u ↦ log(sin(t u) / sin u)` and
`v ↦ log(sinh(t v) / sinh v)` in `u²` and `v²`, together with boundary equality and strict
separation checks. Proved under standard Lean axioms.

## Main results

Inside `PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop`:

- `distortionSigma_le_distortionTau`: pointwise inequality
  `σ_{K, N}^{(t)}(θ) ≤ τ_{K, N}^{(t)}(θ)` for `N ≥ 1` and `t ∈ [0, 1]`.
- `distortionSigma_eq_distortionTau_zero_curvature`: equality at zero curvature `K = 0`.

## References

* K.-T. Sturm, *On the geometry of metric measure spaces. II*, Acta Math. **196** (2006),
  133–177, doi:10.1007/s11511-006-0003-7.
* J. Lott and C. Villani, *Ricci curvature for metric-measure spaces via optimal transport*,
  Ann. of Math. **169** (2009), 903–991, doi:10.4007/annals.2009.169.903.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin–Heidelberg, 2009, doi:10.1007/978-3-540-71050-9.
-/

public section

open Filter Set Topology
open scoped ENNReal Real

namespace PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop

private theorem mono_of_deriv {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ interior s, 0 ≤ f' x) :
    MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hd y (interior_subset hy)).hasDerivWithinAt) hnn

private theorem nonneg_of_second_deriv {f f' f'' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : (0 : ℝ) ∈ s) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hd1 : ∀ x ∈ s, HasDerivAt f (f' x) x) (hd2 : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hmem0 : ∀ y ∈ interior s, 0 ≤ y) (hnn : ∀ x ∈ interior s, 0 ≤ f'' x)
    {x : ℝ} (hx : x ∈ s) (hx0 : 0 ≤ x) : 0 ≤ f x :=
  hf0 ▸ (mono_of_deriv hs hd1 fun y hy ↦
    hf'0 ▸ mono_of_deriv hs hd2 hnn h0 (interior_subset hy) (hmem0 y hy)) h0 hx hx0

private noncomputable def sphAux (x : ℝ) : ℝ := x * Real.tan x + Real.sin x ^ 2 - 2 * x ^ 2

private theorem sphAux_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x < Real.pi / 2) : 0 ≤ sphAux x := by
  let d : ℝ → ℝ := fun y ↦ Real.tan y + y / Real.cos y ^ 2 + 2 * Real.sin y * Real.cos y - 4 * y
  have hcos {y : ℝ} (hy : y ∈ Ico (0 : ℝ) (Real.pi / 2)) : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩
  refine nonneg_of_second_deriv (convex_Ico 0 (Real.pi / 2)) ⟨le_rfl, Real.pi_div_two_pos⟩
    (f' := d) (f'' := fun y ↦ 2 * Real.sin y / Real.cos y ^ 3 * (y - Real.sin (4 * y) / 4))
    (by simp [sphAux]) (by simp [d]) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ (interior_subset hy).1) (fun y hy ↦ ?_) ⟨hx0, hxpi⟩ hx0
  · refine ((((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_tan (hcos hy).ne')).fun_add
      ((Real.hasDerivAt_sin y).fun_pow 2)).fun_sub
      (((hasDerivAt_id' y).fun_pow 2).const_mul 2)).congr_deriv ?_
    dsimp [d]; norm_num; field_simp [(hcos hy).ne']; ring
  · have hc := (hcos hy).ne'
    refine ((((Real.hasDerivAt_tan hc).fun_add ((hasDerivAt_id' y).fun_div
      ((Real.hasDerivAt_cos y).fun_pow 2) (pow_ne_zero 2 hc))).fun_add
      (((Real.hasDerivAt_sin y).const_mul 2).fun_mul (Real.hasDerivAt_cos y))).fun_sub
      ((hasDerivAt_id' y).const_mul 4)).congr_deriv ?_
    rw [show 4 * y = 2 * (2 * y) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul']
    have hs2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
    have hs4 : Real.sin y ^ 4 = (1 - Real.cos y ^ 2) ^ 2 := by
      linear_combination (Real.sin y ^ 2 + 1 - Real.cos y ^ 2) * hs2
    norm_num; field_simp [hc]; ring_nf; rw [hs2, hs4]; ring
  · rw [interior_Ico] at hy
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, Real.pi_pos])
    have hc := hcos ⟨hy.1.le, hy.2⟩
    exact mul_nonneg (by positivity) (by linarith [Real.sin_le (by linarith [hy.1] : 0 ≤ 4 * y)])

private noncomputable def sphF (x : ℝ) : ℝ :=
  x ^ 2 / Real.sin x ^ 2 + x * Real.cos x / Real.sin x

private theorem monotoneOn_sphF : MonotoneOn sphF (Ioo 0 Real.pi) := by
  refine mono_of_deriv (convex_Ioo 0 Real.pi) (f' := fun x ↦ (x * Real.sin x +
    Real.sin x ^ 2 * Real.cos x - 2 * x ^ 2 * Real.cos x) / Real.sin x ^ 3)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hs := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    refine ((((hasDerivAt_id' x).fun_pow 2).fun_div ((Real.hasDerivAt_sin x).fun_pow 2)
      (pow_ne_zero 2 hs)).fun_add (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)).fun_div
      (Real.hasDerivAt_sin x) hs)).congr_deriv ?_
    have hsq : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    norm_num; field_simp [hs]; ring_nf; rw [hsq]; ring
  · rw [interior_Ioo] at hx; have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    refine div_nonneg ?_ (pow_nonneg hsin.le 3)
    by_cases hlt : x < Real.pi / 2
    · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hlt⟩
      rw [show x * Real.sin x + Real.sin x ^ 2 * Real.cos x - 2 * x ^ 2 * Real.cos x =
        Real.cos x * sphAux x by unfold sphAux; rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne']]
      exact mul_nonneg hc.le (sphAux_nonneg hx.1.le hlt)
    · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hlt)
        (by linarith [hx.2, Real.pi_pos])
      have hsq : Real.sin x ^ 2 ≤ 2 * x ^ 2 := by nlinarith [Real.sin_le hx.1.le, hsin.le]
      nlinarith [mul_nonneg hx.1.le hsin.le, mul_nonneg (neg_nonneg.mpr hc) (sub_nonneg.mpr hsq)]

private noncomputable def sphPhi (t u : ℝ) : ℝ :=
  (t * Real.cos (t * u) / Real.sin (t * u) - Real.cos u / Real.sin u) / u

private theorem monotoneOn_sphPhi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    MonotoneOn (sphPhi t) (Ioo 0 Real.pi) := by
  refine mono_of_deriv (convex_Ioo 0 Real.pi) (f' := fun u ↦ (sphF u - sphF (t * u)) / u ^ 3)
    (fun u hu ↦ ?_) fun u hu ↦ ?_
  · have htu : t * u ∈ Ioo 0 Real.pi :=
      ⟨mul_pos ht0 hu.1, (mul_lt_of_lt_one_left hu.1 ht1).trans hu.2⟩
    have hsu := (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'
    have hstu := (Real.sin_pos_of_pos_of_lt_pi htu.1 htu.2).ne'
    have hctu := (((Real.hasDerivAt_cos (t * u)).comp u
      ((hasDerivAt_id' u).const_mul t)).const_mul t).fun_div
        ((Real.hasDerivAt_sin (t * u)).comp u ((hasDerivAt_id' u).const_mul t)) hstu
    refine ((hctu.fun_sub ((Real.hasDerivAt_cos u).fun_div (Real.hasDerivAt_sin u) hsu)).fun_div
      (hasDerivAt_id' u) hu.1.ne').congr_deriv ?_; unfold sphF
    have h1 : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.cos_sq_add_sin_sq u]
    have h2 : Real.cos (t * u) ^ 2 = 1 - Real.sin (t * u) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (t * u)]
    simp only [Function.comp_apply]; field_simp [hu.1.ne', hsu, hstu]; simp only [h1, h2]; ring
  · rw [interior_Ioo] at hu
    exact div_nonneg (sub_nonneg.mpr (monotoneOn_sphF
      ⟨mul_pos ht0 hu.1, (mul_lt_of_lt_one_left hu.1 ht1).trans hu.2⟩ hu
      (mul_le_of_le_one_left hu.1.le ht1.le))) (pow_nonneg hu.1.le 3)

private theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq x]

private noncomputable def hypAux (x : ℝ) : ℝ := x * Real.tanh x + Real.sinh x ^ 2 - 2 * x ^ 2

private theorem hypAux_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ hypAux x := by
  let d : ℝ → ℝ := fun y ↦ Real.tanh y + y / Real.cosh y ^ 2 + 2 * Real.sinh y * Real.cosh y - 4 * y
  refine nonneg_of_second_deriv (convex_Ici 0) (mem_Ici.mpr le_rfl) (f' := d)
    (f'' := fun y ↦ 2 * Real.sinh y / Real.cosh y ^ 3 * (Real.sinh (4 * y) / 4 - y))
    (by simp [hypAux]) (by simp [d]) (fun y _ ↦ ?_) (fun y _ ↦ ?_)
    (fun y hy ↦ mem_Ici.mp (interior_subset hy)) (fun y hy ↦ ?_) (mem_Ici.mpr hx0) hx0
  · refine ((((hasDerivAt_id' y).fun_mul (hasDerivAt_tanh y)).fun_add
      ((Real.hasDerivAt_sinh y).fun_pow 2)).fun_sub
      (((hasDerivAt_id' y).fun_pow 2).const_mul 2)).congr_deriv ?_
    dsimp [d]; norm_num; field_simp [(Real.cosh_pos y).ne']; ring
  · have hc : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    refine ((((hasDerivAt_tanh y).fun_add ((hasDerivAt_id' y).fun_div
      ((Real.hasDerivAt_cosh y).fun_pow 2) (pow_ne_zero 2 hc))).fun_add
      (((Real.hasDerivAt_sinh y).const_mul 2).fun_mul (Real.hasDerivAt_cosh y))).fun_sub
      ((hasDerivAt_id' y).const_mul 4)).congr_deriv ?_
    rw [show 4 * y = 2 * (2 * y) by ring, Real.sinh_two_mul, Real.sinh_two_mul, Real.cosh_two_mul]
    have hs2 : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq y]
    have hs4 : Real.sinh y ^ 4 = (Real.cosh y ^ 2 - 1) ^ 2 := by
      linear_combination (Real.sinh y ^ 2 + Real.cosh y ^ 2 - 1) * hs2
    norm_num; field_simp [hc]; ring_nf; rw [hs2, hs4]; ring
  · rw [interior_Ici, mem_Ioi] at hy
    exact mul_nonneg (div_nonneg (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.mpr hy.le))
      (pow_nonneg (Real.cosh_pos y).le 3))
      (by linarith [Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ 4 * y)])

private noncomputable def hypG (x : ℝ) : ℝ :=
  x ^ 2 / Real.sinh x ^ 2 + x * Real.cosh x / Real.sinh x

private theorem monotoneOn_hypG : MonotoneOn hypG (Ioi 0) := by
  refine mono_of_deriv (convex_Ioi 0) (f' := fun x ↦ (x * Real.sinh x +
    Real.sinh x ^ 2 * Real.cosh x - 2 * x ^ 2 * Real.cosh x) / Real.sinh x ^ 3)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hs : Real.sinh x ≠ 0 := fun h ↦ hx.ne' (Real.sinh_eq_zero.mp h)
    refine ((((hasDerivAt_id' x).fun_pow 2).fun_div ((Real.hasDerivAt_sinh x).fun_pow 2)
      (pow_ne_zero 2 hs)).fun_add (((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_div
      (Real.hasDerivAt_sinh x) hs)).congr_deriv ?_
    have hsq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    norm_num; field_simp [hs]; ring_nf; rw [hsq]; ring
  · rw [interior_Ioi] at hx; refine div_nonneg ?_ (pow_nonneg (Real.sinh_pos_iff.mpr hx).le 3)
    have hc := Real.cosh_pos x
    rw [show x * Real.sinh x + Real.sinh x ^ 2 * Real.cosh x - 2 * x ^ 2 * Real.cosh x =
      Real.cosh x * hypAux x by unfold hypAux; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc.ne']]
    exact mul_nonneg hc.le (hypAux_nonneg hx.le)

private noncomputable def hypPsi (t v : ℝ) : ℝ :=
  (Real.cosh v / Real.sinh v - t * Real.cosh (t * v) / Real.sinh (t * v)) / v

private theorem antitoneOn_hypPsi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    AntitoneOn (hypPsi t) (Ioi 0) := by
  have hd {v : ℝ} (hv : 0 < v) : HasDerivAt (hypPsi t) ((hypG (t * v) - hypG v) / v ^ 3) v := by
    have hsv := (Real.sinh_pos_iff.mpr hv).ne'
    have hstv := (Real.sinh_pos_iff.mpr (mul_pos ht0 hv)).ne'
    have hctv := (((Real.hasDerivAt_cosh (t * v)).comp v
      ((hasDerivAt_id' v).const_mul t)).const_mul t).fun_div
        ((Real.hasDerivAt_sinh (t * v)).comp v ((hasDerivAt_id' v).const_mul t)) hstv
    refine (((Real.hasDerivAt_cosh v).fun_div (Real.hasDerivAt_sinh v) hsv).fun_sub hctv).fun_div
      (hasDerivAt_id' v) hv.ne' |>.congr_deriv ?_; unfold hypG
    have h1 : Real.cosh v ^ 2 = 1 + Real.sinh v ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq v]
    have h2 : Real.cosh (t * v) ^ 2 = 1 + Real.sinh (t * v) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (t * v)]
    simp only [Function.comp_apply]; field_simp [hv.ne', hsv, hstv]; simp only [h1, h2]; ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun v hv ↦ (hd hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ (hd (interior_subset hv)).hasDerivWithinAt) fun v hv ↦ ?_
  rw [interior_Ioi] at hv; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (monotoneOn_hypG (mul_pos ht0 hv) hv (mul_le_of_le_one_left hv.le ht1.le)))
    (pow_nonneg hv.le 3)

private noncomputable def logSyncRatio (φ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s = 0 then 0 else Real.log (φ (t * √s) / (t * φ √s))

private theorem tendsto_mul_sqrt_nhdsGT_zero {t : ℝ} (ht0 : 0 < t) :
    Tendsto (fun s : ℝ ↦ t * √s) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [Real.sqrt_zero] using (tendsto_const_nhds (x := t)).mul
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
  · exact (eventually_mem_of_tendsto_nhdsWithin (s := Ioi 0) tendsto_id).mono fun _ hs ↦
      (mul_pos ht0 (Real.sqrt_pos.mpr hs)).ne'

private theorem continuousWithinAt_logSyncRatio_zero {φ : ℝ → ℝ} {t : ℝ} (ht0 : 0 < t)
    (hlim : Tendsto (fun u : ℝ ↦ φ u / u) (𝓝[≠] 0) (𝓝 1)) :
    ContinuousWithinAt (logSyncRatio φ t) (Ici 0) 0 := by
  have hr : Tendsto (fun s : ℝ ↦ φ (t * √s) / (t * φ √s)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (hlim.comp (tendsto_mul_sqrt_nhdsGT_zero ht0)).div
      (hlim.comp (by simpa using tendsto_mul_sqrt_nhdsGT_zero one_pos)) one_ne_zero
    rw [div_one] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      dsimp only [Pi.div_apply, Function.comp_apply]
      field_simp [ht0.ne', (Real.sqrt_pos.mpr hs).ne'])
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (φ (t * √s) / (t * φ √s))) (𝓝[>] 0) (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hr).trans_eq (by simp)
  change Tendsto (logSyncRatio φ t) (𝓝[>] 0) (𝓝 (logSyncRatio φ t 0))
  rw [show logSyncRatio φ t 0 = 0 by simp [logSyncRatio]]
  exact hlog.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by simp [logSyncRatio, hs.ne'])

private theorem hasDerivAt_logSyncRatio {φ φ' : ℝ → ℝ} {t s : ℝ} (ht0 : 0 < t) (hs : 0 < s)
    (hφs : 0 < φ √s) (hφts : 0 < φ (t * √s))
    (hd1 : HasDerivAt φ (φ' √s) √s) (hd2 : HasDerivAt φ (φ' (t * √s)) (t * √s)) :
    HasDerivAt (logSyncRatio φ t) ((t * φ' (t * √s) / φ (t * √s) - φ' √s / φ √s) / √s / 2) s := by
  have hsd := Real.hasDerivAt_sqrt hs.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hφts (mul_pos ht0 hφs)).ne').comp s
    ((hd2.comp s (hsd.const_mul t)).fun_div ((hd1.comp s hsd).const_mul t) (mul_pos ht0 hφs).ne')
  have hloc : (fun x : ℝ ↦ Real.log (φ (t * √x) / (t * φ √x))) =ᶠ[𝓝 s] logSyncRatio φ t := by
    filter_upwards [Ioi_mem_nhds hs] with x hx; simp [logSyncRatio, hx.ne']
  refine (hlog.congr_of_eventuallyEq hloc.symm).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp [ht0.ne', (Real.sqrt_pos.mpr hs).ne', hφs.ne', hφts.ne']

private theorem mvt_logSyncRatio_rpow {φ f' : ℝ → ℝ} {a₁ a₂ t N S : ℝ} (hS : 0 < S)
    (ht0 : 0 < t) (hN : 1 < N) (ha1 : 0 < a₁) (ha12 : a₁ < a₂) (ha2 : a₂ < S ^ 2)
    (hrel : a₁ / a₂ = 1 - 1 / N) (hc0 : ContinuousWithinAt (logSyncRatio φ t) (Ici 0) 0)
    (hm : MonotoneOn f' (Ioo 0 S))
    (hd : ∀ s ∈ Ioo 0 (S ^ 2), HasDerivAt (logSyncRatio φ t) (f' (√s) / 2) s)
    (hr1 : 0 < φ (t * √a₁) / φ √a₁) (hr2 : 0 < φ (t * √a₂) / φ √a₂) :
    ENNReal.ofReal (φ (t * √a₁) / φ √a₁) ≤
      ENNReal.ofReal t ^ (1 / N) * ENNReal.ofReal (φ (t * √a₂) / φ √a₂) ^ (1 - 1 / N) := by
  have ha1s : a₁ < S ^ 2 := ha12.trans ha2
  obtain ⟨c₁, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (logSyncRatio φ t) (fun s ↦ f' (√s) / 2)
    ha1 (fun s hs ↦ hs.1.eq_or_lt.elim (fun h ↦ h ▸ hc0.mono Icc_subset_Ici_self)
      fun hs0 ↦ (hd s ⟨hs0, hs.2.trans_lt ha1s⟩).continuousAt.continuousWithinAt)
    fun s hs ↦ hd s ⟨hs.1, hs.2.trans ha1s⟩
  obtain ⟨c₂, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (logSyncRatio φ t) (fun s ↦ f' (√s) / 2)
    ha12 (fun s hs ↦ (hd s ⟨ha1.trans_le hs.1, hs.2.trans_lt ha2⟩).continuousAt.continuousWithinAt)
    fun s hs ↦ hd s ⟨ha1.trans hs.1, hs.2.trans ha2⟩
  have hc_le : (logSyncRatio φ t a₁ - logSyncRatio φ t 0) / (a₁ - 0) ≤
      (logSyncRatio φ t a₂ - logSyncRatio φ t a₁) / (a₂ - a₁) := by
    rw [← hs1, ← hs2]; exact div_le_div_of_nonneg_right (hm
      ⟨Real.sqrt_pos.mpr hc1.1, (Real.sqrt_lt' hS).mpr (hc1.2.trans ha1s)⟩
      ⟨Real.sqrt_pos.mpr (ha1.trans hc2.1), (Real.sqrt_lt' hS).mpr (hc2.2.trans ha2)⟩
      (Real.sqrt_le_sqrt (hc1.2.le.trans hc2.1.le))) two_pos.le
  rw [show logSyncRatio φ t 0 = 0 by simp [logSyncRatio], sub_zero, sub_zero] at hc_le
  have h2 : logSyncRatio φ t a₁ ≤ logSyncRatio φ t a₂ * (1 - 1 / N) := by
    rw [← hrel, mul_div_assoc']; exact (le_div_iff₀ (ha1.trans ha12)).mpr
      (by linarith [(div_le_div_iff₀ ha1 (sub_pos.mpr ha12)).mp hc_le])
  have hl {a : ℝ} (ha : a ≠ 0) (hra : 0 < φ (t * √a) / φ √a) :
      logSyncRatio φ t a = Real.log (φ (t * √a) / φ √a) - Real.log t := by
    rw [logSyncRatio, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
      show φ (t * √a) / (t * φ √a) = (φ (t * √a) / φ √a) / t by rw [div_div, mul_comm t (φ √a)],
      Real.log_div hra.ne' ht0.ne']
  rw [hl ha1.ne' hr1, hl (ha1.trans ha12).ne' hr2] at h2
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (φ (t * √a₁) / φ √a₁) ≤
    (1 / N) * Real.log t + (1 - 1 / N) * Real.log (φ (t * √a₂) / φ √a₂))
  rw [Real.exp_log hr1, Real.exp_add, mul_comm (1 / N), Real.exp_mul, Real.exp_log ht0,
    mul_comm (1 - 1 / N), Real.exp_mul, Real.exp_log hr2] at hexp
  refine (ENNReal.ofReal_le_ofReal hexp).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _), ENNReal.ofReal_rpow_of_nonneg ht0.le
    (by positivity), ENNReal.ofReal_rpow_of_nonneg hr2.le (sub_nonneg.mpr ((div_le_one
    (by linarith)).mpr hN.le))]

private theorem distortionSigma_le_distortionTau_sph {K N t θ : ℝ} (hN : 1 < N) (ht0 : 0 < t)
    (ht1 : t < 1) (hKθ : 0 < K * θ ^ 2) (hbound : K * θ ^ 2 < (N - 1) * Real.pi ^ 2) :
    TauCeti.distortionSigma K N t θ ≤ TauCeti.distortionTau K N t θ := by
  have hN0 : 0 < N := zero_lt_one.trans hN; have hN1 : 0 < N - 1 := sub_pos.mpr hN
  rw [TauCeti.distortionSigma_of_pos hKθ (hbound.trans (mul_lt_mul_of_pos_right (by linarith)
      (pow_pos Real.pi_pos 2))),
    TauCeti.distortionTau_of_one_lt hN hbound, TauCeti.distortionSigma_of_pos hKθ hbound]
  set D₁ : ℝ := K * θ ^ 2 / N; set D₂ : ℝ := K * θ ^ 2 / (N - 1)
  have hD1 : 0 < D₁ := div_pos hKθ hN0
  have hD2 : D₂ < Real.pi ^ 2 := (div_lt_iff₀ hN1).mpr (by linarith)
  have hD12 : D₁ < D₂ := div_lt_div_of_pos_left hKθ hN1 (by linarith)
  have hsin {D : ℝ} (hDp : 0 < D) (hDl : D < Real.pi ^ 2) :
      0 < Real.sin √D ∧ 0 < Real.sin (t * √D) := ⟨Real.sin_pos_of_pos_of_lt_pi
    (Real.sqrt_pos.mpr hDp) ((Real.sqrt_lt' Real.pi_pos).mpr hDl), Real.sin_pos_of_pos_of_lt_pi
    (mul_pos ht0 (Real.sqrt_pos.mpr hDp)) ((mul_lt_of_lt_one_left (Real.sqrt_pos.mpr hDp) ht1).trans
      ((Real.sqrt_lt' Real.pi_pos).mpr hDl))⟩
  have hK : K ≠ 0 := left_ne_zero_of_mul hKθ.ne'; have hθ : θ ≠ 0 := fun h ↦ by simp [h] at hKθ
  exact mvt_logSyncRatio_rpow Real.pi_pos ht0 hN hD1 hD12 hD2
    (by dsimp only [D₁, D₂]; field_simp [hK, hθ, hN0.ne', hN1.ne'])
    (continuousWithinAt_logSyncRatio_zero ht0 (by simpa [zero_add, Real.sin_zero, Real.cos_zero,
      smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero))
    (monotoneOn_sphPhi ht0 ht1) (fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hsin hs.1 hs.2
      exact (hasDerivAt_logSyncRatio ht0 hs.1 h1 h2 (Real.hasDerivAt_sin _)
        (Real.hasDerivAt_sin _)).congr_deriv (by unfold sphPhi; ring))
    (div_pos (hsin hD1 (hD12.trans hD2)).2 (hsin hD1 (hD12.trans hD2)).1)
    (div_pos (hsin (hD1.trans hD12) hD2).2 (hsin (hD1.trans hD12) hD2).1)

private theorem distortionSigma_le_distortionTau_hyp {K N t θ : ℝ} (hN : 1 < N) (ht0 : 0 < t)
    (ht1 : t < 1) (hKθ : K * θ ^ 2 < 0) :
    TauCeti.distortionSigma K N t θ ≤ TauCeti.distortionTau K N t θ := by
  have hN0 : 0 < N := zero_lt_one.trans hN; have hN1 : 0 < N - 1 := sub_pos.mpr hN
  rw [TauCeti.distortionSigma_of_neg hN0 hKθ,
    TauCeti.distortionTau_of_one_lt hN (hKθ.trans_le (mul_nonneg hN1.le (sq_nonneg Real.pi))),
    TauCeti.distortionSigma_of_neg hN1 hKθ]
  set w₁ : ℝ := -(K * θ ^ 2 / N); set w₂ : ℝ := -(K * θ ^ 2 / (N - 1))
  have hw1 : 0 < w₁ := neg_pos.mpr (div_neg_of_neg_of_pos hKθ hN0)
  have hw12 : w₁ < w₂ := by
    simp only [w₁, w₂, ← neg_div]; exact div_lt_div_of_pos_left (neg_pos.mpr hKθ) hN1 (by linarith)
  have hsh {w : ℝ} (hw : 0 < w) : 0 < Real.sinh √w ∧ 0 < Real.sinh (t * √w) :=
    ⟨Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hw),
      Real.sinh_pos_iff.mpr (mul_pos ht0 (Real.sqrt_pos.mpr hw))⟩
  have hK : K ≠ 0 := left_ne_zero_of_mul hKθ.ne; have hθ : θ ≠ 0 := fun h ↦ by simp [h] at hKθ
  exact mvt_logSyncRatio_rpow (Real.sqrt_pos.mpr (by linarith : 0 < w₂ + 1)) ht0 hN hw1 hw12
    (by rw [Real.sq_sqrt (by linarith)]; linarith)
    (by dsimp only [w₁, w₂]; field_simp [hK, hθ, hN0.ne', hN1.ne'])
    (continuousWithinAt_logSyncRatio_zero ht0 (by simpa [zero_add, Real.sinh_zero, Real.cosh_zero,
      smul_eq_mul, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero))
    (fun _ hx _ hy hxy ↦ neg_le_neg (antitoneOn_hypPsi ht0 ht1 hx.1 hy.1 hxy)) (fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hsh hs.1
      exact (hasDerivAt_logSyncRatio ht0 hs.1 h1 h2 (Real.hasDerivAt_sinh _)
        (Real.hasDerivAt_sinh _)).congr_deriv (by unfold hypPsi; ring))
    (div_pos (hsh hw1).2 (hsh hw1).1) (div_pos (hsh (hw1.trans hw12)).2 (hsh (hw1.trans hw12)).1)

/-- **Distortion coefficient comparison `σ ≤ τ`.** For `N ≥ 1` and `t ∈ [0, 1]`,
`σ_{K, N}^{(t)}(θ) ≤ τ_{K, N}^{(t)}(θ)`. -/
theorem distortionSigma_le_distortionTau {K N t θ : ℝ} (hN : 1 ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.distortionSigma K N t θ ≤ TauCeti.distortionTau K N t θ := by
  rcases hN.eq_or_lt with rfl | hN1
  · by_cases hpos : 0 < K * θ ^ 2
    · rw [TauCeti.distortionTau_one_eq_top_of_pos hpos]; exact le_top
    · rw [not_lt] at hpos; rw [TauCeti.distortionTau_one_of_nonpos hpos]
      by_cases hθ : θ = 0
      · subst hθ; rw [TauCeti.distortionSigma_zero_right]
      · exact TauCeti.distortionSigma_le_ofReal ht1 zero_le_one
          (nonpos_of_mul_nonpos_left hpos (sq_pos_iff.mpr hθ))
  · by_cases hbound : (N - 1) * Real.pi ^ 2 ≤ K * θ ^ 2
    · rw [TauCeti.distortionTau_eq_top_of_le hN1 hbound]; exact le_top
    rw [not_le] at hbound
    have hboundN : K * θ ^ 2 < N * Real.pi ^ 2 :=
      hbound.trans (mul_lt_mul_of_pos_right (by linarith) (pow_pos Real.pi_pos 2))
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rw [TauCeti.distortionSigma_time_zero (zero_lt_one.trans hN1) hboundN,
        TauCeti.distortionTau_time_zero hbound]
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · rw [TauCeti.distortionSigma_time_one (zero_lt_one.trans hN1) hboundN,
        TauCeti.distortionTau_time_one hbound]
    rcases lt_trichotomy (K * θ ^ 2) 0 with hKθ | hKθ | hKθ
    · exact distortionSigma_le_distortionTau_hyp hN1 ht0' ht1' hKθ
    · rcases mul_eq_zero.mp hKθ with rfl | hθ
      · rw [TauCeti.distortionSigma_zero_left, TauCeti.distortionTau_zero_left]
      · rw [sq_eq_zero_iff.mp hθ, TauCeti.distortionSigma_zero_right,
          TauCeti.distortionTau_zero_right]
    · exact distortionSigma_le_distortionTau_sph hN1 ht0' ht1' hKθ hbound

/-- At `K = 0` or `θ = 0`, both distortion coefficients coincide with `ENNReal.ofReal t`. -/
theorem distortionSigma_eq_distortionTau_zero_curvature (N t θ : ℝ) :
    TauCeti.distortionSigma 0 N t θ = TauCeti.distortionTau 0 N t θ := by
  rw [TauCeti.distortionSigma_zero_left, TauCeti.distortionTau_zero_left]

/- Strict separation witness (`σ < τ`): at `(K, N, t, θ) = (1, 2, 1/2, π)`, `σ < τ = ⊤`. -/
private theorem distortionSigma_lt_distortionTau_witness :
    TauCeti.distortionSigma 1 2 (1 / 2) Real.pi < TauCeti.distortionTau 1 2 (1 / 2) Real.pi := by
  rw [TauCeti.distortionSigma_of_pos (by positivity) (by nlinarith [Real.pi_pos]),
    TauCeti.distortionTau_eq_top_of_le (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_lt_top

end PaperLib.MeasureTheory.OptimalTransport.MetricMeasureRadonOTInterop
