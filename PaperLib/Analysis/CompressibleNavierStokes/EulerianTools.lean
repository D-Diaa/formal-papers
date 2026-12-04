module

public import PaperLib.Analysis.CompressibleNavierStokes.BregmanEntropy
public import PaperLib.Analysis.CompressibleNavierStokes.SlabPropagation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Eulerian Coordinate Tools and Slab Energy Helpers

This module provides Eulerian coordinate pullback utilities, exact change-of-variables identities
along the Lagrangian flow, the slab Bresch–Desjardins effective velocity PDE, and reusable `L^2`
and time-continuity helpers used by `EnergyBounds`, `VolumeBounds`, and `HigherBounds`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section EnergyUtilities

/-- Fundamental theorem of calculus for `s ↦ ∫ r in a..s, f r` within a closed interval `[a, b]`
for any `f` continuous on `[a, b]`. -/
theorem hasDerivWithinAt_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ r in a..s, f r) (f t) (Icc a b) t := by
  let f_ext : ℝ → ℝ := fun r ↦ f (min b (max a r))
  have hmaps : MapsTo (fun r : ℝ ↦ min b (max a r)) univ (Icc a b) := fun r _ ↦
    ⟨le_min hab (le_max_left a r), min_le_left b _⟩
  have hf_ext_cont : Continuous f_ext :=
    hf.comp_continuous (continuous_const.min (continuous_const.max continuous_id)) fun r ↦
      hmaps (mem_univ r)
  have hf_ext_eq : ∀ r ∈ Icc a b, f_ext r = f r := fun r hr ↦ by
    dsimp only [f_ext]
    rw [max_eq_right hr.1, min_eq_right hr.2]
  have hd : HasDerivAt (fun s ↦ ∫ r in a..s, f_ext r) (f_ext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf_ext_cont.intervalIntegrable a t)
      (hf_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_ext_cont.continuousAt
  have hd' : HasDerivWithinAt (fun s ↦ ∫ r in a..s, f_ext r) (f t) (Icc a b) t := by
    rw [← hf_ext_eq t ht]; exact hd.hasDerivWithinAt
  refine hd'.congr (fun s hs ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    exact (hf_ext_eq r ⟨hr.1, hr.2.trans hs.2⟩).symm
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr
    exact (hf_ext_eq r ⟨hr.1, hr.2.trans ht.2⟩).symm

/-- Fubini swap of two interval integrals over `0..x` and `0..t` for a jointly continuous
integrand on `[0, T₁] × ℝ`. -/
theorem intervalIntegral_swap_of_continuousOn {T₁ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T₁ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T₁) (x : ℝ) :
    (∫ z in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, g (s, z)) =
      ∫ s in (0 : ℝ)..t, ∫ z in (0 : ℝ)..x, g (s, z) := by
  have hswap_nonneg : ∀ {a b : ℝ}, a ≤ b →
      (∫ z in a..b, ∫ s in (0 : ℝ)..t, g (s, z)) =
        ∫ s in (0 : ℝ)..t, ∫ z in a..b, g (s, z) := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le ht.1]
    simp_rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hab]
    have hprod_int : Integrable (Function.uncurry fun z s ↦ g (s, z))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 t))) := by
      have hsub : Icc a b ×ˢ Icc 0 t ⊆ (univ : Set ℝ) ×ˢ Icc 0 T₁ :=
        prod_mono (subset_univ _) (Icc_subset_Icc_right ht.2)
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (Icc a b ×ˢ Icc 0 t) :=
        hg.comp continuous_swap.continuousOn fun p hp ↦ ⟨⟨hp.2.1, hp.2.2.trans ht.2⟩, mem_univ _⟩
      have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (Icc a b ×ˢ Icc 0 t)
          (volume.prod volume) :=
        hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint_ioc : IntegrableOn (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (Ioc a b ×ˢ Ioc 0 t)
          (volume.prod volume) :=
        hint_icc.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      change Integrable (fun p : ℝ × ℝ ↦ g (p.2, p.1))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 t)))
      simpa only [IntegrableOn, ← Measure.prod_restrict] using hint_ioc
    exact MeasureTheory.integral_integral_swap hprod_int
  rcases le_total 0 x with hx | hx
  · exact hswap_nonneg hx
  · rw [intervalIntegral.integral_symm x 0]
    simp_rw [intervalIntegral.integral_symm x 0]
    rw [intervalIntegral.integral_neg, hswap_nonneg hx]

/-- Derivative of `w ↦ Q_γ(v | w)` for `γ ≠ 1` and `w > 0`:
`∂_w Q_γ(v | w) = -γ w^{-γ - 1} (v - w)`. -/
theorem hasDerivAt_relativePotential_right {γ : ℝ} (hγ : γ ≠ 1) (v : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun y ↦ relativePotential γ v y) (-γ * w ^ (-γ - 1) * (v - w)) w := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have h1 : HasDerivAt (fun y ↦ y ^ (1 - γ)) ((1 - γ) * w ^ (1 - γ - 1)) w := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hw.ne') (p := 1 - γ))
  have h2 : HasDerivAt (fun y ↦ y ^ (-γ)) ((-γ) * w ^ (-γ - 1)) w := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hw.ne') (p := -γ))
  have h3 : HasDerivAt (fun y ↦ v ^ (1 - γ) / (γ - 1) - y ^ (1 - γ) / (γ - 1))
      (0 - (1 - γ) * w ^ (1 - γ - 1) / (γ - 1)) w :=
    (hasDerivAt_const w (v ^ (1 - γ) / (γ - 1))).sub (h1.div_const (γ - 1))
  have h4 : HasDerivAt (fun y ↦ y ^ (-γ) * (v - y))
      (((-γ) * w ^ (-γ - 1)) * (v - w) + w ^ (-γ) * (0 - 1)) w :=
    h2.mul ((hasDerivAt_const w v).sub (hasDerivAt_id w))
  have hsum : HasDerivAt (fun y ↦ relativePotential γ v y)
      ((0 - (1 - γ) * w ^ (1 - γ - 1) / (γ - 1)) +
        (((-γ) * w ^ (-γ - 1)) * (v - w) + w ^ (-γ) * (0 - 1))) w := by
    simpa only [relativePotential_apply] using h3.fun_add h4
  refine hsum.congr_deriv ?_
  have hexp : 1 - γ - 1 = -γ := by ring
  rw [hexp]
  field_simp [hγ1]
  ring

/-- Pointwise negative-power control by the Bregman relative potential: for `γ > 1`, `v_* > 0`,
and `θ := (2 γ)^{-1/(γ - 1)}`, every `v > 0` and `V ≥ v_*` satisfy
`v^{1 - γ} ≤ 2 (γ - 1) Q_γ(v | V) + (θ v_*)^{-γ} v`. -/
theorem rpow_one_sub_le_relativePotential_add_mul {γ v_star v V : ℝ}
    (hγ : 1 < γ) (hvs : 0 < v_star) (hv : 0 < v) (hV : v_star ≤ V) :
    v ^ (1 - γ) ≤
      2 * (γ - 1) * relativePotential γ v V +
        ((2 * γ) ^ (-(1 / (γ - 1))) * v_star) ^ (-γ) * v := by
  set θ : ℝ := (2 * γ) ^ (-(1 / (γ - 1)))
  have hγ1 : 0 < γ - 1 := sub_pos.2 hγ
  have h2γ_pos : 0 < 2 * γ := by linarith
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos h2γ_pos _
  have hV_pos : 0 < V := lt_of_lt_of_le hvs hV
  by_cases hle : v ≤ θ * V
  · have hQ_ge : (v ^ (1 - γ) - γ * V ^ (1 - γ)) / (γ - 1) ≤ relativePotential γ v V := by
      rw [relativePotential_apply]
      have hVpow : V ^ (-γ) * V = V ^ (1 - γ) := by
        rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring
      have hv_term : 0 ≤ V ^ (-γ) * v := by positivity
      have halg : v ^ (1 - γ) / (γ - 1) - V ^ (1 - γ) / (γ - 1) + V ^ (-γ) * (v - V) -
          (v ^ (1 - γ) - γ * V ^ (1 - γ)) / (γ - 1) = V ^ (-γ) * v := by
        have : V ^ (-γ) * (v - V) = V ^ (-γ) * v - V ^ (1 - γ) := by
          rw [mul_sub, hVpow]
        rw [this]
        field_simp [hγ1.ne']
        ring
      linarith
    have hmul : 2 * (v ^ (1 - γ) - γ * V ^ (1 - γ)) ≤ 2 * (γ - 1) * relativePotential γ v V := by
      have h := mul_le_mul_of_nonneg_left hQ_ge (show 0 ≤ 2 * (γ - 1) by linarith)
      have hl : 2 * (γ - 1) * ((v ^ (1 - γ) - γ * V ^ (1 - γ)) / (γ - 1)) =
          2 * (v ^ (1 - γ) - γ * V ^ (1 - γ)) := by field_simp [hγ1.ne']
      linarith
    have hθ_pow : θ ^ (1 - γ) = 2 * γ := by
      dsimp only [θ]
      rw [← Real.rpow_mul h2γ_pos.le]
      have hexp : -(1 / (γ - 1)) * (1 - γ) = 1 := by field_simp [hγ1.ne']; ring
      rw [hexp, Real.rpow_one]
    have hpow_le : 2 * γ * V ^ (1 - γ) ≤ v ^ (1 - γ) := by
      calc 2 * γ * V ^ (1 - γ)
        _ = θ ^ (1 - γ) * V ^ (1 - γ) := by rw [hθ_pow]
        _ = (θ * V) ^ (1 - γ) := (Real.mul_rpow hθ_pos.le hV_pos.le).symm
        _ ≤ v ^ (1 - γ) := Real.rpow_le_rpow_of_nonpos hv hle (by linarith)
    have hnonneg : 0 ≤ (θ * v_star) ^ (-γ) * v := by positivity
    linarith
  · push Not at hle
    have hθvs_pos : 0 < θ * v_star := mul_pos hθ_pos hvs
    have hθvs_lt : θ * v_star < v := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hV hθ_pos.le) hle
    have hpow : v ^ (-γ) ≤ (θ * v_star) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hθvs_pos hθvs_lt.le (by linarith)
    have hv_pow : v ^ (1 - γ) = v ^ (-γ) * v := by
      rw [← Real.rpow_add_one hv.ne']; congr 1; ring
    have hle1 : v ^ (1 - γ) ≤ (θ * v_star) ^ (-γ) * v := by
      rw [hv_pow]; exact mul_le_mul_of_nonneg_right hpow hv.le
    have hQ_nn : 0 ≤ 2 * (γ - 1) * relativePotential γ v V :=
      mul_nonneg (by linarith) (relativePotential_nonneg hγ hv hV_pos)
    linarith

/-- Intermediate powers `p ∈ [1 - γ, 1]` are dominated by `v^{1 - γ} + v` for all `v > 0`. -/
theorem rpow_le_rpow_one_sub_add_self {γ p v : ℝ} (hv : 0 < v)
    (hp₁ : 1 - γ ≤ p) (hp₂ : p ≤ 1) :
    v ^ p ≤ v ^ (1 - γ) + v := by
  rcases le_total v 1 with hv1 | hv1
  · have h1 : v ^ p ≤ v ^ (1 - γ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 hp₁
    linarith
  · have h1 : v ^ p ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv1 hp₂
    rw [Real.rpow_one] at h1
    have hnn : 0 ≤ v ^ (1 - γ) := Real.rpow_nonneg hv.le _
    linarith

end EnergyUtilities

section EulerianCoordinate

/-- Eulerian spatial coordinate `y(t, x) = ∫₀ˣ v(t, z) dz + ∫₀ᵗ u(s, 0) ds` associated with a
Lagrangian flow `(v, u)`. -/
@[expose] def eulerianCoord (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..p.2, v (p.1, z)) + ∫ s in (0 : ℝ)..p.1, u (s, 0)

/-- Pointwise evaluation of `eulerianCoord`. -/
@[simp] theorem eulerianCoord_apply (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerianCoord v u p = (∫ z in (0 : ℝ)..p.2, v (p.1, z)) + ∫ s in (0 : ℝ)..p.1, u (s, 0) :=
  rfl

/-- Smooth end-state specific-volume profile `V(t, x) = v_bar(y(t, x))` pulled back along the
Eulerian coordinate. -/
@[expose] def eulerianRefVol (v_minus v_plus : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  transitionProfile v_minus v_plus (eulerianCoord v u p)

/-- Pointwise evaluation of `eulerianRefVol`. -/
@[simp] theorem eulerianRefVol_apply (v_minus v_plus : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerianRefVol v_minus v_plus v u p = transitionProfile v_minus v_plus (eulerianCoord v u p) :=
  rfl

/-- Smooth end-state velocity profile `U(t, x) = u_bar(y(t, x))` pulled back along the
Eulerian coordinate. -/
@[expose] def eulerianRefVel (u_minus u_plus : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  transitionProfile u_minus u_plus (eulerianCoord v u p)

/-- Pointwise evaluation of `eulerianRefVel`. -/
@[simp] theorem eulerianRefVel_apply (u_minus u_plus : ℝ) (v u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerianRefVel u_minus u_plus v u p = transitionProfile u_minus u_plus (eulerianCoord v u p) :=
  rfl

/-- Conservation-of-mass rewrite of the Eulerian coordinate:
`y(t, x) = ∫₀ˣ v(0, z) dz + ∫₀ᵗ u(s, x) ds` whenever `∂_t v = ∂_x u` on `[0, T₁] × ℝ`. -/
theorem eulerianCoord_eq_initial_add_time_integral {T₁ : ℝ} (hT₁ : 0 < T₁)
    {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) (x : ℝ) :
    eulerianCoord v u (t, x) =
      (∫ z in (0 : ℝ)..x, v (0, z)) + ∫ s in (0 : ℝ)..t, u (s, x) := by
  have hux_cd : ContDiffOn ℝ ∞ (fun p ↦ deriv (fun y ↦ u (p.1, y)) p.2) (Icc 0 T₁ ×ˢ univ) := by
    simpa only [iteratedDeriv_one] using contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 1
  have hv_ftc : ∀ z : ℝ, v (t, z) - v (0, z) = ∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) z := by
    intro z
    have hdv : ∀ s ∈ Icc 0 T₁, HasDerivWithinAt (fun r ↦ v (r, z))
        (deriv (fun y ↦ u (s, y)) z) (Icc 0 T₁) s := fun s hs ↦ by
      rw [← hmass s hs z]
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 s hs z
    have hcont : ContinuousOn (fun s ↦ deriv (fun y ↦ u (s, y)) z) (Icc 0 t) :=
      hux_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ z⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ z⟩)
      (fun s hs ↦ (hdv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 hcont)
    exact hftc.symm
  have hu_ftc : ∀ s ∈ Icc 0 t,
      (∫ z in (0 : ℝ)..x, deriv (fun y ↦ u (s, y)) z) = u (s, x) - u (s, 0) := by
    intro s hs
    have hs_m : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hu_slice := contDiff_snd_slice_slab hu_cd hs_m
    have hdu : ∀ z ∈ uIcc 0 x, HasDerivAt (fun y ↦ u (s, y)) (deriv (fun y ↦ u (s, y)) z) z :=
      fun z _ ↦ (hu_slice.differentiable (by simp) z).hasDerivAt
    have hcont : Continuous (fun z ↦ deriv (fun y ↦ u (s, y)) z) :=
      ((contDiff_infty_iff_deriv.1 hu_slice).2).continuous
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdu (hcont.intervalIntegrable 0 x)
  have hv_int_t : IntervalIntegrable (fun z ↦ v (t, z)) volume 0 x :=
    (contDiff_snd_slice_slab hv_cd ht).continuous.intervalIntegrable 0 x
  have hv_int_0 : IntervalIntegrable (fun z ↦ v (0, z)) volume 0 x :=
    (contDiff_snd_slice_slab hv_cd (left_mem_Icc.2 hT₁.le)).continuous.intervalIntegrable 0 x
  have hu_int_x : IntervalIntegrable (fun s ↦ u (s, x)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ x⟩)
  have hu_int_0 : IntervalIntegrable (fun s ↦ u (s, 0)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ 0⟩)
  have hdiff : (∫ z in (0 : ℝ)..x, v (t, z)) - (∫ z in (0 : ℝ)..x, v (0, z)) =
      (∫ s in (0 : ℝ)..t, u (s, x)) - (∫ s in (0 : ℝ)..t, u (s, 0)) := by
    calc (∫ z in (0 : ℝ)..x, v (t, z)) - (∫ z in (0 : ℝ)..x, v (0, z))
      _ = ∫ z in (0 : ℝ)..x, (v (t, z) - v (0, z)) :=
          (intervalIntegral.integral_sub hv_int_t hv_int_0).symm
      _ = ∫ z in (0 : ℝ)..x, ∫ s in (0 : ℝ)..t, deriv (fun y ↦ u (s, y)) z := by
          congr 1; ext z; exact hv_ftc z
      _ = ∫ s in (0 : ℝ)..t, ∫ z in (0 : ℝ)..x, deriv (fun y ↦ u (s, y)) z :=
          intervalIntegral_swap_of_continuousOn hux_cd.continuousOn ht x
      _ = ∫ s in (0 : ℝ)..t, (u (s, x) - u (s, 0)) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs
          exact hu_ftc s hs
      _ = (∫ s in (0 : ℝ)..t, u (s, x)) - (∫ s in (0 : ℝ)..t, u (s, 0)) :=
          intervalIntegral.integral_sub hu_int_x hu_int_0
  dsimp only [eulerianCoord]
  linarith

/-- Spatial derivative `∂_x y(t, x) = v(t, x)`. -/
theorem hasDerivAt_eulerianCoord_space {T₁ : ℝ} {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T₁) (x : ℝ) :
    HasDerivAt (fun z ↦ eulerianCoord v u (t, z)) (v (t, x)) x := by
  have hcont : Continuous (fun z ↦ v (t, z)) := (contDiff_snd_slice_slab hv_cd ht).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  simpa only [eulerianCoord] using hd.add_const (∫ s in (0 : ℝ)..t, u (s, 0))

/-- Time derivative `∂_t y(t, x) = u(t, x)` within `[0, T₁]`. -/
theorem hasDerivWithinAt_eulerianCoord_time {T₁ : ℝ} (hT₁ : 0 < T₁) {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ eulerianCoord v u (s, x)) (u (t, x)) (Icc 0 T₁) t := by
  have hu_cont : ContinuousOn (fun s ↦ u (s, x)) (Icc 0 T₁) :=
    hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, mem_univ x⟩
  have hd := (hasDerivWithinAt_intervalIntegral_of_continuousOn hT₁.le hu_cont ht).const_add
    (∫ z in (0 : ℝ)..x, v (0, z))
  exact hd.congr
    (fun s hs ↦ eulerianCoord_eq_initial_add_time_integral hT₁ hv_cd hu_cd hmass hs x)
    (eulerianCoord_eq_initial_add_time_integral hT₁ hv_cd hu_cd hmass ht x)

/-- Joint continuity of `eulerianCoord v u` on `[0, T₁] × ℝ`. -/
theorem continuousOn_eulerianCoord {T₁ : ℝ} (hT₁ : 0 < T₁) {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    {B_s : ℝ} (hB_s : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s) :
    ContinuousOn (eulerianCoord v u) (Icc 0 T₁ ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  intro ⟨t, x⟩ ⟨ht, _⟩ ε hε
  have hB_nn : 0 ≤ B_s := (abs_nonneg (u (0, 0))).trans (hB_s 0 (left_mem_Icc.2 hT₁.le) 0)
  have hv0_cont : Continuous (fun z ↦ ∫ w in (0 : ℝ)..z, v (0, w)) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      (contDiff_snd_slice_slab hv_cd (left_mem_Icc.2 hT₁.le)).continuous.intervalIntegrable a b) 0
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hv0_cont.continuousAt (ε / 3) (by linarith)
  have huc : UniformContinuousOn u (Icc 0 T₁ ×ˢ Icc (x - 1) (x + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hu_cd.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.1 huc
    (ε / (3 * (T₁ + 1))) (by positivity)
  refine ⟨min (min δ₁ (min δ₂ 1)) (ε / (3 * (B_s + 1))), by positivity, ?_⟩
  intro ⟨t', x'⟩ ⟨ht', _⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hx1 : |x' - x| < δ₁ := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hdist.2
      ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : |x' - x| < min δ₂ 1 := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hdist.2
      ((min_le_left _ _).trans (min_le_right _ _))
  have ht_d : |t' - t| < ε / (3 * (B_s + 1)) := by
    simpa only [Real.dist_eq] using lt_of_lt_of_le hdist.1 (min_le_right _ _)
  change |(eulerianCoord v u (t', x')) - eulerianCoord v u (t, x)| < ε
  rw [eulerianCoord_eq_initial_add_time_integral hT₁ hv_cd hu_cd hmass ht' x',
    eulerianCoord_eq_initial_add_time_integral hT₁ hv_cd hu_cd hmass ht x]
  have hterm1 : |(∫ z in (0 : ℝ)..x', v (0, z)) - ∫ z in (0 : ℝ)..x, v (0, z)| < ε / 3 := by
    simpa only [Real.dist_eq] using h1 (by simpa only [Real.dist_eq] using hx1)
  have hu_int_t' : IntervalIntegrable (fun s ↦ u (s, x')) volume 0 t' :=
    ContinuousOn.intervalIntegrable_of_Icc ht'.1
      (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht'.2⟩, mem_univ _⟩)
  have hu_int_t : IntervalIntegrable (fun s ↦ u (s, x')) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩)
  have hu_int_x : IntervalIntegrable (fun s ↦ u (s, x)) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1
      (hu_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩)
  have hterm2 : |(∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x')| ≤
      B_s * |t' - t| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hu_int_t
      (hu_int_t.symm.trans hu_int_t')
    have heq : (∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x') =
        ∫ s in t..t', u (s, x') := by linarith
    rw [heq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
      (f := fun s ↦ u (s, x')) (C := B_s) fun s hs ↦ by
        have hs_m : s ∈ Icc 0 T₁ := by
          rcases le_total t t' with hle | hle
          · rw [uIoc_of_le hle] at hs
            exact ⟨ht.1.trans hs.1.le, hs.2.trans ht'.2⟩
          · rw [uIoc_of_ge hle] at hs
            exact ⟨ht'.1.trans hs.1.le, hs.2.trans ht.2⟩
        simpa only [Real.norm_eq_abs] using hB_s s hs_m x'
    simpa only [Real.norm_eq_abs] using hnorm
  have hterm2' : |(∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x')| < ε / 3 := by
    refine hterm2.trans_lt ?_
    calc B_s * |t' - t|
      _ ≤ (B_s + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (B_s + 1) * (ε / (3 * (B_s + 1))) := mul_lt_mul_of_pos_left ht_d (by linarith)
      _ = ε / 3 := by field_simp [show B_s + 1 ≠ 0 by linarith]
  have hterm3 : |(∫ s in (0 : ℝ)..t, u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x)| < ε / 3 := by
    rw [← intervalIntegral.integral_sub hu_int_t hu_int_x]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s ↦ u (s, x') - u (s, x)) (C := ε / (3 * (T₁ + 1))) fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        have hs_m : s ∈ Icc 0 T₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hx'_mem : x' ∈ Icc (x - 1) (x + 1) := by
          have := lt_of_lt_of_le hx2 (min_le_right _ _)
          rw [abs_lt] at this; constructor <;> linarith
        have hx_mem : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
        have hd_p : dist (s, x') (s, x) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact lt_of_lt_of_le hx2 (min_le_left _ _)
        rw [Real.norm_eq_abs]
        have h2' := h2 (s, x') ⟨hs_m, hx'_mem⟩ (s, x) ⟨hs_m, hx_mem⟩ hd_p
        rw [Real.dist_eq] at h2'
        exact h2'.le
    have hle : |∫ s in (0 : ℝ)..t, (u (s, x') - u (s, x))| ≤
        (ε / (3 * (T₁ + 1))) * |t - 0| := by simpa only [Real.norm_eq_abs] using hnorm
    have ht_le : |t - 0| ≤ T₁ := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    calc |∫ s in (0 : ℝ)..t, (u (s, x') - u (s, x))|
      _ ≤ (ε / (3 * (T₁ + 1))) * T₁ :=
          hle.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
      _ < (ε / (3 * (T₁ + 1))) * (T₁ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 3 := by field_simp [show T₁ + 1 ≠ 0 by linarith]
  have htri : |((∫ z in (0 : ℝ)..x', v (0, z)) + ∫ s in (0 : ℝ)..t', u (s, x')) -
      ((∫ z in (0 : ℝ)..x, v (0, z)) + ∫ s in (0 : ℝ)..t, u (s, x))| ≤
      |(∫ z in (0 : ℝ)..x', v (0, z)) - ∫ z in (0 : ℝ)..x, v (0, z)| +
      |(∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x')| +
      |(∫ s in (0 : ℝ)..t, u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x)| := by
    have hr : ((∫ z in (0 : ℝ)..x', v (0, z)) + ∫ s in (0 : ℝ)..t', u (s, x')) -
        ((∫ z in (0 : ℝ)..x, v (0, z)) + ∫ s in (0 : ℝ)..t, u (s, x)) =
        ((∫ z in (0 : ℝ)..x', v (0, z)) - ∫ z in (0 : ℝ)..x, v (0, z)) +
        (((∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x')) +
          ((∫ s in (0 : ℝ)..t, u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x))) := by ring
    rw [hr]
    have h1 := abs_add_le
      ((∫ z in (0 : ℝ)..x', v (0, z)) - ∫ z in (0 : ℝ)..x, v (0, z))
      (((∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x')) +
        ((∫ s in (0 : ℝ)..t, u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x)))
    have h2 := abs_add_le
      ((∫ s in (0 : ℝ)..t', u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x'))
      ((∫ s in (0 : ℝ)..t, u (s, x')) - ∫ s in (0 : ℝ)..t, u (s, x))
    linarith
  dsimp only
  linarith

/-- Outside `[-R_s, R_s]` with `R_s = (T₁ B_s + 2) / c_s`, the Eulerian coordinate satisfies
`y(t, x) ≥ 2` for `x ≥ R_s` and `y(t, x) ≤ -2` for `x ≤ -R_s`. -/
theorem eulerianCoord_ge_two_and_le_neg_two {T₁ c_s B_s : ℝ} (hT₁ : 0 < T₁) (hc_s : 0 < c_s)
    {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (_hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_lo : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x))
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    let R_s : ℝ := (T₁ * B_s + 2) / c_s
    (∀ x, R_s ≤ x → 2 ≤ eulerianCoord v u (t, x)) ∧
    (∀ x, x ≤ -R_s → eulerianCoord v u (t, x) ≤ -2) := by
  intro R_s
  have hB_nn : 0 ≤ B_s := (abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  have hR_pos : 0 < R_s := by positivity
  have hu_int_le : |∫ s in (0 : ℝ)..t, u (s, 0)| ≤ T₁ * B_s := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s ↦ u (s, 0)) (C := B_s) fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        simpa only [Real.norm_eq_abs] using hu_bd s ⟨hs.1.le, hs.2.trans ht.2⟩ 0
    have h1 : |∫ s in (0 : ℝ)..t, u (s, 0)| ≤ B_s * |t - 0| := by
      simpa only [Real.norm_eq_abs] using hnorm
    have h2 : |t - 0| ≤ T₁ := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
    calc |∫ s in (0 : ℝ)..t, u (s, 0)|
      _ ≤ B_s * T₁ := h1.trans (mul_le_mul_of_nonneg_left h2 hB_nn)
      _ = T₁ * B_s := mul_comm _ _
  have hu_bounds := abs_le.1 hu_int_le
  constructor
  · intro x hx
    have hx_nn : 0 ≤ x := hR_pos.le.trans hx
    have hv_int : c_s * x ≤ ∫ z in (0 : ℝ)..x, v (t, z) := by
      have h1 := intervalIntegral.integral_mono_on hx_nn (intervalIntegrable_const (μ := volume))
        ((contDiff_snd_slice_slab hv_cd ht).continuous.intervalIntegrable 0 x)
        fun z _ ↦ hv_lo t ht z
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using h1
    have hcx : T₁ * B_s + 2 ≤ c_s * x := by
      have := mul_le_mul_of_nonneg_left hx hc_s.le
      have hr : c_s * R_s = T₁ * B_s + 2 := by dsimp only [R_s]; field_simp [hc_s.ne']
      linarith
    dsimp only [eulerianCoord]
    linarith [hu_bounds.1]
  · intro x hx
    have hx_le : x ≤ 0 := hx.trans (neg_nonpos.2 hR_pos.le)
    have hv_int : c_s * (-x) ≤ ∫ z in x..(0 : ℝ), v (t, z) := by
      have h1 := intervalIntegral.integral_mono_on hx_le (intervalIntegrable_const (μ := volume))
        ((contDiff_snd_slice_slab hv_cd ht).continuous.intervalIntegrable x 0)
        fun z _ ↦ hv_lo t ht z
      simpa only [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm] using h1
    have hcx : T₁ * B_s + 2 ≤ c_s * (-x) := by
      have := mul_le_mul_of_nonneg_left (show R_s ≤ -x by linarith) hc_s.le
      have hr : c_s * R_s = T₁ * B_s + 2 := by dsimp only [R_s]; field_simp [hc_s.ne']
      linarith
    have hsymm : (∫ z in (0 : ℝ)..x, v (t, z)) = -(∫ z in x..(0 : ℝ), v (t, z)) :=
      intervalIntegral.integral_symm x 0
    dsimp only [eulerianCoord]
    linarith [hu_bounds.2]

/-- Exact Eulerian change of variables on `ℝ`: for any continuous `g : ℝ → ℝ` vanishing for
`|y| ≥ 1`, `∫ x : ℝ, g(y(t, x)) * v(t, x) = ∫ y in (-1)..1, g y`, independent of `t`, `v`, `u`. -/
theorem integral_comp_eulerianCoord_mul_volume {T₁ c_s B_s : ℝ} (hT₁ : 0 < T₁) (hc_s : 0 < c_s)
    {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_lo : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x))
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : ∀ y, 1 ≤ |y| → g y = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) :
    Integrable (fun x ↦ g (eulerianCoord v u (t, x)) * v (t, x)) volume ∧
    (∫ x : ℝ, g (eulerianCoord v u (t, x)) * v (t, x)) = ∫ y in (-1 : ℝ)..1, g y := by
  have hB_nn : 0 ≤ B_s := (abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  let R_s : ℝ := (T₁ * B_s + 2) / c_s
  have hR_pos : 0 < R_s := by positivity
  have hy_bd := eulerianCoord_ge_two_and_le_neg_two hT₁ hc_s hv_cd hu_cd hv_lo hu_bd ht
  have hy_cd : ∀ x, HasDerivAt (fun z ↦ eulerianCoord v u (t, z)) (v (t, x)) x :=
    hasDerivAt_eulerianCoord_space hv_cd ht
  have hy_cont : Continuous (fun z ↦ eulerianCoord v u (t, z)) :=
    continuous_iff_continuousAt.2 fun x ↦ (hy_cd x).continuousAt
  have hv_cont : Continuous (fun z ↦ v (t, z)) := (contDiff_snd_slice_slab hv_cd ht).continuous
  have hzero_out : ∀ x, x ∉ Icc (-R_s) R_s → g (eulerianCoord v u (t, x)) * v (t, x) = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    have hge1 : 1 ≤ |eulerianCoord v u (t, x)| := by
      rcases hx with h | h
      · have h2 := hy_bd.2 x h.le
        exact le_abs.2 (Or.inr (by linarith))
      · have h2 := hy_bd.1 x h.le
        exact le_abs.2 (Or.inl (by linarith))
    rw [hg_supp _ hge1, zero_mul]
  have hcs : HasCompactSupport (fun x ↦ g (eulerianCoord v u (t, x)) * v (t, x)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hn ↦ hx (hzero_out x hn)
  have hint : Integrable (fun x ↦ g (eulerianCoord v u (t, x)) * v (t, x)) volume :=
    ((hg_cont.comp hy_cont).mul hv_cont).integrable_of_hasCompactSupport hcs
  refine ⟨hint, ?_⟩
  have hR_le : -R_s ≤ R_s := by linarith
  have heq_int : (∫ x : ℝ, g (eulerianCoord v u (t, x)) * v (t, x)) =
      ∫ x in (-R_s)..R_s, g (eulerianCoord v u (t, x)) * v (t, x) := by
    rw [intervalIntegral.integral_of_le hR_le, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-R_s) R_s
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_cases hx_eq : x = -R_s
      · rw [hx_eq]
        have h2 := hy_bd.2 (-R_s) le_rfl
        dsimp only
        rw [hg_supp _ (le_abs.2 (Or.inr (by linarith))), zero_mul]
      · refine hzero_out x fun hmem ↦ hx ⟨lt_of_le_of_ne hmem.1 (Ne.symm hx_eq), hmem.2⟩
  rw [heq_int]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := -R_s) (b := R_s)
    (f := fun z ↦ eulerianCoord v u (t, z)) (f' := fun z ↦ v (t, z)) (g := g)
    (fun x _ ↦ hy_cd x) hv_cont.continuousOn hg_cont
  dsimp only [Function.comp_def] at hsub
  rw [hsub]
  have hlo : eulerianCoord v u (t, -R_s) ≤ -1 := (hy_bd.2 (-R_s) le_rfl).trans (by norm_num)
  have hhi : (1 : ℝ) ≤ eulerianCoord v u (t, R_s) := (by norm_num : (1 : ℝ) ≤ 2).trans
    (hy_bd.1 R_s le_rfl)
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (eulerianCoord v u (t, -R_s)) (-1))
    (hg_cont.intervalIntegrable (μ := volume) (-1) (eulerianCoord v u (t, R_s)))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-1) 1)
    (hg_cont.intervalIntegrable (μ := volume) 1 (eulerianCoord v u (t, R_s)))).symm
  have hleft0 : (∫ y in eulerianCoord v u (t, -R_s)..(-1 : ℝ), g y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [uIcc_of_le hlo] at hy
      exact hg_supp y (le_abs.2 (Or.inr (by linarith [hy.2])))]
    simp
  have hright0 : (∫ y in (1 : ℝ)..eulerianCoord v u (t, R_s), g y) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ by
      rw [uIcc_of_le hhi] at hy
      exact hg_supp y (le_abs.2 (Or.inl hy.1))]
    simp
  linarith

/-- On any closed smooth slab `[0, T₁] × ℝ`, the Bresch–Desjardins effective velocity
`h = u - γ v^{-α - 1} ∂_x v` satisfies `∂_t h = -∂_x (v^{-γ})`. -/
theorem hasDerivWithinAt_bdEffectiveVelocity_slab {γ α T₁ : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hT₁ : 0 < T₁) {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x))
    (hmass : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t = deriv (fun y ↦ u (t, y)) x)
    (hmom : ∀ t ∈ Icc 0 T₁, ∀ x,
      derivWithin (fun s ↦ u (s, x)) (Icc 0 T₁) t +
        deriv (fun y ↦ polytropicPressure γ (v (t, y))) x =
      deriv (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) x)
    {t : ℝ} (ht : t ∈ Icc 0 T₁) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ bdEffectiveVelocity γ α 1 v u (s, x))
      (-deriv (fun y ↦ v (t, y) ^ (-γ)) x) (Icc 0 T₁) t := by
  let W : ℝ × ℝ → ℝ := fun p ↦ (γ / α) * v p ^ (-α)
  have hW_cd : ContDiffOn ℝ ∞ W (Icc 0 T₁ ×ˢ univ) :=
    contDiffOn_const.mul (contDiffOn_rpow_of_pos hv_cd (fun p hp ↦ hv_pos p.1 hp.1 p.2) (-α))
  have hWx_eq : ∀ s ∈ Icc 0 T₁, ∀ y,
      deriv (fun z ↦ W (s, z)) y = -γ * v (s, y) ^ (-α - 1) * deriv (fun z ↦ v (s, z)) y := by
    intro s hs y
    have hdv : HasDerivAt (fun z ↦ v (s, z)) (deriv (fun z ↦ v (s, z)) y) y :=
      ((contDiff_snd_slice_slab hv_cd hs).differentiable (by simp) y).hasDerivAt
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos s hs y).ne') (p := -α)).comp y hdv
    have hd : HasDerivAt (fun z ↦ W (s, z))
        (-γ * v (s, y) ^ (-α - 1) * deriv (fun z ↦ v (s, z)) y) y :=
      (hpow.const_mul (γ / α)).congr_deriv (by field_simp [hα.ne'])
    exact hd.deriv
  have hWt_eq : ∀ s ∈ Icc 0 T₁, ∀ y,
      derivWithin (fun r ↦ W (r, y)) (Icc 0 T₁) s =
        -γ * v (s, y) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) y := by
    intro s hs y
    have hdv : HasDerivWithinAt (fun r ↦ v (r, y)) (deriv (fun z ↦ u (s, z)) y) (Icc 0 T₁) s := by
      rw [← hmass s hs y]
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 s hs y
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos s hs y).ne')
      (p := -α)).comp_hasDerivWithinAt s hdv
    have hd : HasDerivWithinAt (fun r ↦ W (r, y))
        (-γ * v (s, y) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) y) (Icc 0 T₁) s :=
      (hpow.const_mul (γ / α)).congr_deriv (by field_simp [hα.ne'])
    exact hd.derivWithin (uniqueDiffOn_Icc hT₁ s hs)
  have hdWx : HasDerivWithinAt (fun s ↦ deriv (fun z ↦ W (s, z)) x)
      (deriv (fun y ↦ -γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x) (Icc 0 T₁) t := by
    have h := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hW_cd 1 t ht x
    simp only [iteratedDeriv_one] at h
    have hfun : (fun y ↦ derivWithin (fun s ↦ W (s, y)) (Icc 0 T₁) t) =
        fun y ↦ -γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
      ext y; exact hWt_eq t ht y
    rwa [hfun] at h
  have hdu : HasDerivWithinAt (fun s ↦ u (s, x))
      (deriv (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x -
        deriv (fun y ↦ v (t, y) ^ (-γ)) x) (Icc 0 T₁) t := by
    have h0 := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hu_cd 0 t ht x
    simp only [iteratedDeriv_zero] at h0
    have hmom_t := hmom t ht x
    have hvisc : (fun y ↦ (polytropicViscosity γ α (v (t, y)) / v (t, y)) *
        deriv (fun z ↦ u (t, z)) y) =
        fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y := by
      ext y
      rw [polytropicViscosity_apply, mul_div_assoc,
        show v (t, y) ^ (-α) / v (t, y) = v (t, y) ^ (-α - 1) by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (hv_pos t ht y), sub_eq_add_neg]]
    rw [hvisc] at hmom_t
    have hpress : (fun y ↦ polytropicPressure γ (v (t, y))) = fun y ↦ v (t, y) ^ (-γ) := by
      ext y; exact polytropicPressure_apply γ (v (t, y))
    rw [hpress] at hmom_t
    exact h0.congr_deriv (by linarith)
  have hsum := hdu.fun_add hdWx
  have hneg : deriv (fun y ↦ -γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x =
      -deriv (fun y ↦ γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) x := by
    have heq : (fun y ↦ -γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) =
        fun y ↦ -(γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ u (t, z)) y) := by
      ext y; ring
    rw [heq, deriv.fun_neg]
  rw [hneg] at hsum
  have hsum' : HasDerivWithinAt (fun i ↦ u (i, x) + deriv (fun z ↦ W (i, z)) x)
      (-deriv (fun y ↦ v (t, y) ^ (-γ)) x) (Icc 0 T₁) t :=
    hsum.congr_deriv (by ring)
  refine hsum'.congr (fun s hs ↦ ?_) ?_
  · rw [bdEffectiveVelocity_eq_sub_rpow_deriv hγ.ne' hα.ne' u
      (Eventually.of_forall fun y ↦ hv_pos s hs y)
      ((contDiff_snd_slice_slab hv_cd hs).differentiable (by simp) x), hWx_eq s hs x]
    ring
  · rw [bdEffectiveVelocity_eq_sub_rpow_deriv hγ.ne' hα.ne' u
      (Eventually.of_forall fun y ↦ hv_pos t ht y)
      ((contDiff_snd_slice_slab hv_cd ht).differentiable (by simp) x), hWx_eq t ht x]
    ring

end EulerianCoordinate

section SlabEnergyPropagation

/-- Continuity of `t ↦ ∫ x, c₀ * v(t, x)^p * f(t, x)^2 dx` on `[0, T₁]` whenever `v` is bounded
away from zero and `f`, `∂_t f` are uniformly `L^2` on `[0, T₁]`. -/
theorem continuousOn_integral_rpow_mul_sq {T₁ c₀ p c_s C_s M_vt M_f K_f K_ft : ℝ}
    (hT₁ : 0 < T₁) (hc_s : 0 < c_s) {v f : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hf_cd : ContDiffOn ℝ ∞ f (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hvt_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |derivWithin (fun s ↦ v (s, x)) (Icc 0 T₁) t| ≤ M_vt)
    (_hf_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |f (t, x)| ≤ M_f)
    (hf_l2 : ∀ t ∈ Icc 0 T₁, MemLp (fun x ↦ f (t, x)) 2 volume ∧ (∫ x : ℝ, f (t, x) ^ 2) ≤ K_f)
    (hft_l2 : ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ derivWithin (fun s ↦ f (s, x)) (Icc 0 T₁) t) 2 volume ∧
      (∫ x : ℝ, derivWithin (fun s ↦ f (s, x)) (Icc 0 T₁) t ^ 2) ≤ K_ft) :
    ContinuousOn (fun t ↦ ∫ x : ℝ, c₀ * v (t, x) ^ p * f (t, x) ^ 2) (Icc 0 T₁) := by
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  let vt : ℝ × ℝ → ℝ := fun q ↦ derivWithin (fun s ↦ v (s, q.2)) (Icc 0 T₁) q.1
  let ft : ℝ × ℝ → ℝ := fun q ↦ derivWithin (fun s ↦ f (s, q.2)) (Icc 0 T₁) q.1
  have hu_diff : UniqueDiffOn ℝ (Icc 0 T₁ ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc hT₁).prod uniqueDiffOn_univ
  have hvt_cd : ContDiffOn ℝ ∞ vt (Icc 0 T₁ ×ˢ univ) := by
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ v (Icc 0 T₁ ×ˢ univ) q (1, 0))
        (Icc 0 T₁ ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
        (hv_cd.fderivWithin hu_diff (by simp))
    refine hfd.congr fun q hq ↦ ?_
    have hd := (hv_cd.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hsl : HasDerivWithinAt (fun s ↦ (s, q.2)) (1, 0) (Icc 0 T₁) q.1 :=
      (hasDerivWithinAt_id q.1 (Icc 0 T₁)).prodMk (hasDerivWithinAt_const q.1 (Icc 0 T₁) q.2)
    have hmaps : MapsTo (fun s ↦ (s, q.2)) (Icc 0 T₁) (Icc 0 T₁ ×ˢ univ) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    exact (HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hd hsl hmaps).derivWithin
      (uniqueDiffOn_Icc hT₁ q.1 hq.1)
  have hft_cd : ContDiffOn ℝ ∞ ft (Icc 0 T₁ ×ˢ univ) := by
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderivWithin ℝ f (Icc 0 T₁ ×ˢ univ) q (1, 0))
        (Icc 0 T₁ ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp_contDiffOn
        (hf_cd.fderivWithin hu_diff (by simp))
    refine hfd.congr fun q hq ↦ ?_
    have hd := (hf_cd.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hsl : HasDerivWithinAt (fun s ↦ (s, q.2)) (1, 0) (Icc 0 T₁) q.1 :=
      (hasDerivWithinAt_id q.1 (Icc 0 T₁)).prodMk (hasDerivWithinAt_const q.1 (Icc 0 T₁) q.2)
    have hmaps : MapsTo (fun s ↦ (s, q.2)) (Icc 0 T₁) (Icc 0 T₁ ×ˢ univ) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    exact (HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hd hsl hmaps).derivWithin
      (uniqueDiffOn_Icc hT₁ q.1 hq.1)
  let e : ℝ × ℝ → ℝ := fun q ↦ c₀ * v q ^ p * f q ^ 2
  let et : ℝ × ℝ → ℝ := fun q ↦
    c₀ * (p * v q ^ (p - 1) * vt q) * f q ^ 2 + c₀ * v q ^ p * (2 * f q * ft q)
  have he_cd : ContDiffOn ℝ ∞ e (Icc 0 T₁ ×ˢ univ) :=
    (contDiffOn_const.mul (contDiffOn_rpow_of_pos hv_cd (fun q hq ↦
      hv_pos q.1 hq.1 q.2) p)).mul (hf_cd.pow 2)
  have het_cd : ContDiffOn ℝ ∞ et (Icc 0 T₁ ×ˢ univ) :=
    ((contDiffOn_const.mul ((contDiffOn_const.mul
      (contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (p - 1))).mul
      hvt_cd)).mul (hf_cd.pow 2)).add
    ((contDiffOn_const.mul (contDiffOn_rpow_of_pos hv_cd (fun q hq ↦
      hv_pos q.1 hq.1 q.2) p)).mul ((contDiffOn_const.mul hf_cd).mul hft_cd))
  have hdt : ∀ t ∈ Icc 0 T₁, ∀ x, HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc 0 T₁) t := by
    intro t ht x
    have hdv : HasDerivWithinAt (fun s ↦ v (s, x)) (vt (t, x)) (Icc 0 T₁) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 t ht x
    have hdf : HasDerivWithinAt (fun s ↦ f (s, x)) (ft (t, x)) (Icc 0 T₁) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hf_cd 0 t ht x
    have hvp : HasDerivWithinAt (fun s ↦ v (s, x) ^ p)
        (p * v (t, x) ^ (p - 1) * vt (t, x)) (Icc 0 T₁) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := p)).comp_hasDerivWithinAt
          t hdv
    have hf2 : HasDerivWithinAt (fun s ↦ f (s, x) ^ 2) (2 * f (t, x) * ft (t, x)) (Icc 0 T₁) t := by
      simpa only [sq] using (hdf.fun_mul hdf).congr_deriv (by ring)
    exact (hvp.const_mul c₀).fun_mul hf2
  have hpow_p : ∃ M_p ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x, |v (t, x) ^ p| ≤ M_p := by
    refine ⟨max (c_s ^ p) (C_s ^ p), le_trans (by positivity) (le_max_left _ _), fun t ht x ↦ ?_⟩
    exact rpow_le_max_of_mem_Icc hc_s (hv_bd t ht x) p
  have hpow_pm1 : ∃ M_pm1 ≥ 0, ∀ t ∈ Icc 0 T₁, ∀ x, |v (t, x) ^ (p - 1)| ≤ M_pm1 := by
    refine ⟨max (c_s ^ (p - 1)) (C_s ^ (p - 1)), le_trans (by positivity) (le_max_left _ _),
      fun t ht x ↦ ?_⟩
    exact rpow_le_max_of_mem_Icc hc_s (hv_bd t ht x) (p - 1)
  obtain ⟨M_p, hMp_nn, hMp_bd⟩ := hpow_p
  obtain ⟨M_pm1, hMpm1_nn, hMpm1_bd⟩ := hpow_pm1
  have hMvt_nn : 0 ≤ M_vt := (abs_nonneg _).trans (hvt_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  have hKf_nn : 0 ≤ K_f := (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hf_l2 0 (left_mem_Icc.2 hT₁.le)).2
  have hKft_nn : 0 ≤ K_ft := (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (hft_l2 0 (left_mem_Icc.2 hT₁.le)).2
  let C_1 : ℝ := |c₀| * |p| * M_pm1 * M_vt
  let C_2 : ℝ := |c₀| * M_p
  have he_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ e (t, x)) volume := fun t ht ↦ by
    have hcont : Continuous (fun x ↦ e (t, x)) := (contDiff_snd_slice_slab he_cd ht).continuous
    refine ((hf_l2 t ht).1.integrable_sq.const_mul (|c₀| * M_p)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [e]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f (t, x)))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hMp_bd t ht x) (abs_nonneg _)) (sq_nonneg _)
  have het_pt : ∀ t ∈ Icc 0 T₁, ∀ x, |et (t, x)| ≤
      (C_1 + C_2) * f (t, x) ^ 2 + C_2 * ft (t, x) ^ 2 := by
    intro t ht x
    have h1 : |c₀ * (p * v (t, x) ^ (p - 1) * vt (t, x)) * f (t, x) ^ 2| ≤ C_1 * f (t, x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f (t, x)))]
      have hm1 : |p| * |v (t, x) ^ (p - 1)| ≤ |p| * M_pm1 :=
        mul_le_mul_of_nonneg_left (hMpm1_bd t ht x) (abs_nonneg _)
      have hm2 : |p| * |v (t, x) ^ (p - 1)| * |vt (t, x)| ≤ |p| * M_pm1 * M_vt :=
        mul_le_mul hm1 (hvt_bd t ht x) (abs_nonneg _) (by positivity)
      have hm3 : |c₀| * (|p| * |v (t, x) ^ (p - 1)| * |vt (t, x)|) ≤ C_1 := by
        dsimp only [C_1]
        calc |c₀| * (|p| * |v (t, x) ^ (p - 1)| * |vt (t, x)|)
          _ ≤ |c₀| * (|p| * M_pm1 * M_vt) := mul_le_mul_of_nonneg_left hm2 (abs_nonneg _)
          _ = |c₀| * |p| * M_pm1 * M_vt := by ring
      exact mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
    have h2 : |c₀ * v (t, x) ^ p * (2 * f (t, x) * ft (t, x))| ≤
        C_2 * (f (t, x) ^ 2 + ft (t, x) ^ 2) := by
      have hff : |2 * f (t, x) * ft (t, x)| ≤ f (t, x) ^ 2 + ft (t, x) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        have hr : |f (t, x)| ^ 2 + |ft (t, x)| ^ 2 - 2 * |f (t, x)| * |ft (t, x)| =
            (|f (t, x)| - |ft (t, x)|) ^ 2 := by ring
        rw [sq_abs, sq_abs] at hr
        linarith [sq_nonneg (|f (t, x)| - |ft (t, x)|)]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMp_bd t ht x) (abs_nonneg _)) hff
        (abs_nonneg _) (by positivity)
    have htri := abs_add_le (c₀ * (p * v (t, x) ^ (p - 1) * vt (t, x)) * f (t, x) ^ 2)
      (c₀ * v (t, x) ^ p * (2 * f (t, x) * ft (t, x)))
    dsimp only [et]
    linarith
  have het_int : ∀ t ∈ Icc 0 T₁, Integrable (fun x ↦ et (t, x)) volume := fun t ht ↦ by
    have hdom : Integrable (fun x ↦ (C_1 + C_2) * f (t, x) ^ 2 + C_2 * ft (t, x) ^ 2) volume :=
      ((hf_l2 t ht).1.integrable_sq.const_mul _).add ((hft_l2 t ht).1.integrable_sq.const_mul _)
    exact hdom.mono' (contDiff_snd_slice_slab het_cd ht).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact het_pt t ht x)
  have het_bd : ∃ M ≥ 0, ∀ t ∈ Icc 0 T₁, (∫ x : ℝ, |et (t, x)|) ≤ M := by
    refine ⟨(C_1 + C_2) * K_f + C_2 * K_ft, by positivity, fun t ht ↦ ?_⟩
    have hdom : Integrable (fun x ↦ (C_1 + C_2) * f (t, x) ^ 2 + C_2 * ft (t, x) ^ 2) volume :=
      ((hf_l2 t ht).1.integrable_sq.const_mul _).add ((hft_l2 t ht).1.integrable_sq.const_mul _)
    calc (∫ x : ℝ, |et (t, x)|)
      _ ≤ ∫ x : ℝ, ((C_1 + C_2) * f (t, x) ^ 2 + C_2 * ft (t, x) ^ 2) :=
          integral_mono (het_int t ht).abs hdom (het_pt t ht)
      _ = (C_1 + C_2) * (∫ x : ℝ, f (t, x) ^ 2) + C_2 * (∫ x : ℝ, ft (t, x) ^ 2) := by
          rw [integral_add ((hf_l2 t ht).1.integrable_sq.const_mul _)
            ((hft_l2 t ht).1.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ (C_1 + C_2) * K_f + C_2 * K_ft :=
          add_le_add (mul_le_mul_of_nonneg_left (hf_l2 t ht).2 (by positivity))
            (mul_le_mul_of_nonneg_left (hft_l2 t ht).2 (by positivity))
  exact (integral_sub_eq_integral_time_deriv hT₁ he_cd.continuousOn het_cd.continuousOn
    hdt he_int het_int het_bd).1

/-- Uniform slab `L^2` membership and bounds for `v - V`, `u - U`, and `h - U` with respect to
the Eulerian-pulled-back transition profiles `V` and `U`. -/
theorem slab_eulerian_ref_memLp
    {γ α v_minus u_minus v_plus u_plus T₁ c_s C_s B_s : ℝ}
    (hγ : 1 < γ) (hα : 0 < α)
    (hT₁ : 0 < T₁) (hc_s : 0 < c_s) {v u : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v (Icc 0 T₁ ×ˢ univ))
    (hu_cd : ContDiffOn ℝ ∞ u (Icc 0 T₁ ×ˢ univ))
    (hv_bd : ∀ t ∈ Icc 0 T₁, ∀ x, c_s ≤ v (t, x) ∧ v (t, x) ≤ C_s)
    (hu_bd : ∀ t ∈ Icc 0 T₁, ∀ x, |u (t, x)| ≤ B_s)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u) :
    ∃ K ≥ 0, ∀ t ∈ Icc 0 T₁,
      MemLp (fun x ↦ v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2) ≤ K ∧
      MemLp (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K ∧
      MemLp (fun x ↦ bdEffectiveVelocity γ α 1 v u (t, x) -
        eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
        eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K := by
  have hB_nn : 0 ≤ B_s := (abs_nonneg _).trans (hu_bd 0 (left_mem_Icc.2 hT₁.le) 0)
  let R_s : ℝ := (T₁ * B_s + 2) / c_s
  let R_1 : ℝ := max R_s 1
  have hR1_pos : 0 < R_1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K₀, hK₀_nn, hK₀_bd⟩ := hadm.1
  obtain ⟨K₁, hK₁_nn, hK₁_bd⟩ := hadm.2 1 le_rfl
  let M_V : ℝ := max |v_minus| |v_plus|
  let M_U : ℝ := max |u_minus| |u_plus|
  let C_visc : ℝ := γ * c_s ^ (-α - 1)
  have hCv_nn : 0 ≤ C_visc := by positivity
  let K_diff_v : ℝ := 8 * M_V ^ 2 * R_1
  let K_diff_u : ℝ := 8 * M_U ^ 2 * R_1
  let K : ℝ := 4 * K₀ + 4 * K_diff_v + 4 * K_diff_u + 2 * C_visc ^ 2 * K₁
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  have hy_bd := eulerianCoord_ge_two_and_le_neg_two hT₁ hc_s hv_cd hu_cd
    (fun s hs x ↦ (hv_bd s hs x).1) hu_bd ht
  have hy_cont : Continuous (fun x ↦ eulerianCoord v u (t, x)) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_eulerianCoord_space hv_cd ht x).continuousAt
  have hV_diff_zero : ∀ x, x ∉ Icc (-R_1) R_1 →
      eulerianRefVol v_minus v_plus v u (t, x) - transitionProfile v_minus v_plus x = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    dsimp only [eulerianRefVol]
    rcases hx with h | h
    · have h1 : x ≤ -R_s := by linarith [le_max_left R_s 1]
      have h2 : x ≤ -1 := by linarith [le_max_right R_s 1]
      rw [transitionProfile_of_le_neg_one v_minus v_plus ((hy_bd.2 x h1).trans (by norm_num)),
        transitionProfile_of_le_neg_one v_minus v_plus h2, sub_self]
    · have h1 : R_s ≤ x := by linarith [le_max_left R_s 1]
      have h2 : 1 ≤ x := by linarith [le_max_right R_s 1]
      rw [transitionProfile_of_one_le v_minus v_plus
          ((by norm_num : (1 : ℝ) ≤ 2).trans (hy_bd.1 x h1)),
        transitionProfile_of_one_le v_minus v_plus h2, sub_self]
  have hU_diff_zero : ∀ x, x ∉ Icc (-R_1) R_1 →
      eulerianRefVel u_minus u_plus v u (t, x) - transitionProfile u_minus u_plus x = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    dsimp only [eulerianRefVel]
    rcases hx with h | h
    · have h1 : x ≤ -R_s := by linarith [le_max_left R_s 1]
      have h2 : x ≤ -1 := by linarith [le_max_right R_s 1]
      rw [transitionProfile_of_le_neg_one u_minus u_plus ((hy_bd.2 x h1).trans (by norm_num)),
        transitionProfile_of_le_neg_one u_minus u_plus h2, sub_self]
    · have h1 : R_s ≤ x := by linarith [le_max_left R_s 1]
      have h2 : 1 ≤ x := by linarith [le_max_right R_s 1]
      rw [transitionProfile_of_one_le u_minus u_plus
          ((by norm_num : (1 : ℝ) ≤ 2).trans (hy_bd.1 x h1)),
        transitionProfile_of_one_le u_minus u_plus h2, sub_self]
  have hV_diff_cont : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) -
      transitionProfile v_minus v_plus x) :=
    ((contDiff_transitionProfile v_minus v_plus).continuous.comp hy_cont).sub
      (contDiff_transitionProfile v_minus v_plus).continuous
  have hU_diff_cont : Continuous (fun x ↦ eulerianRefVel u_minus u_plus v u (t, x) -
      transitionProfile u_minus u_plus x) :=
    ((contDiff_transitionProfile u_minus u_plus).continuous.comp hy_cont).sub
      (contDiff_transitionProfile u_minus u_plus).continuous
  have hV_diff_cs : HasCompactSupport (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) -
      transitionProfile v_minus v_plus x) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hn ↦ hx (hV_diff_zero x hn)
  have hU_diff_cs : HasCompactSupport (fun x ↦ eulerianRefVel u_minus u_plus v u (t, x) -
      transitionProfile u_minus u_plus x) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hn ↦ hx (hU_diff_zero x hn)
  have hV_diff_l2 : MemLp (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) -
      transitionProfile v_minus v_plus x) 2 volume :=
    hV_diff_cont.memLp_of_hasCompactSupport hV_diff_cs
  have hU_diff_l2 : MemLp (fun x ↦ eulerianRefVel u_minus u_plus v u (t, x) -
      transitionProfile u_minus u_plus x) 2 volume :=
    hU_diff_cont.memLp_of_hasCompactSupport hU_diff_cs
  have hV_diff_int : (∫ x : ℝ, (eulerianRefVol v_minus v_plus v u (t, x) -
      transitionProfile v_minus v_plus x) ^ 2) ≤ K_diff_v := by
    calc (∫ x : ℝ, (eulerianRefVol v_minus v_plus v u (t, x) -
            transitionProfile v_minus v_plus x) ^ 2)
      _ = ∫ x in Icc (-R_1) R_1, (eulerianRefVol v_minus v_plus v u (t, x) -
            transitionProfile v_minus v_plus x) ^ 2 := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1; ext x
          by_cases hx : x ∈ Icc (-R_1) R_1
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hV_diff_zero x hx, sq, mul_zero]
      _ ≤ ∫ _ in Icc (-R_1) R_1, (2 * M_V) ^ 2 := by
          refine setIntegral_mono_on hV_diff_l2.integrable_sq.integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc fun x _ ↦ ?_
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |eulerianRefVol v_minus v_plus v u (t, x) - transitionProfile v_minus v_plus x|
            _ ≤ |eulerianRefVol v_minus v_plus v u (t, x)| + |transitionProfile v_minus v_plus x| :=
                abs_sub _ _
            _ ≤ M_V + M_V := add_le_add (abs_transitionProfile_le _ _ _)
                (abs_transitionProfile_le _ _ _)
            _ = 2 * M_V := by ring
      _ = K_diff_v := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [K_diff_v]; ring
  have hU_diff_int : (∫ x : ℝ, (eulerianRefVel u_minus u_plus v u (t, x) -
      transitionProfile u_minus u_plus x) ^ 2) ≤ K_diff_u := by
    calc (∫ x : ℝ, (eulerianRefVel u_minus u_plus v u (t, x) -
            transitionProfile u_minus u_plus x) ^ 2)
      _ = ∫ x in Icc (-R_1) R_1, (eulerianRefVel u_minus u_plus v u (t, x) -
            transitionProfile u_minus u_plus x) ^ 2 := by
          rw [← integral_indicator measurableSet_Icc]
          congr 1; ext x
          by_cases hx : x ∈ Icc (-R_1) R_1
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hU_diff_zero x hx, sq, mul_zero]
      _ ≤ ∫ _ in Icc (-R_1) R_1, (2 * M_U) ^ 2 := by
          refine setIntegral_mono_on hU_diff_l2.integrable_sq.integrableOn
            (integrableOn_const (by simp)) measurableSet_Icc fun x _ ↦ ?_
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |eulerianRefVel u_minus u_plus v u (t, x) - transitionProfile u_minus u_plus x|
            _ ≤ |eulerianRefVel u_minus u_plus v u (t, x)| + |transitionProfile u_minus u_plus x| :=
                abs_sub _ _
            _ ≤ M_U + M_U := add_le_add (abs_transitionProfile_le _ _ _)
                (abs_transitionProfile_le _ _ _)
            _ = 2 * M_U := by ring
      _ = K_diff_u := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [K_diff_u]; ring
  obtain ⟨_, _, hv_ref_l2, hu_ref_l2, hK₀_t⟩ := hK₀_bd t ht
  obtain ⟨hvx_l2, hux_l2, hK₁_t⟩ := hK₁_bd t ht
  have hv_ref_int : (∫ x : ℝ, (v (t, x) - transitionProfile v_minus v_plus x) ^ 2) ≤ K₀ :=
    (integral_mono hv_ref_l2.integrable_sq (hv_ref_l2.integrable_sq.add hu_ref_l2.integrable_sq)
      fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans hK₀_t
  have hu_ref_int : (∫ x : ℝ, (u (t, x) - transitionProfile u_minus u_plus x) ^ 2) ≤ K₀ :=
    (integral_mono hu_ref_l2.integrable_sq (hv_ref_l2.integrable_sq.add hu_ref_l2.integrable_sq)
      fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)).trans hK₀_t
  have hvx_int : (∫ x : ℝ, deriv (fun y ↦ v (t, y)) x ^ 2) ≤ K₁ := by
    have h1 := (integral_mono hvx_l2.integrable_sq (hvx_l2.integrable_sq.add hux_l2.integrable_sq)
      fun _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans hK₁_t
    simpa only [iteratedDeriv_one] using h1
  have hvV_eq : (fun x ↦ v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) =
      (fun x ↦ v (t, x) - transitionProfile v_minus v_plus x) -
      (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) - transitionProfile v_minus v_plus x) := by
    ext x; simp only [Pi.sub_apply]; ring
  have huU_eq : (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) =
      (fun x ↦ u (t, x) - transitionProfile u_minus u_plus x) -
      (fun x ↦ eulerianRefVel u_minus u_plus v u (t, x) - transitionProfile u_minus u_plus x) := by
    ext x; simp only [Pi.sub_apply]; ring
  have hvV_l2 : MemLp (fun x ↦ v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) 2 volume := by
    rw [hvV_eq]; exact hv_ref_l2.sub hV_diff_l2
  have huU_l2 : MemLp (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume := by
    rw [huU_eq]; exact hu_ref_l2.sub hU_diff_l2
  have hvV_int : (∫ x : ℝ, (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2) ≤
      2 * K₀ + 2 * K_diff_v := by
    have hdom := (hv_ref_l2.integrable_sq.const_mul 2).add (hV_diff_l2.integrable_sq.const_mul 2)
    calc (∫ x : ℝ, (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2)
      _ ≤ ∫ x : ℝ, (2 * (v (t, x) - transitionProfile v_minus v_plus x) ^ 2 +
            2 * (eulerianRefVol v_minus v_plus v u (t, x) -
              transitionProfile v_minus v_plus x) ^ 2) := by
          refine integral_mono hvV_l2.integrable_sq hdom fun x ↦ ?_
          set a := v (t, x) - transitionProfile v_minus v_plus x
          set b := eulerianRefVol v_minus v_plus v u (t, x) - transitionProfile v_minus v_plus x
          have hr : (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x)) ^ 2 + (a + b) ^ 2 =
              2 * a ^ 2 + 2 * b ^ 2 := by dsimp only [a, b]; ring
          linarith [sq_nonneg (a + b)]
      _ = 2 * (∫ x : ℝ, (v (t, x) - transitionProfile v_minus v_plus x) ^ 2) +
          2 * (∫ x : ℝ, (eulerianRefVol v_minus v_plus v u (t, x) -
            transitionProfile v_minus v_plus x) ^ 2) := by
          rw [integral_add (hv_ref_l2.integrable_sq.const_mul 2)
            (hV_diff_l2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * K₀ + 2 * K_diff_v := by linarith
  have huU_int : (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤
      2 * K₀ + 2 * K_diff_u := by
    have hdom := (hu_ref_l2.integrable_sq.const_mul 2).add (hU_diff_l2.integrable_sq.const_mul 2)
    calc (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2)
      _ ≤ ∫ x : ℝ, (2 * (u (t, x) - transitionProfile u_minus u_plus x) ^ 2 +
            2 * (eulerianRefVel u_minus u_plus v u (t, x) -
              transitionProfile u_minus u_plus x) ^ 2) := by
          refine integral_mono huU_l2.integrable_sq hdom fun x ↦ ?_
          set a := u (t, x) - transitionProfile u_minus u_plus x
          set b := eulerianRefVel u_minus u_plus v u (t, x) - transitionProfile u_minus u_plus x
          have hr : (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 + (a + b) ^ 2 =
              2 * a ^ 2 + 2 * b ^ 2 := by dsimp only [a, b]; ring
          linarith [sq_nonneg (a + b)]
      _ = 2 * (∫ x : ℝ, (u (t, x) - transitionProfile u_minus u_plus x) ^ 2) +
          2 * (∫ x : ℝ, (eulerianRefVel u_minus u_plus v u (t, x) -
            transitionProfile u_minus u_plus x) ^ 2) := by
          rw [integral_add (hu_ref_l2.integrable_sq.const_mul 2)
            (hU_diff_l2.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 2 * K₀ + 2 * K_diff_u := by linarith
  have hvisc_l2 : MemLp (fun x ↦ γ * v (t, x) ^ (-α - 1) *
      deriv (fun y ↦ v (t, y)) x) 2 volume := by
    have hcont : Continuous (fun x ↦ γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x) := by
      have hv_sl := contDiff_snd_slice_slab hv_cd ht
      have hrp : Continuous (fun x ↦ v (t, x) ^ (-α - 1)) :=
        hv_sl.continuous.rpow_const fun x ↦ Or.inl (lt_of_lt_of_le hc_s (hv_bd t ht x).1).ne'
      exact (continuous_const.mul hrp).mul ((contDiff_infty_iff_deriv.1 hv_sl).2).continuous
    refine MemLp.mono (hvx_l2.const_mul C_visc) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hpow : v (t, x) ^ (-α - 1) ≤ c_s ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hγ).le
    calc ‖γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x‖
      _ = γ * v (t, x) ^ (-α - 1) * |deriv (fun y ↦ v (t, y)) x| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans hγ),
            abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hc_s (hv_bd t ht x).1) _)]
      _ ≤ C_visc * |deriv (fun y ↦ v (t, y)) x| :=
          mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
      _ = |C_visc * iteratedDeriv 1 (fun y ↦ v (t, y)) x| := by
          rw [iteratedDeriv_one, abs_mul, abs_of_nonneg hCv_nn]
      _ = ‖C_visc * iteratedDeriv 1 (fun y ↦ v (t, y)) x‖ := (Real.norm_eq_abs _).symm
  have hh_eq : ∀ x, bdEffectiveVelocity γ α 1 v u (t, x) =
      u (t, x) - γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x := fun x ↦ by
    rw [bdEffectiveVelocity_eq_sub_rpow_deriv (zero_lt_one.trans hγ).ne' hα.ne' u
      (Eventually.of_forall fun y ↦ lt_of_lt_of_le hc_s (hv_bd t ht y).1)
      ((contDiff_snd_slice_slab hv_cd ht).differentiable (by simp) x), one_mul]
  have hhU_eq : (fun x ↦ bdEffectiveVelocity γ α 1 v u (t, x) -
      eulerianRefVel u_minus u_plus v u (t, x)) =
      (fun x ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) -
      (fun x ↦ γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x) := by
    ext x; simp only [Pi.sub_apply, hh_eq x]; ring
  have hhU_l2 : MemLp (fun x ↦ bdEffectiveVelocity γ α 1 v u (t, x) -
      eulerianRefVel u_minus u_plus v u (t, x)) 2 volume := by
    rw [hhU_eq]; exact huU_l2.sub hvisc_l2
  have hKdv_nn : 0 ≤ K_diff_v := by positivity
  have hKdu_nn : 0 ≤ K_diff_u := by positivity
  have hhU_int : (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
      eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ K := by
    have hvx_sq : Integrable (fun x ↦ deriv (fun y ↦ v (t, y)) x ^ 2) volume := by
      simpa only [iteratedDeriv_one] using hvx_l2.integrable_sq
    have hdom := (huU_l2.integrable_sq.const_mul 2).add (hvx_sq.const_mul (2 * C_visc ^ 2))
    calc (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
            eulerianRefVel u_minus u_plus v u (t, x)) ^ 2)
      _ ≤ ∫ x : ℝ, (2 * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
            2 * C_visc ^ 2 * deriv (fun y ↦ v (t, y)) x ^ 2) := by
          refine integral_mono hhU_l2.integrable_sq hdom fun x ↦ ?_
          set a := u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)
          set b := γ * v (t, x) ^ (-α - 1) * deriv (fun y ↦ v (t, y)) x
          have hvx_pos : 0 < v (t, x) := lt_of_lt_of_le hc_s (hv_bd t ht x).1
          have hpow : v (t, x) ^ (-α - 1) ≤ c_s ^ (-α - 1) :=
            Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht x).1 (by linarith)
          have hb_le : b ^ 2 ≤ C_visc ^ 2 * deriv (fun y ↦ v (t, y)) x ^ 2 := by
            have h1 : γ * v (t, x) ^ (-α - 1) ≤ C_visc :=
              mul_le_mul_of_nonneg_left hpow (zero_lt_one.trans hγ).le
            have h2 : (γ * v (t, x) ^ (-α - 1)) ^ 2 ≤ C_visc ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (zero_lt_one.trans hγ).le
                (Real.rpow_pos_of_pos hvx_pos _).le) h1 2
            calc b ^ 2 = (γ * v (t, x) ^ (-α - 1)) ^ 2 * deriv (fun y ↦ v (t, y)) x ^ 2 := by
                  dsimp only [b]; ring
              _ ≤ C_visc ^ 2 * deriv (fun y ↦ v (t, y)) x ^ 2 :=
                  mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          have hr : (bdEffectiveVelocity γ α 1 v u (t, x) -
              eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 + (a + b) ^ 2 =
              2 * a ^ 2 + 2 * b ^ 2 := by
            rw [hh_eq x]; dsimp only [a, b]; ring
          linarith [sq_nonneg (a + b)]
      _ = 2 * (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) +
          2 * C_visc ^ 2 * (∫ x : ℝ, deriv (fun y ↦ v (t, y)) x ^ 2) := by
          rw [integral_add (huU_l2.integrable_sq.const_mul 2)
            (hvx_sq.const_mul (2 * C_visc ^ 2)), integral_const_mul, integral_const_mul]
      _ ≤ K := by
          have hm := mul_le_mul_of_nonneg_left hvx_int (show 0 ≤ 2 * C_visc ^ 2 by positivity)
          dsimp only [K]; linarith
  refine ⟨hvV_l2, ?_, huU_l2, ?_, hhU_l2, hhU_int⟩
  · dsimp only [K]; linarith [mul_nonneg (sq_nonneg C_visc) hK₁_nn]
  · dsimp only [K]; linarith [mul_nonneg (sq_nonneg C_visc) hK₁_nn]

end SlabEnergyPropagation

end CompressibleNavierStokes
