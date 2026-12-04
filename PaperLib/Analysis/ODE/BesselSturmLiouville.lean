/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselZero
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

/-!
# Bessel Sturm–Liouville Reduction and `W^{1,2}` Branch Selection

Bessel-to-Sturm–Liouville differential equation reduction under the square-root change of variables
`x = k √(b - α)` on an arbitrary interval `(a, b) ⊆ ℝ`, together with Sobolev `W^{1,2}(a, b)`
branch selection at the singular endpoint `α = b` separating regular even-order Bessel modes
`J_{2m}(k √(b - α))` from the singular Weber–Bessel mode `Y₀(k √(b - α))`. All results are proved
under standard Lean axioms.

## Main results

* `PaperLib.ODE.bessel_sturmLiouville_ode`, `PaperLib.ODE.sturmLiouville_besselJ_sqrt_sub`,
  `PaperLib.ODE.sturmLiouville_besselYInt_sqrt_sub`: transformation of Bessel's ODE of real
  order `ν` (and integer order `n`) under `x = k √(b - α)` into the singular Sturm–Liouville
  equation `((b - α) y'(α))' + (k² / 4 - ν² / (4 (b - α))) y(α) = 0` on `(a, b)`.
* `PaperLib.ODE.exists_w1p_besselJ_even_sqrt_sub`: membership of
  `α ↦ J_{2m}(k √(b - α))` in `W^{1,2}(a, b)` via the smooth reduced factor
  `Real.besselJReduced`.
* `PaperLib.ODE.hasDerivAt_besselYInt_zero_sqrt_sub`,
  `PaperLib.ODE.tendsto_sub_mul_deriv_besselYInt_zero_sqrt_sub`,
  `PaperLib.ODE.not_integrableOn_deriv_besselYInt_zero_sqrt_sub_sq`,
  `PaperLib.ODE.not_exists_w1p_besselYInt_zero_sqrt_sub`: explicit derivative, `-1 / π` boundary
  blow-up rate as `α → b⁻`, non-integrability of `(y')²`, and rejection of
  `α ↦ Y₀(k √(b - α))` from `W^{1,2}(a, b)` for `k > 0` and `a < b`.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Wiley, 1989,
  DOI `10.1002/9783527617210`.
* P. Hartman, *Ordinary Differential Equations*, 2nd ed., SIAM, 2002,
  DOI `10.1137/1.9780898719222`.
* H. D. Niessen and A. Zettl, "Singular Sturm–Liouville Problems: The Friedrichs Extension and
  Comparison of Eigenvalues", *Proc. London Math. Soc.* (3) **64** (1992), 545–578,
  DOI `10.1112/plms/s3-64.3.545`.
* A. Zettl, *Sturm–Liouville Theory*, Mathematical Surveys and Monographs Vol. 121, AMS, 2010,
  DOI `10.1090/surv/121`.
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Topology

namespace PaperLib.ODE

open Real

/-! ### 1. Bessel-to-Sturm–Liouville ODE Reduction -/

private lemma hasDerivAt_mul_sqrt_sub {k b α : ℝ} (hα : α < b) :
    HasDerivAt (fun t : ℝ ↦ k * Real.sqrt (b - t)) (-k / (2 * Real.sqrt (b - α))) α := by
  have h1 : HasDerivAt (fun t : ℝ ↦ b - t) (-1) α := (hasDerivAt_id' α).const_sub b
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (b - α))) (b - α) :=
    hasDerivAt_sqrt (sub_ne_zero.mpr hα.ne')
  refine ((h2.comp α h1).const_mul k).congr_deriv ?_
  ring

/-- **Bessel-to-Sturm–Liouville ODE reduction**: if `f : ℝ → ℝ` is `C²` on `(0, ∞)` and satisfies
Bessel's equation `x² f''(x) + x f'(x) + (x² - ν²) f(x) = 0` for all `x > 0`, then for any
`k > 0`, `y(α) = f(k √(b - α))` satisfies
`((b - α) y'(α))' + (k² / 4 - ν² / (4 (b - α))) y(α) = 0` on `(a, b)`. -/
public theorem bessel_sturmLiouville_ode {f : ℝ → ℝ} {ν : ℝ}
    (hf_cd : ∀ x > 0, ContDiffAt ℝ 2 f x)
    (hf_ode : ∀ x > 0, x ^ 2 * deriv (deriv f) x + x * deriv f x + (x ^ 2 - ν ^ 2) * f x = 0)
    {k a b α : ℝ} (hk : 0 < k) (hα : α ∈ Ioo a b) :
    deriv (fun t ↦ (b - t) * deriv (fun s ↦ f (k * Real.sqrt (b - s))) t) α +
      (k ^ 2 / 4 - ν ^ 2 / (4 * (b - α))) * f (k * Real.sqrt (b - α)) = 0 := by
  set x : ℝ → ℝ := fun t ↦ k * Real.sqrt (b - t)
  have hx_pos : ∀ t ∈ Ioo a b, 0 < x t := fun t ht ↦
    mul_pos hk (Real.sqrt_pos.mpr (sub_pos.mpr ht.2))
  have hderiv_eq : EqOn (fun t ↦ (b - t) * deriv (fun s ↦ f (x s)) t)
      (fun t ↦ -(1 / 2 : ℝ) * (x t * deriv f (x t))) (Ioo a b) := by
    intro t ht
    dsimp only
    have hxt : 0 < x t := hx_pos t ht
    have hfx : HasDerivAt f (deriv f (x t)) (x t) :=
      ((hf_cd (x t) hxt).differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ f (x s))
        (deriv f (x t) * (-k / (2 * Real.sqrt (b - t)))) t :=
      hfx.comp t (hasDerivAt_mul_sqrt_sub ht.2)
    rw [hcomp.deriv]
    have hsq : Real.sqrt (b - t) * Real.sqrt (b - t) = b - t :=
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2.le)
    have hsqrt_ne : Real.sqrt (b - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
    dsimp only [x]
    calc (b - t) * (deriv f (k * Real.sqrt (b - t)) * (-k / (2 * Real.sqrt (b - t))))
        = (Real.sqrt (b - t) * Real.sqrt (b - t)) *
            (deriv f (k * Real.sqrt (b - t)) * (-k / (2 * Real.sqrt (b - t)))) := by rw [hsq]
      _ = -(1 / 2 : ℝ) * (k * Real.sqrt (b - t) * deriv f (k * Real.sqrt (b - t))) := by
            field_simp
  have hev : (fun t ↦ (b - t) * deriv (fun s ↦ f (x s)) t) =ᶠ[𝓝 α]
      fun t ↦ -(1 / 2 : ℝ) * (x t * deriv f (x t)) :=
    eventuallyEq_of_mem (Ioo_mem_nhds hα.1 hα.2) hderiv_eq
  have hxα : 0 < x α := hx_pos α hα
  have hd_df : HasDerivAt (deriv f) (deriv (deriv f) (x α)) (x α) := by
    have hcd1 : ContDiffAt ℝ 1 (deriv f) (x α) := by
      rw [← contDiffWithinAt_univ]
      have hd_within := (hf_cd (x α) hxα).contDiffWithinAt.derivWithin (m := 1) uniqueDiffOn_univ
        (by norm_num) (mem_univ _)
      rwa [derivWithin_univ] at hd_within
    exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
  have hd_prod : HasDerivAt (fun z ↦ z * deriv f z)
      (1 * deriv f (x α) + x α * deriv (deriv f) (x α)) (x α) :=
    (hasDerivAt_id' (x α)).mul hd_df
  have hd_comp : HasDerivAt (fun t ↦ (b - t) * deriv (fun s ↦ f (x s)) t)
      (-(1 / 2 : ℝ) * ((1 * deriv f (x α) + x α * deriv (deriv f) (x α)) *
        (-k / (2 * Real.sqrt (b - α))))) α := by
    have hc := (hd_prod.comp α (hasDerivAt_mul_sqrt_sub hα.2)).const_mul (-(1 / 2 : ℝ))
    have hc' : HasDerivAt (fun t ↦ -(1 / 2 : ℝ) * (x t * deriv f (x t)))
        (-(1 / 2 : ℝ) * ((1 * deriv f (x α) + x α * deriv (deriv f) (x α)) *
          (-k / (2 * Real.sqrt (b - α))))) α := by
      convert hc using 1
      · rfl
    exact hc'.congr_of_eventuallyEq hev
  rw [hd_comp.deriv]
  have hode := hf_ode (x α) hxα
  have hsub_ode : deriv f (x α) + x α * deriv (deriv f) (x α) =
      -((x α ^ 2 - ν ^ 2) / x α) * f (x α) := by
    apply mul_left_cancel₀ hxα.ne'
    field_simp [hxα.ne']
    linear_combination hode
  rw [one_mul, hsub_ode]
  have hsqrt_ne : Real.sqrt (b - α) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hα.2)).ne'
  have hbα_ne : b - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hsq : Real.sqrt (b - α) ^ 2 = b - α := Real.sq_sqrt (sub_nonneg.mpr hα.2.le)
  dsimp only [x]
  field_simp [hk.ne', hsqrt_ne, hbα_ne]
  rw [hsq]
  ring

/-- `α ↦ Real.besselJ ν (k * Real.sqrt (b - α))` solves
`((b - α) y'(α))' + (k² / 4 - ν² / (4 (b - α))) y(α) = 0` on `(a, b)` for every real order
`ν : ℝ` and `k > 0`. -/
public theorem sturmLiouville_besselJ_sqrt_sub (ν : ℝ) {k a b α : ℝ} (hk : 0 < k)
    (hα : α ∈ Ioo a b) :
    deriv (fun t ↦ (b - t) * deriv (fun s ↦ besselJ ν (k * Real.sqrt (b - s))) t) α +
      (k ^ 2 / 4 - ν ^ 2 / (4 * (b - α))) * besselJ ν (k * Real.sqrt (b - α)) = 0 :=
  bessel_sturmLiouville_ode
    (fun _ hx ↦ ((contDiffOn_besselJ ν).contDiffAt (Ioi_mem_nhds hx)).of_le (by norm_num))
    (fun _ hx ↦ sq_mul_deriv_deriv_besselJ_add ν hx) hk hα

/-- `α ↦ Real.besselYInt n (k * Real.sqrt (b - α))` solves
`((b - α) y'(α))' + (k² / 4 - n² / (4 (b - α))) y(α) = 0` on `(a, b)` for every integer order
`n : ℤ` and `k > 0`. -/
public theorem sturmLiouville_besselYInt_sqrt_sub (n : ℤ) {k a b α : ℝ} (hk : 0 < k)
    (hα : α ∈ Ioo a b) :
    deriv (fun t ↦ (b - t) * deriv (fun s ↦ besselYInt n (k * Real.sqrt (b - s))) t) α +
      (k ^ 2 / 4 - (n : ℝ) ^ 2 / (4 * (b - α))) * besselYInt n (k * Real.sqrt (b - α)) = 0 :=
  bessel_sturmLiouville_ode
    (fun _ hx ↦ (contDiffAt_besselYInt n hx).of_le (by norm_num))
    (fun _ hx ↦ sq_mul_deriv_deriv_besselYInt_add n hx) hk hα

/-! ### 2. Sobolev `W^{1,2}(a, b)` Branch Selection at the Singular Endpoint `α = b` -/

/-- **Regular `W^{1,2}(a, b)` branch selection for even-order Bessel modes**: for every `m : ℕ`
and `k, a, b : ℝ`, `α ↦ Real.besselJ (2 * m) (k * Real.sqrt (b - α))` agrees with a `C^∞`
function on `(-∞, b]` via `Real.besselJReduced` and therefore lies in `W^{1,2}(a, b)`. -/
public theorem exists_w1p_besselJ_even_sqrt_sub (m : ℕ) (k a b : ℝ) :
    ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)]
        fun α ↦ besselJ ((2 * m : ℕ) : ℝ) (k * Real.sqrt (b - α)) := by
  by_cases hab : a < b
  · let ytilde : ℝ → ℝ := fun α ↦
      (k ^ 2 * (b - α) / 4) ^ m * besselJReduced (2 * m) (k ^ 2 * (b - α))
    have hinner_cd : ContDiff ℝ 1 (fun α : ℝ ↦ k ^ 2 * (b - α)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    have hpow_cd : ContDiff ℝ 1 (fun α : ℝ ↦ (k ^ 2 * (b - α) / 4) ^ m) :=
      (hinner_cd.div_const 4).pow m
    have hred_cd : ContDiff ℝ 1 (fun α : ℝ ↦ besselJReduced (2 * m) (k ^ 2 * (b - α))) :=
      ((contDiff_besselJReduced (2 * m)).of_le (by norm_num)).comp hinner_cd
    have hytilde_cd : ContDiff ℝ 1 ytilde := hpow_cd.mul hred_cd
    have heq : ∀ α ≤ b, besselJ ((2 * m : ℕ) : ℝ) (k * Real.sqrt (b - α)) = ytilde α :=
      fun α hα ↦ by
        rw [besselJ_natCast_eq_pow_mul_besselJReduced (2 * m) (k * Real.sqrt (b - α))]
        have hsq : Real.sqrt (b - α) ^ 2 = b - α := Real.sq_sqrt (sub_nonneg.mpr hα)
        have harg : (k * Real.sqrt (b - α)) ^ 2 = k ^ 2 * (b - α) := by
          rw [mul_pow, hsq]
        have hpow : (k * Real.sqrt (b - α) / 2) ^ (2 * m) = (k ^ 2 * (b - α) / 4) ^ m := by
          rw [pow_mul]
          congr 1
          rw [div_pow, mul_pow, hsq]
          norm_num
        rw [hpow, harg]
    obtain ⟨u, huv, -⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)
        isOpen_univ hytilde_cd.contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
    refine ⟨u, ?_⟩
    filter_upwards [huv, ae_restrict_mem measurableSet_Ioo] with α hα hmem
    exact hα.trans (heq α hmem.2.le).symm
  · refine ⟨0, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    exact False.elim (not_lt_of_ge (not_lt.mp hab) (hα.1.trans hα.2))

/-- Derivative formula
`(d/dα)[Y₀(k √(b - α))] = k / (2 √(b - α)) Y₁(k √(b - α))` for `k > 0` and `α < b`. -/
public theorem hasDerivAt_besselYInt_zero_sqrt_sub {k b α : ℝ} (hk : 0 < k) (hα : α < b) :
    HasDerivAt (fun t ↦ besselYInt 0 (k * Real.sqrt (b - t)))
      (k / (2 * Real.sqrt (b - α)) * besselYInt 1 (k * Real.sqrt (b - α))) α := by
  have hx_pos : 0 < k * Real.sqrt (b - α) := mul_pos hk (Real.sqrt_pos.mpr (sub_pos.mpr hα))
  refine ((hasDerivAt_besselYInt_zero hx_pos).comp α (hasDerivAt_mul_sqrt_sub hα)).congr_deriv ?_
  ring

/-- Boundary blow-up rate
`lim_{α → b⁻} (b - α) (d/dα)[Y₀(k √(b - α))] = -1 / π` for `k > 0`. -/
public theorem tendsto_sub_mul_deriv_besselYInt_zero_sqrt_sub {k b : ℝ} (hk : 0 < k) :
    Tendsto (fun α ↦ (b - α) * deriv (fun t ↦ besselYInt 0 (k * Real.sqrt (b - t))) α)
      (𝓝[<] b) (𝓝 (-1 / Real.pi)) := by
  have hx_tendsto : Tendsto (fun α : ℝ ↦ k * Real.sqrt (b - α)) (𝓝[<] b) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun α : ℝ ↦ k * Real.sqrt (b - α)) :=
        continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))
      simpa using (hc.continuousAt (x := b)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α (hα : α < b)
      exact mul_pos hk (Real.sqrt_pos.mpr (sub_pos.mpr hα))
  have hy1 := (tendsto_pow_mul_besselYInt_natCast (le_rfl : 1 ≤ 1)).comp hx_tendsto
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one] at hy1
  have hev :
      (fun α ↦ (b - α) * deriv (fun t ↦ besselYInt 0 (k * Real.sqrt (b - t))) α) =ᶠ[𝓝[<] b]
        fun α ↦ (1 / 2 : ℝ) *
          ((k * Real.sqrt (b - α)) * besselYInt 1 (k * Real.sqrt (b - α))) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α < b)
    rw [(hasDerivAt_besselYInt_zero_sqrt_sub hk hα).deriv]
    have hsq : Real.sqrt (b - α) * Real.sqrt (b - α) = b - α :=
      Real.mul_self_sqrt (sub_nonneg.mpr hα.le)
    have hsqrt_ne : Real.sqrt (b - α) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hα)).ne'
    calc (b - α) * (k / (2 * Real.sqrt (b - α)) * besselYInt 1 (k * Real.sqrt (b - α)))
        = (Real.sqrt (b - α) * Real.sqrt (b - α)) *
            (k / (2 * Real.sqrt (b - α)) * besselYInt 1 (k * Real.sqrt (b - α))) := by rw [hsq]
      _ = (1 / 2 : ℝ) * ((k * Real.sqrt (b - α)) * besselYInt 1 (k * Real.sqrt (b - α))) := by
            field_simp
  rw [tendsto_congr' hev]
  have hlim := hy1.const_mul (1 / 2 : ℝ)
  convert hlim using 1
  · funext α; simp [Function.comp_apply]
  · congr 1; ring

/-- Non-integrability on `(a, b)` of `(d/dα)[Y₀(k √(b - α))]²` (`k > 0`, `a < b`) due to its
`π⁻² (b - α)⁻²` singularity as `α → b⁻`. -/
public theorem not_integrableOn_deriv_besselYInt_zero_sqrt_sub_sq {k a b : ℝ} (hk : 0 < k)
    (hab : a < b) :
    ¬ IntegrableOn (fun α ↦ deriv (fun t ↦ besselYInt 0 (k * Real.sqrt (b - t))) α ^ 2)
      (Ioo a b) volume := by
  intro hint
  set g : ℝ → ℝ := fun α ↦ deriv (fun t ↦ besselYInt 0 (k * Real.sqrt (b - t))) α
  have hsq_tendsto :
      Tendsto (fun α ↦ ((b - α) * g α) ^ 2) (𝓝[<] b) (𝓝 (1 / Real.pi ^ 2)) := by
    have ht := (tendsto_sub_mul_deriv_besselYInt_zero_sqrt_sub hk (b := b)).pow 2
    rwa [show (-1 / Real.pi) ^ 2 = 1 / Real.pi ^ 2 by ring] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsq_tendsto
    (1 / (2 * Real.pi ^ 2)) (by positivity)
  set a₀ := max ((a + b) / 2) (b - δ / 2)
  have ha_lt_a₀ : a < a₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha₀_lt : a₀ < b := max_lt (by linarith) (by linarith)
  have hlow : ∀ α ∈ Ioo a₀ b, 1 / (2 * Real.pi ^ 2) * (b - α)⁻¹ ^ 2 ≤ g α ^ 2 := by
    intro α hα
    have hα_lt : α < b := hα.2
    have hdist : dist α b < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hα_lt)]
      linarith [le_max_right ((a + b) / 2) (b - δ / 2), hα.1]
    have hbd_dist := hball hα_lt hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hbd_dist
    have hpi : 1 / (2 * Real.pi ^ 2) = 1 / Real.pi ^ 2 - 1 / (2 * Real.pi ^ 2) := by ring
    have hbd : 1 / (2 * Real.pi ^ 2) < ((b - α) * g α) ^ 2 := by linarith [hbd_dist.2, hpi]
    have hbα : b - α ≠ 0 := sub_ne_zero.mpr hα_lt.ne'
    calc 1 / (2 * Real.pi ^ 2) * (b - α)⁻¹ ^ 2
        ≤ ((b - α) * g α) ^ 2 * (b - α)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right hbd.le (sq_nonneg _)
      _ = g α ^ 2 := by field_simp
  set M := ∫ α in Ioo a b, g α ^ 2
  set K := max M 0 + 1
  have hK_pos : 0 < K := by positivity
  set η := min ((b - a₀) / 2) (1 / (4 * Real.pi ^ 2 * K))
  have hη_pos : 0 < η := lt_min (half_pos (sub_pos.mpr ha₀_lt))
    (div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hK_pos))
  set c := b - η
  have ha₀c : a₀ < c := by
    have hη_le : η ≤ (b - a₀) / 2 := min_le_left _ _
    linarith
  have hc_lt : c < b := by linarith
  have hsub_ab : Ioo a₀ c ⊆ Ioo a b := Ioo_subset_Ioo ha_lt_a₀.le hc_lt.le
  have hmono : ∫ α in Ioo a₀ c, g α ^ 2 ≤ M :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ h ↦ hsub_ab h)
  have hint_ac :
      IntegrableOn (fun α ↦ 1 / (2 * Real.pi ^ 2) * (b - α)⁻¹ ^ 2) (Ioo a₀ c) volume :=
    (hint.mono_set hsub_ab).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      rw [Real.norm_of_nonneg (by positivity)]
      exact hlow α ⟨hα.1, hα.2.trans hc_lt⟩)
  have hlow_int : ∫ α in Ioo a₀ c, 1 / (2 * Real.pi ^ 2) * (b - α)⁻¹ ^ 2 ≤
      ∫ α in Ioo a₀ c, g α ^ 2 :=
    setIntegral_mono_on hint_ac (hint.mono_set hsub_ab) measurableSet_Ioo
      fun α hα ↦ hlow α ⟨hα.1, hα.2.trans hc_lt⟩
  have hftc : ∫ α in Ioo a₀ c, (b - α)⁻¹ ^ 2 = (b - c)⁻¹ - (b - a₀)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha₀c.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ (b - t)⁻¹) ?_ ?_
    · intro α hα
      rw [uIcc_of_le ha₀c.le] at hα
      have hbα : b - α ≠ 0 := by linarith [hα.2]
      have hsub : HasDerivAt (fun t : ℝ ↦ b - t) (-1) α := (hasDerivAt_id' α).const_sub b
      refine (hsub.inv hbα).congr_deriv ?_
      field_simp
    · refine ContinuousOn.intervalIntegrable_of_Icc ha₀c.le fun α hα ↦ ?_
      have hbα : b - α ≠ 0 := by linarith [hα.2]
      exact ((continuousAt_const.sub continuousAt_id).inv₀ hbα).pow 2 |>.continuousWithinAt
  have hbig : M < 1 / (2 * Real.pi ^ 2) * ((b - c)⁻¹ - (b - a₀)⁻¹) := by
    have hbc_eq : b - c = η := by ring
    have hη_le1 : η ≤ (b - a₀) / 2 := min_le_left _ _
    have hη_le2 : η ≤ 1 / (4 * Real.pi ^ 2 * K) := min_le_right _ _
    have h2η_le : 2 * η ≤ b - a₀ := by linarith
    have hinv_a₀ : (b - a₀)⁻¹ ≤ (2 * η)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) h2η_le
    have hinv_c : 4 * Real.pi ^ 2 * K ≤ η⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_one_div (by positivity : 0 < 4 * Real.pi ^ 2 * K) hη_pos).mpr hη_le2
    have hdiff_ge : 2 * Real.pi ^ 2 * K ≤ (b - c)⁻¹ - (b - a₀)⁻¹ := by
      calc (b - c)⁻¹ - (b - a₀)⁻¹
          ≥ η⁻¹ - (2 * η)⁻¹ := by rw [hbc_eq]; exact sub_le_sub_left hinv_a₀ _
        _ = (1 / 2 : ℝ) * η⁻¹ := by field_simp; ring
        _ ≥ (1 / 2 : ℝ) * (4 * Real.pi ^ 2 * K) := mul_le_mul_of_nonneg_left hinv_c (by norm_num)
        _ = 2 * Real.pi ^ 2 * K := by ring
    have hprod_ge : K ≤ 1 / (2 * Real.pi ^ 2) * ((b - c)⁻¹ - (b - a₀)⁻¹) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge
        (by positivity : 0 ≤ 1 / (2 * Real.pi ^ 2))
      have hcancel : 1 / (2 * Real.pi ^ 2) * (2 * Real.pi ^ 2 * K) = K := by
        field_simp [Real.pi_ne_zero]
      rwa [hcancel] at hmul
    dsimp only [K] at hprod_ge
    linarith [le_max_left M 0]
  rw [integral_const_mul, hftc] at hlow_int
  linarith

/-- **Singular `Y₀(k √(b - α))` branch rejection**: for every `k > 0` and `a < b`,
`α ↦ Real.besselYInt 0 (k * Real.sqrt (b - α))` does NOT lie in `W^{1,2}(a, b)`. -/
public theorem not_exists_w1p_besselYInt_zero_sqrt_sub {k a b : ℝ} (hk : 0 < k) (hab : a < b) :
    ¬ ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo a b)]
        fun α ↦ besselYInt 0 (k * Real.sqrt (b - α)) := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  rintro ⟨u, hu⟩
  let y : ℝ → ℝ := fun α ↦ besselYInt 0 (k * Real.sqrt (b - α))
  let w : ℝ → ℝ := fun α ↦
    TauCeti.W1p.intervalRepresentativeL hab u (projIcc a b hab.le α)
  have hy_cont : ContinuousOn y (Ioo a b) := fun α hα ↦ by
    have hinner : ContinuousAt (fun t : ℝ ↦ k * Real.sqrt (b - t)) α :=
      ContinuousAt.mul continuousAt_const
        (ContinuousAt.sqrt (continuousAt_const.sub continuousAt_id))
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ k * Real.sqrt (b - t)) (g := besselYInt 0)
      (contDiffAt_besselYInt 0 (mul_pos hk (Real.sqrt_pos.mpr (sub_pos.mpr hα.2)))).continuousAt
      hinner).continuousWithinAt
  have hw_cont : ContinuousOn w (Ioo a b) :=
    ((TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp
      continuous_projIcc).continuousOn
  have hw_ae_y : w =ᵐ[volume.restrict (Ioo a b)] y :=
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u).symm.trans hu
  have heq_on : EqOn w y (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hw_ae_y isOpen_Ioo hw_cont hy_cont
  have hgrad_ae : TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo a b)] deriv y := by
    have hder := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u
    change ∀ᵐ α ∂volume.restrict (Ioo a b), TauCeti.W1p.gradient u α = deriv y α
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hder] with α hα hmem
    have hmem_uIoc : α ∈ uIoc a b := by
      rw [uIoc_of_le hab.le]
      exact Ioo_subset_Ioc_self hmem
    have hderiv_w : deriv w α = TauCeti.W1p.gradient u α := (hα hmem_uIoc).deriv
    have hev : w =ᶠ[𝓝 α] y := eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 hmem.2) heq_on
    rw [← hderiv_w, hev.deriv_eq]
  have hint_u : Integrable (fun α ↦ ‖TauCeti.W1p.gradient u α‖ ^ 2)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have hint_y : IntegrableOn (fun α ↦ deriv y α ^ 2) (Ioo a b) volume := by
    refine hint_u.congr ?_
    filter_upwards [hgrad_ae] with α hα
    rw [hα, Real.norm_eq_abs, sq_abs]
  exact not_integrableOn_deriv_besselYInt_zero_sqrt_sub_sq hk hab hint_y

/-! ### 3. Unit-Interval Specialization -/

example :
    (deriv (fun t ↦ (1 - t) * deriv (fun s ↦ besselJ 0 (Real.sqrt (1 - s))) t) (1 / 2) +
        (1 / 4 : ℝ) * besselJ 0 (Real.sqrt (1 - 1 / 2)) = 0) ∧
      (deriv (fun t ↦ (1 - t) * deriv (fun s ↦ besselYInt 0 (Real.sqrt (1 - s))) t) (1 / 2) +
        (1 / 4 : ℝ) * besselYInt 0 (Real.sqrt (1 - 1 / 2)) = 0) ∧
      (∃ u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 1)]
          fun α ↦ besselJ 0 (Real.sqrt (1 - α))) ∧
      ¬ (∃ u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 1)]
          fun α ↦ besselYInt 0 (Real.sqrt (1 - α))) := by
  have hmem : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hJ := sturmLiouville_besselJ_sqrt_sub 0 (k := 1) (a := 0) (b := 1) zero_lt_one hmem
  have hY := sturmLiouville_besselYInt_sqrt_sub 0 (k := 1) (a := 0) (b := 1) zero_lt_one hmem
  simp only [one_mul, one_pow, zero_pow (by norm_num : 2 ≠ 0), Int.cast_zero, zero_div, sub_zero]
    at hJ hY
  have hW1 := exists_w1p_besselJ_even_sqrt_sub 0 1 0 1
  simp only [mul_zero, Nat.cast_zero, one_mul] at hW1
  have hW2 := not_exists_w1p_besselYInt_zero_sqrt_sub (k := 1) (a := 0) (b := 1)
    zero_lt_one zero_lt_one
  simp only [one_mul] at hW2
  exact ⟨hJ, hY, hW1, hW2⟩

end PaperLib.ODE
