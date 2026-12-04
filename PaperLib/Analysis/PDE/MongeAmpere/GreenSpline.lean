/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedMollify

import PaperLib.Analysis.PDE.MongeAmpere.LinearizedBarrier
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# Spline-Tested Green's Identities and Explicit Driftless ABP Volume Bound

This module provides the elementary `C²` test-function calculus, Green's integral inequalities,
and explicit volume-form Aleksandrov–Bakelman–Pucci (ABP) estimate underlying the interior `L^q`
(`q > n / 2`) maximum principle for driftless linearized Monge–Ampère equations (`L_{u, 0} v = f`):

* `posSpline`, `posSplineDeriv`, `posSplineDeriv2`: a piecewise-polynomial `C²(ℝ)` approximation
  of `r ↦ max r 0` supported in `[δ, ∞)`, with `0 ≤ posSpline' ≤ 1`, `posSpline'' ≥ 0`, and
  uniform error `max r 0 - 2 * δ ≤ posSpline δ r ≤ max r 0`.
* `setIntegral_posSpline_mul_op_eq`: applying Piola integration by parts twice avoids any
  second-derivative chain rule and yields
  `∫_U φ_δ(g) L_{u,0} w = ∫_U w φ_δ'(g) L_{u,0} g + ∫_U w φ_δ''(g) ⟨∇g, cof(D²u) ∇g⟩`.
* `setIntegral_posPart_sub_le`: universal `L¹` bound for `(G - M)_+` on open `V` tested against a
  barrier `b ∈ [-H, 0]` with `L_{u,0} b ≥ c_b > 0`.
* `green_representation_le`: integral representation upper bound
  `∫_D (v - m) ψ ≤ ∫_D G |f|` obtained via `G_σ = G + σ(t - u)` and sending `σ → 0⁺`, `ε₀ → 0⁺`.
* `driftless_abp_volume_bound`: uniform explicit volume-form ABP bound without exponential factors,
  `ω_n (w x / (2 R)) ^ n ≤ C_rhs ^ n * Lam * volume.real V`.
* `le_mul_add_div_pow_of_pow_le`: 5-line elementary Young-type inequality avoiding `Real.rpow`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereCofactor det_mongeAmpereHessian mongeAmpereCofactor
  mongeAmpereCofactor_isSymm mongeAmpereCofactor_posDef mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_apply mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Elementary `C²(ℝ)` positive-part cubic–quartic spline -/

/-- Piecewise quartic `C²(ℝ)` approximation to `r ↦ max r 0`, vanishing on `(-∞, δ]` and equal
to `r - (3 / 2) * δ` on `[2 * δ, ∞)`. -/
private def posSpline (δ r : ℝ) : ℝ :=
  if r ≤ δ then 0
  else if r ≤ 2 * δ then δ * (((r - δ) / δ) ^ 3 - (1 / 2) * ((r - δ) / δ) ^ 4)
  else r - (3 / 2) * δ

/-- First derivative of `posSpline δ`, vanishing on `(-∞, δ]` and equal to `1` on `[2 * δ, ∞)`. -/
private def posSplineDeriv (δ r : ℝ) : ℝ :=
  if r ≤ δ then 0
  else if r ≤ 2 * δ then 3 * ((r - δ) / δ) ^ 2 - 2 * ((r - δ) / δ) ^ 3
  else 1

/-- Second derivative of `posSpline δ`, nonnegative everywhere and supported in `[δ, 2 * δ]`. -/
private def posSplineDeriv2 (δ r : ℝ) : ℝ :=
  if r ≤ δ then 0
  else if r ≤ 2 * δ then (6 / δ) * ((r - δ) / δ) * (1 - (r - δ) / δ)
  else 0

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' a : ℝ}
    (hl : HasDerivWithinAt f f' (Iic a) a) (hr : HasDerivWithinAt f f' (Ici a) a) :
    HasDerivAt f f' a := by
  have huniv : Iic a ∪ Ici a = univ := Set.ext fun x ↦ by simp
  exact (hl.union hr).hasDerivAt (by rw [huniv]; exact univ_mem)

private lemma hasDerivAt_posSpline_poly {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ δ * (((x - δ) / δ) ^ 3 - (1 / 2) * ((x - δ) / δ) ^ 4))
      (3 * ((r - δ) / δ) ^ 2 - 2 * ((r - δ) / δ) ^ 3) r := by
  have ht : HasDerivAt (fun x : ℝ ↦ (x - δ) / δ) δ⁻¹ r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id r).sub_const δ).div_const δ
  have h2 := ht.mul ht
  have h3 := h2.mul ht
  have h4 := (h3.mul ht).const_mul (1 / 2 : ℝ)
  have hcomb := (h3.sub h4).const_mul δ
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · change δ * (((x - δ) / δ) ^ 3 - 1 / 2 * ((x - δ) / δ) ^ 4) =
      δ * ((x - δ) / δ * ((x - δ) / δ) * ((x - δ) / δ) -
        1 / 2 * ((x - δ) / δ * ((x - δ) / δ) * ((x - δ) / δ) * ((x - δ) / δ)))
    ring
  · simp only [Pi.mul_apply]; field_simp [hδ.ne']; ring

private lemma hasDerivAt_posSplineDeriv_poly {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 * ((x - δ) / δ) ^ 2 - 2 * ((x - δ) / δ) ^ 3)
      ((6 / δ) * ((r - δ) / δ) * (1 - (r - δ) / δ)) r := by
  have ht : HasDerivAt (fun x : ℝ ↦ (x - δ) / δ) δ⁻¹ r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id r).sub_const δ).div_const δ
  have h2 := ht.mul ht
  have h3 := h2.mul ht
  have hcomb := (h2.const_mul (3 : ℝ)).sub (h3.const_mul (2 : ℝ))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · change 3 * ((x - δ) / δ) ^ 2 - 2 * ((x - δ) / δ) ^ 3 =
      3 * ((x - δ) / δ * ((x - δ) / δ)) -
        2 * ((x - δ) / δ * ((x - δ) / δ) * ((x - δ) / δ))
    ring
  · simp only [Pi.mul_apply]; field_simp [hδ.ne']; ring

private lemma posSpline_eq_zero_of_le {δ r : ℝ} (hr : r ≤ δ) : posSpline δ r = 0 := by
  simp [posSpline, hr]

private lemma posSpline_nonneg {δ r : ℝ} (hδ : 0 < δ) : 0 ≤ posSpline δ r := by
  unfold posSpline
  split_ifs with h1 h2
  · exact le_rfl
  · set t : ℝ := (r - δ) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have hpoly : 0 ≤ t ^ 3 - (1 / 2) * t ^ 4 := by
      have heq : t ^ 3 - (1 / 2) * t ^ 4 = t ^ 3 * (1 - (1 / 2) * t) := by ring
      rw [heq]
      exact mul_nonneg (pow_nonneg ht0 3) (by linarith)
    exact mul_nonneg hδ.le hpoly
  · linarith

private lemma posSpline_le_max {δ r : ℝ} (hδ : 0 < δ) : posSpline δ r ≤ max r 0 := by
  unfold posSpline
  split_ifs with h1 h2
  · exact le_max_right r 0
  · set t : ℝ := (r - δ) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have hpoly : t ^ 3 - (1 / 2) * t ^ 4 ≤ t := by
      have hdiff : t - (t ^ 3 - (1 / 2) * t ^ 4) =
          t * ((1 - t) * (1 + t) + (1 / 2) * t ^ 3) := by ring
      have hnn : 0 ≤ t * ((1 - t) * (1 + t) + (1 / 2) * t ^ 3) :=
        mul_nonneg ht0 (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      linarith
    have hmul : δ * (t ^ 3 - (1 / 2) * t ^ 4) ≤ δ * t :=
      mul_le_mul_of_nonneg_left hpoly hδ.le
    have hdt : δ * t = r - δ := by simp only [t]; field_simp [hδ.ne']
    exact (hmul.trans (by linarith : δ * t ≤ r)).trans (le_max_left r 0)
  · exact (by linarith : r - (3 / 2) * δ ≤ r).trans (le_max_left r 0)

private lemma max_sub_le_posSpline {δ r : ℝ} (hδ : 0 < δ) : max r 0 - 2 * δ ≤ posSpline δ r := by
  by_cases h1 : r ≤ δ
  · rw [posSpline_eq_zero_of_le h1]
    have : max r 0 ≤ δ := max_le h1 hδ.le
    linarith
  · by_cases h2 : r ≤ 2 * δ
    · have hmax : max r 0 = r := max_eq_left (by linarith)
      rw [hmax]
      exact (by linarith : r - 2 * δ ≤ 0).trans (posSpline_nonneg hδ)
    · have hmax : max r 0 = r := max_eq_left (by linarith)
      rw [hmax]
      simp only [posSpline, h1, h2, ite_false]
      linarith

private lemma posSplineDeriv_eq_zero_of_le {δ r : ℝ} (hr : r ≤ δ) : posSplineDeriv δ r = 0 := by
  simp [posSplineDeriv, hr]

private lemma posSplineDeriv_eq_one_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) :
    posSplineDeriv δ r = 1 := by
  unfold posSplineDeriv
  have hnot1 : ¬ r ≤ δ := by linarith
  by_cases h2 : r ≤ 2 * δ
  · have heq : r = 2 * δ := le_antisymm h2 hr
    subst heq
    have ht : (2 * δ - δ) / δ = 1 := by field_simp [hδ.ne']; ring
    simp [hnot1, ht]
    norm_num
  · simp [hnot1, h2]

private lemma posSplineDeriv_nonneg {δ r : ℝ} (hδ : 0 < δ) : 0 ≤ posSplineDeriv δ r := by
  unfold posSplineDeriv
  split_ifs with h1 h2
  · exact le_rfl
  · set t : ℝ := (r - δ) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have heq : 3 * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 - 2 * t) := by ring
    rw [heq]
    exact mul_nonneg (sq_nonneg t) (by linarith)
  · exact zero_le_one

private lemma posSplineDeriv_le_one {δ r : ℝ} (hδ : 0 < δ) : posSplineDeriv δ r ≤ 1 := by
  unfold posSplineDeriv
  split_ifs with h1 h2
  · exact zero_le_one
  · set t : ℝ := (r - δ) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have heq : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · exact le_rfl

private lemma posSplineDeriv2_nonneg {δ r : ℝ} (hδ : 0 < δ) : 0 ≤ posSplineDeriv2 δ r := by
  unfold posSplineDeriv2
  split_ifs with h1 h2
  · exact le_rfl
  · set t : ℝ := (r - δ) / δ
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hδ.le
    have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) ht0) (by linarith)
  · exact le_rfl

private lemma posSplineDeriv2_eq_zero_of_le {δ r : ℝ} (hr : r ≤ δ) : posSplineDeriv2 δ r = 0 := by
  simp [posSplineDeriv2, hr]

private lemma posSplineDeriv2_eq_zero_of_ge {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) :
    posSplineDeriv2 δ r = 0 := by
  unfold posSplineDeriv2
  have hnot1 : ¬ r ≤ δ := by linarith
  by_cases h2 : r ≤ 2 * δ
  · have heq : r = 2 * δ := le_antisymm h2 hr
    subst heq
    have ht : (2 * δ - δ) / δ = 1 := by field_simp [hδ.ne']; ring
    simp [hnot1, ht]
  · simp [hnot1, h2]

private lemma hasDerivAt_posSpline {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (posSpline δ) (posSplineDeriv δ r) r := by
  let poly : ℝ → ℝ := fun x ↦ δ * (((x - δ) / δ) ^ 3 - (1 / 2) * ((x - δ) / δ) ^ 4)
  rcases lt_trichotomy r δ with hlt | heq | hgt
  · have hev : posSpline δ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact posSpline_eq_zero_of_le (Set.mem_Iio.mp hx).le
    simpa [posSplineDeriv_eq_zero_of_le hlt.le] using
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [heq, posSplineDeriv_eq_zero_of_le le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : posSpline δ =ᶠ[𝓝[Iic δ] δ] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun x hx ↦ posSpline_eq_zero_of_le hx
      exact (hasDerivWithinAt_const δ (Iic δ) (0 : ℝ)).congr_of_eventuallyEq hev
        (posSpline_eq_zero_of_le le_rfl)
    · have hmem : Iio (2 * δ) ∈ 𝓝 δ := Iio_mem_nhds (by linarith)
      have hev : posSpline δ =ᶠ[𝓝[Ici δ] δ] poly := by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hxlt hxge
        have hxlt' : x < 2 * δ := Set.mem_Iio.mp hxlt
        have hxge' : δ ≤ x := Set.mem_Ici.mp hxge
        by_cases hxeq : x = δ
        · subst hxeq; simp [posSpline, poly]
        · have hnot : ¬ x ≤ δ := not_le.mpr (lt_of_le_of_ne hxge' (Ne.symm hxeq))
          have hle2 : x ≤ 2 * δ := le_of_lt hxlt'
          simp [posSpline, poly, hnot, hle2]
      have hd : HasDerivAt poly 0 δ := by
        have h0 := hasDerivAt_posSpline_poly hδ δ
        convert h0 using 1
        simp [sub_self, zero_div]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [posSpline, poly])
  · rcases lt_trichotomy r (2 * δ) with hlt2 | heq2 | hgt2
    · have hev : posSpline δ =ᶠ[𝓝 r] poly := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        have hnot : ¬ x ≤ δ := not_le.mpr hx.1
        simp [posSpline, poly, hnot, hx.2.le]
      have hderiv : posSplineDeriv δ r = 3 * ((r - δ) / δ) ^ 2 - 2 * ((r - δ) / δ) ^ 3 := by
        simp [posSplineDeriv, not_le.mpr hgt, hlt2.le]
      rw [hderiv]
      exact (hasDerivAt_posSpline_poly hδ r).congr_of_eventuallyEq hev
    · rw [heq2, posSplineDeriv_eq_one_of_ge hδ le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hmem : Ioi δ ∈ 𝓝 (2 * δ) := Ioi_mem_nhds (by linarith)
        have hev : posSpline δ =ᶠ[𝓝[Iic (2 * δ)] (2 * δ)] poly := by
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hxgt hxle
          have hxgt' : δ < x := Set.mem_Ioi.mp hxgt
          have hxle' : x ≤ 2 * δ := Set.mem_Iic.mp hxle
          simp only [posSpline, poly, not_le.mpr hxgt', ite_false, hxle', ite_true]
        have hd : HasDerivAt poly 1 (2 * δ) := by
          have ht : (2 * δ - δ) / δ = 1 := by field_simp [hδ.ne']; ring
          have h0 := hasDerivAt_posSpline_poly hδ (2 * δ)
          rw [ht] at h0
          convert h0 using 1
          norm_num
        have hval : posSpline δ (2 * δ) = poly (2 * δ) := by
          have hnot : ¬ 2 * δ ≤ δ := by linarith
          simp [posSpline, poly, hnot]
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev hval
      · have hev : posSpline δ =ᶠ[𝓝[Ici (2 * δ)] (2 * δ)] fun x ↦ x - (3 / 2) * δ := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : 2 * δ ≤ x := Set.mem_Ici.mp hx
          by_cases hxeq : x = 2 * δ
          · subst hxeq
            have hnot : ¬ 2 * δ ≤ δ := by linarith
            simp only [posSpline, hnot, ite_false, le_rfl, ite_true]
            field_simp [hδ.ne']; ring
          · have hgt' : 2 * δ < x := lt_of_le_of_ne hx' (Ne.symm hxeq)
            simp [posSpline, not_le.mpr (by linarith : δ < x), not_le.mpr hgt']
        have hval : posSpline δ (2 * δ) = 2 * δ - (3 / 2) * δ := by
          have hnot : ¬ 2 * δ ≤ δ := by linarith
          simp only [posSpline, hnot, ite_false, le_rfl, ite_true]
          field_simp [hδ.ne']; ring
        have hd : HasDerivAt (fun x : ℝ ↦ x - (3 / 2) * δ) 1 (2 * δ) :=
          (hasDerivAt_id (2 * δ)).sub_const ((3 / 2) * δ)
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev hval
    · have hev : posSpline δ =ᶠ[𝓝 r] fun x ↦ x - (3 / 2) * δ := by
        filter_upwards [Ioi_mem_nhds hgt2] with x hx
        have hx' : 2 * δ < x := Set.mem_Ioi.mp hx
        simp [posSpline, not_le.mpr (by linarith : δ < x), not_le.mpr hx']
      rw [posSplineDeriv_eq_one_of_ge hδ hgt2.le]
      exact ((hasDerivAt_id r).sub_const ((3 / 2) * δ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_posSplineDeriv {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (posSplineDeriv δ) (posSplineDeriv2 δ r) r := by
  let poly : ℝ → ℝ := fun x ↦ 3 * ((x - δ) / δ) ^ 2 - 2 * ((x - δ) / δ) ^ 3
  rcases lt_trichotomy r δ with hlt | heq | hgt
  · have hev : posSplineDeriv δ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact posSplineDeriv_eq_zero_of_le (Set.mem_Iio.mp hx).le
    simpa [posSplineDeriv2_eq_zero_of_le hlt.le] using
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [heq, posSplineDeriv2_eq_zero_of_le le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : posSplineDeriv δ =ᶠ[𝓝[Iic δ] δ] fun _ ↦ (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun x hx ↦ posSplineDeriv_eq_zero_of_le hx
      exact (hasDerivWithinAt_const δ (Iic δ) (0 : ℝ)).congr_of_eventuallyEq hev
        (posSplineDeriv_eq_zero_of_le le_rfl)
    · have hmem : Iio (2 * δ) ∈ 𝓝 δ := Iio_mem_nhds (by linarith)
      have hev : posSplineDeriv δ =ᶠ[𝓝[Ici δ] δ] poly := by
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hxlt hxge
        have hxlt' : x < 2 * δ := Set.mem_Iio.mp hxlt
        have hxge' : δ ≤ x := Set.mem_Ici.mp hxge
        by_cases hxeq : x = δ
        · subst hxeq; simp [posSplineDeriv, poly]
        · simp [posSplineDeriv, poly, not_le.mpr (lt_of_le_of_ne hxge' (Ne.symm hxeq)), hxlt'.le]
      have hd : HasDerivAt poly 0 δ := by
        simpa [sub_self, zero_div] using hasDerivAt_posSplineDeriv_poly hδ δ
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [posSplineDeriv, poly])
  · rcases lt_trichotomy r (2 * δ) with hlt2 | heq2 | hgt2
    · have hev : posSplineDeriv δ =ᶠ[𝓝 r] poly := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        simp [posSplineDeriv, poly, not_le.mpr hx.1, hx.2.le]
      have hderiv : posSplineDeriv2 δ r = (6 / δ) * ((r - δ) / δ) * (1 - (r - δ) / δ) := by
        simp [posSplineDeriv2, not_le.mpr hgt, hlt2.le]
      rw [hderiv]
      exact (hasDerivAt_posSplineDeriv_poly hδ r).congr_of_eventuallyEq hev
    · rw [heq2, posSplineDeriv2_eq_zero_of_ge hδ le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hmem : Ioi δ ∈ 𝓝 (2 * δ) := Ioi_mem_nhds (by linarith)
        have hev : posSplineDeriv δ =ᶠ[𝓝[Iic (2 * δ)] (2 * δ)] poly := by
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hxgt hxle
          have hxgt' : δ < x := Set.mem_Ioi.mp hxgt
          have hxle' : x ≤ 2 * δ := Set.mem_Iic.mp hxle
          simp only [posSplineDeriv, poly, not_le.mpr hxgt', ite_false, hxle', ite_true]
        have hd : HasDerivAt poly 0 (2 * δ) := by
          have ht : (2 * δ - δ) / δ = 1 := by field_simp [hδ.ne']; ring
          have h0 := hasDerivAt_posSplineDeriv_poly hδ (2 * δ)
          rw [ht] at h0
          convert h0 using 1
          norm_num
        have hval : posSplineDeriv δ (2 * δ) = poly (2 * δ) := by
          have hnot : ¬ 2 * δ ≤ δ := by linarith
          simp [posSplineDeriv, poly, hnot]
        exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev hval
      · have hev : posSplineDeriv δ =ᶠ[𝓝[Ici (2 * δ)] (2 * δ)] fun _ ↦ (1 : ℝ) :=
          eventually_nhdsWithin_of_forall fun x hx ↦ posSplineDeriv_eq_one_of_ge hδ hx
        exact (hasDerivWithinAt_const (2 * δ) (Ici (2 * δ)) (1 : ℝ)).congr_of_eventuallyEq hev
          (posSplineDeriv_eq_one_of_ge hδ le_rfl)
    · have hev : posSplineDeriv δ =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt2] with x hx
        exact posSplineDeriv_eq_one_of_ge hδ (Set.mem_Ioi.mp hx).le
      simpa [posSplineDeriv2_eq_zero_of_ge hδ hgt2.le] using
        (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_posSplineDeriv2 {δ : ℝ} (hδ : 0 < δ) : Continuous (posSplineDeriv2 δ) := by
  have heq : posSplineDeriv2 δ = fun r ↦
      (6 / δ) * max (min ((r - δ) / δ) 1) 0 * (1 - max (min ((r - δ) / δ) 1) 0) := by
    ext r
    unfold posSplineDeriv2
    split_ifs with h1 h2
    · have ht : (r - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hmin : min ((r - δ) / δ) 1 = (r - δ) / δ := min_eq_left (ht.trans zero_le_one)
      rw [hmin, max_eq_right ht]; ring
    · have ht0 : 0 ≤ (r - δ) / δ := div_nonneg (by linarith) hδ.le
      have ht1 : (r - δ) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
      rw [min_eq_left ht1, max_eq_left ht0]
    · have ht1 : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
      rw [min_eq_right ht1, max_eq_left zero_le_one]; ring
  rw [heq]
  have hcl : Continuous fun r : ℝ ↦ max (min ((r - δ) / δ) 1) 0 :=
    (((continuous_id.sub continuous_const).div_const δ).min continuous_const).max continuous_const
  exact (continuous_const.mul hcl).mul (continuous_const.sub hcl)

private lemma contDiff_posSplineDeriv {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (posSplineDeriv δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_posSplineDeriv hδ r).differentiableAt, ?_⟩
  have hEq : deriv (posSplineDeriv δ) = posSplineDeriv2 δ := by
    ext r; exact (hasDerivAt_posSplineDeriv hδ r).deriv
  rw [hEq]
  exact continuous_posSplineDeriv2 hδ

private lemma contDiff_posSpline {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (posSpline δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_posSpline hδ r).differentiableAt, ?_⟩
  have hEq : deriv (posSpline δ) = posSplineDeriv δ := by
    ext r; exact (hasDerivAt_posSpline hδ r).deriv
  rw [hEq]
  exact (contDiff_posSplineDeriv hδ).continuous

/-! ### Section 2: Spline-tested Green's identity via double Piola integration by parts -/

private lemma integrableOn_of_continuousOn_compact_support {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hKc : IsCompact K) (hKU : K ⊆ U)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : ContinuousOn F U)
    (hF_zero : ∀ x ∈ U, x ∉ K → F x = 0) :
    IntegrableOn F U volume := by
  classical
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ U then F x else 0
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · exact (hF_cont.continuousAt (hUo.mem_nhds hxU)).congr
        (eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ by simp [G, hy])
    · have hxnot : x ∈ Kᶜ := fun hxK ↦ hxU (hKU hxK)
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hxnot) fun y hy ↦ by
          by_cases hyU : y ∈ U
          · simp only [G, hyU, ite_true]; exact (hF_zero y hyU hy).symm
          · simp only [G, hyU, ite_false])
  have hG_supp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
      by_contra hxK
      apply hx
      by_cases hxU : x ∈ U
      · simp [G, hxU, hF_zero x hxU hxK]
      · simp [G, hxU]
  exact (hG_cont.integrable_of_hasCompactSupport hG_supp).integrableOn.congr_fun
    (fun x hx ↦ by simp [G, hx]) hUo.measurableSet

private lemma matrixBilinearForm_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (a b : EuclideanSpace ℝ (Fin n)) :
    matrixBilinearForm M a b = matrixBilinearForm M b a := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply]
  calc a.ofLp ⬝ᵥ (M *ᵥ b.ofLp)
      = (a.ofLp ᵥ* M) ⬝ᵥ b.ofLp := Matrix.dotProduct_mulVec a.ofLp M b.ofLp
    _ = b.ofLp ⬝ᵥ (a.ofLp ᵥ* M) := dotProduct_comm _ _
    _ = b.ofLp ⬝ᵥ (Mᵀ *ᵥ a.ofLp) := by rw [← Matrix.mulVec_transpose]
    _ = b.ofLp ⬝ᵥ (M *ᵥ a.ofLp) := by rw [hM.eq]

/-- **Double-Piola spline-tested Green's identity**: for `u ∈ C³(U)`, `w, g ∈ C²(U)`, compact
`K ⊆ U`, and `δ > 0` such that `g x < δ` on `U \ K`:
`∫_U posSpline δ (g x) * L_{u,0} w = ∫_U w * posSplineDeriv δ (g x) * L_{u,0} g +`
`∫_U w * posSplineDeriv2 δ (g x) * ⟨∇g, cof(D²u) ∇g⟩`. -/
private lemma setIntegral_posSpline_mul_op_eq {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hKc : IsCompact K) (hKU : K ⊆ U)
    {u w g : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 3 u U) (hw : ContDiffOn ℝ 2 w U) (hg : ContDiffOn ℝ 2 g U)
    (hg_lt : ∀ x ∈ U, x ∉ K → g x < δ) :
    ∫ x in U, posSpline δ (g x) * linearizedMongeAmpereDriftOp u 0 w x =
      (∫ x in U, w x * posSplineDeriv δ (g x) * linearizedMongeAmpereDriftOp u 0 g x) +
        (∫ x in U, w x * posSplineDeriv2 δ (g x) *
          matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) := by
  classical
  let η : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ U then posSpline δ (g x) else 0
  let ξ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ if x ∈ U then w x * posSplineDeriv δ (g x) else 0
  have hw1 : ContDiffOn ℝ 1 w U := hw.of_le one_le_two
  have hg1 : ContDiffOn ℝ 1 g U := hg.of_le one_le_two
  have hη_zero : ∀ x ∉ K, η x = 0 := fun x hxK ↦ by
    by_cases hxU : x ∈ U
    · simp only [η, hxU, ite_true]
      exact posSpline_eq_zero_of_le (hg_lt x hxU hxK).le
    · simp [η, hxU]
  have hξ_zero : ∀ x ∉ K, ξ x = 0 := fun x hxK ↦ by
    by_cases hxU : x ∈ U
    · simp only [ξ, hxU, ite_true]
      rw [posSplineDeriv_eq_zero_of_le (hg_lt x hxU hxK).le, mul_zero]
    · simp [ξ, hxU]
  have hη_tsupp : tsupport η ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hη_zero x hxK)) hKc.isClosed
  have hξ_tsupp : tsupport ξ ⊆ K :=
    closure_minimal (fun x hx ↦ by_contra fun hxK ↦ hx (hξ_zero x hxK)) hKc.isClosed
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦
      by_contra fun hxK ↦ hx (hη_zero x hxK)
  have hξ_supp : HasCompactSupport ξ :=
    HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦
      by_contra fun hxK ↦ hx (hξ_zero x hxK)
  have hη_cd : ContDiff ℝ 1 η := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have hev : η =ᶠ[𝓝 x] fun y ↦ posSpline δ (g y) :=
        eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ by simp [η, hy]
      exact ((contDiff_posSpline hδ).contDiffAt.comp x
        (hg1.contDiffAt (hUo.mem_nhds hxU))).congr_of_eventuallyEq hev
    · have hxK : x ∉ K := fun h ↦ hxU (hKU h)
      have hev : η =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hη_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hξ_cd : ContDiff ℝ 1 ξ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · have hev : ξ =ᶠ[𝓝 x] fun y ↦ w y * posSplineDeriv δ (g y) :=
        eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ by simp [ξ, hy]
      have hd1 := hw1.contDiffAt (hUo.mem_nhds hxU)
      have hd2 := (contDiff_posSplineDeriv hδ).contDiffAt.comp x
        (hg1.contDiffAt (hUo.mem_nhds hxU))
      exact (hd1.mul hd2).congr_of_eventuallyEq hev
    · have hxK : x ∉ K := fun h ↦ hxU (hKU h)
      have hev : ξ =ᶠ[𝓝 x] 0 :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hξ_zero y hy
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Compute gradients of `η` and `ξ` on `U`.
  have hgrad_η : ∀ x ∈ U, ∇ η x = posSplineDeriv δ (g x) • ∇ g x := fun x hxU ↦ by
    have hev : η =ᶠ[𝓝 x] fun y ↦ posSpline δ (g y) :=
      eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ by simp [η, hy]
    have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg1.contDiffAt (hUo.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hdcomp : HasFDerivAt (fun y ↦ posSpline δ (g y))
        (posSplineDeriv δ (g x) • fderiv ℝ g x) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_posSpline hδ (g x)).comp_hasFDerivAt x hdg
    have hfd : fderiv ℝ η x = posSplineDeriv δ (g x) • fderiv ℝ g x := by
      rw [hev.fderiv_eq, hdcomp.fderiv]
    simp only [gradient, hfd, map_smul]
  have hgrad_ξ : ∀ x ∈ U, ∇ ξ x =
      posSplineDeriv δ (g x) • ∇ w x + (w x * posSplineDeriv2 δ (g x)) • ∇ g x := fun x hxU ↦ by
    have hev : ξ =ᶠ[𝓝 x] fun y ↦ w y * posSplineDeriv δ (g y) :=
      eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ by simp [ξ, hy]
    have hdw : HasFDerivAt w (fderiv ℝ w x) x :=
      ((hw1.contDiffAt (hUo.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
      ((hg1.contDiffAt (hUo.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hdψ : HasFDerivAt (fun y ↦ posSplineDeriv δ (g y))
        (posSplineDeriv2 δ (g x) • fderiv ℝ g x) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_posSplineDeriv hδ (g x)).comp_hasFDerivAt x hdg
    have hdmul : HasFDerivAt (fun y ↦ w y * posSplineDeriv δ (g y))
        (w x • (posSplineDeriv2 δ (g x) • fderiv ℝ g x) +
          posSplineDeriv δ (g x) • fderiv ℝ w x) x := hdw.mul hdψ
    have hfd : fderiv ℝ ξ x =
        posSplineDeriv δ (g x) • fderiv ℝ w x +
          (w x * posSplineDeriv2 δ (g x)) • fderiv ℝ g x := by
      rw [hev.fderiv_eq, hdmul.fderiv, smul_smul, add_comm]
    simp only [gradient, hfd, map_add, map_smul]
  -- Piola IBP applied to `(η, w)` and `(ξ, g)`.
  have hpiola1 := setIntegral_matrixBilinearForm_cofactor_eq_neg hUo hu hw hη_cd hη_supp
    (hη_tsupp.trans hKU)
  have hpiola2 := setIntegral_matrixBilinearForm_cofactor_eq_neg hUo hu hg hξ_cd hξ_supp
    (hξ_tsupp.trans hKU)
  -- Continuity and integrability of the two bilinear terms on `U`.
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u U := by
    have h2 : ContDiffOn ℝ 2 u U := hu.of_le (by norm_num)
    simpa using h2
  have hgrad_cont : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ 1 f U →
      ContinuousOn (∇ f) U := fun hf ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hUo le_rfl)
  have hbilin_cont : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      ContinuousOn v₁ U → ContinuousOn v₂ U →
      ContinuousOn (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (v₁ x) (v₂ x)) U := by
    intro v₁ v₂ hv₁ hv₂
    have heq : (fun x ↦ matrixBilinearForm (mongeAmpereCofactor u x) (v₁ x) (v₂ x)) =
        fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          (v₁ x).ofLp i * (mongeAmpereCofactor u x i j * (v₂ x).ofLp j) := by
      ext x; simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [heq]
    have hM_entry : ∀ i j, ContinuousOn (fun x ↦ mongeAmpereCofactor u x i j) U := fun i j ↦
      (contDiffOn_mongeAmpereCofactor_entry (m := 0) hUo hu0 i j).continuousOn
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact ((EuclideanSpace.proj i).continuous.comp_continuousOn hv₁).mul
      ((hM_entry i j).mul ((EuclideanSpace.proj j).continuous.comp_continuousOn hv₂))
  have hgw_cont := hgrad_cont hw1
  have hgg_cont := hgrad_cont hg1
  have hint1 : IntegrableOn (fun x ↦ posSplineDeriv δ (g x) *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ w x) (∇ g x)) U volume :=
    integrableOn_of_continuousOn_compact_support hUo hKc hKU
      (((contDiff_posSplineDeriv hδ).continuous.comp_continuousOn hg1.continuousOn).mul
        (hbilin_cont hgw_cont hgg_cont))
      (fun x hxU hxK ↦ by
        rw [posSplineDeriv_eq_zero_of_le (hg_lt x hxU hxK).le, zero_mul])
  have hint2 : IntegrableOn (fun x ↦ w x * posSplineDeriv2 δ (g x) *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) U volume :=
    integrableOn_of_continuousOn_compact_support hUo hKc hKU
      ((hw1.continuousOn.mul
        ((continuous_posSplineDeriv2 hδ).comp_continuousOn hg1.continuousOn)).mul
        (hbilin_cont hgg_cont hgg_cont))
      (fun x hxU hxK ↦ by
        rw [posSplineDeriv2_eq_zero_of_le (hg_lt x hxU hxK).le, mul_zero, zero_mul])
  have h1_eq : ∫ x in U, matrixBilinearForm (mongeAmpereCofactor u x) (∇ η x) (∇ w x) =
      ∫ x in U, posSplineDeriv δ (g x) *
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ w x) (∇ g x) := by
    refine setIntegral_congr_fun hUo.measurableSet fun x hxU ↦ ?_
    rw [hgrad_η x hxU, map_smul, smul_apply, smul_eq_mul]
    congr 1
    exact matrixBilinearForm_symm
      (mongeAmpereCofactor_isSymm ((hu.contDiffAt (hUo.mem_nhds hxU)).of_le (by norm_num)))
      (∇ g x) (∇ w x)
  have h2_eq : ∫ x in U, matrixBilinearForm (mongeAmpereCofactor u x) (∇ ξ x) (∇ g x) =
      (∫ x in U, posSplineDeriv δ (g x) *
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ w x) (∇ g x)) +
      (∫ x in U, w x * posSplineDeriv2 δ (g x) *
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x)) := by
    rw [← integral_add hint1 hint2]
    refine setIntegral_congr_fun hUo.measurableSet fun x hxU ↦ ?_
    rw [hgrad_ξ x hxU, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hη_rhs : ∫ x in U, η x * linearizedMongeAmpereDriftOp u 0 w x =
      ∫ x in U, posSpline δ (g x) * linearizedMongeAmpereDriftOp u 0 w x :=
    setIntegral_congr_fun hUo.measurableSet fun x hxU ↦ by simp [η, hxU]
  have hξ_rhs : ∫ x in U, ξ x * linearizedMongeAmpereDriftOp u 0 g x =
      ∫ x in U, w x * posSplineDeriv δ (g x) * linearizedMongeAmpereDriftOp u 0 g x :=
    setIntegral_congr_fun hUo.measurableSet fun x hxU ↦ by simp [ξ, hxU]
  rw [h1_eq, hη_rhs] at hpiola1
  rw [h2_eq, hξ_rhs] at hpiola2
  linarith

/-! ### Section 3: Green's `L¹` excess bound and representation upper bound -/

/-- Continuity of `L_{u, 0} w` on an open set `U` for `u, w ∈ C²(U)`. -/
theorem continuousOn_linearizedOp {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hw : ContDiffOn ℝ 2 w U) :
    ContinuousOn (linearizedMongeAmpereDriftOp u 0 w) U := by
  have heq : EqOn (linearizedMongeAmpereDriftOp u 0 w)
      (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        mongeAmpereCofactor u x i j * mongeAmpereHessian w x i j) U := fun x hxU ↦ by
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply, inner_zero_left, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mongeAmpereHessian_apply]
  have hu0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) u U := by simpa using hu
  have hw0 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 2) w U := by simpa using hw
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  exact (contDiffOn_mongeAmpereCofactor_entry (m := 0) hUo hu0 i j).continuousOn.mul
    (contDiffOn_mongeAmpereHessian_entry (m := 0) hUo hw0 i j).continuousOn

/-- Universal `L¹` bound for `(G - M)_+` on an open bounded set `V` where `G ≤ M` on `frontier V`
and `L_{u, 0} G = -ψ` (`ψ ≥ 0`, `∫_V ψ ≤ 1`), tested against a barrier `b ∈ [-H, 0]` with
`L_{u, 0} b ≥ c_b > 0`. Applies both to `∫_{D_t} G` (`M = 0`, `b = u - t`) and to
`∫_{S_{k-1} ∩ D_t} (G - M_{k-1})_+` (`b = d_u(x₀, ·) - h_{k-1}`). -/
theorem setIntegral_posPart_sub_le {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    {u G b ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M H c_b : ℝ}
    (hH : 0 ≤ H) (hcb : 0 < c_b)
    (hu_cd : ContDiffOn ℝ 3 u V) (hu_conv : ConvexOn ℝ V u)
    (hdet_pos : ∀ x ∈ V, 0 < mongeAmpereDet u x)
    (hG_cont : ContinuousOn G (closure V)) (hG_cd : ContDiffOn ℝ 2 G V)
    (hG_fr : ∀ z ∈ frontier V, G z ≤ M)
    (hG_pde : ∀ x ∈ V, linearizedMongeAmpereDriftOp u 0 G x = -ψ x)
    (_hψ_cont : ContinuousOn ψ V) (hψ_nn : ∀ x ∈ V, 0 ≤ ψ x)
    (hψ_int : IntegrableOn ψ V volume) (hψ_le1 : ∫ x in V, ψ x ≤ 1)
    (hb_cd : ContDiffOn ℝ 2 b V) (hb_lo : ∀ x ∈ V, -H ≤ b x) (hb_hi : ∀ x ∈ V, b x ≤ 0)
    (hb_op : ∀ x ∈ V, c_b ≤ linearizedMongeAmpereDriftOp u 0 b x) :
    ∫ x in V, max (G x - M) 0 ≤ H / c_b := by
  have hG_int : IntegrableOn (fun x ↦ max (G x - M) 0) V volume := by
    have hc : ContinuousOn (fun x ↦ max (G x - M) 0) (closure V) :=
      (hG_cont.sub continuousOn_const).sup continuousOn_const
    exact (hc.integrableOn_compact hVb.isCompact_closure).mono_set subset_closure
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set volV : ℝ := volume.real V
  have hvolV_nn : 0 ≤ volV := ENNReal.toReal_nonneg
  set δ : ℝ := ε / (2 * (volV + 1))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ G x - M
  have hg_cd : ContDiffOn ℝ 2 g V := hG_cd.sub contDiffOn_const
  have hg_cont : ContinuousOn g (closure V) := hG_cont.sub continuousOn_const
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure V | δ ≤ g x}
  have hK_cl : IsClosed K :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK_comp : IsCompact K := hVb.isCompact_closure.of_isClosed_subset hK_cl fun _ hx ↦ hx.1
  have hK_sub : K ⊆ V := fun x hx ↦ by
    by_contra hnotV
    have hfr : x ∈ frontier V := hVo.frontier_eq.symm ▸ ⟨hx.1, hnotV⟩
    have : G x - M ≤ 0 := sub_nonpos.mpr (hG_fr x hfr)
    linarith [hx.2]
  have hg_lt : ∀ x ∈ V, x ∉ K → g x < δ := fun x hxV hxK ↦
    lt_of_not_ge fun hge ↦ hxK ⟨subset_closure hxV, hge⟩
  have hid := setIntegral_posSpline_mul_op_eq hVo hK_comp hK_sub hδ_pos hu_cd hb_cd hg_cd hg_lt
  have hLg : ∀ x ∈ V, linearizedMongeAmpereDriftOp u 0 g x = -ψ x := fun x hxV ↦ by
    have hconst := (linearizedMongeAmpereDriftOp_const u 0 M V 0).1 x
    rw [show g = G - (fun _ ↦ M) from rfl,
      linearizedMongeAmpereDriftOp_sub u 0 (hG_cd.contDiffAt (hVo.mem_nhds hxV)) contDiffAt_const,
      hconst, sub_zero, hG_pde x hxV]
  have hu_cd2 : ContDiffOn ℝ 2 u V := hu_cd.of_le (by norm_num)
  have hint_pos : IntegrableOn (fun x ↦ posSpline δ (g x)) V volume :=
    integrableOn_of_continuousOn_compact_support hVo hK_comp hK_sub
      ((contDiff_posSpline hδ_pos).continuous.comp_continuousOn (hg_cd.continuousOn))
      (fun x hxV hxK ↦ posSpline_eq_zero_of_le (hg_lt x hxV hxK).le)
  have hint_lhs : IntegrableOn
      (fun x ↦ posSpline δ (g x) * linearizedMongeAmpereDriftOp u 0 b x) V volume :=
    integrableOn_of_continuousOn_compact_support hVo hK_comp hK_sub
      (((contDiff_posSpline hδ_pos).continuous.comp_continuousOn hg_cd.continuousOn).mul
        (continuousOn_linearizedOp hVo hu_cd2 hb_cd))
      (fun x hxV hxK ↦ by rw [posSpline_eq_zero_of_le (hg_lt x hxV hxK).le, zero_mul])
  have hcb_le_lhs : c_b * ∫ x in V, posSpline δ (g x) ≤
      ∫ x in V, posSpline δ (g x) * linearizedMongeAmpereDriftOp u 0 b x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_pos.const_mul c_b) hint_lhs hVo.measurableSet fun x hxV ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hb_op x hxV) (posSpline_nonneg hδ_pos)
  have hint_rhs1 : IntegrableOn
      (fun x ↦ b x * posSplineDeriv δ (g x) * linearizedMongeAmpereDriftOp u 0 g x) V volume :=
    integrableOn_of_continuousOn_compact_support hVo hK_comp hK_sub
      ((hb_cd.continuousOn.mul
        ((contDiff_posSplineDeriv hδ_pos).continuous.comp_continuousOn hg_cd.continuousOn)).mul
        (continuousOn_linearizedOp hVo hu_cd2 hg_cd))
      (fun x hxV hxK ↦ by
        rw [posSplineDeriv_eq_zero_of_le (hg_lt x hxV hxK).le, mul_zero, zero_mul])
  have hrhs1_le : ∫ x in V, b x * posSplineDeriv δ (g x) *
      linearizedMongeAmpereDriftOp u 0 g x ≤ H := by
    have hmono : ∫ x in V, b x * posSplineDeriv δ (g x) *
        linearizedMongeAmpereDriftOp u 0 g x ≤ ∫ x in V, H * ψ x := by
      refine setIntegral_mono_on hint_rhs1 (hψ_int.const_mul H) hVo.measurableSet fun x hxV ↦ ?_
      rw [hLg x hxV]
      have hnb : 0 ≤ -b x := neg_nonneg.mpr (hb_hi x hxV)
      have hnb_le : -b x ≤ H := by linarith [hb_lo x hxV]
      have hpd0 : 0 ≤ posSplineDeriv δ (g x) := posSplineDeriv_nonneg hδ_pos
      have hpd1 : posSplineDeriv δ (g x) ≤ 1 := posSplineDeriv_le_one hδ_pos
      have hprod : (-b x) * posSplineDeriv δ (g x) ≤ H :=
        (mul_le_mul_of_nonneg_left hpd1 hnb).trans (by linarith)
      calc b x * posSplineDeriv δ (g x) * (-ψ x)
          = (-b x) * posSplineDeriv δ (g x) * ψ x := by ring
        _ ≤ H * ψ x := mul_le_mul_of_nonneg_right hprod (hψ_nn x hxV)
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hψ_le1 hH).trans_eq (mul_one H))
  have hrhs2_nonpos : ∫ x in V, b x * posSplineDeriv2 δ (g x) *
      matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) ≤ 0 := by
    refine setIntegral_nonpos hVo.measurableSet fun x hxV ↦ ?_
    have hH_psd : (mongeAmpereHessian u x).PosSemidef :=
      mongeAmpereHessian_posSemidef_of_convexOn hVo hu_conv hu_cd2 hxV
    have hH_pd : (mongeAmpereHessian u x).PosDef :=
      hH_psd.posDef_iff_det_ne_zero.mpr (by rw [det_mongeAmpereHessian]; exact (hdet_pos x hxV).ne')
    have hcof_psd := (mongeAmpereCofactor_posDef hH_pd).posSemidef
    have hQ_nn : 0 ≤ matrixBilinearForm (mongeAmpereCofactor u x) (∇ g x) (∇ g x) := by
      rw [matrixBilinearForm_apply]
      simpa [star_trivial] using hcof_psd.dotProduct_mulVec_nonneg (∇ g x).ofLp
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (hb_hi x hxV) (posSplineDeriv2_nonneg hδ_pos)) hQ_nn
  have hspline_le : ∫ x in V, posSpline δ (g x) ≤ H / c_b := by
    rw [le_div_iff₀' hcb]; linarith
  have hdiff_le : (∫ x in V, max (G x - M) 0) - (∫ x in V, posSpline δ (g x)) ≤ 2 * δ * volV := by
    have hsub : (∫ x in V, max (G x - M) 0) - (∫ x in V, posSpline δ (g x)) =
        ∫ x in V, (max (g x) 0 - posSpline δ (g x)) := (integral_sub hG_int hint_pos).symm
    rw [hsub]
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ 2 * δ) V volume :=
      integrableOn_const hVb.measure_lt_top.ne
    have hmono : ∫ x in V, (max (g x) 0 - posSpline δ (g x)) ≤ ∫ _ in V, (2 * δ) :=
      setIntegral_mono_on (hG_int.sub hint_pos) hconst_int hVo.measurableSet fun x _ ↦ by
        linarith [max_sub_le_posSpline hδ_pos (r := g x)]
    rw [setIntegral_const, smul_eq_mul] at hmono
    linarith [show volV * (2 * δ) = 2 * δ * volV by ring]
  have h2δ : 2 * δ * volV ≤ ε := by
    simp only [δ]
    have hpos : 0 < 2 * (volV + 1) := by linarith
    have h1 : 2 * (ε / (2 * (volV + 1))) * volV = ε * (volV / (volV + 1)) := by
      field_simp [hpos.ne']
    rw [h1]
    exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hε.le).trans_eq
      (mul_one ε)
  linarith

/-- **Green's integral representation upper bound** on a sublevel domain `D` with smooth convex
potential `u` (`u < t` on `D`, `u = t` on `frontier D`, `0 ≤ u`, `0 < det D²u ≤ Lam`):
for `G ≥ 0` with `G = 0` on `frontier D` and `L_{u, 0} G = -ψ` (`ψ ≥ 0` compactly supported in `D`),
and `v ∈ C(closure D) ∩ C²(D)` with `v ≤ m` on `frontier D` and `L_{u, 0} v = f` (`|f| ≤ M_f`),
we have `∫_D (v - m) * ψ ≤ ∫_D G * |f|`. -/
theorem green_representation_le {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D) (hDb : Bornology.IsBounded D)
    {u G v f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {t Lam m M_f : ℝ}
    (ht : 0 ≤ t) (hLam : 0 ≤ Lam) (hMf : 0 ≤ M_f)
    (hu_cd : ContDiffOn ℝ 3 u D) (hu_conv : ConvexOn ℝ D u)
    (hu_cont : ContinuousOn u (closure D))
    (hu_nn : ∀ x ∈ D, 0 ≤ u x) (hu_lt : ∀ x ∈ D, u x < t) (hu_fr : ∀ z ∈ frontier D, u z = t)
    (hdet : ∀ x ∈ D, 0 < mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hG_cont : ContinuousOn G (closure D)) (hG_cd : ContDiffOn ℝ 2 G D)
    (hG_nn : ∀ x ∈ D, 0 ≤ G x) (hG_fr : ∀ z ∈ frontier D, G z = 0)
    (hG_pde : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 G x = -ψ x)
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ D)
    (hv_cont : ContinuousOn v (closure D)) (hv_cd : ContDiffOn ℝ 2 v D)
    (hv_fr : ∀ z ∈ frontier D, v z ≤ m)
    (hf_eq : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 v x = f x)
    (hf_bd : ∀ x ∈ D, |f x| ≤ M_f) :
    ∫ x in D, (v x - m) * ψ x ≤ ∫ x in D, G x * |f x| := by
  have hvol_nn : 0 ≤ volume.real D := ENNReal.toReal_nonneg
  have hu_cd2 : ContDiffOn ℝ 2 u D := hu_cd.of_le (by norm_num)
  have hf_cont : ContinuousOn f D :=
    (continuousOn_linearizedOp hDo hu_cd2 hv_cd).congr fun x hx ↦ (hf_eq x hx).symm
  have hG_int_f : IntegrableOn (fun x ↦ G x * |f x|) D volume := by
    obtain ⟨M_G, hMG⟩ := (hDb.isCompact_closure.exists_bound_of_continuousOn hG_cont)
    refine Integrable.mono' (integrableOn_const (C := M_G * M_f) hDb.measure_lt_top.ne) ?_ ?_
    · exact ((hG_cont.mono subset_closure).mul hf_cont.abs).aestronglyMeasurable hDo.measurableSet
    · filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      have hG_x : |G x| ≤ M_G := by simpa [Real.norm_eq_abs] using hMG x (subset_closure hx)
      exact mul_le_mul hG_x (hf_bd x hx) (abs_nonneg _) ((abs_nonneg _).trans hG_x)
  have hψ_int : IntegrableOn ψ D volume :=
    (hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn
  have hv_int_ψ : IntegrableOn (fun x ↦ (v x - m) * ψ x) D volume :=
    integrableOn_of_continuousOn_compact_support hDo hψ_supp hψ_sub
      (((hv_cont.mono subset_closure).sub continuousOn_const).mul hψ_cont.continuousOn)
      (fun x _ hxK ↦ by rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero])
  have hψ_int_nn : 0 ≤ ∫ x in D, ψ x := setIntegral_nonneg hDo.measurableSet fun x _ ↦ hψ_nn x
  -- Send `ε₀ → 0⁺` in `w = v - (m + ε₀)`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε₀ : ℝ := ε / ((∫ x in D, ψ x) + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hε (by linarith)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x - (m + ε₀)
  have hw_cont : ContinuousOn w (closure D) := hv_cont.sub continuousOn_const
  have hw_cd : ContDiffOn ℝ 2 w D := hv_cd.sub contDiffOn_const
  have hw_op : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 w x = f x := fun x hx ↦ by
    have hconst := (linearizedMongeAmpereDriftOp_const u 0 (m + ε₀) D 0).1 x
    rw [show w = v - (fun _ ↦ m + ε₀) from rfl,
      linearizedMongeAmpereDriftOp_sub u 0 (hv_cd.contDiffAt (hDo.mem_nhds hx)) contDiffAt_const,
      hconst, sub_zero, hf_eq x hx]
  obtain ⟨M_w, hMw⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hw_cont
  have hMw_nn : 0 ≤ max M_w 0 := le_max_right _ _
  have hw_abs_bd : ∀ x ∈ D, |w x| ≤ max M_w 0 := fun x hx ↦
    (show |w x| ≤ M_w by simpa [Real.norm_eq_abs] using hMw x (subset_closure hx)).trans
      (le_max_left _ _)
  have hmain_w : ∫ x in D, w x * ψ x ≤ ∫ x in D, G x * |f x| := by
    let K_w : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure D | 0 ≤ w x} ∪ tsupport ψ
    have hKw_comp : IsCompact K_w :=
      (hDb.isCompact_closure.of_isClosed_subset
        (hw_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
        fun _ hx ↦ hx.1).union hψ_supp
    have hKw_sub : K_w ⊆ D := by
      rintro x (⟨hxcl, hwx⟩ | hxψ)
      · by_contra hnotD
        have hfr : x ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hxcl, hnotD⟩
        have : v x ≤ m := hv_fr x hfr
        simp only [w] at hwx; linarith
      · exact hψ_sub hxψ
    rcases K_w.eq_empty_or_nonempty with hKw_empty | hKw_ne
    · have hψ_zero : ∀ x ∈ D, ψ x = 0 := fun x _ ↦
        image_eq_zero_of_notMem_tsupport fun hx ↦ by
          have : x ∈ K_w := Or.inr hx; rw [hKw_empty] at this; exact this
      have h0 : ∫ x in D, w x * ψ x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hψ_zero x hx, mul_zero]
      rw [h0]
      exact setIntegral_nonneg hDo.measurableSet fun x hx ↦ mul_nonneg (hG_nn x hx) (abs_nonneg _)
    -- Send `σ → 0⁺` via `G_σ = G + σ * (t - u)`.
    refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
    set B : ℝ := (t * M_f + (n : ℝ) * Lam * max M_w 0) * volume.real D + 1
    have hB_pos : 0 < B := by positivity
    set σ : ℝ := ε₁ / B
    have hσ_pos : 0 < σ := div_pos hε₁ hB_pos
    let Gσ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ G x + σ * (t - u x)
    have hGσ_cont : ContinuousOn Gσ (closure D) :=
      hG_cont.add (continuousOn_const.mul (continuousOn_const.sub hu_cont))
    have hGσ_cd : ContDiffOn ℝ 2 Gσ D :=
      hG_cd.add (contDiffOn_const.mul (contDiffOn_const.sub hu_cd2))
    have hGσ_fr : ∀ z ∈ frontier D, Gσ z = 0 := fun z hz ↦ by
      simp [Gσ, hG_fr z hz, hu_fr z hz]
    obtain ⟨x_min, hx_min_K, hx_min⟩ :=
      hKw_comp.exists_isMinOn hKw_ne (hGσ_cont.mono (hKw_sub.trans subset_closure))
    have hcσ_pos : 0 < Gσ x_min := by
      have hxD : x_min ∈ D := hKw_sub hx_min_K
      have : 0 < t - u x_min := sub_pos.mpr (hu_lt x_min hxD)
      have : 0 ≤ G x_min := hG_nn x_min hxD
      simp only [Gσ]; nlinarith
    set δ : ℝ := Gσ x_min / 4
    have hδ_pos : 0 < δ := by positivity
    let Kδ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure D | δ ≤ Gσ x}
    have hKδ_comp : IsCompact Kδ :=
      hDb.isCompact_closure.of_isClosed_subset
        (hGσ_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici)
        fun _ hx ↦ hx.1
    have hKδ_sub : Kδ ⊆ D := fun x hx ↦ by
      by_contra hnotD
      have hfr : x ∈ frontier D := hDo.frontier_eq.symm ▸ ⟨hx.1, hnotD⟩
      linarith [hGσ_fr x hfr, hx.2]
    have hGσ_lt : ∀ x ∈ D, x ∉ Kδ → Gσ x < δ := fun x hxD hxK ↦
      lt_of_not_ge fun hge ↦ hxK ⟨subset_closure hxD, hge⟩
    have hid := setIntegral_posSpline_mul_op_eq hDo hKδ_comp hKδ_sub hδ_pos hu_cd hw_cd hGσ_cd
      hGσ_lt
    have hLGσ : ∀ x ∈ D, linearizedMongeAmpereDriftOp u 0 Gσ x =
        -ψ x - σ * ((n : ℝ) * mongeAmpereDet u x) := fun x hx ↦ by
      have hG_at := hG_cd.contDiffAt (hDo.mem_nhds hx)
      have hu_at := hu_cd2.contDiffAt (hDo.mem_nhds hx)
      have hsub_at : ContDiffAt ℝ 2 (fun y ↦ t - u y) x := contDiffAt_const.sub hu_at
      have hsmul_at : ContDiffAt ℝ 2 (σ • fun y ↦ t - u y) x := hsub_at.const_smul σ
      have hLsub : linearizedMongeAmpereDriftOp u 0 (fun y ↦ t - u y) x =
          -((n : ℝ) * mongeAmpereDet u x) := by
        have hconst := (linearizedMongeAmpereDriftOp_const u 0 t D 0).1 x
        rw [show (fun y ↦ t - u y) = (fun _ ↦ t) - u from rfl,
          linearizedMongeAmpereDriftOp_sub u 0 contDiffAt_const hu_at, hconst, zero_sub,
          linearizedMongeAmpereDriftOp_self hu_at]
      rw [show Gσ = G + σ • (fun y ↦ t - u y) from by ext y; simp [Gσ, smul_eq_mul],
        linearizedMongeAmpereDriftOp_add u 0 hG_at hsmul_at,
        linearizedMongeAmpereDriftOp_smul, hG_pde x hx, hLsub]
      ring
    -- Term 1: `∫_D posSpline δ (Gσ) * f ≥ -∫_D Gσ * |f|`.
    have hint_lhs : IntegrableOn (fun x ↦ posSpline δ (Gσ x) * f x) D volume :=
      integrableOn_of_continuousOn_compact_support hDo hKδ_comp hKδ_sub
        (((contDiff_posSpline hδ_pos).continuous.comp_continuousOn hGσ_cd.continuousOn).mul hf_cont)
        (fun x hxD hxK ↦ by rw [posSpline_eq_zero_of_le (hGσ_lt x hxD hxK).le, zero_mul])
    have hint_negGσ : IntegrableOn (fun x ↦ -(G x * |f x| + σ * (t * M_f))) D volume :=
      (hG_int_f.add (integrableOn_const hDb.measure_lt_top.ne)).neg
    have hlhs_ge : -((∫ x in D, G x * |f x|) + σ * (t * M_f) * volume.real D) ≤
        ∫ x in D, posSpline δ (Gσ x) * linearizedMongeAmpereDriftOp u 0 w x := by
      have h1 : ∫ x in D, -(G x * |f x| + σ * (t * M_f)) ≤
          ∫ x in D, posSpline δ (Gσ x) * f x := by
        refine setIntegral_mono_on hint_negGσ hint_lhs hDo.measurableSet fun x hx ↦ ?_
        have hGσ_nn : 0 ≤ Gσ x :=
          add_nonneg (hG_nn x hx) (mul_nonneg hσ_pos.le (sub_nonneg.mpr (hu_lt x hx).le))
        have hsp_nn : 0 ≤ posSpline δ (Gσ x) := posSpline_nonneg hδ_pos
        have hsp_le : posSpline δ (Gσ x) ≤ Gσ x := by
          simpa [max_eq_left hGσ_nn] using posSpline_le_max hδ_pos (r := Gσ x)
        have hGσ_le : Gσ x * |f x| ≤ G x * |f x| + σ * (t * M_f) := by
          have htu : t - u x ≤ t := by linarith [hu_nn x hx]
          have hprod : (t - u x) * |f x| ≤ t * M_f :=
            mul_le_mul htu (hf_bd x hx) (abs_nonneg _) ht
          calc Gσ x * |f x|
              = G x * |f x| + σ * ((t - u x) * |f x|) := by simp only [Gσ]; ring
            _ ≤ G x * |f x| + σ * (t * M_f) := by gcongr
        have habs : -(posSpline δ (Gσ x) * |f x|) ≤ posSpline δ (Gσ x) * f x := by
          have := neg_le_abs (f x)
          nlinarith
        linarith [mul_le_mul_of_nonneg_right hsp_le (abs_nonneg (f x))]
      have hcongr : ∫ x in D, posSpline δ (Gσ x) * linearizedMongeAmpereDriftOp u 0 w x =
          ∫ x in D, posSpline δ (Gσ x) * f x :=
        setIntegral_congr_fun hDo.measurableSet fun x hx ↦ by rw [hw_op x hx]
      rw [hcongr]
      have hint_eq : ∫ x in D, -(G x * |f x| + σ * (t * M_f)) =
          -((∫ x in D, G x * |f x|) + σ * (t * M_f) * volume.real D) := by
        rw [integral_neg, integral_add hG_int_f (integrableOn_const hDb.measure_lt_top.ne),
          setIntegral_const, smul_eq_mul, mul_comm (volume.real D)]
      linarith
    -- Term 2: upper bound on `∫_D w * posSplineDeriv δ (Gσ) * L_{u,0} Gσ`.
    have hψ_part : IntegrableOn (fun x ↦ -(w x * ψ x)) D volume :=
      (integrableOn_of_continuousOn_compact_support hDo hψ_supp hψ_sub
        ((hw_cont.mono subset_closure).mul hψ_cont.continuousOn)
        (fun x _ hxK ↦ by
          change w x * ψ x = 0
          rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero])).neg
    have hdet_part : IntegrableOn
        (fun x ↦ w x * posSplineDeriv δ (Gσ x) * linearizedMongeAmpereDriftOp u 0 Gσ x) D volume :=
      integrableOn_of_continuousOn_compact_support hDo hKδ_comp hKδ_sub
        ((hw_cd.continuousOn.mul
          ((contDiff_posSplineDeriv hδ_pos).continuous.comp_continuousOn hGσ_cd.continuousOn)).mul
          (continuousOn_linearizedOp hDo hu_cd2 hGσ_cd))
        (fun x hxD hxK ↦ by
          rw [posSplineDeriv_eq_zero_of_le (hGσ_lt x hxD hxK).le, mul_zero, zero_mul])
    have hrhs1_le : ∫ x in D, w x * posSplineDeriv δ (Gσ x) *
        linearizedMongeAmpereDriftOp u 0 Gσ x ≤
        -(∫ x in D, w x * ψ x) + σ * ((n : ℝ) * Lam * max M_w 0) * volume.real D := by
      have hmono : ∫ x in D, w x * posSplineDeriv δ (Gσ x) *
          linearizedMongeAmpereDriftOp u 0 Gσ x ≤
          ∫ x in D, (-(w x * ψ x) + σ * ((n : ℝ) * Lam * max M_w 0)) := by
        refine setIntegral_mono_on hdet_part
          (hψ_part.add (integrableOn_const hDb.measure_lt_top.ne)) hDo.measurableSet fun x hx ↦ ?_
        rw [hLGσ x hx]
        have hψ_eq : w x * posSplineDeriv δ (Gσ x) * (-ψ x) = -(w x * ψ x) := by
          by_cases hxψ : x ∈ tsupport ψ
          · have hge : 2 * δ ≤ Gσ x := by
              have hle : Gσ x_min ≤ Gσ x := hx_min (Or.inr hxψ)
              simp only [δ]; linarith
            rw [posSplineDeriv_eq_one_of_ge hδ_pos hge]; ring
          · rw [image_eq_zero_of_notMem_tsupport hxψ]; ring
        have hterm2 : w x * posSplineDeriv δ (Gσ x) * (-(σ * ((n : ℝ) * mongeAmpereDet u x))) ≤
            σ * ((n : ℝ) * Lam * max M_w 0) := by
          have hpd_nn : 0 ≤ posSplineDeriv δ (Gσ x) := posSplineDeriv_nonneg hδ_pos
          have hpd_le1 : posSplineDeriv δ (Gσ x) ≤ 1 := posSplineDeriv_le_one hδ_pos
          have hdet_nn : 0 ≤ mongeAmpereDet u x := (hdet x hx).1.le
          have hdet_le : mongeAmpereDet u x ≤ Lam := (hdet x hx).2
          have h1 : |w x * posSplineDeriv δ (Gσ x)| ≤ max M_w 0 := by
            rw [abs_mul, abs_of_nonneg hpd_nn]
            exact (mul_le_mul_of_nonneg_left hpd_le1 (abs_nonneg _)).trans
              (by simpa using hw_abs_bd x hx)
          have h2 : -(w x * posSplineDeriv δ (Gσ x)) ≤ max M_w 0 :=
            (neg_le_abs _).trans h1
          have h3 : 0 ≤ σ * ((n : ℝ) * mongeAmpereDet u x) := by positivity
          calc w x * posSplineDeriv δ (Gσ x) * (-(σ * ((n : ℝ) * mongeAmpereDet u x)))
              = -(w x * posSplineDeriv δ (Gσ x)) * (σ * ((n : ℝ) * mongeAmpereDet u x)) := by ring
            _ ≤ max M_w 0 * (σ * ((n : ℝ) * mongeAmpereDet u x)) :=
                mul_le_mul_of_nonneg_right h2 h3
            _ ≤ max M_w 0 * (σ * ((n : ℝ) * Lam)) := by gcongr
            _ = σ * ((n : ℝ) * Lam * max M_w 0) := by ring
        linarith [show w x * posSplineDeriv δ (Gσ x) * (-ψ x - σ * ((n : ℝ) * mongeAmpereDet u x)) =
          w x * posSplineDeriv δ (Gσ x) * (-ψ x) +
            w x * posSplineDeriv δ (Gσ x) * (-(σ * ((n : ℝ) * mongeAmpereDet u x))) by ring]
      rw [integral_add hψ_part (integrableOn_const hDb.measure_lt_top.ne), integral_neg,
        setIntegral_const, smul_eq_mul, mul_comm (volume.real D)] at hmono
      exact hmono
    -- Term 3: `w x * posSplineDeriv2 δ (Gσ x) * ⟨∇Gσ, A ∇Gσ⟩ ≤ 0` everywhere on `D`.
    have hrhs2_nonpos : ∫ x in D, w x * posSplineDeriv2 δ (Gσ x) *
        matrixBilinearForm (mongeAmpereCofactor u x) (∇ Gσ x) (∇ Gσ x) ≤ 0 := by
      refine setIntegral_nonpos hDo.measurableSet fun x hx ↦ ?_
      by_cases hwx : 0 ≤ w x
      · have hxK : x ∈ K_w := Or.inl ⟨subset_closure hx, hwx⟩
        have hge : 2 * δ ≤ Gσ x := by
          have hle : Gσ x_min ≤ Gσ x := hx_min hxK
          simp only [δ]; linarith
        rw [posSplineDeriv2_eq_zero_of_ge hδ_pos hge, mul_zero, zero_mul]
      · have hH_pd : (mongeAmpereHessian u x).PosDef :=
          (mongeAmpereHessian_posSemidef_of_convexOn hDo hu_conv hu_cd2
            hx).posDef_iff_det_ne_zero.mpr
            (by rw [det_mongeAmpereHessian]; exact (hdet x hx).1.ne')
        have hQ_nn : 0 ≤ matrixBilinearForm (mongeAmpereCofactor u x) (∇ Gσ x) (∇ Gσ x) := by
          rw [matrixBilinearForm_apply]
          simpa [star_trivial] using
            (mongeAmpereCofactor_posDef hH_pd).posSemidef.dotProduct_mulVec_nonneg (∇ Gσ x).ofLp
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hwx) (posSplineDeriv2_nonneg hδ_pos)) hQ_nn
    have hσB : σ * (t * M_f) * volume.real D + σ * ((n : ℝ) * Lam * max M_w 0) * volume.real D ≤
        ε₁ := by
      have heq : σ * (t * M_f) * volume.real D + σ * ((n : ℝ) * Lam * max M_w 0) * volume.real D =
          ε₁ * (((t * M_f + (n : ℝ) * Lam * max M_w 0) * volume.real D) / B) := by
        simp only [σ]; ring
      rw [heq]
      have hle1 : ((t * M_f + (n : ℝ) * Lam * max M_w 0) * volume.real D) / B ≤ 1 :=
        (div_le_one hB_pos).mpr (by simp only [B]; linarith)
      exact (mul_le_mul_of_nonneg_left hle1 hε₁.le).trans_eq (mul_one ε₁)
    linarith
  have hrel : (∫ x in D, (v x - m) * ψ x) - (∫ x in D, w x * ψ x) = ε₀ * (∫ x in D, ψ x) := by
    have hw_int : IntegrableOn (fun x ↦ w x * ψ x) D volume :=
      integrableOn_of_continuousOn_compact_support hDo hψ_supp hψ_sub
        ((hw_cont.mono subset_closure).mul hψ_cont.continuousOn)
        (fun x _ hxK ↦ by rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero])
    rw [← integral_sub hv_int_ψ hw_int, ← integral_const_mul]
    refine setIntegral_congr_fun hDo.measurableSet fun x _ ↦ ?_
    simp only [w]; ring
  have hε0_bd : ε₀ * (∫ x in D, ψ x) ≤ ε := by
    simp only [ε₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < (∫ x in D, ψ x) + 1)]
    nlinarith
  linarith

/-! ### Section 4: Explicit driftless ABP volume bound and elementary Young inequality -/

/-- **Elementary `n`-th power Young-type inequality** (no `Real.rpow` needed):
if `0 ≤ w`, `0 ≤ M`, `0 ≤ B`, `0 < δ`, `1 ≤ n`, and `w ^ n ≤ M ^ (n - 1) * B`, then
`w ≤ δ * M + B / δ ^ (n - 1)`. -/
theorem le_mul_add_div_pow_of_pow_le {n : ℕ} (hn : 1 ≤ n) {w M B δ : ℝ}
    (_hw : 0 ≤ w) (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hpow : w ^ n ≤ M ^ (n - 1) * B) :
    w ≤ δ * M + B / δ ^ (n - 1) := by
  by_contra hgt
  push Not at hgt
  have h1 : δ * M ≤ w := by
    have : 0 ≤ B / δ ^ (n - 1) := by positivity
    linarith
  have hM_le : M ≤ w / δ := (le_div_iff₀' hδ).mpr h1
  have hB_lt : B < w * δ ^ (n - 1) := by
    have hlt : B / δ ^ (n - 1) < w := by
      have : 0 ≤ δ * M := by positivity
      linarith
    exact (div_lt_iff₀ (pow_pos hδ (n - 1))).mp hlt
  have hM_pow : M ^ (n - 1) ≤ (w / δ) ^ (n - 1) := pow_le_pow_left₀ hM hM_le (n - 1)
  have hprod : M ^ (n - 1) * B < w ^ n := by
    have hstep1 : M ^ (n - 1) * B ≤ (w / δ) ^ (n - 1) * B :=
      mul_le_mul_of_nonneg_right hM_pow hB
    have hstep2 : (w / δ) ^ (n - 1) * B < (w / δ) ^ (n - 1) * (w * δ ^ (n - 1)) := by
      have hw_pos : 0 < w := lt_of_le_of_lt (by positivity) hgt
      exact mul_lt_mul_of_pos_left hB_lt (pow_pos (div_pos hw_pos hδ) (n - 1))
    have hsimp : (w / δ) ^ (n - 1) * (w * δ ^ (n - 1)) = w ^ n := by
      rw [div_pow, show w ^ n = w ^ (n - 1) * w from by
        rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp [(pow_pos hδ (n - 1)).ne']
    linarith
  linarith

/-- **Explicit driftless ABP volume bound** (uniform across domains `V ⊆ ball 0 R`):
for `u ∈ C²(V)` convex with `0 < det D²u ≤ Lam`, `w ∈ C(closure V) ∩ C²(V)` with `w ≤ 0` on
`frontier V` and `-(C_rhs * n * det D²u) ≤ L_{u, 0} w` on `V`, any `x ∈ V` with `w x > 0`
satisfies `ω_n * (w x / (2 * R)) ^ n ≤ C_rhs ^ n * Lam * volume.real V`. -/
theorem driftless_abp_volume_bound {n : ℕ} (hn : 1 ≤ n)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVb : Bornology.IsBounded V)
    {R Lam C_rhs : ℝ} (hR : 0 < R) (hLam : 0 < Lam) (hC : 0 ≤ C_rhs)
    (hV_ball : V ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_psd : ∀ y ∈ V, (mongeAmpereHessian u y).PosSemidef)
    (hdet : ∀ x ∈ V, 0 < mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hw_cont : ContinuousOn w (closure V)) (hw_cd : ContDiffOn ℝ 2 w V)
    (hw_fr : ∀ z ∈ frontier V, w z ≤ 0)
    (hw_op : ∀ x ∈ V, -(C_rhs * (n : ℝ) * mongeAmpereDet u x) ≤
        linearizedMongeAmpereDriftOp u 0 w x)
    {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V) (hwx : 0 < w x) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (w x / (2 * R)) ^ n ≤
      C_rhs ^ n * Lam * volume.real V := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiam_pos : 0 < diam V := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
    let y' : EuclideanSpace ℝ (Fin n) := x + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
    have hy' : y' ∈ V := hball (by
      rw [mem_ball, dist_eq_norm]
      simpa [y', norm_smul, abs_of_pos hε] using half_lt_self hε)
    have hdist : dist y' x = ε / 2 := by
      rw [dist_eq_norm, show y' - x = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by simp [y']]
      simp [norm_smul, abs_of_pos hε]
    exact (hdist ▸ half_pos hε).trans_le (dist_le_diam_of_mem hVb hy' hxV)
  have hdiam_le : diam V ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz ↦ ?_
    have hyR : dist y 0 < R := hV_ball hy
    have hzR : dist z 0 < R := hV_ball hz
    linarith [dist_triangle_right y z 0]
  have habp := volume_ball_le_setLIntegral_upperContactSet
    (a := mongeAmpereCofactor u)
    (f := fun y ↦ -(C_rhs * (n : ℝ) * mongeAmpereDet u y))
    (m := 0) hVb hVo hw_cont hw_cd
    (fun y hy ↦ by
      have hyV := upperContactSet_subset hy
      have hH_pd := (hu_psd y hyV).posDef_iff_det_ne_zero.mpr
        (by rw [det_mongeAmpereHessian]; exact (hdet y hyV).1.ne')
      exact mongeAmpereCofactor_posDef hH_pd)
    (fun y hy ↦ by
      have hyV := upperContactSet_subset hy
      have h := hw_op y hyV
      rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply,
        inner_zero_left, add_zero] at h
      exact h)
    hw_fr hxV
  rw [sub_zero] at habp
  have hr_le : w x / (2 * R) ≤ w x / diam V :=
    div_le_div_of_nonneg_left hwx.le hdiam_pos hdiam_le
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) (w x / (2 * R)) ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) (w x / diam V) := ball_subset_ball hr_le
  have hΓ_m : MeasurableSet (upperContactSet w V) :=
    measurableSet_upperContactSet hVo (hw_cd.of_le (by norm_num))
  have hpt : ∀ y ∈ upperContactSet w V,
      ENNReal.ofReal (((-(C_rhs * (n : ℝ) * mongeAmpereDet u y))⁻ / Fintype.card (Fin n)) ^
        Fintype.card (Fin n) / (mongeAmpereCofactor u y).det) ≤
      ENNReal.ofReal (C_rhs ^ n * Lam) := fun y hy ↦ by
    have hyV := upperContactSet_subset hy
    have hd_pos : 0 < mongeAmpereDet u y := (hdet y hyV).1
    have hd_le : mongeAmpereDet u y ≤ Lam := (hdet y hyV).2
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Fintype.card_fin, det_mongeAmpereCofactor]
    have hnn_rhs : 0 ≤ C_rhs * (n : ℝ) * mongeAmpereDet u y :=
      mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n)) hd_pos.le
    have hneg : (-(C_rhs * (n : ℝ) * mongeAmpereDet u y))⁻ =
        C_rhs * (n : ℝ) * mongeAmpereDet u y := by
      rw [negPart_neg, posPart_eq_self.mpr hnn_rhs]
    rw [hneg]
    have hdiv : C_rhs * (n : ℝ) * mongeAmpereDet u y / (n : ℝ) = C_rhs * mongeAmpereDet u y := by
      field_simp [hn_pos.ne']
    rw [hdiv, mul_pow]
    have hpow_d : (mongeAmpereDet u y) ^ n / (mongeAmpereDet u y) ^ (n - 1) =
        mongeAmpereDet u y := by
      have hsplit : (mongeAmpereDet u y) ^ n =
          (mongeAmpereDet u y) ^ (n - 1) * mongeAmpereDet u y := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hsplit]
      field_simp [(pow_pos hd_pos (n - 1)).ne']
    rw [mul_div_assoc, hpow_d]
    exact mul_le_mul_of_nonneg_left hd_le (pow_nonneg hC n)
  have hvol_chain : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (w x / (2 * R))) ≤
      ENNReal.ofReal (C_rhs ^ n * Lam) * volume V :=
    calc volume (ball (0 : EuclideanSpace ℝ (Fin n)) (w x / (2 * R)))
        ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) (w x / diam V)) := measure_mono hball_sub
      _ ≤ ∫⁻ y in upperContactSet w V,
            ENNReal.ofReal (((-(C_rhs * (n : ℝ) * mongeAmpereDet u y))⁻ /
              Fintype.card (Fin n)) ^ Fintype.card (Fin n) / (mongeAmpereCofactor u y).det) := habp
      _ ≤ ∫⁻ _ in upperContactSet w V, ENNReal.ofReal (C_rhs ^ n * Lam) :=
            setLIntegral_mono' hΓ_m hpt
      _ ≤ ∫⁻ _ in V, ENNReal.ofReal (C_rhs ^ n * Lam) := lintegral_mono_set upperContactSet_subset
      _ = ENNReal.ofReal (C_rhs ^ n * Lam) * volume V := setLIntegral_const _ _
  have hball_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (w x / (2 * R))) =
      ENNReal.ofReal (w x / (2 * R)) ^ n * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have hr_pos : 0 < w x / (2 * R) := by positivity
    rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hr_pos.le,
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_pow hr_pos.le]
  have hrhs_ne : ENNReal.ofReal (C_rhs ^ n * Lam) * volume V ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVb.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono hrhs_ne hvol_chain
  rw [hball_eq, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ w x / (2 * R)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ C_rhs ^ n * Lam)] at hreal
  change (w x / (2 * R)) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
    C_rhs ^ n * Lam * volume.real V at hreal
  linarith

end TauCeti.PDE
