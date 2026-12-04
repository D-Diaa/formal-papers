/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence
import PaperLib.Analysis.GradientFlow.LojasiewiczRate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Metric HWI, Polyak–Łojasiewicz–Talagrand, and Uniform Contraction Inequalities

This module develops three interconnected inequalities for metric gradient flows and
geodesically convex energies:

1. **Abstract metric HWI inequality**: from the global slope representation
   `TauCeti.GeodesicallyConvex.descendingSlope_eq_iSup`, every `m`-geodesically convex energy
   satisfies `(φ x).toReal - (φ y).toReal ≤ dist x y * |∂φ|(x) - (m / 2) * dist x y ^ 2`
   (together with `ℝ≥0∞` and `EReal` forms), yielding the global Polyak–Łojasiewicz
   inequality `2 * m * ((φ x).toReal - (φ y).toReal) ≤ |∂φ|(x) ^ 2` when `m > 0`.
2. **Metric Polyak–Łojasiewicz decay and Otto–Villani Talagrand inequality**: along a
   `2`-curve of maximal slope `u` on `Set.Ici 0` satisfying the Polyak–Łojasiewicz dissipation
   bound `lam * ((φ (u t)).toReal - E_min) ≤ g (u t) ^ 2`, the energy decays at exact rate
   `Real.exp (-lam * t)` (when `g` is a strong upper gradient with a.e.-measurable
   composition), and trajectory distances satisfy the sharp Talagrand inequality
   `(lam / 4) * dist (u 0) x_inf ^ 2 ≤ (φ (u 0)).toReal - E_min` along any accumulating
   sequence (and for `Metric.infDist (u 0) K`), with `lam / 4` rather than `lam / 2`.
3. **Regularized Polyak–Łojasiewicz uniform contraction**: an abstract energy-dissipation lemma
   for sequences of antitone nonnegative energies `E N` satisfying an integral or exponential
   decay law above threshold `ε` with rate `lam_eps N` having
   `liminf lam_eps atTop ≥ lam_inf > 0`.
4. **Nontrivial witnesses and sharpness**: on any nontrivial real inner product space,
   `φ x = ‖x‖ ^ 2 / 2` along `u t = Real.exp (-t) • x₀` attains equality with `lam = 2`,
   while on `ℝ` the stronger factor `lam / 2` fails.

## Main declarations

* `TauCeti.GeodesicallyConvex.toENNReal_sub_add_le_edist_mul_descendingSlope`,
  `TauCeti.GeodesicallyConvex.sub_le_edist_mul_descendingSlope_sub`,
  `TauCeti.GeodesicallyConvex.hwi_inequality`,
  `TauCeti.GeodesicallyConvex.sub_le_descendingSlope_sq_div`,
  `TauCeti.GeodesicallyConvex.toENNReal_sub_le_descendingSlope_sq_div`,
  `TauCeti.GeodesicallyConvex.mul_sub_le_descendingSlope_sq`.
* `TauCeti.SatisfiesLojasiewiczOn.pl_inequality_of_one_half`,
  `TauCeti.IsCurveOfMaximalSlope.exp_decay_of_polyakLojasiewicz_between`,
  `TauCeti.IsCurveOfMaximalSlope.exp_decay_of_polyakLojasiewicz`,
  `TauCeti.IsCurveOfMaximalSlope.talagrand_inequality_between`,
  `TauCeti.IsCurveOfMaximalSlope.talagrand_inequality_at`,
  `TauCeti.IsCurveOfMaximalSlope.talagrand_inequality_of_subseq`,
  `TauCeti.IsCurveOfMaximalSlope.infDist_sq_le_of_subseq`,
  `TauCeti.IsCurveOfMaximalSlope.infDist_sublevel_sq_le_of_subseq`,
  `TauCeti.IsCurveOfMaximalSlope.talagrand_inequality_of_tendsto`,
  `TauCeti.IsCurveOfMaximalSlope.infDist_sublevel_sq_le_of_tendsto`,
  `TauCeti.IsCurveOfMaximalSlope.exp_decay_dist_of_polyakLojasiewicz`.
* `TauCeti.exp_decay_of_antitoneOn_integral_le`,
  `TauCeti.regularized_contraction_of_polyakLojasiewicz`,
  `TauCeti.regularized_contraction_of_exp_decay`.
* `TauCeti.geodesicallyConvex_half_norm_sq`,
  `TauCeti.isStrongUpperGradient_descendingSlope_half_norm_sq`,
  `TauCeti.half_norm_sq_polyakLojasiewicz_witness`,
  `TauCeti.not_talagrand_half_factor_half_sq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal Interval

namespace TauCeti

/-! ### Abstract metric HWI and Polyak–Łojasiewicz inequalities -/

section MetricHWI

variable {X : Type*} [MetricSpace X] {m : ℝ} {φ : X → EReal} {x y : X}

/-- **Extended nonnegative metric HWI inequality.** For an `m`-geodesically convex energy
`φ : X → EReal` and `x` in its effective domain (`φ x ≠ ⊤`), every `y : X` satisfies
`(φ x - φ y + (m / 2) d(x, y)²)⁺ ≤ d(x, y) |∂φ|(x)` in `ℝ≥0∞`. -/
theorem GeodesicallyConvex.toENNReal_sub_add_le_edist_mul_descendingSlope
    (hφ : GeodesicallyConvex m φ) (hx : φ x ≠ ⊤) (y : X) :
    (φ x - φ y + ((m / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal ≤
      edist x y * descendingSlope φ x := by
  rcases eq_or_ne y x with rfl | hyx
  · rw [dist_self, sq, mul_zero, mul_zero, EReal.coe_zero, add_zero, edist_self, zero_mul,
      EReal.toENNReal_of_nonpos EReal.sub_self_le_zero]
  have hsup : (φ x - φ y + ((m / 2 * dist x y ^ 2 : ℝ) : EReal)).toENNReal / edist x y ≤
      descendingSlope φ x := by
    rw [hφ.descendingSlope_eq_iSup hx]
    exact le_iSup (fun z ↦
      (φ x - φ z + ((m / 2 * dist x z ^ 2 : ℝ) : EReal)).toENNReal / edist x z) y
  rw [mul_comm (edist x y)]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (edist_pos.2 hyx.symm).ne')
    (Or.inl (edist_ne_top x y))).1 hsup

/-- **Extended real metric HWI inequality.** For an `m`-geodesically convex energy
`φ : X → EReal` with `φ x ≠ ⊤`, every `y : X` satisfies
`φ x - φ y ≤ d(x, y) |∂φ|(x) - (m / 2) d(x, y)²` in `EReal`. -/
theorem GeodesicallyConvex.sub_le_edist_mul_descendingSlope_sub
    (hφ : GeodesicallyConvex m φ) (hx : φ x ≠ ⊤) (y : X) :
    φ x - φ y ≤ ((edist x y * descendingSlope φ x : ℝ≥0∞) : EReal) -
      ((m / 2 * dist x y ^ 2 : ℝ) : EReal) := by
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.2
    (hφ.toENNReal_sub_add_le_edist_mul_descendingSlope hx y)
  have hz : ∀ z : EReal, z ≤ (z.toENNReal : EReal) := fun z ↦ by
    induction z using EReal.rec <;> simp
  exact (hz _).trans h1

/-- **Abstract metric HWI inequality.** For an `m`-geodesically convex energy `φ : X → EReal`,
if `φ x` and `φ y` are finite and `descendingSlope φ x ≠ ⊤`, then
`(φ x).toReal - (φ y).toReal ≤ dist x y * (descendingSlope φ x).toReal - m / 2 * dist x y ^ 2`.
-/
theorem GeodesicallyConvex.hwi_inequality (hφ : GeodesicallyConvex m φ)
    (hx : φ x ≠ ⊤) (hxb : φ x ≠ ⊥) (hy : φ y ≠ ⊤) (hyb : φ y ≠ ⊥)
    (hslope : descendingSlope φ x ≠ ⊤) :
    (φ x).toReal - (φ y).toReal ≤
      dist x y * (descendingSlope φ x).toReal - m / 2 * dist x y ^ 2 := by
  have h := hφ.toENNReal_sub_add_le_edist_mul_descendingSlope hx y
  rw [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hy hyb, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_toReal hslope,
    ← ENNReal.ofReal_mul dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg ENNReal.toReal_nonneg)] at h
  linarith

/-- **Metric Polyak–Łojasiewicz inequality from positive geodesic convexity (real form).**
If `φ` is `m`-geodesically convex with `0 < m`, `φ x` and `φ y` are finite, and
`descendingSlope φ x ≠ ⊤`, then
`(φ x).toReal - (φ y).toReal ≤ (descendingSlope φ x).toReal ^ 2 / (2 * m)`. In particular this
holds whenever `φ y ≤ φ x`. -/
theorem GeodesicallyConvex.sub_le_descendingSlope_sq_div (hφ : GeodesicallyConvex m φ)
    (hm : 0 < m) (hx : φ x ≠ ⊤) (hxb : φ x ≠ ⊥) (hy : φ y ≠ ⊤) (hyb : φ y ≠ ⊥)
    (hslope : descendingSlope φ x ≠ ⊤) :
    (φ x).toReal - (φ y).toReal ≤ (descendingSlope φ x).toReal ^ 2 / (2 * m) := by
  have hwi := hφ.hwi_inequality hx hxb hy hyb hslope
  set s := (descendingSlope φ x).toReal
  set d := dist x y
  have hcomp : d * s - m / 2 * d ^ 2 ≤ s ^ 2 / (2 * m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m * d - s)]
  exact hwi.trans hcomp

/-- **Metric Polyak–Łojasiewicz inequality from positive geodesic convexity
(`ℝ≥0∞` form).** If `φ` is `m`-geodesically convex with `0 < m` and `φ x ≠ ⊤`, then for
every `y : X`, `(φ x - φ y).toENNReal ≤ descendingSlope φ x ^ 2 / ENNReal.ofReal (2 * m)`. -/
theorem GeodesicallyConvex.toENNReal_sub_le_descendingSlope_sq_div
    (hφ : GeodesicallyConvex m φ) (hm : 0 < m) (hx : φ x ≠ ⊤) (y : X) :
    (φ x - φ y).toENNReal ≤ descendingSlope φ x ^ 2 / ENNReal.ofReal (2 * m) := by
  rcases eq_or_ne (descendingSlope φ x) ⊤ with htop | hslope
  · rw [htop, ENNReal.top_pow (by norm_num), ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  rcases eq_or_ne (φ x) ⊥ with hxb | hxb
  · simp [hxb]
  rcases eq_or_ne (φ y) ⊤ with hy | hy
  · simp [hy]
  rcases eq_or_ne (φ y) ⊥ with hyb | hyb
  · exfalso
    rcases eq_or_ne y x with rfl | hyx
    · exact hxb hyb
    have hsup := hφ.toENNReal_sub_add_le_edist_mul_descendingSlope hx y
    rw [hyb, EReal.sub_bot hxb, EReal.top_add_coe, EReal.toENNReal_top, top_le_iff] at hsup
    have hne : edist x y * descendingSlope φ x ≠ ⊤ :=
      ENNReal.mul_ne_top (edist_ne_top x y) hslope
    exact hne hsup
  have hreal := hφ.sub_le_descendingSlope_sq_div hm hx hxb hy hyb hslope
  rw [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hy hyb, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hslope,
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Global Polyak–Łojasiewicz dissipation bound from positive geodesic convexity.** If `φ` is
`m`-geodesically convex with `0 < m` and `φ x`, `φ y` are finite, then
`ENNReal.ofReal (2 * m * ((φ x).toReal - (φ y).toReal)) ≤ descendingSlope φ x ^ 2`. -/
theorem GeodesicallyConvex.mul_sub_le_descendingSlope_sq (hφ : GeodesicallyConvex m φ)
    (hm : 0 < m) (hx : φ x ≠ ⊤) (hxb : φ x ≠ ⊥) (hy : φ y ≠ ⊤) (hyb : φ y ≠ ⊥) :
    ENNReal.ofReal (2 * m * ((φ x).toReal - (φ y).toReal)) ≤ descendingSlope φ x ^ 2 := by
  have h1 := hφ.toENNReal_sub_le_descendingSlope_sq_div hm hx y
  rw [← EReal.coe_toReal hx hxb, ← EReal.coe_toReal hy hyb, ← EReal.coe_sub,
    EReal.real_coe_toENNReal, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact h1

end MetricHWI

/-! ### Metric Polyak–Łojasiewicz exponential decay and Talagrand inequality -/

section PolyakLojasiewiczTalagrand

/-- From a global `θ = 1 / 2` Łojasiewicz slope inequality `SatisfiesLojasiewiczOn` on `U` with
constant `c > 0`, every finite-energy point `x ∈ U` with `(φ x).toReal ∈ [E_min, E_min + η)`
satisfies `ENNReal.ofReal ((1 / c ^ 2) * ((φ x).toReal - E_min)) ≤ descendingSlope φ x ^ 2`. -/
theorem SatisfiesLojasiewiczOn.pl_inequality_of_one_half {X : Type*} [EMetricSpace X]
    {φ : X → EReal} {U : Set X} {E_min η c : ℝ}
    (hloj : SatisfiesLojasiewiczOn φ U E_min η c (1 / 2)) {x : X} (hx : x ∈ U)
    (htop : φ x ≠ ⊤) (hbot : φ x ≠ ⊥) (hge : E_min ≤ (φ x).toReal)
    (hlt : (φ x).toReal < E_min + η) :
    ENNReal.ofReal ((1 / c ^ 2) * ((φ x).toReal - E_min)) ≤ descendingSlope φ x ^ 2 := by
  have hc : 0 < c := hloj.2.1
  rcases eq_or_lt_of_le hge with h_eq | h_lt
  · rw [← h_eq, sub_self, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hmem : (φ x).toReal ∈ Ioo E_min (E_min + η) := ⟨h_lt, hlt⟩
  have h1 := hloj.2.2.2 x hx htop hbot hmem
  have hpos : 0 < (φ x).toReal - E_min := sub_pos.2 h_lt
  have hsqrt : ((φ x).toReal - E_min) ^ (1 / 2 : ℝ) = Real.sqrt ((φ x).toReal - E_min) :=
    (Real.sqrt_eq_rpow _).symm
  rw [hsqrt] at h1
  have hdiv : ENNReal.ofReal (Real.sqrt ((φ x).toReal - E_min) / c) ≤ descendingSlope φ x := by
    rw [ENNReal.ofReal_div_of_pos hc]
    exact ENNReal.div_le_of_le_mul' h1
  have hsq := pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ _) hdiv 2
  rw [← ENNReal.ofReal_pow (div_nonneg (Real.sqrt_nonneg _) hc.le) 2, div_pow,
    Real.sq_sqrt hpos.le, show ((φ x).toReal - E_min) / c ^ 2 =
      1 / c ^ 2 * ((φ x).toReal - E_min) by ring] at hsq
  exact hsq

/-- **Exponential decay from integral decay of an antitone nonnegative energy.** If
`F : ℝ → ℝ` is antitone and nonnegative on `Set.Icc a b` (`a ≤ b`), `0 ≤ lam`, and
`F t - F s ≤ -lam * ∫ r in s..t, F r` whenever `a ≤ s ≤ t ≤ b` and `0 < F t`, then
`F b ≤ Real.exp (-lam * (b - a)) * F a`. -/
theorem exp_decay_of_antitoneOn_integral_le {F : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b)
    (hF_anti : AntitoneOn F (Icc a b)) (hF_nn : ∀ t ∈ Icc a b, 0 ≤ F t) (hlam : 0 ≤ lam)
    (hdecay : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → 0 < F t →
      F t - F s ≤ -lam * ∫ r in s..t, F r) :
    F b ≤ Real.exp (-lam * (b - a)) * F a := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le (hF_nn b hb) with hFb0 | hFb_pos
  · rw [← hFb0]
    exact mul_nonneg (Real.exp_pos _).le (hF_nn a ha)
  have hF_pos : ∀ t ∈ Icc a b, 0 < F t := fun t ht ↦ hFb_pos.trans_le (hF_anti ht hb ht.2)
  have hstep : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      lam * (t - s) * F t ≤ F s - F t := by
    intro s hs t ht hst
    have hint_F : IntervalIntegrable F volume s t :=
      (hF_anti.mono (uIcc_of_le hst ▸ Icc_subset_Icc hs.1 ht.2)).intervalIntegrable
    have hint_c : IntervalIntegrable (fun _ ↦ F t) volume s t := intervalIntegrable_const
    have hmono_int : (t - s) * F t ≤ ∫ r in s..t, F r := by
      have h1 := intervalIntegral.integral_mono_on hst hint_c hint_F fun r hr ↦
        hF_anti ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ ht hr.2
      simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
    have hmul := mul_le_mul_of_nonneg_left hmono_int hlam
    have hd := hdecay s hs t ht hst (hF_pos t ht)
    linarith
  obtain ⟨hF_diff, -⟩ := antitoneOn_ae_diff_and_lintegral hab hF_anti
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv F t ≤ -lam * F t := by
    filter_upwards [hF_diff, ae_restrict_mem measurableSet_Ioo] with t hdt ht
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hlim_lhs : Tendsto (fun s ↦ lam * F s) (𝓝[>] t) (𝓝 (lam * F t)) :=
      ((continuousAt_const.mul continuousAt_id).tendsto.comp hdt.continuousAt).mono_left
        nhdsWithin_le_nhds
    have hlim_rhs : Tendsto (fun s ↦ (F t - F s) / (s - t)) (𝓝[>] t) (𝓝 (-deriv F t)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hdt.hasDerivAt).mono_left (nhdsGT_le_nhdsNE t)
      refine h1.neg.congr' (Eventually.of_forall fun s ↦ ?_)
      rw [slope_def_field]; ring
    have hineq : lam * F t ≤ -deriv F t := by
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      rw [le_div_iff₀ (sub_pos.2 hs.1)]
      linarith [hstep t htI s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩ hs.1.le]
    linarith
  let L : ℝ → ℝ := fun t ↦ Real.log (F t)
  have hL_anti : AntitoneOn L (Icc a b) := fun s hs t ht hst ↦
    Real.log_le_log (hF_pos t ht) (hF_anti hs ht hst)
  obtain ⟨_, hL_int⟩ := antitoneOn_ae_diff_and_lintegral hab hL_anti
  have hae_L : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal lam ≤ ENNReal.ofReal (-deriv L t) := by
    filter_upwards [hae_deriv, hF_diff, ae_restrict_mem measurableSet_Ioo] with t hderiv hdt ht
    have hpos := hF_pos t (Ioo_subset_Icc_self ht)
    have hhd : HasDerivAt L (deriv F t / F t) t := hdt.hasDerivAt.log hpos.ne'
    rw [hhd.deriv]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← neg_div, le_div_iff₀ hpos]
    linarith
  have hlint : ENNReal.ofReal (lam * (b - a)) ≤ ENNReal.ofReal (L a - L b) := by
    calc ENNReal.ofReal (lam * (b - a))
        = ∫⁻ _ in Ioc a b, ENNReal.ofReal lam := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hlam]
      _ = ∫⁻ _ in Ioo a b, ENNReal.ofReal lam := by rw [restrict_Ioo_eq_restrict_Ioc]
      _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (-deriv L t) := lintegral_mono_ae hae_L
      _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (-deriv L t) := by rw [restrict_Ioo_eq_restrict_Ioc]
      _ ≤ ENNReal.ofReal (L a - L b) := hL_int
  have hlog : lam * (b - a) ≤ Real.log (F a) - Real.log (F b) :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hL_anti ha hb hab))).1 hlint
  have hexp := Real.exp_le_exp.2
    (show Real.log (F b) ≤ -lam * (b - a) + Real.log (F a) by linarith)
  rwa [Real.exp_log hFb_pos, Real.exp_add, Real.exp_log (hF_pos a ha)] at hexp

section MaximalSlopePL

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
  {E_min lam : ℝ}

/-- **Exponential energy decay along a `2`-curve of maximal slope (between arbitrary times
`0 ≤ s ≤ t`).** When `g` is a strong upper gradient with `g ∘ u` a.e.-measurable on `(0, T]`
for every `T > 0`, the exact energy identity `φ (u s) - φ (u t) = ∫_s^t g(u r)^2 dr` yields
`(φ (u t)).toReal - E_min ≤ Real.exp (-lam * (t - s)) * ((φ (u s)).toReal - E_min)` under the
Polyak–Łojasiewicz dissipation bound
`ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2`. -/
theorem IsCurveOfMaximalSlope.exp_decay_of_polyakLojasiewicz_between
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hg : IsStrongUpperGradient φ g)
    (hgu : ∀ T > 0, AEMeasurable (fun r ↦ g (u r)) (volume.restrict (Ι 0 T)))
    (hlam : 0 ≤ lam) (hge : ∀ t ≥ 0, (E_min : EReal) ≤ φ (u t))
    (hpl : ∀ t ≥ 0, ENNReal.ofReal (lam * ((φ (u t)).toReal - E_min)) ≤ g (u t) ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (φ (u t)).toReal - E_min ≤ Real.exp (-lam * (t - s)) * ((φ (u s)).toReal - E_min) := by
  let E : ℝ → ℝ := fun r ↦ (φ (u r)).toReal - E_min
  have hE_anti : AntitoneOn E (Icc s t) := fun a ha b hb hab ↦
    sub_le_sub_right
      (EReal.toReal_le_toReal (hu.antitoneOn (hs.trans ha.1) (hs.trans hb.1) hab)
        (hu.apply_ne_bot (hs.trans hb.1)) (hu.apply_ne_top (hs.trans ha.1)))
      E_min
  have hE_nn : ∀ r ∈ Icc s t, 0 ≤ E r := fun r hr ↦ by
    have h1 := EReal.toReal_le_toReal (hge r (hs.trans hr.1)) (EReal.coe_ne_bot E_min)
      (hu.apply_ne_top (hs.trans hr.1))
    rw [EReal.toReal_coe] at h1
    exact sub_nonneg.2 h1
  refine exp_decay_of_antitoneOn_integral_le hst hE_anti hE_nn hlam fun a ha b hb hab _ ↦ ?_
  have ha0 : 0 ≤ a := hs.trans ha.1
  have hb0 : 0 ≤ b := hs.trans hb.1
  have hgu_ab : AEMeasurable (fun r ↦ g (u r)) (volume.restrict (Ι a b)) := by
    have hT : 0 < b + 1 := by linarith
    refine (hgu (b + 1) hT).mono_measure (Measure.restrict_mono ?_ le_rfl)
    rw [uIoc_of_le hab, uIoc_of_le hT.le]
    exact Ioc_subset_Ioc ha0 (by linarith)
  have heq := hu.apply_eq_add_lintegral_rpow hg Real.HolderConjugate.two_two ha0 hb0 hab hgu_ab
  have hfin_int : ∫⁻ r in Ι a b, g (u r) ^ (2 : ℝ) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hu.apply_ne_bot hb0)] at heq
    exact hu.apply_ne_top ha0 heq
  have hdiff_eq : (∫⁻ r in Ι a b, g (u r) ^ (2 : ℝ)).toReal = E a - E b := by
    have heq' := heq
    rw [← EReal.coe_toReal (hu.apply_ne_top ha0) (hu.apply_ne_bot ha0),
      ← EReal.coe_toReal (hu.apply_ne_top hb0) (hu.apply_ne_bot hb0),
      ← EReal.coe_ennreal_toReal hfin_int, ← EReal.coe_add, EReal.coe_injective.eq_iff] at heq'
    dsimp only [E]
    linarith
  have hint_E : IntervalIntegrable E volume a b :=
    (hE_anti.mono (uIcc_of_le hab ▸ Icc_subset_Icc ha.1 hb.2)).intervalIntegrable
  have hpoint : ∀ r ∈ Ioc a b,
      ENNReal.ofReal (lam * E r) ≤ g (u r) ^ (2 : ℝ) := fun r hr ↦ by
    have hr0 : 0 ≤ r := ha0.trans hr.1.le
    simpa [ENNReal.rpow_natCast] using hpl r hr0
  have h_enn :
      ENNReal.ofReal (lam * ∫ r in a..b, E r) ≤ ∫⁻ r in Ι a b, g (u r) ^ (2 : ℝ) := by
    have hlam_int : IntervalIntegrable (fun r ↦ lam * E r) volume a b := hint_E.const_mul lam
    have hnn_ae : ∀ r ∈ Ioc a b, 0 ≤ lam * E r := fun r hr ↦
      mul_nonneg hlam (hE_nn r ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩)
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hlam_int)
        ((ae_restrict_mem measurableSet_Ioc).mono hnn_ae), uIoc_of_le hab]
    exact setLIntegral_mono' measurableSet_Ioc hpoint
  have hreal_le := ENNReal.toReal_mono hfin_int h_enn
  have hint_nn : 0 ≤ lam * ∫ r in a..b, E r := by
    refine mul_nonneg hlam (intervalIntegral.integral_nonneg hab fun r hr ↦ ?_)
    exact hE_nn r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
  rw [ENNReal.toReal_ofReal hint_nn, hdiff_eq] at hreal_le
  linarith

/-- **Exponential energy decay along a `2`-curve of maximal slope from `t = 0`.** Under the
hypotheses of `IsCurveOfMaximalSlope.exp_decay_of_polyakLojasiewicz_between`,
`(φ (u t)).toReal - E_min ≤ Real.exp (-lam * t) * ((φ (u 0)).toReal - E_min)`
for all `t ≥ 0`. -/
theorem IsCurveOfMaximalSlope.exp_decay_of_polyakLojasiewicz
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hg : IsStrongUpperGradient φ g)
    (hgu : ∀ T > 0, AEMeasurable (fun r ↦ g (u r)) (volume.restrict (Ι 0 T)))
    (hlam : 0 ≤ lam) (hge : ∀ t ≥ 0, (E_min : EReal) ≤ φ (u t))
    (hpl : ∀ t ≥ 0, ENNReal.ofReal (lam * ((φ (u t)).toReal - E_min)) ≤ g (u t) ^ 2) :
    ∀ t ≥ 0,
      (φ (u t)).toReal - E_min ≤ Real.exp (-lam * t) * ((φ (u 0)).toReal - E_min) := by
  intro t ht
  simpa using hu.exp_decay_of_polyakLojasiewicz_between hg hgu hlam hge hpl le_rfl ht

private lemma dist_eq_zero_of_energy_const_Icc {a b : ℝ} (hab : a ≤ b)
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Icc a b))
    (hφa : φ (u a) = (E_min : EReal)) (hφb : φ (u b) = (E_min : EReal)) :
    dist (u a) (u b) = 0 := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hdiss := hu.apply_add_dissipation_le haI hbI hab
  rw [hφa, hφb] at hdiss
  have hdiss0 : dissipation 2 2 g u a b = 0 := by
    by_contra hne0
    rcases eq_or_ne (dissipation 2 2 g u a b) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hdiss
      exact EReal.coe_ne_top _ (top_le_iff.1 hdiss)
    · rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdiss
      linarith [ENNReal.toReal_pos hne0 hfin]
  have hact0 : curveAction 2 u a b = 0 := by
    have hle : curveAction 2 u a b / ENNReal.ofReal 2 ≤ dissipation 2 2 g u a b := by
      rw [dissipation_def]
      exact le_self_add
    rw [hdiss0, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at hle
    exact hle.resolve_right ENNReal.ofReal_ne_top
  have hholder : (∫⁻ r in Ι a b, metricDerivative u r) ^ (2 : ℝ) ≤
      (volume.restrict (Ι a b)) univ ^ ((2 : ℝ) - 1) * curveAction 2 u a b := by
    rw [curveAction_def]
    exact rpow_lintegral_le_measure_univ_rpow_mul one_le_two
  rw [hact0, mul_zero, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hholder
  have hint0 := (hholder.resolve_right (by norm_num)).1
  have hed : edist (u a) (u b) ≤ ∫⁻ r in Ι a b, metricDerivative u r :=
    (hu.absolutelyContinuousOnInterval haI hbI).edist_le_lintegral_metricDerivative
      left_mem_uIcc right_mem_uIcc
  rw [hint0, nonpos_iff_eq_zero] at hed
  rw [dist_edist, hed, ENNReal.toReal_zero]

private lemma dist_le_talagrand_of_strict {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s)
    (hlam : 0 < lam) (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    (hstrict : ∀ r ∈ Icc s t, E_min < (φ (u r)).toReal) :
    dist (u s) (u t) ≤ 2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := by
  let η := (φ (u s)).toReal - E_min + 1
  have hη : 0 < η := by linarith [hstrict s ⟨le_rfl, hst⟩]
  let c := 1 / Real.sqrt lam
  have hc : 0 < c := by positivity
  let ψ := lojasiewiczProfile c (1 / 2)
  have hψ : IsDesingularizingOn η ψ :=
    isDesingularizingOn_lojasiewiczProfile hη hc ⟨by norm_num, by norm_num⟩
  have hmem : ∀ r ∈ Icc s t, (φ (u r)).toReal ∈ Ioo E_min (E_min + η) := fun r hr ↦ by
    refine ⟨hstrict r hr, ?_⟩
    have hle := EReal.toReal_le_toReal (hu.antitoneOn hs (hs.trans hr.1) hr.1)
      (hu.apply_ne_bot (hs.trans hr.1)) (hu.apply_ne_top hs)
    linarith
  have hkl : ∀ᵐ r ∂volume.restrict (Ioo s t),
      1 ≤ ENNReal.ofReal (deriv ψ ((φ (u r)).toReal - E_min)) * g (u r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrI : r ∈ Icc s t := Ioo_subset_Icc_self hr
    have hr_pos : 0 < (φ (u r)).toReal - E_min := sub_pos.2 (hstrict r hrI)
    have hderiv_eq : deriv ψ ((φ (u r)).toReal - E_min) =
        c * ((φ (u r)).toReal - E_min) ^ (-(1 / 2 : ℝ)) :=
      deriv_lojasiewiczProfile (by norm_num) hr_pos
    have hpl_r : ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ (2 : ℝ) := by
      simpa [ENNReal.rpow_natCast] using hpl r (hs.trans hrI.1)
    have hsqrt_le :
        ENNReal.ofReal (Real.sqrt (lam * ((φ (u r)).toReal - E_min))) ≤ g (u r) := by
      have hrpow := ENNReal.rpow_le_rpow hpl_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.rpow_one] at hrpow
      have h_eq : ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal (Real.sqrt (lam * ((φ (u r)).toReal - E_min))) := by
        rw [Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hlam.le hr_pos.le) (by norm_num)]
      rwa [h_eq] at hrpow
    have hprod_eq : deriv ψ ((φ (u r)).toReal - E_min) *
        Real.sqrt (lam * ((φ (u r)).toReal - E_min)) = 1 := by
      rw [hderiv_eq, Real.sqrt_mul hlam.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have h1 : ((φ (u r)).toReal - E_min) ^ (-(1 / 2 : ℝ)) *
          (lam ^ (1 / 2 : ℝ) * ((φ (u r)).toReal - E_min) ^ (1 / 2 : ℝ)) =
          lam ^ (1 / 2 : ℝ) * (((φ (u r)).toReal - E_min) ^ (-(1 / 2 : ℝ)) *
            ((φ (u r)).toReal - E_min) ^ (1 / 2 : ℝ)) := by ring
      rw [mul_assoc, h1, ← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, mul_one,
        ← Real.sqrt_eq_rpow]
      dsimp [c]
      exact one_div_mul_cancel (Real.sqrt_pos.2 hlam).ne'
    have hderiv_nn : 0 ≤ deriv ψ ((φ (u r)).toReal - E_min) := by
      rw [hderiv_eq]
      exact mul_nonneg hc.le (Real.rpow_pos_of_pos hr_pos _).le
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (deriv ψ ((φ (u r)).toReal - E_min)) *
            ENNReal.ofReal (Real.sqrt (lam * ((φ (u r)).toReal - E_min))) := by
          rw [← ENNReal.ofReal_mul hderiv_nn, hprod_eq, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (deriv ψ ((φ (u r)).toReal - E_min)) * g (u r) :=
          mul_le_mul_right hsqrt_le _
  have hdist := (hu.mono (J := Icc s t) fun _ hr ↦ hs.trans hr.1).dist_le_sub_desingularizing
    hst hψ hmem hkl
  have hψt_nn : 0 ≤ ψ ((φ (u t)).toReal - E_min) :=
    hψ.nonneg ⟨(sub_pos.2 (hmem t ⟨hst, le_rfl⟩).1).le,
      by linarith [(hmem t ⟨hst, le_rfl⟩).2]⟩
  have hψs_eq : ψ ((φ (u s)).toReal - E_min) =
      2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := by
    dsimp [ψ]
    rw [lojasiewiczProfile_eq_mul_rpow_of_nonneg (by norm_num)
      (sub_pos.2 (hstrict s ⟨le_rfl, hst⟩)).le]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow]
    dsimp [c]
    ring
  linarith

/-- **Finite-time metric Talagrand inequality between arbitrary times `0 ≤ s ≤ t`.** Along any
`2`-curve of maximal slope `u` on `Set.Ici 0` satisfying
`ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2` with `0 ≤ lam`, we have
`(lam / 4) * dist (u s) (u t) ^ 2 ≤ (φ (u s)).toReal - E_min`. Neither lower semicontinuity
of `φ`, completeness of `X`, nor strong upper gradient assumptions on `g` are needed. -/
theorem IsCurveOfMaximalSlope.talagrand_inequality_between
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hlam : 0 ≤ lam)
    (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lam / 4 * dist (u s) (u t) ^ 2 ≤ (φ (u s)).toReal - E_min := by
  have hEs_nn : 0 ≤ (φ (u s)).toReal - E_min := by
    have h1 := EReal.toReal_le_toReal (hge s hs) (EReal.coe_ne_bot E_min) (hu.apply_ne_top hs)
    rw [EReal.toReal_coe] at h1
    linarith
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [hEs_nn]
  have hdist_bd :
      dist (u s) (u t) ≤ 2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := by
    by_cases hstrict : ∀ r ∈ Icc s t, E_min < (φ (u r)).toReal
    · exact dist_le_talagrand_of_strict hst hs hlam_pos hu hpl hstrict
    push Not at hstrict
    let Z : Set ℝ := {r ∈ Icc s t | (φ (u r)).toReal ≤ E_min}
    have hZ_ne : Z.Nonempty := hstrict
    have hZ_bdd : BddBelow Z := ⟨s, fun _ hr ↦ hr.1.1⟩
    let t₁ := sInf Z
    have ht₁_ge : s ≤ t₁ := le_csInf hZ_ne fun _ hr ↦ hr.1.1
    have ht₁_le : t₁ ≤ t := by
      obtain ⟨r₀, hr₀⟩ := hZ_ne
      exact (csInf_le hZ_bdd hr₀).trans hr₀.1.2
    have hAC : ContinuousOn u (Icc s t) := by
      simpa [uIcc_of_le hst] using
        (hu.absolutelyContinuousOnInterval hs (hs.trans hst)).continuousOn'
    have hdist_st₁ : dist (u s) (u t₁) ≤
        2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := by
      by_cases hs_lt_t₁ : s < t₁
      · have hcont_d : ContinuousWithinAt (fun r ↦ dist (u s) (u r)) (Icc s t) t₁ :=
          (continuous_const.dist continuous_id).continuousAt.comp_continuousWithinAt
            (hAC t₁ ⟨ht₁_ge, ht₁_le⟩)
        have hlim_seq :
            Tendsto (fun n : ℕ ↦ t₁ - (t₁ - s) / ((n : ℝ) + 2)) atTop (𝓝 t₁) := by
          have ht0 : Tendsto (fun n : ℕ ↦ t₁ - (t₁ - s) / ((n : ℝ) + 2)) atTop
              (𝓝 (t₁ - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using ht0
        have hmem_seq : ∀ n : ℕ,
            t₁ - (t₁ - s) / ((n : ℝ) + 2) ∈ Icc s t := fun n ↦ by
          have hden : (1 : ℝ) < (n : ℝ) + 2 := by
            linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have hdiv_pos : 0 < (t₁ - s) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.2 hs_lt_t₁) (by linarith)
          have hdiv_lt : (t₁ - s) / ((n : ℝ) + 2) < t₁ - s :=
            div_lt_self (sub_pos.2 hs_lt_t₁) hden
          exact ⟨by linarith, by linarith⟩
        have h_le_seq : ∀ n : ℕ,
            dist (u s) (u (t₁ - (t₁ - s) / ((n : ℝ) + 2))) ≤
              2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := by
          intro n
          have hn_lt : t₁ - (t₁ - s) / ((n : ℝ) + 2) < t₁ := by
            have hdiv_pos : 0 < (t₁ - s) / ((n : ℝ) + 2) :=
              div_pos (sub_pos.2 hs_lt_t₁) (by positivity)
            linarith
          refine dist_le_talagrand_of_strict (hmem_seq n).1 hs hlam_pos hu hpl fun r hr ↦ ?_
          by_contra! hle
          exact (hr.2.trans_lt hn_lt).not_ge
            (csInf_le hZ_bdd ⟨⟨hr.1, hr.2.trans (hmem_seq n).2⟩, hle⟩)
        have htend :
            Tendsto (fun n : ℕ ↦ dist (u s) (u (t₁ - (t₁ - s) / ((n : ℝ) + 2)))) atTop
              (𝓝 (dist (u s) (u t₁))) :=
          hcont_d.tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_seq
              (Eventually.of_forall hmem_seq))
        exact le_of_tendsto htend (Eventually.of_forall h_le_seq)
      · have hs_eq_t₁ : s = t₁ := le_antisymm ht₁_ge (not_lt.1 hs_lt_t₁)
        rw [← hs_eq_t₁, dist_self]
        positivity
    have hdist_t₁t : dist (u t₁) (u t) = 0 := by
      by_cases ht₁_lt_t : t₁ < t
      · refine le_antisymm ?_ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have hcont_d : ContinuousWithinAt (fun r ↦ dist (u t₁) (u r)) (Icc s t) t₁ :=
          (continuous_const.dist continuous_id).continuousAt.comp_continuousWithinAt
            (hAC t₁ ⟨ht₁_ge, ht₁_le⟩)
        rw [Metric.continuousWithinAt_iff] at hcont_d
        obtain ⟨δ, hδ, hclose⟩ := hcont_d ε hε
        obtain ⟨r, hrZ, hr_lt⟩ :=
          exists_lt_of_csInf_lt hZ_ne (lt_min ht₁_lt_t (lt_add_of_pos_right t₁ hδ))
        have hr_ge : t₁ ≤ r := csInf_le hZ_bdd hrZ
        have hrt : dist (u r) (u t) = 0 := by
          have hφr : φ (u r) = (E_min : EReal) :=
            le_antisymm (by rw [← EReal.coe_toReal (hu.apply_ne_top (hs.trans hrZ.1.1))
              (hu.apply_ne_bot (hs.trans hrZ.1.1)), EReal.coe_le_coe_iff]; exact hrZ.2)
              (hge r (hs.trans hrZ.1.1))
          have hφt : φ (u t) = (E_min : EReal) :=
            le_antisymm
              ((hu.antitoneOn (hs.trans hrZ.1.1) (hs.trans hst) hrZ.1.2).trans hφr.le)
              (hge t (hs.trans hst))
          exact dist_eq_zero_of_energy_const_Icc hrZ.1.2
            (hu.mono fun _ hτ ↦ hs.trans (hrZ.1.1.trans hτ.1)) hφr hφt
        have h1 := hclose hrZ.1 (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr_ge)]
          exact (sub_lt_iff_lt_add'.2 (hr_lt.trans_le (min_le_right _ _))))
        rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
        calc dist (u t₁) (u t) ≤ dist (u t₁) (u r) + dist (u r) (u t) := dist_triangle _ _ _
          _ = dist (u t₁) (u r) := by rw [hrt, add_zero]
          _ ≤ ε := h1.le
      · have ht₁_eq_t : t₁ = t := le_antisymm ht₁_le (not_lt.1 ht₁_lt_t)
        rw [ht₁_eq_t, dist_self]
    calc dist (u s) (u t) ≤ dist (u s) (u t₁) + dist (u t₁) (u t) := dist_triangle _ _ _
      _ = dist (u s) (u t₁) := by rw [hdist_t₁t, add_zero]
      _ ≤ 2 / Real.sqrt lam * Real.sqrt ((φ (u s)).toReal - E_min) := hdist_st₁
  have hsq := pow_le_pow_left₀ dist_nonneg hdist_bd 2
  rw [mul_pow, div_pow, Real.sq_sqrt hlam_pos.le, Real.sq_sqrt hEs_nn] at hsq
  have hmul :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg hlam_pos.le (by norm_num : (0 : ℝ) ≤ 4))
  have hcancel : lam / 4 * (2 ^ 2 / lam * ((φ (u s)).toReal - E_min)) =
      (φ (u s)).toReal - E_min := by
    field_simp [hlam_pos.ne']
    ring
  rwa [hcancel] at hmul

/-- **Finite-time metric Talagrand inequality from `t = 0`.** For any `t ≥ 0`,
`(lam / 4) * dist (u 0) (u t) ^ 2 ≤ (φ (u 0)).toReal - E_min`. -/
theorem IsCurveOfMaximalSlope.talagrand_inequality_at
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hlam : 0 ≤ lam)
    (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    lam / 4 * dist (u 0) (u t) ^ 2 ≤ (φ (u 0)).toReal - E_min :=
  hu.talagrand_inequality_between hlam hge hpl le_rfl ht

/-- **Otto–Villani Talagrand inequality along an accumulating subsequence.** If `φ_n → +∞`
and `u (φ_n n) → x_inf`, then `(lam / 4) * dist (u 0) x_inf ^ 2 ≤ (φ (u 0)).toReal - E_min`.
-/
theorem IsCurveOfMaximalSlope.talagrand_inequality_of_subseq
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hlam : 0 ≤ lam)
    (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {φ_n : ℕ → ℝ} (hφ_top : Tendsto φ_n atTop atTop)
    {x_inf : X} (hx_inf : Tendsto (u ∘ φ_n) atTop (𝓝 x_inf)) :
    lam / 4 * dist (u 0) x_inf ^ 2 ≤ (φ (u 0)).toReal - E_min := by
  have hlim : Tendsto (fun n ↦ lam / 4 * dist (u 0) (u (φ_n n)) ^ 2) atTop
      (𝓝 (lam / 4 * dist (u 0) x_inf ^ 2)) :=
    ((continuous_const.dist continuous_id).pow 2 |>.const_mul (lam / 4)).continuousAt.tendsto
      |>.comp hx_inf
  refine le_of_tendsto hlim ?_
  filter_upwards [hφ_top.eventually_ge_atTop 0] with n hn
  exact hu.talagrand_inequality_at hlam hge hpl hn

/-- **Point-to-set Talagrand inequality along an accumulating subsequence** landing in `K`. -/
theorem IsCurveOfMaximalSlope.infDist_sq_le_of_subseq
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hlam : 0 ≤ lam)
    (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {φ_n : ℕ → ℝ} (hφ_top : Tendsto φ_n atTop atTop)
    {x_inf : X} (hx_inf : Tendsto (u ∘ φ_n) atTop (𝓝 x_inf))
    {K : Set X} (hxK : x_inf ∈ K) :
    lam / 4 * Metric.infDist (u 0) K ^ 2 ≤ (φ (u 0)).toReal - E_min := by
  have hpow : Metric.infDist (u 0) K ^ 2 ≤ dist (u 0) x_inf ^ 2 :=
    pow_le_pow_left₀ (Metric.infDist_nonneg : 0 ≤ Metric.infDist (u 0) K)
      (Metric.infDist_le_dist_of_mem hxK) 2
  have h1 := mul_le_mul_of_nonneg_left hpow (div_nonneg hlam (by norm_num : (0 : ℝ) ≤ 4))
  exact h1.trans (hu.talagrand_inequality_of_subseq hlam hge hpl hφ_top hx_inf)

/-- **Sublevel Talagrand inequality along an accumulating minimizing subsequence.** When `φ` is
lower semicontinuous and `(φ (u (φ_n n))).toReal → E_min` with `u (φ_n n) → x_inf`, the limit
`x_inf` lies in `{x | φ x ≤ (E_min : EReal)}` and
`(lam / 4) * Metric.infDist (u 0) {x | φ x ≤ (E_min : EReal)} ^ 2 ≤ (φ (u 0)).toReal - E_min`.
-/
theorem IsCurveOfMaximalSlope.infDist_sublevel_sq_le_of_subseq
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hφ : LowerSemicontinuous φ)
    (hlam : 0 ≤ lam) (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {φ_n : ℕ → ℝ} (hφ_top : Tendsto φ_n atTop atTop)
    {x_inf : X} (hx_inf : Tendsto (u ∘ φ_n) atTop (𝓝 x_inf))
    (hE_lim : Tendsto (fun n ↦ (φ (u (φ_n n))).toReal) atTop (𝓝 E_min)) :
    x_inf ∈ {x | φ x ≤ (E_min : EReal)} ∧
      lam / 4 * Metric.infDist (u 0) {x | φ x ≤ (E_min : EReal)} ^ 2 ≤
        (φ (u 0)).toReal - E_min := by
  have hmem : x_inf ∈ {x | φ x ≤ (E_min : EReal)} := by
    have h_lsc : φ x_inf ≤ liminf (fun n ↦ φ (u (φ_n n))) atTop :=
      (hφ.le_liminf x_inf).trans (liminf_le_liminf_of_le hx_inf)
    have hE_ereal : Tendsto (fun n ↦ φ (u (φ_n n))) atTop (𝓝 (E_min : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto E_min |>.comp hE_lim).congr' ?_
      filter_upwards [hφ_top.eventually_ge_atTop 0] with n hn
      exact EReal.coe_toReal (hu.apply_ne_top hn) (hu.apply_ne_bot hn)
    rw [hE_ereal.liminf_eq] at h_lsc
    exact h_lsc
  exact ⟨hmem, hu.infDist_sq_le_of_subseq hlam hge hpl hφ_top hx_inf hmem⟩

/-- **Otto–Villani Talagrand inequality along a convergent trajectory.** If `u t → x_inf` as
`t → +∞`, then `(lam / 4) * dist (u 0) x_inf ^ 2 ≤ (φ (u 0)).toReal - E_min`. -/
theorem IsCurveOfMaximalSlope.talagrand_inequality_of_tendsto
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hlam : 0 ≤ lam)
    (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {x_inf : X} (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    lam / 4 * dist (u 0) x_inf ^ 2 ≤ (φ (u 0)).toReal - E_min :=
  hu.talagrand_inequality_of_subseq hlam hge hpl tendsto_natCast_atTop_atTop
    (hx_inf.comp tendsto_natCast_atTop_atTop)

/-- **Sublevel Talagrand inequality along a convergent trajectory** when `0 < lam` and `g` is a
strong upper gradient with a.e.-measurable composition: exponential energy decay forces
`x_inf ∈ {x | φ x ≤ (E_min : EReal)}` automatically. -/
theorem IsCurveOfMaximalSlope.infDist_sublevel_sq_le_of_tendsto
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hφ : LowerSemicontinuous φ)
    (hg : IsStrongUpperGradient φ g)
    (hgu : ∀ T > 0, AEMeasurable (fun r ↦ g (u r)) (volume.restrict (Ι 0 T)))
    (hlam : 0 < lam) (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {x_inf : X} (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    x_inf ∈ {x | φ x ≤ (E_min : EReal)} ∧
      lam / 4 * Metric.infDist (u 0) {x | φ x ≤ (E_min : EReal)} ^ 2 ≤
        (φ (u 0)).toReal - E_min := by
  have hdecay := hu.exp_decay_of_polyakLojasiewicz hg hgu hlam.le hge hpl
  have hE_lim : Tendsto (fun n : ℕ ↦ (φ (u n)).toReal) atTop (𝓝 E_min) := by
    have hupper : Tendsto
        (fun n : ℕ ↦ E_min + Real.exp (-lam * (n : ℝ)) * ((φ (u 0)).toReal - E_min))
        atTop (𝓝 E_min) := by
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-lam * (n : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -(lam * (n : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp
            ((tendsto_const_mul_atTop_of_pos hlam).2 tendsto_natCast_atTop_atTop)
        exact (Real.tendsto_exp_atBot.comp h1).congr fun n ↦ by simp [neg_mul]
      simpa using tendsto_const_nhds.add (hexp0.mul tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards with n
      have h1 := EReal.toReal_le_toReal (hge n (Nat.cast_nonneg n)) (EReal.coe_ne_bot E_min)
        (hu.apply_ne_top (Nat.cast_nonneg n))
      simpa using h1
    · filter_upwards with n
      linarith [hdecay n (Nat.cast_nonneg n)]
  exact hu.infDist_sublevel_sq_le_of_subseq hφ hlam.le hge hpl tendsto_natCast_atTop_atTop
    (hx_inf.comp tendsto_natCast_atTop_atTop) hE_lim

/-- **Exponential metric convergence along a convergent trajectory.** Combining
`talagrand_inequality_between` with `exp_decay_of_polyakLojasiewicz` gives
`(lam / 4) * dist (u t) x_inf ^ 2 ≤ Real.exp (-lam * t) * ((φ (u 0)).toReal - E_min)` for all
`t ≥ 0`. -/
theorem IsCurveOfMaximalSlope.exp_decay_dist_of_polyakLojasiewicz
    (hu : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0)) (hg : IsStrongUpperGradient φ g)
    (hgu : ∀ T > 0, AEMeasurable (fun r ↦ g (u r)) (volume.restrict (Ι 0 T)))
    (hlam : 0 ≤ lam) (hge : ∀ r ≥ 0, (E_min : EReal) ≤ φ (u r))
    (hpl : ∀ r ≥ 0, ENNReal.ofReal (lam * ((φ (u r)).toReal - E_min)) ≤ g (u r) ^ 2)
    {x_inf : X} (hx_inf : Tendsto u atTop (𝓝 x_inf)) :
    ∀ t ≥ 0,
      lam / 4 * dist (u t) x_inf ^ 2 ≤ Real.exp (-lam * t) * ((φ (u 0)).toReal - E_min) := by
  intro t ht
  have hlim : Tendsto (fun s ↦ lam / 4 * dist (u t) (u s) ^ 2) atTop
      (𝓝 (lam / 4 * dist (u t) x_inf ^ 2)) :=
    ((continuous_const.dist continuous_id).pow 2 |>.const_mul (lam / 4)).continuousAt.tendsto
      |>.comp hx_inf
  have htail : lam / 4 * dist (u t) x_inf ^ 2 ≤ (φ (u t)).toReal - E_min := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hts
    exact hu.talagrand_inequality_between hlam hge hpl ht hts
  exact htail.trans (hu.exp_decay_of_polyakLojasiewicz hg hgu hlam hge hpl t ht)

end MaximalSlopePL

end PolyakLojasiewiczTalagrand

/-! ### Regularized Polyak–Łojasiewicz uniform contraction -/

section RegularizedContraction

/-- **Regularized Polyak–Łojasiewicz uniform contraction (integral decay form).** Let
`E : ℕ → ℝ → ℝ` be antitone and nonnegative on `Set.Ici 0` for every `N`. Suppose that on
`{t ≥ 0 | ε < E N t}` each `E N` satisfies the integral decay
`E N t - E N s ≤ -lam_eps N * ∫ r in s..t, E N r` for `0 ≤ s ≤ t`, and that
`lam_inf ≤ Filter.liminf lam_eps Filter.atTop` with `0 < lam_inf` and
`Filter.IsBoundedUnder (· ≥ ·) Filter.atTop lam_eps`. Then there exists `N₀` such that for all
`N ≥ N₀` and `t ≥ 0`, `E N t ≤ max ε (Real.exp (-(lam_inf / 2) * t) * E N 0)`. -/
theorem regularized_contraction_of_polyakLojasiewicz {E : ℕ → ℝ → ℝ}
    {lam_eps : ℕ → ℝ} {ε lam_inf : ℝ} (hE_anti : ∀ N, AntitoneOn (E N) (Ici 0))
    (hE_nonneg : ∀ N, ∀ t ≥ 0, 0 ≤ E N t)
    (hE_decay : ∀ N, ∀ s t, 0 ≤ s → s ≤ t → ε < E N t →
      E N t - E N s ≤ -lam_eps N * ∫ r in s..t, E N r)
    (hlam_pos : 0 < lam_inf) (hlam_liminf : lam_inf ≤ liminf lam_eps atTop)
    (hbdd : IsBoundedUnder (· ≥ ·) atTop lam_eps) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ 0,
      E N t ≤ max ε (Real.exp (-(lam_inf / 2) * t) * E N 0) := by
  have hev : ∀ᶠ N in atTop, lam_inf / 2 < lam_eps N :=
    eventually_lt_of_lt_liminf (half_lt_self hlam_pos |>.trans_le hlam_liminf) hbdd
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN t ht ↦ ?_⟩
  rcases le_or_gt (E N t) ε with hle | hgt
  · exact hle.trans (le_max_left _ _)
  have hlamN : lam_inf / 2 < lam_eps N := hN₀ N hN
  have hlamN_pos : 0 < lam_eps N := (half_pos hlam_pos).trans hlamN
  have hdec : E N t ≤ Real.exp (-lam_eps N * t) * E N 0 := by
    simpa using exp_decay_of_antitoneOn_integral_le ht
      ((hE_anti N).mono fun _ hr ↦ hr.1) (fun r hr ↦ hE_nonneg N r hr.1) hlamN_pos.le
      fun a ha b hb hab _ ↦
        hE_decay N a b ha.1 hab (hgt.trans_le ((hE_anti N) hb.1 ht hb.2))
  have hexp_le : Real.exp (-lam_eps N * t) ≤ Real.exp (-(lam_inf / 2) * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hbound : E N t ≤ Real.exp (-(lam_inf / 2) * t) * E N 0 :=
    hdec.trans (mul_le_mul_of_nonneg_right hexp_le (hE_nonneg N 0 le_rfl))
  exact hbound.trans (le_max_right _ _)

/-- **Regularized Polyak–Łojasiewicz uniform contraction (exponential-step form).** Variant of
`TauCeti.regularized_contraction_of_polyakLojasiewicz` taking the pointwise exponential decay
bound `E N t ≤ Real.exp (-lam_eps N * (t - s)) * E N s` directly on `{t ≥ 0 | ε < E N t}`. -/
theorem regularized_contraction_of_exp_decay {E : ℕ → ℝ → ℝ} {lam_eps : ℕ → ℝ}
    {ε lam_inf : ℝ} (hE_nonneg : ∀ N, ∀ t ≥ 0, 0 ≤ E N t)
    (hE_decay : ∀ N, ∀ s t, 0 ≤ s → s ≤ t → ε < E N t →
      E N t ≤ Real.exp (-lam_eps N * (t - s)) * E N s)
    (hlam_pos : 0 < lam_inf) (hlam_liminf : lam_inf ≤ liminf lam_eps atTop)
    (hbdd : IsBoundedUnder (· ≥ ·) atTop lam_eps) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t ≥ 0,
      E N t ≤ max ε (Real.exp (-(lam_inf / 2) * t) * E N 0) := by
  have hev : ∀ᶠ N in atTop, lam_inf / 2 < lam_eps N :=
    eventually_lt_of_lt_liminf (half_lt_self hlam_pos |>.trans_le hlam_liminf) hbdd
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN t ht ↦ ?_⟩
  rcases le_or_gt (E N t) ε with hle | hgt
  · exact hle.trans (le_max_left _ _)
  have hlamN : lam_inf / 2 < lam_eps N := hN₀ N hN
  have hdec : E N t ≤ Real.exp (-lam_eps N * t) * E N 0 := by
    simpa using hE_decay N 0 t le_rfl ht hgt
  have hexp_le : Real.exp (-lam_eps N * t) ≤ Real.exp (-(lam_inf / 2) * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact (hdec.trans (mul_le_mul_of_nonneg_right hexp_le (hE_nonneg N 0 le_rfl))).trans
    (le_max_right _ _)

end RegularizedContraction

/-! ### Domain-authentic nontrivial witnesses and sharpness counterexample -/

section Witnesses

/-- On any real inner product space `H`, `y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)` is
`1`-geodesically convex. -/
theorem geodesicallyConvex_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    GeodesicallyConvex 1 (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
  rw [geodesicallyConvex_def]
  intro x y _ _
  refine ⟨AffineMap.lineMap x y, isGeodesicSegment_lineMap x y, ?_⟩
  rw [(isGeodesicSegment_lineMap x y).convexAlong_iff]
  intro t _
  rw [AffineMap.lineMap_apply_module, dist_eq_norm, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h1 : ‖(1 - t) • x + t • y‖ ^ 2 =
      (1 - t) ^ 2 * ‖x‖ ^ 2 + 2 * (t * (1 - t)) * @inner ℝ H _ x y +
        t ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ H _ x y + ‖y‖ ^ 2 :=
    norm_sub_sq_real x y
  rw [h1, h2]
  ring_nf
  exact le_rfl

/-- On any normed additive group `H`, the descending slope of
`y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)` is a strong upper gradient. -/
theorem isStrongUpperGradient_descendingSlope_half_norm_sq {H : Type*} [NormedAddCommGroup H] :
    IsStrongUpperGradient (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal))
      (descendingSlope fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
  refine LocallyLipschitz.isStrongUpperGradient_descendingSlope fun x ↦ ?_
  refine ⟨(‖x‖ + 1).toNNReal, Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy hz
  have hy_norm : ‖y‖ ≤ ‖x‖ + 1 := by
    calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by linarith [hy.le]
      _ = ‖x‖ + 1 := add_comm _ _
  have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
    calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + ‖x‖ := by linarith [hz.le]
      _ = ‖x‖ + 1 := add_comm _ _
  have hdiff : |‖y‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2| ≤ (‖x‖ + 1) * dist y z := by
    rw [show ‖y‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 =
        ((‖y‖ + ‖z‖) / 2) * (‖y‖ - ‖z‖) by ring,
      abs_mul, abs_of_nonneg (by positivity), dist_eq_norm]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le y z) (abs_nonneg _) (by positivity)
  have hrhs : ENNReal.ofReal ((‖x‖ + 1) * dist y z) =
      ↑(‖x‖ + 1).toNNReal * ENNReal.ofReal (dist y z) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity)]
  rw [edist_dist, edist_dist, Real.dist_eq, ← hrhs]
  exact ENNReal.ofReal_le_ofReal hdiff

/-- **Positive quadratic Hilbert witness.** On any nontrivial complete real inner product space
`H`, there exists `x₀ ≠ 0` such that along `u t = Real.exp (-t) • x₀` for
`φ x = ‖x‖ ^ 2 / 2`, `u` is a `2`-curve of maximal slope with strong upper gradient
`descendingSlope φ`, satisfies the Polyak–Łojasiewicz bound with `lam = 2` (with equality),
decays at exact rate `Real.exp (-2 * t)`, converges to `0`, and attains exact equality in the
`lam / 4` Talagrand inequality. -/
theorem half_norm_sq_polyakLojasiewicz_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let φ : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let g : H → ℝ≥0∞ := descendingSlope φ
    ∃ x₀ : H, x₀ ≠ 0 ∧
      let u : ℝ → H := fun t ↦ Real.exp (-t) • x₀
      IsCurveOfMaximalSlope 2 2 φ g u (Ici 0) ∧
      IsStrongUpperGradient φ g ∧
      (∀ x : H, ENNReal.ofReal (2 * ((φ x).toReal - 0)) = g x ^ 2) ∧
      (∀ t ≥ 0, (φ (u t)).toReal - 0 = Real.exp (-2 * t) * ((φ (u 0)).toReal - 0)) ∧
      Tendsto u atTop (𝓝 0) ∧
      (2 / 4 : ℝ) * dist (u 0) 0 ^ 2 = (φ (u 0)).toReal - 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  refine ⟨x₀, hx₀, ?_⟩
  refine ⟨(isCurveOfMaximalSlope_exp_neg_smul x₀).mono (subset_univ _),
    isStrongUpperGradient_descendingSlope_half_norm_sq, fun x ↦ ?_, fun t _ ↦ ?_, ?_, ?_⟩
  · rw [EReal.toReal_coe, sub_zero, descendingSlope_half_norm_sq,
      show 2 * (‖x‖ ^ 2 / 2) = ‖x‖ ^ 2 by ring, ENNReal.ofReal_pow (norm_nonneg x) 2]
  · simp only [neg_zero, Real.exp_zero, one_smul, EReal.toReal_coe, sub_zero, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using hexp0.smul_const x₀
  · simp only [neg_zero, Real.exp_zero, one_smul, dist_zero_right, EReal.toReal_coe, sub_zero]
    ring

/-- **Sharpness counterexample (`lam / 4` vs `lam / 2`).** On `ℝ` with
`φ x = ((x ^ 2 / 2 : ℝ) : EReal)`, `g = descendingSlope φ`, `u t = Real.exp (-t)`, and
`lam = 2`, all hypotheses of the metric Polyak–Łojasiewicz–Talagrand theorem hold with
`E_min = 0` and limit `0`, yet `(2 / 2 : ℝ) * dist (u 0) 0 ^ 2 ≤ (φ (u 0)).toReal - 0` is
false (`1 ≤ 1 / 2` fails). -/
theorem not_talagrand_half_factor_half_sq :
    let φ : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
    let g : ℝ → ℝ≥0∞ := descendingSlope φ
    let u : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsCurveOfMaximalSlope 2 2 φ g u (Ici 0) ∧
      IsStrongUpperGradient φ g ∧
      (∀ x : ℝ, ENNReal.ofReal (2 * ((φ x).toReal - 0)) ≤ g x ^ 2) ∧
      Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (φ (u t)).toReal) atTop (𝓝 0) ∧
      ¬ ((2 / 2 : ℝ) * dist (u 0) 0 ^ 2 ≤ (φ (u 0)).toReal - 0) := by
  let φ : ℝ → EReal := fun x ↦ ((x ^ 2 / 2 : ℝ) : EReal)
  let g : ℝ → ℝ≥0∞ := descendingSlope φ
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hφ_eq : φ = fun x : ℝ ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext x
    simp [φ, Real.norm_eq_abs]
  have hu_eq : u = fun t : ℝ ↦ Real.exp (-t) • (1 : ℝ) := by
    ext t
    simp [u]
  have hcurve : IsCurveOfMaximalSlope 2 2 φ g u (Ici 0) := by
    dsimp only [g]
    rw [hφ_eq, hu_eq]
    exact (isCurveOfMaximalSlope_exp_neg_smul (1 : ℝ)).mono (subset_univ _)
  have hg : IsStrongUpperGradient φ g := by
    dsimp only [g]
    rw [hφ_eq]
    exact isStrongUpperGradient_descendingSlope_half_norm_sq
  have hpl : ∀ x : ℝ, ENNReal.ofReal (2 * ((φ x).toReal - 0)) ≤ g x ^ 2 := fun x ↦ by
    dsimp only [g]
    rw [hφ_eq, EReal.toReal_coe, sub_zero, descendingSlope_half_norm_sq, Real.norm_eq_abs,
      sq_abs, show 2 * (x ^ 2 / 2) = |x| ^ 2 by rw [sq_abs]; ring,
      ENNReal.ofReal_pow (abs_nonneg x) 2]
  have hu_lim : Tendsto u atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hE_lim : Tendsto (fun t ↦ (φ (u t)).toReal) atTop (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ y ^ 2 / 2) := by fun_prop
    simpa [φ, Function.comp_def] using (hcont.tendsto' 0 0 (by norm_num)).comp hu_lim
  refine ⟨hcurve, hg, hpl, hu_lim, hE_lim, ?_⟩
  norm_num [φ, u]

end Witnesses

end TauCeti

end
