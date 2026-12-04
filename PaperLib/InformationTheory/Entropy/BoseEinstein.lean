/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Relaxed Bose–Einstein Measure Entropy

This module develops the measure-theoretic relaxed Bose–Einstein (quantum bosonic) entropy
functional on arbitrary measurable spaces under standard Lean axioms, together with its scalar
generators, Lebesgue decomposition properties, exact bridge to `TauCeti.internalEnergy` and
`TauCeti.recessionConstant`, constrained variational inequality, exact Bose–Einstein equilibrium
characterization (allowing singular zero-mode condensates), and concrete separation and
condensation examples on `Bool`.

The concave bosonic generator `Φ_BE(r) = (1 + r) ln(1 + r) - r ln r`
(`PaperLib.InformationTheory.boseEinsteinGen`) extends continuously by `0` at `r = 0`, has
vanishing recession constant `(-Φ_BE)'(∞) = 0`, is integrable whenever `ν` and `μ` are finite
measures, assigns zero entropy weight to singular parts `μ.singularPart ν`, and satisfies
`TauCeti.internalEnergy (-Φ_BE) ν μ = -S_BE(ν, μ)`.

## Main definitions

* `PaperLib.InformationTheory.boseEinsteinGen`: the bosonic scalar entropy generator
  `Φ_BE(r) = (1 + r) ln(1 + r) - r ln r` for `r > 0` and `0` for `r ≤ 0`.
* `PaperLib.InformationTheory.boseEinsteinRelGen`: the Bose–Einstein relative entropy generator
  (negative Bregman divergence of `boseEinsteinGen`).
* `PaperLib.InformationTheory.boseEinsteinEntropy`: the relaxed Bose–Einstein measure entropy
  `∫ Φ_BE(dμ / dν) dν` of `μ` relative to `ν`.

## Main results

* Scalar generator regularity, growth, recession, and Bregman concavity:
  `PaperLib.InformationTheory.boseEinsteinGen_le_add_one`,
  `PaperLib.InformationTheory.continuous_boseEinsteinGen`,
  `PaperLib.InformationTheory.hasDerivAt_boseEinsteinGen`,
  `PaperLib.InformationTheory.recessionConstant_neg_boseEinsteinGen`,
  `PaperLib.InformationTheory.boseEinsteinGen_sub_eq`,
  `PaperLib.InformationTheory.boseEinsteinRelGen_lt_zero_of_ne`,
  `PaperLib.InformationTheory.boseEinsteinRelGen_eq_zero_iff`,
  `PaperLib.InformationTheory.measurable_boseEinsteinRelGen`.
* Measure entropy properties and Wasserstein internal-energy bridge:
  `PaperLib.InformationTheory.integrable_boseEinsteinGen_rnDeriv`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_add_of_mutuallySingular`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_eq_withDensity_rnDeriv`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_of_mutuallySingular`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_withDensity_ofReal`,
  `PaperLib.InformationTheory.internalEnergy_neg_boseEinsteinGen`.
* Constrained variational inequalities and bosonic equilibrium characterization:
  `PaperLib.InformationTheory.ae_mul_exp_sub_one_inv_mem_Icc`,
  `PaperLib.InformationTheory.integrable_mul_exp_sub_one_inv`,
  `PaperLib.InformationTheory.integral_withDensity_exp_sub_one_inv`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_sub_withDensity_eq`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_le_withDensity_add`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_eq_withDensity_add_iff`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_le_of_integral_le`,
  `PaperLib.InformationTheory.boseEinsteinEntropy_eq_iff_of_integral_eq`.

## References

* A. Wehrl, *General properties of entropy*, Rev. Mod. Phys. 50 (1978), 221–260,
  doi:10.1103/revmodphys.50.221.
* F. Demengel and R. Temam, *Convex functions of a measure and applications*,
  Indiana Univ. Math. J. 33 (1984), 673–709, Zbl 0581.46036.

## Tags

bose-einstein entropy, bosonic entropy, demengel-temam relaxation, variational inequality,
bose-einstein condensation
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Bose–Einstein Scalar Generators and Relaxed Measure Entropy -/

section BoseEinsteinGenerators

/-- The quantum bosonic (Bose–Einstein) scalar entropy generator
`Φ_BE(r) = (1 + r) ln(1 + r) - r ln r` for `r > 0`, extended continuously by `0` on `(-∞, 0]`. -/
@[expose]
noncomputable def boseEinsteinGen (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else (1 + r) * Real.log (1 + r) - r * Real.log r

/-- Definitional unfolding of `boseEinsteinGen`. -/
theorem boseEinsteinGen_def (r : ℝ) :
    boseEinsteinGen r = if r ≤ 0 then 0 else (1 + r) * Real.log (1 + r) - r * Real.log r := rfl

/-- `boseEinsteinGen` vanishes at `0`. -/
@[simp, grind =]
theorem boseEinsteinGen_zero : boseEinsteinGen 0 = 0 := by simp [boseEinsteinGen]

/-- `boseEinsteinGen r = 0` for all `r ≤ 0`. -/
theorem boseEinsteinGen_of_nonpos {r : ℝ} (hr : r ≤ 0) : boseEinsteinGen r = 0 := by
  simp [boseEinsteinGen, hr]

/-- Closed-form formula for `boseEinsteinGen r` when `0 < r`. -/
theorem boseEinsteinGen_of_pos {r : ℝ} (hr : 0 < r) :
    boseEinsteinGen r = (1 + r) * Real.log (1 + r) - r * Real.log r := by
  simp [boseEinsteinGen, hr.not_ge]

/-- Closed-form formula for `boseEinsteinGen r` when `0 ≤ r` (with `0 * log 0 = 0`). -/
theorem boseEinsteinGen_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    boseEinsteinGen r = (1 + r) * Real.log (1 + r) - r * Real.log r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact boseEinsteinGen_of_pos hpos

/-- `boseEinsteinGen r` is nonnegative for all `r : ℝ`. -/
theorem boseEinsteinGen_nonneg (r : ℝ) : 0 ≤ boseEinsteinGen r := by
  by_cases hr : r ≤ 0
  · simp [boseEinsteinGen_of_nonpos hr]
  · push Not at hr
    rw [boseEinsteinGen_of_pos hr]
    have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have h2 : Real.log r < Real.log (1 + r) := Real.log_lt_log hr (by linarith)
    have h3 : (1 + r) * Real.log (1 + r) - r * Real.log r =
        Real.log (1 + r) + r * (Real.log (1 + r) - Real.log r) := by ring
    rw [h3]
    nlinarith

/-- `boseEinsteinGen r` is strictly positive if and only if `0 < r`. -/
@[simp, grind =]
theorem boseEinsteinGen_pos_iff {r : ℝ} : 0 < boseEinsteinGen r ↔ 0 < r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ ?_⟩
  · by_contra hle
    push Not at hle
    rw [boseEinsteinGen_of_nonpos hle] at h
    exact lt_irrefl 0 h
  · rw [boseEinsteinGen_of_pos hr]
    have h1 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
    have h2 : Real.log r < Real.log (1 + r) := Real.log_lt_log hr (by linarith)
    nlinarith

/-- `boseEinsteinGen r = 0` if and only if `r ≤ 0`. -/
@[simp, grind =]
theorem boseEinsteinGen_eq_zero_iff {r : ℝ} : boseEinsteinGen r = 0 ↔ r ≤ 0 := by
  rw [← not_iff_not]
  push Not
  exact ⟨fun h ↦ boseEinsteinGen_pos_iff.1 (lt_of_le_of_ne (boseEinsteinGen_nonneg r) h.symm),
    fun hr ↦ (boseEinsteinGen_pos_iff.2 hr).ne'⟩

/-- Linear upper growth bound: `boseEinsteinGen r ≤ r + 1` for every `0 ≤ r`. -/
theorem boseEinsteinGen_le_add_one {r : ℝ} (hr : 0 ≤ r) : boseEinsteinGen r ≤ r + 1 := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [boseEinsteinGen_of_pos hpos]
    have h1 : Real.log (1 + r) ≤ r := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + r)]
    have h2 : Real.log (1 + r) - Real.log r ≤ 1 / r := by
      rw [← Real.log_div (by positivity) hpos.ne']
      calc Real.log ((1 + r) / r)
          ≤ (1 + r) / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / r := by field_simp; ring
    have h3 : r * (Real.log (1 + r) - Real.log r) ≤ 1 := by
      calc r * (Real.log (1 + r) - Real.log r)
          ≤ r * (1 / r) := mul_le_mul_of_nonneg_left h2 hpos.le
        _ = 1 := by field_simp
    linarith

/-- `boseEinsteinGen` is continuous on all of `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_boseEinsteinGen : Continuous boseEinsteinGen := by
  refine continuous_if_le continuous_id continuous_const continuous_const.continuousOn ?_ ?_
  · exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      Real.continuous_mul_log).continuousOn
  · intro x hx
    subst hx
    simp

/-- For every `0 < r`, `boseEinsteinGen` has derivative `ln ((1 + r) / r)` at `r`. -/
theorem hasDerivAt_boseEinsteinGen {r : ℝ} (hr : 0 < r) :
    HasDerivAt boseEinsteinGen (Real.log ((1 + r) / r)) r := by
  have h1r : 1 + r ≠ 0 := by positivity
  have hd1_comp : HasDerivAt ((fun u : ℝ ↦ u * Real.log u) ∘ fun u : ℝ ↦ 1 + u)
      ((Real.log (1 + r) + 1) * (0 + 1)) r :=
    (Real.hasDerivAt_mul_log h1r).comp r ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r))
  have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u)) (Real.log (1 + r) + 1) r := by
    simpa [Function.comp_def] using hd1_comp
  have hd2 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log r + 1) r :=
    Real.hasDerivAt_mul_log hr.ne'
  have hd := hd1.sub hd2
  have hval : (Real.log (1 + r) + 1) - (Real.log r + 1) = Real.log ((1 + r) / r) := by
    rw [Real.log_div h1r hr.ne']
    ring
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with u hu
  exact boseEinsteinGen_of_pos hu

/-- The Bose–Einstein relative entropy generator (negative Bregman divergence of `boseEinsteinGen`),
equal to `-ln(1 + y)` for `x ≤ 0` and `(1 + x) ln((1 + x) / (1 + y)) - x ln(x / y)` for `x > 0`. -/
@[expose]
noncomputable def boseEinsteinRelGen (x y : ℝ) : ℝ :=
  if x ≤ 0 then -Real.log (1 + y)
  else (1 + x) * Real.log ((1 + x) / (1 + y)) - x * Real.log (x / y)

/-- Definitional unfolding of `boseEinsteinRelGen`. -/
theorem boseEinsteinRelGen_def (x y : ℝ) :
    boseEinsteinRelGen x y =
      if x ≤ 0 then -Real.log (1 + y)
      else (1 + x) * Real.log ((1 + x) / (1 + y)) - x * Real.log (x / y) := rfl

/-- On `x ≤ 0`, `boseEinsteinRelGen x y = -ln (1 + y)`. -/
theorem boseEinsteinRelGen_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    boseEinsteinRelGen x y = -Real.log (1 + y) := by
  simp [boseEinsteinRelGen, hx]

/-- On `0 < x`, `boseEinsteinRelGen x y` equals `(1 + x) ln ((1 + x) / (1 + y)) - x ln (x / y)`. -/
theorem boseEinsteinRelGen_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    boseEinsteinRelGen x y = (1 + x) * Real.log ((1 + x) / (1 + y)) - x * Real.log (x / y) := by
  simp [boseEinsteinRelGen, hx.not_ge]

/-- Left boundary value `boseEinsteinRelGen 0 y = -ln (1 + y)`. -/
@[simp, grind =]
theorem boseEinsteinRelGen_zero_left (y : ℝ) :
    boseEinsteinRelGen 0 y = -Real.log (1 + y) := by simp [boseEinsteinRelGen]

/-- Diagonal vanishing `boseEinsteinRelGen x x = 0` for `0 < x`. -/
@[simp, grind =]
theorem boseEinsteinRelGen_self {x : ℝ} (hx : 0 < x) : boseEinsteinRelGen x x = 0 := by
  rw [boseEinsteinRelGen_of_pos hx, div_self (by positivity), div_self hx.ne', Real.log_one]
  ring

/-- Exact Bregman tangent decomposition of `boseEinsteinGen`: for `0 ≤ x` and `0 < y`,
`boseEinsteinGen x - boseEinsteinGen y = boseEinsteinRelGen x y + ln((1 + y) / y) * (x - y)`. -/
theorem boseEinsteinGen_sub_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    boseEinsteinGen x - boseEinsteinGen y =
      boseEinsteinRelGen x y + Real.log ((1 + y) / y) * (x - y) := by
  have h1y : 0 < 1 + y := by linarith
  rcases hx.eq_or_lt with rfl | hxp
  · rw [boseEinsteinGen_zero, boseEinsteinGen_of_pos hy, boseEinsteinRelGen_zero_left,
      Real.log_div h1y.ne' hy.ne']
    ring
  · have h1x : 0 < 1 + x := by linarith
    rw [boseEinsteinGen_of_pos hxp, boseEinsteinGen_of_pos hy, boseEinsteinRelGen_of_pos hxp,
      Real.log_div h1x.ne' h1y.ne', Real.log_div hxp.ne' hy.ne', Real.log_div h1y.ne' hy.ne']
    ring

private lemma boseEinsteinGen_strictConcave_secant {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log ((1 + b) / b) * (b - a) < boseEinsteinGen b - boseEinsteinGen a ∧
      boseEinsteinGen b - boseEinsteinGen a < Real.log ((1 + a) / a) * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope boseEinsteinGen
    (fun t ↦ Real.log ((1 + t) / t)) hab continuous_boseEinsteinGen.continuousOn
    (fun t ht ↦ hasDerivAt_boseEinsteinGen (ha.trans ht.1))
  have hc_pos : 0 < c := ha.trans hc.1
  have hb_pos : 0 < b := ha.trans hab
  have hdiv : ∀ {u v : ℝ}, 0 < u → u < v → (1 + v) / v < (1 + u) / u := by
    intro u v hu huv
    have hv : v ≠ 0 := (hu.trans huv).ne'
    rw [add_div, div_self hv, one_div, add_div, div_self hu.ne', one_div]
    linarith [inv_strictAnti₀ hu huv]
  have hlog_cb : Real.log ((1 + b) / b) < Real.log ((1 + c) / c) :=
    Real.log_lt_log (by positivity) (hdiv hc_pos hc.2)
  have hlog_ac : Real.log ((1 + c) / c) < Real.log ((1 + a) / a) :=
    Real.log_lt_log (by positivity) (hdiv ha hc.1)
  have hba : 0 < b - a := sub_pos.2 hab
  have hsec : boseEinsteinGen b - boseEinsteinGen a = Real.log ((1 + c) / c) * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ hba.ne']
  refine ⟨?_, ?_⟩
  · calc Real.log ((1 + b) / b) * (b - a)
        < Real.log ((1 + c) / c) * (b - a) := mul_lt_mul_of_pos_right hlog_cb hba
      _ = boseEinsteinGen b - boseEinsteinGen a := hsec.symm
  · calc boseEinsteinGen b - boseEinsteinGen a
        = Real.log ((1 + c) / c) * (b - a) := hsec
      _ < Real.log ((1 + a) / a) * (b - a) := mul_lt_mul_of_pos_right hlog_ac hba

/-- Strict concavity gap: for `0 ≤ x`, `0 < y`, and `x ≠ y`, `boseEinsteinRelGen x y < 0`. -/
theorem boseEinsteinRelGen_lt_zero_of_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≠ y) :
    boseEinsteinRelGen x y < 0 := by
  rcases hx.eq_or_lt with rfl | hxp
  · rw [boseEinsteinRelGen_zero_left, neg_lt_zero]
    exact Real.log_pos (by linarith)
  · have hsub := boseEinsteinGen_sub_eq hx hy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · linarith [(boseEinsteinGen_strictConcave_secant hxp hlt).1]
    · linarith [(boseEinsteinGen_strictConcave_secant hy hgt).2]

/-- Nonpositivity of `boseEinsteinRelGen`: for `0 ≤ x` and `0 < y`, `boseEinsteinRelGen x y ≤ 0`. -/
theorem boseEinsteinRelGen_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    boseEinsteinRelGen x y ≤ 0 := by
  rcases eq_or_ne x y with rfl | hne
  · simp [boseEinsteinRelGen_self hy]
  · exact (boseEinsteinRelGen_lt_zero_of_ne hx hy hne).le

/-- Zero characterization of `boseEinsteinRelGen`: for `0 ≤ x` and `0 < y`,
`boseEinsteinRelGen x y = 0 ↔ x = y`. -/
theorem boseEinsteinRelGen_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    boseEinsteinRelGen x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact (boseEinsteinRelGen_lt_zero_of_ne hx hy hne).ne h
  · rintro rfl
    exact boseEinsteinRelGen_self hy

/-- For every `0 < y`, `x ↦ boseEinsteinRelGen x y` is continuous on `[0, ∞)`. -/
theorem continuousOn_boseEinsteinRelGen_fst {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun x ↦ boseEinsteinRelGen x y) (Ici 0) := by
  have hcont : Continuous
      (fun x ↦ boseEinsteinGen x - boseEinsteinGen y - Real.log ((1 + y) / y) * (x - y)) := by
    fun_prop
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  linarith [boseEinsteinGen_sub_eq (mem_Ici.1 hx) hy]

/-- `boseEinsteinRelGen` is jointly Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_boseEinsteinRelGen : Measurable (Function.uncurry boseEinsteinRelGen) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0} := measurable_fst measurableSet_Iic
  refine Measurable.ite hs ?_ ?_
  · exact (Real.measurable_log.comp (measurable_const.add measurable_snd)).neg
  · have hm1 : Measurable fun p : ℝ × ℝ ↦
        (1 + p.1) * Real.log ((1 + p.1) / (1 + p.2)) :=
      (measurable_const.add measurable_fst).mul
        (Real.measurable_log.comp
          ((measurable_const.add measurable_fst).div (measurable_const.add measurable_snd)))
    have hm2 : Measurable fun p : ℝ × ℝ ↦ p.1 * Real.log (p.1 / p.2) :=
      measurable_fst.mul (Real.measurable_log.comp (measurable_fst.div measurable_snd))
    exact hm1.sub hm2

end BoseEinsteinGenerators

section BoseEinsteinEntropy

variable {α : Type*} [MeasurableSpace α]

/-- The relaxed Bose–Einstein (quantum bosonic) measure entropy `∫ Φ_BE(dμ / dν) dν` of a measure
`μ` relative to a reference measure `ν`, valued in `ℝ`. Singular components mutually singular with
`ν` make zero contribution. -/
@[expose]
noncomputable def boseEinsteinEntropy (ν μ : Measure α) : ℝ :=
  ∫ x, boseEinsteinGen (μ.rnDeriv ν x).toReal ∂ν

/-- Definitional unfolding of `boseEinsteinEntropy`. -/
theorem boseEinsteinEntropy_def (ν μ : Measure α) :
    boseEinsteinEntropy ν μ = ∫ x, boseEinsteinGen (μ.rnDeriv ν x).toReal ∂ν := rfl

/-- `boseEinsteinEntropy` relative to the zero reference measure vanishes. -/
@[simp, grind =]
theorem boseEinsteinEntropy_zero_left (μ : Measure α) : boseEinsteinEntropy 0 μ = 0 := by
  simp [boseEinsteinEntropy]

/-- `boseEinsteinEntropy` of the zero measure vanishes. -/
@[simp, grind =]
theorem boseEinsteinEntropy_zero_right (ν : Measure α) : boseEinsteinEntropy ν 0 = 0 := by
  rw [boseEinsteinEntropy_def]
  refine (integral_congr_ae ?_).trans (integral_zero α ℝ)
  filter_upwards [Measure.rnDeriv_zero ν] with x hx
  simp [hx]

/-- `boseEinsteinEntropy ν μ` is nonnegative for all measures `ν` and `μ`. -/
theorem boseEinsteinEntropy_nonneg (ν μ : Measure α) : 0 ≤ boseEinsteinEntropy ν μ :=
  integral_nonneg fun _ ↦ boseEinsteinGen_nonneg _

/-- For finite measures `ν` and `μ`, `x ↦ boseEinsteinGen (μ.rnDeriv ν x).toReal` is
`ν`-integrable. -/
theorem integrable_boseEinsteinGen_rnDeriv {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] :
    Integrable (fun x ↦ boseEinsteinGen (μ.rnDeriv ν x).toReal) ν := by
  refine ((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).add (integrable_const 1)).mono'
    (continuous_boseEinsteinGen.measurable.comp
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable ?_
  exact ae_of_all _ fun x ↦ by
    rw [Pi.add_apply, Real.norm_of_nonneg (boseEinsteinGen_nonneg _)]
    exact boseEinsteinGen_le_add_one ENNReal.toReal_nonneg

/-- `boseEinsteinEntropy ν μ` depends on `μ` only through the `ν`-almost-everywhere class of
`μ.rnDeriv ν`. -/
theorem boseEinsteinEntropy_congr_rnDeriv {ν μ₁ μ₂ : Measure α}
    (h : μ₁.rnDeriv ν =ᵐ[ν] μ₂.rnDeriv ν) :
    boseEinsteinEntropy ν μ₁ = boseEinsteinEntropy ν μ₂ :=
  integral_congr_ae (h.mono fun _ hx ↦ congrArg (boseEinsteinGen ∘ ENNReal.toReal) hx)

/-- Adding a σ-finite measure `σ` mutually singular with `ν` leaves `boseEinsteinEntropy ν μ`
unchanged: singular bosonic condensates carry zero Bose–Einstein entropy. -/
theorem boseEinsteinEntropy_add_of_mutuallySingular {ν μ σ : Measure α}
    [SigmaFinite ν] [SigmaFinite μ] [SigmaFinite σ] (hσ : σ ⟂ₘ ν) :
    boseEinsteinEntropy ν (μ + σ) = boseEinsteinEntropy ν μ :=
  boseEinsteinEntropy_congr_rnDeriv (Measure.rnDeriv_add_of_mutuallySingular μ σ ν hσ)

/-- For σ-finite `ν`, `boseEinsteinEntropy ν μ` equals the Bose–Einstein entropy of its absolutely
continuous part `ν.withDensity (μ.rnDeriv ν)`. -/
theorem boseEinsteinEntropy_eq_withDensity_rnDeriv (ν μ : Measure α) [SigmaFinite ν] :
    boseEinsteinEntropy ν μ = boseEinsteinEntropy ν (ν.withDensity (μ.rnDeriv ν)) :=
  boseEinsteinEntropy_congr_rnDeriv
    (Measure.rnDeriv_withDensity ν (Measure.measurable_rnDeriv μ ν)).symm

/-- Every measure `μ` mutually singular with `ν` has Bose–Einstein entropy `0`. -/
theorem boseEinsteinEntropy_of_mutuallySingular {ν μ : Measure α} (h : μ ⟂ₘ ν) :
    boseEinsteinEntropy ν μ = 0 := by
  rw [boseEinsteinEntropy_congr_rnDeriv (h.rnDeriv_ae_eq_zero.trans (Measure.rnDeriv_zero ν).symm)]
  exact boseEinsteinEntropy_zero_right ν

/-- For σ-finite `ν` and any `ν`-almost-everywhere measurable function `f : α → ℝ`, the
Bose–Einstein entropy of `ν.withDensity (ENNReal.ofReal ∘ f)` is `∫ boseEinsteinGen (f x) ∂ν`. -/
theorem boseEinsteinEntropy_withDensity_ofReal {ν : Measure α} [SigmaFinite ν] {f : α → ℝ}
    (hf_meas : AEMeasurable f ν) :
    boseEinsteinEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ∫ x, boseEinsteinGen (f x) ∂ν := by
  rw [boseEinsteinEntropy_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ ν hf_meas.ennreal_ofReal] with x hx
  rw [hx]
  by_cases hfx : f x ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hfx, ENNReal.toReal_zero, boseEinsteinGen_zero,
      boseEinsteinGen_of_nonpos hfx]
  · push Not at hfx
    rw [ENNReal.toReal_ofReal hfx.le]

/-- The convex integrand `-boseEinsteinGen` has recession constant `0`: its asymptotic slope at
infinity vanishes (`lim_{s → ∞} (-Φ_BE(s)) / s = 0`), explaining why singular parts carry zero
weight in the Demengel–Temam relaxation. -/
theorem recessionConstant_neg_boseEinsteinGen :
    TauCeti.recessionConstant (fun r ↦ -boseEinsteinGen r) = 0 := by
  have hlog1_comp : Tendsto ((fun u : ℝ ↦ Real.log u / u) ∘ fun s : ℝ ↦ 1 + s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_const_nhds.add_atTop tendsto_id)
  have hlog1 : Tendsto (fun s : ℝ ↦ Real.log (1 + s) / (1 + s)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlog1_comp
  have hrat : Tendsto (fun s : ℝ ↦ 1 + s⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  have hlog2_comp : Tendsto (Real.log ∘ fun s : ℝ ↦ 1 + s⁻¹) atTop (𝓝 (Real.log (1 + 0))) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp hrat
  have hlog2 : Tendsto (fun s : ℝ ↦ Real.log (1 + s⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hlog2_comp
  have hlim_real : Tendsto (fun s : ℝ ↦ -boseEinsteinGen s / s) atTop (𝓝 0) := by
    have hsum : Tendsto (fun s : ℝ ↦
        -((Real.log (1 + s) / (1 + s)) * (1 + s⁻¹) + Real.log (1 + s⁻¹))) atTop (𝓝 0) := by
      simpa using ((hlog1.mul hrat).add hlog2).neg
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h1s : 1 + s ≠ 0 := by positivity
    rw [boseEinsteinGen_of_pos hs, show -(Real.log (1 + s) / (1 + s) * (1 + s⁻¹) +
        Real.log (1 + s⁻¹)) = -(Real.log (1 + s) / s + Real.log ((1 + s) / s)) by
      congr 2
      · field_simp
        ring
      · congr 1
        field_simp
        ring]
    rw [Real.log_div h1s hs.ne']
    field_simp
    ring
  refine TauCeti.recessionConstant_eq_of_tendsto ?_
  rw [← EReal.coe_zero]
  exact EReal.tendsto_coe.2 hlim_real

/-- Exact bridge to `TauCeti.internalEnergy`: for finite measures `ν` and `μ`, the Wasserstein
internal energy of `μ` relative to `ν` for `-boseEinsteinGen` equals `-boseEinsteinEntropy ν μ`. -/
theorem internalEnergy_neg_boseEinsteinGen {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] :
    TauCeti.internalEnergy (fun r ↦ -boseEinsteinGen r) ν μ =
      ((-boseEinsteinEntropy ν μ : ℝ) : EReal) := by
  have hrec : TauCeti.recessionConstant (fun r ↦ -boseEinsteinGen r) = ((0 : ℝ) : EReal) := by
    simpa using recessionConstant_neg_boseEinsteinGen
  have hsing : μ.singularPart ν univ ≠ ∞ :=
    (lt_of_le_of_lt (Measure.singularPart_le μ ν univ) (measure_lt_top μ univ)).ne
  have hint_neg : Integrable (fun x ↦ -boseEinsteinGen (μ.rnDeriv ν x).toReal) ν :=
    integrable_boseEinsteinGen_rnDeriv.neg
  rw [TauCeti.internalEnergy_eq_potentialEnergy_add hrec hsing, zero_mul, EReal.coe_zero, add_zero,
    TauCeti.potentialEnergy_of_integrable hint_neg, integral_neg, boseEinsteinEntropy_def]

/-- For any measure `ν` and `ν`-almost-everywhere nonnegative function `ψ : α → ℝ`, the bosonic
energy-density factor `ψ x * (exp (ψ x) - 1)⁻¹` lies in `[0, 1]` `ν`-almost everywhere. -/
theorem ae_mul_exp_sub_one_inv_mem_Icc {ν : Measure α} {ψ : α → ℝ} (hnn : ∀ᵐ x ∂ν, 0 ≤ ψ x) :
    ∀ᵐ x ∂ν, 0 ≤ ψ x * (Real.exp (ψ x) - 1)⁻¹ ∧ ψ x * (Real.exp (ψ x) - 1)⁻¹ ≤ 1 := by
  filter_upwards [hnn] with x hx
  rcases hx.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hexp : ψ x ≤ Real.exp (ψ x) - 1 := by linarith [Real.add_one_le_exp (ψ x)]
    have hexp_pos : 0 < Real.exp (ψ x) - 1 := by linarith
    refine ⟨mul_nonneg hpos.le (inv_nonneg.2 hexp_pos.le), ?_⟩
    calc ψ x * (Real.exp (ψ x) - 1)⁻¹
        ≤ (Real.exp (ψ x) - 1) * (Real.exp (ψ x) - 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hexp (inv_nonneg.2 hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

/-- On a finite measure space `(α, ν)`, for every `ν`-almost-everywhere measurable and
`ν`-almost-everywhere nonnegative dispersion `ψ : α → ℝ`, the equilibrium energy density
`x ↦ ψ x * (exp (ψ x) - 1)⁻¹` is `ν`-integrable. -/
theorem integrable_mul_exp_sub_one_inv {ν : Measure α} [IsFiniteMeasure ν] {ψ : α → ℝ}
    (hmeas : AEMeasurable ψ ν) (hnn : ∀ᵐ x ∂ν, 0 ≤ ψ x) :
    Integrable (fun x ↦ ψ x * (Real.exp (ψ x) - 1)⁻¹) ν := by
  have hae_meas : AEStronglyMeasurable (fun x ↦ ψ x * (Real.exp (ψ x) - 1)⁻¹) ν :=
    (hmeas.mul
      ((Real.measurable_exp.comp_aemeasurable hmeas).sub_const 1).inv).aestronglyMeasurable
  refine (integrable_const (1 : ℝ)).mono' hae_meas ?_
  filter_upwards [ae_mul_exp_sub_one_inv_mem_Icc hnn] with x ⟨h0, h1⟩
  rwa [Real.norm_of_nonneg h0]

/-- Under the Bose–Einstein equilibrium measure `μ_B = ν.withDensity (ENNReal.ofReal ∘ B)` with
`B x = (exp (ψ x) - 1)⁻¹`, the integral of `ψ` equals `∫ ψ x * (exp (ψ x) - 1)⁻¹ ∂ν`. -/
theorem integral_withDensity_exp_sub_one_inv {ν : Measure α} {ψ : α → ℝ}
    (hψ_meas : AEMeasurable ψ ν) (hψ_nn : ∀ᵐ x ∂ν, 0 ≤ ψ x) :
    ∫ x, ψ x ∂(ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) =
      ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν := by
  have hB_meas : AEMeasurable (fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) ν :=
    ((Real.measurable_exp.comp_aemeasurable hψ_meas).sub_const 1).inv.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hB_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hψ_nn] with x hx
  have hB_nn : 0 ≤ (Real.exp (ψ x) - 1)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.one_le_exp hx))
  rw [ENNReal.toReal_ofReal hB_nn, smul_eq_mul, mul_comm]

private lemma integral_lebesgueDecomposition_rnDeriv {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_int : Integrable ψ μ) :
    Integrable ψ (μ.singularPart ν) ∧
      Integrable (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal) ν ∧
      ∫ x, ψ x ∂μ = ∫ x, ψ x ∂(μ.singularPart ν) + ∫ x, ψ x * (μ.rnDeriv ν x).toReal ∂ν := by
  have hdecomp : μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) :=
    μ.haveLebesgueDecomposition_add ν
  have hψ_sum : Integrable ψ (μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)) :=
    hdecomp ▸ hψ_int
  have hψ_sing : Integrable ψ (μ.singularPart ν) := hψ_sum.left_of_add_measure
  have hψ_ac : Integrable ψ (ν.withDensity (μ.rnDeriv ν)) := hψ_sum.right_of_add_measure
  have hψf : Integrable (fun x ↦ ψ x * (μ.rnDeriv ν x).toReal) ν :=
    (integrable_withDensity_iff (Measure.measurable_rnDeriv μ ν)
      (Measure.rnDeriv_lt_top μ ν)).1 hψ_ac
  refine ⟨hψ_sing, hψf, ?_⟩
  conv_lhs => rw [hdecomp]
  rw [integral_add_measure hψ_sing hψ_ac,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ ν)
      (Measure.rnDeriv_lt_top μ ν)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **Exact Bose–Einstein Variational Deficit Identity**: for finite measures `ν, μ` and a
nonnegative dispersion `ψ` that is `ν`-almost-everywhere positive with
`B := (exp ∘ ψ - 1)⁻¹ ∈ L¹(ν)` and `ψ ∈ L¹(μ)`, the entropy gap relative to
`μ_B = ν.withDensity (ENNReal.ofReal ∘ B)` decomposes into the `ν`-integral of the nonpositive
relative generator `boseEinsteinRelGen (dμ / dν) B` minus the singular energy
`∫ ψ ∂(μ.singularPart ν)`. -/
theorem boseEinsteinEntropy_sub_withDensity_eq {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hB_int : Integrable (fun x ↦ (Real.exp (ψ x) - 1)⁻¹) ν) (hψ_int : Integrable ψ μ) :
    boseEinsteinEntropy ν μ -
        (boseEinsteinEntropy ν
            (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) +
          ∫ x, ψ x ∂μ - ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν) =
      ∫ x, boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν -
        ∫ x, ψ x ∂(μ.singularPart ν) ∧
      Integrable
        (fun x ↦ boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹)) ν := by
  let B : α → ℝ := fun x ↦ (Real.exp (ψ x) - 1)⁻¹
  let f : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hB_pos : ∀ᵐ x ∂ν, 0 < B x := by
    filter_upwards [hψ_pos] with x hx
    exact inv_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 hx))
  have hlogB : ∀ᵐ x ∂ν, Real.log ((1 + B x) / B x) = ψ x := by
    filter_upwards [hψ_pos] with x hx
    have hexp_pos : 0 < Real.exp (ψ x) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)
    have hdiv : (1 + B x) / B x = Real.exp (ψ x) := by
      dsimp only [B]
      field_simp [hexp_pos.ne']
      ring
    rw [hdiv, Real.log_exp]
  have hψ_meas : AEMeasurable ψ ν := by
    refine (Real.measurable_log.comp_aemeasurable
      ((aemeasurable_const.add hB_int.aemeasurable).div hB_int.aemeasurable)).congr hlogB
  have hψB_int : Integrable (fun x ↦ ψ x * B x) ν :=
    integrable_mul_exp_sub_one_inv hψ_meas (ae_of_all _ hψ_nn)
  have hgenB_int : Integrable (fun x ↦ boseEinsteinGen (B x)) ν := by
    refine (hB_int.add (integrable_const 1)).mono'
      (continuous_boseEinsteinGen.measurable.comp_aemeasurable
        hB_int.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hB_pos] with x hx
    rw [Pi.add_apply, Real.norm_of_nonneg (boseEinsteinGen_nonneg _)]
    exact boseEinsteinGen_le_add_one hx.le
  have hgenf_int : Integrable (fun x ↦ boseEinsteinGen (f x)) ν :=
    integrable_boseEinsteinGen_rnDeriv
  obtain ⟨_, hψf_int_raw, hψ_decomp⟩ := integral_lebesgueDecomposition_rnDeriv (ν := ν) hψ_int
  have hψf_int : Integrable (fun x ↦ ψ x * f x) ν := hψf_int_raw
  have hsub1_int : Integrable (fun x ↦ boseEinsteinGen (f x) - boseEinsteinGen (B x)) ν :=
    hgenf_int.sub hgenB_int
  have hsub2_int :
      Integrable (fun x ↦ boseEinsteinGen (f x) - boseEinsteinGen (B x) - ψ x * f x) ν :=
    hsub1_int.sub hψf_int
  have hrel_ae : (fun x ↦ boseEinsteinRelGen (f x) (B x)) =ᵐ[ν]
      fun x ↦ boseEinsteinGen (f x) - boseEinsteinGen (B x) - ψ x * f x + ψ x * B x := by
    filter_upwards [hB_pos, hlogB] with x hxB hxlog
    have hsub := boseEinsteinGen_sub_eq (ENNReal.toReal_nonneg : 0 ≤ f x) hxB
    rw [hxlog] at hsub
    linarith
  have hrel_int : Integrable (fun x ↦ boseEinsteinRelGen (f x) (B x)) ν :=
    (hsub2_int.add hψB_int).congr hrel_ae.symm
  refine ⟨?_, hrel_int⟩
  have hrel_eq : ∫ x, boseEinsteinRelGen (f x) (B x) ∂ν =
      boseEinsteinEntropy ν μ -
        boseEinsteinEntropy ν (ν.withDensity fun x ↦ ENNReal.ofReal (B x)) -
        ∫ x, ψ x * f x ∂ν + ∫ x, ψ x * B x ∂ν := by
    rw [integral_congr_ae hrel_ae,
      integral_add hsub2_int hψB_int,
      integral_sub hsub1_int hψf_int,
      integral_sub hgenf_int hgenB_int,
      boseEinsteinEntropy_withDensity_ofReal hB_int.aemeasurable]
    rfl
  linarith

/-- **Bose–Einstein Variational Inequality**: for finite measures `ν, μ` and a nonnegative
dispersion `ψ` that is `ν`-almost-everywhere positive with `B := (exp ∘ ψ - 1)⁻¹ ∈ L¹(ν)` and
`ψ ∈ L¹(μ)`, the Bose–Einstein entropy of `μ` is at most that of the Bose–Einstein distribution
`μ_B = ν.withDensity (ENNReal.ofReal ∘ B)` plus `∫ ψ ∂μ - ∫ ψ * B ∂ν`. -/
theorem boseEinsteinEntropy_le_withDensity_add {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hB_int : Integrable (fun x ↦ (Real.exp (ψ x) - 1)⁻¹) ν) (hψ_int : Integrable ψ μ) :
    boseEinsteinEntropy ν μ ≤
      boseEinsteinEntropy ν
          (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) +
        ∫ x, ψ x ∂μ - ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν := by
  obtain ⟨hdef, _⟩ := boseEinsteinEntropy_sub_withDensity_eq (μ := μ) hψ_nn hψ_pos hB_int hψ_int
  have hrel_nonpos :
      ∫ x, boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν ≤ 0 := by
    have hae : (fun x ↦
        boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹)) ≤ᵐ[ν] 0 := by
      filter_upwards [hψ_pos] with x hx
      exact boseEinsteinRelGen_nonpos ENNReal.toReal_nonneg
        (inv_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 hx)))
    exact integral_nonpos_of_ae hae
  have hsing_nn : 0 ≤ ∫ x, ψ x ∂(μ.singularPart ν) := integral_nonneg hψ_nn
  linarith

/-- **Bose–Einstein Variational Equality Characterization**: equality holds in
`boseEinsteinEntropy_le_withDensity_add` if and only if the absolutely continuous density
`(dμ / dν)` equals the Bose–Einstein distribution `(exp ∘ ψ - 1)⁻¹` `ν`-almost everywhere and the
singular part `μ.singularPart ν` satisfies `∫ ψ ∂(μ.singularPart ν) = 0`. -/
theorem boseEinsteinEntropy_eq_withDensity_add_iff {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hB_int : Integrable (fun x ↦ (Real.exp (ψ x) - 1)⁻¹) ν) (hψ_int : Integrable ψ μ) :
    boseEinsteinEntropy ν μ =
        boseEinsteinEntropy ν
            (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) +
          ∫ x, ψ x ∂μ - ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν ↔
      (∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (Real.exp (ψ x) - 1)⁻¹) ∧
        ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by
  obtain ⟨hdef, hrel_int⟩ :=
    boseEinsteinEntropy_sub_withDensity_eq (μ := μ) hψ_nn hψ_pos hB_int hψ_int
  have hB_pos : ∀ᵐ x ∂ν, 0 < (Real.exp (ψ x) - 1)⁻¹ := by
    filter_upwards [hψ_pos] with x hx
    exact inv_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 hx))
  have hneg_nn : 0 ≤ᵐ[ν] fun x ↦
      -boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) := by
    filter_upwards [hB_pos] with x hxB
    exact neg_nonneg.2 (boseEinsteinRelGen_nonpos ENNReal.toReal_nonneg hxB)
  have hrel_nonpos :
      ∫ x, boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν ≤ 0 := by
    have := integral_nonneg_of_ae hneg_nn
    rw [integral_neg] at this
    linarith
  have hsing_nn : 0 ≤ ∫ x, ψ x ∂(μ.singularPart ν) := integral_nonneg hψ_nn
  refine ⟨fun heq ↦ ?_, fun ⟨hrn, hsing⟩ ↦ ?_⟩
  · have hrel_zero :
        ∫ x, boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν = 0 := by
      linarith
    have hsing_zero : ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by linarith
    have hneg_zero :
        ∫ x, -boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν = 0 := by
      rw [integral_neg, hrel_zero, neg_zero]
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hneg_nn hrel_int.neg).1 hneg_zero
    refine ⟨?_, hsing_zero⟩
    filter_upwards [hae_zero, hB_pos] with x hx0 hxB
    have hx_rel : boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) = 0 :=
      neg_eq_zero.1 hx0
    exact (boseEinsteinRelGen_eq_zero_iff ENNReal.toReal_nonneg hxB).1 hx_rel
  · have hrel_zero :
        ∫ x, boseEinsteinRelGen (μ.rnDeriv ν x).toReal ((Real.exp (ψ x) - 1)⁻¹) ∂ν = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero α ℝ)
      filter_upwards [hrn, hB_pos] with x hx hxB
      rw [hx, boseEinsteinRelGen_self hxB]
    linarith [hsing]

/-- Constrained Bose–Einstein maximization bound: if `∫ ψ ∂μ ≤ ∫ ψ * (exp ∘ ψ - 1)⁻¹ ∂ν`, then
`boseEinsteinEntropy ν μ` is at most the Bose–Einstein entropy of
`ν.withDensity (ENNReal.ofReal ∘ (exp ∘ ψ - 1)⁻¹)`. -/
theorem boseEinsteinEntropy_le_of_integral_le {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hB_int : Integrable (fun x ↦ (Real.exp (ψ x) - 1)⁻¹) ν) (hψ_int : Integrable ψ μ)
    (hle : ∫ x, ψ x ∂μ ≤ ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν) :
    boseEinsteinEntropy ν μ ≤
      boseEinsteinEntropy ν
        (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) := by
  linarith [boseEinsteinEntropy_le_withDensity_add hψ_nn hψ_pos hB_int hψ_int]

/-- Constrained Bose–Einstein maximization equality criterion: under the moment constraint
`∫ ψ ∂μ = ∫ ψ * (exp ∘ ψ - 1)⁻¹ ∂ν`, `μ` attains the maximum Bose–Einstein entropy if and only if
`(μ.rnDeriv ν x).toReal = (exp (ψ x) - 1)⁻¹` `ν`-almost everywhere and
`∫ ψ ∂(μ.singularPart ν) = 0`. -/
theorem boseEinsteinEntropy_eq_iff_of_integral_eq {ν μ : Measure α} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {ψ : α → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_pos : ∀ᵐ x ∂ν, 0 < ψ x)
    (hB_int : Integrable (fun x ↦ (Real.exp (ψ x) - 1)⁻¹) ν) (hψ_int : Integrable ψ μ)
    (heq : ∫ x, ψ x ∂μ = ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν) :
    boseEinsteinEntropy ν μ =
        boseEinsteinEntropy ν
          (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) ↔
      (∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (Real.exp (ψ x) - 1)⁻¹) ∧
        ∫ x, ψ x ∂(μ.singularPart ν) = 0 := by
  have h := boseEinsteinEntropy_eq_withDensity_add_iff hψ_nn hψ_pos hB_int hψ_int
  have hsub : boseEinsteinEntropy ν
        (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) +
      ∫ x, ψ x ∂μ - ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν =
    boseEinsteinEntropy ν
      (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) := by linarith
  rwa [hsub] at h

end BoseEinsteinEntropy

/-! ### Concrete Separation and Condensation Examples on `Bool` -/

section BoolExamples

private lemma rnDeriv_smul_dirac_true_count_false (c : ℝ≥0) :
    (((c : ℝ≥0) • Measure.dirac true : Measure Bool).rnDeriv Measure.count) false = 0 := by
  let μ : Measure Bool := c • Measure.dirac true
  have hmeas_false : MeasurableSet ({false} : Set Bool) := trivial
  have hle := Measure.withDensity_rnDeriv_le μ (Measure.count : Measure Bool) ({false} : Set Bool)
  rw [withDensity_apply _ hmeas_false, lintegral_singleton, Measure.count_singleton' hmeas_false,
    mul_one] at hle
  have hμ0 : μ ({false} : Set Bool) = 0 := by simp [μ]
  exact nonpos_iff_eq_zero.1 (hμ0 ▸ hle)

/- Equality example for the constrained Bose–Einstein variational bound on `Bool`: with
`ν = Measure.count` and `ψ = fun _ ↦ Real.log 2`, the Bose–Einstein equilibrium density is
`(exp (ln 2) - 1)⁻¹ = 1`, so `μ_B = Measure.count` and `μ = Measure.count` attains equality. -/
example :
    let ν : Measure Bool := Measure.count
    let ψ : Bool → ℝ := fun _ ↦ Real.log 2
    let μB : Measure Bool := ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)
    μB = ν ∧
      boseEinsteinEntropy ν ν =
        boseEinsteinEntropy ν μB + ∫ x, ψ x ∂ν -
          ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν := by
  dsimp only
  have hB1 : (Real.exp (Real.log 2) - 1)⁻¹ = (1 : ℝ) := by
    rw [Real.exp_log two_pos]
    norm_num
  have hμB : (Measure.count : Measure Bool).withDensity
      (fun _ : Bool ↦ ENNReal.ofReal ((Real.exp (Real.log 2) - 1)⁻¹)) = Measure.count := by
    simp [hB1]
  refine ⟨hμB, ?_⟩
  rw [hμB]
  simp [hB1]

/- Strict inequality example for the constrained Bose–Einstein variational bound on `Bool`: with
`ν = Measure.count` and `ψ = fun _ ↦ Real.log 2`, `μ = (2 : ℝ≥0) • Measure.dirac true` has the same
constrained energy `∫ ψ ∂μ = 2 * ln 2 = ∫ ψ * B ∂ν` as `μ_B = Measure.count`, yet satisfies the
strict inequality `boseEinsteinEntropy ν μ < boseEinsteinEntropy ν μ_B`. -/
example :
    let ν : Measure Bool := Measure.count
    let ψ : Bool → ℝ := fun _ ↦ Real.log 2
    let μB : Measure Bool := ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)
    let μ : Measure Bool := (2 : ℝ≥0) • Measure.dirac true
    ∫ x, ψ x ∂μ = ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν ∧
      boseEinsteinEntropy ν μ < boseEinsteinEntropy ν μB := by
  dsimp only
  let ν : Measure Bool := Measure.count
  let ψ : Bool → ℝ := fun _ ↦ Real.log 2
  let μB : Measure Bool := ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)
  let μ : Measure Bool := (2 : ℝ≥0) • Measure.dirac true
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB1 : (Real.exp (Real.log 2) - 1)⁻¹ = (1 : ℝ) := by
    rw [Real.exp_log two_pos]
    norm_num
  have hcount_univ : ν.real univ = 2 := by
    rw [measureReal_def, Measure.count_univ]
    norm_num
  have hμ_univ : μ.real univ = 2 := by
    rw [measureReal_def]
    simp [μ]
  have henergy : ∫ x, ψ x ∂μ = ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν := by
    change ∫ _, Real.log 2 ∂μ = ∫ _, Real.log 2 * (Real.exp (Real.log 2) - 1)⁻¹ ∂ν
    rw [hB1, mul_one, integral_const, integral_const, hμ_univ, hcount_univ]
  have hle : boseEinsteinEntropy ν μ ≤ boseEinsteinEntropy ν μB :=
    boseEinsteinEntropy_le_of_integral_le (fun _ ↦ hlog2.le) (ae_of_all _ fun _ ↦ hlog2)
      Integrable.of_finite Integrable.of_finite henergy.le
  refine ⟨henergy, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  obtain ⟨hrn, _⟩ := (boseEinsteinEntropy_eq_iff_of_integral_eq (fun _ ↦ hlog2.le)
    (ae_of_all _ fun _ ↦ hlog2) Integrable.of_finite Integrable.of_finite henergy).1 heq
  have hfalse_ae : ∀ P : Bool → Prop, (∀ᵐ b ∂ν, P b) → P false := by
    intro P hP
    by_contra hnf
    have hsub : ({false} : Set Bool) ⊆ {b : Bool | ¬ P b} := singleton_subset_iff.2 hnf
    have h0 : ν {false} = 0 := measure_mono_null hsub (ae_iff.1 hP)
    simp [ν] at h0
  have hval := hfalse_ae _ hrn
  rw [rnDeriv_smul_dirac_true_count_false 2, ENNReal.toReal_zero, hB1] at hval
  norm_num at hval

/- Zero-mode singular condensate example for Bose–Einstein entropy on `Bool`: relative to
`ν = Measure.dirac false` with dispersion `ψ false = Real.log 2`, `ψ true = 0`, the measure
`μ = Measure.dirac false + Measure.dirac true` has nonzero singular part `Measure.dirac true` yet
attains exact equality in the Bose–Einstein variational inequality. -/
example :
    let ν : Measure Bool := Measure.dirac false
    let ψ : Bool → ℝ := fun b ↦ if b then 0 else Real.log 2
    let μ : Measure Bool := Measure.dirac false + Measure.dirac true
    μ.singularPart ν ≠ 0 ∧
      boseEinsteinEntropy ν μ =
        boseEinsteinEntropy ν
            (ν.withDensity fun x ↦ ENNReal.ofReal ((Real.exp (ψ x) - 1)⁻¹)) +
          ∫ x, ψ x ∂μ - ∫ x, ψ x * (Real.exp (ψ x) - 1)⁻¹ ∂ν := by
  dsimp only
  let ν : Measure Bool := Measure.dirac false
  let μ : Measure Bool := Measure.dirac false + Measure.dirac true
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB1 : (Real.exp (Real.log 2) - 1)⁻¹ = (1 : ℝ) := by
    rw [Real.exp_log two_pos]
    norm_num
  have hperp : (Measure.dirac true : Measure Bool) ⟂ₘ ν :=
    ⟨{false}, trivial, by simp, by simp [ν]⟩
  have hsing_eq : μ.singularPart ν = Measure.dirac true := by
    rw [Measure.singularPart_add, Measure.singularPart_self, zero_add,
      Measure.singularPart_eq_self.2 hperp]
  have hsing_ne : μ.singularPart ν ≠ 0 := by
    rw [hsing_eq]
    exact NeZero.ne _
  have hdirac : ∀ᵐ b ∂ν, b = false :=
    (ae_dirac_iff (a := false) (p := fun b : Bool ↦ b = false) trivial).2 rfl
  have hψ_pos : ∀ᵐ b ∂ν, 0 < (if b then (0 : ℝ) else Real.log 2) :=
    hdirac.mono fun b hb ↦ by subst hb; simp [hlog2]
  refine ⟨hsing_ne, ?_⟩
  rw [boseEinsteinEntropy_eq_withDensity_add_iff
    (fun b ↦ by cases b <;> simp [hlog2.le])
    hψ_pos Integrable.of_finite Integrable.of_finite]
  refine ⟨?_, ?_⟩
  · have hrn : μ.rnDeriv ν =ᵐ[ν] ν.rnDeriv ν :=
      Measure.rnDeriv_add_of_mutuallySingular ν (Measure.dirac true) ν hperp
    filter_upwards [hrn, Measure.rnDeriv_self ν, hdirac] with b hb1 hb2 hbf
    subst hbf
    change ((μ.rnDeriv ν) false).toReal = _
    simp [hb1, hb2, hB1]
  · rw [hsing_eq, integral_dirac]
    simp

end BoolExamples

end PaperLib.InformationTheory
