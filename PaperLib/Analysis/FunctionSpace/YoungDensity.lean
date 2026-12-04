module

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Superquadratic Young Functions with Second-Order Logarithmic-Derivative Growth Bounds

Reusable infrastructure extending `PaperLib.MeasureTheory.Function.NFunction` for
Young functions $A(t) = \int_0^{|t|} a(\tau)\,d\tau$ whose odd continuous density $a$ is $C^1$
and twice differentiable on $(0, \infty)$, satisfying the two-sided superquadratic second-order
logarithmic-derivative growth condition
$$0 < p - 2 \le \frac{t a''(t)}{a'(t)} \le q - 2 < \infty \qquad (t > 0)$$
with $2 < p \le q < \infty$.

## Main declarations
* `PaperLib.MeasureTheory.HasLogDerivGrowthBounds`,
  `PaperLib.MeasureTheory.hasLogDerivGrowthBounds_iff`,
  `PaperLib.MeasureTheory.hasLogDerivGrowthBounds_iff_div`, and
  `PaperLib.MeasureTheory.HasLogDerivGrowthBounds.*` projections.
* `PaperLib.MeasureTheory.youngIntegral`, `PaperLib.MeasureTheory.youngIntegral_def`,
  `PaperLib.MeasureTheory.youngIntegral_zero`, `PaperLib.MeasureTheory.youngIntegral_neg`,
  `PaperLib.MeasureTheory.youngIntegral_abs`, `PaperLib.MeasureTheory.youngIntegral_of_nonneg`,
  `PaperLib.MeasureTheory.youngIntegral_nonneg`,
  `PaperLib.MeasureTheory.youngIntegral_pos_of_ne_zero`,
  `PaperLib.MeasureTheory.youngIntegral_strictMonoOn_Ici`,
  `PaperLib.MeasureTheory.continuous_youngIntegral`,
  `PaperLib.MeasureTheory.hasDerivAt_youngIntegral`,
  `PaperLib.MeasureTheory.hasDerivAt_all_youngIntegral`.
* `PaperLib.MeasureTheory.a'_mul_bounds_of_pos`, `PaperLib.MeasureTheory.mul_deriv_bounds`,
  `PaperLib.MeasureTheory.mul_a_bounds`, `PaperLib.MeasureTheory.nFunctionOfDensity_div`,
  `PaperLib.MeasureTheory.isNFunctionDensity_div`,
  `PaperLib.MeasureTheory.isNFunction_youngIntegral`,
  `PaperLib.MeasureTheory.hasSimonenkoBounds_div`,
  `PaperLib.MeasureTheory.hasScalingBounds_youngIntegral`,
  `PaperLib.MeasureTheory.hasScalingBounds_a`,
  `PaperLib.MeasureTheory.satisfiesDelta2_youngIntegral`,
  `PaperLib.MeasureTheory.satisfiesDelta2_nComplement_youngIntegral`,
  `PaperLib.MeasureTheory.a_one_bounds`, `PaperLib.MeasureTheory.power_bounds_normalized`,
  `PaperLib.MeasureTheory.a_add_le`, `PaperLib.MeasureTheory.a_sub_ge`,
  `PaperLib.MeasureTheory.abs_a_add_sub_le`,
  `PaperLib.MeasureTheory.abs_a_add_sub_le_of_normalized`,
  `PaperLib.MeasureTheory.nComplement_a_le`,
  `PaperLib.MeasureTheory.scaled_hasLogDerivGrowthBounds`.
* `PaperLib.MeasureTheory.powerYoungDensity`, `PaperLib.MeasureTheory.powerYoungDensity_def`,
  `PaperLib.MeasureTheory.powerYoungDensity_apply`,
  `PaperLib.MeasureTheory.hasLogDerivGrowthBounds_powerYoungDensity`,
  `PaperLib.MeasureTheory.youngIntegral_powerYoungDensity`,
  `PaperLib.MeasureTheory.youngIntegral_powerYoungDensity_one`,
  `PaperLib.MeasureTheory.doublePowerYoungDensity`,
  `PaperLib.MeasureTheory.doublePowerYoungDensity_def`,
  `PaperLib.MeasureTheory.doublePowerYoungDensity_apply`,
  `PaperLib.MeasureTheory.hasLogDerivGrowthBounds_doublePowerYoungDensity`,
  `PaperLib.MeasureTheory.youngIntegral_doublePowerYoungDensity`,
  `PaperLib.MeasureTheory.youngIntegral_doublePowerYoungDensity_one`,
  `PaperLib.MeasureTheory.not_hasLogDerivGrowthBounds_linear`.

## References
* J. Fernández Bonder and A. M. Salort, *Fractional order Orlicz-Sobolev spaces*,
  Journal of Functional Analysis (2019), DOI `10.1016/j.jfa.2019.04.003`.
* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*,
  Springer (2019), DOI `10.1007/978-3-030-15100-3`.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*,
  Springer (2001), DOI `10.1007/978-1-4613-0131-8`.
-/

public noncomputable section

open Filter Set Topology intervalIntegral _root_.MeasureTheory

namespace PaperLib.MeasureTheory

section GrowthBoundsDef

/-- A density `a : ℝ → ℝ` with positive-half-line derivative `a' : ℝ → ℝ` satisfies the
second-order logarithmic-derivative growth bounds with exponents `2 < p ≤ q < ∞` if `a` is odd,
continuous, strictly positive on `(0, ∞)`, differentiable on `(0, ∞)` with continuous strictly
positive derivative `a'`, and `a'` is differentiable at every `t > 0` with derivative `d₂`
satisfying `(p - 2) * a' t ≤ t * d₂ ≤ (q - 2) * a' t`. -/
def HasLogDerivGrowthBounds (a a' : ℝ → ℝ) (p q : ℝ) : Prop :=
  2 < p ∧ p ≤ q ∧ Function.Odd a ∧ Continuous a ∧ (∀ t > 0, 0 < a t) ∧
    (∀ t > 0, HasDerivAt a (a' t) t) ∧ ContinuousOn a' (Ioi 0) ∧ (∀ t > 0, 0 < a' t) ∧
    (∀ t > 0,
      ∃ d₂ : ℝ, HasDerivAt a' d₂ t ∧ (p - 2) * a' t ≤ t * d₂ ∧ t * d₂ ≤ (q - 2) * a' t)

/-- Definitional unfolding of `HasLogDerivGrowthBounds`. -/
theorem hasLogDerivGrowthBounds_iff {a a' : ℝ → ℝ} {p q : ℝ} :
    HasLogDerivGrowthBounds a a' p q ↔
      2 < p ∧ p ≤ q ∧ Function.Odd a ∧ Continuous a ∧ (∀ t > 0, 0 < a t) ∧
        (∀ t > 0, HasDerivAt a (a' t) t) ∧ ContinuousOn a' (Ioi 0) ∧ (∀ t > 0, 0 < a' t) ∧
        (∀ t > 0, ∃ d₂ : ℝ, HasDerivAt a' d₂ t ∧
          (p - 2) * a' t ≤ t * d₂ ∧ t * d₂ ≤ (q - 2) * a' t) :=
  Iff.rfl

/-- Division form of `HasLogDerivGrowthBounds`: `(p - 2) ≤ t * d₂ / a' t ≤ q - 2` on `(0, ∞)`. -/
theorem hasLogDerivGrowthBounds_iff_div {a a' : ℝ → ℝ} {p q : ℝ} :
    HasLogDerivGrowthBounds a a' p q ↔
      2 < p ∧ p ≤ q ∧ Function.Odd a ∧ Continuous a ∧ (∀ t > 0, 0 < a t) ∧
        (∀ t > 0, HasDerivAt a (a' t) t) ∧ ContinuousOn a' (Ioi 0) ∧ (∀ t > 0, 0 < a' t) ∧
        (∀ t > 0, ∃ d₂ : ℝ, HasDerivAt a' d₂ t ∧
          p - 2 ≤ t * d₂ / a' t ∧ t * d₂ / a' t ≤ q - 2) := by
  rw [hasLogDerivGrowthBounds_iff]
  constructor
  · rintro ⟨hp, hpq, hodd, hcont, hpos, hda, hca', ha'pos, hd₂⟩
    refine ⟨hp, hpq, hodd, hcont, hpos, hda, hca', ha'pos, fun t ht ↦ ?_⟩
    obtain ⟨d₂, hder, hlo, hhi⟩ := hd₂ t ht
    have hpos' := ha'pos t ht
    exact ⟨d₂, hder, (le_div_iff₀ hpos').2 hlo, (div_le_iff₀ hpos').2 hhi⟩
  · rintro ⟨hp, hpq, hodd, hcont, hpos, hda, hca', ha'pos, hd₂⟩
    refine ⟨hp, hpq, hodd, hcont, hpos, hda, hca', ha'pos, fun t ht ↦ ?_⟩
    obtain ⟨d₂, hder, hlo, hhi⟩ := hd₂ t ht
    have hpos' := ha'pos t ht
    exact ⟨d₂, hder, (le_div_iff₀ hpos').1 hlo, (div_le_iff₀ hpos').1 hhi⟩

namespace HasLogDerivGrowthBounds

variable {a a' : ℝ → ℝ} {p q : ℝ}

/-- Lower exponent strictly exceeds `2`. -/
theorem two_lt_p (h : HasLogDerivGrowthBounds a a' p q) : 2 < p := h.1

/-- Exponent ordering `p ≤ q`. -/
theorem p_le_q (h : HasLogDerivGrowthBounds a a' p q) : p ≤ q := h.2.1

/-- Lower exponent strictly exceeds `1`. -/
theorem one_lt_p (h : HasLogDerivGrowthBounds a a' p q) : 1 < p := lt_trans one_lt_two h.two_lt_p

/-- Upper exponent strictly exceeds `2`. -/
theorem two_lt_q (h : HasLogDerivGrowthBounds a a' p q) : 2 < q :=
  lt_of_lt_of_le h.two_lt_p h.p_le_q

/-- The density `a` is an odd function on `ℝ`. -/
theorem odd (h : HasLogDerivGrowthBounds a a' p q) : Function.Odd a := h.2.2.1

/-- Global continuity of `a` on `ℝ`. -/
theorem continuous (h : HasLogDerivGrowthBounds a a' p q) : Continuous a := h.2.2.2.1

/-- Strict positivity of `a` on `(0, ∞)`. -/
theorem pos (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} (ht : 0 < t) : 0 < a t :=
  h.2.2.2.2.1 t ht

/-- Differentiability of `a` on `(0, ∞)` with derivative `a' t`. -/
theorem hasDerivAt (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt a (a' t) t :=
  h.2.2.2.2.2.1 t ht

/-- Continuity of `a'` on `(0, ∞)`. -/
theorem continuousOn_deriv (h : HasLogDerivGrowthBounds a a' p q) : ContinuousOn a' (Ioi 0) :=
  h.2.2.2.2.2.2.1

/-- Strict positivity of `a'` on `(0, ∞)`. -/
theorem deriv_pos (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} (ht : 0 < t) : 0 < a' t :=
  h.2.2.2.2.2.2.2.1 t ht

/-- Existence of second derivative `d₂` of `a'` on `(0, ∞)` satisfying the two-sided growth
bounds. -/
theorem exists_hasDerivAt_deriv (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} (ht : 0 < t) :
    ∃ d₂ : ℝ, HasDerivAt a' d₂ t ∧ (p - 2) * a' t ≤ t * d₂ ∧ t * d₂ ≤ (q - 2) * a' t :=
  h.2.2.2.2.2.2.2.2 t ht

/-- Oddness evaluation `a (-t) = -a t`. -/
theorem neg (h : HasLogDerivGrowthBounds a a' p q) (t : ℝ) : a (-t) = -a t := h.odd t

/-- Vanishing at zero: `a 0 = 0`. -/
theorem map_zero (h : HasLogDerivGrowthBounds a a' p q) : a 0 = 0 := h.odd.map_zero

/-- Nonnegativity of `a` on `[0, ∞)`. -/
theorem nonneg_of_nonneg (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a t :=
  (eq_or_lt_of_le ht).elim (fun h0 ↦ by simp [← h0, h.map_zero]) fun hpos ↦ (h.pos hpos).le

/-- Magnitude symmetry `|a t| = a |t|` for all `t : ℝ`. -/
theorem abs_apply (h : HasLogDerivGrowthBounds a a' p q) (t : ℝ) : |a t| = a |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (h.nonneg_of_nonneg ht)]
  · have hpos := h.pos (neg_pos.2 ht)
    rw [abs_of_neg ht, show a t = -a (-t) by linarith [h.neg t], abs_neg, abs_of_pos hpos]

/-- Strict monotonicity of `a'` on `(0, ∞)`. -/
theorem strictMonoOn_deriv (h : HasLogDerivGrowthBounds a a' p q) : StrictMonoOn a' (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) h.continuousOn_deriv ?_
  rw [interior_Ioi]
  intro t ht
  obtain ⟨d₂, hd₂, hlo, _⟩ := h.exists_hasDerivAt_deriv ht
  rw [hd₂.deriv]
  have htd₂ : 0 < t * d₂ := lt_of_lt_of_le
    (mul_pos (sub_pos.2 h.two_lt_p) (h.deriv_pos ht)) hlo
  exact (mul_pos_iff_of_pos_left ht).1 htd₂

/-- Strict monotonicity of `a` on `[0, ∞)`. -/
theorem strictMonoOn_Ici (h : HasLogDerivGrowthBounds a a' p q) : StrictMonoOn a (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuous.continuousOn ?_
  rw [interior_Ici]
  intro t ht
  rw [(h.hasDerivAt ht).deriv]
  exact h.deriv_pos ht

/-- Global strict monotonicity of `a` on `ℝ`. -/
theorem strictMono (h : HasLogDerivGrowthBounds a a' p q) : StrictMono a := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact h.strictMonoOn_Ici hx (le_trans hx hxy.le) hxy
  · rcases le_or_gt 0 y with hy | hy
    · have hx' : a x < 0 := by
        have := h.pos (neg_pos.2 hx)
        linarith [h.neg x]
      exact hx'.trans_le (h.nonneg_of_nonneg hy)
    · have h1 := h.strictMonoOn_Ici (neg_nonneg.2 hy.le) (neg_nonneg.2 hx.le) (neg_lt_neg hxy)
      linarith [h.neg x, h.neg y]

/-- `a t = 0 ↔ t = 0`. -/
theorem eq_zero_iff (h : HasLogDerivGrowthBounds a a' p q) {t : ℝ} : a t = 0 ↔ t = 0 :=
  h.strictMono.injective.eq_iff' h.map_zero

end HasLogDerivGrowthBounds

end GrowthBoundsDef

section YoungIntegral

/-- The Young primitive `youngIntegral a t = ∫ τ in 0..|t|, a τ` generated by a density `a`. -/
def youngIntegral (a : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..|t|, a τ

/-- Definitional unfolding of `PaperLib.MeasureTheory.youngIntegral`. -/
theorem youngIntegral_def (a : ℝ → ℝ) (t : ℝ) :
    youngIntegral a t = ∫ τ in (0 : ℝ)..|t|, a τ := (rfl)

@[simp, grind =]
theorem youngIntegral_zero (a : ℝ → ℝ) : youngIntegral a 0 = 0 := by
  simp [youngIntegral_def]

@[simp, grind =]
theorem youngIntegral_neg (a : ℝ → ℝ) (t : ℝ) : youngIntegral a (-t) = youngIntegral a t := by
  simp [youngIntegral_def]

/-- Evenness of `youngIntegral a`. -/
theorem youngIntegral_even (a : ℝ → ℝ) : Function.Even (youngIntegral a) := youngIntegral_neg a

@[simp, grind =]
theorem youngIntegral_abs (a : ℝ → ℝ) (t : ℝ) : youngIntegral a |t| = youngIntegral a t := by
  simp [youngIntegral_def]

/-- Representation of `youngIntegral a t` for `0 ≤ t` without absolute value. -/
theorem youngIntegral_of_nonneg (a : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    youngIntegral a t = ∫ τ in (0 : ℝ)..t, a τ := by
  rw [youngIntegral_def, abs_of_nonneg ht]

/-- Nonnegativity of `youngIntegral a` when `a ≥ 0` on `(0, ∞)`. -/
theorem youngIntegral_nonneg {a : ℝ → ℝ} (ha : ∀ τ > 0, 0 ≤ a τ) (t : ℝ) :
    0 ≤ youngIntegral a t := by
  rw [youngIntegral_def, intervalIntegral.integral_of_le (abs_nonneg t)]
  exact setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ ha τ hτ.1

private lemma intervalIntegrable_Ici {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : IntervalIntegrable a volume x y :=
  (hcont.mono fun _ (hz : _ ∈ uIcc x y) ↦ le_trans (le_min hx hy) hz.1).intervalIntegrable

private lemma integral_pos_of_continuousOn_Ici {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0))
    (hpos : ∀ τ > 0, 0 < a τ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    0 < ∫ τ in x..y, a τ := by
  have hxm : x < (x + y) / 2 := by linarith
  have hmy : (x + y) / 2 < y := by linarith
  have hm_pos : 0 < (x + y) / 2 := lt_of_le_of_lt hx hxm
  have h1 : 0 ≤ ∫ τ in x..((x + y) / 2), a τ := by
    rw [intervalIntegral.integral_of_le hxm.le]
    exact setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ (hpos τ (lt_of_le_of_lt hx hτ.1)).le
  obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(x + y) / 2, le_rfl, hmy.le⟩
    (hcont.mono fun z hz ↦ le_trans hm_pos.le hz.1)
  have hτ₀_pos : 0 < a τ₀ := hpos τ₀ (lt_of_lt_of_le hm_pos hτ₀.1)
  have h2_le : a τ₀ * (y - (x + y) / 2) ≤ ∫ τ in ((x + y) / 2)..y, a τ := by
    have hconst : a τ₀ * (y - (x + y) / 2) = ∫ _ in ((x + y) / 2)..y, a τ₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    exact integral_mono_on hmy.le intervalIntegrable_const
      (intervalIntegrable_Ici hcont hm_pos.le (le_trans hx hxy.le))
      fun z hz ↦ hmin hz
  have h2 : 0 < ∫ τ in ((x + y) / 2)..y, a τ :=
    lt_of_lt_of_le (mul_pos hτ₀_pos (sub_pos.2 hmy)) h2_le
  have hsplit := integral_add_adjacent_intervals
    (intervalIntegrable_Ici hcont hx hm_pos.le)
    (intervalIntegrable_Ici hcont hm_pos.le (le_trans hx hxy.le))
  linarith

/-- Strict monotonicity of `youngIntegral a` on `[0, ∞)`. -/
theorem youngIntegral_strictMonoOn_Ici {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0))
    (hpos : ∀ τ > 0, 0 < a τ) : StrictMonoOn (youngIntegral a) (Ici 0) :=
  fun x hx y hy hxy ↦ by
    rw [youngIntegral_of_nonneg a hx, youngIntegral_of_nonneg a hy, ← sub_pos,
      integral_interval_sub_left (intervalIntegrable_Ici hcont le_rfl hy)
        (intervalIntegrable_Ici hcont le_rfl hx)]
    exact integral_pos_of_continuousOn_Ici hcont hpos hx hxy

/-- Strict positivity of `youngIntegral a t` for every `t ≠ 0`. -/
theorem youngIntegral_pos_of_ne_zero {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0))
    (hpos : ∀ τ > 0, 0 < a τ) {t : ℝ} (ht : t ≠ 0) : 0 < youngIntegral a t := by
  rw [← youngIntegral_abs a t, ← youngIntegral_zero a]
  exact youngIntegral_strictMonoOn_Ici hcont hpos le_rfl (abs_nonneg t) (abs_pos.2 ht)

/-- Global continuity of `youngIntegral a` when `a` is continuous on `[0, ∞)`. -/
theorem continuous_youngIntegral {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0)) :
    Continuous (youngIntegral a) := by
  have hcont_pos : ContinuousOn (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, a τ) (Ici 0) := fun u hu ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (u + 1) ⊆ Ici 0))
    have hK_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    refine ⟨min 1 (ε / max K 1), lt_min zero_lt_one (div_pos hε hK_pos), fun v hv hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hv_le : v ≤ u + 1 :=
      by linarith [(abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))).2]
    rw [integral_interval_sub_left (intervalIntegrable_Ici hcont le_rfl hv)
      (intervalIntegrable_Ici hcont le_rfl hu)]
    have hbd : ∀ τ ∈ uIoc u v, ‖a τ‖ ≤ max K 1 := fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) (u + 1) := by
        rcases le_total u v with huv | hvu
        · rw [uIoc_of_le huv] at hτ
          exact ⟨le_trans hu hτ.1.le, le_trans hτ.2 hv_le⟩
        · rw [uIoc_of_ge hvu] at hτ
          exact ⟨le_trans hv hτ.1.le, le_trans hτ.2 (by linarith)⟩
      exact le_trans (hK τ hτ') (le_max_left K 1)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := a) (a := u) (b := v)
      (C := max K 1) hbd
    rw [Real.norm_eq_abs] at hint
    have hlt := lt_of_lt_of_le hdist (min_le_right 1 (ε / max K 1))
    calc |∫ τ in u..v, a τ| ≤ max K 1 * |v - u| := hint
      _ < max K 1 * (ε / max K 1) := mul_lt_mul_of_pos_left hlt hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact hcont_pos.comp_continuous continuous_abs abs_nonneg

/-- Fundamental Theorem of Calculus on `(0, ∞)` for `youngIntegral a`. -/
theorem hasDerivAt_youngIntegral {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0)) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (youngIntegral a) (a t) t :=
  (integral_hasDerivAt_right (intervalIntegrable_Ici hcont le_rfl ht.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Ioi_subset_Ici_self) t ht)
    ((hcont.mono Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht))).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds ht) fun _ hx ↦ youngIntegral_of_nonneg a hx.le)

/-- Global differentiability of `youngIntegral a` on `ℝ` with derivative `a t` everywhere when
`a` is odd and continuous on `[0, ∞)`. -/
theorem hasDerivAt_all_youngIntegral {a : ℝ → ℝ} (hcont : ContinuousOn a (Ici 0))
    (hodd : Function.Odd a) (t : ℝ) : HasDerivAt (youngIntegral a) (a t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 := (hasDerivAt_youngIntegral hcont (neg_pos.2 ht)).comp t (hasDerivAt_neg t)
    rw [show youngIntegral a ∘ Neg.neg = youngIntegral a from funext (youngIntegral_neg a)] at h1
    convert h1 using 1
    have := hodd (-t)
    simp only [neg_neg] at this
    linarith
  · rw [hodd.map_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcw : ContinuousWithinAt a (Ici 0) 0 := hcont 0 le_rfl
    rw [ContinuousWithinAt, hodd.map_zero] at hcw
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.tendsto_nhdsWithin_nhds.1 hcw (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hxd
    have hx_abs : 0 < |x| := abs_pos.2 hx
    rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add, youngIntegral_zero, sub_zero,
      youngIntegral_def, abs_mul, abs_inv]
    have hbd : ∀ τ ∈ uIoc (0 : ℝ) |x|, ‖a τ‖ ≤ ε / 2 := fun τ hτ ↦ by
      rw [uIoc_of_le (abs_nonneg x)] at hτ
      have hτ_dist : dist τ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
        exact lt_of_le_of_lt hτ.2 hxd
      have h1 := hδ_spec hτ.1.le hτ_dist
      rw [Real.dist_eq, sub_zero] at h1
      rw [Real.norm_eq_abs]
      exact h1.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := a) (a := (0 : ℝ))
      (b := |x|) (C := ε / 2) hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (abs_nonneg x), mul_comm] at hint
    rw [inv_mul_lt_iff₀ hx_abs]
    exact lt_of_le_of_lt hint (mul_lt_mul_of_pos_left (half_lt_self hε) hx_abs)
  · exact hasDerivAt_youngIntegral hcont ht

end YoungIntegral

section AnalyticalTheorems

private lemma rpow_cancel_le {ρ t r A B : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    (A * ρ ^ (-r) ≤ B * (ρ * t) ^ (-r) → t ^ r * A ≤ B) ∧
      (B * (ρ * t) ^ (-r) ≤ A * ρ ^ (-r) → B ≤ t ^ r * A) := by
  have hρt := mul_pos hρ ht
  have h2 : ρ ^ (-r) * (ρ * t) ^ r = t ^ r := by
    rw [Real.mul_rpow hρ.le ht.le, ← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have h3 : (ρ * t) ^ (-r) * (ρ * t) ^ r = 1 := by
    rw [← Real.rpow_add hρt, neg_add_cancel, Real.rpow_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have hm := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hρt r).le
    rwa [mul_assoc A, h2, mul_assoc B, h3, mul_one, mul_comm A] at hm

private lemma scaling_bounds_of_deriv_bounds {f : ℝ → ℝ} {ℓ m : ℝ} (hℓm : ℓ ≤ m)
    (hf : ∀ τ > 0, ∃ f' : ℝ, HasDerivAt f f' τ ∧ ℓ * f τ ≤ τ * f' ∧ τ * f' ≤ m * f τ)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    min (t ^ ℓ) (t ^ m) * f ρ ≤ f (ρ * t) ∧ f (ρ * t) ≤ max (t ^ ℓ) (t ^ m) * f ρ := by
  have hder : ∀ r : ℝ, ∀ τ ∈ Ioi (0 : ℝ), ∃ f' : ℝ,
      HasDerivAt (fun x ↦ f x * x ^ (-r)) (τ ^ (-r - 1) * (τ * f' - r * f τ)) τ ∧
        ℓ * f τ ≤ τ * f' ∧ τ * f' ≤ m * f τ := fun r τ hτ ↦ by
    obtain ⟨f', hf', hlo, hhi⟩ := hf τ hτ
    refine ⟨f', ?_, hlo, hhi⟩
    convert hf'.mul (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hτ.ne')) using 1
    have hrpow : τ ^ (-r) = τ * τ ^ (-r - 1) := by
      conv_lhs => rw [show (-r : ℝ) = 1 + (-r - 1) by ring]
      rw [Real.rpow_add hτ, Real.rpow_one]
    rw [hrpow]; ring
  have hcont : ∀ r : ℝ, ContinuousOn (fun x ↦ f x * x ^ (-r)) (Ioi 0) := fun r τ hτ ↦
    (hder r τ hτ).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : ∀ r : ℝ, DifferentiableOn ℝ (fun x ↦ f x * x ^ (-r)) (interior (Ioi 0)) :=
    fun r ↦ by
      rw [interior_Ioi]
      exact fun τ hτ ↦ (hder r τ hτ).choose_spec.1.differentiableAt.differentiableWithinAt
  have hmon : MonotoneOn (fun x ↦ f x * x ^ (-ℓ)) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hcont ℓ) (hdiff ℓ) ?_
    rw [interior_Ioi]
    intro τ hτ
    obtain ⟨f', hd, hlo, _⟩ := hder ℓ τ hτ
    rw [hd.deriv]
    exact mul_nonneg (Real.rpow_pos_of_pos hτ _).le (sub_nonneg.2 hlo)
  have hant : AntitoneOn (fun x ↦ f x * x ^ (-m)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hcont m) (hdiff m) ?_
    rw [interior_Ioi]
    intro τ hτ
    obtain ⟨f', hd, _, hhi⟩ := hder m τ hτ
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hτ _).le (sub_nonpos.2 hhi)
  have hρt := mul_pos hρ ht
  rcases le_or_gt t 1 with ht1 | ht1
  · have hpow := Real.rpow_le_rpow_of_exponent_ge ht ht1 hℓm
    rw [min_eq_right hpow, max_eq_left hpow]
    have hle := mul_le_of_le_one_right hρ.le ht1
    exact ⟨(rpow_cancel_le hρ ht).1 (hant hρt hρ hle),
      (rpow_cancel_le hρ ht).2 (hmon hρt hρ hle)⟩
  · have hpow := Real.rpow_le_rpow_of_exponent_le ht1.le hℓm
    rw [min_eq_left hpow, max_eq_right hpow]
    have hle := le_mul_of_one_le_right hρ.le ht1.le
    exact ⟨(rpow_cancel_le hρ ht).1 (hmon hρ hρt hle),
      (rpow_cancel_le hρ ht).2 (hant hρ hρt hle)⟩

/-- Two-sided power bounds on `a' t` for `t > 0`:
`a' 1 * min (t ^ (p - 2)) (t ^ (q - 2)) ≤ a' t ≤ a' 1 * max (t ^ (p - 2)) (t ^ (q - 2))`. -/
theorem a'_mul_bounds_of_pos {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {t : ℝ} (ht : 0 < t) :
    a' 1 * min (t ^ (p - 2)) (t ^ (q - 2)) ≤ a' t ∧
      a' t ≤ a' 1 * max (t ^ (p - 2)) (t ^ (q - 2)) := by
  have h := scaling_bounds_of_deriv_bounds (sub_le_sub_right ha.p_le_q 2)
    (fun τ hτ ↦ ha.exists_hasDerivAt_deriv hτ) zero_lt_one ht
  simpa [mul_comm] using h

private lemma tendsto_deriv_nhdsWithin_zero {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) : Tendsto a' (𝓝[>] 0) (𝓝 0) := by
  have hp2 : 0 < p - 2 := sub_pos.2 ha.two_lt_p
  have hlim : Tendsto (fun t : ℝ ↦ a' 1 * t ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 (p - 2) (Or.inr hp2.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hp2.ne'] using h0.const_mul (a' 1)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ ht ↦ (ha.deriv_pos ht).le) ?_ hlim
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)] with t ht
  have hup := (a'_mul_bounds_of_pos ha ht.1).2
  have hpow := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (sub_le_sub_right ha.p_le_q 2)
  rwa [max_eq_left hpow] at hup

private lemma nonneg_of_Ioi_hasDerivAt_nonneg_of_tendsto_zero {f : ℝ → ℝ}
    (hf : ∀ τ > 0, ∃ f' : ℝ, HasDerivAt f f' τ ∧ 0 ≤ f')
    (hf_lim : Tendsto f (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun τ hτ ↦ (hf τ hτ).choose_spec.1.continuousAt.continuousWithinAt)
      (by rw [interior_Ioi]
          exact fun τ hτ ↦ (hf τ hτ).choose_spec.1.differentiableAt.differentiableWithinAt)
      (by rw [interior_Ioi]; intro τ hτ
          obtain ⟨f', hd, hf'⟩ := hf τ hτ
          rwa [hd.deriv])
  exact le_of_tendsto hf_lim (eventually_of_mem
    (inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds ht)) fun _ hε ↦ hmono hε.1 ht hε.2.le)

private lemma nonneg_of_Ici_hasDerivAt_nonneg {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hcont : ContinuousOn f (Ici 0)) (hf : ∀ τ > 0, ∃ f' : ℝ, HasDerivAt f f' τ ∧ 0 ≤ f')
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (by rw [interior_Ici]
          exact fun τ hτ ↦ (hf τ hτ).choose_spec.1.differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; intro τ hτ
          obtain ⟨f', hd, hf'⟩ := hf τ hτ
          rwa [hd.deriv])
  exact hf0 ▸ hmono le_rfl ht ht

/-- First-order logarithmic-derivative bounds: for all `t > 0`,
`(p - 1) * a t ≤ t * a' t ≤ (q - 1) * a t`. -/
theorem mul_deriv_bounds {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {t : ℝ} (ht : 0 < t) :
    (p - 1) * a t ≤ t * a' t ∧ t * a' t ≤ (q - 1) * a t := by
  have ha'_lim := tendsto_deriv_nhdsWithin_zero ha
  have hta'_lim : Tendsto (fun τ : ℝ ↦ τ * a' τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul ha'_lim
  have ha_lim : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    simpa [ha.map_zero] using (ha.continuous.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlo := nonneg_of_Ioi_hasDerivAt_nonneg_of_tendsto_zero
    (f := fun τ ↦ τ * a' τ - (p - 1) * a τ)
    (fun τ hτ ↦ let ⟨d₂, hd₂, hbd, _⟩ := ha.exists_hasDerivAt_deriv hτ
      ⟨τ * d₂ - (p - 2) * a' τ,
        (((hasDerivAt_id τ).mul hd₂).sub ((ha.hasDerivAt hτ).const_mul (p - 1))).congr_deriv
          (by simp only [id_eq]; ring), sub_nonneg.2 hbd⟩)
    (by simpa using hta'_lim.sub (ha_lim.const_mul (p - 1))) ht
  have hhi := nonneg_of_Ioi_hasDerivAt_nonneg_of_tendsto_zero
    (f := fun τ ↦ (q - 1) * a τ - τ * a' τ)
    (fun τ hτ ↦ let ⟨d₂, hd₂, _, hbd⟩ := ha.exists_hasDerivAt_deriv hτ
      ⟨(q - 2) * a' τ - τ * d₂,
        (((ha.hasDerivAt hτ).const_mul (q - 1)).sub ((hasDerivAt_id τ).mul hd₂)).congr_deriv
          (by simp only [id_eq]; ring), sub_nonneg.2 hbd⟩)
    (by simpa using (ha_lim.const_mul (q - 1)).sub hta'_lim) ht
  exact ⟨sub_nonneg.1 hlo, sub_nonneg.1 hhi⟩

/-- Integral-level Simonenko bounds: for all `t > 0`,
`p * youngIntegral a t ≤ t * a t ≤ q * youngIntegral a t`. -/
theorem mul_a_bounds {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {t : ℝ} (ht : 0 < t) :
    p * youngIntegral a t ≤ t * a t ∧ t * a t ≤ q * youngIntegral a t := by
  have hcont_y := continuous_youngIntegral ha.continuous.continuousOn
  have hlo := nonneg_of_Ici_hasDerivAt_nonneg
    (f := fun τ ↦ τ * a τ - p * youngIntegral a τ) (by simp)
    ((continuous_id.mul ha.continuous).sub (hcont_y.const_mul p)).continuousOn
    (fun τ hτ ↦ ⟨τ * a' τ - (p - 1) * a τ, (((hasDerivAt_id τ).mul (ha.hasDerivAt hτ)).sub
      ((hasDerivAt_youngIntegral ha.continuous.continuousOn hτ).const_mul p)).congr_deriv
      (by simp only [id_eq]; ring), sub_nonneg.2 (mul_deriv_bounds ha hτ).1⟩) ht.le
  have hhi := nonneg_of_Ici_hasDerivAt_nonneg
    (f := fun τ ↦ q * youngIntegral a τ - τ * a τ) (by simp)
    ((hcont_y.const_mul q).sub (continuous_id.mul ha.continuous)).continuousOn
    (fun τ hτ ↦ ⟨(q - 1) * a τ - τ * a' τ,
      (((hasDerivAt_youngIntegral ha.continuous.continuousOn hτ).const_mul q).sub
        ((hasDerivAt_id τ).mul (ha.hasDerivAt hτ))).congr_deriv (by simp only [id_eq]; ring),
      sub_nonneg.2 (mul_deriv_bounds ha hτ).2⟩) ht.le
  exact ⟨sub_nonneg.1 hlo, sub_nonneg.1 hhi⟩

/-- Scaling bounds for the density `a`: for all `ρ, t ≥ 0`,
`min (t ^ (p - 1)) (t ^ (q - 1)) * a ρ ≤ a (ρ * t) ≤ max (t ^ (p - 1)) (t ^ (q - 1)) * a ρ`. -/
theorem hasScalingBounds_a {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    min (t ^ (p - 1)) (t ^ (q - 1)) * a ρ ≤ a (ρ * t) ∧
      a (ρ * t) ≤ max (t ^ (p - 1)) (t ^ (q - 1)) * a ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp [ha.map_zero]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hp1 : p - 1 ≠ 0 := by linarith [ha.two_lt_p]
    have hq1 : q - 1 ≠ 0 := by linarith [ha.two_lt_q]
    simp [Real.zero_rpow hp1, Real.zero_rpow hq1, ha.map_zero]
  exact scaling_bounds_of_deriv_bounds (sub_le_sub_right ha.p_le_q 1)
    (fun τ hτ ↦ ⟨a' τ, ha.hasDerivAt hτ, mul_deriv_bounds ha hτ⟩) hρ_pos ht_pos

/-- Identification of `nFunctionOfDensity (fun t ↦ a t / t)` with `youngIntegral a`. -/
theorem nFunctionOfDensity_div (a : ℝ → ℝ) :
    nFunctionOfDensity (fun t ↦ a t / t) = youngIntegral a := by
  ext t
  rw [nFunctionOfDensity_def, youngIntegral_def,
    intervalIntegral.integral_of_le (abs_nonneg t),
    intervalIntegral.integral_of_le (abs_nonneg t)]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ mul_div_cancel₀ _ hτ.1.ne'

/-- Under `HasLogDerivGrowthBounds a a' p q`, `t ↦ a t / t` is an $N$-function density. -/
theorem isNFunctionDensity_div {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    IsNFunctionDensity (fun t ↦ a t / t) := by
  rw [isNFunctionDensity_iff]
  refine ⟨ha.continuous.continuousOn.div continuousOn_id fun _ ht ↦ ne_of_gt ht,
    fun _ ht ↦ div_pos (ha.pos ht) ht, fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne']
    exact ha.strictMono.monotone hxy
  · rw [tendsto_congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
      mul_div_cancel₀ (a t) ht.ne')]
    simpa [ha.map_zero] using (ha.continuous.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  · rw [tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t (ht : 0 < t) ↦
      mul_div_cancel₀ (a t) ht.ne')]
    have hp1 : 0 < p - 1 := by linarith [ha.two_lt_p]
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      ((tendsto_rpow_atTop hp1).const_mul_atTop (ha.pos zero_lt_one))
    have ht1 : 1 ≤ t := ht
    have hsc := (hasScalingBounds_a ha zero_le_one (zero_le_one.trans ht1)).1
    rw [one_mul, min_eq_left (Real.rpow_le_rpow_of_exponent_le ht1
      (sub_le_sub_right ha.p_le_q 1)), mul_comm] at hsc
    exact hsc

/-- Every `youngIntegral a` generated by `HasLogDerivGrowthBounds a a' p q` is an $N$-function. -/
theorem isNFunction_youngIntegral {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    IsNFunction (youngIntegral a) := by
  rw [← nFunctionOfDensity_div a]
  exact (isNFunctionDensity_div ha).isNFunction

/-- Two-sided Simonenko bounds for `(fun t ↦ a t / t)` and `youngIntegral a` with exponents
`(p, q)`. -/
theorem hasSimonenkoBounds_div {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    HasSimonenkoBounds (fun t ↦ a t / t) (youngIntegral a) p q := by
  rw [hasSimonenkoBounds_iff]
  intro t ht
  have hmul : a t / t * t ^ 2 = t * a t := by field_simp [ht.ne']
  rw [hmul]
  exact mul_a_bounds ha ht

/-- Fukagai–Narukawa scaling bounds `HasScalingBounds (youngIntegral a) p q`. -/
theorem hasScalingBounds_youngIntegral {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    HasScalingBounds (youngIntegral a) p q := by
  have hsim := hasSimonenkoBounds_div ha
  rw [← nFunctionOfDensity_div a] at hsim ⊢
  exact (isNFunctionDensity_div ha).hasScalingBounds (lt_trans zero_lt_two ha.two_lt_p)
    ha.p_le_q hsim

/-- Global `Δ₂` condition for `toYoungFunction (youngIntegral a)`. -/
theorem satisfiesDelta2_youngIntegral {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    SatisfiesDelta2 (toYoungFunction (youngIntegral a)) :=
  (hasScalingBounds_youngIntegral ha).satisfiesDelta2 (isNFunction_youngIntegral ha) ha.p_le_q

/-- Global `Δ₂` condition for `toYoungFunction (nComplement (youngIntegral a))`. -/
theorem satisfiesDelta2_nComplement_youngIntegral {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    SatisfiesDelta2 (toYoungFunction (nComplement (youngIntegral a))) := by
  have hsc := (hasScalingBounds_youngIntegral ha).hasScalingBounds_nComplement
    (isNFunction_youngIntegral ha) ha.one_lt_p ha.p_le_q
  have hp_sub : 0 < p - 1 := sub_pos.2 ha.one_lt_p
  have hq_sub : 0 < q - 1 := sub_pos.2 (lt_of_lt_of_le ha.one_lt_p ha.p_le_q)
  refine hsc.satisfiesDelta2 (isNFunction_youngIntegral ha).nComplement ?_
  rw [div_le_div_iff₀ hq_sub hp_sub]
  nlinarith [ha.p_le_q]

/-- Two-sided comparison bounds at `t = 1` relating `youngIntegral a 1`, `a 1`, and `a' 1`. -/
theorem a_one_bounds {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q) :
    (p * youngIntegral a 1 ≤ a 1 ∧ a 1 ≤ q * youngIntegral a 1) ∧
      ((p - 1) * a 1 ≤ a' 1 ∧ a' 1 ≤ (q - 1) * a 1) :=
  ⟨by simpa using mul_a_bounds ha zero_lt_one, by simpa using mul_deriv_bounds ha zero_lt_one⟩

private lemma a'_le_mul_youngIntegral_one {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) :
    a' 1 ≤ q * (q - 1) * youngIntegral a 1 := by
  have h1 := (a_one_bounds ha).1.2
  have h2 := (a_one_bounds ha).2.2
  have hq1 : 0 ≤ q - 1 := by linarith [ha.two_lt_q]
  nlinarith

/-- Normalized two-sided power control for `youngIntegral a`, `a`, and `a'` when
`youngIntegral a 1 = 1`. -/
theorem power_bounds_normalized {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) (h1 : youngIntegral a 1 = 1) :
    (∀ t ≥ 0, min (t ^ p) (t ^ q) ≤ youngIntegral a t ∧
        youngIntegral a t ≤ max (t ^ p) (t ^ q)) ∧
      (∀ t ≥ 0, p * min (t ^ (p - 1)) (t ^ (q - 1)) ≤ a t ∧
        a t ≤ q * max (t ^ (p - 1)) (t ^ (q - 1))) ∧
      (∀ t > 0, p * (p - 1) * min (t ^ (p - 2)) (t ^ (q - 2)) ≤ a' t ∧
        a' t ≤ q * (q - 1) * max (t ^ (p - 2)) (t ^ (q - 2))) := by
  have ha1 := (a_one_bounds ha).1
  have ha'1 := (a_one_bounds ha).2
  rw [h1, mul_one, mul_one] at ha1
  have hp1 : 0 ≤ p - 1 := by linarith [ha.two_lt_p]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsc := (hasScalingBounds_iff.1 (hasScalingBounds_youngIntegral ha)) 1 zero_le_one t ht
    rw [simonenkoLower_def, simonenkoUpper_def, one_mul, h1, mul_one, mul_one] at hsc
    exact hsc
  · have hsc := hasScalingBounds_a ha zero_le_one ht
    rw [one_mul] at hsc
    have hmin : 0 ≤ min (t ^ (p - 1)) (t ^ (q - 1)) :=
      le_min (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _)
    have hmax : 0 ≤ max (t ^ (p - 1)) (t ^ (q - 1)) :=
      le_max_of_le_left (Real.rpow_nonneg ht _)
    exact ⟨(mul_le_mul_of_nonneg_right ha1.1 hmin).trans (by linarith [hsc.1]),
      hsc.2.trans ((mul_le_mul_of_nonneg_left ha1.2 hmax).trans_eq (mul_comm _ _))⟩
  · have hsc := a'_mul_bounds_of_pos ha ht
    have hmin : 0 ≤ min (t ^ (p - 2)) (t ^ (q - 2)) :=
      le_min (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _)
    have hmax : 0 ≤ max (t ^ (p - 2)) (t ^ (q - 2)) :=
      le_max_of_le_left (Real.rpow_nonneg ht.le _)
    have hlo : p * (p - 1) ≤ a' 1 := by nlinarith
    have hhi : a' 1 ≤ q * (q - 1) := by nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hlo hmin).trans hsc.1,
      hsc.2.trans (mul_le_mul_of_nonneg_right hhi hmax)⟩

/-- Sub-homogeneous additivity bound on `[0, ∞)`: `a (r + t) ≤ 2 ^ (q - 1) * (a r + a t)`. -/
theorem a_add_le {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    a (r + t) ≤ 2 ^ (q - 1) * (a r + a t) := by
  have h2_pos : (0 : ℝ) ≤ 2 ^ (q - 1) := Real.rpow_nonneg zero_le_two _
  have hmax : max ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (q - 1)) = 2 ^ (q - 1) :=
    max_eq_right (Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_right ha.p_le_q 1))
  rcases le_total r t with hrt | htr
  · have h1 := ha.strictMono.monotone (show r + t ≤ t * 2 by linarith)
    have h2 := (hasScalingBounds_a ha ht zero_le_two).2
    rw [hmax] at h2
    have h3 : a t ≤ a r + a t := le_add_of_nonneg_left (ha.nonneg_of_nonneg hr)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 h2_pos))
  · have h1 := ha.strictMono.monotone (show r + t ≤ r * 2 by linarith)
    have h2 := (hasScalingBounds_a ha hr zero_le_two).2
    rw [hmax] at h2
    have h3 : a r ≤ a r + a t := le_add_of_nonneg_right (ha.nonneg_of_nonneg ht)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 h2_pos))

/-- Molina–Salort–Vivas difference lower bound: for all `t₁ ≤ t₂` in `ℝ`,
`2 ^ (-(q - 1)) * a (t₂ - t₁) ≤ a t₂ - a t₁`. -/
theorem a_sub_ge {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    2 ^ (-(q - 1)) * a (t₂ - t₁) ≤ a t₂ - a t₁ := by
  have hnonneg_sub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → a (y - x) ≤ a y - a x := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp [ha.map_zero]
    let r := y - x
    have hr : 0 < r := sub_pos.2 hlt
    have hnn := nonneg_of_Ici_hasDerivAt_nonneg
      (f := fun u ↦ a (u + r) - a u - a r) (by simp [ha.map_zero])
      (((ha.continuous.comp (continuous_id.add continuous_const)).sub ha.continuous).sub
        continuous_const).continuousOn
      (fun u hu ↦ ⟨a' (u + r) - a' u,
        (((ha.hasDerivAt (add_pos hu hr)).comp u ((hasDerivAt_id u).add_const r)).sub
          (ha.hasDerivAt hu)).sub_const (a r) |>.congr_deriv (by simp),
        sub_nonneg.2 (ha.strictMonoOn_deriv.monotoneOn hu (add_pos hu hr) (by linarith))⟩)
      hx
    dsimp [r] at hnn
    rw [add_sub_cancel] at hnn
    linarith
  have h2le1 : (2 : ℝ) ^ (-(q - 1)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [ha.two_lt_q])
  rcases le_or_gt 0 t₁ with ht₁ | ht₁
  · exact (mul_le_of_le_one_left (ha.nonneg_of_nonneg (sub_nonneg.2 ht)) h2le1).trans
      (hnonneg_sub ht₁ ht)
  · rcases le_or_gt t₂ 0 with ht₂ | ht₂
    · have h1 := hnonneg_sub (neg_nonneg.2 ht₂) (neg_le_neg ht)
      have heq : (-t₁) - (-t₂) = t₂ - t₁ := by ring
      rw [heq, ha.neg t₁, ha.neg t₂] at h1
      exact (mul_le_of_le_one_left (ha.nonneg_of_nonneg (sub_nonneg.2 ht)) h2le1).trans
        (by linarith)
    · have hadd := a_add_le ha (neg_pos.2 ht₁).le ht₂.le
      have h2pos : (0 : ℝ) < 2 ^ (-(q - 1)) := Real.rpow_pos_of_pos zero_lt_two _
      have hmul := mul_le_mul_of_nonneg_left hadd h2pos.le
      have hcancel : (2 : ℝ) ^ (-(q - 1)) * (2 : ℝ) ^ (q - 1) = 1 := by
        rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
      rw [← mul_assoc, hcancel, one_mul, ha.neg t₁] at hmul
      rw [show t₂ - t₁ = -t₁ + t₂ by ring]
      linarith

private lemma hasDerivAt_zero_of_growthBounds {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) : HasDerivAt a 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ha'_lim : Tendsto (fun x : ℝ ↦ a' |x|) (𝓝[≠] 0) (𝓝 0) := by
    refine (tendsto_deriv_nhdsWithin_zero ha).comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hx ↦ abs_pos.2 hx)
    simpa [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hp1 : 0 < p - 1 := by linarith [ha.two_lt_p]
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ a' |x| / (p - 1)) ?_
    (by simpa [zero_div] using ha'_lim.div_const (p - 1))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_abs : 0 < |x| := abs_pos.2 hx
  have hmul := (mul_deriv_bounds ha hx_abs).1
  rw [smul_eq_mul, zero_add, ha.map_zero, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv,
    ha.abs_apply, inv_mul_le_iff₀ hx_abs]
  have hdiv : a |x| ≤ |x| * (a' |x| / (p - 1)) := by
    rw [mul_comm |x|, div_mul_eq_mul_div, le_div_iff₀ hp1]
    linarith
  exact hdiv

/-- Global increment Lipschitz-type estimate for `a` on `ℝ` in terms of `a' 1` and
`q * (q - 1) * youngIntegral a 1`. -/
theorem abs_a_add_sub_le {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    (r t : ℝ) :
    |a (r + t) - a t| ≤ a' 1 * max ((|r| + |t|) ^ (p - 2)) ((|r| + |t|) ^ (q - 2)) * |r| ∧
      |a (r + t) - a t| ≤
        q * (q - 1) * youngIntegral a 1 * max ((|r| + |t|) ^ (p - 2)) ((|r| + |t|) ^ (q - 2)) *
          |r| := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hR : 0 < |r| + |t| := add_pos_of_pos_of_nonneg (abs_pos.2 hr) (abs_nonneg t)
  let R := |r| + |t|
  let M := max (R ^ (p - 2)) (R ^ (q - 2))
  let aDeriv : ℝ → ℝ := fun z ↦ if z = 0 then 0 else a' |z|
  have hder : ∀ z : ℝ, HasDerivAt a (aDeriv z) z := fun z ↦ by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have h1 := ((ha.hasDerivAt (neg_pos.2 hz)).comp z (hasDerivAt_neg z)).neg
      have h2 : HasDerivAt a (-(a' (-z) * -1)) z :=
        h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [ha.neg])
      simpa [aDeriv, hz.ne, abs_of_neg hz] using h2
    · simpa [aDeriv] using hasDerivAt_zero_of_growthBounds ha
    · simpa [aDeriv, hz.ne', abs_of_pos hz] using ha.hasDerivAt hz
  have hbd : ∀ z ∈ Icc (-R) R, ‖aDeriv z‖ ≤ a' 1 * M := fun z hz ↦ by
    have hz_abs : |z| ≤ R := abs_le.2 hz
    have h1 : ‖aDeriv z‖ ≤ a' R := by
      by_cases h0 : z = 0
      · simp only [aDeriv, h0, ↓reduceIte, norm_zero]
        exact (ha.deriv_pos hR).le
      · have hz_pos : 0 < |z| := abs_pos.2 h0
        simp only [aDeriv, h0, ↓reduceIte, Real.norm_eq_abs, abs_of_pos (ha.deriv_pos hz_pos)]
        exact ha.strictMonoOn_deriv.monotoneOn hz_pos hR hz_abs
    exact h1.trans (a'_mul_bounds_of_pos ha hR).2
  have ht_mem : t ∈ Icc (-R) R := abs_le.1 (le_add_of_nonneg_left (abs_nonneg r))
  have hrt_mem : r + t ∈ Icc (-R) R := abs_le.1 (abs_add_le r t)
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hder z).hasDerivWithinAt) hbd ht_mem hrt_mem
  simp only [Real.norm_eq_abs, add_sub_cancel_right] at hmvt
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg hR.le _)
  have hq1 : a' 1 ≤ q * (q - 1) * youngIntegral a 1 := a'_le_mul_youngIntegral_one ha
  exact ⟨hmvt, hmvt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq1 hM_nn) (abs_nonneg r))⟩

/-- Normalized increment bound for `a` when `youngIntegral a 1 = 1`. -/
theorem abs_a_add_sub_le_of_normalized {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) (h1 : youngIntegral a 1 = 1) (r t : ℝ) :
    |a (r + t) - a t| ≤
      q * (q - 1) * max ((|r| + |t|) ^ (p - 2)) ((|r| + |t|) ^ (q - 2)) * |r| := by
  simpa [h1] using (abs_a_add_sub_le ha r t).2

/-- Upper bound on the Legendre–Fenchel complement at `a t`:
`nComplement (youngIntegral a) (a t) ≤ (q - 1) * youngIntegral a |t|` for all `t : ℝ`. -/
theorem nComplement_a_le {a a' : ℝ → ℝ} {p q : ℝ} (ha : HasLogDerivGrowthBounds a a' p q)
    (t : ℝ) :
    nComplement (youngIntegral a) (a t) ≤ (q - 1) * youngIntegral a |t| := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ha.map_zero, (isNFunction_youngIntegral ha).nComplement_zero]
  have ht_abs : 0 < |t| := abs_pos.2 ht
  have hsim := hasSimonenkoBounds_div ha
  rw [← nFunctionOfDensity_div a] at hsim ⊢
  have hle := (isNFunctionDensity_div ha).nComplement_mul_density_le hsim ht_abs
  rw [div_mul_cancel₀ _ ht_abs.ne'] at hle
  rwa [← nComplement_abs, ha.abs_apply]

/-- Scaling invariance of `HasLogDerivGrowthBounds`: for `c > 0`, `t ↦ a (c * t)` and
`t ↦ c * a' (c * t)` satisfy `HasLogDerivGrowthBounds ... p q`. -/
theorem scaled_hasLogDerivGrowthBounds {a a' : ℝ → ℝ} {p q : ℝ}
    (ha : HasLogDerivGrowthBounds a a' p q) {c : ℝ} (hc : 0 < c) :
    HasLogDerivGrowthBounds (fun t ↦ a (c * t)) (fun t ↦ c * a' (c * t)) p q := by
  rw [hasLogDerivGrowthBounds_iff]
  refine ⟨ha.two_lt_p, ha.p_le_q, fun t ↦ by simp [mul_neg, ha.neg],
    ha.continuous.comp (continuous_const.mul continuous_id),
    fun _ ht ↦ ha.pos (mul_pos hc ht), fun t ht ↦ ?_,
    continuousOn_const.mul (ha.continuousOn_deriv.comp
      (continuous_const.mul continuous_id).continuousOn fun _ ht ↦ mul_pos hc ht),
    fun _ ht ↦ mul_pos hc (ha.deriv_pos (mul_pos hc ht)), fun t ht ↦ ?_⟩
  · exact ((ha.hasDerivAt (mul_pos hc ht)).comp t
      ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  · obtain ⟨d₂, hd₂, hlo, hhi⟩ := ha.exists_hasDerivAt_deriv (mul_pos hc ht)
    refine ⟨c * (d₂ * c), ((hd₂.comp t ((hasDerivAt_id t).const_mul c)).const_mul c).congr_deriv
      (by ring), ?_, ?_⟩
    · nlinarith
    · nlinarith

end AnalyticalTheorems

section Witnesses

/-- Standard power density `powerYoungDensity p t = p * |t| ^ (p - 2) * t` generating `|t| ^ p`
for `2 < p`. -/
def powerYoungDensity (p t : ℝ) : ℝ := p * |t| ^ (p - 2) * t

/-- Definitional unfolding of `PaperLib.MeasureTheory.powerYoungDensity`. -/
theorem powerYoungDensity_def (p : ℝ) :
    powerYoungDensity p = fun t ↦ p * |t| ^ (p - 2) * t := (rfl)

@[simp, grind =]
theorem powerYoungDensity_apply (p t : ℝ) :
    powerYoungDensity p t = p * |t| ^ (p - 2) * t := (rfl)

/-- Positive homogeneous witness: for `2 < p`, `powerYoungDensity p` satisfies
`HasLogDerivGrowthBounds` with exponents `(p, p)`. -/
theorem hasLogDerivGrowthBounds_powerYoungDensity {p : ℝ} (hp : 2 < p) :
    HasLogDerivGrowthBounds (powerYoungDensity p) (fun t ↦ p * (p - 1) * t ^ (p - 2)) p p := by
  have hp0 : 0 < p := lt_trans zero_lt_two hp
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  have heq : ∀ x ∈ Ioi (0 : ℝ), powerYoungDensity p x = p * x ^ (p - 1) := fun x hx ↦ by
    rw [powerYoungDensity_apply, abs_of_pos hx, mul_assoc, ← Real.rpow_add_one hx.ne']
    ring_nf
  have hda : ∀ t > 0, HasDerivAt (powerYoungDensity p) (p * (p - 1) * t ^ (p - 2)) t :=
    fun t ht ↦
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p |>.congr_deriv
        (by ring_nf)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) heq)
  refine ⟨hp, le_rfl, fun t ↦ by simp [abs_neg], ?_, fun t ht ↦ ?_, hda, ?_, ?_, ?_⟩
  · have hcont_abs : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le
    exact (continuous_const.mul hcont_abs).mul continuous_id
  · rw [heq t ht]
    exact mul_pos hp0 (Real.rpow_pos_of_pos ht _)
  · exact (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).const_mul (p * (p - 1))
  · intro t ht
    exact mul_pos (mul_pos hp0 hp1) (Real.rpow_pos_of_pos ht _)
  · intro t ht
    have hr : t * t ^ (p - 3) = t ^ (p - 2) := by
      conv_rhs => rw [show p - 2 = 1 + (p - 3) by ring]
      rw [Real.rpow_add ht, Real.rpow_one]
    have hmul : t * (p * (p - 1) * (p - 2) * t ^ (p - 3)) =
        (p - 2) * (p * (p - 1) * t ^ (p - 2)) := by
      rw [show t * (p * (p - 1) * (p - 2) * t ^ (p - 3)) =
        p * (p - 1) * (p - 2) * (t * t ^ (p - 3)) by ring, hr]; ring
    refine ⟨p * (p - 1) * (p - 2) * t ^ (p - 3), ?_, hmul.ge, hmul.le⟩
    convert (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl ht.ne')).const_mul
      (p * (p - 1)) using 1
    ring_nf

/-- Exact evaluation of `youngIntegral (powerYoungDensity p) t = |t| ^ p` for `2 < p`. -/
theorem youngIntegral_powerYoungDensity {p : ℝ} (hp : 2 < p) (t : ℝ) :
    youngIntegral (powerYoungDensity p) t = |t| ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_two hp
  rw [youngIntegral_def, intervalIntegral.integral_of_le (abs_nonneg t)]
  have hcongr : ∫ τ in Ioc (0 : ℝ) |t|, powerYoungDensity p τ =
      ∫ τ in Ioc (0 : ℝ) |t|, p * τ ^ (p - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
      rw [powerYoungDensity_apply, abs_of_pos hτ.1, mul_assoc, ← Real.rpow_add_one hτ.1.ne']
      ring_nf
  rw [hcongr, ← intervalIntegral.integral_of_le (abs_nonneg t),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp [Real.zero_rpow hp0.ne', sub_add_cancel, mul_div_cancel₀ _ hp0.ne']

/-- Unit normalization `youngIntegral (powerYoungDensity p) 1 = 1` for `2 < p`. -/
theorem youngIntegral_powerYoungDensity_one {p : ℝ} (hp : 2 < p) :
    youngIntegral (powerYoungDensity p) 1 = 1 := by
  simp [youngIntegral_powerYoungDensity hp]

/-- Non-homogeneous double-power density
`doublePowerYoungDensity p q t = (p * |t| ^ (p - 2) + q * |t| ^ (q - 2)) * t / 2`
generating `(|t| ^ p + |t| ^ q) / 2` for `2 < p ≤ q`. -/
def doublePowerYoungDensity (p q t : ℝ) : ℝ :=
  (p * |t| ^ (p - 2) + q * |t| ^ (q - 2)) * t / 2

/-- Definitional unfolding of `PaperLib.MeasureTheory.doublePowerYoungDensity`. -/
theorem doublePowerYoungDensity_def (p q : ℝ) :
    doublePowerYoungDensity p q = fun t ↦ (p * |t| ^ (p - 2) + q * |t| ^ (q - 2)) * t / 2 :=
  (rfl)

@[simp, grind =]
theorem doublePowerYoungDensity_apply (p q t : ℝ) :
    doublePowerYoungDensity p q t = (p * |t| ^ (p - 2) + q * |t| ^ (q - 2)) * t / 2 := (rfl)

/-- Positive non-homogeneous witness: for `2 < p ≤ q`, `doublePowerYoungDensity p q` satisfies
`HasLogDerivGrowthBounds` with exponents `(p, q)`. -/
theorem hasLogDerivGrowthBounds_doublePowerYoungDensity {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    HasLogDerivGrowthBounds (doublePowerYoungDensity p q)
      (fun t ↦ (p * (p - 1) * t ^ (p - 2) + q * (q - 1) * t ^ (q - 2)) / 2) p q := by
  have hq : 2 < q := lt_of_lt_of_le hp hpq
  have hp_bd := hasLogDerivGrowthBounds_powerYoungDensity hp
  have hq_bd := hasLogDerivGrowthBounds_powerYoungDensity hq
  have hsplit : doublePowerYoungDensity p q =
      fun t ↦ (powerYoungDensity p t + powerYoungDensity q t) / 2 := by
    ext t
    simp [doublePowerYoungDensity_apply, powerYoungDensity_apply]
    ring
  rw [hsplit]
  refine ⟨hp, hpq, fun t ↦ by simp only [hp_bd.neg, hq_bd.neg]; ring,
    (hp_bd.continuous.add hq_bd.continuous).div_const 2,
    fun t ht ↦ div_pos (add_pos (hp_bd.pos ht) (hq_bd.pos ht)) zero_lt_two,
    fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hp_bd.hasDerivAt ht).add (hq_bd.hasDerivAt ht)).div_const 2
  · exact (hp_bd.continuousOn_deriv.add hq_bd.continuousOn_deriv).div_const 2
  · exact div_pos (add_pos (hp_bd.deriv_pos ht) (hq_bd.deriv_pos ht)) zero_lt_two
  · obtain ⟨dp, hdp, hplo, hphi⟩ := hp_bd.exists_hasDerivAt_deriv ht
    obtain ⟨dq, hdq, hqlo, hqhi⟩ := hq_bd.exists_hasDerivAt_deriv ht
    refine ⟨(dp + dq) / 2, (hdp.add hdq).div_const 2, ?_, ?_⟩
    · have hqlo' : (p - 2) * (q * (q - 1) * t ^ (q - 2)) ≤ t * dq :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hpq 2)
          (hq_bd.deriv_pos ht).le).trans hqlo
      linarith
    · have hphi' : t * dp ≤ (q - 2) * (p * (p - 1) * t ^ (p - 2)) :=
        hphi.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hpq 2)
          (hp_bd.deriv_pos ht).le)
      linarith

/-- Exact evaluation `youngIntegral (doublePowerYoungDensity p q) t = (|t| ^ p + |t| ^ q) / 2`. -/
theorem youngIntegral_doublePowerYoungDensity {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) (t : ℝ) :
    youngIntegral (doublePowerYoungDensity p q) t = (|t| ^ p + |t| ^ q) / 2 := by
  have hq : 2 < q := lt_of_lt_of_le hp hpq
  have hp_bd := hasLogDerivGrowthBounds_powerYoungDensity hp
  have hq_bd := hasLogDerivGrowthBounds_powerYoungDensity hq
  rw [youngIntegral_def]
  have heq : doublePowerYoungDensity p q =
      fun τ ↦ (powerYoungDensity p τ + powerYoungDensity q τ) / 2 := by
    ext τ
    simp [doublePowerYoungDensity_apply, powerYoungDensity_apply]
    ring
  rw [heq]
  have hint_p := intervalIntegrable_Ici hp_bd.continuous.continuousOn le_rfl (abs_nonneg t)
  have hint_q := intervalIntegrable_Ici hq_bd.continuous.continuousOn le_rfl (abs_nonneg t)
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hint_p hint_q,
    ← youngIntegral_def, ← youngIntegral_def,
    youngIntegral_powerYoungDensity hp t, youngIntegral_powerYoungDensity hq t]

/-- Unit normalization `youngIntegral (doublePowerYoungDensity p q) 1 = 1` for `2 < p ≤ q`. -/
theorem youngIntegral_doublePowerYoungDensity_one {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    youngIntegral (doublePowerYoungDensity p q) 1 = 1 := by
  simp [youngIntegral_doublePowerYoungDensity hp hpq]

/-- Negative non-tautology witness: the linear density `id` with exponents `(2, 2)` fails
`HasLogDerivGrowthBounds` (`2 < p` is violated). -/
theorem not_hasLogDerivGrowthBounds_linear :
    ¬ HasLogDerivGrowthBounds id (fun _ ↦ 1) 2 2 := fun h ↦
  lt_irrefl (2 : ℝ) h.two_lt_p

end Witnesses

end PaperLib.MeasureTheory
