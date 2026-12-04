module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import PaperLib.NumericalAnalysis.Approximation.SplineProduct.CurrySchoenberg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness and Periodic Shifts of Bi-Infinite Cox–de Boor B-Splines

This module establishes global `C^(k - 1)` regularity, global derivative recursion, sharp order-`1`
derivative jumps at knots, and period-shift invariance for bi-infinite `ℤ`-indexed Cox–de Boor
B-splines `BSpline.zBasis` over strictly increasing knot sequences, under standard Lean axioms.

1. **Global continuity and `C^(k - 1)` smoothness**: on any strictly increasing knot sequence
   `t : ℤ → ℝ`, every knot has multiplicity at most `1`, yielding global continuity for `k ≥ 1`,
   global two-sided differentiability (`BSpline.hasDerivAt_zBasis_succ_of_strictMono` and
   `BSpline.deriv_zBasis_succ_of_strictMono` via Fundamental Theorem of Calculus gluing across the
   finite knot partition), and `ContDiff ℝ (k - 1 : ℕ) (zBasis t k i)`.
2. **Sharpness at order `1`**: at every knot `t i`, the left and right derivatives of
   `zBasis t 1 i` strictly disagree (`1 / (t i - t (i - 1)) ≠ -1 / (t (i + 1) - t i)`), so
   `zBasis t 1 i` is not differentiable at `t i` and not `C^1`.
3. **Period-shift invariance and periodic extensions**: whenever `∀ j : ℤ, t (j + m) = t j + T`,
   every `zBasis t k` and all its iterated derivatives satisfy exact shift invariance, and both
   general locally finite `zBasis` linear combinations
   (`BSpline.contDiff_periodicSum_of_strictMono`) and periodic spline extensions
   `BSpline.periodicSplineExtensionOfZBasis` inherit `ContDiff ℝ (k - 1 : ℕ)` smoothness and
   `T`-periodic derivatives of all orders.

## Main declarations

* `BSpline.knotMult_le_one_of_strictMono`, `BSpline.continuous_zBasis_of_strictMono`,
  `BSpline.continuous_zBasisDeriv_of_strictMono`, `BSpline.hasDerivAt_zBasis_succ_of_strictMono`,
  `BSpline.deriv_zBasis_succ_of_strictMono`, `BSpline.deriv_zBasis_succ_eq_of_strictMono`,
  `BSpline.contDiff_zBasis_of_strictMono`
* `BSpline.derivWithin_Iic_zBasis_one`, `BSpline.derivWithin_Ici_zBasis_one`,
  `BSpline.exists_deriv_zBasis_order_one_jump`, `BSpline.not_differentiableAt_zBasis_one`,
  `BSpline.not_contDiff_one_zBasis_one`
* `BSpline.zBasis_add_period`, `BSpline.zBasisDeriv_add_period`,
  `BSpline.iteratedDeriv_zBasis_add_period`, `BSpline.iteratedDeriv_add_period_of_periodic`,
  `BSpline.contDiff_periodicSum_of_strictMono`, `BSpline.periodicSplineExtensionOfZBasis`,
  `BSpline.periodicSplineExtensionOfZBasis_eq_sum_Icc`,
  `BSpline.periodicSplineExtensionOfZBasis_add_period`,
  `BSpline.contDiff_periodicSplineExtensionOfZBasis`,
  `BSpline.continuous_periodicSplineExtensionOfZBasis`,
  `BSpline.iteratedDeriv_periodicSplineExtensionOfZBasis_add_period`,
  `BSpline.contDiff_sum_periodicSplineExtensionOfZBasis`
-/

public section

open scoped Topology ContDiff

namespace BSpline

/-! ### 1. Global Continuity and `C^(k - 1)` Smoothness on Strictly Increasing Knots -/

/-- On a strictly increasing knot sequence, every point has multiplicity at most `1` on any
index window `Finset.Icc a b`. -/
theorem knotMult_le_one_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) (a b : ℤ) (τ : ℝ) :
    knotMult t a b τ ≤ 1 := by
  rw [knotMult_apply, Finset.card_le_one]
  intro i hi j hj
  exact ht.injective ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

/-- For `1 ≤ k` and a strictly increasing knot sequence `t : ℤ → ℝ`, every B-spline
`BSpline.zBasis t k i` is globally continuous on `ℝ`. -/
theorem continuous_zBasis_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) : Continuous (zBasis t k i) :=
  continuous_iff_continuousAt.mpr fun τ₀ ↦
    continuousAt_zBasis_of_knotMult_le ht.monotone k i τ₀
      ((knotMult_le_one_of_strictMono ht (i - 1) (i + (k : ℤ)) τ₀).trans hk)

/-- For `1 ≤ p` and a strictly increasing knot sequence `t : ℤ → ℝ`, the derivative expression
`BSpline.zBasisDeriv t p i` is globally continuous on `ℝ`. -/
theorem continuous_zBasisDeriv_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ} (hp : 1 ≤ p)
    (i : ℤ) : Continuous (zBasisDeriv t p i) := by
  rw [zBasisDeriv_def]
  exact ((continuous_const.mul (continuous_zBasis_of_strictMono ht hp i)).sub
    (continuous_const.mul (continuous_zBasis_of_strictMono ht hp (i + 1))))

private lemma zBasisDeriv_eq_zero_of_lt_left {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ)
    {x : ℝ} (hx : x < t (i - 1)) : zBasisDeriv t p i x = 0 := by
  have hx' : x < t ((i + 1) - 1) := by
    rw [show (i + 1 : ℤ) - 1 = i by omega]
    exact hx.trans_le (ht (by omega))
  rw [zBasisDeriv_apply, zBasis_eq_zero_of_lt_left ht p i hx,
    zBasis_eq_zero_of_lt_left ht p (i + 1) hx', mul_zero, mul_zero, sub_zero]

private lemma zBasisDeriv_eq_zero_of_right_lt {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (i : ℤ)
    {x : ℝ} (hx : t (i + (p : ℤ) + 1) < x) : zBasisDeriv t p i x = 0 := by
  have hx1 : t (i + (p : ℤ)) ≤ x := (ht (by omega : i + (p : ℤ) ≤ i + (p : ℤ) + 1)).trans hx.le
  have hx2 : t ((i + 1) + (p : ℤ)) ≤ x := by
    rw [show (i + 1) + (p : ℤ) = i + (p : ℤ) + 1 by omega]
    exact hx.le
  rw [zBasisDeriv_apply, zBasis_eq_zero_of_right_le ht p i hx1,
    zBasis_eq_zero_of_right_le ht p (i + 1) hx2, mul_zero, mul_zero, sub_zero]

private lemma integral_zBasisDeriv_eq_of_le_left {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ}
    (hp : 1 ≤ p) (i : ℤ) {u : ℝ} (hau : t (i - 1) - 1 ≤ u) (hut : u ≤ t (i - 1)) :
    ∫ s in (t (i - 1) - 1)..u, zBasisDeriv t p i s = zBasis t (p + 1) i u := by
  have hF0 : zBasis t (p + 1) i (t (i - 1) - 1) = 0 :=
    zBasis_eq_zero_of_lt_left ht.monotone (p + 1) i (by linarith)
  have hcont : ContinuousOn (zBasis t (p + 1) i) (Set.Icc (t (i - 1) - 1) u) :=
    (continuous_zBasis_of_strictMono ht (by omega) i).continuousOn
  have hderiv : ∀ y ∈ Set.Ioo (t (i - 1) - 1) u,
      HasDerivAt (zBasis t (p + 1) i) (zBasisDeriv t p i y) y := by
    intro y hy
    have hlt : y < t (i - 1) := hy.2.trans_le hut
    rw [zBasisDeriv_eq_zero_of_lt_left ht.monotone p i hlt]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz
    exact zBasis_eq_zero_of_lt_left ht.monotone (p + 1) i hz
  have hint : IntervalIntegrable (zBasisDeriv t p i) MeasureTheory.volume (t (i - 1) - 1) u :=
    (continuous_zBasisDeriv_of_strictMono ht hp i).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hau hcont hderiv hint, hF0, sub_zero]

private lemma integral_zBasisDeriv_eq_on_knot_prefix {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ}
    (hp : 1 ≤ p) (i : ℤ) : ∀ (n : ℕ) {u : ℝ},
    t (i - 1) - 1 ≤ u → u ≤ t (i - 1 + (n : ℤ)) →
    ∫ s in (t (i - 1) - 1)..u, zBasisDeriv t p i s = zBasis t (p + 1) i u
  | 0, u, hau, hu => by
    simp only [Int.ofNat_zero, add_zero] at hu
    exact integral_zBasisDeriv_eq_of_le_left ht hp i hau hu
  | n + 1, u, hau, hu => by
    by_cases hle : u ≤ t (i - 1 + (n : ℤ))
    · exact integral_zBasisDeriv_eq_on_knot_prefix ht hp i n hau hle
    · push Not at hle
      have hprev_le : t (i - 1) - 1 ≤ t (i - 1 + (n : ℤ)) :=
        (sub_lt_self _ zero_lt_one).le.trans (ht.monotone (by omega))
      have hprev := integral_zBasisDeriv_eq_on_knot_prefix ht hp i n hprev_le le_rfl
      have hcontF : ContinuousOn (zBasis t (p + 1) i) (Set.Icc (t (i - 1 + (n : ℤ))) u) :=
        (continuous_zBasis_of_strictMono ht (by omega) i).continuousOn
      have hderiv : ∀ y ∈ Set.Ioo (t (i - 1 + (n : ℤ))) u,
          HasDerivAt (zBasis t (p + 1) i) (zBasisDeriv t p i y) y := by
        intro y hy
        refine hasDerivAt_zBasis_succ ht.monotone p i (m := i - 1 + ((n + 1 : ℕ) : ℤ)) ?_
        refine ⟨?_, hy.2.trans_le hu⟩
        rw [show i - 1 + ((n + 1 : ℕ) : ℤ) - 1 = i - 1 + (n : ℤ) by omega]
        exact hy.1
      have hc : Continuous (zBasisDeriv t p i) := continuous_zBasisDeriv_of_strictMono ht hp i
      have hseg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle.le hcontF hderiv
        (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := MeasureTheory.volume) (t (i - 1) - 1) (t (i - 1 + (n : ℤ))))
        (hc.intervalIntegrable (μ := MeasureTheory.volume) (t (i - 1 + (n : ℤ))) u)
      linarith

private lemma integral_zBasisDeriv_eq_of_ge {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ} (hp : 1 ≤ p)
    (i : ℤ) {u : ℝ} (hau : t (i - 1) - 1 ≤ u) :
    ∫ s in (t (i - 1) - 1)..u, zBasisDeriv t p i s = zBasis t (p + 1) i u := by
  have htop : ∀ {v : ℝ}, t (i - 1) - 1 ≤ v → v ≤ t (i + (p : ℤ) + 1) →
      ∫ s in (t (i - 1) - 1)..v, zBasisDeriv t p i s = zBasis t (p + 1) i v := by
    intro v hav hv
    refine integral_zBasisDeriv_eq_on_knot_prefix ht hp i (p + 2) hav ?_
    rwa [show i - 1 + ((p + 2 : ℕ) : ℤ) = i + (p : ℤ) + 1 by omega]
  by_cases hle : u ≤ t (i + (p : ℤ) + 1)
  · exact htop hau hle
  · push Not at hle
    have haR : t (i - 1) - 1 ≤ t (i + (p : ℤ) + 1) :=
      (sub_lt_self _ zero_lt_one).le.trans (ht.monotone (by omega))
    have hR := htop haR le_rfl
    have hcontF : ContinuousOn (zBasis t (p + 1) i) (Set.Icc (t (i + (p : ℤ) + 1)) u) :=
      (continuous_zBasis_of_strictMono ht (by omega) i).continuousOn
    have hderiv : ∀ y ∈ Set.Ioo (t (i + (p : ℤ) + 1)) u,
        HasDerivAt (zBasis t (p + 1) i) (zBasisDeriv t p i y) y := by
      intro y hy
      rw [zBasisDeriv_eq_zero_of_right_lt ht.monotone p i hy.1]
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hy.1] with z hz
      exact zBasis_eq_zero_of_right_le ht.monotone (p + 1) i
        (by rw [show i + ((p + 1 : ℕ) : ℤ) = i + (p : ℤ) + 1 by omega]; exact hz.le)
    have hc : Continuous (zBasisDeriv t p i) := continuous_zBasisDeriv_of_strictMono ht hp i
    have hseg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle.le hcontF hderiv
      (hc.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (t (i - 1) - 1) (t (i + (p : ℤ) + 1)))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (t (i + (p : ℤ) + 1)) u)
    linarith

/-- **Global derivative recursion**: for `1 ≤ p` and a strictly increasing knot sequence
`t : ℤ → ℝ`, `BSpline.zBasis t (p + 1) i` is differentiable at every `x : ℝ` with derivative
`BSpline.zBasisDeriv t p i x`. -/
theorem hasDerivAt_zBasis_succ_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ}
    (hp : 1 ≤ p) (i : ℤ) (x : ℝ) :
    HasDerivAt (zBasis t (p + 1) i) (zBasisDeriv t p i x) x := by
  let a : ℝ := t (i - 1) - 1
  have ha_lt : a < t (i - 1) := sub_lt_self _ zero_lt_one
  by_cases hx : x ≤ a
  · have hlt : x < t (i - 1) := hx.trans_lt ha_lt
    rw [zBasisDeriv_eq_zero_of_lt_left ht.monotone p i hlt]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with z hz
    exact zBasis_eq_zero_of_lt_left ht.monotone (p + 1) i hz
  · push Not at hx
    have hc : Continuous (zBasisDeriv t p i) := continuous_zBasisDeriv_of_strictMono ht hp i
    have hint_der := intervalIntegral.integral_hasDerivAt_right (a := a)
      (hc.intervalIntegrable a x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
    refine hint_der.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu
    exact (integral_zBasisDeriv_eq_of_ge ht hp i (Set.mem_Ioi.mp hu).le).symm

/-- Global pointwise `deriv` formula for `BSpline.zBasis t (p + 1) i` on a strictly increasing
knot sequence when `1 ≤ p`. -/
theorem deriv_zBasis_succ_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ} (hp : 1 ≤ p)
    (i : ℤ) (x : ℝ) : deriv (zBasis t (p + 1) i) x = zBasisDeriv t p i x :=
  (hasDerivAt_zBasis_succ_of_strictMono ht hp i x).deriv

/-- Global function-level `deriv` equality for `BSpline.zBasis t (p + 1) i` on a strictly
increasing knot sequence when `1 ≤ p`. -/
theorem deriv_zBasis_succ_eq_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {p : ℕ} (hp : 1 ≤ p)
    (i : ℤ) : deriv (zBasis t (p + 1) i) = zBasisDeriv t p i :=
  funext (deriv_zBasis_succ_of_strictMono ht hp i)

private lemma contDiff_zBasis_succ_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) :
    ∀ (p : ℕ) (i : ℤ), ContDiff ℝ (p : ℕ) (zBasis t (p + 1) i)
  | 0, i => contDiff_zero.mpr (continuous_zBasis_of_strictMono ht le_rfl i)
  | p + 1, i => by
    rw [show (((p + 1 : ℕ) : ℕ∞ω)) = (p : ℕ∞ω) + 1 by simp, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_zBasis_succ_of_strictMono ht (by omega) i x).differentiableAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [deriv_zBasis_succ_eq_of_strictMono ht (by omega) i, zBasisDeriv_def]
    exact (contDiff_const.mul (contDiff_zBasis_succ_of_strictMono ht p i)).sub
      (contDiff_const.mul (contDiff_zBasis_succ_of_strictMono ht p (i + 1)))

/-- **Global `C^(k - 1)` smoothness**: for every `1 ≤ k` and strictly increasing knot sequence
`t : ℤ → ℝ`, the B-spline `BSpline.zBasis t k i` is `ContDiff ℝ (k - 1 : ℕ)` on `ℝ`. -/
theorem contDiff_zBasis_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) : ContDiff ℝ (k - 1 : ℕ) (zBasis t k i) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using contDiff_zBasis_succ_of_strictMono ht p i

/-! ### 2. Sharp Order-`1` Derivative Jump at Knots -/

private lemma zBasis_one_eq_left_slope {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (t (i - 1)) (t i)) :
    zBasis t 1 i x = (x - t (i - 1)) / (t i - t (i - 1)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hpos : 0 < t i - t (i - 1) := sub_pos.mpr (ht (by omega))
    have hpos' : 0 < t (i + 1) - t i := sub_pos.mpr (ht (by omega))
    rw [zBasis_succ, Int.ofNat_zero, add_zero]
    rw [zBasis_zero_of_not_mem_Ico (fun h ↦ lt_irrefl (t i) h.2),
      zBasis_zero_of_mem_Ico ⟨by rw [show i + 1 - 1 = i by omega], ht (by omega)⟩,
      mul_zero, zero_add, mul_one, div_self hpos.ne', div_self hpos'.ne']
  · rw [zBasis_succ, Int.ofNat_zero, add_zero, zBasis_zero_of_mem_Ico ⟨hx.1, hlt⟩,
      zBasis_zero_of_not_mem_Ico (fun h ↦ by
        rw [show i + 1 - 1 = i by omega] at h
        exact not_lt_of_ge h.1 hlt),
      mul_one, mul_zero, add_zero]

/-- At the peak knot `t i`, the order-`1` B-spline `BSpline.zBasis t 1 i` has left derivative
`1 / (t i - t (i - 1)) > 0`. -/
theorem derivWithin_Iic_zBasis_one {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) :
    derivWithin (zBasis t 1 i) (Set.Iic (t i)) (t i) = 1 / (t i - t (i - 1)) := by
  have hlt : t (i - 1) < t i := ht (by omega)
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ (x - t (i - 1)) / (t i - t (i - 1)))
      (1 / (t i - t (i - 1))) (Set.Iic (t i)) (t i) :=
    (((hasDerivAt_id (t i)).sub_const (t (i - 1))).div_const
      (t i - t (i - 1))).hasDerivWithinAt
  have hmem : Set.Icc (t (i - 1)) (t i) ∈ nhdsWithin (t i) (Set.Iic (t i)) := Icc_mem_nhdsLE hlt
  have hwithin : HasDerivWithinAt (zBasis t 1 i) (1 / (t i - t (i - 1)))
      (Set.Iic (t i)) (t i) := by
    refine hlin.congr_of_eventuallyEq ?_ (zBasis_one_eq_left_slope ht i ⟨hlt.le, le_rfl⟩)
    filter_upwards [hmem] with x hx
    exact zBasis_one_eq_left_slope ht i hx
  exact hwithin.derivWithin (uniqueDiffWithinAt_Iic (t i))

/-- At the peak knot `t i`, the order-`1` B-spline `BSpline.zBasis t 1 i` has right derivative
`-1 / (t (i + 1) - t i) < 0`. -/
theorem derivWithin_Ici_zBasis_one {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) :
    derivWithin (zBasis t 1 i) (Set.Ici (t i)) (t i) = -1 / (t (i + 1) - t i) := by
  have hr := hasDerivWithinAt_Ici_zBasis_succ ht.monotone 0 i (t i)
  rw [zBasisDeriv_apply, Int.ofNat_zero, add_zero, zero_add,
    zBasis_zero_of_not_mem_Ico (fun h ↦ lt_irrefl (t i) h.2),
    zBasis_zero_of_mem_Ico ⟨by simp, ht (by omega)⟩] at hr
  exact (hr.congr_deriv (by ring)).derivWithin (uniqueDiffWithinAt_Ici (t i))

/-- **Sharp order-`1` knot jump**: on any strictly increasing knot sequence, the left and right
derivatives of `BSpline.zBasis t 1 i` disagree at the knot `t i`. -/
theorem exists_deriv_zBasis_order_one_jump {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) :
    ∃ x : ℝ, derivWithin (zBasis t 1 i) (Set.Iic x) x ≠
      derivWithin (zBasis t 1 i) (Set.Ici x) x := by
  refine ⟨t i, ?_⟩
  rw [derivWithin_Iic_zBasis_one ht i, derivWithin_Ici_zBasis_one ht i]
  have hpos : 0 < 1 / (t i - t (i - 1)) := one_div_pos.mpr (sub_pos.mpr (ht (by omega)))
  have hneg : -1 / (t (i + 1) - t i) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (ht (by omega)))
  exact ne_of_gt (hneg.trans hpos)

/-- For any strictly increasing knot sequence, `BSpline.zBasis t 1 i` is not differentiable at
the knot `t i`. -/
theorem not_differentiableAt_zBasis_one {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) :
    ¬ DifferentiableAt ℝ (zBasis t 1 i) (t i) := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hL := (hd.hasDerivWithinAt (s := Set.Iic (t i))).derivWithin (uniqueDiffWithinAt_Iic (t i))
  have hR := (hd.hasDerivWithinAt (s := Set.Ici (t i))).derivWithin (uniqueDiffWithinAt_Ici (t i))
  have hpos : 0 < 1 / (t i - t (i - 1)) := one_div_pos.mpr (sub_pos.mpr (ht (by omega)))
  have hneg : -1 / (t (i + 1) - t i) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (ht (by omega)))
  rw [derivWithin_Iic_zBasis_one ht i] at hL
  rw [derivWithin_Ici_zBasis_one ht i] at hR
  linarith

/-- For any strictly increasing knot sequence, `BSpline.zBasis t 1 i` is not `C^1` on `ℝ`,
showing that `ContDiff ℝ (k - 1 : ℕ)` in `BSpline.contDiff_zBasis_of_strictMono` is sharp. -/
theorem not_contDiff_one_zBasis_one {t : ℤ → ℝ} (ht : StrictMono t) (i : ℤ) :
    ¬ ContDiff ℝ 1 (zBasis t 1 i) := fun h ↦
  not_differentiableAt_zBasis_one ht i ((h.differentiable one_ne_zero) (t i))

/-! ### 3. Period-Shift Invariance and Locally Finite Periodic Sums -/

/-- **Period-shift invariance**: if `t (j + m) = t j + T` for all `j : ℤ`, then
`BSpline.zBasis t k (i + m) (x + T) = BSpline.zBasis t k i x`. -/
theorem zBasis_add_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (k : ℕ) (i : ℤ) (x : ℝ) :
    zBasis t k (i + m) (x + T) = zBasis t k i x := by
  induction k generalizing i with
  | zero =>
    have h1 : t (i + m - 1) = t (i - 1) + T := by
      rw [show i + m - 1 = (i - 1) + m by omega, ht_shift]
    have h2 : t (i + m) = t i + T := ht_shift i
    simp [zBasis_zero, h1, h2]
  | succ p ih =>
    have h1 : t (i + m - 1) = t (i - 1) + T := by
      rw [show i + m - 1 = (i - 1) + m by omega, ht_shift]
    have h2 : t (i + m + (p : ℤ)) = t (i + (p : ℤ)) + T := by
      rw [show i + m + (p : ℤ) = (i + (p : ℤ)) + m by omega, ht_shift]
    have h3 : t (i + m + (p : ℤ) + 1) = t (i + (p : ℤ) + 1) + T := by
      rw [show i + m + (p : ℤ) + 1 = (i + (p : ℤ) + 1) + m by omega, ht_shift]
    have h4 : t (i + m) = t i + T := ht_shift i
    have ihR : zBasis t p (i + m + 1) (x + T) = zBasis t p (i + 1) x := by
      rw [show i + m + 1 = (i + 1) + m by omega]
      exact ih (i + 1)
    rw [zBasis_succ, zBasis_succ, ih i, ihR, h1, h2, h3, h4]
    simp only [add_sub_add_right_eq_sub]

/-- Period-shift invariance for `BSpline.zBasisDeriv`. -/
theorem zBasisDeriv_add_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (p : ℕ) (i : ℤ) (x : ℝ) :
    zBasisDeriv t p (i + m) (x + T) = zBasisDeriv t p i x := by
  have h1 : t (i + m - 1) = t (i - 1) + T := by
    rw [show i + m - 1 = (i - 1) + m by omega, ht_shift]
  have h2 : t (i + m + (p : ℤ)) = t (i + (p : ℤ)) + T := by
    rw [show i + m + (p : ℤ) = (i + (p : ℤ)) + m by omega, ht_shift]
  have h3 : t (i + m + (p : ℤ) + 1) = t (i + (p : ℤ) + 1) + T := by
    rw [show i + m + (p : ℤ) + 1 = (i + (p : ℤ) + 1) + m by omega, ht_shift]
  have h4 : t (i + m) = t i + T := ht_shift i
  have hR : zBasis t p (i + m + 1) (x + T) = zBasis t p (i + 1) x := by
    rw [show i + m + 1 = (i + 1) + m by omega]
    exact zBasis_add_period ht_shift p (i + 1) x
  rw [zBasisDeriv_apply, zBasisDeriv_apply, zBasis_add_period ht_shift p i x, hR, h1, h2, h3, h4]
  simp only [add_sub_add_right_eq_sub]

/-- **Period-shift invariance for iterated derivatives**: if `∀ j : ℤ, t (j + m) = t j + T`,
then `iteratedDeriv r (zBasis t k (i + m)) (x + T) = iteratedDeriv r (zBasis t k i) x`. -/
theorem iteratedDeriv_zBasis_add_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (r k : ℕ) (i : ℤ) (x : ℝ) :
    iteratedDeriv r (zBasis t k (i + m)) (x + T) = iteratedDeriv r (zBasis t k i) x := by
  have hfun : (fun y ↦ zBasis t k (i + m) (y + T)) = zBasis t k i :=
    funext (zBasis_add_period ht_shift k i)
  have hshift := congrFun (iteratedDeriv_comp_add_const r (zBasis t k (i + m)) T) x
  rw [← hshift, hfun]

/-- Any `T`-periodic function `f : ℝ → ℝ` has `T`-periodic iterated derivatives of all orders. -/
theorem iteratedDeriv_add_period_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hper : ∀ x : ℝ, f (x + T) = f x) (r : ℕ) (x : ℝ) :
    iteratedDeriv r f (x + T) = iteratedDeriv r f x := by
  have hfun : (fun y ↦ f (y + T)) = f := funext hper
  have hshift := congrFun (iteratedDeriv_comp_add_const r f T) x
  rw [← hshift, hfun]

/-- **Local finite `zBasis` sum regularity**: any function `f : ℝ → ℝ` that locally agrees on
a neighborhood of every point with a finite linear combination of `BSpline.zBasis t k` functions
(for `1 ≤ k`, `StrictMono t`) is `ContDiff ℝ (k - 1 : ℕ)` on `ℝ`. -/
theorem contDiff_periodicSum_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 1 ≤ k)
    {f : ℝ → ℝ}
    (hloc : ∀ x₀ : ℝ, ∃ s : Finset ℤ, ∃ c : ℤ → ℝ,
      f =ᶠ[𝓝 x₀] fun x ↦ ∑ j ∈ s, c j * zBasis t k j x) :
    ContDiff ℝ (k - 1 : ℕ) f := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨s, c, hfeq⟩ := hloc x₀
  have hs : ContDiff ℝ (k - 1 : ℕ) (fun x ↦ ∑ j ∈ s, c j * zBasis t k j x) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_zBasis_of_strictMono ht hk j)
  exact hs.contDiffAt.congr_of_eventuallyEq hfeq

/-- Periodized B-spline extension formed by summing the `m`-step period shifts
`BSpline.zBasis t k (i + q * m)` over all `q : ℤ`. -/
@[expose] noncomputable def periodicSplineExtensionOfZBasis (t : ℤ → ℝ) (k : ℕ) (m i : ℤ)
    (x : ℝ) : ℝ :=
  ∑' q : ℤ, zBasis t k (i + q * m) x

/-- Function-level unfolding of `BSpline.periodicSplineExtensionOfZBasis`. -/
theorem periodicSplineExtensionOfZBasis_def (t : ℤ → ℝ) (k : ℕ) (m i : ℤ) :
    periodicSplineExtensionOfZBasis t k m i = fun x ↦ ∑' q : ℤ, zBasis t k (i + q * m) x :=
  rfl

/-- Pointwise unfolding of `BSpline.periodicSplineExtensionOfZBasis`. -/
@[simp, grind =]
theorem periodicSplineExtensionOfZBasis_apply (t : ℤ → ℝ) (k : ℕ) (m i : ℤ) (x : ℝ) :
    periodicSplineExtensionOfZBasis t k m i x = ∑' q : ℤ, zBasis t k (i + q * m) x :=
  rfl

private lemma knot_add_nsmul_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) :
    ∀ (n : ℕ) (j : ℤ), t (j + (n : ℤ) * m) = t j + (n : ℝ) * T
  | 0, j => by simp
  | n + 1, j => by
    have hstep : j + ((n + 1 : ℕ) : ℤ) * m = (j + (n : ℤ) * m) + m := by push_cast; ring
    rw [hstep, ht_shift, knot_add_nsmul_period ht_shift n j]
    push_cast
    ring

/-- Multi-period knot shift identity `t (j + q * m) = t j + q * T` for all `q : ℤ`. -/
theorem knot_add_zsmul_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (j q : ℤ) :
    t (j + q * m) = t j + (q : ℝ) * T := by
  cases q with
  | ofNat n => simpa using knot_add_nsmul_period ht_shift n j
  | negSucc n =>
    have hpos := knot_add_nsmul_period ht_shift (n + 1) (j + Int.negSucc n * m)
    have hcancel : j + Int.negSucc n * m + ((n + 1 : ℕ) : ℤ) * m = j := by
      simp only [Int.negSucc_eq]
      push_cast
      ring
    rw [hcancel] at hpos
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp [Int.negSucc_eq]
    rw [hcast]
    linarith

/-- Any strictly increasing knot sequence with positive integer period index `m > 0` has
strictly positive period `T > 0`. -/
theorem period_pos_of_strictMono {t : ℤ → ℝ} (ht : StrictMono t) {m : ℤ} (hm : 0 < m) {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) : 0 < T := by
  have hlt : t 0 < t (0 + m) := ht (by omega)
  rw [ht_shift 0] at hlt
  linarith

/-- On any compact interval `Set.Icc a b`, `BSpline.periodicSplineExtensionOfZBasis` reduces
to a finite sum over `Finset.Icc q₁ q₂`. -/
theorem periodicSplineExtensionOfZBasis_eq_sum_Icc {t : ℤ → ℝ} (ht : StrictMono t) {m : ℤ}
    (hm : 0 < m) {T : ℝ} (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (k : ℕ) (i : ℤ)
    (a b : ℝ) :
    ∃ q₁ q₂ : ℤ, ∀ x ∈ Set.Icc a b,
      periodicSplineExtensionOfZBasis t k m i x =
        ∑ q ∈ Finset.Icc q₁ q₂, zBasis t k (i + q * m) x := by
  have hT : 0 < T := period_pos_of_strictMono ht hm ht_shift
  let q₁ : ℤ := ⌊(a - t (i + (k : ℤ))) / T⌋
  let q₂ : ℤ := ⌈(b - t (i - 1)) / T⌉
  refine ⟨q₁, q₂, fun x hx ↦ ?_⟩
  rw [periodicSplineExtensionOfZBasis_apply]
  refine tsum_eq_sum fun q hq ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
  rcases hq with hlt | hgt
  · have hq_lt : (q : ℝ) < (a - t (i + (k : ℤ))) / T :=
      (Int.cast_lt.mpr hlt).trans_le (Int.floor_le _)
    have hR : t (i + q * m + (k : ℤ)) < a := by
      rw [show i + q * m + (k : ℤ) = (i + (k : ℤ)) + q * m by ring,
        knot_add_zsmul_period ht_shift]
      linarith [(lt_div_iff₀ hT).mp hq_lt]
    exact zBasis_eq_zero_of_right_le ht.monotone k (i + q * m) (hR.le.trans hx.1)
  · have hq_gt : (b - t (i - 1)) / T < (q : ℝ) :=
      (Int.le_ceil _).trans_lt (Int.cast_lt.mpr hgt)
    have hL : b < t (i + q * m - 1) := by
      rw [show i + q * m - 1 = (i - 1) + q * m by ring, knot_add_zsmul_period ht_shift]
      linarith [(div_lt_iff₀ hT).mp hq_gt]
    exact zBasis_eq_zero_of_lt_left ht.monotone k (i + q * m) (hx.2.trans_lt hL)

/-- Exact `T`-periodicity of `BSpline.periodicSplineExtensionOfZBasis`. -/
theorem periodicSplineExtensionOfZBasis_add_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (k : ℕ) (i : ℤ) (x : ℝ) :
    periodicSplineExtensionOfZBasis t k m i (x + T) =
      periodicSplineExtensionOfZBasis t k m i x := by
  rw [periodicSplineExtensionOfZBasis_apply, periodicSplineExtensionOfZBasis_apply]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun q ↦ zBasis t k (i + q * m) (x + T))]
  congr 1
  ext q
  dsimp only [Equiv.coe_addRight]
  rw [show i + (q + 1) * m = (i + q * m) + m by ring]
  exact zBasis_add_period ht_shift k (i + q * m) x

/-- **Global `C^(k - 1)` smoothness of periodic B-spline extensions**: for `1 ≤ k` and a
strictly increasing `T`-periodic knot sequence, `BSpline.periodicSplineExtensionOfZBasis t k m i`
is `ContDiff ℝ (k - 1 : ℕ)` on `ℝ`. -/
theorem contDiff_periodicSplineExtensionOfZBasis {t : ℤ → ℝ} (ht : StrictMono t) {m : ℤ}
    (hm : 0 < m) {T : ℝ} (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    ContDiff ℝ (k - 1 : ℕ) (periodicSplineExtensionOfZBasis t k m i) := by
  refine contDiff_periodicSum_of_strictMono ht hk fun x₀ ↦ ?_
  obtain ⟨q₁, q₂, hsum⟩ :=
    periodicSplineExtensionOfZBasis_eq_sum_Icc ht hm ht_shift k i (x₀ - 1) (x₀ + 1)
  refine ⟨(Finset.Icc q₁ q₂).image (fun q ↦ i + q * m), fun _ ↦ 1, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt x₀) (lt_add_one x₀)] with x hx
  rw [hsum x hx, Finset.sum_image]
  · simp only [one_mul]
  · intro a _ b _ hab
    have hmul : (a - b) * m = 0 := by linear_combination hab
    rcases mul_eq_zero.mp hmul with h | h <;> omega

/-- Global continuity of `BSpline.periodicSplineExtensionOfZBasis` for `1 ≤ k`. -/
theorem continuous_periodicSplineExtensionOfZBasis {t : ℤ → ℝ} (ht : StrictMono t) {m : ℤ}
    (hm : 0 < m) {T : ℝ} (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    Continuous (periodicSplineExtensionOfZBasis t k m i) :=
  (contDiff_periodicSplineExtensionOfZBasis ht hm ht_shift hk i).continuous

/-- All iterated derivatives of `BSpline.periodicSplineExtensionOfZBasis` are `T`-periodic. -/
theorem iteratedDeriv_periodicSplineExtensionOfZBasis_add_period {t : ℤ → ℝ} {m : ℤ} {T : ℝ}
    (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) (r k : ℕ) (i : ℤ) (x : ℝ) :
    iteratedDeriv r (periodicSplineExtensionOfZBasis t k m i) (x + T) =
      iteratedDeriv r (periodicSplineExtensionOfZBasis t k m i) x :=
  iteratedDeriv_add_period_of_periodic
    (periodicSplineExtensionOfZBasis_add_period ht_shift k i) r x

/-- Every finite linear combination of `BSpline.periodicSplineExtensionOfZBasis` splines is
`ContDiff ℝ (k - 1 : ℕ)` on `ℝ` for `1 ≤ k`. -/
theorem contDiff_sum_periodicSplineExtensionOfZBasis {t : ℤ → ℝ} (ht : StrictMono t) {m : ℤ}
    (hm : 0 < m) {T : ℝ} (ht_shift : ∀ j : ℤ, t (j + m) = t j + T) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) (idx : ι → ℤ) :
    ContDiff ℝ (k - 1 : ℕ)
      (fun x ↦ ∑ a ∈ S, c a * periodicSplineExtensionOfZBasis t k m (idx a) x) :=
  ContDiff.sum fun a _ ↦
    contDiff_const.mul (contDiff_periodicSplineExtensionOfZBasis ht hm ht_shift hk (idx a))

end BSpline
