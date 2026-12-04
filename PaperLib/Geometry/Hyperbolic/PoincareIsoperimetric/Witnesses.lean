module

public import PaperLib.Geometry.Hyperbolic.PoincareIsoperimetric.Inequality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sharpness and Non-Vacuity Witnesses for the Poincaré Isoperimetric Inequality

1. **Exact equality on the unit disc**: concentric circles `circleMap 0 r` ($0 < r < 1$) on
   `[0, 2 * Real.pi]` attain exact equality $4 \pi A + \kappa A^2 = L^2$ for every $\kappa > 0$
   (`Complex.poincare_isoperimetric_disc_circle_eq`).
2. **Strict inequality on the upper half-plane**: the piecewise linear closed rectangle
   with vertices $i, 1/4 + i, 1/4 + 2i, 2i$ in $\mathbb{H}$ satisfies the strict inequality
   $4 \pi A + \kappa A^2 < L^2$ for every $\kappa > 0$
   (`UpperHalfPlane.poincare_isoperimetric_rectangle_strict`).

## Main declarations

* `Complex.poincare_isoperimetric_disc_circle_eq`
* `UpperHalfPlane.poincare_isoperimetric_rectangle_strict`

## Formalization notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped NNReal ENNReal

/-! ### Exact equality witness on the Poincaré unit disc -/

/-- **Exact equality witness on the Poincaré unit disc**: for every `κ > 0` and `0 < r < 1`,
the circle `circleMap 0 r` on `[0, 2 * π]` is a simple closed AC curve in `Metric.ball 0 1`
attaining exact isoperimetric equality `4 * π * A + κ * A ^ 2 = L ^ 2`. -/
theorem Complex.poincare_isoperimetric_disc_circle_eq {κ r : ℝ} (hκ : 0 < κ) (hr₀ : 0 < r)
    (hr₁ : r < 1) :
    let γ := circleMap (0 : ℂ) r
    let a : ℝ := 0
    let b : ℝ := 2 * Real.pi
    let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
    let A := (Complex.poincareAreaMeasure κ D).toReal
    let L := Complex.poincareLength κ γ a b
    a < b ∧ AbsolutelyContinuousOnInterval γ a b ∧ γ a = γ b ∧ InjOn γ (Set.Ico a b) ∧
      (∀ t ∈ uIcc a b, γ t ∈ Metric.ball (0 : ℂ) 1) ∧
      4 * Real.pi * A + κ * A ^ 2 = L ^ 2 := by
  intro γ a b D A L
  have hab : a < b := Real.two_pi_pos
  have hγ : AbsolutelyContinuousOnInterval γ a b :=
    TauCeti.absolutelyContinuousOnInterval_circleMap 0 r a b
  have hclosed : γ a = γ b := by
    simpa [γ, a, b, zero_add] using (periodic_circleMap 0 r 0).symm
  have hinj : InjOn γ (Set.Ico a b) :=
    injOn_circleMap_of_abs_sub_le' hr₀.ne' (by simp [a, b])
  have hball : ∀ t ∈ uIcc a b, γ t ∈ Metric.ball (0 : ℂ) 1 := by
    intro t _
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr₀]
    exact hr₁
  refine ⟨hab, hγ, hclosed, hinj, hball, ?_⟩
  have him : γ '' uIcc a b = Metric.sphere (0 : ℂ) r := by
    rw [uIcc_of_le hab.le]
    ext z
    constructor
    · rintro ⟨t, _, rfl⟩
      simp [γ, norm_circleMap_zero, abs_of_pos hr₀]
    · intro hz
      have hmem : z ∈ range (circleMap (0 : ℂ) r) := by
        rw [range_circleMap 0 r, abs_of_pos hr₀]
        exact hz
      rcases hmem with ⟨t, rfl⟩
      have hper : Function.Periodic (circleMap (0 : ℂ) r) (2 * Real.pi) :=
        periodic_circleMap 0 r
      obtain ⟨s, hs, hseq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨s, Ico_subset_Icc_self hs, hseq.symm⟩
  have hD_eq : D = Metric.ball (0 : ℂ) r := by
    dsimp only [D]
    rw [him, TauCeti.filledHull_sphere 0 hr₀.le]
    ext z
    simp only [mem_sdiff, mem_closedBall, mem_sphere, mem_ball]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩
  have hA_eq : A = 4 * Real.pi * r ^ 2 / (κ * (1 - r ^ 2)) := by
    dsimp only [A]
    rw [hD_eq, Complex.poincareAreaMeasure_ball_zero hκ hr₀.le hr₁, ENNReal.toReal_ofReal]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (sq_nonneg _))
      (mul_nonneg hκ.le (by nlinarith))
  have hL_eq : L = 4 * Real.pi * r / (Real.sqrt κ * (1 - r ^ 2)) := by
    have hder : ∀ t ∈ Ioo a b, HasDerivAt γ (circleMap 0 r t * Complex.I) t :=
      fun t _ ↦ hasDerivAt_circleMap 0 r t
    dsimp only [L]
    rw [Complex.poincareLength_eq_integral κ hab.le hder]
    have hcongr : EqOn (fun t : ℝ ↦ 2 / (Real.sqrt κ * (1 - ‖γ t‖ ^ 2)) *
        ‖circleMap 0 r t * Complex.I‖)
        (fun _ : ℝ ↦ 2 * r / (Real.sqrt κ * (1 - r ^ 2))) (uIcc a b) := by
      intro t _
      dsimp only
      rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hr₀]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a, b]
    ring
  rw [hA_eq, hL_eq]
  simp only [div_pow, mul_pow, Real.sq_sqrt hκ.le]
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hκ.ne', h1r]
  ring

/-! ### Strict inequality witness on the Poincaré upper half-plane -/

private noncomputable def rectPath (t : ℝ) : ℂ :=
  if t ≤ 1 then ((t / 4 : ℝ) : ℂ) + Complex.I
  else if t ≤ 2 then (1 / 4 : ℂ) + ((t : ℝ) : ℂ) * Complex.I
  else if t ≤ 3 then (((3 - t) / 4 : ℝ) : ℂ) + 2 * Complex.I
  else ((5 - t : ℝ) : ℂ) * Complex.I

private lemma rectPath_on_seg0 {t : ℝ} (ht : t ≤ 1) :
    rectPath t = ((t / 4 : ℝ) : ℂ) + Complex.I := by
  simp [rectPath, ht]

private lemma rectPath_on_seg1 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    rectPath t = (1 / 4 : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · simp [rectPath]
  · simp [rectPath, not_le.mpr hlt, ht2]

private lemma rectPath_on_seg2 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    rectPath t = (((3 - t) / 4 : ℝ) : ℂ) + 2 * Complex.I := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · simp [rectPath]
    norm_num
  · have hlt1 : 1 < t := by linarith
    simp [rectPath, not_le.mpr hlt1, not_le.mpr hlt, ht3]

private lemma rectPath_on_seg3 {t : ℝ} (ht3 : 3 ≤ t) :
    rectPath t = ((5 - t : ℝ) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le ht3 with rfl | hlt
  · simp [rectPath]
    norm_num
  · have hlt1 : 1 < t := by linarith
    have hlt2 : 2 < t := by linarith
    simp [rectPath, not_le.mpr hlt1, not_le.mpr hlt2, not_le.mpr hlt]

private lemma rectPath_ac : AbsolutelyContinuousOnInterval rectPath 0 4 := by
  have h01 : AbsolutelyContinuousOnInterval rectPath 0 1 := by
    refine (TauCeti.absolutelyContinuousOnInterval_add_smul Complex.I ((1 / 4 : ℝ) : ℂ) 0 1).congr
      fun t ht ↦ ?_
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [rectPath_on_seg0 ht.2, Complex.real_smul]
    push_cast
    ring
  have h12 : AbsolutelyContinuousOnInterval rectPath 1 2 := by
    refine (TauCeti.absolutelyContinuousOnInterval_add_smul (1 / 4 : ℂ) Complex.I 1 2).congr
      fun t ht ↦ ?_
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [rectPath_on_seg1 ht.1 ht.2, Complex.real_smul]
  have h23 : AbsolutelyContinuousOnInterval rectPath 2 3 := by
    refine (TauCeti.absolutelyContinuousOnInterval_add_smul
        ((3 / 4 : ℂ) + 2 * Complex.I) ((-1 / 4 : ℝ) : ℂ) 2 3).congr fun t ht ↦ ?_
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [rectPath_on_seg2 ht.1 ht.2, Complex.real_smul]
    push_cast
    ring
  have h34 : AbsolutelyContinuousOnInterval rectPath 3 4 := by
    refine (TauCeti.absolutelyContinuousOnInterval_add_smul
        (5 * Complex.I) (-Complex.I) 3 4).congr fun t ht ↦ ?_
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [rectPath_on_seg3 ht.1, Complex.real_smul]
    push_cast
    ring
  exact ((h01.trans h12).trans h23).trans h34

private lemma rectPath_re_seg0 {t : ℝ} (ht : t ≤ 1) : (rectPath t).re = t / 4 := by
  rw [rectPath_on_seg0 ht]; simp

private lemma rectPath_im_seg0 {t : ℝ} (ht : t ≤ 1) : (rectPath t).im = 1 := by
  rw [rectPath_on_seg0 ht]; simp

private lemma rectPath_re_seg1 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (rectPath t).re = 1 / 4 := by
  rw [rectPath_on_seg1 ht1 ht2]; simp

private lemma rectPath_im_seg1 {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (rectPath t).im = t := by
  rw [rectPath_on_seg1 ht1 ht2]; simp

private lemma rectPath_re_seg2 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    (rectPath t).re = (3 - t) / 4 := by
  rw [rectPath_on_seg2 ht2 ht3]; simp

private lemma rectPath_im_seg2 {t : ℝ} (ht2 : 2 ≤ t) (ht3 : t ≤ 3) :
    (rectPath t).im = 2 := by
  rw [rectPath_on_seg2 ht2 ht3]; simp

private lemma rectPath_re_seg3 {t : ℝ} (ht3 : 3 ≤ t) : (rectPath t).re = 0 := by
  rw [rectPath_on_seg3 ht3]; simp

private lemma rectPath_im_seg3 {t : ℝ} (ht3 : 3 ≤ t) : (rectPath t).im = 5 - t := by
  rw [rectPath_on_seg3 ht3]; simp

private lemma rectPath_injOn : InjOn rectPath (Set.Ico 0 4) := by
  intro x hx y hy hxy
  have hre : (rectPath x).re = (rectPath y).re := congrArg Complex.re hxy
  have him : (rectPath x).im = (rectPath y).im := congrArg Complex.im hxy
  rcases le_or_gt x 1 with hx1 | hx1 <;> rcases le_or_gt y 1 with hy1 | hy1
  · rw [rectPath_re_seg0 hx1, rectPath_re_seg0 hy1] at hre
    linarith
  · exfalso
    rw [rectPath_re_seg0 hx1] at hre
    rw [rectPath_im_seg0 hx1] at him
    rcases le_or_gt y 2 with hy2 | hy2
    · rw [rectPath_im_seg1 hy1.le hy2] at him; linarith
    · rcases le_or_gt y 3 with hy3 | hy3
      · rw [rectPath_im_seg2 hy2.le hy3] at him; linarith
      · rw [rectPath_re_seg3 hy3.le] at hre
        rw [rectPath_im_seg3 hy3.le] at him
        linarith [hy.2]
  · exfalso
    rw [rectPath_re_seg0 hy1] at hre
    rw [rectPath_im_seg0 hy1] at him
    rcases le_or_gt x 2 with hx2 | hx2
    · rw [rectPath_im_seg1 hx1.le hx2] at him; linarith
    · rcases le_or_gt x 3 with hx3 | hx3
      · rw [rectPath_im_seg2 hx2.le hx3] at him; linarith
      · rw [rectPath_re_seg3 hx3.le] at hre
        rw [rectPath_im_seg3 hx3.le] at him
        linarith [hx.2]
  · rcases le_or_gt x 2 with hx2 | hx2 <;> rcases le_or_gt y 2 with hy2 | hy2
    · rw [rectPath_im_seg1 hx1.le hx2, rectPath_im_seg1 hy1.le hy2] at him
      exact him
    · exfalso
      rw [rectPath_re_seg1 hx1.le hx2] at hre
      rw [rectPath_im_seg1 hx1.le hx2] at him
      rcases le_or_gt y 3 with hy3 | hy3
      · rw [rectPath_re_seg2 hy2.le hy3] at hre
        rw [rectPath_im_seg2 hy2.le hy3] at him
        linarith
      · rw [rectPath_re_seg3 hy3.le] at hre
        linarith
    · exfalso
      rw [rectPath_re_seg1 hy1.le hy2] at hre
      rw [rectPath_im_seg1 hy1.le hy2] at him
      rcases le_or_gt x 3 with hx3 | hx3
      · rw [rectPath_re_seg2 hx2.le hx3] at hre
        rw [rectPath_im_seg2 hx2.le hx3] at him
        linarith
      · rw [rectPath_re_seg3 hx3.le] at hre
        linarith
    · rcases le_or_gt x 3 with hx3 | hx3 <;> rcases le_or_gt y 3 with hy3 | hy3
      · rw [rectPath_re_seg2 hx2.le hx3, rectPath_re_seg2 hy2.le hy3] at hre
        linarith
      · exfalso
        rw [rectPath_im_seg2 hx2.le hx3, rectPath_im_seg3 hy3.le] at him
        linarith
      · exfalso
        rw [rectPath_im_seg3 hx3.le, rectPath_im_seg2 hy2.le hy3] at him
        linarith
      · rw [rectPath_im_seg3 hx3.le, rectPath_im_seg3 hy3.le] at him
        linarith

/-- **Strict inequality witness on the upper half-plane**: for every `κ > 0`, the piecewise
linear closed rectangle with vertices `i`, `1/4 + i`, `1/4 + 2i`, `2i` is a simple closed AC
curve in `UpperHalfPlane.upperHalfPlaneSet` satisfying the strict inequality
`4 * π * A + κ * A ^ 2 < L ^ 2`. -/
theorem UpperHalfPlane.poincare_isoperimetric_rectangle_strict {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : ℝ → ℂ, ∃ a b : ℝ, a < b ∧ AbsolutelyContinuousOnInterval γ a b ∧ γ a = γ b ∧
      InjOn γ (Set.Ico a b) ∧ (∀ t ∈ uIcc a b, γ t ∈ UpperHalfPlane.upperHalfPlaneSet) ∧
      let D := TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
      let A := (UpperHalfPlane.poincareAreaMeasure κ D).toReal
      let L := UpperHalfPlane.poincareLength κ γ a b
      4 * Real.pi * A + κ * A ^ 2 < L ^ 2 := by
  refine ⟨rectPath, 0, 4, by norm_num, rectPath_ac, ?_, rectPath_injOn, ?_, ?_⟩
  · rw [rectPath_on_seg0 (by norm_num), rectPath_on_seg3 (by norm_num)]
    norm_num
  · intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    change 0 < (rectPath t).im
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [rectPath_im_seg0 ht1]; norm_num
    · rcases le_or_gt t 2 with ht2 | ht2
      · rw [rectPath_im_seg1 ht1.le ht2]; linarith
      · rcases le_or_gt t 3 with ht3 | ht3
        · rw [rectPath_im_seg2 ht2.le ht3]; norm_num
        · rw [rectPath_im_seg3 ht3.le]; linarith [ht.2]
  · intro D A L
    set C := rectPath '' uIcc 0 4
    set R_open : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 / 4 ∧ 1 < z.im ∧ z.im < 2}
    set R_closed : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ 1 ≤ z.im ∧ z.im ≤ 2}
    have hC_sub_R : C ⊆ R_closed := by
      rintro z ⟨t, ht, rfl⟩
      rw [uIcc_of_le (by norm_num)] at ht
      rcases le_or_gt t 1 with ht1 | ht1
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [rectPath_re_seg0 ht1, rectPath_im_seg0 ht1] <;> linarith [ht.1]
      · rcases le_or_gt t 2 with ht2 | ht2
        · refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp only [rectPath_re_seg1 ht1.le ht2, rectPath_im_seg1 ht1.le ht2] <;> linarith
        · rcases le_or_gt t 3 with ht3 | ht3
          · refine ⟨?_, ?_, ?_, ?_⟩ <;>
              simp only [rectPath_re_seg2 ht2.le ht3, rectPath_im_seg2 ht2.le ht3] <;> linarith
          · refine ⟨?_, ?_, ?_, ?_⟩ <;>
              simp only [rectPath_re_seg3 ht3.le, rectPath_im_seg3 ht3.le] <;> linarith [ht.2]
    have hR_closed_eq : R_closed =
        ({z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.re ≤ 1 / 4}) ∩
          ({z : ℂ | 1 ≤ z.im} ∩ {z : ℂ | z.im ≤ 2}) := by
      ext z
      simp only [R_closed, mem_inter_iff, mem_ofPred_eq]
      tauto
    have hR_closed_closed : IsClosed R_closed := by
      rw [hR_closed_eq]
      exact ((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const)).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const))
    have hR_closed_convex : Convex ℝ R_closed := by
      rw [hR_closed_eq]
      exact ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le (1 / 4))).inter
        ((convex_halfSpace_im_ge 1).inter (convex_halfSpace_im_le 2))
    have hCne : C.Nonempty := ⟨rectPath 0, mem_image_of_mem rectPath left_mem_uIcc⟩
    have hfilled_sub : TauCeti.filledHull C ⊆ R_closed :=
      (TauCeti.filledHull_subset_closedConvexHull hCne).trans
        (closedConvexHull_min hC_sub_R hR_closed_convex hR_closed_closed)
    have hR_open_eq : R_open =
        ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1 / 4}) ∩
          ({z : ℂ | 1 < z.im} ∩ {z : ℂ | z.im < 2}) := by
      ext z
      simp only [R_open, mem_inter_iff, mem_ofPred_eq]
      tauto
    have hR_open_open : IsOpen R_open := by
      rw [hR_open_eq]
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hC_disj : Disjoint C R_open := by
      rw [disjoint_left]
      rintro z ⟨t, ht, rfl⟩ hz
      rw [uIcc_of_le (by norm_num)] at ht
      rcases le_or_gt t 1 with ht1 | ht1
      · have := hz.2.2.1; rw [rectPath_im_seg0 ht1] at this; linarith
      · rcases le_or_gt t 2 with ht2 | ht2
        · have := hz.2.1; rw [rectPath_re_seg1 ht1.le ht2] at this; linarith
        · rcases le_or_gt t 3 with ht3 | ht3
          · have := hz.2.2.2; rw [rectPath_im_seg2 ht2.le ht3] at this; linarith
          · have := hz.1; rw [rectPath_re_seg3 ht3.le] at this; linarith
    have hR_diff_sub : R_closed \ R_open ⊆ C := by
      rintro z ⟨hz_cl, hz_nopen⟩
      change z ∈ rectPath '' uIcc 0 4
      rw [uIcc_of_le (by norm_num)]
      by_cases hre0 : z.re = 0
      · refine ⟨5 - z.im, ⟨by linarith [hz_cl.2.2.2], by linarith [hz_cl.2.2.1]⟩, ?_⟩
        rw [rectPath_on_seg3 (by linarith [hz_cl.2.2.2])]
        apply Complex.ext <;> simp [hre0]
      · by_cases hre1 : z.re = 1 / 4
        · refine ⟨z.im, ⟨by linarith [hz_cl.2.2.1], by linarith [hz_cl.2.2.2]⟩, ?_⟩
          rw [rectPath_on_seg1 hz_cl.2.2.1 hz_cl.2.2.2]
          apply Complex.ext <;> simp [hre1]
        · by_cases him1 : z.im = 1
          · refine ⟨4 * z.re, ⟨by linarith [hz_cl.1], by linarith [hz_cl.2.1]⟩, ?_⟩
            rw [rectPath_on_seg0 (by linarith [hz_cl.2.1])]
            apply Complex.ext <;> simp [him1]
          · have him2 : z.im = 2 := by
              by_contra him2
              exact hz_nopen ⟨lt_of_le_of_ne hz_cl.1 (Ne.symm hre0),
                lt_of_le_of_ne hz_cl.2.1 hre1,
                lt_of_le_of_ne hz_cl.2.2.1 (Ne.symm him1),
                lt_of_le_of_ne hz_cl.2.2.2 him2⟩
            refine ⟨3 - 4 * z.re, ⟨by linarith [hz_cl.2.1], by linarith [hz_cl.1]⟩, ?_⟩
            rw [rectPath_on_seg2 (by linarith [hz_cl.2.1]) (by linarith [hz_cl.1])]
            apply Complex.ext <;> simp [him2]
    have hR_bdd : Bornology.IsBounded R_open := by
      refine isBounded_iff_forall_norm_le.mpr ⟨3, fun z hz ↦ ?_⟩
      have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
      exact le_of_sq_le_sq hsq (by norm_num)
    have hfr_sub : frontier R_open ⊆ C := by
      intro z hz
      have hR_sub_cl : R_open ⊆ R_closed := fun w hw ↦
        ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
      have hcl : z ∈ R_closed := closure_minimal hR_sub_cl hR_closed_closed hz.1
      have hno : z ∉ R_open := by simpa [hR_open_open.interior_eq] using hz.2
      exact hR_diff_sub ⟨hcl, hno⟩
    have hR_sub_filled : R_open ⊆ TauCeti.filledHull C :=
      TauCeti.subset_filledHull_of_frontier_subset hR_bdd hfr_sub
    have hD_eq : D = R_open := by
      ext z
      refine ⟨fun ⟨hz_f, hz_nC⟩ ↦ ?_, fun hz_o ↦ ⟨hR_sub_filled hz_o,
        Set.disjoint_right.mp hC_disj hz_o⟩⟩
      have hz_cl := hfilled_sub hz_f
      by_contra hz_no
      exact hz_nC (hR_diff_sub ⟨hz_cl, hz_no⟩)
    have hA_eq : A = 1 / (8 * κ) := by
      dsimp only [A]
      rw [hD_eq, UpperHalfPlane.poincareAreaMeasure_apply κ hR_open_open.measurableSet]
      have hR_uhp : R_open ∩ UpperHalfPlane.upperHalfPlaneSet = R_open :=
        inter_eq_left.mpr fun z hz ↦ show 0 < z.im by linarith [hz.2.2.1]
      rw [hR_uhp]
      have hpre : R_open = Complex.measurableEquivRealProd ⁻¹'
          (Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 : ℝ) 2) := by
        ext z
        simp only [R_open, mem_preimage, mem_prod, mem_Ioo, mem_ofPred_eq,
          Complex.measurableEquivRealProd_apply]
        tauto
      have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
        Complex.volume_preserving_equiv_real_prod
      rw [hpre]
      have hl : (∫⁻ z in Complex.measurableEquivRealProd ⁻¹'
            (Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 : ℝ) 2), ENNReal.ofReal ((κ * z.im ^ 2)⁻¹)) =
          ∫⁻ p in Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 : ℝ) 2,
            ENNReal.ofReal ((κ * p.2 ^ 2)⁻¹) := by
        have hcomp := hmp.setLIntegral_comp_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((κ * p.2 ^ 2)⁻¹))
          (Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 : ℝ) 2)
        simpa [Complex.measurableEquivRealProd_apply] using hcomp
      rw [hl, Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
      have hconst_in : ∀ x : ℝ, (∫⁻ y in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal ((κ * y ^ 2)⁻¹)) =
          ENNReal.ofReal (1 / (2 * κ)) := fun _ ↦ by
        have hf_cont : ContinuousOn (fun y : ℝ ↦ (κ * y ^ 2)⁻¹) (Set.Icc 1 2) :=
          ContinuousOn.inv₀ (by fun_prop) fun y hy ↦
            mul_ne_zero hκ.ne' (pow_ne_zero 2 (by linarith [hy.1]))
        have hf_int : IntervalIntegrable (fun y : ℝ ↦ (κ * y ^ 2)⁻¹) volume 1 2 :=
          hf_cont.intervalIntegrable_of_Icc (by norm_num)
        have hf_Ioo : IntegrableOn (fun y : ℝ ↦ (κ * y ^ 2)⁻¹) (Set.Ioo 1 2) :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf_int).mono_set
            Ioo_subset_Ioc_self
        have hf_nn : ∀ᵐ y ∂(volume.restrict (Set.Ioo 1 2)), 0 ≤ (κ * y ^ 2)⁻¹ :=
          (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ _ ↦
            inv_nonneg.mpr (mul_nonneg hκ.le (sq_nonneg _)))
        have hFTC : ∫ y in (1 : ℝ)..2, (κ * y ^ 2)⁻¹ = 1 / (2 * κ) := by
          have hder : ∀ y ∈ uIcc (1 : ℝ) 2,
              HasDerivAt (fun s : ℝ ↦ -(κ * s)⁻¹) ((κ * y ^ 2)⁻¹) y := by
            intro y hy
            rw [uIcc_of_le (by norm_num)] at hy
            have hy0 : y ≠ 0 := by linarith [hy.1]
            have hmul : HasDerivAt (fun s : ℝ ↦ κ * s) κ y := by
              simpa using (hasDerivAt_id y).const_mul κ
            refine (hmul.inv (mul_ne_zero hκ.ne' hy0)).neg.congr_deriv ?_
            field_simp [hκ.ne', hy0]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hf_int]
          field_simp [hκ.ne']
          ring
        rw [← ofReal_integral_eq_lintegral_ofReal hf_Ioo hf_nn,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), hFTC]
      rw [setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ hconst_in x,
        setLIntegral_const, Real.volume_Ioo]
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have hL1_eq : UpperHalfPlane.poincareLength 1 rectPath 0 4 = 3 / 8 + 2 * Real.log 2 := by
      have him_pos_uIcc : ∀ t ∈ uIcc (0 : ℝ) 4, 0 < (rectPath t).im := by
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        rcases le_or_gt t 1 with ht1 | ht1
        · rw [rectPath_im_seg0 ht1]; norm_num
        · rcases le_or_gt t 2 with ht2 | ht2
          · rw [rectPath_im_seg1 ht1.le ht2]; linarith
          · rcases le_or_gt t 3 with ht3 | ht3
            · rw [rectPath_im_seg2 ht2.le ht3]; norm_num
            · rw [rectPath_im_seg3 ht3.le]; linarith [ht.2]
      have him_inv_cont : ContinuousOn (fun t : ℝ ↦ ((rectPath t).im)⁻¹) (uIcc 0 4) :=
        (Complex.continuous_im.continuousOn.comp rectPath_ac.continuousOn
          (mapsTo_image _ _)).inv₀ fun t ht ↦ (him_pos_uIcc t ht).ne'
      have hint_all : IntervalIntegrable
          (fun t ↦ (Real.sqrt 1 * (rectPath t).im)⁻¹ * ‖deriv rectPath t‖) volume 0 4 := by
        have hnorm := rectPath_ac.intervalIntegrable_deriv_of_finiteDimensional.norm
        simpa [Real.sqrt_one, one_mul, mul_comm] using hnorm.continuousOn_mul him_inv_cont
      have hadd01 : UpperHalfPlane.poincareLength 1 rectPath 0 1 +
          UpperHalfPlane.poincareLength 1 rectPath 1 4 =
          UpperHalfPlane.poincareLength 1 rectPath 0 4 :=
        UpperHalfPlane.poincareLength_add
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num) hint_all
      have hadd12 : UpperHalfPlane.poincareLength 1 rectPath 1 2 +
          UpperHalfPlane.poincareLength 1 rectPath 2 4 =
          UpperHalfPlane.poincareLength 1 rectPath 1 4 :=
        UpperHalfPlane.poincareLength_add
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num)
          (hint_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num)
            right_mem_uIcc))
      have hadd23 : UpperHalfPlane.poincareLength 1 rectPath 2 3 +
          UpperHalfPlane.poincareLength 1 rectPath 3 4 =
          UpperHalfPlane.poincareLength 1 rectPath 2 4 :=
        UpperHalfPlane.poincareLength_add
          (by rw [uIcc_of_le (by norm_num)]; constructor <;> norm_num)
          (hint_all.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num)
            right_mem_uIcc))
      have hseg0 : UpperHalfPlane.poincareLength 1 rectPath 0 1 = 1 / 4 := by
        have hder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt rectPath ((1 / 4 : ℝ) : ℂ) t := by
          intro t ht
          have hev : rectPath =ᶠ[nhds t] fun s : ℝ ↦ ((s / 4 : ℝ) : ℂ) + Complex.I := by
            filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
            exact rectPath_on_seg0 (le_of_lt hs)
          have hlin : HasDerivAt (fun s : ℝ ↦ ((s / 4 : ℝ) : ℂ) + Complex.I)
              (((1 / 4 : ℝ) : ℂ)) t := by
            have hd := (((hasDerivAt_id t).div_const 4).ofReal_comp).add_const Complex.I
            simpa using hd
          exact hlin.congr_of_eventuallyEq hev
        rw [UpperHalfPlane.poincareLength_eq_integral 1 (by norm_num) hder]
        have hcongr : EqOn (fun t : ℝ ↦ (Real.sqrt 1 * (rectPath t).im)⁻¹ * ‖((1 / 4 : ℝ) : ℂ)‖)
            (fun _ ↦ (1 / 4 : ℝ)) (uIcc 0 1) := by
          intro t ht
          dsimp only
          rw [uIcc_of_le (by norm_num)] at ht
          rw [rectPath_im_seg0 ht.2]
          simp only [Real.sqrt_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          norm_num
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have hseg1 : UpperHalfPlane.poincareLength 1 rectPath 1 2 = Real.log 2 := by
        have hder : ∀ t ∈ Ioo (1 : ℝ) 2, HasDerivAt rectPath Complex.I t := by
          intro t ht
          have hev : rectPath =ᶠ[nhds t] fun s : ℝ ↦ (1 / 4 : ℂ) + ((s : ℝ) : ℂ) * Complex.I := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            exact rectPath_on_seg1 hs.1.le hs.2.le
          have hlin : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℂ) + ((s : ℝ) : ℂ) * Complex.I)
              Complex.I t := by
            have hd := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (1 / 4 : ℂ)
            simpa using hd
          exact hlin.congr_of_eventuallyEq hev
        rw [UpperHalfPlane.poincareLength_eq_integral 1 (by norm_num) hder]
        have hcongr : EqOn (fun t : ℝ ↦ (Real.sqrt 1 * (rectPath t).im)⁻¹ * ‖Complex.I‖)
            (fun t : ℝ ↦ t⁻¹) (uIcc 1 2) := by
          intro t ht
          dsimp only
          rw [uIcc_of_le (by norm_num)] at ht
          rw [rectPath_im_seg1 ht.1 ht.2]
          simp
        rw [intervalIntegral.integral_congr hcongr,
          integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hseg2 : UpperHalfPlane.poincareLength 1 rectPath 2 3 = 1 / 8 := by
        have hder : ∀ t ∈ Ioo (2 : ℝ) 3, HasDerivAt rectPath ((-1 / 4 : ℝ) : ℂ) t := by
          intro t ht
          have hev : rectPath =ᶠ[nhds t]
              fun s : ℝ ↦ (((3 - s) / 4 : ℝ) : ℂ) + 2 * Complex.I := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            exact rectPath_on_seg2 hs.1.le hs.2.le
          have hlin : HasDerivAt (fun s : ℝ ↦ (((3 - s) / 4 : ℝ) : ℂ) + 2 * Complex.I)
              ((-1 / 4 : ℝ) : ℂ) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (3 - s) / 4) (-1 / 4) t := by
              simpa [Pi.sub_def] using (((hasDerivAt_const t (3 : ℝ)).sub
                (hasDerivAt_id t)).div_const 4)
            simpa using (h1.ofReal_comp).add_const (2 * Complex.I)
          exact hlin.congr_of_eventuallyEq hev
        rw [UpperHalfPlane.poincareLength_eq_integral 1 (by norm_num) hder]
        have hcongr : EqOn
            (fun t : ℝ ↦ (Real.sqrt 1 * (rectPath t).im)⁻¹ * ‖((-1 / 4 : ℝ) : ℂ)‖)
            (fun _ ↦ (1 / 8 : ℝ)) (uIcc 2 3) := by
          intro t ht
          dsimp only
          rw [uIcc_of_le (by norm_num)] at ht
          rw [rectPath_im_seg2 ht.1 ht.2]
          simp only [Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
          norm_num
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      have hseg3 : UpperHalfPlane.poincareLength 1 rectPath 3 4 = Real.log 2 := by
        have hder : ∀ t ∈ Ioo (3 : ℝ) 4, HasDerivAt rectPath (-Complex.I) t := by
          intro t ht
          have hev : rectPath =ᶠ[nhds t] fun s : ℝ ↦ ((5 - s : ℝ) : ℂ) * Complex.I := by
            filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
            exact rectPath_on_seg3 (le_of_lt hs)
          have hlin : HasDerivAt (fun s : ℝ ↦ ((5 - s : ℝ) : ℂ) * Complex.I) (-Complex.I) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ 5 - s) (-1) t := by
              simpa [Pi.sub_def] using (hasDerivAt_const t (5 : ℝ)).sub (hasDerivAt_id t)
            simpa using (h1.ofReal_comp).mul_const Complex.I
          exact hlin.congr_of_eventuallyEq hev
        rw [UpperHalfPlane.poincareLength_eq_integral 1 (by norm_num) hder]
        have hcongr : EqOn (fun t : ℝ ↦ (Real.sqrt 1 * (rectPath t).im)⁻¹ * ‖-Complex.I‖)
            (fun t : ℝ ↦ (5 - t)⁻¹) (uIcc 3 4) := by
          intro t ht
          dsimp only
          rw [uIcc_of_le (by norm_num)] at ht
          rw [rectPath_im_seg3 ht.1]
          simp
        rw [intervalIntegral.integral_congr hcongr]
        have hc := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 5
          (a := (3 : ℝ)) (b := 4)
        rw [show (5 : ℝ) - 4 = 1 by norm_num, show (5 : ℝ) - 3 = 2 by norm_num] at hc
        rw [hc, integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)]
        norm_num
      linarith
    have hL_eq : L = (3 / 8 + 2 * Real.log 2) / Real.sqrt κ := by
      dsimp only [L]
      rw [UpperHalfPlane.poincareLength_eq_div_sqrt, hL1_eq]
    rw [hA_eq, hL_eq]
    simp only [div_pow, Real.sq_sqrt hκ.le]
    have hlhs_eq : 4 * Real.pi * (1 / (8 * κ)) + κ * (1 ^ 2 / (8 * κ) ^ 2) =
        (Real.pi / 2 + 1 / 64) / κ := by
      field_simp [hκ.ne']
      ring
    rw [hlhs_eq]
    refine div_lt_div_of_pos_right ?_ hκ
    nlinarith [Real.pi_lt_d2, Real.log_two_gt_d9]
