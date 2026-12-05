module

public import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovBridge
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Complex-Analytic Uniqueness and Orientation Exclusion for Smirnov Observables

Complex-analytic identification of the continuum scaling limit of Smirnov's discrete observables on
`equilateralTriangle`:

* Explicit affine Carleson–Cardy barycentric coordinates `cardyHA`, `cardyHB`, `cardyHC`, and their
  holomorphic combination `cardyF`.
* Existence of holomorphic primitives on `equilateralTriangle` (`isExactOn_equilateralTriangle`)
  and vanishing boundary integral (`integral_boundary_equilateralTriangle_eq_zero`).
* **CCW uniqueness** (`cardy_uniqueness_ccw`): any holomorphic `F = hA + ω hB + ω² hC` continuous on
  `closure equilateralTriangle` with `hA + hB + hC = 1` and side-vanishing boundary values equals
  `cardyF` (proved cleanly via `Re(∮_{∂T} (F - cardyF)² dw) = -∫_{∂T} ‖F - cardyF‖² ds = 0` and
  the maximum modulus principle).
* **CW orientation impossibility** (`cardy_impossible_cw`): no holomorphic `F = hA + ω hB + ω² hC`
  continuous on `closure equilateralTriangle` satisfies the reversed-orientation boundary values.
* Constancy of real-valued holomorphic functions on connected open sets
  (`real_valued_holomorphic_const`) and holomorphy of `CardyChart.φInv` (`differentiableOn_φInv`).
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace ProbabilityTheory

private lemma sqrt3_pos_su : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq_su : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-! ### Section 1: Carleson–Cardy Barycentric Coordinates on the Equilateral Triangle -/

/-- Barycentric coordinate opposite side `A = [0, 1]` on `equilateralTriangle`. -/
def cardyHA (w : ℂ) : ℝ := 2 * w.im / Real.sqrt 3

/-- Barycentric coordinate opposite side `B = [1, τ]` on `equilateralTriangle`. -/
def cardyHB (w : ℂ) : ℝ := 1 - (w.re + w.im / Real.sqrt 3)

/-- Barycentric coordinate opposite side `C = [τ, 0]` on `equilateralTriangle`. -/
def cardyHC (w : ℂ) : ℝ := w.re - w.im / Real.sqrt 3

/-- Canonical affine holomorphic Smirnov combination `cardyHA + ω cardyHB + ω² cardyHC`. -/
def cardyF (w : ℂ) : ℂ :=
  (cardyHA w : ℂ) + smirnovOmega * (cardyHB w : ℂ) + smirnovOmega ^ 2 * (cardyHC w : ℂ)

@[simp] theorem cardyHA_add_cardyHB_add_cardyHC (w : ℂ) :
    cardyHA w + cardyHB w + cardyHC w = 1 := by
  unfold cardyHA cardyHB cardyHC; ring

@[simp] theorem cardyHA_zero : cardyHA 0 = 0 := by simp [cardyHA]

@[simp] theorem cardyHB_zero : cardyHB 0 = 1 := by simp [cardyHB]

@[simp] theorem cardyHC_zero : cardyHC 0 = 0 := by simp [cardyHC]

@[simp] theorem cardyF_zero : cardyF 0 = smirnovOmega := by simp [cardyF]

theorem cardyHA_eq_zero_of_mem_sideA {w : ℂ} (hw : w ∈ segment ℝ (0 : ℂ) 1) :
    cardyHA w = 0 := by
  rcases hw with ⟨a, b, _, _, _, rfl⟩
  simp [cardyHA, Complex.real_smul]

theorem cardyHB_eq_zero_of_mem_sideB {w : ℂ} (hw : w ∈ segment ℝ (1 : ℂ) equilateralTopVertex) :
    cardyHB w = 0 := by
  rcases hw with ⟨a, b, _, _, hab, rfl⟩
  unfold cardyHB
  simp only [add_re, add_im, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
    re_equilateralTopVertex, im_equilateralTopVertex, zero_mul, mul_one, sub_zero, add_zero,
    zero_add]
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_su.ne'
  field_simp [hne]; linarith

theorem cardyHC_eq_zero_of_mem_sideC {w : ℂ} (hw : w ∈ segment ℝ equilateralTopVertex (0 : ℂ)) :
    cardyHC w = 0 := by
  rcases hw with ⟨a, b, _, _, _, rfl⟩
  unfold cardyHC
  simp only [Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
    re_equilateralTopVertex, im_equilateralTopVertex, mul_zero, add_zero]
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_su.ne'
  field_simp [hne]; ring

theorem cardyHB_on_sideC (t : ℝ) :
    cardyHB (((1 - t : ℝ) : ℂ) * equilateralTopVertex) = t := by
  unfold cardyHB
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, re_equilateralTopVertex,
    im_equilateralTopVertex, zero_mul, sub_zero, add_zero]
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_su.ne'
  field_simp [hne]; ring

/-- `cardyF` is complex-affine: `cardyF w = ω + (ω² - ω) * w`. -/
theorem cardyF_eq_affine (w : ℂ) :
    cardyF w = smirnovOmega + (smirnovOmega ^ 2 - smirnovOmega) * w := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos_su.ne'
  have hsq : smirnovOmega ^ 2 = ⟨-(1 : ℝ) / 2, -(Real.sqrt 3 / 2)⟩ := by
    apply Complex.ext
    · simp only [sq, mul_re, re_smirnovOmega, im_smirnovOmega]; nlinarith [sqrt3_sq_su]
    · simp only [sq, mul_im, re_smirnovOmega, im_smirnovOmega]; ring
  have hdiff : smirnovOmega ^ 2 - smirnovOmega = ⟨0, -Real.sqrt 3⟩ := by
    rw [hsq]; apply Complex.ext <;> simp; ring
  rw [hdiff]
  apply Complex.ext
  · simp only [cardyF, cardyHA, cardyHB, cardyHC, hsq, add_re, mul_re, ofReal_re, ofReal_im,
      re_smirnovOmega, im_smirnovOmega, mul_zero, zero_mul, sub_zero]
    field_simp [hne]; linear_combination -2 * w.im * sqrt3_sq_su
  · simp only [cardyF, cardyHA, cardyHB, cardyHC, hsq, add_im, mul_im, ofReal_re, ofReal_im,
      re_smirnovOmega, im_smirnovOmega, mul_zero, zero_mul, zero_add]
    field_simp [hne]; nlinarith [sqrt3_sq_su]

theorem differentiable_cardyF : Differentiable ℂ cardyF := by
  have heq : cardyF = fun w ↦ smirnovOmega + (smirnovOmega ^ 2 - smirnovOmega) * w :=
    funext cardyF_eq_affine
  rw [heq]
  exact (differentiable_const _).add ((differentiable_const _).mul differentiable_id)

/-! ### Section 2: Algebraic Projections of Smirnov Combinations -/

theorem re_smirnovCombo {a b c : ℝ} (hsum : a + b + c = 1) :
    ((a : ℂ) + smirnovOmega * (b : ℂ) + smirnovOmega ^ 2 * (c : ℂ)).re = 3 / 2 * a - 1 / 2 := by
  simp only [add_re, mul_re, ofReal_re, ofReal_im, sq, re_smirnovOmega, im_smirnovOmega,
    mul_zero, sub_zero]
  linear_combination (-(c / 4)) * sqrt3_sq_su + (-(1 / 2)) * hsum

theorem re_smirnovOmega_sq_mul_smirnovCombo {a b c : ℝ} (hsum : a + b + c = 1) :
    (smirnovOmega ^ 2 * ((a : ℂ) + smirnovOmega * (b : ℂ) + smirnovOmega ^ 2 * (c : ℂ))).re =
      3 / 2 * b - 1 / 2 := by
  have hrot : smirnovOmega ^ 2 * ((a : ℂ) + smirnovOmega * (b : ℂ) + smirnovOmega ^ 2 * (c : ℂ)) =
      (b : ℂ) + smirnovOmega * (c : ℂ) + smirnovOmega ^ 2 * (a : ℂ) := by
    have h3 := smirnovOmega_cube
    linear_combination (b : ℂ) * h3 + smirnovOmega * (c : ℂ) * h3
  rw [hrot]
  exact re_smirnovCombo (by linarith)

theorem re_smirnovOmega_mul_smirnovCombo {a b c : ℝ} (hsum : a + b + c = 1) :
    (smirnovOmega * ((a : ℂ) + smirnovOmega * (b : ℂ) + smirnovOmega ^ 2 * (c : ℂ))).re =
      3 / 2 * c - 1 / 2 := by
  have hrot : smirnovOmega * ((a : ℂ) + smirnovOmega * (b : ℂ) + smirnovOmega ^ 2 * (c : ℂ)) =
      (c : ℂ) + smirnovOmega * (a : ℂ) + smirnovOmega ^ 2 * (b : ℂ) := by
    have h3 := smirnovOmega_cube
    linear_combination (c : ℂ) * h3
  rw [hrot]
  exact re_smirnovCombo (by linarith)

/-! ### Section 3: Primitives and Boundary Integral on `equilateralTriangle` -/

private lemma vertical_midline_mem_equilateralTriangle {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < Real.sqrt 3 / 2) :
    ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ∈ equilateralTriangle := by
  rw [mem_equilateralTriangle]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]
  have hdiv : y / Real.sqrt 3 < 1 / 2 := by
    rw [div_lt_iff₀ sqrt3_pos_su]; linarith
  exact ⟨hy0, by linarith, by linarith⟩

private lemma horizontal_seg_subset_equilateralTriangle {z : ℂ} (hz : z ∈ equilateralTriangle) :
    ∀ x ∈ uIcc ((1 / 2 : ℝ)) z.re, (x : ℂ) + (z.im : ℂ) * I ∈ equilateralTriangle := by
  intro x hx
  rw [mem_equilateralTriangle] at hz ⊢
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_add, add_zero]
  have hlt : z.im / Real.sqrt 3 < 1 / 2 := by linarith [hz.2.1, hz.2.2]
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hz.1, by linarith, by linarith⟩
  · exact ⟨hz.1, by linarith, by linarith⟩

/-- Every holomorphic function on `equilateralTriangle` has a global holomorphic primitive on
`equilateralTriangle`. -/
theorem isExactOn_equilateralTriangle {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f equilateralTriangle) :
    Complex.IsExactOn f equilateralTriangle := by
  set y₀ : ℝ := Real.sqrt 3 / 6
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_lt : y₀ < Real.sqrt 3 / 2 := by
    have := sqrt3_pos_su; dsimp only [y₀]; linarith
  let P : ℂ → ℂ := fun z ↦
    I * (∫ y in y₀..z.im, f (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      ∫ x in (1 / 2 : ℝ)..z.re, f ((x : ℂ) + (z.im : ℂ) * I)
  refine ⟨P, fun z hz ↦ ?_⟩
  have hcons : Complex.IsConservativeOn f equilateralTriangle := hf.isConservativeOn
  have hcont : ContinuousOn f equilateralTriangle := hf.continuousOn
  have hz_im_lt : z.im < Real.sqrt 3 / 2 := by
    have hlt : z.im / Real.sqrt 3 < 1 / 2 := by linarith [hz.2.1, hz.2.2]
    rw [div_lt_iff₀ sqrt3_pos_su] at hlt; linarith
  have hseg_compact : IsCompact ((fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) '' uIcc (1 / 2) z.re) :=
    isCompact_uIcc.image (continuous_ofReal.add continuous_const)
  have hseg_sub : ((fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) '' uIcc (1 / 2) z.re) ⊆
      equilateralTriangle := by
    rintro _ ⟨x, hx, rfl⟩; exact horizontal_seg_subset_equilateralTriangle hz x hx
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    hseg_compact.exists_thickening_subset_open isOpen_equilateralTriangle hseg_sub
  set r : ℝ := min (r₁ / 2) (min (z.im / 2) ((Real.sqrt 3 / 2 - z.im) / 2))
  have hr_pos : 0 < r := by
    dsimp only [r]; exact lt_min (by positivity) (lt_min (by linarith [hz.1]) (by linarith))
  have hball_sub : Metric.ball z r ⊆ equilateralTriangle := fun w hw ↦ by
    apply hr₁_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(z.re : ℂ) + (z.im : ℂ) * I, ⟨z.re, right_mem_uIcc, rfl⟩, ?_⟩
    rw [Complex.re_add_im z]
    exact lt_trans (Metric.mem_ball.mp hw)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))
  have hderiv_w : HasDerivAt (fun w ↦ P z + Complex.wedgeIntegral z w f) (f z) z := by
    have h1 := (hcons.mono hball_sub).hasDerivAt_wedgeIntegral
      (hcont.mono hball_sub) (Metric.mem_ball_self hr_pos)
    simpa using h1.const_add (P z)
  refine hderiv_w.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z hr_pos] with w hw
  have hw_tri : w ∈ equilateralTriangle := hball_sub hw
  have hdw : dist w z < r := Metric.mem_ball.mp hw
  have him_diff : |w.im - z.im| < r := by
    calc |w.im - z.im| = |(w - z).im| := by simp
      _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
      _ = dist w z := (Complex.dist_eq w z).symm
      _ < r := hdw
  have hrect1 : Complex.Rectangle (((1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I)
      ((z.re : ℂ) + (w.im : ℂ) * I) ⊆ equilateralTriangle := by
    intro u hu
    apply hr₁_sub
    rw [Metric.mem_thickening_iff]
    have hu_re : u.re ∈ uIcc (1 / 2 : ℝ) z.re := by simpa using hu.1
    have hu_im : u.im ∈ uIcc z.im w.im := by simpa using hu.2
    refine ⟨(u.re : ℂ) + (z.im : ℂ) * I, ⟨u.re, hu_re, rfl⟩, ?_⟩
    have hdu : dist u ((u.re : ℂ) + (z.im : ℂ) * I) = |u.im - z.im| := by
      rw [Complex.dist_eq]
      have hsub : u - ((u.re : ℂ) + (z.im : ℂ) * I) = ((u.im - z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [hdu]
    have hle : |u.im - z.im| ≤ |w.im - z.im| := by
      rw [Set.mem_uIcc] at hu_im
      rcases hu_im with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (w.im - z.im), neg_le_abs (w.im - z.im)]
    exact lt_of_le_of_lt hle (lt_trans him_diff (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self hr₁_pos)))
  have hrect2 : Complex.Rectangle z w ⊆ equilateralTriangle := fun u hu ↦ by
    apply hball_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have hre : |u.re - z.re| ≤ |w.re - z.re| := by
      have hu1 : u.re ∈ uIcc z.re w.re := hu.1
      rw [Set.mem_uIcc] at hu1
      rcases hu1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (w.re - z.re), neg_le_abs (w.re - z.re)]
    have him : |u.im - z.im| ≤ |w.im - z.im| := by
      have hu2 : u.im ∈ uIcc z.im w.im := hu.2
      rw [Set.mem_uIcc] at hu2
      rcases hu2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (w.im - z.im), neg_le_abs (w.im - z.im)]
    have hsq_le : ‖u - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im]
      have h1 : (u.re - z.re) ^ 2 ≤ (w.re - z.re) ^ 2 := sq_le_sq.mpr hre
      have h2 : (u.im - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := sq_le_sq.mpr him
      nlinarith
    have hle : ‖u - z‖ ≤ ‖w - z‖ := by nlinarith [norm_nonneg (u - z), norm_nonneg (w - z)]
    rw [Complex.dist_eq] at hdw
    exact lt_of_le_of_lt hle hdw
  have hmid_int : ∀ a b : ℝ, 0 < a → a < Real.sqrt 3 / 2 → 0 < b → b < Real.sqrt 3 / 2 →
      IntervalIntegrable (fun y : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume a b := by
    intro a b ha0 ha1 hb0 hb1
    refine (hcont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy ↦ ?_)).intervalIntegrable
    rw [Set.mem_uIcc] at hy
    exact vertical_midline_mem_equilateralTriangle
      (hy.elim (fun h ↦ lt_of_lt_of_le ha0 h.1) (fun h ↦ lt_of_lt_of_le hb0 h.1))
      (hy.elim (fun h ↦ lt_of_le_of_lt h.2 hb1) (fun h ↦ lt_of_le_of_lt h.2 ha1))
  have hw_im_lt : w.im < Real.sqrt 3 / 2 := by
    have hlt : w.im / Real.sqrt 3 < 1 / 2 := by linarith [hw_tri.2.1, hw_tri.2.2]
    rw [div_lt_iff₀ sqrt3_pos_su] at hlt; linarith
  have hv_split : (∫ y in y₀..w.im, f (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y in y₀..z.im, f (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      (∫ y in z.im..w.im, f (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hmid_int y₀ z.im hy₀_pos hy₀_lt hz.1 hz_im_lt)
      (hmid_int z.im w.im hz.1 hz_im_lt hw_tri.1 hw_im_lt)).symm
  have hh_int : ∀ a b : ℝ,
      (∀ x ∈ uIcc a b, (x : ℂ) + (w.im : ℂ) * I ∈ equilateralTriangle) →
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (w.im : ℂ) * I)) volume a b := by
    intro a b hab
    exact (hcont.comp (continuous_ofReal.add continuous_const).continuousOn hab).intervalIntegrable
  have hh_split : (∫ x in (1 / 2 : ℝ)..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) =
      (∫ x in (1 / 2 : ℝ)..z.re, f ((x : ℂ) + (w.im : ℂ) * I)) +
      (∫ x in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * I)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals (hh_int _ _ fun x hx ↦ ?_)
      (hh_int _ _ fun x hx ↦ ?_)).symm
    · exact hrect1 ⟨by simpa using hx, by simp⟩
    · exact hrect2 ⟨by simpa using hx, by simp⟩
  have hc1 := hcons (((1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I) ((z.re : ℂ) + (w.im : ℂ) * I) hrect1
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hc1
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    sub_zero, zero_add, add_zero, smul_eq_mul] at hc1
  have hc2 := hcons z w hrect2
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hc2
  simp only [smul_eq_mul] at hc2
  dsimp only [P, Complex.wedgeIntegral]
  simp only [smul_eq_mul]
  rw [hv_split, hh_split]
  linear_combination -hc1 - hc2

private lemma integral_segment_of_hasDerivAt {P f : ℂ → ℂ} {p q : ℂ}
    (hP : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (f (p + (t : ℂ) * (q - p))) (p + (t : ℂ) * (q - p)))
    (hf : ContinuousOn (fun t : ℝ ↦ f (p + (t : ℂ) * (q - p))) (uIcc 0 1)) :
    ∫ t in (0 : ℝ)..1, f (p + (t : ℂ) * (q - p)) * (q - p) = P q - P p := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ P (p + (s : ℂ) * (q - p)))
        (f (p + (t : ℂ) * (q - p)) * (q - p)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ p + (s : ℂ) * (q - p)) (q - p) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const (q - p)).const_add p
    exact (hP t ht).comp t hlin
  have hint : IntervalIntegrable (fun t : ℝ ↦ f (p + (t : ℂ) * (q - p)) * (q - p)) volume 0 1 :=
    (hf.mul continuousOn_const).intervalIntegrable
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma tendsto_integral_shrink_segment {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (closure equilateralTriangle))
    {p q : ℂ} (hp : p ∈ closure equilateralTriangle) (hq : q ∈ closure equilateralTriangle) :
    let c : ℂ := ⟨1 / 2, Real.sqrt 3 / 6⟩
    Tendsto (fun n : ℕ ↦
      let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
      let p' : ℂ := s • p + (1 - s) • c
      let q' : ℂ := s • q + (1 - s) • c
      ∫ t in (0 : ℝ)..1, f (p' + (t : ℂ) * (q' - p')) * (q' - p'))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f (p + (t : ℂ) * (q - p)) * (q - p))) := by
  intro c
  have hc_mem : c ∈ closure equilateralTriangle := subset_closure <| by
    have hdiv : Real.sqrt 3 / 6 / Real.sqrt 3 = (1 : ℝ) / 6 := by field_simp [sqrt3_pos_su.ne']
    refine ⟨by positivity, ?_, ?_⟩ <;> simp [c, hdiv] <;> norm_num
  have hK_cpt : IsCompact (closure equilateralTriangle) :=
    isBounded_equilateralTriangle.isCompact_closure
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hf_cont
  have hs_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa using tendsto_const_nhds.sub ht0
  have hmem_seg : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
      let p' : ℂ := s • p + (1 - s) • c
      let q' : ℂ := s • q + (1 - s) • c
      p' + (t : ℂ) * (q' - p') ∈ closure equilateralTriangle := by
    intro n t ht s p' q'
    have hs0 : 0 ≤ s := by
      dsimp only [s]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hs1 : 0 ≤ 1 - s := by dsimp only [s]; rw [sub_sub_cancel]; positivity
    have hp' : p' ∈ closure equilateralTriangle :=
      convex_equilateralTriangle.closure hp hc_mem hs0 hs1 (by ring)
    have hq' : q' ∈ closure equilateralTriangle :=
      convex_equilateralTriangle.closure hq hc_mem hs0 hs1 (by ring)
    have hpt : p' + (t : ℂ) * (q' - p') = (1 - t) • p' + t • q' := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hpt]
    exact convex_equilateralTriangle.closure hp' hq' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max M 0 * ‖q - p‖) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hcont_n : ContinuousOn (fun t : ℝ ↦
        let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
        let p' : ℂ := s • p + (1 - s) • c
        let q' : ℂ := s • q + (1 - s) • c
        f (p' + (t : ℂ) * (q' - p')) * (q' - p')) (Icc 0 1) :=
      (hf_cont.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).continuousOn
        (fun t ht ↦ hmem_seg n t ht)).mul continuousOn_const
    exact (hcont_n.aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
  · refine Eventually.of_forall fun n ↦ ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    set s : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hs0 : 0 ≤ s := by
      dsimp only [s]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hs1 : s ≤ 1 := by
      dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hqp : (s • q + (1 - s) • c) - (s • p + (1 - s) • c) = s • (q - p) := by
      simp only [Complex.real_smul]; ring
    have hf_bd : ‖f ((s • p + (1 - s) • c) +
        (t : ℂ) * ((s • q + (1 - s) • c) - (s • p + (1 - s) • c)))‖ ≤ max M 0 :=
      (hM _ (hmem_seg n t (Ioc_subset_Icc_self ht))).trans (le_max_left M 0)
    rw [norm_mul, hqp, norm_smul, Real.norm_of_nonneg hs0]
    rw [hqp] at hf_bd
    have hmul : s * ‖q - p‖ ≤ 1 * ‖q - p‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    calc ‖f ((s • p + (1 - s) • c) + (t : ℂ) * s • (q - p))‖ * (s * ‖q - p‖)
        ≤ max M 0 * (s * ‖q - p‖) := mul_le_mul_of_nonneg_right hf_bd (by positivity)
      _ ≤ max M 0 * (1 * ‖q - p‖) := mul_le_mul_of_nonneg_left hmul (le_max_right _ _)
      _ = max M 0 * ‖q - p‖ := by ring
  · refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hp_t : Tendsto (fun n : ℕ ↦
        ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • p + (1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2))) • c)
        atTop (𝓝 p) := by
      have h := (hs_tend.smul_const p).add
        ((tendsto_const_nhds (x := (1 : ℝ)).sub hs_tend).smul_const c)
      simpa using h
    have hq_t : Tendsto (fun n : ℕ ↦
        ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • q + (1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2))) • c)
        atTop (𝓝 q) := by
      have h := (hs_tend.smul_const q).add
        ((tendsto_const_nhds (x := (1 : ℝ)).sub hs_tend).smul_const c)
      simpa using h
    have hpt_lim : Tendsto (fun n : ℕ ↦
        let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
        (s • p + (1 - s) • c) + (t : ℂ) * ((s • q + (1 - s) • c) - (s • p + (1 - s) • c)))
        atTop (𝓝 (p + (t : ℂ) * (q - p))) :=
      hp_t.add (tendsto_const_nhds.mul (hq_t.sub hp_t))
    have hpt_mem : p + (t : ℂ) * (q - p) ∈ closure equilateralTriangle := by
      have hrew : p + (t : ℂ) * (q - p) = (1 - t) • p + t • q := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hrew]
      exact convex_equilateralTriangle.closure hp hq (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    have hf_t : Tendsto (fun n : ℕ ↦
        let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
        f ((s • p + (1 - s) • c) + (t : ℂ) * ((s • q + (1 - s) • c) - (s • p + (1 - s) • c))))
        atTop (𝓝 (f (p + (t : ℂ) * (q - p)))) :=
      (hf_cont _ hpt_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
          (Eventually.of_forall fun n ↦ hmem_seg n t (Ioc_subset_Icc_self ht)))
    have hdiff_t : Tendsto (fun n : ℕ ↦
        let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
        (s • q + (1 - s) • c) - (s • p + (1 - s) • c)) atTop (𝓝 (q - p)) := by
      have : (fun n : ℕ ↦
          let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
          (s • q + (1 - s) • c) - (s • p + (1 - s) • c)) =
          fun n : ℕ ↦ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • (q - p) := by
        ext n; simp only [Complex.real_smul]; ring
      rw [this]; simpa using hs_tend.smul_const (q - p)
    exact hf_t.mul hdiff_t

/-- Cauchy's theorem on the boundary of `equilateralTriangle` for any function holomorphic on the
interior and continuous on the closure. -/
theorem integral_boundary_equilateralTriangle_eq_zero {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f equilateralTriangle)
    (hf_cont : ContinuousOn f (closure equilateralTriangle)) :
    (∫ t in (0 : ℝ)..1, f (t : ℂ)) +
    (∫ t in (0 : ℝ)..1,
      f (1 + (t : ℂ) * (equilateralTopVertex - 1)) * (equilateralTopVertex - 1)) +
    (∫ t in (0 : ℝ)..1,
      f (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex)) * (-equilateralTopVertex)) =
      0 := by
  obtain ⟨P, hP⟩ := isExactOn_equilateralTriangle hf_diff
  set c : ℂ := ⟨1 / 2, Real.sqrt 3 / 6⟩
  have hc_int : c ∈ equilateralTriangle := by
    have hdiv : Real.sqrt 3 / 6 / Real.sqrt 3 = (1 : ℝ) / 6 := by field_simp [sqrt3_pos_su.ne']
    refine ⟨by positivity, ?_, ?_⟩ <;> simp [c, hdiv] <;> norm_num
  have h0_cl : (0 : ℂ) ∈ closure equilateralTriangle :=
    frontier_subset_closure PaperLib.Probability.zero_mem_frontier_equilateralTriangle
  have h1_cl : (1 : ℂ) ∈ closure equilateralTriangle :=
    frontier_subset_closure PaperLib.Probability.one_mem_frontier_equilateralTriangle
  have hτ_cl : equilateralTopVertex ∈ closure equilateralTriangle :=
    frontier_subset_closure PaperLib.Probability.top_mem_frontier_equilateralTriangle
  have hshrink_int : ∀ (n : ℕ) {w : ℂ}, w ∈ closure equilateralTriangle →
      ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • w + (1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2))) • c ∈
        equilateralTriangle := by
    intro n w hw
    have hs0 : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hs1 : 0 < 1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2)) := by rw [sub_sub_cancel]; positivity
    rw [closure_equilateralTriangle] at hw
    simp only [mem_equilateralTriangle, add_re, add_im, Complex.real_smul, mul_re, mul_im,
      ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    refine ⟨by nlinarith [hw.1, hc_int.1], ?_, ?_⟩
    · have : ((1 - 1 / ((n : ℝ) + 2)) * w.re + (1 - (1 - 1 / ((n : ℝ) + 2))) * c.re) -
          ((1 - 1 / ((n : ℝ) + 2)) * w.im + (1 - (1 - 1 / ((n : ℝ) + 2))) * c.im) / Real.sqrt 3 =
          (1 - 1 / ((n : ℝ) + 2)) * (w.re - w.im / Real.sqrt 3) +
          (1 - (1 - 1 / ((n : ℝ) + 2))) * (c.re - c.im / Real.sqrt 3) := by ring
      nlinarith [hw.2.1, hc_int.2.1]
    · have : ((1 - 1 / ((n : ℝ) + 2)) * w.re + (1 - (1 - 1 / ((n : ℝ) + 2))) * c.re) +
          ((1 - 1 / ((n : ℝ) + 2)) * w.im + (1 - (1 - 1 / ((n : ℝ) + 2))) * c.im) / Real.sqrt 3 =
          (1 - 1 / ((n : ℝ) + 2)) * (w.re + w.im / Real.sqrt 3) +
          (1 - (1 - 1 / ((n : ℝ) + 2))) * (c.re + c.im / Real.sqrt 3) := by ring
      nlinarith [hw.2.2, hc_int.2.2]
  have hseg_int : ∀ {p' q' : ℂ}, p' ∈ equilateralTriangle → q' ∈ equilateralTriangle →
      ∀ t ∈ uIcc (0 : ℝ) 1, p' + (t : ℂ) * (q' - p') ∈ equilateralTriangle := by
    intro p' q' hp' hq' t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hrew : p' + (t : ℂ) * (q' - p') = (1 - t) • p' + t • q' := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hrew]
    exact convex_equilateralTriangle hp' hq' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hsum_zero : ∀ n : ℕ,
      let s : ℝ := 1 - 1 / ((n : ℝ) + 2)
      let p₀ : ℂ := s • (0 : ℂ) + (1 - s) • c
      let p₁ : ℂ := s • (1 : ℂ) + (1 - s) • c
      let p₂ : ℂ := s • equilateralTopVertex + (1 - s) • c
      (∫ t in (0 : ℝ)..1, f (p₀ + (t : ℂ) * (p₁ - p₀)) * (p₁ - p₀)) +
      (∫ t in (0 : ℝ)..1, f (p₁ + (t : ℂ) * (p₂ - p₁)) * (p₂ - p₁)) +
      (∫ t in (0 : ℝ)..1, f (p₂ + (t : ℂ) * (p₀ - p₂)) * (p₀ - p₂)) = 0 := by
    intro n s p₀ p₁ p₂
    have hp0 : p₀ ∈ equilateralTriangle := hshrink_int n h0_cl
    have hp1 : p₁ ∈ equilateralTriangle := hshrink_int n h1_cl
    have hp2 : p₂ ∈ equilateralTriangle := hshrink_int n hτ_cl
    have h1 := integral_segment_of_hasDerivAt (P := P) (f := f) (p := p₀) (q := p₁)
      (fun t ht ↦ hP _ (hseg_int hp0 hp1 t ht))
      (hf_diff.continuousOn.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).continuousOn (hseg_int hp0 hp1))
    have h2 := integral_segment_of_hasDerivAt (P := P) (f := f) (p := p₁) (q := p₂)
      (fun t ht ↦ hP _ (hseg_int hp1 hp2 t ht))
      (hf_diff.continuousOn.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).continuousOn (hseg_int hp1 hp2))
    have h3 := integral_segment_of_hasDerivAt (P := P) (f := f) (p := p₂) (q := p₀)
      (fun t ht ↦ hP _ (hseg_int hp2 hp0 t ht))
      (hf_diff.continuousOn.comp (continuous_const.add
        (continuous_ofReal.mul continuous_const)).continuousOn (hseg_int hp2 hp0))
    rw [h1, h2, h3]; ring
  have ht1 := tendsto_integral_shrink_segment hf_cont h0_cl h1_cl
  have ht2 := tendsto_integral_shrink_segment hf_cont h1_cl hτ_cl
  have ht3 := tendsto_integral_shrink_segment hf_cont hτ_cl h0_cl
  have hsum_tend := (ht1.add ht2).add ht3
  have h0_tend : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have hlim := tendsto_nhds_unique (hsum_tend.congr hsum_zero) h0_tend
  simpa using hlim

/-! ### Section 4: CCW Uniqueness of the Continuum Smirnov Observables -/

private lemma eq_zero_of_re_integral_norm_sq_eq_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t)
    (hint : ∫ t in (0 : ℝ)..1, g t = 0) : ∀ t ∈ Icc (0 : ℝ) 1, g t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t ht) (Ne.symm hne)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const hg_cont
    (fun x hx ↦ hg_nn x (Ioc_subset_Icc_self hx)) ⟨t, ht, hpos⟩
  simp [hint] at hlt

private lemma re_sq_eq_neg_norm_sq_of_re_zero {z : ℂ} (hz : z.re = 0) :
    (z ^ 2).re = -(‖z‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, Complex.mul_re, hz]; ring

/-- **Smirnov Uniqueness Theorem (CCW)**: any holomorphic combination `hA + ω hB + ω² hC`
continuous on `closure equilateralTriangle` with unit sum and side-vanishing boundary values
agrees identically with `(cardyHA, cardyHB, cardyHC)` on `closure equilateralTriangle`. -/
theorem cardy_uniqueness_ccw {hA hB hC : ℂ → ℝ}
    (hA_cont : ContinuousOn hA (closure equilateralTriangle))
    (hB_cont : ContinuousOn hB (closure equilateralTriangle))
    (hC_cont : ContinuousOn hC (closure equilateralTriangle))
    (hF_diff : DifferentiableOn ℂ
      (fun w ↦ (hA w : ℂ) + smirnovOmega * (hB w : ℂ) + smirnovOmega ^ 2 * (hC w : ℂ))
      equilateralTriangle)
    (hsum : ∀ w ∈ closure equilateralTriangle, hA w + hB w + hC w = 1)
    (hsideA : ∀ w ∈ segment ℝ (0 : ℂ) 1, hA w = 0)
    (hsideB : ∀ w ∈ segment ℝ (1 : ℂ) equilateralTopVertex, hB w = 0)
    (hsideC : ∀ w ∈ segment ℝ equilateralTopVertex (0 : ℂ), hC w = 0) :
    ∀ w ∈ closure equilateralTriangle,
      hA w = cardyHA w ∧ hB w = cardyHB w ∧ hC w = cardyHC w := by
  let F : ℂ → ℂ := fun w ↦ (hA w : ℂ) + smirnovOmega * (hB w : ℂ) + smirnovOmega ^ 2 * (hC w : ℂ)
  let Ψ : ℂ → ℂ := fun w ↦ F w - cardyF w
  have hΨ_diff : DifferentiableOn ℂ Ψ equilateralTriangle :=
    hF_diff.sub differentiable_cardyF.differentiableOn
  have hΨ_cont : ContinuousOn Ψ (closure equilateralTriangle) :=
    (((continuous_ofReal.comp_continuousOn hA_cont).add
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hB_cont))).add
      (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hC_cont))).sub
      differentiable_cardyF.continuous.continuousOn
  have hΨsq_diff : DifferentiableOn ℂ (fun w ↦ Ψ w ^ 2) equilateralTriangle := hΨ_diff.pow 2
  have hΨsq_cont : ContinuousOn (fun w ↦ Ψ w ^ 2) (closure equilateralTriangle) := hΨ_cont.pow 2
  have hint := integral_boundary_equilateralTriangle_eq_zero hΨsq_diff hΨsq_cont
  have hτ_sub_1 : equilateralTopVertex - 1 = smirnovOmega := by
    apply Complex.ext
    · simp [re_smirnovOmega]; ring
    · simp [im_smirnovOmega]
  have hneg_τ : -equilateralTopVertex = smirnovOmega ^ 2 := by
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [sqrt3_sq_su]
  have hmemA : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ segment ℝ (0 : ℂ) 1 := fun t ht ↦ by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
    simp [Complex.real_smul]
  have hmemB : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 : ℂ) + (t : ℂ) * (equilateralTopVertex - 1) ∈ segment ℝ (1 : ℂ) equilateralTopVertex :=
    fun t ht ↦ by
      refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
      simp only [Complex.real_smul]; push_cast; ring
  have hmemC : ∀ t ∈ Icc (0 : ℝ) 1,
      equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex) ∈
        segment ℝ equilateralTopVertex (0 : ℂ) := fun t ht ↦ by
    refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, ?_⟩
    simp only [Complex.real_smul]; push_cast; ring
  have hreA : ∀ t ∈ Icc (0 : ℝ) 1, ((Ψ (t : ℂ)) ^ 2).re = -(‖Ψ (t : ℂ)‖ ^ 2) := by
    intro t ht
    have hm := hmemA t ht
    have hcl : (t : ℂ) ∈ closure equilateralTriangle :=
      frontier_subset_closure
        (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr (Or.inl hm))
    apply re_sq_eq_neg_norm_sq_of_re_zero
    simp only [Ψ, sub_re, F, cardyF]
    rw [re_smirnovCombo (hsum _ hcl), re_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC _),
      hsideA _ hm, cardyHA_eq_zero_of_mem_sideA hm]
    ring
  have hreB : ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1)) ^ 2 * (equilateralTopVertex - 1)).re =
        -(‖Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1))‖ ^ 2) := by
    intro t ht
    set w := (1 : ℂ) + (t : ℂ) * (equilateralTopVertex - 1)
    have hm := hmemB t ht
    have hcl : w ∈ closure equilateralTriangle := frontier_subset_closure
      (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inl hm)))
    have hsq : Ψ w ^ 2 * (equilateralTopVertex - 1) = (smirnovOmega ^ 2 * Ψ w) ^ 2 := by
      rw [hτ_sub_1]
      have h3 := smirnovOmega_cube
      linear_combination -(smirnovOmega * Ψ w ^ 2) * h3
    rw [hsq, re_sq_eq_neg_norm_sq_of_re_zero]
    · simp [norm_smirnovOmega]
    · rw [show smirnovOmega ^ 2 * Ψ w = smirnovOmega ^ 2 * F w - smirnovOmega ^ 2 * cardyF w by
        dsimp only [Ψ]; ring, sub_re]
      dsimp only [F, cardyF]
      rw [re_smirnovOmega_sq_mul_smirnovCombo (hsum w hcl),
        re_smirnovOmega_sq_mul_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC w),
        hsideB w hm, cardyHB_eq_zero_of_mem_sideB hm]
      ring
  have hreC : ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex)) ^ 2 *
          (-equilateralTopVertex)).re =
        -(‖Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex))‖ ^ 2) := by
    intro t ht
    set w := equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex)
    have hm := hmemC t ht
    have hcl : w ∈ closure equilateralTriangle := frontier_subset_closure
      (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr (Or.inr (Or.inr hm)))
    have hsq : Ψ w ^ 2 * (-equilateralTopVertex) = (smirnovOmega * Ψ w) ^ 2 := by
      rw [hneg_τ]; ring
    rw [hsq, re_sq_eq_neg_norm_sq_of_re_zero]
    · simp [norm_smirnovOmega]
    · rw [show smirnovOmega * Ψ w = smirnovOmega * F w - smirnovOmega * cardyF w by
        dsimp only [Ψ]; ring, sub_re]
      dsimp only [F, cardyF]
      rw [re_smirnovOmega_mul_smirnovCombo (hsum w hcl),
        re_smirnovOmega_mul_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC w),
        hsideC w hm, cardyHC_eq_zero_of_mem_sideC hm]
      ring
  have hcA_int : ContinuousOn (fun t : ℝ ↦ Ψ (t : ℂ) ^ 2) (Icc 0 1) :=
    hΨsq_cont.comp continuous_ofReal.continuousOn (fun t ht ↦ frontier_subset_closure
      (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr (Or.inl (hmemA t ht))))
  have hcB_int : ContinuousOn
      (fun t : ℝ ↦ Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1)) ^ 2 * (equilateralTopVertex - 1))
      (Icc 0 1) :=
    (hΨsq_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun t ht ↦ frontier_subset_closure
        (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
          (Or.inr (Or.inl (hmemB t ht)))))).mul
      continuousOn_const
  have hcC_int : ContinuousOn
      (fun t : ℝ ↦ Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex)) ^ 2 *
        (-equilateralTopVertex)) (Icc 0 1) :=
    (hΨsq_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      (fun t ht ↦ frontier_subset_closure
        (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
          (Or.inr (Or.inr (hmemC t ht)))))).mul
      continuousOn_const
  have hre_int := congrArg Complex.re hint
  simp only [add_re, zero_re] at hre_int
  have hre_comm : ∀ {g : ℝ → ℂ}, IntervalIntegrable g volume 0 1 →
      (∫ t in (0 : ℝ)..1, g t).re = ∫ t in (0 : ℝ)..1, (g t).re := fun hg ↦
    (Complex.reCLM.intervalIntegral_comp_comm hg).symm
  rw [hre_comm (hcA_int.intervalIntegrable_of_Icc zero_le_one),
    hre_comm (hcB_int.intervalIntegrable_of_Icc zero_le_one),
    hre_comm (hcC_int.intervalIntegrable_of_Icc zero_le_one)] at hre_int
  have hIA : (∫ t in (0 : ℝ)..1, (Ψ (t : ℂ) ^ 2).re) =
      -(∫ t in (0 : ℝ)..1, ‖Ψ (t : ℂ)‖ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; exact hreA t ht
  have hIB : (∫ t in (0 : ℝ)..1,
      (Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1)) ^ 2 * (equilateralTopVertex - 1)).re) =
      -(∫ t in (0 : ℝ)..1, ‖Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1))‖ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; exact hreB t ht
  have hIC : (∫ t in (0 : ℝ)..1,
      (Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex)) ^ 2 *
        (-equilateralTopVertex)).re) =
      -(∫ t in (0 : ℝ)..1,
        ‖Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex))‖ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; exact hreC t ht
  rw [hIA, hIB, hIC] at hre_int
  have hnnA : 0 ≤ ∫ t in (0 : ℝ)..1, ‖Ψ (t : ℂ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hnnB : 0 ≤ ∫ t in (0 : ℝ)..1, ‖Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1))‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hnnC : 0 ≤ ∫ t in (0 : ℝ)..1,
      ‖Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex))‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hzeroA : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ψ (t : ℂ)‖ ^ 2 = 0 :=
    eq_zero_of_re_integral_norm_sq_eq_zero
      ((continuous_norm.comp_continuousOn (hΨ_cont.comp continuous_ofReal.continuousOn
        fun t ht ↦ frontier_subset_closure
          (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
            (Or.inl (hmemA t ht))))).pow 2)
      (fun _ _ ↦ sq_nonneg _) (by linarith)
  have hzeroB : ∀ t ∈ Icc (0 : ℝ) 1, ‖Ψ (1 + (t : ℂ) * (equilateralTopVertex - 1))‖ ^ 2 = 0 :=
    eq_zero_of_re_integral_norm_sq_eq_zero
      ((continuous_norm.comp_continuousOn (hΨ_cont.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht ↦ frontier_subset_closure
          (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
            (Or.inr (Or.inl (hmemB t ht)))))).pow
        2)
      (fun _ _ ↦ sq_nonneg _) (by linarith)
  have hzeroC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Ψ (equilateralTopVertex + (t : ℂ) * (-equilateralTopVertex))‖ ^ 2 = 0 :=
    eq_zero_of_re_integral_norm_sq_eq_zero
      ((continuous_norm.comp_continuousOn (hΨ_cont.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht ↦ frontier_subset_closure
          (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
            (Or.inr (Or.inr (hmemC t ht)))))).pow
        2)
      (fun _ _ ↦ sq_nonneg _) (by linarith)
  have hbdry : EqOn Ψ 0 (frontier equilateralTriangle) := by
    intro w hw
    rw [PaperLib.Probability.mem_frontier_equilateralTriangle_iff] at hw
    have hnorm0 : ‖Ψ w‖ = 0 := by
      rcases hw with hA | hB | hC
      · rcases hA with ⟨a, b, ha, hb, hab, rfl⟩
        have hw_eq : a • (0 : ℂ) + b • (1 : ℂ) = (b : ℂ) := by simp [Complex.real_smul]
        rw [hw_eq]
        exact sq_eq_zero_iff.mp (hzeroA b ⟨hb, by linarith⟩)
      · rcases hB with ⟨a, b, ha, hb, hab, rfl⟩
        have hw_eq : a • (1 : ℂ) + b • equilateralTopVertex =
            1 + (b : ℂ) * (equilateralTopVertex - 1) := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hw_eq]
        exact sq_eq_zero_iff.mp (hzeroB b ⟨hb, by linarith⟩)
      · rcases hC with ⟨a, b, ha, hb, hab, rfl⟩
        have hw_eq : a • equilateralTopVertex + b • (0 : ℂ) =
            equilateralTopVertex + (b : ℂ) * (-equilateralTopVertex) := by
          have ha_eq : a = 1 - b := by linarith
          rw [ha_eq]; simp only [Complex.real_smul]; push_cast; ring
        rw [hw_eq]
        exact sq_eq_zero_iff.mp (hzeroC b ⟨hb, by linarith⟩)
    exact norm_eq_zero.mp hnorm0
  have hΨ_zero : EqOn Ψ 0 (closure equilateralTriangle) :=
    Complex.eqOn_closure_of_eqOn_frontier isBounded_equilateralTriangle
      ⟨hΨ_diff, hΨ_cont⟩ ⟨differentiableOn_const 0, continuousOn_const⟩ hbdry
  intro w hw
  have hFw : F w = cardyF w := sub_eq_zero.mp (hΨ_zero hw)
  have h1 := congrArg Complex.re hFw
  dsimp only [F, cardyF] at h1
  rw [re_smirnovCombo (hsum w hw), re_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC w)] at h1
  have h2 := congrArg (fun z ↦ (smirnovOmega ^ 2 * z).re) hFw
  dsimp only [F, cardyF] at h2
  rw [re_smirnovOmega_sq_mul_smirnovCombo (hsum w hw),
    re_smirnovOmega_sq_mul_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC w)] at h2
  have h3 := congrArg (fun z ↦ (smirnovOmega * z).re) hFw
  dsimp only [F, cardyF] at h3
  rw [re_smirnovOmega_mul_smirnovCombo (hsum w hw),
    re_smirnovOmega_mul_smirnovCombo (cardyHA_add_cardyHB_add_cardyHC w)] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Section 5: Impossibility of the Reversed (CW) Orientation -/

/-- **CW Orientation Exclusion**: no holomorphic combination `F = hA + ω hB + ω² hC` continuous on
`closure equilateralTriangle` can satisfy the reversed-orientation boundary values. -/
theorem cardy_impossible_cw {hA hB hC : ℂ → ℝ}
    (hA_cont : ContinuousOn hA (closure equilateralTriangle))
    (hB_cont : ContinuousOn hB (closure equilateralTriangle))
    (hC_cont : ContinuousOn hC (closure equilateralTriangle))
    (hF_diff : DifferentiableOn ℂ
      (fun w ↦ (hA w : ℂ) + smirnovOmega * (hB w : ℂ) + smirnovOmega ^ 2 * (hC w : ℂ))
      equilateralTriangle)
    (hsum : ∀ w ∈ closure equilateralTriangle, hA w + hB w + hC w = 1)
    (hC_nn : ∀ w ∈ closure equilateralTriangle, 0 ≤ hC w)
    (hsideA : ∀ w ∈ segment ℝ (0 : ℂ) 1, hC w = 0)
    (h0 : hA 0 = 0 ∧ hB 0 = 1 ∧ hC 0 = 0)
    (h1 : hA 1 = 1 ∧ hB 1 = 0 ∧ hC 1 = 0) : False := by
  let g : ℂ → ℂ := fun w ↦
    smirnovOmega * ((hA w : ℂ) + smirnovOmega * (hB w : ℂ) + smirnovOmega ^ 2 * (hC w : ℂ))
  have hg_diff : DifferentiableOn ℂ g equilateralTriangle :=
    (differentiableOn_const _).mul hF_diff
  have hg_cont : ContinuousOn g (closure equilateralTriangle) :=
    continuousOn_const.mul
      (((continuous_ofReal.comp_continuousOn hA_cont).add
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hB_cont))).add
        (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hC_cont)))
  have hg_cons : Complex.IsConservativeOn g equilateralTriangle := hg_diff.isConservativeOn
  have hg_re_ge : ∀ w ∈ closure equilateralTriangle, -(1 : ℝ) / 2 ≤ (g w).re := fun w hw ↦ by
    rw [re_smirnovOmega_mul_smirnovCombo (hsum w hw)]; linarith [hC_nn w hw]
  have hg_re_base : ∀ x ∈ Icc (0 : ℝ) 1, (g (x : ℂ)).re = -(1 : ℝ) / 2 := fun x hx ↦ by
    have hm : (x : ℂ) ∈ segment ℝ (0 : ℂ) 1 := by
      refine ⟨1 - x, x, sub_nonneg.mpr hx.2, hx.1, by ring, ?_⟩; simp [Complex.real_smul]
    have hcl : (x : ℂ) ∈ closure equilateralTriangle :=
      frontier_subset_closure
        (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr (Or.inl hm))
    rw [re_smirnovOmega_mul_smirnovCombo (hsum _ hcl), hsideA _ hm]; ring
  have hmono : ∀ a b : ℝ, 0 < a → a < b → b < 1 → (g (b : ℂ)).im ≤ (g (a : ℂ)).im := by
    intro a b ha hab hb
    set yMax : ℝ := min a (1 - b) * Real.sqrt 3 / 2
    have hyMax_pos : 0 < yMax := by
      have : 0 < min a (1 - b) := lt_min ha (by linarith)
      positivity
    have hint_le : ∀ y₁ : ℝ, 0 < y₁ → y₁ < yMax →
        ∫ y in (0 : ℝ)..y₁, ((g ((b : ℂ) + (y : ℂ) * I)).im -
          (g ((a : ℂ) + (y : ℂ) * I)).im) ≤ 0 := by
      intro y₁ hy₁_pos hy₁_lt
      have hrect_sub : ∀ y₀ : ℝ, 0 < y₀ → y₀ < y₁ →
          Complex.Rectangle ((a : ℂ) + (y₀ : ℂ) * I) ((b : ℂ) + (y₁ : ℂ) * I) ⊆
            equilateralTriangle := by
        intro y₀ hy₀ h01 u hu
        have hu_re : u.re ∈ Icc a b := by
          have : u.re ∈ uIcc a b := by simpa using hu.1
          rwa [uIcc_of_le hab.le] at this
        have hu_im : u.im ∈ Icc y₀ y₁ := by
          have : u.im ∈ uIcc y₀ y₁ := by simpa using hu.2
          rwa [uIcc_of_le h01.le] at this
        have hdiv : u.im / Real.sqrt 3 < min a (1 - b) := by
          rw [div_lt_iff₀ sqrt3_pos_su]
          have : y₁ < min a (1 - b) * Real.sqrt 3 := by dsimp only [yMax] at hy₁_lt; linarith
          linarith [hu_im.2]
        rw [mem_equilateralTriangle]
        exact ⟨lt_of_lt_of_le hy₀ hu_im.1,
          by linarith [hu_re.1, lt_of_lt_of_le hdiv (min_le_left _ _)],
          by linarith [hu_re.2, lt_of_lt_of_le hdiv (min_le_right _ _)]⟩
      have hrect_cl : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) y₁,
          (x : ℂ) + (y : ℂ) * I ∈ closure equilateralTriangle := by
        intro x hx y hy
        rw [closure_equilateralTriangle, Set.mem_ofPred_eq]
        simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          mul_one, sub_zero, zero_add, add_zero]
        have hdiv : y / Real.sqrt 3 ≤ min a (1 - b) := by
          rw [div_le_iff₀ sqrt3_pos_su]
          have : y₁ ≤ min a (1 - b) * Real.sqrt 3 := by dsimp only [yMax] at hy₁_lt; linarith
          linarith [hy.2]
        exact ⟨hy.1, by linarith [hx.1, le_trans hdiv (min_le_left _ _)],
          by linarith [hx.2, le_trans hdiv (min_le_right _ _)]⟩
      have hseq : ∀ n : ℕ,
          let y₀ : ℝ := y₁ / ((n : ℝ) + 2)
          (∫ y in y₀..y₁, ((g ((b : ℂ) + (y : ℂ) * I)).im - (g ((a : ℂ) + (y : ℂ) * I)).im)) =
            ∫ x in a..b, ((g ((x : ℂ) + (y₀ : ℂ) * I)).re - (g ((x : ℂ) + (y₁ : ℂ) * I)).re) := by
        intro n y₀
        have hy₀_pos : 0 < y₀ := by positivity
        have hy₀_lt : y₀ < y₁ := by
          dsimp only [y₀]; rw [div_lt_iff₀ (by positivity)]; nlinarith
        have hc := hg_cons ((a : ℂ) + (y₀ : ℂ) * I) ((b : ℂ) + (y₁ : ℂ) * I)
          (hrect_sub y₀ hy₀_pos hy₀_lt)
        rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq] at hc
        simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          mul_one, sub_zero, zero_add, add_zero, smul_eq_mul] at hc
        have hre := congrArg Complex.re hc
        simp only [sub_re, add_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, zero_re] at hre
        have hi_hor : ∀ y ∈ Icc (0 : ℝ) y₁,
            IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume a b := fun y hy ↦
          (hg_cont.comp (continuous_ofReal.add continuous_const).continuousOn
            (fun x hx ↦ hrect_cl x hx y hy)).intervalIntegrable_of_Icc hab.le
        have hi_ver : ∀ x ∈ Icc a b,
            IntervalIntegrable (fun y : ℝ ↦ g ((x : ℂ) + (y : ℂ) * I)) volume y₀ y₁ := fun x hx ↦
          (hg_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
            (fun (y : ℝ) (hy : y ∈ Icc y₀ y₁) ↦
              hrect_cl x hx y ⟨le_trans hy₀_pos.le hy.1, hy.2⟩)).intervalIntegrable_of_Icc hy₀_lt.le
        have hre_c : ∀ {f : ℝ → ℂ} {p q : ℝ}, IntervalIntegrable f volume p q →
            (∫ x in p..q, f x).re = ∫ x in p..q, (f x).re := fun hf ↦
          (Complex.reCLM.intervalIntegral_comp_comm hf).symm
        have him_c : ∀ {f : ℝ → ℂ} {p q : ℝ}, IntervalIntegrable f volume p q →
            (∫ x in p..q, f x).im = ∫ x in p..q, (f x).im := fun hf ↦
          (Complex.imCLM.intervalIntegral_comp_comm hf).symm
        rw [hre_c (hi_hor y₀ ⟨hy₀_pos.le, hy₀_lt.le⟩), hre_c (hi_hor y₁ ⟨hy₁_pos.le, le_rfl⟩),
          him_c (hi_ver b ⟨hab.le, le_rfl⟩), him_c (hi_ver a ⟨le_rfl, hab.le⟩)] at hre
        have hi_vb : IntervalIntegrable (fun y : ℝ ↦ (g ((b : ℂ) + (y : ℂ) * I)).im) volume y₀ y₁ :=
          (Complex.continuous_im.comp_continuousOn (hg_cont.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
            fun (y : ℝ) (hy : y ∈ Icc y₀ y₁) ↦
              hrect_cl b ⟨hab.le, le_rfl⟩ y ⟨le_trans hy₀_pos.le hy.1, hy.2⟩)
            |>.intervalIntegrable_of_Icc hy₀_lt.le)
        have hi_va : IntervalIntegrable (fun y : ℝ ↦ (g ((a : ℂ) + (y : ℂ) * I)).im) volume y₀ y₁ :=
          (Complex.continuous_im.comp_continuousOn (hg_cont.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
            fun (y : ℝ) (hy : y ∈ Icc y₀ y₁) ↦
              hrect_cl a ⟨le_rfl, hab.le⟩ y ⟨le_trans hy₀_pos.le hy.1, hy.2⟩)
            |>.intervalIntegrable_of_Icc hy₀_lt.le)
        have hi_h0 : IntervalIntegrable (fun x : ℝ ↦ (g ((x : ℂ) + (y₀ : ℂ) * I)).re) volume a b :=
          (Complex.continuous_re.comp_continuousOn (hg_cont.comp
            (continuous_ofReal.add continuous_const).continuousOn
            fun x hx ↦ hrect_cl x hx y₀ ⟨hy₀_pos.le, hy₀_lt.le⟩)
            |>.intervalIntegrable_of_Icc hab.le)
        have hi_h1 : IntervalIntegrable (fun x : ℝ ↦ (g ((x : ℂ) + (y₁ : ℂ) * I)).re) volume a b :=
          (Complex.continuous_re.comp_continuousOn (hg_cont.comp
            (continuous_ofReal.add continuous_const).continuousOn
            fun x hx ↦ hrect_cl x hx y₁ ⟨hy₁_pos.le, le_rfl⟩)
            |>.intervalIntegrable_of_Icc hab.le)
        rw [intervalIntegral.integral_sub hi_vb hi_va, intervalIntegral.integral_sub hi_h0 hi_h1]
        linarith
      have hy₀_tend : Tendsto (fun n : ℕ ↦ y₁ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        simpa [div_eq_mul_inv] using ht0.const_mul y₁
      have hLHS_tend : Tendsto (fun n : ℕ ↦
          ∫ y in (y₁ / ((n : ℝ) + 2))..y₁,
            ((g ((b : ℂ) + (y : ℂ) * I)).im - (g ((a : ℂ) + (y : ℂ) * I)).im))
          atTop (𝓝 (∫ y in (0 : ℝ)..y₁,
            ((g ((b : ℂ) + (y : ℂ) * I)).im - (g ((a : ℂ) + (y : ℂ) * I)).im))) := by
        let φ : ℝ → ℝ := fun y ↦ (g ((b : ℂ) + (y : ℂ) * I)).im - (g ((a : ℂ) + (y : ℂ) * I)).im
        have hφ_cont : ContinuousOn φ (Icc 0 y₁) :=
          (Complex.continuous_im.comp_continuousOn (hg_cont.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
            fun y hy ↦ hrect_cl b ⟨hab.le, le_rfl⟩ y hy)).sub
          (Complex.continuous_im.comp_continuousOn (hg_cont.comp
            (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
            fun y hy ↦ hrect_cl a ⟨le_rfl, hab.le⟩ y hy))
        have hsplit : ∀ n : ℕ, (∫ y in (y₁ / ((n : ℝ) + 2))..y₁, φ y) =
            (∫ y in (0 : ℝ)..y₁, φ y) - (∫ y in (0 : ℝ)..(y₁ / ((n : ℝ) + 2)), φ y) := by
          intro n
          have hy₀_nn : 0 ≤ y₁ / ((n : ℝ) + 2) := by positivity
          have hy₀_lt : y₁ / ((n : ℝ) + 2) < y₁ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            ((hφ_cont.mono (Icc_subset_Icc_right hy₀_lt.le)).intervalIntegrable_of_Icc
              (μ := volume) hy₀_nn)
            ((hφ_cont.mono (Icc_subset_Icc_left hy₀_nn)).intervalIntegrable_of_Icc
              (μ := volume) hy₀_lt.le)
          linarith
        have h0_lim : Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..(y₁ / ((n : ℝ) + 2)), φ y)
            atTop (𝓝 0) := by
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
          refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hy₀_tend.const_mul (max C 0))
          have hy₀_lt : y₁ / ((n : ℝ) + 2) < y₁ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0)
            (a := 0) (b := y₁ / ((n : ℝ) + 2)) (f := φ) fun y hy ↦ by
              rw [uIoc_of_le (by positivity)] at hy
              exact (hC y ⟨hy.1.le, le_trans hy.2 hy₀_lt.le⟩).trans (le_max_left _ _)
          simpa [abs_of_nonneg (show 0 ≤ y₁ / ((n : ℝ) + 2) by positivity)] using hbd
        simpa [φ] using (tendsto_const_nhds.sub h0_lim).congr (fun n ↦ (hsplit n).symm)
      have hRHS_tend : Tendsto (fun n : ℕ ↦
          ∫ x in a..b, ((g ((x : ℂ) + ((y₁ / ((n : ℝ) + 2) : ℝ) : ℂ) * I)).re -
            (g ((x : ℂ) + (y₁ : ℂ) * I)).re))
          atTop (𝓝 (∫ x in a..b, ((g (x : ℂ)).re - (g ((x : ℂ) + (y₁ : ℂ) * I)).re))) := by
        have hK_cpt := isBounded_equilateralTriangle.isCompact_closure
        obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hg_cont
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ 2 * max M 0) ?_ ?_ intervalIntegrable_const ?_
        · refine Eventually.of_forall fun n ↦ ?_
          have hy₀_lt : y₁ / ((n : ℝ) + 2) < y₁ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
          have hc_n : ContinuousOn (fun x : ℝ ↦
              (g ((x : ℂ) + ((y₁ / ((n : ℝ) + 2) : ℝ) : ℂ) * I)).re -
              (g ((x : ℂ) + (y₁ : ℂ) * I)).re) (Icc a b) :=
            (Complex.continuous_re.comp_continuousOn (hg_cont.comp
              (continuous_ofReal.add continuous_const).continuousOn
              fun x hx ↦ hrect_cl x hx _ ⟨by positivity, hy₀_lt.le⟩)).sub
            (Complex.continuous_re.comp_continuousOn (hg_cont.comp
              (continuous_ofReal.add continuous_const).continuousOn
              fun x hx ↦ hrect_cl x hx y₁ ⟨hy₁_pos.le, le_rfl⟩))
          exact (hc_n.aestronglyMeasurable measurableSet_Icc).mono_set
            (by rw [uIoc_of_le hab.le]; exact Ioc_subset_Icc_self)
        · refine Eventually.of_forall fun n ↦ ae_of_all _ fun x hx ↦ ?_
          rw [uIoc_of_le hab.le] at hx
          have hy₀_lt : y₁ / ((n : ℝ) + 2) < y₁ := by rw [div_lt_iff₀ (by positivity)]; nlinarith
          have h1 := (Complex.abs_re_le_norm _).trans
            ((hM _ (hrect_cl x (Ioc_subset_Icc_self hx) _ ⟨by positivity, hy₀_lt.le⟩)).trans
              (le_max_left M 0))
          have h2 := (Complex.abs_re_le_norm _).trans
            ((hM _ (hrect_cl x (Ioc_subset_Icc_self hx) y₁ ⟨hy₁_pos.le, le_rfl⟩)).trans
              (le_max_left M 0))
          calc ‖(g ((x : ℂ) + ((y₁ / ((n : ℝ) + 2) : ℝ) : ℂ) * I)).re -
                (g ((x : ℂ) + (y₁ : ℂ) * I)).re‖
              ≤ ‖(g ((x : ℂ) + ((y₁ / ((n : ℝ) + 2) : ℝ) : ℂ) * I)).re‖ +
                ‖(g ((x : ℂ) + (y₁ : ℂ) * I)).re‖ := norm_sub_le _ _
            _ ≤ max M 0 + max M 0 := by simpa [Real.norm_eq_abs] using add_le_add h1 h2
            _ = 2 * max M 0 := by ring
        · refine ae_of_all _ fun x hx ↦ ?_
          rw [uIoc_of_le hab.le] at hx
          have hx_cl : (x : ℂ) ∈ closure equilateralTriangle := by
            simpa using hrect_cl x (Ioc_subset_Icc_self hx) 0 ⟨le_rfl, hy₁_pos.le⟩
          have hpt : Tendsto (fun n : ℕ ↦ (x : ℂ) + ((y₁ / ((n : ℝ) + 2) : ℝ) : ℂ) * I)
              atTop (𝓝 (x : ℂ)) := by
            have hy_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hy₀_tend
            simpa using tendsto_const_nhds.add (hy_c.mul tendsto_const_nhds)
          have hgt := (hg_cont _ hx_cl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt
              (Eventually.of_forall fun n ↦ hrect_cl x (Ioc_subset_Icc_self hx) _
                ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩))
          exact (Complex.continuous_re.continuousAt.tendsto.comp hgt).sub tendsto_const_nhds
      have hlim_eq := tendsto_nhds_unique (hLHS_tend.congr hseq) hRHS_tend
      rw [hlim_eq]
      have hneg : 0 ≤ -(∫ x in a..b, ((g (x : ℂ)).re - (g ((x : ℂ) + (y₁ : ℂ) * I)).re)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg hab.le fun x hx ↦ by
          rw [hg_re_base x ⟨le_trans ha.le hx.1, le_trans hx.2 hb.le⟩]
          linarith [hg_re_ge _ (hrect_cl x hx y₁ ⟨hy₁_pos.le, le_rfl⟩)]
      linarith
    let ψ : ℝ → ℝ := fun y ↦ (g ((b : ℂ) + (y : ℂ) * I)).im - (g ((a : ℂ) + (y : ℂ) * I)).im
    have hψ_cont : ContinuousOn ψ (Icc 0 (yMax / 2)) := by
      have hrect_cl' : ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) (yMax / 2),
          (x : ℂ) + (y : ℂ) * I ∈ closure equilateralTriangle := by
        intro x hx y hy
        rw [closure_equilateralTriangle, Set.mem_ofPred_eq]
        simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
          mul_one, sub_zero, zero_add, add_zero]
        have hdiv : y / Real.sqrt 3 ≤ min a (1 - b) := by
          rw [div_le_iff₀ sqrt3_pos_su]; dsimp only [yMax] at hy hyMax_pos
          linarith [hy.2, hyMax_pos]
        exact ⟨hy.1, by linarith [hx.1, le_trans hdiv (min_le_left _ _)],
          by linarith [hx.2, le_trans hdiv (min_le_right _ _)]⟩
      exact (Complex.continuous_im.comp_continuousOn (hg_cont.comp
        (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy ↦ hrect_cl' b ⟨hab.le, le_rfl⟩ y hy)).sub
        (Complex.continuous_im.comp_continuousOn (hg_cont.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy ↦ hrect_cl' a ⟨le_rfl, hab.le⟩ y hy))
    by_contra hlt
    push Not at hlt
    have hψ0 : 0 < ψ 0 := by dsimp only [ψ]; simp; linarith
    have hnear : ∀ᶠ y in 𝓝[≥] (0 : ℝ), ψ 0 / 2 < ψ y := by
      have hc0 : ContinuousWithinAt ψ (Icc 0 (yMax / 2)) 0 := hψ_cont 0 ⟨le_rfl, by positivity⟩
      have hev := hc0.tendsto.eventually (Ioi_mem_nhds (half_lt_self hψ0))
      rw [eventually_nhdsWithin_iff] at hev ⊢
      filter_upwards [hev, Iio_mem_nhds (half_pos hyMax_pos)] with y hy hy2 hy0
      exact hy ⟨hy0, hy2.le⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
    obtain ⟨δ, hδ_pos, hδ⟩ := hnear
    set y₁ : ℝ := min (δ / 2) (yMax / 2)
    have hy₁_pos : 0 < y₁ := lt_min (half_pos hδ_pos) (half_pos hyMax_pos)
    have hy₁_lt : y₁ < yMax := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hyMax_pos)
    have hpos_int : 0 < ∫ y in (0 : ℝ)..y₁, ψ y := by
      have hlb : (ψ 0 / 2) * y₁ ≤ ∫ y in (0 : ℝ)..y₁, ψ y := by
        calc (ψ 0 / 2) * y₁ = ∫ _ in (0 : ℝ)..y₁, (ψ 0 / 2) := by simp; ring
          _ ≤ ∫ y in (0 : ℝ)..y₁, ψ y := intervalIntegral.integral_mono_on hy₁_pos.le
              intervalIntegrable_const
              ((hψ_cont.mono (Icc_subset_Icc_right (min_le_right _ _))).intervalIntegrable_of_Icc
                hy₁_pos.le)
              fun y hy ↦ (hδ (by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
                exact lt_of_le_of_lt hy.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)))
                hy.1).le
      linarith [mul_pos (half_pos hψ0) hy₁_pos]
    linarith [hint_le y₁ hy₁_pos hy₁_lt]
  have hg_base_cont : ContinuousOn (fun t : ℝ ↦ (g (t : ℂ)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn (hg_cont.comp continuous_ofReal.continuousOn
      fun t ht ↦ frontier_subset_closure
        (PaperLib.Probability.mem_frontier_equilateralTriangle_iff.mpr
          (Or.inl ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, by simp [Complex.real_smul]⟩)))
  have hta : Tendsto (fun n : ℕ ↦ (g (((1 / ((n : ℝ) + 3) : ℝ) : ℂ))).im)
      atTop (𝓝 ((g 0).im)) := by
    have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring
    have hcomp := (hg_base_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (Eventually.of_forall fun n ↦
          ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩))
    simpa [Function.comp_def] using hcomp
  have htb : Tendsto (fun n : ℕ ↦ (g (((1 - 1 / ((n : ℝ) + 3) : ℝ) : ℂ))).im)
      atTop (𝓝 ((g 1).im)) := by
    have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝 1) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring
      simpa using tendsto_const_nhds.sub ht0
    have hcomp := (hg_base_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
        (Eventually.of_forall fun n ↦ ⟨by rw [sub_nonneg, div_le_one (by positivity)]; linarith,
          by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩))
    simpa [Function.comp_def] using hcomp
  have hle_lim : (g 1).im ≤ (g 0).im :=
    le_of_tendsto_of_tendsto htb hta (Eventually.of_forall fun n ↦ hmono _ _ (by positivity)
      (by
        have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hlt : (2 : ℝ) / ((n : ℝ) + 3) < 1 := by rw [div_lt_one hpos]; linarith
        linarith [show (2 : ℝ) / ((n : ℝ) + 3) = 1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 3) by ring])
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]))
  have hg0 : (g 0).im = -(Real.sqrt 3 / 2) := by
    simp [g, h0.1, h0.2.1, h0.2.2, Complex.mul_im, re_smirnovOmega, im_smirnovOmega]; ring
  have hg1 : (g 1).im = Real.sqrt 3 / 2 := by
    simp [g, h1.1, h1.2.1, h1.2.2, im_smirnovOmega]
  linarith [sqrt3_pos_su]

/-! ### Section 6: Real-Valued Holomorphic Constancy and Conformal Inverse Holomorphy -/

/-- A real-valued holomorphic function on a connected open set in `ℂ` is constant. -/
theorem real_valued_holomorphic_const {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {G : ℂ → ℝ}
    (hG : DifferentiableOn ℂ (fun z ↦ (G z : ℂ)) Ω) :
    ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, G z₁ = G z₂ := by
  have hderiv0 : ∀ z ∈ Ω, deriv (fun w ↦ (G w : ℂ)) z = 0 := by
    intro z hz
    have hd : HasDerivAt (fun w ↦ (G w : ℂ)) (deriv (fun w ↦ (G w : ℂ)) z) z :=
      (hG.differentiableAt (hΩ_open.mem_nhds hz)).hasDerivAt
    set c := deriv (fun w ↦ (G w : ℂ)) z
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    have h0_ofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hre_dir : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0_ofReal
        (eventually_nhdsWithin_of_forall fun t ht ↦ Complex.ofReal_ne_zero.mpr ht)
    have him_dir : Tendsto (fun t : ℝ ↦ (t : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using h0_ofReal.mul (tendsto_const_nhds (x := I)))
        (eventually_nhdsWithin_of_forall fun t ht ↦
          mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero)
    have hc_im0 : c.im = 0 := by
      have ht := Complex.continuous_im.continuousAt.tendsto.comp (hd.comp hre_dir)
      have h0 : (fun t : ℝ ↦ (((t : ℂ)⁻¹ • ((G (z + (t : ℂ)) : ℂ) - (G z : ℂ)))).im) =
          fun _ ↦ 0 := by
        ext t
        have heq : (t : ℂ)⁻¹ • ((G (z + (t : ℂ)) : ℂ) - (G z : ℂ)) =
            (((t⁻¹ * (G (z + (t : ℂ)) - G z) : ℝ) : ℂ)) := by
          simp [smul_eq_mul]
        rw [heq]; simp
      exact tendsto_nhds_unique (ht.congr (fun t ↦ congrFun h0 t)) tendsto_const_nhds
    have hc_re0 : c.re = 0 := by
      have ht := Complex.continuous_re.continuousAt.tendsto.comp (hd.comp him_dir)
      have h0 : (fun t : ℝ ↦ ((((t : ℂ) * I)⁻¹ •
          ((G (z + (t : ℂ) * I) : ℂ) - (G z : ℂ)))).re) = fun _ ↦ 0 := by
        ext t
        have heq : ((t : ℂ) * I)⁻¹ • ((G (z + (t : ℂ) * I) : ℂ) - (G z : ℂ)) =
            (((-(t⁻¹ * (G (z + (t : ℂ) * I) - G z)) : ℝ) : ℂ) * I) := by
          simp only [smul_eq_mul, mul_inv, inv_I, ofReal_neg, ofReal_mul, ofReal_inv, ofReal_sub]
          ring
        rw [heq]; simp
      exact tendsto_nhds_unique (ht.congr (fun t ↦ congrFun h0 t)) tendsto_const_nhds
    exact Complex.ext hc_re0 hc_im0
  intro z₁ hz₁ z₂ hz₂
  let U₁ : Set ℂ := {z ∈ Ω | G z = G z₁}
  let U₂ : Set ℂ := {z ∈ Ω | G z ≠ G z₁}
  have hG_cont : ContinuousOn G Ω := by
    have h := Complex.continuous_re.comp_continuousOn hG.continuousOn
    exact h.congr fun z _ ↦ by simp
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hz.1
    refine ⟨r, hr, fun w hw ↦ ⟨hball hw, ?_⟩⟩
    have hconst : (G w : ℂ) = (G z : ℂ) :=
      (convex_ball z r).is_const_of_fderivWithin_eq_zero (hG.mono hball)
        (fun u hu ↦ by
          have hd0 : deriv (fun v ↦ (G v : ℂ)) u = 0 := hderiv0 u (hball hu)
          have hda : DifferentiableAt ℂ (fun v ↦ (G v : ℂ)) u :=
            hG.differentiableAt (hΩ_open.mem_nhds (hball hu))
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hu) hda]
          ext; simp [hd0])
        hw (Metric.mem_ball_self hr)
    exact (Complex.ofReal_injective hconst).trans hz.2
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hc : ContinuousAt G z := hG_cont.continuousAt (hΩ_open.mem_nhds hz.1)
    have hne_mem : {w : ℂ | G w ≠ G z₁} ∈ 𝓝 z :=
      hc.eventually (isOpen_ne.mem_nhds hz.2)
    obtain ⟨r, hr, hsub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ_open.mem_nhds hz.1) hne_mem)
    exact ⟨r, hr, fun w hw ↦ hsub hw⟩
  have hcover : Ω ⊆ U₁ ∪ U₂ := fun z hz ↦ by
    by_cases h : G z = G z₁
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hdisj : (Ω ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨z, _, h1, h2⟩; exact h2.2 h1.2
  have hsub1 : Ω ⊆ U₁ := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨w, hwΩ, hw1⟩ := hnot
    have hw2 : w ∈ U₂ := (hcover hwΩ).resolve_left hw1
    exact hdisj (hΩ_conn U₁ U₂ hU₁_open hU₂_open hcover ⟨z₁, hz₁, hz₁, rfl⟩ ⟨w, hwΩ, hw2⟩)
  exact (hsub1 hz₂).2.symm

/-- For any `CardyChart`, the inverse conformal map `S.φInv` is holomorphic on
`equilateralTriangle`. -/
theorem CardyChart.differentiableOn_φInv (S : CardyChart) :
    DifferentiableOn ℂ S.φInv equilateralTriangle := by
  have hinv : DifferentiableOn ℂ (Function.invFunOn S.φ S.Ω) (S.φ '' S.Ω) :=
    DifferentiableOn.invFunOn S.hφ_diff S.hΩ.isOpen S.hφ_bij.injOn
  rw [S.hφ_bij.image_eq] at hinv
  refine hinv.congr fun w hw ↦ ?_
  have hw_mem : S.φInv w ∈ S.Ω := S.φInv_mapsTo_interior hw
  calc S.φInv w = Function.invFunOn S.φ S.Ω (S.φ (S.φInv w)) :=
        (S.hφ_bij.injOn.leftInvOn_invFunOn hw_mem).symm
    _ = Function.invFunOn S.φ S.Ω w := by rw [S.φ_φInv (subset_closure hw)]

end ProbabilityTheory
