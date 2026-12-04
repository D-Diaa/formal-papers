module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.InnerFunctionRegularity.FinePolarGrid
public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cauchy Integral Formula on Polar Rectangles

Proves the Cauchy–Goursat vanishing theorem and the higher-order Cauchy integral formula for
iterated derivatives on closed polar rectangles `Complex.garnettPolarBox r₁ r₂ θ₁ θ₂` via
logarithmic pullback to Euclidean rectangles under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.InnerFunctionRegularity.subarcIntegral`: oriented contour integral along a
  radial segment or circular arc (`Complex.DiskCarlesonSubarc`).
- `PaperLib.Analysis.InnerFunctionRegularity.polarBoxBoundaryIntegral`: counterclockwise boundary
  integral around a polar rectangle `[r₁, r₂] × [θ₁, θ₂]`.
- `PaperLib.Analysis.InnerFunctionRegularity.openPolarBox`: strict interior
  `{r e^{iθ} : r ∈ (r₁, r₂), θ ∈ (θ₁, θ₂)}` of a polar rectangle.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.isOpen_openPolarBox`: openness of `openPolarBox`.
- `PaperLib.Analysis.InnerFunctionRegularity.polarBoxBoundaryIntegral_eq_zero`: Cauchy–Goursat
  vanishing for `Ψ w / (w - z) ^ (m + 1)` when `z ∉ garnettPolarBox r₁ r₂ θ₁ θ₂`.
- `PaperLib.Analysis.InnerFunctionRegularity.polarBoxBoundaryIntegral_cauchy_iteratedDeriv`:
  Cauchy integral formula for `iteratedDeriv m Ψ z` when `z ∈ openPolarBox r₁ r₂ θ₁ θ₂`.

## References

- L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill, 1979, Chapter 4.
- J. B. Garnett, *Bounded Analytic Functions*, Revised 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Chapter VIII.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped Interval

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Oriented contour integral along a radial segment or circular arc. -/
@[expose] noncomputable def subarcIntegral (s : DiskCarlesonSubarc) (g : ℂ → ℂ) : ℂ :=
  match s with
  | .radial r₁ r₂ θ =>
      ∫ r in r₁..r₂,
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)
  | .circular r θ₁ θ₂ =>
      ∫ θ in θ₁..θ₂,
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

/-- Counterclockwise boundary integral of `g` around the polar box `[r₁, r₂] × [θ₁, θ₂]`. -/
@[expose] noncomputable def polarBoxBoundaryIntegral (r₁ r₂ θ₁ θ₂ : ℝ) (g : ℂ → ℂ) : ℂ :=
  subarcIntegral (.radial r₁ r₂ θ₁) g - subarcIntegral (.radial r₁ r₂ θ₂) g +
    subarcIntegral (.circular r₂ θ₁ θ₂) g - subarcIntegral (.circular r₁ θ₁ θ₂) g

/-- Open polar box `{r e^{iθ} : r ∈ (r₁, r₂), θ ∈ (θ₁, θ₂)}`. -/
@[expose] noncomputable def openPolarBox (r₁ r₂ θ₁ θ₂ : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
    (Ioo r₁ r₂ ×ˢ Ioo θ₁ θ₂)

/-- Formula for `subarcIntegral` along a radial segment. -/
lemma subarcIntegral_radial (r₁ r₂ θ : ℝ) (g : ℂ → ℂ) :
    subarcIntegral (.radial r₁ r₂ θ) g =
      ∫ r in r₁..r₂,
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) :=
  rfl

/-- Formula for `subarcIntegral` along a circular arc. -/
lemma subarcIntegral_circular (r θ₁ θ₂ : ℝ) (g : ℂ → ℂ) :
    subarcIntegral (.circular r θ₁ θ₂) g =
      ∫ θ in θ₁..θ₂,
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
  rfl

/-- The subarc integral of the zero function vanishes. -/
@[simp] lemma subarcIntegral_zero (s : DiskCarlesonSubarc) :
    subarcIntegral s 0 = 0 := by
  cases s <;> simp [subarcIntegral]

/-- Expansion of `polarBoxBoundaryIntegral` into its four subarc integrals. -/
lemma polarBoxBoundaryIntegral_eq (r₁ r₂ θ₁ θ₂ : ℝ) (g : ℂ → ℂ) :
    polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ g =
      subarcIntegral (.radial r₁ r₂ θ₁) g - subarcIntegral (.radial r₁ r₂ θ₂) g +
        subarcIntegral (.circular r₂ θ₁ θ₂) g - subarcIntegral (.circular r₁ θ₁ θ₂) g :=
  rfl

/-- The polar-box boundary integral of the zero function vanishes. -/
@[simp] lemma polarBoxBoundaryIntegral_zero (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ 0 = 0 := by
  simp [polarBoxBoundaryIntegral]

/-- Counterclockwise boundary integral of `F` around the Euclidean rectangle `[a, b] × [c, d]`. -/
private noncomputable def rectBoundaryIntegral (a b c d : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ x in a..b, F ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x in a..b, F ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I * (∫ y in c..d, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y in c..d, F ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {a b c d : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F ([[a, b]] ×ℂ [[c, d]])) :
    rectBoundaryIntegral a b c d F = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, c⟩ ⟨b, d⟩ hF
  simpa [rectBoundaryIntegral, smul_eq_mul] using h

private lemma integral_odd_div_sq_add (δ : ℝ) :
    ∫ x in (-δ)..δ, x / (x ^ 2 + δ ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -δ) (b := δ)
    (f := fun x : ℝ ↦ x / (x ^ 2 + δ ^ 2))
  simp only [neg_neg, neg_sq, neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma integral_const_div_sq_add {δ : ℝ} (hδ : 0 < δ) :
    ∫ x in (-δ)..δ, δ / (x ^ 2 + δ ^ 2) = Real.pi / 2 := by
  have hderiv : ∀ x ∈ [[(-δ), δ]],
      HasDerivAt (fun t : ℝ ↦ Real.arctan (t / δ)) (δ / (x ^ 2 + δ ^ 2)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / δ) (1 / δ) x := (hasDerivAt_id x).div_const δ
    have h2 := (Real.hasDerivAt_arctan (x / δ)).comp x h1
    refine h2.congr_deriv ?_
    have hpos : x ^ 2 + δ ^ 2 ≠ 0 := by positivity
    field_simp [hδ.ne', hpos]
    ring
  have hcont : ContinuousOn (fun x : ℝ ↦ δ / (x ^ 2 + δ ^ 2)) [[(-δ), δ]] :=
    continuousOn_const.div (by fun_prop) fun x _ ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    div_self hδ.ne', neg_div, div_self hδ.ne', Real.arctan_neg, Real.arctan_one]
  ring

private lemma rectBoundaryIntegral_inv_square {δ : ℝ} (hδ : 0 < δ) :
    rectBoundaryIntegral (-δ) δ (-δ) δ (fun v ↦ v⁻¹) = 2 * Real.pi * Complex.I := by
  have hden : ∀ x : ℝ, (x ^ 2 + δ ^ 2 : ℝ) ≠ 0 := fun x ↦ by positivity
  have hbot : ∀ x : ℝ, ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)⁻¹ =
      ((x / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) + ((δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) * Complex.I := fun x ↦ by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_re]
      field_simp [hden x]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im]
      field_simp [hden x]
      ring
  have htop : ∀ x : ℝ, ((x : ℂ) + (δ : ℂ) * Complex.I)⁻¹ =
      ((x / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) - ((δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) * Complex.I := fun x ↦ by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_re]
      field_simp [hden x]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_im]
      field_simp [hden x]
      ring
  have hright : ∀ y : ℝ, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((δ / (y ^ 2 + δ ^ 2) : ℝ) : ℂ) - ((y / (y ^ 2 + δ ^ 2) : ℝ) : ℂ) * Complex.I := fun y ↦ by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_re]
      field_simp [hden y]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
        Complex.one_im]
      field_simp [hden y]
      ring
  have hleft : ∀ y : ℝ, (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      -((δ / (y ^ 2 + δ ^ 2) : ℝ) : ℂ) - ((y / (y ^ 2 + δ ^ 2) : ℝ) : ℂ) * Complex.I := fun y ↦ by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im, Complex.one_re]
      field_simp [hden y]
      ring
    · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.sub_im, Complex.neg_im, Complex.one_im]
      field_simp [hden y]
      ring
  have hint_odd : IntervalIntegrable (fun x : ℝ ↦ ((x / (x ^ 2 + δ ^ 2) : ℝ) : ℂ))
      volume (-δ) δ := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun x ↦ hden x)
  have hint_even : IntervalIntegrable (fun x : ℝ ↦ ((δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ))
      volume (-δ) δ := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun x ↦ hden x)
  have hI_odd : ∫ x in (-δ)..δ, ((x / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_odd_div_sq_add δ, Complex.ofReal_zero]
  have hI_even : ∫ x in (-δ)..δ, ((δ / (x ^ 2 + δ ^ 2) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, integral_const_div_sq_add hδ]
  have hint_even_neg : IntervalIntegrable (fun y : ℝ ↦ -((δ / (y ^ 2 + δ ^ 2) : ℝ) : ℂ))
      volume (-δ) δ := hint_even.neg
  unfold rectBoundaryIntegral
  simp_rw [hbot, htop, hright, hleft]
  rw [intervalIntegral.integral_add hint_odd (hint_even.mul_const Complex.I),
    intervalIntegral.integral_sub hint_odd (hint_even.mul_const Complex.I),
    intervalIntegral.integral_sub hint_even (hint_odd.mul_const Complex.I),
    intervalIntegral.integral_sub hint_even_neg (hint_odd.mul_const Complex.I),
    intervalIntegral.integral_neg,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    hI_odd, hI_even]
  push_cast
  ring

private lemma rectBoundaryIntegral_subdivide_x {a m b c d : ℝ} {F : ℂ → ℂ}
    (hbot : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (c : ℂ) * Complex.I)) volume a m ∧
      IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (c : ℂ) * Complex.I)) volume m b)
    (htop : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (d : ℂ) * Complex.I)) volume a m ∧
      IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (d : ℂ) * Complex.I)) volume m b) :
    rectBoundaryIntegral a b c d F =
      rectBoundaryIntegral a m c d F + rectBoundaryIntegral m b c d F := by
  unfold rectBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hbot.1 hbot.2,
    ← intervalIntegral.integral_add_adjacent_intervals htop.1 htop.2]
  ring

private lemma rectBoundaryIntegral_subdivide_y {a b c m d : ℝ} {F : ℂ → ℂ}
    (hright : IntervalIntegrable (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I)) volume c m ∧
      IntervalIntegrable (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I)) volume m d)
    (hleft : IntervalIntegrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * Complex.I)) volume c m ∧
      IntervalIntegrable (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * Complex.I)) volume m d) :
    rectBoundaryIntegral a b c d F =
      rectBoundaryIntegral a b c m F + rectBoundaryIntegral a b m d F := by
  unfold rectBoundaryIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals hright.1 hright.2,
    ← intervalIntegral.integral_add_adjacent_intervals hleft.1 hleft.2]
  ring

private lemma rectBoundaryIntegral_eq_square {a b c d x₀ y₀ δ : ℝ} {F : ℂ → ℂ}
    (hax : a < x₀ - δ) (hxb : x₀ + δ < b) (hcy : c < y₀ - δ) (hyd : y₀ + δ < d) (hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (([[a, b]] ×ℂ [[c, d]]) \ {⟨x₀, y₀⟩})) :
    rectBoundaryIntegral a b c d F =
      rectBoundaryIntegral (x₀ - δ) (x₀ + δ) (y₀ - δ) (y₀ + δ) F := by
  have hab : a ≤ b := by linarith
  have hcd : c ≤ d := by linarith
  have hcont_seg : ∀ (x₁ x₂ y₁ y₂ : ℝ),
      a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → c ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ d →
      ⟨x₀, y₀⟩ ∉ ([[x₁, x₂]] ×ℂ [[y₁, y₂]]) →
      DifferentiableOn ℂ F ([[x₁, x₂]] ×ℂ [[y₁, y₂]]) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₁₂ hx₂ hy₁ hy₁₂ hy₂ hnot
    refine hF.mono fun u hu ↦ ⟨⟨?_, ?_⟩, fun heq ↦ hnot (heq ▸ hu)⟩
    · rw [uIcc_of_le hab]; rw [uIcc_of_le hx₁₂] at hu
      exact ⟨hx₁.trans hu.1.1, hu.1.2.trans hx₂⟩
    · rw [uIcc_of_le hcd]; rw [uIcc_of_le hy₁₂] at hu
      exact ⟨hy₁.trans hu.2.1, hu.2.2.trans hy₂⟩
  have hL : DifferentiableOn ℂ F ([[a, x₀ - δ]] ×ℂ [[c, d]]) :=
    hcont_seg a (x₀ - δ) c d le_rfl hax.le (by linarith) le_rfl hcd le_rfl fun h ↦ by
      rw [mem_reProdIm, uIcc_of_le hax.le] at h; linarith [h.1.2]
  have hR : DifferentiableOn ℂ F ([[x₀ + δ, b]] ×ℂ [[c, d]]) :=
    hcont_seg (x₀ + δ) b c d (by linarith) hxb.le le_rfl le_rfl hcd le_rfl fun h ↦ by
      rw [mem_reProdIm, uIcc_of_le hxb.le] at h; linarith [h.1.1]
  have hB : DifferentiableOn ℂ F ([[x₀ - δ, x₀ + δ]] ×ℂ [[c, y₀ - δ]]) :=
    hcont_seg (x₀ - δ) (x₀ + δ) c (y₀ - δ) hax.le (by linarith) hxb.le le_rfl hcy.le
      (by linarith) fun h ↦ by
        rw [mem_reProdIm, uIcc_of_le hcy.le] at h; linarith [h.2.2]
  have hT : DifferentiableOn ℂ F ([[x₀ - δ, x₀ + δ]] ×ℂ [[y₀ + δ, d]]) :=
    hcont_seg (x₀ - δ) (x₀ + δ) (y₀ + δ) d hax.le (by linarith) hxb.le (by linarith) hyd.le
      le_rfl fun h ↦ by
        rw [mem_reProdIm, uIcc_of_le hyd.le] at h; linarith [h.2.1]
  have hint_horiz : ∀ (x₁ x₂ y : ℝ), a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → y ∈ [[c, d]] → y ≠ y₀ →
      IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₁ x₂ := by
    intro x₁ x₂ y hx₁ hx₁₂ hx₂ hy hne
    have hdiff : DifferentiableOn ℂ F ([[x₁, x₂]] ×ℂ [[y, y]]) := by
      refine hF.mono fun u hu ↦ ⟨⟨?_, ?_⟩, fun heq ↦ hne ?_⟩
      · rw [uIcc_of_le hab]; rw [uIcc_of_le hx₁₂] at hu
        exact ⟨hx₁.trans hu.1.1, hu.1.2.trans hx₂⟩
      · rw [mem_reProdIm, uIcc_self] at hu; change u.im ∈ [[c, d]]; rw [hu.2]; exact hy
      · have := congrArg Complex.im heq
        rw [mem_reProdIm, uIcc_self] at hu; exact hu.2.symm.trans this
    exact (hdiff.continuousOn.comp (by fun_prop) fun x hx ↦ by
      simp [mem_reProdIm, hx]).intervalIntegrable
  have hint_vert : ∀ (x y₁ y₂ : ℝ), x ∈ [[a, b]] → x ≠ x₀ → c ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ d →
      IntervalIntegrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂ := by
    intro x y₁ y₂ hx hne hy₁ hy₁₂ hy₂
    have hdiff : DifferentiableOn ℂ F ([[x, x]] ×ℂ [[y₁, y₂]]) := by
      refine hF.mono fun u hu ↦ ⟨⟨?_, ?_⟩, fun heq ↦ hne ?_⟩
      · rw [mem_reProdIm, uIcc_self] at hu; change u.re ∈ [[a, b]]; rw [hu.1]; exact hx
      · rw [uIcc_of_le hcd]; rw [uIcc_of_le hy₁₂] at hu
        exact ⟨hy₁.trans hu.2.1, hu.2.2.trans hy₂⟩
      · have := congrArg Complex.re heq
        rw [mem_reProdIm, uIcc_self] at hu; exact hu.1.symm.trans this
    exact (hdiff.continuousOn.comp (by fun_prop) fun y hy ↦ by
      simp [mem_reProdIm, hy]).intervalIntegrable
  have h1 := rectBoundaryIntegral_subdivide_x (a := a) (m := x₀ - δ) (b := b) (c := c) (d := d)
    (F := F)
    ⟨hint_horiz a (x₀ - δ) c le_rfl hax.le (by linarith) left_mem_uIcc (by linarith),
     hint_horiz (x₀ - δ) b c hax.le (by linarith) le_rfl left_mem_uIcc (by linarith)⟩
    ⟨hint_horiz a (x₀ - δ) d le_rfl hax.le (by linarith) right_mem_uIcc (by linarith),
     hint_horiz (x₀ - δ) b d hax.le (by linarith) le_rfl right_mem_uIcc (by linarith)⟩
  have h2 := rectBoundaryIntegral_subdivide_x (a := x₀ - δ) (m := x₀ + δ) (b := b) (c := c) (d := d)
    (F := F)
    ⟨hint_horiz (x₀ - δ) (x₀ + δ) c hax.le (by linarith) hxb.le left_mem_uIcc (by linarith),
     hint_horiz (x₀ + δ) b c (by linarith) hxb.le le_rfl left_mem_uIcc (by linarith)⟩
    ⟨hint_horiz (x₀ - δ) (x₀ + δ) d hax.le (by linarith) hxb.le right_mem_uIcc (by linarith),
     hint_horiz (x₀ + δ) b d (by linarith) hxb.le le_rfl right_mem_uIcc (by linarith)⟩
  have hxm_mem : x₀ - δ ∈ [[a, b]] := by rw [uIcc_of_le hab]; exact ⟨hax.le, by linarith⟩
  have hxp_mem : x₀ + δ ∈ [[a, b]] := by rw [uIcc_of_le hab]; exact ⟨by linarith, hxb.le⟩
  have h3 := rectBoundaryIntegral_subdivide_y (a := x₀ - δ) (b := x₀ + δ) (c := c) (m := y₀ - δ)
    (d := d) (F := F)
    ⟨hint_vert (x₀ + δ) c (y₀ - δ) hxp_mem (by linarith) le_rfl hcy.le (by linarith),
     hint_vert (x₀ + δ) (y₀ - δ) d hxp_mem (by linarith) hcy.le (by linarith) le_rfl⟩
    ⟨hint_vert (x₀ - δ) c (y₀ - δ) hxm_mem (by linarith) le_rfl hcy.le (by linarith),
     hint_vert (x₀ - δ) (y₀ - δ) d hxm_mem (by linarith) hcy.le (by linarith) le_rfl⟩
  have h4 := rectBoundaryIntegral_subdivide_y (a := x₀ - δ) (b := x₀ + δ) (c := y₀ - δ)
    (m := y₀ + δ) (d := d) (F := F)
    ⟨hint_vert (x₀ + δ) (y₀ - δ) (y₀ + δ) hxp_mem (by linarith) hcy.le (by linarith) hyd.le,
     hint_vert (x₀ + δ) (y₀ + δ) d hxp_mem (by linarith) (by linarith) hyd.le le_rfl⟩
    ⟨hint_vert (x₀ - δ) (y₀ - δ) (y₀ + δ) hxm_mem (by linarith) hcy.le (by linarith) hyd.le,
     hint_vert (x₀ - δ) (y₀ + δ) d hxm_mem (by linarith) (by linarith) hyd.le le_rfl⟩
  rw [h1, h2, h3, h4,
    rectBoundaryIntegral_eq_zero_of_differentiableOn hL,
    rectBoundaryIntegral_eq_zero_of_differentiableOn hR,
    rectBoundaryIntegral_eq_zero_of_differentiableOn hB,
    rectBoundaryIntegral_eq_zero_of_differentiableOn hT]
  ring

private lemma rectBoundaryIntegral_cauchy_zero {a b c d x₀ y₀ : ℝ} {Ψ : ℂ → ℂ}
    (hax : a < x₀) (hxb : x₀ < b) (hcy : c < y₀) (hyd : y₀ < d) (hspan : d - c < 2 * Real.pi)
    (hΨ : DifferentiableOn ℂ Ψ (Complex.exp '' ([[a, b]] ×ℂ [[c, d]]))) :
    rectBoundaryIntegral a b c d
      (fun u ↦ Ψ (Complex.exp u) * Complex.exp u /
        (Complex.exp u - Complex.exp ⟨x₀, y₀⟩)) =
      2 * Real.pi * Complex.I * Ψ (Complex.exp ⟨x₀, y₀⟩) := by
  set u₀ : ℂ := ⟨x₀, y₀⟩
  set z₀ : ℂ := Complex.exp u₀
  set F : ℂ → ℂ := fun u ↦ Ψ (Complex.exp u) * Complex.exp u / (Complex.exp u - z₀)
  have hab : a ≤ b := (hax.trans hxb).le
  have hcd : c ≤ d := (hcy.trans hyd).le
  have hu₀_mem : u₀ ∈ [[a, b]] ×ℂ [[c, d]] := by
    rw [mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
    exact ⟨⟨hax.le, hxb.le⟩, ⟨hcy.le, hyd.le⟩⟩
  have hexp_ne : ∀ u ∈ ([[a, b]] ×ℂ [[c, d]]) \ {u₀}, Complex.exp u - z₀ ≠ 0 := by
    rintro u ⟨hu, hne⟩ hsub
    have heq : Complex.exp u = Complex.exp u₀ := sub_eq_zero.mp hsub
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hre : u.re = x₀ := by
      have := congrArg Complex.re hk; simpa [u₀] using this
    have him : u.im = y₀ + (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk; simpa [u₀] using this
    rw [mem_reProdIm, uIcc_of_le hcd] at hu
    have hk0 : k = 0 := by
      have h1 : -1 < (k : ℝ) := by nlinarith [Real.two_pi_pos, hu.2.1, hcy, hyd, hspan]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, hu.2.2, hcy, hyd, hspan]
      have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
    exact hne (Complex.ext hre him)
  have hF_diff : DifferentiableOn ℂ F (([[a, b]] ×ℂ [[c, d]]) \ {u₀}) := by
    have hcomp : DifferentiableOn ℂ (fun u ↦ Ψ (Complex.exp u))
        (([[a, b]] ×ℂ [[c, d]]) \ {u₀}) :=
      hΨ.comp Complex.differentiable_exp.differentiableOn fun u hu ↦ ⟨u, hu.1, rfl⟩
    exact (hcomp.mul Complex.differentiable_exp.differentiableOn).div
      (Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const z₀))
      fun u hu ↦ hexp_ne u hu
  have hΨ_cont : ContinuousWithinAt Ψ (Complex.exp '' ([[a, b]] ×ℂ [[c, d]])) z₀ :=
    hΨ.continuousOn z₀ ⟨u₀, hu₀_mem, rfl⟩
  have hopen_mem : [[a, b]] ×ℂ [[c, d]] ∈ 𝓝 u₀ := by
    have h1 : Ioo a b ×ℂ Ioo c d ∈ 𝓝 u₀ :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨⟨hax, hxb⟩, ⟨hcy, hyd⟩⟩
    exact Filter.mem_of_superset h1 fun u hu ↦ by
      rw [mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
      exact ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩
  have hΨ_exp_cont : ContinuousAt (fun u ↦ Ψ (Complex.exp u)) u₀ := by
    have hcomp := hΨ_cont.comp (Complex.continuous_exp.continuousAt.continuousWithinAt
      (s := [[a, b]] ×ℂ [[c, d]])) (mapsTo_image _ _)
    exact hcomp.continuousAt hopen_mem
  have hslope : Tendsto (fun u : ℂ ↦ (Complex.exp u - z₀) / (u - u₀)) (𝓝[≠] u₀) (𝓝 z₀) := by
    have h := (Complex.hasDerivAt_exp u₀).tendsto_slope_zero
    have hshift0 : Tendsto (fun u : ℂ ↦ u - u₀) (𝓝[≠] u₀) (𝓝 0) := by
      simpa using ((continuous_sub_right u₀).tendsto u₀).mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (fun u : ℂ ↦ u - u₀) (𝓝[≠] u₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hshift0, eventually_nhdsWithin_of_forall fun u hu ↦ sub_ne_zero.mpr hu⟩
    refine (h.comp hshift).congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul, z₀]
  have hmul_tendsto : Tendsto (fun u : ℂ ↦ (u - u₀) * F u - Ψ z₀) (𝓝[≠] u₀) (𝓝 0) := by
    have hlim : Tendsto (fun u : ℂ ↦ (Ψ (Complex.exp u) * Complex.exp u) /
        ((Complex.exp u - z₀) / (u - u₀))) (𝓝[≠] u₀) (𝓝 ((Ψ z₀ * z₀) / z₀)) :=
      ((hΨ_exp_cont.tendsto.mono_left nhdsWithin_le_nhds).mul
        ((Complex.continuous_exp.tendsto u₀).mono_left nhdsWithin_le_nhds)).div hslope
        (Complex.exp_ne_zero u₀)
    have hlim' : Tendsto (fun u : ℂ ↦ (u - u₀) * F u) (𝓝[≠] u₀) (𝓝 (Ψ z₀)) := by
      rw [mul_div_cancel_right₀ _ (Complex.exp_ne_zero u₀)] at hlim
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
      have hne : u - u₀ ≠ 0 := sub_ne_zero.mpr hu
      dsimp only [F]
      field_simp [hne]
    simpa using hlim'.sub (tendsto_const_nhds (x := Ψ z₀))
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [dist_eq_norm]
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hmul_tendsto (ε / 8) hε8
  let δ₀ : ℝ := min (min (x₀ - a) (b - x₀)) (min (y₀ - c) (d - y₀))
  have hδ₀ : 0 < δ₀ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let δ : ℝ := min (δ₀ / 2) (ρ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hax' : a < x₀ - δ := by
    have : δ ≤ (x₀ - a) / 2 := (min_le_left _ _).trans (by
      have := (min_le_left _ _ : δ₀ ≤ min (x₀ - a) (b - x₀)).trans (min_le_left _ _)
      linarith)
    linarith
  have hxb' : x₀ + δ < b := by
    have : δ ≤ (b - x₀) / 2 := (min_le_left _ _).trans (by
      have := (min_le_left _ _ : δ₀ ≤ min (x₀ - a) (b - x₀)).trans (min_le_right _ _)
      linarith)
    linarith
  have hcy' : c < y₀ - δ := by
    have : δ ≤ (y₀ - c) / 2 := (min_le_left _ _).trans (by
      have := (min_le_right _ _ : δ₀ ≤ min (y₀ - c) (d - y₀)).trans (min_le_left _ _)
      linarith)
    linarith
  have hyd' : y₀ + δ < d := by
    have : δ ≤ (d - y₀) / 2 := (min_le_left _ _).trans (by
      have := (min_le_right _ _ : δ₀ ≤ min (y₀ - c) (d - y₀)).trans (min_le_right _ _)
      linarith)
    linarith
  have hδ_lt_ρ : 2 * δ ≤ ρ := by
    have : δ ≤ ρ / 2 := min_le_right _ _; linarith
  rw [rectBoundaryIntegral_eq_square hax' hxb' hcy' hyd' hδ hF_diff]
  let H : ℂ → ℂ := fun u ↦ F u - Ψ z₀ * (u - u₀)⁻¹
  have hbound : ∀ u : ℂ, δ ≤ ‖u - u₀‖ → ‖u - u₀‖ < ρ → ‖H u‖ ≤ ε / (8 * δ) := by
    intro u hlo hhi
    have hne : u ≠ u₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hlo; linarith
    have h1 := hρ hne (by rwa [dist_eq_norm])
    rw [dist_zero_right] at h1
    have hmul_eq : (u - u₀) * H u = (u - u₀) * F u - Ψ z₀ := by
      dsimp only [H]; rw [mul_sub, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hne), mul_one]
    have h2 : ‖u - u₀‖ * ‖H u‖ < ε / 8 := by rwa [← norm_mul, hmul_eq]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * δ)]
    nlinarith [norm_nonneg (H u)]
  have hside_bd : ∀ (x y : ℝ), x ∈ Icc (x₀ - δ) (x₀ + δ) → y ∈ Icc (y₀ - δ) (y₀ + δ) →
      (|x - x₀| = δ ∨ |y - y₀| = δ) → ‖H ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε / (8 * δ) := by
    intro x y hx hy hedge
    set u : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hre : (u - u₀).re = x - x₀ := by simp [u, u₀]
    have him : (u - u₀).im = y - y₀ := by simp [u, u₀]
    have hlo : δ ≤ ‖u - u₀‖ := by
      rcases hedge with h | h
      · exact h ▸ hre ▸ Complex.abs_re_le_norm (u - u₀)
      · exact h ▸ him ▸ Complex.abs_im_le_norm (u - u₀)
    have hhi : ‖u - u₀‖ < ρ := by
      have h2 : |x - x₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h3 : |y - y₀| ≤ δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hlt : ‖u - u₀‖ < 2 * δ := by
        have hsq : ‖u - u₀‖ ^ 2 ≤ 2 * δ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          have hxsq : (x - x₀) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
          have hysq : (y - y₀) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
          linarith
        nlinarith [norm_nonneg (u - u₀)]
      exact hlt.trans_le hδ_lt_ρ
    exact hbound u hlo hhi
  have hinv_eq : rectBoundaryIntegral (x₀ - δ) (x₀ + δ) (y₀ - δ) (y₀ + δ)
      (fun u ↦ Ψ z₀ * (u - u₀)⁻¹) = 2 * Real.pi * Complex.I * Ψ z₀ := by
    have hshift_x : ∀ y : ℝ,
        ∫ x in (x₀ - δ)..(x₀ + δ), Ψ z₀ * (((x : ℂ) + (y : ℂ) * Complex.I) - u₀)⁻¹ =
          Ψ z₀ * ∫ x in (-δ)..δ, ((x : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I)⁻¹ := fun y ↦ by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ) (d := x₀)
        (f := fun t : ℝ ↦ (((t : ℂ) + (y : ℂ) * Complex.I) - u₀)⁻¹)
      rw [show -δ + x₀ = x₀ - δ by ring, show δ + x₀ = x₀ + δ by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [u₀]
    have hshift_y : ∀ x : ℝ,
        ∫ y in (y₀ - δ)..(y₀ + δ), Ψ z₀ * (((x : ℂ) + (y : ℂ) * Complex.I) - u₀)⁻¹ =
          Ψ z₀ * ∫ y in (-δ)..δ, (((x - x₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := fun x ↦ by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsub := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ) (d := y₀)
        (f := fun t : ℝ ↦ (((x : ℂ) + (t : ℂ) * Complex.I) - u₀)⁻¹)
      rw [show -δ + y₀ = y₀ - δ by ring, show δ + y₀ = y₀ + δ by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      congr 1; apply Complex.ext <;> simp [u₀]
    have hcalc : rectBoundaryIntegral (x₀ - δ) (x₀ + δ) (y₀ - δ) (y₀ + δ)
        (fun u ↦ Ψ z₀ * (u - u₀)⁻¹) =
        Ψ z₀ * rectBoundaryIntegral (-δ) δ (-δ) δ (fun v ↦ v⁻¹) := by
      unfold rectBoundaryIntegral
      rw [hshift_x (y₀ - δ), hshift_x (y₀ + δ), hshift_y (x₀ + δ), hshift_y (x₀ - δ)]
      have h1 : (y₀ - δ) - y₀ = -δ := by ring
      have h2 : (y₀ + δ) - y₀ = δ := by ring
      have h3 : (x₀ + δ) - x₀ = δ := by ring
      have h4 : (x₀ - δ) - x₀ = -δ := by ring
      rw [h1, h2, h3, h4]
      ring
    rw [hcalc, rectBoundaryIntegral_inv_square hδ]
    ring
  have hcont_H_x : ∀ y : ℝ, y = y₀ - δ ∨ y = y₀ + δ →
      IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume (x₀ - δ) (x₀ + δ) ∧
      IntervalIntegrable (fun x : ℝ ↦ Ψ z₀ * (((x : ℂ) + (y : ℂ) * Complex.I) - u₀)⁻¹)
        volume (x₀ - δ) (x₀ + δ) := by
    intro y hy
    have hne : ∀ x ∈ [[x₀ - δ, x₀ + δ]], ((x : ℂ) + (y : ℂ) * Complex.I) ≠ u₀ := fun x _ heq ↦ by
      have := congrArg Complex.im heq; simp [u₀] at this
      rcases hy with rfl | rfl <;> linarith
    have hmem : ∀ x ∈ [[x₀ - δ, x₀ + δ]],
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ([[a, b]] ×ℂ [[c, d]]) \ {u₀} := fun x hx ↦ by
      rw [uIcc_of_le (by linarith : x₀ - δ ≤ x₀ + δ)] at hx
      refine ⟨?_, hne x (by rwa [uIcc_of_le (by linarith)])⟩
      rw [mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      rcases hy with rfl | rfl <;> constructor <;> linarith
    refine ⟨(hF_diff.continuousOn.comp (by fun_prop) hmem).intervalIntegrable, ?_⟩
    have hc : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I) - u₀)
        [[x₀ - δ, x₀ + δ]] := (by fun_prop : Continuous fun x : ℝ ↦
      ((x : ℂ) + (y : ℂ) * Complex.I) - u₀).continuousOn
    exact (continuousOn_const.mul
      (hc.inv₀ fun x hx ↦ sub_ne_zero.mpr (hne x hx))).intervalIntegrable
  have hcont_H_y : ∀ x : ℝ, x = x₀ - δ ∨ x = x₀ + δ →
      IntervalIntegrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) volume (y₀ - δ) (y₀ + δ) ∧
      IntervalIntegrable (fun y : ℝ ↦ Ψ z₀ * (((x : ℂ) + (y : ℂ) * Complex.I) - u₀)⁻¹)
        volume (y₀ - δ) (y₀ + δ) := by
    intro x hx
    have hne : ∀ y ∈ [[y₀ - δ, y₀ + δ]], ((x : ℂ) + (y : ℂ) * Complex.I) ≠ u₀ := fun y _ heq ↦ by
      have := congrArg Complex.re heq; simp [u₀] at this
      rcases hx with rfl | rfl <;> linarith
    have hmem : ∀ y ∈ [[y₀ - δ, y₀ + δ]],
        ((x : ℂ) + (y : ℂ) * Complex.I) ∈ ([[a, b]] ×ℂ [[c, d]]) \ {u₀} := fun y hy ↦ by
      rw [uIcc_of_le (by linarith : y₀ - δ ≤ y₀ + δ)] at hy
      refine ⟨?_, hne y (by rwa [uIcc_of_le (by linarith)])⟩
      rw [mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      refine ⟨?_, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      rcases hx with rfl | rfl <;> constructor <;> linarith
    refine ⟨(hF_diff.continuousOn.comp (by fun_prop) hmem).intervalIntegrable, ?_⟩
    have hc : ContinuousOn (fun y : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I) - u₀)
        [[y₀ - δ, y₀ + δ]] := (by fun_prop : Continuous fun y : ℝ ↦
      ((x : ℂ) + (y : ℂ) * Complex.I) - u₀).continuousOn
    exact (continuousOn_const.mul
      (hc.inv₀ fun y hy ↦ sub_ne_zero.mpr (hne y hy))).intervalIntegrable
  have hdiff_rect : rectBoundaryIntegral (x₀ - δ) (x₀ + δ) (y₀ - δ) (y₀ + δ) F -
      2 * Real.pi * Complex.I * Ψ z₀ =
      rectBoundaryIntegral (x₀ - δ) (x₀ + δ) (y₀ - δ) (y₀ + δ) H := by
    rw [← hinv_eq]
    have hbx := hcont_H_x (y₀ - δ) (Or.inl rfl)
    have htx := hcont_H_x (y₀ + δ) (Or.inr rfl)
    have hly := hcont_H_y (x₀ - δ) (Or.inl rfl)
    have hry := hcont_H_y (x₀ + δ) (Or.inr rfl)
    unfold rectBoundaryIntegral
    simp only [H]
    rw [intervalIntegral.integral_sub hbx.1 hbx.2, intervalIntegral.integral_sub htx.1 htx.2,
      intervalIntegral.integral_sub hry.1 hry.2, intervalIntegral.integral_sub hly.1 hly.2]
    ring
  rw [hdiff_rect]
  unfold rectBoundaryIntegral
  have h1 : ‖∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I)‖ ≤
      ε / 4 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x₀ - δ) (b := x₀ + δ) (C := ε / (8 * δ)) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        exact hside_bd x (y₀ - δ) ⟨hx.1.le, hx.2⟩ ⟨le_rfl, by linarith⟩
          (Or.inr (by rw [show (y₀ - δ) - y₀ = -δ by ring, abs_neg, abs_of_pos hδ]))
    refine h.trans_eq ?_
    rw [show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
    field_simp [hδ.ne']; ring
  have h2 : ‖∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I)‖ ≤
      ε / 4 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x₀ - δ) (b := x₀ + δ) (C := ε / (8 * δ)) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        exact hside_bd x (y₀ + δ) ⟨hx.1.le, hx.2⟩ ⟨by linarith, le_rfl⟩
          (Or.inr (by rw [show (y₀ + δ) - y₀ = δ by ring, abs_of_pos hδ]))
    refine h.trans_eq ?_
    rw [show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
    field_simp [hδ.ne']; ring
  have h3 : ‖Complex.I * ∫ y in (y₀ - δ)..(y₀ + δ),
      H (((x₀ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε / 4 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y₀ - δ) (b := y₀ + δ) (C := ε / (8 * δ)) fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hside_bd (x₀ + δ) y ⟨by linarith, le_rfl⟩ ⟨hy.1.le, hy.2⟩
          (Or.inl (by rw [show (x₀ + δ) - x₀ = δ by ring, abs_of_pos hδ]))
    refine h.trans_eq ?_
    rw [show (y₀ + δ) - (y₀ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
    field_simp [hδ.ne']; ring
  have h4 : ‖Complex.I * ∫ y in (y₀ - δ)..(y₀ + δ),
      H (((x₀ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε / 4 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := y₀ - δ) (b := y₀ + δ) (C := ε / (8 * δ)) fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hside_bd (x₀ - δ) y ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2⟩
          (Or.inl (by rw [show (x₀ - δ) - x₀ = -δ by ring, abs_neg, abs_of_pos hδ]))
    refine h.trans_eq ?_
    rw [show (y₀ + δ) - (y₀ - δ) = 2 * δ by ring, abs_of_pos (by positivity)]
    field_simp [hδ.ne']; ring
  calc ‖((∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) -
          Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ ‖(∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := norm_sub_le _ _
    _ ≤ ‖(∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ x in (x₀ - δ)..(x₀ + δ), H ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I)‖ +
          ‖Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y in (y₀ - δ)..(y₀ + δ),
            H (((x₀ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

private lemma polarBoxBoundaryIntegral_eq_rectBoundaryIntegral {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {g : ℂ → ℂ}
    (hg_rad₁ : ContinuousOn (fun r : ℝ ↦ g (pcirc r θ₁)) (Icc r₁ r₂))
    (hg_rad₂ : ContinuousOn (fun r : ℝ ↦ g (pcirc r θ₂)) (Icc r₁ r₂)) :
    polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ g =
      rectBoundaryIntegral (Real.log r₁) (Real.log r₂) θ₁ θ₂
        (fun u ↦ g (Complex.exp u) * Complex.exp u) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hlog_le : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr₁ hr₁₂
  have hexp_img : Real.exp '' [[Real.log r₁, Real.log r₂]] ⊆ Icc r₁ r₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le hlog_le] at hx
    exact ⟨(Real.exp_log hr₁) ▸ Real.exp_le_exp.mpr hx.1,
      (Real.exp_log hr₂) ▸ Real.exp_le_exp.mpr hx.2⟩
  have hrad_conv : ∀ θ : ℝ, ContinuousOn (fun r : ℝ ↦ g (pcirc r θ)) (Icc r₁ r₂) →
      subarcIntegral (.radial r₁ r₂ θ) g =
        ∫ x in Real.log r₁..Real.log r₂,
          g (Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I) := fun θ hg_θ ↦ by
    dsimp only [subarcIntegral]
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (E := ℂ)
      (a := Real.log r₁) (b := Real.log r₂) (f := Real.exp) (f' := Real.exp)
      (g := fun r : ℝ ↦ g (pcirc r θ) * Complex.exp ((θ : ℂ) * Complex.I))
      (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
      ((hg_θ.mul continuousOn_const).mono hexp_img)
    rw [Real.exp_log hr₁, Real.exp_log hr₂] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Function.comp_apply, Complex.real_smul, pcirc, Complex.exp_add, Complex.ofReal_exp]
    ring
  have hcirc_conv : ∀ r : ℝ, 0 < r →
      subarcIntegral (.circular r θ₁ θ₂) g =
        Complex.I * ∫ θ in θ₁..θ₂,
          g (Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) *
            Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := fun r hr ↦ by
    dsimp only [subarcIntegral]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    ring
  unfold polarBoxBoundaryIntegral rectBoundaryIntegral
  rw [hrad_conv θ₁ hg_rad₁, hrad_conv θ₂ hg_rad₂, hcirc_conv r₂ hr₂, hcirc_conv r₁ hr₁]

private lemma exp_image_rect_eq_polarBox {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hθ₁₂ : θ₁ ≤ θ₂) :
    Complex.exp '' ([[Real.log r₁, Real.log r₂]] ×ℂ [[θ₁, θ₂]]) =
      Complex.garnettPolarBox r₁ r₂ θ₁ θ₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hlog : Real.log r₁ ≤ Real.log r₂ := Real.log_le_log hr₁ hr₁₂
  ext w
  simp only [mem_image, Complex.mem_garnettPolarBox_iff, mem_reProdIm,
    uIcc_of_le hlog, uIcc_of_le hθ₁₂]
  constructor
  · rintro ⟨u, ⟨⟨h1, h2⟩, hθ⟩, rfl⟩
    refine ⟨Real.exp u.re,
      ⟨(Real.exp_log hr₁) ▸ Real.exp_le_exp.mpr h1, (Real.exp_log hr₂) ▸ Real.exp_le_exp.mpr h2⟩,
      u.im, hθ, ?_⟩
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · rintro ⟨r, ⟨hr1, hr2⟩, θ, hθ, rfl⟩
    refine ⟨⟨Real.log r, θ⟩, ⟨⟨Real.log_le_log hr₁ hr1, Real.log_le_log (hr₁.trans_le hr1) hr2⟩,
      hθ⟩, ?_⟩
    rw [Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (hr₁.trans_le hr1)]

/-- **Cauchy–Goursat vanishing on a polar box**: if `Ψ` is holomorphic on `garnettPolarBox` and
`z ∉ garnettPolarBox`, then the boundary integral of `Ψ w / (w - z) ^ (m + 1)` vanishes. -/
theorem polarBoxBoundaryIntegral_eq_zero {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hθ₁₂ : θ₁ ≤ θ₂) {Ψ : ℂ → ℂ} {z : ℂ} (m : ℕ)
    (hΨ : DifferentiableOn ℂ Ψ (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂))
    (hz : z ∉ Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) :
    polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun w ↦ Ψ w / (w - z) ^ (m + 1)) = 0 := by
  have hQ_sub : ∀ (θ : ℝ), θ ∈ Icc θ₁ θ₂ →
      MapsTo (fun r : ℝ ↦ pcirc r θ) (Icc r₁ r₂) (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) :=
    fun θ hθ r hr ↦ Complex.mem_garnettPolarBox_iff.mpr ⟨r, hr, θ, hθ, rfl⟩
  have hg_cont : ContinuousOn (fun w ↦ Ψ w / (w - z) ^ (m + 1))
      (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) :=
    hΨ.continuousOn.div ((continuousOn_id.sub continuousOn_const).pow _)
      fun w hw ↦ pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hz (heq ▸ hw))
  rw [polarBoxBoundaryIntegral_eq_rectBoundaryIntegral hr₁ hr₁₂
    (hg_cont.comp (by fun_prop) (hQ_sub θ₁ ⟨le_rfl, hθ₁₂⟩))
    (hg_cont.comp (by fun_prop) (hQ_sub θ₂ ⟨hθ₁₂, le_rfl⟩))]
  refine rectBoundaryIntegral_eq_zero_of_differentiableOn ?_
  have himg := exp_image_rect_eq_polarBox hr₁ hr₁₂ hθ₁₂
  have hmap : MapsTo Complex.exp ([[Real.log r₁, Real.log r₂]] ×ℂ [[θ₁, θ₂]])
      (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) := fun u hu ↦ himg ▸ ⟨u, hu, rfl⟩
  exact (((hΨ.comp Complex.differentiable_exp.differentiableOn hmap).div
    ((Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const z)).pow _)
    fun u hu ↦ pow_ne_zero _ (sub_ne_zero.mpr fun (heq : Complex.exp u = z) ↦
      hz (heq ▸ hmap hu))).mul Complex.differentiable_exp.differentiableOn)

private lemma hasDerivAt_intervalIntegral_div_sub_pow {a b : ℝ} {γ h : ℝ → ℂ} {z : ℂ} (n : ℕ)
    (hγ : ContinuousOn γ [[a, b]]) (hh : ContinuousOn h [[a, b]])
    (hz : ∀ t ∈ [[a, b]], γ t ≠ z) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in a..b, h t / (γ t - w) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * ∫ t in a..b, h t / (γ t - z) ^ (n + 2)) z := by
  have hcomp_s : IsCompact (γ '' [[a, b]]) := isCompact_uIcc.image_of_continuousOn hγ
  have hclosed : IsClosed (γ '' [[a, b]]) := hcomp_s.isClosed
  have hz_not : z ∉ γ '' [[a, b]] := by rintro ⟨t, ht, rfl⟩; exact hz t ht rfl
  obtain ⟨ρ, hρ_pos, hρ_disj⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hz_not
  have hdist_ge : ∀ t ∈ [[a, b]], ∀ w ∈ ball z (ρ / 2), ρ / 2 ≤ ‖γ t - w‖ := by
    intro t ht w hw
    have h1 : ρ ≤ ‖γ t - z‖ := by
      by_contra! hlt
      exact hρ_disj (show γ t ∈ ball z ρ by rwa [mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
    have h2 : ‖w - z‖ < ρ / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    have h3 : ‖γ t - z‖ ≤ ‖γ t - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh
  let B : ℝ := ((n + 1 : ℕ) : ℝ) * max M 0 / (ρ / 2) ^ (n + 2)
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := a) (b := b)
    (μ := volume) (x₀ := z) (s := ball z (ρ / 2))
    (F := fun w t ↦ h t / (γ t - w) ^ (n + 1))
    (F' := fun w t ↦ ((n + 1 : ℕ) : ℂ) * (h t / (γ t - w) ^ (n + 2)))
    (bound := fun _ ↦ B)
    (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity))) fun w hw ↦
      ((hh.div ((hγ.sub continuousOn_const).pow _) fun t ht ↦
        pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist_ge t ht w hw)))).mono
        uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hh.div ((hγ.sub continuousOn_const).pow _) fun t ht ↦
      pow_ne_zero _ (sub_ne_zero.mpr (hz t ht))).intervalIntegrable)
    (((continuousOn_const.mul (hh.div ((hγ.sub continuousOn_const).pow _) fun t ht ↦
      pow_ne_zero _ (sub_ne_zero.mpr (hz t ht)))).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht w hw ↦ by
      have ht' := uIoc_subset_uIcc ht
      have hd := hdist_ge t ht' w hw
      have hM' : ‖h t‖ ≤ max M 0 := (hM t ht').trans (le_max_left M 0)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hpow : (ρ / 2) ^ (n + 2) ≤ ‖γ t - w‖ ^ (n + 2) :=
        pow_le_pow_left₀ (by positivity) hd _
      calc ((n + 1 : ℕ) : ℝ) * (‖h t‖ / ‖γ t - w‖ ^ (n + 2))
          ≤ ((n + 1 : ℕ) : ℝ) * (max M 0 / (ρ / 2) ^ (n + 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (le_max_right M 0) hM' (by positivity) hpow)
              (Nat.cast_nonneg _)
        _ = B := by dsimp [B]; ring)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht w hw ↦ by
      have ht' := uIoc_subset_uIcc ht
      have hne : γ t - w ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hdist_ge t ht' w hw))
      have hd1 : HasDerivAt (fun u : ℂ ↦ γ t - u) (-1) w :=
        ((hasDerivAt_const w (γ t)).sub (hasDerivAt_id w)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℂ ↦ (γ t - u) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (γ t - w) ^ n * (-1)) w := hd1.pow (n + 1)
      have hd3 := (hasDerivAt_const w (h t)).div hd2 (pow_ne_zero _ hne)
      refine hd3.congr_deriv ?_
      have hpow : (γ t - w) ^ (n + 2) = (γ t - w) ^ n * (γ t - w) ^ 2 := by ring
      have hpow2 : ((γ t - w) ^ (n + 1)) ^ 2 = (γ t - w) ^ n * (γ t - w) ^ (n + 2) := by ring
      field_simp [hne, hpow, hpow2]
      ring)
  simpa only [intervalIntegral.integral_const_mul] using hderiv.2

private lemma hasDerivAt_polarBoxBoundaryIntegral_div_sub_pow {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hθ₁₂ : θ₁ ≤ θ₂) {Ψ : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hΨ : ContinuousOn Ψ (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂))
    (hz_rad₁ : ∀ r ∈ Icc r₁ r₂, pcirc r θ₁ ≠ z)
    (hz_rad₂ : ∀ r ∈ Icc r₁ r₂, pcirc r θ₂ ≠ z)
    (hz_circ₁ : ∀ θ ∈ Icc θ₁ θ₂, pcirc r₁ θ ≠ z)
    (hz_circ₂ : ∀ θ ∈ Icc θ₁ θ₂, pcirc r₂ θ ≠ z) :
    HasDerivAt
      (fun w : ℂ ↦ polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun u ↦ Ψ u / (u - w) ^ (n + 1)))
      (((n + 1 : ℕ) : ℂ) *
        polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun u ↦ Ψ u / (u - z) ^ (n + 2))) z := by
  have hsub_rad : ∀ θ ∈ Icc θ₁ θ₂, MapsTo (fun r : ℝ ↦ pcirc r θ) [[r₁, r₂]]
      (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) := fun θ hθ r hr ↦ by
    rw [uIcc_of_le hr₁₂] at hr
    exact Complex.mem_garnettPolarBox_iff.mpr ⟨r, hr, θ, hθ, rfl⟩
  have hsub_circ : ∀ r ∈ Icc r₁ r₂, MapsTo (fun θ : ℝ ↦ pcirc r θ) [[θ₁, θ₂]]
      (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) := fun r hr θ hθ ↦ by
    rw [uIcc_of_le hθ₁₂] at hθ
    exact Complex.mem_garnettPolarBox_iff.mpr ⟨r, hr, θ, hθ, rfl⟩
  have h1 := hasDerivAt_intervalIntegral_div_sub_pow (a := r₁) (b := r₂) (z := z) n
    (γ := fun r : ℝ ↦ pcirc r θ₁)
    (h := fun r : ℝ ↦ Ψ (pcirc r θ₁) * Complex.exp ((θ₁ : ℂ) * Complex.I))
    (by fun_prop)
    ((hΨ.comp (by fun_prop) (hsub_rad θ₁ ⟨le_rfl, hθ₁₂⟩)).mul continuousOn_const)
    (fun r hr ↦ hz_rad₁ r (by rwa [uIcc_of_le hr₁₂] at hr))
  have h2 := hasDerivAt_intervalIntegral_div_sub_pow (a := r₁) (b := r₂) (z := z) n
    (γ := fun r : ℝ ↦ pcirc r θ₂)
    (h := fun r : ℝ ↦ Ψ (pcirc r θ₂) * Complex.exp ((θ₂ : ℂ) * Complex.I))
    (by fun_prop)
    ((hΨ.comp (by fun_prop) (hsub_rad θ₂ ⟨hθ₁₂, le_rfl⟩)).mul continuousOn_const)
    (fun r hr ↦ hz_rad₂ r (by rwa [uIcc_of_le hr₁₂] at hr))
  have h3 := hasDerivAt_intervalIntegral_div_sub_pow (a := θ₁) (b := θ₂) (z := z) n
    (γ := fun θ : ℝ ↦ pcirc r₂ θ)
    (h := fun θ : ℝ ↦ Ψ (pcirc r₂ θ) * (Complex.I * pcirc r₂ θ))
    (by fun_prop)
    ((hΨ.comp (by fun_prop) (hsub_circ r₂ ⟨hr₁₂, le_rfl⟩)).mul (by fun_prop))
    (fun θ hθ ↦ hz_circ₂ θ (by rwa [uIcc_of_le hθ₁₂] at hθ))
  have h4 := hasDerivAt_intervalIntegral_div_sub_pow (a := θ₁) (b := θ₂) (z := z) n
    (γ := fun θ : ℝ ↦ pcirc r₁ θ)
    (h := fun θ : ℝ ↦ Ψ (pcirc r₁ θ) * (Complex.I * pcirc r₁ θ))
    (by fun_prop)
    ((hΨ.comp (by fun_prop) (hsub_circ r₁ ⟨le_rfl, hr₁₂⟩)).mul (by fun_prop))
    (fun θ hθ ↦ hz_circ₁ θ (by rwa [uIcc_of_le hθ₁₂] at hθ))
  have hcomb := ((h1.sub h2).add h3).sub h4
  have heq_fn : (fun w : ℂ ↦
      ((∫ r in r₁..r₂, Ψ (pcirc r θ₁) * Complex.exp ((θ₁ : ℂ) * Complex.I) /
          (pcirc r θ₁ - w) ^ (n + 1)) -
        (∫ r in r₁..r₂, Ψ (pcirc r θ₂) * Complex.exp ((θ₂ : ℂ) * Complex.I) /
          (pcirc r θ₂ - w) ^ (n + 1)) +
        (∫ θ in θ₁..θ₂, Ψ (pcirc r₂ θ) * (Complex.I * pcirc r₂ θ) /
          (pcirc r₂ θ - w) ^ (n + 1))) -
        (∫ θ in θ₁..θ₂, Ψ (pcirc r₁ θ) * (Complex.I * pcirc r₁ θ) /
          (pcirc r₁ θ - w) ^ (n + 1))) =
      fun w : ℂ ↦ polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun u ↦ Ψ u / (u - w) ^ (n + 1)) := by
    ext w
    unfold polarBoxBoundaryIntegral subarcIntegral
    simp_rw [div_mul_eq_mul_div]
  have hcomb' : HasDerivAt (fun w : ℂ ↦
      ((∫ r in r₁..r₂, Ψ (pcirc r θ₁) * Complex.exp ((θ₁ : ℂ) * Complex.I) /
          (pcirc r θ₁ - w) ^ (n + 1)) -
        (∫ r in r₁..r₂, Ψ (pcirc r θ₂) * Complex.exp ((θ₂ : ℂ) * Complex.I) /
          (pcirc r θ₂ - w) ^ (n + 1)) +
        (∫ θ in θ₁..θ₂, Ψ (pcirc r₂ θ) * (Complex.I * pcirc r₂ θ) /
          (pcirc r₂ θ - w) ^ (n + 1))) -
        (∫ θ in θ₁..θ₂, Ψ (pcirc r₁ θ) * (Complex.I * pcirc r₁ θ) /
          (pcirc r₁ θ - w) ^ (n + 1))) _ z := hcomb
  rw [heq_fn] at hcomb'
  refine hcomb'.congr_deriv ?_
  unfold polarBoxBoundaryIntegral subarcIntegral
  simp_rw [div_mul_eq_mul_div]
  ring

/-- The strict interior `openPolarBox r₁ r₂ θ₁ θ₂` is open in `ℂ` whenever `0 < r₁`. -/
theorem isOpen_openPolarBox {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) :
    IsOpen (openPolarBox r₁ r₂ θ₁ θ₂) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨⟨r₀, θ₀⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
  have hr0 : 0 < r₀ := hr₁.trans hr1
  have hrot_pos : (r₀ : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr0)
  have hcont_arg : ContinuousAt (fun w : ℂ ↦
      Complex.arg (w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I))) (pcirc r₀ θ₀) := by
    have hval : pcirc r₀ θ₀ * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) = (r₀ : ℂ) := by
      dsimp only [pcirc]; rw [mul_assoc, ← Complex.exp_add]
      have : (θ₀ : ℂ) * Complex.I + ((-θ₀ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    exact (Complex.continuousAt_arg (hval ▸ hrot_pos)).comp
      (continuous_id.mul continuous_const).continuousAt
  have harg0 : Complex.arg (pcirc r₀ θ₀ * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)) = 0 := by
    have hval : pcirc r₀ θ₀ * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) = (r₀ : ℂ) := by
      dsimp only [pcirc]; rw [mul_assoc, ← Complex.exp_add]
      have : (θ₀ : ℂ) * Complex.I + ((-θ₀ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, mul_one]
    rw [hval, Complex.arg_ofReal_of_nonneg hr0.le]
  let δθ : ℝ := min (θ₀ - θ₁) (θ₂ - θ₀)
  have hδθ : 0 < δθ := lt_min (by linarith) (by linarith)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp hcont_arg δθ hδθ
  let ρ : ℝ := min ρ₁ (min (r₀ - r₁) (r₂ - r₀))
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos (lt_min (by linarith) (by linarith))
  refine ⟨ρ, hρ_pos, fun w hw ↦ ?_⟩
  have hdist : ‖w - pcirc r₀ θ₀‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hw
  have hdist1 : dist w (pcirc r₀ θ₀) < ρ₁ :=
    (dist_eq_norm w _ ▸ hdist).trans_le (min_le_left _ _)
  have harg_lt : |Complex.arg (w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I))| < δθ := by
    have h := hρ₁ hdist1
    rwa [harg0, Real.dist_eq, sub_zero] at h
  have hnorm_diff : |‖w‖ - r₀| < min (r₀ - r₁) (r₂ - r₀) := by
    have h1 : |‖w‖ - ‖pcirc r₀ θ₀‖| ≤ ‖w - pcirc r₀ θ₀‖ := abs_norm_sub_norm_le w _
    rw [norm_pcirc hr0.le] at h1
    exact h1.trans_lt (hdist.trans_le (min_le_right _ _))
  have hwr1 : r₁ < ‖w‖ := by
    have := (abs_lt.mp hnorm_diff).1
    have := min_le_left (r₀ - r₁) (r₂ - r₀); linarith
  have hwr2 : ‖w‖ < r₂ := by
    have := (abs_lt.mp hnorm_diff).2
    have := min_le_right (r₀ - r₁) (r₂ - r₀); linarith
  set φ := Complex.arg (w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I))
  have hφ1 : θ₁ < θ₀ + φ := by
    have := (abs_lt.mp harg_lt).1
    have := min_le_left (θ₀ - θ₁) (θ₂ - θ₀); linarith
  have hφ2 : θ₀ + φ < θ₂ := by
    have := (abs_lt.mp harg_lt).2
    have := min_le_right (θ₀ - θ₁) (θ₂ - θ₀); linarith
  refine ⟨(‖w‖, θ₀ + φ), ⟨⟨hwr1, hwr2⟩, ⟨hφ1, hφ2⟩⟩, ?_⟩
  dsimp only [pcirc]
  have hnorm_u : ‖w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmul : ((‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← hnorm_u]; exact Complex.norm_mul_exp_arg_mul_I _
  calc (‖w‖ : ℂ) * Complex.exp (((θ₀ + φ : ℝ) : ℂ) * Complex.I)
      = ((‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    _ = w * Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
        rw [hmul]
    _ = w := by
        rw [mul_assoc, ← Complex.exp_add]
        have : ((-θ₀ : ℝ) : ℂ) * Complex.I + (θ₀ : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero, mul_one]

/-- **Cauchy integral formula for higher derivatives on a polar rectangle**: for `Ψ` holomorphic
on `garnettPolarBox r₁ r₂ θ₁ θ₂` (`0 < r₁ < r₂`, `0 < θ₂ - θ₁ < 2π`) and `z` in its strict
interior `openPolarBox r₁ r₂ θ₁ θ₂`,
`∮_{∂Q} Ψ(w) / (w - z)^{m+1} dw = (2πi / m!) * iteratedDeriv m Ψ z`. -/
theorem polarBoxBoundaryIntegral_cauchy_iteratedDeriv {r₁ r₂ θ₁ θ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hθ₁₂ : θ₁ < θ₂) (hspan : θ₂ - θ₁ < 2 * Real.pi)
    {Ψ : ℂ → ℂ} (hΨ : DifferentiableOn ℂ Ψ (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂))
    (m : ℕ) {z : ℂ} (hz : z ∈ openPolarBox r₁ r₂ θ₁ θ₂) :
    polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun w ↦ Ψ w / (w - z) ^ (m + 1)) =
      (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv m Ψ z := by
  have hnot_bdy : ∀ w ∈ openPolarBox r₁ r₂ θ₁ θ₂,
      (∀ r ∈ Icc r₁ r₂, pcirc r θ₁ ≠ w) ∧ (∀ r ∈ Icc r₁ r₂, pcirc r θ₂ ≠ w) ∧
      (∀ θ ∈ Icc θ₁ θ₂, pcirc r₁ θ ≠ w) ∧ (∀ θ ∈ Icc θ₁ θ₂, pcirc r₂ θ ≠ w) := by
    rintro _ ⟨⟨r₀, θ₀⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
    have hr0 : 0 < r₀ := hr₁.trans hr1
    have hnorm_ne : ∀ r θ, 0 ≤ r → r ≠ r₀ → pcirc r θ ≠ pcirc r₀ θ₀ := fun r θ hr_nn hne heq ↦ by
      have hn := congrArg norm heq
      rw [norm_pcirc hr_nn, norm_pcirc hr0.le] at hn
      exact hne hn
    have hang_ne : ∀ r θ, 0 < r → (θ = θ₁ ∨ θ = θ₂) → pcirc r θ ≠ pcirc r₀ θ₀ :=
      fun r θ hr hθ heq ↦ by
        have hr_eq : r = r₀ := by
          have hn := congrArg norm heq
          rwa [norm_pcirc hr.le, norm_pcirc hr0.le] at hn
        subst hr_eq
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) :=
          mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have him : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by
          have := congrArg Complex.im hk; simpa using this
        have hk0 : k = 0 := by
          rcases hθ with rfl | rfl
          · have h1 : -1 < (k : ℝ) := by nlinarith [Real.two_pi_pos, hθ1, hθ2, hspan]
            have h2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, hθ1, hθ2, hspan]
            have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            omega
          · have h1 : -1 < (k : ℝ) := by nlinarith [Real.two_pi_pos, hθ1, hθ2, hspan]
            have h2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos, hθ1, hθ2, hspan]
            have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            omega
        rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
        rcases hθ with rfl | rfl <;> linarith
    exact ⟨fun r hr ↦ hang_ne r θ₁ (hr₁.trans_le hr.1) (Or.inl rfl),
      fun r hr ↦ hang_ne r θ₂ (hr₁.trans_le hr.1) (Or.inr rfl),
      fun θ _ ↦ hnorm_ne r₁ θ hr₁.le hr1.ne,
      fun θ _ ↦ hnorm_ne r₂ θ (hr₁.trans hr₁₂).le hr2.ne'⟩
  induction m generalizing z with
  | zero =>
      simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero]
      rcases hz with ⟨⟨r₀, θ₀⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      have hnb := hnot_bdy (pcirc r₀ θ₀) ⟨⟨r₀, θ₀⟩, ⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      have hsub_rad : ∀ θ ∈ Icc θ₁ θ₂, MapsTo (fun r : ℝ ↦ pcirc r θ) (Icc r₁ r₂)
          (Complex.garnettPolarBox r₁ r₂ θ₁ θ₂) := fun θ hθ r hr ↦
        Complex.mem_garnettPolarBox_iff.mpr ⟨r, hr, θ, hθ, rfl⟩
      rw [polarBoxBoundaryIntegral_eq_rectBoundaryIntegral hr₁ hr₁₂.le
        ((hΨ.continuousOn.comp (by fun_prop) (hsub_rad θ₁ ⟨le_rfl, hθ₁₂.le⟩)).div
          ((by fun_prop : Continuous fun r : ℝ ↦ pcirc r θ₁).continuousOn.sub continuousOn_const)
          fun r hr ↦ sub_ne_zero.mpr (hnb.1 r hr))
        ((hΨ.continuousOn.comp (by fun_prop) (hsub_rad θ₂ ⟨hθ₁₂.le, le_rfl⟩)).div
          ((by fun_prop : Continuous fun r : ℝ ↦ pcirc r θ₂).continuousOn.sub continuousOn_const)
          fun r hr ↦ sub_ne_zero.mpr (hnb.2.1 r hr))]
      have hlog_eq : Complex.exp ⟨Real.log r₀, θ₀⟩ = pcirc r₀ θ₀ := by
        rw [Complex.mk_eq_add_mul_I, Complex.exp_add, ← Complex.ofReal_exp,
          Real.exp_log (hr₁.trans hr1)]
      have hc := rectBoundaryIntegral_cauchy_zero (a := Real.log r₁) (b := Real.log r₂)
        (c := θ₁) (d := θ₂) (x₀ := Real.log r₀) (y₀ := θ₀)
        (Real.log_lt_log hr₁ hr1) (Real.log_lt_log (hr₁.trans hr1) hr2) hθ1 hθ2 hspan
        (by rwa [exp_image_rect_eq_polarBox hr₁ hr₁₂.le hθ₁₂.le])
      simpa only [hlog_eq, div_mul_eq_mul_div] using hc
  | succ m ih =>
      have hnb := hnot_bdy z hz
      have hderiv := hasDerivAt_polarBoxBoundaryIntegral_div_sub_pow hr₁₂.le hθ₁₂.le m
        hΨ.continuousOn hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2
      have hev : (fun w ↦ polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun u ↦ Ψ u / (u - w) ^ (m + 1)))
          =ᶠ[𝓝 z] fun w ↦ (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv m Ψ w :=
        Filter.eventually_of_mem ((isOpen_openPolarBox hr₁).mem_nhds hz) fun w hw ↦ ih hw
      have hderiv_eq : deriv (fun w ↦ polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂
          (fun u ↦ Ψ u / (u - w) ^ (m + 1))) z =
          (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv (m + 1) Ψ z := by
        rw [hev.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ]
      rw [hderiv.deriv] at hderiv_eq
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hcalc : polarBoxBoundaryIntegral r₁ r₂ θ₁ θ₂ (fun u ↦ Ψ u / (u - z) ^ (m + 2)) =
          ((m + 1 : ℕ) : ℂ)⁻¹ *
            ((2 * Real.pi * Complex.I / (m.factorial : ℂ)) * iteratedDeriv (m + 1) Ψ z) := by
        rw [← hderiv_eq, inv_mul_cancel_left₀ hm1]
      rw [hcalc, hfac]
      ring

/-- Closed polar-box formula for an inner fine polar cell. -/
lemma fineCell_cellSet_inner {M N S : ℕ} (r : ℝ) (k : Fin M) (j : Fin (64 * S)) :
    (GarnettFineCell.inner (N_rad := N) k j).cellSet r = Complex.garnettPolarBox
      (r + (k.1 : ℝ) * fineInnerRadStep r M)
      (r + ((k.1 : ℝ) + 1) * fineInnerRadStep r M)
      ((j.1 : ℝ) * fineInnerAngStep S)
      (((j.1 : ℝ) + 1) * fineInnerAngStep S) :=
  rfl

/-- Closed polar-box formula for an outer fine polar cell. -/
lemma fineCell_cellSet_outer {M N S : ℕ} (r : ℝ) (b : Complex.GarnettDyadicBox)
    (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineCell.outer (M_rad := M) b i j).cellSet r = Complex.garnettPolarBox
      (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N)
      (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)
      (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S)
      (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S) :=
  rfl

/-- Subarc equation for a core circular fine edge. -/
lemma fineEdge_toSubarc_coreCirc {M N S : ℕ} (r : ℝ) (j : Fin (64 * S)) :
    (GarnettFineEdge.coreCirc (M_rad := M) (N_rad := N) j).toSubarc r =
      .circular r ((j.1 : ℝ) * fineInnerAngStep S)
        (((j.1 : ℝ) + 1) * fineInnerAngStep S) :=
  rfl

/-- Subarc equation for an inner circular fine edge. -/
lemma fineEdge_toSubarc_innerCirc {M N S : ℕ} (r : ℝ) (k : Fin (M - 1)) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerCirc (M_rad := M) (N_rad := N) k j).toSubarc r =
      .circular (r + ((k.1 : ℝ) + 1) * fineInnerRadStep r M)
        ((j.1 : ℝ) * fineInnerAngStep S)
        (((j.1 : ℝ) + 1) * fineInnerAngStep S) :=
  rfl

/-- Subarc equation for an annulus-boundary circular fine edge. -/
lemma fineEdge_toSubarc_annCirc {M N S : ℕ} (r : ℝ) (j : Fin (64 * S)) :
    (GarnettFineEdge.annCirc (M_rad := M) (N_rad := N) j).toSubarc r =
      .circular annulusRadLo ((j.1 : ℝ) * fineInnerAngStep S)
        (((j.1 : ℝ) + 1) * fineInnerAngStep S) :=
  rfl

/-- Subarc equation for an inner radial fine edge. -/
lemma fineEdge_toSubarc_innerRad {M N S : ℕ} (r : ℝ) (k : Fin M) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerRad (N_rad := N) k j).toSubarc r =
      .radial (r + (k.1 : ℝ) * fineInnerRadStep r M)
        (r + ((k.1 : ℝ) + 1) * fineInnerRadStep r M)
        ((j.1 : ℝ) * fineInnerAngStep S) :=
  rfl

/-- Subarc equation for an outer circular fine edge. -/
lemma fineEdge_toSubarc_outerCirc {M N S : ℕ} (r : ℝ) (b : Complex.GarnettDyadicBox)
    (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc (M_rad := M) (N_rad := N) b i j).toSubarc r =
      .circular (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S) :=
  rfl

/-- Subarc equation for an outer transition circular fine edge. -/
lemma fineEdge_toSubarc_outerTransCirc {M N S : ℕ} (r : ℝ) (b : Complex.GarnettDyadicBox)
    (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc (M_rad := M) (N_rad := N) b hb j).toSubarc r =
      .circular b.radLo (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S)
        (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S) :=
  rfl

/-- Subarc equation for an outer radial fine edge. -/
lemma fineEdge_toSubarc_outerRad {M N S : ℕ} (r : ℝ) (b : Complex.GarnettDyadicBox)
    (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad (M_rad := M) b i j).toSubarc r =
      .radial (b.radLo + (i.1 : ℝ) * fineOuterRadStep b N)
        (b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N)
        (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S) :=
  rfl

/-- Left cell of a core circular fine edge. -/
lemma fineEdge_leftCell_coreCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (j : Fin (64 * S)) :
    (GarnettFineEdge.coreCirc (M_rad := M) (N_rad := N) j).leftCell hM hN hS = .core :=
  rfl

/-- Right cell of a core circular fine edge. -/
lemma fineEdge_rightCell_coreCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (j : Fin (64 * S)) :
    (GarnettFineEdge.coreCirc (M_rad := M) (N_rad := N) j).rightCell hM hN hS =
      .inner ⟨0, by omega⟩ j :=
  rfl

/-- Left cell of an inner circular fine edge. -/
lemma fineEdge_leftCell_innerCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (k : Fin (M - 1)) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerCirc (M_rad := M) (N_rad := N) k j).leftCell hM hN hS =
      .inner ⟨k.1, by omega⟩ j :=
  rfl

/-- Right cell of an inner circular fine edge. -/
lemma fineEdge_rightCell_innerCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (k : Fin (M - 1)) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerCirc (M_rad := M) (N_rad := N) k j).rightCell hM hN hS =
      .inner ⟨k.1 + 1, by have := k.isLt; omega⟩ j :=
  rfl

/-- Left cell of an annulus-boundary circular fine edge. -/
lemma fineEdge_leftCell_annCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (j : Fin (64 * S)) :
    (GarnettFineEdge.annCirc (M_rad := M) (N_rad := N) j).leftCell hM hN hS =
      .inner ⟨M - 1, by omega⟩ j :=
  rfl

/-- Left cell of an inner radial fine edge. -/
lemma fineEdge_leftCell_innerRad {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (k : Fin M) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerRad (N_rad := N) k j).leftCell hM hN hS =
      .inner k ⟨if j.1 = 0 then 64 * S - 1 else j.1 - 1, by
        have := j.isLt; split_ifs <;> omega⟩ :=
  rfl

/-- Right cell of an inner radial fine edge. -/
lemma fineEdge_rightCell_innerRad {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (k : Fin M) (j : Fin (64 * S)) :
    (GarnettFineEdge.innerRad (N_rad := N) k j).rightCell hM hN hS = .inner k j :=
  rfl

/-- Left cell of an outer circular fine edge. -/
lemma fineEdge_leftCell_outerCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc (M_rad := M) (N_rad := N) b i j).leftCell hM hN hS =
      .outer b ⟨i.1, by omega⟩ j :=
  rfl

/-- Right cell of an outer circular fine edge. -/
lemma fineEdge_rightCell_outerCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (i : Fin (N - 1)) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerCirc (M_rad := M) (N_rad := N) b i j).rightCell hM hN hS =
      .outer b ⟨i.1 + 1, by have := i.isLt; omega⟩ j :=
  rfl

/-- Left cell of an outer transition circular fine edge. -/
lemma fineEdge_leftCell_outerTransCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc (M_rad := M) (N_rad := N) b hb j).leftCell hM hN hS =
      .outer (b.parent hb) ⟨N - 1, by omega⟩
        ⟨(b.idx % 2) * S + j.1 / 2, by
          have := j.isLt
          have hm : b.idx % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt b.idx two_pos)
          have hdiv : j.1 / 2 < S := Nat.div_lt_of_lt_mul (by omega)
          nlinarith⟩ :=
  rfl

/-- Right cell of an outer transition circular fine edge. -/
lemma fineEdge_rightCell_outerTransCirc {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (hb : 0 < b.depth) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerTransCirc (M_rad := M) (N_rad := N) b hb j).rightCell hM hN hS =
      .outer b ⟨0, by omega⟩ j :=
  rfl

/-- Left cell of an outer radial fine edge. -/
lemma fineEdge_leftCell_outerRad {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad (M_rad := M) b i j).leftCell hM hN hS =
      if j.1 = 0 then
        .outer
          ⟨b.depth, if b.idx = 0 then 32 * 2 ^ b.depth - 1 else b.idx - 1, by
            have := b.idx_lt
            have hpow : 0 < 32 * 2 ^ b.depth := by positivity
            split_ifs <;> omega⟩
          i ⟨2 * S - 1, by omega⟩
      else .outer b i ⟨j.1 - 1, by have := j.isLt; omega⟩ :=
  rfl

/-- Right cell of an outer radial fine edge. -/
lemma fineEdge_rightCell_outerRad {M N S : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hS : 1 ≤ S)
    (b : Complex.GarnettDyadicBox) (i : Fin N) (j : Fin (2 * S)) :
    (GarnettFineEdge.outerRad (M_rad := M) b i j).rightCell hM hN hS = .outer b i j :=
  rfl

end PaperLib.Analysis.InnerFunctionRegularity
