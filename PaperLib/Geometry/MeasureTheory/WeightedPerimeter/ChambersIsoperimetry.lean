/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.RadialStretch

import Mathlib.Analysis.Convex.Deriv
import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.LogConvexIsoperimetry
import PaperLib.Meta.Megatheorem

/-!
# Chambers's Radial Log-Convex Weighted Ball Isoperimetric Theorem

This module formalizes Gregory R. Chambers's resolution of the log-convex density conjecture
(J. Eur. Math. Soc. (JEMS) 21 (2019), no. 8, 2301–2332) on
`PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`, together with its `[0, ∞)` convexity
specialization, standard `@[megatheorem_corollary]` consequences, and unmarked base-case and
hypothesis-sharpness theorems under standard Lean axioms:

1. **Even-convexity equivalences, base cases, and sharpness counterexamples (under standard Lean
   axioms)**:
   - `PaperLib.Geometry.MeasureTheory.monotoneOn_Ici_of_contDiff_even_convexOn`: every `C¹` even
     function `w : ℝ → ℝ` convex on `[0, ∞)` is nondecreasing on `[0, ∞)`.
   - `PaperLib.Geometry.MeasureTheory.convexOn_univ_of_contDiff_even_convexOn_Ici`: every `C¹`
     even function `w : ℝ → ℝ` convex on `[0, ∞)` is globally convex on `ℝ`.
   - `PaperLib.Geometry.MeasureTheory.chambers_const_weight_base_case`: base case establishing
     weighted perimeter minimality `P_w(B_r) ≤ P_w(s)` for constant radial exponents `w ≡ c`.
   - `PaperLib.Geometry.MeasureTheory.not_chambers_without_convexity`: sharpness counterexample
     proving that the `C³` even radial exponent `w(t) = -t^2` violating convexity fails
     `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`.
   - `PaperLib.Geometry.MeasureTheory.not_unique_centered_ball_when_weight_const`: sharpness
     counterexample proving that when `w ≡ c`, omitting `w 0 < w r` allows off-center balls
     `ball x₀ r` (`x₀ ≠ 0`) to tie `ball 0 r` in weighted measure and perimeter.
2. **Canonical Megatheorem
   (`PaperLib.Geometry.MeasureTheory.chambers_logConvex_ball_isoperimetry`)**:
   - In dimension `2 ≤ Module.finrank ℝ E`, for every `C³` even convex function `w : ℝ → ℝ` and
     every `r > 0`, `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric E w r` holds.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - `PaperLib.Geometry.MeasureTheory.chambers_logConvex_ball_isoperimetry_of_convexOn_Ici`:
     `[0, ∞)` convexity interface.
   - `PaperLib.Geometry.MeasureTheory.chambers_radialWeightedPerimeter_ball_le`: weighted
     isoperimetric inequality `P_w(ball 0 r) ≤ P_w(s)` for equal weighted volume.
   - `PaperLib.Geometry.MeasureTheory.chambers_unique_centered_ball_of_lt`: unique centered-ball
     rigidity when `w 0 < w r`.
   - `PaperLib.Geometry.MeasureTheory.chambers_radialBallRadius_weightedPerimeter_le`: comparison
     bound against the equal-weighted-volume centered ball of radius
     `PaperLib.Geometry.MeasureTheory.radialBallRadius E w |s|_w`.
   - `PaperLib.Geometry.MeasureTheory.isRadialBallIsoperimetric_const`: unconditional
     constant-weight centered-ball isoperimetry and translated-ball equality rigidity
     (`2 ≤ finrank ℝ E`).

## Main results

- `PaperLib.Geometry.MeasureTheory.monotoneOn_Ici_of_contDiff_even_convexOn`,
  `PaperLib.Geometry.MeasureTheory.convexOn_univ_of_contDiff_even_convexOn_Ici`
- `PaperLib.Geometry.MeasureTheory.chambers_const_weight_base_case`,
  `PaperLib.Geometry.MeasureTheory.not_chambers_without_convexity`,
  `PaperLib.Geometry.MeasureTheory.not_unique_centered_ball_when_weight_const`
- `PaperLib.Geometry.MeasureTheory.chambers_logConvex_ball_isoperimetry`
- `PaperLib.Geometry.MeasureTheory.chambers_logConvex_ball_isoperimetry_of_convexOn_Ici`,
  `PaperLib.Geometry.MeasureTheory.chambers_radialWeightedPerimeter_ball_le`,
  `PaperLib.Geometry.MeasureTheory.chambers_unique_centered_ball_of_lt`,
  `PaperLib.Geometry.MeasureTheory.chambers_radialBallRadius_weightedPerimeter_le`,
  `PaperLib.Geometry.MeasureTheory.isRadialBallIsoperimetric_const`

## References

- G. R. Chambers, *Proof of the log-convex conjecture*, J. Eur. Math. Soc. (JEMS) **21** (2019),
  no. 8, 2301–2332, Theorems 1.1 & 1.2, `doi:10.4171/jems/885`.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, `doi:10.1017/cbo9781139108133`.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, `doi:10.1007/978-3-319-00227-9`.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, American Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/089`.

## Tags

weighted perimeter, log-convex density conjecture, radial isoperimetric inequality, Chambers theorem
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff ContDiff

namespace PaperLib.Geometry.MeasureTheory

universe u

/-! ### 1. Even-Convexity Equivalences, Base Cases, and Sharpness Counterexamples (under standard
  Lean axioms) -/

/-- Every `C¹` even function `w : ℝ → ℝ` that is convex on `[0, ∞)` is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_Ici_of_contDiff_even_convexOn {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (heven : Function.Even w) (hwc : ConvexOn ℝ (Ici 0) w) :
    MonotoneOn w (Ici 0) := by
  have hd : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hd0 : deriv w 0 = 0 := deriv_zero_of_even (hd 0) heven
  have hdw_mono : MonotoneOn (deriv w) (Ici 0) := hwc.monotoneOn_deriv fun t _ ↦ hd t
  exact monotoneOn_of_deriv_nonneg (convex_Ici 0) hw.continuous.continuousOn hd.differentiableOn
    fun x hx ↦ hd0 ▸ hdw_mono (mem_Ici.mpr le_rfl) (interior_subset hx) (interior_subset hx)

/-- Every `C¹` even function `w : ℝ → ℝ` that is convex on `[0, ∞)` is globally convex on `ℝ`. -/
theorem convexOn_univ_of_contDiff_even_convexOn_Ici {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (heven : Function.Even w) (hwc : ConvexOn ℝ (Ici 0) w) :
    ConvexOn ℝ univ w := by
  have hwm : MonotoneOn w (Ici 0) := monotoneOn_Ici_of_contDiff_even_convexOn hw heven hwc
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hw_abs (t : ℝ) : w |t| = w t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, heven t]
  calc w (a * x + b * y)
      = w |a * x + b * y| := (hw_abs _).symm
    _ ≤ w (a * |x| + b * |y|) := by
        refine hwm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (by positivity)) ?_
        calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
          _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * w |x| + b * w |y| :=
        hwc.2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab
    _ = a * w x + b * w y := by rw [hw_abs, hw_abs]

section StandardLeanAxiomsWitnesses

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Base case (under standard Lean axioms) of Chambers's theorem**: for every constant radial
exponent `w ≡ c` (`C³`, even, and convex on `ℝ`), centered balls `ball 0 r` minimize
`PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter` among measurable sets of equal
`PaperLib.Geometry.MeasureTheory.radialWeightedMeasure` in all dimensions `1 ≤ finrank ℝ E`. -/
theorem chambers_const_weight_base_case (h1 : 1 ≤ finrank ℝ E) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 3 (fun _ : ℝ ↦ c) ∧
      Function.Even (fun _ : ℝ ↦ c) ∧
      ConvexOn ℝ univ (fun _ : ℝ ↦ c) ∧
      ∀ s : Set E, MeasurableSet s →
        radialWeightedMeasure (fun _ ↦ c) s =
          radialWeightedMeasure (fun _ ↦ c) (ball (0 : E) r) →
        radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ≤
          radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) s :=
  ⟨contDiff_const, fun _ ↦ rfl, convexOn_const c convex_univ,
    fun _ hs hvol ↦ radialWeightedPerimeter_ball_le_of_const h1 c hr hs hvol⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (convexity)**: the smooth
(`C³`) even function `w(t) = -t^2` satisfies all regularity and symmetry hypotheses of Chambers's
theorem except convexity, and fails `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`
in every dimension `1 ≤ finrank ℝ E`. -/
theorem not_chambers_without_convexity (h1 : 1 ≤ finrank ℝ E) :
    ContDiff ℝ 3 (fun t : ℝ ↦ -(t ^ 2)) ∧
      Function.Even (fun t : ℝ ↦ -(t ^ 2)) ∧
      ∃ r : ℝ, 0 < r ∧ ¬ IsRadialBallIsoperimetric E (fun t ↦ -(t ^ 2)) r :=
  ⟨(contDiff_id.pow 2).neg, fun t ↦ by simp, not_isRadialBallIsoperimetric_neg_sq h1⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms) (`w 0 < w r` for unique
centering)**: for any constant exponent `w ≡ c` (`C³`, even, and convex on `ℝ`), omitting
`w 0 < w r` permits translated balls `ball x₀ r` (`x₀ ≠ 0`) with equal weighted volume and
perimeter to `ball 0 r` and positive symmetric-difference weighted measure. -/
theorem not_unique_centered_ball_when_weight_const (h1 : 1 ≤ finrank ℝ E) (c : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ContDiff ℝ 3 (fun _ : ℝ ↦ c) ∧
      Function.Even (fun _ : ℝ ↦ c) ∧
      ConvexOn ℝ univ (fun _ : ℝ ↦ c) ∧
      ∃ x₀ : E, x₀ ≠ 0 ∧
        radialWeightedMeasure (fun _ ↦ c) (ball x₀ r) =
          radialWeightedMeasure (fun _ ↦ c) (ball (0 : E) r) ∧
        radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball x₀ r) =
          radialWeightedPerimeter (fun _ ↦ c) (⊤ : Opens E) (ball (0 : E) r) ∧
        radialWeightedMeasure (fun _ ↦ c) (ball x₀ r ∆ ball (0 : E) r) ≠ 0 :=
  ⟨contDiff_const, fun _ ↦ rfl, convexOn_const c convex_univ,
    exists_translated_ball_radialWeightedPerimeter_eq_const h1 c hr⟩

end StandardLeanAxiomsWitnesses

/-! ### 2. Canonical Megatheorem: Chambers's Log-Convex Radial Ball Isoperimetry -/

/-- **Chambers's Log-Convex Radial Ball Isoperimetric Theorem** (G. R. Chambers, *Proof of the
log-convex conjecture*, J. Eur. Math. Soc. (JEMS) 21 (2019), no. 8, 2301–2332, Theorem 1.1 &
Theorem 1.2, `doi:10.4171/jems/885`): in any finite-dimensional real inner product space `E` of
dimension `2 ≤ Module.finrank ℝ E`, if `w : ℝ → ℝ` is `C³`, even, and convex on `ℝ`, then for
every radius `r > 0`, centered balls `ball 0 r` minimize
`PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter w ⊤` among all measurable subsets of
equal `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure w`, with equality if and only if
the competitor agrees `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure w`-a.e. with
`ball 0 r` or with an off-center ball `ball x₀ r` (`x₀ ≠ 0`) inside a flat plateau
`{‖x‖ ≤ r + ‖x₀‖}` where `w` equals `w 0`. -/
megatheorem chambers_logConvex_ball_isoperimetry
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ univ w)
    {r : ℝ} (hr : 0 < r) :
    IsRadialBallIsoperimetric E w r

/-! ### 3. Standard Corollaries of Chambers's Theorem -/

/-- `[0, ∞)` convexity specialization of
`PaperLib.Geometry.MeasureTheory.chambers_logConvex_ball_isoperimetry`: any `C³` even function
`w : ℝ → ℝ` convex on `[0, ∞)` automatically extends to a convex function on `ℝ` and satisfies
`PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric E w r` for all `r > 0`. -/
@[megatheorem_corollary]
theorem chambers_logConvex_ball_isoperimetry_of_convexOn_Ici
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ (Ici 0) w)
    {r : ℝ} (hr : 0 < r) :
    IsRadialBallIsoperimetric E w r :=
  chambers_logConvex_ball_isoperimetry h2 hw heven
    (convexOn_univ_of_contDiff_even_convexOn_Ici
      (hw.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 3)) heven hwc) hr

/-- Weighted perimeter minimality of `ball 0 r` among measurable sets of equal weighted measure for
`C³` even log-convex radial densities (`2 ≤ finrank ℝ E`). -/
@[megatheorem_corollary]
theorem chambers_radialWeightedPerimeter_ball_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ univ w)
    {r : ℝ} (hr : 0 < r) {s : Set E} (hs : MeasurableSet s)
    (hvol : radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) r)) :
    radialWeightedPerimeter w ⊤ (ball (0 : E) r) ≤ radialWeightedPerimeter w ⊤ s :=
  (chambers_logConvex_ball_isoperimetry h2 hw heven hwc hr s hs hvol).1

/-- Unique centered-ball rigidity for `C³` even convex radial exponents when `w 0 < w r`:
`P_w(ball 0 r) ≤ P_w(s)`, with equality iff `|s ∆ ball 0 r|_w = 0`. -/
@[megatheorem_corollary]
theorem chambers_unique_centered_ball_of_lt
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ univ w)
    {r : ℝ} (hr : 0 < r) (hwr : w 0 < w r) {s : Set E} (hs : MeasurableSet s)
    (hvol : radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) r)) :
    radialWeightedPerimeter w ⊤ (ball (0 : E) r) ≤ radialWeightedPerimeter w ⊤ s ∧
      (radialWeightedPerimeter w ⊤ s = radialWeightedPerimeter w ⊤ (ball (0 : E) r) ↔
        radialWeightedMeasure w (s ∆ ball (0 : E) r) = 0) := by
  obtain ⟨hle, heq⟩ := chambers_logConvex_ball_isoperimetry h2 hw heven hwc hr s hs hvol
  refine ⟨hle, heq.trans ⟨fun h ↦ h.elim id fun ⟨x₀, _, _, hconst⟩ ↦ ?_, Or.inl⟩⟩
  exact absurd (hconst r ⟨hr.le, by linarith [norm_nonneg x₀]⟩) hwr.ne'

/-- Comparison of `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter w ⊤ s` against the
centered ball of equal weighted measure
(`ball 0 (PaperLib.Geometry.MeasureTheory.radialBallRadius E w |s|_w)`) for any measurable set of
positive finite weighted measure. -/
@[megatheorem_corollary]
theorem chambers_radialBallRadius_weightedPerimeter_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (heven : Function.Even w) (hwc : ConvexOn ℝ univ w)
    {s : Set E} (hs : MeasurableSet s) (hpos : radialWeightedMeasure w s ≠ 0)
    (hfin : radialWeightedMeasure w s ≠ ⊤) :
    radialWeightedPerimeter w ⊤
        (ball (0 : E) (radialBallRadius E w (radialWeightedMeasure w s).toReal)) ≤
      radialWeightedPerimeter w ⊤ s := by
  have h1 : 1 ≤ Module.finrank ℝ E := by omega
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 3)
  have hwm : MonotoneOn w (Ici 0) :=
    monotoneOn_Ici_of_contDiff_even_convexOn hw1 heven (hwc.subset (subset_univ _) (convex_Ici 0))
  have hw0 : ∀ t ≥ 0, w 0 ≤ w t := fun t ht ↦ hwm le_rfl ht ht
  have hv_pos : 0 < (radialWeightedMeasure w s).toReal := ENNReal.toReal_pos hpos hfin
  set ϱ := radialBallRadius E w (radialWeightedMeasure w s).toReal
  have hϱ_pos : 0 < ϱ := radialBallRadius_pos h1 hw.continuous hw0 hv_pos
  have hB_lt : radialWeightedMeasure w (ball (0 : E) ϱ) < ⊤ :=
    radialWeightedMeasure_lt_top_of_isBounded hw.continuous isBounded_ball
  have hvol : radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) ϱ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hB_lt.ne]
    exact congrArg ENNReal.ofReal
      (radialBallVolume_radialBallRadius h1 hw.continuous hw0 hv_pos.le).symm
  exact chambers_radialWeightedPerimeter_ball_le h2 hw heven hwc hϱ_pos hs hvol

/-- Unconditional centered-ball weighted isoperimetry (including full translated-ball equality
characterization) for every constant radial exponent `w ≡ c` in dimensions `2 ≤ finrank ℝ E`. -/
@[megatheorem_corollary]
theorem isRadialBallIsoperimetric_const
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h2 : 2 ≤ Module.finrank ℝ E) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsRadialBallIsoperimetric E (fun _ ↦ c) r :=
  chambers_logConvex_ball_isoperimetry h2 contDiff_const (fun _ ↦ rfl)
    (convexOn_const c convex_univ) hr

/-! ### 4. Joint Non-Degenerate Domain Witnesses -/

-- Positive non-degenerate witness on `ℝ²` for the quadratic exponent `w(t) = t²` at radius `r = 1`.
example :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : MeasurableSpace E) (_ : BorelSpace E)
      (w : ℝ → ℝ) (r : ℝ),
      2 ≤ Module.finrank ℝ E ∧
        ContDiff ℝ 3 w ∧ Function.Even w ∧ ConvexOn ℝ univ w ∧ 0 < r ∧ w 0 < w r := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun t : ℝ ↦ t ^ 2, 1, ?_, contDiff_id.pow 2, fun t ↦ by simp, ?_, one_pos, ?_⟩
  · rw [finrank_euclideanSpace_fin]
  · exact convexOn_univ_of_contDiff_even_convexOn_Ici (contDiff_id.pow 2) (fun t ↦ by simp)
      (convexOn_pow 2)
  · norm_num

end PaperLib.Geometry.MeasureTheory

end
