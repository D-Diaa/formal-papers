module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Probability.Martingale.LpLimit

/-!
# Smooth Convex Positive-Part Approximation, Multi-Brownian 1D Itô Formula, and $p = 1$ BDG UI

Reusable multidimensional stochastic calculus infrastructure for `multiLocalItoIntegral` on raw
filtrations `ℱ` (without right-continuity, null-completion, or `Nonempty ι` hypotheses):

1. **Smooth $C^2(\mathbb{R})$ convex approximation of $y \mapsto \max(y, 0)$**:
   `PaperLib.ProbabilityTheory.posPartApprox` together with its pointwise bounds
   (`posPartApprox_nonneg`, `posPartApprox_le_max`, `max_sub_half_le_posPartApprox`), global $C^2$
   regularity (`contDiff_two_posPartApprox`), and first- and second-derivative estimates
   (`deriv_posPartApprox_of_nonpos`, `deriv_posPartApprox_nonneg`, `deriv_posPartApprox_le_one`,
   `deriv_deriv_posPartApprox_nonneg`, `deriv_posPartApprox_eq`, `deriv_deriv_posPartApprox_eq`).
2. **General finite-coordinate 1D $C^2(\mathbb{R})$ Itô formula**:
   `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_multiLocal` and its
   strongly predictable specialization `ito_formula_contDiff_multiLocal_predictable`, proved by
   joint energy-hitting localization across coordinates `i : ι` and Föllmer's pathwise Itô
   formula.
3. **Joint $p = 1$ BDG domination, true martingale, and uniform integrability**:
   `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.`
   `martingale_and_uniformIntegrable_multiLocalItoIntegral`,
   proving that finite $L^1$ expectation of the square root of the cumulative joint energy yields
   coordinatewise `LocallyBrownianIntegrable`, an integrable running-supremum bound `S`, the true
   `(ℱ, P)`-martingale property, and `UniformIntegrable · 1 P`.

## Main definitions

* `PaperLib.ProbabilityTheory.posPartApprox`

## Main results

* `PaperLib.ProbabilityTheory.posPartApprox_of_nonpos`,
  `PaperLib.ProbabilityTheory.posPartApprox_nonneg`,
  `PaperLib.ProbabilityTheory.posPartApprox_le_max`,
  `PaperLib.ProbabilityTheory.max_sub_half_le_posPartApprox`,
  `PaperLib.ProbabilityTheory.contDiff_two_posPartApprox`,
  `PaperLib.ProbabilityTheory.deriv_posPartApprox_of_nonpos`,
  `PaperLib.ProbabilityTheory.deriv_posPartApprox_nonneg`,
  `PaperLib.ProbabilityTheory.deriv_posPartApprox_le_one`,
  `PaperLib.ProbabilityTheory.deriv_deriv_posPartApprox_nonneg`,
  `PaperLib.ProbabilityTheory.deriv_posPartApprox_eq`,
  `PaperLib.ProbabilityTheory.deriv_deriv_posPartApprox_eq`.
* `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_multiLocal`,
  `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.`
  `ito_formula_contDiff_multiLocal_predictable`.
* `PaperLib.ProbabilityTheory.IsFilteredIndepPreBrownian.`
  `martingale_and_uniformIntegrable_multiLocalItoIntegral`.

## References

* Ph. Briand, B. Delyon, Y. Hu, E. Pardoux, and L. Stoica, *Lp solutions of backward stochastic
  differential equations*, Stochastic Processes Appl. 108 (2003), no. 1, 109–129.
* H. Kunita and S. Watanabe, *On Square Integrable Martingales*, Nagoya Math. J. 30 (1967),
  209–245.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1998.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Smooth `C²(ℝ)` convex approximation of `y ↦ max y 0` -/

section PosPartApprox

/-- Smooth $C^2(\mathbb{R})$ convex approximation of $y \mapsto \max(y, 0)$ with parameter
$\delta > 0$: vanishes on $(-\infty, 0]$, equals $\frac{y^3}{\delta^2}(1 - \frac{y}{2\delta})$
on $(0, \delta]$, and equals $y - \frac{\delta}{2}$ on $(\delta, \infty)$. -/
@[expose]
def posPartApprox (δ y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ δ then y ^ 3 / δ ^ 2 * (1 - y / (2 * δ))
  else y - δ / 2

/-- Pointwise unfolding lemma for `PaperLib.ProbabilityTheory.posPartApprox`. -/
theorem posPartApprox_def (δ y : ℝ) :
    posPartApprox δ y =
      if y ≤ 0 then 0
      else if y ≤ δ then y ^ 3 / δ ^ 2 * (1 - y / (2 * δ))
      else y - δ / 2 := rfl

/-- `posPartApprox δ` vanishes on `(-∞, 0]`. -/
@[simp]
theorem posPartApprox_of_nonpos (δ : ℝ) {y : ℝ} (hy : y ≤ 0) : posPartApprox δ y = 0 := by
  rw [posPartApprox_def, ite_eq_left hy]

private def posPartApproxDeriv (δ y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ δ then 3 * y ^ 2 / δ ^ 2 - 2 * y ^ 3 / δ ^ 3
  else 1

private def posPartApproxSecondDeriv (δ y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ δ then 6 * y * (δ - y) / δ ^ 3
  else 0

private lemma continuous_posPartApprox {δ : ℝ} (hδ : 0 < δ) : Continuous (posPartApprox δ) := by
  rw [show posPartApprox δ = fun y ↦
      if y ≤ 0 then 0 else if y ≤ δ then y ^ 3 / δ ^ 2 * (1 - y / (2 * δ)) else y - δ / 2 by
    ext y; exact posPartApprox_def δ y]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    rintro y rfl; field_simp [hδ.ne']
  · rintro y rfl; simp [hδ.le]

private lemma continuous_posPartApproxDeriv {δ : ℝ} (hδ : 0 < δ) :
    Continuous (posPartApproxDeriv δ) := by
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    rintro y rfl; field_simp [hδ.ne']; ring
  · rintro y rfl; simp [hδ.le]

private lemma continuous_posPartApproxSecondDeriv {δ : ℝ} (hδ : 0 < δ) :
    Continuous (posPartApproxSecondDeriv δ) := by
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    rintro y rfl; simp
  · rintro y rfl; simp [hδ.le]

private lemma hasDerivAt_of_eventually_nhdsWithin {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hL : ∀ᶠ y in 𝓝[<] a, HasDerivAt f (g y) y)
    (hR : ∀ᶠ y in 𝓝[>] a, HasDerivAt f (g y) y) :
    HasDerivAt f (g a) a := by
  have hdiffL : DifferentiableOn ℝ f {y | HasDerivAt f (g y) y} := fun y hy ↦
    hy.differentiableAt.differentiableWithinAt
  have hlimL : Tendsto (fun y ↦ deriv f y) (𝓝[<] a) (𝓝 (g a)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hL.mono fun _ hy ↦ hy.deriv.symm)
  have hlimR : Tendsto (fun y ↦ deriv f y) (𝓝[>] a) (𝓝 (g a)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hR.mono fun _ hy ↦ hy.deriv.symm)
  have hIic : HasDerivWithinAt f (g a) (Iic a) a :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hdiffL hf.continuousWithinAt hL hlimL
  have hIci : HasDerivWithinAt f (g a) (Ici a) a :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hdiffL hf.continuousWithinAt hR hlimR
  simpa [Iic_union_Ici] using hIic.union hIci

private lemma hasDerivAt_posPartApprox_off {δ : ℝ} (hδ : 0 < δ) {y : ℝ}
    (hy0 : y ≠ 0) (hyδ : y ≠ δ) :
    HasDerivAt (posPartApprox δ) (posPartApproxDeriv δ y) y := by
  rcases lt_or_gt_of_ne hy0 with hlt0 | hgt0
  · refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_ |>.congr_deriv (by
      simp [posPartApproxDeriv, hlt0.le])
    filter_upwards [Iio_mem_nhds hlt0] with z (hz : z < 0)
    exact posPartApprox_of_nonpos δ hz.le
  · rcases lt_or_gt_of_ne hyδ with hltδ | hgtδ
    · have hmid : HasDerivAt (fun z : ℝ ↦ z ^ 3 / δ ^ 2 * (1 - z / (2 * δ)))
          (3 * y ^ 2 / δ ^ 2 - 2 * y ^ 3 / δ ^ 3) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3 / δ ^ 2) (3 * y ^ 2 / δ ^ 2) y := by
          simpa using (hasDerivAt_pow 3 y).div_const (δ ^ 2)
        have h2 : HasDerivAt (fun z : ℝ ↦ 1 - z / (2 * δ)) (-(1 / (2 * δ))) y := by
          simpa using ((hasDerivAt_id y).div_const (2 * δ)).const_sub 1
        refine (h1.mul h2).congr_deriv ?_
        field_simp [hδ.ne']; ring
      refine (hmid.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hgt0 hltδ] with z hz
        rw [posPartApprox_def, ite_eq_right hz.1.not_ge, ite_eq_left hz.2.le]
      · simp [posPartApproxDeriv, hgt0.not_ge, hltδ.le]
    · refine (((hasDerivAt_id y).sub_const (δ / 2)).congr_of_eventuallyEq ?_).congr_deriv (by
        simp [posPartApproxDeriv, (hδ.trans hgtδ).not_ge, hgtδ.not_ge])
      filter_upwards [Ioi_mem_nhds hgtδ] with z (hz : δ < z)
      rw [posPartApprox_def, ite_eq_right (hδ.trans hz).not_ge, ite_eq_right hz.not_ge]
      rfl

private lemma hasDerivAt_posPartApprox {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (posPartApprox δ) (posPartApproxDeriv δ y) y := by
  by_cases hy0 : y = 0
  · subst hy0
    refine hasDerivAt_of_eventually_nhdsWithin (continuous_posPartApprox hδ).continuousAt
      (continuous_posPartApproxDeriv hδ).continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      exact hasDerivAt_posPartApprox_off hδ hz.ne (hz.trans hδ).ne
    · filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
      exact hasDerivAt_posPartApprox_off hδ hz.1.ne' hz.2.ne
  · by_cases hyδ : y = δ
    · subst y
      refine hasDerivAt_of_eventually_nhdsWithin (continuous_posPartApprox hδ).continuousAt
        (continuous_posPartApproxDeriv hδ).continuousAt ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT hδ] with z hz
        exact hasDerivAt_posPartApprox_off hδ hz.1.ne' hz.2.ne
      · filter_upwards [self_mem_nhdsWithin] with z (hz : δ < z)
        exact hasDerivAt_posPartApprox_off hδ (hδ.trans hz).ne' hz.ne'
    · exact hasDerivAt_posPartApprox_off hδ hy0 hyδ

private lemma hasDerivAt_posPartApproxDeriv_off {δ : ℝ} (hδ : 0 < δ) {y : ℝ}
    (hy0 : y ≠ 0) (hyδ : y ≠ δ) :
    HasDerivAt (posPartApproxDeriv δ) (posPartApproxSecondDeriv δ y) y := by
  rcases lt_or_gt_of_ne hy0 with hlt0 | hgt0
  · refine ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by
      simp [posPartApproxSecondDeriv, hlt0.le])
    filter_upwards [Iio_mem_nhds hlt0] with z (hz : z < 0)
    simp [posPartApproxDeriv, hz.le]
  · rcases lt_or_gt_of_ne hyδ with hltδ | hgtδ
    · have hmid : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 / δ ^ 2 - 2 * z ^ 3 / δ ^ 3)
          (6 * y * (δ - y) / δ ^ 3) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 / δ ^ 2) (3 * (2 * y) / δ ^ 2) y := by
          simpa using ((hasDerivAt_pow 2 y).const_mul 3).div_const (δ ^ 2)
        have h2 : HasDerivAt (fun z : ℝ ↦ 2 * z ^ 3 / δ ^ 3) (2 * (3 * y ^ 2) / δ ^ 3) y := by
          simpa using ((hasDerivAt_pow 3 y).const_mul 2).div_const (δ ^ 3)
        refine (h1.sub h2).congr_deriv ?_
        field_simp [hδ.ne']; ring
      refine (hmid.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hgt0 hltδ] with z hz
        simp [posPartApproxDeriv, hz.1.not_ge, hz.2.le]
      · simp [posPartApproxSecondDeriv, hgt0.not_ge, hltδ.le]
    · refine ((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by
        simp [posPartApproxSecondDeriv, (hδ.trans hgtδ).not_ge, hgtδ.not_ge])
      filter_upwards [Ioi_mem_nhds hgtδ] with z (hz : δ < z)
      simp [posPartApproxDeriv, (hδ.trans hz).not_ge, hz.not_ge]

private lemma hasDerivAt_posPartApproxDeriv {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    HasDerivAt (posPartApproxDeriv δ) (posPartApproxSecondDeriv δ y) y := by
  by_cases hy0 : y = 0
  · subst hy0
    refine hasDerivAt_of_eventually_nhdsWithin (continuous_posPartApproxDeriv hδ).continuousAt
      (continuous_posPartApproxSecondDeriv hδ).continuousAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      exact hasDerivAt_posPartApproxDeriv_off hδ hz.ne (hz.trans hδ).ne
    · filter_upwards [Ioo_mem_nhdsGT hδ] with z hz
      exact hasDerivAt_posPartApproxDeriv_off hδ hz.1.ne' hz.2.ne
  · by_cases hyδ : y = δ
    · subst y
      refine hasDerivAt_of_eventually_nhdsWithin (continuous_posPartApproxDeriv hδ).continuousAt
        (continuous_posPartApproxSecondDeriv hδ).continuousAt ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT hδ] with z hz
        exact hasDerivAt_posPartApproxDeriv_off hδ hz.1.ne' hz.2.ne
      · filter_upwards [self_mem_nhdsWithin] with z (hz : δ < z)
        exact hasDerivAt_posPartApproxDeriv_off hδ (hδ.trans hz).ne' hz.ne'
    · exact hasDerivAt_posPartApproxDeriv_off hδ hy0 hyδ

/-- `posPartApprox δ y` is everywhere nonnegative for `0 < δ`. -/
theorem posPartApprox_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 ≤ posPartApprox δ y := by
  rw [posPartApprox_def]
  split_ifs with hy0 hyδ
  · exact le_rfl
  · have hy_pos : 0 < y := lt_of_not_ge hy0
    have hfac : 0 ≤ 1 - y / (2 * δ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    exact mul_nonneg (div_nonneg (pow_nonneg hy_pos.le 3) (sq_nonneg δ)) hfac
  · linarith [lt_of_not_ge hyδ]

/-- `posPartApprox δ y` is bounded above by `max y 0` for `0 < δ`. -/
theorem posPartApprox_le_max {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : posPartApprox δ y ≤ max y 0 := by
  rw [posPartApprox_def]
  split_ifs with hy0 hyδ
  · exact le_max_right y 0
  · have hy_pos : 0 < y := lt_of_not_ge hy0
    rw [max_eq_left hy_pos.le]
    have h1 : y ^ 2 / δ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hδ)]
      exact pow_le_pow_left₀ hy_pos.le hyδ 2
    have h2 : 1 - y / (2 * δ) ≤ 1 := sub_le_self _ (div_nonneg hy_pos.le (by positivity))
    have hfac_nn : 0 ≤ 1 - y / (2 * δ) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    calc y ^ 3 / δ ^ 2 * (1 - y / (2 * δ))
        = y * ((y ^ 2 / δ ^ 2) * (1 - y / (2 * δ))) := by ring
      _ ≤ y * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 hfac_nn zero_le_one) hy_pos.le
      _ = y := by ring
  · have hy_pos : 0 < y := hδ.trans (lt_of_not_ge hyδ)
    rw [max_eq_left hy_pos.le]
    linarith

/-- Lower approximation bound `max y 0 - δ / 2 ≤ posPartApprox δ y` for `0 < δ`. -/
theorem max_sub_half_le_posPartApprox {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    max y 0 - δ / 2 ≤ posPartApprox δ y := by
  rw [posPartApprox_def]
  split_ifs with hy0 hyδ
  · rw [max_eq_right hy0]; linarith
  · have hy_pos : 0 < y := lt_of_not_ge hy0
    rw [max_eq_left hy_pos.le, ← sub_nonneg]
    have hid : y ^ 3 / δ ^ 2 * (1 - y / (2 * δ)) - (y - δ / 2) =
        (δ - y) ^ 3 * (δ + y) / (2 * δ ^ 3) := by
      field_simp [hδ.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hyδ) 3) (by linarith))
      (by positivity)
  · have hy_pos : 0 < y := hδ.trans (lt_of_not_ge hyδ)
    rw [max_eq_left hy_pos.le]

/-- `posPartApprox δ` is `C²` on `ℝ` for `0 < δ`. -/
theorem contDiff_two_posPartApprox {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (posPartApprox δ) := by
  rw [← one_add_one_eq_two, contDiff_succ_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_posPartApprox hδ y).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  have hd1 : deriv (posPartApprox δ) = posPartApproxDeriv δ :=
    funext fun y ↦ (hasDerivAt_posPartApprox hδ y).deriv
  have hd2 : deriv (deriv (posPartApprox δ)) = posPartApproxSecondDeriv δ := by
    rw [hd1]; exact funext fun y ↦ (hasDerivAt_posPartApproxDeriv hδ y).deriv
  rw [hd1]
  refine ⟨fun y ↦ (hasDerivAt_posPartApproxDeriv hδ y).differentiableAt, ?_⟩
  simpa only [← hd1, hd2] using continuous_posPartApproxSecondDeriv hδ

/-- Closed-form first derivative of `posPartApprox δ` for `0 < δ`. -/
theorem deriv_posPartApprox_eq {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    deriv (posPartApprox δ) y =
      if y ≤ 0 then 0
      else if y ≤ δ then 3 * y ^ 2 / δ ^ 2 - 2 * y ^ 3 / δ ^ 3
      else 1 :=
  (hasDerivAt_posPartApprox hδ y).deriv

/-- Closed-form second derivative of `posPartApprox δ` for `0 < δ`. -/
theorem deriv_deriv_posPartApprox_eq {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    deriv (deriv (posPartApprox δ)) y =
      if y ≤ 0 then 0
      else if y ≤ δ then 6 * y * (δ - y) / δ ^ 3
      else 0 := by
  have hd1 : deriv (posPartApprox δ) = posPartApproxDeriv δ :=
    funext fun z ↦ (hasDerivAt_posPartApprox hδ z).deriv
  rw [hd1]
  exact (hasDerivAt_posPartApproxDeriv hδ y).deriv

/-- The first derivative of `posPartApprox δ` vanishes on `(-∞, 0]` for `0 < δ`. -/
theorem deriv_posPartApprox_of_nonpos {δ : ℝ} (hδ : 0 < δ) {y : ℝ} (hy : y ≤ 0) :
    deriv (posPartApprox δ) y = 0 := by
  rw [deriv_posPartApprox_eq hδ, ite_eq_left hy]

/-- The first derivative of `posPartApprox δ` is everywhere nonnegative for `0 < δ`. -/
theorem deriv_posPartApprox_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 ≤ deriv (posPartApprox δ) y := by
  rw [deriv_posPartApprox_eq hδ]
  split_ifs with hy0 hyδ
  · exact le_rfl
  · have hid : 3 * y ^ 2 / δ ^ 2 - 2 * y ^ 3 / δ ^ 3 =
        y ^ 2 * (3 * δ - 2 * y) / δ ^ 3 := by
      field_simp [hδ.ne']
    rw [hid]
    exact div_nonneg (mul_nonneg (sq_nonneg y) (by linarith)) (pow_nonneg hδ.le 3)
  · exact zero_le_one

/-- The first derivative of `posPartApprox δ` is everywhere at most `1` for `0 < δ`. -/
theorem deriv_posPartApprox_le_one {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    deriv (posPartApprox δ) y ≤ 1 := by
  rw [deriv_posPartApprox_eq hδ]
  split_ifs with hy0 hyδ
  · exact zero_le_one
  · rw [← sub_nonneg]
    have _hy_pos : 0 < y := lt_of_not_ge hy0
    have hid : 1 - (3 * y ^ 2 / δ ^ 2 - 2 * y ^ 3 / δ ^ 3) =
        (δ - y) ^ 2 * (δ + 2 * y) / δ ^ 3 := by
      field_simp [hδ.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (pow_nonneg hδ.le 3)
  · exact le_rfl

/-- The second derivative of `posPartApprox δ` is everywhere nonnegative (convexity) for `0 < δ`. -/
theorem deriv_deriv_posPartApprox_nonneg {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 ≤ deriv (deriv (posPartApprox δ)) y := by
  rw [deriv_deriv_posPartApprox_eq hδ]
  split_ifs with hy0 hyδ
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (lt_of_not_ge hy0).le)
      (sub_nonneg.mpr hyδ)) (pow_nonneg hδ.le 3)
  · exact le_rfl

end PosPartApprox

/-! ### Section 2: Joint localization and multi-Brownian 1D `C²` Itô formula -/

section MultiLocalItoFormula

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma exists_joint_localizingSequence_brownianIntegrable
    {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {σ : ι → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ ν P ∧ Monotone ν ∧
      (∀ n ω, (0 : WithTop ℝ≥0) < ν n ω) ∧
      ∀ n i, BrownianIntegrable ℱ P
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ ν n ω then σ i t ω else 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose τ hτ_loc hτ_mono hτ_pos hτ_bi using fun i ↦
    (hσ i).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Finset.univ.inf (fun i ↦ τ i n ω)
  have hlt_inf_iff {n : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < ν n ω ↔ a < ⊤ ∧ ∀ i : ι, a < τ i n ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h i; exact h.trans_le (Finset.inf_le (Finset.mem_univ i))
      · intro h
        by_cases hne : (Finset.univ : Finset ι).Nonempty
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τ i n ω) hne
          have hinf : ν n ω = τ i₀ n ω :=
            le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
              (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
          exact hinf.symm ▸ h i₀
        · have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          dsimp only [ν]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
  have hν_stop (n : ℕ) : IsStoppingTime ℱ (ν n) := by
    intro t
    have heq : {ω | ν n ω ≤ (t : WithTop ℝ≥0)} = ⋃ i : ι, {ω | τ i n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h; by_contra hno; push Not at hno
        exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
      · rintro ⟨i, hi⟩; exact (Finset.inf_le (Finset.mem_univ i)).trans hi
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτ_loc i).isStoppingTime n t
  have hν_mono : Monotone ν := fun _ _ hnm ω ↦
    Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτ_mono i hnm ω)
  have hν_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < ν n ω :=
    hlt_inf_iff.mpr ⟨WithTop.coe_lt_top 0, fun i ↦ hτ_pos i n ω⟩
  have hν_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ν n ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hτ_loc i).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    have hev : ∀ i : ι, ∀ᶠ n in atTop, a < τ i n ω := fun i ↦
      (tendsto_order.mp (hω i)).1 a ha
    filter_upwards [Filter.eventually_all.mpr hev] with n hn
    exact hlt_inf_iff.mpr ⟨ha, hn⟩
  refine ⟨ν, ⟨⟨hν_stop, hν_top⟩, .of_forall fun ω _ _ hnm ↦ hν_mono hnm ω⟩, hν_mono, hν_pos,
    fun n i ↦ ?_⟩
  have heq : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ ν n ω then σ i t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ ν n ω then
        (if (t : WithTop ℝ≥0) ≤ τ i n ω then σ i t ω else 0) else 0 := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ ν n ω
    · rw [ite_eq_left h, ite_eq_left h,
        ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j n ω) (Finset.mem_univ i)))]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]; exact (hτ_bi i n).ite_le (hν_stop n)

private lemma integrableOn_ito_multi_drift {ι : Type*} [Fintype ι]
    {g₁ g₂ b : ℝ≥0 → ℝ} {σ : ι → ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : ∀ i, IntegrableOn (fun s ↦ (σ i s) ^ 2) (Ioc 0 t) nnvolume) :
    IntegrableOn (fun s ↦ g₁ s * b s) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * g₂ s * ∑ i : ι, (σ i s) ^ 2) (Iic t) nnvolume := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  have hσ_sum : IntegrableOn (fun s ↦ ∑ i : ι, (σ i s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr (integrable_finsetSum Finset.univ fun i _ ↦ hσ i)
  have hsm₁ : AEStronglyMeasurable g₁ (nnvolume.restrict (Iic t)) :=
    (hg₁.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  have hsm₂ : AEStronglyMeasurable g₂ (nnvolume.restrict (Iic t)) :=
    (hg₂.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
  refine ⟨(hb.norm.const_mul C₁).mono' (hsm₁.mul hb.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC₁ s ⟨zero_le, hs⟩) (abs_nonneg _)),
    (hσ_sum.const_mul ((1 / 2) * C₂)).mono'
      ((aestronglyMeasurable_const.mul hsm₂).mul hσ_sum.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        have hsum_nn : 0 ≤ ∑ i : ι, (σ i s) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hsum_nn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC₂ s ⟨zero_le, hs⟩) (by positivity))
          hsum_nn)⟩

private lemma ae_continuousOn_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma ito_formula_contDiff_multiLocal_fixed_time
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    {σ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t,
      X s ω = X 0 ω + multiLocalItoIntegral hB σ s ω + ∫ u in Iic s, b u ω ∂nnvolume) :
    (fun ω ↦ f (X t ω) - f (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hS := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc
    (G := fun s ω ↦ deriv f (X s ω))
    (fun s ↦ hdf_cont.measurable.comp (hX_ad s)) (hX_cont.mono fun _ h ↦ hdf_cont.comp h)
    hX_ad hσ hb hX
  have hG_pred_eq : multiLocalItoIntegral hB
      (fun i s ω' ↦ predictableLeftSample (fun u ω'' ↦ deriv f (X u ω'')) s ω' * σ i s ω') ≡ᵐ[P]
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') := by
    have hcoord (i : ι) := (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist
      (hc i) ((hσ i).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ deriv f (X u ω))
          fun u ↦ (hdf_cont.measurable.comp (hX_ad u)).stronglyMeasurable)
        (hX_cont.mono fun ω hcω ↦ (hdf_cont.comp hcω).congr fun s ↦ by
          dsimp only [Function.comp_apply]
          exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
            (hdf_cont.comp hcω) s).symm))
      (hG_loc i).isStronglyPredictable fun _ ↦ hX_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ deriv f (X u ω'))
          (hdf_cont.comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω s
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hω i s
  obtain ⟨ν, hν_loc, -, -, hν_bi⟩ := exists_joint_localizingSequence_brownianIntegrable hσ
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      f (X t ω) - f (X 0 ω) =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
        ∫ s in Iic t, (deriv f (X s ω) * b s ω +
          (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
    let σR (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0
    have hσR_sq_ae : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ ∑ i : ι, (σR i s ω) ^ 2) (Ioc 0 S) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hν_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω S
      exact integrable_finsetSum Finset.univ fun i _ ↦ hω i S
    have hclip (u : ℝ≥0) (hu : u ≤ t) : TendstoInMeasure P
        (fun m ω ↦ covariationSum (fun s ↦ indepMultiIto hB σR s ω)
          (fun s ↦ indepMultiIto hB σR s ω) (fun k ↦ min (uniformNNRealGrid t m k) u))
        atTop (fun ω ↦ ∫ s in Ioc 0 u, ∑ i : ι, (σR i s ω) ^ 2 ∂nnvolume) := by
      refine (hB.tendstoInMeasure_covariationSum_indepMultiIto hc (hν_bi R)
        (fun m ↦ isGridPartition_min hu (hπ m))
        (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
          (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u))
          hmesh)).congr_right ?_
      filter_upwards [ae_all_iff.mpr fun i ↦
        (hν_bi R i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
      simp only [multiItoQuadVar_apply, itoQuadVar_apply]
      exact (integral_finsetSum Finset.univ fun i _ ↦ hω i u).symm
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_hasPathwiseQuadVarAlong_of_tendstoInMeasure
      (M := indepMultiIto hB σR) (g := fun s ω ↦ ∑ i : ι, (σR i s ω) ^ 2)
      (hB.ae_continuous_indepMultiIto hc (hν_bi R))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσR_sq_ae hπ hmesh hclip
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hX, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq, hqv,
      hS_ae, ae_all_iff.mpr fun i ↦
        (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
          (hc i) (hσ i) (hν_loc.isStoppingTime R) (hν_bi R i),
      hG_pred_eq.ae_eq_eval t]
      with ω hcX hbω hXω hσsq ⟨hgω, hqvω⟩ hSω hstop hGeq htν
    have hAbv := continuousOn_and_bv_real_integral (X 0 ω) ((integrableOn_Iic_iff_Ioc t).mp hbω)
    have hqv_X : HasPathwiseQuadVarAlong (fun r ↦ X r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hgω) 0 (t : ℝ) atTop
        (fun k i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ)) := by
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hasPathwiseQuadVarAlong_comp_nat hqvω hψ).add_of_boundedVariationOn t.coe_nonneg
          hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hloc_eq :
          multiLocalItoIntegral hB σ r.toNNReal ω = indepMultiIto hB σR r.toNNReal ω := by
        simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hst := hstop i r.toNNReal
        rwa [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr_le).trans htν.le)] at hst
      dsimp only [Pi.add_apply]
      rw [hXω r.toNNReal hr_le, hloc_eq, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
    have hpath := hqv_X.tendsto_leftItoSum_comp t.coe_nonneg hf
    rw [Real.toNNReal_coe, Real.toNNReal_zero, setIntegral_densityStieltjes_eq _ hgω t
      (h := fun r ↦ deriv (deriv f) (X r.toNNReal ω))
      ((hddf_cont.comp (hcX.comp continuous_real_toNNReal)).continuousOn)] at hpath
    have hSω' : Tendsto (fun k ↦ leftItoSum (deriv f ∘ fun r : ℝ ↦ X r.toNNReal ω)
        (fun r : ℝ ↦ X r.toNNReal ω) (fun i ↦ (uniformNNRealGrid t (φ (ψ k)) i : ℝ))) atTop
        (𝓝 (multiLocalItoIntegral hB
            (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
          ∫ s in Iic t, deriv f (X s ω) * b s ω ∂nnvolume)) := by
      rw [← hGeq]; refine hSω.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Real.toNNReal_coe, uniformNNRealGrid_apply,
        Fin.val_castSucc, Fin.val_succ]
    have heq := tendsto_nhds_unique hSω' hpath
    have hsq_eq : ∫ s in Ioc 0 t, deriv (deriv f) (X s ω) * (∑ i : ι, (σR i s ω) ^ 2) ∂nnvolume =
        ∫ s in Iic t, deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume := by
      rw [integral_Iic_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [σR]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le)]
    obtain ⟨hI1, hI2⟩ := integrableOn_ito_multi_drift (g₁ := fun s ↦ deriv f (X s ω))
      (g₂ := fun s ↦ deriv (deriv f) (X s ω))
      (hdf_cont.comp hcX).continuousOn (hddf_cont.comp hcX).continuousOn hbω fun i ↦ hσsq i t
    simp_rw [Real.toNNReal_coe] at heq; rw [hsq_eq] at heq
    rw [integral_add hI1 hI2, show ∫ s in Iic t,
      (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2 ∂nnvolume by
      simp_rw [mul_assoc]; exact integral_const_mul _ _]
    linarith
  filter_upwards [hν_loc.tendsto_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

end MultiLocalItoFormula

namespace IsFilteredIndepPreBrownian

/-- **Multidimensional 1D `C²` Itô formula for `multiLocalItoIntegral`** on a raw filtration `ℱ`:
simultaneous `P`-almost-sure identity for all `t ≤ T`, valid for arbitrary `[Fintype ι]`
(including `IsEmpty ι`). -/
theorem ito_formula_contDiff_multiLocal
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    {σ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hddf_cont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv').continuous_deriv
      le_rfl
  have hG_loc (i : ι) := locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ deriv f (X s ω) * b s ω +
      (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) (Iic T) nnvolume := by
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ (hσ i).ae_integrableOn_sq]
      with ω hcX hbω hσsq
    have h := integrableOn_ito_multi_drift (hdf_cont.comp hcX).continuousOn
      (hddf_cont.comp hcX).continuousOn hbω fun i ↦ hσsq i T
    exact h.1.add h.2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_multiLocal_fixed_time hB hc hf t
    hX_ad hX_cont hσ (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ h ↦ ((hf.continuous.comp h).sub continuous_const).continuousOn)
    (ae_continuousOn_ito_rhs (hB.ae_continuous_multiLocalItoIntegral hc hG_loc) hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_multiLocal` where
`deriv f (X s ω')` appears directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiff_multiLocal_predictable
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {X b : ℝ≥0 → Ω → ℝ}
    {σ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ s in Iic t, b s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, f (X t ω) - f (X 0 ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ deriv f (X s ω') * σ i s ω') t ω +
      ∫ s in Iic t, (deriv f (X s ω) * b s ω +
        (1 / 2) * deriv (deriv f) (X s ω) * ∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume := by
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hcoord (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ deriv f (X s ω') * σ i s ω') := by
    have hdf_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv f (X s ω) * σ i s ω) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((hf.continuous_deriv (by norm_num)).stronglyMeasurable.comp_measurable
        hX_pred.measurable).mul (hσ i).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hc i)
      (locallyBrownianIntegrable_deriv_comp_mul hf hX_ad hX_cont (hσ i)) hdf_pred fun _ ↦
        hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
          rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [ito_formula_contDiff_multiLocal hB hc hf hX_ad hX_cont hσ hb hX,
    ae_all_iff.mpr hcoord] with ω hito heq t ht
  have hsum : multiLocalItoIntegral hB
      (fun i s ω' ↦ deriv f (predictableLeftSample X s ω') * σ i s ω') t ω =
      multiLocalItoIntegral hB (fun i s ω' ↦ deriv f (X s ω') * σ i s ω') t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]
  exact hito t ht

end IsFilteredIndepPreBrownian

/-! ### Section 3: Joint `p = 1` BDG UI martingale theorem for `multiLocalItoIntegral` -/

section JointBDGOneUI

private lemma ofReal_integral_le_lintegral_ofReal {f : ℝ≥0 → ℝ} (hf : ∀ s, 0 ≤ f s)
    (T : ℝ≥0) :
    ENNReal.ofReal (∫ s in Ioc 0 T, f s ∂nnvolume) ≤
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (f s) ∂nnvolume := by
  by_cases hi : IntegrableOn f (Ioc 0 T) nnvolume
  · rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

private lemma locallyBrownianIntegrable_of_bdg1 {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {σ : ι → ℝ≥0 → Ω → ℝ}
    (hσ_pred : ∀ i, IsStronglyPredictable ℱ (σ i))
    (hσ_bdg1 : ∫⁻ ω,
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ) ∂P < ⊤) :
    ∀ i, LocallyBrownianIntegrable ℱ P (σ i) := by
  have hmeas_sum : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (∑ i : ι, (σ i p.1 p.2) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp <|
      Finset.measurable_sum Finset.univ fun i _ ↦
        (((hσ_pred i).mono ℱ.predictable_le_prod).measurable.pow_const 2)
  have hmeas_E : Measurable
      (fun ω ↦ ∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) :=
    hmeas_sum.lintegral_prod_left'
  have hmeas_G : Measurable
      (fun ω ↦ (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)) :=
    hmeas_E.pow_const _
  have hae_fin : ∀ᵐ ω ∂P,
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume < ⊤ := by
    filter_upwards [ae_lt_top hmeas_G hσ_bdg1.ne] with ω hω
    by_contra hnot
    rw [top_le_iff.mp (le_of_not_gt hnot), ENNReal.top_rpow_of_pos (by norm_num)] at hω
    exact lt_irrefl ⊤ hω
  intro i
  refine ⟨hσ_pred i, hae_fin.mono fun ω hfin T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmeas_s : Measurable (fun s : ℝ≥0 ↦ σ i s ω) :=
    ((hσ_pred i).mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
  refine (memLp_two_iff_integrable_sq hmeas_s.aestronglyMeasurable).mpr
    ⟨(hmeas_s.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  calc ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((σ i s ω) ^ 2) ∂nnvolume
      ≤ ∫⁻ s, ENNReal.ofReal (∑ j : ι, (σ j s ω) ^ 2) ∂nnvolume := by
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun s ↦ ?_)
        exact ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j s ω)) (Finset.mem_univ i))
    _ < ⊤ := hfin

private lemma integrable_sup_multiLocalItoIntegral_of_bdg1 {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B σ : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hσ_loc : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hσ_bdg1 : ∫⁻ ω,
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ) ∂P < ⊤) :
    ∃ (S : Ω → ℝ) (ν : ℕ → Ω → WithTop ℝ≥0),
      IsLocalizingSequence ℱ ν P ∧
      (∀ n i, BrownianIntegrable ℱ P
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ ν n ω then σ i t ω else 0)) ∧
      Integrable S P ∧ (∀ ω, 0 ≤ S ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |multiLocalItoIntegral hB σ t ω| ≤ S ω := by
  classical
  have := hB.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := multiLocalItoIntegral hB σ
  have hM_sa : StronglyAdapted ℱ M :=
    (hB.isStronglyPredictable_multiLocalItoIntegral σ).stronglyAdapted
  obtain ⟨ν, hν_loc, -, -, hν_bi⟩ := exists_joint_localizingSequence_brownianIntegrable hσ_loc
  let σn (n : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ν n ω then σ i s ω else 0
  let Mn (n : ℕ) : ℝ≥0 → Ω → ℝ := indepMultiIto hB (σn n)
  have hstop_eq (n : ℕ) : stoppedProcess M (ν n) ≡ᵐ[P] Mn n := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hc i) (hσ_loc i) (hν_loc.isStoppingTime n) (hν_bi n i)] with ω hω t
    simp only [stoppedProcess, M, multiLocalItoIntegral_apply, Mn, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [stoppedProcess] using hω i t
  let G (ω : Ω) : ℝ≥0∞ :=
    (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)
  have hQ_le_G (n : ℕ) (T : ℝ≥0) (ω : Ω) :
      ENNReal.ofReal (Real.sqrt (multiItoQuadVar (σn n) T ω)) ≤ G ω := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (multiItoQuadVar_nonneg _ T ω) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    have hterm_le : (∑ i : ι, ENNReal.ofReal (∫ s in Ioc 0 T, (σn n i s ω) ^ 2 ∂nnvolume)) ≤
        ∑ i : ι, ∫⁻ s in Ioc 0 T, ENNReal.ofReal ((σn n i s ω) ^ 2) ∂nnvolume :=
      Finset.sum_le_sum fun i _ ↦ ofReal_integral_le_lintegral_ofReal (fun _ ↦ sq_nonneg _) T
    have hmeas_n (i : ι) : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal ((σn n i s ω) ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((hν_bi n i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).pow_const 2)
    refine hterm_le.trans ?_
    rw [← lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_n i]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono fun s ↦ ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ ?_)
    dsimp only [σn]; split_ifs <;> simp [sq_nonneg]
  let Q_rat (k : ℕ) := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ k}
  let Bk (k : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ q : Q_rat k, ENNReal.ofReal |M ⟨q.1, q.2.1⟩ ω|
  have hBk_meas (k : ℕ) : Measurable (Bk k) :=
    Measurable.iSup fun q ↦ ENNReal.continuous_ofReal.measurable.comp
      (((hM_sa ⟨q.1, q.2.1⟩).mono (ℱ.le _)).measurable.norm)
  have hBk_mono : Monotone Bk := fun k₁ k₂ hle ω ↦
    iSup_le fun q ↦ le_iSup (fun r : Q_rat k₂ ↦ ENNReal.ofReal |M ⟨r.1, r.2.1⟩ ω|)
      ⟨q.1, q.2.1, q.2.2.trans (by exact_mod_cast hle)⟩
  have hBk_int (k : ℕ) : ∫⁻ ω, Bk k ω ∂P ≤ 9 * ∫⁻ ω, G ω ∂P := by
    let Snk (n : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |Mn n t ω|) '' Set.Icc 0 (k : ℝ≥0))
    have hSnk_lp (n : ℕ) : MemLp (Snk n) 2 P :=
      (hB.martingale_indepMultiIto hc (hν_bi n)).memLp_sSup_abs_Icc
        (hB.ae_continuous_indepMultiIto hc (hν_bi n)) k (hB.memLp_indepMultiIto hc (hν_bi n) k)
    have hSnk_int (n : ℕ) : Integrable (Snk n) P :=
      ((hSnk_lp n).mono_exponent one_le_two).integrable le_rfl
    have hSnk_nn (n : ℕ) (ω : Ω) : 0 ≤ Snk n ω :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hSnk_bdg (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (Snk n ω) ∂P ≤ 9 * ∫⁻ ω, G ω ∂P := by
      have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (multiItoQuadVar (σn n) k ω)) P := by
        have hQ_int := hB.integrable_multiItoQuadVar hc (hν_bi n) k
        refine (hQ_int.add (integrable_const (1 : ℝ))).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable hQ_int.aestronglyMeasurable)
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [Real.sq_sqrt (multiItoQuadVar_nonneg (σn n) k ω),
          sq_nonneg (Real.sqrt (multiItoQuadVar (σn n) k ω) - 1)]
      have hbdg := hB.integral_sSup_abs_indepMultiIto_le_bdg hc (hν_bi n) k
      rw [← ofReal_integral_eq_lintegral_ofReal (hSnk_int n) (.of_forall (hSnk_nn n))]
      calc ENNReal.ofReal (∫ ω, Snk n ω ∂P)
          ≤ ENNReal.ofReal (9 * ∫ ω, Real.sqrt (multiItoQuadVar (σn n) k ω) ∂P) :=
            ENNReal.ofReal_le_ofReal hbdg
        _ = 9 * ∫⁻ ω, ENNReal.ofReal (Real.sqrt (multiItoQuadVar (σn n) k ω)) ∂P := by
            rw [ENNReal.ofReal_mul (by positivity),
              ofReal_integral_eq_lintegral_ofReal hsqrt_int (.of_forall fun _ ↦ Real.sqrt_nonneg _)]
            norm_num
        _ ≤ 9 * ∫⁻ ω, G ω ∂P := by gcongr; exact hQ_le_G n k _
    have hae_liminf : ∀ᵐ ω ∂P, Bk k ω ≤ liminf (fun n ↦ ENNReal.ofReal (Snk n ω)) atTop := by
      filter_upwards [hν_loc.tendsto_top, ae_all_iff.mpr hstop_eq,
        ae_all_iff.mpr fun n ↦ hB.ae_continuous_indepMultiIto hc (hν_bi n)]
        with ω htop hst hcont
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [htop.eventually (Ici_mem_nhds (WithTop.coe_lt_top (k : ℝ≥0)))] with n hn
      refine iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_
      let q_nn : ℝ≥0 := ⟨q.1, q.2.1⟩
      have hq_le_k : q_nn ≤ k := NNReal.coe_le_coe.mp q.2.2
      have hM_eq : M q_nn ω = Mn n q_nn ω := by
        have h := hst n q_nn
        have hle : (q_nn : WithTop ℝ≥0) ≤ ν n ω := (WithTop.coe_le_coe.mpr hq_le_k).trans hn
        rwa [stoppedProcess_eq_of_le hle] at h
      rw [hM_eq]
      exact le_csSup (isCompact_Icc.image (hcont n).abs).bddAbove
        ⟨q_nn, ⟨zero_le, hq_le_k⟩, rfl⟩
    calc ∫⁻ ω, Bk k ω ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Snk n ω)) atTop ∂P := lintegral_mono_ae hae_liminf
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Snk n ω) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ (hSnk_int n).aemeasurable.ennreal_ofReal
      _ ≤ 9 * ∫⁻ ω, G ω ∂P := liminf_le_of_le (by isBoundedDefault) fun b hb ↦
          (hb.and (.of_forall hSnk_bdg)).exists.elim fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  let Binf (ω : Ω) : ℝ≥0∞ := ⨆ k : ℕ, Bk k ω
  have hBinf_meas : Measurable Binf := Measurable.iSup hBk_meas
  have hBinf_lt : ∫⁻ ω, Binf ω ∂P < ⊤ := by
    rw [lintegral_iSup hBk_meas hBk_mono]
    refine (iSup_le hBk_int).trans_lt ?_
    exact ENNReal.mul_lt_top (by norm_num) hσ_bdg1
  let S (ω : Ω) : ℝ := (Binf ω).toReal
  have hS_nn (ω : Ω) : 0 ≤ S ω := ENNReal.toReal_nonneg
  have hS_int : Integrable S P := by
    refine ⟨(ENNReal.measurable_toReal.comp hBinf_meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hS_nn)).mpr ?_⟩
    exact (lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le).trans_lt hBinf_lt
  refine ⟨S, ν, hν_loc, hν_bi, hS_int, hS_nn, ?_⟩
  filter_upwards [ae_lt_top hBinf_meas hBinf_lt.ne,
    hB.ae_continuous_multiLocalItoIntegral hc hσ_loc] with ω hB_lt hcM t
  have hrat_le {q : ℚ} (hq0 : (0 : ℝ) ≤ q) : |M ⟨q, hq0⟩ ω| ≤ S ω := by
    obtain ⟨k, hk⟩ := exists_nat_ge (q : ℝ)
    have hle_e : ENNReal.ofReal |M ⟨q, hq0⟩ ω| ≤ Binf ω :=
      (le_iSup (fun r : Q_rat k ↦ ENNReal.ofReal |M ⟨r.1, r.2.1⟩ ω|) ⟨q, hq0, hk⟩).trans
        (le_iSup (fun m ↦ Bk m ω) k)
    have hle_r := ENNReal.toReal_mono hB_lt.ne hle_e
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle_r
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
  · have h0 : (⟨((0 : ℚ) : ℝ), (by norm_num : (0 : ℝ) ≤ (0 : ℚ))⟩ : ℝ≥0) = 0 := by ext; simp
    have h := hrat_le (q := 0) (by norm_num)
    rwa [h0] at h
  · have hseq (m : ℕ) : ∃ q : ℚ,
        max (0 : ℝ) ((t : ℝ) - 1 / ((m : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) :=
      exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht0)
        (sub_lt_self (t : ℝ) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
    choose q hq using hseq
    have hq0 (m : ℕ) : (0 : ℝ) ≤ q m := (le_max_left _ _).trans (hq m).1.le
    have hqt : Tendsto (fun m ↦ (⟨q m, hq0 m⟩ : ℝ≥0)) atTop (𝓝 t) :=
      NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        tendsto_const_nhds (fun m ↦ (le_max_right _ _).trans (hq m).1.le)
        fun m ↦ (hq m).2.le)
    exact le_of_tendsto (hcM.abs.tendsto t |>.comp hqt) (.of_forall fun m ↦ hrat_le (hq0 m))

namespace IsFilteredIndepPreBrownian

/-- **Joint $p = 1$ BDG true-martingale and uniform-integrability theorem** for
`multiLocalItoIntegral`: if every coordinate `σ i` is strongly predictable on the raw filtration
`ℱ` and `E[(∫₀^∞ ∑ i, (σ i s)^2 ds)^{1/2}] < ∞`, then every `σ i` is
`LocallyBrownianIntegrable`, `multiLocalItoIntegral hB σ` admits an integrable running-supremum
dominator `S` (`∀ t, |M_t| ≤ S` a.s.), and `multiLocalItoIntegral hB σ` is a uniformly
`L¹(P)`-integrable `(ℱ, P)`-martingale. -/
theorem martingale_and_uniformIntegrable_multiLocalItoIntegral
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B σ : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hσ_pred : ∀ i, IsStronglyPredictable ℱ (σ i))
    (hσ_bdg1 : ∫⁻ ω,
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : ι, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ) ∂P < ⊤) :
    (∀ i, LocallyBrownianIntegrable ℱ P (σ i)) ∧
      (∃ S : Ω → ℝ, Integrable S P ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, |multiLocalItoIntegral hB σ t ω| ≤ S ω) ∧
      Martingale (multiLocalItoIntegral hB σ) ℱ P ∧
      UniformIntegrable (multiLocalItoIntegral hB σ) 1 P := by
  classical
  have := hB.isProbabilityMeasure
  have hσ_loc := locallyBrownianIntegrable_of_bdg1 hσ_pred hσ_bdg1
  obtain ⟨S, ν, hν_loc, hν_bi, hS_int, hS_nn, hM_dom_all⟩ :=
    integrable_sup_multiLocalItoIntegral_of_bdg1 hB hc hσ_loc hσ_bdg1
  let M : ℝ≥0 → Ω → ℝ := multiLocalItoIntegral hB σ
  have hM_sa : StronglyAdapted ℱ M :=
    (hB.isStronglyPredictable_multiLocalItoIntegral σ).stronglyAdapted
  have hM_dom (t : ℝ≥0) : ∀ᵐ ω ∂P, |M t ω| ≤ S ω := hM_dom_all.mono fun _ h ↦ h t
  let σn (n : ℕ) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if (s : WithTop ℝ≥0) ≤ ν n ω then σ i s ω else 0
  let Mn (n : ℕ) : ℝ≥0 → Ω → ℝ := indepMultiIto hB (σn n)
  have hMn_mart (n : ℕ) : Martingale (Mn n) ℱ P := hB.martingale_indepMultiIto hc (hν_bi n)
  have hstop_eq (n : ℕ) : stoppedProcess M (ν n) ≡ᵐ[P] Mn n := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hc i) (hσ_loc i) (hν_loc.isStoppingTime n) (hν_bi n i)] with ω hω t
    simp only [stoppedProcess, M, multiLocalItoIntegral_apply, Mn, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [stoppedProcess] using hω i t
  have hM_int (t : ℝ≥0) : Integrable (M t) P :=
    hS_int.mono' ((hM_sa t).mono (ℱ.le t)).aestronglyMeasurable (hM_dom t)
  have hconv_L1 (t : ℝ≥0) : Tendsto (fun n ↦ eLpNorm (Mn n t - M t) 1 P) atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun n ↦ ∫ ω, ‖Mn n t ω - M t ω‖ ∂P) atTop (𝓝 0) := by
      rw [← integral_zero (μ := P) Ω ℝ]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * S ω)
        (fun n ↦ (((hMn_mart n).integrable t).sub (hM_int t)).norm.aestronglyMeasurable)
        (hS_int.const_mul 2) (fun n ↦ ?_) ?_
      · filter_upwards [hM_dom_all, hstop_eq n] with ω hdom hst
        have hMn_le : |Mn n t ω| ≤ S ω := by
          rw [← hst t]; exact hdom _
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
        linarith [abs_sub (Mn n t ω) (M t ω), hdom t]
      · filter_upwards [hν_loc.tendsto_top, ae_all_iff.mpr fun n ↦ (hstop_eq n).ae_eq_eval t]
          with ω htop hst
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
        have hMn_eq : Mn n t ω = M t ω := by
          rw [← hst n, stoppedProcess_eq_of_le hn.le]
        simp [hMn_eq]
    have heq (n : ℕ) :
        eLpNorm (Mn n t - M t) 1 P = ENNReal.ofReal (∫ ω, ‖Mn n t ω - M t ω‖ ∂P) := by
      have hi := ((hMn_mart n).integrable t).sub (hM_int t)
      rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
      have hl : (∫⁻ x, ‖(Mn n t - M t) x‖ₑ ∂P) =
          ∫⁻ x, ENNReal.ofReal ‖(Mn n t - M t) x‖ ∂P :=
        lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      rw [hl, ← ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ ↦ norm_nonneg _)]
      rfl
    simp_rw [heq]; rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_lim
  have hM_mart : Martingale M ℱ P := martingale_of_tendsto_eLpNorm_one hMn_mart hM_sa hconv_L1
  have hM_unif : UnifIntegrable M 1 P :=
    (uniformIntegrable_const le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hS_int)).1.ae_mono
      (fun t ↦ ((hM_sa t).mono (ℱ.le t)).aestronglyMeasurable) fun t ↦
      (hM_dom t).mono fun ω hω ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (hS_nn ω)]
        exact ENNReal.ofReal_le_ofReal hω
  have hM_bdd : ⨆ t : ℝ≥0, eLpNorm (M t) 1 P < ⊤ := by
    refine (iSup_le fun t ↦ ?_).trans_lt (memLp_one_iff_integrable.mpr hS_int).eLpNorm_lt_top
    exact eLpNorm_mono_eNorm_ae (((hM_sa t).mono (ℱ.le t)).aestronglyMeasurable) <|
      (hM_dom t).mono fun ω hω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (hS_nn ω)]
        exact ENNReal.ofReal_le_ofReal hω
  exact ⟨hσ_loc, ⟨S, hS_int, hM_dom⟩, hM_mart, hM_unif, hM_bdd⟩

end IsFilteredIndepPreBrownian

end JointBDGOneUI

/-! ### Section 4: Domain-authentic `[Nontrivial]` Wiener-space witnesses -/

section Witnesses

/-- **Positive Wiener-space witness**: on `piGluedWienerMeasure (Fin 2)` (`Nontrivial`), the
compactly supported predictable integrand `σ i s ω = 1_{s ≤ 1}` satisfies the global $p = 1$ BDG
condition, giving `Martingale` and `UniformIntegrable · 1 P` for `M = multiLocalItoIntegral hB σ`
(with non-degenerate variance `E[(M 1)^2] = 2`), and the multi-Brownian $C^2$ Itô formula applies
to `posPartApprox 1 (M t ω)` for `t ≤ 2`. -/
private theorem exists_nontrivial_multiLocalItoIntegral_ito_and_ui_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (σ : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) ∧
      (∀ i, IsStronglyPredictable ℱ (σ i)) ∧
      (∫⁻ ω, (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)
        ∂P < ⊤) ∧
      (∫ ω, (multiLocalItoIntegral hB σ 1 ω) ^ 2 ∂P = 2) ∧
      Martingale (multiLocalItoIntegral hB σ) ℱ P ∧
      UniformIntegrable (multiLocalItoIntegral hB σ) 1 P ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (2 : ℝ≥0),
        posPartApprox 1 (multiLocalItoIntegral hB σ t ω) -
          posPartApprox 1 (multiLocalItoIntegral hB σ 0 ω) =
          multiLocalItoIntegral hB
            (fun i s ω' ↦ deriv (posPartApprox 1) (multiLocalItoIntegral hB σ s ω') * σ i s ω')
            t ω +
          ∫ s in Iic t,
            (1 / 2) * deriv (deriv (posPartApprox 1)) (multiLocalItoIntegral hB σ s ω) *
              ∑ i : Fin 2, (σ i s ω) ^ 2 ∂nnvolume) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B := piGluedWienerProcess (Fin 2)
  let hm : ∀ u, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) hm
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 2)).isFilteredIndepPreBrownian_natural hm
  have hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) := fun i ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)
  let σ : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ s _ ↦ if s ≤ 1 then 1 else 0
  have hIic_meas : MeasurableSet[ℱ.predictable] ((Iic (1 : ℝ≥0)) ×ˢ (Set.univ : Set Ω)) := by
    have heq : (Iic (1 : ℝ≥0) : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
        ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 1 ×ˢ (Set.univ : Set Ω)) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
    rw [heq]
    exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
      (measurableSet_predictable_Ioc_prod 0 1 MeasurableSet.univ)
  have hσ_pred (i : Fin 2) : IsStronglyPredictable ℱ (σ i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have heq : Function.uncurry (σ i) =
        ((Iic (1 : ℝ≥0)) ×ˢ (Set.univ : Set Ω)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ 1 <;> simp [σ, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry (σ i))
    rw [heq]; exact stronglyMeasurable_const.indicator hIic_meas
  have hbdg1 : ∫⁻ ω,
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)
        ∂P < ⊤ := by
    have hinner (ω : Ω) :
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume = 2 := by
      have heq : (fun s : ℝ≥0 ↦ ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2)) =
          (Iic (1 : ℝ≥0)).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
        ext s; by_cases hs : s ≤ 1 <;> simp [σ, hs]
      rw [heq, lintegral_indicator measurableSet_Iic, setLIntegral_const, nnvolume_Iic,
        ENNReal.coe_one, mul_one]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num)
  obtain ⟨hσ_loc, -, hM_mart, hM_ui⟩ :=
    IsFilteredIndepPreBrownian.martingale_and_uniformIntegrable_multiLocalItoIntegral
      hB hc hσ_pred hbdg1
  have hσ_bi (i : Fin 2) : BrownianIntegrable ℱ P (σ i) := by
    refine ⟨hσ_pred i, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    refine MemLp.of_bound
      (((hσ_pred i).mono ℱ.predictable_le_prod).aestronglyMeasurable) 1 (.of_forall fun ⟨s, _⟩ ↦ ?_)
    dsimp only [Function.uncurry, σ]; split_ifs <;> norm_num
  have hvar : ∫ ω, (multiLocalItoIntegral hB σ 1 ω) ^ 2 ∂P = 2 := by
    have heq := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc hσ_bi).ae_eq_eval 1
    rw [integral_congr_ae (heq.mono fun ω h ↦ (congrArg (· ^ 2) h :
        (multiLocalItoIntegral hB σ 1 ω) ^ 2 = (indepMultiIto hB σ 1 ω) ^ 2)),
      hB.integral_sq_indepMultiIto hc hσ_bi 1]
    have hq (ω : Ω) : multiItoQuadVar σ 1 ω = 2 := by
      simp only [multiItoQuadVar_apply, Fin.sum_univ_two, itoQuadVar_apply]
      have h1 : ∫ s in Set.Ioc 0 (1 : ℝ≥0), (σ 0 s ω) ^ 2 ∂nnvolume = 1 := by
        rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioc
            fun s hs ↦ by simp [σ, hs.2],
          setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal]
        simp
      rw [h1]; norm_num
    simp_rw [hq, integral_const, probReal_univ, one_smul]
  let X := multiLocalItoIntegral hB σ
  have hX_pred : IsStronglyPredictable ℱ X := hB.isStronglyPredictable_multiLocalItoIntegral σ
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    hB.ae_continuous_multiLocalItoIntegral hc hσ_loc
  have hX_eq : ∀ᵐ ω ∂P, ∀ t ≤ (2 : ℝ≥0),
      X t ω = X 0 ω + multiLocalItoIntegral hB σ t ω + ∫ _s in Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [(hB.multiLocalItoIntegral_zero_time_ae_eq hc hσ_loc)] with ω h0 t _
    rw [integral_zero, add_zero]
    dsimp only [X]
    rw [h0, Pi.zero_apply, zero_add]
  have hito := IsFilteredIndepPreBrownian.ito_formula_contDiff_multiLocal_predictable hB hc
    (contDiff_two_posPartApprox zero_lt_one) (T := 2) hX_pred hX_cont hσ_loc
    (.of_forall fun _ ↦ integrableOn_zero) hX_eq
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, σ, inferInstance, hc, hσ_pred,
    hbdg1, hvar, hM_mart, hM_ui, ?_⟩
  filter_upwards [hito] with ω hω t ht
  simpa only [mul_zero, zero_add] using hω t ht

/-- **Sharpness witness on Wiener space**: on `piGluedWienerMeasure (Fin 2)` (`Nontrivial`), the
constant integrand `σ i s ω = 1` is strongly predictable and `BrownianIntegrable` (hence
`LocallyBrownianIntegrable`), yet violates the global $p = 1$ BDG condition `∫⁻ ω, ... < ⊤`. -/
private theorem exists_nontrivial_const_not_bdg1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (_ : IsFilteredIndepPreBrownian ℱ B P)
      (σ : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      (∀ i, IsStronglyPredictable ℱ (σ i)) ∧
      (∀ i, LocallyBrownianIntegrable ℱ P (σ i)) ∧
      ¬ (∫⁻ ω, (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)
        ∂P < ⊤) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B := piGluedWienerProcess (Fin 2)
  let hm : ∀ u, StronglyMeasurable (fun ω (i : Fin 2) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) hm
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 2)).isFilteredIndepPreBrownian_natural hm
  let σ : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ _ _ ↦ 1
  have hσ_pred (i : Fin 2) : IsStronglyPredictable ℱ (σ i) := stronglyMeasurable_const
  have hσ_loc (i : Fin 2) : LocallyBrownianIntegrable ℱ P (σ i) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hnot : ¬ (∫⁻ ω,
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume) ^ (1 / 2 : ℝ)
        ∂P < ⊤) := by
    have hinner (ω : Ω) :
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2) ∂nnvolume = ⊤ := by
      have heq : (fun s : ℝ≥0 ↦ ENNReal.ofReal (∑ i : Fin 2, (σ i s ω) ^ 2)) = fun _ ↦ 2 := by
        ext s; simp [σ]
      rw [heq, lintegral_const]
      have huniv : nnvolume Set.univ = ⊤ := by
        rw [nnvolume_apply, Set.image_univ, NNReal.range_coe, Real.volume_Ici]
      rw [huniv, ENNReal.mul_top (by norm_num)]
    simp_rw [hinner, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), lintegral_const,
      measure_univ, mul_one, lt_self_iff_false, not_false_eq_true]
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, σ, inferInstance, hσ_pred, hσ_loc, hnot⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
end
