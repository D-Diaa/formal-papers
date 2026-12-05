/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Coifman–McIntosh–Meyer $L^2(\mathbb{R})$ Theorem for the Cauchy Integral on Lipschitz Graphs

This module establishes the Coifman–McIntosh–Meyer $L^2(\mathbb{R}; \mathbb{C})$ boundedness
theorem for the horizontally truncated Cauchy singular integral operator on one-dimensional
Lipschitz graphs, proved unconditionally under standard Lean axioms.

Given a Lipschitz constant $L \ge 0$, an $L$-Lipschitz function $A : \mathbb{R} \to \mathbb{R}$,
and a horizontal truncation scale $\varepsilon > 0$, we define the horizontally truncated Cauchy
kernel
$$
  K_{A,\varepsilon}(t, s) =
  \begin{cases}
    \bigl((t - s) + i(A(t) - A(s))\bigr)^{-1} & \text{if } |t - s| > \varepsilon, \\
    0 & \text{if } |t - s| \le \varepsilon,
  \end{cases}
$$
and the corresponding operator $(C_{A,\varepsilon} f)(t) = \int_{\mathbb{R}}
K_{A,\varepsilon}(t, s)\,f(s)\,ds$. Comparing $C_{A,\varepsilon}$ with the smooth radial-cutoff
Lipschitz Cauchy operator `Complex.lipschitzCauchyOp` via an annular $L^1$ Schur–Young
convolution bound (`TauCeti.eLpNorm_lintegral_mul_le`) and bounding
`Complex.lipschitzCauchyL2Const` quadratically in $1 + L$, we obtain the uniform operator bound
$\|C_{A,\varepsilon} f\|_{L^2(\mathbb{R})} \le 4652\,(1 + L)^2\,\|f\|_{L^2(\mathbb{R})}$.

## Main definitions

* `PaperLib.HarmonicAnalysis.horizCauchyKernel`: horizontally $\varepsilon$-truncated Cauchy
  kernel on the graph of $A : \mathbb{R} \to \mathbb{R}$.
* `PaperLib.HarmonicAnalysis.horizCauchyOp`: horizontally $\varepsilon$-truncated Cauchy
  integral operator on $\mathbb{R}$.
* `PaperLib.HarmonicAnalysis.horizSmoothDiffKernel`,
  `PaperLib.HarmonicAnalysis.horizSmoothDiffOp`: difference kernel and operator comparing
  `horizCauchyOp` with `Complex.lipschitzCauchyOp`.
* `PaperLib.HarmonicAnalysis.annularMajorantKernel`: radial annular $L^1$ majorant
  $|u|^{-1} \mathbf{1}_{\varepsilon / (1 + L) < |u| < 2\varepsilon}$.

## Main results

* `PaperLib.HarmonicAnalysis.memLp_two_horizCauchyKernel`,
  `PaperLib.HarmonicAnalysis.integral_norm_horizCauchyKernel_sq_le`,
  `PaperLib.HarmonicAnalysis.integrable_horizCauchyKernel_mul`: slice $L^2$ membership and
  pointwise integrability against $L^2(\mathbb{R}; \mathbb{C})$ functions.
* `PaperLib.HarmonicAnalysis.horizCauchyOp_add`,
  `PaperLib.HarmonicAnalysis.horizCauchyOp_const_mul`,
  `PaperLib.HarmonicAnalysis.stronglyMeasurable_horizCauchyOp`,
  `PaperLib.HarmonicAnalysis.horizCauchyOp_eq_of_const`: linearity, strong measurability, and
  flat-graph specialization.
* `PaperLib.HarmonicAnalysis.eLpNorm_horizSmoothDiffOp_le`: Schur–Young $L^2$ remainder bound
  with constant $4(1 + L)$.
* `PaperLib.HarmonicAnalysis.lipschitzCauchyL2Const_le`: quadratic bound
  `Complex.lipschitzCauchyL2Const (Real.toNNReal L) ≤ 4648 * (1 + L) ^ 2`.
* `PaperLib.HarmonicAnalysis.memLp_two_horizCauchyOp`,
  `PaperLib.HarmonicAnalysis.eLpNorm_horizCauchyOp_le`,
  `PaperLib.HarmonicAnalysis.coifman_mcintosh_meyer_horizCauchyOp`: explicit quantitative and
  existential Coifman–McIntosh–Meyer $L^2$ boundedness theorems.

## References

* R. R. Coifman, A. McIntosh, and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné
  sur $L^2$ pour les courbes lipschitziennes*, Ann. of Math. (2) 116 (1982), no. 2, 361–387,
  DOI `10.2307/2007065`.
* R. R. Coifman, P. W. Jones, and S. Semmes, *Two elementary proofs of the $L^2$ boundedness
  of Cauchy integrals on Lipschitz curves*, J. Amer. Math. Soc. 2 (1989), no. 3, 553–564,
  DOI `10.1090/S0894-0347-1989-0986825-6`.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VII, DOI `10.1515/9781400883929`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace PaperLib.HarmonicAnalysis

/-! ### 1. Horizontally truncated Cauchy kernel and operator on Lipschitz graphs -/

/-- Characterization of `LipschitzWith (Real.toNNReal L) A` for `L ≥ 0` on `ℝ → ℝ` in terms of
absolute differences. -/
theorem lipschitzWith_toNNReal_iff {L : ℝ} (hL : 0 ≤ L) (A : ℝ → ℝ) :
    LipschitzWith (Real.toNNReal L) A ↔ ∀ t s : ℝ, |A t - A s| ≤ L * |t - s| := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq, Real.coe_toNNReal L hL]

/-- Horizontally $\varepsilon$-truncated Cauchy kernel associated with the graph of
$A : \mathbb{R} \to \mathbb{R}$, given by $((t - s) + i(A(t) - A(s)))^{-1}$ when
$|t - s| > \varepsilon$ and $0$ otherwise. -/
def horizCauchyKernel (A : ℝ → ℝ) (ε t s : ℝ) : ℂ :=
  if ε < |t - s| then ((t - s : ℂ) + Complex.I * (A t - A s : ℂ))⁻¹ else 0

/-- Definitional formula for `PaperLib.HarmonicAnalysis.horizCauchyKernel`. -/
theorem horizCauchyKernel_def (A : ℝ → ℝ) (ε t s : ℝ) :
    horizCauchyKernel A ε t s =
      if ε < |t - s| then ((t - s : ℂ) + Complex.I * (A t - A s : ℂ))⁻¹ else 0 := by
  unfold horizCauchyKernel
  rfl

/-- Evaluation of `horizCauchyKernel` inside the horizontal truncation band
$|t - s| \le \varepsilon$. -/
@[simp]
theorem horizCauchyKernel_of_le {A : ℝ → ℝ} {ε t s : ℝ} (h : |t - s| ≤ ε) :
    horizCauchyKernel A ε t s = 0 := by
  rw [horizCauchyKernel_def, ite_eq_right_iff]
  intro hlt
  exact absurd (hlt.trans_le h) (lt_irrefl _)

/-- Evaluation of `horizCauchyKernel` outside the horizontal truncation band
$|t - s| > \varepsilon$. -/
theorem horizCauchyKernel_of_lt {A : ℝ → ℝ} {ε t s : ℝ} (h : ε < |t - s|) :
    horizCauchyKernel A ε t s = ((t - s : ℂ) + Complex.I * (A t - A s : ℂ))⁻¹ := by
  rw [horizCauchyKernel_def, ite_eq_left_iff]
  intro hnot
  exact absurd h hnot

private lemma horizCauchyKernel_eq_lipschitzGraphPt (A : ℝ → ℝ) (ε t s : ℝ) :
    horizCauchyKernel A ε t s =
      if ε < |t - s| then
        (Complex.lipschitzGraphPt A t - Complex.lipschitzGraphPt A s)⁻¹
      else 0 := by
  have hsub : ((t - s : ℂ) + Complex.I * (A t - A s : ℂ)) =
      Complex.lipschitzGraphPt A t - Complex.lipschitzGraphPt A s := by
    simp only [Complex.lipschitzGraphPt_def]
    ring
  rw [horizCauchyKernel_def, hsub]

/-- Horizontally $\varepsilon$-truncated Cauchy integral operator on the graph of
$A : \mathbb{R} \to \mathbb{R}$, defined by
$(C_{A,\varepsilon} f)(t) = \int_{\mathbb{R}} K_{A,\varepsilon}(t, s)\,f(s)\,ds$. -/
def horizCauchyOp (A : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, horizCauchyKernel A ε t s * f s

/-- Definitional formula for `PaperLib.HarmonicAnalysis.horizCauchyOp`. -/
theorem horizCauchyOp_def (A : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    horizCauchyOp A ε f t = ∫ s : ℝ, horizCauchyKernel A ε t s * f s := by
  unfold horizCauchyOp
  rfl

/-- Equivalence between `horizCauchyOp` and the set integral over `{s : ℝ | ε < |t - s|}`. -/
theorem horizCauchyOp_eq_setIntegral (A : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    horizCauchyOp A ε f t =
      ∫ s in {s : ℝ | ε < |t - s|}, f s / ((t - s : ℂ) + Complex.I * (A t - A s : ℂ)) := by
  have hopen : IsOpen {s : ℝ | ε < |t - s|} :=
    isOpen_lt continuous_const ((continuous_const.sub continuous_id).abs)
  rw [horizCauchyOp_def, ← integral_indicator hopen.measurableSet]
  congr 1
  ext s
  by_cases hs : ε < |t - s|
  · simp [Set.mem_ofPred_eq, hs, horizCauchyKernel_of_lt, div_eq_inv_mul]
  · simp [Set.mem_ofPred_eq, hs, horizCauchyKernel_of_le (not_lt.mp hs)]

/-- Pointwise norm bound
$|K_{A,\varepsilon}(t, s)| \le \mathbf{1}_{|t - s| > \varepsilon} |t - s|^{-1}$. -/
theorem norm_horizCauchyKernel_le_inv (A : ℝ → ℝ) (ε t s : ℝ) :
    ‖horizCauchyKernel A ε t s‖ ≤ if ε < |t - s| then |t - s|⁻¹ else 0 := by
  rw [horizCauchyKernel_eq_lipschitzGraphPt]
  by_cases h : ε < |t - s|
  · simp only [h, ↓reduceIte, norm_inv]
    by_cases hts : t = s
    · simp [hts]
    · have habs_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
      have hre : |t - s| ≤ ‖Complex.lipschitzGraphPt A t - Complex.lipschitzGraphPt A s‖ :=
        Complex.abs_sub_le_norm_lipschitzGraphPt_sub A t s
      exact (inv_le_inv₀ (lt_of_lt_of_le habs_pos hre) habs_pos).mpr hre
  · simp only [h, ↓reduceIte, norm_zero, le_refl]

/-- Uniform pointwise norm bound $|K_{A,\varepsilon}(t, s)| \le \varepsilon^{-1}$
for $\varepsilon > 0$. -/
theorem norm_horizCauchyKernel_le_inv_eps (A : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t s : ℝ) :
    ‖horizCauchyKernel A ε t s‖ ≤ ε⁻¹ := by
  refine (norm_horizCauchyKernel_le_inv A ε t s).trans ?_
  by_cases h : ε < |t - s|
  · simp only [h, ↓reduceIte]
    exact (inv_le_inv₀ (hε.trans h) hε).mpr h.le
  · simp only [h, ↓reduceIte]
    positivity

/-- Joint Borel measurability of $(t, s) \mapsto K_{A,\varepsilon}(t, s)$ on
$\mathbb{R} \times \mathbb{R}$ when $A$ is Lipschitz. -/
theorem measurable_horizCauchyKernel {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) (ε : ℝ) :
    Measurable (Function.uncurry (horizCauchyKernel A ε)) := by
  have hcond : MeasurableSet {p : ℝ × ℝ | ε < |p.1 - p.2|} :=
    (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).abs).measurableSet
  have hA_cont : Continuous A := hA.continuous
  have hden : Continuous (fun p : ℝ × ℝ ↦
      (p.1 - p.2 : ℂ) + Complex.I * (A p.1 - A p.2 : ℂ)) := by fun_prop
  have heq : Function.uncurry (horizCauchyKernel A ε) =
      fun p : ℝ × ℝ ↦ if p ∈ {p : ℝ × ℝ | ε < |p.1 - p.2|} then
        ((p.1 - p.2 : ℂ) + Complex.I * (A p.1 - A p.2 : ℂ))⁻¹ else 0 := by
    ext p; simp [Function.uncurry, horizCauchyKernel_def]
  rw [heq]
  exact Measurable.ite hcond hden.measurable.inv measurable_const

/-- Slice $L^2$ ennorm bound
$\int_{\mathbb{R}} \|K_{A,\varepsilon}(t, s)\|_e^2 \, ds \le 2/\varepsilon$. -/
private lemma lintegral_norm_horizCauchyKernel_sq_le (A : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫⁻ s : ℝ, ‖horizCauchyKernel A ε t s‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 / ε) := by
  let g1 : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi (t + ε)) (fun s ↦ ENNReal.ofReal ((s - t) ^ 2)⁻¹)
  let g2 : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (t - ε)) (fun s ↦ ENNReal.ofReal ((t - s) ^ 2)⁻¹)
  have hpt : ∀ s : ℝ, ‖horizCauchyKernel A ε t s‖ₑ ^ (2 : ℝ) ≤ g1 s + g2 s := by
    intro s
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hs : ε < |t - s|
    · have hbd : ‖horizCauchyKernel A ε t s‖ ≤ |t - s|⁻¹ := by
        simpa [hs] using norm_horizCauchyKernel_le_inv A ε t s
      have hsq : ‖horizCauchyKernel A ε t s‖ ^ 2 ≤ ((t - s) ^ 2)⁻¹ := by
        calc ‖horizCauchyKernel A ε t s‖ ^ 2
            ≤ (|t - s|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
          _ = ((t - s) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rcases le_or_gt t s with hts | hst
      · have hgt : ε < s - t := by
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] at hs
        have hmem : s ∈ Set.Ioi (t + ε) := Set.mem_Ioi.mpr (by linarith)
        dsimp [g1]
        rw [Set.indicator_of_mem hmem, show (t - s) ^ 2 = (s - t) ^ 2 by ring]
        exact le_self_add
      · have hgt : ε < t - s := by rwa [abs_of_pos (sub_pos.mpr hst)] at hs
        have hmem : s ∈ Set.Iio (t - ε) := Set.mem_Iio.mpr (by linarith)
        dsimp [g2]
        rw [Set.indicator_of_mem hmem]
        exact le_add_self
    · rw [horizCauchyKernel_of_le (not_lt.mp hs), norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero]
      exact bot_le
  have hm1 : Measurable g1 :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_id.sub measurable_const).pow_const 2).inv)).indicator measurableSet_Ioi
  have hL1 : ∫⁻ s : ℝ, g1 s = ENNReal.ofReal ε⁻¹ := by
    have heq : g1 =
        fun s ↦ Set.indicator (Set.Ioi ε) (fun u ↦ ENNReal.ofReal (u ^ 2)⁻¹) (s - t) := by
      ext s
      by_cases hs : t + ε < s
      · simp [g1, Set.mem_Ioi, hs, show ε < s - t by linarith]
      · simp [g1, Set.mem_Ioi, hs, show ¬ε < s - t by linarith]
    rw [heq, lintegral_sub_right_eq_self _ t, lintegral_indicator measurableSet_Ioi,
      Complex.lintegral_inv_sq_Ioi hε]
  have hL2 : ∫⁻ s : ℝ, g2 s = ENNReal.ofReal ε⁻¹ := by
    have heq : g2 =
        fun s ↦ Set.indicator (Set.Ioi ε) (fun u ↦ ENNReal.ofReal (u ^ 2)⁻¹) (t - s) := by
      ext s
      by_cases hs : s < t - ε
      · simp [g2, Set.mem_Iio, Set.mem_Ioi, hs, show ε < t - s by linarith]
      · simp [g2, Set.mem_Iio, Set.mem_Ioi, hs, show ¬ε < t - s by linarith]
    rw [heq, lintegral_sub_left_eq_self _ t, lintegral_indicator measurableSet_Ioi,
      Complex.lintegral_inv_sq_Ioi hε]
  calc ∫⁻ s : ℝ, ‖horizCauchyKernel A ε t s‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ s : ℝ, g1 s + g2 s := lintegral_mono hpt
    _ = (∫⁻ s : ℝ, g1 s) + ∫⁻ s : ℝ, g2 s := lintegral_add_left hm1 _
    _ = ENNReal.ofReal ε⁻¹ + ENNReal.ofReal ε⁻¹ := by rw [hL1, hL2]
    _ = ENNReal.ofReal (2 / ε) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- For every $t \in \mathbb{R}$, the slice $s \mapsto K_{A,\varepsilon}(t, s)$ belongs to
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_two_horizCauchyKernel {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    MemLp (horizCauchyKernel A ε t) 2 volume := by
  have hm : AEStronglyMeasurable (horizCauchyKernel A ε t) volume :=
    ((measurable_horizCauchyKernel hA ε).comp (measurable_const.prodMk measurable_id))
      |>.aestronglyMeasurable
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
  have hfin : ∫⁻ s : ℝ, ‖horizCauchyKernel A ε t s‖ₑ ^ (2 : ℝ) < ∞ :=
    (lintegral_norm_horizCauchyKernel_sq_le A hε t).trans_lt ENNReal.ofReal_lt_top
  simpa [ENNReal.toReal_ofNat] using ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Slice $L^2$ norm squared bound
$\int_{\mathbb{R}} \|K_{A,\varepsilon}(t, s)\|^2 \, ds \le 2/\varepsilon$. -/
theorem integral_norm_horizCauchyKernel_sq_le {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∫ s : ℝ, ‖horizCauchyKernel A ε t s‖ ^ 2 ≤ 2 / ε := by
  have hmem := memLp_two_horizCauchyKernel hA hε t
  have hint_sq : Integrable (fun s : ℝ ↦ ‖horizCauchyKernel A ε t s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have heq : ∫ s : ℝ, ‖horizCauchyKernel A ε t s‖ ^ 2 =
      (∫⁻ s : ℝ, ‖horizCauchyKernel A ε t s‖ₑ ^ (2 : ℝ)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_sq.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_norm_horizCauchyKernel_sq_le A hε t)
  rwa [ENNReal.toReal_ofReal (by positivity)] at hle

/-- For every $f \in L^2(\mathbb{R}; \mathbb{C})$ and every $t \in \mathbb{R}$, the product
$s \mapsto K_{A,\varepsilon}(t, s)\,f(s)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_horizCauchyKernel_mul {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (t : ℝ) :
    Integrable (fun s : ℝ ↦ horizCauchyKernel A ε t s * f s) volume :=
  (memLp_two_horizCauchyKernel hA hε t).integrable_mul hf

/-- Additivity of `horizCauchyOp` on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem horizCauchyOp_add {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (t : ℝ) :
    horizCauchyOp A ε (f + g) t = horizCauchyOp A ε f t + horizCauchyOp A ε g t := by
  rw [horizCauchyOp_def, horizCauchyOp_def, horizCauchyOp_def]
  have hfun : (fun s : ℝ ↦ horizCauchyKernel A ε t s * (f + g) s) =
      fun s ↦ horizCauchyKernel A ε t s * f s + horizCauchyKernel A ε t s * g s := by
    ext s; simp [mul_add]
  rw [hfun]
  exact integral_add (integrable_horizCauchyKernel_mul hA hε hf t)
    (integrable_horizCauchyKernel_mul hA hε hg t)

/-- Scalar homogeneity of `horizCauchyOp`. -/
theorem horizCauchyOp_const_mul (A : ℝ → ℝ) (ε : ℝ) (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    horizCauchyOp A ε (fun s ↦ c * f s) t = c * horizCauchyOp A ε f t := by
  rw [horizCauchyOp_def, horizCauchyOp_def, ← integral_const_mul]
  congr 1; ext s; ring

/-- Vanishing of `horizCauchyOp` on the zero function. -/
@[simp]
theorem horizCauchyOp_zero (A : ℝ → ℝ) (ε : ℝ) (t : ℝ) : horizCauchyOp A ε 0 t = 0 := by
  simp [horizCauchyOp_def]

/-- Strong measurability of $t \mapsto (C_{A,\varepsilon} f)(t)$ on $\mathbb{R}$ for every
$f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem stronglyMeasurable_horizCauchyOp {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (ε : ℝ) :
    StronglyMeasurable (horizCauchyOp A ε f) := by
  have heq : horizCauchyOp A ε f = horizCauchyOp A ε (hf.aestronglyMeasurable.mk f) := by
    ext t
    exact integral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.mono fun s hs ↦ by
      dsimp only; rw [hs])
  rw [heq]
  have hK : StronglyMeasurable (fun p : ℝ × ℝ ↦
      horizCauchyKernel A ε p.1 p.2 * hf.aestronglyMeasurable.mk f p.2) :=
    (measurable_horizCauchyKernel hA ε).stronglyMeasurable.mul
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hK.integral_prod_right

/-- Specialization of `horizCauchyOp` to a flat (constant) graph. -/
theorem horizCauchyOp_eq_of_const {A : ℝ → ℝ} (hA : ∀ t s : ℝ, A t = A s)
    (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    horizCauchyOp A ε f t = ∫ s in {s : ℝ | ε < |t - s|}, f s / ((t - s : ℝ) : ℂ) := by
  rw [horizCauchyOp_eq_setIntegral]
  refine setIntegral_congr_fun
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet
    fun s _ ↦ ?_
  simp [hA t s]

/-! ### 2. Comparison with the smooth radial-cutoff operator -/

/-- Difference kernel comparing `horizCauchyKernel` with the smooth radial-cutoff Cauchy kernel
`Complex.smoothCauchyKernel`:
$R_{A,\varepsilon}(t, s) = K_{A,\varepsilon}(t, s) +
K_\varepsilon^{\mathrm{sm}}(\gamma_A(s) - \gamma_A(t))$. -/
def horizSmoothDiffKernel (A : ℝ → ℝ) (ε t s : ℝ) : ℂ :=
  horizCauchyKernel A ε t s +
    Complex.smoothCauchyKernel ε (Complex.lipschitzGraphPt A s - Complex.lipschitzGraphPt A t)

/-- Definitional formula for `PaperLib.HarmonicAnalysis.horizSmoothDiffKernel`. -/
theorem horizSmoothDiffKernel_def (A : ℝ → ℝ) (ε t s : ℝ) :
    horizSmoothDiffKernel A ε t s =
      horizCauchyKernel A ε t s +
        Complex.smoothCauchyKernel ε
          (Complex.lipschitzGraphPt A s - Complex.lipschitzGraphPt A t) := by
  unfold horizSmoothDiffKernel
  rfl

/-- Difference operator
$(R_{A,\varepsilon} f)(t) = \int_{\mathbb{R}} R_{A,\varepsilon}(t, s)\,f(s)\,ds$. -/
def horizSmoothDiffOp (A : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, horizSmoothDiffKernel A ε t s * f s

/-- Definitional formula for `PaperLib.HarmonicAnalysis.horizSmoothDiffOp`. -/
theorem horizSmoothDiffOp_def (A : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    horizSmoothDiffOp A ε f t = ∫ s : ℝ, horizSmoothDiffKernel A ε t s * f s := by
  unfold horizSmoothDiffOp
  rfl

/-- Integrability of $s \mapsto R_{A,\varepsilon}(t, s)\,f(s)$ for
$f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem integrable_horizSmoothDiffKernel_mul {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (t : ℝ) :
    Integrable (fun s : ℝ ↦ horizSmoothDiffKernel A ε t s * f s) volume := by
  have h1 := integrable_horizCauchyKernel_mul hA hε hf t
  have h2 := Complex.integrable_smoothCauchyKernel_lipschitz_mul hA hε hf t
  have hfun : (fun s : ℝ ↦ horizSmoothDiffKernel A ε t s * f s) =
      fun s ↦ horizCauchyKernel A ε t s * f s +
        Complex.smoothCauchyKernel ε
          (Complex.lipschitzGraphPt A s - Complex.lipschitzGraphPt A t) * f s := by
    ext s; simp only [horizSmoothDiffKernel_def, add_mul]
  rw [hfun]
  exact h1.add h2

/-- Pointwise operator decomposition
$C_{A,\varepsilon} f = R_{A,\varepsilon} f - T_{A,\varepsilon} f$ for every
$f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem horizCauchyOp_eq_horizSmoothDiffOp_sub {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) (t : ℝ) :
    horizCauchyOp A ε f t = horizSmoothDiffOp A ε f t - Complex.lipschitzCauchyOp A ε f t := by
  have h1 := integrable_horizCauchyKernel_mul hA hε hf t
  have h2 := Complex.integrable_smoothCauchyKernel_lipschitz_mul hA hε hf t
  have hsum : horizSmoothDiffOp A ε f t =
      horizCauchyOp A ε f t + Complex.lipschitzCauchyOp A ε f t := by
    rw [horizSmoothDiffOp_def, horizCauchyOp_def, Complex.lipschitzCauchyOp_def,
      ← integral_add h1 h2]
    congr 1; ext s; simp only [horizSmoothDiffKernel_def, add_mul]
  rw [hsum, add_sub_cancel_right]

/-- Radial annular majorant kernel
$k_{L,\varepsilon}(u) = |u|^{-1}$ for $\varepsilon/(1+L) < |u| < 2\varepsilon$ and $0$ otherwise. -/
def annularMajorantKernel (L ε u : ℝ) : ℝ :=
  if ε / (1 + L) < |u| ∧ |u| < 2 * ε then |u|⁻¹ else 0

/-- Definitional formula for `PaperLib.HarmonicAnalysis.annularMajorantKernel`. -/
theorem annularMajorantKernel_def (L ε u : ℝ) :
    annularMajorantKernel L ε u =
      if ε / (1 + L) < |u| ∧ |u| < 2 * ε then |u|⁻¹ else 0 := by
  unfold annularMajorantKernel
  rfl

/-- Nonnegativity of `annularMajorantKernel`. -/
theorem annularMajorantKernel_nonneg (L ε u : ℝ) : 0 ≤ annularMajorantKernel L ε u := by
  unfold annularMajorantKernel
  split_ifs <;> positivity

/-- Borel measurability of `annularMajorantKernel`. -/
theorem measurable_annularMajorantKernel (L ε : ℝ) : Measurable (annularMajorantKernel L ε) := by
  have hset : MeasurableSet {u : ℝ | ε / (1 + L) < |u| ∧ |u| < 2 * ε} :=
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet
  have heq : annularMajorantKernel L ε =
      fun u : ℝ ↦ if u ∈ {u : ℝ | ε / (1 + L) < |u| ∧ |u| < 2 * ε} then |u|⁻¹ else 0 := by
    ext u; simp [annularMajorantKernel_def]
  rw [heq]
  exact Measurable.ite hset continuous_abs.measurable.inv measurable_const

/-- Joint Borel measurability of $(t, s) \mapsto R_{A,\varepsilon}(t, s)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_horizSmoothDiffKernel {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε) :
    Measurable (Function.uncurry (horizSmoothDiffKernel A ε)) := by
  have hγ : Continuous (Complex.lipschitzGraphPt A) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hA.continuous))
  have hsm : Continuous (fun p : ℝ × ℝ ↦
      Complex.smoothCauchyKernel ε
        (Complex.lipschitzGraphPt A p.2 - Complex.lipschitzGraphPt A p.1)) :=
    (Complex.continuous_smoothCauchyKernel hε).comp
      ((hγ.comp continuous_snd).sub (hγ.comp continuous_fst))
  have heq : Function.uncurry (horizSmoothDiffKernel A ε) =
      fun p : ℝ × ℝ ↦ horizCauchyKernel A ε p.1 p.2 +
        Complex.smoothCauchyKernel ε
          (Complex.lipschitzGraphPt A p.2 - Complex.lipschitzGraphPt A p.1) := by
    ext p; exact horizSmoothDiffKernel_def A ε p.1 p.2
  rw [heq]
  exact (measurable_horizCauchyKernel hA ε).add hsm.measurable

/-- Annular pointwise domination $|R_{A,\varepsilon}(t, s)| \le k_{L,\varepsilon}(t - s)$. -/
theorem norm_horizSmoothDiffKernel_le {L : ℝ} (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε) (t s : ℝ) :
    ‖horizSmoothDiffKernel A ε t s‖ ≤ annularMajorantKernel L ε (t - s) := by
  set z : ℂ := Complex.lipschitzGraphPt A t - Complex.lipschitzGraphPt A s
  have hdiff : horizSmoothDiffKernel A ε t s =
      horizCauchyKernel A ε t s - Complex.smoothCauchyKernel ε z := by
    have hsub : Complex.lipschitzGraphPt A s - Complex.lipschitzGraphPt A t = -z := by
      dsimp [z]; ring
    rw [horizSmoothDiffKernel_def, hsub, Complex.smoothCauchyKernel_neg, sub_eq_add_neg]
  have hz_ge : |t - s| ≤ ‖z‖ := Complex.abs_sub_le_norm_lipschitzGraphPt_sub A t s
  have hz_le : ‖z‖ ≤ (1 + L) * |t - s| := by
    have h := Complex.norm_lipschitzGraphPt_sub_le hA t s
    rwa [Real.coe_toNNReal L hL] at h
  have h1L_ge : 1 ≤ 1 + L := le_add_of_nonneg_right hL
  have h1L_pos : 0 < 1 + L := by positivity
  rw [hdiff]
  by_cases hsmall : (1 + L) * |t - s| ≤ ε
  · have hts_le : |t - s| ≤ ε :=
      (le_mul_of_one_le_left (abs_nonneg _) h1L_ge).trans hsmall
    have hz_le_eps : ‖z‖ ≤ ε := hz_le.trans hsmall
    rw [horizCauchyKernel_of_le hts_le, Complex.smoothCauchyKernel_of_norm_le hε hz_le_eps,
      sub_self, norm_zero]
    exact annularMajorantKernel_nonneg L ε (t - s)
  · by_cases hbig : 2 * ε ≤ |t - s|
    · have hts_gt : ε < |t - s| := by linarith
      have hz_ge2 : 2 * ε ≤ ‖z‖ := hbig.trans hz_ge
      rw [horizCauchyKernel_eq_lipschitzGraphPt, ite_eq_left_iff.mpr (fun hn ↦ absurd hts_gt hn),
        Complex.smoothCauchyKernel_of_two_mul_le hε hz_ge2, sub_self, norm_zero]
      exact annularMajorantKernel_nonneg L ε (t - s)
    · have hsmall' : ε / (1 + L) < |t - s| := (div_lt_iff₀ h1L_pos).mpr (by
        rw [mul_comm]; exact lt_of_not_ge hsmall)
      have hbig' : |t - s| < 2 * ε := lt_of_not_ge hbig
      have habs_pos : 0 < |t - s| := lt_of_le_of_lt (by positivity) hsmall'
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le habs_pos hz_ge
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hnum : (if ε < |t - s| then z⁻¹ else 0) - Complex.smoothCauchyKernel ε z =
          (((if ε < |t - s| then (1 : ℝ) else 0) -
            Complex.cauchyCutoff (‖z‖ / ε) : ℝ) : ℂ) / z := by
        rw [Complex.smoothCauchyKernel_def]
        split_ifs <;> simp [div_eq_mul_inv, sub_mul]
      rw [horizCauchyKernel_eq_lipschitzGraphPt, hnum, norm_div, Complex.norm_real,
        Real.norm_eq_abs]
      have hcut_bd :
          |(if ε < |t - s| then (1 : ℝ) else 0) - Complex.cauchyCutoff (‖z‖ / ε)| ≤ 1 := by
        have h0 : 0 ≤ Complex.cauchyCutoff (‖z‖ / ε) := Complex.cauchyCutoff_nonneg _
        have h1 : Complex.cauchyCutoff (‖z‖ / ε) ≤ 1 := Complex.cauchyCutoff_le_one _
        rw [abs_le]
        split_ifs <;> constructor <;> linarith
      have hinv_le : ‖z‖⁻¹ ≤ |t - s|⁻¹ := (inv_le_inv₀ hz_pos habs_pos).mpr hz_ge
      calc |(if ε < |t - s| then (1 : ℝ) else 0) - Complex.cauchyCutoff (‖z‖ / ε)| / ‖z‖
          ≤ 1 / ‖z‖ := div_le_div_of_nonneg_right hcut_bd hz_pos.le
        _ = ‖z‖⁻¹ := one_div _
        _ ≤ |t - s|⁻¹ := hinv_le
        _ = annularMajorantKernel L ε (t - s) := by
            simp [annularMajorantKernel_def, hsmall', hbig']

private lemma annularMajorantKernel_eq_indicators {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    annularMajorantKernel L ε =
      fun u : ℝ ↦ Set.indicator (Set.Ioo (ε / (1 + L)) (2 * ε)) (fun v ↦ v⁻¹) u +
        Set.indicator (Set.Ioo (-(2 * ε)) (-(ε / (1 + L)))) (fun v ↦ (-v)⁻¹) u := by
  let a : ℝ := ε / (1 + L)
  let b : ℝ := 2 * ε
  have ha_pos : 0 < a := by dsimp [a]; positivity
  ext u
  rw [annularMajorantKernel_def]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hnotin : u ∉ Set.Ioo a b := fun hmem ↦ by linarith [hmem.1]
    rw [Set.indicator_of_notMem hnotin, zero_add, abs_of_neg hu_neg]
    by_cases hu_mem : u ∈ Set.Ioo (-b) (-a)
    · have hcond : a < -u ∧ -u < b := ⟨by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
      rw [Set.indicator_of_mem hu_mem, ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
    · have hcond : ¬(a < -u ∧ -u < b) :=
        fun h ↦ hu_mem ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hu_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
  · have h1 : (0 : ℝ) ∉ Set.Ioo a b := fun hmem ↦ by linarith [hmem.1]
    have h2 : (0 : ℝ) ∉ Set.Ioo (-b) (-a) := fun hmem ↦ by linarith [hmem.2]
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero, abs_zero]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt_of_ge ha_pos.le)
  · have hnotin : u ∉ Set.Ioo (-b) (-a) := fun hmem ↦ by linarith [hmem.2]
    rw [Set.indicator_of_notMem hnotin, add_zero, abs_of_pos hu_pos]
    by_cases hu_mem : u ∈ Set.Ioo a b
    · have hcond : a < u ∧ u < b := hu_mem
      rw [Set.indicator_of_mem hu_mem, ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn)]
    · have hcond : ¬(a < u ∧ u < b) := fun h ↦ hu_mem h
      rw [Set.indicator_of_notMem hu_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]

private lemma integrable_annularMajorantKernel_pos_piece {L : ℝ} (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (Set.indicator (Set.Ioo (ε / (1 + L)) (2 * ε)) (fun u : ℝ ↦ u⁻¹)) volume := by
  have h1L : 1 ≤ 1 + L := le_add_of_nonneg_right hL
  have ha_pos : 0 < ε / (1 + L) := by positivity
  have hcont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Icc (ε / (1 + L)) (2 * ε)) :=
    continuousOn_inv₀.mono fun u hu ↦ ne_of_gt (lt_of_lt_of_le ha_pos hu.1)
  have hint_Ioo : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo (ε / (1 + L)) (2 * ε)) volume :=
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set Set.Ioo_subset_Ioc_self
  exact hint_Ioo.integrable_indicator measurableSet_Ioo

/-- Integrability of `annularMajorantKernel` on $\mathbb{R}$. -/
theorem integrable_annularMajorantKernel {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    Integrable (annularMajorantKernel L ε) volume := by
  have hint_pos := integrable_annularMajorantKernel_pos_piece hL hε
  have hneg_eq : Set.indicator (Set.Ioo (-(2 * ε)) (-(ε / (1 + L)))) (fun v : ℝ ↦ (-v)⁻¹) =
      fun u ↦ Set.indicator (Set.Ioo (ε / (1 + L)) (2 * ε)) (fun v : ℝ ↦ v⁻¹) (-u) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (-(2 * ε)) (-(ε / (1 + L)))
    · have hneg : -u ∈ Set.Ioo (ε / (1 + L)) (2 * ε) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [hu, hneg]
    · have hneg : -u ∉ Set.Ioo (ε / (1 + L)) (2 * ε) :=
        fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hu, hneg]
  have hint_neg :
      Integrable (Set.indicator (Set.Ioo (-(2 * ε)) (-(ε / (1 + L))))
        (fun v : ℝ ↦ (-v)⁻¹)) volume := by
    rw [hneg_eq]
    exact hint_pos.comp_neg
  rw [annularMajorantKernel_eq_indicators hL hε]
  exact hint_pos.add hint_neg

/-- Exact $L^1$ integral of `annularMajorantKernel`:
$\int_{\mathbb{R}} k_{L,\varepsilon}(u)\,du = 2\log(2(1+L))$. -/
theorem integral_annularMajorantKernel_eq {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, annularMajorantKernel L ε u = 2 * Real.log (2 * (1 + L)) := by
  let a : ℝ := ε / (1 + L)
  let b : ℝ := 2 * ε
  have h1L : 1 ≤ 1 + L := le_add_of_nonneg_right hL
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    have h1 : ε / (1 + L) ≤ ε := div_le_self hε.le h1L
    dsimp [a, b]; linarith
  let fpos : ℝ → ℝ := Set.indicator (Set.Ioo a b) (fun u ↦ u⁻¹)
  let fneg : ℝ → ℝ := Set.indicator (Set.Ioo (-b) (-a)) (fun u ↦ (-u)⁻¹)
  have hint_pos : Integrable fpos volume := integrable_annularMajorantKernel_pos_piece hL hε
  have hfneg_eq : fneg = fun u ↦ fpos (-u) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (-b) (-a)
    · have hneg : -u ∈ Set.Ioo a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simp [fneg, fpos, hu, hneg]
    · have hneg : -u ∉ Set.Ioo a b := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [fneg, fpos, hu, hneg]
  have hint_neg : Integrable fneg volume := by
    rw [hfneg_eq]
    exact hint_pos.comp_neg
  have hIpos : ∫ u : ℝ, fpos u = Real.log (b / a) := by
    dsimp [fpos]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
    have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]
      exact fun h0 ↦ not_lt_of_ge h0.1 ha_pos
    exact integral_inv h0
  have hIneg : ∫ u : ℝ, fneg u = Real.log (b / a) := by
    rw [hfneg_eq, integral_neg_eq_self fpos, hIpos]
  have hba : b / a = 2 * (1 + L) := by
    dsimp [a, b]
    field_simp [hε.ne']
  rw [annularMajorantKernel_eq_indicators hL hε, integral_add hint_pos hint_neg,
    hIpos, hIneg, hba]
  ring

/-- Upper bound $\int_{\mathbb{R}} k_{L,\varepsilon}(u)\,du \le 4(1+L)$ on the $L^1$ norm of
`annularMajorantKernel`. -/
theorem integral_annularMajorantKernel_le {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∫ u : ℝ, annularMajorantKernel L ε u ≤ 4 * (1 + L) := by
  rw [integral_annularMajorantKernel_eq hL hε]
  have hlog : Real.log (2 * (1 + L)) ≤ 2 * (1 + L) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith

private lemma stronglyMeasurable_horizSmoothDiffOp {L : ℝ} {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    StronglyMeasurable (horizSmoothDiffOp A ε f) := by
  have heq : horizSmoothDiffOp A ε f =
      horizSmoothDiffOp A ε (hf.aestronglyMeasurable.mk f) := by
    ext t
    exact integral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.mono fun s hs ↦ by
      dsimp only; rw [hs])
  rw [heq]
  have hK : StronglyMeasurable (fun p : ℝ × ℝ ↦
      horizSmoothDiffKernel A ε p.1 p.2 * hf.aestronglyMeasurable.mk f p.2) :=
    (measurable_horizSmoothDiffKernel hA hε).stronglyMeasurable.mul
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hK.integral_prod_right

/-- Schur–Young $L^2(\mathbb{R})$ bound for the difference operator `horizSmoothDiffOp`:
$\|R_{A,\varepsilon} f\|_{L^2(\mathbb{R})} \le 4(1 + L)\,\|f\|_{L^2(\mathbb{R})}$. -/
theorem eLpNorm_horizSmoothDiffOp_le {L : ℝ} (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (horizSmoothDiffOp A ε f) 2 volume ≤
      ENNReal.ofReal (4 * (1 + L)) * eLpNorm f 2 volume := by
  let k : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ENNReal.ofReal (annularMajorantKernel L ε (t - s))
  let g : ℝ → ℝ≥0∞ := fun s ↦ ‖f s‖ₑ
  have hk_meas : Measurable (Function.uncurry k) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_annularMajorantKernel L ε).comp (measurable_fst.sub measurable_snd))
  have hg_meas : AEMeasurable g volume := hf.aestronglyMeasurable.eNorm
  have hk_int : ∫⁻ u : ℝ, ENNReal.ofReal (annularMajorantKernel L ε u) ≤
      ENNReal.ofReal (4 * (1 + L)) := by
    have hint := integrable_annularMajorantKernel hL hε
    have heq : ∫⁻ u : ℝ, ENNReal.ofReal (annularMajorantKernel L ε u) =
        ENNReal.ofReal (∫ u : ℝ, annularMajorantKernel L ε u) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (annularMajorantKernel_nonneg L ε))).symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (integral_annularMajorantKernel_le hL hε)
  have hrow : ∀ᵐ t ∂volume, ∫⁻ s : ℝ, k t s ≤ ENNReal.ofReal (4 * (1 + L)) :=
    Eventually.of_forall fun t ↦ by
      have heq : ∫⁻ s : ℝ, k t s = ∫⁻ u : ℝ, ENNReal.ofReal (annularMajorantKernel L ε u) := by
        dsimp [k]
        rw [lintegral_sub_left_eq_self (fun u ↦ ENNReal.ofReal (annularMajorantKernel L ε u)) t]
      rw [heq]; exact hk_int
  have hcol : ∀ᵐ s ∂volume, ∫⁻ t : ℝ, k t s ≤ ENNReal.ofReal (4 * (1 + L)) :=
    Eventually.of_forall fun s ↦ by
      have heq : ∫⁻ t : ℝ, k t s = ∫⁻ u : ℝ, ENNReal.ofReal (annularMajorantKernel L ε u) := by
        dsimp [k]
        rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (annularMajorantKernel L ε u)) s]
      rw [heq]; exact hk_int
  have hschur := TauCeti.eLpNorm_lintegral_mul_le hk_meas.aemeasurable hg_meas
    (one_le_two : (1 : ℝ≥0∞) ≤ 2) hrow hcol
  have hconst : ENNReal.ofReal (4 * (1 + L)) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) *
      ENNReal.ofReal (4 * (1 + L)) ^ (2 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal (4 * (1 + L)) := by
    rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      sub_add_cancel, ENNReal.rpow_one]
  rw [hconst] at hschur
  have heNorm_g : eLpNorm g 2 volume = eLpNorm f 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable]
    simp only [g, eNorm_eq_self]
  rw [heNorm_g] at hschur
  have hpt : ∀ t : ℝ, ‖horizSmoothDiffOp A ε f t‖ₑ ≤ ∫⁻ s : ℝ, k t s * g s := by
    intro t
    calc ‖horizSmoothDiffOp A ε f t‖ₑ
        ≤ ∫⁻ s : ℝ, ‖horizSmoothDiffKernel A ε t s * f s‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s : ℝ, ‖horizSmoothDiffKernel A ε t s‖ₑ * g s := by
          simp only [g, eNorm_mul]
      _ ≤ ∫⁻ s : ℝ, k t s * g s := by
          refine lintegral_mono fun s ↦ ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_horizSmoothDiffKernel_le hL hA hε t s)
  have hsm : AEStronglyMeasurable (horizSmoothDiffOp A ε f) volume :=
    (stronglyMeasurable_horizSmoothDiffOp hA hε hf).aestronglyMeasurable
  exact (eLpNorm_mono_eNorm hsm hpt).trans hschur

/-- Membership of `horizSmoothDiffOp A ε f` in $L^2(\mathbb{R}; \mathbb{C})$ for every
$f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_two_horizSmoothDiffOp {L : ℝ} (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (horizSmoothDiffOp A ε f) 2 volume :=
  (eLpNorm_horizSmoothDiffOp_le hL hA hε hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-! ### 3. Polynomial bound and the Coifman–McIntosh–Meyer theorem -/

/-- Explicit quadratic bound `Complex.lipschitzCauchyL2Const (Real.toNNReal L) ≤ 4648 * (1 + L) ^ 2`
for all $L \ge 0$. -/
theorem lipschitzCauchyL2Const_le {L : ℝ} (hL : 0 ≤ L) :
    Complex.lipschitzCauchyL2Const (Real.toNNReal L) ≤ 4648 * (1 + L) ^ 2 := by
  have hdisj_eq : Complex.disjointSchurConst (Real.toNNReal L) =
      32 * ((⌈1 + ((Real.toNNReal L : ℝ≥0) : ℝ)⌉₊ + 1 : ℝ) *
        (2 * Real.sqrt (1 + ((Real.toNNReal L : ℝ≥0) : ℝ)) + 3) +
        3 * (1 + ((Real.toNNReal L : ℝ≥0) : ℝ))) := rfl
  have hnest_eq : Complex.nestedSchurConst (Real.toNNReal L) =
      128 * ((⌈1 + ((Real.toNNReal L : ℝ≥0) : ℝ)⌉₊ : ℝ) *
        (2 * Real.sqrt (1 + ((Real.toNNReal L : ℝ≥0) : ℝ)) + 3) +
        3 * (1 + ((Real.toNNReal L : ℝ≥0) : ℝ))) := rfl
  rw [Complex.lipschitzCauchyL2Const_def, hdisj_eq, hnest_eq,
    Complex.carlesonPackingConst_def, Real.coe_toNNReal L hL]
  set x : ℝ := 1 + L
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hLx : L ≤ x := by dsimp [x]; linarith
  have hx_sq : x ≤ x ^ 2 := by nlinarith
  have hx_cu : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hx_qu : x ^ 3 ≤ x ^ 4 := by nlinarith
  have hsqrt_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil_le : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
  have hdisj : 32 * ((⌈x⌉₊ + 1 : ℝ) * (2 * Real.sqrt x + 3) + 3 * x) ≤ 576 * x ^ 2 := by
    have h1 : (⌈x⌉₊ + 1 : ℝ) ≤ 3 * x := by linarith
    have h2 : 2 * Real.sqrt x + 3 ≤ 5 * x := by linarith
    nlinarith
  have hnest : 128 * ((⌈x⌉₊ : ℝ) * (2 * Real.sqrt x + 3) + 3 * x) ≤ 1664 * x ^ 2 := by
    have h2 : 2 * Real.sqrt x + 3 ≤ 5 * x := by linarith
    nlinarith
  have hpack_sq : 2 * ((104 * L ^ 2 + 64) * (4 * x + 1) + 18) ≤ (42 * x ^ 2) ^ 2 := by
    have hLsq : L ^ 2 ≤ x ^ 2 := by nlinarith
    have h64 : (64 : ℝ) ≤ 64 * x ^ 2 := by nlinarith
    have h18 : (18 : ℝ) ≤ 18 * x ^ 3 := by nlinarith
    have h1 : 4 * x + 1 ≤ 5 * x := by linarith
    nlinarith
  have hpack : Real.sqrt (2 * ((104 * L ^ 2 + 64) * (4 * x + 1) + 18)) ≤ 42 * x ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hpack_sq⟩
  linarith

/-- Uniform $L^2(\mathbb{R}; \mathbb{C})$ boundedness of `horizCauchyOp` with explicit quadratic
constant $4652\,(1 + L)^2$. -/
theorem eLpNorm_horizCauchyOp_le {L : ℝ} (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm (horizCauchyOp A ε f) 2 volume ≤
      ENNReal.ofReal (4652 * (1 + L) ^ 2) * eLpNorm f 2 volume := by
  have heq : horizCauchyOp A ε f = horizSmoothDiffOp A ε f - Complex.lipschitzCauchyOp A ε f := by
    ext t; exact horizCauchyOp_eq_horizSmoothDiffOp_sub hA hε hf t
  have hR_le : eLpNorm (horizSmoothDiffOp A ε f) 2 volume ≤
      ENNReal.ofReal (4 * (1 + L) ^ 2) * eLpNorm f 2 volume := by
    have hsq : 4 * (1 + L) ≤ 4 * (1 + L) ^ 2 := by nlinarith
    refine (eLpNorm_horizSmoothDiffOp_le hL hA hε hf).trans ?_
    gcongr
  have hT_le : eLpNorm (Complex.lipschitzCauchyOp A ε f) 2 volume ≤
      ENNReal.ofReal (4648 * (1 + L) ^ 2) * eLpNorm f 2 volume := by
    refine (Complex.eLpNorm_lipschitzCauchyOp_le hA hε hf).trans ?_
    gcongr
    exact lipschitzCauchyL2Const_le hL
  have htri : eLpNorm (horizCauchyOp A ε f) 2 volume ≤
      eLpNorm (horizSmoothDiffOp A ε f) 2 volume +
        eLpNorm (Complex.lipschitzCauchyOp A ε f) 2 volume := by
    rw [heq]
    exact eLpNorm_sub_le one_le_two
  calc eLpNorm (horizCauchyOp A ε f) 2 volume
      ≤ ENNReal.ofReal (4 * (1 + L) ^ 2) * eLpNorm f 2 volume +
          ENNReal.ofReal (4648 * (1 + L) ^ 2) * eLpNorm f 2 volume :=
        htri.trans (add_le_add hR_le hT_le)
    _ = (ENNReal.ofReal (4 * (1 + L) ^ 2) + ENNReal.ofReal (4648 * (1 + L) ^ 2)) *
          eLpNorm f 2 volume := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (4652 * (1 + L) ^ 2) * eLpNorm f 2 volume := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- Membership of `horizCauchyOp A ε f` in $L^2(\mathbb{R}; \mathbb{C})$ for every
$f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_two_horizCauchyOp {L : ℝ} (hL : 0 ≤ L) {A : ℝ → ℝ}
    (hA : LipschitzWith (Real.toNNReal L) A) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (horizCauchyOp A ε f) 2 volume :=
  (eLpNorm_horizCauchyOp_le hL hA hε hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- **Coifman–McIntosh–Meyer theorem** for the horizontally truncated Cauchy integral on Lipschitz
graphs: there exist universal constants $C_0 > 0$ and $K \ge 1$ (independent of $L$, $A$, and
$\varepsilon > 0$) such that $\|C_{A,\varepsilon} f\|_{L^2(\mathbb{R})} \le C_0 (1 + L)^K
\|f\|_{L^2(\mathbb{R})}$ for every $L$-Lipschitz $A : \mathbb{R} \to \mathbb{R}$, every
$\varepsilon > 0$, and every $f \in L^2(\mathbb{R}; \mathbb{C})$. -/
theorem coifman_mcintosh_meyer_horizCauchyOp :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ {L : ℝ}, 0 ≤ L → ∀ {A : ℝ → ℝ}, LipschitzWith (Real.toNNReal L) A →
        ∀ {ε : ℝ}, 0 < ε → ∀ {f : ℝ → ℂ}, MemLp f 2 volume →
          MemLp (horizCauchyOp A ε f) 2 volume ∧
            eLpNorm (horizCauchyOp A ε f) 2 volume ≤
              ENNReal.ofReal (C₀ * (1 + L) ^ K) * eLpNorm f 2 volume :=
  ⟨4652, by norm_num, 2, by decide, fun {_L} hL {_A} hA {_ε} hε {_f} hf ↦
    ⟨memLp_two_horizCauchyOp hL hA hε hf, eLpNorm_horizCauchyOp_le hL hA hε hf⟩⟩

/-! ### 4. Non-vacuity witnesses -/

private lemma memLp_two_indicator_Icc_one :
    MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume := by
  have hmeas : Measurable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) :=
    measurable_const.indicator measurableSet_Icc
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ‖Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq]
  have hvol : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top.ne
  exact (integrableOn_const (hs := hvol)).integrable_indicator measurableSet_Icc

example : MemLp (horizCauchyOp (fun _ : ℝ ↦ (0 : ℝ)) 1
    (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 2 volume ∧
    eLpNorm (horizCauchyOp (fun _ : ℝ ↦ (0 : ℝ)) 1
      (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 2 volume ≤
      ENNReal.ofReal 4652 *
        eLpNorm (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 volume := by
  have hA : LipschitzWith (Real.toNNReal 0) (fun _ : ℝ ↦ (0 : ℝ)) := by
    rw [Real.toNNReal_zero]; exact LipschitzWith.const 0
  have h := eLpNorm_horizCauchyOp_le (le_refl 0) hA one_pos memLp_two_indicator_Icc_one
  have hm := memLp_two_horizCauchyOp (le_refl 0) hA one_pos memLp_two_indicator_Icc_one
  simpa using And.intro hm h

example : MemLp (horizCauchyOp (id : ℝ → ℝ) 1
    (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 2 volume := by
  have hA : LipschitzWith (Real.toNNReal 1) (id : ℝ → ℝ) := by
    simpa using LipschitzWith.id
  exact memLp_two_horizCauchyOp zero_le_one hA one_pos memLp_two_indicator_Icc_one

end PaperLib.HarmonicAnalysis
