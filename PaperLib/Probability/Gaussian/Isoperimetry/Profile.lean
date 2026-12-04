module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv

/-!
# The One-Dimensional Gaussian Isoperimetric Profile

This module (`PaperLib.Probability.Gaussian.Isoperimetry.Profile`) defines the one-dimensional
Gaussian isoperimetric profile `PaperLib.ProbabilityTheory.gaussianIsop`,
$$I(v) = \phi(\Phi^{-1}(v)) \quad (0 < v < 1), \qquad I(v) = 0 \quad (v \notin (0, 1)),$$
built directly on Mathlib's `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`,
and `ProbabilityTheory.cdf`, together with `TauCeti`'s Gaussian CDF and quantile theories, and
develops its complete analytic, differential, and concavity API.

## Main definitions

- `PaperLib.ProbabilityTheory.gaussianIsop`: the one-dimensional Gaussian isoperimetric profile
  $I(v) = \phi(\Phi^{-1}(v))$ for $v \in (0, 1)$, extended by $0$ outside $(0, 1)$.

## Main results

- `PaperLib.ProbabilityTheory.gaussianIsop_def`,
  `PaperLib.ProbabilityTheory.gaussianIsop_apply_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.gaussianIsop_of_nonpos`,
  `PaperLib.ProbabilityTheory.gaussianIsop_of_one_le`,
  `PaperLib.ProbabilityTheory.gaussianIsop_of_notMem`,
  `PaperLib.ProbabilityTheory.gaussianIsop_zero`,
  `PaperLib.ProbabilityTheory.gaussianIsop_one`,
  `PaperLib.ProbabilityTheory.gaussianIsop_half`,
  `PaperLib.ProbabilityTheory.gaussianIsop_inv_two`,
  `PaperLib.ProbabilityTheory.gaussianIsop_cdf`: fundamental evaluation identities.
- `PaperLib.ProbabilityTheory.gaussianIsop_nonneg`,
  `PaperLib.ProbabilityTheory.gaussianIsop_pos_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.gaussianIsop_pos_iff`,
  `PaperLib.ProbabilityTheory.gaussianIsop_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.gaussianIsop_le_half`,
  `PaperLib.ProbabilityTheory.gaussianIsop_le_inv_sqrt_two_pi`,
  `PaperLib.ProbabilityTheory.gaussianIsop_symm`,
  `PaperLib.ProbabilityTheory.strictMonoOn_gaussianIsop_Icc`,
  `PaperLib.ProbabilityTheory.strictAntiOn_gaussianIsop_Icc`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianIsop_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_gaussianIsop_nhdsLT_one`,
  `PaperLib.ProbabilityTheory.continuous_gaussianIsop`: positivity, symmetry around $1 / 2$,
  piecewise strict monotonicity, endpoint limits, and global continuity.
- `PaperLib.ProbabilityTheory.hasDerivAt_quantile_gaussianReal_zero_one`,
  `PaperLib.ProbabilityTheory.hasDerivAt_gaussianIsop`,
  `PaperLib.ProbabilityTheory.differentiableAt_gaussianIsop`,
  `PaperLib.ProbabilityTheory.deriv_gaussianIsop`,
  `PaperLib.ProbabilityTheory.hasDerivAt_deriv_gaussianIsop`,
  `PaperLib.ProbabilityTheory.deriv_deriv_gaussianIsop`,
  `PaperLib.ProbabilityTheory.gaussianIsop_mul_deriv_deriv_eq_neg_one`: inverse-function
  derivative of the standard normal quantile, first and second derivatives of $I$, and the
  differential identity $I(v) I''(v) = -1$ on $(0, 1)$.
- `PaperLib.ProbabilityTheory.strictConcaveOn_gaussianIsop`,
  `PaperLib.ProbabilityTheory.concaveOn_gaussianIsop`,
  `PaperLib.ProbabilityTheory.sqrt_two_div_pi_mul_min_lt_gaussianIsop`,
  `PaperLib.ProbabilityTheory.sqrt_two_div_pi_mul_min_le_gaussianIsop`: strict concavity of $I$
  on $[0, 1]$ and the Cheeger-type lower bound $\sqrt{2 / \pi} \min(v, 1 - v) \le I(v)$ with
  strictness on $(0, 1 / 2) \cup (1 / 2, 1)$.
- `PaperLib.ProbabilityTheory.gaussianIsop_half_pos`,
  `PaperLib.ProbabilityTheory.gaussianIsop_neg_one`: concrete positive and negative benchmark
  evaluations.

## References

- Michel Ledoux, *The Concentration of Measure Phenomenon*, American Mathematical Society, 2005,
  doi:10.1090/surv/089.
- Vladimir Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.
- Christer Borell, *The Brunn-Minkowski inequality in Gauss space*, Inventiones Mathematicae 30
  (1975), 207–216, doi:10.1007/bf01425510.
- S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, The Annals of Probability 25 (1997), 206–214,
  doi:10.1214/aop/1024404285.
- E. A. Carlen and C. Kerce, *On the cases of equality in Bobkov's inequality and Gaussian
  rearrangement*, Calculus of Variations and Partial Differential Equations 13 (2001), 1–18,
  doi:10.1007/pl00009921.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Definition and fundamental evaluations -/

/-- The one-dimensional Gaussian isoperimetric profile $I(v) = \phi(\Phi^{-1}(v))$ for
$v \in (0, 1)$, extended by $0$ outside $(0, 1)$. -/
def gaussianIsop (v : ℝ) : ℝ :=
  if v ∈ Set.Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile v) else 0

/-- Defining piecewise formula for `PaperLib.ProbabilityTheory.gaussianIsop`. -/
theorem gaussianIsop_def (v : ℝ) :
    gaussianIsop v =
      if v ∈ Set.Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile v) else 0 := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.gaussianIsop` on the open unit interval `(0, 1)`. -/
theorem gaussianIsop_apply_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    gaussianIsop v = gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile v) := by
  rw [gaussianIsop_def, ite_eq_left hv]

/-- Outside `(0, 1)`, `PaperLib.ProbabilityTheory.gaussianIsop` vanishes. -/
theorem gaussianIsop_of_notMem {v : ℝ} (hv : v ∉ Set.Ioo 0 1) :
    gaussianIsop v = 0 := by
  rw [gaussianIsop_def, ite_eq_right hv]

/-- For `v ≤ 0`, `PaperLib.ProbabilityTheory.gaussianIsop v` equals `0`. -/
theorem gaussianIsop_of_nonpos {v : ℝ} (hv : v ≤ 0) : gaussianIsop v = 0 :=
  gaussianIsop_of_notMem fun h ↦ h.1.not_ge hv

/-- For `1 ≤ v`, `PaperLib.ProbabilityTheory.gaussianIsop v` equals `0`. -/
theorem gaussianIsop_of_one_le {v : ℝ} (hv : 1 ≤ v) : gaussianIsop v = 0 :=
  gaussianIsop_of_notMem fun h ↦ h.2.not_ge hv

/-- Value of `PaperLib.ProbabilityTheory.gaussianIsop` at `0`. -/
@[simp, grind =]
theorem gaussianIsop_zero : gaussianIsop 0 = 0 :=
  gaussianIsop_of_nonpos le_rfl

/-- Value of `PaperLib.ProbabilityTheory.gaussianIsop` at `1`. -/
@[simp, grind =]
theorem gaussianIsop_one : gaussianIsop 1 = 0 :=
  gaussianIsop_of_one_le le_rfl

private lemma quantile_gaussianReal_zero_one_half :
    (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  refine Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero) ⟨by norm_num, by norm_num⟩

private lemma gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  simp

/-- Value of `PaperLib.ProbabilityTheory.gaussianIsop` at `1 / 2`: $I(1 / 2) = (2\pi)^{-1/2}$. -/
@[grind =]
theorem gaussianIsop_half : gaussianIsop (1 / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianIsop_apply_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    quantile_gaussianReal_zero_one_half, gaussianPDFReal_zero_one_zero]

/-- Simp-normal evaluation of `PaperLib.ProbabilityTheory.gaussianIsop` at `2⁻¹`. -/
@[simp, grind =]
theorem gaussianIsop_inv_two : gaussianIsop 2⁻¹ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [← one_div, gaussianIsop_half]

/-- Evaluating `PaperLib.ProbabilityTheory.gaussianIsop` at `cdf (gaussianReal 0 1) x` recovers the
standard Gaussian density `gaussianPDFReal 0 1 x`. -/
@[simp, grind =]
theorem gaussianIsop_cdf (x : ℝ) :
    gaussianIsop (cdf (gaussianReal 0 1) x) = gaussianPDFReal 0 1 x := by
  have hx : cdf (gaussianReal 0 1) x ∈ Set.Ioo 0 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  rw [gaussianIsop_apply_of_mem_Ioo hx,
    Measure.quantile_cdf (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _) hx]

/-! ### Positivity, symmetry, monotonicity, limits, and continuity -/

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is everywhere nonnegative. -/
theorem gaussianIsop_nonneg (v : ℝ) : 0 ≤ gaussianIsop v := by
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · rw [gaussianIsop_apply_of_mem_Ioo hv]
    exact gaussianPDFReal_nonneg 0 1 _
  · rw [gaussianIsop_of_notMem hv]

/-- On `(0, 1)`, `PaperLib.ProbabilityTheory.gaussianIsop` is strictly positive. -/
theorem gaussianIsop_pos_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo 0 1) : 0 < gaussianIsop v := by
  rw [gaussianIsop_apply_of_mem_Ioo hv]
  exact gaussianPDFReal_pos 0 1 _ one_ne_zero

/-- `0 < gaussianIsop v` holds if and only if `v ∈ Set.Ioo 0 1`. -/
theorem gaussianIsop_pos_iff {v : ℝ} : 0 < gaussianIsop v ↔ v ∈ Set.Ioo 0 1 := by
  refine ⟨fun h ↦ ?_, gaussianIsop_pos_of_mem_Ioo⟩
  by_contra hv
  rw [gaussianIsop_of_notMem hv] at h
  exact lt_irrefl 0 h

/-- `gaussianIsop v = 0` holds if and only if `v ∉ Set.Ioo 0 1`. -/
theorem gaussianIsop_eq_zero_iff {v : ℝ} : gaussianIsop v = 0 ↔ v ∉ Set.Ioo 0 1 := by
  refine ⟨fun h hv ↦ (gaussianIsop_pos_of_mem_Ioo hv).ne' h, gaussianIsop_of_notMem⟩

/-- Global upper bound `gaussianIsop v ≤ gaussianIsop (1 / 2)` attaining the maximum at `1 / 2`. -/
theorem gaussianIsop_le_half (v : ℝ) : gaussianIsop v ≤ gaussianIsop (1 / 2) := by
  rw [gaussianIsop_half]
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · rw [gaussianIsop_apply_of_mem_Ioo hv, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-((gaussianReal 0 1).quantile v ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact mul_le_of_le_one_right (by positivity) hexp
  · rw [gaussianIsop_of_notMem hv]
    positivity

/-- Global upper bound `gaussianIsop v ≤ (Real.sqrt (2 * Real.pi))⁻¹`. -/
theorem gaussianIsop_le_inv_sqrt_two_pi (v : ℝ) :
    gaussianIsop v ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
  gaussianIsop_half ▸ gaussianIsop_le_half v

private lemma quantile_gaussianReal_zero_one_one_sub {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    (gaussianReal 0 1).quantile (1 - v) = -(gaussianReal 0 1).quantile v := by
  have hcdf : cdf (gaussianReal 0 1) (-((gaussianReal 0 1).quantile v)) = 1 - v := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hv.1 hv.2]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    hcdf ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩

/-- Symmetry of `PaperLib.ProbabilityTheory.gaussianIsop` around `1 / 2`:
`gaussianIsop (1 - v) = gaussianIsop v` for all `v : ℝ`. -/
theorem gaussianIsop_symm (v : ℝ) : gaussianIsop (1 - v) = gaussianIsop v := by
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · have hv' : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hv.2, sub_lt_self 1 hv.1⟩
    rw [gaussianIsop_apply_of_mem_Ioo hv', gaussianIsop_apply_of_mem_Ioo hv,
      quantile_gaussianReal_zero_one_one_sub hv, TauCeti.Probability.gaussianPDFReal_zero_neg]
  · have hv' : 1 - v ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hv ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [gaussianIsop_of_notMem hv', gaussianIsop_of_notMem hv]

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_gaussianIsop_Icc : StrictMonoOn gaussianIsop (Set.Icc 0 (1 / 2)) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [gaussianIsop_zero]
    exact gaussianIsop_pos_of_mem_Ioo ⟨huv, by linarith [hv.2]⟩
  · have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, by linarith [hu.2]⟩
    have hv_mem : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0.trans huv, by linarith [hv.2]⟩
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hq_lt : (gaussianReal 0 1).quantile u < (gaussianReal 0 1).quantile v :=
      Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1) hu_mem hv_mem huv
    have hq_le : (gaussianReal 0 1).quantile v ≤ 0 := by
      calc (gaussianReal 0 1).quantile v
          ≤ (gaussianReal 0 1).quantile (1 / 2) :=
            Measure.monotoneOn_quantile (gaussianReal 0 1) hv_mem ⟨by norm_num, by norm_num⟩ hv.2
        _ = 0 := quantile_gaussianReal_zero_one_half
    have hsq_lt : (gaussianReal 0 1).quantile v ^ 2 < (gaussianReal 0 1).quantile u ^ 2 := by
      nlinarith
    rw [gaussianIsop_apply_of_mem_Ioo hu_mem, gaussianIsop_apply_of_mem_Ioo hv_mem,
      TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by positivity)

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is strictly decreasing on `[1 / 2, 1]`. -/
theorem strictAntiOn_gaussianIsop_Icc : StrictAntiOn gaussianIsop (Set.Icc (1 / 2) 1) := by
  intro u hu v hv huv
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [← gaussianIsop_symm u, ← gaussianIsop_symm v]
  exact strictMonoOn_gaussianIsop_Icc hv' hu' (sub_lt_sub_left huv 1)

/-- Right-hand endpoint limit `gaussianIsop v → 0` as `v → 0⁺`. -/
theorem tendsto_gaussianIsop_nhdsGT_zero : Tendsto gaussianIsop (𝓝[>] 0) (𝓝 0) := by
  have hq_bot : Tendsto (fun v : ℝ ↦ (gaussianReal 0 1).quantile v) (𝓝[>] 0) atBot := by
    have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact EReal.tendsto_coe_nhds_bot_iff.mp h
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
    refine tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr ⟨-(|b| + 1), fun x hx ↦ ?_⟩
    have hax : |b| + 1 ≤ -x := by linarith
    have hb1 : b ≤ |b| + 1 := (le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)
    nlinarith [abs_nonneg b]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const zero_lt_two))
  have hpdf : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹)).mul hexp
    rw [mul_zero] at hmul
    exact hmul.congr fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm
  refine (hpdf.comp hq_bot).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
  exact (gaussianIsop_apply_of_mem_Ioo hv).symm

/-- Left-hand endpoint limit `gaussianIsop v → 0` as `v → 1⁻`. -/
theorem tendsto_gaussianIsop_nhdsLT_one : Tendsto gaussianIsop (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun v : ℝ ↦ 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuousWithinAt_id (s := Set.Iio 1) (x := (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact sub_pos.mpr hv
  exact (tendsto_gaussianIsop_nhdsGT_zero.comp hsub).congr fun v ↦ gaussianIsop_symm v

private lemma continuousAt_gaussianIsop_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    ContinuousAt gaussianIsop v := by
  have hq_cont : ContinuousOn ((gaussianReal 0 1).quantile) (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    change Continuous fun x : ℝ ↦ gaussianPDFReal 0 1 x
    simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    fun_prop
  have hcomp : ContinuousAt (fun u ↦ gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u)) v :=
    hpdf_cont.continuousAt.comp (hq_cont.continuousAt (Ioo_mem_nhds hv.1 hv.2))
  refine hcomp.congr ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  exact (gaussianIsop_apply_of_mem_Ioo hu).symm

private lemma continuousAt_gaussianIsop_zero : ContinuousAt gaussianIsop 0 := by
  have hleft : ContinuousWithinAt gaussianIsop (Set.Iic 0) 0 := by
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ gaussianIsop_zero
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact gaussianIsop_of_nonpos hu
  have hright : ContinuousWithinAt gaussianIsop (Set.Ioi 0) 0 := by
    rw [ContinuousWithinAt, gaussianIsop_zero]
    exact tendsto_gaussianIsop_nhdsGT_zero
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hleft.union hright

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_gaussianIsop : Continuous gaussianIsop := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv0 | rfl | hv0
  · exact continuousAt_const.congr
      (Filter.Eventually.mono (Iio_mem_nhds hv0) fun u hu ↦ (gaussianIsop_of_nonpos hu.le).symm)
  · exact continuousAt_gaussianIsop_zero
  · rcases lt_trichotomy v 1 with hv1 | rfl | hv1
    · exact continuousAt_gaussianIsop_of_mem_Ioo ⟨hv0, hv1⟩
    · have h0 : ContinuousAt gaussianIsop (1 - 1 : ℝ) := by
        simpa only [sub_self] using continuousAt_gaussianIsop_zero
      have hcomp : ContinuousAt (fun u : ℝ ↦ gaussianIsop (1 - u)) 1 :=
        h0.comp (continuous_sub_left 1).continuousAt
      exact hcomp.congr (Eventually.of_forall fun u ↦ gaussianIsop_symm u)
    · exact continuousAt_const.congr
        (Filter.Eventually.mono (Ioi_mem_nhds hv1) fun u hu ↦ (gaussianIsop_of_one_le hu.le).symm)

/-! ### Calculus, differential equation, and strict concavity -/

/-- Derivative of the standard normal quantile on `(0, 1)`:
`(d/dv) Φ⁻¹(v) = (I(v))⁻¹`. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    HasDerivAt (Measure.quantile (gaussianReal 0 1)) (gaussianIsop v)⁻¹ v := by
  set x := (gaussianReal 0 1).quantile v
  have hq_cont : ContinuousAt (Measure.quantile (gaussianReal 0 1)) v :=
    (Measure.continuousOn_quantile (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)).continuousAt
      (Ioo_mem_nhds hv.1 hv.2)
  have hcdf_deriv : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hinv : ∀ᶠ y in 𝓝 v, cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile y) = y := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy
    exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hy.1 hy.2
  rw [gaussianIsop_apply_of_mem_Ioo hv]
  exact hcdf_deriv.of_local_left_inverse hq_cont hne hinv

/-- First derivative of `PaperLib.ProbabilityTheory.gaussianIsop` on `(0, 1)`:
`I'(v) = -Φ⁻¹(v)`. -/
theorem hasDerivAt_gaussianIsop {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    HasDerivAt gaussianIsop (-((gaussianReal 0 1).quantile v)) v := by
  set x := (gaussianReal 0 1).quantile v
  have hpdf : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianIsop v) x := by
    have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    simp only [sub_zero, NNReal.coe_one, div_one] at h
    rwa [← gaussianIsop_apply_of_mem_Ioo hv] at h
  have hcomp : HasDerivAt (fun u ↦ gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u)) (-x) v := by
    have hc := hpdf.comp v (hasDerivAt_quantile_gaussianReal_zero_one hv)
    have hmul : -x * gaussianIsop v * (gaussianIsop v)⁻¹ = -x := by
      rw [mul_assoc, mul_inv_cancel₀ (gaussianIsop_pos_of_mem_Ioo hv).ne', mul_one]
    rwa [hmul] at hc
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  exact gaussianIsop_apply_of_mem_Ioo hu

/-- Differentiability of `PaperLib.ProbabilityTheory.gaussianIsop` at every `v ∈ (0, 1)`. -/
theorem differentiableAt_gaussianIsop {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ gaussianIsop v :=
  (hasDerivAt_gaussianIsop hv).differentiableAt

/-- Pointwise derivative formula `deriv gaussianIsop v = -(gaussianReal 0 1).quantile v` on
`(0, 1)`. -/
theorem deriv_gaussianIsop {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    deriv gaussianIsop v = -((gaussianReal 0 1).quantile v) :=
  (hasDerivAt_gaussianIsop hv).deriv

/-- Second derivative of `PaperLib.ProbabilityTheory.gaussianIsop` on `(0, 1)`:
`HasDerivAt (deriv gaussianIsop) (-(gaussianIsop v)⁻¹) v`. -/
theorem hasDerivAt_deriv_gaussianIsop {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv gaussianIsop) (-(gaussianIsop v)⁻¹) v := by
  refine (hasDerivAt_quantile_gaussianReal_zero_one hv).neg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu
  exact deriv_gaussianIsop hu

/-- Pointwise second derivative formula `deriv (deriv gaussianIsop) v = -(gaussianIsop v)⁻¹` on
`(0, 1)`. -/
theorem deriv_deriv_gaussianIsop {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    deriv (deriv gaussianIsop) v = -(gaussianIsop v)⁻¹ :=
  (hasDerivAt_deriv_gaussianIsop hv).deriv

/-- Fundamental differential identity of the Gaussian isoperimetric profile:
`I(v) * I''(v) = -1` for every `v ∈ (0, 1)`. -/
theorem gaussianIsop_mul_deriv_deriv_eq_neg_one {v : ℝ} (hv : v ∈ Set.Ioo 0 1) :
    gaussianIsop v * deriv (deriv gaussianIsop) v = -1 := by
  rw [deriv_deriv_gaussianIsop hv, mul_neg, mul_inv_cancel₀ (gaussianIsop_pos_of_mem_Ioo hv).ne']

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_gaussianIsop : StrictConcaveOn ℝ (Set.Icc 0 1) gaussianIsop := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
    continuous_gaussianIsop.continuousOn ?_
  rw [interior_Icc]
  intro u hu v hv huv
  rw [deriv_gaussianIsop hu, deriv_gaussianIsop hv, neg_lt_neg_iff]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1) hu hv huv

/-- `PaperLib.ProbabilityTheory.gaussianIsop` is concave on `[0, 1]`. -/
theorem concaveOn_gaussianIsop : ConcaveOn ℝ (Set.Icc 0 1) gaussianIsop :=
  strictConcaveOn_gaussianIsop.concaveOn

private lemma two_mul_inv_sqrt_two_pi :
    2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hpi.ne']

private lemma sqrt_two_div_pi_mul_lt_gaussianIsop_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo 0 (1 / 2)) :
    Real.sqrt (2 / Real.pi) * v < gaussianIsop v := by
  have hconc := strictConcaveOn_gaussianIsop.2 (x := (0 : ℝ)) (y := (1 / 2 : ℝ))
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (sub_pos.mpr (by linarith [hv.2] : 2 * v < 1)) (by linarith [hv.1] : 0 < 2 * v)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, gaussianIsop_zero, gaussianIsop_half] at hconc
  have hlin : (2 * v) * (1 / 2 : ℝ) = v := by ring
  rw [hlin] at hconc
  have hlhs : (2 * v) * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) * v := by
    rw [← two_mul_inv_sqrt_two_pi]
    ring
  rwa [hlhs] at hconc

/-- Strict Cheeger-type linear lower bound on `(0, 1 / 2) ∪ (1 / 2, 1)`:
`√(2 / π) * min v (1 - v) < gaussianIsop v`. -/
theorem sqrt_two_div_pi_mul_min_lt_gaussianIsop
    {v : ℝ} (hv : v ∈ Set.Ioo 0 (1 / 2) ∪ Set.Ioo (1 / 2) 1) :
    Real.sqrt (2 / Real.pi) * min v (1 - v) < gaussianIsop v := by
  rcases hv with hv1 | hv2
  · have hmin : min v (1 - v) = v := min_eq_left (by linarith [hv1.2])
    rw [hmin]
    exact sqrt_two_div_pi_mul_lt_gaussianIsop_of_mem_Ioo hv1
  · have hmin : min v (1 - v) = 1 - v := min_eq_right (by linarith [hv2.1])
    have hv' : 1 - v ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.mpr hv2.2, by linarith [hv2.1]⟩
    rw [hmin, ← gaussianIsop_symm v]
    exact sqrt_two_div_pi_mul_lt_gaussianIsop_of_mem_Ioo hv'

/-- Cheeger-type linear lower bound on `[0, 1]`:
`√(2 / π) * min v (1 - v) ≤ gaussianIsop v`. -/
theorem sqrt_two_div_pi_mul_min_le_gaussianIsop {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    Real.sqrt (2 / Real.pi) * min v (1 - v) ≤ gaussianIsop v := by
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · simp
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · simp
  rcases lt_trichotomy v (1 / 2) with hlt | rfl | hgt
  · exact (sqrt_two_div_pi_mul_min_lt_gaussianIsop (Or.inl ⟨hv0, hlt⟩)).le
  · have hmin : min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := by norm_num
    rw [hmin, gaussianIsop_half, ← two_mul_inv_sqrt_two_pi, mul_comm, ← mul_assoc]
    norm_num
  · exact (sqrt_two_div_pi_mul_min_lt_gaussianIsop (Or.inr ⟨hgt, hv1⟩)).le

/-! ### Concrete benchmark evaluations -/

/-- Positive benchmark check: `gaussianIsop (1 / 2) > 0`. -/
theorem gaussianIsop_half_pos : 0 < gaussianIsop (1 / 2) :=
  gaussianIsop_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩

/-- Negative-domain benchmark check: `gaussianIsop (-1) = 0`. -/
theorem gaussianIsop_neg_one : gaussianIsop (-1) = 0 :=
  gaussianIsop_of_nonpos (by norm_num)

end PaperLib.ProbabilityTheory

end
