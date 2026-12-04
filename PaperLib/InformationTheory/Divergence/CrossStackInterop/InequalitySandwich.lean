/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.VajdaPinsker.Basic

import PaperLib.InformationTheory.Divergence.CrossStackInterop.RenyiEntropyBridge
import PaperLib.InformationTheory.KullbackLeibler.JensenShannonMetric
import PaperLib.InformationTheory.VajdaPinsker.Parametrization
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Unified Cross-Stack Divergence Inequality Hierarchy and Data Processing

This module establishes the unified comparison hierarchy and Markov-kernel data-processing
inequalities across all bridged statistical divergences (`tvDist` / `etvDist` / `probTvDist`,
`hellingerSq` / `sqHellingerDist` / `ehellingerSq`, `jensenShannonDiv`, `klDiv`, `renyiDiv`,
`chiSqDiv`, and `jeffreysDiv`):

1. **Le Cam's two-sided TV--Hellinger sandwich** in both Hellinger conventions:
   $H_{1/2}^2 \le \mathrm{TV} \le \sqrt{H_{1/2}^2}\,\sqrt{2 - H_{1/2}^2}$ (with
   $\mathrm{TV} = \mathrm{tvDist}/2$) and
   $H_2^2 \le \mathrm{tvDist} \le \sqrt{H_2^2}\,\sqrt{4 - H_2^2}$.
2. **Pinsker, Bretagnolle--Huber, and Vajda lower bounds on $D_{\mathrm{KL}}$ via TV**:
   Pinsker's bound $\mathrm{TV} \le \sqrt{D_{\mathrm{KL}} / 2}$, Bretagnolle--Huber's bound
   $\mathrm{TV} \le \sqrt{1 - e^{-D_{\mathrm{KL}}}}$, the exact Vajda curve lower bound
   $L(\mathrm{TV}) \le D_{\mathrm{KL}}$, and Vajda's explicit closed-form bound
   $\log\frac{2 + V}{2 - V} - \frac{2V}{2 + V} \le D_{\mathrm{KL}}$ for $V = \mathrm{tvDist} < 2$.
3. **Unified Hellinger--Rényi--KL--$\chi^2$ comparison hierarchy**:
   $2 H_{1/2}^2 \le D_{1/2} \le D_{\mathrm{KL}} \le D_2 = \log(1 + \chi^2) \le \chi^2$
   (in both extended and real forms, and in both Hellinger normalizations).
4. **Lin's and Topsøe's Jensen--Shannon bounds** via TV, Hellinger, and Jeffreys divergence:
   $\frac{1}{2}\mathrm{TV}^2 \le \mathrm{JS} \le (\log 2)\,\mathrm{TV}$, the sharp two-sided
   Hellinger sandwich $(\log 2)\,H_{1/2}^2 \le \mathrm{JS} \le H_{1/2}^2$, and
   $\mathrm{JS} \le \frac{1}{4} J$.
5. **Joint data-processing transfer under Markov kernels** across `etvDist`, `tvDist`,
   `ehellingerSq`, `sqHellingerDist`, `hellingerSq`, `jensenShannonDiv`, `klDiv`, `renyiDiv`,
   `chiSqDiv`, and `jeffreysDiv`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.InformationTheory.DivergenceInterop.leCam_tv_hellinger_sandwich`:
  Le Cam's two-sided TV--Hellinger sandwich in half-normalized convention.
- `PaperLib.InformationTheory.DivergenceInterop.bretagnolleHuber_tv_le_of_klDiv`:
  Bretagnolle--Huber bound `tvDist μ ν / 2 ≤ √(1 - exp (-(klDiv μ ν).toReal))`.
- `PaperLib.InformationTheory.DivergenceInterop.vajda_explicit_tv_le_klDiv`:
  Vajda's closed-form lower bound on `klDiv` in terms of `tvDist`.
- `PaperLib.InformationTheory.DivergenceInterop.klDiv_le_log_one_add_chiSqDiv`:
  `klDiv μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal))`.
- `PaperLib.InformationTheory.DivergenceInterop.jensenShannonDiv_le_log_two_mul_tv`:
  Lin's upper bound `jensenShannonDiv μ ν ≤ ENNReal.ofReal (Real.log 2) * (etvDist μ ν / 2)`.
- `PaperLib.InformationTheory.DivergenceInterop.jensenShannonDiv_hellinger_sandwich`:
  Topsøe's sharp two-sided sandwich `log 2 * sqHellingerDist ≤ JS ≤ sqHellingerDist`.
- `PaperLib.InformationTheory.DivergenceInterop.markovKernel_dataProcessing_all`:
  joint Markov-kernel contraction across all bridged divergences.

## References

- J. Bretagnolle and C. Huber, *Estimation des densités: risque minimax*,
  Z. Wahrsch. Verw. Gebiete **47** (1979), 119–137, `doi:10.1007/bf00535278`.
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer Series in Statistics,
  Springer-Verlag, New York, 1986, ISBN 978-0-387-96307-5.
- J. Lin, *Divergence measures based on the Shannon entropy*,
  IEEE Trans. Inform. Theory **37** (1991), no. 1, 145–151, `doi:10.1109/18.61115`.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Cambridge University Press, Cambridge, 2025, `doi:10.1017/9781108966351`,
  ISBN 978-1-108-83290-8.
- I. Sason and S. Verdú, *$f$-Divergence Inequalities*,
  IEEE Trans. Inform. Theory **62** (2016), no. 11, 5973–6006, `doi:10.1109/tit.2016.2603151`.
- F. Topsøe, *Some inequalities for information divergence and related measures of
  discrimination*, IEEE Trans. Inform. Theory **46** (2000), no. 4, 1602–1609,
  `doi:10.1109/18.850703`.
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer Series in Statistics,
  Springer, New York, 2008, `doi:10.1007/b13794`.
- I. Vajda, *Note on discrimination information and variation*,
  IEEE Trans. Inform. Theory **16** (1970), no. 6, 771–773, `doi:10.1109/tit.1970.1054557`.
-/

public section

open scoped ENNReal NNReal Topology ProbabilityTheory
open Filter InformationTheory InformationTheory.DivergenceInterop
open MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory.DivergenceInterop

/-! ### Le Cam's Two-Sided TV--Hellinger Sandwich -/

/-- Le Cam's two-sided total-variation / Hellinger sandwich in the half-normalized convention
(`sqHellingerDist` in `[0, 1]`, half-TV `tvDist / 2` in `[0, 1]`):
$H_{1/2}^2(\mu, \nu) \le \frac{1}{2}\mathrm{tvDist}(\mu, \nu)
\le \sqrt{H_{1/2}^2(\mu, \nu)}\,\sqrt{2 - H_{1/2}^2(\mu, \nu)}$. -/
theorem leCam_tv_hellinger_sandwich {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sqHellingerDist μ ν ≤ tvDist μ ν / 2 ∧
      tvDist μ ν / 2 ≤ Real.sqrt (sqHellingerDist μ ν) * Real.sqrt (2 - sqHellingerDist μ ν) := by
  have hlow : sqHellingerDist μ ν ≤ tvDist μ ν / 2 := by
    rw [sqHellingerDist_eq_half_hellingerSq]
    linarith [hellingerSq_le_tvDist (μ := μ) (ν := ν)]
  have hup_sq : (tvDist μ ν / 2) ^ 2 ≤ sqHellingerDist μ ν * (2 - sqHellingerDist μ ν) := by
    have h4 := tvDist_sq_le_hellingerSq_mul_four_sub (μ := μ) (ν := ν)
    rw [hellingerSq_eq_two_mul_sqHellingerDist] at h4
    nlinarith
  have hup : tvDist μ ν / 2 ≤
      Real.sqrt (sqHellingerDist μ ν) * Real.sqrt (2 - sqHellingerDist μ ν) := by
    rw [← Real.sqrt_mul (sqHellingerDist_nonneg μ ν)]
    have hnn : 0 ≤ tvDist μ ν / 2 := by linarith [tvDist_nonneg (μ := μ) (ν := ν)]
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hup_sq
  exact ⟨hlow, hup⟩

/-- Le Cam's two-sided total-variation / Hellinger sandwich in the unnormalized convention
(`hellingerSq` in `[0, 2]`, `tvDist` in `[0, 2]`):
$H_2^2(\mu, \nu) \le \mathrm{tvDist}(\mu, \nu)
\le \sqrt{H_2^2(\mu, \nu)}\,\sqrt{4 - H_2^2(\mu, \nu)}$. -/
theorem leCam_tv_hellingerSq_sandwich {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSq μ ν ≤ tvDist μ ν ∧
      tvDist μ ν ≤ Real.sqrt (hellingerSq μ ν) * Real.sqrt (4 - hellingerSq μ ν) := by
  refine ⟨hellingerSq_le_tvDist μ ν, ?_⟩
  rw [← Real.sqrt_mul (hellingerSq_nonneg μ ν), ← Real.sqrt_sq (tvDist_nonneg (μ := μ) (ν := ν))]
  exact Real.sqrt_le_sqrt (tvDist_sq_le_hellingerSq_mul_four_sub μ ν)

/-- Le Cam's two-sided sandwich expressed via `(ehellingerSq μ ν).toReal`. -/
theorem leCam_tv_ehellingerSq_sandwich {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (ehellingerSq μ ν).toReal ≤ tvDist μ ν / 2 ∧
      tvDist μ ν / 2 ≤
        Real.sqrt (ehellingerSq μ ν).toReal * Real.sqrt (2 - (ehellingerSq μ ν).toReal) := by
  simpa only [← sqHellingerDist_eq_toReal_ehellingerSq] using leCam_tv_hellinger_sandwich μ ν

/-! ### Pinsker, Bretagnolle--Huber, and Vajda Lower Bounds -/

/-- Pinsker's inequality in half-TV convention:
$\frac{1}{2}\mathrm{tvDist}(\mu, \nu) \le \sqrt{D_{\mathrm{KL}}(\mu \Vert \nu) / 2}$. -/
theorem pinsker_tv_le_of_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have hle : (etvDist μ ν ^ 2).toReal ≤ (2 * klDiv μ ν).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin)
      TauCeti.etvDist_sq_le_two_mul_klDiv
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ofReal_tvDist,
    ENNReal.toReal_ofReal tvDist_nonneg] at hle
  have hsq : (tvDist μ ν / 2) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by nlinarith
  have hnn : 0 ≤ tvDist μ ν / 2 := by linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- Bretagnolle--Huber inequality in half-TV convention:
$\frac{1}{2}\mathrm{tvDist}(\mu, \nu) \le \sqrt{1 - \exp(-D_{\mathrm{KL}}(\mu \Vert \nu))}$. -/
theorem bretagnolleHuber_tv_le_of_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ Real.sqrt (1 - Real.exp (-(klDiv μ ν).toReal)) := by
  have h4 := tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv (μ := μ) (ν := ν) hfin
  have hsq : (tvDist μ ν / 2) ^ 2 ≤ 1 - Real.exp (-(klDiv μ ν).toReal) := by nlinarith
  have hnn : 0 ≤ tvDist μ ν / 2 := by linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- Combined Pinsker and Bretagnolle--Huber upper bound on half-TV. -/
theorem tvDist_le_min_pinsker_bretagnolleHuber {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤
      min (Real.sqrt ((klDiv μ ν).toReal / 2))
        (Real.sqrt (1 - Real.exp (-(klDiv μ ν).toReal))) :=
  le_min (pinsker_tv_le_of_klDiv hfin) (bretagnolleHuber_tv_le_of_klDiv hfin)

/-- Bridge relating `ProbabilityTheory.probTvDist` and `tvDist / 2`. -/
theorem probTvDist_eq_half_tvDist {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    probTvDist μ ν = tvDist μ ν / 2 := by
  rw [probTvDist_def]
  ring

/-- Exact Vajda lower bound on `klDiv` expressed in terms of `tvDist μ ν / 2`. -/
theorem vajdaLowerBound_half_tvDist_le_klDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    vajdaLowerBound (tvDist μ ν / 2) ≤ klDiv μ ν := by
  rw [← probTvDist_eq_half_tvDist]
  exact vajdaLowerBound_le_klDiv μ ν

private noncomputable def vajdaExplicitFun (v : ℝ) : ℝ :=
  Real.log ((1 + v) / (1 - v)) - 2 * v / (1 + v)

private lemma hasDerivAt_vajdaExplicitFun {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    HasDerivAt vajdaExplicitFun (4 * v / ((1 - v) * (1 + v) ^ 2)) v := by
  have h1p : 0 < 1 + v := by linarith
  have h1m : 0 < 1 - v := by linarith
  have h1p_ne : 1 + v ≠ 0 := ne_of_gt h1p
  have h1m_ne : 1 - v ≠ 0 := ne_of_gt h1m
  have hd_ratio : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x))
      (2 / (1 - v) ^ 2) v := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := (hasDerivAt_id' v).const_add 1
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := by
      simpa using (hasDerivAt_id' v).const_sub (1 : ℝ)
    have hq := hnum.fun_div hden h1m_ne
    convert hq using 1
    field_simp [h1m_ne]
    ring
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x)))
      (2 / ((1 - v) * (1 + v))) v := by
    have hpos : (1 + v) / (1 - v) ≠ 0 := div_ne_zero h1p_ne h1m_ne
    have hl := hd_ratio.log hpos
    convert hl using 1
    field_simp [h1p_ne, h1m_ne]
  have hd_rat : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x))
      (2 / (1 + v) ^ 2) v := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 v := by
      simpa using (hasDerivAt_id' v).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := (hasDerivAt_id' v).const_add 1
    have hq := hnum.fun_div hden h1p_ne
    convert hq using 1
    field_simp [h1p_ne]
    ring
  have hsub := hd_log.fun_sub hd_rat
  change HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x)) - 2 * x / (1 + x)) _ v
  convert hsub using 1
  field_simp [h1p_ne, h1m_ne]
  ring

private lemma vajdaExplicitFun_le_fhtParamKL {t : ℝ} (ht : 0 < t) :
    vajdaExplicitFun (fhtParamNormTV t) ≤ fhtParamKL t := by
  let G : ℝ → ℝ := fun s ↦ fhtParamKL s - vajdaExplicitFun (fhtParamNormTV s)
  have hG_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ deriv G s ∧ DifferentiableAt ℝ G s := by
    intro s hs
    have hs0 : 0 < s := hs
    have hs_ne : s ≠ 0 := ne_of_gt hs0
    have hv_mem := fhtParamNormTV_mem_Ioo hs0
    have hv_deriv := hasDerivAt_fhtParamNormTV hs_ne
    have hkl_deriv := hasDerivAt_fhtParamKL hs_ne
    have hve_deriv := hasDerivAt_vajdaExplicitFun (le_of_lt hv_mem.1) hv_mem.2
    let D : ℝ := (Real.sinh s ^ 3 - 3 * s ^ 2 * Real.sinh s + 2 * s ^ 3 * Real.cosh s) /
      (s ^ 2 * Real.sinh s ^ 3)
    have hcomp : HasDerivAt (fun x ↦ vajdaExplicitFun (fhtParamNormTV x))
        ((4 * fhtParamNormTV s / ((1 - fhtParamNormTV s) * (1 + fhtParamNormTV s) ^ 2)) *
          (2⁻¹ * D)) s := hve_deriv.comp s hv_deriv
    have hGd : HasDerivAt G
        (s * D - (4 * fhtParamNormTV s /
          ((1 - fhtParamNormTV s) * (1 + fhtParamNormTV s) ^ 2)) * (2⁻¹ * D)) s :=
      hkl_deriv.sub hcomp
    have hD_nonneg : 0 ≤ 2⁻¹ * D := by
      have hmono : MonotoneOn fhtParamNormTV (Set.Ioi 0) :=
        strictMonoOn_fhtParamNormTV_Ioi.monotoneOn
      have hderiv_nn : 0 ≤ deriv fhtParamNormTV s := by
        have hwithin : 0 ≤ derivWithin fhtParamNormTV (Set.Ioi 0) s :=
          hmono.derivWithin_nonneg
        rwa [derivWithin_of_isOpen isOpen_Ioi hs] at hwithin
      rwa [hv_deriv.deriv] at hderiv_nn
    have hslope : 4 * fhtParamNormTV s /
        ((1 - fhtParamNormTV s) * (1 + fhtParamNormTV s) ^ 2) ≤ 2 * s := by
      set v := fhtParamNormTV s
      have hv0 : 0 < v := hv_mem.1
      have hv1 : v < 1 := hv_mem.2
      have hden_pos : 0 < (1 - v) * (1 + v) ^ 2 := by positivity
      rw [div_le_iff₀ hden_pos]
      by_cases hs1 : s ≤ 1
      · have hlt : fhtParamTV s < s := fhtParamTV_lt_self hs0
        have hv_lt : v < s / 2 := by
          have hdef : v = 2⁻¹ * fhtParamTV s := fhtParamNormTV_def s
          linarith
        have hv_half : v < 1 / 2 := by linarith
        have hpoly : 1 ≤ (1 - v) * (1 + v) ^ 2 := by
          have : (1 - v) * (1 + v) ^ 2 - 1 = v * (1 - v - v ^ 2) := by ring
          nlinarith [sq_nonneg v, hv_half]
        nlinarith
      · push Not at hs1
        have hle := fhtParamTV_le_two_sub_inv (le_of_lt hs1)
        have hv_le : v ≤ 1 - (2 * s)⁻¹ := by
          have hdef : v = 2⁻¹ * fhtParamTV s := fhtParamNormTV_def s
          rw [hdef]
          have : 2⁻¹ * (2 - s⁻¹) = 1 - (2 * s)⁻¹ := by
            field_simp [hs_ne]
          linarith
        have h1m : 1 ≤ 2 * s * (1 - v) := by
          have h2s_pos : 0 < 2 * s := by linarith
          have : (2 * s)⁻¹ ≤ 1 - v := by linarith
          calc (1 : ℝ) = (2 * s) * (2 * s)⁻¹ := (mul_inv_cancel₀ (ne_of_gt h2s_pos)).symm
            _ ≤ (2 * s) * (1 - v) := mul_le_mul_of_nonneg_left this (le_of_lt h2s_pos)
        have h4v : 4 * v ≤ (1 + v) ^ 2 := by nlinarith [sq_nonneg (1 - v)]
        calc 4 * v ≤ (1 + v) ^ 2 := h4v
          _ = 1 * (1 + v) ^ 2 := (one_mul _).symm
          _ ≤ (2 * s * (1 - v)) * (1 + v) ^ 2 :=
            mul_le_mul_of_nonneg_right h1m (sq_nonneg _)
          _ = 2 * s * ((1 - v) * (1 + v) ^ 2) := by ring
    refine ⟨?_, hGd.differentiableAt⟩
    rw [hGd.deriv]
    have hfac : s * D -
        (4 * fhtParamNormTV s /
          ((1 - fhtParamNormTV s) * (1 + fhtParamNormTV s) ^ 2)) * (2⁻¹ * D) =
        (2 * s - 4 * fhtParamNormTV s /
          ((1 - fhtParamNormTV s) * (1 + fhtParamNormTV s) ^ 2)) * (2⁻¹ * D) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hslope) hD_nonneg
  have hG_mono : MonotoneOn G (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs ↦ (hG_deriv s hs).2.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).2.differentiableWithinAt)
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).1)
  have hG_tendsto : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hve_cont : ContinuousAt vajdaExplicitFun 0 := by
      have hd := hasDerivAt_vajdaExplicitFun (le_refl 0) (by norm_num)
      exact hd.continuousAt
    have hve0 : vajdaExplicitFun 0 = 0 := by simp [vajdaExplicitFun]
    have hcomp : Tendsto (fun s ↦ vajdaExplicitFun (fhtParamNormTV s)) (𝓝[>] 0) (𝓝 0) := by
      have ht := hve_cont.tendsto.comp tendsto_fhtParamNormTV_nhdsWithin_zero
      rwa [hve0] at ht
    simpa [G] using tendsto_fhtParamKL_nhdsWithin_zero.sub hcomp
  have hG_nonneg : 0 ≤ G t := by
    have hle_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), G s ≤ G t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact hG_mono hs.1 ht (le_of_lt hs.2)
    exact le_of_tendsto hG_tendsto hle_ev
  exact sub_nonneg.mp hG_nonneg

/-- Vajda's (1970) explicit closed-form lower bound on `klDiv` in half-TV convention
(`v = tvDist μ ν / 2 < 1`):
$\log\frac{1 + v}{1 - v} - \frac{2v}{1 + v} \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem vajda_explicit_half_tv_le_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htv : tvDist μ ν / 2 < 1) :
    ENNReal.ofReal
        (Real.log ((1 + tvDist μ ν / 2) / (1 - tvDist μ ν / 2)) -
          2 * (tvDist μ ν / 2) / (1 + tvDist μ ν / 2)) ≤
      klDiv μ ν := by
  set v := tvDist μ ν / 2
  have hv0 : 0 ≤ v := div_nonneg (tvDist_nonneg (μ := μ) (ν := ν)) (by norm_num)
  have hvajda : ENNReal.ofReal (vajdaExplicitFun v) ≤ vajdaLowerBound v := by
    rcases eq_or_lt_of_le hv0 with h0 | hpos
    · simp [← h0, vajdaExplicitFun]
    · obtain ⟨t, ⟨ht, hvt⟩, _⟩ := existsUnique_fhtParamNormTV_eq hpos htv
      rw [← hvt, vajdaLowerBound_fhtParamNormTV ht]
      exact ENNReal.ofReal_le_ofReal (vajdaExplicitFun_le_fhtParamKL ht)
  exact hvajda.trans (vajdaLowerBound_half_tvDist_le_klDiv μ ν)

/-- Vajda's (1970) explicit closed-form lower bound on `klDiv` in L1 total-variation convention
(`V = tvDist μ ν < 2`):
$\log\frac{2 + V}{2 - V} - \frac{2V}{2 + V} \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem vajda_explicit_tv_le_klDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htv : tvDist μ ν < 2) :
    ENNReal.ofReal
        (Real.log ((2 + tvDist μ ν) / (2 - tvDist μ ν)) -
          2 * tvDist μ ν / (2 + tvDist μ ν)) ≤
      klDiv μ ν := by
  have hhalf : tvDist μ ν / 2 < 1 := by linarith
  have h := vajda_explicit_half_tv_le_klDiv (μ := μ) (ν := ν) hhalf
  have h2p : 2 + tvDist μ ν ≠ 0 := by linarith [tvDist_nonneg (μ := μ) (ν := ν)]
  have h2m : 2 - tvDist μ ν ≠ 0 := by linarith
  have heq : Real.log ((2 + tvDist μ ν) / (2 - tvDist μ ν)) -
      2 * tvDist μ ν / (2 + tvDist μ ν) =
      Real.log ((1 + tvDist μ ν / 2) / (1 - tvDist μ ν / 2)) -
        2 * (tvDist μ ν / 2) / (1 + tvDist μ ν / 2) := by
    congr 1
    · congr 1
      field_simp [h2m]
    · field_simp [h2p]
  rwa [heq]

/-! ### Unified Hellinger--Rényi--KL--Chi-Squared Comparison Hierarchy -/

/-- Upper bound `klDiv μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal))` for
probability measures with finite $\chi^2$-divergence. -/
theorem klDiv_le_log_one_add_chiSqDiv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal)) :=
  klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ

/-- Half-normalized Hellinger lower bound on KL divergence:
$2 H_{1/2}^2(\mu, \nu) \le D_{\mathrm{KL}}(\mu \Vert \nu)$. -/
theorem two_mul_sqHellingerDist_le_klDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (2 * sqHellingerDist μ ν) ≤ klDiv μ ν := by
  rw [← hellingerSq_eq_two_mul_sqHellingerDist]
  exact ofReal_hellingerSq_le_klDiv (μ := μ) (ν := ν)

/-- Half-normalized Hellinger lower bound on order-$\frac{1}{2}$ Rényi divergence:
$2 \widetilde{H}_{1/2}^2(\mu, \nu) \le D_{1/2}(\mu \Vert \nu)$. -/
theorem two_mul_ehellingerSq_le_renyiDiv_half {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * ehellingerSq μ ν ≤ renyiDiv (1 / 2) μ ν := by
  by_cases hlt : sqHellingerDist μ ν < 1
  · rw [two_mul_ehellingerSq_eq_ofReal_hellingerSq, hellingerSq_eq_two_mul_sqHellingerDist,
      renyiDiv_half_eq_neg_two_log_one_sub_sqHellingerDist hlt]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < 1 - sqHellingerDist μ ν := by linarith
    have hlog := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h1 : sqHellingerDist μ ν = 1 := le_antisymm (sqHellingerDist_le_one μ ν) (not_lt.mp hlt)
    have haff : ehellingerAffinity μ ν = 0 := by
      rw [ehellingerAffinity_eq_one_sub_ehellingerSq, ← ofReal_sqHellingerDist_eq_ehellingerSq,
        h1, ENNReal.ofReal_one, tsub_self]
    rw [renyiDiv_half, haff, ENNReal.log_zero]
    simp

/-- Complete extended-nonnegative comparison chain linking Hellinger, Rényi-$\frac{1}{2}$,
Kullback--Leibler, Rényi-$2$, and Pearson $\chi^2$ divergences:
$2\widetilde{H}_{1/2}^2 \le D_{1/2} \le D_{\mathrm{KL}} \le D_2 \le \chi^2$. -/
theorem hellinger_renyi_kl_chiSq_hierarchy {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * ehellingerSq μ ν ≤ renyiDiv (1 / 2) μ ν ∧
      renyiDiv (1 / 2) μ ν ≤ klDiv μ ν ∧
      klDiv μ ν ≤ renyiDiv 2 μ ν ∧
      renyiDiv 2 μ ν ≤ chiSqDiv μ ν := by
  have hmono_half_one : renyiDiv (1 / 2) μ ν ≤ klDiv μ ν := by
    rw [← renyiDiv_one μ ν]
    exact renyiDiv_le_renyiDiv (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1)
  have hmono_one_two : klDiv μ ν ≤ renyiDiv 2 μ ν := by
    rw [← renyiDiv_one μ ν]
    exact renyiDiv_le_renyiDiv (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have htwo_le_chi : renyiDiv 2 μ ν ≤ chiSqDiv μ ν := by
    by_cases hχ : chiSqDiv μ ν = ∞
    · rw [hχ]; exact le_top
    · have hpos : 0 < 1 + (chiSqDiv μ ν).toReal := by positivity
      calc
        renyiDiv 2 μ ν = ENNReal.ofReal (Real.log (1 + (chiSqDiv μ ν).toReal)) :=
          renyiDiv_two_eq_log_one_add_chiSqDiv hχ
        _ ≤ ENNReal.ofReal (chiSqDiv μ ν).toReal :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_sub_one_of_pos hpos])
        _ = chiSqDiv μ ν := ENNReal.ofReal_toReal hχ
  exact ⟨two_mul_ehellingerSq_le_renyiDiv_half μ ν, hmono_half_one, hmono_one_two, htwo_le_chi⟩

/-- Real-valued comparison chain for finite $\chi^2$-divergence in half-normalized Hellinger
convention: $2 H_{1/2}^2 \le D_{\mathrm{KL}} \le \log(1 + \chi^2) \le \chi^2$. -/
theorem hellinger_kl_log_chiSq_real_chain {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    2 * sqHellingerDist μ ν ≤ (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal ≤ Real.log (1 + (chiSqDiv μ ν).toReal) ∧
      Real.log (1 + (chiSqDiv μ ν).toReal) ≤ (chiSqDiv μ ν).toReal := by
  have hpos : 0 < 1 + (chiSqDiv μ ν).toReal := by positivity
  have hge1 : 1 ≤ 1 + (chiSqDiv μ ν).toReal := by
    linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
  have hkl_fin : klDiv μ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_log_one_add_chiSqDiv hχ)
  have h1 : 2 * sqHellingerDist μ ν ≤ (klDiv μ ν).toReal := by
    have hle := ENNReal.toReal_mono hkl_fin (two_mul_sqHellingerDist_le_klDiv μ ν)
    rwa [ENNReal.toReal_ofReal (by linarith [sqHellingerDist_nonneg μ ν])] at hle
  have h2 : (klDiv μ ν).toReal ≤ Real.log (1 + (chiSqDiv μ ν).toReal) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_le_log_one_add_chiSqDiv hχ)
    rwa [ENNReal.toReal_ofReal (Real.log_nonneg hge1)] at hle
  have h3 : Real.log (1 + (chiSqDiv μ ν).toReal) ≤ (chiSqDiv μ ν).toReal := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  exact ⟨h1, h2, h3⟩

/-- Real-valued comparison chain for finite $\chi^2$-divergence in unnormalized `hellingerSq`
convention: $H_2^2 \le D_{\mathrm{KL}} \le \log(1 + \chi^2) \le \chi^2$. -/
theorem hellingerSq_kl_log_chiSq_real_chain {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    hellingerSq μ ν ≤ (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal ≤ Real.log (1 + (chiSqDiv μ ν).toReal) ∧
      Real.log (1 + (chiSqDiv μ ν).toReal) ≤ (chiSqDiv μ ν).toReal := by
  simpa only [← hellingerSq_eq_two_mul_sqHellingerDist] using
    hellinger_kl_log_chiSq_real_chain hχ

/-! ### Lin's and Topsøe's Jensen--Shannon Bounds via TV, Hellinger, and Jeffreys -/

/-- Lin's (1991) upper bound on Jensen--Shannon divergence in terms of half-TV:
$\mathrm{JS}(\mu, \nu) \le (\log 2) \cdot \frac{1}{2} V_\infty(\mu, \nu)$. -/
theorem jensenShannonDiv_le_log_two_mul_tv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤ ENNReal.ofReal (Real.log 2) * (etvDist μ ν / 2) := by
  have h := jensenShannonDiv_le_mul_etvDist (μ := μ) (ν := ν)
  have heq : ENNReal.ofReal (Real.log 2 / 2) * etvDist μ ν =
      ENNReal.ofReal (Real.log 2) * (etvDist μ ν / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  rwa [heq] at h

/-- Real-valued Lin upper bound:
$(\mathrm{jensenShannonDiv}\ \mu\ \nu).\mathrm{toReal}
\le (\log 2) \cdot (\mathrm{tvDist}\ \mu\ \nu / 2)$. -/
theorem toReal_jensenShannonDiv_le_log_two_mul_half_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (jensenShannonDiv μ ν).toReal ≤ Real.log 2 * (tvDist μ ν / 2) := by
  have hne : ENNReal.ofReal (Real.log 2) * (etvDist μ ν / 2) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num))
  have h := ENNReal.toReal_mono hne (jensenShannonDiv_le_log_two_mul_tv μ ν)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ← ofReal_tvDist,
    ENNReal.toReal_ofReal tvDist_nonneg] at h
  exact h

/-- Quadratic half-TV lower bound on Jensen--Shannon divergence:
$\frac{1}{2}(\mathrm{tvDist}(\mu, \nu) / 2)^2 \le \mathrm{JS}(\mu, \nu)$. -/
theorem half_sq_half_tvDist_le_jensenShannonDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal ((1 / 2) * (tvDist μ ν / 2) ^ 2) ≤ jensenShannonDiv μ ν := by
  have h8 := etvDist_sq_le_eight_mul_jensenShannonDiv (μ := μ) (ν := ν)
  have hfin := jensenShannonDiv_ne_top (μ := μ) (ν := ν)
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) h8
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ofReal_tvDist,
    ENNReal.toReal_ofReal tvDist_nonneg] at hle
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

private lemma hasDerivAt_log_two_mul_sq_div {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (2 * t ^ 2 / (t ^ 2 + 1)))
      (2 / (x * (x ^ 2 + 1))) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hd_ne : x ^ 2 + 1 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
    have h := hsq.const_mul (2 : ℝ)
    convert h using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := hsq.add_const 1
  have hq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 / (t ^ 2 + 1))
      (4 * x / (x ^ 2 + 1) ^ 2) x := by
    have h := hnum.fun_div hden hd_ne
    convert h using 1
    field_simp [hd_ne]
    ring
  have hne : 2 * x ^ 2 / (x ^ 2 + 1) ≠ 0 := div_ne_zero (by positivity) hd_ne
  have hl := hq.log hne
  convert hl using 1
  field_simp [hx_ne, hd_ne]
  ring

private lemma hasDerivAt_sub_one_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (x - 1)) x := by
  have h := ((hasDerivAt_id' x).sub_const 1).pow 2
  convert h using 1
  ring

private lemma hasDerivAt_jsKernel_sq {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)) +
      Real.log (2 / (x ^ 2 + 1))) (2 * u * Real.log (2 * u ^ 2 / (u ^ 2 + 1))) u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hd_ne : u ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := h1.add_const 1
  have h4 := hasDerivAt_log_two_mul_sq_div hu
  have h5 : HasDerivAt (fun x : ℝ ↦ 2 / (x ^ 2 + 1))
      (-(4 * u) / (u ^ 2 + 1) ^ 2) u := by
    have h := (hasDerivAt_const u (2 : ℝ)).fun_div h2 hd_ne
    convert h using 1
    field_simp [hd_ne]
    ring
  have h6 : HasDerivAt (fun x : ℝ ↦ Real.log (2 / (x ^ 2 + 1)))
      (-(2 * u) / (u ^ 2 + 1)) u := by
    have hne : 2 / (u ^ 2 + 1) ≠ 0 := div_ne_zero (by norm_num) hd_ne
    have hl := h5.log hne
    convert hl using 1
    field_simp [hd_ne]
    ring
  have hsum := (h1.fun_mul h4).fun_add h6
  convert hsum using 1
  field_simp [hu_ne, hd_ne]
  ring

private lemma jsKernel_sq_le_sq_sub_one {u : ℝ} (hu : 0 < u) :
    jsKernel (u ^ 2) 1 ≤ (u - 1) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 -
    (x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)) + Real.log (2 / (x ^ 2 + 1)))
  let φ : ℝ → ℝ := fun x ↦ 1 - x⁻¹ - Real.log (2 * x ^ 2 / (x ^ 2 + 1))
  have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt φ ((x - 1) ^ 2 / (x ^ 2 * (x ^ 2 + 1))) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hd_ne : x ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t⁻¹) (x ^ 2)⁻¹ x := by
      have hi := (hasDerivAt_inv hx_ne).const_sub (1 : ℝ)
      convert hi using 1
      ring
    have hsub := h1.fun_sub (hasDerivAt_log_two_mul_sq_div hx)
    convert hsub using 1
    field_simp [hx_ne, hd_ne]
    ring
  have hφ_mono : MonotoneOn φ (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hφ_deriv x (interior_subset hx)).deriv]
        have hx0 : 0 < x := interior_subset hx
        positivity)
  have hφ1 : φ 1 = 0 := by norm_num [φ]
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (2 * x * φ x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hsub := (hasDerivAt_sub_one_sq x).fun_sub (hasDerivAt_jsKernel_sq hx)
    convert hsub using 1
    simp only [φ]
    field_simp [hx_ne]
  have hF1 : F 1 = 0 := by norm_num [F]
  have hF_nonneg : 0 ≤ F u := by
    by_cases hu1 : u ≤ 1
    · have hanti : AntitoneOn F (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun x hx ↦ (hF_deriv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hF_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
            rw [(hF_deriv x hx'.1).deriv]
            have hφle : φ x ≤ 0 := hφ1 ▸ hφ_mono hx'.1 (by norm_num) hx'.2
            nlinarith [hx'.1])
      have := hanti ⟨hu, hu1⟩ ⟨by norm_num, le_refl 1⟩ hu1
      linarith
    · push Not at hu1
      have hmono : MonotoneOn F (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun x hx ↦ (hF_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
          (fun x hx ↦
            (hF_deriv x (lt_of_lt_of_le zero_lt_one (interior_subset hx)))
              |>.differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' : (1 : ℝ) ≤ x := interior_subset hx
            have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx'
            rw [(hF_deriv x hx0).deriv]
            have hφge : 0 ≤ φ x := hφ1 ▸ hφ_mono (by norm_num) hx0 hx'
            nlinarith)
      have := hmono (le_refl 1) (le_of_lt hu1) (le_of_lt hu1)
      linarith
  rw [jsKernel_def]
  linarith

private lemma tendsto_jsKernel_sq_sub_log_two_nhdsGT_zero :
    Tendsto
      (fun x : ℝ ↦ x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)) +
        Real.log (2 / (x ^ 2 + 1)) - Real.log 2 * (x - 1) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have ht1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have hrewrite : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)) =
          x ^ 2 * Real.log (x ^ 2) + x ^ 2 * Real.log (2 / (x ^ 2 + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
      rw [show 2 * x ^ 2 / (x ^ 2 + 1) = x ^ 2 * (2 / (x ^ 2 + 1)) by ring,
        Real.log_mul (ne_of_gt hx2) (by positivity)]
      ring
    have hpart1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2)) :=
        Real.continuous_mul_log.comp (continuous_pow 2)
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hpart2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (2 / (x ^ 2 + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ 2 * Real.log (2 / (x ^ 2 + 1))) 0 := by
        refine ContinuousAt.mul (by fun_prop) ?_
        exact (Real.continuousAt_log (by norm_num)).comp
          (continuousAt_const.div (by fun_prop) (by norm_num))
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hsum : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2) +
        x ^ 2 * Real.log (2 / (x ^ 2 + 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpart1.add hpart2
    exact hsum.congr' (by filter_upwards [hrewrite] with x hx; exact hx.symm)
  have ht2 : Tendsto (fun x : ℝ ↦ Real.log (2 / (x ^ 2 + 1))) (𝓝[>] 0)
      (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (2 / (x ^ 2 + 1))) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.div (by fun_prop) (by norm_num))
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  have ht3 : Tendsto (fun x : ℝ ↦ Real.log 2 * (x - 1) ^ 2) (𝓝[>] 0)
      (𝓝 (Real.log 2)) := by
    have hc : Continuous (fun x : ℝ ↦ Real.log 2 * (x - 1) ^ 2) := by fun_prop
    have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  simpa using (ht1.add ht2).sub ht3

private lemma log_two_mul_sq_sub_one_le_jsKernel_sq_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log 2 * (u - 1) ^ 2 ≤ jsKernel (u ^ 2) 1 := by
  let G : ℝ → ℝ := fun x ↦ x ^ 2 * Real.log (2 * x ^ 2 / (x ^ 2 + 1)) +
    Real.log (2 / (x ^ 2 + 1)) - Real.log 2 * (x - 1) ^ 2
  let ψ : ℝ → ℝ := fun x ↦ Real.log (2 * x ^ 2 / (x ^ 2 + 1)) - Real.log 2 * (1 - x⁻¹)
  let q : ℝ → ℝ := fun x ↦ 2 * x - Real.log 2 * (x ^ 2 + 1)
  -- Step 1: Locate the unique root `r ∈ (0, 1)` of the numerator `q` of `ψ'`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
  have hq_mono : StrictMonoOn q (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) (fun x hx ↦ ?_)
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by
      rwa [interior_Icc] at hx
    have hd : HasDerivAt q (2 - 2 * Real.log 2 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (t ^ 2 + 1)) (2 * Real.log 2 * x) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const 1
        have hm := hsq.const_mul (Real.log 2)
        convert hm using 1
        ring
      exact h1.fun_sub h2
    rw [hd.deriv]
    nlinarith [hx'.1, hx'.2]
  have hq0 : q 0 < 0 := by simp [q]; linarith
  have hq1 : 0 < q 1 := by simp [q]; linarith
  obtain ⟨r, hr_mem, hqr⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (by fun_prop : ContinuousOn q (Set.Icc 0 1))
      ⟨le_of_lt hq0, le_of_lt hq1⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr_mem.1 (by intro h; rw [← h] at hqr; linarith)
  have hr1 : r < 1 := lt_of_le_of_ne hr_mem.2 (by intro h; rw [h] at hqr; linarith)
  -- Step 2: Establish monotonicity of `ψ` on `(0, r]` and `[r, 1]` via `ψ' = q / (x²(x² + 1))`.
  have hψ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ψ (q x / (x ^ 2 * (x ^ 2 + 1))) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hd_ne : x ^ 2 + 1 ≠ 0 := by positivity
    have hinv : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (1 - t⁻¹))
        (Real.log 2 / x ^ 2) x := by
      have hi := ((hasDerivAt_inv hx_ne).const_sub (1 : ℝ)).const_mul (Real.log 2)
      convert hi using 1
      field_simp [hx_ne]
    have hsub := (hasDerivAt_log_two_mul_sq_div hx).fun_sub hinv
    convert hsub using 1
    simp only [q]
    field_simp [hx_ne, hd_ne]
  have hψ_anti : AntitoneOn ψ (Set.Ioc 0 r) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 r)
      (fun x hx ↦ (hψ_deriv x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hψ_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' : x ∈ Set.Ioc (0 : ℝ) r := interior_subset hx
        rw [(hψ_deriv x hx'.1).deriv]
        have hqx : q x ≤ 0 := hqr ▸ hq_mono.monotoneOn ⟨le_of_lt hx'.1, le_trans hx'.2 hr_mem.2⟩
          hr_mem hx'.2
        exact div_nonpos_of_nonpos_of_nonneg hqx (by positivity))
  have hψ_mono : MonotoneOn ψ (Set.Icc r 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc r 1)
      (fun x hx ↦ (hψ_deriv x (lt_of_lt_of_le hr0 hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hψ_deriv x (lt_of_lt_of_le hr0 (interior_subset hx).1))
          |>.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' : x ∈ Set.Icc r 1 := interior_subset hx
        rw [(hψ_deriv x (lt_of_lt_of_le hr0 hx'.1)).deriv]
        have hqx : 0 ≤ q x :=
          hqr ▸ hq_mono.monotoneOn hr_mem ⟨le_trans hr_mem.1 hx'.1, hx'.2⟩ hx'.1
        exact div_nonneg hqx (by positivity))
  have hψ1 : ψ 1 = 0 := by norm_num [ψ]
  -- Step 3: Deduce `0 ≤ G u` from `G' = 2x·ψ(x)`, `G 1 = 0`, and `lim_{x → 0⁺} G x = 0`.
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (2 * x * ψ x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (t - 1) ^ 2)
        (2 * Real.log 2 * (x - 1)) x := by
      have hm := (hasDerivAt_sub_one_sq x).const_mul (Real.log 2)
      convert hm using 1
      ring
    have hsub := (hasDerivAt_jsKernel_sq hx).fun_sub hsq
    convert hsub using 1
    simp only [ψ]
    field_simp [hx_ne]
  have hG1 : G 1 = 0 := by norm_num [G]
  have hG_anti_r1 : AntitoneOn G (Set.Icc r 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc r 1)
      (fun x hx ↦ (hG_deriv x (lt_of_lt_of_le hr0 hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦
        (hG_deriv x (lt_of_lt_of_le hr0 (interior_subset hx).1))
          |>.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' : x ∈ Set.Icc r 1 := interior_subset hx
        rw [(hG_deriv x (lt_of_lt_of_le hr0 hx'.1)).deriv]
        have hψle : ψ x ≤ 0 := hψ1 ▸ hψ_mono hx' ⟨hr_mem.2, le_refl 1⟩ hx'.2
        nlinarith [lt_of_lt_of_le hr0 hx'.1])
  have hGr : 0 ≤ G r := by
    have := hG_anti_r1 ⟨le_refl r, hr_mem.2⟩ ⟨hr_mem.2, le_refl 1⟩ hr_mem.2
    linarith
  have hG_nonneg : 0 ≤ G u := by
    by_cases hur : r ≤ u
    · have := hG_anti_r1 ⟨hur, hu1⟩ ⟨hr_mem.2, le_refl 1⟩ hu1
      linarith
    · push Not at hur
      by_cases hψu : ψ u ≤ 0
      · have hanti_ur : AntitoneOn G (Set.Icc u r) :=
          antitoneOn_of_deriv_nonpos (convex_Icc u r)
            (fun x hx ↦ (hG_deriv x (lt_of_lt_of_le hu0 hx.1)).continuousAt.continuousWithinAt)
            (fun x hx ↦
              (hG_deriv x (lt_of_lt_of_le hu0 (interior_subset hx).1))
                |>.differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              have hx' : x ∈ Set.Icc u r := interior_subset hx
              rw [(hG_deriv x (lt_of_lt_of_le hu0 hx'.1)).deriv]
              have hψle : ψ x ≤ 0 := le_trans
                (hψ_anti ⟨hu0, le_of_lt hur⟩ ⟨lt_of_lt_of_le hu0 hx'.1, hx'.2⟩ hx'.1) hψu
              nlinarith [lt_of_lt_of_le hu0 hx'.1])
        exact le_trans hGr (hanti_ur ⟨le_refl u, le_of_lt hur⟩ ⟨le_of_lt hur, le_refl r⟩
          (le_of_lt hur))
      · push Not at hψu
        have hmono_0u : MonotoneOn G (Set.Ioc 0 u) :=
          monotoneOn_of_deriv_nonneg (convex_Ioc 0 u)
            (fun x hx ↦ (hG_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦
              (hG_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
            (fun x hx ↦ by
              have hx' : x ∈ Set.Ioc (0 : ℝ) u := interior_subset hx
              rw [(hG_deriv x hx'.1).deriv]
              have hψge : 0 ≤ ψ x := le_trans (le_of_lt hψu)
                (hψ_anti ⟨hx'.1, le_trans hx'.2 (le_of_lt hur)⟩ ⟨hu0, le_of_lt hur⟩ hx'.2)
              nlinarith [hx'.1])
        have hle_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), G x ≤ G u := by
          filter_upwards [Ioo_mem_nhdsGT hu0] with x hx
          exact hmono_0u ⟨hx.1, le_of_lt hx.2⟩ ⟨hu0, le_refl u⟩ (le_of_lt hx.2)
        exact le_of_tendsto tendsto_jsKernel_sq_sub_log_two_nhdsGT_zero hle_ev
  rw [jsKernel_def]
  linarith

private lemma jsKernel_pointwise_hellinger_sandwich {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log 2 * (√a - √b) ^ 2 ≤ jsKernel a b ∧ jsKernel a b ≤ (√a - √b) ^ 2 := by
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [jsKernel_self]
    · have hjs : jsKernel 0 b = b * Real.log 2 := by
        rw [jsKernel_def]
        have hbn : b ≠ 0 := ne_of_gt hb_pos
        simp [mul_div_cancel_right₀ (2 : ℝ) hbn]
      have hsq : (√(0 : ℝ) - √b) ^ 2 = b := by
        simp [Real.sq_sqrt hb]
      rw [hjs, hsq]
      exact ⟨by linarith, by nlinarith⟩
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hjs : jsKernel a 0 = a * Real.log 2 := by
        rw [jsKernel_comm, jsKernel_def]
        have han : a ≠ 0 := ne_of_gt ha_pos
        simp [mul_div_cancel_right₀ (2 : ℝ) han]
      have hsq : (√a - √(0 : ℝ)) ^ 2 = a := by
        simp [Real.sq_sqrt ha]
      rw [hjs, hsq]
      exact ⟨by linarith, by nlinarith⟩
    · have hpair : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y →
          Real.log 2 * (√x - √y) ^ 2 ≤ jsKernel x y ∧ jsKernel x y ≤ (√x - √y) ^ 2 := by
        intro x y hx hy hxy
        set u := √(x / y)
        have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos hx hy)
        have hu1 : u ≤ 1 := by
          rw [Real.sqrt_le_one, div_le_one hy]
          exact hxy
        have hu2 : u ^ 2 = x / y := Real.sq_sqrt (le_of_lt (div_pos hx hy))
        have hjs : jsKernel x y = y * jsKernel (u ^ 2) 1 := by
          rw [hu2, ← jsKernel_mul y (x / y) 1, mul_div_cancel₀ x (ne_of_gt hy), mul_one]
        have hsq : (√x - √y) ^ 2 = y * (u - 1) ^ 2 := by
          have hsqrt : √x = u * √y := by
            rw [← Real.sqrt_mul (le_of_lt (div_pos hx hy)), div_mul_cancel₀ x (ne_of_gt hy)]
          rw [hsqrt]
          have : (u * √y - √y) ^ 2 = √y ^ 2 * (u - 1) ^ 2 := by ring
          rw [this, Real.sq_sqrt (le_of_lt hy)]
        rw [hjs, hsq]
        have hlo := log_two_mul_sq_sub_one_le_jsKernel_sq_of_le_one hu0 hu1
        have hhi := jsKernel_sq_le_sq_sub_one hu0
        exact ⟨by nlinarith, by nlinarith⟩
      rcases le_total a b with hab | hba
      · exact hpair ha_pos hb_pos hab
      · have h := hpair hb_pos ha_pos hba
        rw [jsKernel_comm] at h
        have hsq : (√b - √a) ^ 2 = (√a - √b) ^ 2 := by ring
        rwa [hsq] at h

/-- Topsøe's (2000) sharp two-sided Jensen--Shannon / Hellinger sandwich:
$(\log 2)\,H_{1/2}^2(\mu, \nu) \le \mathrm{JS}(\mu, \nu) \le H_{1/2}^2(\mu, \nu)$. -/
theorem jensenShannonDiv_hellinger_sandwich {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Real.log 2 * sqHellingerDist μ ν ≤ (jensenShannonDiv μ ν).toReal ∧
      (jensenShannonDiv μ ν).toReal ≤ sqHellingerDist μ ν := by
  have hjs_int : 2 * (jensenShannonDiv μ ν).toReal =
      ∫ x, jsKernel (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) :=
    two_mul_toReal_jensenShannonDiv_eq_integral
      (Measure.le_add_right le_rfl).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous
  have hint_js : Integrable
      (fun x ↦ jsKernel (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal) (μ + ν) :=
    integrable_jsKernel_rnDeriv μ ν (μ + ν)
  have hint_h : Integrable
      (fun x ↦ (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2)
      (μ + ν) :=
    integrable_sqHellingerIntegrand μ ν
  have hlo_int : ∫ x, Real.log 2 *
        (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2 ∂(μ + ν) ≤
      ∫ x, jsKernel (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) :=
    integral_mono (hint_h.const_mul (Real.log 2)) hint_js fun x ↦
      (jsKernel_pointwise_hellinger_sandwich ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1
  have hhi_int : ∫ x, jsKernel (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) ≤
      ∫ x, (√((μ.rnDeriv (μ + ν) x).toReal) - √((ν.rnDeriv (μ + ν) x).toReal)) ^ 2 ∂(μ + ν) :=
    integral_mono hint_js hint_h fun x ↦
      (jsKernel_pointwise_hellinger_sandwich ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
  rw [integral_const_mul, ← hellingerSq_def, hellingerSq_eq_two_mul_sqHellingerDist,
    ← hjs_int] at hlo_int
  rw [← hellingerSq_def, hellingerSq_eq_two_mul_sqHellingerDist, ← hjs_int] at hhi_int
  exact ⟨by linarith, by linarith⟩

/-- Extended-nonnegative lower bound
`ENNReal.ofReal (Real.log 2 * sqHellingerDist μ ν) ≤ jensenShannonDiv μ ν`. -/
theorem log_two_mul_sqHellingerDist_le_jensenShannonDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (Real.log 2 * sqHellingerDist μ ν) ≤ jensenShannonDiv μ ν := by
  rw [← ENNReal.ofReal_toReal (jensenShannonDiv_ne_top (μ := μ) (ν := ν))]
  exact ENNReal.ofReal_le_ofReal (jensenShannonDiv_hellinger_sandwich μ ν).1

/-- Extended-nonnegative upper bound `jensenShannonDiv μ ν ≤ ehellingerSq μ ν`. -/
theorem jensenShannonDiv_le_ehellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤ ehellingerSq μ ν := by
  rw [← ENNReal.ofReal_toReal (jensenShannonDiv_ne_top (μ := μ) (ν := ν)),
    ← ofReal_sqHellingerDist_eq_ehellingerSq]
  exact ENNReal.ofReal_le_ofReal (jensenShannonDiv_hellinger_sandwich μ ν).2

/-- Lin's (1991) upper bound relating Jensen--Shannon and Jeffreys divergences:
$\mathrm{JS}(\mu, \nu) \le \frac{1}{4} J(\mu, \nu) = \frac{1}{4}\bigl(D_{\mathrm{KL}}(\mu \Vert \nu)
+ D_{\mathrm{KL}}(\nu \Vert \mu)\bigr)$. -/
theorem jensenShannonDiv_le_quarter_jeffreysDiv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jensenShannonDiv μ ν ≤ (4⁻¹ : ℝ≥0) * jeffreysDiv μ ν := by
  have hhalf : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by ext; norm_num
  have h1 : klDiv μ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ≤ (2⁻¹ : ℝ≥0) * klDiv μ ν := by
    have h := klDiv_smul_add_smul_right_le (μ := μ) (ν₁ := μ) (ν₂ := ν) hhalf
    simpa [klDiv_self] using h
  have h2 : klDiv ν ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) ≤ (2⁻¹ : ℝ≥0) * klDiv ν μ := by
    have h := klDiv_smul_add_smul_right_le (μ := ν) (ν₁ := μ) (ν₂ := ν) hhalf
    simpa [klDiv_self] using h
  rw [jensenShannonDiv_def, jeffreysDiv_def]
  calc
    (2⁻¹ : ℝ≥0) * klDiv μ ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) +
        (2⁻¹ : ℝ≥0) * klDiv ν ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν)
        ≤ (2⁻¹ : ℝ≥0) * ((2⁻¹ : ℝ≥0) * klDiv μ ν) +
            (2⁻¹ : ℝ≥0) * ((2⁻¹ : ℝ≥0) * klDiv ν μ) := by
          gcongr
    _ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) * (klDiv μ ν + klDiv ν μ) := by
          have hq : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
            norm_cast
            ext
            norm_num
          rw [mul_add, ← mul_assoc, ← mul_assoc, hq]

/-! ### Joint Data-Processing Transfer Under Markov Kernels -/

/-- Data-processing inequality for extended total variation distance under any Markov kernel. -/
theorem etvDist_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    etvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ etvDist μ ν := by
  have hmass : (κ ∘ₘ μ) Set.univ = (κ ∘ₘ ν) Set.univ := by simp
  have h2 : 2 * (etvDist μ ν / 2) = etvDist μ ν :=
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  rw [← h2, etvDist_le_two_mul_iff hmass]
  intro B hB
  let p : X → ℝ := fun x ↦ (μ.rnDeriv (μ + ν) x).toReal
  let q : X → ℝ := fun x ↦ (ν.rnDeriv (μ + ν) x).toReal
  let ξ : Measure X := (μ + ν).withDensity (fun x ↦ ENNReal.ofReal (max 0 (p x - q x)))
  have hμ_le : μ ≤ ν + ξ := by
    rw [Measure.le_iff]
    intro A hA
    have hμA : μ A = ∫⁻ x in A, μ.rnDeriv (μ + ν) x ∂(μ + ν) :=
      (Measure.setLIntegral_rnDeriv (Measure.le_add_right le_rfl).absolutelyContinuous A).symm
    have hνA : ν A = ∫⁻ x in A, ν.rnDeriv (μ + ν) x ∂(μ + ν) :=
      (Measure.setLIntegral_rnDeriv (Measure.le_add_left le_rfl).absolutelyContinuous A).symm
    have hξA : ξ A = ∫⁻ x in A, ENNReal.ofReal (max 0 (p x - q x)) ∂(μ + ν) :=
      withDensity_apply _ hA
    rw [add_apply, hμA, hνA, hξA, ← lintegral_add_left (Measure.measurable_rnDeriv _ _)]
    refine setLIntegral_mono_ae' hA ?_
    filter_upwards [Measure.rnDeriv_lt_top μ (μ + ν),
      Measure.rnDeriv_lt_top ν (μ + ν)] with x hμx hνx _
    have hμfin : μ.rnDeriv (μ + ν) x ≠ ∞ := ne_of_lt hμx
    have hνfin : ν.rnDeriv (μ + ν) x ≠ ∞ := ne_of_lt hνx
    rw [← ENNReal.ofReal_toReal hμfin, ← ENNReal.ofReal_toReal hνfin,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_max_left 0 _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (0 : ℝ) (p x - q x)])
  have hξ_univ : ξ Set.univ = etvDist μ ν / 2 := by
    have hp_int : Integrable p (μ + ν) := Measure.integrable_toReal_rnDeriv
    have hq_int : Integrable q (μ + ν) := Measure.integrable_toReal_rnDeriv
    have hsub_integrable : Integrable (fun x ↦ p x - q x) (μ + ν) := hp_int.sub hq_int
    have hp_mass : ∫ x, p x ∂(μ + ν) = 1 := by
      rw [Measure.integral_toReal_rnDeriv (Measure.le_add_right le_rfl).absolutelyContinuous]
      simp [Measure.real]
    have hq_mass : ∫ x, q x ∂(μ + ν) = 1 := by
      rw [Measure.integral_toReal_rnDeriv (Measure.le_add_left le_rfl).absolutelyContinuous]
      simp [Measure.real]
    have hsub_int : ∫ x, (p x - q x) ∂(μ + ν) = 0 := by
      rw [integral_sub hp_int hq_int, hp_mass, hq_mass, sub_self]
    have habs_int : Integrable (fun x ↦ |p x - q x|) (μ + ν) := hsub_integrable.abs
    have hmax_eq : (fun x ↦ max 0 (p x - q x)) = fun x ↦ ((p x - q x) + |p x - q x|) / 2 := by
      ext x
      rcases le_total (p x - q x) 0 with h | h
      · rw [max_eq_left h, abs_of_nonpos h]; ring
      · rw [max_eq_right h, abs_of_nonneg h]; ring
    have hmax_int : Integrable (fun x ↦ max 0 (p x - q x)) (μ + ν) := by
      rw [hmax_eq]
      exact (hsub_integrable.add habs_int).div_const 2
    have hξ_eq : ξ Set.univ = ENNReal.ofReal (∫ x, max 0 (p x - q x) ∂(μ + ν)) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hmax_int (ae_of_all _ fun x ↦ le_max_left 0 _)]
    have htv_eq : etvDist μ ν = ENNReal.ofReal (∫ x, |p x - q x| ∂(μ + ν)) := by
      rw [etvDist_eq_lintegral_rnDeriv,
        ← ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun x ↦ abs_nonneg _)]
    have hint_val : ∫ x, max 0 (p x - q x) ∂(μ + ν) = (∫ x, |p x - q x| ∂(μ + ν)) / 2 := by
      rw [hmax_eq, integral_div, integral_add hsub_integrable habs_int, hsub_int, zero_add]
    rw [hξ_eq, hint_val, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, ← htv_eq]
  rw [Measure.bind_apply hB κ.aemeasurable, Measure.bind_apply hB κ.aemeasurable]
  calc
    ∫⁻ x, κ x B ∂μ ≤ ∫⁻ x, κ x B ∂(ν + ξ) := lintegral_mono' hμ_le le_rfl
    _ = (∫⁻ x, κ x B ∂ν) + ∫⁻ x, κ x B ∂ξ := lintegral_add_measure _ _ _
    _ ≤ (∫⁻ x, κ x B ∂ν) + ∫⁻ _, (1 : ℝ≥0∞) ∂ξ := by
        gcongr with x
        calc κ x B ≤ κ x Set.univ := measure_mono (Set.subset_univ B)
          _ = 1 := measure_univ
    _ = (∫⁻ x, κ x B ∂ν) + etvDist μ ν / 2 := by
        rw [lintegral_const, one_mul, hξ_univ]

/-- Data-processing inequality for real total variation distance under any Markov kernel. -/
theorem tvDist_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν := by
  have h := ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_comp_right_le μ ν κ)
  rwa [← ofReal_tvDist, ← ofReal_tvDist, ENNReal.toReal_ofReal tvDist_nonneg,
    ENNReal.toReal_ofReal tvDist_nonneg] at h

/-- Data-processing inequality for extended half-normalized squared Hellinger distance under any
Markov kernel (without requiring absolute continuity). -/
theorem ehellingerSq_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ehellingerSq (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ ehellingerSq μ ν := by
  have haff : ehellingerAffinity μ ν ≤ ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν) := by
    have hr := renyiDiv_comp_right_le (μ := μ) (ν := ν) (1 / 2) κ
    by_contra hlt
    push Not at hlt
    have hlt1 : ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν) < ehellingerAffinity μ ν := hlt
    have haff_le1 : ehellingerAffinity μ ν ≤ 1 := by
      rw [ehellingerAffinity_def]; exact hellingerIntegral_le_one (by norm_num)
    have hlog_strict : ENNReal.log (ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν)) <
        ENNReal.log (ehellingerAffinity μ ν) := ENNReal.log_strictMono hlt1
    have hneg_strict : -ENNReal.log (ehellingerAffinity μ ν) <
        -ENNReal.log (ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν)) :=
      EReal.neg_lt_neg_iff.mpr hlog_strict
    have h0_le : 0 ≤ -ENNReal.log (ehellingerAffinity μ ν) := by
      have hle : ENNReal.log (ehellingerAffinity μ ν) ≤ 0 := by
        simpa using ENNReal.log_monotone haff_le1
      exact EReal.neg_nonneg.mpr hle
    have hto_strict : (-ENNReal.log (ehellingerAffinity μ ν)).toENNReal <
        (-ENNReal.log (ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν))).toENNReal :=
      EReal.toENNReal_lt_toENNReal h0_le hneg_strict
    have h2_strict : 2 * (-ENNReal.log (ehellingerAffinity μ ν)).toENNReal <
        2 * (-ENNReal.log (ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν))).toENNReal :=
      ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hto_strict
    rw [← renyiDiv_half, ← renyiDiv_half] at h2_strict
    exact not_lt_of_ge hr h2_strict
  have h1 := ehellingerSq_add_ehellingerAffinity (μ := μ) (ν := ν)
  have h2 := ehellingerSq_add_ehellingerAffinity (μ := κ ∘ₘ μ) (ν := κ ∘ₘ ν)
  have h1' : ehellingerSq μ ν = 1 - ehellingerAffinity μ ν :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (ehellingerAffinity_def μ ν ▸ hellingerIntegral_le_one (by norm_num))) h1
  have h2' : ehellingerSq (κ ∘ₘ μ) (κ ∘ₘ ν) = 1 - ehellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν) :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (ehellingerAffinity_def (κ ∘ₘ μ) (κ ∘ₘ ν) ▸ hellingerIntegral_le_one (by norm_num))) h2
  rw [h1', h2']
  exact tsub_le_tsub_left haff 1

/-- Data-processing inequality for `sqHellingerDist` under any Markov kernel. -/
theorem sqHellingerDist_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    sqHellingerDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ sqHellingerDist μ ν := by
  rw [sqHellingerDist_eq_toReal_ehellingerSq, sqHellingerDist_eq_toReal_ehellingerSq]
  exact ENNReal.toReal_mono (ehellingerSq_ne_top μ ν) (ehellingerSq_comp_right_le μ ν κ)

/-- Data-processing inequality for unnormalized `hellingerSq` under any Markov kernel. -/
theorem hellingerSq_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerSq (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerSq μ ν := by
  rw [hellingerSq_eq_two_mul_sqHellingerDist, hellingerSq_eq_two_mul_sqHellingerDist]
  linarith [sqHellingerDist_comp_right_le μ ν κ]

/-- Data-processing inequality for Pearson $\chi^2$-divergence under any Markov kernel
(without requiring absolute continuity). -/
theorem chiSqDiv_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    chiSqDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ chiSqDiv μ ν := by
  have hr := renyiDiv_comp_right_le (μ := μ) (ν := ν) 2 κ
  by_cases hχ : chiSqDiv μ ν = ∞
  · rw [hχ]; exact le_top
  · have hr_fin : renyiDiv 2 μ ν ≠ ∞ := by
      rw [renyiDiv_two_eq_log_one_add_chiSqDiv hχ]
      exact ENNReal.ofReal_ne_top
    have hχ_k : chiSqDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≠ ∞ := by
      intro hinf
      rw [renyiDiv_two_eq_ennrealLog_one_add_chiSqDiv, hinf, add_top, ENNReal.log_top,
        EReal.toENNReal_top] at hr
      exact hr_fin (top_le_iff.mp hr)
    rw [renyiDiv_two_eq_log_one_add_chiSqDiv hχ,
      renyiDiv_two_eq_log_one_add_chiSqDiv hχ_k] at hr
    have hge1 : 1 ≤ 1 + (chiSqDiv μ ν).toReal := by
      linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]
    have hlog_le := (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hge1)).mp hr
    have hreal_le : 1 + (chiSqDiv (κ ∘ₘ μ) (κ ∘ₘ ν)).toReal ≤ 1 + (chiSqDiv μ ν).toReal := by
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    rw [← ENNReal.ofReal_toReal hχ_k, ← ENNReal.ofReal_toReal hχ]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Joint data-processing theorem transferring contraction simultaneously across total variation,
both Hellinger normalizations, Jensen--Shannon, Kullback--Leibler, Rényi of arbitrary order,
Pearson $\chi^2$, and Jeffreys divergence under any Markov kernel. -/
theorem markovKernel_dataProcessing_all {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] (α : ℝ≥0∞) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν ∧
      sqHellingerDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ sqHellingerDist μ ν ∧
      hellingerSq (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerSq μ ν ∧
      jensenShannonDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jensenShannonDiv μ ν ∧
      klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν ∧
      renyiDiv α (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ renyiDiv α μ ν ∧
      chiSqDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ chiSqDiv μ ν ∧
      jeffreysDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ jeffreysDiv μ ν := by
  refine ⟨tvDist_comp_right_le μ ν κ,
    sqHellingerDist_comp_right_le μ ν κ,
    hellingerSq_comp_right_le μ ν κ,
    jensenShannonDiv_comp_right_le,
    ?_,
    renyiDiv_comp_right_le α κ,
    chiSqDiv_comp_right_le μ ν κ,
    jeffreysDiv_comp_right_le⟩
  simpa only [renyiDiv_one] using renyiDiv_comp_right_le (μ := μ) (ν := ν) 1 κ

/-! ### Non-Vacuity Witness -/

/- Non-degenerate binary witness demonstrating that all divergences in the unified inequality
hierarchy are simultaneously strictly positive, finite, and satisfy Le Cam's sandwich,
Bretagnolle--Huber, Vajda's explicit bound, Lin--Topsøe's JS sandwich, and the
Hellinger--Rényi--KL--$\chi^2$ chain. -/
example :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      0 < tvDist μ ν ∧
      tvDist μ ν < 2 ∧
      chiSqDiv μ ν ≠ ∞ ∧
      sqHellingerDist μ ν ≤ tvDist μ ν / 2 ∧
      tvDist μ ν / 2 ≤ Real.sqrt (1 - Real.exp (-(klDiv μ ν).toReal)) ∧
      Real.log 2 * sqHellingerDist μ ν ≤ (jensenShannonDiv μ ν).toReal ∧
      (jensenShannonDiv μ ν).toReal ≤ sqHellingerDist μ ν ∧
      2 * sqHellingerDist μ ν ≤ (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal ≤ Real.log (1 + (chiSqDiv μ ν).toReal) := by
  obtain ⟨p, q, hsq_pos, hsq_lt, hchi_fin, _, _, _, _⟩ :=
    exists_bool_renyi_entropy_bridge_witness
  have hkl_fin : klDiv p.toMeasure q.toMeasure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_log_one_add_chiSqDiv hchi_fin)
  have htv_pos : 0 < tvDist p.toMeasure q.toMeasure := by
    have hle := (leCam_tv_hellinger_sandwich p.toMeasure q.toMeasure).1
    linarith
  have htv_lt : tvDist p.toMeasure q.toMeasure < 2 := by
    have hup := (leCam_tv_hellinger_sandwich p.toMeasure q.toMeasure).2
    have hprod_lt : sqHellingerDist p.toMeasure q.toMeasure *
        (2 - sqHellingerDist p.toMeasure q.toMeasure) < 1 := by
      have : 1 - sqHellingerDist p.toMeasure q.toMeasure *
          (2 - sqHellingerDist p.toMeasure q.toMeasure) =
          (1 - sqHellingerDist p.toMeasure q.toMeasure) ^ 2 := by ring
      nlinarith [sq_pos_of_pos (sub_pos.mpr hsq_lt)]
    have hsqrt_lt : Real.sqrt (sqHellingerDist p.toMeasure q.toMeasure) *
        Real.sqrt (2 - sqHellingerDist p.toMeasure q.toMeasure) < 1 := by
      rw [← Real.sqrt_mul (sqHellingerDist_nonneg _ _)]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hprod_lt)
    linarith
  have hchain := hellinger_kl_log_chiSq_real_chain hchi_fin
  have hjs := jensenShannonDiv_hellinger_sandwich p.toMeasure q.toMeasure
  exact ⟨p.toMeasure, q.toMeasure, inferInstance, inferInstance,
    htv_pos, htv_lt, hchi_fin,
    (leCam_tv_hellinger_sandwich p.toMeasure q.toMeasure).1,
    bretagnolleHuber_tv_le_of_klDiv hkl_fin,
    hjs.1, hjs.2, hchain.1, hchain.2.1⟩

end PaperLib.InformationTheory.DivergenceInterop
