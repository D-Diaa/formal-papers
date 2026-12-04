module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticDifferentialEquation.GlobalLipschitzPicard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Pathwise Uniqueness and Yamada–Watanabe Smoothings for CIR Diffusions

This module constructs explicit $C^2$ Yamada–Watanabe smoothings of $|\cdot|$ and proves
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
pathwise uniqueness for the Cox–Ingersoll–Ross ($\mathrm{CIR}$) stochastic differential equation
$$\mathrm{d}X_t = (a + b X_t)\,\mathrm{d}t + c\sqrt{X_t}\,\mathrm{d}W_t$$
on an arbitrary filtered probability space $(\Omega, \mathcal{A}, (\mathcal{F}_t)_{t \ge 0}, P)$
without right-continuity or completeness assumptions on the filtration.

## Main declarations

* `PaperLib.ProbabilityTheory.exists_yamadaWatanabe_smoothing`: explicit $C^2$ Yamada–Watanabe
  approximations $\varphi_k$ of $|\cdot|$ satisfying $|z| \le \varphi_k(z) + e^{-k(k-1)}$,
  $|\varphi_k'| \le 1$, $0 \le \varphi_k''$, $\varphi_k''(z)|z| \le 1/k$, and
  $\varphi_k''(z) \le 1 / (k e^{-k(k+1)})$.
* `PaperLib.ProbabilityTheory.indist_of_isCIRProcess`: pathwise uniqueness for `IsCIRProcess`
  with arbitrary parameters $a, b, c \in \mathbb{R}$, proved via `exists_yamadaWatanabe_smoothing`,
  localization on bounded balls, and Grönwall's inequality.

##
* `\label{subsec:diffusion-cir-yw-smoothing}`, `\label{lem:diffusion-cir-yw-smoothing}`:
  `PaperLib.ProbabilityTheory.exists_yamadaWatanabe_smoothing`.
* `\label{subsec:diffusion-cir-uniqueness-main}`, `\label{thm:diffusion-cir-uniqueness}`:
  `PaperLib.ProbabilityTheory.indist_of_isCIRProcess`.

## References

* J. C. Cox, J. E. Ingersoll, Jr., and S. A. Ross, *A Theory of the Term Structure of Interest
  Rates*, Econometrica **53** (1985), no. 2, 385–407. DOI: `10.2307/1911242`.
* T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*,
  Journal of Mathematics of Kyoto University **11** (1971), no. 1, 155–167.
  DOI: `10.1215/kjm/1250523691`.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der
  mathematischen Wissenschaften **293**, Springer, Berlin, 1999, Chapter IX, §3, Theorem 3.5.
  DOI: `10.1007/978-3-662-06400-9`.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam, 1989, Chapter IV,
  Theorem 3.2. ISBN: `978-0-444-87378-1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Explicit $C^2$ Yamada–Watanabe Smoothings of $|\cdot|$ -/

section YamadaWatanabeSmoothing

private def ywA (k : ℕ) : ℝ := Real.exp (-(k * (k + 1) : ℝ))

private lemma ywA_pos (k : ℕ) : 0 < ywA k := Real.exp_pos _

private lemma ywA_lt_prev {k : ℕ} (hk : 1 ≤ k) : ywA k < ywA (k - 1) := by
  apply Real.exp_lt_exp.mpr
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  rw [hk']
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  nlinarith

private lemma log_ywA_prev_div {k : ℕ} (hk : 1 ≤ k) :
    Real.log (ywA (k - 1) / ywA k) = 2 * (k : ℝ) := by
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  rw [ywA, ywA, ← Real.exp_sub, Real.log_exp, hk']
  ring

private lemma tendsto_ywA : Tendsto ywA atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [Filter.tendsto_neg_atBot_iff]
  refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private def ywPsi (k : ℕ) (u : ℝ) : ℝ :=
  if ywA k < u ∧ u < ywA (k - 1) then
    (Real.sin (Real.pi / (2 * (k : ℝ)) * Real.log (u / ywA k))) ^ 2 / ((k : ℝ) * u)
  else 0

private lemma ywPsi_nonneg (k : ℕ) (u : ℝ) : 0 ≤ ywPsi k u := by
  dsimp only [ywPsi]
  split_ifs with h
  · have hu : 0 < u := (ywA_pos k).trans h.1
    positivity
  · exact le_rfl

private lemma ywPsi_eq_zero_of_le {k : ℕ} {u : ℝ} (hu : u ≤ ywA k) : ywPsi k u = 0 := by
  dsimp only [ywPsi]; rw [ite_eq_right (fun h ↦ not_lt_of_ge hu h.1)]

private lemma ywPsi_eq_zero_of_ge {k : ℕ} {u : ℝ} (hu : ywA (k - 1) ≤ u) : ywPsi k u = 0 := by
  dsimp only [ywPsi]; rw [ite_eq_right (fun h ↦ not_lt_of_ge hu h.2)]

private lemma ywPsi_le_inv {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    ywPsi k u ≤ 1 / ((k : ℝ) * u) := by
  dsimp only [ywPsi]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  split_ifs with h
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsin := Real.sin_sq_le_one (Real.pi / (2 * (k : ℝ)) * Real.log (u / ywA k))
    linarith
  · positivity

private lemma ywPsi_le_inv_cutoff {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    ywPsi k u ≤ 1 / ((k : ℝ) * ywA k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < ywA k := ywA_pos k
  by_cases hu : u ≤ ywA k
  · rw [ywPsi_eq_zero_of_le hu]; positivity
  · have hlt : ywA k < u := lt_of_not_ge hu
    exact (ywPsi_le_inv hk (ha_pos.trans hlt)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hlt.le hk_pos.le))

private lemma continuous_ywPsi {k : ℕ} (hk : 1 ≤ k) : Continuous (ywPsi k) := by
  let g : ℝ → ℝ := fun u ↦
    (Real.sin (Real.pi / (2 * (k : ℝ)) * Real.log (u / ywA k))) ^ 2 / ((k : ℝ) * u)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ (continuous_const.mul continuous_id).continuousOn
      (fun u hu ↦ mul_ne_zero hk_pos.ne' (Set.mem_Ioi.mp hu).ne')
    refine (Continuous.comp_continuousOn (Real.continuous_sin.pow 2) ?_)
    refine continuousOn_const.mul (ContinuousOn.log (continuousOn_id.div_const _) ?_)
    intro u hu
    exact div_ne_zero (Set.mem_Ioi.mp hu).ne' (ywA_pos k).ne'
  have hg_left : g (ywA k) = 0 := by
    simp [g, div_self (ywA_pos k).ne']
  have hg_right : g (ywA (k - 1)) = 0 := by
    dsimp only [g]
    rw [log_ywA_prev_div hk, div_mul_cancel₀ _ (by positivity : 2 * (k : ℝ) ≠ 0),
      Real.sin_pi, zero_pow two_ne_zero, zero_div]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h1 : x < ywA k
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (Iio_mem_nhds h1) fun u hu ↦ (ywPsi_eq_zero_of_le hu.le).symm)
  · by_cases h2 : x = ywA k
    · subst h2
      have hgt : Tendsto g (𝓝 (ywA k)) (𝓝 0) := by
        rw [← hg_left]
        exact (hg_cont.continuousAt (Ioi_mem_nhds (ywA_pos k))).tendsto
      rw [ContinuousAt, ywPsi_eq_zero_of_le le_rfl]
      refine squeeze_zero_norm' ?_ (by simpa using hgt.norm)
      refine Filter.eventually_of_mem (Iio_mem_nhds (ywA_lt_prev hk)) fun u hu ↦ ?_
      dsimp only [ywPsi]
      split_ifs with h
      · exact le_rfl
      · simp
    · have h1' : ywA k < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : x < ywA (k - 1)
      · refine (hg_cont.continuousAt (Ioi_mem_nhds ((ywA_pos k).trans h1'))).congr ?_
        refine Filter.eventually_of_mem (Ioo_mem_nhds h1' h3) fun u hu ↦ ?_
        simp [ywPsi, g, hu.1, hu.2]
      · by_cases h4 : x = ywA (k - 1)
        · subst h4
          have hgt : Tendsto g (𝓝 (ywA (k - 1))) (𝓝 0) := by
            rw [← hg_right]
            exact (hg_cont.continuousAt (Ioi_mem_nhds (ywA_pos (k - 1)))).tendsto
          rw [ContinuousAt, ywPsi_eq_zero_of_ge le_rfl]
          refine squeeze_zero_norm' ?_ (by simpa using hgt.norm)
          refine Filter.eventually_of_mem (Ioi_mem_nhds (ywA_lt_prev hk)) fun u hu ↦ ?_
          dsimp only [ywPsi]
          split_ifs with h
          · exact le_rfl
          · simp
        · have h3' : ywA (k - 1) < x := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          exact continuousAt_const.congr
            (Filter.eventually_of_mem (Ioi_mem_nhds h3') fun u hu ↦
              (ywPsi_eq_zero_of_ge hu.le).symm)

private def ywF (k : ℕ) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, ywPsi k t

private lemma hasDerivAt_ywF {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : HasDerivAt (ywF k) (ywPsi k u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_ywPsi hk).intervalIntegrable 0 u)
    ((continuous_ywPsi hk).stronglyMeasurableAtFilter volume (𝓝 u))
    (continuous_ywPsi hk).continuousAt

private lemma ywF_eq_zero_of_le {k : ℕ} {u : ℝ} (hu : u ≤ ywA k) : ywF k u = 0 := by
  dsimp only [ywF]
  have h0 : ∫ t in (0 : ℝ)..u, ywPsi k t = ∫ _t in (0 : ℝ)..u, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      ywPsi_eq_zero_of_le (ht.2.trans (max_le (ywA_pos k).le hu))
  simpa using h0

private lemma ywF_nonneg {k : ℕ} (u : ℝ) : 0 ≤ ywF k u := by
  by_cases hu : 0 ≤ u
  · exact intervalIntegral.integral_nonneg hu fun t _ ↦ ywPsi_nonneg k t
  · rw [ywF_eq_zero_of_le ((le_of_not_ge hu).trans (ywA_pos k).le)]

private lemma ywF_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (ywF k) :=
  monotone_of_deriv_nonneg (fun u ↦ (hasDerivAt_ywF hk u).differentiableAt)
    (fun u ↦ by rw [(hasDerivAt_ywF hk u).deriv]; exact ywPsi_nonneg k u)

private lemma ywF_eq_one_of_ge {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : ywA (k - 1) ≤ u) :
    ywF k u = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < ywA k := ywA_pos k
  have hab : ywA k < ywA (k - 1) := ywA_lt_prev hk
  have h1 : ywF k u = ∫ t in (ywA k)..(ywA (k - 1)), ywPsi k t := by
    dsimp only [ywF]
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_ywPsi hk).intervalIntegrable (μ := volume) 0 (ywA k))
      ((continuous_ywPsi hk).intervalIntegrable (μ := volume) (ywA k) (ywA (k - 1)))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_ywPsi hk).intervalIntegrable (μ := volume) 0 (ywA (k - 1)))
      ((continuous_ywPsi hk).intervalIntegrable (μ := volume) (ywA (k - 1)) u)).symm
    have hz1 : ∫ t in (0 : ℝ)..(ywA k), ywPsi k t = 0 := ywF_eq_zero_of_le le_rfl
    have hz2 : ∫ t in (ywA (k - 1))..u, ywPsi k t = 0 := by
      have h0 : ∫ t in (ywA (k - 1))..u, ywPsi k t = ∫ _t in (ywA (k - 1))..u, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hu] at ht
          exact ywPsi_eq_zero_of_ge ht.1
      simpa using h0
    linarith
  rw [h1]
  let P : ℝ → ℝ := fun t ↦
    Real.log (t / ywA k) / (2 * (k : ℝ)) -
      Real.sin (Real.pi / (k : ℝ) * Real.log (t / ywA k)) / (2 * Real.pi)
  have hP_deriv : ∀ t ∈ Set.uIcc (ywA k) (ywA (k - 1)),
      HasDerivAt P
        ((Real.sin (Real.pi / (2 * (k : ℝ)) * Real.log (t / ywA k))) ^ 2 / ((k : ℝ) * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    have hlog : HasDerivAt (fun x ↦ Real.log (x / ywA k)) (1 / t) t := by
      have hdiv := (hasDerivAt_id' t).div_const (ywA k)
      have hcomp := hdiv.log (div_ne_zero ht_pos.ne' ha_pos.ne')
      convert hcomp using 1
      field_simp [ht_pos.ne', ha_pos.ne']
    have hd1 : HasDerivAt (fun x ↦ Real.log (x / ywA k) / (2 * (k : ℝ)))
        (1 / t / (2 * (k : ℝ))) t := hlog.div_const _
    have hd2 : HasDerivAt
        (fun x ↦ Real.sin (Real.pi / (k : ℝ) * Real.log (x / ywA k)) / (2 * Real.pi))
        (Real.cos (Real.pi / (k : ℝ) * Real.log (t / ywA k)) *
          (Real.pi / (k : ℝ) * (1 / t)) / (2 * Real.pi)) t :=
      ((hlog.const_mul (Real.pi / (k : ℝ))).sin).div_const _
    convert hd1.sub hd2 using 1
    have hcos : Real.cos (Real.pi / (k : ℝ) * Real.log (t / ywA k)) =
        1 - 2 * (Real.sin (Real.pi / (2 * (k : ℝ)) * Real.log (t / ywA k))) ^ 2 := by
      rw [show Real.pi / (k : ℝ) * Real.log (t / ywA k) =
        2 * (Real.pi / (2 * (k : ℝ)) * Real.log (t / ywA k)) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * (k : ℝ)) * Real.log (t / ywA k))]
    rw [hcos]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hk_pos.ne', ht_pos.ne', hpi]
    ring
  have hcongr : (∫ t in (ywA k)..(ywA (k - 1)), ywPsi k t) =
      ∫ t in (ywA k)..(ywA (k - 1)),
        (Real.sin (Real.pi / (2 * (k : ℝ)) * Real.log (t / ywA k))) ^ 2 / ((k : ℝ) * t) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp [ywPsi, ht.1, ht.2]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv]
  · dsimp only [P]
    rw [div_self ha_pos.ne', Real.log_one, log_ywA_prev_div hk]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [show Real.pi / (k : ℝ) * (2 * (k : ℝ)) = 2 * Real.pi by field_simp [hk_pos.ne'],
      Real.sin_two_pi, mul_zero, Real.sin_zero]
    field_simp [hk_pos.ne', hpi]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    refine ContinuousOn.div ?_ (continuous_const.mul continuous_id).continuousOn
      (fun t ht ↦ mul_ne_zero hk_pos.ne' (ha_pos.trans_le ht.1).ne')
    refine Continuous.comp_continuousOn (Real.continuous_sin.pow 2) ?_
    exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id.div_const _)
      fun t ht ↦ div_ne_zero (ha_pos.trans_le ht.1).ne' ha_pos.ne')

private lemma ywF_le_one {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : ywF k u ≤ 1 := by
  by_cases hu : u ≤ ywA (k - 1)
  · exact (ywF_mono hk hu).trans_eq (ywF_eq_one_of_ge hk le_rfl)
  · exact (ywF_eq_one_of_ge hk (le_of_not_ge hu)).le

private def ywG (k : ℕ) (z : ℝ) : ℝ := if 0 ≤ z then ywF k z else -ywF k (-z)

private lemma ywG_neg (k : ℕ) (z : ℝ) : ywG k (-z) = -ywG k z := by
  dsimp only [ywG]
  by_cases hz : 0 < z
  · rw [ite_eq_right (not_le.mpr (neg_lt_zero.mpr hz)), ite_eq_left hz.le, neg_neg]
  · by_cases hz0 : z = 0
    · subst hz0; simp [ywF_eq_zero_of_le (ywA_pos k).le]
    · have hlt : z < 0 := lt_of_le_of_ne (not_lt.mp hz) hz0
      rw [ite_eq_left (neg_nonneg.mpr hlt.le), ite_eq_right (not_le.mpr hlt), neg_neg]

private lemma abs_ywG_le_one {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : |ywG k z| ≤ 1 := by
  dsimp only [ywG]
  split_ifs
  · rw [abs_of_nonneg (ywF_nonneg z)]; exact ywF_le_one hk z
  · rw [abs_neg, abs_of_nonneg (ywF_nonneg (-z))]; exact ywF_le_one hk (-z)

private lemma hasDerivAt_ywG {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    HasDerivAt (ywG k) (ywPsi k |z|) z := by
  by_cases hpos : 0 < z
  · rw [abs_of_pos hpos]
    refine (hasDerivAt_ywF hk z).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy ↦ ite_eq_left hy.le
  · by_cases hneg : z < 0
    · rw [abs_of_neg hneg]
      have hd : HasDerivAt (fun y ↦ -ywF k (-y)) (ywPsi k (-z)) z := by
        have h1 := ((hasDerivAt_ywF hk (-z)).comp z (hasDerivAt_neg z)).neg
        convert h1 using 1
        · funext y; rfl
        · ring
      refine hd.congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (Iio_mem_nhds hneg) fun y hy ↦ ite_eq_right (not_le.mpr hy)
    · have hz0 : z = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz0
      rw [abs_zero, ywPsi_eq_zero_of_le (ywA_pos k).le]
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr (ywA_pos k)) (ywA_pos k))
        fun y hy ↦ ?_
      dsimp only [ywG]
      split_ifs
      · exact ywF_eq_zero_of_le hy.2.le
      · rw [ywF_eq_zero_of_le (by linarith [hy.1]), neg_zero]

private def ywPhi (k : ℕ) (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..z, ywG k y

private lemma hasDerivAt_ywPhi {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    HasDerivAt (ywPhi k) (ywG k z) z := by
  have hcg : Continuous (ywG k) := continuous_iff_continuousAt.mpr
    fun y ↦ (hasDerivAt_ywG hk y).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hcg.intervalIntegrable 0 z) (hcg.stronglyMeasurableAtFilter volume (𝓝 z)) hcg.continuousAt

private lemma contDiff_ywPhi {k : ℕ} (hk : 1 ≤ k) : ContDiff ℝ 2 (ywPhi k) := by
  have h1 : ContDiff ℝ 1 (ywG k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hasDerivAt_ywG hk z).differentiableAt, ?_⟩
    have hdeq : deriv (ywG k) = fun z ↦ ywPsi k |z| := funext fun z ↦ (hasDerivAt_ywG hk z).deriv
    rw [hdeq]
    exact (continuous_ywPsi hk).comp continuous_abs
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_ywPhi hk z).differentiableAt, by simp, ?_⟩
  have hdeq : deriv (ywPhi k) = ywG k := funext fun z ↦ (hasDerivAt_ywPhi hk z).deriv
  rwa [hdeq]

private lemma deriv_ywPhi {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : deriv (ywPhi k) z = ywG k z :=
  (hasDerivAt_ywPhi hk z).deriv

private lemma deriv_deriv_ywPhi {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    deriv (deriv (ywPhi k)) z = ywPsi k |z| := by
  have hdeq : deriv (ywPhi k) = ywG k := funext fun y ↦ (hasDerivAt_ywPhi hk y).deriv
  rw [hdeq]
  exact (hasDerivAt_ywG hk z).deriv

private lemma ywPhi_zero (k : ℕ) : ywPhi k 0 = 0 := by
  simp [ywPhi]

private lemma ywPhi_eq_abs {k : ℕ} (z : ℝ) :
    ywPhi k z = ∫ y in (0 : ℝ)..|z|, ywF k y := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, ywPhi]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hz] at hy
    exact ite_eq_left hy.1
  · have hlt : z < 0 := lt_of_not_ge hz
    have hneg_int : ∫ y in (0 : ℝ)..(-z), ywG k (-y) = ∫ y in z..(0 : ℝ), ywG k y := by
      simp
    rw [abs_of_neg hlt, ywPhi, intervalIntegral.integral_symm, ← hneg_int]
    simp_rw [ywG_neg, intervalIntegral.integral_neg, neg_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (neg_nonneg.mpr hlt.le)] at hy
    exact ite_eq_left hy.1

private lemma abs_le_ywPhi_add {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    |z| ≤ ywPhi k z + ywA (k - 1) := by
  rw [ywPhi_eq_abs z]
  have hcf : Continuous (ywF k) := continuous_iff_continuousAt.mpr
    fun y ↦ (hasDerivAt_ywF hk y).continuousAt
  have hsub : |z| - ∫ y in (0 : ℝ)..|z|, ywF k y = ∫ y in (0 : ℝ)..|z|, (1 - ywF k y) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcf.intervalIntegrable 0 |z|),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  suffices h : ∫ y in (0 : ℝ)..|z|, (1 - ywF k y) ≤ ywA (k - 1) by linarith
  by_cases hz : |z| ≤ ywA (k - 1)
  · calc ∫ y in (0 : ℝ)..|z|, (1 - ywF k y)
        ≤ ∫ _y in (0 : ℝ)..|z|, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (abs_nonneg z)
            ((intervalIntegrable_const (c := (1 : ℝ))).sub (hcf.intervalIntegrable 0 |z|))
            intervalIntegrable_const fun y _ ↦ by linarith [ywF_nonneg (k := k) y]
      _ = |z| := by simp
      _ ≤ ywA (k - 1) := hz
  · have hge : ywA (k - 1) ≤ |z| := le_of_not_ge hz
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_const (c := (1 : ℝ))).sub
        (hcf.intervalIntegrable (μ := volume) 0 (ywA (k - 1))))
      ((intervalIntegrable_const (c := (1 : ℝ))).sub
        (hcf.intervalIntegrable (μ := volume) (ywA (k - 1)) |z|))).symm
    have hzero : ∫ y in (ywA (k - 1))..|z|, (1 - ywF k y) = 0 := by
      have h0 : ∫ y in (ywA (k - 1))..|z|, (1 - ywF k y) =
          ∫ _y in (ywA (k - 1))..|z|, (0 : ℝ) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hge] at hy
          rw [ywF_eq_one_of_ge hk hy.1, sub_self]
      simpa using h0
    rw [hsplit, hzero, add_zero]
    calc ∫ y in (0 : ℝ)..(ywA (k - 1)), (1 - ywF k y)
        ≤ ∫ _y in (0 : ℝ)..(ywA (k - 1)), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (ywA_pos (k - 1)).le
            (intervalIntegrable_const.sub (hcf.intervalIntegrable 0 (ywA (k - 1))))
            intervalIntegrable_const fun y _ ↦ by linarith [ywF_nonneg (k := k) y]
      _ = ywA (k - 1) := by simp

/-- **Explicit $C^2$ Yamada–Watanabe smoothings of $|\cdot|$** (Yamada–Watanabe 1971;
Revuz–Yor 1999, Chapter IX, Lemma 3.3): for every $k \ge 1$, there exists a $C^2$ function
$\varphi : \mathbb{R} \to \mathbb{R}$ vanishing at $0$ such that
$|z| \le \varphi(z) + e^{-(k-1)k}$, $|\varphi'(z)| \le 1$, $0 \le \varphi''(z)$,
$\varphi''(z) |z| \le 1/k$, and $\varphi''(z) \le 1/(k e^{-k(k+1)})$ for all $z \in \mathbb{R}$. -/
theorem exists_yamadaWatanabe_smoothing {k : ℕ} (hk : 1 ≤ k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ z : ℝ, |z| ≤ φ z + Real.exp (-((k - 1 : ℕ) * ((k - 1 : ℕ) + 1) : ℝ))) ∧
      (∀ z : ℝ, |deriv φ z| ≤ 1) ∧
      (∀ z : ℝ, 0 ≤ deriv (deriv φ) z) ∧
      (∀ z : ℝ, deriv (deriv φ) z * |z| ≤ 1 / (k : ℝ)) ∧
      (∀ z : ℝ, deriv (deriv φ) z ≤ 1 / ((k : ℝ) * Real.exp (-(k * (k + 1) : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨ywPhi k, contDiff_ywPhi hk, ywPhi_zero k,
    fun z ↦ abs_le_ywPhi_add hk z,
    fun z ↦ by rw [deriv_ywPhi hk]; exact abs_ywG_le_one hk z,
    fun z ↦ by rw [deriv_deriv_ywPhi hk]; exact ywPsi_nonneg k |z|,
    fun z ↦ ?_,
    fun z ↦ by rw [deriv_deriv_ywPhi hk]; exact ywPsi_le_inv_cutoff hk |z|⟩
  rw [deriv_deriv_ywPhi hk]
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < |z| := abs_pos.mpr hz
    calc ywPsi k |z| * |z|
        ≤ (1 / ((k : ℝ) * |z|)) * |z| :=
          mul_le_mul_of_nonneg_right (ywPsi_le_inv hk hpos) hpos.le
      _ = 1 / (k : ℝ) := by field_simp [hk_pos.ne', hpos.ne']

/-- Elementary square-root Hölder inequality $(\sqrt{x} - \sqrt{y})^2 \le |x - y|$ for
$x, y \ge 0$. -/
theorem sqrt_sub_sq_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ |x - y| := by
  have h1 : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt x + Real.sqrt y := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  calc (Real.sqrt x - Real.sqrt y) ^ 2
      = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x - Real.sqrt y| := by rw [sq, ← abs_mul_abs_self]
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |Real.sqrt x - Real.sqrt y| * |Real.sqrt x + Real.sqrt y| := by
        rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
    _ = |(Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y)| := (abs_mul _ _).symm
    _ = |x - y| := by
        rw [show (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) =
          Real.sqrt x ^ 2 - Real.sqrt y ^ 2 by ring, Real.sq_sqrt hx, Real.sq_sqrt hy]

end YamadaWatanabeSmoothing

/-! ### 2. Shared Process Helpers and Pathwise Uniqueness -/

section HelpersAndUniqueness

private lemma isItoProcess_ambientNullAugmentation.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess (ℱ.ambientNullAugmentation P) W P X μ σ := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hle := ℱ.le_ambientNullAugmentation P
  refine ⟨hX.isFilteredPreBrownian.ambientNullAugmentation, hX.ae_continuous_W,
    hX.isStronglyPredictable_X.mono (predictable_mono hle), hX.ae_continuous_X,
    hX.stronglyPredictable_drift.mono (predictable_mono hle), hX.ae_integrableOn_drift,
    locallyBrownianIntegrable_mono hle hX.locallyBrownianIntegrable_diff, ?_⟩
  filter_upwards [hX.eq_indist,
    hX.isFilteredPreBrownian.localItoIntegral_ambientNullAugmentation_indist
      hX.ae_continuous_W hX.locallyBrownianIntegrable_diff] with ω hω haug t
  rw [hω t, ← haug t]

private lemma exists_everywhere_continuous_aug_real.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) :
    ∃ Zc : ℝ≥0 → Ω → ℝ, StronglyAdapted (ℱ.ambientNullAugmentation P) Zc ∧
      (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧ Z ≡ᵐ[P] Zc := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hZ_cont
  let Zc : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ Nᶜ then Z t ω else 0
  refine ⟨Zc, fun t ↦ ((hZ_pred.stronglyAdapted t).mono (ℱ.le_ambientNullAugmentation P t)).ite
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
      stronglyMeasurable_const, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ Nᶜ
    · simpa only [Zc, ite_eq_left hω] using show Continuous (fun t ↦ Z t ω) by
        by_contra hnc; exact hω (hN_sub hnc)
    · simpa only [Zc, ite_eq_right hω] using continuous_const
  · filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω t
    exact (ite_eq_left hω).symm

/-- Pointwise limits of strongly predictable real-valued processes admit a strongly predictable
version agreeing with every convergent pointwise limit. -/
theorem isStronglyPredictable_lim_of_seq_real.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (V : ℕ → ℝ≥0 → Ω → ℝ) (hV : ∀ n, IsStronglyPredictable ℱ (V n)) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ U ∧
      ∀ t ω L, Tendsto (fun n ↦ V n t ω) atTop (𝓝 L) → U t ω = L := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let Cset : Set (ℝ≥0 × Ω) :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ a ≥ N, ⋂ b ≥ N,
      {p : ℝ≥0 × Ω | |V a p.1 p.2 - V b p.1 p.2| ≤ 1 / ((k : ℝ) + 1)}
  have hCset_meas : MeasurableSet Cset :=
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le ((hV a).sub (hV b)).norm.measurable measurable_const
  have hCset_iff (p : ℝ≥0 × Ω) : p ∈ Cset ↔ CauchySeq (fun n ↦ V n p.1 p.2) := by
    rw [Metric.cauchySeq_iff]
    simp only [Cset, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq]
    refine ⟨fun h ε hε ↦ ?_, fun h k ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k; exact ⟨N, fun a ha b hb ↦ (hN a ha b hb).trans_lt hk⟩
    · obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun a ha b hb ↦ (hN a ha b hb).le⟩
  let W : ℕ → ℝ≥0 × Ω → ℝ := fun n ↦ Cset.indicator (Function.uncurry (V n))
  let Uf : ℝ≥0 × Ω → ℝ := fun p ↦ if p ∈ Cset then limUnder atTop (fun n ↦ V n p.1 p.2) else 0
  have hW_lim (p : ℝ≥0 × Ω) : Tendsto (fun n ↦ W n p) atTop (𝓝 (Uf p)) := by
    by_cases hp : p ∈ Cset
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete ((hCset_iff p).mp hp)
      simpa only [W, Uf, Set.indicator_of_mem hp, Function.uncurry, hp, ↓reduceIte,
        hL.limUnder_eq] using hL
    · simpa only [W, Uf, Set.indicator_of_notMem hp, hp, ↓reduceIte] using tendsto_const_nhds
  have hUf_sm : StronglyMeasurable Uf :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ (hV n).indicator hCset_meas)
      (tendsto_pi_nhds.mpr hW_lim)
  refine ⟨fun t ω ↦ Uf (t, ω), hUf_sm, fun t ω L hL ↦ ?_⟩
  have hp : (t, ω) ∈ Cset := (hCset_iff (t, ω)).mpr hL.cauchySeq
  simp only [Uf, hp, ↓reduceIte, hL.limUnder_eq]

private lemma ae_ne_stoppingTime_prod.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝒢 τ) (S : ℝ≥0) :
    ∀ᵐ z : ℝ≥0 × Ω ∂((timeMeasure S).prod P), (z.1 : WithTop ℝ≥0) ≠ τ z.2 := by
  have hmeas : MeasurableSet {z : ℝ≥0 × Ω | (z.1 : WithTop ℝ≥0) = τ z.2} :=
    measurableSet_eq_fun (WithTop.continuous_coe.measurable.comp measurable_fst)
      ((hτ.measurable.mono hτ.measurableSpace_le le_rfl).comp measurable_snd)
  rw [ae_iff]; simp only [not_not]; rw [Measure.prod_apply_symm hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω ↦ ?_)
  change timeMeasure S {s : ℝ≥0 | (s : WithTop ℝ≥0) = τ ω} = 0
  cases hτω : τ ω with
  | top =>
    rw [show {s : ℝ≥0 | (s : WithTop ℝ≥0) = ⊤} = ∅ by
      ext s; exact ⟨fun h ↦ WithTop.coe_ne_top h, False.elim⟩]; simp
  | coe u =>
    rw [timeMeasure_def, ← nnvolume_def]
    exact measure_mono_null (fun s (hs : (s : WithTop ℝ≥0) = (u : WithTop ℝ≥0)) ↦
      Set.mem_singleton_iff.mpr (WithTop.coe_inj.mp hs))
      (le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton u)) zero_le)

/-- Pushforward of `nnvolume` restricted to `(0, t]` along `(↑) : ℝ≥0 → ℝ` equals Lebesgue
measure restricted to `(0, (t : ℝ)]`. -/
theorem map_coe_nnvolume_Ioc_eq (t : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
  rw [← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t by ext s; simp,
    ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc, map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]

/-- **Pathwise uniqueness for Cox–Ingersoll–Ross diffusions** (Yamada–Watanabe 1971;
Revuz–Yor 1999, Chapter IX, Theorem 3.5; Ikeda–Watanabe 1989, Chapter IV, Theorem 3.2):
for any $a, b, c \in \mathbb{R}$, any two CIR processes with parameters $(a, b, c)$ driven by
the same filtered Brownian motion $(\mathcal{F}, W, P)$ with $X_0 = Y_0$ almost surely are
$P$-indistinguishable. No right-continuity or completeness assumption on $\mathcal{F}$ is
required. -/
theorem indist_of_isCIRProcess.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsCIRProcess ℱ W P a b c X) (hY : IsCIRProcess ℱ W P a b c Y)
    (h0 : X 0 =ᵐ[P] Y 0) : X ≡ᵐ[P] Y := by
  have hW := hX.1.isFilteredPreBrownian
  have hWc := hX.1.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hW' := hW.ambientNullAugmentation
  have hX' := isItoProcess_ambientNullAugmentation hX.1
  have hY' := isItoProcess_ambientNullAugmentation hY.1
  obtain ⟨Xc, hXc_sa, hXc_cont, hXc_ind⟩ :=
    exists_everywhere_continuous_aug_real hX.1.isStronglyPredictable_X hX.1.ae_continuous_X
  obtain ⟨Yc, hYc_sa, hYc_cont, hYc_ind⟩ :=
    exists_everywhere_continuous_aug_real hY.1.isStronglyPredictable_X hY.1.ae_continuous_X
  let Z : ℝ≥0 → Ω → ℝ := X - Y
  have hZ : IsItoProcess 𝒢 W P Z
      (fun t ω ↦ b * Z t ω) (fun t ω ↦ c * (Real.sqrt (X t ω) - Real.sqrt (Y t ω))) := by
    convert hX'.sub hY' using 1 <;> ext t ω <;> simp only [Pi.sub_apply, Z] <;> ring
  have hstop_zero (R : ℕ) (hR : 1 ≤ R) :
      let τ : Ω → WithTop ℝ≥0 :=
        hittingAfter (fun t ω ↦ |Xc t ω| + |Yc t ω|) (Set.Ici (R : ℝ)) 0
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, stoppedProcess Z τ t ω = 0 := by
    intro τ
    have hsum_cont (ω : Ω) : Continuous (fun t ↦ |Xc t ω| + |Yc t ω|) :=
      (hXc_cont ω).abs.add (hYc_cont ω).abs
    have hτ_stop : IsStoppingTime 𝒢 τ :=
      (show Adapted 𝒢 (fun t ω ↦ |Xc t ω| + |Yc t ω|) from
        fun t ↦ ((hXc_sa t).norm.add (hYc_sa t).norm).measurable)
        |>.isStoppingTime_hittingAfter_of_isClosed hsum_cont isClosed_Ici 0
    have hτ_lt : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) < τ ω → |Xc s ω| + |Yc s ω| < (R : ℝ) := by
      intro ω s hs
      by_contra hge
      exact not_lt_of_ge ((isClosed_Ici.hittingAfter_le_iff (hsum_cont ω)).mpr
        ⟨s, ⟨zero_le, le_rfl⟩, not_lt.mp hge⟩) hs
    have hτ_le : ∀ ω (u : ℝ≥0), 0 < τ ω → (u : WithTop ℝ≥0) ≤ τ ω →
        |Xc u ω| + |Yc u ω| ≤ (R : ℝ) := fun ω u hpos hu ↦
      Continuous.le_of_le_hittingAfter_Ici (X := fun t ω ↦ |Xc t ω| + |Yc t ω|) (hsum_cont ω)
        zero_le (hτ_lt ω 0 hpos).le hu
    let Zτ : ℝ≥0 → Ω → ℝ := stoppedProcess Z τ
    have hZτ : IsItoProcess 𝒢 W P Zτ
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then b * Z t ω else 0)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          c * (Real.sqrt (X t ω) - Real.sqrt (Y t ω)) else 0) :=
      hZ.stoppedProcess hτ_stop
    have hZτ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Zτ t ω| ≤ (R : ℝ) := by
      filter_upwards [h0, hXc_ind, hYc_ind] with ω h0ω hXω hYω t
      by_cases hτ0 : τ ω = 0
      · have hzero : Zτ t ω = 0 := by
          dsimp only [Zτ, stoppedProcess]
          rw [hτ0, min_eq_right (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
          change X 0 ω - Y 0 ω = 0
          linarith
        rw [hzero, abs_zero]; positivity
      · have hpos : 0 < τ ω := bot_lt_iff_ne_bot.mpr (by simpa [WithTop.coe_zero] using hτ0)
        let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
        have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
          cases hτω : τ ω with
          | top => exact le_top
          | coe v =>
            dsimp only [u]
            rw [hτω, ← WithTop.coe_min]; exact WithTop.coe_le_coe.mpr (min_le_right t v)
        have hbd := hτ_le ω u hpos hu_le
        change |X u ω - Y u ω| ≤ (R : ℝ)
        rw [hXω u, hYω u]
        exact (abs_sub (Xc u ω) (Yc u ω)).trans hbd
    have hZτ_int (t : ℝ≥0) : Integrable (fun ω ↦ |Zτ t ω|) P :=
      (integrable_const (R : ℝ)).mono'
        ((hZτ.isStronglyPredictable_X.stronglyAdapted t).mono (𝒢.le t)).norm.aestronglyMeasurable
        (hZτ_bdd.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hω t)
    have hZτ_prod_int (T : ℝ≥0) :
        Integrable (Function.uncurry fun s ω ↦ |Zτ s ω|) ((timeMeasure T).prod P) := by
      refine ((integrable_const (1 : ℝ)).mul_prod (integrable_const (R : ℝ))).mono'
        (hZτ.isStronglyPredictable_X.mono 𝒢.predictable_le_prod).norm.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hZτ_bdd] with z hz
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (abs_nonneg _), one_mul]
      exact hz z.1
    have hφ_cont : Continuous (fun r : ℝ ↦ ∫ ω, |Zτ r.toNNReal ω| ∂P) :=
      MeasureTheory.continuous_of_dominated
        (F := fun (r : ℝ) ω ↦ |Zτ r.toNNReal ω|) (bound := fun _ ↦ (R : ℝ))
        (fun r ↦ (hZτ_int r.toNNReal).aestronglyMeasurable)
        (fun r ↦ hZτ_bdd.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hω _)
        (integrable_const (R : ℝ))
        (hZτ.ae_continuous_X.mono fun ω hc ↦ (hc.abs).comp continuous_real_toNNReal)
    have hgron_bound (T : ℝ≥0) (k : ℕ) (hk : 1 ≤ k) :
        ∀ t ≤ T, ∫ ω, |Zτ t ω| ∂P ≤
          (ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ))) * Real.exp (|b| * (T : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hΦ := hZτ.comp_contDiff (contDiff_ywPhi hk)
      let Hk : ℝ≥0 → Ω → ℝ := fun s ω ↦
        deriv (ywPhi k) (Zτ s ω) *
          (if (s : WithTop ℝ≥0) ≤ τ ω then c * (Real.sqrt (X s ω) - Real.sqrt (Y s ω)) else 0)
      have hHk_bi : BrownianIntegrable 𝒢 P Hk := by
        refine ⟨hΦ.locallyBrownianIntegrable_diff.isStronglyPredictable, fun S ↦ ?_⟩
        rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
        refine MemLp.of_bound
          (hΦ.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
            𝒢.predictable_le_prod).aestronglyMeasurable (2 * |c| * Real.sqrt (R : ℝ)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXc_ind,
          Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hYc_ind,
          ae_ne_stoppingTime_prod hτ_stop S] with z hXz hYz hnez
        change |Hk z.1 z.2| ≤ 2 * |c| * Real.sqrt (R : ℝ)
        dsimp only [Hk]
        rw [deriv_ywPhi hk, abs_mul]
        by_cases hle : (z.1 : WithTop ℝ≥0) ≤ τ z.2
        · rw [ite_eq_left hle]
          have hlt : (z.1 : WithTop ℝ≥0) < τ z.2 := lt_of_le_of_ne hle hnez
          have hbd := hτ_lt z.2 z.1 hlt
          have hXle : X z.1 z.2 ≤ (R : ℝ) := by
            rw [hXz z.1]; linarith [le_abs_self (Xc z.1 z.2), abs_nonneg (Yc z.1 z.2)]
          have hYle : Y z.1 z.2 ≤ (R : ℝ) := by
            rw [hYz z.1]; linarith [le_abs_self (Yc z.1 z.2), abs_nonneg (Xc z.1 z.2)]
          have hdiff : |Real.sqrt (X z.1 z.2) - Real.sqrt (Y z.1 z.2)| ≤ 2 * Real.sqrt (R : ℝ) := by
            calc |Real.sqrt (X z.1 z.2) - Real.sqrt (Y z.1 z.2)|
                ≤ |Real.sqrt (X z.1 z.2)| + |Real.sqrt (Y z.1 z.2)| := abs_sub _ _
              _ = Real.sqrt (X z.1 z.2) + Real.sqrt (Y z.1 z.2) := by
                  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
              _ ≤ Real.sqrt (R : ℝ) + Real.sqrt (R : ℝ) :=
                  add_le_add (Real.sqrt_le_sqrt hXle) (Real.sqrt_le_sqrt hYle)
              _ = 2 * Real.sqrt (R : ℝ) := by ring
          calc |ywG k (Zτ z.1 z.2)| * |c * (Real.sqrt (X z.1 z.2) - Real.sqrt (Y z.1 z.2))|
              ≤ 1 * (|c| * (2 * Real.sqrt (R : ℝ))) := by
                rw [abs_mul]
                exact mul_le_mul (abs_ywG_le_one hk _)
                  (mul_le_mul_of_nonneg_left hdiff (abs_nonneg c)) (by positivity) zero_le_one
            _ = 2 * |c| * Real.sqrt (R : ℝ) := by ring
        · rw [ite_eq_right hle, abs_zero, mul_zero]; positivity
      let φ (r : ℝ) : ℝ := ∫ ω, |Zτ r.toNNReal ω| ∂P
      have hgron : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
          φ r ≤ (ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ))) +
            |b| * ∫ s in (0 : ℝ)..r, φ s := by
        intro r hr
        let t : ℝ≥0 := r.toNNReal
        have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hpw : ∀ᵐ ω ∂P, |Zτ t ω| ≤ ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ)) +
            hW'.itoIntegral Hk t ω + |b| * ∫ s in Set.Ioc 0 t, |Zτ s ω| ∂nnvolume := by
          filter_upwards [hΦ.eq_indist, hΦ.ae_integrableOn_drift,
            hW'.localItoIntegral_eq_itoIntegral_indist hWc hHk_bi,
            h0, hX.2, hY.2, hZτ.ae_continuous_X] with ω hΦω hdi hmi h0ω hXnn hYnn hcZτ
          have h0Zτ : Zτ 0 ω = 0 := by
            dsimp only [Zτ]
            rw [stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le)]
            change X 0 ω - Y 0 ω = 0; linarith
          have hΦ0 : ywPhi k (Zτ 0 ω) = 0 := by rw [h0Zτ, ywPhi_zero]
          have hI : (∫ s in Set.Ioc 0 t,
              (deriv (ywPhi k) (Zτ s ω) * (if (s : WithTop ℝ≥0) ≤ τ ω then b * Z s ω else 0) +
                (1 / 2) * deriv (deriv (ywPhi k)) (Zτ s ω) *
                  (if (s : WithTop ℝ≥0) ≤ τ ω then
                    c * (Real.sqrt (X s ω) - Real.sqrt (Y s ω)) else 0) ^ 2) ∂nnvolume) ≤
              c ^ 2 * (T : ℝ) / (2 * (k : ℝ)) +
                |b| * ∫ s in Set.Ioc 0 t, |Zτ s ω| ∂nnvolume := by
            have hrhs_int : IntegrableOn (fun s ↦ c ^ 2 / (2 * (k : ℝ)) + |b| * |Zτ s ω|)
                (Set.Ioc 0 t) nnvolume :=
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.ofReal_ne_top)).add
                (((continuous_const.mul hcZτ.abs).continuousOn.integrableOn_Icc).mono_set
                  Set.Ioc_subset_Icc_self)
            have hmono := setIntegral_mono_on (hdi t) hrhs_int measurableSet_Ioc fun s _ ↦ ?_
            · have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ c ^ 2 / (2 * (k : ℝ)))
                  (Set.Ioc 0 t) nnvolume :=
                integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.ofReal_ne_top)
              have hterm_int : IntegrableOn (fun s : ℝ≥0 ↦ |b| * |Zτ s ω|)
                  (Set.Ioc 0 t) nnvolume :=
                ((continuous_const.mul hcZτ.abs).continuousOn.integrableOn_Icc).mono_set
                  Set.Ioc_subset_Icc_self
              rw [integral_add hconst_int hterm_int, setIntegral_const, smul_eq_mul,
                Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
                integral_const_mul] at hmono
              have ht_le : (t : ℝ) * (c ^ 2 / (2 * (k : ℝ))) ≤
                  c ^ 2 * (T : ℝ) / (2 * (k : ℝ)) := by
                rw [show (t : ℝ) * (c ^ 2 / (2 * (k : ℝ))) = c ^ 2 * (t : ℝ) / (2 * (k : ℝ)) by
                  ring]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (sq_nonneg c))
                  (by positivity)
              linarith
            · rw [deriv_ywPhi hk, deriv_deriv_ywPhi hk]
              by_cases hle : (s : WithTop ℝ≥0) ≤ τ ω
              · rw [ite_eq_left hle, ite_eq_left hle]
                have hZs : Zτ s ω = Z s ω := stoppedProcess_eq_of_le hle
                have hterm1 : ywG k (Zτ s ω) * (b * Z s ω) ≤ |b| * |Zτ s ω| := by
                  calc ywG k (Zτ s ω) * (b * Z s ω)
                      ≤ |ywG k (Zτ s ω) * (b * Z s ω)| := le_abs_self _
                    _ = |ywG k (Zτ s ω)| * (|b| * |Zτ s ω|) := by rw [abs_mul, abs_mul, hZs]
                    _ ≤ 1 * (|b| * |Zτ s ω|) :=
                        mul_le_mul_of_nonneg_right (abs_ywG_le_one hk _) (by positivity)
                    _ = |b| * |Zτ s ω| := one_mul _
                have hterm2 : (1 / 2) * ywPsi k |Zτ s ω| *
                    (c * (Real.sqrt (X s ω) - Real.sqrt (Y s ω))) ^ 2 ≤ c ^ 2 / (2 * (k : ℝ)) := by
                  rw [hZs]
                  by_cases hz0 : Z s ω = 0
                  · rw [hz0, abs_zero, ywPsi_eq_zero_of_le (ywA_pos k).le]
                    simp only [mul_zero, zero_mul]; positivity
                  · have hpos : 0 < |Z s ω| := abs_pos.mpr hz0
                    have hpsi := ywPsi_le_inv hk hpos
                    have hsq := sqrt_sub_sq_le_abs (hXnn s) (hYnn s)
                    calc (1 / 2) * ywPsi k |Z s ω| *
                          (c * (Real.sqrt (X s ω) - Real.sqrt (Y s ω))) ^ 2
                        = (1 / 2) * c ^ 2 * (ywPsi k |Z s ω| *
                            (Real.sqrt (X s ω) - Real.sqrt (Y s ω)) ^ 2) := by ring
                      _ ≤ (1 / 2) * c ^ 2 * ((1 / ((k : ℝ) * |Z s ω|)) * |Z s ω|) := by
                          refine mul_le_mul_of_nonneg_left
                            (mul_le_mul hpsi hsq (sq_nonneg _) (by positivity)) (by positivity)
                      _ = c ^ 2 / (2 * (k : ℝ)) := by
                          field_simp [hk_pos.ne', hpos.ne']
                linarith
              · rw [ite_eq_right hle, ite_eq_right hle]
                simp only [mul_zero, zero_pow two_ne_zero, add_zero]; positivity
          have hΦt := hΦω t
          rw [hΦ0, zero_add, hmi t] at hΦt
          linarith [abs_le_ywPhi_add hk (Zτ t ω)]
        have hint_c : Integrable (fun _ : Ω ↦ ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ))) P :=
          integrable_const _
        have hint_m : Integrable (hW'.itoIntegral Hk t) P :=
          (hW'.martingale_itoIntegral hWc hHk_bi).integrable t
        have hint_iter : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, |Zτ s ω| ∂nnvolume) P := by
          simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
            (hZτ_prod_int t).integral_prod_right
        have hE := integral_mono_ae (hZτ_int t)
          ((hint_c.add hint_m).add (hint_iter.const_mul |b|)) hpw
        have hfub : ∫ ω, (∫ s in Set.Ioc 0 t, |Zτ s ω| ∂nnvolume) ∂P = ∫ s in (0 : ℝ)..r, φ s := by
          have h1 : ∫ ω, (∫ s in Set.Ioc 0 t, |Zτ s ω| ∂nnvolume) ∂P =
              ∫ s in Set.Ioc 0 t, (∫ ω, |Zτ s ω| ∂P) ∂nnvolume := by
            simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry_apply_pair] using
              (integral_integral_swap (hZτ_prod_int t)).symm
          rw [h1, show r = (t : ℝ) from (Real.coe_toNNReal r hr.1).symm,
            intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_nnvolume_Ioc_eq t,
            integral_map NNReal.continuous_coe.aemeasurable hφ_cont.aestronglyMeasurable]
          exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
            simp only [Real.toNNReal_coe]
        have hint12 : Integrable
            (fun ω ↦ (ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ))) +
              hW'.itoIntegral Hk t ω) P := hint_c.add hint_m
        simp only [Pi.add_apply] at hE
        rw [integral_add hint12 (hint_iter.const_mul |b|), integral_add hint_c hint_m,
          integral_const, probReal_univ, one_smul, hW'.integral_itoIntegral_eq_zero hWc hHk_bi t,
          add_zero, integral_const_mul, hfub] at hE
        exact hE
      have hG := gronwall_integral_le T.coe_nonneg (abs_nonneg b)
        hφ_cont.continuousOn.integrableOn_Icc
        (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hgron
      intro t ht
      have hGt := hG (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      simp only [Real.toNNReal_coe] at hGt
      have hexp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (abs_nonneg b))
      have hnn : 0 ≤ ywA (k - 1) + c ^ 2 * (T : ℝ) / (2 * (k : ℝ)) := by
        have := ywA_pos (k - 1); positivity
      exact hGt.trans (mul_le_mul_of_nonneg_left hexp hnn)
    have hzero_at (t : ℝ≥0) : ∀ᵐ ω ∂P, Zτ t ω = 0 := by
      have hint0 : ∫ ω, |Zτ t ω| ∂P = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
        have hlim : Tendsto (fun k : ℕ ↦
            (ywA (k - 1) + c ^ 2 * (t : ℝ) / (2 * (k : ℝ))) * Real.exp (|b| * (t : ℝ)))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ywA (k - 1)) atTop (𝓝 0) :=
            tendsto_ywA.comp (tendsto_sub_atTop_nat 1)
          have h2 : Tendsto (fun k : ℕ ↦ c ^ 2 * (t : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) := by
            have hd : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
            exact tendsto_const_nhds.div_atTop hd
          simpa using (h1.add h2).mul tendsto_const_nhds
        exact ge_of_tendsto hlim
          (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ hgron_bound t k hk t le_rfl⟩)
      exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        (hZτ_int t)).mp hint0).mono fun _ h ↦ abs_eq_zero.mp h
    filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hzero_at (Real.toNNReal q),
      hZτ.ae_continuous_X] with ω hq hc t
    have hdense : Dense {x : ℝ≥0 | ∃ q : ℚ, Real.toNNReal q = x} := by
      intro x
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hε)
      refine ⟨Real.toNNReal q, ⟨q, rfl⟩, ?_⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal q (x.coe_nonneg.trans hq1.le),
        abs_sub_comm, abs_of_pos (sub_pos.mpr hq1)]
      linarith
    have hfun_eq : (fun s : ℝ≥0 ↦ Zτ s ω) = fun _ ↦ (0 : ℝ) :=
      Continuous.ext_on hdense hc continuous_const fun s ⟨q, hq'⟩ ↦ by
        rw [← hq']; exact hq q
    exact congrFun hfun_eq t
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ hstop_zero (n + 1) (Nat.succ_pos n)] with ω hω t
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    ((hXc_cont ω).abs.add (hYc_cont ω).abs).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have ht_le : (t : WithTop ℝ≥0) ≤
      hittingAfter (fun s ω' ↦ |Xc s ω'| + |Yc s ω'|) (Set.Ici ((n + 1 : ℕ) : ℝ)) 0 ω := by
    by_contra hlt
    have hτ_le := (not_le.mp hlt).le
    obtain ⟨v, hv, -, hv_mem⟩ := isClosed_Ici.exists_hittingAfter_eq
      (X := fun s ω' ↦ |Xc s ω'| + |Yc s ω'|) ((hXc_cont ω).abs.add (hYc_cont ω).abs)
      (ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le)
    have hvt : v ≤ t := WithTop.coe_le_coe.mp (hv ▸ hτ_le)
    have hbd : ‖|Xc v ω| + |Yc v ω|‖ ≤ M := hM v ⟨zero_le, hvt⟩
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hbd
    have hge : ((n + 1 : ℕ) : ℝ) ≤ |Xc v ω| + |Yc v ω| := Set.mem_Ici.mp hv_mem
    have hn_lt : M < ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    linarith
  have hzt := hω n t
  rw [stoppedProcess_eq_of_le ht_le] at hzt
  exact sub_eq_zero.mp hzt

/-- The image of `ℚ` under `Real.toNNReal` is dense in `ℝ≥0`. -/
theorem dense_rat_toNNReal : Dense {x : ℝ≥0 | ∃ q : ℚ, Real.toNNReal q = x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hε)
  refine ⟨Real.toNNReal q, ⟨q, rfl⟩, ?_⟩
  rw [NNReal.dist_eq, Real.coe_toNNReal q (x.coe_nonneg.trans hq1.le),
    abs_sub_comm, abs_of_pos (sub_pos.mpr hq1)]
  linarith

private lemma sSup_abs_Icc_eq_iSup_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup ((fun t ↦ |f t|) '' Set.Icc 0 T) =
      ⨆ q : ℚ, if Real.toNNReal q ≤ T then |f (Real.toNNReal q)| else 0 := by
  have hbdd : BddAbove ((fun t ↦ |f t|) '' Set.Icc 0 T) := (isCompact_Icc.image hf.abs).bddAbove
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦
      if Real.toNNReal q ≤ T then |f (Real.toNNReal q)| else 0) := by
    refine ⟨sSup ((fun t ↦ |f t|) '' Set.Icc 0 T), ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs with hq
    · exact le_csSup hbdd ⟨Real.toNNReal q, ⟨zero_le, hq⟩, rfl⟩
    · exact (abs_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  refine le_antisymm ?_ (ciSup_le fun q ↦ ?_)
  · refine csSup_le (Set.Nonempty.image _ (Set.nonempty_Icc.mpr zero_le)) ?_
    rintro _ ⟨t, ht, rfl⟩
    by_cases hT0 : T = 0
    · subst hT0
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have h0 : |f (Real.toNNReal (0 : ℚ))| ≤
          ⨆ q : ℚ, if Real.toNNReal q ≤ (0 : ℝ≥0) then |f (Real.toNNReal q)| else 0 := by
        simpa using le_ciSup hbdd_q (0 : ℚ)
      simpa using h0
    · have hTpos : (0 : ℝ≥0) < T := pos_iff_ne_zero.mpr hT0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [Metric.continuous_iff] at hf
      obtain ⟨δ, hδ, hdist⟩ := hf t ε hε
      obtain ⟨q, hq_le, hq_dist⟩ : ∃ q : ℚ, Real.toNNReal q ≤ T ∧ dist (Real.toNNReal q) t < δ := by
        by_cases htT : t < T
        · have hlt : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) :=
            lt_min (lt_add_of_pos_right _ hδ) (NNReal.coe_lt_coe.mpr htT)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
          refine ⟨q, Real.toNNReal_le_iff_le_coe.mpr (hq2.le.trans (min_le_right _ _)), ?_⟩
          rw [NNReal.dist_eq, Real.coe_toNNReal q (t.coe_nonneg.trans hq1.le),
            abs_of_pos (sub_pos.mpr hq1)]
          linarith [lt_min_iff.mp hq2]
        · have ht_eq : t = T := le_antisymm ht.2 (le_of_not_gt htT)
          subst ht_eq
          have hlt : max ((t : ℝ) - δ) 0 < (t : ℝ) :=
            max_lt (sub_lt_self _ hδ) (NNReal.coe_pos.mpr hTpos)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
          refine ⟨q, Real.toNNReal_le_iff_le_coe.mpr hq2.le, ?_⟩
          rw [NNReal.dist_eq, Real.coe_toNNReal q ((le_max_right _ _).trans hq1.le),
            abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]
          linarith [max_lt_iff.mp hq1]
      have hfq : |f t| ≤ |f (Real.toNNReal q)| + ε := by
        have hd := hdist (Real.toNNReal q) hq_dist
        rw [Real.dist_eq, abs_sub_comm] at hd
        linarith [abs_sub_abs_le_abs_sub (f t) (f (Real.toNNReal q))]
      have hsup := le_ciSup hbdd_q q
      rw [ite_eq_left hq_le] at hsup
      linarith
  · split_ifs with hq
    · exact le_csSup hbdd ⟨Real.toNNReal q, ⟨zero_le, hq⟩, rfl⟩
    · exact (abs_nonneg (f 0)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)

/-- Running supremum of `|Z|` on `[0, T]` is `AEStronglyMeasurable` for any strongly adapted,
almost surely continuous process `Z`. -/
theorem aestronglyMeasurable_sSup_abs_Icc.{u}
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ_sa : StronglyAdapted ℱ Z)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ sSup ((fun t ↦ |Z t ω|) '' Set.Icc 0 T)) P := by
  have hm : Measurable (fun ω ↦ ⨆ q : ℚ,
      if Real.toNNReal q ≤ T then |Z (Real.toNNReal q) ω| else 0) := by
    refine Measurable.iSup fun q ↦ ?_
    by_cases hq : Real.toNNReal q ≤ T
    · simp only [ite_eq_left hq]
      exact ((hZ_sa (Real.toNNReal q)).mono (ℱ.le _)).norm.measurable
    · simp only [ite_eq_right hq]
      exact measurable_const
  exact hm.aestronglyMeasurable.congr (hZ_cont.mono fun ω hc ↦ (sSup_abs_Icc_eq_iSup_rat hc T).symm)

/-- Cauchy–Schwarz inequality `∫ f ≤ √(∫ f²)` on a probability space for nonnegative `L²`
functions. -/
theorem integral_le_sqrt_integral_sq.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hnn : ∀ᵐ ω ∂P, 0 ≤ f ω) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  set m : ℝ := ∫ ω, f ω ∂P
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae hnn
  have hvar : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) P :=
    hf2.sub (hf1.const_mul (2 * m))
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂P = ∫ ω, (f ω) ^ 2 ∂P - m ^ 2 := by
    have h1 : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 := by
      ext ω; ring
    rw [h1, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring
  have hsq : m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by linarith
  rw [← Real.sqrt_sq hm_nn]
  exact Real.sqrt_le_sqrt hsq

/-- Under `(timeMeasure t).prod P`, the time coordinate satisfies `p.1 ≤ t` almost everywhere. -/
theorem ae_fst_le_timeMeasure.{u}
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (t : ℝ≥0) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ≤ t := by
  rw [ae_iff]
  have hmeas : MeasurableSet {p : ℝ≥0 × Ω | ¬p.1 ≤ t} :=
    (measurableSet_le measurable_fst measurable_const).compl
  rw [Measure.prod_apply hmeas]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  rw [timeMeasure_def, ← nnvolume_def, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  exact .of_forall fun s hs ↦ by
    have hsub : Prod.mk s ⁻¹' {p : ℝ≥0 × Ω | ¬p.1 ≤ t} = ∅ := by ext ω; simp [hs.2]
    rw [hsub, measure_empty, Pi.zero_apply]

end HelpersAndUniqueness

end PaperLib.ProbabilityTheory

end

end
