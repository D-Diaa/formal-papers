/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Wolff Potential Estimates and Radial Measure Mollification

Analytic estimates for truncated $k$-Hessian Wolff potentials and radial mollifications of finite
Borel measures on a finite-dimensional real normed space $E$ equipped with a Haar measure:

1. Local $L^1$ Tonelli–Hölder bound for truncated $k$-Hessian Wolff potentials of $s$-finite
   measures (`PaperLib.Analysis.NonlinearPotentialPDE.lintegral_truncatedWolffPotential_le`).
2. Pointwise truncated Wolff potential bounds for measures locally dominated by $C_0\,dx$
   (`PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_le_of_local_le_smul`) and
   for $L^s(\Omega)$ densities with $s \ge 1$ and $s > \dim E / (2k)$
   (`PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_withDensity_le_of_memLp`).
3. Radial mollification of finite Borel measures on $\Omega \subseteq E$
   (`PaperLib.Analysis.NonlinearPotentialPDE.radialMollifier`,
   `PaperLib.Analysis.NonlinearPotentialPDE.measureMollify`), establishing continuity,
   total-mass contraction, vague convergence on open $\Omega$, and uniform collar density bounds.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.lintegral_truncatedWolffPotential_le`,
  `PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_le_of_local_le_smul`,
  `PaperLib.Analysis.NonlinearPotentialPDE.truncatedWolffPotential_withDensity_le_of_memLp`.
* `PaperLib.Analysis.NonlinearPotentialPDE.radialMollifier`,
  `PaperLib.Analysis.NonlinearPotentialPDE.radialMollifier_nonneg`,
  `PaperLib.Analysis.NonlinearPotentialPDE.radialMollifier_neg`,
  `PaperLib.Analysis.NonlinearPotentialPDE.radialMollifier_eq_zero_of_le_norm`,
  `PaperLib.Analysis.NonlinearPotentialPDE.continuous_radialMollifier`,
  `PaperLib.Analysis.NonlinearPotentialPDE.hasCompactSupport_radialMollifier`,
  `PaperLib.Analysis.NonlinearPotentialPDE.integral_radialMollifier`,
  `PaperLib.Analysis.NonlinearPotentialPDE.contDiff_radialMollifier`.
* `PaperLib.Analysis.NonlinearPotentialPDE.measureMollify`,
  `PaperLib.Analysis.NonlinearPotentialPDE.measureMollify_def`,
  `PaperLib.Analysis.NonlinearPotentialPDE.measureMollify_nonneg`,
  `PaperLib.Analysis.NonlinearPotentialPDE.continuous_measureMollify`,
  `PaperLib.Analysis.NonlinearPotentialPDE.withDensity_measureMollify_mass_le`,
  `PaperLib.Analysis.NonlinearPotentialPDE.tendstoVaguelyOn_measureMollify`,
  `PaperLib.Analysis.NonlinearPotentialPDE.measureMollify_le_of_collar`.

## References

* N. S. Trudinger and X.-J. Wang, *Hessian measures III*, J. Funct. Anal. 193 (2002), 1–23.
* D. A. Labutin, *Potential estimates for a class of fully nonlinear elliptic equations*, Duke
  Math. J. 111 (2002), 1–49.
* N. C. Phuc and I. E. Verbitsky, *Singular quasilinear and Hessian equations and
  inequalities*, J. Funct. Anal. 256 (2009), 1875–1906.
* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Springer, 1996.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, 2015.
-/

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal

namespace PaperLib.Analysis.NonlinearPotentialPDE

open TauCeti TauCeti.PDE

section KHessianWolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-! ### 1. Ball Volumes and Truncated Wolff Potential Estimates -/

omit [BorelSpace E] in
private lemma unitBall_vol_pos : 0 < volume.real (ball (0 : E) 1) := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
    isBounded_ball.measure_lt_top.ne

private lemma volume_ball_eq_mul_rpow (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) =
      volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) := by
  rw [Measure.addHaar_ball_of_pos volume x hr, mul_comm, Real.rpow_natCast,
    ENNReal.ofReal_pow hr.le]

private lemma volume_ball_eq_ofReal_rpow (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) =
      ENNReal.ofReal (volume.real (ball (0 : E) 1) * r ^ (Module.finrank ℝ E : ℝ)) := by
  have hfin : volume (ball (0 : E) 1) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  rw [volume_ball_eq_mul_rpow x hr, ENNReal.ofReal_mul measureReal_nonneg,
    Measure.real_def, ENNReal.ofReal_toReal hfin]

private lemma kHessian_wolff_alpha_mul_p {k : ℕ} (hk1 : 1 ≤ k) :
    (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 2 * (k : ℝ) := by
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma measurable_measure_ball_prod {η : Measure E} [SFinite η] :
    Measurable fun p : E × ℝ ↦ η (ball p.1 p.2) := by
  let S : Set ((E × ℝ) × E) := {q | dist q.2 q.1.1 < q.1.2}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_dist.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))
      (continuous_snd.comp continuous_fst)).measurableSet
  have heq : (fun p : E × ℝ ↦ η (ball p.1 p.2)) =
      fun p : E × ℝ ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, y) ∂η := by
    funext ⟨x, r⟩
    have hsect : (fun y : E ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x, r), y)) =
        (ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ ball x r
      · rw [indicator_of_mem (show ((x, r), y) ∈ S from mem_ball.mp hy), indicator_of_mem hy]
      · rw [indicator_of_notMem (show ((x, r), y) ∉ S from fun h ↦ hy (mem_ball.mpr h)),
          indicator_of_notMem hy]
    rw [hsect, lintegral_indicator measurableSet_ball, setLIntegral_one]
  rw [heq]
  exact (measurable_const.indicator hS).lintegral_prod_right'

private lemma lintegral_measure_ball_le {η : Measure E} [SFinite η]
    {K : Set E} {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in K, η (ball x r) ∂volume ≤
      volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) * η univ := by
  let S : Set (E × E) := {q | dist q.2 q.1 < r}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_fst))
      continuous_const).measurableSet
  have hmeas : Measurable (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) := measurable_const.indicator hS
  have hrow : ∀ x : E,
      η (ball x r) = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂η := fun x ↦ by
    have hsect : (fun y : E ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        (ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ ball x r
      · rw [indicator_of_mem (show (x, y) ∈ S from mem_ball.mp hy), indicator_of_mem hy]
      · rw [indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hy (mem_ball.mpr h)),
          indicator_of_notMem hy]
    rw [hsect, lintegral_indicator measurableSet_ball, setLIntegral_one]
  have hcol : ∀ y : E,
      ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume = volume (ball y r) := fun y ↦ by
    have hsect : (fun x : E ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        (ball y r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ ball y r
      · rw [indicator_of_mem (show (x, y) ∈ S by rw [mem_ball, dist_comm] at hx; exact hx),
          indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x, y) ∉ S by
            intro h; exact hx (by rw [mem_ball, dist_comm]; exact h)),
          indicator_of_notMem hx]
    rw [hsect, lintegral_indicator measurableSet_ball, setLIntegral_one]
  calc ∫⁻ x in K, η (ball x r) ∂volume
      ≤ ∫⁻ x, η (ball x r) ∂volume := setLIntegral_le_lintegral K _
    _ = ∫⁻ x, (∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂η) ∂volume := lintegral_congr hrow
    _ = ∫⁻ y, (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume) ∂η :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ y, volume (ball y r) ∂η := lintegral_congr hcol
    _ = ∫⁻ _, volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) ∂η :=
        lintegral_congr fun y ↦ volume_ball_eq_mul_rpow y hr
    _ = volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) * η univ :=
        lintegral_const _

private lemma lintegral_rpow_one_div_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hf : Measurable f) {k : ℕ} (hk1 : 1 ≤ k) :
    ∫⁻ x, (f x) ^ ((1 : ℝ) / k) ∂μ ≤
      (μ univ) ^ (1 - (1 : ℝ) / k) * (∫⁻ x, f x ∂μ) ^ ((1 : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hk_eq : k = 1
  · subst hk_eq
    simp only [Nat.cast_one, div_one, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul,
      le_rfl]
  · have hk_gt1 : (1 : ℝ) < k := Nat.one_lt_cast.mpr (by omega)
    have h1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hk_gt1.ne'
    have hconj : Real.HolderConjugate (k : ℝ) ((k : ℝ) / ((k : ℝ) - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨hk_gt1, ?_⟩
      field_simp [hk_pos.ne', h1]; ring
    have hq_inv : (1 : ℝ) / ((k : ℝ) / ((k : ℝ) - 1)) = 1 - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne', h1]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (f := fun x ↦ (f x) ^ ((1 : ℝ) / k)) (g := fun _ ↦ (1 : ℝ≥0∞))
      (hf.pow_const ((1 : ℝ) / k)).aemeasurable measurable_const.aemeasurable
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at hhold
    have hf_pow : ∫⁻ x, ((f x) ^ ((1 : ℝ) / k)) ^ (k : ℝ) ∂μ = ∫⁻ x, f x ∂μ :=
      lintegral_congr fun _ ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hk_pos.ne', ENNReal.rpow_one]
    rw [hf_pow, hq_inv, mul_comm] at hhold
    exact hhold

private lemma lintegral_measure_ball_rpow_le {k : ℕ} (hk1 : 1 ≤ k)
    {η : Measure E} [SFinite η] {K : Set E} {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in K, (η (ball x r)) ^ ((1 : ℝ) / k) ∂volume ≤
      (volume K) ^ (1 - (1 : ℝ) / k) *
        (volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) * η univ) ^
          ((1 : ℝ) / k) := by
  have hmeas_x : Measurable fun x : E ↦ η (ball x r) := by
    let S : Set (E × E) := {q | dist q.2 q.1 < r}
    have hS : MeasurableSet S :=
      (isOpen_lt (continuous_dist.comp (continuous_snd.prodMk continuous_fst))
        continuous_const).measurableSet
    have heq : (fun x : E ↦ η (ball x r)) =
        fun x : E ↦ ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂η := by
      funext x
      have hsect : (fun y : E ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          (ball x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext y
        by_cases hy : y ∈ ball x r
        · rw [indicator_of_mem (show (x, y) ∈ S from mem_ball.mp hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hy (mem_ball.mpr h)),
            indicator_of_notMem hy]
      rw [hsect, lintegral_indicator measurableSet_ball, setLIntegral_one]
    rw [heq]
    exact (measurable_const.indicator hS).lintegral_prod_right'
  have h1 := lintegral_rpow_one_div_le (μ := volume.restrict K) hmeas_x hk1
  rw [Measure.restrict_apply_univ] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow (lintegral_measure_ball_le hr) (by positivity)) zero_le)

public section

/-- **Local $L^1$ Tonelli–Hölder bound for truncated $k$-Hessian Wolff potentials**: for any
`SFinite` measure $\eta$ on $E$, $1 \le k$, set $K$, and $R \ge 0$,
$\int_K \mathcal{W}_{2k/(k+1), k+1, \dim E}^{\eta, R}(x)\,dx \le
|K|^{1 - 1/k} (|B_1(0)|\, \eta(E))^{1/k} R^2 / 2$. -/
theorem lintegral_truncatedWolffPotential_le {k : ℕ} (hk1 : 1 ≤ k)
    {η : Measure E} [SFinite η] {K : Set E} {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in K,
        TauCeti.truncatedWolffPotential η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R x ∂volume ≤
      (volume K) ^ (1 - (1 : ℝ) / k) *
        (volume (ball (0 : E) 1) * η univ) ^ ((1 : ℝ) / k) *
        ENNReal.ofReal (R ^ 2 / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hαp : (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 2 * (k : ℝ) :=
    kHessian_wolff_alpha_mul_p hk1
  have hp1 : ((k : ℝ) + 1) - 1 = k := by ring
  have hprod_meas : Measurable fun p : E × ℝ ↦
      TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
        (Module.finrank ℝ E : ℝ) p.1 p.2 := by
    simp only [TauCeti.wolffIntegrand_def]
    exact ((measurable_measure_ball_prod.mul (by fun_prop)).pow_const _).div (by fun_prop)
  have hrewrite : ∀ x : E, ∀ r ∈ Ioc (0 : ℝ) R,
      TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
        (Module.finrank ℝ E : ℝ) x r =
      (η (ball x r)) ^ ((1 : ℝ) / k) *
        ENNReal.ofReal (r ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k - 1)) :=
    fun x r hr ↦ by
      have hr0 : 0 < r := hr.1
      rw [TauCeti.wolffIntegrand_def, hαp, hp1,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr0 _), ← Real.rpow_mul hr0.le,
        div_eq_mul_inv, mul_assoc, ← ENNReal.ofReal_inv_of_pos hr0,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← Real.rpow_neg_one,
        ← Real.rpow_add hr0]
      congr 3; ring
  have hr_exp : ∀ r : ℝ, 0 < r →
      (volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) * η univ) ^
          ((1 : ℝ) / k) *
        ENNReal.ofReal (r ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k - 1)) =
      (volume (ball (0 : E) 1) * η univ) ^ ((1 : ℝ) / k) * ENNReal.ofReal r :=
    fun r hr ↦ by
      rw [mul_right_comm (volume (ball (0 : E) 1)) _ (η univ),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
      congr 2
      have hexp : (Module.finrank ℝ E : ℝ) * (1 / (k : ℝ)) +
          ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / (k : ℝ) - 1) = 1 := by
        field_simp [hk_pos.ne']; ring
      rw [hexp, Real.rpow_one]
  have hint_r : ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal r ∂volume = ENNReal.ofReal (R ^ 2 / 2) := by
    have hI : IntegrableOn (fun r : ℝ ↦ r) (Ioc 0 R) volume :=
      continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun r : ℝ ↦ r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, ← intervalIntegral.integral_of_le hR,
      integral_id]
    congr 1; ring
  calc ∫⁻ x in K,
        TauCeti.truncatedWolffPotential η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R x ∂volume
      = ∫⁻ x in K,
          (∫⁻ r in Ioc (0 : ℝ) R,
            TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
              (Module.finrank ℝ E : ℝ) x r ∂volume) ∂volume := by
        simp only [TauCeti.truncatedWolffPotential_def]
    _ = ∫⁻ r in Ioc (0 : ℝ) R,
          (∫⁻ x in K,
            TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
              (Module.finrank ℝ E : ℝ) x r ∂volume) ∂volume :=
        lintegral_lintegral_swap hprod_meas.aemeasurable
    _ ≤ ∫⁻ r in Ioc (0 : ℝ) R,
          ((volume K) ^ (1 - (1 : ℝ) / k) *
            (volume (ball (0 : E) 1) * η univ) ^ ((1 : ℝ) / k) *
            ENNReal.ofReal r) ∂volume := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
        have hcongr : ∫⁻ x in K,
              TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
                (Module.finrank ℝ E : ℝ) x r ∂volume =
            (∫⁻ x in K, (η (ball x r)) ^ ((1 : ℝ) / k) ∂volume) *
              ENNReal.ofReal (r ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k - 1)) := by
          rw [lintegral_congr fun x ↦ hrewrite x r hr,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        rw [hcongr]
        calc (∫⁻ x in K, (η (ball x r)) ^ ((1 : ℝ) / k) ∂volume) *
              ENNReal.ofReal (r ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k - 1))
            ≤ ((volume K) ^ (1 - (1 : ℝ) / k) *
                (volume (ball (0 : E) 1) * ENNReal.ofReal (r ^ (Module.finrank ℝ E : ℝ)) *
                  η univ) ^ ((1 : ℝ) / k)) *
              ENNReal.ofReal (r ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k - 1)) :=
              mul_le_mul_of_nonneg_right (lintegral_measure_ball_rpow_le hk1 hr.1) zero_le
          _ = (volume K) ^ (1 - (1 : ℝ) / k) *
                (volume (ball (0 : E) 1) * η univ) ^ ((1 : ℝ) / k) *
                ENNReal.ofReal r := by
              rw [mul_assoc, hr_exp r hr.1, ← mul_assoc]
    _ = (volume K) ^ (1 - (1 : ℝ) / k) *
          (volume (ball (0 : E) 1) * η univ) ^ ((1 : ℝ) / k) *
          ENNReal.ofReal (R ^ 2 / 2) := by
        rw [lintegral_const_mul _ ENNReal.continuous_ofReal.measurable, hint_r]

/-- Pointwise truncated Wolff potential upper bound at $x \in E$ for any finite measure $\eta$
locally bounded by $C_0\,dx$ on balls $B_r(x)$ ($r \in (0, \delta]$). -/
theorem truncatedWolffPotential_le_of_local_le_smul {k : ℕ} (hk1 : 1 ≤ k)
    {η : Measure E} {x : E} {C₀ δ R Mtot : ℝ}
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hMtot : 0 ≤ Mtot)
    (hloc : ∀ r ∈ Ioc 0 δ, η (ball x r) ≤ ENNReal.ofReal C₀ * volume (ball x r))
    (htot : η univ ≤ ENNReal.ofReal Mtot) :
    TauCeti.truncatedWolffPotential η
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R x ≤
      ENNReal.ofReal
        ((C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) * ((k : ℝ) / (2 * (k : ℝ))) *
          δ ^ ((2 * (k : ℝ)) / k) +
        (Mtot * max (δ ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)))
          ((max R δ) ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)))) ^ ((1 : ℝ) / k) /
          δ * (max R δ - δ)) := by
  let R' : ℝ := max R δ
  have hR_le : R ≤ R' := le_max_left R δ
  have hδ_le : δ ≤ R' := le_max_right R δ
  have hω_pos : 0 < volume.real (ball (0 : E) 1) := unitBall_vol_pos
  have hp : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
  have hαp : (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 2 * (k : ℝ) :=
    kHessian_wolff_alpha_mul_p hk1
  have hp1 : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  have hsmall : TauCeti.truncatedWolffPotential η
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) δ x ≤
      ENNReal.ofReal ((C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) *
        ((k : ℝ) / (2 * (k : ℝ))) * δ ^ ((2 * (k : ℝ)) / k)) := by
    have hσ : (Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) <
        (Module.finrank ℝ E : ℝ) := by
      rw [hαp]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      linarith
    have hball : ∀ r ∈ Ioc (0 : ℝ) δ,
        η (ball x r) ≤
          ENNReal.ofReal ((C₀ * volume.real (ball (0 : E) 1)) * r ^ (Module.finrank ℝ E : ℝ)) :=
      fun r hr ↦ by
        calc η (ball x r)
            ≤ ENNReal.ofReal C₀ * volume (ball x r) := hloc r hr
          _ = ENNReal.ofReal
                ((C₀ * volume.real (ball (0 : E) 1)) * r ^ (Module.finrank ℝ E : ℝ)) := by
              rw [volume_ball_eq_ofReal_rpow x hr.1, ← ENNReal.ofReal_mul hC₀, mul_assoc]
    have hbound := TauCeti.truncatedWolffPotential_le_of_measure_ball_le hp hδ hσ
      (mul_nonneg hC₀ hω_pos.le) hball
    have heq1 : (Module.finrank ℝ E : ℝ) -
        ((Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1)) =
        2 * (k : ℝ) := by
      rw [hαp]; ring
    simpa only [hp1, heq1] using hbound
  let Pmax : ℝ := max (δ ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)))
    (R' ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)))
  have hPmax_nn : 0 ≤ Pmax := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
  have htail_pt : ∀ r ∈ Ioc δ R',
      TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
        (Module.finrank ℝ E : ℝ) x r ≤
      ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ) := fun r hr ↦ by
    have hr_pos : 0 < r := hδ.trans hr.1
    have hr_pow : r ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) ≤ Pmax := by
      by_cases hexp : 0 ≤ 2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)
      · exact (Real.rpow_le_rpow hr_pos.le hr.2 hexp).trans (le_max_right _ _)
      · push Not at hexp
        exact (Real.rpow_le_rpow_of_nonpos hδ hr.1.le hexp.le).trans (le_max_left _ _)
    rw [TauCeti.wolffIntegrand_def, hαp, hp1]
    calc (η (ball x r) * ENNReal.ofReal (r ^ (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)))) ^
            ((1 : ℝ) / k) / ENNReal.ofReal r
        ≤ (ENNReal.ofReal Mtot * ENNReal.ofReal Pmax) ^ ((1 : ℝ) / k) / ENNReal.ofReal δ := by
          refine ENNReal.div_le_div
            (ENNReal.rpow_le_rpow
              (mul_le_mul ((measure_mono (subset_univ _)).trans htot)
                (ENNReal.ofReal_le_ofReal hr_pow) zero_le zero_le) (by positivity))
            (ENNReal.ofReal_le_ofReal hr.1.le)
      _ = ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ) := by
          rw [← ENNReal.ofReal_mul hMtot,
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hMtot hPmax_nn) (by positivity),
            ENNReal.ofReal_div_of_pos hδ]
  have htail : ∫⁻ r in Ioc δ R',
        TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
          (Module.finrank ℝ E : ℝ) x r ∂volume ≤
      ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ * (R' - δ)) := by
    have hcoeff_nn : 0 ≤ (Mtot * Pmax) ^ ((1 : ℝ) / k) / δ :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg hMtot hPmax_nn) _) hδ.le
    calc ∫⁻ r in Ioc δ R',
          TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
            (Module.finrank ℝ E : ℝ) x r ∂volume
        ≤ ∫⁻ _ in Ioc δ R', ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc htail_pt
      _ = ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ * (R' - δ)) := by
          rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hcoeff_nn]
  have hsplit : Ioc (0 : ℝ) R' = Ioc 0 δ ∪ Ioc δ R' := (Ioc_union_Ioc_eq_Ioc hδ.le hδ_le).symm
  have hterm1_nn : 0 ≤ (C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) *
      ((k : ℝ) / (2 * (k : ℝ))) * δ ^ ((2 * (k : ℝ)) / k) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC₀ hω_pos.le) _) (by positivity))
      (Real.rpow_nonneg hδ.le _)
  calc TauCeti.truncatedWolffPotential η
        (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R x
      ≤ TauCeti.truncatedWolffPotential η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R' x :=
        TauCeti.truncatedWolffPotential_mono_radius _ _ _ _ hR_le x
    _ = TauCeti.truncatedWolffPotential η
          (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) δ x +
        ∫⁻ r in Ioc δ R',
          TauCeti.wolffIntegrand η (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1)
            (Module.finrank ℝ E : ℝ) x r ∂volume := by
        simp only [TauCeti.truncatedWolffPotential_def]
        rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    _ ≤ ENNReal.ofReal ((C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) *
          ((k : ℝ) / (2 * (k : ℝ))) * δ ^ ((2 * (k : ℝ)) / k)) +
        ENNReal.ofReal ((Mtot * Pmax) ^ ((1 : ℝ) / k) / δ * (R' - δ)) :=
        add_le_add hsmall htail
    _ = ENNReal.ofReal
          ((C₀ * volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / k) * ((k : ℝ) / (2 * (k : ℝ))) *
            δ ^ ((2 * (k : ℝ)) / k) +
          (Mtot * Pmax) ^ ((1 : ℝ) / k) / δ * (R' - δ)) :=
        (ENNReal.ofReal_add hterm1_nn
          (mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_nonneg hMtot hPmax_nn) _) hδ.le)
            (sub_nonneg.mpr hδ_le))).symm

/-- **Uniform $L^\infty$ truncated Wolff potential bound for $L^s(\Omega)$ densities**: for
$1 \le k$, $R > 0$, $s \ge 1$, and $s > \dim E / (2k)$, there exists $C_W \ge 0$ depending only on
$E, k, s, R$ such that for every measurable $\Omega \subseteq E$, nonnegative $g \in L^s(\Omega)$,
and $x \in E$,
$\mathcal{W}_{2k/(k+1), k+1, \dim E}^{(g\,dx)|_\Omega, R}(x) \le C_W \|g\|_{L^s(\Omega)}^{1/k}$. -/
theorem truncatedWolffPotential_withDensity_le_of_memLp {k : ℕ} (hk1 : 1 ≤ k)
    {s R : ℝ} (hs1 : 1 ≤ s) (hs : (Module.finrank ℝ E : ℝ) / (2 * (k : ℝ)) < s) (hR : 0 < R) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧
      ∀ (Ω : Set E), MeasurableSet Ω →
        ∀ (g : E → ℝ), (∀ y ∈ Ω, 0 ≤ g y) →
          MemLp g (ENNReal.ofReal s) (volume.restrict Ω) →
          ∀ x : E,
            TauCeti.truncatedWolffPotential
                ((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).restrict Ω)
                (2 * (k : ℝ) / ((k : ℝ) + 1)) ((k : ℝ) + 1) (Module.finrank ℝ E : ℝ) R x ≤
              ENNReal.ofReal
                (C_W * ((eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal) ^
                  ((1 : ℝ) / k)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp : (1 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hk1]
  have hαp : (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = 2 * (k : ℝ) :=
    kHessian_wolff_alpha_mul_p hk1
  have hp1 : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_ofReal_ne0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs_pos).ne'
  by_cases hs_eq : s = 1
  · subst hs_eq
    have hN_lt : (Module.finrank ℝ E : ℝ) < 2 * (k : ℝ) := by
      rwa [div_lt_one (by positivity)] at hs
    have hdiff_pos : 0 < 2 * (k : ℝ) - (Module.finrank ℝ E : ℝ) := sub_pos.mpr hN_lt
    let C_W : ℝ := ((k : ℝ) / (2 * (k : ℝ) - (Module.finrank ℝ E : ℝ))) *
      R ^ ((2 * (k : ℝ) - (Module.finrank ℝ E : ℝ)) / k)
    refine ⟨C_W, by positivity, fun Ω hΩm g hg_nn hg_lp x ↦ ?_⟩
    set M : ℝ := (eLpNorm g (ENNReal.ofReal 1) (volume.restrict Ω)).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hball : ∀ r ∈ Ioc (0 : ℝ) R,
        ((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).restrict Ω) (ball x r) ≤
          ENNReal.ofReal (M * r ^ (0 : ℝ)) := fun r _ ↦ by
      rw [Real.rpow_zero, mul_one, Measure.restrict_apply measurableSet_ball,
        withDensity_apply _ (measurableSet_ball.inter hΩm)]
      have hle_tot : ∫⁻ y in ball x r ∩ Ω, ENNReal.ofReal (g y) ∂volume ≤
          eLpNorm g (ENNReal.ofReal 1) (volume.restrict Ω) := by
        rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hg_lp.aestronglyMeasurable]
        calc ∫⁻ y in ball x r ∩ Ω, ENNReal.ofReal (g y) ∂volume
            ≤ ∫⁻ y in Ω, ENNReal.ofReal (g y) ∂volume :=
              lintegral_mono_set inter_subset_right
          _ = ∫⁻ y in Ω, ‖g y‖ₑ ∂volume := by
              refine setLIntegral_congr_fun hΩm fun y hy ↦ ?_
              rw [Real.eNorm_eq_ofReal (hg_nn y hy)]
      exact hle_tot.trans_eq (ENNReal.ofReal_toReal hg_lp.ne).symm
    have hσ : (Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) <
        (0 : ℝ) := by
      rw [hαp]; linarith
    have hbound := TauCeti.truncatedWolffPotential_le_of_measure_ball_le hp hR hσ hM_nn hball
    have heq1 : (0 : ℝ) -
        ((Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1)) =
        2 * (k : ℝ) - (Module.finrank ℝ E : ℝ) := by rw [hαp]; ring
    rw [hp1, heq1] at hbound
    exact hbound.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C_W]; ring))
  · have hs_gt1 : 1 < s := lt_of_le_of_ne hs1 (Ne.symm hs_eq)
    let s' : ℝ := s / (s - 1)
    have hs'_pos : 0 < s' := div_pos hs_pos (sub_pos.mpr hs_gt1)
    have hconj : Real.HolderConjugate s s' := by
      refine Real.holderConjugate_iff.mpr ⟨hs_gt1, ?_⟩
      dsimp only [s']
      have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_gt1.ne'
      field_simp [hs_pos.ne', h1]; ring
    let σ : ℝ := (Module.finrank ℝ E : ℝ) / s'
    have hσ_gt : (Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) < σ := by
      rw [hαp]
      have h1 : σ = (Module.finrank ℝ E : ℝ) * (1 - 1 / s) := by
        dsimp only [σ, s']
        have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_gt1.ne'
        field_simp [hs_pos.ne', hne]
      have h2 : (Module.finrank ℝ E : ℝ) / s < 2 * (k : ℝ) := by
        rw [div_lt_iff₀ hs_pos]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp hs
        linarith
      rw [h1, mul_sub, mul_one, mul_one_div]; linarith
    have hgap_pos : 0 < σ -
        ((Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1)) :=
      sub_pos.mpr hσ_gt
    let ωs : ℝ := (volume.real (ball (0 : E) 1)) ^ ((1 : ℝ) / s')
    have hωs_nn : 0 ≤ ωs := Real.rpow_nonneg unitBall_vol_pos.le _
    let C_W : ℝ := ωs ^ ((1 : ℝ) / k) *
      ((k : ℝ) /
        (σ - ((Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1)))) *
      R ^ ((σ -
        ((Module.finrank ℝ E : ℝ) - (2 * (k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1))) / k)
    refine ⟨C_W, by positivity, fun Ω hΩm g hg_nn hg_lp x ↦ ?_⟩
    set L : ℝ := (eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω)).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hg_aem : AEMeasurable (fun y : E ↦ ENNReal.ofReal (g y)) (volume.restrict Ω) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_lp.aemeasurable
    have hLp_eq : (∫⁻ y in Ω, (ENNReal.ofReal (g y)) ^ s ∂volume) ^ (1 / s) =
        eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs_ofReal_ne0 ENNReal.ofReal_ne_top
        hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hs_pos.le]
      congr 1
      refine setLIntegral_congr_fun hΩm fun y hy ↦ ?_
      rw [Real.eNorm_eq_ofReal (hg_nn y hy)]
    have hball : ∀ r ∈ Ioc (0 : ℝ) R,
        ((volume.withDensity fun y ↦ ENNReal.ofReal (g y)).restrict Ω) (ball x r) ≤
          ENNReal.ofReal ((L * ωs) * r ^ σ) := fun r hr ↦ by
      have hr_pos : 0 < r := hr.1
      rw [Measure.restrict_apply measurableSet_ball,
        withDensity_apply _ (measurableSet_ball.inter hΩm),
        ← Measure.restrict_restrict measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      have hind_eq : (ball x r).indicator (fun y ↦ ENNReal.ofReal (g y)) =
          fun y ↦ ENNReal.ofReal (g y) * (ball x r).indicator (1 : E → ℝ≥0∞) y := by
        funext y
        by_cases hy : y ∈ ball x r
        · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
      rw [hind_eq]
      dsimp only
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) hconj
        (g := (ball x r).indicator (1 : E → ℝ≥0∞)) hg_aem
        (measurable_const.indicator measurableSet_ball).aemeasurable
      have hind_rpow : (fun y : E ↦ ((ball x r).indicator (1 : E → ℝ≥0∞) y) ^ s') =
          (ball x r).indicator (1 : E → ℝ≥0∞) := by
        funext y
        by_cases hy : y ∈ ball x r
        · rw [indicator_of_mem hy, Pi.one_apply, ENNReal.one_rpow]
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hs'_pos]
      simp only [Pi.mul_apply] at hhold
      rw [hLp_eq, hind_rpow, lintegral_indicator measurableSet_ball] at hhold
      simp only [Pi.one_apply, setLIntegral_one] at hhold
      have hvol_le : ((volume.restrict Ω) (ball x r)) ^ (1 / s') ≤
          ENNReal.ofReal (ωs * r ^ σ) := by
        have h1 : (volume.restrict Ω) (ball x r) ≤ volume (ball x r) :=
          Measure.restrict_le_self (ball x r)
        calc ((volume.restrict Ω) (ball x r)) ^ (1 / s')
            ≤ (volume (ball x r)) ^ (1 / s') := ENNReal.rpow_le_rpow h1 (by positivity)
          _ = (ENNReal.ofReal (volume.real (ball (0 : E) 1) *
                r ^ (Module.finrank ℝ E : ℝ))) ^ (1 / s') := by
              rw [volume_ball_eq_ofReal_rpow x hr_pos]
          _ = ENNReal.ofReal ((volume.real (ball (0 : E) 1) *
                r ^ (Module.finrank ℝ E : ℝ)) ^ (1 / s')) :=
              ENNReal.ofReal_rpow_of_nonneg (mul_nonneg unitBall_vol_pos.le
                (Real.rpow_nonneg hr_pos.le _)) (by positivity)
          _ = ENNReal.ofReal (ωs * r ^ σ) := by
              congr 1
              rw [Real.mul_rpow unitBall_vol_pos.le (Real.rpow_nonneg hr_pos.le _),
                ← Real.rpow_mul hr_pos.le, mul_one_div]
      calc ∫⁻ y in Ω, ENNReal.ofReal (g y) * (ball x r).indicator (1 : E → ℝ≥0∞) y ∂volume
          ≤ eLpNorm g (ENNReal.ofReal s) (volume.restrict Ω) *
              ((volume.restrict Ω) (ball x r)) ^ (1 / s') := hhold
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal (ωs * r ^ σ) := by
            rw [ENNReal.ofReal_toReal hg_lp.ne]
            exact mul_le_mul_of_nonneg_left hvol_le zero_le
        _ = ENNReal.ofReal ((L * ωs) * r ^ σ) := by
            rw [← ENNReal.ofReal_mul hL_nn, mul_assoc]
    have hbound := TauCeti.truncatedWolffPotential_le_of_measure_ball_le hp hR hσ_gt
      (mul_nonneg hL_nn hωs_nn) hball
    rw [hp1] at hbound
    refine hbound.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [Real.mul_rpow hL_nn hωs_nn]
    dsimp only [C_W]; ring

end

end KHessianWolff

/-! ### 2. Radial Mollifier and Mollification of Finite Borel Measures on `Ω` -/

private def radialBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - t ^ 2))

private lemma radialBump_nonneg (t : ℝ) : 0 ≤ radialBump t :=
  Real.smoothTransition.nonneg _

private lemma radialBump_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) :
    radialBump t = 1 := by
  unfold radialBump
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : t ^ 2 ≤ 1 / 4 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  linarith

private lemma radialBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    radialBump t = 0 := by
  unfold radialBump
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ t ^ 2 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  linarith

private lemma contDiff_radialBump : ContDiff ℝ (⊤ : ℕ∞) radialBump := by
  unfold radialBump
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

private lemma continuous_radialBump_norm {E : Type*} [NormedAddCommGroup E] :
    Continuous (fun x : E ↦ radialBump ‖x‖) :=
  contDiff_radialBump.continuous.comp continuous_norm

private lemma hasCompactSupport_radialBump_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasCompactSupport (fun x : E ↦ radialBump ‖x‖) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hx (radialBump_eq_zero_of_one_le_abs
    (by rw [abs_of_nonneg (norm_nonneg x)]; exact hnot.le))

private def radialBumpIntegral (E : Type*) [NormedAddCommGroup E] [MeasureSpace E] : ℝ :=
  ∫ y : E, Real.smoothTransition (2 * (1 - ‖y‖ ^ 2))

section RadialMollifierDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

public section

/-- Standard compactly supported radial mollifier of radius $\varepsilon > 0$ on a
finite-dimensional normed space $E$ equipped with a Haar measure. -/
def radialMollifier (ε : ℝ) (x : E) : ℝ :=
  (radialBumpIntegral E)⁻¹ * ε⁻¹ ^ Module.finrank ℝ E * radialBump ‖ε⁻¹ • x‖

/-- Symmetry of `radialMollifier`: $\rho_\varepsilon(-x) = \rho_\varepsilon(x)$. -/
theorem radialMollifier_neg (ε : ℝ) (x : E) :
    radialMollifier ε (-x) = radialMollifier ε x := by
  simp only [radialMollifier, smul_neg, norm_neg]

/-- Support vanishing of `radialMollifier`: $\rho_\varepsilon(x) = 0$ whenever
$\varepsilon \le \|x\|$. -/
theorem radialMollifier_eq_zero_of_le_norm {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) :
    radialMollifier ε x = 0 := by
  unfold radialMollifier
  have hnorm : 1 ≤ |‖ε⁻¹ • x‖| := by
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      inv_mul_eq_div, one_le_div hε]
    exact hx
  rw [radialBump_eq_zero_of_one_le_abs hnorm, mul_zero]

/-- Continuity of `radialMollifier ε` for every $\varepsilon \in \mathbb{R}$. -/
theorem continuous_radialMollifier (ε : ℝ) : Continuous (radialMollifier (E := E) ε) := by
  unfold radialMollifier
  exact continuous_const.mul
    (continuous_radialBump_norm.comp (continuous_const.smul continuous_id))

/-- Radial mollification $x \mapsto \int_\Omega \rho_\varepsilon(x - y)\,d\nu(y)$ of a Borel
measure $\nu$ restricted to $\Omega$. -/
def measureMollify (Ω : Set E) (ν : Measure E) (ε : ℝ) (x : E) : ℝ :=
  ∫ y in Ω, radialMollifier ε (x - y) ∂ν

/-- Definitional unfolding of `measureMollify`. -/
theorem measureMollify_def (Ω : Set E) (ν : Measure E) (ε : ℝ) (x : E) :
    measureMollify Ω ν ε x = ∫ y in Ω, radialMollifier ε (x - y) ∂ν := by rfl

end

section
variable [FiniteDimensional ℝ E]

public section

/-- Compact support of `radialMollifier ε` for $\varepsilon > 0$. -/
theorem hasCompactSupport_radialMollifier {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialMollifier (E := E) ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hx (radialMollifier_eq_zero_of_le_norm hε hnot.le)

end

end

end RadialMollifierDefs

section KHessianWolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma radialBumpIntegral_pos : 0 < radialBumpIntegral E := by
  unfold radialBumpIntegral
  have heq : (fun y : E ↦ Real.smoothTransition (2 * (1 - ‖y‖ ^ 2))) =
      fun y : E ↦ radialBump ‖y‖ := rfl
  rw [heq]
  have hne : radialBump ‖(0 : E)‖ ≠ 0 := by
    rw [norm_zero, radialBump_eq_one_of_abs_le_half (by norm_num)]
    exact one_ne_zero
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    continuous_radialBump_norm hasCompactSupport_radialBump_norm
    (fun y ↦ radialBump_nonneg ‖y‖) hne

public section

/-- Nonnegativity of `radialMollifier ε x` for $\varepsilon > 0$. -/
theorem radialMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ radialMollifier ε x := by
  unfold radialMollifier
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr radialBumpIntegral_pos.le)
    (pow_nonneg (inv_nonneg.mpr hε.le) _)) (radialBump_nonneg _)

/-- Unit integral normalization $\int_E \rho_\varepsilon(x)\,dx = 1$ for $\varepsilon > 0$. -/
theorem integral_radialMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, radialMollifier ε x = 1 := by
  unfold radialMollifier
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y : E ↦ radialBump ‖y‖) hε.le,
    smul_eq_mul]
  change (radialBumpIntegral E)⁻¹ * ε⁻¹ ^ Module.finrank ℝ E *
    (ε ^ Module.finrank ℝ E * radialBumpIntegral E) = 1
  have hI : radialBumpIntegral E ≠ 0 := radialBumpIntegral_pos.ne'
  have hεp : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hε.ne'
  rw [inv_pow]
  field_simp [hI, hεp]

/-- Smoothness ($C^\infty$) of `radialMollifier ε` when $E$ is an inner product space. -/
theorem contDiff_radialMollifier {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasureSpace F] (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier (E := F) ε) := by
  unfold radialMollifier radialBump
  exact contDiff_const.mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul
        (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul ε⁻¹)))))

end

private lemma exists_lipschitz_radialMollifier {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E,
      |radialMollifier ε x - radialMollifier ε y| ≤ L * ‖x - y‖ := by
  have hfd_cont : Continuous (fderiv ℝ radialBump) :=
    contDiff_radialBump.continuous_fderiv (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  set L₀ : ℝ := max M₀ 0
  have hL₀_nn : 0 ≤ L₀ := le_max_right _ _
  have hbound : ∀ z : ℝ, ‖fderiv ℝ radialBump z‖ ≤ L₀ := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℝ) 2
    · exact (hM₀ z hz).trans (le_max_left _ _)
    · have hzero : fderiv ℝ radialBump z = 0 := by
        have hloc : radialBump =ᶠ[𝓝 z] Function.const ℝ (0 : ℝ) := by
          have hgt : 2 < |z| := by
            simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] using hz
          refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self one_pos))
            fun w hw ↦ ?_
          have hwc : 1 ≤ |w| := by
            have hwz : |w - z| < 1 := by
              simpa only [mem_ball, Real.dist_eq] using hw
            have htri : |z| ≤ |w - z| + |w| := by
              calc |z| = |-(w - z) + w| := by ring_nf
                _ ≤ |-(w - z)| + |w| := abs_add_le _ _
                _ = |w - z| + |w| := by rw [abs_neg]
            linarith
          exact radialBump_eq_zero_of_one_le_abs hwc
        rw [hloc.fderiv_eq, fderiv_const]
        rfl
      rw [hzero, norm_zero]
      exact le_max_right _ _
  have hdiff : ∀ z ∈ (univ : Set ℝ), DifferentiableAt ℝ radialBump z := fun z _ ↦
    contDiff_radialBump.differentiable (by simp) z
  have hbump_lip : ∀ s t : ℝ, |radialBump s - radialBump t| ≤ L₀ * |s - t| := fun s t ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z _ ↦ hbound z)
        (mem_univ t) (mem_univ s)
  set c : ℝ := (radialBumpIntegral E)⁻¹ * ε⁻¹ ^ Module.finrank ℝ E
  have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr radialBumpIntegral_pos.le)
    (pow_nonneg (inv_nonneg.mpr hε.le) _)
  refine ⟨c * (L₀ * ε⁻¹), by positivity, fun x y ↦ ?_⟩
  unfold radialMollifier
  change |c * radialBump ‖ε⁻¹ • x‖ - c * radialBump ‖ε⁻¹ • y‖| ≤ c * (L₀ * ε⁻¹) * ‖x - y‖
  rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn]
  calc c * |radialBump ‖ε⁻¹ • x‖ - radialBump ‖ε⁻¹ • y‖|
      ≤ c * (L₀ * |‖ε⁻¹ • x‖ - ‖ε⁻¹ • y‖|) :=
        mul_le_mul_of_nonneg_left (hbump_lip _ _) hc_nn
    _ ≤ c * (L₀ * ‖ε⁻¹ • x - ε⁻¹ • y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hL₀_nn) hc_nn
    _ = c * (L₀ * ε⁻¹) * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        ring

public section

/-- Nonnegativity of `measureMollify` for $\varepsilon > 0$. -/
theorem measureMollify_nonneg {Ω : Set E} {ν : Measure E} {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ measureMollify Ω ν ε x :=
  integral_nonneg fun y ↦ radialMollifier_nonneg hε (x - y)

end

omit [(volume : Measure E).IsAddHaarMeasure] in
private lemma integrable_radialMollifier_sub_measure {Ω : Set E} {ν : Measure E}
    (hν : ν Ω < ⊤) {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun y : E ↦ radialMollifier ε (x - y)) (ν.restrict Ω) := by
  have _ : IsFiniteMeasure (ν.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨M, hM⟩ := (continuous_radialMollifier (E := E) ε).bounded_above_of_compact_support
    (hasCompactSupport_radialMollifier hε)
  refine (integrable_const (max M 0)).mono'
    ((continuous_radialMollifier ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hM (x - y)).trans (le_max_left M 0)

private def radialConv (ε : ℝ) (φ : E → ℝ) (y : E) : ℝ :=
  ∫ z : E, radialMollifier ε z * φ (y - z)

private lemma continuous_radialConv {ε : ℝ} (hε : 0 < ε) (φ : C_c(E, ℝ)) :
    Continuous (radialConv ε φ) := by
  obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set M : ℝ := max M₀ 0
  have hφ_le : ∀ x, |φ x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hr_int : Integrable (radialMollifier (E := E) ε) volume :=
    (continuous_radialMollifier ε).integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier hε)
  refine continuous_of_dominated (bound := fun z ↦ radialMollifier ε z * M)
    (fun y ↦ ((continuous_radialMollifier ε).mul
      (φ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun z ↦ ?_) (hr_int.mul_const M)
    (Eventually.of_forall fun z ↦
      continuous_const.mul (φ.continuous.comp (continuous_id.sub continuous_const)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialMollifier_nonneg hε z)]
  exact mul_le_mul_of_nonneg_left (hφ_le _) (radialMollifier_nonneg hε z)

private lemma tendsto_radialConv_of_continuous {φ : C_c(E, ℝ)} (y : E) :
    Tendsto (fun ε : ℝ ↦ radialConv ε φ y) (𝓝[>] 0) (𝓝 (φ y)) := by
  obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set M : ℝ := max M₀ 0
  have hφ_le : ∀ x, |φ x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt (η / 2)
    (half_pos hη)
  refine ⟨δ, hδ, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_ltδ : ε < δ := by simpa [Real.dist_eq, abs_of_pos hε0] using hε_lt
  rw [Real.dist_eq, radialConv]
  have h1 : φ y = ∫ z : E, radialMollifier ε z * φ y := by
    rw [integral_mul_const, integral_radialMollifier hε0, one_mul]
  have hint_r : Integrable (radialMollifier (E := E) ε) :=
    (continuous_radialMollifier ε).integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier hε0)
  have hint_f : Integrable (fun z : E ↦ radialMollifier ε z * φ (y - z)) :=
    (hint_r.norm.const_mul M).mono'
      ((continuous_radialMollifier ε).aestronglyMeasurable.mul
        (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul, mul_comm M, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hφ_le _) (abs_nonneg _))
  have hint_c : Integrable (fun z : E ↦ radialMollifier ε z * φ y) := hint_r.mul_const (φ y)
  rw [h1, ← integral_sub hint_f hint_c]
  have hsub_eq : (fun z : E ↦ radialMollifier ε z * φ (y - z) - radialMollifier ε z * φ y) =
      fun z : E ↦ radialMollifier ε z * (φ (y - z) - φ y) := funext fun z ↦ by ring
  rw [hsub_eq]
  have hpt : ∀ z : E, ‖radialMollifier ε z * (φ (y - z) - φ y)‖ ≤
      radialMollifier ε z * (η / 2) := fun z ↦ by
    by_cases hz : ‖z‖ < ε
    · rw [norm_mul, Real.norm_of_nonneg (radialMollifier_nonneg hε0 z), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (radialMollifier_nonneg hε0 z)
      have hd : dist (y - z) y < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz.trans hε_ltδ
      have hlt : |φ (y - z) - φ y| < η / 2 := by simpa [Real.dist_eq] using hδ_cont hd
      exact hlt.le
    · rw [radialMollifier_eq_zero_of_le_norm hε0 (not_lt.mp hz), zero_mul, norm_zero, zero_mul]
  have hnorm_le : |∫ z : E, radialMollifier ε z * (φ (y - z) - φ y)| ≤ η / 2 := by
    calc |∫ z : E, radialMollifier ε z * (φ (y - z) - φ y)|
        ≤ ∫ z : E, ‖radialMollifier ε z * (φ (y - z) - φ y)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z : E ↦ radialMollifier ε z * (φ (y - z) - φ y))
      _ ≤ ∫ z : E, radialMollifier ε z * (η / 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_r.mul_const (η / 2)) (Eventually.of_forall hpt)
      _ = η / 2 := by rw [integral_mul_const, integral_radialMollifier hε0, one_mul]
  linarith

public section

/-- Continuity of `measureMollify Ω ν ε` whenever $\nu(\Omega) < \infty$ and $\varepsilon > 0$. -/
theorem continuous_measureMollify {Ω : Set E} {ν : Measure E}
    (hν : ν Ω < ⊤) {ε : ℝ} (hε : 0 < ε) :
    Continuous (measureMollify Ω ν ε) := by
  obtain ⟨L, _, hL⟩ := exists_lipschitz_radialMollifier (E := E) hε
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun η hη ↦ ?_
  set C : ℝ := L * (ν Ω).toReal + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨η / C, div_pos hη hC_pos, fun x hx ↦ ?_⟩
  have hsub : measureMollify Ω ν ε x - measureMollify Ω ν ε x₀ =
      ∫ y in Ω, (radialMollifier ε (x - y) - radialMollifier ε (x₀ - y)) ∂ν :=
    (integral_sub (integrable_radialMollifier_sub_measure hν hε x)
      (integrable_radialMollifier_sub_measure hν hε x₀)).symm
  have _ : IsFiniteMeasure (ν.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [Real.dist_eq, hsub]
  have hnorm : |∫ y in Ω, (radialMollifier ε (x - y) - radialMollifier ε (x₀ - y)) ∂ν| ≤
      L * ‖x - x₀‖ * (ν Ω).toReal := by
    calc |∫ y in Ω, (radialMollifier ε (x - y) - radialMollifier ε (x₀ - y)) ∂ν|
        ≤ ∫ y in Ω, |radialMollifier ε (x - y) - radialMollifier ε (x₀ - y)| ∂ν := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun y ↦ radialMollifier ε (x - y) - radialMollifier ε (x₀ - y))
      _ ≤ ∫ _ in Ω, (L * ‖x - x₀‖) ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
          have h1 := hL (x - y) (x₀ - y)
          rwa [show (x - y) - (x₀ - y) = x - x₀ by abel] at h1
      _ = L * ‖x - x₀‖ * (ν Ω).toReal := by
          rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  have hdist : ‖x - x₀‖ < η / C := by rwa [← dist_eq_norm]
  have hle : L * ‖x - x₀‖ * (ν Ω).toReal ≤ C * ‖x - x₀‖ := by
    have : L * (ν Ω).toReal ≤ C := by dsimp only [C]; linarith
    nlinarith [norm_nonneg (x - x₀)]
  have hlt : C * ‖x - x₀‖ < η := by
    calc C * ‖x - x₀‖ < C * (η / C) := mul_lt_mul_of_pos_left hdist hC_pos
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  linarith

/-- Total mass contraction: the mollified density measure on $\Omega$ has total mass at most
$\nu(\Omega)$. -/
theorem withDensity_measureMollify_mass_le {Ω : Set E} {ν : Measure E}
    (hν : ν Ω < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (measureMollify Ω ν ε x)).restrict Ω) univ ≤
      ν Ω := by
  have _ : IsFiniteMeasure (ν.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hprod_meas : Measurable fun p : E × E ↦
      ENNReal.ofReal (radialMollifier ε (p.1 - p.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_radialMollifier ε).measurable.comp (measurable_fst.sub measurable_snd))
  have hr_int : Integrable (radialMollifier (E := E) ε) volume :=
    (continuous_radialMollifier ε).integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier hε)
  have hr_lint : ∫⁻ z : E, ENNReal.ofReal (radialMollifier ε z) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hr_int
      (Eventually.of_forall (radialMollifier_nonneg (E := E) hε)),
      integral_radialMollifier hε, ENNReal.ofReal_one]
  rw [Measure.restrict_apply_univ, withDensity_apply' _ Ω]
  calc ∫⁻ x in Ω, ENNReal.ofReal (measureMollify Ω ν ε x) ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (measureMollify Ω ν ε x) ∂volume :=
        setLIntegral_le_lintegral Ω _
    _ = ∫⁻ x, (∫⁻ y in Ω, ENNReal.ofReal (radialMollifier ε (x - y)) ∂ν) ∂volume :=
        lintegral_congr fun x ↦
          ofReal_integral_eq_lintegral_ofReal (integrable_radialMollifier_sub_measure hν hε x)
            (Eventually.of_forall fun y ↦ radialMollifier_nonneg hε (x - y))
    _ = ∫⁻ y in Ω, (∫⁻ x, ENNReal.ofReal (radialMollifier ε (x - y)) ∂volume) ∂ν :=
        lintegral_lintegral_swap hprod_meas.aemeasurable
    _ = ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂ν := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (radialMollifier ε z)) y,
          hr_lint]
    _ = ν Ω := by rw [setLIntegral_one]

/-- Vague convergence on open $\Omega$ of the mollified density measures as $\varepsilon_m \to 0^+$.
-/
theorem tendstoVaguelyOn_measureMollify {Ω : Set E} (hΩ : IsOpen Ω) {ν : Measure E}
    (hν : ν Ω < ⊤) {εSeq : ℕ → ℝ} (hε_pos : ∀ m, 0 < εSeq m)
    (hε_lim : Tendsto εSeq atTop (𝓝 0)) :
    TendstoVaguelyOn Ω
      (fun m ↦ (volume.withDensity fun x ↦
        ENNReal.ofReal (measureMollify Ω ν (εSeq m) x)).restrict Ω)
      ν := by
  have _ : IsFiniteMeasure (ν.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [tendstoVaguelyOn_iff]
  intro φ hφ
  obtain ⟨M₀, hM₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  set M : ℝ := max M₀ 0
  have hφ_le : ∀ x, |φ x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hstep : ∀ m,
      ∫ x in Ω, φ x ∂((volume.withDensity fun x ↦
          ENNReal.ofReal (measureMollify Ω ν (εSeq m) x)).restrict Ω) =
        ∫ y in Ω, radialConv (εSeq m) φ y ∂ν := fun m ↦ by
    have hε := hε_pos m
    have hmeas_m : Measurable (fun x ↦ ENNReal.ofReal (measureMollify Ω ν (εSeq m) x)) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_measureMollify hν hε).measurable
    rw [Measure.restrict_restrict hΩ.measurableSet, inter_self,
      restrict_withDensity hΩ.measurableSet,
      integral_withDensity_eq_integral_toReal_smul hmeas_m
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hsimp_int : ∫ x in Ω, (ENNReal.ofReal (measureMollify Ω ν (εSeq m) x)).toReal • φ x
          ∂volume =
        ∫ x in Ω, measureMollify Ω ν (εSeq m) x * φ x ∂volume :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [ENNReal.toReal_ofReal (measureMollify_nonneg hε x), smul_eq_mul])
    rw [hsimp_int]
    have hwhole : ∫ x in Ω, measureMollify Ω ν (εSeq m) x * φ x ∂volume =
        ∫ x, measureMollify Ω ν (εSeq m) x * φ x ∂volume := by
      rw [← integral_indicator hΩ.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφ h)), mul_zero]
    rw [hwhole]
    have hmul_in : ∀ x, measureMollify Ω ν (εSeq m) x * φ x =
        ∫ y in Ω, radialMollifier (εSeq m) (x - y) * φ x ∂ν := fun x ↦ by
      rw [measureMollify_def, integral_mul_const]
    simp_rw [hmul_in]
    have hprod_int : Integrable (fun p : E × E ↦ radialMollifier (εSeq m) (p.1 - p.2) * φ p.1)
        (volume.prod (ν.restrict Ω)) := by
      have hcont : Continuous (fun p : E × E ↦
          radialMollifier (εSeq m) (p.1 - p.2) * φ p.1) :=
        ((continuous_radialMollifier (εSeq m)).comp
          (continuous_fst.sub continuous_snd)).mul (φ.continuous.comp continuous_fst)
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hmeas_b : Measurable (fun p : E × E ↦
          ENNReal.ofReal (radialMollifier (εSeq m) (p.1 - p.2)) * ENNReal.ofReal M) :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_radialMollifier (εSeq m)).measurable.comp
            (measurable_fst.sub measurable_snd))).mul measurable_const
      have hpt : ∀ p : E × E,
          ‖radialMollifier (εSeq m) (p.1 - p.2) * φ p.1‖ₑ ≤
            ENNReal.ofReal (radialMollifier (εSeq m) (p.1 - p.2)) * ENNReal.ofReal M :=
        fun p ↦ by
          rw [eNorm_mul, Real.eNorm_eq_ofReal (radialMollifier_nonneg hε _),
            Real.eNorm_eq_ofReal_abs]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hφ_le p.1)) zero_le
      have hr_int : Integrable (radialMollifier (E := E) (εSeq m)) volume :=
        (continuous_radialMollifier (εSeq m)).integrable_of_hasCompactSupport
          (hasCompactSupport_radialMollifier hε)
      have hr_lint : ∫⁻ z : E, ENNReal.ofReal (radialMollifier (εSeq m) z) ∂volume = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hr_int
          (Eventually.of_forall (radialMollifier_nonneg (E := E) hε)),
          integral_radialMollifier hε, ENNReal.ofReal_one]
      calc ∫⁻ p, ‖radialMollifier (εSeq m) (p.1 - p.2) * φ p.1‖ₑ
              ∂(volume.prod (ν.restrict Ω))
          ≤ ∫⁻ p, ENNReal.ofReal (radialMollifier (εSeq m) (p.1 - p.2)) * ENNReal.ofReal M
              ∂(volume.prod (ν.restrict Ω)) := lintegral_mono hpt
        _ = ∫⁻ y in Ω, (∫⁻ x, ENNReal.ofReal (radialMollifier (εSeq m) (x - y)) *
              ENNReal.ofReal M ∂volume) ∂ν := lintegral_prod_symm _ hmeas_b.aemeasurable
        _ = ∫⁻ _ in Ω, ENNReal.ofReal M ∂ν := by
            refine lintegral_congr fun y ↦ ?_
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_right_eq_self
                (fun z ↦ ENNReal.ofReal (radialMollifier (εSeq m) z)) y,
              hr_lint, one_mul]
        _ = ENNReal.ofReal M * ν Ω := setLIntegral_const Ω _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν
    rw [integral_integral_swap hprod_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [radialConv]
    have heq : ∀ x : E, radialMollifier (εSeq m) (x - y) * φ x =
        radialMollifier (εSeq m) (y - x) * φ (y - (y - x)) := fun x ↦ by
      rw [show x - y = -(y - x) by abel, radialMollifier_neg, sub_sub_cancel]
    simp_rw [heq]
    exact integral_sub_left_eq_self (fun z ↦ radialMollifier (εSeq m) z * φ (y - z)) volume y
  simp_rw [hstep]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun m ↦ (continuous_radialConv (hε_pos m) φ).aestronglyMeasurable)
    (integrable_const M) (fun m ↦ Eventually.of_forall fun y ↦ ?_)
    (Eventually.of_forall fun y ↦ ?_)
  · rw [Real.norm_eq_abs, radialConv]
    have hr_int : Integrable (radialMollifier (E := E) (εSeq m)) volume :=
      (continuous_radialMollifier (εSeq m)).integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifier (hε_pos m))
    calc |∫ z, radialMollifier (εSeq m) z * φ (y - z) ∂volume|
        ≤ ∫ z, |radialMollifier (εSeq m) z * φ (y - z)| ∂volume := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z ↦ radialMollifier (εSeq m) z * φ (y - z))
      _ ≤ ∫ z, radialMollifier (εSeq m) z * M ∂volume := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hr_int.mul_const M) (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (radialMollifier_nonneg (hε_pos m) z)]
          exact mul_le_mul_of_nonneg_left (hφ_le _) (radialMollifier_nonneg (hε_pos m) z)
      _ = M := by rw [integral_mul_const, integral_radialMollifier (hε_pos m), one_mul]
  · exact (tendsto_radialConv_of_continuous y).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall hε_pos))

/-- Uniform collar density upper bound for `measureMollify` away from $K$. -/
theorem measureMollify_le_of_collar {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {ν : Measure E} (hν : ν Ω < ⊤) {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hcollar : ν.restrict (Ω \ K) ≤ ENNReal.ofReal C₀ • volume.restrict (Ω \ K))
    {x : E} (hfar : ∀ y ∈ Ω, ‖x - y‖ < ε → y ∈ Ω \ K) :
    measureMollify Ω ν ε x ≤ C₀ := by
  have hm_eq : ENNReal.ofReal (measureMollify Ω ν ε x) =
      ∫⁻ y in Ω, ENNReal.ofReal (radialMollifier ε (x - y)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_radialMollifier_sub_measure hν hε x)
      (Eventually.of_forall fun y ↦ radialMollifier_nonneg hε (x - y))
  have hmeas_sdiff : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hK.measurableSet
  have hsub : ∫⁻ y in Ω, ENNReal.ofReal (radialMollifier ε (x - y)) ∂ν =
      ∫⁻ y in Ω \ K, ENNReal.ofReal (radialMollifier ε (x - y)) ∂ν := by
    rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_indicator hmeas_sdiff]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Ω \ K
    · rw [indicator_of_mem hy.1, indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ]
        have hge : ε ≤ ‖x - y‖ := by
          by_contra hlt; push Not at hlt; exact hy (hfar y hyΩ hlt)
        rw [radialMollifier_eq_zero_of_le_norm hε hge, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem hyΩ]
  have hr_int : Integrable (radialMollifier (E := E) ε) volume :=
    (continuous_radialMollifier ε).integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier hε)
  have hr_lint : ∫⁻ z : E, ENNReal.ofReal (radialMollifier ε z) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hr_int
      (Eventually.of_forall (radialMollifier_nonneg (E := E) hε)),
      integral_radialMollifier hε, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_le_ofReal_iff hC₀, hm_eq, hsub]
  calc ∫⁻ y in Ω \ K, ENNReal.ofReal (radialMollifier ε (x - y)) ∂ν
      ≤ ∫⁻ y, ENNReal.ofReal (radialMollifier ε (x - y))
          ∂(ENNReal.ofReal C₀ • volume.restrict (Ω \ K)) :=
        lintegral_mono' hcollar le_rfl
    _ = ENNReal.ofReal C₀ *
          ∫⁻ y in Ω \ K, ENNReal.ofReal (radialMollifier ε (x - y)) ∂volume := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ENNReal.ofReal C₀ *
          ∫⁻ y, ENNReal.ofReal (radialMollifier ε (x - y)) ∂volume :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    _ = ENNReal.ofReal C₀ := by
        have hsym : ∀ y : E, radialMollifier ε (x - y) = radialMollifier ε (y - x) :=
          fun y ↦ by rw [show x - y = -(y - x) by abel, radialMollifier_neg]
        simp_rw [hsym]
        rw [lintegral_sub_right_eq_self (fun z ↦ ENNReal.ofReal (radialMollifier ε z)) x,
          hr_lint, mul_one]

end

end KHessianWolff

end PaperLib.Analysis.NonlinearPotentialPDE
