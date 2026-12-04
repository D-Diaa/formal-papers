/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildDuhamelBridge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardNarrowWedge
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.Predictable
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Martingale
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Mild-to-Martingale Equivalence for Whole-Line and Narrow-Wedge SHE Solutions

Establishes the mild-to-martingale implication for the 1D whole-line multiplicative stochastic heat
equation $\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$ under `PaperLib.ProbabilityTheory.SheCore` via the deterministic Duhamel
identities and slice/box stochastic Fubini bridges from
`PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildDuhamelBridge`:

1. **Whole-line mild-to-martingale theorem** (`isWholeLineSheMartingaleSolution_of_mild`): every
   continuous mild SHE solution with initial datum $z_0 \in C(\mathbb{R})$ solves the
   Bertini–Giacomin martingale problem on $[0, T]$ (with sub-exponential growth of $z_0$ deduced
   automatically from `HasExpGrowthBound`).
2. **Narrow-wedge mild-to-martingale theorem** (`isNarrowWedgeSheMartingaleSolution_of_mild`):
   every narrow-wedge ($\delta_0$) mild SHE solution solves the narrow-wedge Bertini–Giacomin
   martingale problem on $(0, T]$, including the $L^2(\mu)$ Dirac initial trace as
   $t \downarrow 0^+$.
3. **Interacting canonical existence**
   (`exists_isWholeLineSheMartingaleSolution_of_mild_nontrivial`,
   `exists_isNarrowWedgeSheMartingaleSolution_of_mild_nontrivial`): existence of `[Nontrivial]`
   filtered probability spaces carrying coupled ($\lambda = 1$) mild and martingale-problem
   solutions in both regimes.

## Main results

* `PaperLib.ProbabilityTheory.SheCore.isWholeLineSheMartingaleSolution_of_mild`: continuous
  whole-line mild SHE solutions solve the Bertini–Giacomin martingale problem on $[0, T]$.
* `PaperLib.ProbabilityTheory.SheCore.isNarrowWedgeSheMartingaleSolution_of_mild`: narrow-wedge
  ($\delta_0$) mild SHE solutions solve the narrow-wedge Bertini–Giacomin martingale problem on
  $(0, T]$ with $L^2(\mu)$ Dirac initial trace.
* `PaperLib.ProbabilityTheory.SheCore.exists_isWholeLineSheMartingaleSolution_of_mild_nontrivial`:
  universe-polymorphic nontrivial coupled ($\lambda = 1$) whole-line mild and martingale solution.
* `PaperLib.ProbabilityTheory.SheCore.exists_isNarrowWedgeSheMartingaleSolution_of_mild_nontrivial`:
  universe-polymorphic nontrivial coupled ($\alpha = \lambda = T = 1$) narrow-wedge mild and
  martingale solution.

## References

* L. Bertini and G. Giacomin, *Stochastic Burgers and KPZ equations from particle systems* (1997),
  Communications in Mathematical Physics 183, 571–607.
* J. B. Walsh, *An introduction to stochastic partial differential equations* (1986), École d'Été
  de Probabilités de Saint-Flour XIV - 1984, Lecture Notes in Mathematics 1180, Springer-Verlag,
  Berlin, 265–439.
* [M. E. Taylor, *Partial Differential Equations I. Basic Theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

stochastic heat equation, Walsh integral, mild solution, martingale problem, narrow wedge
-/

public section

open MeasureTheory Set Filter ProbabilityTheory ProbabilityTheory.SheCore
open scoped Topology ContDiff

namespace PaperLib.ProbabilityTheory.SheCore

/-! ### Shared Analytic Helpers and Propagated Kernel Duhamel Cancellation -/

section KernelDuhamel

private lemma measurable_lineHeatKernel_m2m (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private lemma continuous_lineHeatKernel_of_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    Continuous (lineHeatKernel α s) := by
  have hkeq : lineHeatKernel α s = fun x ↦
      (2 * Real.pi * α * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / (2 * α * s)) :=
    funext fun x ↦ lineHeatKernel_of_pos hα hs x
  rw [hkeq]; fun_prop

private noncomputable def pathSq {I : Type*} [TopologicalSpace I] (F : C(I, C(ℝ, ℝ))) :
    C(I, C(ℝ, ℝ)) :=
  ContinuousMap.curry
    ⟨fun p : I × ℝ ↦ F p.1 p.2 ^ 2,
      (continuous_eval.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd)).pow 2⟩

private lemma pathSq_apply {I : Type*} [TopologicalSpace I] (F : C(I, C(ℝ, ℝ)))
    (t : I) (x : ℝ) : pathSq F t x = F t x ^ 2 := rfl

private lemma duhamel_pos_kernel_pt_lt_lt {Ω : Type*} {T α lam ε t r y : ℝ}
    (hα : 0 < α) (hεt : ε < t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (om : Ω)
    (hr_pos : 0 < r) (hrε : r < ε) :
    shePropagatedIntegrand α lam Z φ t (r, y) om -
        shePropagatedIntegrand α lam Z φ ε (r, y) om -
        (α / 2) * ∫ s in Ioo ε t,
          shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om = 0 := by
  have hlt : r < t := hrε.trans hεt
  have hddφ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hsupp_dd := hsupp.deriv.deriv
  have ht_ioc : t ∈ Ioc (0 : ℝ) T := ⟨hr_pos.trans hlt, htT⟩
  have hr_ioc : r ∈ Ioc (0 : ℝ) T := ⟨hr_pos, hlt.le.trans htT⟩
  have h1 : shePropagatedIntegrand α lam Z φ t (r, y) om =
      lam * lineHeatPropagator α (t - r) φ y * Z om ⟨r, hr_ioc⟩ y :=
    shePropagatedIntegrand_of_mem _ _ _ _ ⟨ht_ioc, hr_pos, hlt⟩ om
  have h2 : shePropagatedIntegrand α lam Z φ ε (r, y) om =
      lam * lineHeatPropagator α (ε - r) φ y * Z om ⟨r, hr_ioc⟩ y :=
    shePropagatedIntegrand_of_mem _ _ _ _
      ⟨⟨hr_pos.trans hrε, hεt.le.trans htT⟩, hr_pos, hrε⟩ om
  have hbox : (∫ s in Ioo ε t,
      shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) =
      (∫ u in (ε - r)..(t - r), lineHeatPropagator α u (deriv (deriv φ)) y) *
        (lam * Z om ⟨r, hr_ioc⟩ y) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεt.le,
      ← intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ lineHeatPropagator α u (deriv (deriv φ)) y) r,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hεt.le] at hs
    rw [shePropagatedIntegrand_of_mem _ _ _ _
      ⟨⟨hr_pos.trans (hrε.trans hs.1), hs.2.trans htT⟩, hr_pos, hrε.trans hs.1⟩]; ring
  have hint1 : IntervalIntegrable
      (fun u : ℝ ↦ lineHeatPropagator α u (deriv (deriv φ)) y) volume 0 (ε - r) := by
    simpa only [sub_zero] using intervalIntegrable_lineHeatPropagator_sub (α := α) (r := 0)
      le_rfl (sub_pos.mpr hrε).le hddφ.continuous hsupp_dd y
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ lineHeatPropagator α u (deriv (deriv φ)) y) volume (ε - r) (t - r) := by
    simpa only [sub_zero] using intervalIntegrable_lineHeatPropagator_sub (α := α) (r := 0)
      (sub_pos.mpr hrε).le (sub_le_sub_right hεt.le r) hddφ.continuous hsupp_dd y
  have hdt := lineHeatPropagator_sub_eq_integral_deriv_deriv hα (sub_pos.mpr hlt) hφ hsupp y
  have hdε := lineHeatPropagator_sub_eq_integral_deriv_deriv hα (sub_pos.mpr hrε) hφ hsupp y
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add] at hdt
  have hcancel : lineHeatPropagator α (t - r) φ y - lineHeatPropagator α (ε - r) φ y -
      (α / 2) * ∫ u in (ε - r)..(t - r), lineHeatPropagator α u (deriv (deriv φ)) y = 0 := by
    linarith
  rw [h1, h2, hbox]
  calc lam * lineHeatPropagator α (t - r) φ y * Z om ⟨r, hr_ioc⟩ y -
        lam * lineHeatPropagator α (ε - r) φ y * Z om ⟨r, hr_ioc⟩ y -
        α / 2 * ((∫ u in (ε - r)..(t - r), lineHeatPropagator α u (deriv (deriv φ)) y) *
          (lam * Z om ⟨r, hr_ioc⟩ y))
    _ = (lineHeatPropagator α (t - r) φ y - lineHeatPropagator α (ε - r) φ y -
          (α / 2) * ∫ u in (ε - r)..(t - r), lineHeatPropagator α u (deriv (deriv φ)) y) *
          (lam * Z om ⟨r, hr_ioc⟩ y) := by ring
    _ = 0 := by rw [hcancel, zero_mul]

private lemma duhamel_pos_kernel_pt_mem {Ω : Type*} {T α lam ε t r y : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hεt : ε < t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (om : Ω)
    (hr_gt : ε < r) (hrt : r < t) :
    shePropagatedIntegrand α lam Z φ t (r, y) om -
        shePropagatedIntegrand α lam Z φ ε (r, y) om -
        (α / 2) * ∫ s in Ioo ε t,
          shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om =
      lam * φ y * Z om ⟨r, ⟨hε.trans_lt hr_gt, hrt.le.trans htT⟩⟩ y := by
  have hr_pos : 0 < r := hε.trans_lt hr_gt
  have hddφ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hsupp_dd := hsupp.deriv.deriv
  have ht_ioc : t ∈ Ioc (0 : ℝ) T := ⟨hr_pos.trans hrt, htT⟩
  have hr_ioc : r ∈ Ioc (0 : ℝ) T := ⟨hr_pos, hrt.le.trans htT⟩
  have h1 : shePropagatedIntegrand α lam Z φ t (r, y) om =
      lam * lineHeatPropagator α (t - r) φ y * Z om ⟨r, hr_ioc⟩ y :=
    shePropagatedIntegrand_of_mem _ _ _ _ ⟨ht_ioc, hr_pos, hrt⟩ om
  have h2 : shePropagatedIntegrand α lam Z φ ε (r, y) om = 0 :=
    shePropagatedIntegrand_of_not_mem _ _ _ _ (fun h ↦ not_lt.mpr hr_gt.le h.2.2) om
  have hbox : (∫ s in Ioo ε t,
      shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) =
      (∫ s in r..t, lineHeatPropagator α (s - r) (deriv (deriv φ)) y) *
        (lam * Z om ⟨r, hr_ioc⟩ y) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hεt.le]
    have hint_sub := intervalIntegrable_lineHeatPropagator_sub (α := α) (r := r)
      le_rfl hrt.le hddφ.continuous hsupp_dd y
    have hleft0 : (∫ s in ε..r,
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) = 0 := by
      rw [intervalIntegral.integral_of_le hr_gt.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        shePropagatedIntegrand_of_not_mem _ _ _ _ (fun h ↦ not_lt.mpr hs.2 h.2.2) om
    have hae_rt : ∀ᵐ s ∂volume, s ∈ uIoc r t →
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om =
          lineHeatPropagator α (s - r) (deriv (deriv φ)) y * (lam * Z om ⟨r, hr_ioc⟩ y) := by
      filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ r} = 0)]
        with s _ hs_mem
      rw [uIoc_of_le hrt.le] at hs_mem
      rw [shePropagatedIntegrand_of_mem _ _ _ _
        ⟨⟨hr_pos.trans hs_mem.1, hs_mem.2.trans htT⟩, hr_pos, hs_mem.1⟩]; ring
    have hadd_l : IntervalIntegrable (fun s ↦
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) volume ε r :=
      (intervalIntegrable_const (c := 0)).congr fun s hs ↦ by
        rw [uIoc_of_le hr_gt.le] at hs
        exact (shePropagatedIntegrand_of_not_mem _ _ _ _
          (fun h ↦ not_lt.mpr hs.2 h.2.2) om).symm
    have hadd_r : IntervalIntegrable (fun s ↦
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) volume r t :=
      (hint_sub.mul_const (lam * Z om ⟨r, hr_ioc⟩ y)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_rt.mono fun _ h hm ↦ (h hm).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals hadd_l hadd_r, hleft0, zero_add,
      intervalIntegral.integral_congr_ae hae_rt, intervalIntegral.integral_mul_const]
  rw [h1, h2, hbox, ← lineHeatKernel_duhamel_shift hα hrt hφ hsupp y]; ring

private lemma duhamel_pos_kernel_pt {Ω : Type*} {T α lam ε t r y : ℝ}
    (hα : 0 < α) (hε : 0 ≤ ε) (hεt : ε < t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (om : Ω)
    (hr_pos : 0 < r) (hrt : r ≠ t) (hrε : r ≠ ε) :
    shePropagatedIntegrand α lam Z φ t (r, y) om -
        shePropagatedIntegrand α lam Z φ ε (r, y) om -
        (α / 2) * ∫ s in Ioo ε t,
          shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om =
      if r ≤ t then
        (if hz : ε < r ∧ r ≤ T then
          lam * φ y * Z om ⟨r, ⟨hε.trans_lt hz.1, hz.2⟩⟩ y
        else 0)
      else 0 := by
  rcases lt_or_gt_of_ne hrt with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt.le hn]
    rcases lt_or_gt_of_ne hrε with hr_lt | hr_gt
    · rw [dite_eq_right fun h ↦ not_lt.mpr hr_lt.le h.1]
      exact duhamel_pos_kernel_pt_lt_lt hα hεt htT hφ hsupp Z om hr_pos hr_lt
    · rw [dite_eq_left ⟨hr_gt, hlt.le.trans htT⟩]
      exact duhamel_pos_kernel_pt_mem hα hε hεt htT hφ hsupp Z om hr_gt hlt
  · have h1 : shePropagatedIntegrand α lam Z φ t (r, y) om = 0 :=
      shePropagatedIntegrand_of_not_mem _ _ _ _ (fun h ↦ not_lt.mpr hgt.le h.2.2) om
    have h2 : shePropagatedIntegrand α lam Z φ ε (r, y) om = 0 :=
      shePropagatedIntegrand_of_not_mem _ _ _ _
        (fun h ↦ not_lt.mpr (hεt.le.trans hgt.le) h.2.2) om
    have hbox : (∫ s in Ioo ε t,
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
        shePropagatedIntegrand_of_not_mem _ _ _ _
          (fun h ↦ not_lt.mpr (hs.2.trans hgt).le h.2.2) om
    rw [h1, h2, hbox, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]; ring

private lemma ae_pos_fst_posHalfLineSpaceTimeMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} :
    ∀ᵐ q ∂(posHalfLineSpaceTimeMeasure.prod μ), 0 < q.1.1 := by
  have h1 : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, 0 < z.1 := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  exact Measure.quasiMeasurePreserving_fst.ae h1

private lemma ae_ne_fst_posHalfLineSpaceTimeMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (c : ℝ) :
    ∀ᵐ q ∂(posHalfLineSpaceTimeMeasure.prod μ), q.1.1 ≠ c := by
  have h1 : ∀ᵐ z : ℝ × ℝ ∂posHalfLineSpaceTimeMeasure, z.1 ≠ c := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton c)))
  exact Measure.quasiMeasurePreserving_fst.ae h1

private lemma duhamel_pos_kernel_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T α lam ε t : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) (hεt : ε < t) (htT : t ≤ T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    Function.uncurry (shePropagatedIntegrand α lam Z φ t -
        shePropagatedIntegrand α lam Z φ ε -
        (α / 2) • fun z om ↦
          ∫ s in Ioo ε t, shePropagatedIntegrand α lam Z (deriv (deriv φ)) s z om) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (fun z om ↦ if z.1 ≤ t then
        (if hz : ε < z.1 ∧ z.1 ≤ T then
          lam * φ z.2 * Z om ⟨z.1, ⟨hε.trans_lt hz.1, hz.2⟩⟩ z.2
        else 0) else 0) := by
  filter_upwards [ae_pos_fst_posHalfLineSpaceTimeMeasure,
    ae_ne_fst_posHalfLineSpaceTimeMeasure t,
    ae_ne_fst_posHalfLineSpaceTimeMeasure ε]
    with ⟨⟨r, y⟩, om⟩ hr_pos hrt hrε
  change shePropagatedIntegrand α lam Z φ t (r, y) om -
      shePropagatedIntegrand α lam Z φ ε (r, y) om -
      (α / 2) * ∫ s in Ioo ε t,
        shePropagatedIntegrand α lam Z (deriv (deriv φ)) s (r, y) om = _
  exact duhamel_pos_kernel_pt hα hε hεt htT hφ hsupp Z om hr_pos hrt hrε

end KernelDuhamel

/-! ### Whole-Line Mild-to-Martingale Theorem -/

section WholeLineMildToMartingale

private lemma wholeLine_fb_setup {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) (ψ : ℝ → ℝ) :
    (∀ s ∈ Icc (0 : ℝ) T ∩ Ioc (0 : ℝ) T, ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T
        (sheKernelIntegrand α lam (fun om ↦ restrictContinuousToPos T (Z om)) ψ (s, x))) ∧
    (∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T ∩ Ioc (0 : ℝ) T) (x : ℝ),
      (fun om ↦ ψ x * ((restrictContinuousToPos T (Z om)) ⟨s, hs.2⟩ x -
        lineHeatPropagator α s z₀ x)) =ᵐ[μ]
      J (sheKernelIntegrand α lam (fun om ↦ restrictContinuousToPos T (Z om)) ψ (s, x))) := by
  let Zpos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ restrictContinuousToPos T (Z om)
  have heq_ker : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T ∩ Ioc (0 : ℝ) T) (x : ℝ),
      sheKernelIntegrand α lam Zpos ψ (s, x) =
        ψ x • lineSheMildIntegrand α lam Z ⟨s, hs.1⟩ x := fun s hs x ↦ by
    rcases hs with ⟨hs1, hs2⟩; ext sz om
    by_cases hsz : 0 < sz.1 ∧ sz.1 ≤ s
    · rw [sheKernelIntegrand_of_mem α lam Zpos ψ (p := (s, x)) (sz := sz) ⟨hs2, hsz⟩]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [lineSheMildIntegrand_of_mem α lam Z ⟨s, hs1⟩ x hsz]
      dsimp only [Zpos, restrictContinuousToPos_apply]; ring
    · rw [sheKernelIntegrand_of_not_mem α lam Zpos ψ (p := (s, x)) (sz := sz) (fun h ↦ hsz h.2)]
      simp only [Pi.smul_apply, smul_eq_mul, lineSheMildIntegrand_def, dite_eq_right hsz, mul_zero]
  refine ⟨fun s hs x ↦ ?_, fun s hs x ↦ ?_⟩
  · rw [heq_ker s hs x]
    exact isLinePredictableWalshIntegrand_smul (ψ x) (hZ.mild_eq ⟨s, hs.1⟩ hs.2.1 x).1
  · have hmild := hZ.mild_eq ⟨s, hs.1⟩ hs.2.1 x
    filter_upwards [hmild.2, hJ.map_smul (ψ x) (lineSheMildIntegrand α lam Z ⟨s, hs.1⟩ x)
      hmild.1] with om h1 h2
    dsimp only [Zpos, restrictContinuousToPos_apply] at h1 h2 ⊢
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, add_sub_cancel_left, ← h2, heq_ker s hs x]

private lemma wholeLine_linearMartingale_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hZpos_b : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ restrictContinuousToPos T (Z om) s y) 2 μ ∧
      ∫ om, (restrictContinuousToPos T (Z om) s y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|))
    {Hfull : ℝ × ℝ → Ω → ℝ}
    (hHfull_def : Hfull = fun z om ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then lam * φ z.2 * Z om ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0)
    (hHfull : IsLinePredictableWalshIntegrand μ ℱ T Hfull)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    sheLinearMartingale α Z φ t =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t then Hfull z om else 0) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Zpos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ restrictContinuousToPos T (Z om)
  have hZpos_m : Measurable Zpos := (measurable_restrictContinuousToPos T).comp hZ.measurable
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · -- Step 1: At t = 0, both the linear martingale functional and truncated integral vanish a.e.
    have h0_m : sheLinearMartingale α Z φ 0 = 0 := by
      ext om; rw [sheLinearMartingale_of_mem _ _ _ ht]; simp
    have h0_ae : Function.uncurry (fun z om ↦ if z.1 ≤ 0 then Hfull z om else 0) =ᵐ[
        posHalfLineSpaceTimeMeasure.prod μ] 0 := by
      filter_upwards [ae_pos_fst_posHalfLineSpaceTimeMeasure] with q hq
      change (if q.1.1 ≤ 0 then Hfull q.1 q.2 else 0) = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq)]
    rw [h0_m]
    exact ((IsLineWalshIntegralFor.congr_ae hJ (isLinePredictableWalshIntegrand_ite_fst_le hHfull)
      h0_ae).trans hJ.map_zero_ae_eq).symm
  · -- Step 2: For 0 < t ≤ T, establish L²-continuity and invoke slice/box stochastic Fubini.
    subst hHfull_def
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have hddφ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
    have hsupp_dd := hsupp.deriv.deriv
    let det : ℝ → ℝ → ℝ := fun s x ↦ lineHeatPropagator α s z₀ x
    have hdet_cont : ∀ s ∈ Icc (0 : ℝ) T ∩ Ioc (0 : ℝ) T, Continuous (det s) := fun s hs ↦
      ((continuousOn_caloricFlow hα hz₀).comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hs.2.1.le, mem_univ x⟩).congr fun x ↦ caloricFlow_of_pos hs.2.1 α z₀ x
    have hdet_meas : Measurable (Function.uncurry det) := by
      dsimp only [Function.uncurry, det]; simp_rw [lineHeatPropagator_def]
      have hm_ker : Measurable (Function.uncurry fun (q : ℝ × ℝ) (y : ℝ) ↦
          lineHeatKernel α q.1 (q.2 - y) * z₀ y) :=
        ((measurable_lineHeatKernel_m2m α).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
          (z₀.continuous.measurable.comp measurable_snd)
      exact hm_ker.stronglyMeasurable.integral_prod_right.measurable
    obtain ⟨_, ⟨M_φ, hM_φ, hM_φ_b⟩, hCont_φ⟩ :=
      continuousOn_toLp_sheKernelIntegrand_subexp hα lam hZpos_m hC ha hZpos_b hφ.continuous hsupp
    obtain ⟨_, ⟨M_dd, hM_dd, hM_dd_b⟩, hCont_dd⟩ :=
      continuousOn_toLp_sheKernelIntegrand_subexp hα lam hZpos_m hC ha hZpos_b hddφ.continuous
        hsupp_dd
    have hfb_φ := slice_and_box_stochastic_fubini hJ α lam hZpos_m hφ.continuous hsupp hM_φ
      hM_φ_b hCont_φ hdet_cont (wholeLine_fb_setup hJ hZ φ).1 (wholeLine_fb_setup hJ hZ φ).2
    have hfb_dd := slice_and_box_stochastic_fubini hJ α lam hZpos_m hddφ.continuous hsupp_dd
      hM_dd hM_dd_b hCont_dd hdet_cont (wholeLine_fb_setup hJ hZ (deriv (deriv φ))).1
      (wholeLine_fb_setup hJ hZ (deriv (deriv φ))).2
    have hslice := hfb_φ.1 t ⟨ht, ⟨ht_pos, ht.2⟩⟩
    have hZpos_int : ∀ om : Ω, IntervalIntegrable (fun s : ℝ ↦
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Zpos om ⟨s, hs⟩ else 0)
          (deriv (deriv φ))) volume 0 t := fun om ↦
      (intervalIntegrable_lineSpatialPairing_Icc ht.1 ht.2 (Z om) hddφ.continuous
        hsupp_dd).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; simp [Zpos, hs.1, hs.2.trans ht.2, hs.1.le]))
    have hdet_int : IntervalIntegrable (fun s : ℝ ↦
        lineSpatialPairing (det s) (deriv (deriv φ))) volume 0 t := by
      let gcal : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
        ContinuousMap.curry ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ caloricFlow α z₀ p.1.1 p.2,
          (continuousOn_caloricFlow hα hz₀).comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
            fun p ↦ ⟨p.1.2.1, mem_univ _⟩⟩
      exact (intervalIntegrable_lineSpatialPairing_Icc ht.1 ht.2 gcal hddφ.continuous
        hsupp_dd).congr fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; rw [dite_eq_left ⟨hs.1.le, hs.2.trans ht.2⟩]
          congr 1; ext x; exact caloricFlow_of_pos hs.1 α z₀ x
    have hbox := hfb_dd.2 0 t ht_pos (fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩,
      ⟨hs.1, hs.2.le.trans ht.2⟩⟩) hdet_meas hZpos_int hdet_int
    -- Step 3: Cancel deterministic caloric Duhamel terms and simplify via the kernel identity.
    let HboxInt : ℝ × ℝ → Ω → ℝ := fun z om ↦
      ∫ s in Ioo 0 t, shePropagatedIntegrand α lam Zpos (deriv (deriv φ)) s z om
    let Hdiff : ℝ × ℝ → Ω → ℝ :=
      shePropagatedIntegrand α lam Zpos φ t - shePropagatedIntegrand α lam Zpos φ 0 -
        (α / 2) • HboxInt
    have hs0 : Hdiff = shePropagatedIntegrand α lam Zpos φ t - (α / 2) • HboxInt := by
      have hp0 : shePropagatedIntegrand α lam Zpos φ 0 = 0 := by
        ext z om; exact shePropagatedIntegrand_of_not_mem _ _ _ _
          (fun h ↦ not_lt.mpr le_rfl h.1.1) om
      dsimp only [Hdiff]; rw [hp0, sub_zero]
    have hHdiff_pred : IsLinePredictableWalshIntegrand μ ℱ T Hdiff := by
      rw [hs0]; exact isLinePredictableWalshIntegrand_sub hslice.1
        (isLinePredictableWalshIntegrand_smul (α / 2) hbox.1)
    have hJ_comb : sheLinearMartingale α Z φ t =ᵐ[μ] J Hdiff := by
      have hsub_ae := ProbabilityTheory.SheCore.IsLineWalshIntegralFor.map_sub hJ hslice.1
        (isLinePredictableWalshIntegrand_smul (α / 2) hbox.1)
      have hsmul_ae := hJ.map_smul (α / 2) HboxInt hbox.1
      have hdet0 := deterministic_duhamel_subexp_zero hα ht_pos hz₀ hφ hsupp
      filter_upwards [hslice.2, hbox.2, hsub_ae, hsmul_ae]
        with om hs_ae hb_ae hsub_om hsm_om
      have hZ_eq_int : (∫ s in (0 : ℝ)..t, lineSpatialPairing
          (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))) =
          ∫ s in (0 : ℝ)..t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Zpos om ⟨s, hs⟩ else 0) (deriv (deriv φ)) :=
        intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht.1] at hs; simp [Zpos, hs.1, hs.1.le, hs.2.trans ht.2])
      have hinit_p : lineSpatialPairing (Z om ⟨0, h0T⟩) φ = lineSpatialPairing z₀ φ := by
        congr 1; ext x; exact hZ.init h0T om x
      rw [sheLinearMartingale_of_mem _ _ _ ht, hZ_eq_int, hinit_p]
      have hL : lineSpatialPairing (Z om ⟨t, ht⟩) φ - lineSpatialPairing z₀ φ -
          (α / 2) * ∫ s in (0 : ℝ)..t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Zpos om ⟨s, hs⟩ else 0) (deriv (deriv φ)) =
          (lineSpatialPairing (Zpos om ⟨t, ⟨ht_pos, ht.2⟩⟩) φ -
            lineSpatialPairing (det t) φ) - (α / 2) *
            ((∫ s in (0 : ℝ)..t, lineSpatialPairing
              (if hs : s ∈ Ioc (0 : ℝ) T then Zpos om ⟨s, hs⟩ else 0) (deriv (deriv φ))) -
              ∫ s in (0 : ℝ)..t, lineSpatialPairing (det s) (deriv (deriv φ))) := by
        dsimp only [det, Zpos, restrictContinuousToPos_apply] at hdet0 ⊢; linarith
      rw [Pi.smul_apply, smul_eq_mul] at hsm_om
      rw [hL, hs_ae, hb_ae, ← hsm_om, hs0]; exact hsub_om.symm
    exact hJ_comb.trans (IsLineWalshIntegralFor.congr_ae hJ hHdiff_pred
      (duhamel_pos_kernel_ae_eq hα le_rfl ht_pos ht.2 hφ hsupp Zpos))

/-- **Whole-line mild-to-martingale theorem**: every continuous mild solution
`IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z` with diffusivity $\alpha > 0$ solves the
Bertini–Giacomin martingale problem `IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z`.
Sub-exponential growth of the initial datum $z_0$ is deduced automatically from `hZ.growth` and
`hZ.init` whenever $0 \le T$ (and the martingale condition holds vacuously when $T < 0$). -/
theorem isWholeLineSheMartingaleSolution_of_mild {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨inferInstance, hZ.measurable, hZ.adapted, hZ.growth,
    fun h0 ↦ Filter.Eventually.of_forall fun om ↦ ContinuousMap.ext (hZ.init h0 om),
    fun φ hφ hsupp ↦ ?_⟩
  by_cases hT : 0 ≤ T
  · -- Step 1: Deduce sub-exponential growth of z₀ from the t = 0 second-moment bound.
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    obtain ⟨C, hC, a, ha, hZ_bound⟩ := hZ.growth
    have hz₀ : HasSubexpGrowth z₀ := hasSubexpGrowth_of_sq_exp (C := C) (a := a) fun x ↦ by
      have h1 := (hZ_bound ⟨0, h0T⟩ x).2
      have h2 : (∫ om, (Z om ⟨0, h0T⟩ x) ^ 2 ∂μ) = z₀ x ^ 2 := by
        simp_rw [hZ.init h0T _ x, integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    -- Step 2: Identify sheLinearMartingale α Z φ t with J (1_{r ≤ t} Hfull).
    let Zpos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ restrictContinuousToPos T (Z om)
    have hZpos_b : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
        MemLp (fun om ↦ Zpos om s y) 2 μ ∧ ∫ om, (Zpos om s y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|) :=
      fun s y ↦ hZ_bound ⟨s.1, ⟨s.2.1.le, s.2.2⟩⟩ y
    let Hfull : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then lam * φ z.2 * Z om ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2 else 0
    have hHfull : IsLinePredictableWalshIntegrand μ ℱ T Hfull :=
      isLinePredictableWalshIntegrand_spatialPairing_Icc hZ.measurable hZ.adapted hZ.growth lam
        hφ.continuous hsupp
    have hM_ae : ∀ t ∈ Icc (0 : ℝ) T, sheLinearMartingale α Z φ t =ᵐ[μ]
        J (fun z om ↦ if z.1 ≤ t then Hfull z om else 0) := fun t ht ↦
      wholeLine_linearMartingale_ae_eq hα hT hJ hz₀ hZ hφ hsupp hC ha hZpos_b rfl hHfull ht
    -- Step 3: Transfer L²-membership, linear martingale property, and quadratic variation.
    have hM_mem : ∀ t ∈ Icc (0 : ℝ) T, MemLp (sheLinearMartingale α Z φ t) 2 μ := fun t ht ↦
      (hJ.isometry _ (isLinePredictableWalshIntegrand_ite_fst_le hHfull)).1.ae_eq (hM_ae t ht).symm
    have hM_mart : IsAeMartingaleOn μ ℱ 0 T (sheLinearMartingale α Z φ) :=
      isAeMartingaleOn_congr_ae
        (ProbabilityTheory.SheCore.IsLineWalshIntegralFor.isAeMartingaleOn hJ hHfull)
        fun t ht ↦ (hM_ae t ht).symm
    have hQ_mart : IsAeMartingaleOn μ ℱ 0 T (sheQuadMartingale α lam Z φ) := by
      refine isAeMartingaleOn_congr_ae
        (IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub_iterated hJ hHfull) fun t ht ↦ ?_
      filter_upwards [hM_ae t ht] with om hom
      rw [sheQuadMartingale_of_mem _ _ _ _ ht, hom]; congr 1
      let Zsq : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := pathSq (Z om)
      have hint_icc := intervalIntegrable_lineSpatialPairing_Icc ht.1 ht.2 Zsq
        (ψ := fun x ↦ φ x ^ 2) (hφ.continuous.pow 2) (hsupp.comp_left (zero_pow two_ne_zero))
      have hae_sq : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
          lineSpatialPairing (if hs : s ∈ Icc 0 T then Zsq ⟨s, hs⟩ else 0) (fun x ↦ φ x ^ 2) =
          lineSpatialPairing (if hs : s ∈ Ioc 0 T then fun x ↦ Zpos om ⟨s, hs⟩ x ^ 2 else 0)
            (fun x ↦ φ x ^ 2) := .of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        rw [dite_eq_left ⟨hs.1.le, hs.2.trans ht.2⟩, dite_eq_left ⟨hs.1, hs.2.trans ht.2⟩]; rfl
      rw [quadVar_pairing_eq_Ioc le_rfl ht.1 ht.2 lam φ Hfull Zpos (fun _ _ ↦ rfl) om
        (hint_icc.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_sq))]
      congr 1; exact (intervalIntegral.integral_congr_ae hae_sq).symm
    exact ⟨hM_mem, hM_mart, hQ_mart⟩
  · have hempty : ∀ t : ℝ, t ∈ Icc (0 : ℝ) T → False := fun t ht ↦ hT (ht.1.trans ht.2)
    exact ⟨fun t ht ↦ False.elim (hempty t ht),
      ⟨fun t ht ↦ False.elim (hempty t ht), fun t ht ↦ False.elim (hempty t ht),
        fun s hs ↦ False.elim (hempty s hs)⟩,
      ⟨fun t ht ↦ False.elim (hempty t ht), fun t ht ↦ False.elim (hempty t ht),
        fun s hs ↦ False.elim (hempty s hs)⟩⟩

end WholeLineMildToMartingale

/-! ### Narrow-Wedge Mild-to-Martingale Theorem -/

section NarrowWedgeMildToMartingale

private lemma narrowWedge_fb_setup {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) {S : Set ℝ} {ψ : ℝ → ℝ} :
    (∀ s ∈ S ∩ Ioc (0 : ℝ) T, ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (sheKernelIntegrand α lam Z ψ (s, x))) ∧
    (∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) (x : ℝ),
      (fun om ↦ ψ x * (Z om ⟨s, hs.2⟩ x - lineHeatKernel α s x)) =ᵐ[μ]
        J (sheKernelIntegrand α lam Z ψ (s, x))) := by
  have heq_ker : ∀ (s : ℝ) (hs : s ∈ S ∩ Ioc (0 : ℝ) T) (x : ℝ),
      sheKernelIntegrand α lam Z ψ (s, x) =
        ψ x • lineNarrowWedgeMildIntegrand α lam Z ⟨s, hs.2⟩ x := fun s hs x ↦ by
    rcases hs with ⟨_, hs2⟩; ext sz om
    by_cases hsz : 0 < sz.1 ∧ sz.1 < s
    · rw [sheKernelIntegrand_of_mem _ _ _ _ ⟨hs2, hsz.1, hsz.2.le⟩]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [lineNarrowWedgeMildIntegrand_of_mem _ _ _ _ _ hsz]; ring
    · by_cases hsz_eq : 0 < sz.1 ∧ sz.1 ≤ s
      · have hs_eq : sz.1 = s := le_antisymm hsz_eq.2 (not_lt.mp fun hlt ↦ hsz ⟨hsz_eq.1, hlt⟩)
        have hker0 : lineHeatKernel α (s - sz.1) (x - sz.2) = 0 := by
          rw [hs_eq, sub_self, lineHeatKernel_of_time_nonpos le_rfl]
        rw [sheKernelIntegrand_of_mem _ _ _ _ ⟨hs2, hsz_eq⟩]
        simp only [hker0, mul_zero, zero_mul, Pi.smul_apply, smul_eq_mul,
          lineNarrowWedgeMildIntegrand_def, dite_eq_right hsz]
      · rw [sheKernelIntegrand_of_not_mem _ _ _ _ (fun h ↦ hsz_eq h.2)]
        simp only [Pi.smul_apply, smul_eq_mul, lineNarrowWedgeMildIntegrand_def,
          dite_eq_right hsz, mul_zero]
  refine ⟨fun s hs x ↦ ?_, fun s hs x ↦ ?_⟩
  · rw [heq_ker s hs x]
    exact isLinePredictableWalshIntegrand_smul (ψ x) (hZ.mild_eq ⟨s, hs.2⟩ x).1
  · have hmild := hZ.mild_eq ⟨s, hs.2⟩ x
    filter_upwards [hmild.2, hJ.map_smul (ψ x) (lineNarrowWedgeMildIntegrand α lam Z ⟨s, hs.2⟩ x)
      hmild.1] with om h1 h2
    rw [Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, add_sub_cancel_left, ← h2, heq_ker s hs x]

private lemma narrowWedge_init_L2_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {M Bφ : ℝ} (hM : 0 ≤ M)
    (hZ_bound : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.1 y ^ 2)
    (hBφ : ∀ (α' u y : ℝ), |lineHeatPropagator α' u φ y| ≤ Bφ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ ≤
      2 * (lam ^ 2 * Bφ ^ 2 * M * Real.sqrt (t / (Real.pi * α))) +
        2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  -- Step 1: Represent ⟨Z_t, φ⟩ - ⟨G_α(t), φ⟩ as a Walsh integral via slice Fubini.
  obtain ⟨_, ⟨B_t, hB_t, hB_tb⟩, hCont_t⟩ :=
    continuousOn_toLp_sheKernelIntegrand_narrowWedge hα ht.1 ht.2 lam hZ.measurable
      hM hZ_bound hφ.continuous hsupp
  have hdet_cont : ∀ s ∈ Icc t T ∩ Ioc (0 : ℝ) T, Continuous (lineHeatKernel α s) :=
    fun _ hs ↦ continuous_lineHeatKernel_of_pos hα hs.2.1
  have hfb_t := (slice_and_box_stochastic_fubini hJ α lam hZ.measurable hφ.continuous hsupp
    hB_t hB_tb hCont_t hdet_cont (narrowWedge_fb_setup hJ hZ).1
    (narrowWedge_fb_setup hJ hZ).2).1 t ⟨left_mem_Icc.mpr ht.2, ht⟩
  have hL2_pair : ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (lineHeatKernel α t) φ) ^ 2 ∂μ =
      ∫ q, shePropagatedIntegrand α lam Z φ t q.1 q.2 ^ 2
        ∂(posHalfLineSpaceTimeMeasure.prod μ) :=
    (integral_congr_ae (hfb_t.2.mono fun om hom ↦ by dsimp only at hom; rw [hom])).trans
      (hJ.isometry _ hfb_t.1).2.2
  -- Step 2: Bound the L² norm via Tonelli's theorem and the exact Gaussian kernel L² integral.
  have hL2_est : ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (lineHeatKernel α t) φ) ^ 2 ∂μ ≤
      lam ^ 2 * Bφ ^ 2 * M * Real.sqrt (t / (Real.pi * α)) := by
    obtain ⟨hMem_prop, _⟩ := hfb_t.1
    have h_int_eq := ofReal_integral_eq_lintegral_ofReal hMem_prop.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    dsimp only [Function.uncurry] at h_int_eq
    rw [hL2_pair, ← ENNReal.ofReal_le_ofReal_iff (by positivity), h_int_eq]
    have hm_sp : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        ENNReal.ofReal (shePropagatedIntegrand α lam Z φ t q.1 q.2 ^ 2)) :=
      (((measurable_shePropagatedIntegrand α lam hZ.measurable hφ.continuous.measurable).comp
        (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hm_sp.aemeasurable]
    have hpt_z : ∀ z : ℝ × ℝ, ∫⁻ om : Ω,
        ENNReal.ofReal (shePropagatedIntegrand α lam Z φ t z om ^ 2) ∂μ ≤
        ENNReal.ofReal (lam ^ 2 * Bφ ^ 2 * M) *
          if z.1 ∈ Ioo 0 t then ENNReal.ofReal (lineHeatKernel α z.1 z.2 ^ 2) else 0 := by
      intro ⟨r, y⟩
      by_cases hr : r ∈ Ioo 0 t
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hr hn]
        have hr_ioc : r ∈ Ioc (0 : ℝ) T := ⟨hr.1, hr.2.le.trans ht.2⟩
        have hcongr_om : (fun om : Ω ↦
            ENNReal.ofReal (shePropagatedIntegrand α lam Z φ t (r, y) om ^ 2)) =
            fun om : Ω ↦ ENNReal.ofReal ((lam ^ 2 * lineHeatPropagator α (t - r) φ y ^ 2) *
              Z om ⟨r, hr_ioc⟩ y ^ 2) := funext fun om ↦ by
          rw [shePropagatedIntegrand_of_mem _ _ _ _ ⟨ht, hr.1, hr.2⟩]; congr 1; ring
        have hle_om : ∀ om : Ω,
            ENNReal.ofReal ((lam ^ 2 * lineHeatPropagator α (t - r) φ y ^ 2) *
              Z om ⟨r, hr_ioc⟩ y ^ 2) ≤
            ENNReal.ofReal (lam ^ 2 * Bφ ^ 2) * ENNReal.ofReal (Z om ⟨r, hr_ioc⟩ y ^ 2) :=
          fun om ↦ by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (hBφ α (t - r) y)).1
              (abs_le.mp (hBφ α (t - r) y)).2) (sq_nonneg _)
        have hm_Z : Measurable (fun om : Ω ↦ Z om ⟨r, hr_ioc⟩ y) :=
          (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable.comp
            ((continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable.comp
              hZ.measurable)
        rw [hcongr_om]
        refine (lintegral_mono hle_om).trans ?_
        rw [lintegral_const_mul _ (hm_Z.pow_const 2).ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal (hZ_bound ⟨r, hr_ioc⟩ y).1.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
        have hmul : ENNReal.ofReal (lam ^ 2 * Bφ ^ 2) *
            ENNReal.ofReal (∫ om, Z om ⟨r, hr_ioc⟩ y ^ 2 ∂μ) ≤
            ENNReal.ofReal (lam ^ 2 * Bφ ^ 2) *
            ENNReal.ofReal (M * lineHeatKernel α r y ^ 2) := by
          gcongr; exact (hZ_bound ⟨r, hr_ioc⟩ y).2
        exact hmul.trans_eq (by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring)
      · have h0 : ∀ om : Ω, shePropagatedIntegrand α lam Z φ t (r, y) om = 0 := fun om ↦
          shePropagatedIntegrand_of_not_mem _ _ _ _ (fun h ↦ hr ⟨h.2.1, h.2.2⟩) om
        simp [h0]
    have hm_k2 : Measurable (fun z : ℝ × ℝ ↦
        if z.1 ∈ Ioo 0 t then ENNReal.ofReal (lineHeatKernel α z.1 z.2 ^ 2) else 0) :=
      Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
        ((measurable_lineHeatKernel_m2m α).pow_const 2).ennreal_ofReal measurable_const
    refine (lintegral_mono hpt_z).trans ?_
    rw [lintegral_const_mul _ hm_k2, posHalfLineSpaceTimeMeasure_def,
      lintegral_prod _ hm_k2.aemeasurable]
    have hinner_r : ∀ r : ℝ, (∫⁻ y : ℝ,
        if r ∈ Ioo 0 t then ENNReal.ofReal (lineHeatKernel α r y ^ 2) else 0) =
        (Ioo 0 t).indicator (fun r ↦ ENNReal.ofReal
          ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))) r := fun r ↦ by
      by_cases hr : r ∈ Ioo 0 t
      · rw [indicator_of_mem hr]; simp_rw [ite_eq_left_iff.mpr fun hn ↦ absurd hr hn]
        have heq_y : (fun y : ℝ ↦ lineHeatKernel α r y ^ 2) =
            fun y : ℝ ↦ lineHeatKernel α r (0 - y) ^ 2 := funext fun y ↦ by
          simp only [zero_sub, lineHeatKernel_neg]
        have hint_y : Integrable (fun y : ℝ ↦ lineHeatKernel α r y ^ 2) := by
          rw [heq_y]; simpa using integrable_lineHeatKernel_sq_mul_exp_abs hα hr.1 0 0
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ sq_nonneg _),
          heq_y, integral_lineHeatKernel_sq hα hr.1 0,
          show 4 * Real.pi * α * r = (4 * Real.pi * α) * r by ring,
          Real.mul_rpow (by positivity) hr.1.le]
      · rw [indicator_of_notMem hr]; simp [hr]
    simp_rw [hinner_r]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint_rpow : IntervalIntegrable (fun r : ℝ ↦
        (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hint_rpow)
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr.1.le _)),
      ← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    have h4 : (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt (Real.pi * α)) := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div,
        show 4 * Real.pi * α = 2 ^ 2 * (Real.pi * α) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h4, show (1 / (2 * Real.sqrt (Real.pi * α))) * (Real.sqrt t / (1 / 2)) =
        Real.sqrt (t / (Real.pi * α)) by rw [Real.sqrt_div ht.1.le]; field_simp,
      ← ENNReal.ofReal_mul (by positivity)]
  -- Step 3: Split ⟨Z_t, φ⟩ - φ(0) via (a + b)² ≤ 2a² + 2b².
  have hdiff_mem : MemLp (fun om : Ω ↦ lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (lineHeatKernel α t) φ) 2 μ :=
    (hJ.isometry _ hfb_t.1).1.ae_eq hfb_t.2.symm
  have hint_p := hdiff_mem.integrable_sq
  have hint1 : Integrable (fun om : Ω ↦ (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2) μ :=
    ((hdiff_mem.add (memLp_const (lineSpatialPairing (lineHeatKernel α t) φ - φ 0))).ae_eq
      (.of_forall fun om ↦ by dsimp only [Pi.add_apply]; ring)).integrable_sq
  have hsq_sum : ∀ om : Ω, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ≤
      2 * (lineSpatialPairing (Z om ⟨t, ht⟩) φ -
        lineSpatialPairing (lineHeatKernel α t) φ) ^ 2 +
      2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 := fun om ↦ by
    nlinarith [sq_nonneg ((lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (lineHeatKernel α t) φ) -
      (lineSpatialPairing (lineHeatKernel α t) φ - φ 0))]
  calc ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ
    _ ≤ ∫ om, (2 * (lineSpatialPairing (Z om ⟨t, ht⟩) φ -
          lineSpatialPairing (lineHeatKernel α t) φ) ^ 2 +
        2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2) ∂μ :=
        integral_mono hint1 ((hint_p.const_mul 2).add (integrable_const _)) hsq_sum
    _ = 2 * ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ -
          lineSpatialPairing (lineHeatKernel α t) φ) ^ 2 ∂μ +
        2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 := by
        rw [integral_add (hint_p.const_mul 2) (integrable_const _),
          MeasureTheory.integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 2 * (lam ^ 2 * Bφ ^ 2 * M * Real.sqrt (t / (Real.pi * α))) +
        2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2 := by linarith

private lemma narrowWedge_init_tendsto {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ if ht : t ∈ Ioc (0 : ℝ) T then
      ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0) := by
  by_cases hT : 0 < T
  · obtain ⟨M, hM, hZ_bound⟩ := hZ.growth
    obtain ⟨Bφ, _, _, hBφ⟩ := abs_lineHeatPropagator_le hφ.continuous hsupp
    have htend_rhs : Tendsto (fun t : ℝ ↦
        2 * (lam ^ 2 * Bφ ^ 2 * M * Real.sqrt (t / (Real.pi * α))) +
          2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦
          2 * (lam ^ 2 * Bφ ^ 2 * M * Real.sqrt (t / (Real.pi * α)))) (𝓝[>] 0) (𝓝 0) := by
        have hs := ((continuous_id.div_const (Real.pi * α)).sqrt.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using ((tendsto_const_nhds.mul hs).const_mul 2)
      have h2 : Tendsto (fun t : ℝ ↦
          2 * (lineSpatialPairing (lineHeatKernel α t) φ - φ 0) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hs := ((tendsto_lineSpatialPairing_lineHeatKernel hα hφ.continuous hsupp).sub
          (tendsto_const_nhds (x := φ 0))).pow 2
        simpa using (tendsto_const_nhds.mul hs)
      simpa using h1.add h2
    refine squeeze_zero' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
      (eventually_of_mem (Ioo_mem_nhdsGT hT) fun t ht ↦ ?_) htend_rhs
    · by_cases hmem : t ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left hmem]; exact integral_nonneg fun _ ↦ sq_nonneg _
      · rw [dite_eq_right hmem]
    · have hmem : t ∈ Ioc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
      rw [dite_eq_left hmem]
      exact narrowWedge_init_L2_bound hα hJ hZ hφ hsupp hM hZ_bound hBφ hmem
  · refine tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
    dsimp only; rw [dite_eq_right (fun (ht : t ∈ Ioc 0 T) ↦ hT (ht.1.trans_le ht.2))]

private lemma narrowWedge_posLinearMartingale_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Ioc (0 : ℝ) T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {Hfull : ℝ × ℝ → Ω → ℝ}
    (hHfull_def : Hfull = fun z om ↦ if hz : ε < z.1 ∧ z.1 ≤ T then
      lam * φ z.2 * Z om ⟨z.1, ⟨hε.1.trans hz.1, hz.2⟩⟩ z.2 else 0)
    (hHfull : IsLinePredictableWalshIntegrand μ ℱ T Hfull)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    shePosLinearMartingale α ε Z φ t =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t then Hfull z om else 0) := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  subst hHfull_def
  -- Step 1: Establish L²-continuity of propagated narrow-wedge integrands for φ and φ''.
  obtain ⟨M, hM, hZ_bound⟩ := hZ.growth
  have hddφ := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  have hsupp_dd := hsupp.deriv.deriv
  have hdet_cont : ∀ s ∈ Icc ε T ∩ Ioc (0 : ℝ) T, Continuous (lineHeatKernel α s) :=
    fun _ hs ↦ continuous_lineHeatKernel_of_pos hα hs.2.1
  have hdet_meas : Measurable (Function.uncurry (fun s x ↦ lineHeatKernel α s x)) :=
    measurable_lineHeatKernel_m2m α
  obtain ⟨_, ⟨B_φ, hB_φ, hB_φ_b⟩, hCont_φ⟩ :=
    continuousOn_toLp_sheKernelIntegrand_narrowWedge hα hε.1 hε.2 lam hZ.measurable hM
      hZ_bound hφ.continuous hsupp
  obtain ⟨_, ⟨B_dd, hB_dd, hB_dd_b⟩, hCont_dd⟩ :=
    continuousOn_toLp_sheKernelIntegrand_narrowWedge hα hε.1 hε.2 lam hZ.measurable hM
      hZ_bound hddφ.continuous hsupp_dd
  have hfb_φ := slice_and_box_stochastic_fubini hJ α lam hZ.measurable hφ.continuous hsupp
    hB_φ hB_φ_b hCont_φ hdet_cont (narrowWedge_fb_setup hJ hZ).1
    (narrowWedge_fb_setup hJ hZ).2
  have hfb_dd := slice_and_box_stochastic_fubini hJ α lam hZ.measurable hddφ.continuous hsupp_dd
    hB_dd hB_dd_b hCont_dd hdet_cont (narrowWedge_fb_setup hJ hZ).1
    (narrowWedge_fb_setup hJ hZ).2
  rcases eq_or_lt_of_le ht.1 with rfl | hεt
  · -- Step 2: At t = ε, both the shifted linear martingale and truncated integral vanish a.e.
    have h0_m : shePosLinearMartingale α ε Z φ ε = 0 := by
      ext om; rw [shePosLinearMartingale_of_mem _ _ _ _ ⟨hε.1, le_rfl, hε.2⟩]; simp
    have h0_ae : Function.uncurry (fun z om ↦ if z.1 ≤ ε then
        (if hz : ε < z.1 ∧ z.1 ≤ T then
          lam * φ z.2 * Z om ⟨z.1, ⟨hε.1.trans hz.1, hz.2⟩⟩ z.2 else 0) else 0) =ᵐ[
        posHalfLineSpaceTimeMeasure.prod μ] 0 := Filter.Eventually.of_forall fun ⟨z, om⟩ ↦ by
      change (if z.1 ≤ ε then _ else 0) = 0
      by_cases hz : z.1 ≤ ε
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz hn, dite_eq_right fun h ↦ not_lt.mpr hz h.1]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hz]
    rw [h0_m]
    exact ((IsLineWalshIntegralFor.congr_ae hJ (isLinePredictableWalshIntegrand_ite_fst_le hHfull)
      h0_ae).trans hJ.map_zero_ae_eq).symm
  · -- Step 3: For ε < t ≤ T, apply slice/box Fubini and cancel the heat-kernel Duhamel terms.
    have hslice_t := hfb_φ.1 t ⟨ht, ⟨hε.1.trans hεt, ht.2⟩⟩
    have hslice_ε := hfb_φ.1 ε ⟨left_mem_Icc.mpr hε.2, ⟨hε.1, hε.2⟩⟩
    have hZ_int : ∀ om : Ω, IntervalIntegrable (fun s : ℝ ↦
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
          (deriv (deriv φ))) volume ε t := fun om ↦
      intervalIntegrable_lineSpatialPairing_Ioc hεt.le hε.1 ht.2 (Z om) hddφ.continuous hsupp_dd
    have hdet_int : IntervalIntegrable (fun s : ℝ ↦
        lineSpatialPairing (lineHeatKernel α s) (deriv (deriv φ))) volume ε t := by
      simp_rw [lineSpatialPairing_lineHeatKernel_eq_propagator]
      simpa only [sub_zero] using intervalIntegrable_lineHeatPropagator_sub (α := α) (r := 0)
        hε.1.le hεt.le hddφ.continuous hsupp_dd 0
    have hbox := hfb_dd.2 ε t hεt (fun s hs ↦ ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩,
      ⟨hε.1.trans hs.1, hs.2.le.trans ht.2⟩⟩) hdet_meas hZ_int hdet_int
    let HboxInt : ℝ × ℝ → Ω → ℝ := fun z om ↦
      ∫ s in Ioo ε t, shePropagatedIntegrand α lam Z (deriv (deriv φ)) s z om
    let Hdiff : ℝ × ℝ → Ω → ℝ :=
      shePropagatedIntegrand α lam Z φ t - shePropagatedIntegrand α lam Z φ ε - (α / 2) • HboxInt
    have hdiff_pred1 : IsLinePredictableWalshIntegrand μ ℱ T
        (shePropagatedIntegrand α lam Z φ t - shePropagatedIntegrand α lam Z φ ε) :=
      isLinePredictableWalshIntegrand_sub hslice_t.1 hslice_ε.1
    have hHdiff_pred : IsLinePredictableWalshIntegrand μ ℱ T Hdiff :=
      isLinePredictableWalshIntegrand_sub hdiff_pred1
        (isLinePredictableWalshIntegrand_smul (α / 2) hbox.1)
    have hJ_comb : shePosLinearMartingale α ε Z φ t =ᵐ[μ] J Hdiff := by
      have hsub1 := ProbabilityTheory.SheCore.IsLineWalshIntegralFor.map_sub hJ hdiff_pred1
        (isLinePredictableWalshIntegrand_smul (α / 2) hbox.1)
      have hsub2 := ProbabilityTheory.SheCore.IsLineWalshIntegralFor.map_sub hJ hslice_t.1
        hslice_ε.1
      have hsmul_ae := hJ.map_smul (α / 2) HboxInt hbox.1
      have hdet0 := deterministic_duhamel_narrowWedge_zero hα hε.1 hεt.le hφ hsupp
      filter_upwards [hslice_t.2, hslice_ε.2, hbox.2, hsub1, hsub2, hsmul_ae]
        with om hst hsε hb_ae h1 h2 hsm
      rw [shePosLinearMartingale_of_mem _ _ _ _ ⟨hε.1, hεt.le, ht.2⟩]
      have hL : lineSpatialPairing (Z om ⟨t, ⟨hε.1.trans hεt, ht.2⟩⟩) φ -
          lineSpatialPairing (Z om ⟨ε, ⟨hε.1, hε.2⟩⟩) φ -
          (α / 2) * ∫ s in ε..t, lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ)) =
          ((lineSpatialPairing (Z om ⟨t, ⟨hε.1.trans hεt, ht.2⟩⟩) φ -
              lineSpatialPairing (lineHeatKernel α t) φ) -
            (lineSpatialPairing (Z om ⟨ε, ⟨hε.1, hε.2⟩⟩) φ -
              lineSpatialPairing (lineHeatKernel α ε) φ)) -
            (α / 2) * ((∫ s in ε..t, lineSpatialPairing
                (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))) -
              ∫ s in ε..t, lineSpatialPairing (lineHeatKernel α s) (deriv (deriv φ))) := by
        linarith
      rw [Pi.sub_apply] at h2; rw [Pi.smul_apply, smul_eq_mul] at hsm
      rw [hL, hst, hsε, hb_ae, ← h2, ← hsm]; exact h1.symm
    exact hJ_comb.trans (IsLineWalshIntegralFor.congr_ae hJ hHdiff_pred
      (duhamel_pos_kernel_ae_eq hα hε.1.le hεt ht.2 hφ hsupp Z))

/-- **Narrow-wedge mild-to-martingale theorem**: every narrow-wedge ($\delta_0$) mild SHE
solution `IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z` with diffusivity $\alpha > 0$ solves the
narrow-wedge Bertini–Giacomin martingale problem
`IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z`, including the $L^2(\mu)$ Dirac initial trace
$\langle Z_t, \varphi \rangle \to \varphi(0)$ as $t \downarrow 0^+$. -/
theorem isNarrowWedgeSheMartingaleSolution_of_mild {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z) :
    IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z := by
  have _ : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨inferInstance, hZ.measurable, hZ.adapted, hZ.growth,
    fun φ hφ hsupp ↦ narrowWedge_init_tendsto hα hJ hZ hφ hsupp,
    fun ε hε φ hφ hsupp ↦ ?_⟩
  -- Step 1: Identify shePosLinearMartingale α ε Z φ t with J (1_{r ≤ t} Hfull) on [ε, T].
  let Hfull : ℝ × ℝ → Ω → ℝ := fun z om ↦
    if hz : ε < z.1 ∧ z.1 ≤ T then
      lam * φ z.2 * Z om ⟨z.1, ⟨hε.1.trans hz.1, hz.2⟩⟩ z.2
    else 0
  have hHfull : IsLinePredictableWalshIntegrand μ ℱ T Hfull :=
    isLinePredictableWalshIntegrand_spatialPairing_Ioc hα hε.1 hε.2.le hZ.measurable hZ.adapted
      hZ.growth lam hφ.continuous hsupp
  have hM_ae : ∀ t ∈ Icc ε T, shePosLinearMartingale α ε Z φ t =ᵐ[μ]
      J (fun z om ↦ if z.1 ≤ t then Hfull z om else 0) := fun t ht ↦
    narrowWedge_posLinearMartingale_ae_eq hα ⟨hε.1, hε.2.le⟩ hJ hZ hφ hsupp rfl hHfull ht
  -- Step 2: Transfer L²-membership, linear martingale property, and quadratic variation on [ε, T].
  have hM_mem : ∀ t ∈ Icc ε T, MemLp (shePosLinearMartingale α ε Z φ t) 2 μ := fun t ht ↦
    (hJ.isometry _ (isLinePredictableWalshIntegrand_ite_fst_le hHfull)).1.ae_eq (hM_ae t ht).symm
  have hM_mart : IsAeMartingaleOn μ ℱ ε T (shePosLinearMartingale α ε Z φ) :=
    isAeMartingaleOn_congr_ae
      (isAeMartingaleOn_mono
        (ProbabilityTheory.SheCore.IsLineWalshIntegralFor.isAeMartingaleOn hJ hHfull)
        (Icc_subset_Icc hε.1.le le_rfl))
      fun t ht ↦ (hM_ae t ht).symm
  have hQ_mart : IsAeMartingaleOn μ ℱ ε T (shePosQuadMartingale α lam ε Z φ) := by
    refine isAeMartingaleOn_congr_ae (isAeMartingaleOn_mono
      (IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub_iterated hJ hHfull)
      (Icc_subset_Icc hε.1.le le_rfl))
      fun t ht ↦ ?_
    filter_upwards [hM_ae t ht] with om hom
    rw [shePosQuadMartingale_of_mem _ _ _ _ _ ⟨hε.1, ht.1, ht.2⟩, hom]; congr 1
    let Zsq : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := pathSq (Z om)
    have hint_sq : IntervalIntegrable (fun s : ℝ ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Zsq ⟨s, hs⟩ else 0) (fun x ↦ φ x ^ 2)) volume ε t :=
      intervalIntegrable_lineSpatialPairing_Ioc ht.1 hε.1 ht.2 Zsq (ψ := fun x ↦ φ x ^ 2)
        (hφ.continuous.pow 2) (hsupp.comp_left (zero_pow two_ne_zero))
    exact quadVar_pairing_eq_Ioc hε.1.le ht.1 ht.2 lam φ Hfull Z (fun _ _ ↦ rfl) om hint_sq
  exact ⟨hM_mem, hM_mart, hQ_mart⟩

end NarrowWedgeMildToMartingale

/-! ### Canonical Nontrivial Existence and Internal Zero-Coupling Sanity Checks -/

section StandardAxiomsWitnesses

private theorem isWholeLineSheMartingaleSolution_of_mild_exp_witness {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    IsWholeLineSheMartingaleSolution μ ℱ T α 0 ⟨Real.exp, Real.continuous_exp⟩
      (fun _ ↦ lineCaloricExpPath α T) :=
  isWholeLineSheMartingaleSolution_of_mild hα hJ
    (isWholeLineMildSheSolution_zero_coupling_exp hα hJ)

private theorem isNarrowWedgeSheMartingaleSolution_of_mild_witness {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    IsNarrowWedgeSheMartingaleSolution μ ℱ T α 0 (fun _ ↦ lineNarrowWedgeCaloricPath α T) :=
  isNarrowWedgeSheMartingaleSolution_of_mild hα hJ
    (isNarrowWedgeMildSheSolution_zero_coupling hα hJ).1

/-- **Nontrivial interacting whole-line existence** (proved under standard Lean axioms,
$\lambda = 1$, $z_0(x) = e^x$): for any $\alpha > 0$ and $T > 0$, there exists a `[Nontrivial]`
probability space in universe `u` carrying a space-time white noise, Walsh integral, and continuous
mild SHE solution that also solves the Bertini–Giacomin martingale problem. -/
theorem exists_isWholeLineSheMartingaleSolution_of_mild_nontrivial.{u} (α T : ℝ) (hα : 0 < α)
    (hT : 0 < T) :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧
      IsWholeLineMildSheSolution μ ℱ T J α 1 ⟨Real.exp, Real.continuous_exp⟩ Z ∧
      IsWholeLineSheMartingaleSolution μ ℱ T α 1 ⟨Real.exp, Real.continuous_exp⟩ Z := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, Z, hJ, hZ⟩ :=
    exists_canonical_isWholeLineMildSheSolution_nontrivial.{u} α T hα hT
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, Z, hJ, hZ,
    isWholeLineSheMartingaleSolution_of_mild hα hJ hZ⟩

/-- **Narrow-wedge nontrivial interacting existence** (proved under standard Lean axioms,
$\alpha = \lambda = T = 1$): there exists a `[Nontrivial]` probability space in universe `u`
carrying a space-time white noise, Walsh integral, and narrow-wedge mild SHE solution that solves
the narrow-wedge Bertini–Giacomin martingale problem. -/
theorem exists_isNarrowWedgeSheMartingaleSolution_of_mild_nontrivial.{u} :
    ∃ (Ω : Type u) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Ioc (0 : ℝ) 1, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsNarrowWedgeMildSheSolution μ ℱ 1 J 1 1 Z ∧
      IsNarrowWedgeSheMartingaleSolution μ ℱ 1 1 1 Z := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{u} 1
  obtain ⟨Z, hZ, _⟩ := exists_isNarrowWedgeMildSheSolution zero_lt_one zero_lt_one hJ 1
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, Z, hJ, hZ,
    isNarrowWedgeSheMartingaleSolution_of_mild zero_lt_one hJ hZ⟩

end StandardAxiomsWitnesses

end PaperLib.ProbabilityTheory.SheCore
