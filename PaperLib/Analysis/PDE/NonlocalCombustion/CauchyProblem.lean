module

public import PaperLib.Analysis.PDE.NonlocalCombustion.SemicontinuousComparison

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# The Nonlocal Heaviside Cauchy Problem: Asymptotics and Global Existence

## Mathematical Overview

For nonlocal reaction-diffusion equations
\[
  \partial_t u(t, x) = \mathcal{D}_J[u(t, \cdot)](x) + f(u(t, x)), \qquad t > 0,\ x \in \mathbb{R},
  \qquad u(0, x) = \mathbf{1}_{(-\infty, 0]}(x),
\]
driven by a heavy-tailed jump kernel $J$ of fractional order $s \in (0, 1/2]$ and an ignition
nonlinearity $f$, two distinct regularity regimes arise:
- When $J$ is singular near $0$ (such as the fractional Laplacian kernel $|z|^{-1-2s}$), solutions
  smooth instantaneously for $t > 0$ (`IsClassicalHeavisideSolution`), with a point discontinuity
  only at $(0, 0)$.
- When $J \in L^1(\mathbb{R})$ (such as `heavyTailConvKernel s`), the nonlocal operator is bounded
  on $L^\infty(\mathbb{R})$ and the Cauchy solution retains a standing spatial jump at $x = 0$ for
  all $t \ge 0$, while remaining jointly upper semicontinuous on $[0, \infty) \times \mathbb{R}$ and
  jointly lower semicontinuous after right-continuous regularization $u^+(t, x)$ at $x = 0$.

This module unifies both regimes via `IsNonlocalHeavisideSolution` and establishes:
1. Embedding `IsClassicalHeavisideSolution.isNonlocalHeavisideSolution` of classical positive-time
   smoothing solutions into `IsNonlocalHeavisideSolution`.
2. Automatic $[0, 1]$ range invariance (`IsNonlocalHeavisideSolution.mem_Icc_zero_one`), explicit
   $O((1 + x^2)^{-s})$ upper power-tail decay
   (`IsNonlocalHeavisideSolution.exists_upper_power_tail`),
   right spatial limit $\lim_{x \to +\infty} u(t, x) = 0$
   (`IsNonlocalHeavisideSolution.tendsto_atTop_zero`), and boundedness above of all positive
   superlevel sets $\{x \in \mathbb{R} : \lambda \le u(t, x)\}$
   (`IsNonlocalHeavisideSolution.bddAbove_superlevel`).
3. Global Cauchy existence (`exists_isNonlocalHeavisideSolution_of_integrable`) for every integrable
   nonlocal jump kernel $J \in L^1(\mathbb{R})$ and locally Lipschitz ignition nonlinearity $f$,
   constructed via `ODE.globalSolution` on
   $C_b((-\infty, 0], \mathbb{R}) \times C_b([0, \infty), \mathbb{R})$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace PaperLib.NonlocalCombustion

/-! ### 1. Heaviside Cauchy Solutions and Classical Smoothing Specialization -/

section HeavisideCauchy

/-- Right-continuous regularization of a space-time profile at the initial jump location `x = 0`. -/
def rightContinuousProfile (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x = 0 then limUnder (𝓝[>] (0 : ℝ)) (u t) else u t x

/-- Definitional formula for `rightContinuousProfile`. -/
theorem rightContinuousProfile_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    rightContinuousProfile u t x =
      if x = 0 then limUnder (𝓝[>] (0 : ℝ)) (u t) else u t x := by rfl

/-- Away from `x = 0`, `rightContinuousProfile u t x` coincides with `u t x`. -/
@[simp, grind =]
theorem rightContinuousProfile_of_ne_zero (u : ℝ → ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    rightContinuousProfile u t x = u t x := by
  simp [rightContinuousProfile_def, hx]

/-- At `x = 0`, `rightContinuousProfile u t 0` is the right-hand spatial limit of `u t`. -/
@[simp, grind =]
theorem rightContinuousProfile_zero (u : ℝ → ℝ → ℝ) (t : ℝ) :
    rightContinuousProfile u t 0 = limUnder (𝓝[>] (0 : ℝ)) (u t) := by
  simp [rightContinuousProfile_def]

/-- If `u t` is continuous at `0`, then `rightContinuousProfile u t = u t` everywhere. -/
theorem rightContinuousProfile_eq_of_continuousAt {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hc : ContinuousAt (u t) 0) (x : ℝ) :
    rightContinuousProfile u t x = u t x := by
  by_cases hx : x = 0
  · subst hx
    rw [rightContinuousProfile_zero]
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  · exact rightContinuousProfile_of_ne_zero u t hx

/-- Nonlocal Cauchy solution predicate for the Heaviside step initial condition
`u 0 = Set.indicator (Iic 0) 1` on `[0, ∞) × ℝ`, encompassing both classical positive-time
smoothing solutions and piecewise-continuous $L^1$-convolution solutions. -/
def IsNonlocalHeavisideSolution (J f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, u 0 x = Set.indicator (Iic (0 : ℝ)) 1 x) ∧
    IsNonlocalUSCSubsolutionIci J f 0 u ∧
    IsNonlocalLSCSupersolutionIci J f 0 (rightContinuousProfile u) ∧
    (∀ t ≥ 0, ∀ x, rightContinuousProfile u t x ≤ u t x) ∧
    ∀ t > 0, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t = L + f (u t x))

/-- Definitional expansion of `IsNonlocalHeavisideSolution`. -/
theorem isNonlocalHeavisideSolution_def (J f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalHeavisideSolution J f u =
      ((∀ x, u 0 x = Set.indicator (Iic (0 : ℝ)) 1 x) ∧
        IsNonlocalUSCSubsolutionIci J f 0 u ∧
        IsNonlocalLSCSupersolutionIci J f 0 (rightContinuousProfile u) ∧
        (∀ t ≥ 0, ∀ x, rightContinuousProfile u t x ≤ u t x) ∧
        ∀ t > 0, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t = L + f (u t x))) := by
  rfl

/-- Characterization of `IsNonlocalHeavisideSolution`. -/
theorem isNonlocalHeavisideSolution_iff {J f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalHeavisideSolution J f u ↔
      (∀ x, u 0 x = Set.indicator (Iic (0 : ℝ)) 1 x) ∧
        IsNonlocalUSCSubsolutionIci J f 0 u ∧
        IsNonlocalLSCSupersolutionIci J f 0 (rightContinuousProfile u) ∧
        (∀ t ≥ 0, ∀ x, rightContinuousProfile u t x ≤ u t x) ∧
        ∀ t > 0, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t = L + f (u t x)) := by
  rfl

/-- At `t = 0`, `rightContinuousProfile u 0` equals the open-half-line indicator
`Set.indicator (Iio 0) 1`. -/
theorem IsNonlocalHeavisideSolution.rightContinuousProfile_init {J f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalHeavisideSolution J f u) (x : ℝ) :
    rightContinuousProfile u 0 x = Set.indicator (Iio (0 : ℝ)) 1 x := by
  obtain ⟨hinit, _⟩ := isNonlocalHeavisideSolution_iff.mp hu
  by_cases hx : x = 0
  · subst hx
    rw [rightContinuousProfile_zero, indicator_of_notMem (lt_irrefl 0)]
    have htend : Tendsto (u 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [hinit y, indicator_of_notMem (not_le.mpr hy)]
    exact htend.limUnder_eq
  · rw [rightContinuousProfile_of_ne_zero u 0 hx, hinit x]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [indicator_of_mem hlt.le, indicator_of_mem hlt]
    · rw [indicator_of_notMem (not_le.mpr hgt), indicator_of_notMem (not_lt.mpr hgt.le)]

/-- Classical positive-time smoothing solution predicate for the Heaviside Cauchy problem, where
`u` is jointly continuous on `(0, ∞) × ℝ` and on `([0, ∞) × ℝ) \ {(0, 0)}` and satisfies the
natural semicontinuity bounds `0 ≤ liminf` and `limsup ≤ 1` at `(0, 0)`. -/
def IsClassicalHeavisideSolution (J f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, u 0 x = Set.indicator (Iic (0 : ℝ)) 1 x) ∧
    ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) ∧
    (∀ x ≠ 0, ContinuousWithinAt (Function.uncurry u) (Ici 0 ×ˢ univ) (0, x)) ∧
    UpperSemicontinuousWithinAt (Function.uncurry u) (Ici 0 ×ˢ univ) (0, 0) ∧
    LowerSemicontinuousWithinAt
      (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2) (Ici 0 ×ˢ univ) (0, 0) ∧
    (∀ T, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M) ∧
    ∀ t > 0, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t = L + f (u t x))

/-- Every classical positive-time smoothing Heaviside solution satisfies
`IsNonlocalHeavisideSolution`. -/
theorem IsClassicalHeavisideSolution.isNonlocalHeavisideSolution {J f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalHeavisideSolution J f u) :
    IsNonlocalHeavisideSolution J f u := by
  obtain ⟨hinit, hcont_pos, hcont_bdry, husc0, hlsc0, hbdd, hpde⟩ := hu
  have hrc_pos : ∀ t > 0, ∀ x, rightContinuousProfile u t x = u t x := fun t ht x ↦ by
    refine rightContinuousProfile_eq_of_continuousAt ?_ x
    have hnhds : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, (0 : ℝ)) :=
      prod_mem_nhds (Ioi_mem_nhds ht) univ_mem
    have hc_pt : ContinuousAt (Function.uncurry u) (t, 0) :=
      (hcont_pos (t, 0) ⟨ht, mem_univ 0⟩).continuousAt hnhds
    exact hc_pt.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
  have hrc_zero : ∀ x, rightContinuousProfile u 0 x = Set.indicator (Iio (0 : ℝ)) 1 x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [rightContinuousProfile_zero, indicator_of_notMem (lt_irrefl 0)]
      refine (tendsto_const_nhds.congr' ?_).limUnder_eq
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [hinit y, indicator_of_notMem (not_le.mpr hy)]
    · rw [rightContinuousProfile_of_ne_zero u 0 hx, hinit x]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · rw [indicator_of_mem hlt.le, indicator_of_mem hlt]
      · rw [indicator_of_notMem (not_le.mpr hgt), indicator_of_notMem (not_lt.mpr hgt.le)]
  have hrc_eq_on : EqOn (Function.uncurry (rightContinuousProfile u))
      (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2) (Ici 0 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    dsimp [Function.uncurry]
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · by_cases hx : x = 0
      · subst hx; simp [hrc_zero 0]
      · simp [hx]
    · simp [ht_pos.ne', hrc_pos t ht_pos x]
  have hu_meas : ∀ t ∈ Ici (0 : ℝ), AEStronglyMeasurable (u t) volume := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rw [funext hinit]
      exact aestronglyMeasurable_const.indicator measurableSet_Iic
    · have hc : Continuous (u t) :=
        hcont_pos.comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨ht_pos, mem_univ x⟩
      exact hc.aestronglyMeasurable
  have hrc_meas : ∀ t ∈ Ici (0 : ℝ), AEStronglyMeasurable (rightContinuousProfile u t) volume :=
      fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rw [funext hrc_zero]
      exact aestronglyMeasurable_const.indicator measurableSet_Iio
    · rw [funext (hrc_pos t ht_pos)]
      exact hu_meas t ht
  have hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · by_cases hx : x = 0
      · subst hx; exact husc0
      · exact (hcont_bdry x hx).upperSemicontinuousWithinAt
    · have hnhds : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
        prod_mem_nhds (Ioi_mem_nhds ht_pos) univ_mem
      have hc_at : ContinuousAt (Function.uncurry u) (t, x) :=
        (hcont_pos (t, x) ⟨ht_pos, mem_univ x⟩).continuousAt hnhds
      exact hc_at.continuousWithinAt.upperSemicontinuousWithinAt
  have hrc_lsc : LowerSemicontinuousOn
      (Function.uncurry (rightContinuousProfile u)) (Ici 0 ×ˢ univ) := by
    have hlsc_aux : LowerSemicontinuousOn
        (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2) (Ici 0 ×ˢ univ) := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
      · by_cases hx : x = 0
        · subst hx; exact hlsc0
        · have hev : (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2)
              =ᶠ[𝓝[Ici 0 ×ˢ univ] (0, x)] Function.uncurry u := by
            have hopen : IsOpen {p : ℝ × ℝ | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
            filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx)] with p hp
            have hp2 : p.2 ≠ 0 := hp
            simp [Function.uncurry, hp2]
          have hc_eq : ContinuousWithinAt
              (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2)
              (Ici 0 ×ˢ univ) (0, x) :=
            (hcont_bdry x hx).congr_of_eventuallyEq hev (by simp [Function.uncurry, hx])
          exact hc_eq.lowerSemicontinuousWithinAt
      · have hnhds : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, x) :=
          prod_mem_nhds (Ioi_mem_nhds ht_pos) univ_mem
        have hc_at : ContinuousAt (Function.uncurry u) (t, x) :=
          (hcont_pos (t, x) ⟨ht_pos, mem_univ x⟩).continuousAt hnhds
        have hev : (fun p : ℝ × ℝ ↦ if p.1 = 0 ∧ p.2 = 0 then 0 else u p.1 p.2)
            =ᶠ[𝓝 (t, x)] Function.uncurry u := by
          filter_upwards [hnhds] with p hp
          have hp1 : p.1 ≠ 0 := (mem_Ioi.mp hp.1).ne'
          simp [Function.uncurry, hp1]
        exact (hc_at.congr hev.symm).continuousWithinAt.lowerSemicontinuousWithinAt
    intro p hp
    refine lowerSemicontinuousWithinAt_iff.mpr fun y hy ↦ ?_
    rw [hrc_eq_on hp] at hy
    have hev : Function.uncurry (rightContinuousProfile u) =ᶠ[𝓝[Ici 0 ×ˢ univ] p]
        (fun q : ℝ × ℝ ↦ if q.1 = 0 ∧ q.2 = 0 then 0 else u q.1 q.2) :=
      eventually_nhdsWithin_of_forall fun q hq ↦ hrc_eq_on hq
    filter_upwards [hev, lowerSemicontinuousWithinAt_iff.mp (hlsc_aux p hp) y hy] with q hq1 hq2
    rwa [hq1]
  have hrc_le : ∀ t ≥ 0, ∀ x, rightContinuousProfile u t x ≤ u t x := fun t ht x ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hrc_zero x, hinit x]
      exact indicator_le_indicator_of_subset Iio_subset_Iic_self (fun _ ↦ zero_le_one) x
    · exact (hrc_pos t ht_pos x).le
  have hrc_bdd : ∀ T, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |rightContinuousProfile u t x| ≤ M := fun T ↦ by
    obtain ⟨M, hM⟩ := hbdd T
    refine ⟨max M 1, fun t ht x ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hrc_zero x]
      by_cases hx : x ∈ Iio (0 : ℝ)
      · rw [indicator_of_mem hx, Pi.one_apply, abs_one]; exact le_max_right M 1
      · rw [indicator_of_notMem hx, abs_zero]
        exact zero_le_one.trans (le_max_right M 1)
    · rw [hrc_pos t ht_pos x]
      exact (hM t ht x).trans (le_max_left M 1)
  refine isNonlocalHeavisideSolution_iff.mpr
    ⟨hinit, isNonlocalUSCSubsolutionIci_iff.mpr ⟨hu_usc, hu_meas, hbdd, fun t ht x ↦ ?_⟩,
      isNonlocalLSCSupersolutionIci_iff.mpr ⟨hrc_lsc, hrc_meas, hrc_bdd, fun t ht x ↦ ?_⟩,
      hrc_le, hpde⟩
  · obtain ⟨hd, L, hL, heq⟩ := hpde t ht x
    exact ⟨hd, L, hL, heq.le⟩
  · obtain ⟨hd, L, hL, heq⟩ := hpde t ht x
    have hev_t : (fun τ ↦ rightContinuousProfile u τ x) =ᶠ[𝓝 t] fun τ ↦ u τ x := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      exact hrc_pos τ hτ x
    refine ⟨hd.congr_of_eventuallyEq hev_t, L, ?_, ?_⟩
    · rwa [funext (hrc_pos t ht)]
    · rw [hev_t.deriv_eq, hrc_pos t ht x]
      exact heq.ge

end HeavisideCauchy

/-! ### 2. Range Invariance, Upper Power-Tail Decay, and Superlevel Boundedness -/

section Asymptotics

private lemma abs_clamp_zero_one_sub_le (x y : ℝ) :
    |max (0 : ℝ) (min x 1) - max 0 (min y 1)| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 := neg_abs_le (a - b)
    have h2 := le_abs_self (a - b)
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]
    have h1 := neg_abs_le (a - b)
    have h2 := le_abs_self (a - b)
    rcases le_total (0 : ℝ) a with ha | ha <;> rcases le_total (0 : ℝ) b with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;> constructor <;> linarith
  exact (hmax _ _).trans (hmin x y)

private lemma clamp_zero_one_mem_Icc (w : ℝ) : max (0 : ℝ) (min w 1) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Maximum-principle `[0, 1]` range invariance for any `IsNonlocalHeavisideSolution` when
`0 ≤ f 0` and `f 1 ≤ 0`. -/
theorem IsNonlocalHeavisideSolution.mem_Icc_zero_one {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0)
    (hu : IsNonlocalHeavisideSolution J f u) :
    ∀ t ≥ 0, ∀ x, 0 ≤ rightContinuousProfile u t x ∧ u t x ≤ 1 := by
  obtain ⟨hinit, hu_usc, hrc_lsc, _, _⟩ := isNonlocalHeavisideSolution_iff.mp hu
  intro t ht x
  have hlow := nonlocal_parabolic_usc_lsc_comparison_Ici hJ hs hf
    (IsNonlocalSubsolutionIci.of_const hf0).isNonlocalUSCSubsolutionIci hrc_lsc
    (fun y ↦ by
      rw [hu.rightContinuousProfile_init y]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) y) t ht x
  have hhigh := nonlocal_parabolic_usc_lsc_comparison_Ici hJ hs hf
    hu_usc (IsNonlocalSupersolutionIci.of_const hf1).isNonlocalLSCSupersolutionIci
    (fun y ↦ by
      rw [hinit y]
      by_cases hy : y ∈ Iic (0 : ℝ) <;> simp [hy]) t ht x
  exact ⟨hlow, hhigh⟩

/-- Algebraic `O((1 + x ^ 2) ^ (-s))` upper tail bound for every `IsNonlocalHeavisideSolution`
under `IsNonlocalJumpKernel` and `IsIgnitionNonlinearity`. -/
theorem IsNonlocalHeavisideSolution.exists_upper_power_tail {s J₀ J₁ R₀ θ : ℝ} {J f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : IsIgnitionNonlinearity θ f)
    (hf_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalHeavisideSolution J f u) :
    ∃ C > 0, ∀ t ≥ 0, ∀ x ≥ 0,
      u t x ≤ 5 * Real.exp (C * t) * (1 + x ^ 2) ^ (-s) := by
  have hs1 : s ≤ 1 := by linarith [hJ.s_le_half]
  obtain ⟨hθ0, _, hf1, hf_le_θ, _⟩ := isIgnitionNonlinearity_iff.mp hf
  have hf0 : f 0 = 0 := hf_le_θ 0 hθ0.le
  have hrange := hu.mem_Icc_zero_one hJ hs hf_lip hf0.ge hf1.le
  obtain ⟨hinit, hu_usc_sub, _, hrc_le, _⟩ := isNonlocalHeavisideSolution_iff.mp hu
  obtain ⟨hu_usc, hu_meas, hu_bdd, hu_pde⟩ := isNonlocalUSCSubsolutionIci_iff.mp hu_usc_sub
  obtain ⟨C_Φ, hC_Φ, hΦ_op⟩ := exists_hasNonlocalDiffOp_nonlocalCauchyTailMajorant_le hJ hs
  obtain ⟨K₁, hK₁⟩ := hf_lip 0 1
  let f_trunc : ℝ → ℝ := fun w ↦ f (max 0 (min w 1))
  have hf_trunc_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f_trunc (Icc a b) := by
    intro a b
    refine ⟨K₁, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    have hd := hK₁.dist_le_mul _ (clamp_zero_one_mem_Icc x) _ (clamp_zero_one_mem_Icc y)
    rw [Real.dist_eq, Real.dist_eq] at hd ⊢
    exact hd.trans (mul_le_mul_of_nonneg_left (abs_clamp_zero_one_sub_le x y) K₁.coe_nonneg)
  have hf_trunc_le : ∀ w ≥ 0, f_trunc w ≤ (K₁ : ℝ) * w := fun w hw ↦ by
    have hd := hK₁.dist_le_mul _ (clamp_zero_one_mem_Icc w) 0 ⟨le_rfl, zero_le_one⟩
    rw [hf0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_max_left 0 (min w 1))] at hd
    have hmin_le : max 0 (min w 1) ≤ w := max_le hw (min_le_left w 1)
    exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hmin_le K₁.coe_nonneg))
  let C : ℝ := C_Φ + (K₁ : ℝ)
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg hC_Φ K₁.coe_nonneg
  refine ⟨C, hC_pos, fun t ht x hx ↦ ?_⟩
  have hu_trunc : IsNonlocalUSCSubsolutionIci J f_trunc 0 u := by
    refine isNonlocalUSCSubsolutionIci_iff.mpr ⟨hu_usc, hu_meas, hu_bdd, fun τ hτ y ↦ ?_⟩
    obtain ⟨hd, L, hL, hle⟩ := hu_pde τ hτ y
    have hy0 : 0 ≤ u τ y := (hrange τ hτ.le y).1.trans (hrc_le τ hτ.le y)
    have hy1 : u τ y ≤ 1 := (hrange τ hτ.le y).2
    have hft : f_trunc (u τ y) = f (u τ y) := by
      dsimp [f_trunc]; rw [min_eq_left hy1, max_eq_right hy0]
    exact ⟨hd, L, hL, hft ▸ hle⟩
  let V : ℝ → ℝ → ℝ := fun τ y ↦ Real.exp (C * τ) * nonlocalCauchyTailMajorant s y
  have hV_super : IsNonlocalSupersolutionIci J f_trunc 0 V := by
    refine isNonlocalSupersolutionIci_iff.mpr ⟨?_, ?_, fun τ _hτ y ↦ ?_⟩
    · have hc : Continuous (Function.uncurry V) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          ((contDiff_nonlocalCauchyTailMajorant s).continuous.comp continuous_snd))
      exact hc.continuousOn
    · intro T
      refine ⟨3 * Real.exp (C * max T 0), fun τ hτ y ↦ ?_⟩
      have hΦ_pos : 0 < nonlocalCauchyTailMajorant s y :=
        lt_trans (Real.rpow_pos_of_pos (by positivity) _)
          (nonlocalCauchyTailMajorant_bounds hs.le hs1 y).1
      have hΦ_le3 := (nonlocalCauchyTailMajorant_bounds hs.le hs1 y).2.2.1
      dsimp [V]
      rw [abs_of_pos (mul_pos (Real.exp_pos _) hΦ_pos), mul_comm]
      exact mul_le_mul hΦ_le3
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτ.2.trans (le_max_left T 0)) hC_pos.le))
        (Real.exp_pos _).le (by norm_num)
    · obtain ⟨L, hL, hLabs⟩ := hΦ_op y
      have hd : HasDerivAt (fun τ ↦ V τ y)
          (C * Real.exp (C * τ) * nonlocalCauchyTailMajorant s y) τ := by
        have hlin : HasDerivAt (fun r : ℝ ↦ C * r) C τ := by
          simpa using (hasDerivAt_id τ).const_mul C
        convert (hlin.exp).mul_const (nonlocalCauchyTailMajorant s y) using 1
        ring
      refine ⟨hd.differentiableAt, Real.exp (C * τ) * L, hL.const_mul _, ?_⟩
      rw [hd.deriv]
      have hV_nn : 0 ≤ V τ y := mul_nonneg (Real.exp_pos _).le
        (lt_trans (Real.rpow_pos_of_pos (by positivity) _)
          (nonlocalCauchyTailMajorant_bounds hs.le hs1 y).1).le
      have hfV := hf_trunc_le (V τ y) hV_nn
      have hEL : Real.exp (C * τ) * L ≤
          C_Φ * Real.exp (C * τ) * nonlocalCauchyTailMajorant s y := by
        have := mul_le_mul_of_nonneg_left (abs_le.mp hLabs).2 (Real.exp_pos (C * τ)).le
        linarith
      dsimp [V, C] at hfV ⊢
      linarith
  have hcomp := nonlocal_parabolic_usc_lsc_comparison_Ici hJ hs hf_trunc_lip
    hu_trunc hV_super.isNonlocalLSCSupersolutionIci
    (fun y ↦ by
      dsimp [V]; rw [mul_zero, Real.exp_zero, one_mul, hinit y]
      exact (nonlocalCauchyTailMajorant_bounds hs.le hs1 y).2.1) t ht x
  have htail := (nonlocalCauchyTailMajorant_bounds hs.le hs1 x).2.2.2 hx
  calc
    u t x ≤ Real.exp (C * t) * nonlocalCauchyTailMajorant s x := hcomp
    _ ≤ Real.exp (C * t) * (5 * (1 + x ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = 5 * Real.exp (C * t) * (1 + x ^ 2) ^ (-s) := by ring

/-- Right-hand spatial limit `lim_{x → +∞} u t x = 0` for every `t ≥ 0` and every
`IsNonlocalHeavisideSolution`. -/
theorem IsNonlocalHeavisideSolution.tendsto_atTop_zero {s J₀ J₁ R₀ θ : ℝ} {J f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : IsIgnitionNonlinearity θ f)
    (hf_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalHeavisideSolution J f u) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (u t) atTop (𝓝 0) := by
  obtain ⟨hθ0, _, hf1, hf_le_θ, _⟩ := isIgnitionNonlinearity_iff.mp hf
  have hf0 : f 0 = 0 := hf_le_θ 0 hθ0.le
  have hrange := hu.mem_Icc_zero_one hJ hs hf_lip hf0.ge hf1.le t ht
  obtain ⟨_, _, _, hrc_le, _⟩ := isNonlocalHeavisideSolution_iff.mp hu
  obtain ⟨C, _, htail⟩ := hu.exists_upper_power_tail hJ hs hf hf_lip
  have hpow_zero : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
  have hmaj_zero : Tendsto (fun x : ℝ ↦ 5 * Real.exp (C * t) * (1 + x ^ 2) ^ (-s)) atTop (𝓝 0) := by
    simpa [mul_zero] using hpow_zero.const_mul (5 * Real.exp (C * t))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero
    (Eventually.of_forall fun x ↦ (hrange x).1.trans (hrc_le t ht x))
    ((eventually_ge_atTop 0).mono fun x hx ↦ htail t ht x hx)

/-- Automatic boundedness above of `{x : ℝ | lam ≤ u t x}` for every `lam > 0`, `t ≥ 0`, and
`IsNonlocalHeavisideSolution`. -/
theorem IsNonlocalHeavisideSolution.bddAbove_superlevel {s J₀ J₁ R₀ θ lam : ℝ} {J f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : IsIgnitionNonlinearity θ f)
    (hf_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalHeavisideSolution J f u) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    BddAbove {x : ℝ | lam ≤ u t x} :=
  bddAbove_superlevel_of_eventually_lt
    ((hu.tendsto_atTop_zero hJ hs hf hf_lip t ht).eventually (Iio_mem_nhds hlam))

end Asymptotics

/-! ### 3. Global Cauchy Existence for Integrable Nonlocal Jump Kernels -/

section IntegrableExistence

private abbrev HalfLineState := (Iic (0 : ℝ) →ᵇ ℝ) × (Ici (0 : ℝ) →ᵇ ℝ)

private def spliceHalfLine (p : HalfLineState) (x : ℝ) : ℝ :=
  if h : x ≤ 0 then p.1 ⟨x, h⟩ else p.2 ⟨x, le_of_not_ge h⟩

private def spliceHalfLineLSC (p : HalfLineState) (x : ℝ) : ℝ :=
  if h : x < 0 then p.1 ⟨x, h.le⟩ else p.2 ⟨x, le_of_not_gt h⟩

private lemma measurable_spliceHalfLine (p : HalfLineState) :
    Measurable (spliceHalfLine p) := by
  have hmL : Measurable (fun x : ℝ ↦ if h : x ≤ 0 then p.1 ⟨x, h⟩ else 0) := by
    have heq : (fun x : ℝ ↦ if h : x ≤ 0 then p.1 ⟨x, h⟩ else 0) =
        fun x : ℝ ↦ if x ≤ 0 then p.1 ⟨min x 0, min_le_right x 0⟩ else 0 := by
      ext x; by_cases hx : x ≤ 0 <;> simp [hx]
    rw [heq]
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact p.1.continuous.measurable.comp ((measurable_id.min measurable_const).subtype_mk)
  have hmR : Measurable (fun x : ℝ ↦ if h : x ≤ 0 then 0 else p.2 ⟨x, le_of_not_ge h⟩) := by
    have heq : (fun x : ℝ ↦ if h : x ≤ 0 then 0 else p.2 ⟨x, le_of_not_ge h⟩) =
        fun x : ℝ ↦ if x ≤ 0 then 0 else p.2 ⟨max x 0, le_max_right x 0⟩ := by
      ext x; by_cases hx : x ≤ 0
      · simp [hx]
      · have hx' : 0 ≤ x := le_of_not_ge hx
        simp [hx, max_eq_left hx']
    rw [heq]
    refine Measurable.ite measurableSet_Iic measurable_const ?_
    exact p.2.continuous.measurable.comp ((measurable_id.max measurable_const).subtype_mk)
  have hsum : spliceHalfLine p = fun x ↦
      (if h : x ≤ 0 then p.1 ⟨x, h⟩ else 0) +
        (if h : x ≤ 0 then 0 else p.2 ⟨x, le_of_not_ge h⟩) := by
    ext x; dsimp [spliceHalfLine]; by_cases hx : x ≤ 0 <;> simp [hx]
  rw [hsum]
  exact hmL.add hmR

private lemma aestronglyMeasurable_spliceHalfLine (p : HalfLineState) :
    AEStronglyMeasurable (spliceHalfLine p) volume :=
  (measurable_spliceHalfLine p).aestronglyMeasurable

private lemma aestronglyMeasurable_spliceHalfLineLSC (p : HalfLineState) :
    AEStronglyMeasurable (spliceHalfLineLSC p) volume := by
  refine (aestronglyMeasurable_spliceHalfLine p).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
  have hx0 : x ≠ 0 := hx
  dsimp [spliceHalfLine, spliceHalfLineLSC]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · simp [hlt, hlt.le]
  · simp [not_lt.mpr hgt.le, not_le.mpr hgt]

private lemma abs_spliceHalfLine_le (p : HalfLineState) (x : ℝ) :
    |spliceHalfLine p x| ≤ ‖p‖ := by
  dsimp [spliceHalfLine]
  split_ifs with hx
  · exact (BoundedContinuousFunction.norm_coe_le_norm p.1 ⟨x, hx⟩).trans (le_max_left _ _)
  · exact (BoundedContinuousFunction.norm_coe_le_norm p.2 ⟨x, le_of_not_ge hx⟩).trans
      (le_max_right _ _)

private lemma continuousAt_spliceHalfLine_of_ne_zero (p : HalfLineState) {y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (spliceHalfLine p) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : spliceHalfLine p =ᶠ[𝓝 y] fun z ↦ p.1 ⟨min z 0, min_le_right z 0⟩ := by
      filter_upwards [Iio_mem_nhds hlt] with z (hz : z < 0)
      simp [spliceHalfLine, hz.le]
    exact (p.1.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)).continuousAt
      |>.congr hev.symm
  · have hev : spliceHalfLine p =ᶠ[𝓝 y] fun z ↦ p.2 ⟨max z 0, le_max_right z 0⟩ := by
      filter_upwards [Ioi_mem_nhds hgt] with z (hz : 0 < z)
      simp [spliceHalfLine, not_le.mpr hz, max_eq_left hz.le]
    exact (p.2.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)).continuousAt
      |>.congr hev.symm

private def convSplice (J : ℝ → ℝ) (p : HalfLineState) (x : ℝ) : ℝ :=
  ∫ z : ℝ, spliceHalfLine p (x + z) * J z

private lemma integrable_spliceHalfLine_mul_J {J : ℝ → ℝ} (hJ_int : Integrable J volume)
    (hJ_nn : ∀ z, 0 ≤ J z) (p : HalfLineState) (x : ℝ) :
    Integrable (fun z ↦ spliceHalfLine p (x + z) * J z) volume := by
  have hm : AEStronglyMeasurable (fun z ↦ spliceHalfLine p (x + z)) volume :=
    ((measurable_spliceHalfLine p).comp (measurable_const.add measurable_id)).aestronglyMeasurable
  refine (hJ_int.const_mul ‖p‖).mono' (hm.mul hJ_int.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn z)]
  exact mul_le_mul_of_nonneg_right (abs_spliceHalfLine_le p (x + z)) (hJ_nn z)

private lemma continuous_convSplice {J : ℝ → ℝ} (hJ_int : Integrable J volume)
    (hJ_nn : ∀ z, 0 ≤ J z) (p : HalfLineState) :
    Continuous (convSplice J p) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (bound := fun z ↦ ‖p‖ * J z)
    (Eventually.of_forall fun x ↦
      (integrable_spliceHalfLine_mul_J hJ_int hJ_nn p x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun z ↦ ?_)
    (hJ_int.const_mul ‖p‖) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn z)]
    exact mul_le_mul_of_nonneg_right (abs_spliceHalfLine_le p (x + z)) (hJ_nn z)
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x₀))] with z hz
    have hne : x₀ + z ≠ 0 := fun h0 ↦ hz (mem_singleton_iff.mpr (by linarith))
    have hcomp : ContinuousAt (fun x : ℝ ↦ spliceHalfLine p (x + z)) x₀ :=
      ContinuousAt.comp_of_eq (continuousAt_spliceHalfLine_of_ne_zero p hne)
        (continuous_id.add continuous_const).continuousAt rfl
    exact hcomp.mul continuousAt_const

private lemma abs_convSplice_le {J : ℝ → ℝ} (hJ_int : Integrable J volume)
    (hJ_nn : ∀ z, 0 ≤ J z) (p : HalfLineState) (x : ℝ) :
    |convSplice J p x| ≤ (∫ z, J z) * ‖p‖ := by
  rw [convSplice, ← Real.norm_eq_abs]
  calc
    ‖∫ z, spliceHalfLine p (x + z) * J z‖
        ≤ ∫ z, ‖spliceHalfLine p (x + z) * J z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖p‖ * J z := by
        refine integral_mono (integrable_spliceHalfLine_mul_J hJ_int hJ_nn p x).norm
          (hJ_int.const_mul ‖p‖) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ_nn z)]
        exact mul_le_mul_of_nonneg_right (abs_spliceHalfLine_le p (x + z)) (hJ_nn z)
    _ = (∫ z, J z) * ‖p‖ := by rw [integral_const_mul, mul_comm]

private lemma abs_convSplice_sub_le {J : ℝ → ℝ} (hJ_int : Integrable J volume)
    (hJ_nn : ∀ z, 0 ≤ J z) (p q : HalfLineState) (x : ℝ) :
    |convSplice J p x - convSplice J q x| ≤ (∫ z, J z) * ‖p - q‖ := by
  have heq : convSplice J p x - convSplice J q x = convSplice J (p - q) x := by
    rw [convSplice, convSplice, ← integral_sub
      (integrable_spliceHalfLine_mul_J hJ_int hJ_nn p x)
      (integrable_spliceHalfLine_mul_J hJ_int hJ_nn q x)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hs : spliceHalfLine (p - q) (x + z) =
        spliceHalfLine p (x + z) - spliceHalfLine q (x + z) := by
      dsimp [spliceHalfLine]; split_ifs <;> rfl
    dsimp only
    rw [hs, sub_mul]
  rw [heq]
  exact abs_convSplice_le hJ_int hJ_nn (p - q) x

private lemma nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt' {g : ℝ → ℝ} {t₀ t_star T g' : ℝ}
    (ht₀ : t₀ < t_star) (hT : t_star ≤ T)
    (hmax : ∀ τ ∈ Icc t₀ T, g τ ≤ g t_star)
    (hg : HasDerivWithinAt g g' (Icc t₀ T) t_star) :
    0 ≤ g' := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hg
  have hsub : Ico t₀ t_star ⊆ Icc t₀ T \ {t_star} := fun _ hτ ↦
    ⟨⟨hτ.1, hτ.2.le.trans hT⟩, hτ.2.ne⟩
  have htend : Tendsto (slope g t_star) (𝓝[<] t_star) (𝓝 g') :=
    hslope.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht₀) hsub))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ico_mem_nhdsLT ht₀] with τ hτ
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax τ ⟨hτ.1, hτ.2.le.trans hT⟩))
    (sub_neg.mpr hτ.2).le

/-- Global existence of a genuine `IsNonlocalHeavisideSolution` for every integrable
`IsNonlocalJumpKernel` (such as `heavyTailConvKernel s` for `0 < s ≤ 1 / 2`) and every locally
Lipschitz `IsIgnitionNonlinearity`. -/
theorem exists_isNonlocalHeavisideSolution_of_integrable {s J₀ J₁ R₀ θ : ℝ} {J f : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hJ_int : Integrable J volume)
    (hf : IsIgnitionNonlinearity θ f)
    (hf_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b)) :
    ∃ u : ℝ → ℝ → ℝ, IsNonlocalHeavisideSolution J f u := by
  obtain ⟨hθ0, _, hf1, hf_le_θ, _⟩ := isIgnitionNonlinearity_iff.mp hf
  have hf0 : f 0 = 0 := hf_le_θ 0 hθ0.le
  obtain ⟨K₁, hK₁⟩ := hf_lip 0 1
  let f_c : ℝ → ℝ := fun w ↦ f (max 0 (min w 1))
  have hfc0 : f_c 0 = 0 := by simp [f_c, hf0]
  have hfc1 : f_c 1 = 0 := by simp [f_c, hf1]
  have hfc_lip : LipschitzWith K₁ f_c := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hd := hK₁.dist_le_mul _ (clamp_zero_one_mem_Icc x) _ (clamp_zero_one_mem_Icc y)
    rw [Real.dist_eq, Real.dist_eq] at hd ⊢
    exact hd.trans (mul_le_mul_of_nonneg_left (abs_clamp_zero_one_sub_le x y) K₁.coe_nonneg)
  have hfc_abs : ∀ w, |f_c w| ≤ K₁ := fun w ↦ by
    have hd := hK₁.dist_le_mul (max 0 (min w 1)) (clamp_zero_one_mem_Icc w) 0 ⟨le_rfl, zero_le_one⟩
    rw [hf0, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_max_left 0 (min w 1))] at hd
    exact hd.trans (mul_le_of_le_one_right K₁.coe_nonneg (clamp_zero_one_mem_Icc w).2)
  let M_J : ℝ := ∫ z, J z
  have hMJ_nn : 0 ≤ M_J := integral_nonneg hJ.nonneg
  let vL : HalfLineState → (Iic (0 : ℝ) →ᵇ ℝ) := fun p ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Iic (0 : ℝ) ↦ convSplice J p x.1 - p.1 x * M_J + f_c (p.1 x))
      (((continuous_convSplice hJ_int hJ.nonneg p).comp continuous_subtype_val).sub
        (p.1.continuous.mul continuous_const) |>.add (hfc_lip.continuous.comp p.1.continuous))
      (2 * M_J * ‖p‖ + K₁)
      (fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |convSplice J p x.1| ≤ M_J * ‖p‖ := abs_convSplice_le hJ_int hJ.nonneg p x.1
        have h2 : |p.1 x * M_J| ≤ M_J * ‖p‖ := by
          rw [abs_mul, abs_of_nonneg hMJ_nn, mul_comm]
          exact mul_le_mul_of_nonneg_left
            ((BoundedContinuousFunction.norm_coe_le_norm p.1 x).trans (le_max_left _ _)) hMJ_nn
        have h3 := hfc_abs (p.1 x)
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring))
  let vR : HalfLineState → (Ici (0 : ℝ) →ᵇ ℝ) := fun p ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Ici (0 : ℝ) ↦ convSplice J p x.1 - p.2 x * M_J + f_c (p.2 x))
      (((continuous_convSplice hJ_int hJ.nonneg p).comp continuous_subtype_val).sub
        (p.2.continuous.mul continuous_const) |>.add (hfc_lip.continuous.comp p.2.continuous))
      (2 * M_J * ‖p‖ + K₁)
      (fun x ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |convSplice J p x.1| ≤ M_J * ‖p‖ := abs_convSplice_le hJ_int hJ.nonneg p x.1
        have h2 : |p.2 x * M_J| ≤ M_J * ‖p‖ := by
          rw [abs_mul, abs_of_nonneg hMJ_nn, mul_comm]
          exact mul_le_mul_of_nonneg_left
            ((BoundedContinuousFunction.norm_coe_le_norm p.2 x).trans (le_max_right _ _)) hMJ_nn
        have h3 := hfc_abs (p.2 x)
        exact (abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring))
  let v : HalfLineState → HalfLineState := fun p ↦ (vL p, vR p)
  let K_v : NNReal := ⟨2 * M_J + K₁, by positivity⟩
  have hv_lip : LipschitzWith K_v v := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hC0 : (0 : ℝ) ≤ (K_v : ℝ) * ‖p - q‖ := mul_nonneg K_v.coe_nonneg (norm_nonneg _)
    refine max_le ((BoundedContinuousFunction.norm_le hC0).mpr fun x ↦ ?_)
      ((BoundedContinuousFunction.norm_le hC0).mpr fun x ↦ ?_)
    · change |(convSplice J p x.1 - p.1 x * M_J + f_c (p.1 x)) -
        (convSplice J q x.1 - q.1 x * M_J + f_c (q.1 x))| ≤ (2 * M_J + K₁) * ‖p - q‖
      have h1 := abs_convSplice_sub_le hJ_int hJ.nonneg p q x.1
      have hpx : |p.1 x - q.1 x| ≤ ‖p - q‖ :=
        (BoundedContinuousFunction.norm_coe_le_norm (p.1 - q.1) x).trans (le_max_left _ _)
      have h2 : |(p.1 x - q.1 x) * M_J| ≤ M_J * ‖p - q‖ := by
        rw [abs_mul, abs_of_nonneg hMJ_nn, mul_comm]
        exact mul_le_mul_of_nonneg_left hpx hMJ_nn
      have h3 : |f_c (p.1 x) - f_c (q.1 x)| ≤ K₁ * ‖p - q‖ :=
        (hfc_lip.dist_le_mul (p.1 x) (q.1 x)).trans
          (mul_le_mul_of_nonneg_left hpx K₁.coe_nonneg)
      rw [show (convSplice J p x.1 - p.1 x * M_J + f_c (p.1 x)) -
          (convSplice J q x.1 - q.1 x * M_J + f_c (q.1 x)) =
          (convSplice J p x.1 - convSplice J q x.1) - (p.1 x - q.1 x) * M_J +
            (f_c (p.1 x) - f_c (q.1 x)) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring)
    · change |(convSplice J p x.1 - p.2 x * M_J + f_c (p.2 x)) -
        (convSplice J q x.1 - q.2 x * M_J + f_c (q.2 x))| ≤ (2 * M_J + K₁) * ‖p - q‖
      have h1 := abs_convSplice_sub_le hJ_int hJ.nonneg p q x.1
      have hpx : |p.2 x - q.2 x| ≤ ‖p - q‖ :=
        (BoundedContinuousFunction.norm_coe_le_norm (p.2 - q.2) x).trans (le_max_right _ _)
      have h2 : |(p.2 x - q.2 x) * M_J| ≤ M_J * ‖p - q‖ := by
        rw [abs_mul, abs_of_nonneg hMJ_nn, mul_comm]
        exact mul_le_mul_of_nonneg_left hpx hMJ_nn
      have h3 : |f_c (p.2 x) - f_c (q.2 x)| ≤ K₁ * ‖p - q‖ :=
        (hfc_lip.dist_le_mul (p.2 x) (q.2 x)).trans
          (mul_le_mul_of_nonneg_left hpx K₁.coe_nonneg)
      rw [show (convSplice J p x.1 - p.2 x * M_J + f_c (p.2 x)) -
          (convSplice J q x.1 - q.2 x * M_J + f_c (q.2 x)) =
          (convSplice J p x.1 - convSplice J q x.1) - (p.2 x - q.2 x) * M_J +
            (f_c (p.2 x) - f_c (q.2 x)) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring)
  let p₀ : HalfLineState :=
    (BoundedContinuousFunction.const (Iic (0 : ℝ)) (1 : ℝ),
     BoundedContinuousFunction.const (Ici (0 : ℝ)) (0 : ℝ))
  let γ : ℝ → HalfLineState := ODE.globalSolution v hv_lip p₀
  let u : ℝ → ℝ → ℝ := fun t x ↦ spliceHalfLine (γ t) x
  have hγ0 : γ 0 = p₀ := ODE.globalSolution_zero v hv_lip p₀
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply v hv_lip p₀
  have hdL : ∀ (x : Iic (0 : ℝ)) (t : ℝ),
      HasDerivAt (fun τ ↦ (γ τ).1 x)
        (convSplice J (γ t) x.1 - (γ t).1 x * M_J + f_c ((γ t).1 x)) t := fun x t ↦ by
    let L : HalfLineState →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ x).comp
        (ContinuousLinearMap.fst ℝ (Iic (0 : ℝ) →ᵇ ℝ) (Ici (0 : ℝ) →ᵇ ℝ))
    exact L.hasFDerivAt.comp_hasDerivAt t (ODE.hasDerivAt_globalSolution v hv_lip p₀ t)
  have hdR : ∀ (x : Ici (0 : ℝ)) (t : ℝ),
      HasDerivAt (fun τ ↦ (γ τ).2 x)
        (convSplice J (γ t) x.1 - (γ t).2 x * M_J + f_c ((γ t).2 x)) t := fun x t ↦ by
    let L : HalfLineState →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ x).comp
        (ContinuousLinearMap.snd ℝ (Iic (0 : ℝ) →ᵇ ℝ) (Ici (0 : ℝ) →ᵇ ℝ))
    exact L.hasFDerivAt.comp_hasDerivAt t (ODE.hasDerivAt_globalSolution v hv_lip p₀ t)
  have hrc_eq : ∀ t x, rightContinuousProfile u t x = spliceHalfLineLSC (γ t) x := fun t x ↦ by
    by_cases hx : x = 0
    · subst hx
      rw [rightContinuousProfile_zero]
      have htend : Tendsto (u t) (𝓝[>] (0 : ℝ)) (𝓝 ((γ t).2 ⟨0, le_rfl⟩)) := by
        have hc : Continuous (fun y : ℝ ↦ (γ t).2 ⟨max y 0, le_max_right y 0⟩) :=
          (γ t).2.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
        have hc0 : Tendsto (fun y : ℝ ↦ (γ t).2 ⟨max y 0, le_max_right y 0⟩)
            (𝓝[>] (0 : ℝ)) (𝓝 ((γ t).2 ⟨0, le_rfl⟩)) := by
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine hc0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        simp [u, spliceHalfLine, not_le.mpr hy, max_eq_left hy.le]
      rw [htend.limUnder_eq]
      simp [spliceHalfLineLSC]
    · rw [rightContinuousProfile_of_ne_zero u t hx]
      dsimp [u, spliceHalfLine, spliceHalfLineLSC]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [hlt, hlt.le]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
  have hjump_nn : ∀ t ≥ 0, (γ t).2 ⟨0, le_rfl⟩ ≤ (γ t).1 ⟨0, le_rfl⟩ := by
    intro T hT
    by_contra hlt
    push Not at hlt
    let d : ℝ → ℝ := fun t ↦ (γ t).1 ⟨0, le_rfl⟩ - (γ t).2 ⟨0, le_rfl⟩
    let μ : ℝ := M_J + (K₁ : ℝ) + 1
    let q : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * d t
    have hq_cont : Continuous q := by
      have hd_c : Continuous d :=
        (((BoundedContinuousFunction.evalCLM ℝ (⟨0, le_rfl⟩ : Iic (0 : ℝ))).continuous.comp
          (continuous_fst.comp hγ_cont)).sub
          ((BoundedContinuousFunction.evalCLM ℝ (⟨0, le_rfl⟩ : Ici (0 : ℝ))).continuous.comp
            (continuous_snd.comp hγ_cont)))
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hd_c
    obtain ⟨t_star, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨T, hT, le_rfl⟩ hq_cont.continuousOn
    have hqT_neg : q T < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) (by dsimp [d]; linarith)
    have hq_star_neg : q t_star < 0 := (hmin ⟨hT, le_rfl⟩).trans_lt hqT_neg
    have hq0 : q 0 = 1 := by simp [q, d, hγ0, p₀]
    have ht_ne : t_star ≠ 0 := fun h0 ↦ by rw [h0, hq0] at hq_star_neg; norm_num at hq_star_neg
    have ht_pos : 0 < t_star := lt_of_le_of_ne hmem.1 ht_ne.symm
    have hd_neg : d t_star < 0 := by
      by_contra hd0
      have : 0 ≤ q t_star := mul_nonneg (Real.exp_pos _).le (not_lt.mp hd0)
      linarith
    have hd_deriv : HasDerivAt d
        (-M_J * d t_star + (f_c ((γ t_star).1 ⟨0, le_rfl⟩) - f_c ((γ t_star).2 ⟨0, le_rfl⟩)))
        t_star := by
      convert (hdL ⟨0, le_rfl⟩ t_star).sub (hdR ⟨0, le_rfl⟩ t_star) using 1
      dsimp [d]; ring
    have hq_deriv : HasDerivAt q
        (Real.exp (-μ * t_star) * ((-μ - M_J) * d t_star +
          (f_c ((γ t_star).1 ⟨0, le_rfl⟩) - f_c ((γ t_star).2 ⟨0, le_rfl⟩)))) t_star := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-μ * t))
          (-μ * Real.exp (-μ * t_star)) t_star := by
        have hlin : HasDerivAt (fun t : ℝ ↦ -μ * t) (-μ) t_star := by
          simpa using (hasDerivAt_id t_star).const_mul (-μ)
        convert hlin.exp using 1; ring
      convert hexp.mul hd_deriv using 1; ring
    have hslope_le : Real.exp (-μ * t_star) * ((-μ - M_J) * d t_star +
        (f_c ((γ t_star).1 ⟨0, le_rfl⟩) - f_c ((γ t_star).2 ⟨0, le_rfl⟩))) ≤ 0 := by
      have hneg_max := nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt' ht_pos hmem.2
        (g := fun t ↦ -q t) (fun τ hτ ↦ neg_le_neg (hmin hτ))
        hq_deriv.neg.hasDerivWithinAt
      linarith
    have hfc_diff : -(K₁ : ℝ) * (-d t_star) ≤
        f_c ((γ t_star).1 ⟨0, le_rfl⟩) - f_c ((γ t_star).2 ⟨0, le_rfl⟩) := by
      have hd_abs := hfc_lip.dist_le_mul ((γ t_star).1 ⟨0, le_rfl⟩) ((γ t_star).2 ⟨0, le_rfl⟩)
      rw [Real.dist_eq, Real.dist_eq] at hd_abs
      have habs_d : |(γ t_star).1 ⟨0, le_rfl⟩ - (γ t_star).2 ⟨0, le_rfl⟩| = -d t_star :=
        abs_of_neg hd_neg
      rw [habs_d] at hd_abs
      linarith [(abs_le.mp hd_abs).1]
    have hpos_rhs : 0 < Real.exp (-μ * t_star) * ((-μ - M_J) * d t_star +
        (f_c ((γ t_star).1 ⟨0, le_rfl⟩) - f_c ((γ t_star).2 ⟨0, le_rfl⟩))) := by
      refine mul_pos (Real.exp_pos _) ?_
      dsimp [μ]; nlinarith
    linarith
  let branchL : ℝ × ℝ → ℝ := fun q ↦ (γ q.1).1 ⟨min q.2 0, min_le_right q.2 0⟩
  let branchR : ℝ × ℝ → ℝ := fun q ↦ (γ q.1).2 ⟨max q.2 0, le_max_right q.2 0⟩
  have hbranchL_cont : Continuous branchL := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc1 : ContinuousAt (fun t ↦ γ t) q₀.1 := hγ_cont.continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ (γ q₀.1).1 ⟨min x 0, min_le_right x 0⟩) q₀.2 :=
      ((γ q₀.1).1.continuous.comp ((continuous_id.min continuous_const).subtype_mk _)).continuousAt
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hq1 : dist q.1 q₀.1 < δ₁ := lt_of_lt_of_le hq.1 (min_le_left _ _)
    have hq2 : dist q.2 q₀.2 < δ₂ := lt_of_lt_of_le hq.2 (min_le_right _ _)
    have hd_norm : |(γ q.1).1 ⟨min q.2 0, min_le_right q.2 0⟩ -
        (γ q₀.1).1 ⟨min q.2 0, min_le_right q.2 0⟩| < ε / 2 := by
      have hle : |(γ q.1).1 ⟨min q.2 0, min_le_right q.2 0⟩ -
          (γ q₀.1).1 ⟨min q.2 0, min_le_right q.2 0⟩| ≤ dist (γ q.1) (γ q₀.1) := by
        rw [dist_eq_norm]
        exact (BoundedContinuousFunction.norm_coe_le_norm ((γ q.1).1 - (γ q₀.1).1) _).trans
          (le_max_left _ _)
      exact hle.trans_lt (hb₁ hq1)
    have hd_sp := hb₂ hq2
    rw [Real.dist_eq] at hd_sp ⊢
    dsimp [branchL]
    linarith [abs_sub_le (branchL q) ((γ q₀.1).1 ⟨min q.2 0, min_le_right q.2 0⟩) (branchL q₀)]
  have hbranchR_cont : Continuous branchR := by
    rw [continuous_iff_continuousAt]
    intro q₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc1 : ContinuousAt (fun t ↦ γ t) q₀.1 := hγ_cont.continuousAt
    have hc2 : ContinuousAt (fun x : ℝ ↦ (γ q₀.1).2 ⟨max x 0, le_max_right x 0⟩) q₀.2 :=
      ((γ q₀.1).2.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)).continuousAt
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp hc1 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp hc2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    have hq1 : dist q.1 q₀.1 < δ₁ := lt_of_lt_of_le hq.1 (min_le_left _ _)
    have hq2 : dist q.2 q₀.2 < δ₂ := lt_of_lt_of_le hq.2 (min_le_right _ _)
    have hd_norm : |(γ q.1).2 ⟨max q.2 0, le_max_right q.2 0⟩ -
        (γ q₀.1).2 ⟨max q.2 0, le_max_right q.2 0⟩| < ε / 2 := by
      have hle : |(γ q.1).2 ⟨max q.2 0, le_max_right q.2 0⟩ -
          (γ q₀.1).2 ⟨max q.2 0, le_max_right q.2 0⟩| ≤ dist (γ q.1) (γ q₀.1) := by
        rw [dist_eq_norm]
        exact (BoundedContinuousFunction.norm_coe_le_norm ((γ q.1).2 - (γ q₀.1).2) _).trans
          (le_max_right _ _)
      exact hle.trans_lt (hb₁ hq1)
    have hd_sp := hb₂ hq2
    rw [Real.dist_eq] at hd_sp ⊢
    dsimp [branchR]
    linarith [abs_sub_le (branchR q) ((γ q₀.1).2 ⟨max q.2 0, le_max_right q.2 0⟩) (branchR q₀)]
  have hu_usc : UpperSemicontinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    refine upperSemicontinuousWithinAt_iff.mpr fun y hy ↦ ?_
    rcases lt_trichotomy x₀ 0 with hxlt | rfl | hxgt
    · have h1 : branchL (t₀, x₀) < y := by
        simpa [branchL, min_eq_left hxlt.le, Function.uncurry, u, spliceHalfLine, hxlt.le] using hy
      filter_upwards [nhdsWithin_le_nhds (hbranchL_cont.continuousAt.eventually (Iio_mem_nhds h1)),
        nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds hxlt)]
        with q hq1 (hq2 : q.2 < 0)
      simpa [branchL, min_eq_left hq2.le, Function.uncurry, u, spliceHalfLine, hq2.le] using hq1
    · have hyL : branchL (t₀, 0) < y := by
        simpa [branchL, Function.uncurry, u, spliceHalfLine] using hy
      have hyR : branchR (t₀, 0) < y := by
        dsimp [branchR]
        simpa using (hjump_nn t₀ ht₀).trans_lt (by simpa [branchL] using hyL)
      filter_upwards [nhdsWithin_le_nhds (hbranchL_cont.continuousAt.eventually (Iio_mem_nhds hyL)),
        nhdsWithin_le_nhds (hbranchR_cont.continuousAt.eventually (Iio_mem_nhds hyR))]
        with q hqL hqR
      by_cases hq2 : q.2 ≤ 0
      · simpa [branchL, min_eq_left hq2, Function.uncurry, u, spliceHalfLine, hq2] using hqL
      · have hq2' : 0 ≤ q.2 := le_of_not_ge hq2
        simpa [branchR, max_eq_left hq2', Function.uncurry, u, spliceHalfLine, hq2] using hqR
    · have h1 : branchR (t₀, x₀) < y := by
        simpa [branchR, max_eq_left hxgt.le, Function.uncurry, u, spliceHalfLine,
          not_le.mpr hxgt] using hy
      filter_upwards [nhdsWithin_le_nhds (hbranchR_cont.continuousAt.eventually (Iio_mem_nhds h1)),
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds hxgt)]
        with q hq1 (hq2 : 0 < q.2)
      simpa [branchR, max_eq_left hq2.le, Function.uncurry, u, spliceHalfLine,
        not_le.mpr hq2] using hq1
  have hrc_lsc : LowerSemicontinuousOn
      (Function.uncurry (rightContinuousProfile u)) (Ici 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    refine lowerSemicontinuousWithinAt_iff.mpr fun y hy ↦ ?_
    rw [Function.uncurry_apply_pair, hrc_eq t₀ x₀] at hy
    rcases lt_trichotomy x₀ 0 with hxlt | rfl | hxgt
    · have h1 : y < branchL (t₀, x₀) := by
        simpa [branchL, min_eq_left hxlt.le, spliceHalfLineLSC, hxlt] using hy
      filter_upwards [nhdsWithin_le_nhds (hbranchL_cont.continuousAt.eventually (Ioi_mem_nhds h1)),
        nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds hxlt)]
        with q hq1 (hq2 : q.2 < 0)
      rw [Function.uncurry_apply_pair, hrc_eq q.1 q.2]
      simpa [branchL, min_eq_left hq2.le, spliceHalfLineLSC, hq2] using hq1
    · have hyR : y < branchR (t₀, 0) := by
        simpa [branchR, spliceHalfLineLSC] using hy
      have hyL : y < branchL (t₀, 0) :=
        hyR.trans_le (by simpa [branchL, branchR] using hjump_nn t₀ ht₀)
      filter_upwards [nhdsWithin_le_nhds (hbranchL_cont.continuousAt.eventually (Ioi_mem_nhds hyL)),
        nhdsWithin_le_nhds (hbranchR_cont.continuousAt.eventually (Ioi_mem_nhds hyR))]
        with q hqL hqR
      rw [Function.uncurry_apply_pair, hrc_eq q.1 q.2]
      by_cases hq2 : q.2 < 0
      · simpa [branchL, min_eq_left hq2.le, spliceHalfLineLSC, hq2] using hqL
      · have hq2' : 0 ≤ q.2 := not_lt.mp hq2
        simpa [branchR, max_eq_left hq2', spliceHalfLineLSC, hq2] using hqR
    · have h1 : y < branchR (t₀, x₀) := by
        simpa [branchR, max_eq_left hxgt.le, spliceHalfLineLSC, not_lt.mpr hxgt.le] using hy
      filter_upwards [nhdsWithin_le_nhds (hbranchR_cont.continuousAt.eventually (Ioi_mem_nhds h1)),
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds hxgt)]
        with q hq1 (hq2 : 0 < q.2)
      rw [Function.uncurry_apply_pair, hrc_eq q.1 q.2]
      simpa [branchR, max_eq_left hq2.le, spliceHalfLineLSC, not_lt.mpr hq2.le] using hq1
  have hγ_bdd : ∀ T, ∃ M, ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ M := fun T ↦ by
    rcases lt_or_ge T 0 with hT | hT
    · exact ⟨0, fun t ht ↦ (not_le_of_gt hT (ht.1.trans ht.2)).elim⟩
    · obtain ⟨t_m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.mpr hT⟩ (continuous_norm.comp hγ_cont).continuousOn
      exact ⟨‖γ t_m‖, fun t ht ↦ hmax ht⟩
  have hu_bdd : ∀ T, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M := fun T ↦
    let ⟨M, hM⟩ := hγ_bdd T
    ⟨M, fun t ht x ↦ (abs_spliceHalfLine_le (γ t) x).trans (hM t ht)⟩
  have habs_lsc : ∀ (p : HalfLineState) (x : ℝ), |spliceHalfLineLSC p x| ≤ ‖p‖ := fun p x ↦ by
    dsimp [spliceHalfLineLSC]
    split_ifs with hx
    · exact (BoundedContinuousFunction.norm_coe_le_norm p.1 ⟨x, hx.le⟩).trans (le_max_left _ _)
    · exact (BoundedContinuousFunction.norm_coe_le_norm p.2 ⟨x, le_of_not_gt hx⟩).trans
        (le_max_right _ _)
  have hrc_bdd : ∀ T, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |rightContinuousProfile u t x| ≤ M := fun T ↦
    let ⟨M, hM⟩ := hγ_bdd T
    ⟨M, fun t ht x ↦ by rw [hrc_eq t x]; exact (habs_lsc (γ t) x).trans (hM t ht)⟩
  have hrc_le : ∀ t ≥ 0, ∀ x, rightContinuousProfile u t x ≤ u t x := fun t ht x ↦ by
    rw [hrc_eq t x]
    by_cases hx : x = 0
    · subst hx; simpa [u, spliceHalfLine, spliceHalfLineLSC] using hjump_nn t ht
    · dsimp [u, spliceHalfLine, spliceHalfLineLSC]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [hlt, hlt.le]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
  have hinit_u : ∀ x, u 0 x = Set.indicator (Iic (0 : ℝ)) 1 x := fun x ↦ by
    dsimp [u, spliceHalfLine]; rw [hγ0]
    by_cases hx : x ≤ 0 <;> simp [hx, p₀]
  have hop_u : ∀ t x, HasNonlocalDiffOp J (u t) x (convSplice J (γ t) x - u t x * M_J) :=
      fun t x ↦ by
    have hraw := hasNonlocalDiffOp_of_integrable (x := x) hJ_int
      (aestronglyMeasurable_spliceHalfLine (γ t)) ⟨‖γ t‖, abs_spliceHalfLine_le (γ t)⟩
    have hint_eq : (∫ z, (u t (x + z) - u t x) * J z) = convSplice J (γ t) x - u t x * M_J := by
      have hfun : (fun z ↦ (u t (x + z) - u t x) * J z) =
          fun z ↦ spliceHalfLine (γ t) (x + z) * J z - u t x * J z := by ext z; dsimp [u]; ring
      rw [hfun, integral_sub (integrable_spliceHalfLine_mul_J hJ_int hJ.nonneg (γ t) x)
        (hJ_int.const_mul (u t x)), integral_const_mul]
      rfl
    rwa [hint_eq] at hraw
  have hop_rc : ∀ t x, HasNonlocalDiffOp J (rightContinuousProfile u t) x
      (convSplice J (γ t) x - rightContinuousProfile u t x * M_J) := fun t x ↦ by
    have hrc_m : AEStronglyMeasurable (rightContinuousProfile u t) volume := by
      rw [funext (hrc_eq t)]
      exact aestronglyMeasurable_spliceHalfLineLSC (γ t)
    have hrc_b : ∃ M, ∀ y, |rightContinuousProfile u t y| ≤ M :=
      ⟨‖γ t‖, fun y ↦ by rw [hrc_eq t y]; exact habs_lsc (γ t) y⟩
    have hraw := hasNonlocalDiffOp_of_integrable (u := rightContinuousProfile u t)
      (x := x) hJ_int hrc_m hrc_b
    have hae_shift : (fun z ↦ rightContinuousProfile u t (x + z) * J z) =ᵐ[volume]
        fun z ↦ spliceHalfLine (γ t) (x + z) * J z := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-x))] with z hz
      have hne : x + z ≠ 0 := fun h0 ↦ hz (mem_singleton_iff.mpr (by linarith))
      rw [rightContinuousProfile_of_ne_zero u t hne]
    have hrc_int : Integrable (fun z ↦ rightContinuousProfile u t (x + z) * J z) volume :=
      (integrable_spliceHalfLine_mul_J hJ_int hJ.nonneg (γ t) x).congr hae_shift.symm
    have hint_eq : (∫ z, (rightContinuousProfile u t (x + z) - rightContinuousProfile u t x) * J z)
        = convSplice J (γ t) x - rightContinuousProfile u t x * M_J := by
      have hfun :
          (fun z ↦ (rightContinuousProfile u t (x + z) - rightContinuousProfile u t x) * J z)
            = fun z ↦ rightContinuousProfile u t (x + z) * J z -
                rightContinuousProfile u t x * J z := by ext z; ring
      rw [hfun, integral_sub hrc_int (hJ_int.const_mul _), integral_const_mul,
        integral_congr_ae hae_shift]
      rfl
    rwa [hint_eq] at hraw
  have hpde_fc_u : ∀ t > 0, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t = L + f_c (u t x)) := by
    intro t _ x
    by_cases hx : x ≤ 0
    · have hd : HasDerivAt (fun τ ↦ u τ x)
          (convSplice J (γ t) x - u t x * M_J + f_c (u t x)) t := by
        simpa [u, spliceHalfLine, hx] using hdL ⟨x, hx⟩ t
      exact ⟨hd.differentiableAt, _, hop_u t x, hd.deriv⟩
    · have hd : HasDerivAt (fun τ ↦ u τ x)
          (convSplice J (γ t) x - u t x * M_J + f_c (u t x)) t := by
        simpa [u, spliceHalfLine, hx] using hdR ⟨x, le_of_not_ge hx⟩ t
      exact ⟨hd.differentiableAt, _, hop_u t x, hd.deriv⟩
  have hpde_fc_rc : ∀ t > 0, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ rightContinuousProfile u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (rightContinuousProfile u t) x L ∧
          L + f_c (rightContinuousProfile u t x) ≤
            deriv (fun τ ↦ rightContinuousProfile u τ x) t) := by
    intro t _ x
    have hfun : (fun τ ↦ rightContinuousProfile u τ x) =
        fun τ ↦ spliceHalfLineLSC (γ τ) x := funext fun τ ↦ hrc_eq τ x
    by_cases hx : x < 0
    · have hd : HasDerivAt (fun τ ↦ rightContinuousProfile u τ x)
          (convSplice J (γ t) x - rightContinuousProfile u t x * M_J +
            f_c (rightContinuousProfile u t x)) t := by
        rw [hfun, hrc_eq t x]
        simpa [spliceHalfLineLSC, hx] using hdL ⟨x, hx.le⟩ t
      exact ⟨hd.differentiableAt, _, hop_rc t x, hd.deriv.ge⟩
    · have hd : HasDerivAt (fun τ ↦ rightContinuousProfile u τ x)
          (convSplice J (γ t) x - rightContinuousProfile u t x * M_J +
            f_c (rightContinuousProfile u t x)) t := by
        rw [hfun, hrc_eq t x]
        simpa [spliceHalfLineLSC, hx] using hdR ⟨x, le_of_not_gt hx⟩ t
      exact ⟨hd.differentiableAt, _, hop_rc t x, hd.deriv.ge⟩
  have hu_fc : IsNonlocalHeavisideSolution J f_c u :=
    isNonlocalHeavisideSolution_iff.mpr
      ⟨hinit_u,
        isNonlocalUSCSubsolutionIci_iff.mpr
          ⟨hu_usc, fun t _ ↦ aestronglyMeasurable_spliceHalfLine (γ t), hu_bdd,
            fun t ht x ↦ let ⟨hd, L, hL, heq⟩ := hpde_fc_u t ht x; ⟨hd, L, hL, heq.le⟩⟩,
        isNonlocalLSCSupersolutionIci_iff.mpr
          ⟨hrc_lsc, fun t _ ↦ by
              rw [funext (hrc_eq t)]; exact aestronglyMeasurable_spliceHalfLineLSC (γ t),
            hrc_bdd, hpde_fc_rc⟩,
        hrc_le, hpde_fc_u⟩
  have hfc_loc_lip : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f_c (Icc a b) :=
    fun _ _ ↦ ⟨K₁, hfc_lip.lipschitzOnWith⟩
  have hrange := hu_fc.mem_Icc_zero_one hJ hs hfc_loc_lip hfc0.ge hfc1.le
  have hfc_eq_u : ∀ t ≥ 0, ∀ x, f_c (u t x) = f (u t x) := fun t ht x ↦ by
    have h0 : 0 ≤ u t x := (hrange t ht x).1.trans (hrc_le t ht x)
    have h1 : u t x ≤ 1 := (hrange t ht x).2
    dsimp [f_c]; rw [min_eq_left h1, max_eq_right h0]
  have hfc_eq_rc : ∀ t ≥ 0, ∀ x,
      f_c (rightContinuousProfile u t x) = f (rightContinuousProfile u t x) := fun t ht x ↦ by
    have h0 : 0 ≤ rightContinuousProfile u t x := (hrange t ht x).1
    have h1 : rightContinuousProfile u t x ≤ 1 := (hrc_le t ht x).trans (hrange t ht x).2
    dsimp [f_c]; rw [min_eq_left h1, max_eq_right h0]
  refine ⟨u, isNonlocalHeavisideSolution_iff.mpr ⟨hinit_u,
    isNonlocalUSCSubsolutionIci_iff.mpr
      ⟨hu_usc, fun t _ ↦ aestronglyMeasurable_spliceHalfLine (γ t), hu_bdd,
        fun t ht x ↦ ?_⟩,
    isNonlocalLSCSupersolutionIci_iff.mpr
      ⟨hrc_lsc, fun t _ ↦ by
          rw [funext (hrc_eq t)]; exact aestronglyMeasurable_spliceHalfLineLSC (γ t),
        hrc_bdd, fun t ht x ↦ ?_⟩,
    hrc_le, fun t ht x ↦ ?_⟩⟩
  · obtain ⟨hd, L, hL, heq⟩ := hpde_fc_u t ht x
    exact ⟨hd, L, hL, (hfc_eq_u t ht.le x ▸ heq).le⟩
  · obtain ⟨hd, L, hL, hge⟩ := hpde_fc_rc t ht x
    exact ⟨hd, L, hL, hfc_eq_rc t ht.le x ▸ hge⟩
  · obtain ⟨hd, L, hL, heq⟩ := hpde_fc_u t ht x
    exact ⟨hd, L, hL, hfc_eq_u t ht.le x ▸ heq⟩

end IntegrableExistence

end PaperLib.NonlocalCombustion
