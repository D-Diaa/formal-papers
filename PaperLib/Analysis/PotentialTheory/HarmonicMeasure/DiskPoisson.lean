/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PotentialTheory.HarmonicMeasure.Basic
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.PotentialTheory.HarmonicMeasure.PlanarBarrier

/-!
# Harmonic Measure of Planar Disks and Identification with the Poisson Integral

This module proves that every open Euclidean disk `Metric.ball c R` in `ℂ` is Dirichlet-regular
(`PaperLib.Complex.isDirichletRegular_ball`), identifies integration against
`PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) a` of continuous circle data
`g` with `TauCeti.planarPoissonIntegral g c R a`
(`PaperLib.Complex.integral_dirichletHarmonicMeasure_ball_eq_planarPoissonIntegral`) and at `a = c`
with the circumferential mean `Real.circleAverage g c R`
(`PaperLib.Complex.integral_dirichletHarmonicMeasure_ball_center_eq_circleAverage`), and records
that the punctured unit disk `Metric.ball (0 : ℂ) 1 \ {0}` is not Dirichlet-regular
(`PaperLib.Complex.not_isDirichletRegular_punctured_unitBall`).

## Main results

* `PaperLib.Complex.isDirichletRegular_ball`: every open disk `Metric.ball c R` in `ℂ` is
  Dirichlet-regular.
* `PaperLib.Complex.integral_dirichletHarmonicMeasure_ball_eq_planarPoissonIntegral`:
  harmonic-measure integration on `Metric.ball c R` agrees with `TauCeti.planarPoissonIntegral` for
  continuous boundary data on `Metric.sphere c R`.
* `PaperLib.Complex.integral_dirichletHarmonicMeasure_ball_center_eq_circleAverage`: at the center
  `c`, harmonic-measure integration on `Metric.ball c R` agrees with `Real.circleAverage g c R`.
* `PaperLib.Complex.not_isDirichletRegular_punctured_unitBall`: the punctured unit disk
  `Metric.ball (0 : ℂ) 1 \ {0}` fails `PaperLib.InnerProductSpace.IsDirichletRegular`.

## References

* L. C. Evans, *Partial Differential Equations*, American Mathematical Society, 2010,
  DOI: `10.1090/gsm/019`.
* J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge University Press, 2005,
  DOI: `10.1017/cbo9780511546617`.
-/

public section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace PaperLib.Complex

/-- Every open Euclidean disk `Metric.ball c R` in `ℂ` is Dirichlet-regular. -/
theorem isDirichletRegular_ball (c : ℂ) (R : ℝ) :
    PaperLib.InnerProductSpace.IsDirichletRegular (Metric.ball c R) := by
  rcases lt_or_ge 0 R with hR | hR
  · exact PaperLib.InnerProductSpace.isDirichletRegular_iff.mpr
      (forall_mem_frontier_ball_exists_isBarrier c hR)
  · rw [Metric.ball_eq_empty.mpr hR]
    exact PaperLib.InnerProductSpace.isDirichletRegular_empty

/-- **Identification of disk harmonic measure with the planar Poisson integral.** For `0 < R`,
`a ∈ Metric.ball c R`, and `g : ℂ → ℝ` continuous on `Metric.sphere c R`, integrating `g` against
`PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) a` yields
`TauCeti.planarPoissonIntegral g c R a`. -/
theorem integral_dirichletHarmonicMeasure_ball_eq_planarPoissonIntegral {c a : ℂ} {R : ℝ}
    (hR : 0 < R) {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere c R))
    (ha : a ∈ Metric.ball c R) :
    ∫ z, g z ∂PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) a =
      TauCeti.planarPoissonIntegral g c R a := by
  classical
  have hRabs : |R| = R := abs_of_pos hR
  have hg' : ContinuousOn g (Metric.sphere c |R|) := hRabs.symm ▸ hg
  have hg_ci : CircleIntegrable g c R := hg'.circleIntegrable'
  let u : ℂ → ℝ := fun z ↦
    if z ∈ Metric.ball c R then TauCeti.planarPoissonIntegral g c R z else g z
  have hu_harm : HarmonicOnNhd u (Metric.ball c R) := by
    intro z hz
    have hz_compl : z ∈ (Metric.sphere c |R|)ᶜ := by
      rw [hRabs]
      exact fun hzs ↦ (mem_ball.mp hz).ne (mem_sphere.mp hzs)
    have heq : u =ᶠ[𝓝 z] TauCeti.planarPoissonIntegral g c R := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      simp only [u, hy, ↓reduceIte]
    exact (harmonicAt_congr_nhds heq).2
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci z hz_compl)
  have hu_cont : ContinuousOn u (closure (Metric.ball c R)) := by
    rw [closure_ball c hR.ne']
    intro z hz_cb
    by_cases hz : z ∈ Metric.ball c R
    · have hz_compl : z ∈ (Metric.sphere c |R|)ᶜ := by
        rw [hRabs]
        exact fun hzs ↦ (mem_ball.mp hz).ne (mem_sphere.mp hzs)
      have heq : u =ᶠ[𝓝 z] TauCeti.planarPoissonIntegral g c R := by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy
        simp only [u, hy, ↓reduceIte]
      exact (((TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci).continuousOn z hz_compl
        |>.continuousAt (isClosed_sphere.isOpen_compl.mem_nhds hz_compl)).congr heq.symm)
        |>.continuousWithinAt
    · have hzs : z ∈ Metric.sphere c R :=
        mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz_cb) (not_lt.mp (mt mem_ball.mpr hz)))
      have huz : u z = g z := by simp only [u, hz, ↓reduceIte]
      rw [ContinuousWithinAt, huz, ← ball_union_sphere, nhdsWithin_union, tendsto_sup]
      refine ⟨?_, ?_⟩
      · have h1 :
            Tendsto (TauCeti.planarPoissonIntegral g c R) (𝓝[Metric.ball c R] z) (𝓝 (g z)) := by
          simpa only [hRabs] using
            TauCeti.tendsto_planarPoissonIntegral hg' (hRabs.symm ▸ hzs)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp only [u, hy, ↓reduceIte]
      · refine (hg z hzs).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyb : y ∉ Metric.ball c R := fun h ↦ (mem_ball.mp h).ne (mem_sphere.mp hy)
        simp only [u, hyb, ↓reduceIte]
  have hae : g =ᵐ[PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) a] u := by
    filter_upwards
      [PaperLib.InnerProductSpace.ae_mem_frontier_dirichletHarmonicMeasure (Metric.ball c R) a]
      with z hz
    rw [frontier_ball c hR.ne'] at hz
    have hzb : z ∉ Metric.ball c R := fun h ↦ (mem_ball.mp h).ne (mem_sphere.mp hz)
    simp only [u, hzb, ↓reduceIte]
  rw [integral_congr_ae hae,
    PaperLib.InnerProductSpace.integral_dirichletHarmonicMeasure_eq_of_harmonicOnNhd isOpen_ball
      isBounded_ball (isDirichletRegular_ball c R) hu_harm hu_cont ha]
  simp only [u, ha, ↓reduceIte]

/-- **Circumferential mean at the disk center.** For `0 < R` and `g : ℂ → ℝ` continuous on
`Metric.sphere c R`, integrating `g` against
`PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) c` recovers
`Real.circleAverage g c R`. -/
theorem integral_dirichletHarmonicMeasure_ball_center_eq_circleAverage {c : ℂ} {R : ℝ}
    (hR : 0 < R) {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere c R)) :
    ∫ z, g z ∂PaperLib.InnerProductSpace.dirichletHarmonicMeasure (Metric.ball c R) c =
      Real.circleAverage g c R := by
  rw [integral_dirichletHarmonicMeasure_ball_eq_planarPoissonIntegral hR hg (mem_ball_self hR),
    TauCeti.planarPoissonIntegral_def]
  refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
  have hzn : ‖z - c‖ = R := by
    rw [abs_of_pos hR] at hz
    exact mem_sphere_iff_norm.mp hz
  have hR0 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  simp [poissonKernel_def, hzn, div_self hR0]

/-- **Non-regularity of the punctured unit disk.** The punctured unit disk
`Metric.ball (0 : ℂ) 1 \ {0}` in `ℂ` is not Dirichlet-regular. -/
theorem not_isDirichletRegular_punctured_unitBall :
    ¬ PaperLib.InnerProductSpace.IsDirichletRegular (Metric.ball (0 : ℂ) 1 \ {0}) := by
  intro hreg
  obtain ⟨h0_fr, hno⟩ := not_exists_isBarrier_punctured_ball_center
  exact hno (PaperLib.InnerProductSpace.isDirichletRegular_iff.mp hreg 0 h0_fr)

end PaperLib.Complex
