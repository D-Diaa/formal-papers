module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbSobolev
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Circle Extrema, Smooth FTC Helpers, and Courant–Lebesgue Oscillation

This module establishes topological enclosure properties of homeomorphisms `f : ℂ ≃ₜ ℂ`,
smooth circle/radial fundamental-theorem-of-calculus estimates, annulus integrals, and the
Courant–Lebesgue oscillation inequality for global analytic `K`-quasiconformal homeomorphisms:

- **Circle extrema and topological enclosure**: `Complex.circleMin`, `Complex.circleMax`,
  `Complex.circleMin_le_of_le_norm`, `Complex.le_circleMax_of_norm_le`,
  `Complex.exists_mem_sphere_norm_le_circleMin`, `Complex.exists_mem_sphere_circleMax_le_norm`,
  `Complex.exists_mem_sphere_norm_sub_le`.
- **Smooth circle and radial FTC helpers**: `Complex.norm_sub_circleMap_le`,
  `Complex.norm_sub_radial_le`, `Complex.integral_annulus_inv_norm_sq`,
  `Complex.lintegral_annulus_inv_norm_sq`, `Complex.exists_angle_circleMap_eq`.
- **Courant–Lebesgue oscillation**: `Complex.courantLebesgue_oscillation`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology

section CircleExtremaAndTopology

/-- Minimum displacement `m_f(z₀, r) = inf_{‖z - z₀‖ = r} ‖f(z) - f(z₀)‖` on a circle. -/
noncomputable def circleMin (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  sInf ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r)

/-- Maximum displacement `M_f(z₀, r) = sup_{‖z - z₀‖ = r} ‖f(z) - f(z₀)‖` on a circle. -/
noncomputable def circleMax (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r)

lemma sphere_nonempty_of_nonneg (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (Metric.sphere z₀ r).Nonempty :=
  ⟨z₀ + (r : ℂ), by simp [Real.norm_of_nonneg hr]⟩

lemma exists_mem_sphere_eq_circleMin (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ = circleMin f z₀ r := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r) :=
    (isCompact_sphere z₀ r).image (by fun_prop)
  have hne : ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r).Nonempty :=
    (sphere_nonempty_of_nonneg z₀ hr).image _
  exact hcomp.sInf_mem hne

lemma exists_mem_sphere_eq_circleMax (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ = circleMax f z₀ r := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r) :=
    (isCompact_sphere z₀ r).image (by fun_prop)
  have hne : ((fun z : ℂ ↦ ‖f z - f z₀‖) '' Metric.sphere z₀ r).Nonempty :=
    (sphere_nonempty_of_nonneg z₀ hr).image _
  exact hcomp.sSup_mem hne

theorem circleMin_le_of_mem_sphere (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere z₀ r) : circleMin f z₀ r ≤ ‖f z - f z₀‖ := by
  have hbdd : BddBelow ((fun w : ℂ ↦ ‖f w - f z₀‖) '' Metric.sphere z₀ r) :=
    ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
  exact csInf_le hbdd ⟨z, hz, rfl⟩

theorem le_circleMax_of_mem_sphere (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} {z : ℂ}
    (hz : z ∈ Metric.sphere z₀ r) : ‖f z - f z₀‖ ≤ circleMax f z₀ r := by
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖f w - f z₀‖) '' Metric.sphere z₀ r) :=
    ((isCompact_sphere z₀ r).image (by fun_prop : Continuous fun w : ℂ ↦ ‖f w - f z₀‖)).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

theorem circleMin_pos (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < circleMin f z₀ r := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_eq_circleMin f z₀ hr.le
  rw [← hzeq, norm_pos_iff, sub_ne_zero]
  intro heq
  have hzz : z = z₀ := f.injective heq
  rw [hzz, Metric.mem_sphere, dist_self] at hz
  linarith

theorem circleMin_le_circleMax (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    circleMin f z₀ r ≤ circleMax f z₀ r := by
  obtain ⟨z, hz, hzeq⟩ := exists_mem_sphere_eq_circleMin f z₀ hr
  exact hzeq ▸ le_circleMax_of_mem_sphere f z₀ hz

lemma isConnected_compl_closedBall_complex (w₀ : ℂ) (R : ℝ) :
    IsConnected (Metric.closedBall w₀ R)ᶜ :=
  (TauCeti.isPathConnected_compl_closedBall
    (by rw [Complex.rank_real_complex]; norm_num) w₀ R).isConnected

/-- Topological minimum principle: every point at distance `≥ r` from `z₀` maps to distance
`≥ circleMin f z₀ r` from `f z₀`. -/
theorem circleMin_le_of_le_norm (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r ≤ ‖z - z₀‖) : circleMin f z₀ r ≤ ‖f z - f z₀‖ := by
  by_contra hlt
  push Not at hlt
  set m := circleMin f z₀ r
  have hm : 0 < m := circleMin_pos f z₀ hr
  have hconnB : IsConnected (Metric.ball (f z₀) m) :=
    (convex_ball (f z₀) m).isConnected ⟨f z₀, Metric.mem_ball_self hm⟩
  have hpre : IsPreconnected (f.symm '' Metric.ball (f z₀) m) :=
    hconnB.isPreconnected.image f.symm f.symm.continuous.continuousOn
  have hz0_mem : z₀ ∈ f.symm '' Metric.ball (f z₀) m :=
    ⟨f z₀, Metric.mem_ball_self hm, f.symm_apply_apply z₀⟩
  have hz_mem : z ∈ f.symm '' Metric.ball (f z₀) m :=
    ⟨f z, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, f.symm_apply_apply z⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w - z₀‖) (f.symm '' Metric.ball (f z₀) m) := by fun_prop
  have hr_mem : r ∈ Icc ‖z₀ - z₀‖ ‖z - z₀‖ := ⟨by simp [hr.le], hz⟩
  obtain ⟨w, hw_mem, hwr⟩ := hpre.intermediate_value hz0_mem hz_mem hcont hr_mem
  rcases hw_mem with ⟨y, hy, rfl⟩
  have hw_sphere : f.symm y ∈ Metric.sphere z₀ r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hwr
  have hge := circleMin_le_of_mem_sphere f z₀ hw_sphere
  rw [f.apply_symm_apply] at hge
  have hy_lt : ‖y - f z₀‖ < m := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  linarith

/-- Topological maximum principle: every point in `closedBall z₀ r` maps to distance
`≤ circleMax f z₀ r` from `f z₀`. -/
theorem le_circleMax_of_norm_le (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : ‖z - z₀‖ ≤ r) : ‖f z - f z₀‖ ≤ circleMax f z₀ r := by
  by_contra hlt
  push Not at hlt
  set M := circleMax f z₀ r
  have hconnE : IsConnected (Metric.closedBall (f z₀) M)ᶜ :=
    isConnected_compl_closedBall_complex (f z₀) M
  have hpre : IsPreconnected (f.symm '' (Metric.closedBall (f z₀) M)ᶜ) :=
    hconnE.isPreconnected.image f.symm f.symm.continuous.continuousOn
  have hz_mem : z ∈ f.symm '' (Metric.closedBall (f z₀) M)ᶜ :=
    ⟨f z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt, f.symm_apply_apply z⟩
  obtain ⟨R', hR'⟩ :=
    ((isCompact_closedBall z₀ (r + 1)).image f.continuous).isBounded.subset_closedBall (f z₀)
  set S : ℝ := max M R' + 1
  have hS_pos : 0 < S := by
    have hM0 : 0 ≤ M := (circleMin_pos f z₀ hr).le.trans (circleMin_le_circleMax f z₀ hr.le)
    linarith [le_max_left M R']
  let y' : ℂ := f z₀ + (S : ℂ)
  have hy'_norm : ‖y' - f z₀‖ = S := by
    simp [y', Real.norm_of_nonneg hS_pos.le]
  have hy'_mem : y' ∈ (Metric.closedBall (f z₀) M)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, hy'_norm, not_le]
    linarith [le_max_left M R']
  have hz'_mem : f.symm y' ∈ f.symm '' (Metric.closedBall (f z₀) M)ᶜ := ⟨y', hy'_mem, rfl⟩
  have hz'_gt : r < ‖f.symm y' - z₀‖ := by
    by_contra hle
    push Not at hle
    have hcb : f.symm y' ∈ Metric.closedBall z₀ (r + 1) := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hy'_in : y' ∈ Metric.closedBall (f z₀) R' := by
      simpa [f.apply_symm_apply] using hR' (Set.mem_image_of_mem f hcb)
    simp only [Metric.mem_closedBall, dist_eq_norm, hy'_norm] at hy'_in
    linarith [le_max_right M R']
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w - z₀‖)
      (f.symm '' (Metric.closedBall (f z₀) M)ᶜ) := by fun_prop
  have hr_mem : r ∈ Icc ‖z - z₀‖ ‖f.symm y' - z₀‖ := ⟨hz, hz'_gt.le⟩
  obtain ⟨w, hw_mem, hwr⟩ := hpre.intermediate_value hz_mem hz'_mem hcont hr_mem
  rcases hw_mem with ⟨y, hy, rfl⟩
  have hw_sphere : f.symm y ∈ Metric.sphere z₀ r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hwr
  have hle := le_circleMax_of_mem_sphere f z₀ hw_sphere
  rw [f.apply_symm_apply] at hle
  have hy_gt : M < ‖y - f z₀‖ := by
    simpa [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm] using hy
  linarith

/-- Every inner circle `sphere z₀ r` (`0 ≤ r ≤ r₀`) meets
`f⁻¹(closedBall (f z₀) (circleMin f z₀ r₀))`. -/
theorem exists_mem_sphere_norm_le_circleMin (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    ∃ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ ≤ circleMin f z₀ r₀ := by
  set m := circleMin f z₀ r₀
  have hm : 0 < m := circleMin_pos f z₀ hr₀
  obtain ⟨z₁, hz₁_s, hz₁_eq⟩ := exists_mem_sphere_eq_circleMin f z₀ hr₀.le
  have hconnB : IsConnected (Metric.closedBall (f z₀) m) :=
    (convex_closedBall (f z₀) m).isConnected ⟨f z₀, Metric.mem_closedBall_self hm.le⟩
  have hpre : IsPreconnected (f.symm '' Metric.closedBall (f z₀) m) :=
    hconnB.isPreconnected.image f.symm f.symm.continuous.continuousOn
  have hz0_mem : z₀ ∈ f.symm '' Metric.closedBall (f z₀) m :=
    ⟨f z₀, Metric.mem_closedBall_self hm.le, f.symm_apply_apply z₀⟩
  have hz1_mem : z₁ ∈ f.symm '' Metric.closedBall (f z₀) m :=
    ⟨f z₁, by simp [Metric.mem_closedBall, dist_eq_norm, hz₁_eq, m], f.symm_apply_apply z₁⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w - z₀‖)
      (f.symm '' Metric.closedBall (f z₀) m) := by fun_prop
  have hz1_norm : ‖z₁ - z₀‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₁_s
  have hr_mem : r ∈ Icc ‖z₀ - z₀‖ ‖z₁ - z₀‖ := ⟨by simp [hr], hz1_norm.symm ▸ hrr₀⟩
  obtain ⟨w, hw_mem, hwr⟩ := hpre.intermediate_value hz0_mem hz1_mem hcont hr_mem
  rcases hw_mem with ⟨y, hy, rfl⟩
  refine ⟨f.symm y, by simpa [Metric.mem_sphere, dist_eq_norm] using hwr, ?_⟩
  simpa [Metric.mem_closedBall, dist_eq_norm, f.apply_symm_apply] using hy

/-- Every outer circle `sphere z₀ s` (`r₀ ≤ s`) meets
`f⁻¹((ball (f z₀) (circleMax f z₀ r₀))ᶜ)`. -/
theorem exists_mem_sphere_circleMax_le_norm (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {r₀ s : ℝ}
    (hr₀ : 0 < r₀) (hr₀s : r₀ ≤ s) :
    ∃ z ∈ Metric.sphere z₀ s, circleMax f z₀ r₀ ≤ ‖f z - f z₀‖ := by
  set M := circleMax f z₀ r₀
  have hM : 0 < M := lt_of_lt_of_le (circleMin_pos f z₀ hr₀) (circleMin_le_circleMax f z₀ hr₀.le)
  obtain ⟨z₂, hz₂_s, hz₂_eq⟩ := exists_mem_sphere_eq_circleMax f z₀ hr₀.le
  have hsub1 : (Metric.closedBall (f z₀) M)ᶜ ⊆ (Metric.ball (f z₀) M)ᶜ :=
    Set.compl_subset_compl.mpr Metric.ball_subset_closedBall
  have hsub2 : (Metric.ball (f z₀) M)ᶜ ⊆ closure (Metric.closedBall (f z₀) M)ᶜ := by
    intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hw_ge : M ≤ ‖w - f z₀‖ := by
      simpa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm] using hw
    have hw_ne : w - f z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_ge
      linarith
    let u : ℂ := ((‖w - f z₀‖ : ℂ)⁻¹) * (w - f z₀)
    let w' : ℂ := w + ((ε / 2 : ℝ) : ℂ) * u
    refine ⟨w', ?_, ?_⟩
    · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      have hdiff : w' - f z₀ = (((‖w - f z₀‖ + ε / 2) / ‖w - f z₀‖ : ℝ) : ℂ) * (w - f z₀) := by
        simp only [w', u, Complex.ofReal_div, Complex.ofReal_add]
        have hn : (‖w - f z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
        field_simp [hn]
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
      linarith
    · rw [dist_eq_norm]
      have hsub_w : w - w' = -(((ε / 2 : ℝ) : ℂ) * u) := by simp [w']
      rw [hsub_w, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hu : ‖u‖ = 1 := by
        simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)
      rw [hu, mul_one]
      linarith
  have hpreE : IsPreconnected (Metric.ball (f z₀) M)ᶜ :=
    (isConnected_compl_closedBall_complex (f z₀) M).isPreconnected.subset_closure hsub1 hsub2
  have hpre : IsPreconnected (f.symm '' (Metric.ball (f z₀) M)ᶜ) :=
    hpreE.image f.symm f.symm.continuous.continuousOn
  have hz2_mem : z₂ ∈ f.symm '' (Metric.ball (f z₀) M)ᶜ :=
    ⟨f z₂, by simp [Metric.mem_ball, dist_eq_norm, hz₂_eq, M], f.symm_apply_apply z₂⟩
  obtain ⟨R', hR'⟩ :=
    ((isCompact_closedBall z₀ (s + 1)).image f.continuous).isBounded.subset_closedBall (f z₀)
  set S : ℝ := max M R' + 1
  have hS_pos : 0 < S := by linarith [le_max_left M R']
  let y' : ℂ := f z₀ + (S : ℂ)
  have hy'_norm : ‖y' - f z₀‖ = S := by simp [y', Real.norm_of_nonneg hS_pos.le]
  have hy'_mem : y' ∈ (Metric.ball (f z₀) M)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, hy'_norm, not_lt]
    linarith [le_max_left M R']
  have hz'_mem : f.symm y' ∈ f.symm '' (Metric.ball (f z₀) M)ᶜ := ⟨y', hy'_mem, rfl⟩
  have hz'_gt : s < ‖f.symm y' - z₀‖ := by
    by_contra hle
    push Not at hle
    have hcb : f.symm y' ∈ Metric.closedBall z₀ (s + 1) := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      linarith
    have hy'_in : y' ∈ Metric.closedBall (f z₀) R' := by
      simpa [f.apply_symm_apply] using hR' (Set.mem_image_of_mem f hcb)
    simp only [Metric.mem_closedBall, dist_eq_norm, hy'_norm] at hy'_in
    linarith [le_max_right M R']
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w - z₀‖)
      (f.symm '' (Metric.ball (f z₀) M)ᶜ) := by fun_prop
  have hz2_norm : ‖z₂ - z₀‖ = r₀ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz₂_s
  have hs_mem : s ∈ Icc ‖z₂ - z₀‖ ‖f.symm y' - z₀‖ := ⟨hz2_norm.symm ▸ hr₀s, hz'_gt.le⟩
  obtain ⟨w, hw_mem, hws⟩ := hpre.intermediate_value hz2_mem hz'_mem hcont hs_mem
  rcases hw_mem with ⟨y, hy, rfl⟩
  refine ⟨f.symm y, by simpa [Metric.mem_sphere, dist_eq_norm] using hws, ?_⟩
  simpa [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, f.apply_symm_apply] using hy

private lemma exists_mem_sphere_le_norm_sub (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {s : ℝ}
    (a : ℂ) {z : ℂ} (hz : z ∈ Metric.closedBall z₀ s) :
    ∃ w ∈ Metric.sphere z₀ s, ‖f z - a‖ ≤ ‖f w - a‖ := by
  have hcomp : IsCompact (Metric.closedBall z₀ s) := isCompact_closedBall z₀ s
  have hne : (Metric.closedBall z₀ s).Nonempty := ⟨z, hz⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖f w - a‖) (Metric.closedBall z₀ s) := by fun_prop
  obtain ⟨w, hw_cb, hw_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨w, ?_, hw_max hz⟩
  have hw_le : ‖w - z₀‖ ≤ s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_cb
  by_contra hw_not_sphere
  have hw_lt : ‖w - z₀‖ < s := lt_of_le_of_ne hw_le fun heq ↦
    hw_not_sphere (by simpa [Metric.mem_sphere, dist_eq_norm] using heq)
  have hopen : IsOpen (f '' Metric.ball z₀ s) := f.isOpenMap _ Metric.isOpen_ball
  have hfw_mem : f w ∈ f '' Metric.ball z₀ s :=
    ⟨w, by simpa [Metric.mem_ball, dist_eq_norm] using hw_lt, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (f w) hfw_mem
  let u : ℂ := if f w = a then 1 else ((‖f w - a‖ : ℂ)⁻¹) * (f w - a)
  let y' : ℂ := f w + ((ε / 2 : ℝ) : ℂ) * u
  have hu_norm : ‖u‖ = 1 := by
    by_cases hfa : f w = a
    · simp [u, hfa]
    · have hne0 : ‖f w - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hfa)
      simp only [u, hfa, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ hne0
  have hy'_in : y' ∈ Metric.ball (f w) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y' - f w = ((ε / 2 : ℝ) : ℂ) * u := by simp [y']
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
    linarith
  rcases hball hy'_in with ⟨w', hw'_ball, hw'_eq⟩
  have hw'_cb : w' ∈ Metric.closedBall z₀ s := Metric.ball_subset_closedBall hw'_ball
  have hle_max : ‖y' - a‖ ≤ ‖f w - a‖ := hw'_eq ▸ hw_max hw'_cb
  have hgt_max : ‖f w - a‖ < ‖y' - a‖ := by
    by_cases hfa : f w = a
    · simp only [y', u, hfa, ↓reduceIte, mul_one, add_sub_cancel_left, sub_self, norm_zero,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      linarith
    · have hne0 : ‖f w - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hfa)
      have hdiff : y' - a = (((‖f w - a‖ + ε / 2) / ‖f w - a‖ : ℝ) : ℂ) * (f w - a) := by
        simp only [y', u, hfa, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_add]
        have hnc : (‖f w - a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0
        field_simp [hnc]
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hne0]
      linarith
  linarith

/-- For any homeomorphism `f : ℂ ≃ₜ ℂ`, the diameter of `f(closedBall z₀ s)` is bounded by pairs of
points on `f(sphere z₀ s)`. -/
theorem exists_mem_sphere_norm_sub_le (f : ℂ ≃ₜ ℂ) (z₀ : ℂ) {s : ℝ}
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall z₀ s) (hz₂ : z₂ ∈ Metric.closedBall z₀ s) :
    ∃ w₁ ∈ Metric.sphere z₀ s, ∃ w₂ ∈ Metric.sphere z₀ s, ‖f z₁ - f z₂‖ ≤ ‖f w₁ - f w₂‖ := by
  obtain ⟨w₂, hw₂, h1⟩ := exists_mem_sphere_le_norm_sub f z₀ (f z₁) hz₂
  obtain ⟨w₁, hw₁, h2⟩ := exists_mem_sphere_le_norm_sub f z₀ (f w₂) hz₁
  refine ⟨w₁, hw₁, w₂, hw₂, ?_⟩
  rw [norm_sub_rev (f z₁) (f z₂)]
  exact h1.trans (by rw [norm_sub_rev]; exact h2)

end CircleExtremaAndTopology

section SmoothFTCHelpers

/-- Angular FTC estimate on a circle: if `u` has continuous Fréchet derivative `Du` along the circle
`sphere z₀ r` (`r > 0`), then for any `θ₁, θ₂ ∈ [-π, π]`,
`‖u (circleMap z₀ r θ₂) - u (circleMap z₀ r θ₁)‖ ≤ r * ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖`. -/
theorem norm_sub_circleMap_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} (hDu : Continuous Du)
    (z₀ : ℂ) {r : ℝ} (hr : 0 < r) {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Icc (-π) π) (hθ₂ : θ₂ ∈ Icc (-π) π)
    (hderiv : ∀ θ ∈ Icc (-π) π, HasFDerivAt u (Du (circleMap z₀ r θ)) (circleMap z₀ r θ)) :
    ‖u (circleMap z₀ r θ₂) - u (circleMap z₀ r θ₁)‖ ≤
      r * ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖ := by
  have hsub : uIcc θ₁ θ₂ ⊆ Icc (-π) π := uIcc_subset_Icc hθ₁ hθ₂
  have hcd : ∀ θ ∈ uIcc θ₁ θ₂, HasDerivAt (fun s : ℝ ↦ u (circleMap z₀ r s))
      (Du (circleMap z₀ r θ) (circleMap 0 r θ * I)) θ := fun θ hθ ↦
    (hderiv θ (hsub hθ)).comp_hasDerivAt θ (hasDerivAt_circleMap z₀ r θ)
  have hcont_g : Continuous (fun θ : ℝ ↦ Du (circleMap z₀ r θ) (circleMap 0 r θ * I)) :=
    (hDu.comp (continuous_circleMap z₀ r)).clm_apply
      ((continuous_circleMap 0 r).mul continuous_const)
  have hftc : ∫ θ in θ₁..θ₂, Du (circleMap z₀ r θ) (circleMap 0 r θ * I) =
      u (circleMap z₀ r θ₂) - u (circleMap z₀ r θ₁) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcd (hcont_g.intervalIntegrable _ _)
  rw [← hftc]
  have hnorm_pt (θ : ℝ) : ‖Du (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ≤
      r * ‖Du (circleMap z₀ r θ)‖ := by
    calc ‖Du (circleMap z₀ r θ) (circleMap 0 r θ * I)‖
        ≤ ‖Du (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ := (Du _).le_opNorm _
      _ = r * ‖Du (circleMap z₀ r θ)‖ := by
          rw [norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr, mul_comm]
  have hcont_rhs : Continuous (fun θ : ℝ ↦ r * ‖Du (circleMap z₀ r θ)‖) := by
    have hc : Continuous (fun θ : ℝ ↦ ‖Du (circleMap z₀ r θ)‖) :=
      continuous_norm.comp (hDu.comp (continuous_circleMap z₀ r))
    exact continuous_const.mul hc
  have hle_uIcc : ‖∫ θ in θ₁..θ₂, Du (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ≤
      ∫ θ in (min θ₁ θ₂)..(max θ₁ θ₂), r * ‖Du (circleMap z₀ r θ)‖ := by
    rcases le_total θ₁ θ₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      exact (intervalIntegral.norm_integral_le_integral_norm h12).trans
        (intervalIntegral.integral_mono_on h12 (hcont_g.norm.intervalIntegrable _ _)
          (hcont_rhs.intervalIntegrable _ _) fun θ _ ↦ hnorm_pt θ)
    · rw [min_eq_right h21, max_eq_left h21, intervalIntegral.integral_symm, norm_neg]
      exact (intervalIntegral.norm_integral_le_integral_norm h21).trans
        (intervalIntegral.integral_mono_on h21 (hcont_g.norm.intervalIntegrable _ _)
          (hcont_rhs.intervalIntegrable _ _) fun θ _ ↦ hnorm_pt θ)
  have hmono : ∫ θ in (min θ₁ θ₂)..(max θ₁ θ₂), r * ‖Du (circleMap z₀ r θ)‖ ≤
      ∫ θ in (-π)..π, r * ‖Du (circleMap z₀ r θ)‖ := by
    have hlo : -π ≤ min θ₁ θ₂ := le_min hθ₁.1 hθ₂.1
    have hhi : max θ₁ θ₂ ≤ π := max_le hθ₁.2 hθ₂.2
    have hnn : ∀ θ : ℝ, 0 ≤ r * ‖Du (circleMap z₀ r θ)‖ := fun _ ↦ by positivity
    have h1 : ∫ θ in (min θ₁ θ₂)..(max θ₁ θ₂), r * ‖Du (circleMap z₀ r θ)‖ ≤
        ∫ θ in (min θ₁ θ₂)..π, r * ‖Du (circleMap z₀ r θ)‖ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs.intervalIntegrable (μ := volume) (min θ₁ θ₂) (max θ₁ θ₂))
        (hcont_rhs.intervalIntegrable (μ := volume) (max θ₁ θ₂) π)
      have hpos : 0 ≤ ∫ θ in (max θ₁ θ₂)..π, r * ‖Du (circleMap z₀ r θ)‖ :=
        intervalIntegral.integral_nonneg hhi fun θ _ ↦ hnn θ
      linarith
    have h2 : ∫ θ in (min θ₁ θ₂)..π, r * ‖Du (circleMap z₀ r θ)‖ ≤
        ∫ θ in (-π)..π, r * ‖Du (circleMap z₀ r θ)‖ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs.intervalIntegrable (μ := volume) (-π) (min θ₁ θ₂))
        (hcont_rhs.intervalIntegrable (μ := volume) (min θ₁ θ₂) π)
      have hpos : 0 ≤ ∫ θ in (-π)..(min θ₁ θ₂), r * ‖Du (circleMap z₀ r θ)‖ :=
        intervalIntegral.integral_nonneg hlo fun θ _ ↦ hnn θ
      linarith
    exact h1.trans h2
  calc ‖∫ θ in θ₁..θ₂, Du (circleMap z₀ r θ) (circleMap 0 r θ * I)‖
      ≤ ∫ θ in (-π)..π, r * ‖Du (circleMap z₀ r θ)‖ := hle_uIcc.trans hmono
    _ = r * ∫ θ in (-π)..π, ‖Du (circleMap z₀ r θ)‖ := intervalIntegral.integral_const_mul _ _

/-- Radial FTC estimate along a ray: if `u` has continuous Fréchet derivative `Du` on the segment
`{circleMap z₀ ρ θ | ρ ∈ [a, b]}` (`a ≤ b`), then
`‖u (circleMap z₀ b θ) - u (circleMap z₀ a θ)‖ ≤ ∫ ρ in a..b, ‖Du (circleMap z₀ ρ θ)‖`. -/
theorem norm_sub_radial_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} (hDu : Continuous Du)
    (z₀ : ℂ) {a b : ℝ} (hab : a ≤ b) (θ : ℝ)
    (hderiv : ∀ ρ ∈ Icc a b, HasFDerivAt u (Du (circleMap z₀ ρ θ)) (circleMap z₀ ρ θ)) :
    ‖u (circleMap z₀ b θ) - u (circleMap z₀ a θ)‖ ≤
      ∫ ρ in a..b, ‖Du (circleMap z₀ ρ θ)‖ := by
  have hray (ρ : ℝ) : HasDerivAt (fun s : ℝ ↦ circleMap z₀ s θ) (Complex.exp (θ * I)) ρ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.exp (θ * I))
        (1 * Complex.exp (θ * I)) ρ :=
      (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const (Complex.exp (θ * I))
    simpa [circleMap] using h1.const_add z₀
  have hcd : ∀ ρ ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ u (circleMap z₀ s θ))
      (Du (circleMap z₀ ρ θ) (Complex.exp (θ * I))) ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le hab] at hρ
    exact (hderiv ρ hρ).comp_hasDerivAt ρ (hray ρ)
  have hcont_ray : Continuous (fun ρ : ℝ ↦ circleMap z₀ ρ θ) := by
    simp only [circleMap]; fun_prop
  have hcont_g : Continuous (fun ρ : ℝ ↦ Du (circleMap z₀ ρ θ) (Complex.exp (θ * I))) :=
    (hDu.comp hcont_ray).clm_apply continuous_const
  have hftc : ∫ ρ in a..b, Du (circleMap z₀ ρ θ) (Complex.exp (θ * I)) =
      u (circleMap z₀ b θ) - u (circleMap z₀ a θ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcd (hcont_g.intervalIntegrable _ _)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  refine intervalIntegral.integral_mono_on hab (hcont_g.norm.intervalIntegrable _ _)
    ((continuous_norm.comp (hDu.comp hcont_ray)).intervalIntegrable _ _) fun ρ _ ↦ ?_
  calc ‖Du (circleMap z₀ ρ θ) (Complex.exp (θ * I))‖
      ≤ ‖Du (circleMap z₀ ρ θ)‖ * ‖Complex.exp (θ * I)‖ := (Du _).le_opNorm _
    _ = ‖Du (circleMap z₀ ρ θ)‖ := by rw [Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Exact planar integral of `‖z - z₀‖⁻²` over a closed annulus `{a ≤ ‖z - z₀‖ ≤ b}`
(`0 < a ≤ b`). -/
theorem integral_annulus_inv_norm_sq (z₀ : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, (‖z - z₀‖ ^ 2)⁻¹ ∂volume =
      2 * π * Real.log (b / a) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (‖z - z₀‖ ^ 2)⁻¹)
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  rw [TauCeti.integral_annulus_eq_integral_circleMap ha.le hab hcont]
  have heq : ∀ r ∈ Icc a b,
      r • ∫ θ in (-π)..π, (‖circleMap z₀ r θ - z₀‖ ^ 2)⁻¹ = (2 * π) * r⁻¹ := fun r hr ↦ by
    have hrpos : 0 < r := lt_of_lt_of_le ha hr.1
    have hnorm : ∀ θ : ℝ, (‖circleMap z₀ r θ - z₀‖ ^ 2)⁻¹ = (r ^ 2)⁻¹ := fun θ ↦ by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hrpos]
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hrpos.ne']
    ring
  rw [intervalIntegral.integral_congr fun r hr ↦ heq r (uIcc_of_le hab ▸ hr),
    intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

/-- Extended-nonnegative planar integral of `‖z - z₀‖⁻²` over a closed annulus. -/
theorem lintegral_annulus_inv_norm_sq (z₀ : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ENNReal.ofReal ((‖z - z₀‖ ^ 2)⁻¹) ∂volume =
      ENNReal.ofReal (2 * π * Real.log (b / a)) := by
  set A : Set ℂ := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  have hA_comp : IsCompact A := by
    have hcl : IsClosed A :=
      (isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const)
    exact IsCompact.of_isClosed_subset (isCompact_closedBall z₀ b) hcl fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hcont : ContinuousOn (fun z : ℂ ↦ (‖z - z₀‖ ^ 2)⁻¹) A := by
    refine ContinuousOn.inv₀ (by fun_prop) fun z hz ↦ ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have hint : IntegrableOn (fun z : ℂ ↦ (‖z - z₀‖ ^ 2)⁻¹) A volume :=
    hcont.integrableOn_compact hA_comp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
    integral_annulus_inv_norm_sq z₀ ha hab]

/-- Every point `z ∈ sphere z₀ r` is parameterized by `circleMap z₀ r θ` for some
`θ ∈ Icc (-π) π`. -/
lemma exists_angle_circleMap_eq {z₀ z : ℂ} {r : ℝ}
    (hz : z ∈ Metric.sphere z₀ r) :
    ∃ θ ∈ Icc (-π) π, circleMap z₀ r θ = z := by
  refine ⟨Complex.arg (z - z₀), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  have hnorm : ‖z - z₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  simp only [circleMap, ← hnorm]
  rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]

end SmoothFTCHelpers

section CourantLebesgue

/-- **Courant–Lebesgue oscillation bound** for a global analytic `K`-quasiconformal homeomorphism
`f : ℂ ≃ₜ ℂ`: for any `z₀ ∈ ℂ`, `0 < r < R`, and `z₁, z₂ ∈ closedBall z₀ r`,
`‖f z₁ - f z₂‖ ^ 2 ≤ (2 * π * K * volume.real (f '' closedBall z₀ R)) / Real.log (R / r)`. -/
theorem courantLebesgue_oscillation {K : ℝ} {f : ℂ ≃ₜ ℂ}
    (hf : IsQuasiconformalHomeomorphOn K f Set.univ Set.univ)
    (z₀ : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall z₀ r) (hz₂ : z₂ ∈ Metric.closedBall z₀ r) :
    ‖f z₁ - f z₂‖ ^ 2 ≤
      (2 * π * K * volume.real (f '' Metric.closedBall z₀ R)) / Real.log (R / r) := by
  have hR_pos : 0 < R := hr.trans hrR
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hK0 : 0 ≤ K := zero_le_one.trans hf.one_le
  have hnorm_cont : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  set A : Set ℂ := {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R}
  let V : Opens ℂ := ⟨{z : ℂ | r / 2 < ‖z - z₀‖ ∧ ‖z - z₀‖ < 2 * R},
    (isOpen_lt continuous_const hnorm_cont).inter (isOpen_lt hnorm_cont continuous_const)⟩
  have hV_cl_sub : closure (V : Set ℂ) ⊆ {z : ℂ | r / 2 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 2 * R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const))
  have hVc : IsCompact (closure (V : Set ℂ)) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall z₀ (2 * R)) isClosed_closure
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using (hV_cl_sub hz).2
  have hA_sub_V : A ⊆ (V : Set ℂ) := fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hA_sub_clV : A ⊆ closure (V : Set ℂ) := hA_sub_V.trans subset_closure
  have hA_meas : MeasurableSet A :=
    ((isClosed_le continuous_const hnorm_cont).inter
      (isClosed_le hnorm_cont continuous_const)).measurableSet
  have hA_comp : IsCompact A :=
    IsCompact.of_isClosed_subset (isCompact_closedBall z₀ R)
      ((isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const))
      fun z hz ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hA_sub_cbR : A ⊆ Metric.closedBall z₀ R := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  have hvol_lt_top : volume (f '' Metric.closedBall z₀ R) < ⊤ :=
    ((isCompact_closedBall z₀ R).image f.continuous).measure_lt_top
  obtain ⟨fn, Dn, hfn_cont, hDn_cont, hfn_deriv, hfn_unif, hDn_L1⟩ :=
    exists_smooth_approx_of_isCompact_closure hf.hasWeakFDerivOn f.continuous.continuousOn
      V hVc (subset_univ _)
  -- Step 1: Bound `∫⁻ z in A, ofReal (‖Df z‖ / ‖z - z₀‖)` via Cauchy–Schwarz + area inequality.
  have hDf_lintegral :
      ∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) ∂volume ≤
        ENNReal.ofReal (Real.sqrt (2 * π * Real.log (R / r) *
          (K * volume.real (f '' Metric.closedBall z₀ R)))) := by
    have hmeas_inv : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖z - z₀‖⁻¹))
        (volume.restrict A) :=
      hnorm_cont.measurable.inv.aemeasurable.ennreal_ofReal
    have hmeas_Df : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖)
        (volume.restrict A) :=
      (measurable_fderiv ℝ (f : ℂ → ℂ)).norm.aemeasurable.ennreal_ofReal
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict A)
      Real.HolderConjugate.two_two hmeas_inv hmeas_Df
    have hfac1 : (∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (2 * π * Real.log (R / r))) := by
      have hpow : ∀ z : ℂ, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) =
          ENNReal.ofReal ((‖z - z₀‖ ^ 2)⁻¹) := fun z ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, inv_pow]
      simp_rw [hpow]
      rw [lintegral_annulus_inv_norm_sq z₀ hr hrR.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    have hfac2 : (∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ∂volume) ^
        (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (K * volume.real (f '' Metric.closedBall z₀ R))) := by
      have hsq_le : ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal (K * volume.real (f '' Metric.closedBall z₀ R)) := by
        have hae : ∀ᵐ z : ℂ ∂volume.restrict A,
            ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ≤
              ENNReal.ofReal K * ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) := by
          have hbel : ∀ᵐ z : ℂ ∂volume,
              ‖planarWirtingerDerivBar (f : ℂ → ℂ) z‖ ≤
                beltramiEccentricity K * ‖planarWirtingerDeriv (f : ℂ → ℂ) z‖ := by
            simpa only [Measure.restrict_univ] using hf.ae_norm_planarWirtingerDerivBar_le
          refine ae_restrict_of_ae (hbel.mono fun z hbelz ↦ ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
            ← ENNReal.ofReal_mul hK0]
          exact ENNReal.ofReal_le_ofReal (sq_norm_fderiv_le_mul_complexJacobian hf.one_le hbelz)
        have hdiff : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (f : ℂ → ℂ) z := by
          simpa only [Measure.restrict_univ] using hf.ae_differentiableAt
        have hJpos : ∀ᵐ z : ℂ ∂volume, 0 ≤ complexJacobian (f : ℂ → ℂ) z := by
          have h : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian (f : ℂ → ℂ) z := by
            simpa only [Measure.restrict_univ] using hf.ae_complexJacobian_pos
          exact h.mono fun _ hp ↦ hp.le
        calc ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ∂volume
            ≤ ∫⁻ z in A, ENNReal.ofReal K *
                ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) ∂volume :=
              lintegral_mono_ae hae
          _ = ENNReal.ofReal K *
                ∫⁻ z in A, ENNReal.ofReal (complexJacobian (f : ℂ → ℂ) z) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal K * volume (f '' A) := by
              gcongr
              exact lintegral_complexJacobian_le_volume_image hA_meas f.injective.injOn
                (ae_restrict_of_ae hdiff) (ae_restrict_of_ae hJpos)
          _ ≤ ENNReal.ofReal K * volume (f '' Metric.closedBall z₀ R) := by gcongr
          _ = ENNReal.ofReal (K * volume.real (f '' Metric.closedBall z₀ R)) := by
              rw [ENNReal.ofReal_mul hK0, Measure.real, ENNReal.ofReal_toReal hvol_lt_top.ne]
      calc (∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (K * volume.real (f '' Metric.closedBall z₀ R))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_le (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (K * volume.real (f '' Metric.closedBall z₀ R))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
    calc ∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) ∂volume
        = ∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) *
            ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ (∫⁻ z in A, ENNReal.ofReal (‖z - z₀‖⁻¹) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (f : ℂ → ℂ) z‖ ^ (2 : ℝ) ∂volume) ^
              (1 / 2 : ℝ) := by
          simpa only [one_div, Pi.mul_apply] using hcs
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * π * Real.log (R / r))) *
            ENNReal.ofReal (Real.sqrt (K * volume.real (f '' Metric.closedBall z₀ R))) := by
          rw [hfac1]; gcongr
      _ = ENNReal.ofReal (Real.sqrt (2 * π * Real.log (R / r) *
            (K * volume.real (f '' Metric.closedBall z₀ R)))) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
  -- Step 2: Integrate `‖f z₁ - f z₂‖ ≤ 2δ + s * ∫ ‖Dn n‖` divided by `s` over `[r, R]`.
  have hosc_le : ‖f z₁ - f z₂‖ * Real.log (R / r) ≤
      Real.sqrt (2 * π * Real.log (R / r) * (K * volume.real (f '' Metric.closedBall z₀ R))) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set δ : ℝ := η / (4 * Real.log (R / r))
    have hδ_pos : 0 < δ := by positivity
    have hev1 : ∀ᶠ n in atTop, ∀ z ∈ A, ‖fn n z - f z‖ ≤ δ := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfn_unif δ hδ_pos] with n hn z hz
      have h := hn z (hA_sub_clV hz)
      rw [dist_eq_norm, norm_sub_rev] at h
      exact h.le
    have hev2 : ∀ᶠ n in atTop,
        ∫⁻ z in V, ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ ∂volume <
          ENNReal.ofReal (η / (2 * (1 / r))) :=
      hDn_L1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hpt_s : ∀ s ∈ Icc r R,
        ‖f z₁ - f z₂‖ * s⁻¹ ≤ (2 * δ) * s⁻¹ + ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖ := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hr hs.1
      have hz1_s : z₁ ∈ Metric.closedBall z₀ s := Metric.closedBall_subset_closedBall hs.1 hz₁
      have hz2_s : z₂ ∈ Metric.closedBall z₀ s := Metric.closedBall_subset_closedBall hs.1 hz₂
      obtain ⟨w₁, hw₁, w₂, hw₂, hle_w⟩ := exists_mem_sphere_norm_sub_le f z₀ hz1_s hz2_s
      obtain ⟨θ₁, hθ₁, hθ₁_eq⟩ := exists_angle_circleMap_eq hw₁
      obtain ⟨θ₂, hθ₂, hθ₂_eq⟩ := exists_angle_circleMap_eq hw₂
      have hw1_A : w₁ ∈ A := by
        have hn : ‖w₁ - z₀‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hw₁
        exact ⟨hn.symm ▸ hs.1, hn.symm ▸ hs.2⟩
      have hw2_A : w₂ ∈ A := by
        have hn : ‖w₂ - z₀‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hw₂
        exact ⟨hn.symm ▸ hs.1, hn.symm ▸ hs.2⟩
      have hcirc_A : ∀ θ ∈ Icc (-π) π, circleMap z₀ s θ ∈ A := fun θ _ ↦ by
        simp only [A, Set.mem_ofPred_eq, circleMap_sub_center, norm_circleMap_zero,
          abs_of_pos hs_pos]
        exact hs
      have hftc := norm_sub_circleMap_le (hDn_cont n) z₀ hs_pos hθ₂ hθ₁
        fun θ hθ ↦ hfn_deriv n _ (hA_sub_V (hcirc_A θ hθ))
      rw [hθ₁_eq, hθ₂_eq] at hftc
      have htri : ‖f w₁ - f w₂‖ ≤ 2 * δ + s * ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖ := by
        have h1 : ‖f w₁ - f w₂‖ ≤
            ‖f w₁ - fn n w₁‖ + ‖fn n w₁ - fn n w₂‖ + ‖fn n w₂ - f w₂‖ := by
          have heq : f w₁ - f w₂ =
              (f w₁ - fn n w₁) + (fn n w₁ - fn n w₂) + (fn n w₂ - f w₂) := by ring
          rw [heq]
          linarith [norm_add_le (f w₁ - fn n w₁) (fn n w₁ - fn n w₂),
            norm_add_le (f w₁ - fn n w₁ + (fn n w₁ - fn n w₂)) (fn n w₂ - f w₂)]
        have hcl1 : ‖f w₁ - fn n w₁‖ ≤ δ := by rw [norm_sub_rev]; exact hn1 w₁ hw1_A
        have hcl2 : ‖fn n w₂ - f w₂‖ ≤ δ := hn1 w₂ hw2_A
        linarith
      have hdiv : ‖f z₁ - f z₂‖ ≤ 2 * δ + s * ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖ :=
        hle_w.trans htri
      calc ‖f z₁ - f z₂‖ * s⁻¹
          ≤ (2 * δ + s * ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖) * s⁻¹ := by gcongr
        _ = (2 * δ) * s⁻¹ + ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖ := by
            field_simp [hs_pos.ne']
    have hcont_inv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc r R) :=
      continuousOn_id.inv₀ fun s hs ↦ (lt_of_lt_of_le hr hs.1).ne'
    have hDn_circ_cont : Continuous (fun p : ℝ × ℝ ↦ ‖Dn n (circleMap z₀ p.1 p.2)‖) :=
      continuous_norm.comp ((hDn_cont n).comp (by simp only [circleMap]; fun_prop))
    have hcont_circ_int : Continuous (fun s : ℝ ↦ ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hDn_circ_cont (-π) π
    have hDn_ann_cont : ContinuousOn (fun z : ℂ ↦ ‖Dn n z‖ / ‖z - z₀‖) A :=
      (continuous_norm.comp (hDn_cont n)).continuousOn.div (by fun_prop) fun z hz ↦
        (lt_of_lt_of_le hr hz.1).ne'
    have hDn_A_eq : ∫ s in r..R, ∫ θ in (-π)..π, ‖Dn n (circleMap z₀ s θ)‖ =
        ∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume := by
      rw [TauCeti.integral_annulus_eq_integral_circleMap hr.le hrR.le hDn_ann_cont]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hrR.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hr hs.1
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs_pos,
        mul_div_cancel₀ _ hs_pos.ne']
    have hint_mono := intervalIntegral.integral_mono_on hrR.le
      ((continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc (μ := volume) hrR.le)
      (((continuousOn_const.mul hcont_inv).add
        hcont_circ_int.continuousOn).intervalIntegrable_of_Icc (μ := volume) hrR.le)
      hpt_s
    simp only [Pi.add_apply, Pi.mul_apply] at hint_mono
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hcont_inv.intervalIntegrable_of_Icc (μ := volume) hrR.le).const_mul (2 * δ))
      (hcont_circ_int.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_inv_of_pos hr hR_pos, hDn_A_eq] at hint_mono
    have hDn_int : IntegrableOn (fun z : ℂ ↦ ‖Dn n z‖ / ‖z - z₀‖) A volume :=
      hDn_ann_cont.integrableOn_compact hA_comp
    have hDn_real_le : ∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume ≤
        Real.sqrt (2 * π * Real.log (R / r) *
          (K * volume.real (f '' Metric.closedBall z₀ R))) + η / 2 := by
      have htot : ENNReal.ofReal (∫ z in A, ‖Dn n z‖ / ‖z - z₀‖ ∂volume) ≤
          ENNReal.ofReal (Real.sqrt (2 * π * Real.log (R / r) *
            (K * volume.real (f '' Metric.closedBall z₀ R))) + η / 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hDn_int
          (Eventually.of_forall fun _ ↦ by positivity),
          ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
        have htri : ∀ z ∈ A, ENNReal.ofReal (‖Dn n z‖ / ‖z - z₀‖) ≤
            ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) +
              ENNReal.ofReal (1 / r) * ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ := by
          intro z hz
          have hz_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le hr hz.1
          have hinv_le : ‖z - z₀‖⁻¹ ≤ 1 / r := by
            rw [one_div]; exact inv_anti₀ hr hz.1
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm_le :
              ‖Dn n z‖ ≤ ‖fderiv ℝ (f : ℂ → ℂ) z‖ + ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ :=
            norm_le_insert' _ _
          calc ‖Dn n z‖ / ‖z - z₀‖
              ≤ (‖fderiv ℝ (f : ℂ → ℂ) z‖ + ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖) / ‖z - z₀‖ := by
                gcongr
            _ = ‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖ +
                  ‖z - z₀‖⁻¹ * ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ := by ring
            _ ≤ ‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖ +
                  (1 / r) * ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ := by gcongr
        have hmeas_div :
            AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖))
              (volume.restrict A) :=
          ((measurable_fderiv ℝ (f : ℂ → ℂ)).norm.div
            hnorm_cont.measurable).aemeasurable.ennreal_ofReal
        have h1 : ∫⁻ z in A, ENNReal.ofReal (‖Dn n z‖ / ‖z - z₀‖) ∂volume ≤
            (∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) ∂volume) +
              ENNReal.ofReal (1 / r) *
                ∫⁻ z in V, ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ ∂volume := by
          calc ∫⁻ z in A, ENNReal.ofReal (‖Dn n z‖ / ‖z - z₀‖) ∂volume
              ≤ ∫⁻ z in A, (ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) +
                  ENNReal.ofReal (1 / r) * ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ) ∂volume :=
                setLIntegral_mono_ae' hA_meas (Eventually.of_forall htri)
            _ = (∫⁻ z in A, ENNReal.ofReal (‖fderiv ℝ (f : ℂ → ℂ) z‖ / ‖z - z₀‖) ∂volume) +
                  ENNReal.ofReal (1 / r) *
                    ∫⁻ z in A, ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ ∂volume := by
                rw [lintegral_add_left' hmeas_div,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ ≤ _ := by gcongr
        have h2 : ENNReal.ofReal (1 / r) *
              ∫⁻ z in V, ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ ∂volume ≤
            ENNReal.ofReal (η / 2) := by
          calc ENNReal.ofReal (1 / r) * ∫⁻ z in V, ‖Dn n z - fderiv ℝ (f : ℂ → ℂ) z‖ₑ ∂volume
              ≤ ENNReal.ofReal (1 / r) * ENNReal.ofReal (η / (2 * (1 / r))) := by
                gcongr
            _ = ENNReal.ofReal (η / 2) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp [hr.ne']
        exact h1.trans (add_le_add hDf_lintegral h2)
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
    have h2δ : 2 * δ * Real.log (R / r) = η / 2 := by
      simp only [δ]; field_simp [hlog_pos.ne']; ring
    linarith
  have hsq : (‖f z₁ - f z₂‖ * Real.log (R / r)) ^ 2 ≤
      2 * π * Real.log (R / r) * (K * volume.real (f '' Metric.closedBall z₀ R)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hosc_le 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  rw [le_div_iff₀ hlog_pos]
  have hmul : ‖f z₁ - f z₂‖ ^ 2 * Real.log (R / r) * Real.log (R / r) ≤
      2 * π * K * volume.real (f '' Metric.closedBall z₀ R) * Real.log (R / r) := by
    nlinarith [hsq]
  exact le_of_mul_le_mul_right hmul hlog_pos

end CourantLebesgue

end Complex
