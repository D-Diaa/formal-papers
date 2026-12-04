/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.BathtubPrinciple
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radially Weighted Measures and the Weighted Bathtub Principle

Extends the Lieb–Loss bathtub rearrangement principle
(`PaperLib.MeasureTheory.Integral.BathtubPrinciple`) to radially weighted measures
`γ_w = volume.withDensity (fun x ↦ ENNReal.ofReal (w ‖x‖))` on finite-dimensional real inner
product spaces `E` with `0 < Module.finrank ℝ E`, for continuous positive radial weights
`w : ℝ → ℝ`. All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `MeasureTheory.radialWeightedMeasure`: the radially weighted measure on `E` with radial density
  `x ↦ ENNReal.ofReal (w ‖x‖)`.
* `MeasureTheory.weightedEqualVolumeRadius`: the unique positive radius `R > 0` whose centered
  ball `Metric.ball 0 R` has the same `radialWeightedMeasure` as `Ω` (totalized to `0` when no
  such radius exists).

## Main results

* `MeasureTheory.isLocallyFiniteMeasure_radialWeightedMeasure`,
  `MeasureTheory.isOpenPosMeasure_radialWeightedMeasure`,
  `MeasureTheory.radialWeightedMeasure_eq_zero_iff`,
  `MeasureTheory.ae_eq_set_radialWeightedMeasure_iff`,
  `MeasureTheory.setIntegral_radialWeightedMeasure`: basic measure-theoretic properties and
  change-of-density identities for `radialWeightedMeasure`.
* `MeasureTheory.radialWeightedMeasure_ball_eq_integral`,
  `MeasureTheory.radialWeightedMeasure_ball_eq_intervalIntegral`,
  `MeasureTheory.strictMonoOn_radialWeightedMeasure_ball`,
  `MeasureTheory.continuousOn_radialWeightedMeasure_ball`,
  `MeasureTheory.tendsto_radialWeightedMeasure_ball_atTop`,
  `MeasureTheory.existsUnique_ball_radialWeightedMeasure_eq`,
  `MeasureTheory.weightedEqualVolumeRadius_pos`, `MeasureTheory.weightedEqualVolumeRadius_spec`,
  `MeasureTheory.weightedEqualVolumeRadius_unique`: polar ball-volume formula, monotonicity,
  continuity, growth, and existence/uniqueness of the equal-weighted-volume centered ball radius.
* `MeasureTheory.setIntegral_radialWeighted_ball_le_of_monotoneOn`,
  `MeasureTheory.setIntegral_radialWeighted_le_ball_of_antitoneOn`: weighted radial bathtub
  rearrangement inequalities for monotone and antitone radial profiles.
* `MeasureTheory.setIntegral_radialWeighted_ball_lt_of_monotoneOn_inside`,
  `MeasureTheory.setIntegral_radialWeighted_ball_lt_of_monotoneOn_outside`,
  `MeasureTheory.setIntegral_radialWeighted_lt_ball_of_antitoneOn_inside`,
  `MeasureTheory.setIntegral_radialWeighted_lt_ball_of_antitoneOn_outside`,
  `MeasureTheory.setIntegral_radialWeighted_eq_ball_iff_ae_of_strictMonoOn`,
  `MeasureTheory.setIntegral_radialWeighted_eq_ball_iff_ae_of_strictAntiOn`,
  `MeasureTheory.setIntegral_radialWeighted_eq_ball_iff_of_strictMonoOn`,
  `MeasureTheory.setIntegral_radialWeighted_eq_ball_iff_of_strictAntiOn`: one-sided strict
  rearrangement inequalities and a.e. / regular-open equality characterizations.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, American
  Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/014.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

bathtub principle, radial weight, rearrangement inequality, polar coordinates, equal-volume ball
-/

public section

namespace MeasureTheory

open Filter Metric Set
open scoped ENNReal Topology

section RadialWeightedMeasure

private lemma continuous_comp_norm_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) : Continuous (fun x : E ↦ f ‖x‖) :=
  hf.comp_continuous continuous_norm fun x ↦ norm_nonneg x

/-- Radially weighted measure $\gamma_w = \mathrm{vol}.\mathrm{withDensity}(x \mapsto
\mathrm{ofReal}(w(\|x\|)))$ on a finite-dimensional real inner product space $E$. -/
@[expose] noncomputable def radialWeightedMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : ℝ → ℝ) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (w ‖x‖)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional equality for `radialWeightedMeasure`. -/
lemma radialWeightedMeasure_def (w : ℝ → ℝ) :
    radialWeightedMeasure E w = volume.withDensity (fun x ↦ ENNReal.ofReal (w ‖x‖)) := rfl

/-- Evaluation of `radialWeightedMeasure E w` on a measurable set. -/
@[simp, grind =] lemma radialWeightedMeasure_apply {w : ℝ → ℝ} {s : Set E}
    (hs : MeasurableSet s) :
    radialWeightedMeasure E w s = ∫⁻ x in s, ENNReal.ofReal (w ‖x‖) :=
  withDensity_apply _ hs

/-- Evaluation of `radialWeightedMeasure E w` on an arbitrary set. -/
lemma radialWeightedMeasure_apply' (w : ℝ → ℝ) (s : Set E) :
    radialWeightedMeasure E w s = ∫⁻ x in s, ENNReal.ofReal (w ‖x‖) :=
  withDensity_apply' _ s

/-- The constant unit weight $w \equiv 1$ recovers Lebesgue measure `volume`. -/
@[simp] lemma radialWeightedMeasure_const_one :
    radialWeightedMeasure E (fun _ ↦ (1 : ℝ)) = volume := by
  simp [radialWeightedMeasure_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_ofReal_comp_norm {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) :
    Measurable (fun x : E ↦ ENNReal.ofReal (w ‖x‖)) :=
  (ENNReal.continuous_ofReal.comp (continuous_comp_norm_of_continuousOn hw_cont)).measurable

/-- When $w$ is continuous on $[0, \infty)$, `radialWeightedMeasure E w` is locally finite. -/
theorem isLocallyFiniteMeasure_radialWeightedMeasure {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) :
    IsLocallyFiniteMeasure (radialWeightedMeasure E w) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_comp_norm_of_continuousOn hw_cont)

/-- When $w$ is continuous on $[0, \infty)$, every bounded set has finite
`radialWeightedMeasure`. -/
theorem radialWeightedMeasure_lt_top_of_isBounded {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {s : Set E} (hs : Bornology.IsBounded s) :
    radialWeightedMeasure E w s < ⊤ := by
  have := isLocallyFiniteMeasure_radialWeightedMeasure (E := E) hw_cont
  exact (measure_mono subset_closure).trans_lt hs.isCompact_closure.measure_lt_top

/-- When $w$ is continuous on $[0, \infty)$, `radialWeightedMeasure E w s ≠ ⊤` for bounded $s$. -/
lemma radialWeightedMeasure_ne_top_of_isBounded {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {s : Set E} (hs : Bornology.IsBounded s) :
    radialWeightedMeasure E w s ≠ ⊤ :=
  (radialWeightedMeasure_lt_top_of_isBounded hw_cont hs).ne

/-- When $w$ is continuous and strictly positive on $[0, \infty)$, `radialWeightedMeasure E w`
is positive on every nonempty open set. -/
theorem isOpenPosMeasure_radialWeightedMeasure {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) :
    (radialWeightedMeasure E w).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' (measurable_ofReal_comp_norm hw_cont).aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr
      (hw_pos ‖x‖ (norm_nonneg x))).ne')).isOpenPosMeasure

/-- When $w$ is continuous and strictly positive on $[0, \infty)$, `radialWeightedMeasure E w`
has the exact same null sets as `volume`. -/
theorem radialWeightedMeasure_eq_zero_iff {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) {s : Set E} :
    radialWeightedMeasure E w s = 0 ↔ volume s = 0 := by
  rw [radialWeightedMeasure_def, withDensity_apply_eq_zero (measurable_ofReal_comp_norm hw_cont)]
  have huniv : {x : E | ENNReal.ofReal (w ‖x‖) ≠ 0} = Set.univ := by
    ext x; simp [hw_pos ‖x‖ (norm_nonneg x)]
  rw [huniv, Set.univ_inter]

/-- Almost-everywhere properties for `radialWeightedMeasure E w` and `volume` coincide when $w$
is continuous and strictly positive on $[0, \infty)$. -/
theorem ae_radialWeightedMeasure_iff {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) {P : E → Prop} :
    (∀ᵐ x ∂radialWeightedMeasure E w, P x) ↔ ∀ᵐ x ∂volume, P x := by
  simp only [ae_iff, radialWeightedMeasure_eq_zero_iff hw_cont hw_pos]

/-- Almost-everywhere set equality for `radialWeightedMeasure E w` coincides with that for
`volume` when $w$ is continuous and strictly positive on $[0, \infty)$. -/
theorem ae_eq_set_radialWeightedMeasure_iff {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) {s t : Set E} :
    s =ᵐ[radialWeightedMeasure E w] t ↔ s =ᵐ[volume] t :=
  ae_radialWeightedMeasure_iff hw_cont hw_pos

/-- Real-valued `radialWeightedMeasure` of a null-measurable set as a Lebesgue set integral of
$w(\|\cdot\|)$. -/
theorem radialWeightedMeasure_real_apply {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r)
    {s : Set E} (hs : NullMeasurableSet s volume) :
    (radialWeightedMeasure E w).real s = ∫ x in s, w ‖x‖ := by
  rw [radialWeightedMeasure_def, withDensity_real_apply_eq_integral
    (measurable_ofReal_comp_norm hw_cont).aemeasurable
    (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hs]
  exact setIntegral_congr_ae₀ hs (ae_of_all _ fun x _ ↦
    ENNReal.toReal_ofReal (hw_nonneg ‖x‖ (norm_nonneg x)))

/-- Integrability with respect to `radialWeightedMeasure E w` on $s$ is equivalent to Lebesgue
integrability of $x \mapsto w(\|x\|) f(x)$ on $s$. -/
theorem integrableOn_radialWeightedMeasure_iff {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r)
    {f : E → ℝ} {s : Set E} :
    IntegrableOn f s (radialWeightedMeasure E w) ↔
      IntegrableOn (fun x ↦ w ‖x‖ * f x) s volume := by
  rw [IntegrableOn, IntegrableOn, radialWeightedMeasure_def, restrict_withDensity' s,
    integrable_withDensity_iff_integrable_smul₀'
      (measurable_ofReal_comp_norm hw_cont).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg ‖x‖ (norm_nonneg x))]

/-- Change-of-measure identity for set integrals against `radialWeightedMeasure E w`. -/
theorem setIntegral_radialWeightedMeasure {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r)
    (f : E → ℝ) (s : Set E) :
    ∫ x in s, f x ∂radialWeightedMeasure E w = ∫ x in s, w ‖x‖ * f x := by
  rw [radialWeightedMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul₀' s
    (measurable_ofReal_comp_norm hw_cont).aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg ‖x‖ (norm_nonneg x))]

/-- Every radial profile continuous on $[0, \infty)$ is integrable on bounded sets with respect
to `radialWeightedMeasure E w`. -/
theorem integrableOn_radialWeightedMeasure_comp_norm_of_isBounded {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    {s : Set E} (hs : Bornology.IsBounded s) :
    IntegrableOn (fun x ↦ f ‖x‖) s (radialWeightedMeasure E w) := by
  have := isLocallyFiniteMeasure_radialWeightedMeasure (E := E) hw_cont
  exact ((continuous_comp_norm_of_continuousOn hf).continuousOn.integrableOn_compact
    hs.isCompact_closure).mono_set subset_closure

end RadialWeightedMeasure

section PolarAndEqualRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polar-coordinate formula for the weighted volume of a centered ball $B(0, R)$ when
$\dim E > 0$ and $w$ is continuous and nonnegative on $[0, \infty)$. -/
theorem radialWeightedMeasure_ball_eq_integral (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r) (R : ℝ) :
    (radialWeightedMeasure E w).real (Metric.ball (0 : E) R) =
      (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        ∫ s in Set.Ioo 0 R, s ^ (Module.finrank ℝ E - 1) * w s := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  rw [radialWeightedMeasure_real_apply hw_cont hw_nonneg measurableSet_ball.nullMeasurableSet]
  have hint : IntegrableOn (fun x : E ↦ w ‖x‖) (Metric.ball (0 : E) R) volume :=
    ((continuous_comp_norm_of_continuousOn hw_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) •
        ∫ θ : Metric.sphere (0 : E) 1, w ‖s • (θ : E)‖ ∂(volume : Measure E).toSphere)
      (fun s : ℝ ↦ ((Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1)) *
        (s ^ (Module.finrank ℝ E - 1) * w s))
      (Set.Ioo 0 R) := fun s hs ↦ by
    have hnorm : ∀ θ : Metric.sphere (0 : E) 1, ‖s • (θ : E)‖ = s := fun θ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere θ, mul_one]
    simp_rw [hnorm]
    rw [integral_const, smul_eq_mul, Measure.toSphere_real_apply_univ, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]

/-- Interval-integral form of `radialWeightedMeasure_ball_eq_integral` for $R \ge 0$. -/
theorem radialWeightedMeasure_ball_eq_intervalIntegral (hdim : 0 < Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r)
    {R : ℝ} (hR : 0 ≤ R) :
    (radialWeightedMeasure E w).real (Metric.ball (0 : E) R) =
      (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        ∫ s in (0 : ℝ)..R, s ^ (Module.finrank ℝ E - 1) * w s := by
  rw [radialWeightedMeasure_ball_eq_integral hdim hw_cont hw_nonneg R,
    intervalIntegral.integral_of_le hR, setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- When $\dim E > 0$ and $w$ is continuous and strictly positive on $[0, \infty)$, the weighted
ball volume $R \mapsto \gamma_w^{\mathrm{real}}(B(0, R))$ is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_radialWeightedMeasure_ball (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) :
    StrictMonoOn (fun R ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) R))
      (Set.Ici 0) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have := isOpenPosMeasure_radialWeightedMeasure (E := E) hw_cont hw_pos
  intro R₁ hR₁ R₂ _ hlt
  have hR₁_nonneg : 0 ≤ R₁ := hR₁
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let m : ℝ := (R₁ + R₂) / 2
  let δ : ℝ := (R₂ - R₁) / 2
  have hm_nonneg : 0 ≤ m := by dsimp only [m]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hsub_ball : Metric.ball (m • e) δ ⊆ Metric.ball (0 : E) R₂ \ Metric.ball (0 : E) R₁ := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hme_norm : ‖m • e‖ = m := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hm_nonneg]
    have hx_lt : ‖x‖ < R₂ := by
      have htri : ‖x‖ ≤ ‖x - m • e‖ + ‖m • e‖ := by simpa using norm_add_le (x - m • e) (m • e)
      dsimp only [m, δ] at hx hme_norm htri ⊢; linarith
    have hx_gt : R₁ < ‖x‖ := by
      have htri : ‖m • e‖ - ‖x - m • e‖ ≤ ‖x‖ := by
        linarith [norm_sub_norm_le (m • e) x, norm_sub_rev (m • e) x]
      dsimp only [m, δ] at hx hme_norm htri ⊢; linarith
    exact ⟨mem_ball_zero_iff.mpr hx_lt, mem_ball_zero_iff.not.mpr (not_lt.mpr hx_gt.le)⟩
  have hfin₂ : radialWeightedMeasure E w (Metric.ball (0 : E) R₂) ≠ ⊤ :=
    radialWeightedMeasure_ne_top_of_isBounded hw_cont Metric.isBounded_ball
  have hpos_diff : 0 < (radialWeightedMeasure E w).real
      (Metric.ball (0 : E) R₂ \ Metric.ball (0 : E) R₁) :=
    ENNReal.toReal_pos
      (ne_of_gt ((Metric.measure_ball_pos _ (m • e) hδ).trans_le (measure_mono hsub_ball)))
      ((measure_mono Set.sdiff_subset).trans_lt hfin₂.lt_top).ne
  have hsplit : (radialWeightedMeasure E w).real (Metric.ball (0 : E) R₂ \ Metric.ball (0 : E) R₁) =
      (radialWeightedMeasure E w).real (Metric.ball (0 : E) R₂) -
        (radialWeightedMeasure E w).real (Metric.ball (0 : E) R₁) :=
    measureReal_sdiff (Metric.ball_subset_ball hlt.le) measurableSet_ball hfin₂
  linarith

/-- When $\dim E > 0$ and $w$ is continuous and nonnegative on $[0, \infty)$, the weighted ball
volume $R \mapsto \gamma_w^{\mathrm{real}}(B(0, R))$ is continuous on $[0, \infty)$. -/
theorem continuousOn_radialWeightedMeasure_ball (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_nonneg : ∀ r ≥ 0, 0 ≤ w r) :
    ContinuousOn (fun R ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) R))
      (Set.Ici 0) := by
  intro R hR
  have hR0 : 0 ≤ R := hR
  have hRM : R ∈ Set.Ico 0 (R + 1) := ⟨hR0, lt_add_one R⟩
  have hint_M : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) * w s)
      (Set.uIcc 0 (R + 1)) volume := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ((continuous_pow (Module.finrank ℝ E - 1)).continuousOn.mul
      (hw_cont.mono Set.Icc_subset_Ici_self)).integrableOn_Icc
  have hcont_prim : ContinuousOn
      (fun r ↦ (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        ∫ s in (0 : ℝ)..r, s ^ (Module.finrank ℝ E - 1) * w s)
      (Set.Icc 0 (R + 1)) :=
    continuousOn_const.mul (Set.uIcc_of_le (a := (0 : ℝ)) (b := R + 1) (by linarith) ▸
      intervalIntegral.continuousOn_primitive_interval hint_M)
  have heq : Set.EqOn
      (fun r ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) r))
      (fun r ↦ (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        ∫ s in (0 : ℝ)..r, s ^ (Module.finrank ℝ E - 1) * w s)
      (Set.Ico 0 (R + 1)) := fun r hr ↦
    radialWeightedMeasure_ball_eq_intervalIntegral hdim hw_cont hw_nonneg hr.1
  have hcont_Ico : ContinuousWithinAt
      (fun r ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) r))
      (Set.Ico 0 (R + 1)) R :=
    ((hcont_prim.mono Set.Ico_subset_Icc_self).continuousWithinAt hRM).congr
      (fun _ hx ↦ heq hx) (heq hRM)
  have hnhds : 𝓝[Set.Ico 0 (R + 1)] R = 𝓝[Set.Ici 0] R := by
    rw [← Set.Ici_inter_Iio]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one R)))
  rwa [ContinuousWithinAt, ← hnhds]

/-- When $\dim E > 0$ and $w$ is continuous on $[0, \infty)$ with $w(r) \ge c > 0$ for all
$r \ge 0$, $\gamma_w^{\mathrm{real}}(B(0, R)) \to \infty$ as $R \to \infty$. -/
theorem tendsto_radialWeightedMeasure_ball_atTop (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r) :
    Tendsto (fun R ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) R)) atTop atTop := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have h1_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    Metric.measureReal_ball_pos volume 0 zero_lt_one
  have hpow_tend : Tendsto (fun R : ℝ ↦ c * (R ^ Module.finrank ℝ E *
      volume.real (Metric.ball (0 : E) 1))) atTop atTop :=
    ((tendsto_pow_atTop hdim.ne').atTop_mul_const h1_pos).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_) hpow_tend
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  dsimp only
  rw [← measureReal_ball_zero_of_pos hR_pos,
    radialWeightedMeasure_real_apply hw_cont (fun r hr ↦ (hc.trans_le (hw_ge r hr)).le)
      measurableSet_ball.nullMeasurableSet]
  have hint_c : IntegrableOn (fun _ : E ↦ c) (Metric.ball (0 : E) R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hint_w : IntegrableOn (fun x : E ↦ w ‖x‖) (Metric.ball (0 : E) R) volume :=
    ((continuous_comp_norm_of_continuousOn hw_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  calc c * volume.real (Metric.ball (0 : E) R)
      = ∫ _ in Metric.ball (0 : E) R, c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Metric.ball (0 : E) R, w ‖x‖ :=
      setIntegral_mono_on hint_c hint_w measurableSet_ball fun x _ ↦ hw_ge ‖x‖ (norm_nonneg x)

/-- Existence and uniqueness of the equal-weighted-volume ball radius $R > 0$ satisfying
$\gamma_w(B(0, R)) = \gamma_w(\Omega)$ for bounded measurable $\Omega \subseteq E$ with
$\mathrm{vol}(\Omega) > 0$. -/
theorem existsUnique_ball_radialWeightedMeasure_eq (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r)
    {Ω : Set E} (_hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) :
    ∃! R : ℝ, 0 < R ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω := by
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r hr ↦ hc.trans_le (hw_ge r hr)
  have hΩ_fin : radialWeightedMeasure E w Ω ≠ ⊤ :=
    radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd
  have hΩ_wpos : 0 < radialWeightedMeasure E w Ω := by
    rw [pos_iff_ne_zero, ne_eq, radialWeightedMeasure_eq_zero_iff hw_cont hw_pos]
    exact hΩ_pos.ne'
  have hV_pos : 0 < (radialWeightedMeasure E w).real Ω := ENNReal.toReal_pos hΩ_wpos.ne' hΩ_fin
  let φ : ℝ → ℝ := fun R ↦ (radialWeightedMeasure E w).real (Metric.ball (0 : E) R)
  have hφ_cont := continuousOn_radialWeightedMeasure_ball hdim hw_cont fun r hr ↦ (hw_pos r hr).le
  have hφ_mono := strictMonoOn_radialWeightedMeasure_ball hdim hw_cont hw_pos
  have hφ_tend := tendsto_radialWeightedMeasure_ball_atTop hdim hw_cont hc hw_ge
  obtain ⟨R₀, hR₀_ge, hR₀_nonneg⟩ :=
    ((tendsto_atTop.mp hφ_tend ((radialWeightedMeasure E w).real Ω)).and
      (eventually_ge_atTop (0 : ℝ))).exists
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hmem : (radialWeightedMeasure E w).real Ω ∈ Set.Icc (φ 0) (φ R₀) := by
    rw [hφ_zero]; exact ⟨hV_pos.le, hR₀_ge⟩
  obtain ⟨R, hR_Icc, hR_eq⟩ :=
    intermediate_value_Icc hR₀_nonneg (hφ_cont.mono Set.Icc_subset_Ici_self) hmem
  have hR_pos : 0 < R := lt_of_le_of_ne hR_Icc.1 fun h0 ↦ by
    have : φ 0 = (radialWeightedMeasure E w).real Ω := by simpa only [← h0] using hR_eq
    exact hV_pos.ne (hφ_zero.symm.trans this)
  refine ⟨R, ⟨hR_pos, ?_⟩, fun R' ⟨hR'_pos, hR'_eq⟩ ↦ ?_⟩
  · have hball_fin : radialWeightedMeasure E w (Metric.ball (0 : E) R) ≠ ⊤ :=
      radialWeightedMeasure_ne_top_of_isBounded hw_cont Metric.isBounded_ball
    exact (ENNReal.toReal_eq_toReal_iff' hball_fin hΩ_fin).mp hR_eq
  · have hR'_real : φ R' = φ R := by
      dsimp only [φ]
      rw [Measure.real, hR'_eq]
      exact hR_eq.symm
    exact hφ_mono.injOn hR'_pos.le hR_pos.le hR'_real

/-- Real-measure version of `existsUnique_ball_radialWeightedMeasure_eq`. -/
theorem existsUnique_ball_radialWeightedMeasure_real_eq (hdim : 0 < Module.finrank ℝ E)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c)
    (hw_ge : ∀ r ≥ 0, c ≤ w r) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume Ω) :
    ∃! R : ℝ, 0 < R ∧
      (radialWeightedMeasure E w).real (Metric.ball (0 : E) R) =
        (radialWeightedMeasure E w).real Ω := by
  have hΩ_fin : radialWeightedMeasure E w Ω ≠ ⊤ :=
    radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd
  obtain ⟨R, ⟨hR_pos, hR_eq⟩, huniq⟩ :=
    existsUnique_ball_radialWeightedMeasure_eq hdim hw_cont hc hw_ge hΩ_meas hΩ_bdd hΩ_pos
  refine ⟨R, ⟨hR_pos, congrArg ENNReal.toReal hR_eq⟩, fun R' ⟨hR'_pos, hR'_eq⟩ ↦ ?_⟩
  have hball_fin : radialWeightedMeasure E w (Metric.ball (0 : E) R') ≠ ⊤ :=
    radialWeightedMeasure_ne_top_of_isBounded hw_cont Metric.isBounded_ball
  exact huniq R' ⟨hR'_pos, (ENNReal.toReal_eq_toReal_iff' hball_fin hΩ_fin).mp hR'_eq⟩

end PolarAndEqualRadius

/-- Radius $R_\Omega > 0$ of the centered ball $B(0, R_\Omega)$ having the same
`radialWeightedMeasure` as $\Omega \subseteq E$ (totalized to $0$ when no such radius exists). -/
@[expose] noncomputable def weightedEqualVolumeRadius (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : ℝ → ℝ) (Ω : Set E) : ℝ := by
  classical
  exact if h : ∃ R : ℝ, 0 < R ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω
    then Classical.choose h else 0

section WeightedEqualVolumeRadiusAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional equality for `weightedEqualVolumeRadius`. -/
lemma weightedEqualVolumeRadius_def (w : ℝ → ℝ) (Ω : Set E) :
    weightedEqualVolumeRadius E w Ω = by
      classical
      exact if h : ∃ R : ℝ, 0 < R ∧
          radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω
        then Classical.choose h else 0 := rfl

private lemma weightedEqualVolumeRadius_pos_and_spec (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) :
    0 < weightedEqualVolumeRadius E w Ω ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) (weightedEqualVolumeRadius E w Ω)) =
        radialWeightedMeasure E w Ω := by
  classical
  obtain ⟨R, hR, _⟩ :=
    existsUnique_ball_radialWeightedMeasure_eq hdim hw_cont hc hw_ge hΩ_meas hΩ_bdd hΩ_pos
  have hex : ∃ R : ℝ, 0 < R ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω := ⟨R, hR⟩
  simp only [weightedEqualVolumeRadius_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Under positive weight lower bound and bounded measurable $\Omega$ with
$\mathrm{vol}(\Omega) > 0$, `weightedEqualVolumeRadius E w Ω` is strictly positive. -/
theorem weightedEqualVolumeRadius_pos (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) :
    0 < weightedEqualVolumeRadius E w Ω :=
  (weightedEqualVolumeRadius_pos_and_spec hdim hw_cont hc hw_ge hΩ_meas hΩ_bdd hΩ_pos).1

/-- Specification of `weightedEqualVolumeRadius E w Ω`: the centered ball of radius
`weightedEqualVolumeRadius E w Ω` has the same `radialWeightedMeasure` as $\Omega$. -/
theorem weightedEqualVolumeRadius_spec (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) :
    radialWeightedMeasure E w (Metric.ball (0 : E) (weightedEqualVolumeRadius E w Ω)) =
      radialWeightedMeasure E w Ω :=
  (weightedEqualVolumeRadius_pos_and_spec hdim hw_cont hc hw_ge hΩ_meas hΩ_bdd hΩ_pos).2

/-- Real-measure specification of `weightedEqualVolumeRadius E w Ω`. -/
theorem weightedEqualVolumeRadius_real_spec (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) {c : ℝ} (hc : 0 < c) (hw_ge : ∀ r ≥ 0, c ≤ w r)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_pos : 0 < volume Ω) :
    (radialWeightedMeasure E w).real (Metric.ball (0 : E) (weightedEqualVolumeRadius E w Ω)) =
      (radialWeightedMeasure E w).real Ω :=
  congrArg ENNReal.toReal
    (weightedEqualVolumeRadius_spec hdim hw_cont hc hw_ge hΩ_meas hΩ_bdd hΩ_pos)

/-- Uniqueness of `weightedEqualVolumeRadius E w Ω`: any $R > 0$ whose centered ball has the
same `radialWeightedMeasure` as $\Omega$ equals `weightedEqualVolumeRadius E w Ω`. -/
theorem weightedEqualVolumeRadius_unique (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) {Ω : Set E}
    {R : ℝ} (hR : 0 < R)
    (hΩ_eq : radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω) :
    R = weightedEqualVolumeRadius E w Ω := by
  classical
  have hex : ∃ R' : ℝ, 0 < R' ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) R') = radialWeightedMeasure E w Ω :=
    ⟨R, hR, hΩ_eq⟩
  simp only [weightedEqualVolumeRadius_def, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hreal : (radialWeightedMeasure E w).real (Metric.ball (0 : E) R) =
      (radialWeightedMeasure E w).real (Metric.ball (0 : E) (Classical.choose hex)) :=
    congrArg ENNReal.toReal (hΩ_eq.trans hspec.2.symm)
  exact (strictMonoOn_radialWeightedMeasure_ball hdim hw_cont hw_pos).injOn hR.le hspec.1.le hreal

/-- The equal-weighted-volume ball radius of a centered ball $B(0, R)$ ($R > 0$) is $R$. -/
theorem weightedEqualVolumeRadius_ball (hdim : 0 < Module.finrank ℝ E) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r) {R : ℝ} (hR : 0 < R) :
    weightedEqualVolumeRadius E w (Metric.ball (0 : E) R) = R :=
  (weightedEqualVolumeRadius_unique hdim hw_cont hw_pos hR rfl).symm

end WeightedEqualVolumeRadiusAPI

section WeightedBathtubRearrangement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-strict weighted radial bathtub rearrangement inequality for monotone profiles:
$\int_{B(0, R)} f(\|x\|)\,d\gamma_w \le \int_\Omega f(\|x\|)\,d\gamma_w$. -/
theorem setIntegral_radialWeighted_ball_le_of_monotoneOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w) ≤
      ∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w := by
  refine setIntegral_rearrangement_le_of_measureReal_eq (t_bar := f R)
    hΩ_meas measurableSet_ball
    (radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd)
    (radialWeightedMeasure_ne_top_of_isBounded hw_cont Metric.isBounded_ball)
    hint_Ω hint_ball (congrArg ENNReal.toReal hmeas.symm) ?_ ?_
  · intro x hx; exact hf_mono (norm_nonneg x) hR.le (mem_ball_zero_iff.mp hx.1).le
  · intro x hx; exact hf_mono hR.le (norm_nonneg x) (not_lt.mp (mem_ball_zero_iff.not.mp hx.2))

/-- Non-strict weighted radial bathtub rearrangement inequality for antitone profiles:
$\int_\Omega f(\|x\|)\,d\gamma_w \le \int_{B(0, R)} f(\|x\|)\,d\gamma_w$. -/
theorem setIntegral_radialWeighted_le_ball_of_antitoneOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hf_anti : AntitoneOn f (Set.Ici 0))
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) ≤
      ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w := by
  have h := setIntegral_radialWeighted_ball_le_of_monotoneOn hw_cont hf_anti.neg
    hΩ_meas hΩ_bdd hR hmeas hint_Ω.neg hint_ball.neg
  simpa only [integral_neg, neg_le_neg_iff] using h

private lemma measureReal_sdiff_ball_pos_of_not_ae_eq {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ}
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hne : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R)) :
    0 < (radialWeightedMeasure E w).real (Ω \ Metric.ball (0 : E) R) ∧
      0 < (radialWeightedMeasure E w).real (Metric.ball (0 : E) R \ Ω) := by
  have hΩ_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd
  have hB_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : E) R))
  have heq_sdiff := measureReal_sdiff_eq_of_measureReal_eq hΩ_meas measurableSet_ball
    hΩ_fin hB_fin (congrArg ENNReal.toReal hmeas.symm)
  have hne_w : ¬ (Ω =ᵐ[radialWeightedMeasure E w] Metric.ball (0 : E) R) := by
    rwa [ae_eq_set_radialWeightedMeasure_iff hw_cont hw_pos]
  have hpos₁ : 0 < (radialWeightedMeasure E w).real (Ω \ Metric.ball (0 : E) R) := by
    by_contra hle
    have hzero_real : (radialWeightedMeasure E w).real (Ω \ Metric.ball (0 : E) R) = 0 :=
      le_antisymm (not_lt.mp hle) measureReal_nonneg
    have hzero_real_B : (radialWeightedMeasure E w).real (Metric.ball (0 : E) R \ Ω) = 0 := by
      rw [heq_sdiff, hzero_real]
    have hfin₁ : radialWeightedMeasure E w (Ω \ Metric.ball (0 : E) R) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hΩ_fin.lt_top).ne
    have hfin₂ : radialWeightedMeasure E w (Metric.ball (0 : E) R \ Ω) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hB_fin.lt_top).ne
    exact hne_w (MeasureTheory.ae_eq_set.mpr
      ⟨(ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right hfin₁,
       (ENNReal.toReal_eq_zero_iff _).mp hzero_real_B |>.resolve_right hfin₂⟩)
  exact ⟨hpos₁, heq_sdiff ▸ hpos₁⟩

/-- Strict weighted radial bathtub inequality for monotone profiles under interior strictness
($f(r) < f(R)$ for all $r \in [0, R)$). -/
theorem setIntegral_radialWeighted_ball_lt_of_monotoneOn_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w))
    (hne : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R)) :
    (∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w) <
      ∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w := by
  have hΩ_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd
  have hB_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : E) R))
  have hpos_B := (measureReal_sdiff_ball_pos_of_not_ae_eq hw_cont hw_pos
    hΩ_meas hΩ_bdd hmeas hne).2
  let C : ℕ → Set E := fun n ↦
    {x : E | x ∈ Metric.ball (0 : E) R \ Ω ∧ ‖x‖ ≤ R - 1 / ((n : ℝ) + 1)}
  have hC_meas : ∀ n : ℕ, MeasurableSet (C n) := fun n ↦
    (measurableSet_ball.diff hΩ_meas).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hC_union : Metric.ball (0 : E) R \ Ω ⊆ ⋃ n : ℕ, C n := fun x hx ↦ by
    rcases exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hx.1)) with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hx, by linarith⟩
  have hex_n : ∃ n : ℕ, radialWeightedMeasure E w (C n) ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hzero := measure_mono_null hC_union (measure_iUnion_null_iff.mpr h_all)
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos_B
    exact hpos_B.false
  rcases hex_n with ⟨n, hn_ne⟩
  let r_n : ℝ := R - 1 / ((n : ℝ) + 1)
  have hCn_sub : C n ⊆ Metric.ball (0 : E) R \ Ω := fun _ hx ↦ hx.1
  have hCn_fin : radialWeightedMeasure E w (C n) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hCn_sub.trans Set.sdiff_subset)) hB_fin.lt_top).ne
  have hCn_pos : 0 < (radialWeightedMeasure E w).real (C n) := ENNReal.toReal_pos hn_ne hCn_fin
  rcases nonempty_of_measure_ne_zero hn_ne with ⟨x₀, hx₀⟩
  have hr_n_nonneg : 0 ≤ r_n := (norm_nonneg x₀).trans hx₀.2
  have hneg := setIntegral_rearrangement_lt_of_subset_general (f := fun x ↦ -f ‖x‖)
    measurableSet_ball hΩ_meas (hC_meas n) hB_fin hΩ_fin hint_ball.neg hint_Ω.neg
    (congrArg ENNReal.toReal hmeas) hCn_sub hCn_pos
    (neg_lt_neg (hf_strict r_n ⟨hr_n_nonneg, sub_lt_self R (by positivity)⟩))
    (fun x hx ↦ neg_le_neg (hf_mono hR.le (norm_nonneg x)
      (not_lt.mp (mem_ball_zero_iff.not.mp hx.2))))
    (fun x hx ↦ neg_le_neg (hf_mono (norm_nonneg x) hR.le (mem_ball_zero_iff.mp hx.1).le))
    (fun x hx ↦ neg_le_neg (hf_mono (norm_nonneg x) hr_n_nonneg hx.2))
  simpa only [integral_neg, neg_lt_neg_iff] using hneg

/-- Strict weighted radial bathtub inequality for monotone profiles under exterior strictness
($f(R) < f(r)$ for all $r > R$). -/
theorem setIntegral_radialWeighted_ball_lt_of_monotoneOn_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w))
    (hne : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R)) :
    (∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w) <
      ∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  have hΩ_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont hΩ_bdd
  have hB_fin := radialWeightedMeasure_ne_top_of_isBounded hw_cont
    (Metric.isBounded_ball : Bornology.IsBounded (Metric.ball (0 : E) R))
  have hpos_Ω := (measureReal_sdiff_ball_pos_of_not_ae_eq hw_cont hw_pos
    hΩ_meas hΩ_bdd hmeas hne).1
  have hsphere_zero : radialWeightedMeasure E w (Metric.sphere (0 : E) R) = 0 :=
    (radialWeightedMeasure_eq_zero_iff hw_cont hw_pos).mpr (Measure.addHaar_sphere volume 0 R)
  have hCB_ne_zero : radialWeightedMeasure E w (Ω \ Metric.closedBall (0 : E) R) ≠ 0 := by
    intro hzero
    have hsub : Ω \ Metric.ball (0 : E) R ⊆
        (Ω \ Metric.closedBall (0 : E) R) ∪ Metric.sphere (0 : E) R := fun x hx ↦ by
      rw [← Metric.ball_union_sphere]
      by_cases hxS : x ∈ Metric.sphere (0 : E) R
      · exact Or.inr hxS
      · exact Or.inl ⟨hx.1, fun hxB ↦ hx.2 (Or.resolve_right hxB hxS)⟩
    have hle := (measure_mono (μ := radialWeightedMeasure E w) hsub).trans (measure_union_le _ _)
    rw [hzero, hsphere_zero, add_zero, nonpos_iff_eq_zero] at hle
    exact (ENNReal.toReal_pos_iff.mp hpos_Ω).1.ne' hle
  let A : ℕ → Set E := fun n ↦ {x : E | x ∈ Ω ∧ R + 1 / ((n : ℝ) + 1) ≤ ‖x‖}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    hΩ_meas.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hA_union : Ω \ Metric.closedBall (0 : E) R ⊆ ⋃ n : ℕ, A n := fun x hx ↦ by
    rcases exists_nat_one_div_lt (sub_pos.mpr (not_le.mp (mem_closedBall_zero_iff.not.mp hx.2)))
      with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hx.1, by linarith⟩
  have hex_n : ∃ n : ℕ, radialWeightedMeasure E w (A n) ≠ 0 := by
    by_contra h_all; push Not at h_all
    exact hCB_ne_zero (measure_mono_null hA_union (measure_iUnion_null_iff.mpr h_all))
  rcases hex_n with ⟨n, hn_ne⟩
  let r_n : ℝ := R + 1 / ((n : ℝ) + 1)
  have hr_n_gt : R < r_n := lt_add_of_pos_right R (by positivity)
  have hAn_sub : A n ⊆ Ω \ Metric.ball (0 : E) R :=
    fun x hx ↦ ⟨hx.1, mem_ball_zero_iff.not.mpr (not_lt.mpr (hr_n_gt.le.trans hx.2))⟩
  have hAn_fin : radialWeightedMeasure E w (A n) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (s := A n) fun _ hx ↦ hx.1) hΩ_fin.lt_top).ne
  have hAn_pos : 0 < (radialWeightedMeasure E w).real (A n) := ENNReal.toReal_pos hn_ne hAn_fin
  exact setIntegral_rearrangement_lt_of_subset_general (f := fun x ↦ f ‖x‖)
    hΩ_meas measurableSet_ball (hA_meas n) hΩ_fin hB_fin hint_Ω hint_ball
    (congrArg ENNReal.toReal hmeas.symm) hAn_sub hAn_pos (hf_strict r_n hr_n_gt)
    (fun x hx ↦ hf_mono (norm_nonneg x) hR.le (mem_ball_zero_iff.mp hx.1).le)
    (fun x hx ↦ hf_mono hR.le (norm_nonneg x) (not_lt.mp (mem_ball_zero_iff.not.mp hx.2)))
    (fun x hx ↦ hf_mono (hR.trans hr_n_gt).le (norm_nonneg x) hx.2)

/-- Strict weighted radial bathtub inequality for antitone profiles under interior strictness. -/
theorem setIntegral_radialWeighted_lt_ball_of_antitoneOn_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w))
    (hne : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) <
      ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w := by
  have h := setIntegral_radialWeighted_ball_lt_of_monotoneOn_inside hw_cont hw_pos
    hf_anti.neg hΩ_meas hΩ_bdd hR (fun r hr ↦ neg_lt_neg (hf_strict r hr))
    hmeas hint_Ω.neg hint_ball.neg hne
  simpa only [integral_neg, neg_lt_neg_iff] using h

/-- Strict weighted radial bathtub inequality for antitone profiles under exterior strictness. -/
theorem setIntegral_radialWeighted_lt_ball_of_antitoneOn_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w))
    (hne : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) <
      ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w := by
  have h := setIntegral_radialWeighted_ball_lt_of_monotoneOn_outside hdim hw_cont hw_pos
    hf_anti.neg hΩ_meas hΩ_bdd hR (fun r hr ↦ neg_lt_neg (hf_strict r hr))
    hmeas hint_Ω.neg hint_ball.neg hne
  simpa only [integral_neg, neg_lt_neg_iff] using h

private lemma setIntegral_radialWeighted_eq_of_ae_eq {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    {Ω : Set E} {R : ℝ} (hae : Ω =ᵐ[volume] Metric.ball (0 : E) R) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
      ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w := by
  rw [Measure.restrict_congr_set ((ae_eq_set_radialWeightedMeasure_iff hw_cont hw_pos).mpr hae)]

private lemma eq_ball_iff_ae_eq_of_regular_open {Ω : Set E} {R : ℝ} (hR : 0 < R)
    (hreg : interior (closure Ω) = Ω) :
    Ω =ᵐ[volume] Metric.ball (0 : E) R ↔ Ω = Metric.ball (0 : E) R := by
  refine ⟨fun hae ↦ ?_, fun heq ↦ heq ▸ Eventually.of_forall fun _ ↦ Iff.rfl⟩
  have hreg_ball : interior (closure (Metric.ball (0 : E) R)) = Metric.ball (0 : E) R := by
    rw [closure_ball 0 hR.ne', interior_closedBall 0 hR.ne']
  exact TauCeti.eq_of_ae_eq_of_interior_closure_eq hreg hreg_ball hae

private lemma integral_eq_iff_ae_eq_of_strict {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    {Ω : Set E} {R : ℝ}
    (hstrict : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R) →
      (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) ≠
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  ⟨fun heq ↦ by_contra fun hne ↦ hstrict hne heq,
   setIntegral_radialWeighted_eq_of_ae_eq hw_cont hw_pos⟩

/-- Equality characterization (a.e.) for monotone profiles with interior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_mono_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  integral_eq_iff_ae_eq_of_strict hw_cont hw_pos fun hne ↦
    (setIntegral_radialWeighted_ball_lt_of_monotoneOn_inside hw_cont hw_pos hf_mono
      hΩ_meas hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball hne).ne'

/-- Equality characterization (a.e.) for monotone profiles with exterior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_mono_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  integral_eq_iff_ae_eq_of_strict hw_cont hw_pos fun hne ↦
    (setIntegral_radialWeighted_ball_lt_of_monotoneOn_outside hdim hw_cont hw_pos hf_mono
      hΩ_meas hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball hne).ne'

/-- Equality characterization (a.e.) for strictly monotone profiles on $[0, \infty)$. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_strictMonoOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_smono : StrictMonoOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  setIntegral_radialWeighted_eq_ball_iff_ae_of_mono_inside hw_cont hw_pos
    hf_smono.monotoneOn hΩ_meas hΩ_bdd hR (fun _ hr ↦ hf_smono hr.1 hR.le hr.2)
    hmeas hint_Ω hint_ball

/-- Equality characterization (a.e.) for antitone profiles with interior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_anti_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  integral_eq_iff_ae_eq_of_strict hw_cont hw_pos fun hne ↦
    (setIntegral_radialWeighted_lt_ball_of_antitoneOn_inside hw_cont hw_pos hf_anti
      hΩ_meas hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball hne).ne

/-- Equality characterization (a.e.) for antitone profiles with exterior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_anti_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  integral_eq_iff_ae_eq_of_strict hw_cont hw_pos fun hne ↦
    (setIntegral_radialWeighted_lt_ball_of_antitoneOn_outside hdim hw_cont hw_pos hf_anti
      hΩ_meas hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball hne).ne

/-- Equality characterization (a.e.) for strictly antitone profiles on $[0, \infty)$. -/
theorem setIntegral_radialWeighted_eq_ball_iff_ae_of_strictAntiOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_santi : StrictAntiOn f (Set.Ici 0)) {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω =ᵐ[volume] Metric.ball (0 : E) R :=
  setIntegral_radialWeighted_eq_ball_iff_ae_of_anti_inside hw_cont hw_pos
    hf_santi.antitoneOn hΩ_meas hΩ_bdd hR (fun _ hr ↦ hf_santi hr.1 hR.le hr.2)
    hmeas hint_Ω hint_ball

/-- Regular-open equality characterization for monotone profiles with interior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_mono_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_mono_inside hw_cont hw_pos hf_mono
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

/-- Regular-open equality characterization for monotone profiles with exterior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_mono_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_mono_outside hdim hw_cont hw_pos hf_mono
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

/-- Regular-open equality characterization for strictly monotone profiles on $[0, \infty)$. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_strictMonoOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_smono : StrictMonoOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_strictMonoOn hw_cont hw_pos hf_smono
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

/-- Regular-open equality characterization for antitone profiles with interior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_anti_inside {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hf_strict : ∀ r ∈ Set.Ico 0 R, f R < f r)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_anti_inside hw_cont hw_pos hf_anti
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

/-- Regular-open equality characterization for antitone profiles with exterior strictness. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_anti_outside
    (hdim : 0 < Module.finrank ℝ E) {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_anti : AntitoneOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R) (hf_strict : ∀ r > R, f r < f R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_anti_outside hdim hw_cont hw_pos hf_anti
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hf_strict hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

/-- Regular-open equality characterization for strictly antitone profiles on $[0, \infty)$. -/
theorem setIntegral_radialWeighted_eq_ball_iff_of_strictAntiOn {w f : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r ≥ 0, 0 < w r)
    (hf_santi : StrictAntiOn f (Set.Ici 0)) {Ω : Set E} (hΩ_reg : interior (closure Ω) = Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {R : ℝ} (hR : 0 < R)
    (hmeas : radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) R))
    (hint_Ω : IntegrableOn (fun x ↦ f ‖x‖) Ω (radialWeightedMeasure E w))
    (hint_ball : IntegrableOn (fun x ↦ f ‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w)) :
    (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        ∫ x in Metric.ball (0 : E) R, f ‖x‖ ∂radialWeightedMeasure E w ↔
      Ω = Metric.ball (0 : E) R :=
  (setIntegral_radialWeighted_eq_ball_iff_ae_of_strictAntiOn hw_cont hw_pos hf_santi
    (hΩ_reg ▸ isOpen_interior).measurableSet hΩ_bdd hR hmeas hint_Ω hint_ball).trans
    (eq_ball_iff_ae_eq_of_regular_open hR hΩ_reg)

end WeightedBathtubRearrangement

section Witnesses

/-- Positive witness on $\mathbb{R}^2$ with Gaussian-type radial weight $w(r) = e^{r^2/2}$:
the shifted ball $B(e_0, 1)$ has a positive equal-weighted-volume radius $R > 0$ and satisfies
the strict bathtub inequality for $f(r) = -r$. -/
theorem gaussianRadialWeight_strict_rearrangement_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let w : ℝ → ℝ := fun r ↦ Real.exp (r ^ 2 / 2)
    let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let Ω : Set E := Metric.ball e₀ 1
    let R : ℝ := weightedEqualVolumeRadius E w Ω
    0 < R ∧
      radialWeightedMeasure E w (Metric.ball (0 : E) R) = radialWeightedMeasure E w Ω ∧
      (∫ x in Ω, (-‖x‖) ∂radialWeightedMeasure E w) <
        ∫ x in Metric.ball (0 : E) R, (-‖x‖) ∂radialWeightedMeasure E w := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let w : ℝ → ℝ := fun r ↦ Real.exp (r ^ 2 / 2)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let Ω : Set E := Metric.ball e₀ 1
  let R : ℝ := weightedEqualVolumeRadius E w Ω
  have hdim : 0 < Module.finrank ℝ E := by simp [E]
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).continuousOn
  have hw_ge : ∀ r ≥ 0, (1 : ℝ) ≤ w r := fun r _ ↦ Real.one_le_exp (by positivity)
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r hr ↦ zero_lt_one.trans_le (hw_ge r hr)
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_pos : 0 < volume Ω := Metric.measure_ball_pos volume e₀ zero_lt_one
  have hR_pos : 0 < R :=
    weightedEqualVolumeRadius_pos hdim hw_cont zero_lt_one hw_ge hΩ_meas hΩ_bdd hΩ_pos
  have hR_spec : radialWeightedMeasure E w (Metric.ball (0 : E) R) =
      radialWeightedMeasure E w Ω :=
    weightedEqualVolumeRadius_spec hdim hw_cont zero_lt_one hw_ge hΩ_meas hΩ_bdd hΩ_pos
  have hreg_Ω : interior (closure Ω) = Ω := by
    rw [closure_ball e₀ one_ne_zero, interior_closedBall e₀ one_ne_zero]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, E]
  have hne_set : Ω ≠ Metric.ball (0 : E) R := fun heq ↦ by
    have h0 : (0 : E) ∈ Ω := by rw [heq]; exact mem_ball_self hR_pos
    simp [Ω, dist_eq_norm, he₀_norm] at h0
  have hne_ae : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) R) := by
    rw [eq_ball_iff_ae_eq_of_regular_open hR_pos hreg_Ω]
    exact hne_set
  have hint_Ω : IntegrableOn (fun x : E ↦ -‖x‖) Ω (radialWeightedMeasure E w) :=
    integrableOn_radialWeightedMeasure_comp_norm_of_isBounded hw_cont
      continuous_neg.continuousOn hΩ_bdd
  have hint_ball : IntegrableOn (fun x : E ↦ -‖x‖) (Metric.ball (0 : E) R)
      (radialWeightedMeasure E w) :=
    integrableOn_radialWeightedMeasure_comp_norm_of_isBounded hw_cont
      continuous_neg.continuousOn Metric.isBounded_ball
  refine ⟨hR_pos, hR_spec, ?_⟩
  exact setIntegral_radialWeighted_lt_ball_of_antitoneOn_inside hw_cont hw_pos
    (fun _ _ _ _ h ↦ neg_le_neg h) hΩ_meas hΩ_bdd hR_pos (fun r hr ↦ neg_lt_neg hr.2)
    hR_spec.symm hint_Ω hint_ball hne_ae

/-- Sharpness counterexample 1 (dropping strictness): for constant $f \equiv 1$ under $w \equiv 1$,
the shifted ball $B(e_0, 1) \subseteq \mathbb{R}^2$ has the same measure and integral as
$B(0, 1)$, yet $\neg(B(e_0, 1) =^{\mathrm{ae}}_{\mathrm{vol}} B(0, 1))$ and
$B(e_0, 1) \ne B(0, 1)$. -/
theorem exists_not_ae_eq_ball_with_const_profile :
    let E := EuclideanSpace ℝ (Fin 2)
    let w : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun _ ↦ 1
    let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let Ω : Set E := Metric.ball e₀ 1
    Bornology.IsBounded Ω ∧ IsOpen Ω ∧ interior (closure Ω) = Ω ∧
      AntitoneOn f (Set.Ici 0) ∧ MonotoneOn f (Set.Ici 0) ∧
      radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) 1) ∧
      (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        (∫ x in Metric.ball (0 : E) 1, f ‖x‖ ∂radialWeightedMeasure E w) ∧
      ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) 1) ∧ Ω ≠ Metric.ball (0 : E) 1 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let w : ℝ → ℝ := fun _ ↦ 1
  let f : ℝ → ℝ := fun _ ↦ 1
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let Ω : Set E := Metric.ball e₀ 1
  have hreg : interior (closure Ω) = Ω := by
    rw [closure_ball e₀ one_ne_zero, interior_closedBall e₀ one_ne_zero]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, E]
  have hne : Ω ≠ Metric.ball (0 : E) 1 := fun heq ↦ by
    have h0 : (0 : E) ∈ Ω := by rw [heq]; exact mem_ball_self zero_lt_one
    simp [Ω, dist_eq_norm, he₀_norm] at h0
  have hne_ae : ¬ (Ω =ᵐ[volume] Metric.ball (0 : E) 1) := by
    rw [eq_ball_iff_ae_eq_of_regular_open zero_lt_one hreg]
    exact hne
  have hvol : volume Ω = volume (Metric.ball (0 : E) 1) :=
    Measure.addHaar_ball_center volume e₀ 1
  refine ⟨Metric.isBounded_ball, Metric.isOpen_ball, hreg, antitoneOn_const, monotoneOn_const,
    ?_, ?_, hne_ae, hne⟩
  · simpa [w, radialWeightedMeasure_const_one] using hvol
  · simp only [radialWeightedMeasure_const_one, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    exact congrArg ENNReal.toReal hvol

/-- Sharpness counterexample 2 (dropping regular-openness): for strictly decreasing $f(r) = -r$
and Gaussian weight $w(r) = e^{r^2/2}$, the punctured ball $B(0, 1) \setminus \{0\} \subseteq
\mathbb{R}^2$ is bounded and open with the same $\gamma_w$-volume and integral as $B(0, 1)$,
yet $B(0, 1) \setminus \{0\} \ne B(0, 1)$. -/
theorem exists_open_ne_ball_with_strictAnti_eq_integral :
    let E := EuclideanSpace ℝ (Fin 2)
    let w : ℝ → ℝ := fun r ↦ Real.exp (r ^ 2 / 2)
    let f : ℝ → ℝ := fun r ↦ -r
    let Ω : Set E := Metric.ball (0 : E) 1 \ {0}
    Bornology.IsBounded Ω ∧ IsOpen Ω ∧ StrictAntiOn f (Set.Ici 0) ∧
      radialWeightedMeasure E w Ω = radialWeightedMeasure E w (Metric.ball (0 : E) 1) ∧
      (∫ x in Ω, f ‖x‖ ∂radialWeightedMeasure E w) =
        (∫ x in Metric.ball (0 : E) 1, f ‖x‖ ∂radialWeightedMeasure E w) ∧
      Ω =ᵐ[volume] Metric.ball (0 : E) 1 ∧ Ω ≠ Metric.ball (0 : E) 1 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let w : ℝ → ℝ := fun r ↦ Real.exp (r ^ 2 / 2)
  let f : ℝ → ℝ := fun r ↦ -r
  let Ω : Set E := Metric.ball (0 : E) 1 \ {0}
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).continuousOn
  have hw_pos : ∀ r ≥ 0, 0 < w r := fun r _ ↦ Real.exp_pos _
  have hae : Ω =ᵐ[volume] Metric.ball (0 : E) 1 :=
    sdiff_null_ae_eq_self (measure_singleton (0 : E))
  have hae_w : Ω =ᵐ[radialWeightedMeasure E w] Metric.ball (0 : E) 1 :=
    (ae_eq_set_radialWeightedMeasure_iff hw_cont hw_pos).mpr hae
  have hne : Ω ≠ Metric.ball (0 : E) 1 := fun heq ↦ by
    have h0 : (0 : E) ∈ Ω := by rw [heq]; exact mem_ball_self zero_lt_one
    exact h0.2 rfl
  refine ⟨Metric.isBounded_ball.subset Set.sdiff_subset,
    Metric.isOpen_ball.sdiff isClosed_singleton,
    fun _ _ _ _ h ↦ neg_lt_neg h, measure_congr hae_w, ?_, hae, hne⟩
  exact setIntegral_radialWeighted_eq_of_ae_eq hw_cont hw_pos hae

end Witnesses

end MeasureTheory
