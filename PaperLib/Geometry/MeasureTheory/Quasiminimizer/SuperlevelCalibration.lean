module

public import PaperLib.Geometry.MeasureTheory.Quasiminimizer.HolderConvergence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Calibration
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.Calculus.FDeriv.Clamp
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Topology.Order.Sublevel

/-!
# Calibration of Compact Regular `C²` Superlevel Domains

Smooth normal-field calibration for bounded regular `C²` superlevel domains `{x : E | 0 < u x}`
on finite-dimensional real inner product spaces, establishing `TauCeti.IsC2BoundedDomain`,
measure-theoretic essential interior and null-boundary structure, global perimeter
`ω`-quasiminimality, and the pointwise unit outer-normal formula
`ν(x) = -‖∇ u x‖⁻¹ • ∇ u x` on the topological frontier.

## Main declarations

- `TauCeti.essentialInterior_setOf_pos`,
  `TauCeti.measure_setOf_eq_zero_of_fderiv_ne_zero`: measure-theoretic essential interior and
  Lebesgue-null zero level set for regular `C¹` superlevel domains.
- `TauCeti.isC2BoundedDomain_setOf_pos`,
  `TauCeti.exists_isPerimeterQuasiminimizerOn_setOf_pos`,
  `TauCeti.outerNormal_setOf_pos`: bounded `C²` domain structure, perimeter `ω`-quasiminimality,
  and pointwise outer normal `-‖∇ u x‖⁻¹ • ∇ u x` on `frontier {x | 0 < u x}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set TopologicalSpace Module TestFunction InnerProductSpace
open scoped ENNReal NNReal Topology Distributions Gradient RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section RegularSuperlevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma eventually_ball_subset_setOf_pos_of_fderiv_ne_zero [CompleteSpace E]
    {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hx0 : u x = 0) (hreg : fderiv ℝ u x ≠ 0) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ball (x + (r / 2) • v) (r / 4) ⊆ {y : E | 0 < u y} ∩ ball x r := by
  set g := ∇ u x
  have hg_norm : ‖g‖ = ‖fderiv ℝ u x‖ := norm_gradient_eq_norm_fderiv u x
  have hg_pos : 0 < ‖g‖ := by rw [hg_norm]; exact norm_pos_iff.mpr hreg
  set v := ‖g‖⁻¹ • g
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, hg_pos.ne']
  have hgv : ⟪g, v⟫ = ‖g‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg_pos.ne']
  have hfd : HasFDerivAt u (toDual ℝ E g) x := by
    simpa [g, toDual_gradient] using hu.hasFDerivAt
  have hest : ∀ᶠ y in 𝓝 x, ‖u y - u x - (toDual ℝ E g) (y - x)‖ ≤ (‖g‖ / 6) * ‖y - x‖ :=
    hfd.isLittleO.bound (by positivity)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp hest
  refine ⟨v, hv1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩ y hy
  have hy_sub : ‖y - (x + (r / 2) • v)‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hy
  set w := y - (x + (r / 2) • v)
  have hyx_eq : y - x = (r / 2) • v + w := by dsimp [w]; abel
  have hyx_norm : ‖y - x‖ < 3 * r / 4 := by
    rw [hyx_eq]
    calc ‖(r / 2) • v + w‖ ≤ ‖(r / 2) • v‖ + ‖w‖ := norm_add_le _ _
      _ = r / 2 + ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr0), hv1, mul_one]
      _ < r / 2 + r / 4 := by linarith
      _ = 3 * r / 4 := by ring
  refine ⟨?_, ?_⟩
  · have hmem : y ∈ ball x δ := by rw [mem_ball, dist_eq_norm]; linarith
    have hbd : ‖u y - u x - (toDual ℝ E g) (y - x)‖ ≤ (‖g‖ / 6) * ‖y - x‖ := hδB hmem
    rw [hx0, sub_zero, toDual_apply_apply, hyx_eq, inner_add_right, real_inner_smul_right,
      hgv, Real.norm_eq_abs] at hbd
    have hgw : -‖g‖ * (r / 4) ≤ ⟪g, w⟫ := by
      have := abs_real_inner_le_norm g w
      linarith [(abs_le.mp this).1, mul_le_mul_of_nonneg_left hy_sub.le hg_pos.le]
    have hbd1 := (abs_le.mp hbd).1
    rw [hyx_eq] at hyx_norm
    have hmul : (‖g‖ / 6) * ‖(r / 2) • v + w‖ ≤ (‖g‖ / 6) * (3 * r / 4) :=
      mul_le_mul_of_nonneg_left hyx_norm.le (by positivity)
    change 0 < u y
    nlinarith
  · rw [mem_ball, dist_eq_norm]; linarith

private lemma not_hasDensityAt_one_of_fderiv_ne_zero (h1 : 1 ≤ finrank ℝ E) {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hx0 : u x = 0) (hreg : fderiv ℝ u x ≠ 0) :
    ¬ HasDensityAt volume {y : E | 0 < u y} x 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  intro hdens
  obtain ⟨v, _, hball⟩ := eventually_ball_subset_setOf_pos_of_fderiv_ne_zero hu.neg
    (by simp [hx0]) (by simpa [fderiv_neg] using hreg)
  have hbd : ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume ({y : E | 0 < u y} ∩ closedBall x r) / volume (closedBall x r) ≤
        1 - ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) := by
    filter_upwards [hball, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    set B := ball (x + (r / 2) • v) (r / 4)
    have hdisj : Disjoint ({y : E | 0 < u y} ∩ closedBall x r) B :=
      disjoint_left.mpr fun y hy1 hy2 ↦ by
        have hy_neg : 0 < -u y := (hr hy2).1
        have hy_pos : 0 < u y := hy1.1
        linarith
    have hsum :
        volume ({y : E | 0 < u y} ∩ closedBall x r) + volume B ≤ volume (closedBall x r) := by
      rw [← measure_union hdisj measurableSet_ball]
      exact measure_mono (union_subset inter_subset_right
        (hr.trans (inter_subset_right.trans ball_subset_closedBall)))
    have hvol_eq : volume B =
        ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) * volume (closedBall x r) := by
      rw [Measure.addHaar_ball volume _ (by positivity : 0 ≤ r / 4),
        Measure.addHaar_closedBall volume x hr0.le,
        show (r / 4) ^ finrank ℝ E = (1 / 4 : ℝ) ^ finrank ℝ E * r ^ finrank ℝ E by
          rw [← mul_pow]; ring,
        ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), mul_assoc]
    have hpos_cb : volume (closedBall x r) ≠ 0 := (measure_closedBall_pos volume x hr0).ne'
    have hfin_cb : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have hdiv_sum : volume ({y : E | 0 < u y} ∩ closedBall x r) / volume (closedBall x r) +
        ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) ≤ 1 := by
      rw [← ENNReal.div_self hpos_cb hfin_cb,
        ← ENNReal.mul_div_cancel_right (a := ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E))
          hpos_cb hfin_cb, ← ENNReal.add_div, ← hvol_eq]
      exact ENNReal.div_le_div_right hsum _
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hdiv_sum
  have hle := le_of_tendsto (hasDensityAt_iff.mp hdens) hbd
  have hlt : (1 : ℝ≥0∞) - ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) _)).ne'
  exact not_lt.mpr hle hlt

/-- For any `C¹` function `u : E → ℝ` in dimension `1 ≤ finrank ℝ E` with nonvanishing derivative
on `{u = 0}`, the measure-theoretic essential interior of `{x | 0 < u x}` equals `{x | 0 < u x}`. -/
theorem essentialInterior_setOf_pos (h1 : 1 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    essentialInterior volume {x : E | 0 < u x} = {x : E | 0 < u x} := by
  set E₀ := {x : E | 0 < u x}
  have hopen : IsOpen E₀ := isOpen_lt continuous_const hu.continuous
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    interior_subset_essentialInterior (hopen.interior_eq.symm ▸ hx)
  have hcl : 0 ≤ u x := by
    have := essentialInterior_subset_closure hx
    rwa [hu.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg] at this
  rcases lt_or_eq_of_le hcl with hpos | hzero
  · exact hpos
  · exact absurd (mem_essentialInterior.mp hx)
      (not_hasDensityAt_one_of_fderiv_ne_zero h1 (hu.differentiable one_ne_zero x) hzero.symm
        (hreg x hzero.symm))

/-- For any `C¹` function `u : E → ℝ` in dimension `1 ≤ finrank ℝ E` with nonvanishing derivative
on `{u = 0}`, the zero level set `{x | u x = 0}` has Lebesgue measure zero. -/
theorem measure_setOf_eq_zero_of_fderiv_ne_zero (h1 : 1 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    volume {x : E | u x = 0} = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set E₀ := {x : E | 0 < u x}
  have hmeas : NullMeasurableSet E₀ volume :=
    (isOpen_lt continuous_const hu.continuous).measurableSet.nullMeasurableSet
  refine measure_mono_null (fun x (hx : u x = 0) ↦ ?_) (measure_essentialBoundary hmeas)
  rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  refine ⟨not_hasDensityAt_one_of_fderiv_ne_zero h1 (hu.differentiable one_ne_zero x) hx
    (hreg x hx), ?_⟩
  obtain ⟨v, _, hball⟩ := eventually_ball_subset_setOf_pos_of_fderiv_ne_zero
    (hu.differentiable one_ne_zero x) hx (hreg x hx)
  set ω_n := (volume : Measure E).real (ball (0 : E) 1)
  have hωn_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ finrank ℝ E / ω_n)
  refine not_hasDensityAt_zero_of_eventually_ofReal_pow_le_mul_measure_inter_ball (c := c)
    ENNReal.ofReal_ne_top ?_
  filter_upwards [hball, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  calc ENNReal.ofReal (r ^ finrank ℝ E)
      = c * volume (ball (x + (r / 2) • v) (r / 4)) := by
        rw [Measure.addHaar_ball volume _ (by positivity : 0 ≤ r / 4),
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
          show (volume : Measure E).real (ball (0 : E) 1) = ω_n from rfl, ← mul_assoc,
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by norm_num) _) hωn_pos.le),
          ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (pow_nonneg (by norm_num) _) hωn_pos.le)
            (pow_nonneg (by positivity) _))]
        congr 1
        rw [div_pow]; field_simp [hωn_pos.ne']
    _ ≤ c * volume (E₀ ∩ ball x r) := by gcongr

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exists_c1_calibrating_field {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    ∃ (η : ℝ) (X : E → E), 0 < η ∧ ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
      (∀ x, ‖X x‖ ≤ 1) ∧
      ∀ x, |u x| ≤ η → X x = -‖∇ u x‖⁻¹ • ∇ u x ∧ fderiv ℝ u x (X x) = -‖fderiv ℝ u x‖ := by
  obtain ⟨η, hη, hη1, hηC⟩ := exists_forall_abs_le_notMem hu.continuous one_pos hK
    (isClosed_eq (hu.continuous_fderiv (by norm_num)) continuous_const)
    fun x hx h0 ↦ hreg x h0 hx
  let G : E → E := ∇ u
  have hG : ContDiff ℝ 1 G := hu.gradient_right (m := 1) (by norm_num)
  have hGnorm (x : E) : ‖G x‖ = ‖fderiv ℝ u x‖ := norm_gradient_eq_norm_fderiv u x
  have hGapp (x : E) : fderiv ℝ u x (G x) = ‖G x‖ ^ 2 := by
    rw [← toDual_gradient, toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hG0 {x : E} (hx : |u x| ≤ η) : G x ≠ 0 := by
    rw [← norm_ne_zero_iff, hGnorm, norm_ne_zero_iff]
    exact hηC x hx
  let ρ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  have hρ0 {x : E} (hx : η ≤ |u x|) : ρ (u x) = 0 := by
    rw [← Function.notMem_support, ρ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs]
    exact hx.not_gt
  have hρ1 {x : E} (hx : |u x| ≤ η / 2) : ρ (u x) = 1 :=
    ρ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, Real.norm_eq_abs])
  let X : E → E := fun x ↦ -((ρ (u x) * ‖G x‖⁻¹) • G x)
  have hXs : ContDiff ℝ 1 X := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hGx : G x = 0
    · have hx : η < |u x| := lt_of_not_ge fun h ↦ hG0 h hGx
      refine contDiffAt_const (c := (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [(hu.continuous.abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hx] with y hy
      simp [X, hρ0 (le_of_lt hy)]
    · exact ((((ρ.contDiff (n := 1)).comp (hu.of_le (by norm_num))).contDiffAt.mul
        ((hG.contDiffAt.norm ℝ hGx).inv (norm_ne_zero_iff.2 hGx))).smul hG.contDiffAt).neg
  have hXc : HasCompactSupport X := HasCompactSupport.intro hK fun x hx ↦ by
    have hx' : u x < -1 := not_le.1 hx
    have : η ≤ |u x| := hη1.trans (le_abs.2 (Or.inr (by linarith)))
    simp [X, hρ0 this]
  refine ⟨η / 2, X, half_pos hη, hXs, hXc, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hGx : G x = 0
    · simp [X, hGx]
    rw [show X x = -((ρ (u x) * ‖G x‖⁻¹) • G x) from rfl, norm_neg, norm_smul,
      Real.norm_of_nonneg (mul_nonneg ρ.nonneg (inv_nonneg.2 (norm_nonneg _))), mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hGx), mul_one]
    exact ρ.le_one
  · have hGx := hG0 (hx.trans (half_le_self hη.le))
    refine ⟨by simp [X, G, hρ1 hx], ?_⟩
    simp only [X, map_neg, map_smul, smul_eq_mul, hGapp, hρ1 hx, one_mul, ← hGnorm]
    field_simp [norm_ne_zero_iff.2 hGx]

private lemma clamp_shell_ibp {u : E → ℝ} (hu : ContDiff ℝ 1 u) {ε : ℝ} (hε : 0 < ε)
    (ψ : 𝓓((⊤ : Opens E), E)) :
    (∫ x, divergenceCLM ψ x * max 0 (min (u x) ε) =
      -∫ x in u ⁻¹' Ioo 0 ε, fderiv ℝ u x (ψ x)) ∧
    |ε * (∫ x, divergenceCLM ψ x * {x | 0 < u x}.indicator 1 x) -
        ∫ x, divergenceCLM ψ x * max 0 (min (u x) ε)| ≤
      ε * ∫ x in u ⁻¹' Ioo 0 ε, |divergenceCLM ψ x| := by
  set S := u ⁻¹' Ioo 0 ε
  set F := {x | 0 < u x}
  let v : E → ℝ := fun y ↦ max 0 (min (u y) ε)
  let D : E → ℝ := divergenceCLM ψ
  have hS : MeasurableSet S := hu.continuous.measurable measurableSet_Ioo
  have hF : MeasurableSet F := measurableSet_lt measurable_const hu.continuous.measurable
  have hD : Integrable D :=
    (divergenceCLM ψ).continuous.integrable_of_hasCompactSupport (divergenceCLM ψ).hasCompactSupport
  have hv : LocallyLipschitz v := (hu.locallyLipschitz.min_const ε).const_max 0
  have hibp : ∫ x, D x * v x = -∫ x in S, fderiv ℝ u x (ψ x) := by
    have := (hv.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))).hasWeakFDerivOn_fderiv
      (μ := volume) |>.integral_divergenceCLM_smul_eq_neg_integral ψ
    simp only [smul_eq_mul] at this
    rw [this, ← integral_indicator hS]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [v]
    rw [fderiv_max_min_eq_indicator hu.continuous hε x]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem (s := u ⁻¹' Ioo 0 ε) hx, indicator_of_mem hx]
    · rw [indicator_of_notMem (s := u ⁻¹' Ioo 0 ε) hx, indicator_of_notMem hx]; simp
  have hbdd (f : E → ℝ) (hf : Measurable f) (c : ℝ) (hfc : ∀ x, ‖f x‖ ≤ c) :
      Integrable fun x ↦ D x * f x :=
    hD.mul_bdd hf.aestronglyMeasurable (.of_forall hfc)
  have hFm : Measurable (F.indicator (1 : E → ℝ)) := measurable_const.indicator hF
  have hvm : Measurable v := hv.continuous.measurable
  have hFb (x : E) : ‖F.indicator (1 : E → ℝ) x‖ ≤ 1 := by by_cases hx : x ∈ F <;> simp [hx]
  have hvb (x : E) : ‖v x‖ ≤ ε := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_left 0 (min (u x) ε)], max_le hε.le (min_le_right _ _)⟩
  have hdiff : ∫ x, D x * (ε * F.indicator 1 x - v x) =
      ε * (∫ x, D x * F.indicator 1 x) - ∫ x, D x * v x := by
    rw [← integral_const_mul, ← integral_sub ((hbdd _ hFm 1 hFb).const_mul ε) (hbdd _ hvm ε hvb)]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have hrem : |∫ x, D x * (ε * F.indicator 1 x - v x)| ≤ ε * ∫ x in S, |D x| := by
    rw [← Real.norm_eq_abs, ← integral_indicator hS, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (((hD.abs.indicator hS)).const_mul ε)
      (.of_forall fun x ↦ norm_mul_sub_clamp_le_indicator (w := u) hε.le (D x) x)
  exact ⟨hibp, hdiff ▸ hrem⟩

private lemma tendsto_shell_setIntegral_zero {u : E → ℝ} (hu : Continuous u) {g : E → ℝ}
    (hg : Integrable g) :
    Tendsto (fun ε : ℝ ↦ ∫ x in u ⁻¹' Ioo 0 ε, g x) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun ε : ℝ ↦ ∫ x in u ⁻¹' Ioo 0 ε, g x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ x, (u ⁻¹' Ioo 0 ε).indicator g x := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (integral_indicator (hu.measurable measurableSet_Ioo)).symm
  rw [tendsto_congr' heq]
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ ‖g x‖)
    (Eventually.of_forall fun ε ↦ hg.aestronglyMeasurable.indicator
      (hu.measurable measurableSet_Ioo))
    (Eventually.of_forall fun ε ↦ .of_forall fun x ↦ norm_indicator_le_norm_self g x) hg.norm <|
    .of_forall fun x ↦ by
      by_cases hux : 0 < u x
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hux] with ε hε
        exact (indicator_of_notMem (s := u ⁻¹' Ioo 0 ε)
          (fun hmem ↦ not_lt.mpr hmem.2.le hε.2) g).symm
      · exact tendsto_const_nhds.congr fun ε ↦
          (indicator_of_notMem (s := u ⁻¹' Ioo 0 ε) (fun hmem ↦ hux hmem.1) g).symm

private lemma continuous_and_hasCompactSupport_trace_fderiv {X : E → E}
    (hX_c1 : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X) :
    Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) ∧
      HasCompactSupport (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) ∧
      Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) := by
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
  have hdivX_cont : Continuous divX := by
    simpa [divX, Function.comp_def] using
      (traceCLM ℝ E).continuous.comp (hX_c1.continuous_fderiv one_ne_zero)
  have hdivX_supp : HasCompactSupport divX :=
    hX_supp.fderiv ℝ |>.mono fun x hx h0 ↦ hx (by simp [divX, h0])
  exact ⟨hdivX_cont, hdivX_supp, hdivX_cont.integrable_of_hasCompactSupport hdivX_supp⟩

private lemma setIntegral_norm_fderiv_le_trace_calibrating {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) {η ε : ℝ} (hε0 : 0 < ε) (hεη : ε ≤ η) {X : E → E}
    (hX_c1 : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X)
    (hX_band : ∀ x, |u x| ≤ η → fderiv ℝ u x (X x) = -‖fderiv ℝ u x‖) :
    ∫ x in u ⁻¹' Ioo 0 ε, ‖fderiv ℝ u x‖ ≤
      ε * ((∫ x, LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) * {x | 0 < u x}.indicator 1 x) +
        ∫ x in u ⁻¹' Ioo 0 ε, |LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)|) := by
  set E₀ := {x : E | 0 < u x}
  set S := u ⁻¹' Ioo 0 ε
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hE₀_meas : MeasurableSet E₀ := measurableSet_lt measurable_const hu.continuous.measurable
  have hE₀_sub : E₀ ⊆ {x : E | -1 ≤ u x} := fun x hx ↦ by
    change 0 < u x at hx; change -1 ≤ u x; linarith
  have hE₀_fin : volume E₀ < ∞ := lt_of_le_of_lt (measure_mono hE₀_sub) hK.measure_lt_top
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
  obtain ⟨_, _, hdivX_int⟩ := continuous_and_hasCompactSupport_trace_fderiv hX_c1 hX_supp
  have hS_meas : MeasurableSet S := hu.continuous.measurable measurableSet_Ioo
  have hS_sub : S ⊆ E₀ := fun _ hx ↦ hx.1
  have hdu_int_K : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) {x : E | -1 ≤ u x} :=
    (hu1.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact hK
  have hdu_int : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) S :=
    hdu_int_K.mono_set (hS_sub.trans hE₀_sub)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set C := (∫ x in S, ‖fderiv ℝ u x‖) +
    2 * ε * (‖traceCLM ℝ E‖ * volume.real E₀) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (add_nonneg
      (setIntegral_nonneg hS_meas fun _ _ ↦ norm_nonneg (fderiv ℝ u _))
      (by positivity)) one_pos
  set τ := δ / C
  have hτ : 0 < τ := div_pos hδ hC_pos
  obtain ⟨ψ, _, hψ⟩ := hX_c1.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := (⊤ : Opens E))
    hX_supp.isCompact subset_rfl one_pos (subset_univ _) hτ
  obtain ⟨hibp_ψ, hrem_ψ⟩ := clamp_shell_ibp hu1 hε0 ψ
  have hlow_ψ : (∫ x in S, ‖fderiv ℝ u x‖) - τ * (∫ x in S, ‖fderiv ℝ u x‖) ≤
      -∫ x in S, fderiv ℝ u x (ψ x) := by
    have h1' : ∫ x in S, (‖fderiv ℝ u x‖ - τ * ‖fderiv ℝ u x‖) ≤
        ∫ x in S, (-fderiv ℝ u x (ψ x)) := by
      refine setIntegral_mono_on (hdu_int.sub (hdu_int.const_mul τ))
        (((hu1.continuous_fderiv one_ne_zero).clm_apply ψ.continuous).neg.continuousOn
          |>.integrableOn_compact hK |>.mono_set (hS_sub.trans hE₀_sub)) hS_meas fun x hx ↦ ?_
      have hx_abs : |u x| ≤ η := by rw [abs_of_pos hx.1]; exact hx.2.le.trans hεη
      have hband := hX_band x hx_abs
      have hdiff_app : fderiv ℝ u x (ψ x) - fderiv ℝ u x (X x) =
          fderiv ℝ u x (ψ x - X x) := (map_sub _ _ _).symm
      have hnorm_app : |fderiv ℝ u x (ψ x - X x)| ≤ ‖fderiv ℝ u x‖ * τ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hψ x).1) (norm_nonneg _))
      linarith [(abs_le.mp hnorm_app).2]
    rwa [integral_sub hdu_int (hdu_int.const_mul τ), integral_const_mul, integral_neg] at h1'
  have htr_diff (x : E) : |divergenceCLM ψ x - divX x| ≤ ‖traceCLM ℝ E‖ * τ := by
    rw [divergenceCLM_apply]
    have htr : LinearMap.trace ℝ E (fderiv ℝ (ψ : E → E) x : E →ₗ[ℝ] E) - divX x =
        traceCLM ℝ E (fderiv ℝ (ψ : E → E) x - fderiv ℝ X x) := by simp [divX, map_sub]
    rw [htr, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hψ x).2) (norm_nonneg _))
  have hint_E₀_diff : ∫ x, divergenceCLM ψ x * E₀.indicator 1 x ≤
      (∫ x, divX x * E₀.indicator 1 x) + ‖traceCLM ℝ E‖ * τ * volume.real E₀ := by
    have hi1 : Integrable (fun x ↦ divergenceCLM ψ x * E₀.indicator 1 x) :=
      ((divergenceCLM ψ).continuous.integrable_of_hasCompactSupport
        (divergenceCLM ψ).hasCompactSupport).mul_bdd (c := 1)
        (measurable_const.indicator hE₀_meas).aestronglyMeasurable
        (.of_forall fun x ↦ by by_cases hx : x ∈ E₀ <;> simp [hx])
    have hi2 : Integrable (fun x ↦ divX x * E₀.indicator 1 x) :=
      hdivX_int.mul_bdd (c := 1) (measurable_const.indicator hE₀_meas).aestronglyMeasurable
        (.of_forall fun x ↦ by by_cases hx : x ∈ E₀ <;> simp [hx])
    have hsub_le : ∫ x, (divergenceCLM ψ x * E₀.indicator 1 x - divX x * E₀.indicator 1 x) ≤
        ‖traceCLM ℝ E‖ * τ * volume.real E₀ := by
      calc ∫ x, (divergenceCLM ψ x * E₀.indicator 1 x - divX x * E₀.indicator 1 x)
          = ∫ x in E₀, (divergenceCLM ψ x - divX x) := by
            rw [← integral_indicator hE₀_meas]
            exact integral_congr_ae (.of_forall fun x ↦ by
              by_cases hx : x ∈ E₀ <;> simp [hx])
        _ ≤ ‖∫ x in E₀, (divergenceCLM ψ x - divX x)‖ := Real.le_norm_self _
        _ ≤ (‖traceCLM ℝ E‖ * τ) * volume.real E₀ :=
            norm_setIntegral_le_of_norm_le_const hE₀_fin fun x _ ↦ by
              simpa [Real.norm_eq_abs] using htr_diff x
    rw [integral_sub hi1 hi2] at hsub_le
    linarith
  have hint_S_diff : ∫ x in S, |divergenceCLM ψ x| ≤
      (∫ x in S, |divX x|) + ‖traceCLM ℝ E‖ * τ * volume.real E₀ := by
    have hS_fin : volume S < ∞ := lt_of_le_of_lt (measure_mono hS_sub) hE₀_fin
    have hi1 : IntegrableOn (fun x ↦ |divergenceCLM ψ x|) S :=
      ((divergenceCLM ψ).continuous.abs.integrable_of_hasCompactSupport
        (divergenceCLM ψ).hasCompactSupport.abs).integrableOn
    have hi2 : IntegrableOn (fun x ↦ |divX x|) S := hdivX_int.abs.integrableOn
    have hsub_le : ∫ x in S, (|divergenceCLM ψ x| - |divX x|) ≤
        (‖traceCLM ℝ E‖ * τ) * volume.real S := by
      calc ∫ x in S, (|divergenceCLM ψ x| - |divX x|)
          ≤ ‖∫ x in S, (|divergenceCLM ψ x| - |divX x|)‖ := Real.le_norm_self _
        _ ≤ (‖traceCLM ℝ E‖ * τ) * volume.real S :=
            norm_setIntegral_le_of_norm_le_const hS_fin fun x _ ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_abs_sub_abs_le_abs_sub _ _).trans (htr_diff x)
    rw [integral_sub hi1 hi2] at hsub_le
    have hvol_mono : (‖traceCLM ℝ E‖ * τ) * volume.real S ≤
        (‖traceCLM ℝ E‖ * τ) * volume.real E₀ :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hE₀_fin.ne (measure_mono hS_sub))
        (by positivity)
    linarith
  have hψ_bound : -∫ x in S, fderiv ℝ u x (ψ x) ≤
      ε * ((∫ x, divergenceCLM ψ x * E₀.indicator 1 x) + ∫ x in S, |divergenceCLM ψ x|) := by
    rw [← hibp_ψ, mul_add]
    linarith [(abs_le.mp hrem_ψ).1]
  have htot : ∫ x in S, ‖fderiv ℝ u x‖ ≤
      ε * ((∫ x, divX x * E₀.indicator 1 x) + ∫ x in S, |divX x|) + τ * C := by
    have hmul1 := mul_le_mul_of_nonneg_left (add_le_add hint_E₀_diff hint_S_diff) hε0.le
    have hτC_exp : τ * C = τ * (∫ x in S, ‖fderiv ℝ u x‖) +
        2 * ε * (‖traceCLM ℝ E‖ * τ * volume.real E₀) + τ := by dsimp [C]; ring
    linarith
  have hτC : τ * C = δ := div_mul_cancel₀ δ hC_pos.ne'
  linarith

private lemma integral_divergence_le_integral_trace_calibrating {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) {η : ℝ} (hη : 0 < η) {X : E → E}
    (hX_c1 : ContDiff ℝ 1 X) (hX_supp : HasCompactSupport X)
    (hX_band : ∀ x, |u x| ≤ η → fderiv ℝ u x (X x) = -‖fderiv ℝ u x‖)
    (φ : 𝓓((⊤ : Opens E), E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ x, divergenceCLM φ x * {x | 0 < u x}.indicator 1 x ≤
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) * {x | 0 < u x}.indicator 1 x := by
  set E₀ := {x : E | 0 < u x}
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hE₀_sub : E₀ ⊆ {x : E | -1 ≤ u x} := fun x hx ↦ by
    change 0 < u x at hx; change -1 ≤ u x; linarith
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
  obtain ⟨_, _, hdivX_int⟩ := continuous_and_hasCompactSupport_trace_fderiv hX_c1 hX_supp
  have hdivφ_int : Integrable (divergenceCLM φ) :=
    (divergenceCLM φ).continuous.integrable_of_hasCompactSupport (divergenceCLM φ).hasCompactSupport
  have hbound_ε : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ x, divergenceCLM φ x * E₀.indicator 1 x ≤
        (∫ x, divX x * E₀.indicator 1 x) + (∫ x in u ⁻¹' Ioo 0 ε, |divX x|) +
          ∫ x in u ⁻¹' Ioo 0 ε, |divergenceCLM φ x| := by
    filter_upwards [Ioc_mem_nhdsGT hη] with ε ⟨hε0, hεη⟩
    obtain ⟨hibp_φ, hrem_φ⟩ := clamp_shell_ibp hu1 hε0 φ
    have hS_meas : MeasurableSet (u ⁻¹' Ioo 0 ε) := hu.continuous.measurable measurableSet_Ioo
    have hdu_int : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖) (u ⁻¹' Ioo 0 ε) :=
      (hu1.continuous_fderiv one_ne_zero).norm.continuousOn.integrableOn_compact hK
        |>.mono_set (fun _ hx ↦ hE₀_sub hx.1)
    have hφ_le_norm : -∫ x in u ⁻¹' Ioo 0 ε, fderiv ℝ u x (φ x) ≤
        ∫ x in u ⁻¹' Ioo 0 ε, ‖fderiv ℝ u x‖ := by
      rw [← integral_neg]
      refine setIntegral_mono_on
        (((hu1.continuous_fderiv one_ne_zero).clm_apply φ.continuous).neg.continuousOn
          |>.integrableOn_compact hK |>.mono_set (fun _ hx ↦ hE₀_sub hx.1))
        hdu_int hS_meas fun x _ ↦ ?_
      calc -fderiv ℝ u x (φ x) ≤ |fderiv ℝ u x (φ x)| := neg_le_abs _
        _ = ‖fderiv ℝ u x (φ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u x‖ * ‖φ x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ u x‖ * 1 := mul_le_mul_of_nonneg_left (hφ x) (norm_nonneg _)
        _ = ‖fderiv ℝ u x‖ := mul_one _
    have h1' : ε * (∫ x, divergenceCLM φ x * E₀.indicator 1 x) ≤
        (∫ x in u ⁻¹' Ioo 0 ε, ‖fderiv ℝ u x‖) + ε * ∫ x in u ⁻¹' Ioo 0 ε, |divergenceCLM φ x| := by
      have := (abs_le.mp hrem_φ).2
      rw [hibp_φ] at this
      linarith
    have h2' := setIntegral_norm_fderiv_le_trace_calibrating hu hK hε0 hεη hX_c1 hX_supp hX_band
    have h3 : ε * (∫ x, divergenceCLM φ x * E₀.indicator 1 x) ≤
        ε * ((∫ x, divX x * E₀.indicator 1 x) + (∫ x in u ⁻¹' Ioo 0 ε, |divX x|) +
          ∫ x in u ⁻¹' Ioo 0 ε, |divergenceCLM φ x|) := by linarith
    exact le_of_mul_le_mul_left h3 hε0
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (∫ x, divX x * E₀.indicator 1 x) +
      (∫ x in u ⁻¹' Ioo 0 ε, |divX x|) + ∫ x in u ⁻¹' Ioo 0 ε, |divergenceCLM φ x|)
      (𝓝[>] 0) (𝓝 (∫ x, divX x * E₀.indicator 1 x)) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_shell_setIntegral_zero hu.continuous hdivX_int.abs)).add
      (tendsto_shell_setIntegral_zero hu.continuous hdivφ_int.abs)
  exact ge_of_tendsto hlim_rhs hbound_ε

private lemma hasLocallyFinitePerimeterOn_and_ae_outerNormal_of_contDiff_two {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hK : IsCompact {x : E | -1 ≤ u x})
    (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    ∃ (η : ℝ) (X : E → E), 0 < η ∧ ContDiff ℝ 1 X ∧ HasCompactSupport X ∧
      (∀ x, ‖X x‖ ≤ 1) ∧
      (∀ x, |u x| ≤ η → X x = -‖∇ u x‖⁻¹ • ∇ u x) ∧
      HasLocallyFinitePerimeterOn volume ⊤ {x : E | 0 < u x} ∧
      perimeter volume ⊤ {x : E | 0 < u x} ≠ ∞ ∧
      (perimeter volume ⊤ {x : E | 0 < u x}).toReal =
        ∫ x, LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) * {x | 0 < u x}.indicator 1 x ∧
      ∀ᵐ y : (⊤ : Opens E) ∂variationMeasure volume ⊤ ({x : E | 0 < u x}.indicator 1),
        outerNormal volume ⊤ {x : E | 0 < u x} y = X y := by
  set E₀ := {x : E | 0 < u x}
  obtain ⟨η, X, hη, hX_c1, hX_supp, hX_norm, hX_band⟩ := exists_c1_calibrating_field hu hK hreg
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
  set I := ∫ x, divX x * E₀.indicator 1 x
  have hle_I (φ : 𝓓((⊤ : Opens E), E)) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
      ∫ x, divergenceCLM φ x * E₀.indicator 1 x ≤ I :=
    integral_divergence_le_integral_trace_calibrating hu hK hη hX_c1 hX_supp
      (fun x hx ↦ (hX_band x hx).2) φ hφ
  have hI_nonneg : 0 ≤ I := by simpa using hle_I 0 (fun _ ↦ by simp)
  have hper_le : perimeter volume ⊤ E₀ ≤ ENNReal.ofReal I := by
    rw [perimeter_def, totalVariationOn_le_iff]
    exact fun φ hφ ↦ ENNReal.ofReal_le_ofReal (hle_I φ hφ)
  have hper_fin : perimeter volume ⊤ E₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hper_le
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ E₀ :=
    HasLocallyFinitePerimeterOn.of_perimeter_ne_top
      (isOpen_lt continuous_const hu.continuous).measurableSet.nullMeasurableSet hper_fin
  set lam := variationMeasure volume (⊤ : Opens E) (E₀.indicator (1 : E → ℝ))
  have hlam_univ : lam univ = perimeter volume ⊤ E₀ := by
    rw [perimeter_def]
    exact variationMeasure_univ hlfp.locallyIntegrableOn
      (fun _ ↦ hlfp.exists_opens_totalVariationOn_ne_top)
  have : IsFiniteMeasure lam := ⟨by rw [hlam_univ]; exact hper_fin.lt_top⟩
  have hGG : I = ∫ y : (⊤ : Opens E), ⟪X y, outerNormal volume ⊤ E₀ y⟫ ∂lam :=
    integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hlfp.locallyIntegrableOn
      (fun _ ↦ hlfp.exists_opens_totalVariationOn_ne_top) hX_c1 hX_supp (subset_univ _)
  have hae_norm : ∀ᵐ y : (⊤ : Opens E) ∂lam, ‖outerNormal volume ⊤ E₀ y‖ = 1 :=
    ae_mem_reducedBoundary.mono fun _ hy ↦ norm_outerNormal hy
  have hae_le_one : ∀ᵐ y : (⊤ : Opens E) ∂lam, ⟪X y, outerNormal volume ⊤ E₀ y⟫ ≤ 1 :=
    hae_norm.mono fun y hy ↦ (real_inner_le_norm _ _).trans (by rw [hy, mul_one]; exact hX_norm y)
  have hint_inner : Integrable (fun y : (⊤ : Opens E) ↦ ⟪X y, outerNormal volume ⊤ E₀ y⟫) lam := by
    have hpolar := integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := E₀.indicator 1)
      hX_c1.continuous hX_supp (subset_univ _)
    refine hpolar.neg.congr (ae_outerNormal_eq.mono fun y hy ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [hy, inner_neg_right]
  have hI_le_per : I ≤ (perimeter volume ⊤ E₀).toReal := by
    calc I = ∫ y : (⊤ : Opens E), ⟪X y, outerNormal volume ⊤ E₀ y⟫ ∂lam := hGG
      _ ≤ ∫ _ : (⊤ : Opens E), (1 : ℝ) ∂lam :=
          integral_mono_ae hint_inner (integrable_const 1) hae_le_one
      _ = lam.real univ := by simp
      _ = (perimeter volume ⊤ E₀).toReal := by rw [measureReal_def, hlam_univ]
  have hper_eq_I : (perimeter volume ⊤ E₀).toReal = I := by
    refine le_antisymm ?_ hI_le_per
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hper_le
    rwa [ENNReal.toReal_ofReal hI_nonneg] at this
  have hdiff_zero : ∫ y : (⊤ : Opens E), (1 - ⟪X y, outerNormal volume ⊤ E₀ y⟫) ∂lam = 0 := by
    rw [integral_sub (integrable_const 1) hint_inner, ← hGG, ← hper_eq_I]
    simp [measureReal_def, hlam_univ]
  have hae_inner_eq : ∀ᵐ y : (⊤ : Opens E) ∂lam, ⟪X y, outerNormal volume ⊤ E₀ y⟫ = 1 := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (hae_le_one.mono fun _ h ↦ sub_nonneg.mpr h) ((integrable_const 1).sub hint_inner)).mp
      hdiff_zero
    exact hae0.mono fun y h ↦ by dsimp only [Pi.zero_apply] at h; linarith
  have hae_eq_X : ∀ᵐ y : (⊤ : Opens E) ∂lam, outerNormal volume ⊤ E₀ y = X y := by
    filter_upwards [hae_norm, hae_inner_eq] with y hny hin
    have hsq : ‖outerNormal volume ⊤ E₀ y - X y‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hny, real_inner_comm, hin]
      have hnx : ‖X y‖ ^ 2 ≤ 1 := by nlinarith [hX_norm y, norm_nonneg (X y)]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (outerNormal volume ⊤ E₀ y - X y)]) (norm_nonneg _)))
  exact ⟨η, X, hη, hX_c1, hX_supp, hX_norm, fun x hx ↦ (hX_band x hx).1, hlfp, hper_fin,
    hper_eq_I, hae_eq_X⟩

/-- For any `C²` function `u : E → ℝ` with `{x | -1 ≤ u x}` compact and `fderiv ℝ u x ≠ 0` on
`{u = 0}`, the strict superlevel set `{x | 0 < u x}` is a bounded `C²` domain. -/
theorem isC2BoundedDomain_setOf_pos {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    IsC2BoundedDomain {x : E | 0 < u x} := by
  obtain ⟨_, _, _, _, _, _, _, hlfp, _, _, _⟩ :=
    hasLocallyFinitePerimeterOn_and_ae_outerNormal_of_contDiff_two hu hK hreg
  have hfr := hu.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg
  refine ⟨isOpen_lt continuous_const hu.continuous,
    hK.isBounded.subset (fun x hx ↦ by change 0 < u x at hx; change -1 ≤ u x; linarith),
    hlfp, fun x₀ hx₀ ↦ ?_⟩
  rw [hfr] at hx₀
  refine ⟨⊤, -u, trivial, hu.neg, ?_, ?_, ?_⟩
  · simp [fderiv_neg, hreg x₀ hx₀]
  · ext x; simp
  · ext x; rw [hfr]; simp

/-- For any `C²` function `u : E → ℝ` with `{x | -1 ≤ u x}` compact and `fderiv ℝ u x ≠ 0` on
`{u = 0}`, the strict superlevel set `{x | 0 < u x}` is an `ω`-perimeter quasiminimizer on `⊤`
for some `ω ≥ 0`. -/
theorem exists_isPerimeterQuasiminimizerOn_setOf_pos {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) :
    ∃ ω : ℝ, IsPerimeterQuasiminimizerOn ω ⊤ {x : E | 0 < u x} := by
  set E₀ := {x : E | 0 < u x}
  obtain ⟨_, X, _, hX_c1, hX_supp, hX_norm, _, hlfp, hPs_fin, hPs_eq, _⟩ :=
    hasLocallyFinitePerimeterOn_and_ae_outerNormal_of_contDiff_two hu hK hreg
  let divX : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
  obtain ⟨hdivX_cont, hdivX_supp, _⟩ := continuous_and_hasCompactSupport_trace_fderiv hX_c1 hX_supp
  obtain ⟨M₀, hM₀⟩ := hdivX_supp.exists_bound_of_continuous hdivX_cont
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hdivX_le (z : E) : |divX z| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ z).trans (le_max_left _ _)
  refine ⟨M * (volume (ball (0 : E) 1)).toReal,
    isPerimeterQuasiminimizerOn_of_perimeter_ball_toReal_le hlfp hM_nn ?_⟩
  intro x _ ρ _ _ t ht hcl
  set B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let W : Opens E := ⟨(closure (E₀ ∆ t))ᶜ, isClosed_closure.isOpen_compl⟩
  have hst_W : E₀.indicator (1 : E → ℝ) =ᵐ[volume.restrict W] t.indicator (1 : E → ℝ) := by
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    have hnot : z ∉ E₀ ∆ t := fun hm ↦ hz (subset_closure hm)
    by_cases h1 : z ∈ E₀ <;> by_cases h2 : z ∈ t
    · simp [h1, h2]
    · exact absurd (Or.inl ⟨h1, h2⟩) hnot
    · exact absurd (Or.inr ⟨h2, h1⟩) hnot
    · simp [h1, h2]
  have hPB_t_fin : perimeter volume B t ≠ ∞ := by
    obtain ⟨Wt, hKWt, hWt⟩ :=
      ht.exists_opens_totalVariationOn_ne_top (isCompact_closedBall x ρ) (subset_univ _)
    rw [perimeter_def]
    exact ne_top_of_le_ne_top hWt (totalVariationOn_mono (ball_subset_closedBall.trans hKWt))
  have hPW_t_fin : perimeter volume W t ≠ ∞ := by
    rw [perimeter_def, ← totalVariationOn_congr_ae hst_W, ← perimeter_def]
    exact ne_top_of_le_ne_top hPs_fin (perimeter_mono le_top)
  have hBW_top : B ⊔ W = ⊤ := by
    ext z; simp only [Opens.coe_sup, Opens.coe_top, mem_union, mem_univ, iff_true]
    exact (em (z ∈ closure (E₀ ∆ t))).imp (fun h ↦ hcl h) id
  have hPt_fin : perimeter volume ⊤ t ≠ ∞ := by
    rw [← hBW_top, perimeter_def]
    rw [perimeter_def] at hPB_t_fin hPW_t_fin
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hPB_t_fin, hPW_t_fin⟩)
      (totalVariationOn_sup_le (ht.locallyIntegrableOn.mono_set le_top))
  set lam_s := variationMeasure volume (⊤ : Opens E) (E₀.indicator (1 : E → ℝ))
  set lam_t := variationMeasure volume (⊤ : Opens E) (t.indicator (1 : E → ℝ))
  have hlam_t_univ : lam_t univ = perimeter volume ⊤ t := by
    rw [perimeter_def]
    exact variationMeasure_univ ht.locallyIntegrableOn
      (fun _ ↦ ht.exists_opens_totalVariationOn_ne_top)
  have : IsFiniteMeasure lam_t := ⟨by rw [hlam_t_univ]; exact hPt_fin.lt_top⟩
  have hGG_t : ∫ z, divX z * t.indicator 1 z =
      ∫ y : (⊤ : Opens E), ⟪X y, outerNormal volume ⊤ t y⟫ ∂lam_t :=
    integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal ht.locallyIntegrableOn
      (fun _ ↦ ht.exists_opens_totalVariationOn_ne_top) hX_c1 hX_supp (subset_univ _)
  have hint_t : Integrable (fun y : (⊤ : Opens E) ↦ ⟪X y, outerNormal volume ⊤ t y⟫) lam_t := by
    have hpolar := integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := t.indicator 1)
      hX_c1.continuous hX_supp (subset_univ _)
    refine hpolar.neg.congr (ae_outerNormal_eq.mono fun y hy ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [hy, inner_neg_right]
  have hIt_le : ∫ z, divX z * t.indicator 1 z ≤ (perimeter volume ⊤ t).toReal := by
    calc ∫ z, divX z * t.indicator 1 z
        = ∫ y : (⊤ : Opens E), ⟪X y, outerNormal volume ⊤ t y⟫ ∂lam_t := hGG_t
      _ ≤ ∫ _ : (⊤ : Opens E), (1 : ℝ) ∂lam_t :=
          integral_mono_ae hint_t (integrable_const 1)
            (ae_mem_reducedBoundary.mono fun y hy ↦
              (real_inner_le_norm _ _).trans
                (by rw [norm_outerNormal hy, mul_one]; exact hX_norm y))
      _ = (perimeter volume ⊤ t).toReal := by simp [measureReal_def, hlam_t_univ]
  have hdiff_glob : (perimeter volume ⊤ E₀).toReal - (perimeter volume ⊤ t).toReal ≤
      M * (volume (E₀ ∆ t)).toReal := by
    have hdivX_int : Integrable divX := hdivX_cont.integrable_of_hasCompactSupport hdivX_supp
    have hi_s : Integrable (fun z ↦ divX z * E₀.indicator 1 z) :=
      hdivX_int.mul_bdd (c := 1) (measurable_const.indicator
        (measurableSet_lt measurable_const hu.continuous.measurable)).aestronglyMeasurable
        (.of_forall fun z ↦ by by_cases hz : z ∈ E₀ <;> simp [hz])
    have ht_meas : NullMeasurableSet t volume := by simpa using ht.nullMeasurableSet_inter
    have hi_t : Integrable (fun z ↦ divX z * t.indicator 1 z) :=
      hdivX_int.mul_bdd (c := 1) (measurable_const.aestronglyMeasurable.indicator₀ ht_meas)
        (.of_forall fun z ↦ by by_cases hz : z ∈ t <;> simp [hz])
    have hsymm_fin : volume (E₀ ∆ t) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (subset_closure.trans hcl))
    have hsymm_meas : NullMeasurableSet (E₀ ∆ t) volume :=
      (isOpen_lt continuous_const hu.continuous).measurableSet.nullMeasurableSet.symmDiff ht_meas
    have hdiff_int : ∫ z, (divX z * E₀.indicator 1 z - divX z * t.indicator 1 z) ≤
        M * (volume (E₀ ∆ t)).toReal := by
      have heq_ind : (fun z ↦ divX z * E₀.indicator 1 z - divX z * t.indicator 1 z) =
          (E₀ ∆ t).indicator (fun z ↦ divX z * (E₀.indicator 1 z - t.indicator 1 z)) := by
        ext z; by_cases h1 : z ∈ E₀ <;> by_cases h2 : z ∈ t <;> simp [mem_symmDiff, h1, h2]
      rw [heq_ind, integral_indicator₀ hsymm_meas]
      calc ∫ z in E₀ ∆ t, divX z * (E₀.indicator 1 z - t.indicator 1 z)
          ≤ ‖∫ z in E₀ ∆ t, divX z * (E₀.indicator 1 z - t.indicator 1 z)‖ := Real.le_norm_self _
        _ ≤ M * volume.real (E₀ ∆ t) :=
            norm_setIntegral_le_of_norm_le_const hsymm_fin.lt_top fun z _ ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              have h1' : |E₀.indicator (1 : E → ℝ) z - t.indicator 1 z| ≤ 1 := by
                by_cases a : z ∈ E₀ <;> by_cases b : z ∈ t <;> simp [a, b]
              exact (mul_le_mul (hdivX_le z) h1' (abs_nonneg _) hM_nn).trans_eq (mul_one M)
        _ = M * (volume (E₀ ∆ t)).toReal := by rw [measureReal_def]
    rw [integral_sub hi_s hi_t] at hdiff_int
    linarith [hPs_eq]
  have hsplit (q : Set E) (hq : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) q)
      (hPq : perimeter volume ⊤ q ≠ ∞) :
      (perimeter volume ⊤ q).toReal = (perimeter volume B q).toReal +
        (variationMeasure volume (⊤ : Opens E) (q.indicator 1)
          (Subtype.val ⁻¹' (ball x ρ)ᶜ)).toReal := by
    have hBq : variationMeasure volume (⊤ : Opens E) (q.indicator 1)
        (Subtype.val ⁻¹' (B : Set E)) = perimeter volume B q := by
      rw [perimeter_def]
      exact variationMeasure_preimage_coe hq.locallyIntegrableOn
        (fun _ ↦ hq.exists_opens_totalVariationOn_ne_top) (le_top : B ≤ ⊤)
    have hsum : perimeter volume ⊤ q = perimeter volume B q +
        variationMeasure volume (⊤ : Opens E) (q.indicator 1) (Subtype.val ⁻¹' (ball x ρ)ᶜ) := by
      rw [perimeter_def, ← variationMeasure_univ hq.locallyIntegrableOn
        (fun _ ↦ hq.exists_opens_totalVariationOn_ne_top),
        ← measure_add_measure_compl (s := Subtype.val ⁻¹' (B : Set E))
          (isOpen_ball.measurableSet.preimage measurable_subtype_coe), hBq]
      rfl
    have hf1 : perimeter volume B q ≠ ∞ := ne_top_of_le_ne_top hPq (hsum ▸ le_self_add)
    have hf2 : variationMeasure volume (⊤ : Opens E) (q.indicator 1)
        (Subtype.val ⁻¹' (ball x ρ)ᶜ) ≠ ∞ := ne_top_of_le_ne_top hPq (hsum ▸ le_add_self)
    rw [hsum, ENNReal.toReal_add hf1 hf2]
  have hext_eq : lam_s (Subtype.val ⁻¹' (ball x ρ)ᶜ) = lam_t (Subtype.val ⁻¹' (ball x ρ)ᶜ) := by
    have hmap : lam_s.restrict (Subtype.val ⁻¹' (W : Set E)) =
        lam_t.restrict (Subtype.val ⁻¹' (W : Set E)) := by
      rw [← map_inclusion_variationMeasure hlfp.locallyIntegrableOn
            (fun _ ↦ hlfp.exists_opens_totalVariationOn_ne_top) (le_top : W ≤ ⊤),
          ← map_inclusion_variationMeasure ht.locallyIntegrableOn
            (fun _ ↦ ht.exists_opens_totalVariationOn_ne_top) (le_top : W ≤ ⊤),
          variationMeasure_congr_ae hst_W]
    have hsub : (Subtype.val ⁻¹' (ball x ρ)ᶜ : Set (⊤ : Opens E)) ⊆
        Subtype.val ⁻¹' (W : Set E) := fun y hy hycl ↦ hy (hcl hycl)
    have hmeas : MeasurableSet (Subtype.val ⁻¹' (ball x ρ)ᶜ : Set (⊤ : Opens E)) :=
      isOpen_ball.isClosed_compl.measurableSet.preimage measurable_subtype_coe
    have hval := congrArg (fun ν : Measure (⊤ : Opens E) ↦ ν (Subtype.val ⁻¹' (ball x ρ)ᶜ)) hmap
    rw [Measure.restrict_apply hmeas, Measure.restrict_apply hmeas, inter_eq_left.mpr hsub] at hval
    exact hval
  have h1 := hsplit E₀ hlfp hPs_fin
  have h2 := hsplit t ht hPt_fin
  have hlam_eq :
      ((variationMeasure volume ⊤ (E₀.indicator 1)) (Subtype.val ⁻¹' (ball x ρ)ᶜ)).toReal =
        ((variationMeasure volume ⊤ (t.indicator 1)) (Subtype.val ⁻¹' (ball x ρ)ᶜ)).toReal :=
    congrArg ENNReal.toReal hext_eq
  linarith

/-- In dimension `2 ≤ finrank ℝ E`, for any `C²` function `u : E → ℝ` with `{x | -1 ≤ u x}` compact
and `fderiv ℝ u x ≠ 0` on `{u = 0}`, every boundary point `x ∈ frontier {y | 0 < u y}` belongs to
`reducedBoundary volume ⊤ {y | 0 < u y}` and has measure-theoretic outer normal
`-‖∇ u x‖⁻¹ • ∇ u x`. -/
theorem outerNormal_setOf_pos (h2 : 2 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hK : IsCompact {x : E | -1 ≤ u x}) (hreg : ∀ x, u x = 0 → fderiv ℝ u x ≠ 0) {x : E}
    (hx : x ∈ frontier {y : E | 0 < u y}) :
    x ∈ reducedBoundary volume ⊤ {y : E | 0 < u y} ∧
      outerNormal volume ⊤ {y : E | 0 < u y} x = -‖∇ u x‖⁻¹ • ∇ u x := by
  set E₀ := {y : E | 0 < u y}
  have hx0 : u x = 0 := by
    rwa [hu.continuous.frontier_setOf_lt_eq_of_fderiv_ne_zero hreg] at hx
  obtain ⟨η, X, hη, hX_c1, _, hX_norm, hX_band, hlfp, hPs_fin, _, hae_X⟩ :=
    hasLocallyFinitePerimeterOn_and_ae_outerNormal_of_contDiff_two hu hK hreg
  set lam := variationMeasure volume (⊤ : Opens E) (E₀.indicator (1 : E → ℝ))
  have hlam_univ : lam univ = perimeter volume ⊤ E₀ := by
    rw [perimeter_def]
    exact variationMeasure_univ hlfp.locallyIntegrableOn
      (fun _ ↦ hlfp.exists_opens_totalVariationOn_ne_top)
  have hpolar_ae : polarDensity volume (⊤ : Opens E) (E₀.indicator 1) =ᵐ[lam]
      fun y : (⊤ : Opens E) ↦ -X y := by
    filter_upwards [ae_outerNormal_eq, hae_X] with y h1 h2
    rw [← neg_eq_iff_eq_neg, ← h1, h2]
  have hlam_pos {r : ℝ} (hr : 0 < r) : lam (Subtype.val ⁻¹' closedBall x r) ≠ 0 := by
    obtain ⟨v₁, _, hb₁⟩ := eventually_ball_subset_setOf_pos_of_fderiv_ne_zero
      (hu.differentiable (by norm_num) x) hx0 (hreg x hx0)
    obtain ⟨v₂, _, hb₂⟩ := eventually_ball_subset_setOf_pos_of_fderiv_ne_zero
      (hu.neg.differentiable (by norm_num) x) (by simp [hx0])
      (by simpa [fderiv_neg] using hreg x hx0)
    obtain ⟨ρ, ⟨hρ0, hρr⟩, hsub₁, hsub₂⟩ :=
      ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos hr))).and (hb₁.and hb₂)).exists
    have h1_pos : 0 < volume (E₀ ∩ ball x (r / 2)) :=
      lt_of_lt_of_le (measure_ball_pos volume _ (by positivity))
        (measure_mono (hsub₁.trans (inter_subset_inter_right _ (ball_subset_ball hρr.le))))
    have h2_pos : 0 < volume (ball x (r / 2) \ E₀) := by
      refine lt_of_lt_of_le
        (measure_ball_pos volume (x + (ρ / 2) • v₂) (r := ρ / 4) (by positivity))
        (measure_mono fun y hy ↦ ?_)
      obtain ⟨hy_neg, hy_ball⟩ := hsub₂ hy
      exact ⟨ball_subset_ball hρr.le hy_ball, fun hyE ↦ by
        change 0 < -u y at hy_neg; change 0 < u y at hyE; linarith⟩
    have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := volume)
      (Ω := ⟨ball x (r / 2), isOpen_ball⟩) h2 (s := E₀) (c := x) (r := r / 2)
      ((isOpen_lt continuous_const hu.continuous).measurableSet.nullMeasurableSet.mono
        Measure.restrict_le_self) subset_rfl
    have hmin_pos : 0 < min (volume (E₀ ∩ ball x (r / 2))) (volume (ball x (r / 2) \ E₀)) ^
        (1 - (finrank ℝ E : ℝ)⁻¹) :=
      ENNReal.rpow_pos (lt_min h1_pos h2_pos)
        (ne_top_of_le_ne_top measure_ball_lt_top.ne
          ((min_le_left _ _).trans (measure_mono inter_subset_right)))
    have hper_ne : perimeter volume ⟨ball x (r / 2), isOpen_ball⟩ E₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hiso
      exact not_lt.mpr hiso hmin_pos
    have hlam_ball : lam (Subtype.val ⁻¹' ball x (r / 2)) =
        perimeter volume ⟨ball x (r / 2), isOpen_ball⟩ E₀ := by
      rw [perimeter_def]
      exact variationMeasure_preimage_coe (U := ⟨ball x (r / 2), isOpen_ball⟩)
        hlfp.locallyIntegrableOn
        (fun _ ↦ hlfp.exists_opens_totalVariationOn_ne_top) le_top
    intro h0
    exact hper_ne (hlam_ball ▸ measure_mono_null
      (preimage_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (half_le_self hr.le)))) h0)
  have htend : Tendsto (fun r : ℝ ↦ ⨍ y in Subtype.val ⁻¹' closedBall x r,
      polarDensity volume (⊤ : Opens E) (E₀.indicator 1) y ∂lam) (𝓝[>] 0) (𝓝 (-X x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδX⟩ := Metric.continuousAt_iff.mp hX_c1.continuous.neg.continuousAt (ε / 2)
      (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
    set S : Set (⊤ : Opens E) := Subtype.val ⁻¹' closedBall x r
    have hS_pos : lam S ≠ 0 := hlam_pos hr0
    have hS_fin : lam S ≠ ∞ :=
      ne_top_of_le_ne_top (hlam_univ ▸ hPs_fin) (measure_mono (subset_univ _))
    have hSr_pos : 0 < lam.real S := ENNReal.toReal_pos hS_pos hS_fin
    have havg_eq : (⨍ y in S, polarDensity volume (⊤ : Opens E) (E₀.indicator 1) y ∂lam) =
        ⨍ y in S, (-X y) ∂lam := average_congr (ae_restrict_of_ae hpolar_ae)
    have hint_negX : IntegrableOn (fun y : (⊤ : Opens E) ↦ -X y) S lam :=
      Measure.integrableOn_of_bounded hS_fin
        (hX_c1.continuous.neg.comp continuous_subtype_val).aestronglyMeasurable (M := 1)
        (.of_forall fun y ↦ by rw [norm_neg]; exact hX_norm y)
    have hint_const : IntegrableOn (fun _ : (⊤ : Opens E) ↦ -X x) S lam := integrableOn_const hS_fin
    rw [havg_eq, dist_eq_norm, setAverage_eq,
      show -X x = (lam.real S)⁻¹ • ∫ _ in S, (-X x) ∂lam by
        rw [setIntegral_const, inv_smul_smul₀ hSr_pos.ne'],
      ← smul_sub, ← integral_sub hint_negX hint_const, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hSr_pos)]
    calc (lam.real S)⁻¹ * ‖∫ y in S, (-X y - (-X x)) ∂lam‖
        ≤ (lam.real S)⁻¹ * ((ε / 2) * lam.real S) := by
          gcongr
          exact norm_setIntegral_le_of_norm_le_const hS_fin.lt_top fun y hy ↦ by
            have hy_lt : dist (y : E) x < δ :=
              lt_of_le_of_lt (by simpa [S, mem_closedBall] using hy) hrδ
            exact (dist_eq_norm (-X y) (-X x) ▸ hδX hy_lt).le
      _ = ε / 2 := by field_simp [hSr_pos.ne']
      _ < ε := half_lt_self hε
  have hXx_eq : X x = -‖∇ u x‖⁻¹ • ∇ u x := hX_band x (by simp [hx0, hη.le])
  have hgx_ne : ∇ u x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_gradient_eq_norm_fderiv, norm_ne_zero_iff]
    exact hreg x hx0
  have hnorm_Xx : ‖-X x‖ = 1 := by
    rw [norm_neg, hXx_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx_ne)]
  exact ⟨mem_reducedBoundary.mpr ⟨trivial, -X x, hnorm_Xx, htend⟩,
    by rw [outerNormal_eq_of_tendsto htend, neg_neg, hXx_eq]⟩

end RegularSuperlevel

end TauCeti

end
