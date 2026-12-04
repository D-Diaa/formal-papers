/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Removable Singularity Across the Symmetry Axis for Axisymmetric Harmonic Functions

Cylindrical Lebesgue integration on `Vec3` (`EuclideanSpace ℝ (Fin 3)`), smooth logarithmic radial
cutoff functions `meridionalLogCutoff` supported away from the symmetry axis `{ρ = 0}`, and the
axisymmetric removable singularity theorem (`thm:axharm-removable`, corresponding to Theorem 6.4 of
Harvey–Polking): any $C^2$ axisymmetric harmonic function $U$ on `meridionalHalfPlane` satisfying
$U(\rho, z) = o(|\log \rho|)$ locally uniformly in $z$ as $\rho \to 0^+$ extends across the axis
to a globally harmonic function $w$ on `Vec3`.

## Main declarations

* `TauCeti.PDE.lintegral_axisymmetricScalarField`: cylindrical-coordinate Lebesgue integration for
  nonnegative axisymmetric scalar fields on `Vec3`.
* `TauCeti.PDE.volume_cylRadius_eq_zero`: the symmetry axis `{x : Vec3 | cylRadius x = 0}` has
  Lebesgue measure zero.
* `TauCeti.PDE.meridionalLogCutoff`: smooth logarithmic radial cutoff equal to `0` for `ρ ≤ ε` and
  `1` for `√ε ≤ ρ`.
* `TauCeti.PDE.exists_harmonicOnNhd_of_isAxisymmetricHarmonicOn_o_log`: removable singularity
  across the symmetry axis for $o(|\log \rho|)$ axisymmetric harmonic functions.
* `TauCeti.PDE.exists_not_harmonicOnNhd_axisymmetricLogPot`: sharp negative witness showing that
  `axisymmetricLogPot` (which is $O(|\log \rho|)$ rather than $o(|\log \rho|)$) admits no global
  harmonic extension.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory Metric Set Filter
  Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace

section CylindricalMeasure

private def vec3CylFun (x : Vec3) : ℝ × (ℝ × ℝ) := (x 2, (x 0, x 1))

private lemma continuous_cylRadius : Continuous cylRadius := by
  rw [funext cylRadius_def]; fun_prop

/-- **Cylindrical integration on `Vec3`**: for any measurable nonnegative axisymmetric integrand
`F : ℝ × ℝ → ℝ≥0∞`, its Lebesgue integral over `Vec3` equals
`2π * ∫⁻ z, ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (ρ, z)`. -/
theorem lintegral_axisymmetricScalarField {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x : Vec3, F (cylCoords x) ∂volume =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (ρ, z) ∂volume ∂volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have hmp : MeasurePreserving vec3CylFun (volume : Measure Vec3)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) := by
    have hcomp_fun : vec3CylFun =
        (Prod.map id MeasurableEquiv.finTwoArrow ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2) ∘
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm := by
      ext x <;> rfl
    rw [hcomp_fun]
    simpa only [Measure.volume_eq_prod] using (h3.comp h2).comp h1
  let G : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ F (Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2), p.1)
  have hG : Measurable G := hF.comp (by fun_prop)
  have hcomp : (fun x : Vec3 ↦ F (cylCoords x)) = fun x ↦ G (vec3CylFun x) := by
    ext x
    simp only [G, vec3CylFun, cylCoords_apply, cylRadius_def]
  rw [hcomp, hmp.lintegral_comp hG, lintegral_prod _ hG.aemeasurable]
  have h_inner : ∀ z : ℝ,
      ∫⁻ xy : ℝ × ℝ, G (z, xy) ∂volume =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (ρ, z) ∂volume := fun z ↦ by
    rw [← lintegral_comp_polarCoord_symm (fun xy : ℝ × ℝ ↦ G (z, xy))]
    have hcongr : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 • G (z, polarCoord.symm q) =
          ENNReal.ofReal q.1 * F (q.1, z) := fun ⟨ρ, θ⟩ ⟨hρ, _⟩ ↦ by
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
      simp only [G, polarCoord_symm_apply, smul_eq_mul, hsq, Real.sqrt_sq hρ.le]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * F (q.1, z) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hF.comp (measurable_fst.prodMk measurable_const))
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm _ (ENNReal.ofReal (2 * Real.pi))]
    exact lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp measurable_id).mul
      (hF.comp (measurable_id.prodMk measurable_const)))
  have hm_z : Measurable fun z : ℝ ↦
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * F (ρ, z) ∂volume := by
    have hm_pair : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * F (p.2, p.1) :=
      (ENNReal.measurable_ofReal.comp measurable_snd).mul
        (hF.comp (measurable_snd.prodMk measurable_fst))
    exact hm_pair.lintegral_prod_right'
  simp_rw [h_inner, lintegral_const_mul _ hm_z]

/-- The symmetry axis `{x : Vec3 | cylRadius x = 0}` has Lebesgue measure zero in `Vec3`. -/
theorem volume_cylRadius_eq_zero : volume {x : Vec3 | cylRadius x = 0} = 0 := by
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hmeas_axis : MeasurableSet {x : Vec3 | cylRadius x = 0} :=
    continuous_cylRadius.measurable (measurableSet_singleton 0)
  have hind : ({x : Vec3 | cylRadius x = 0}.indicator (1 : Vec3 → ℝ≥0∞)) =
      fun x ↦ ({p : ℝ × ℝ | p.1 = 0}.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (cylCoords x) := by
    ext x
    by_cases hx : cylRadius x = 0
    · rw [indicator_of_mem hx, indicator_of_mem (by simpa [cylCoords_apply] using hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa [cylCoords_apply] using hx)]
  rw [← lintegral_indicator_one hmeas_axis, hind]
  rw [lintegral_axisymmetricScalarField
    (F := {p : ℝ × ℝ | p.1 = 0}.indicator (1 : ℝ × ℝ → ℝ≥0∞))
    (measurable_const.indicator hmeas_set)]
  have hzero : ∀ z : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        ({p : ℝ × ℝ | p.1 = 0}.indicator (1 : ℝ × ℝ → ℝ≥0∞)) (ρ, z) ∂volume = 0 := fun z ↦ by
    refine setLIntegral_eq_zero measurableSet_Ioi fun ρ hρ ↦ ?_
    simp only [mem_Ioi] at hρ
    simp [hρ.ne']
  simp [hzero]

end CylindricalMeasure

section LogCutoff

/-- Smooth unit transition equal to `1` on `(-∞, 1 / 2]` and `0` on `[1, ∞)`. -/
def logTransitionUnit (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t)

lemma logTransitionUnit_def (t : ℝ) :
    logTransitionUnit t = Real.smoothTransition (2 - 2 * t) := rfl

lemma logTransitionUnit_mem_Icc (t : ℝ) : logTransitionUnit t ∈ Icc (0 : ℝ) 1 := by
  rw [logTransitionUnit_def]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma logTransitionUnit_eq_one_of_le {t : ℝ} (ht : t ≤ 1 / 2) : logTransitionUnit t = 1 := by
  rw [logTransitionUnit_def]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma logTransitionUnit_eq_zero_of_le {t : ℝ} (ht : 1 ≤ t) : logTransitionUnit t = 0 := by
  rw [logTransitionUnit_def]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma contDiff_logTransitionUnit {n : ℕ∞} : ContDiff ℝ n logTransitionUnit := by
  have h : logTransitionUnit = Real.smoothTransition ∘ fun t : ℝ ↦ 2 - 2 * t := rfl
  rw [h]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma exists_bounds_deriv_logTransitionUnit :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ t : ℝ, |deriv logTransitionUnit t| ≤ C₁) ∧
      (∀ t : ℝ, |deriv (deriv logTransitionUnit) t| ≤ C₂) := by
  have hd1 : ContDiff ℝ ∞ (deriv logTransitionUnit) :=
    (contDiff_infty_iff_deriv.mp (contDiff_logTransitionUnit (n := ⊤))).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv logTransitionUnit)) :=
    (contDiff_infty_iff_deriv.mp hd1).2
  have hsupp1 : HasCompactSupport (deriv logTransitionUnit) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have hev : logTransitionUnit =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
          logTransitionUnit_eq_one_of_le (le_trans (le_of_lt hs) (by norm_num))
      exact ht (by rw [hev.deriv_eq, deriv_const])
    · have hev : logTransitionUnit =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
          logTransitionUnit_eq_zero_of_le (le_trans (by norm_num) (le_of_lt hs))
      exact ht (by rw [hev.deriv_eq, deriv_const])
  have hsupp2 : HasCompactSupport (deriv (deriv logTransitionUnit)) :=
    hsupp1.deriv
  obtain ⟨C₁, hC₁⟩ := hd1.continuous.bounded_above_of_compact_support hsupp1
  obtain ⟨C₂, hC₂⟩ := hd2.continuous.bounded_above_of_compact_support hsupp2
  exact ⟨max C₁ 0, max C₂ 0, le_max_right _ _, le_max_right _ _,
    fun t ↦ (hC₁ t).trans (le_max_left _ _), fun t ↦ (hC₂ t).trans (le_max_left _ _)⟩

/-- Smooth logarithmic radial cutoff on `Vec3`: for `0 < ε < 1`, vanishes for `cylRadius x ≤ ε`,
equals `1` for `√ε ≤ cylRadius x`, and satisfies `0 ≤ χ ≤ 1`. -/
def meridionalLogCutoff (ε : ℝ) (x : Vec3) : ℝ :=
  if 0 < cylRadius x then logTransitionUnit (Real.log (cylRadius x) / Real.log ε) else 0

lemma meridionalLogCutoff_def (ε : ℝ) (x : Vec3) :
    meridionalLogCutoff ε x =
      if 0 < cylRadius x then logTransitionUnit (Real.log (cylRadius x) / Real.log ε) else 0 :=
  rfl

lemma meridionalLogCutoff_mem_Icc (ε : ℝ) (x : Vec3) :
    meridionalLogCutoff ε x ∈ Icc (0 : ℝ) 1 := by
  dsimp only [meridionalLogCutoff]
  split_ifs
  · exact logTransitionUnit_mem_Icc _
  · exact ⟨le_rfl, zero_le_one⟩

lemma meridionalLogCutoff_eq_zero_of_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {x : Vec3}
    (hx : cylRadius x ≤ ε) : meridionalLogCutoff ε x = 0 := by
  dsimp only [meridionalLogCutoff]
  split_ifs with hρ
  · refine logTransitionUnit_eq_zero_of_le ?_
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
    rw [le_div_iff_of_neg hlog_neg, one_mul]
    exact Real.log_le_log hρ hx
  · rfl

lemma meridionalLogCutoff_eq_one_of_sqrt_le {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {x : Vec3}
    (hx : Real.sqrt ε ≤ cylRadius x) : meridionalLogCutoff ε x = 1 := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  have hρ : 0 < cylRadius x := hsqrt_pos.trans_le hx
  simp only [meridionalLogCutoff, hρ, ↓reduceIte]
  refine logTransitionUnit_eq_one_of_le ?_
  have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
  rw [div_le_iff_of_neg hlog_neg]
  have hsq : Real.log (Real.sqrt ε) = (1 / 2 : ℝ) * Real.log ε := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hε.1]
  rw [← hsq]
  exact Real.log_le_log hsqrt_pos hx

private def logCutoff2D (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  logTransitionUnit (Real.log p.1 / Real.log ε)

private lemma contDiffAt_logCutoff2D (ε : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    ContDiffAt ℝ ∞ (logCutoff2D ε) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  exact ((contDiff_logTransitionUnit (n := ⊤)).contDiffAt).comp p
    (((Real.contDiffAt_log.mpr hp1.ne').comp p contDiffAt_fst).div_const (Real.log ε))

lemma contDiff_meridionalLogCutoff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ (meridionalLogCutoff ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (cylRadius x) ε with hx_lt | hx_ge
  · have hev : meridionalLogCutoff ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((continuous_cylRadius.tendsto x).eventually (Iio_mem_nhds hx_lt))
        fun y hy ↦ meridionalLogCutoff_eq_zero_of_le hε (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hρ : 0 < cylRadius x := hε.1.trans_le hx_ge
    have hev : meridionalLogCutoff ε =ᶠ[𝓝 x] axisymmetricScalarField (logCutoff2D ε) :=
      Filter.eventually_of_mem ((continuous_cylRadius.tendsto x).eventually (Ioi_mem_nhds hρ))
        fun y (hy : 0 < cylRadius y) ↦ by
          simp only [meridionalLogCutoff, hy, ↓reduceIte, axisymmetricScalarField_apply,
            logCutoff2D]
    have hcd : ContDiffAt ℝ ∞ (axisymmetricScalarField (logCutoff2D ε)) x :=
      (contDiffAt_logCutoff2D ε ((mem_meridionalHalfPlane_iff _).mpr hρ)).comp x
        (contDiffAt_cylCoords hρ.ne')
    exact hcd.congr_of_eventuallyEq hev

private lemma partials_logCutoff2D {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    partialZ (logCutoff2D ε) p = 0 ∧
      partialRho (logCutoff2D ε) p =
        deriv logTransitionUnit (Real.log p.1 / Real.log ε) / (p.1 * Real.log ε) ∧
      axisymmetricLaplacian (logCutoff2D ε) p =
        deriv (deriv logTransitionUnit) (Real.log p.1 / Real.log ε) /
          (p.1 ^ 2 * Real.log ε ^ 2) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne
  have hz_all : ∀ q ∈ meridionalHalfPlane, partialZ (logCutoff2D ε) q = 0 := fun q _ ↦ by
    rw [partialZ_def]
    exact deriv_const q.2 (logCutoff2D ε (q.1, q.2))
  have hr_eq : ∀ q ∈ meridionalHalfPlane,
      partialRho (logCutoff2D ε) q =
        deriv logTransitionUnit (Real.log q.1 / Real.log ε) / (q.1 * Real.log ε) := by
    intro q hq
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq
    have hd_log : HasDerivAt (fun r ↦ Real.log r / Real.log ε) (1 / (q.1 * Real.log ε)) q.1 := by
      convert (Real.hasDerivAt_log hq1.ne').div_const (Real.log ε) using 1
      ring
    have hd_comp : HasDerivAt (fun r ↦ logCutoff2D ε (r, q.2))
        (deriv logTransitionUnit (Real.log q.1 / Real.log ε) * (1 / (q.1 * Real.log ε))) q.1 :=
      ((contDiff_logTransitionUnit (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp q.1
        hd_log
    rw [partialRho_def, hd_comp.deriv]
    ring
  have hr := hr_eq p hp
  have hrr : partialRho (partialRho (logCutoff2D ε)) p =
      deriv (deriv logTransitionUnit) (Real.log p.1 / Real.log ε) /
          (p.1 ^ 2 * Real.log ε ^ 2) -
        deriv logTransitionUnit (Real.log p.1 / Real.log ε) / (p.1 ^ 2 * Real.log ε) := by
    rw [partialRho_congr_open isOpen_meridionalHalfPlane hr_eq hp, partialRho_def]
    have hd_log : HasDerivAt (fun r ↦ Real.log r / Real.log ε) (1 / (p.1 * Real.log ε)) p.1 := by
      convert (Real.hasDerivAt_log hp1.ne').div_const (Real.log ε) using 1
      ring
    have hd1 : ContDiff ℝ ∞ (deriv logTransitionUnit) :=
      (contDiff_infty_iff_deriv.mp (contDiff_logTransitionUnit (n := ⊤))).2
    have hd_d1 : HasDerivAt (fun r ↦ deriv logTransitionUnit (Real.log r / Real.log ε))
        (deriv (deriv logTransitionUnit) (Real.log p.1 / Real.log ε) *
          (1 / (p.1 * Real.log ε))) p.1 :=
      (hd1.differentiable (by simp) _).hasDerivAt.comp p.1 hd_log
    have hd_inv : HasDerivAt (fun r ↦ (r * Real.log ε)⁻¹)
        (-(p.1 ^ 2 * Real.log ε)⁻¹) p.1 := by
      have hmul : HasDerivAt (fun r ↦ r * Real.log ε) (Real.log ε) p.1 := by
        simpa using (hasDerivAt_id p.1).mul_const (Real.log ε)
      convert hmul.inv (mul_ne_zero hp1.ne' hlog_ne) using 1
      field_simp [hp1.ne', hlog_ne]
    have hd_prod := hd_d1.mul hd_inv
    have hfun : (fun r ↦ deriv logTransitionUnit (Real.log r / Real.log ε) / (r * Real.log ε)) =
        fun r ↦ deriv logTransitionUnit (Real.log r / Real.log ε) * (r * Real.log ε)⁻¹ := by
      ext r; simp [div_eq_mul_inv]
    rw [hfun]
    convert hd_prod.deriv using 1
    field_simp [hp1.ne', hlog_ne]; ring
  have hzz : partialZ (partialZ (logCutoff2D ε)) p = 0 := by
    rw [partialZ_congr_open isOpen_meridionalHalfPlane hz_all hp, partialZ_def, deriv_const]
  refine ⟨hz_all p hp, hr, ?_⟩
  rw [axisymmetricLaplacian_def, hrr, hr, hzz]
  field_simp [hp1.ne', hlog_ne]; ring

private lemma norm_fderiv_and_laplacian_meridionalLogCutoff_le
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb1 : ∀ t, |deriv logTransitionUnit t| ≤ C₁)
    (hb2 : ∀ t, |deriv (deriv logTransitionUnit) t| ≤ C₂) (x : Vec3) :
    (‖∇ (meridionalLogCutoff ε) x‖ ≤ C₁ / (cylRadius x * |Real.log ε|)) ∧
      (|Δ (meridionalLogCutoff ε) x| ≤ C₂ / (cylRadius x ^ 2 * Real.log ε ^ 2)) ∧
      ((cylRadius x < ε ∨ Real.sqrt ε < cylRadius x) →
        ∇ (meridionalLogCutoff ε) x = 0 ∧ Δ (meridionalLogCutoff ε) x = 0) := by
  have hzero_outside : (cylRadius x < ε ∨ Real.sqrt ε < cylRadius x) →
      ∇ (meridionalLogCutoff ε) x = 0 ∧ Δ (meridionalLogCutoff ε) x = 0 := by
    intro hcase
    have hev : ∃ c : ℝ, meridionalLogCutoff ε =ᶠ[𝓝 x] fun _ ↦ c := by
      rcases hcase with hlt | hgt
      · exact ⟨0, Filter.eventually_of_mem
          ((continuous_cylRadius.tendsto x).eventually (Iio_mem_nhds hlt))
          fun y (hy : cylRadius y < ε) ↦ meridionalLogCutoff_eq_zero_of_le hε hy.le⟩
      · exact ⟨1, Filter.eventually_of_mem
          ((continuous_cylRadius.tendsto x).eventually (Ioi_mem_nhds hgt))
          fun y (hy : Real.sqrt ε < cylRadius y) ↦ meridionalLogCutoff_eq_one_of_sqrt_le hε hy.le⟩
    obtain ⟨c, hc⟩ := hev
    have hfd : fderiv ℝ (meridionalLogCutoff ε) x = 0 := by
      rw [hc.fderiv_eq]; simp
    have hgrad : ∇ (meridionalLogCutoff ε) x = 0 := by
      rw [gradient, hfd, map_zero]
    have hlap : Δ (meridionalLogCutoff ε) x = 0 := by
      rw [(laplacian_congr_nhds hc).eq_of_nhds, laplacian_const, Pi.zero_apply]
    exact ⟨hgrad, hlap⟩
  by_cases hρ : 0 < cylRadius x
  · have hp : cylCoords x ∈ meridionalHalfPlane := (mem_meridionalHalfPlane_iff _).mpr hρ
    have hcd := contDiffAt_logCutoff2D ε hp
    have hev : meridionalLogCutoff ε =ᶠ[𝓝 x] axisymmetricScalarField (logCutoff2D ε) :=
      Filter.eventually_of_mem ((continuous_cylRadius.tendsto x).eventually (Ioi_mem_nhds hρ))
        fun y (hy : 0 < cylRadius y) ↦ by
          simp only [meridionalLogCutoff, hy, ↓reduceIte, axisymmetricScalarField_apply,
            logCutoff2D]
    obtain ⟨hz, hr, hax⟩ := partials_logCutoff2D hε hp
    have hfd_ax := hasFDerivAt_axisymmetricScalarField (f := logCutoff2D ε) hρ.ne'
      (hcd.differentiableAt (by simp))
    have hfd : fderiv ℝ (meridionalLogCutoff ε) x =
        innerSL ℝ (partialRho (logCutoff2D ε) (cylCoords x) • cylBasisRho x) := by
      rw [hev.fderiv_eq, hfd_ax.fderiv, hz, zero_smul, add_zero]
    have hgrad_norm : ‖∇ (meridionalLogCutoff ε) x‖ ≤ C₁ / (cylRadius x * |Real.log ε|) := by
      rw [norm_gradient_eq_norm_fderiv, hfd]
      have h_op : ‖innerSL ℝ (partialRho (logCutoff2D ε) (cylCoords x) • cylBasisRho x)‖ ≤
          |partialRho (logCutoff2D ε) (cylCoords x)| := by
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
        calc ‖innerSL ℝ (partialRho (logCutoff2D ε) (cylCoords x) • cylBasisRho x) v‖
            = |⟪partialRho (logCutoff2D ε) (cylCoords x) • cylBasisRho x, v⟫_ℝ| := rfl
          _ ≤ ‖partialRho (logCutoff2D ε) (cylCoords x) • cylBasisRho x‖ * ‖v‖ :=
              abs_real_inner_le_norm _ _
          _ = |partialRho (logCutoff2D ε) (cylCoords x)| * ‖v‖ := by
              rw [norm_smul, norm_cylBasisRho hρ.ne', mul_one, Real.norm_eq_abs]
      refine h_op.trans ?_
      rw [hr, abs_div, abs_mul, cylCoords_apply, abs_of_pos hρ]
      exact div_le_div_of_nonneg_right (hb1 _) (by positivity)
    have hlap_norm : |Δ (meridionalLogCutoff ε) x| ≤ C₂ / (cylRadius x ^ 2 * Real.log ε ^ 2) := by
      rw [(laplacian_congr_nhds hev).eq_of_nhds,
        laplacian_axisymmetricScalarField hρ.ne' (hcd.of_le (by simp)), hax, abs_div,
        cylCoords_apply, abs_of_nonneg (by positivity : 0 ≤ cylRadius x ^ 2 * Real.log ε ^ 2)]
      exact div_le_div_of_nonneg_right (hb2 _) (by positivity)
    exact ⟨hgrad_norm, hlap_norm, hzero_outside⟩
  · have hlt : cylRadius x < ε := lt_of_le_of_lt (not_lt.mp hρ) hε.1
    obtain ⟨hg0, hl0⟩ := hzero_outside (Or.inl hlt)
    refine ⟨?_, ?_, hzero_outside⟩
    · rw [hg0, norm_zero]; exact div_nonneg hC₁ (mul_nonneg (cylRadius_nonneg x) (abs_nonneg _))
    · rw [hl0, abs_zero]; exact div_nonneg hC₂ (mul_nonneg (sq_nonneg _) (sq_nonneg _))

end LogCutoff

section RemovableSingularity

private lemma mul_abs_log_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ * |Real.log ρ| ≤ 1 := by
  have hlog_nonpos : Real.log ρ ≤ 0 := Real.log_nonpos hρ0.le hρ1
  rw [abs_of_nonpos hlog_nonpos]
  have h1 : Real.log ρ⁻¹ ≤ ρ⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ0)
  rw [Real.log_inv] at h1
  have h2 : -Real.log ρ ≤ ρ⁻¹ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hρ0.le
  simpa [mul_inv_cancel₀ hρ0.ne'] using h3

private lemma integral_neg_log_div_self {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫ ρ in ε..Real.sqrt ε, (-Real.log ρ / ρ) = (3 / 8 : ℝ) * Real.log ε ^ 2 := by
  have hle : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sqrt_nonneg ε, Real.mul_self_sqrt hε.1.le, hε.1, hε.2]
  let F : ℝ → ℝ := fun ρ ↦ -(1 / 2 : ℝ) * Real.log ρ ^ 2
  have hF : ∀ ρ ∈ uIcc ε (Real.sqrt ε), HasDerivAt F (-Real.log ρ / ρ) ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le hle] at hρ
    have hρ_pos : 0 < ρ := hε.1.trans_le hρ.1
    have hsq := (Real.hasDerivAt_log hρ_pos.ne').pow 2
    convert hsq.const_mul (-(1 / 2 : ℝ)) using 1
    simp only [Nat.cast_ofNat]; ring
  have hcont : ContinuousOn (fun ρ ↦ -Real.log ρ / ρ) (uIcc ε (Real.sqrt ε)) := by
    rw [uIcc_of_le hle]
    exact fun ρ hρ ↦ ((Real.continuousAt_log (hε.1.trans_le hρ.1).ne').neg.div continuousAt_id
      (hε.1.trans_le hρ.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hsq_log : Real.log (Real.sqrt ε) = (1 / 2 : ℝ) * Real.log ε := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hε.1]
  simp only [F, hsq_log]; ring

private lemma lintegral_Icc_neg_log_div_self {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ ρ in Icc ε (Real.sqrt ε), ENNReal.ofReal (-Real.log ρ / ρ) =
      ENNReal.ofReal ((3 / 8 : ℝ) * Real.log ε ^ 2) := by
  have hle : ε ≤ Real.sqrt ε := by
    nlinarith [Real.sqrt_nonneg ε, Real.mul_self_sqrt hε.1.le, hε.1, hε.2]
  have hnonneg : ∀ ρ ∈ Ioc ε (Real.sqrt ε), 0 ≤ -Real.log ρ / ρ := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hε.1.trans hρ.1
    have hsqrt_lt : Real.sqrt ε < 1 := by
      nlinarith [Real.sqrt_nonneg ε, Real.mul_self_sqrt hε.1.le, hε.2]
    have hlog_nonpos : Real.log ρ ≤ 0 := Real.log_nonpos hρ_pos.le (hρ.2.trans hsqrt_lt.le)
    exact div_nonneg (neg_nonneg.mpr hlog_nonpos) hρ_pos.le
  have hint : IntegrableOn (fun ρ ↦ -Real.log ρ / ρ) (Ioc ε (Real.sqrt ε)) := by
    have hcont : ContinuousOn (fun ρ ↦ -Real.log ρ / ρ) (uIcc ε (Real.sqrt ε)) := by
      rw [uIcc_of_le hle]
      exact fun ρ hρ ↦ ((Real.continuousAt_log (hε.1.trans_le hρ.1).ne').neg.div continuousAt_id
        (hε.1.trans_le hρ.1).ne').continuousWithinAt
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hcont.intervalIntegrable
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
    ← intervalIntegral.integral_of_le hle, integral_neg_log_div_self hε]

/-- Local integrability of an axisymmetric function `U ∘ cylCoords` on `Vec3` that is $C^0$ on
`meridionalHalfPlane` and $o(|\log \rho|)$ locally uniformly in $z$ as $\rho \to 0^+$. -/
private lemma locallyIntegrable_axisymmetricScalarField_of_o_log {U : ℝ × ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ 2 U meridionalHalfPlane)
    (ho : ∀ a b : ℝ, ∀ η > 0, ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, ∀ z ∈ Icc a b,
      |U (ρ, z)| ≤ η * |Real.log ρ|) :
    LocallyIntegrable (axisymmetricScalarField U) volume := by
  intro x₀
  let R : ℝ := ‖x₀‖ + 2
  have hR_pos : 0 < R := by positivity
  refine ⟨ball x₀ 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), ?_⟩
  have hsub_ball : ball x₀ 1 ⊆ closedBall 0 R := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by simp
      _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 := by linarith [mem_ball_iff_norm.mp hx]
      _ ≤ R := by linarith
  refine IntegrableOn.mono_set ?_ hsub_ball
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ho (-R) R 1 one_pos
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  let K : Set (ℝ × ℝ) := Icc (min δ R) R ×ˢ Icc (-R) R
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ meridionalHalfPlane := fun p hp ↦
    (mem_meridionalHalfPlane_iff p).mpr (lt_of_lt_of_le (lt_min hδ_pos hR_pos) hp.1.1)
  have hU_cont : ContinuousOn U K := (hU_cd.continuousOn).mono hK_sub
  obtain ⟨M₀, hM₀⟩ := hK_compact.bddAbove_image (continuous_abs.comp_continuousOn hU_cont)
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hbound : ∀ x ∈ closedBall (0 : Vec3) R, 0 < cylRadius x →
      |axisymmetricScalarField U x| ≤
        (if cylRadius x < δ then (cylRadius x)⁻¹ else M) := fun x hx hρ ↦ by
    have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hz_mem : x 2 ∈ Icc (-R) R := abs_le.mp ((abs_le_norm_vec3 x 2).trans hx_norm)
    have hρ_le : cylRadius x ≤ R := (cylRadius_le_norm x).trans hx_norm
    split_ifs with hρ_lt
    · have h1 := hδ₀ (cylRadius x) ⟨hρ, hρ_lt.trans_le (min_le_left _ _)⟩ (x 2) hz_mem
      have h2 := mul_abs_log_le_one hρ (hρ_lt.le.trans (min_le_right _ _))
      have h3 : |Real.log (cylRadius x)| ≤ (cylRadius x)⁻¹ :=
        ((le_div_iff₀' hρ).mpr h2).trans_eq ((div_eq_inv_mul _ _).trans (mul_one _))
      simpa [axisymmetricScalarField_apply, cylCoords_apply] using h1.trans (by linarith)
    · have hmemK : cylCoords x ∈ K := by
        refine ⟨⟨(min_le_left _ _).trans (not_lt.mp hρ_lt), hρ_le⟩, ?_⟩
        simpa [cylCoords_apply] using hz_mem
      exact (hM₀ ⟨cylCoords x, hmemK, rfl⟩).trans (le_max_left _ _)
  have haes : AEStronglyMeasurable (axisymmetricScalarField U)
      (volume.restrict (closedBall (0 : Vec3) R)) := by
    have hcont_off : ContinuousOn (axisymmetricScalarField U) {x : Vec3 | 0 < cylRadius x} := by
      intro x (hx : 0 < cylRadius x)
      have hU_at : ContinuousAt U (cylCoords x) :=
        hU_cd.continuousOn.continuousAt (isOpen_meridionalHalfPlane.mem_nhds
          ((mem_meridionalHalfPlane_iff _).mpr hx))
      exact (hU_at.comp (contDiffAt_cylCoords hx.ne').continuousAt).continuousWithinAt
    have hopen_off : IsOpen {x : Vec3 | 0 < cylRadius x} :=
      isOpen_lt continuous_const continuous_cylRadius
    have hae_off : ∀ᵐ x ∂(volume.restrict (closedBall (0 : Vec3) R)),
        x ∈ {x : Vec3 | 0 < cylRadius x} := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr volume_cylRadius_eq_zero] with x hx
      exact lt_of_le_of_ne (cylRadius_nonneg x) (Ne.symm hx)
    rw [← Measure.restrict_eq_self_of_ae_mem hae_off,
      Measure.restrict_restrict hopen_off.measurableSet]
    exact (hcont_off.aestronglyMeasurable hopen_off.measurableSet).mono_measure
      (Measure.restrict_mono_set (μ := volume) inter_subset_left)
  refine ⟨haes, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_closedBall]
  let B : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.1 ≤ R ∧ |p.2| ≤ R then
      ENNReal.ofReal (if p.1 < δ then p.1⁻¹ else M)
    else 0
  have hB_meas : Measurable B := by
    refine Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
      (ENNReal.measurable_ofReal.comp ?_) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_fst.inv measurable_const
  have hle_B : ∀ᵐ x ∂(volume : Measure Vec3),
      (closedBall (0 : Vec3) R).indicator (fun x ↦ (‖axisymmetricScalarField U x‖ₑ)) x ≤
        B (cylCoords x) := by
    filter_upwards [compl_mem_ae_iff.mpr volume_cylRadius_eq_zero] with x hx
    by_cases hmem : x ∈ closedBall (0 : Vec3) R
    · have hρ : 0 < cylRadius x := lt_of_le_of_ne (cylRadius_nonneg x) (Ne.symm hx)
      have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hmem
      have hρ_le : cylRadius x ≤ R := (cylRadius_le_norm x).trans hx_norm
      have hz_le : |x 2| ≤ R := (abs_le_norm_vec3 x 2).trans hx_norm
      rw [indicator_of_mem hmem]
      simp only [B, cylCoords_apply, hρ_le, hz_le, and_self, ↓reduceIte, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hbound x hmem hρ)
    · rw [indicator_of_notMem hmem]; exact bot_le
  refine (lintegral_mono_ae hle_B).trans_lt ?_
  rw [lintegral_axisymmetricScalarField hB_meas]
  have h_inner_bd : ∀ z : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B (ρ, z) ∂volume ≤
        if |z| ≤ R then ENNReal.ofReal (R * (1 + M * R)) else 0 := fun z ↦ by
    by_cases hz : |z| ≤ R
    · simp only [hz, ↓reduceIte]
      have hle_ind : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal ρ * B (ρ, z) ≤
          (Ioc 0 R).indicator (fun _ ↦ ENNReal.ofReal (1 + M * R)) ρ := fun ρ hρ ↦ by
        rw [mem_Ioi] at hρ
        by_cases hρR : ρ ≤ R
        · rw [indicator_of_mem (show ρ ∈ Ioc 0 R from ⟨hρ, hρR⟩)]
          simp only [B, hρR, hz, and_self, ↓reduceIte]
          split_ifs with hlt
          · rw [← ENNReal.ofReal_mul hρ.le, mul_inv_cancel₀ hρ.ne']
            exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hM_nonneg hR_pos.le])
          · rw [← ENNReal.ofReal_mul hρ.le]
            exact ENNReal.ofReal_le_ofReal (by
              nlinarith [mul_le_mul_of_nonneg_right hρR hM_nonneg])
        · rw [indicator_of_notMem (by simp [hρR])]
          simp [B, hρR]
      refine (setLIntegral_mono' measurableSet_Ioi hle_ind).trans ?_
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left Ioc_subset_Ioi_self, setLIntegral_const, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    · simp only [hz, ↓reduceIte]
      refine le_of_eq (setLIntegral_eq_zero measurableSet_Ioi fun ρ _ ↦ ?_)
      simp [B, hz]
  have h_z_bd : ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B (ρ, z) ∂volume ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (R * (1 + M * R)) := by
    calc ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B (ρ, z) ∂volume
        ≤ ∫⁻ z : ℝ, (Icc (-R) R).indicator (fun _ ↦ ENNReal.ofReal (R * (1 + M * R))) z
            ∂volume := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : |z| ≤ R
          · rw [indicator_of_mem (abs_le.mp hz)]
            simpa [hz] using h_inner_bd z
          · rw [indicator_of_notMem (fun h ↦ hz (abs_le.mpr h))]
            simpa [hz] using h_inner_bd z
      _ = ENNReal.ofReal (2 * R) * ENNReal.ofReal (R * (1 + M * R)) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            sub_neg_eq_add, ← two_mul, mul_comm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h_z_bd.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
where
  abs_le_norm_vec3 (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
    have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (x i), norm_nonneg x]
  cylRadius_le_norm (x : Vec3) : cylRadius x ≤ ‖x‖ := by
    have hsq : cylRadius x ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [cylRadius_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x 2)]
    nlinarith [cylRadius_nonneg x, norm_nonneg x]

/-- **Axisymmetric Removable Singularity**: if $U$ is $C^2$ and axisymmetric harmonic on
`meridionalHalfPlane` and satisfies $U(\rho, z) = o(|\log \rho|)$ locally uniformly in $z$ as
$\rho \to 0^+$, then $x \mapsto U(\rho(x), z(x))$ extends across the symmetry axis to a globally
harmonic function $w$ on `Vec3`. -/
theorem exists_harmonicOnNhd_of_isAxisymmetricHarmonicOn_o_log {U : ℝ × ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ 2 U meridionalHalfPlane)
    (hU_harm : IsAxisymmetricHarmonicOn U meridionalHalfPlane)
    (ho : ∀ a b : ℝ, ∀ η > 0, ∃ δ > 0, ∀ ρ ∈ Ioo (0 : ℝ) δ, ∀ z ∈ Icc a b,
      |U (ρ, z)| ≤ η * |Real.log ρ|) :
    ∃ w : Vec3 → ℝ, HarmonicOnNhd w Set.univ ∧
      ∀ x : Vec3, 0 < cylRadius x → w x = U (cylCoords x) := by
  let u : Vec3 → ℝ := axisymmetricScalarField U
  have hu_loc : LocallyIntegrable u volume :=
    locallyIntegrable_axisymmetricScalarField_of_o_log hU_cd ho
  let axisOpen : Opens Vec3 :=
    ⟨{x : Vec3 | 0 < cylRadius x}, isOpen_lt continuous_const continuous_cylRadius⟩
  have hu_harm_off : HarmonicOnNhd u axisOpen := by
    have hpre : (axisOpen : Set Vec3) = cylCoords ⁻¹' meridionalHalfPlane := by
      ext x; simp [axisOpen, cylCoords_apply, mem_meridionalHalfPlane_iff]
    rw [hpre]
    exact (harmonicOnNhd_axisymmetricScalarField_iff isOpen_meridionalHalfPlane Subset.rfl
      hU_cd).mpr hU_harm
  obtain ⟨C₁, C₂, hC₁, hC₂, hb1, hb2⟩ := exists_bounds_deriv_logTransitionUnit
  have hu_weak : WeaklyHarmonicOn volume (⊤ : Opens Vec3) u := by
    rw [weaklyHarmonicOn_iff]
    refine ⟨hu_loc.locallyIntegrableOn _, fun φ ↦ ?_⟩
    simp only [smul_eq_mul]
    obtain ⟨R₀, hR₀_ball⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by positivity
    have hR_ball : tsupport (φ : Vec3 → ℝ) ⊆ ball 0 R :=
      hR₀_ball.trans (ball_subset_ball (le_max_left _ _))
    have hφ_zero : ∀ x : Vec3, R ≤ ‖x‖ →
        (φ : Vec3 → ℝ) x = 0 ∧ ∇ (φ : Vec3 → ℝ) x = 0 ∧ Δ (φ : Vec3 → ℝ) x = 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport (φ : Vec3 → ℝ) := fun hmem ↦
        not_lt.mpr hx (mem_ball_zero_iff.mp (hR_ball hmem))
      have hev : (φ : Vec3 → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hx_not
      refine ⟨hev.eq_of_nhds, ?_, ?_⟩
      · rw [gradient, hev.fderiv_eq]; simp
      · rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]
    obtain ⟨Mφ, hMφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨Mgφ, hMgφ⟩ :=
      (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
    have hMφ_nonneg : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
    have hMgφ_nonneg : 0 ≤ Mgφ := (norm_nonneg _).trans (hMgφ 0)
    have hint_main : Integrable (fun x : Vec3 ↦ Δ (φ : Vec3 → ℝ) x * u x) volume := by
      let ψ := LineDeriv.laplacianCLM ℝ Vec3 𝓓((⊤ : Opens Vec3), ℝ) φ
      have hψ : ∀ x, (ψ : Vec3 → ℝ) x = Δ (φ : Vec3 → ℝ) x :=
        fun x ↦ TestFunction.laplacianCLM_apply φ x
      simpa only [← hψ, smul_eq_mul] using ψ.integrable_smul (hu_loc.locallyIntegrableOn _)
    have hη_bound : ∀ η > 0,
        |∫ x : Vec3, Δ (φ : Vec3 → ℝ) x * u x ∂volume| ≤
          (2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η := by
      intro η hη
      obtain ⟨δ, hδ_pos, hδ⟩ := ho (-R) R η hη
      let ε₀ : ℝ := min (min (δ ^ 2 / 4) (Real.exp (-2))) (1 / 2)
      have hε₀_pos : 0 < ε₀ := by positivity
      let εseq : ℕ → ℝ := fun n ↦ ε₀ / (n + 1 : ℝ)
      have hεseq_mem : ∀ n : ℕ, εseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
        have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        refine ⟨div_pos hε₀_pos (by positivity), ?_⟩
        exact (div_le_self hε₀_pos.le hn).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
      have hεseq_sqrt_lt : ∀ n : ℕ, Real.sqrt (εseq n) < δ := fun n ↦ by
        have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
        have hle : εseq n ≤ δ ^ 2 / 4 :=
          (div_le_self hε₀_pos.le hn).trans ((min_le_left _ _).trans (min_le_left _ _))
        exact Real.sqrt_lt' hδ_pos |>.mpr (by linarith [sq_pos_of_pos hδ_pos])
      have h_split : ∀ n : ℕ,
          ∫ x : Vec3, meridionalLogCutoff (εseq n) x * Δ (φ : Vec3 → ℝ) x * u x ∂volume +
          ∫ x : Vec3, (2 * ⟪∇ (meridionalLogCutoff (εseq n)) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
            (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff (εseq n)) x) * u x ∂volume = 0 := by
        intro n
        set χ := meridionalLogCutoff (εseq n)
        have hχ_cd : ContDiff ℝ ∞ χ := contDiff_meridionalLogCutoff (hεseq_mem n)
        let ψprod : Vec3 → ℝ := fun x ↦ χ x * (φ : Vec3 → ℝ) x
        have hψ_cd : ContDiff ℝ ∞ ψprod := hχ_cd.mul φ.contDiff
        have hψ_cpt : HasCompactSupport ψprod := φ.hasCompactSupport.mul_left
        have hψ_supp : tsupport ψprod ⊆ (axisOpen : Set Vec3) := by
          intro x hx
          by_contra hnot
          have hx0 : cylRadius x = 0 := le_antisymm (not_lt.mp hnot) (cylRadius_nonneg x)
          have hlt : cylRadius x < εseq n := by rw [hx0]; exact (hεseq_mem n).1
          have hev : ψprod =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [(continuous_cylRadius.tendsto x).eventually (Iio_mem_nhds hlt)] with
              y (hy : cylRadius y < εseq n)
            dsimp only [ψprod, χ]
            rw [meridionalLogCutoff_eq_zero_of_le (hεseq_mem n) hy.le, zero_mul]
          exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx
        let ψfun : 𝓓(axisOpen, ℝ) :=
          { toFun := ψprod
            contDiff' := hψ_cd
            hasCompactSupport' := hψ_cpt
            tsupport_subset' := hψ_supp }
        have hharm0 := hu_harm_off.integral_laplacian_smul_eq_zero (μ := volume) ψfun
        have hΔ_eq : ∀ x : Vec3, Δ (ψfun : Vec3 → ℝ) x * u x =
            χ x * Δ (φ : Vec3 → ℝ) x * u x +
            (2 * ⟪∇ χ x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ + (φ : Vec3 → ℝ) x * Δ χ x) * u x := fun x ↦ by
          change Δ ψprod x * u x = _
          rw [(hχ_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul
            (φ.contDiff.contDiffAt.of_le (by simp))]
          ring
        have h_int1 : Integrable (fun x : Vec3 ↦ χ x * Δ (φ : Vec3 → ℝ) x * u x) volume := by
          refine hint_main.norm.mono' ((hχ_cd.continuous.mul
            ((φ.contDiff.of_le (by simp)).continuous_laplacian)).aestronglyMeasurable.mul
            hu_loc.aestronglyMeasurable) ?_
          filter_upwards with x
          have hχ_mem := meridionalLogCutoff_mem_Icc (εseq n) x
          rw [mul_assoc (χ x)]
          calc ‖χ x * (Δ (φ : Vec3 → ℝ) x * u x)‖
              = |χ x| * ‖Δ (φ : Vec3 → ℝ) x * u x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
            _ ≤ 1 * ‖Δ (φ : Vec3 → ℝ) x * u x‖ :=
                mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hχ_mem.1], hχ_mem.2⟩)
                  (norm_nonneg _)
            _ = ‖Δ (φ : Vec3 → ℝ) x * u x‖ := one_mul _
        have h_int2 : Integrable (fun x : Vec3 ↦
            (2 * ⟪∇ χ x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ + (φ : Vec3 → ℝ) x * Δ χ x) * u x) volume := by
          have hsub : (fun x : Vec3 ↦
              (2 * ⟪∇ χ x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ + (φ : Vec3 → ℝ) x * Δ χ x) * u x) =
              fun x ↦ Δ (ψfun : Vec3 → ℝ) x * u x - χ x * Δ (φ : Vec3 → ℝ) x * u x := by
            ext x; linarith [hΔ_eq x]
          rw [hsub]
          have h_psi : Integrable (fun x : Vec3 ↦ Δ (ψfun : Vec3 → ℝ) x * u x) volume := by
            let θ := LineDeriv.laplacianCLM ℝ Vec3 𝓓(axisOpen, ℝ) ψfun
            have hθ : ∀ x, (θ : Vec3 → ℝ) x = Δ (ψfun : Vec3 → ℝ) x :=
              fun x ↦ TestFunction.laplacianCLM_apply ψfun x
            have hintθ := θ.integrable_smul (hu_loc.locallyIntegrableOn _)
            simpa only [← hθ, smul_eq_mul] using hintθ
          exact h_psi.sub h_int1
        simpa only [smul_eq_mul, hΔ_eq, integral_add h_int1 h_int2] using hharm0
      have h_err_bound : ∀ n : ℕ,
          |∫ x : Vec3, (2 * ⟪∇ (meridionalLogCutoff (εseq n)) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
            (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff (εseq n)) x) * u x ∂volume| ≤
            (2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η := by
        intro n
        set ε := εseq n
        have hε := hεseq_mem n
        have hsqrt_lt : Real.sqrt ε < δ := hεseq_sqrt_lt n
        have hsqrt_lt_one : Real.sqrt ε < 1 := by
          nlinarith [Real.sqrt_nonneg ε, Real.mul_self_sqrt hε.1.le, hε.2]
        let B_ann : ℝ × ℝ → ℝ≥0∞ := fun p ↦
          if p.1 ∈ Icc ε (Real.sqrt ε) ∧ |p.2| ≤ R then
            ENNReal.ofReal ((2 * C₁ * Mgφ * (1 / p.1) +
              C₂ * Mφ * (-Real.log p.1 / (p.1 ^ 2 * Real.log ε ^ 2))) * η)
          else 0
        have hB_meas : Measurable B_ann := by
          refine Measurable.ite ((measurableSet_Icc.preimage measurable_fst).inter
            (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
            (ENNReal.measurable_ofReal.comp ?_) measurable_const
          fun_prop
        have hpt : ∀ x : Vec3,
            ‖(2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
              (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x‖ₑ ≤
              B_ann (cylCoords x) := fun x ↦ by
          by_cases hxR : R ≤ ‖x‖
          · obtain ⟨hφ0, hgφ0, _⟩ := hφ_zero x hxR
            rw [hφ0, hgφ0, inner_zero_right, mul_zero, zero_mul, add_zero, zero_mul, eNorm_zero]
            exact bot_le
          · have hx_norm : ‖x‖ < R := not_le.mp hxR
            have hz_abs : |x 2| ≤ R := by
              have hsq : |x 2| ^ 2 ≤ ‖x‖ ^ 2 := by
                rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                simp only [Real.norm_eq_abs, sq_abs]
                linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
              nlinarith [abs_nonneg (x 2), norm_nonneg x, hx_norm]
            obtain ⟨hgrad_le, hlap_le, hzero_out⟩ :=
              norm_fderiv_and_laplacian_meridionalLogCutoff_le hε hC₁ hC₂ hb1 hb2 x
            by_cases hρ_ann : cylRadius x ∈ Icc ε (Real.sqrt ε)
            · simp only [B_ann, cylCoords_apply, hρ_ann, hz_abs, and_self, ↓reduceIte,
                Real.eNorm_eq_ofReal_abs]
              apply ENNReal.ofReal_le_ofReal
              have hρ_pos : 0 < cylRadius x := hε.1.trans_le hρ_ann.1
              have hρ_lt1 : cylRadius x < 1 := hρ_ann.2.trans_lt hsqrt_lt_one
              have hu_le : |u x| ≤ η * |Real.log (cylRadius x)| := by
                simpa [u, axisymmetricScalarField_apply, cylCoords_apply] using
                  hδ (cylRadius x) ⟨hρ_pos, hρ_ann.2.trans_lt hsqrt_lt⟩ (x 2) (abs_le.mp hz_abs)
              have hlog_neg : Real.log (cylRadius x) < 0 := Real.log_neg hρ_pos hρ_lt1
              have hlog_eps_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε.1 hε.2).ne
              have hlog_ratio : |Real.log (cylRadius x)| / |Real.log ε| ≤ 1 := by
                rw [div_le_one hlog_eps_pos, abs_of_neg hlog_neg,
                  abs_of_neg (Real.log_neg hε.1 hε.2)]
                exact neg_le_neg (Real.log_le_log hε.1 hρ_ann.1)
              have hgφ_le : ‖∇ (φ : Vec3 → ℝ) x‖ ≤ Mgφ := by
                rw [norm_gradient_eq_norm_fderiv]; exact hMgφ x
              have hφ_le : |(φ : Vec3 → ℝ) x| ≤ Mφ := hMφ x
              have h1 : |2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ * u x| ≤
                  2 * C₁ * Mgφ * (1 / cylRadius x) * η := by
                calc |2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ * u x|
                    = 2 * |⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ| * |u x| := by
                      rw [abs_mul, abs_mul, abs_of_pos two_pos]
                  _ ≤ 2 * (‖∇ (meridionalLogCutoff ε) x‖ * ‖∇ (φ : Vec3 → ℝ) x‖) *
                        (η * |Real.log (cylRadius x)|) := by
                      gcongr
                      exact abs_real_inner_le_norm _ _
                  _ ≤ 2 * ((C₁ / (cylRadius x * |Real.log ε|)) * Mgφ) *
                        (η * |Real.log (cylRadius x)|) := by
                      gcongr
                  _ = 2 * C₁ * Mgφ * (1 / cylRadius x) *
                        (|Real.log (cylRadius x)| / |Real.log ε|) * η := by ring
                  _ ≤ 2 * C₁ * Mgφ * (1 / cylRadius x) * 1 * η := by
                      gcongr
                  _ = 2 * C₁ * Mgφ * (1 / cylRadius x) * η := by ring
              have h2 : |(φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x * u x| ≤
                  C₂ * Mφ * (-Real.log (cylRadius x) / (cylRadius x ^ 2 * Real.log ε ^ 2)) *
                    η := by
                calc |(φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x * u x|
                    = |(φ : Vec3 → ℝ) x| * |Δ (meridionalLogCutoff ε) x| * |u x| := by
                      rw [abs_mul, abs_mul]
                  _ ≤ Mφ * (C₂ / (cylRadius x ^ 2 * Real.log ε ^ 2)) *
                        (η * |Real.log (cylRadius x)|) := by
                      gcongr
                  _ = C₂ * Mφ * (-Real.log (cylRadius x) / (cylRadius x ^ 2 * Real.log ε ^ 2)) *
                        η := by
                      rw [abs_of_neg hlog_neg]; ring
              calc |(2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                      (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x|
                  = |2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ * u x +
                      (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x * u x| := by
                    congr 1; ring
                _ ≤ |2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ * u x| +
                      |(φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x * u x| := abs_add_le _ _
                _ ≤ _ := by linarith [h1, h2]
            · rw [mem_Icc, not_and_or, not_le, not_le] at hρ_ann
              obtain ⟨hg0, hl0⟩ := hzero_out hρ_ann
              rw [hg0, hl0, inner_zero_left, mul_zero, mul_zero, add_zero, zero_mul, eNorm_zero]
              exact bot_le
        have h_lint_le :
            ∫⁻ x : Vec3, ‖(2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
              (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x‖ₑ ∂volume ≤
              ENNReal.ofReal
                ((2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η) := by
          refine (lintegral_mono hpt).trans ?_
          rw [lintegral_axisymmetricScalarField hB_meas]
          have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne
          have h_inner_bd : ∀ z : ℝ,
              ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B_ann (ρ, z) ∂volume ≤
                if |z| ≤ R then ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η)
                else 0 := fun z ↦ by
            by_cases hz : |z| ≤ R
            · simp only [hz, ↓reduceIte]
              have h_ind_eq : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal ρ * B_ann (ρ, z) =
                  (Icc ε (Real.sqrt ε)).indicator (fun ρ ↦
                    ENNReal.ofReal (2 * C₁ * Mgφ * η) +
                      ENNReal.ofReal (C₂ * Mφ * η / Real.log ε ^ 2) *
                        ENNReal.ofReal (-Real.log ρ / ρ)) ρ := fun ρ hρ ↦ by
                rw [mem_Ioi] at hρ
                by_cases hρ_mem : ρ ∈ Icc ε (Real.sqrt ε)
                · rw [indicator_of_mem hρ_mem]
                  simp only [B_ann, hρ_mem, hz, and_self, ↓reduceIte]
                  rw [← ENNReal.ofReal_mul hρ.le]
                  have h_alg : ρ * ((2 * C₁ * Mgφ * (1 / ρ) +
                      C₂ * Mφ * (-Real.log ρ / (ρ ^ 2 * Real.log ε ^ 2))) * η) =
                      2 * C₁ * Mgφ * η +
                        (C₂ * Mφ * η / Real.log ε ^ 2) * (-Real.log ρ / ρ) := by
                    field_simp [hρ.ne', hlog_ne]
                  have h_nonneg2 : 0 ≤ -Real.log ρ / ρ := by
                    have hρ_lt1 : ρ < 1 := hρ_mem.2.trans_lt hsqrt_lt_one
                    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ_lt1.le)) hρ.le
                  rw [h_alg, ENNReal.ofReal_add (by positivity)
                    (mul_nonneg (by positivity) h_nonneg2)]
                  congr 1
                  exact ENNReal.ofReal_mul (by positivity)
                · rw [indicator_of_notMem hρ_mem]
                  dsimp only [B_ann]
                  rw [ite_eq_right_iff.mpr (fun h ↦ (hρ_mem h.1).elim), mul_zero]
              rw [setLIntegral_congr_fun measurableSet_Ioi h_ind_eq]
              have hsub_icc : Icc ε (Real.sqrt ε) ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦
                hε.1.trans_le hρ.1
              have h_split_icc :
                  ∫⁻ ρ in Ioi (0 : ℝ), (Icc ε (Real.sqrt ε)).indicator (fun ρ ↦
                    ENNReal.ofReal (2 * C₁ * Mgφ * η) +
                      ENNReal.ofReal (C₂ * Mφ * η / Real.log ε ^ 2) *
                        ENNReal.ofReal (-Real.log ρ / ρ)) ρ ∂volume =
                  ∫⁻ _ in Icc ε (Real.sqrt ε), ENNReal.ofReal (2 * C₁ * Mgφ * η) ∂volume +
                    ENNReal.ofReal (C₂ * Mφ * η / Real.log ε ^ 2) *
                      ∫⁻ ρ in Icc ε (Real.sqrt ε), ENNReal.ofReal (-Real.log ρ / ρ) ∂volume := by
                rw [setLIntegral_indicator measurableSet_Icc,
                  inter_eq_self_of_subset_left hsub_icc,
                  lintegral_add_left measurable_const,
                  lintegral_const_mul _ (by fun_prop)]
              rw [h_split_icc, setLIntegral_const, lintegral_Icc_neg_log_div_self hε,
                Real.volume_Icc]
              have hlen : Real.sqrt ε - ε ≤ 1 := by
                nlinarith [Real.sqrt_nonneg ε, Real.mul_self_sqrt hε.1.le, hε.1, hε.2]
              have ht1 : ENNReal.ofReal (2 * C₁ * Mgφ * η) * ENNReal.ofReal (Real.sqrt ε - ε) ≤
                  ENNReal.ofReal (2 * C₁ * Mgφ * η) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hlen)
              have ht2 : ENNReal.ofReal (C₂ * Mφ * η / Real.log ε ^ 2) *
                  ENNReal.ofReal ((3 / 8 : ℝ) * Real.log ε ^ 2) =
                  ENNReal.ofReal (C₂ * Mφ * (3 / 8) * η) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp [hlog_ne]
              rw [ht2]
              calc ENNReal.ofReal (2 * C₁ * Mgφ * η) * ENNReal.ofReal (Real.sqrt ε - ε) +
                    ENNReal.ofReal (C₂ * Mφ * (3 / 8) * η)
                  ≤ ENNReal.ofReal (2 * C₁ * Mgφ * η) +
                      ENNReal.ofReal (C₂ * Mφ * (3 / 8) * η) := add_le_add ht1 le_rfl
                _ = ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η) := by
                    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                    congr 1; ring
            · simp only [hz, ↓reduceIte]
              refine le_of_eq (setLIntegral_eq_zero measurableSet_Ioi fun ρ _ ↦ ?_)
              simp [B_ann, hz]
          have hz_le :
              ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B_ann (ρ, z) ∂volume ≤
                ENNReal.ofReal (2 * R) *
                  ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η) := by
            calc ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B_ann (ρ, z) ∂volume
                ≤ ∫⁻ z : ℝ, (Icc (-R) R).indicator
                    (fun _ ↦ ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η)) z
                    ∂volume := by
                  refine lintegral_mono fun z ↦ ?_
                  by_cases hz : |z| ≤ R
                  · rw [indicator_of_mem (abs_le.mp hz)]
                    simpa [hz] using h_inner_bd z
                  · rw [indicator_of_notMem (fun h ↦ hz (abs_le.mpr h))]
                    simpa [hz] using h_inner_bd z
              _ = ENNReal.ofReal (2 * R) *
                    ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η) := by
                  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
                    sub_neg_eq_add, ← two_mul, mul_comm]
          calc ENNReal.ofReal (2 * Real.pi) *
                ∫⁻ z : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * B_ann (ρ, z) ∂volume
              ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * R) *
                  ENNReal.ofReal ((2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η)) :=
                mul_le_mul_of_nonneg_left hz_le bot_le
            _ = ENNReal.ofReal
                  ((2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
        have haes_err : AEStronglyMeasurable (fun x : Vec3 ↦
            (2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
              (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x) volume := by
          have hχ_cd := contDiff_meridionalLogCutoff hε
          have h_smooth : Continuous (fun x : Vec3 ↦
              2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) := by
            have h1 : Continuous (∇ (meridionalLogCutoff ε)) :=
              (InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
                (hχ_cd.continuous_fderiv (by simp))
            have h2 : Continuous (∇ (φ : Vec3 → ℝ)) :=
              (InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
                (φ.contDiff.continuous_fderiv (by simp))
            have h3 : Continuous (Δ (meridionalLogCutoff ε)) :=
              (hχ_cd.of_le (by simp)).continuous_laplacian
            exact (continuous_const.mul (h1.inner h2)).add (φ.contDiff.continuous.mul h3)
          exact h_smooth.aestronglyMeasurable.mul hu_loc.aestronglyMeasurable
        have hint_err : Integrable (fun x : Vec3 ↦
            (2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
              (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x) volume :=
          ⟨haes_err, h_lint_le.trans_lt ENNReal.ofReal_lt_top⟩
        calc |∫ x : Vec3, (2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x ∂volume|
            ≤ ∫ x : Vec3, ‖(2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x‖ ∂volume :=
              abs_integral_le_integral_abs
          _ = (∫⁻ x : Vec3, ‖(2 * ⟪∇ (meridionalLogCutoff ε) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff ε) x) * u x‖ₑ ∂volume).toReal := by
              rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_err, ENNReal.toReal_ofReal]
              exact integral_nonneg fun _ ↦ norm_nonneg _
          _ ≤ (2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η :=
              ENNReal.toReal_le_of_le_ofReal (by positivity) h_lint_le
      have h_tendsto :
          Tendsto (fun n : ℕ ↦
              ∫ x : Vec3, meridionalLogCutoff (εseq n) x * Δ (φ : Vec3 → ℝ) x * u x ∂volume)
            atTop (nhds (∫ x : Vec3, Δ (φ : Vec3 → ℝ) x * u x ∂volume)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ ‖Δ (φ : Vec3 → ℝ) x * u x‖) ?_ hint_main.norm ?_ ?_
        · intro n
          exact ((contDiff_meridionalLogCutoff (hεseq_mem n)).continuous.mul
            ((φ.contDiff.of_le (by simp)).continuous_laplacian)).aestronglyMeasurable.mul
            hu_loc.aestronglyMeasurable
        · intro n
          filter_upwards with x
          have hχ_mem := meridionalLogCutoff_mem_Icc (εseq n) x
          rw [mul_assoc (meridionalLogCutoff (εseq n) x)]
          calc ‖meridionalLogCutoff (εseq n) x * (Δ (φ : Vec3 → ℝ) x * u x)‖
              = |meridionalLogCutoff (εseq n) x| * ‖Δ (φ : Vec3 → ℝ) x * u x‖ := by
                rw [norm_mul, Real.norm_eq_abs]
            _ ≤ 1 * ‖Δ (φ : Vec3 → ℝ) x * u x‖ :=
                mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hχ_mem.1], hχ_mem.2⟩)
                  (norm_nonneg _)
            _ = ‖Δ (φ : Vec3 → ℝ) x * u x‖ := one_mul _
        · filter_upwards [compl_mem_ae_iff.mpr volume_cylRadius_eq_zero] with x hx
          have hρ : 0 < cylRadius x := lt_of_le_of_ne (cylRadius_nonneg x) (Ne.symm hx)
          have hε_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (εseq n)) atTop (nhds 0) := by
            have h0 : Tendsto εseq atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
          have hev : ∀ᶠ n in atTop,
              meridionalLogCutoff (εseq n) x * Δ (φ : Vec3 → ℝ) x * u x =
                Δ (φ : Vec3 → ℝ) x * u x := by
            filter_upwards [hε_tend.eventually (Iic_mem_nhds hρ)] with n hn
            rw [meridionalLogCutoff_eq_one_of_sqrt_le (hεseq_mem n) hn, one_mul]
          exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
      have h_abs_eq : ∀ n : ℕ,
          |∫ x : Vec3, meridionalLogCutoff (εseq n) x * Δ (φ : Vec3 → ℝ) x * u x ∂volume| ≤
            (2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8)) * η := fun n ↦ by
        have hneg :
            ∫ x : Vec3, meridionalLogCutoff (εseq n) x * Δ (φ : Vec3 → ℝ) x * u x ∂volume =
              -(∫ x : Vec3, (2 * ⟪∇ (meridionalLogCutoff (εseq n)) x, ∇ (φ : Vec3 → ℝ) x⟫_ℝ +
                (φ : Vec3 → ℝ) x * Δ (meridionalLogCutoff (εseq n)) x) * u x ∂volume) := by
          linarith [h_split n]
        rw [hneg, abs_neg]
        exact h_err_bound n
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp h_tendsto)
        (Eventually.of_forall h_abs_eq)
    set K := (2 * Real.pi * (2 * R)) * (2 * C₁ * Mgφ + C₂ * Mφ * (3 / 8))
    have hK_nonneg : 0 ≤ K := by positivity
    by_contra hne
    have hpos : 0 < |∫ x : Vec3, Δ (φ : Vec3 → ℝ) x * u x ∂volume| := abs_pos.mpr hne
    let η : ℝ := |∫ x : Vec3, Δ (φ : Vec3 → ℝ) x * u x ∂volume| / (2 * (K + 1))
    have hη_pos : 0 < η := by positivity
    have hbd := hη_bound η hη_pos
    have hlt : K * η < |∫ x : Vec3, Δ (φ : Vec3 → ℝ) x * u x ∂volume| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨w, hw_harm, hw_ae⟩ := hu_weak.exists_harmonicOnNhd_ae_eq
  refine ⟨w, hw_harm, fun x hx ↦ ?_⟩
  have hcont_w : ContinuousOn w (axisOpen : Set Vec3) :=
    (hw_harm.mono (subset_univ _)).contDiffOn.continuousOn
  have hcont_u : ContinuousOn u (axisOpen : Set Vec3) := fun y (hy : 0 < cylRadius y) ↦ by
    have hU_at : ContinuousAt U (cylCoords y) :=
      hU_cd.continuousOn.continuousAt (isOpen_meridionalHalfPlane.mem_nhds
        ((mem_meridionalHalfPlane_iff _).mpr hy))
    exact (hU_at.comp (contDiffAt_cylCoords hy.ne').continuousAt).continuousWithinAt
  have hw_ae' : w =ᵐ[volume.restrict (axisOpen : Set Vec3)] u := by
    have htop : (volume.restrict ((⊤ : Opens Vec3) : Set Vec3)) = volume := by
      simp [Measure.restrict_univ]
    rw [htop] at hw_ae
    exact ae_restrict_of_ae hw_ae.symm
  exact Measure.eqOn_open_of_ae_eq hw_ae' axisOpen.isOpen hcont_w hcont_u hx

/-- **Sharp negative witness**: `axisymmetricLogPot` is smooth and axisymmetric harmonic on
`meridionalHalfPlane` and satisfies `|U(ρ, z)| = O(|log ρ|)` (failing `o(|log ρ|)`), and it
admits no continuous (hence no global harmonic) extension across the symmetry axis. -/
theorem exists_not_harmonicOnNhd_axisymmetricLogPot :
    IsAxisymmetricHarmonicOn axisymmetricLogPot meridionalHalfPlane ∧
      ¬ ∃ w : Vec3 → ℝ, HarmonicOnNhd w Set.univ ∧
        ∀ x : Vec3, 0 < cylRadius x → w x = axisymmetricLogPot (cylCoords x) := by
  refine ⟨isAxisymmetricHarmonicOn_axisymmetricLogPot, ?_⟩
  rintro ⟨w, hw_harm, hw_eq⟩
  have h0 : WithLp.toLp 2 ![(0 : ℝ), 0, 0] = (0 : Vec3) := by
    ext i; fin_cases i <;> rfl
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hw_harm x (mem_univ _)).1.contDiffAt univ_mem).continuousAt
  have hcont : ContinuousAt (fun t : ℝ ↦ w (WithLp.toLp 2 ![t, 0, 0])) 0 :=
    (hw_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ WithLp.toLp 2 ![t, 0, 0])).continuousAt
  have hlim : Tendsto (fun t : ℝ ↦ w (WithLp.toLp 2 ![t, 0, 0])) (nhdsWithin 0 (Ioi 0))
      (nhds (w 0)) := by
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ w (WithLp.toLp 2 ![t, 0, 0])) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun t : ℝ ↦ 2 * Real.log t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hr : cylRadius (WithLp.toLp 2 ![t, 0, 0]) = t := by
      simp [cylRadius_def, Real.sqrt_sq ht.le]
    rw [hw_eq _ (by rwa [hr]), cylCoords_apply, hr]
    simp [axisymmetricLogPot_def, Real.log_pow]
  have hbot : Tendsto (fun t : ℝ ↦ 2 * Real.log t) (nhdsWithin 0 (Ioi 0)) atBot :=
    Filter.Tendsto.const_mul_atBot zero_lt_two Real.tendsto_log_nhdsGT_zero
  exact not_tendsto_nhds_of_tendsto_atBot hbot (w 0) (hlim.congr' hev)

end RemovableSingularity

end TauCeti.PDE

end
