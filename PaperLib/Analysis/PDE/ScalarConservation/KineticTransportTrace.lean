/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ScalarConservationCauchy
public import PaperLib.Analysis.PDE.ScalarFluxNonlinearity

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import PaperLib.Analysis.PDE.ScalarConservation.EntropyDefectMeasure
import PaperLib.Analysis.PDE.ScalarConservation.InitialYoungTrace
import PaperLib.Analysis.PDE.ScalarConservation.TartarEntropyReduction
import PaperLib.Analysis.PDE.ScalarConservation.ZeroDissipationTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Kinetic Transport Initial Trace for Scalar Conservation Laws

Proves that every bounded weak Cauchy solution of a one-dimensional scalar conservation law
$\partial_t u + \partial_x (f(u)) = 0$ satisfying the interior Kružkov entropy inequalities on
$(0, \infty) \times \mathbb{R}$ for a locally Lipschitz, genuinely nonlinear flux $f$ is a
global boundary Kružkov entropy solution, via initial Young measure traces, entropy defect
measures, Vitali blow-up scaling, Tartar's $L^1_{\mathrm{loc}}$ compactness, and the
zero-dissipation initial trace criterion, proved under standard Lean axioms.

## Main results

* `PaperLib.ScalarConservation.isBoundaryEntropySolution_of_isWeakCauchy_interiorEntropy`: any
  bounded weak Cauchy solution satisfying the interior Kružkov entropy inequalities on
  $(0, \infty) \times \mathbb{R}$ for a locally Lipschitz, genuinely nonlinear flux $f$ is a
  global boundary Kružkov entropy solution.

## References

* G.-Q. Chen and M. Rascle, *Initial layers and uniqueness of weak entropy solutions to hyperbolic
  conservation laws*, Arch. Ration. Mech. Anal. **153** (2000), no. 3, 205–220.
* E. Yu. Panov, *Existence of strong traces for generalized solutions of multidimensional scalar
  conservation laws*, J. Hyperbolic Differ. Equ. **2** (2005), no. 4, 885–908.
* B. Perthame, *Kinetic Formulation of Conservation Laws*, Oxford Lecture Series in Mathematics
  and Its Applications, Vol. 21, Oxford University Press, Oxford, 2002.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Grundlehren der
  mathematischen Wissenschaften, Vol. 325, Springer-Verlag, Berlin, 2016.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory TauCeti.PDE ScalarConservation
open scoped ContDiff NNReal ENNReal

namespace PaperLib.ScalarConservation

section TraceHelpers

private abbrev posHalf : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

private lemma deriv_snd_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 (by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
      (hasFDerivAt_id p.2)).hasDerivAt)).deriv

private lemma continuous_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  have h1 := contDiff_one_of_infty hφ.contDiff
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
    fun p ↦ fderiv ℝ φ p (1, 0) from funext (deriv_fst_eq_fderiv h1)]; fun_prop

private lemma continuous_deriv_x {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have h1 := contDiff_one_of_infty hφ.contDiff
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
    fun p ↦ fderiv ℝ φ p (0, 1) from funext (deriv_snd_real h1)]; fun_prop

private lemma deriv_eq_zero_of_notMem_tsupport_test {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ)
    {p : ℝ × ℝ} (hp : p ∉ tsupport φ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  have h1 := contDiff_one_of_infty hφ.contDiff
  rw [deriv_fst_eq_fderiv h1 p, deriv_snd_real h1 p, fderiv_eq_zero_of_notMem_tsupport hp]
  exact ⟨rfl, rfl⟩

private lemma slice_zero_cont {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun x : ℝ ↦ φ (0, x)) :=
  hφ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)

private lemma slice_zero_cs {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    HasCompactSupport (fun x : ℝ ↦ φ (0, x)) :=
  HasCompactSupport.of_support_subset_isCompact
    (hφ.hasCompactSupport.isCompact.image continuous_snd)
    fun x hx ↦ ⟨(0, x), subset_tsupport φ hx, rfl⟩

private lemma integrableOn_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) posHalf volume :=
  (integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn

private lemma integrableOn_deriv_x {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) posHalf volume :=
  (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn

private lemma integrableOn_bdd_mul {g ψ : ℝ × ℝ → ℝ} {C : ℝ}
    (hg_m : Measurable g) (hg_b : ∀ p, |g p| ≤ C) (hψ : IntegrableOn ψ posHalf volume) :
    IntegrableOn (fun p ↦ g p * ψ p) posHalf volume :=
  hψ.bdd_mul hg_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hg_b p)

private lemma measurable_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Measurable (kruzkovFlux f k) := by
  rw [show kruzkovFlux f k = fun v ↦ if k ≤ v then f v - f k else f k - f v from
    funext (kruzkovFlux_apply f k)]
  exact Measurable.ite measurableSet_Ici (hf.measurable.sub measurable_const)
    (measurable_const.sub hf.measurable)

private lemma locallyIntegrableOn_bdd_posHalf {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) {C : ℝ}
    (hg_b : ∀ p, |g p| ≤ C) : LocallyIntegrableOn g posHalf volume := fun p _ ↦
  ⟨Metric.closedBall p 1, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p zero_lt_one),
    Integrable.mono' (integrableOn_const (C :=
      max C 0) (isCompact_closedBall p 1).measure_lt_top.ne)
      hg_m.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact (hg_b q).trans (le_max_left _ _))⟩

private lemma exists_bound_continuousOn_Icc {f : ℝ → ℝ} (hf : Continuous f) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-B) B, |f y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -B) (b :=
    B)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ (Real.norm_eq_abs _ ▸ hM₀ y hy).trans
    (le_max_left _ _)⟩

private lemma exists_bound_smoothTest {ψ : ℝ × ℝ → ℝ} (hψ : IsSpacetimeTest ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ p : ℝ × ℝ, |ψ p| ≤ M) ∧
      (∀ p : ℝ × ℝ, |deriv (fun s ↦ ψ (s, p.2)) p.1| ≤ M) ∧
      (∀ p : ℝ × ℝ, |deriv (fun y ↦ ψ (p.1, y)) p.2| ≤ M) := by
  obtain ⟨M₀, hM₀⟩ := hψ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (hψ.contDiff.continuous.abs.add
      ((continuous_deriv_t hψ).abs.add (continuous_deriv_x hψ).abs)).continuousOn
  let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM0, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  all_goals
    by_cases hp : p ∈ tsupport ψ
    · have hb := hM₀ p hp
      rw [Real.norm_eq_abs, Pi.add_apply, Pi.add_apply, abs_of_nonneg (by positivity)] at hb
      linarith [abs_nonneg (ψ p), abs_nonneg (deriv (fun s ↦ ψ (s, p.2)) p.1),
        abs_nonneg (deriv (fun y ↦ ψ (p.1, y)) p.2), le_max_left M₀ 0]
    · have hd := deriv_eq_zero_of_notMem_tsupport_test hψ hp
      simp [eq_zero_of_notMem_tsupport hp, hd.1, hd.2, hM0]

private lemma integral_comp_affine_real (g : ℝ → ℝ) (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ y : ℝ, g (x₀ + r * y) = r⁻¹ * ∫ x : ℝ, g x := by
  have h1 : ∫ y : ℝ, g (x₀ + r * y) = |r⁻¹| * ∫ z : ℝ, g (x₀ + z) := by
    simpa [smul_eq_mul] using Measure.integral_comp_mul_left (fun z : ℝ ↦ g (x₀ + z)) r
  rw [h1, abs_of_pos (inv_pos.mpr hr), integral_add_left_eq_self g x₀]

private lemma integral_comp_affine_posHalf {G : ℝ × ℝ → ℝ} (x₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hG : IntegrableOn G posHalf volume)
    (hG_sc : IntegrableOn (fun q : ℝ × ℝ ↦ G (r * q.1, x₀ + r * q.2)) posHalf volume) :
    ∫ q in posHalf, G (r * q.1, x₀ + r * q.2) = r⁻¹ * (r⁻¹ * ∫ p in posHalf, G p) := by
  rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hG_sc, setIntegral_Ioi_prod_univ_eq_iterated_tx hG]
  simp_rw [fun t : ℝ ↦ integral_comp_affine_real (fun x ↦ G (r * t, x)) x₀ hr, integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun s ↦ ∫ x : ℝ, G (s, x)) 0 hr, mul_zero, smul_eq_mul]

private lemma integrable_comp_affine_indicator {g : ℝ → ℝ} (hg : LocallyIntegrable g volume)
    (x₀ : ℝ) {r R : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ ↦ (Metric.closedBall (0 : ℝ) R).indicator
      (fun z ↦ g (x₀ + r * z)) y) volume := by
  have hx : Integrable ((Metric.closedBall x₀ (r * R)).indicator g) volume :=
    (hg.integrableOn_isCompact (isCompact_closedBall x₀ (r * R))).integrable_indicator
      measurableSet_closedBall
  have h_add : Integrable (fun z : ℝ ↦ (Metric.closedBall x₀ (r * R)).indicator g (x₀ + z))
      volume := ((measurePreserving_add_left (volume : Measure ℝ) x₀).integrable_comp_emb
      (MeasurableEquiv.addLeft x₀).measurableEmbedding).mpr hx
  refine (h_add.comp_mul_left' hr.ne').congr (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
  have hmem : x₀ + r * y ∈ Metric.closedBall x₀ (r * R) ↔ y ∈ Metric.closedBall (0 : ℝ) R := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
      Real.norm_eq_abs, abs_mul, abs_of_pos hr]; exact mul_le_mul_iff_right₀ hr
  by_cases hy0 : y ∈ Metric.closedBall (0 : ℝ) R
  · rw [indicator_of_mem (hmem.mpr hy0), indicator_of_mem hy0]
  · rw [indicator_of_notMem (mt hmem.mp hy0), indicator_of_notMem hy0]

private lemma tendsto_integral_lebesgue_scale {h : ℝ → ℝ} (hh : LocallyIntegrable h volume)
    {x₀ : ℝ} (hleb : Tendsto (fun δ : ℝ ↦ ⨍ x in Metric.closedBall x₀ δ, ‖h x - h x₀‖ ∂volume)
      (𝓝[>] 0) (𝓝 0))
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    {r : ℕ → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_tend : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ y : ℝ, h (x₀ + r j * y) * ψ y) atTop (𝓝 (h x₀ * ∫ y : ℝ, ψ y)) := by
  obtain ⟨R₀, hR₀⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨Mψ0, hMψ0⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
  let Mψ : ℝ := max Mψ0 0; have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
  have hψ_bdd : ∀ y, |ψ y| ≤ Mψ := fun y ↦ by
    by_cases hy : y ∈ tsupport ψ
    · exact (Real.norm_eq_abs _ ▸ hMψ0 y hy).trans (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport hy, abs_zero]; exact hMψ_nn
  have hψ_out : ∀ y ∉ Metric.closedBall (0 : ℝ) R, ψ y = 0 := fun y hy ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      hy (Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hm))
  have hbound : ∀ j : ℕ, ‖(∫ y : ℝ, h (x₀ + r j * y) * ψ y) - h x₀ * ∫ y : ℝ, ψ y‖ ≤
      Mψ * (2 * R) * ⨍ x in Metric.closedBall x₀ (r j * R), ‖h x - h x₀‖ ∂volume := fun j ↦ by
    have hi1_ind := integrable_comp_affine_indicator hh x₀ (R := R) (hr_pos j)
    have hi1 : Integrable (fun y : ℝ ↦ h (x₀ + r j * y) * ψ y) volume := by
      have hprod : (fun y ↦ h (x₀ + r j * y) * ψ y) = fun y ↦
          ψ y * (Metric.closedBall (0 : ℝ) R).indicator (fun z ↦ h (x₀ + r j * z)) y := by
        ext y; by_cases hy : y ∈ Metric.closedBall (0 : ℝ) R
        · rw [indicator_of_mem hy, mul_comm]
        · rw [indicator_of_notMem hy, hψ_out y hy, zero_mul, mul_zero]
      rw [hprod]; exact hi1_ind.bdd_mul hψ_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd y)
    have hi2 := (hψ_cont.integrable_of_hasCompactSupport (μ := volume) hψ_cs).const_mul (h x₀)
    have hi_abs : IntegrableOn (fun y : ℝ ↦ |h (x₀ + r j * y) - h x₀|)
        (Metric.closedBall 0 R) volume := (integrable_indicator_iff measurableSet_closedBall).mp
      ((hi1_ind.sub (integrable_comp_affine_indicator (locallyIntegrable_const (h x₀))
        x₀ (R := R) (hr_pos j))).abs.congr (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall (0 : ℝ) R
        · simp [indicator_of_mem hy]
        · simp [indicator_of_notMem hy]))
    rw [← integral_const_mul, ← integral_sub hi1 hi2, Real.norm_eq_abs,
      show (fun y : ℝ ↦ h (x₀ + r j * y) * ψ y - h x₀ * ψ y) =
        (Metric.closedBall (0 : ℝ) R).indicator (fun y ↦ (h (x₀ + r j * y) - h x₀) * ψ y) by
        ext y; by_cases hy : y ∈ Metric.closedBall (0 : ℝ) R
        · rw [indicator_of_mem hy]; ring
        · rw [indicator_of_notMem hy, hψ_out y hy, mul_zero, mul_zero, sub_zero],
      integral_indicator measurableSet_closedBall]
    have hle1 : |∫ y in Metric.closedBall (0 : ℝ) R, (h (x₀ + r j * y) - h x₀) * ψ y| ≤
        Mψ * ∫ y in Metric.closedBall (0 : ℝ) R, |h (x₀ + r j * y) - h x₀| := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        (((hi1.sub hi2).abs.integrableOn).congr_fun
          (fun y _ ↦ by simp only [Pi.sub_apply, sub_mul]) measurableSet_closedBall)
        (hi_abs.const_mul Mψ) measurableSet_closedBall fun y _ ↦ ?_)
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ_bdd y) (abs_nonneg _)
    have hchg : ∫ y in Metric.closedBall (0 : ℝ) R, |h (x₀ + r j * y) - h x₀| =
        (r j)⁻¹ * ∫ x in Metric.closedBall x₀ (r j * R), |h x - h x₀| := by
      rw [← integral_indicator measurableSet_closedBall,
        ← integral_indicator measurableSet_closedBall,
        ← integral_comp_affine_real (fun x ↦ (Metric.closedBall x₀ (r j * R)).indicator
          (fun z ↦ |h z - h x₀|) x) x₀ (hr_pos j)]
      congr 1; ext y
      have hmem : x₀ + r j * y ∈ Metric.closedBall x₀ (r j * R) ↔
        y ∈ Metric.closedBall (0 : ℝ) R := by
        simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
          Real.norm_eq_abs, abs_mul, abs_of_pos (hr_pos j)]; exact mul_le_mul_iff_right₀ (hr_pos j)
      by_cases hy : y ∈ Metric.closedBall (0 : ℝ) R
      · rw [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mp hy)]
    have hvol : (volume.real (Metric.closedBall x₀ (r j * R))) = 2 * (r j * R) := by
      rw [Measure.real, Real.volume_closedBall,
        ENNReal.toReal_ofReal (mul_nonneg zero_le_two (mul_nonneg (hr_pos j).le hR_pos.le))]
    have havg : ∫ x in Metric.closedBall x₀ (r j * R), |h x - h x₀| =
        (2 * (r j * R)) * ⨍ x in Metric.closedBall x₀ (r j * R), ‖h x - h x₀‖ ∂volume := by
      rw [setAverage_eq, hvol, smul_eq_mul]
      have hne : (2 * (r j * R)) ≠ 0 := mul_ne_zero two_ne_zero (mul_pos (hr_pos j) hR_pos).ne'
      simp_rw [Real.norm_eq_abs]; rw [mul_inv_cancel_left₀ hne]
    calc |∫ y in Metric.closedBall (0 : ℝ) R, (h (x₀ + r j * y) - h x₀) * ψ y|
        ≤ Mψ * ∫ y in Metric.closedBall (0 : ℝ) R, |h (x₀ + r j * y) - h x₀| := hle1
      _ = Mψ * (2 * R) * ⨍ x in Metric.closedBall x₀ (r j * R), ‖h x - h x₀‖ ∂volume := by
          rw [hchg, havg]; have hrne : r j ≠ 0 := (hr_pos j).ne'; field_simp
  have ht0 : Tendsto (fun j ↦ Mψ * (2 * R) *
      ⨍ x in Metric.closedBall x₀ (r j * R), ‖h x - h x₀‖ ∂volume) atTop (𝓝 0) := by
    have hrR : Tendsto (fun j ↦ r j * R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hr_tend.mul_const R, Eventually.of_forall fun j ↦ mul_pos (hr_pos j) hR_pos⟩
    simpa using (hleb.comp hrR).const_mul (Mψ * (2 * R))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ht0)

end TraceHelpers

section WeakToBoundaryEntropy

private lemma exists_bounded_meas_rep {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) (B : ℝ) (hB : (eLpNorm g ∞ μ).toReal ≤ B) :
    ∃ g' : α → ℝ, Measurable g' ∧ (∀ x, |g' x| ≤ B) ∧ g' =ᵐ[μ] g := by
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg.trans hB
  let clamp : ℝ → ℝ := fun r ↦ max (-B) (min B r)
  let g' : α → ℝ := fun x ↦ clamp (hg.aestronglyMeasurable.mk g x)
  refine ⟨g', (measurable_const.max (measurable_const.min measurable_id)).comp
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    fun x ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  have hnorm : ∀ᵐ x ∂μ, |g x| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
    have h1 : ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by rwa [eLpNorm_exponent_top hg.aestronglyMeasurable]
    have h2 := ENNReal.toReal_mono hg.eLpNorm_lt_top.ne h1
    rw [toReal_eNorm, Real.norm_eq_abs] at h2; exact h2.trans hB
  filter_upwards [hg.aestronglyMeasurable.ae_eq_mk, hnorm] with x hx hbx
  have hbx' : |hg.aestronglyMeasurable.mk g x| ≤ B := hx ▸ hbx
  dsimp only [g', clamp]
  rw [min_eq_right (abs_le.mp hbx').2, max_eq_right (abs_le.mp hbx').1, hx]

private lemma satisfiesKruzkovEntropy1DOn_of_bdd_ae {f : ℝ → ℝ} (hf_cont : Continuous f)
    {B : ℝ} {u u' : ℝ → ℝ → ℝ} (hu_ent : SatisfiesKruzkovEntropy1DOn posHalf f (Function.uncurry u))
    (hu'_meas : Measurable (Function.uncurry u')) (hu'_bdd : ∀ t x, |u' t x| ≤ B)
    (hae : Function.uncurry u' =ᵐ[volume.restrict posHalf] Function.uncurry u) :
    SatisfiesKruzkovEntropy1DOn posHalf f (Function.uncurry u') := by
  obtain ⟨Mf, _, hMf⟩ := exists_bound_continuousOn_Icc hf_cont B
  refine satisfiesKruzkovEntropy1DOn_iff.mpr
    ⟨locallyIntegrableOn_bdd_posHalf hu'_meas (fun p ↦ hu'_bdd p.1 p.2),
      locallyIntegrableOn_bdd_posHalf (hf_cont.measurable.comp hu'_meas)
        (fun p ↦ hMf _ (abs_le.mp (hu'_bdd p.1 p.2))),
      fun k φ hφ ↦ ?_⟩
  have hcongr : ∫ p in posHalf,
      (|Function.uncurry u' p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (Function.uncurry u' p) * deriv (fun y ↦ φ (p.1, y)) p.2) =
      ∫ p in posHalf,
      (|Function.uncurry u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (Function.uncurry u p) * deriv (fun y ↦ φ (p.1, y)) p.2) :=
    integral_congr_ae (hae.mono fun p hp ↦ by dsimp only; rw [hp])
  change 0 ≤ ∫ p in posHalf, (|Function.uncurry u' p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
    kruzkovFlux f k (Function.uncurry u' p) * deriv (fun y ↦ φ (p.1, y)) p.2)
  rw [hcongr]; exact hu_ent.entropy_ineq k hφ

private lemma scaleTest_isSpacetimeTest (x₀ : ℝ) {r : ℝ} (hr : r ≠ 0) {Ψ : ℝ × ℝ → ℝ}
    (hΨ : IsSpacetimeTest Ψ) :
    IsSpacetimeTest (fun p : ℝ × ℝ ↦ Ψ (p.1 / r, (p.2 - x₀) / r)) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 / r, (p.2 - x₀) / r), invFun := fun q ↦ (r * q.1, x₀ + r * q.2)
      left_inv := fun p ↦ by ext <;> [exact mul_div_cancel₀ _ hr; simp [mul_div_cancel₀ _ hr]]
      right_inv := fun q ↦ by
        ext <;> [exact mul_div_cancel_left₀ _ hr; simp [mul_div_cancel_left₀ _ hr]]
      continuous_toFun :=
        (continuous_fst.div_const r).prodMk ((continuous_snd.sub continuous_const).div_const r)
      continuous_invFun := (continuous_const.mul continuous_fst).prodMk
        (continuous_const.add (continuous_const.mul continuous_snd)) }
  exact isSpacetimeTest_iff.mpr ⟨hΨ.contDiff.comp
    ((contDiff_fst.div_const r).prodMk ((contDiff_snd.sub contDiff_const).div_const r)),
    HasCompactSupport.of_support_subset_isCompact
      (hΨ.hasCompactSupport.isCompact.image e.symm.continuous)
      fun p hp ↦ ⟨e p, subset_tsupport Ψ hp, e.left_inv p⟩⟩

private lemma scaleTest_tsupport_subset (x₀ r : ℝ) {Ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : tsupport Ψ ⊆ U) :
    tsupport (fun p : ℝ × ℝ ↦ Ψ (p.1 / r, (p.2 - x₀) / r)) ⊆
      (fun p : ℝ × ℝ ↦ (p.1 / r, (p.2 - x₀) / r)) ⁻¹' U := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / r, (p.2 - x₀) / r)
  have hf_cont : Continuous f :=
    (continuous_fst.div_const r).prodMk ((continuous_snd.sub continuous_const).div_const r)
  have hsub : Function.support (fun p : ℝ × ℝ ↦ Ψ (f p)) ⊆ f ⁻¹' tsupport Ψ :=
    fun _ hp ↦ subset_tsupport Ψ hp
  exact (closure_minimal hsub ((isClosed_tsupport Ψ).preimage hf_cont)).trans (preimage_mono hU)

private lemma scaleTest_deriv_t (x₀ r : ℝ) {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) (p : ℝ × ℝ) :
    deriv (fun s ↦ Ψ (s / r, (p.2 - x₀) / r)) p.1 =
      r⁻¹ * deriv (fun s ↦ Ψ (s, (p.2 - x₀) / r)) (p.1 / r) := by
  have hdΨ := ((contDiff_one_of_infty hΨ.contDiff).differentiable one_ne_zero
    (p.1 / r, (p.2 - x₀) / r)).hasFDerivAt
  have harg : HasDerivAt (fun s : ℝ ↦ (s, (p.2 - x₀) / r)) ((1 : ℝ), (0 : ℝ)) (p.1 / r) := by
    simpa using ((hasDerivAt_id (p.1 / r)).hasFDerivAt.prodMk
      (hasDerivAt_const (p.1 / r) ((p.2 - x₀) / r)).hasFDerivAt).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ Ψ (s, (p.2 - x₀) / r))
      (deriv (fun s ↦ Ψ (s, (p.2 - x₀) / r)) (p.1 / r)) (p.1 / r) :=
    (hdΨ.comp_hasDerivAt (p.1 / r) harg).deriv ▸ hdΨ.comp_hasDerivAt (p.1 / r) harg
  have hc := h1.comp p.1 ((hasDerivAt_id p.1).div_const r)
  rw [one_div, mul_comm] at hc; exact hc.deriv

private lemma scaleTest_deriv_x (x₀ r : ℝ) {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) (p : ℝ × ℝ) :
    deriv (fun y ↦ Ψ (p.1 / r, (y - x₀) / r)) p.2 =
      r⁻¹ * deriv (fun y ↦ Ψ (p.1 / r, y)) ((p.2 - x₀) / r) := by
  have hdΨ := ((contDiff_one_of_infty hΨ.contDiff).differentiable one_ne_zero
    (p.1 / r, (p.2 - x₀) / r)).hasFDerivAt
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1 / r, y)) ((0 : ℝ), (1 : ℝ)) ((p.2 - x₀) / r) := by
    simpa using ((hasDerivAt_const ((p.2 - x₀) / r) (p.1 / r)).hasFDerivAt.prodMk
      (hasDerivAt_id ((p.2 - x₀) / r)).hasFDerivAt).hasDerivAt
  have h1 : HasDerivAt (fun y ↦ Ψ (p.1 / r, y))
      (deriv (fun y ↦ Ψ (p.1 / r, y)) ((p.2 - x₀) / r)) ((p.2 - x₀) / r) :=
    (hdΨ.comp_hasDerivAt ((p.2 - x₀) / r) harg).deriv ▸
      hdΨ.comp_hasDerivAt ((p.2 - x₀) / r) harg
  have hc := h1.comp p.2 (((hasDerivAt_id p.2).sub_const x₀).div_const r)
  rw [one_div, mul_comm] at hc; exact hc.deriv

private lemma integral_scale_pair_eq {A B_fn : ℝ → ℝ} (hA_cont : Continuous A)
    (hB_cont : Continuous B_fn) {B : ℝ} {u' : ℝ → ℝ →
      ℝ} (hu_meas : Measurable (Function.uncurry u'))
    (hu_bdd : ∀ t x, |u' t x| ≤ B) (x₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) :
    r⁻¹ * ∫ p in posHalf,
        (A (u' p.1 p.2) * deriv (fun s ↦ Ψ (s / r, (p.2 - x₀) / r)) p.1 +
          B_fn (u' p.1 p.2) * deriv (fun y ↦ Ψ (p.1 / r, (y - x₀) / r)) p.2) =
      ∫ q in posHalf,
        (A (u' (r * q.1) (x₀ + r * q.2)) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
          B_fn (u' (r * q.1) (x₀ + r * q.2)) * deriv (fun y ↦ Ψ (q.1, y)) q.2) := by
  obtain ⟨MA, _, hMA⟩ := exists_bound_continuousOn_Icc hA_cont B
  obtain ⟨MB, _, hMB⟩ := exists_bound_continuousOn_Icc hB_cont B
  let φ : ℝ × ℝ → ℝ := fun p ↦ Ψ (p.1 / r, (p.2 - x₀) / r)
  have hφ := scaleTest_isSpacetimeTest x₀ hr.ne' hΨ
  have hv_meas : Measurable (fun q : ℝ × ℝ ↦ u' (r * q.1) (x₀ + r * q.2)) :=
    hu_meas.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))).measurable
  let G : ℝ × ℝ → ℝ := fun p ↦
    A (u' p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      B_fn (u' p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2
  have hG_int : IntegrableOn G posHalf volume :=
    (integrableOn_bdd_mul (hA_cont.measurable.comp hu_meas)
      (fun p ↦ hMA _ (abs_le.mp (hu_bdd p.1 p.2))) (integrableOn_deriv_t hφ)).add
      (integrableOn_bdd_mul (hB_cont.measurable.comp hu_meas)
        (fun p ↦ hMB _ (abs_le.mp (hu_bdd p.1 p.2))) (integrableOn_deriv_x hφ))
  have hG_sc_int : IntegrableOn (fun q : ℝ × ℝ ↦ G (r * q.1, x₀ + r * q.2)) posHalf volume := by
    have hAm : Measurable (fun q : ℝ × ℝ ↦ A (u' (r * q.1) (x₀ + r * q.2))) :=
      hA_cont.measurable.comp hv_meas
    have hBm : Measurable (fun q : ℝ × ℝ ↦ B_fn (u' (r * q.1) (x₀ + r * q.2))) :=
      hB_cont.measurable.comp hv_meas
    have hi1 := integrableOn_bdd_mul hAm
      (fun q ↦ hMA _ (abs_le.mp (hu_bdd (r * q.1) (x₀ + r * q.2))))
      ((integrableOn_deriv_t hΨ).const_mul r⁻¹)
    have hi2 := integrableOn_bdd_mul hBm
      (fun q ↦ hMB _ (abs_le.mp (hu_bdd (r * q.1) (x₀ + r * q.2))))
      ((integrableOn_deriv_x hΨ).const_mul r⁻¹)
    refine (hi1.add hi2).congr_fun (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
    dsimp only [Pi.add_apply, G, φ]
    rw [scaleTest_deriv_t x₀ r hΨ (r * q.1, x₀ + r * q.2),
      scaleTest_deriv_x x₀ r hΨ (r * q.1, x₀ + r * q.2),
      mul_div_cancel_left₀ _ hr.ne', add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
  have hsc := integral_comp_affine_posHalf x₀ hr hG_int hG_sc_int
  have h_eq : r * ∫ q in posHalf, G (r * q.1, x₀ + r * q.2) =
      ∫ q in posHalf,
        (A (u' (r * q.1) (x₀ + r * q.2)) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
          B_fn (u' (r * q.1) (x₀ + r * q.2)) * deriv (fun y ↦ Ψ (q.1, y)) q.2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
    dsimp only [G, φ]
    rw [scaleTest_deriv_t x₀ r hΨ (r * q.1, x₀ + r * q.2),
      scaleTest_deriv_x x₀ r hΨ (r * q.1, x₀ + r * q.2),
      mul_div_cancel_left₀ _ hr.ne', add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
    have hrne := hr.ne'; field_simp
  change r⁻¹ * ∫ p in posHalf, G p = _
  rw [← h_eq, hsc]; have hrne := hr.ne'; field_simp

private lemma satisfiesKruzkovEntropy1DOn_scale {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    {u' : ℝ → ℝ → ℝ} (hu_ent : SatisfiesKruzkovEntropy1DOn posHalf f (Function.uncurry u'))
    (hu_meas : Measurable (Function.uncurry u')) (hu_bdd : ∀ t x, |u' t x| ≤ B)
    (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    SatisfiesKruzkovEntropy1DOn posHalf f
      (Function.uncurry fun t x ↦ u' (r * t) (x₀ + r * x)) := by
  obtain ⟨Mf, _, hMf⟩ := exists_bound_continuousOn_Icc hf_cont B
  let v : ℝ → ℝ → ℝ := fun t x ↦ u' (r * t) (x₀ + r * x)
  have hv_meas : Measurable (Function.uncurry v) :=
    hu_meas.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))).measurable
  refine satisfiesKruzkovEntropy1DOn_iff.mpr
    ⟨locallyIntegrableOn_bdd_posHalf hv_meas (fun p ↦ hu_bdd (r * p.1) (x₀ + r * p.2)),
      locallyIntegrableOn_bdd_posHalf (hf_cont.measurable.comp hv_meas)
        (fun p ↦ hMf _ (abs_le.mp (hu_bdd (r * p.1) (x₀ + r * p.2)))),
      fun k ψ hψ ↦ ?_⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ ψ (p.1 / r, (p.2 - x₀) / r)
  have hψ_test := IsSpacetimeTest.of_isSmoothCompactTestOn hψ.isSmoothCompactTestOn
  have hφ_ts : tsupport φ ⊆ posHalf :=
    (scaleTest_tsupport_subset x₀ r hψ.isSmoothCompactTestOn.tsupport_subset).trans
      fun p hp ↦ ⟨(div_pos_iff_of_pos_right hr).mp hp.1, trivial⟩
  have hφ : IsNonnegSmoothCompactTestOn posHalf φ :=
    (isNonnegSpacetimeTest_iff.mpr ⟨scaleTest_isSpacetimeTest x₀ hr.ne' hψ_test,
      fun p ↦ hψ.nonneg _⟩).isNonnegSmoothCompactTestOn hφ_ts
  have hsc := integral_scale_pair_eq (continuous_id.sub (continuous_const (y := k))).abs
    (continuous_kruzkovFlux hf_cont k) hu_meas hu_bdd x₀ hr hψ_test
  have hineq := mul_nonneg (inv_nonneg.mpr hr.le) (hu_ent.entropy_ineq k hφ)
  simpa only [Function.uncurry, φ] using hsc ▸ hineq

private lemma abs_kruzkovFlux_sub_le_Icc {f : ℝ → ℝ} {B : ℝ} {L_f : ℝ≥0}
    (hfL : LipschitzOnWith L_f f (Icc (-B) B)) (k : ℝ)
    {a b : ℝ} (ha : a ∈ Icc (-B) B) (hb : b ∈ Icc (-B) B) :
    |kruzkovFlux f k a - kruzkovFlux f k b| ≤ (L_f : ℝ) * |a - b| := by
  have hL : ∀ x ∈ Icc (-B) B, ∀ y ∈ Icc (-B) B, |f x - f y| ≤ (L_f : ℝ) * |x - y| :=
    fun x hx y hy ↦ by simpa [Real.dist_eq] using hfL.dist_le_mul x hx y hy
  rw [kruzkovFlux_apply, kruzkovFlux_apply]
  by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b
  · simp only [hka, hkb, ↓reduceIte, show f a - f k - (f b - f k) =
    f a - f b by ring]; exact hL a ha b hb
  · simp only [hka, hkb, ↓reduceIte]
    have hk : k ∈ Icc (-B) B := ⟨hb.1.trans (not_le.mp hkb).le, hka.trans ha.2⟩
    have h1 := hL a ha k hk; have h2 := hL b hb k hk
    rw [abs_of_nonneg (sub_nonneg.mpr hka)] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp hkb).le), neg_sub] at h2
    calc |(f a - f k) - (f k - f b)| = |(f a - f k) + (f b - f k)| := by ring_nf
      _ ≤ |f a - f k| + |f b - f k| := abs_add_le _ _
      _ ≤ (L_f : ℝ) * (a - k) + (L_f : ℝ) * (k - b) := add_le_add h1 h2
      _ = (L_f : ℝ) * (a - b) := by ring
      _ ≤ (L_f : ℝ) * |a - b| := mul_le_mul_of_nonneg_left (le_abs_self _) L_f.coe_nonneg
  · simp only [hka, hkb, ↓reduceIte]
    have hk : k ∈ Icc (-B) B := ⟨ha.1.trans (not_le.mp hka).le, hkb.trans hb.2⟩
    have h1 := hL a ha k hk; have h2 := hL b hb k hk
    rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp hka).le), neg_sub] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr hkb)] at h2
    calc |(f k - f a) - (f b - f k)| = |(f k - f a) + (f k - f b)| := by ring_nf
      _ ≤ |f k - f a| + |f k - f b| := abs_add_le _ _
      _ ≤ (L_f : ℝ) * (k - a) + (L_f : ℝ) * (b - k) := by
          rw [abs_sub_comm (f k) (f a), abs_sub_comm (f k) (f b)]; exact add_le_add h1 h2
      _ = (L_f : ℝ) * (b - a) := by ring
      _ ≤ (L_f : ℝ) * |a - b| := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) L_f.coe_nonneg
  · simp only [hka, hkb, ↓reduceIte, show f k - f a - (f k - f b) = -(f a - f b) by ring, abs_neg]
    exact hL a ha b hb

private lemma tendsto_l1loc_pair {A B_fn : ℝ → ℝ} (hA_cont : Continuous A)
    (hB_cont : Continuous B_fn) {B : ℝ} (hB : 0 ≤ B) {K_AB : ℝ≥0}
    (hA_lip : ∀ a ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B, |A a - A b| ≤ (K_AB : ℝ) * |a - b|)
    (hB_lip : ∀ a ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B, |B_fn a - B_fn b| ≤ (K_AB : ℝ) * |a - b|)
    {v : ℕ → ℝ → ℝ → ℝ} (hv_meas : ∀ m, Measurable (Function.uncurry (v m)))
    (hv_bdd : ∀ m t x, |v m t x| ≤ B)
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde))
    (hu_bdd : ∀ t x, |u_tilde t x| ≤ B)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ posHalf →
      Tendsto (fun m ↦ ∫ p in K, |v m p.1 p.2 - u_tilde p.1 p.2|) atTop (𝓝 0))
    {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) :
    Tendsto (fun m ↦ ∫ q in posHalf,
      (A (v m q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
        B_fn (v m q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2))
      atTop
      (𝓝 (∫ q in posHalf,
        (A (u_tilde q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
          B_fn (u_tilde q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2))) := by
  obtain ⟨M₀, hM₀⟩ := hΨ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R₀ : ℝ := max M₀ 1; have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M_Ψ, hM_Ψ_nn, _, hdt_b, hdx_b⟩ := exists_bound_smoothTest hΨ
  have hvan : ∀ q : ℝ × ℝ, q ∉ Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀ →
      deriv (fun s ↦ Ψ (s, q.2)) q.1 = 0 ∧ deriv (fun y ↦ Ψ (q.1, y)) q.2 = 0 := fun q hq ↦
    deriv_eq_zero_of_notMem_tsupport_test hΨ fun hm ↦ hq (by
      have hb := Metric.closedBall_subset_closedBall (le_max_left M₀ 1) (hM₀ hm)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hb
      exact ⟨abs_le.mp ((le_max_left _ _).trans hb), abs_le.mp ((le_max_right _ _).trans hb)⟩)
  obtain ⟨MA, _, hMA⟩ := exists_bound_continuousOn_Icc hA_cont B
  obtain ⟨MB, _, hMB⟩ := exists_bound_continuousOn_Icc hB_cont B
  have hint_m : ∀ m, IntegrableOn (fun q : ℝ × ℝ ↦
      A (v m q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
        B_fn (v m q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2) posHalf volume := fun m ↦
    (integrableOn_bdd_mul (hA_cont.measurable.comp (hv_meas m))
      (fun q ↦ hMA _ (abs_le.mp (hv_bdd m q.1 q.2))) (integrableOn_deriv_t hΨ)).add
      (integrableOn_bdd_mul (hB_cont.measurable.comp (hv_meas m))
        (fun q ↦ hMB _ (abs_le.mp (hv_bdd m q.1 q.2))) (integrableOn_deriv_x hΨ))
  have hint_u : IntegrableOn (fun q : ℝ × ℝ ↦
      A (u_tilde q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
        B_fn (u_tilde q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2) posHalf volume :=
    (integrableOn_bdd_mul (hA_cont.measurable.comp hu_meas)
      (fun q ↦ hMA _ (abs_le.mp (hu_bdd q.1 q.2))) (integrableOn_deriv_t hΨ)).add
      (integrableOn_bdd_mul (hB_cont.measurable.comp hu_meas)
        (fun q ↦ hMB _ (abs_le.mp (hu_bdd q.1 q.2))) (integrableOn_deriv_x hΨ))
  rw [Metric.tendsto_atTop]; intro ε hε
  let C₀ : ℝ := 2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1) * (2 * R₀) + 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  let δ : ℝ := min (R₀ / 2) (ε / (4 * C₀))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let K_strip : Set (ℝ × ℝ) := Ioo (0 : ℝ) δ ×ˢ Icc (-R₀) R₀
  let K_comp : Set (ℝ × ℝ) := Icc δ R₀ ×ˢ Icc (-R₀) R₀
  have hK_strip_m : MeasurableSet K_strip := measurableSet_Ioo.prod measurableSet_Icc
  have hK_comp_m : MeasurableSet K_comp := measurableSet_Icc.prod measurableSet_Icc
  have hK_comp_c : IsCompact K_comp := isCompact_Icc.prod isCompact_Icc
  have hK_comp_sub : K_comp ⊆ posHalf := fun q hq ↦ ⟨lt_of_lt_of_le hδ_pos hq.1.1, trivial⟩
  have hK_strip_sub : K_strip ⊆ posHalf := fun q hq ↦ ⟨hq.1.1, trivial⟩
  let CK : ℝ := 2 * (K_AB : ℝ) * M_Ψ + 1; have hCK_pos : 0 < CK := by dsimp only [CK]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hl1 K_comp hK_comp_c hK_comp_sub)
    (ε / (2 * CK)) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  let diff : ℝ × ℝ → ℝ := fun q ↦
    (A (v m q.1 q.2) - A (u_tilde q.1 q.2)) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
      (B_fn (v m q.1 q.2) - B_fn (u_tilde q.1 q.2)) * deriv (fun y ↦ Ψ (q.1, y)) q.2
  have hdiff_int : IntegrableOn diff posHalf volume := ((hint_m m).sub hint_u).congr_fun
    (fun q _ ↦ by dsimp only [Pi.sub_apply, diff]; ring) (measurableSet_Ioi.prod MeasurableSet.univ)
  have hsub_eq : (∫ q in posHalf,
      (A (v m q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
        B_fn (v m q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2)) -
      (∫ q in posHalf,
      (A (u_tilde q.1 q.2) * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
        B_fn (u_tilde q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2)) =
      (∫ q in K_strip, diff q) + (∫ q in K_comp, diff q) := by
    rw [← integral_sub (hint_m m) hint_u,
      show ∫ q in posHalf, _ = ∫ q in posHalf, diff q from
        setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
          fun q _ ↦ by dsimp only [Pi.sub_apply, diff]; ring,
      ← setIntegral_union (Set.disjoint_left.mpr fun q (h1 : q ∈ K_strip) (h2 : q ∈ K_comp) ↦
        h1.1.2.not_ge h2.1.1) hK_comp_m (hdiff_int.mono_set hK_strip_sub)
        (hdiff_int.mono_set hK_comp_sub),
      ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      ← integral_indicator (hK_strip_m.union hK_comp_m)]
    congr 1; ext q
    by_cases hq1 : q ∈ posHalf
    · by_cases hq2 : q ∈ K_strip ∪ K_comp
      · rw [indicator_of_mem hq1, indicator_of_mem hq2]
      · have hq_out : q ∉ Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀ := fun hbox ↦ hq2 (by
          rcases lt_or_ge q.1 δ with hlt | hge
          · exact Or.inl ⟨⟨hq1.1, hlt⟩, hbox.2⟩
          · exact Or.inr ⟨⟨hge, hbox.1.2⟩, hbox.2⟩)
        obtain ⟨ht0, hx0⟩ := hvan q hq_out
        rw [indicator_of_mem hq1, indicator_of_notMem hq2]; simp [diff, ht0, hx0]
    · have hq2 : q ∉ K_strip ∪ K_comp := fun hmem ↦
        hq1 (hmem.elim (fun hs ↦ hK_strip_sub hs) (fun hc ↦ hK_comp_sub hc))
      rw [indicator_of_notMem hq1, indicator_of_notMem hq2]
  have hpt_bound : ∀ q : ℝ × ℝ, |diff q| ≤
      2 * (K_AB : ℝ) * M_Ψ * |v m q.1 q.2 - u_tilde q.1 q.2| := fun q ↦ by
    have hA_d := hA_lip _ (abs_le.mp (hv_bdd m q.1 q.2)) _ (abs_le.mp (hu_bdd q.1 q.2))
    have hB_d := hB_lip _ (abs_le.mp (hv_bdd m q.1 q.2)) _ (abs_le.mp (hu_bdd q.1 q.2))
    dsimp only [diff]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul hA_d (hdt_b q) (abs_nonneg _) (by positivity),
      mul_le_mul hB_d (hdx_b q) (abs_nonneg _) (by positivity)]
  have hstrip_le : |∫ q in K_strip, diff q| ≤ ε / 4 := by
    have hstrip_fin : volume K_strip ≠ ⊤ := by
      dsimp only [K_strip]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hstrip_vol : (volume K_strip).toReal = δ * (2 * R₀) := by
      dsimp only [K_strip]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc,
        sub_zero, sub_neg_eq_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le,
        ENNReal.toReal_ofReal (by linarith)]; ring
    have hconst_bound : ∀ q ∈ K_strip, |diff q| ≤
        2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1) := fun q _ ↦ by
      have hv_u : |v m q.1 q.2 - u_tilde q.1 q.2| ≤ 2 * B + 1 := by
        linarith [abs_sub (v m q.1 q.2) (u_tilde q.1 q.2), hv_bdd m q.1 q.2, hu_bdd q.1 q.2]
      calc |diff q| ≤ 2 * (K_AB : ℝ) * M_Ψ * |v m q.1 q.2 - u_tilde q.1 q.2| := hpt_bound q
        _ ≤ 2 * (K_AB : ℝ) * M_Ψ * (2 * B + 1) := mul_le_mul_of_nonneg_left hv_u (by positivity)
        _ ≤ 2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1) := by
            have h1 : M_Ψ ≤ M_Ψ + 1 := by linarith
            nlinarith [K_AB.coe_nonneg, hB, hM_Ψ_nn]
    calc |∫ q in K_strip, diff q| ≤ ∫ q in K_strip, |diff q| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in K_strip, (2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1)) :=
          setIntegral_mono_on (hdiff_int.mono_set hK_strip_sub).abs
            (integrableOn_const (C := 2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1)) hstrip_fin)
            hK_strip_m hconst_bound
      _ = (2 * (K_AB : ℝ) * (2 * B + 1) * (M_Ψ + 1) * (2 * R₀)) * δ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hstrip_vol]; ring
      _ ≤ C₀ * δ := mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith) hδ_pos.le
      _ ≤ C₀ * (ε / (4 * C₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀_pos.le
      _ = ε / 4 := by field_simp
  have hcomp_lt : |∫ q in K_comp, diff q| < ε / 2 := by
    have hint_abs : IntegrableOn (fun q : ℝ × ℝ ↦ |v m q.1 q.2 - u_tilde q.1 q.2|) K_comp
        volume := Integrable.mono' (integrableOn_const (C := 2 * B) hK_comp_c.measure_lt_top.ne)
      ((hv_meas m).sub hu_meas).norm.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (v m q.1 q.2) (u_tilde q.1 q.2), hv_bdd m q.1 q.2, hu_bdd q.1 q.2])
    have hm_lt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hm_lt
    calc |∫ q in K_comp, diff q| ≤ ∫ q in K_comp, |diff q| := abs_integral_le_integral_abs
      _ ≤ ∫ q in K_comp, (2 * (K_AB : ℝ) * M_Ψ) * |v m q.1 q.2 - u_tilde q.1 q.2| :=
          setIntegral_mono_on (hdiff_int.mono_set hK_comp_sub).abs
            (hint_abs.const_mul _) hK_comp_m fun q _ ↦ hpt_bound q
      _ = (2 * (K_AB : ℝ) * M_Ψ) * ∫ q in K_comp, |v m q.1 q.2 - u_tilde q.1 q.2| :=
          integral_const_mul _ _
      _ ≤ CK * ∫ q in K_comp, |v m q.1 q.2 - u_tilde q.1 q.2| :=
          mul_le_mul_of_nonneg_right (by dsimp only [CK]; linarith)
            (integral_nonneg fun _ ↦ abs_nonneg _)
      _ < CK * (ε / (2 * CK)) := mul_lt_mul_of_pos_left hm_lt hCK_pos
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, hsub_eq]; linarith [abs_add_le (∫ q in K_strip, diff q) (∫ q in K_comp, diff q)]

private lemma zeroDissipation_ent_extend_rat {f : ℝ → ℝ} (hf_cont : Continuous f)
    {B : ℝ} {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ_supp : σ (Icc (-B) B)ᶜ = 0)
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde))
    (hu_bdd : ∀ t x, |u_tilde t x| ≤ B) (q : ℕ → ℚ) (hq_surj : Function.Surjective q)
    (hent_rat : ∀ (n : ℕ) (Ψ : ℝ × ℝ → ℝ), IsSpacetimeTest Ψ →
      (∫ p in posHalf,
        (|u_tilde p.1 p.2 - (q n : ℝ)| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
          kruzkovFlux f (q n : ℝ) (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
        (∫ y : ℝ, |y - (q n : ℝ)| ∂σ) * ∫ x : ℝ, Ψ (0, x) = 0)
    (k : ℝ) {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) :
    (∫ p in posHalf,
      (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
        kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
      (∫ y : ℝ, |y - k| ∂σ) * ∫ x : ℝ, Ψ (0, x) = 0 := by
  have hrat_seq : ∀ m : ℕ, ∃ n : ℕ, |(q n : ℝ) - k| < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨r₀, hr1, hr2⟩ :=
      exists_rat_btwn (by linarith : k - 1 / ((m : ℝ) + 1) < k + 1 / ((m : ℝ) + 1))
    obtain ⟨n, hn⟩ := hq_surj r₀
    rw [← hn] at hr1 hr2
    exact ⟨n, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose n_seq hn_seq using hrat_seq
  let km : ℕ → ℝ := fun m ↦ (q (n_seq m) : ℝ)
  have hkm_b : ∀ m, |km m| ≤ |k| + 1 := fun m ↦ by
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one (by positivity) |>.mpr (by linarith)
    have h2 : |km m| ≤ |km m - k| + |k| := by simpa using abs_sub_le (km m) k 0
    linarith [hn_seq m]
  have hkm_tend : Tendsto km atTop (𝓝 k) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [Real.norm_eq_abs]; exact (hn_seq m).le)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  obtain ⟨Mf_B, _, hMf_B⟩ := exists_bound_continuousOn_Icc hf_cont B
  obtain ⟨Mf_k, _, hMf_k⟩ := exists_bound_continuousOn_Icc hf_cont (|k| + 1)
  have hdt := integrableOn_deriv_t hΨ; have hdx := integrableOn_deriv_x hΨ
  have hlim_st : Tendsto (fun m ↦ ∫ p in posHalf,
      (|u_tilde p.1 p.2 - km m| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
        kruzkovFlux f (km m) (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) atTop
      (𝓝 (∫ p in posHalf,
        (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
          kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p ↦ (B + |k| + 1) * |deriv (fun s ↦ Ψ (s, p.2)) p.1| +
        (Mf_B + Mf_k) * |deriv (fun y ↦ Ψ (p.1, y)) p.2|)
      (fun m ↦ (((continuous_abs.measurable.comp (hu_meas.sub measurable_const)).mul
        (continuous_deriv_t hΨ).measurable).add
        (((measurable_kruzkovFlux hf_cont (km m)).comp hu_meas).mul
          (continuous_deriv_x hΨ).measurable)).aestronglyMeasurable)
      ((hdt.abs.const_mul _).add (hdx.abs.const_mul _))
        (fun m ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_right
            ((abs_sub (u_tilde p.1 p.2) (km m)).trans (by linarith [hu_bdd p.1 p.2, hkm_b m]))
            (abs_nonneg _)
        · rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hfv : |f (u_tilde p.1 p.2) - f (km m)| ≤ Mf_B + Mf_k :=
            (abs_sub _ _).trans (add_le_add (hMf_B _ (abs_le.mp (hu_bdd p.1 p.2)))
              (hMf_k _ (abs_le.mp (hkm_b m))))
          rw [kruzkovFlux_apply]; split_ifs
          · exact hfv
          · rwa [abs_sub_comm])
      (Filter.Eventually.of_forall fun p ↦ by
        have h1 := ((hkm_tend.const_sub (u_tilde p.1 p.2)).abs).mul_const
          (deriv (fun s ↦ Ψ (s, p.2)) p.1)
        have h2 : Tendsto (fun m ↦ kruzkovFlux f (km m) (u_tilde p.1 p.2) *
            deriv (fun y ↦ Ψ (p.1, y)) p.2) atTop
            (𝓝 (kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) := by
          simp_rw [kruzkovFlux_comm f _ (u_tilde p.1 p.2)]
          exact (((continuous_kruzkovFlux hf_cont (u_tilde p.1 p.2)).tendsto k).comp
            hkm_tend).mul_const _
        exact h1.add h2)
  have hσ_ae : ∀ᵐ y ∂σ, |y| ≤ B := (ae_iff.mpr hσ_supp).mono fun y hy ↦ abs_le.mpr hy
  have hlim_init : Tendsto (fun m ↦ ∫ y : ℝ, |y - km m| ∂σ) atTop (𝓝 (∫ y : ℝ, |y - k| ∂σ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B + |k| + 1)
      (fun m ↦ (continuous_id.sub continuous_const).abs.aestronglyMeasurable)
      (integrable_const _) (fun m ↦ hσ_ae.mono fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub y (km m)).trans (by linarith [hkm_b m]))
      (Filter.Eventually.of_forall fun y ↦ (hkm_tend.const_sub y).abs)
  have ht0 : Tendsto (fun m : ℕ ↦ (∫ p in posHalf,
      (|u_tilde p.1 p.2 - km m| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
        kruzkovFlux f (km m) (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
      (∫ y : ℝ, |y - km m| ∂σ) * ∫ x : ℝ, Ψ (0, x)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ (hent_rat (n_seq m) Ψ hΨ).symm)
  exact tendsto_nhds_unique (hlim_st.add (hlim_init.mul_const (∫ x : ℝ, Ψ (0, x)))) ht0

private lemma isDirac_ae_on_Ioo
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_gn : GenuinelyNonlinear f)
    {B : ℝ} (hB : 0 ≤ B) {u₀' : ℝ → ℝ} (hu₀_meas : Measurable u₀') (hu₀_bdd : ∀ x, |u₀' x| ≤ B)
    {u' : ℝ → ℝ → ℝ} (hu'_meas : Measurable (Function.uncurry u')) (hu'_bdd : ∀ t x, |u' t x| ≤ B)
    (hu'_weak : IsWeakCauchySolution f u₀' u')
    (hu'_ent : SatisfiesKruzkovEntropy1DOn posHalf f (Function.uncurry u'))
    {ν : ℝ → Measure ℝ} (hν : IsBoundedYoungMeasure volume ν B)
    (hν_bary : ∀ᵐ x ∂volume, youngPairing (ν x) id = u₀' x)
    {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α) (hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1)
    (htrace : ∀ (k : ℝ) (h : ℝ → ℝ), Integrable h volume →
      Tendsto (fun ε : ℝ ↦ ∫ p in posHalf, (ε⁻¹ * deriv α (p.1 / ε)) * |u' p.1 p.2 - k| * h p.2)
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * h x)))
    (hbdry : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsNonnegSpacetimeTest Φ →
      0 ≤ (∫ p in posHalf, (|u' p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u' p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        ∫ x : ℝ, youngPairing (ν x) (fun y ↦ |y - k|) * Φ (0, x))
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    ∀ᵐ x₀ ∂volume.restrict (Ioo (-R₀) R₀), ν x₀ = Measure.dirac (u₀' x₀) := by
  let q : ℕ → ℚ := fun n ↦ (Encodable.decode₂ ℚ n).getD 0
  have hq_surj : Function.Surjective q := fun r ↦ ⟨Encodable.encode r, by
    simp [q, Encodable.decode₂_encode]⟩
  choose μ hμ_fin hμ_neg hμ_zero hμ_rep using fun n : ℕ ↦
    exists_entropyDefectMeasure_on_box hf_lip.continuous hu'_meas hu'_bdd hν hbdry
      hα_cd hα_d_nn hα0 hα1 hα_ts htrace hR₀ (q n : ℝ)
  obtain ⟨r, _, hr_pos, hr_tend, hμ_scale⟩ :=
    exists_seq_scaling_tendsto_measure_div_zero R₀ μ hμ_fin
  have hu₀_loc : LocallyIntegrable u₀' volume := (memLp_top_of_bound hu₀_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu₀_bdd x)
    ).locallyIntegrable le_top
  have hleb_u₀ := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hu₀_loc
  have hν_loc : ∀ n : ℕ, LocallyIntegrable (fun x ↦ youngPairing (ν x) (fun y ↦ |y - (q n : ℝ)|))
      volume := fun n ↦ ((hν.ae_memLp_top_youngPairing ((continuous_id.sub continuous_const).abs)
      ).2.1).locallyIntegrable le_top
  have hleb_ν : ∀ᵐ x₀ ∂volume, ∀ n : ℕ,
      Tendsto (fun δ : ℝ ↦ ⨍ x in Metric.closedBall x₀ δ,
        ‖youngPairing (ν x) (fun y ↦ |y - (q n : ℝ)|) -
          youngPairing (ν x₀) (fun y ↦ |y - (q n : ℝ)|)‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    ae_all_iff.mpr fun n ↦
      IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume (hν_loc n)
  obtain ⟨L_f, hfL⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -B) (b := B))
  have hfL' : ∀ a ∈ Icc (-B) B, ∀ b ∈ Icc (-B) B, |f a - f b| ≤ (L_f : ℝ) * |a - b| :=
    fun a ha b hb ↦ by simpa [Real.dist_eq] using hfL.dist_le_mul a ha b hb
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hν.ae_measure_compl_Icc_eq_zero,
    ae_restrict_of_ae hν_bary, hμ_scale, ae_restrict_of_ae hleb_u₀,
    ae_restrict_of_ae hleb_ν] with x₀ hx₀ hx₀_supp hx₀_bary hx₀_μ hx₀_leb_u₀ hx₀_leb_ν
  have : IsProbabilityMeasure (ν x₀) := hν.isYoungMeasure.isProbabilityMeasure x₀
  let v : ℕ → ℝ → ℝ → ℝ := fun j t x ↦ u' (r j * t) (x₀ + r j * x)
  have hv_meas : ∀ j, Measurable (Function.uncurry (v j)) := fun j ↦
    hu'_meas.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.add (continuous_const.mul continuous_snd))).measurable
  have hv_bdd : ∀ j t x, |v j t x| ≤ B := fun j t x ↦ hu'_bdd (r j * t) (x₀ + r j * x)
  obtain ⟨φ, u_tilde, hφ_strict, hu_tilde_meas, hu_tilde_bdd, hl1, _⟩ :=
    exists_subseq_tendsto_l1loc_of_interiorEntropy hf_lip.continuous hf_gn hB hv_meas
      (fun j ↦ Filter.Eventually.of_forall fun p ↦ hv_bdd j p.1 p.2)
      (fun j ↦ satisfiesKruzkovEntropy1DOn_scale hf_lip.continuous hu'_ent hu'_meas hu'_bdd
        x₀ (hr_pos j))
  let K_f : ℝ≥0 := max 1 L_f
  have hK_f_1 : (1 : ℝ) ≤ K_f := NNReal.coe_le_coe.mpr (le_max_left 1 L_f)
  have hK_f_L : (L_f : ℝ) ≤ K_f := NNReal.coe_le_coe.mpr (le_max_right 1 L_f)
  have hweak_tilde : ∀ Ψ : ℝ × ℝ → ℝ, IsSpacetimeTest Ψ →
      (∫ p in posHalf,
        (u_tilde p.1 p.2 * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
          f (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
        u₀' x₀ * ∫ x : ℝ, Ψ (0, x) = 0 := fun Ψ hΨ ↦ by
    have h_eq_j : ∀ j : ℕ,
        (∫ p in posHalf,
          (v j p.1 p.2 * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
            f (v j p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
          ∫ y : ℝ, u₀' (x₀ + r j * y) * Ψ (0, y) = 0 := fun j ↦ by
      let Φ_j : ℝ × ℝ → ℝ := fun p ↦ Ψ (p.1 / r j, (p.2 - x₀) / r j)
      have h1 := integral_scale_pair_eq continuous_id hf_lip.continuous hu'_meas hu'_bdd x₀
        (hr_pos j) hΨ
      dsimp only [id] at h1
      have h2 : (r j)⁻¹ * ∫ x : ℝ, u₀' x * Φ_j (0, x) = ∫ y : ℝ, u₀' (x₀ + r j * y) * Ψ (0, y) := by
        rw [← integral_comp_affine_real (fun x ↦ u₀' x * Φ_j (0, x)) x₀ (hr_pos j)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [Φ_j]; rw [zero_div, add_sub_cancel_left, mul_div_cancel_left₀ _ (hr_pos j).ne']
      rw [← h1, ← h2, ← mul_add, hu'_weak.weak_eq (scaleTest_isSpacetimeTest x₀ (hr_pos j).ne' hΨ),
        mul_zero]
    have hlim1 := tendsto_l1loc_pair continuous_id hf_lip.continuous hB (K_AB := K_f)
      (fun a _ b _ ↦ by simp only [id]; exact le_mul_of_one_le_left (abs_nonneg _) hK_f_1)
      (fun a ha b hb ↦ (hfL' a ha b hb).trans (mul_le_mul_of_nonneg_right hK_f_L (abs_nonneg _)))
      (fun m ↦ hv_meas (φ m)) (fun m ↦ hv_bdd (φ m)) hu_tilde_meas hu_tilde_bdd hl1 hΨ
    have hlim2 := (tendsto_integral_lebesgue_scale hu₀_loc hx₀_leb_u₀
      (slice_zero_cont hΨ) (slice_zero_cs hΨ) hr_pos hr_tend).comp hφ_strict.tendsto_atTop
    have ht0 : Tendsto (fun m : ℕ ↦
        (∫ p in posHalf, (v (φ m) p.1 p.2 * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
          f (v (φ m) p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
          ∫ y : ℝ, u₀' (x₀ + r (φ m) * y) * Ψ (0, y)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m ↦ (h_eq_j (φ m)).symm)
    exact tendsto_nhds_unique (hlim1.add hlim2) ht0
  have hent_rat : ∀ (n : ℕ) (Ψ : ℝ × ℝ → ℝ), IsSpacetimeTest Ψ →
      (∫ p in posHalf,
        (|u_tilde p.1 p.2 - (q n : ℝ)| * deriv (fun s ↦ Ψ (s, p.2)) p.1 +
          kruzkovFlux f (q n : ℝ) (u_tilde p.1 p.2) * deriv (fun y ↦ Ψ (p.1, y)) p.2)) +
        (∫ y : ℝ, |y - (q n : ℝ)| ∂(ν x₀)) * ∫ x : ℝ, Ψ (0, x) = 0 := fun n Ψ hΨ ↦ by
    let k : ℝ := (q n : ℝ)
    obtain ⟨M_Ψ, hM_Ψ⟩ := hΨ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let N_Ψ : ℕ := Nat.ceil (max M_Ψ 0) + 1
    have hN_gt : M_Ψ < N_Ψ := lt_of_le_of_lt ((le_max_left _ _).trans (Nat.le_ceil _))
      (by exact_mod_cast Nat.lt_succ_self _)
    have hΨ_box : tsupport Ψ ⊆ Ioo (-(N_Ψ : ℝ)) N_Ψ ×ˢ Ioo (-(N_Ψ : ℝ)) N_Ψ := fun p hp ↦ by
      have hb := hM_Ψ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hb
      exact ⟨abs_lt.mp ((le_max_left _ _).trans_lt (hb.trans_lt hN_gt)),
        abs_lt.mp ((le_max_right _ _).trans_lt (hb.trans_lt hN_gt))⟩
    obtain ⟨C_Ψ, _, hC_Ψ, _, _⟩ := exists_bound_smoothTest hΨ
    let δ_R : ℝ := min 1 (min (R₀ + x₀) (R₀ - x₀))
    have hδ_R_pos : 0 < δ_R :=
      lt_min zero_lt_one (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
    have hev_small : ∀ᶠ j in atTop, r j * (N_Ψ : ℝ) < δ_R :=
      (tendsto_order.mp (by simpa using hr_tend.mul_const (N_Ψ : ℝ))).2 δ_R hδ_R_pos
    have hts_box : ∀ j, r j * (N_Ψ : ℝ) < δ_R →
        tsupport (fun p : ℝ × ℝ ↦ Ψ (p.1 / r j, (p.2 - x₀) / r j)) ⊆
          Ioo (-1 : ℝ) 1 ×ˢ Ioo (-R₀) R₀ := fun j hj ↦
      (scaleTest_tsupport_subset x₀ (r j) hΨ_box).trans fun p hp ↦ by
        have hp1 : |p.1 / r j| < N_Ψ := abs_lt.mpr hp.1
        have hp2 : |(p.2 - x₀) / r j| < N_Ψ := abs_lt.mpr hp.2
        rw [abs_div, abs_of_pos (hr_pos j), div_lt_iff₀ (hr_pos j)] at hp1 hp2
        have h1 : |p.1| < 1 := by linarith [hj.trans_le (min_le_left 1 (min (R₀ + x₀) (R₀ - x₀)))]
        have h2 : |p.2 - x₀| < min (R₀ + x₀) (R₀ - x₀) := by
          linarith [hj.trans_le (min_le_right 1 (min (R₀ + x₀) (R₀ - x₀)))]
        exact ⟨abs_lt.mp h1, ⟨by linarith [(abs_lt.mp h2).1, min_le_left (R₀ + x₀) (R₀ - x₀)],
          by linarith [(abs_lt.mp h2).2, min_le_right (R₀ + x₀) (R₀ - x₀)]⟩⟩
    have h_eq_ev : ∀ᶠ j in atTop,
        (∫ q in posHalf,
          (|v j q.1 q.2 - k| * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
            kruzkovFlux f k (v j q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2)) +
          ∫ y : ℝ, youngPairing (ν (x₀ + r j * y)) (fun z ↦ |z - k|) * Ψ (0, y) =
          (∫ p : ℝ × ℝ, Ψ (p.1 / r j, (p.2 - x₀) / r j) ∂(μ n)) / r j := by
      filter_upwards [hev_small] with j hj
      let Φ_j : ℝ × ℝ → ℝ := fun p ↦ Ψ (p.1 / r j, (p.2 - x₀) / r j)
      have hrep := hμ_rep n Φ_j (scaleTest_isSpacetimeTest x₀ (hr_pos j).ne' hΨ) (hts_box j hj)
      have h1 := integral_scale_pair_eq (A := fun y : ℝ ↦ |y - k|)
        (continuous_id.sub (continuous_const (y := k))).abs
        (continuous_kruzkovFlux hf_lip.continuous k) hu'_meas hu'_bdd x₀ (hr_pos j) hΨ
      have h2 : (r j)⁻¹ * ∫ x : ℝ, youngPairing (ν x) (fun z ↦ |z - k|) * Φ_j (0, x) =
          ∫ y : ℝ, youngPairing (ν (x₀ + r j * y)) (fun z ↦ |z - k|) * Ψ (0, y) := by
        rw [← integral_comp_affine_real
          (fun x ↦ youngPairing (ν x) (fun z ↦ |z - k|) * Φ_j (0, x)) x₀ (hr_pos j)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [Φ_j]; rw [zero_div, add_sub_cancel_left, mul_div_cancel_left₀ _ (hr_pos j).ne']
      rw [← h1, ← h2, ← mul_add, hrep, inv_mul_eq_div]
    have h_rhs_zero : Tendsto (fun j ↦ (∫ p : ℝ × ℝ, Ψ (p.1 / r j, (p.2 - x₀) / r j) ∂(μ n)) /
        r j) atTop (𝓝 0) := by
      have hbound : ∀ᶠ j in atTop,
          ‖(∫ p : ℝ × ℝ, Ψ (p.1 / r j, (p.2 - x₀) / r j) ∂(μ n)) / r j‖ ≤
            C_Ψ * ((μ n (Ioo (0 : ℝ) (r j * ((N_Ψ : ℝ) + 1)) ×ˢ
              Metric.ball x₀ (r j * ((N_Ψ : ℝ) + 1)))).toReal / r j) := by
        filter_upwards [hev_small] with j hj
        let Φ_j : ℝ × ℝ → ℝ := fun p ↦ Ψ (p.1 / r j, (p.2 - x₀) / r j)
        let B_j : Set (ℝ × ℝ) := Ioo (0 : ℝ) (r j * ((N_Ψ : ℝ) + 1)) ×ˢ
          Metric.ball x₀ (r j * ((N_Ψ : ℝ) + 1))
        have hB_m : MeasurableSet B_j := measurableSet_Ioo.prod measurableSet_ball
        have hΦ_ind : (fun p : ℝ × ℝ ↦ Φ_j p) =ᵐ[μ n] fun p ↦ B_j.indicator Φ_j p := by
          filter_upwards [compl_mem_ae_iff.mpr (hμ_neg n),
            compl_mem_ae_iff.mpr (hμ_zero n)] with p hp1 hp2
          by_cases hmem : p ∈ B_j
          · rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem hmem]
            by_cases hts : p ∈ tsupport Φ_j
            · have hbox := hts_box j hj hts
              have hbox' := scaleTest_tsupport_subset x₀ (r j) hΨ_box hts
              have hp_t : p.1 < r j * ((N_Ψ : ℝ) + 1) := by
                have h1 := (div_lt_iff₀ (hr_pos j)).mp hbox'.1.2; nlinarith [hr_pos j]
              have hp_x : p.2 ∈ Metric.ball x₀ (r j * ((N_Ψ : ℝ) + 1)) := by
                rw [Metric.mem_ball, Real.dist_eq]
                have h2 := abs_lt.mpr hbox'.2
                rw [abs_div, abs_of_pos (hr_pos j), div_lt_iff₀ (hr_pos j)] at h2
                nlinarith [hr_pos j]
              rcases lt_trichotomy p.1 0 with hlt | heq | hgt
              · exact absurd (show p ∈ Iio (0 : ℝ) ×ˢ Ioo (-R₀ - 1) (R₀ + 1) from
                  ⟨hlt, ⟨by linarith [hbox.2.1], by linarith [hbox.2.2]⟩⟩) hp1
              · exact absurd (show p ∈ ({(0 : ℝ)} ×ˢ Icc (-R₀) R₀) from
                  ⟨heq, ⟨hbox.2.1.le, hbox.2.2.le⟩⟩) hp2
              · exact absurd (show p ∈ B_j from ⟨⟨hgt, hp_t⟩, hp_x⟩) hmem
            · exact eq_zero_of_notMem_tsupport hts
        have hΦ_test := scaleTest_isSpacetimeTest x₀ (hr_pos j).ne' hΨ
        have hint_Φ : Integrable Φ_j (μ n) :=
          hΦ_test.contDiff.continuous.integrable_of_hasCompactSupport hΦ_test.hasCompactSupport
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hr_pos j), ← mul_div_assoc,
          div_le_div_iff_of_pos_right (hr_pos j), integral_congr_ae hΦ_ind, integral_indicator hB_m]
        have hle_B : |∫ p in B_j, Φ_j p ∂(μ n)| ≤ (μ n B_j).toReal * C_Ψ := by
          have := abs_integral_le_integral_abs.trans (setIntegral_mono_on
            hint_Φ.integrableOn.abs (integrableOn_const (measure_ne_top (μ n) B_j)) hB_m
            fun p _ ↦ hC_Ψ _)
          rwa [setIntegral_const, smul_eq_mul, Measure.real] at this
        simpa [mul_comm] using hle_B
      have h0 := (hx₀_μ n N_Ψ N_Ψ).const_mul C_Ψ; rw [mul_zero] at h0
      exact squeeze_zero_norm' hbound h0
    have hlim1 := tendsto_l1loc_pair (A := fun y : ℝ ↦ |y - k|)
      (continuous_id.sub (continuous_const (y := k))).abs
      (continuous_kruzkovFlux hf_lip.continuous k) hB (K_AB := K_f)
      (fun a _ b _ ↦ by
        have := abs_abs_sub_abs_le_abs_sub (a - k) (b - k)
        rw [sub_sub_sub_cancel_right] at this
        exact this.trans (le_mul_of_one_le_left (abs_nonneg _) hK_f_1))
      (fun a ha b hb ↦ (abs_kruzkovFlux_sub_le_Icc hfL k ha hb).trans
        (mul_le_mul_of_nonneg_right hK_f_L (abs_nonneg _)))
      (fun m ↦ hv_meas (φ m)) (fun m ↦ hv_bdd (φ m)) hu_tilde_meas hu_tilde_bdd hl1 hΨ
    have hlim2 := (tendsto_integral_lebesgue_scale (hν_loc n) (hx₀_leb_ν n)
      (slice_zero_cont hΨ) (slice_zero_cs hΨ) hr_pos hr_tend).comp hφ_strict.tendsto_atTop
    have ht0 : Tendsto (fun m : ℕ ↦ (∫ q in posHalf,
        (|v (φ m) q.1 q.2 - k| * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
          kruzkovFlux f k (v (φ m) q.1 q.2) * deriv (fun y ↦ Ψ (q.1, y)) q.2)) +
        ∫ y : ℝ, youngPairing (ν (x₀ + r (φ m) * y)) (fun z ↦ |z - k|) * Ψ (0, y)) atTop (𝓝 0) :=
      (h_rhs_zero.comp hφ_strict.tendsto_atTop).congr'
        ((hφ_strict.tendsto_atTop.eventually h_eq_ev).mono fun m hm ↦ hm.symm)
    have h_lhs := tendsto_nhds_unique (hlim1.add hlim2) ht0
    simpa only [youngPairing_apply] using h_lhs
  exact isDirac_of_zeroDissipation_constTrace hf_lip hB hx₀_supp
    (by rw [← hx₀_bary, youngPairing_apply]; rfl) hu_tilde_meas hu_tilde_bdd hweak_tilde
    fun k Ψ hΨ ↦ zeroDissipation_ent_extend_rat hf_lip.continuous hx₀_supp hu_tilde_meas
      hu_tilde_bdd q hq_surj hent_rat k hΨ

/-- **Global Boundary Trace from Interior Entropy**: any bounded weak Cauchy solution of
$\partial_t u + \partial_x (f(u)) = 0$ with $u_0 \in L^\infty(\mathbb{R})$ satisfying the
interior Kružkov entropy inequalities on $(0, \infty) \times \mathbb{R}$ for a locally Lipschitz,
genuinely nonlinear scalar flux $f$ is a global boundary Kružkov entropy solution. -/
theorem isBoundaryEntropySolution_of_isWeakCauchy_interiorEntropy
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_gn : GenuinelyNonlinear f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu_weak : IsWeakCauchySolution f u₀ u)
    (hu_ent : TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) f
      (Function.uncurry u)) :
    IsBoundaryEntropySolution f u₀ u := by
  let B : ℝ := max (eLpNorm u₀ ∞ volume).toReal
    (eLpNorm (Function.uncurry u) ∞ (volume.restrict posHalf)).toReal
  have hB : 0 ≤ B := le_max_of_le_left ENNReal.toReal_nonneg
  obtain ⟨u₀', hu₀'_meas, hu₀'_bdd, hu₀'_ae⟩ := exists_bounded_meas_rep hu₀ B (le_max_left _ _)
  obtain ⟨g', hg'_meas, hg'_bdd, hg'_ae⟩ :=
    exists_bounded_meas_rep hu_weak.memLp_top B (le_max_right _ _)
  let u' : ℝ → ℝ → ℝ := Function.curry g'
  have hu'_meas : Measurable (Function.uncurry u') := hg'_meas
  have hu'_bdd : ∀ t x, |u' t x| ≤ B := fun t x ↦ hg'_bdd (t, x)
  have hu'_ae : Function.uncurry u' =ᵐ[volume.restrict posHalf] Function.uncurry u := hg'_ae
  have hu₀'_mem : MemLp u₀' ∞ volume := memLp_top_of_bound hu₀'_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu₀'_bdd x)
  have hu'_weak : IsWeakCauchySolution f u₀' u' := hu_weak.congr_ae hu₀'_ae.symm hu'_ae.symm
  have hu'_ent : SatisfiesKruzkovEntropy1DOn posHalf f (Function.uncurry u') :=
    satisfiesKruzkovEntropy1DOn_of_bdd_ae hf_lip.continuous hu_ent hu'_meas hu'_bdd hu'_ae
  obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, _, hα_ts⟩ := MeasureTheory.exists_smooth_ramp
  obtain ⟨ν, hν_young, hν_bary, hν_trace, hν_bdry⟩ := exists_initialYoungMeasure_trace
    hf_lip.continuous hu₀'_mem hu'_weak hu'_ent hB hu'_meas hu'_bdd hu₀'_bdd
    hα_cd hα_d_nn hα0 hα1 hα_ts
  have hν_dirac_Ioo : ∀ n : ℕ, ∀ᵐ x₀ ∂volume.restrict (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)),
      ν x₀ = Measure.dirac (u₀' x₀) := fun n ↦
    isDirac_ae_on_Ioo hf_lip hf_gn hB hu₀'_meas hu₀'_bdd hu'_meas hu'_bdd hu'_weak hu'_ent
      hν_young hν_bary hα_cd hα_d_nn hα0 hα1 hα_ts
      (fun k ↦ hν_trace (fun y ↦ |y - k|) (continuous_id.sub continuous_const).abs)
      hν_bdry (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hν_dirac : ∀ᵐ x ∂volume, ν x = Measure.dirac (u₀' x) := by
    let N : Set ℝ := {x : ℝ | ν x ≠ Measure.dirac (u₀' x)}
    have hcov : N = ⋃ n : ℕ, N ∩ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hbd : |x| < (n : ℝ) + 1 := hn.trans (lt_add_one (n : ℝ))
      exact ⟨n, hx, (abs_lt.mp hbd).1, (abs_lt.mp hbd).2⟩
    refine ae_iff.mpr ?_; change volume N = 0; rw [hcov]
    exact measure_iUnion_null fun n ↦ by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp (hν_dirac_Ioo n)
  exact (isBoundaryEntropySolution_of_initialYoungMeasure_dirac hu₀'_mem
    hu'_weak.memLp_top hu'_weak.locallyIntegrableOn_flux hν_dirac hν_bdry).congr_ae
    hu₀'_ae hu'_ae

end WeakToBoundaryEntropy

end PaperLib.ScalarConservation
