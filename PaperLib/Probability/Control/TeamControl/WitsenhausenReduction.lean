/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witsenhausen's Static Reduction and Shifted Gaussian Tightness

This module establishes the measure-theoretic change-of-variables and tightness foundations for
sequential $N$-stage ($N \ge 2$) Gaussian-observation stochastic teams:

1. **Gaussian Shift Likelihood Ratio and 1D Girsanov Identity**: defines `gaussianShiftRatio`,
   proves its strict positivity, continuity, compact-box lower bound, exact Gaussian density
   factorization `gaussianPDFReal_sub_eq_mul_gaussianShiftRatio`, and 1D shifted Lebesgue-Gaussian
   `lintegral` identity `lintegral_gaussianReal_add_left`.
2. **Product-Measure Coordinate Shifts and Quantitative Tightness**: proves the single-coordinate
   product-measure shift formula `lintegral_pi_update_add_gaussianReal` and the shifted Gaussian
   marginal tightness criterion `isTightMeasureSet_map_of_shifted_sq_lintegral_bdd`.
3. **Causal Shear Factorization and Full/Downstream Static Reduction**: defines `m2ActionVal`,
   `m2Actions`, `shearStep`, and `shearFrom`, proving the stage-$r$ partial/full static reduction
   identity `lintegral_shearFrom_eq` and the full dynamic-to-static reduction
   `lintegral_m2Actions_eq_static`.

## Main declarations

In `namespace PaperLib.ProbabilityTheory`:

* `gaussianShiftRatio`, `gaussianShiftRatio_apply`, `gaussianShiftRatio_pos`,
  `continuous_gaussianShiftRatio`, `exp_neg_le_gaussianShiftRatio`,
  `gaussianPDFReal_sub_eq_mul_gaussianShiftRatio`, `lintegral_gaussianReal_add_left`.
* `lintegral_pi_update_add_gaussianReal`, `isTightMeasureSet_map_of_shifted_sq_lintegral_bdd`.
* `m2ActionVal`, `m2Actions`, `shearStep`, `shearFrom`, `lintegral_shearFrom_eq`,
  `lintegral_m2Actions_eq_static`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gaussian Shift Likelihood Ratio and 1D Girsanov Identity -/

/-- Exact Radon--Nikodym likelihood ratio $\exp((y^2 - (y - m)^2) / (2R))$ of the shifted Gaussian
law $\mathcal{N}(m, R)$ with respect to $\mathcal{N}(0, R)$ at observation $y \in \mathbb{R}$. -/
@[expose] def gaussianShiftRatio (R y m : ℝ) : ℝ :=
  Real.exp ((y ^ 2 - (y - m) ^ 2) / (2 * R))

/-- Pointwise evaluation of `gaussianShiftRatio`. -/
@[simp]
theorem gaussianShiftRatio_apply (R y m : ℝ) :
    gaussianShiftRatio R y m = Real.exp ((y ^ 2 - (y - m) ^ 2) / (2 * R)) :=
  rfl

/-- `gaussianShiftRatio R y m` is strictly positive everywhere. -/
theorem gaussianShiftRatio_pos (R y m : ℝ) : 0 < gaussianShiftRatio R y m :=
  Real.exp_pos _

/-- Joint continuity of `(y, m) ↦ gaussianShiftRatio R y m`. -/
theorem continuous_gaussianShiftRatio (R : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianShiftRatio R p.1 p.2) := by
  unfold gaussianShiftRatio
  fun_prop

/-- Uniform positive lower bound on `gaussianShiftRatio R y m` when `|y| ≤ Y` and `|m| ≤ M`. -/
theorem exp_neg_le_gaussianShiftRatio {R Y M y m : ℝ} (hR : 0 < R)
    (hy : |y| ≤ Y) (hm : |m| ≤ M) :
    Real.exp (-(2 * Y * M + M ^ 2) / (2 * R)) ≤ gaussianShiftRatio R y m := by
  rw [gaussianShiftRatio_apply]
  apply Real.exp_le_exp.mpr
  have hY0 : 0 ≤ Y := (abs_nonneg y).trans hy
  have hym : -(Y * M) ≤ y * m := by
    have h1 : -(|y| * |m|) ≤ y * m := by
      rw [← abs_mul]
      exact neg_abs_le (y * m)
    have h2 : |y| * |m| ≤ Y * M := mul_le_mul hy hm (abs_nonneg m) hY0
    linarith
  have hm_sq : m ^ 2 ≤ M ^ 2 := by
    have h1 : |m| ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg m]) hm
    rwa [sq_abs] at h1
  have hexp_alg : y ^ 2 - (y - m) ^ 2 = 2 * (y * m) - m ^ 2 := by ring
  have hnum : -(2 * Y * M + M ^ 2) ≤ y ^ 2 - (y - m) ^ 2 := by
    linarith [sq_nonneg m]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Pointwise factorization of the zero-mean Gaussian density at `y - m` as the density at `y`
multiplied by `gaussianShiftRatio R y m`. -/
theorem gaussianPDFReal_sub_eq_mul_gaussianShiftRatio {R : ℝ} (hR : 0 < R) (y m : ℝ) :
    gaussianPDFReal 0 ⟨R, hR.le⟩ (y - m) =
      gaussianPDFReal 0 ⟨R, hR.le⟩ y * gaussianShiftRatio R y m := by
  set v : ℝ≥0 := ⟨R, hR.le⟩
  have hvR : (v : ℝ) = R := rfl
  rw [gaussianPDFReal_def 0 v, gaussianShiftRatio_apply]
  simp only [hvR, sub_zero]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  have h2R : (2 * R : ℝ) ≠ 0 := by positivity
  field_simp [h2R]
  ring

/-- One-dimensional Gaussian Girsanov `lintegral` identity: shifting $z \sim \mathcal{N}(0, R)$ by
a constant $m \in \mathbb{R}$ weights $\mathcal{N}(0, R)$ by `gaussianShiftRatio R y m`. -/
theorem lintegral_gaussianReal_add_left {R : ℝ} (hR : 0 < R) (m : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (m + z) ∂gaussianReal 0 ⟨R, hR.le⟩ =
      ∫⁻ y, ENNReal.ofReal (gaussianShiftRatio R y m) * f y ∂gaussianReal 0 ⟨R, hR.le⟩ := by
  set v : ℝ≥0 := ⟨R, hR.le⟩
  have hv : v ≠ 0 := by
    intro h0
    have hR0 : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    linarith [show (v : ℝ) = R from rfl]
  have hmeas_pdf : Measurable (gaussianPDF 0 v) := measurable_gaussianPDF 0 v
  have hmeas_rat : Measurable (fun y : ℝ ↦ ENNReal.ofReal (gaussianShiftRatio R y m)) :=
    (continuous_gaussianShiftRatio R |>.comp (continuous_id.prodMk continuous_const)).measurable
      |>.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas_pdf.aemeasurable (g := fun z ↦ f (m + z))
      (hf.comp (measurable_const_add m)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hmeas_pdf.aemeasurable
      (g := fun y ↦ ENNReal.ofReal (gaussianShiftRatio R y m) * f y)
      (hmeas_rat.mul hf).aemeasurable]
  simp only [Pi.mul_apply]
  let g : ℝ → ℝ≥0∞ := fun y ↦ gaussianPDF 0 v (y - m) * f y
  calc
    ∫⁻ z, gaussianPDF 0 v z * f (m + z) ∂volume
      = ∫⁻ z, g (m + z) ∂volume := by
        refine lintegral_congr fun z ↦ ?_
        simp only [g, add_sub_cancel_left]
    _ = ∫⁻ y, g y ∂volume := lintegral_add_left_eq_self g m
    _ = ∫⁻ y, gaussianPDF 0 v y *
        (ENNReal.ofReal (gaussianShiftRatio R y m) * f y) ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        simp only [g, gaussianPDF_def]
        rw [gaussianPDFReal_sub_eq_mul_gaussianShiftRatio hR y m,
          ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v y), mul_assoc]

/-! ### 2. Product-Measure Coordinate Shifts and Quantitative Tightness -/

private def piSplitMeasurableEquiv {N : ℕ} (k : Fin N) :
    (Fin N → ℝ) ≃ᵐ ℝ × ({j : Fin N // j ≠ k} → ℝ) where
  toEquiv := Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)
  measurable_toFun :=
    (measurable_pi_apply k).prodMk
      (Measurable.of_eval fun j : {j : Fin N // j ≠ k} ↦ measurable_pi_apply j.1)
  measurable_invFun := Measurable.of_eval fun j : Fin N ↦ by
    by_cases hj : j = k
    · subst hj
      have hfst : (fun p : ℝ × ({l : Fin N // l ≠ j} → ℝ) ↦
          (Equiv.piSplitAt j (fun _ : Fin N ↦ ℝ)).symm p j) = Prod.fst := by
        ext p
        simp
      rw [hfst]
      exact measurable_fst
    · have hsnd : (fun p : ℝ × ({l : Fin N // l ≠ k} → ℝ) ↦
          (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm p j) = fun p ↦ p.2 ⟨j, hj⟩ := by
        ext p
        simp [hj]
      rw [hsnd]
      exact (measurable_pi_apply (⟨j, hj⟩ : {l : Fin N // l ≠ k})).comp measurable_snd

private theorem measurePreserving_piSplitAt {N : ℕ} (k : Fin N) (ν : Fin N → Measure ℝ)
    [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (piSplitMeasurableEquiv k) (Measure.pi ν)
      ((ν k).prod (Measure.pi fun j : {j : Fin N // j ≠ k} ↦ ν j.1)) := by
  let e := (piSplitMeasurableEquiv k).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun A _ ↦ ?_).symm⟩
  have hpre :
      e ⁻¹' Set.univ.pi A = (A k) ×ˢ Set.univ.pi (fun j : {j : Fin N // j ≠ k} ↦ A j.1) := by
    ext ⟨x, rest⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    refine ⟨fun h ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨hx, hr⟩ j ↦ ?_⟩
    · have hk := h k
      change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm (x, rest) k ∈ A k at hk
      simpa using hk
    · have hj := h j.1
      change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm (x, rest) j.1 ∈ A j.1 at hj
      simpa [j.2] using hj
    · change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm (x, rest) j ∈ A j
      by_cases hjk : j = k
      · subst hjk; simpa using hx
      · simpa [hjk] using hr ⟨j, hjk⟩
  rw [MeasurableEquiv.map_apply, hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ j : {j : Fin N // j ≠ k}, ν j.1 (A j.1) = ∏ j ∈ Finset.univ.erase k, ν j (A j) :=
    Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod, mul_comm, Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)]

private theorem piSplitMeasurableEquiv_symm_apply_self {N : ℕ} (k : Fin N)
    (z : ℝ) (w : {j : Fin N // j ≠ k} → ℝ) :
    (piSplitMeasurableEquiv k).symm (z, w) k = z := by
  change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm (z, w) k = z
  simp

private theorem piSplitMeasurableEquiv_symm_apply_ne {N : ℕ} (k : Fin N)
    (z : ℝ) (w : {j : Fin N // j ≠ k} → ℝ) {j : Fin N} (hj : j ≠ k) :
    (piSplitMeasurableEquiv k).symm (z, w) j = w ⟨j, hj⟩ := by
  change (Equiv.piSplitAt k (fun _ : Fin N ↦ ℝ)).symm (z, w) j = w ⟨j, hj⟩
  simp [hj]

private theorem piSplitMeasurableEquiv_symm_update {N : ℕ} (k : Fin N)
    (z t : ℝ) (w : {j : Fin N // j ≠ k} → ℝ) :
    Function.update ((piSplitMeasurableEquiv k).symm (z, w)) k t =
      (piSplitMeasurableEquiv k).symm (t, w) := by
  ext j
  by_cases hj : j = k
  · subst hj
    rw [Function.update_self, piSplitMeasurableEquiv_symm_apply_self]
  · rw [Function.update_of_ne hj, piSplitMeasurableEquiv_symm_apply_ne k z w hj,
      piSplitMeasurableEquiv_symm_apply_ne k t w hj]

/-- Single-coordinate shift `lintegral` identity on a finite product probability space when
coordinate `k` has law $\mathcal{N}(0, R)$ ($R > 0$) and the shift `s` does not depend on
coordinate `k`. -/
theorem lintegral_pi_update_add_gaussianReal {N : ℕ} (μ : Fin N → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (k : Fin N) {R : ℝ} (hR : 0 < R)
    (hμk : μ k = gaussianReal 0 ⟨R, hR.le⟩)
    {s : (Fin N → ℝ) → ℝ} (hs_meas : Measurable s)
    (hs_indep : ∀ w z, s (Function.update w k z) = s w)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (Function.update w k (s w + w k)) ∂Measure.pi μ =
      ∫⁻ y, ENNReal.ofReal (gaussianShiftRatio R (y k) (s y)) * F y ∂Measure.pi μ := by
  let me := piSplitMeasurableEquiv k
  let νRest := Measure.pi (fun j : {j : Fin N // j ≠ k} ↦ μ j.1)
  have hmp : MeasurePreserving me (Measure.pi μ) ((μ k).prod νRest) :=
    measurePreserving_piSplitAt k μ
  have hmp_symm : MeasurePreserving me.symm ((μ k).prod νRest) (Measure.pi μ) :=
    hmp.symm me
  have hupd_meas : Measurable (fun w : Fin N → ℝ ↦ Function.update w k (s w + w k)) := by
    refine Measurable.of_eval fun j : Fin N ↦ ?_
    by_cases hj : j = k
    · subst hj
      have heq : (fun w : Fin N → ℝ ↦ Function.update w j (s w + w j) j) =
          fun w ↦ s w + w j := by
        ext w
        simp
      rw [heq]
      exact hs_meas.add (measurable_pi_apply j)
    · have heq : (fun w : Fin N → ℝ ↦ Function.update w k (s w + w k) j) = fun w ↦ w j := by
        ext w
        simp [hj]
      rw [heq]
      exact measurable_pi_apply j
  have hrat_meas : Measurable (fun y : Fin N → ℝ ↦
      ENNReal.ofReal (gaussianShiftRatio R (y k) (s y))) :=
    ((continuous_gaussianShiftRatio R).measurable.comp
      ((measurable_pi_apply k).prodMk hs_meas)).ennreal_ofReal
  have hlhs_mp := hmp_symm.lintegral_comp (f := fun w ↦ F (Function.update w k (s w + w k)))
    (hF.comp hupd_meas)
  have hrhs_mp := hmp_symm.lintegral_comp
    (f := fun y ↦ ENNReal.ofReal (gaussianShiftRatio R (y k) (s y)) * F y)
    (hrat_meas.mul hF)
  rw [← hlhs_mp, ← hrhs_mp]
  rw [MeasureTheory.lintegral_prod_symm
      (f := fun a ↦ F (Function.update (me.symm a) k (s (me.symm a) + me.symm a k)))
      ((hF.comp hupd_meas).comp me.symm.measurable).aemeasurable,
    MeasureTheory.lintegral_prod_symm
      (f := fun a ↦ ENNReal.ofReal (gaussianShiftRatio R (me.symm a k) (s (me.symm a))) *
        F (me.symm a))
      ((hrat_meas.mul hF).comp me.symm.measurable).aemeasurable]
  refine lintegral_congr fun wRest ↦ ?_
  have hs_const : ∀ z : ℝ, s (me.symm (z, wRest)) = s (me.symm (0, wRest)) := fun z ↦ by
    rw [← piSplitMeasurableEquiv_symm_update k 0 z wRest, hs_indep]
  calc
    ∫⁻ z, F (Function.update (me.symm (z, wRest)) k
        (s (me.symm (z, wRest)) + me.symm (z, wRest) k)) ∂μ k
      = ∫⁻ z, F (me.symm (s (me.symm (0, wRest)) + z, wRest)) ∂gaussianReal 0 ⟨R, hR.le⟩ := by
        rw [hμk]
        refine lintegral_congr fun z ↦ ?_
        rw [hs_const z, piSplitMeasurableEquiv_symm_apply_self,
          piSplitMeasurableEquiv_symm_update]
    _ = ∫⁻ yk, ENNReal.ofReal (gaussianShiftRatio R yk (s (me.symm (0, wRest)))) *
        F (me.symm (yk, wRest)) ∂gaussianReal 0 ⟨R, hR.le⟩ :=
        lintegral_gaussianReal_add_left hR (s (me.symm (0, wRest)))
          (hF.comp (me.symm.measurable.comp (measurable_id.prodMk measurable_const)))
    _ = ∫⁻ yk, ENNReal.ofReal (gaussianShiftRatio R (me.symm (yk, wRest) k)
        (s (me.symm (yk, wRest)))) * F (me.symm (yk, wRest)) ∂μ k := by
        rw [hμk]
        refine lintegral_congr fun yk ↦ ?_
        rw [hs_const yk, piSplitMeasurableEquiv_symm_apply_self]

/-- **Quantitative Shifted Gaussian Tightness**: if coordinate `k` of `Measure.pi μ` has law
$\mathcal{N}(0, R)$ ($R > 0$), measurable shifts `s n` independent of coordinate `k` satisfy a
uniform $L^1$ bound, and Borel maps `γ n : ℝ → ℝ` satisfy a uniform $L^2$ bound along the shifted
observations `s n w + w k`, then the unshifted pushforward laws `{(μ k).map (γ n) | n : ℕ}` are
tight on `ℝ`. -/
theorem isTightMeasureSet_map_of_shifted_sq_lintegral_bdd {N : ℕ} (μ : Fin N → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (k : Fin N) {R : ℝ} (hR : 0 < R)
    (hμk : μ k = gaussianReal 0 ⟨R, hR.le⟩)
    {s : ℕ → (Fin N → ℝ) → ℝ} (hs_meas : ∀ n, Measurable (s n))
    (hs_indep : ∀ n w z, s n (Function.update w k z) = s n w)
    {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hs_bdd : ∀ n, ∫⁻ w, ENNReal.ofReal |s n w| ∂Measure.pi μ ≤ ENNReal.ofReal Cs)
    {γ : ℕ → ℝ → ℝ} (hγ_meas : ∀ n, Measurable (γ n))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hu_bdd : ∀ n, ∫⁻ w, ENNReal.ofReal ((γ n (s n w + w k)) ^ 2) ∂Measure.pi μ ≤
      ENNReal.ofReal Cu) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (μ k).map (γ n))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨Set.Icc 0 0, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [hε_top]
    exact le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε.toReal / 2) :=
    ENNReal.ofReal_pos.mpr (half_pos hε_pos)
  obtain ⟨K₁, hK₁_comp, hK₁_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := μ k)) (ENNReal.ofReal (ε.toReal / 2)) hε2_pos
  obtain ⟨Y₀, hY₀_sub⟩ := hK₁_comp.isBounded.subset_closedBall 0
  let Y : ℝ := max 0 Y₀
  have hK₁_Icc : K₁ ⊆ Set.Icc (-Y) Y := by
    intro x hx
    have hx' := hY₀_sub hx
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx'
    exact ⟨(neg_le_neg (le_max_right 0 Y₀)).trans hx'.1, hx'.2.trans (le_max_right 0 Y₀)⟩
  have hY_tail : (μ k) (Set.Icc (-Y) Y)ᶜ ≤ ENNReal.ofReal (ε.toReal / 2) :=
    (measure_mono (compl_subset_compl.mpr hK₁_Icc)).trans (hK₁_tail (μ k) rfl)
  let M : ℝ := 2 * Cs + 1
  have hM_pos : 0 < M := by linarith
  let δ : ℝ := Real.exp (-(2 * Y * M + M ^ 2) / (2 * R))
  have hδ_pos : 0 < δ := Real.exp_pos _
  let L : ℝ := Real.sqrt (4 * (Cu + 1) / (δ * ε.toReal)) + 1
  have hL_pos : 0 < L := by positivity
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  refine ⟨Set.Icc (-L) L, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (hγ_meas n) isCompact_Icc.measurableSet.compl]
  let En : Set ℝ := (γ n) ⁻¹' (Set.Icc (-L) L)ᶜ
  have hEn_meas : MeasurableSet En := (hγ_meas n) isCompact_Icc.measurableSet.compl
  have hEn_split : (μ k) En ≤ (μ k) (Set.Icc (-Y) Y)ᶜ + (μ k) (En ∩ Set.Icc (-Y) Y) := by
    calc
      (μ k) En ≤ (μ k) ((Set.Icc (-Y) Y)ᶜ ∪ (En ∩ Set.Icc (-Y) Y)) := by
        refine measure_mono fun y hy ↦ ?_
        by_cases hyY : y ∈ Set.Icc (-Y) Y
        · exact Or.inr ⟨hy, hyY⟩
        · exact Or.inl hyY
      _ ≤ (μ k) (Set.Icc (-Y) Y)ᶜ + (μ k) (En ∩ Set.Icc (-Y) Y) := measure_union_le _ _
  have hs_abs_meas : Measurable (fun w : Fin N → ℝ ↦ |s n w|) :=
    continuous_abs.measurable.comp (hs_meas n)
  have hMarkov : (Measure.pi μ) {w : Fin N → ℝ | M < |s n w|} ≤ 1 / 2 := by
    have hge : ENNReal.ofReal M * (Measure.pi μ) {w | ENNReal.ofReal M ≤ ENNReal.ofReal |s n w|} ≤
        ∫⁻ w, ENNReal.ofReal |s n w| ∂Measure.pi μ :=
      mul_meas_ge_le_lintegral₀ hs_abs_meas.ennreal_ofReal.aemeasurable (ENNReal.ofReal M)
    have hsub : {w : Fin N → ℝ | M < |s n w|} ⊆
        {w | ENNReal.ofReal M ≤ ENNReal.ofReal |s n w|} := fun w hw ↦
      ENNReal.ofReal_le_ofReal hw.le
    have hmono : ENNReal.ofReal M * (Measure.pi μ) {w | M < |s n w|} ≤
        ENNReal.ofReal M * (Measure.pi μ) {w | ENNReal.ofReal M ≤ ENNReal.ofReal |s n w|} := by
      gcongr
    have h1 : ENNReal.ofReal M * (Measure.pi μ) {w | M < |s n w|} ≤ ENNReal.ofReal Cs :=
      (hmono.trans hge).trans (hs_bdd n)
    have h2 : ENNReal.ofReal Cs ≤ ENNReal.ofReal M * (1 / 2 : ℝ≥0∞) := by
      rw [hhalf_eq, ← ENNReal.ofReal_mul hM_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hM_pos).ne'
      ENNReal.ofReal_ne_top).mp (h1.trans h2)
  have hM_mass : (1 / 2 : ℝ≥0∞) ≤ (Measure.pi μ) {w : Fin N → ℝ | |s n w| ≤ M} := by
    have huniv : (1 : ℝ≥0∞) = (Measure.pi μ) Set.univ := by simp
    have hcov : (Set.univ : Set (Fin N → ℝ)) ⊆
        {w | |s n w| ≤ M} ∪ {w | M < |s n w|} := fun w _ ↦ le_or_gt |s n w| M
    have hsum : (1 : ℝ≥0∞) ≤
        (Measure.pi μ) {w | |s n w| ≤ M} + (Measure.pi μ) {w | M < |s n w|} :=
      (huniv.trans_le (measure_mono hcov)).trans (measure_union_le _ _)
    have hsum' : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ (Measure.pi μ) {w | |s n w| ≤ M} + 1 / 2 := by
      rw [ENNReal.add_halves 1]
      refine hsum.trans ?_
      gcongr
    exact (ENNReal.add_le_add_iff_right (by norm_num)).mp hsum'
  let T : Set ℝ := En ∩ Set.Icc (-Y) Y
  have hT_meas : MeasurableSet T := hEn_meas.inter isCompact_Icc.measurableSet
  let A : Set (Fin N → ℝ) := {y | |s n y| ≤ M}
  have hA_meas : MeasurableSet A := measurableSet_le hs_abs_meas measurable_const
  have hAT_prod : (Measure.pi μ) (A ∩ {y : Fin N → ℝ | y k ∈ T}) =
      (μ k) T * (Measure.pi μ) A := by
    let me := piSplitMeasurableEquiv k
    let νRest := Measure.pi (fun j : {j : Fin N // j ≠ k} ↦ μ j.1)
    have hmp : MeasurePreserving me (Measure.pi μ) ((μ k).prod νRest) :=
      measurePreserving_piSplitAt k μ
    let A_rest : Set ({j : Fin N // j ≠ k} → ℝ) := {wRest | |s n (me.symm (0, wRest))| ≤ M}
    have hA_eq : A = me ⁻¹' ((Set.univ : Set ℝ) ×ˢ A_rest) := by
      ext y
      simp only [A, A_rest, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, mem_ofPred_eq]
      have hy_upd : me.symm (0, (me y).2) = Function.update y k 0 := by
        have hupd := (piSplitMeasurableEquiv_symm_update k (me y).1 0 (me y).2).symm
        change me.symm (0, (me y).2) = Function.update (me.symm (me y)) k 0 at hupd
        rwa [me.symm_apply_apply y] at hupd
      rw [hy_upd, hs_indep]
    have hAT_eq : A ∩ {y : Fin N → ℝ | y k ∈ T} = me ⁻¹' (T ×ˢ A_rest) := by
      ext y
      have hyk : (me y).1 = y k := rfl
      rw [Set.mem_inter_iff, hA_eq]
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, mem_ofPred_eq, hyk]
      exact and_comm
    have hA_rest_meas : MeasurableSet A_rest :=
      measurableSet_le (continuous_abs.measurable.comp ((hs_meas n).comp
        (me.symm.measurable.comp (measurable_const.prodMk measurable_id)))) measurable_const
    rw [hAT_eq, hA_eq,
      hmp.measure_preimage (hT_meas.prod hA_rest_meas).nullMeasurableSet,
      hmp.measure_preimage (MeasurableSet.univ.prod hA_rest_meas).nullMeasurableSet,
      Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  let S_set : Set (Fin N → ℝ) := A ∩ {y : Fin N → ℝ | y k ∈ T}
  have hS_meas : MeasurableSet S_set := hA_meas.inter ((measurable_pi_apply k) hT_meas)
  let indFn : (Fin N → ℝ) → ℝ≥0∞ := S_set.indicator 1
  have hindFn_meas : Measurable indFn := measurable_const.indicator hS_meas
  have hshift_eq := lintegral_pi_update_add_gaussianReal μ k hR hμk (hs_meas n) (hs_indep n)
    hindFn_meas
  have hrhs_lb : ENNReal.ofReal δ * ((μ k) T * (1 / 2 : ℝ≥0∞)) ≤
      ∫⁻ y, ENNReal.ofReal (gaussianShiftRatio R (y k) (s n y)) * indFn y ∂Measure.pi μ := by
    calc
      ENNReal.ofReal δ * ((μ k) T * (1 / 2 : ℝ≥0∞))
        ≤ ENNReal.ofReal δ * ((μ k) T * (Measure.pi μ) A) := by gcongr
      _ = ENNReal.ofReal δ * (Measure.pi μ) S_set := by rw [← hAT_prod]
      _ = ∫⁻ y, S_set.indicator (fun _ ↦ ENNReal.ofReal δ) y ∂Measure.pi μ :=
          (lintegral_indicator_const hS_meas (ENNReal.ofReal δ)).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (gaussianShiftRatio R (y k) (s n y)) * indFn y ∂Measure.pi μ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ S_set
          · simp only [indFn, hy, Set.indicator_of_mem, Pi.one_apply, mul_one]
            have hyM : |s n y| ≤ M := hy.1
            have hyY : |y k| ≤ Y := abs_le.mpr hy.2.2
            exact ENNReal.ofReal_le_ofReal (exp_neg_le_gaussianShiftRatio hR hyY hyM)
          · simp [indFn, hy]
  have hupd_meas_n : Measurable (fun w : Fin N → ℝ ↦ Function.update w k (s n w + w k)) := by
    refine Measurable.of_eval fun j : Fin N ↦ ?_
    by_cases hj : j = k
    · subst hj
      have heq : (fun w : Fin N → ℝ ↦ Function.update w j (s n w + w j) j) =
          fun w ↦ s n w + w j := by
        ext w
        simp
      rw [heq]
      exact (hs_meas n).add (measurable_pi_apply j)
    · have heq : (fun w : Fin N → ℝ ↦ Function.update w k (s n w + w k) j) = fun w ↦ w j := by
        ext w
        simp [hj]
      rw [heq]
      exact measurable_pi_apply j
  have hlhs_ub : ENNReal.ofReal (L ^ 2) *
      (∫⁻ w, indFn (Function.update w k (s n w + w k)) ∂Measure.pi μ) ≤ ENNReal.ofReal Cu := by
    rw [← lintegral_const_mul (ENNReal.ofReal (L ^ 2))
      (f := fun w ↦ indFn (Function.update w k (s n w + w k))) (hindFn_meas.comp hupd_meas_n)]
    refine (lintegral_mono fun w ↦ ?_).trans (hu_bdd n)
    by_cases hw : Function.update w k (s n w + w k) ∈ S_set
    · simp only [indFn, hw, Set.indicator_of_mem, Pi.one_apply, mul_one]
      have hmem_En : s n w + w k ∈ En := by
        have hk_upd := hw.2
        simp only [mem_ofPred_eq, Function.update_self] at hk_upd
        exact hk_upd.1
      have hlt_abs : L < |γ n (s n w + w k)| := by
        by_contra hle
        exact hmem_En (abs_le.mp (not_lt.mp hle))
      have habs_val := γ n (s n w + w k)
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [abs_nonneg (γ n (s n w + w k)), sq_abs (γ n (s n w + w k))])
    · simp [indFn, hw]
  have hcomb : ENNReal.ofReal (L ^ 2 * δ / 2) * (μ k) T ≤ ENNReal.ofReal Cu := by
    have h1 : ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal δ * ((μ k) T * (1 / 2 : ℝ≥0∞))) ≤
        ENNReal.ofReal Cu := by
      have hmul : ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal δ * ((μ k) T * (1 / 2 : ℝ≥0∞))) ≤
          ENNReal.ofReal (L ^ 2) *
            ∫⁻ y, ENNReal.ofReal (gaussianShiftRatio R (y k) (s n y)) * indFn y ∂Measure.pi μ := by
        gcongr
      refine hmul.trans ?_
      rwa [← hshift_eq]
    have hcoeff : ENNReal.ofReal (L ^ 2 * δ / 2) * (μ k) T =
        ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal δ * ((μ k) T * (1 / 2 : ℝ≥0∞))) := by
      have hrew : L ^ 2 * δ / 2 = L ^ 2 * (δ * (1 / 2)) := by ring
      rw [hhalf_eq, hrew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hδ_pos.le]
      ring
    rwa [hcoeff]
  have hT_le : (μ k) T ≤ ENNReal.ofReal (ε.toReal / 2) := by
    have hpos_c : 0 < L ^ 2 * δ / 2 := by positivity
    have hCu_le : Cu ≤ (L ^ 2 * δ / 2) * (ε.toReal / 2) := by
      have hsqrt_le : Real.sqrt (4 * (Cu + 1) / (δ * ε.toReal)) ≤ L := by
        dsimp [L]
        linarith
      have hsq_le : 4 * (Cu + 1) / (δ * ε.toReal) ≤ L ^ 2 := by
        have hnn : 0 ≤ 4 * (Cu + 1) / (δ * ε.toReal) := by positivity
        calc
          4 * (Cu + 1) / (δ * ε.toReal)
            = (Real.sqrt (4 * (Cu + 1) / (δ * ε.toReal))) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ L ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (4 * (Cu + 1) / (δ * ε.toReal))])
            hsqrt_le
      have hmul : 4 * (Cu + 1) ≤ L ^ 2 * (δ * ε.toReal) :=
        (div_le_iff₀ (by positivity)).mp hsq_le
      nlinarith
    have h2 : ENNReal.ofReal Cu ≤
        ENNReal.ofReal (L ^ 2 * δ / 2) * ENNReal.ofReal (ε.toReal / 2) := by
      rw [← ENNReal.ofReal_mul hpos_c.le]
      exact ENNReal.ofReal_le_ofReal hCu_le
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hpos_c).ne'
      ENNReal.ofReal_ne_top).mp (hcomb.trans h2)
  calc
    (μ k) En ≤ (μ k) (Set.Icc (-Y) Y)ᶜ + (μ k) T := hEn_split
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add hY_tail hT_le
    _ = ENNReal.ofReal ε.toReal := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
    _ = ε := ENNReal.ofReal_toReal hε_top

/-! ### 3. Causal Shear Factorization and Full/Downstream Static Reduction -/

/-- Recursive stage-$j$ control action generated by policy tuple `γ` along drift maps `obsDrift` at
initial state `x₀` and noise vector `v`. -/
@[expose] def m2ActionVal {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (x₀ : ℝ) (v : Fin (N - 1) → ℝ) : ℕ → ℝ
  | 0 => γ ⟨0, by omega⟩ x₀
  | k + 1 =>
    if hk : k + 1 < N then
      let i : Fin (N - 1) := ⟨k, by omega⟩
      let prev : Fin (i.val + 1) → ℝ := fun j ↦
        m2ActionVal hN obsDrift γ x₀ v j.val
      γ ⟨k + 1, hk⟩ (obsDrift i x₀ prev + v i)
    else 0
termination_by j => j

/-- Stage-`0` unfolding of `m2ActionVal`. -/
@[simp]
theorem m2ActionVal_zero {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (x₀ : ℝ) (v : Fin (N - 1) → ℝ) :
    m2ActionVal hN obsDrift γ x₀ v 0 = γ ⟨0, by omega⟩ x₀ := by
  rw [m2ActionVal]

/-- Stage-`k + 1` unfolding of `m2ActionVal` when `k + 1 < N`. -/
@[simp]
theorem m2ActionVal_succ {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (x₀ : ℝ) (v : Fin (N - 1) → ℝ) {k : ℕ} (hk : k + 1 < N) :
    m2ActionVal hN obsDrift γ x₀ v (k + 1) =
      γ ⟨k + 1, hk⟩
        (obsDrift ⟨k, by omega⟩ x₀
          (fun j : Fin (k + 1) ↦ m2ActionVal hN obsDrift γ x₀ v j.val) +
          v ⟨k, by omega⟩) := by
  rw [m2ActionVal]
  split_ifs
  rfl

/-- Canonical `Fin N → ℝ` action tuple evaluated on combined exogenous noise vector `w : Fin N → ℝ`
(`w 0 = x₀`, `w (i + 1) = v i`). -/
@[expose] def m2Actions {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val

/-- Coordinate evaluation of `m2Actions`. -/
@[simp]
theorem m2Actions_apply {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) (j : Fin N) :
    m2Actions hN obsDrift γ w j =
      m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val :=
  rfl

/-- Stage-`k` action depends only on exogenous coordinates `l` with `l.val ≤ k`. -/
theorem m2ActionVal_congr_le {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) :
    ∀ (k : ℕ) {w w' : Fin N → ℝ},
      (∀ l : Fin N, l.val ≤ k → w l = w' l) →
      m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) k =
        m2ActionVal hN obsDrift γ (w' ⟨0, by omega⟩) (fun i ↦ w' ⟨i.val + 1, by omega⟩) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w w' hww'
    cases k with
    | zero =>
      simp [hww' ⟨0, by omega⟩ (Nat.le_refl 0)]
    | succ m =>
      by_cases hm : m + 1 < N
      · rw [m2ActionVal_succ hN obsDrift γ _ _ hm, m2ActionVal_succ hN obsDrift γ _ _ hm]
        have h0 : w ⟨0, by omega⟩ = w' ⟨0, by omega⟩ := hww' ⟨0, by omega⟩ (Nat.zero_le _)
        have hvm : w ⟨m + 1, hm⟩ = w' ⟨m + 1, hm⟩ := hww' ⟨m + 1, hm⟩ (Nat.le_refl _)
        have hprev : (fun j : Fin (m + 1) ↦ m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩)
            (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val) =
            (fun j : Fin (m + 1) ↦ m2ActionVal hN obsDrift γ (w' ⟨0, by omega⟩)
              (fun i ↦ w' ⟨i.val + 1, by omega⟩) j.val) := by
          ext j
          exact ih j.val (by omega) fun l hl ↦ hww' l (by omega)
        rw [hprev, h0, hvm]
      · rw [m2ActionVal, m2ActionVal]
        split_ifs
        rfl

/-- Borel measurability of `w ↦ m2ActionVal ... k` for Borel policy `γ` and continuous drifts. -/
theorem measurable_m2ActionVal {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j)) :
    ∀ k : ℕ, Measurable (fun w : Fin N → ℝ ↦
      m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have heq0 : (fun w : Fin N → ℝ ↦
          m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) 0) =
          fun w ↦ γ ⟨0, by omega⟩ (w ⟨0, by omega⟩) := by
        ext w
        simp
      rw [heq0]
      exact (hγ ⟨0, by omega⟩).comp (measurable_pi_apply (⟨0, by omega⟩ : Fin N))
    | succ m =>
      by_cases hm : m + 1 < N
      · have heq : (fun w : Fin N → ℝ ↦
            m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
              (m + 1)) =
            fun w ↦ γ ⟨m + 1, hm⟩ (obsDrift ⟨m, by omega⟩ (w ⟨0, by omega⟩)
              (fun j : Fin (m + 1) ↦ m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩)
                (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val) + w ⟨m + 1, hm⟩) := by
          ext w
          exact m2ActionVal_succ hN obsDrift γ _ _ hm
        rw [heq]
        have hprev_meas : Measurable (fun w : Fin N → ℝ ↦ fun j : Fin (m + 1) ↦
            m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩)
              (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val) :=
          Measurable.of_eval fun j : Fin (m + 1) ↦ ih j.val (by omega)
        have hdrift_meas : Measurable (fun w : Fin N → ℝ ↦
            obsDrift ⟨m, by omega⟩ (w ⟨0, by omega⟩)
              (fun j : Fin (m + 1) ↦ m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩)
                (fun i ↦ w ⟨i.val + 1, by omega⟩) j.val)) :=
          (hDriftCont ⟨m, by omega⟩).measurable.comp
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk hprev_meas)
        exact (hγ ⟨m + 1, hm⟩).comp (hdrift_meas.add (measurable_pi_apply (⟨m + 1, hm⟩ : Fin N)))
      · have heq : (fun w : Fin N → ℝ ↦
            m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
              (m + 1)) = fun _ ↦ 0 := by
          ext w
          rw [m2ActionVal]
          split_ifs
          rfl
        rw [heq]
        exact measurable_const

/-- Borel measurability of `m2Actions` on `Fin N → ℝ`. -/
theorem measurable_m2Actions {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j)) :
    Measurable (m2Actions hN obsDrift γ) :=
  Measurable.of_eval fun j : Fin N ↦ measurable_m2ActionVal hN obsDrift hDriftCont hγ j.val

/-- Elementary stage-`i` causal observation shear updating coordinate `i + 1` by adding
`obsDrift i (z 0) (uMap z |_{≤ i})`. -/
@[expose] def shearStep {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (uMap : (Fin N → ℝ) → (Fin N → ℝ)) (i : Fin (N - 1)) (z : Fin N → ℝ) : Fin N → ℝ :=
  Function.update z ⟨i.val + 1, by omega⟩
    (obsDrift i (z ⟨0, by omega⟩) (fun j ↦ uMap z ⟨j.val, by omega⟩) + z ⟨i.val + 1, by omega⟩)

/-- Pointwise evaluation of `shearStep`. -/
@[simp]
theorem shearStep_apply {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (uMap : (Fin N → ℝ) → (Fin N → ℝ)) (i : Fin (N - 1)) (z : Fin N → ℝ) :
    shearStep hN obsDrift uMap i z =
      Function.update z ⟨i.val + 1, by omega⟩
        (obsDrift i (z ⟨0, by omega⟩) (fun j ↦ uMap z ⟨j.val, by omega⟩) +
          z ⟨i.val + 1, by omega⟩) :=
  rfl

/-- Composition of elementary causal shears from stage `r` through `N - 2`. -/
@[expose] def shearFrom {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (uMap : (Fin N → ℝ) → (Fin N → ℝ)) (r : ℕ) (z : Fin N → ℝ) : Fin N → ℝ :=
  if hr : r < N - 1 then
    shearFrom hN obsDrift uMap (r + 1) (shearStep hN obsDrift uMap ⟨r, hr⟩ z)
  else z
termination_by (N - 1) - r

/-- `shearFrom` leaves all coordinates `l` with `l.val ≤ r` unchanged. -/
theorem shearFrom_apply_of_le {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (uMap : (Fin N → ℝ) → (Fin N → ℝ)) (r : ℕ) (z : Fin N → ℝ)
    {l : Fin N} (hl : l.val ≤ r) :
    shearFrom hN obsDrift uMap r z l = z l := by
  rw [shearFrom]
  split_ifs with hr
  · rw [shearFrom_apply_of_le hN obsDrift uMap (r + 1) _ (by omega)]
    rw [shearStep_apply, Function.update_of_ne]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · rfl
termination_by (N - 1) - r

private theorem measurable_shearStep {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {uMap : (Fin N → ℝ) → (Fin N → ℝ)} (huMap : Measurable uMap) (i : Fin (N - 1)) :
    Measurable (shearStep hN obsDrift uMap i) := by
  have hd : Measurable (fun z : Fin N → ℝ ↦
      obsDrift i (z ⟨0, by omega⟩) (fun l : Fin (i.val + 1) ↦ uMap z ⟨l.val, by omega⟩)) :=
    (hDriftCont i).measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
      (Measurable.of_eval fun l : Fin (i.val + 1) ↦
        (measurable_pi_apply (⟨l.val, by omega⟩ : Fin N)).comp huMap))
  refine Measurable.of_eval fun j : Fin N ↦ ?_
  by_cases hj : j = ⟨i.val + 1, by omega⟩
  · subst hj
    have heq : (fun z : Fin N → ℝ ↦ shearStep hN obsDrift uMap i z ⟨i.val + 1, by omega⟩) =
        fun z ↦ obsDrift i (z ⟨0, by omega⟩) (fun l ↦ uMap z ⟨l.val, by omega⟩) +
          z ⟨i.val + 1, by omega⟩ := by
      ext z
      simp [shearStep_apply]
    rw [heq]
    exact hd.add (measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N))
  · have heq : (fun z : Fin N → ℝ ↦ shearStep hN obsDrift uMap i z j) = fun z ↦ z j := by
      ext z
      simp [shearStep_apply, hj]
    rw [heq]
    exact measurable_pi_apply j

/-- Measurability of `shearFrom` when `obsDrift` is continuous and `uMap` is measurable. -/
theorem measurable_shearFrom {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {uMap : (Fin N → ℝ) → (Fin N → ℝ)} (huMap : Measurable uMap) (r : ℕ) :
    Measurable (shearFrom hN obsDrift uMap r) := by
  by_cases hr : r < N - 1
  · have heq : shearFrom hN obsDrift uMap r =
        shearFrom hN obsDrift uMap (r + 1) ∘ shearStep hN obsDrift uMap ⟨r, hr⟩ := by
      ext z j
      rw [shearFrom]
      simp [hr]
    rw [heq]
    exact (measurable_shearFrom hN obsDrift hDriftCont huMap (r + 1)).comp
      (measurable_shearStep hN obsDrift hDriftCont huMap ⟨r, hr⟩)
  · have heq : shearFrom hN obsDrift uMap r = id := by
      ext z j
      rw [shearFrom]
      simp [hr]
    rw [heq]
    exact measurable_id
termination_by (N - 1) - r

/-- Stage-`r` partial/full Witsenhausen `lintegral` reduction for any causal measurable `uMap`. -/
theorem lintegral_shearFrom_eq {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {uMap : (Fin N → ℝ) → (Fin N → ℝ)} (huMap : Measurable uMap)
    (huCausal : ∀ (j : Fin N) (y y' : Fin N → ℝ),
      (∀ l : Fin N, l.val ≤ j.val → y l = y' l) → uMap y j = uMap y' j)
    (r : ℕ) {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (shearFrom hN obsDrift uMap r z) ∂Measure.pi μ =
      ∫⁻ y, (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ r ≤ i.val),
        ENNReal.ofReal (gaussianShiftRatio (R i) (y ⟨i.val + 1, by omega⟩)
          (obsDrift i (y ⟨0, by omega⟩) (fun j ↦ uMap y ⟨j.val, by omega⟩)))) * F y
        ∂Measure.pi μ := by
  suffices hrec : ∀ (d m : ℕ), N - 1 - m ≤ d →
      ∀ {G₀ : (Fin N → ℝ) → ℝ≥0∞}, Measurable G₀ →
        ∫⁻ z, G₀ (shearFrom hN obsDrift uMap m z) ∂Measure.pi μ =
          ∫⁻ y, (∏ i ∈ Finset.univ.filter (fun i : Fin (N - 1) ↦ m ≤ i.val),
            ENNReal.ofReal (gaussianShiftRatio (R i) (y ⟨i.val + 1, by omega⟩)
              (obsDrift i (y ⟨0, by omega⟩) (fun j ↦ uMap y ⟨j.val, by omega⟩)))) * G₀ y
            ∂Measure.pi μ from
    hrec (N - 1 - r) r le_rfl hF
  intro d
  induction d with
  | zero =>
    intro m hdm G₀ _
    have hm : ¬ m < N - 1 := by omega
    have h_id : ∀ z, shearFrom hN obsDrift uMap m z = z := fun z ↦ by
      rw [shearFrom]
      split_ifs
      rfl
    have hfilt_empty : Finset.univ.filter (fun i : Fin (N - 1) ↦ m ≤ i.val) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp_rw [h_id, hfilt_empty, Finset.prod_empty, one_mul]
  | succ d ih =>
    intro m hdm G₀ hG₀
    by_cases hm : m < N - 1
    · let im : Fin (N - 1) := ⟨m, hm⟩
      let km : Fin N := ⟨m + 1, by omega⟩
      let sm : (Fin N → ℝ) → ℝ := fun z ↦
        obsDrift im (z ⟨0, by omega⟩) (fun j : Fin (im.val + 1) ↦ uMap z ⟨j.val, by omega⟩)
      have hsm_meas : Measurable sm :=
        (hDriftCont im).measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
          (Measurable.of_eval fun j : Fin (im.val + 1) ↦
            (measurable_pi_apply (⟨j.val, by omega⟩ : Fin N)).comp huMap))
      have hsm_congr : ∀ z z' : Fin N → ℝ, (∀ l : Fin N, l.val ≤ m → z l = z' l) →
          sm z = sm z' := fun z z' hzz' ↦ by
        dsimp [sm]
        rw [hzz' (⟨0, by omega⟩ : Fin N) (Nat.zero_le m)]
        congr 1
        ext j
        have hj_le : j.val ≤ m := by
          change j.val ≤ im.val
          omega
        exact huCausal ⟨j.val, by omega⟩ z z' fun l hl ↦ hzz' l (hl.trans hj_le)
      have hsm_indep : ∀ w t, sm (Function.update w km t) = sm w := fun w t ↦
        hsm_congr _ _ fun l hl ↦ Function.update_of_ne (by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [km] at hv
          omega) t w
      have hstep_unfold : ∀ z, G₀ (shearFrom hN obsDrift uMap m z) =
          G₀ (shearFrom hN obsDrift uMap (m + 1) (Function.update z km (sm z + z km))) :=
        fun z ↦ by
          congr 1
          rw [shearFrom]
          split_ifs
          rfl
      rw [lintegral_congr hstep_unfold]
      have hF_next_meas : Measurable (fun z ↦ G₀ (shearFrom hN obsDrift uMap (m + 1) z)) :=
        hG₀.comp (measurable_shearFrom hN obsDrift hDriftCont huMap (m + 1))
      rw [lintegral_pi_update_add_gaussianReal μ km (hR im) (hμ_succ im) hsm_meas hsm_indep
        hF_next_meas]
      let G : (Fin N → ℝ) → ℝ≥0∞ := fun z ↦
        ENNReal.ofReal (gaussianShiftRatio (R im) (z km) (sm z)) * G₀ z
      have hG_meas : Measurable G :=
        (((continuous_gaussianShiftRatio (R im)).measurable.comp
          ((measurable_pi_apply km).prodMk hsm_meas)).ennreal_ofReal).mul hG₀
      have hpull : ∀ z, ENNReal.ofReal (gaussianShiftRatio (R im) (z km) (sm z)) *
          G₀ (shearFrom hN obsDrift uMap (m + 1) z) =
          G (shearFrom hN obsDrift uMap (m + 1) z) := fun z ↦ by
        dsimp [G]
        have hkm_eq : shearFrom hN obsDrift uMap (m + 1) z km = z km :=
          shearFrom_apply_of_le hN obsDrift uMap (m + 1) z (le_rfl : km.val ≤ m + 1)
        have hsm_eq : sm (shearFrom hN obsDrift uMap (m + 1) z) = sm z :=
          hsm_congr _ _ fun l hl ↦
            shearFrom_apply_of_le hN obsDrift uMap (m + 1) z (by omega)
        rw [hkm_eq, hsm_eq]
      rw [lintegral_congr hpull, ih (m + 1) (by omega) hG_meas]
      refine lintegral_congr fun y ↦ ?_
      dsimp [G, sm, km]
      rw [← mul_assoc]
      congr 1
      have hfilt : Finset.univ.filter (fun i : Fin (N - 1) ↦ m ≤ i.val) =
          insert im (Finset.univ.filter (fun i : Fin (N - 1) ↦ m + 1 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases eq_or_lt_of_le hi with h_eq | h_lt
          · exact Or.inl (Fin.ext h_eq.symm)
          · exact Or.inr h_lt
        · rintro (rfl | hi)
          · exact le_rfl
          · omega
      have hnot_mem : im ∉ Finset.univ.filter (fun i : Fin (N - 1) ↦ m + 1 ≤ i.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, im]
        omega
      rw [hfilt, Finset.prod_insert hnot_mem, mul_comm]
    · exact ih m (by omega) hG₀

/-- Pointwise evaluation of coordinate `i + 1` of `shearFrom r z` for `r ≤ i.val` under causal
`uMap`. -/
theorem shearFrom_apply_succ_of_le {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    {uMap : (Fin N → ℝ) → (Fin N → ℝ)}
    (huCausal : ∀ (j : Fin N) (y y' : Fin N → ℝ),
      (∀ l : Fin N, l.val ≤ j.val → y l = y' l) → uMap y j = uMap y' j)
    (r : ℕ) (z : Fin N → ℝ) (i : Fin (N - 1)) (hri : r ≤ i.val) :
    shearFrom hN obsDrift uMap r z ⟨i.val + 1, by omega⟩ =
      obsDrift i (shearFrom hN obsDrift uMap r z ⟨0, by omega⟩)
        (fun j ↦ uMap (shearFrom hN obsDrift uMap r z) ⟨j.val, by omega⟩) +
        z ⟨i.val + 1, by omega⟩ := by
  have hr : r < N - 1 := lt_of_le_of_lt hri i.isLt
  rcases eq_or_lt_of_le hri with h_eq | h_lt
  · have hi_eq : (⟨r, hr⟩ : Fin (N - 1)) = i := Fin.ext h_eq
    have h_step : shearFrom hN obsDrift uMap r z =
        shearFrom hN obsDrift uMap (r + 1) (shearStep hN obsDrift uMap ⟨r, hr⟩ z) := by
      rw [shearFrom]
      split_ifs
      rfl
    rw [h_step, hi_eq]
    set z' := shearStep hN obsDrift uMap i z
    have h_coord : shearFrom hN obsDrift uMap (r + 1) z' ⟨i.val + 1, by omega⟩ =
        z' ⟨i.val + 1, by omega⟩ := by
      refine shearFrom_apply_of_le hN obsDrift uMap (r + 1) z' ?_
      change i.val + 1 ≤ r + 1
      omega
    rw [h_coord]
    have hz'_coord : z' ⟨i.val + 1, by omega⟩ =
        obsDrift i (z ⟨0, by omega⟩) (fun j ↦ uMap z ⟨j.val, by omega⟩) +
          z ⟨i.val + 1, by omega⟩ := by
      simp [z', shearStep_apply]
    rw [hz'_coord]
    have h_le_eq : ∀ l : Fin N, l.val ≤ i.val →
        shearFrom hN obsDrift uMap (r + 1) z' l = z l := fun l hl ↦ by
      rw [shearFrom_apply_of_le hN obsDrift uMap (r + 1) z' (by omega)]
      simp only [z', shearStep_apply]
      rw [Function.update_of_ne]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    rw [h_le_eq (⟨0, by omega⟩ : Fin N) (Nat.zero_le _)]
    congr 2
    ext j
    have hj_le : j.val ≤ i.val := by omega
    exact (huCausal ⟨j.val, by omega⟩ _ _ fun l hl ↦ h_le_eq l (hl.trans hj_le)).symm
  · have h_step : shearFrom hN obsDrift uMap r z =
        shearFrom hN obsDrift uMap (r + 1) (shearStep hN obsDrift uMap ⟨r, hr⟩ z) := by
      rw [shearFrom]
      simp [hr]
    rw [h_step, shearFrom_apply_succ_of_le hN obsDrift huCausal (r + 1) _ i h_lt]
    congr 1
    rw [shearStep_apply, Function.update_of_ne]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
termination_by (N - 1) - r

/-- Along `y = shearFrom 0 w` with decentralized policy map `y ↦ (j ↦ γ j (y j))`, decentralized
evaluation `γ j (y j)` reproduces the recursively generated action `m2Actions hN obsDrift γ w j`. -/
theorem policy_comp_shearFrom_zero_eq_m2Actions {N : ℕ} (hN : 2 ≤ N)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (γ : Fin N → ℝ → ℝ) (w : Fin N → ℝ) (j : Fin N) :
    let uMap : (Fin N → ℝ) → (Fin N → ℝ) := fun y l ↦ γ l (y l)
    γ j (shearFrom hN obsDrift uMap 0 w j) = m2Actions hN obsDrift γ w j := by
  intro uMap
  have huCausal : ∀ (q : Fin N) (y y' : Fin N → ℝ),
      (∀ l : Fin N, l.val ≤ q.val → y l = y' l) → uMap y q = uMap y' q :=
    fun q y y' hyy' ↦ congrArg (γ q) (hyy' q le_rfl)
  let y := shearFrom hN obsDrift uMap 0 w
  have hy0 : y ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
    shearFrom_apply_of_le hN obsDrift uMap 0 w (Nat.le_refl 0)
  suffices hval : ∀ (k : ℕ) (hk : k < N),
      γ ⟨k, hk⟩ (y ⟨k, hk⟩) =
        m2ActionVal hN obsDrift γ (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) k from
    hval j.val j.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      simp [hy0]
    | succ m =>
      rw [m2ActionVal_succ hN obsDrift γ _ _ hk]
      have hy_succ : y ⟨m + 1, hk⟩ =
          obsDrift ⟨m, by omega⟩ (y ⟨0, by omega⟩)
            (fun l ↦ uMap y ⟨l.val, by omega⟩) + w ⟨m + 1, hk⟩ :=
        shearFrom_apply_succ_of_le hN obsDrift huCausal 0 w ⟨m, by omega⟩ (Nat.zero_le m)
      rw [hy_succ, hy0]
      congr 2
      congr 1
      ext l
      have hl_lt : l.val < m + 1 := l.isLt
      exact ih l.val hl_lt (by omega)

/-- Full Witsenhausen static `lintegral` reduction for decentralized Borel policy tuples `γ`:
transforms expectation of any nonnegative measurable functional `F x₀ v u` along the recursive
dynamic system into an expectation over independent reference Gaussian observations `y` weighted by
the product likelihood ratio. -/
theorem lintegral_m2Actions_eq_static {N : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    {R : Fin (N - 1) → ℝ} (hR : ∀ i, 0 < R i)
    (hμ_succ : ∀ i : Fin (N - 1), μ ⟨i.val + 1, by omega⟩ = gaussianReal 0 ⟨R i, (hR i).le⟩)
    (obsDrift : ∀ i : Fin (N - 1), ℝ → (Fin (i.val + 1) → ℝ) → ℝ)
    (hDriftCont : ∀ i, Continuous (fun p : ℝ × (Fin (i.val + 1) → ℝ) ↦ obsDrift i p.1 p.2))
    {γ : Fin N → ℝ → ℝ} (hγ : ∀ j, Measurable (γ j))
    {F : ℝ → (Fin (N - 1) → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hF : Measurable (fun p : ℝ × (Fin (N - 1) → ℝ) × (Fin N → ℝ) ↦ F p.1 p.2.1 p.2.2)) :
    ∫⁻ w, F (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩)
        (m2Actions hN obsDrift γ w) ∂Measure.pi μ =
      ∫⁻ y, (∏ i : Fin (N - 1),
        ENNReal.ofReal (gaussianShiftRatio (R i) (y ⟨i.val + 1, by omega⟩)
          (obsDrift i (y ⟨0, by omega⟩) (fun j ↦ γ ⟨j.val, by omega⟩ (y ⟨j.val, by omega⟩))))) *
        F (y ⟨0, by omega⟩)
          (fun i ↦ y ⟨i.val + 1, by omega⟩ -
            obsDrift i (y ⟨0, by omega⟩) (fun j ↦ γ ⟨j.val, by omega⟩ (y ⟨j.val, by omega⟩)))
          (fun j ↦ γ j (y j)) ∂Measure.pi μ := by
  let uMap : (Fin N → ℝ) → (Fin N → ℝ) := fun y j ↦ γ j (y j)
  have huMap : Measurable uMap :=
    Measurable.of_eval fun j : Fin N ↦ (hγ j).comp (measurable_pi_apply j)
  have huCausal : ∀ (j : Fin N) (y y' : Fin N → ℝ),
      (∀ l : Fin N, l.val ≤ j.val → y l = y' l) → uMap y j = uMap y' j :=
    fun j y y' hyy' ↦ congrArg (γ j) (hyy' j le_rfl)
  let G : (Fin N → ℝ) → ℝ≥0∞ := fun y ↦
    F (y ⟨0, by omega⟩)
      (fun i ↦ y ⟨i.val + 1, by omega⟩ -
        obsDrift i (y ⟨0, by omega⟩) (fun j ↦ uMap y ⟨j.val, by omega⟩))
      (uMap y)
  have hG_meas : Measurable G := by
    refine hF.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
      (Measurable.prodMk ?_ huMap))
    refine Measurable.of_eval fun i : Fin (N - 1) ↦
      (measurable_pi_apply (⟨i.val + 1, by omega⟩ : Fin N)).sub ?_
    exact (hDriftCont i).measurable.comp ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).prodMk
      (Measurable.of_eval fun j : Fin (i.val + 1) ↦
        (measurable_pi_apply (⟨j.val, by omega⟩ : Fin N)).comp huMap))
  have hlhs_eq : ∀ w : Fin N → ℝ,
      F (w ⟨0, by omega⟩) (fun i ↦ w ⟨i.val + 1, by omega⟩) (m2Actions hN obsDrift γ w) =
        G (shearFrom hN obsDrift uMap 0 w) := fun w ↦ by
    set y := shearFrom hN obsDrift uMap 0 w
    have hy0 : y ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
      shearFrom_apply_of_le hN obsDrift uMap 0 w (Nat.le_refl 0)
    have hact : uMap y = m2Actions hN obsDrift γ w := by
      ext j
      exact policy_comp_shearFrom_zero_eq_m2Actions hN obsDrift γ w j
    have hv_rec : (fun i : Fin (N - 1) ↦ y ⟨i.val + 1, by omega⟩ -
        obsDrift i (y ⟨0, by omega⟩) (fun j ↦ uMap y ⟨j.val, by omega⟩)) =
        fun i ↦ w ⟨i.val + 1, by omega⟩ := by
      ext i
      have hy_succ := shearFrom_apply_succ_of_le hN obsDrift huCausal 0 w i (Nat.zero_le _)
      change y ⟨i.val + 1, by omega⟩ -
        obsDrift i (y ⟨0, by omega⟩) (fun j ↦ uMap y ⟨j.val, by omega⟩) =
        w ⟨i.val + 1, by omega⟩
      linarith
    dsimp [G]
    rw [hv_rec, hy0, hact]
  simp_rw [hlhs_eq]
  rw [lintegral_shearFrom_eq hN μ hR hμ_succ obsDrift hDriftCont huMap huCausal 0 hG_meas]
  refine lintegral_congr fun y ↦ ?_
  have hfilt_univ : Finset.univ.filter (fun i : Fin (N - 1) ↦ 0 ≤ i.val) = Finset.univ := by
    ext i
    simp
  rw [hfilt_univ]

end PaperLib.ProbabilityTheory
