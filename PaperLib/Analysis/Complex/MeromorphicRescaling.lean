/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.ZeroClustering
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Meromorphic.Divisor

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Rescaling and Leading-Zero Reduction for Meromorphic Power Series and Padé Clustering

This module provides the rescaling and leading-zero reduction lemmas needed to extend Edrei's
Padé pole-clustering theorem from normalized series (`τ = 1`, `g(0) ≠ 0`) to general complex power
series with finite positive meromorphicity radius (`τ > 0`, possibly vanishing at `0`), proved
under standard Lean axioms:

1. **Positive real rescaling** (`g.rescale (σ : ℂ)` for `σ > 0`): bidirectional transfer of
   explicit meromorphic-witness bounds on discs `Metric.ball 0 r ↔ Metric.ball 0 (σ * r)` via
   `PaperLib.PowerSeries.hasMeromorphicWitness_rescale_of` and
   `PaperLib.PowerSeries.hasMeromorphicWitness_rescale_mp`.
2. **Factorization at the origin** (`g = X ^ r * g₀` with `g₀.coeff 0 ≠ 0`):
   `PaperLib.PowerSeries.exists_X_pow_mul_coeff_zero_ne_zero`, and bidirectional transfer of
   explicit meromorphic-witness bounds under multiplication by `X ^ r` via
   `PaperLib.PowerSeries.hasMeromorphicWitness_X_pow_mul_of` and
   `PaperLib.PowerSeries.hasMeromorphicWitness_X_pow_mul_mp`.
3. **Transfer of Baker Padé approximants and uniform root clustering**:
   `PaperLib.PowerSeries.isBakerPadeApprox_X_pow_mul_comp`,
   `PaperLib.Polynomial.clustersUniformlyAt_comp_C_mul_X`, and
   `PaperLib.Polynomial.clustersUniformlyAt_X_pow_mul`.

## Main results

* `PaperLib.PowerSeries.hasMeromorphicWitness_rescale_of`
* `PaperLib.PowerSeries.hasMeromorphicWitness_rescale_mp`
* `PaperLib.PowerSeries.exists_X_pow_mul_coeff_zero_ne_zero`
* `PaperLib.PowerSeries.hasMeromorphicWitness_X_pow_mul_of`
* `PaperLib.PowerSeries.hasMeromorphicWitness_X_pow_mul_mp`
* `PaperLib.PowerSeries.isBakerPadeApprox_X_pow_mul_comp`
* `PaperLib.Polynomial.clustersUniformlyAt_comp_C_mul_X`
* `PaperLib.Polynomial.clustersUniformlyAt_X_pow_mul`

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries
open PowerSeries Polynomial

namespace PaperLib.PowerSeries

/-! ### 1. Rescaling of meromorphic witnesses -/

private lemma rescale_rescale_inv {g : ℂ⟦X⟧} {σ : ℝ} (hσ : 0 < σ) :
    (g.rescale (σ : ℂ)).rescale (σ⁻¹ : ℂ) = g := by
  rw [rescale_rescale, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'),
    rescale_one, RingHom.id_apply]

private lemma isRestricted_rescale_iff {g : ℂ⟦X⟧} {σ r : ℝ} (hσ : 0 < σ) :
    (g.rescale (σ : ℂ)).IsRestricted r ↔ g.IsRestricted (σ * r) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (by rwa [Complex.norm_real, Real.norm_of_nonneg hσ.le] :
      g.IsRestricted (‖(σ : ℂ)‖ * r)).rescale⟩
  have h1 : (g.rescale (σ : ℂ)).IsRestricted (‖(σ⁻¹ : ℂ)‖ * (σ * r)) := by
    rwa [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le, ← mul_assoc,
      inv_mul_cancel₀ hσ.ne', one_mul]
  have h2 : ((g.rescale (σ : ℂ)).rescale (σ⁻¹ : ℂ)).IsRestricted (σ * r) := h1.rescale
  rwa [rescale_rescale_inv hσ] at h2

private lemma radius_rescale {g : ℂ⟦X⟧} {σ : ℝ} (hσ : 0 < σ) :
    (g.rescale (σ : ℂ)).radius = g.radius / ENNReal.ofReal σ := by
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  have hσ_top : ENNReal.ofReal σ ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hσ0) (Or.inl hσ_top), radius_def, ENNReal.iSup_mul]
    refine iSup_le fun r ↦ ?_
    rw [ENNReal.iSup_mul]
    refine iSup_le fun hr ↦ ?_
    have hgr : g.IsRestricted (σ * r) := (isRestricted_rescale_iff hσ).mp hr
    have hle := le_radius_of_isRestricted hgr
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Real.norm_of_nonneg (mul_nonneg hσ.le (NNReal.coe_nonneg r)),
      ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_coe_nnreal, mul_comm] at hle
    exact hle
  · rw [ENNReal.div_le_iff_le_mul (Or.inl hσ0) (Or.inl hσ_top), radius_def]
    refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    let r : ℝ≥0 := s / Real.toNNReal σ
    have hr_eq : σ * (r : ℝ) = (s : ℝ) := by
      dsimp only [r]; rw [NNReal.coe_div, Real.coe_toNNReal σ hσ.le, mul_div_cancel₀ _ hσ.ne']
    have hres : (g.rescale (σ : ℂ)).IsRestricted (r : ℝ) :=
      (isRestricted_rescale_iff hσ).mpr (hr_eq.symm ▸ hs)
    have hle : (r : ℝ≥0∞) ≤ (g.rescale (σ : ℂ)).radius := by
      simpa using le_radius_of_isRestricted hres
    calc (s : ℝ≥0∞) = (r : ℝ≥0∞) * ENNReal.ofReal σ := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg r), mul_comm (r : ℝ) σ, hr_eq]
      _ ≤ (g.rescale (σ : ℂ)).radius * ENNReal.ofReal σ := by gcongr

private lemma polynomial_comp_C_mul_X_ne_zero {P : ℂ[X]} (hP : P ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    P.comp (_root_.Polynomial.C a * _root_.Polynomial.X) ≠ 0 := by
  intro hzero
  have h1 : (P.comp (_root_.Polynomial.C a * _root_.Polynomial.X)).comp
      (_root_.Polynomial.C a⁻¹ * _root_.Polynomial.X) = P := by
    rw [_root_.Polynomial.comp_assoc, _root_.Polynomial.mul_comp, _root_.Polynomial.C_comp,
      _root_.Polynomial.X_comp, ← mul_assoc, ← _root_.Polynomial.C_mul, mul_inv_cancel₀ ha,
      _root_.Polynomial.C_1, one_mul, _root_.Polynomial.comp_X]
  rw [hzero, _root_.Polynomial.zero_comp] at h1
  exact hP h1.symm

private lemma hasMeromorphicWitness_rescale_aux {g : ℂ⟦X⟧} {σ r : ℝ} (hσ : 0 < σ)
    {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r)
    (hr₀rad : ENNReal.ofReal r₀ ≤ (g.rescale (σ : ℂ)).radius)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) r₀, P.eval z * (g.rescale (σ : ℂ)).evalSeries z = h z) :
    P.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X) ≠ 0 ∧
      AnalyticOnNhd ℂ (fun w ↦ h ((σ⁻¹ : ℂ) * w)) (Metric.ball 0 (σ * r)) ∧
      0 < σ * r₀ ∧ σ * r₀ ≤ σ * r ∧ ENNReal.ofReal (σ * r₀) ≤ g.radius ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (σ * r₀),
        (P.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)).eval w *
          g.evalSeries w = h ((σ⁻¹ : ℂ) * w) := by
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hσ_inv : (σ⁻¹ : ℂ) ≠ 0 := inv_ne_zero hσ_c
  refine ⟨polynomial_comp_C_mul_X_ne_zero hP hσ_inv, ?_, mul_pos hσ hr₀,
    mul_le_mul_of_nonneg_left hr₀r hσ.le, ?_, fun w hw ↦ ?_⟩
  · refine hh.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    calc σ⁻¹ * ‖w‖ < σ⁻¹ * (σ * r) := mul_lt_mul_of_pos_left hw (inv_pos.mpr hσ)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  · rw [radius_rescale hσ,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hσ).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hr₀rad
    rwa [ENNReal.ofReal_mul hσ.le, mul_comm]
  · let z : ℂ := (σ⁻¹ : ℂ) * w
    have hz_mem : z ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      dsimp only [z]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le]
      calc σ⁻¹ * ‖w‖ < σ⁻¹ * (σ * r₀) := mul_lt_mul_of_pos_left hw (inv_pos.mpr hσ)
        _ = r₀ := by rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
    have hσz : (σ : ℂ) * z = w := by
      dsimp only [z]; rw [← mul_assoc, mul_inv_cancel₀ hσ_c, one_mul]
    have hev := heq z hz_mem
    rw [evalSeries_rescale, hσz] at hev
    simpa only [_root_.Polynomial.eval_comp, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_X] using hev

/-- Positive real rescaling: a meromorphic witness with at most `n` poles for `g.rescale (σ : ℂ)`
on `Metric.ball 0 r` (`σ > 0`, `r > 0`) transfers to `g` on `Metric.ball 0 (σ * r)`. -/
theorem hasMeromorphicWitness_rescale_of {g : ℂ⟦X⟧} {σ r : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hr : 0 < r)
    (hm : ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ (g.rescale (σ : ℂ)).radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * (g.rescale (σ : ℂ)).evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤
          n) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 (σ * r)) ∧
      (∃ r₀ > 0, r₀ ≤ σ * r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) (σ * r),
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
          (Metric.ball 0 (σ * r)) z) 0).toNat) ≤ n := by
  obtain ⟨P, hP, h, hh, ⟨r₀, hr₀, _, hr₀rad, heq⟩, hcnt⟩ := hm
  let r₀' : ℝ := min r₀ (r / 2)
  have hr₀_pos : 0 < r₀' := lt_min hr₀ (half_pos hr)
  have hr₀_le : r₀' ≤ r := (min_le_right _ _).trans (half_le_self hr.le)
  have hr₀_rad : ENNReal.ofReal r₀' ≤ (g.rescale (σ : ℂ)).radius :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad
  have heq₀ : ∀ z ∈ Metric.ball (0 : ℂ) r₀',
      P.eval z * (g.rescale (σ : ℂ)).evalSeries z = h z := fun z hz ↦
    heq z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  let P' : ℂ[X] := P.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)
  let h' : ℂ → ℂ := fun w ↦ h ((σ⁻¹ : ℂ) * w)
  obtain ⟨hP', hh', hr₀', hr₀r', hr₀rad', heq'⟩ :=
    hasMeromorphicWitness_rescale_aux hσ hP hh hr₀_pos hr₀_le hr₀_rad heq₀
  refine ⟨P', hP', h', hh', ⟨σ * r₀', hr₀', hr₀r', hr₀rad', heq'⟩, ?_⟩
  have hmero : MeromorphicOn (fun z ↦ h z / P.eval z) (Metric.ball 0 r) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hmero' : MeromorphicOn (fun w ↦ h' w / P'.eval w) (Metric.ball 0 (σ * r)) :=
    hh'.meromorphicOn.div
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P').mono (Set.subset_univ _)).meromorphicOn
  let e : ℂ ≃ ℂ := Equiv.mulLeft₀ (σ : ℂ) hσ_c
  have he_mem : ∀ z : ℂ, e z ∈ Metric.ball (0 : ℂ) (σ * r) ↔ z ∈ Metric.ball (0 : ℂ) r := by
    intro z
    simp only [e, Equiv.mulLeft₀_apply, Metric.mem_ball, dist_zero_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hσ.le]
    exact mul_lt_mul_iff_right₀ hσ
  have hcomp_eq : (fun z ↦ h z / P.eval z) =
      (fun w ↦ h' w / P'.eval w) ∘ (fun z : ℂ ↦ (σ : ℂ) * z) := by
    ext z
    simp only [Function.comp_apply, P', h', _root_.Polynomial.eval_comp,
      _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]
    rw [← mul_assoc, inv_mul_cancel₀ hσ_c, one_mul]
  let f : ℂ → ℕ := fun z ↦
    (-min (MeromorphicOn.divisor (fun z' ↦ h z' / P.eval z') (Metric.ball 0 r) z) 0).toNat
  let f' : ℂ → ℕ := fun w ↦
    (-min (MeromorphicOn.divisor (fun w' ↦ h' w' / P'.eval w') (Metric.ball 0 (σ * r)) w) 0).toNat
  have hf_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, f z = f' (e z) := by
    intro z hz
    have hez : e z ∈ Metric.ball (0 : ℂ) (σ * r) := (he_mem z).mpr hz
    have hmul_an : AnalyticAt ℂ (fun x : ℂ ↦ (σ : ℂ) * x) z :=
      analyticAt_const.mul analyticAt_id
    have hderiv : deriv (fun x : ℂ ↦ (σ : ℂ) * x) z ≠ 0 := by
      have hd : HasDerivAt (fun x : ℂ ↦ (σ : ℂ) * x) (σ : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (σ : ℂ)
      rw [hd.deriv]
      exact hσ_c
    have hord : meromorphicOrderAt (fun z' ↦ h z' / P.eval z') z =
        meromorphicOrderAt (fun w' ↦ h' w' / P'.eval w') (e z) := by
      rw [hcomp_eq]
      exact meromorphicOrderAt_comp_of_deriv_ne_zero hmul_an hderiv
    dsimp only [f, f']
    rw [hmero.divisor_apply hz, hmero'.divisor_apply hez, hord]
  have hsum_eq : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, f z) =
      ∑ᶠ w ∈ Metric.ball (0 : ℂ) (σ * r), f' w := by
    rw [finsum_mem_def, finsum_mem_def,
      ← finsum_comp_equiv e (f := fun w ↦ (Metric.ball 0 (σ * r)).indicator f' w)]
    refine finsum_congr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((he_mem z).mpr hz), hf_eq z hz]
    · rw [Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (fun hmem ↦ hz ((he_mem z).mp hmem))]
  exact hsum_eq ▸ hcnt

/-- Positive real rescaling: a meromorphic witness with at most `n` poles for `g` on
`Metric.ball 0 (σ * r)` (`σ > 0`, `r > 0`) transfers to `g.rescale (σ : ℂ)` on `Metric.ball 0 r`. -/
theorem hasMeromorphicWitness_rescale_mp {g : ℂ⟦X⟧} {σ r : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hr : 0 < r)
    (hm : ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 (σ * r)) ∧
      (∃ r₀ > 0, r₀ ≤ σ * r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) (σ * r),
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
          (Metric.ball 0 (σ * r)) z) 0).toNat) ≤ n) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ (g.rescale (σ : ℂ)).radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * (g.rescale (σ : ℂ)).evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤
          n := by
  have hm' := hasMeromorphicWitness_rescale_of (g := g.rescale (σ : ℂ)) (inv_pos.mpr hσ)
    (mul_pos hσ hr) (by rwa [Complex.ofReal_inv, rescale_rescale_inv hσ])
  rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at hm'

/-! ### 2. Factorization at zero and multiplication by `X ^ r` -/

private lemma hasFPowerSeriesOnBall_evalSeries_of_le_radius {g : ℂ⟦X⟧} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hle : ENNReal.ofReal r₀ ≤ g.radius) :
    HasFPowerSeriesOnBall g.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g) 0 (ENNReal.ofReal r₀) := by
  have hrad_pos : 0 < g.radius := (ENNReal.ofReal_pos.mpr hr₀).trans_le hle
  have hrad : ENNReal.ofReal r₀ ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).radius := by
    rwa [← radius_eq_radius_ofScalars ℂ g]
  have hball := (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).hasFPowerSeriesOnBall
    (by rw [← radius_eq_radius_ofScalars ℂ g]; exact hrad_pos)
  have hfun : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).sum = g.evalSeries := by
    ext z; exact (evalSeries_eq_ofScalarsSum g z).symm
  rw [hfun] at hball
  exact hball.mono (ENNReal.ofReal_pos.mpr hr₀) hrad

private lemma analyticAt_evalSeries_zero_of_radius_pos {g : ℂ⟦X⟧} (hg : 0 < g.radius) :
    AnalyticAt ℂ g.evalSeries 0 := by
  obtain ⟨r, hr, hle⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (by simpa using hr)
  exact (hasFPowerSeriesOnBall_evalSeries_of_le_radius hr_pos
    (by simpa using hle.le)).analyticAt

private lemma eventually_eval_ne_zero_nhdsNE {Q : ℂ[X]} (hQ : Q ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Q.eval w ≠ 0 := by
  let S : Finset ℂ := Q.roots.toFinset.erase z
  have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hz_mem : z ∈ (S : Set ℂ)ᶜ := by simp [S]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hz_mem),
    self_mem_nhdsWithin] with w hw hne hroot
  exact hw (Finset.mem_erase.mpr
    ⟨hne, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hQ).mpr hroot)⟩)

/-- Every nonzero complex power series factors as `X ^ r * g₀` with `g₀.coeff 0 ≠ 0`. -/
theorem exists_X_pow_mul_coeff_zero_ne_zero {g : ℂ⟦X⟧} (hg : g ≠ 0) :
    ∃ (r : ℕ) (g₀ : ℂ⟦X⟧), g = (_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀ ∧ g₀.coeff 0 ≠ 0 :=
  ⟨g.order.toNat, g.divXPowOrder, X_pow_order_mul_divXPowOrder.symm, by
    simpa using coeff_order hg⟩

private lemma isRestricted_X_pow_mul_iff (r : ℕ) (g₀ : ℂ⟦X⟧) (c : ℝ) :
    ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).IsRestricted c ↔ g₀.IsRestricted c := by
  by_cases hc : c = 0
  · subst hc
    simp only [isRestricted_iff']
    constructor <;> intro _ <;>
      exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Filter.eventually_ge_atTop 1)
        fun n hn ↦ by simp [zero_pow (by omega : n ≠ 0)])
  · rw [← isRestricted_abs_iff, isRestricted_iff', ← isRestricted_abs_iff, isRestricted_iff']
    have hc_pow : |c| ^ r ≠ 0 := pow_ne_zero r (abs_ne_zero.mpr hc)
    rw [← tendsto_add_atTop_iff_nat r]
    have hcongr : (fun n : ℕ ↦
          ‖coeff (n + r) ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀)‖ * |c| ^ (n + r)) =
        fun n : ℕ ↦ (‖coeff n g₀‖ * |c| ^ n) * |c| ^ r := by
      ext n
      rw [_root_.PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left r n),
        Nat.add_sub_cancel, pow_add]
      ring
    rw [hcongr]
    exact ⟨fun h ↦ by simpa [hc_pow] using h.div_const (|c| ^ r),
      fun h ↦ by simpa using h.mul_const (|c| ^ r)⟩

private lemma radius_X_pow_mul (r : ℕ) (g₀ : ℂ⟦X⟧) :
    ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).radius = g₀.radius := by
  simp only [radius_def, isRestricted_X_pow_mul_iff]

private lemma evalSeries_X_pow_mul {r : ℕ} {g₀ : ℂ⟦X⟧} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀rad : ENNReal.ofReal r₀ ≤ g₀.radius) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
    ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).evalSeries z = z ^ r * g₀.evalSeries z := by
  have hg₀_disc : g₀.OnOpenDisc r₀ := by
    rw [onOpenDisc_iff]
    intro s hs hsr
    refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hr₀rad)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hsr
  have hX_disc : ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r).OnOpenDisc r₀ := onOpenDisc_X.pow r
  have hmul := hX_disc.evalAt_mul hg₀_disc (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  simp only [← evalSeries_eq_evalAt] at hmul
  have hX_eval : ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r).evalSeries z = z ^ r := by
    rw [show ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r) =
      ((_root_.Polynomial.X ^ r : ℂ[X]) : ℂ⟦X⟧) by simp, evalSeries_coe,
      _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]
  rwa [hX_eval] at hmul

/-- Multiplying a power series `g₀` with positive convergence radius by `X ^ r` transfers a
meromorphic witness with at most `n` poles on `Metric.ball 0 R` (`0 < R`) from `g₀` to
`X ^ r * g₀`. -/
theorem hasMeromorphicWitness_X_pow_mul_of {r n : ℕ} {g₀ : ℂ⟦X⟧} {R : ℝ}
    (hg₀ : 0 < g₀.radius) (hR : 0 < R)
    (hm : ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
      (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g₀.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g₀.evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤
          n) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
      (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).radius ∧
        ∀ z ∈ Metric.ball 0 r₀,
          P.eval z * ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤
          n := by
  obtain ⟨P, hP, h, hh, ⟨r₀, hr₀, _, hr₀rad, heq⟩, hcnt⟩ := hm
  let h' : ℂ → ℂ := fun w ↦ w ^ r * h w
  have hh' : AnalyticOnNhd ℂ h' (Metric.ball 0 R) := (analyticOnNhd_id.pow r).mul hh
  let r₀' : ℝ := min r₀ (R / 2)
  have hr₀' : 0 < r₀' := lt_min hr₀ (half_pos hR)
  have hr₀'R : r₀' ≤ R := (min_le_right _ _).trans (half_le_self hR.le)
  have hr₀'rad : ENNReal.ofReal r₀' ≤ g₀.radius :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad
  have heq' : ∀ z ∈ Metric.ball (0 : ℂ) r₀',
      P.eval z * ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).evalSeries z = h' z := fun z hz ↦ by
    have hz₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
    dsimp only [h']
    rw [evalSeries_X_pow_mul hr₀ hr₀rad hz₀, mul_left_comm, heq z hz₀]
  refine ⟨P, hP, h', hh', ⟨r₀', hr₀', hr₀'R, (radius_X_pow_mul r g₀).symm ▸ hr₀'rad, heq'⟩, ?_⟩
  have hmero : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 R) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hmero' : MeromorphicOn (fun w ↦ h' w / P.eval w) (Metric.ball 0 R) :=
    hh'.meromorphicOn.div
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hsum_eq : (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h' w / P.eval w) (Metric.ball 0 R) z) 0).toNat) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat := by
    refine finsum_mem_congr rfl fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      have hev_g₀ : (fun w ↦ h w / P.eval w) =ᶠ[𝓝[≠] (0 : ℂ)] g₀.evalSeries := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hr₀),
          eventually_eval_ne_zero_nhdsNE hP 0] with w hw hPw
        rw [← heq w hw, mul_div_cancel_left₀ _ hPw]
      have hg₀_an0 : AnalyticAt ℂ g₀.evalSeries 0 := analyticAt_evalSeries_zero_of_radius_pos hg₀
      have hord0 : 0 ≤ meromorphicOrderAt (fun w ↦ h w / P.eval w) 0 := by
        rw [meromorphicOrderAt_congr hev_g₀]
        exact hg₀_an0.meromorphicOrderAt_nonneg
      have hord1 : 0 ≤ meromorphicOrderAt (fun w ↦ h' w / P.eval w) 0 := by
        have hfn : (fun w ↦ h' w / P.eval w) =
            (fun w : ℂ ↦ w ^ r) * (fun w ↦ h w / P.eval w) := by
          ext w; simp [h', mul_div_assoc]
        have han_pow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ r) 0 := analyticAt_id.pow r
        rw [hfn, meromorphicOrderAt_mul han_pow.meromorphicAt (hmero 0 hz)]
        exact add_nonneg han_pow.meromorphicOrderAt_nonneg hord0
      have hd0 : 0 ≤ MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) 0 := by
        rw [hmero.divisor_apply hz]; exact WithTop.untop₀_nonneg.mpr hord0
      have hd1 : 0 ≤ MeromorphicOn.divisor (fun w ↦ h' w / P.eval w) (Metric.ball 0 R) 0 := by
        rw [hmero'.divisor_apply hz]; exact WithTop.untop₀_nonneg.mpr hord1
      rw [min_eq_right hd0, min_eq_right hd1]
    · have hfn : (fun w ↦ h' w / P.eval w) =
          (fun w : ℂ ↦ w ^ r) * (fun w ↦ h w / P.eval w) := by
        ext w; simp [h', mul_div_assoc]
      have han_pow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ r) z := analyticAt_id.pow r
      have hord : meromorphicOrderAt (fun w ↦ h' w / P.eval w) z =
          meromorphicOrderAt (fun w ↦ h w / P.eval w) z := by
        rw [hfn]
        exact meromorphicOrderAt_mul_of_ne_zero han_pow (pow_ne_zero r hz0)
      rw [hmero'.divisor_apply hz, hmero.divisor_apply hz, hord]
  exact hsum_eq ▸ hcnt

/-- Multiplying a power series `g₀` with positive convergence radius by `X ^ r` transfers a
meromorphic witness with at most `n` poles on `Metric.ball 0 R` (`0 < R`) from `X ^ r * g₀` back
to `g₀`. -/
theorem hasMeromorphicWitness_X_pow_mul_mp {r n : ℕ} {g₀ : ℂ⟦X⟧} {R : ℝ}
    (hg₀ : 0 < g₀.radius) (hR : 0 < R)
    (hm : ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
      (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).radius ∧
        ∀ z ∈ Metric.ball 0 r₀,
          P.eval z * ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀).evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤
          n) :
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
      (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g₀.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g₀.evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤
          n := by
  obtain ⟨P, hP, h, hh, ⟨r₀, hr₀, _, hr₀rad, heq⟩, hcnt⟩ := hm
  rw [radius_X_pow_mul] at hr₀rad
  let P' : ℂ[X] := P * _root_.Polynomial.X ^ r
  have hP' : P' ≠ 0 := mul_ne_zero hP (pow_ne_zero r _root_.Polynomial.X_ne_zero)
  let r₀' : ℝ := min r₀ (R / 2)
  have hr₀' : 0 < r₀' := lt_min hr₀ (half_pos hR)
  have hr₀'R : r₀' ≤ R := (min_le_right _ _).trans (half_le_self hR.le)
  have hr₀'rad : ENNReal.ofReal r₀' ≤ g₀.radius :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad
  have heq' : ∀ z ∈ Metric.ball (0 : ℂ) r₀', P'.eval z * g₀.evalSeries z = h z := fun z hz ↦ by
    have hz₀ : z ∈ Metric.ball (0 : ℂ) r₀ := Metric.ball_subset_ball (min_le_left _ _) hz
    have hez := heq z hz₀
    rw [evalSeries_X_pow_mul hr₀ hr₀rad hz₀] at hez
    simpa [P', _root_.Polynomial.eval_mul, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
      mul_assoc] using hez
  refine ⟨P', hP', h, hh, ⟨r₀', hr₀', hr₀'R, hr₀'rad, heq'⟩, ?_⟩
  have hmero : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 R) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hmero' : MeromorphicOn (fun w ↦ h w / P'.eval w) (Metric.ball 0 R) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P').mono (Set.subset_univ _)).meromorphicOn
  have hsum_eq : (∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P'.eval w) (Metric.ball 0 R) z) 0).toNat) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) R,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat := by
    refine finsum_mem_congr rfl fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      have hg₀_an0 : AnalyticAt ℂ g₀.evalSeries 0 := analyticAt_evalSeries_zero_of_radius_pos hg₀
      have hev_g₀ : (fun w ↦ h w / P'.eval w) =ᶠ[𝓝[≠] (0 : ℂ)] g₀.evalSeries := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hr₀'),
          eventually_eval_ne_zero_nhdsNE hP' 0] with w hw hPw
        rw [← heq' w hw, mul_div_cancel_left₀ _ hPw]
      have hord' : 0 ≤ meromorphicOrderAt (fun w ↦ h w / P'.eval w) 0 := by
        rw [meromorphicOrderAt_congr hev_g₀]
        exact hg₀_an0.meromorphicOrderAt_nonneg
      have hev_xr : (fun w ↦ h w / P.eval w) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun w ↦ w ^ r * g₀.evalSeries w := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hr₀),
          eventually_eval_ne_zero_nhdsNE hP 0] with w hw hPw
        have hew := heq w hw
        rw [evalSeries_X_pow_mul hr₀ hr₀rad hw] at hew
        rw [← hew, mul_div_cancel_left₀ _ hPw]
      have hord : 0 ≤ meromorphicOrderAt (fun w ↦ h w / P.eval w) 0 := by
        rw [meromorphicOrderAt_congr hev_xr]
        exact ((analyticAt_id.pow r).mul hg₀_an0).meromorphicOrderAt_nonneg
      have hd' : 0 ≤ MeromorphicOn.divisor (fun w ↦ h w / P'.eval w) (Metric.ball 0 R) 0 := by
        rw [hmero'.divisor_apply hz]; exact WithTop.untop₀_nonneg.mpr hord'
      have hd : 0 ≤ MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 R) 0 := by
        rw [hmero.divisor_apply hz]; exact WithTop.untop₀_nonneg.mpr hord
      rw [min_eq_right hd', min_eq_right hd]
    · have hev_mul : (fun w ↦ h w / P.eval w) =ᶠ[𝓝[≠] z]
          (fun w : ℂ ↦ w ^ r) * (fun w ↦ h w / P'.eval w) := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (isOpen_ne.mem_nhds hz0)] with w hw0
        dsimp only [Pi.mul_apply, P']
        rw [_root_.Polynomial.eval_mul, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
          div_mul_eq_div_div, mul_div_cancel₀ _ (pow_ne_zero r hw0)]
      have han_pow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ r) z := analyticAt_id.pow r
      have hord : meromorphicOrderAt (fun w ↦ h w / P.eval w) z =
          meromorphicOrderAt (fun w ↦ h w / P'.eval w) z := by
        rw [meromorphicOrderAt_congr hev_mul]
        exact meromorphicOrderAt_mul_of_ne_zero han_pow (pow_ne_zero r hz0)
      rw [hmero'.divisor_apply hz, hmero.divisor_apply hz, hord]
  exact hsum_eq ▸ hcnt

/-! ### 3. Baker Padé approximants and uniform zero clustering under rescaling and `X ^ r` -/

private lemma coe_comp_C_mul_X (p : ℂ[X]) (a : ℂ) :
    ((p.comp (_root_.Polynomial.C a * _root_.Polynomial.X) : ℂ[X]) : ℂ⟦X⟧) =
      _root_.PowerSeries.rescale a (p : ℂ⟦X⟧) := by
  induction p using _root_.Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.Polynomial.add_comp, _root_.Polynomial.coe_add, map_add, hp, hq]
  | monomial n c =>
    ext k
    rw [_root_.Polynomial.coeff_coe, _root_.Polynomial.monomial_comp, mul_pow,
      ← _root_.Polynomial.C_pow, ← mul_assoc, ← _root_.Polynomial.C_mul,
      _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow, coeff_rescale,
      _root_.Polynomial.coeff_coe, _root_.Polynomial.coeff_monomial_apply]
    by_cases hk : k = n
    · subst hk; simp [mul_comm]
    · simp [hk, Ne.symm hk]

/-- Lifting a Baker `[m, n]`-Padé approximant `(P₁, Q₁)` of `g₀.rescale (σ : ℂ)` (`σ > 0`) to
a Baker `[m + r, n]`-Padé approximant of `X ^ r * g₀`. -/
theorem isBakerPadeApprox_X_pow_mul_comp {r m n : ℕ} {g₀ : ℂ⟦X⟧} {σ : ℝ} (hσ : 0 < σ)
    {P₁ Q₁ : ℂ[X]} (hPade : IsBakerPadeApprox (g₀.rescale (σ : ℂ)) m n P₁ Q₁) :
    IsBakerPadeApprox ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀) (m + r) n
      (_root_.Polynomial.X ^ r * P₁.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X))
      (Q₁.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)) := by
  obtain ⟨hP₁_deg, hQ₁_deg, hQ₁_unit, hcoeff⟩ := hPade
  have hσ_inv : (σ⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hdeg_comp : ∀ R : ℂ[X],
      (R.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)).natDegree = R.natDegree :=
    fun R ↦ by
      simpa using _root_.Polynomial.natDegree_comp_C_mul_X_add_C hσ_inv (0 : ℂ) R
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact _root_.Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (_root_.Polynomial.natDegree_X_pow_le r)
        ((hdeg_comp P₁).trans_le hP₁_deg)).trans_eq (Nat.add_comm r m))
  · exact (hdeg_comp Q₁).trans_le hQ₁_deg
  · simpa [_root_.Polynomial.eval_comp] using hQ₁_unit
  · intro k hk
    let P' : ℂ[X] :=
      _root_.Polynomial.X ^ r * P₁.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)
    let Q' : ℂ[X] := Q₁.comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)
    have hid : (Q' : ℂ⟦X⟧) * ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀) - (P' : ℂ⟦X⟧) =
        (_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * _root_.PowerSeries.rescale (σ⁻¹ : ℂ)
          ((Q₁ : ℂ⟦X⟧) * g₀.rescale (σ : ℂ) - (P₁ : ℂ⟦X⟧)) := by
      have hg₀_eq : g₀ = _root_.PowerSeries.rescale (σ⁻¹ : ℂ) (g₀.rescale (σ : ℂ)) :=
        (rescale_rescale_inv hσ).symm
      rw [map_sub, map_mul, ← coe_comp_C_mul_X Q₁ (σ⁻¹ : ℂ), ← coe_comp_C_mul_X P₁ (σ⁻¹ : ℂ),
        ← hg₀_eq]
      dsimp only [P', Q']
      rw [_root_.Polynomial.coe_mul, _root_.Polynomial.coe_pow, _root_.Polynomial.coe_X]
      ring
    change ((Q' : ℂ⟦X⟧) * ((_root_.PowerSeries.X : ℂ⟦X⟧) ^ r * g₀) - (P' : ℂ⟦X⟧)).coeff k = 0
    rw [hid, _root_.PowerSeries.coeff_X_pow_mul']
    split_ifs with hrk
    · rw [coeff_rescale, hcoeff (k - r) (by omega), mul_zero]
    · rfl

end PaperLib.PowerSeries

namespace PaperLib.Polynomial

/-- If `P l` clusters uniformly at the unit circle `1`, then the rescaled sequence
`l ↦ (P l).comp (C (σ⁻¹ : ℂ) * X)` (`σ > 0`) clusters uniformly at radius `σ`. -/
theorem clustersUniformlyAt_comp_C_mul_X {P : ℕ → ℂ[X]} {σ : ℝ} (hσ : 0 < σ)
    (hClust : ClustersUniformlyAt P 1) :
    ClustersUniformlyAt
      (fun l ↦ (P l).comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)) σ := by
  have hσ_inv : (σ⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hdeg : ∀ l,
      ((P l).comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)).natDegree =
        (P l).natDegree := fun l ↦ by
    simpa using _root_.Polynomial.natDegree_comp_C_mul_X_add_C hσ_inv (0 : ℂ) (P l)
  have hroots : ∀ l, ((P l).comp (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)).roots =
      (P l).roots.map (fun z : ℂ ↦ (σ : ℂ) * z) := fun l ↦ by
    have h := roots_comp_C_mul_X_add_C (P l) (σ⁻¹ : ℂ) 0 hσ_inv.isUnit
    simpa [Ring.inverse_eq_inv'] using h
  have hreal_eq : ∀ (l : ℕ) (s t : Set ℂ),
      (∀ z : ℂ, ((σ : ℂ) * z ∈ s) ↔ z ∈ t) →
      ((P l).comp
        (_root_.Polynomial.C (σ⁻¹ : ℂ) * _root_.Polynomial.X)).zeroCountingMeasure.real s =
        (P l).zeroCountingMeasure.real t := fun l s t hiff ↦ by
    classical
    rw [zeroCountingMeasure_real_apply, zeroCountingMeasure_real_apply, hdeg l, hroots l,
      Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    congr 2
    exact Multiset.countP_congr rfl fun z _ ↦ by simpa using hiff z
  rw [clustersUniformlyAt_iff]
  refine ⟨fun ρ hρ ↦ ?_, fun θ φ hθ hθφ hφ ↦ ?_⟩
  · refine (hClust.1 ρ hρ).congr fun l ↦ (hreal_eq l (Complex.circleAnnulus σ ρ)
        (Complex.circleAnnulus 1 ρ) fun z ↦ ?_).symm
    simp only [Complex.mem_circleAnnulus_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hσ.le, mul_one]
    rw [mul_comm (1 - ρ) σ, mul_comm (1 + ρ) σ, mul_lt_mul_iff_right₀ hσ,
      mul_lt_mul_iff_right₀ hσ]
  · refine (hClust.2 θ φ hθ hθφ hφ).congr fun l ↦ (hreal_eq l (Complex.circleSector θ φ)
        (Complex.circleSector θ φ) fun z ↦ ?_).symm
    simp only [Complex.mem_circleSector_iff]
    constructor
    · rintro ⟨t, ht, r, hr, htz⟩
      refine ⟨t, ht, σ⁻¹ * r, mul_pos (inv_pos.mpr hσ) hr, ?_⟩
      rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, ← htz, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), one_mul]
    · rintro ⟨t, ht, r, hr, rfl⟩
      exact ⟨t, ht, σ * r, mul_pos hσ hr, by push_cast; ring⟩

/-- Multiplying a uniformly clustering polynomial sequence `P l` (with `natDegree (P l) → ∞`) by
a fixed power `X ^ r` preserves uniform clustering at `σ > 0`. -/
theorem clustersUniformlyAt_X_pow_mul {r : ℕ} {P : ℕ → ℂ[X]} {σ : ℝ} (hσ : 0 < σ)
    (hdeg : Filter.Tendsto (fun l ↦ (P l).natDegree) Filter.atTop Filter.atTop)
    (hClust : ClustersUniformlyAt P σ) :
    ClustersUniformlyAt (fun l ↦ _root_.Polynomial.X ^ r * P l) σ := by
  classical
  have hreal_tendsto : ∀ {s : Set ℂ} {L : ℝ}, (0 : ℂ) ∉ s →
      Tendsto (fun l ↦ (P l).zeroCountingMeasure.real s) atTop (𝓝 L) →
      Tendsto (fun l ↦ (_root_.Polynomial.X ^ r * P l).zeroCountingMeasure.real s) atTop (𝓝 L) := by
    intro s L h0 htL
    have hcnt_rep : (Multiset.replicate r (0 : ℂ)).countP (· ∈ s) = 0 :=
      Multiset.countP_eq_zero.mpr fun z hz ↦ by
        rw [Multiset.eq_of_mem_replicate hz]; exact h0
    have hadd_nat : Tendsto (fun l ↦ ((r : ℝ) + ((P l).natDegree : ℝ))) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.comp hdeg)
    have hterm : Tendsto (fun l ↦ ((P l).natDegree : ℝ) / ((r : ℝ) + (P l).natDegree))
        atTop (𝓝 1) := by
      have hsub : Tendsto (fun l ↦ 1 - (r : ℝ) / ((r : ℝ) + (P l).natDegree)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hadd_nat)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [hdeg.eventually_ge_atTop 1] with l hl
      have hpos : (r : ℝ) + (P l).natDegree ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hcomb : Tendsto (fun l ↦ ((P l).natDegree : ℝ) / ((r : ℝ) + (P l).natDegree) *
        (P l).zeroCountingMeasure.real s) atTop (𝓝 (1 * L)) := hterm.mul htL
    rw [one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hdeg.eventually_ge_atTop 1] with l hl
    have hPl : P l ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (P l).natDegree)
    have hXr : (_root_.Polynomial.X ^ r : ℂ[X]) ≠ 0 := pow_ne_zero r _root_.Polynomial.X_ne_zero
    have hdeg_mul : (_root_.Polynomial.X ^ r * P l).natDegree = r + (P l).natDegree := by
      rw [natDegree_mul hXr hPl, natDegree_X_pow]
    have hroots_mul : (_root_.Polynomial.X ^ r * P l).roots =
        Multiset.replicate r (0 : ℂ) + (P l).roots := by
      rw [roots_mul (mul_ne_zero hXr hPl), roots_X_pow, Multiset.nsmul_singleton]
    rw [zeroCountingMeasure_real_apply, zeroCountingMeasure_real_apply, hdeg_mul, hroots_mul,
      Multiset.countP_add, hcnt_rep, zero_add]
    push_cast
    have hPl_pos : ((P l).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hPl_pos]
  rw [clustersUniformlyAt_iff]
  refine ⟨fun ρ hρ ↦ ?_, fun θ φ hθ hθφ hφ ↦ ?_⟩
  · let ρ' : ℝ := min ρ (1 / 2)
    have hρ'0 : 0 < ρ' := lt_min hρ (by norm_num)
    have hρ'1 : ρ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h0_ann : (0 : ℂ) ∉ Complex.circleAnnulus σ ρ' := by
      simp only [Complex.mem_circleAnnulus_iff, norm_zero, not_and]
      intro hlt
      exact absurd (mul_pos (sub_pos.mpr hρ'1) hσ) (not_lt_of_ge hlt.le)
    have ht' := hreal_tendsto h0_ann (hClust.1 ρ' hρ'0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds ?_ ?_
    · filter_upwards [hdeg.eventually_ge_atTop 1] with l hl
      have hPl : P l ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (P l).natDegree)
      have hXr : (_root_.Polynomial.X ^ r : ℂ[X]) ≠ 0 := pow_ne_zero r _root_.Polynomial.X_ne_zero
      have hdeg_pos : 1 ≤ (_root_.Polynomial.X ^ r * P l).natDegree := by
        rw [natDegree_mul hXr hPl, natDegree_X_pow]; omega
      have : IsProbabilityMeasure (_root_.Polynomial.X ^ r * P l).zeroCountingMeasure :=
        isProbabilityMeasure_zeroCountingMeasure hdeg_pos
      exact MeasureTheory.measureReal_mono (Complex.circleAnnulus_mono hσ.le (min_le_left _ _))
    · filter_upwards [hdeg.eventually_ge_atTop 1] with l hl
      have hPl : P l ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (P l).natDegree)
      have hXr : (_root_.Polynomial.X ^ r : ℂ[X]) ≠ 0 := pow_ne_zero r _root_.Polynomial.X_ne_zero
      have hdeg_pos : 1 ≤ (_root_.Polynomial.X ^ r * P l).natDegree := by
        rw [natDegree_mul hXr hPl, natDegree_X_pow]; omega
      have : IsProbabilityMeasure (_root_.Polynomial.X ^ r * P l).zeroCountingMeasure :=
        isProbabilityMeasure_zeroCountingMeasure hdeg_pos
      exact MeasureTheory.measureReal_le_one
  · have h0_sec : (0 : ℂ) ∉ Complex.circleSector θ φ := by
      rintro ⟨t, _, u, hu, h0⟩
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.exp_ne_zero _) h0.symm
    exact hreal_tendsto h0_sec (hClust.2 θ φ hθ hθφ hφ)

end PaperLib.Polynomial
