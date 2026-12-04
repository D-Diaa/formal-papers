/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Cap Surface Measure, Dyadic Poisson Moments, and Derivative Estimates

On `E = EuclideanSpace ℝ (Fin (m + 1))` with unit sphere `S^m = Metric.sphere (0 : E) 1` and
surface measure `σ = (volume : Measure E).toSphere`, this module proves:
1. the spherical cap upper bound `σ({y ∈ S^m : ‖y - θ‖ < ρ}) ≤ C_cap * ρ ^ m`;
2. the dyadic `1/2`-Hölder Poisson moment estimate
   `∫_{S^m} K(r • θ, y) * √‖y - θ‖ dσ(y) ≤ C_mom * √(1 - r)` for `0 ≤ r < 1`;
3. sharp first- and second-order Fréchet derivative bounds on `ball 0 1` for `ballPoissonIntegral`.

## Main declarations

* `PaperLib.PDE.exists_toSphere_real_cap_le_pow`: spherical cap surface-measure bound.
* `PaperLib.PDE.exists_integral_ballPoissonKernel_mul_sqrt_le`: dyadic `1/2`-moment bound for the
  unit-ball Poisson kernel.
* `PaperLib.PDE.norm_fderiv_ballPoissonIntegral_sub_le`,
  `PaperLib.PDE.norm_fderiv_fderiv_ballPoissonIntegral_sub_le`: first- and second-derivative
  bounds for `ballPoissonIntegral`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.PDE

/-! ### 1. Spherical Cap Measure and Dyadic Poisson Moment -/

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Spherical cap surface-measure bound**: `σ({y ∈ S^m : ‖y - θ‖ < ρ}) ≤ C_cap * ρ ^ m`
uniformly over all `θ ∈ S^m` and `0 < ρ`. -/
theorem exists_toSphere_real_cap_le_pow (m : ℕ) :
    ∃ C_cap : ℝ, 0 < C_cap ∧
      ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {ρ : ℝ}, 0 < ρ →
        (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.real
          {y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 |
            ‖(y : EuclideanSpace ℝ (Fin (m + 1))) - θ‖ < ρ} ≤ C_cap * ρ ^ m := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := (volume : Measure E).toSphere
  have _ : Nontrivial E :=
    ⟨EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ), 0,
      fun h ↦ (one_ne_zero (α := ℝ)) (by simpa using congrArg (fun v : E ↦ v 0) h)⟩
  have hω : 0 < volume.real (ball (0 : E) 1) := TauCeti.volume_real_unitBall_pos (m + 1)
  let C₁ : ℝ := 2 ^ (2 * m + 1) * volume.real (ball (0 : E) 1)
  let C₂ : ℝ := (σ.real univ + 1) * 2 ^ m
  refine ⟨max C₁ C₂, lt_of_lt_of_le (by dsimp [C₁]; positivity) (le_max_left _ _),
    fun θ ρ hρ ↦ ?_⟩
  let S_cap : Set (sphere (0 : E) 1) := {y | ‖(y : E) - θ‖ < ρ}
  have hS_meas : MeasurableSet S_cap :=
    (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet
  by_cases hρ_half : ρ ≤ 1 / 2
  · let B : Set E := ball (θ : E) (2 * ρ)
    let f : E → ℝ≥0∞ := B.indicator 1
    have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume)
      (f := f) (measurable_one.indicator measurableSet_ball)
    rw [lintegral_indicator_one measurableSet_ball, finrank_euclideanSpace_fin,
      Nat.add_sub_cancel] at hpolar
    have hray : ∀ y ∈ S_cap,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m * ρ) ≤
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * f (r • (y : E)) := fun y hy ↦ by
      have hsub_I : Ioo (1 - ρ) 1 ⊆ Ioi (0 : ℝ) := fun r hr ↦ by rw [mem_Ioi]; linarith [hr.1]
      have hpt : ∀ r ∈ Ioo (1 - ρ) 1,
          ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ≤ ENNReal.ofReal (r ^ m) * f (r • (y : E)) :=
        fun r hr ↦ by
          have hr_half : 1 / 2 ≤ r := by linarith [hr.1]
          have hdist : r • (y : E) ∈ B := by
            rw [mem_ball, dist_eq_norm]
            have hdecomp : r • (y : E) - (θ : E) = (r - 1) • (y : E) + ((y : E) - θ) := by
              rw [sub_smul, one_smul]; abel
            rw [hdecomp]
            calc ‖(r - 1) • (y : E) + ((y : E) - θ)‖
                ≤ ‖(r - 1) • (y : E)‖ + ‖(y : E) - θ‖ := norm_add_le _ _
              _ = |r - 1| + ‖(y : E) - θ‖ := by
                  rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs]
              _ < ρ + ρ := by
                  rw [abs_of_neg (by linarith [hr.2])]
                  linarith [hr.1, show ‖(y : E) - θ‖ < ρ from hy]
              _ = 2 * ρ := by ring
          dsimp [f]
          rw [indicator_of_mem hdist, Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hr_half m)
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ m * ρ)
          = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * volume (Ioo (1 - ρ) 1) := by
              rw [Real.volume_Ioo, show 1 - (1 - ρ) = ρ by ring,
                ENNReal.ofReal_mul (by positivity)]
        _ = ∫⁻ _r in Ioo (1 - ρ) 1, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
              (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in Ioo (1 - ρ) 1, ENNReal.ofReal (r ^ m) * f (r • (y : E)) :=
              setLIntegral_mono' measurableSet_Ioo hpt
        _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) * f (r • (y : E)) :=
              lintegral_mono_set hsub_I
    have hsec : ENNReal.ofReal ((1 / 2 : ℝ) ^ m * ρ) * σ S_cap ≤ volume B := by
      rw [hpolar, ← setLIntegral_const S_cap]
      exact (setLIntegral_mono' hS_meas hray).trans
        (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hvolB : volume B = ENNReal.ofReal ((2 * ρ) ^ (m + 1)) * volume (ball (0 : E) 1) := by
      rw [Measure.addHaar_ball_of_pos (μ := volume) (θ : E) (mul_pos zero_lt_two hρ),
        finrank_euclideanSpace_fin]
    have hB_fin : volume B ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
    have htoR := ENNReal.toReal_mono hB_fin hsec
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hvolB, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at htoR
    change ((1 / 2 : ℝ) ^ m * ρ) * σ.real S_cap ≤ (2 * ρ) ^ (m + 1) * volume.real (ball (0 : E) 1)
      at htoR
    have hfac_pos : 0 < (1 / 2 : ℝ) ^ m * ρ := by positivity
    have hC1_le : σ.real S_cap ≤ C₁ * ρ ^ m := by
      refine le_of_mul_le_mul_left ?_ hfac_pos
      calc ((1 / 2 : ℝ) ^ m * ρ) * σ.real S_cap
          ≤ (2 * ρ) ^ (m + 1) * volume.real (ball (0 : E) 1) := htoR
        _ = ((1 / 2 : ℝ) ^ m * ρ) * (C₁ * ρ ^ m) := by
            dsimp [C₁]
            rw [div_pow, one_pow, mul_pow, pow_succ, pow_succ, pow_succ, two_mul, pow_add]
            field_simp
    exact (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hρ.le m)).trans' hC1_le
  · push Not at hρ_half
    have h1 : (1 : ℝ) ≤ 2 ^ m * ρ ^ m := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    calc σ.real S_cap ≤ σ.real univ :=
          measureReal_mono (subset_univ _) isCompact_univ.measure_lt_top.ne
      _ ≤ (σ.real univ + 1) * 1 := by linarith
      _ ≤ (σ.real univ + 1) * (2 ^ m * ρ ^ m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C₂ * ρ ^ m := by dsimp [C₂]; ring
      _ ≤ max C₁ C₂ * ρ ^ m :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hρ.le m)

/-- **Dyadic `1/2`-Hölder Poisson moment bound**:
`∫_{S^m} K(r • θ, y) * √‖y - θ‖ dσ(y) ≤ C_mom * √(1 - r)` for all `0 ≤ r < 1` and `θ ∈ S^m`. -/
theorem exists_integral_ballPoissonKernel_mul_sqrt_le (m : ℕ) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {r : ℝ}, 0 ≤ r → r < 1 →
        ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            TauCeti.ballPoissonKernel (m + 1)
              (r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) y *
              Real.sqrt ‖(y : EuclideanSpace ℝ (Fin (m + 1))) - θ‖
            ∂volume.toSphere ≤ C_mom * Real.sqrt (1 - r) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := (volume : Measure E).toSphere
  obtain ⟨C_cap, hC_cap, hcap⟩ := exists_toSphere_real_cap_le_pow m
  have hω : 0 < volume.real (ball (0 : E) 1) := TauCeti.volume_real_unitBall_pos (m + 1)
  have hq_lt1 : Real.sqrt 2 / 2 < 1 := by
    rw [div_lt_one zero_lt_two]
    exact (Real.sqrt_lt_sqrt zero_le_two (by norm_num : (2 : ℝ) < 4)).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have h1q_pos : 0 < 1 - Real.sqrt 2 / 2 := sub_pos.mpr hq_lt1
  let C_shell : ℝ :=
    (2 * (Real.sqrt 2) ^ (m + 2) * 2 ^ m * C_cap) /
      (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1))
  let C_far : ℝ := 1 + C_shell / (1 - Real.sqrt 2 / 2)
  let C_mom : ℝ := max (2 * Real.sqrt 2) C_far
  refine ⟨C_mom, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {r} hr0 hr1 θ ↦ ?_⟩
  have hrθ_lt : ‖r • (θ : E)‖ < 1 := by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0]
    exact hr1
  have hKi : Integrable (fun y : sphere (0 : E) 1 ↦
      TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y) σ :=
    integrableOn_univ.mp (TauCeti.integrableOn_ballPoissonKernel _ univ)
  have hcont_int : Continuous (fun y : sphere (0 : E) 1 ↦
      TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt ‖(y : E) - θ‖) :=
    (TauCeti.continuous_ballPoissonKernel_on_sphere _).mul
      (Real.continuous_sqrt.comp ((continuous_subtype_val.sub continuous_const).norm))
  have hint_main : Integrable (fun y : sphere (0 : E) 1 ↦
      TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt ‖(y : E) - θ‖) σ :=
    hcont_int.integrable_of_hasCompactSupport (.of_compactSpace _)
  by_cases hr34 : r < 3 / 4
  · have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - r) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc ∫ y, TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt ‖(y : E) - θ‖ ∂σ
        ≤ ∫ y, TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt 2 ∂σ := by
          refine integral_mono hint_main (hKi.mul_const _) fun y ↦ ?_
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
            (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt y).le
          calc ‖(y : E) - θ‖ ≤ ‖(y : E)‖ + ‖(θ : E)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere θ]; norm_num
      _ = Real.sqrt 2 := by
          rw [integral_mul_const, TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero m) hrθ_lt,
            one_mul]
      _ ≤ (2 * Real.sqrt 2) * Real.sqrt (1 - r) := by nlinarith [Real.sqrt_nonneg 2]
      _ ≤ C_mom * Real.sqrt (1 - r) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · push Not at hr34
    set δ : ℝ := 1 - r
    have hδ_pos : 0 < δ := sub_pos.mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have h2N : 2 < (2 : ℝ) ^ N * δ := by
      have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
      have hgt := (div_lt_iff₀ hδ_pos).mp hN
      nlinarith
    let f_int : sphere (0 : E) 1 → ℝ := fun y ↦
      TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt ‖(y : E) - θ‖
    let S₀ : Set (sphere (0 : E) 1) := {y | ‖(y : E) - θ‖ < δ}
    let A : ℕ → Set (sphere (0 : E) 1) := fun k ↦
      {y | (2 : ℝ) ^ k * δ ≤ ‖(y : E) - θ‖ ∧ ‖(y : E) - θ‖ < (2 : ℝ) ^ (k + 1) * δ}
    have hS₀_meas : MeasurableSet S₀ :=
      (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm)
        continuous_const).measurableSet
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
        ).measurableSet.inter
      (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm)
        continuous_const).measurableSet
    have hcov_le : ∀ y : sphere (0 : E) 1,
        f_int y ≤ S₀.indicator f_int y + ∑ k ∈ Finset.range N, (A k).indicator f_int y := fun y ↦ by
      by_cases hy0 : y ∈ S₀
      · rw [indicator_of_mem hy0]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
          indicator_nonneg (fun _ _ ↦ mul_nonneg
            (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt _).le (Real.sqrt_nonneg _)) y)
      · have hd_ge : δ ≤ ‖(y : E) - θ‖ := not_lt.mp hy0
        have hd_le2 : ‖(y : E) - θ‖ ≤ 2 := calc
          ‖(y : E) - θ‖ ≤ ‖(y : E)‖ + ‖(θ : E)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere θ]; norm_num
        have hex_k : ∃ k ∈ Finset.range N, y ∈ A k := by
          by_contra hnone
          push Not at hnone
          have hall : ∀ k ≤ N, (2 : ℝ) ^ k * δ ≤ ‖(y : E) - θ‖ := by
            intro k hk
            induction k with
            | zero => simpa using hd_ge
            | succ k ih =>
              have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le hk)
              have hnot := hnone k hk_mem
              dsimp [A] at hnot
              push Not at hnot
              exact hnot (ih (Nat.le_of_succ_le hk))
          linarith [hall N le_rfl]
        obtain ⟨k₀, hk₀_mem, hyk₀⟩ := hex_k
        have hsingle : f_int y ≤ ∑ k ∈ Finset.range N, (A k).indicator f_int y := by
          have heq_k : (A k₀).indicator f_int y = f_int y := indicator_of_mem hyk₀ f_int
          rw [← heq_k]
          exact Finset.single_le_sum (fun k _ ↦ indicator_nonneg (fun _ _ ↦ mul_nonneg
            (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt _).le (Real.sqrt_nonneg _)) y)
            hk₀_mem
        exact hsingle.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ mul_nonneg
          (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt _).le (Real.sqrt_nonneg _)) y))
    have hS₀_int_le : ∫ y, S₀.indicator f_int y ∂σ ≤ Real.sqrt δ := by
      have h1 : ∀ y : sphere (0 : E) 1,
          S₀.indicator f_int y ≤
            TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt δ := fun y ↦ by
        by_cases hy : y ∈ S₀
        · rw [indicator_of_mem hy]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hy))
            (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt y).le
        · rw [indicator_of_notMem hy]
          exact mul_nonneg (TauCeti.ballPoissonKernel_pos_on_sphere _ hrθ_lt y).le
            (Real.sqrt_nonneg _)
      calc ∫ y, S₀.indicator f_int y ∂σ
          ≤ ∫ y, TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y * Real.sqrt δ ∂σ :=
            integral_mono (hint_main.indicator hS₀_meas) (hKi.mul_const _) h1
        _ = Real.sqrt δ := by
            rw [integral_mul_const, TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero m) hrθ_lt,
              one_mul]
    have hAk_int_le : ∀ k : ℕ,
        ∫ y, (A k).indicator f_int y ∂σ ≤
          C_shell * (Real.sqrt 2 / 2) ^ k * Real.sqrt δ := fun k ↦ by
      set bk : ℝ := ((2 * δ) /
        (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1) *
          (((2 : ℝ) ^ k * δ / Real.sqrt 2) ^ (m + 1)))) *
        Real.sqrt ((2 : ℝ) ^ (k + 1) * δ)
      have hbk_nn : 0 ≤ bk := by dsimp [bk]; positivity
      have hpt_k : ∀ y : sphere (0 : E) 1,
          (A k).indicator f_int y ≤ (A k).indicator (fun _ ↦ bk) y := fun y ↦ by
        by_cases hy : y ∈ A k
        · rw [indicator_of_mem hy, indicator_of_mem hy]
          dsimp [f_int, bk]
          have hnorm_sq : ‖r • (θ : E) - y‖ ^ 2 = (1 - r) ^ 2 + r * ‖(y : E) - θ‖ ^ 2 := by
            rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere θ,
              norm_eq_of_mem_sphere y, mul_one, Real.norm_of_nonneg hr0, real_inner_smul_left,
              real_inner_comm (θ : E) y]
            ring
          have hlow_sq : (((2 : ℝ) ^ k * δ) / Real.sqrt 2) ^ 2 ≤ ‖r • (θ : E) - y‖ ^ 2 := by
            rw [div_pow, Real.sq_sqrt zero_le_two, hnorm_sq]
            have h1 : (2 : ℝ) ^ k * δ ≤ ‖(y : E) - θ‖ := hy.1
            have hsq : ((2 : ℝ) ^ k * δ) ^ 2 ≤ ‖(y : E) - θ‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            nlinarith
          have hlow_norm : ((2 : ℝ) ^ k * δ) / Real.sqrt 2 ≤ ‖r • (θ : E) - y‖ := by
            nlinarith [norm_nonneg (r • (θ : E) - y),
              show 0 ≤ ((2 : ℝ) ^ k * δ) / Real.sqrt 2 by positivity]
          have hK_le : TauCeti.ballPoissonKernel (m + 1) (r • (θ : E)) y ≤
              (2 * δ) / (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1) *
                (((2 : ℝ) ^ k * δ / Real.sqrt 2) ^ (m + 1))) := by
            rw [TauCeti.ballPoissonKernel_def, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hr0]
            have hnum : 1 - r ^ 2 ≤ 2 * δ := by dsimp [δ]; nlinarith
            have hden : (((2 : ℝ) ^ k * δ / Real.sqrt 2) ^ (m + 1)) ≤
                ‖r • (θ : E) - y‖ ^ (m + 1) :=
              pow_le_pow_left₀ (by positivity) hlow_norm (m + 1)
            exact div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hden (by positivity))
          exact mul_le_mul hK_le (Real.sqrt_le_sqrt hy.2.le) (Real.sqrt_nonneg _) (by positivity)
        · simp [indicator_of_notMem hy]
      have hcap_k : σ.real (A k) ≤ C_cap * ((2 : ℝ) ^ (k + 1) * δ) ^ m := by
        let B_k : Set (sphere (0 : E) 1) := {y | ‖(y : E) - θ‖ < (2 : ℝ) ^ (k + 1) * δ}
        have hsub_Ak : A k ⊆ B_k := fun y (hy : y ∈ A k) ↦ hy.2
        have hfin_Bk : σ B_k ≠ (∞ : ℝ≥0∞) :=
          ((measure_mono (subset_univ B_k)).trans_lt
            (isCompact_univ : IsCompact (univ : Set (sphere (0 : E) 1))).measure_lt_top).ne
        exact (measureReal_mono hsub_Ak hfin_Bk).trans (hcap θ (by positivity))
      calc ∫ y, (A k).indicator f_int y ∂σ
          ≤ ∫ y, (A k).indicator (fun _ ↦ bk) y ∂σ :=
            integral_mono (hint_main.indicator (hA_meas k))
              ((integrable_const bk).indicator (hA_meas k)) hpt_k
        _ = bk * σ.real (A k) := by
            rw [integral_indicator (hA_meas k), setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ bk * (C_cap * ((2 : ℝ) ^ (k + 1) * δ) ^ m) :=
            mul_le_mul_of_nonneg_left hcap_k hbk_nn
        _ = C_shell * (Real.sqrt 2 / 2) ^ k * Real.sqrt δ := by
            dsimp [bk, C_shell]
            have hs2_pow : ∀ j : ℕ, Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := fun j ↦ by
              induction j with
              | zero => simp
              | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
            have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ (k + 1) * δ) =
                Real.sqrt 2 * (Real.sqrt 2) ^ k * Real.sqrt δ := by
              rw [Real.sqrt_mul (by positivity), pow_succ', Real.sqrt_mul zero_le_two, hs2_pow k]
            rw [hsqrt_pow, div_pow, mul_pow, pow_succ ((2 : ℝ) ^ k) m, pow_succ δ m,
              pow_succ (Real.sqrt 2) m, pow_succ (2 : ℝ) k, mul_pow, mul_pow,
              div_pow (Real.sqrt 2) 2 k,
              show (Real.sqrt 2) ^ (m + 2) = (Real.sqrt 2) ^ m * Real.sqrt 2 * Real.sqrt 2 by
                rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ]]
            have h2k_ne : ((2 : ℝ) ^ k) ^ m ≠ 0 := by positivity
            have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hd_ne : δ ^ m ≠ 0 := by positivity
            have hδ_ne : δ ≠ 0 := hδ_pos.ne'
            have hs2m_ne : (Real.sqrt 2) ^ m ≠ 0 := by positivity
            have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
            have hN_ne : (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1)) ≠ 0 := by positivity
            field_simp [h2k_ne, h2_ne, hd_ne, hδ_ne, hs2m_ne, hs2_ne, hN_ne]
    have hgeom : ∑ k ∈ Finset.range N, (Real.sqrt 2 / 2) ^ k ≤ 1 / (1 - Real.sqrt 2 / 2) := by
      rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpos_pow : 0 ≤ (Real.sqrt 2 / 2) ^ N := by positivity
      exact div_le_div_of_nonneg_right (by linarith) h1q_pos.le
    calc ∫ y, f_int y ∂σ
        ≤ ∫ y, (S₀.indicator f_int y + ∑ k ∈ Finset.range N, (A k).indicator f_int y) ∂σ :=
          integral_mono hint_main
            ((hint_main.indicator hS₀_meas).add
              (integrable_sum_finset _ fun k _ ↦ hint_main.indicator (hA_meas k)))
            hcov_le
      _ = (∫ y, S₀.indicator f_int y ∂σ) +
            ∑ k ∈ Finset.range N, ∫ y, (A k).indicator f_int y ∂σ := by
          rw [integral_add (hint_main.indicator hS₀_meas)
            (integrable_sum_finset _ fun k _ ↦ hint_main.indicator (hA_meas k)),
            integral_sum_finset _ fun k _ ↦ hint_main.indicator (hA_meas k)]
      _ ≤ Real.sqrt δ +
            ∑ k ∈ Finset.range N, C_shell * (Real.sqrt 2 / 2) ^ k * Real.sqrt δ :=
          add_le_add hS₀_int_le (Finset.sum_le_sum fun k _ ↦ hAk_int_le k)
      _ = Real.sqrt δ + C_shell * (∑ k ∈ Finset.range N, (Real.sqrt 2 / 2) ^ k) * Real.sqrt δ := by
          congr 1; rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ Real.sqrt δ + C_shell * (1 / (1 - Real.sqrt 2 / 2)) * Real.sqrt δ :=
          add_le_add_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgeom (by dsimp [C_shell]; positivity))
            (Real.sqrt_nonneg _)) _
      _ = C_far * Real.sqrt δ := by dsimp [C_far]; ring
      _ ≤ C_mom * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-! ### 2. First and Second Fréchet Derivatives of `ballPoissonIntegral` -/

private lemma ballPoissonKernel_eq_rpow_norm_sq {m : ℕ}
    {w y : EuclideanSpace ℝ (Fin (m + 1))} (hwy : w ≠ y) :
    TauCeti.ballPoissonKernel (m + 1) w y =
      (((m + 1 : ℕ) : ℝ) * volume.real
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))⁻¹ *
        ((1 - ‖w‖ ^ 2) * (‖w - y‖ ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2))) := by
  have hpos : 0 < ‖w - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwy)
  have hrp : (‖w - y‖ ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) = (‖w - y‖ ^ (m + 1))⁻¹ := by
    rw [← Real.rpow_two ‖w - y‖, ← Real.rpow_mul hpos.le,
      show (2 : ℝ) * (-(((m + 1 : ℕ) : ℝ) / 2)) = -((m + 1 : ℕ) : ℝ) by ring,
      Real.rpow_neg hpos.le, Real.rpow_natCast]
  rw [TauCeti.ballPoissonKernel_def, hrp, div_eq_mul_inv, mul_inv]
  ring

private lemma norm_fderiv_and_second_ballPoissonKernel_le {m : ℕ}
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z‖ ≤
      ((m + 3 : ℝ) / (1 - ‖z‖)) * TauCeti.ballPoissonKernel (m + 1) z y ∧
    ‖fderiv ℝ (fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y)) z‖ ≤
      (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
        TauCeti.ballPoissonKernel (m + 1) z y := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hy_norm : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
  have hzy : z ≠ (y : E) := fun h ↦ by rw [h, hy_norm] at hz; exact lt_irrefl 1 hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hω : 0 < volume.real (ball (0 : E) 1) := TauCeti.volume_real_unitBall_pos (m + 1)
  set c_P : ℝ := (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1))⁻¹
  have hc_pos : 0 < c_P := by dsimp [c_P]; positivity
  set p : ℝ := -(((m + 1 : ℕ) : ℝ) / 2)
  let L_in : E →L[ℝ] E →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hLin_apply : ∀ u v : E, L_in u v = ⟪u, v⟫_ℝ := fun _ _ ↦ rfl
  have hLin_norm : ∀ u : E, ‖L_in u‖ = ‖u‖ := fun u ↦ (InnerProductSpace.toDual ℝ E).norm_map u
  have hLin_op : ‖L_in‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by rw [one_mul, hLin_norm]
  let A : E → ℝ := fun w ↦ 1 - ‖w‖ ^ 2
  let S : E → ℝ := fun w ↦ ‖w - (y : E)‖ ^ 2
  let B : E → ℝ := fun w ↦ (S w) ^ p
  let DA : E → E →L[ℝ] ℝ := fun w ↦ -(2 : ℝ) • L_in w
  let DB : E → E →L[ℝ] ℝ := fun w ↦ (2 * p * (S w) ^ (p - 1)) • L_in (w - (y : E))
  let D2A : E → E →L[ℝ] E →L[ℝ] ℝ := fun _ ↦ -(2 : ℝ) • L_in
  let D2B : E → E →L[ℝ] E →L[ℝ] ℝ := fun w ↦
    (4 * p * (p - 1) * (S w) ^ (p - 2)) • (L_in (w - (y : E))).smulRight (L_in (w - (y : E))) +
    (2 * p * (S w) ^ (p - 1)) • L_in
  have hA_fd : ∀ w : E, HasFDerivAt A (DA w) w := fun w ↦
    ((hasFDerivAt_const (1 : ℝ) w).sub (hasFDerivAt_id w).norm_sq).congr_fderiv
      (by ext v; simp [DA, hLin_apply, two_smul])
  have hS_fd : ∀ w : E, HasFDerivAt S ((2 : ℝ) • L_in (w - (y : E))) w := fun w ↦
    (((hasFDerivAt_id w).sub_const (y : E)).norm_sq).congr_fderiv
      (by ext v; simp [hLin_apply, two_smul])
  have hB_fd : ∀ w : E, w ≠ (y : E) → HasFDerivAt B (DB w) w := fun w hw ↦ by
    have hSw_pos : 0 < S w := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hSw_pos.ne')).comp_hasFDerivAt w
      (hS_fd w)
    exact hd.congr_fderiv (by ext v; simp [DB, smul_eq_mul]; ring)
  have hDA_fd : ∀ w : E, HasFDerivAt DA (D2A w) w := fun w ↦
    (L_in.hasFDerivAt (x := w)).const_smul (-(2 : ℝ))
  have hDB_fd : ∀ w : E, w ≠ (y : E) → HasFDerivAt DB (D2B w) w := fun w hw ↦ by
    have hSw_pos : 0 < S w := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
    have h1 : HasFDerivAt (fun u : E ↦ 2 * p * (S u) ^ (p - 1))
        ((4 * p * (p - 1) * (S w) ^ (p - 2)) • L_in (w - (y : E))) w := by
      have hd := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hSw_pos.ne')).const_mul
        (2 * p)).comp_hasFDerivAt w (hS_fd w)
      refine hd.congr_fderiv ?_
      ext v
      have hp2 : p - 1 - 1 = p - 2 := by ring
      rw [hp2]; simp [smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun u : E ↦ L_in (u - (y : E))) L_in w :=
      (((L_in.hasFDerivAt (x := w - (y : E))).comp w
        ((hasFDerivAt_id w).sub_const (y : E))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by ext u v; simp)
    exact (h1.smul h2).congr_fderiv (by ext u v; simp [D2B, smul_eq_mul]; ring)
  have hopen : IsOpen {w : E | w ≠ (y : E)} := isOpen_ne
  let DK : E → E →L[ℝ] ℝ := fun w ↦ c_P • (A w • DB w + B w • DA w)
  have hK_fd_all : ∀ w : E, w ≠ (y : E) →
      HasFDerivAt (fun u ↦ c_P * (A u * B u)) (DK w) w := fun w hw ↦ by
    have hprod := (hA_fd w).mul (hB_fd w hw)
    exact (hprod.const_mul c_P).congr_fderiv (by ext v; simp [DK, smul_eq_mul])
  have hev_DK : (fderiv ℝ fun w : E ↦ TauCeti.ballPoissonKernel (m + 1) w y) =ᶠ[𝓝 z] DK := by
    filter_upwards [hopen.mem_nhds hzy] with w hw
    have hev_w : (fun u : E ↦ TauCeti.ballPoissonKernel (m + 1) u y) =ᶠ[𝓝 w]
        fun u ↦ c_P * (A u * B u) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun u hu ↦
        ballPoissonKernel_eq_rpow_norm_sq hu
    rw [hev_w.fderiv_eq, (hK_fd_all w hw).fderiv]
  have hDK_z : fderiv ℝ (fun w : E ↦ TauCeti.ballPoissonKernel (m + 1) w y) z = DK z :=
    hev_DK.self_of_nhds
  have hD2K_fd : HasFDerivAt DK
      (c_P • (A z • D2B z + (DA z).smulRight (DB z) + (DB z).smulRight (DA z) + B z • D2A z))
      z := by
    have h1 := (hA_fd z).smul (hDB_fd z hzy)
    have h2 := (hB_fd z hzy).smul (hDA_fd z)
    exact ((h1.add h2).const_smul c_P).congr_fderiv (by
      ext u v; simp [smul_eq_mul]; ring)
  have hD2K_z : fderiv ℝ (fderiv ℝ fun w : E ↦ TauCeti.ballPoissonKernel (m + 1) w y) z =
      c_P • (A z • D2B z + (DA z).smulRight (DB z) + (DB z).smulRight (DA z) + B z • D2A z) := by
    rw [hev_DK.fderiv_eq, hD2K_fd.fderiv]
  set d := ‖z - (y : E)‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hd_ge : 1 - ‖z‖ ≤ d := by
    simpa [hy_norm, norm_sub_rev] using norm_sub_norm_le (y : E) z
  have hAz_ge : 1 - ‖z‖ ≤ A z := by
    dsimp [A]; nlinarith [norm_nonneg z]
  have hAz_pos : 0 < A z := h1z_pos.trans_le hAz_ge
  have hBz_pos : 0 < B z := Real.rpow_pos_of_pos (sq_pos_of_pos hd_pos) _
  have hKz_eq : TauCeti.ballPoissonKernel (m + 1) z y = c_P * (A z * B z) :=
    ballPoissonKernel_eq_rpow_norm_sq hzy
  have hDA_le : ‖DA z‖ ≤ 2 := by
    dsimp [DA]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two, hLin_norm]
    linarith [hz.le]
  have hD2A_le : ‖D2A z‖ ≤ 2 := by
    dsimp [D2A]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two]
    linarith
  have hSp1 : (S z) ^ (p - 1) = B z / d ^ 2 := by
    dsimp [B]
    rw [Real.rpow_sub (sq_pos_of_pos hd_pos), Real.rpow_one]
  have hSp2 : (S z) ^ (p - 2) = B z / d ^ 4 := by
    dsimp [B]
    rw [Real.rpow_sub (sq_pos_of_pos hd_pos), Real.rpow_ofNat]
    congr 1; dsimp [S, d]; ring
  have hDB_le : ‖DB z‖ ≤ (((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z := by
    dsimp [DB]
    rw [norm_smul, Real.norm_eq_abs, hLin_norm, hSp1]
    have habs : |2 * p * (B z / d ^ 2)| * d = ((m + 1 : ℕ) : ℝ) / d * B z := by
      dsimp [p]
      have hneg : 2 * (-(((m + 1 : ℕ) : ℝ) / 2)) * (B z / d ^ 2) =
          -(((m + 1 : ℕ) : ℝ) * (B z / d ^ 2)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      field_simp [hd_pos.ne']
    rw [habs]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h1z_pos hd_ge) hBz_pos.le
  have hD2B_le : ‖D2B z‖ ≤
      ((((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 4)) / (1 - ‖z‖) ^ 2) * B z := by
    dsimp [D2B]
    have hsm_norm : ‖(L_in (z - (y : E))).smulRight (L_in (z - (y : E)))‖ ≤ d ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, hLin_norm, sq]
    have ht1 : ‖(4 * p * (p - 1) * (S z) ^ (p - 2)) •
        (L_in (z - (y : E))).smulRight (L_in (z - (y : E)))‖ ≤
        (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) / d ^ 2) * B z := by
      rw [norm_smul, Real.norm_eq_abs, hSp2]
      have hc1 : 4 * p * (p - 1) = ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) := by
        dsimp [p]; push_cast; ring
      rw [hc1, abs_of_nonneg (by positivity)]
      calc (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) * (B z / d ^ 4)) *
            ‖(L_in (z - (y : E))).smulRight (L_in (z - (y : E)))‖
          ≤ (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) * (B z / d ^ 4)) * d ^ 2 :=
            mul_le_mul_of_nonneg_left hsm_norm (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) / d ^ 2) * B z := by
            field_simp [hd_pos.ne']
    have ht2 : ‖(2 * p * (S z) ^ (p - 1)) • L_in‖ ≤
        (((m + 1 : ℕ) : ℝ) / d ^ 2) * B z := by
      rw [norm_smul, Real.norm_eq_abs, hSp1]
      have hc2 : 2 * p * (B z / d ^ 2) = -(((m + 1 : ℕ) : ℝ) * (B z / d ^ 2)) := by
        dsimp [p]; ring
      rw [hc2, abs_neg, abs_of_nonneg (by positivity)]
      calc (((m + 1 : ℕ) : ℝ) * (B z / d ^ 2)) * ‖L_in‖
          ≤ (((m + 1 : ℕ) : ℝ) * (B z / d ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hLin_op (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) / d ^ 2) * B z := by ring
    have hd2_ge : (1 - ‖z‖) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ h1z_pos.le hd_ge 2
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 3) / d ^ 2) * B z +
            (((m + 1 : ℕ) : ℝ) / d ^ 2) * B z := add_le_add ht1 ht2
      _ = ((((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 4)) / d ^ 2) * B z := by ring
      _ ≤ ((((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 4)) / (1 - ‖z‖) ^ 2) * B z :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1z_pos) hd2_ge)
            hBz_pos.le
  refine ⟨?_, ?_⟩
  · rw [hDK_z, hKz_eq]
    change ‖c_P • (A z • DB z + B z • DA z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hcalc1 : ‖A z • DB z + B z • DA z‖ ≤ ((m + 3 : ℝ) / (1 - ‖z‖)) * (A z * B z) := by
      calc ‖A z • DB z + B z • DA z‖
          ≤ ‖A z • DB z‖ + ‖B z • DA z‖ := norm_add_le _ _
        _ = A z * ‖DB z‖ + B z * ‖DA z‖ := by
            rw [norm_smul (A z) (DB z), norm_smul (B z) (DA z),
              Real.norm_of_nonneg hAz_pos.le, Real.norm_of_nonneg hBz_pos.le]
        _ ≤ A z * ((((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z) +
              B z * (2 * (A z / (1 - ‖z‖))) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hDB_le hAz_pos.le)
              (mul_le_mul_of_nonneg_left ?_ hBz_pos.le)
            have h1 : (1 : ℝ) ≤ A z / (1 - ‖z‖) := (one_le_div h1z_pos).mpr hAz_ge
            nlinarith
        _ = ((m + 3 : ℝ) / (1 - ‖z‖)) * (A z * B z) := by push_cast; ring
    exact (mul_le_mul_of_nonneg_left hcalc1 hc_pos.le).trans_eq (by ring)
  · rw [hD2K_z, hKz_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hsm1 : ‖(DA z).smulRight (DB z)‖ ≤ 2 * ((((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul hDA_le hDB_le (norm_nonneg _) zero_le_two
    have hsm2 : ‖(DB z).smulRight (DA z)‖ ≤ 2 * ((((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
      exact mul_le_mul hDA_le hDB_le (norm_nonneg _) zero_le_two
    have h1_le : (1 : ℝ) ≤ A z / (1 - ‖z‖) := (one_le_div h1z_pos).mpr hAz_ge
    have h1_sq : (1 : ℝ) ≤ A z / (1 - ‖z‖) ^ 2 := by
      have hle2 : (1 - ‖z‖) ^ 2 ≤ 1 - ‖z‖ := by nlinarith [norm_nonneg z]
      exact (one_le_div (sq_pos_of_pos h1z_pos)).mpr (hle2.trans hAz_ge)
    have hcalc2 : ‖A z • D2B z + (DA z).smulRight (DB z) + (DB z).smulRight (DA z) +
        B z • D2A z‖ ≤ (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) * (A z * B z) := by
      calc ‖A z • D2B z + (DA z).smulRight (DB z) + (DB z).smulRight (DA z) + B z • D2A z‖
          ≤ ‖A z • D2B z‖ + ‖(DA z).smulRight (DB z)‖ + ‖(DB z).smulRight (DA z)‖ +
              ‖B z • D2A z‖ := by
            linarith [norm_add_le (A z • D2B z + (DA z).smulRight (DB z) + (DB z).smulRight (DA z))
                (B z • D2A z),
              norm_add_le (A z • D2B z + (DA z).smulRight (DB z)) ((DB z).smulRight (DA z)),
              norm_add_le (A z • D2B z) ((DA z).smulRight (DB z))]
        _ ≤ A z * (((((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 4)) / (1 - ‖z‖) ^ 2) * B z) +
              2 * ((((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z) * (A z / (1 - ‖z‖)) +
              2 * ((((m + 1 : ℕ) : ℝ) / (1 - ‖z‖)) * B z) * (A z / (1 - ‖z‖)) +
              B z * 2 * (A z / (1 - ‖z‖) ^ 2) := by
            rw [norm_smul (A z) (D2B z), norm_smul (B z) (D2A z),
              Real.norm_of_nonneg hAz_pos.le, Real.norm_of_nonneg hBz_pos.le]
            refine add_le_add (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hD2B_le hAz_pos.le)
              (le_mul_of_one_le_right (by positivity) h1_le |>.trans' hsm1))
              (le_mul_of_one_le_right (by positivity) h1_le |>.trans' hsm2)) ?_
            exact (mul_le_mul_of_nonneg_left hD2A_le hBz_pos.le).trans
              (le_mul_of_one_le_right (by positivity) h1_sq)
        _ = (((m : ℝ) ^ 2 + 9 * (m : ℝ) + 10) / (1 - ‖z‖) ^ 2) * (A z * B z) := by
            push_cast; field_simp [h1z_pos.ne']; ring
        _ ≤ (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) * (A z * B z) := by
            refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
              (mul_nonneg hAz_pos.le hBz_pos.le)
            nlinarith
    exact (mul_le_mul_of_nonneg_left hcalc2 hc_pos.le).trans_eq (by ring)

private lemma fderiv_and_second_integral_ballPoissonKernel_mul {m : ℕ}
    {h : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hh : Integrable h volume.toSphere)
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} (hz₀ : ‖z₀‖ < 1) :
    fderiv ℝ (fun w ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂volume.toSphere) z₀ =
      (∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        h y • fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z₀ ∂volume.toSphere) ∧
    fderiv ℝ (fderiv ℝ fun w ↦ ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂volume.toSphere) z₀ =
      (∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        h y • fderiv ℝ (fderiv ℝ fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z₀
        ∂volume.toSphere) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let σ := (volume : Measure E).toSphere
  set δ := (1 - ‖z₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set R := (1 + ‖z₀‖) / 2
  have hR_lt1 : R < 1 := by dsimp [R]; linarith
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_lt1
  have hball_sub : ∀ w ∈ ball z₀ δ, ‖w‖ ≤ R := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have htri := norm_le_norm_add_norm_sub' w z₀
    dsimp [δ, R] at hw ⊢; linarith
  have hω : 0 < volume.real (ball (0 : E) 1) := TauCeti.volume_real_unitBall_pos (m + 1)
  set K_max : ℝ := ((1 + R) / (1 - R) ^ m) *
    (1 / (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1)))
  have hK_le_R : ∀ w ∈ ball z₀ δ, ∀ y : sphere (0 : E) 1,
      TauCeti.ballPoissonKernel (m + 1) w y ≤ K_max := fun w hw y ↦ by
    have hwR := hball_sub w hw
    have hw1 : ‖w‖ < 1 := hwR.trans_lt hR_lt1
    have h0 := TauCeti.ballPoissonKernel_le_mul_ballPoissonKernel_zero (n := m + 1) hw1
      (norm_eq_of_mem_sphere y)
    rw [Nat.add_sub_cancel] at h0
    have hk0 : TauCeti.ballPoissonKernel (m + 1) 0 y =
        1 / (((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : E) 1)) := by
      rw [TauCeti.ballPoissonKernel_def]; simp [norm_eq_of_mem_sphere y]
    rw [hk0] at h0
    refine h0.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div₀ (by dsimp [R]; linarith [norm_nonneg z₀]) (by linarith)
      (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) m)
  set C₁ : ℝ := ((m + 3 : ℝ) / (1 - R)) * K_max
  set C₂ : ℝ := (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - R) ^ 2) * K_max
  have hcont_K : ContDiffOn ℝ 3 (fun p : E × E ↦ TauCeti.ballPoissonKernel (m + 1) p.1 p.2)
      {p | p.1 ≠ p.2} := TauCeti.contDiffOn_ballPoissonKernel
  have hslice_fd : ∀ (w : E) (y : sphere (0 : E) 1),
      HasFDerivAt (fun u : E ↦ (u, (y : E))) (ContinuousLinearMap.inl ℝ E E) w := fun w y ↦
    ((hasFDerivAt_id w).prodMk (hasFDerivAt_const (y : E) w)).congr_fderiv
      (by ext v <;> simp)
  have hcont_DK : ∀ w : E, ‖w‖ < 1 →
      Continuous (fun y : sphere (0 : E) 1 ↦
        fderiv ℝ (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w) := fun w hw ↦ by
    have hcur : ∀ y : sphere (0 : E) 1,
        fderiv ℝ (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w =
          (fderiv ℝ (fun p : E × E ↦ TauCeti.ballPoissonKernel (m + 1) p.1 p.2) (w, (y : E))).comp
            (ContinuousLinearMap.inl ℝ E E) := fun y ↦ by
      have hne : (w, (y : E)) ∈ {p : E × E | p.1 ≠ p.2} := fun heq ↦ by
        have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith
      have hp := ((hcont_K.contDiffAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
        hne)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hp.comp w (hslice_fd w y)).fderiv
    simp_rw [hcur]
    have hcd1 := hcont_K.continuousOn_fderiv_of_isOpen
      (isOpen_ne_fun continuous_fst continuous_snd) (by norm_num)
    exact (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
      |>.continuous.comp (hcd1.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun y heq ↦ by
          have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith)
  have hcont_D2K : ∀ w : E, ‖w‖ < 1 →
      Continuous (fun y : sphere (0 : E) 1 ↦
        fderiv ℝ (fderiv ℝ fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w) := fun w hw ↦ by
    let G : E × E → E →L[ℝ] ℝ := fun p ↦
      (fderiv ℝ (fun q : E × E ↦ TauCeti.ballPoissonKernel (m + 1) q.1 q.2) p).comp
        (ContinuousLinearMap.inl ℝ E E)
    have hG_cd : ContDiffOn ℝ 2 G {p | p.1 ≠ p.2} :=
      ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
        (ContinuousLinearMap.inl ℝ E E)).contDiff.comp_contDiffOn
        (hcont_K.fderiv_of_isOpen (isOpen_ne_fun continuous_fst continuous_snd) (by norm_num))
    have hcur2 : ∀ y : sphere (0 : E) 1,
        fderiv ℝ (fderiv ℝ fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w =
          (fderiv ℝ G (w, (y : E))).comp (ContinuousLinearMap.inl ℝ E E) := fun y ↦ by
      have hne : (w, (y : E)) ∈ {p : E × E | p.1 ≠ p.2} := fun heq ↦ by
        have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith
      have hev : (fderiv ℝ fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) =ᶠ[𝓝 w]
          fun u ↦ G (u, (y : E)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)] with u hu
        have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        have hne_u : (u, (y : E)) ∈ {p : E × E | p.1 ≠ p.2} := fun heq ↦ by
          have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith
        have hp := ((hcont_K.contDiffAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
          hne_u)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hp.comp u (hslice_fd u y)).fderiv
      rw [hev.fderiv_eq]
      have hpG := ((hG_cd.contDiffAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
        hne)).differentiableAt (by norm_num)).hasFDerivAt
      exact (hpG.comp w (hslice_fd w y)).fderiv
    simp_rw [hcur2]
    have hcd2 := hG_cd.continuousOn_fderiv_of_isOpen
      (isOpen_ne_fun continuous_fst continuous_snd) (by norm_num)
    exact (ContinuousLinearMap.compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inl ℝ E E) |>.continuous.comp
      (hcd2.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun y heq ↦ by
          have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith)
  have h1_all : ∀ w₁ ∈ ball z₀ δ,
      HasFDerivAt (fun w ↦ ∫ y : sphere (0 : E) 1,
          TauCeti.ballPoissonKernel (m + 1) w y * h y ∂σ)
        (∫ y : sphere (0 : E) 1,
          h y • fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) w₁ ∂σ) w₁ :=
    fun w₁ hw₁ ↦ by
      have hw₁_lt : ‖w₁‖ < 1 := (hball_sub w₁ hw₁).trans_lt hR_lt1
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := fun w y ↦ h y • fderiv ℝ (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w)
        (Metric.isOpen_ball.mem_nhds hw₁)
        (Eventually.of_forall fun w ↦
          ((TauCeti.continuous_ballPoissonKernel_on_sphere w).aestronglyMeasurable.mul
            hh.aestronglyMeasurable))
        (TauCeti.integrable_ballPoissonKernel_mul hh)
        (hh.aestronglyMeasurable.smul (hcont_DK w₁ hw₁_lt).aestronglyMeasurable)
        (ae_of_all _ fun y w hw ↦ ?_) (hh.norm.const_mul C₁)
        (ae_of_all _ fun y w hw ↦ ?_)
      · have hwR := hball_sub w hw
        have hw1 : ‖w‖ < 1 := hwR.trans_lt hR_lt1
        rw [norm_smul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (h y))
        exact (norm_fderiv_and_second_ballPoissonKernel_le hw1 y).1.trans
          (mul_le_mul (div_le_div_of_nonneg_left (by positivity) h1R_pos (by linarith))
            (hK_le_R w hw y) (TauCeti.ballPoissonKernel_pos_on_sphere w hw1 y).le
            (by positivity))
      · have hw1 : ‖w‖ < 1 := (hball_sub w hw).trans_lt hR_lt1
        have hne : (w, (y : E)) ∈ {p : E × E | p.1 ≠ p.2} := fun heq ↦ by
          have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith
        have hp := ((hcont_K.contDiffAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
          hne)).differentiableAt (by norm_num)).hasFDerivAt
        have hcomp_fd := (hp.comp w (hslice_fd w y)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
        have hdiff_K : DifferentiableAt ℝ
            (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w :=
          hcomp_fd.differentiableAt
        exact (hdiff_K.hasFDerivAt.const_smul (h y)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ mul_comm (TauCeti.ballPoissonKernel (m + 1) u y) (h y))
  have hfirst : fderiv ℝ (fun w ↦ ∫ y : sphere (0 : E) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂σ) z₀ =
      ∫ y : sphere (0 : E) 1,
        h y • fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z₀ ∂σ :=
    (h1_all z₀ (mem_ball_self hδ)).fderiv
  refine ⟨hfirst, ?_⟩
  have hev1 : (fderiv ℝ fun w ↦ ∫ y : sphere (0 : E) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂σ) =ᶠ[𝓝 z₀]
      fun w₁ ↦ ∫ y : sphere (0 : E) 1,
        h y • fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) w₁ ∂σ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun w₁ hw₁ ↦ (h1_all w₁ hw₁).fderiv
  rw [hev1.fderiv_eq]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun w y ↦
      h y • fderiv ℝ (fderiv ℝ fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w)
    (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun w hw ↦
      hh.aestronglyMeasurable.smul (hcont_DK w ((hball_sub w hw).trans_lt hR_lt1)
        ).aestronglyMeasurable)
    (by
      refine (hh.norm.const_mul C₁).mono'
        (hh.aestronglyMeasurable.smul (hcont_DK z₀ hz₀).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      change ‖h y • fderiv ℝ (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) z₀‖ ≤ C₁ * ‖h y‖
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((norm_fderiv_and_second_ballPoissonKernel_le hz₀ y).1.trans
          (mul_le_mul (div_le_div_of_nonneg_left (by positivity) h1R_pos
            (by linarith [hball_sub z₀ (mem_ball_self hδ)]))
            (hK_le_R z₀ (mem_ball_self hδ) y)
            (TauCeti.ballPoissonKernel_pos_on_sphere z₀ hz₀ y).le (by positivity)))
        (norm_nonneg (h y)))
    (hh.aestronglyMeasurable.smul (hcont_D2K z₀ hz₀).aestronglyMeasurable)
    (ae_of_all _ fun y w hw ↦ ?_) (hh.norm.const_mul C₂)
    (ae_of_all _ fun y w hw ↦ ?_)).fderiv
  · have hwR := hball_sub w hw
    have hw1 : ‖w‖ < 1 := hwR.trans_lt hR_lt1
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (h y))
    exact (norm_fderiv_and_second_ballPoissonKernel_le hw1 y).2.trans
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1R_pos)
        (pow_le_pow_left₀ h1R_pos.le (by linarith) 2))
        (hK_le_R w hw y) (TauCeti.ballPoissonKernel_pos_on_sphere w hw1 y).le (by positivity))
  · have hw1 : ‖w‖ < 1 := (hball_sub w hw).trans_lt hR_lt1
    have hne : (w, (y : E)) ∈ {p : E × E | p.1 ≠ p.2} := fun heq ↦ by
      have := congrArg norm heq; rw [norm_eq_of_mem_sphere y] at this; linarith
    have hcd2_y : ContDiffAt ℝ 2 (fun u ↦ TauCeti.ballPoissonKernel (m + 1) u y) w :=
      ((hcont_K.contDiffAt (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)).of_le
        (by norm_num)).comp w (contDiffAt_id.prodMk contDiffAt_const)
    exact (((hcd2_y.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      ).hasFDerivAt).const_smul (h y)

/-- **First Fréchet derivative bound for `ballPoissonIntegral`** centered at any `θ ∈ S^m`. -/
theorem norm_fderiv_ballPoissonIntegral_sub_le {m : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ < 1)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖fderiv ℝ (TauCeti.ballPoissonIntegral g) z‖ ≤
      ((m + 3 : ℝ) / (1 - ‖z‖)) *
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          TauCeti.ballPoissonKernel (m + 1) z y * |g y - g θ| ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let h : sphere (0 : E) 1 → ℝ := fun y ↦ g y - g θ
  have hh : Integrable h volume.toSphere := hg.sub (integrable_const _)
  have hev : TauCeti.ballPoissonIntegral g =ᶠ[𝓝 z]
      fun w ↦ g θ + ∫ y : sphere (0 : E) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂volume.toSphere := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    linarith [TauCeti.ballPoissonIntegral_sub_const (Nat.succ_ne_zero m) hg hw1 (g θ)]
  rw [hev.fderiv_eq, fderiv_const_add, (fderiv_and_second_integral_ballPoissonKernel_mul hh hz).1]
  have hdom : Integrable (fun y : sphere (0 : E) 1 ↦
      ((m + 3 : ℝ) / (1 - ‖z‖)) * (TauCeti.ballPoissonKernel (m + 1) z y * |h y|))
      volume.toSphere :=
    (TauCeti.integrable_ballPoissonKernel_mul hh.abs).const_mul _
  refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun y ↦ ?_)).trans_eq
    (integral_const_mul _ _)
  rw [norm_smul, Real.norm_eq_abs]
  calc |h y| * ‖fderiv ℝ (fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z‖
      ≤ |h y| * (((m + 3 : ℝ) / (1 - ‖z‖)) * TauCeti.ballPoissonKernel (m + 1) z y) :=
        mul_le_mul_of_nonneg_left (norm_fderiv_and_second_ballPoissonKernel_le hz y).1
          (abs_nonneg _)
    _ = ((m + 3 : ℝ) / (1 - ‖z‖)) * (TauCeti.ballPoissonKernel (m + 1) z y * |h y|) := by ring

/-- **Second Fréchet derivative bound for `ballPoissonIntegral`** centered at any `θ ∈ S^m`. -/
theorem norm_fderiv_fderiv_ballPoissonIntegral_sub_le {m : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hg : Integrable g volume.toSphere)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : ‖z‖ < 1)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ‖fderiv ℝ (fderiv ℝ (TauCeti.ballPoissonIntegral g)) z‖ ≤
      (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          TauCeti.ballPoissonKernel (m + 1) z y * |g y - g θ| ∂volume.toSphere := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let h : sphere (0 : E) 1 → ℝ := fun y ↦ g y - g θ
  have hh : Integrable h volume.toSphere := hg.sub (integrable_const _)
  have hev : (fderiv ℝ (TauCeti.ballPoissonIntegral g)) =ᶠ[𝓝 z]
      fderiv ℝ (fun w ↦ ∫ y : sphere (0 : E) 1,
        TauCeti.ballPoissonKernel (m + 1) w y * h y ∂volume.toSphere) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    have hev_w : TauCeti.ballPoissonIntegral g =ᶠ[𝓝 w]
        fun u ↦ g θ + ∫ y : sphere (0 : E) 1,
          TauCeti.ballPoissonKernel (m + 1) u y * h y ∂volume.toSphere := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
      linarith [TauCeti.ballPoissonIntegral_sub_const (Nat.succ_ne_zero m) hg
        (mem_ball_zero_iff.mp hu) (g θ)]
    rw [hev_w.fderiv_eq, fderiv_const_add]
  rw [hev.fderiv_eq, (fderiv_and_second_integral_ballPoissonKernel_mul hh hz).2]
  have hdom : Integrable (fun y : sphere (0 : E) 1 ↦
      (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
        (TauCeti.ballPoissonKernel (m + 1) z y * |h y|)) volume.toSphere :=
    (TauCeti.integrable_ballPoissonKernel_mul hh.abs).const_mul _
  refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun y ↦ ?_)).trans_eq
    (integral_const_mul _ _)
  rw [norm_smul, Real.norm_eq_abs]
  calc |h y| * ‖fderiv ℝ (fderiv ℝ fun w ↦ TauCeti.ballPoissonKernel (m + 1) w y) z‖
      ≤ |h y| * ((((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
          TauCeti.ballPoissonKernel (m + 1) z y) :=
        mul_le_mul_of_nonneg_left (norm_fderiv_and_second_ballPoissonKernel_le hz y).2
          (abs_nonneg _)
    _ = (((m + 4 : ℝ) * (m + 5 : ℝ)) / (1 - ‖z‖) ^ 2) *
          (TauCeti.ballPoissonKernel (m + 1) z y * |h y|) := by ring

end PaperLib.PDE

end
