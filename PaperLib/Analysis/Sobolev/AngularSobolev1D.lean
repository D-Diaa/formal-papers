/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.AngularFourier1D
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# One-Dimensional Angular-Frequency Sobolev Spaces and Quadratic Transfers

This module develops whole-line inhomogeneous and homogeneous `L²`-Sobolev regularity
`MeasureTheory.MemSobolevH1D` (`H^s(ℝ)`) and `MeasureTheory.MemHomSobolevH1D` (`\dot{H}^s(ℝ)`)
together with their norms `MeasureTheory.sobolevH1DNorm` and `MeasureTheory.homSobolevH1DNorm`,
establishes equivalence with `TemperedDistribution.MemSobolev s 2`, proves quadratic
frequency-halving Sobolev transfer bounds for dispersive substitutions `\tau = \pm k^2`, and
constructs compactly supported zero-mean extensions and primitives on `[0, 2T' + 1)` with
`O(1 + T')` Sobolev growth.

## Main declarations

* `MeasureTheory.MemSobolevH1D`, `MeasureTheory.memSobolevH1D_def`,
  `MeasureTheory.sobolevH1DNorm`, `MeasureTheory.sobolevH1DNorm_def`,
  `MeasureTheory.MemHomSobolevH1D`, `MeasureTheory.memHomSobolevH1D_def`,
  `MeasureTheory.homSobolevH1DNorm`, `MeasureTheory.homSobolevH1DNorm_def`: whole-line `H^s(ℝ)`
  and `\dot{H}^s(ℝ)` predicates and norms.
* `MeasureTheory.sobolevH1DNorm_nonneg`, `MeasureTheory.homSobolevH1DNorm_nonneg`,
  `MeasureTheory.memSobolevH1D_zero`, `MeasureTheory.sobolevH1DNorm_zero_sq`,
  `MeasureTheory.MemSobolevH1D.add`, `MeasureTheory.MemSobolevH1D.smul`,
  `MeasureTheory.sobolevH1DNorm_smul`, `MeasureTheory.sobolevH1DNorm_add_le`,
  `MeasureTheory.MemSobolevH1D.mono`, `MeasureTheory.sobolevH1DNorm_mono`,
  `MeasureTheory.integral_norm_sq_le_sobolevH1DNorm_sq`,
  `MeasureTheory.memSobolevH1D_iff_memSobolev`: subspace closure, triangle inequality,
  monotonicity, and Bessel-potential equivalence.
* `MeasureTheory.one_add_rpow_mul_sqrt_le`,
  `MeasureTheory.one_add_rpow_mul_rpow_three_halves_le`,
  `MeasureTheory.integral_Ioi_comp_sq_mul_two_mul`,
  `MeasureTheory.sobolevH1DNorm_halfLineQuadFreqMul_le`,
  `MeasureTheory.homSobolevH1DNorm_halfLineQuadFreq_le`,
  `MeasureTheory.sobolevH1DNorm_halfLineQuadFreq_of_primitive_le`: quadratic frequency-halving
  Sobolev transfer estimates.
* `MeasureTheory.exists_zeroMeanExtension_primitive_sobolev_bound`: zero-mean compactly
  supported extension and primitive construction on `[0, 2T' + 1)`.
-/

@[expose] public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Real SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Definitions and basic properties of `H^s(ℝ)` and `\dot{H}^s(ℝ)` -/

section Basic

/-- Whole-line inhomogeneous `L²`-Sobolev regularity `f ∈ H^s(ℝ)`:
`k ↦ (1 + k^2)^{s/2} \hat{f}(k)` belongs to `L²(ℝ; ℂ)`. -/
def MemSobolevH1D (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  MemLp (fun k : ℝ ↦ ((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D f k) 2 volume

/-- Definitional unfolding of `MeasureTheory.MemSobolevH1D`. -/
theorem memSobolevH1D_def (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevH1D s f =
      MemLp (fun k : ℝ ↦ ((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D f k) 2 volume :=
  rfl

/-- Whole-line inhomogeneous `L²`-Sobolev norm
`‖f‖_{H^s(ℝ)} = (∫_{-∞}^∞ (1 + k^2)^s |\hat{f}(k)|^2 dk)^{1/2}`. -/
def sobolevH1DNorm (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D f k‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.sobolevH1DNorm`. -/
theorem sobolevH1DNorm_def (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevH1DNorm s f =
      Real.sqrt (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D f k‖ ^ 2) :=
  rfl

@[simp]
theorem sobolevH1DNorm_nonneg (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ sobolevH1DNorm s f :=
  Real.sqrt_nonneg _

/-- Whole-line homogeneous `L²`-Sobolev regularity `f ∈ \dot{H}^s(ℝ)`:
`k ↦ |k|^s \hat{f}(k)` belongs to `L²(ℝ; ℂ)`. -/
def MemHomSobolevH1D (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  MemLp (fun k : ℝ ↦ (|k| ^ s : ℝ) • fourierPlancherel1D f k) 2 volume

/-- Definitional unfolding of `MeasureTheory.MemHomSobolevH1D`. -/
theorem memHomSobolevH1D_def (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemHomSobolevH1D s f =
      MemLp (fun k : ℝ ↦ (|k| ^ s : ℝ) • fourierPlancherel1D f k) 2 volume :=
  rfl

/-- Whole-line homogeneous `L²`-Sobolev seminorm
`‖f‖_{\dot{H}^s(ℝ)} = (∫_{-∞}^∞ |k|^{2s} |\hat{f}(k)|^2 dk)^{1/2}`. -/
def homSobolevH1DNorm (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (∫ k : ℝ, |k| ^ (2 * s) * ‖fourierPlancherel1D f k‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.homSobolevH1DNorm`. -/
theorem homSobolevH1DNorm_def (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    homSobolevH1DNorm s f =
      Real.sqrt (∫ k : ℝ, |k| ^ (2 * s) * ‖fourierPlancherel1D f k‖ ^ 2) :=
  rfl

@[simp]
theorem homSobolevH1DNorm_nonneg (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    0 ≤ homSobolevH1DNorm s f :=
  Real.sqrt_nonneg _

private lemma measurable_one_add_sq_rpow (p : ℝ) :
    Measurable (fun k : ℝ ↦ (1 + k ^ 2) ^ p) :=
  (Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inl (by positivity))).measurable

private lemma integrable_weighted_sq_of_memSobolevH1D {s : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : MemSobolevH1D s f) :
    Integrable (fun k : ℝ ↦ (1 + k ^ 2) ^ s * ‖fourierPlancherel1D f k‖ ^ 2) volume := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine h2.congr (.of_forall fun k ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_mul_natCast (by positivity)]
  congr 2; ring

private lemma integrable_hom_weighted_sq_of_memHomSobolevH1D {s : ℝ}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : MemHomSobolevH1D s f) :
    Integrable (fun k : ℝ ↦ |k| ^ (2 * s) * ‖fourierPlancherel1D f k‖ ^ 2) volume := by
  have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  refine h2.congr (.of_forall fun k ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_mul_natCast (abs_nonneg _)]
  congr 2; ring

/-- At order `s = 0`, `MemSobolevH1D 0 f` holds for every `f ∈ L²(ℝ; ℂ)` and
`sobolevH1DNorm 0 f^2 = 2π ∫ |f|^2`. -/
theorem memSobolevH1D_zero (f : Lp ℂ 2 (volume : Measure ℝ)) : MemSobolevH1D 0 f := by
  simpa [MemSobolevH1D] using Lp.memLp (fourierPlancherel1D f)

theorem sobolevH1DNorm_zero_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevH1DNorm 0 f ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  rw [sobolevH1DNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
  simp only [Real.rpow_zero, one_mul]
  rw [integral_norm_sq_fourierPlancherel1D]

/-- Triangle inequality and scalar homogeneity for `MemSobolevH1D` and `sobolevH1DNorm`. -/
theorem MemSobolevH1D.add {s : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : MemSobolevH1D s f) (hg : MemSobolevH1D s g) : MemSobolevH1D s (f + g) := by
  rw [memSobolevH1D_def] at hf hg ⊢
  refine MemLp.ae_eq ?_ (hf.add hg)
  filter_upwards [Lp.coeFn_add (fourierPlancherel1D f) (fourierPlancherel1D g)] with k hk
  dsimp only [Pi.add_apply]; rw [map_add, hk, Pi.add_apply, smul_add]

theorem MemSobolevH1D.smul {s : ℝ} (c : ℂ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : MemSobolevH1D s f) : MemSobolevH1D s (c • f) := by
  rw [memSobolevH1D_def] at hf ⊢
  refine MemLp.ae_eq ?_ (hf.const_smul c)
  filter_upwards [Lp.coeFn_smul c (fourierPlancherel1D f)] with k hk
  dsimp only [Pi.smul_apply]; rw [map_smul, hk, Pi.smul_apply, smul_comm c]

theorem sobolevH1DNorm_smul {s : ℝ} (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    sobolevH1DNorm s (c • f) = ‖c‖ * sobolevH1DNorm s f := by
  rw [sobolevH1DNorm_def, sobolevH1DNorm_def]
  have hae : (fun k : ℝ ↦ (1 + k ^ 2) ^ s * ‖fourierPlancherel1D (c • f) k‖ ^ 2) =ᵐ[volume]
      fun k : ℝ ↦ ‖c‖ ^ 2 * ((1 + k ^ 2) ^ s * ‖fourierPlancherel1D f k‖ ^ 2) := by
    filter_upwards [Lp.coeFn_smul c (fourierPlancherel1D f)] with k hk
    simp only [map_smul, hk, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
  rw [integral_congr_ae hae, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

private lemma sobolevH1DNorm_eq_norm_toLp {s : ℝ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemSobolevH1D s u) :
    sobolevH1DNorm s u = ‖MemLp.toLp _ (hu : MemLp _ 2 volume)‖ := by
  have hsq : sobolevH1DNorm s u ^ 2 = ‖MemLp.toLp _ (hu : MemLp _ 2 volume)‖ ^ 2 := by
    rw [sobolevH1DNorm_def, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity),
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(hu : MemLp _ 2 volume).coeFn_toLp] with k hk
    rw [hk, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 2; ring
  have h1 := sq_le_sq.1 hsq.le
  have h2 := sq_le_sq.1 hsq.ge
  rw [abs_of_nonneg (sobolevH1DNorm_nonneg _ _), abs_of_nonneg (norm_nonneg _)] at h1 h2
  exact le_antisymm h1 h2

theorem sobolevH1DNorm_add_le {s : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : MemSobolevH1D s f) (hg : MemSobolevH1D s g) :
    sobolevH1DNorm s (f + g) ≤ sobolevH1DNorm s f + sobolevH1DNorm s g := by
  have hfg : MemSobolevH1D s (f + g) := hf.add hg
  rw [sobolevH1DNorm_eq_norm_toLp hfg, sobolevH1DNorm_eq_norm_toLp hf,
    sobolevH1DNorm_eq_norm_toLp hg]
  have heq : MemLp.toLp _ hfg = MemLp.toLp _ hf + MemLp.toLp _ hg := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hfg, Lp.coeFn_add (MemLp.toLp _ hf) (MemLp.toLp _ hg),
      MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
      Lp.coeFn_add (fourierPlancherel1D f) (fourierPlancherel1D g)] with k h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, map_add, h5, Pi.add_apply, smul_add]
  rw [heq]; exact norm_add_le _ _

/-- Monotonicity of `MemSobolevH1D` and `sobolevH1DNorm` for `s' ≤ s`. -/
theorem MemSobolevH1D.mono {s s' : ℝ} (hss : s' ≤ s) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : MemSobolevH1D s f) : MemSobolevH1D s' f := by
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ ((1 + k ^ 2) ^ (s' / 2) : ℝ) • fourierPlancherel1D f k) volume :=
    (measurable_one_add_sq_rpow (s' / 2)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine hf.of_le_mul (c := 1) hmeas (ae_of_all _ fun k ↦ ?_)
  rw [one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr; linarith [sq_nonneg k]

theorem sobolevH1DNorm_mono {s s' : ℝ} (hss : s' ≤ s) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : MemSobolevH1D s f) : sobolevH1DNorm s' f ≤ sobolevH1DNorm s f := by
  rw [sobolevH1DNorm_def, sobolevH1DNorm_def]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (integrable_weighted_sq_of_memSobolevH1D hf) (ae_of_all _ fun k ↦ ?_))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg k]) hss) (sq_nonneg _)

/-- For `s ≥ 0` and `MemSobolevH1D s f`, `2π ∫ |f|^2 ≤ ‖f‖_{H^s}^2`. -/
theorem integral_norm_sq_le_sobolevH1DNorm_sq {s : ℝ} (hs : 0 ≤ s)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : MemSobolevH1D s f) :
    2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 ≤ sobolevH1DNorm s f ^ 2 := by
  rw [← sobolevH1DNorm_zero_sq]
  exact sq_le_sq.2 (by
    rw [abs_of_nonneg (sobolevH1DNorm_nonneg _ _), abs_of_nonneg (sobolevH1DNorm_nonneg _ _)]
    exact sobolevH1DNorm_mono hs hf)

/-- Equivalence between angular-frequency Sobolev regularity `MemSobolevH1D s f` and
Mathlib's Bessel-potential Sobolev regularity `TemperedDistribution.MemSobolev s 2` on
`Lp.toTemperedDistribution f`. -/
theorem memSobolevH1D_iff_memSobolev (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemSobolevH1D s f ↔ TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have htwo_pi_ge : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hscale_lo : ∀ ξ : ℝ,
      (1 + ξ ^ 2) ^ (s / 2) ≤
        ((2 * Real.pi) ^ 2) ^ (|s| / 2) * (1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) := by
    intro ξ
    have hsq_le : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
      rw [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]
      nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.pi - 1)]
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      have h2 : (1 : ℝ) ≤ ((2 * Real.pi) ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (by nlinarith) (by positivity)
      exact (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) h2)
    · push Not at hs; rw [abs_of_neg hs]
      have h1 : 1 + (2 * Real.pi * ξ) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ξ ^ 2) := by
        rw [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]; nlinarith
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : s / 2 ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h2
      have hinv : ((2 * Real.pi) ^ 2) ^ (-s / 2) * ((2 * Real.pi) ^ 2) ^ (s / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero]
      calc (1 + ξ ^ 2) ^ (s / 2)
          = ((2 * Real.pi) ^ 2) ^ (-s / 2) *
              (((2 * Real.pi) ^ 2) ^ (s / 2) * (1 + ξ ^ 2) ^ (s / 2)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ ≤ ((2 * Real.pi) ^ 2) ^ (-s / 2) * (1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  have hscale_hi : ∀ ξ : ℝ,
      (1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) ≤
        ((2 * Real.pi) ^ 2) ^ (|s| / 2) * (1 + ξ ^ 2) ^ (s / 2) := by
    intro ξ
    have hsq_le : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
      rw [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]
      nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.pi - 1)]
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]
      have h1 : 1 + (2 * Real.pi * ξ) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + ξ ^ 2) := by
        rw [show (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]; nlinarith
      exact (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq
        (Real.mul_rpow (by positivity) (by positivity))
    · push Not at hs; rw [abs_of_neg hs]
      have h1 : (1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) ≤ (1 + ξ ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : (1 : ℝ) ≤ ((2 * Real.pi) ^ 2) ^ (-s / 2) :=
        Real.one_le_rpow (by nlinarith) (by linarith)
      exact h1.trans (le_mul_of_one_le_left (by positivity) h2)
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi.ne'
  have hfour_rel : (fun ξ : ℝ ↦ (fourierPlancherel1D f : ℝ → ℂ) (2 * Real.pi * ξ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ := by
    have h1 := hqmp.ae_eq_comp
      (Lp.coeFn_smul (Real.sqrt (2 * Real.pi) : ℂ) (Lp.bochnerPlancherelEquiv ℝ ℂ f))
    have h2 : (Lp.bochnerPlancherelEquiv ℝ ℂ f : ℝ → ℂ) =ᵐ[volume]
        fun k : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) (k / (2 * Real.pi)) := by
      have heq : Lp.bochnerPlancherelEquiv ℝ ℂ f =
          Lp.dilateLinearIsometryEquiv ℝ ℂ ((2 * Real.pi)⁻¹ : ℝ) (inv_ne_zero hpi.ne')
            (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f) := by
        rw [Lp.bochnerPlancherelEquiv_def]; rfl
      rw [heq]
      filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv ((2 * Real.pi)⁻¹ : ℝ)
        (inv_ne_zero hpi.ne') (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f)] with k hk
      rw [hk, Module.finrank_self, Nat.cast_one, abs_inv, abs_of_pos hpi, ← div_eq_inv_mul,
        Complex.real_smul, smul_eq_mul]
      have hpow : (((2 * Real.pi)⁻¹ ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := by
        congr 1; rw [Real.inv_rpow hpi.le, Real.sqrt_eq_rpow]
      rw [hpow, div_eq_mul_inv, mul_comm, div_eq_inv_mul, Complex.ofReal_inv]
    filter_upwards [h1, hqmp.ae_eq_comp h2] with ξ hξ1 hξ2
    dsimp only [Function.comp_apply, smul_eq_mul] at hξ1 hξ2
    have hdef : fourierPlancherel1D f =
        (Real.sqrt (2 * Real.pi) : ℂ) • Lp.bochnerPlancherelEquiv ℝ ℂ f := rfl
    rw [hdef, hξ1, Pi.smul_apply, smul_eq_mul, hξ2, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpi)), one_mul,
      mul_div_cancel_left₀ _ hpi.ne']
  rw [memSobolevH1D_def, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  let w : ℝ → ℂ := fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have htg_c : w.HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (s / 2))
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp
      (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
        (fun _ ↦ Or.inl (by positivity : (1 : ℝ) + _ ≠ 0)))
  have hscale_pos : (0 : ℝ) < |2 * Real.pi| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) := by positivity
  constructor
  · intro hf
    have hcomp : MemLp (fun ξ : ℝ ↦
        ((1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) : ℝ) •
          (fourierPlancherel1D f : ℝ → ℂ) (2 * Real.pi * ξ)) 2 volume := by
      have hdil := (hf.unitaryDilate hpi.ne').const_smul
        ((|2 * Real.pi| ^ ((Module.finrank ℝ ℝ : ℝ) / 2))⁻¹ : ℝ)
      refine hdil.ae_eq (.of_forall fun ξ ↦ ?_)
      dsimp only [Pi.smul_apply]
      rw [smul_smul, inv_mul_cancel₀ hscale_pos.ne', one_smul, smul_eq_mul]
    have hmeas_rhs : AEStronglyMeasurable
        (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) volume :=
      (Complex.continuous_ofReal.comp
        (Continuous.rpow_const (continuous_const.add (continuous_pow 2))
          (fun _ ↦ Or.inl (by positivity : (1 : ℝ) + _ ≠ 0)))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    have h_mem_rhs : MemLp (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) 2 volume := by
      refine hcomp.of_le_mul (c := ((2 * Real.pi) ^ 2) ^ (|s| / 2)) hmeas_rhs ?_
      filter_upwards [hfour_rel] with ξ hξ
      rw [hξ, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (hscale_lo ξ)
        (norm_nonneg ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ))).trans_eq
        (mul_assoc _ _ _)
    refine ⟨h_mem_rhs.toLp _, ?_⟩
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    have hsmul := Lp.smulLeftCLM_toTemperedDistribution_apply htg_c
      (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f) φ
    dsimp only [w] at hsmul
    change ((TemperedDistribution.smulLeftCLM ℂ
        (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)))
      (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) f))) φ = _
    rw [hsmul, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h_mem_rhs.coeFn_toLp] with ξ hξ
    rw [hξ, Real.norm_eq_abs, sq_abs, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  · rintro ⟨G, hG⟩
    have hG_ae : (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) =ᵐ[volume] G := by
      refine (Lp.ae_eq_of_toTemperedDistribution_apply_eq G ?_ fun φ ↦ ?_).symm
      · have h_loc : LocallyIntegrable
            (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) volume :=
          (Lp.memLp _).locallyIntegrable one_le_two
        intro K
        obtain ⟨M, hM⟩ := (isCompact_closedBall K 1).exists_bound_of_continuousOn
          hw_cont.continuousOn
        have hbdd : (fun ξ : ℝ ↦ w ξ * (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) =
            (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ) := by
          ext ξ; simp [w, Real.norm_eq_abs, sq_abs]
        refine ⟨Metric.closedBall K 1, Metric.closedBall_mem_nhds K zero_lt_one, ?_⟩
        rw [← hbdd]
        exact (h_loc.integrableOn_isCompact (isCompact_closedBall K 1)).bdd_mul
          hw_cont.aestronglyMeasurable.restrict
          ((ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun ξ hξ ↦ hM ξ hξ))
      · have hsmul := Lp.smulLeftCLM_toTemperedDistribution_apply htg_c
          (Lp.fourierTransformₗᵢ (E := ℝ) ℂ f) φ
        dsimp only [w] at hsmul
        rw [← hG, Lp.fourier_toTemperedDistribution_eq]
        change ((TemperedDistribution.smulLeftCLM ℂ
            (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)))
          (Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) f))) φ = _
        rw [hsmul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        simp [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hmeas_lhs : AEStronglyMeasurable
        (fun ξ : ℝ ↦ ((1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) : ℝ) •
          (fourierPlancherel1D f : ℝ → ℂ) (2 * Real.pi * ξ)) volume :=
      ((measurable_one_add_sq_rpow (s / 2)).comp (measurable_const_mul _)).aestronglyMeasurable.smul
        ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
          (by simpa [smul_eq_mul] using hqmp))
    have hcomp : MemLp (fun ξ : ℝ ↦
        ((1 + (2 * Real.pi * ξ) ^ 2) ^ (s / 2) : ℝ) •
          (fourierPlancherel1D f : ℝ → ℂ) (2 * Real.pi * ξ)) 2 volume := by
      refine (Lp.memLp G).of_le_mul (c := ((2 * Real.pi) ^ 2) ^ (|s| / 2)) hmeas_lhs ?_
      filter_upwards [hfour_rel, hG_ae] with ξ hξ1 hξ2
      rw [hξ1, ← hξ2, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (hscale_hi ξ)
        (norm_nonneg ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ f : ℝ → ℂ) ξ))).trans_eq
        (mul_assoc _ _ _)
    have hscale_inv : (0 : ℝ) < |(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) := by positivity
    have hdil := (hcomp.unitaryDilate (inv_ne_zero hpi.ne')).const_smul
      ((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2))⁻¹ : ℝ)
    refine hdil.ae_eq (.of_forall fun k ↦ ?_)
    dsimp only [Pi.smul_apply]
    rw [smul_smul, inv_mul_cancel₀ hscale_inv.ne', one_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hpi.ne']

end Basic

/-! ### 2. Quadratic frequency-halving Sobolev transfer bounds -/

section QuadraticTransfer

/-- Algebraic inequality `(1 + τ)^s * √τ ≤ 2^{(2s+1)/4} (1 + τ^2)^{(2s+1)/4}` for `τ ≥ 0, s ≥ 0`. -/
theorem one_add_rpow_mul_sqrt_le {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) :
    (1 + τ) ^ s * Real.sqrt τ ≤ (2 : ℝ) ^ ((2 * s + 1) / 4) * (1 + τ ^ 2) ^ ((2 * s + 1) / 4) := by
  have h1 : Real.sqrt τ ≤ (1 + τ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : (1 + τ) ^ s * Real.sqrt τ ≤ (1 + τ) ^ ((2 * s + 1) / 2) := by
    calc (1 + τ) ^ s * Real.sqrt τ
        ≤ (1 + τ) ^ s * (1 + τ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + τ) ^ (s + 1 / 2) := (Real.rpow_add (by linarith) _ _).symm
      _ = (1 + τ) ^ ((2 * s + 1) / 2) := by congr 1; ring
  have h3 : (1 + τ) ^ ((2 * s + 1) / 2) ≤ (2 * (1 + τ ^ 2)) ^ ((2 * s + 1) / 4) := by
    have hsq : (1 + τ) ^ 2 ≤ 2 * (1 + τ ^ 2) := by nlinarith [sq_nonneg (1 - τ)]
    have hpow := Real.rpow_le_rpow (sq_nonneg (1 + τ)) hsq (by positivity : 0 ≤ (2 * s + 1) / 4)
    have hleft : ((1 + τ) ^ 2) ^ ((2 * s + 1) / 4) = (1 + τ) ^ ((2 * s + 1) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num; ring
    rwa [hleft] at hpow
  calc (1 + τ) ^ s * Real.sqrt τ
      ≤ (1 + τ) ^ ((2 * s + 1) / 2) := h2
    _ ≤ (2 * (1 + τ ^ 2)) ^ ((2 * s + 1) / 4) := h3
    _ = (2 : ℝ) ^ ((2 * s + 1) / 4) * (1 + τ ^ 2) ^ ((2 * s + 1) / 4) :=
        Real.mul_rpow (by positivity) (by positivity)

/-- Algebraic inequality `(1 + τ)^s * τ^{3/2} ≤ 2^{(2s+3)/4} (1 + τ^2)^{(2s+3)/4}`
for `τ > 0, s ≥ 0`. -/
theorem one_add_rpow_mul_rpow_three_halves_le {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) :
    (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((2 * s + 3) / 4) * (1 + τ ^ 2) ^ ((2 * s + 3) / 4) := by
  have h1 : τ ^ ((3 : ℝ) / 2) ≤ (1 + τ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hτ.le (by linarith) (by positivity)
  have h2 : (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) ≤ (1 + τ) ^ ((2 * s + 3) / 2) := by
    calc (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2)
        ≤ (1 + τ) ^ s * (1 + τ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + τ) ^ (s + 3 / 2) := (Real.rpow_add (by linarith) _ _).symm
      _ = (1 + τ) ^ ((2 * s + 3) / 2) := by congr 1; ring
  have h3 : (1 + τ) ^ ((2 * s + 3) / 2) ≤ (2 * (1 + τ ^ 2)) ^ ((2 * s + 3) / 4) := by
    have hsq : (1 + τ) ^ 2 ≤ 2 * (1 + τ ^ 2) := by nlinarith [sq_nonneg (1 - τ)]
    have hpow := Real.rpow_le_rpow (sq_nonneg (1 + τ)) hsq (by positivity : 0 ≤ (2 * s + 3) / 4)
    have hleft : ((1 + τ) ^ 2) ^ ((2 * s + 3) / 4) = (1 + τ) ^ ((2 * s + 3) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num; ring
    rwa [hleft] at hpow
  calc (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2)
      ≤ (1 + τ) ^ ((2 * s + 3) / 2) := h2
    _ ≤ (2 * (1 + τ ^ 2)) ^ ((2 * s + 3) / 4) := h3
    _ = (2 : ℝ) ^ ((2 * s + 3) / 4) * (1 + τ ^ 2) ^ ((2 * s + 3) / 4) :=
        Real.mul_rpow (by positivity) (by positivity)

private lemma hasDerivWithinAt_sq_Ioi (k : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * k) (Ioi (0 : ℝ)) k := by
  simpa using (hasDerivAt_pow 2 k).congr_deriv (by ring) |>.hasDerivWithinAt

private lemma injOn_sq_Ioi : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have h1 : Real.sqrt (x ^ 2) = Real.sqrt (y ^ 2) := congrArg Real.sqrt hxy
  rwa [Real.sqrt_sq hx.le, Real.sqrt_sq hy.le] at h1

private lemma image_sq_Ioi : (fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext τ
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩; positivity
  · intro hτ; exact ⟨Real.sqrt τ, Real.sqrt_pos.2 hτ, Real.sq_sqrt hτ.le⟩

private lemma integrableOn_Ioi_comp_sq_mul_two_mul {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioi 0) volume) :
    IntegrableOn (fun k : ℝ ↦ F (k ^ 2) * (2 * k)) (Ioi 0) volume := by
  have hint_img : IntegrableOn F ((fun x : ℝ ↦ x ^ 2) '' Ioi (0 : ℝ)) volume := by
    rwa [image_sq_Ioi]
  have hint_back := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun k _ ↦ hasDerivWithinAt_sq_Ioi k) injOn_sq_Ioi F).1 hint_img
  refine hint_back.congr_fun (fun k hk ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by linarith [mem_Ioi.1 hk]), mul_comm]

/-- Change-of-variables identity on `(0, ∞)` for quadratic frequency substitution `τ = k^2`:
`∫ k in Ioi 0, F (k ^ 2) * (2 * k) = ∫ τ in Ioi 0, F τ` for any integrable `F` on `(0, ∞)`. -/
theorem integral_Ioi_comp_sq_mul_two_mul {F : ℝ → ℝ} (_hF : IntegrableOn F (Ioi 0) volume) :
    ∫ k in Ioi (0 : ℝ), F (k ^ 2) * (2 * k) = ∫ τ in Ioi (0 : ℝ), F τ := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun k _ ↦ hasDerivWithinAt_sq_Ioi k) injOn_sq_Ioi F
  rw [image_sq_Ioi] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
  rw [abs_of_pos (by linarith [mem_Ioi.1 hk]), smul_eq_mul, mul_comm]

private lemma integrable_comp_sign_mul {F : ℝ → ℝ} (hF : Integrable F volume)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Integrable (fun τ : ℝ ↦ F (σ * τ)) volume := by
  rcases hσ with rfl | rfl
  · simpa using hF
  · simpa using hF.comp_neg

private lemma integral_comp_sign_mul {F : ℝ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∫ τ : ℝ, F (σ * τ)) = ∫ τ : ℝ, F τ := by
  rcases hσ with rfl | rfl
  · simp
  · simpa using integral_neg_eq_self F volume

private lemma ae_eq_Ioi_indicator_of_ae_zero_left {g H : ℝ → ℂ} {w : ℝ → ℝ}
    (hH : H =ᵐ[volume] fun k ↦ if 0 ≤ k then g k else 0) :
    (fun k : ℝ ↦ ‖(w k : ℝ) • H k‖ ^ 2) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun k : ℝ ↦ ‖(w k : ℝ) • H k‖ ^ 2) := by
  have hne0 : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := ae_iff.2 (by simp)
  filter_upwards [hH, hne0] with k hk hkne
  by_cases hpos : 0 < k
  · rw [indicator_of_mem hpos]
  · have hnotge : ¬ 0 ≤ k := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hkne))
    rw [indicator_of_notMem hpos, norm_smul, hk, ite_eq_right hnotge, norm_zero, mul_zero, sq,
      mul_zero]

/-- Unified frequency-halving Sobolev transfer for quadratic frequency substitution
`\hat{H}_i(k) = c k \hat{h}(\sigma k^2) \mathbf{1}_{k \ge 0}` with `\sigma \in \{1, -1\}` and
`s ≥ 0`: `‖H_i‖_{H^s(ℝ)} ≤ ‖c‖ * 2^{(2s+1)/8 - 1/2} * ‖h‖_{H^{(2s+1)/4}(ℝ)}`. -/
theorem sobolevH1DNorm_halfLineQuadFreqMul_le {s : ℝ} (hs : 0 ≤ s) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (c : ℂ) {h Hᵢ : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : MemSobolevH1D ((2 * s + 1) / 4) h)
    (hHᵢ : (fourierPlancherel1D Hᵢ : ℝ → ℂ) =ᵐ[volume]
      fun k ↦ if 0 ≤ k then c * (k : ℂ) * (fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2) else 0) :
    MemSobolevH1D s Hᵢ ∧
      sobolevH1DNorm s Hᵢ ≤
        ‖c‖ * (2 : ℝ) ^ ((2 * s + 1) / 8 - 1 / 2) * sobolevH1DNorm ((2 * s + 1) / 4) h := by
  have hσ_sq : ∀ τ : ℝ, (σ * τ) ^ 2 = τ ^ 2 := fun τ ↦ by rcases hσ with rfl | rfl <;> ring
  have hh_int := integrable_weighted_sq_of_memSobolevH1D hh
  have hh_int_σ : Integrable (fun τ : ℝ ↦
      (1 + τ ^ 2) ^ ((2 * s + 1) / 4) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)
      volume := by
    simpa only [hσ_sq] using integrable_comp_sign_mul hh_int hσ
  have hdom_Ioi : IntegrableOn (fun τ : ℝ ↦
      (2 : ℝ) ^ ((2 * s + 1) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
        ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)) (Ioi 0) volume :=
    (hh_int_σ.const_mul ((2 : ℝ) ^ ((2 * s + 1) / 4))).integrableOn
  have hsub_int : IntegrableOn (fun τ : ℝ ↦
      (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)
      (Ioi 0) volume := by
    refine hdom_Ioi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ ↦ ?_))
    · have hc1 : AEStronglyMeasurable (fun τ : ℝ ↦ (1 + τ) ^ s * Real.sqrt τ)
          (volume.restrict (Ioi 0)) :=
        ((Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hs)).mul
          Real.continuous_sqrt).aestronglyMeasurable.restrict
      have hc2 : AEStronglyMeasurable
          (fun τ : ℝ ↦ ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)
          (volume.restrict (Ioi 0)) := by
        have hcomp : AEStronglyMeasurable
            (fun τ : ℝ ↦ (fourierPlancherel1D h : ℝ → ℂ) (σ * τ)) volume := by
          rcases hσ with rfl | rfl
          · simpa using Lp.aestronglyMeasurable _
          · simpa [Function.comp_def] using
              (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
                (Measure.measurePreserving_neg volume).quasiMeasurePreserving
        exact (hcomp.norm.pow 2).restrict
      exact hc1.mul hc2
    · have hτ0 : 0 ≤ τ := (mem_Ioi.1 hτ).le
      rw [Real.norm_of_nonneg (by positivity)]
      calc (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2
          ≤ ((2 : ℝ) ^ ((2 * s + 1) / 4) * (1 + τ ^ 2) ^ ((2 * s + 1) / 4)) *
              ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (one_add_rpow_mul_sqrt_le hs hτ0) (sq_nonneg _)
        _ = _ := by ring
  have hne0 : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := ae_iff.2 (by simp)
  have h_eq_Ioi : (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =
      (‖c‖ ^ 2 / 2) * ∫ τ in Ioi (0 : ℝ),
        (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
    have hae : (fun k : ℝ ↦ (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * ((1 + k ^ 2) ^ s * Real.sqrt (k ^ 2) *
            ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) := by
      filter_upwards [hHᵢ, hne0] with k hk hkne
      by_cases hpos : 0 < k
      · have hge : 0 ≤ k := hpos.le
        rw [hk, ite_eq_left hge, indicator_of_mem hpos,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hge, Real.sqrt_sq hge]
        ring
      · have hnotge : ¬ 0 ≤ k := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hkne))
        rw [hk, ite_eq_right hnotge, indicator_of_notMem hpos]
        simp
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_Ioi_comp_sq_mul_two_mul hsub_int]
  have h_bound_sq : (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) ≤
      (‖c‖ * (2 : ℝ) ^ ((2 * s + 1) / 8 - 1 / 2)) ^ 2 *
        (∫ τ : ℝ, (1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
          ‖(fourierPlancherel1D h : ℝ → ℂ) τ‖ ^ 2) := by
    rw [h_eq_Ioi, ← integral_comp_sign_mul (F := fun τ : ℝ ↦
      (1 + τ ^ 2) ^ ((2 * s + 1) / 4) * ‖(fourierPlancherel1D h : ℝ → ℂ) τ‖ ^ 2) hσ]
    simp only [hσ_sq]
    have hint_le : (∫ τ in Ioi (0 : ℝ),
        (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2) ≤
        (2 : ℝ) ^ ((2 * s + 1) / 4) * ∫ τ : ℝ,
          (1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
            ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
      calc (∫ τ in Ioi (0 : ℝ),
            (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)
          ≤ ∫ τ in Ioi (0 : ℝ),
              (2 : ℝ) ^ ((2 * s + 1) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
                ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2) :=
            setIntegral_mono_on hsub_int hdom_Ioi measurableSet_Ioi fun τ hτ ↦ by
              calc (1 + τ) ^ s * Real.sqrt τ * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2
                  ≤ ((2 : ℝ) ^ ((2 * s + 1) / 4) * (1 + τ ^ 2) ^ ((2 * s + 1) / 4)) *
                      ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right
                      (one_add_rpow_mul_sqrt_le hs (mem_Ioi.1 hτ).le) (sq_nonneg _)
                _ = _ := by ring
        _ ≤ ∫ τ : ℝ,
              (2 : ℝ) ^ ((2 * s + 1) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
                ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2) :=
            setIntegral_le_integral (hh_int_σ.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
        _ = (2 : ℝ) ^ ((2 * s + 1) / 4) * ∫ τ : ℝ,
              (1 + τ ^ 2) ^ ((2 * s + 1) / 4) *
                ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
            integral_const_mul _ _
    have hpow2 : (‖c‖ * (2 : ℝ) ^ ((2 * s + 1) / 8 - 1 / 2)) ^ 2 =
        (‖c‖ ^ 2 / 2) * (2 : ℝ) ^ ((2 * s + 1) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 * s + 1) / 8 - 1 / 2) * (2 : Nat) = (2 * s + 1) / 4 + (-1 : ℝ) := by
        norm_num; ring
      rw [hexp, Real.rpow_add (by positivity), Real.rpow_neg_one]
      ring
    rw [hpow2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hmeas_LHS : AEStronglyMeasurable
      (fun k : ℝ ↦ ((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D Hᵢ k) volume :=
    (measurable_one_add_sq_rpow (s / 2)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hmem : MemSobolevH1D s Hᵢ := by
    rw [memSobolevH1D_def, memLp_two_iff_integrable_sq_norm hmeas_LHS]
    have hint_eq : IntegrableOn (fun k : ℝ ↦
        ‖((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D Hᵢ k‖ ^ 2) (Ioi 0) volume := by
      have hmul_int : IntegrableOn (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * ((1 + k ^ 2) ^ s * Real.sqrt (k ^ 2) *
            ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) (Ioi 0) volume :=
        (integrableOn_Ioi_comp_sq_mul_two_mul hsub_int).const_mul (‖c‖ ^ 2 / 2)
      refine hmul_int.congr ?_
      filter_upwards [ae_restrict_of_ae hHᵢ, ae_restrict_mem measurableSet_Ioi] with k hk hpos
      have hge : 0 ≤ k := (mem_Ioi.1 hpos).le
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_mul_natCast (by positivity), hk, ite_eq_left hge,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hge, Real.sqrt_sq hge,
        show s / 2 * (2 : Nat) = s by norm_num]
      ring
    rw [integrable_congr (ae_eq_Ioi_indicator_of_ae_zero_left hHᵢ)]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hint_eq
  refine ⟨hmem, ?_⟩
  rw [sobolevH1DNorm_def, sobolevH1DNorm_def]
  exact (Real.sqrt_le_sqrt h_bound_sq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

/-- Homogeneous frequency-halving Sobolev transfer for Neumann boundary conditions:
if `\hat{H}_i(k) = c \hat{h}(\sigma k^2) \mathbf{1}_{k \ge 0}` (`\sigma \in \{1, -1\}`, `s ≥ 0`),
then `‖H_i‖_{\dot{H}^s(ℝ)} ≤ ‖c‖ * 2^{-1/2} * ‖h‖_{\dot{H}^{(2s-1)/4}(ℝ)}`. -/
theorem homSobolevH1DNorm_halfLineQuadFreq_le {s : ℝ} (hs : 0 ≤ s) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (c : ℂ) {h Hᵢ : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : MemHomSobolevH1D ((2 * s - 1) / 4) h)
    (hHᵢ : (fourierPlancherel1D Hᵢ : ℝ → ℂ) =ᵐ[volume]
      fun k ↦ if 0 ≤ k then c * (fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2) else 0) :
    MemHomSobolevH1D s Hᵢ ∧
      homSobolevH1DNorm s Hᵢ ≤
        ‖c‖ * (2 : ℝ) ^ (-(1 : ℝ) / 2) * homSobolevH1DNorm ((2 * s - 1) / 4) h := by
  have hh_int := integrable_hom_weighted_sq_of_memHomSobolevH1D hh
  have hh_int_σ := integrable_comp_sign_mul hh_int hσ
  have habs_eq : (fun τ : ℝ ↦
      |τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2) =
      fun τ : ℝ ↦
      |σ * τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
    ext τ; have habs : |σ * τ| = |τ| := by rcases hσ with rfl | rfl <;> simp
    rw [habs]
  have hsub_int : IntegrableOn (fun τ : ℝ ↦
      |τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2)
      (Ioi 0) volume := by
    rw [habs_eq]; exact hh_int_σ.integrableOn
  have hne0 : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := ae_iff.2 (by simp)
  have h_eq_Ioi : (∫ k : ℝ, |k| ^ (2 * s) * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =
      (‖c‖ ^ 2 / 2) * ∫ τ in Ioi (0 : ℝ),
        |τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
    have hae : (fun k : ℝ ↦ |k| ^ (2 * s) * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * (|k ^ 2| ^ (2 * ((2 * s - 1) / 4)) *
            ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) := by
      filter_upwards [hHᵢ, hne0] with k hk hkne
      by_cases hpos : 0 < k
      · have hge : 0 ≤ k := hpos.le
        rw [hk, ite_eq_left hge, indicator_of_mem hpos, norm_mul,
          abs_of_pos hpos, abs_of_pos (sq_pos_of_pos hpos), ← Real.rpow_natCast k 2,
          ← Real.rpow_mul hge,
          show (2 : Nat) * (2 * ((2 * s - 1) / 4)) = 2 * s - 1 by norm_num; ring,
          show k ^ (2 * s) = k ^ (2 * s - 1) * k by
            calc k ^ (2 * s) = k ^ ((2 * s - 1) + 1) := by congr 1; ring
              _ = k ^ (2 * s - 1) * k ^ (1 : ℝ) := Real.rpow_add hpos _ _
              _ = k ^ (2 * s - 1) * k := by rw [Real.rpow_one]]
        ring
      · have hnotge : ¬ 0 ≤ k := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hkne))
        rw [hk, ite_eq_right hnotge, indicator_of_notMem hpos]; simp
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_Ioi_comp_sq_mul_two_mul hsub_int]
  have h_bound_sq : (∫ k : ℝ, |k| ^ (2 * s) * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) ≤
      (‖c‖ * (2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 *
        (∫ τ : ℝ, |τ| ^ (2 * ((2 * s - 1) / 4)) *
          ‖(fourierPlancherel1D h : ℝ → ℂ) τ‖ ^ 2) := by
    rw [h_eq_Ioi, habs_eq, ← integral_comp_sign_mul (F := fun τ : ℝ ↦
      |τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) τ‖ ^ 2) hσ]
    have hint_le : (∫ τ in Ioi (0 : ℝ),
        |σ * τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2) ≤
        ∫ τ : ℝ,
          |σ * τ| ^ (2 * ((2 * s - 1) / 4)) * ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
      setIntegral_le_integral hh_int_σ (ae_of_all _ fun _ ↦ by positivity)
    have hpow2 : (‖c‖ * (2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = ‖c‖ ^ 2 / 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    rw [hpow2]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hmeas_LHS : AEStronglyMeasurable
      (fun k : ℝ ↦ (|k| ^ s : ℝ) • fourierPlancherel1D Hᵢ k) volume :=
    ((Continuous.rpow_const continuous_abs (fun _ ↦ Or.inr hs)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _))
  have hmem : MemHomSobolevH1D s Hᵢ := by
    rw [memHomSobolevH1D_def, memLp_two_iff_integrable_sq_norm hmeas_LHS]
    have hint_eq : IntegrableOn (fun k : ℝ ↦
        ‖(|k| ^ s : ℝ) • fourierPlancherel1D Hᵢ k‖ ^ 2) (Ioi 0) volume := by
      have hmul_int : IntegrableOn (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * (|k ^ 2| ^ (2 * ((2 * s - 1) / 4)) *
            ‖(fourierPlancherel1D h : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) (Ioi 0) volume :=
        (integrableOn_Ioi_comp_sq_mul_two_mul hsub_int).const_mul (‖c‖ ^ 2 / 2)
      refine hmul_int.congr ?_
      filter_upwards [ae_restrict_of_ae hHᵢ, ae_restrict_mem measurableSet_Ioi] with k hk hpos
      have hpos' : 0 < k := mem_Ioi.1 hpos
      have hge : 0 ≤ k := hpos'.le
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_mul_natCast (abs_nonneg _), hk, ite_eq_left hge,
        norm_mul, abs_of_pos hpos', abs_of_pos (sq_pos_of_pos hpos'),
        ← Real.rpow_natCast k 2, ← Real.rpow_mul hge,
        show s * (2 : Nat) = 2 * s by norm_num; ring,
        show (2 : Nat) * (2 * ((2 * s - 1) / 4)) = 2 * s - 1 by norm_num; ring,
        show k ^ (2 * s) = k ^ (2 * s - 1) * k by
          calc k ^ (2 * s) = k ^ ((2 * s - 1) + 1) := by congr 1; ring
            _ = k ^ (2 * s - 1) * k ^ (1 : ℝ) := Real.rpow_add hpos' _ _
            _ = k ^ (2 * s - 1) * k := by rw [Real.rpow_one]]
      ring
    rw [integrable_congr (ae_eq_Ioi_indicator_of_ae_zero_left hHᵢ)]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hint_eq
  refine ⟨hmem, ?_⟩
  rw [homSobolevH1DNorm_def, homSobolevH1DNorm_def]
  exact (Real.sqrt_le_sqrt h_bound_sq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

/-- Inhomogeneous Neumann primitive Sobolev transfer (`s ≥ 0`):
if `\hat{H}_i(k) = c \hat{h}_e(\sigma k^2) \mathbf{1}_{k \ge 0}` (`\sigma \in \{1, -1\}`), where
`h_e` is represented on the frequency side by `fourierIntegral1D h_e` satisfying a.e.
`‖fourierIntegral1D h_e τ‖ = |τ| * ‖(fourierPlancherel1D H : ℝ → ℂ) τ‖`, then
`‖H_i‖_{H^s(ℝ)} ≤ ‖c‖ * 2^{(2s+3)/8 - 1/2} * ‖H‖_{H^{(2s+3)/4}(ℝ)}`. -/
theorem sobolevH1DNorm_halfLineQuadFreq_of_primitive_le {s : ℝ} (hs : 0 ≤ s) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (c : ℂ) {h_e : ℝ → ℂ} {H Hᵢ : Lp ℂ 2 (volume : Measure ℝ)}
    (hH : MemSobolevH1D ((2 * s + 3) / 4) H)
    (hderiv : ∀ᵐ τ ∂(volume : Measure ℝ), ‖fourierIntegral1D h_e τ‖ =
      |τ| * ‖(fourierPlancherel1D H : ℝ → ℂ) τ‖)
    (hHᵢ : (fourierPlancherel1D Hᵢ : ℝ → ℂ) =ᵐ[volume]
      fun k ↦ if 0 ≤ k then c * fourierIntegral1D h_e (σ * k ^ 2) else 0) :
    MemSobolevH1D s Hᵢ ∧
      sobolevH1DNorm s Hᵢ ≤
        ‖c‖ * (2 : ℝ) ^ ((2 * s + 3) / 8 - 1 / 2) * sobolevH1DNorm ((2 * s + 3) / 4) H := by
  have hσ_sq : ∀ τ : ℝ, (σ * τ) ^ 2 = τ ^ 2 := fun τ ↦ by rcases hσ with rfl | rfl <;> ring
  have hH_int := integrable_weighted_sq_of_memSobolevH1D hH
  have hH_int_σ : Integrable (fun τ : ℝ ↦
      (1 + τ ^ 2) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2)
      volume := by
    simpa only [hσ_sq] using integrable_comp_sign_mul hH_int hσ
  have hdom_Ioi : IntegrableOn (fun τ : ℝ ↦
      (2 : ℝ) ^ ((2 * s + 3) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
        ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2)) (Ioi 0) volume :=
    (hH_int_σ.const_mul ((2 : ℝ) ^ ((2 * s + 3) / 4))).integrableOn
  have hsub_int : IntegrableOn (fun τ : ℝ ↦
      (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2)
      (Ioi 0) volume := by
    refine hdom_Ioi.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ ↦ ?_))
    · have hc1 : AEStronglyMeasurable (fun τ : ℝ ↦ (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2))
          (volume.restrict (Ioi 0)) :=
        ((Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hs)).mul
          (Continuous.rpow_const continuous_id
            (fun _ ↦ Or.inr (by norm_num)))).aestronglyMeasurable.restrict
      have hc2 : AEStronglyMeasurable
          (fun τ : ℝ ↦ ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2)
          (volume.restrict (Ioi 0)) := by
        have hcomp : AEStronglyMeasurable
            (fun τ : ℝ ↦ (fourierPlancherel1D H : ℝ → ℂ) (σ * τ)) volume := by
          rcases hσ with rfl | rfl
          · simpa using Lp.aestronglyMeasurable _
          · simpa [Function.comp_def] using
              (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
                (Measure.measurePreserving_neg volume).quasiMeasurePreserving
        exact (hcomp.norm.pow 2).restrict
      exact hc1.mul hc2
    · have hτ0 : 0 < τ := mem_Ioi.1 hτ
      rw [Real.norm_of_nonneg (by positivity)]
      calc (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2
          ≤ ((2 : ℝ) ^ ((2 * s + 3) / 4) * (1 + τ ^ 2) ^ ((2 * s + 3) / 4)) *
              ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (one_add_rpow_mul_rpow_three_halves_le hs hτ0) (sq_nonneg _)
        _ = _ := by ring
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hderiv_Ioi : ∀ᵐ k ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖fourierIntegral1D h_e (σ * k ^ 2)‖ =
        |σ * k ^ 2| * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * k ^ 2)‖ := by
    obtain ⟨S_null, hS_sub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null
      (ae_iff.1 hderiv)
    have h_all : Integrable (fun τ : ℝ ↦ S_null.indicator (fun _ : ℝ ↦ (1 : ℝ)) (σ * τ))
        volume := by
      have h1 : Integrable (S_null.indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
        (integrable_indicator_iff hS_meas).2
          (integrableOn_const (by rw [hS_zero]; exact ENNReal.zero_ne_top) eNorm_ne_top)
      exact integrable_comp_sign_mul h1 hσ
    have h_int_zero : ∫ k in Ioi (0 : ℝ),
        (S_null.indicator (fun _ : ℝ ↦ (1 : ℝ)) (σ * k ^ 2)) * (2 * k) = 0 := by
      rw [integral_Ioi_comp_sq_mul_two_mul h_all.integrableOn]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have h_null_σ : volume ((fun τ : ℝ ↦ σ * τ) ⁻¹' S_null) = 0 := by
        rcases hσ with rfl | rfl
        · simpa using hS_zero
        · simpa [(Measure.measurePreserving_neg volume).measure_preimage
            hS_meas.nullMeasurableSet] using hS_zero
      have hae_not : ∀ᵐ τ ∂(volume : Measure ℝ), σ * τ ∉ S_null :=
        ae_iff.2 (by simpa [Set.preimage] using h_null_σ)
      exact hae_not.mono fun τ hτ _ ↦ indicator_of_notMem hτ (fun _ : ℝ ↦ (1 : ℝ))
    have h_ae_prod : (fun k : ℝ ↦
        (S_null.indicator (fun _ : ℝ ↦ (1 : ℝ)) (σ * k ^ 2)) * (2 * k)) =ᵐ[volume.restrict (Ioi 0)]
        0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_
        (integrableOn_Ioi_comp_sq_mul_two_mul h_all.integrableOn)).1 h_int_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have : 0 < k := mem_Ioi.1 hk
      by_cases hm : σ * k ^ 2 ∈ S_null <;> simp [hm, this.le]
    filter_upwards [h_ae_prod, ae_restrict_mem measurableSet_Ioi] with k hk hpos
    have hne : 2 * k ≠ 0 := by linarith [mem_Ioi.1 hpos]
    have h_ind0 : S_null.indicator (fun _ : ℝ ↦ (1 : ℝ)) (σ * k ^ 2) = 0 :=
      (mul_eq_zero.1 hk).resolve_right hne
    have hnot_mem : σ * k ^ 2 ∉ S_null := by
      by_contra hm; simp [indicator_of_mem hm] at h_ind0
    by_contra hneq; exact hnot_mem (hS_sub hneq)
  have hne0 : ∀ᵐ k ∂(volume : Measure ℝ), k ≠ 0 := ae_iff.2 (by simp)
  have h_eq_Ioi : (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =
      (‖c‖ ^ 2 / 2) * ∫ τ in Ioi (0 : ℝ),
        (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
    have hae : (fun k : ℝ ↦ (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * ((1 + k ^ 2) ^ s * (k ^ 2) ^ ((3 : ℝ) / 2) *
            ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) := by
      filter_upwards [hHᵢ, hne0, (ae_restrict_iff' measurableSet_Ioi).1 hderiv_Ioi] with
        k hk hkne hd_k
      by_cases hpos : 0 < k
      · have hge : 0 ≤ k := hpos.le
        rw [hk, ite_eq_left hge, indicator_of_mem hpos, norm_mul,
          hd_k hpos, abs_mul, hσ_abs, one_mul, abs_of_pos (sq_pos_of_pos hpos),
          show (k ^ 2) ^ ((3 : ℝ) / 2) = k ^ 3 by
            rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hge]; norm_num]
        field_simp
      · have hnotge : ¬ 0 ≤ k := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hkne))
        rw [hk, ite_eq_right hnotge, indicator_of_notMem hpos]; simp
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
      integral_const_mul, integral_Ioi_comp_sq_mul_two_mul hsub_int]
  have h_bound_sq : (∫ k : ℝ, (1 + k ^ 2) ^ s * ‖fourierPlancherel1D Hᵢ k‖ ^ 2) ≤
      (‖c‖ * (2 : ℝ) ^ ((2 * s + 3) / 8 - 1 / 2)) ^ 2 *
        (∫ τ : ℝ, (1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
          ‖(fourierPlancherel1D H : ℝ → ℂ) τ‖ ^ 2) := by
    rw [h_eq_Ioi, ← integral_comp_sign_mul (F := fun τ : ℝ ↦
      (1 + τ ^ 2) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H : ℝ → ℂ) τ‖ ^ 2) hσ]
    simp only [hσ_sq]
    have hint_le : (∫ τ in Ioi (0 : ℝ),
        (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2) ≤
        (2 : ℝ) ^ ((2 * s + 3) / 4) * ∫ τ : ℝ,
          (1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
            ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2 := by
      calc (∫ τ in Ioi (0 : ℝ),
            (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2)
          ≤ ∫ τ in Ioi (0 : ℝ),
              (2 : ℝ) ^ ((2 * s + 3) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
                ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2) :=
            setIntegral_mono_on hsub_int hdom_Ioi measurableSet_Ioi fun τ hτ ↦ by
              calc (1 + τ) ^ s * τ ^ ((3 : ℝ) / 2) * ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2
                  ≤ ((2 : ℝ) ^ ((2 * s + 3) / 4) * (1 + τ ^ 2) ^ ((2 * s + 3) / 4)) *
                      ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right
                      (one_add_rpow_mul_rpow_three_halves_le hs (mem_Ioi.1 hτ)) (sq_nonneg _)
                _ = _ := by ring
        _ ≤ ∫ τ : ℝ,
              (2 : ℝ) ^ ((2 * s + 3) / 4) * ((1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
                ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2) :=
            setIntegral_le_integral (hH_int_σ.const_mul _) (ae_of_all _ fun _ ↦ by positivity)
        _ = (2 : ℝ) ^ ((2 * s + 3) / 4) * ∫ τ : ℝ,
              (1 + τ ^ 2) ^ ((2 * s + 3) / 4) *
                ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * τ)‖ ^ 2 := integral_const_mul _ _
    have hpow2 : (‖c‖ * (2 : ℝ) ^ ((2 * s + 3) / 8 - 1 / 2)) ^ 2 =
        (‖c‖ ^ 2 / 2) * (2 : ℝ) ^ ((2 * s + 3) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity),
        show ((2 * s + 3) / 8 - 1 / 2) * (2 : Nat) = (2 * s + 3) / 4 + (-1 : ℝ) by norm_num; ring,
        Real.rpow_add (by positivity), Real.rpow_neg_one]; ring
    rw [hpow2, mul_assoc]; exact mul_le_mul_of_nonneg_left hint_le (by positivity)
  have hmeas_LHS : AEStronglyMeasurable
      (fun k : ℝ ↦ ((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D Hᵢ k) volume :=
    (measurable_one_add_sq_rpow (s / 2)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hmem : MemSobolevH1D s Hᵢ := by
    rw [memSobolevH1D_def, memLp_two_iff_integrable_sq_norm hmeas_LHS]
    have hint_eq : IntegrableOn (fun k : ℝ ↦
        ‖((1 + k ^ 2) ^ (s / 2) : ℝ) • fourierPlancherel1D Hᵢ k‖ ^ 2) (Ioi 0) volume := by
      have hmul_int : IntegrableOn (fun k : ℝ ↦
          (‖c‖ ^ 2 / 2) * ((1 + k ^ 2) ^ s * (k ^ 2) ^ ((3 : ℝ) / 2) *
            ‖(fourierPlancherel1D H : ℝ → ℂ) (σ * k ^ 2)‖ ^ 2 * (2 * k))) (Ioi 0) volume :=
        (integrableOn_Ioi_comp_sq_mul_two_mul hsub_int).const_mul (‖c‖ ^ 2 / 2)
      refine hmul_int.congr ?_
      filter_upwards [ae_restrict_of_ae hHᵢ, ae_restrict_mem measurableSet_Ioi,
        hderiv_Ioi] with k hk hpos hd_k
      have hpos' : 0 < k := mem_Ioi.1 hpos
      have hge : 0 ≤ k := hpos'.le
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_mul_natCast (by positivity), hk, ite_eq_left hge,
        norm_mul, hd_k, abs_mul, hσ_abs, one_mul, abs_of_pos (sq_pos_of_pos hpos'),
        show s / 2 * (2 : Nat) = s by norm_num,
        show (k ^ 2) ^ ((3 : ℝ) / 2) = k ^ 3 by
          rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hge]; norm_num]
      field_simp
    rw [integrable_congr (ae_eq_Ioi_indicator_of_ae_zero_left hHᵢ)]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hint_eq
  refine ⟨hmem, ?_⟩
  rw [sobolevH1DNorm_def, sobolevH1DNorm_def]
  exact (Real.sqrt_le_sqrt h_bound_sq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

end QuadraticTransfer

/-! ### 3. Zero-mean compactly supported extension and primitive -/

section ZeroMeanExtension

private lemma integrable_and_memLp_two_of_bdd_support {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℂ} {M : ℝ}
    (hmeas : AEStronglyMeasurable f volume)
    (hsupp : ∀ t : ℝ, t ∉ Icc (0 : ℝ) R → f t = 0)
    (hbdd : ∀ t ∈ Icc (0 : ℝ) R, ‖f t‖ ≤ M) :
    Integrable f volume ∧ MemLp f 2 volume ∧ (∫ t : ℝ, ‖f t‖ ^ 2) ≤ R * M ^ 2 := by
  have hind : f = (Icc (0 : ℝ) R).indicator f := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) R <;> simp [ht, hsupp t]
  have hfin : volume (Icc (0 : ℝ) R) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hint_on : IntegrableOn f (Icc (0 : ℝ) R) volume :=
    (integrableOn_const (C := M) hfin eNorm_ne_top).mono' hmeas.restrict
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hbdd))
  have hsq_on : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Icc (0 : ℝ) R) volume :=
    (integrableOn_const (C := M ^ 2) hfin eNorm_ne_top).mono' (hmeas.norm.pow 2).restrict
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbdd t ht) 2))
  have hsq_ind : (fun t : ℝ ↦ ‖f t‖ ^ 2) =
      (Icc (0 : ℝ) R).indicator (fun t : ℝ ↦ ‖f t‖ ^ 2) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) R <;> simp [ht, hsupp t]
  have hsq_int : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume := by
    rw [hsq_ind]; exact (integrable_indicator_iff measurableSet_Icc).2 hsq_on
  refine ⟨by rw [hind]; exact (integrable_indicator_iff measurableSet_Icc).2 hint_on,
    (memLp_two_iff_integrable_sq_norm hmeas).2 hsq_int, ?_⟩
  rw [hsq_ind, integral_indicator measurableSet_Icc]
  calc ∫ t in Icc (0 : ℝ) R, ‖f t‖ ^ 2
      ≤ ∫ _ in Icc (0 : ℝ) R, M ^ 2 :=
        setIntegral_mono_on hsq_on (integrableOn_const (C := M ^ 2) hfin eNorm_ne_top)
          measurableSet_Icc fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hbdd t ht) 2
    _ = R * M ^ 2 := by simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hR]

private noncomputable def unitBump1D : ℝ → ℂ :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let I_b : ℝ := ∫ x : ℝ, b x
  fun x ↦ ((I_b⁻¹ * b x : ℝ) : ℂ)

private lemma unitBump1D_props :
    ContDiff ℝ (⊤ : ℕ∞) unitBump1D ∧
    HasCompactSupport unitBump1D ∧
    (∀ x : ℝ, x ∉ Metric.ball (0 : ℝ) (1 / 2) → unitBump1D x = 0) ∧
    Integrable unitBump1D volume ∧
    MemLp unitBump1D 2 volume ∧
    (∫ x : ℝ, unitBump1D x) = 1 ∧
    (∫ x : ℝ, ‖unitBump1D x‖) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_int : Integrable b volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  let I_b : ℝ := ∫ x : ℝ, b x
  have hIb_pos : 0 < I_b :=
    integral_pos_of_integrable_nonneg_ne_zero b.continuous hb_int (fun _ ↦ b.nonneg) (x := 0)
      (b.pos_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))).ne'
  have hdef : unitBump1D = fun x ↦ ((I_b⁻¹ * b x : ℝ) : ℂ) := rfl
  have hcont : ContDiff ℝ (⊤ : ℕ∞) unitBump1D :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff)
  have hsupp_ball : ∀ x : ℝ, x ∉ Metric.ball (0 : ℝ) (1 / 2) → unitBump1D x = 0 := by
    intro x hx
    have hdist : b.rOut ≤ dist x 0 := by simpa [b, Metric.mem_ball, not_lt] using hx
    simp [hdef, b.zero_of_le_dist hdist]
  have hsupp : HasCompactSupport unitBump1D := by
    rw [hdef]
    exact b.hasCompactSupport.comp_left (g := fun y : ℝ ↦ ((I_b⁻¹ * y : ℝ) : ℂ)) (by simp)
  have hint : Integrable unitBump1D volume := hcont.continuous.integrable_of_hasCompactSupport hsupp
  have hlp : MemLp unitBump1D 2 volume := hcont.continuous.memLp_of_hasCompactSupport hsupp
  have hint1 : (∫ x : ℝ, unitBump1D x) = 1 := by
    have hre : (∫ x : ℝ, ((I_b⁻¹ * b x : ℝ) : ℂ)) = ((∫ x : ℝ, I_b⁻¹ * b x : ℝ) : ℂ) :=
      integral_ofReal
    rw [hdef, hre, integral_const_mul, inv_mul_cancel₀ hIb_pos.ne', Complex.ofReal_one]
  have hL1 : (∫ x : ℝ, ‖unitBump1D x‖) = 1 := by
    have hnorm : (fun x : ℝ ↦ ‖unitBump1D x‖) = fun x : ℝ ↦ I_b⁻¹ * b x := by
      ext x
      simp only [hdef, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hIb_pos.le) b.nonneg)]
    rw [hnorm, integral_const_mul, inv_mul_cancel₀ hIb_pos.ne']
  exact ⟨hcont, hsupp, hsupp_ball, hint, hlp, hint1, hL1⟩

private lemma exists_zeroMeanExtension_aux {s_lo : ℝ} (hs_lo : 0 ≤ s_lo) {T' : ℝ} (hT' : 0 < T')
    {h : Lp ℂ 2 (volume : Measure ℝ)} (hh_sob : MemSobolevH1D s_lo h)
    (hh_supp : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc (0 : ℝ) T' → h t = 0) :
    let K₀ := sobolevH1DNorm s_lo (unitBump1D_props.2.2.2.2.1.toLp unitBump1D)
    ∃ (h_e : ℝ → ℂ) (hh_e_lp : MemLp h_e 2 volume),
      Integrable h_e volume ∧
      (∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → h_e t = 0) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (0 : ℝ) T' → h_e t = h t) ∧
      (∫ t in (0 : ℝ)..(T' + 1), h_e t) = 0 ∧
      (∫ t : ℝ, ‖h_e t‖) ≤ 2 * Real.sqrt T' * sobolevH1DNorm s_lo h ∧
      MemSobolevH1D s_lo (hh_e_lp.toLp h_e) ∧
      sobolevH1DNorm s_lo (hh_e_lp.toLp h_e) ≤ (1 + K₀) * (1 + T') * sobolevH1DNorm s_lo h := by
  obtain ⟨hχ₀_cont, hχ₀_supp, hχ₀_ball, hχ₀_int, hχ₀_lp, hχ₀_int1, hχ₀_L1⟩ := unitBump1D_props
  let χ₀_lp := hχ₀_lp.toLp unitBump1D
  have hχ₀_sob : MemSobolevH1D s_lo χ₀_lp := by
    have hsw : ((hχ₀_supp.toSchwartzMap hχ₀_cont).toLp 2 volume : Lp ℂ 2 volume) = χ₀_lp :=
      hχ₀_supp.toSchwartzMap_toLp hχ₀_cont hχ₀_lp
    rw [← hsw, memSobolevH1D_iff_memSobolev, Lp.toTemperedDistribution_toLp_eq]
    exact (hχ₀_supp.toSchwartzMap hχ₀_cont).memSobolev
  let K₀ : ℝ := sobolevH1DNorm s_lo χ₀_lp
  have hL2_h : (∫ x : ℝ, ‖h x‖ ^ 2) ≤ sobolevH1DNorm s_lo h ^ 2 := by
    have h1 := integral_norm_sq_le_sobolevH1DNorm_sq hs_lo hh_sob
    have h2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [integral_nonneg (μ := volume) (fun x : ℝ ↦ sq_nonneg ‖h x‖)]
  let h₀ : ℝ → ℂ := (Icc (0 : ℝ) T').indicator (h : ℝ → ℂ)
  have hh₀_ae : h₀ =ᵐ[volume] h := by
    filter_upwards [hh_supp] with t ht
    by_cases hmem : t ∈ Icc (0 : ℝ) T' <;> simp [h₀, hmem, ht]
  have hh₀_mem : MemLp h₀ 2 volume := (Lp.memLp h).ae_eq hh₀_ae.symm
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T')) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hh₀_int : Integrable h₀ volume := by
    have hint_ind : Integrable ((Icc (0 : ℝ) T').indicator h₀) volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        ((hh₀_mem.restrict (Icc (0 : ℝ) T')).integrable one_le_two)
    refine hint_ind.congr (.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Icc (0 : ℝ) T' <;> simp [h₀, ht]
  let m : ℂ := ∫ t in (0 : ℝ)..T', h₀ t
  have hL1_h₀ : (∫ t : ℝ, ‖h₀ t‖) ≤ Real.sqrt T' * sobolevH1DNorm s_lo h := by
    have hind0 : (fun t : ℝ ↦ ‖h₀ t‖) =ᵐ[volume] (Ioc (0 : ℝ) T').indicator (fun t ↦ ‖h₀ t‖) := by
      have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := ae_iff.2 (by simp)
      filter_upwards [hne0] with t ht0
      by_cases hmem : t ∈ Ioc (0 : ℝ) T'
      · simp [hmem]
      · have hnot : t ∉ Icc (0 : ℝ) T' := fun hcc ↦
          hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht0), hcc.2⟩
        simp [h₀, hmem, hnot]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_const (1 : ℝ) (μ := volume.restrict (Ioc (0 : ℝ) T')))
      (hh₀_mem.norm.restrict (Ioc (0 : ℝ) T'))
    have h1_sq : (∫ _ in Ioc (0 : ℝ) T', (1 : ℝ) ^ 2) = T' := by
      simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT'.le]
    have hsq_le : (∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖ ^ 2) ≤ sobolevH1DNorm s_lo h ^ 2 := by
      calc ∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖ ^ 2
          ≤ ∫ t : ℝ, ‖h₀ t‖ ^ 2 :=
            setIntegral_le_integral
              ((memLp_two_iff_integrable_sq_norm hh₀_mem.aestronglyMeasurable).1 hh₀_mem)
              (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ = ∫ t : ℝ, ‖h t‖ ^ 2 :=
            integral_congr_ae (hh₀_ae.mono fun t ht ↦ by dsimp only; rw [ht])
        _ ≤ sobolevH1DNorm s_lo h ^ 2 := hL2_h
    have hprod_sq : (∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖) ^ 2 ≤
        (Real.sqrt T' * sobolevH1DNorm s_lo h) ^ 2 := by
      calc (∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖) ^ 2
          = (∫ t in Ioc (0 : ℝ) T', (1 : ℝ) * ‖h₀ t‖) ^ 2 := by simp
        _ ≤ (∫ _ in Ioc (0 : ℝ) T', (1 : ℝ) ^ 2) * ∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖ ^ 2 := hcs
        _ ≤ T' * sobolevH1DNorm s_lo h ^ 2 := by rw [h1_sq]; gcongr
        _ = (Real.sqrt T' * sobolevH1DNorm s_lo h) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT'.le]
    rw [integral_congr_ae hind0, integral_indicator measurableSet_Ioc]
    calc ∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖
        = Real.sqrt ((∫ t in Ioc (0 : ℝ) T', ‖h₀ t‖) ^ 2) :=
          (Real.sqrt_sq (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt T' * sobolevH1DNorm s_lo h) ^ 2) := Real.sqrt_le_sqrt hprod_sq
      _ = Real.sqrt T' * sobolevH1DNorm s_lo h :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sobolevH1DNorm_nonneg _ _))
  have hm_sqrt : ‖m‖ ≤ Real.sqrt T' * sobolevH1DNorm s_lo h := by
    rw [show m = ∫ t in Ioc (0 : ℝ) T', h₀ t from intervalIntegral.integral_of_le hT'.le]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_le_integral hh₀_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)).trans hL1_h₀)
  have hm_bound : ‖m‖ ≤ (1 + T') * sobolevH1DNorm s_lo h := by
    have hsqrt_T : Real.sqrt T' ≤ 1 + T' := by
      have : T' ≤ (1 + T') ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by linarith)])
    exact hm_sqrt.trans (mul_le_mul_of_nonneg_right hsqrt_T (sobolevH1DNorm_nonneg _ _))
  let t₀ : ℝ := T' + 1 / 2
  let χ_shift : ℝ → ℂ := fun t ↦ unitBump1D (t - t₀)
  have hχ_shift_supp : ∀ t : ℝ, t ∉ Ioo T' (T' + 1) → χ_shift t = 0 := by
    intro t ht; refine hχ₀_ball (t - t₀) ?_
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt, mem_Ioo, not_and_or,
      not_lt] at ht ⊢
    dsimp only [t₀]; rcases ht with hle | hge <;> [left; right] <;> linarith
  have hχ_shift_int : Integrable χ_shift volume := hχ₀_int.comp_sub_right t₀
  have hχ_shift_lp : MemLp χ_shift 2 volume :=
    hχ₀_lp.comp_measurePreserving (measurePreserving_sub_right volume t₀)
  let h_e : ℝ → ℂ := fun t ↦ h₀ t - m * χ_shift t
  have hh_e_int : Integrable h_e volume := hh₀_int.sub (hχ_shift_int.const_mul m)
  have hh_e_lp : MemLp h_e 2 volume := hh₀_mem.sub (hχ_shift_lp.const_smul m)
  have hh_e_supp : ∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → h_e t = 0 := by
    intro t ht
    have ht1 : t ∉ Icc (0 : ℝ) T' := fun hm ↦ ht ⟨hm.1, by linarith [hm.2]⟩
    have ht2 : t ∉ Ioo T' (T' + 1) := fun hm ↦ ht ⟨by linarith [hm.1], hm.2.le⟩
    simp [h_e, h₀, indicator_of_notMem ht1, hχ_shift_supp t ht2]
  have hh_e_agree : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (0 : ℝ) T' → h_e t = h t := by
    filter_upwards [hh₀_ae] with t ht hmem
    have ht2 : t ∉ Ioo T' (T' + 1) := fun hm ↦ by linarith [hmem.2, hm.1]
    simp [h_e, hχ_shift_supp t ht2, ht]
  have hh_e_mean : (∫ t in (0 : ℝ)..(T' + 1), h_e t) = 0 := by
    have h_all : (∫ t in (0 : ℝ)..(T' + 1), h_e t) = ∫ t : ℝ, h_e t := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := ae_iff.2 (by simp)
      filter_upwards [hne0] with t ht0
      by_cases hm : t ∈ Ioc (0 : ℝ) (T' + 1)
      · rw [indicator_of_mem hm]
      · have hnot : t ∉ Icc (0 : ℝ) (T' + 1) := fun hcc ↦
          hm ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht0), hcc.2⟩
        simp [indicator_of_notMem hm, hh_e_supp t hnot]
    have hh₀_all : (∫ t : ℝ, h₀ t) = m := by
      rw [show h₀ = (Icc (0 : ℝ) T').indicator (h : ℝ → ℂ) from rfl,
        integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT'.le]
      dsimp only [m]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT'.le] at ht; simp [h₀, ht]
    rw [h_all, integral_sub hh₀_int (hχ_shift_int.const_mul m), hh₀_all, integral_const_mul,
      integral_sub_right_eq_self unitBump1D t₀, hχ₀_int1, mul_one, sub_self]
  have hh_e_L1 : (∫ τ : ℝ, ‖h_e τ‖) ≤ 2 * Real.sqrt T' * sobolevH1DNorm s_lo h := by
    calc ∫ τ : ℝ, ‖h₀ τ - m * χ_shift τ‖
        ≤ ∫ τ : ℝ, (‖h₀ τ‖ + ‖m‖ * ‖χ_shift τ‖) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hh₀_int.norm.add (hχ_shift_int.norm.const_mul ‖m‖))
            (ae_of_all _ fun τ ↦ by simpa [norm_mul] using norm_sub_le (h₀ τ) (m * χ_shift τ))
      _ = (∫ τ : ℝ, ‖h₀ τ‖) + ‖m‖ * (∫ τ : ℝ, ‖unitBump1D τ‖) := by
          rw [integral_add hh₀_int.norm (hχ_shift_int.norm.const_mul ‖m‖), integral_const_mul,
            integral_sub_right_eq_self (fun τ : ℝ ↦ ‖unitBump1D τ‖) t₀]
      _ ≤ Real.sqrt T' * sobolevH1DNorm s_lo h +
            (Real.sqrt T' * sobolevH1DNorm s_lo h) * 1 := by rw [hχ₀_L1]; gcongr
      _ = 2 * Real.sqrt T' * sobolevH1DNorm s_lo h := by ring
  have hχ_shift_sob : MemSobolevH1D s_lo (hχ_shift_lp.toLp χ_shift) ∧
      sobolevH1DNorm s_lo (hχ_shift_lp.toLp χ_shift) = K₀ := by
    have hae_four : (fourierPlancherel1D (hχ_shift_lp.toLp χ_shift) : ℝ → ℂ) =ᵐ[volume]
        fun k ↦ Complex.exp (-(k * t₀ : ℝ) * Complex.I) *
          (fourierPlancherel1D χ₀_lp : ℝ → ℂ) k := by
      filter_upwards [hχ_shift_int.coeFn_fourierPlancherel1D_toLp hχ_shift_lp,
        hχ₀_int.coeFn_fourierPlancherel1D_toLp hχ₀_lp] with k hk1 hk2
      rw [hk1, hk2, fourierIntegral1D_sub_const]
    have hnorm_eq : ∀ᵐ k ∂(volume : Measure ℝ),
        ‖(fourierPlancherel1D (hχ_shift_lp.toLp χ_shift) : ℝ → ℂ) k‖ =
          ‖(fourierPlancherel1D χ₀_lp : ℝ → ℂ) k‖ := by
      filter_upwards [hae_four] with k hk
      rw [hk, show -(k * t₀ : ℝ) * Complex.I = (((-(k * t₀) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmem : MemSobolevH1D s_lo (hχ_shift_lp.toLp χ_shift) := by
      rw [memSobolevH1D_def]
      refine hχ₀_sob.of_le_mul (c := 1)
        ((measurable_one_add_sq_rpow _).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards [hnorm_eq] with k hk
      rw [one_mul, norm_smul, norm_smul, hk]
    refine ⟨hmem, ?_⟩
    rw [sobolevH1DNorm_def, show K₀ = sobolevH1DNorm s_lo χ₀_lp from rfl, sobolevH1DNorm_def]
    congr 1
    exact integral_congr_ae (hnorm_eq.mono fun k hk ↦ by dsimp only; rw [hk])
  have hh₀_lp_eq : hh₀_mem.toLp h₀ = h := Lp.ext (hh₀_mem.coeFn_toLp.trans hh₀_ae)
  have hh_e_lp_eq : hh_e_lp.toLp h_e = h + (-m) • hχ_shift_lp.toLp χ_shift := by
    rw [← hh₀_lp_eq]
    apply Lp.ext
    filter_upwards [hh_e_lp.coeFn_toLp,
      Lp.coeFn_add (hh₀_mem.toLp h₀) ((-m) • hχ_shift_lp.toLp χ_shift),
      hh₀_mem.coeFn_toLp, Lp.coeFn_smul (-m) (hχ_shift_lp.toLp χ_shift),
      hχ_shift_lp.coeFn_toLp] with t h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
  have hh_e_sob : MemSobolevH1D s_lo (hh_e_lp.toLp h_e) := by
    rw [hh_e_lp_eq]; exact hh_sob.add (hχ_shift_sob.1.smul (-m))
  have hh_e_sob_norm : sobolevH1DNorm s_lo (hh_e_lp.toLp h_e) ≤
      (1 + K₀) * (1 + T') * sobolevH1DNorm s_lo h := by
    have hK0 : 0 ≤ K₀ := sobolevH1DNorm_nonneg _ _
    rw [hh_e_lp_eq]
    calc sobolevH1DNorm s_lo (h + (-m) • hχ_shift_lp.toLp χ_shift)
        ≤ sobolevH1DNorm s_lo h + sobolevH1DNorm s_lo ((-m) • hχ_shift_lp.toLp χ_shift) :=
          sobolevH1DNorm_add_le hh_sob (hχ_shift_sob.1.smul (-m))
      _ = sobolevH1DNorm s_lo h + ‖m‖ * K₀ := by
          rw [sobolevH1DNorm_smul, norm_neg, hχ_shift_sob.2]
      _ ≤ 1 * (1 + T') * sobolevH1DNorm s_lo h + ((1 + T') * sobolevH1DNorm s_lo h) * K₀ := by
          have h1 : 1 ≤ 1 * (1 + T') := by linarith
          gcongr
          nlinarith [sobolevH1DNorm_nonneg s_lo h]
      _ = (1 + K₀) * (1 + T') * sobolevH1DNorm s_lo h := by ring
  exact ⟨h_e, hh_e_lp, hh_e_int, hh_e_supp, hh_e_agree, hh_e_mean, hh_e_L1, hh_e_sob, hh_e_sob_norm⟩

private lemma primitive_sobolev_bound_of_zeroMean {s K₀ T' N : ℝ} (hs : 1 / 2 ≤ s) (hK₀ : 0 ≤ K₀)
    (hT' : 0 < T') (hN : 0 ≤ N) {h_e : ℝ → ℂ} (hh_e_int : Integrable h_e volume)
    (hh_e_lp : MemLp h_e 2 volume)
    (hh_e_supp : ∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → h_e t = 0)
    (hh_e_mean : (∫ t in (0 : ℝ)..(T' + 1), h_e t) = 0)
    (hh_e_L1 : (∫ t : ℝ, ‖h_e t‖) ≤ 2 * Real.sqrt T' * N)
    (hh_e_sob : MemSobolevH1D ((2 * s - 1) / 4) (hh_e_lp.toLp h_e))
    (hh_e_norm : sobolevH1DNorm ((2 * s - 1) / 4) (hh_e_lp.toLp h_e) ≤ (1 + K₀) * (1 + T') * N) :
    ∃ (H : ℝ → ℂ) (hH_lp : MemLp H 2 volume),
      Integrable H volume ∧
      (∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → H t = 0) ∧
      (∀ᵐ τ ∂(volume : Measure ℝ),
        ‖fourierIntegral1D h_e τ‖ = |τ| * ‖(fourierPlancherel1D (hH_lp.toLp H) : ℝ → ℂ) τ‖) ∧
      MemSobolevH1D ((2 * s + 3) / 4) (hH_lp.toLp H) ∧
      sobolevH1DNorm ((2 * s + 3) / 4) (hH_lp.toLp H) ≤
        (Real.sqrt ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2) + 1) *
          (1 + T') * N := by
  let M_H : ℝ := ∫ τ : ℝ, ‖h_e τ‖
  let H : ℝ → ℂ := (Icc (0 : ℝ) (T' + 1)).indicator (fun u ↦ ∫ τ in (0 : ℝ)..u, h_e τ)
  have hH_meas : AEStronglyMeasurable H volume :=
    AEStronglyMeasurable.indicator
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hh_e_int.intervalIntegrable)
        0).aestronglyMeasurable
      measurableSet_Icc
  have hH_supp : ∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → H t = 0 :=
    fun t ht ↦ indicator_of_notMem ht _
  have hH_bdd : ∀ t ∈ Icc (0 : ℝ) (T' + 1), ‖H t‖ ≤ M_H := by
    intro t ht
    dsimp only [H]
    rw [indicator_of_mem ht, intervalIntegral.integral_of_le ht.1]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hh_e_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  obtain ⟨hH_int, hH_lp, hH_L2_bound⟩ :=
    integrable_and_memLp_two_of_bdd_support (R := T' + 1) (by linarith) hH_meas hH_supp hH_bdd
  let H_lp : Lp ℂ 2 (volume : Measure ℝ) := hH_lp.toLp H
  have hderiv_ae : ∀ᵐ τ ∂(volume : Measure ℝ),
      ‖fourierIntegral1D h_e τ‖ = |τ| * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ := by
    filter_upwards [hH_int.coeFn_fourierPlancherel1D_toLp hH_lp] with τ hτ
    rw [fourierIntegral1D_eq_I_mul_fourierIntegral1D_primitive (by linarith) hh_e_int hh_e_supp
      hh_e_mean τ, ← hτ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hH_L2_final : (∫ t : ℝ, ‖(H_lp : ℝ → ℂ) t‖ ^ 2) ≤ 4 * (1 + T') ^ 2 * N ^ 2 := by
    have hL2_eq : (∫ t : ℝ, ‖(H_lp : ℝ → ℂ) t‖ ^ 2) = ∫ t : ℝ, ‖H t‖ ^ 2 :=
      integral_congr_ae (hH_lp.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
    have hM_sq : M_H ^ 2 ≤ 4 * T' * N ^ 2 :=
      (pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hh_e_L1 2).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt hT'.le]; ring)
    rw [hL2_eq]
    have h1 : T' + 1 ≤ 1 + T' := by linarith
    have h2 : T' ≤ 1 + T' := by linarith
    calc ∫ t : ℝ, ‖H t‖ ^ 2
        ≤ (T' + 1) * M_H ^ 2 := hH_L2_bound
      _ ≤ (1 + T') * (4 * T' * N ^ 2) := by gcongr
      _ ≤ (1 + T') * (4 * (1 + T') * N ^ 2) := by gcongr
      _ = 4 * (1 + T') ^ 2 * N ^ 2 := by ring
  let S_lo : Set ℝ := {τ : ℝ | |τ| ≤ 1}
  have hS_lo : MeasurableSet S_lo := measurableSet_le measurable_norm measurable_const
  let W_hi : ℝ → ℝ := fun τ ↦
    (1 + τ ^ 2) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2
  have hW_meas : AEStronglyMeasurable W_hi volume :=
    (measurable_one_add_sq_rpow _).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hdom_lo : IntegrableOn (fun τ : ℝ ↦
      (2 : ℝ) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2) S_lo volume :=
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)).const_mul
      _).integrableOn
  have hW_lo : IntegrableOn W_hi S_lo volume := by
    refine hdom_lo.mono' hW_meas.restrict ((ae_restrict_iff' hS_lo).2 (ae_of_all _ fun τ hτ ↦ ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq1 : τ ^ 2 ≤ 1 := by have : |τ| ≤ 1 := hτ; nlinarith [abs_nonneg τ, sq_abs τ]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (sq_nonneg _)
  have hhe_int := integrable_weighted_sq_of_memSobolevH1D hh_e_sob
  have hdom_hi : IntegrableOn (fun τ : ℝ ↦
      2 * ((1 + τ ^ 2) ^ ((2 * s - 1) / 4) *
        ‖(fourierPlancherel1D (hh_e_lp.toLp h_e) : ℝ → ℂ) τ‖ ^ 2)) S_loᶜ volume :=
    (hhe_int.const_mul 2).integrableOn
  have hae_he_four : ∀ᵐ τ ∂(volume : Measure ℝ),
      ‖(fourierPlancherel1D (hh_e_lp.toLp h_e) : ℝ → ℂ) τ‖ ^ 2 =
        τ ^ 2 * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 := by
    filter_upwards [hh_e_int.coeFn_fourierPlancherel1D_toLp hh_e_lp, hderiv_ae] with τ h1 h2
    rw [h1, h2, mul_pow, sq_abs]
  have hW_hi : IntegrableOn W_hi S_loᶜ volume := by
    refine hdom_hi.mono' hW_meas.restrict
      ((ae_restrict_iff' hS_lo.compl).2 (hae_he_four.mono fun τ hτ_eq hτ_gt ↦ ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    have hgt1 : 1 < |τ| := by simpa [S_lo] using hτ_gt
    have hsq_ge : 1 ≤ τ ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
    have hexp : (2 * s + 3) / 4 = (2 * s - 1) / 4 + 1 := by ring
    calc W_hi τ
        = (1 + τ ^ 2) ^ ((2 * s - 1) / 4) * (1 + τ ^ 2) ^ (1 : ℝ) *
            ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 := by
          simp only [W_hi, hexp, Real.rpow_add (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
      _ ≤ (1 + τ ^ 2) ^ ((2 * s - 1) / 4) * (2 * τ ^ 2) *
            ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 := by rw [Real.rpow_one]; gcongr; linarith
      _ = 2 * ((1 + τ ^ 2) ^ ((2 * s - 1) / 4) *
            (τ ^ 2 * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2)) := by ring
      _ = _ := by rw [← hτ_eq]
  have hW_int : Integrable W_hi volume :=
    integrableOn_univ.1 (by simpa [Set.union_compl_self] using integrableOn_union.2 ⟨hW_lo, hW_hi⟩)
  have hH_mem_sob : MemSobolevH1D ((2 * s + 3) / 4) H_lp := by
    have hmeas_W : AEStronglyMeasurable
        (fun k : ℝ ↦ ((1 + k ^ 2) ^ (((2 * s + 3) / 4) / 2) : ℝ) •
          (fourierPlancherel1D H_lp : ℝ → ℂ) k) volume :=
      (measurable_one_add_sq_rpow _).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
    rw [memSobolevH1D_def, memLp_two_iff_integrable_sq_norm hmeas_W]
    refine hW_int.congr (.of_forall fun τ ↦ ?_)
    dsimp only [W_hi]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    congr 2; ring
  have h_int_lo : (∫ τ in S_lo, W_hi τ) ≤
      (2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) * (1 + T') ^ 2 * N ^ 2 := by
    calc ∫ τ in S_lo, W_hi τ
        ≤ ∫ τ in S_lo,
            (2 : ℝ) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 :=
          setIntegral_mono_on hW_lo hdom_lo hS_lo fun τ hτ ↦ by
            have hsq1 : τ ^ 2 ≤ 1 := by have : |τ| ≤ 1 := hτ; nlinarith [abs_nonneg τ, sq_abs τ]
            dsimp only [W_hi]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (sq_nonneg _)
      _ ≤ ∫ τ : ℝ,
            (2 : ℝ) ^ ((2 * s + 3) / 4) * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 :=
          setIntegral_le_integral
            (((memLp_two_iff_integrable_sq_norm
              (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)).const_mul _)
            (ae_of_all _ fun _ ↦ by positivity)
      _ = (2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * ∫ t : ℝ, ‖(H_lp : ℝ → ℂ) t‖ ^ 2) := by
          rw [integral_const_mul, integral_norm_sq_fourierPlancherel1D]
      _ ≤ (2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * (4 * (1 + T') ^ 2 * N ^ 2)) := by gcongr
      _ = _ := by ring
  have h_int_hi : (∫ τ in S_loᶜ, W_hi τ) ≤ 2 * (1 + K₀) ^ 2 * (1 + T') ^ 2 * N ^ 2 := by
    calc ∫ τ in S_loᶜ, W_hi τ
        ≤ ∫ τ in S_loᶜ, 2 * ((1 + τ ^ 2) ^ ((2 * s - 1) / 4) *
            ‖(fourierPlancherel1D (hh_e_lp.toLp h_e) : ℝ → ℂ) τ‖ ^ 2) := by
          refine setIntegral_mono_ae_restrict hW_hi hdom_hi ?_
          have hae_res : ∀ᵐ τ ∂(volume.restrict S_loᶜ),
              ‖(fourierPlancherel1D (hh_e_lp.toLp h_e) : ℝ → ℂ) τ‖ ^ 2 =
                τ ^ 2 * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 :=
            ae_restrict_of_ae hae_he_four
          filter_upwards [hae_res, ae_restrict_mem hS_lo.compl] with τ hτ_eq hτ_gt
          have hgt1 : 1 < |τ| := by simpa [S_lo] using hτ_gt
          have hsq_ge : 1 ≤ τ ^ 2 := by nlinarith [abs_nonneg τ, sq_abs τ]
          have hexp : (2 * s + 3) / 4 = (2 * s - 1) / 4 + 1 := by ring
          calc W_hi τ
              = (1 + τ ^ 2) ^ ((2 * s - 1) / 4) * (1 + τ ^ 2) ^ (1 : ℝ) *
                  ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 := by
                simp only [W_hi, hexp, Real.rpow_add (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
            _ ≤ (1 + τ ^ 2) ^ ((2 * s - 1) / 4) * (2 * τ ^ 2) *
                  ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2 := by
                rw [Real.rpow_one]; gcongr; linarith
            _ = 2 * ((1 + τ ^ 2) ^ ((2 * s - 1) / 4) *
                  (τ ^ 2 * ‖(fourierPlancherel1D H_lp : ℝ → ℂ) τ‖ ^ 2)) := by ring
            _ = _ := by rw [← hτ_eq]
      _ ≤ ∫ τ : ℝ, 2 * ((1 + τ ^ 2) ^ ((2 * s - 1) / 4) *
            ‖(fourierPlancherel1D (hh_e_lp.toLp h_e) : ℝ → ℂ) τ‖ ^ 2) :=
          setIntegral_le_integral (hhe_int.const_mul 2) (ae_of_all _ fun _ ↦ by positivity)
      _ = 2 * sobolevH1DNorm ((2 * s - 1) / 4) (hh_e_lp.toLp h_e) ^ 2 := by
          rw [integral_const_mul, sobolevH1DNorm_def,
            Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
      _ ≤ 2 * ((1 + K₀) * (1 + T') * N) ^ 2 := by gcongr; exact sobolevH1DNorm_nonneg _ _
      _ = _ := by ring
  let C : ℝ :=
    Real.sqrt ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2) + 1
  refine ⟨H, hH_lp, hH_int, hH_supp, hderiv_ae, hH_mem_sob, ?_⟩
  rw [sobolevH1DNorm_def]
  have hsum : (∫ τ : ℝ, W_hi τ) ≤ (C * (1 + T') * N) ^ 2 := by
    rw [← integral_add_compl hS_lo hW_int]
    have hC_ge : ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2) ≤ C ^ 2 := by
      dsimp only [C]
      have hsq := Real.sq_sqrt (by positivity :
        (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2)
      nlinarith [Real.sqrt_nonneg
        ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2)]
    calc (∫ τ in S_lo, W_hi τ) + ∫ τ in S_loᶜ, W_hi τ
        ≤ ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2) *
            ((1 + T') * N) ^ 2 := by linarith [h_int_lo, h_int_hi]
      _ ≤ C ^ 2 * ((1 + T') * N) ^ 2 := by gcongr
      _ = (C * (1 + T') * N) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hN))

/-- Compactly supported zero-mean extension and primitive with `O(1 + T')` Sobolev growth:
for every `s ≥ 1/2`, there exists `C > 0` such that for every `T' > 0` and every
`h ∈ H^{(2s-1)/4}(ℝ)` vanishing a.e. outside `[0, T']`, there exist `h_e, H ∈ L¹(ℝ; ℂ) ∩ L²(ℝ; ℂ)`
supported in `[0, T' + 1]` such that `h_e = h` a.e. on `[0, T']`, `∫_0^{T'+1} h_e = 0`,
`‖fourierIntegral1D h_e τ‖ = |τ| * ‖fourierPlancherel1D H τ‖` a.e., and
`‖H‖_{H^{(2s+3)/4}(ℝ)} ≤ C * (1 + T') * ‖h‖_{H^{(2s-1)/4}(ℝ)}`. -/
theorem exists_zeroMeanExtension_primitive_sobolev_bound {s : ℝ} (hs : 1 / 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T' : ℝ}, 0 < T' → ∀ {h : Lp ℂ 2 (volume : Measure ℝ)},
      MemSobolevH1D ((2 * s - 1) / 4) h →
      (∀ᵐ t ∂(volume : Measure ℝ), t ∉ Icc (0 : ℝ) T' → h t = 0) →
      ∃ (h_e H : ℝ → ℂ) (hH_lp : MemLp H 2 volume),
        Integrable h_e volume ∧
        Integrable H volume ∧
        (∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → h_e t = 0) ∧
        (∀ t : ℝ, t ∉ Icc (0 : ℝ) (T' + 1) → H t = 0) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (0 : ℝ) T' → h_e t = h t) ∧
        (∫ t in (0 : ℝ)..(T' + 1), h_e t) = 0 ∧
        (∀ᵐ τ ∂(volume : Measure ℝ),
          ‖fourierIntegral1D h_e τ‖ = |τ| * ‖(fourierPlancherel1D (hH_lp.toLp H) : ℝ → ℂ) τ‖) ∧
        MemSobolevH1D ((2 * s + 3) / 4) (hH_lp.toLp H) ∧
        sobolevH1DNorm ((2 * s + 3) / 4) (hH_lp.toLp H) ≤
          C * (1 + T') * sobolevH1DNorm ((2 * s - 1) / 4) h := by
  let K₀ := sobolevH1DNorm ((2 * s - 1) / 4) (unitBump1D_props.2.2.2.2.1.toLp unitBump1D)
  refine ⟨Real.sqrt ((2 : ℝ) ^ ((2 * s + 3) / 4) * (2 * Real.pi * 4) + 2 * (1 + K₀) ^ 2) + 1,
    by positivity, ?_⟩
  intro T' hT' h hh_sob hh_supp
  obtain ⟨h_e, hh_e_lp, hh_e_int, hh_e_supp, hh_e_agree, hh_e_mean, hh_e_L1, hh_e_sob, hh_e_norm⟩ :=
    exists_zeroMeanExtension_aux (by linarith) hT' hh_sob hh_supp
  obtain ⟨H, hH_lp, hH_int, hH_supp, hderiv_ae, hH_mem_sob, hH_norm⟩ :=
    primitive_sobolev_bound_of_zeroMean hs (sobolevH1DNorm_nonneg _ _) hT'
      (sobolevH1DNorm_nonneg _ _) hh_e_int hh_e_lp hh_e_supp hh_e_mean hh_e_L1 hh_e_sob hh_e_norm
  exact ⟨h_e, H, hH_lp, hh_e_int, hH_int, hh_e_supp, hH_supp, hh_e_agree, hh_e_mean,
    hderiv_ae, hH_mem_sob, hH_norm⟩

end ZeroMeanExtension

end MeasureTheory
