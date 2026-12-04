/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.KernelEstimate

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Spectral Multiplier Calculus on `(0, ∞)` and Schur `L²` Bounds

This file constructs the canonical Borel functional calculus `spectralMultiplierOnPos E m`
(`m(A) = ∫_{(0, ∞)} m(λ) dE_A(λ)`) on any complex Hilbert space `H` for Borel functions `m : ℝ → ℂ`
that are `E`-essentially bounded on `(0, ∞)`, and proves that under `(D)`, `(UG)`, `(P_q)`, and
`(S_q)` with `β > d / 2` (for any `d > 0`), `m` is automatically `E`-essentially bounded on
`(0, ∞)` and satisfies the linear `L² → L²` bound
`‖spectralMultiplierOnPos E m‖ ≤ C · (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal`.

## Main definitions and results

* `MeasureTheory.spectralEssSupOnPos`: essential supremum of `‖m‖ₑ` on `(0, ∞)` across `E.diag ξ`.
* `MeasureTheory.spectralMultiplierOnPos`: canonical Borel spectral multiplier `m(A)` on `H`.
* `MeasureTheory.exists_norm_integral_le_besselPotentialNorm`: Schur's test `L² → L²` bound for
  single-scale bounded Borel multipliers supported in `[R / 2, 2 R]`.
* `MeasureTheory.exists_mollified_approx_supported_Icc`: smooth compactly supported mollification
  contracting `besselPotentialNorm q β`.
* `MeasureTheory.exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le`: automatic
  `E`-essential boundedness on `(0, ∞)` and linear `L² → L²` norm bound under `(S_q)` (`β > d / 2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate FourierTransform ContDiff
open scoped Convolution SchwartzMap
open MeasureTheory Metric Set Filter Topology Real TemperedDistribution TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Borel Spectral Multiplier `m(A) = ∫_{(0, ∞)} m(λ) dE(λ)` -/

section SpectralCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Essential supremum of `λ ↦ 1_{(0, ∞)}(λ) ‖m λ‖ₑ` across all diagonal measures `E.diag ξ`. -/
def spectralEssSupOnPos (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ ξ : H, essSup (fun lam : ℝ ↦ if 0 < lam then ‖m lam‖ₑ else 0) (E.diag ξ)

/-- Definitional unfolding of `MeasureTheory.spectralEssSupOnPos`. -/
theorem spectralEssSupOnPos_def (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) :
    spectralEssSupOnPos E m =
      ⨆ ξ : H, essSup (fun lam : ℝ ↦ if 0 < lam then ‖m lam‖ₑ else 0) (E.diag ξ) := rfl

@[simp]
theorem spectralEssSupOnPos_zero (E : ProjValMeasure ℝ H) :
    spectralEssSupOnPos E 0 = 0 := by
  simp only [spectralEssSupOnPos, Pi.zero_apply, eNorm_zero, ite_self]
  refine le_antisymm (iSup_le fun ξ ↦ ?_) bot_le
  exact essSup_le_of_ae_le _ (.of_forall fun _ ↦ le_rfl)

@[simp]
theorem spectralEssSupOnPos_conj (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) :
    spectralEssSupOnPos E (fun lam ↦ conj (m lam)) = spectralEssSupOnPos E m := by
  simp only [spectralEssSupOnPos, RCLike.eNorm_conj]

theorem spectralEssSupOnPos_const_mul (E : ProjValMeasure ℝ H) (c : ℂ) (m : ℝ → ℂ) :
    spectralEssSupOnPos E (fun lam ↦ c * m lam) ≤ ‖c‖ₑ * spectralEssSupOnPos E m := by
  rw [spectralEssSupOnPos, spectralEssSupOnPos]
  refine iSup_le fun ξ ↦ ?_
  have hle : ∀ lam : ℝ, (if 0 < lam then ‖c * m lam‖ₑ else 0) ≤
      ‖c‖ₑ * (if 0 < lam then ‖m lam‖ₑ else 0) := fun lam ↦ by
    split_ifs <;> simp [eNorm_mul]
  refine (essSup_mono_ae (.of_forall hle)).trans ?_
  by_cases hc : c = 0
  · simp only [hc, eNorm_zero, zero_mul]
    exact essSup_le_of_ae_le _ (.of_forall fun _ ↦ le_rfl)
  · exact (ENNReal.essSup_const_mul (a := ‖c‖ₑ)).le.trans
      (mul_le_mul_right (le_iSup (fun η : H ↦
        essSup (fun lam : ℝ ↦ if 0 < lam then ‖m lam‖ₑ else 0) (E.diag η)) ξ) ‖c‖ₑ)

theorem spectralEssSupOnPos_le_iff {E : ProjValMeasure ℝ H} {m : ℝ → ℂ} {B : ℝ≥0∞} :
    spectralEssSupOnPos E m ≤ B ↔
      ∀ᶠ lam in E.ae, 0 < lam → ‖m lam‖ₑ ≤ B := by
  rw [spectralEssSupOnPos, iSup_le_iff, E.eventually_ae_iff]
  refine forall_congr' fun ξ ↦ ?_
  rw [essSup_eq_sInf]
  constructor
  · intro hle
    by_cases htop : B = ⊤
    · subst htop; exact .of_forall fun _ _ ↦ le_top
    have hall : ∀ n : ℕ, ∀ᵐ lam ∂(E.diag ξ),
        (if 0 < lam then ‖m lam‖ₑ else 0) ≤ B + (1 / ((n : ℝ≥0∞) + 1)) := fun n ↦ by
      have hlt : sInf {a : ℝ≥0∞ | (E.diag ξ) {x | a < if 0 < x then ‖m x‖ₑ else 0} = 0} <
          B + (1 / ((n : ℝ≥0∞) + 1)) :=
        hle.trans_lt (ENNReal.lt_add_right htop
          (ENNReal.div_pos one_ne_zero (by simp)).ne')
      obtain ⟨a, ha_null, ha_lt⟩ := sInf_lt_iff.mp hlt
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) ha_null
      simp only [mem_ofPred_eq, not_le] at hx ⊢
      exact ha_lt.trans hx
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with lam hlam hpos
    simp only [hpos, ↓reduceIte] at hlam
    refine ge_of_tendsto (x := atTop) ?_ (Eventually.of_forall hlam)
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hcomp := (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ENNReal.ofReal_zero] at hcomp
        exact hcomp
      refine hreal.congr fun n ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    simpa [add_zero] using tendsto_const_nhds.add h0
  · intro hae
    refine sInf_le ?_
    change (E.diag ξ) {x | B < if 0 < x then ‖m x‖ₑ else 0} = 0
    have hsub : {x | B < if 0 < x then ‖m x‖ₑ else 0} ⊆ {x | ¬(0 < x → ‖m x‖ₑ ≤ B)} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      intro h
      split_ifs at hx with hpos
      · exact not_lt_of_ge (h hpos) hx
      · exact not_lt_of_ge bot_le hx
    exact measure_mono_null hsub (ae_iff.mp hae)

/-- Truncated bounded Borel symbol on `(0, ∞)` at height `B = (spectralEssSupOnPos E m).toReal`. -/
def spectralPosSymbol (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) : BoundedBorelFunction ℝ :=
  by
    classical
    exact if hm : Measurable m ∧ spectralEssSupOnPos E m < ⊤ then
      BoundedBorelFunction.ofFunction
        (fun lam : ℝ ↦ if 0 < lam ∧ ‖m lam‖ ≤ (spectralEssSupOnPos E m).toReal then m lam else 0)
        (Measurable.ite (measurableSet_Ioi.inter (measurableSet_le hm.1.norm measurable_const))
          hm.1 measurable_const)
        ⟨(spectralEssSupOnPos E m).toReal, ENNReal.toReal_nonneg, fun lam ↦ by
          split_ifs with h
          · exact h.2
          · simp⟩
    else 0

theorem spectralPosSymbol_eq_ofFunction (E : ProjValMeasure ℝ H) {m : ℝ → ℂ}
    (hm : Measurable m) (hfin : spectralEssSupOnPos E m < ⊤) (lam : ℝ) :
    (spectralPosSymbol E m : ℝ → ℂ) lam =
      if 0 < lam ∧ ‖m lam‖ ≤ (spectralEssSupOnPos E m).toReal then m lam else 0 := by
  classical
  have hsym : spectralPosSymbol E m =
      BoundedBorelFunction.ofFunction
        (fun lam : ℝ ↦ if 0 < lam ∧ ‖m lam‖ ≤ (spectralEssSupOnPos E m).toReal then m lam else 0)
        (Measurable.ite (measurableSet_Ioi.inter (measurableSet_le hm.norm measurable_const))
          hm measurable_const)
        ⟨(spectralEssSupOnPos E m).toReal, ENNReal.toReal_nonneg, fun lam ↦ by
          split_ifs with h
          · exact h.2
          · simp⟩ := by
    rw [spectralPosSymbol]
    split_ifs with hcond
    · rfl
    · exact (hcond ⟨hm, hfin⟩).elim
  rw [hsym, BoundedBorelFunction.ofFunction_apply]

theorem spectralPosSymbol_eq_zero (E : ProjValMeasure ℝ H) {m : ℝ → ℂ}
    (hm : ¬(Measurable m ∧ spectralEssSupOnPos E m < ⊤)) :
    spectralPosSymbol E m = 0 := by
  classical
  simp only [spectralPosSymbol, hm, ↓reduceDIte]

/-- Canonical Borel spectral multiplier `m(A) = ∫_{(0, ∞)} m(λ) dE(λ)` for Borel `m : ℝ → ℂ`
that is `E`-essentially bounded on `(0, ∞)` (and `0` otherwise). -/
def spectralMultiplierOnPos (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) : H →L[ℂ] H :=
  E.integral (spectralPosSymbol E m)

/-- Definitional unfolding of `MeasureTheory.spectralMultiplierOnPos`. -/
theorem spectralMultiplierOnPos_def (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) :
    spectralMultiplierOnPos E m = E.integral (spectralPosSymbol E m) := rfl

theorem spectralPosSymbol_ae_eq (E : ProjValMeasure ℝ H) {m : ℝ → ℂ}
    (hm : Measurable m) (hfin : spectralEssSupOnPos E m < ⊤) :
    ∀ᶠ lam in E.ae, (spectralPosSymbol E m : ℝ → ℂ) lam = if 0 < lam then m lam else 0 := by
  have hle := spectralEssSupOnPos_le_iff.mp (le_refl (spectralEssSupOnPos E m))
  filter_upwards [hle] with lam hlam
  rw [spectralPosSymbol_eq_ofFunction E hm hfin]
  by_cases hpos : 0 < lam
  · have hnorm : ‖m lam‖ ≤ (spectralEssSupOnPos E m).toReal := by
      have h1 := hlam hpos
      rw [← ofReal_norm] at h1
      have h2 := ENNReal.toReal_mono hfin.ne h1
      rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    simp [hpos, hnorm]
  · simp [hpos]

@[simp]
theorem spectralMultiplierOnPos_zero (E : ProjValMeasure ℝ H) :
    spectralMultiplierOnPos E 0 = 0 := by
  rw [spectralMultiplierOnPos_def]
  refine E.integral_eq_zero_iff _ |>.mpr ?_
  have h0 : Measurable (0 : ℝ → ℂ) ∧ spectralEssSupOnPos E 0 < ⊤ :=
    ⟨measurable_const, by simp⟩
  filter_upwards [spectralPosSymbol_ae_eq E h0.1 h0.2] with lam hlam
  simp [hlam]

/-- Operator norm bound `‖m(A)‖ ≤ (spectralEssSupOnPos E m).toReal`. -/
theorem norm_spectralMultiplierOnPos_le (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) :
    ‖spectralMultiplierOnPos E m‖ ≤ (spectralEssSupOnPos E m).toReal := by
  rw [spectralMultiplierOnPos_def]
  by_cases hm : Measurable m ∧ spectralEssSupOnPos E m < ⊤
  · refine E.norm_integral_le ENNReal.toReal_nonneg fun lam ↦ ?_
    rw [spectralPosSymbol_eq_ofFunction E hm.1 hm.2]
    split_ifs with h
    · exact h.2
    · simp
  · rw [spectralPosSymbol_eq_zero E hm, map_zero, norm_zero]
    exact ENNReal.toReal_nonneg

/-- Agreement with `E.integral g` for any bounded Borel `g` agreeing `E`-a.e. with
`1_{(0, ∞)} m`. -/
theorem spectralMultiplierOnPos_eq_integral (E : ProjValMeasure ℝ H) {m : ℝ → ℂ}
    (hm : Measurable m) (g : BoundedBorelFunction ℝ)
    (hg : ∀ᶠ lam in E.ae, g lam = if 0 < lam then m lam else 0) :
    spectralMultiplierOnPos E m = E.integral g := by
  have hfin : spectralEssSupOnPos E m < ⊤ := by
    refine lt_of_le_of_lt (spectralEssSupOnPos_le_iff.mpr ?_) (ENNReal.ofReal_lt_top (r := ‖g‖))
    filter_upwards [hg] with lam hlam hpos
    rw [← ofReal_norm]
    have heq : m lam = g lam := by simpa [hpos] using hlam.symm
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm lam)
  rw [spectralMultiplierOnPos_def]
  refine E.integral_congr_ae ?_
  filter_upwards [spectralPosSymbol_ae_eq E hm hfin, hg] with lam h1 h2
  exact h1.trans h2.symm

/-- If `m` vanishes on `(-∞, 0]`, `spectralMultiplierOnPos E m` agrees with `E.integral m`. -/
theorem spectralMultiplierOnPos_coe_of_nonpos_zero (E : ProjValMeasure ℝ H)
    (m : BoundedBorelFunction ℝ) (hm0 : ∀ lam : ℝ, lam ≤ 0 → m lam = 0) :
    spectralMultiplierOnPos E m = E.integral m := by
  refine spectralMultiplierOnPos_eq_integral E m.measurable m (.of_forall fun lam ↦ ?_)
  split_ifs with hpos
  · rfl
  · exact hm0 lam (not_lt.mp hpos)

/-- Adjoint identity `(m(A))* = (conj ∘ m)(A)`. -/
theorem spectralMultiplierOnPos_adjoint (E : ProjValMeasure ℝ H) (m : ℝ → ℂ) :
    (spectralMultiplierOnPos E m).adjoint =
      spectralMultiplierOnPos E (fun lam ↦ conj (m lam)) := by
  have hiff : (Measurable m ∧ spectralEssSupOnPos E m < ⊤) ↔
      (Measurable (fun lam ↦ conj (m lam)) ∧
        spectralEssSupOnPos E (fun lam ↦ conj (m lam)) < ⊤) := by
    rw [spectralEssSupOnPos_conj]
    refine and_congr_left' ⟨fun hm ↦ continuous_star.measurable.comp hm, fun hcm ↦ ?_⟩
    have hinv : m = fun lam ↦ conj (conj (m lam)) :=
      funext fun lam ↦ (star_star (m lam)).symm
    rw [hinv]
    exact continuous_star.measurable.comp hcm
  by_cases hm : Measurable m ∧ spectralEssSupOnPos E m < ⊤
  · have hcm := hiff.mp hm
    rw [spectralMultiplierOnPos_def, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    symm
    refine spectralMultiplierOnPos_eq_integral E hcm.1 (star (spectralPosSymbol E m)) ?_
    filter_upwards [spectralPosSymbol_ae_eq E hm.1 hm.2] with lam hlam
    change conj ((spectralPosSymbol E m : ℝ → ℂ) lam) = _
    rw [hlam]
    split_ifs <;> simp
  · have hcm : ¬(Measurable (fun lam ↦ conj (m lam)) ∧
        spectralEssSupOnPos E (fun lam ↦ conj (m lam)) < ⊤) := mt hiff.mpr hm
    rw [spectralMultiplierOnPos_def, spectralMultiplierOnPos_def,
      spectralPosSymbol_eq_zero E hm, spectralPosSymbol_eq_zero E hcm, map_zero, map_zero]

/-- Scalar homogeneity `(c • m)(A) = c • m(A)` for measurable `E`-essentially bounded `m`. -/
theorem spectralMultiplierOnPos_smul (E : ProjValMeasure ℝ H) (c : ℂ) {m : ℝ → ℂ}
    (hm : Measurable m) (hfin : spectralEssSupOnPos E m < ⊤) :
    spectralMultiplierOnPos E (fun lam ↦ c * m lam) = c • spectralMultiplierOnPos E m := by
  rw [spectralMultiplierOnPos_def E m, ← map_smul]
  refine spectralMultiplierOnPos_eq_integral E (hm.const_mul c) (c • spectralPosSymbol E m) ?_
  filter_upwards [spectralPosSymbol_ae_eq E hm hfin] with lam hlam
  simp only [BoundedBorelFunction.smul_apply, hlam]
  split_ifs <;> simp

end SpectralCalculus

/-! ### 2. Schur's Test and Automatic `L² → L²` Boundedness under `(S_q)` -/

section SchurAndGlobalL2

/-- Kernel representation of `E.integral m` on `L²(μ)` at `t = 0`: for `m` supported in
`[R / 2, 2 R]`, `M_0` is Hermitian-conjugate symmetric and
`(E.integral m f)(x) = ∫ M_0(x, y) f(y) ∂μ`. -/
theorem inner_integral_eq_heatMultiplierKernel_zero
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {R : ℝ} (hR : 0 < R) (m : BoundedBorelFunction ℝ)
    (hm : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) :
    (∀ x y : Y, heatMultiplierKernel E P R m 0 x y =
      conj (heatMultiplierKernel E P R (star m) 0 y x)) ∧
    ∀ f : Lp ℂ 2 μ, (E.integral m f : Y → ℂ) =ᵐ[μ]
      fun x ↦ ∫ y, heatMultiplierKernel E P R m 0 x y * (f : Y → ℂ) y ∂μ := by
  have hsR : 0 < 1 / (2 * R) := by positivity
  have hsR_re : (0 : ℝ) ≤ ((1 / (2 * R) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hconj : ∀ x y : Y, heatMultiplierKernel E P R m 0 x y =
      conj (heatMultiplierKernel E P R (star m) 0 y x) := fun x y ↦ by
    simp only [heatMultiplierKernel_def]
    have hsym : semigroupSymbol 0 * multiplierDampSymbol R 1 (star m) =
        star (semigroupSymbol 0 * multiplierDampSymbol R 1 m) := by
      ext lam
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.star_apply,
        multiplierDampSymbol_apply,
        semigroupSymbol_apply_of_re_nonneg (by simp : (0 : ℝ) ≤ (0 : ℂ).re)]
      split_ifs
      · simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul, map_mul,
          Complex.conj_ofReal, RCLike.star_def]
      · simp
      · simp
      · simp
    have hop : (semigroupOp E 0).comp (E.integral (multiplierDampSymbol R 1 (star m))) =
        ((semigroupOp E 0).comp (E.integral (multiplierDampSymbol R 1 m))).adjoint := by
      rw [← ContinuousLinearMap.star_eq_adjoint, semigroupOp_def]
      change E.integral (semigroupSymbol 0) * E.integral (multiplierDampSymbol R 1 (star m)) =
        star (E.integral (semigroupSymbol 0) * E.integral (multiplierDampSymbol R 1 m))
      rw [← map_mul, ← map_mul, hsym, map_star]
    change _ = conj ⟪kernelSliceLp μ P (1 / (2 * R)) y,
      ((semigroupOp E 0).comp (E.integral (multiplierDampSymbol R 1 (star m))))
        (kernelSliceLp μ P (1 / (2 * R)) x)⟫_ℂ
    rw [hop, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rfl
  refine ⟨hconj, fun f ↦ ?_⟩
  have hsym_m : semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) *
      (semigroupSymbol 0 * multiplierDampSymbol R 1 m) *
      semigroupSymbol ((1 / (2 * R) : ℝ) : ℂ) = m := by
    ext lam
    simp only [BoundedBorelFunction.mul_apply, multiplierDampSymbol_apply,
      semigroupSymbol_apply_of_re_nonneg hsR_re,
      semigroupSymbol_apply_of_re_nonneg (by simp : (0 : ℝ) ≤ (0 : ℂ).re)]
    by_cases hmem : lam ∈ Icc (R / 2) (2 * R)
    · have hlam : 0 ≤ lam := by linarith [hR, hmem.1]
      simp only [hR, hmem, hlam, and_self, ↓reduceIte, neg_zero, zero_mul, Complex.exp_zero,
        one_mul]
      have heq : Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
          (((Real.exp (lam / R) : ℝ) : ℂ) * m lam) *
          Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) =
          (Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ)) *
            Complex.exp (((lam / R : ℝ) : ℂ)) *
            Complex.exp (-((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ))) * m lam := by
        rw [Complex.ofReal_exp]; ring
      rw [heq, ← Complex.exp_add, ← Complex.exp_add]
      have hzero_exp : -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) + ((lam / R : ℝ) : ℂ) +
          -((1 / (2 * R) : ℝ) : ℂ) * (lam : ℂ) = 0 := by
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        push_cast; field_simp [hRne]; ring
      rw [hzero_exp, Complex.exp_zero, one_mul]
    · simp [hmem, hm lam hmem]
  let T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (semigroupOp E 0).comp (E.integral (multiplierDampSymbol R 1 m))
  have hop_eq : E.integral m f =
      semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) (T₀ (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f)) := by
    have h1 := congrArg (fun g ↦ E.integral g f) hsym_m.symm
    simpa only [map_mul, mul_apply_eq_comp, semigroupOp_def, T₀,
      ContinuousLinearMap.comp_apply] using h1
  rw [hop_eq]
  filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR
    (T₀ (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f))] with x hx
  rw [hx]
  have hlhs : (∫ y, (P (1 / (2 * R)) x y : ℂ) *
        (T₀ (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f) : Y → ℂ) y ∂μ) =
      ⟪T₀.adjoint (kernelSliceLp μ P (1 / (2 * R)) x),
        semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left,
      inner_kernelSliceLp hD hUG hsR x (hK.measurable_left hsR x)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK.symm hsR x y])
  rw [hlhs]
  set vx : Lp ℂ 2 μ := T₀.adjoint (kernelSliceLp μ P (1 / (2 * R)) x)
  have hinner_P : ⟪vx, semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) f⟫_ℂ =
      ⟪semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx, f⟫_ℂ := by
    rw [inner_semigroupOp_left]
    rw [Complex.conj_ofReal]
  rw [hinner_P, L2.inner_def]
  have hPvx : ∀ᵐ y ∂μ, (semigroupOp E ((1 / (2 * R) : ℝ) : ℂ) vx : Y → ℂ) y =
      conj (heatMultiplierKernel E P R m 0 x y) := by
    filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG hsR vx] with y hy
    rw [hy]
    have h1 : (∫ w, (P (1 / (2 * R)) y w : ℂ) * (vx : Y → ℂ) w ∂μ) =
        ⟪kernelSliceLp μ P (1 / (2 * R)) y, vx⟫_ℂ := by
      rw [inner_kernelSliceLp hD hUG hsR y (hK.measurable_left hsR y)]
      exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm hsR y w])
    rw [h1]
    dsimp [vx]
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    rfl
  refine integral_congr_ae (hPvx.mono fun y hy ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, hy, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- **Single-scale `L² → L²` Schur bound**: under `(D)`, `(UG)`, `IsSemigroupKernel`,
`HasChapmanKolmogorov`, and `(P_q)`, for any `β > d / 2`, there exists `C_S > 0` such that for all
`R > 0` and bounded Borel `m` supported in `[R / 2, 2 R]`,
`‖E.integral m‖ ≤ C_S * (besselPotentialNorm q β (fun u ↦ m (R * u))).toReal` (whenever finite). -/
theorem exists_norm_integral_le_besselPotentialNorm
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_S > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) < ⊤ →
        ‖E.integral m‖ ≤ C_S * (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))).toReal := by
  set δ : ℝ := (β - d / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδβ : δ < β - d / 2 := by dsimp [δ]; linarith
  obtain ⟨C_1, hC1, hker⟩ := exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le
    hD hUG hK hCK hP hδ hδβ
  refine ⟨C_1, hC1, fun {R} hR m hm hfin ↦ ?_⟩
  set B : ℝ≥0∞ := besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC1.le ENNReal.toReal_nonneg) fun f ↦ ?_
  by_cases hne : Nonempty Y
  swap
  · have : IsEmpty Y := not_nonempty_iff.mp hne
    have hf0 : E.integral m f = 0 := Lp.ext (.of_forall fun y ↦ (IsEmpty.false y).elim)
    rw [hf0, norm_zero]; positivity
  obtain ⟨y₀⟩ := hne
  by_cases htop : μ (ball y₀ (1 / Real.sqrt R)) = ⊤
  · obtain ⟨_, hrep⟩ := inner_integral_eq_heatMultiplierKernel_zero hD hUG hK hR m hm
    have h0 : E.integral m f = 0 := by
      refine Lp.ext ?_
      filter_upwards [hrep f, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply]
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hy_top : μ (ball y (1 / Real.sqrt R)) = ⊤ :=
        (hD.measure_ball_eq_top_iff y₀ y (by positivity) (by positivity)).mp htop
      rw [heatMultiplierKernel_eq_scaledHeatKernel,
        scaledHeatKernel_eq_zero_of_measure_ball_eq_top hD hUG hK hR _ 0 x y hy_top, zero_mul]
    rw [h0, norm_zero]; positivity
  have : SigmaFinite μ := hD.sigmaFinite_of_ball_ne_top y₀ (by positivity) htop
  obtain ⟨hconj, hrep⟩ := inner_integral_eq_heatMultiplierKernel_zero hD hUG hK hR m hm
  set k : Y → Y → ℝ≥0∞ := fun x y ↦ ‖heatMultiplierKernel E P R m 0 x y‖ₑ
  have hk_meas : Measurable (Function.uncurry k) :=
    (measurable_uncurry_scaledHeatKernel hD hUG hK hR (multiplierDampSymbol R 1 m) 0).eNorm
  have hcol : ∀ y : Y, ∫⁻ x, k x y ∂μ ≤ ENNReal.ofReal C_1 * B := fun y ↦ by
    have h0 := hker hR m hm y (le_refl (0 : ℝ))
    simp only [ball_zero, compl_empty, Measure.restrict_univ, zero_mul, add_zero,
      Real.one_rpow, mul_one] at h0
    exact (lintegral_mono fun x ↦
      enorm_scaledHeatKernel_zero_le_iSup E P R (multiplierDampSymbol R 1 m) x y).trans h0
  have hrow : ∀ x : Y, ∫⁻ y, k x y ∂μ ≤ ENNReal.ofReal C_1 * B := fun x ↦ by
    have hm_star : ∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) →
        (star m : BoundedBorelFunction ℝ) lam = 0 :=
      fun lam hlam ↦ by change conj (m lam) = 0; simp [hm lam hlam]
    have h0 := hker hR (star m) hm_star x (le_refl (0 : ℝ))
    simp only [ball_zero, compl_empty, Measure.restrict_univ, zero_mul, add_zero,
      Real.one_rpow, mul_one] at h0
    have hb_star :
        besselPotentialNorm q β (fun u : ℝ ↦ (star m : BoundedBorelFunction ℝ) (R * u)) = B :=
      besselPotentialNorm_conj q β (fun u : ℝ ↦ m (R * u))
    rw [hb_star] at h0
    refine (lintegral_congr fun y ↦ ?_).trans_le
      ((lintegral_mono fun y ↦ enorm_scaledHeatKernel_zero_le_iSup E P R
        (multiplierDampSymbol R 1 (star m)) y x).trans h0)
    dsimp [k]
    rw [hconj x y, RCLike.eNorm_conj, heatMultiplierKernel_eq_scaledHeatKernel]
  have hpt : ∀ᵐ x ∂μ, ‖(E.integral m f : Y → ℂ) x‖ₑ ≤ ∫⁻ y, k x y * ‖(f : Y → ℂ) y‖ₑ ∂μ := by
    filter_upwards [hrep f] with x hx
    rw [hx]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (le_of_eq (lintegral_congr fun y ↦ eNorm_mul _ _))
  have hschur := TauCeti.lintegral_rpow_lintegral_mul_le (μ := μ) (ν := μ)
    hk_meas.aemeasurable (Lp.aestronglyMeasurable f).eNorm (p := 2) one_le_two
    (.of_forall hrow) (.of_forall hcol)
  have hl2 : ∫⁻ x, ‖(E.integral m f : Y → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ ≤
      (ENNReal.ofReal C_1 * B) ^ (2 : ℝ) * ∫⁻ y, ‖(f : Y → ℂ) y‖ₑ ^ (2 : ℝ) ∂μ := by
    refine (lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.rpow_le_rpow hx zero_le_two)).trans ?_
    refine hschur.trans_eq ?_
    norm_num [ENNReal.rpow_two, sq, mul_assoc]
  have hnorm_e : eLpNorm (E.integral m f) 2 μ ≤ (ENNReal.ofReal C_1 * B) * eLpNorm f 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat]
    calc (∫⁻ x, ‖(E.integral m f : Y → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ ((ENNReal.ofReal C_1 * B) ^ (2 : ℝ) *
            ∫⁻ y, ‖(f : Y → ℂ) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hl2 (by positivity)
      _ = (ENNReal.ofReal C_1 * B) * (∫⁻ y, ‖(f : Y → ℂ) y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  rw [Lp.norm_def, Lp.norm_def]
  have hne_top : (ENNReal.ofReal C_1 * B) * eLpNorm f 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) (Lp.eLpNorm_ne_top f)
  have htr := ENNReal.toReal_mono hne_top hnorm_e
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC1.le] at htr

/-- Smooth mollification on `[11 / 20, 39 / 20]` inside `[1 / 2, 2]` with exact contraction
`besselPotentialNorm q β (f_k) ≤ besselPotentialNorm q β f` and a.e. convergence `f_k → f`. -/
theorem exists_mollified_approx_supported_Icc {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) {f : ℝ → ℂ}
    (hf_supp : ∀ x : ℝ, x ∉ Icc (11 / 20 : ℝ) (39 / 20) → f x = 0)
    (hfin : besselPotentialNorm q β f < ⊤) :
    ∃ u : ℕ → BoundedBorelFunction ℝ,
      (∀ k x, x ∉ Icc (1 / 2 : ℝ) 2 → u k x = 0) ∧
      (∀ k, besselPotentialNorm q β (u k : ℝ → ℂ) ≤ besselPotentialNorm q β f) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k ↦ (u k : ℝ → ℂ) x) atTop (𝓝 (f x))) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨_, U, g, hloc, hU, hg⟩ := besselPotentialNorm_lt_top_iff.mp hfin
  have hf_int : Integrable f volume := by
    have hcomp := hloc.integrableOn_isCompact (isCompact_Icc (a := (11 / 20 : ℝ)) (b := 39 / 20))
    refine (integrable_indicator_iff measurableSet_Icc).mpr hcomp |>.congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (11 / 20 : ℝ) (39 / 20)
    · simp [hx]
    · simp [hx, hf_supp x hx]
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf_int
  let fL1 : Lp ℂ 1 volume := hf1.toLp f
  have hfU : Lp.toTemperedDistribution fL1 = U := by
    ext φ; rw [Lp.toTemperedDistribution_apply, (hU φ).2]
    exact integral_congr_ae (hf1.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  let b_k : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨(40 * ((k : ℝ) + 1))⁻¹, (20 * ((k : ℝ) + 1))⁻¹, by positivity,
      inv_strictAnti₀ (by positivity) (by linarith)⟩
  have hbk_lim : Tendsto (fun k : ℕ ↦ (b_k k).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (20 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_inv_atTop_zero.comp h1
  have hbk_rat : ∀ᶠ k : ℕ in atTop, (b_k k).rOut ≤ 2 * (b_k k).rIn :=
    Eventually.of_forall fun k ↦ by
      change (20 * ((k : ℝ) + 1))⁻¹ ≤ 2 * (40 * ((k : ℝ) + 1))⁻¹
      field_simp; norm_num
  let K_S : ℕ → 𝓢(ℝ, ℂ) := fun k ↦
    (((b_k k).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((b_k k).contDiff_normed (μ := volume)))
  have hKS_apply : ∀ k x, (K_S k : ℝ → ℂ) x = ((b_k k).normed volume x : ℂ) := fun _ _ ↦ rfl
  let σ : ℕ → 𝓢(ℝ, ℂ) := fun k ↦ 𝓕 (K_S k)
  let uk_fn : ℕ → ℝ → ℂ := fun k ↦
    ((b_k k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have huk_eq_S : ∀ k : ℕ, uk_fn k =
      ((K_S k : ℝ → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f) := fun k ↦ by
    ext x
    simp only [uk_fn, MeasureTheory.convolution_def, hKS_apply]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [Complex.real_smul]
  have huk_cont : ∀ k : ℕ, Continuous (uk_fn k) := fun k ↦
    (((b_k k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (n := (⊤ : ℕ∞)) _
      ((b_k k).contDiff_normed (μ := volume)) hloc).continuous
  have huk_supp : ∀ k x, x ∉ Icc (1 / 2 : ℝ) 2 → uk_fn k x = 0 := fun k x hx ↦ by
    simp only [uk_fn, MeasureTheory.convolution_def]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hyt : x - y ∈ Icc (11 / 20 : ℝ) (39 / 20)
    · have hy : (b_k k).rOut ≤ |y| := by
        have hr_le : (b_k k).rOut ≤ 1 / 20 := by
          change (20 * ((k : ℝ) + 1))⁻¹ ≤ 1 / 20
          rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        by_contra hlt; push Not at hlt
        rw [abs_lt] at hlt
        exact hx ⟨by linarith [hyt.1, hr_le], by linarith [hyt.2, hr_le]⟩
      have h0 : (b_k k).normed volume y = 0 := by
        by_contra hne
        have hm : y ∈ ball (0 : ℝ) (b_k k).rOut := by
          rw [← (b_k k).support_normed_eq (μ := volume)]; exact Function.mem_support.mpr hne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hm
        linarith
      simp [h0]
    · simp [hf_supp (x - y) hyt]
  have huk_cs : ∀ k : ℕ, HasCompactSupport (uk_fn k) := fun k ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx ↦ by_contra fun hnot ↦ hx (huk_supp k x hnot))
  have huk_bdd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖uk_fn k x‖ ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ := (huk_cont k).bounded_above_of_compact_support (huk_cs k)
    exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩
  let u : ℕ → BoundedBorelFunction ℝ := fun k ↦
    BoundedBorelFunction.ofFunction (uk_fn k) (huk_cont k).measurable (huk_bdd k)
  have hu_coe : ∀ k x, (u k : ℝ → ℂ) x = uk_fn k x := fun k x ↦
    BoundedBorelFunction.ofFunction_apply _ _ _ x
  refine ⟨u, fun k x hx ↦ by rw [hu_coe]; exact huk_supp k x hx, fun k ↦ ?_, ?_⟩
  · -- Norm contraction `besselPotentialNorm q β (u k) ≤ besselPotentialNorm q β f`.
    rw [besselPotentialNorm_eq_of_besselPotential_eq hloc hU hg]
    obtain ⟨gk, hgk, hgk_le⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (σ k) g
    have hK_inv : 𝓕⁻ (σ k : ℝ → ℂ) = (K_S k : ℝ → ℂ) := by
      rw [← SchwartzMap.fourierInv_coe]
      dsimp [σ]
      rw [FourierTransform.fourierInv_fourier_eq]
    have hK_L1 : ∫ x : ℝ, ‖𝓕⁻ (σ k : ℝ → ℂ) x‖ = 1 := by
      rw [hK_inv]
      have heq : (fun x : ℝ ↦ ‖(K_S k : ℝ → ℂ) x‖) = (b_k k).normed volume := funext fun x ↦ by
        rw [hKS_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ((b_k k).nonneg_normed x)]
      rw [heq]
      exact (b_k k).integral_normed
    have huk_int : Integrable (u k : ℝ → ℂ) volume := by
      have : (u k : ℝ → ℂ) = uk_fn k := funext (hu_coe k)
      rw [this]
      exact (huk_cont k).integrable_of_hasCompactSupport (huk_cs k)
    let Uk : TemperedDistribution ℝ ℂ := fourierMultiplierCLM ℂ (σ k : ℝ → ℂ) U
    have huk_pair : ∀ φ : 𝓢(ℝ, ℂ),
        Integrable (fun x : ℝ ↦ φ x • (u k : ℝ → ℂ) x) volume ∧
          Uk φ = ∫ x : ℝ, φ x • (u k : ℝ → ℂ) x := fun φ ↦ by
      let Bφ : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
      have hBφ : ∀ x : ℝ, ‖φ x‖ ≤ Bφ := SchwartzMap.norm_le_seminorm ℝ φ
      have hint_φ : Integrable (fun x : ℝ ↦ φ x • (u k : ℝ → ℂ) x) volume := by
        refine huk_int.norm.const_mul (max Bφ 0) |>.mono'
          (φ.continuous.smul (by rw [funext (hu_coe k)]; exact huk_cont k)).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          ((hBφ x).trans (le_max_left _ _)) (norm_nonneg _)
      refine ⟨hint_φ, ?_⟩
      dsimp [Uk]
      rw [← hfU, fourierMultiplierCLM_toTemperedDistribution_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1
      rw [hK_inv, hu_coe, huk_eq_S]
      simp only [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
        hf1.coeFn_toLp] with y hy
      simp [fL1, hy]
    have hbuk : besselPotential ℝ ℂ β Uk = Lp.toTemperedDistribution gk := by
      dsimp [Uk]
      rw [← hgk, ← hg]
      simp only [besselPotential]
      rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (σ k).hasTemperateGrowth (by fun_prop),
        fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (σ k).hasTemperateGrowth,
        mul_comm]
    rw [besselPotentialNorm_eq_of_besselPotential_eq huk_int.locallyIntegrable huk_pair hbuk]
    rw [hK_L1, one_mul] at hgk_le
    rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hgk_le
  · -- Almost-everywhere convergence `u k x → f x`.
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hbk_lim hbk_rat hloc] with x hx
    simpa only [hu_coe] using hx

/-- On a Hilbert space `H`, if `E.integral G` has operator norm `≤ B`, then `‖G(λ)‖ ≤ B` for
`E`-almost every `λ`. -/
theorem ae_norm_le_of_norm_integral_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : ProjValMeasure ℝ H)
    (G : BoundedBorelFunction ℝ) {B : ℝ} (hB : 0 ≤ B) (hop : ‖E.integral G‖ ≤ B) :
    ∀ᶠ lam in E.ae, ‖G lam‖ ≤ B := by
  have hall : ∀ n : ℕ, E.proj {lam : ℝ | B + 1 / ((n : ℝ) + 1) < ‖G lam‖}
      (measurableSet_lt measurable_const G.measurable.norm) = 0 := fun n ↦ by
    set S : Set ℝ := {lam : ℝ | B + 1 / ((n : ℝ) + 1) < ‖G lam‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const G.measurable.norm
    by_contra hne
    have hpos : ∃ ξ : H, E.proj S hS ξ ≠ 0 := by
      by_contra hall0; push Not at hall0; exact hne (ContinuousLinearMap.ext hall0)
    obtain ⟨ξ₀, hξ₀⟩ := hpos
    set v : H := E.proj S hS ξ₀
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ₀)
    have hv_idem : E.proj S hS v = v := by
      dsimp [v]
      have h := ContinuousLinearMap.ext_iff.mp (E.proj_inter S S hS hS) ξ₀
      simpa only [inter_self, mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using h
    have hdiag_compl : E.diag v Sᶜ = 0 := by
      have h1 : E.proj Sᶜ hS.compl v = 0 := by
        have hc := ContinuousLinearMap.ext_iff.mp (E.proj_compl S hS) v
        simp only [sub_apply, ContinuousLinearMap.id_apply, hv_idem, sub_self] at hc
        exact hc
      rw [← E.enorm_sq_proj_apply Sᶜ hS.compl v, h1]; simp
    have hdiag_univ : (E.diag v univ).toReal = ‖v‖ ^ 2 := by
      simp
    have hsq_ge : (B + 1 / ((n : ℝ) + 1)) ^ 2 * ‖v‖ ^ 2 ≤ ‖E.integral G v‖ ^ 2 := by
      rw [E.norm_sq_integral_apply G v, ← hdiag_univ]
      have hae_S : ∀ᵐ lam ∂(E.diag v), (B + 1 / ((n : ℝ) + 1)) ^ 2 ≤ ‖G lam‖ ^ 2 := by
        rw [ae_iff]
        refine measure_mono_null (fun lam hlam ↦ ?_) hdiag_compl
        simp only [mem_ofPred_eq, not_le] at hlam
        intro hmem
        have hlt : B + 1 / ((n : ℝ) + 1) < ‖G lam‖ := hmem
        exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hlt.le 2) hlam
      have hint_G : Integrable (fun lam : ℝ ↦ ‖G lam‖ ^ 2) (E.diag v) :=
        .of_bound (G.measurable.norm.pow_const 2).aestronglyMeasurable (‖G‖ ^ 2)
          (.of_forall fun lam ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (G.norm_coe_le_norm lam) 2)
      have hle_int := integral_mono_ae (integrable_const _) hint_G hae_S
      simpa [integral_const, Measure.real, smul_eq_mul, mul_comm] using hle_int
    have hsq_le : ‖E.integral G v‖ ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ‖E.integral G v‖ ≤ B * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm (E.integral G) v).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow B ‖v‖ 2)
    have hlt_B : B ^ 2 * ‖v‖ ^ 2 < (B + 1 / ((n : ℝ) + 1)) ^ 2 * ‖v‖ ^ 2 :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀
        (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hB two_ne_zero) hv_pos
    exact not_lt_of_ge (hsq_ge.trans hsq_le) hlt_B
  have hae_n : ∀ n : ℕ, ∀ᶠ lam in E.ae, ‖G lam‖ ≤ B + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hm := (E.proj_eq_zero_iff_compl_mem_ae _
      (measurableSet_lt measurable_const G.measurable.norm)).mp (hall n)
    filter_upwards [hm] with lam hlam using not_lt.mp hlam
  rw [E.eventually_ae_iff]
  intro ξ
  have hall_ξ : ∀ᵐ lam ∂(E.diag ξ), ∀ n : ℕ, ‖G lam‖ ≤ B + 1 / ((n : ℝ) + 1) :=
    ae_all_iff.mpr fun n ↦ E.ae_diag_of_ae ξ (hae_n n)
  filter_upwards [hall_ξ] with lam hlam
  refine ge_of_tendsto (x := atTop) ?_ (Eventually.of_forall hlam)
  have ht : Tendsto (fun n : ℕ ↦ B + 1 / ((n : ℝ) + 1)) atTop (𝓝 (B + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rwa [add_zero] at ht

/-- **Automatic `E`-essential boundedness and linear `L² → L²` norm bound under `(S_q)`**:
under `(D)`, `(UG)`, `IsSemigroupKernel`, `HasChapmanKolmogorov`, and `(P_q)`, for any `β > d / 2`
(and ANY `d > 0`, including `0 < d ≤ 1`), there exists `C_2 > 0` such that for every measurable
`m : ℝ → ℂ` satisfying `HasScaleSobolevBound dyadicPartitionCutoff q β m`,
1. `spectralEssSupOnPos E m ≤ ENNReal.ofReal C_2 * scaleSobolevNorm dyadicPartitionCutoff q β m`;
2. `‖spectralMultiplierOnPos E m‖ ≤ C_2 * (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal`. -/
theorem exists_spectralEssSupOnPos_and_norm_spectralMultiplierOnPos_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hβ : d / 2 < β) :
    ∃ C_2 > 0, ∀ {m : ℝ → ℂ}, Measurable m →
      HasScaleSobolevBound dyadicPartitionCutoff q β m →
        spectralEssSupOnPos E m ≤
          ENNReal.ofReal C_2 * scaleSobolevNorm dyadicPartitionCutoff q β m ∧
        ‖spectralMultiplierOnPos E m‖ ≤
          C_2 * (scaleSobolevNorm dyadicPartitionCutoff q β m).toReal := by
  have hq1 : 1 ≤ q := le_trans one_le_two hP.1
  obtain ⟨C_S, hCS, hschur⟩ := exists_norm_integral_le_besselPotentialNorm hD hUG hK hCK hP hβ
  -- Note: at any `λ > 0`, `(2 : ℝ)^(-j) * λ ∈ [11/20, 39/20]` holds for at most 2 integers `j`,
  -- since `39 / 11 < 4 = 2^2`! So `|m(λ)| ≤ 2 * sup_j |η(2^{-j} λ) m(λ)| ≤ 2 * C_S * M`!
  refine ⟨2 * C_S, by positivity, fun {m} hm hS ↦ ?_⟩
  set M_e : ℝ≥0∞ := scaleSobolevNorm dyadicPartitionCutoff q β m
  have hMe_lt : M_e < ⊤ := hS.2
  set M : ℝ := M_e.toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  -- Step 1: For each `j : ℤ`, `|η(2^{-j} λ) m(λ)| ≤ C_S * M` for `E`-almost every `λ > 0`.
  have hj_bound : ∀ j : ℤ, ∀ᶠ lam in E.ae, 0 < lam →
      ‖(dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖ ≤ C_S * M := fun j ↦ by
    set R : ℝ := (2 : ℝ) ^ j
    have hR : 0 < R := zpow_pos two_pos j
    set fj : ℝ → ℂ := fun u ↦ (dyadicPartitionCutoff u : ℂ) * m (R * u)
    have hfj_le : besselPotentialNorm q β fj ≤ M_e :=
      besselPotentialNorm_le_scaleSobolevNorm dyadicPartitionCutoff q β m hR
    have hfj_fin : besselPotentialNorm q β fj < ⊤ := hfj_le.trans_lt hMe_lt
    have hfj_supp : ∀ u : ℝ, u ∉ Icc (11 / 20 : ℝ) (39 / 20) → fj u = 0 := fun u hu ↦ by
      have h0 : dyadicPartitionCutoff u = 0 := by
        by_contra hne
        exact hu (tsupport_dyadicPartitionCutoff_subset_Icc (subset_tsupport _ hne))
      simp [fj, h0]
    obtain ⟨uk, huk_supp, huk_sob, huk_ae⟩ :=
      exists_mollified_approx_supported_Icc hq1 β hfj_supp hfj_fin
    -- Rescale `uk k` to `gk k(λ) := uk k (λ / R)` supported in `[R / 2, 2 R]`.
    let gk : ℕ → BoundedBorelFunction ℝ := fun k ↦
      BoundedBorelFunction.ofFunction (fun lam : ℝ ↦ (uk k) (lam / R))
        ((uk k).measurable.comp (measurable_div_const R))
        ⟨‖uk k‖, norm_nonneg _, fun lam ↦ (uk k).norm_coe_le_norm (lam / R)⟩
    have hgk_apply : ∀ k lam, gk k lam = (uk k) (lam / R) := fun k lam ↦
      BoundedBorelFunction.ofFunction_apply _ _ _ lam
    have hgk_supp : ∀ k lam, lam ∉ Icc (R / 2) (2 * R) → gk k lam = 0 := fun k lam hlam ↦ by
      rw [hgk_apply]
      refine huk_supp k (lam / R) fun hmem ↦ hlam ⟨?_, ?_⟩
      · linarith [(le_div_iff₀ hR).mp hmem.1]
      · linarith [(div_le_iff₀ hR).mp hmem.2]
    have hgk_res : ∀ k : ℕ, (fun u : ℝ ↦ gk k (R * u)) = (uk k : ℝ → ℂ) := fun k ↦ by
      ext u
      rw [hgk_apply, mul_div_cancel_left₀ u hR.ne']
    have hgk_op : ∀ k : ℕ, ‖E.integral (gk k)‖ ≤ C_S * M := fun k ↦ by
      have hsob_k : besselPotentialNorm q β (fun u : ℝ ↦ gk k (R * u)) ≤ M_e := by
        rw [hgk_res k]; exact (huk_sob k).trans hfj_le
      refine (hschur hR (gk k) (hgk_supp k) (hsob_k.trans_lt hMe_lt)).trans ?_
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMe_lt.ne hsob_k) hCS.le
    have hgk_ae_E : ∀ k : ℕ, ∀ᶠ lam in E.ae, ‖gk k lam‖ ≤ C_S * M := fun k ↦
      ae_norm_le_of_norm_integral_le E (gk k) (by positivity) (hgk_op k)
    -- Transfer `huk_ae` (Lebesgue a.e.) to `(0, ∞)` by dilation, then to `E.ae` via `(P_q)`.
    have hbad_vol : volume ({lam : ℝ | 0 < lam ∧
        ¬Tendsto (fun k ↦ gk k lam) atTop
          (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))}) = 0 := by
      have hnull_u :
          volume {u : ℝ | ¬Tendsto (fun k ↦ (uk k : ℝ → ℂ) u) atTop (𝓝 (fj u))} = 0 :=
        ae_iff.mp huk_ae
      have hsub : {lam : ℝ | 0 < lam ∧
          ¬Tendsto (fun k ↦ gk k lam) atTop
            (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))} ⊆
          (fun lam : ℝ ↦ R⁻¹ * lam) ⁻¹'
            {u : ℝ | ¬Tendsto (fun k ↦ (uk k : ℝ → ℂ) u) atTop (𝓝 (fj u))} := by
        intro lam ⟨_, hnot⟩
        simp only [mem_preimage, mem_ofPred_eq]
        intro htend
        apply hnot
        have h1 : ∀ k, gk k lam = (uk k : ℝ → ℂ) (R⁻¹ * lam) := fun k ↦ by
          rw [hgk_apply, div_eq_inv_mul]
        have h2 : fj (R⁻¹ * lam) = (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam := by
          dsimp [fj, R]
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, zpow_neg]
        simpa only [h1, h2] using htend
      refine measure_mono_null hsub ?_
      rw [Real.volume_preimage_mul_left (inv_ne_zero hR.ne'), hnull_u, mul_zero]
    -- Check measurability of the bad set on `(0, ∞)`.
    set S_bad : Set ℝ := {lam : ℝ | 0 < lam ∧
      ¬Tendsto (fun k ↦ gk k lam) atTop
        (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam))}
    have hS_meas : MeasurableSet S_bad := by
      have hfn_m : ∀ k, Measurable (fun lam : ℝ ↦
          ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖) := fun k ↦
        ((gk k).measurable.sub
          ((Complex.continuous_ofReal.measurable.comp
            (dyadicPartitionCutoff_contDiff.continuous.measurable.comp
              (measurable_const_mul _))).mul hm)).norm
      have heq_bad : S_bad = Ioi 0 ∩
          ⋃ (n : ℕ), ⋂ (N : ℕ), ⋃ (k ≥ N),
            {lam : ℝ | 1 / ((n : ℝ) + 1) ≤
              ‖gk k lam - (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖} := by
        ext lam
        simp only [S_bad, mem_ofPred_eq, mem_inter_iff, mem_Ioi, mem_iUnion, mem_iInter,
          Metric.tendsto_atTop, dist_eq_norm]
        refine and_congr_right fun _ ↦ ?_
        push Not
        constructor
        · rintro ⟨ε, hε, hex⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          refine ⟨n, fun N ↦ ?_⟩
          obtain ⟨k, hk, hge⟩ := hex N
          exact ⟨k, hk, le_trans (by exact_mod_cast hn.le) hge⟩
        · rintro ⟨n, hall⟩
          refine ⟨1 / ((n : ℝ) + 1), by positivity, fun N ↦ ?_⟩
          obtain ⟨k, hk, hge⟩ := hall N
          exact ⟨k, hk, hge⟩
      rw [heq_bad]
      exact measurableSet_Ioi.inter (MeasurableSet.iUnion fun n ↦
        MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const (hfn_m k))
    have hproj0 : E.proj S_bad hS_meas = 0 :=
      hP.proj_eq_zero_of_volume_eq_zero hD hUG hK hS_meas (fun _ hx ↦ hx.1) hbad_vol
    have hconv_E : ∀ᶠ lam in E.ae, 0 < lam →
        Tendsto (fun k ↦ gk k lam) atTop
          (𝓝 ((dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam)) := by
      have hm_compl := (E.proj_eq_zero_iff_compl_mem_ae S_bad hS_meas).mp hproj0
      filter_upwards [hm_compl] with lam hlam hpos
      by_contra hnot
      exact hlam ⟨hpos, hnot⟩
    rw [E.eventually_ae_iff]
    intro ξ
    have hall_k : ∀ᵐ lam ∂(E.diag ξ), ∀ k : ℕ, ‖gk k lam‖ ≤ C_S * M :=
      ae_all_iff.mpr fun k ↦ E.ae_diag_of_ae ξ (hgk_ae_E k)
    filter_upwards [hall_k, E.ae_diag_of_ae ξ hconv_E] with lam hle htend hpos
    exact le_of_tendsto ((continuous_norm.tendsto _).comp (htend hpos)) (Eventually.of_forall hle)
  -- Step 2: Combine across all `j : ℤ` (`ℤ` is countable) using that at most 2 terms are nonzero.
  have hall_j : ∀ᶠ lam in E.ae, ∀ j : ℤ, 0 < lam →
      ‖(dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖ ≤ C_S * M := by
    rw [E.eventually_ae_iff]
    intro ξ
    exact ae_all_iff.mpr fun j ↦ E.ae_diag_of_ae ξ (hj_bound j)
  have hcard_le : ∀ {lam : ℝ}, 0 < lam →
      ∀ s : Finset ℤ, (∀ j ∈ s, dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) ≠ 0) →
        s.card ≤ 2 := fun {lam} hlam s hs ↦ by
    by_contra hgt
    push Not at hgt
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    set jmin := s.min' hs_ne
    set jmax := s.max' hs_ne
    have hdiff : jmin + 2 ≤ jmax := by
      by_contra hlt; push Not at hlt
      have hsub : s ⊆ {jmin, jmin + 1} := fun j hj ↦ by
        have h1 : jmin ≤ j := s.min'_le j hj
        have h2 : j ≤ jmax := s.le_max' j hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      simp at hcard; omega
    have h1 := tsupport_dyadicPartitionCutoff_subset_Icc
      (subset_tsupport _ (hs jmin (s.min'_mem hs_ne)))
    have h2 := tsupport_dyadicPartitionCutoff_subset_Icc
      (subset_tsupport _ (hs jmax (s.max'_mem hs_ne)))
    have hpow : (4 : ℝ) * ((2 : ℝ) ^ (-jmax) * lam) ≤ (2 : ℝ) ^ (-jmin) * lam := by
      have hle_z : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ (jmax - jmin) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have hmul : (2 : ℝ) ^ (jmax - jmin) * ((2 : ℝ) ^ (-jmax) * lam) =
          (2 : ℝ) ^ (-jmin) * lam := by
        rw [← mul_assoc, ← zpow_add₀ two_ne_zero]
        congr 2; omega
      rw [← hmul]
      norm_num at hle_z
      exact mul_le_mul_of_nonneg_right hle_z (by positivity)
    linarith [h1.2, h2.1]
  have hess : spectralEssSupOnPos E m ≤ ENNReal.ofReal (2 * C_S) * M_e := by
    rw [spectralEssSupOnPos_le_iff]
    filter_upwards [hall_j] with lam hlam hpos
    obtain ⟨s, hzero, hsum⟩ := exists_finset_sum_dyadicPartitionCutoff hpos
    classical
    let s' := s.filter fun j ↦ dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) ≠ 0
    have hsum' : ∑ j ∈ s', dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) = 1 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ s) fun j hj hnot ↦ by
        simp only [s', Finset.mem_filter, hj, true_and, not_not] at hnot
        exact hnot
    have hm_eq : m lam = ∑ j ∈ s',
        (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum', Complex.ofReal_one, one_mul]
    have hnorm_le : ‖m lam‖ ≤ 2 * C_S * M := by
      rw [hm_eq]
      calc ‖∑ j ∈ s', (dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖
          ≤ ∑ j ∈ s', ‖(dyadicPartitionCutoff ((2 : ℝ) ^ (-j) * lam) : ℂ) * m lam‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ s', (C_S * M) := Finset.sum_le_sum fun j _ ↦ hlam j hpos
        _ = (s'.card : ℝ) * (C_S * M) := by simp
        _ ≤ 2 * (C_S * M) := by
            have hc : (s'.card : ℝ) ≤ 2 := by
              exact_mod_cast hcard_le hpos s' (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 * C_S * M := by ring
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hMe_lt.ne,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  refine ⟨hess, ?_⟩
  refine (norm_spectralMultiplierOnPos_le E m).trans ?_
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMe_lt.ne) hess
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr

end SchurAndGlobalL2

end MeasureTheory

end
