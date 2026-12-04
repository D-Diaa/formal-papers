/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Weak-Type Level Suprema, Abstract Hausdorff–Young, and Abstract Paley Inequalities

Measure-theoretic foundations for generalized Paley, Hausdorff–Young–Paley, and Hörmander
multiplier theorems for an arbitrary `L²`-contractive linear operator `U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν`
satisfying an `L¹ → L^∞` dispersive estimate `‖U f‖_∞ ≤ M ‖f‖₁`.

## Main declarations

* `MeasureTheory.weakLevelSup`: weak-type / Lorentz level-set supremum
  `⨆ (t > 0) (_ : 0 < ν {ξ | t ≤ ψ ξ}), t * ν {ξ | t ≤ ψ ξ} ^ θ`, together with
  `weakLevelSup_def`, `weakLevelSup_eq_iSup_of_pos`, `weakLevelSup_zero_eq_eLpNormEssSup`,
  `weakLevelSup_congr_ae`, `weakLevelSup_mono_ae`, `weakLevelSup_const_mul`, `weakLevelSup_rpow`,
  and the layer-cake truncated-square bound `setLIntegral_sq_le_weakLevelSup`.
* `MeasureTheory.lpTwoSubmoduleC`, `MeasureTheory.dense_lpTwoSubmoduleC`,
  `MeasureTheory.lpTwoSubmoduleC.toL2`, `MeasureTheory.strongTypeExtensionLpCLM`,
  `MeasureTheory.eLpNorm_apply_le_of_l1_top_l2`, `MeasureTheory.hausdorffYoungExtensionCLM`,
  `MeasureTheory.norm_hausdorffYoungExtensionCLM_le`,
  `MeasureTheory.hausdorffYoungExtensionCLM_apply_ae`: complex-linear dense intersection
  `L^p ∩ L²`, general strong-type `L^p → L^q` continuous extension, abstract Hausdorff–Young
  inequality, and bundled `L^p → L^{p'}` continuous linear extension (`1 ≤ p ≤ 2`,
  `p.HolderConjugate p'`), plus the adjoint `L¹ → L^∞` transfer
  `MeasureTheory.eLpNorm_symm_top_le_of_l1_top` for a unitary equivalence
  `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν`.
* `MeasureTheory.paleyConst`, `MeasureTheory.eLpNorm_paley_le`,
  `MeasureTheory.paleyExtensionCLM`, `MeasureTheory.norm_paleyExtensionCLM_le`,
  `MeasureTheory.paleyExtensionCLM_apply_ae`: abstract Paley inequality and bundled continuous
  linear extension into
  `Lp ℂ (ENNReal.ofReal p) (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))))`
  for `1 < p ≤ 2` and `ν`-a.e. nonnegative weights `ψ` with `weakLevelSup ν ψ 1 < ⊤`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

/-! ### 1. Weak-Type Level Supremum and Layer-Cake Truncated-Square Estimate -/

section WeakLevelSup

variable {β : Type*} [MeasurableSpace β]

/-- Weak-type / Lorentz level-set supremum
`⨆ (t > 0) (_ : 0 < ν {ξ | t ≤ ψ ξ}), ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ`.
The positivity guard `0 < ν {ξ | t ≤ ψ ξ}` makes the `θ = 0` case coincide with the essential
supremum `eLpNormEssSup` for `ν`-a.e. nonnegative `ψ`, while for `0 < θ` it drops out because
`0 ^ θ = 0`. -/
@[expose] def weakLevelSup (ν : Measure β) (ψ : β → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ (t ∈ Set.Ioi (0 : ℝ)) (_ : 0 < ν {ξ | t ≤ ψ ξ}),
    ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ

/-- Definitional unfolding of `weakLevelSup`. -/
theorem weakLevelSup_def (ν : Measure β) (ψ : β → ℝ) (θ : ℝ) :
    weakLevelSup ν ψ θ =
      ⨆ (t ∈ Set.Ioi (0 : ℝ)) (_ : 0 < ν {ξ | t ≤ ψ ξ}),
        ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ := rfl

/-- Pointwise bound for every `t > 0` with `0 < ν {ξ | t ≤ ψ ξ}` against `weakLevelSup`. -/
theorem mul_meas_rpow_le_weakLevelSup {ν : Measure β} {ψ : β → ℝ} {θ t : ℝ}
    (ht : 0 < t) (hpos : 0 < ν {ξ | t ≤ ψ ξ}) :
    ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ ≤ weakLevelSup ν ψ θ := by
  rw [weakLevelSup_def]
  exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hpos le_rfl))

/-- For `0 < θ`, the positivity guard drops out:
`weakLevelSup ν ψ θ = ⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ`. -/
theorem weakLevelSup_eq_iSup_of_pos (ν : Measure β) (ψ : β → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    weakLevelSup ν ψ θ =
      ⨆ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ := by
  rw [weakLevelSup_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ iSup_le fun _ ↦ ?_
    exact le_iSup₂ (f := fun s (_ : s ∈ Set.Ioi (0 : ℝ)) ↦
      ENNReal.ofReal s * (ν {ξ | s ≤ ψ ξ}) ^ θ) t ht
  · refine iSup₂_le fun t ht ↦ ?_
    rcases eq_or_lt_of_le (zero_le (a := ν {ξ | t ≤ ψ ξ})) with h0 | hpos
    · rw [← h0, ENNReal.zero_rpow_of_pos hθ, mul_zero]
      exact zero_le
    · exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hpos le_rfl))

/-- For `0 < θ` and any `t > 0`, `ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ ≤ weakLevelSup ν ψ θ`. -/
theorem mul_meas_rpow_le_weakLevelSup_of_pos {ν : Measure β} {ψ : β → ℝ} {θ t : ℝ}
    (hθ : 0 < θ) (ht : 0 < t) :
    ENNReal.ofReal t * (ν {ξ | t ≤ ψ ξ}) ^ θ ≤ weakLevelSup ν ψ θ := by
  rw [weakLevelSup_eq_iSup_of_pos ν ψ hθ]
  exact le_iSup₂ (f := fun s (_ : s ∈ Set.Ioi (0 : ℝ)) ↦
    ENNReal.ofReal s * (ν {ξ | s ≤ ψ ξ}) ^ θ) t ht

/-- At `θ = 0`, for `ν`-a.e. nonnegative `ψ`, `weakLevelSup ν ψ 0` equals the essential supremum
`eLpNormEssSup ψ ν`. -/
theorem weakLevelSup_zero_eq_eLpNormEssSup {ν : Measure β} {ψ : β → ℝ}
    (hψ : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) :
    weakLevelSup ν ψ 0 = eLpNormEssSup ψ ν := by
  refine le_antisymm ?_ ?_
  · rw [weakLevelSup_def]
    refine iSup₂_le fun t ht ↦ iSup_le fun hpos ↦ ?_
    rw [ENNReal.rpow_zero, mul_one]
    by_contra! hlt
    have hae_le : ∀ᵐ ξ ∂ν, ‖ψ ξ‖ₑ ≤ eLpNormEssSup ψ ν := ae_le_eLpNormEssSup
    have hnull : ν {ξ | t ≤ ψ ξ} = 0 := by
      refine measure_mono_null (t := {ξ | ¬(‖ψ ξ‖ₑ ≤ eLpNormEssSup ψ ν ∧ 0 ≤ ψ ξ)}) ?_ ?_
      · intro ξ hξ
        simp only [mem_ofPred_eq, not_and, not_le] at hξ ⊢
        intro hle
        have hpos_ξ : 0 ≤ ψ ξ := le_trans (mem_Ioi.1 ht).le hξ
        have hnorm : ENNReal.ofReal t ≤ ‖ψ ξ‖ₑ := by
          rw [Real.eNorm_eq_ofReal hpos_ξ]
          exact ENNReal.ofReal_le_ofReal hξ
        exact absurd (hnorm.trans hle) hlt.not_ge
      · exact ae_iff.1 (hae_le.and hψ)
    exact hpos.ne' hnull
  · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    set S : ℝ≥0∞ := weakLevelSup ν ψ 0
    rcases eq_or_ne S ⊤ with htop | hfin
    · exact ae_of_all _ fun _ ↦ htop ▸ le_top
    · have hS_eq : ∀ n : ℕ, ν {ξ | S.toReal + (1 / ((n : ℝ) + 1)) ≤ ψ ξ} = 0 := by
        intro n
        set t := S.toReal + 1 / ((n : ℝ) + 1)
        have ht_pos : 0 < t := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
        by_contra hne
        have hpos : 0 < ν {ξ | t ≤ ψ ξ} := pos_iff_ne_zero.2 hne
        have hle : ENNReal.ofReal t ≤ S := by
          have := mul_meas_rpow_le_weakLevelSup (θ := 0) ht_pos hpos
          rwa [ENNReal.rpow_zero, mul_one] at this
        have hlt : S < ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal hfin]
          exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).2
            (by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        exact hlt.not_ge hle
      have hae_n : ∀ᵐ ξ ∂ν, ∀ n : ℕ, ψ ξ < S.toReal + 1 / ((n : ℝ) + 1) :=
        ae_all_iff.2 fun n ↦ by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hS_eq n)] with ξ hξ
          exact lt_of_not_ge hξ
      filter_upwards [hψ, hae_n] with ξ hξ0 hξn
      have hle_real : ψ ξ ≤ S.toReal := by
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        linarith [hξn n]
      rw [Real.eNorm_eq_ofReal hξ0, ← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hle_real

/-- `weakLevelSup` depends only on the `ν`-almost-everywhere equivalence class of `ψ`. -/
theorem weakLevelSup_congr_ae {ν : Measure β} {ψ₁ ψ₂ : β → ℝ} (h : ψ₁ =ᵐ[ν] ψ₂) (θ : ℝ) :
    weakLevelSup ν ψ₁ θ = weakLevelSup ν ψ₂ θ := by
  have hmeas : ∀ t : ℝ, ν {ξ | t ≤ ψ₁ ξ} = ν {ξ | t ≤ ψ₂ ξ} := fun t ↦
    measure_congr (h.mono fun ξ hξ ↦ by simp only [mem_ofPred_eq]; rw [hξ])
  simp only [weakLevelSup_def, hmeas]

/-- Monotonicity of `weakLevelSup` in `ψ` for `0 ≤ θ`. -/
theorem weakLevelSup_mono_ae {ν : Measure β} {ψ₁ ψ₂ : β → ℝ} (h : ∀ᵐ ξ ∂ν, ψ₁ ξ ≤ ψ₂ ξ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    weakLevelSup ν ψ₁ θ ≤ weakLevelSup ν ψ₂ θ := by
  rw [weakLevelSup_def, weakLevelSup_def]
  refine iSup₂_le fun t ht ↦ iSup_le fun hpos ↦ ?_
  have hle : ν {ξ | t ≤ ψ₁ ξ} ≤ ν {ξ | t ≤ ψ₂ ξ} :=
    measure_mono_ae (h.mono fun ξ hξ ht₁ ↦ le_trans ht₁ hξ)
  have hpos₂ : 0 < ν {ξ | t ≤ ψ₂ ξ} := hpos.trans_le hle
  refine le_trans ?_ (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hpos₂ le_rfl)))
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hle hθ) _

/-- Positive homogeneity of `weakLevelSup`: scaling `ψ` by `c > 0` scales `weakLevelSup` by `c`. -/
theorem weakLevelSup_const_mul (ν : Measure β) (ψ : β → ℝ) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    weakLevelSup ν (fun ξ ↦ c * ψ ξ) θ = ENNReal.ofReal c * weakLevelSup ν ψ θ := by
  refine le_antisymm ?_ ?_
  · rw [weakLevelSup_def]
    refine iSup₂_le fun t ht ↦ iSup_le fun hpos ↦ ?_
    set s := t / c
    have hs : 0 < s := div_pos (mem_Ioi.1 ht) hc
    have hset : {ξ | t ≤ c * ψ ξ} = {ξ | s ≤ ψ ξ} := by
      ext ξ; simp only [mem_ofPred_eq, s, div_le_iff₀' hc]
    rw [hset] at hpos ⊢
    calc ENNReal.ofReal t * ν {ξ | s ≤ ψ ξ} ^ θ
        = ENNReal.ofReal c * (ENNReal.ofReal s * ν {ξ | s ≤ ψ ξ} ^ θ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ t hc.ne']
      _ ≤ ENNReal.ofReal c * weakLevelSup ν ψ θ :=
          mul_le_mul_right (mul_meas_rpow_le_weakLevelSup hs hpos) _
  · rw [weakLevelSup_def, ENNReal.mul_iSup]
    refine iSup_le fun s ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hs ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hpos ↦ ?_
    set t := c * s
    have ht : 0 < t := mul_pos hc (mem_Ioi.1 hs)
    have hset : {ξ | t ≤ c * ψ ξ} = {ξ | s ≤ ψ ξ} := by
      ext ξ; simp only [mem_ofPred_eq, t, mul_le_mul_iff_right₀ hc]
    calc ENNReal.ofReal c * (ENNReal.ofReal s * ν {ξ | s ≤ ψ ξ} ^ θ)
        = ENNReal.ofReal t * ν {ξ | t ≤ c * ψ ξ} ^ θ := by
          rw [hset, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
      _ ≤ weakLevelSup ν (fun ξ ↦ c * ψ ξ) θ :=
          mul_meas_rpow_le_weakLevelSup ht (hset.symm ▸ hpos)

/-- Power-rescaling identity for `weakLevelSup`: for `0 < r` and nonnegative `f`,
`(weakLevelSup ν (fun ξ ↦ (f ξ) ^ r) 1) ^ (1 / r) = weakLevelSup ν f (1 / r)`. -/
theorem weakLevelSup_rpow (ν : Measure β) {f : β → ℝ} (hf : ∀ ξ, 0 ≤ f ξ) {r : ℝ} (hr : 0 < r) :
    (weakLevelSup ν (fun ξ ↦ (f ξ) ^ r) 1) ^ (1 / r) = weakLevelSup ν f (1 / r) := by
  have h1r : 0 < 1 / r := one_div_pos.2 hr
  rw [weakLevelSup_eq_iSup_of_pos ν _ one_pos, weakLevelSup_eq_iSup_of_pos ν _ h1r]
  have hr_eq : ∀ s : ℝ, 0 < s → {ξ | s ^ r ≤ (f ξ) ^ r} = {ξ | s ≤ f ξ} := fun s hs ↦ by
    ext ξ; simp only [mem_ofPred_eq]
    exact Real.rpow_le_rpow_iff hs.le (hf ξ) hr
  refine le_antisymm ?_ ?_
  · have hle_r : (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * ν {ξ | t ≤ (f ξ) ^ r} ^ (1 : ℝ)) ≤
        (⨆ u ∈ Ioi (0 : ℝ), ENNReal.ofReal u * ν {ξ | u ≤ f ξ} ^ (1 / r)) ^ r := by
      refine iSup₂_le fun t ht ↦ ?_
      have ht0 : 0 < t := mem_Ioi.1 ht
      set s := t ^ (1 / r)
      have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
      have hsr : s ^ r = t := by
        dsimp [s]; rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hr.ne', Real.rpow_one]
      have hset : {ξ | t ≤ (f ξ) ^ r} = {ξ | s ≤ f ξ} := by rw [← hsr, hr_eq s hs0]
      rw [hset, ENNReal.rpow_one]
      calc ENNReal.ofReal t * ν {ξ | s ≤ f ξ}
          = (ENNReal.ofReal s * ν {ξ | s ≤ f ξ} ^ (1 / r)) ^ r := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hr.ne', ENNReal.rpow_one,
              ENNReal.ofReal_rpow_of_pos hs0, hsr]
        _ ≤ (⨆ u ∈ Ioi (0 : ℝ), ENNReal.ofReal u * ν {ξ | u ≤ f ξ} ^ (1 / r)) ^ r :=
            ENNReal.rpow_le_rpow
              (le_iSup₂ (f := fun u (_ : u ∈ Ioi (0 : ℝ)) ↦
                ENNReal.ofReal u * ν {ξ | u ≤ f ξ} ^ (1 / r)) s hs0) hr.le
    calc (⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * ν {ξ | t ≤ (f ξ) ^ r} ^ (1 : ℝ)) ^ (1 / r)
        ≤ ((⨆ u ∈ Ioi (0 : ℝ), ENNReal.ofReal u * ν {ξ | u ≤ f ξ} ^ (1 / r)) ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hle_r h1r.le
      _ = ⨆ u ∈ Ioi (0 : ℝ), ENNReal.ofReal u * ν {ξ | u ≤ f ξ} ^ (1 / r) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
  · refine iSup₂_le fun s hs ↦ ?_
    have hs0 : 0 < s := mem_Ioi.1 hs
    set t := s ^ r
    have ht0 : 0 < t := Real.rpow_pos_of_pos hs0 r
    have hset : {ξ | t ≤ (f ξ) ^ r} = {ξ | s ≤ f ξ} := hr_eq s hs0
    calc ENNReal.ofReal s * ν {ξ | s ≤ f ξ} ^ (1 / r)
        = (ENNReal.ofReal t * ν {ξ | t ≤ (f ξ) ^ r} ^ (1 : ℝ)) ^ (1 / r) := by
          rw [hset, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ h1r.le,
            ENNReal.ofReal_rpow_of_pos ht0, ← Real.rpow_mul hs0.le,
            mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (⨆ u ∈ Ioi (0 : ℝ), ENNReal.ofReal u * ν {ξ | u ≤ (f ξ) ^ r} ^ (1 : ℝ)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow
            (le_iSup₂ (f := fun u (_ : u ∈ Ioi (0 : ℝ)) ↦
              ENNReal.ofReal u * ν {ξ | u ≤ (f ξ) ^ r} ^ (1 : ℝ)) t ht0) h1r.le

/-- **Layer-cake truncated-square bound**: for `AEMeasurable ψ ν`, `ν`-a.e. nonnegative `ψ`, and
any cutoff `w > 0`,
`∫⁻ ξ in {ξ | ψ ξ ≤ w}, ENNReal.ofReal (ψ ξ ^ 2) ∂ν ≤ 2 * ENNReal.ofReal w * weakLevelSup ν ψ 1`. -/
theorem setLIntegral_sq_le_weakLevelSup {ν : Measure β} {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) {w : ℝ} (hw : 0 < w) :
    ∫⁻ ξ in {ξ | ψ ξ ≤ w}, ENNReal.ofReal (ψ ξ ^ 2) ∂ν ≤
      2 * ENNReal.ofReal w * weakLevelSup ν ψ 1 := by
  let S := {ξ | ψ ξ ≤ w}
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul (μ := ν.restrict S) (f := ψ)
    (g := fun t ↦ 2 * t)
    (ae_restrict_of_ae hψ0) hψm.restrict
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg zero_le_two (mem_Ioi.1 ht).le)
  have hlhs : ∫⁻ ξ in S, ENNReal.ofReal (ψ ξ ^ 2) ∂ν =
      ∫⁻ ξ in S, ENNReal.ofReal (∫ t in (0 : ℝ)..ψ ξ, 2 * t) ∂ν := by
    refine lintegral_congr fun ξ ↦ ?_
    congr 1
    rw [intervalIntegral.integral_const_mul, _root_.integral_id]
    ring
  rw [hlhs, hlayer]
  have hzero_tail : ∀ t : ℝ, w < t →
      (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t) = 0 := by
    intro t ht
    have hempty : {ξ | t ≤ ψ ξ} ∩ S = ∅ := by
      ext ξ; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        S, not_le]
      intro h1; exact ht.trans_le h1
    have h0 : (ν.restrict S) {ξ | t ≤ ψ ξ} = 0 := by
      have hSm : NullMeasurableSet S ν := hψm.nullMeasurable measurableSet_Iic
      rw [Measure.restrict_apply₀' hSm, hempty, measure_empty]
    rw [h0, zero_mul]
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t) =
      ∫⁻ t in Ioc (0 : ℝ) w, (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t) := by
    have hdisj : Ioi (0 : ℝ) = Ioc (0 : ℝ) w ∪ Ioi w := (Ioc_union_Ioi_eq_Ioi hw.le).symm
    rw [hdisj, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have htail0 : ∫⁻ t in Ioi w, (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t) = 0 :=
      (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hzero_tail t (mem_Ioi.1 ht)).trans
        (by simp)
    rw [htail0, add_zero]
  rw [hsplit]
  calc ∫⁻ t in Ioc (0 : ℝ) w, (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t)
      ≤ ∫⁻ _t in Ioc (0 : ℝ) w, 2 * weakLevelSup ν ψ 1 := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
        have ht0 : 0 < t := ht.1
        have hres : (ν.restrict S) {ξ | t ≤ ψ ξ} ≤ ν {ξ | t ≤ ψ ξ} :=
          Measure.restrict_le_self _
        calc (ν.restrict S) {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t)
            ≤ ν {ξ | t ≤ ψ ξ} * ENNReal.ofReal (2 * t) := mul_le_mul_left hres _
          _ = 2 * (ENNReal.ofReal t * ν {ξ | t ≤ ψ ξ} ^ (1 : ℝ)) := by
              rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.rpow_one]
              ring
          _ ≤ 2 * weakLevelSup ν ψ 1 :=
              mul_le_mul_right (mul_meas_rpow_le_weakLevelSup_of_pos one_pos ht0) 2
    _ = 2 * ENNReal.ofReal w * weakLevelSup ν ψ 1 := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        ring

end WeakLevelSup

/-! ### 2. Abstract Hausdorff–Young Inequality and Adjoint `L¹ → L^∞` Transfer -/

section AbstractHausdorffYoung

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Abstract Hausdorff–Young inequality** on `L² ∩ L^p`: if `U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν` is a
contraction (`‖U‖ ≤ 1`) satisfying `eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ` for all
integrable `f ∈ L²(μ)` (`0 ≤ M`), then for `1 ≤ p ≤ 2` with Hölder conjugate `p'` and every
`f ∈ L²(μ) ∩ L^p(μ)`,
`eLpNorm (U f) p' ν ≤ ENNReal.ofReal (M ^ (2 / p.toReal - 1)) * eLpNorm f p μ`. -/
theorem eLpNorm_apply_le_of_l1_top_l2 (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p p' : ℝ≥0∞} [hp_conj : p.HolderConjugate p'] (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (f : Lp ℂ 2 μ) (hf : MemLp f p μ) :
    eLpNorm (U f) p' ν ≤ ENNReal.ofReal (M ^ (2 / p.toReal - 1)) * eLpNorm f p μ := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp₁).ne'
  have hp'_ge_two : 2 ≤ p' := by
    have hinv_le : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hp₂
    have hsum : p⁻¹ + p'⁻¹ = 1 := hp_conj.inv_add_inv_eq_one
    have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have hp'_inv : p'⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
      have : p'⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ p'⁻¹ + p⁻¹ := add_le_add_right hinv_le p'⁻¹
      rw [add_comm p'⁻¹ p⁻¹, hsum, ← h2] at this
      exact (ENNReal.add_le_add_iff_right (by norm_num)).1 this
    exact ENNReal.inv_le_inv.1 hp'_inv
  let M₀ : ℝ≥0 := ⟨M, hM⟩
  have h0_nn : ∀ g : Lp ℂ 2 μ, Integrable g μ → eLpNorm (U g) ∞ ν ≤ (M₀ : ℝ≥0∞) * eLpNorm g 1 μ :=
    fun g hg ↦ by
      have hM_eq : (M₀ : ℝ≥0∞) = ENNReal.ofReal M := (ENNReal.ofReal_eq_coe_nnreal hM).symm
      rw [hM_eq]
      exact h1 g hg
  have h1_nn : ‖U‖ ≤ (1 : ℝ≥0) := by simpa using hU
  have hrt := U.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm h0_nn h1_nn hp'_ge_two f hf
  rw [NNReal.one_rpow, mul_one] at hrt
  have hexp : 1 - 2 * (p'⁻¹).toReal = 2 / p.toReal - 1 := by
    have hsum : p⁻¹ + p'⁻¹ = 1 := hp_conj.inv_add_inv_eq_one
    have hp_inv_ne_top : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp_ne_zero
    have hp'_inv_ne_top : p'⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (two_pos.trans_le hp'_ge_two).ne'
    have hreal : (p⁻¹).toReal + (p'⁻¹).toReal = 1 := by
      have := congrArg ENNReal.toReal hsum
      rwa [ENNReal.toReal_add hp_inv_ne_top hp'_inv_ne_top, ENNReal.toReal_one] at this
    rw [ENNReal.toReal_inv] at hreal
    linarith [show 2 / p.toReal = 2 * p.toReal⁻¹ by rw [div_eq_mul_inv]]
  rw [hexp, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow] at hrt
  exact hrt

/-- `ℂ`-submodule `L^p(μ; ℂ) ∩ L²(μ; ℂ)` for complex-linear extensions from `L² ∩ L^p`. -/
@[expose] def lpTwoSubmoduleC (p : ℝ≥0∞) (μ : Measure α) : Submodule ℂ (Lp ℂ p μ) where
  carrier := {f | MemLp (f : α → ℂ) 2 μ}
  zero_mem' := (MemLp.zero : MemLp (0 : α → ℂ) 2 μ).ae_eq (Lp.coeFn_zero ℂ p μ).symm
  add_mem' := fun hf hg ↦ (hf.add hg).ae_eq (Lp.coeFn_add _ _).symm
  smul_mem' := fun c _ hf ↦ (hf.const_smul c).ae_eq (Lp.coeFn_smul c _).symm

/-- Definitional unfolding of `lpTwoSubmoduleC` as a `ℂ`-submodule of `Lp ℂ p μ`. -/
theorem lpTwoSubmoduleC_def (p : ℝ≥0∞) (μ : Measure α) :
    (lpTwoSubmoduleC (α := α) p μ : Set (Lp ℂ p μ)) =
      {f : Lp ℂ p μ | MemLp (f : α → ℂ) 2 μ} := rfl

/-- Membership in `lpTwoSubmoduleC p μ` is equivalent to `MemLp (f : α → ℂ) 2 μ`. -/
@[simp, grind =]
theorem mem_lpTwoSubmoduleC_iff {p : ℝ≥0∞} {μ : Measure α} (f : Lp ℂ p μ) :
    f ∈ lpTwoSubmoduleC p μ ↔ MemLp (f : α → ℂ) 2 μ := Iff.rfl

/-- For `1 ≤ p < ∞`, the intersection `lpTwoSubmoduleC p μ` is dense in `Lp ℂ p μ`. -/
theorem dense_lpTwoSubmoduleC {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (lpTwoSubmoduleC (α := α) p μ : Set (Lp ℂ p μ)) := by
  have heq : (lpTwoSubmoduleC (α := α) p μ : Set (Lp ℂ p μ)) =
      (lpTwoSubmodule (α := α) (E := ℂ) (p := p) (μ := μ) : Set (Lp ℂ p μ)) := by
    ext f; exact (mem_lpTwoSubmodule f).symm
  rw [heq]
  exact dense_lpTwoSubmodule (α := α) (E := ℂ) (p := p) (μ := μ) hp

/-- Canonical embedding of an element of `lpTwoSubmoduleC p μ` into `Lp ℂ 2 μ`. -/
@[expose] def lpTwoSubmoduleC.toL2 {p : ℝ≥0∞} (f : lpTwoSubmoduleC (α := α) p μ) : Lp ℂ 2 μ :=
  f.2.toLp (f.1 : α → ℂ)

/-- The `Lp ℂ 2 μ` view `lpTwoSubmoduleC.toL2 f` agrees `μ`-a.e. with `(f : Lp ℂ p μ)`. -/
theorem lpTwoSubmoduleC.toL2_ae {p : ℝ≥0∞} (f : lpTwoSubmoduleC (α := α) p μ) :
    (lpTwoSubmoduleC.toL2 f : α → ℂ) =ᵐ[μ] (f.1 : α → ℂ) :=
  f.2.coeFn_toLp

/-- Additivity of `lpTwoSubmoduleC.toL2`. -/
@[simp]
theorem lpTwoSubmoduleC.toL2_add {p : ℝ≥0∞} (f g : lpTwoSubmoduleC (α := α) p μ) :
    lpTwoSubmoduleC.toL2 (f + g) = lpTwoSubmoduleC.toL2 f + lpTwoSubmoduleC.toL2 g := by
  refine Lp.ext ?_
  filter_upwards [lpTwoSubmoduleC.toL2_ae (f + g), lpTwoSubmoduleC.toL2_ae f,
    lpTwoSubmoduleC.toL2_ae g, Lp.coeFn_add (f.1 : Lp ℂ p μ) g.1,
    Lp.coeFn_add (lpTwoSubmoduleC.toL2 f) (lpTwoSubmoduleC.toL2 g)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  exact h4

/-- `ℂ`-homogeneity of `lpTwoSubmoduleC.toL2`. -/
@[simp]
theorem lpTwoSubmoduleC.toL2_smul {p : ℝ≥0∞} (c : ℂ) (f : lpTwoSubmoduleC (α := α) p μ) :
    lpTwoSubmoduleC.toL2 (c • f) = c • lpTwoSubmoduleC.toL2 f := by
  refine Lp.ext ?_
  filter_upwards [lpTwoSubmoduleC.toL2_ae (c • f), lpTwoSubmoduleC.toL2_ae f,
    Lp.coeFn_smul c (f.1 : Lp ℂ p μ),
    Lp.coeFn_smul c (lpTwoSubmoduleC.toL2 f)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2]
  exact h3

/-- `L^p(μ)` membership of `lpTwoSubmoduleC.toL2 f`. -/
theorem lpTwoSubmoduleC.memLp_toL2 {p : ℝ≥0∞} (f : lpTwoSubmoduleC (α := α) p μ) :
    MemLp (lpTwoSubmoduleC.toL2 f : α → ℂ) p μ :=
  (Lp.memLp f.1).ae_eq (lpTwoSubmoduleC.toL2_ae f).symm

private theorem memLp_apply_of_strongType {ν' : Measure β}
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} {C : ℝ}
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : lpTwoSubmoduleC p μ) :
    MemLp (U (lpTwoSubmoduleC.toL2 f) : β → ℂ) q ν' := by
  have hfp : MemLp (lpTwoSubmoduleC.toL2 f : α → ℂ) p μ := lpTwoSubmoduleC.memLp_toL2 f
  exact memLp_iff.2 ((hbound _ hfp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top))

private def strongTypeOnInterC {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} {C : ℝ}
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    lpTwoSubmoduleC p μ →ₗ[ℂ] Lp ℂ q ν' where
  toFun f := (memLp_apply_of_strongType U hbound f).toLp (U (lpTwoSubmoduleC.toL2 f))
  map_add' f g := Lp.ext <| by
    have hadd_ae : (U (lpTwoSubmoduleC.toL2 (f + g)) : β → ℂ) =ᵐ[ν']
        (U (lpTwoSubmoduleC.toL2 f) : β → ℂ) + (U (lpTwoSubmoduleC.toL2 g) : β → ℂ) := by
      rw [lpTwoSubmoduleC.toL2_add, map_add]
      exact hν'.ae_eq (Lp.coeFn_add _ _)
    filter_upwards [(memLp_apply_of_strongType U hbound (f + g)).coeFn_toLp,
      (memLp_apply_of_strongType U hbound f).coeFn_toLp,
      (memLp_apply_of_strongType U hbound g).coeFn_toLp,
      Lp.coeFn_add ((memLp_apply_of_strongType U hbound f).toLp _)
        ((memLp_apply_of_strongType U hbound g).toLp _), hadd_ae] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    have hsmul_ae : (U (lpTwoSubmoduleC.toL2 (c • f)) : β → ℂ) =ᵐ[ν']
        c • (U (lpTwoSubmoduleC.toL2 f) : β → ℂ) := by
      rw [lpTwoSubmoduleC.toL2_smul, map_smul]
      exact hν'.ae_eq (Lp.coeFn_smul c _)
    filter_upwards [(memLp_apply_of_strongType U hbound (c • f)).coeFn_toLp,
      (memLp_apply_of_strongType U hbound f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_apply_of_strongType U hbound f).toLp _), hsmul_ae]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]

private theorem norm_strongTypeOnInterC_le {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : lpTwoSubmoduleC p μ) :
    ‖strongTypeOnInterC hν' U hbound f‖ ≤ C * ‖(f.1 : Lp ℂ p μ)‖ := by
  have hfp : MemLp (lpTwoSubmoduleC.toL2 f : α → ℂ) p μ := lpTwoSubmoduleC.memLp_toL2 f
  change ‖(memLp_apply_of_strongType U hbound f).toLp (U (lpTwoSubmoduleC.toL2 f))‖ ≤
    C * ‖(f.1 : Lp ℂ p μ)‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp.eLpNorm_lt_top.ne) (hbound _ hfp)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    eLpNorm_congr_ae (lpTwoSubmoduleC.toL2_ae f)] at htr

/-- General complex-linear continuous extension of an `L²(μ) → L²(ν)` operator satisfying an
`L^p(μ) → L^q(ν')` strong-type estimate (`1 ≤ p`, `1 ≤ q`) on `L²(μ) ∩ L^p(μ)` where `ν' ≪ ν`. -/
def strongTypeExtensionLpCLM {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {C : ℝ}
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ q ν' :=
  (strongTypeOnInterC hν' U hbound).extendOfNorm (lpTwoSubmoduleC p μ).subtype

/-- On `L²(μ) ∩ L^p(μ)`, `strongTypeExtensionLpCLM` agrees `ν'`-a.e. with `U` applied to the
`L²(μ)` representative. -/
theorem strongTypeExtensionLpCLM_apply_coe_ae {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : lpTwoSubmoduleC p μ) :
    (strongTypeExtensionLpCLM hν' U hbound f.1 : β → ℂ) =ᵐ[ν']
      (U (lpTwoSubmoduleC.toL2 f) : β → ℂ) := by
  have heval : strongTypeExtensionLpCLM hν' U hbound f.1 = strongTypeOnInterC hν' U hbound f :=
    LinearMap.extendOfNorm_eq (denseRange_subtype_val.2 (dense_lpTwoSubmoduleC hp))
      ⟨C, norm_strongTypeOnInterC_le hν' U hC hbound⟩ f
  rw [heval]
  exact (memLp_apply_of_strongType U hbound f).coeFn_toLp

/-- Operator norm bound `‖strongTypeExtensionLpCLM ...‖ ≤ C`. -/
theorem norm_strongTypeExtensionLpCLM_le {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ) :
    ‖strongTypeExtensionLpCLM hν' U hbound‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le
    (denseRange_subtype_val.2 (dense_lpTwoSubmoduleC hp)) hC
    (norm_strongTypeOnInterC_le hν' U hC hbound)

/-- Almost-everywhere agreement of `strongTypeExtensionLpCLM` with `U` on `L²(μ) ∩ L^p(μ)`. -/
theorem strongTypeExtensionLpCLM_apply_ae {ν' : Measure β} (hν' : ν' ≪ ν)
    (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Lp ℂ 2 μ, MemLp f p μ → eLpNorm (U f) q ν' ≤ ENNReal.ofReal C * eLpNorm f p μ)
    (f : Lp ℂ 2 μ) (hf : MemLp f p μ) :
    (strongTypeExtensionLpCLM hν' U hbound (hf.toLp f) : β → ℂ) =ᵐ[ν'] (U f : β → ℂ) := by
  have h2 : MemLp (hf.toLp f : α → ℂ) 2 μ := (Lp.memLp f).ae_eq hf.coeFn_toLp.symm
  let g : lpTwoSubmoduleC p μ := ⟨hf.toLp f, h2⟩
  have hg : lpTwoSubmoduleC.toL2 g = f := Lp.ext (h2.coeFn_toLp.trans hf.coeFn_toLp)
  have hcoe := strongTypeExtensionLpCLM_apply_coe_ae hν' U hp hC hbound g
  rwa [hg] at hcoe

/-- Bundled continuous `ℂ`-linear **Hausdorff–Young extension** `Lp ℂ p μ →L[ℂ] Lp ℂ p' ν` for
`1 ≤ p ≤ 2` and Hölder conjugate `p'`, agreeing with `U` on `L²(μ) ∩ L^p(μ)` and with operator
norm at most `M ^ (2 / p.toReal - 1)`. -/
def hausdorffYoungExtensionCLM (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p' ν :=
  strongTypeExtensionLpCLM Measure.AbsolutelyContinuous.rfl U
    (fun f hf ↦ eLpNorm_apply_le_of_l1_top_l2 (p' := p') U hU hM h1 hp₁ hp₂ f hf)

/-- Operator norm bound `‖hausdorffYoungExtensionCLM ...‖ ≤ M ^ (2 / p.toReal - 1)`. -/
theorem norm_hausdorffYoungExtensionCLM_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    ‖hausdorffYoungExtensionCLM (p' := p') U hU hM h1 hp₁ hp₂‖ ≤ M ^ (2 / p.toReal - 1) :=
  norm_strongTypeExtensionLpCLM_le Measure.AbsolutelyContinuous.rfl U
    (hp₂.trans_lt (by norm_num)).ne (Real.rpow_nonneg hM _)
    (fun f hf ↦ eLpNorm_apply_le_of_l1_top_l2 (p' := p') U hU hM h1 hp₁ hp₂ f hf)

/-- `hausdorffYoungExtensionCLM` agrees `ν`-a.e. with `U` on `L²(μ) ∩ L^p(μ)`. -/
theorem hausdorffYoungExtensionCLM_apply_ae (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (f : Lp ℂ 2 μ) (hf : MemLp f p μ) :
    (hausdorffYoungExtensionCLM (p' := p') U hU hM h1 hp₁ hp₂ (hf.toLp f) : β → ℂ) =ᵐ[ν]
      (U f : β → ℂ) :=
  strongTypeExtensionLpCLM_apply_ae Measure.AbsolutelyContinuous.rfl U
    (hp₂.trans_lt (by norm_num)).ne (Real.rpow_nonneg hM _)
    (fun f hf ↦ eLpNorm_apply_le_of_l1_top_l2 (p' := p') U hU hM h1 hp₁ hp₂ f hf) f hf

/-- **Adjoint `L¹ → L^∞` transfer**: if `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν` is a unitary `L²`
equivalence on a `σ`-finite source `(α, μ)` satisfying `‖U f‖_∞ ≤ M ‖f‖₁` for all integrable
`f ∈ L²(μ)`, then its inverse `U.symm` satisfies `‖U.symm g‖_∞ ≤ M ‖g‖₁` for every `g ∈ L²(ν)`
(vacuously when `g ∉ L¹(ν)`). -/
theorem eLpNorm_symm_top_le_of_l1_top [SigmaFinite μ] (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {M : ℝ}
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    (g : Lp ℂ 2 ν) :
    eLpNorm (U.symm g) ∞ μ ≤ ENNReal.ofReal M * eLpNorm g 1 ν := by
  refine (Lp.aestronglyMeasurable (U.symm g)).eLpNorm_top_le_of_forall_enorm_integral_mul_le
    fun s hs ↦ ?_
  have hs_l2 : MemLp s 2 μ := by
    have hmem2 : MemLp ((SimpleFunc.toLp s hs : Lp ℂ 1 μ) : α → ℂ) 2 μ :=
      Lp.simpleFunc.memLp_two ENNReal.one_ne_top (SimpleFunc.toLp s hs)
    exact hmem2.ae_eq hs.coeFn_toLp
  let sbar : α → ℂ := fun x ↦ conj (s x)
  have hsbar_l2 : MemLp sbar 2 μ := by
    rw [memLp_iff]
    exact (eLpNorm_star (f := (s : α → ℂ))).trans_lt hs_l2.eLpNorm_lt_top
  have hsbar_int : Integrable sbar μ := by
    rw [← memLp_one_iff_integrable, memLp_iff]
    exact (eLpNorm_star (f := (s : α → ℂ))).trans_lt hs.eLpNorm_lt_top
  let f : Lp ℂ 2 μ := hsbar_l2.toLp sbar
  have hf_int : Integrable f μ := hsbar_int.congr hsbar_l2.coeFn_toLp.symm
  have hpair : ∫ x, (U.symm g : α → ℂ) x * s x ∂μ =
      ∫ y, (g : β → ℂ) y * conj ((U f : β → ℂ) y) ∂ν := by
    have h1_int : ∫ x, (U.symm g : α → ℂ) x * s x ∂μ = ⟪f, U.symm g⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsbar_l2.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply]
      simp [sbar]
    have h2_int : ⟪f, U.symm g⟫_ℂ = ⟪U f, g⟫_ℂ := by
      rw [← U.inner_map_map f (U.symm g), LinearIsometryEquiv.apply_symm_apply]
    have h3_int : ⟪U f, g⟫_ℂ = ∫ y, (g : β → ℂ) y * conj ((U f : β → ℂ) y) ∂ν := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      exact RCLike.inner_apply _ _
    exact h1_int.trans (h2_int.trans h3_int)
  rw [hpair]
  calc ‖∫ y, (g : β → ℂ) y * conj ((U f : β → ℂ) y) ∂ν‖ₑ
      ≤ eLpNorm (g : β → ℂ) 1 ν * eLpNorm (fun y ↦ conj ((U f : β → ℂ) y)) ∞ ν :=
        TauCeti.enorm_integral_mul_le
    _ = eLpNorm (g : β → ℂ) 1 ν * eLpNorm (U f : β → ℂ) ∞ ν := by
        congr 1; exact eLpNorm_star
    _ ≤ eLpNorm (g : β → ℂ) 1 ν * (ENNReal.ofReal M * eLpNorm f 1 μ) :=
        mul_le_mul_right (h1 f hf_int) _
    _ = ENNReal.ofReal M * eLpNorm g 1 ν * eLpNorm s 1 μ := by
        have hfs : eLpNorm (f : α → ℂ) 1 μ = eLpNorm s 1 μ := by
          rw [eLpNorm_congr_ae hsbar_l2.coeFn_toLp]
          exact eLpNorm_star
        rw [hfs]; ring

end AbstractHausdorffYoung

/-! ### 3. Abstract Paley Inequality -/

section AbstractPaley

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Explicit constant in the abstract Paley inequality for `1 < p ≤ 2`:
`1` at `p = 2` and `(4 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)` for `1 < p < 2`. -/
@[expose] def paleyConst (p : ℝ) : ℝ :=
  if p = 2 then 1 else (4 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)

/-- Definitional unfolding of `paleyConst`. -/
theorem paleyConst_def (p : ℝ) :
    paleyConst p = if p = 2 then 1 else (4 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p) := rfl

/-- At `p = 2`, `paleyConst 2 = 1`. -/
@[simp, grind =]
theorem paleyConst_two : paleyConst 2 = 1 := by simp [paleyConst_def]

/-- `paleyConst p` is strictly positive for every `1 < p ≤ 2`. -/
theorem paleyConst_pos {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) : 0 < paleyConst p := by
  rw [paleyConst_def]
  split_ifs with hp
  · exact one_pos
  · have hp_lt : p < 2 := lt_of_le_of_ne hp₂ hp
    exact Real.rpow_pos_of_pos
      (add_pos (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))) _

/-- Nonnegativity of `paleyConst p` for `1 < p ≤ 2`. -/
theorem paleyConst_nonneg {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) : 0 ≤ paleyConst p :=
  (paleyConst_pos hp₁ hp₂).le

private theorem eLpNorm_paleyDiv_le_l2 (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (φ : β → ℝ)
    (hφm : AEMeasurable φ ν) (f : Lp ℂ 2 μ) :
    eLpNorm (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) 2
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) ≤
      eLpNorm (U f : β → ℂ) 2 ν := by
  have hw₂ : AEMeasurable (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2)) ν := (hφm.pow_const 2).ennreal_ofReal
  have hasm_ν : AEStronglyMeasurable (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) ν :=
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hφm).inv.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (U f))
  have hasm : AEStronglyMeasurable (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ)
      (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) :=
    hasm_ν.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hasm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable (U f))]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw₂ (hasm_ν.eNorm.pow_const 2)]
  refine lintegral_mono fun ξ ↦ ?_
  dsimp only [Pi.mul_apply]
  by_cases h0 : φ ξ = 0
  · simp [h0]
  · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc]
    have hinv : ENNReal.ofReal (φ ξ ^ 2) * ‖(φ ξ : ℂ)⁻¹‖ₑ ^ (2 : ℝ) = 1 := by
      rw [eNorm_inv (Complex.ofReal_ne_zero.2 h0), ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos (abs_pos.2 h0),
        show |φ ξ| ^ (2 : ℝ) = φ ξ ^ 2 by norm_cast; exact sq_abs _,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero h0)).ne'
          ENNReal.ofReal_ne_top]
    rw [hinv, one_mul]

private theorem memLp_paleyDiv (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (φ : β → ℝ)
    (hφm : AEMeasurable φ ν) (f : Lp ℂ 2 μ) :
    MemLp (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) 2
      (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) :=
  memLp_iff.2 ((eLpNorm_paleyDiv_le_l2 U φ hφm f).trans_lt (Lp.memLp (U f)).eLpNorm_lt_top)

/-- Helper weighted `L²` operator `f ↦ (U f) / φ` into `Lp ℂ 2 (ν.withDensity (φ²))`, zero where
`φ = 0`, contracting the `L²` norm by `‖U‖`. -/
private def paleyWeightedL2Op (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (φ : β → ℝ)
    (hφm : AEMeasurable φ ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_paleyDiv U φ hφm f).toLp (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ)
      map_add' := fun f g ↦ Lp.ext <| by
        have hadd : (U (f + g) : β → ℂ) =ᵐ[ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))]
            (U f : β → ℂ) + (U g : β → ℂ) := by
          rw [map_add]
          exact (withDensity_absolutelyContinuous _ _).ae_eq (Lp.coeFn_add _ _)
        filter_upwards [(memLp_paleyDiv U φ hφm (f + g)).coeFn_toLp,
          (memLp_paleyDiv U φ hφm f).coeFn_toLp, (memLp_paleyDiv U φ hφm g).coeFn_toLp,
          Lp.coeFn_add ((memLp_paleyDiv U φ hφm f).toLp _) ((memLp_paleyDiv U φ hφm g).toLp _),
          hadd] with ξ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        have hsmul : (U (c • f) : β → ℂ) =ᵐ[ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))]
            c • (U f : β → ℂ) := by
          rw [map_smul]
          exact (withDensity_absolutelyContinuous _ _).ae_eq (Lp.coeFn_smul c _)
        filter_upwards [(memLp_paleyDiv U φ hφm (c • f)).coeFn_toLp,
          (memLp_paleyDiv U φ hφm f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_paleyDiv U φ hφm f).toLp _), hsmul] with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    ‖U‖ fun f ↦ by
      change ‖(memLp_paleyDiv U φ hφm f).toLp _‖ ≤ ‖U‖ * ‖f‖
      rw [Lp.norm_toLp]
      calc (eLpNorm (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) 2
              (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2)))).toReal
          ≤ (eLpNorm (U f : β → ℂ) 2 ν).toReal :=
            ENNReal.toReal_mono (Lp.memLp (U f)).eLpNorm_lt_top.ne
              (eLpNorm_paleyDiv_le_l2 U φ hφm f)
        _ = ‖U f‖ := (Lp.norm_def (U f)).symm
        _ ≤ ‖U‖ * ‖f‖ := U.le_opNorm f

private theorem paleyWeightedL2Op_coeFn_ae (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (φ : β → ℝ)
    (hφm : AEMeasurable φ ν) (f : Lp ℂ 2 μ) :
    (paleyWeightedL2Op U φ hφm f : β → ℂ) =ᵐ[ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))]
      fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ :=
  (memLp_paleyDiv U φ hφm f).coeFn_toLp

private theorem norm_paleyWeightedL2Op_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (φ : β → ℝ)
    (hφm : AEMeasurable φ ν) :
    ‖paleyWeightedL2Op U φ hφm‖ ≤ ‖U‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg U) _

/-- Weak-(1,1) distribution bound for the weighted `L²` operator `paleyWeightedL2Op U φ hφm` when
`weakLevelSup ν φ 1 = ENNReal.ofReal M⁻¹`. -/
private theorem paleyWeightedL2Op_weakOneOne (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM_pos : 0 < M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {φ : β → ℝ} (hφm : AEMeasurable φ ν) (hφ0 : ∀ᵐ ξ ∂ν, 0 ≤ φ ξ)
    (hWφ : weakLevelSup ν φ 1 = ENNReal.ofReal M⁻¹) (g : Lp ℂ 2 μ) (s : ℝ≥0∞) :
    s ^ (1 : ℝ≥0∞).toReal *
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2)))
          {ξ | s < ‖paleyWeightedL2Op U φ hφm g ξ‖ₑ} ≤
      2 * ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ≥0∞).toReal ∂μ := by
  let ν₂ := ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))
  let T := paleyWeightedL2Op U φ hφm
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne s ⊤ with rfl | hs_top
  · have hempty : {ξ | (⊤ : ℝ≥0∞) < ‖T g ξ‖ₑ} = ∅ := by ext ξ; simp
    rw [hempty, measure_empty, mul_zero]; exact zero_le
  rcases eq_or_ne (∫⁻ x, ‖g x‖ₑ ∂μ) ⊤ with hg_top | hg_fin
  · rw [hg_top, ENNReal.mul_top two_ne_zero]; exact le_top
  have hg_int : Integrable g μ :=
    ⟨Lp.aestronglyMeasurable g, by simpa [hasFiniteIntegral_iff_eNorm] using hg_fin.lt_top⟩
  have hg_eLp1 : eLpNorm (g : α → ℂ) 1 μ = ∫⁻ x, ‖g x‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)
  rcases eq_or_ne (∫⁻ x, ‖g x‖ₑ ∂μ) 0 with hg0 | hg_pos
  · have hg_ae0 : (g : α → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff one_ne_zero).1 (hg_eLp1.trans hg0)
    have hg_eq0 : g = 0 := Lp.ext (hg_ae0.trans (Lp.coeFn_zero ℂ 2 μ).symm)
    have hTg0 : (T g : β → ℂ) =ᵐ[ν₂] 0 := by rw [hg_eq0, map_zero]; exact Lp.coeFn_zero _ _ _
    have hnull : ν₂ {ξ | s < ‖T g ξ‖ₑ} = 0 :=
      measure_mono_null (t := {ξ | (T g : β → ℂ) ξ ≠ 0})
        (fun ξ hξ ↦ by
          simp only [mem_ofPred_eq] at hξ ⊢
          intro h0; rw [h0, eNorm_zero] at hξ; exact not_lt_of_ge (zero_le (a := s)) hξ)
        (ae_iff.1 hTg0)
    rw [hnull, mul_zero]; exact zero_le
  set B : ℝ := (eLpNorm (g : α → ℂ) 1 μ).toReal
  have hB_pos : 0 < B := ENNReal.toReal_pos (hg_eLp1 ▸ hg_pos) (hg_eLp1 ▸ hg_fin)
  have hB_eq : ENNReal.ofReal B = ∫⁻ x, ‖g x‖ₑ ∂μ := by
    rw [← hg_eLp1]; exact ENNReal.ofReal_toReal (hg_eLp1 ▸ hg_fin)
  set sR : ℝ := s.toReal
  have hsR_pos : 0 < sR := ENNReal.toReal_pos hs0 hs_top
  have hsR_eq : ENNReal.ofReal sR = s := ENNReal.ofReal_toReal hs_top
  set w : ℝ := M * B / sR
  have hw_pos : 0 < w := div_pos (mul_pos hM_pos hB_pos) hsR_pos
  have hUg_bound : ∀ᵐ ξ ∂ν, ‖(U g : β → ℂ) ξ‖ₑ ≤ ENNReal.ofReal (M * B) := by
    have htop_le : eLpNormEssSup (U g : β → ℂ) ν ≤ ENNReal.ofReal (M * B) := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (U g)),
        ENNReal.ofReal_mul hM_pos.le, hB_eq, ← hg_eLp1]
      exact h1 g hg_int
    filter_upwards [ae_le_eLpNormEssSup (f := (U g : β → ℂ)) (μ := ν)] with ξ hξ
    exact hξ.trans htop_le
  have hsub : {ξ | s < ‖T g ξ‖ₑ} ≤ᵐ[ν₂] {ξ | φ ξ ≤ w} := by
    filter_upwards [paleyWeightedL2Op_coeFn_ae U φ hφm g,
      (withDensity_absolutelyContinuous _ _).ae_le hUg_bound,
      (withDensity_absolutelyContinuous _ _).ae_le hφ0] with ξ hTξ hUξ hφξ hlt
    change s < ‖(T g : β → ℂ) ξ‖ₑ at hlt
    rw [hTξ] at hlt
    by_cases hφ_eq0 : φ ξ = 0
    · rw [hφ_eq0]; exact hw_pos.le
    · have hφ_pos : 0 < φ ξ := lt_of_le_of_ne hφξ (Ne.symm hφ_eq0)
      rw [eNorm_mul, eNorm_inv (Complex.ofReal_ne_zero.2 hφ_pos.ne'), ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg hφ_pos.le] at hlt
      have hmul_lt : s * ENNReal.ofReal (φ ξ) < ‖(U g : β → ℂ) ξ‖ₑ := by
        have hne0 : ENNReal.ofReal (φ ξ) ≠ 0 := (ENNReal.ofReal_pos.2 hφ_pos).ne'
        calc s * ENNReal.ofReal (φ ξ)
            = ENNReal.ofReal (φ ξ) * s := mul_comm _ _
          _ < ENNReal.ofReal (φ ξ) * ((ENNReal.ofReal (φ ξ))⁻¹ * ‖(U g : β → ℂ) ξ‖ₑ) :=
              ENNReal.mul_lt_mul_right hne0 ENNReal.ofReal_ne_top hlt
          _ = ‖(U g : β → ℂ) ξ‖ₑ := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
      have hle_MB : ENNReal.ofReal (sR * φ ξ) ≤ ENNReal.ofReal (M * B) := by
        rw [ENNReal.ofReal_mul hsR_pos.le, hsR_eq]
        exact hmul_lt.le.trans hUξ
      have hreal : sR * φ ξ ≤ M * B :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM_pos.le hB_pos.le)).1 hle_MB
      exact (le_div_iff₀' hsR_pos).2 hreal
  have hmeas_w : ν₂ {ξ | φ ξ ≤ w} = ∫⁻ ξ in {ξ | φ ξ ≤ w}, ENNReal.ofReal (φ ξ ^ 2) ∂ν :=
    withDensity_apply₀ _ (hφm.nullMeasurable measurableSet_Iic)
  calc s * ν₂ {ξ | s < ‖T g ξ‖ₑ}
      ≤ s * ν₂ {ξ | φ ξ ≤ w} := mul_le_mul_right (measure_mono_ae hsub) s
    _ = s * ∫⁻ ξ in {ξ | φ ξ ≤ w}, ENNReal.ofReal (φ ξ ^ 2) ∂ν := by rw [hmeas_w]
    _ ≤ s * (2 * ENNReal.ofReal w * weakLevelSup ν φ 1) :=
        mul_le_mul_right (setLIntegral_sq_le_weakLevelSup hφm hφ0 hw_pos) s
    _ = 2 * ∫⁻ x, ‖g x‖ₑ ∂μ := by
        rw [hWφ, ← hsR_eq, ← hB_eq]
        calc ENNReal.ofReal sR * (2 * ENNReal.ofReal w * ENNReal.ofReal M⁻¹)
            = 2 * (ENNReal.ofReal sR * ENNReal.ofReal w * ENNReal.ofReal M⁻¹) := by ring
          _ = 2 * ENNReal.ofReal B := by
              rw [← ENNReal.ofReal_mul hsR_pos.le,
                ← ENNReal.ofReal_mul (mul_nonneg hsR_pos.le hw_pos.le)]
              congr 2
              dsimp [w]; field_simp [hsR_pos.ne', hM_pos.ne']

/-- Marcinkiewicz interpolation constant simplification for `paleyWeightedL2Op`. -/
private theorem paley_marcinkiewicz_const_le {p : ℝ} (hp₁ : 1 < p) (hp_lt : p < 2)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} (hT_norm : ‖T‖ ≤ 1) :
    (ENNReal.ofReal ((ENNReal.ofReal p).toReal /
          ((ENNReal.ofReal p).toReal - (1 : ℝ≥0∞).toReal)) *
        (2 ^ (1 : ℝ≥0∞).toReal * 2) +
      ENNReal.ofReal ((ENNReal.ofReal p).toReal /
          ((2 : ℝ≥0∞).toReal - (ENNReal.ofReal p).toReal)) *
        (2 ^ (2 : ℝ≥0∞).toReal * ‖T‖ₑ ^ (2 : ℝ≥0∞).toReal)) ^
      (1 / (ENNReal.ofReal p).toReal) ≤
    ENNReal.ofReal (paleyConst p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have h2p : 0 < 2 - p := sub_pos.2 hp_lt
  simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.rpow_one]
  have hT_enorm : ‖T‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hT_norm
  have hT2 : ‖T‖ₑ ^ (2 : ℝ) ≤ 1 := (ENNReal.rpow_le_rpow hT_enorm zero_le_two).trans_eq
    (ENNReal.one_rpow 2)
  have h4 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by norm_cast
  have hterm1_nn : 0 ≤ 4 * p / (p - 1) := div_nonneg (by linarith) (by linarith)
  have hterm2_nn : 0 ≤ 4 * p / (2 - p) := div_nonneg (by linarith) (by linarith)
  have hinner :
      ENNReal.ofReal (p / (p - 1)) * (2 * 2) +
        ENNReal.ofReal (p / (2 - p)) * ((2 : ℝ≥0∞) ^ (2 : ℝ) * ‖T‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (4 * p / (p - 1) + 4 * p / (2 - p)) := by
    rw [h4, ENNReal.ofReal_add hterm1_nn hterm2_nn]
    refine add_le_add ?_ ?_
    · rw [show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (div_nonneg hp0.le (by linarith))]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · calc ENNReal.ofReal (p / (2 - p)) * (4 * ‖T‖ₑ ^ (2 : ℝ))
          ≤ ENNReal.ofReal (p / (2 - p)) * (4 * 1) :=
            mul_le_mul_right (mul_le_mul_right hT2 4) _
        _ = ENNReal.ofReal (4 * p / (2 - p)) := by
            rw [mul_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
              ← ENNReal.ofReal_mul (div_nonneg hp0.le h2p.le)]
            exact congrArg ENNReal.ofReal (by ring)
  refine (ENNReal.rpow_le_rpow hinner (one_div_nonneg.2 hp0.le)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (add_nonneg hterm1_nn hterm2_nn) (one_div_nonneg.2 hp0.le),
    paleyConst_def, ite_eq_right hp_lt.ne]

/-- Scaling identity relating `eLpNorm (paleyWeightedL2Op U (c * ψ)) p (ν.withDensity ((c * ψ)²))`
to `eLpNorm (U f) p (ν.withDensity (ψ ^ (2 - p)))`. -/
private theorem eLpNorm_paleyWeightedL2Op_const_mul (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    {p c : ℝ} (hp0 : 0 < p) (hp_lt : p < 2) (hc_pos : 0 < c) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (f : Lp ℂ 2 μ) :
    eLpNorm (paleyWeightedL2Op U (fun ξ ↦ c * ψ ξ) (hψm.const_mul c) f) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal ((c * ψ ξ) ^ 2))) =
      ENNReal.ofReal (c ^ ((2 - p) / p)) *
        eLpNorm (U f) (ENNReal.ofReal p)
          (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)))) := by
  let φ : β → ℝ := fun ξ ↦ c * ψ ξ
  have hφm : AEMeasurable φ ν := hψm.const_mul c
  have h2p : 0 < 2 - p := sub_pos.2 hp_lt
  have hw₂ : AEMeasurable (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2)) ν := (hφm.pow_const 2).ennreal_ofReal
  have hw_ψ : AEMeasurable (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))) ν :=
    (hψm.pow_const (2 - p)).ennreal_ofReal
  have hasm_T : AEStronglyMeasurable (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) ν :=
    ((Complex.continuous_ofReal.measurable.comp_aemeasurable hφm).inv.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (U f))
  have hT_eq_eLp : eLpNorm (paleyWeightedL2Op U φ hφm f) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) =
      eLpNorm (fun ξ ↦ ((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))) :=
    eLpNorm_congr_ae (paleyWeightedL2Op_coeFn_ae U φ hφm f)
  rw [hT_eq_eLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      (hasm_T.mono_ac (withDensity_absolutelyContinuous _ _)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      ((Lp.aestronglyMeasurable (U f)).mono_ac (withDensity_absolutelyContinuous _ _))]
  simp only [ENNReal.toReal_ofReal hp0.le]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw₂ (hasm_T.eNorm.pow_const p),
    lintegral_withDensity_eq_lintegral_mul₀ hw_ψ
      ((Lp.aestronglyMeasurable (U f)).eNorm.pow_const p)]
  simp only [Pi.mul_apply]
  have hint_eq : ∫⁻ ξ, ENNReal.ofReal (φ ξ ^ 2) *
      ‖((φ ξ : ℂ)⁻¹) * (U f : β → ℂ) ξ‖ₑ ^ p ∂ν =
      ENNReal.ofReal (c ^ (2 - p)) *
        ∫⁻ ξ, ENNReal.ofReal (ψ ξ ^ (2 - p)) * ‖(U f : β → ℂ) ξ‖ₑ ^ p ∂ν := by
    have hm_rhs : AEMeasurable (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)) * ‖(U f : β → ℂ) ξ‖ₑ ^ p)
        ν := hw_ψ.mul ((Lp.aestronglyMeasurable (U f)).eNorm.pow_const p)
    rw [← lintegral_const_mul'' (ENNReal.ofReal (c ^ (2 - p))) hm_rhs]
    refine lintegral_congr_ae ?_
    filter_upwards [hψ0] with ξ hξ0
    by_cases hψ_eq0 : ψ ξ = 0
    · simp [φ, hψ_eq0, Real.zero_rpow h2p.ne']
    · have hψ_pos : 0 < ψ ξ := lt_of_le_of_ne hξ0 (Ne.symm hψ_eq0)
      have hφ_pos : 0 < φ ξ := mul_pos hc_pos hψ_pos
      rw [eNorm_mul, eNorm_inv (Complex.ofReal_ne_zero.2 hφ_pos.ne'), ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos hφ_pos,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hφ_pos p),
        ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _)]
      congr 1
      rw [← Real.rpow_neg hφ_pos.le, show φ ξ ^ 2 = φ ξ ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hφ_pos, ← sub_eq_add_neg,
        show φ ξ = c * ψ ξ from rfl, Real.mul_rpow hc_pos.le hψ_pos.le]
  rw [hint_eq, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc_pos (2 - p)),
    ← Real.rpow_mul hc_pos.le, mul_one_div]

/-- **Abstract Paley inequality** on `L²(μ) ∩ L^p(μ)` for `1 < p ≤ 2` and any `ν`-a.e. nonnegative
measurable weight `ψ` with `weakLevelSup ν ψ 1 < ⊤`:
`eLpNorm (U f) p (ν.withDensity (ψ ^ (2 - p)))` is bounded by
`paleyConst p * M ^ ((2 - p) / p) * (weakLevelSup ν ψ 1) ^ ((2 - p) / p) * eLpNorm f p μ`. -/
theorem eLpNorm_paley_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (U f) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)))) ≤
      ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) *
        (weakLevelSup ν ψ 1) ^ ((2 - p) / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  rcases eq_or_lt_of_le hp₂ with rfl | hp_lt
  · simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, paleyConst_two, zero_div, mul_one,
      ENNReal.rpow_zero, one_mul, ENNReal.ofReal_ofNat]
    have h1_fn : (fun _ : β ↦ (1 : ℝ≥0∞)) = 1 := rfl
    rw [h1_fn, withDensity_one]
    have h1_nn : ‖U‖ ≤ (1 : ℝ≥0) := by simpa using hU
    simpa using U.eLpNorm_apply_le_of_norm_le h1_nn f
  have h2p : 0 < 2 - p := sub_pos.2 hp_lt
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp₁.le
    have hp_le2 : ENNReal.ofReal p ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂
    have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p).conjExponent :=
      ENNReal.HolderConjugate.conjExponent hp_ge1
    have hhy := eLpNorm_apply_le_of_l1_top_l2 (p' := (ENNReal.ofReal p).conjExponent)
      U hU le_rfl h1 hp_ge1 hp_le2 f hf
    have hexp_pos : 0 < 2 / (ENNReal.ofReal p).toReal - 1 := by
      rw [ENNReal.toReal_ofReal hp0.le]
      have : 1 < 2 / p := (one_lt_div hp0).2 hp_lt
      linarith
    rw [Real.zero_rpow hexp_pos.ne', ENNReal.ofReal_zero, zero_mul] at hhy
    have hUf0 : (U f : β → ℂ) =ᵐ[ν] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.HolderConjugate.ne_zero (ENNReal.ofReal p).conjExponent
        (ENNReal.ofReal p))).1 (nonpos_iff_eq_zero.1 hhy)
    rw [eLpNorm_congr_ae ((withDensity_absolutelyContinuous _ _).ae_eq hUf0)]
    simp
  rcases eq_or_lt_of_le (zero_le (a := weakLevelSup ν ψ 1)) with hW0 | hW_pos
  · have hψ_ae0 : ∀ᵐ ξ ∂ν, ψ ξ = 0 := by
      have hn : ∀ n : ℕ, ν {ξ | 1 / ((n : ℝ) + 1) ≤ ψ ξ} = 0 := fun n ↦ by
        have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hle := mul_meas_rpow_le_weakLevelSup_of_pos (ν := ν) (ψ := ψ) one_pos ht
        rw [← hW0, ENNReal.rpow_one, nonpos_iff_eq_zero, mul_eq_zero] at hle
        exact hle.resolve_left (ENNReal.ofReal_pos.2 ht).ne'
      have hall : ∀ᵐ ξ ∂ν, ∀ n : ℕ, ψ ξ < 1 / ((n : ℝ) + 1) :=
        ae_all_iff.2 fun n ↦ by
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hn n)] with ξ hξ
          exact lt_of_not_ge hξ
      filter_upwards [hψ0, hall] with ξ h0 hallξ
      refine le_antisymm ?_ h0
      by_contra! hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      linarith [hallξ n]
    have hw_ae0 : (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))) =ᵐ[ν] 0 :=
      hψ_ae0.mono fun ξ hξ ↦ by simp [hξ, Real.zero_rpow h2p.ne']
    rw [withDensity_congr_ae hw_ae0, withDensity_zero]
    simp
  set W : ℝ := (weakLevelSup ν ψ 1).toReal
  have hW_real_pos : 0 < W := ENNReal.toReal_pos hW_pos.ne' hψ_fin.ne
  have hW_eq : ENNReal.ofReal W = weakLevelSup ν ψ 1 := ENNReal.ofReal_toReal hψ_fin.ne
  set c : ℝ := (M * W)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (mul_pos hM_pos hW_real_pos)
  let φ : β → ℝ := fun ξ ↦ c * ψ ξ
  have hφm : AEMeasurable φ ν := hψm.const_mul c
  have hφ0 : ∀ᵐ ξ ∂ν, 0 ≤ φ ξ := hψ0.mono fun ξ hξ ↦ mul_nonneg hc_pos.le hξ
  have hWφ : weakLevelSup ν φ 1 = ENNReal.ofReal M⁻¹ := by
    rw [weakLevelSup_const_mul ν ψ hc_pos 1, ← hW_eq, ← ENNReal.ofReal_mul hc_pos.le]
    congr 1; dsimp [c]; field_simp [hM_pos.ne', hW_real_pos.ne']
  let ν₂ := ν.withDensity (fun ξ ↦ ENNReal.ofReal (φ ξ ^ 2))
  let T := paleyWeightedL2Op U φ hφm
  have hT_norm : ‖T‖ ≤ 1 := (norm_paleyWeightedL2Op_le U φ hφm).trans hU
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp₁
  have hp_lt2 : ENNReal.ofReal p < 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 hp_lt
  have hmarc := T.eLpNorm_le_of_rpow_mul_meas_lt_le one_pos hp_gt1 hp_lt2 ENNReal.ofNat_ne_top
    (paleyWeightedL2Op_weakOneOne U hM_pos h1 hφm hφ0 hWφ) f
  have hTf_bound : eLpNorm (T f) (ENNReal.ofReal p) ν₂ ≤
      ENNReal.ofReal (paleyConst p) * eLpNorm f (ENNReal.ofReal p) μ :=
    hmarc.trans (mul_le_mul_left (paley_marcinkiewicz_const_le hp₁ hp_lt hT_norm) _)
  rw [eLpNorm_paleyWeightedL2Op_const_mul U hp0 hp_lt hc_pos hψm hψ0 f] at hTf_bound
  have hc_pow_pos : 0 < c ^ ((2 - p) / p) := Real.rpow_pos_of_pos hc_pos _
  have hc_inv : (ENNReal.ofReal (c ^ ((2 - p) / p)))⁻¹ =
      ENNReal.ofReal (M ^ ((2 - p) / p)) * (weakLevelSup ν ψ 1) ^ ((2 - p) / p) := by
    rw [← ENNReal.ofReal_inv_of_pos hc_pow_pos, ← hW_eq,
      ENNReal.ofReal_rpow_of_pos hW_real_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_pos.le _)]
    congr 1
    rw [← Real.inv_rpow hc_pos.le, show c⁻¹ = M * W by dsimp [c]; exact inv_inv _,
      Real.mul_rpow hM_pos.le hW_real_pos.le]
  calc eLpNorm (U f) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))))
      = (ENNReal.ofReal (c ^ ((2 - p) / p)))⁻¹ *
          (ENNReal.ofReal (c ^ ((2 - p) / p)) *
            eLpNorm (U f) (ENNReal.ofReal p)
              (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))))) := by
        rw [← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pow_pos).ne' ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ (ENNReal.ofReal (c ^ ((2 - p) / p)))⁻¹ *
          (ENNReal.ofReal (paleyConst p) * eLpNorm f (ENNReal.ofReal p) μ) :=
        mul_le_mul_right hTf_bound _
    _ = ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) *
          (weakLevelSup ν ψ 1) ^ ((2 - p) / p) * eLpNorm f (ENNReal.ofReal p) μ := by
        rw [hc_inv, ENNReal.ofReal_mul (paleyConst_nonneg hp₁ hp₂)]
        ring

private theorem eLpNorm_paley_le_ofReal (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (U f) (ENNReal.ofReal p)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)))) ≤
      ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p) *
        (weakLevelSup ν ψ 1).toReal ^ ((2 - p) / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have h2pp : 0 ≤ (2 - p) / p := div_nonneg (sub_nonneg.2 hp₂) hp0.le
  refine (eLpNorm_paley_le U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin f hf).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (paleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _)),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h2pp, ENNReal.ofReal_toReal hψ_fin.ne]

/-- Bundled continuous `ℂ`-linear **Paley extension**
`Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal p) (ν.withDensity (ψ ^ (2 - p)))`
for `1 < p ≤ 2`, agreeing with `U` on `L²(μ) ∩ L^p(μ)` and with operator norm bounded by
`paleyConst p * M ^ ((2 - p) / p) * (weakLevelSup ν ψ 1).toReal ^ ((2 - p) / p)`. -/
def paleyExtensionCLM (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (hψ_fin : weakLevelSup ν ψ 1 < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)))) :=
  strongTypeExtensionLpCLM (withDensity_absolutelyContinuous _ _) U
    (eLpNorm_paley_le_ofReal U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin)

/-- Operator norm bound for `paleyExtensionCLM`. -/
theorem norm_paleyExtensionCLM_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (hψ_fin : weakLevelSup ν ψ 1 < ⊤) :
    ‖paleyExtensionCLM U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin‖ ≤
      paleyConst p * M ^ ((2 - p) / p) * (weakLevelSup ν ψ 1).toReal ^ ((2 - p) / p) :=
  norm_strongTypeExtensionLpCLM_le (withDensity_absolutelyContinuous _ _) U ENNReal.ofReal_ne_top
    (mul_nonneg (mul_nonneg (paleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (eLpNorm_paley_le_ofReal U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin)

/-- `paleyExtensionCLM` agrees `ν.withDensity (ψ ^ (2 - p))`-a.e. with `U` on `L²(μ) ∩ L^p(μ)`. -/
theorem paleyExtensionCLM_apply_ae (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp₁ : 1 < p) (hp₂ : p ≤ 2) {ψ : β → ℝ}
    (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ) (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (paleyExtensionCLM U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin (hf.toLp f) : β → ℂ) =ᵐ[
      ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p)))] (U f : β → ℂ) :=
  strongTypeExtensionLpCLM_apply_ae (withDensity_absolutelyContinuous _ _) U ENNReal.ofReal_ne_top
    (mul_nonneg (mul_nonneg (paleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (eLpNorm_paley_le_ofReal U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin) f hf

end AbstractPaley

end MeasureTheory
