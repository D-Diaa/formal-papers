/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.GeneralizedPaley.Basic
public import PaperLib.Analysis.Interpolation.FixedSourceWeighted

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Abstract Hausdorff–Young–Paley Inequality and A Priori Hörmander Multiplier Estimate

Weighted Hausdorff–Young–Paley interpolation and the a priori `L² ∩ L^p` Hörmander `L^p → L^q`
spectral multiplier estimate for an arbitrary unitary `L²` transform `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν`
(or `L²`-contractive operator `U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν`) satisfying an `L¹ → L^∞` dispersive
bound `‖U f‖_∞ ≤ M ‖f‖₁`.

## Main declarations

* `MeasureTheory.hausdorffYoungPaleyConst`, `MeasureTheory.eLpNorm_hausdorffYoungPaley_le`,
  `MeasureTheory.hausdorffYoungPaleyExtensionCLM`,
  `MeasureTheory.norm_hausdorffYoungPaleyExtensionCLM_le`,
  `MeasureTheory.hausdorffYoungPaleyExtensionCLM_apply_ae`: abstract Hausdorff–Young–Paley
  inequality and bundled continuous linear extension for `1 < p ≤ 2`, `p ≤ b ≤ p / (p - 1)`, and
  `ν`-a.e. nonnegative `ψ` with `weakLevelSup ν ψ 1 < ⊤`.
* `MeasureTheory.hormanderMultiplierConst`, `MeasureTheory.eLpNorm_multiplier_le_of_l2_symbol`:
  abstract Hörmander `L^p → L^q` multiplier estimate (`1 < p ≤ 2 ≤ q < ∞`) on `L²(μ) ∩ L^p(μ)`
  for any `AEStronglyMeasurable` symbol `h : β → ℂ` with
  `weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory

/-! ### 1. Abstract Hausdorff–Young–Paley Inequality -/

section HausdorffYoungPaley

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Explicit constant in the abstract Hausdorff–Young–Paley inequality for `1 < p ≤ 2` and
`p ≤ b ≤ p / (p - 1)`: equals `paleyConst p ^ (1 - paleyHausdorffYoungTheta p b)`. -/
@[expose] def hausdorffYoungPaleyConst (p b : ℝ) : ℝ :=
  paleyConst p ^ (1 - paleyHausdorffYoungTheta p b)

/-- Definitional unfolding of `hausdorffYoungPaleyConst`. -/
theorem hausdorffYoungPaleyConst_def (p b : ℝ) :
    hausdorffYoungPaleyConst p b = paleyConst p ^ (1 - paleyHausdorffYoungTheta p b) := rfl

/-- Positivity of `hausdorffYoungPaleyConst p b` for `1 < p ≤ 2`. -/
theorem hausdorffYoungPaleyConst_pos {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    0 < hausdorffYoungPaleyConst p b :=
  Real.rpow_pos_of_pos (paleyConst_pos hp₁ hp₂) _

/-- Nonnegativity of `hausdorffYoungPaleyConst p b` for `1 < p ≤ 2`. -/
theorem hausdorffYoungPaleyConst_nonneg {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) :
    0 ≤ hausdorffYoungPaleyConst p b :=
  (hausdorffYoungPaleyConst_pos hp₁ hp₂).le

/-- **Abstract Hausdorff–Young–Paley inequality** on `L²(μ) ∩ L^p(μ)`:
for `1 < p ≤ 2`, `p ≤ b ≤ p / (p - 1)`, and `ν`-a.e. nonnegative measurable `ψ` with
`weakLevelSup ν ψ 1 < ⊤`, `eLpNorm (U f) b (ν.withDensity (ψ ^ (b * (1 / b - (p - 1) / p))))` is
bounded by `hausdorffYoungPaleyConst p b * M ^ (2 / p - 1)` times
`(weakLevelSup ν ψ 1) ^ (1 / b - (p - 1) / p) * eLpNorm f p μ`. -/
theorem eLpNorm_hausdorffYoungPaley_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1))
    {ψ : β → ℝ} (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ)
    (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (U f) (ENNReal.ofReal b)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p))))) ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst p b * M ^ (2 / p - 1)) *
        (weakLevelSup ν ψ 1) ^ (1 / b - (p - 1) / p) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp₁
  have hp'_pos : 0 < p / (p - 1) := div_pos hp0 hp1_pos
  have hb0 : 0 < b := hp0.trans_le hpb
  set θ := paleyHausdorffYoungTheta p b
  have hθ : θ ∈ Icc 0 1 := paleyHausdorffYoungTheta_mem_Icc hp₁ hp₂ hpb hbp'
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have hb_eq : 1 / b = (1 - θ) / p + θ / (p / (p - 1)) :=
    one_div_eq_paleyHausdorffYoungTheta hp₁ hp₂ hpb hbp'
  obtain ⟨hw_exp, hW_exp⟩ := paleyHausdorffYoung_weight_exp_eq hp₁ hp₂ hpb hbp'
  let ω₀ : β → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (2 - p))
  have hw₀ : AEMeasurable ω₀ ν := (hψm.pow_const (2 - p)).ennreal_ofReal
  have hw₁ : AEMeasurable (1 : β → ℝ≥0∞) ν := measurable_const.aemeasurable
  have hSW_ae :
      (fun ξ ↦ ω₀ ξ ^ (b * (1 - θ) / p) * (1 : β → ℝ≥0∞) ξ ^ (b * θ / (p / (p - 1)))) =ᵐ[ν]
      fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p))) := by
    filter_upwards [hψ0] with ξ hξ0
    dsimp [ω₀]
    rw [ENNReal.one_rpow, mul_one]
    have hcoeff_nn : 0 ≤ b * (1 - θ) / p := div_nonneg (mul_nonneg hb0.le h1θ) hp0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hξ0 _) hcoeff_nn,
      ← Real.rpow_mul hξ0, hw_exp]
  have hinterp := eLpNorm_withDensity_weighted_le hp0 hp'_pos hθ hb_eq hw₀ hw₁
    (Lp.aestronglyMeasurable (U f))
  rw [withDensity_congr_ae hSW_ae, withDensity_one] at hinterp
  have hb₀ := eLpNorm_paley_le U hU hM h1 hp₁ hp₂ hψm hψ0 hψ_fin f hf
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp₁.le
  have hp_le2 : ENNReal.ofReal p ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp₂
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos hp'_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp0.le) (inv_nonneg.2 hp'_pos.le)]
    have hsum : p⁻¹ + (p / (p - 1))⁻¹ = 1 := by field_simp [hp0.ne', hp1_pos.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have hb₁ : eLpNorm (U f) (ENNReal.ofReal (p / (p - 1))) ν ≤
      ENNReal.ofReal (M ^ (2 / p - 1)) * eLpNorm f (ENNReal.ofReal p) μ := by
    have hhy := eLpNorm_apply_le_of_l1_top_l2 (p := ENNReal.ofReal p)
      (p' := ENNReal.ofReal (p / (p - 1))) U hU hM h1 hp_ge1 hp_le2 f hf
    rwa [ENNReal.toReal_ofReal hp0.le] at hhy
  have hM_exp : ((2 - p) / p) * (1 - θ) + (2 / p - 1) * θ = 2 / p - 1 := by
    have : (2 - p) / p = 2 / p - 1 := by field_simp [hp0.ne']
    rw [this]; ring
  calc eLpNorm (U f) (ENNReal.ofReal b)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p)))))
      ≤ eLpNorm (U f) (ENNReal.ofReal p) (ν.withDensity ω₀) ^ (1 - θ) *
          eLpNorm (U f) (ENNReal.ofReal (p / (p - 1))) ν ^ θ := hinterp
    _ ≤ (ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) *
          (weakLevelSup ν ψ 1) ^ ((2 - p) / p) * eLpNorm f (ENNReal.ofReal p) μ) ^ (1 - θ) *
          (ENNReal.ofReal (M ^ (2 / p - 1)) * eLpNorm f (ENNReal.ofReal p) μ) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hb₀ h1θ) (ENNReal.rpow_le_rpow hb₁ hθ.1)
    _ = ENNReal.ofReal (hausdorffYoungPaleyConst p b * M ^ (2 / p - 1)) *
          (weakLevelSup ν ψ 1) ^ (1 / b - (p - 1) / p) * eLpNorm f (ENNReal.ofReal p) μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ h1θ,
          ENNReal.mul_rpow_of_nonneg _ _ hθ.1, ← ENNReal.rpow_mul, hW_exp]
        have hM_eq : ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) ^ (1 - θ) *
            ENNReal.ofReal (M ^ (2 / p - 1)) ^ θ =
            ENNReal.ofReal (hausdorffYoungPaleyConst p b * M ^ (2 / p - 1)) := by
          rw [ENNReal.ofReal_mul (paleyConst_nonneg hp₁ hp₂),
            ENNReal.mul_rpow_of_nonneg _ _ h1θ,
            ENNReal.ofReal_rpow_of_nonneg (paleyConst_nonneg hp₁ hp₂) h1θ,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM _) h1θ,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM _) hθ.1,
            mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hM _) _),
            ← Real.rpow_mul hM, ← Real.rpow_mul hM]
          have hadd_M : M ^ (((2 - p) / p) * (1 - θ)) * M ^ ((2 / p - 1) * θ) =
              M ^ (2 / p - 1) := by
            rcases eq_or_lt_of_le hM with rfl | hM_pos
            · have h2p_ge : 0 ≤ 2 / p - 1 := by
                have : 1 ≤ 2 / p := (one_le_div hp0).2 hp₂
                linarith
              rcases h2p_ge.eq_or_lt with h0 | hpos
              · have hp_eq2 : p = 2 := by
                  have : 2 / p = 1 := by linarith
                  exact ((div_eq_one_iff_eq hp0.ne').1 this).symm
                subst hp_eq2
                simp [θ, paleyHausdorffYoungTheta_def]
              · have h1_eq : (2 - p) / p = 2 / p - 1 := by field_simp [hp0.ne']
                rw [Real.zero_rpow hpos.ne']
                rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ0
                · rw [← hθ0, sub_zero, mul_one, h1_eq, Real.zero_rpow hpos.ne', zero_mul]
                · rw [Real.zero_rpow (mul_pos hpos hθ0).ne', mul_zero]
            · rw [← Real.rpow_add hM_pos, hM_exp]
          rw [hadd_M, hausdorffYoungPaleyConst_def,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (paleyConst_nonneg hp₁ hp₂) _)]
        have hf_eq : eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ) *
            eLpNorm f (ENNReal.ofReal p) μ ^ θ = eLpNorm f (ENNReal.ofReal p) μ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ.1, sub_add_cancel, ENNReal.rpow_one]
        calc (ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) ^ (1 - θ) *
                weakLevelSup ν ψ 1 ^ (1 / b - (p - 1) / p) *
                eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ)) *
              (ENNReal.ofReal (M ^ (2 / p - 1)) ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ θ)
            = (ENNReal.ofReal (paleyConst p * M ^ ((2 - p) / p)) ^ (1 - θ) *
                ENNReal.ofReal (M ^ (2 / p - 1)) ^ θ) *
                weakLevelSup ν ψ 1 ^ (1 / b - (p - 1) / p) *
                (eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ) *
                  eLpNorm f (ENNReal.ofReal p) μ ^ θ) := by ring
          _ = ENNReal.ofReal (hausdorffYoungPaleyConst p b * M ^ (2 / p - 1)) *
                weakLevelSup ν ψ 1 ^ (1 / b - (p - 1) / p) *
                eLpNorm f (ENNReal.ofReal p) μ := by rw [hM_eq, hf_eq]

private theorem eLpNorm_hausdorffYoungPaley_le_ofReal (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p b : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1))
    {ψ : β → ℝ} (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ)
    (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (U f) (ENNReal.ofReal b)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p))))) ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst p b * M ^ (2 / p - 1) *
        (weakLevelSup ν ψ 1).toReal ^ (1 / b - (p - 1) / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hb0 : 0 < b := hp0.trans_le hpb
  have hexp_nn : 0 ≤ 1 / b - (p - 1) / p := by
    have h := one_div_le_one_div_of_le hb0 hbp'
    rw [one_div_div] at h
    linarith
  refine (eLpNorm_hausdorffYoungPaley_le U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin f hf).trans_eq
    ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂)
      (Real.rpow_nonneg hM _)),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn, ENNReal.ofReal_toReal hψ_fin.ne]

/-- Bundled continuous `ℂ`-linear **Hausdorff–Young–Paley extension**
`Lp ℂ (ENNReal.ofReal p) μ →L[ℂ] Lp ℂ (ENNReal.ofReal b) (ν.withDensity ...)`
for `1 < p ≤ 2` and `p ≤ b ≤ p / (p - 1)`. -/
def hausdorffYoungPaleyExtensionCLM (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p b : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1))
    {ψ : β → ℝ} (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ)
    (hψ_fin : weakLevelSup ν ψ 1 < ⊤) :
    Lp ℂ (ENNReal.ofReal p) μ →L[ℂ]
      Lp ℂ (ENNReal.ofReal b)
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p))))) :=
  strongTypeExtensionLpCLM (withDensity_absolutelyContinuous _ _) U
    (eLpNorm_hausdorffYoungPaley_le_ofReal U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin)

/-- Operator norm bound for `hausdorffYoungPaleyExtensionCLM`. -/
theorem norm_hausdorffYoungPaleyExtensionCLM_le (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p b : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1))
    {ψ : β → ℝ} (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ)
    (hψ_fin : weakLevelSup ν ψ 1 < ⊤) :
    ‖hausdorffYoungPaleyExtensionCLM U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin‖ ≤
      hausdorffYoungPaleyConst p b * M ^ (2 / p - 1) *
        (weakLevelSup ν ψ 1).toReal ^ (1 / b - (p - 1) / p) :=
  norm_strongTypeExtensionLpCLM_le (withDensity_absolutelyContinuous _ _) U ENNReal.ofReal_ne_top
    (mul_nonneg (mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (eLpNorm_hausdorffYoungPaley_le_ofReal U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin)

/-- `hausdorffYoungPaleyExtensionCLM` agrees weighted-a.e. with `U` on `L²(μ) ∩ L^p(μ)`. -/
theorem hausdorffYoungPaleyExtensionCLM_apply_ae (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p b : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal b)]
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hpb : p ≤ b) (hbp' : b ≤ p / (p - 1))
    {ψ : β → ℝ} (hψm : AEMeasurable ψ ν) (hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ)
    (hψ_fin : weakLevelSup ν ψ 1 < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (hausdorffYoungPaleyExtensionCLM U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin (hf.toLp f) :
      β → ℂ) =ᵐ[ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (b * (1 / b - (p - 1) / p))))]
      (U f : β → ℂ) :=
  strongTypeExtensionLpCLM_apply_ae (withDensity_absolutelyContinuous _ _) U ENNReal.ofReal_ne_top
    (mul_nonneg (mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    (eLpNorm_hausdorffYoungPaley_le_ofReal U hU hM h1 hp₁ hp₂ hpb hbp' hψm hψ0 hψ_fin) f hf

end HausdorffYoungPaley

/-! ### 2. Abstract Hörmander `L^p → L^q` A Priori Multiplier Estimate -/

section HormanderApriori

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- Explicit constant in the abstract Hörmander `L^p → L^q` multiplier theorem for
`1 < p ≤ 2 ≤ q < ∞` and dispersive constant `M ≥ 0`:
- `1` when `p = 2` and `q = 2`;
- `hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 * (1 / p - 1 / q))` when `p ≤ q / (q - 1)`;
- `hausdorffYoungPaleyConst (q / (q - 1)) p * M ^ (2 * (1 / p - 1 / q))` otherwise
  (duality branch `q / (q - 1) < p`). -/
@[expose] def hormanderMultiplierConst (p q M : ℝ) : ℝ :=
  if p = 2 ∧ q = 2 then 1
  else if p ≤ q / (q - 1) then
    hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 * (1 / p - 1 / q))
  else
    hausdorffYoungPaleyConst (q / (q - 1)) p * M ^ (2 * (1 / p - 1 / q))

/-- Definitional unfolding of `hormanderMultiplierConst`. -/
theorem hormanderMultiplierConst_def (p q M : ℝ) :
    hormanderMultiplierConst p q M =
      if p = 2 ∧ q = 2 then 1
      else if p ≤ q / (q - 1) then
        hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 * (1 / p - 1 / q))
      else
        hausdorffYoungPaleyConst (q / (q - 1)) p * M ^ (2 * (1 / p - 1 / q)) := rfl

/-- Nonnegativity of `hormanderMultiplierConst p q M` for `1 < p ≤ 2 ≤ q` and `0 ≤ M`. -/
theorem hormanderMultiplierConst_nonneg {p q M : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q)
    (hM : 0 ≤ M) : 0 ≤ hormanderMultiplierConst p q M := by
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq'₁ : 1 < q / (q - 1) := by rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q / (q - 1) ≤ 2 := by rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  rw [hormanderMultiplierConst_def]
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (hausdorffYoungPaleyConst_nonneg hp₁ hp₂) (Real.rpow_nonneg hM _)
  · exact mul_nonneg (hausdorffYoungPaleyConst_nonneg hq'₁ hq'₂) (Real.rpow_nonneg hM _)

/-- Hölder conjugacy of `ENNReal.ofReal r` and `ENNReal.ofReal (r / (r - 1))` for `1 < r`. -/
private theorem holderConjugate_ofReal_div_sub_one {r : ℝ} (hr : 1 < r) :
    (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal (r / (r - 1))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  have hr'0 : 0 < r / (r - 1) := div_pos hr0 hr1
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hr0,
    ← ENNReal.ofReal_inv_of_pos hr'0,
    ← ENNReal.ofReal_add (inv_nonneg.2 hr0.le) (inv_nonneg.2 hr'0.le)]
  have hsum : r⁻¹ + (r / (r - 1))⁻¹ = 1 := by field_simp [hr0.ne', hr1.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

/-- Weighted-multiplier `L^{q'}` bound for `h * U f` in the direct regime `p ≤ q / (q - 1)`
(`p < q`). -/
theorem eLpNorm_mul_apply_le_of_le_conj (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (hU : ‖U‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q)
    (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun ξ ↦ h ξ * (U f : β → ℂ) ξ) (ENNReal.ofReal (q / (q - 1))) ν ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 / p - 1)) *
        weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq₁
  set q' : ℝ := q / (q - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div hq1_pos]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ hq1_pos]; linarith
  have hq'0 : 0 < q' := zero_lt_one.trans hq'₁
  have hq'_le_p' : q' ≤ p / (p - 1) :=
    hq'₂.trans (by rw [le_div_iff₀ (sub_pos.2 hp₁)]; linarith)
  have hgap : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp0 h_lt)
  set r : ℝ := (1 / p - 1 / q)⁻¹
  have hr_pos : 0 < r := inv_pos.2 hgap
  have h1r : 1 / r = 1 / p - 1 / q := by dsimp [r]; rw [one_div, inv_inv]
  have hq'_exp : 1 / q' - (p - 1) / p = 1 / p - 1 / q := by
    dsimp [q']; field_simp [hp0.ne', hq0.ne', hq1_pos.ne']; ring
  let ψ : β → ℝ := fun ξ ↦ ‖h ξ‖ ^ r
  have hψm : AEMeasurable ψ ν := hhm.norm.aemeasurable.pow_const r
  have hψ0 : ∀ᵐ ξ ∂ν, 0 ≤ ψ ξ := ae_of_all _ fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hW_eq : (weakLevelSup ν ψ 1) ^ (1 / r) = weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / r) :=
    weakLevelSup_rpow ν (fun ξ ↦ norm_nonneg (h ξ)) hr_pos
  have hψ_fin : weakLevelSup ν ψ 1 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have h1r_pos : 0 < 1 / r := one_div_pos.2 hr_pos
    rw [← h1r] at hh_fin
    rw [← hW_eq, htop, ENNReal.top_rpow_of_pos h1r_pos] at hh_fin
    exact lt_irrefl ⊤ hh_fin
  have hhyp := eLpNorm_hausdorffYoungPaley_le U hU hM h1 hp₁ hp₂ hpq' hq'_le_p' hψm hψ0 hψ_fin f hf
  have hweight_eq : ∀ ξ : β, ENNReal.ofReal (ψ ξ ^ (q' * (1 / q' - (p - 1) / p))) =
      ‖h ξ‖ₑ ^ q' := fun ξ ↦ by
    dsimp [ψ]
    rw [← Real.rpow_mul (norm_nonneg _),
      show r * (q' * (1 / q' - (p - 1) / p)) = q' by
        rw [hq'_exp]; dsimp [r]; field_simp [hgap.ne'],
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'0.le]
  have hEq : eLpNorm (fun ξ ↦ h ξ * (U f : β → ℂ) ξ) (ENNReal.ofReal q') ν =
      eLpNorm (U f : β → ℂ) (ENNReal.ofReal q')
        (ν.withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (q' * (1 / q' - (p - 1) / p))))) := by
    have hmul_asm : AEStronglyMeasurable (fun ξ ↦ h ξ * (U f : β → ℂ) ξ) ν :=
      hhm.mul (Lp.aestronglyMeasurable (U f))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq'0).ne' ENNReal.ofReal_ne_top
        hmul_asm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq'0).ne' ENNReal.ofReal_ne_top
        ((Lp.aestronglyMeasurable (U f)).mono_ac (withDensity_absolutelyContinuous _ _))]
    simp only [ENNReal.toReal_ofReal hq'0.le]
    have hw_am : AEMeasurable (fun ξ ↦ ENNReal.ofReal (ψ ξ ^ (q' * (1 / q' - (p - 1) / p)))) ν :=
      (hψm.pow_const _).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_am
      ((Lp.aestronglyMeasurable (U f)).eNorm.pow_const q')]
    congr 1
    refine lintegral_congr fun ξ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq'0.le, hweight_eq]
  rw [hEq]
  refine hhyp.trans_eq ?_
  rw [hq'_exp, ← h1r, hW_eq, h1r]

/-- Direct-branch (`p ≤ q / (q - 1)`, `p < q`) multiplier estimate on `L²(μ) ∩ L^p(μ)`. -/
theorem eLpNorm_multiplier_le_of_le_conj [SigmaFinite μ]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q)
    (hpq' : p ≤ q / (q - 1))
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    eLpNorm g (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst p (q / (q - 1)) * M ^ (2 * (1 / p - 1 / q))) *
        weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq₁
  set q' : ℝ := q / (q - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div hq1_pos]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ hq1_pos]; linarith
  have hq'0 : 0 < q' := zero_lt_one.trans hq'₁
  have hUg_bound : eLpNorm (U g : β → ℂ) (ENNReal.ofReal q') ν ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1)) *
        weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_congr_ae hfg]
    exact eLpNorm_mul_apply_le_of_le_conj U.toLinearIsometry.toContinuousLinearMap
      (LinearIsometry.norm_toContinuousLinearMap_le U.toLinearIsometry)
      hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f hf
  have hsymm_l1 : ∀ u : Lp ℂ 2 ν, Integrable u ν →
      eLpNorm (U.symm u) ∞ μ ≤ ENNReal.ofReal M * eLpNorm u 1 ν :=
    fun u _ ↦ eLpNorm_symm_top_le_of_l1_top U h1 u
  have hq'_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q' := ENNReal.one_le_ofReal.2 hq'₁.le
  have hq'_le2 : ENNReal.ofReal q' ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq'₂
  have : (ENNReal.ofReal q').HolderConjugate (ENNReal.ofReal q) :=
    (holderConjugate_ofReal_div_sub_one hq₁).symm
  have hUg_mem : MemLp (U g : β → ℂ) (ENNReal.ofReal q') ν :=
    memLp_iff.2 (hUg_bound.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_fin) hf.eLpNorm_lt_top))
  have hhy_inv := eLpNorm_apply_le_of_l1_top_l2 (p := ENNReal.ofReal q') (p' := ENNReal.ofReal q)
    U.symm.toLinearIsometry.toContinuousLinearMap
    (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
    hM hsymm_l1 hq'_ge1 hq'_le2 (U g) hUg_mem
  have hU_symm_apply : U.symm.toLinearIsometry.toContinuousLinearMap (U g) = g :=
    U.symm_apply_apply g
  rw [hU_symm_apply, ENNReal.toReal_ofReal hq'0.le] at hhy_inv
  have hM_comb : ENNReal.ofReal (M ^ (2 / q' - 1)) *
      ENNReal.ofReal (hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1)) =
      ENNReal.ofReal (hausdorffYoungPaleyConst p q' * M ^ (2 * (1 / p - 1 / q))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
    congr 1
    have hexp_sum : (2 / q' - 1) + (2 / p - 1) = 2 * (1 / p - 1 / q) := by
      dsimp [q']; field_simp [hp0.ne', hq0.ne', hq1_pos.ne']; ring
    have hM_mul : M ^ (2 / q' - 1) * M ^ (2 / p - 1) = M ^ (2 * (1 / p - 1 / q)) := by
      rcases eq_or_lt_of_le hM with rfl | hM_pos
      · have hpos_rhs : 0 < 2 * (1 / p - 1 / q) :=
          mul_pos two_pos (sub_pos.2 (one_div_lt_one_div_of_lt hp0 h_lt))
        rw [Real.zero_rpow hpos_rhs.ne']
        have h2q'_ge : 0 ≤ 2 / q' - 1 := by
          have : 1 ≤ 2 / q' := (one_le_div hq'0).2 hq'₂; linarith
        have h2p_ge : 0 ≤ 2 / p - 1 := by
          have : 1 ≤ 2 / p := (one_le_div hp0).2 hp₂; linarith
        by_cases h0 : 2 / q' - 1 = 0
        · rw [Real.zero_rpow (by linarith : (2 / p - 1) ≠ 0), mul_zero]
        · rw [Real.zero_rpow h0, zero_mul]
      · rw [← Real.rpow_add hM_pos, hexp_sum]
    calc M ^ (2 / q' - 1) * (hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1))
        = hausdorffYoungPaleyConst p q' * (M ^ (2 / q' - 1) * M ^ (2 / p - 1)) := by ring
      _ = hausdorffYoungPaleyConst p q' * M ^ (2 * (1 / p - 1 / q)) := by rw [hM_mul]
  calc eLpNorm g (ENNReal.ofReal q) μ
      ≤ ENNReal.ofReal (M ^ (2 / q' - 1)) * eLpNorm (U g : β → ℂ) (ENNReal.ofReal q') ν := hhy_inv
    _ ≤ ENNReal.ofReal (M ^ (2 / q' - 1)) *
          (ENNReal.ofReal (hausdorffYoungPaleyConst p q' * M ^ (2 / p - 1)) *
            weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ) :=
        mul_le_mul_right hUg_bound _
    _ = ENNReal.ofReal (hausdorffYoungPaleyConst p q' * M ^ (2 * (1 / p - 1 / q))) *
          weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
        rw [← mul_assoc, ← mul_assoc, hM_comb]

/-- Bundled `L²` Fourier multiplier for an essentially bounded symbol `a : Lp ℂ ∞ ν`:
`T_a = U.symm ∘ M_a ∘ U`. -/
def l2FourierMultiplier (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (a : Lp ℂ ∞ ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Lp.multiplicationOperator a).comp U.toLinearIsometry.toContinuousLinearMap)

/-- Fourier-side action of `l2FourierMultiplier`: `U (l2FourierMultiplier U a f) = a * U f` a.e. -/
theorem l2FourierMultiplier_fourier_ae (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (a : Lp ℂ ∞ ν)
    (f : Lp ℂ 2 μ) :
    (U (l2FourierMultiplier U a f) : β → ℂ) =ᵐ[ν] fun ξ ↦ (a : β → ℂ) ξ * (U f : β → ℂ) ξ := by
  have heq : U (l2FourierMultiplier U a f) = Lp.multiplicationOperator a (U f) := by
    change U (U.symm (Lp.multiplicationOperator a (U f))) = _
    exact U.apply_symm_apply _
  rw [heq]
  simpa only [smul_eq_mul] using Lp.multiplicationOperator_ae a (U f)

/-- `L²` norm bound `‖l2FourierMultiplier U a f‖ ≤ ‖a‖ * ‖f‖`. -/
theorem norm_l2FourierMultiplier_apply_le (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (a : Lp ℂ ∞ ν)
    (f : Lp ℂ 2 μ) :
    ‖l2FourierMultiplier U a f‖ ≤ ‖a‖ * ‖f‖ := by
  have heq : l2FourierMultiplier U a f = U.symm (Lp.multiplicationOperator a (U f)) := rfl
  rw [heq, LinearIsometryEquiv.norm_map]
  exact (Lp.norm_multiplicationOperator_apply_le a (U f)).trans_eq (by rw [U.norm_map])

/-- Hilbert-space adjoint of `l2FourierMultiplier U a` is `l2FourierMultiplier U (star a)`. -/
@[simp]
theorem adjoint_l2FourierMultiplier (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (a : Lp ℂ ∞ ν) :
    ContinuousLinearMap.adjoint (l2FourierMultiplier U a) = l2FourierMultiplier U (star a) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  have h1 : ∀ (b : Lp ℂ ∞ ν) (u : Lp ℂ 2 μ),
      l2FourierMultiplier U b u = U.symm (Lp.multiplicationOperator b (U u)) := fun _ _ ↦ rfl
  rw [h1, h1, ← U.inner_map_map, U.apply_symm_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, star_star]
  rw [← U.inner_map_map f (U.symm (Lp.multiplicationOperator a (U g))), U.apply_symm_apply]

/-- Truncation `1_{‖h‖ ≤ n} h` lies in `L^∞(ν)`. -/
theorem memLp_truncSymbol {h : β → ℂ} (hhm : AEStronglyMeasurable h ν) (n : ℕ) :
    MemLp (fun ξ ↦ if ‖h ξ‖ ≤ n then h ξ else 0) ∞ ν := by
  have hm : AEStronglyMeasurable (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then h ξ else 0) ν := by
    have hset : NullMeasurableSet {ξ | ‖h ξ‖ ≤ (n : ℝ)} ν :=
      hhm.norm.aemeasurable.nullMeasurable measurableSet_Iic
    have heq : (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then h ξ else 0) =
        {ξ | ‖h ξ‖ ≤ (n : ℝ)}.indicator h := by
      ext ξ; simp [Set.indicator]
    rw [heq]
    exact hhm.indicator₀ hset
  refine memLp_top_of_bound hm n (ae_of_all _ fun ξ ↦ ?_)
  split_ifs with hle
  · exact hle
  · simp

/-- `L²` convergence `T_{h_n} f → g` whenever `U g = h * U f` a.e. -/
theorem tendsto_l2FourierMultiplier_trunc (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν) (f g : Lp ℂ 2 μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    Tendsto (fun n : ℕ ↦ l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f)
      atTop (𝓝 g) := by
  have hconv_U : Tendsto
      (fun n : ℕ ↦ U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f))
      atTop (𝓝 (U g)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlint_tendsto : Tendsto
        (fun n : ℕ ↦ ∫⁻ ξ,
          ‖(U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f) : β → ℂ) ξ -
            (U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
      have hcongr_n : ∀ n : ℕ,
          ∫⁻ ξ, ‖(U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f) : β → ℂ) ξ -
              (U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂ν =
          ∫⁻ ξ, (if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞) else ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ)) ∂ν := by
        intro n
        refine lintegral_congr_ae ?_
        filter_upwards [l2FourierMultiplier_fourier_ae U ((memLp_truncSymbol hhm n).toLp _) f,
          (memLp_truncSymbol hhm n).coeFn_toLp, hfg] with ξ h1ξ h2ξ h3ξ
        rw [h1ξ, h2ξ, h3ξ]
        split_ifs <;> simp
      simp_rw [hcongr_n]
      have hdom_int : ∫⁻ ξ, ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ := by
        have h2 := (Lp.memLp (U g)).eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable (U g))] at h2
        simp only [ENNReal.toReal_ofNat] at h2
        intro htop
        rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h2
        exact lt_irrefl ⊤ h2
      have hmeas_n : ∀ n : ℕ,
          AEMeasurable (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞)
            else ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ)) ν := fun n ↦ by
        have hset : NullMeasurableSet {ξ | (n : ℝ) < ‖h ξ‖} ν :=
          hhm.norm.aemeasurable.nullMeasurable measurableSet_Ioi
        have heq : (fun ξ ↦ if ‖h ξ‖ ≤ (n : ℝ) then (0 : ℝ≥0∞)
            else ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ)) =
            {ξ | (n : ℝ) < ‖h ξ‖}.indicator (fun ξ ↦ ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ)) := by
          ext ξ; by_cases hle : ‖h ξ‖ ≤ (n : ℝ) <;> simp [Set.indicator, hle]
        rw [heq]
        exact ((Lp.aestronglyMeasurable (U g)).eNorm.pow_const 2).indicator₀ hset
      have hlim := tendsto_lintegral_of_dominated_convergence'
        (bound := fun ξ ↦ ‖(U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ))
        hmeas_n (fun n ↦ ae_of_all _ fun ξ ↦ by dsimp only; split_ifs <;> simp) hdom_int
        (ae_of_all _ fun ξ ↦ by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖h ξ‖
          exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ by
            exact (ite_eq_left (hN.trans (Nat.cast_le.2 hn))).symm⟩))
      simpa using hlim
    have hdist_eq : ∀ n : ℕ,
        dist (U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f)) (U g) =
        ((∫⁻ ξ, ‖(U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f) : β → ℂ) ξ -
          (U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))).toReal := fun n ↦ by
      rw [dist_eq_norm, Lp.norm_def,
        eLpNorm_congr_ae (Lp.coeFn_sub _ (U g)),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
      simp
    have hpow_lim : Tendsto
        (fun n : ℕ ↦ ((∫⁻ ξ,
          ‖(U (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f) : β → ℂ) ξ -
            (U g : β → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))).toReal) atTop (𝓝 0) := by
      have h1 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp hlint_tendsto
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
      have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow_lim) ε hε
    exact ⟨N, fun n hn ↦ by
      rw [hdist_eq n]
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN n hn⟩
  have hcomp := (U.symm.continuous.tendsto (U g)).comp hconv_U
  simpa [Function.comp_def] using hcomp

/-- Uniform `L^p → L^q` bound for bounded symbols `a : Lp ℂ ∞ ν` in Case 2 (`q' < p`) via adjoint
duality and Case 1 on `(q', p')`. -/
private theorem eLpNorm_l2FourierMultiplier_le_case2 [SigmaFinite μ]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q) (h_lt : p < q)
    (hpq' : ¬ p ≤ q / (q - 1))
    (a : Lp ℂ ∞ ν) (ha_fin : weakLevelSup ν (fun ξ ↦ ‖(a : β → ℂ) ξ‖) (1 / p - 1 / q) < ⊤)
    (f : Lp ℂ 2 μ) :
    eLpNorm (l2FourierMultiplier U a f) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (hausdorffYoungPaleyConst (q / (q - 1)) p *
          M ^ (2 * (1 / p - 1 / q))) *
        weakLevelSup ν (fun ξ ↦ ‖(a : β → ℂ) ξ‖) (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq₁ : 1 < q := lt_of_lt_of_le one_lt_two hq₂
  have hq0 : 0 < q := zero_lt_one.trans hq₁
  set q' : ℝ := q / (q - 1)
  set p' : ℝ := p / (p - 1)
  have hq'₁ : 1 < q' := by dsimp [q']; rw [one_lt_div (sub_pos.2 hq₁)]; linarith
  have hq'₂ : q' ≤ 2 := by dsimp [q']; rw [div_le_iff₀ (sub_pos.2 hq₁)]; linarith
  have hp'₂ : 2 ≤ p' := by dsimp [p']; rw [le_div_iff₀ (sub_pos.2 hp₁)]; linarith
  have hq'_lt_p' : q' < p' := (lt_of_not_ge hpq').trans_le (hp₂.trans hp'₂)
  have hp'' : p' / (p' - 1) = p := by
    dsimp [p']; field_simp [(sub_pos.2 hp₁).ne', hp0.ne']; ring
  have hq'_le_p'' : q' ≤ p' / (p' - 1) := by rw [hp'']; exact (lt_of_not_ge hpq').le
  have hgap_eq : 1 / q' - 1 / p' = 1 / p - 1 / q := by
    dsimp [q', p']; field_simp [hp0.ne', hq0.ne', (sub_pos.2 hp₁).ne', (sub_pos.2 hq₁).ne']; ring
  have hgap_pos : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp0 h_lt)
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    holderConjugate_ofReal_div_sub_one hp₁
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') :=
    holderConjugate_ofReal_div_sub_one hq₁
  set C : ℝ≥0∞ := ENNReal.ofReal
      (hausdorffYoungPaleyConst q' p * M ^ (2 * (1 / p - 1 / q))) *
    weakLevelSup ν (fun ξ ↦ ‖(a : β → ℂ) ξ‖) (1 / p - 1 / q)
  refine (l2FourierMultiplier U a).eLpNorm_le_of_eLpNorm_adjoint_le (p := ENNReal.ofReal p)
    (p' := ENNReal.ofReal p') (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    ENNReal.ofReal_ne_top (fun u ↦ ?_) f
  rw [adjoint_l2FourierMultiplier]
  rcases eq_or_ne (eLpNorm u (ENNReal.ofReal q') μ) ⊤ with hu_top | hu_fin
  · rcases eq_or_ne C 0 with hC0 | hC_pos
    · have hT_zero : l2FourierMultiplier U (star a) u = 0 := by
        rcases mul_eq_zero.1 hC0 with hM0 | hW0
        · have hM_eq0 : M = 0 := by
            have hle0 := ENNReal.ofReal_eq_zero.1 hM0
            have hMp : M ^ (2 * (1 / p - 1 / q)) ≤ 0 :=
              nonpos_of_mul_nonpos_right hle0 (hausdorffYoungPaleyConst_pos hq'₁ hq'₂)
            have hM0_pow : M ^ (2 * (1 / p - 1 / q)) = 0 :=
              le_antisymm hMp (Real.rpow_nonneg hM _)
            by_contra hne
            exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hM (Ne.symm hne)) _).ne' hM0_pow
          have h1_zero : ∀ w : Lp ℂ 2 μ, Integrable w μ → U w = 0 := fun w hw ↦ by
            have htop0 := h1 w hw
            rw [hM_eq0, ENNReal.ofReal_zero, zero_mul] at htop0
            exact Lp.ext (((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1
              (nonpos_iff_eq_zero.1 htop0)).trans (Lp.coeFn_zero ℂ 2 ν).symm)
          have hU0 : ∀ v : Lp ℂ 2 μ, U v = 0 := fun v ↦ by
            have hcl : IsClosed {w : Lp ℂ 2 μ | U w = 0} :=
              isClosed_eq U.continuous continuous_const
            have hdense := Lp.simpleFunc.dense (E := ℂ) (p := (2 : ℝ≥0∞)) (μ := μ)
              ENNReal.ofNat_ne_top
            exact Dense.induction hdense (fun w hw ↦ by
              have hw_int : Integrable (w : α → ℂ) μ := by
                rw [← memLp_one_iff_integrable]
                have hsf_mem : MemLp ((⟨w, hw⟩ : Lp.simpleFunc ℂ 2 μ) : α → ℂ) 1 μ := by
                  refine Lp.simpleFunc.induction two_ne_zero ENNReal.ofNat_ne_top ?_ ?_ ⟨w, hw⟩
                  · intro c s hs hμs
                    exact (memLp_indicator_const 1 hs.nullMeasurableSet c (Or.inr hμs.ne)).ae_eq
                      (by simpa only [Lp.simpleFunc.coe_indicatorConst] using
                        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)).symm)
                  · intro s₁ s₂ hs₁ hs₂ _ hm₁ hm₂
                    exact (hm₁.add hm₂).ae_eq
                      (Lp.coeFn_add (s₁.toLp hs₁ : Lp ℂ 2 μ) (s₂.toLp hs₂)).symm
                exact hsf_mem
              exact h1_zero w hw_int) hcl v
          exact U.injective ((hU0 _).trans (map_zero U).symm)
        · have ha_ae0 : ∀ᵐ ξ ∂ν, (a : β → ℂ) ξ = 0 := by
            have hn : ∀ k : ℕ, ν {ξ | 1 / ((k : ℝ) + 1) ≤ ‖(a : β → ℂ) ξ‖} = 0 := fun k ↦ by
              have ht : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
              have hle := mul_meas_rpow_le_weakLevelSup_of_pos (ν := ν)
                (ψ := fun ξ ↦ ‖(a : β → ℂ) ξ‖) hgap_pos ht
              rw [hW0, nonpos_iff_eq_zero, mul_eq_zero] at hle
              have hr0 := hle.resolve_left (ENNReal.ofReal_pos.2 ht).ne'
              exact ((ENNReal.rpow_eq_zero_iff.1 hr0).resolve_right
                (fun h' ↦ not_lt_of_ge hgap_pos.le h'.2)).1
            have hall : ∀ᵐ ξ ∂ν, ∀ k : ℕ, ‖(a : β → ℂ) ξ‖ < 1 / ((k : ℝ) + 1) :=
              ae_all_iff.2 fun k ↦ by
                filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hn k)] with ξ hξ
                exact lt_of_not_ge hξ
            filter_upwards [hall] with ξ hallξ
            rw [← norm_eq_zero]
            refine le_antisymm ?_ (norm_nonneg _)
            by_contra! hpos
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
            linarith [hallξ k]
          refine U.injective (Lp.ext ?_)
          filter_upwards [l2FourierMultiplier_fourier_ae U (star a) u, Lp.coeFn_star a,
            ha_ae0, Lp.coeFn_zero ℂ 2 ν] with ξ h1ξ h2ξ h3ξ h4ξ
          rw [h1ξ, h2ξ, Pi.star_apply, h3ξ, star_zero, zero_mul, map_zero, h4ξ, Pi.zero_apply]
      rw [hT_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      exact zero_le
    · rw [hu_top, ENNReal.mul_top hC_pos]; exact le_top
  · have hu_mem : MemLp u (ENNReal.ofReal q') μ := memLp_iff.2 hu_fin.lt_top
    let sa : Lp ℂ ∞ ν := star a
    have hstar_ae : (fun ξ ↦ ‖(sa : β → ℂ) ξ‖) =ᵐ[ν] fun ξ ↦ ‖(a : β → ℂ) ξ‖ := by
      filter_upwards [Lp.coeFn_star a] with ξ hξ
      dsimp only [sa]
      rw [hξ, Pi.star_apply, norm_star]
    have hW_eq : weakLevelSup ν (fun ξ ↦ ‖(sa : β → ℂ) ξ‖) (1 / q' - 1 / p') =
        weakLevelSup ν (fun ξ ↦ ‖(a : β → ℂ) ξ‖) (1 / p - 1 / q) := by
      rw [hgap_eq]; exact weakLevelSup_congr_ae hstar_ae _
    have hcase1 := eLpNorm_multiplier_le_of_le_conj U hM h1 hq'₁ hq'₂ hp'₂ hq'_lt_p'
      hq'_le_p'' (Lp.aestronglyMeasurable sa) (hW_eq.symm ▸ ha_fin) u
      (l2FourierMultiplier U sa u) hu_mem (l2FourierMultiplier_fourier_ae U sa u)
    rwa [hp'', hW_eq, hgap_eq] at hcase1

/-- **Abstract Hörmander `L^p → L^q` multiplier inequality** on `L²(μ) ∩ L^p(μ)` for
`1 < p ≤ 2 ≤ q < ∞`, unitary `U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν` on `σ`-finite `(α, μ)`,
and any `AEStronglyMeasurable` symbol `h : β → ℂ` with
`weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤`:
whenever `f, g ∈ L²(μ)` with `f ∈ L^p(μ)` and `U g = h * U f` `ν`-a.e.,
`eLpNorm g q μ` is bounded by
`hormanderMultiplierConst p q M * weakLevelSup ν ‖h‖ (1 / p - 1 / q) * eLpNorm f p μ`. -/
theorem eLpNorm_multiplier_le_of_l2_symbol [SigmaFinite μ]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ f : Lp ℂ 2 μ, Integrable f μ → eLpNorm (U f) ∞ ν ≤ ENNReal.ofReal M * eLpNorm f 1 μ)
    {p q : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hq₂ : 2 ≤ q)
    {h : β → ℂ} (hhm : AEStronglyMeasurable h ν)
    (hh_fin : weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) < ⊤)
    (f g : Lp ℂ 2 μ) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hfg : (U g : β → ℂ) =ᵐ[ν] fun ξ ↦ h ξ * (U f : β → ℂ) ξ) :
    eLpNorm g (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (hormanderMultiplierConst p q M) *
        weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  by_cases h22 : p = 2 ∧ q = 2
  · rcases h22 with ⟨rfl, rfl⟩
    rw [hormanderMultiplierConst_def, ite_eq_left ⟨rfl, rfl⟩, ENNReal.ofReal_one, one_mul,
      sub_self, weakLevelSup_zero_eq_eLpNormEssSup (ae_of_all _ fun ξ ↦ norm_nonneg (h ξ)),
      ENNReal.ofReal_ofNat]
    have hnorm_eq : eLpNorm g 2 μ = eLpNorm (U g) 2 ν := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, U.eNorm_map]
    have hf_eq : eLpNorm f 2 μ = eLpNorm (U f) 2 ν := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, U.eNorm_map]
    rw [hnorm_eq, hf_eq, eLpNorm_congr_ae hfg]
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (f := fun ξ ↦ h ξ * (U f : β → ℂ) ξ)
      (g := (U f : β → ℂ)) (c := eLpNormEssSup (fun ξ ↦ ‖h ξ‖) ν) 2
      (hhm.mul (Lp.aestronglyMeasurable (U f))) ?_
    filter_upwards [ae_le_eLpNormEssSup (f := fun ξ ↦ ‖h ξ‖) (μ := ν)] with ξ hξ
    rw [eNorm_mul]
    have hξ' : ‖h ξ‖ₑ ≤ eLpNormEssSup (fun ξ ↦ ‖h ξ‖) ν := by
      simpa [Real.eNorm_eq_ofReal (norm_nonneg (h ξ)), ofReal_norm] using hξ
    exact mul_le_mul_left hξ' _
  · have h_lt : p < q := by
      rcases eq_or_lt_of_le (hp₂.trans hq₂) with heq | hlt
      · exact absurd ⟨by linarith, by linarith⟩ h22
      · exact hlt
    by_cases hpq' : p ≤ q / (q - 1)
    · rw [hormanderMultiplierConst_def, ite_eq_right h22, ite_eq_left hpq']
      exact eLpNorm_multiplier_le_of_le_conj U hM h1 hp₁ hp₂ hq₂ h_lt hpq' hhm hh_fin f g hf hfg
    · rw [hormanderMultiplierConst_def, ite_eq_right h22, ite_eq_right hpq']
      have hgap_nn : 0 ≤ 1 / p - 1 / q := (sub_pos.2 (one_div_lt_one_div_of_lt hp0 h_lt)).le
      set C : ℝ≥0∞ := ENNReal.ofReal (hausdorffYoungPaleyConst (q / (q - 1)) p *
          M ^ (2 * (1 / p - 1 / q))) * weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q)
      have hTn_bound : ∀ n : ℕ,
          eLpNorm (l2FourierMultiplier U ((memLp_truncSymbol hhm n).toLp _) f)
            (ENNReal.ofReal q) μ ≤ C * eLpNorm f (ENNReal.ofReal p) μ := fun n ↦ by
        have hle_ae : ∀ᵐ ξ ∂ν, ‖((memLp_truncSymbol hhm n).toLp _ : β → ℂ) ξ‖ ≤ ‖h ξ‖ := by
          filter_upwards [(memLp_truncSymbol hhm n).coeFn_toLp] with ξ hξ
          rw [hξ]
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        have hW_le : weakLevelSup ν (fun ξ ↦ ‖((memLp_truncSymbol hhm n).toLp _ : β → ℂ) ξ‖)
            (1 / p - 1 / q) ≤ weakLevelSup ν (fun ξ ↦ ‖h ξ‖) (1 / p - 1 / q) :=
          weakLevelSup_mono_ae hle_ae hgap_nn
        refine (eLpNorm_l2FourierMultiplier_le_case2 U hM h1 hp₁ hp₂ hq₂ h_lt hpq'
          ((memLp_truncSymbol hhm n).toLp _) (hW_le.trans_lt hh_fin) f).trans ?_
        exact mul_le_mul_left (mul_le_mul_right hW_le _) _
      have hconv := tendsto_l2FourierMultiplier_trunc U hhm f g hfg
      obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
      calc eLpNorm g (ENNReal.ofReal q) μ
          ≤ atTop.liminf (fun k ↦ eLpNorm
              (l2FourierMultiplier U ((memLp_truncSymbol hhm (ns k)).toLp _) f) (ENNReal.ofReal q)
                μ) :=
            Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ Lp.aestronglyMeasurable _)
              g (Lp.aestronglyMeasurable g) hae
        _ ≤ atTop.liminf (fun _ : ℕ ↦ C * eLpNorm f (ENNReal.ofReal p) μ) :=
            liminf_le_liminf (Eventually.of_forall fun k ↦ hTn_bound (ns k))
        _ = C * eLpNorm f (ENNReal.ofReal p) μ := liminf_const _

end HormanderApriori

end MeasureTheory
