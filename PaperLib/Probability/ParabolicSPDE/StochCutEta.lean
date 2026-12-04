module

public import PaperLib.Probability.ParabolicSPDE.StochWeakApprox
import PaperLib.Probability.ParabolicSPDE.DeterministicMild
import PaperLib.Probability.ParabolicSPDE.BesselDuality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Cutoff Bessel-Dualized Heat Calculus and Elementary Stochastic FTC

This module develops time-differentiation, Lipschitz/Taylor bounds, joint measurability, BDG-`L^p`
elementary pairing bounds, and the fundamental-theorem-of-calculus identity for cutoff
Bessel-dualized heat test functions used in the stochastic time-averaging limit.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

/-! ### Section 1: Calculus and bounds for cutoff Bessel-dualized heat test functions -/

section CutEtaCalculus

variable {d : ℕ}

/-- Cutoff heat-evolved test function `χ · (K_u ⋆ ψ)`. -/
noncomputable def cutPhi (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  χ z * (heatKernel u ⋆ ψ) z

/-- Definitional formula for `cutPhi`. -/
theorem cutPhi_def (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutPhi χ ψ u z = χ z * (heatKernel u ⋆ ψ) z := rfl

/-- `cutPhi` vanishes when `χ = 0`. -/
@[simp] theorem cutPhi_zero_left (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutPhi (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u z = 0 := by
  simp [cutPhi]

/-- Differential operator `2 φ - Δ φ` applied to `cutPhi`. -/
noncomputable def cutTwoSubLap (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * cutPhi χ ψ u z - Δ (cutPhi χ ψ u) z

/-- Definitional formula for `cutTwoSubLap`. -/
theorem cutTwoSubLap_def (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutTwoSubLap χ ψ u z = 2 * cutPhi χ ψ u z - Δ (cutPhi χ ψ u) z := rfl

/-- `cutTwoSubLap` vanishes when `χ = 0`. -/
@[simp] theorem cutTwoSubLap_zero_left (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutTwoSubLap (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u z = 0 := by
  have h0 : cutPhi (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u = fun _ => 0 :=
    funext (cutPhi_zero_left ψ u)
  rw [cutTwoSubLap_def, h0, InnerProductSpace.laplacian_const]
  simp

/-- Time derivative of `cutTwoSubLap`. -/
noncomputable def cutTwoSubLapDeriv (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (χ z * (heatKernel u ⋆ Δ ψ) z) - heatCutoffLapDeriv χ ψ u z

/-- Definitional formula for `cutTwoSubLapDeriv`. -/
theorem cutTwoSubLapDeriv_def (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutTwoSubLapDeriv χ ψ u z =
      2 * (χ z * (heatKernel u ⋆ Δ ψ) z) - heatCutoffLapDeriv χ ψ u z := rfl

/-- `cutTwoSubLapDeriv` vanishes when `χ = 0`. -/
@[simp] theorem cutTwoSubLapDeriv_zero_left (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    cutTwoSubLapDeriv (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u z = 0 := by
  simp [cutTwoSubLapDeriv]

private noncomputable def cutTwoSubLapDeriv₂ (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (χ z * (heatKernel u ⋆ Δ (Δ ψ)) z) - heatCutoffLapDeriv₂ χ ψ u z

/-- Bessel-dualized cutoff test kernel `R_δ ⋆ cutTwoSubLap`. -/
noncomputable def cutEta (δ : ℝ) (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  besselDualityKernel δ ⋆ cutTwoSubLap χ ψ u

/-- Definitional formula for `cutEta`. -/
theorem cutEta_def (δ : ℝ) (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    cutEta δ χ ψ u = besselDualityKernel δ ⋆ cutTwoSubLap χ ψ u := rfl

/-- `cutEta` vanishes when `χ = 0`. -/
@[simp] theorem cutEta_zero_left (δ : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    cutEta δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u = 0 := by
  have h0 : cutTwoSubLap (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u = 0 :=
    funext (cutTwoSubLap_zero_left ψ u)
  rw [cutEta_def, h0]
  ext z; simp [convolution_def]

/-- Time derivative of `cutEta`. -/
noncomputable def cutEtaDeriv (δ : ℝ) (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  besselDualityKernel δ ⋆ cutTwoSubLapDeriv χ ψ u

/-- Definitional formula for `cutEtaDeriv`. -/
theorem cutEtaDeriv_def (δ : ℝ) (χ ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    cutEtaDeriv δ χ ψ u = besselDualityKernel δ ⋆ cutTwoSubLapDeriv χ ψ u := rfl

/-- `cutEtaDeriv` vanishes when `χ = 0`. -/
@[simp] theorem cutEtaDeriv_zero_left (δ : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ) :
    cutEtaDeriv δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u = 0 := by
  have h0 : cutTwoSubLapDeriv (0 : EuclideanSpace ℝ (Fin d) → ℝ) ψ u = 0 :=
    funext (cutTwoSubLapDeriv_zero_left ψ u)
  rw [cutEtaDeriv_def, h0]
  ext z; simp [convolution_def]

/-- Gaussian pointwise bound on `cutTwoSubLap`. -/
theorem abs_cutTwoSubLap_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) (z : EuclideanSpace ℝ (Fin d)) :
    |cutTwoSubLap (χ r_idx) ψ u z| ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by
  have hpt := (hχ.2.2.2 r_idx u hu).2.2.2.2.2.2.2 z
  dsimp only [cutTwoSubLap, cutPhi]
  calc |2 * (χ r_idx z * (heatKernel u ⋆ ψ) z) - Δ (fun y => χ r_idx y * (heatKernel u ⋆ ψ) y) z|
      ≤ |2 * (χ r_idx z * (heatKernel u ⋆ ψ) z)| +
          |Δ (fun y => χ r_idx y * (heatKernel u ⋆ ψ) y) z| := abs_sub _ _
    _ = 2 * |χ r_idx z * (heatKernel u ⋆ ψ) z| +
          |Δ (fun y => χ r_idx y * (heatKernel u ⋆ ψ) y) z| := by
        rw [abs_mul, abs_two]
    _ ≤ 2 * (C * Real.exp (-α * ‖z‖ ^ 2)) + C * Real.exp (-α * ‖z‖ ^ 2) := by
        have h1 := hpt.2.2.2.2.1
        have h2 := hpt.2.2.2.2.2.1
        linarith
    _ = 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by ring

private lemma abs_cutTwoSubLapDeriv_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) (z : EuclideanSpace ℝ (Fin d)) :
    |cutTwoSubLapDeriv (χ r_idx) ψ u z| ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by
  have hpt := (hχ.2.2.2 r_idx u hu).2.2.2.2.2.2.2 z
  dsimp only [cutTwoSubLapDeriv]
  calc |2 * (χ r_idx z * (heatKernel u ⋆ Δ ψ) z) - heatCutoffLapDeriv (χ r_idx) ψ u z|
      ≤ 2 * |χ r_idx z * (heatKernel u ⋆ Δ ψ) z| + |heatCutoffLapDeriv (χ r_idx) ψ u z| := by
        simpa [abs_mul, abs_two] using
          abs_sub (2 * (χ r_idx z * (heatKernel u ⋆ Δ ψ) z)) (heatCutoffLapDeriv (χ r_idx) ψ u z)
    _ ≤ 2 * (C * Real.exp (-α * ‖z‖ ^ 2)) + C * Real.exp (-α * ‖z‖ ^ 2) := by
        have h1 := hpt.2.2.2.2.2.2.1
        have h2 := hpt.2.2.2.2.2.2.2.2.1
        linarith
    _ = 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by ring

private lemma abs_cutTwoSubLapDeriv₂_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) (z : EuclideanSpace ℝ (Fin d)) :
    |cutTwoSubLapDeriv₂ (χ r_idx) ψ u z| ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by
  have hpt := (hχ.2.2.2 r_idx u hu).2.2.2.2.2.2.2 z
  dsimp only [cutTwoSubLapDeriv₂]
  calc |2 * (χ r_idx z * (heatKernel u ⋆ Δ (Δ ψ)) z) - heatCutoffLapDeriv₂ (χ r_idx) ψ u z|
      ≤ 2 * |χ r_idx z * (heatKernel u ⋆ Δ (Δ ψ)) z| + |heatCutoffLapDeriv₂ (χ r_idx) ψ u z| := by
        simpa [abs_mul, abs_two] using abs_sub
          (2 * (χ r_idx z * (heatKernel u ⋆ Δ (Δ ψ)) z)) (heatCutoffLapDeriv₂ (χ r_idx) ψ u z)
    _ ≤ 2 * (C * Real.exp (-α * ‖z‖ ^ 2)) + C * Real.exp (-α * ‖z‖ ^ 2) := by
        have h1 := hpt.2.2.2.2.2.2.2.1
        have h2 := hpt.2.2.2.2.2.2.2.2.2
        linarith
    _ = 3 * C * Real.exp (-α * ‖z‖ ^ 2) := by ring

private lemma hasDerivAt_cutTwoSubLap {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => cutTwoSubLap (χ r_idx) ψ s z)
      (cutTwoSubLapDeriv (χ r_idx) ψ u z) u := by
  have hpt := (hχ.2.2.2 r_idx u hu).2.2.2.2.2.2.2 z
  exact (hpt.1.const_mul 2).sub hpt.2.2.1

private lemma hasDerivAt_cutTwoSubLapDeriv {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => cutTwoSubLapDeriv (χ r_idx) ψ s z)
      (cutTwoSubLapDeriv₂ (χ r_idx) ψ u z) u := by
  have hpt := (hχ.2.2.2 r_idx u hu).2.2.2.2.2.2.2 z
  exact (hpt.2.1.const_mul 2).sub hpt.2.2.2.1

private lemma abs_cutTwoSubLap_sub_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max)
    (z : EuclideanSpace ℝ (Fin d)) :
    |cutTwoSubLap (χ r_idx) ψ u₁ z - cutTwoSubLap (χ r_idx) ψ u₂ z| ≤
      3 * C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| := by
  have h1 := hχ.abs_phi_sub_le r_idx hu₁ hu₂ z
  have h2 := hχ.abs_lap_phi_sub_le r_idx hu₁ hu₂ z
  have hrew : cutTwoSubLap (χ r_idx) ψ u₁ z - cutTwoSubLap (χ r_idx) ψ u₂ z =
      2 * (cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
        (Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z) := by
    dsimp only [cutTwoSubLap]; ring
  rw [hrew]
  calc |2 * (cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
          (Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z)|
      ≤ 2 * |cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z| +
          |Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z| := by
        simpa [abs_mul, abs_two] using abs_sub
          (2 * (cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z))
          (Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z)
    _ ≤ 2 * (C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂|) +
          C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| := by
        unfold cutPhi; linarith
    _ = 3 * C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| := by ring

/-- First-order Taylor remainder bound for `cutTwoSubLap`. -/
theorem abs_cutTwoSubLap_taylor_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max)
    (z : EuclideanSpace ℝ (Fin d)) :
    |(cutTwoSubLap (χ r_idx) ψ u₁ z - cutTwoSubLap (χ r_idx) ψ u₂ z) -
        (u₁ - u₂) * cutTwoSubLapDeriv (χ r_idx) ψ u₂ z| ≤
      3 * C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| ^ 2 := by
  have h1 := hχ.abs_phi_taylor_le r_idx hu₁ hu₂ z
  have h2 := hχ.abs_lap_phi_taylor_le r_idx hu₁ hu₂ z
  have hrew : (cutTwoSubLap (χ r_idx) ψ u₁ z - cutTwoSubLap (χ r_idx) ψ u₂ z) -
      (u₁ - u₂) * cutTwoSubLapDeriv (χ r_idx) ψ u₂ z =
      2 * ((cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
        (u₁ - u₂) * (χ r_idx z * (heatKernel u₂ ⋆ Δ ψ) z)) -
      ((Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z) -
        (u₁ - u₂) * heatCutoffLapDeriv (χ r_idx) ψ u₂ z) := by
    dsimp only [cutTwoSubLap, cutTwoSubLapDeriv, cutPhi]; ring
  rw [hrew]
  calc |2 * ((cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
            (u₁ - u₂) * (χ r_idx z * (heatKernel u₂ ⋆ Δ ψ) z)) -
          ((Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z) -
            (u₁ - u₂) * heatCutoffLapDeriv (χ r_idx) ψ u₂ z)|
      ≤ 2 * |(cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
            (u₁ - u₂) * (χ r_idx z * (heatKernel u₂ ⋆ Δ ψ) z)| +
          |(Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z) -
            (u₁ - u₂) * heatCutoffLapDeriv (χ r_idx) ψ u₂ z| := by
        simpa [abs_mul, abs_two] using abs_sub
          (2 * ((cutPhi (χ r_idx) ψ u₁ z - cutPhi (χ r_idx) ψ u₂ z) -
            (u₁ - u₂) * (χ r_idx z * (heatKernel u₂ ⋆ Δ ψ) z)))
          ((Δ (cutPhi (χ r_idx) ψ u₁) z - Δ (cutPhi (χ r_idx) ψ u₂) z) -
            (u₁ - u₂) * heatCutoffLapDeriv (χ r_idx) ψ u₂ z)
    _ ≤ 2 * (C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| ^ 2) +
          C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| ^ 2 := by
        unfold cutPhi; linarith
    _ = 3 * C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| ^ 2 := by ring

/-- Time-Lipschitz bound for `cutTwoSubLapDeriv`. -/
theorem abs_cutTwoSubLapDeriv_sub_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc ε T_max) (hu₂ : u₂ ∈ Set.Icc ε T_max)
    (z : EuclideanSpace ℝ (Fin d)) :
    |cutTwoSubLapDeriv (χ r_idx) ψ u₁ z - cutTwoSubLapDeriv (χ r_idx) ψ u₂ z| ≤
      3 * C * Real.exp (-α * ‖z‖ ^ 2) * |u₁ - u₂| := by
  have hC : 0 ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) :=
    mul_nonneg (by linarith [hχ.1]) (Real.exp_pos _).le
  have h1 : Convex ℝ (Set.Icc ε T_max) := convex_Icc ε T_max
  have hmv := h1.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => cutTwoSubLapDeriv (χ r_idx) ψ s z)
    (f' := fun s => cutTwoSubLapDeriv₂ (χ r_idx) ψ s z)
    (C := 3 * C * Real.exp (-α * ‖z‖ ^ 2))
    (fun s hs => (hasDerivAt_cutTwoSubLapDeriv hχ r_idx hs z).hasDerivWithinAt)
    (fun s hs => by simpa [Real.norm_eq_abs] using abs_cutTwoSubLapDeriv₂_le hχ r_idx hs z)
    hu₂ hu₁
  simpa [Real.norm_eq_abs] using hmv

/-- Spatial continuity of `cutTwoSubLap`. -/
theorem continuous_cutTwoSubLap {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) :
    Continuous (cutTwoSubLap (χ r_idx) ψ u) :=
  (continuous_const.mul (hχ.2.2.2 r_idx u hu).1.continuous).sub
    ((hχ.2.2.2 r_idx u hu).1.of_le (by simp)).continuous_laplacian

/-- Spatial continuity of `cutTwoSubLapDeriv`. -/
theorem continuous_cutTwoSubLapDeriv {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max C α : ℝ} (hε : 0 < ε) {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) :
    Continuous (cutTwoSubLapDeriv (χ r_idx) ψ u) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu0 : 0 < u := hε.trans_le hu.1
  have hK := (integrable_heatKernel (E := E) hu0).locallyIntegrable
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (χ r_idx) := (hχ.2.2.1 r_idx).1
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  have hψ2 : ContDiff ℝ (⊤ : ℕ∞) (Δ (Δ ψ)) := hψ1.laplacian (by simp)
  have hfd0 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hfd1 : ContDiff ℝ (⊤ : ℕ∞) (Δ (fderiv ℝ ψ)) := hfd0.laplacian (by simp)
  have h1 : Continuous (heatKernel u ⋆ Δ ψ) :=
    hcψ.laplacian.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hK hψ1.continuous
  have h2 : Continuous (heatKernel u ⋆ Δ (Δ ψ)) :=
    hcψ.laplacian.laplacian.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hK
      hψ2.continuous
  have h3 : Continuous (heatKernel u ⋆ Δ (fderiv ℝ ψ)) :=
    (hcψ.fderiv (𝕜 := ℝ)).laplacian.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hK
      hfd1.continuous
  have hgrad : Continuous (∇ (χ r_idx)) := by
    have hfd : Continuous (fderiv ℝ (χ r_idx)) :=
      (show ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (χ r_idx)) from hχ_cd.fderiv_right (by simp)).continuous
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
  have hlap : Continuous (Δ (χ r_idx)) := (hχ_cd.of_le (by simp)).continuous_laplacian
  have hrew : cutTwoSubLapDeriv (χ r_idx) ψ u = fun x : E =>
      2 * (χ r_idx x * (heatKernel u ⋆ Δ ψ) x) -
        (χ r_idx x * (heatKernel u ⋆ Δ (Δ ψ)) x +
          2 * (heatKernel u ⋆ Δ (fderiv ℝ ψ)) x (∇ (χ r_idx) x) +
          (heatKernel u ⋆ Δ ψ) x * Δ (χ r_idx) x) :=
    funext fun x => by rw [cutTwoSubLapDeriv_def, heatCutoffLapDeriv_def]
  rw [hrew]
  exact (continuous_const.mul (hχ_cd.continuous.mul h1)).sub
    (((hχ_cd.continuous.mul h2).add
      (continuous_const.mul (h3.clm_apply hgrad))).add (h1.mul hlap))

/-- Spatial continuity of `cutEta`. -/
theorem continuous_cutEta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {ε T_max C α : ℝ}
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) :
    Continuous (cutEta δ (χ r_idx) ψ u) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  refine continuous_convolution_of_integrable_of_bdd_continuous hR
    (continuous_cutTwoSubLap hχ r_idx hu) (3 * C) fun z => ?_
  calc |cutTwoSubLap (χ r_idx) ψ u z|
      ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) := abs_cutTwoSubLap_le hχ r_idx hu z
    _ ≤ 3 * C * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1])
    _ = 3 * C := mul_one _

/-- Spatial continuity of `cutEtaDeriv`. -/
theorem continuous_cutEtaDeriv {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max C α : ℝ} (hε : 0 < ε) {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) :
    Continuous (cutEtaDeriv δ (χ r_idx) ψ u) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  refine continuous_convolution_of_integrable_of_bdd_continuous hR
    (continuous_cutTwoSubLapDeriv hψ hcψ hε hχ r_idx hu) (3 * C) fun z => ?_
  calc |cutTwoSubLapDeriv (χ r_idx) ψ u z|
      ≤ 3 * C * Real.exp (-α * ‖z‖ ^ 2) := abs_cutTwoSubLapDeriv_le hχ r_idx hu z
    _ ≤ 3 * C * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1])
    _ = 3 * C := mul_one _

/-- Uniform `L¹` and `L^∞` bounds on `cutEtaDeriv`. -/
theorem cutEtaDeriv_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max C α : ℝ} (hε : 0 < ε) {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Icc ε T_max) :
    let E := EuclideanSpace ℝ (Fin d)
    let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
    let I_G : ℝ := ∫ z : E, Real.exp (-α * ‖z‖ ^ 2)
    (∫⁻ y : E, ‖cutEtaDeriv δ (χ r_idx) ψ u y‖ₑ ∂volume ≤ ENNReal.ofReal (3 * C * I_R * I_G)) ∧
    (∀ y : E, |cutEtaDeriv δ (χ r_idx) ψ u y| ≤ 3 * C * I_R) := by
  intro E I_R I_G
  have hG := integrable_exp_neg_mul_norm_sq (d := d) hχ.2.1
  have hcont := continuous_cutTwoSubLapDeriv hψ hcψ hε hχ r_idx hu
  have hint : Integrable (cutTwoSubLapDeriv (χ r_idx) ψ u) volume :=
    (hG.const_mul (3 * C)).mono' hcont.aestronglyMeasurable
      (.of_forall fun z => by simpa [Real.norm_eq_abs] using abs_cutTwoSubLapDeriv_le hχ r_idx hu z)
  have hbdd : ∀ z : E, |cutTwoSubLapDeriv (χ r_idx) ψ u z| ≤ 3 * C := fun z =>
    (abs_cutTwoSubLapDeriv_le hχ r_idx hu z).trans (by
      simpa using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
  have hb := besselDualityKernel_conv_bounds hδ0 hδ1 hint hbdd
  have hL1 : ∫ z : E, |cutTwoSubLapDeriv (χ r_idx) ψ u z| ≤ 3 * C * I_G := by
    rw [← integral_const_mul]
    exact integral_mono hint.abs (hG.const_mul (3 * C)) (abs_cutTwoSubLapDeriv_le hχ r_idx hu)
  refine ⟨hb.2.1.trans (ENNReal.ofReal_le_ofReal ?_), fun y => (hb.2.2 y).trans_eq (by ring)⟩
  calc I_R * ∫ z : E, |cutTwoSubLapDeriv (χ r_idx) ψ u z|
      ≤ I_R * (3 * C * I_G) := mul_le_mul_of_nonneg_left hL1 (integral_nonneg fun _ => abs_nonneg _)
    _ = 3 * C * I_R * I_G := by ring

private lemma hasDerivAt_cutEta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max C α : ℝ} (hε : 0 < ε) {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo ε T_max) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => cutEta δ (χ r_idx) ψ s y) (cutEtaDeriv δ (χ r_idx) ψ u y) u := by
  let E := EuclideanSpace ℝ (Fin d)
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hIoo : Set.Ioo ε T_max ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  have hmeas_F : ∀ᶠ s in 𝓝 u, AEStronglyMeasurable
      (fun z : E => besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ s (y - z)) volume := by
    filter_upwards [hIoo] with s hs
    exact hR.aestronglyMeasurable.mul
      ((continuous_cutTwoSubLap hχ r_idx (Set.Ioo_subset_Icc_self hs)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_F : Integrable
      (fun z : E => besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ u (y - z)) volume := by
    refine (hR.norm.const_mul (3 * C)).mono' ?_ (.of_forall fun z => ?_)
    · exact hR.aestronglyMeasurable.mul
        ((continuous_cutTwoSubLap hχ r_idx (Set.Ioo_subset_Icc_self hu)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm (3 * C)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (abs_cutTwoSubLap_le hχ r_idx (Set.Ioo_subset_Icc_self hu) (y - z)).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖]))
          (by linarith [hχ.1]))
  have hmeas_F' : AEStronglyMeasurable
      (fun z : E => besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ u (y - z)) volume :=
    hR.aestronglyMeasurable.mul
      ((continuous_cutTwoSubLapDeriv hψ hcψ hε hχ r_idx (Set.Ioo_subset_Icc_self hu)).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ s ∈ Set.Ioo ε T_max,
      ‖besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s (y - z)‖ ≤
        3 * C * ‖besselDualityKernel δ z‖ := .of_forall fun z s hs => by
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm (3 * C)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (abs_cutTwoSubLapDeriv_le hχ r_idx (Set.Ioo_subset_Icc_self hs) (y - z)).trans (by
      simpa using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖])) (by linarith [hχ.1]))
  have hderiv : ∀ᵐ z ∂volume, ∀ s ∈ Set.Ioo ε T_max,
      HasDerivAt (fun s => besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ s (y - z))
        (besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s (y - z)) s :=
    .of_forall fun z s hs =>
      (hasDerivAt_cutTwoSubLap hχ r_idx (Set.Ioo_subset_Icc_self hs) (y - z)).const_mul _
  simpa only [cutEta, cutEtaDeriv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    using (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoo hmeas_F hint_F hmeas_F' hbound
      (hR.norm.const_mul (3 * C)) hderiv).2

private lemma hasDerivAt_boxIntegral_cutEta {δ h : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max C α : ℝ} (hε : 0 < ε) {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) (β_idx : Fin d → ℤ) {u : ℝ} (hu : u ∈ Set.Ioo ε T_max) :
    HasDerivAt (fun s => ∫ y in spatialBox h β_idx, cutEta δ (χ r_idx) ψ s y ∂volume)
      (∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ u y ∂volume) u := by
  let E := EuclideanSpace ℝ (Fin d)
  let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
  have hμ : IsFiniteMeasure (volume.restrict (spatialBox h β_idx)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_spatialBox_lt_top hh β_idx⟩
  have hIoo : Set.Ioo ε T_max ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  have hmeas_F : ∀ᶠ s in 𝓝 u, AEStronglyMeasurable (cutEta δ (χ r_idx) ψ s)
      (volume.restrict (spatialBox h β_idx)) := by
    filter_upwards [hIoo] with s hs
    exact (continuous_cutEta hδ0 hδ1 hχ r_idx (Set.Ioo_subset_Icc_self hs)).aestronglyMeasurable
  have hint_F : Integrable (cutEta δ (χ r_idx) ψ u) (volume.restrict (spatialBox h β_idx)) := by
    have hcont := continuous_cutTwoSubLap hχ r_idx (Set.Ioo_subset_Icc_self hu)
    have hbdd : ∀ z : E, |cutTwoSubLap (χ r_idx) ψ u z| ≤ 3 * C := fun z =>
      (abs_cutTwoSubLap_le hχ r_idx (Set.Ioo_subset_Icc_self hu) z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    have hG := integrable_exp_neg_mul_norm_sq (d := d) hχ.2.1
    have hint2 : Integrable (cutTwoSubLap (χ r_idx) ψ u) volume :=
      (hG.const_mul (3 * C)).mono' hcont.aestronglyMeasurable (.of_forall fun z => by
        simpa [Real.norm_eq_abs] using abs_cutTwoSubLap_le hχ r_idx (Set.Ioo_subset_Icc_self hu) z)
    have hb := besselDualityKernel_conv_bounds hδ0 hδ1 hint2 hbdd
    exact (integrable_const (3 * C * I_R)).mono'
      (continuous_cutEta hδ0 hδ1 hχ r_idx (Set.Ioo_subset_Icc_self hu)).aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_eq_abs]; dsimp only [cutEta, I_R]; exact hb.2.2 y)
  have hmeas_F' : AEStronglyMeasurable (cutEtaDeriv δ (χ r_idx) ψ u)
      (volume.restrict (spatialBox h β_idx)) :=
    (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ hε hχ r_idx
      (Set.Ioo_subset_Icc_self hu)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂(volume.restrict (spatialBox h β_idx)), ∀ s ∈ Set.Ioo ε T_max,
      ‖cutEtaDeriv δ (χ r_idx) ψ s y‖ ≤ 3 * C * I_R := .of_forall fun y s hs => by
    simpa [Real.norm_eq_abs] using
      (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ hε hχ r_idx (Set.Ioo_subset_Icc_self hs)).2 y
  have hderiv : ∀ᵐ y ∂(volume.restrict (spatialBox h β_idx)), ∀ s ∈ Set.Ioo ε T_max,
      HasDerivAt (fun s => cutEta δ (χ r_idx) ψ s y) (cutEtaDeriv δ (χ r_idx) ψ s y) s :=
    .of_forall fun y s hs => hasDerivAt_cutEta hδ0 hδ1 hψ hcψ hε hχ r_idx hs y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoo hmeas_F hint_F hmeas_F' hbound
    (integrable_const (3 * C * I_R)) hderiv).2

/-- Continuity in time of box integrals of `cutEtaDeriv`. -/
theorem continuousOn_boxIntegral_cutEtaDeriv {δ h : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) {ε T_max C α : ℝ} (hε : 0 < ε)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsHeatCutoffSeq ψ ε T_max C α χ)
    (r_idx : ℕ) (β_idx : Fin d → ℤ) :
    ContinuousOn (fun s => ∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ s y ∂volume)
      (Set.Icc ε T_max) := by
  let E := EuclideanSpace ℝ (Fin d)
  let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
  let V : ℝ := (volume (spatialBox h β_idx)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  have hLip : ∀ s₁ ∈ Set.Icc ε T_max, ∀ s₂ ∈ Set.Icc ε T_max,
      |(∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ s₁ y ∂volume) -
        (∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ s₂ y ∂volume)| ≤
      3 * C * I_R * V * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hμ : IsFiniteMeasure (volume.restrict (spatialBox h β_idx)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_spatialBox_lt_top hh β_idx⟩
    have hint (s : ℝ) (hs : s ∈ Set.Icc ε T_max) :
        IntegrableOn (cutEtaDeriv δ (χ r_idx) ψ s) (spatialBox h β_idx) volume :=
      (integrable_const (3 * C * I_R)).mono'
        (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ hε hχ r_idx hs).aestronglyMeasurable
        (.of_forall fun y => by
          simpa [Real.norm_eq_abs] using (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ hε hχ r_idx hs).2 y)
    rw [← integral_sub (hint s₁ hs₁) (hint s₂ hs₂)]
    have hpt (y : E) : |cutEtaDeriv δ (χ r_idx) ψ s₁ y - cutEtaDeriv δ (χ r_idx) ψ s₂ y| ≤
        3 * C * I_R * |s₁ - s₂| := by
      have hi (s : ℝ) (hs : s ∈ Set.Icc ε T_max) : Integrable
          (fun z : E => besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s (y - z))
          volume := by
        refine (hR.norm.const_mul (3 * C)).mono' (hR.aestronglyMeasurable.mul
          ((continuous_cutTwoSubLapDeriv hψ hcψ hε hχ r_idx hs).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable) (.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm (3 * C)]
        exact mul_le_mul_of_nonneg_left ((abs_cutTwoSubLapDeriv_le hχ r_idx hs (y - z)).trans (by
          simpa using mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖]))
            (by linarith [hχ.1]))) (norm_nonneg _)
      simp only [cutEtaDeriv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub (hi s₁ hs₁) (hi s₂ hs₂)]
      calc |∫ z : E, (besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₁ (y - z) -
              besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₂ (y - z))|
          ≤ ∫ z : E, |besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₁ (y - z) -
              besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₂ (y - z)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : E, |besselDualityKernel δ z| * (3 * C * |s₁ - s₂|) := by
            refine integral_mono ((hi s₁ hs₁).sub (hi s₂ hs₂)).abs (hR.abs.mul_const _) fun z => ?_
            rw [← mul_sub, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (abs_cutTwoSubLapDeriv_sub_le hχ r_idx hs₁ hs₂ (y - z)).trans (by
              have hexp : Real.exp (-α * ‖y - z‖ ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖])
              have h1 : 3 * C * Real.exp (-α * ‖y - z‖ ^ 2) ≤ 3 * C := by
                nlinarith [hχ.1, hexp]
              exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
        _ = 3 * C * I_R * |s₁ - s₂| := by rw [integral_mul_const]; ring
    calc |∫ y in spatialBox h β_idx,
            (cutEtaDeriv δ (χ r_idx) ψ s₁ y - cutEtaDeriv δ (χ r_idx) ψ s₂ y) ∂volume|
        ≤ ∫ y in spatialBox h β_idx,
            |cutEtaDeriv δ (χ r_idx) ψ s₁ y - cutEtaDeriv δ (χ r_idx) ψ s₂ y| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y in spatialBox h β_idx, (3 * C * I_R * |s₁ - s₂|) ∂volume :=
          integral_mono ((hint s₁ hs₁).sub (hint s₂ hs₂)).abs (integrable_const _) hpt
      _ = 3 * C * I_R * V * |s₁ - s₂| := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]; dsimp only [V]; ring
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ η hη
  have hC_pos : 0 < C := hχ.1
  refine ⟨η / (3 * C * I_R * V + 1), by positivity, fun s hs hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |(∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ s y ∂volume) -
          (∫ y in spatialBox h β_idx, cutEtaDeriv δ (χ r_idx) ψ s₀ y ∂volume)|
      ≤ 3 * C * I_R * V * |s - s₀| := hLip s hs s₀ hs₀
    _ < (3 * C * I_R * V + 1) * (η / (3 * C * I_R * V + 1)) := by
        have hpos : 0 < 3 * C * I_R * V + 1 := by positivity
        have h1 : 3 * C * I_R * V * |s - s₀| ≤ (3 * C * I_R * V + 1) * |s - s₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hdist hpos)
    _ = η := mul_div_cancel₀ η (by positivity)

/-- Joint a.e. strong measurability of `(r, y) ↦ 1_{(0, t]}(r) cutEtaDeriv(t - r + ε, y)`. -/
theorem aestronglyMeasurable_cutEtaDeriv_prod {T t : ℝ≥0} (htT : t ≤ T)
    {δ ε C α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C α χ) (r_idx : ℕ) :
    AEStronglyMeasurable
      (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        (Set.Ioc (0 : ℝ≥0) t).indicator
          (fun r => cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) q.2) q.1)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
  have hC_pos : 0 < C := hχ.1
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  let u (r : ℝ≥0) : ℝ := max ((t : ℝ) - (r : ℝ)) 0 + ε
  have hu_mem (r : ℝ≥0) : u r ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) := by
    have h1 : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
    have h2 : (0 : ℝ) ≤ (r : ℝ) := NNReal.coe_nonneg r
    have hmax : max ((t : ℝ) - (r : ℝ)) 0 ≤ (T : ℝ) :=
      max_le (by linarith) (NNReal.coe_nonneg T)
    exact ⟨by linarith [le_max_right ((t : ℝ) - (r : ℝ)) 0], by linarith⟩
  have hLip (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε))
      (hs₂ : s₂ ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (y : E) :
      |cutEtaDeriv δ (χ r_idx) ψ s₁ y - cutEtaDeriv δ (χ r_idx) ψ s₂ y| ≤
        3 * C * I_R * |s₁ - s₂| := by
    have hi (s : ℝ) (hs : s ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) : Integrable
        (fun z : E => besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s (y - z))
        volume := by
      refine (hR.norm.const_mul (3 * C)).mono' (hR.aestronglyMeasurable.mul
        ((continuous_cutTwoSubLapDeriv hψ hcψ (half_pos hε) hχ r_idx hs).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, mul_comm (3 * C)]
      exact mul_le_mul_of_nonneg_left ((abs_cutTwoSubLapDeriv_le hχ r_idx hs (y - z)).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖]))
          (by linarith [hχ.1]))) (norm_nonneg _)
    simp only [cutEtaDeriv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub (hi s₁ hs₁) (hi s₂ hs₂)]
    calc |∫ z : E, (besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₁ (y - z) -
            besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₂ (y - z))|
        ≤ ∫ z : E, |besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₁ (y - z) -
            besselDualityKernel δ z * cutTwoSubLapDeriv (χ r_idx) ψ s₂ (y - z)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : E, |besselDualityKernel δ z| * (3 * C * |s₁ - s₂|) := by
          refine integral_mono ((hi s₁ hs₁).sub (hi s₂ hs₂)).abs (hR.abs.mul_const _) fun z => ?_
          rw [← mul_sub, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_cutTwoSubLapDeriv_sub_le hχ r_idx hs₁ hs₂ (y - z)).trans (by
            have hexp : Real.exp (-α * ‖y - z‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖])
            exact mul_le_mul_of_nonneg_right (by nlinarith [hχ.1, hexp]) (abs_nonneg _))
      _ = 3 * C * I_R * |s₁ - s₂| := by rw [integral_mul_const]; ring
  have hjoint_cont : Continuous (fun q : ℝ≥0 × E => cutEtaDeriv δ (χ r_idx) ψ (u q.1) q.2) := by
    have hu_cont : Continuous u :=
      ((continuous_const.sub NNReal.continuous_coe).max continuous_const).add continuous_const
    rw [continuous_iff_continuousAt]
    intro ⟨r₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro η hη
    have hcont_y := continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx (hu_mem r₀)
    obtain ⟨δ_y, hδy_pos, hδy⟩ :=
      Metric.continuousAt_iff.mp hcont_y.continuousAt (η / 2) (half_pos hη)
    obtain ⟨δ_r, hδr_pos, hδr⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt
      (η / (2 * (3 * C * I_R + 1))) (by positivity)
    refine ⟨min δ_r δ_y, lt_min hδr_pos hδy_pos, fun ⟨r, y⟩ hdist => ?_⟩
    have hr_d : dist r r₀ < δ_r := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
    have hy_d : dist y y₀ < δ_y := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have h1 := hLip (u r) (u r₀) (hu_mem r) (hu_mem r₀) y
    have h2 : |cutEtaDeriv δ (χ r_idx) ψ (u r₀) y - cutEtaDeriv δ (χ r_idx) ψ (u r₀) y₀| < η / 2 :=
      by simpa [Real.dist_eq] using hδy hy_d
    have h3 : 3 * C * I_R * |u r - u r₀| < η / 2 := by
      have hdu : |u r - u r₀| < η / (2 * (3 * C * I_R + 1)) := by
        simpa [Real.dist_eq] using hδr hr_d
      have hpos : 0 < 3 * C * I_R + 1 := by positivity
      calc 3 * C * I_R * |u r - u r₀|
          ≤ (3 * C * I_R + 1) * |u r - u r₀| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (3 * C * I_R + 1) * (η / (2 * (3 * C * I_R + 1))) :=
            mul_lt_mul_of_pos_left hdu hpos
        _ = η / 2 := by field_simp [hpos.ne']
    rw [Real.dist_eq]
    calc |cutEtaDeriv δ (χ r_idx) ψ (u r) y - cutEtaDeriv δ (χ r_idx) ψ (u r₀) y₀|
        ≤ |cutEtaDeriv δ (χ r_idx) ψ (u r) y - cutEtaDeriv δ (χ r_idx) ψ (u r₀) y| +
            |cutEtaDeriv δ (χ r_idx) ψ (u r₀) y - cutEtaDeriv δ (χ r_idx) ψ (u r₀) y₀| := by
          simpa using abs_sub_le (cutEtaDeriv δ (χ r_idx) ψ (u r) y)
            (cutEtaDeriv δ (χ r_idx) ψ (u r₀) y) (cutEtaDeriv δ (χ r_idx) ψ (u r₀) y₀)
      _ < η / 2 + η / 2 := add_lt_add (lt_of_le_of_lt h1 h3) h2
      _ = η := add_halves η
  have hmeas_ind : MeasurableSet {q : ℝ≥0 × E | q.1 ∈ Set.Ioc (0 : ℝ≥0) t} :=
    measurableSet_Ioc.preimage measurable_fst
  have hind_sm : AEStronglyMeasurable
      ({q : ℝ≥0 × E | q.1 ∈ Set.Ioc (0 : ℝ≥0) t}.indicator
        (fun q : ℝ≥0 × E => cutEtaDeriv δ (χ r_idx) ψ (u q.1) q.2))
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume) :=
    hjoint_cont.aestronglyMeasurable.indicator hmeas_ind
  refine hind_sm.congr (.of_forall fun ⟨r, y⟩ => ?_)
  dsimp only
  by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) t
  · have hle : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hr.2
    rw [Set.indicator_of_mem (show (r, y) ∈ {q : ℝ≥0 × E | q.1 ∈ Set.Ioc (0 : ℝ≥0) t} from hr),
      Set.indicator_of_mem hr]
    dsimp only [u]
    rw [max_eq_left (sub_nonneg.mpr hle)]
  · rw [Set.indicator_of_notMem (show (r, y) ∉ {q : ℝ≥0 × E | q.1 ∈ Set.Ioc (0 : ℝ≥0) t} from hr),
      Set.indicator_of_notMem hr]

end CutEtaCalculus

/-! ### Section 2: FTC identity, Term 2a/2b bounds, and Term 3 cutoff tail bound -/

section FTCTerm2AndTerm3

variable {d : ℕ} {Ω : Type*}

private lemma lintegral_Ioc_dyadic_sum {T : ℝ≥0} (m : ℕ) (f : ℝ≥0 → ℝ≥0∞) :
    ∑ j ∈ range (2 ^ m),
      ∫⁻ s in Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)), f s ∂nnvolume =
    ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, f s ∂nnvolume := by
  have hind (k : ℕ) :
      ∑ j ∈ range k,
        ∫⁻ s in Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)), f s ∂nnvolume =
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) (dyadicTimeGrid T m k), f s ∂nnvolume := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (dyadicTimeGrid T m k))
          (Set.Ioc (dyadicTimeGrid T m k) (dyadicTimeGrid T m (k + 1))) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
      rw [← lintegral_union measurableSet_Ioc hdisj,
        Set.Ioc_union_Ioc_eq_Ioc zero_le (dyadicTimeGrid_monotone T m (Nat.le_succ k))]
  simpa [dyadicTimeGrid_end] using hind (2 ^ m)

/-- Disjointness of distinct dyadic half-open intervals. -/
theorem dyadic_Ioc_disjoint {T : ℝ≥0} {m i j : ℕ} (hij : i ≠ j)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))) :
    s ∉ Set.Ioc (dyadicTimeGrid T m i) (dyadicTimeGrid T m (i + 1)) := by
  intro hi
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_lt_of_ge (hi.2.trans (dyadicTimeGrid_monotone T m (Nat.succ_le_of_lt hlt))) hs.1
  · exact not_lt_of_ge (hs.2.trans (dyadicTimeGrid_monotone T m (Nat.succ_le_of_lt hgt))) hi.1

/-- `L²` BDG pairing bound for `cylElemIntegral` with step-dependent bounded `L¹` kernels. -/
theorem lintegral_enorm_cylElemIntegral_pair_sq_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T r : ℝ≥0} (hrT : r ≤ T)
    {p h K₁ K₂ : ℝ} (hp : 2 ≤ p) (hh : 0 < h)
    {m K : ℕ} {S : Finset (Fin d → ℤ)} {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun s => β k s ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α))
    (ha_bdd : ∃ M_a : ℝ, ∀ i ω k α, |a i ω k α| ≤ M_a)
    {η : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_am : ∀ i < 2 ^ m, AEStronglyMeasurable (η i) volume)
    (hη_L1 : ∀ i < 2 ^ m, ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖η i y‖ₑ ∂volume ≤ ENNReal.ofReal K₁)
    (hη_bdd : ∀ i < 2 ^ m, ∀ y : EuclideanSpace ℝ (Fin d), |η i y| ≤ K₂) :
    let E := EuclideanSpace ℝ (Fin d)
    let u := dyadicTimeGrid T m
    ∫⁻ ω, ‖cylElemIntegral β u (2 ^ m) K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * η i y) r ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (bdgConst 2) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖spatialElemField u (2 ^ m) K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂nnvolume ∂P) ^ (2 / p)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E u
  let N := 2 ^ m
  let c (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    ∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * η i y
  have hc_eq (i : ℕ) (hi : i < N) (ω : Ω) (k : ℕ) :
      c i ω k = ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α, η i y ∂volume :=
    (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α) (hη_am i hi) (hη_bdd i hi)).2
  have hc_sm (i : ℕ) (hi : i < N) (k : ℕ) (_ : k < K) :
      StronglyMeasurable[ℱ (u i)] (fun ω => c i ω k) := by
    have heq : (fun ω => c i ω k) =
        fun ω => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α, η i y ∂volume :=
      funext fun ω => hc_eq i hi ω k
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum S fun α _ => (ha_sm i k α).mul_const _
  obtain ⟨M_a, hM_a⟩ := ha_bdd
  have hc_bdd (i : ℕ) (hi : i < N) (k : ℕ) (_ : k < K) : ∃ M : ℝ, ∀ ω, |c i ω k| ≤ M := by
    refine ⟨∑ α ∈ S, max M_a 0 * (K₂ * (volume (spatialBox h α)).toReal), fun ω => ?_⟩
    rw [hc_eq i hi ω k]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ((hM_a i ω k α).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
    have hfin : volume (spatialBox h α) < ⊤ := volume_spatialBox_lt_top hh α
    have hint : IntegrableOn (η i) (spatialBox h α) volume :=
      (integrableOn_const (C := K₂) (hs := hfin.ne)).mono' (hη_am i hi).restrict
        (.of_forall fun y => by simpa [Real.norm_eq_abs] using hη_bdd i hi y)
    calc |∫ y in spatialBox h α, η i y ∂volume|
        ≤ ∫ y in spatialBox h α, |η i y| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ _y in spatialBox h α, K₂ ∂volume :=
          integral_mono hint.abs (integrableOn_const (hs := hfin.ne)) (hη_bdd i hi)
      _ = K₂ * (volume (spatialBox h α)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hbdg := lintegral_enorm_cylElemIntegral_rpow_le hβ hβ_cont
    ((dyadicTimeGrid_monotone T m).monotoneOn _) hc_sm hc_bdd two_pos r
  have h22 : (2 : ℝ) / 2 = 1 := by norm_num
  simp_rw [h22, ENNReal.rpow_one] at hbdg
  let K_step (s : ℝ≥0) (y : E) : ℝ :=
    ∑ i ∈ range N, (Set.Ioc (u i) (u (i + 1))).indicator (fun _ => η i y) s
  have hK_am : AEStronglyMeasurable (fun q : ℝ≥0 × E => K_step q.1 q.2)
      ((nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)).prod volume) := by
    refine Finset.aestronglyMeasurable_fun_sum (range N) fun i hi => ?_
    have heq : (fun q : ℝ≥0 × E => (Set.Ioc (u i) (u (i + 1))).indicator (fun _ => η i q.2) q.1) =
        ((Set.Ioc (u i) (u (i + 1))) ×ˢ (Set.univ : Set E)).indicator
          (fun q : ℝ≥0 × E => η i q.2) := by
      ext ⟨s, y⟩; by_cases hs : s ∈ Set.Ioc (u i) (u (i + 1)) <;> simp [hs]
    rw [heq]
    exact ((hη_am i (mem_range.mp hi)).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hK_eval (i : ℕ) (hi : i ∈ range N) {s : ℝ≥0} (hs : s ∈ Set.Ioc (u i) (u (i + 1))) (y : E) :
      K_step s y = η i y := by
    dsimp only [K_step]
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hs]
    · intro j _ hji; rw [Set.indicator_of_notMem (dyadic_Ioc_disjoint hji hs)]
    · intro hni; exact absurd hi hni
  have hK_L1 (s : ℝ≥0) (_ : s ∈ Set.Ioc (0 : ℝ≥0) T) :
      ∫⁻ y : E, ‖K_step s y‖ₑ ∂volume ≤ ENNReal.ofReal K₁ := by
    by_cases hex : ∃ i ∈ range N, s ∈ Set.Ioc (u i) (u (i + 1))
    · rcases hex with ⟨i, hi, hsi⟩
      simp_rw [hK_eval i hi hsi]; exact hη_L1 i (mem_range.mp hi)
    · have h0 (y : E) : K_step s y = 0 := Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (fun hsi => hex ⟨i, hi, hsi⟩) _
      simp_rw [h0]; simp
  have hK_bdd (s : ℝ≥0) (_ : s ∈ Set.Ioc (0 : ℝ≥0) T) (y : E) :
      ‖K_step s y‖ₑ ≤ ENNReal.ofReal K₂ := by
    by_cases hex : ∃ i ∈ range N, s ∈ Set.Ioc (u i) (u (i + 1))
    · rcases hex with ⟨i, hi, hsi⟩
      rw [hK_eval i hi hsi, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hη_bdd i (mem_range.mp hi) y)
    · have h0 : K_step s y = 0 := Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (fun hsi => hex ⟨i, hi, hsi⟩) _
      rw [h0]; simp
  have hQ_le (ω : Ω) : ENNReal.ofReal (cylElemQuadVar u N K c r ω) ≤
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
        (∑' k : ℕ, ‖∫ y : E, spatialElemField u N K h S a s ω k y * K_step s y‖ₑ ^ (2 : ℝ))
          ∂nnvolume := by
    have hmono := cylElemQuadVar_mono (n := N) (K := K)
      ((dyadicTimeGrid_monotone T m).monotoneOn (Set.Iic N)) c ω hrT
    refine (ENNReal.ofReal_le_ofReal hmono).trans ?_
    dsimp only
    rw [cylElemQuadVar_def]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sub_nonneg.mpr (min_le_min_left (T : ℝ)
          (NNReal.coe_le_coe.mpr (dyadicTimeGrid_monotone T m (Nat.le_succ i)))))]
    rw [← lintegral_Ioc_dyadic_sum m]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : i + 1 ≤ N := Nat.succ_le_of_lt (mem_range.mp hi)
    have hmin1 : min (T : ℝ) (u (i + 1) : ℝ) = (u (i + 1) : ℝ) :=
      min_eq_right (NNReal.coe_le_coe.mpr (dyadicTimeGrid_le_T T m hi1))
    have hmin0 : min (T : ℝ) (u i : ℝ) = (u i : ℝ) :=
      min_eq_right (NNReal.coe_le_coe.mpr (dyadicTimeGrid_le_T T m ((Nat.le_succ i).trans hi1)))
    rw [hmin1, hmin0, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    have hvol : ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) =
        nnvolume (Set.Ioc (u i) (u (i + 1))) := by
      rw [nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
        NNReal.coe_sub (dyadicTimeGrid_monotone T m (Nat.le_succ i))]
    rw [hvol, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have hterm_eq (k : ℕ) (hk : k ∈ range K) :
        ENNReal.ofReal ((c i ω k) ^ 2) =
          ‖∫ y : E, spatialElemField u N K h S a s ω k y * K_step s y‖ₑ ^ (2 : ℝ) := by
      have hsf (y : E) : spatialElemField u N K h S a s ω k y =
          ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y := by
        rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def,
          ite_eq_left (mem_range.mp hk)]
        rw [Finset.sum_eq_single i]
        · rw [Set.indicator_of_mem hs]
        · intro j _ hji; rw [Set.indicator_of_notMem (dyadic_Ioc_disjoint hji hs)]
        · intro hni; exact absurd hi hni
      have heq : (∫ y : E, spatialElemField u N K h S a s ω k y * K_step s y) = c i ω k := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only; rw [hsf y, hK_eval i hi hs y]
      rw [heq, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    simp_rw [Finset.sum_congr rfl hterm_eq]
    exact sum_le_tsum (range K)
  have hH_sm (k : ℕ) : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × E => spatialElemField u N K h S a q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)) :=
    (spatialElemField_joint_stronglyMeasurable
      (fun i _ k _ α _ => (ha_sm i k α).mono (ℱ.le _)) k).aestronglyMeasurable
  exact hbdg.trans (mul_le_mul_of_nonneg_left
    ((lintegral_mono hQ_le).trans
      (lintegral_enorm_ell2_pair_sq_le hp hK_am hK_L1 hK_bdd hH_sm)) zero_le)

/-- Fundamental-theorem-of-calculus identity for elementary cylindrical integrals against
`cutEta`. -/
theorem ftc_elem_identity {T t : ℝ≥0} (htT : t ≤ T) {δ ε C_χ α_χ h : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K M : ℕ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω)) (ω : Ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let u := dyadicTimeGrid T m
    let N := 2 ^ m
    let J_phi (j : ℕ) (r : ℝ≥0) : ℝ := cylElemIntegral β u N K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) y) r ω
    let J' (r : ℝ≥0) : ℝ := cylElemIntegral β u N K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) r ω
    IntegrableOn J' (Set.Ioc (0 : ℝ≥0) t) nnvolume ∧
    J_phi (M + 1) t + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ∂nnvolume =
      cylElemIntegral β u N K (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ (max ((t : ℝ) - (u i : ℝ)) 0 + ε) y) t ω -
      ∑ i ∈ range N, ∑ k ∈ range K,
        ∫ r in Set.Ioc (min t (u i)) (min t (u (i + 1))),
          (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
            (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume := by
  intro E u N J_phi J'
  let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hmem (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (t : ℝ)) :
      (t : ℝ) - r + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hmem_oo (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) (t : ℝ)) :
      (t : ℝ) - r + ε ∈ Set.Ioo (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hη_bdd (s : ℝ) (hs : s ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (y : E) :
      |cutEta δ (χ r_idx) ψ s y| ≤ 3 * C_χ * I_R := by
    have hG := integrable_exp_neg_mul_norm_sq (d := d) hχ.2.1
    have hint : Integrable (cutTwoSubLap (χ r_idx) ψ s) volume :=
      (hG.const_mul (3 * C_χ)).mono' (continuous_cutTwoSubLap hχ r_idx hs).aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using abs_cutTwoSubLap_le hχ r_idx hs z)
    have hbd (z : E) : |cutTwoSubLap (χ r_idx) ψ s z| ≤ 3 * C_χ :=
      (abs_cutTwoSubLap_le hχ r_idx hs z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    exact ((besselDualityKernel_conv_bounds hδ0 hδ1 hint hbd).2.2 y).trans_eq (by ring)
  have hbox_deriv (i : ℕ) (k : ℕ) (r : ℝ≥0) (hr : r ∈ Set.Icc (0 : ℝ≥0) t) :
      (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) =
        ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y ∂volume := by
    have hs := hmem (r : ℝ) ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr hr.2⟩
    exact (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hs).aestronglyMeasurable
      (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hs).2).2
  have hbox_eta (i : ℕ) (k : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) :
      (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ s y) =
        ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α, cutEta δ (χ r_idx) ψ s y ∂volume :=
    (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEta hδ0 hδ1 hχ r_idx hs).aestronglyMeasurable (hη_bdd s hs)).2
  have hcont_c (i : ℕ) (k : ℕ) :
      ContinuousOn (fun r : ℝ≥0 => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) (Set.Icc (0 : ℝ≥0) t) := by
    refine (continuousOn_finsetSum S fun α _ => continuousOn_const.mul ?_).congr
      (fun r hr => hbox_deriv i k r hr)
    refine (continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α).comp
      ((continuous_const.sub NNReal.continuous_coe).add continuous_const).continuousOn
      fun r hr => hmem (r : ℝ) ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr hr.2⟩
  have hcont_term (i : ℕ) (k : ℕ) :
      ContinuousOn (fun r : ℝ≥0 =>
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω)) (Set.Icc (0 : ℝ≥0) t) :=
    (hcont_c i k).mul
      ((((hβ_cont k ω).comp (continuous_id.min continuous_const)).sub
        ((hβ_cont k ω).comp (continuous_id.min continuous_const))).continuousOn)
  have hint_term (i : ℕ) (k : ℕ) :
      IntegrableOn (fun r : ℝ≥0 =>
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω)) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hcont_term i k).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hJ'_int : IntegrableOn J' (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_term i k
  refine ⟨hJ'_int, ?_⟩
  have hlast_t : weakTimeGrid t M (M + 1) = t := by
    simp only [weakTimeGrid_def]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)), one_mul]
  have hJphi_eq : J_phi (M + 1) t = ∑ i ∈ range N, ∑ k ∈ range K,
      (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
        cutEta δ (χ r_idx) ψ ε y) * (β k (min t (u (i + 1))) ω - β k (min t (u i)) ω) := by
    dsimp only [J_phi]; rw [cylElemIntegral_def, hlast_t, sub_self, zero_add]
  have hJ'_sum : ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ∂nnvolume =
      ∑ i ∈ range N, ∑ k ∈ range K, ∫ r in Set.Ioc (0 : ℝ≥0) t,
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) ∂nnvolume := by
    have hJ'_rw : ∀ r, J' r = ∑ i ∈ range N, ∑ k ∈ range K,
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) := fun r => cylElemIntegral_def ..
    simp_rw [hJ'_rw]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint_term i k]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hint_term i k
  rw [hJphi_eq, hJ'_sum, ← Finset.sum_add_distrib, cylElemIntegral_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  set a_i := min t (u i); set b_i := min t (u (i + 1))
  have hab : a_i ≤ b_i := min_le_min_left t (dyadicTimeGrid_monotone T m (Nat.le_succ i))
  have hbt : b_i ≤ t := min_le_left t _
  have hat : a_i ≤ t := hab.trans hbt
  let c_d (r : ℝ≥0) : ℝ := ∫ y : E,
    (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
      cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y
  have hint_cd : IntegrableOn c_d (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
    ((hcont_c i k).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsplit : ∫ r in Set.Ioc (0 : ℝ≥0) t,
      c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) ∂nnvolume =
      (∫ r in Set.Ioc a_i t, c_d r ∂nnvolume) * (β k b_i ω - β k a_i ω) -
      ∫ r in Set.Ioc a_i b_i, c_d r * (β k b_i ω - β k r ω) ∂nnvolume := by
    have hIoc1 : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 a_i ∪ Set.Ioc a_i t :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le hat).symm
    have hIoc2 : Set.Ioc a_i t = Set.Ioc a_i b_i ∪ Set.Ioc b_i t :=
      (Set.Ioc_union_Ioc_eq_Ioc hab hbt).symm
    have hdisj1 : Disjoint (Set.Ioc (0 : ℝ≥0) a_i) (Set.Ioc a_i t) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
    have hdisj2 : Disjoint (Set.Ioc a_i b_i) (Set.Ioc b_i t) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
    have h0 : ∫ r in Set.Ioc (0 : ℝ≥0) a_i,
        c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) ∂nnvolume = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hru : r ≤ u i := hr.2.trans (min_le_right t _)
      have hru1 : r ≤ u (i + 1) := hru.trans (dyadicTimeGrid_monotone T m (Nat.le_succ i))
      rw [min_eq_left hru1, min_eq_left hru, sub_self, mul_zero]
    have hmid : ∫ r in Set.Ioc a_i b_i,
        c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) ∂nnvolume =
        (∫ r in Set.Ioc a_i b_i, c_d r ∂nnvolume) * (β k b_i ω - β k a_i ω) -
        ∫ r in Set.Ioc a_i b_i, c_d r * (β k b_i ω - β k r ω) ∂nnvolume := by
      have hcongr : Set.EqOn
          (fun r => c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω))
          (fun r => c_d r * (β k b_i ω - β k a_i ω) - c_d r * (β k b_i ω - β k r ω))
          (Set.Ioc a_i b_i) := fun r hr => by
        have hlt_t : a_i < t := hr.1.trans_le (hr.2.trans hbt)
        have hui_lt : u i < t := by
          by_contra hge
          exact hlt_t.ne (min_eq_left (not_lt.mp hge))
        have hai_eq : a_i = u i := min_eq_right hui_lt.le
        have hru : u i ≤ r := hai_eq ▸ hr.1.le
        have hru1 : r ≤ u (i + 1) := hr.2.trans (min_le_right t _)
        dsimp only
        rw [min_eq_left hru1, min_eq_right hru, ← hai_eq]; ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      have h1 : IntegrableOn (fun r => c_d r * (β k b_i ω - β k a_i ω))
          (Set.Ioc a_i b_i) nnvolume :=
        (hint_cd.mono_set (Set.Ioc_subset_Ioc zero_le hbt)).mul_const _
      have h2 : IntegrableOn (fun r => c_d r * (β k b_i ω - β k r ω))
          (Set.Ioc a_i b_i) nnvolume := by
        have hc : ContinuousOn (fun r => c_d r * (β k b_i ω - β k r ω)) (Set.Icc a_i b_i) :=
          ((hcont_c i k).mono (Set.Icc_subset_Icc zero_le hbt)).mul
            (continuousOn_const.sub (hβ_cont k ω).continuousOn)
        exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [integral_sub h1 h2, integral_mul_const]
    have htop : ∫ r in Set.Ioc b_i t,
        c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) ∂nnvolume =
        (∫ r in Set.Ioc b_i t, c_d r ∂nnvolume) * (β k b_i ω - β k a_i ω) := by
      have hcongr : Set.EqOn
          (fun r => c_d r * (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω))
          (fun r => c_d r * (β k b_i ω - β k a_i ω)) (Set.Ioc b_i t) := fun r hr => by
        have hlt_t : b_i < t := hr.1.trans_le hr.2
        have hui1_lt : u (i + 1) < t := by
          by_contra hge
          exact hlt_t.ne (min_eq_left (not_lt.mp hge))
        have hbi_eq : b_i = u (i + 1) := min_eq_right hui1_lt.le
        have hai_eq : a_i = u i :=
          min_eq_right ((dyadicTimeGrid_monotone T m (Nat.le_succ i)).trans hui1_lt.le)
        dsimp only
        rw [min_eq_right (hbi_eq ▸ hr.1.le), min_eq_right (hai_eq ▸ (hab.trans hr.1.le)),
          ← hbi_eq, ← hai_eq]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_mul_const]
    rw [hIoc1, setIntegral_union hdisj1 measurableSet_Ioc
        ((hint_term i k).mono_set (Set.Ioc_subset_Ioc_right hat))
        ((hint_term i k).mono_set (Set.Ioc_subset_Ioc_left zero_le)),
      h0, zero_add, hIoc2, setIntegral_union hdisj2 measurableSet_Ioc
        ((hint_term i k).mono_set (Set.Ioc_subset_Ioc zero_le hbt))
        ((hint_term i k).mono_set (Set.Ioc_subset_Ioc_left zero_le)),
      hmid, htop, setIntegral_union hdisj2 measurableSet_Ioc
        (hint_cd.mono_set (Set.Ioc_subset_Ioc zero_le hbt))
        (hint_cd.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
    ring
  have hftc : ∫ r in Set.Ioc a_i t, c_d r ∂nnvolume =
      (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ (max ((t : ℝ) - (u i : ℝ)) 0 + ε) y) -
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ ε y) := by
    have hmax_eq : (t : ℝ) - (a_i : ℝ) + ε = max ((t : ℝ) - (u i : ℝ)) 0 + ε := by
      dsimp only [a_i]; rcases le_total (u i) t with hle | hle
      · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle)), sub_self]
    rw [← hmax_eq,
      hbox_eta i k _ (hmem (a_i : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hat⟩),
      hbox_eta i k ε (by simpa using hmem (t : ℝ) ⟨NNReal.coe_nonneg t, le_rfl⟩),
      ← Finset.sum_sub_distrib]
    have hcongr_cd : Set.EqOn c_d
        (fun r => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y ∂volume) (Set.Ioc a_i t) :=
      fun r hr => hbox_deriv i k r ⟨zero_le, hr.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_cd]
    have hint_α (α : Fin d → ℤ) : IntegrableOn (fun r : ℝ≥0 => a i ω k α *
        ∫ y in spatialBox h α, cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y ∂volume)
        (Set.Ioc a_i t) nnvolume := by
      have hc : ContinuousOn (fun r : ℝ≥0 => a i ω k α *
          ∫ y in spatialBox h α, cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y ∂volume)
          (Set.Icc a_i t) := continuousOn_const.mul
        ((continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α).comp
          ((continuous_const.sub NNReal.continuous_coe).add continuous_const).continuousOn
          fun r hr => hmem (r : ℝ) ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr hr.2⟩)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [integral_finsetSum S fun α _ => hint_α α]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, ← mul_sub]
    congr 1
    let g_α (r : ℝ) : ℝ := ∫ y in spatialBox h α,
      cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - r + ε) y ∂volume
    let g_α_c (r : ℝ) : ℝ := g_α (min (max r 0) (t : ℝ))
    have hg_c_cont : Continuous g_α_c := by
      have hclamp : Continuous (fun r : ℝ => (t : ℝ) - min (max r 0) (t : ℝ) + ε) :=
        (continuous_const.sub ((continuous_id.max continuous_const).min continuous_const)).add
          continuous_const
      exact (continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α
        ).comp_continuous hclamp fun r =>
          hmem (min (max r 0) (t : ℝ))
            ⟨le_min (le_max_right _ _) (NNReal.coe_nonneg t), min_le_right _ _⟩
    have hnn_eq : (∫ r in Set.Ioc a_i t, g_α (r : ℝ) ∂nnvolume) =
        ∫ r in (a_i : ℝ)..(t : ℝ), g_α r := by
      have hc1 : Set.EqOn (fun r : ℝ≥0 => g_α (r : ℝ)) (fun r : ℝ≥0 => g_α_c (r : ℝ))
          (Set.Ioc a_i t) := fun r hr => by
        dsimp only [g_α_c]
        rw [max_eq_left (NNReal.coe_nonneg r), min_eq_left (NNReal.coe_le_coe.mpr hr.2)]
      have hc2 : Set.EqOn g_α_c g_α (Set.Ioc (a_i : ℝ) (t : ℝ)) := fun r hr => by
        dsimp only [g_α_c]
        rw [max_eq_left ((NNReal.coe_nonneg a_i).trans hr.1.le), min_eq_left hr.2]
      rw [setIntegral_congr_fun measurableSet_Ioc hc1,
        integral_Ioc_nnvolume_eq_volume hg_c_cont.aestronglyMeasurable,
        setIntegral_congr_fun measurableSet_Ioc hc2,
        intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hat)]
    rw [hnn_eq]
    have hderiv (r : ℝ) (hr : r ∈ Set.uIcc (a_i : ℝ) (t : ℝ)) :
        HasDerivAt (fun x => -(∫ y in spatialBox h α,
          cutEta δ (χ r_idx) ψ ((t : ℝ) - x + ε) y ∂volume)) (g_α r) r := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hat)] at hr
      have hr0 : r ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨(NNReal.coe_nonneg a_i).trans hr.1, hr.2⟩
      have h1 := hasDerivAt_boxIntegral_cutEta hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α
        (hmem_oo r hr0)
      have h2 : HasDerivAt (fun x : ℝ => (t : ℝ) - x + ε) (-1) r := by
        simpa using ((hasDerivAt_const r (t : ℝ)).sub (hasDerivAt_id r)).add_const ε
      have h3 : HasDerivAt (fun x => -(∫ y in spatialBox h α,
          cutEta δ (χ r_idx) ψ ((t : ℝ) - x + ε) y ∂volume)) (-(g_α r * -1)) r :=
        ((h1.comp r h2).neg).congr_of_eventuallyEq (.of_forall fun _ => rfl)
      have heq : -(g_α r * -1) = g_α r := by ring
      exact heq ▸ h3
    have hcont_g : ContinuousOn g_α (Set.uIcc (a_i : ℝ) (t : ℝ)) := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hat)]
      exact (continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α).comp
        ((continuous_const.sub continuous_id).add continuous_const).continuousOn
        fun r hr => hmem r ⟨(NNReal.coe_nonneg a_i).trans hr.1, hr.2⟩
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable
    simpa only [sub_self, zero_add, sub_neg_eq_add, neg_add_eq_sub] using hres
  rw [hsplit, hftc]; ring


end FTCTerm2AndTerm3

end ProbabilityTheory
