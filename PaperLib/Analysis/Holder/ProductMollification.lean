/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import PaperLib.Analysis.Convolution.HolderMollifier

import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Product Algebra and Global Radial Mollification Rates

This module establishes two complementary tools for Hölder-continuous maps under standard Lean
axioms:

1. **Product algebra in seminormed rings**: bounded `(C, α)`-Hölder maps from a pseudometric space
   into an arbitrary (not necessarily commutative) seminormed ring are closed under pointwise
   multiplication with quantitative Hölder constant `M₁ * C₂ + M₂ * C₁`, submultiplicative
   supremum-plus-Hölder norm estimate, and extended `ℝ≥0∞` Hölder seminorm product bound.
2. **Global radial mollification rates**: for globally `(κ, α)`-Hölder functions (`α > 0`) on a
   finite-dimensional real inner product space, the Haar-rescaled radial mollification `u^\delta`
   satisfies uniform `O(δ ^ α)` approximation, `O(δ ^ (α - 1))` first-derivative bounds,
   `O(δ ^ (α - 2))` second-derivative bounds, and pointwise convergence as `δ → 0⁺`, in both
   `HolderWith` and `eHolderNorm` forms.

## Main results

- `PaperLib.Analysis.Holder.holderOnWith_mul`: product rule for bounded `HolderOnWith` maps into a
  seminormed ring.
- `PaperLib.Analysis.Holder.holderWith_mul`: global product rule for bounded `HolderWith` maps into
  a seminormed ring.
- `PaperLib.Analysis.Holder.holderOnWith_mul_submultiplicative`,
  `PaperLib.Analysis.Holder.holderWith_mul_submultiplicative`: submultiplicative Hölder-algebra
  bounds combining supremum and Hölder constants.
- `PaperLib.Analysis.Holder.eHolderNorm_mul_le`: extended `ℝ≥0∞` Hölder seminorm product inequality
  `eHolderNorm α (f * g) ≤ M₁ * eHolderNorm α g + M₂ * eHolderNorm α f`.
- `PaperLib.Analysis.Holder.abs_radialMollification_sub_le_of_holderWith`,
  `PaperLib.Analysis.Holder.norm_fderiv_radialMollification_le_of_holderWith`,
  `PaperLib.Analysis.Holder.norm_iteratedFDeriv_two_radialMollification_le_of_holderWith`,
  `PaperLib.Analysis.Holder.tendsto_radialMollification_of_holderWith`: quantitative `C⁰`, `C¹`,
  `C²` blowup rates and pointwise convergence as `δ → 0⁺` for globally Hölder functions.
- `PaperLib.Analysis.Holder.abs_radialMollification_sub_le_of_eHolderNorm_le`,
  `PaperLib.Analysis.Holder.norm_fderiv_radialMollification_le_of_eHolderNorm_le`,
  `PaperLib.Analysis.Holder.norm_iteratedFDeriv_two_radialMollification_le_of_eHolderNorm_le`,
  `PaperLib.Analysis.Holder.tendsto_radialMollification_of_eHolderNorm_le`: `eHolderNorm`-indexed
  counterparts of the radial mollification bounds.

## References

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, Chapter 4, doi:10.1007/978-3-642-61798-0.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Textbooks in Mathematics, CRC Press, Boca Raton, FL, 2015, Chapter 4,
  doi:10.1201/b18333.

## Tags

Hölder continuity, Hölder seminorm, Banach algebra, radial mollifier, approximation rate
-/

public section

namespace PaperLib.Analysis.Holder

open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal

/-! ### Section 1: Product Algebra for Bounded Hölder Maps into Seminormed Rings -/

section ProductAlgebra

/-- Product rule for bounded Hölder functions on a subset `s ⊆ X` taking values in an arbitrary
seminormed ring `A`. -/
theorem holderOnWith_mul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    {C₁ C₂ M₁ M₂ α : ℝ≥0} {f g : X → A} {s : Set X}
    (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s)
    (hfM : ∀ x ∈ s, ‖f x‖ ≤ M₁) (hgM : ∀ x ∈ s, ‖g x‖ ≤ M₂) :
    HolderOnWith (M₁ * C₂ + M₂ * C₁) α (f * g) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hfg : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by
    noncomm_ring
  have h1 : ‖f x * (g x - g y)‖ ≤ (M₁ : ℝ) * ((C₂ : ℝ) * dist x y ^ (α : ℝ)) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul (hfM x hx) ?_ (norm_nonneg _) M₁.coe_nonneg
    simpa only [dist_eq_norm] using hg.dist_le hx hy
  have h2 : ‖(f x - f y) * g y‖ ≤ ((C₁ : ℝ) * dist x y ^ (α : ℝ)) * (M₂ : ℝ) := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ?_ (hgM y hy) (norm_nonneg _)
      (mul_nonneg C₁.coe_nonneg (Real.rpow_nonneg dist_nonneg _))
    simpa only [dist_eq_norm] using hf.dist_le hx hy
  calc dist ((f * g) x) ((f * g) y)
      = ‖f x * g x - f y * g y‖ := dist_eq_norm _ _
    _ = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by rw [hfg]
    _ ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ ≤ (M₁ : ℝ) * ((C₂ : ℝ) * dist x y ^ (α : ℝ)) +
          ((C₁ : ℝ) * dist x y ^ (α : ℝ)) * (M₂ : ℝ) := add_le_add h1 h2
    _ = ((M₁ * C₂ + M₂ * C₁ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast; ring

/-- Global product rule for bounded Hölder functions into any seminormed ring `A`. -/
theorem holderWith_mul {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    {C₁ C₂ M₁ M₂ α : ℝ≥0} {f g : X → A}
    (hf : HolderWith C₁ α f) (hg : HolderWith C₂ α g)
    (hfM : ∀ x, ‖f x‖ ≤ M₁) (hgM : ∀ x, ‖g x‖ ≤ M₂) :
    HolderWith (M₁ * C₂ + M₂ * C₁) α (f * g) := by
  rw [← holderOnWith_univ]
  exact holderOnWith_mul (hf.holderOnWith univ) (hg.holderOnWith univ)
    (fun x _ ↦ hfM x) (fun x _ ↦ hgM x)

/-- Submultiplicative Hölder-algebra estimate on a subset `s ⊆ X`: both the uniform bound `M₁ * M₂`
and the Hölder constant `M₁ * C₂ + M₂ * C₁` combine under
`M₁ * M₂ + (M₁ * C₂ + M₂ * C₁) ≤ (M₁ + C₁) * (M₂ + C₂)`. -/
theorem holderOnWith_mul_submultiplicative {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    {C₁ C₂ M₁ M₂ α : ℝ≥0} {f g : X → A} {s : Set X}
    (hf : HolderOnWith C₁ α f s) (hg : HolderOnWith C₂ α g s)
    (hfM : ∀ x ∈ s, ‖f x‖ ≤ M₁) (hgM : ∀ x ∈ s, ‖g x‖ ≤ M₂) :
    (∀ x ∈ s, ‖(f * g) x‖ ≤ (M₁ * M₂ : ℝ≥0)) ∧
    HolderOnWith (M₁ * C₂ + M₂ * C₁) α (f * g) s ∧
    M₁ * M₂ + (M₁ * C₂ + M₂ * C₁) ≤ (M₁ + C₁) * (M₂ + C₂) := by
  refine ⟨fun x hx ↦ ?_, holderOnWith_mul hf hg hfM hgM, ?_⟩
  · simpa [NNReal.coe_mul] using
      (norm_mul_le (f x) (g x)).trans (mul_le_mul (hfM x hx) (hgM x hx) (norm_nonneg _)
        M₁.coe_nonneg)
  · calc M₁ * M₂ + (M₁ * C₂ + M₂ * C₁)
        ≤ M₁ * M₂ + (M₁ * C₂ + M₂ * C₁) + C₁ * C₂ := le_self_add
      _ = (M₁ + C₁) * (M₂ + C₂) := by ring

/-- Global submultiplicative Hölder-algebra estimate for bounded Hölder functions into any
seminormed ring `A`. -/
theorem holderWith_mul_submultiplicative {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A]
    {C₁ C₂ M₁ M₂ α : ℝ≥0} {f g : X → A}
    (hf : HolderWith C₁ α f) (hg : HolderWith C₂ α g)
    (hfM : ∀ x, ‖f x‖ ≤ M₁) (hgM : ∀ x, ‖g x‖ ≤ M₂) :
    (∀ x, ‖(f * g) x‖ ≤ (M₁ * M₂ : ℝ≥0)) ∧
    HolderWith (M₁ * C₂ + M₂ * C₁) α (f * g) ∧
    M₁ * M₂ + (M₁ * C₂ + M₂ * C₁) ≤ (M₁ + C₁) * (M₂ + C₂) := by
  obtain ⟨hM, hH, hsub⟩ := holderOnWith_mul_submultiplicative
    (hf.holderOnWith univ) (hg.holderOnWith univ) (fun x _ ↦ hfM x) (fun x _ ↦ hgM x)
  exact ⟨fun x ↦ hM x (mem_univ x), holderOnWith_univ.mp hH, hsub⟩

/-- Extended Hölder seminorm product bound in `ℝ≥0∞`: if `‖f x‖ₑ ≤ M₁` and `‖g x‖ₑ ≤ M₂`
everywhere, then `eHolderNorm α (f * g) ≤ M₁ * eHolderNorm α g + M₂ * eHolderNorm α f`. -/
theorem eHolderNorm_mul_le {X A : Type*} [MetricSpace X] [SeminormedRing A]
    {α : ℝ≥0} {f g : X → A} {M₁ M₂ : ℝ≥0∞}
    (hfM : ∀ x, ‖f x‖ₑ ≤ M₁) (hgM : ∀ x, ‖g x‖ₑ ≤ M₂) :
    eHolderNorm α (f * g) ≤ M₁ * eHolderNorm α g + M₂ * eHolderNorm α f := by
  refine eHolderNorm_le_iff.mpr fun x y ↦ ?_
  have hfg : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by
    noncomm_ring
  have henorm_mul : ∀ a b : A, ‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := fun a b ↦ by
    simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul] using
      ENNReal.coe_le_coe.mpr (nnNorm_mul_le a b)
  have h1 : ‖f x * (g x - g y)‖ₑ ≤ M₁ * (eHolderNorm α g * edist x y ^ (α : ℝ)) := by
    refine (henorm_mul _ _).trans ?_
    refine mul_le_mul' (hfM x) ?_
    simpa only [eDist_eq_eNorm_sub] using edist_le_eHolderNorm_mul α g x y
  have h2 : ‖(f x - f y) * g y‖ₑ ≤ (eHolderNorm α f * edist x y ^ (α : ℝ)) * M₂ := by
    refine (henorm_mul _ _).trans ?_
    refine mul_le_mul' ?_ (hgM y)
    simpa only [eDist_eq_eNorm_sub] using edist_le_eHolderNorm_mul α f x y
  calc edist ((f * g) x) ((f * g) y)
      = ‖f x * g x - f y * g y‖ₑ := eDist_eq_eNorm_sub _ _
    _ = ‖f x * (g x - g y) + (f x - f y) * g y‖ₑ := by rw [hfg]
    _ ≤ ‖f x * (g x - g y)‖ₑ + ‖(f x - f y) * g y‖ₑ := eNorm_add_le _ _
    _ ≤ M₁ * (eHolderNorm α g * edist x y ^ (α : ℝ)) +
          (eHolderNorm α f * edist x y ^ (α : ℝ)) * M₂ := add_le_add h1 h2
    _ = (M₁ * eHolderNorm α g + M₂ * eHolderNorm α f) * edist x y ^ (α : ℝ) := by ring

end ProductAlgebra

/-! ### Section 2: Global Radial Mollification Bounds and Pointwise Convergence -/

section RadialMollification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform `O(δ ^ α)` approximation error of Haar-rescaled radial mollification for a globally
`(κ, α)`-Hölder function `u : E → ℝ` (`α > 0`). -/
theorem abs_radialMollification_sub_le_of_holderWith
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu : HolderWith κ α u) (x : E) :
    |radialMollification φ δ u x - u x| ≤ κ * δ ^ (α : ℝ) :=
  abs_radialMollification_sub_le_of_holderOnWith hδ hα hφ_nn hφ_supp hφ_int
    (hu.holderOnWith (Metric.closedBall x δ))

/-- Uniform `O(δ ^ (α - 1))` first-derivative bound for the radial mollification of a globally
`(κ, α)`-Hölder function `u : E → ℝ` (`α > 0`). -/
theorem norm_fderiv_radialMollification_le_of_holderWith
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hu : HolderWith κ α u) (x : E) :
    ‖fderiv ℝ (radialMollification φ δ u) x‖ ≤
      mollifierFirstDerivConst φ * κ * δ ^ ((α : ℝ) - 1) :=
  norm_fderiv_radialMollification_le_of_holderOnWith hδ hφ_supp hφ_diff
    (hu.continuous hα).locallyIntegrable (hu.holderOnWith (Metric.closedBall x δ))

/-- Uniform `O(δ ^ (α - 2))` second-derivative bound for the radial mollification of a globally
`(κ, α)`-Hölder function `u : E → ℝ` (`α > 0`). -/
theorem norm_iteratedFDeriv_two_radialMollification_le_of_holderWith
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 2 φ)
    (hu : HolderWith κ α u) (x : E) :
    ‖iteratedFDeriv ℝ 2 (radialMollification φ δ u) x‖ ≤
      mollifierSecondDerivConst φ * κ * δ ^ ((α : ℝ) - 2) :=
  norm_iteratedFDeriv_two_radialMollification_le_of_holderOnWith hδ hφ_supp hφ_diff
    (hu.continuous hα).locallyIntegrable (hu.holderOnWith (Metric.closedBall x δ))

/-- Pointwise convergence `radialMollification φ δ u x → u x` as `δ → 0⁺` for globally
`(κ, α)`-Hölder `u : E → ℝ` with `α > 0`. -/
theorem tendsto_radialMollification_of_holderWith
    {φ u : E → ℝ} {κ α : ℝ≥0} (hα : 0 < α) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y : E, φ y = 1)
    (hu : HolderWith κ α u) (x : E) :
    Tendsto (fun δ : ℝ ↦ radialMollification φ δ u x) (𝓝[>] 0) (𝓝 (u x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun δ : ℝ ↦ (κ : ℝ) * δ ^ (α : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [Real.norm_eq_abs]
    exact abs_radialMollification_sub_le_of_holderWith hδ hα hφ_nn hφ_supp hφ_int hu x
  · have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
    have hpow : Tendsto (fun δ : ℝ ↦ δ ^ (α : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (α : ℝ))) :=
      (Real.continuous_rpow_const hα_pos.le).tendsto 0
    rw [Real.zero_rpow hα_pos.ne'] at hpow
    have hmul : Tendsto (fun δ : ℝ ↦ (κ : ℝ) * δ ^ (α : ℝ)) (𝓝 0) (𝓝 ((κ : ℝ) * 0)) :=
      hpow.const_mul (κ : ℝ)
    rw [mul_zero] at hmul
    exact hmul.mono_left nhdsWithin_le_nhds

/-- Uniform `O(δ ^ α)` radial mollification bound under `eHolderNorm α u ≤ κ` (`α > 0`). -/
theorem abs_radialMollification_sub_le_of_eHolderNorm_le
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0)
    (hφ_int : ∫ y : E, φ y = 1) (hu : eHolderNorm α u ≤ κ) (x : E) :
    |radialMollification φ δ u x - u x| ≤ κ * δ ^ (α : ℝ) :=
  abs_radialMollification_sub_le_of_holderWith hδ hα hφ_nn hφ_supp hφ_int
    (eHolderNorm_le_iff.mp hu) x

/-- Uniform `O(δ ^ (α - 1))` first-derivative radial mollification bound under
`eHolderNorm α u ≤ κ` (`α > 0`). -/
theorem norm_fderiv_radialMollification_le_of_eHolderNorm_le
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 1 φ)
    (hu : eHolderNorm α u ≤ κ) (x : E) :
    ‖fderiv ℝ (radialMollification φ δ u) x‖ ≤
      mollifierFirstDerivConst φ * κ * δ ^ ((α : ℝ) - 1) :=
  norm_fderiv_radialMollification_le_of_holderWith hδ hα hφ_supp hφ_diff
    (eHolderNorm_le_iff.mp hu) x

/-- Uniform `O(δ ^ (α - 2))` second-derivative radial mollification bound under
`eHolderNorm α u ≤ κ` (`α > 0`). -/
theorem norm_iteratedFDeriv_two_radialMollification_le_of_eHolderNorm_le
    {φ u : E → ℝ} {κ α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_diff : ContDiff ℝ 2 φ)
    (hu : eHolderNorm α u ≤ κ) (x : E) :
    ‖iteratedFDeriv ℝ 2 (radialMollification φ δ u) x‖ ≤
      mollifierSecondDerivConst φ * κ * δ ^ ((α : ℝ) - 2) :=
  norm_iteratedFDeriv_two_radialMollification_le_of_holderWith hδ hα hφ_supp hφ_diff
    (eHolderNorm_le_iff.mp hu) x

/-- Pointwise convergence `radialMollification φ δ u x → u x` as `δ → 0⁺` under
`eHolderNorm α u ≤ κ` (`α > 0`). -/
theorem tendsto_radialMollification_of_eHolderNorm_le
    {φ u : E → ℝ} {κ α : ℝ≥0} (hα : 0 < α) (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_supp : ∀ y : E, 1 ≤ ‖y‖ → φ y = 0) (hφ_int : ∫ y : E, φ y = 1)
    (hu : eHolderNorm α u ≤ κ) (x : E) :
    Tendsto (fun δ : ℝ ↦ radialMollification φ δ u x) (𝓝[>] 0) (𝓝 (u x)) :=
  tendsto_radialMollification_of_holderWith hα hφ_nn hφ_supp hφ_int
    (eHolderNorm_le_iff.mp hu) x

end RadialMollification

section NonVacuity

private theorem exists_holderMollification_clipped_rpow {α : ℝ≥0} {δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ u : ℝ → ℝ, HolderWith 1 α u ∧ u 0 = 0 ∧ u 1 = 1 ∧
      (∀ x : ℝ, |radialMollification normalizedRadialBump δ u x - u x| ≤ δ ^ (α : ℝ)) ∧
      (∀ x : ℝ, ‖fderiv ℝ (radialMollification normalizedRadialBump δ u) x‖ ≤
        mollifierFirstDerivConst (normalizedRadialBump : ℝ → ℝ) * δ ^ ((α : ℝ) - 1)) ∧
      (∀ x : ℝ, ‖iteratedFDeriv ℝ 2 (radialMollification normalizedRadialBump δ u) x‖ ≤
        mollifierSecondDerivConst (normalizedRadialBump : ℝ → ℝ) * δ ^ ((α : ℝ) - 2)) ∧
      (∀ x : ℝ, Tendsto (fun ε : ℝ ↦ radialMollification normalizedRadialBump ε u x)
        (𝓝[>] 0) (𝓝 (u x))) := by
  let S : Set ℝ := Metric.closedBall 0 1
  let u₀ : ℝ → ℝ := fun x ↦ ‖x‖ ^ (α : ℝ)
  let u : ℝ → ℝ := Metric.clippedHolderSupEnvelope 1 1 α S u₀
  have hu₀ : HolderOnWith 1 α u₀ S := (TauCeti.holderWith_norm_rpow hα1).holderOnWith S
  have hS : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hu : HolderWith 1 α u := Metric.holderWith_clippedHolderSupEnvelope 1 hS hα1 hu₀
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have hu0 : u 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ S := Metric.mem_closedBall_self zero_le_one
    have h0_val : u₀ 0 = 0 := by simp [u₀, Real.zero_rpow hα_pos.ne']
    have h0_le : |u₀ 0| ≤ 1 := by rw [h0_val, abs_zero]; exact zero_le_one
    dsimp only [u]
    rw [Metric.clippedHolderSupEnvelope_eq_of_mem hα0 hα1 hu₀ h0_mem h0_le, h0_val]
  have hu1 : u 1 = 1 := by
    have h1_mem : (1 : ℝ) ∈ S := by simp [S, Metric.mem_closedBall]
    have h1_val : u₀ 1 = 1 := by simp [u₀]
    have h1_le : |u₀ 1| ≤ 1 := by rw [h1_val, abs_one]
    dsimp only [u]
    rw [Metric.clippedHolderSupEnvelope_eq_of_mem hα0 hα1 hu₀ h1_mem h1_le, h1_val]
  refine ⟨u, hu, hu0, hu1, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦
    tendsto_radialMollification_of_holderWith hα0 normalizedRadialBump_nonneg
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) integral_normalizedRadialBump hu x⟩
  · simpa only [NNReal.coe_one, one_mul] using
      abs_radialMollification_sub_le_of_holderWith hδ hα0 normalizedRadialBump_nonneg
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) integral_normalizedRadialBump hu x
  · simpa only [NNReal.coe_one, mul_one] using
      norm_fderiv_radialMollification_le_of_holderWith hδ hα0
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        ((contDiff_normalizedRadialBump (n := 2)).of_le one_le_two) hu x
  · simpa only [NNReal.coe_one, mul_one] using
      norm_iteratedFDeriv_two_radialMollification_le_of_holderWith hδ hα0
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        (contDiff_normalizedRadialBump (n := 2)) hu x

end NonVacuity

end PaperLib.Analysis.Holder
