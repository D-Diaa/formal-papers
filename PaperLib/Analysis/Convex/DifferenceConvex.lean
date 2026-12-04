/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Difference-of-Convex Functions and Pasch–Hausdorff Lipschitz Extensions

Foundational predicates and extension equivalence for difference-of-convex (DC) functions and
globally Lipschitz DC functions, reusing `PaperLib.Metric.paschHausdorffLowerOn`:

1. **Difference-of-convex predicates (`Convex`)**: `IsDifferenceConvexOn` and `IsLipschitzDCOn`
   with vector-space and lattice/absolute-value closure (`neg`, `add`, `sub`, `smul`, `const`,
   `abs`) and finite-dimensional local/bounded-domain Lipschitz regularity.
2. **Pasch–Hausdorff convex extension (`Convex`)**: `PaperLib.Metric.paschHausdorffLowerOn`
   extends any convex `K`-Lipschitz function on a convex domain `D` (even when `g` is unbounded
   below on `D`) to a globally convex, globally `K`-Lipschitz function on `E`, establishing
   `IsDifferenceConvexOn D f ↔ IsLipschitzDCOn D f` on bounded convex sets in finite dimensions.

## Main declarations

* `Convex.IsDifferenceConvexOn`, `Convex.isDifferenceConvexOn_def`,
  `Convex.isDifferenceConvexOn_iff`, `Convex.IsDifferenceConvexOn.mono`,
  `Convex.IsDifferenceConvexOn.congr`, `Convex.IsDifferenceConvexOn.neg`,
  `Convex.IsDifferenceConvexOn.add`, `Convex.IsDifferenceConvexOn.sub`,
  `Convex.IsDifferenceConvexOn.smul`, `Convex.IsDifferenceConvexOn.const`,
  `Convex.IsDifferenceConvexOn.abs`, `Convex.IsDifferenceConvexOn.of_convexOn`,
  `Convex.IsDifferenceConvexOn.of_concaveOn`,
  `Convex.IsDifferenceConvexOn.lipschitzOnWith_of_isBounded`,
  `Convex.IsDifferenceConvexOn.locallyLipschitzOn`.
* `Convex.IsLipschitzDCOn`, `Convex.isLipschitzDCOn_def`, `Convex.isLipschitzDCOn_iff`,
  `Convex.IsLipschitzDCOn.isDifferenceConvexOn`, `Convex.IsLipschitzDCOn.lipschitzOnWith`,
  `Convex.IsLipschitzDCOn.neg`, `Convex.IsLipschitzDCOn.add`, `Convex.IsLipschitzDCOn.sub`,
  `Convex.IsLipschitzDCOn.smul`, `Convex.abs_isLipschitzDCOn`.
* `Convex.bddBelow_paschHausdorffLowerOn_of_lipschitzOnWith`,
  `Convex.paschHausdorffLowerOn_le_add_norm`, `Convex.paschHausdorffLowerOn_eqOn`,
  `Convex.lipschitzWith_paschHausdorffLowerOn_of_lipschitzOnWith`,
  `Convex.convexOn_paschHausdorffLowerOn`,
  `Convex.isLipschitzDCOn_iff_exists_convexOn_lipschitzOnWith`,
  `Convex.isDifferenceConvexOn_iff_isLipschitzDCOn`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal
open Filter Set

namespace Convex

/-! ### Difference-of-convex functions -/

section DifferenceConvexPredicates

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `f : E → ℝ` is difference-of-convex (DC) on `D : Set E` if there exist globally
convex functions `f₁, f₂ : E → ℝ` such that `f = f₁ - f₂` on `D`. -/
def IsDifferenceConvexOn (D : Set E) (f : E → ℝ) : Prop :=
  ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ ConvexOn ℝ Set.univ f₂ ∧ Set.EqOn f (f₁ - f₂) D

/-- Definitional characterization of `Convex.IsDifferenceConvexOn`. -/
theorem isDifferenceConvexOn_def (D : Set E) (f : E → ℝ) :
    IsDifferenceConvexOn D f ↔
      ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ ConvexOn ℝ Set.univ f₂ ∧ Set.EqOn f (f₁ - f₂) D :=
  Iff.rfl

/-- Pointwise equality characterization of `Convex.IsDifferenceConvexOn`. -/
theorem isDifferenceConvexOn_iff (D : Set E) (f : E → ℝ) :
    IsDifferenceConvexOn D f ↔
      ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ ConvexOn ℝ Set.univ f₂ ∧
        ∀ x ∈ D, f x = f₁ x - f₂ x := by
  simp only [isDifferenceConvexOn_def, Set.EqOn, Pi.sub_apply]

/-- Every real-valued function is difference-of-convex on the empty set. -/
@[simp]
theorem isDifferenceConvexOn_empty (f : E → ℝ) : IsDifferenceConvexOn (∅ : Set E) f :=
  ⟨0, 0, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ, Set.eqOn_empty _ _⟩

/-- Monotonicity of `Convex.IsDifferenceConvexOn` with respect to subset inclusion. -/
theorem IsDifferenceConvexOn.mono {D₁ D₂ : Set E} {f : E → ℝ}
    (hf : IsDifferenceConvexOn D₂ f) (hD : D₁ ⊆ D₂) : IsDifferenceConvexOn D₁ f :=
  let ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  ⟨f₁, f₂, hf₁, hf₂, heq.mono hD⟩

/-- Congruence of `Convex.IsDifferenceConvexOn` along functions agreeing on `D`. -/
theorem IsDifferenceConvexOn.congr {D : Set E} {f g : E → ℝ}
    (hf : IsDifferenceConvexOn D f) (hfg : Set.EqOn f g D) : IsDifferenceConvexOn D g :=
  let ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  ⟨f₁, f₂, hf₁, hf₂, hfg.symm.trans heq⟩

/-- Every globally convex function is difference-of-convex on any domain `D`. -/
theorem IsDifferenceConvexOn.of_convexOn {D : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : IsDifferenceConvexOn D f :=
  ⟨f, 0, hf, convexOn_const 0 convex_univ, fun _ _ ↦ by simp⟩

/-- Every globally concave function is difference-of-convex on any domain `D`. -/
theorem IsDifferenceConvexOn.of_concaveOn {D : Set E} {f : E → ℝ}
    (hf : ConcaveOn ℝ Set.univ f) : IsDifferenceConvexOn D f :=
  ⟨0, -f, convexOn_const 0 convex_univ, hf.neg, fun _ _ ↦ by simp⟩

/-- Every constant function is difference-of-convex on any domain `D`. -/
theorem IsDifferenceConvexOn.const {D : Set E} (c : ℝ) :
    IsDifferenceConvexOn D (fun _ ↦ c) :=
  ⟨fun _ ↦ c, 0, convexOn_const c convex_univ, convexOn_const 0 convex_univ,
    fun _ _ ↦ by simp⟩

/-- The zero function is difference-of-convex on any domain `D`. -/
@[simp]
theorem isDifferenceConvexOn_zero (D : Set E) : IsDifferenceConvexOn D (0 : E → ℝ) :=
  ⟨0, 0, convexOn_const 0 convex_univ, convexOn_const 0 convex_univ, fun _ _ ↦ by simp⟩

/-- Negation preserves difference-of-convexity on `D`. -/
theorem IsDifferenceConvexOn.neg {D : Set E} {f : E → ℝ}
    (hf : IsDifferenceConvexOn D f) : IsDifferenceConvexOn D (-f) :=
  let ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  ⟨f₂, f₁, hf₂, hf₁, fun x hx ↦ by simp [heq hx]⟩

/-- Negation invariance of `Convex.IsDifferenceConvexOn`. -/
@[simp]
theorem isDifferenceConvexOn_neg_iff {D : Set E} {f : E → ℝ} :
    IsDifferenceConvexOn D (-f) ↔ IsDifferenceConvexOn D f :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Sum of two difference-of-convex functions on `D`. -/
theorem IsDifferenceConvexOn.add {D : Set E} {f g : E → ℝ}
    (hf : IsDifferenceConvexOn D f) (hg : IsDifferenceConvexOn D g) :
    IsDifferenceConvexOn D (f + g) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, heqf⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, heqg⟩ := hg
  refine ⟨f₁ + g₁, f₂ + g₂, hf₁.add hg₁, hf₂.add hg₂, fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, heqf hx, heqg hx]; ring

/-- Difference of two difference-of-convex functions on `D`. -/
theorem IsDifferenceConvexOn.sub {D : Set E} {f g : E → ℝ}
    (hf : IsDifferenceConvexOn D f) (hg : IsDifferenceConvexOn D g) :
    IsDifferenceConvexOn D (f - g) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, heqf⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, heqg⟩ := hg
  refine ⟨f₁ + g₂, f₂ + g₁, hf₁.add hg₂, hf₂.add hg₁, fun x hx ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, heqf hx, heqg hx]; ring

/-- Real scalar multiplication preserves difference-of-convexity on `D` for all signs of `c`. -/
theorem IsDifferenceConvexOn.smul {D : Set E} (c : ℝ) {f : E → ℝ}
    (hf : IsDifferenceConvexOn D f) : IsDifferenceConvexOn D (c • f) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  rcases le_total 0 c with hc | hc
  · refine ⟨c • f₁, c • f₂, hf₁.smul hc, hf₂.smul hc, fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, heq hx]; ring
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    refine ⟨(-c) • f₂, (-c) • f₁, hf₂.smul hc', hf₁.smul hc', fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, heq hx]; ring

/-- Pointwise absolute value preserves difference-of-convexity on `D`. -/
theorem IsDifferenceConvexOn.abs {D : Set E} {f : E → ℝ}
    (hf : IsDifferenceConvexOn D f) : IsDifferenceConvexOn D |f| := by
  obtain ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  refine ⟨(2 : ℝ) • (f₁ ⊔ f₂), f₁ + f₂, (hf₁.sup hf₂).smul (by norm_num), hf₁.add hf₂,
    fun x hx ↦ ?_⟩
  simp only [Pi.abs_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.sup_apply,
    Pi.add_apply, heq hx]
  rcases le_total (f₁ x) (f₂ x) with h | h
  · rw [sup_of_le_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [sup_of_le_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end DifferenceConvexPredicates

private lemma convexOn_lipschitzOnWith_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ}
    (hD : Bornology.IsBounded D) (hf : ConvexOn ℝ Set.univ f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f D := by
  obtain ⟨R, hDR⟩ := hD.subset_ball 0
  let R₀ : ℝ := max R 1
  have hD_sub : D ⊆ Metric.ball (0 : E) R₀ := hDR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hne : (Metric.closedBall (0 : E) (R₀ + 1)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₀, _, hx₀_max⟩ :=
    (isCompact_closedBall (0 : E) (R₀ + 1)).exists_isMaxOn hne hcont.abs.continuousOn
  have hconv_ball : ConvexOn ℝ (Metric.ball (0 : E) (R₀ + 1)) f :=
    hf.subset (Set.subset_univ _) (convex_ball 0 (R₀ + 1))
  have hlip := hconv_ball.lipschitzOnWith_of_abs_le zero_lt_one
    fun a ha ↦ hx₀_max (Metric.mem_closedBall.mpr ha.le)
  rw [add_sub_cancel_right] at hlip
  exact ⟨_, hlip.mono hD_sub⟩

/-- On a finite-dimensional real normed space, every difference-of-convex function on a bounded
set `D` is Lipschitz on `D`. -/
theorem IsDifferenceConvexOn.lipschitzOnWith_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ}
    (hD : Bornology.IsBounded D) (hf : IsDifferenceConvexOn D f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f D := by
  obtain ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  obtain ⟨K₁, hK₁⟩ := convexOn_lipschitzOnWith_of_isBounded hD hf₁
  obtain ⟨K₂, hK₂⟩ := convexOn_lipschitzOnWith_of_isBounded hD hf₂
  exact ⟨K₁ + K₂, fun x hx y hy ↦ by rw [heq hx, heq hy]; exact (hK₁.sub hK₂) hx hy⟩

/-- In finite dimensions, every difference-of-convex function on `D` is locally Lipschitz on `D`. -/
theorem IsDifferenceConvexOn.locallyLipschitzOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} {f : E → ℝ}
    (hf : IsDifferenceConvexOn D f) : LocallyLipschitzOn D f := by
  intro x _
  have hbnd : Bornology.IsBounded (D ∩ Metric.ball x 1) :=
    Bornology.IsBounded.subset Metric.isBounded_ball inter_subset_right
  obtain ⟨K, hK⟩ := (hf.mono inter_subset_left).lipschitzOnWith_of_isBounded hbnd
  exact ⟨K, D ∩ Metric.ball x 1, inter_mem_nhdsWithin D (Metric.ball_mem_nhds x zero_lt_one), hK⟩

private lemma lipschitzWith_smul {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzWith K f) : LipschitzWith (‖c‖₊ * K) (c • f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Real.dist_eq, ← mul_sub, abs_mul,
    ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (‖c‖₊).coe_nonneg

section LipschitzDC

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is Lipschitz difference-of-convex on `D : Set E` if it agrees on `D`
with a difference `f₁ - f₂` of two globally convex, globally Lipschitz functions
`f₁, f₂ : E → ℝ`. -/
def IsLipschitzDCOn (D : Set E) (f : E → ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ≥0, ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ LipschitzWith K₁ f₁ ∧
    ConvexOn ℝ Set.univ f₂ ∧ LipschitzWith K₂ f₂ ∧ Set.EqOn f (f₁ - f₂) D

/-- Definitional characterization of `Convex.IsLipschitzDCOn`. -/
theorem isLipschitzDCOn_def (D : Set E) (f : E → ℝ) :
    IsLipschitzDCOn D f ↔
      ∃ K₁ K₂ : ℝ≥0, ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ LipschitzWith K₁ f₁ ∧
        ConvexOn ℝ Set.univ f₂ ∧ LipschitzWith K₂ f₂ ∧ Set.EqOn f (f₁ - f₂) D :=
  Iff.rfl

/-- Pointwise equality characterization of `Convex.IsLipschitzDCOn`. -/
theorem isLipschitzDCOn_iff (D : Set E) (f : E → ℝ) :
    IsLipschitzDCOn D f ↔
      ∃ K₁ K₂ : ℝ≥0, ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ LipschitzWith K₁ f₁ ∧
        ConvexOn ℝ Set.univ f₂ ∧ LipschitzWith K₂ f₂ ∧ ∀ x ∈ D, f x = f₁ x - f₂ x := by
  simp only [isLipschitzDCOn_def, Set.EqOn, Pi.sub_apply]

/-- Every real-valued function is Lipschitz difference-of-convex on the empty set. -/
@[simp]
theorem isLipschitzDCOn_empty (f : E → ℝ) : IsLipschitzDCOn (∅ : Set E) f :=
  ⟨0, 0, 0, 0, convexOn_const 0 convex_univ, LipschitzWith.const 0,
    convexOn_const 0 convex_univ, LipschitzWith.const 0, Set.eqOn_empty _ _⟩

/-- Every Lipschitz difference-of-convex function is difference-of-convex. -/
theorem IsLipschitzDCOn.isDifferenceConvexOn {D : Set E} {f : E → ℝ}
    (hf : IsLipschitzDCOn D f) : IsDifferenceConvexOn D f :=
  let ⟨_, _, f₁, f₂, hf₁, _, hf₂, _, heq⟩ := hf
  ⟨f₁, f₂, hf₁, hf₂, heq⟩

/-- Every Lipschitz difference-of-convex function on `D` is Lipschitz on `D`. -/
theorem IsLipschitzDCOn.lipschitzOnWith {D : Set E} {f : E → ℝ}
    (hf : IsLipschitzDCOn D f) : ∃ K : ℝ≥0, LipschitzOnWith K f D := by
  obtain ⟨K₁, K₂, _, _, _, hlip₁, _, hlip₂, heq⟩ := hf
  exact ⟨K₁ + K₂, fun x hx y hy ↦ by
    rw [heq hx, heq hy]; exact (hlip₁.sub hlip₂).lipschitzOnWith hx hy⟩

/-- Monotonicity of `Convex.IsLipschitzDCOn` under subset inclusion. -/
theorem IsLipschitzDCOn.mono {D₁ D₂ : Set E} {f : E → ℝ}
    (hf : IsLipschitzDCOn D₂ f) (hD : D₁ ⊆ D₂) : IsLipschitzDCOn D₁ f :=
  let ⟨K₁, K₂, f₁, f₂, hf₁, hlip₁, hf₂, hlip₂, heq⟩ := hf
  ⟨K₁, K₂, f₁, f₂, hf₁, hlip₁, hf₂, hlip₂, heq.mono hD⟩

/-- Constant functions are Lipschitz difference-of-convex on any domain `D`. -/
theorem IsLipschitzDCOn.const {D : Set E} (c : ℝ) : IsLipschitzDCOn D (fun _ ↦ c) :=
  ⟨0, 0, fun _ ↦ c, 0, convexOn_const c convex_univ, LipschitzWith.const c,
    convexOn_const 0 convex_univ, LipschitzWith.const 0, fun _ _ ↦ by simp⟩

/-- Negation preserves Lipschitz difference-of-convexity on `D`. -/
theorem IsLipschitzDCOn.neg {D : Set E} {f : E → ℝ}
    (hf : IsLipschitzDCOn D f) : IsLipschitzDCOn D (-f) :=
  let ⟨K₁, K₂, f₁, f₂, hf₁, hlip₁, hf₂, hlip₂, heq⟩ := hf
  ⟨K₂, K₁, f₂, f₁, hf₂, hlip₂, hf₁, hlip₁, fun x hx ↦ by simp [heq hx]⟩

/-- Negation invariance of `Convex.IsLipschitzDCOn`. -/
@[simp]
theorem isLipschitzDCOn_neg_iff {D : Set E} {f : E → ℝ} :
    IsLipschitzDCOn D (-f) ↔ IsLipschitzDCOn D f :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Sum of two Lipschitz difference-of-convex functions on `D`. -/
theorem IsLipschitzDCOn.add {D : Set E} {f g : E → ℝ}
    (hf : IsLipschitzDCOn D f) (hg : IsLipschitzDCOn D g) : IsLipschitzDCOn D (f + g) := by
  obtain ⟨K₁, K₂, f₁, f₂, hf₁, hlipf₁, hf₂, hlipf₂, heqf⟩ := hf
  obtain ⟨L₁, L₂, g₁, g₂, hg₁, hlipg₁, hg₂, hlipg₂, heqg⟩ := hg
  refine ⟨K₁ + L₁, K₂ + L₂, f₁ + g₁, f₂ + g₂, hf₁.add hg₁, hlipf₁.add hlipg₁,
    hf₂.add hg₂, hlipf₂.add hlipg₂, fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, heqf hx, heqg hx]; ring

/-- Difference of two Lipschitz difference-of-convex functions on `D`. -/
theorem IsLipschitzDCOn.sub {D : Set E} {f g : E → ℝ}
    (hf : IsLipschitzDCOn D f) (hg : IsLipschitzDCOn D g) : IsLipschitzDCOn D (f - g) := by
  obtain ⟨K₁, K₂, f₁, f₂, hf₁, hlipf₁, hf₂, hlipf₂, heqf⟩ := hf
  obtain ⟨L₁, L₂, g₁, g₂, hg₁, hlipg₁, hg₂, hlipg₂, heqg⟩ := hg
  refine ⟨K₁ + L₂, K₂ + L₁, f₁ + g₂, f₂ + g₁, hf₁.add hg₂, hlipf₁.add hlipg₂,
    hf₂.add hg₁, hlipf₂.add hlipg₁, fun x hx ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, heqf hx, heqg hx]; ring

/-- Real scalar multiplication preserves Lipschitz difference-of-convexity on `D`. -/
theorem IsLipschitzDCOn.smul {D : Set E} (c : ℝ) {f : E → ℝ}
    (hf : IsLipschitzDCOn D f) : IsLipschitzDCOn D (c • f) := by
  obtain ⟨K₁, K₂, f₁, f₂, hf₁, hlipf₁, hf₂, hlipf₂, heq⟩ := hf
  rcases le_total 0 c with hc | hc
  · refine ⟨‖c‖₊ * K₁, ‖c‖₊ * K₂, c • f₁, c • f₂, hf₁.smul hc,
      lipschitzWith_smul c hlipf₁, hf₂.smul hc, lipschitzWith_smul c hlipf₂, fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, heq hx]; ring
  · have hc' : 0 ≤ -c := neg_nonneg.mpr hc
    refine ⟨‖-c‖₊ * K₂, ‖-c‖₊ * K₁, (-c) • f₂, (-c) • f₁, hf₂.smul hc',
      lipschitzWith_smul (-c) hlipf₂, hf₁.smul hc', lipschitzWith_smul (-c) hlipf₁,
      fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, heq hx]; ring

end LipschitzDC

/-- Witness: `fun x : ℝ ↦ |x|` is Lipschitz difference-of-convex on `Set.univ`. -/
theorem abs_isLipschitzDCOn : IsLipschitzDCOn Set.univ (fun x : ℝ ↦ |x|) := by
  refine ⟨1, 0, abs, 0, ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_, convexOn_const 0 convex_univ,
    LipschitzWith.const 0, fun x _ ↦ by simp⟩
  · simpa [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)
  · simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y

/-! ### Pasch–Hausdorff lower envelope extension without global lower bounds -/

section PaschHausdorffMetric

variable {E : Type*} [NormedAddCommGroup E]

/-- When `D` is nonempty and `g` is `K`-Lipschitz on `D`, the infimal-convolution set defining
`PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x` is bounded below for every `x : E`. -/
theorem bddBelow_paschHausdorffLowerOn_of_lipschitzOnWith {D : Set E} (hD : D.Nonempty)
    {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzOnWith K g D) (x : E) :
    BddBelow ((fun y ↦ g y + (K : ℝ) * dist x y) '' D) := by
  obtain ⟨y₀, hy₀⟩ := hD
  refine ⟨g y₀ - (K : ℝ) * ‖x - y₀‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : dist (g y₀) (g y) ≤ (K : ℝ) * dist y₀ y := hg.dist_le_mul y₀ hy₀ y hy
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have h1 : g y₀ - g y ≤ (K : ℝ) * ‖y₀ - y‖ := (le_abs_self _).trans hdist
  have h2 : ‖y₀ - y‖ ≤ ‖x - y₀‖ + ‖x - y‖ := by
    calc ‖y₀ - y‖ = ‖(x - y) - (x - y₀)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖x - y‖ + ‖x - y₀‖ := norm_sub_le _ _
      _ = ‖x - y₀‖ + ‖x - y‖ := add_comm _ _
  have _ : (0 : ℝ) ≤ K := K.coe_nonneg
  dsimp only
  rw [dist_eq_norm]
  calc g y₀ - (K : ℝ) * ‖x - y₀‖
      ≤ (g y + (K : ℝ) * ‖y₀ - y‖) - (K : ℝ) * ‖x - y₀‖ := by linarith
    _ ≤ (g y + (K : ℝ) * (‖x - y₀‖ + ‖x - y‖)) - (K : ℝ) * ‖x - y₀‖ := by gcongr
    _ = g y + (K : ℝ) * ‖x - y‖ := by ring

/-- Pointwise upper bound `PaperLib.Metric.paschHausdorffLowerOn K D g x ≤ g y + K * ‖x - y‖` for
`y ∈ D` whenever `g` is `K`-Lipschitz on `D`. -/
theorem paschHausdorffLowerOn_le_add_norm {D : Set E} {K : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzOnWith K g D) {y : E} (hy : y ∈ D) (x : E) :
    PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x ≤ g y + (K : ℝ) * ‖x - y‖ := by
  simpa only [PaperLib.Metric.paschHausdorffLowerOn_apply, dist_eq_norm] using
    csInf_le (bddBelow_paschHausdorffLowerOn_of_lipschitzOnWith ⟨y, hy⟩ hg x) ⟨y, hy, rfl⟩

/-- `PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g` agrees with `g` on `D` whenever `g` is
`K`-Lipschitz on `D`. -/
theorem paschHausdorffLowerOn_eqOn {D : Set E} {K : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzOnWith K g D) :
    Set.EqOn (PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g) g D := by
  intro x hx
  apply le_antisymm
  · simpa using paschHausdorffLowerOn_le_add_norm hg hx x
  · rw [PaperLib.Metric.paschHausdorffLowerOn_apply]
    refine le_csInf ⟨g x + (K : ℝ) * dist x x, x, hx, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hdist : dist (g x) (g y) ≤ (K : ℝ) * dist x y := hg.dist_le_mul x hx y hy
    rw [Real.dist_eq] at hdist
    linarith [(le_abs_self (g x - g y)).trans hdist]

/-- `PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g` is globally `K`-Lipschitz on `E`
whenever `g` is `K`-Lipschitz on `D` (without requiring a uniform lower bound on `g`). -/
theorem lipschitzWith_paschHausdorffLowerOn_of_lipschitzOnWith {D : Set E} {K : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzOnWith K g D) :
    LipschitzWith K (PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hzero : PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) (∅ : Set E) g = 0 := by
      funext x; simp [PaperLib.Metric.paschHausdorffLowerOn_apply]
    rw [hzero]
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [Pi.zero_apply, dist_self]; positivity
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hle : ∀ u v : E,
        PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g u -
          PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g v ≤ (K : ℝ) * ‖u - v‖ := by
      intro u v
      have hsub :
          PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g u - (K : ℝ) * ‖u - v‖ ≤
            PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g v := by
        conv_rhs => rw [PaperLib.Metric.paschHausdorffLowerOn_apply]
        refine le_csInf ⟨g z₀ + (K : ℝ) * dist v z₀, z₀, hz₀, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        have h1 := paschHausdorffLowerOn_le_add_norm hg hz u
        have h2 : ‖u - z‖ ≤ ‖u - v‖ + ‖v - z‖ :=
          (sub_add_sub_cancel u v z).symm ▸ norm_add_le (u - v) (v - z)
        have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        dsimp only
        rw [dist_eq_norm]
        linarith
      linarith
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨hle x y, norm_sub_rev x y ▸ hle y x⟩

end PaschHausdorffMetric

section PaschHausdorffSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `D` is convex and `g` is both convex and `K`-Lipschitz on `D`,
`PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g` is globally convex on `Set.univ`. -/
theorem convexOn_paschHausdorffLowerOn {D : Set E} (hD : Convex ℝ D) {K : ℝ≥0} {g : E → ℝ}
    (hg_conv : ConvexOn ℝ D g) (hg_lip : LipschitzOnWith K g D) :
    ConvexOn ℝ Set.univ (PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hzero : PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) (∅ : Set E) g = 0 := by
      funext x; simp [PaperLib.Metric.paschHausdorffLowerOn_apply]
    rw [hzero]; exact convexOn_const 0 convex_univ
  · refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simp
    have hpair : ∀ y₁ ∈ D, ∀ y₂ ∈ D,
        PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g (a • x₁ + b • x₂) ≤
          a * (g y₁ + (K : ℝ) * ‖x₁ - y₁‖) + b * (g y₂ + (K : ℝ) * ‖x₂ - y₂‖) := by
      intro y₁ hy₁ y₂ hy₂
      have h1 := paschHausdorffLowerOn_le_add_norm hg_lip (hD hy₁ hy₂ ha hb hab)
        (a • x₁ + b • x₂)
      have h2 : g (a • y₁ + b • y₂) ≤ a * g y₁ + b * g y₂ := hg_conv.2 hy₁ hy₂ ha hb hab
      have hdiff : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
        module
      have hnorm : ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖ ≤ a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
        rw [hdiff]
        calc ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖
            ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
          _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hKnorm : (K : ℝ) * ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖ ≤
          a * ((K : ℝ) * ‖x₁ - y₁‖) + b * ((K : ℝ) * ‖x₂ - y₂‖) := by
        calc (K : ℝ) * ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖
            ≤ (K : ℝ) * (a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖) :=
              mul_le_mul_of_nonneg_left hnorm K.coe_nonneg
          _ = a * ((K : ℝ) * ‖x₁ - y₁‖) + b * ((K : ℝ) * ‖x₂ - y₂‖) := by ring
      linarith
    have hstep1 : ∀ y₁ ∈ D,
        PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g (a • x₁ + b • x₂) -
          b * PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x₂ ≤
          a * (g y₁ + (K : ℝ) * ‖x₁ - y₁‖) := by
      intro y₁ hy₁
      have hle_x₂ :
          (PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g (a • x₁ + b • x₂) -
            a * (g y₁ + (K : ℝ) * ‖x₁ - y₁‖)) / b ≤
            PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x₂ := by
        conv_rhs => rw [PaperLib.Metric.paschHausdorffLowerOn_apply]
        refine le_csInf ⟨g z₀ + (K : ℝ) * dist x₂ z₀, z₀, hz₀, rfl⟩ ?_
        rintro _ ⟨y₂, hy₂, rfl⟩
        dsimp only
        rw [div_le_iff₀ hb_pos, dist_eq_norm]; linarith [hpair y₁ hy₁ y₂ hy₂]
      rw [div_le_iff₀ hb_pos] at hle_x₂; linarith
    have hle_x₁ :
        (PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g (a • x₁ + b • x₂) -
          b * PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x₂) / a ≤
          PaperLib.Metric.paschHausdorffLowerOn (K : ℝ) D g x₁ := by
      conv_rhs => rw [PaperLib.Metric.paschHausdorffLowerOn_apply]
      refine le_csInf ⟨g z₀ + (K : ℝ) * dist x₁ z₀, z₀, hz₀, rfl⟩ ?_
      rintro _ ⟨y₁, hy₁, rfl⟩
      dsimp only
      rw [div_le_iff₀ ha_pos, dist_eq_norm]; linarith [hstep1 y₁ hy₁]
    rw [div_le_iff₀ ha_pos] at hle_x₁
    simp only [smul_eq_mul]; linarith

/-- On a convex set `D`, a function is Lipschitz difference-of-convex if and only if it agrees on
`D` with a difference of two functions that are convex and Lipschitz on `D`. -/
theorem isLipschitzDCOn_iff_exists_convexOn_lipschitzOnWith {D : Set E} (hD : Convex ℝ D)
    {f : E → ℝ} :
    IsLipschitzDCOn D f ↔
      ∃ K₁ K₂ : ℝ≥0, ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ D f₁ ∧ LipschitzOnWith K₁ f₁ D ∧
        ConvexOn ℝ D f₂ ∧ LipschitzOnWith K₂ f₂ D ∧ Set.EqOn f (f₁ - f₂) D := by
  constructor
  · rintro ⟨K₁, K₂, f₁, f₂, hf₁, hlip₁, hf₂, hlip₂, heq⟩
    exact ⟨K₁, K₂, f₁, f₂, hf₁.subset (Set.subset_univ D) hD, hlip₁.lipschitzOnWith,
      hf₂.subset (Set.subset_univ D) hD, hlip₂.lipschitzOnWith, heq⟩
  · rintro ⟨K₁, K₂, f₁, f₂, hf₁, hlip₁, hf₂, hlip₂, heq⟩
    rcases D.eq_empty_or_nonempty with rfl | _
    · exact isLipschitzDCOn_empty f
    · refine ⟨K₁, K₂, PaperLib.Metric.paschHausdorffLowerOn (K₁ : ℝ) D f₁,
        PaperLib.Metric.paschHausdorffLowerOn (K₂ : ℝ) D f₂,
        convexOn_paschHausdorffLowerOn hD hf₁ hlip₁,
        lipschitzWith_paschHausdorffLowerOn_of_lipschitzOnWith hlip₁,
        convexOn_paschHausdorffLowerOn hD hf₂ hlip₂,
        lipschitzWith_paschHausdorffLowerOn_of_lipschitzOnWith hlip₂, fun x hx ↦ ?_⟩
      simp only [Pi.sub_apply, paschHausdorffLowerOn_eqOn hlip₁ hx,
        paschHausdorffLowerOn_eqOn hlip₂ hx]
      exact heq hx

/-- In a finite-dimensional real normed space, difference-of-convexity and Lipschitz
difference-of-convexity coincide on every bounded convex set `D`. -/
theorem isDifferenceConvexOn_iff_isLipschitzDCOn [FiniteDimensional ℝ E]
    {D : Set E} (hD_bnd : Bornology.IsBounded D) (hD_conv : Convex ℝ D) {f : E → ℝ} :
    IsDifferenceConvexOn D f ↔ IsLipschitzDCOn D f := by
  refine ⟨fun hf ↦ ?_, IsLipschitzDCOn.isDifferenceConvexOn⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, heq⟩ := hf
  obtain ⟨K₁, hlip₁⟩ := convexOn_lipschitzOnWith_of_isBounded hD_bnd hf₁
  obtain ⟨K₂, hlip₂⟩ := convexOn_lipschitzOnWith_of_isBounded hD_bnd hf₂
  exact (isLipschitzDCOn_iff_exists_convexOn_lipschitzOnWith hD_conv).mpr
    ⟨K₁, K₂, f₁, f₂, hf₁.subset (Set.subset_univ D) hD_conv, hlip₁,
      hf₂.subset (Set.subset_univ D) hD_conv, hlip₂, heq⟩

end PaschHausdorffSpace

end Convex
