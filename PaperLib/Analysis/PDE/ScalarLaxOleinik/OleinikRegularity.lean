/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.Analysis.ConservationLaw.JumpFlux
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.Monotone
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# One-Sided Oleĭnik Regularity, Spatial Average Limits, and Lax–Oleinik BV Estimates

Develops one-sided Oleĭnik regularity for scalar conservation laws in one spatial dimension,
spatial average sandwich bounds passing $L^1_{\mathrm{loc}}$ convergence to one-sided trace
intervals, and Lax–Oleinik Oleĭnik, jump-continuity, and bounded-variation regularity for
uniformly convex and concave fluxes.

## Main declarations

* `ConservationLaw.HasLowerOleinikBound`, `ConservationLaw.HasUpperOleinikBound`,
  `ConservationLaw.HasLowerOleinikBoundAe`, `ConservationLaw.HasUpperOleinikBoundAe`: pointwise
  and almost-everywhere one-sided Oleĭnik predicates with `_def`, `@[simp, grind =] *_iff`,
  negation symmetry, and monotone/BV/jump-continuity consequences.
* `ConservationLaw.IsJumpContinuous.locallyIntegrable`,
  `ConservationLaw.HasLowerOleinikBoundAe.leftLimit_le_avg_add`,
  `ConservationLaw.HasLowerOleinikBoundAe.avg_sub_le_rightLimit`,
  `ConservationLaw.HasLowerOleinikBound.apply_le_avg_add`,
  `ConservationLaw.HasLowerOleinikBound.avg_sub_le_apply`,
  `ConservationLaw.tendsto_integral_avg_bounds_of_oleinik`: spatial average sandwich bounds
  and $L^1_{\mathrm{loc}}$ jump-trace convergence (with pointwise and upper-Oleĭnik variants).
* `ConservationLaw.convexFluxExtension`,
  `ConservationLaw.isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension`,
  `ConservationLaw.hasLowerOleinikBound_laxOleinikCanonicalSol`,
  `ConservationLaw.isJumpContinuous_laxOleinikCanonicalSol`,
  `ConservationLaw.boundedVariationOn_laxOleinikCanonicalSol_Icc`,
  `ConservationLaw.laxOleinikConcaveSol`: Lax–Oleinik Oleĭnik, jump-continuity, and BV
  regularity for convex and concave fluxes.
* `ConservationLaw.burgersRarefaction_hasLowerOleinikBound`,
  `ConservationLaw.burgersCompressiveShock_hasLowerOleinikBound`,
  `ConservationLaw.not_hasLowerOleinikBoundAe_expansiveShock`,
  `ConservationLaw.laxOleinikCanonicalSol_burgersShock_regularity`: positive and negative
  witnesses.
-/

@[expose] public section

noncomputable section

namespace ConservationLaw

open TauCeti.PDE MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: One-Sided Oleĭnik Bounds, Jump Continuity, and Bounded Variation -/

section OleinikBounds

/-- Pointwise lower one-sided Oleĭnik bound `u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ` for `x₁ < x₂`. -/
def HasLowerOleinikBound (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ

/-- Pointwise upper one-sided Oleĭnik bound `u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ` for `x₁ < x₂`. -/
def HasUpperOleinikBound (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ

/-- Almost-everywhere lower one-sided Oleĭnik bound invariant under null-set modification. -/
def HasLowerOleinikBoundAe (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) : Prop :=
  ∃ S : Set ℝ, volume Sᶜ = 0 ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ

/-- Almost-everywhere upper one-sided Oleĭnik bound invariant under null-set modification. -/
def HasUpperOleinikBoundAe (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) : Prop :=
  ∃ S : Set ℝ, volume Sᶜ = 0 ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ

/-- Unfolding lemma for `HasLowerOleinikBound`. -/
theorem hasLowerOleinikBound_def (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) :
    HasLowerOleinikBound c u δ =
      (∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ) := rfl

/-- Unfolding lemma for `HasUpperOleinikBound`. -/
theorem hasUpperOleinikBound_def (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) :
    HasUpperOleinikBound c u δ =
      (∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ) := rfl

/-- Unfolding lemma for `HasLowerOleinikBoundAe`. -/
theorem hasLowerOleinikBoundAe_def (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) :
    HasLowerOleinikBoundAe c u δ = (∃ S : Set ℝ, volume Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ) := rfl

/-- Unfolding lemma for `HasUpperOleinikBoundAe`. -/
theorem hasUpperOleinikBoundAe_def (c : ℝ) (u : ℝ → ℝ) (δ : ℝ := 0) :
    HasUpperOleinikBoundAe c u δ = (∃ S : Set ℝ, volume Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ) := rfl

/-- Characterization of `HasLowerOleinikBound`. -/
@[simp, grind =] theorem hasLowerOleinikBound_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasLowerOleinikBound c u δ ↔ ∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ :=
  Iff.rfl

/-- Characterization of `HasUpperOleinikBound`. -/
@[simp, grind =] theorem hasUpperOleinikBound_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasUpperOleinikBound c u δ ↔ ∀ x₁ x₂ : ℝ, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ :=
  Iff.rfl

/-- Characterization of `HasLowerOleinikBoundAe`. -/
@[simp, grind =] theorem hasLowerOleinikBoundAe_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasLowerOleinikBoundAe c u δ ↔ ∃ S : Set ℝ, volume Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₂ - u x₁ ≤ c * (x₂ - x₁) + δ := Iff.rfl

/-- Characterization of `HasUpperOleinikBoundAe`. -/
@[simp, grind =] theorem hasUpperOleinikBoundAe_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasUpperOleinikBoundAe c u δ ↔ ∃ S : Set ℝ, volume Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ < x₂ → u x₁ - u x₂ ≤ c * (x₂ - x₁) + δ := Iff.rfl

/-- Negating a function exchanges lower and upper pointwise Oleĭnik bounds. -/
theorem HasLowerOleinikBound.neg {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} (hu : HasLowerOleinikBound c u δ) :
    HasUpperOleinikBound c (-u) δ := fun x₁ x₂ hx ↦ by
  simpa only [Pi.neg_apply, neg_sub_neg] using hu x₁ x₂ hx

/-- Negating a function exchanges upper and lower pointwise Oleĭnik bounds. -/
theorem HasUpperOleinikBound.neg {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} (hu : HasUpperOleinikBound c u δ) :
    HasLowerOleinikBound c (-u) δ := fun x₁ x₂ hx ↦ by
  simpa only [Pi.neg_apply, neg_sub_neg] using hu x₁ x₂ hx

/-- Equivalence between `HasUpperOleinikBound c (-u) δ` and `HasLowerOleinikBound c u δ`. -/
theorem hasUpperOleinikBound_neg_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasUpperOleinikBound c (-u) δ ↔ HasLowerOleinikBound c u δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasLowerOleinikBound.neg⟩

/-- Equivalence between `HasLowerOleinikBound c (-u) δ` and `HasUpperOleinikBound c u δ`. -/
theorem hasLowerOleinikBound_neg_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasLowerOleinikBound c (-u) δ ↔ HasUpperOleinikBound c u δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasUpperOleinikBound.neg⟩

/-- Negating a function exchanges lower and upper a.e. Oleĭnik bounds. -/
theorem HasLowerOleinikBoundAe.neg {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasLowerOleinikBoundAe c u δ) : HasUpperOleinikBoundAe c (-u) δ :=
  let ⟨S, hS, hbd⟩ := hu; ⟨S, hS, fun x₁ hx₁ x₂ hx₂ hx ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg] using hbd x₁ hx₁ x₂ hx₂ hx⟩

/-- Negating a function exchanges upper and lower a.e. Oleĭnik bounds. -/
theorem HasUpperOleinikBoundAe.neg {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasUpperOleinikBoundAe c u δ) : HasLowerOleinikBoundAe c (-u) δ :=
  let ⟨S, hS, hbd⟩ := hu; ⟨S, hS, fun x₁ hx₁ x₂ hx₂ hx ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg] using hbd x₁ hx₁ x₂ hx₂ hx⟩

/-- Equivalence between `HasUpperOleinikBoundAe c (-u) δ` and `HasLowerOleinikBoundAe c u δ`. -/
theorem hasUpperOleinikBoundAe_neg_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasUpperOleinikBoundAe c (-u) δ ↔ HasLowerOleinikBoundAe c u δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasLowerOleinikBoundAe.neg⟩

/-- Equivalence between `HasLowerOleinikBoundAe c (-u) δ` and `HasUpperOleinikBoundAe c u δ`. -/
theorem hasLowerOleinikBoundAe_neg_iff {c : ℝ} {u : ℝ → ℝ} {δ : ℝ} :
    HasLowerOleinikBoundAe c (-u) δ ↔ HasUpperOleinikBoundAe c u δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasUpperOleinikBoundAe.neg⟩

/-- Spatial reflection `x ↦ -u (-x)` preserves `HasLowerOleinikBound`. -/
theorem HasLowerOleinikBound.reflect {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasLowerOleinikBound c u δ) : HasLowerOleinikBound c (fun x ↦ -u (-x)) δ :=
  fun x₁ x₂ hx ↦ by linarith [hu (-x₂) (-x₁) (neg_lt_neg hx)]

private lemma volume_preimage_neg_compl {S : Set ℝ} (hS : volume Sᶜ = 0) :
    volume (Neg.neg ⁻¹' S)ᶜ = 0 := by
  rw [show (Neg.neg ⁻¹' S)ᶜ = Neg.neg ⁻¹' Sᶜ by ext x; simp,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
      (NullMeasurableSet.of_null hS)]
  exact hS

/-- Spatial reflection `x ↦ -u (-x)` preserves `HasLowerOleinikBoundAe`. -/
theorem HasLowerOleinikBoundAe.reflect {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasLowerOleinikBoundAe c u δ) : HasLowerOleinikBoundAe c (fun x ↦ -u (-x)) δ :=
  let ⟨S, hS, hbd⟩ := hu; ⟨Neg.neg ⁻¹' S, volume_preimage_neg_compl hS,
    fun x₁ hx₁ x₂ hx₂ hx ↦ by linarith [hbd (-x₂) hx₂ (-x₁) hx₁ (neg_lt_neg hx)]⟩

/-- Monotonicity of `HasLowerOleinikBound` in `c` and `δ`. -/
theorem HasLowerOleinikBound.mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBound c₁ u δ₁) (hc : c₁ ≤ c₂) (hδ : δ₁ ≤ δ₂) :
    HasLowerOleinikBound c₂ u δ₂ := fun x₁ x₂ hx ↦ by
  linarith [hu x₁ x₂ hx, mul_le_mul_of_nonneg_right hc (sub_pos.mpr hx).le]

/-- Monotonicity of `HasUpperOleinikBound` in `c` and `δ`. -/
theorem HasUpperOleinikBound.mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : ℝ → ℝ}
    (hu : HasUpperOleinikBound c₁ u δ₁) (hc : c₁ ≤ c₂) (hδ : δ₁ ≤ δ₂) :
    HasUpperOleinikBound c₂ u δ₂ := hasLowerOleinikBound_neg_iff.mp (hu.neg.mono hc hδ)

/-- Monotonicity of `HasLowerOleinikBoundAe` in `c` and `δ`. -/
theorem HasLowerOleinikBoundAe.mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBoundAe c₁ u δ₁) (hc : c₁ ≤ c₂) (hδ : δ₁ ≤ δ₂) :
    HasLowerOleinikBoundAe c₂ u δ₂ :=
  let ⟨S, hS, hbd⟩ := hu; ⟨S, hS, fun x₁ hx₁ x₂ hx₂ hx ↦ by
    linarith [hbd x₁ hx₁ x₂ hx₂ hx, mul_le_mul_of_nonneg_right hc (sub_pos.mpr hx).le]⟩

/-- Monotonicity of `HasUpperOleinikBoundAe` in `c` and `δ`. -/
theorem HasUpperOleinikBoundAe.mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : ℝ → ℝ}
    (hu : HasUpperOleinikBoundAe c₁ u δ₁) (hc : c₁ ≤ c₂) (hδ : δ₁ ≤ δ₂) :
    HasUpperOleinikBoundAe c₂ u δ₂ := hasLowerOleinikBoundAe_neg_iff.mp (hu.neg.mono hc hδ)

/-- Every pointwise lower Oleĭnik bound implies the corresponding a.e. lower Oleĭnik bound. -/
theorem HasLowerOleinikBound.hasLowerOleinikBoundAe {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasLowerOleinikBound c u δ) : HasLowerOleinikBoundAe c u δ :=
  ⟨univ, by simp, fun x₁ _ x₂ _ hx ↦ hu x₁ x₂ hx⟩

/-- Every pointwise upper Oleĭnik bound implies the corresponding a.e. upper Oleĭnik bound. -/
theorem HasUpperOleinikBound.hasUpperOleinikBoundAe {c : ℝ} {u : ℝ → ℝ} {δ : ℝ}
    (hu : HasUpperOleinikBound c u δ) : HasUpperOleinikBoundAe c u δ :=
  ⟨univ, by simp, fun x₁ _ x₂ _ hx ↦ hu x₁ x₂ hx⟩

/-- `HasLowerOleinikBoundAe` is invariant under Lebesgue almost-everywhere equality. -/
theorem HasLowerOleinikBoundAe.of_ae_eq {c : ℝ} {u v : ℝ → ℝ} {δ : ℝ}
    (hu : HasLowerOleinikBoundAe c u δ) (huv : u =ᵐ[volume] v) : HasLowerOleinikBoundAe c v δ := by
  obtain ⟨S, hS, hbd⟩ := hu
  refine ⟨S ∩ {x : ℝ | u x = v x}, ?_, fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
  · rw [show (S ∩ {x : ℝ | u x = v x})ᶜ = Sᶜ ∪ {x : ℝ | u x ≠ v x} by ext x; simp]
    exact measure_union_null hS (ae_iff.mp huv)
  · rw [← hx₁.2, ← hx₂.2]; exact hbd x₁ hx₁.1 x₂ hx₂.1 hx

/-- `HasUpperOleinikBoundAe` is invariant under Lebesgue almost-everywhere equality. -/
theorem HasUpperOleinikBoundAe.of_ae_eq {c : ℝ} {u v : ℝ → ℝ} {δ : ℝ}
    (hu : HasUpperOleinikBoundAe c u δ) (huv : u =ᵐ[volume] v) : HasUpperOleinikBoundAe c v δ :=
  hasLowerOleinikBoundAe_neg_iff.mp (hu.neg.of_ae_eq (huv.mono fun _ h ↦ congrArg Neg.neg h))

/-- Exact equivalence between `HasLowerOleinikBound c u 0` and `Antitone (fun x ↦ u x - c * x)`. -/
theorem hasLowerOleinikBound_zero_iff_antitone {c : ℝ} {u : ℝ → ℝ} :
    HasLowerOleinikBound c u 0 ↔ Antitone (fun x ↦ u x - c * x) :=
  ⟨fun hu x₁ x₂ hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ le_rfl)
      fun hlt ↦ by linarith [hu x₁ x₂ hlt],
    fun ha x₁ x₂ hx ↦ by linarith [ha hx.le]⟩

/-- Exact equivalence between `HasUpperOleinikBound c u 0` and `Monotone (fun x ↦ u x + c * x)`. -/
theorem hasUpperOleinikBound_zero_iff_monotone {c : ℝ} {u : ℝ → ℝ} :
    HasUpperOleinikBound c u 0 ↔ Monotone (fun x ↦ u x + c * x) :=
  ⟨fun hu x₁ x₂ hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ le_rfl)
      fun hlt ↦ by linarith [hu x₁ x₂ hlt],
    fun hm x₁ x₂ hx ↦ by linarith [hm hx.le]⟩

/-- Every function with `HasLowerOleinikBound c u 0` is jump-continuous on `ℝ`. -/
theorem HasLowerOleinikBound.isJumpContinuous {c : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBound c u 0) : IsJumpContinuous u := fun x₀ ↦ by
  have ha := hasLowerOleinikBound_zero_iff_antitone.mp hu
  have hc : Continuous (fun x : ℝ ↦ c * x) := continuous_const.mul continuous_id
  have hL : Tendsto (fun x ↦ (u x - c * x) + c * x) (𝓝[<] x₀)
      (𝓝 (sInf ((fun x ↦ u x - c * x) '' Iio x₀) + c * x₀)) :=
    (ha.tendsto_nhdsLT x₀).add (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hR : Tendsto (fun x ↦ (u x - c * x) + c * x) (𝓝[>] x₀)
      (𝓝 (sSup ((fun x ↦ u x - c * x) '' Ioi x₀) + c * x₀)) :=
    (ha.tendsto_nhdsGT x₀).add (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [sub_add_cancel] at hL hR; exact ⟨⟨_, hL⟩, ⟨_, hR⟩⟩

/-- Every function with `HasUpperOleinikBound c u 0` is jump-continuous on `ℝ`. -/
theorem HasUpperOleinikBound.isJumpContinuous {c : ℝ} {u : ℝ → ℝ}
    (hu : HasUpperOleinikBound c u 0) : IsJumpContinuous u := by
  have h : IsJumpContinuous (fun x ↦ -((-u) x)) := hu.neg.isJumpContinuous.neg
  simpa only [Pi.neg_apply, neg_neg] using h

private lemma exists_mem_inter_Ioo_of_ae {S : Set ℝ} (hS : volume Sᶜ = 0) {a b : ℝ}
    (hab : a < b) : ∃ x ∈ S, x ∈ Ioo a b := by
  by_contra hnone; push Not at hnone
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hpos.ne' (measure_mono_null (show Ioo a b ⊆ Sᶜ from fun x hx hxS ↦ hnone x hxS hx) hS)

private lemma tendsto_neg_nhdsLT_to_nhdsGT (x : ℝ) :
    Tendsto (fun y : ℝ ↦ -y) (𝓝[<] (-x)) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,
    eventually_nhdsWithin_of_forall fun _ hy ↦ by change x < _; linarith [mem_Iio.mp hy]⟩
  simpa only [neg_neg] using (continuous_neg.continuousAt (x := -x)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (-x)))

private lemma exists_seq_mem_Ioo_tendsto_nhdsLT {S : Set ℝ} (hS : volume Sᶜ = 0) {a x : ℝ}
    (hax : a < x) :
    ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ S) ∧ (∀ n, seq n ∈ Ioo a x) ∧
      Tendsto seq atTop (𝓝[<] x) := by
  choose seq hS_seq hI_seq using fun n : ℕ ↦
    exists_mem_inter_Ioo_of_ae hS
      (max_lt hax (sub_lt_self x (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)))
  refine ⟨seq, hS_seq, fun n ↦ ⟨(le_max_left _ _).trans_lt (hI_seq n).1, (hI_seq n).2⟩,
    tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
      Eventually.of_forall fun n ↦ (hI_seq n).2⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hI_seq n).2), neg_sub]
  have h1 : x - seq n < ((n : ℝ) + 1)⁻¹ := by
    linarith [(le_max_right a (x - ((n : ℝ) + 1)⁻¹)).trans_lt (hI_seq n).1]
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  linarith

private lemma exists_seq_mem_Ioo_tendsto_nhdsGT {S : Set ℝ} (hS : volume Sᶜ = 0) {y b : ℝ}
    (hyb : y < b) :
    ∃ seq : ℕ → ℝ, (∀ n, seq n ∈ S) ∧ (∀ n, seq n ∈ Ioo y b) ∧
      Tendsto seq atTop (𝓝[>] y) := by
  obtain ⟨seq, hS_seq, hI_seq, hlim⟩ :=
    exists_seq_mem_Ioo_tendsto_nhdsLT (volume_preimage_neg_compl hS) (neg_lt_neg hyb)
  exact ⟨fun n ↦ -seq n, hS_seq, fun n ↦ ⟨lt_neg.mp (hI_seq n).2, neg_lt.mp (hI_seq n).1⟩,
    (tendsto_neg_nhdsLT_to_nhdsGT y).comp hlim⟩

/-- One-sided limits of a jump-continuous function inherit an a.e. uniform bound `|u| ≤ M`. -/
theorem IsJumpContinuous.abs_limits_le_of_ae_abs_le {u : ℝ → ℝ} {M : ℝ}
    (hu_jc : IsJumpContinuous u) (hu_bd : ∀ᵐ y ∂volume, |u y| ≤ M) (x : ℝ) :
    |leftLimit u x| ≤ M ∧ |rightLimit u x| ≤ M := by
  have hS : volume {y : ℝ | |u y| ≤ M}ᶜ = 0 := ae_iff.mp hu_bd
  obtain ⟨_, hyS, _, hy_lim⟩ := exists_seq_mem_Ioo_tendsto_nhdsLT hS (show x - 1 < x by linarith)
  obtain ⟨_, hzS, _, hz_lim⟩ := exists_seq_mem_Ioo_tendsto_nhdsGT hS (show x < x + 1 by linarith)
  exact ⟨le_of_tendsto ((hu_jc.tendsto_leftLimit x).comp hy_lim).abs (Eventually.of_forall hyS),
    le_of_tendsto ((hu_jc.tendsto_rightLimit x).comp hz_lim).abs (Eventually.of_forall hzS)⟩

/-- For jump-continuous `u` with `HasLowerOleinikBoundAe c u δ`,
`leftLimit u x - rightLimit u y ≤ c * (x - y) + δ` whenever `y < x`. -/
theorem HasLowerOleinikBoundAe.leftLimit_sub_rightLimit_le {c δ : ℝ} {u : ℝ → ℝ}
    (hu_jc : IsJumpContinuous u) (hu : HasLowerOleinikBoundAe c u δ) {y x : ℝ} (hyx : y < x) :
    leftLimit u x - rightLimit u y ≤ c * (x - y) + δ := by
  obtain ⟨S, hS, hbd⟩ := hu
  obtain ⟨y_n, hyS, hyI, hy_lim⟩ :=
    exists_seq_mem_Ioo_tendsto_nhdsGT hS (show y < (y + x) / 2 by linarith)
  obtain ⟨x_n, hxS, hxI, hx_lim⟩ :=
    exists_seq_mem_Ioo_tendsto_nhdsLT hS (show (y + x) / 2 < x by linarith)
  exact le_of_tendsto_of_tendsto
    (((hu_jc.tendsto_leftLimit x).comp hx_lim).sub ((hu_jc.tendsto_rightLimit y).comp hy_lim))
    (((tendsto_const_nhds (x := c)).mul ((tendsto_nhdsWithin_iff.mp hx_lim).1.sub
      (tendsto_nhdsWithin_iff.mp hy_lim).1)).add tendsto_const_nhds)
    (Eventually.of_forall fun n ↦ hbd (y_n n) (hyS n) (x_n n) (hxS n) ((hyI n).2.trans (hxI n).1))

/-- For jump-continuous `u` with `HasLowerOleinikBoundAe c u δ`,
`rightLimit u x - leftLimit u x ≤ δ` for every `x : ℝ`. -/
theorem HasLowerOleinikBoundAe.rightLimit_sub_leftLimit_le {c δ : ℝ} {u : ℝ → ℝ}
    (hu_jc : IsJumpContinuous u) (hu : HasLowerOleinikBoundAe c u δ) (x : ℝ) :
    rightLimit u x - leftLimit u x ≤ δ := by
  obtain ⟨S, hS, hbd⟩ := hu
  obtain ⟨y_n, hyS, hyI, hy_lim⟩ :=
    exists_seq_mem_Ioo_tendsto_nhdsLT hS (show x - 1 < x by linarith)
  obtain ⟨z_n, hzS, hzI, hz_lim⟩ :=
    exists_seq_mem_Ioo_tendsto_nhdsGT hS (show x < x + 1 by linarith)
  have hRHS : Tendsto (fun n ↦ c * (z_n n - y_n n) + δ) atTop (𝓝 δ) := by
    have hsub : Tendsto (fun n ↦ z_n n - y_n n) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_nhdsWithin_iff.mp hz_lim).1.sub (tendsto_nhdsWithin_iff.mp hy_lim).1
    simpa using ((tendsto_const_nhds (x := c)).mul hsub).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto
    (((hu_jc.tendsto_rightLimit x).comp hz_lim).sub ((hu_jc.tendsto_leftLimit x).comp hy_lim))
    hRHS (Eventually.of_forall fun n ↦
      hbd (y_n n) (hyS n) (z_n n) (hzS n) ((hyI n).2.trans (hzI n).1))

/-- For jump-continuous `u` with `HasLowerOleinikBoundAe c u 0`,
`rightLimit u x ≤ leftLimit u x`. -/
theorem HasLowerOleinikBoundAe.rightLimit_le_leftLimit {c : ℝ} {u : ℝ → ℝ}
    (hu_jc : IsJumpContinuous u) (hu : HasLowerOleinikBoundAe c u 0) (x : ℝ) :
    rightLimit u x ≤ leftLimit u x := sub_nonpos.mp (hu.rightLimit_sub_leftLimit_le hu_jc x)

/-- For jump-continuous `u` with `HasUpperOleinikBoundAe c u 0`,
`leftLimit u x ≤ rightLimit u x`. -/
theorem HasUpperOleinikBoundAe.leftLimit_le_rightLimit {c : ℝ} {u : ℝ → ℝ}
    (hu_jc : IsJumpContinuous u) (hu : HasUpperOleinikBoundAe c u 0) (x : ℝ) :
    leftLimit u x ≤ rightLimit u x := by
  have h := hu.neg.rightLimit_le_leftLimit hu_jc.neg x
  rw [hu_jc.rightLimit_neg x, hu_jc.leftLimit_neg x] at h; linarith

/-- For jump-continuous `u` with `HasUpperOleinikBoundAe c u δ`,
`rightLimit u y - leftLimit u x ≤ c * (x - y) + δ` whenever `y < x`. -/
theorem HasUpperOleinikBoundAe.rightLimit_sub_leftLimit_le {c δ : ℝ} {u : ℝ → ℝ}
    (hu_jc : IsJumpContinuous u) (hu : HasUpperOleinikBoundAe c u δ) {y x : ℝ} (hyx : y < x) :
    rightLimit u y - leftLimit u x ≤ c * (x - y) + δ := by
  have h := hu.neg.leftLimit_sub_rightLimit_le hu_jc.neg hyx
  rw [hu_jc.leftLimit_neg x, hu_jc.rightLimit_neg y] at h; linarith

/-- Pointwise `HasLowerOleinikBound c u 0` gives `rightLimit u x ≤ u x ≤ leftLimit u x`. -/
theorem HasLowerOleinikBound.rightLimit_le_and_le_leftLimit {c : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBound c u 0) (x : ℝ) : rightLimit u x ≤ u x ∧ u x ≤ leftLimit u x := by
  have hjc := hu.isJumpContinuous
  have hcR : Continuous (fun y : ℝ ↦ c * (y - x)) := by fun_prop
  have hcL : Continuous (fun y : ℝ ↦ c * (x - y)) := by fun_prop
  have h1 := le_of_tendsto_of_tendsto
    ((hjc.tendsto_rightLimit x).sub (tendsto_const_nhds (x := u x)))
    (by simpa using hcR.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x)))
    (eventually_nhdsWithin_of_forall fun y (hy : x < y) ↦ by simpa using hu x y hy)
  have h2 := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := u x)).sub (hjc.tendsto_leftLimit x))
    (by simpa using hcL.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x)))
    (eventually_nhdsWithin_of_forall fun y (hy : y < x) ↦ by simpa using hu y x hy)
  exact ⟨by linarith, by linarith⟩

/-- Every function with `HasLowerOleinikBound c u 0` has bounded variation on `Set.Icc a b`. -/
theorem HasLowerOleinikBound.boundedVariationOn_Icc {c : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBound c u 0) (a b : ℝ) : BoundedVariationOn u (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · let g : ℝ → ℝ := fun x ↦ u x - c * x
    have hga : Antitone g := hasLowerOleinikBound_zero_iff_antitone.mp hu
    have hbv_g : BoundedVariationOn g (Set.Icc a b) := by
      have hbd : ∀ x ∈ Set.Icc a b, |(-g) x| ≤ max |g a| |g b| := fun x hx ↦ by
        rw [Pi.neg_apply, abs_neg, abs_le]
        exact ⟨by linarith [hga hx.2, neg_abs_le (g b), le_max_right |g a| |g b|],
          by linarith [hga hx.1, le_abs_self (g a), le_max_left |g a| |g b|]⟩
      have hm : MonotoneOn (-g) (Set.Icc a b) := fun _ _ _ _ hxy ↦ neg_le_neg_iff.mpr (hga hxy)
      simpa [BoundedVariationOn, eVariationOn.neg] using hm.boundedVariationOn hbd
    have hlip : LipschitzWith ⟨|c|, abs_nonneg c⟩ (fun x : ℝ ↦ c * x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl
    rw [show u = g + fun x : ℝ ↦ c * x from funext fun x ↦ by simp [g]]
    exact hbv_g.add (hlip.comp_boundedVariationOn (BoundedVariationOn.id_Icc a b))
  · simp [BoundedVariationOn, Set.Icc_eq_empty hab]

/-- Every function with `HasLowerOleinikBound c u 0` has finite variation on `Set.Icc a b`. -/
theorem HasLowerOleinikBound.eVariationOn_Icc_lt_top {c : ℝ} {u : ℝ → ℝ}
    (hu : HasLowerOleinikBound c u 0) (a b : ℝ) : eVariationOn u (Set.Icc a b) < ⊤ :=
  lt_top_iff_ne_top.mpr (hu.boundedVariationOn_Icc a b)

/-- Every function with `HasUpperOleinikBound c u 0` has bounded variation on `Set.Icc a b`. -/
theorem HasUpperOleinikBound.boundedVariationOn_Icc {c : ℝ} {u : ℝ → ℝ}
    (hu : HasUpperOleinikBound c u 0) (a b : ℝ) : BoundedVariationOn u (Set.Icc a b) := by
  simpa [BoundedVariationOn, eVariationOn.neg] using hu.neg.boundedVariationOn_Icc a b

end OleinikBounds

/-! ### Section 2: Spatial Average Sandwich Bounds and $L^1_{\mathrm{loc}}$ Limit Traces -/

section SpatialAverages

/-- Every jump-continuous function into a normed additive group is locally integrable on `ℝ`. -/
theorem IsJumpContinuous.locallyIntegrable {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    (hu : IsJumpContinuous u) : LocallyIntegrable u volume := fun x ↦ by
  obtain ⟨M, hM⟩ := hu.locallyBounded (x - 1) (x + 1)
  refine ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
    (integrableOn_const (C := M) isCompact_Icc.measure_lt_top.ne).mono'
      (hu.stronglyMeasurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hM y hy)⟩

private lemma locallyIntegrable_intervalIntegrable {u : ℝ → ℝ} (hu : LocallyIntegrable u volume)
    (a b : ℝ) : IntervalIntegrable u volume a b :=
  (hu.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma locallyIntegrable_comp_neg {u : ℝ → ℝ} (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun y ↦ u (-y)) volume := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq] at hu
  exact (MeasureTheory.locallyIntegrable_map_homeomorph (Homeomorph.neg ℝ)).mp hu

private lemma ae_ne_restrict {s : Set ℝ} (hs : MeasurableSet s) (x : ℝ) :
    ∀ᵐ y ∂(volume.restrict s), y ≠ x := by
  rw [ae_restrict_iff' hs]
  exact (by simp [ae_iff, measure_singleton] : ∀ᵐ y : ℝ, y ≠ x).mono fun y hy _ ↦ hy

private lemma integral_neg_comp_neg (u : ℝ → ℝ) (x h : ℝ) :
    ∫ y in (-x - h)..(-x), -u (-y) = -(∫ y in x..(x + h), u y) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]; ring_nf

private lemma le_avg_add_of_ae_Icc {c δ h x l : ℝ} {u : ℝ → ℝ} (hh : 0 < h)
    (hu_loc : LocallyIntegrable u volume)
    (hae : ∀ᵐ y ∂(volume.restrict (Set.Icc (x - h) x)), l ≤ u y + c * h + δ) :
    l ≤ h⁻¹ * (∫ y in (x - h)..x, u y) + c * h + δ := by
  have hint_u := locallyIntegrable_intervalIntegrable hu_loc (x - h) x
  have hm := intervalIntegral.integral_mono_ae_restrict (by linarith : x - h ≤ x)
    intervalIntegrable_const ((hint_u.add intervalIntegrable_const).add intervalIntegrable_const)
    hae
  rw [intervalIntegral.integral_const, smul_eq_mul, show x - (x - h) = h by ring,
    show ∫ y in (x - h)..x, (u y + c * h + δ) = ∫ y in (x - h)..x, (u y + (c * h + δ)) from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_add hint_u intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, show x - (x - h) = h by ring] at hm
  have hdiv := div_le_div_of_nonneg_right hm hh.le
  have hhne : h ≠ 0 := hh.ne'
  calc l = (h * l) / h := by field_simp
    _ ≤ ((∫ y in (x - h)..x, u y) + h * (c * h + δ)) / h := hdiv
    _ = h⁻¹ * (∫ y in (x - h)..x, u y) + c * h + δ := by field_simp; ring

/-- Spatial average upper bound for the left limit of an a.e. lower-Oleĭnik function. -/
theorem HasLowerOleinikBoundAe.leftLimit_le_avg_add {c δ h x lL : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasLowerOleinikBoundAe c u δ) (hL : Tendsto u (𝓝[<] x) (𝓝 lL)) :
    lL ≤ h⁻¹ * (∫ y in (x - h)..x, u y) + c * h + δ := by
  obtain ⟨S, hS, hbd⟩ := hu_ol
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hη_pos, hη⟩ := (nhdsLT_basis x).mem_iff.mp ((Metric.tendsto_nhds.mp hL) ε hε)
  have hS_ae : ∀ᵐ y ∂(volume.restrict (Set.Icc (x - h) x)), y ∈ S := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (ae_iff.mpr hS : ∀ᵐ y : ℝ, y ∈ S).mono fun y hy _ ↦ hy
  have havg : lL - ε ≤ h⁻¹ * (∫ y in (x - h)..x, u y) + c * h + δ := by
    refine le_avg_add_of_ae_Icc hh hu_loc ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hS_ae,
      ae_ne_restrict measurableSet_Icc x] with y hy hyS hyx
    obtain ⟨z, hzS, hzI⟩ :=
      exists_mem_inter_Ioo_of_ae hS (max_lt (hy.2.lt_of_ne hyx) hη_pos : max y η < x)
    have hd : |u z - lL| < ε := by
      simpa [Real.dist_eq] using hη ⟨hzI.1.trans_le' (le_max_right y η), hzI.2⟩
    linarith [(abs_lt.mp hd).1, hbd y hyS z hzS ((le_max_left y η).trans_lt hzI.1),
      mul_le_mul_of_nonneg_left (by linarith [hy.1, hzI.2] : z - y ≤ h) hc]
  linarith

/-- Spatial average lower bound for the right limit of an a.e. lower-Oleĭnik function. -/
theorem HasLowerOleinikBoundAe.avg_sub_le_rightLimit {c δ h x lR : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasLowerOleinikBoundAe c u δ) (hR : Tendsto u (𝓝[>] x) (𝓝 lR)) :
    h⁻¹ * (∫ y in x..(x + h), u y) - c * h - δ ≤ lR := by
  have hv_loc : LocallyIntegrable (fun y ↦ -u (-y)) volume :=
    (locallyIntegrable_comp_neg hu_loc).neg
  have hleft := hu_ol.reflect.leftLimit_le_avg_add hc hh hv_loc
    (hR.comp (tendsto_neg_nhdsLT_to_nhdsGT x)).neg
  rw [integral_neg_comp_neg] at hleft; linarith

/-- Pointwise left spatial average upper bound for `HasLowerOleinikBound`. -/
theorem HasLowerOleinikBound.apply_le_avg_add {c δ h x : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasLowerOleinikBound c u δ) :
    u x ≤ h⁻¹ * (∫ y in (x - h)..x, u y) + c * h + δ := by
  refine le_avg_add_of_ae_Icc hh hu_loc ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_ne_restrict measurableSet_Icc x] with y hy hyx
  linarith [hu_ol y x (hy.2.lt_of_ne hyx),
    mul_le_mul_of_nonneg_left (show x - y ≤ h by linarith [hy.1]) hc]

/-- Pointwise right spatial average lower bound for `HasLowerOleinikBound`. -/
theorem HasLowerOleinikBound.avg_sub_le_apply {c δ h x : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasLowerOleinikBound c u δ) :
    h⁻¹ * (∫ y in x..(x + h), u y) - c * h - δ ≤ u x := by
  have hv_loc : LocallyIntegrable (fun y ↦ -u (-y)) volume :=
    (locallyIntegrable_comp_neg hu_loc).neg
  have hleft := hu_ol.reflect.apply_le_avg_add hc hh hv_loc (x := -x)
  rw [neg_neg, integral_neg_comp_neg] at hleft; linarith

/-- Spatial average lower bound for the left limit of an a.e. upper-Oleĭnik function. -/
theorem HasUpperOleinikBoundAe.avg_sub_le_leftLimit {c δ h x lL : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasUpperOleinikBoundAe c u δ) (hL : Tendsto u (𝓝[<] x) (𝓝 lL)) :
    h⁻¹ * (∫ y in (x - h)..x, u y) - c * h - δ ≤ lL := by
  have h := hu_ol.neg.leftLimit_le_avg_add hc hh hu_loc.neg hL.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h; linarith

/-- Spatial average upper bound for the right limit of an a.e. upper-Oleĭnik function. -/
theorem HasUpperOleinikBoundAe.rightLimit_le_avg_add {c δ h x lR : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasUpperOleinikBoundAe c u δ) (hR : Tendsto u (𝓝[>] x) (𝓝 lR)) :
    lR ≤ h⁻¹ * (∫ y in x..(x + h), u y) + c * h + δ := by
  have h := hu_ol.neg.avg_sub_le_rightLimit hc hh hu_loc.neg hR.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h; linarith

/-- Pointwise left spatial average lower bound for `HasUpperOleinikBound`. -/
theorem HasUpperOleinikBound.avg_sub_le_apply {c δ h x : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasUpperOleinikBound c u δ) :
    h⁻¹ * (∫ y in (x - h)..x, u y) - c * h - δ ≤ u x := by
  have h := hu_ol.neg.apply_le_avg_add hc hh hu_loc.neg (x := x)
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h; linarith

/-- Pointwise right spatial average upper bound for `HasUpperOleinikBound`. -/
theorem HasUpperOleinikBound.apply_le_avg_add {c δ h x : ℝ} {u : ℝ → ℝ}
    (hc : 0 ≤ c) (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hu_ol : HasUpperOleinikBound c u δ) :
    u x ≤ h⁻¹ * (∫ y in x..(x + h), u y) + c * h + δ := by
  have h := hu_ol.neg.avg_sub_le_apply hc hh hu_loc.neg (x := x)
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h; linarith

/-- Convergence of left spatial averages `h⁻¹ * ∫ y in (x - h)..x, u y → lL` as `h → 0⁺`. -/
theorem tendsto_inv_mul_intervalIntegral_sub_nhdsGT {u : ℝ → ℝ} {x lL : ℝ}
    (hu_loc : LocallyIntegrable u volume) (hL : Tendsto u (𝓝[<] x) (𝓝 lL)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in (x - h)..x, u y) (𝓝[>] 0) (𝓝 lL) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := (nhdsLT_basis x).mem_iff.mp
    ((Metric.tendsto_nhds.mp hL) (ε / 2) (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hη_pos)] with h ⟨hh_pos, _⟩
  have hint_u := locallyIntegrable_intervalIntegrable hu_loc (x - h) x
  have hhne : h ≠ 0 := hh_pos.ne'
  have hdiff : h⁻¹ * (∫ y in (x - h)..x, u y) - lL = h⁻¹ * ∫ y in (x - h)..x, (u y - lL) := by
    rw [intervalIntegral.integral_sub hint_u intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show x - (x - h) = h by ring]; field_simp
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  have hint_bd : ∫ y in (x - h)..x, |u y - lL| ≤ h * (ε / 2) := by
    have h1 := intervalIntegral.integral_mono_ae_restrict (by linarith : x - h ≤ x)
      (hint_u.sub intervalIntegrable_const).abs intervalIntegrable_const (by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_ne_restrict measurableSet_Icc x] with y hy hyx
        exact (by simpa [Real.dist_eq] using hη ⟨by linarith [hy.1], hy.2.lt_of_ne hyx⟩ :
          |u y - lL| < ε / 2).le)
    rwa [intervalIntegral.integral_const, smul_eq_mul, show x - (x - h) = h by ring] at h1
  have hint_abs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (a := x - h) (b := x) (f := fun y ↦ u y - lL) (by linarith)
  calc h⁻¹ * |∫ y in (x - h)..x, (u y - lL)|
      ≤ h⁻¹ * ∫ y in (x - h)..x, |u y - lL| :=
        mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hh_pos.le)
    _ ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hh_pos.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Convergence of right spatial averages `h⁻¹ * ∫ y in x..(x + h), u y → lR` as `h → 0⁺`. -/
theorem tendsto_inv_mul_intervalIntegral_add_nhdsGT {u : ℝ → ℝ} {x lR : ℝ}
    (hu_loc : LocallyIntegrable u volume) (hR : Tendsto u (𝓝[>] x) (𝓝 lR)) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ y in x..(x + h), u y) (𝓝[>] 0) (𝓝 lR) := by
  refine (tendsto_inv_mul_intervalIntegral_sub_nhdsGT (locallyIntegrable_comp_neg hu_loc)
    (hR.comp (tendsto_neg_nhdsLT_to_nhdsGT x))).congr fun h ↦ ?_
  rw [show ∫ y in (-x - h)..(-x), u (-y) = ∫ y in x..(x + h), u y by
    rw [intervalIntegral.integral_comp_neg]; ring_nf]

/-- Convergence of compact-set $L^1$ norms `∫ y in K, |u_n n y - u y| → 0` from `eLpNorm`
convergence on compact `K`. -/
theorem tendsto_setIntegral_abs_sub_zero {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hu_loc : LocallyIntegrable u volume)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hl1 : Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ y in K, |u_n n y - u y|) atTop (𝓝 0) := by
  have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1
  simp only [ENNReal.toReal_zero] at h0
  refine h0.congr fun n ↦ ?_
  have hint : IntegrableOn (fun y ↦ u_n n y - u y) K volume :=
    ((hun_loc n).sub hu_loc).integrableOn_isCompact hK
  change (eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp [Real.norm_eq_abs]

/-- Convergence of left spatial averages `(x_n n, u_n n) → (x, u)` in `ℝ × L¹_loc(ℝ)`. -/
theorem tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1 {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {x_n : ℕ → ℝ} {x h : ℝ} (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x)) :
    Tendsto (fun n ↦ h⁻¹ * ∫ y in (x_n n - h)..(x_n n), u_n n y) atTop
      (𝓝 (h⁻¹ * ∫ y in (x - h)..x, u y)) := by
  let K : Set ℝ := Set.Icc (x - 1 - h) (x + 1)
  have hx_mem : ∀ᶠ n in atTop, x_n n ∈ Set.Icc (x - 1) (x + 1) :=
    hx.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hterm1 : Tendsto (fun n ↦ ∫ y in (x_n n - h)..(x_n n), (u_n n y - u y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_setIntegral_abs_sub_zero isCompact_Icc hu_loc hun_loc (hl1 K isCompact_Icc))
    filter_upwards [hx_mem] with n hxn
    have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := x_n n - h) (b := x_n n) (f := fun y ↦ u_n n y - u y) (by linarith)
    have hK_int : IntegrableOn (fun y ↦ |u_n n y - u y|) K volume := by
      change Integrable (fun y ↦ |u_n n y - u y|) (volume.restrict K)
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (((hun_loc n).sub hu_loc).integrableOn_isCompact
          (show IsCompact K from isCompact_Icc)).norm
    rw [Real.norm_eq_abs]; refine hnorm.trans ?_; rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hK_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (show Ioc (x_n n - h) (x_n n) ⊆ K from
        fun y hy ↦ ⟨by linarith [hy.1, hxn.1], hy.2.trans hxn.2⟩).eventuallySubset
  have hterm2 : Tendsto (fun n ↦ ∫ y in (x_n n - h)..(x_n n), u y) atTop
      (𝓝 (∫ y in (x - h)..x, u y)) := by
    have hprim :=
      intervalIntegral.continuous_primitive (locallyIntegrable_intervalIntegrable hu_loc) 0
    have hcont : Continuous (fun z : ℝ ↦ ∫ y in (z - h)..z, u y) := by
      rw [show (fun z : ℝ ↦ ∫ y in (z - h)..z, u y) =
          fun z ↦ (∫ y in (0 : ℝ)..z, u y) - ∫ y in (0 : ℝ)..(z - h), u y from funext fun z ↦
        (intervalIntegral.integral_interval_sub_left
          (locallyIntegrable_intervalIntegrable hu_loc 0 z)
          (locallyIntegrable_intervalIntegrable hu_loc 0 (z - h))).symm]
      exact hprim.sub (hprim.comp (continuous_id.sub continuous_const))
    exact (hcont.tendsto x).comp hx
  have hsum : Tendsto (fun n ↦ ∫ y in (x_n n - h)..(x_n n), u_n n y) atTop
      (𝓝 (∫ y in (x - h)..x, u y)) := by
    have heq : (fun n ↦ ∫ y in (x_n n - h)..(x_n n), u_n n y) = fun n ↦
        (∫ y in (x_n n - h)..(x_n n), (u_n n y - u y)) + ∫ y in (x_n n - h)..(x_n n), u y := by
      ext n
      rw [← intervalIntegral.integral_add
        ((locallyIntegrable_intervalIntegrable (hun_loc n) (x_n n - h) (x_n n)).sub
          (locallyIntegrable_intervalIntegrable hu_loc (x_n n - h) (x_n n)))
        (locallyIntegrable_intervalIntegrable hu_loc _ _)]
      congr 1; ext y; ring
    rw [heq, ← zero_add (∫ y in (x - h)..x, u y)]; exact hterm1.add hterm2
  exact tendsto_const_nhds.mul hsum

/-- Convergence of right spatial averages `(x_n n, u_n n) → (x, u)` in `ℝ × L¹_loc(ℝ)`. -/
theorem tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1 {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {x_n : ℕ → ℝ} {x h : ℝ} (hh : 0 < h) (hu_loc : LocallyIntegrable u volume)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x)) :
    Tendsto (fun n ↦ h⁻¹ * ∫ y in (x_n n)..(x_n n + h), u_n n y) atTop
      (𝓝 (h⁻¹ * ∫ y in x..(x + h), u y)) := by
  simpa only [add_sub_cancel_right] using
    tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1 hh hu_loc hun_loc hl1
      (x_n := fun n ↦ x_n n + h) (x := x + h) (hx.add tendsto_const_nhds)

/-- Abstract two-stage (`n → ∞` then `h → 0⁺`) lower/upper sandwich lemma for
`liminf`/`limsup`. -/
theorem tendsto_bounds_of_l1_avg_sandwich {L_n U_n : ℝ → ℕ → ℝ} {L U : ℝ → ℝ}
    {a_n : ℕ → ℝ} {lL lU : ℝ}
    (hsandwich : ∀ h > 0, ∀ᶠ n in atTop, L_n h n ≤ a_n n ∧ a_n n ≤ U_n h n)
    (hL_lim : ∀ h > 0, Tendsto (L_n h) atTop (𝓝 (L h)))
    (hU_lim : ∀ h > 0, Tendsto (U_n h) atTop (𝓝 (U h)))
    (hL0 : Tendsto L (𝓝[>] 0) (𝓝 lL)) (hU0 : Tendsto U (𝓝[>] 0) (𝓝 lU)) :
    lL ≤ liminf a_n atTop ∧ limsup a_n atTop ≤ lU := by
  have h1 := hsandwich 1 one_pos
  have ha_ge : atTop.IsBoundedUnder (· ≥ ·) a_n := by
    obtain ⟨B, hB⟩ := (hL_lim 1 one_pos).isBoundedUnder_ge
    exact ⟨B, Filter.eventually_map.mpr <|
      (Filter.eventually_map.mp hB).mp (h1.mono fun n hn1 hnB ↦ hnB.trans hn1.1)⟩
  have ha_le : atTop.IsBoundedUnder (· ≤ ·) a_n := by
    obtain ⟨B, hB⟩ := (hU_lim 1 one_pos).isBoundedUnder_le
    exact ⟨B, Filter.eventually_map.mpr <|
      (Filter.eventually_map.mp hB).mp (h1.mono fun n hn1 hnB ↦ hn1.2.trans hnB)⟩
  refine ⟨le_of_tendsto hL0 (eventually_nhdsWithin_of_forall fun h hh ↦ ?_),
    ge_of_tendsto hU0 (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)⟩
  · rw [← (hL_lim h hh).liminf_eq]
    exact liminf_le_liminf ((hsandwich h hh).mono fun _ hn ↦ hn.1)
      (hL_lim h hh).isBoundedUnder_ge ha_le.isCobounded_flip
  · rw [← (hU_lim h hh).limsup_eq]
    exact limsup_le_limsup ((hsandwich h hh).mono fun _ hn ↦ hn.2)
      ha_ge.isCobounded_flip (hU_lim h hh).isBoundedUnder_le

/-- Combined right spatial average and linear drift convergence `h⁻¹ ∫_x^{x+h} u - c*h → u(x⁺)`. -/
theorem tendsto_avg_right_sub_nhdsGT (c x : ℝ) {u : ℝ → ℝ} (hu_jc : IsJumpContinuous u) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (∫ y in x..(x + h), u y) - c * h) (𝓝[>] 0)
      (𝓝 (rightLimit u x)) := by
  have havg := tendsto_inv_mul_intervalIntegral_add_nhdsGT hu_jc.locallyIntegrable
    (hu_jc.tendsto_rightLimit x)
  have hc : Continuous (fun h : ℝ ↦ c * h) := by fun_prop
  simpa only [sub_zero, mul_zero] using
    havg.sub ((hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

/-- Combined left spatial average and linear drift convergence `h⁻¹ ∫_{x-h}^x u + c*h → u(x⁻)`. -/
theorem tendsto_avg_left_add_nhdsGT (c x : ℝ) {u : ℝ → ℝ} (hu_jc : IsJumpContinuous u) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * (∫ y in (x - h)..x, u y) + c * h) (𝓝[>] 0)
      (𝓝 (leftLimit u x)) := by
  have havg := tendsto_inv_mul_intervalIntegral_sub_nhdsGT hu_jc.locallyIntegrable
    (hu_jc.tendsto_leftLimit x)
  have hc : Continuous (fun h : ℝ ↦ c * h) := by fun_prop
  simpa only [add_zero, mul_zero] using
    havg.add ((hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

private lemma tendsto_lower_avg_sandwich_core (c : ℝ) {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {δ x_n a_n : ℕ → ℝ} {x : ℝ} (hu_jc : IsJumpContinuous u)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume) (hδ : Tendsto δ atTop (𝓝 0))
    (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x))
    (hsandwich : ∀ h > 0, ∀ᶠ n in atTop,
      h⁻¹ * (∫ y in (x_n n)..(x_n n + h), u_n n y) - c * h - δ n ≤ a_n n ∧
      a_n n ≤ h⁻¹ * (∫ y in (x_n n - h)..(x_n n), u_n n y) + c * h + δ n) :
    rightLimit u x ≤ liminf a_n atTop ∧ limsup a_n atTop ≤ leftLimit u x :=
  tendsto_bounds_of_l1_avg_sandwich hsandwich
    (fun _ hh ↦ by simpa only [sub_zero] using ((tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1
      hh hu_jc.locallyIntegrable hun_loc hl1 hx).sub tendsto_const_nhds).sub hδ)
    (fun _ hh ↦ by simpa only [add_zero] using ((tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1
      hh hu_jc.locallyIntegrable hun_loc hl1 hx).add tendsto_const_nhds).add hδ)
    (tendsto_avg_right_sub_nhdsGT c x hu_jc) (tendsto_avg_left_add_nhdsGT c x hu_jc)

private lemma tendsto_upper_avg_sandwich_core (c : ℝ) {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {δ x_n a_n : ℕ → ℝ} {x : ℝ} (hu_jc : IsJumpContinuous u)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume) (hδ : Tendsto δ atTop (𝓝 0))
    (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x))
    (hsandwich : ∀ h > 0, ∀ᶠ n in atTop,
      h⁻¹ * (∫ y in (x_n n - h)..(x_n n), u_n n y) - c * h - δ n ≤ a_n n ∧
      a_n n ≤ h⁻¹ * (∫ y in (x_n n)..(x_n n + h), u_n n y) + c * h + δ n) :
    leftLimit u x ≤ liminf a_n atTop ∧ limsup a_n atTop ≤ rightLimit u x :=
  tendsto_bounds_of_l1_avg_sandwich hsandwich
    (fun _ hh ↦ by simpa only [sub_zero] using ((tendsto_inv_mul_intervalIntegral_sub_of_tendsto_l1
      hh hu_jc.locallyIntegrable hun_loc hl1 hx).sub tendsto_const_nhds).sub hδ)
    (fun _ hh ↦ by simpa only [add_zero] using ((tendsto_inv_mul_intervalIntegral_add_of_tendsto_l1
      hh hu_jc.locallyIntegrable hun_loc hl1 hx).add tendsto_const_nhds).add hδ)
    (by simpa [neg_mul, sub_eq_add_neg] using tendsto_avg_left_add_nhdsGT (-c) x hu_jc)
    (by simpa [neg_mul, sub_eq_add_neg] using tendsto_avg_right_sub_nhdsGT (-c) x hu_jc)

/-- **$L^1_{\mathrm{loc}}$ convergence with a.e. lower Oleĭnik control preserves one-sided jump
intervals**: `a_n n ∈ [rightLimit (u_n n) (x_n n), leftLimit (u_n n) (x_n n)]` satisfies
`rightLimit u x ≤ liminf a_n atTop` and `limsup a_n atTop ≤ leftLimit u x`. -/
theorem tendsto_integral_avg_bounds_of_oleinik {c : ℝ} {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {δ x_n a_n : ℕ → ℝ} {x : ℝ} (hc : 0 ≤ c) (hun_jc : ∀ n, IsJumpContinuous (u_n n))
    (hun_ol : ∀ n, HasLowerOleinikBoundAe c (u_n n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (hu_jc : IsJumpContinuous u) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x))
    (ha : ∀ᶠ n in atTop, rightLimit (u_n n) (x_n n) ≤ a_n n ∧ a_n n ≤ leftLimit (u_n n) (x_n n)) :
    rightLimit u x ≤ liminf a_n atTop ∧ limsup a_n atTop ≤ leftLimit u x := by
  have hun_loc : ∀ n, LocallyIntegrable (u_n n) volume := fun n ↦ (hun_jc n).locallyIntegrable
  refine tendsto_lower_avg_sandwich_core c hu_jc hun_loc hδ hl1 hx fun _ hh ↦ ?_
  filter_upwards [ha] with n hn
  exact ⟨((hun_ol n).avg_sub_le_rightLimit hc hh (hun_loc n)
    ((hun_jc n).tendsto_rightLimit (x_n n))).trans hn.1,
    hn.2.trans ((hun_ol n).leftLimit_le_avg_add hc hh (hun_loc n)
      ((hun_jc n).tendsto_leftLimit (x_n n)))⟩

/-- Pointwise variant of `tendsto_integral_avg_bounds_of_oleinik` at `u_n n (x_n n)`. -/
theorem tendsto_integral_avg_bounds_of_hasLowerOleinikBound {c : ℝ} {u : ℝ → ℝ}
    {u_n : ℕ → ℝ → ℝ} {δ x_n : ℕ → ℝ} {x : ℝ} (hc : 0 ≤ c)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hun_ol : ∀ n, HasLowerOleinikBound c (u_n n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (hu_jc : IsJumpContinuous u) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x)) :
    rightLimit u x ≤ liminf (fun n ↦ u_n n (x_n n)) atTop ∧
      limsup (fun n ↦ u_n n (x_n n)) atTop ≤ leftLimit u x :=
  tendsto_lower_avg_sandwich_core c hu_jc hun_loc hδ hl1 hx fun _ hh ↦
    Eventually.of_forall fun n ↦
      ⟨(hun_ol n).avg_sub_le_apply hc hh (hun_loc n),
        (hun_ol n).apply_le_avg_add hc hh (hun_loc n)⟩

/-- Upper-Oleĭnik counterpart of `tendsto_integral_avg_bounds_of_oleinik`. -/
theorem tendsto_integral_avg_bounds_of_upper_oleinik {c : ℝ} {u : ℝ → ℝ} {u_n : ℕ → ℝ → ℝ}
    {δ x_n a_n : ℕ → ℝ} {x : ℝ} (hc : 0 ≤ c) (hun_jc : ∀ n, IsJumpContinuous (u_n n))
    (hun_ol : ∀ n, HasUpperOleinikBoundAe c (u_n n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (hu_jc : IsJumpContinuous u) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x))
    (ha : ∀ᶠ n in atTop, leftLimit (u_n n) (x_n n) ≤ a_n n ∧ a_n n ≤ rightLimit (u_n n) (x_n n)) :
    leftLimit u x ≤ liminf a_n atTop ∧ limsup a_n atTop ≤ rightLimit u x := by
  have hun_loc : ∀ n, LocallyIntegrable (u_n n) volume := fun n ↦ (hun_jc n).locallyIntegrable
  refine tendsto_upper_avg_sandwich_core c hu_jc hun_loc hδ hl1 hx fun _ hh ↦ ?_
  filter_upwards [ha] with n hn
  exact ⟨((hun_ol n).avg_sub_le_leftLimit hc hh (hun_loc n)
    ((hun_jc n).tendsto_leftLimit (x_n n))).trans hn.1,
    hn.2.trans ((hun_ol n).rightLimit_le_avg_add hc hh (hun_loc n)
      ((hun_jc n).tendsto_rightLimit (x_n n)))⟩

/-- Pointwise upper-Oleĭnik counterpart of
`tendsto_integral_avg_bounds_of_hasLowerOleinikBound`. -/
theorem tendsto_integral_avg_bounds_of_hasUpperOleinikBound {c : ℝ} {u : ℝ → ℝ}
    {u_n : ℕ → ℝ → ℝ} {δ x_n : ℕ → ℝ} {x : ℝ} (hc : 0 ≤ c)
    (hun_loc : ∀ n, LocallyIntegrable (u_n n) volume)
    (hun_ol : ∀ n, HasUpperOleinikBound c (u_n n) (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (hu_jc : IsJumpContinuous u) (hl1 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun n ↦ eLpNorm (fun y ↦ u_n n y - u y) 1 (volume.restrict K)) atTop (𝓝 0))
    (hx : Tendsto x_n atTop (𝓝 x)) :
    leftLimit u x ≤ liminf (fun n ↦ u_n n (x_n n)) atTop ∧
      limsup (fun n ↦ u_n n (x_n n)) atTop ≤ rightLimit u x :=
  tendsto_upper_avg_sandwich_core c hu_jc hun_loc hδ hl1 hx fun _ hh ↦
    Eventually.of_forall fun n ↦
      ⟨(hun_ol n).avg_sub_le_apply hc hh (hun_loc n),
        (hun_ol n).apply_le_avg_add hc hh (hun_loc n)⟩

end SpatialAverages

/-! ### Section 3: Lax–Oleinik Oleĭnik Regularity and Concave Symmetry -/

section LaxOleinikRegularity

/-- Globally strictly convex $C^2$ extension of a $C^2$ flux `f` with `c ≤ f''` on `[-M, M]`
(`0 ≤ M`, `0 < c`). -/
def convexFluxExtension (f : ℝ → ℝ) (M s : ℝ) : ℝ :=
  if 0 < M then modifiedSuperlinearFlux f M s
  else f 0 + deriv f 0 * s + (1 / 2 : ℝ) * deriv (deriv f) 0 * s ^ 2

/-- Definitional formula for `convexFluxExtension`. -/
theorem convexFluxExtension_def (f : ℝ → ℝ) (M s : ℝ) :
    convexFluxExtension f M s = if 0 < M then modifiedSuperlinearFlux f M s
      else f 0 + deriv f 0 * s + (1 / 2 : ℝ) * deriv (deriv f) 0 * s ^ 2 := rfl

/-- `convexFluxExtension f M` agrees with `f` on `[-M, M]` for any `0 ≤ M`. -/
theorem convexFluxExtension_eq_of_mem_Icc {f : ℝ → ℝ} {M s : ℝ} (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (-M) M) : convexFluxExtension f M s = f s := by
  rcases hM.eq_or_lt with rfl | hpos
  · simp [convexFluxExtension_def, show s = 0 by linarith [hs.1, hs.2]]
  · simp [convexFluxExtension_def, hpos, modifiedSuperlinearFlux_eq_of_mem_Icc hs]

private lemma contDiff1_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h := (contDiff_succ_iff_deriv (n := 1)).mp
    (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
  simpa using h.2.2

private lemma convexFluxExtension_eq_modified {f : ℝ → ℝ} {M : ℝ} (hpos : 0 < M) :
    convexFluxExtension f M = modifiedSuperlinearFlux f M := funext fun _ ↦ ite_eq_left hpos

private lemma convexFluxExtension_eq_taylorQuad {f : ℝ → ℝ} {M : ℝ} (hnot : ¬ 0 < M) :
    convexFluxExtension f M =
      fun s ↦ f 0 + deriv f 0 * s + (1 / 2 : ℝ) * deriv (deriv f) 0 * s ^ 2 :=
  funext fun _ ↦ ite_eq_right hnot

private lemma deriv_taylorQuad (f : ℝ → ℝ) :
    deriv (fun s ↦ f 0 + deriv f 0 * s + (1 / 2 : ℝ) * deriv (deriv f) 0 * s ^ 2) =
      fun s ↦ deriv f 0 + deriv (deriv f) 0 * s := by
  ext s
  have h1 : HasDerivAt (fun x ↦ f 0 + deriv f 0 * x + (1 / 2 : ℝ) * deriv (deriv f) 0 * x ^ 2)
      (0 + deriv f 0 * 1 + (1 / 2 : ℝ) * deriv (deriv f) 0 * (↑2 * s ^ 1)) s :=
    ((hasDerivAt_const s (f 0)).add ((hasDerivAt_id' s).const_mul (deriv f 0))).add
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * deriv (deriv f) 0))
  rw [h1.deriv]; ring

private lemma deriv_deriv_taylorQuad (f : ℝ → ℝ) (s : ℝ) :
    deriv (fun u ↦ deriv f 0 + deriv (deriv f) 0 * u) s = deriv (deriv f) 0 := by
  have h3 : HasDerivAt (fun u ↦ deriv f 0 + deriv (deriv f) 0 * u)
      (0 + deriv (deriv f) 0 * 1) s :=
    (hasDerivAt_const s (deriv f 0)).add ((hasDerivAt_id' s).const_mul (deriv (deriv f) 0))
  rw [h3.deriv, zero_add, mul_one]

/-- `convexFluxExtension f M` is of class $C^2(\mathbb{R})$ whenever `f` is $C^2(\mathbb{R})$. -/
theorem contDiff_convexFluxExtension {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} :
    ContDiff ℝ 2 (convexFluxExtension f M) := by
  by_cases hpos : 0 < M
  · rw [convexFluxExtension_eq_modified hpos]; exact contDiff_modifiedSuperlinearFlux hf hpos
  · rw [convexFluxExtension_eq_taylorQuad hpos]
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2))

private lemma deriv_deriv_cubic_tail (ft : ℝ → ℝ) {a b d e m u : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hu : u ∈ U)
    (hft : ∀ w ∈ U, ft w =
      a + b * (w - m) + (1 / 2 : ℝ) * d * (w - m) ^ 2 + e * (w - m) ^ 3) :
    deriv (deriv ft) u = d + 6 * e * (u - m) := by
  have hd1 : deriv ft =ᶠ[𝓝 u] fun v ↦ b + d * (v - m) + 3 * e * (v - m) ^ 2 := by
    filter_upwards [hU.mem_nhds hu] with v hv
    have h1 : HasDerivAt (fun w : ℝ ↦ w - m) 1 v := (hasDerivAt_id' v).sub_const m
    have hpoly : HasDerivAt
        (fun w ↦ a + b * (w - m) + (1 / 2 : ℝ) * d * (w - m) ^ 2 + e * (w - m) ^ 3)
        (0 + b * 1 + (1 / 2 : ℝ) * d * (↑2 * (v - m) ^ 1 * 1) + e * (↑3 * (v - m) ^ 2 * 1)) v :=
      (((hasDerivAt_const v a).add (h1.const_mul b)).add
        ((h1.pow 2).const_mul ((1 / 2 : ℝ) * d))).add ((h1.pow 3).const_mul e)
    have hev : ft =ᶠ[𝓝 v] fun w ↦
        a + b * (w - m) + (1 / 2 : ℝ) * d * (w - m) ^ 2 + e * (w - m) ^ 3 :=
      Filter.eventually_of_mem (hU.mem_nhds hv) hft
    rw [hev.deriv_eq, hpoly.deriv]; ring
  have h1 : HasDerivAt (fun v : ℝ ↦ v - m) 1 u := (hasDerivAt_id' u).sub_const m
  have hd2 : HasDerivAt (fun v ↦ b + d * (v - m) + 3 * e * (v - m) ^ 2)
      (0 + d * 1 + 3 * e * (↑2 * (u - m) ^ 1 * 1)) u :=
    ((hasDerivAt_const u b).add (h1.const_mul d)).add ((h1.pow 2).const_mul (3 * e))
  rw [hd1.deriv_eq, hd2.deriv]; ring

private lemma le_deriv_deriv_modifiedSuperlinearFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 < M) (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) (s : ℝ) :
    c ≤ deriv (deriv (modifiedSuperlinearFlux f M)) s := by
  let ft := modifiedSuperlinearFlux f M
  have hf''_cont : Continuous (deriv (deriv ft)) :=
    (contDiff1_deriv_of_contDiff2 (contDiff_modifiedSuperlinearFlux hf hM)).continuous_deriv le_rfl
  have hL_eq : ∀ u < -M, deriv (deriv ft) u = deriv (deriv f) (-M) - 2 * (u + M) := fun u hu ↦ by
    have h := deriv_deriv_cubic_tail ft isOpen_Iio hu (a := f (-M)) (b := deriv f (-M))
      (d := deriv (deriv f) (-M)) (e := -(1 / 3 : ℝ)) (m := -M) fun w hw ↦ by
      have hlt : w < -M := hw
      dsimp only [ft]; rw [modifiedSuperlinearFlux_def, ite_eq_left hlt]; ring
    linarith
  have hR_eq : ∀ u > M, deriv (deriv ft) u = deriv (deriv f) M + 2 * (u - M) := fun u hu ↦ by
    have h := deriv_deriv_cubic_tail ft isOpen_Ioi hu (a := f M) (b := deriv f M)
      (d := deriv (deriv f) M) (e := (1 / 3 : ℝ)) (m := M) fun w hw ↦ by
      have hgt : M < w := hw
      dsimp only [ft]; rw [modifiedSuperlinearFlux_def, ite_eq_right (not_lt.mpr (by linarith)),
        ite_eq_right (not_le.mpr hgt)]
    linarith
  rcases lt_trichotomy s (-M) with h1 | h1 | h2
  · rw [hL_eq s h1]; linarith [hf'' (-M) ⟨le_rfl, by linarith⟩]
  · rw [h1]; refine ge_of_tendsto
      (hf''_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-M)))) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < -M)
    rw [hL_eq u hu]; linarith [hf'' (-M) ⟨le_rfl, by linarith⟩]
  · rcases lt_trichotomy s M with h3 | h3 | h4
    · have hd1 : deriv ft =ᶠ[𝓝 s] deriv f := by
        filter_upwards [Ioo_mem_nhds h2 h3] with v hv
        exact deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hM ⟨hv.1.le, hv.2.le⟩
      rw [hd1.deriv_eq]; exact hf'' s ⟨h2.le, h3.le⟩
    · rw [h3]; refine ge_of_tendsto
        (hf''_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi M))) ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : M < u)
      rw [hR_eq u hu]; linarith [hf'' M ⟨by linarith, le_rfl⟩]
    · rw [hR_eq s h4]; linarith [hf'' M ⟨by linarith, le_rfl⟩]

/-- `convexFluxExtension f M` is globally strictly convex on `ℝ`. -/
theorem strictConvexOn_convexFluxExtension {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) :
    StrictConvexOn ℝ univ (convexFluxExtension f M) := by
  refine (strictMono_of_deriv_pos ?_).strictConvexOn_univ_of_deriv
    (contDiff_convexFluxExtension (M := M) hf).continuous
  intro s
  rcases hM.eq_or_lt with rfl | hpos
  · rw [convexFluxExtension_eq_taylorQuad (not_lt.mpr le_rfl), deriv_taylorQuad,
      deriv_deriv_taylorQuad]
    exact lt_of_lt_of_le hc (hf'' 0 ⟨by norm_num, le_rfl⟩)
  · rw [convexFluxExtension_eq_modified hpos]
    exact lt_of_lt_of_le hc (le_deriv_deriv_modifiedSuperlinearFlux hf hpos hf'' s)

/-- The derivative of `convexFluxExtension f M` agrees with `deriv f` on `[-M, M]`. -/
theorem deriv_convexFluxExtension_eq_of_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M s : ℝ}
    (hM : 0 ≤ M) (hs : s ∈ Set.Icc (-M) M) : deriv (convexFluxExtension f M) s = deriv f s := by
  rcases hM.eq_or_lt with rfl | hpos
  · have hs0 : s = 0 := by linarith [hs.1, hs.2]
    subst hs0; rw [convexFluxExtension_eq_taylorQuad (not_lt.mpr le_rfl), deriv_taylorQuad]; ring
  · rw [convexFluxExtension_eq_modified hpos]
    exact deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hpos hs

/-- Every `s ∈ [-M, M]` satisfies `c ≤ deriv (deriv (convexFluxExtension f M)) s`. -/
theorem le_deriv_deriv_convexFluxExtension_of_mem_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {s : ℝ}
    (_hs : s ∈ Set.Icc (-M) M) : c ≤ deriv (deriv (convexFluxExtension f M)) s := by
  rcases hM.eq_or_lt with rfl | hpos
  · rw [convexFluxExtension_eq_taylorQuad (not_lt.mpr le_rfl), deriv_taylorQuad,
      deriv_deriv_taylorQuad]
    exact hf'' 0 ⟨by norm_num, le_rfl⟩
  · rw [convexFluxExtension_eq_modified hpos]
    exact le_deriv_deriv_modifiedSuperlinearFlux hf hpos hf'' s

/-- Congruence of `IsKruzkovEntropySolution1D` when two continuous fluxes agree on `[-M, M]`
and the solution takes values in `[-M, M]` a.e. on `(0, ∞) × ℝ`. -/
theorem isKruzkovEntropySolution1D_congr_flux_Icc {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (_hf₂ : Continuous f₂) {M : ℝ} (hagree : ∀ s ∈ Set.Icc (-M) M, f₁ s = f₂ s)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hbd : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ univ)),
      |Function.uncurry u p| ≤ M) (hu : IsKruzkovEntropySolution1D f₁ u₀ u) :
    IsKruzkovEntropySolution1D f₂ u₀ u := by
  refine ⟨hu.memLp_top, hu.2.1, hu.ae_eq_zero, hu.2.2.2.1,
    hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn,
    LocallyIntegrableOn.congr (hbd.mono fun _ hp ↦ hagree _ (abs_le.mp hp))
      hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux, fun k φ hφ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hD_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (isOpen_Ioi.prod isOpen_univ).measurableSet
  let ck : ℝ := if k ≤ -M then f₁ k - f₂ k else if M ≤ k then f₂ k - f₁ k else 0
  have hflux_shift : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ univ)),
      kruzkovFlux f₂ k (Function.uncurry u p) = kruzkovFlux f₁ k (Function.uncurry u p) + ck := by
    filter_upwards [hbd] with p hp
    have hw_mem : Function.uncurry u p ∈ Set.Icc (-M) M := abs_le.mp hp
    have hfw := hagree _ hw_mem; dsimp only [ck]
    by_cases hk1 : k ≤ -M
    · simp [hk1, kruzkovFlux_apply, hk1.trans hw_mem.1, hfw]
    · by_cases hk2 : M ≤ k
      · rcases eq_or_lt_of_le (hw_mem.2.trans hk2) with rfl | hlt
        · simp [hk1, hk2, kruzkovFlux_apply, hfw]
        · simp [hk1, hk2, kruzkovFlux_apply, not_le.mpr hlt, hfw]
      · push Not at hk1 hk2
        simp [not_le.mpr hk1, not_le.mpr hk2, kruzkovFlux_apply, hfw, hagree k ⟨hk1.le, hk2.le⟩]
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ1)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ1)]; fun_prop
  have hts := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hdx_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) volume :=
    hdx_c.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hts fun p hp ↦
        Classical.byContradiction fun hnp ↦ hp (by
          dsimp only; rw [deriv_snd_eq_fderiv hφ1 p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp))
  have hdx_zero :
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ck * deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
    rw [integral_const_mul, integral_deriv_x_smoothCompactTest_eq_zero hφ.isSmoothCompactTestOn,
      mul_zero]
  obtain ⟨Mdt, hMdt⟩ := hts.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hts.exists_bound_of_continuousOn hdx_c.continuousOn
  obtain ⟨Mf, hMf⟩ :=
    (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hf₁.continuousOn
  let B : ℝ := (max M 0 + |k|) * max Mdt 0 + (max Mf 0 + |f₁ k|) * max Mdx 0
  have hmain_int : IntegrableOn (fun p : ℝ × ℝ ↦
      |Function.uncurry u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f₁ k (Function.uncurry u p) * deriv (fun w ↦ φ (p.1, w)) p.2)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
    have hum := hu.memLp_top.aestronglyMeasurable
    refine Integrable.mono'
      (((integrableOn_const (C := B) hts.measure_lt_top.ne).integrable_indicator
        hts.measurableSet).integrableOn)
      (((continuous_abs.comp_aestronglyMeasurable
        (hum.sub aestronglyMeasurable_const)).mul hdt_c.aestronglyMeasurable).add
        (((continuous_kruzkovFlux hf₁ k).comp_aestronglyMeasurable hum).mul
          hdx_c.aestronglyMeasurable)) ?_
    filter_upwards [hbd] with p hp
    by_cases hpt : p ∈ tsupport φ
    · rw [indicator_of_mem hpt]
      have h1 : |Function.uncurry u p - k| ≤ max M 0 + |k| :=
        (abs_sub _ _).trans (add_le_add (hp.trans (le_max_left M 0)) le_rfl)
      have h2 : |kruzkovFlux f₁ k (Function.uncurry u p)| ≤ max Mf 0 + |f₁ k| := by
        have habs : |kruzkovFlux f₁ k (Function.uncurry u p)| =
            |f₁ (Function.uncurry u p) - f₁ k| := by
          rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
        rw [habs]; exact (abs_sub _ _).trans
          (add_le_add ((hMf _ (abs_le.mp hp)).trans (le_max_left Mf 0)) le_rfl)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        exact mul_le_mul h1 ((hMdt p hpt).trans (le_max_left Mdt 0)) (abs_nonneg _)
          (add_nonneg (le_max_right M 0) (abs_nonneg k))
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul h2 ((hMdx p hpt).trans (le_max_left Mdx 0)) (abs_nonneg _)
          (add_nonneg (le_max_right Mf 0) (abs_nonneg _))
    · rw [indicator_of_notMem hpt]
      simp [deriv_fst_eq_fderiv hφ1 p, deriv_snd_eq_fderiv hφ1 p,
        fderiv_eq_zero_of_notMem_tsupport hpt]
  have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|Function.uncurry u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f₂ k (Function.uncurry u p) * deriv (fun w ↦ φ (p.1, w)) p.2) =
      ∫ p in Ioi (0 : ℝ) ×ˢ univ,
        ((|Function.uncurry u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f₁ k (Function.uncurry u p) * deriv (fun w ↦ φ (p.1, w)) p.2) +
        ck * deriv (fun w ↦ φ (p.1, w)) p.2) := by
    refine setIntegral_congr_ae hD_meas ?_
    filter_upwards [(ae_restrict_iff' hD_meas).mp hflux_shift] with p hp hmem; rw [hp hmem]; ring
  rw [hcongr, integral_add hmain_int (hdx_int.const_mul ck).integrableOn, hdx_zero, add_zero]
  exact hu.satisfiesKruzkovEntropy1DOn.entropy_ineq k hφ

/-- For any $C^2$ flux `f` with `c ≤ f''` on `[-M, M]`, `laxOleinikCanonicalSol` on
`convexFluxExtension f M` is a global 1D Kružkov entropy solution for `f`. -/
theorem isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    IsKruzkovEntropySolution1D f u₀ (laxOleinikCanonicalSol (convexFluxExtension f M) M u₀) := by
  have hft2 := contDiff_convexFluxExtension (M := M) hf
  have hft_sc := strictConvexOn_convexFluxExtension hf hM hc hf''
  refine isKruzkovEntropySolution1D_congr_flux_Icc hft2.continuous hf.continuous
    (fun _ hs ↦ convexFluxExtension_eq_of_mem_Icc hM hs) ?_
    (isKruzkovEntropySolution1D_laxOleinik hft2 hft_sc hM hu₀_loc hu₀_bd)
  filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
  exact abs_laxOleinikCanonicalSol_le hft2 hft_sc hM hu₀_loc hu₀_bd hp.1 p.2

/-- **Lax–Oleinik Oleĭnik regularity**: `laxOleinikCanonicalSol f M u₀ t` satisfies the sharp
pointwise lower Oleĭnik bound `HasLowerOleinikBound (1 / (c * t)) · 0` for every `t > 0`. -/
theorem hasLowerOleinikBound_laxOleinikCanonicalSol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasLowerOleinikBound (1 / (c * t)) (laxOleinikCanonicalSol f M u₀ t) 0 := by
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hft1 : ContDiff ℝ 1 ft := (contDiff_modifiedSuperlinearFlux hf hR).of_le (by norm_num)
  have hft_sc := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  let L := scalarLegendre ft
  have hL1 := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLsc := strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot ((M : ℝ) + 1)
  have hmono := monotone_laxOleinikMinArg hL1.continuous hLsc
    (lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd) hC ht
  intro x₁ x₂ hx; set u := laxOleinikCanonicalSol f M u₀ t
  have hu1_bd := abs_laxOleinikCanonicalSol_le hf hfc hM hu₀_loc hu₀_bd ht x₁
  have hu2_bd := abs_laxOleinikCanonicalSol_le hf hfc hM hu₀_loc hu₀_bd ht x₂
  have hd : ∀ x, |u x| ≤ M → deriv f (u x) = (x - laxOleinikMinArg L U₀ t x) / t := fun x hxM ↦ by
    rw [← deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR
      ⟨by dsimp only [R]; linarith [(abs_le.mp hxM).1, le_max_left M 0],
       by dsimp only [R]; linarith [(abs_le.mp hxM).2, le_max_left M 0]⟩]
    dsimp only [u]; rw [laxOleinikCanonicalSol_of_pos ht]
    exact deriv_flux_laxOleinikSol hft1 hft_sc hft_Top hft_Bot t x
  have hderiv_diff : deriv f (u x₂) - deriv f (u x₁) ≤ (x₂ - x₁) / t := by
    rw [hd x₁ hu1_bd, hd x₂ hu2_bd, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hmono hx.le]) ht.le
  rcases le_or_gt (u x₂) (u x₁) with hle | hlt
  · have hnn : 0 ≤ (1 / (c * t)) * (x₂ - x₁) := by positivity
    linarith
  · have hf'1 := contDiff1_deriv_of_contDiff2 hf
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hlt
      hf'1.continuous.continuousOn fun z _ ↦ (hf'1.differentiable one_ne_zero z).hasDerivAt
    have hc_le := hf'' ξ ⟨(abs_le.mp hu1_bd).1.trans hξ.1.le, hξ.2.le.trans (abs_le.mp hu2_bd).2⟩
    have hprod : c * (u x₂ - u x₁) ≤ (x₂ - x₁) / t := by
      have h1 : deriv (deriv f) ξ * (u x₂ - u x₁) = deriv f (u x₂) - deriv f (u x₁) := by
        rw [hslope]; have hne : u x₂ - u x₁ ≠ 0 := (sub_pos.mpr hlt).ne'; field_simp
      linarith [mul_le_mul_of_nonneg_right hc_le (sub_pos.mpr hlt).le]
    have hdiv := div_le_div_of_nonneg_right hprod hc.le
    have hne : c ≠ 0 := hc.ne'
    calc u x₂ - u x₁ = (c * (u x₂ - u x₁)) / c := by field_simp
      _ ≤ ((x₂ - x₁) / t) / c := hdiv
      _ = 1 / (c * t) * (x₂ - x₁) + 0 := by field_simp; ring

/-- Every spatial slice `laxOleinikCanonicalSol f M u₀ t` (`t > 0`) is jump-continuous on `ℝ`. -/
theorem isJumpContinuous_laxOleinikCanonicalSol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) : IsJumpContinuous (laxOleinikCanonicalSol f M u₀ t) :=
  (hasLowerOleinikBound_laxOleinikCanonicalSol hf hfc hM hc hf'' hu₀_loc hu₀_bd
    ht).isJumpContinuous

/-- One-sided limit ordering and Oleĭnik inequality for `laxOleinikCanonicalSol f M u₀ t`. -/
theorem laxOleinikCanonicalSol_limit_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    (∀ x, rightLimit (laxOleinikCanonicalSol f M u₀ t) x ≤
        leftLimit (laxOleinikCanonicalSol f M u₀ t) x) ∧
      (∀ y x, y < x → leftLimit (laxOleinikCanonicalSol f M u₀ t) x -
        rightLimit (laxOleinikCanonicalSol f M u₀ t) y ≤ 1 / (c * t) * (x - y)) := by
  have hol := hasLowerOleinikBound_laxOleinikCanonicalSol hf hfc hM hc hf'' hu₀_loc hu₀_bd ht
  have hjc := hol.isJumpContinuous
  refine ⟨fun x ↦ hol.hasLowerOleinikBoundAe.rightLimit_le_leftLimit hjc x, fun y x hyx ↦ ?_⟩
  simpa using hol.hasLowerOleinikBoundAe.leftLimit_sub_rightLimit_le hjc hyx

/-- Bounded variation on `Set.Icc a b` for `laxOleinikCanonicalSol f M u₀ t` (`t > 0`). -/
theorem boundedVariationOn_laxOleinikCanonicalSol_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    BoundedVariationOn (laxOleinikCanonicalSol f M u₀ t) (Set.Icc a b) :=
  (hasLowerOleinikBound_laxOleinikCanonicalSol hf hfc hM hc hf'' hu₀_loc hu₀_bd
    ht).boundedVariationOn_Icc a b

/-- Extended Lax–Oleinik Oleĭnik regularity via `convexFluxExtension f M`. -/
theorem hasLowerOleinikBound_laxOleinikCanonicalSol_extension {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s)
    {u₀ : ℝ → ℝ} (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasLowerOleinikBound (1 / (c * t))
      (laxOleinikCanonicalSol (convexFluxExtension f M) M u₀ t) 0 :=
  hasLowerOleinikBound_laxOleinikCanonicalSol (contDiff_convexFluxExtension hf)
    (strictConvexOn_convexFluxExtension hf hM hc hf'') hM hc
    (fun _ hs ↦ le_deriv_deriv_convexFluxExtension_of_mem_Icc hf hM hf'' hs) hu₀_loc hu₀_bd ht

/-- Concave symmetric Lax–Oleinik solution for a strictly concave $C^2$ flux `f`. -/
def laxOleinikConcaveSol (f : ℝ → ℝ) (M : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -laxOleinikCanonicalSol (fun s ↦ -f (-s)) M (-u₀) t x

/-- Definitional formula for `laxOleinikConcaveSol`. -/
theorem laxOleinikConcaveSol_def (f : ℝ → ℝ) (M : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    laxOleinikConcaveSol f M u₀ t x =
      -laxOleinikCanonicalSol (fun s ↦ -f (-s)) M (-u₀) t x := rfl

/-- At `t ≤ 0`, `laxOleinikConcaveSol f M u₀ t x = u₀ x`. -/
@[simp, grind =] theorem laxOleinikConcaveSol_of_nonpos {f : ℝ → ℝ} {M : ℝ} {u₀ : ℝ → ℝ} {t : ℝ}
    (ht : t ≤ 0) (x : ℝ) : laxOleinikConcaveSol f M u₀ t x = u₀ x := by
  simp [laxOleinikConcaveSol_def, laxOleinikCanonicalSol_of_nonpos ht]

private lemma strictConvexOn_neg_comp_neg {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ univ f) :
    StrictConvexOn ℝ univ (fun s ↦ -f (-s)) := by
  have hneg := hf.neg
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h := hneg.2 (mem_univ (-x)) (mem_univ (-y)) (fun heq ↦ hxy (by linarith)) ha hb hab
  dsimp only [Pi.neg_apply, smul_eq_mul] at h ⊢
  rw [show a * -x + b * -y = -(a * x + b * y) by ring] at h; linarith

private lemma deriv_deriv_neg_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun r ↦ -f (-r))) s = -deriv (deriv f) (-s) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1 : Differentiable ℝ (deriv f) :=
    (contDiff1_deriv_of_contDiff2 hf).differentiable one_ne_zero
  have hd1 : deriv (fun r ↦ -f (-r)) = fun r ↦ deriv f (-r) := funext fun r ↦ by
    simpa [Function.comp_def] using ((hf1 (-r)).hasDerivAt.comp r (hasDerivAt_id' r).neg).neg.deriv
  rw [hd1]; simpa [Function.comp_def] using
    ((hf'1 (-s)).hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

/-- For any strictly concave $C^2$ flux `f` and $L^\infty$ datum `u₀`, `laxOleinikConcaveSol` is a
global 1D Kružkov entropy solution of `∂ₜ u + ∂ₓ(f(u)) = 0`. -/
theorem isKruzkovEntropySolution1D_laxOleinikConcaveSol {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConcaveOn ℝ univ f) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    IsKruzkovEntropySolution1D f u₀ (laxOleinikConcaveSol f M u₀) := by
  let g : ℝ → ℝ := fun s ↦ -f (-s)
  have hg_cd : ContDiff ℝ 2 g := (hf.comp contDiff_neg).neg
  have hv := isKruzkovEntropySolution1D_laxOleinik hg_cd (strictConvexOn_neg_comp_neg hfc)
    hM hu₀_loc.neg (hu₀_bd.mono fun x hx ↦ by simpa using hx)
  let v := laxOleinikCanonicalSol g M (-u₀)
  refine ⟨hv.memLp_top.neg, fun _ ht ↦ (hv.locallyIntegrable ht).neg,
    Eventually.of_forall fun x ↦ laxOleinikConcaveSol_of_nonpos le_rfl x,
    fun K hK t₀ ht₀ ↦ (hv.tendsto_l1 hK ht₀).congr fun t ↦ ?_,
    hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn.neg, ?_, fun k φ hφ ↦ ?_⟩
  · have heq : (fun x ↦ laxOleinikConcaveSol f M u₀ t x - laxOleinikConcaveSol f M u₀ t₀ x) =
        -(fun x ↦ v t x - v t₀ x) := funext fun x ↦ by
      dsimp only [Pi.neg_apply, laxOleinikConcaveSol, v, g]; ring
    rw [← eLpNorm_neg (fun x ↦ v t x - v t₀ x), ← heq]
  · rw [show f ∘ Function.uncurry (laxOleinikConcaveSol f M u₀) = -(g ∘ Function.uncurry v) from
      funext fun p ↦ by
        dsimp only [Function.comp_apply, Function.uncurry, Pi.neg_apply, laxOleinikConcaveSol, v, g]
        ring]
    exact hv.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux.neg
  · have hkf : ∀ z : ℝ, kruzkovFlux f k (-z) = kruzkovFlux g (-k) z := fun z ↦ by
      rw [kruzkovFlux_apply, kruzkovFlux_apply]
      rcases lt_trichotomy (-z) k with hlt | heq | hgt
      · simp only [not_le.mpr hlt, ↓reduceIte, show -k ≤ z by linarith, g, neg_neg]; ring
      · simp only [show k ≤ -z by linarith, ↓reduceIte, show -k ≤ z by linarith, g, neg_neg]
        rw [heq]; ring
      · simp only [hgt.le, ↓reduceIte, show ¬ -k ≤ z by linarith, g, neg_neg]; ring
    have heq_int : (fun p : ℝ × ℝ ↦
        |Function.uncurry (laxOleinikConcaveSol f M u₀) p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (Function.uncurry (laxOleinikConcaveSol f M u₀) p) *
            deriv (fun w ↦ φ (p.1, w)) p.2) =
        fun p : ℝ × ℝ ↦
          |Function.uncurry v p - (-k)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux g (-k) (Function.uncurry v p) * deriv (fun w ↦ φ (p.1, w)) p.2 := by
      ext p
      have habs : |Function.uncurry (laxOleinikConcaveSol f M u₀) p - k| =
          |Function.uncurry v p - (-k)| := by
        dsimp only [Function.uncurry, laxOleinikConcaveSol, v, g]
        rw [show -laxOleinikCanonicalSol (fun s ↦ -f (-s)) M (-u₀) p.1 p.2 - k =
            -(laxOleinikCanonicalSol (fun s ↦ -f (-s)) M (-u₀) p.1 p.2 - (-k)) by ring, abs_neg]
      rw [habs, show Function.uncurry (laxOleinikConcaveSol f M u₀) p = -(Function.uncurry v p) from
        rfl, hkf]
    rw [heq_int]; exact hv.satisfiesKruzkovEntropy1DOn.entropy_ineq (-k) hφ

/-- **Concave Lax–Oleinik Oleĭnik regularity**: upper Oleĭnik bound, jump-continuity,
`leftLimit ≤ rightLimit`, and bounded variation for `laxOleinikConcaveSol f M u₀ t`. -/
theorem laxOleinikConcaveSol_oleinik_regularity {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConcaveOn ℝ univ f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hf'' : ∀ s ∈ Set.Icc (-M) M, deriv (deriv f) s ≤ -c) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) :
    HasUpperOleinikBound (1 / (c * t)) (laxOleinikConcaveSol f M u₀ t) 0 ∧
      IsJumpContinuous (laxOleinikConcaveSol f M u₀ t) ∧
      (∀ x, leftLimit (laxOleinikConcaveSol f M u₀ t) x ≤
        rightLimit (laxOleinikConcaveSol f M u₀ t) x) ∧
      (∀ a b, BoundedVariationOn (laxOleinikConcaveSol f M u₀ t) (Set.Icc a b)) := by
  let g : ℝ → ℝ := fun s ↦ -f (-s)
  have hg'' : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv g) s := fun s hs ↦ by
    rw [deriv_deriv_neg_comp_neg hf s]
    linarith [hf'' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have hol_u : HasUpperOleinikBound (1 / (c * t)) (laxOleinikConcaveSol f M u₀ t) 0 :=
    (hasLowerOleinikBound_laxOleinikCanonicalSol ((hf.comp contDiff_neg).neg)
      (strictConvexOn_neg_comp_neg hfc) hM hc hg'' hu₀_loc.neg
      (hu₀_bd.mono fun x hx ↦ by simpa using hx) ht).neg
  exact ⟨hol_u, hol_u.isJumpContinuous,
    fun x ↦ hol_u.hasUpperOleinikBoundAe.leftLimit_le_rightLimit hol_u.isJumpContinuous x,
    fun a b ↦ hol_u.boundedVariationOn_Icc a b⟩

end LaxOleinikRegularity

/-! ### Section 4: Positive, Sharpness, and Negative Witnesses -/

section Witnesses

/-- Positive witness: the centered Burgers rarefaction wave satisfies `HasLowerOleinikBound (1 / t)`
for every `t > 0`. -/
theorem burgersRarefaction_hasLowerOleinikBound {t : ℝ} (ht : 0 < t) :
    HasLowerOleinikBound (1 / t) (fun x ↦ burgersRarefaction (t, x)) 0 := by
  intro x₁ x₂ hx
  have hmin : ∀ a b : ℝ, a ≤ b → min (1 : ℝ) b - min 1 a ≤ b - a := fun _ _ _ ↦ by
    simp only [min_def]; split_ifs <;> linarith
  have hmax : ∀ a b : ℝ, a ≤ b → max (0 : ℝ) b - max 0 a ≤ b - a := fun _ _ _ ↦ by
    simp only [max_def]; split_ifs <;> linarith
  have hdiv : x₁ / t ≤ x₂ / t := div_le_div_of_nonneg_right hx.le ht.le
  simpa [burgersRarefaction_apply, one_div, div_eq_inv_mul, mul_sub] using
    (hmax _ _ (min_le_min_left 1 hdiv)).trans (hmin _ _ hdiv)

/-- Positive witness: the compressive Burgers shock `travelingStep (1 / 2) 1 0` satisfies
`HasLowerOleinikBound 0 · 0`. -/
theorem burgersCompressiveShock_hasLowerOleinikBound (t : ℝ) :
    HasLowerOleinikBound 0 (fun x ↦ travelingStep (1 / 2 : ℝ) (1 : ℝ) 0 (t, x)) 0 := by
  intro x₁ x₂ _; simp only [travelingStep_apply]; split_ifs <;> linarith

/-- Negative witness: the expansive Burgers shock `travelingStep (1 / 2) 0 1` fails
`HasLowerOleinikBoundAe c · 0` for every `c : ℝ` and `t : ℝ`. -/
theorem not_hasLowerOleinikBoundAe_expansiveShock (c t : ℝ) :
    ¬ HasLowerOleinikBoundAe c (fun x ↦ travelingStep (1 / 2 : ℝ) (0 : ℝ) 1 (t, x)) 0 := by
  rintro ⟨S, hS, hbd⟩
  let m : ℝ := (1 / 2 : ℝ) * t; let ε : ℝ := 1 / (2 * (max c 0 + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨x₁, hx₁S, hx₁⟩ := exists_mem_inter_Ioo_of_ae hS (show m - ε < m by linarith)
  obtain ⟨x₂, hx₂S, hx₂⟩ := exists_mem_inter_Ioo_of_ae hS (show m < m + ε by linarith)
  have h1 := hbd x₁ hx₁S x₂ hx₂S (hx₁.2.trans hx₂.1)
  simp only [travelingStep_apply, show x₁ < (1 / 2 : ℝ) * t from hx₁.2, ↓reduceIte,
    show ¬ x₂ < (1 / 2 : ℝ) * t from not_lt.mpr hx₂.1.le, add_zero] at h1
  have hc_le : c * (x₂ - x₁) ≤ max c 0 * (x₂ - x₁) :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) (by linarith [hx₁.2, hx₂.1])
  have hmul : max c 0 * (x₂ - x₁) ≤ max c 0 * (2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith [hx₁.1, hx₂.2]) (le_max_right c 0)
  have hlt1 : max c 0 * (2 * ε) < 1 := by
    rw [show max c 0 * (2 * ε) = max c 0 / (max c 0 + 1) by dsimp only [ε]; field_simp]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  linarith

/-- Non-vacuous Lax–Oleinik Burgers shock regularity witness for
`u₀ x = if x < 0 then 1 else 0`. -/
theorem laxOleinikCanonicalSol_burgersShock_regularity {t : ℝ} (ht : 0 < t) :
    let u₀ : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
    let u := laxOleinikCanonicalSol burgersFlux 1 u₀
    IsKruzkovEntropySolution1D burgersFlux u₀ u ∧ HasLowerOleinikBound (1 / t) (u t) 0 ∧
      IsJumpContinuous (u t) ∧ (∀ a b, BoundedVariationOn (u t) (Set.Icc a b)) := by
  intro u₀ u
  have hf2 : ContDiff ℝ 2 burgersFlux := by
    rw [show burgersFlux = fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 from funext burgersFlux_apply]
    exact contDiff_const.mul (contDiff_id.pow 2)
  have hf'' : ∀ s ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ deriv (deriv burgersFlux) s := fun s _ ↦ by
    rw [show deriv burgersFlux = fun v : ℝ ↦ v from funext deriv_burgersFlux,
      (hasDerivAt_id' s).deriv]
  have hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ 1 := Eventually.of_forall fun x ↦ by
    dsimp only [u₀]; split_ifs <;> norm_num
  have hu₀_loc : LocallyIntegrable u₀ volume :=
    (memLp_top_of_bound (Measurable.ite measurableSet_Iio measurable_const
      measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num)).locallyIntegrable le_top
  have hol := hasLowerOleinikBound_laxOleinikCanonicalSol hf2 strictConvexOn_burgersFlux
    zero_le_one zero_lt_one hf'' hu₀_loc hu₀_bd ht
  exact ⟨isKruzkovEntropySolution1D_laxOleinik hf2 strictConvexOn_burgersFlux zero_le_one hu₀_loc
    hu₀_bd, by simpa [one_mul] using hol, hol.isJumpContinuous,
    fun a b ↦ hol.boundedVariationOn_Icc a b⟩

end Witnesses

end ConservationLaw
