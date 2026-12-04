module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal

import TauCeti.MeasureTheory.Integral.Average

/-!
# Muckenhoupt $A_\infty$ Weights, Reverse Hölder Classes, and Weight Stability

This module defines the Muckenhoupt $A_\infty(\mu)$ weight class
(`MeasureTheory.IsMuckenhouptInfty`) and the reverse Hölder classes $RH_s(\mu)$
(`MeasureTheory.IsReverseHolderWith`, `MeasureTheory.IsReverseHolder`) on general pseudometric
measure spaces, establishes their complete basic APIs, inclusions $A_1 \subseteq A_p \subseteq
A_\infty$, weighted doubling of $A_\infty$ weights, subset-comparison consequences of reverse
Hölder inequalities, truncation, lattice, additive, and log-convex/power stability, and abstract
openness and power-raise self-improvement deductions from reverse Hölder inequalities.

## Main declarations

* `MeasureTheory.IsMuckenhouptInfty`, `MeasureTheory.isMuckenhouptInfty_def`,
  `MeasureTheory.isMuckenhouptInfty_iff`, `MeasureTheory.IsMuckenhouptInfty.aemeasurable`,
  `MeasureTheory.IsMuckenhouptInfty.ae_pos_lt_top`, `MeasureTheory.IsMuckenhouptInfty.congr_ae`,
  `MeasureTheory.IsMuckenhouptWeight.isMuckenhouptInfty`,
  `MeasureTheory.IsMuckenhouptOne.isMuckenhouptInfty`, `MeasureTheory.isMuckenhouptInfty_const`,
  `MeasureTheory.IsMuckenhouptInfty.const_mul`,
  `MeasureTheory.IsMuckenhouptInfty.isDoublingMeasure_withDensity`: Muckenhoupt $A_\infty(\mu)$
  weight class, inclusions, scaling, and weighted doubling.
* `MeasureTheory.IsReverseHolderWith`, `MeasureTheory.isReverseHolderWith_def`,
  `MeasureTheory.isReverseHolderWith_iff`, `MeasureTheory.IsReverseHolderWith.mono`,
  `MeasureTheory.IsReverseHolderWith.congr_ae`, `MeasureTheory.IsReverseHolderWith.const_mul`,
  `MeasureTheory.IsReverseHolderWith.anti_exponent`,
  `MeasureTheory.IsReverseHolderWith.withDensity_div_le`, `MeasureTheory.IsReverseHolder`,
  `MeasureTheory.isReverseHolder_def`, `MeasureTheory.isReverseHolder_iff`,
  `MeasureTheory.IsReverseHolder.aemeasurable`, `MeasureTheory.IsReverseHolder.ae_pos_lt_top`,
  `MeasureTheory.IsReverseHolder.congr_ae`, `MeasureTheory.IsReverseHolder.const_mul`,
  `MeasureTheory.IsReverseHolder.anti_exponent`, `MeasureTheory.isReverseHolder_const`: reverse
  Hölder classes $RH_s(\mu)$, scaling, exponent antitonicity, and subset-comparison consequence.
* `MeasureTheory.IsMuckenhouptOneWith.min_const`, `MeasureTheory.IsMuckenhouptOne.min_const`,
  `MeasureTheory.muckenhouptConst_min_le`, `MeasureTheory.IsMuckenhouptWeight.min`,
  `MeasureTheory.muckenhouptConst_min_const_le`, `MeasureTheory.isMuckenhouptWeight_min_const`,
  `MeasureTheory.muckenhouptConst_add_le`, `MeasureTheory.IsMuckenhouptWeight.add`,
  `MeasureTheory.muckenhouptConst_max_le`, `MeasureTheory.IsMuckenhouptWeight.max`,
  `MeasureTheory.isMuckenhouptWeight_max_const`, `MeasureTheory.muckenhouptConst_rpow_mul_rpow_le`,
  `MeasureTheory.IsMuckenhouptWeight.rpow_mul_rpow`, `MeasureTheory.muckenhouptConst_rpow_le`,
  `MeasureTheory.IsMuckenhouptWeight.rpow`, `MeasureTheory.isMuckenhouptInfty_min_const`,
  `MeasureTheory.isMuckenhouptInfty_max_const`, `MeasureTheory.IsMuckenhouptInfty.min`,
  `MeasureTheory.IsMuckenhouptInfty.max`, `MeasureTheory.IsMuckenhouptInfty.add`,
  `MeasureTheory.IsMuckenhouptInfty.rpow`, `MeasureTheory.IsMuckenhouptInfty.rpow_mul_rpow`:
  truncation, lattice, additive, and log-convex/power stability.
* `MeasureTheory.IsReverseHolder.exists_lt_isMuckenhouptWeight`,
  `MeasureTheory.IsReverseHolder.exists_rpow_isMuckenhouptWeight`,
  `MeasureTheory.IsReverseHolder.exists_rpow_isMuckenhouptOne`: openness and power-raise
  self-improvement deduced from reverse Hölder inequalities on general pseudometric measure spaces.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Muckenhoupt $A_\infty$ and Reverse Hölder Classes -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A weight `w : X → ℝ≥0∞` belongs to the Muckenhoupt class $A_\infty(\mu)$ if it belongs to
$A_p(\mu)$ for some finite exponent `1 < p`. -/
def IsMuckenhouptInfty (μ : Measure X) (w : X → ℝ≥0∞) : Prop :=
  ∃ p : ℝ, 1 < p ∧ IsMuckenhouptWeight μ p w

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptInfty`. -/
theorem isMuckenhouptInfty_def (μ : Measure X) (w : X → ℝ≥0∞) :
    IsMuckenhouptInfty μ w = (∃ p : ℝ, 1 < p ∧ IsMuckenhouptWeight μ p w) := rfl

@[simp, grind =]
theorem isMuckenhouptInfty_iff {μ : Measure X} {w : X → ℝ≥0∞} :
    IsMuckenhouptInfty μ w ↔ ∃ p : ℝ, 1 < p ∧ IsMuckenhouptWeight μ p w := Iff.rfl

/-- Every $A_\infty(\mu)$ weight is `μ`-almost everywhere measurable. -/
theorem IsMuckenhouptInfty.aemeasurable {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) : AEMeasurable w μ := by
  obtain ⟨_, _, h⟩ := hw; exact (isMuckenhouptWeight_iff.mp h).1

/-- Every $A_\infty(\mu)$ weight satisfies `0 < w x < ∞` `μ`-almost everywhere. -/
theorem IsMuckenhouptInfty.ae_pos_lt_top {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ := by
  obtain ⟨_, _, h⟩ := hw; exact (isMuckenhouptWeight_iff.mp h).2.1

/-- Almost-everywhere congruence of `IsMuckenhouptInfty`. -/
theorem IsMuckenhouptInfty.congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w₁) (heq : w₁ =ᵐ[μ] w₂) : IsMuckenhouptInfty μ w₂ := by
  obtain ⟨p, hp, h⟩ := hw; exact ⟨p, hp, h.congr_ae heq⟩

/-- Inclusion $A_p(\mu) \subseteq A_\infty(\mu)$ for every `1 < p`. -/
theorem IsMuckenhouptWeight.isMuckenhouptInfty {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) : IsMuckenhouptInfty μ w :=
  ⟨p, hp, hw⟩

/-- Inclusion $A_1(\mu) \subseteq A_\infty(\mu)$. -/
theorem IsMuckenhouptOne.isMuckenhouptInfty [OpensMeasurableSpace X] {μ : Measure X}
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) : IsMuckenhouptInfty μ w :=
  ⟨2, one_lt_two, hw.isMuckenhouptWeight one_lt_two⟩

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines an $A_\infty(\mu)$ weight. -/
theorem isMuckenhouptInfty_const [OpensMeasurableSpace X] (μ : Measure X) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) : IsMuckenhouptInfty μ (fun _ ↦ c) :=
  (isMuckenhouptOne_const μ hc₀ hc_top).isMuckenhouptInfty

/-- Positive scalar stability of `IsMuckenhouptWeight` (`1 < p`, `0 < c < ∞`). -/
theorem IsMuckenhouptWeight.const_mul {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptWeight μ p (fun x ↦ c * w x) := by
  have hw' := isMuckenhouptWeight_iff.mp hw
  refine isMuckenhouptWeight_iff.mpr ⟨aemeasurable_const.mul hw'.1, ?_, ?_⟩
  · filter_upwards [hw'.2.1] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.mul_pos hc₀.ne' hx0.ne', ENNReal.mul_lt_top hc_top hxt⟩
  · rw [muckenhouptConst_const_mul μ hp hc₀ hc_top w]
    exact hw'.2.2

/-- Positive scalar stability of `IsMuckenhouptInfty` (`0 < c < ∞`). -/
theorem IsMuckenhouptInfty.const_mul {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptInfty μ (fun x ↦ c * w x) := by
  obtain ⟨p, hp, h⟩ := hw
  exact ⟨p, hp, h.const_mul hp hc₀ hc_top⟩

/-- Global doubling of `μ.withDensity w` for any $w \in A_\infty(\mu)$ on a doubling space with
positive finite open-ball measures. -/
theorem IsMuckenhouptInfty.isDoublingMeasure_withDensity [OpensMeasurableSpace X] {μ : Measure X}
    [IsDoublingMeasure μ]
    (hball : ∀ (x : X) {r : ℝ}, 0 < r → 0 < μ (ball x r) ∧ μ (ball x r) < ∞)
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptInfty μ w) :
    IsDoublingMeasure (μ.withDensity w) := by
  obtain ⟨p, hp, h⟩ := hw
  exact h.isDoublingMeasure_withDensity hball hp

/-- A weight `w : X → ℝ≥0∞` satisfies the reverse Hölder inequality $RH_s(\mu)$ with constant
`C : ℝ≥0` if `(⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (1 / s) ≤ C * ⨍⁻ y in ball x r, w y ∂μ` for every
open ball `ball x r` (`0 < r`). -/
def IsReverseHolderWith (μ : Measure X) (s : ℝ) (C : ℝ≥0) (w : X → ℝ≥0∞) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r →
    (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (1 / s) ≤ (C : ℝ≥0∞) * ⨍⁻ y in ball x r, w y ∂μ

/-- Definitional unfolding of `MeasureTheory.IsReverseHolderWith`. -/
theorem isReverseHolderWith_def (μ : Measure X) (s : ℝ) (C : ℝ≥0) (w : X → ℝ≥0∞) :
    IsReverseHolderWith μ s C w =
      (∀ (x : X) {r : ℝ}, 0 < r →
        (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (1 / s) ≤ (C : ℝ≥0∞) * ⨍⁻ y in ball x r, w y ∂μ) := rfl

@[simp, grind =]
theorem isReverseHolderWith_iff {μ : Measure X} {s : ℝ} {C : ℝ≥0} {w : X → ℝ≥0∞} :
    IsReverseHolderWith μ s C w ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (1 / s) ≤ (C : ℝ≥0∞) * ⨍⁻ y in ball x r, w y ∂μ :=
  Iff.rfl

/-- Monotonicity of `IsReverseHolderWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsReverseHolderWith.mono {μ : Measure X} {s : ℝ} {C₁ C₂ : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsReverseHolderWith μ s C₁ w) (hC : C₁ ≤ C₂) : IsReverseHolderWith μ s C₂ w :=
  fun x _ hr ↦ (h x hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)

/-- Almost-everywhere congruence of `IsReverseHolderWith`. -/
theorem IsReverseHolderWith.congr_ae {μ : Measure X} {s : ℝ} {C : ℝ≥0} {w₁ w₂ : X → ℝ≥0∞}
    (h : IsReverseHolderWith μ s C w₁) (heq : w₁ =ᵐ[μ] w₂) : IsReverseHolderWith μ s C w₂ := by
  intro x r hr
  have hr₁ : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae heq
  have hr₂ : (fun y ↦ w₁ y ^ s) =ᵐ[μ.restrict (ball x r)] (fun y ↦ w₂ y ^ s) :=
    hr₁.mono fun y hy ↦ by dsimp; rw [hy]
  rw [← laverage_congr hr₂, ← laverage_congr hr₁]
  exact h x hr

/-- Positive scalar invariance of `IsReverseHolderWith` (`0 < s`, `c < ∞`). -/
theorem IsReverseHolderWith.const_mul {μ : Measure X} {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    {w : X → ℝ≥0∞} (h : IsReverseHolderWith μ s C w) {c : ℝ≥0∞} (hc_top : c < ∞) :
    IsReverseHolderWith μ s C (fun x ↦ c * w x) := by
  intro x r hr
  have h1 : (fun y ↦ (c * w y) ^ s) = fun y ↦ c ^ s * w y ^ s :=
    funext fun y ↦ ENNReal.mul_rpow_of_nonneg c (w y) hs.le
  rw [h1, TauCeti.laverage_const_mul (ENNReal.rpow_ne_top_of_nonneg hs.le hc_top.ne),
    TauCeti.laverage_const_mul hc_top.ne, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one, mul_left_comm]
  exact mul_le_mul_right (h x hr) c

/-- A weight `w : X → ℝ≥0∞` belongs to the reverse Hölder class $RH_s(\mu)$ if `w` is `μ`-almost
everywhere measurable, `0 < w x < ∞` `μ`-almost everywhere, and `IsReverseHolderWith μ s C w` holds
for some `C : ℝ≥0`. -/
def IsReverseHolder (μ : Measure X) (s : ℝ) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧ ∃ C : ℝ≥0, IsReverseHolderWith μ s C w

/-- Definitional unfolding of `MeasureTheory.IsReverseHolder`. -/
theorem isReverseHolder_def (μ : Measure X) (s : ℝ) (w : X → ℝ≥0∞) :
    IsReverseHolder μ s w = (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsReverseHolderWith μ s C w) := rfl

@[simp, grind =]
theorem isReverseHolder_iff {μ : Measure X} {s : ℝ} {w : X → ℝ≥0∞} :
    IsReverseHolder μ s w ↔ AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
      ∃ C : ℝ≥0, IsReverseHolderWith μ s C w := Iff.rfl

/-- Every `IsReverseHolder` weight is `μ`-almost everywhere measurable. -/
theorem IsReverseHolder.aemeasurable {μ : Measure X} {s : ℝ} {w : X → ℝ≥0∞}
    (h : IsReverseHolder μ s w) : AEMeasurable w μ := h.1

/-- Every `IsReverseHolder` weight satisfies `0 < w x < ∞` `μ`-almost everywhere. -/
theorem IsReverseHolder.ae_pos_lt_top {μ : Measure X} {s : ℝ} {w : X → ℝ≥0∞}
    (h : IsReverseHolder μ s w) : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ := h.2.1

/-- Almost-everywhere congruence of `IsReverseHolder`. -/
theorem IsReverseHolder.congr_ae {μ : Measure X} {s : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : IsReverseHolder μ s w₁) (heq : w₁ =ᵐ[μ] w₂) : IsReverseHolder μ s w₂ := by
  rcases h with ⟨hm, hpos, C, hC⟩
  exact ⟨hm.congr heq, by filter_upwards [hpos, heq] with x hx hxw; rwa [← hxw], C, hC.congr_ae heq⟩

/-- Positive scalar stability of `IsReverseHolder` (`0 < s`, `0 < c < ∞`). -/
theorem IsReverseHolder.const_mul {μ : Measure X} {s : ℝ} (hs : 0 < s) {w : X → ℝ≥0∞}
    (h : IsReverseHolder μ s w) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsReverseHolder μ s (fun x ↦ c * w x) := by
  rcases h with ⟨hm, hpos, C, hC⟩
  refine ⟨aemeasurable_const.mul hm, ?_, C, hC.const_mul hs hc_top⟩
  filter_upwards [hpos] with x ⟨hx0, hxt⟩
  exact ⟨ENNReal.mul_pos hc₀.ne' hx0.ne', ENNReal.mul_lt_top hc_top hxt⟩

/-- Antitonicity of `IsReverseHolderWith` in the exponent (`0 < s₁ ≤ s₂`). -/
theorem IsReverseHolderWith.anti_exponent {μ : Measure X} {s₁ s₂ : ℝ} {C : ℝ≥0} {w : X → ℝ≥0∞}
    (h : IsReverseHolderWith μ s₂ C w) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    IsReverseHolderWith μ s₁ C w := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs
  have hr : 1 ≤ s₂ / s₁ := (one_le_div hs₁).mpr hs
  intro x r hr_pos
  have hjensen : (⨍⁻ y in ball x r, w y ^ s₁ ∂μ) ^ (s₂ / s₁) ≤ ⨍⁻ y in ball x r, w y ^ s₂ ∂μ :=
    (TauCeti.rpow_laverage_le_laverage_rpow hr).trans_eq <|
      laverage_congr (.of_forall fun y ↦ by
        dsimp; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs₁.ne'])
  calc (⨍⁻ y in ball x r, w y ^ s₁ ∂μ) ^ (1 / s₁)
    _ = ((⨍⁻ y in ball x r, w y ^ s₁ ∂μ) ^ (s₂ / s₁)) ^ (1 / s₂) := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [hs₁.ne', hs₂.ne']
    _ ≤ (⨍⁻ y in ball x r, w y ^ s₂ ∂μ) ^ (1 / s₂) := ENNReal.rpow_le_rpow hjensen (by positivity)
    _ ≤ (C : ℝ≥0∞) * ⨍⁻ y in ball x r, w y ∂μ := h x hr_pos

/-- Antitonicity of `IsReverseHolder` in the exponent (`0 < s₁ ≤ s₂`). -/
theorem IsReverseHolder.anti_exponent {μ : Measure X} {s₁ s₂ : ℝ} {w : X → ℝ≥0∞}
    (h : IsReverseHolder μ s₂ w) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) : IsReverseHolder μ s₁ w := by
  rcases h with ⟨hm, hpos, C, hC⟩
  exact ⟨hm, hpos, C, hC.anti_exponent hs₁ hs⟩

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) belongs to `IsReverseHolder μ s` for
every `0 < s`. -/
theorem isReverseHolder_const (μ : Measure X) {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) : IsReverseHolder μ s (fun _ ↦ c) := by
  refine ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨hc₀, hc_top⟩, 1, fun x r _ ↦ ?_⟩
  rw [ENNReal.coe_one, one_mul]
  rcases eq_or_ne (μ (ball x r)) 0 with h0 | h0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with htop | htop
  · rw [setLAverage_eq, htop, ENNReal.div_top, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_const, setLIntegral_const,
    ENNReal.mul_div_cancel_right h0 htop, ENNReal.mul_div_cancel_right h0 htop,
    ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]

/-- Subset-comparison bound from `IsReverseHolderWith μ s C w` (`1 < s`): for every open ball
`ball x r` (`0 < r`) with `0 < μ (ball x r) < ∞` and measurable `S ⊆ ball x r`,
`(μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤ C * (μ S / μ (ball x r)) ^ (1 - 1 / s)`. -/
theorem IsReverseHolderWith.withDensity_div_le [OpensMeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 1 < s) {C : ℝ≥0} {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hRH : IsReverseHolderWith μ s C w) {x : X} {r : ℝ} (hr : 0 < r)
    (hB₀ : 0 < μ (ball x r)) (hB_top : μ (ball x r) ≠ ∞)
    {S : Set X} (hSm : MeasurableSet S) (hSB : S ⊆ ball x r) :
    (μ.withDensity w) S / (μ.withDensity w) (ball x r) ≤
      (C : ℝ≥0∞) * (μ S / μ (ball x r)) ^ (1 - 1 / s) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs1 : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs_pos).mpr hs)
  have hst : s.HolderConjugate (s / (s - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hs).mpr rfl
  have ht_inv : 1 / (s / (s - 1)) = 1 - 1 / s := by
    have : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'
    field_simp [hs_pos.ne']
  let B := ball x r
  have hhold : (μ.withDensity w) S ≤
      (∫⁻ y in B, w y ^ s ∂μ) ^ (1 / s) * μ S ^ (1 - 1 / s) := by
    let f : X → ℝ≥0∞ := S.indicator fun _ ↦ 1
    have hft : (fun y ↦ f y ^ (s / (s - 1))) = f := by
      ext y; by_cases hy : y ∈ S <;>
        simp [f, hy, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hst.symm.lt)]
    calc (μ.withDensity w) S = ∫⁻ y in B, w y * f y ∂μ := by
          rw [withDensity_apply _ hSm]
          have heq : (fun y ↦ w y * f y) = S.indicator w := by
            ext y; by_cases hy : y ∈ S <;> simp [f, hy]
          rw [heq, setLIntegral_indicator hSm, inter_eq_left.mpr hSB]
      _ ≤ (∫⁻ y in B, w y ^ s ∂μ) ^ (1 / s) *
            (∫⁻ y in B, f y ^ (s / (s - 1)) ∂μ) ^ (1 / (s / (s - 1))) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hst hw_meas.restrict
            (measurable_const.indicator hSm).aemeasurable
      _ = (∫⁻ y in B, w y ^ s ∂μ) ^ (1 / s) * μ S ^ (1 - 1 / s) := by
          rw [hft, ht_inv, setLIntegral_indicator hSm, setLIntegral_one, inter_eq_left.mpr hSB]
  have hmul : (μ.withDensity w) S ≤
      (C : ℝ≥0∞) * (μ S / μ B) ^ (1 - 1 / s) * (μ.withDensity w) B := by
    have hB_pow : μ B ^ (1 / s) * μ B ^ (1 - 1 / s) = μ B := by
      rw [← ENNReal.rpow_add _ _ hB₀.ne' hB_top, add_sub_cancel, ENNReal.rpow_one]
    have hcancel : μ B ^ (1 / s) = (μ B ^ (1 - 1 / s))⁻¹ * μ B := by
      calc μ B ^ (1 / s)
        _ = (μ B ^ (1 - 1 / s))⁻¹ * μ B ^ (1 - 1 / s) * μ B ^ (1 / s) := by
            rw [ENNReal.inv_mul_cancel (ENNReal.rpow_pos hB₀ hB_top).ne'
              (ENNReal.rpow_ne_top_of_nonneg hs1.le hB_top), one_mul]
        _ = (μ B ^ (1 - 1 / s))⁻¹ * μ B := by rw [mul_assoc, mul_comm (μ B ^ (1 - 1 / s)), hB_pow]
    calc (μ.withDensity w) S
      _ ≤ (∫⁻ y in B, w y ^ s ∂μ) ^ (1 / s) * μ S ^ (1 - 1 / s) := hhold
      _ = ((⨍⁻ y in B, w y ^ s ∂μ) ^ (1 / s) * μ B ^ (1 / s)) * μ S ^ (1 - 1 / s) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm _ (μ B),
            measure_mul_setLAverage _ hB_top]
      _ ≤ ((C : ℝ≥0∞) * ⨍⁻ y in B, w y ∂μ) * (μ B ^ (1 / s) * μ S ^ (1 - 1 / s)) := by
          rw [mul_assoc]; exact mul_le_mul_left (hRH x hr) _
      _ = (C : ℝ≥0∞) * (μ S / μ B) ^ (1 - 1 / s) * (μ.withDensity w) B := by
          rw [withDensity_apply _ measurableSet_ball, ← measure_mul_setLAverage _ hB_top,
            ENNReal.div_rpow_of_nonneg _ _ hs1.le, ENNReal.div_eq_inv_mul, hcancel]; ring
  rcases eq_or_ne ((μ.withDensity w) B) 0 with h0 | h0
  · rw [show (μ.withDensity w) S = 0 from nonpos_iff_eq_zero.mp (h0 ▸ measure_mono hSB),
      ENNReal.zero_div]
    exact zero_le
  rcases eq_or_ne ((μ.withDensity w) B) ∞ with htop | htop
  · rw [htop, ENNReal.div_top]; exact zero_le
  exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl htop)).mpr hmul

end Definitions

/-! ### 2. Truncation, Lattice, Additive, and Power Stability -/

section MeasureHelpers

variable {X : Type*} [MeasurableSpace X]

private lemma rpow_add_le_two_rpow_mul_add {a b : ℝ≥0∞} {t : ℝ} (ht : 0 < t) :
    (a + b) ^ t ≤ 2 ^ t * (a ^ t + b ^ t) := by
  have hsum : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ t ≤ (2 * max a b) ^ t := ENNReal.rpow_le_rpow hsum ht.le
    _ = 2 ^ t * max a b ^ t := ENNReal.mul_rpow_of_nonneg 2 (max a b) ht.le
    _ ≤ 2 ^ t * (a ^ t + b ^ t) := by
        refine mul_le_mul_right ?_ _
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma setLAverage_const_le (μ : Measure X) (s : Set X) (c : ℝ≥0∞) :
    ⨍⁻ _ in s, c ∂μ ≤ c := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop]
  rw [setLAverage_eq, setLIntegral_const, ENNReal.mul_div_cancel_right h0 htop]

private lemma min_rpow_neg_le_add (a b : ℝ≥0∞) (α : ℝ) :
    min a b ^ (-α) ≤ a ^ (-α) + b ^ (-α) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h]; exact le_add_self

private lemma max_rpow_neg_le_left (a b : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) :
    max a b ^ (-α) ≤ a ^ (-α) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (le_max_left a b) hα)

private lemma add_rpow_neg_le_left (a b : ℝ≥0∞) {α : ℝ} (hα : 0 ≤ α) :
    (a + b) ^ (-α) ≤ a ^ (-α) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow le_self_add hα)

private lemma setLAverage_add_le (μ : Measure X) (s : Set X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ⨍⁻ y in s, (f y + g y) ∂μ ≤ ⨍⁻ y in s, f y ∂μ + ⨍⁻ y in s, g y ∂μ := by
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (lintegral_add_left' hf.restrict g).le _

private lemma setLAverage_rpow_mul_rpow_le {μ : Measure X} (s : Set X) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ⨍⁻ y in s, f y ^ θ * g y ^ (1 - θ) ∂μ ≤
      (⨍⁻ y in s, f y ∂μ) ^ θ * (⨍⁻ y in s, g y ∂μ) ^ (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hθ0).mpr hθ1, by simp⟩
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [setLAverage_eq, setLIntegral_measure_zero _ _ h0, ENNReal.zero_rpow_of_pos hθ0]
  rcases eq_or_ne (μ s) ∞ with htop | htop
  · simp [setLAverage_eq, htop, ENNReal.zero_rpow_of_pos hθ0]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict s) hconj
    (hf.restrict.pow_const θ) (hg.restrict.pow_const (1 - θ))
  have hfp : ∀ y, (f y ^ θ) ^ (1 / θ) = f y := fun y ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one]
  have hgp : ∀ y, (g y ^ (1 - θ)) ^ (1 / (1 - θ)) = g y := fun y ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel h1θ.ne', ENNReal.rpow_one]
  simp_rw [hfp, hgp, one_div_one_div] at hhold
  rw [setLAverage_eq, setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hθ0.le,
    ENNReal.div_rpow_of_nonneg _ _ h1θ.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul]
  have hμ_split : (μ s)⁻¹ = (μ s ^ θ)⁻¹ * (μ s ^ (1 - θ))⁻¹ := by
    rw [← ENNReal.mul_inv (.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) htop).ne')
      (.inl (ENNReal.rpow_ne_top_of_nonneg hθ0.le htop)),
      ← ENNReal.rpow_add _ _ h0 htop, add_sub_cancel, ENNReal.rpow_one]
  calc (μ s)⁻¹ * ∫⁻ y in s, f y ^ θ * g y ^ (1 - θ) ∂μ
    _ ≤ (μ s)⁻¹ * ((∫⁻ y in s, f y ∂μ) ^ θ * (∫⁻ y in s, g y ∂μ) ^ (1 - θ)) :=
        mul_le_mul_right hhold _
    _ = ((μ s ^ θ)⁻¹ * (∫⁻ y in s, f y ∂μ) ^ θ) *
          ((μ s ^ (1 - θ))⁻¹ * (∫⁻ y in s, g y ∂μ) ^ (1 - θ)) := by rw [hμ_split]; ring

end MeasureHelpers

section Stability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Truncation stability for `IsMuckenhouptOneWith`: truncating `w` from above at `c : ℝ≥0∞`
preserves $A_1$ with uniform constant `max C 1`. -/
theorem IsMuckenhouptOneWith.min_const {C : ℝ≥0} {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOneWith C μ w) (c : ℝ≥0∞) :
    IsMuckenhouptOneWith (max C 1) μ (fun x ↦ min (w x) c) := by
  rw [isMuckenhouptOneWith_iff]
  filter_upwards [isMuckenhouptOneWith_iff.mp hw] with x hx
  refine TauCeti.uncenteredMaximalFunction_le fun y r hxy ↦ ?_
  simp only [eNorm_eq_self]
  rcases le_total (w x) c with hwc | hwc
  · rw [min_eq_left hwc]
    calc ⨍⁻ z in ball y r, min (w z) c ∂μ
      _ ≤ ⨍⁻ z in ball y r, w z ∂μ := setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_left _ _)
      _ ≤ TauCeti.uncenteredMaximalFunction μ w x := by
          simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hxy
      _ ≤ (C : ℝ≥0∞) * w x := hx
      _ ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * w x :=
          mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left C 1)) _
  · rw [min_eq_right hwc]
    calc ⨍⁻ z in ball y r, min (w z) c ∂μ
      _ ≤ ⨍⁻ _ in ball y r, c ∂μ := setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_right _ _)
      _ ≤ c := setLAverage_const_le μ (ball y r) c
      _ = 1 * c := (one_mul c).symm
      _ ≤ ((max C 1 : ℝ≥0) : ℝ≥0∞) * c :=
          mul_le_mul_left (by exact_mod_cast le_max_right C 1) _

/-- Truncation stability for `IsMuckenhouptOne`: for `0 < c < ∞`, `min w c ∈ A_1(μ)`. -/
theorem IsMuckenhouptOne.min_const {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptOne μ w) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptOne μ (fun x ↦ min (w x) c) := by
  rcases isMuckenhouptOne_iff.mp hw with ⟨hm, hpos, C, hC⟩
  refine isMuckenhouptOne_iff.mpr ⟨hm.min aemeasurable_const, ?_, max C 1, hC.min_const c⟩
  filter_upwards [hpos] with x ⟨hx0, _⟩
  exact ⟨lt_min hx0 hc₀, (min_le_right _ _).trans_lt hc_top⟩

/-- Quantitative pointwise-minimum bound for `muckenhouptConst` (`1 < p`):
`[min w₁ w₂]_{A_p} ≤ 2 ^ (p - 1) * ([w₁]_{A_p} + [w₂]_{A_p})`. -/
theorem muckenhouptConst_min_le (μ : Measure X) {p : ℝ} (hp : 1 < p) {w₁ : X → ℝ≥0∞}
    (hw₁ : AEMeasurable w₁ μ) (w₂ : X → ℝ≥0∞) :
    muckenhouptConst μ p (fun x ↦ min (w₁ x) (w₂ x)) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  let B := ball x r
  have hdual_le : ⨍⁻ y in B, min (w₁ y) (w₂ y) ^ (-(1 / (p - 1))) ∂μ ≤
      ⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ + ⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ := by
    calc ⨍⁻ y in B, min (w₁ y) (w₂ y) ^ (-(1 / (p - 1))) ∂μ
      _ ≤ ⨍⁻ y in B, (w₁ y ^ (-(1 / (p - 1))) + w₂ y ^ (-(1 / (p - 1)))) ∂μ :=
          setLAverage_mono_ae _ (.of_forall fun y ↦ min_rpow_neg_le_add (w₁ y) (w₂ y) _)
      _ ≤ ⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ + ⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ :=
          setLAverage_add_le μ B (hw₁.pow_const _)
  have hpow : (⨍⁻ y in B, min (w₁ y) (w₂ y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      (2 : ℝ≥0∞) ^ (p - 1) *
        ((⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) +
          (⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) :=
    (ENNReal.rpow_le_rpow hdual_le hp1.le).trans (rpow_add_le_two_rpow_mul_add hp1)
  calc (⨍⁻ y in B, min (w₁ y) (w₂ y) ∂μ) *
          (⨍⁻ y in B, min (w₁ y) (w₂ y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
    _ ≤ (⨍⁻ y in B, min (w₁ y) (w₂ y) ∂μ) * ((2 : ℝ≥0∞) ^ (p - 1) *
          ((⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) +
            (⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1))) := mul_le_mul_right hpow _
    _ = (2 : ℝ≥0∞) ^ (p - 1) *
          ((⨍⁻ y in B, min (w₁ y) (w₂ y) ∂μ) * (⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) +
            (⨍⁻ y in B, min (w₁ y) (w₂ y) ∂μ) *
              (⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := by ring
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂) := by
        refine mul_le_mul_right (add_le_add ?_ ?_) _
        · exact (mul_le_mul_left
              (setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_left _ _)) _).trans
            (mul_rpow_setLAverage_le_muckenhouptConst μ p w₁ x hr)
        · exact (mul_le_mul_left
              (setLAverage_mono_ae _ (.of_forall fun _ ↦ min_le_right _ _)) _).trans
            (mul_rpow_setLAverage_le_muckenhouptConst μ p w₂ x hr)

/-- Pointwise minimum stability for `IsMuckenhouptWeight` (`1 < p`). -/
theorem IsMuckenhouptWeight.min {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptWeight μ p w₁) (hw₂ : IsMuckenhouptWeight μ p w₂) (hp : 1 < p) :
    IsMuckenhouptWeight μ p (fun x ↦ min (w₁ x) (w₂ x)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw₁' := isMuckenhouptWeight_iff.mp hw₁
  have hw₂' := isMuckenhouptWeight_iff.mp hw₂
  refine isMuckenhouptWeight_iff.mpr
    ⟨hw₁'.1.min hw₂'.1, ?_, (muckenhouptConst_min_le μ hp hw₁'.1 w₂).trans_lt ?_⟩
  · filter_upwards [hw₁'.2.1, hw₂'.2.1] with x ⟨h10, h1t⟩ ⟨h20, _⟩
    exact ⟨lt_min h10 h20, (min_le_left _ _).trans_lt h1t⟩
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le ENNReal.ofNat_ne_top)
      (ENNReal.add_lt_top.mpr ⟨hw₁'.2.2, hw₂'.2.2⟩)

/-- Uniform upper-truncation bound for `muckenhouptConst` (`1 < p`, `0 < c < ∞`):
`[min w c]_{A_p} ≤ 2 ^ (p - 1) * ([w]_{A_p} + 1)`, independent of `c`. -/
theorem muckenhouptConst_min_const_le (μ : Measure X) {p : ℝ} (hp : 1 < p) (w : X → ℝ≥0∞)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    muckenhouptConst μ p (fun x ↦ min (w x) c) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (muckenhouptConst μ p w + 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hconst : muckenhouptConst μ p (fun _ ↦ c) ≤ 1 := by
    refine muckenhouptConst_le_iff.mpr fun x r _ ↦ ?_
    calc (⨍⁻ _ in ball x r, c ∂μ) * (⨍⁻ _ in ball x r, c ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
      _ ≤ c * (c ^ (-(1 / (p - 1)))) ^ (p - 1) :=
          mul_le_mul (setLAverage_const_le μ _ _)
            (ENNReal.rpow_le_rpow (setLAverage_const_le μ _ _) hp1.le) zero_le zero_le
      _ = 1 := by
          rw [← ENNReal.rpow_mul, show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'],
            ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne]
  have hcomm : (fun x ↦ min (w x) c) = (fun x ↦ min c (w x)) := funext fun x ↦ min_comm _ _
  rw [hcomm, add_comm (muckenhouptConst μ p w) 1]
  exact (muckenhouptConst_min_le μ hp aemeasurable_const w).trans (by gcongr)

/-- Upper-truncation stability for `IsMuckenhouptWeight`: if `w ∈ A_p(μ)` (`1 < p`) and
`0 < c < ∞`, then `min w c ∈ A_p(μ)`. -/
theorem isMuckenhouptWeight_min_const {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptWeight μ p (fun x ↦ min (w x) c) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw' := isMuckenhouptWeight_iff.mp hw
  refine isMuckenhouptWeight_iff.mpr ⟨hw'.1.min aemeasurable_const, ?_,
    (muckenhouptConst_min_const_le μ hp w hc₀ hc_top).trans_lt ?_⟩
  · filter_upwards [hw'.2.1] with x ⟨hx0, _⟩
    exact ⟨lt_min hx0 hc₀, (min_le_right _ _).trans_lt hc_top⟩
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le ENNReal.ofNat_ne_top)
      (ENNReal.add_lt_top.mpr ⟨hw'.2.2, ENNReal.one_lt_top⟩)

/-- Subadditivity of `muckenhouptConst` (`1 < p`): `[w₁ + w₂]_{A_p} ≤ [w₁]_{A_p} + [w₂]_{A_p}`. -/
theorem muckenhouptConst_add_le (μ : Measure X) {p : ℝ} (hp : 1 < p) {w₁ : X → ℝ≥0∞}
    (hw₁ : AEMeasurable w₁ μ) (w₂ : X → ℝ≥0∞) :
    muckenhouptConst μ p (fun x ↦ w₁ x + w₂ x) ≤
      muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα : 0 ≤ 1 / (p - 1) := by positivity
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  let B := ball x r
  let D := (⨍⁻ y in B, (w₁ y + w₂ y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
  have hD₁ : D ≤ (⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    ENNReal.rpow_le_rpow
      (setLAverage_mono_ae _ (.of_forall fun y ↦ add_rpow_neg_le_left (w₁ y) (w₂ y) hα)) hp1.le
  have hD₂ : D ≤ (⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    ENNReal.rpow_le_rpow (setLAverage_mono_ae _ (.of_forall fun y ↦ by
      dsimp; rw [add_comm]; exact add_rpow_neg_le_left (w₂ y) (w₁ y) hα)) hp1.le
  calc (⨍⁻ y in B, (w₁ y + w₂ y) ∂μ) * D
    _ ≤ (⨍⁻ y in B, w₁ y ∂μ + ⨍⁻ y in B, w₂ y ∂μ) * D :=
        mul_le_mul_left (setLAverage_add_le μ B hw₁) D
    _ = (⨍⁻ y in B, w₁ y ∂μ) * D + (⨍⁻ y in B, w₂ y ∂μ) * D := add_mul _ _ _
    _ ≤ muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂ :=
        add_le_add ((mul_le_mul_right hD₁ _).trans
          (mul_rpow_setLAverage_le_muckenhouptConst μ p w₁ x hr))
          ((mul_le_mul_right hD₂ _).trans
            (mul_rpow_setLAverage_le_muckenhouptConst μ p w₂ x hr))

/-- Additive stability for `IsMuckenhouptWeight` (`1 < p`): `w₁ + w₂ ∈ A_p(μ)`. -/
theorem IsMuckenhouptWeight.add {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptWeight μ p w₁) (hw₂ : IsMuckenhouptWeight μ p w₂) (hp : 1 < p) :
    IsMuckenhouptWeight μ p (fun x ↦ w₁ x + w₂ x) := by
  have hw₁' := isMuckenhouptWeight_iff.mp hw₁
  have hw₂' := isMuckenhouptWeight_iff.mp hw₂
  refine isMuckenhouptWeight_iff.mpr ⟨hw₁'.1.add hw₂'.1, ?_,
    (muckenhouptConst_add_le μ hp hw₁'.1 w₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hw₁'.2.2, hw₂'.2.2⟩)⟩
  filter_upwards [hw₁'.2.1, hw₂'.2.1] with x ⟨h10, h1t⟩ ⟨_, h2t⟩
  exact ⟨lt_of_lt_of_le h10 le_self_add, ENNReal.add_lt_top.mpr ⟨h1t, h2t⟩⟩

/-- Pointwise-maximum bound for `muckenhouptConst` (`1 < p`):
`[max w₁ w₂]_{A_p} ≤ [w₁]_{A_p} + [w₂]_{A_p}`. -/
theorem muckenhouptConst_max_le (μ : Measure X) {p : ℝ} (hp : 1 < p) {w₁ : X → ℝ≥0∞}
    (hw₁ : AEMeasurable w₁ μ) (w₂ : X → ℝ≥0∞) :
    muckenhouptConst μ p (fun x ↦ max (w₁ x) (w₂ x)) ≤
      muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα : 0 ≤ 1 / (p - 1) := by positivity
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  let B := ball x r
  let D := (⨍⁻ y in B, max (w₁ y) (w₂ y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
  have hD₁ : D ≤ (⨍⁻ y in B, w₁ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    ENNReal.rpow_le_rpow
      (setLAverage_mono_ae _ (.of_forall fun y ↦ max_rpow_neg_le_left (w₁ y) (w₂ y) hα)) hp1.le
  have hD₂ : D ≤ (⨍⁻ y in B, w₂ y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) :=
    ENNReal.rpow_le_rpow (setLAverage_mono_ae _ (.of_forall fun y ↦ by
      dsimp; rw [max_comm]; exact max_rpow_neg_le_left (w₂ y) (w₁ y) hα)) hp1.le
  have hmax_le : ⨍⁻ y in B, max (w₁ y) (w₂ y) ∂μ ≤ ⨍⁻ y in B, w₁ y ∂μ + ⨍⁻ y in B, w₂ y ∂μ :=
    (setLAverage_mono_ae _ (.of_forall fun y ↦ max_le le_self_add le_add_self)).trans
      (setLAverage_add_le μ B hw₁)
  calc (⨍⁻ y in B, max (w₁ y) (w₂ y) ∂μ) * D
    _ ≤ (⨍⁻ y in B, w₁ y ∂μ + ⨍⁻ y in B, w₂ y ∂μ) * D := mul_le_mul_left hmax_le D
    _ = (⨍⁻ y in B, w₁ y ∂μ) * D + (⨍⁻ y in B, w₂ y ∂μ) * D := add_mul _ _ _
    _ ≤ muckenhouptConst μ p w₁ + muckenhouptConst μ p w₂ :=
        add_le_add ((mul_le_mul_right hD₁ _).trans
          (mul_rpow_setLAverage_le_muckenhouptConst μ p w₁ x hr))
          ((mul_le_mul_right hD₂ _).trans
            (mul_rpow_setLAverage_le_muckenhouptConst μ p w₂ x hr))

/-- Pointwise maximum stability for `IsMuckenhouptWeight` (`1 < p`). -/
theorem IsMuckenhouptWeight.max {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptWeight μ p w₁) (hw₂ : IsMuckenhouptWeight μ p w₂) (hp : 1 < p) :
    IsMuckenhouptWeight μ p (fun x ↦ max (w₁ x) (w₂ x)) := by
  have hw₁' := isMuckenhouptWeight_iff.mp hw₁
  have hw₂' := isMuckenhouptWeight_iff.mp hw₂
  refine isMuckenhouptWeight_iff.mpr ⟨hw₁'.1.max hw₂'.1, ?_,
    (muckenhouptConst_max_le μ hp hw₁'.1 w₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hw₁'.2.2, hw₂'.2.2⟩)⟩
  filter_upwards [hw₁'.2.1, hw₂'.2.1] with x ⟨h10, h1t⟩ ⟨_, h2t⟩
  exact ⟨lt_of_lt_of_le h10 (le_max_left _ _), max_lt h1t h2t⟩

/-- Lower-truncation stability for `IsMuckenhouptWeight` (`1 < p`, `0 < c < ∞`):
`max w c ∈ A_p(μ)`. -/
theorem isMuckenhouptWeight_max_const [OpensMeasurableSpace X] {μ : Measure X} {p : ℝ}
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptWeight μ p (fun x ↦ max (w x) c) :=
  hw.max (isMuckenhouptWeight_const μ hp hc₀ hc_top) hp

/-- Log-convexity (interpolation bound) of `muckenhouptConst` (`1 < p`, `0 < θ < 1`):
`[w₁ ^ θ * w₂ ^ (1 - θ)]_{A_p} ≤ [w₁]_{A_p} ^ θ * [w₂]_{A_p} ^ (1 - θ)`. -/
theorem muckenhouptConst_rpow_mul_rpow_le {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w₁ w₂ : X → ℝ≥0∞} (hw₁ : AEMeasurable w₁ μ) (hw₂ : AEMeasurable w₂ μ)
    (hpos₁ : ∀ᵐ x ∂μ, 0 < w₁ x ∧ w₁ x < ∞) (hpos₂ : ∀ᵐ x ∂μ, 0 < w₂ x ∧ w₂ x < ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    muckenhouptConst μ p (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) ≤
      muckenhouptConst μ p w₁ ^ θ * muckenhouptConst μ p w₂ ^ (1 - θ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let α : ℝ := -(1 / (p - 1))
  refine muckenhouptConst_le_iff.mpr fun x r hr ↦ ?_
  let B := ball x r
  have h1 := setLAverage_rpow_mul_rpow_le B hw₁ hw₂ hθ0 hθ1
  have hdual_ae : (fun y ↦ (w₁ y ^ θ * w₂ y ^ (1 - θ)) ^ α) =ᵐ[μ.restrict B]
      fun y ↦ (w₁ y ^ α) ^ θ * (w₂ y ^ α) ^ (1 - θ) := by
    filter_upwards [ae_restrict_of_ae hpos₁, ae_restrict_of_ae hpos₂] with y ⟨h10, h1t⟩ ⟨h20, h2t⟩
    have h1a : w₁ y ^ θ ≠ 0 := (ENNReal.rpow_pos h10 h1t.ne).ne'
    have h2a : w₂ y ^ (1 - θ) ≠ 0 := (ENNReal.rpow_pos h20 h2t.ne).ne'
    rw [ENNReal.mul_rpow_of_ne_zero h1a h2a, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm θ α, mul_comm (1 - θ) α]
  have h2 : ⨍⁻ y in B, (w₁ y ^ θ * w₂ y ^ (1 - θ)) ^ α ∂μ ≤
      (⨍⁻ y in B, w₁ y ^ α ∂μ) ^ θ * (⨍⁻ y in B, w₂ y ^ α ∂μ) ^ (1 - θ) :=
    (laverage_congr hdual_ae).trans_le
      (setLAverage_rpow_mul_rpow_le B (hw₁.pow_const α) (hw₂.pow_const α) hθ0 hθ1)
  have h2p : (⨍⁻ y in B, (w₁ y ^ θ * w₂ y ^ (1 - θ)) ^ α ∂μ) ^ (p - 1) ≤
      ((⨍⁻ y in B, w₁ y ^ α ∂μ) ^ (p - 1)) ^ θ *
        ((⨍⁻ y in B, w₂ y ^ α ∂μ) ^ (p - 1)) ^ (1 - θ) :=
    (ENNReal.rpow_le_rpow h2 hp1.le).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm θ (p - 1), mul_comm (1 - θ) (p - 1)]
  calc (⨍⁻ y in B, w₁ y ^ θ * w₂ y ^ (1 - θ) ∂μ) *
          (⨍⁻ y in B, (w₁ y ^ θ * w₂ y ^ (1 - θ)) ^ α ∂μ) ^ (p - 1)
    _ ≤ ((⨍⁻ y in B, w₁ y ∂μ) ^ θ * (⨍⁻ y in B, w₂ y ∂μ) ^ (1 - θ)) *
          (((⨍⁻ y in B, w₁ y ^ α ∂μ) ^ (p - 1)) ^ θ *
            ((⨍⁻ y in B, w₂ y ^ α ∂μ) ^ (p - 1)) ^ (1 - θ)) :=
        mul_le_mul h1 h2p zero_le zero_le
    _ = ((⨍⁻ y in B, w₁ y ∂μ) * (⨍⁻ y in B, w₁ y ^ α ∂μ) ^ (p - 1)) ^ θ *
          ((⨍⁻ y in B, w₂ y ∂μ) * (⨍⁻ y in B, w₂ y ^ α ∂μ) ^ (p - 1)) ^ (1 - θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.mul_rpow_of_nonneg _ _ h1θ.le]; ring
    _ ≤ muckenhouptConst μ p w₁ ^ θ * muckenhouptConst μ p w₂ ^ (1 - θ) :=
        mul_le_mul (ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst μ p w₁ x hr)
            hθ0.le)
          (ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst μ p w₂ x hr) h1θ.le)
          zero_le zero_le

/-- Log-convex interpolation stability for `IsMuckenhouptWeight` (`1 < p`, `0 ≤ θ ≤ 1`):
`w₁ ^ θ * w₂ ^ (1 - θ) ∈ A_p(μ)`. -/
theorem IsMuckenhouptWeight.rpow_mul_rpow {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptWeight μ p w₁) (hw₂ : IsMuckenhouptWeight μ p w₂) (hp : 1 < p)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptWeight μ p (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · simpa using hw₂
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simpa using hw₁
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1'
  have hw₁' := isMuckenhouptWeight_iff.mp hw₁
  have hw₂' := isMuckenhouptWeight_iff.mp hw₂
  refine isMuckenhouptWeight_iff.mpr ⟨(hw₁'.1.pow_const θ).mul (hw₂'.1.pow_const (1 - θ)), ?_,
    (muckenhouptConst_rpow_mul_rpow_le hp hw₁'.1 hw₂'.1 hw₁'.2.1 hw₂'.2.1 hθ0' hθ1').trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hθ0 hw₁'.2.2.ne)
        (ENNReal.rpow_lt_top_of_nonneg h1θ.le hw₂'.2.2.ne))⟩
  filter_upwards [hw₁'.2.1, hw₂'.2.1] with x ⟨h10, h1t⟩ ⟨h20, h2t⟩
  exact ⟨ENNReal.mul_pos (ENNReal.rpow_pos h10 h1t.ne).ne' (ENNReal.rpow_pos h20 h2t.ne).ne',
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hθ0 h1t.ne)
      (ENNReal.rpow_lt_top_of_nonneg h1θ.le h2t.ne)⟩

/-- Power-compression bound for `muckenhouptConst` (`1 < p`, `0 < θ < 1`):
`[w ^ θ]_{A_p} ≤ [w]_{A_p} ^ θ`. -/
theorem muckenhouptConst_rpow_le {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hpos : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    muckenhouptConst μ p (fun x ↦ w x ^ θ) ≤ muckenhouptConst μ p w ^ θ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1 : muckenhouptConst μ p (fun _ : X ↦ (1 : ℝ≥0∞)) ≤ 1 :=
    muckenhouptConst_le_iff.mpr fun x r _ ↦ by
      calc (⨍⁻ _ in ball x r, (1 : ℝ≥0∞) ∂μ) *
              (⨍⁻ _ in ball x r, (1 : ℝ≥0∞) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)
        _ ≤ 1 * (1 : ℝ≥0∞) ^ (p - 1) := by
            rw [ENNReal.one_rpow]
            exact mul_le_mul (setLAverage_const_le μ _ 1)
              (ENNReal.rpow_le_rpow (setLAverage_const_le μ _ 1) hp1.le) zero_le zero_le
        _ = 1 := by simp
  have h := muckenhouptConst_rpow_mul_rpow_le hp hw (aemeasurable_const (b := (1 : ℝ≥0∞)))
    hpos (.of_forall fun _ ↦ ⟨one_pos, ENNReal.one_lt_top⟩) hθ0 hθ1
  simpa only [ENNReal.one_rpow, mul_one] using
    h.trans (by simpa only [ENNReal.one_rpow, mul_one] using
      mul_le_mul_right (ENNReal.rpow_le_rpow h1 h1θ.le) (muckenhouptConst μ p w ^ θ))

/-- Power-compression stability for `IsMuckenhouptWeight` (`1 < p`, `0 ≤ θ ≤ 1`):
`w ^ θ ∈ A_p(μ)`. -/
theorem IsMuckenhouptWeight.rpow [OpensMeasurableSpace X] {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptWeight μ p (fun x ↦ w x ^ θ) := by
  simpa only [ENNReal.one_rpow, mul_one] using
    hw.rpow_mul_rpow (isMuckenhouptWeight_const μ hp one_pos ENNReal.one_lt_top) hp hθ0 hθ1

/-- Upper-truncation stability for `IsMuckenhouptInfty`: for `0 < c < ∞`, `min w c ∈ A_∞(μ)`. -/
theorem isMuckenhouptInfty_min_const {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptInfty μ (fun x ↦ min (w x) c) := by
  obtain ⟨p, hp, h⟩ := hw
  exact ⟨p, hp, isMuckenhouptWeight_min_const h hp hc₀ hc_top⟩

/-- Lower-truncation stability for `IsMuckenhouptInfty`: for `0 < c < ∞`, `max w c ∈ A_∞(μ)`. -/
theorem isMuckenhouptInfty_max_const [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsMuckenhouptInfty μ (fun x ↦ max (w x) c) := by
  obtain ⟨p, hp, h⟩ := hw
  exact ⟨p, hp, isMuckenhouptWeight_max_const h hp hc₀ hc_top⟩

/-- Pointwise minimum stability for `IsMuckenhouptInfty`. -/
theorem IsMuckenhouptInfty.min {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptInfty μ w₁) (hw₂ : IsMuckenhouptInfty μ w₂) :
    IsMuckenhouptInfty μ (fun x ↦ min (w₁ x) (w₂ x)) := by
  obtain ⟨p₁, hp₁, h₁⟩ := hw₁
  obtain ⟨p₂, hp₂, h₂⟩ := hw₂
  have hp : 1 < max p₁ p₂ := lt_max_of_lt_left hp₁
  exact ⟨max p₁ p₂, hp, (h₁.mono_exponent hp₁ (le_max_left _ _)).min
    (h₂.mono_exponent hp₂ (le_max_right _ _)) hp⟩

/-- Pointwise maximum stability for `IsMuckenhouptInfty`. -/
theorem IsMuckenhouptInfty.max {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptInfty μ w₁) (hw₂ : IsMuckenhouptInfty μ w₂) :
    IsMuckenhouptInfty μ (fun x ↦ Max.max (w₁ x) (w₂ x)) := by
  obtain ⟨p₁, hp₁, h₁⟩ := hw₁
  obtain ⟨p₂, hp₂, h₂⟩ := hw₂
  have hp : 1 < Max.max p₁ p₂ := lt_max_of_lt_left hp₁
  exact ⟨Max.max p₁ p₂, hp, (h₁.mono_exponent hp₁ (le_max_left _ _)).max
    (h₂.mono_exponent hp₂ (le_max_right _ _)) hp⟩

/-- Additive stability for `IsMuckenhouptInfty`. -/
theorem IsMuckenhouptInfty.add {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptInfty μ w₁) (hw₂ : IsMuckenhouptInfty μ w₂) :
    IsMuckenhouptInfty μ (fun x ↦ w₁ x + w₂ x) := by
  obtain ⟨p₁, hp₁, h₁⟩ := hw₁
  obtain ⟨p₂, hp₂, h₂⟩ := hw₂
  have hp : 1 < Max.max p₁ p₂ := lt_max_of_lt_left hp₁
  exact ⟨Max.max p₁ p₂, hp, (h₁.mono_exponent hp₁ (le_max_left _ _)).add
    (h₂.mono_exponent hp₂ (le_max_right _ _)) hp⟩

/-- Log-convex interpolation stability for `IsMuckenhouptInfty` (`0 ≤ θ ≤ 1`). -/
theorem IsMuckenhouptInfty.rpow_mul_rpow {μ : Measure X} {w₁ w₂ : X → ℝ≥0∞}
    (hw₁ : IsMuckenhouptInfty μ w₁) (hw₂ : IsMuckenhouptInfty μ w₂)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptInfty μ (fun x ↦ w₁ x ^ θ * w₂ x ^ (1 - θ)) := by
  obtain ⟨p₁, hp₁, h₁⟩ := hw₁
  obtain ⟨p₂, hp₂, h₂⟩ := hw₂
  have hp : 1 < Max.max p₁ p₂ := lt_max_of_lt_left hp₁
  exact ⟨Max.max p₁ p₂, hp, (h₁.mono_exponent hp₁ (le_max_left _ _)).rpow_mul_rpow
    (h₂.mono_exponent hp₂ (le_max_right _ _)) hp hθ0 hθ1⟩

/-- Power-compression stability for `IsMuckenhouptInfty` (`0 ≤ θ ≤ 1`). -/
theorem IsMuckenhouptInfty.rpow [OpensMeasurableSpace X] {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMuckenhouptInfty μ (fun x ↦ w x ^ θ) := by
  obtain ⟨p, hp, h⟩ := hw
  exact ⟨p, hp, h.rpow hp hθ0 hθ1⟩

/-! ### 3. Openness and Power-Raise Self-Improvement from Reverse Hölder Inequalities -/

/-- Openness of $A_p(\mu)$ from a reverse Hölder inequality for the dual weight
`σ x = w x ^ (-(1 / (p - 1)))`: if `w ∈ A_p(μ)` (`1 < p`) and `σ ∈ RH_s(μ)` (`1 < s`), then
`w ∈ A_q(μ)` for `q = 1 + (p - 1) / s ∈ (1, p)`. -/
theorem IsReverseHolder.exists_lt_isMuckenhouptWeight {μ : Measure X} {p s : ℝ} (hp : 1 < p)
    (hs : 1 < s) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (hRH : IsReverseHolder μ s (fun x ↦ w x ^ (-(1 / (p - 1))))) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ IsMuckenhouptWeight μ q w := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hw' := isMuckenhouptWeight_iff.mp hw
  obtain ⟨_, _, C, hC⟩ := hRH
  let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
  let q : ℝ := 1 + (p - 1) / s
  have hq_gt : 1 < q := by dsimp [q]; linarith [div_pos hp1 hs_pos]
  have hq_lt : q < p := by
    dsimp [q]; linarith [(div_lt_iff₀ hs_pos).mpr (lt_mul_of_one_lt_right hp1 hs)]
  refine ⟨q, hq_gt, hq_lt, isMuckenhouptWeight_iff.mpr ⟨hw'.1, hw'.2.1, ?_⟩⟩
  refine (muckenhouptConst_le_iff
      (K := (C : ℝ≥0∞) ^ (p - 1) * muckenhouptConst μ p w).mpr fun x r hr ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le ENNReal.coe_ne_top) hw'.2.2)
  have hexp : ∀ y, w y ^ (-(1 / (q - 1))) = σ y ^ s := fun y ↦ by
    dsimp [σ, q]; rw [← ENNReal.rpow_mul]; congr 1
    rw [add_sub_cancel_left]; field_simp [hp1.ne', hs_pos.ne']
  simp_rw [hexp]
  have hpow : (⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (q - 1) ≤
      (C : ℝ≥0∞) ^ (p - 1) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) := by
    calc (⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (q - 1)
      _ = ((⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (1 / s)) ^ (p - 1) := by
          rw [← ENNReal.rpow_mul]; congr 1; dsimp [q]; rw [add_sub_cancel_left]
          field_simp [hs_pos.ne']
      _ ≤ ((C : ℝ≥0∞) * ⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) :=
          ENNReal.rpow_le_rpow (hC x hr) hp1.le
      _ = (C : ℝ≥0∞) ^ (p - 1) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le
  calc (⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (q - 1)
    _ ≤ (⨍⁻ y in ball x r, w y ∂μ) *
          ((C : ℝ≥0∞) ^ (p - 1) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1)) :=
        mul_le_mul_right hpow _
    _ = (C : ℝ≥0∞) ^ (p - 1) *
          ((⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1)) := by ring
    _ ≤ (C : ℝ≥0∞) ^ (p - 1) * muckenhouptConst μ p w :=
        mul_le_mul_right (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr) _

/-- Power-raise self-improvement of $A_p(\mu)$ from reverse Hölder inequalities for both `w` and
its dual weight `σ x = w x ^ (-(1 / (p - 1)))`: if `w ∈ A_p(μ)` (`1 < p`), `w ∈ RH_{s₁}(μ)`
(`1 < s₁`), and `σ ∈ RH_{s₂}(μ)` (`1 < s₂`), then `w ^ (1 + ε) ∈ A_p(μ)` for
`ε = min s₁ s₂ - 1 > 0`. -/
theorem IsReverseHolder.exists_rpow_isMuckenhouptWeight {μ : Measure X} {p s₁ s₂ : ℝ} (hp : 1 < p)
    (hs₁ : 1 < s₁) (hs₂ : 1 < s₂) {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (hRH₁ : IsReverseHolder μ s₁ w)
    (hRH₂ : IsReverseHolder μ s₂ (fun x ↦ w x ^ (-(1 / (p - 1))))) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptWeight μ p (fun x ↦ w x ^ (1 + ε)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hw' := isMuckenhouptWeight_iff.mp hw
  obtain ⟨_, _, C₁, hC₁⟩ := hRH₁
  obtain ⟨_, _, C₂, hC₂⟩ := hRH₂
  let σ : X → ℝ≥0∞ := fun y ↦ w y ^ (-(1 / (p - 1)))
  let s : ℝ := Min.min s₁ s₂
  have hs : 1 < s := lt_min hs₁ hs₂
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hRH₁' : IsReverseHolderWith μ s C₁ w := hC₁.anti_exponent hs_pos (min_le_left _ _)
  have hRH₂' : IsReverseHolderWith μ s C₂ σ := hC₂.anti_exponent hs_pos (min_le_right _ _)
  refine ⟨s - 1, sub_pos.mpr hs, ?_⟩
  rw [add_sub_cancel]
  refine isMuckenhouptWeight_iff.mpr ⟨hw'.1.pow_const s, ?_, ?_⟩
  · filter_upwards [hw'.2.1] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.rpow_pos hx0 hxt.ne, ENNReal.rpow_lt_top_of_nonneg hs_pos.le hxt.ne⟩
  · refine (muckenhouptConst_le_iff
        (K := ((C₁ : ℝ≥0∞) ^ s * (C₂ : ℝ≥0∞) ^ (s * (p - 1))) * muckenhouptConst μ p w ^ s).mpr
        fun x r hr ↦ ?_).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs_pos.le ENNReal.coe_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg (mul_nonneg hs_pos.le hp1.le) ENNReal.coe_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg hs_pos.le hw'.2.2.ne))
    have hpow_eq : ∀ y, (w y ^ s) ^ (-(1 / (p - 1))) = σ y ^ s := fun y ↦ by
      dsimp [σ]; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
    simp_rw [hpow_eq]
    have h1 : ⨍⁻ y in ball x r, w y ^ s ∂μ ≤
        (C₁ : ℝ≥0∞) ^ s * (⨍⁻ y in ball x r, w y ∂μ) ^ s := by
      calc ⨍⁻ y in ball x r, w y ^ s ∂μ
        _ = ((⨍⁻ y in ball x r, w y ^ s ∂μ) ^ (1 / s)) ^ s := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
        _ ≤ ((C₁ : ℝ≥0∞) * ⨍⁻ y in ball x r, w y ∂μ) ^ s :=
            ENNReal.rpow_le_rpow (hRH₁' x hr) hs_pos.le
        _ = (C₁ : ℝ≥0∞) ^ s * (⨍⁻ y in ball x r, w y ∂μ) ^ s :=
            ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
    have h2 : (⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (p - 1) ≤
        (C₂ : ℝ≥0∞) ^ (s * (p - 1)) * ((⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1)) ^ s := by
      have h2' : ⨍⁻ y in ball x r, σ y ^ s ∂μ ≤
          (C₂ : ℝ≥0∞) ^ s * (⨍⁻ y in ball x r, σ y ∂μ) ^ s := by
        calc ⨍⁻ y in ball x r, σ y ^ s ∂μ
          _ = ((⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (1 / s)) ^ s := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
          _ ≤ ((C₂ : ℝ≥0∞) * ⨍⁻ y in ball x r, σ y ∂μ) ^ s :=
              ENNReal.rpow_le_rpow (hRH₂' x hr) hs_pos.le
          _ = (C₂ : ℝ≥0∞) ^ s * (⨍⁻ y in ball x r, σ y ∂μ) ^ s :=
              ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le
      exact (ENNReal.rpow_le_rpow h2' hp1.le).trans_eq <| by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm s (p - 1)]
    calc (⨍⁻ y in ball x r, w y ^ s ∂μ) * (⨍⁻ y in ball x r, σ y ^ s ∂μ) ^ (p - 1)
      _ ≤ ((C₁ : ℝ≥0∞) ^ s * (⨍⁻ y in ball x r, w y ∂μ) ^ s) *
            ((C₂ : ℝ≥0∞) ^ (s * (p - 1)) * ((⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1)) ^ s) :=
          mul_le_mul h1 h2 zero_le zero_le
      _ = ((C₁ : ℝ≥0∞) ^ s * (C₂ : ℝ≥0∞) ^ (s * (p - 1))) *
            ((⨍⁻ y in ball x r, w y ∂μ) * (⨍⁻ y in ball x r, σ y ∂μ) ^ (p - 1)) ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le]; ring
      _ ≤ ((C₁ : ℝ≥0∞) ^ s * (C₂ : ℝ≥0∞) ^ (s * (p - 1))) * muckenhouptConst μ p w ^ s :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr) hs_pos.le) _

/-- Power-raise self-improvement of $A_1(\mu)$ from a reverse Hölder inequality: if `w ∈ A_1(μ)`
and `w ∈ RH_s(μ)` (`1 < s`), then `w ^ (1 + ε) ∈ A_1(μ)` for `ε = s - 1 > 0`. -/
theorem IsReverseHolder.exists_rpow_isMuckenhouptOne {μ : Measure X} {s : ℝ} (hs : 1 < s)
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptOne μ w) (hRH : IsReverseHolder μ s w) :
    ∃ ε : ℝ, 0 < ε ∧ IsMuckenhouptOne μ (fun x ↦ w x ^ (1 + ε)) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  obtain ⟨_, _, C₁, hC₁⟩ := hRH
  rcases isMuckenhouptOne_iff.mp hw with ⟨hm, hpos, C₀, hC₀⟩
  refine ⟨s - 1, sub_pos.mpr hs, ?_⟩
  rw [add_sub_cancel]
  refine isMuckenhouptOne_iff.mpr
    ⟨hm.pow_const s, ?_, (C₁ * C₀) ^ s, isMuckenhouptOneWith_iff.mpr ?_⟩
  · filter_upwards [hpos] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.rpow_pos hx0 hxt.ne, ENNReal.rpow_lt_top_of_nonneg hs_pos.le hxt.ne⟩
  · filter_upwards [isMuckenhouptOneWith_iff.mp hC₀] with x hx
    refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    have hr : 0 < r := pos_of_mem_ball hxc
    simp only [eNorm_eq_self]
    calc ⨍⁻ y in ball c r, w y ^ s ∂μ
      _ = ((⨍⁻ y in ball c r, w y ^ s ∂μ) ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
      _ ≤ ((C₁ : ℝ≥0∞) * ⨍⁻ y in ball c r, w y ∂μ) ^ s := ENNReal.rpow_le_rpow (hC₁ c hr) hs_pos.le
      _ ≤ ((C₁ : ℝ≥0∞) * TauCeti.uncenteredMaximalFunction μ w x) ^ s :=
          ENNReal.rpow_le_rpow (mul_le_mul_right (by simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_uncenteredMaximalFunction μ w hxc) _) hs_pos.le
      _ ≤ ((C₁ : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * w x)) ^ s :=
          ENNReal.rpow_le_rpow (mul_le_mul_right hx _) hs_pos.le
      _ = (((C₁ * C₀) ^ s : ℝ≥0) : ℝ≥0∞) * w x ^ s := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hs_pos.le,
            ENNReal.coe_rpow_of_nonneg _ hs_pos.le, ENNReal.coe_mul]

end Stability

end MeasureTheory

end
