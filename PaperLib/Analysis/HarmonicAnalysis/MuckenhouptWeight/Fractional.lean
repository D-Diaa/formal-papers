module

public import PaperLib.Analysis.Harmonic.Muckenhoupt.PowerWeights
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import TauCeti.MeasureTheory.Integral.Average

/-!
# Muckenhoupt–Wheeden Fractional Weight Classes $A_{(p,q)}$ and $A_{(1,q)}$

This module develops the theory of Muckenhoupt–Wheeden fractional weight classes
$A_{(p, q)}(\mu)$ (`1 < p < ∞`, `0 < q < ∞`) and $A_{(1, q)}(\mu)$ (`0 < q < ∞`) on general
pseudometric measure spaces, under standard Lean axioms.

We establish:

1. Core definitions and basic API for `fractionalMuckenhouptConst`,
   `IsFractionalMuckenhouptWeight`, `fractionalMuckenhouptOneConst`,
   `IsFractionalMuckenhouptOneWith`, and `IsFractionalMuckenhouptOne`, including definitional
   unfolding, almost-everywhere congruence, positive scalar invariance, and unit lower bounds;
2. Exact characteristic identities and membership equivalences bridging $A_{(p, q)}(\mu)$ to the
   classical classes $A_{1 + q / p'}(\mu)$ on `w ^ q` and $A_{1 + p' / q}(\mu)$ on `w ^ (-p')`
   (where `p' = p / (p - 1)`), together with $A_\infty$ inclusions, exponent monotonicity, the
   $q = p$ self-duality specialization, and the endpoint equivalence $w \in A_{(1, q)}(\mu) \iff
   w^q \in A_1(\mu)$ and inclusion $A_{(1, q)}(\mu) \subseteq A_{(p, q)}(\mu)$;
3. Ball-wise weighted integral estimates for $A_{(p, q)}$ and $A_{(1, q)}$ weights needed in the
   weighted theory of fractional maximal operators and Riesz potentials;
4. Sharp thresholds and nontrivial non-constant positive and negative power-weight witnesses on
   $(\mathbb{R}, \mathrm{d}x)$.

## Main declarations

* `MeasureTheory.fractionalMuckenhouptConst`, `MeasureTheory.IsFractionalMuckenhouptWeight`:
  Muckenhoupt–Wheeden $A_{(p, q)}(\mu)$ characteristic and weight predicate.
* `MeasureTheory.fractionalMuckenhouptConst_rpow_eq_muckenhouptConst`,
  `MeasureTheory.fractionalMuckenhouptConst_rpow_conj_eq_muckenhouptConst`,
  `MeasureTheory.isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow`,
  `MeasureTheory.isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_dual_rpow`,
  `MeasureTheory.isFractionalMuckenhouptWeight_self_iff`: exact bridges to classical
  Muckenhoupt classes.
* `MeasureTheory.setLIntegral_ball_rpow_neg_conj_le`,
  `MeasureTheory.IsFractionalMuckenhouptWeight.setLIntegral_ball_le`: ball-wise $L^{-p'}$ and
  weighted $L^p$ control for $A_{(p, q)}(\mu)$ weights.
* `MeasureTheory.fractionalMuckenhouptOneConst`, `MeasureTheory.IsFractionalMuckenhouptOneWith`,
  `MeasureTheory.IsFractionalMuckenhouptOne`,
  `MeasureTheory.isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow`,
  `MeasureTheory.IsFractionalMuckenhouptOneWith.setLAverage_rpow_le_ae`,
  `MeasureTheory.IsFractionalMuckenhouptOne.setLIntegral_ball_le`: endpoint $A_{(1, q)}(\mu)$
  theory and $L^1(w)$ ball control.
* `MeasureTheory.isFractionalMuckenhouptWeight_realPowerWeight_iff`,
  `MeasureTheory.isFractionalMuckenhouptOne_realPowerWeight_iff`,
  `MeasureTheory.exists_isFractionalMuckenhouptWeight_real`,
  `MeasureTheory.exists_not_isFractionalMuckenhouptWeight_real`,
  `MeasureTheory.exists_isFractionalMuckenhouptOne_real`,
  `MeasureTheory.exists_not_isFractionalMuckenhouptOne_real`: sharp power-weight thresholds and
  nontrivial witnesses on `ℝ`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma rpow_pos_lt_top_iff {a : ℝ≥0∞} {q : ℝ} (hq : 0 < q) :
    (0 < a ^ q ∧ a ^ q < ∞) ↔ (0 < a ∧ a < ∞) := by
  simp only [pos_iff_ne_zero, ne_eq, ENNReal.rpow_eq_zero_iff_of_pos hq,
    ENNReal.rpow_lt_top_iff_of_pos hq]

private lemma rpow_neg_pos_lt_top_iff {a : ℝ≥0∞} {s : ℝ} (hs : 0 < s) :
    (0 < a ^ (-s) ∧ a ^ (-s) < ∞) ↔ (0 < a ∧ a < ∞) := by
  refine ⟨fun ⟨h0, ht⟩ ↦ ?_, fun ⟨h0, ht⟩ ↦ ?_⟩
  · rw [ENNReal.rpow_neg] at h0 ht
    rw [ENNReal.inv_pos] at h0
    rw [ENNReal.inv_lt_top] at ht
    exact ⟨pos_iff_ne_zero.mpr fun h ↦ by simp [h, hs] at ht,
      lt_top_iff_ne_top.mpr fun h ↦ by simp [h, hs] at h0⟩
  · rw [ENNReal.rpow_neg]
    exact ⟨ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg hs.le ht.ne),
      ENNReal.inv_lt_top.mpr (ENNReal.rpow_pos h0 ht.ne)⟩

private lemma aemeasurable_rpow_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} {q : ℝ} (hq : q ≠ 0) :
    AEMeasurable (fun x ↦ w x ^ q) μ ↔ AEMeasurable w μ :=
  ⟨fun hwq ↦ by
    have heq : (fun x ↦ (w x ^ q) ^ (1 / q)) = w := funext fun x ↦ by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq, ENNReal.rpow_one]
    exact heq ▸ hwq.pow_const (1 / q), fun hw ↦ hw.pow_const q⟩

end Helpers

/-! ### 1. Muckenhoupt–Wheeden $A_{(p, q)}$ Characteristic and Weights -/

section FractionalApqDefinitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Muckenhoupt–Wheeden $A_{(p, q)}(\mu)$ characteristic `[w]_{A_{(p, q)}(\mu)}` of a
weight `w : X → ℝ≥0∞`, defined as the supremum over open balls `ball x r` (`0 < r`) of
`(⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) * (⨍⁻ y in ball x r, w y ^ (-p') ∂μ) ^ (1 / p')`,
where `p' = p / (p - 1)`. -/
noncomputable def fractionalMuckenhouptConst (μ : Measure X) (p q : ℝ)
    (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    (⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) *
      (⨍⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p)

/-- Definitional unfolding of `MeasureTheory.fractionalMuckenhouptConst`. -/
theorem fractionalMuckenhouptConst_def (μ : Measure X) (p q : ℝ) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p q w =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        (⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) *
          (⨍⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) := by rfl

/-- Every open ball `ball x r` (`0 < r`) has $A_{(p, q)}$ average product at most
`fractionalMuckenhouptConst μ p q w`. -/
theorem mul_rpow_setLAverage_le_fractionalMuckenhouptConst (μ : Measure X) (p q : ℝ)
    (w : X → ℝ≥0∞) (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) *
        (⨍⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) ≤
      fractionalMuckenhouptConst μ p q w :=
  le_iSup₂_of_le x r (le_iSup
    (fun _ : 0 < r ↦
      (⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) *
        (⨍⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p)) hr)

/-- Universal ball-product bound characterization of
`MeasureTheory.fractionalMuckenhouptConst`. -/
theorem fractionalMuckenhouptConst_le_iff {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    {K : ℝ≥0∞} :
    fractionalMuckenhouptConst μ p q w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in ball x r, w y ^ q ∂μ) ^ (1 / q) *
        (⨍⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) ≤ K :=
  ⟨fun h x _ hr ↦ (mul_rpow_setLAverage_le_fractionalMuckenhouptConst μ p q w x hr).trans h,
    fun h ↦ iSup₂_le fun x _ ↦ iSup_le fun hr ↦ h x hr⟩

/-- Almost-everywhere congruence of `fractionalMuckenhouptConst`. -/
theorem fractionalMuckenhouptConst_congr_ae {μ : Measure X} {p q : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ] w₂) :
    fractionalMuckenhouptConst μ p q w₁ = fractionalMuckenhouptConst μ p q w₂ := by
  rw [fractionalMuckenhouptConst_def, fractionalMuckenhouptConst_def]
  refine iSup_congr fun x ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hr : w₁ =ᵐ[μ.restrict (ball x r)] w₂ := ae_restrict_of_ae h
  have hrq : (fun y ↦ w₁ y ^ q) =ᵐ[μ.restrict (ball x r)] (fun y ↦ w₂ y ^ q) :=
    hr.mono fun y hy ↦ by dsimp; rw [hy]
  have hrp : (fun y ↦ w₁ y ^ (-(p / (p - 1)))) =ᵐ[μ.restrict (ball x r)]
      (fun y ↦ w₂ y ^ (-(p / (p - 1)))) := hr.mono fun y hy ↦ by dsimp; rw [hy]
  rw [laverage_congr hrq, laverage_congr hrp]

/-- A weight `w : X → ℝ≥0∞` belongs to the Muckenhoupt–Wheeden class $A_{(p, q)}(\mu)$ if `w` is
`μ`-almost everywhere measurable, `0 < w x < ∞` `μ`-almost everywhere, and
`fractionalMuckenhouptConst μ p q w < ∞`. -/
def IsFractionalMuckenhouptWeight (μ : Measure X) (p q : ℝ) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
    fractionalMuckenhouptConst μ p q w < ∞

/-- Definitional unfolding of `MeasureTheory.IsFractionalMuckenhouptWeight`. -/
theorem isFractionalMuckenhouptWeight_def (μ : Measure X) (p q : ℝ) (w : X → ℝ≥0∞) :
    IsFractionalMuckenhouptWeight μ p q w =
      (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        fractionalMuckenhouptConst μ p q w < ∞) := by rfl

@[simp, grind =]
theorem isFractionalMuckenhouptWeight_iff {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptWeight μ p q w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        fractionalMuckenhouptConst μ p q w < ∞ := by rfl

/-- Every `IsFractionalMuckenhouptWeight` weight is `μ`-almost everywhere measurable. -/
theorem IsFractionalMuckenhouptWeight.aemeasurable {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p q w) : AEMeasurable w μ :=
  (isFractionalMuckenhouptWeight_iff.mp hw).1

/-- Every `IsFractionalMuckenhouptWeight` weight satisfies `0 < w x < ∞` `μ`-almost everywhere. -/
theorem IsFractionalMuckenhouptWeight.ae_pos_lt_top {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p q w) : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ :=
  (isFractionalMuckenhouptWeight_iff.mp hw).2.1

/-- Almost-everywhere congruence of `IsFractionalMuckenhouptWeight`. -/
theorem IsFractionalMuckenhouptWeight.congr_ae {μ : Measure X} {p q : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p q w₁) (heq : w₁ =ᵐ[μ] w₂) :
    IsFractionalMuckenhouptWeight μ p q w₂ := by
  have hw' := isFractionalMuckenhouptWeight_iff.mp hw
  refine isFractionalMuckenhouptWeight_iff.mpr ⟨hw'.1.congr heq, ?_, ?_⟩
  · filter_upwards [hw'.2.1, heq] with x hx hxw; rwa [← hxw]
  · exact fractionalMuckenhouptConst_congr_ae heq ▸ hw'.2.2

end FractionalApqDefinitions

/-! ### 2. Exact Bridges Between $A_{(p, q)}$ and Classical $A_r$ Classes -/

section BridgesApq

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Raising `[w]_{A_{(p, q)}(\mu)}` (`1 < p`, `0 < q`) to the `q`-th power yields the classical
Muckenhoupt characteristic `[w^q]_{A_{1 + q (p - 1) / p}(\mu)}`. -/
theorem fractionalMuckenhouptConst_rpow_eq_muckenhouptConst (μ : Measure X) {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p q w ^ q =
      muckenhouptConst μ (1 + q * (p - 1) / p) (fun x ↦ w x ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [fractionalMuckenhouptConst_def, muckenhouptConst_def, ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hq]
  refine iSup_congr fun _ ↦ ?_
  have hexp1 : 1 / q * q = 1 := by field_simp [hq.ne']
  have hexp2 : (p - 1) / p * q = 1 + q * (p - 1) / p - 1 := by ring
  have hexp3 : q * (-(1 / (1 + q * (p - 1) / p - 1))) = -(p / (p - 1)) := by
    field_simp [hq.ne', hp0.ne', hp1.ne']; ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    hexp1, ENNReal.rpow_one, hexp2]
  congr 2
  refine laverage_congr (.of_forall fun y ↦ ?_)
  dsimp; rw [← ENNReal.rpow_mul, hexp3]

/-- Raising `[w]_{A_{(p, q)}(\mu)}` (`1 < p`, `0 < q`) to the conjugate exponent
`p' = p / (p - 1)` yields `[w^{-p'}]_{A_{1 + p' / q}(\mu)}`. -/
theorem fractionalMuckenhouptConst_rpow_conj_eq_muckenhouptConst (μ : Measure X) {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p q w ^ (p / (p - 1)) =
      muckenhouptConst μ (1 + (p / (p - 1)) / q) (fun x ↦ w x ^ (-(p / (p - 1)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp' : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [fractionalMuckenhouptConst_def, muckenhouptConst_def, ENNReal.iSup_rpow_of_pos hp']
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hp']
  refine iSup_congr fun r ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hp']
  refine iSup_congr fun _ ↦ ?_
  have hexp1 : 1 / q * (p / (p - 1)) = 1 + (p / (p - 1)) / q - 1 := by ring
  have hexp2 : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1.ne']
  have hexp3 : -(p / (p - 1)) * (-(1 / (1 + (p / (p - 1)) / q - 1))) = q := by
    field_simp [hq.ne', hp0.ne', hp1.ne']; ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    hexp1, hexp2, ENNReal.rpow_one, mul_comm]
  congr 2
  refine laverage_congr (.of_forall fun y ↦ ?_)
  dsimp; rw [← ENNReal.rpow_mul, hexp3]

/-- Weight equivalence $w \in A_{(p, q)}(\mu) \iff w^q \in A_{1 + q (p - 1) / p}(\mu)$ for
`1 < p` and `0 < q`. -/
theorem isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow {μ : Measure X} {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptWeight μ p q w ↔
      IsMuckenhouptWeight μ (1 + q * (p - 1) / p) (fun x ↦ w x ^ q) := by
  rw [isFractionalMuckenhouptWeight_iff, isMuckenhouptWeight_iff,
    ← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hq w,
    ENNReal.rpow_lt_top_iff_of_pos hq, aemeasurable_rpow_iff hq.ne']
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun h ↦ h.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx,
    fun h ↦ h.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mp hx⟩

/-- Dual weight equivalence
$w \in A_{(p, q)}(\mu) \iff w^{-p / (p - 1)} \in A_{1 + (p / (p - 1)) / q}(\mu)$ for `1 < p`
and `0 < q`. -/
theorem isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_dual_rpow {μ : Measure X} {p q : ℝ}
    (hp : 1 < p) (hq : 0 < q) {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptWeight μ p q w ↔
      IsMuckenhouptWeight μ (1 + (p / (p - 1)) / q) (fun x ↦ w x ^ (-(p / (p - 1)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp' : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [isFractionalMuckenhouptWeight_iff, isMuckenhouptWeight_iff,
    ← fractionalMuckenhouptConst_rpow_conj_eq_muckenhouptConst μ hp hq w,
    ENNReal.rpow_lt_top_iff_of_pos hp', aemeasurable_rpow_iff (neg_ne_zero.mpr hp'.ne')]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun h ↦ h.mono fun _ hx ↦ (rpow_neg_pos_lt_top_iff hp').mpr hx,
    fun h ↦ h.mono fun _ hx ↦ (rpow_neg_pos_lt_top_iff hp').mp hx⟩

/-- If `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), then `w ^ q ∈ A_{1 + q (p - 1) / p}(μ)`. -/
theorem IsFractionalMuckenhouptWeight.isMuckenhouptWeight_rpow_q {μ : Measure X} {p q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q) :
    IsMuckenhouptWeight μ (1 + q * (p - 1) / p) (fun x ↦ w x ^ q) :=
  (isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow hp hq).mp hw

/-- If `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), then
`w ^ (-(p / (p - 1))) ∈ A_{1 + (p / (p - 1)) / q}(μ)`. -/
theorem IsFractionalMuckenhouptWeight.isMuckenhouptWeight_rpow_neg_conj {μ : Measure X}
    {p q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p)
    (hq : 0 < q) :
    IsMuckenhouptWeight μ (1 + (p / (p - 1)) / q) (fun x ↦ w x ^ (-(p / (p - 1)))) :=
  (isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_dual_rpow hp hq).mp hw

/-- If `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), then `w ^ q ∈ A_∞(μ)`. -/
theorem IsFractionalMuckenhouptWeight.isMuckenhouptInfty_rpow_q {μ : Measure X} {p q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q) :
    IsMuckenhouptInfty μ (fun x ↦ w x ^ q) :=
  have hr : 1 < 1 + q * (p - 1) / p := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    linarith [div_pos (mul_pos hq hp1) hp0]
  (hw.isMuckenhouptWeight_rpow_q hp hq).isMuckenhouptInfty hr

/-- If `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), then `w ^ (-(p / (p - 1))) ∈ A_∞(μ)`. -/
theorem IsFractionalMuckenhouptWeight.isMuckenhouptInfty_rpow_neg_conj {μ : Measure X}
    {p q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p)
    (hq : 0 < q) :
    IsMuckenhouptInfty μ (fun x ↦ w x ^ (-(p / (p - 1)))) :=
  have hs : 1 < 1 + (p / (p - 1)) / q := by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    linarith [div_pos (div_pos hp0 hp1) hq]
  (hw.isMuckenhouptWeight_rpow_neg_conj hp hq).isMuckenhouptInfty hs

/-- Diagonal specialization (`q = p`) of `fractionalMuckenhouptConst`:
`[w]_{A_{(p, p)}(\mu)}^p = [w^p]_{A_p(\mu)}`. -/
theorem fractionalMuckenhouptConst_self_rpow_eq (μ : Measure X) {p : ℝ} (hp : 1 < p)
    (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p p w ^ p = muckenhouptConst μ p (fun x ↦ w x ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [show 1 + p * (p - 1) / p = p by field_simp [hp0.ne']; ring] using
    fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hp0 w

/-- Diagonal specialization (`q = p`): $w \in A_{(p, p)}(\mu) \iff w^p \in A_p(\mu)$ for
`1 < p`. -/
theorem isFractionalMuckenhouptWeight_self_iff {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptWeight μ p p w ↔ IsMuckenhouptWeight μ p (fun x ↦ w x ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [show 1 + p * (p - 1) / p = p by field_simp [hp0.ne']; ring] using
    isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow hp hp0

end BridgesApq

/-! ### 3. Algebra, Lower Bounds, Monotonicity, and Ball Estimates for $A_{(p, q)}$ -/

section AlgebraAndEstimatesApq

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Positive scalar invariance of `fractionalMuckenhouptConst` for `1 < p`, `0 < q`, and
`0 < c < ∞`. -/
theorem fractionalMuckenhouptConst_const_mul (μ : Measure X) {p q : ℝ} (hp : 1 < p)
    (hq : 0 < q) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p q (fun x ↦ c * w x) =
      fractionalMuckenhouptConst μ p q w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have hcq₀ : 0 < c ^ q := ENNReal.rpow_pos hc₀ hc_top.ne
  have hcq_top : c ^ q < ∞ := ENNReal.rpow_lt_top_of_nonneg hq.le hc_top.ne
  have hmul : (fun x ↦ (c * w x) ^ q) = fun x ↦ c ^ q * w x ^ q :=
    funext fun x ↦ ENNReal.mul_rpow_of_nonneg c (w x) hq.le
  rw [← (ENNReal.orderIsoRpow q hq).injective.eq_iff]
  change fractionalMuckenhouptConst μ p q (fun x ↦ c * w x) ^ q =
    fractionalMuckenhouptConst μ p q w ^ q
  rw [fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hq,
    fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hq, hmul,
    muckenhouptConst_const_mul μ hr hcq₀ hcq_top]

/-- Positive scalar stability of `IsFractionalMuckenhouptWeight` (`1 < p`, `0 < q`,
`0 < c < ∞`). -/
theorem IsFractionalMuckenhouptWeight.const_mul {μ : Measure X} {p q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsFractionalMuckenhouptWeight μ p q (fun x ↦ c * w x) := by
  have hw' := isFractionalMuckenhouptWeight_iff.mp hw
  refine isFractionalMuckenhouptWeight_iff.mpr ⟨aemeasurable_const.mul hw'.1, ?_, ?_⟩
  · filter_upwards [hw'.2.1] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.mul_pos hc₀.ne' hx0.ne', ENNReal.mul_lt_top hc_top hxt⟩
  · rw [fractionalMuckenhouptConst_const_mul μ hp hq hc₀ hc_top w]
    exact hw'.2.2

/-- Any positive finite constant `c : ℝ≥0∞` has `fractionalMuckenhouptConst μ p q (fun _ ↦ c) ≤ 1`
for `1 < p` and `0 < q`. -/
theorem fractionalMuckenhouptConst_const_le_one (μ : Measure X) {p q : ℝ} (hp : 1 < p)
    (hq : 0 < q) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    fractionalMuckenhouptConst μ p q (fun _ ↦ c) ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine fractionalMuckenhouptConst_le_iff.mpr fun x r _ ↦ ?_
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLAverage_eq, setLIntegral_measure_zero _ _ hB0, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) ∞ with hBtop | hBtop
  · rw [setLAverage_eq, hBtop, ENNReal.div_top,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul]
    exact zero_le
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_const, setLIntegral_const,
    ENNReal.mul_div_cancel_right hB0 hBtop, ENNReal.mul_div_cancel_right hB0 hBtop,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    show -(p / (p - 1)) * ((p - 1) / p) = -1 by field_simp [hp0.ne', hp1.ne'],
    ENNReal.rpow_neg_one, ENNReal.mul_inv_cancel hc₀.ne' hc_top.ne]

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines an $A_{(p, q)}(\mu)$ weight
(`1 < p`, `0 < q`). -/
theorem isFractionalMuckenhouptWeight_const (μ : Measure X) {p q : ℝ} (hp : 1 < p)
    (hq : 0 < q) {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsFractionalMuckenhouptWeight μ p q (fun _ ↦ c) :=
  ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨hc₀, hc_top⟩,
    (fractionalMuckenhouptConst_const_le_one μ hp hq hc₀ hc_top).trans_lt ENNReal.one_lt_top⟩

/-- Unit lower bound `1 ≤ fractionalMuckenhouptConst μ p q w` when `1 < p`, `0 < q`, `w` is
`μ`-almost everywhere measurable, and some open ball `ball x₀ r₀` (`0 < r₀`) of positive finite
measure has `0 < w < ∞` `μ`-almost everywhere. -/
theorem one_le_fractionalMuckenhouptConst {μ : Measure X} {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) {x₀ : X} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB₀ : 0 < μ (ball x₀ r₀)) (hB_top : μ (ball x₀ r₀) < ∞)
    (hw_pos : ∀ᵐ y ∂μ.restrict (ball x₀ r₀), 0 < w y ∧ w y < ∞) :
    1 ≤ fractionalMuckenhouptConst μ p q w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have h1 : 1 ≤ muckenhouptConst μ (1 + q * (p - 1) / p) (fun x ↦ w x ^ q) :=
    one_le_muckenhouptConst hr (hw_meas.pow_const q) hr₀ hB₀ hB_top
      (hw_pos.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx)
  rw [← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hq] at h1
  calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / q) := (ENNReal.one_rpow _).symm
    _ ≤ (fractionalMuckenhouptConst μ p q w ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow h1 (by positivity)
    _ = fractionalMuckenhouptConst μ p q w := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Antitonicity of `fractionalMuckenhouptConst` in the first exponent
(`1 < p₁ ≤ p₂`, `0 < q`). -/
theorem fractionalMuckenhouptConst_anti_left (μ : Measure X) {p₁ p₂ q : ℝ} (hp₁ : 1 < p₁)
    (hp : p₁ ≤ p₂) (hq : 0 < q) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p₂ q w ≤ fractionalMuckenhouptConst μ p₁ q w := by
  have hp₂ : 1 < p₂ := hp₁.trans_le hp
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂
  have hp₁1 : 0 < p₁ - 1 := sub_pos.mpr hp₁
  have hr₁ : 1 < 1 + q * (p₁ - 1) / p₁ := by linarith [div_pos (mul_pos hq hp₁1) hp₁0]
  have hr_le : 1 + q * (p₁ - 1) / p₁ ≤ 1 + q * (p₂ - 1) / p₂ := by
    have hfrac : (p₁ - 1) / p₁ ≤ (p₂ - 1) / p₂ := by
      rw [div_le_div_iff₀ hp₁0 hp₂0]
      nlinarith
    linarith [show q * (p₁ - 1) / p₁ = q * ((p₁ - 1) / p₁) by ring,
      show q * (p₂ - 1) / p₂ = q * ((p₂ - 1) / p₂) by ring,
      mul_le_mul_of_nonneg_left hfrac hq.le]
  have hmc : muckenhouptConst μ (1 + q * (p₂ - 1) / p₂) (fun x ↦ w x ^ q) ≤
      muckenhouptConst μ (1 + q * (p₁ - 1) / p₁) (fun x ↦ w x ^ q) :=
    muckenhouptConst_anti_exponent μ hr₁ hr_le (fun x ↦ w x ^ q)
  rw [← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp₂ hq,
    ← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp₁ hq] at hmc
  exact (ENNReal.rpow_le_rpow_iff hq).mp hmc

/-- Inclusion $A_{(p₁, q)}(\mu) \subseteq A_{(p₂, q)}(\mu)$ for `1 < p₁ ≤ p₂` and `0 < q`. -/
theorem IsFractionalMuckenhouptWeight.mono_left {μ : Measure X} {p₁ p₂ q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p₁ q w) (hp₁ : 1 < p₁) (hp : p₁ ≤ p₂)
    (hq : 0 < q) : IsFractionalMuckenhouptWeight μ p₂ q w :=
  ⟨hw.aemeasurable, hw.ae_pos_lt_top,
    (fractionalMuckenhouptConst_anti_left μ hp₁ hp hq w).trans_lt
      (isFractionalMuckenhouptWeight_iff.mp hw).2.2⟩

/-- Monotonicity of `fractionalMuckenhouptConst` in the second exponent (`1 < p`, `0 < q₁ ≤ q₂`).
-/
theorem fractionalMuckenhouptConst_mono_right (μ : Measure X) {p q₁ q₂ : ℝ} (hp : 1 < p)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptConst μ p q₁ w ≤ fractionalMuckenhouptConst μ p q₂ w := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp' : 0 < p / (p - 1) := div_pos hp0 hp1
  have hs₂ : 1 < 1 + (p / (p - 1)) / q₂ := by linarith [div_pos hp' hq₂]
  have hs_le : 1 + (p / (p - 1)) / q₂ ≤ 1 + (p / (p - 1)) / q₁ := by
    linarith [div_le_div_of_nonneg_left hp'.le hq₁ hq]
  have hmc : muckenhouptConst μ (1 + (p / (p - 1)) / q₁) (fun x ↦ w x ^ (-(p / (p - 1)))) ≤
      muckenhouptConst μ (1 + (p / (p - 1)) / q₂) (fun x ↦ w x ^ (-(p / (p - 1)))) :=
    muckenhouptConst_anti_exponent μ hs₂ hs_le (fun x ↦ w x ^ (-(p / (p - 1))))
  rw [← fractionalMuckenhouptConst_rpow_conj_eq_muckenhouptConst μ hp hq₁,
    ← fractionalMuckenhouptConst_rpow_conj_eq_muckenhouptConst μ hp hq₂] at hmc
  exact (ENNReal.rpow_le_rpow_iff hp').mp hmc

/-- Inclusion $A_{(p, q₂)}(\mu) \subseteq A_{(p, q₁)}(\mu)$ for `1 < p` and `0 < q₁ ≤ q₂`. -/
theorem IsFractionalMuckenhouptWeight.anti_right {μ : Measure X} {p q₁ q₂ : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptWeight μ p q₂ w) (hp : 1 < p) (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) : IsFractionalMuckenhouptWeight μ p q₁ w :=
  ⟨hw.aemeasurable, hw.ae_pos_lt_top,
    (fractionalMuckenhouptConst_mono_right μ hp hq₁ hq w).trans_lt
      (isFractionalMuckenhouptWeight_iff.mp hw).2.2⟩

section BallEstimatesApq

variable [OpensMeasurableSpace X]

/-- For `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), every open ball of positive `μ`-measure has
positive `(μ.withDensity (fun y ↦ w y ^ q))` mass. -/
theorem IsFractionalMuckenhouptWeight.withDensity_rpow_ball_pos {μ : Measure X} {p q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q)
    {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity (fun y ↦ w y ^ q)) (ball x r) :=
  (hw.isMuckenhouptWeight_rpow_q hp hq).withDensity_ball_pos hB₀

/-- For `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), every open ball `ball x r` (`0 < r`) of finite
`μ`-measure has finite `(μ.withDensity (fun y ↦ w y ^ q))` mass. -/
theorem IsFractionalMuckenhouptWeight.withDensity_rpow_ball_lt_top {μ : Measure X} {p q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q)
    {x : X} {r : ℝ} (hr : 0 < r) (hB_top : μ (ball x r) < ∞) :
    (μ.withDensity (fun y ↦ w y ^ q)) (ball x r) < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  exact (hw.isMuckenhouptWeight_rpow_q hp hq).withDensity_ball_lt_top
    (by linarith [div_pos (mul_pos hq hp1) hp0]) hr hB_top

/-- For `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), every open ball of positive `μ`-measure has
positive `(μ.withDensity (fun y ↦ w y ^ (-(p / (p - 1)))))` mass. -/
theorem IsFractionalMuckenhouptWeight.withDensity_rpow_neg_conj_ball_pos {μ : Measure X}
    {p q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p)
    (hq : 0 < q) {x : X} {r : ℝ} (hB₀ : 0 < μ (ball x r)) :
    0 < (μ.withDensity (fun y ↦ w y ^ (-(p / (p - 1))))) (ball x r) :=
  (hw.isMuckenhouptWeight_rpow_neg_conj hp hq).withDensity_ball_pos hB₀

/-- For `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`), every open ball `ball x r` (`0 < r`) of finite
`μ`-measure has finite `(μ.withDensity (fun y ↦ w y ^ (-(p / (p - 1)))))` mass. -/
theorem IsFractionalMuckenhouptWeight.withDensity_rpow_neg_conj_ball_lt_top {μ : Measure X}
    {p q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p)
    (hq : 0 < q) {x : X} {r : ℝ} (hr : 0 < r) (hB_top : μ (ball x r) < ∞) :
    (μ.withDensity (fun y ↦ w y ^ (-(p / (p - 1))))) (ball x r) < ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  exact (hw.isMuckenhouptWeight_rpow_neg_conj hp hq).withDensity_ball_lt_top
    (by linarith [div_pos (div_pos hp0 hp1) hq]) hr hB_top

/-- Ball $L^{-p'}$ estimate for `w ∈ A_{(p, q)}(μ)` (`1 < p`, `0 < q`): on every open ball
`ball x r` of finite `μ`-measure, the $L^{-p'}$ integral is controlled by
`[w]_{A_{(p, q)}} * μ (ball x r) ^ (1 / q + 1 / p')` times
`((μ.withDensity (fun y ↦ w y ^ q)) (ball x r)) ^ (-(1 / q))`. -/
theorem setLIntegral_ball_rpow_neg_conj_le {μ : Measure X} {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (x : X) {r : ℝ}
    (hB_top : μ (ball x r) < ∞) :
    (∫⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) ≤
      fractionalMuckenhouptConst μ p q w * μ (ball x r) ^ (1 / q + (p - 1) / p) *
        (μ.withDensity (fun y ↦ w y ^ q)) (ball x r) ^ (-(1 / q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'_inv : 0 < (p - 1) / p := div_pos hp1 hp0
  rcases le_or_gt r 0 with hr0 | hr
  · rw [ball_eq_empty.mpr hr0, setLIntegral_empty, ENNReal.zero_rpow_of_pos hp'_inv]
    exact zero_le
  rcases eq_or_ne (μ (ball x r)) 0 with hB0 | hB0
  · rw [setLIntegral_measure_zero _ _ hB0, ENNReal.zero_rpow_of_pos hp'_inv]
    exact zero_le
  let B := ball x r
  let Mq : ℝ≥0∞ := (μ.withDensity (fun y ↦ w y ^ q)) B
  have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hB0
  have hMq_pos : 0 < Mq := hw.withDensity_rpow_ball_pos hp hq hB_pos
  have hMq_top : Mq < ∞ := hw.withDensity_rpow_ball_lt_top hp hq hr hB_top
  have hMq_eq : Mq = ∫⁻ y in B, w y ^ q ∂μ := withDensity_apply _ measurableSet_ball
  have havg_q : (⨍⁻ y in B, w y ^ q ∂μ) ^ (1 / q) = Mq ^ (1 / q) * μ B ^ (-(1 / q)) := by
    rw [setLAverage_eq, ← hMq_eq, ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      mul_comm]
  have havg_neg : (⨍⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) =
      (∫⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) * μ B ^ (-((p - 1) / p)) := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp'_inv.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      mul_comm]
  have hprod := mul_rpow_setLAverage_le_fractionalMuckenhouptConst μ p q w x hr
  change (⨍⁻ y in B, w y ^ q ∂μ) ^ (1 / q) *
      (⨍⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) ≤ _ at hprod
  rw [havg_q, havg_neg] at hprod
  have hμ_pow : μ B ^ (-(1 / q)) * μ B ^ (-((p - 1) / p)) = μ B ^ (-(1 / q + (p - 1) / p)) := by
    rw [← ENNReal.rpow_add _ _ hB0 hB_top.ne]; congr 1; ring
  have hμ_cancel : μ B ^ (-(1 / q + (p - 1) / p)) * μ B ^ (1 / q + (p - 1) / p) = 1 := by
    rw [← ENNReal.rpow_add _ _ hB0 hB_top.ne, neg_add_cancel, ENNReal.rpow_zero]
  have hMq_cancel : Mq ^ (1 / q) * Mq ^ (-(1 / q)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hMq_pos.ne' hMq_top.ne, add_neg_cancel, ENNReal.rpow_zero]
  let I : ℝ≥0∞ := (∫⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p)
  have hmul : ((Mq ^ (1 / q) * μ B ^ (-(1 / q))) * (I * μ B ^ (-((p - 1) / p)))) *
      (μ B ^ (1 / q + (p - 1) / p) * Mq ^ (-(1 / q))) ≤
      fractionalMuckenhouptConst μ p q w *
        (μ B ^ (1 / q + (p - 1) / p) * Mq ^ (-(1 / q))) := by
    gcongr
  calc I
    _ = (Mq ^ (1 / q) * Mq ^ (-(1 / q))) *
          ((μ B ^ (-(1 / q)) * μ B ^ (-((p - 1) / p))) * μ B ^ (1 / q + (p - 1) / p)) * I := by
        rw [hμ_pow, hμ_cancel, hMq_cancel, one_mul, one_mul]
    _ = ((Mq ^ (1 / q) * μ B ^ (-(1 / q))) * (I * μ B ^ (-((p - 1) / p)))) *
          (μ B ^ (1 / q + (p - 1) / p) * Mq ^ (-(1 / q))) := by ring
    _ ≤ fractionalMuckenhouptConst μ p q w *
          (μ B ^ (1 / q + (p - 1) / p) * Mq ^ (-(1 / q))) := hmul
    _ = fractionalMuckenhouptConst μ p q w * μ B ^ (1 / q + (p - 1) / p) * Mq ^ (-(1 / q)) := by
        ring

/-- Dot-notation alias for `MeasureTheory.setLIntegral_ball_rpow_neg_conj_le`. -/
theorem IsFractionalMuckenhouptWeight.setLIntegral_ball_rpow_neg_conj_le {μ : Measure X}
    {p q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p)
    (hq : 0 < q) (x : X) {r : ℝ} (hB_top : μ (ball x r) < ∞) :
    (∫⁻ y in ball x r, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) ≤
      fractionalMuckenhouptConst μ p q w * μ (ball x r) ^ (1 / q + (p - 1) / p) *
        (μ.withDensity (fun y ↦ w y ^ q)) (ball x r) ^ (-(1 / q)) :=
  MeasureTheory.setLIntegral_ball_rpow_neg_conj_le hp hq hw x hB_top

/-- Weighted ball $L^p$ control for $A_{(p, q)}(\mu)$ weights (`1 < p`, `0 < q`): for every
function `f : X → ℝ≥0∞` and every open ball `ball x r` of finite `μ`-measure,
`∫⁻ y in ball x r, f y ∂μ` is bounded by `[w]_{A_{(p, q)}} * μ (ball x r) ^ (1 / q + 1 / p')`
times `((μ.withDensity (fun y ↦ w y ^ q)) (ball x r)) ^ (-(1 / q))` times the weighted $L^p$
norm `(∫⁻ y in ball x r, (f y * w y) ^ p ∂μ) ^ (1 / p)`. -/
theorem IsFractionalMuckenhouptWeight.setLIntegral_ball_le {μ : Measure X} {p q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptWeight μ p q w) (hp : 1 < p) (hq : 0 < q)
    (f : X → ℝ≥0∞) (x : X) {r : ℝ} (hB_top : μ (ball x r) < ∞) :
    ∫⁻ y in ball x r, f y ∂μ ≤
      fractionalMuckenhouptConst μ p q w * μ (ball x r) ^ (1 / q + (p - 1) / p) *
        (μ.withDensity (fun y ↦ w y ^ q)) (ball x r) ^ (-(1 / q)) *
          (∫⁻ y in ball x r, (f y * w y) ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := ball x r
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq (μ.restrict B) f
  let g₁ : X → ℝ≥0∞ := fun y ↦ u y * w y
  let g₂ : X → ℝ≥0∞ := fun y ↦ w y ^ (-1 : ℝ)
  have hu_ae : u =ᵐ[μ.restrict B] fun y ↦ g₁ y * g₂ y := by
    filter_upwards [ae_restrict_of_ae hw.ae_pos_lt_top] with y ⟨hy0, hyt⟩
    dsimp [g₁, g₂]
    rw [ENNReal.rpow_neg_one, mul_assoc, ENNReal.mul_inv_cancel hy0.ne' hyt.ne, mul_one]
  have hhold : ∫⁻ y in B, g₁ y * g₂ y ∂μ ≤
      (∫⁻ y in B, g₁ y ^ p ∂μ) ^ (1 / p) *
        (∫⁻ y in B, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq
      (hum.aemeasurable.mul hw.aemeasurable.restrict)
      (hw.aemeasurable.restrict.pow_const (-1 : ℝ))
  have hg₁ : ∫⁻ y in B, g₁ y ^ p ∂μ ≤ ∫⁻ y in B, (f y * w y) ^ p ∂μ := by
    refine lintegral_mono fun y ↦ ENNReal.rpow_le_rpow ?_ hp0.le
    dsimp [g₁]; gcongr; exact hule y
  have hg₂ : ∀ y, g₂ y ^ (p / (p - 1)) = w y ^ (-(p / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul, neg_one_mul]
  have hlint : ∫⁻ y in B, f y ∂μ ≤ (∫⁻ y in B, (f y * w y) ^ p ∂μ) ^ (1 / p) *
      (∫⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) := by
    calc ∫⁻ y in B, f y ∂μ = ∫⁻ y in B, u y ∂μ := hueq
      _ = ∫⁻ y in B, g₁ y * g₂ y ∂μ := lintegral_congr_ae hu_ae
      _ ≤ (∫⁻ y in B, g₁ y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in B, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := hhold
      _ ≤ (∫⁻ y in B, (f y * w y) ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) := by
        simp_rw [hg₂, one_div_div]
        gcongr
  have hneg := hw.setLIntegral_ball_rpow_neg_conj_le hp hq x hB_top
  calc ∫⁻ y in B, f y ∂μ
    _ ≤ (∫⁻ y in B, (f y * w y) ^ p ∂μ) ^ (1 / p) *
          (∫⁻ y in B, w y ^ (-(p / (p - 1))) ∂μ) ^ ((p - 1) / p) := hlint
    _ ≤ (∫⁻ y in B, (f y * w y) ^ p ∂μ) ^ (1 / p) *
          (fractionalMuckenhouptConst μ p q w * μ B ^ (1 / q + (p - 1) / p) *
            (μ.withDensity (fun y ↦ w y ^ q)) B ^ (-(1 / q))) := by
        gcongr
    _ = fractionalMuckenhouptConst μ p q w * μ B ^ (1 / q + (p - 1) / p) *
          (μ.withDensity (fun y ↦ w y ^ q)) B ^ (-(1 / q)) *
            (∫⁻ y in B, (f y * w y) ^ p ∂μ) ^ (1 / p) := by ring

end BallEstimatesApq

end AlgebraAndEstimatesApq

/-! ### 4. Endpoint Class $A_{(1, q)}$ (`0 < q`), Bridge to $A_1$, and $L^1(w)$ Ball Control -/

section FractionalA1q

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The endpoint Muckenhoupt–Wheeden $A_{(1, q)}(\mu)$ characteristic `[w]_{A_{(1, q)}(\mu)}` of a
weight `w : X → ℝ≥0∞`, defined as `[w^q]_{A_1(\mu)} ^ (1 / q)`. -/
noncomputable def fractionalMuckenhouptOneConst (μ : Measure X) (q : ℝ)
    (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  muckenhouptOneConst μ (fun x ↦ w x ^ q) ^ (1 / q)

/-- Definitional unfolding of `MeasureTheory.fractionalMuckenhouptOneConst`. -/
theorem fractionalMuckenhouptOneConst_def (μ : Measure X) (q : ℝ) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptOneConst μ q w =
      muckenhouptOneConst μ (fun x ↦ w x ^ q) ^ (1 / q) := by rfl

/-- Raising `fractionalMuckenhouptOneConst μ q w` (`0 < q`) to the `q`-th power recovers
`muckenhouptOneConst μ (fun x ↦ w x ^ q)`. -/
theorem fractionalMuckenhouptOneConst_rpow_eq_muckenhouptOneConst (μ : Measure X) {q : ℝ}
    (hq : 0 < q) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptOneConst μ q w ^ q = muckenhouptOneConst μ (fun x ↦ w x ^ q) := by
  rw [fractionalMuckenhouptOneConst_def, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one]

/-- Attainment of `fractionalMuckenhouptOneConst` when `0 < q` and `0 < w x < ∞` `μ`-almost
everywhere. -/
theorem ae_uncenteredMaximalFunction_rpow_le_fractionalMuckenhouptOneConst_mul {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    ∀ᵐ x ∂μ,
      TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q) x ^ (1 / q) ≤
        fractionalMuckenhouptOneConst μ q w * w x := by
  have hwq : ∀ᵐ x ∂μ, 0 < w x ^ q ∧ w x ^ q < ∞ :=
    hw.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx
  filter_upwards [ae_uncenteredMaximalFunction_le_muckenhouptOneConst_mul hwq] with x hx
  rw [one_div, ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    fractionalMuckenhouptOneConst_rpow_eq_muckenhouptOneConst μ hq]
  exact hx

/-- Universal bound characterization of `MeasureTheory.fractionalMuckenhouptOneConst` for `0 < q`
and `0 < w < ∞` `μ`-almost everywhere. -/
theorem fractionalMuckenhouptOneConst_le_iff {μ : Measure X} {q : ℝ} (hq : 0 < q)
    {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) {K : ℝ≥0∞} :
    fractionalMuckenhouptOneConst μ q w ≤ K ↔
      ∀ᵐ x ∂μ,
        TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q) x ^ (1 / q) ≤ K * w x := by
  have hwq : ∀ᵐ x ∂μ, 0 < w x ^ q ∧ w x ^ q < ∞ :=
    hw.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx
  rw [fractionalMuckenhouptOneConst_def, one_div, ENNReal.rpow_inv_le_iff hq,
    muckenhouptOneConst_le_iff hwq]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · rw [ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le]; exact hx
  · rw [ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hx; exact hx

/-- Almost-everywhere congruence of `fractionalMuckenhouptOneConst`. -/
theorem fractionalMuckenhouptOneConst_congr_ae {μ : Measure X} {q : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (h : w₁ =ᵐ[μ] w₂) :
    fractionalMuckenhouptOneConst μ q w₁ = fractionalMuckenhouptOneConst μ q w₂ := by
  have hM : ∀ x, TauCeti.uncenteredMaximalFunction μ (fun y ↦ w₁ y ^ q) x =
      TauCeti.uncenteredMaximalFunction μ (fun y ↦ w₂ y ^ q) x := fun x ↦ by
    rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
    refine iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    refine laverage_congr ((ae_restrict_of_ae h).mono fun z hz ↦ ?_)
    dsimp; rw [hz]
  rw [fractionalMuckenhouptOneConst_def, fractionalMuckenhouptOneConst_def,
    muckenhouptOneConst_def, muckenhouptOneConst_def]
  congr 1; congr 1; ext K; simp only [mem_ofPred_eq]
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · filter_upwards [hK, h] with x hx hxw
    simpa only [hM x, hxw] using hx
  · filter_upwards [hK, h] with x hx hxw
    simpa only [← hM x, ← hxw] using hx

/-- A weight `w : X → ℝ≥0∞` satisfies the Muckenhoupt–Wheeden $A_{(1, q)}(\mu)$ condition with
constant `C : ℝ≥0` if `(M^u (w^q) x) ^ (1 / q) ≤ C * w x` for `μ`-almost every `x`. -/
def IsFractionalMuckenhouptOneWith (C : ℝ≥0) (μ : Measure X) (q : ℝ)
    (w : X → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂μ,
    TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q) x ^ (1 / q) ≤ (C : ℝ≥0∞) * w x

/-- Definitional unfolding of `MeasureTheory.IsFractionalMuckenhouptOneWith`. -/
theorem isFractionalMuckenhouptOneWith_def (C : ℝ≥0) (μ : Measure X) (q : ℝ)
    (w : X → ℝ≥0∞) :
    IsFractionalMuckenhouptOneWith C μ q w =
      (∀ᵐ x ∂μ,
        TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q) x ^ (1 / q) ≤
          (C : ℝ≥0∞) * w x) := by rfl

@[simp, grind =]
theorem isFractionalMuckenhouptOneWith_iff {C : ℝ≥0} {μ : Measure X} {q : ℝ}
    {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptOneWith C μ q w ↔
      ∀ᵐ x ∂μ,
        TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q) x ^ (1 / q) ≤
          (C : ℝ≥0∞) * w x := by rfl

/-- Equivalence between `IsFractionalMuckenhouptOneWith C μ q w` and
`IsMuckenhouptOneWith (C ^ q) μ (fun x ↦ w x ^ q)` for `0 < q`. -/
theorem isFractionalMuckenhouptOneWith_iff_isMuckenhouptOneWith {C : ℝ≥0} {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptOneWith C μ q w ↔
      IsMuckenhouptOneWith (C ^ q) μ (fun x ↦ w x ^ q) := by
  rw [isFractionalMuckenhouptOneWith_iff, isMuckenhouptOneWith_iff]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · rw [one_div, ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.coe_rpow_of_nonneg _ hq.le] at hx
    exact hx
  · rw [one_div, ENNReal.rpow_inv_le_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.coe_rpow_of_nonneg _ hq.le]
    exact hx

/-- Monotonicity of `IsFractionalMuckenhouptOneWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsFractionalMuckenhouptOneWith.mono {C₁ C₂ : ℝ≥0} {μ : Measure X} {q : ℝ}
    {w : X → ℝ≥0∞} (h : IsFractionalMuckenhouptOneWith C₁ μ q w) (hC : C₁ ≤ C₂) :
    IsFractionalMuckenhouptOneWith C₂ μ q w :=
  Eventually.mono h fun _ hx ↦ hx.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)

/-- Almost-everywhere congruence of `IsFractionalMuckenhouptOneWith`. -/
theorem IsFractionalMuckenhouptOneWith.congr_ae {C : ℝ≥0} {μ : Measure X} {q : ℝ}
    {w₁ w₂ : X → ℝ≥0∞} (h : IsFractionalMuckenhouptOneWith C μ q w₁) (heq : w₁ =ᵐ[μ] w₂) :
    IsFractionalMuckenhouptOneWith C μ q w₂ := by
  have hM : ∀ x, TauCeti.uncenteredMaximalFunction μ (fun y ↦ w₁ y ^ q) x =
      TauCeti.uncenteredMaximalFunction μ (fun y ↦ w₂ y ^ q) x := fun x ↦ by
    rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
    refine iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    refine laverage_congr ((ae_restrict_of_ae heq).mono fun z hz ↦ ?_)
    dsimp; rw [hz]
  rw [isFractionalMuckenhouptOneWith_iff] at h ⊢
  filter_upwards [h, heq] with x hx hxw
  simpa only [hM x, hxw] using hx

/-- Every constant weight `fun _ ↦ c` satisfies `IsFractionalMuckenhouptOneWith 1 μ q` for
`0 < q`. -/
theorem isFractionalMuckenhouptOneWith_one_const (μ : Measure X) {q : ℝ} (hq : 0 < q)
    (c : ℝ≥0∞) :
    IsFractionalMuckenhouptOneWith 1 μ q (fun _ ↦ c) := by
  rw [isFractionalMuckenhouptOneWith_iff_isMuckenhouptOneWith hq,
    NNReal.one_rpow]
  exact isMuckenhouptOneWith_one_const μ (c ^ q)

/-- A weight `w : X → ℝ≥0∞` is a Muckenhoupt–Wheeden $A_{(1, q)}(\mu)$ weight if `w` is
`μ`-almost everywhere measurable, `0 < w x < ∞` `μ`-almost everywhere, and
`IsFractionalMuckenhouptOneWith C μ q w` holds for some `C : ℝ≥0`. -/
def IsFractionalMuckenhouptOne (μ : Measure X) (q : ℝ) (w : X → ℝ≥0∞) : Prop :=
  AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
    ∃ C : ℝ≥0, IsFractionalMuckenhouptOneWith C μ q w

/-- Definitional unfolding of `MeasureTheory.IsFractionalMuckenhouptOne`. -/
theorem isFractionalMuckenhouptOne_def (μ : Measure X) (q : ℝ) (w : X → ℝ≥0∞) :
    IsFractionalMuckenhouptOne μ q w =
      (AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        ∃ C : ℝ≥0, IsFractionalMuckenhouptOneWith C μ q w) := by rfl

@[simp, grind =]
theorem isFractionalMuckenhouptOne_iff {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptOne μ q w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        ∃ C : ℝ≥0, IsFractionalMuckenhouptOneWith C μ q w := by rfl

/-- Every `IsFractionalMuckenhouptOne` weight is `μ`-almost everywhere measurable. -/
theorem IsFractionalMuckenhouptOne.aemeasurable {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptOne μ q w) : AEMeasurable w μ :=
  (isFractionalMuckenhouptOne_iff.mp hw).1

/-- Every `IsFractionalMuckenhouptOne` weight satisfies `0 < w x < ∞` `μ`-almost everywhere. -/
theorem IsFractionalMuckenhouptOne.ae_pos_lt_top {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptOne μ q w) : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞ :=
  (isFractionalMuckenhouptOne_iff.mp hw).2.1

/-- Almost-everywhere congruence of `IsFractionalMuckenhouptOne`. -/
theorem IsFractionalMuckenhouptOne.congr_ae {μ : Measure X} {q : ℝ} {w₁ w₂ : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptOne μ q w₁) (heq : w₁ =ᵐ[μ] w₂) :
    IsFractionalMuckenhouptOne μ q w₂ := by
  rcases isFractionalMuckenhouptOne_iff.mp hw with ⟨hm, hpos, C, hC⟩
  exact isFractionalMuckenhouptOne_iff.mpr ⟨hm.congr heq,
    by filter_upwards [hpos, heq] with x hx hxw; rwa [← hxw], C, hC.congr_ae heq⟩

/-- Characterization of `IsFractionalMuckenhouptOne` (`0 < q`) via finiteness of
`fractionalMuckenhouptOneConst`. -/
theorem isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptOne μ q w ↔
      AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) ∧
        fractionalMuckenhouptOneConst μ q w < ∞ := by
  rw [isFractionalMuckenhouptOne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hw ↦ ⟨fun ⟨C, hC⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · exact ((fractionalMuckenhouptOneConst_le_iff hq hw).mpr
      (isFractionalMuckenhouptOneWith_iff.mp hC)).trans_lt ENNReal.coe_lt_top
  · refine ⟨(fractionalMuckenhouptOneConst μ q w).toNNReal, ?_⟩
    rw [isFractionalMuckenhouptOneWith_iff, ENNReal.coe_toNNReal hlt.ne]
    exact ae_uncenteredMaximalFunction_rpow_le_fractionalMuckenhouptOneConst_mul hq hw

/-- Finiteness of `fractionalMuckenhouptOneConst` characterizes `IsFractionalMuckenhouptOne`
for `0 < q` under `0 < w < ∞` `μ`-almost everywhere. -/
theorem fractionalMuckenhouptOneConst_lt_top_iff {μ : Measure X} {q : ℝ} (hq : 0 < q)
    {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞) :
    fractionalMuckenhouptOneConst μ q w < ∞ ↔ IsFractionalMuckenhouptOne μ q w := by
  rw [isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top hq]
  exact ⟨fun h ↦ ⟨hw_meas, hw, h⟩, fun h ↦ h.2.2⟩

/-- Equivalence $w \in A_{(1, q)}(\mu) \iff w^q \in A_1(\mu)$ for `0 < q`. -/
theorem isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow {μ : Measure X} {q : ℝ}
    (hq : 0 < q) {w : X → ℝ≥0∞} :
    IsFractionalMuckenhouptOne μ q w ↔ IsMuckenhouptOne μ (fun x ↦ w x ^ q) := by
  rw [isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top hq,
    isMuckenhouptOne_iff_muckenhouptOneConst_lt_top,
    ← fractionalMuckenhouptOneConst_rpow_eq_muckenhouptOneConst μ hq w,
    ENNReal.rpow_lt_top_iff_of_pos hq, aemeasurable_rpow_iff hq.ne']
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun h ↦ h.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx,
    fun h ↦ h.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mp hx⟩

/-- If `w ∈ A_{(1, q)}(μ)` (`0 < q`), then `w ^ q ∈ A_1(μ)`. -/
theorem IsFractionalMuckenhouptOne.isMuckenhouptOne_rpow {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptOne μ q w) (hq : 0 < q) :
    IsMuckenhouptOne μ (fun x ↦ w x ^ q) :=
  (isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow hq).mp hw

/-- If `w ∈ A_{(1, q)}(μ)` (`0 < q`), then `w ^ q ∈ A_∞(μ)`. -/
theorem IsFractionalMuckenhouptOne.isMuckenhouptInfty_rpow [OpensMeasurableSpace X]
    {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptOne μ q w)
    (hq : 0 < q) :
    IsMuckenhouptInfty μ (fun x ↦ w x ^ q) :=
  (hw.isMuckenhouptOne_rpow hq).isMuckenhouptInfty

/-- Positive scalar invariance of `fractionalMuckenhouptOneConst` for `0 < q` and `0 < c < ∞`. -/
theorem fractionalMuckenhouptOneConst_const_mul (μ : Measure X) {q : ℝ} (hq : 0 < q)
    {c : ℝ≥0∞} (hc₀ : 0 < c) (hc_top : c < ∞) (w : X → ℝ≥0∞) :
    fractionalMuckenhouptOneConst μ q (fun x ↦ c * w x) =
      fractionalMuckenhouptOneConst μ q w := by
  have hcq₀ : 0 < c ^ q := ENNReal.rpow_pos hc₀ hc_top.ne
  have hcq_top : c ^ q < ∞ := ENNReal.rpow_lt_top_of_nonneg hq.le hc_top.ne
  have hmul : (fun x ↦ (c * w x) ^ q) = fun x ↦ c ^ q * w x ^ q :=
    funext fun x ↦ ENNReal.mul_rpow_of_nonneg c (w x) hq.le
  rw [fractionalMuckenhouptOneConst_def, fractionalMuckenhouptOneConst_def, hmul,
    muckenhouptOneConst_const_mul μ hcq₀ hcq_top]

/-- Positive scalar stability of `IsFractionalMuckenhouptOne` (`0 < q`, `0 < c < ∞`). -/
theorem IsFractionalMuckenhouptOne.const_mul {μ : Measure X} {q : ℝ} {w : X → ℝ≥0∞}
    (hw : IsFractionalMuckenhouptOne μ q w) (hq : 0 < q) {c : ℝ≥0∞} (hc₀ : 0 < c)
    (hc_top : c < ∞) :
    IsFractionalMuckenhouptOne μ q (fun x ↦ c * w x) := by
  have hw' := (isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top hq).mp hw
  refine (isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top hq).mpr
    ⟨aemeasurable_const.mul hw'.1, ?_, ?_⟩
  · filter_upwards [hw'.2.1] with x ⟨hx0, hxt⟩
    exact ⟨ENNReal.mul_pos hc₀.ne' hx0.ne', ENNReal.mul_lt_top hc_top hxt⟩
  · rw [fractionalMuckenhouptOneConst_const_mul μ hq hc₀ hc_top w]
    exact hw'.2.2

/-- Every positive finite constant `c : ℝ≥0∞` (`0 < c < ∞`) defines an $A_{(1, q)}(\mu)$ weight
(`0 < q`). -/
theorem isFractionalMuckenhouptOne_const (μ : Measure X) {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞}
    (hc₀ : 0 < c) (hc_top : c < ∞) :
    IsFractionalMuckenhouptOne μ q (fun _ ↦ c) :=
  ⟨aemeasurable_const, .of_forall fun _ ↦ ⟨hc₀, hc_top⟩, 1,
    isFractionalMuckenhouptOneWith_one_const μ hq c⟩

/-- Unit lower bound `1 ≤ fractionalMuckenhouptOneConst μ q w` when `μ ≠ 0`, `0 < q`,
`0 < w < ∞` `μ`-almost everywhere, and
`w ^ q ≤ᵐ[μ] uncenteredMaximalFunction μ (fun y ↦ w y ^ q)`. -/
theorem one_le_fractionalMuckenhouptOneConst {μ : Measure X} (hμ : μ ≠ 0) {q : ℝ} (hq : 0 < q)
    {w : X → ℝ≥0∞} (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    (hle : (fun x ↦ w x ^ q) ≤ᵐ[μ] TauCeti.uncenteredMaximalFunction μ (fun y ↦ w y ^ q)) :
    1 ≤ fractionalMuckenhouptOneConst μ q w := by
  have hwq : ∀ᵐ x ∂μ, 0 < w x ^ q ∧ w x ^ q < ∞ :=
    hw.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx
  have h1 := one_le_muckenhouptOneConst hμ hwq hle
  rw [← fractionalMuckenhouptOneConst_rpow_eq_muckenhouptOneConst μ hq] at h1
  calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / q) := (ENNReal.one_rpow _).symm
    _ ≤ (fractionalMuckenhouptOneConst μ q w ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow h1 (by positivity)
    _ = fractionalMuckenhouptOneConst μ q w := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

section InclusionAndEstimatesA1q

variable [OpensMeasurableSpace X]

/-- Quantitative inclusion $A_{(1, q)} \subseteq A_{(p, q)}$: if
`IsFractionalMuckenhouptOneWith C μ q w` and `0 < w < ∞` `μ`-almost everywhere, then
`fractionalMuckenhouptConst μ p q w ≤ C` for every `1 < p` and `0 < q`. -/
theorem fractionalMuckenhouptConst_le_of_isFractionalMuckenhouptOneWith {C : ℝ≥0}
    {μ : Measure X} {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞}
    (h1 : IsFractionalMuckenhouptOneWith C μ q w) (hw : ∀ᵐ x ∂μ, 0 < w x ∧ w x < ∞)
    {p : ℝ} (hp : 1 < p) :
    fractionalMuckenhouptConst μ p q w ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have h1' : IsMuckenhouptOneWith (C ^ q) μ (fun x ↦ w x ^ q) :=
    (isFractionalMuckenhouptOneWith_iff_isMuckenhouptOneWith hq).mp h1
  have hwq : ∀ᵐ x ∂μ, 0 < w x ^ q ∧ w x ^ q < ∞ :=
    hw.mono fun _ hx ↦ (rpow_pos_lt_top_iff hq).mpr hx
  have hmc := muckenhouptConst_le_of_isMuckenhouptOneWith h1' hwq hr
  rw [← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst μ hp hq,
    ENNReal.coe_rpow_of_nonneg _ hq.le] at hmc
  exact (ENNReal.rpow_le_rpow_iff hq).mp hmc

/-- Inclusion $A_{(1, q)}(\mu) \subseteq A_{(p, q)}(\mu)$ for `1 < p` and `0 < q`. -/
theorem IsFractionalMuckenhouptOne.isFractionalMuckenhouptWeight {μ : Measure X} {q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptOne μ q w) {p : ℝ} (hp : 1 < p)
    (hq : 0 < q) :
    IsFractionalMuckenhouptWeight μ p q w := by
  rcases isFractionalMuckenhouptOne_iff.mp hw with ⟨hm, hpos, C, hC⟩
  exact ⟨hm, hpos, (fractionalMuckenhouptConst_le_of_isFractionalMuckenhouptOneWith hq hC hpos
    hp).trans_lt ENNReal.coe_lt_top⟩

/-- Ball-average pointwise control for `IsFractionalMuckenhouptOneWith C μ q w` (`0 < q`):
`(⨍⁻ z in ball c r, w z ^ q ∂μ) ^ (1 / q) ≤ C * w y` for `μ`-almost every `y ∈ ball c r`. -/
theorem IsFractionalMuckenhouptOneWith.setLAverage_rpow_le_ae {C : ℝ≥0} {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptOneWith C μ q w)
    (c : X) (r : ℝ) :
    ∀ᵐ y ∂μ.restrict (ball c r),
      (⨍⁻ z in ball c r, w z ^ q ∂μ) ^ (1 / q) ≤ (C : ℝ≥0∞) * w y := by
  filter_upwards [ae_restrict_of_ae (isFractionalMuckenhouptOneWith_iff.mp hw),
    ae_restrict_mem measurableSet_ball] with y hy hyB
  have havg : ⨍⁻ z in ball c r, w z ^ q ∂μ ≤
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ w z ^ q) y := by
    simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ w z ^ q) hyB
  exact (ENNReal.rpow_le_rpow havg (by positivity)).trans hy

/-- Ball-average pointwise control for `IsFractionalMuckenhouptOne μ q w` (`0 < q`) with the
sharp constant `fractionalMuckenhouptOneConst μ q w`. -/
theorem IsFractionalMuckenhouptOne.setLAverage_rpow_le_ae {μ : Measure X} {q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptOne μ q w) (hq : 0 < q) (c : X) (r : ℝ) :
    ∀ᵐ y ∂μ.restrict (ball c r),
      (⨍⁻ z in ball c r, w z ^ q ∂μ) ^ (1 / q) ≤
        fractionalMuckenhouptOneConst μ q w * w y := by
  have hM := ae_uncenteredMaximalFunction_rpow_le_fractionalMuckenhouptOneConst_mul hq
    hw.ae_pos_lt_top
  filter_upwards [ae_restrict_of_ae hM, ae_restrict_mem measurableSet_ball] with y hy hyB
  have havg : ⨍⁻ z in ball c r, w z ^ q ∂μ ≤
      TauCeti.uncenteredMaximalFunction μ (fun z ↦ w z ^ q) y := by
    simpa only [eNorm_eq_self] using
      TauCeti.setLAverage_le_uncenteredMaximalFunction μ (fun z ↦ w z ^ q) hyB
  exact (ENNReal.rpow_le_rpow havg (by positivity)).trans hy

/-- Quantitative weighted $L^1(w)$ ball control for `IsFractionalMuckenhouptOneWith C μ q w`:
on every open ball `ball c r` of finite `μ`-measure, `∫⁻ y in ball c r, f y ∂μ` is bounded by
`C * μ (ball c r) ^ (1 / q) * ((μ.withDensity (fun z ↦ w z ^ q)) (ball c r)) ^ (-(1 / q))`
times `∫⁻ y in ball c r, f y * w y ∂μ`. -/
theorem IsFractionalMuckenhouptOneWith.setLIntegral_ball_le {C : ℝ≥0} {μ : Measure X}
    {q : ℝ} (hq : 0 < q) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w μ)
    (hw_pos : ∀ᵐ y ∂μ, 0 < w y ∧ w y < ∞) (hw : IsFractionalMuckenhouptOneWith C μ q w)
    (f : X → ℝ≥0∞) (c : X) {r : ℝ} (hB_top : μ (ball c r) < ∞) :
    ∫⁻ y in ball c r, f y ∂μ ≤
      (C : ℝ≥0∞) * μ (ball c r) ^ (1 / q) *
        (μ.withDensity (fun z ↦ w z ^ q)) (ball c r) ^ (-(1 / q)) *
          ∫⁻ y in ball c r, f y * w y ∂μ := by
  rcases le_or_gt r 0 with hr0 | hr
  · rw [ball_eq_empty.mpr hr0, setLIntegral_empty]
    exact zero_le
  rcases eq_or_ne (μ (ball c r)) 0 with hB0 | hB0
  · rw [setLIntegral_measure_zero _ _ hB0]
    exact zero_le
  let B := ball c r
  let Mq : ℝ≥0∞ := (μ.withDensity (fun z ↦ w z ^ q)) B
  have hw1 : IsFractionalMuckenhouptOne μ q w := ⟨hw_meas, hw_pos, C, hw⟩
  have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hB0
  have hw2 : IsMuckenhouptWeight μ 2 (fun z ↦ w z ^ q) :=
    (hw1.isMuckenhouptOne_rpow hq).isMuckenhouptWeight one_lt_two
  have hMq_pos : 0 < Mq := hw2.withDensity_ball_pos hB_pos
  have hMq_top : Mq < ∞ := hw2.withDensity_ball_lt_top one_lt_two hr hB_top
  have hMq_eq : Mq = ∫⁻ z in B, w z ^ q ∂μ := withDensity_apply _ measurableSet_ball
  have havg_eq : (⨍⁻ z in B, w z ^ q ∂μ) ^ (1 / q) = Mq ^ (1 / q) * μ B ^ (-(1 / q)) := by
    rw [setLAverage_eq, ← hMq_eq, ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      mul_comm]
  have hμ_cancel : μ B ^ (-(1 / q)) * μ B ^ (1 / q) = 1 := by
    rw [← ENNReal.rpow_add _ _ hB0 hB_top.ne, neg_add_cancel, ENNReal.rpow_zero]
  have hMq_cancel : Mq ^ (1 / q) * Mq ^ (-(1 / q)) = 1 := by
    rw [← ENNReal.rpow_add _ _ hMq_pos.ne' hMq_top.ne, add_neg_cancel, ENNReal.rpow_zero]
  let K : ℝ≥0∞ := (C : ℝ≥0∞) * μ B ^ (1 / q) * Mq ^ (-(1 / q))
  have hK_top : K ≠ ∞ := by
    dsimp [K]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hB_top.ne
    · rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hMq_pos hMq_top.ne).ne'
  have hae_one : ∀ᵐ y ∂μ.restrict B, 1 ≤ K * w y := by
    filter_upwards [hw.setLAverage_rpow_le_ae hq c r] with y hy
    rw [havg_eq] at hy
    calc (1 : ℝ≥0∞)
      _ = (Mq ^ (1 / q) * Mq ^ (-(1 / q))) * (μ B ^ (-(1 / q)) * μ B ^ (1 / q)) := by
          rw [hMq_cancel, hμ_cancel, mul_one]
      _ = (Mq ^ (1 / q) * μ B ^ (-(1 / q))) * (μ B ^ (1 / q) * Mq ^ (-(1 / q))) := by ring
      _ ≤ ((C : ℝ≥0∞) * w y) * (μ B ^ (1 / q) * Mq ^ (-(1 / q))) := by gcongr
      _ = K * w y := by dsimp [K]; ring
  have hae_f : ∀ᵐ y ∂μ.restrict B, f y ≤ K * (f y * w y) := by
    filter_upwards [hae_one] with y hy
    calc f y = 1 * f y := (one_mul (f y)).symm
      _ ≤ (K * w y) * f y := by gcongr
      _ = K * (f y * w y) := by ring
  calc ∫⁻ y in B, f y ∂μ
    _ ≤ ∫⁻ y in B, K * (f y * w y) ∂μ := lintegral_mono_ae hae_f
    _ = K * ∫⁻ y in B, f y * w y ∂μ := lintegral_const_mul' K (fun y ↦ f y * w y) hK_top

/-- Weighted $L^1(w)$ ball control for `IsFractionalMuckenhouptOne μ q w` with the sharp constant
`fractionalMuckenhouptOneConst μ q w`. -/
theorem IsFractionalMuckenhouptOne.setLIntegral_ball_le {μ : Measure X} {q : ℝ}
    {w : X → ℝ≥0∞} (hw : IsFractionalMuckenhouptOne μ q w) (hq : 0 < q) (f : X → ℝ≥0∞)
    (c : X) {r : ℝ} (hB_top : μ (ball c r) < ∞) :
    ∫⁻ y in ball c r, f y ∂μ ≤
      fractionalMuckenhouptOneConst μ q w * μ (ball c r) ^ (1 / q) *
        (μ.withDensity (fun z ↦ w z ^ q)) (ball c r) ^ (-(1 / q)) *
          ∫⁻ y in ball c r, f y * w y ∂μ := by
  have hfin : fractionalMuckenhouptOneConst μ q w < ∞ :=
    ((isFractionalMuckenhouptOne_iff_fractionalMuckenhouptOneConst_lt_top hq).mp hw).2.2
  let C : ℝ≥0 := (fractionalMuckenhouptOneConst μ q w).toNNReal
  have hC_eq : (C : ℝ≥0∞) = fractionalMuckenhouptOneConst μ q w := ENNReal.coe_toNNReal hfin.ne
  have hC : IsFractionalMuckenhouptOneWith C μ q w := by
    rw [isFractionalMuckenhouptOneWith_iff, hC_eq]
    exact ae_uncenteredMaximalFunction_rpow_le_fractionalMuckenhouptOneConst_mul hq
      hw.ae_pos_lt_top
  simpa only [hC_eq] using
    hC.setLIntegral_ball_le hq hw.aemeasurable hw.ae_pos_lt_top f c hB_top

end InclusionAndEstimatesA1q

end FractionalA1q

/-! ### 5. Power Weights on `ℝ`: Sharp $A_{(p, q)}$ and $A_{(1, q)}$ Thresholds and Witnesses -/

section PowerWeightsReal

private lemma realPowerWeight_rpow_eq (γ q : ℝ) :
    (fun x : ℝ ↦ realPowerWeight γ x ^ q) = realPowerWeight (q * γ) := by
  ext x
  rw [realPowerWeight_apply, realPowerWeight_apply, ← ENNReal.rpow_mul, mul_comm]

/-- Positive $A_{(p, q)}(\mathrm{d}x)$ power-weight threshold on `ℝ` (`1 < p`, `0 < q`,
`-1 / q < γ < (p - 1) / p`). -/
theorem isFractionalMuckenhouptWeight_realPowerWeight {p q γ : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hγ_lo : -1 / q < γ) (hγ_hi : γ < (p - 1) / p) :
    IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q (realPowerWeight γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have hlo : -1 < q * γ := by
    have := (div_lt_iff₀ hq).mp hγ_lo; linarith
  have hhi : q * γ < 1 + q * (p - 1) / p - 1 := by
    have := mul_lt_mul_of_pos_left hγ_hi hq
    linarith [show q * ((p - 1) / p) = 1 + q * (p - 1) / p - 1 by ring]
  rw [isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow hp hq, realPowerWeight_rpow_eq]
  exact isMuckenhouptWeight_realPowerWeight hr hlo hhi

/-- For `1 < p`, `0 < q`, and `γ ≤ -1 / q`, `realPowerWeight γ` does not belong to
`IsFractionalMuckenhouptWeight volume p q`. -/
theorem not_isFractionalMuckenhouptWeight_realPowerWeight_of_le {p q γ : ℝ} (hp : 1 < p)
    (hq : 0 < q) (hγ : γ ≤ -1 / q) :
    ¬ IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q (realPowerWeight γ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have hle : q * γ ≤ -1 := by
    have := (le_div_iff₀ hq).mp hγ; linarith
  rw [isFractionalMuckenhouptWeight_iff_isMuckenhouptWeight_rpow hp hq, realPowerWeight_rpow_eq]
  exact not_isMuckenhouptWeight_realPowerWeight_of_le_neg_one hr hle

/-- For `1 < p`, `0 < q`, and `(p - 1) / p ≤ γ`,
`fractionalMuckenhouptConst volume p q (realPowerWeight γ) = ∞`. -/
theorem fractionalMuckenhouptConst_realPowerWeight_eq_top_of_ge {p q γ : ℝ} (hp : 1 < p)
    (hq : 0 < q) (hγ : (p - 1) / p ≤ γ) :
    fractionalMuckenhouptConst (volume : Measure ℝ) p q (realPowerWeight γ) = ∞ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr : 1 < 1 + q * (p - 1) / p := by linarith [div_pos (mul_pos hq hp1) hp0]
  have hge : 1 + q * (p - 1) / p - 1 ≤ q * γ := by
    have := mul_le_mul_of_nonneg_left hγ hq.le
    linarith [show q * ((p - 1) / p) = 1 + q * (p - 1) / p - 1 by ring]
  have htop : muckenhouptConst (volume : Measure ℝ) (1 + q * (p - 1) / p)
      (fun x ↦ realPowerWeight γ x ^ q) = ∞ := by
    rw [realPowerWeight_rpow_eq]
    exact muckenhouptConst_realPowerWeight_eq_top_of_ge hr hge
  rw [← fractionalMuckenhouptConst_rpow_eq_muckenhouptConst _ hp hq] at htop
  exact (ENNReal.rpow_eq_top_iff_of_pos hq).mp htop

/-- For `1 < p`, `0 < q`, and `(p - 1) / p ≤ γ`, `realPowerWeight γ` does not belong to
`IsFractionalMuckenhouptWeight volume p q`. -/
theorem not_isFractionalMuckenhouptWeight_realPowerWeight_of_ge {p q γ : ℝ} (hp : 1 < p)
    (hq : 0 < q) (hγ : (p - 1) / p ≤ γ) :
    ¬ IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q (realPowerWeight γ) := by
  rw [isFractionalMuckenhouptWeight_iff,
    fractionalMuckenhouptConst_realPowerWeight_eq_top_of_ge hp hq hγ]
  simp

/-- Complete characterization of $A_{(p, q)}(\mathrm{d}x)$ power weights on `ℝ` (`1 < p`,
`0 < q`): `realPowerWeight γ ∈ A_{(p, q)}(volume)` if and only if `-1 / q < γ < (p - 1) / p`. -/
theorem isFractionalMuckenhouptWeight_realPowerWeight_iff {p q γ : ℝ} (hp : 1 < p)
    (hq : 0 < q) :
    IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q (realPowerWeight γ) ↔
      -1 / q < γ ∧ γ < (p - 1) / p := by
  refine ⟨fun hw ↦ ?_,
    fun ⟨hlo, hhi⟩ ↦ isFractionalMuckenhouptWeight_realPowerWeight hp hq hlo hhi⟩
  by_contra hnot
  rcases le_or_gt γ (-1 / q) with hle | hlo
  · exact not_isFractionalMuckenhouptWeight_realPowerWeight_of_le hp hq hle hw
  · have hge : (p - 1) / p ≤ γ := by
      by_contra hlt; exact hnot ⟨hlo, lt_of_not_ge hlt⟩
    exact not_isFractionalMuckenhouptWeight_realPowerWeight_of_ge hp hq hge hw

/-- Positive $A_{(1, q)}(\mathrm{d}x)$ power-weight threshold on `ℝ` (`0 < q`,
`-1 / q < γ ≤ 0`). -/
theorem isFractionalMuckenhouptOne_realPowerWeight {q γ : ℝ} (hq : 0 < q)
    (hγ_lo : -1 / q < γ) (hγ_hi : γ ≤ 0) :
    IsFractionalMuckenhouptOne (volume : Measure ℝ) q (realPowerWeight γ) := by
  have hlo : -1 < q * γ := by
    have := (div_lt_iff₀ hq).mp hγ_lo; linarith
  have hhi : q * γ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le hγ_hi
  rw [isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow hq, realPowerWeight_rpow_eq]
  exact isMuckenhouptOne_realPowerWeight hlo hhi

/-- For `0 < q` and `γ ≤ -1 / q`, `realPowerWeight γ` does not belong to
`IsFractionalMuckenhouptOne volume q`. -/
theorem not_isFractionalMuckenhouptOne_realPowerWeight_of_le {q γ : ℝ} (hq : 0 < q)
    (hγ : γ ≤ -1 / q) :
    ¬ IsFractionalMuckenhouptOne (volume : Measure ℝ) q (realPowerWeight γ) := by
  have hle : q * γ ≤ -1 := by
    have := (le_div_iff₀ hq).mp hγ; linarith
  rw [isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow hq, realPowerWeight_rpow_eq]
  exact not_isMuckenhouptOne_realPowerWeight_of_le_neg_one hle

/-- For `0 < q` and `0 < γ`, `realPowerWeight γ` does not belong to
`IsFractionalMuckenhouptOne volume q`. -/
theorem not_isFractionalMuckenhouptOne_realPowerWeight_of_pos {q γ : ℝ} (hq : 0 < q)
    (hγ : 0 < γ) :
    ¬ IsFractionalMuckenhouptOne (volume : Measure ℝ) q (realPowerWeight γ) := by
  rw [isFractionalMuckenhouptOne_iff_isMuckenhouptOne_rpow hq, realPowerWeight_rpow_eq]
  exact not_isMuckenhouptOne_realPowerWeight_of_pos (mul_pos hq hγ)

/-- Complete characterization of $A_{(1, q)}(\mathrm{d}x)$ power weights on `ℝ` (`0 < q`):
`realPowerWeight γ ∈ A_{(1, q)}(volume)` if and only if `-1 / q < γ ≤ 0`. -/
theorem isFractionalMuckenhouptOne_realPowerWeight_iff {q γ : ℝ} (hq : 0 < q) :
    IsFractionalMuckenhouptOne (volume : Measure ℝ) q (realPowerWeight γ) ↔
      -1 / q < γ ∧ γ ≤ 0 := by
  refine ⟨fun hw ↦ ?_, fun ⟨hlo, hhi⟩ ↦ isFractionalMuckenhouptOne_realPowerWeight hq hlo hhi⟩
  by_contra hnot
  rcases le_or_gt γ (-1 / q) with hle | hlo
  · exact not_isFractionalMuckenhouptOne_realPowerWeight_of_le hq hle hw
  · have hpos : 0 < γ := by
      by_contra hle0; exact hnot ⟨hlo, le_of_not_gt hle0⟩
    exact not_isFractionalMuckenhouptOne_realPowerWeight_of_pos hq hpos hw

/-- Concrete non-constant positive witness on `ℝ`: `|x|^(1/12)` belongs to `A_{(3/2, 6)}(dx)`
while failing `A_{(1, 6)}(dx)`. -/
theorem isFractionalMuckenhouptWeight_realPowerWeight_three_halves_six :
    IsFractionalMuckenhouptWeight (volume : Measure ℝ) (3 / 2) 6 (realPowerWeight (1 / 12)) ∧
      ¬ IsFractionalMuckenhouptOne (volume : Measure ℝ) 6 (realPowerWeight (1 / 12)) :=
  ⟨isFractionalMuckenhouptWeight_realPowerWeight (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),
    not_isFractionalMuckenhouptOne_realPowerWeight_of_pos (by norm_num) (by norm_num)⟩

/-- Nontrivial positive witness on `ℝ`: for every `1 < p` and `0 < q`, there exists a
non-constant $A_{(p, q)}(\mathrm{d}x)$ weight. -/
theorem exists_isFractionalMuckenhouptWeight_real {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ∃ w : ℝ → ℝ≥0∞, IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q w := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨realPowerWeight ((p - 1) / (2 * p)),
    isFractionalMuckenhouptWeight_realPowerWeight hp hq ?_ ?_⟩
  · have hneg : -1 / q < 0 := by rw [neg_div]; exact neg_lt_zero.mpr (one_div_pos.mpr hq)
    exact hneg.trans (by positivity)
  · linarith [show (p - 1) / (2 * p) = ((p - 1) / p) / 2 by ring, div_pos hp1 hp0]

/-- Nontrivial negative witness on `ℝ`: for every `1 < p` and `0 < q`, there exists an
almost-everywhere positive, finite, measurable weight on `ℝ` that is not in
$A_{(p, q)}(\mathrm{d}x)$. -/
theorem exists_not_isFractionalMuckenhouptWeight_real {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w (volume : Measure ℝ) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
        ¬ IsFractionalMuckenhouptWeight (volume : Measure ℝ) p q w :=
  ⟨realPowerWeight (-1 / q), (measurable_realPowerWeight (-1 / q)).aemeasurable,
    ae_realPowerWeight_pos_lt_top (-1 / q),
    not_isFractionalMuckenhouptWeight_realPowerWeight_of_le hp hq le_rfl⟩

/-- Nontrivial positive witness on `ℝ`: for every `0 < q`, there exists an
$A_{(1, q)}(\mathrm{d}x)$ weight. -/
theorem exists_isFractionalMuckenhouptOne_real {q : ℝ} (hq : 0 < q) :
    ∃ w : ℝ → ℝ≥0∞, IsFractionalMuckenhouptOne (volume : Measure ℝ) q w := by
  refine ⟨realPowerWeight (-(1 / (2 * q))),
    isFractionalMuckenhouptOne_realPowerWeight hq ?_ ?_⟩
  · rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) hq]; linarith
  · exact neg_nonpos.mpr (by positivity)

/-- Nontrivial negative witness on `ℝ`: for every `0 < q`, there exists an almost-everywhere
positive, finite, measurable weight on `ℝ` that is not in $A_{(1, q)}(\mathrm{d}x)$. -/
theorem exists_not_isFractionalMuckenhouptOne_real {q : ℝ} (hq : 0 < q) :
    ∃ w : ℝ → ℝ≥0∞, AEMeasurable w (volume : Measure ℝ) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 < w x ∧ w x < ∞) ∧
        ¬ IsFractionalMuckenhouptOne (volume : Measure ℝ) q w :=
  ⟨realPowerWeight (-1 / q), (measurable_realPowerWeight (-1 / q)).aemeasurable,
    ae_realPowerWeight_pos_lt_top (-1 / q),
    not_isFractionalMuckenhouptOne_realPowerWeight_of_le hq le_rfl⟩

end PowerWeightsReal

end MeasureTheory

end
