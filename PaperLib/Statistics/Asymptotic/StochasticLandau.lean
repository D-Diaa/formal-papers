/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.OuterProbability
public import PaperLib.Statistics.Asymptotic.StochasticEquicontinuity
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Basic.Real.Basic

/-!
# Stochastic Landau Calculus (`o_p` and `O_p`)

This module develops the general stochastic Landau calculus (`o_p(a_i)` and `O_p(a_i)`) along an
arbitrary filter `l : Filter ι` over possibly varying measurable spaces `(Ω i, ℱ i, P i)`,
bridging `ProbabilityTheory.IsStochasticLittleO`, `ProbabilityTheory.IsStochasticBigO`,
`ProbabilityTheory.IsOuterLittleO`, `ProbabilityTheory.IsOuterBigO`,
`ProbabilityTheory.IsStochBounded`, `MeasureTheory.TendstoInMeasure`, and
`MeasureTheory.TendstoInDistribution`:

1. **Bridges**: equivalence between unit-rate `IsStochasticLittleO` on a fixed measure space and
   `MeasureTheory.TendstoInMeasure` to `0`, specialization to `R i ω - c`, and equivalence between
   sequential unit-rate `IsStochasticBigO` on a fixed finite measure space and `IsStochBounded`.
2. **Rate normalization**: when `∀ᶠ i in l, a i ≠ 0`, outer and measurable stochastic order
   conditions at rate `a` reduce to unit rate for `(a i)⁻¹ • R i ω`.
3. **Algebraic and comparison calculus**: closure under zero, negation, subtraction, addition,
   constant scalar multiplication, finite sums, scalar-vector products
   (`o_p(a) • O_p(b) = o_p(ab)`, `O_p(a) • o_p(b) = o_p(ab)`, `O_p(a) • O_p(b) = O_p(ab)`,
   `o_p(a) • o_p(b) = o_p(ab)` and real `mul` specializations), norm domination, rate
   monotonicity, and composition with deterministic `Asymptotics.IsBigO` / `IsLittleO`.
4. **Continuous mapping and weak-convergence boundedness**: point continuity preservation for
   `TendstoInMeasure` to a constant and `O_p(1)` from `TendstoInDistribution`.

## Main declarations

* Bridges: `isStochasticLittleO_const_one_iff_tendstoInMeasure`,
  `IsStochasticLittleO.tendstoInMeasure`, `isOuterBigO_const_one_iff_isStochBounded`,
  `isStochasticBigO_const_one_iff_isStochBounded`
* Rate normalization: `isOuterLittleO_iff_div`, `isStochasticLittleO_iff_div`,
  `isOuterBigO_iff_div`, `isStochasticBigO_iff_div`
* Linear and product calculus: `IsStochasticLittleO.add`, `IsStochasticBigO.add`,
  `IsStochasticLittleO.neg`, `IsStochasticBigO.neg`, `IsStochasticLittleO.sub`,
  `IsStochasticBigO.sub`, `IsStochasticLittleO.const_smul`, `IsStochasticBigO.const_smul`,
  `IsStochasticLittleO.finset_sum`, `IsStochasticBigO.finset_sum`,
  `IsStochasticLittleO.smul_isStochasticBigO`, `IsStochasticBigO.smul_isStochasticLittleO`,
  `IsStochasticBigO.smul_isStochasticBigO`, `IsStochasticLittleO.smul_isStochasticLittleO`,
  `IsStochasticLittleO.mul_isStochasticBigO`, `IsStochasticBigO.mul_isStochasticBigO`
* Comparison and mapping: `IsStochasticLittleO.of_norm_le`,
  `IsStochasticBigO.of_norm_le`, `IsStochasticLittleO.mono_rate`,
  `IsStochasticBigO.mono_rate`, `tendstoInMeasure_comp_continuousAt`,
  `tendstoInDistribution_isStochasticBigO_one`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bridges to Convergence in Measure and Stochastic Boundedness -/

section Bridges

/-- Unit-rate `IsStochasticLittleO` on a fixed measure space `P₀` is equivalent to measurability
of each `R i` together with `TendstoInMeasure P₀ R l 0`. -/
theorem isStochasticLittleO_const_one_iff_tendstoInMeasure {ι Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P₀ : Measure Ω} {R : ι → Ω → E} :
    IsStochasticLittleO l (fun _ ↦ P₀) R (fun _ ↦ 1) ↔
      (∀ i, Measurable (R i)) ∧ TendstoInMeasure P₀ R l 0 := by
  rw [isStochasticLittleO_iff, isOuterLittleO_one_iff_tendstoInOuterProbZero,
    tendstoInOuterProbZero_def, tendstoInOuterProb_const_iff_tendstoInMeasure]
  rfl

/-- Unit-rate `IsStochasticLittleO` for centered maps `R i ω - c` under a fixed measure `P₀`
implies `TendstoInMeasure P₀ R l (fun _ ↦ c)`. -/
theorem IsStochasticLittleO.tendstoInMeasure {ι Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P₀ : Measure Ω} {R : ι → Ω → E} {c : E}
    (h : IsStochasticLittleO l (fun _ ↦ P₀) (fun i ω ↦ R i ω - c) (fun _ ↦ 1)) :
    TendstoInMeasure P₀ R l (fun _ ↦ c) := by
  have ht := (isStochasticLittleO_const_one_iff_tendstoInMeasure.mp h).2
  intro ε hε
  simpa only [eDist_eq_eNorm_sub, sub_zero, Pi.zero_apply] using ht ε hε

/-- Unit-rate `IsStochasticLittleO` under a fixed measure `P₀` implies
`TendstoInMeasure P₀ R l 0`. -/
theorem IsStochasticLittleO.tendstoInMeasure_zero {ι Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddCommGroup E] [MeasurableSpace E]
    {l : Filter ι} {P₀ : Measure Ω} {R : ι → Ω → E}
    (h : IsStochasticLittleO l (fun _ ↦ P₀) R (fun _ ↦ 1)) :
    TendstoInMeasure P₀ R l 0 :=
  (isStochasticLittleO_const_one_iff_tendstoInMeasure.mp h).2

/-- Sequential unit-rate `IsOuterBigO` on a fixed finite measure space `P₀` is equivalent to
`IsStochBounded P₀ X`. -/
theorem isOuterBigO_const_one_iff_isStochBounded {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsFiniteMeasure P₀] {X : ℕ → Ω → ℝ} :
    IsOuterBigO atTop (fun _ ↦ P₀) X (fun _ ↦ 1) ↔ IsStochBounded P₀ X := by
  rw [isOuterBigO_iff, isStochBounded_iff]
  constructor
  · intro h ε hε
    obtain ⟨M, hM, hev⟩ := h (ε / 2) (half_pos hε)
    refine ⟨M, hM, hev.mono fun n hn ↦ ?_⟩
    rw [show {ω | M < |X n ω|} = {ω | M * |(1 : ℝ)| < ‖X n ω‖} by
      ext ω; simp [Real.norm_eq_abs], measureReal_def]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨M, hM, hev⟩ := h ε hε
    refine ⟨M, hM, hev.mono fun n hn ↦ ?_⟩
    rw [show {ω | M * |(1 : ℝ)| < ‖X n ω‖} = {ω | M < |X n ω|} by
      ext ω; simp [Real.norm_eq_abs], ← ENNReal.ofReal_toReal (measure_ne_top P₀ _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hn.le)

/-- Sequential unit-rate `IsStochasticBigO` on a fixed finite measure space `P₀` is equivalent to
measurability of each `X n` together with `IsStochBounded P₀ X`. -/
theorem isStochasticBigO_const_one_iff_isStochBounded {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsFiniteMeasure P₀] {X : ℕ → Ω → ℝ} :
    IsStochasticBigO atTop (fun _ ↦ P₀) X (fun _ ↦ 1) ↔
      (∀ n, Measurable (X n)) ∧ IsStochBounded P₀ X := by
  rw [isStochasticBigO_iff, isOuterBigO_const_one_iff_isStochBounded]

end Bridges

/-! ### 2. Rate Normalization -/

private lemma set_lt_norm_inv_smul_eq {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (r : Ω → E) (c : ℝ) :
    {ω | c * |(1 : ℝ)| < ‖a⁻¹ • r ω‖} = {ω | c * |a| < ‖r ω‖} := by
  ext ω
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  simp only [Set.mem_ofPred_eq, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
  rw [inv_mul_eq_div, lt_div_iff₀ ha_pos]

section RateNormalization

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} {R : ∀ i, Ω i → E} {a : ι → ℝ}

/-- Rate normalization for `IsOuterLittleO`: when `a i ≠ 0` eventually along `l`,
`R = o_{ℙ^*}(a)` if and only if `(a i)⁻¹ • R i = o_{ℙ^*}(1)`. -/
theorem isOuterLittleO_iff_div (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsOuterLittleO l P R a ↔
      IsOuterLittleO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isOuterLittleO_iff, isOuterLittleO_iff]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' ?_
  filter_upwards [ha] with i hi
  rw [← set_lt_norm_inv_smul_eq hi (R i) ε]

/-- Rate normalization for `IsOuterBigO`: when `a i ≠ 0` eventually along `l`,
`R = O_{ℙ^*}(a)` if and only if `(a i)⁻¹ • R i = O_{ℙ^*}(1)`. -/
theorem isOuterBigO_iff_div (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsOuterBigO l P R a ↔
      IsOuterBigO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isOuterBigO_iff, isOuterBigO_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [ha, h] with i hi hle; rwa [set_lt_norm_inv_smul_eq hi (R i) M]
  · filter_upwards [ha, h] with i hi hle; rwa [← set_lt_norm_inv_smul_eq hi (R i) M]

section MeasurableRateNormalization

variable [MeasurableSpace E] [MeasurableConstSMul ℝ E]

/-- Forward rate normalization for `IsStochasticLittleO`: if `R = o_p(a)` and `a i ≠ 0` eventually
along `l`, then `(a i)⁻¹ • R i = o_p(1)`. -/
theorem IsStochasticLittleO.div (h : IsStochasticLittleO l P R a) (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsStochasticLittleO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) :=
  ⟨fun i ↦ (h.1 i).const_smul (a i)⁻¹, (isOuterLittleO_iff_div ha).mp h.2⟩

/-- Rate normalization for `IsStochasticLittleO` given measurability of each `R i` and
`∀ᶠ i in l, a i ≠ 0`. -/
theorem isStochasticLittleO_iff_div (hR : ∀ i, Measurable (R i)) (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsStochasticLittleO l P R a ↔
      IsStochasticLittleO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isStochasticLittleO_iff, isStochasticLittleO_iff, isOuterLittleO_iff_div ha]
  exact ⟨fun h ↦ ⟨fun i ↦ (hR i).const_smul _, h.2⟩, fun h ↦ ⟨hR, h.2⟩⟩

/-- Rate normalization for `IsStochasticLittleO` without a separate measurability hypothesis when
`a i ≠ 0` everywhere. -/
theorem isStochasticLittleO_iff_div_of_ne_zero (ha : ∀ i, a i ≠ 0) :
    IsStochasticLittleO l P R a ↔
      IsStochasticLittleO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isStochasticLittleO_iff, isStochasticLittleO_iff,
    isOuterLittleO_iff_div (Eventually.of_forall ha)]
  exact and_congr (forall_congr' fun i ↦ (measurable_const_smul_iff₀ (inv_ne_zero (ha i))).symm)
    Iff.rfl

/-- Forward rate normalization for `IsStochasticBigO`: if `R = O_p(a)` and `a i ≠ 0` eventually
along `l`, then `(a i)⁻¹ • R i = O_p(1)`. -/
theorem IsStochasticBigO.div (h : IsStochasticBigO l P R a) (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsStochasticBigO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) :=
  ⟨fun i ↦ (h.1 i).const_smul (a i)⁻¹, (isOuterBigO_iff_div ha).mp h.2⟩

/-- Rate normalization for `IsStochasticBigO` given measurability of each `R i` and
`∀ᶠ i in l, a i ≠ 0`. -/
theorem isStochasticBigO_iff_div (hR : ∀ i, Measurable (R i)) (ha : ∀ᶠ i in l, a i ≠ 0) :
    IsStochasticBigO l P R a ↔
      IsStochasticBigO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isStochasticBigO_iff, isStochasticBigO_iff, isOuterBigO_iff_div ha]
  exact ⟨fun h ↦ ⟨fun i ↦ (hR i).const_smul _, h.2⟩, fun h ↦ ⟨hR, h.2⟩⟩

/-- Rate normalization for `IsStochasticBigO` without a separate measurability hypothesis when
`a i ≠ 0` everywhere. -/
theorem isStochasticBigO_iff_div_of_ne_zero (ha : ∀ i, a i ≠ 0) :
    IsStochasticBigO l P R a ↔
      IsStochasticBigO l P (fun i ω ↦ (a i)⁻¹ • R i ω) (fun _ ↦ 1) := by
  rw [isStochasticBigO_iff, isStochasticBigO_iff,
    isOuterBigO_iff_div (Eventually.of_forall ha)]
  exact and_congr (forall_congr' fun i ↦ (measurable_const_smul_iff₀ (inv_ne_zero (ha i))).symm)
    Iff.rfl

end MeasurableRateNormalization

end RateNormalization

/-! ### 3. Algebraic and Comparison Calculus -/

section LinearAlgebraic

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {E : Type*} [SeminormedAddCommGroup E]

/-- The zero family is `o_{ℙ^*}(a)` along any filter and rate. -/
theorem isOuterLittleO_zero (l : Filter ι) (P : ∀ i, Measure (Ω i)) (a : ι → ℝ) :
    IsOuterLittleO l P (fun _ _ ↦ (0 : E)) a := by
  intro ε hε
  have hempty : ∀ i, {ω : Ω i | ε * |a i| < ‖(0 : E)‖} = ∅ := fun i ↦ by
    ext ω; simp [not_lt.mpr (mul_nonneg hε.le (abs_nonneg (a i)))]
  simp_rw [hempty, measure_empty]
  exact tendsto_const_nhds

/-- The zero family is `O_{ℙ^*}(a)` along any filter and rate. -/
theorem isOuterBigO_zero (l : Filter ι) (P : ∀ i, Measure (Ω i)) (a : ι → ℝ) :
    IsOuterBigO l P (fun _ _ ↦ (0 : E)) a :=
  (isOuterLittleO_zero l P a).isOuterBigO

/-- The zero family is `o_p(a)` along any filter and rate. -/
theorem isStochasticLittleO_zero [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (a : ι → ℝ) :
    IsStochasticLittleO l P (fun _ _ ↦ (0 : E)) a :=
  ⟨fun _ ↦ measurable_const, isOuterLittleO_zero l P a⟩

/-- The zero family is `O_p(a)` along any filter and rate. -/
theorem isStochasticBigO_zero [MeasurableSpace E]
    (l : Filter ι) (P : ∀ i, Measure (Ω i)) (a : ι → ℝ) :
    IsStochasticBigO l P (fun _ _ ↦ (0 : E)) a :=
  ⟨fun _ ↦ measurable_const, isOuterBigO_zero l P a⟩

section Operations

variable {l : Filter ι} {P : ∀ i, Measure (Ω i)} {a : ι → ℝ}

/-- Negation preserves `IsOuterLittleO`. -/
theorem IsOuterLittleO.neg {R : ∀ i, Ω i → E} (h : IsOuterLittleO l P R a) :
    IsOuterLittleO l P (fun i ω ↦ -R i ω) a := by
  intro ε hε; simpa only [norm_neg] using h ε hε

/-- Negation preserves `IsOuterBigO`. -/
theorem IsOuterBigO.neg {R : ∀ i, Ω i → E} (h : IsOuterBigO l P R a) :
    IsOuterBigO l P (fun i ω ↦ -R i ω) a := by
  intro ε hε; simpa only [norm_neg] using h ε hε

/-- Sum of two `IsStochasticLittleO` families at rate `a` is again `o_p(a)`. -/
theorem IsStochasticLittleO.add [MeasurableSpace E] [MeasurableAdd₂ E]
    {R₁ R₂ : ∀ i, Ω i → E} (h₁ : IsStochasticLittleO l P R₁ a)
    (h₂ : IsStochasticLittleO l P R₂ a) :
    IsStochasticLittleO l P (fun i ω ↦ R₁ i ω + R₂ i ω) a :=
  ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), h₁.2.add h₂.2⟩

/-- Sum of two `IsStochasticBigO` families at rate `a` is again `O_p(a)`. -/
theorem IsStochasticBigO.add [MeasurableSpace E] [MeasurableAdd₂ E]
    {R₁ R₂ : ∀ i, Ω i → E} (h₁ : IsStochasticBigO l P R₁ a) (h₂ : IsStochasticBigO l P R₂ a) :
    IsStochasticBigO l P (fun i ω ↦ R₁ i ω + R₂ i ω) a :=
  ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), h₁.2.add h₂.2⟩

/-- Negation preserves `IsStochasticLittleO`. -/
theorem IsStochasticLittleO.neg [MeasurableSpace E] [MeasurableNeg E]
    {R : ∀ i, Ω i → E} (h : IsStochasticLittleO l P R a) :
    IsStochasticLittleO l P (fun i ω ↦ -R i ω) a :=
  ⟨fun i ↦ (h.1 i).neg, h.2.neg⟩

/-- Negation preserves `IsStochasticBigO`. -/
theorem IsStochasticBigO.neg [MeasurableSpace E] [MeasurableNeg E]
    {R : ∀ i, Ω i → E} (h : IsStochasticBigO l P R a) :
    IsStochasticBigO l P (fun i ω ↦ -R i ω) a :=
  ⟨fun i ↦ (h.1 i).neg, h.2.neg⟩

/-- Difference of two `IsStochasticLittleO` families at rate `a` is again `o_p(a)`. -/
theorem IsStochasticLittleO.sub [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {R₁ R₂ : ∀ i, Ω i → E} (h₁ : IsStochasticLittleO l P R₁ a)
    (h₂ : IsStochasticLittleO l P R₂ a) :
    IsStochasticLittleO l P (fun i ω ↦ R₁ i ω - R₂ i ω) a := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Difference of two `IsStochasticBigO` families at rate `a` is again `O_p(a)`. -/
theorem IsStochasticBigO.sub [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {R₁ R₂ : ∀ i, Ω i → E} (h₁ : IsStochasticBigO l P R₁ a) (h₂ : IsStochasticBigO l P R₂ a) :
    IsStochasticBigO l P (fun i ω ↦ R₁ i ω - R₂ i ω) a := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Constant real scalar multiple of an `IsStochasticLittleO` family remains `o_p(a)`. -/
theorem IsStochasticLittleO.const_smul [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E] {R : ∀ i, Ω i → E} (c : ℝ) (h : IsStochasticLittleO l P R a) :
    IsStochasticLittleO l P (fun i ω ↦ c • R i ω) a :=
  ⟨fun i ↦ (h.1 i).const_smul c, h.2.const_smul c⟩

/-- Constant real scalar multiple of an `IsStochasticBigO` family remains `O_p(a)`. -/
theorem IsStochasticBigO.const_smul [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableConstSMul ℝ E] {R : ∀ i, Ω i → E} (c : ℝ) (h : IsStochasticBigO l P R a) :
    IsStochasticBigO l P (fun i ω ↦ c • R i ω) a :=
  ⟨fun i ↦ (h.1 i).const_smul c, h.2.const_smul c⟩

/-- Finite sum of `IsOuterLittleO` families at rate `a` is again `o_{ℙ^*}(a)`. -/
theorem IsOuterLittleO.finset_sum {κ : Type*} (s : Finset κ) {R : κ → ∀ i, Ω i → E}
    (h : ∀ k ∈ s, IsOuterLittleO l P (R k) a) :
    IsOuterLittleO l P (fun i ω ↦ ∑ k ∈ s, R k i ω) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isOuterLittleO_zero l P a
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Finite sum of `IsOuterBigO` families at rate `a` is again `O_{ℙ^*}(a)`. -/
theorem IsOuterBigO.finset_sum {κ : Type*} (s : Finset κ) {R : κ → ∀ i, Ω i → E}
    (h : ∀ k ∈ s, IsOuterBigO l P (R k) a) :
    IsOuterBigO l P (fun i ω ↦ ∑ k ∈ s, R k i ω) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isOuterBigO_zero l P a
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Finite sum of `IsStochasticLittleO` families at rate `a` is again `o_p(a)`. -/
theorem IsStochasticLittleO.finset_sum {κ : Type*} [MeasurableSpace E] [MeasurableAdd₂ E]
    (s : Finset κ) {R : κ → ∀ i, Ω i → E} (h : ∀ k ∈ s, IsStochasticLittleO l P (R k) a) :
    IsStochasticLittleO l P (fun i ω ↦ ∑ k ∈ s, R k i ω) a :=
  ⟨fun i ↦ Finset.measurable_fun_sum s fun k hk ↦ (h k hk).1 i,
    IsOuterLittleO.finset_sum s fun k hk ↦ (h k hk).2⟩

/-- Finite sum of `IsStochasticBigO` families at rate `a` is again `O_p(a)`. -/
theorem IsStochasticBigO.finset_sum {κ : Type*} [MeasurableSpace E] [MeasurableAdd₂ E]
    (s : Finset κ) {R : κ → ∀ i, Ω i → E} (h : ∀ k ∈ s, IsStochasticBigO l P (R k) a) :
    IsStochasticBigO l P (fun i ω ↦ ∑ k ∈ s, R k i ω) a :=
  ⟨fun i ↦ Finset.measurable_fun_sum s fun k hk ↦ (h k hk).1 i,
    IsOuterBigO.finset_sum s fun k hk ↦ (h k hk).2⟩

end Operations

end LinearAlgebraic

section Products

private lemma ennreal_pos_le {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
  by_cases htop : η = ⊤
  · exact ⟨1, one_pos, htop ▸ le_top⟩
  · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

private lemma ennreal_pos_split {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r + ENNReal.ofReal r ≤ η := by
  obtain ⟨r, hr, hle⟩ := ennreal_pos_le hη
  refine ⟨r / 2, half_pos hr, ?_⟩
  rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
  exact hle

private lemma set_mul_norm_smul_subset {Ω E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Ω → ℝ} {Y : Ω → E} {a b c d : ℝ} (hc : 0 ≤ c) :
    {ω | (c * d) * |a * b| < ‖X ω • Y ω‖} ⊆
      {ω | c * |a| < ‖X ω‖} ∪ {ω | d * |b| < ‖Y ω‖} := by
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
  have hprod : ‖X ω • Y ω‖ ≤ (c * d) * |a * b| := by
    rw [norm_smul]
    calc ‖X ω‖ * ‖Y ω‖
        ≤ (c * |a|) * (d * |b|) :=
          mul_le_mul hnot.1 hnot.2 (norm_nonneg _) (mul_nonneg hc (abs_nonneg a))
      _ = (c * d) * |a * b| := by rw [abs_mul]; ring
  exact not_lt_of_ge hprod hω

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℝ} {Y : ∀ i, Ω i → E} {a b : ι → ℝ}

/-- Scalar-vector product rule `o_{ℙ^*}(a) • O_{ℙ^*}(b) = o_{ℙ^*}(a * b)`. -/
theorem IsOuterLittleO.smul_isOuterBigO (hX : IsOuterLittleO l P X a)
    (hY : IsOuterBigO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η₁, hη₁_pos, hη_le⟩ := ennreal_pos_split hη
  obtain ⟨M, hM_pos, hev_Y⟩ := hY η₁ hη₁_pos
  have hev_X : ∀ᶠ i in l, P i {ω | (ε / M) * |a i| < ‖X i ω‖} ≤ ENNReal.ofReal η₁ :=
    ((hX (ε / M) (div_pos hε hM_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη₁_pos))).mono fun _ hi ↦ hi.le
  refine (hev_X.and hev_Y).mono fun i ⟨hiX, hiY⟩ ↦ ?_
  have hsub : {ω | ε * |a i * b i| < ‖X i ω • Y i ω‖} ⊆
      {ω | (ε / M) * |a i| < ‖X i ω‖} ∪ {ω | M * |b i| < ‖Y i ω‖} := by
    simpa only [div_mul_cancel₀ ε hM_pos.ne'] using set_mul_norm_smul_subset (X := X i)
      (Y := Y i) (a := a i) (b := b i) (d := M) (div_pos hε hM_pos).le
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hiX hiY).trans hη_le)

/-- Scalar-vector product rule `O_{ℙ^*}(a) • o_{ℙ^*}(b) = o_{ℙ^*}(a * b)`. -/
theorem IsOuterBigO.smul_isOuterLittleO (hX : IsOuterBigO l P X a)
    (hY : IsOuterLittleO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η₁, hη₁_pos, hη_le⟩ := ennreal_pos_split hη
  obtain ⟨M, hM_pos, hev_X⟩ := hX η₁ hη₁_pos
  have hev_Y : ∀ᶠ i in l, P i {ω | (ε / M) * |b i| < ‖Y i ω‖} ≤ ENNReal.ofReal η₁ :=
    ((hY (ε / M) (div_pos hε hM_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη₁_pos))).mono fun _ hi ↦ hi.le
  refine (hev_X.and hev_Y).mono fun i ⟨hiX, hiY⟩ ↦ ?_
  have hsub : {ω | ε * |a i * b i| < ‖X i ω • Y i ω‖} ⊆
      {ω | M * |a i| < ‖X i ω‖} ∪ {ω | (ε / M) * |b i| < ‖Y i ω‖} := by
    simpa only [mul_div_cancel₀ ε hM_pos.ne'] using set_mul_norm_smul_subset (X := X i)
      (Y := Y i) (a := a i) (b := b i) (d := ε / M) hM_pos.le
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hiX hiY).trans hη_le)

/-- Scalar-vector product rule `O_{ℙ^*}(a) • O_{ℙ^*}(b) = O_{ℙ^*}(a * b)`. -/
theorem IsOuterBigO.smul_isOuterBigO (hX : IsOuterBigO l P X a) (hY : IsOuterBigO l P Y b) :
    IsOuterBigO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) := by
  intro ε hε
  obtain ⟨M₁, hM₁_pos, hev_X⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂_pos, hev_Y⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁_pos hM₂_pos, (hev_X.and hev_Y).mono fun i ⟨hiX, hiY⟩ ↦ ?_⟩
  have hsub := set_mul_norm_smul_subset (X := X i) (Y := Y i)
    (a := a i) (b := b i) (d := M₂) hM₁_pos.le
  calc P i {ω | (M₁ * M₂) * |a i * b i| < ‖X i ω • Y i ω‖}
      ≤ P i {ω | M₁ * |a i| < ‖X i ω‖} + P i {ω | M₂ * |b i| < ‖Y i ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hiX hiY
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Scalar-vector product rule `o_{ℙ^*}(a) • o_{ℙ^*}(b) = o_{ℙ^*}(a * b)`. -/
theorem IsOuterLittleO.smul_isOuterLittleO (hX : IsOuterLittleO l P X a)
    (hY : IsOuterLittleO l P Y b) :
    IsOuterLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) :=
  hX.smul_isOuterBigO hY.isOuterBigO

section MeasurableProducts

variable [MeasurableSpace E] [MeasurableSMul₂ ℝ E]

/-- Scalar-vector product rule `o_p(a) • O_p(b) = o_p(a * b)`. -/
theorem IsStochasticLittleO.smul_isStochasticBigO (hX : IsStochasticLittleO l P X a)
    (hY : IsStochasticBigO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).smul (hY.1 i), hX.2.smul_isOuterBigO hY.2⟩

/-- Scalar-vector product rule `O_p(a) • o_p(b) = o_p(a * b)`. -/
theorem IsStochasticBigO.smul_isStochasticLittleO (hX : IsStochasticBigO l P X a)
    (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).smul (hY.1 i), hX.2.smul_isOuterLittleO hY.2⟩

/-- Scalar-vector product rule `O_p(a) • O_p(b) = O_p(a * b)`. -/
theorem IsStochasticBigO.smul_isStochasticBigO (hX : IsStochasticBigO l P X a)
    (hY : IsStochasticBigO l P Y b) :
    IsStochasticBigO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).smul (hY.1 i), hX.2.smul_isOuterBigO hY.2⟩

/-- Scalar-vector product rule `o_p(a) • o_p(b) = o_p(a * b)`. -/
theorem IsStochasticLittleO.smul_isStochasticLittleO (hX : IsStochasticLittleO l P X a)
    (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω • Y i ω) (fun i ↦ a i * b i) :=
  ⟨fun i ↦ (hX.1 i).smul (hY.1 i), hX.2.smul_isOuterLittleO hY.2⟩

end MeasurableProducts

section RealMulProducts

variable {X Y : ∀ i, Ω i → ℝ}

/-- Real scalar product rule `o_p(a) * O_p(b) = o_p(a * b)`. -/
theorem IsStochasticLittleO.mul_isStochasticBigO (hX : IsStochasticLittleO l P X a)
    (hY : IsStochasticBigO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  hX.smul_isStochasticBigO hY

/-- Real scalar product rule `O_p(a) * o_p(b) = o_p(a * b)`. -/
theorem IsStochasticBigO.mul_isStochasticLittleO (hX : IsStochasticBigO l P X a)
    (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  hX.smul_isStochasticLittleO hY

/-- Real scalar product rule `O_p(a) * O_p(b) = O_p(a * b)`. -/
theorem IsStochasticBigO.mul_isStochasticBigO (hX : IsStochasticBigO l P X a)
    (hY : IsStochasticBigO l P Y b) :
    IsStochasticBigO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  hX.smul_isStochasticBigO hY

/-- Real scalar product rule `o_p(a) * o_p(b) = o_p(a * b)`. -/
theorem IsStochasticLittleO.mul_isStochasticLittleO (hX : IsStochasticLittleO l P X a)
    (hY : IsStochasticLittleO l P Y b) :
    IsStochasticLittleO l P (fun i ω ↦ X i ω * Y i ω) (fun i ↦ a i * b i) :=
  hX.smul_isStochasticLittleO hY

end RealMulProducts

end Products

section Comparison

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {P : ∀ i, Measure (Ω i)}

section NormDomination

variable {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  {R₁ : ∀ i, Ω i → E₁} {R₂ : ∀ i, Ω i → E₂} {a : ι → ℝ}

/-- Eventual pointwise norm domination transfers `IsOuterLittleO`. -/
theorem IsOuterLittleO.of_norm_le (h : IsOuterLittleO l P R₂ a)
    (hle : ∀ᶠ i in l, ∀ ω, ‖R₁ i ω‖ ≤ ‖R₂ i ω‖) : IsOuterLittleO l P R₁ a := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hle] with i hi
  exact measure_mono fun ω hω ↦ lt_of_lt_of_le hω (hi ω)

/-- Eventual pointwise norm domination transfers `IsOuterBigO`. -/
theorem IsOuterBigO.of_norm_le (h : IsOuterBigO l P R₂ a)
    (hle : ∀ᶠ i in l, ∀ ω, ‖R₁ i ω‖ ≤ ‖R₂ i ω‖) : IsOuterBigO l P R₁ a := by
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hle, hev] with i hi hP
  exact (measure_mono fun ω hω ↦ lt_of_lt_of_le hω (hi ω)).trans hP

/-- Eventual pointwise norm domination transfers `IsStochasticLittleO` given measurability
of the dominated family `R₁`. -/
theorem IsStochasticLittleO.of_norm_le [MeasurableSpace E₁] [MeasurableSpace E₂]
    (h : IsStochasticLittleO l P R₂ a) (hR₁ : ∀ i, Measurable (R₁ i))
    (hle : ∀ᶠ i in l, ∀ ω, ‖R₁ i ω‖ ≤ ‖R₂ i ω‖) : IsStochasticLittleO l P R₁ a :=
  ⟨hR₁, h.2.of_norm_le hle⟩

/-- Eventual pointwise norm domination transfers `IsStochasticBigO` given measurability
of the dominated family `R₁`. -/
theorem IsStochasticBigO.of_norm_le [MeasurableSpace E₁] [MeasurableSpace E₂]
    (h : IsStochasticBigO l P R₂ a) (hR₁ : ∀ i, Measurable (R₁ i))
    (hle : ∀ᶠ i in l, ∀ ω, ‖R₁ i ω‖ ≤ ‖R₂ i ω‖) : IsStochasticBigO l P R₁ a :=
  ⟨hR₁, h.2.of_norm_le hle⟩

end NormDomination

section RateComparison

variable {E : Type*} [SeminormedAddCommGroup E] {R : ∀ i, Ω i → E} {a b : ι → ℝ}

/-- Monotonicity of rates for `IsOuterLittleO`: `|a i| ≤ |b i|` eventually along `l` transfers
`o_{ℙ^*}(a)` to `o_{ℙ^*}(b)`. -/
theorem IsOuterLittleO.mono_rate (h : IsOuterLittleO l P R a) (hab : ∀ᶠ i in l, |a i| ≤ |b i|) :
    IsOuterLittleO l P R b := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hε)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hab] with i hi
  exact measure_mono fun ω hω ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hε.le) hω

/-- Monotonicity of rates for `IsOuterBigO`: `|a i| ≤ |b i|` eventually along `l` transfers
`O_{ℙ^*}(a)` to `O_{ℙ^*}(b)`. -/
theorem IsOuterBigO.mono_rate (h : IsOuterBigO l P R a) (hab : ∀ᶠ i in l, |a i| ≤ |b i|) :
    IsOuterBigO l P R b := by
  intro ε hε
  obtain ⟨M, hM, hev⟩ := h ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hab, hev] with i hi hP
  exact (measure_mono fun ω hω ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hM.le) hω).trans hP

/-- Monotonicity of rates for `IsStochasticLittleO`: `|a i| ≤ |b i|` eventually along `l`
transfers `o_p(a)` to `o_p(b)`. -/
theorem IsStochasticLittleO.mono_rate [MeasurableSpace E] (h : IsStochasticLittleO l P R a)
    (hab : ∀ᶠ i in l, |a i| ≤ |b i|) : IsStochasticLittleO l P R b :=
  ⟨h.1, h.2.mono_rate hab⟩

/-- Monotonicity of rates for `IsStochasticBigO`: `|a i| ≤ |b i|` eventually along `l`
transfers `O_p(a)` to `O_p(b)`. -/
theorem IsStochasticBigO.mono_rate [MeasurableSpace E] (h : IsStochasticBigO l P R a)
    (hab : ∀ᶠ i in l, |a i| ≤ |b i|) : IsStochasticBigO l P R b :=
  ⟨h.1, h.2.mono_rate hab⟩

/-- Composition rule `O_{ℙ^*}(O(b)) = O_{ℙ^*}(b)`. -/
theorem IsOuterBigO.trans_isBigO (h : IsOuterBigO l P R a) (hab : Asymptotics.IsBigO l a b) :
    IsOuterBigO l P R b := by
  obtain ⟨c, hc_pos, hcb⟩ := Asymptotics.isBigO_iff'.mp hab
  intro ε hε
  obtain ⟨M, hM_pos, hev⟩ := h ε hε
  refine ⟨M * c, mul_pos hM_pos hc_pos, ?_⟩
  filter_upwards [hcb, hev] with i hic hP
  have hic' : |a i| ≤ c * |b i| := by simpa [Real.norm_eq_abs] using hic
  calc P i {ω | (M * c) * |b i| < ‖R i ω‖}
      ≤ P i {ω | M * |a i| < ‖R i ω‖} := measure_mono fun ω hω ↦
        lt_of_le_of_lt
          ((mul_le_mul_of_nonneg_left hic' hM_pos.le).trans_eq (mul_assoc M c |b i|).symm) hω
    _ ≤ ENNReal.ofReal ε := hP

/-- Composition rule `o_{ℙ^*}(O(b)) = o_{ℙ^*}(b)`. -/
theorem IsOuterLittleO.trans_isBigO (h : IsOuterLittleO l P R a)
    (hab : Asymptotics.IsBigO l a b) : IsOuterLittleO l P R b := by
  obtain ⟨c, hc_pos, hcb⟩ := Asymptotics.isBigO_iff'.mp hab
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h (ε / c) (div_pos hε hc_pos)) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hcb] with i hic
  have hic' : |a i| ≤ c * |b i| := by simpa [Real.norm_eq_abs] using hic
  refine measure_mono fun ω (hω : ε * |b i| < ‖R i ω‖) ↦ lt_of_le_of_lt ?_ hω
  calc (ε / c) * |a i| ≤ (ε / c) * (c * |b i|) :=
        mul_le_mul_of_nonneg_left hic' (div_pos hε hc_pos).le
    _ = ε * |b i| := by rw [← mul_assoc, div_mul_cancel₀ ε hc_pos.ne']

/-- Composition rule `O_{ℙ^*}(o(b)) = o_{ℙ^*}(b)`. -/
theorem IsOuterBigO.trans_isLittleO (h : IsOuterBigO l P R a)
    (hab : Asymptotics.IsLittleO l a b) : IsOuterLittleO l P R b := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨η₁, hη₁_pos, hη_le⟩ := ennreal_pos_le hη
  obtain ⟨M, hM_pos, hev⟩ := h η₁ hη₁_pos
  filter_upwards [hab.def (div_pos hε hM_pos), hev] with i hic hP
  have hic' : |a i| ≤ (ε / M) * |b i| := by simpa [Real.norm_eq_abs] using hic
  have hmul : M * |a i| ≤ ε * |b i| := by
    calc M * |a i| ≤ M * ((ε / M) * |b i|) := mul_le_mul_of_nonneg_left hic' hM_pos.le
      _ = ε * |b i| := by rw [← mul_assoc, mul_div_cancel₀ ε hM_pos.ne']
  exact (measure_mono fun ω hω ↦ lt_of_le_of_lt hmul hω).trans (hP.trans hη_le)

/-- Composition rule `O_p(O(b)) = O_p(b)`. -/
theorem IsStochasticBigO.trans_isBigO [MeasurableSpace E] (h : IsStochasticBigO l P R a)
    (hab : Asymptotics.IsBigO l a b) : IsStochasticBigO l P R b :=
  ⟨h.1, h.2.trans_isBigO hab⟩

/-- Composition rule `o_p(O(b)) = o_p(b)`. -/
theorem IsStochasticLittleO.trans_isBigO [MeasurableSpace E] (h : IsStochasticLittleO l P R a)
    (hab : Asymptotics.IsBigO l a b) : IsStochasticLittleO l P R b :=
  ⟨h.1, h.2.trans_isBigO hab⟩

/-- Composition rule `O_p(o(b)) = o_p(b)`. -/
theorem IsStochasticBigO.trans_isLittleO [MeasurableSpace E] (h : IsStochasticBigO l P R a)
    (hab : Asymptotics.IsLittleO l a b) : IsStochasticLittleO l P R b :=
  ⟨h.1, h.2.trans_isLittleO hab⟩

end RateComparison

end Comparison

/-! ### 4. Continuous Mapping in Probability and Weak-Convergence Boundedness -/

section ContinuousAndWeakConvergence

/-- **Continuous mapping in probability at a point**: if `X` converges in measure to a constant
`c` along `l` under `P₀` and `f : E → F` is continuous at `c`, then `fun i ω ↦ f (X i ω)`
converges in measure to `fun _ ↦ f c` along `l` under `P₀`. -/
theorem tendstoInMeasure_comp_continuousAt {ι Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {P₀ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {c : E} {f : E → F}
    (hX : TendstoInMeasure P₀ X l (fun _ ↦ c)) (hf : ContinuousAt f c) :
    TendstoInMeasure P₀ (fun i ω ↦ f (X i ω)) l (fun _ ↦ f c) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := EMetric.continuousAt_iff.mp hf ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ_pos)
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  by_contra hlt
  exact not_le_of_gt (hδ (not_le.mp hlt)) hω

/-- Convergence in distribution in a normed Borel space implies outer unit-rate stochastic
boundedness `O_{ℙ^*}(1)`. -/
theorem tendstoInDistribution_isOuterBigO_one {ι E Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P') :
    IsOuterBigO l P X (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨K, hK_ge, hev⟩ := hXZ.exists_eventually_measureReal_norm_ge_lt hε
  refine ⟨K, lt_of_lt_of_le zero_lt_one hK_ge, hev.mono fun i hi ↦ ?_⟩
  have hsub : {ω | K * |(1 : ℝ)| < ‖X i ω‖} ⊆ {ω | K ≤ ‖X i ω‖} :=
    fun ω (hω : K * |(1 : ℝ)| < ‖X i ω‖) ↦
      le_of_lt (by simpa only [abs_one, mul_one] using hω)
  calc P i {ω | K * |(1 : ℝ)| < ‖X i ω‖}
      ≤ P i {ω | K ≤ ‖X i ω‖} := measure_mono hsub
    _ = ENNReal.ofReal ((P i).real {ω | K ≤ ‖X i ω‖}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P i) _)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hi.le

/-- Convergence in distribution of measurable random elements in a normed Borel space implies
unit-rate stochastic boundedness `O_p(1)`. -/
theorem tendstoInDistribution_isStochasticBigO_one {ι E Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {X : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hX : ∀ i, Measurable (X i)) (hXZ : TendstoInDistribution X l Z P P') :
    IsStochasticBigO l P X (fun _ ↦ 1) :=
  ⟨hX, tendstoInDistribution_isOuterBigO_one hXZ⟩

end ContinuousAndWeakConvergence

end ProbabilityTheory
