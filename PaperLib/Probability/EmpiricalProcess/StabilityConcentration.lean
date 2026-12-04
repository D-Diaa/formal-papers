module

public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# High-Probability Generalization Bounds for Uniformly Stable Algorithms

This module establishes the high-probability exponential generalization inequalities of Bousquet
and Elisseeff (2002) and Kutin and Niyogi (2002) for uniformly replacement-stable learning
algorithms over finite i.i.d. product samples, under standard Lean axioms.

Combining the deterministic coordinate-sensitivity bound `2γ + L / |ι|` and the expected
generalization bound `|𝔼[gen(S)]| ≤ γ` from
`PaperLib.Probability.EmpiricalProcess.UniformStability` with McDiarmid's concentration
inequality from `PaperLib.Probability.Concentration.BoundedDifferences`, we obtain both the
sharp stability-concentration tail bound with threshold
`γ + (2|ι|γ + L) √(log(1/δ) / (2|ι|))` and the standard Bousquet--Elisseeff / Kutin--Niyogi form
with threshold `2γ + (4|ι|γ + L) √(log(1/δ) / (2|ι|))`, together with the `γ = 0` constant-rule
specialization.

## Main declarations

- `ProbabilityTheory.hasBoundedDifferences_generalizationError`: uniform bounded-differences
  property of `generalizationError P ℓ A` with constant coordinate bound `2γ + L / |ι|`.
- `ProbabilityTheory.IsUniformlyStable.measureReal_generalizationError_gt_le`,
  `ProbabilityTheory.IsUniformlyStable.measureReal_generalizationError_le`: sharp
  high-probability generalization bounds at confidence level `1 - δ` (`0 < δ ≤ 1`).
- `ProbabilityTheory.IsUniformlyStable.measureReal_generalizationError_gt_bousquet_le`,
  `ProbabilityTheory.IsUniformlyStable.measureReal_generalizationError_le_bousquet`:
  Bousquet--Elisseeff / Kutin--Niyogi high-probability generalization inequalities.
- `ProbabilityTheory.IsUniformlyStable.measureReal_populationRisk_le_empiricalRisk_add`,
  `ProbabilityTheory.IsUniformlyStable.measureReal_populationRisk_le_empiricalRisk_add_bousquet`:
  explicit population-versus-empirical risk excess corollaries.
- `ProbabilityTheory.measureReal_generalizationError_const_le`: Hoeffding-type `γ = 0` base case
  for a constant learning rule.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### Bounded Differences and Sharp Stability Concentration -/

section StabilityConcentration

/-- Under $\gamma$-uniform stability and $[0, L]$-valued loss, `generalizationError P ℓ A` has
coordinatewise bounded differences with constant `2 * γ + L / (Fintype.card ι : ℝ)`. -/
theorem hasBoundedDifferences_generalizationError {ι H Z : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) :
    HasBoundedDifferences (generalizationError P ℓ A)
      (fun _ ↦ 2 * γ + L / (Fintype.card ι : ℝ)) :=
  hasBoundedDifferences_iff.mpr fun _ _ _ hs ↦
    abs_generalizationError_sub_le P hstab hmeas h0 hL _ hs

private lemma generalizationError_eq_zero_of_zero_bounds {ι H Z : Type*} [Fintype ι]
    [MeasurableSpace Z] (P : Measure Z) {ℓ : H → Z → ℝ} (A : (ι → Z) → H)
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL0 : ∀ h z, ℓ h z ≤ 0) (s : ι → Z) :
    generalizationError P ℓ A s = 0 := by
  have hℓ : ∀ h z, ℓ h z = 0 := fun h z ↦ le_antisymm (hL0 h z) (h0 h z)
  simp [generalizationError_apply, populationRisk_apply, empiricalRisk_apply, hℓ]

/-- **Sharp high-probability tail bound for uniformly stable algorithms.** Under
$\gamma$-uniform stability and $[0, L]$-valued loss, for $\delta \in (0, 1]$, the probability
that `generalizationError P ℓ A s` strictly exceeds
`γ + (2 * |ι| * γ + L) * √(log (1 / δ) / (2 * |ι|))` is at most `δ`. -/
theorem IsUniformlyStable.measureReal_generalizationError_gt_le {ι H Z : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : ι ↦ P).real
        {s | γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
            Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
          generalizationError P ℓ A s} ≤ δ := by
  have : Nonempty Z := nonempty_of_isProbabilityMeasure P
  let z₀ : Z := Classical.arbitrary Z
  have hγ : 0 ≤ γ := hstab.nonneg
  have hL0 : 0 ≤ L := (h0 (A (fun _ ↦ z₀)) z₀).trans (hL (A (fun _ ↦ z₀)) z₀)
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set S : ℝ := 2 * n * γ + L
  have hS0 : 0 ≤ S := by positivity
  by_cases hS : S = 0
  · have hL_eq : L = 0 := by
      have h2nγ : 0 ≤ 2 * n * γ := by positivity
      linarith
    have hγ_eq : γ = 0 := by nlinarith
    have hgen0 : ∀ s, generalizationError P ℓ A s = 0 := fun s ↦
      generalizationError_eq_zero_of_zero_bounds P A h0 (fun h z ↦ hL_eq ▸ hL h z) s
    have hempty : {s : ι → Z | γ + S * Real.sqrt (Real.log (1 / δ) / (2 * n)) <
        generalizationError P ℓ A s} = ∅ := by
      ext s
      rw [Set.mem_ofPred_eq, hγ_eq, hS, hgen0 s]
      simp [Set.mem_empty_iff_false]
    rw [hempty, measureReal_empty]
    exact hδ0.le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    set r : ℝ := Real.log (1 / δ) / (2 * n)
    have hr : 0 ≤ r :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr hδ1)) (by positivity)
    set ε : ℝ := S * Real.sqrt r
    have hε : 0 ≤ ε := mul_nonneg hS0 (Real.sqrt_nonneg _)
    have hbd := hasBoundedDifferences_generalizationError P hstab hmeas h0 hL
    have htail := hbd.measureReal_sub_integral_ge_le (fun _ ↦ P)
      (measurable_generalizationError P hmeas) hε
    have hbdd : ∀ h z, |ℓ h z| ≤ L := fun h z ↦
      abs_le.mpr ⟨by linarith [h0 h z, hL h z], hL h z⟩
    have hint_le :
        ∫ y, generalizationError P ℓ A y ∂Measure.pi (fun _ : ι ↦ P) ≤ γ :=
      (le_abs_self _).trans (abs_integral_generalizationError_pi_le P hstab hmeas hbdd)
    have hsub : {s : ι → Z | γ + ε < generalizationError P ℓ A s} ⊆
        {s : ι → Z | ε ≤ generalizationError P ℓ A s -
          ∫ y, generalizationError P ℓ A y ∂Measure.pi (fun _ : ι ↦ P)} := by
      intro s hs
      rw [Set.mem_ofPred_eq] at hs ⊢
      linarith
    refine ((measureReal_mono hsub).trans htail).trans_eq ?_
    have hsum : (∑ _ : ι, (2 * γ + L / n) ^ 2) = S ^ 2 / n := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (2 * γ + L / n) ^ 2 = S ^ 2 / n
      dsimp only [S]
      field_simp [hn.ne']
    have hεsq : ε ^ 2 = S ^ 2 * r := by
      dsimp only [ε]
      rw [mul_pow, Real.sq_sqrt hr]
    rw [hsum, hεsq]
    have hexp_arg : -2 * (S ^ 2 * r) / (S ^ 2 / n) = Real.log δ := by
      dsimp only [r]
      rw [one_div, Real.log_inv]
      field_simp [hS_pos.ne', hn.ne']
    rw [hexp_arg, Real.exp_log hδ0]

/-- **Sharp high-probability generalization bound for uniformly stable algorithms.** With
probability at least `1 - δ` under `Measure.pi (fun _ : ι ↦ P)` (`0 < δ ≤ 1`),
`generalizationError P ℓ A s ≤ γ + (2 * |ι| * γ + L) * √(log (1 / δ) / (2 * |ι|))`. -/
theorem IsUniformlyStable.measureReal_generalizationError_le {ι H Z : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real
      {s | generalizationError P ℓ A s ≤
        γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := by
  let t : ℝ := γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
    Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))
  have hcomp : {s : ι → Z | generalizationError P ℓ A s ≤ t} =
      {s : ι → Z | t < generalizationError P ℓ A s}ᶜ := by
    ext s
    simp [not_lt]
  have hm : MeasurableSet {s : ι → Z | t < generalizationError P ℓ A s} :=
    measurableSet_lt measurable_const (measurable_generalizationError P hmeas)
  rw [hcomp, measureReal_compl hm, probReal_univ]
  linarith [IsUniformlyStable.measureReal_generalizationError_gt_le P hstab hmeas h0 hL hδ0 hδ1]

/-! ### Bousquet--Elisseeff / Kutin--Niyogi Form and Risk Corollaries -/

private lemma sharp_threshold_le_bousquet_threshold {ι Z : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {H : Type*} {ℓ : H → Z → ℝ}
    {A : (ι → Z) → H} {γ : ℝ} (hstab : IsUniformlyStable ℓ A γ) (L δ : ℝ) :
    γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
        Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) ≤
      2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
        Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) := by
  have : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hγ : 0 ≤ γ := hstab.nonneg
  have _hr : 0 ≤ Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) :=
    Real.sqrt_nonneg _
  have _hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have _hdiff :
      (2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))) -
        (γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))) =
        γ + 2 * (Fintype.card ι : ℝ) * γ *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) := by ring
  have hnonneg : 0 ≤ γ + 2 * (Fintype.card ι : ℝ) * γ *
      Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) := by positivity
  linarith

/-- **Bousquet--Elisseeff / Kutin--Niyogi tail bound for uniformly stable algorithms.** Under
$\gamma$-uniform stability and $[0, L]$-valued loss, for every $\delta \in (0, 1]$, the tail event
`2 * γ + (4 * |ι| * γ + L) * √(log (1 / δ) / (2 * |ι|)) < generalizationError P ℓ A s` has
probability at most `δ`. -/
theorem IsUniformlyStable.measureReal_generalizationError_gt_bousquet_le {ι H Z : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : ι ↦ P).real
        {s | 2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
            Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
          generalizationError P ℓ A s} ≤ δ := by
  have hle := sharp_threshold_le_bousquet_threshold P hstab L δ
  have hsub : {s : ι → Z | 2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
        Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
        generalizationError P ℓ A s} ⊆
      {s : ι → Z | γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
        Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ))) <
        generalizationError P ℓ A s} := fun _ hs ↦ lt_of_le_of_lt hle hs
  exact (measureReal_mono hsub).trans
    (IsUniformlyStable.measureReal_generalizationError_gt_le P hstab hmeas h0 hL hδ0 hδ1)

/-- **Bousquet--Elisseeff / Kutin--Niyogi high-probability generalization bound.** With
probability at least `1 - δ` under `Measure.pi (fun _ : ι ↦ P)` (`0 < δ ≤ 1`),
`generalizationError P ℓ A s ≤ 2 * γ + (4 * |ι| * γ + L) * √(log (1 / δ) / (2 * |ι|))`. -/
theorem IsUniformlyStable.measureReal_generalizationError_le_bousquet {ι H Z : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real
      {s | generalizationError P ℓ A s ≤
        2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := by
  have hle := sharp_threshold_le_bousquet_threshold P hstab L δ
  have hsub : {s : ι → Z | generalizationError P ℓ A s ≤
        γ + (2 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} ⊆
      {s : ι → Z | generalizationError P ℓ A s ≤
        2 * γ + (4 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := fun _ hs ↦ le_trans hs hle
  exact (IsUniformlyStable.measureReal_generalizationError_le P hstab hmeas h0 hL hδ0 hδ1).trans
    (measureReal_mono hsub)

/-- Explicit population-versus-empirical risk corollary of the sharp stability generalization
inequality: with probability at least `1 - δ`,
`populationRisk P ℓ (A s) ≤ empiricalRisk ℓ (A s) s + γ + (2 * |ι| * γ + L) * √(...)`. -/
theorem IsUniformlyStable.measureReal_populationRisk_le_empiricalRisk_add {ι H Z : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real
      {s | populationRisk P ℓ (A s) ≤ empiricalRisk ℓ (A s) s + γ +
        (2 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := by
  refine (IsUniformlyStable.measureReal_generalizationError_le P
      hstab hmeas h0 hL hδ0 hδ1).trans_eq ?_
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, generalizationError_apply]
  constructor <;> intro h <;> linarith

/-- Explicit population-versus-empirical risk corollary of the Bousquet--Elisseeff / Kutin--Niyogi
stability generalization inequality. -/
theorem IsUniformlyStable.measureReal_populationRisk_le_empiricalRisk_add_bousquet {ι H Z : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {ℓ : H → Z → ℝ} {A : (ι → Z) → H} {γ L : ℝ} (hstab : IsUniformlyStable ℓ A γ)
    (hmeas : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ (A s) z))
    (h0 : ∀ h z, 0 ≤ ℓ h z) (hL : ∀ h z, ℓ h z ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real
      {s | populationRisk P ℓ (A s) ≤ empiricalRisk ℓ (A s) s + 2 * γ +
        (4 * (Fintype.card ι : ℝ) * γ + L) *
          Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := by
  refine (IsUniformlyStable.measureReal_generalizationError_le_bousquet P
      hstab hmeas h0 hL hδ0 hδ1).trans_eq ?_
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, generalizationError_apply]
  constructor <;> intro h <;> linarith

end StabilityConcentration

/-! ### Constant-Rule Base Case -/

section ConstantRule

/-- **Constant-rule base case (`γ = 0`).** For a fixed hypothesis `h₀ : H` with measurable
`[0, L]`-valued loss `ℓ h₀`, the constant rule `fun _ ↦ h₀` is `0`-uniformly stable and
satisfies `generalizationError P ℓ (fun _ ↦ h₀) s ≤ L * √(log (1 / δ) / (2 * |ι|))` with
probability at least `1 - δ`. -/
theorem measureReal_generalizationError_const_le {ι H Z : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {ℓ : H → Z → ℝ} (h₀ : H)
    (hmeas : Measurable (ℓ h₀)) {L : ℝ} (h0 : ∀ z, 0 ≤ ℓ h₀ z) (hL : ∀ z, ℓ h₀ z ≤ L)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : ι ↦ P).real
      {s | generalizationError P ℓ (fun _ ↦ h₀) s ≤
        L * Real.sqrt (Real.log (1 / δ) / (2 * (Fintype.card ι : ℝ)))} := by
  let ℓ' : Unit → Z → ℝ := fun _ z ↦ ℓ h₀ z
  let A' : (ι → Z) → Unit := fun _ ↦ ()
  have hstab : IsUniformlyStable ℓ' A' 0 := isUniformlyStable_const ℓ' ()
  have hmeas' : Measurable (Function.uncurry fun (s : ι → Z) (z : Z) ↦ ℓ' (A' s) z) :=
    hmeas.comp measurable_snd
  have hres := IsUniformlyStable.measureReal_generalizationError_le
    P hstab hmeas' (fun _ ↦ h0) (fun _ ↦ hL) hδ0 hδ1
  have heq : ∀ s : ι → Z,
      generalizationError P ℓ' A' s = generalizationError P ℓ (fun _ ↦ h₀) s := fun s ↦ by
    simp [generalizationError_apply, populationRisk_apply, empiricalRisk_apply, ℓ', A']
  simp only [heq, mul_zero, zero_add] at hres
  exact hres

end ConstantRule

end ProbabilityTheory
