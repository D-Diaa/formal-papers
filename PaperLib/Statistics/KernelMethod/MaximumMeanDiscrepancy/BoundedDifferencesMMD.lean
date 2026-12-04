/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Probability.Concentration.EfronStein

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.BoundedDifferences
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Azuma

/-!
# Bounded Differences, Efron–Stein Variance, Doob-Exposure McDiarmid, and Kolmogorov Helpers

This module provides self-contained concentration inequalities and Kolmogorov feature helpers used
across kernel Maximum Mean Discrepancy (MMD) theory under standard Lean axioms (`0` `sorry`,
`0` custom axioms), pairing 1-to-1:

1. **Coordinatewise bounded differences (`PaperLib.ProbabilityTheory.HasBoundedDifferencesMMD`)**:
   coordinate oscillation predicate, global oscillation bounds, `Lᵖ` membership, and an
   Efron–Stein variance inequality via `TauCeti.Probability.efronStein`.
2. **Doob-exposure McDiarmid (`PaperLib.ProbabilityTheory.mcdiarmid_pi_ge_of_boundedDifferences`)**:
   coordinate-prefix filtration, Doob exposure martingale, conditional Hoeffding MGF bound via
   `TauCeti.Probability.Moments.Azuma`, and finite-product McDiarmid tail bound.
3. **Sample Kolmogorov feature means and product-measure integration**:
   `PaperLib.ProbabilityTheory.sampleFeatureMean`, Kolmogorov diagonal bounds, boundedness and
   bounded differences of scaled empirical MMD, and Fubini double-sum formulas on product measures.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bounded Differences and Efron–Stein Variance Bound -/

section BoundedDifferences

variable {ι : Type*} {α : ι → Type*}

/-- Coordinatewise bounded-differences predicate for `f : (∀ i, α i) → ℝ` with bounds
`c : ι → ℝ`. -/
def HasBoundedDifferencesMMD (f : (∀ i, α i) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i

/-- Definitional characterization of `HasBoundedDifferencesMMD`. -/
@[grind =]
theorem hasBoundedDifferencesMMD_iff {f : (∀ i, α i) → ℝ} {c : ι → ℝ} :
    HasBoundedDifferencesMMD f c ↔
      ∀ (i : ι) (x x' : ∀ j, α j), (∀ j, j ≠ i → x j = x' j) → |f x - f x'| ≤ c i :=
  Iff.rfl

/-- Single-coordinate `Function.update` characterization of `HasBoundedDifferencesMMD`. -/
theorem hasBoundedDifferencesMMD_iff_update [DecidableEq ι] {f : (∀ i, α i) → ℝ}
    {c : ι → ℝ} :
    HasBoundedDifferencesMMD f c ↔
      ∀ (i : ι) (x : ∀ j, α j) (y : α i), |f (Function.update x i y) - f x| ≤ c i := by
  refine ⟨fun hf i x y ↦ hf i (Function.update x i y) x fun j hj ↦ Function.update_of_ne hj y x,
    fun h i x x' hxx' ↦ ?_⟩
  have hx' : x' = Function.update x i (x' i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (hxx' j hj).symm
  rw [hx', abs_sub_comm]
  exact h i x (x' i)

/-- On a nonempty product space, bounded-difference constants are nonnegative. -/
theorem HasBoundedDifferencesMMD.nonneg [Nonempty (∀ i, α i)] {f : (∀ i, α i) → ℝ}
    {c : ι → ℝ} (hf : HasBoundedDifferencesMMD f c) (i : ι) : 0 ≤ c i := by
  let x₀ : ∀ j, α j := Classical.arbitrary (∀ j, α j)
  simpa using hf i x₀ x₀ fun _ _ ↦ rfl

/-- Negation preserves `HasBoundedDifferencesMMD` with the same constants. -/
theorem HasBoundedDifferencesMMD.neg {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferencesMMD f c) : HasBoundedDifferencesMMD (fun x ↦ -f x) c := by
  intro i x x' hxx'
  rw [neg_sub_neg, abs_sub_comm]
  exact hf i x x' hxx'

/-- Global oscillation bound `|f x - f x'| ≤ ∑ i, c i` on finite products. -/
theorem HasBoundedDifferencesMMD.abs_sub_le_sum [Fintype ι] {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferencesMMD f c) (x x' : ∀ i, α i) : |f x - f x'| ≤ ∑ i, c i :=
  TauCeti.abs_sub_le_of_bounded_differences c f hf x x'

/-- Global magnitude bound `|f x| ≤ (∑ i, c i) + |f x₀|` relative to any base point `x₀`. -/
theorem HasBoundedDifferencesMMD.abs_le_sum_add_abs [Fintype ι] {f : (∀ i, α i) → ℝ}
    {c : ι → ℝ} (hf : HasBoundedDifferencesMMD f c) (x₀ x : ∀ i, α i) :
    |f x| ≤ (∑ i, c i) + |f x₀| := by
  have h1 := hf.abs_sub_le_sum x x₀
  calc |f x| = |(f x - f x₀) + f x₀| := by ring_nf
    _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
    _ ≤ (∑ i, c i) + |f x₀| := by linarith

/-- Every measurable bounded-differences observable on a finite product of probability spaces lies
in `Lᵖ(Measure.pi μ)`. -/
theorem HasBoundedDifferencesMMD.memLp [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferencesMMD f c) (p : ℝ≥0∞) :
    MemLp f p (Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (hne i)
  refine MemLp.of_bound hf.aestronglyMeasurable ((∑ i, c i) + |f x₀|)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x₀ x

private lemma variance_le_sq_of_abs_sub_le {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {g : β → ℝ} (hg : AEMeasurable g ν) {C : ℝ}
    (hosc : ∀ y y', |g y - g y'| ≤ C) : Var[g; ν] ≤ (C / 2) ^ 2 := by
  have : Nonempty β := nonempty_of_isProbabilityMeasure ν
  set m : ℝ := sInf (Set.range g)
  have hbdd : BddBelow (Set.range g) := ⟨g (Classical.arbitrary β) - C, by
    rintro _ ⟨y, rfl⟩; linarith [(abs_sub_le_iff.mp (hosc (Classical.arbitrary β) y)).1]⟩
  have hmem : ∀ y, g y ∈ Set.Icc m (m + C) := fun y ↦ ⟨csInf_le hbdd ⟨y, rfl⟩, by
    have hle : m ≥ g y - C := by
      refine le_csInf (Set.range_nonempty g) ?_
      rintro _ ⟨y', rfl⟩
      linarith [(abs_sub_le_iff.mp (hosc y y')).1]
    linarith⟩
  simpa only [add_sub_cancel_left] using variance_le_sq_of_bounded (ae_of_all ν hmem) hg

/-- **Efron–Stein–Popoviciu variance inequality for bounded differences**: for any measurable
`f` with coordinate bounds `c` on a finite product of probability spaces `Measure.pi μ`,
`Var[f; Measure.pi μ] ≤ (1 / 4) * ∑ i, c i ^ 2`. -/
theorem efronStein_variance_le_of_boundedDifferences [Fintype ι] [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) {c : ι → ℝ} (hbd : HasBoundedDifferencesMMD f c) :
    Var[f; Measure.pi μ] ≤ (1 / 4 : ℝ) * ∑ i, c i ^ 2 := by
  classical
  have hslice_osc (i : ι) (x : ∀ j, α j) (y y' : α i) :
      |f (Function.update x i y) - f (Function.update x i y')| ≤ c i :=
    hbd i _ _ fun j hj ↦ by simp [Function.update_of_ne hj]
  have hev : evariance f (Measure.pi μ) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
    calc evariance f (Measure.pi μ)
        ≤ ∑ i, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
          TauCeti.Probability.efronStein μ hf (hbd.memLp μ hf 2)
      _ ≤ ∑ i, ∫⁻ _ : ∀ j, α j, ENNReal.ofReal ((c i / 2) ^ 2) ∂Measure.pi μ := by
          refine Finset.sum_le_sum fun i _ ↦ lintegral_mono fun x ↦ ?_
          have hsm : Measurable (fun y : α i ↦ f (Function.update x i y)) :=
            hf.comp (measurable_update x)
          have hlp : MemLp (fun y : α i ↦ f (Function.update x i y)) 2 (μ i) :=
            MemLp.of_bound hsm.aestronglyMeasurable ((∑ j, c j) + |f x|)
              (ae_of_all _ fun y ↦ by
                simpa only [Real.norm_eq_abs] using
                  hbd.abs_le_sum_add_abs x (Function.update x i y))
          rw [← ofReal_variance hlp]
          exact ENNReal.ofReal_le_ofReal
            (variance_le_sq_of_abs_sub_le (μ i) hsm.aemeasurable (hslice_osc i x))
      _ = ∑ i, ENNReal.ofReal ((c i / 2) ^ 2) := by
          simp only [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (∑ i, (c i / 2) ^ 2) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * ∑ i, c i ^ 2) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [variance]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hev

end BoundedDifferences

/-! ### 2. Doob-Exposure Martingale and McDiarmid's Inequality -/

section DoobMcDiarmid

private def coordPrefixFiltration {n : ℕ} (α : Fin n → Type*) [∀ i, MeasurableSpace (α i)] :
    Filtration ℕ (MeasurableSpace.pi (m := fun i : Fin n ↦ (inferInstance : MeasurableSpace (α i))))
    where
  seq k := MeasurableSpace.comap
    (fun (x : ∀ i : Fin n, α i) (j : {i : Fin n // i.1 < k}) ↦ x j.1) inferInstance
  mono' k l hkl := by
    let restr : (∀ j : {i : Fin n // i.1 < l}, α j.1) →
        (∀ j : {i : Fin n // i.1 < k}, α j.1) :=
      fun u j ↦ u ⟨j.1, Nat.lt_of_lt_of_le j.2 hkl⟩
    have hrestr : Measurable restr := measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (a := (⟨j.1, Nat.lt_of_lt_of_le j.2 hkl⟩ : {i : Fin n // i.1 < l}))
    dsimp only
    rw [show (fun (x : ∀ i : Fin n, α i) (j : {i : Fin n // i.1 < k}) ↦ x j.1) =
        restr ∘ (fun (x : ∀ i : Fin n, α i) (j : {i : Fin n // i.1 < l}) ↦ x j.1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hrestr.comap_le
  le' k := (measurable_pi_iff.mpr fun j : {i : Fin n // i.1 < k} ↦
    measurable_pi_apply j.1).comap_le

private def doobExposure {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (k : ℕ) (x : ∀ i, α i) : ℝ :=
  ∫ y : (∀ j : {i : Fin n // k ≤ i.1}, α j.1),
    f (fun i ↦ if h : k ≤ i.1 then y ⟨i, h⟩ else x i)
    ∂(Measure.pi fun j : {i : Fin n // k ≤ i.1} ↦ μ j.1)

private def prefixTailEquiv {n : ℕ} (α : Fin n → Type*) [∀ i, MeasurableSpace (α i)] (k : ℕ) :
    (∀ i : Fin n, α i) ≃ᵐ
      (∀ j : {i : Fin n // i.1 < k}, α j.1) × (∀ j : {i : Fin n // k ≤ i.1}, α j.1) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun p i := if h : k ≤ i.1 then p.2 ⟨i, h⟩ else p.1 ⟨i, Nat.lt_of_not_ge h⟩
  left_inv x := by funext i; dsimp only; split_ifs <;> rfl
  right_inv p := by
    ext j
    · have h : ¬ k ≤ j.1.1 := Nat.not_le.mpr j.2; simp [h]
    · simp [j.2]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    by_cases h : k ≤ i.1
    · simpa [h, Function.comp_def] using
        (measurable_pi_apply (a := (⟨i, h⟩ : {i : Fin n // k ≤ i.1}))).comp measurable_snd
    · simpa [h, Function.comp_def] using
        (measurable_pi_apply
          (a := (⟨i, Nat.lt_of_not_ge h⟩ : {i : Fin n // i.1 < k}))).comp measurable_fst

private lemma measurePreserving_prefixTailEquiv_symm {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : ℕ) :
    MeasurePreserving (prefixTailEquiv α k).symm
      ((Measure.pi fun j : {i : Fin n // i.1 < k} ↦ μ j.1).prod
        (Measure.pi fun j : {i : Fin n // k ≤ i.1} ↦ μ j.1))
      (Measure.pi μ) := by
  refine ⟨(prefixTailEquiv α k).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (prefixTailEquiv α k).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (prefixTailEquiv α k).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j : {i : Fin n // i.1 < k} ↦ s j.1) ×ˢ
        (Set.univ.pi fun j : {i : Fin n // k ≤ i.1} ↦ s j.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, prefixTailEquiv]
    refine ⟨fun h ↦ ⟨fun j ↦ by have hj : ¬ k ≤ j.1.1 := Nat.not_le.mpr j.2; simpa [hj] using h j.1,
      fun j ↦ by simpa [j.2] using h j.1⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    by_cases hi : k ≤ i.1
    · simpa [hi] using h2 ⟨i, hi⟩
    · simpa [hi] using h1 ⟨i, Nat.lt_of_not_ge hi⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let S1 := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  let S2 := Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k
  have h1 : (∏ j : {i : Fin n // i.1 < k}, μ j.1 (s j.1)) = ∏ i ∈ S1, μ i (s i) := by
    rw [← Finset.prod_coe_sort S1]
    exact Equiv.prod_comp (Equiv.subtypeEquivRight fun _ ↦ by simp [S1])
      (fun j : {i : Fin n // i ∈ S1} ↦ μ j.1 (s j.1))
  have h2 : (∏ j : {i : Fin n // k ≤ i.1}, μ j.1 (s j.1)) = ∏ i ∈ S2, μ i (s i) := by
    rw [← Finset.prod_coe_sort S2]
    exact Equiv.prod_comp (Equiv.subtypeEquivRight fun _ ↦ by simp [S2])
      (fun j : {i : Fin n // i ∈ S2} ↦ μ j.1 (s j.1))
  rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

private lemma doobExposure_zero {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    doobExposure μ f 0 x = ∫ y, f y ∂Measure.pi μ := by
  let e : (∀ j : {i : Fin n // 0 ≤ i.1}, α j.1) ≃ᵐ (∀ i : Fin n, α i) :=
    { toFun := fun y i ↦ y ⟨i, Nat.zero_le _⟩
      invFun := fun y j ↦ y j.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1 }
  have hmp : MeasurePreserving e
      (Measure.pi fun j : {i : Fin n // 0 ≤ i.1} ↦ μ j.1) (Measure.pi μ) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi fun j : {i : Fin n // 0 ≤ i.1} ↦ s j.1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, e, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      exact ⟨fun h j ↦ h j.1, fun h i ↦ h ⟨i, Nat.zero_le _⟩⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp
      ⟨Subtype.val, fun i ↦ ⟨i, Nat.zero_le _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun i ↦ μ i (s i)
  rw [doobExposure,
    show (fun y : (∀ j : {i : Fin n // 0 ≤ i.1}, α j.1) ↦
        f (fun i ↦ if h : 0 ≤ i.1 then y ⟨i, h⟩ else x i)) = fun y ↦ f (e y) by funext y; congr 1]
  exact hmp.integral_comp e.measurableEmbedding f

private lemma doobExposure_of_ge {n k : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, α i) → ℝ) (hk : n ≤ k) (x : ∀ i, α i) :
    doobExposure μ f k x = f x := by
  rw [doobExposure]
  have hconst : (fun y : (∀ j : {i : Fin n // k ≤ i.1}, α j.1) ↦
      f (fun i ↦ if h : k ≤ i.1 then y ⟨i, h⟩ else x i)) = fun _ ↦ f x := by
    funext y; congr 1; funext i
    have hi : ¬ k ≤ i.1 := Nat.not_le.mpr (lt_of_lt_of_le i.2 hk)
    simp [hi]
  rw [hconst, integral_const, probReal_univ, one_smul]

private lemma stronglyAdapted_doobExposure {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    StronglyAdapted (coordPrefixFiltration α) (doobExposure μ f) := fun k ↦ by
  have hF : StronglyMeasurable
      (Function.uncurry fun u y ↦ f ((prefixTailEquiv α k).symm (u, y))) :=
    (hf.comp (prefixTailEquiv α k).symm.measurable).stronglyMeasurable
  exact hF.integral_prod_right.comp_measurable (comap_measurable _)

private lemma doobExposure_ae_eq_condExp {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hint : Integrable f (Measure.pi μ)) (k : ℕ) :
    (Measure.pi μ)[f | coordPrefixFiltration α k] =ᵐ[Measure.pi μ] doobExposure μ f k := by
  let P := Measure.pi μ
  let e := prefixTailEquiv α k
  let μ₁ := Measure.pi fun j : {i : Fin n // i.1 < k} ↦ μ j.1
  let μ₂ := Measure.pi fun j : {i : Fin n // k ≤ i.1} ↦ μ j.1
  have hmp : MeasurePreserving e P (μ₁.prod μ₂) :=
    (measurePreserving_prefixTailEquiv_symm μ k).symm e.symm
  let F : (∀ j : {i : Fin n // i.1 < k}, α j.1) ×
      (∀ j : {i : Fin n // k ≤ i.1}, α j.1) → ℝ := fun q ↦ f (e.symm q)
  have hF_int : Integrable F (μ₁.prod μ₂) :=
    (measurePreserving_prefixTailEquiv_symm μ k).integrable_comp_of_integrable hint
  let g : (∀ j : {i : Fin n // i.1 < k}, α j.1) → ℝ := fun u ↦ ∫ v, F (u, v) ∂μ₂
  have hg_int : Integrable g μ₁ := hF_int.integral_prod_left
  have hdoob_eq : doobExposure μ f k = fun x ↦ g (e x).1 := rfl
  have hdoob_int : Integrable (doobExposure μ f k) P :=
    hmp.integrable_comp_of_integrable (hg_int.comp_fst μ₂)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((coordPrefixFiltration α).le k) hint
    (fun _ _ _ ↦ hdoob_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyAdapted_doobExposure μ hf k).aestronglyMeasurable).symm
  obtain ⟨A, -, rfl⟩ := hs
  have hpre : e ⁻¹' (A ×ˢ Set.univ) =
      (fun (x : ∀ i : Fin n, α i) (j : {i : Fin n // i.1 < k}) ↦ x j.1) ⁻¹' A := by
    ext x; simp [e, prefixTailEquiv]
  rw [← hpre]
  have hL : ∫ x in e ⁻¹' (A ×ˢ Set.univ), doobExposure μ f k x ∂P =
      ∫ q in A ×ˢ Set.univ, g q.1 ∂(μ₁.prod μ₂) := by
    rw [hdoob_eq]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ g q.1) (A ×ˢ Set.univ)
  have hR : ∫ x in e ⁻¹' (A ×ˢ Set.univ), f x ∂P = ∫ q in A ×ˢ Set.univ, F q ∂(μ₁.prod μ₂) := by
    rw [show (fun x ↦ f x) = fun x ↦ F (e x) from funext fun x ↦ by simp [F]]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding F (A ×ˢ Set.univ)
  have hF_res : Integrable F ((μ₁.restrict A).prod μ₂) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hF_int.restrict
  rw [hL, hR, ← Measure.restrict_prod_eq_prod_univ,
    integral_prod (fun q : (∀ j : {i : Fin n // i.1 < k}, α j.1) ×
      (∀ j : {i : Fin n // k ≤ i.1}, α j.1) ↦ g q.1) (hg_int.restrict.comp_fst μ₂),
    integral_prod F hF_res]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl

private def tailSplitEquiv {n : ℕ} (α : Fin n → Type*) [∀ i, MeasurableSpace (α i)] (k : Fin n) :
    (∀ j : {i : Fin n // k.1 ≤ i.1}, α j.1) ≃ᵐ
      α k × (∀ j : {i : Fin n // k.1 + 1 ≤ i.1}, α j.1) where
  toFun y := (y ⟨k, le_rfl⟩, fun j ↦ y ⟨j.1, Nat.le_of_succ_le j.2⟩)
  invFun p j :=
    if h : j.1 = k then h.symm ▸ p.1
    else p.2 ⟨j.1, by have h1 := j.2; have h2 : j.1.1 ≠ k.1 := fun h' ↦ h (Fin.ext h'); omega⟩
  left_inv y := by
    funext ⟨i, hi⟩; dsimp only
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i j; have hne : j.1 ≠ k := fun h ↦ by have hj := j.2; rw [h] at hj; omega
      simp [hne]
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun ⟨i, hi⟩ ↦ by
    by_cases h : i = k
    · subst h
      simpa using measurable_fst (α := α i) (β := ∀ j : {m : Fin n // i.1 + 1 ≤ m.1}, α j.1)
    · simpa [h, Function.comp_def] using
        (measurable_pi_apply (a := (⟨i, by
          have h2 : i.1 ≠ k.1 := fun h' ↦ h (Fin.ext h'); omega⟩ :
            {m : Fin n // k.1 + 1 ≤ m.1}))).comp measurable_snd

private lemma measurePreserving_tailSplitEquiv_symm {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (k : Fin n) :
    MeasurePreserving (tailSplitEquiv α k).symm
      ((μ k).prod (Measure.pi fun j : {i : Fin n // k.1 + 1 ≤ i.1} ↦ μ j.1))
      (Measure.pi fun j : {i : Fin n // k.1 ≤ i.1} ↦ μ j.1) := by
  refine ⟨(tailSplitEquiv α k).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (tailSplitEquiv α k).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (tailSplitEquiv α k).symm ⁻¹' Set.univ.pi s =
      (s ⟨k, le_rfl⟩) ×ˢ
        (Set.univ.pi fun j : {i : Fin n // k.1 + 1 ≤ i.1} ↦ s ⟨j.1, Nat.le_of_succ_le j.2⟩) := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, tailSplitEquiv]
    refine ⟨fun h ↦ ⟨by simpa using h ⟨k, le_rfl⟩, fun j ↦ by
      have hne : j.1 ≠ k := fun heq ↦ by have hj := j.2; rw [heq] at hj; omega
      simpa [hne] using h ⟨j.1, Nat.le_of_succ_le j.2⟩⟩, fun ⟨ha, hw⟩ ⟨i, hi⟩ ↦ ?_⟩
    by_cases h : i = k
    · subst h; simpa using ha
    · have hsucc : k.1 + 1 ≤ i.1 := by have hne : i.1 ≠ k.1 := fun h' ↦ h (Fin.ext h'); omega
      simpa [h] using hw ⟨i, hsucc⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  let k0 : {i : Fin n // k.1 ≤ i.1} := ⟨k, le_rfl⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j : {i : Fin n // k.1 ≤ i.1} ↦ μ j.1 (s j))
    (Finset.mem_univ k0), ← Finset.prod_coe_sort (Finset.univ.erase k0)]
  congr 1
  let e : {i : Fin n // k.1 + 1 ≤ i.1} ≃
      {j : {i : Fin n // k.1 ≤ i.1} // j ∈ Finset.univ.erase k0} :=
    { toFun := fun j ↦ ⟨⟨j.1, Nat.le_of_succ_le j.2⟩, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, k0]
        intro h; have hj := j.2; have hjk : j.1.1 = k.1 := congrArg (fun x ↦ x.1.1) h; omega⟩
      invFun := fun j ↦ ⟨j.1.1, by
        have h1 := j.1.2
        have hne : j.1.1.1 ≠ k.1 := fun h ↦ (Finset.mem_erase.mp j.2).1 (Subtype.ext (Fin.ext h))
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Equiv.prod_comp e
    (fun j : {j : {i : Fin n // k.1 ≤ i.1} // j ∈ Finset.univ.erase k0} ↦ μ j.1.1 (s j.1))

private lemma doobExposure_step_of_bound {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (k : Fin n) (x : ∀ i, α i) :
    doobExposure μ f k.1 x =
      ∫ y : α k, doobExposure μ f (k.1 + 1) (Function.update x k y) ∂(μ k) := by
  let e := tailSplitEquiv α k
  let μ₂ := Measure.pi fun j : {i : Fin n // k.1 + 1 ≤ i.1} ↦ μ j.1
  let G : (∀ j : {i : Fin n // k.1 ≤ i.1}, α j.1) → ℝ :=
    fun z ↦ f (fun i ↦ if h : k.1 ≤ i.1 then z ⟨i, h⟩ else x i)
  have hG_meas : Measurable G := hf.comp (measurable_pi_iff.mpr fun i ↦ by
    by_cases h : k.1 ≤ i.1
    · simpa [h] using measurable_pi_apply (a := (⟨i, h⟩ : {i : Fin n // k.1 ≤ i.1}))
    · simp [h])
  have hG_int : Integrable (fun q : α k × (∀ j : {i : Fin n // k.1 + 1 ≤ i.1}, α j.1) ↦
      G (e.symm q)) ((μ k).prod μ₂) :=
    Integrable.of_bound (hG_meas.comp e.symm.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ by simpa only [Real.norm_eq_abs] using hC _)
  rw [doobExposure,
    ← (measurePreserving_tailSplitEquiv_symm μ k).integral_comp e.symm.measurableEmbedding G,
    integral_prod _ hG_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [doobExposure]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [G, e, tailSplitEquiv]; congr 1; funext i
  by_cases h1 : k.1 ≤ i.1
  · by_cases hik : i = k
    · subst hik; have hnot : ¬ i.1 + 1 ≤ i.1 := by omega
      simp [hnot]
    · have h2 : k.1 + 1 ≤ i.1 := by have hne : i.1 ≠ k.1 := fun h' ↦ hik (Fin.ext h'); omega
      simp [h1, hik, h2]
  · have h2 : ¬ k.1 + 1 ≤ i.1 := by omega
    have hik : i ≠ k := fun h' ↦ h1 (by rw [h'])
    simp [h1, h2, hik]

private lemma doobExposure_slice_osc {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {c : Fin n → ℝ} {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hbd : HasBoundedDifferencesMMD f c) (k : Fin n) (x : ∀ i, α i) (y y' : α k) :
    |doobExposure μ f (k.1 + 1) (Function.update x k y) -
      doobExposure μ f (k.1 + 1) (Function.update x k y')| ≤ c k := by
  let μ₂ := Measure.pi fun j : {i : Fin n // k.1 + 1 ≤ i.1} ↦ μ j.1
  have hint (z : α k) : Integrable
      (fun w : (∀ j : {i : Fin n // k.1 + 1 ≤ i.1}, α j.1) ↦
        f (fun i ↦ if h : k.1 + 1 ≤ i.1 then w ⟨i, h⟩ else Function.update x k z i)) μ₂ :=
    Integrable.of_bound
      ((hf.comp (measurable_pi_iff.mpr fun i ↦ by
        by_cases h : k.1 + 1 ≤ i.1
        · simpa [h] using measurable_pi_apply (a := (⟨i, h⟩ : {i : Fin n // k.1 + 1 ≤ i.1}))
        · simp [h])).aestronglyMeasurable)
      ((∑ i, c i) + |f x|)
      (Filter.Eventually.of_forall fun _ ↦ by
        simpa only [Real.norm_eq_abs] using hbd.abs_le_sum_add_abs x _)
  rw [doobExposure, doobExposure, ← integral_sub (hint y) (hint y')]
  have hpt (w : ∀ j : {i : Fin n // k.1 + 1 ≤ i.1}, α j.1) :
      |f (fun i ↦ if h : k.1 + 1 ≤ i.1 then w ⟨i, h⟩ else Function.update x k y i) -
        f (fun i ↦ if h : k.1 + 1 ≤ i.1 then w ⟨i, h⟩ else Function.update x k y' i)| ≤ c k :=
    hbd k _ _ fun j hj ↦ by by_cases h : k.1 + 1 ≤ j.1 <;> simp [h, Function.update_of_ne hj]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ₂)
      (Filter.Eventually.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hpt w))

private lemma doobExposure_congr_prefix {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (k : ℕ) {x x' : ∀ i, α i}
    (h : ∀ i : Fin n, i.1 < k → x i = x' i) :
    doobExposure μ f k x = doobExposure μ f k x' := by
  rw [doobExposure, doobExposure]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; congr 1; funext i
  by_cases hi : k ≤ i.1
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte, h i (Nat.lt_of_not_ge hi)]

private lemma doobExposure_increment_condExp_exp_mul_le {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {c : Fin n → ℝ} {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hbd : HasBoundedDifferencesMMD f c) (k : Fin n) (lam : ℝ) :
    (Measure.pi μ)[fun x ↦
        Real.exp (lam * (doobExposure μ f (k.1 + 1) x - doobExposure μ f k.1 x)) |
      coordPrefixFiltration α k.1] ≤ᵐ[Measure.pi μ]
      fun _ ↦ Real.exp (lam ^ 2 * c k ^ 2 / 8) := by
  let x₀ : ∀ i, α i := fun i ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ i))
  have hf_bound : ∀ x, |f x| ≤ (∑ i, c i) + |f x₀| := hbd.abs_le_sum_add_abs x₀
  let H : (∀ i, α i) → ℝ := fun x ↦
    Real.exp (lam * (doobExposure μ f (k.1 + 1) x - doobExposure μ f k.1 x))
  have hM1_meas : Measurable (doobExposure μ f (k.1 + 1)) :=
    (stronglyAdapted_doobExposure μ hf (k.1 + 1)).measurable.mono
      ((coordPrefixFiltration α).le (k.1 + 1)) le_rfl
  have hM0_meas : Measurable (doobExposure μ f k.1) :=
    (stronglyAdapted_doobExposure μ hf k.1).measurable.mono
      ((coordPrefixFiltration α).le k.1) le_rfl
  have hH_meas : Measurable H :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hM1_meas.sub hM0_meas))
  have hstep : ∀ x, doobExposure μ f k.1 x =
      ∫ y : α k, doobExposure μ f (k.1 + 1) (Function.update x k y) ∂(μ k) :=
    fun x ↦ doobExposure_step_of_bound μ hf hf_bound k x
  have hdiff_le : ∀ x, |doobExposure μ f (k.1 + 1) x - doobExposure μ f k.1 x| ≤ c k := by
    intro x
    let g : α k → ℝ := fun y ↦ doobExposure μ f (k.1 + 1) (Function.update x k y)
    have hg_int : Integrable g (μ k) :=
      Integrable.of_bound (hM1_meas.comp (measurable_update x)).aestronglyMeasurable
        (c k + |g (x k)|) (Filter.Eventually.of_forall fun y ↦ by
          have hosc := doobExposure_slice_osc μ hf hbd k x y (x k)
          rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (g y) (g (x k))])
    have hgxk : g (x k) = doobExposure μ f (k.1 + 1) x := by simp [g]
    rw [hstep x, ← hgxk, show g (x k) - ∫ y, g y ∂(μ k) = ∫ y, (g (x k) - g y) ∂(μ k) by
      rw [integral_sub (integrable_const _) hg_int, integral_const, probReal_univ, one_smul]]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ k) (Filter.Eventually.of_forall fun y ↦
        (Real.norm_eq_abs _).trans_le (doobExposure_slice_osc μ hf hbd k x (x k) y))
  have hH_bound : ∀ x, |H x| ≤ Real.exp (|lam| * c k) := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_le x) (abs_nonneg _))
  have hH_int : Integrable H (Measure.pi μ) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable (Real.exp (|lam| * c k))
      (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hH_bound x)
  filter_upwards [doobExposure_ae_eq_condExp μ hH_meas hH_int k.1] with x hx
  rw [hx, doobExposure_step_of_bound μ hH_meas hH_bound k x]
  have hH_prefix (y : α k) :
      doobExposure μ H (k.1 + 1) (Function.update x k y) = H (Function.update x k y) := by
    rw [doobExposure]
    have hconst : (fun z : (∀ j : {i : Fin n // k.1 + 1 ≤ i.1}, α j.1) ↦
        H (fun i ↦ if h : k.1 + 1 ≤ i.1 then z ⟨i, h⟩ else Function.update x k y i)) =
        fun _ ↦ H (Function.update x k y) := by
      funext z
      have h1 := doobExposure_congr_prefix μ f (k.1 + 1) (x := fun i ↦
        if h : k.1 + 1 ≤ i.1 then z ⟨i, h⟩ else Function.update x k y i)
        (x' := Function.update x k y) fun i hi ↦ by
          have hni : ¬ k.1 + 1 ≤ i.1 := Nat.not_le.mpr hi; simp only [hni, ↓reduceDIte]
      have h0 := doobExposure_congr_prefix μ f k.1 (x := fun i ↦
        if h : k.1 + 1 ≤ i.1 then z ⟨i, h⟩ else Function.update x k y i)
        (x' := Function.update x k y) fun i hi ↦ by
          have hni : ¬ k.1 + 1 ≤ i.1 := by omega
          simp only [hni, ↓reduceDIte]
      dsimp only [H]; rw [h1, h0]
    rw [hconst, integral_const, probReal_univ, one_smul]
  simp_rw [hH_prefix]
  let g : α k → ℝ := fun y ↦ doobExposure μ f (k.1 + 1) (Function.update x k y)
  have hrew : (fun y : α k ↦ H (Function.update x k y)) =
      fun y : α k ↦ Real.exp (lam * (g y - ∫ y', g y' ∂(μ k))) := by
    funext y
    have hM0 : doobExposure μ f k.1 (Function.update x k y) = doobExposure μ f k.1 x :=
      doobExposure_congr_prefix μ f k.1 fun i hi ↦ Function.update_of_ne (by
        intro heq; rw [heq] at hi; exact Nat.lt_irrefl _ hi) y x
    dsimp only [H, g]; rw [hM0, hstep x]
  rw [hrew]
  refine (MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le (μ k)
    (hM1_meas.comp (measurable_update x)).aemeasurable
    (doobExposure_slice_osc μ hf hbd k x) lam).trans_eq ?_
  congr 1; ring

private lemma abs_doobExposure_le {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (k : ℕ) (x : ∀ i, α i) :
    |doobExposure μ f k x| ≤ M := by
  rw [doobExposure]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (μ := Measure.pi fun j : {i : Fin n // k ≤ i.1} ↦ μ j.1)
      (Filter.Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hM _))

private lemma integral_exp_mul_doobExposure_sub_le {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : Fin n → ℝ}
    (hbd : HasBoundedDifferencesMMD f c) (t : ℝ) :
    ∀ k : ℕ, k ≤ n →
      ∫ x, Real.exp (t * (doobExposure μ f k x - doobExposure μ f 0 x)) ∂Measure.pi μ ≤
        Real.exp ((t ^ 2 / 8) * ∑ i : Fin n, if i.1 < k then c i ^ 2 else 0)
  | 0, _ => by simp
  | k + 1, hk1 => by
      have hk : k ≤ n := Nat.le_of_succ_le hk1
      have ih := integral_exp_mul_doobExposure_sub_le μ hf hbd t k hk
      let k₀ : Fin n := ⟨k, hk1⟩
      let x₀ : ∀ i, α i := fun i ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ i))
      let M : ℝ := (∑ i, c i) + |f x₀|
      have hM : ∀ x, |f x| ≤ M := hbd.abs_le_sum_add_abs x₀
      let Z : (∀ i, α i) → ℝ := fun x ↦
        Real.exp (t * (doobExposure μ f k x - doobExposure μ f 0 x))
      let W : (∀ i, α i) → ℝ := fun x ↦
        Real.exp (t * (doobExposure μ f (k + 1) x - doobExposure μ f k x))
      have hMk : StronglyMeasurable[coordPrefixFiltration α k] (doobExposure μ f k) :=
        stronglyAdapted_doobExposure μ hf k
      have hM0 : StronglyMeasurable[coordPrefixFiltration α k] (doobExposure μ f 0) :=
        (stronglyAdapted_doobExposure μ hf 0).mono ((coordPrefixFiltration α).mono (Nat.zero_le k))
      have hZ_sm : AEStronglyMeasurable[coordPrefixFiltration α k] Z (Measure.pi μ) :=
        (Real.continuous_exp.comp_stronglyMeasurable
          ((hMk.sub hM0).const_mul t)).aestronglyMeasurable
      have hMk1_m : Measurable (doobExposure μ f (k + 1)) :=
        (stronglyAdapted_doobExposure μ hf (k + 1)).measurable.mono
          ((coordPrefixFiltration α).le (k + 1)) le_rfl
      have hMk_m : Measurable (doobExposure μ f k) :=
        hMk.measurable.mono ((coordPrefixFiltration α).le k) le_rfl
      have hM0_m : Measurable (doobExposure μ f 0) :=
        hM0.measurable.mono ((coordPrefixFiltration α).le k) le_rfl
      have hZ_int : Integrable Z (Measure.pi μ) :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hMk_m.sub hM0_m))).aestronglyMeasurable
          (Real.exp (|t| * (2 * M))) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            exact (le_abs_self _).trans <| by
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (abs_sub _ _).trans (by
                linarith [abs_doobExposure_le μ hM k x, abs_doobExposure_le μ hM 0 x]))
      have hW_int : Integrable W (Measure.pi μ) :=
        Integrable.of_bound (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hMk1_m.sub hMk_m))).aestronglyMeasurable
          (Real.exp (|t| * (2 * M))) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            exact (le_abs_self _).trans <| by
              rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (abs_sub _ _).trans (by
                linarith [abs_doobExposure_le μ hM (k + 1) x, abs_doobExposure_le μ hM k x]))
      have hZW_int : Integrable (fun x ↦ Z x * W x) (Measure.pi μ) := by
        refine hZ_int.mul_bdd (c := Real.exp (|t| * (2 * M)))
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hMk1_m.sub hMk_m))).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self _).trans <| by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (abs_sub _ _).trans (by
            linarith [abs_doobExposure_le μ hM (k + 1) x, abs_doobExposure_le μ hM k x])
      have hcond := TauCeti.MeasureTheory.integral_mul_le_of_condExp_le
        ((coordPrefixFiltration α).le k) hZ_sm (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
        hZ_int hW_int hZW_int (doobExposure_increment_condExp_exp_mul_le μ hf hbd k₀ t)
      have hprod_eq : (fun x ↦ Real.exp (t * (doobExposure μ f (k + 1) x - doobExposure μ f 0 x))) =
          fun x ↦ Z x * W x := by
        funext x; dsimp only [Z, W]; rw [← Real.exp_add]; congr 1; ring
      have hsum_eq : (∑ i : Fin n, if i.1 < k + 1 then c i ^ 2 else 0) =
          c k₀ ^ 2 + ∑ i : Fin n, if i.1 < k then c i ^ 2 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
        have hk0_lt : k₀.1 < k + 1 := Nat.lt_succ_self k
        have hk0_nlt : ¬ k₀.1 < k := Nat.lt_irrefl k
        simp only [hk0_lt, hk0_nlt, ↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
        have hne1 : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
        by_cases hik : i.1 < k
        · simp [hik, Nat.lt_succ_of_lt hik]
        · have hni1 : ¬ i.1 < k + 1 := by omega
          simp [hik, hni1]
      rw [hprod_eq]
      calc ∫ x, Z x * W x ∂Measure.pi μ
          ≤ Real.exp (t ^ 2 * c k₀ ^ 2 / 8) * ∫ x, Z x ∂Measure.pi μ := hcond
        _ ≤ Real.exp (t ^ 2 * c k₀ ^ 2 / 8) *
              Real.exp ((t ^ 2 / 8) * ∑ i : Fin n, if i.1 < k then c i ^ 2 else 0) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp ((t ^ 2 / 8) * ∑ i : Fin n, if i.1 < k + 1 then c i ^ 2 else 0) := by
            rw [← Real.exp_add, hsum_eq]; congr 1; ring

private lemma hasSubgaussianMGF_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, α i) → ℝ}
    (hf : Measurable f) {c : Fin n → ℝ} (hbd : HasBoundedDifferencesMMD f c) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ)
      (∑ i : Fin n, (c i).toNNReal ^ 2 / 4) (Measure.pi μ) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  let x₀ : ∀ i, α i := Classical.arbitrary (∀ i, α i)
  have hint : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)))
      (Measure.pi μ) := fun t ↦ by
    let K : ℝ := (∑ i, c i) + |f x₀| + |∫ y, f y ∂Measure.pi μ|
    refine integrable_exp_mul_of_mem_Icc (a := -K) (b := K) (hf.aemeasurable.sub_const _)
      (ae_of_all _ fun x ↦ abs_le.mp ((abs_sub _ _).trans ?_))
    linarith [hbd.abs_le_sum_add_abs x₀ x]
  refine ⟨hint, fun t ↦ ?_⟩
  have hkey := integral_exp_mul_doobExposure_sub_le μ hf hbd t n le_rfl
  simp only [Fin.isLt, ↓reduceIte, doobExposure_of_ge μ f le_rfl, doobExposure_zero] at hkey
  have hproxy : (((∑ i : Fin n, (c i).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) * t ^ 2 / 2 =
      (t ^ 2 / 8) * ∑ i : Fin n, c i ^ 2 := by
    push_cast [Real.coe_toNNReal (c _) (hbd.nonneg _)]
    rw [← Finset.sum_div]; ring
  rw [mgf, hproxy]
  exact hkey

/-- **McDiarmid's upper-tail bounded-differences inequality** on a finite heterogeneous product of
probability spaces `Measure.pi μ`: for any measurable `f` with bounded differences `c` and
`ε ≥ 0`, `(Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ exp(-2 ε² / ∑ i, c i²)`.
-/
theorem mcdiarmid_pi_ge_of_boundedDifferences {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferencesMMD f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i : ι, c i ^ 2) := by
  have hne : ∀ i, Nonempty (α i) := fun i ↦ nonempty_of_isProbabilityMeasure (μ i)
  have : Nonempty (∀ i, α i) := ⟨fun i ↦ Classical.choice (hne i)⟩
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft α e
  have hmp : MeasurePreserving φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hbd_fin : HasBoundedDifferencesMMD (fun w ↦ f (φ w)) (fun k ↦ c (e k)) := by
    intro k w w' hww'
    refine hbd (e k) (φ w) (φ w') fun j hj ↦ ?_
    obtain ⟨l, rfl⟩ := e.surjective j
    have hlk : l ≠ k := fun h ↦ hj (congrArg e h)
    simpa only [φ, MeasurableEquiv.piCongrLeft_apply_apply] using hww' l hlk
  have hsub := hasSubgaussianMGF_pi_fin (fun k ↦ μ (e k)) (hf.comp φ.measurable) hbd_fin
  have htail := hsub.measure_ge_le hε
  have hI : ∫ y, f y ∂Measure.pi μ = ∫ w, f (φ w) ∂Measure.pi (fun k ↦ μ (e k)) :=
    (hmp.integral_comp' f).symm
  have hmeas_pre : φ ⁻¹' {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} =
      {w | ε ≤ f (φ w) - ∫ w', f (φ w') ∂Measure.pi (fun k ↦ μ (e k))} := by
    ext w; simp [hI]
  have hs : MeasurableSet {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} :=
    measurableSet_le measurable_const (hf.sub measurable_const)
  rw [Measure.real, ← hmp.measure_preimage hs.nullMeasurableSet, hmeas_pre]
  refine htail.trans_eq ?_
  congr 1
  have hsum_c : (∑ k : Fin (Fintype.card ι), c (e k) ^ 2) = ∑ i : ι, c i ^ 2 :=
    e.sum_comp fun i ↦ c i ^ 2
  have hproxy : (2 * ((∑ k : Fin (Fintype.card ι), (c (e k)).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
      (1 / 2 : ℝ) * ∑ i : ι, c i ^ 2 := by
    push_cast [Real.coe_toNNReal (c _) (hbd.nonneg _)]
    rw [← hsum_c, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  rw [hproxy]
  by_cases hsum : (∑ i : ι, c i ^ 2) = 0
  · simp [hsum]
  · field_simp [hsum]

end DoobMcDiarmid

/-! ### 3. Sample Kolmogorov Feature Means and Product-Measure Integration -/

section KolmogorovSampleAndProductPi

variable {X : Type*}

/-- Empirical Kolmogorov feature mean `(n : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (ξ i)` for a sample
`ξ : Fin n → X`. -/
@[expose] noncomputable def sampleFeatureMean {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ : Fin n → X) : hk.KolmogorovSpace :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, hk.kolmogorovFeature (ξ i)

/-- Unapplied definitional unfolding of `sampleFeatureMean`. -/
theorem sampleFeatureMean_def {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (n : ℕ) :
    sampleFeatureMean hk (n := n) = fun ξ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, hk.kolmogorovFeature (ξ i) :=
  rfl

/-- Pointwise evaluation formula for `sampleFeatureMean`. -/
@[grind =] theorem sampleFeatureMean_apply {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ : Fin n → X) :
    sampleFeatureMean hk ξ = (n : ℝ)⁻¹ • ∑ i : Fin n, hk.kolmogorovFeature (ξ i) := rfl

/-- On empty samples (`n = 0`), `sampleFeatureMean` vanishes. -/
@[simp, grind =] theorem sampleFeatureMean_zero {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (ξ : Fin 0 → X) : sampleFeatureMean hk ξ = 0 := by simp [sampleFeatureMean]

/-- Feature norm bound `‖hk.kolmogorovFeature x‖ ≤ Real.sqrt C` from diagonal bound
`k x x ≤ C`. -/
theorem norm_kolmogorovFeature_le_sqrt {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {C : ℝ} {x : X} (hx : k x x ≤ C) : ‖hk.kolmogorovFeature x‖ ≤ Real.sqrt C := by
  have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 = k x x := by simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact Real.sqrt_le_sqrt hx

/-- Bochner integrability of a strongly measurable Kolmogorov feature map with bounded kernel
diagonal `k x x ≤ C` under any finite measure. -/
theorem integrable_kolmogorovFeature_of_stronglyMeasurable_of_le [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hsm : StronglyMeasurable hk.kolmogorovFeature)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable hk.kolmogorovFeature μ :=
  (integrable_const (Real.sqrt C)).mono' hsm.aestronglyMeasurable
    (ae_of_all μ fun x ↦ norm_kolmogorovFeature_le_sqrt hk (hC x))

/-- Uniform kernel entry bound `|k x y| ≤ C` from diagonal bound `k x x ≤ C` for PSD `k`. -/
theorem abs_apply_le_of_diag_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {C : ℝ} (hC : ∀ x, k x x ≤ C) (x y : X) : |k x y| ≤ C := by
  have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 = k x x := by simp
  have hC0 : 0 ≤ C := ((sq_nonneg _).trans_eq hsq).trans (hC x)
  have hcs : |k x y| ≤ ‖hk.kolmogorovFeature x‖ * ‖hk.kolmogorovFeature y‖ := by
    rw [← hk.inner_kolmogorovFeature]; exact abs_real_inner_le_norm _ _
  calc |k x y| ≤ Real.sqrt C * Real.sqrt C := hcs.trans
        (mul_le_mul (norm_kolmogorovFeature_le_sqrt hk (hC x))
          (norm_kolmogorovFeature_le_sqrt hk (hC y)) (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = C := Real.mul_self_sqrt hC0

/-- Squared norm of a sum of Kolmogorov feature vectors. -/
theorem norm_sum_kolmogorovFeature_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ : Fin n → X) :
    ‖∑ i : Fin n, hk.kolmogorovFeature (ξ i)‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, k (ξ i) (ξ j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [inner_sum]

/-- Squared distance between scaled empirical Kolmogorov feature means. -/
theorem norm_smul_sampleFeatureMean_sub_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (a b : ℝ) {m n : ℕ} (ξ : Fin m → X) (η : Fin n → X) :
    ‖a • sampleFeatureMean hk ξ - b • sampleFeatureMean hk η‖ ^ 2 =
      a ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (ξ i) (ξ j)) +
        b ^ 2 * ((n : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (η i) (η j)) -
        2 * a * b * ((m : ℝ) * (n : ℝ))⁻¹ * (∑ i, ∑ j, k (ξ i) (η j)) := by
  rw [norm_sub_sq_real]
  have hn (c : ℝ) {r : ℕ} (ζ : Fin r → X) : ‖c • sampleFeatureMean hk ζ‖ ^ 2 =
      c ^ 2 * ((r : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, k (ζ i) (ζ j) := by
    rw [sampleFeatureMean_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)), mul_pow, mul_pow, sq_abs,
      inv_pow, norm_sum_kolmogorovFeature_sq hk]; ring
  have hc : ⟪a • sampleFeatureMean hk ξ, b • sampleFeatureMean hk η⟫_ℝ =
      a * b * ((m : ℝ) * (n : ℝ))⁻¹ * ∑ i, ∑ j, k (ξ i) (η j) := by
    rw [sampleFeatureMean_apply, sampleFeatureMean_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      sum_inner]
    have hs : (∑ i : Fin m, ⟪hk.kolmogorovFeature (ξ i),
        ∑ j : Fin n, hk.kolmogorovFeature (η j)⟫_ℝ) = ∑ i, ∑ j, k (ξ i) (η j) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [inner_sum]
    rw [hs, mul_inv]; ring
  rw [hn a ξ, hn b η, hc]; ring

/-- Norm bound `‖sampleFeatureMean hk ξ‖ ≤ Real.sqrt K` when `∀ x, k x x ≤ K`. -/
theorem norm_sampleFeatureMean_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {K : ℝ} (hK : ∀ x, k x x ≤ K) {n : ℕ} (ξ : Fin n → X) :
    ‖sampleFeatureMean hk ξ‖ ≤ Real.sqrt K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.sqrt_nonneg]
  · rw [sampleFeatureMean_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : ‖∑ i : Fin n, hk.kolmogorovFeature (ξ i)‖ ≤ (n : ℝ) * Real.sqrt K :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
        norm_kolmogorovFeature_le_sqrt hk (hK (ξ i))).trans_eq (by simp))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul])

/-- Single-coordinate perturbation bound for `a • sampleFeatureMean hk x`. -/
theorem norm_smul_sampleFeatureMean_update_sub_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {D : ℝ} (hD : ∀ u v : X, ‖hk.kolmogorovFeature u - hk.kolmogorovFeature v‖ ≤ D)
    {a : ℝ} (ha0 : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (x x' : Fin n → X) (hx : ∀ j, j ≠ i → x j = x' j) :
    ‖a • sampleFeatureMean hk x' - a • sampleFeatureMean hk x‖ ≤ a * D / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hdiff : a • sampleFeatureMean hk x' - a • sampleFeatureMean hk x =
      (a / n) • (hk.kolmogorovFeature (x' i) - hk.kolmogorovFeature (x i)) := by
    rw [← smul_sub, sampleFeatureMean_apply, sampleFeatureMean_apply, ← smul_sub,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by rw [hx j hj, sub_self])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), smul_smul, div_eq_mul_inv]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg ha0 hn0.le)]
  exact (mul_le_mul_of_nonneg_left (hD (x' i) (x i)) (div_nonneg ha0 hn0.le)).trans_eq
    (div_mul_eq_mul_div _ _ _)

/-- Bounded-differences property of `‖a • sampleFeatureMean hk ξ - b • sampleFeatureMean hk η‖`. -/
theorem hasBoundedDifferencesMMD_norm_smul_sampleFeatureMean_sub {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {D : ℝ}
    (hD : ∀ u v : X, ‖hk.kolmogorovFeature u - hk.kolmogorovFeature v‖ ≤ D)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasBoundedDifferencesMMD
      (fun z : Fin m ⊕ Fin n → X ↦
        ‖a • sampleFeatureMean hk (fun i ↦ z (.inl i)) -
          b • sampleFeatureMean hk (fun j ↦ z (.inr j))‖)
      (Sum.elim (fun _ ↦ a * D / m) (fun _ ↦ b * D / n)) := by
  intro r z z' hzz'
  have hleft : ∀ {r' : ℕ} (hr' : 1 ≤ r') (c : ℝ) (hc0 : 0 ≤ c) (i : Fin r')
      (x x' : Fin r' → X) (y : hk.KolmogorovSpace), (∀ j, j ≠ i → x j = x' j) →
      |‖c • sampleFeatureMean hk x - y‖ - ‖c • sampleFeatureMean hk x' - y‖| ≤
        c * D / r' := fun hr' c hc0 i x x' y hx ↦ by
    have hsub : (c • sampleFeatureMean hk x - y) - (c • sampleFeatureMean hk x' - y) =
        c • sampleFeatureMean hk x - c • sampleFeatureMean hk x' := by abel
    refine (abs_norm_sub_norm_le _ _).trans ?_; rw [hsub]
    exact norm_smul_sampleFeatureMean_update_sub_le hk hD hc0 hr' i x' x
      (fun j hj ↦ (hx j hj).symm)
  rcases r with i | j
  · have hinr : sampleFeatureMean hk (fun j' ↦ z' (.inr j')) =
        sampleFeatureMean hk (fun j' ↦ z (.inr j')) := by
      congr 1; ext j'; exact (hzz' (.inr j') Sum.inr_ne_inl).symm
    dsimp only [Sum.elim_inl] at *; rw [hinr]
    exact hleft hm a ha0 i _ _ _ (fun i' hi' ↦ hzz' (.inl i') (fun h ↦ hi' (Sum.inl.inj h)))
  · have hinl : sampleFeatureMean hk (fun i' ↦ z' (.inl i')) =
        sampleFeatureMean hk (fun i' ↦ z (.inl i')) := by
      congr 1; ext i'; exact (hzz' (.inl i') Sum.inl_ne_inr).symm
    dsimp only [Sum.elim_inr] at *
    rw [hinl, norm_sub_rev (a • _), norm_sub_rev (a • _)]
    exact hleft hn b hb0 j _ _ _ (fun j' hj' ↦ hzz' (.inr j') (fun h ↦ hj' (Sum.inr.inj h)))

section MeasurableAndProdPi

variable [MeasurableSpace X]

private lemma integrable_uncurry_of_abs_le {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (Function.uncurry k) (P.prod Q) :=
  Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd p.1 p.2)

/-- Measurability of the three double sums on `(Fin m → X) × (Fin n → X)`. -/
theorem measurable_prod_pi_double_sum {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) (m n : ℕ) :
    Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ ∑ i : Fin m, ∑ j : Fin m, k (p.1 i) (p.1 j)) ∧
    Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ ∑ i : Fin n, ∑ j : Fin n, k (p.2 i) (p.2 j)) ∧
    Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ ∑ i : Fin m, ∑ j : Fin n, k (p.1 i) (p.2 j)) :=
  ⟨Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin m ↦ X) i).comp
      (measurable_fst (α := Fin m → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin m ↦ X) j).comp (measurable_fst (α := Fin m → X)))),
   Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp
      (measurable_snd (β := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X)))),
   Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin m ↦ X) i).comp
      (measurable_fst (α := Fin m → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X))))⟩

/-- Joint measurability of `‖a • sampleFeatureMean hk p.1 - b • sampleFeatureMean hk p.2‖` on
`(Fin m → X) × (Fin n → X)`. -/
theorem measurable_norm_smul_sampleFeatureMean_sub {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) (a b : ℝ) (m n : ℕ) :
    Measurable (fun p : (Fin m → X) × (Fin n → X) ↦
      ‖a • sampleFeatureMean hk p.1 - b • sampleFeatureMean hk p.2‖) := by
  have hsq : (fun p : (Fin m → X) × (Fin n → X) ↦
        ‖a • sampleFeatureMean hk p.1 - b • sampleFeatureMean hk p.2‖) =
      fun p ↦ Real.sqrt (a ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (p.1 i) (p.1 j)) +
        b ^ 2 * ((n : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (p.2 i) (p.2 j)) -
        2 * a * b * ((m : ℝ) * (n : ℝ))⁻¹ * (∑ i, ∑ j, k (p.1 i) (p.2 j))) := by
    ext p
    rw [← Real.sqrt_sq (norm_nonneg _), norm_smul_sampleFeatureMean_sub_sq hk a b p.1 p.2]
  rw [hsq]
  rcases measurable_prod_pi_double_sum hmeas m n with ⟨m11, m22, m12⟩
  exact Real.continuous_sqrt.measurable.comp
    (((m11.const_mul _).add (m22.const_mul _)).sub (m12.const_mul _))

/-- Product-measure integrability of `ξ ↦ f (ξ i) (ξ j)` under `P^n`. -/
theorem integrable_pi_pair_eval {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P : Measure X) [IsProbabilityMeasure P]
    (n : ℕ) (i j : Fin n) :
    Integrable (fun ξ : Fin n → X ↦ f (ξ i) (ξ j)) (Measure.pi fun _ : Fin n ↦ P) := by
  have hm : Measurable (fun ξ : Fin n → X ↦ f (ξ i) (ξ j)) :=
    hf.comp ((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).prodMk
      (measurable_pi_apply (X := fun _ : Fin n ↦ X) j))
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ξ ↦ hbdd (ξ i) (ξ j))

/-- Off-diagonal coordinate expectation under `P^n`: `E[f (ξ i) (ξ j)] = ∬ f dP dP` for `i ≠ j`.
-/
theorem integral_pi_eval_of_ne {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∫ ξ : Fin n → X, f (ξ i) (ξ j) ∂(Measure.pi fun _ : Fin n ↦ P)) =
      ∫ x, ∫ x', f x x' ∂P ∂P := by
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : Fin n ↦ P) hij
    (integrable_pi_pair_eval hf hbdd P n i j)]
  have hinner : ∀ z : Fin n → X, (∫ p : X × X,
      f (Function.update (Function.update z i p.1) j p.2 i)
        (Function.update (Function.update z i p.1) j p.2 j) ∂P.prod P) =
      ∫ p : X × X, f p.1 p.2 ∂P.prod P := fun z ↦ by
    simp only [Function.update_of_ne hij, Function.update_self]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]
  exact integral_prod _ (integrable_uncurry_of_abs_le hf hbdd P P)

/-- Integrability of first-sample kernel entries under `P^m ⊗ Q^n`. -/
theorem integrable_prod_pi_fst {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) (i j : Fin m) :
    Integrable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.1 i) (p.1 j))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) := by
  have hm : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.1 i) (p.1 j)) :=
    hf.comp (((measurable_pi_apply (X := fun _ : Fin m ↦ X) i).comp
      (measurable_fst (α := Fin m → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin m ↦ X) j).comp (measurable_fst (α := Fin m → X))))
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd (p.1 i) (p.1 j))

/-- Integrability of second-sample kernel entries under `P^m ⊗ Q^n`. -/
theorem integrable_prod_pi_snd {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) (i j : Fin n) :
    Integrable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.2 i) (p.2 j))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) := by
  have hm : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.2 i) (p.2 j)) :=
    hf.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp
      (measurable_snd (β := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X))))
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd (p.2 i) (p.2 j))

/-- Integrability of cross-sample kernel entries under `P^m ⊗ Q^n`. -/
theorem integrable_prod_pi_cross {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) (i : Fin m) (j : Fin n) :
    Integrable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.1 i) (p.2 j))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) := by
  have hm : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f (p.1 i) (p.2 j)) :=
    hf.comp (((measurable_pi_apply (X := fun _ : Fin m ↦ X) i).comp
      (measurable_fst (α := Fin m → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X))))
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd (p.1 i) (p.2 j))

/-- Cross-sample single-pair expectation under `P^m ⊗ Q^n`. -/
theorem integral_prod_pi_cross {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) (i : Fin m) (j : Fin n) :
    (∫ p : (Fin m → X) × (Fin n → X), f (p.1 i) (p.2 j)
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      ∫ x, ∫ y, f x y ∂Q ∂P := by
  rw [integral_prod _ (integrable_prod_pi_cross hf hbdd P Q m n i j)]
  have hinner : ∀ ξ : Fin m → X,
      (∫ η : Fin n → X, f (ξ i) (η j) ∂(Measure.pi fun _ : Fin n ↦ Q)) =
        ∫ y, f (ξ i) y ∂Q := fun ξ ↦ by
    have hmap := (measurePreserving_eval (fun _ : Fin n ↦ Q) j).map_eq
    have hm : AEStronglyMeasurable (fun y : X ↦ f (ξ i) y)
        (Measure.map (Function.eval j) (Measure.pi fun _ : Fin n ↦ Q)) := by
      rw [hmap]; exact (hf.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable
    have hi := integral_map (measurable_pi_apply (X := fun _ : Fin n ↦ X) j).aemeasurable hm
    rw [hmap] at hi; exact hi.symm
  simp_rw [hinner]
  have hmapP := (measurePreserving_eval (fun _ : Fin m ↦ P) i).map_eq
  have hout : AEStronglyMeasurable (fun x : X ↦ ∫ y, f x y ∂Q)
      (Measure.map (Function.eval i) (Measure.pi fun _ : Fin m ↦ P)) := by
    rw [hmapP]
    exact (integrable_uncurry_of_abs_le hf hbdd P Q).integral_prod_left.aestronglyMeasurable
  have ho := integral_map (measurable_pi_apply (X := fun _ : Fin m ↦ X) i).aemeasurable hout
  rw [hmapP] at ho; exact ho.symm

/-- Normalized double-sum expectation under `P^n` (`n ≥ 1`). -/
theorem integral_pi_double_sum_eq {f : X → X → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C)
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ 2)⁻¹ * (∫ ξ : Fin n → X, ∑ i : Fin n, ∑ j : Fin n, f (ξ i) (ξ j)
        ∂(Measure.pi fun _ : Fin n ↦ P)) = (∫ x, ∫ x', f x x' ∂P ∂P) +
      (n : ℝ)⁻¹ * ((∫ x, f x x ∂P) - (∫ x, ∫ x', f x x' ∂P ∂P)) := by
  set π := Measure.pi fun _ : Fin n ↦ P
  have hint : ∀ i j : Fin n, Integrable (fun ξ : Fin n → X ↦ f (ξ i) (ξ j)) π :=
    fun i j ↦ integrable_pi_pair_eval hf hbdd P n i j
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  have hinner : ∀ i : Fin n, (∫ ξ, (∑ j : Fin n, f (ξ i) (ξ j)) ∂π) =
      (∫ x, f x x ∂P) + ((n - 1 : ℕ) : ℝ) * (∫ x, ∫ x', f x x' ∂P ∂P) := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ξ, f (ξ i) (ξ j) ∂π) (Finset.mem_univ i)]
    have hdiag : (∫ ξ, f (ξ i) (ξ i) ∂π) = ∫ x, f x x ∂P := by
      have hmap := (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
      have hm : AEStronglyMeasurable (fun x : X ↦ f x x)
          (Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ P)) := by
        rw [hmap]; exact (hf.comp (measurable_id'.prodMk measurable_id')).aestronglyMeasurable
      rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hm]
    have hcongr : (∑ j ∈ Finset.univ.erase i, ∫ ξ, f (ξ i) (ξ j) ∂π) =
        ∑ _j ∈ Finset.univ.erase i, ∫ x, ∫ x', f x x' ∂P ∂P :=
      Finset.sum_congr rfl fun j hj ↦
        integral_pi_eval_of_ne hf hbdd P (Finset.mem_erase.mp hj).1.symm
    rw [hdiag, hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]; ring

/-- Normalized first-sample double-sum expectation under `P^m ⊗ Q^n`. -/
theorem integral_prod_pi_fst_sum {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ 2)⁻¹ * (∫ p : (Fin m → X) × (Fin n → X), ∑ i : Fin m, ∑ j : Fin m, f (p.1 i) (p.1 j)
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      (∫ x, ∫ x', f x x' ∂P ∂P) + (m : ℝ)⁻¹ * ((∫ x, f x x ∂P) - (∫ x, ∫ x', f x x' ∂P ∂P)) := by
  rw [integral_prod _ (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_fst hf hbdd P Q m n i j)]
  simp_rw [integral_const, probReal_univ, one_smul]
  exact integral_pi_double_sum_eq hf hbdd P hm

/-- Normalized second-sample double-sum expectation under `P^m ⊗ Q^n`. -/
theorem integral_prod_pi_snd_sum {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ 2)⁻¹ * (∫ p : (Fin m → X) × (Fin n → X), ∑ i : Fin n, ∑ j : Fin n, f (p.2 i) (p.2 j)
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      (∫ y, ∫ y', f y y' ∂Q ∂Q) + (n : ℝ)⁻¹ * ((∫ y, f y y ∂Q) - (∫ y, ∫ y', f y y' ∂Q ∂Q)) := by
  rw [integral_prod_symm _ (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_snd hf hbdd P Q m n i j)]
  simp_rw [integral_const, probReal_univ, one_smul]
  exact integral_pi_double_sum_eq hf hbdd Q hn

/-- Normalized cross-sample double-sum expectation under `P^m ⊗ Q^n`. -/
theorem integral_prod_pi_cross_sum {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hbdd : ∀ x y, |f x y| ≤ C) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) * (n : ℝ))⁻¹ *
        (∫ p : (Fin m → X) × (Fin n → X), ∑ i : Fin m, ∑ j : Fin n, f (p.1 i) (p.2 j)
          ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      ∫ x, ∫ y, f x y ∂Q ∂P := by
  set μ := (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_prod_pi_cross hf hbdd P Q m n i j]
  have hsum : (∑ i : Fin m, ∫ p, (∑ j : Fin n, f (p.1 i) (p.2 j)) ∂μ) =
      ((m : ℝ) * (n : ℝ)) * ∫ x, ∫ y, f x y ∂Q ∂P := by
    calc (∑ i : Fin m, ∫ p, (∑ j : Fin n, f (p.1 i) (p.2 j)) ∂μ)
        = ∑ i : Fin m, ∑ j : Fin n, ∫ p, f (p.1 i) (p.2 j) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
            integrable_prod_pi_cross hf hbdd P Q m n i j
      _ = ∑ _i : Fin m, ∑ _j : Fin n, ∫ x, ∫ y, f x y ∂Q ∂P :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            integral_prod_pi_cross hf hbdd P Q m n i j
      _ = ((m : ℝ) * (n : ℝ)) * ∫ x, ∫ y, f x y ∂Q ∂P := by simp [mul_assoc]
  have hmn0 : (m : ℝ) * (n : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hmn0, one_mul]

private lemma sumPi_isProbabilityMeasure (P Q : Measure X)
    [hP : IsProbabilityMeasure P] [hQ : IsProbabilityMeasure Q] (m n : ℕ) :
    ∀ i : Fin m ⊕ Fin n, IsProbabilityMeasure (Sum.elim (fun _ ↦ P) (fun _ ↦ Q) i)
  | .inl _ => hP
  | .inr _ => hQ

private lemma sumPi_sigmaFinite (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) :
    ∀ i : Fin m ⊕ Fin n, SigmaFinite (Sum.elim (fun _ ↦ P) (fun _ ↦ Q) i)
  | .inl _ => by dsimp; infer_instance
  | .inr _ => by dsimp; infer_instance

private lemma measurePreserving_sumPi_prod_pi (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (m n : ℕ) :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ X))
      (Measure.pi (Sum.elim (fun _ ↦ P) (fun _ ↦ Q)))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) :=
  @measurePreserving_sumPiEquivProdPi (Fin m) (Fin n) _ _ (fun _ : Fin m ⊕ Fin n ↦ X) _
    (Sum.elim (fun _ ↦ P) (fun _ ↦ Q)) (sumPi_sigmaFinite P Q m n)

/-- Efron–Stein bounded-differences variance bound transported to `P^m ⊗ Q^n`. -/
theorem variance_prod_pi_le_of_boundedDifferencesMMD (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ}
    (f : (Fin m → X) → (Fin n → X) → ℝ)
    (hf : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f p.1 p.2))
    {c : Fin m ⊕ Fin n → ℝ}
    (hbd : HasBoundedDifferencesMMD
      (fun z : Fin m ⊕ Fin n → X ↦ f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))) c) :
    Var[fun p : (Fin m → X) × (Fin n → X) ↦ f p.1 p.2;
      (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)] ≤
      1 / 4 * ∑ r : Fin m ⊕ Fin n, c r ^ 2 := by
  have he := measurePreserving_sumPi_prod_pi P Q m n
  have : ∀ i, IsProbabilityMeasure (Sum.elim (fun _ ↦ P) (fun _ ↦ Q) i) :=
    sumPi_isProbabilityMeasure P Q m n
  rw [← he.map_eq, variance_map hf.aemeasurable he.measurable.aemeasurable]
  exact efronStein_variance_le_of_boundedDifferences (Sum.elim (fun _ ↦ P) (fun _ ↦ Q))
    (hf.comp he.measurable) hbd

/-- `Lᵖ` membership on `P^m ⊗ Q^n` for a bounded-differences two-sample statistic. -/
theorem memLp_prod_pi_of_boundedDifferencesMMD (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m n : ℕ}
    (f : (Fin m → X) → (Fin n → X) → ℝ)
    (hf : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f p.1 p.2))
    {c : Fin m ⊕ Fin n → ℝ}
    (hbd : HasBoundedDifferencesMMD
      (fun z : Fin m ⊕ Fin n → X ↦ f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))) c) :
    MemLp (fun p : (Fin m → X) × (Fin n → X) ↦ f p.1 p.2) 2
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) := by
  have he := measurePreserving_sumPi_prod_pi P Q m n
  have : ∀ i, IsProbabilityMeasure (Sum.elim (fun _ ↦ P) (fun _ ↦ Q) i) :=
    sumPi_isProbabilityMeasure P Q m n
  rw [← he.map_eq, memLp_map_measure_iff hf.aestronglyMeasurable he.measurable.aemeasurable]
  exact HasBoundedDifferencesMMD.memLp (Sum.elim (fun _ ↦ P) (fun _ ↦ Q))
    (hf.comp he.measurable) hbd 2

/-- McDiarmid upper-tail concentration inequality transported to `P^m ⊗ Q^n`. -/
theorem measureReal_sub_integral_ge_prod_pi_le (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m n : ℕ} (f : (Fin m → X) → (Fin n → X) → ℝ)
    (hf : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ f p.1 p.2))
    {c : Fin m ⊕ Fin n → ℝ}
    (hbd : HasBoundedDifferencesMMD
      (fun z : Fin m ⊕ Fin n → X ↦ f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))) c)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)).real
        {p : (Fin m → X) × (Fin n → X) |
          t ≤ f p.1 p.2 - ∫ q : (Fin m → X) × (Fin n → X), f q.1 q.2
            ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))} ≤
      Real.exp (-2 * t ^ 2 / ∑ r : Fin m ⊕ Fin n, c r ^ 2) := by
  let μn : Fin m ⊕ Fin n → Measure X := Sum.elim (fun _ ↦ P) (fun _ ↦ Q)
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ X)
  have he := measurePreserving_sumPi_prod_pi P Q m n
  have : ∀ i, IsProbabilityMeasure (μn i) := sumPi_isProbabilityMeasure P Q m n
  have hint : (∫ z : Fin m ⊕ Fin n → X, f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))
      ∂Measure.pi μn) =
      ∫ q : (Fin m → X) × (Fin n → X), f q.1 q.2
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) := by
    rw [← he.map_eq, integral_map e.measurable.aemeasurable hf.aestronglyMeasurable]; rfl
  have hset : (Measure.pi μn).real {z : Fin m ⊕ Fin n → X |
      t ≤ f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)) -
        ∫ z' : Fin m ⊕ Fin n → X, f (fun i ↦ z' (.inl i)) (fun j ↦ z' (.inr j))
          ∂Measure.pi μn} =
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)).real
        {p : (Fin m → X) × (Fin n → X) |
          t ≤ f p.1 p.2 - ∫ q : (Fin m → X) × (Fin n → X), f q.1 q.2
            ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))} := by
    let S : Set ((Fin m → X) × (Fin n → X)) :=
      {p | t ≤ f p.1 p.2 - ∫ q : (Fin m → X) × (Fin n → X), f q.1 q.2
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))}
    have hs : MeasurableSet S := measurableSet_le measurable_const (hf.sub measurable_const)
    have hmap_apply : (Measure.pi μn) (e ⁻¹' S) =
        ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) S := by
      rw [← Measure.map_apply e.measurable hs, he.map_eq]
    have hpre : {z : Fin m ⊕ Fin n → X |
        t ≤ f (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)) -
          ∫ z' : Fin m ⊕ Fin n → X, f (fun i ↦ z' (.inl i)) (fun j ↦ z' (.inr j))
            ∂Measure.pi μn} = e ⁻¹' S := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, hint]; rfl
    rw [hpre, Measure.real, Measure.real, hmap_apply]
  rw [← hset]
  exact mcdiarmid_pi_ge_of_boundedDifferences μn (hf.comp e.measurable) hbd ht

end MeasurableAndProdPi

end KolmogorovSampleAndProductPi

end PaperLib.ProbabilityTheory
