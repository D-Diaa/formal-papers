/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Stochastic and Dotted Six-Vertex Boltzmann Weights

This module defines the stochastic six-vertex Boltzmann weights `VertexModel.sixVertexWeights`,
their symmetric (dotted) gauge counterpart `VertexModel.sixVertexDotWeights`, and the
spectral-parameter degeneration limits `VertexModel.sixVertexInftyWeights` ($y \to \infty$) and
`VertexModel.sixVertexZeroWeights` ($x \to \infty$), proving conservation, row-stochasticity
(sum-to-unity), extremal frozen boundaries, unitarity, the quantum Yang--Baxter equation (YBE),
gauge rescaling, horizontal-vertical flip symmetry, and complex cobounded limits.

## Main declarations

* `VertexModel.sixVertexWeights`: stochastic six-vertex Boltzmann weights over a field `K`.
* `VertexModel.sixVertexWeights_isConserving`, `VertexModel.sixVertexWeights_isSumToUnityAt`,
  `VertexModel.sixVertexWeights_hasFrozenAt_zero`, `VertexModel.sixVertexWeights_hasFrozenAt_one`,
  `VertexModel.sixVertexWeights_satisfiesUnitarityAt`,
  `VertexModel.sixVertexWeights_satisfiesYBEAt`: structural and integrability properties of the
  stochastic six-vertex model.
* `VertexModel.sixVertexDotWeights`: symmetric (dotted) six-vertex Boltzmann weights, together with
  gauge rescaling `VertexModel.sixVertexDotWeights_eq_scale`, the YBE
  `VertexModel.sixVertexDotWeights_satisfiesYBEAt`, and flip symmetry
  `VertexModel.sixVertexDotWeights_flip`.
* `VertexModel.sixVertexInftyWeights`, `VertexModel.sixVertexZeroWeights`: degenerate six-vertex
  weights at $y \to \infty$ and $x \to \infty$, with cobounded convergence theorems
  `VertexModel.tendsto_sixVertexWeights_cobounded_right` and
  `VertexModel.tendsto_sixVertexWeights_cobounded_left` over `ℂ`.
* `VertexModel.sixVertexWeights_rat_witness`: non-degenerate rational witness at
  $q = 1/2$, $(x, y, z) = (3, 1, 4)$.
-/

public section

open scoped BigOperators Topology

namespace VertexModel

/-! ### 1. Stochastic six-vertex weights -/

private theorem isConserving_ybe_entry_eq_zero {d : ℕ} {K : Type*} [Semiring K]
    {w : VertexWeights d K}
    (hc : w.IsConserving) (x y z : K) {i₁ i₂ i₃ j₁ j₂ j₃ : Fin d}
    (hne : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) ≠ (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)) :
    (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
      w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
      w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁ := by
  have hL :
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        w.weight x y i₂ i₁ k₂ k₁ * w.weight x z i₃ k₁ k₃ j₁ * w.weight y z k₃ k₂ j₃ j₂) = 0 := by
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
      Finset.sum_eq_zero fun k₃ _ ↦ ?_
    by_cases h1 : (i₂ : ℕ) + (i₁ : ℕ) = (k₂ : ℕ) + (k₁ : ℕ)
    · by_cases h2 : (i₃ : ℕ) + (k₁ : ℕ) = (k₃ : ℕ) + (j₁ : ℕ)
      · have h3 : (k₃ : ℕ) + (k₂ : ℕ) ≠ (j₃ : ℕ) + (j₂ : ℕ) := by omega
        simp [hc.eq_zero_of_ne h3]
      · simp [hc.eq_zero_of_ne h2]
    · simp [hc.eq_zero_of_ne h1]
  have hR :
      (∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d,
        w.weight y z i₃ i₂ k₃ k₂ * w.weight x z k₃ i₁ j₃ k₁ * w.weight x y k₂ k₁ j₂ j₁) = 0 := by
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
      Finset.sum_eq_zero fun k₃ _ ↦ ?_
    by_cases h1 : (i₃ : ℕ) + (i₂ : ℕ) = (k₃ : ℕ) + (k₂ : ℕ)
    · by_cases h2 : (k₃ : ℕ) + (i₁ : ℕ) = (j₃ : ℕ) + (k₁ : ℕ)
      · have h3 : (k₂ : ℕ) + (k₁ : ℕ) ≠ (j₂ : ℕ) + (j₁ : ℕ) := by omega
        simp [hc.eq_zero_of_ne h3]
      · simp [hc.eq_zero_of_ne h2]
    · simp [hc.eq_zero_of_ne h1]
  rw [hL, hR]

section Stochastic

variable {K : Type*} [Field K]

private def sixVertexWeightFn (q x y : K) (i j k l : Fin 2) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q * (x - y) / (x - q * y)
  else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then (1 - q) * x / (x - q * y)
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then (1 - q) * y / (x - q * y)
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then (x - y) / (x - q * y)
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
  else 0

/-- The stochastic six-vertex Boltzmann weights with quantization parameter `q` over a field `K`.
The nonzero entries are normalized so that row sums equal `1` whenever `x - q * y ≠ 0`. -/
def sixVertexWeights (q : K) : VertexWeights 2 K where
  weight x y i j k l := sixVertexWeightFn q x y i j k l

/-- Definitional unfolding of `sixVertexWeights`. -/
theorem sixVertexWeights_def (q : K) :
    sixVertexWeights q = ⟨fun x y i j k l ↦
      if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
      else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q * (x - y) / (x - q * y)
      else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then (1 - q) * x / (x - q * y)
      else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then (1 - q) * y / (x - q * y)
      else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then (x - y) / (x - q * y)
      else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
      else 0⟩ := by
  rfl

/-- Evaluation of `sixVertexWeights` on the `(0, 0; 0, 0)` configuration. -/
@[simp]
theorem sixVertexWeights_0000 (q x y : K) :
    (sixVertexWeights q).weight x y 0 0 0 0 = 1 := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Evaluation of `sixVertexWeights` on the `(1, 0; 1, 0)` configuration. -/
@[simp]
theorem sixVertexWeights_1010 (q x y : K) :
    (sixVertexWeights q).weight x y 1 0 1 0 = q * (x - y) / (x - q * y) := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Evaluation of `sixVertexWeights` on the `(1, 0; 0, 1)` configuration. -/
@[simp]
theorem sixVertexWeights_1001 (q x y : K) :
    (sixVertexWeights q).weight x y 1 0 0 1 = (1 - q) * x / (x - q * y) := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Evaluation of `sixVertexWeights` on the `(0, 1; 1, 0)` configuration. -/
@[simp]
theorem sixVertexWeights_0110 (q x y : K) :
    (sixVertexWeights q).weight x y 0 1 1 0 = (1 - q) * y / (x - q * y) := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Evaluation of `sixVertexWeights` on the `(0, 1; 0, 1)` configuration. -/
@[simp]
theorem sixVertexWeights_0101 (q x y : K) :
    (sixVertexWeights q).weight x y 0 1 0 1 = (x - y) / (x - q * y) := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Evaluation of `sixVertexWeights` on the `(1, 1; 1, 1)` configuration. -/
@[simp]
theorem sixVertexWeights_1111 (q x y : K) :
    (sixVertexWeights q).weight x y 1 1 1 1 = 1 := by
  simp [sixVertexWeights, sixVertexWeightFn]

/-- Any configuration violating state-sum conservation has zero weight in `sixVertexWeights`. -/
theorem sixVertexWeights_eq_zero_of_ne (q x y : K) {i j k l : Fin 2}
    (h : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ)) :
    (sixVertexWeights q).weight x y i j k l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | (exfalso; revert h; decide) | simp [sixVertexWeights, sixVertexWeightFn]

/-- The stochastic six-vertex model satisfies state-sum conservation (`i + j = k + l`). -/
theorem sixVertexWeights_isConserving (q : K) :
    (sixVertexWeights q).IsConserving := by
  rw [VertexWeights.isConserving_iff]
  intro x y i j k l h
  exact sixVertexWeights_eq_zero_of_ne q x y h

/-- The stochastic six-vertex model satisfies row-stochasticity (sum-to-unity) whenever
`x - q * y ≠ 0`. -/
theorem sixVertexWeights_isSumToUnityAt {q x y : K} (h : x - q * y ≠ 0) :
    (sixVertexWeights q).IsSumToUnityAt x y := by
  have h' : x - y * q ≠ 0 := by rwa [mul_comm y q]
  rw [VertexWeights.isSumToUnityAt_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, false_and, ↓reduceIte, add_zero, zero_add] <;>
    (field_simp; ring)

/-- State `0` is a frozen boundary state for `sixVertexWeights`. -/
theorem sixVertexWeights_hasFrozenAt_zero {q x y : K} :
    (sixVertexWeights q).HasFrozenAt 0 x y :=
  (sixVertexWeights_isConserving q).hasFrozenAt_zero (sixVertexWeights_0000 q x y)

/-- State `1` is a frozen boundary state for `sixVertexWeights`. -/
theorem sixVertexWeights_hasFrozenAt_one {q x y : K} :
    (sixVertexWeights q).HasFrozenAt 1 x y :=
  (sixVertexWeights_isConserving q).hasFrozenAt_last (sixVertexWeights_1111 q x y)

/-- The stochastic six-vertex model satisfies unitarity $R_{12}(x, y) R_{21}(y, x) = I$
whenever `x - q * y ≠ 0` and `y - q * x ≠ 0`. -/
theorem sixVertexWeights_satisfiesUnitarityAt {q x y : K}
    (h1 : x - q * y ≠ 0) (h2 : y - q * x ≠ 0) :
    (sixVertexWeights q).SatisfiesUnitarityAt x y := by
  rw [VertexWeights.satisfiesUnitarityAt_iff]
  intro i₁ i₂ j₁ j₂
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, false_and, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, and_self]
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

private theorem sixVertexWeights_ybe_charge1_zero {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0)
    {i₂ i₃ j₁ j₂ j₃ : Fin 2}
    (hi : (i₂ : ℕ) + (i₃ : ℕ) = 1)
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 1) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y i₂ 0 k₂ k₁ *
        (sixVertexWeights q).weight x z i₃ k₁ k₃ j₁ *
        (sixVertexWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z i₃ i₂ k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 0 j₃ k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases i₂ <;> fin_cases i₃ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hi hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
       first | (field_simp; ring) | field_simp)

private theorem sixVertexWeights_ybe_charge1_one {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0)
    {j₁ j₂ j₃ : Fin 2}
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 1) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y 0 1 k₂ k₁ *
        (sixVertexWeights q).weight x z 0 k₁ k₃ j₁ *
        (sixVertexWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z 0 0 k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 1 j₃ k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
       first | (field_simp; ring) | field_simp)

private theorem sixVertexWeights_ybe_charge2_zero {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0)
    {j₁ j₂ j₃ : Fin 2}
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 2) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y 1 0 k₂ k₁ *
        (sixVertexWeights q).weight x z 1 k₁ k₃ j₁ *
        (sixVertexWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z 1 1 k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 0 j₃ k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
       first | (field_simp; ring) | field_simp)

private theorem sixVertexWeights_ybe_charge2_one_zero {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0)
    {j₁ j₂ j₃ : Fin 2}
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 2) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y 0 1 k₂ k₁ *
        (sixVertexWeights q).weight x z 1 k₁ k₃ j₁ *
        (sixVertexWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z 1 0 k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 1 j₃ k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, mul_one];
       first | (field_simp; ring) | field_simp)

private theorem sixVertexWeights_ybe_charge2_one_one_101 {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y 1 1 k₂ k₁ *
        (sixVertexWeights q).weight x z 0 k₁ k₃ 1 *
        (sixVertexWeights q).weight y z k₃ k₂ 1 0) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z 0 1 k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 1 1 k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ 0 1 := by
  simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
    zero_ne_one, one_ne_zero, and_true, and_false, false_and, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add, one_mul]
  have hxz' : x - z * q ≠ 0 := by rwa [mul_comm z q]
  have hyz' : y - z * q ≠ 0 := by rwa [mul_comm z q]
  field_simp [hxy, hxz, hyz, hxz', hyz']
  ring

private theorem sixVertexWeights_ybe_charge2_one_one {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0)
    {j₁ j₂ j₃ : Fin 2}
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 2) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight x y 1 1 k₂ k₁ *
        (sixVertexWeights q).weight x z 0 k₁ k₃ j₁ *
        (sixVertexWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexWeights q).weight y z 0 1 k₃ k₂ *
        (sixVertexWeights q).weight x z k₃ 1 j₃ k₁ *
        (sixVertexWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃
  · exfalso; revert hj; decide
  · exfalso; revert hj; decide
  · exfalso; revert hj; decide
  · simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, false_and, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, one_mul]
    field_simp
    ring
  · exfalso; revert hj; decide
  · exact sixVertexWeights_ybe_charge2_one_one_101 hxy hxz hyz
  · simp only [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, false_and, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    exact mul_comm ((x - z) / (x - q * z)) ((y - z) / (y - q * z))
  · exfalso; revert hj; decide

/-- The stochastic six-vertex model satisfies the quantum Yang--Baxter equation at `(x, y, z)`
whenever `x - q * y ≠ 0`, `x - q * z ≠ 0`, and `y - q * z ≠ 0`. -/
theorem sixVertexWeights_satisfiesYBEAt {q x y z : K}
    (hxy : x - q * y ≠ 0) (hxz : x - q * z ≠ 0) (hyz : y - q * z ≠ 0) :
    (sixVertexWeights q).SatisfiesYBEAt x y z := by
  rw [VertexWeights.satisfiesYBEAt_iff]
  intro i₁ i₂ i₃ j₁ j₂ j₃
  by_cases hsum : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)
  · have hi_le : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) ≤ 3 := by
      have := i₁.isLt; have := i₂.isLt; have := i₃.isLt; omega
    rcases Nat.le_iff_lt_or_eq.mp hi_le with hlt | h3
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt2 | h2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with hlt1 | h1
        · have h0 : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = 0 := by omega
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
            fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
            first
            | (exfalso; revert h0 hsum; decide)
            | simp [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn]
        · have hj1 : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 1 := hsum.symm.trans h1
          fin_cases i₁
          · dsimp only at h1
            have hi23 : (i₂ : ℕ) + (i₃ : ℕ) = 1 := by omega
            exact sixVertexWeights_ybe_charge1_zero hxy hxz hyz hi23 hj1
          · dsimp only at h1
            have hi2 : i₂ = 0 := Fin.ext (by omega)
            have hi3 : i₃ = 0 := Fin.ext (by omega)
            subst hi2; subst hi3
            exact sixVertexWeights_ybe_charge1_one hxy hxz hyz hj1
      · have hj2 : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 2 := hsum.symm.trans h2
        fin_cases i₁
        · dsimp only at h2
          have hi2 : i₂ = 1 := Fin.ext (by have := i₂.isLt; have := i₃.isLt; omega)
          have hi3 : i₃ = 1 := Fin.ext (by have := i₂.isLt; have := i₃.isLt; omega)
          subst hi2; subst hi3
          exact sixVertexWeights_ybe_charge2_zero hxy hxz hyz hj2
        · dsimp only at h2
          fin_cases i₂
          · dsimp only at h2
            have hi3 : i₃ = 1 := Fin.ext (by have := i₃.isLt; omega)
            subst hi3
            exact sixVertexWeights_ybe_charge2_one_zero hxy hxz hyz hj2
          · dsimp only at h2
            have hi3 : i₃ = 0 := Fin.ext (by omega)
            subst hi3
            exact sixVertexWeights_ybe_charge2_one_one hxy hxz hyz hj2
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
        fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
        first
        | (exfalso; revert h3 hsum; decide)
        | simp [Fin.sum_univ_two, sixVertexWeights, sixVertexWeightFn]
  · exact isConserving_ybe_entry_eq_zero (sixVertexWeights_isConserving q) x y z hsum

end Stochastic

/-! ### 2. Dotted (symmetric-gauge) six-vertex weights -/

section Dotted

variable {K : Type*} [Field K]

private def sixVertexDotWeightFn (q x y : K) (i j k l : Fin 2) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then (x - q * y) / (x - y)
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q
  else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then (1 - q) * x / (x - y)
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then (1 - q) * y / (x - y)
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then (x - q * y) / (x - y)
  else 0

/-- The dotted (symmetric-gauge) six-vertex Boltzmann weights with quantization parameter `q`,
obtained by normalizing the `(0, 1; 0, 1)` configuration to weight `1`. -/
def sixVertexDotWeights (q : K) : VertexWeights 2 K where
  weight x y i j k l := sixVertexDotWeightFn q x y i j k l

/-- Definitional unfolding of `sixVertexDotWeights`. -/
theorem sixVertexDotWeights_def (q : K) :
    sixVertexDotWeights q = ⟨fun x y i j k l ↦
      if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then (x - q * y) / (x - y)
      else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q
      else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then (1 - q) * x / (x - y)
      else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then (1 - q) * y / (x - y)
      else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1
      else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then (x - q * y) / (x - y)
      else 0⟩ := by
  rfl

/-- Evaluation of `sixVertexDotWeights` on the `(0, 0; 0, 0)` configuration. -/
@[simp]
theorem sixVertexDotWeights_0000 (q x y : K) :
    (sixVertexDotWeights q).weight x y 0 0 0 0 = (x - q * y) / (x - y) := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Evaluation of `sixVertexDotWeights` on the `(1, 0; 1, 0)` configuration. -/
@[simp]
theorem sixVertexDotWeights_1010 (q x y : K) :
    (sixVertexDotWeights q).weight x y 1 0 1 0 = q := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Evaluation of `sixVertexDotWeights` on the `(1, 0; 0, 1)` configuration. -/
@[simp]
theorem sixVertexDotWeights_1001 (q x y : K) :
    (sixVertexDotWeights q).weight x y 1 0 0 1 = (1 - q) * x / (x - y) := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Evaluation of `sixVertexDotWeights` on the `(0, 1; 1, 0)` configuration. -/
@[simp]
theorem sixVertexDotWeights_0110 (q x y : K) :
    (sixVertexDotWeights q).weight x y 0 1 1 0 = (1 - q) * y / (x - y) := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Evaluation of `sixVertexDotWeights` on the `(0, 1; 0, 1)` configuration. -/
@[simp]
theorem sixVertexDotWeights_0101 (q x y : K) :
    (sixVertexDotWeights q).weight x y 0 1 0 1 = 1 := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Evaluation of `sixVertexDotWeights` on the `(1, 1; 1, 1)` configuration. -/
@[simp]
theorem sixVertexDotWeights_1111 (q x y : K) :
    (sixVertexDotWeights q).weight x y 1 1 1 1 = (x - q * y) / (x - y) := by
  simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- Any configuration violating state-sum conservation has zero weight in `sixVertexDotWeights`. -/
theorem sixVertexDotWeights_eq_zero_of_ne (q x y : K) {i j k l : Fin 2}
    (h : (i : ℕ) + (j : ℕ) ≠ (k : ℕ) + (l : ℕ)) :
    (sixVertexDotWeights q).weight x y i j k l = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | (exfalso; revert h; decide) | simp [sixVertexDotWeights, sixVertexDotWeightFn]

/-- The dotted six-vertex model satisfies state-sum conservation (`i + j = k + l`). -/
theorem sixVertexDotWeights_isConserving (q : K) :
    (sixVertexDotWeights q).IsConserving := by
  rw [VertexWeights.isConserving_iff]
  intro x y i j k l h
  exact sixVertexDotWeights_eq_zero_of_ne q x y h

/-- State `0` is a frozen boundary state for `sixVertexDotWeights` whenever
`(x - q * y) / (x - y) = 1`. -/
theorem sixVertexDotWeights_hasFrozenAt_zero {q x y : K}
    (h0 : (x - q * y) / (x - y) = 1) :
    (sixVertexDotWeights q).HasFrozenAt 0 x y :=
  (sixVertexDotWeights_isConserving q).hasFrozenAt_zero h0

/-- State `1` is a frozen boundary state for `sixVertexDotWeights` whenever
`(x - q * y) / (x - y) = 1`. -/
theorem sixVertexDotWeights_hasFrozenAt_one {q x y : K}
    (h1 : (x - q * y) / (x - y) = 1) :
    (sixVertexDotWeights q).HasFrozenAt 1 x y :=
  (sixVertexDotWeights_isConserving q).hasFrozenAt_last h1

/-- Pointwise gauge-rescaling relation between `sixVertexDotWeights` and `sixVertexWeights`. -/
theorem sixVertexDotWeights_weight_eq_mul {q x y : K}
    (hxy : x - y ≠ 0) (hq : x - q * y ≠ 0) (i j k l : Fin 2) :
    (sixVertexDotWeights q).weight x y i j k l =
      ((x - q * y) / (x - y)) * (sixVertexWeights q).weight x y i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [sixVertexDotWeights, sixVertexDotWeightFn, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, ↓reduceIte, mul_zero, mul_one] <;>
    field_simp

/-- Single-vertex auxiliary matrix identity expressing `sixVertexDotWeights` as a scalar gauge
rescaling of `sixVertexWeights`. -/
theorem sixVertexDotWeights_eq_scale {q x y : K}
    (hxy : x - y ≠ 0) (hq : x - q * y ≠ 0) :
    (sixVertexDotWeights q).vertexMat x y =
      ((sixVertexWeights q).scale (fun a b ↦ (a - q * b) / (a - b))).vertexMat x y := by
  ext j l
  simp [sixVertexDotWeights_weight_eq_mul hxy hq]

/-- The dotted six-vertex model satisfies the quantum Yang--Baxter equation at `(x, y, z)`
whenever the six denominators `x - y`, `x - z`, `y - z`, `x - q * y`, `x - q * z`, and
`y - q * z` are nonzero. -/
theorem sixVertexDotWeights_satisfiesYBEAt {q x y z : K}
    (hxy : x - y ≠ 0) (hxz : x - z ≠ 0) (hyz : y - z ≠ 0)
    (hqxy : x - q * y ≠ 0) (hqxz : x - q * z ≠ 0) (hqyz : y - q * z ≠ 0) :
    (sixVertexDotWeights q).SatisfiesYBEAt x y z := by
  have hScale :=
    (sixVertexWeights_satisfiesYBEAt hqxy hqxz hqyz).scale (fun a b ↦ (a - q * b) / (a - b))
  rw [VertexWeights.satisfiesYBEAt_iff] at hScale ⊢
  intro i₁ i₂ i₃ j₁ j₂ j₃
  have hEntry := hScale i₁ i₂ i₃ j₁ j₂ j₃
  simp only [VertexWeights.scale_weight,
    ← sixVertexDotWeights_weight_eq_mul hxy hqxy,
    ← sixVertexDotWeights_weight_eq_mul hxz hqxz,
    ← sixVertexDotWeights_weight_eq_mul hyz hqyz] at hEntry
  exact hEntry

/-- Horizontal-vertical flip symmetry relating `sixVertexDotWeights` at `(x, y)` to
`sixVertexWeights` at `(x⁻¹, q⁻¹ * y⁻¹)`. -/
theorem sixVertexDotWeights_flip {q x y : K}
    (hq : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) (i j k l : Fin 2) :
    (sixVertexDotWeights q).weight x y i j k l =
      (-1 : K) ^ ((i : ℤ) - (k : ℤ)) * q ^ (1 - (j : ℕ)) *
        (sixVertexWeights q).weight x⁻¹ (q⁻¹ * y⁻¹) k (1 - j) i (1 - l) := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hxy).symm
  have hxy' : x⁻¹ - q * (q⁻¹ * y⁻¹) ≠ 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul, inv_sub_inv hx hy]
    exact div_ne_zero hyx (mul_ne_zero hx hy)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [sixVertexDotWeights, sixVertexDotWeightFn, sixVertexWeights, sixVertexWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, ↓reduceIte, sub_self, zpow_zero,
      Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, one_mul, mul_one, mul_zero, sub_zero] <;>
    (field_simp [hxy, hyx, hxy']; ring)

end Dotted

/-! ### 3. Degenerate limit weights (`y → ∞` and `x → ∞`) -/

section DegenerateLimits

section InftyWeights

variable {K : Type*} [Field K]

private def sixVertexInftyWeightFn (q : K) (i j k l : Fin 2) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then 1
  else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then 0
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then -(1 - q) / q
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1 / q
  else 0

/-- The degenerate six-vertex Boltzmann weights obtained in the spectral-parameter limit
$y \to \infty$ of `sixVertexWeights`. -/
def sixVertexInftyWeights (q : K) : VertexWeights 2 K where
  weight _ _ i j k l := sixVertexInftyWeightFn q i j k l

/-- Definitional unfolding of `sixVertexInftyWeights`. -/
theorem sixVertexInftyWeights_def (q : K) :
    sixVertexInftyWeights q = ⟨fun _ _ i j k l ↦
      if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
      else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
      else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then 1
      else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then 0
      else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then -(1 - q) / q
      else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1 / q
      else 0⟩ := by
  rfl

/-- Evaluation of `sixVertexInftyWeights` on the `(0, 0; 0, 0)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_0000 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 0 0 0 0 = 1 := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- Evaluation of `sixVertexInftyWeights` on the `(1, 0; 1, 0)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_1010 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 1 0 1 0 = 1 := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- Evaluation of `sixVertexInftyWeights` on the `(1, 0; 0, 1)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_1001 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 1 0 0 1 = 0 := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- Evaluation of `sixVertexInftyWeights` on the `(0, 1; 1, 0)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_0110 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 0 1 1 0 = -(1 - q) / q := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- Evaluation of `sixVertexInftyWeights` on the `(0, 1; 0, 1)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_0101 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 0 1 0 1 = 1 / q := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- Evaluation of `sixVertexInftyWeights` on the `(1, 1; 1, 1)` configuration. -/
@[simp]
theorem sixVertexInftyWeights_1111 (q x y : K) :
    (sixVertexInftyWeights q).weight x y 1 1 1 1 = 1 := by
  simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- The $y \to \infty$ degenerate six-vertex weights satisfy state-sum conservation. -/
theorem sixVertexInftyWeights_isConserving (q : K) :
    (sixVertexInftyWeights q).IsConserving := by
  rw [VertexWeights.isConserving_iff]
  intro x y i j k l h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | (exfalso; revert h; decide) | simp [sixVertexInftyWeights, sixVertexInftyWeightFn]

/-- State `0` is a frozen boundary state for `sixVertexInftyWeights`. -/
theorem sixVertexInftyWeights_hasFrozenAt_zero {q x y : K} :
    (sixVertexInftyWeights q).HasFrozenAt 0 x y :=
  (sixVertexInftyWeights_isConserving q).hasFrozenAt_zero (sixVertexInftyWeights_0000 q x y)

/-- State `1` is a frozen boundary state for `sixVertexInftyWeights`. -/
theorem sixVertexInftyWeights_hasFrozenAt_one {q x y : K} :
    (sixVertexInftyWeights q).HasFrozenAt 1 x y :=
  (sixVertexInftyWeights_isConserving q).hasFrozenAt_last (sixVertexInftyWeights_1111 q x y)

private theorem sixVertexInftyWeights_id1 {q : K} (hq : q ≠ 0) :
    -(1 - q) / q * (-(1 - q) / q) + 1 / q * (-(1 - q) / q) = -(1 - q) / q := by
  field_simp [hq]
  ring

private theorem sixVertexInftyWeights_id2 {q : K} (hq : q ≠ 0) :
    -(1 - q) / q = 1 / q * (-(1 - q) / q) + -(1 - q) / q * (-(1 - q) / q) := by
  field_simp [hq]
  ring

private theorem sixVertexInftyWeights_ybe_charge1 {q x y z : K} (hq : q ≠ 0)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 2}
    (hi : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = 1)
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 1) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexInftyWeights q).weight x y i₂ i₁ k₂ k₁ *
        (sixVertexInftyWeights q).weight x z i₃ k₁ k₃ j₁ *
        (sixVertexInftyWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexInftyWeights q).weight y z i₃ i₂ k₃ k₂ *
        (sixVertexInftyWeights q).weight x z k₃ i₁ j₃ k₁ *
        (sixVertexInftyWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hi hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]; done)
    | (simp only [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
       first
       | exact sixVertexInftyWeights_id1 hq
       | exact mul_comm (-(1 - q) / q) (1 / q))

private theorem sixVertexInftyWeights_ybe_charge2 {q x y z : K} (hq : q ≠ 0)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 2}
    (hi : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = 2)
    (hj : (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ) = 2) :
    (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexInftyWeights q).weight x y i₂ i₁ k₂ k₁ *
        (sixVertexInftyWeights q).weight x z i₃ k₁ k₃ j₁ *
        (sixVertexInftyWeights q).weight y z k₃ k₂ j₃ j₂) =
    ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
      (sixVertexInftyWeights q).weight y z i₃ i₂ k₃ k₂ *
        (sixVertexInftyWeights q).weight x z k₃ i₁ j₃ k₁ *
        (sixVertexInftyWeights q).weight x y k₂ k₁ j₂ j₁ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
    fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    first
    | (exfalso; revert hi hj; decide)
    | (simp only [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]; done)
    | (simp only [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn,
        Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, false_and, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
       first
       | exact sixVertexInftyWeights_id2 hq
       | exact mul_comm (1 / q) (-(1 - q) / q))

/-- The $y \to \infty$ degenerate six-vertex weights satisfy the quantum Yang--Baxter equation
whenever `q ≠ 0`. -/
theorem sixVertexInftyWeights_satisfiesYBEAt {q x y z : K} (hq : q ≠ 0) :
    (sixVertexInftyWeights q).SatisfiesYBEAt x y z := by
  rw [VertexWeights.satisfiesYBEAt_iff]
  intro i₁ i₂ i₃ j₁ j₂ j₃
  by_cases hsum : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = (j₁ : ℕ) + (j₂ : ℕ) + (j₃ : ℕ)
  · have hi_le : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) ≤ 3 := by
      have := i₁.isLt; have := i₂.isLt; have := i₃.isLt; omega
    rcases Nat.le_iff_lt_or_eq.mp hi_le with hlt | h3
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt2 | h2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with hlt1 | h1
        · have h0 : (i₁ : ℕ) + (i₂ : ℕ) + (i₃ : ℕ) = 0 := by omega
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
            fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
            first
            | (exfalso; revert h0 hsum; decide)
            | simp [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn]
        · exact sixVertexInftyWeights_ybe_charge1 hq h1 (hsum.symm.trans h1)
      · exact sixVertexInftyWeights_ybe_charge2 hq h2 (hsum.symm.trans h2)
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;>
        fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
        first
        | (exfalso; revert h3 hsum; decide)
        | simp [Fin.sum_univ_two, sixVertexInftyWeights, sixVertexInftyWeightFn]
  · exact isConserving_ybe_entry_eq_zero (sixVertexInftyWeights_isConserving q) x y z hsum

/-- As `y` tends to `Bornology.cobounded ℂ` ($y \to \infty$), the stochastic six-vertex weights
`(sixVertexWeights q).weight x y i j k l` converge to `(sixVertexInftyWeights q).weight x 0 i j k l`
for every `q ≠ 0`. -/
theorem tendsto_sixVertexWeights_cobounded_right {q x : ℂ} (hq : q ≠ 0) (i j k l : Fin 2) :
    Filter.Tendsto (fun y : ℂ ↦ (sixVertexWeights q).weight x y i j k l)
      (Bornology.cobounded ℂ) (𝓝 ((sixVertexInftyWeights q).weight x 0 i j k l)) := by
  have hinv : Filter.Tendsto (fun y : ℂ ↦ y⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hne : ∀ᶠ y : ℂ in Bornology.cobounded ℂ, y ≠ 0 :=
    ((Filter.tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin).mono
      fun y hy ↦ inv_inv y ▸ inv_ne_zero hy
  have hden : Filter.Tendsto (fun y : ℂ ↦ x * y⁻¹ - q) (Bornology.cobounded ℂ) (𝓝 (-q)) := by
    simpa using ((tendsto_const_nhds (x := x)).mul hinv).sub (tendsto_const_nhds (x := q))
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [sixVertexWeights, sixVertexWeightFn, sixVertexInftyWeights, sixVertexInftyWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, ↓reduceIte] <;>
    try exact tendsto_const_nhds
  · have hnum : Filter.Tendsto (fun y : ℂ ↦ x * y⁻¹ - 1) (Bornology.cobounded ℂ) (𝓝 (-1)) := by
      simpa using ((tendsto_const_nhds (x := x)).mul hinv).sub (tendsto_const_nhds (x := 1))
    have hlim := hnum.div hden (neg_ne_zero.mpr hq)
    rw [neg_div_neg_eq] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with y hy
    dsimp only [Pi.div_apply]
    field_simp
  · have hlim := (tendsto_const_nhds (x := 1 - q)).div hden (neg_ne_zero.mpr hq)
    rw [div_neg, ← neg_div] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with y hy
    dsimp only [Pi.div_apply]
    field_simp
  · have hnum : Filter.Tendsto (fun y : ℂ ↦ (1 - q) * x * y⁻¹)
        (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 - q) * x)).mul hinv
    have hlim := hnum.div hden (neg_ne_zero.mpr hq)
    rw [zero_div] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with y hy
    dsimp only [Pi.div_apply]
    field_simp
  · have hnum : Filter.Tendsto (fun y : ℂ ↦ q * (x * y⁻¹ - 1))
        (Bornology.cobounded ℂ) (𝓝 (-q)) := by
      simpa using (tendsto_const_nhds (x := q)).mul
        (((tendsto_const_nhds (x := x)).mul hinv).sub (tendsto_const_nhds (x := 1)))
    have hlim := hnum.div hden (neg_ne_zero.mpr hq)
    rw [neg_div_neg_eq, div_self hq] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with y hy
    dsimp only [Pi.div_apply]
    field_simp

end InftyWeights

section ZeroWeights

variable {K : Type*} [CommRing K]

private def sixVertexZeroWeightFn (q : K) (i j k l : Fin 2) : K :=
  if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
  else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q
  else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then 1 - q
  else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then 0
  else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1
  else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
  else 0

/-- The degenerate six-vertex Boltzmann weights obtained in the spectral-parameter limit
$x \to \infty$ (equivalently $y / x \to 0$) of `sixVertexWeights`. -/
def sixVertexZeroWeights (q : K) : VertexWeights 2 K where
  weight _ _ i j k l := sixVertexZeroWeightFn q i j k l

/-- Definitional unfolding of `sixVertexZeroWeights`. -/
theorem sixVertexZeroWeights_def (q : K) :
    sixVertexZeroWeights q = ⟨fun _ _ i j k l ↦
      if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then 1
      else if i = 1 ∧ j = 0 ∧ k = 1 ∧ l = 0 then q
      else if i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1 then 1 - q
      else if i = 0 ∧ j = 1 ∧ k = 1 ∧ l = 0 then 0
      else if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1 then 1
      else if i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 then 1
      else 0⟩ := by
  rfl

/-- Evaluation of `sixVertexZeroWeights` on the `(0, 0; 0, 0)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_0000 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 0 0 0 0 = 1 := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- Evaluation of `sixVertexZeroWeights` on the `(1, 0; 1, 0)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_1010 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 1 0 1 0 = q := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- Evaluation of `sixVertexZeroWeights` on the `(1, 0; 0, 1)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_1001 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 1 0 0 1 = 1 - q := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- Evaluation of `sixVertexZeroWeights` on the `(0, 1; 1, 0)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_0110 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 0 1 1 0 = 0 := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- Evaluation of `sixVertexZeroWeights` on the `(0, 1; 0, 1)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_0101 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 0 1 0 1 = 1 := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- Evaluation of `sixVertexZeroWeights` on the `(1, 1; 1, 1)` configuration. -/
@[simp]
theorem sixVertexZeroWeights_1111 (q x y : K) :
    (sixVertexZeroWeights q).weight x y 1 1 1 1 = 1 := by
  simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- The $x \to \infty$ degenerate six-vertex weights satisfy state-sum conservation. -/
theorem sixVertexZeroWeights_isConserving (q : K) :
    (sixVertexZeroWeights q).IsConserving := by
  rw [VertexWeights.isConserving_iff]
  intro x y i j k l h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | (exfalso; revert h; decide) | simp [sixVertexZeroWeights, sixVertexZeroWeightFn]

/-- As `x` tends to `Bornology.cobounded ℂ` ($x \to \infty$), the stochastic six-vertex weights
`(sixVertexWeights q).weight x y i j k l` converge to
`(sixVertexZeroWeights q).weight 0 y i j k l`. -/
theorem tendsto_sixVertexWeights_cobounded_left (q y : ℂ) (i j k l : Fin 2) :
    Filter.Tendsto (fun x : ℂ ↦ (sixVertexWeights q).weight x y i j k l)
      (Bornology.cobounded ℂ) (𝓝 ((sixVertexZeroWeights q).weight 0 y i j k l)) := by
  have hinv : Filter.Tendsto (fun x : ℂ ↦ x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hne : ∀ᶠ x : ℂ in Bornology.cobounded ℂ, x ≠ 0 :=
    ((Filter.tendsto_inv₀_cobounded' (α := ℂ)).eventually self_mem_nhdsWithin).mono
      fun x hx ↦ inv_inv x ▸ inv_ne_zero hx
  have hden : Filter.Tendsto (fun x : ℂ ↦ 1 - q * y * x⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).sub ((tendsto_const_nhds (x := q * y)).mul hinv)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [sixVertexWeights, sixVertexWeightFn, sixVertexZeroWeights, sixVertexZeroWeightFn,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_true, and_false, ↓reduceIte] <;>
    try exact tendsto_const_nhds
  · have hnum : Filter.Tendsto (fun x : ℂ ↦ 1 - y * x⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := 1)).sub ((tendsto_const_nhds (x := y)).mul hinv)
    have hlim := hnum.div hden one_ne_zero
    rw [div_one] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with x hx
    dsimp only [Pi.div_apply]
    field_simp
  · have hnum : Filter.Tendsto (fun x : ℂ ↦ (1 - q) * y * x⁻¹)
        (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 - q) * y)).mul hinv
    have hlim := hnum.div hden one_ne_zero
    rw [zero_div] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with x hx
    dsimp only [Pi.div_apply]
    field_simp
  · have hlim := (tendsto_const_nhds (x := 1 - q)).div hden one_ne_zero
    rw [div_one] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with x hx
    dsimp only [Pi.div_apply]
    field_simp
  · have hnum : Filter.Tendsto (fun x : ℂ ↦ q * (1 - y * x⁻¹))
        (Bornology.cobounded ℂ) (𝓝 q) := by
      simpa using (tendsto_const_nhds (x := q)).mul
        ((tendsto_const_nhds (x := 1)).sub ((tendsto_const_nhds (x := y)).mul hinv))
    have hlim := hnum.div hden one_ne_zero
    rw [div_one] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hne] with x hx
    dsimp only [Pi.div_apply]
    field_simp

end ZeroWeights

end DegenerateLimits

/-! ### 4. Concrete rational witnesses -/

section Witnesses

/-- Concrete rational witness at `q = 1/2`, `x = 3`, `y = 1`, `z = 4` demonstrating simultaneous
satisfaction of conservation, row-stochasticity, frozen boundaries at `0` and `1`, unitarity,
and the quantum Yang--Baxter equation for `sixVertexWeights`. -/
theorem sixVertexWeights_rat_witness :
    let q : ℚ := 1 / 2
    let x : ℚ := 3
    let y : ℚ := 1
    let z : ℚ := 4
    (sixVertexWeights q).IsConserving ∧
      (sixVertexWeights q).IsSumToUnityAt x y ∧
      (sixVertexWeights q).HasFrozenAt 0 x y ∧
      (sixVertexWeights q).HasFrozenAt 1 x y ∧
      (sixVertexWeights q).SatisfiesUnitarityAt x y ∧
      (sixVertexWeights q).SatisfiesYBEAt x y z := by
  dsimp only
  refine ⟨sixVertexWeights_isConserving _,
    sixVertexWeights_isSumToUnityAt (by norm_num),
    sixVertexWeights_hasFrozenAt_zero,
    sixVertexWeights_hasFrozenAt_one,
    sixVertexWeights_satisfiesUnitarityAt (by norm_num) (by norm_num),
    sixVertexWeights_satisfiesYBEAt (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative separation witness: `sixVertexWeights (1 / 2 : ℚ)` is distinct from the
straight-through model `identityWeights 2 ℚ`. -/
theorem sixVertexWeights_ne_identityWeights :
    sixVertexWeights (1 / 2 : ℚ) ≠ identityWeights 2 ℚ := by
  intro h
  have hEntry :=
    congr_fun₂ (congr_fun₂ (congr_arg VertexWeights.weight h) (2 : ℚ) (1 : ℚ)) 1 0
  have hEntry' := congr_fun₂ hEntry 0 1
  simp only [sixVertexWeights_1001, identityWeights_weight, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, false_and, ↓reduceIte] at hEntry'
  norm_num at hEntry'

/-- Negative separation witness: `sixVertexWeights (1 / 2 : ℚ)` is distinct from the
path-crossing permutation model `swapWeights 2 ℚ`. -/
theorem sixVertexWeights_ne_swapWeights :
    sixVertexWeights (1 / 2 : ℚ) ≠ swapWeights 2 ℚ := by
  intro h
  have hEntry :=
    congr_fun₂ (congr_fun₂ (congr_arg VertexWeights.weight h) (2 : ℚ) (1 : ℚ)) 1 0
  have hEntry' := congr_fun₂ hEntry 1 0
  simp only [sixVertexWeights_1010, swapWeights_weight, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, false_and, ↓reduceIte] at hEntry'
  norm_num at hEntry'

end Witnesses

end VertexModel
