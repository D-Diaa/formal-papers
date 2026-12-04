/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Data.Fintype.OrderStatistic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered Weighted Averaging Functionals and Binary Sorting Representations

Ordered weighted sums (`PaperLib.Optimization.orderedWeightedSum`) and normalized ordered weighted
averages (`PaperLib.Optimization.orderedWeightedAvg`) on arbitrary finite index types `ι`, together
with standard rank-weight families, the Boland--Domínguez--Puerto binary sorting-assignment
representation, Hardy--Littlewood rearrangement maximization, convexity under nondecreasing weights,
and concrete finite-dimensional separation and non-convexity witnesses:

1. **Ordered weighted sums, averages, and standard weight families**: `orderedWeightedSum` and
   `orderedWeightedAvg` defined canonically via `Fintype.orderStatistic`, together with
   `medianWeights`, `kCentrumWeights`, and `kTrimmedWeights` and their exact weight sums and
   pairwise specializations.
2. **Algebraic identities and order properties**: arithmetic sum/mean recovery at `medianWeights`,
   reindexing invariance along equivalences `ι' ≃ ι`, linearity in weights, nonnegative scalar
   homogeneity, constant-shift equivariance, and monotonicity in the cost vector under nonnegative
   weights.
3. **Boland--Domínguez--Puerto binary sorting-assignment representation**:
   `IsBinarySortingAssignment` characterizing binary assignment matrices `xSort : α → Fin n → ℝ`
   with sorted slot costs, equivalence between adjacent and global slot-cost monotonicity, and
   existence and slot-cost uniqueness in injective-selection, `Finset`-subset, and
   facility-allocation (`σ : ι → β`) forms.
4. **Rearrangement maximization and convexity**: maximization of `∑ ℓ, w ℓ * v (e ℓ)` over all
   bijections `e : Fin (Fintype.card ι) ≃ ι` when `Monotone w`, attainment by a sorting bijection,
   subadditivity, and convexity of `orderedWeightedSum w` and `orderedWeightedAvg w` on `ι → ℝ`.
5. **Low-dimensional separation and sharpness witnesses**: strict separation of median, `k`-centrum,
   and trimmed sums and averages on `Fin 3`, and failure of convexity on `Fin 2` for decreasing
   weights `![1, 0]`.

## Main definitions

- `PaperLib.Optimization.orderedWeightedSum`: ordered weighted sum of `v : ι → ℝ` with rank
  weights `w : Fin (Fintype.card ι) → ℝ`.
- `PaperLib.Optimization.orderedWeightedAvg`: normalized ordered weighted average.
- `PaperLib.Optimization.medianWeights`: constant unit weights `(1, …, 1)` on `Fin n`.
- `PaperLib.Optimization.kCentrumWeights`: `k`-centrum rank weights assigning `1` to the `k`
  largest positions.
- `PaperLib.Optimization.kTrimmedWeights`: `(k₁, k₂)`-trimmed rank weights discarding extreme tails.
- `PaperLib.Optimization.IsBinarySortingAssignment`: Boland--Domínguez--Puerto binary sorting
  assignment predicate on `α → Fin n → ℝ`.

## Main results

- **Ordered weighted functionals & weight families**:
  `PaperLib.Optimization.orderedWeightedSum_def`, `PaperLib.Optimization.orderedWeightedAvg_def`,
  `PaperLib.Optimization.sum_medianWeights`, `PaperLib.Optimization.sum_kCentrumWeights`,
  `PaperLib.Optimization.monotone_kCentrumWeights`, `PaperLib.Optimization.sum_kTrimmedWeights`.
- **Algebraic & order APIs**: `PaperLib.Optimization.orderedWeightedSum_medianWeights`,
  `PaperLib.Optimization.orderedWeightedAvg_medianWeights`,
  `PaperLib.Optimization.orderedWeightedSum_comp_equiv`,
  `PaperLib.Optimization.orderedWeightedAvg_comp_equiv`,
  `PaperLib.Optimization.orderedWeightedSum_const`,
  `PaperLib.Optimization.orderedWeightedAvg_const`,
  `PaperLib.Optimization.orderedWeightedSum_zero_left`,
  `PaperLib.Optimization.orderedWeightedSum_zero_right`,
  `PaperLib.Optimization.orderedWeightedSum_add_left`,
  `PaperLib.Optimization.orderedWeightedSum_smul_left`,
  `PaperLib.Optimization.orderedWeightedSum_smul_nonneg`,
  `PaperLib.Optimization.orderedWeightedSum_add_const`,
  `PaperLib.Optimization.orderedWeightedAvg_add_const`,
  `PaperLib.Optimization.orderStatistic_mono_fn`, `PaperLib.Optimization.orderedWeightedSum_mono`,
  `PaperLib.Optimization.orderedWeightedAvg_mono`.
- **Boland binary sorting representations**:
  `PaperLib.Optimization.isBinarySortingAssignment_iff`,
  `PaperLib.Optimization.isBinarySortingAssignment_iff_monotone`,
  `PaperLib.Optimization.exists_isBinarySortingAssignment_of_injective`,
  `PaperLib.Optimization.sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_injective`,
  `PaperLib.Optimization.sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_injective`,
  `PaperLib.Optimization.exists_isBinarySortingAssignment_of_finset`,
  `PaperLib.Optimization.sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_finset`,
  `PaperLib.Optimization.sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_finset`,
  `PaperLib.Optimization.exists_isBinarySortingAssignment_of_map`,
  `PaperLib.Optimization.sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_map`,
  `PaperLib.Optimization.sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_map`.
- **Rearrangement maximization, convexity & witnesses**:
  `PaperLib.Optimization.exists_sorting_equiv_orderedWeightedSum`,
  `PaperLib.Optimization.sum_mul_comp_equiv_le_orderedWeightedSum`,
  `PaperLib.Optimization.isGreatest_orderedWeightedSum`,
  `PaperLib.Optimization.orderedWeightedSum_add_le`,
  `PaperLib.Optimization.convexOn_orderedWeightedSum`,
  `PaperLib.Optimization.convexOn_orderedWeightedAvg`,
  `PaperLib.Optimization.convexOn_orderedWeightedSum_kCentrumWeights`,
  `PaperLib.Optimization.orderedWeighted_fin3_criteria_separation`,
  `PaperLib.Optimization.not_convexOn_orderedWeightedSum_fin2`.

## References

- S. Nickel and J. Puerto, *Location Theory: A Unified Approach*, Springer, Berlin, 2005,
  ISBN `978-3-540-24321-2`.
- J. Puerto and A. Tamir, *Locating tree-shaped facilities using the ordered median objective*,
  Mathematical Programming **102** (2005), no. 2, 313–338, `doi:10.1007/s10107-004-0547-2`.
- J. Puerto, A. M. Rodríguez-Chía, and A. Tamir, *Minimax regret single-facility ordered median
  location problems on networks*, INFORMS Journal on Computing **21** (2009), no. 1, 77–87,
  `doi:10.1287/ijoc.1080.0280`.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Springer, 2012,
  `doi:10.1007/978-3-642-24488-9`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. Ordered weighted sums, averages, and standard weight families -/

section Definitions

variable {ι : Type*} [Fintype ι]

/-- The **ordered weighted sum** of a vector `v : ι → ℝ` on a finite index type `ι` with rank
weights `w : Fin (Fintype.card ι) → ℝ`, summing `w ℓ * Fintype.orderStatistic ℓ v` across the
nondecreasing order statistics of `v`. -/
noncomputable def orderedWeightedSum (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ ℓ : Fin (Fintype.card ι), w ℓ * Fintype.orderStatistic ℓ v

/-- Definitional unfolding of `PaperLib.Optimization.orderedWeightedSum`. -/
theorem orderedWeightedSum_def (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum w v = ∑ ℓ : Fin (Fintype.card ι), w ℓ * Fintype.orderStatistic ℓ v := by
  unfold orderedWeightedSum; rfl

/-- The normalized **ordered weighted average** of `v : ι → ℝ` with rank weights
`w : Fin (Fintype.card ι) → ℝ`, defined by `(∑ ℓ, w ℓ)⁻¹ * orderedWeightedSum w v`. -/
noncomputable def orderedWeightedAvg (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) : ℝ :=
  (∑ ℓ : Fin (Fintype.card ι), w ℓ)⁻¹ * orderedWeightedSum w v

/-- Definitional unfolding of `PaperLib.Optimization.orderedWeightedAvg`. -/
theorem orderedWeightedAvg_def (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedAvg w v = (∑ ℓ : Fin (Fintype.card ι), w ℓ)⁻¹ * orderedWeightedSum w v := by
  unfold orderedWeightedAvg; rfl

end Definitions

section WeightFamilies

/-- Constant unit **median weights** `(1, …, 1)` on `Fin n`, whose ordered weighted sum is the
unweighted total sum. -/
def medianWeights (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `PaperLib.Optimization.medianWeights`. -/
theorem medianWeights_def (n : ℕ) : medianWeights n = fun _ ↦ 1 := by
  unfold medianWeights; rfl

/-- Entrywise evaluation of `medianWeights n` at rank `ℓ`. -/
@[grind =]
theorem medianWeights_apply (n : ℕ) (ℓ : Fin n) : medianWeights n ℓ = 1 := by
  unfold medianWeights; rfl

/-- Every entry of `medianWeights n` is nonnegative. -/
theorem medianWeights_nonneg (n : ℕ) (ℓ : Fin n) : 0 ≤ medianWeights n ℓ := by
  simp [medianWeights_apply]

/-- `medianWeights n` is nondecreasing in the rank index. -/
theorem monotone_medianWeights (n : ℕ) : Monotone (medianWeights n) := fun _ _ _ ↦ le_rfl

/-- The sum of `medianWeights n` over `Fin n` equals `n`. -/
@[grind =]
theorem sum_medianWeights (n : ℕ) : ∑ ℓ : Fin n, medianWeights n ℓ = n := by
  simp [medianWeights_apply]

/-- **`k`-centrum weights** on `Fin n`, assigning weight `1` to the `k` largest order-statistic
positions `n - k ≤ ℓ` and `0` otherwise. -/
def kCentrumWeights (n k : ℕ) : Fin n → ℝ :=
  fun ℓ ↦ if n - k ≤ (ℓ : ℕ) then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.kCentrumWeights`. -/
theorem kCentrumWeights_def (n k : ℕ) :
    kCentrumWeights n k = fun (ℓ : Fin n) ↦ if n - k ≤ (ℓ : ℕ) then (1 : ℝ) else 0 := by
  unfold kCentrumWeights; rfl

/-- Entrywise evaluation of `kCentrumWeights n k` at rank `ℓ`. -/
@[grind =]
theorem kCentrumWeights_apply (n k : ℕ) (ℓ : Fin n) :
    kCentrumWeights n k ℓ = if n - k ≤ (ℓ : ℕ) then 1 else 0 := by
  unfold kCentrumWeights; rfl

/-- Every entry of `kCentrumWeights n k` is nonnegative. -/
theorem kCentrumWeights_nonneg (n k : ℕ) (ℓ : Fin n) : 0 ≤ kCentrumWeights n k ℓ := by
  rw [kCentrumWeights_apply]; split_ifs <;> norm_num

/-- `kCentrumWeights n k` is nondecreasing in the rank index. -/
theorem monotone_kCentrumWeights (n k : ℕ) : Monotone (kCentrumWeights n k) := by
  intro ℓ₁ ℓ₂ hle
  simp only [kCentrumWeights_apply]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (le_trans h₁ hle) h₂
  · norm_num
  · exact le_rfl

/-- At `k = 0`, `kCentrumWeights n 0` is identically zero. -/
@[simp, grind =]
theorem kCentrumWeights_zero (n : ℕ) : kCentrumWeights n 0 = 0 := by
  ext ℓ
  have hlt : (ℓ : ℕ) < n := ℓ.isLt
  simp only [kCentrumWeights_apply, Nat.sub_zero, Pi.zero_apply, ite_eq_right_iff]
  omega

/-- At `k = n`, `kCentrumWeights n n` coincides with `medianWeights n`. -/
@[simp, grind =]
theorem kCentrumWeights_self (n : ℕ) : kCentrumWeights n n = medianWeights n := by
  ext ℓ; simp [kCentrumWeights_apply, medianWeights_apply]

/-- Whenever `k ≤ n`, the sum of `kCentrumWeights n k` equals `k`. -/
@[grind =]
theorem sum_kCentrumWeights {n k : ℕ} (hk : k ≤ n) :
    ∑ ℓ : Fin n, kCentrumWeights n k ℓ = k := by
  simp only [kCentrumWeights_apply, Finset.sum_boole]
  have hcard : k = (Finset.univ.filter fun ℓ : Fin n ↦ n - k ≤ (ℓ : ℕ)).card := by
    conv_lhs => rw [← Finset.card_fin k]
    refine Finset.card_bij (fun (i : Fin k) _ ↦ (⟨n - k + i, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ _ i₂ _ heq; ext; have hval := congrArg Fin.val heq; dsimp at hval; omega
    · intro ℓ hℓ
      have hle := (Finset.mem_filter.mp hℓ).2
      exact ⟨⟨(ℓ : ℕ) - (n - k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  exact_mod_cast hcard.symm

/-- **`(k₁, k₂)`-trimmed weights** on `Fin n`, assigning weight `1` to ranks `ℓ` after discarding
the `k₁` smallest (`k₁ ≤ ℓ`) and `k₂` largest (`ℓ + k₂ < n`) order statistics. -/
def kTrimmedWeights (n k₁ k₂ : ℕ) : Fin n → ℝ :=
  fun ℓ ↦ if k₁ ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) + k₂ < n then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.kTrimmedWeights`. -/
theorem kTrimmedWeights_def (n k₁ k₂ : ℕ) :
    kTrimmedWeights n k₁ k₂ =
      fun (ℓ : Fin n) ↦ if k₁ ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) + k₂ < n then (1 : ℝ) else 0 := by
  unfold kTrimmedWeights; rfl

/-- Entrywise evaluation of `kTrimmedWeights n k₁ k₂` at rank `ℓ`. -/
@[grind =]
theorem kTrimmedWeights_apply (n k₁ k₂ : ℕ) (ℓ : Fin n) :
    kTrimmedWeights n k₁ k₂ ℓ = if k₁ ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) + k₂ < n then 1 else 0 := by
  unfold kTrimmedWeights; rfl

/-- Every entry of `kTrimmedWeights n k₁ k₂` is nonnegative. -/
theorem kTrimmedWeights_nonneg (n k₁ k₂ : ℕ) (ℓ : Fin n) : 0 ≤ kTrimmedWeights n k₁ k₂ ℓ := by
  rw [kTrimmedWeights_apply]; split_ifs <;> norm_num

/-- Untrimmed `(0, 0)`-trimmed weights coincide with `medianWeights n`. -/
@[simp, grind =]
theorem kTrimmedWeights_zero_zero (n : ℕ) : kTrimmedWeights n 0 0 = medianWeights n := by
  ext ℓ; simp [kTrimmedWeights_apply, medianWeights_apply, ℓ.isLt]

/-- Trimming only the `n - k` smallest entries recovers `kCentrumWeights n k`. -/
theorem kTrimmedWeights_sub_zero_eq_kCentrumWeights (n k : ℕ) :
    kTrimmedWeights n (n - k) 0 = kCentrumWeights n k := by
  ext ℓ; simp [kTrimmedWeights_apply, kCentrumWeights_apply, ℓ.isLt]

/-- Whenever `k₁ + k₂ ≤ n`, the sum of `kTrimmedWeights n k₁ k₂` equals `(n : ℝ) - k₁ - k₂`. -/
@[grind =]
theorem sum_kTrimmedWeights {n k₁ k₂ : ℕ} (hk : k₁ + k₂ ≤ n) :
    ∑ ℓ : Fin n, kTrimmedWeights n k₁ k₂ ℓ = (n : ℝ) - k₁ - k₂ := by
  simp only [kTrimmedWeights_apply, Finset.sum_boole]
  have hcard : n - (k₁ + k₂) =
      (Finset.univ.filter fun ℓ : Fin n ↦ k₁ ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) + k₂ < n).card := by
    conv_lhs => rw [← Finset.card_fin (n - (k₁ + k₂))]
    refine Finset.card_bij (fun (i : Fin (n - (k₁ + k₂))) _ ↦ (⟨k₁ + i, by omega⟩ : Fin n))
      ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ _ i₂ _ heq; ext; have hval := congrArg Fin.val heq; dsimp at hval; omega
    · intro ℓ hℓ
      have hbounds := (Finset.mem_filter.mp hℓ).2
      exact ⟨⟨(ℓ : ℕ) - k₁, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [← hcard, Nat.cast_sub hk, Nat.cast_add]; ring

end WeightFamilies

/-! ### 2. Algebraic identities and order properties -/

section SortingEquiv

private lemma exists_sorting_equiv {ι α : Type*} [Fintype ι] [LinearOrder α] (f : ι → α) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ ℓ : Fin (Fintype.card ι),
      f (e ℓ) = Fintype.orderStatistic ℓ f := by
  let e₀ := Fintype.equivFin ι
  let u : Fin (Fintype.card ι) → α := f ∘ e₀.symm
  refine ⟨(Tuple.sort u).trans e₀.symm, fun ℓ ↦ ?_⟩
  rw [Fintype.orderStatistic_eq_of_equiv e₀, TauCeti.orderStatistic_def]
  rfl

/-- Pointwise monotonicity of order statistics: if `f₁ i ≤ f₂ i` for every `i : ι`, then
`Fintype.orderStatistic ℓ f₁ ≤ Fintype.orderStatistic ℓ f₂` for every rank `ℓ`. -/
theorem orderStatistic_mono_fn {ι α : Type*} [Fintype ι] [LinearOrder α]
    (ℓ : Fin (Fintype.card ι)) {f₁ f₂ : ι → α} (hf : ∀ i : ι, f₁ i ≤ f₂ i) :
    Fintype.orderStatistic ℓ f₁ ≤ Fintype.orderStatistic ℓ f₂ := by
  classical
  rw [Fintype.orderStatistic_le_iff]
  have hlt :
      (ℓ : ℕ) < (Finset.univ.filter fun i : ι ↦ f₂ i ≤ Fintype.orderStatistic ℓ f₂).card :=
    (Fintype.orderStatistic_le_iff ℓ f₂ (Fintype.orderStatistic ℓ f₂)).mp le_rfl
  refine lt_of_lt_of_le hlt (Finset.card_le_card fun i hi ↦ ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hf i) (Finset.mem_filter.mp hi).2⟩

end SortingEquiv

section AlgebraicProperties

variable {ι : Type*} [Fintype ι]

/-- With `medianWeights`, the ordered weighted sum equals the unweighted sum `∑ i, v i`. -/
@[simp, grind =]
theorem orderedWeightedSum_medianWeights (v : ι → ℝ) :
    orderedWeightedSum (medianWeights (Fintype.card ι)) v = ∑ i : ι, v i := by
  obtain ⟨e, he⟩ := exists_sorting_equiv v
  rw [orderedWeightedSum_def]
  simp only [medianWeights_apply, one_mul, ← he]
  exact Equiv.sum_comp e v

/-- The ordered weighted average with `medianWeights` equals `(Fintype.card ι : ℝ)⁻¹ * ∑ i, v i`. -/
@[simp, grind =]
theorem orderedWeightedAvg_medianWeights (v : ι → ℝ) :
    orderedWeightedAvg (medianWeights (Fintype.card ι)) v =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, v i := by
  rw [orderedWeightedAvg_def, sum_medianWeights, orderedWeightedSum_medianWeights]

/-- `orderedWeightedSum` is invariant under reindexing the domain by any equivalence `e : ι' ≃ ι`,
up to casting the rank index along `Fintype.card_congr e`. -/
theorem orderedWeightedSum_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum (w ∘ Fin.cast (Fintype.card_congr e)) (v ∘ e) =
      orderedWeightedSum w v := by
  rw [orderedWeightedSum_def, orderedWeightedSum_def]
  refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_congr e)).toEquiv _ _ fun ℓ ↦ ?_
  simp [Fintype.orderStatistic_comp_equiv]

/-- `orderedWeightedAvg` is invariant under reindexing the domain by `e : ι' ≃ ι`. -/
theorem orderedWeightedAvg_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedAvg (w ∘ Fin.cast (Fintype.card_congr e)) (v ∘ e) =
      orderedWeightedAvg w v := by
  rw [orderedWeightedAvg_def, orderedWeightedAvg_def, orderedWeightedSum_comp_equiv]
  congr 2
  exact Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_congr e)).toEquiv _ _ fun _ ↦ rfl

/-- `orderedWeightedSum` is invariant under permuting the index type `ι`. -/
@[simp, grind =]
theorem orderedWeightedSum_comp_perm (σ : Equiv.Perm ι)
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum w (v ∘ σ) = orderedWeightedSum w v := by
  simpa using orderedWeightedSum_comp_equiv σ w v

/-- Evaluating `orderedWeightedSum w` on a constant vector `fun _ ↦ c` gives `(∑ ℓ, w ℓ) * c`. -/
@[simp]
theorem orderedWeightedSum_const (w : Fin (Fintype.card ι) → ℝ) (c : ℝ) :
    orderedWeightedSum w (fun _ : ι ↦ c) = (∑ ℓ, w ℓ) * c := by
  simp [orderedWeightedSum_def, ← Finset.sum_mul]

/-- Evaluating `orderedWeightedAvg w` on a constant vector `fun _ ↦ c` recovers `c` whenever
`∑ ℓ, w ℓ ≠ 0`. -/
@[simp]
theorem orderedWeightedAvg_const {w : Fin (Fintype.card ι) → ℝ} (hw : ∑ ℓ, w ℓ ≠ 0) (c : ℝ) :
    orderedWeightedAvg w (fun _ : ι ↦ c) = c := by
  rw [orderedWeightedAvg_def, orderedWeightedSum_const, inv_mul_cancel_left₀ hw]

/-- Evaluating `orderedWeightedSum` at the zero weight vector `0` gives `0`. -/
@[simp, grind =]
theorem orderedWeightedSum_zero_left (v : ι → ℝ) :
    orderedWeightedSum (0 : Fin (Fintype.card ι) → ℝ) v = 0 := by simp [orderedWeightedSum_def]

/-- Evaluating `orderedWeightedSum w` at the zero cost vector `0` gives `0`. -/
@[simp, grind =]
theorem orderedWeightedSum_zero_right (w : Fin (Fintype.card ι) → ℝ) :
    orderedWeightedSum w (0 : ι → ℝ) = 0 := by
  change orderedWeightedSum w (fun _ : ι ↦ (0 : ℝ)) = 0; simp

/-- Evaluating `orderedWeightedAvg` at the zero weight vector `0` gives `0`. -/
@[simp, grind =]
theorem orderedWeightedAvg_zero_left (v : ι → ℝ) :
    orderedWeightedAvg (0 : Fin (Fintype.card ι) → ℝ) v = 0 := by simp [orderedWeightedAvg_def]

/-- Evaluating `orderedWeightedAvg w` at the zero cost vector `0` gives `0`. -/
@[simp, grind =]
theorem orderedWeightedAvg_zero_right (w : Fin (Fintype.card ι) → ℝ) :
    orderedWeightedAvg w (0 : ι → ℝ) = 0 := by simp [orderedWeightedAvg_def]

/-- `orderedWeightedSum` is additive in the weight vector `w`. -/
@[simp, grind =]
theorem orderedWeightedSum_add_left (w₁ w₂ : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum (w₁ + w₂) v = orderedWeightedSum w₁ v + orderedWeightedSum w₂ v := by
  simp [orderedWeightedSum_def, add_mul, Finset.sum_add_distrib]

/-- `orderedWeightedSum` is homogeneous in the weight vector `w`. -/
@[simp, grind =]
theorem orderedWeightedSum_smul_left (c : ℝ) (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum (c • w) v = c * orderedWeightedSum w v := by
  simp [orderedWeightedSum_def, mul_assoc, ← Finset.mul_sum]

/-- **Nonnegative scalar homogeneity**: scaling `v` by `c ≥ 0` scales `orderedWeightedSum w v` by
`c`. -/
theorem orderedWeightedSum_smul_nonneg {c : ℝ} (hc : 0 ≤ c)
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedSum w (c • v) = c * orderedWeightedSum w v := by
  have hmono : Monotone (fun x : ℝ ↦ c * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  rw [orderedWeightedSum_def, orderedWeightedSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hos : Fintype.orderStatistic ℓ (c • v) = c * Fintype.orderStatistic ℓ v :=
    Fintype.orderStatistic_comp_of_monotone hmono ℓ v
  rw [hos]; ring

/-- **Nonnegative scalar homogeneity of `orderedWeightedAvg`**. -/
theorem orderedWeightedAvg_smul_nonneg {c : ℝ} (hc : 0 ≤ c)
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    orderedWeightedAvg w (c • v) = c * orderedWeightedAvg w v := by
  rw [orderedWeightedAvg_def, orderedWeightedAvg_def, orderedWeightedSum_smul_nonneg hc]; ring

/-- **Constant-shift equivariance**: adding a constant `c` to every coordinate of `v` shifts
`orderedWeightedSum w v` by `(∑ ℓ, w ℓ) * c`. -/
theorem orderedWeightedSum_add_const (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) (c : ℝ) :
    orderedWeightedSum w (fun i ↦ v i + c) = orderedWeightedSum w v + (∑ ℓ, w ℓ) * c := by
  simp only [orderedWeightedSum_def, Fintype.orderStatistic_add_const, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- **Constant-shift equivariance of `orderedWeightedAvg`** when `∑ ℓ, w ℓ ≠ 0`. -/
theorem orderedWeightedAvg_add_const {w : Fin (Fintype.card ι) → ℝ} (hw : ∑ ℓ, w ℓ ≠ 0)
    (v : ι → ℝ) (c : ℝ) :
    orderedWeightedAvg w (fun i ↦ v i + c) = orderedWeightedAvg w v + c := by
  rw [orderedWeightedAvg_def, orderedWeightedAvg_def, orderedWeightedSum_add_const, mul_add,
    inv_mul_cancel_left₀ hw]

/-- **Monotonicity of `orderedWeightedSum`** in `v` for nonnegative weights `w`. -/
theorem orderedWeightedSum_mono {w : Fin (Fintype.card ι) → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ)
    {v₁ v₂ : ι → ℝ} (hv : ∀ i, v₁ i ≤ v₂ i) :
    orderedWeightedSum w v₁ ≤ orderedWeightedSum w v₂ := by
  rw [orderedWeightedSum_def, orderedWeightedSum_def]
  exact Finset.sum_le_sum fun ℓ _ ↦
    mul_le_mul_of_nonneg_left (orderStatistic_mono_fn ℓ hv) (hw ℓ)

/-- **Monotonicity of `orderedWeightedAvg`** in `v` for nonnegative weights `w` with positive sum
`0 < ∑ ℓ, w ℓ`. -/
theorem orderedWeightedAvg_mono {w : Fin (Fintype.card ι) → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ)
    (hpos : 0 < ∑ ℓ, w ℓ) {v₁ v₂ : ι → ℝ} (hv : ∀ i, v₁ i ≤ v₂ i) :
    orderedWeightedAvg w v₁ ≤ orderedWeightedAvg w v₂ := by
  rw [orderedWeightedAvg_def, orderedWeightedAvg_def]
  exact mul_le_mul_of_nonneg_left (orderedWeightedSum_mono hw hv) (inv_pos.mpr hpos).le

end AlgebraicProperties

/-! ### 3. Boland--Domínguez--Puerto binary sorting-assignment representation -/

section BinarySortingAssignment

/-- **Boland--Domínguez--Puerto binary sorting assignment** for a cost function `c : α → ℝ`, slot
count `n`, and selection vector `x : α → ℝ`: a `{0, 1}`-valued matrix `xSort : α → Fin n → ℝ`
whose row sums equal `x`, whose column sums equal `1`, and whose slot costs
`∑ a, c a * xSort a ℓ` are nondecreasing across adjacent slots. -/
def IsBinarySortingAssignment {α : Type*} [Fintype α]
    (c : α → ℝ) (n : ℕ) (x : α → ℝ) (xSort : α → Fin n → ℝ) : Prop :=
  (∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) ∧
    (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
    (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
    (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
      ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂)

/-- Definitional unfolding of `PaperLib.Optimization.IsBinarySortingAssignment`. -/
theorem isBinarySortingAssignment_def {α : Type*} [Fintype α]
    (c : α → ℝ) (n : ℕ) (x : α → ℝ) (xSort : α → Fin n → ℝ) :
    IsBinarySortingAssignment c n x xSort =
      ((∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) ∧
        (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
        (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
        (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
          ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂)) := by
  unfold IsBinarySortingAssignment; rfl

/-- Characterizing equivalence for `PaperLib.Optimization.IsBinarySortingAssignment`. -/
@[grind =]
theorem isBinarySortingAssignment_iff {α : Type*} [Fintype α]
    (c : α → ℝ) (n : ℕ) (x : α → ℝ) (xSort : α → Fin n → ℝ) :
    IsBinarySortingAssignment c n x xSort ↔
      (∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) ∧
        (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
        (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
        (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) →
          ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂) := by
  unfold IsBinarySortingAssignment; exact Iff.rfl

private lemma fin_adjacent_le_iff_monotone {n : ℕ} (g : Fin n → ℝ) :
    (∀ ℓ₁ ℓ₂ : Fin n, (ℓ₁ : ℕ) + 1 = (ℓ₂ : ℕ) → g ℓ₁ ≤ g ℓ₂) ↔
      (∀ ℓ₁ ℓ₂ : Fin n, ℓ₁ ≤ ℓ₂ → g ℓ₁ ≤ g ℓ₂) := by
  refine ⟨fun hadj ℓ₁ ℓ₂ hle ↦ ?_, fun hmono ℓ₁ ℓ₂ hstep ↦ hmono ℓ₁ ℓ₂ (by omega)⟩
  have hd : ∀ d : ℕ, ∀ m : Fin n, (m : ℕ) = (ℓ₁ : ℕ) + d → g ℓ₁ ≤ g m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      rw [show ℓ₁ = m from Fin.ext (by omega)]
    | succ d ih =>
      intro m hm
      let m' : Fin n := ⟨(ℓ₁ : ℕ) + d, by omega⟩
      exact le_trans (ih m' rfl) (hadj m' m (by dsimp [m']; omega))
  exact hd ((ℓ₂ : ℕ) - (ℓ₁ : ℕ)) ℓ₂ (by omega)

/-- Equivalence of the adjacent slot-cost inequality in `IsBinarySortingAssignment` with global
slot-cost monotonicity across all `ℓ₁ ≤ ℓ₂`. -/
theorem isBinarySortingAssignment_iff_monotone {α : Type*} [Fintype α]
    (c : α → ℝ) (n : ℕ) (x : α → ℝ) (xSort : α → Fin n → ℝ) :
    IsBinarySortingAssignment c n x xSort ↔
      (∀ a ℓ, xSort a ℓ = 0 ∨ xSort a ℓ = 1) ∧
        (∀ a, ∑ ℓ : Fin n, xSort a ℓ = x a) ∧
        (∀ ℓ, ∑ a : α, xSort a ℓ = 1) ∧
        (∀ ℓ₁ ℓ₂ : Fin n, ℓ₁ ≤ ℓ₂ →
          ∑ a : α, c a * xSort a ℓ₁ ≤ ∑ a : α, c a * xSort a ℓ₂) := by
  rw [isBinarySortingAssignment_iff,
    fin_adjacent_le_iff_monotone (fun ℓ ↦ ∑ a : α, c a * xSort a ℓ)]

/-- Every entry of a binary sorting assignment is nonnegative. -/
theorem IsBinarySortingAssignment.nonneg {α : Type*} [Fintype α]
    {c : α → ℝ} {n : ℕ} {x : α → ℝ} {xSort : α → Fin n → ℝ}
    (hSort : IsBinarySortingAssignment c n x xSort) (a : α) (ℓ : Fin n) :
    0 ≤ xSort a ℓ := by
  rcases hSort.1 a ℓ with h0 | h1 <;> linarith

/-- Global slot-cost monotonicity of a binary sorting assignment. -/
theorem IsBinarySortingAssignment.slot_cost_mono {α : Type*} [Fintype α]
    {c : α → ℝ} {n : ℕ} {x : α → ℝ} {xSort : α → Fin n → ℝ}
    (hSort : IsBinarySortingAssignment c n x xSort) :
    Monotone (fun ℓ : Fin n ↦ ∑ a : α, c a * xSort a ℓ) :=
  fun ℓ₁ ℓ₂ hle ↦ (isBinarySortingAssignment_iff_monotone c n x xSort).mp hSort |>.2.2.2 ℓ₁ ℓ₂ hle

/-- **Master existence of a binary sorting assignment** for any injective selection `φ : ι → α`
into a finite ground set `α`. -/
theorem exists_isBinarySortingAssignment_of_injective {ι α : Type*} [Fintype ι] [Fintype α]
    (c : α → ℝ) {φ : ι → α} (hφ : Function.Injective φ)
    {x : α → ℝ} (hx₁ : ∀ i : ι, x (φ i) = 1) (hx₀ : ∀ a : α, (∀ i : ι, φ i ≠ a) → x a = 0) :
    ∃ xSort : α → Fin (Fintype.card ι) → ℝ,
      IsBinarySortingAssignment c (Fintype.card ι) x xSort := by
  classical
  obtain ⟨e, he⟩ := exists_sorting_equiv (c ∘ φ)
  refine ⟨fun a ℓ ↦ if a = φ (e ℓ) then 1 else 0, ?_⟩
  rw [isBinarySortingAssignment_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ℓ; split_ifs <;> simp
  · intro a
    by_cases ha : ∃ i : ι, φ i = a
    · rcases ha with ⟨i, rfl⟩
      have huniq : ∀ ℓ : Fin (Fintype.card ι), (φ i = φ (e ℓ)) ↔ ℓ = e.symm i := by
        intro ℓ
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
        exact e.injective ((hφ h).symm.trans (e.apply_symm_apply i).symm)
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx₁ i]
    · push Not at ha
      have hne : ∀ ℓ : Fin (Fintype.card ι), a ≠ φ (e ℓ) := fun ℓ h ↦ ha (e ℓ) h.symm
      simp only [hne, ↓reduceIte, Finset.sum_const_zero, hx₀ a ha]
  · intro ℓ; simp
  · intro ℓ₁ ℓ₂ hstep
    have hslot : ∀ ℓ : Fin (Fintype.card ι),
        (∑ a : α, c a * (if a = φ (e ℓ) then (1 : ℝ) else 0)) =
          Fintype.orderStatistic ℓ (c ∘ φ) := by
      intro ℓ
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact he ℓ
    rw [hslot ℓ₁, hslot ℓ₂]
    exact Fintype.orderStatistic_mono (c ∘ φ) (by omega)

/-- **Master slot-cost uniqueness** for any binary sorting assignment associated with a selection
map `φ : ι → α`: every slot `ℓ` has cost `Fintype.orderStatistic ℓ (c ∘ φ)`. -/
theorem sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_injective
    {ι α : Type*} [Fintype ι] [Fintype α]
    {c : α → ℝ} {φ : ι → α}
    {x : α → ℝ} (hx₁ : ∀ i : ι, x (φ i) = 1) (hx₀ : ∀ a : α, (∀ i : ι, φ i ≠ a) → x a = 0)
    {xSort : α → Fin (Fintype.card ι) → ℝ}
    (hSort : IsBinarySortingAssignment c (Fintype.card ι) x xSort)
    (ℓ : Fin (Fintype.card ι)) :
    ∑ a : α, c a * xSort a ℓ = Fintype.orderStatistic ℓ (c ∘ φ) := by
  classical
  have hcol_pick : ∀ m : Fin (Fintype.card ι),
      ∃ i : ι, xSort (φ i) m = 1 ∧ ∀ a : α, a ≠ φ i → xSort a m = 0 := by
    intro m
    have hex : ∃ a : α, xSort a m = 1 := by
      by_contra hno
      push Not at hno
      have hzero : ∀ a : α, xSort a m = 0 := fun a ↦ (hSort.1 a m).resolve_right (hno a)
      have hsum := hSort.2.2.1 m
      simp [hzero] at hsum
    rcases hex with ⟨a₀, ha₀⟩
    have huniq : ∀ a : α, a ≠ a₀ → xSort a m = 0 := by
      intro a hne
      rcases hSort.1 a m with h0 | h1
      · exact h0
      · exfalso
        have hpair : xSort a m + xSort a₀ m ≤ ∑ b : α, xSort b m :=
          Finset.add_le_sum (fun b _ ↦ hSort.nonneg b m) (Finset.mem_univ a)
            (Finset.mem_univ a₀) hne
        linarith [hSort.2.2.1 m]
    have hin : ∃ i : ι, φ i = a₀ := by
      by_contra hnot
      push Not at hnot
      have hle : xSort a₀ m ≤ ∑ r : Fin (Fintype.card ι), xSort a₀ r :=
        Finset.single_le_sum (fun r _ ↦ hSort.nonneg a₀ r) (Finset.mem_univ m)
      linarith [hSort.2.1 a₀, hx₀ a₀ hnot]
    rcases hin with ⟨i, rfl⟩
    exact ⟨i, ha₀, huniq⟩
  choose τ hτ₁ hτ₀ using hcol_pick
  have hτ_inj : Function.Injective τ := by
    intro m₁ m₂ hm
    by_contra hne
    have hpair : xSort (φ (τ m₁)) m₁ + xSort (φ (τ m₁)) m₂ ≤
        ∑ r : Fin (Fintype.card ι), xSort (φ (τ m₁)) r :=
      Finset.add_le_sum (fun r _ ↦ hSort.nonneg _ r) (Finset.mem_univ m₁)
        (Finset.mem_univ m₂) hne
    have h2 : xSort (φ (τ m₁)) m₂ = 1 := by rw [hm]; exact hτ₁ m₂
    linarith [hτ₁ m₁, hSort.2.1 (φ (τ m₁)), hx₁ (τ m₁)]
  have hτ_bij : Function.Bijective τ :=
    (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, Fintype.card_fin _⟩
  let eτ : Fin (Fintype.card ι) ≃ ι := Equiv.ofBijective τ hτ_bij
  have hslot_eq : ∀ m : Fin (Fintype.card ι),
      ∑ a : α, c a * xSort a m = (c ∘ φ) (eτ m) := by
    intro m
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (φ (τ m)))]
    have herase : ∑ a ∈ Finset.univ.erase (φ (τ m)), c a * xSort a m = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hτ₀ m a (Finset.ne_of_mem_erase ha), mul_zero]
    rw [herase, add_zero, hτ₁ m, mul_one]; rfl
  have hmono : Monotone ((c ∘ φ) ∘ eτ) := by
    intro m₁ m₂ hle
    change (c ∘ φ) (eτ m₁) ≤ (c ∘ φ) (eτ m₂)
    rw [← hslot_eq m₁, ← hslot_eq m₂]
    exact hSort.slot_cost_mono hle
  rw [hslot_eq ℓ, Fintype.orderStatistic_eq_of_equiv eτ.symm ℓ (c ∘ φ)]
  have heq : (c ∘ φ) ∘ eτ.symm.symm = (c ∘ φ) ∘ eτ := rfl
  rw [heq, TauCeti.orderStatistic_def, Tuple.sort_eq_refl_iff_monotone.mpr hmono]; rfl

/-- **Master weighted objective identity** for any binary sorting assignment associated with a
selection map `φ : ι → α`. -/
theorem sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_injective
    {ι α : Type*} [Fintype ι] [Fintype α]
    {c : α → ℝ} {φ : ι → α}
    {x : α → ℝ} (hx₁ : ∀ i : ι, x (φ i) = 1) (hx₀ : ∀ a : α, (∀ i : ι, φ i ≠ a) → x a = 0)
    (w : Fin (Fintype.card ι) → ℝ)
    {xSort : α → Fin (Fintype.card ι) → ℝ}
    (hSort : IsBinarySortingAssignment c (Fintype.card ι) x xSort) :
    ∑ ℓ : Fin (Fintype.card ι), ∑ a : α, w ℓ * c a * xSort a ℓ =
      orderedWeightedSum w (c ∘ φ) := by
  rw [orderedWeightedSum_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpull : (∑ a : α, w ℓ * c a * xSort a ℓ) = w ℓ * ∑ a : α, c a * xSort a ℓ := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [hpull, sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_injective hx₁ hx₀ hSort ℓ]

private lemma isBinarySortingAssignment_cast {α : Type*} [Fintype α]
    {c : α → ℝ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) {x : α → ℝ} {xSort : α → Fin n₁ → ℝ}
    (hSort : IsBinarySortingAssignment c n₁ x xSort) :
    IsBinarySortingAssignment c n₂ x (fun a ℓ ↦ xSort a (ℓ.cast hn.symm)) := by
  subst hn; exact hSort

/-- **Subset-selection existence**: for any `s : Finset α` with `s.card = n`, there exists a binary
sorting assignment for the indicator `fun a ↦ if a ∈ s then 1 else 0`. -/
theorem exists_isBinarySortingAssignment_of_finset {α : Type*} [Fintype α]
    (c : α → ℝ) (s : Finset α) {n : ℕ} (hs : s.card = n) :
    ∃ xSort : α → Fin n → ℝ,
      IsBinarySortingAssignment c n
        (fun a ↦ @ite ℝ (a ∈ s) (Classical.propDecidable _) 1 0) xSort := by
  have hcard : Fintype.card s = n := (Fintype.card_coe s).trans hs
  obtain ⟨xSort₀, hSort₀⟩ :=
    exists_isBinarySortingAssignment_of_injective (ι := s) c Subtype.val_injective
      (x := fun a ↦ @ite ℝ (a ∈ s) (Classical.propDecidable _) 1 0)
      (fun i ↦ by simp [i.2])
      (fun a ha ↦ by simp [show a ∉ s from fun hmem ↦ ha ⟨a, hmem⟩ rfl])
  exact ⟨fun a ℓ ↦ xSort₀ a (ℓ.cast hcard.symm), isBinarySortingAssignment_cast hcard hSort₀⟩

/-- **Subset-selection slot-cost identity**: for any `s : Finset α` with `s.card = n`, every binary
sorting assignment for the indicator of `s` has `ℓ`-th slot cost equal to the `ℓ`-th order
statistic of `c` restricted to `s`. -/
theorem sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_finset
    {α : Type*} [Fintype α] {c : α → ℝ} {s : Finset α} {n : ℕ} (hs : s.card = n)
    {xSort : α → Fin n → ℝ}
    (hSort : IsBinarySortingAssignment c n
      (fun a ↦ @ite ℝ (a ∈ s) (Classical.propDecidable _) 1 0) xSort)
    (ℓ : Fin n) :
    ∑ a : α, c a * xSort a ℓ =
      Fintype.orderStatistic (ℓ.cast ((Fintype.card_coe s).trans hs).symm)
        (fun a : s ↦ c a.1) := by
  have hcard : n = Fintype.card s := ((Fintype.card_coe s).trans hs).symm
  exact sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_injective
    (ι := s) (φ := Subtype.val)
    (fun i ↦ by simp [i.2])
    (fun a ha ↦ by simp [show a ∉ s from fun hmem ↦ ha ⟨a, hmem⟩ rfl])
    (isBinarySortingAssignment_cast hcard hSort) (ℓ.cast hcard)

/-- **Subset-selection weighted objective identity**: for any `s : Finset α` with `s.card = n`, the
weighted sorting objective equals `orderedWeightedSum` on `s`. -/
theorem sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_finset
    {α : Type*} [Fintype α] {c : α → ℝ} {s : Finset α} {n : ℕ} (hs : s.card = n)
    (w : Fin n → ℝ) {xSort : α → Fin n → ℝ}
    (hSort : IsBinarySortingAssignment c n
      (fun a ↦ @ite ℝ (a ∈ s) (Classical.propDecidable _) 1 0) xSort) :
    ∑ ℓ : Fin n, ∑ a : α, w ℓ * c a * xSort a ℓ =
      orderedWeightedSum (w ∘ Fin.cast ((Fintype.card_coe s).trans hs))
        (fun a : s ↦ c a.1) := by
  rw [orderedWeightedSum_def]
  have hcard : Fintype.card s = n := (Fintype.card_coe s).trans hs
  refine Fintype.sum_equiv (Fin.castOrderIso hcard.symm).toEquiv _ _ fun ℓ ↦ ?_
  have hpull : (∑ a : α, w ℓ * c a * xSort a ℓ) = w ℓ * ∑ a : α, c a * xSort a ℓ := by
    simp only [mul_assoc, ← Finset.mul_sum]
  rw [hpull, sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_finset hs hSort ℓ]
  simp

/-- **Facility-allocation existence**: for any client-facility cost matrix `c : ι → β → ℝ` and
allocation map `σ : ι → β`, there exists a binary sorting assignment for the graph indicator
`fun p ↦ if p.2 = σ p.1 then 1 else 0` on `ι × β`. -/
theorem exists_isBinarySortingAssignment_of_map {ι β : Type*} [Fintype ι] [Fintype β]
    (c : ι → β → ℝ) (σ : ι → β) :
    ∃ xSort : ι × β → Fin (Fintype.card ι) → ℝ,
      IsBinarySortingAssignment (fun p ↦ c p.1 p.2) (Fintype.card ι)
        (fun p ↦ @ite ℝ (p.2 = σ p.1) (Classical.propDecidable _) 1 0) xSort :=
  exists_isBinarySortingAssignment_of_injective (fun p : ι × β ↦ c p.1 p.2)
    (φ := fun i : ι ↦ (i, σ i))
    (fun _ _ h ↦ congrArg Prod.fst h)
    (fun _ ↦ by simp)
    (fun p hp ↦ by simp [show p.2 ≠ σ p.1 from fun heq ↦ hp p.1 (Prod.ext rfl heq.symm)])

/-- **Facility-allocation slot-cost identity**: for any binary sorting assignment associated with
an allocation map `σ : ι → β`, the `ℓ`-th slot cost equals the `ℓ`-th order statistic of the client
allocation costs `fun i ↦ c i (σ i)`. -/
theorem sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_map
    {ι β : Type*} [Fintype ι] [Fintype β]
    {c : ι → β → ℝ} {σ : ι → β} {xSort : ι × β → Fin (Fintype.card ι) → ℝ}
    (hSort : IsBinarySortingAssignment (fun p ↦ c p.1 p.2) (Fintype.card ι)
      (fun p ↦ @ite ℝ (p.2 = σ p.1) (Classical.propDecidable _) 1 0) xSort)
    (ℓ : Fin (Fintype.card ι)) :
    ∑ p : ι × β, c p.1 p.2 * xSort p ℓ =
      Fintype.orderStatistic ℓ (fun i : ι ↦ c i (σ i)) :=
  sum_slot_eq_orderStatistic_of_isBinarySortingAssignment_injective
    (φ := fun i : ι ↦ (i, σ i))
    (fun _ ↦ by simp)
    (fun p hp ↦ by simp [show p.2 ≠ σ p.1 from fun heq ↦ hp p.1 (Prod.ext rfl heq.symm)])
    hSort ℓ

/-- **Facility-allocation weighted objective identity**: for any binary sorting assignment
associated with an allocation map `σ : ι → β`, the weighted sorting sum equals
`orderedWeightedSum w (fun i ↦ c i (σ i))`. -/
theorem sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_map
    {ι β : Type*} [Fintype ι] [Fintype β]
    {c : ι → β → ℝ} {σ : ι → β} {xSort : ι × β → Fin (Fintype.card ι) → ℝ}
    (w : Fin (Fintype.card ι) → ℝ)
    (hSort : IsBinarySortingAssignment (fun p ↦ c p.1 p.2) (Fintype.card ι)
      (fun p ↦ @ite ℝ (p.2 = σ p.1) (Classical.propDecidable _) 1 0) xSort) :
    ∑ ℓ : Fin (Fintype.card ι), ∑ p : ι × β, w ℓ * c p.1 p.2 * xSort p ℓ =
      orderedWeightedSum w (fun i : ι ↦ c i (σ i)) :=
  sum_weighted_eq_orderedWeightedSum_of_isBinarySortingAssignment_injective
    (φ := fun i : ι ↦ (i, σ i))
    (fun _ ↦ by simp)
    (fun p hp ↦ by simp [show p.2 ≠ σ p.1 from fun heq ↦ hp p.1 (Prod.ext rfl heq.symm)])
    w hSort

end BinarySortingAssignment

/-! ### 4. Rearrangement maximization, subadditivity, and convexity -/

section RearrangementAndConvexity

variable {ι : Type*} [Fintype ι]

/-- Every vector `v : ι → ℝ` admits a sorting bijection `e : Fin (Fintype.card ι) ≃ ι` such that
`v ∘ e` is monotone and `∑ ℓ, w ℓ * v (e ℓ) = orderedWeightedSum w v`. -/
theorem exists_sorting_equiv_orderedWeightedSum
    (w : Fin (Fintype.card ι) → ℝ) (v : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι,
      Monotone (v ∘ e) ∧
        ∑ ℓ : Fin (Fintype.card ι), w ℓ * v (e ℓ) = orderedWeightedSum w v := by
  obtain ⟨e, he⟩ := exists_sorting_equiv v
  refine ⟨e, ?_, ?_⟩
  · intro ℓ₁ ℓ₂ hle
    simp only [Function.comp_apply, he]
    exact Fintype.orderStatistic_mono v hle
  · simp [orderedWeightedSum_def, he]

/-- **Hardy--Littlewood rearrangement bound for `orderedWeightedSum`**: when `Monotone w`, every
bijection `e : Fin (Fintype.card ι) ≃ ι` satisfies `∑ ℓ, w ℓ * v (e ℓ) ≤ orderedWeightedSum w v`. -/
theorem sum_mul_comp_equiv_le_orderedWeightedSum
    {w : Fin (Fintype.card ι) → ℝ} (hw : Monotone w) (v : ι → ℝ)
    (e : Fin (Fintype.card ι) ≃ ι) :
    ∑ ℓ : Fin (Fintype.card ι), w ℓ * v (e ℓ) ≤ orderedWeightedSum w v := by
  obtain ⟨e₀, he₀⟩ := exists_sorting_equiv v
  let g : Fin (Fintype.card ι) → ℝ := fun ℓ ↦ Fintype.orderStatistic ℓ v
  have hg : Monotone g := Fintype.orderStatistic_mono v
  have hmv : Monovary w g := fun i j hlt ↦
    hw (le_of_lt (lt_of_not_ge fun hji ↦ not_le_of_gt hlt (hg hji)))
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := e.trans e₀.symm
  have hcomp : ∀ ℓ : Fin (Fintype.card ι), v (e ℓ) = g (σ ℓ) := by
    intro ℓ
    dsimp [g, σ]
    rw [← he₀ (e₀.symm (e ℓ)), Equiv.apply_symm_apply]
  simp_rw [hcomp, orderedWeightedSum_def]
  exact hmv.sum_mul_comp_perm_le_sum_mul

/-- **Variational maximization representation**: when `Monotone w`, `orderedWeightedSum w v` is the
greatest value of `∑ ℓ, w ℓ * v (e ℓ)` as `e` ranges over all bijections
`Fin (Fintype.card ι) ≃ ι`. -/
theorem isGreatest_orderedWeightedSum
    {w : Fin (Fintype.card ι) → ℝ} (hw : Monotone w) (v : ι → ℝ) :
    IsGreatest
      ((fun e : Fin (Fintype.card ι) ≃ ι ↦ ∑ ℓ, w ℓ * v (e ℓ)) '' Set.univ)
      (orderedWeightedSum w v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, -, he⟩ := exists_sorting_equiv_orderedWeightedSum w v
    exact ⟨e, Set.mem_univ e, he⟩
  · rintro _ ⟨e, -, rfl⟩
    exact sum_mul_comp_equiv_le_orderedWeightedSum hw v e

/-- **Subadditivity of `orderedWeightedSum`** for nondecreasing weights `w`. -/
theorem orderedWeightedSum_add_le
    {w : Fin (Fintype.card ι) → ℝ} (hw : Monotone w) (v₁ v₂ : ι → ℝ) :
    orderedWeightedSum w (v₁ + v₂) ≤
      orderedWeightedSum w v₁ + orderedWeightedSum w v₂ := by
  obtain ⟨e, -, he⟩ := exists_sorting_equiv_orderedWeightedSum w (v₁ + v₂)
  rw [← he]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  exact add_le_add
    (sum_mul_comp_equiv_le_orderedWeightedSum hw v₁ e)
    (sum_mul_comp_equiv_le_orderedWeightedSum hw v₂ e)

/-- **Convexity of `orderedWeightedSum`**: if `w` is nondecreasing, then
`v ↦ orderedWeightedSum w v` is convex on `ι → ℝ`. -/
theorem convexOn_orderedWeightedSum
    {w : Fin (Fintype.card ι) → ℝ} (hw : Monotone w) :
    ConvexOn ℝ Set.univ (orderedWeightedSum w : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb _ ↦ ?_⟩
  calc
    orderedWeightedSum w (a • v₁ + b • v₂)
      ≤ orderedWeightedSum w (a • v₁) + orderedWeightedSum w (b • v₂) :=
        orderedWeightedSum_add_le hw (a • v₁) (b • v₂)
    _ = a * orderedWeightedSum w v₁ + b * orderedWeightedSum w v₂ := by
        rw [orderedWeightedSum_smul_nonneg ha, orderedWeightedSum_smul_nonneg hb]

/-- **Convexity of `orderedWeightedAvg`**: if `w` is nondecreasing and `0 ≤ ∑ ℓ, w ℓ`, then
`v ↦ orderedWeightedAvg w v` is convex on `ι → ℝ`. -/
theorem convexOn_orderedWeightedAvg
    {w : Fin (Fintype.card ι) → ℝ} (hw : Monotone w) (hsum : 0 ≤ ∑ ℓ, w ℓ) :
    ConvexOn ℝ Set.univ (orderedWeightedAvg w : (ι → ℝ) → ℝ) := by
  have heq : (orderedWeightedAvg w : (ι → ℝ) → ℝ) =
      (∑ ℓ, w ℓ)⁻¹ • (orderedWeightedSum w : (ι → ℝ) → ℝ) := by
    ext v; exact orderedWeightedAvg_def w v
  rw [heq]
  exact (convexOn_orderedWeightedSum hw).smul (inv_nonneg.mpr hsum)

/-- Every `k`-centrum functional `orderedWeightedSum (kCentrumWeights (Fintype.card ι) k)` is
convex on `ι → ℝ`. -/
theorem convexOn_orderedWeightedSum_kCentrumWeights (k : ℕ) :
    ConvexOn ℝ Set.univ
      (orderedWeightedSum (kCentrumWeights (Fintype.card ι) k) : (ι → ℝ) → ℝ) :=
  convexOn_orderedWeightedSum (monotone_kCentrumWeights (Fintype.card ι) k)

end RearrangementAndConvexity

/-! ### 5. Low-dimensional criteria separation and non-convexity witnesses -/

section Witnesses

/-- Concrete witness on `Fin 3` (`v = ![40, 10, 20]`) strictly separating the median, `2`-centrum,
`1`-centrum, and `(1, 1)`-trimmed weight families in both `orderedWeightedSum` (`20 < 40 < 60 < 70`)
and `orderedWeightedAvg` (`20 < 70 / 3 < 30 < 40`). -/
theorem orderedWeighted_fin3_criteria_separation :
    let v : Fin 3 → ℝ := ![40, 10, 20]
    let wMed := medianWeights (Fintype.card (Fin 3))
    let wCent2 := kCentrumWeights (Fintype.card (Fin 3)) 2
    let wCent1 := kCentrumWeights (Fintype.card (Fin 3)) 1
    let wTrim := kTrimmedWeights (Fintype.card (Fin 3)) 1 1
    orderedWeightedSum wTrim v = 20 ∧
      orderedWeightedSum wCent1 v = 40 ∧
      orderedWeightedSum wCent2 v = 60 ∧
      orderedWeightedSum wMed v = 70 ∧
      orderedWeightedAvg wTrim v = 20 ∧
      orderedWeightedAvg wMed v = 70 / 3 ∧
      orderedWeightedAvg wCent2 v = 30 ∧
      orderedWeightedAvg wCent1 v = 40 := by
  intro v wMed wCent2 wCent1 wTrim
  let f : Fin 3 → ℤ := ![40, 10, 20]
  have hv : v = (Int.cast : ℤ → ℝ) ∘ f := by ext i; fin_cases i <;> simp [v, f]
  let k₀ : Fin (Fintype.card (Fin 3)) := ⟨0, by decide⟩
  let k₁ : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  let k₂ : Fin (Fintype.card (Fin 3)) := ⟨2, by decide⟩
  have hf₀ : Fintype.orderStatistic k₀ f = 10 :=
    (Fintype.orderStatistic_eq_iff k₀ f 10).mpr (by decide)
  have hf₁ : Fintype.orderStatistic k₁ f = 20 :=
    (Fintype.orderStatistic_eq_iff k₁ f 20).mpr (by decide)
  have hf₂ : Fintype.orderStatistic k₂ f = 40 :=
    (Fintype.orderStatistic_eq_iff k₂ f 40).mpr (by decide)
  have hos : ∀ k : Fin (Fintype.card (Fin 3)),
      Fintype.orderStatistic k v = ((Fintype.orderStatistic k f : ℤ) : ℝ) := fun k ↦ by
    rw [hv, Fintype.orderStatistic_comp_of_monotone Int.cast_mono]
  have hsum3 : ∀ w : Fin (Fintype.card (Fin 3)) → ℝ,
      orderedWeightedSum w v = w k₀ * 10 + w k₁ * 20 + w k₂ * 40 := by
    intro w
    rw [orderedWeightedSum_def]
    have heq : (∑ ℓ : Fin (Fintype.card (Fin 3)), w ℓ * Fintype.orderStatistic ℓ v) =
        ∑ ℓ : Fin 3, w (ℓ.cast (Fintype.card_fin 3).symm) *
          Fintype.orderStatistic (ℓ.cast (Fintype.card_fin 3).symm) v :=
      (Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin 3).symm).toEquiv _ _
        fun _ ↦ rfl).symm
    rw [heq, Fin.sum_univ_three]
    change w k₀ * Fintype.orderStatistic k₀ v + w k₁ * Fintype.orderStatistic k₁ v +
      w k₂ * Fintype.orderStatistic k₂ v = _
    rw [hos k₀, hos k₁, hos k₂, hf₀, hf₁, hf₂]; norm_num
  have hsTrim : orderedWeightedSum wTrim v = 20 := by
    rw [hsum3]; simp [wTrim, kTrimmedWeights_apply, k₀, k₁, k₂]
  have hsCent1 : orderedWeightedSum wCent1 v = 40 := by
    rw [hsum3]; simp [wCent1, kCentrumWeights_apply, k₀, k₁, k₂]
  have hsCent2 : orderedWeightedSum wCent2 v = 60 := by
    rw [hsum3]; simp only [wCent2, kCentrumWeights_apply, Fintype.card_fin, k₀, k₁, k₂]; norm_num
  have hsMed : orderedWeightedSum wMed v = 70 := by
    rw [hsum3]; simp only [wMed, medianWeights_apply]; norm_num
  refine ⟨hsTrim, hsCent1, hsCent2, hsMed, ?_, ?_, ?_, ?_⟩
  · rw [orderedWeightedAvg_def, hsTrim, sum_kTrimmedWeights (by decide)]
    simp only [Fintype.card_fin]; norm_num
  · rw [orderedWeightedAvg_def, hsMed, sum_medianWeights]
    simp only [Fintype.card_fin]; norm_num
  · rw [orderedWeightedAvg_def, hsCent2, sum_kCentrumWeights (by decide)]; norm_num
  · rw [orderedWeightedAvg_def, hsCent1, sum_kCentrumWeights (by decide)]; norm_num

/-- Concrete `Fin 2` witness showing that monotonicity of `w` in `convexOn_orderedWeightedSum`
cannot be dropped: for the strictly decreasing weight vector `![1, 0]` (minimum functional),
`orderedWeightedSum ![1, 0]` is not convex on `Fin 2 → ℝ`. -/
theorem not_convexOn_orderedWeightedSum_fin2 :
    ¬ ConvexOn ℝ Set.univ
      (orderedWeightedSum (![1, 0] : Fin (Fintype.card (Fin 2)) → ℝ) : (Fin 2 → ℝ) → ℝ) := by
  intro hconv
  let w : Fin (Fintype.card (Fin 2)) → ℝ := ![1, 0]
  let v₁ : Fin 2 → ℝ := ![1, 0]
  let v₂ : Fin 2 → ℝ := ![0, 1]
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
  let k₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
  have hk₀_v₁ : Fintype.orderStatistic k₀ v₁ = 0 := by
    have hv₁ : v₁ = (Int.cast : ℤ → ℝ) ∘ (![1, 0] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp [v₁]
    rw [hv₁, Fintype.orderStatistic_comp_of_monotone Int.cast_mono,
      (Fintype.orderStatistic_eq_iff k₀ (![1, 0] : Fin 2 → ℤ) 0).mpr (by decide), Int.cast_zero]
  have hk₀_v₂ : Fintype.orderStatistic k₀ v₂ = 0 := by
    have hv₂ : v₂ = (Int.cast : ℤ → ℝ) ∘ (![0, 1] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp [v₂]
    rw [hv₂, Fintype.orderStatistic_comp_of_monotone Int.cast_mono,
      (Fintype.orderStatistic_eq_iff k₀ (![0, 1] : Fin 2 → ℤ) 0).mpr (by decide), Int.cast_zero]
  have hw₀ : w k₀ = 1 := rfl
  have hw₁ : w k₁ = 0 := rfl
  have hw_eval : ∀ u : Fin 2 → ℝ, orderedWeightedSum w u = Fintype.orderStatistic k₀ u := by
    intro u
    rw [orderedWeightedSum_def]
    have heq : (∑ ℓ : Fin (Fintype.card (Fin 2)), w ℓ * Fintype.orderStatistic ℓ u) =
        ∑ ℓ : Fin 2, w (ℓ.cast (Fintype.card_fin 2).symm) *
          Fintype.orderStatistic (ℓ.cast (Fintype.card_fin 2).symm) u :=
      (Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv _ _
        fun _ ↦ rfl).symm
    rw [heq, Fin.sum_univ_two]
    change w k₀ * Fintype.orderStatistic k₀ u + w k₁ * Fintype.orderStatistic k₁ u = _
    rw [hw₀, hw₁]; ring
  have hmid : (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext i; fin_cases i <;> simp [v₁, v₂]
  have hineq := hconv.2 (Set.mem_univ v₁) (Set.mem_univ v₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change orderedWeightedSum w ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ≤
    (1 / 2 : ℝ) * orderedWeightedSum w v₁ + (1 / 2 : ℝ) * orderedWeightedSum w v₂ at hineq
  rw [hmid, orderedWeightedSum_const, hw_eval v₁, hw_eval v₂, hk₀_v₁, hk₀_v₂] at hineq
  have hsum_w : (∑ ℓ : Fin (Fintype.card (Fin 2)), w ℓ) = 1 := by
    have heq : (∑ ℓ : Fin (Fintype.card (Fin 2)), w ℓ) =
        ∑ ℓ : Fin 2, w (ℓ.cast (Fintype.card_fin 2).symm) :=
      (Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv _ _
        fun _ ↦ rfl).symm
    rw [heq, Fin.sum_univ_two]
    change w k₀ + w k₁ = 1
    rw [hw₀, hw₁]; ring
  rw [hsum_w] at hineq
  linarith

end Witnesses

end PaperLib.Optimization
