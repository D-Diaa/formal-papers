module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hoeffding's Exponential Inequality for Order-2 U-Statistics

This module establishes Hoeffding's exponential concentration inequality for complete order-2
U-statistics with bounded kernels on finite i.i.d. samples (Hoeffding, 1963, JASA, Eq. (5.7)):

1. **Order-2 U-statistics and pair-block averages**: `ProbabilityTheory.uStatPair` (the average of
   `h (x i) (x j)` over all `n * (n - 1)` ordered off-diagonal pairs `i ≠ j` in `Fin n`) and
   `ProbabilityTheory.pairBlockAvg` (the average of `h (x (σ (2j))) (x (σ (2j + 1)))` over
   `n / 2` disjoint pairs under a permutation `σ : Equiv.Perm (Fin n)`), together with their
   `_def`, `*_apply`, algebraic, permutation-invariance, measurability,
   integrability, and unbiasedness (`ProbabilityTheory.integral_uStatPair`) APIs.
2. **Exact $S_n$ permutation-averaging decomposition**: `ProbabilityTheory.uStatPair_eq_perm_avg`
   proves `(n!)⁻¹ * ∑ σ, pairBlockAvg h σ x = uStatPair h x` for all `2 ≤ n` by double counting
   off-diagonal fibers of `Equiv.Perm (Fin n)`.
3. **Sub-Gaussian MGF transfer**: `ProbabilityTheory.hasSubgaussianMGF_uStatPair` proves that for
   any probability measure `μ`, any `AEMeasurable` kernel `h` taking values `μ.prod μ`-a.e. in
   `Set.Icc a b`, and any `2 ≤ n`, the centered U-statistic `uStatPair h - θ` (with
   `θ = ∫ p, h p.1 p.2 ∂(μ.prod μ)`) has sub-Gaussian moment-generating function with variance
   proxy `((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)` under `Measure.pi`, proved via disjoint-pair
   independence, `hasSubgaussianMGF_of_mem_Icc`, `measurePreserving_piCongrLeft`, and Jensen's
   inequality for `Real.exp`.
4. **Exponential tail inequalities**: upper, lower, weak, strict, and two-sided Hoeffding tail
   bounds both under `Measure.pi` and for arbitrary independent identically distributed families
   `iIndepFun X P` with `∀ i, HasLaw (X i) μ P` (`ProbabilityTheory.uStatPair_measureReal_ge_le`,
   `ProbabilityTheory.uStatPair_measureReal_gt_le`,
   `ProbabilityTheory.uStatPair_measureReal_le_neg_le`,
   `ProbabilityTheory.uStatPair_measureReal_lt_neg_le`, and two-sided companions).
5. **Sample-size-2 base case and optimality witness**: `0 < n / 2` for `2 ≤ n`, explicit `n = 2`
   specialization, and a concrete nontrivial Rademacher-product witness on `Fin 2 → ℝ` showing
   that the sub-Gaussian variance proxy `1` at `n = 2` is sharp.

## Main declarations

* `ProbabilityTheory.uStatPair`, `ProbabilityTheory.uStatPair_def`,
  `ProbabilityTheory.uStatPair_apply`, `ProbabilityTheory.uStatPair_zero`,
  `ProbabilityTheory.uStatPair_one`, `ProbabilityTheory.uStatPair_two`,
  `ProbabilityTheory.uStatPair_const`, `ProbabilityTheory.uStatPair_comp_perm`
* `ProbabilityTheory.measurable_uStatPair`, `ProbabilityTheory.aemeasurable_uStatPair`,
  `ProbabilityTheory.integrable_uStatPair`, `ProbabilityTheory.integrable_uStatPair_of_mem_Icc`,
  `ProbabilityTheory.integral_uStatPair`
* `ProbabilityTheory.pairBlockAvg`, `ProbabilityTheory.pairBlockAvg_def`,
  `ProbabilityTheory.pairBlockAvg_apply`, `ProbabilityTheory.pairBlockAvg_comp_perm`,
  `ProbabilityTheory.pairBlockAvg_two`, `ProbabilityTheory.uStatPair_eq_perm_avg`
* `ProbabilityTheory.hasSubgaussianMGF_pairBlockAvg`,
  `ProbabilityTheory.hasSubgaussianMGF_uStatPair`,
  `ProbabilityTheory.hasSubgaussianMGF_uStatPair_of_iIndepFun`
* `ProbabilityTheory.uStatPair_pi_measureReal_ge_le`,
  `ProbabilityTheory.uStatPair_pi_measureReal_gt_le`,
  `ProbabilityTheory.uStatPair_pi_measureReal_le_neg_le`,
  `ProbabilityTheory.uStatPair_pi_measureReal_lt_neg_le`,
  `ProbabilityTheory.uStatPair_pi_measureReal_abs_ge_le`,
  `ProbabilityTheory.uStatPair_pi_measureReal_abs_gt_le`
* `ProbabilityTheory.uStatPair_measureReal_ge_le`,
  `ProbabilityTheory.uStatPair_measureReal_gt_le`,
  `ProbabilityTheory.uStatPair_measureReal_le_neg_le`,
  `ProbabilityTheory.uStatPair_measureReal_lt_neg_le`,
  `ProbabilityTheory.uStatPair_measureReal_abs_ge_le`,
  `ProbabilityTheory.uStatPair_measureReal_abs_gt_le`
* `ProbabilityTheory.div_two_pos_of_two_le`,
  `ProbabilityTheory.uStatPair_two_measureReal_ge_le`,
  `ProbabilityTheory.exists_nontrivial_uStatPair_witness`

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*,
  J. Amer. Statist. Assoc. 58 (1963), 13–30, Equation (5.7).
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Order-2 U-Statistics and Basic Properties -/

section Definitions

/-- Complete order-2 U-statistic `uStatPair h x` associated with a kernel `h : α → α → ℝ` on a
sample `x : Fin n → α`, averaging `h (x i) (x j)` over all ordered off-diagonal pairs `i ≠ j`.
When `n < 2`, the off-diagonal sum is empty so `uStatPair h x = 0`. -/
@[expose] noncomputable def uStatPair {α : Type*} (h : α → α → ℝ) {n : ℕ} (x : Fin n → α) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), h (x p.1) (x p.2)

/-- Defining formula for `ProbabilityTheory.uStatPair`. -/
lemma uStatPair_def {α : Type*} (h : α → α → ℝ) {n : ℕ} (x : Fin n → α) :
    uStatPair h x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), h (x p.1) (x p.2) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.uStatPair`. -/
lemma uStatPair_apply {α : Type*} (h : α → α → ℝ) {n : ℕ} (x : Fin n → α) :
    uStatPair h x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), h (x p.1) (x p.2) :=
  rfl

private lemma card_offDiag_fin (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card = n * (n - 1) := by
  rw [show Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = Finset.univ.offDiag by
    ext p; simp [Finset.mem_offDiag], Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.mul_sub_one]

/-- On an empty sample (`n = 0`), `uStatPair h x` vanishes. -/
theorem uStatPair_zero {α : Type*} (h : α → α → ℝ) (x : Fin 0 → α) :
    uStatPair h x = 0 := by
  simp [uStatPair_def]

/-- On a singleton sample (`n = 1`), `uStatPair h x` vanishes. -/
theorem uStatPair_one {α : Type*} (h : α → α → ℝ) (x : Fin 1 → α) :
    uStatPair h x = 0 := by
  simp [uStatPair_def]

/-- On a two-point sample (`n = 2`), `uStatPair h x = 2⁻¹ * (h (x 0) (x 1) + h (x 1) (x 0))`. -/
theorem uStatPair_two {α : Type*} (h : α → α → ℝ) (x : Fin 2 → α) :
    uStatPair h x = 2⁻¹ * (h (x 0) (x 1) + h (x 1) (x 0)) := by
  rw [uStatPair_def]
  norm_num
  have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide)]

/-- For `2 ≤ n`, the order-2 U-statistic of a constant kernel `fun _ _ ↦ c` equals `c`. -/
theorem uStatPair_const {α : Type*} (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (x : Fin n → α) :
    uStatPair (fun _ _ ↦ c) x = c := by
  rw [uStatPair_def, Finset.sum_const, card_offDiag_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [inv_mul_cancel₀ (mul_ne_zero hn0 hn1), one_mul]

/-- Precomposing the sample `x` with any coordinate permutation `σ : Equiv.Perm (Fin n)` leaves
`uStatPair h x` invariant. -/
theorem uStatPair_comp_perm {α : Type*} (h : α → α → ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → α) :
    uStatPair h (x ∘ σ) = uStatPair h x := by
  rw [uStatPair_def, uStatPair_def]
  congr 1
  simp only [Finset.sum_filter]
  exact Fintype.sum_equiv (Equiv.prodCongr σ σ)
    (fun p ↦ if p.1 ≠ p.2 then h ((x ∘ σ) p.1) ((x ∘ σ) p.2) else 0)
    (fun p ↦ if p.1 ≠ p.2 then h (x p.1) (x p.2) else 0)
    fun p ↦ by simp

/-- Disjoint pair-block average `pairBlockAvg h σ x` of kernel `h` on `x : Fin n → α` after
permuting coordinates by `σ : Equiv.Perm (Fin n)`, averaging `h` across `n / 2` disjoint
consecutive pairs `(σ (2j), σ (2j + 1))`. -/
@[expose] noncomputable def pairBlockAvg {α : Type*} (h : α → α → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → α) : ℝ :=
  ((n / 2 : ℕ) : ℝ)⁻¹ *
    ∑ j : Fin (n / 2),
      h (x (σ ⟨2 * j.1, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.2 two_pos)
          (Nat.mul_div_le n 2)⟩))
        (x (σ ⟨2 * j.1 + 1, Nat.lt_of_lt_of_le
          (Nat.le_trans ((Nat.mul_succ 2 j.1).symm ▸ Nat.lt_succ_self _)
            (Nat.mul_le_mul_left 2 j.2))
          (Nat.mul_div_le n 2)⟩))

/-- Defining formula for `ProbabilityTheory.pairBlockAvg`. -/
lemma pairBlockAvg_def {α : Type*} (h : α → α → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    pairBlockAvg h σ x = ((n / 2 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (n / 2),
        h (x (σ ⟨2 * j.1, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.2 two_pos)
            (Nat.mul_div_le n 2)⟩))
          (x (σ ⟨2 * j.1 + 1, Nat.lt_of_lt_of_le
            (Nat.le_trans ((Nat.mul_succ 2 j.1).symm ▸ Nat.lt_succ_self _)
              (Nat.mul_le_mul_left 2 j.2))
            (Nat.mul_div_le n 2)⟩)) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.pairBlockAvg`. -/
lemma pairBlockAvg_apply {α : Type*} (h : α → α → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    pairBlockAvg h σ x = ((n / 2 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (n / 2),
        h (x (σ ⟨2 * j.1, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left j.2 two_pos)
            (Nat.mul_div_le n 2)⟩))
          (x (σ ⟨2 * j.1 + 1, Nat.lt_of_lt_of_le
            (Nat.le_trans ((Nat.mul_succ 2 j.1).symm ▸ Nat.lt_succ_self _)
              (Nat.mul_le_mul_left 2 j.2))
            (Nat.mul_div_le n 2)⟩)) :=
  rfl

/-- Evaluating `pairBlockAvg` at permutation `σ` and sample `x` equals evaluating it at the
identity permutation `1` and the reindexed sample `x ∘ σ`. -/
theorem pairBlockAvg_comp_perm {α : Type*} (h : α → α → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    pairBlockAvg h σ x = pairBlockAvg h 1 (x ∘ σ) :=
  rfl

/-- For `n = 2`, `pairBlockAvg h σ x` reduces to the single kernel evaluation
`h (x (σ 0)) (x (σ 1))`. -/
theorem pairBlockAvg_two {α : Type*} (h : α → α → ℝ) (σ : Equiv.Perm (Fin 2))
    (x : Fin 2 → α) :
    pairBlockAvg h σ x = h (x (σ 0)) (x (σ 1)) := by
  rw [pairBlockAvg_def]
  have hfin : (Finset.univ : Finset (Fin (2 / 2))) = {0} := by decide
  rw [hfin, Finset.sum_singleton]
  norm_num

end Definitions

private lemma two_mul_lt_of_lt_div_two {n j : ℕ} (hj : j < n / 2) : 2 * j < n :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj two_pos) (Nat.mul_div_le n 2)

private lemma two_mul_add_one_lt_of_lt_div_two {n j : ℕ} (hj : j < n / 2) :
    2 * j + 1 < n :=
  Nat.lt_of_lt_of_le
    (Nat.le_trans ((Nat.mul_succ 2 j).symm ▸ Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 hj))
    (Nat.mul_div_le n 2)

/-! ### 2. Measurability, Integrability, and Unbiasedness -/

section IntegrabilityAndMean

private lemma measurePreserving_pair_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    MeasurePreserving (fun x : Fin n → α ↦ (x i₁, x i₂))
      (Measure.pi fun _ : Fin n ↦ μ) (μ.prod μ) := by
  have h_indep : iIndepFun (fun i (x : Fin n → α) ↦ x i) (Measure.pi fun _ : Fin n ↦ μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have h12 : (fun x : Fin n → α ↦ x i₁) ⟂ᵢ[Measure.pi fun _ : Fin n ↦ μ]
      (fun x : Fin n → α ↦ x i₂) :=
    h_indep.indepFun hne
  have hlaw_i (i : Fin n) : HasLaw (fun x : Fin n → α ↦ x i) μ (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw
  have hlaw_pair : HasLaw (fun x : Fin n → α ↦ (x i₁, x i₂)) (μ.prod μ)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    h12.hasLaw_prod (hlaw_i i₁) (hlaw_i i₂)
  exact hlaw_pair.measurePreserving ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂))

/-- If `Function.uncurry h` is measurable on `α × α`, then `uStatPair h` is measurable on
`Fin n → α`. -/
theorem measurable_uStatPair {α : Type*} [MeasurableSpace α] {h : α → α → ℝ}
    (hh : Measurable (Function.uncurry h)) {n : ℕ} :
    Measurable (uStatPair h (n := n)) := by
  have heq : (uStatPair h (n := n)) = fun x ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        Function.uncurry h (x p.1, x p.2) :=
    rfl
  rw [heq]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun p _ ↦
    hh.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))

/-- If `Function.uncurry h` is `μ.prod μ`-almost everywhere measurable, then `uStatPair h` is
`Measure.pi (fun _ ↦ μ)`-almost everywhere measurable. -/
theorem aemeasurable_uStatPair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ)) {n : ℕ} :
    AEMeasurable (uStatPair h (n := n)) (Measure.pi fun _ : Fin n ↦ μ) := by
  have heq : (uStatPair h (n := n)) = fun x ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        Function.uncurry h (x p.1, x p.2) :=
    rfl
  rw [heq]
  refine AEMeasurable.const_mul ?_ _
  have hsum_fn :
      (fun x : Fin n → α ↦
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          Function.uncurry h (x p.1, x p.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        fun x : Fin n → α ↦ Function.uncurry h (x p.1, x p.2) := by
    ext x
    simp
  rw [hsum_fn]
  exact Finset.aemeasurable_sum (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
    fun p hp ↦ hh.comp_quasiMeasurePreserving
      (measurePreserving_pair_pi (Finset.mem_filter.mp hp).2).quasiMeasurePreserving

/-- If `Function.uncurry h` is `μ.prod μ`-integrable on `α × α`, then `uStatPair h` is integrable
under the product probability measure `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem integrable_uStatPair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh : Integrable (Function.uncurry h) (μ.prod μ)) {n : ℕ} :
    Integrable (uStatPair h (n := n)) (Measure.pi fun _ : Fin n ↦ μ) := by
  have heq : (uStatPair h (n := n)) = fun x ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        Function.uncurry h (x p.1, x p.2) :=
    rfl
  rw [heq]
  refine Integrable.const_mul ?_ _
  refine MeasureTheory.integrable_finsetSum
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  exact (measurePreserving_pair_pi hne).integrable_comp_of_integrable hh

/-- If `Function.uncurry h` is `μ.prod μ`-almost everywhere measurable and bounded `μ.prod μ`-a.e.
in `Set.Icc a b`, then `uStatPair h` is integrable under `Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem integrable_uStatPair_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b) {n : ℕ} :
    Integrable (uStatPair h (n := n)) (Measure.pi fun _ : Fin n ↦ μ) :=
  integrable_uStatPair (Integrable.of_mem_Icc a b hh hb)

/-- **Unbiasedness of `uStatPair`**: for `2 ≤ n` and any `μ.prod μ`-integrable kernel `h`, the
expectation of `uStatPair h` under `Measure.pi (fun _ : Fin n ↦ μ)` equals
`∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)`. -/
theorem integral_uStatPair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ}
    (hh : Integrable (Function.uncurry h) (μ.prod μ)) {n : ℕ} (hn : 2 ≤ n) :
    (∫ x : Fin n → α, uStatPair h x ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ) := by
  have hint (p : Fin n × Fin n)
      (hp : p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) :
      Integrable (fun x : Fin n → α ↦ h (x p.1) (x p.2)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurePreserving_pair_pi (Finset.mem_filter.mp hp).2).integrable_comp_of_integrable
      (g := Function.uncurry h) hh
  have heval (p : Fin n × Fin n)
      (hp : p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)) :
      (∫ x : Fin n → α, h (x p.1) (x p.2) ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∫ q : α × α, h q.1 q.2 ∂(μ.prod μ) := by
    have hmp := measurePreserving_pair_pi (μ := μ) (Finset.mem_filter.mp hp).2
    exact hmp.hasLaw.integral_comp (f := Function.uncurry h) hh.aestronglyMeasurable
  simp_rw [uStatPair_def]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ hint,
    Finset.sum_congr rfl heval, Finset.sum_const, card_offDiag_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  rw [inv_mul_cancel₀ (mul_ne_zero hn0 hn1), one_mul]

end IntegrabilityAndMean

/-! ### 3. Exact Permutation-Averaging Identity -/

section PermutationAveraging

private lemma exists_perm_pair_eq {α : Type*}
    {p₁ p₂ q₁ q₂ : α} (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂) :
    ∃ τ : Equiv.Perm α, τ p₁ = q₁ ∧ τ p₂ = q₂ := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap p₁ q₁
  let τ₂ : Equiv.Perm α := Equiv.swap (τ₁ p₂) q₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · have hτ₁_p₁ : τ₁ p₁ = q₁ := Equiv.swap_apply_left p₁ q₁
    have hne : q₁ ≠ τ₁ p₂ := by
      intro heq
      apply hp
      exact τ₁.injective (hτ₁_p₁.trans heq)
    rw [Equiv.Perm.mul_apply, hτ₁_p₁, Equiv.swap_apply_of_ne_of_ne hne hq]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

private lemma card_perm_pair_fiber {n : ℕ} {i₀ i₁ : Fin n}
    (p q : Fin n × Fin n) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁) = p)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁) = q)).card := by
  obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_pair_eq hp hq
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    have hσ1 : σ i₀ = p.1 := congrArg Prod.fst hσ
    have hσ2 : σ i₁ = p.2 := congrArg Prod.snd hσ
    exact Prod.ext (by simp [Equiv.Perm.mul_apply, hσ1, hτ1])
      (by simp [Equiv.Perm.mul_apply, hσ2, hτ2])
  · intro σ₁ _ σ₂ _ heq
    exact (Equiv.mulLeft τ).injective heq
  · intro σ' hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    have hσ'1 : σ' i₀ = q.1 := congrArg Prod.fst hσ'
    have hσ'2 : σ' i₁ = q.2 := congrArg Prod.snd hσ'
    exact Prod.ext (by simp [Equiv.Perm.mul_apply, hσ'1, τ.symm_apply_eq.mpr hτ1.symm])
      (by simp [Equiv.Perm.mul_apply, hσ'2, τ.symm_apply_eq.mpr hτ2.symm])

/-- **Hoeffding permutation-averaging identity**: for every `2 ≤ n` and every kernel
`h : α → α → ℝ`, the sample U-statistic `uStatPair h x` equals the uniform average over
`Equiv.Perm (Fin n)` of the disjoint pair-block average `pairBlockAvg h σ x`. -/
theorem uStatPair_eq_perm_avg {α : Type*} (h : α → α → ℝ) {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → α) :
    ((Nat.factorial n : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), pairBlockAvg h σ x = uStatPair h x := by
  let offDiag : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp₀ : p₀.1 ≠ p₀.2 := by simp [p₀, Fin.ext_iff]
  have hinner (j : Fin (n / 2)) :
      ∑ σ : Equiv.Perm (Fin n),
          h (x (σ ⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩))
            (x (σ ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩)) =
        ∑ p ∈ offDiag,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩) = p₀)).card : ℝ) * h (x p.1) (x p.2) := by
    let i₀ : Fin n := ⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩
    let i₁ : Fin n := ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩
    let f : Equiv.Perm (Fin n) → Fin n × Fin n := fun σ ↦ (σ i₀, σ i₁)
    have hf_maps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), f σ ∈ offDiag := by
      intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
      have hval : 2 * j.1 = 2 * j.1 + 1 := congrArg Fin.val (σ.injective heq)
      omega
    have hfib := Finset.sum_fiberwise_of_maps_to' (g := f) hf_maps
      (fun p : Fin n × Fin n ↦ h (x p.1) (x p.2))
    have hlhs :
        (∑ σ : Equiv.Perm (Fin n), h (x (σ i₀)) (x (σ i₁))) =
          ∑ p ∈ offDiag, ∑ _σ ∈ Finset.univ.filter (fun σ ↦ f σ = p), h (x p.1) (x p.2) :=
      hfib.symm
    rw [hlhs]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hcard_p := card_perm_pair_fiber (i₀ := i₀) (i₁ := i₁) p p₀ hp_ne hp₀
    have h01 :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀, σ i₁) = p₀)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
            (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩) = p₀)).card := by
      obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_pair_eq (p₁ := i₀) (p₂ := i₁)
        (q₁ := (⟨0, by omega⟩ : Fin n)) (q₂ := ⟨1, by omega⟩)
        (by simp [i₀, i₁, Fin.ext_iff]) (by simp [Fin.ext_iff])
      refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        have hσ0 : σ i₀ = p₀.1 := congrArg Prod.fst hσ
        have hσ1 : σ i₁ = p₀.2 := congrArg Prod.snd hσ
        exact Prod.ext
          (by simp [Equiv.Perm.mul_apply, τ.symm_apply_eq.mpr hτ0.symm, hσ0])
          (by simp [Equiv.Perm.mul_apply, τ.symm_apply_eq.mpr hτ1.symm, hσ1])
      · intro σ₁ _ σ₂ _ heq
        exact (Equiv.mulRight τ⁻¹).injective heq
      · intro σ' hσ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
        refine ⟨σ' * τ, ?_, by simp⟩
        have hσ'0 : σ' ⟨0, by omega⟩ = p₀.1 := congrArg Prod.fst hσ'
        have hσ'1 : σ' ⟨1, by omega⟩ = p₀.2 := congrArg Prod.snd hσ'
        exact Prod.ext (by simp [Equiv.Perm.mul_apply, hτ0, hσ'0])
          (by simp [Equiv.Perm.mul_apply, hτ1, hσ'1])
    exact congrArg Nat.cast (hcard_p.trans h01)
  let C : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩) = p₀)).card
  have hC_rel : n * (n - 1) * C = Nat.factorial n := by
    let f₀ : Equiv.Perm (Fin n) → Fin n × Fin n := fun σ ↦ (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)
    have hf₀_maps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), f₀ σ ∈ offDiag := by
      intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
      have hval : (0 : ℕ) = 1 := congrArg Fin.val (σ.injective heq)
      omega
    have hfib := Finset.card_eq_sum_card_fiberwise hf₀_maps
    have hconst : ∀ p ∈ offDiag, (Finset.univ.filter (fun σ ↦ f₀ σ = p)).card = C := by
      intro p hp
      exact card_perm_pair_fiber p p₀ (Finset.mem_filter.mp hp).2 hp₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_offDiag_fin,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
    exact hfib.symm
  have hC_pos : 0 < C := by
    by_contra hC0
    have hzero : C = 0 := Nat.eq_zero_of_not_pos hC0
    rw [hzero, mul_zero] at hC_rel
    exact (Nat.factorial_pos n).ne hC_rel
  have hC_real : (C : ℝ) / (Nat.factorial n : ℝ) = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
    have hC_cast : ((n : ℝ) * ((n : ℝ) - 1)) * (C : ℝ) = (Nat.factorial n : ℝ) := by
      have hcast : ((n * (n - 1) * C : ℕ) : ℝ) = (Nat.factorial n : ℝ) := congrArg Nat.cast hC_rel
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      exact hcast
    have hfact_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    rw [← hC_cast]
    field_simp [hn0, hn1, hC_ne]
  simp_rw [pairBlockAvg_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hk0 : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uStatPair_def, ← hC_real]
  calc
    (Nat.factorial n : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ)⁻¹ * (((n / 2 : ℕ) : ℝ) *
        ((C : ℝ) * ∑ p ∈ offDiag, h (x p.1) (x p.2))))
      = ((C : ℝ) / (Nat.factorial n : ℝ)) * ∑ p ∈ offDiag, h (x p.1) (x p.2) := by
        field_simp [hk0]
    _ = _ := by rfl

end PermutationAveraging

/-! ### 4. Disjoint Pair-Block Independence and Sub-Gaussian MGF Transfer -/

section SubgaussianTransfer

private lemma iIndepFun_pairBlock_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (j : Fin (n / 2)) (x : Fin n → α) ↦
        (x ⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩,
         x ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  classical
  let π := Measure.pi fun _ : Fin n ↦ μ
  let e₀ (j : Fin (n / 2)) : Fin n := ⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩
  let e₁ (j : Fin (n / 2)) : Fin n := ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩
  let pair (j : Fin (n / 2)) (x : Fin n → α) : α × α := (x (e₀ j), x (e₁ j))
  let A (j : Fin (n / 2)) : Finset (Fin n) := {e₀ j, e₁ j}
  have hA_disj : ∀ {a b : Fin (n / 2)}, a ≠ b → Disjoint (A a) (A b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    rcases ha with rfl | rfl <;> rcases hb with h | h <;>
      have hv := congrArg Fin.val h <;> simp only [e₀, e₁] at hv <;> omega
  have h_coord : iIndepFun (fun i (x : Fin n → α) ↦ x i) π :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]
    let B : Finset (Fin n) := S.biUnion A
    have hAB : Disjoint (A a) B :=
      (Finset.disjoint_biUnion_right (A a) S A).mpr fun j hj ↦
        hA_disj fun heq ↦ ha (heq ▸ hj)
    have htup : (fun x (i : A a) ↦ x i.1) ⟂ᵢ[π] (fun x (i : B) ↦ x i.1) :=
      h_coord.indepFun_finset (A a) B hAB fun _ ↦ measurable_pi_apply _
    let φ : (A a → α) → α × α := fun y ↦
      (y ⟨e₀ a, by simp [A]⟩, y ⟨e₁ a, by simp [A]⟩)
    have hφ : Measurable φ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let U : Set (A a → α) := φ ⁻¹' sets a
    have hU : MeasurableSet U := hφ (hsets a (Finset.mem_insert_self a S))
    let ψ (j : S) (y : B → α) : α × α :=
      (y ⟨e₀ j.1, Finset.subset_biUnion_of_mem A j.2 (by simp [A])⟩,
       y ⟨e₁ j.1, Finset.subset_biUnion_of_mem A j.2 (by simp [A])⟩)
    have hψ (j : S) : Measurable (ψ j) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let V : Set (B → α) := ⋂ j : S, ψ j ⁻¹' sets j.1
    have hV : MeasurableSet V :=
      MeasurableSet.iInter fun j ↦ (hψ j) (hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hpreU : (fun x (i : A a) ↦ x i.1) ⁻¹' U = pair a ⁻¹' sets a := rfl
    have hpreV : (fun x (i : B) ↦ x i.1) ⁻¹' V = ⋂ j ∈ S, pair j ⁻¹' sets j := by
      ext x
      simp [V, ψ, pair]
    rw [← hpreU, ← hpreV]
    exact htup.measure_inter_preimage_eq_mul U V hU hV

/-- For `2 ≤ n` and any permutation `σ : Equiv.Perm (Fin n)`, the centered disjoint pair-block
average `pairBlockAvg h σ - ∫ p, h p.1 p.2 ∂(μ.prod μ)` has sub-Gaussian moment-generating
function with variance proxy `((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)` under
`Measure.pi (fun _ : Fin n ↦ μ)`. -/
theorem hasSubgaussianMGF_pairBlockAvg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    HasSubgaussianMGF
      (fun x : Fin n → α ↦ pairBlockAvg h σ x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))
      (((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  let π := Measure.pi fun _ : Fin n ↦ μ
  let θ : ℝ := ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  let k : ℕ := n / 2
  have hk_pos : 0 < k := by dsimp [k]; omega
  have h1 : HasSubgaussianMGF (fun x : Fin n → α ↦ pairBlockAvg h 1 x - θ)
      (c₀ / (k : ℝ≥0)) π := by
    let pair (j : Fin k) (x : Fin n → α) : α × α :=
      (x ⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩,
       x ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩)
    let g : α × α → ℝ := fun p ↦ h p.1 p.2 - θ
    have hg_sg : HasSubgaussianMGF g c₀ (μ.prod μ) :=
      hasSubgaussianMGF_of_mem_Icc hh hb
    have hpair_law (j : Fin k) : HasLaw (pair j) (μ.prod μ) π :=
      (measurePreserving_pair_pi (μ := μ)
        (by simp [Fin.ext_iff] :
          (⟨2 * j.1, two_mul_lt_of_lt_div_two j.2⟩ : Fin n) ≠
            ⟨2 * j.1 + 1, two_mul_add_one_lt_of_lt_div_two j.2⟩)).hasLaw
    have hj_sg (j : Fin k) : HasSubgaussianMGF (g ∘ pair j) c₀ π := by
      have hmap : HasSubgaussianMGF g c₀ (π.map (pair j)) := by
        rwa [(hpair_law j).map_eq]
      exact hmap.of_map (hpair_law j).aemeasurable
    have h_indep_pair : iIndepFun pair π := iIndepFun_pairBlock_pi μ n
    have h_indep_Z : iIndepFun (fun j ↦ g ∘ pair j) π := by
      refine h_indep_pair.comp₀ (fun _ ↦ g) (fun j ↦ (hpair_law j).aemeasurable) fun j ↦ ?_
      rw [(hpair_law j).map_eq]
      exact hh.sub_const θ
    have hsum_sg : HasSubgaussianMGF (fun x : Fin n → α ↦ ∑ j : Fin k, (g ∘ pair j) x)
        (∑ _ : Fin k, c₀) π :=
      HasSubgaussianMGF.sum_of_iIndepFun h_indep_Z fun j _ ↦ hj_sg j
    have hscaled : HasSubgaussianMGF
        (fun x : Fin n → α ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (g ∘ pair j) x)
        (⟨((k : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (∑ _ : Fin k, c₀)) π :=
      hsum_sg.const_mul (k : ℝ)⁻¹
    have hparam : NNReal.mk (((k : ℝ)⁻¹) ^ 2) (sq_nonneg _) * (∑ _ : Fin k, c₀) =
        c₀ / (k : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_natCast,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, NNReal.coe_nsmul, nsmul_eq_mul]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp [hk_ne]
    have hfun : (fun x : Fin n → α ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (g ∘ pair j) x) =
        fun x : Fin n → α ↦ pairBlockAvg h 1 x - θ := by
      ext x
      simp only [Function.comp_apply, g, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, pairBlockAvg_def,
        Equiv.Perm.coe_one, id_eq]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      change (k : ℝ)⁻¹ * ∑ j : Fin k, h (pair j x).1 (pair j x).2 - (k : ℝ)⁻¹ * ((k : ℝ) * θ) =
        (k : ℝ)⁻¹ * ∑ j : Fin k, h (pair j x).1 (pair j x).2 - θ
      rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
    rw [hfun] at hscaled
    convert hscaled using 1
    exact hparam.symm
  let Φ : (Fin n → α) ≃ᵐ (Fin n → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) (σ : Fin n ≃ Fin n)
  have hmp : MeasurePreserving Φ.symm π π :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) (σ : Fin n ≃ Fin n)).symm
  have h1_map : HasSubgaussianMGF (fun x : Fin n → α ↦ pairBlockAvg h 1 x - θ)
      (c₀ / (k : ℝ≥0)) (π.map Φ.symm) := by
    rwa [hmp.map_eq]
  have hmap := HasSubgaussianMGF.of_map hmp.measurable.aemeasurable h1_map
  have hcomp : (fun x : Fin n → α ↦ pairBlockAvg h 1 x - θ) ∘ Φ.symm =
      fun x : Fin n → α ↦ pairBlockAvg h σ x - θ := by
    ext x
    simp only [Function.comp_apply, sub_left_inj]
    rw [pairBlockAvg_comp_perm]
    exact congrArg (pairBlockAvg h 1)
      (funext fun i ↦ Equiv.piCongrLeft_symm_apply (fun _ : Fin n ↦ α) (σ : Fin n ≃ Fin n) x i)
  rw [hcomp] at hmap
  exact hmap

/-- **Hoeffding sub-Gaussian MGF theorem for order-2 U-statistics**: for any probability measure
`μ`, any `AEMeasurable` kernel `h : α → α → ℝ` taking values `μ.prod μ`-almost everywhere in
`Set.Icc a b`, and any `2 ≤ n`, the centered order-2 U-statistic
`uStatPair h - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)` has sub-Gaussian moment-generating function
with variance proxy `((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)` under `Measure.pi`. -/
theorem hasSubgaussianMGF_uStatPair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    {n : ℕ} (hn : 2 ≤ n) :
    HasSubgaussianMGF
      (fun x : Fin n → α ↦ uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))
      (((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0))
      (Measure.pi fun _ : Fin n ↦ μ) := by
  let π := Measure.pi fun _ : Fin n ↦ μ
  let θ : ℝ := ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)
  let c : ℝ≥0 := ((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)
  have hσ (σ : Equiv.Perm (Fin n)) :
      HasSubgaussianMGF (fun x : Fin n → α ↦ pairBlockAvg h σ x - θ) c π :=
    hasSubgaussianMGF_pairBlockAvg hh hb hn σ
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hw0 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (0 : ℝ) ≤ (Nat.factorial n : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (Nat.factorial n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hfact_ne]
  have hpt (t : ℝ) (x : Fin n → α) :
      Real.exp (t * (uStatPair h x - θ)) ≤
        ∑ σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ * Real.exp (t * (pairBlockAvg h σ x - θ)) := by
    have havg : t * (uStatPair h x - θ) =
        ∑ σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ • (t * (pairBlockAvg h σ x - θ)) := by
      rw [← uStatPair_eq_perm_avg h hn x]
      simp only [smul_eq_mul, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hfact_ne]
    rw [havg]
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le hw0 hw1
      (fun _ _ ↦ Set.mem_univ _)
  have hint (t : ℝ) :
      Integrable (fun x : Fin n → α ↦ Real.exp (t * (uStatPair h x - θ))) π := by
    have hrhs_int : Integrable
        (fun x : Fin n → α ↦ ∑ σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ * Real.exp (t * (pairBlockAvg h σ x - θ))) π :=
      MeasureTheory.integrable_finsetSum Finset.univ fun σ _ ↦
        ((hσ σ).integrable_exp_mul t).const_mul _
    have hlhs_asm : AEStronglyMeasurable
        (fun x : Fin n → α ↦ Real.exp (t * (uStatPair h x - θ))) π :=
      (((aemeasurable_uStatPair hh).sub_const θ).const_mul t).exp.aestronglyMeasurable
    refine hrhs_int.mono' hlhs_asm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hpt t x
  refine ⟨hint, fun t ↦ ?_⟩
  have hterm_int (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x : Fin n → α ↦
        (Nat.factorial n : ℝ)⁻¹ * Real.exp (t * (pairBlockAvg h σ x - θ))) π :=
    ((hσ σ).integrable_exp_mul t).const_mul _
  calc
    mgf (fun x : Fin n → α ↦ uStatPair h x - θ) π t
      = ∫ x : Fin n → α, Real.exp (t * (uStatPair h x - θ)) ∂π := rfl
    _ ≤ ∫ x : Fin n → α, ∑ σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ * Real.exp (t * (pairBlockAvg h σ x - θ)) ∂π :=
        integral_mono (hint t)
          (MeasureTheory.integrable_finsetSum Finset.univ fun σ _ ↦ hterm_int σ) (hpt t)
    _ = ∑ σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ * mgf (fun x : Fin n → α ↦ pairBlockAvg h σ x - θ) π t := by
        rw [MeasureTheory.integral_finsetSum Finset.univ fun σ _ ↦ hterm_int σ]
        refine Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n),
          (Nat.factorial n : ℝ)⁻¹ * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
        refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ((hσ σ).mgf_le t)
          (by positivity)
    _ = Real.exp ((c : ℝ) * t ^ 2 / 2) := by
        rw [← Finset.sum_mul, hw1, one_mul]

/-- **Hoeffding sub-Gaussian MGF theorem for order-2 U-statistics of arbitrary i.i.d. families**:
if `X : Fin n → Ω → α` is mutually independent under `P` and each `X i` has law `μ`, with `2 ≤ n`
and `h` bounded `μ.prod μ`-a.e. in `Set.Icc a b`, then
`ω ↦ uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)` has sub-Gaussian MGF with
variance proxy `((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)` under `P`. -/
theorem hasSubgaussianMGF_uStatPair_of_iIndepFun {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω}
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) :
    HasSubgaussianMGF
      (fun ω : Ω ↦ uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))
      (((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0)) P := by
  have hpi := hX_indep.hasLaw_pi hX_law
  have hsg := hasSubgaussianMGF_uStatPair hh hb hn
  rw [← hpi.map_eq] at hsg
  exact hsg.of_map hpi.aemeasurable

end SubgaussianTransfer

/-! ### 5. Exponential Tail Bounds -/

section TailBounds

private lemma measureReal_le_abs_le_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {ε : ℝ} :
    P.real {ω | ε ≤ |f ω|} ≤ P.real {ω | ε ≤ f ω} + P.real {ω | ε ≤ -f ω} := by
  have hsub : {ω | ε ≤ |f ω|} = {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := by
    ext ω
    simp [le_abs]
  rw [hsub]
  by_cases htop : P ({ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω}) = ⊤
  · simp only [measureReal_def, htop, ENNReal.toReal_top]
    exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · have h1 : P {ω | ε ≤ f ω} ≠ ⊤ :=
      ne_top_of_le_ne_top htop (measure_mono Set.subset_union_left)
    have h2 : P {ω | ε ≤ -f ω} ≠ ⊤ :=
      ne_top_of_le_ne_top htop (measure_mono Set.subset_union_right)
    simp only [measureReal_def]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (measure_union_le _ _)).trans_eq
      (ENNReal.toReal_add h1 h2)

private lemma uStatPair_exp_exponent_eq {a b ε : ℝ} {n : ℕ} (hab : a < b) (hn : 2 ≤ n) :
    -ε ^ 2 / (2 * ((((‖b - a‖₊ / 2) ^ 2) / ((n / 2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
  have hk0 : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
    coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  field_simp [hk0, hba0]

/-- **Hoeffding upper-tail inequality (`≥ ε`) on `Measure.pi`** for order-2 U-statistics with
bounded kernels. -/
theorem uStatPair_pi_measureReal_ge_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_uStatPair hh hb hn).measure_ge_le hε
  rwa [uStatPair_exp_exponent_eq hab hn] at htail

/-- **Hoeffding strict upper-tail inequality (`> ε`) on `Measure.pi`** for order-2
U-statistics. -/
theorem uStatPair_pi_measureReal_gt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε < uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_pi_measureReal_ge_le hh hb hab hn hε)

/-- **Hoeffding lower-tail inequality (`≤ -ε`) on `Measure.pi`** for order-2 U-statistics. -/
theorem uStatPair_pi_measureReal_le_neg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ) ≤ -ε} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have htail := (hasSubgaussianMGF_uStatPair hh hb hn).neg.measure_ge_le hε
  rw [uStatPair_exp_exponent_eq hab hn] at htail
  refine le_of_eq_of_le ?_ htail
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  constructor <;> intro hx <;> linarith

/-- **Hoeffding strict lower-tail inequality (`< -ε`) on `Measure.pi`** for order-2 U-statistics.
-/
theorem uStatPair_pi_measureReal_lt_neg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ) < -ε} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_pi_measureReal_le_neg_le hh hb hab hn hε)

/-- **Two-sided Hoeffding inequality (`≥ ε`) on `Measure.pi`** for order-2 U-statistics. -/
theorem uStatPair_pi_measureReal_abs_ge_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|} ≤
      2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have h1 := uStatPair_pi_measureReal_ge_le hh hb hab hn hε
  have h2 : (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → α | ε ≤ -(uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    refine le_of_eq_of_le ?_ (uStatPair_pi_measureReal_le_neg_le hh hb hab hn hε)
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  calc
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|}
      ≤ (Measure.pi fun _ : Fin n ↦ μ).real
          {x : Fin n → α | ε ≤ uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} +
          (Measure.pi fun _ : Fin n ↦ μ).real
            {x : Fin n → α | ε ≤ -(uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))} :=
        measureReal_le_abs_le_add
    _ ≤ Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- **Two-sided Hoeffding inequality (`> ε`) on `Measure.pi`** for order-2 U-statistics. -/
theorem uStatPair_pi_measureReal_abs_gt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε < |uStatPair h x - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|} ≤
      2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_pi_measureReal_abs_ge_le hh hb hab hn hε)

/-- **Hoeffding upper-tail inequality (`≥ ε`)** for order-2 U-statistics of mutually independent
random variables `X : Fin n → Ω → α` with common marginal law `μ`. -/
theorem uStatPair_measureReal_ge_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω}
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | ε ≤ uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have htail :=
    (hasSubgaussianMGF_uStatPair_of_iIndepFun hh hb hn hX_indep hX_law).measure_ge_le hε
  rwa [uStatPair_exp_exponent_eq hab hn] at htail

/-- **Hoeffding strict upper-tail inequality (`> ε`)** for order-2 U-statistics of i.i.d. random
variables. -/
theorem uStatPair_measureReal_gt_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | ε < uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_measureReal_ge_le hh hb hab hn hX_indep hX_law hε)

/-- **Hoeffding lower-tail inequality (`≤ -ε`)** for order-2 U-statistics of i.i.d. random
variables. -/
theorem uStatPair_measureReal_le_neg_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω}
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ) ≤ -ε} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have htail :=
    (hasSubgaussianMGF_uStatPair_of_iIndepFun hh hb hn hX_indep hX_law).neg.measure_ge_le hε
  rw [uStatPair_exp_exponent_eq hab hn] at htail
  refine le_of_eq_of_le ?_ htail
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply]
  constructor <;> intro hω <;> linarith

/-- **Hoeffding strict lower-tail inequality (`< -ε`)** for order-2 U-statistics of i.i.d. random
variables. -/
theorem uStatPair_measureReal_lt_neg_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ) < -ε} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_measureReal_le_neg_le hh hb hab hn hX_indep hX_law hε)

/-- **Two-sided Hoeffding inequality (`≥ ε`)** for order-2 U-statistics of i.i.d. random
variables. -/
theorem uStatPair_measureReal_abs_ge_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω}
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | ε ≤ |uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|} ≤
      2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have h1 := uStatPair_measureReal_ge_le hh hb hab hn hX_indep hX_law hε
  have h2 : P.real
      {ω : Ω | ε ≤ -(uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))} ≤
      Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    refine le_of_eq_of_le ?_ (uStatPair_measureReal_le_neg_le hh hb hab hn hX_indep hX_law hε)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hω <;> linarith
  calc
    P.real {ω : Ω | ε ≤ |uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|}
      ≤ P.real
          {ω : Ω | ε ≤ uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} +
          P.real
            {ω : Ω | ε ≤ -(uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ))} :=
        measureReal_le_abs_le_add
    _ ≤ Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) +
          Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) := by ring

/-- **Two-sided Hoeffding inequality (`> ε`)** for order-2 U-statistics of i.i.d. random
variables. -/
theorem uStatPair_measureReal_abs_gt_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | ε < |uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)|} ≤
      2 * Real.exp (-2 * ((n / 2 : ℕ) : ℝ) * ε ^ 2 / (b - a) ^ 2) :=
  (measureReal_mono fun _ hx ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx))).trans
    (uStatPair_measureReal_abs_ge_le hh hb hab hn hX_indep hX_law hε)

end TailBounds

/-! ### 6. Base Case (`n = 2`), Positivity, and Sharpness Witness -/

section BaseCaseAndWitness

/-- For every `2 ≤ n`, the number of disjoint pairs `n / 2` is strictly positive (preventing
vacuous `0`-denominator behavior in Hoeffding's exponent). -/
theorem div_two_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < n / 2 := by
  omega

/-- Sample-size-two base case of Hoeffding's order-2 U-statistic upper-tail bound (`n = 2`,
`n / 2 = 1`). -/
theorem uStatPair_two_measureReal_ge_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure Ω}
    {h : α → α → ℝ} {a b : ℝ}
    (hh : AEMeasurable (Function.uncurry h) (μ.prod μ))
    (hb : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc a b)
    (hab : a < b) {X : Fin 2 → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω : Ω | ε ≤ uStatPair h (fun i ↦ X i ω) - ∫ p : α × α, h p.1 p.2 ∂(μ.prod μ)} ≤
      Real.exp (-2 * ε ^ 2 / (b - a) ^ 2) := by
  have htail := uStatPair_measureReal_ge_le hh hb hab (le_refl 2) hX_indep hX_law hε
  simpa using htail

private lemma one_le_of_forall_cosh_le_exp {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ t : ℝ, (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (c * t ^ 2 / 2)) :
    1 ≤ c := by
  by_contra hc_lt
  push Not at hc_lt
  let δ : ℝ := (1 - c) / (2 * (1 + c ^ 2))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hc_lt) (by positivity)
  let t : ℝ := min (1 / 2) (Real.sqrt δ)
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr hδ_pos)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_one : t ≤ 1 := ht_le_half.trans (by norm_num)
  have ht_sq_le : t ^ 2 ≤ δ := by
    calc
      t ^ 2 ≤ (Real.sqrt δ) ^ 2 := by
        gcongr
        exact min_le_right _ _
      _ = δ := Real.sq_sqrt hδ_pos.le
  have hpos_bnd := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht_pos.le]; exact ht_le_one)
    (n := 4) (by norm_num)
  have hneg_bnd := Real.exp_bound (x := -t)
    (by rw [abs_neg, abs_of_nonneg ht_pos.le]; exact ht_le_one) (n := 4) (by norm_num)
  have h4fact : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one, Nat.reduceAdd,
    h4fact, abs_neg, abs_of_nonneg ht_pos.le] at hpos_bnd hneg_bnd
  have hpos_low : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 * (5 / 96) ≤ Real.exp t := by
    have h1 := (abs_sub_le_iff.mp hpos_bnd).2
    norm_num [Nat.factorial] at h1
    linarith
  have hneg_low : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 - t ^ 4 * (5 / 96) ≤ Real.exp (-t) := by
    have h1 := (abs_sub_le_iff.mp hneg_bnd).2
    norm_num [Nat.factorial] at h1
    linarith [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 3 = -(t ^ 3) by ring]
  have havg_low : 1 + t ^ 2 / 2 - (5 / 96) * t ^ 4 ≤ (Real.exp t + Real.exp (-t)) / 2 := by
    linarith
  have hu0 : 0 ≤ c * t ^ 2 / 2 := by positivity
  have hu1 : c * t ^ 2 / 2 ≤ 1 := by nlinarith
  have hrhs_up := Real.exp_bound' hu0 hu1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hrhs_up
  have hrhs_quad : Real.exp (c * t ^ 2 / 2) ≤
      1 + c * t ^ 2 / 2 + (3 / 16 : ℝ) * c ^ 2 * t ^ 4 := by
    linarith [show (c * t ^ 2 / 2) ^ 2 * (2 + 1) / (2 * 2) = (3 / 16 : ℝ) * c ^ 2 * t ^ 4 by ring]
  have hcomb := havg_low.trans ((h t).trans hrhs_quad)
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hdiv : 1 - c ≤ ((5 / 48 : ℝ) + (3 / 8 : ℝ) * c ^ 2) * t ^ 2 := by
    nlinarith
  have hlt : ((5 / 48 : ℝ) + (3 / 8 : ℝ) * c ^ 2) * t ^ 2 ≤ (1 - c) / 2 := by
    calc
      ((5 / 48 : ℝ) + (3 / 8 : ℝ) * c ^ 2) * t ^ 2
        ≤ (1 + c ^ 2) * t ^ 2 := by nlinarith
      _ ≤ (1 + c ^ 2) * δ := by gcongr
      _ = (1 - c) / 2 := by dsimp [δ]; field_simp
  linarith

/-- **Concrete nontrivial witness and sharpness check**: on the nontrivial space `ℝ` equipped with
the symmetric Rademacher probability law `(1 / 2) • δ_{-1} + (1 / 2) • δ_{1}` and the bilinear
kernel `h x y = x * y` bounded in `[-1, 1]`, at `n = 2` the product mean is `0`, `uStatPair h`
satisfies `HasSubgaussianMGF` with variance proxy `1` (which is sharp: every valid sub-Gaussian
parameter `c` satisfies `1 ≤ c`), and the upper-tail event `{x | 1 ≤ uStatPair h x}` has positive
probability `1 / 2 ≤ exp (-2 * 1 * 1 ^ 2 / (1 - (-1)) ^ 2)`. -/
theorem exists_nontrivial_uStatPair_witness :
    Nontrivial ℝ ∧
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
        let h : ℝ → ℝ → ℝ := fun x y ↦ x * y
        (∫ p : ℝ × ℝ, h p.1 p.2 ∂(μ.prod μ)) = 0 ∧
          HasSubgaussianMGF (fun x : Fin 2 → ℝ ↦ uStatPair h x - 0) 1
            (Measure.pi fun _ : Fin 2 ↦ μ) ∧
          (∀ c : ℝ≥0,
            HasSubgaussianMGF (fun x : Fin 2 → ℝ ↦ uStatPair h x - 0) c
              (Measure.pi fun _ : Fin 2 ↦ μ) → 1 ≤ c) ∧
          (Measure.pi fun _ : Fin 2 ↦ μ).real
            {x : Fin 2 → ℝ | 1 ≤ uStatPair h x - 0} = 1 / 2 ∧
          (1 / 2 : ℝ) ≤ Real.exp (-2 * ((2 / 2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 / (1 - (-1)) ^ 2) := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let h : ℝ → ℝ → ℝ := fun x y ↦ x * y
  have hmeas : Measurable (Function.uncurry h) := continuous_mul.measurable
  have hμ_supp : ∀ᵐ x ∂μ, x = -1 ∨ x = 1 := by
    rw [ae_iff]
    simp [μ, Measure.dirac_apply]
  have hf1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 = -1 ∨ p.1 = 1 :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hμ_supp
  have hf2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 = -1 ∨ p.2 = 1 :=
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hμ_supp
  have hb_ae : ∀ᵐ p ∂(μ.prod μ), h p.1 p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hf1, hf2] with p hp1 hp2
    rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;>
      · rw [hp1, hp2]; norm_num [h]
  have hdirac_int (f : ℝ → ℝ) : ∫ x, f x ∂μ = (f (-1) + f 1) / 2 := by
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    have hpt (a : ℝ) : ∫ x, f x ∂Measure.dirac a = f a := by
      rw [integral_congr_ae (ae_eq_dirac f)]
      simp
    simp only [μ]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, hpt (-1), hpt 1]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hprod_int (f : ℝ × ℝ → ℝ) (hf : Integrable f (μ.prod μ)) :
      ∫ p : ℝ × ℝ, f p ∂(μ.prod μ) =
        (f (-1, -1) + f (-1, 1) + f (1, -1) + f (1, 1)) / 4 := by
    rw [integral_prod _ hf]
    simp_rw [hdirac_int]
    ring
  have hint_h : Integrable (Function.uncurry h) (μ.prod μ) :=
    Integrable.of_mem_Icc (-1) 1 hmeas.aemeasurable hb_ae
  have hmean : (∫ p : ℝ × ℝ, h p.1 p.2 ∂(μ.prod μ)) = 0 := by
    change ∫ p : ℝ × ℝ, Function.uncurry h p ∂(μ.prod μ) = 0
    rw [hprod_int (Function.uncurry h) hint_h]
    norm_num [h]
  have hsg1 : HasSubgaussianMGF (fun x : Fin 2 → ℝ ↦ uStatPair h x - 0) 1
      (Measure.pi fun _ : Fin 2 ↦ μ) := by
    have hsg := hasSubgaussianMGF_uStatPair hmeas.aemeasurable hb_ae (n := 2) (le_refl 2)
    rw [hmean] at hsg
    convert hsg using 1
    ext
    norm_num
  have hmp2 : MeasurePreserving (fun x : Fin 2 → ℝ ↦ (x 0, x 1))
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_pair_pi (by decide : (0 : Fin 2) ≠ 1)
  have hsharp : ∀ c : ℝ≥0,
      HasSubgaussianMGF (fun x : Fin 2 → ℝ ↦ uStatPair h x - 0) c
        (Measure.pi fun _ : Fin 2 ↦ μ) → 1 ≤ c := by
    intro c hc
    have hmgf (t : ℝ) : (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      have hle := hc.mgf_le t
      have h_eq : mgf (fun x : Fin 2 → ℝ ↦ uStatPair h x - 0) (Measure.pi fun _ : Fin 2 ↦ μ) t =
          ∫ p : ℝ × ℝ, Real.exp (t * (p.1 * p.2)) ∂(μ.prod μ) := by
        have hut : (fun x : Fin 2 → ℝ ↦ Real.exp (t * (uStatPair h x - 0))) =
            fun x : Fin 2 → ℝ ↦ Real.exp (t * (x 0 * x 1)) := by
          ext x
          rw [sub_zero, uStatPair_two]
          simp only [h]
          congr 1
          ring
        rw [mgf, hut]
        exact hmp2.hasLaw.integral_comp
          ((measurable_const_mul t).comp continuous_mul.measurable).exp.aestronglyMeasurable
      have hint_exp : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 * p.2))) (μ.prod μ) := by
        have h_ae : ∀ᵐ p ∂(μ.prod μ), Real.exp (t * (p.1 * p.2)) ∈
            Set.Icc (0 : ℝ) (Real.exp |t|) := by
          filter_upwards [hb_ae] with p hp
          refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
          have h1 : |p.1 * p.2| ≤ 1 := abs_le.mpr hp
          calc
            t * (p.1 * p.2) ≤ |t * (p.1 * p.2)| := le_abs_self _
            _ = |t| * |p.1 * p.2| := abs_mul _ _
            _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |t| := mul_one _
        exact Integrable.of_mem_Icc 0 (Real.exp |t|)
          ((measurable_const_mul t).comp continuous_mul.measurable).exp.aemeasurable h_ae
      rw [h_eq, hprod_int _ hint_exp] at hle
      norm_num at hle
      linarith
    exact_mod_cast one_le_of_forall_cosh_le_exp c.coe_nonneg hmgf
  have hprob : (Measure.pi fun _ : Fin 2 ↦ μ).real {x : Fin 2 → ℝ | 1 ≤ uStatPair h x - 0} =
      1 / 2 := by
    have hset : {x : Fin 2 → ℝ | 1 ≤ uStatPair h x - 0} =
        {x : Fin 2 → ℝ | 1 ≤ (x 0) * (x 1)} := by
      ext x
      simp only [Set.mem_ofPred_eq, sub_zero, uStatPair_two, h]
      constructor <;> intro hx <;> linarith
    have hlaw_prod : (Measure.pi fun _ : Fin 2 ↦ μ).real {x : Fin 2 → ℝ | 1 ≤ (x 0) * (x 1)} =
        (μ.prod μ).real {p : ℝ × ℝ | 1 ≤ p.1 * p.2} :=
      hmp2.hasLaw.measureReal_eq (p := fun p : ℝ × ℝ ↦ 1 ≤ p.1 * p.2)
        (measurableSet_le measurable_const continuous_mul.measurable)
    rw [hset, hlaw_prod, Measure.real_def]
    have hae_set : {p : ℝ × ℝ | 1 ≤ p.1 * p.2} =ᵐ[μ.prod μ]
        ({(-1 : ℝ)} ×ˢ {(-1 : ℝ)}) ∪ ({(1 : ℝ)} ×ˢ {(1 : ℝ)}) := by
      filter_upwards [hf1.and hf2] with p ⟨hp1, hp2⟩
      simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
      rcases hp1 with hp1 | hp1 <;> rcases hp2 with hp2 | hp2 <;>
        · rw [hp1, hp2]; norm_num
    have hdisj : Disjoint ({(-1 : ℝ)} ×ˢ {(-1 : ℝ)} : Set (ℝ × ℝ))
        ({(1 : ℝ)} ×ˢ {(1 : ℝ)}) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hp1 hp2
      linarith
    have hm1 : μ {(-1 : ℝ)} = 1 / 2 := by
      simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
      norm_num
    have hp1 : μ {(1 : ℝ)} = 1 / 2 := by
      simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
      norm_num
    have hsum_enn :
        (μ.prod μ) (({(-1 : ℝ)} ×ˢ {(-1 : ℝ)}) ∪ ({(1 : ℝ)} ×ˢ {(1 : ℝ)})) = 1 / 2 := by
      rw [measure_union hdisj ((measurableSet_singleton _).prod (measurableSet_singleton _)),
        Measure.prod_prod, Measure.prod_prod, hm1, hp1]
      calc
        (1 / 2 : ℝ≥0∞) * (1 / 2) + (1 / 2) * (1 / 2)
          = ((1 / 2 : ℝ≥0∞) + (1 / 2)) * (1 / 2) := by ring
        _ = 1 * (1 / 2) := by rw [ENNReal.add_halves]
        _ = 1 / 2 := one_mul _
    rw [measure_congr hae_set, hsum_enn, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
  have htail : (1 / 2 : ℝ) ≤
      Real.exp (-2 * ((2 / 2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 / (1 - (-1)) ^ 2) := by
    rw [← hprob, ← hmean]
    exact uStatPair_pi_measureReal_ge_le hmeas.aemeasurable hb_ae (by norm_num : (-1 : ℝ) < 1)
      (le_refl 2) zero_le_one
  exact ⟨inferInstance, μ, hμ_prob, hmean, hsg1, hsharp, hprob, htail⟩

end BaseCaseAndWitness

end ProbabilityTheory
