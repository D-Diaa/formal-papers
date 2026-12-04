/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Geometric Series and Schmidt's Sequence Bound

Summability and explicit upper bounds for polynomial-weighted geometric series alongside Schmidt's
quadratic recurrence inequality for inexact proximal-gradient methods.

## Main definitions

* `Optimization.polyGeomSum`: infinite polynomial moment `∑' k : ℕ, (k : ℝ) ^ N * γ ^ k` against
  a geometric weight `γ`.

## Main results

* `Optimization.pow_le_factorial_mul_choose`: factorial-binomial domination
  `k ^ N ≤ N! * Nat.choose (k + N) N`.
* `Optimization.summable_nat_pow_mul_geometric`, `Optimization.tendsto_nat_pow_mul_geometric_zero`,
  `Optimization.tsum_choose_add_mul_geometric`: summability, zero limit, and closed-form binomial
  series `∑' k : ℕ, (Nat.choose (k + N) N : ℝ) * γ ^ k = (1 - γ)⁻¹ ^ (N + 1)` for `γ ∈ [0, 1)`.
* `Optimization.summable_poly_mul_geometric`, `Optimization.summable_poly_mul_geometric_shift`,
  `Optimization.summable_abs_poly_mul_geometric`,
  `Optimization.summable_abs_poly_mul_geometric_shift`: summability of `p(k) * γ ^ k` and
  `|p(k)| * γ ^ k` (and shifted variants for `s : ℕ`) for any `p : Polynomial ℝ` and `γ ∈ [0, 1)`.
* `Optimization.polyGeomSum_nonneg`, `Optimization.polyGeomSum_le_factorial_div`,
  `Optimization.sum_range_le_polyGeomSum`, `Optimization.sum_Icc_le_polyGeomSum`: nonnegativity,
  factorial upper bound `N! / (1 - γ) ^ (N + 1)`, and partial-sum bounds for `polyGeomSum`.
* `Optimization.schmidt_seq_le_of_sq_le_add_sum`, `Optimization.schmidt_seq_le_oneBased`:
  zero-based and one-based forms of Schmidt's quadratic recurrence bound, together with an explicit
  evaluation and sharpness results (`Optimization.polyGeomSum_zero_half`,
  `Optimization.schmidt_seq_le_oneBased_sharp`,
  `Optimization.schmidt_seq_le_oneBased_sharp_nonzero_lam`).

## References

* M. Schmidt, N. Le Roux, and F. Bach, *Convergence rates of inexact proximal-gradient methods for
  convex optimization*, Advances in Neural Information Processing Systems 24 (2011), pp. 1458–1466,
  Lemma 1.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison-Wesley, Chapters 5 and 7, ISBN 978-0-201-55802-9.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), 3rd ed., McGraw-Hill Book Company,
  Chapter 3, ISBN 0-07-100276-6.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Chapter 9, ISBN 978-0-521-83378-3.

## Tags

polynomial-geometric series, binomial series, summability, quadratic recurrence, proximal gradient
-/

public section

noncomputable section

namespace Optimization

/-! ### 1. Polynomial-Weighted Geometric Series -/

/-- Elementary factorial-binomial domination `k ^ N ≤ Nat.factorial N * Nat.choose (k + N) N`. -/
theorem pow_le_factorial_mul_choose (N k : ℕ) :
    k ^ N ≤ Nat.factorial N * Nat.choose (k + N) N := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hk : k ≤ k + N + 1 - N := by omega
  exact (Nat.pow_le_pow_left hk N).trans (Nat.pow_sub_le_descFactorial (k + N) N)

/-- For any exponent `N : ℕ` and geometric ratio `γ ∈ [0, 1)`, the series
`∑' k : ℕ, (k : ℝ) ^ N * γ ^ k` is summable. -/
theorem summable_nat_pow_mul_geometric (N : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ N * γ ^ k) :=
  summable_pow_mul_geometric_of_norm_lt_one N (by rwa [Real.norm_of_nonneg hγ0])

/-- For any exponent `N : ℕ` and geometric ratio `γ ∈ [0, 1)`, the sequence
`(k : ℝ) ^ N * γ ^ k` converges to `0` as `k → ∞`. -/
theorem tendsto_nat_pow_mul_geometric_zero (N : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N * γ ^ k) Filter.atTop (nhds 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one N hγ0 hγ1

/-- For any real polynomial `p` and geometric ratio `γ ∈ [0, 1)`, the series
`∑' k : ℕ, p.eval (k : ℝ) * γ ^ k` is summable. -/
theorem summable_poly_mul_geometric (p : Polynomial ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ p.eval (k : ℝ) * γ ^ k) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [add_mul] using hp.add hq
  | monomial n a =>
    simpa [mul_assoc] using (summable_nat_pow_mul_geometric n hγ0 hγ1).mul_left a

/-- For any real polynomial `p`, shift `s : ℕ`, and geometric ratio `γ ∈ [0, 1)`, the shifted
series `∑' k : ℕ, p.eval ((k - s : ℕ) : ℝ) * γ ^ (k - s)` is summable. -/
theorem summable_poly_mul_geometric_shift (p : Polynomial ℝ) (s : ℕ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ p.eval ((k - s : ℕ) : ℝ) * γ ^ (k - s)) := by
  rw [← summable_nat_add_iff s]
  simpa [Nat.add_sub_cancel] using summable_poly_mul_geometric p hγ0 hγ1

/-- For any real polynomial `p` and geometric ratio `γ ∈ [0, 1)`, the absolute series
`∑' k : ℕ, |p.eval (k : ℝ)| * γ ^ k` is summable. -/
theorem summable_abs_poly_mul_geometric (p : Polynomial ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ |p.eval (k : ℝ)| * γ ^ k) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hp.add hq)
    simp only [Polynomial.eval_add]
    calc |p.eval (k : ℝ) + q.eval (k : ℝ)| * γ ^ k
        ≤ (|p.eval (k : ℝ)| + |q.eval (k : ℝ)|) * γ ^ k :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hγ0 k)
      _ = |p.eval (k : ℝ)| * γ ^ k + |q.eval (k : ℝ)| * γ ^ k := add_mul _ _ _
  | monomial n a =>
    refine ((summable_nat_pow_mul_geometric n hγ0 hγ1).mul_left |a|).congr fun k ↦ ?_
    have hk : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    simp only [Polynomial.eval_monomial, abs_mul, abs_pow, hk]
    ring

/-- For any real polynomial `p`, shift `s : ℕ`, and geometric ratio `γ ∈ [0, 1)`, the shifted
absolute series `∑' k : ℕ, |p.eval ((k - s : ℕ) : ℝ)| * γ ^ (k - s)` is summable. -/
theorem summable_abs_poly_mul_geometric_shift (p : Polynomial ℝ) (s : ℕ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable (fun k : ℕ ↦ |p.eval ((k - s : ℕ) : ℝ)| * γ ^ (k - s)) := by
  rw [← summable_nat_add_iff s]
  simpa [Nat.add_sub_cancel] using summable_abs_poly_mul_geometric p hγ0 hγ1

/-- Closed-form binomial-geometric series
`∑' k : ℕ, (Nat.choose (k + N) N : ℝ) * γ ^ k = (1 - γ)⁻¹ ^ (N + 1)` for `γ ∈ [0, 1)`. -/
theorem tsum_choose_add_mul_geometric (N : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑' k : ℕ, (Nat.choose (k + N) N : ℝ) * γ ^ k = (1 - γ)⁻¹ ^ (N + 1) := by
  rw [tsum_choose_mul_geometric_of_norm_lt_one N (by rwa [Real.norm_of_nonneg hγ0]),
    one_div, inv_pow]

/-- Infinite sum `∑' k : ℕ, (k : ℝ) ^ N * γ ^ k` of the `N`-th polynomial moment against a
geometric weight `γ`. -/
@[expose] def polyGeomSum (N : ℕ) (γ : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ N * γ ^ k

/-- Definitional unfolding of `polyGeomSum`. -/
lemma polyGeomSum_def (N : ℕ) (γ : ℝ) :
    polyGeomSum N γ = ∑' k : ℕ, (k : ℝ) ^ N * γ ^ k :=
  rfl

/-- Nonnegativity of `polyGeomSum N γ` for `0 ≤ γ`. -/
lemma polyGeomSum_nonneg (N : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) : 0 ≤ polyGeomSum N γ :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg k) N) (pow_nonneg hγ0 k)

/-- Explicit factorial upper bound
`polyGeomSum N γ ≤ (Nat.factorial N : ℝ) / (1 - γ) ^ (N + 1)` for `γ ∈ [0, 1)`. -/
theorem polyGeomSum_le_factorial_div (N : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    polyGeomSum N γ ≤ (Nat.factorial N : ℝ) / (1 - γ) ^ (N + 1) := by
  have hsum_nat := summable_nat_pow_mul_geometric N hγ0 hγ1
  have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ0]
  have hsum_ch :=
    (summable_choose_mul_geometric_of_norm_lt_one N hnorm).mul_left (Nat.factorial N : ℝ)
  have hle : polyGeomSum N γ ≤
      ∑' k : ℕ, (Nat.factorial N : ℝ) * ((Nat.choose (k + N) N : ℝ) * γ ^ k) := by
    refine hsum_nat.tsum_le_tsum (fun k ↦ ?_) hsum_ch
    have hnat : ((k ^ N : ℕ) : ℝ) ≤ ((Nat.factorial N * Nat.choose (k + N) N : ℕ) : ℝ) := by
      exact_mod_cast pow_le_factorial_mul_choose N k
    push_cast at hnat
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnat (pow_nonneg hγ0 k)
  refine hle.trans_eq ?_
  rw [tsum_mul_left, tsum_choose_add_mul_geometric N hγ0 hγ1, inv_pow, div_eq_mul_inv]

/-- Finite partial sums over `Finset.range K` are bounded above by `polyGeomSum N γ` for
`γ ∈ [0, 1)`. -/
lemma sum_range_le_polyGeomSum (N K : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑ k ∈ Finset.range K, (k : ℝ) ^ N * γ ^ k ≤ polyGeomSum N γ :=
  (summable_nat_pow_mul_geometric N hγ0 hγ1).sum_le_tsum (Finset.range K) fun k _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) N) (pow_nonneg hγ0 k)

/-- Finite partial sums over `Finset.Icc 1 K` are bounded above by `polyGeomSum N γ` for
`γ ∈ [0, 1)`. -/
lemma sum_Icc_le_polyGeomSum (N K : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ N * γ ^ k ≤ polyGeomSum N γ :=
  (summable_nat_pow_mul_geometric N hγ0 hγ1).sum_le_tsum (Finset.Icc 1 K) fun k _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) N) (pow_nonneg hγ0 k)

/-! ### 2. Schmidt's Quadratic Recurrence Bound -/

/-- Index shift between one-based `Finset.Icc 1 (m + 1)` and zero-based `Finset.range (m + 1)`
sums. -/
private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), f i = ∑ i ∈ Finset.range (m + 1), f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun i ↦ f (i + 1)) (m + 1)).symm

/-- Zero-based form of Schmidt's sequence bound: if `u` is nonnegative, `S` is nondecreasing with
`u 0 ^ 2 ≤ S 0`, `lam` is nonnegative, and `u k ^ 2 ≤ S k + ∑ i ∈ Finset.range (k + 1), lam i * u i`
for all `k`, then `u k` is bounded above by the positive root of the majorizing quadratic. -/
theorem schmidt_seq_le_of_sq_le_add_sum {u S lam : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hS : Monotone S) (hS0 : u 0 ^ 2 ≤ S 0)
    (hlam : ∀ k, 0 ≤ lam k)
    (hrec : ∀ k, u k ^ 2 ≤ S k + ∑ i ∈ Finset.range (k + 1), lam i * u i)
    (k : ℕ) :
    u k ≤ (2⁻¹ : ℝ) * (∑ i ∈ Finset.range (k + 1), lam i) +
      Real.sqrt (S k + ((2⁻¹ : ℝ) * (∑ i ∈ Finset.range (k + 1), lam i)) ^ 2) := by
  let Λ : ℕ → ℝ := fun m ↦ (2⁻¹ : ℝ) * ∑ i ∈ Finset.range (m + 1), lam i
  let B : ℕ → ℝ := fun m ↦ Λ m + Real.sqrt (S m + Λ m ^ 2)
  -- Step 1: Establish nonnegativity and monotonicity of the quadratic majorant `B`.
  have hΛ_nonneg : ∀ m, 0 ≤ Λ m :=
    fun m ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hlam i)
  have hS_nonneg : ∀ m, 0 ≤ S m :=
    fun m ↦ (pow_nonneg (hu 0) 2).trans (hS0.trans (hS (Nat.zero_le m)))
  have hB_mono : Monotone B := by
    intro a b hab
    have hΛ_le : Λ a ≤ Λ b := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right hab 1)) (fun i _ _ ↦ hlam i)
    have hΛ_sq_le : Λ a ^ 2 ≤ Λ b ^ 2 :=
      sq_le_sq' (by linarith [hΛ_nonneg a, hΛ_nonneg b]) hΛ_le
    have hsqrt_le : Real.sqrt (S a + Λ a ^ 2) ≤ Real.sqrt (S b + Λ b ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add (hS hab) hΛ_sq_le)
    exact add_le_add hΛ_le hsqrt_le
  -- Step 2: Induct strongly on `k` using monotonicity of `B`.
  change u k ≤ B k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hrad_nonneg : 0 ≤ S m + Λ m ^ 2 := add_nonneg (hS_nonneg m) (sq_nonneg (Λ m))
    have hB_sq : B m ^ 2 = S m + 2 * Λ m * B m := by
      have hsq : Real.sqrt (S m + Λ m ^ 2) ^ 2 = S m + Λ m ^ 2 := Real.sq_sqrt hrad_nonneg
      dsimp [B]
      nlinarith
    have hΛ_le_sqrt : Λ m ≤ Real.sqrt (S m + Λ m ^ 2) := by
      have h1 : Λ m ^ 2 ≤ S m + Λ m ^ 2 := le_add_of_nonneg_left (hS_nonneg m)
      have h2 : Real.sqrt (Λ m ^ 2) ≤ Real.sqrt (S m + Λ m ^ 2) := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (hΛ_nonneg m)] at h2
    have htwoΛ_le_B : 2 * Λ m ≤ B m := by
      dsimp [B]
      linarith
    have htwoΛ_eq : 2 * Λ m = (∑ i ∈ Finset.range m, lam i) + lam m := by
      dsimp [Λ]
      rw [Finset.sum_range_succ]
      ring
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range m, lam i :=
      Finset.sum_nonneg fun i _ ↦ hlam i
    have hlam_le_B : lam m ≤ B m := by linarith
    have hsum_lt_le : ∑ i ∈ Finset.range m, lam i * u i ≤
        (∑ i ∈ Finset.range m, lam i) * B m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left ((ih i him).trans (hB_mono him.le)) (hlam i)
    have hrec_m : u m ^ 2 ≤ S m + (∑ i ∈ Finset.range m, lam i * u i) + lam m * u m := by
      have h0 : u m ^ 2 ≤ S m + ∑ i ∈ Finset.range (m + 1), lam i * u i := hrec m
      rw [Finset.sum_range_succ] at h0
      linarith
    have hu_sq_le : u m ^ 2 ≤ B m ^ 2 + lam m * (u m - B m) := by
      calc
        u m ^ 2 ≤ S m + (∑ i ∈ Finset.range m, lam i * u i) + lam m * u m := hrec_m
        _ ≤ S m + (∑ i ∈ Finset.range m, lam i) * B m + lam m * u m := by linarith
        _ = (S m + 2 * Λ m * B m) + lam m * (u m - B m) := by rw [htwoΛ_eq]; ring
        _ = B m ^ 2 + lam m * (u m - B m) := by rw [hB_sq]
    -- Step 3: Derive a contradiction if `u m > B m`.
    by_contra! hlt
    have hB_nonneg : 0 ≤ B m := add_nonneg (hΛ_nonneg m) (Real.sqrt_nonneg _)
    have hdiff_pos : 0 < u m - B m := sub_pos.mpr hlt
    have hlam_lt : lam m < B m + u m := by linarith
    have hmul_lt : lam m * (u m - B m) < (B m + u m) * (u m - B m) :=
      mul_lt_mul_of_pos_right hlam_lt hdiff_pos
    nlinarith

/-- One-based form of Schmidt's sequence bound: if `u` and `lam` are nonnegative for `k ≥ 1`, `S`
is nondecreasing on `k ≥ 1` with `u 1 ^ 2 ≤ S 1`, and
`u k ^ 2 ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * u i` for all `k ≥ 1`, then the majorizing quadratic
bound holds for every `k ≥ 1`. -/
theorem schmidt_seq_le_oneBased {u S lam : ℕ → ℝ}
    (hu : ∀ k, 1 ≤ k → 0 ≤ u k)
    (hS : ∀ ⦃a b⦄, 1 ≤ a → a ≤ b → S a ≤ S b)
    (hS1 : u 1 ^ 2 ≤ S 1)
    (hlam : ∀ k, 1 ≤ k → 0 ≤ lam k)
    (hrec : ∀ k, 1 ≤ k → u k ^ 2 ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * u i)
    {k : ℕ} (hk : 1 ≤ k) :
    u k ≤ (2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 k, lam i) +
      Real.sqrt (S k + ((2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 k, lam i)) ^ 2) := by
  let u' : ℕ → ℝ := fun j ↦ u (j + 1)
  let S' : ℕ → ℝ := fun j ↦ S (j + 1)
  let lam' : ℕ → ℝ := fun j ↦ lam (j + 1)
  have hu' : ∀ j, 0 ≤ u' j := fun j ↦ hu (j + 1) (Nat.le_add_left 1 j)
  have hS' : Monotone S' :=
    fun a b hab ↦ hS (Nat.le_add_left 1 a) (Nat.add_le_add_right hab 1)
  have hS0' : u' 0 ^ 2 ≤ S' 0 := hS1
  have hlam' : ∀ j, 0 ≤ lam' j := fun j ↦ hlam (j + 1) (Nat.le_add_left 1 j)
  have hrec' : ∀ j, u' j ^ 2 ≤ S' j + ∑ i ∈ Finset.range (j + 1), lam' i * u' i := by
    intro j
    have hj : u (j + 1) ^ 2 ≤ S (j + 1) + ∑ i ∈ Finset.Icc 1 (j + 1), lam i * u i :=
      hrec (j + 1) (Nat.le_add_left 1 j)
    rwa [sum_Icc_one_eq_sum_range (fun i ↦ lam i * u i) j] at hj
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hbound := schmidt_seq_le_of_sq_le_add_sum hu' hS' hS0' hlam' hrec' m
  simpa [u', S', lam', sum_Icc_one_eq_sum_range lam m] using hbound

/-! ### 3. Explicit Evaluations and Sharpness -/

/-- Explicit evaluation `polyGeomSum 0 (2⁻¹ : ℝ) = 2`. -/
theorem polyGeomSum_zero_half : polyGeomSum 0 (2⁻¹ : ℝ) = 2 := by
  simpa [polyGeomSum_def] using tsum_geometric_inv_two

/-- Tightness of `schmidt_seq_le_oneBased` at every index `k ≥ 1`: for any `c > 0`, the strictly
increasing sequence `u k = c * k` with `lam k = 0` and `S k = (c * k) ^ 2` satisfies every
hypothesis of `schmidt_seq_le_oneBased` and achieves equality for all `k ≥ 1`. -/
theorem schmidt_seq_le_oneBased_sharp {c : ℝ} (hc : 0 < c) :
    ∃ u S lam : ℕ → ℝ,
      (∀ k, 1 ≤ k → 0 ≤ u k) ∧
      (∀ ⦃a b⦄, 1 ≤ a → a ≤ b → S a ≤ S b) ∧
      u 1 ^ 2 ≤ S 1 ∧
      (∀ k, 1 ≤ k → 0 ≤ lam k) ∧
      (∀ k, 1 ≤ k → u k ^ 2 ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * u i) ∧
      ∀ k, 1 ≤ k →
        u k = (2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 k, lam i) +
          Real.sqrt (S k + ((2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 k, lam i)) ^ 2) := by
  refine ⟨fun k ↦ c * (k : ℝ), fun k ↦ (c * (k : ℝ)) ^ 2, fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    exact mul_nonneg hc.le (Nat.cast_nonneg k)
  · intro a b _ hab
    have ha0 : 0 ≤ c * (a : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg a)
    have hab' : c * (a : ℝ) ≤ c * (b : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hc.le
    exact sq_le_sq' (by linarith) hab'
  · simp
  · intro _ _
    exact le_rfl
  · intro k _
    simp
  · intro k _
    have hk0 : 0 ≤ c * (k : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg k)
    simp [Real.sqrt_sq hk0]

/-- Tightness of `schmidt_seq_le_oneBased` with strictly positive weights and strictly increasing
majorants: there exist `u S lam : ℕ → ℝ` satisfying every hypothesis of `schmidt_seq_le_oneBased`
with `0 < lam 2` and `S 1 < S 2` such that equality holds at `k = 2`. -/
theorem schmidt_seq_le_oneBased_sharp_nonzero_lam :
    ∃ u S lam : ℕ → ℝ,
      (∀ k, 1 ≤ k → 0 ≤ u k) ∧
      (∀ ⦃a b⦄, 1 ≤ a → a ≤ b → S a ≤ S b) ∧
      u 1 ^ 2 ≤ S 1 ∧
      (∀ k, 1 ≤ k → 0 ≤ lam k) ∧
      (∀ k, 1 ≤ k → u k ^ 2 ≤ S k + ∑ i ∈ Finset.Icc 1 k, lam i * u i) ∧
      0 < lam 2 ∧ S 1 < S 2 ∧
      u 2 = (2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 2, lam i) +
        Real.sqrt (S 2 + ((2⁻¹ : ℝ) * (∑ i ∈ Finset.Icc 1 2, lam i)) ^ 2) := by
  let u : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 2
  let S : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 7 / 2
  let lam : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else 4⁻¹
  refine ⟨u, S, lam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    dsimp [u]
    split_ifs <;> norm_num
  · intro a b _ hab
    dsimp [S]
    split_ifs <;> first | omega | norm_num
  · norm_num [u, S]
  · intro k _
    dsimp [lam]
    split_ifs <;> norm_num
  · intro k hk
    rcases le_or_gt k 1 with hk1 | hk2
    · have hk_eq : k = 1 := Nat.le_antisymm hk1 hk
      subst hk_eq
      norm_num [u, S, lam]
    · have hu_eq : u k = 2 := by simp [u, not_le_of_gt hk2]
      have hS_eq : S k = 7 / 2 := by simp [S, not_le_of_gt hk2]
      have hmem : 2 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by norm_num, hk2⟩
      have hnonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ lam i * u i := by
        intro i _
        dsimp [lam, u]
        split_ifs <;> norm_num
      have hsingle : lam 2 * u 2 ≤ ∑ i ∈ Finset.Icc 1 k, lam i * u i :=
        Finset.single_le_sum hnonneg hmem
      have h2 : lam 2 * u 2 = 1 / 2 := by norm_num [lam, u]
      rw [hu_eq, hS_eq]
      linarith
  · norm_num [lam]
  · norm_num [S]
  · have hsum : ∑ i ∈ Finset.Icc 1 2, lam i = 4⁻¹ := by
      rw [sum_Icc_one_eq_sum_range lam 1, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [lam]
    have h225 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum]
    norm_num [u, S, h225, h64]

end Optimization
