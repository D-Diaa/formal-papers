/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.OrthogonalArray.Strength
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Combinatorics.OrthogonalArray.Hadamard
import PaperLib.Combinatorics.OrthogonalArray.RaoBound
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Orthogonal Array Strength, Rao's General Polynomial Bounds, and Bose-Bush Linear Designs

Combinatorial orthogonal array theory and linear fractional factorial designs over finite fields:

1. **Parameterized orthogonal arrays**:
   `PaperLib.Statistics.ExperimentalDesign.HasOrthogonalArrayParams` packages `OA(N, k, s, t)` on
   arbitrary finite run, factor, and alphabet types on top of `OrthogonalArray.IsStrengthOA` and
   `OrthogonalArray.ExistsOA`.
2. **Rao's general polynomial run-size lower bounds**: `raoPolynomialBound k s t`, integer-valued
   Helmert contrasts `helmertContrast`, product contrast vectors `productContrastVec`, linear
   independence at even strength `2 * u`, and Rao's general lower bound
   `rao_orthogonalArray_runSize_lowerBound` for all strengths `t : ℕ`.
3. **Bose-Bush linear designs, resolution, and alias subgroups**: linear designs `linearDesignEval`,
   confounding alias subgroups `aliasSubgroup`, aliasing equivalence `AreAliased`, resolution via
   `Mathlib`'s `hammingNorm` (`HasResolutionAtLeast`), Resolution-Strength Duality
   `isStrengthOA_linearDesignEval_iff_resolution`, systematic generator/check duality, and
   Rao-saturated projective-ray resolution-III and binary-parity resolution-IV constructions.

## Main definitions

* `PaperLib.Statistics.ExperimentalDesign.HasOrthogonalArrayParams`: parameterized orthogonal array
  predicate `OA(N, k, s, t)` on finite carriers `R`, `C`, `α`.
* `PaperLib.Statistics.ExperimentalDesign.raoPolynomialBound`: Rao's general polynomial run-size
  lower bound $R(k, s, t)$ for even and odd strengths.
* `PaperLib.Statistics.ExperimentalDesign.helmertContrast`,
  `PaperLib.Statistics.ExperimentalDesign.productContrastVec`: integer-valued Helmert contrast
  basis on `Fin s` and product contrast vectors on `R`.
* `PaperLib.Statistics.ExperimentalDesign.linearDesignEval`,
  `PaperLib.Statistics.ExperimentalDesign.aliasSubgroup`,
  `PaperLib.Statistics.ExperimentalDesign.AreAliased`,
  `PaperLib.Statistics.ExperimentalDesign.HasResolutionAtLeast`: linear design array, confounding
  alias subgroup `ker G.mulVecLin`, aliasing relation, and Hamming-weight resolution threshold.
* `PaperLib.Statistics.ExperimentalDesign.systematicGenerator`,
  `PaperLib.Statistics.ExperimentalDesign.systematicCheckMatrix`: systematic generator `[I_m | K]`
  and dual parity-check matrix `[-Kᵀ | I_r]`.

## Main results

* `PaperLib.Statistics.ExperimentalDesign.HasOrthogonalArrayParams.existsOA`: extraction of
  canonical `OrthogonalArray.ExistsOA N k s t` from `HasOrthogonalArrayParams`.
* `PaperLib.Statistics.ExperimentalDesign.mul_raoPolynomialBound_even_eq_odd`: Pascal identity
  `s * raoPolynomialBound (k - 1) s (2 * u) = raoPolynomialBound k s (2 * u + 1)`.
* `PaperLib.Statistics.ExperimentalDesign.linearIndependent_productContrastVec`: linear
  independence of product Helmert contrast vectors of support size at most `u` at strength `2 * u`.
* `PaperLib.Statistics.ExperimentalDesign.rao_orthogonalArray_runSize_lowerBound`: Rao's polynomial
  run-size lower bound `raoPolynomialBound |C| |α| t ≤ |R|` for every strength `t : ℕ`, with
  saturated realizations `exists_rao_even_saturated` and `exists_rao_odd_saturated`.
* `PaperLib.Statistics.ExperimentalDesign.areAliased_iff_forall_eval_eq`: equivalence between
  aliasing and identical linear evaluations across all runs.
* `PaperLib.Statistics.ExperimentalDesign.isStrengthOA_linearDesignEval_iff_resolution`:
  Resolution-Strength Duality over finite fields (`IsStrengthOA t (linearDesignEval G)` iff
  `t ≤ |C|` and `HasResolutionAtLeast (t + 1) G`).
* `PaperLib.Statistics.ExperimentalDesign.aliasSubgroup_systematicGenerator_eq_range`: coincidence
  of `aliasSubgroup (systematicGenerator K)` with the row space of `systematicCheckMatrix K`.
* `PaperLib.Statistics.ExperimentalDesign.exists_boseBush_resolutionThree_saturated`,
  `PaperLib.Statistics.ExperimentalDesign.exists_binaryParity_resolutionFour_saturated`:
  Rao-saturated Bose-Bush projective-ray and binary odd-weight parity designs.

## References

* C. R. Rao, *Factorial experiments derivable from combinatorial arrangements of arrays*,
  Suppl. J. Roy. Statist. Soc. 9 (1947), no. 1, 128–139.
* R. C. Bose and K. A. Bush, *Orthogonal arrays of strength two and three*,
  Ann. Math. Statist. 23 (1952), no. 4, 508–524.
* G. E. P. Box and J. S. Hunter, *The $2^{k-p}$ fractional factorial designs. Part I*,
  Technometrics 3 (1961), no. 3, 311–351.
* A. S. Hedayat, N. J. A. Sloane, and J. Stufken, *Orthogonal Arrays: Theory and Applications*,
  Springer Series in Statistics, Springer-Verlag, New York, 1999.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland Mathematical Library, Vol. 16, North-Holland, Amsterdam, 1977,
  ISBN 0-444-85193-3.
* W. Cary Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* [W. de Launey and D. L. Flannery, *Algebraic Design Theory*][deLauneyFlannery2011],
  Mathematical Surveys and Monographs, Vol. 175, AMS, 2011, doi:10.1090/surv/175.

## Tags

orthogonal array, Rao bound, Helmert contrast, Bose-Bush, fractional factorial, resolution
-/

public section

namespace PaperLib.Statistics.ExperimentalDesign

open Matrix OrthogonalArray

/-! ### Section 1: Orthogonal Array Parameter Predicate -/

section OrthogonalArrayAPI

variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]

/-- Parameterized orthogonal array predicate `OA(N, k, s, t)` on finite run, column, and symbol
types `R`, `C`, `α`. -/
def HasOrthogonalArrayParams (N k s t : ℕ) (A : R → C → α) : Prop :=
  Fintype.card R = N ∧ Fintype.card C = k ∧ Fintype.card α = s ∧
    OrthogonalArray.IsStrengthOA t A

/-- Characterization of `HasOrthogonalArrayParams N k s t A` in terms of carrier cardinalities
and `OrthogonalArray.IsStrengthOA t A`. -/
theorem hasOrthogonalArrayParams_iff {N k s t : ℕ} {A : R → C → α} :
    HasOrthogonalArrayParams N k s t A ↔
      Fintype.card R = N ∧ Fintype.card C = k ∧ Fintype.card α = s ∧
        OrthogonalArray.IsStrengthOA t A :=
  Iff.rfl

/-- Constructor for `HasOrthogonalArrayParams`. -/
theorem HasOrthogonalArrayParams.mk {N k s t : ℕ} {A : R → C → α}
    (hR : Fintype.card R = N) (hC : Fintype.card C = k) (hα : Fintype.card α = s)
    (hA : OrthogonalArray.IsStrengthOA t A) : HasOrthogonalArrayParams N k s t A :=
  ⟨hR, hC, hα, hA⟩

/-- The run count of an `OA(N, k, s, t)` equals `N`. -/
theorem HasOrthogonalArrayParams.card_rows_eq {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : Fintype.card R = N :=
  h.1

/-- The factor count of an `OA(N, k, s, t)` equals `k`. -/
theorem HasOrthogonalArrayParams.card_cols_eq {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : Fintype.card C = k :=
  h.2.1

/-- The alphabet size of an `OA(N, k, s, t)` equals `s`. -/
theorem HasOrthogonalArrayParams.card_sym_eq {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : Fintype.card α = s :=
  h.2.2.1

/-- An `OA(N, k, s, t)` has orthogonal-array strength `t`. -/
theorem HasOrthogonalArrayParams.isStrengthOA {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : OrthogonalArray.IsStrengthOA t A :=
  h.2.2.2

/-- Downward strength monotonicity for `HasOrthogonalArrayParams`: `t' ≤ t` preserves
`OA(N, k, s, -)`. -/
theorem HasOrthogonalArrayParams.mono {N k s t t' : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) (ht' : t' ≤ t) :
    HasOrthogonalArrayParams N k s t' A :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono ht'⟩

/-- Any array satisfying `HasOrthogonalArrayParams N k s t A` witnesses `ExistsOA N k s t`. -/
theorem HasOrthogonalArrayParams.existsOA {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : OrthogonalArray.ExistsOA N k s t :=
  h.2.2.2.existsOA_of_card_eq h.1 h.2.1 h.2.2.1

end OrthogonalArrayAPI

/-! ### Section 2: Rao's General Polynomial Run-Size Lower Bounds -/

section RaoPolynomialBound

/-- Rao's general polynomial lower bound on the run size `N` of an `OA(N, k, s, t)`. -/
@[expose]
def raoPolynomialBound (k s t : ℕ) : ℕ :=
  if t % 2 = 0 then
    ∑ i ∈ Finset.range (t / 2 + 1), k.choose i * (s - 1) ^ i
  else
    ∑ i ∈ Finset.range (t / 2 + 1), k.choose i * (s - 1) ^ i +
      (k - 1).choose (t / 2) * (s - 1) ^ (t / 2 + 1)

/-- Explicit formula for `raoPolynomialBound` at even strength `2 * u`. -/
@[simp, grind =]
theorem raoPolynomialBound_two_mul (k s u : ℕ) :
    raoPolynomialBound k s (2 * u) =
      ∑ i ∈ Finset.range (u + 1), k.choose i * (s - 1) ^ i := by
  simp [raoPolynomialBound, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Explicit formula for `raoPolynomialBound` at odd strength `2 * u + 1`. -/
@[simp, grind =]
theorem raoPolynomialBound_two_mul_add_one (k s u : ℕ) :
    raoPolynomialBound k s (2 * u + 1) =
      ∑ i ∈ Finset.range (u + 1), k.choose i * (s - 1) ^ i +
        (k - 1).choose u * (s - 1) ^ (u + 1) := by
  have hmod : (2 * u + 1) % 2 = 1 := by omega
  have hdiv : (2 * u + 1) / 2 = u := by omega
  simp [raoPolynomialBound, hmod, hdiv]

/-- Explicit formula for `raoPolynomialBound` when `t` is even. -/
theorem raoPolynomialBound_of_even (k s : ℕ) {t : ℕ} (ht : Even t) :
    raoPolynomialBound k s t =
      ∑ i ∈ Finset.range (t / 2 + 1), k.choose i * (s - 1) ^ i := by
  obtain ⟨u, rfl⟩ := ht
  rw [← two_mul, raoPolynomialBound_two_mul, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Explicit formula for `raoPolynomialBound` when `t` is odd. -/
theorem raoPolynomialBound_of_odd (k s : ℕ) {t : ℕ} (ht : Odd t) :
    raoPolynomialBound k s t =
      ∑ i ∈ Finset.range (t / 2 + 1), k.choose i * (s - 1) ^ i +
        (k - 1).choose (t / 2) * (s - 1) ^ (t / 2 + 1) := by
  obtain ⟨u, rfl⟩ := ht
  rw [raoPolynomialBound_two_mul_add_one, show (2 * u + 1) / 2 = u by omega]

/-- At strength `0`, Rao's polynomial bound equals `1`. -/
@[simp, grind =]
theorem raoPolynomialBound_zero (k s : ℕ) : raoPolynomialBound k s 0 = 1 := by
  simpa using raoPolynomialBound_two_mul k s 0

/-- At strength `1` with `1 ≤ s`, Rao's polynomial bound equals `s`. -/
@[simp, grind =]
theorem raoPolynomialBound_one (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    raoPolynomialBound k s 1 = s := by
  have h := raoPolynomialBound_two_mul_add_one k s 0
  simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, pow_zero, mul_one, pow_one, one_mul] at h
  omega

/-- At strength `2`, Rao's polynomial bound equals `1 + k * (s - 1)`. -/
@[simp, grind =]
theorem raoPolynomialBound_two (k s : ℕ) :
    raoPolynomialBound k s 2 = 1 + k * (s - 1) := by
  have h := raoPolynomialBound_two_mul k s 1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one] at h
  exact h

/-- At strength `3`, Rao's polynomial bound equals `1 + k * (s - 1) + (k - 1) * (s - 1) ^ 2`. -/
@[simp, grind =]
theorem raoPolynomialBound_three (k s : ℕ) :
    raoPolynomialBound k s 3 = 1 + k * (s - 1) + (k - 1) * (s - 1) ^ 2 := by
  have h := raoPolynomialBound_two_mul_add_one k s 1
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one] at h
  exact h

/-- For binary arrays (`s = 2`), every even-strength Rao polynomial bound is at most `2^k`. -/
theorem raoPolynomialBound_binary_even_le_pow (k u : ℕ) :
    raoPolynomialBound k 2 (2 * u) ≤ 2 ^ k := by
  rw [raoPolynomialBound_two_mul, ← Nat.sum_range_choose k]
  calc ∑ i ∈ Finset.range (u + 1), k.choose i * (2 - 1) ^ i
      = ∑ i ∈ Finset.range (u + 1), k.choose i := by simp
    _ ≤ ∑ i ∈ Finset.range (k + 1), k.choose i := by
        by_cases h : u ≤ k
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
        · rw [← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ u + 1 by omega))]
          intro i _ hi
          exact Nat.choose_eq_zero_of_lt (by simp [Finset.mem_range] at hi; omega)

/-- Pascal-identity relation
`s * raoPolynomialBound (k - 1) s (2 * u) = raoPolynomialBound k s (2 * u + 1)`. -/
theorem mul_raoPolynomialBound_even_eq_odd {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (u : ℕ) :
    s * raoPolynomialBound (k - 1) s (2 * u) = raoPolynomialBound k s (2 * u + 1) := by
  rw [raoPolynomialBound_two_mul, raoPolynomialBound_two_mul_add_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel]
  induction u with
  | zero => simp; ring
  | succ u ih =>
    rw [Finset.sum_range_succ (n := u + 1), mul_add, ih,
      Finset.sum_range_succ (f := fun i ↦ (m + 1).choose i * q ^ i) (n := u + 1)]
    have hpas : (m + 1).choose (u + 1) = m.choose u + m.choose (u + 1) := by
      rw [Nat.choose_succ_succ, add_comm]
    rw [hpas]; ring

/-- Integer-valued Helmert orthogonal contrast basis on `Fin s`. -/
def helmertContrast (s : ℕ) (a x : Fin s) : ℝ :=
  if a.val = 0 then 1
  else if x.val < a.val then 1
  else if x.val = a.val then -(a.val : ℝ)
  else 0

/-- When `a.val = 0`, `helmertContrast s a x` is identically `1`. -/
@[simp, grind =]
theorem helmertContrast_of_val_eq_zero {s : ℕ} {a : Fin s} (ha : a.val = 0) (x : Fin s) :
    helmertContrast s a x = 1 := by
  simp [helmertContrast, ha]

/-- The `0`-th Helmert contrast `helmertContrast s 0` is identically `1`. -/
@[simp, grind =]
theorem helmertContrast_zero {s : ℕ} [NeZero s] (x : Fin s) :
    helmertContrast s 0 x = 1 :=
  helmertContrast_of_val_eq_zero rfl x

/-- For `a.val ≠ 0` and `x.val < a.val`, `helmertContrast s a x = 1`. -/
theorem helmertContrast_of_lt {s : ℕ} {a x : Fin s} (ha : a.val ≠ 0) (hx : x.val < a.val) :
    helmertContrast s a x = 1 := by
  simp [helmertContrast, ha, hx]

/-- For `a.val ≠ 0`, `helmertContrast s a a = -(a.val : ℝ)`. -/
theorem helmertContrast_self_of_ne_zero {s : ℕ} {a : Fin s} (ha : a.val ≠ 0) :
    helmertContrast s a a = -(a.val : ℝ) := by
  simp [helmertContrast, ha]

/-- For `a.val ≠ 0` and `a.val < x.val`, `helmertContrast s a x = 0`. -/
theorem helmertContrast_of_gt {s : ℕ} {a x : Fin s} (ha : a.val ≠ 0) (hx : a.val < x.val) :
    helmertContrast s a x = 0 := by
  simp [helmertContrast, ha, not_lt.mpr hx.le, hx.ne']

private lemma helmertContrast_self_ne_zero {s : ℕ} (a : Fin s) : helmertContrast s a a ≠ 0 := by
  by_cases ha : a.val = 0
  · simp [helmertContrast_of_val_eq_zero ha]
  · simp [helmertContrast_self_of_ne_zero ha, ha]

/-- Every Helmert contrast vector has strictly positive squared Euclidean norm. -/
theorem sum_helmertContrast_sq_pos {s : ℕ} (a : Fin s) :
    0 < ∑ x : Fin s, helmertContrast s a x ^ 2 :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (helmertContrast_self_ne_zero a))
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))

/-- Every non-constant Helmert contrast sums to zero over `Fin s`. -/
theorem sum_helmertContrast_eq_zero {s : ℕ} {a : Fin s} (ha : a.val ≠ 0) :
    ∑ x : Fin s, helmertContrast s a x = 0 := by
  have hlt : Finset.univ.filter (fun x : Fin s ↦ x.val < a.val) ⊆ Finset.univ.erase a := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    exact ⟨fun hxa ↦ (lt_irrefl a.val) (hxa ▸ hx.2), Finset.mem_univ x⟩
  have hsplit : ∑ x : Fin s, helmertContrast s a x =
      ∑ _x ∈ Finset.univ.filter (fun x : Fin s ↦ x.val < a.val), (1 : ℝ) +
        (-(a.val : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [helmertContrast_self_of_ne_zero ha, add_comm]
    congr 1
    rw [← Finset.sum_subset hlt]
    · exact Finset.sum_congr rfl fun x hx ↦
        helmertContrast_of_lt ha (Finset.mem_filter.mp hx).2
    · intro x hx hnot
      rw [Finset.mem_erase] at hx
      have hgt : a.val < x.val := by
        have hnotlt : ¬ x.val < a.val := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        have hne : x.val ≠ a.val := fun h ↦ hx.1 (Fin.ext h)
        omega
      exact helmertContrast_of_gt ha hgt
  have hcard : (Finset.univ.filter (fun x : Fin s ↦ x.val < a.val)).card = a.val := by
    simpa using Finset.card_bij (t := Finset.range a.val) (fun x _ ↦ x.val)
      (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, lt_trans (Finset.mem_range.mp hn) a.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  ring

/-- Distinct Helmert contrasts are pairwise orthogonal over `Fin s`. -/
theorem sum_helmertContrast_mul_eq_zero {s : ℕ} {a b : Fin s} (hab : a ≠ b) :
    ∑ x : Fin s, helmertContrast s a x * helmertContrast s b x = 0 := by
  have hlt_case : ∀ {u v : Fin s}, u.val < v.val →
      ∑ x : Fin s, helmertContrast s u x * helmertContrast s v x = 0 := fun {u v} huv ↦ by
    have hv0 : v.val ≠ 0 := by omega
    by_cases hu0 : u.val = 0
    · simp_rw [helmertContrast_of_val_eq_zero hu0, one_mul]
      exact sum_helmertContrast_eq_zero hv0
    · have hpt : ∀ x : Fin s,
          helmertContrast s u x * helmertContrast s v x = helmertContrast s u x := fun x ↦ by
        by_cases hxu : x.val ≤ u.val
        · rw [helmertContrast_of_lt hv0 (lt_of_le_of_lt hxu huv), mul_one]
        · rw [helmertContrast_of_gt hu0 (by omega), zero_mul]
      simp_rw [hpt]
      exact sum_helmertContrast_eq_zero hu0
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact hlt_case h
  · simp_rw [mul_comm (helmertContrast s a _) (helmertContrast s b _)]
    exact hlt_case h

/-- Product Helmert contrast vector evaluated on the rows of an array `A : R → C → α`. -/
def productContrastVec {R C α : Type*} [Fintype C] {s : ℕ}
    (eα : α ≃ Fin s) (A : R → C → α) (g : C → Fin s) (r : R) : ℝ :=
  ∏ c : C, helmertContrast s (g c) (eα (A r c))

/-- Pointwise product evaluation formula for `productContrastVec`. -/
@[grind =]
theorem productContrastVec_apply {R C α : Type*} [Fintype C] {s : ℕ}
    (eα : α ≃ Fin s) (A : R → C → α) (g : C → Fin s) (r : R) :
    productContrastVec eα A g r = ∏ c : C, helmertContrast s (g c) (eα (A r c)) := by
  rfl

/-- Evaluating `productContrastVec` at a multi-index with all zero coordinates yields `1`. -/
theorem productContrastVec_of_forall_val_eq_zero {R C α : Type*} [Fintype C] {s : ℕ}
    (eα : α ≃ Fin s) (A : R → C → α) {g : C → Fin s} (hg : ∀ c, (g c).val = 0) (r : R) :
    productContrastVec eα A g r = 1 := by
  simp [productContrastVec_apply, hg]

/-- The zero-index product contrast vector is identically `1`. -/
@[simp]
theorem productContrastVec_zero {R C α : Type*} [Fintype C] {s : ℕ} [NeZero s]
    (eα : α ≃ Fin s) (A : R → C → α) (r : R) :
    productContrastVec eα A 0 r = 1 :=
  productContrastVec_of_forall_val_eq_zero eα A (fun _ ↦ rfl) r

private lemma card_contrastIndex_eq_raoEven {C : Type*} [Fintype C] [DecidableEq C]
    {s : ℕ} (hs : 0 < s) (u : ℕ) :
    Fintype.card {g : C → Fin s // (Finset.univ.filter fun c : C ↦ (g c).val ≠ 0).card ≤ u} =
      raoPolynomialBound (Fintype.card C) s (2 * u) := by
  let zeroFin : Fin s := ⟨0, hs⟩
  let nz := {a : Fin s // a.val ≠ 0}
  have hnz : Fintype.card nz = s - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun a : Fin s ↦ a.val ≠ 0) = Finset.univ.erase zeroFin := by
      ext a; simp [Fin.ext_iff, zeroFin]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let supp : (C → Fin s) → Finset C := fun g ↦ Finset.univ.filter fun c : C ↦ (g c).val ≠ 0
  have hfiber : ∀ S : Finset C,
      (Finset.univ.filter fun g : C → Fin s ↦ supp g = S).card = (s - 1) ^ S.card := fun S ↦ by
    rw [← Fintype.card_subtype]
    let eS : {g : C → Fin s // supp g = S} ≃ (S → nz) :=
      { toFun := fun ⟨g, hg⟩ c ↦ ⟨g c.1, by
          have hc : c.1 ∈ supp g := by rw [hg]; exact c.2
          exact (Finset.mem_filter.mp hc).2⟩
        invFun := fun f ↦ ⟨fun c ↦ if hc : c ∈ S then (f ⟨c, hc⟩).1 else zeroFin, by
          ext c; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hc : c ∈ S
          · simp [hc, (f ⟨c, hc⟩).2]
          · simp [hc, zeroFin]⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          ext c; by_cases hc : c ∈ S
          · simp [hc]
          · have h0 : (g c).val = 0 := by
              by_contra hne; exact hc (hg ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
            simp [hc, zeroFin, h0]
        right_inv := fun f ↦ by ext ⟨c, hc⟩; simp [hc] }
    rw [Fintype.card_congr eS, Fintype.card_fun, hnz, Fintype.card_coe]
  rw [Fintype.card_subtype, raoPolynomialBound_two_mul,
    Finset.card_eq_sum_card_fiberwise (f := supp)
      (t := Finset.univ.filter fun S : Finset C ↦ S.card ≤ u)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)]
  have hcongr : ∀ S ∈ Finset.univ.filter (fun S : Finset C ↦ S.card ≤ u),
      ((Finset.univ.filter fun g : C → Fin s ↦ (supp g).card ≤ u).filter
        fun g ↦ supp g = S).card = (s - 1) ^ S.card := fun S hS ↦ by
    rw [← hfiber S]; congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ (Finset.mem_filter.mp hS).2, h⟩⟩
  rw [Finset.sum_congr rfl hcongr]
  have hbiUnion : Finset.univ.filter (fun S : Finset C ↦ S.card ≤ u) =
      (Finset.range (u + 1)).biUnion
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset C)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hbiUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro S hSi hSj
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

private lemma sum_productContrastVec_mul_eq {R C α : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    [Fintype α] {u : ℕ} {A : R → C → α} (hA : OrthogonalArray.IsStrengthOA (2 * u) A)
    (eα : α ≃ Fin (Fintype.card α)) {g₁ g₂ : C → Fin (Fintype.card α)}
    (hg₁ : (Finset.univ.filter fun c : C ↦ (g₁ c).val ≠ 0).card ≤ u)
    (hg₂ : (Finset.univ.filter fun c : C ↦ (g₂ c).val ≠ 0).card ≤ u) :
    let S : Finset C :=
      (Finset.univ.filter fun c : C ↦ (g₁ c).val ≠ 0) ∪
        (Finset.univ.filter fun c : C ↦ (g₂ c).val ≠ 0)
    ∑ r : R, productContrastVec eα A g₁ r * productContrastVec eα A g₂ r =
      ((Fintype.card R / Fintype.card α ^ S.card : ℕ) : ℝ) *
        ∏ c ∈ S, ∑ x : Fin (Fintype.card α),
          helmertContrast (Fintype.card α) (g₁ c) x *
            helmertContrast (Fintype.card α) (g₂ c) x := by
  classical
  intro S
  have hA_S : OrthogonalArray.IsStrengthOA S.card A :=
    hA.mono (le_trans (Finset.card_union_le _ _) (by omega))
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let emb : Fin S.card ↪ C := ⟨fun j ↦ (eS j).1, fun _ _ hj ↦ eS.injective (Subtype.ext hj)⟩
  let term : C → α → ℝ := fun c a ↦
    helmertContrast (Fintype.card α) (g₁ c) (eα a) *
      helmertContrast (Fintype.card α) (g₂ c) (eα a)
  -- Step 1: Restrict the product over `C` to the combined support `S`.
  have hprod_eq : ∀ r : R,
      productContrastVec eα A g₁ r * productContrastVec eα A g₂ r =
        ∏ j : Fin S.card, term (emb j) (A r (emb j)) := fun r ↦ by
    rw [productContrastVec_apply, productContrastVec_apply, ← Finset.prod_mul_distrib]
    have hsub : ∏ c : C, term c (A r c) = ∏ c ∈ S, term c (A r c) := by
      refine (Finset.prod_subset (Finset.subset_univ S) fun c _ hc ↦ ?_).symm
      have h1 : (g₁ c).val = 0 := by
        by_contra hne
        exact hc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩))
      have h2 : (g₂ c).val = 0 := by
        by_contra hne
        exact hc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩))
      simp [term, helmertContrast_of_val_eq_zero h1, helmertContrast_of_val_eq_zero h2]
    rw [hsub, ← Finset.prod_coe_sort S (fun c ↦ term c (A r c))]
    exact (Equiv.prod_comp eS (fun c : S ↦ term c.1 (A r c.1))).symm
  simp_rw [hprod_eq]
  -- Step 2: Group runs by their `S`-projection using uniform OA fiber multiplicities.
  have hgroup : ∑ r : R, ∏ j : Fin S.card, term (emb j) (A r (emb j)) =
      ∑ w : Fin S.card → α,
        ((OrthogonalArray.subtupleFiberCount A emb w : ℕ) : ℝ) *
          ∏ j : Fin S.card, term (emb j) (w j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun r j ↦ A r (emb j))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcongr : ∑ r ∈ Finset.univ.filter (fun r : R ↦ (fun j ↦ A r (emb j)) = w),
        ∏ j : Fin S.card, term (emb j) (A r (emb j)) =
        ∑ _r ∈ Finset.univ.filter (fun r : R ↦ (fun j ↦ A r (emb j)) = w),
        ∏ j : Fin S.card, term (emb j) (w j) :=
      Finset.sum_congr rfl fun r hr ↦
        Finset.prod_congr rfl fun j _ ↦ by rw [congrFun (Finset.mem_filter.mp hr).2 j]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [OrthogonalArray.subtupleFiberCount_eq_card_filter]; congr 2; ext r; simp [funext_iff]
  rw [hgroup]
  -- Step 3: Factor the sum of products into the product of coordinate inner products.
  have hfib : ∀ w : Fin S.card → α,
      OrthogonalArray.subtupleFiberCount A emb w = Fintype.card R / Fintype.card α ^ S.card :=
    fun w ↦ hA_S.subtupleFiberCount_eq_div emb w
  simp_rw [hfib]; rw [← Finset.mul_sum]; congr 1
  rw [← Fintype.prod_sum (fun j a ↦ term (emb j) a)]
  have hinner : ∀ j : Fin S.card, ∑ a : α, term (emb j) a = ∑ x : Fin (Fintype.card α),
      helmertContrast (Fintype.card α) (g₁ (emb j)) x *
        helmertContrast (Fintype.card α) (g₂ (emb j)) x := fun j ↦
    Equiv.sum_comp eα (fun x ↦ helmertContrast (Fintype.card α) (g₁ (emb j)) x *
      helmertContrast (Fintype.card α) (g₂ (emb j)) x)
  simp_rw [hinner]; rw [← Finset.prod_coe_sort S]
  exact Equiv.prod_comp eS (fun c : S ↦ ∑ x : Fin (Fintype.card α),
    helmertContrast (Fintype.card α) (g₁ c.1) x * helmertContrast (Fintype.card α) (g₂ c.1) x)

/-- Product Helmert contrast vectors of support size at most `u` are linearly independent over `ℝ`
whenever `A` has orthogonal-array strength `2 * u`. -/
theorem linearIndependent_productContrastVec {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    {u : ℕ} {A : R → C → α} (hA : OrthogonalArray.IsStrengthOA (2 * u) A)
    (eα : α ≃ Fin (Fintype.card α)) :
    LinearIndependent ℝ
      (fun g : {g : C → Fin (Fintype.card α) //
          (Finset.univ.filter fun c : C ↦ (g c).val ≠ 0).card ≤ u} ↦
        productContrastVec eα A g.1) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro coeff hcomb g₀
  have hdot : ∑ r : R, (∑ g, coeff g • productContrastVec eα A g.1) r *
      productContrastVec eα A g₀.1 r = 0 := by rw [hcomb]; simp
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hdot
  rw [Finset.sum_comm] at hdot
  have hsingle : ∑ g, coeff g *
      (∑ r : R, productContrastVec eα A g.1 r * productContrastVec eα A g₀.1 r) = 0 := by
    simpa [mul_assoc, Finset.mul_sum] using hdot
  have horth : ∀ g : {g : C → Fin (Fintype.card α) //
      (Finset.univ.filter fun c : C ↦ (g c).val ≠ 0).card ≤ u}, g ≠ g₀ →
      ∑ r : R, productContrastVec eα A g.1 r * productContrastVec eα A g₀.1 r = 0 := by
    intro g hne
    rw [sum_productContrastVec_mul_eq hA eα g.2 g₀.2]
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (fun h ↦ hne (Subtype.ext h))
    have hc₀_mem : c₀ ∈ (Finset.univ.filter fun c : C ↦ (g.1 c).val ≠ 0) ∪
        (Finset.univ.filter fun c : C ↦ (g₀.1 c).val ≠ 0) := by
      by_cases h1 : (g.1 c₀).val = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ c₀, fun h2 ↦ hc₀ (Fin.ext (h1.trans h2.symm))⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, h1⟩)
    rw [Finset.prod_eq_zero (f := fun c ↦ ∑ x : Fin (Fintype.card α),
      helmertContrast (Fintype.card α) (g.1 c) x * helmertContrast (Fintype.card α) (g₀.1 c) x)
      hc₀_mem (sum_helmertContrast_mul_eq_zero hc₀), mul_zero]
  rw [Finset.sum_eq_single g₀ (fun g _ hne ↦ by rw [horth g hne, mul_zero])
    (fun h ↦ (h (Finset.mem_univ g₀)).elim)] at hsingle
  have hnorm_pos :
      0 < ∑ r : R, productContrastVec eα A g₀.1 r * productContrastVec eα A g₀.1 r := by
    rw [sum_productContrastVec_mul_eq hA eα g₀.2 g₀.2]
    have hScard : ((Finset.univ.filter fun c : C ↦ (g₀.1 c).val ≠ 0) ∪
        (Finset.univ.filter fun c : C ↦ (g₀.1 c).val ≠ 0)).card ≤ 2 * u := by
      rw [Finset.union_idempotent]; exact le_trans g₀.2 (by omega)
    have hidx : 0 < (hA.mono hScard).index := (hA.mono hScard).index_pos
    refine mul_pos (Nat.cast_pos.mpr hidx)
      (Finset.prod_pos fun c _ ↦ by simpa [sq] using sum_helmertContrast_sq_pos (g₀.1 c))
  exact (mul_eq_zero.mp hsingle).resolve_right hnorm_pos.ne'

/-- Rao's polynomial run-size lower bound for even strength `t = 2 * u`. -/
theorem rao_even_lowerBound {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    {u : ℕ} {A : R → C → α} (hA : OrthogonalArray.IsStrengthOA (2 * u) A) :
    raoPolynomialBound (Fintype.card C) (Fintype.card α) (2 * u) ≤ Fintype.card R := by
  classical
  have hs : 0 < Fintype.card α := hA.card_sym_pos
  have hle :=
    (linearIndependent_productContrastVec hA (Fintype.equivFin α)).fintype_card_le_finrank
  rw [Module.finrank_pi, card_contrastIndex_eq_raoEven hs u] at hle; exact hle

/-- Rao's polynomial run-size lower bound for odd strength `t = 2 * u + 1`. -/
theorem rao_odd_lowerBound {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    {u : ℕ} {A : R → C → α} (hA : OrthogonalArray.IsStrengthOA (2 * u + 1) A) :
    raoPolynomialBound (Fintype.card C) (Fintype.card α) (2 * u + 1) ≤ Fintype.card R := by
  classical
  have hk : 1 ≤ Fintype.card C := le_trans (Nat.succ_pos (2 * u)) hA.le_card_cols
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp hk
  obtain ⟨s₀⟩ := hA.nonempty_sym
  have heven := rao_even_lowerBound (hA.derived c₀ s₀)
  have hC : Fintype.card {c : C // c ≠ c₀} = Fintype.card C - 1 := by
    rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun c : C ↦ c ≠ c₀) = Finset.univ.erase c₀ := by
      ext c; simp [eq_comm]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
  have hR : Fintype.card {i : R // A i c₀ = s₀} * Fintype.card α = Fintype.card R := by
    rw [Fintype.card_subtype]
    exact (hA.mono (Nat.succ_pos (2 * u))).card_filter_col_mul_eq c₀ s₀
  rw [hC] at heven
  rw [← mul_raoPolynomialBound_even_eq_odd hk hA.card_sym_pos u, ← hR,
    mul_comm (Fintype.card α)]
  exact Nat.mul_le_mul_right (Fintype.card α) heven

/-- **Rao's General Polynomial Orthogonal Array Run-Size Lower Bound**: for every orthogonal array
`A : R → C → α` of arbitrary strength `t : ℕ`, `raoPolynomialBound |C| |α| t ≤ |R|`. -/
theorem rao_orthogonalArray_runSize_lowerBound
    {R C α : Type*} [Fintype R] [Fintype C] [Fintype α]
    {t : ℕ} {A : R → C → α} (hA : OrthogonalArray.IsStrengthOA t A) :
    raoPolynomialBound (Fintype.card C) (Fintype.card α) t ≤ Fintype.card R := by
  rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
  · exact rao_even_lowerBound hA
  · exact rao_odd_lowerBound hA

/-- Parameter-existence form of Rao's polynomial run-size lower bound. -/
theorem existsOA_raoPolynomialBound_le {N k s t : ℕ}
    (h : OrthogonalArray.ExistsOA N k s t) : raoPolynomialBound k s t ≤ N := by
  obtain ⟨A, hA⟩ := h
  simpa using rao_orthogonalArray_runSize_lowerBound hA

/-- Rao's general polynomial run-size lower bound for `HasOrthogonalArrayParams N k s t A`. -/
theorem HasOrthogonalArrayParams.raoPolynomialBound_le {R C α : Type*}
    [Fintype R] [Fintype C] [Fintype α] {N k s t : ℕ} {A : R → C → α}
    (h : HasOrthogonalArrayParams N k s t A) : raoPolynomialBound k s t ≤ N := by
  rw [← h.card_rows_eq, ← h.card_cols_eq, ← h.card_sym_eq]
  exact rao_orthogonalArray_runSize_lowerBound h.isStrengthOA

/-- For every finite field `F` of order `q`, `OA(q^2, q + 1, q, 2)` exists and attains Rao's
even-strength polynomial bound `raoPolynomialBound (q + 1) q 2 = q ^ 2`. -/
theorem exists_rao_even_saturated (F : Type*) [Field F] [Fintype F] :
    OrthogonalArray.ExistsOA (Fintype.card F ^ 2) (Fintype.card F + 1) (Fintype.card F) 2 ∧
      raoPolynomialBound (Fintype.card F + 1) (Fintype.card F) 2 = Fintype.card F ^ 2 := by
  have hq := OrthogonalArray.rao_bound_two_eq_of_field F
  exact ⟨hq.1, by rw [raoPolynomialBound_two, add_comm]; exact hq.2⟩

/-- At odd strength `3`, the `8 × 4` binary even-parity orthogonal array attains Rao's
polynomial bound `raoPolynomialBound 4 2 3 = 8`. -/
theorem exists_rao_odd_saturated :
    ∃ A : Fin 8 → Fin 4 → Fin 2,
      OrthogonalArray.IsStrengthOA 3 A ∧
      raoPolynomialBound (Fintype.card (Fin 4)) (Fintype.card (Fin 2)) 3 =
        Fintype.card (Fin 8) :=
  ⟨OrthogonalArray.evenParityOAFinEight,
    OrthogonalArray.isStrengthOA_evenParityOAFinEight, by decide⟩

end RaoPolynomialBound

/-! ### Section 3: Bose-Bush Linear Fractional Factorial Arrays, Resolution, and Alias Subgroups -/

section BoseBushResolution

/-- The linear fractional factorial array generated by `G : Matrix I C F` (`x ↦ x G`). -/
def linearDesignEval {I C F : Type*} [Fintype I] [Semiring F] (G : Matrix I C F) :
    (I → F) → C → F :=
  fun x c ↦ Matrix.vecMul x G c

/-- Pointwise evaluation rule for `linearDesignEval`. -/
@[grind =]
theorem linearDesignEval_apply {I C F : Type*} [Fintype I] [Semiring F]
    (G : Matrix I C F) (x : I → F) (c : C) :
    linearDesignEval G x c = Matrix.vecMul x G c := by
  rfl

/-- Evaluating `linearDesignEval G` at the zero run `0 : I → F` gives `0` in every factor. -/
@[simp]
theorem linearDesignEval_zero {I C F : Type*} [Fintype I] [Semiring F]
    (G : Matrix I C F) (c : C) : linearDesignEval G 0 c = 0 := by
  simp [linearDesignEval_apply]

/-- Additivity of `linearDesignEval G` in the run coordinate. -/
theorem linearDesignEval_add {I C F : Type*} [Fintype I] [Semiring F]
    (G : Matrix I C F) (x y : I → F) (c : C) :
    linearDesignEval G (x + y) c = linearDesignEval G x c + linearDesignEval G y c := by
  simp [linearDesignEval_apply, Matrix.add_vecMul]

/-- Scalar equivariance of `linearDesignEval G` in the run coordinate over a commutative
semiring. -/
theorem linearDesignEval_smul {I C F : Type*} [Fintype I] [CommSemiring F]
    (G : Matrix I C F) (a : F) (x : I → F) (c : C) :
    linearDesignEval G (a • x) c = a * linearDesignEval G x c := by
  simp [linearDesignEval_apply, Matrix.smul_vecMul]

/-- The confounding alias subgroup (dual code) of `G : Matrix I C F`, i.e. `ker G.mulVecLin`. -/
def aliasSubgroup {I C F : Type*} [Fintype C] [CommSemiring F]
    (G : Matrix I C F) : Submodule F (C → F) :=
  LinearMap.ker G.mulVecLin

/-- Membership characterization for `aliasSubgroup G`: `w ∈ aliasSubgroup G ↔ G *ᵥ w = 0`. -/
@[simp, grind =]
theorem mem_aliasSubgroup_iff {I C F : Type*} [Fintype C]
    [CommSemiring F] {G : Matrix I C F} {w : C → F} : w ∈ aliasSubgroup G ↔ G *ᵥ w = 0 := by
  rw [aliasSubgroup, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Two linear factor contrasts `u, v : C → F` are aliased under `G` if `u - v ∈ aliasSubgroup`. -/
def AreAliased {I C F : Type*} [Fintype C] [CommRing F]
    (G : Matrix I C F) (u v : C → F) : Prop :=
  u - v ∈ aliasSubgroup G

/-- Characterization of `AreAliased G u v` as `u - v ∈ aliasSubgroup G`. -/
theorem areAliased_iff {I C F : Type*} [Fintype C] [CommRing F]
    {G : Matrix I C F} {u v : C → F} : AreAliased G u v ↔ u - v ∈ aliasSubgroup G :=
  Iff.rfl

/-- Every factor contrast is aliased to itself under `G`. -/
@[simp]
theorem areAliased_refl {I C F : Type*} [Fintype C] [CommRing F]
    (G : Matrix I C F) (u : C → F) : AreAliased G u u := by
  simp [areAliased_iff]

/-- Aliasing under `G` is symmetric. -/
theorem areAliased_symm {I C F : Type*} [Fintype C] [CommRing F]
    {G : Matrix I C F} {u v : C → F} (h : AreAliased G u v) : AreAliased G v u := by
  rw [areAliased_iff] at h ⊢
  simpa [neg_sub] using (aliasSubgroup G).neg_mem h

/-- Aliasing under `G` is transitive. -/
theorem areAliased_trans {I C F : Type*} [Fintype C] [CommRing F]
    {G : Matrix I C F} {u v w : C → F} (huv : AreAliased G u v) (hvw : AreAliased G v w) :
    AreAliased G u w := by
  rw [areAliased_iff] at huv hvw ⊢
  simpa [sub_add_sub_cancel] using (aliasSubgroup G).add_mem huv hvw

/-- Two contrasts induce identical linear evaluations on all runs of `linearDesignEval G` iff
they are aliased (`u - v ∈ aliasSubgroup G`). -/
theorem areAliased_iff_forall_eval_eq {I C F : Type*} [Fintype I] [Fintype C] [CommRing F]
    (G : Matrix I C F) (u v : C → F) :
    AreAliased G u v ↔
      ∀ x : I → F, dotProduct (linearDesignEval G x) u = dotProduct (linearDesignEval G x) v := by
  classical
  have hdot : ∀ (x : I → F) (w : C → F),
      dotProduct (linearDesignEval G x) w = dotProduct x (G *ᵥ w) := fun x w ↦ by
    have hlin : linearDesignEval G x = Matrix.vecMul x G := funext (linearDesignEval_apply G x)
    rw [hlin]
    exact (Matrix.dotProduct_mulVec x G w).symm
  rw [areAliased_iff, mem_aliasSubgroup_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have h0 : dotProduct (linearDesignEval G x) (u - v) = 0 := by rw [hdot, h, dotProduct_zero]
    rw [dotProduct_sub, sub_eq_zero] at h0; exact h0
  · ext i
    have h0 : dotProduct (Pi.single i (1 : F)) (G *ᵥ (u - v)) = 0 := by
      rw [← hdot, dotProduct_sub, h (Pi.single i (1 : F)), sub_self]
    simpa [dotProduct, Pi.single_apply] using h0

/-- A linear design `G` has resolution at least `R` if every nonzero word in `aliasSubgroup G`
has Hamming norm (`hammingNorm`) at least `R`. -/
def HasResolutionAtLeast {I C F : Type*} [Fintype C] [CommSemiring F]
    (R : ℕ) (G : Matrix I C F) : Prop :=
  let _ := Classical.decEq F
  ∀ w ∈ aliasSubgroup G, w ≠ 0 → R ≤ hammingNorm w

/-- Characterization of `HasResolutionAtLeast R G` using an explicit `[DecidableEq F]`. -/
theorem hasResolutionAtLeast_iff {I C F : Type*} [Fintype C]
    [CommSemiring F] [DecidableEq F] {R : ℕ} {G : Matrix I C F} :
    HasResolutionAtLeast R G ↔ ∀ w ∈ aliasSubgroup G, w ≠ 0 → R ≤ hammingNorm w := by
  simp only [HasResolutionAtLeast]; congr!

/-- Every linear design has resolution at least `0`. -/
@[simp]
theorem hasResolutionAtLeast_zero {I C F : Type*} [Fintype C] [CommSemiring F]
    (G : Matrix I C F) : HasResolutionAtLeast 0 G :=
  fun _ _ _ ↦ Nat.zero_le _

/-- Every nonzero alias word of a design with resolution at least `R` has Hamming norm `≥ R`. -/
theorem HasResolutionAtLeast.le_hammingNorm {I C F : Type*} [Fintype C]
    [CommSemiring F] [DecidableEq F] {R : ℕ} {G : Matrix I C F}
    (h : HasResolutionAtLeast R G) {w : C → F} (hw : w ∈ aliasSubgroup G) (hne : w ≠ 0) :
    R ≤ hammingNorm w :=
  hasResolutionAtLeast_iff.mp h w hw hne

/-- In a design with resolution at least `R`, every alias word of Hamming norm `< R` is `0`. -/
theorem HasResolutionAtLeast.eq_zero_of_hammingNorm_lt {I C F : Type*} [Fintype C]
    [CommSemiring F] [DecidableEq F] {R : ℕ} {G : Matrix I C F}
    (h : HasResolutionAtLeast R G) {w : C → F} (hw : w ∈ aliasSubgroup G)
    (hlt : hammingNorm w < R) : w = 0 := by
  by_contra hne
  exact absurd (h.le_hammingNorm hw hne) (not_le.mpr hlt)

/-- Downward monotonicity of resolution: `HasResolutionAtLeast R G` and `R' ≤ R` yield
`HasResolutionAtLeast R' G`. -/
theorem HasResolutionAtLeast.mono {I C F : Type*} [Fintype C] [CommSemiring F]
    {R R' : ℕ} {G : Matrix I C F} (h : HasResolutionAtLeast R G) (hR : R' ≤ R) :
    HasResolutionAtLeast R' G :=
  fun w hw hne ↦ le_trans hR (h w hw hne)

private lemma sum_filter_ne_zero_mulVec {I C F : Type*} [Fintype C] [CommSemiring F]
    [DecidableEq F] {G : Matrix I C F} {w : C → F} (hw : G *ᵥ w = 0) (i : I) :
    ∑ c ∈ Finset.univ.filter (fun c : C ↦ w c ≠ 0), G i c * w c = 0 := by
  have hsub : ∑ c ∈ Finset.univ.filter (fun c : C ↦ w c ≠ 0), G i c * w c =
      ∑ c : C, G i c * w c := by
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    have hwc : w c = 0 := by
      by_contra h0
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩)
    rw [hwc, mul_zero]
  rw [hsub]
  exact congrFun hw i

private lemma surjective_submatrix_vecMul_iff_injective_mulVec
    {I C F : Type*} [Field F] [Fintype I] {t : ℕ} (G : Matrix I C F) (e : Fin t ↪ C) :
    Function.Surjective (fun x : I → F ↦ fun j : Fin t ↦ Matrix.vecMul x G (e j)) ↔
      Function.Injective (G.submatrix id e).mulVecLin := by
  classical
  let M : Matrix I (Fin t) F := G.submatrix id e
  have hL : (fun x : I → F ↦ fun j : Fin t ↦ Matrix.vecMul x G (e j)) = Mᵀ.mulVecLin := by
    ext x j; simp [M, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [hL]
  refine ⟨fun hsurj ↦ ?_, fun hinj ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hf; ext j
    obtain ⟨x, hx⟩ := hsurj (Pi.single j (1 : F))
    have h0 : dotProduct (Mᵀ *ᵥ x) f = 0 := by
      have hcomm : dotProduct (Mᵀ *ᵥ x) f = dotProduct x (M *ᵥ f) := by
        rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
      rw [hcomm, hf, dotProduct_zero]
    rw [Matrix.mulVecLin_apply] at hx; simpa [hx, dotProduct, Pi.single_apply] using h0
  · rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    have hrank_M : M.rank = t := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have hrank_Mt : Mᵀ.rank = t := by rw [Matrix.rank_transpose, hrank_M]
    simpa [Matrix.rank, Module.finrank_pi] using hrank_Mt

private lemma isStrengthOA_linearDesignEval_iff_forall_surjective
    {I C F : Type*} [Field F] [Fintype F] [Fintype I] [Fintype (I → F)] [Fintype C]
    {t : ℕ} (G : Matrix I C F) :
    OrthogonalArray.IsStrengthOA t (linearDesignEval G) ↔
      t ≤ Fintype.card C ∧
        ∀ e : Fin t ↪ C,
          Function.Surjective (fun x : I → F ↦ fun j : Fin t ↦ Matrix.vecMul x G (e j)) := by
  refine ⟨fun h ↦ ⟨h.le_card_cols, fun e ↦ h.surjective_subtuple e⟩, fun ⟨ht, hsurj⟩ ↦ ?_⟩
  refine ⟨Fintype.card_pos, Fintype.card_pos, ht, fun e w ↦ ?_⟩
  let L : (I → F) →ₗ[F] (Fin t → F) := (G.submatrix id e)ᵀ.mulVecLin
  have hL_apply : ∀ x j, L x j = linearDesignEval G x (e j) := fun x j ↦ by
    simp [L, linearDesignEval_apply, Matrix.vecMul, dotProduct]
  have hconst : ∀ w' : Fin t → F,
      OrthogonalArray.subtupleFiberCount (linearDesignEval G) e w' =
        Nat.card (LinearMap.ker L) := fun w' ↦ by
    obtain ⟨x₀, hx₀⟩ := hsurj e w'
    have hx₀L : L x₀ = w' := funext fun j ↦ by rw [hL_apply, ← hx₀]; rfl
    rw [OrthogonalArray.subtupleFiberCount_def]
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by
          rw [LinearMap.mem_ker, map_sub, hx₀L, sub_eq_zero]
          exact funext fun j ↦ by rw [hL_apply, hx j]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y + x₀, fun j ↦ by
          rw [← hL_apply, map_add, LinearMap.mem_ker.mp hy, zero_add, hx₀L]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (add_sub_cancel_right y x₀) }
  have hsum := OrthogonalArray.sum_subtupleFiberCount (linearDesignEval G) e
  simp_rw [hconst] at hsum; rw [hconst w]
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hsum

/-- **Resolution–Strength Duality**: over any finite field `F`, `linearDesignEval G` has
orthogonal-array strength `t` iff `t ≤ |C|` and `G` has resolution at least `t + 1`. -/
theorem isStrengthOA_linearDesignEval_iff_resolution
    {I C F : Type*} [Field F] [Fintype F] [Fintype I] [Fintype (I → F)] [Fintype C]
    {t : ℕ} (G : Matrix I C F) :
    OrthogonalArray.IsStrengthOA t (linearDesignEval G) ↔
      t ≤ Fintype.card C ∧ HasResolutionAtLeast (t + 1) G := by
  classical
  -- Step 1: Reduce OA strength to surjectivity on `t`-column projections and injective submatrices.
  rw [isStrengthOA_linearDesignEval_iff_forall_surjective, hasResolutionAtLeast_iff]
  simp_rw [surjective_submatrix_vecMul_iff_injective_mulVec]
  refine and_congr_right fun ht ↦ ⟨fun hinj w hw hne ↦ ?_, fun hres e ↦ ?_⟩
  · -- Step 2: Any nonzero alias word of weight `≤ t` extends to a `t`-submatrix kernel vector.
    rw [mem_aliasSubgroup_iff] at hw
    by_contra hlt
    have hle : hammingNorm w ≤ t := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    let S : Finset C := Finset.univ.filter fun c : C ↦ w c ≠ 0
    have hScard : S.card ≤ t := hle
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hScard ht
    let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    let e : Fin t ↪ C := ⟨fun j ↦ (eT j).1, fun _ _ h ↦ eT.injective (Subtype.ext h)⟩
    let f : Fin t → F := fun j ↦ w (e j)
    have hf0 : (G.submatrix id e).mulVecLin f = 0 := by
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Pi.zero_apply, f]
      have h1 : ∑ j : Fin t, G i (e j) * w (e j) = ∑ c ∈ T, G i c * w c := by
        rw [← Finset.sum_coe_sort T (fun c ↦ G i c * w c)]
        exact Equiv.sum_comp eT (fun c : T ↦ G i c.1 * w c.1)
      rw [h1, Finset.sum_subset (Finset.subset_univ T) fun c _ hcT ↦ by
        have hwc : w c = 0 := by
          by_contra h0; exact hcT (hST (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h0⟩))
        simp [hwc]]
      exact congrFun hw i
    have hf_eq : f = 0 := (injective_iff_map_eq_zero _).mp (hinj e) f hf0
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hne
    have hc₀_mem : c₀ ∈ T := hST (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩)
    have hj : w (e (eT.symm ⟨c₀, hc₀_mem⟩)) = 0 := congrFun hf_eq (eT.symm ⟨c₀, hc₀_mem⟩)
    change w (eT (eT.symm ⟨c₀, hc₀_mem⟩)).1 = 0 at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hc₀ hj
  · -- Step 3: Conversely, any kernel vector of a `t`-submatrix pads by zero to an alias word.
    rw [injective_iff_map_eq_zero]; intro f hf
    let w : C → F := fun c ↦ if h : ∃ j : Fin t, e j = c then f h.choose else 0
    have hw_apply : ∀ j : Fin t, w (e j) = f j := fun j ↦ by
      dsimp only [w]; split_ifs with h
      · exact congrArg f (e.injective h.choose_spec)
      · exact (h ⟨j, rfl⟩).elim
    have hw_zero : ∀ c : C, c ∉ Finset.univ.map e → w c = 0 := fun c hc ↦ by
      dsimp only [w]; split_ifs with h
      · exact (hc (Finset.mem_map.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)).elim
      · rfl
    have hw_ker : w ∈ aliasSubgroup G := by
      rw [mem_aliasSubgroup_iff]; ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
        fun c _ hc ↦ by rw [hw_zero c hc, mul_zero], Finset.sum_map]
      have hfe : ∑ j : Fin t, G i (e j) * w (e j) = ((G.submatrix id e).mulVecLin f) i := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_apply j]
      rw [hfe, hf, Pi.zero_apply]
    have hw_wt : hammingNorm w ≤ t := by
      calc (Finset.univ.filter fun c : C ↦ w c ≠ 0).card
          ≤ (Finset.univ.map e).card := Finset.card_le_card fun c hc ↦ by
            by_contra hnot; exact (Finset.mem_filter.mp hc).2 (hw_zero c hnot)
        _ = t := by simp
    have hw0 : w = 0 := by by_contra hne; have := hres w hw_ker hne; omega
    ext j; simp [← hw_apply j, hw0]

/-- Systematic fractional factorial generator `[I_m | K]` of a `q^{m}` design in `m + r` factors. -/
def systematicGenerator {R : Type*} [Zero R] [One R] {m r : ℕ} (K : Matrix (Fin m) (Fin r) R) :
    Matrix (Fin m) (Fin m ⊕ Fin r) R :=
  Matrix.of fun i ↦ Sum.elim (fun i' ↦ if i = i' then 1 else 0) (K i)

/-- Entrywise evaluation formula for `systematicGenerator K`. -/
@[grind =]
theorem systematicGenerator_apply {R : Type*} [Zero R] [One R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (i : Fin m) (c : Fin m ⊕ Fin r) :
    systematicGenerator K i c =
      Sum.elim (fun i' ↦ if i = i' then 1 else 0) (K i) c := by
  rfl

/-- Left identity block entries of `systematicGenerator K = [I_m | K]`. -/
@[simp, grind =]
theorem systematicGenerator_inl {R : Type*} [Zero R] [One R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (i i' : Fin m) :
    systematicGenerator K i (Sum.inl i') = if i = i' then 1 else 0 := by
  rfl

/-- Right factor block entries of `systematicGenerator K = [I_m | K]`. -/
@[simp, grind =]
theorem systematicGenerator_inr {R : Type*} [Zero R] [One R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (i : Fin m) (j : Fin r) :
    systematicGenerator K i (Sum.inr j) = K i j := by
  rfl

/-- Systematic parity-check matrix `[-Kᵀ | I_r]` dual to `systematicGenerator K`. -/
def systematicCheckMatrix {R : Type*} [Zero R] [One R] [Neg R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) : Matrix (Fin r) (Fin m ⊕ Fin r) R :=
  Matrix.of fun j ↦ Sum.elim (fun i ↦ -K i j) (fun j' ↦ if j = j' then 1 else 0)

/-- Entrywise evaluation formula for `systematicCheckMatrix K`. -/
@[grind =]
theorem systematicCheckMatrix_apply {R : Type*} [Zero R] [One R] [Neg R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (j : Fin r) (c : Fin m ⊕ Fin r) :
    systematicCheckMatrix K j c =
      Sum.elim (fun i ↦ -K i j) (fun j' ↦ if j = j' then 1 else 0) c := by
  rfl

/-- Left parity block entries of `systematicCheckMatrix K = [-Kᵀ | I_r]`. -/
@[simp, grind =]
theorem systematicCheckMatrix_inl {R : Type*} [Zero R] [One R] [Neg R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (j : Fin r) (i : Fin m) :
    systematicCheckMatrix K j (Sum.inl i) = -K i j := by
  rfl

/-- Right identity block entries of `systematicCheckMatrix K = [-Kᵀ | I_r]`. -/
@[simp, grind =]
theorem systematicCheckMatrix_inr {R : Type*} [Zero R] [One R] [Neg R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) (j j' : Fin r) :
    systematicCheckMatrix K j (Sum.inr j') = if j = j' then 1 else 0 := by
  rfl

/-- For a systematic generator `G = [I_m | K]`, `aliasSubgroup G` coincides with the row space of
the systematic check matrix `H = [-Kᵀ | I_r]`. -/
theorem aliasSubgroup_systematicGenerator_eq_range {R : Type*} [CommRing R] {m r : ℕ}
    (K : Matrix (Fin m) (Fin r) R) :
    aliasSubgroup (systematicGenerator K) =
      LinearMap.range (systematicCheckMatrix K).vecMulLinear := by
  ext w; rw [mem_aliasSubgroup_iff, LinearMap.mem_range]
  refine ⟨fun hmul ↦ ⟨fun j ↦ w (Sum.inr j), ?_⟩, ?_⟩
  · ext c; cases c with
    | inl i =>
      have hi := congrFun hmul i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, systematicGenerator_inl,
        systematicGenerator_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, systematicCheckMatrix_inl,
        mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (w (Sum.inr j)) (K i j)]
      exact (eq_neg_of_add_eq_zero_left hi).symm
    | inr j' => simp [Matrix.vecMul, dotProduct]
  · rintro ⟨y, rfl⟩; ext i
    simp only [Matrix.vecMulLinear_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, systematicGenerator_inl, systematicGenerator_inr,
      systematicCheckMatrix_inl, systematicCheckMatrix_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Pi.zero_apply, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (K i j) (y j), neg_add_cancel]

/-- Bose-Bush finite-field projective-ray construction: for every finite field `F` of order `q`
and `M ≥ 2`, there exists a linear generator `G` yielding a strength-`2`, resolution-`≥ 3`
saturated array `OA(q^M, (q^M - 1)/(q - 1), q, 2)` attaining Rao's polynomial bound
with equality. -/
theorem exists_boseBush_resolutionThree_saturated (F : Type*) [Field F] [Fintype F]
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ G : Matrix (Fin M) (Fin ((Fintype.card F ^ M - 1) / (Fintype.card F - 1))) F,
      OrthogonalArray.IsStrengthOA 2 (linearDesignEval G) ∧
      HasResolutionAtLeast 3 G ∧
      raoPolynomialBound ((Fintype.card F ^ M - 1) / (Fintype.card F - 1)) (Fintype.card F) 2 =
        Fintype.card (Fin M → F) := by
  classical
  -- Step 1: Index the projective rays of `ℙ^{M-1}(F)` and place their representatives as columns.
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have : Fintype (Projectivization F (Fin M → F)) := Fintype.ofFinite _
  have hcard_mul :
      Fintype.card (Projectivization F (Fin M → F)) * (Fintype.card F - 1) =
        Fintype.card F ^ M - 1 := by
    have hc := Projectivization.card F (Fin M → F)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hc; exact hc.symm
  have hcard_proj : Fintype.card (Projectivization F (Fin M → F)) =
      (Fintype.card F ^ M - 1) / (Fintype.card F - 1) :=
    Nat.eq_div_of_mul_eq_left (by omega) hcard_mul
  let e : Fin ((Fintype.card F ^ M - 1) / (Fintype.card F - 1)) ≃
      Projectivization F (Fin M → F) := (Fintype.equivFinOfCardEq hcard_proj).symm
  let G : Matrix (Fin M) (Fin ((Fintype.card F ^ M - 1) / (Fintype.card F - 1))) F :=
    Matrix.of fun i c ↦ (e c).rep i
  -- Step 2: Rule out weight-1 and weight-2 kernel words via distinct projective-ray membership.
  have hres : HasResolutionAtLeast 3 G := by
    rw [hasResolutionAtLeast_iff]
    intro w hw hne; rw [mem_aliasSubgroup_iff] at hw
    let S := Finset.univ.filter fun c ↦ w c ≠ 0
    have hS_pos : 0 < S.card := hammingNorm_pos_iff.mpr hne
    have hsum_zero : ∑ c ∈ S, w c • (e c).rep = 0 := by
      ext i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, G, Matrix.of_apply,
        mul_comm (w _) ((e _).rep i)] using sum_filter_ne_zero_mulVec hw i
    change 3 ≤ S.card
    by_contra hlt
    have hcase : S.card = 1 ∨ S.card = 2 := by
      have : S.card < 3 := Nat.lt_of_not_ge hlt
      omega
    rcases hcase with h1 | h2
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1; rw [hc, Finset.sum_singleton] at hsum_zero
      have hwc : w c ≠ 0 := (Finset.mem_filter.mp (hc ▸ Finset.mem_singleton_self c : c ∈ S)).2
      exact (e c).rep_ne_zero ((smul_eq_zero.mp hsum_zero).resolve_left hwc)
    · obtain ⟨c₁, c₂, hne12, hpair⟩ := Finset.card_eq_two.mp h2
      rw [hpair, Finset.sum_pair hne12] at hsum_zero
      have hw1 : w c₁ ≠ 0 :=
        (Finset.mem_filter.mp
          (by rw [hpair]; exact Finset.mem_insert_self c₁ {c₂} : c₁ ∈ S)).2
      have hw2 : w c₂ ≠ 0 := (Finset.mem_filter.mp
        (by rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂) : c₂ ∈ S)).2
      have hcol : (-(w c₁)⁻¹ * w c₂) • (e c₂).rep = (e c₁).rep := by
        have h1 : w c₁ • (e c₁).rep = -(w c₂ • (e c₂).rep) := eq_neg_of_add_eq_zero_left hsum_zero
        calc (-(w c₁)⁻¹ * w c₂) • (e c₂).rep
            = (w c₁)⁻¹ • (-(w c₂ • (e c₂).rep)) := by rw [← neg_smul, smul_smul]; ring_nf
          _ = (w c₁)⁻¹ • (w c₁ • (e c₁).rep) := by rw [← h1]
          _ = (e c₁).rep := inv_smul_smul₀ hw1 _
      have heq_p : e c₁ = e c₂ := by
        rw [← Projectivization.mk_rep (e c₁), ← Projectivization.mk_rep (e c₂),
          Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (-(w c₁)⁻¹ * w c₂) (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw1)) hw2),
          hcol⟩
      exact hne12 (e.injective heq_p)
  -- Step 3: Apply Resolution-Strength Duality and verify Rao saturation.
  have h2le : 2 ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1) := by
    have hq2 : Fintype.card F ^ 2 ≤ Fintype.card F ^ M := Nat.pow_le_pow_right (by omega) hM
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have h1 : 1 ≤ Fintype.card F := by omega
    have h3 : 1 ≤ Fintype.card F ^ M := Nat.one_le_pow M _ (by omega)
    zify [h1, h3]
    have hq2z : (Fintype.card F : ℤ) ^ 2 ≤ (Fintype.card F : ℤ) ^ M := by exact_mod_cast hq2
    have hqz : (2 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
    nlinarith [hq2z, hqz]
  have hOA : OrthogonalArray.IsStrengthOA 2 (linearDesignEval G) :=
    (isStrengthOA_linearDesignEval_iff_resolution G).mpr ⟨by simpa using h2le, hres⟩
  refine ⟨G, hOA, hres, ?_⟩
  rw [raoPolynomialBound_two, Fintype.card_fun, Fintype.card_fin]
  have hmul : (Fintype.card F ^ M - 1) / (Fintype.card F - 1) * (Fintype.card F - 1) =
      Fintype.card F ^ M - 1 := by rw [← hcard_proj, hcard_mul]
  have hpow : 1 ≤ Fintype.card F ^ M := Nat.one_le_pow M _ (by omega)
  omega

/-- Binary odd-weight parity construction: for every `M ≥ 3`, there exists a linear generator `G`
over `ZMod 2` yielding a strength-`3`, resolution-`≥ 4` saturated array `OA(2^M, 2^(M-1), 2, 3)`
attaining Rao's odd-strength polynomial bound with equality. -/
theorem exists_binaryParity_resolutionFour_saturated {M : ℕ} (hM : 3 ≤ M) :
    ∃ G : Matrix (Fin M) (Fin (2 ^ (M - 1))) (ZMod 2),
      OrthogonalArray.IsStrengthOA 3 (linearDesignEval G) ∧
      HasResolutionAtLeast 4 G ∧
      raoPolynomialBound (2 ^ (M - 1)) 2 3 = Fintype.card (Fin M → ZMod 2) := by
  classical
  -- Step 1: Enumerate all `2^(M-1)` odd-weight binary vectors in `Fin M → ZMod 2` as columns.
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun ⟨v, hv⟩ ↦ by
    have hv2 : v < 2 := hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ M by omega)
  let eOdd : {v : Fin (m + 1) → ZMod 2 // ∑ i : Fin (m + 1), v i = 1} ≃ (Fin m → ZMod 2) :=
    { toFun := fun v i ↦ v.1 i.castSucc
      invFun := fun u ↦ ⟨Fin.snoc u (1 - ∑ i : Fin m, u i), by
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ by simp [Fin.snoc_castSucc]) i
        simp only [Fin.snoc_last]; rw [Fin.sum_univ_castSucc] at hv
        exact (eq_sub_of_add_eq' hv).symm
      right_inv := fun u ↦ by ext i; simp [Fin.snoc_castSucc] }
  have hcard : Fintype.card {v : Fin (m + 1) → ZMod 2 // ∑ i : Fin (m + 1), v i = 1} = 2 ^ m := by
    rw [Fintype.card_congr eOdd, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  let e : Fin (2 ^ (m + 1 - 1)) ≃ {v : Fin (m + 1) → ZMod 2 // ∑ i : Fin (m + 1), v i = 1} :=
    (Fintype.equivFinOfCardEq (hm1 ▸ hcard)).symm
  let G : Matrix (Fin (m + 1)) (Fin (2 ^ (m + 1 - 1))) (ZMod 2) :=
    Matrix.of fun i c ↦ (e c).1 i
  -- Step 2: Parity eliminates weight `1` and `3`; column distinctness eliminates weight `2`.
  have hres : HasResolutionAtLeast 4 G := by
    rw [hasResolutionAtLeast_iff]
    intro w hw hne; rw [mem_aliasSubgroup_iff] at hw
    let S := Finset.univ.filter fun c ↦ w c ≠ 0
    have hw1 : ∀ c ∈ S, w c = 1 := fun c hc ↦ (hz2 (w c)).resolve_left (Finset.mem_filter.mp hc).2
    have hsum_zero : ∀ i : Fin (m + 1), ∑ c ∈ S, (e c).1 i = 0 := fun i ↦ by
      have h1 : ∑ c ∈ S, (e c).1 i = ∑ c ∈ S, G i c * w c :=
        Finset.sum_congr rfl fun c hc ↦ by simp [G, hw1 c hc]
      exact h1.trans (sum_filter_ne_zero_mulVec hw i)
    have hS_pos : 0 < S.card := hammingNorm_pos_iff.mpr hne
    have hcard_even : (S.card : ZMod 2) = 0 := by
      have htot : ∑ i : Fin (m + 1), ∑ c ∈ S, (e c).1 i = 0 := by simp [hsum_zero]
      rw [Finset.sum_comm] at htot; simpa [fun c ↦ (e c).2] using htot
    change 4 ≤ S.card
    by_contra hlt
    have hlt' : S.card < 4 := Nat.lt_of_not_ge hlt
    have hcase : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
    rcases hcase with h1 | h2 | h3
    · rw [h1] at hcard_even; exact (by decide : ((1 : ℕ) : ZMod 2) ≠ 0) hcard_even
    · obtain ⟨c₁, c₂, hne12, hpair⟩ := Finset.card_eq_two.mp h2
      have heq : (e c₁).1 = (e c₂).1 := by
        ext i; have hi := hsum_zero i; rw [hpair, Finset.sum_pair hne12] at hi
        rcases hz2 ((e c₁).1 i) with h1 | h1 <;> rcases hz2 ((e c₂).1 i) with h2 | h2 <;>
          simp [h1, h2] at hi ⊢
      exact hne12 (e.injective (Subtype.ext heq))
    · rw [h3] at hcard_even; exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) hcard_even
  -- Step 3: Apply Resolution-Strength Duality and verify Rao saturation.
  have hC3 : 3 ≤ Fintype.card (Fin (2 ^ (m + 1 - 1))) := by
    rw [Fintype.card_fin, hm1]
    have h2 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hOA : OrthogonalArray.IsStrengthOA 3 (linearDesignEval G) :=
    (isStrengthOA_linearDesignEval_iff_resolution G).mpr ⟨hC3, hres⟩
  refine ⟨G, hOA, hres, ?_⟩
  rw [raoPolynomialBound_three, Fintype.card_fun, Fintype.card_fin, ZMod.card, hm1]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  omega

end BoseBushResolution

end PaperLib.Statistics.ExperimentalDesign
