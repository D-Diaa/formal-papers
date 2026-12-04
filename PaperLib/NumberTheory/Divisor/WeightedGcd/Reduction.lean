module

public import PaperLib.NumberTheory.Divisor.WeightedGcd.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Recursive, Euclidean, and Suffix-GCD Reductions for Weighted GCDs

This module develops factorization-free reductions for weighted greatest common divisors
(`PaperLib.Nat.wgcd` and `PaperLib.Int.wgcd`):

* **Coordinate-deletion recursion**: deleting any coordinate `i : Fin (n + 1)` reduces `wgcd w x`
  to the two-variable weighted GCD `wgcd ![1, w i] ![wgcd (w ∘ i.succAbove) (x ∘ i.succAbove), x i]`
  (`PaperLib.Nat.wgcd_eq_pair_succAbove`, `PaperLib.Int.wgcd_eq_pair_succAbove`), yielding
  unit-weight binary evaluations (`PaperLib.Nat.wgcd_pair_eq_gcd_of_ones`,
  `PaperLib.Int.wgcd_pair_eq_gcd_of_ones`) and iterated binary evaluation
  (`PaperLib.Nat.wgcd_eq_pair_last`, `PaperLib.Nat.wgcd_eq_pair_zero`,
  `PaperLib.Int.wgcd_eq_pair_last`, `PaperLib.Int.wgcd_eq_pair_zero`,
  `PaperLib.Int.wgcd_three_eq_iterated`).
* **Binary symmetries, sign invariance, subtraction, and Euclidean reductions**: swap symmetry
  (`PaperLib.Nat.wgcd_pair_swap`, `PaperLib.Int.wgcd_pair_swap`), unit and sign invariance
  (`PaperLib.Int.wgcd_unit_mul`, `PaperLib.Int.wgcd_pair_unit_mul`,
  `PaperLib.Int.wgcd_pair_neg_left`, `PaperLib.Int.wgcd_pair_neg_right`,
  `PaperLib.Int.wgcd_pair_neg_neg`, `PaperLib.Int.wgcd_pair_abs`), weighted subtraction and
  $\mathrm{gcd}$ replacements (`PaperLib.Int.wgcd_pair_sub_right_of_le`,
  `PaperLib.Int.wgcd_pair_sub_left_of_le`, `PaperLib.Int.wgcd_pair_sub_left_rev_of_le`,
  `PaperLib.Int.wgcd_pair_gcd_left_of_le`, `PaperLib.Int.wgcd_pair_gcd_right_of_le`,
  `PaperLib.Int.wgcd_pair_sub_mul_left_of_le`), left and right weighted Euclidean reductions
  (`PaperLib.Int.wgcd_pair_emod_left_of_le`, `PaperLib.Int.wgcd_pair_gcd_emod_right_of_le`,
  `PaperLib.Int.wgcd_pair_sub_mul_right_of_coprime`,
  `PaperLib.Int.wgcd_pair_emod_right_of_coprime`), and the exact $p$-adic valuation criterion
  (`PaperLib.Int.wgcd_pair_sub_mul_right_iff_padicValNat`).
* **Leading-$\mathrm{gcd}$ replacement, suffix-$\mathrm{gcd}$ chains, and weight sorting**:
  replacing `x 0` by the total $\mathrm{gcd}$ under monotone weights
  (`PaperLib.Int.wgcd_update_zero_gcd`), integer and natural suffix-$\mathrm{gcd}$ chains
  (`PaperLib.Int.suffixGcd`, `PaperLib.Int.absSuffixGcd`, `PaperLib.Nat.suffixGcd`), divisibility
  and monotonicity along suffix chains (`PaperLib.Int.suffixGcd_dvd_of_le`,
  `PaperLib.Int.monotone_suffixGcd`, `PaperLib.Int.monotone_absSuffixGcd`,
  `PaperLib.Nat.suffixGcd_dvd_of_le`, `PaperLib.Nat.monotone_suffixGcd`), and arbitrary-weight
  reduction via `Tuple.sort` (`PaperLib.Int.wgcd_sort_suffixGcd`,
  `PaperLib.Int.wgcd_sort_absSuffixGcd`, `PaperLib.Nat.wgcd_sort_suffixGcd`).

## Main definitions

- `PaperLib.Int.suffixGcd`: suffix-$\mathrm{gcd}$ tuple of an integer family, preserving the final
  coordinate
- `PaperLib.Int.absSuffixGcd`: nonnegative absolute suffix-$\mathrm{gcd}$ tuple of an integer
  family
- `PaperLib.Nat.suffixGcd`: suffix-$\mathrm{gcd}$ tuple of a natural-number family

## Main results

- `PaperLib.Nat.wgcd_subtype_pos_weight`, `PaperLib.Nat.wgcd_eq_pair_succAbove`,
  `PaperLib.Nat.wgcd_pair_eq_gcd_of_ones`, `PaperLib.Nat.wgcd_pair_swap`,
  `PaperLib.Nat.wgcd_eq_pair_last`, `PaperLib.Nat.wgcd_eq_pair_zero`,
  `PaperLib.Int.wgcd_subtype_pos_weight`, `PaperLib.Int.wgcd_eq_pair_succAbove`,
  `PaperLib.Int.wgcd_pair_eq_gcd_of_ones`, `PaperLib.Int.wgcd_pair_swap`,
  `PaperLib.Int.wgcd_eq_pair_last`, `PaperLib.Int.wgcd_eq_pair_zero`,
  `PaperLib.Int.wgcd_three_eq_iterated`: coordinate-deletion recursion and iterated binary
  evaluation
- `PaperLib.Int.wgcd_unit_mul`, `PaperLib.Int.wgcd_pair_unit_mul`,
  `PaperLib.Int.wgcd_pair_neg_left`, `PaperLib.Int.wgcd_pair_neg_right`,
  `PaperLib.Int.wgcd_pair_neg_neg`, `PaperLib.Int.wgcd_pair_abs`: unit and sign invariance
- `PaperLib.Int.wgcd_pair_sub_right_of_le`, `PaperLib.Int.wgcd_pair_sub_left_of_le`,
  `PaperLib.Int.wgcd_pair_sub_left_rev_of_le`, `PaperLib.Int.wgcd_pair_gcd_left_of_le`,
  `PaperLib.Int.wgcd_pair_gcd_right_of_le`, `PaperLib.Int.wgcd_pair_sub_mul_left_of_le`,
  `PaperLib.Int.wgcd_pair_emod_left_of_le`, `PaperLib.Int.wgcd_pair_gcd_emod_right_of_le`,
  `PaperLib.Int.wgcd_pair_sub_mul_right_of_coprime`,
  `PaperLib.Int.wgcd_pair_emod_right_of_coprime`,
  `PaperLib.Int.wgcd_pair_sub_mul_right_iff_padicValNat`: weighted subtraction, Euclidean
  reductions, and $p$-adic valuation characterization
- `PaperLib.Int.wgcd_update_zero_gcd`, `PaperLib.Int.suffixGcd_def`,
  `PaperLib.Int.suffixGcd_last`, `PaperLib.Int.suffixGcd_of_lt`,
  `PaperLib.Int.suffixGcd_nonneg_of_lt`, `PaperLib.Int.suffixGcd_dvd_of_le`,
  `PaperLib.Int.suffixGcd_pos`, `PaperLib.Int.wgcd_suffixGcd`,
  `PaperLib.Int.monotone_suffixGcd`, `PaperLib.Int.absSuffixGcd_def`,
  `PaperLib.Int.absSuffixGcd_last`, `PaperLib.Int.absSuffixGcd_nonneg`,
  `PaperLib.Int.absSuffixGcd_dvd_of_le`, `PaperLib.Int.absSuffixGcd_pos`,
  `PaperLib.Int.wgcd_absSuffixGcd`, `PaperLib.Int.monotone_absSuffixGcd`,
  `PaperLib.Int.wgcd_sort_suffixGcd`, `PaperLib.Int.wgcd_sort_absSuffixGcd`: integer
  suffix-$\mathrm{gcd}$ chains and weight sorting
- `PaperLib.Nat.suffixGcd_def`, `PaperLib.Nat.suffixGcd_last`,
  `PaperLib.Nat.suffixGcd_dvd_of_le`, `PaperLib.Nat.suffixGcd_pos`,
  `PaperLib.Nat.wgcd_suffixGcd`, `PaperLib.Nat.monotone_suffixGcd`,
  `PaperLib.Nat.wgcd_sort_suffixGcd`: natural-number suffix-$\mathrm{gcd}$ chains and weight
  sorting

## References

- L. Beshaj, J. Gutierrez, and T. Shaska, *Weighted greatest common divisors and weighted
  heights*, Journal of Number Theory 213 (2020), 319–346, DOI `10.1016/j.jnt.2019.12.012`.
- I. Dolgachev, *Weighted projective varieties*, in *Group Actions and Vector Fields*,
  Lecture Notes in Mathematics 956, Springer, 1982, 34–71, DOI `10.1007/bfb0101508`.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*, 6th ed., Oxford University Press, 2008, ISBN `9780199219865`,
  DOI `10.1093/oso/9780199219858.001.0001`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics 84, Springer, 1990, ISBN `038797329X`,
  DOI `10.1007/978-1-4757-2103-4`.
-/

public section

namespace PaperLib

/-! ### Coordinate-Deletion Recursion and Swap Symmetry on Natural Numbers -/

namespace Nat

section CoordinateDeletion

private theorem wgcd_eq_of_pow_dvd_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {w : ι → ℕ} {x : ι → ℕ} {w' : ι' → ℕ} {x' : ι' → ℕ}
    (h : ∀ d : ℕ, (∀ i, d ^ w i ∣ x i) ↔ (∀ j, d ^ w' j ∣ x' j)) :
    wgcd w x = wgcd w' x' := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact (dvd_wgcd_iff (wgcd w x)).mpr ((h (wgcd w x)).mp (wgcd_pow_dvd w x))
  · exact (dvd_wgcd_iff (wgcd w' x')).mpr ((h (wgcd w' x')).mpr (wgcd_pow_dvd w' x'))

/-- Deleting coordinates of weight `0` preserves `PaperLib.Nat.wgcd`. -/
theorem wgcd_subtype_pos_weight {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℕ) :
    wgcd w x =
      wgcd (fun i : {i : ι // 0 < w i} ↦ w i.1) (fun i : {i : ι // 0 < w i} ↦ x i.1) := by
  refine wgcd_eq_of_pow_dvd_iff fun d ↦ ⟨fun h i ↦ h i.1, fun h i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (w i) with hwi | hwi
  · simp [hwi]
  · exact h ⟨i, hwi⟩

/-- Coordinate-deletion recursion for `PaperLib.Nat.wgcd`: deleting coordinate `i : Fin (n + 1)`
reduces `wgcd w x` to `wgcd ![1, w i] ![wgcd (w ∘ i.succAbove) (x ∘ i.succAbove), x i]`. -/
theorem wgcd_eq_pair_succAbove {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) :
    wgcd w x = wgcd ![1, w i] ![wgcd (w ∘ i.succAbove) (x ∘ i.succAbove), x i] := by
  refine wgcd_eq_of_pow_dvd_iff fun d ↦ ?_
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
    dvd_wgcd_iff, Function.comp_apply]
  refine ⟨fun h ↦ ⟨fun j ↦ h (i.succAbove j), h i⟩, fun ⟨hsub, hi⟩ j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hji
  · exact hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact hsub k

/-- For unit weights `![1, 1]`, `PaperLib.Nat.wgcd` reduces to `Nat.gcd`. -/
theorem wgcd_pair_eq_gcd_of_ones (x₀ x₁ : ℕ) :
    wgcd ![1, 1] ![x₀, x₁] = Nat.gcd x₀ x₁ := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.dvd_gcd (by simpa using wgcd_pow_dvd ![1, 1] ![x₀, x₁] 0)
      (by simpa using wgcd_pow_dvd ![1, 1] ![x₀, x₁] 1)
  · rw [dvd_wgcd_iff, Fin.forall_fin_two]
    exact ⟨by simpa using Nat.gcd_dvd_left x₀ x₁, by simpa using Nat.gcd_dvd_right x₀ x₁⟩

/-- Swap symmetry for binary `PaperLib.Nat.wgcd`:
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₁, q₀] ![x₁, x₀]`. -/
theorem wgcd_pair_swap (q₀ q₁ x₀ x₁ : ℕ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₁, q₀] ![x₁, x₀] := by
  have h := wgcd_comp_equiv (Equiv.swap (0 : Fin 2) 1) ![q₀, q₁] ![x₀, x₁]
  have hw : (![q₀, q₁] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![q₁, q₀] := by
    ext i
    fin_cases i <;> rfl
  have hx : (![x₀, x₁] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![x₁, x₀] := by
    ext i
    fin_cases i <;> rfl
  rw [hw, hx] at h
  exact h.symm

/-- Iterated binary evaluation from the right on `ℕ`: deleting `Fin.last n` expresses
`wgcd w x` in terms of `wgcd (w ∘ Fin.castSucc) (x ∘ Fin.castSucc)` and `x (Fin.last n)`. -/
theorem wgcd_eq_pair_last {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ) :
    wgcd w x =
      wgcd ![1, w (Fin.last n)]
        ![wgcd (w ∘ Fin.castSucc) (x ∘ Fin.castSucc), x (Fin.last n)] := by
  simpa only [Fin.succAbove_last] using wgcd_eq_pair_succAbove w x (Fin.last n)

/-- Iterated binary evaluation from the left on `ℕ`:
`wgcd w x = wgcd ![w 0, 1] ![x 0, wgcd (w ∘ Fin.succ) (x ∘ Fin.succ)]`. -/
theorem wgcd_eq_pair_zero {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ) :
    wgcd w x = wgcd ![w 0, 1] ![x 0, wgcd (w ∘ Fin.succ) (x ∘ Fin.succ)] := by
  rw [wgcd_eq_pair_succAbove w x 0, wgcd_pair_swap]
  simp only [Fin.succAbove_zero]

end CoordinateDeletion

end Nat

/-! ### Coordinate-Deletion, Sign Invariance, and Euclidean Reductions on Integers -/

namespace Int

section CoordinateDeletion

private theorem pair_natAbs_eq (x₀ x₁ : ℤ) :
    (fun i : Fin 2 ↦ (![x₀, x₁] i).natAbs) = ![x₀.natAbs, x₁.natAbs] := by
  ext i
  fin_cases i <;> rfl

/-- Deleting coordinates of weight `0` preserves `PaperLib.Int.wgcd`. -/
theorem wgcd_subtype_pos_weight {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : ι → ℤ) :
    wgcd w x =
      wgcd (fun i : {i : ι // 0 < w i} ↦ w i.1) (fun i : {i : ι // 0 < w i} ↦ x i.1) := by
  rw [wgcd_def, wgcd_def]
  exact Nat.wgcd_subtype_pos_weight w (fun i ↦ (x i).natAbs)

/-- Coordinate-deletion recursion for `PaperLib.Int.wgcd`: deleting coordinate `i : Fin (n + 1)`
reduces `wgcd w x` to `wgcd ![1, w i] ![(wgcd (w ∘ i.succAbove) (x ∘ i.succAbove) : ℤ), x i]`. -/
theorem wgcd_eq_pair_succAbove {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ)
    (i : Fin (n + 1)) :
    wgcd w x = wgcd ![1, w i] ![(wgcd (w ∘ i.succAbove) (x ∘ i.succAbove) : ℤ), x i] := by
  rw [wgcd_def, Nat.wgcd_eq_pair_succAbove w (fun j ↦ (x j).natAbs) i, wgcd_def]
  congr 1
  ext k
  fin_cases k
  · simp [wgcd_def, Function.comp_def]
  · rfl

/-- For unit weights `![1, 1]`, `PaperLib.Int.wgcd` reduces to `Int.gcd`. -/
theorem wgcd_pair_eq_gcd_of_ones (x₀ x₁ : ℤ) :
    wgcd ![1, 1] ![x₀, x₁] = Int.gcd x₀ x₁ := by
  rw [wgcd_def, pair_natAbs_eq, Nat.wgcd_pair_eq_gcd_of_ones, Int.gcd_def]

/-- Swap symmetry for binary `PaperLib.Int.wgcd`:
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₁, q₀] ![x₁, x₀]`. -/
theorem wgcd_pair_swap (q₀ q₁ : ℕ) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₁, q₀] ![x₁, x₀] := by
  rw [wgcd_def, wgcd_def, pair_natAbs_eq, pair_natAbs_eq, Nat.wgcd_pair_swap]

/-- Iterated binary evaluation from the right on `ℤ`. -/
theorem wgcd_eq_pair_last {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ) :
    wgcd w x =
      wgcd ![1, w (Fin.last n)]
        ![(wgcd (w ∘ Fin.castSucc) (x ∘ Fin.castSucc) : ℤ), x (Fin.last n)] := by
  simpa only [Fin.succAbove_last] using wgcd_eq_pair_succAbove w x (Fin.last n)

/-- Iterated binary evaluation from the left on `ℤ`. -/
theorem wgcd_eq_pair_zero {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd ![w 0, 1] ![x 0, (wgcd (w ∘ Fin.succ) (x ∘ Fin.succ) : ℤ)] := by
  rw [wgcd_eq_pair_succAbove w x 0, wgcd_pair_swap]
  simp only [Fin.succAbove_zero]

/-- Iterated binary evaluation of a three-term integer weighted GCD:
`wgcd ![q₀, q₁, q₂] ![x₀, x₁, x₂] = wgcd ![q₀, 1] ![x₀, (wgcd ![q₁, q₂] ![x₁, x₂] : ℤ)]`. -/
theorem wgcd_three_eq_iterated (q₀ q₁ q₂ : ℕ) (x₀ x₁ x₂ : ℤ) :
    wgcd ![q₀, q₁, q₂] ![x₀, x₁, x₂] =
      wgcd ![q₀, 1] ![x₀, (wgcd ![q₁, q₂] ![x₁, x₂] : ℤ)] := by
  rw [wgcd_eq_pair_zero]
  have hw : (![q₀, q₁, q₂] ∘ Fin.succ) = ![q₁, q₂] := by
    ext i
    fin_cases i <;> rfl
  have hx : (![x₀, x₁, x₂] ∘ Fin.succ) = ![x₁, x₂] := by
    ext i
    fin_cases i <;> rfl
  rw [hw, hx]
  rfl

end CoordinateDeletion

section SignAndEuclidean

/-- Multiplying each coordinate of `x : ι → ℤ` by a unit `u i : ℤ` (`±1`) leaves
`PaperLib.Int.wgcd` unchanged. -/
theorem wgcd_unit_mul {ι : Type*} [Fintype ι] (w : ι → ℕ) {u : ι → ℤ}
    (hu : ∀ i, IsUnit (u i)) (x : ι → ℤ) :
    wgcd w (fun i ↦ u i * x i) = wgcd w x := by
  simp only [wgcd_def, Int.natAbs_mul]
  congr 1
  ext i
  rcases Int.isUnit_iff.mp (hu i) with h | h <;> simp [h]

/-- Multiplying the coordinates of a binary integer family by units `u₀, u₁ : ℤ` leaves
`PaperLib.Int.wgcd` unchanged. -/
theorem wgcd_pair_unit_mul (q₀ q₁ : ℕ) {u₀ u₁ : ℤ} (hu₀ : IsUnit u₀) (hu₁ : IsUnit u₁)
    (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![u₀ * x₀, u₁ * x₁] = wgcd ![q₀, q₁] ![x₀, x₁] := by
  let u : Fin 2 → ℤ := ![u₀, u₁]
  have hu : ∀ i : Fin 2, IsUnit (u i) := Fin.forall_fin_two.mpr ⟨hu₀, hu₁⟩
  have h := wgcd_unit_mul ![q₀, q₁] hu ![x₀, x₁]
  have hvec : (fun i : Fin 2 ↦ u i * ![x₀, x₁] i) = ![u₀ * x₀, u₁ * x₁] := by
    ext i
    fin_cases i <;> rfl
  rwa [hvec] at h

/-- Negating the first entry of a binary integer family preserves `PaperLib.Int.wgcd`. -/
@[simp]
theorem wgcd_pair_neg_left (q₀ q₁ : ℕ) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![-x₀, x₁] = wgcd ![q₀, q₁] ![x₀, x₁] := by
  simpa only [neg_one_mul, one_mul] using
    wgcd_pair_unit_mul q₀ q₁ isUnit_one.neg isUnit_one x₀ x₁

/-- Negating the second entry of a binary integer family preserves `PaperLib.Int.wgcd`. -/
@[simp]
theorem wgcd_pair_neg_right (q₀ q₁ : ℕ) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, -x₁] = wgcd ![q₀, q₁] ![x₀, x₁] := by
  simpa only [one_mul, neg_one_mul] using
    wgcd_pair_unit_mul q₀ q₁ isUnit_one isUnit_one.neg x₀ x₁

/-- Negating both entries of a binary integer family preserves `PaperLib.Int.wgcd`. -/
@[simp]
theorem wgcd_pair_neg_neg (q₀ q₁ : ℕ) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![-x₀, -x₁] = wgcd ![q₀, q₁] ![x₀, x₁] := by
  rw [wgcd_pair_neg_left, wgcd_pair_neg_right]

/-- Taking absolute values of both entries of a binary integer family preserves
`PaperLib.Int.wgcd`. -/
@[simp]
theorem wgcd_pair_abs (q₀ q₁ : ℕ) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![|x₀|, |x₁|] = wgcd ![q₀, q₁] ![x₀, x₁] := by
  have h := wgcd_natAbs ![q₀, q₁] ![x₀, x₁]
  have hvec : (fun i : Fin 2 ↦ |![x₀, x₁] i|) = ![|x₀|, |x₁|] := by
    ext i
    fin_cases i <;> rfl
  rwa [hvec] at h

private theorem int_dvd_gcd_iff (d x₀ x₁ : ℤ) :
    d ∣ (Int.gcd x₀ x₁ : ℤ) ↔ d ∣ x₀ ∧ d ∣ x₁ := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.gcd_def, Nat.dvd_gcd_iff,
    Int.natAbs_dvd_natAbs, Int.natAbs_dvd_natAbs]

private theorem int_gcd_sub_mul_left (a b r : ℤ) :
    Int.gcd (a - r * b) b = Int.gcd a b := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.ofNat_dvd, int_dvd_gcd_iff]
    refine ⟨?_, Int.gcd_dvd_right (a - r * b) b⟩
    have ha : a = (a - r * b) + r * b := by ring
    nth_rw 2 [ha]
    exact dvd_add (Int.gcd_dvd_left (a - r * b) b) ((Int.gcd_dvd_right (a - r * b) b).mul_left r)
  · rw [← Int.ofNat_dvd, int_dvd_gcd_iff]
    exact ⟨dvd_sub (Int.gcd_dvd_left a b) ((Int.gcd_dvd_right a b).mul_left r),
      Int.gcd_dvd_right a b⟩

private theorem int_sub_ediv_mul_eq_emod (a b : ℤ) : a - (a / b) * b = a % b := by
  nth_rw 1 [← Int.mul_ediv_add_emod a b]
  rw [mul_comm b (a / b), add_sub_cancel_left]

private theorem dvd_wgcd_pair_of_dvd {q₀ q₁ : ℕ} (hq : q₁ ≤ q₀) (x₀ y₁ z₁ : ℤ)
    (hz : ∀ d : ℤ, d ^ q₁ ∣ x₀ → d ^ q₁ ∣ y₁ → d ^ q₁ ∣ z₁) :
    wgcd ![q₀, q₁] ![x₀, y₁] ∣ wgcd ![q₀, q₁] ![x₀, z₁] := by
  rw [← Int.ofNat_dvd, natCast_dvd_wgcd_iff, Fin.forall_fin_two]
  have h0 : ((wgcd ![q₀, q₁] ![x₀, y₁] : ℤ) ^ q₀) ∣ x₀ := by
    simpa using pow_dvd_wgcd ![q₀, q₁] ![x₀, y₁] 0
  have h1 : ((wgcd ![q₀, q₁] ![x₀, y₁] : ℤ) ^ q₁) ∣ y₁ := by
    simpa using pow_dvd_wgcd ![q₀, q₁] ![x₀, y₁] 1
  exact ⟨by simpa using h0, by simpa using hz _ ((pow_dvd_pow _ hq).trans h0) h1⟩

/-- Weighted subtraction on the right: if `q₁ ≤ q₀`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀, x₁ - x₀]`. -/
theorem wgcd_pair_sub_right_of_le {q₀ q₁ : ℕ} (hq : q₁ ≤ q₀) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀, x₁ - x₀] :=
  Nat.dvd_antisymm
    (dvd_wgcd_pair_of_dvd hq x₀ x₁ (x₁ - x₀) fun _ h0 h1 ↦ dvd_sub h1 h0)
    (dvd_wgcd_pair_of_dvd hq x₀ (x₁ - x₀) x₁ fun _ h0 h1 ↦ by simpa using dvd_add h1 h0)

/-- Weighted subtraction on the left: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ - x₁, x₁]`. -/
theorem wgcd_pair_sub_left_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ - x₁, x₁] := by
  rw [wgcd_pair_swap, wgcd_pair_sub_right_of_le hq, wgcd_pair_swap]

/-- Reversed weighted subtraction on the left: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - x₀, x₁]`. -/
theorem wgcd_pair_sub_left_rev_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - x₀, x₁] := by
  rw [wgcd_pair_sub_left_of_le hq, ← wgcd_pair_neg_left, neg_sub]

/-- Right $\mathrm{gcd}$ replacement: if `q₁ ≤ q₀`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀, (Int.gcd x₀ x₁ : ℤ)]`. -/
theorem wgcd_pair_gcd_right_of_le {q₀ q₁ : ℕ} (hq : q₁ ≤ q₀) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀, (Int.gcd x₀ x₁ : ℤ)] :=
  Nat.dvd_antisymm
    (dvd_wgcd_pair_of_dvd hq x₀ x₁ (Int.gcd x₀ x₁ : ℤ) fun d h0 h1 ↦
      (int_dvd_gcd_iff (d ^ q₁) x₀ x₁).mpr ⟨h0, h1⟩)
    (dvd_wgcd_pair_of_dvd hq x₀ (Int.gcd x₀ x₁ : ℤ) x₁ fun _ _ h1 ↦
      h1.trans (Int.gcd_dvd_right x₀ x₁))

/-- Left $\mathrm{gcd}$ replacement: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![(Int.gcd x₀ x₁ : ℤ), x₁]`. -/
theorem wgcd_pair_gcd_left_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![(Int.gcd x₀ x₁ : ℤ), x₁] := by
  rw [wgcd_pair_swap, wgcd_pair_gcd_right_of_le hq, wgcd_pair_swap, Int.gcd_comm]

/-- Left multiple-subtraction invariance: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ - r * x₁, x₁]`. -/
theorem wgcd_pair_sub_mul_left_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ r : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ - r * x₁, x₁] := by
  rw [wgcd_pair_gcd_left_of_le hq x₀ x₁, wgcd_pair_gcd_left_of_le hq (x₀ - r * x₁) x₁,
    int_gcd_sub_mul_left]

/-- Left weighted Euclidean reduction: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ % x₁, x₁]`. -/
theorem wgcd_pair_emod_left_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₀ % x₁, x₁] := by
  rw [← int_sub_ediv_mul_eq_emod x₀ x₁]
  exact wgcd_pair_sub_mul_left_of_le hq x₀ x₁ (x₀ / x₁)

/-- Right weighted Euclidean reduction with outer $\mathrm{gcd}$: if `q₀ ≤ q₁`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![(Int.gcd x₀ (x₁ % x₀) : ℤ), x₁]`. -/
theorem wgcd_pair_gcd_emod_right_of_le {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) (x₀ x₁ : ℤ) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![(Int.gcd x₀ (x₁ % x₀) : ℤ), x₁] := by
  rw [wgcd_pair_gcd_left_of_le hq x₀ x₁, Int.gcd_comm x₀ (x₁ % x₀),
    ← int_sub_ediv_mul_eq_emod x₁ x₀, int_gcd_sub_mul_left, Int.gcd_comm]

/-- Coprime-multiplier right reduction: if `q₀ ≤ q₁` and `Int.gcd k x₁ = 1`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - k * x₀, x₁]`. -/
theorem wgcd_pair_sub_mul_right_of_coprime {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) {x₀ x₁ k : ℤ}
    (hk : Int.gcd k x₁ = 1) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - k * x₀, x₁] := by
  rw [wgcd_pair_gcd_left_of_le hq x₀ x₁, wgcd_pair_gcd_left_of_le hq (x₁ - k * x₀) x₁]
  have hgcd : Int.gcd x₀ x₁ = Int.gcd (x₁ - k * x₀) x₁ := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← Int.ofNat_dvd, int_dvd_gcd_iff]
      exact ⟨dvd_sub (Int.gcd_dvd_right x₀ x₁) ((Int.gcd_dvd_left x₀ x₁).mul_left k),
        Int.gcd_dvd_right x₀ x₁⟩
    · rw [← Int.ofNat_dvd, int_dvd_gcd_iff]
      refine ⟨?_, Int.gcd_dvd_right (x₁ - k * x₀) x₁⟩
      have hkx : (Int.gcd (x₁ - k * x₀) x₁ : ℤ) ∣ k * x₀ := by
        have hsub : k * x₀ = x₁ - (x₁ - k * x₀) := by ring
        nth_rw 2 [hsub]
        exact dvd_sub (Int.gcd_dvd_right (x₁ - k * x₀) x₁) (Int.gcd_dvd_left (x₁ - k * x₀) x₁)
      rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hkx
      have hcop : Nat.Coprime (Int.gcd (x₁ - k * x₀) x₁) k.natAbs :=
        (Nat.Coprime.symm hk).coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hkx)
  rw [hgcd]

/-- Coprime-quotient right Euclidean reduction: if `q₀ ≤ q₁` and `Int.gcd (x₁ / x₀) x₁ = 1`, then
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ % x₀, x₁]`. -/
theorem wgcd_pair_emod_right_of_coprime {q₀ q₁ : ℕ} (hq : q₀ ≤ q₁) {x₀ x₁ : ℤ}
    (hk : Int.gcd (x₁ / x₀) x₁ = 1) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ % x₀, x₁] := by
  rw [← int_sub_ediv_mul_eq_emod x₁ x₀]
  exact wgcd_pair_sub_mul_right_of_coprime hq hk

private theorem padicValNat_wgcd_pair {q₀ q₁ : ℕ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {p : ℕ} (hp : p.Prime) :
    padicValNat p (wgcd ![q₀, q₁] ![a, b]) =
      min (padicValNat p a.natAbs / q₀) (padicValNat p b.natAbs / q₁) := by
  have hw : ∀ i : Fin 2, 0 < ![q₀, q₁] i := Fin.forall_fin_two.mpr ⟨hq₀, hq₁⟩
  have hne : ∀ i : Fin 2, (![a.natAbs, b.natAbs] i) ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨Int.natAbs_ne_zero.mpr ha, Int.natAbs_ne_zero.mpr hb⟩
  rw [wgcd_def, pair_natAbs_eq, Nat.padicValNat_wgcd_of_ne_zero hw hne p hp]
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Exact $p$-adic valuation criterion for right multiple-subtraction invariance: when
`0 < q₀ ≤ q₁` and `x₀, x₁, x₁ - k * x₀` are all nonzero,
`wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - k * x₀, x₁]` if and only if for every prime `p`,
`\min(\lfloor v_p(x_0) / q_0 \rfloor, \lfloor v_p(x_1) / q_1 \rfloor)` equals
`\min(\lfloor v_p(x_1 - k x_0) / q_0 \rfloor, \lfloor v_p(x_1) / q_1 \rfloor)`. -/
theorem wgcd_pair_sub_mul_right_iff_padicValNat {q₀ q₁ : ℕ} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {x₀ x₁ k : ℤ} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) (hsub : x₁ - k * x₀ ≠ 0) :
    wgcd ![q₀, q₁] ![x₀, x₁] = wgcd ![q₀, q₁] ![x₁ - k * x₀, x₁] ↔
      ∀ p : ℕ, p.Prime →
        min (padicValNat p x₀.natAbs / q₀) (padicValNat p x₁.natAbs / q₁) =
          min (padicValNat p (x₁ - k * x₀).natAbs / q₀) (padicValNat p x₁.natAbs / q₁) := by
  have hq₁ : 0 < q₁ := lt_of_lt_of_le hq₀ hq
  have hw : ∀ i : Fin 2, 0 < ![q₀, q₁] i := Fin.forall_fin_two.mpr ⟨hq₀, hq₁⟩
  have hg₁ : wgcd ![q₀, q₁] ![x₀, x₁] ≠ 0 :=
    (wgcd_pos_of_ne_zero hw (Function.ne_iff.mpr ⟨0, hx₀⟩)).ne'
  have hg₂ : wgcd ![q₀, q₁] ![x₁ - k * x₀, x₁] ≠ 0 :=
    (wgcd_pos_of_ne_zero hw (Function.ne_iff.mpr ⟨0, hsub⟩)).ne'
  refine ⟨?_, fun h ↦ Nat.eq_of_factorization_eq hg₁ hg₂ fun p ↦ ?_⟩
  · rintro heq p hp
    rw [← padicValNat_wgcd_pair hq₀ hq₁ hx₀ hx₁ hp,
      ← padicValNat_wgcd_pair hq₀ hq₁ hsub hx₁ hp, heq]
  · by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        ← Nat.padicValNat_def, ← Nat.padicValNat_def,
        padicValNat_wgcd_pair hq₀ hq₁ hx₀ hx₁ hp,
        padicValNat_wgcd_pair hq₀ hq₁ hsub hx₁ hp]
      exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]

end SignAndEuclidean

/-! ### Leading-GCD Replacement, Suffix-GCD Chains, and Weight Sorting on Integers -/

section SuffixChains

private theorem int_finset_gcd_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    s.gcd (fun i ↦ (f i : ℤ)) = Nat.cast (s.gcd f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ha ih =>
    let g : ℕ := s.gcd f
    have hcoe : (Int.gcd (f a : ℤ) (g : ℤ) : ℤ) = GCDMonoid.gcd (f a : ℤ) (g : ℤ) :=
      Int.coe_gcd (f a : ℤ) (g : ℤ)
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    change GCDMonoid.gcd (f a : ℤ) (g : ℤ) = Nat.cast (Nat.gcd (f a) g)
    rw [← hcoe, Int.gcd_natCast_natCast]

/-- Replacing the leading coordinate `x 0` by `\mathrm{gcd}(x_0, x_1, \dots, x_n)` preserves
`PaperLib.Int.wgcd` whenever `w` is monotone. -/
theorem wgcd_update_zero_gcd {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Monotone w)
    (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd w (Function.update x 0 (Finset.univ.gcd (fun i ↦ (x i).natAbs) : ℤ)) := by
  rw [int_finset_gcd_natAbs]
  set G := Finset.univ.gcd (fun i : Fin (n + 1) ↦ (x i).natAbs)
  set x' := Function.update x 0 (G : ℤ)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.ofNat_dvd, natCast_dvd_wgcd_iff]
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · dsimp only [x']
      rw [Function.update_self, ← Nat.cast_pow, Int.ofNat_dvd]
      refine Finset.dvd_gcd fun j _ ↦ ?_
      rw [← Int.ofNat_dvd_left, Nat.cast_pow]
      exact (pow_dvd_pow _ (hw (Fin.zero_le j))).trans (pow_dvd_wgcd w x j)
    · dsimp only [x']
      rw [Function.update_of_ne hi]
      exact pow_dvd_wgcd w x i
  · rw [← Int.ofNat_dvd, natCast_dvd_wgcd_iff]
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · have h0 := pow_dvd_wgcd w x' 0
      dsimp only [x'] at h0
      rw [Function.update_self, ← Nat.cast_pow, Int.ofNat_dvd] at h0
      rw [← Nat.cast_pow, Int.ofNat_dvd_left]
      exact h0.trans (Finset.gcd_dvd (Finset.mem_univ 0))
    · have hi' := pow_dvd_wgcd w x' i
      dsimp only [x'] at hi'
      rwa [Function.update_of_ne hi] at hi'

/-- The suffix-$\mathrm{gcd}$ tuple of `x : Fin (n + 1) → ℤ`, defined by
`\mathrm{gcd}(x_i, x_{i+1}, \dots, x_n)` for `i < n` and `x_n` at the last index `n`. -/
@[expose]
def suffixGcd {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  if i.val < n then
    ((Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd (fun j ↦ (x j).natAbs) : ℤ)
  else x i

/-- Equational definition of `PaperLib.Int.suffixGcd`. -/
theorem suffixGcd_def {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    suffixGcd x i =
      if i.val < n then
        ((Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd (fun j ↦ (x j).natAbs) : ℤ)
      else x i :=
  rfl

/-- At `Fin.last n`, `PaperLib.Int.suffixGcd x` evaluates to `x (Fin.last n)`. -/
@[simp]
theorem suffixGcd_last {n : ℕ} (x : Fin (n + 1) → ℤ) :
    suffixGcd x (Fin.last n) = x (Fin.last n) := by
  rw [suffixGcd_def]
  split_ifs with h
  · exact absurd h (lt_irrefl n)
  · rfl

/-- For `i.val < n`, `PaperLib.Int.suffixGcd x i` is the integer cast of the suffix $\mathrm{gcd}$
of `(x j).natAbs` over `i ≤ j`. -/
theorem suffixGcd_of_lt {n : ℕ} (x : Fin (n + 1) → ℤ) {i : Fin (n + 1)} (hi : i.val < n) :
    suffixGcd x i =
      ((Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd (fun j ↦ (x j).natAbs) : ℤ) := by
  rw [suffixGcd_def, ite_eq_left hi]

/-- For `i.val < n`, `PaperLib.Int.suffixGcd x i` is nonnegative. -/
theorem suffixGcd_nonneg_of_lt {n : ℕ} (x : Fin (n + 1) → ℤ) {i : Fin (n + 1)} (hi : i.val < n) :
    0 ≤ suffixGcd x i := by
  rw [suffixGcd_of_lt x hi, int_finset_gcd_natAbs]
  exact Int.natCast_nonneg _

/-- Divisibility along `PaperLib.Int.suffixGcd`: if `i ≤ j`, then
`suffixGcd x i ∣ suffixGcd x j`. -/
theorem suffixGcd_dvd_of_le {n : ℕ} (x : Fin (n + 1) → ℤ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    suffixGcd x i ∣ suffixGcd x j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_rfl
  · have hi : i.val < n := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j.isLt)
    rw [suffixGcd_of_lt x hi, int_finset_gcd_natAbs, suffixGcd_def]
    split_ifs with hj
    · rw [int_finset_gcd_natAbs, Int.ofNat_dvd]
      refine Finset.dvd_gcd fun k hk ↦ Finset.gcd_dvd ?_
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, hij.trans hk.2⟩
    · rw [Int.ofNat_dvd_left]
      exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)

private theorem finset_gcd_succ {n : ℕ} (f : Fin (n + 2) → ℕ) (i : Fin (n + 1)) :
    (Finset.univ.filter (fun j : Fin (n + 2) ↦ i.succ ≤ j)).gcd f =
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ i ≤ k)).gcd (f ∘ Fin.succ) := by
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun k hk ↦ ?_) (Finset.dvd_gcd fun j hj ↦ ?_)
  · rw [Finset.mem_filter] at hk
    exact Finset.gcd_dvd
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mpr hk.2⟩)
  · rw [Finset.mem_filter] at hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact absurd hj.2 (Fin.not_le.mpr (Fin.succ_pos i))
    · exact Finset.gcd_dvd
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, Fin.succ_le_succ_iff.mp hj.2⟩)

private theorem suffixGcd_succ {n : ℕ} (x : Fin (n + 2) → ℤ) (i : Fin (n + 1)) :
    suffixGcd x i.succ = suffixGcd (x ∘ Fin.succ) i := by
  have hlt : i.succ.val < n + 1 ↔ i.val < n := Nat.succ_lt_succ_iff
  simp only [suffixGcd_def, hlt]
  split_ifs
  · rw [int_finset_gcd_natAbs, int_finset_gcd_natAbs, finset_gcd_succ]
    rfl
  · rfl

/-- Suffix-$\mathrm{gcd}$ reduction for `PaperLib.Int.wgcd`: whenever `w` is monotone,
`wgcd w x = wgcd w (suffixGcd x)`. -/
theorem wgcd_suffixGcd {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Monotone w) (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd w (suffixGcd x) := by
  induction n with
  | zero =>
    have hx : suffixGcd x = x := by
      ext i
      rw [Fin.fin_one_eq_zero i]
      exact suffixGcd_last x
    rw [hx]
  | succ n ih =>
    have hupd := wgcd_update_zero_gcd hw x
    rw [int_finset_gcd_natAbs] at hupd
    rw [hupd]
    set G := Finset.univ.gcd (fun i : Fin (n + 2) ↦ (x i).natAbs)
    set x' := Function.update x 0 (G : ℤ)
    rw [wgcd_eq_pair_zero w x']
    have hx'0 : x' 0 = (G : ℤ) := Function.update_self 0 (G : ℤ) x
    have hx's : x' ∘ Fin.succ = x ∘ Fin.succ := by
      ext i
      exact Function.update_of_ne (Fin.succ_ne_zero i) (G : ℤ) x
    have hs0 : suffixGcd x 0 = (G : ℤ) := by
      rw [suffixGcd_of_lt x (Nat.zero_lt_succ n), int_finset_gcd_natAbs]
      congr 2
      ext j
      simp
    have hss : suffixGcd x ∘ Fin.succ = suffixGcd (x ∘ Fin.succ) := by
      ext i
      exact suffixGcd_succ x i
    have hws : Monotone (w ∘ Fin.succ) := hw.comp Fin.strictMono_succ.monotone
    rw [hx'0, hx's, ih hws (x ∘ Fin.succ), ← hss, ← hs0, ← wgcd_eq_pair_zero w (suffixGcd x)]

/-- When the last coordinate `x (Fin.last n)` is positive, every coordinate of
`PaperLib.Int.suffixGcd x` is positive. -/
theorem suffixGcd_pos {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : 0 < x (Fin.last n))
    (i : Fin (n + 1)) : 0 < suffixGcd x i := by
  have hi_dvd : suffixGcd x i ∣ x (Fin.last n) := by
    simpa only [suffixGcd_last] using suffixGcd_dvd_of_le x (Fin.le_last i)
  have hi_ne : suffixGcd x i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hi_dvd
    exact hx.ne' hi_dvd
  by_cases hi : i.val < n
  · exact lt_of_le_of_ne (suffixGcd_nonneg_of_lt x hi) hi_ne.symm
  · have hi_last : i = Fin.last n :=
      Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
    rwa [hi_last, suffixGcd_last]

/-- When the last coordinate `x (Fin.last n)` is positive, `PaperLib.Int.suffixGcd x` is
monotone. -/
theorem monotone_suffixGcd {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : 0 < x (Fin.last n)) :
    Monotone (suffixGcd x) := fun _ j hij ↦
  Int.le_of_dvd (suffixGcd_pos hx j) (suffixGcd_dvd_of_le x hij)

/-- The absolute suffix-$\mathrm{gcd}$ tuple of `x : Fin (n + 1) → ℤ`, defined at every index `i`
by `\mathrm{gcd}(x_i, x_{i+1}, \dots, x_n) ∈ \mathbb{Z}_{\ge 0}` (taking `|x_n|` at `i = n`). -/
@[expose]
def absSuffixGcd {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) : ℤ :=
  ((Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd (fun j ↦ (x j).natAbs) : ℤ)

/-- Equational definition of `PaperLib.Int.absSuffixGcd`. -/
theorem absSuffixGcd_def {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    absSuffixGcd x i =
      ((Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd (fun j ↦ (x j).natAbs) : ℤ) :=
  rfl

private theorem filter_last_le_eq (n : ℕ) :
    Finset.univ.filter (fun j : Fin (n + 1) ↦ Fin.last n ≤ j) = {Fin.last n} := by
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ le_antisymm (Fin.le_last j) h, fun h ↦ ⟨Finset.mem_univ j, h ▸ le_rfl⟩⟩

/-- At `Fin.last n`, `PaperLib.Int.absSuffixGcd x` evaluates to `|x (Fin.last n)|`. -/
@[simp]
theorem absSuffixGcd_last {n : ℕ} (x : Fin (n + 1) → ℤ) :
    absSuffixGcd x (Fin.last n) = |x (Fin.last n)| := by
  rw [absSuffixGcd_def, int_finset_gcd_natAbs, filter_last_le_eq, Finset.gcd_singleton]
  simp

/-- Every coordinate of `PaperLib.Int.absSuffixGcd x` is nonnegative. -/
theorem absSuffixGcd_nonneg {n : ℕ} (x : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    0 ≤ absSuffixGcd x i := by
  rw [absSuffixGcd_def, int_finset_gcd_natAbs]
  exact Int.natCast_nonneg _

/-- Divisibility along `PaperLib.Int.absSuffixGcd`: if `i ≤ j`, then
`absSuffixGcd x i ∣ absSuffixGcd x j`. -/
theorem absSuffixGcd_dvd_of_le {n : ℕ} (x : Fin (n + 1) → ℤ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    absSuffixGcd x i ∣ absSuffixGcd x j := by
  rw [absSuffixGcd_def, absSuffixGcd_def, int_finset_gcd_natAbs, int_finset_gcd_natAbs,
    Int.ofNat_dvd]
  refine Finset.dvd_gcd fun k hk ↦ Finset.gcd_dvd ?_
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨Finset.mem_univ k, hij.trans hk.2⟩

private theorem absSuffixGcd_eq_suffixGcd_update {n : ℕ} (x : Fin (n + 1) → ℤ) :
    absSuffixGcd x = suffixGcd (Function.update x (Fin.last n) |x (Fin.last n)|) := by
  ext i
  set x' := Function.update x (Fin.last n) |x (Fin.last n)|
  have hnat : ∀ j, (x' j).natAbs = (x j).natAbs := fun j ↦ by
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [x', Function.update_self, Int.natAbs_abs]
    · simp only [x', Function.update_of_ne hj]
  by_cases hi : i.val < n
  · rw [absSuffixGcd_def, suffixGcd_of_lt x' hi, int_finset_gcd_natAbs, int_finset_gcd_natAbs]
    congr 1
    exact Finset.gcd_congr rfl fun j _ ↦ (hnat j).symm
  · have hi_last : i = Fin.last n :=
      Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
    subst hi_last
    rw [absSuffixGcd_last, suffixGcd_last]
    exact (Function.update_self (Fin.last n) |x (Fin.last n)| x).symm

/-- Absolute suffix-$\mathrm{gcd}$ reduction for `PaperLib.Int.wgcd`: whenever `w` is monotone,
`wgcd w x = wgcd w (absSuffixGcd x)`. -/
theorem wgcd_absSuffixGcd {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Monotone w)
    (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd w (absSuffixGcd x) := by
  set x' := Function.update x (Fin.last n) |x (Fin.last n)|
  have hwgcd : wgcd w x = wgcd w x' := by
    rw [wgcd_def, wgcd_def]
    congr 1
    ext j
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [x', Function.update_self, Int.natAbs_abs]
    · simp only [x', Function.update_of_ne hj]
  rw [hwgcd, wgcd_suffixGcd hw x', ← absSuffixGcd_eq_suffixGcd_update]

/-- Whenever `x (Fin.last n)` is nonzero, every coordinate of `PaperLib.Int.absSuffixGcd x` is
positive. -/
theorem absSuffixGcd_pos {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : x (Fin.last n) ≠ 0)
    (i : Fin (n + 1)) : 0 < absSuffixGcd x i := by
  rw [absSuffixGcd_eq_suffixGcd_update]
  refine suffixGcd_pos ?_ i
  rw [Function.update_self]
  exact abs_pos.mpr hx

/-- Whenever `x (Fin.last n)` is nonzero, `PaperLib.Int.absSuffixGcd x` is monotone. -/
theorem monotone_absSuffixGcd {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : x (Fin.last n) ≠ 0) :
    Monotone (absSuffixGcd x) := by
  rw [absSuffixGcd_eq_suffixGcd_update]
  refine monotone_suffixGcd ?_
  rw [Function.update_self]
  exact abs_pos.mpr hx

/-- Arbitrary-weight suffix-$\mathrm{gcd}$ reduction on `ℤ`: sorting `w` by `Tuple.sort w` and
applying `PaperLib.Int.suffixGcd` preserves `PaperLib.Int.wgcd`. -/
theorem wgcd_sort_suffixGcd {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd (w ∘ Tuple.sort w) (suffixGcd (x ∘ Tuple.sort w)) := by
  rw [← wgcd_comp_equiv (Tuple.sort w) w x]
  exact wgcd_suffixGcd (Tuple.monotone_sort w) (x ∘ Tuple.sort w)

/-- Arbitrary-weight absolute suffix-$\mathrm{gcd}$ reduction on `ℤ`: sorting `w` by
`Tuple.sort w` and applying `PaperLib.Int.absSuffixGcd` preserves `PaperLib.Int.wgcd`. -/
theorem wgcd_sort_absSuffixGcd {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℤ) :
    wgcd w x = wgcd (w ∘ Tuple.sort w) (absSuffixGcd (x ∘ Tuple.sort w)) := by
  rw [← wgcd_comp_equiv (Tuple.sort w) w x]
  exact wgcd_absSuffixGcd (Tuple.monotone_sort w) (x ∘ Tuple.sort w)

end SuffixChains

end Int

/-! ### Suffix-GCD Chains and Weight Sorting on Natural Numbers -/

namespace Nat

section SuffixChains

/-- The suffix-$\mathrm{gcd}$ tuple of `x : Fin (n + 1) → ℕ`, defined at index `i` by
`\mathrm{gcd}(x_i, x_{i+1}, \dots, x_n)`. -/
@[expose]
def suffixGcd {n : ℕ} (x : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd x

/-- Equational definition of `PaperLib.Nat.suffixGcd`. -/
theorem suffixGcd_def {n : ℕ} (x : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    suffixGcd x i = (Finset.univ.filter (fun j : Fin (n + 1) ↦ i ≤ j)).gcd x :=
  rfl

/-- At `Fin.last n`, `PaperLib.Nat.suffixGcd x` evaluates to `x (Fin.last n)`. -/
@[simp]
theorem suffixGcd_last {n : ℕ} (x : Fin (n + 1) → ℕ) :
    suffixGcd x (Fin.last n) = x (Fin.last n) := by
  rw [suffixGcd_def, Int.filter_last_le_eq, Finset.gcd_singleton]
  simp

/-- Divisibility along `PaperLib.Nat.suffixGcd`: if `i ≤ j`, then
`suffixGcd x i ∣ suffixGcd x j`. -/
theorem suffixGcd_dvd_of_le {n : ℕ} (x : Fin (n + 1) → ℕ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    suffixGcd x i ∣ suffixGcd x j := by
  rw [suffixGcd_def, suffixGcd_def]
  refine Finset.dvd_gcd fun k hk ↦ Finset.gcd_dvd ?_
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨Finset.mem_univ k, hij.trans hk.2⟩

/-- Suffix-$\mathrm{gcd}$ reduction for `PaperLib.Nat.wgcd`: whenever `w` is monotone,
`wgcd w x = wgcd w (suffixGcd x)`. -/
theorem wgcd_suffixGcd {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : Monotone w) (x : Fin (n + 1) → ℕ) :
    wgcd w x = wgcd w (suffixGcd x) := by
  rw [← Int.wgcd_natCast w x, ← Int.wgcd_natCast w (suffixGcd x)]
  rw [Int.wgcd_absSuffixGcd hw (fun i ↦ (x i : ℤ))]
  congr 1
  ext i
  rw [Int.absSuffixGcd_def, suffixGcd_def]
  exact Int.int_finset_gcd_natAbs _ x

/-- When the last coordinate `x (Fin.last n)` is positive, every coordinate of
`PaperLib.Nat.suffixGcd x` is positive. -/
theorem suffixGcd_pos {n : ℕ} {x : Fin (n + 1) → ℕ} (hx : 0 < x (Fin.last n))
    (i : Fin (n + 1)) : 0 < suffixGcd x i := by
  have hi_dvd : suffixGcd x i ∣ x (Fin.last n) := by
    simpa only [suffixGcd_last] using suffixGcd_dvd_of_le x (Fin.le_last i)
  exact Nat.pos_of_ne_zero fun h0 ↦ hx.ne' (zero_dvd_iff.mp (h0 ▸ hi_dvd))

/-- When the last coordinate `x (Fin.last n)` is positive, `PaperLib.Nat.suffixGcd x` is
monotone. -/
theorem monotone_suffixGcd {n : ℕ} {x : Fin (n + 1) → ℕ} (hx : 0 < x (Fin.last n)) :
    Monotone (suffixGcd x) := fun _ j hij ↦
  Nat.le_of_dvd (suffixGcd_pos hx j) (suffixGcd_dvd_of_le x hij)

/-- Arbitrary-weight suffix-$\mathrm{gcd}$ reduction on `ℕ`: sorting `w` by `Tuple.sort w` and
applying `PaperLib.Nat.suffixGcd` preserves `PaperLib.Nat.wgcd`. -/
theorem wgcd_sort_suffixGcd {n : ℕ} (w : Fin (n + 1) → ℕ) (x : Fin (n + 1) → ℕ) :
    wgcd w x = wgcd (w ∘ Tuple.sort w) (suffixGcd (x ∘ Tuple.sort w)) := by
  rw [← wgcd_comp_equiv (Tuple.sort w) w x]
  exact wgcd_suffixGcd (Tuple.monotone_sort w) (x ∘ Tuple.sort w)

end SuffixChains

end Nat

/-! ### Concrete Reduction and Sharpness Witnesses -/

namespace Int

/- Counterexample showing that the outer `\mathrm{gcd}` cannot be omitted in right-hand
weighted Euclidean reduction: for weights `(1, 2)` and `8 = 2 * 3 + 2`
(with `\mathrm{gcd}(2, 8) = 2`), `wgcd ![1, 2] ![3, 8] = 1` whereas
`wgcd ![1, 2] ![2, 8] = 2`. -/
example :
    wgcd ![1, 2] ![3, 8] = 1 ∧ wgcd ![1, 2] ![2, 8] = 2 := by
  decide

/- Sharpness witness for `PaperLib.Int.monotone_suffixGcd`: when the last entry is negative,
`suffixGcd ![2, -2]` is not monotone. -/
example :
    ¬ Monotone (suffixGcd ![2, -2]) := by
  intro h
  have hle : suffixGcd ![2, -2] 0 ≤ suffixGcd ![2, -2] 1 := h (by decide : (0 : Fin 2) ≤ 1)
  have hval : ¬ (suffixGcd ![2, -2] 0 ≤ suffixGcd ![2, -2] 1) := by decide
  exact hval hle

/- Sharpness witness for `PaperLib.Int.monotone_suffixGcd`: when the last entry is zero,
`suffixGcd ![2, 0]` is not monotone. -/
example :
    ¬ Monotone (suffixGcd ![2, 0]) := by
  intro h
  have hle : suffixGcd ![2, 0] 0 ≤ suffixGcd ![2, 0] 1 := h (by decide : (0 : Fin 2) ≤ 1)
  have hval : ¬ (suffixGcd ![2, 0] 0 ≤ suffixGcd ![2, 0] 1) := by decide
  exact hval hle

/- Concrete three-variable reduction example on `ℤ`: sorting weights `![3, 1, 2]` and taking
`PaperLib.Int.suffixGcd` preserves the weighted GCD `2` of `![24, 12, 36]`. -/
example :
    wgcd ![3, 1, 2] ![24, 12, 36] = 2 ∧
      wgcd (![3, 1, 2] ∘ Tuple.sort ![3, 1, 2])
        (suffixGcd (![24, 12, 36] ∘ Tuple.sort ![3, 1, 2])) = 2 := by
  refine ⟨by decide, ?_⟩
  rw [← wgcd_sort_suffixGcd]
  decide

end Int

end PaperLib
