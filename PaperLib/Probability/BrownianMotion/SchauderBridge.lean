/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.LevyCiesielski

/-!
# Schauder-Basis Brownian Bridge on the Real Line

This module develops the real-line dyadic Schauder-basis Brownian bridge expansion and bridges
it directly to the `C(unitInterval, ℝ)` Lévy–Ciesielski construction in
`PaperLib.Probability.BrownianMotion.LevyCiesielski`. All results are proved under standard Lean
axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dyadicOverlap`: length of `[0, x] ∩ [k * 2⁻ʳ, (k + 1) * 2⁻ʳ]`
  for `x ≥ 0`.
* `PaperLib.ProbabilityTheory.dyadicTent`: unnormalized dyadic Schauder tent on `ℝ` defined by
  `dyadicOverlap (r + 1) (2 * k) x - dyadicOverlap (r + 1) (2 * k + 1) x`.
* `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm`: scale-`r` Schauder bridge term
  `√(2 ^ r) * ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k)`.
* `PaperLib.ProbabilityTheory.levyCiesielskiPartialSum`: finite truncation over `r < L` of
  `levyCiesielskiLevelTerm`.
* `PaperLib.ProbabilityTheory.levyCiesielskiBridge`: multiscale series
  `∑' r : ℕ, levyCiesielskiLevelTerm Z r x`.

## Main results

* `PaperLib.ProbabilityTheory.dyadicOverlap_of_le_left`,
  `PaperLib.ProbabilityTheory.dyadicOverlap_of_mem_Icc`,
  `PaperLib.ProbabilityTheory.dyadicOverlap_of_right_le`,
  `PaperLib.ProbabilityTheory.dyadicOverlap_nonneg`,
  `PaperLib.ProbabilityTheory.dyadicOverlap_le`,
  `PaperLib.ProbabilityTheory.continuous_dyadicOverlap`,
  `PaperLib.ProbabilityTheory.measurable_dyadicOverlap`: piecewise formulas, bounds, and
  regularity of dyadic overlaps.
* `PaperLib.ProbabilityTheory.dyadicTent_eq_zero_of_le_left`,
  `PaperLib.ProbabilityTheory.dyadicTent_eq_zero_of_right_le`,
  `PaperLib.ProbabilityTheory.dyadicTent_eq_zero_of_notMem_Ioo`,
  `PaperLib.ProbabilityTheory.dyadicTent_eq_zero_of_floor_ne`,
  `PaperLib.ProbabilityTheory.dyadicTent_of_mem_left`,
  `PaperLib.ProbabilityTheory.dyadicTent_of_mem_right`,
  `PaperLib.ProbabilityTheory.dyadicTent_midpoint`,
  `PaperLib.ProbabilityTheory.dyadicTent_nonneg`,
  `PaperLib.ProbabilityTheory.dyadicTent_le`,
  `PaperLib.ProbabilityTheory.abs_dyadicTent_le`,
  `PaperLib.ProbabilityTheory.dyadicTent_apply_zero`,
  `PaperLib.ProbabilityTheory.dyadicTent_apply_one`,
  `PaperLib.ProbabilityTheory.continuous_dyadicTent`,
  `PaperLib.ProbabilityTheory.measurable_dyadicTent`,
  `PaperLib.ProbabilityTheory.sqrt_two_pow_mul_dyadicTent_eq_schauderTent`: support, dyadic floor
  localization, piecewise shape, endpoint vanishing, regularity, and bridge to
  `ProbabilityTheory.schauderTent`.
* `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm_eq_schauderLevelSum`,
  `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm_apply_zero`,
  `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm_apply_one`,
  `PaperLib.ProbabilityTheory.continuous_levyCiesielskiLevelTerm`,
  `PaperLib.ProbabilityTheory.measurable_levyCiesielskiLevelTerm`,
  `PaperLib.ProbabilityTheory.abs_levyCiesielskiLevelTerm_le_of_forall`: level-sum bridge,
  endpoint vanishing, regularity, and disjoint-support bound.
* `PaperLib.ProbabilityTheory.levyCiesielskiPartialSum_apply_zero`,
  `PaperLib.ProbabilityTheory.levyCiesielskiPartialSum_apply_one`,
  `PaperLib.ProbabilityTheory.continuous_levyCiesielskiPartialSum`,
  `PaperLib.ProbabilityTheory.measurable_levyCiesielskiPartialSum`: endpoint vanishing and
  regularity of partial sums.
* `PaperLib.ProbabilityTheory.levyCiesielskiBridge_apply_zero`,
  `PaperLib.ProbabilityTheory.levyCiesielskiBridge_apply_one`,
  `PaperLib.ProbabilityTheory.levyCiesielskiBridge_eq_levyCiesielskiPath_of_summable`: endpoint
  vanishing and path identification with `ProbabilityTheory.levyCiesielskiPath`.

## References

* Z. Ciesielski (1961), *Hölder conditions for realizations of Gaussian processes*, Trans. Amer.
  Math. Soc. 99(3), 403–413, DOI:10.1090/s0002-9947-1961-0132591-2.
* I. Karatzas and S. E. Shreve (1998), *Brownian Motion and Stochastic Calculus*, 2nd ed., GTM 113,
  Springer, DOI:10.1007/978-1-4612-0949-2.
* D. Revuz and M. Yor (1999), *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren
  math. Wiss. 293, Springer, DOI:10.1007/978-3-662-06400-9.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Dyadic interval overlaps -/

section DyadicOverlap

/-- Length of the overlap `[0, x] ∩ [k * 2⁻ʳ, (k + 1) * 2⁻ʳ]` for `x ≥ 0`, given by
`max 0 (min x ((k + 1) * 2⁻ʳ) - k * 2⁻ʳ)`. -/
noncomputable def dyadicOverlap (r k : ℕ) (x : ℝ) : ℝ :=
  max 0 (min x (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r) - (k : ℝ) * (2 : ℝ)⁻¹ ^ r)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.dyadicOverlap`. -/
theorem dyadicOverlap_def (r k : ℕ) :
    dyadicOverlap r k =
      fun x : ℝ ↦ max 0 (min x (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r) - (k : ℝ) * (2 : ℝ)⁻¹ ^ r) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.dyadicOverlap`. -/
@[grind =]
theorem dyadicOverlap_apply (r k : ℕ) (x : ℝ) :
    dyadicOverlap r k x =
      max 0 (min x (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r) - (k : ℝ) * (2 : ℝ)⁻¹ ^ r) := by
  rfl

/-- Below the left endpoint `k * 2⁻ʳ`, `dyadicOverlap r k x = 0`. -/
theorem dyadicOverlap_of_le_left {r k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ r) :
    dyadicOverlap r k x = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
  rw [dyadicOverlap_apply, min_eq_left (hx.trans (by linarith)), max_eq_left (by linarith)]

/-- Inside the dyadic cell `[k * 2⁻ʳ, (k + 1) * 2⁻ʳ]`, `dyadicOverlap r k x = x - k * 2⁻ʳ`. -/
theorem dyadicOverlap_of_mem_Icc {r k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ)⁻¹ ^ r) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r)) :
    dyadicOverlap r k x = x - (k : ℝ) * (2 : ℝ)⁻¹ ^ r := by
  rw [dyadicOverlap_apply, min_eq_left hx.2, max_eq_right (sub_nonneg.mpr hx.1)]

/-- Above the right endpoint `(k + 1) * 2⁻ʳ`, `dyadicOverlap r k x = 2⁻ʳ`. -/
theorem dyadicOverlap_of_right_le {r k : ℕ} {x : ℝ}
    (hx : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r ≤ x) :
    dyadicOverlap r k x = (2 : ℝ)⁻¹ ^ r := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r := by positivity
  rw [dyadicOverlap_apply, min_eq_right hx, show ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r -
    (k : ℝ) * (2 : ℝ)⁻¹ ^ r = (2 : ℝ)⁻¹ ^ r by ring, max_eq_right hpow]

/-- Every dyadic interval overlap is nonnegative on `ℝ`. -/
theorem dyadicOverlap_nonneg (r k : ℕ) (x : ℝ) : 0 ≤ dyadicOverlap r k x := by
  rw [dyadicOverlap_apply]; exact le_max_left _ _

/-- Every dyadic interval overlap is bounded above by the cell width `2⁻ʳ`. -/
theorem dyadicOverlap_le (r k : ℕ) (x : ℝ) : dyadicOverlap r k x ≤ (2 : ℝ)⁻¹ ^ r := by
  rw [dyadicOverlap_apply]
  refine max_le (by positivity) ?_
  linarith [min_le_right x (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r)]

/-- Continuity of `dyadicOverlap r k` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_dyadicOverlap (r k : ℕ) : Continuous (dyadicOverlap r k) := by
  rw [dyadicOverlap_def]; fun_prop

/-- Borel measurability of `dyadicOverlap r k` on `ℝ`. -/
@[fun_prop]
theorem measurable_dyadicOverlap (r k : ℕ) : Measurable (dyadicOverlap r k) :=
  (continuous_dyadicOverlap r k).measurable

end DyadicOverlap

/-! ### Dyadic Schauder tents on `ℝ` -/

section DyadicTent

/-- Unnormalized dyadic Schauder tent function at scale `r` and cell `k` on `ℝ`, given by
`dyadicOverlap (r + 1) (2 * k) x - dyadicOverlap (r + 1) (2 * k + 1) x`. -/
noncomputable def dyadicTent (r k : ℕ) (x : ℝ) : ℝ :=
  dyadicOverlap (r + 1) (2 * k) x - dyadicOverlap (r + 1) (2 * k + 1) x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.dyadicTent`. -/
theorem dyadicTent_def (r k : ℕ) :
    dyadicTent r k =
      fun x : ℝ ↦ dyadicOverlap (r + 1) (2 * k) x - dyadicOverlap (r + 1) (2 * k + 1) x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.dyadicTent`. -/
@[grind =]
theorem dyadicTent_apply (r k : ℕ) (x : ℝ) :
    dyadicTent r k x = dyadicOverlap (r + 1) (2 * k) x - dyadicOverlap (r + 1) (2 * k + 1) x := by
  rfl

private lemma two_mul_inv_two_pow_succ (r : ℕ) :
    2 * (2 : ℝ)⁻¹ ^ (r + 1) = (2 : ℝ)⁻¹ ^ r := by
  rw [pow_succ]; ring

/-- Below the left endpoint `k * 2⁻ʳ`, `dyadicTent r k x = 0`. -/
theorem dyadicTent_eq_zero_of_le_left {r k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ r) :
    dyadicTent r k x = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
  have hx1 : x ≤ ((2 * k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    push_cast; rw [mul_assoc, mul_left_comm 2 (k : ℝ), two_mul_inv_two_pow_succ]; exact hx
  have hx2 : x ≤ ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    push_cast
    calc
      x ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ r := hx
      _ = (2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ (r + 1) := by rw [← two_mul_inv_two_pow_succ r]; ring
      _ ≤ (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) := by linarith
  rw [dyadicTent_apply, dyadicOverlap_of_le_left hx1, dyadicOverlap_of_le_left hx2, sub_zero]

/-- Above the right endpoint `(k + 1) * 2⁻ʳ`, `dyadicTent r k x = 0`. -/
theorem dyadicTent_eq_zero_of_right_le {r k : ℕ} {x : ℝ}
    (hx : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r ≤ x) :
    dyadicTent r k x = 0 := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
  have hx1 : (((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) ≤ x := by
    push_cast
    calc
      (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1)
          ≤ (2 * (k : ℝ) + 2) * (2 : ℝ)⁻¹ ^ (r + 1) := by linarith
      _ = ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r := by rw [← two_mul_inv_two_pow_succ r]; ring
      _ ≤ x := hx
  have hx2 : (((2 * k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) ≤ x := by
    push_cast
    calc
      (2 * (k : ℝ) + 1 + 1) * (2 : ℝ)⁻¹ ^ (r + 1)
          = ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r := by rw [← two_mul_inv_two_pow_succ r]; ring
      _ ≤ x := hx
  rw [dyadicTent_apply, dyadicOverlap_of_right_le hx1, dyadicOverlap_of_right_le hx2, sub_self]

/-- Outside the open dyadic cell `(k * 2⁻ʳ, (k + 1) * 2⁻ʳ)`, `dyadicTent r k x = 0`. -/
theorem dyadicTent_eq_zero_of_notMem_Ioo {r k : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo ((k : ℝ) * (2 : ℝ)⁻¹ ^ r) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r)) :
    dyadicTent r k x = 0 := by
  rcases le_or_gt x ((k : ℝ) * (2 : ℝ)⁻¹ ^ r) with hle | hgt
  · exact dyadicTent_eq_zero_of_le_left hle
  · exact dyadicTent_eq_zero_of_right_le (le_of_not_gt fun hlt ↦ hx ⟨hgt, hlt⟩)

/-- Whenever `⌊(2 : ℝ) ^ r * x⌋ ≠ (k : ℤ)`, `dyadicTent r k x = 0`. -/
theorem dyadicTent_eq_zero_of_floor_ne {r k : ℕ} {x : ℝ}
    (hne : ⌊(2 : ℝ) ^ r * x⌋ ≠ (k : ℤ)) :
    dyadicTent r k x = 0 := by
  refine dyadicTent_eq_zero_of_notMem_Ioo fun hx ↦ hne ?_
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hcancel : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by
    rw [inv_pow, mul_inv_cancel₀ h2r.ne']
  have hlo : ((k : ℤ) : ℝ) ≤ (2 : ℝ) ^ r * x := by
    have hm := mul_le_mul_of_nonneg_left hx.1.le h2r.le
    calc
      ((k : ℤ) : ℝ) = (k : ℝ) * ((2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r) := by rw [hcancel, mul_one]; rfl
      _ = (2 : ℝ) ^ r * ((k : ℝ) * (2 : ℝ)⁻¹ ^ r) := by ring
      _ ≤ (2 : ℝ) ^ r * x := hm
  have hhi : (2 : ℝ) ^ r * x < ((k : ℤ) : ℝ) + 1 := by
    have hm := mul_lt_mul_of_pos_left hx.2 h2r
    calc
      (2 : ℝ) ^ r * x < (2 : ℝ) ^ r * (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r) := hm
      _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r) := by ring
      _ = ((k : ℤ) : ℝ) + 1 := by rw [hcancel, mul_one]; norm_cast
  exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

/-- Rising linear branch of `dyadicTent r k` on `[k * 2⁻ʳ, (2 * k + 1) * 2⁻⁽ʳ⁺¹⁾]`. -/
theorem dyadicTent_of_mem_left {r k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) * (2 : ℝ)⁻¹ ^ r) ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1))) :
    dyadicTent r k x = x - (k : ℝ) * (2 : ℝ)⁻¹ ^ r := by
  have hk_eq : ((2 * k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) = (k : ℝ) * (2 : ℝ)⁻¹ ^ r := by
    push_cast; rw [← two_mul_inv_two_pow_succ r]; ring
  have hx1 : x ∈ Set.Icc (((2 * k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1))
      ((((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1)) := by
    refine ⟨hk_eq.symm ▸ hx.1, ?_⟩
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hx.2
  have hx2 : x ≤ ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hx.2
  rw [dyadicTent_apply, dyadicOverlap_of_mem_Icc hx1, dyadicOverlap_of_le_left hx2, hk_eq, sub_zero]

/-- Falling linear branch of `dyadicTent r k` on `[(2 * k + 1) * 2⁻⁽ʳ⁺¹⁾, (k + 1) * 2⁻ʳ]`. -/
theorem dyadicTent_of_mem_right {r k : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1))
      (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r)) :
    dyadicTent r k x = ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r - x := by
  have hk_right : (((2 * k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) =
      ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r := by
    push_cast; rw [← two_mul_inv_two_pow_succ r]; ring
  have hx1 : (((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) ≤ x := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hx.1
  have hx2 : x ∈ Set.Icc (((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1))
      ((((2 * k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1)) := by
    refine ⟨?_, hk_right.symm ▸ hx.2⟩
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hx.1
  rw [dyadicTent_apply, dyadicOverlap_of_right_le hx1, dyadicOverlap_of_mem_Icc hx2]
  push_cast
  rw [← two_mul_inv_two_pow_succ r]
  ring

/-- Midpoint peak evaluation `dyadicTent r k ((2 * k + 1) * 2⁻⁽ʳ⁺¹⁾) = 2⁻⁽ʳ⁺¹⁾`. -/
theorem dyadicTent_midpoint (r k : ℕ) :
    dyadicTent r k ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1)) = (2 : ℝ)⁻¹ ^ (r + 1) := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
  have hleft : (k : ℝ) * (2 : ℝ)⁻¹ ^ r ≤ (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    rw [← two_mul_inv_two_pow_succ r]; linarith
  rw [dyadicTent_of_mem_left ⟨hleft, le_rfl⟩, ← two_mul_inv_two_pow_succ r]
  ring

/-- Every dyadic Schauder tent function is nonnegative everywhere on `ℝ`. -/
theorem dyadicTent_nonneg (r k : ℕ) (x : ℝ) : 0 ≤ dyadicTent r k x := by
  rw [dyadicTent_apply, sub_nonneg]
  rcases le_total x ((2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1)) with hx | hx
  · have hx' : x ≤ ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hx
    rw [dyadicOverlap_of_le_left hx']
    exact dyadicOverlap_nonneg _ _ _
  · have hx' : (((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) ≤ x := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hx
    rw [dyadicOverlap_of_right_le hx']
    exact dyadicOverlap_le _ _ _

/-- Every dyadic Schauder tent function is bounded above by `2⁻⁽ʳ⁺¹⁾` on `ℝ`. -/
theorem dyadicTent_le (r k : ℕ) (x : ℝ) : dyadicTent r k x ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by
  rw [dyadicTent_apply]
  linarith [dyadicOverlap_le (r + 1) (2 * k) x, dyadicOverlap_nonneg (r + 1) (2 * k + 1) x]

/-- Uniform absolute bound `|dyadicTent r k x| ≤ 2⁻⁽ʳ⁺¹⁾` across all `x : ℝ`. -/
theorem abs_dyadicTent_le (r k : ℕ) (x : ℝ) : |dyadicTent r k x| ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by
  rw [abs_of_nonneg (dyadicTent_nonneg r k x)]
  exact dyadicTent_le r k x

/-- At `x = 0`, every dyadic tent vanishes. -/
theorem dyadicTent_apply_zero (r k : ℕ) : dyadicTent r k 0 = 0 :=
  dyadicTent_eq_zero_of_le_left (by positivity)

/-- At `x = 1`, every dyadic tent vanishes. -/
theorem dyadicTent_apply_one (r k : ℕ) : dyadicTent r k 1 = 0 := by
  have hone : (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ r = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  rcases le_or_gt (2 ^ r) k with hk | hk
  · exact dyadicTent_eq_zero_of_le_left <| hone.symm.trans_le <|
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  · exact dyadicTent_eq_zero_of_right_le <|
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) (by positivity)).trans_eq
        hone

/-- Continuity of `dyadicTent r k` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_dyadicTent (r k : ℕ) : Continuous (dyadicTent r k) := by
  rw [dyadicTent_def]; fun_prop

/-- Borel measurability of `dyadicTent r k` on `ℝ`. -/
@[fun_prop]
theorem measurable_dyadicTent (r k : ℕ) : Measurable (dyadicTent r k) :=
  (continuous_dyadicTent r k).measurable

/-- Bridging identity on `unitInterval`: scaling `dyadicTent r k (t : ℝ)` by `√(2 ^ r)` recovers
`_root_.ProbabilityTheory.schauderTent r k t`. -/
theorem sqrt_two_pow_mul_dyadicTent_eq_schauderTent (r k : ℕ) (t : unitInterval) :
    √((2 : ℝ) ^ r) * dyadicTent r k (t : ℝ) = _root_.ProbabilityTheory.schauderTent r k t := by
  rw [dyadicTent_apply, dyadicOverlap_apply, dyadicOverlap_apply,
    _root_.ProbabilityTheory.schauderTent_apply]
  have h0 : ((2 * k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) = (k : ℝ) * (2 : ℝ)⁻¹ ^ r := by
    push_cast; rw [← two_mul_inv_two_pow_succ r]; ring
  have h1 : (((2 * k : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) =
      (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    push_cast; rfl
  have h2 : ((2 * k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (r + 1) =
      (2 * (k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) := by
    push_cast; rfl
  have h3 : (((2 * k + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (r + 1) =
      ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ r := by
    push_cast; rw [← two_mul_inv_two_pow_succ r]; ring
  rw [h0, h1, h2, h3]

end DyadicTent

/-! ### Multiscale Lévy–Ciesielski bridge series -/

section BridgeSeries

/-- Single-level Lévy–Ciesielski bridge term at scale `r`:
`√(2 ^ r) * ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k)`. -/
noncomputable def levyCiesielskiLevelTerm (Z : ℕ × ℕ → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  √((2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm`. -/
theorem levyCiesielskiLevelTerm_def (Z : ℕ × ℕ → ℝ) (r : ℕ) :
    levyCiesielskiLevelTerm Z r =
      fun x : ℝ ↦ √((2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.levyCiesielskiLevelTerm`. -/
@[grind =]
theorem levyCiesielskiLevelTerm_apply (Z : ℕ × ℕ → ℝ) (r : ℕ) (x : ℝ) :
    levyCiesielskiLevelTerm Z r x =
      √((2 : ℝ) ^ r) * ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k) := by
  rfl

/-- On `unitInterval`, `levyCiesielskiLevelTerm Z r` agrees with
`_root_.ProbabilityTheory.schauderLevelSum r ω` whenever `Z (r, k) = ω (2 ^ r + k)` for all
`k < 2 ^ r`. -/
theorem levyCiesielskiLevelTerm_eq_schauderLevelSum {Z : ℕ × ℕ → ℝ} {ω : ℕ → ℝ} {r : ℕ}
    (hZ : ∀ k ∈ Finset.range (2 ^ r), Z (r, k) = ω (2 ^ r + k)) (t : unitInterval) :
    levyCiesielskiLevelTerm Z r (t : ℝ) = _root_.ProbabilityTheory.schauderLevelSum r ω t := by
  rw [levyCiesielskiLevelTerm_apply, _root_.ProbabilityTheory.schauderLevelSum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hZ k hk, ← sqrt_two_pow_mul_dyadicTent_eq_schauderTent r k t]
  ring

/-- At `x = 0`, `levyCiesielskiLevelTerm Z r 0 = 0`. -/
theorem levyCiesielskiLevelTerm_apply_zero (Z : ℕ × ℕ → ℝ) (r : ℕ) :
    levyCiesielskiLevelTerm Z r 0 = 0 := by
  simp only [levyCiesielskiLevelTerm_apply, dyadicTent_apply_zero, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- At `x = 1`, `levyCiesielskiLevelTerm Z r 1 = 0`. -/
theorem levyCiesielskiLevelTerm_apply_one (Z : ℕ × ℕ → ℝ) (r : ℕ) :
    levyCiesielskiLevelTerm Z r 1 = 0 := by
  simp only [levyCiesielskiLevelTerm_apply, dyadicTent_apply_one, zero_mul,
    Finset.sum_const_zero, mul_zero]

/-- Continuity of `levyCiesielskiLevelTerm Z r` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_levyCiesielskiLevelTerm (Z : ℕ × ℕ → ℝ) (r : ℕ) :
    Continuous (levyCiesielskiLevelTerm Z r) := by
  rw [levyCiesielskiLevelTerm_def]
  fun_prop

/-- Borel measurability of `levyCiesielskiLevelTerm Z r` on `ℝ`. -/
@[fun_prop]
theorem measurable_levyCiesielskiLevelTerm (Z : ℕ × ℕ → ℝ) (r : ℕ) :
    Measurable (levyCiesielskiLevelTerm Z r) :=
  (continuous_levyCiesielskiLevelTerm Z r).measurable

private lemma sqrt_inv_two_pow : ∀ r : ℕ, √((2 : ℝ)⁻¹ ^ r) = (√(2 : ℝ)⁻¹) ^ r
  | 0 => by simp
  | r + 1 => by rw [pow_succ, Real.sqrt_mul (by positivity), sqrt_inv_two_pow r, pow_succ]

private lemma sqrt_two_pow_mul_inv_succ (r : ℕ) :
    √((2 : ℝ) ^ r) * (2 : ℝ)⁻¹ ^ (r + 1) = (2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ r := by
  have hmul : (2 : ℝ) ^ r * ((2 : ℝ)⁻¹ ^ r * (2 : ℝ)⁻¹ ^ r) = (2 : ℝ)⁻¹ ^ r := by
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
  rw [pow_succ', mul_left_comm, ← Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ r),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r), hmul, sqrt_inv_two_pow, mul_comm]

/-- Disjoint-support uniform level bound: if `|Z (r, k)| ≤ C` for all `k < 2 ^ r` with `0 ≤ C`,
then `|levyCiesielskiLevelTerm Z r x| ≤ C * ((2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ r)` for every `x : ℝ`. -/
theorem abs_levyCiesielskiLevelTerm_le_of_forall {Z : ℕ × ℕ → ℝ} {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hZ : ∀ k ∈ Finset.range (2 ^ r), |Z (r, k)| ≤ C) (x : ℝ) :
    |levyCiesielskiLevelTerm Z r x| ≤ C * ((2 : ℝ)⁻¹ * (√(2 : ℝ)⁻¹) ^ r) := by
  rw [levyCiesielskiLevelTerm_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    ← sqrt_two_pow_mul_inv_succ r]
  by_cases hfl : ∃ k₀ ∈ Finset.range (2 ^ r), ⌊(2 : ℝ) ^ r * x⌋ = (k₀ : ℤ)
  · obtain ⟨k₀, hk₀, hfl₀⟩ := hfl
    rw [Finset.sum_eq_single k₀]
    · rw [abs_mul]
      calc
        √((2 : ℝ) ^ r) * (|dyadicTent r k₀ x| * |Z (r, k₀)|)
            ≤ √((2 : ℝ) ^ r) * ((2 : ℝ)⁻¹ ^ (r + 1) * C) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (abs_dyadicTent_le r k₀ x) (hZ k₀ hk₀) (abs_nonneg _) (by positivity))
            (Real.sqrt_nonneg _)
        _ = C * (√((2 : ℝ) ^ r) * (2 : ℝ)⁻¹ ^ (r + 1)) := by ring
    · intro k _ hkne
      have hneZ : ⌊(2 : ℝ) ^ r * x⌋ ≠ (k : ℤ) := by
        rw [hfl₀]; exact_mod_cast hkne.symm
      rw [dyadicTent_eq_zero_of_floor_ne hneZ, zero_mul]
    · exact fun hk₀_not ↦ absurd hk₀ hk₀_not
  · push Not at hfl
    have hzero : ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k x * Z (r, k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [dyadicTent_eq_zero_of_floor_ne (hfl k hk), zero_mul]
    rw [hzero, abs_zero, mul_zero]
    positivity

/-- Partial sum of the first `L` levels of the Lévy–Ciesielski Schauder bridge expansion. -/
noncomputable def levyCiesielskiPartialSum (Z : ℕ × ℕ → ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range L, levyCiesielskiLevelTerm Z r x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.levyCiesielskiPartialSum`. -/
theorem levyCiesielskiPartialSum_def (Z : ℕ × ℕ → ℝ) (L : ℕ) :
    levyCiesielskiPartialSum Z L =
      fun x : ℝ ↦ ∑ r ∈ Finset.range L, levyCiesielskiLevelTerm Z r x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.levyCiesielskiPartialSum`. -/
@[grind =]
theorem levyCiesielskiPartialSum_apply (Z : ℕ × ℕ → ℝ) (L : ℕ) (x : ℝ) :
    levyCiesielskiPartialSum Z L x = ∑ r ∈ Finset.range L, levyCiesielskiLevelTerm Z r x := by
  rfl

/-- At `x = 0`, `levyCiesielskiPartialSum Z L 0 = 0`. -/
theorem levyCiesielskiPartialSum_apply_zero (Z : ℕ × ℕ → ℝ) (L : ℕ) :
    levyCiesielskiPartialSum Z L 0 = 0 := by
  simp only [levyCiesielskiPartialSum_apply, levyCiesielskiLevelTerm_apply_zero,
    Finset.sum_const_zero]

/-- At `x = 1`, `levyCiesielskiPartialSum Z L 1 = 0`. -/
theorem levyCiesielskiPartialSum_apply_one (Z : ℕ × ℕ → ℝ) (L : ℕ) :
    levyCiesielskiPartialSum Z L 1 = 0 := by
  simp only [levyCiesielskiPartialSum_apply, levyCiesielskiLevelTerm_apply_one,
    Finset.sum_const_zero]

/-- Continuity of `levyCiesielskiPartialSum Z L` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_levyCiesielskiPartialSum (Z : ℕ × ℕ → ℝ) (L : ℕ) :
    Continuous (levyCiesielskiPartialSum Z L) := by
  rw [levyCiesielskiPartialSum_def]
  fun_prop

/-- Borel measurability of `levyCiesielskiPartialSum Z L` on `ℝ`. -/
@[fun_prop]
theorem measurable_levyCiesielskiPartialSum (Z : ℕ × ℕ → ℝ) (L : ℕ) :
    Measurable (levyCiesielskiPartialSum Z L) :=
  (continuous_levyCiesielskiPartialSum Z L).measurable

/-- Full multiscale Schauder-basis Brownian bridge series on `ℝ`:
`∑' r : ℕ, levyCiesielskiLevelTerm Z r x`. -/
noncomputable def levyCiesielskiBridge (Z : ℕ × ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' r : ℕ, levyCiesielskiLevelTerm Z r x

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.levyCiesielskiBridge`. -/
theorem levyCiesielskiBridge_def (Z : ℕ × ℕ → ℝ) :
    levyCiesielskiBridge Z = fun x : ℝ ↦ ∑' r : ℕ, levyCiesielskiLevelTerm Z r x := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.levyCiesielskiBridge`. -/
@[grind =]
theorem levyCiesielskiBridge_apply (Z : ℕ × ℕ → ℝ) (x : ℝ) :
    levyCiesielskiBridge Z x = ∑' r : ℕ, levyCiesielskiLevelTerm Z r x := by
  rfl

/-- At `x = 0`, `levyCiesielskiBridge Z 0 = 0`. -/
theorem levyCiesielskiBridge_apply_zero (Z : ℕ × ℕ → ℝ) :
    levyCiesielskiBridge Z 0 = 0 := by
  simp only [levyCiesielskiBridge_apply, levyCiesielskiLevelTerm_apply_zero, tsum_zero]

/-- At `x = 1`, `levyCiesielskiBridge Z 1 = 0`. -/
theorem levyCiesielskiBridge_apply_one (Z : ℕ × ℕ → ℝ) :
    levyCiesielskiBridge Z 1 = 0 := by
  simp only [levyCiesielskiBridge_apply, levyCiesielskiLevelTerm_apply_one, tsum_zero]

/-- Bridge identification with `_root_.ProbabilityTheory.levyCiesielskiPath`: when `ω 0 = 0`,
`Z (r, k) = ω (2 ^ r + k)` for all `r, k`, and the Schauder level norms are summable,
`levyCiesielskiBridge Z (t : ℝ)` equals `_root_.ProbabilityTheory.levyCiesielskiPath ω t` on
`unitInterval`. -/
theorem levyCiesielskiBridge_eq_levyCiesielskiPath_of_summable {Z : ℕ × ℕ → ℝ} {ω : ℕ → ℝ}
    (h0 : ω 0 = 0) (hZ : ∀ r k : ℕ, Z (r, k) = ω (2 ^ r + k))
    (hs : Summable fun r ↦ ‖_root_.ProbabilityTheory.schauderLevelSum r ω‖)
    (t : unitInterval) :
    levyCiesielskiBridge Z (t : ℝ) = _root_.ProbabilityTheory.levyCiesielskiPath ω t := by
  have hterm (r : ℕ) :
      levyCiesielskiLevelTerm Z r (t : ℝ) = _root_.ProbabilityTheory.schauderLevelSum r ω t :=
    levyCiesielskiLevelTerm_eq_schauderLevelSum (fun k _ ↦ hZ r k) t
  have hsum : Summable fun r : ℕ ↦ levyCiesielskiLevelTerm Z r (t : ℝ) := by
    refine Summable.of_norm_bounded hs fun r ↦ ?_
    rw [hterm r]
    exact ContinuousMap.norm_coe_le_norm (_root_.ProbabilityTheory.schauderLevelSum r ω) t
  have htend_bridge :
      Tendsto (fun M : ℕ ↦ ∑ r ∈ Finset.range M, levyCiesielskiLevelTerm Z r (t : ℝ)) atTop
        (𝓝 (levyCiesielskiBridge Z (t : ℝ))) := by
    rw [levyCiesielskiBridge_apply]
    exact hsum.hasSum.tendsto_sum_nat
  have htend_path := _root_.ProbabilityTheory.tendsto_levyCiesielskiPath_apply_of_summable hs t
  simp only [h0, zero_mul, zero_add] at htend_path
  have htend_path' :
      Tendsto (fun M : ℕ ↦ ∑ r ∈ Finset.range M, levyCiesielskiLevelTerm Z r (t : ℝ)) atTop
        (𝓝 (_root_.ProbabilityTheory.levyCiesielskiPath ω t)) := by
    simpa only [hterm] using htend_path
  exact tendsto_nhds_unique htend_bridge htend_path'

end BridgeSeries

end PaperLib.ProbabilityTheory

end

/-! ### Non-vacuity checks -/

section NonVacuity

open PaperLib.ProbabilityTheory

example : dyadicTent 0 0 (1 / 2) = 1 / 2 := by
  have hm := dyadicTent_midpoint 0 0
  norm_num at hm
  exact hm

example : dyadicTent 1 0 (1 / 4) = 1 / 4 := by
  have hm := dyadicTent_midpoint 1 0
  norm_num at hm
  exact hm

example (Z : ℕ × ℕ → ℝ) :
    levyCiesielskiBridge Z 0 = 0 ∧ levyCiesielskiBridge Z 1 = 0 :=
  ⟨levyCiesielskiBridge_apply_zero Z, levyCiesielskiBridge_apply_one Z⟩

example :
    levyCiesielskiBridge (fun p : ℕ × ℕ ↦ if p = (0, 0) then (1 : ℝ) else 0) (1 / 2) = 1 / 2 := by
  let Z₀ : ℕ × ℕ → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  have hm : dyadicTent 0 0 (1 / 2) = 1 / 2 := by
    have h := dyadicTent_midpoint 0 0
    norm_num at h
    exact h
  have h0 : levyCiesielskiLevelTerm Z₀ 0 (1 / 2) = 1 / 2 := by
    rw [levyCiesielskiLevelTerm_apply]
    simp only [pow_zero, Real.sqrt_one, one_mul, Finset.range_one, Finset.sum_singleton, Z₀,
      ↓reduceIte, mul_one]
    exact hm
  have hr : ∀ r : ℕ, r ≠ 0 → levyCiesielskiLevelTerm Z₀ r (1 / 2) = 0 := by
    intro r hr0
    rw [levyCiesielskiLevelTerm_apply]
    have hsum : ∑ k ∈ Finset.range (2 ^ r), dyadicTent r k (1 / 2) * Z₀ (r, k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Z₀, hr0]
    rw [hsum, mul_zero]
  rw [levyCiesielskiBridge_apply, tsum_eq_single 0 hr, h0]

end NonVacuity
