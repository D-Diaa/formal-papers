module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Completeness
public import TauCeti.Analysis.Normed.Ring.Units

/-!
# Quantitative and Asymptotic Neumann Series Expansions

This module develops explicit algebraic remainder identities, quantitative norm bounds, and
filter-based `=O` / `=o` asymptotic expansions for perturbed inverses `(1 + x)⁻¹` and
`a * (1 + b * a)⁻¹` in normed rings with summable geometric series, together with specializations
to bounded linear operator equations `(1 + T) u = v` on Banach spaces.

Building directly on `Mathlib.Analysis.Normed.Ring.Units` (`NormedRing.inverse_one_sub`,
`NormedRing.inverse_one_sub_nth_order'`) and `TauCeti.Analysis.Normed.Ring.Units`
(`NormedRing.norm_inverse_one_sub_le`), every algebraic identity holds without assuming
`‖1‖ = 1`, every quantitative norm bound tracks the exact factor `(1 - ‖x‖)⁻¹`, and every
asymptotic estimate applies along an arbitrary filter `l : Filter α`. Every result in this module
is proved under standard Lean axioms.

## Main declarations

- `NormedRing.isUnit_one_add_of_norm_lt_one`, `NormedRing.inverse_one_add`: invertibility and
  alternating Neumann series `Ring.inverse (1 + x) = ∑' n, (-x) ^ n` whenever `‖x‖ < 1`.
- `NormedRing.inverse_one_add_sub_one`, `NormedRing.inverse_one_add_sub_one_add`,
  `NormedRing.inverse_one_add_sub_one_add'`, `NormedRing.inverse_one_add_nth_order`,
  `NormedRing.mul_inverse_one_add_sub`, `NormedRing.inverse_one_add_mul_sub`: exact first-,
  second-, and `n`-th order algebraic remainder identities.
- `NormedRing.norm_inverse_one_add_le`, `NormedRing.norm_inverse_one_add_sub_one_le`,
  `NormedRing.norm_inverse_one_add_sub_one_add_le`, `NormedRing.norm_inverse_one_add_sub_sum_le`,
  `NormedRing.norm_mul_inverse_one_add_sub_le`, `NormedRing.norm_inverse_one_add_mul_sub_le`:
  explicit quantitative norm bounds when `‖(1 : R)‖ = 1`.
- `NormedRing.isBigO_inverse_one_add_one`, `NormedRing.isBigO_inverse_one_add_sub_sum`,
  `NormedRing.isBigO_inverse_one_add_sub_one`, `NormedRing.isBigO_inverse_one_add_sub_one_add`,
  `NormedRing.isLittleO_inverse_one_add_sub_one_add`,
  `NormedRing.isBigO_mul_inverse_one_add_sub_of_isBigO`,
  `NormedRing.isLittleO_mul_inverse_one_add_sub_of_isBigO`,
  `NormedRing.isBigO_mul_inverse_one_add_sub`, `NormedRing.isLittleO_mul_inverse_one_add_sub`:
  asymptotic `=O` and `=o` estimates along any filter.
- `ContinuousLinearMap.existsUnique_add_comp_eq`,
  `ContinuousLinearMap.eq_inverse_one_add_of_add_eq`,
  `ContinuousLinearMap.norm_sub_firstOrder_le_of_add_eq`,
  `ContinuousLinearMap.isBigO_sub_firstOrder_of_add_eq`,
  `ContinuousLinearMap.isLittleO_sub_firstOrder_of_add_eq`: unique solvability and quantitative /
  asymptotic first-order perturbation bounds for `(1 + T) u = v` on Banach spaces.
- `PaperLib.Analysis.Normed.existsUnique_add_apply_eq_of_opNorm_lt_one`,
  `PaperLib.Analysis.Normed.norm_le_inv_one_sub_mul_of_add_apply_eq`,
  `PaperLib.Analysis.Normed.exists_add_apply_eq_of_opNorm_lt_one`: pointwise `(1 + R) g = f`
  unique solvability and direct `(1 - ‖R‖)⁻¹ * ‖f‖` a priori norm bound without `[Nontrivial X]`.
- `NormedRing.real_half_neumann_witness`, `NormedRing.not_isUnit_one_add_neg_one_real`,
  `ContinuousLinearMap.euclideanFinTwo_neumann_witness`: nontrivial scalar and operator witnesses
  confirming sharpness of `‖x‖ < 1` and non-vanishing of the quadratic remainder.

## References

- H. G. Dales, *Banach Algebras and Automatic Continuity*, Oxford University Press, 2001,
  DOI `10.1093/oso/9780198500131.001.0001`.
- J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI `10.1007/978-1-4757-3828-5`.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, DOI `10.1007/978-1-4612-5561-1`.
-/

public section

open Asymptotics Filter Topology

/-! ### Algebraic Neumann Series and Exact Remainder Identities -/

namespace NormedRing

section Algebraic

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]

/-- In a normed ring with summable geometric series, `1 + x` is a unit whenever `‖x‖ < 1`. -/
theorem isUnit_one_add_of_norm_lt_one {x : R} (hx : ‖x‖ < 1) : IsUnit (1 + x) := by
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one (x := -x) (by rwa [norm_neg])

/-- The inverse of `1 + x` for `‖x‖ < 1` is given by the alternating Neumann series
`∑' n, (-x) ^ n`. -/
theorem inverse_one_add {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) = ∑' n : ℕ, (-x) ^ n := by
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  simpa only [sub_neg_eq_add] using (geom_series_eq_inverse (-x) hx').symm

private lemma one_add_mul_inverse_one_add {x : R} (hx : ‖x‖ < 1) :
    (1 + x) * Ring.inverse (1 + x) = 1 :=
  Ring.mul_inverse_cancel (1 + x) (isUnit_one_add_of_norm_lt_one hx)

private lemma inverse_one_add_mul_one_add {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) * (1 + x) = 1 :=
  Ring.inverse_mul_cancel (1 + x) (isUnit_one_add_of_norm_lt_one hx)

/-- Exact `n`-th order Neumann expansion of `Ring.inverse (1 + x)` for `‖x‖ < 1`. -/
theorem inverse_one_add_nth_order (n : ℕ) {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) =
      (∑ i ∈ Finset.range n, (-x) ^ i) + (-x) ^ n * Ring.inverse (1 + x) := by
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  simpa only [sub_neg_eq_add] using inverse_one_sub_nth_order' n hx'

/-- Exact first-order remainder identity `Ring.inverse (1 + x) - 1 = -x * Ring.inverse (1 + x)`. -/
theorem inverse_one_add_sub_one {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) - 1 = -x * Ring.inverse (1 + x) := by
  have h := inverse_one_add_nth_order 1 hx
  simp only [Finset.sum_range_one, pow_zero, pow_one] at h
  exact sub_eq_of_eq_add' h

/-- Right-factored first-order remainder identity
`Ring.inverse (1 + x) - 1 = Ring.inverse (1 + x) * (-x)`. -/
theorem inverse_one_add_sub_one' {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) - 1 = Ring.inverse (1 + x) * (-x) := by
  have h := inverse_one_add_mul_one_add hx
  rw [mul_add, mul_one] at h
  calc Ring.inverse (1 + x) - 1
      = Ring.inverse (1 + x) - (Ring.inverse (1 + x) + Ring.inverse (1 + x) * x) := by rw [h]
    _ = -(Ring.inverse (1 + x) * x) := by abel
    _ = Ring.inverse (1 + x) * (-x) := by rw [mul_neg]

/-- Exact second-order remainder identity
`Ring.inverse (1 + x) - (1 - x) = x ^ 2 * Ring.inverse (1 + x)`. -/
theorem inverse_one_add_sub_one_add {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) - (1 - x) = x ^ 2 * Ring.inverse (1 + x) := by
  have h := inverse_one_add_nth_order 2 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    neg_sq, ← sub_eq_add_neg] at h
  exact sub_eq_of_eq_add' h

/-- Right-factored second-order remainder identity
`Ring.inverse (1 + x) - (1 - x) = Ring.inverse (1 + x) * x ^ 2`. -/
theorem inverse_one_add_sub_one_add' {x : R} (hx : ‖x‖ < 1) :
    Ring.inverse (1 + x) - (1 - x) = Ring.inverse (1 + x) * x ^ 2 := by
  have hL : (1 + x) * (1 - x) = 1 - x ^ 2 := by
    rw [mul_sub, mul_one, add_mul, one_mul, pow_two]
    abel
  have hR := one_add_mul_inverse_one_add hx
  calc Ring.inverse (1 + x) - (1 - x)
      = Ring.inverse (1 + x) * 1 - Ring.inverse (1 + x) * ((1 + x) * (1 - x)) := by
        rw [mul_one, ← mul_assoc, inverse_one_add_mul_one_add hx, one_mul]
    _ = Ring.inverse (1 + x) * (1 - (1 - x ^ 2)) := by rw [hL, ← mul_sub]
    _ = Ring.inverse (1 + x) * x ^ 2 := by rw [sub_sub_cancel]

/-- Exact second-order remainder for `a * (1 + b * a)⁻¹` around `a - a * b * a` when
`‖b * a‖ < 1`. -/
theorem mul_inverse_one_add_sub {a b : R} (hba : ‖b * a‖ < 1) :
    a * Ring.inverse (1 + b * a) - (a - a * b * a) =
      a * (b * a) ^ 2 * Ring.inverse (1 + b * a) := by
  calc a * Ring.inverse (1 + b * a) - (a - a * b * a)
      = a * (Ring.inverse (1 + b * a) - (1 - b * a)) := by
        rw [mul_sub, mul_sub, mul_one, mul_assoc]
    _ = a * ((b * a) ^ 2 * Ring.inverse (1 + b * a)) := by
        rw [inverse_one_add_sub_one_add hba]
    _ = a * (b * a) ^ 2 * Ring.inverse (1 + b * a) := by rw [mul_assoc]

/-- Exact second-order remainder for `(1 + a * b)⁻¹ * a` around `a - a * b * a` when
`‖a * b‖ < 1`. -/
theorem inverse_one_add_mul_sub {a b : R} (hab : ‖a * b‖ < 1) :
    Ring.inverse (1 + a * b) * a - (a - a * b * a) =
      Ring.inverse (1 + a * b) * (a * b) ^ 2 * a := by
  calc Ring.inverse (1 + a * b) * a - (a - a * b * a)
      = (Ring.inverse (1 + a * b) - (1 - a * b)) * a := by
        rw [sub_mul, sub_mul, one_mul]
    _ = Ring.inverse (1 + a * b) * (a * b) ^ 2 * a := by
        rw [inverse_one_add_sub_one_add' hab]

end Algebraic

/-! ### Quantitative Norm Estimates -/

section Quantitative

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R] [NormOneClass R]

/-- Quantitative Neumann norm bound `‖Ring.inverse (1 + x)‖ ≤ (1 - ‖x‖)⁻¹`
for `‖x‖ < 1`. -/
theorem norm_inverse_one_add_le {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 + x)‖ ≤ (1 - ‖x‖)⁻¹ := by
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  have h := norm_inverse_one_sub_le hx'
  simpa only [sub_neg_eq_add, norm_neg, norm_one, sub_self, zero_add] using h

/-- Quantitative `n`-th order Neumann remainder bound for `‖x‖ < 1`:
`‖Ring.inverse (1 + x) - ∑ i ∈ Finset.range n, (-x) ^ i‖` is at most
`‖x‖ ^ n / (1 - ‖x‖)`. -/
theorem norm_inverse_one_add_sub_sum_le (n : ℕ) {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 + x) - ∑ i ∈ Finset.range n, (-x) ^ i‖ ≤
      ‖x‖ ^ n / (1 - ‖x‖) := by
  have hrem : Ring.inverse (1 + x) - ∑ i ∈ Finset.range n, (-x) ^ i =
      (-x) ^ n * Ring.inverse (1 + x) :=
    sub_eq_of_eq_add' (inverse_one_add_nth_order n hx)
  rw [hrem, div_eq_mul_inv]
  calc ‖(-x) ^ n * Ring.inverse (1 + x)‖
      ≤ ‖(-x) ^ n‖ * ‖Ring.inverse (1 + x)‖ := norm_mul_le _ _
    _ ≤ ‖-x‖ ^ n * (1 - ‖x‖)⁻¹ := by
        gcongr
        · exact norm_pow_le (-x) n
        · exact norm_inverse_one_add_le hx
    _ = ‖x‖ ^ n * (1 - ‖x‖)⁻¹ := by rw [norm_neg]

/-- Quantitative first-order remainder bound
`‖Ring.inverse (1 + x) - 1‖ ≤ ‖x‖ / (1 - ‖x‖)` for `‖x‖ < 1`. -/
theorem norm_inverse_one_add_sub_one_le {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 + x) - 1‖ ≤ ‖x‖ / (1 - ‖x‖) := by
  simpa only [Finset.sum_range_one, pow_zero, pow_one] using
    norm_inverse_one_add_sub_sum_le 1 hx

/-- Quantitative second-order remainder bound
`‖Ring.inverse (1 + x) - (1 - x)‖ ≤ ‖x‖ ^ 2 / (1 - ‖x‖)` for `‖x‖ < 1`. -/
theorem norm_inverse_one_add_sub_one_add_le {x : R} (hx : ‖x‖ < 1) :
    ‖Ring.inverse (1 + x) - (1 - x)‖ ≤ ‖x‖ ^ 2 / (1 - ‖x‖) := by
  have h := norm_inverse_one_add_sub_sum_le 2 hx
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    ← sub_eq_add_neg] using h

/-- Quantitative second-order remainder bound for `a * (1 + b * a)⁻¹` when `‖b * a‖ < 1`. -/
theorem norm_mul_inverse_one_add_sub_le_of_norm_mul_lt_one {a b : R} (hba : ‖b * a‖ < 1) :
    ‖a * Ring.inverse (1 + b * a) - (a - a * b * a)‖ ≤
      ‖a‖ * ‖b * a‖ ^ 2 / (1 - ‖b * a‖) := by
  rw [mul_inverse_one_add_sub hba, mul_assoc, div_eq_mul_inv, mul_assoc]
  calc ‖a * ((b * a) ^ 2 * Ring.inverse (1 + b * a))‖
      ≤ ‖a‖ * ‖(b * a) ^ 2 * Ring.inverse (1 + b * a)‖ := norm_mul_le _ _
    _ ≤ ‖a‖ * (‖(b * a) ^ 2‖ * ‖Ring.inverse (1 + b * a)‖) := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ ‖a‖ * (‖b * a‖ ^ 2 * (1 - ‖b * a‖)⁻¹) := by
        gcongr
        · exact norm_pow_le (b * a) 2
        · exact norm_inverse_one_add_le hba

/-- Quantitative second-order remainder bound for `a * (1 + b * a)⁻¹` in terms of `‖a‖`
and `‖b‖` whenever `‖b‖ * ‖a‖ < 1`. -/
theorem norm_mul_inverse_one_add_sub_le {a b : R} (hba : ‖b‖ * ‖a‖ < 1) :
    ‖a * Ring.inverse (1 + b * a) - (a - a * b * a)‖ ≤
      ‖a‖ ^ 3 * ‖b‖ ^ 2 / (1 - ‖b‖ * ‖a‖) := by
  have hmul : ‖b * a‖ ≤ ‖b‖ * ‖a‖ := norm_mul_le b a
  have hlt : ‖b * a‖ < 1 := hmul.trans_lt hba
  have hpos : 0 < 1 - ‖b‖ * ‖a‖ := sub_pos.mpr hba
  refine (norm_mul_inverse_one_add_sub_le_of_norm_mul_lt_one hlt).trans ?_
  calc ‖a‖ * ‖b * a‖ ^ 2 / (1 - ‖b * a‖)
      ≤ ‖a‖ * (‖b‖ * ‖a‖) ^ 2 / (1 - ‖b‖ * ‖a‖) := by
        gcongr
    _ = ‖a‖ ^ 3 * ‖b‖ ^ 2 / (1 - ‖b‖ * ‖a‖) := by ring

/-- Quantitative second-order remainder bound for `(1 + a * b)⁻¹ * a` in terms of `‖a‖`
and `‖b‖` whenever `‖a‖ * ‖b‖ < 1`. -/
theorem norm_inverse_one_add_mul_sub_le {a b : R} (hab : ‖a‖ * ‖b‖ < 1) :
    ‖Ring.inverse (1 + a * b) * a - (a - a * b * a)‖ ≤
      ‖a‖ ^ 3 * ‖b‖ ^ 2 / (1 - ‖a‖ * ‖b‖) := by
  have hmul : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
  have hlt : ‖a * b‖ < 1 := hmul.trans_lt hab
  have hpos : 0 < 1 - ‖a‖ * ‖b‖ := sub_pos.mpr hab
  rw [inverse_one_add_mul_sub hlt, div_eq_mul_inv]
  calc ‖Ring.inverse (1 + a * b) * (a * b) ^ 2 * a‖
      ≤ ‖Ring.inverse (1 + a * b) * (a * b) ^ 2‖ * ‖a‖ := norm_mul_le _ _
    _ ≤ (‖Ring.inverse (1 + a * b)‖ * ‖(a * b) ^ 2‖) * ‖a‖ := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ ((1 - ‖a * b‖)⁻¹ * ‖a * b‖ ^ 2) * ‖a‖ := by
        gcongr
        · exact norm_inverse_one_add_le hlt
        · exact norm_pow_le (a * b) 2
    _ ≤ ((1 - ‖a‖ * ‖b‖)⁻¹ * (‖a‖ * ‖b‖) ^ 2) * ‖a‖ := by
        gcongr
    _ = ‖a‖ ^ 3 * ‖b‖ ^ 2 * (1 - ‖a‖ * ‖b‖)⁻¹ := by ring

end Quantitative

/-! ### Filter-Based Asymptotic `=O` and `=o` Estimates -/

section Asymptotics

variable {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
variable {α : Type*} {l : Filter α}

/-- Along any filter where `x t → 0`, `Ring.inverse (1 + x t)` is `O(1)`. -/
theorem isBigO_inverse_one_add_one {x : α → R} (hx : Tendsto x l (𝓝 0)) :
    (fun t ↦ Ring.inverse (1 + x t)) =O[l] (fun _ ↦ (1 : ℝ)) := by
  have hneg : Tendsto (fun t ↦ -x t) l (𝓝 0) := by
    simpa only [neg_zero] using hx.neg
  simpa only [Function.comp_def, sub_neg_eq_add] using inverse_one_sub_norm.comp_tendsto hneg

/-- Along any filter where `x t → 0`, the `n`-th order Neumann remainder
`Ring.inverse (1 + x t) - ∑ i ∈ Finset.range n, (-x t) ^ i` is `O(‖x t‖ ^ n)`. -/
theorem isBigO_inverse_one_add_sub_sum {x : α → R} (hx : Tendsto x l (𝓝 0)) (n : ℕ) :
    (fun t ↦ Ring.inverse (1 + x t) - ∑ i ∈ Finset.range n, (-x t) ^ i) =O[l]
      (fun t ↦ ‖x t‖ ^ n) := by
  have hlt : ∀ᶠ t in l, ‖x t‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hx).eventually (Iio_mem_nhds one_pos)
  have heq : (fun t ↦ Ring.inverse (1 + x t) - ∑ i ∈ Finset.range n, (-x t) ^ i) =ᶠ[l]
      (fun t ↦ (-x t) ^ n * Ring.inverse (1 + x t)) :=
    hlt.mono fun t ht ↦ sub_eq_of_eq_add' (inverse_one_add_nth_order n ht)
  refine heq.trans_isBigO ?_
  have hpow : (fun t ↦ (-x t) ^ n) =O[l] (fun t ↦ ‖x t‖ ^ n) := by
    refine IsBigO.of_bound (max 1 ‖(1 : R)‖) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) n)]
    cases n with
    | zero =>
      simpa only [pow_zero, mul_one] using le_max_right (1 : ℝ) ‖(1 : R)‖
    | succ m =>
      calc ‖(-x t) ^ (m + 1)‖ ≤ ‖-x t‖ ^ (m + 1) := norm_pow_le' (-x t) (Nat.succ_pos m)
        _ = 1 * ‖x t‖ ^ (m + 1) := by rw [one_mul, norm_neg]
        _ ≤ max 1 ‖(1 : R)‖ * ‖x t‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)
  simpa only [mul_one] using hpow.mul (isBigO_inverse_one_add_one hx)

/-- Along any filter where `x t → 0`, `Ring.inverse (1 + x t) - 1 = O(x t)`. -/
theorem isBigO_inverse_one_add_sub_one {x : α → R} (hx : Tendsto x l (𝓝 0)) :
    (fun t ↦ Ring.inverse (1 + x t) - 1) =O[l] x := by
  have h := isBigO_inverse_one_add_sub_sum hx 1
  simp only [Finset.sum_range_one, pow_zero, pow_one] at h
  exact h.trans (isBigO_refl _ _).norm_left

/-- Along any filter where `x t → 0`, `Ring.inverse (1 + x t) - (1 - x t) = O(‖x t‖ ^ 2)`. -/
theorem isBigO_inverse_one_add_sub_one_add {x : α → R} (hx : Tendsto x l (𝓝 0)) :
    (fun t ↦ Ring.inverse (1 + x t) - (1 - x t)) =O[l] (fun t ↦ ‖x t‖ ^ 2) := by
  have h := isBigO_inverse_one_add_sub_sum hx 2
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    ← sub_eq_add_neg] using h

/-- Along any filter where `x t → 0`, `Ring.inverse (1 + x t) - (1 - x t) = o(x t)`. -/
theorem isLittleO_inverse_one_add_sub_one_add {x : α → R} (hx : Tendsto x l (𝓝 0)) :
    (fun t ↦ Ring.inverse (1 + x t) - (1 - x t)) =o[l] x := by
  have hnorm : Tendsto (fun t ↦ ‖x t‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hx
  have ho : (fun t ↦ ‖x t‖ ^ 2) =o[l] x := by
    have hsq : (fun t ↦ ‖x t‖ * ‖x t‖) =o[l] (fun t ↦ (1 : ℝ) * ‖x t‖) :=
      (isLittleO_const_iff one_ne_zero |>.mpr hnorm).mul_isBigO (isBigO_refl _ _)
    simpa only [sq, one_mul, isLittleO_norm_right] using hsq
  exact (isBigO_inverse_one_add_sub_one_add hx).trans_isLittleO ho

/-- Along any filter where `a t → 0` and `b t = O(1)`, the second-order remainder
`a t * Ring.inverse (1 + b t * a t) - (a t - a t * b t * a t)` is `O(‖a t‖ ^ 3)`. -/
theorem isBigO_mul_inverse_one_add_sub_of_isBigO {a b : α → R} (ha : Tendsto a l (𝓝 0))
    (hb : b =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun t ↦ a t * Ring.inverse (1 + b t * a t) - (a t - a t * b t * a t)) =O[l]
      (fun t ↦ ‖a t‖ ^ 3) := by
  have hba_zero : Tendsto (fun t ↦ b t * a t) l (𝓝 0) := by
    have ha_o : a =o[l] (fun _ ↦ (1 : ℝ)) := (isLittleO_const_iff one_ne_zero).mpr ha
    have hmul_o : (fun t ↦ b t * a t) =o[l] (fun _ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using hb.mul_isLittleO ha_o
    exact (isLittleO_const_iff one_ne_zero).mp hmul_o
  have hba_lt : ∀ᶠ t in l, ‖b t * a t‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hba_zero).eventually (Iio_mem_nhds one_pos)
  have heq : (fun t ↦ a t * Ring.inverse (1 + b t * a t) - (a t - a t * b t * a t)) =ᶠ[l]
      (fun t ↦ a t * (b t * a t) ^ 2 * Ring.inverse (1 + b t * a t)) :=
    hba_lt.mono fun t ht ↦ mul_inverse_one_add_sub ht
  refine heq.trans_isBigO ?_
  have hba_O : (fun t ↦ b t * a t) =O[l] (fun t ↦ ‖a t‖) := by
    simpa only [one_mul] using hb.mul (isBigO_refl a l).norm_right
  have hba_sq : (fun t ↦ (b t * a t) ^ 2) =O[l] (fun t ↦ ‖a t‖ ^ 2) := by
    simpa only [sq] using hba_O.mul hba_O
  have hmain : (fun t ↦ a t * (b t * a t) ^ 2) =O[l] (fun t ↦ ‖a t‖ ^ 3) := by
    have h := (isBigO_refl a l).norm_right.mul hba_sq
    simpa only [pow_succ'] using h
  simpa only [mul_one] using hmain.mul (isBigO_inverse_one_add_one hba_zero)

/-- Along any filter where `a t → 0` and `b t = O(1)`, the second-order remainder
`a t * Ring.inverse (1 + b t * a t) - (a t - a t * b t * a t)` is `o(‖a t‖ ^ 2)`. -/
theorem isLittleO_mul_inverse_one_add_sub_of_isBigO {a b : α → R} (ha : Tendsto a l (𝓝 0))
    (hb : b =O[l] (fun _ ↦ (1 : ℝ))) :
    (fun t ↦ a t * Ring.inverse (1 + b t * a t) - (a t - a t * b t * a t)) =o[l]
      (fun t ↦ ‖a t‖ ^ 2) := by
  have hnorm : Tendsto (fun t ↦ ‖a t‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp ha
  have hcube : (fun t ↦ ‖a t‖ ^ 3) =o[l] (fun t ↦ ‖a t‖ ^ 2) := by
    have h := ((isLittleO_const_iff one_ne_zero).mpr hnorm).mul_isBigO
      (isBigO_refl (fun t ↦ ‖a t‖ ^ 2) l)
    simpa only [pow_succ', one_mul] using h
  exact (isBigO_mul_inverse_one_add_sub_of_isBigO ha hb).trans_isLittleO hcube

/-- Along any filter where `a t → 0` and `b` is fixed,
`a t * Ring.inverse (1 + b * a t) - (a t - a t * b * a t) = O(‖a t‖ ^ 3)`. -/
theorem isBigO_mul_inverse_one_add_sub {a : α → R} (ha : Tendsto a l (𝓝 0)) (b : R) :
    (fun t ↦ a t * Ring.inverse (1 + b * a t) - (a t - a t * b * a t)) =O[l]
      (fun t ↦ ‖a t‖ ^ 3) :=
  isBigO_mul_inverse_one_add_sub_of_isBigO ha (isBigO_const_const b one_ne_zero l)

/-- Along any filter where `a t → 0` and `b` is fixed,
`a t * Ring.inverse (1 + b * a t) - (a t - a t * b * a t) = o(‖a t‖ ^ 2)`. -/
theorem isLittleO_mul_inverse_one_add_sub {a : α → R} (ha : Tendsto a l (𝓝 0)) (b : R) :
    (fun t ↦ a t * Ring.inverse (1 + b * a t) - (a t - a t * b * a t)) =o[l]
      (fun t ↦ ‖a t‖ ^ 2) :=
  isLittleO_mul_inverse_one_add_sub_of_isBigO ha (isBigO_const_const b one_ne_zero l)

end Asymptotics

end NormedRing

/-! ### Bounded Linear Operator Equations `(1 + T) u = v` on Banach Spaces -/

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- On a Banach space `E`, if `T : E →L[𝕜] E` satisfies `‖T‖ < 1`, then `(1 + T) u = v` has
a unique solution `u : E`, given by `Ring.inverse (1 + T) v`. -/
theorem existsUnique_add_comp_eq {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (v : E) :
    ∃! u : E, (1 + T) u = v := by
  refine ⟨Ring.inverse (1 + T) v, ?_, fun u hu ↦ ?_⟩
  · have h := NormedRing.one_add_mul_inverse_one_add hT
    change ((1 + T) * Ring.inverse (1 + T)) v = v
    rw [h]
    rfl
  · have h := NormedRing.inverse_one_add_mul_one_add hT
    calc u = (1 : E →L[𝕜] E) u := rfl
      _ = (Ring.inverse (1 + T) * (1 + T)) u := by rw [h]
      _ = Ring.inverse (1 + T) ((1 + T) u) := rfl
      _ = Ring.inverse (1 + T) v := by rw [hu]

/-- Any solution `u` to `(1 + T) u = v` with `‖T‖ < 1` satisfies
`u = Ring.inverse (1 + T) v`. -/
theorem eq_inverse_one_add_of_add_eq {T : E →L[𝕜] E} (hT : ‖T‖ < 1) {u v : E}
    (h : (1 + T) u = v) : u = Ring.inverse (1 + T) v :=
  (existsUnique_add_comp_eq hT v).unique h <| by
    change ((1 + T) * Ring.inverse (1 + T)) v = v
    rw [NormedRing.one_add_mul_inverse_one_add hT]
    rfl

/-- Quantitative first-order perturbation bound for `(1 + T) u = v`: whenever `‖T‖ < 1`,
`‖u - (v - T v)‖ ≤ ‖T‖ ^ 2 / (1 - ‖T‖) * ‖v‖`. -/
theorem norm_sub_firstOrder_le_of_add_eq {T : E →L[𝕜] E} (hT : ‖T‖ < 1) {u v : E}
    (h : (1 + T) u = v) :
    ‖u - (v - T v)‖ ≤ ‖T‖ ^ 2 / (1 - ‖T‖) * ‖v‖ := by
  nontriviality E
  rw [eq_inverse_one_add_of_add_eq hT h]
  have hdiff : Ring.inverse (1 + T) v - (v - T v) =
      (Ring.inverse (1 + T) - (1 - T)) v := by
    simp only [sub_apply]
    rfl
  rw [hdiff]
  calc ‖(Ring.inverse (1 + T) - (1 - T)) v‖
      ≤ ‖Ring.inverse (1 + T) - (1 - T)‖ * ‖v‖ := le_opNorm _ v
    _ ≤ ‖T‖ ^ 2 / (1 - ‖T‖) * ‖v‖ := by
        gcongr
        exact NormedRing.norm_inverse_one_add_sub_one_add_le hT

/-- Asymptotic `=O(‖T t‖ ^ 2)` first-order expansion for solutions of `(1 + T t) (u t) = v` as
`T t → 0` along any filter `l`. -/
theorem isBigO_sub_firstOrder_of_add_eq {α : Type*} {l : Filter α}
    {T : α → E →L[𝕜] E} {u : α → E} {v : E}
    (hT : Tendsto T l (𝓝 0)) (heq : ∀ᶠ t in l, (1 + T t) (u t) = v) :
    (fun t ↦ u t - (v - T t v)) =O[l] (fun t ↦ ‖T t‖ ^ 2) := by
  have hlt : ∀ᶠ t in l, ‖T t‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hT).eventually (Iio_mem_nhds one_pos)
  have hrew : (fun t ↦ u t - (v - T t v)) =ᶠ[l]
      (fun t ↦ (Ring.inverse (1 + T t) - (1 - T t)) v) := by
    filter_upwards [hlt, heq] with t ht h
    rw [eq_inverse_one_add_of_add_eq ht h]
    simp only [sub_apply]
    rfl
  refine hrew.trans_isBigO ?_
  have hbound : (fun t ↦ (Ring.inverse (1 + T t) - (1 - T t)) v) =O[l]
      (fun t ↦ ‖Ring.inverse (1 + T t) - (1 - T t)‖) := by
    refine IsBigO.of_bound ‖v‖ (Eventually.of_forall fun t ↦ ?_)
    rw [norm_norm, mul_comm]
    exact le_opNorm _ v
  exact hbound.trans (NormedRing.isBigO_inverse_one_add_sub_one_add hT).norm_left

/-- Asymptotic `=o(T t)` first-order expansion for solutions of `(1 + T t) (u t) = v` as
`T t → 0` along any filter `l`. -/
theorem isLittleO_sub_firstOrder_of_add_eq {α : Type*} {l : Filter α}
    {T : α → E →L[𝕜] E} {u : α → E} {v : E}
    (hT : Tendsto T l (𝓝 0)) (heq : ∀ᶠ t in l, (1 + T t) (u t) = v) :
    (fun t ↦ u t - (v - T t v)) =o[l] T := by
  have hnorm : Tendsto (fun t ↦ ‖T t‖) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hT
  have ho : (fun t ↦ ‖T t‖ ^ 2) =o[l] T := by
    have hsq : (fun t ↦ ‖T t‖ * ‖T t‖) =o[l] (fun t ↦ (1 : ℝ) * ‖T t‖) :=
      ((isLittleO_const_iff one_ne_zero).mpr hnorm).mul_isBigO (isBigO_refl _ _)
    simpa only [sq, one_mul, isLittleO_norm_right] using hsq
  exact (isBigO_sub_firstOrder_of_add_eq hT heq).trans_isLittleO ho

end ContinuousLinearMap

/-! ### Nontrivial Scalar and Operator Witnesses -/

namespace NormedRing

/-- Concrete scalar witness on `ℝ`: at `x = 1 / 2`, `‖x‖ < 1`, `1 + x` is a unit with
`Ring.inverse (1 + x) = 2 / 3`, and the quadratic remainder is strictly positive (`1 / 6 ≠ 0`) and
bounded by `‖x‖ ^ 2 / (1 - ‖x‖) = 1 / 2`. -/
theorem real_half_neumann_witness :
    ‖(1 / 2 : ℝ)‖ < 1 ∧
      IsUnit (1 + (1 / 2 : ℝ)) ∧
      Ring.inverse (1 + (1 / 2 : ℝ)) = (2 / 3 : ℝ) ∧
      Ring.inverse (1 + (1 / 2 : ℝ)) - (1 - (1 / 2 : ℝ)) ≠ 0 ∧
      ‖Ring.inverse (1 + (1 / 2 : ℝ)) - (1 - (1 / 2 : ℝ))‖ ≤
        ‖(1 / 2 : ℝ)‖ ^ 2 / (1 - ‖(1 / 2 : ℝ)‖) := by
  have hx : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hinv : Ring.inverse (1 + (1 / 2 : ℝ)) = (2 / 3 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    norm_num
  refine ⟨hx, isUnit_one_add_of_norm_lt_one hx, hinv, ?_,
    norm_inverse_one_add_sub_one_add_le hx⟩
  rw [hinv]
  norm_num

/-- Sharpness counterexample on `ℝ`: at `x = -1`, `‖x‖ = 1` and `1 + x = 0` is not a unit,
showing that the strict inequality `‖x‖ < 1` in `isUnit_one_add_of_norm_lt_one` cannot be
weakened to `‖x‖ ≤ 1`. -/
theorem not_isUnit_one_add_neg_one_real :
    ‖(-1 : ℝ)‖ = 1 ∧ ¬ IsUnit (1 + (-1 : ℝ)) := by
  constructor
  · norm_num
  · norm_num

end NormedRing

namespace ContinuousLinearMap

/-- Concrete nontrivial operator witness on `EuclideanSpace ℝ (Fin 2)`: the scaled operator
`T = (1 / 2 : ℝ) • 1` has `‖T‖ = 1 / 2 < 1`, and the unique solution `u` to `(1 + T) u = v`
at `v = EuclideanSpace.single 0 1` satisfies `u ≠ v - T v` while obeying the quantitative
quadratic Neumann error bound. -/
theorem euclideanFinTwo_neumann_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let T : E →L[ℝ] E := (1 / 2 : ℝ) • 1
    let v : E := EuclideanSpace.single 0 1
    let u : E := (2 / 3 : ℝ) • v
    ‖T‖ < 1 ∧ (1 + T) u = v ∧ u ≠ v - T v ∧
      ‖u - (v - T v)‖ ≤ ‖T‖ ^ 2 / (1 - ‖T‖) * ‖v‖ := by
  intro E T v u
  have hT : ‖T‖ < 1 := by
    dsimp only [T]
    rw [norm_smul, norm_one]
    norm_num
  have hsol : (1 + T) u = v := by
    dsimp only [T, u]
    change u + (1 / 2 : ℝ) • u = v
    dsimp only [u]
    rw [smul_smul, ← add_smul]
    norm_num
  have hne : u ≠ v - T v := by
    intro heq
    have hv : ‖v‖ = 1 := by
      have hv_eq : v = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        simp [v, EuclideanSpace.basisFun_apply]
      rw [hv_eq]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
    have h1 : ((2 / 3 : ℝ) - (1 - 1 / 2 : ℝ)) • v = 0 := by
      rw [sub_smul, sub_smul, one_smul, sub_eq_zero]
      exact heq
    norm_num at h1
    rw [h1, norm_zero] at hv
    norm_num at hv
  exact ⟨hT, hsol, hne, norm_sub_firstOrder_le_of_add_eq hT hsol⟩

end ContinuousLinearMap

/-! ### Pointwise Banach-Space Solvability and A Priori Norm Bounds -/

namespace PaperLib.Analysis.Normed

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- On a Banach space `X` over a nontrivially normed field `𝕜`, if `R : X →L[𝕜] X` satisfies
`‖R‖ < 1`, then for every `f : X` there exists a unique `g : X` such that `g + R g = f`. -/
theorem existsUnique_add_apply_eq_of_opNorm_lt_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {R : X →L[𝕜] X} (hR : ‖R‖ < 1) (f : X) :
    ∃! g : X, g + R g = f :=
  ContinuousLinearMap.existsUnique_add_comp_eq hR f

/-- Quantitative a priori norm bound for solutions of `g + R g = f` on any seminormed (in
particular, normed) `𝕜`-vector space `X` when `‖R‖ < 1`: `‖g‖ ≤ (1 - ‖R‖)⁻¹ * ‖f‖`. Proved
directly from `g = f - R g` and `R.le_opNorm g` without requiring `[CompleteSpace X]` or
`[Nontrivial X]`. -/
theorem norm_le_inv_one_sub_mul_of_add_apply_eq
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {R : X →L[𝕜] X} (hR : ‖R‖ < 1) {g f : X} (hg : g + R g = f) :
    ‖g‖ ≤ (1 - ‖R‖)⁻¹ * ‖f‖ := by
  have hpos : 0 < 1 - ‖R‖ := sub_pos.mpr hR
  have hle : ‖g‖ ≤ ‖f‖ + ‖R‖ * ‖g‖ := by
    calc ‖g‖ = ‖f - R g‖ := congrArg norm (eq_sub_of_add_eq hg)
      _ ≤ ‖f‖ + ‖R g‖ := norm_sub_le f (R g)
      _ ≤ ‖f‖ + ‖R‖ * ‖g‖ := by gcongr; exact R.le_opNorm g
  have hmul : (1 - ‖R‖) * ‖g‖ ≤ ‖f‖ := by linarith
  exact (le_inv_mul_iff₀ hpos).mpr hmul

/-- On a Banach space `X` over a nontrivially normed field `𝕜`, if `R : X →L[𝕜] X` satisfies
`‖R‖ < 1`, then for every `f : X` there exists `g : X` satisfying `g + R g = f` and
`‖g‖ ≤ (1 - ‖R‖)⁻¹ * ‖f‖`. -/
theorem exists_add_apply_eq_of_opNorm_lt_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {R : X →L[𝕜] X} (hR : ‖R‖ < 1) (f : X) :
    ∃ g : X, g + R g = f ∧ ‖g‖ ≤ (1 - ‖R‖)⁻¹ * ‖f‖ := by
  obtain ⟨g, hg, -⟩ := existsUnique_add_apply_eq_of_opNorm_lt_one hR f
  exact ⟨g, hg, norm_le_inv_one_sub_mul_of_add_apply_eq hR hg⟩

end

end PaperLib.Analysis.Normed
