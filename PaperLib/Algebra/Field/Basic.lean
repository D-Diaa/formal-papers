module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Rat.Defs
public import TauCeti.Algebra.Field.Basic

import Mathlib.Tactic.NormNum

/-!
# Inversion Identities, Binomial Inverse, and Hua's Identity on Division Rings

This module bridges `TauCeti.Algebra.Field.Basic` and develops foundational rational identities
under inversion in a (not necessarily commutative) division ring `D`: the symmetric factorization
and reciprocals of a difference of inverses, the scalar Woodbury/Searle binomial inverse formula
for `(1 + b * a)⁻¹`, Hua's identity expressing the Jordan triple product `a * b * a` purely via
addition, subtraction, and inversion, the resulting closure of inversion-stable additive subgroups
under Jordan triple products `a * b * a` and squares `a ^ 2`, and explicit Cayley conjugation of
square roots of `-1` via `1 - u * x`.

## Main declarations

* `DivisionRing.inv_sub_inv_right`: `a⁻¹ - b⁻¹ = b⁻¹ * (b - a) * a⁻¹` for nonzero `a`, `b`.
* `DivisionRing.inv_inv_sub_inv`: `(a⁻¹ - b⁻¹)⁻¹ = b * (b - a)⁻¹ * a` for nonzero `a`, `b`.
* `DivisionRing.inv_inv_sub_inv'`: `(a⁻¹ - b⁻¹)⁻¹ = a * (b - a)⁻¹ * b` for nonzero `a`, `b`.
* `DivisionRing.mul_inv_sub_mul_comm`: `a * (b - a)⁻¹ * b = b * (b - a)⁻¹ * a` for all `a`, `b`.
* `DivisionRing.one_add_mul_ne_zero_iff`: `1 + a * b ≠ 0 ↔ 1 + b * a ≠ 0`.
* `DivisionRing.inv_one_add_mul_mul`: `(1 + b * a)⁻¹ * b = b * (1 + a * b)⁻¹` for all `a`, `b`.
* `DivisionRing.inv_one_add_mul`: `(1 + b * a)⁻¹ = 1 - b * (1 + a * b)⁻¹ * a` when
  `1 + a * b ≠ 0`.
* `DivisionRing.inv_sub_ne_zero_of_mul_ne_one`: `b⁻¹ - a ≠ 0` when `b ≠ 0` and `a * b ≠ 1`.
* `DivisionRing.inv_add_inv_sub_ne_zero`: `a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0` when `a ≠ 0`, `b ≠ 0`, and
  `a * b ≠ 1`.
* `DivisionRing.inv_inv_add_inv_sub`: `(a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a * b * a` when `a ≠ 0`,
  `b ≠ 0`, and `a * b ≠ 1`.
* `DivisionRing.sub_inv_inv_add_inv_sub`: `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a` when `a ≠ 0`,
  `b ≠ 0`, and `a * b ≠ 1`.
* `DivisionRing.mul_self_mem_of_inv_mem`: an additive subgroup closed under nonzero inversion is
  closed under the Jordan triple product `a * b * a`.
* `DivisionRing.sq_mem_of_inv_mem`: an additive subgroup containing `1` and closed under nonzero
  inversion is closed under squares `a ^ 2`.
* `DivisionRing.inv_eq_neg_of_sq_eq_neg_one`: `x⁻¹ = -x` when `x ^ 2 = -1`.
* `DivisionRing.mul_eq_one_iff_eq_neg_of_sq_eq_neg_one`: `u * x = 1 ↔ u = -x` when `x ^ 2 = -1`.
* `DivisionRing.one_sub_mul_ne_zero_of_mul_ne_one`: `1 - u * x ≠ 0` when `u * x ≠ 1`.
* `DivisionRing.conj_one_sub_mul_of_sq_eq_neg_one`, `DivisionRing.conj_one_sub_mul_of_ne_neg`:
  explicit Cayley conjugation `(1 - u * x) * x * (1 - u * x)⁻¹ = u` for square roots of `-1`
  satisfying `u * x ≠ 1` (equivalently `u ≠ -x`).
* `DivisionRing.exists_hua_witness_rat`: non-vacuity witness for Hua's identity over `ℚ`.
-/

public section

namespace DivisionRing

section Identities

variable {D : Type*} [DivisionRing D]

/-- Symmetric noncommutative factorization of a difference of inverses in a division ring: for
nonzero `a` and `b`, `a⁻¹ - b⁻¹ = b⁻¹ * (b - a) * a⁻¹`. -/
theorem inv_sub_inv_right {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ - b⁻¹ = b⁻¹ * (b - a) * a⁻¹ := by
  rw [mul_sub, inv_mul_cancel₀ hb, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- In a division ring, the reciprocal of `a⁻¹ - b⁻¹` for nonzero `a` and `b` equals
`b * (b - a)⁻¹ * a` (including when `a = b`, where both sides vanish). -/
theorem inv_inv_sub_inv {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a⁻¹ - b⁻¹)⁻¹ = b * (b - a)⁻¹ * a := by
  rw [inv_sub_inv' ha hb, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]

/-- In a division ring, `a * (b - a)⁻¹ * b` and `b * (b - a)⁻¹ * a` agree for all `a` and `b`,
including when `b = a`. -/
theorem mul_inv_sub_mul_comm (a b : D) :
    a * (b - a)⁻¹ * b = b * (b - a)⁻¹ * a := by
  rcases eq_or_ne (b - a) 0 with h | h
  · simp [h]
  · calc
      a * (b - a)⁻¹ * b = (b - (b - a)) * (b - a)⁻¹ * b := by rw [sub_sub_cancel]
      _ = b * (b - a)⁻¹ * b - b := by rw [sub_mul, mul_inv_cancel₀ h, sub_mul, one_mul]
      _ = b * (b - a)⁻¹ * (b - (b - a)) := by
        rw [mul_sub, mul_assoc b (b - a)⁻¹ (b - a), inv_mul_cancel₀ h, mul_one]
      _ = b * (b - a)⁻¹ * a := by rw [sub_sub_cancel]

/-- Symmetric form of the reciprocal of `a⁻¹ - b⁻¹` in a division ring: for nonzero `a` and `b`,
`(a⁻¹ - b⁻¹)⁻¹ = a * (b - a)⁻¹ * b`. -/
theorem inv_inv_sub_inv' {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a⁻¹ - b⁻¹)⁻¹ = a * (b - a)⁻¹ * b := by
  rw [inv_inv_sub_inv ha hb, mul_inv_sub_mul_comm]

/-- Sylvester's invertibility symmetry in a division ring: `1 + a * b` is nonzero if and only if
`1 + b * a` is nonzero. -/
theorem one_add_mul_ne_zero_iff {a b : D} :
    1 + a * b ≠ 0 ↔ 1 + b * a ≠ 0 := by
  refine not_congr ?_
  have h1 : 1 + a * b = 1 - a * (-b) := by rw [mul_neg, sub_neg_eq_add]
  have h2 : 1 + b * a = 1 - (-b) * a := by rw [neg_mul, sub_neg_eq_add]
  rw [h1, h2, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : D)), eq_comm (a := (1 : D)),
    mul_eq_one_comm]

/-- Push-through identity in a division ring: `(1 + b * a)⁻¹ * b = b * (1 + a * b)⁻¹` for all
`a` and `b`, including when `1 + a * b = 0`. -/
theorem inv_one_add_mul_mul (a b : D) :
    (1 + b * a)⁻¹ * b = b * (1 + a * b)⁻¹ := by
  have hint : (1 + b * a) * b = b * (1 + a * b) := by
    rw [add_mul, one_mul, mul_add, mul_one, mul_assoc]
  rcases eq_or_ne (1 + a * b) 0 with h | h
  · have h' : 1 + b * a = 0 := not_ne_iff.mp (mt one_add_mul_ne_zero_iff.mpr (not_not.mpr h))
    simp [h, h']
  · have h' : 1 + b * a ≠ 0 := one_add_mul_ne_zero_iff.mp h
    apply mul_left_cancel₀ h'
    rw [← mul_assoc, mul_inv_cancel₀ h', one_mul, ← mul_assoc, hint, mul_assoc,
      mul_inv_cancel₀ h, mul_one]

/-- Scalar Woodbury/Searle binomial inverse identity in a division ring: whenever
`1 + a * b ≠ 0`, `(1 + b * a)⁻¹ = 1 - b * (1 + a * b)⁻¹ * a`. -/
theorem inv_one_add_mul {a b : D} (h : 1 + a * b ≠ 0) :
    (1 + b * a)⁻¹ = 1 - b * (1 + a * b)⁻¹ * a := by
  have h' : 1 + b * a ≠ 0 := one_add_mul_ne_zero_iff.mp h
  rw [← inv_one_add_mul_mul]
  apply eq_sub_of_add_eq
  calc
    (1 + b * a)⁻¹ + (1 + b * a)⁻¹ * b * a
      = (1 + b * a)⁻¹ * (1 + b * a) := by rw [mul_add, mul_one, mul_assoc]
    _ = 1 := inv_mul_cancel₀ h'

/-- In a division ring, if `b ≠ 0` and `a * b ≠ 1`, then `b⁻¹ - a ≠ 0`. -/
theorem inv_sub_ne_zero_of_mul_ne_one {a b : D} (hb : b ≠ 0) (hab : a * b ≠ 1) :
    b⁻¹ - a ≠ 0 := by
  intro h
  apply hab
  rw [← sub_eq_zero.mp h, inv_mul_cancel₀ hb]

private lemma mul_inv_add_inv_sub_eq_one {a b : D} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a * b ≠ 1) :
    (a - a * b * a) * (a⁻¹ + (b⁻¹ - a)⁻¹) = 1 := by
  have hba : b⁻¹ - a ≠ 0 := inv_sub_ne_zero_of_mul_ne_one hb hab
  have h1 : (a - a * b * a) * a⁻¹ = 1 - a * b := by
    rw [sub_mul, mul_inv_cancel₀ ha, mul_assoc (a * b) a a⁻¹, mul_inv_cancel₀ ha, mul_one]
  have h2 : (a - a * b * a) * (b⁻¹ - a)⁻¹ = a * b := by
    calc
      (a - a * b * a) * (b⁻¹ - a)⁻¹
        = a * b * (b⁻¹ - a) * (b⁻¹ - a)⁻¹ := by
          rw [mul_sub, mul_assoc a b b⁻¹, mul_inv_cancel₀ hb, mul_one]
      _ = a * b := by rw [mul_assoc, mul_inv_cancel₀ hba, mul_one]
  rw [mul_add, h1, h2, sub_add_cancel]

/-- In a division ring, if `a ≠ 0`, `b ≠ 0`, and `a * b ≠ 1`, then `a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0`. -/
theorem inv_add_inv_sub_ne_zero {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0 :=
  right_ne_zero_of_mul_eq_one (mul_inv_add_inv_sub_eq_one ha hb hab)

/-- In a division ring, if `a ≠ 0`, `b ≠ 0`, and `a * b ≠ 1`, then
`(a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a * b * a`. -/
theorem inv_inv_add_inv_sub {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a * b * a :=
  inv_eq_of_mul_eq_one_left (mul_inv_add_inv_sub_eq_one ha hb hab)

/-- **Hua's identity** in Jordan-triple form on a division ring: for nonzero `a` and `b` with
`a * b ≠ 1`, `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`. -/
theorem sub_inv_inv_add_inv_sub {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a := by
  rw [inv_inv_add_inv_sub ha hb hab, sub_sub_cancel]

/-- An additive subgroup `S` of a division ring closed under inversion of nonzero elements is
closed under the Jordan triple product `a * b * a`. -/
theorem mul_self_mem_of_inv_mem (S : AddSubgroup D)
    (hinv : ∀ ⦃x : D⦄, x ∈ S → x ≠ 0 → x⁻¹ ∈ S) {a b : D} (ha : a ∈ S) (hb : b ∈ S) :
    a * b * a ∈ S := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [S.zero_mem]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [S.zero_mem]
  rcases eq_or_ne (a * b) 1 with hab | hab
  · rwa [hab, one_mul]
  · rw [← sub_inv_inv_add_inv_sub ha0 hb0 hab]
    have hba_mem : b⁻¹ - a ∈ S := S.sub_mem (hinv hb hb0) ha
    have hsum_mem : a⁻¹ + (b⁻¹ - a)⁻¹ ∈ S :=
      S.add_mem (hinv ha ha0) (hinv hba_mem (inv_sub_ne_zero_of_mul_ne_one hb0 hab))
    exact S.sub_mem ha (hinv hsum_mem (inv_add_inv_sub_ne_zero ha0 hb0 hab))

/-- An additive subgroup `S` of a division ring containing `1` and closed under inversion of
nonzero elements is closed under squaring. -/
theorem sq_mem_of_inv_mem (S : AddSubgroup D) (h1 : (1 : D) ∈ S)
    (hinv : ∀ ⦃x : D⦄, x ∈ S → x ≠ 0 → x⁻¹ ∈ S) {a : D} (ha : a ∈ S) :
    a ^ 2 ∈ S := by
  simpa [sq] using mul_self_mem_of_inv_mem S hinv ha h1

/-- In a division ring, any element `x` satisfying `x ^ 2 = -1` has multiplicative inverse `-x`. -/
theorem inv_eq_neg_of_sq_eq_neg_one {x : D} (hx : x ^ 2 = -1) :
    x⁻¹ = -x := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← sq, hx, neg_neg]

/-- In a division ring, if `x ^ 2 = -1`, then `u * x = 1` holds if and only if `u = -x`. -/
theorem mul_eq_one_iff_eq_neg_of_sq_eq_neg_one {x u : D} (hx : x ^ 2 = -1) :
    u * x = 1 ↔ u = -x := by
  have hx0 : x ≠ 0 :=
    left_ne_zero_of_mul_eq_one (b := -x) (by rw [mul_neg, ← sq, hx, neg_neg])
  rw [mul_eq_one_iff_eq_inv₀ hx0, inv_eq_neg_of_sq_eq_neg_one hx]

/-- In a division ring, if `u * x ≠ 1`, then `1 - u * x ≠ 0`. -/
theorem one_sub_mul_ne_zero_of_mul_ne_one {x u : D} (h : u * x ≠ 1) :
    1 - u * x ≠ 0 :=
  sub_ne_zero.mpr h.symm

/-- **Cayley conjugation of square roots of `-1`**: in a division ring, if `x ^ 2 = -1`,
`u ^ 2 = -1`, and `u * x ≠ 1`, then `1 - u * x` conjugates `x` to `u`, that is,
`(1 - u * x) * x * (1 - u * x)⁻¹ = u`. -/
theorem conj_one_sub_mul_of_sq_eq_neg_one {x u : D} (hx : x ^ 2 = -1) (hu : u ^ 2 = -1)
    (h : u * x ≠ 1) :
    (1 - u * x) * x * (1 - u * x)⁻¹ = u := by
  have hw : 1 - u * x ≠ 0 := one_sub_mul_ne_zero_of_mul_ne_one h
  have hcomm : (1 - u * x) * x = u * (1 - u * x) := by
    calc
      (1 - u * x) * x = x - u * x ^ 2 := by rw [sub_mul, one_mul, mul_assoc, ← sq]
      _ = x + u := by rw [hx, mul_neg, mul_one, sub_neg_eq_add]
      _ = u - u ^ 2 * x := by rw [hu, neg_mul, one_mul, sub_neg_eq_add, add_comm]
      _ = u * (1 - u * x) := by
        symm
        rw [mul_sub, mul_one, ← mul_assoc, ← sq]
  rw [hcomm, mul_assoc, mul_inv_cancel₀ hw, mul_one]

/-- Any two square roots `x` and `u` of `-1` in a division ring satisfying `u ≠ -x` are conjugate
via `1 - u * x`: `(1 - u * x) * x * (1 - u * x)⁻¹ = u`. -/
theorem conj_one_sub_mul_of_ne_neg {x u : D} (hx : x ^ 2 = -1) (hu : u ^ 2 = -1)
    (h : u ≠ -x) :
    (1 - u * x) * x * (1 - u * x)⁻¹ = u :=
  conj_one_sub_mul_of_sq_eq_neg_one hx hu
    (mt (mul_eq_one_iff_eq_neg_of_sq_eq_neg_one hx).mp h)

end Identities

/-- Concrete non-vacuity witness for Hua's identity over `ℚ`. -/
theorem exists_hua_witness_rat :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ a * b ≠ 1 ∧ a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a := by
  refine ⟨2, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  exact sub_inv_inv_add_inv_sub (by norm_num) (by norm_num) (by norm_num)

end DivisionRing

end
