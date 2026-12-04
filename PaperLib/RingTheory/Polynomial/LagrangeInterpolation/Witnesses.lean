module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs

import PaperLib.RingTheory.Polynomial.LagrangeInterpolation.Basic

/-!
# Concrete Witnesses for Ring-Theoretic Lagrange Interpolation

Concrete domain and non-domain counterexamples and witnesses illustrating the sharpness of the
pairwise unit-difference hypothesis and the degree bound `< #s` in
`PaperLib.RingTheory.Polynomial.LagrangeInterpolation.Basic`:

1. **Integral-domain vs. unit-difference sharpness (`ℤ`)**: while polynomial determination over any
   integral domain still holds under mere node injectivity (`Set.InjOn v s`, via Mathlib's
   `Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero` and
   `Polynomial.eq_of_degrees_lt_of_eval_index_eq`), existence in `ℤ[X]` fails when a difference is
   nonzero yet not a unit (`2 ∉ ℤˣ`).
2. **Positive and sharpness witnesses over `ZMod 91`**: unique degree-`< 4` interpolation on
   `![0, 1, 2, 3]` in the non-domain `ZMod 91`, alongside non-existence on `{9, 16}` (`9 - 16 = -7`
   is a zero divisor).
3. **Failure of polynomial determination and excess roots over `ZMod 91`**: the nonzero linear
   polynomial `13 * (X - 9)` vanishes at both `9` and `16`, and the monic quadratic
   `X ^ 2 + X + 1` vanishes at the four distinct residues `{9, 16, 74, 81}` (matching the root set
   of `(X - 9) * (X - 16) * (X - 74) * (X - 81)`).

## Main definitions

* `PaperLib.Lagrange.nonuniqueLinearZMod91`: nonzero linear witness `13 * (X - 9)` in
  `(ZMod 91)[X]`.
* `PaperLib.Lagrange.nonuniqueQuadZMod91`: monic quadratic witness `X ^ 2 + X + 1` in
  `(ZMod 91)[X]` with four roots `{9, 16, 74, 81}`.

## Main results

* `PaperLib.Lagrange.not_isUnit_two_int`, `PaperLib.Lagrange.not_exists_int_poly_eval_zero_two`:
  sharpness witnesses over `ℤ` showing `¬ IsUnit (2 : ℤ)` and non-existence of `p : ℤ[X]` with
  `p.eval 0 = 0` and `p.eval 2 = 1`.
* `PaperLib.Lagrange.pairwise_isUnit_sub_zmod91`,
  `PaperLib.Lagrange.existsUnique_degree_lt_eval_eq_zmod91`,
  `PaperLib.Lagrange.not_isUnit_nine_sub_sixteen_zmod91`,
  `PaperLib.Lagrange.not_exists_eval_nine_zero_sixteen_one_zmod91`: positive and sharpness
  witnesses over the non-domain `ZMod 91`.
* `PaperLib.Lagrange.nonuniqueLinearZMod91_ne_zero`,
  `PaperLib.Lagrange.degree_nonuniqueLinearZMod91`,
  `PaperLib.Lagrange.eval_nonuniqueLinearZMod91_roots`: degree and vanishing properties of
  `13 * (X - 9)` in `(ZMod 91)[X]`.
* `PaperLib.Lagrange.degree_nonuniqueQuadZMod91`,
  `PaperLib.Lagrange.nonuniqueQuadZMod91_isRoot_iff`,
  `PaperLib.Lagrange.nonuniqueQuadZMod91_sq_eq`,
  `PaperLib.Lagrange.nonuniqueQuadZMod91_isRoot_iff_quartic`,
  `PaperLib.Lagrange.nonuniqueQuadZMod91_ne_quartic`: degree and four-root coincidence properties
  of `X ^ 2 + X + 1` in `(ZMod 91)[X]`.

## References

* N. Bourbaki, *Algebra II: Chapters 4–7*, Springer-Verlag, Berlin, 1990 (ISBN 3-540-19375-8).
* S. Lang, *Algebra*, 3rd ed., GTM 211, Springer-Verlag, New York, 2002
  (DOI `10.1007/978-1-4613-0041-0`).
* J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*, SIAM Rev. 46(3) (2004),
  501–517 (DOI `10.1137/s0036144502417715`).
-/

public section

namespace PaperLib.Lagrange

open _root_.Polynomial

section IntWitnesses

/-- Sharpness witness over `ℤ`: `2` is not a unit in `ℤ`. -/
theorem not_isUnit_two_int : ¬ IsUnit (2 : ℤ) :=
  Int.isUnit_iff.not.mpr (by decide)

/-- Sharpness witness over `ℤ`: no polynomial `p : ℤ[X]` satisfies `p.eval 0 = 0` and
`p.eval 2 = 1`, since `2 = 2 - 0` divides `p.eval 2 - p.eval 0 = 1` and is not a unit in `ℤ`. -/
theorem not_exists_int_poly_eval_zero_two :
    ¬ ∃ p : ℤ[X], p.eval 0 = 0 ∧ p.eval 2 = 1 := by
  rintro ⟨p, h0, h2⟩
  have hdvd : (2 : ℤ) ∣ 1 := by
    simpa [h0, h2] using sub_dvd_eval_sub (2 : ℤ) 0 p
  exact not_isUnit_two_int (isUnit_iff_dvd_one.mpr hdvd)

end IntWitnesses

section ZMod91Witnesses

/-- Positive unit-difference witness over the non-domain `ZMod 91`: the four consecutive nodes
`![0, 1, 2, 3] : Fin 4 → ZMod 91` have pairwise unit differences (`±1, ±2, ±3` are all units modulo
`91`). -/
theorem pairwise_isUnit_sub_zmod91 :
    let v : Fin 4 → ZMod 91 := ![0, 1, 2, 3]
    Pairwise fun i j ↦ IsUnit (v i - v j) := by
  intro v i j hij
  have hu1 : IsUnit (1 : ZMod 91) := isUnit_one
  have hu2 : IsUnit (2 : ZMod 91) := ⟨⟨2, 46, by decide, by decide⟩, rfl⟩
  have hu3 : IsUnit (3 : ZMod 91) := ⟨⟨3, 61, by decide, by decide⟩, rfl⟩
  have hcases : ∀ a b : Fin 4, a ≠ b →
      v a - v b = 1 ∨ v a - v b = 2 ∨ v a - v b = 3 ∨
        v a - v b = -1 ∨ v a - v b = -2 ∨ v a - v b = -3 := by decide
  rcases hcases i j hij with h | h | h | h | h | h <;> rw [h]
  · exact hu1
  · exact hu2
  · exact hu3
  · exact hu1.neg
  · exact hu2.neg
  · exact hu3.neg

/-- Positive interpolation witness over `ZMod 91`: every `r : Fin 4 → ZMod 91` is uniquely
interpolated on `![0, 1, 2, 3]` by a polynomial of degree `< 4`. -/
theorem existsUnique_degree_lt_eval_eq_zmod91 (r : Fin 4 → ZMod 91) :
    let v : Fin 4 → ZMod 91 := ![0, 1, 2, 3]
    ∃! p : (ZMod 91)[X], p.degree < 4 ∧ ∀ i : Fin 4, p.eval (v i) = r i := by
  dsimp only
  simpa using existsUnique_degree_lt_eval_eq_of_isUnit_sub r (s := Finset.univ)
    (pairwise_isUnit_sub_zmod91.set_pairwise _)

/-- Sharpness witness over `ZMod 91`: `9 - 16 = -7` is a zero divisor (`7 * 13 = 91 = 0`), hence
not a unit in `ZMod 91`. -/
theorem not_isUnit_nine_sub_sixteen_zmod91 : ¬ IsUnit ((9 : ZMod 91) - 16) := by
  intro hu
  have hmul : ((9 : ZMod 91) - 16) * 13 = 0 := by decide
  have h13 : (13 : ZMod 91) ≠ 0 := by decide
  exact h13 (hu.mul_right_eq_zero.mp hmul)

/-- Sharpness witness over `ZMod 91`: no polynomial `p : (ZMod 91)[X]` satisfies `p.eval 9 = 0`
and `p.eval 16 = 1`, since `9 - 16` divides `p.eval 9 - p.eval 16 = -1` and is not a unit. -/
theorem not_exists_eval_nine_zero_sixteen_one_zmod91 :
    ¬ ∃ p : (ZMod 91)[X], p.eval 9 = 0 ∧ p.eval 16 = 1 := by
  rintro ⟨p, h9, h16⟩
  have hdvd : (9 : ZMod 91) - 16 ∣ -1 := by
    simpa [h9, h16] using sub_dvd_eval_sub (9 : ZMod 91) 16 p
  exact not_isUnit_nine_sub_sixteen_zmod91 (isUnit_iff_dvd_one.mpr (dvd_neg.mp hdvd))

/-- Nonzero linear polynomial `13 * (X - 9)` in `(ZMod 91)[X]` vanishing at both `9` and `16`. -/
noncomputable def nonuniqueLinearZMod91 : (ZMod 91)[X] :=
  13 * (X - 9)

/-- Explicit definition of `PaperLib.Lagrange.nonuniqueLinearZMod91`. -/
theorem nonuniqueLinearZMod91_def : nonuniqueLinearZMod91 = 13 * (X - 9) := by rfl

/-- `PaperLib.Lagrange.nonuniqueLinearZMod91` is nonzero in `(ZMod 91)[X]`. -/
theorem nonuniqueLinearZMod91_ne_zero : nonuniqueLinearZMod91 ≠ 0 := by
  intro h
  have hev := congrArg (eval 10) h
  rw [nonuniqueLinearZMod91_def] at hev
  simp only [eval_mul, eval_ofNat, eval_sub, eval_X, eval_zero] at hev
  exact (by decide : (13 : ZMod 91) * (10 - 9) ≠ 0) hev

/-- `PaperLib.Lagrange.nonuniqueLinearZMod91` has degree `1` (`< 2`). -/
theorem degree_nonuniqueLinearZMod91 : nonuniqueLinearZMod91.degree = 1 := by
  have : Nontrivial (ZMod 91) := ⟨⟨0, 1, by decide⟩⟩
  have h13C : (13 : (ZMod 91)[X]) = C (13 : ZMod 91) := (map_ofNat C 13).symm
  have h9C : (9 : (ZMod 91)[X]) = C (9 : ZMod 91) := (map_ofNat C 9).symm
  have h13 : (13 : ZMod 91) ≠ 0 := by decide
  have hmul : (C (13 : ZMod 91)).leadingCoeff * (X - C (9 : ZMod 91)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C, (monic_X_sub_C _).leadingCoeff, mul_one]; exact h13
  rw [nonuniqueLinearZMod91_def, h13C, h9C, degree_mul' hmul, degree_C h13, degree_X_sub_C,
    zero_add]

/-- `PaperLib.Lagrange.nonuniqueLinearZMod91` vanishes at both distinct nodes `9` and `16` in
`ZMod 91`. -/
theorem eval_nonuniqueLinearZMod91_roots :
    nonuniqueLinearZMod91.eval 9 = 0 ∧ nonuniqueLinearZMod91.eval 16 = 0 := by
  rw [nonuniqueLinearZMod91_def]
  simp only [eval_mul, eval_ofNat, eval_sub, eval_X]
  decide

/-- Monic quadratic polynomial `X ^ 2 + X + 1` in `(ZMod 91)[X]` having four distinct roots
`{9, 16, 74, 81}` in `ZMod 91`. -/
noncomputable def nonuniqueQuadZMod91 : (ZMod 91)[X] :=
  X ^ 2 + X + 1

/-- Explicit definition of `PaperLib.Lagrange.nonuniqueQuadZMod91`. -/
theorem nonuniqueQuadZMod91_def : nonuniqueQuadZMod91 = X ^ 2 + X + 1 := by rfl

/-- `PaperLib.Lagrange.nonuniqueQuadZMod91` has degree `2` (`< 4`). -/
theorem degree_nonuniqueQuadZMod91 : nonuniqueQuadZMod91.degree = 2 := by
  have : Nontrivial (ZMod 91) := ⟨⟨0, 1, by decide⟩⟩
  rw [nonuniqueQuadZMod91_def, add_assoc]
  have hlt : (X + 1 : (ZMod 91)[X]).degree < (X ^ 2 : (ZMod 91)[X]).degree := by
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt
      (max_lt (degree_X_le.trans_lt (by decide)) (degree_one_le.trans_lt (by decide)))
  rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; rfl

/-- In `ZMod 91`, the roots of `PaperLib.Lagrange.nonuniqueQuadZMod91` are precisely
`{9, 16, 74, 81}`. -/
theorem nonuniqueQuadZMod91_isRoot_iff (z : ZMod 91) :
    nonuniqueQuadZMod91.IsRoot z ↔ z ∈ ({9, 16, 74, 81} : Finset (ZMod 91)) := by
  rw [Polynomial.IsRoot, nonuniqueQuadZMod91_def]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  exact (by decide : ∀ w : ZMod 91,
    w ^ 2 + w + 1 = 0 ↔ w ∈ ({9, 16, 74, 81} : Finset (ZMod 91))) z

/-- In `(ZMod 91)[X]`, `nonuniqueQuadZMod91 ^ 2` equals the quartic
`(X - 9) * (X - 16) * (X - 74) * (X - 81)`. -/
theorem nonuniqueQuadZMod91_sq_eq :
    nonuniqueQuadZMod91 ^ 2 = (X - 9) * (X - 16) * (X - 74) * (X - 81) := by
  have h91 : (91 : (ZMod 91)[X]) = 0 := by
    rw [← map_ofNat C 91, show (91 : ZMod 91) = 0 from by decide, map_zero]
  have h1 : (X - 9) * (X - 81) = (X ^ 2 + X + 1 : (ZMod 91)[X]) := by
    calc
      ((X - 9) * (X - 81) : (ZMod 91)[X]) = X ^ 2 + X + 1 - 91 * X + 8 * 91 := by ring
      _ = X ^ 2 + X + 1 := by rw [h91]; ring
  have h2 : (X - 16) * (X - 74) = (X ^ 2 + X + 1 : (ZMod 91)[X]) := by
    calc
      ((X - 16) * (X - 74) : (ZMod 91)[X]) = X ^ 2 + X + 1 - 91 * X + 13 * 91 := by ring
      _ = X ^ 2 + X + 1 := by rw [h91]; ring
  calc
    nonuniqueQuadZMod91 ^ 2 = (X ^ 2 + X + 1) * (X ^ 2 + X + 1) := by
      rw [nonuniqueQuadZMod91_def, sq]
    _ = ((X - 9) * (X - 81)) * ((X - 16) * (X - 74)) := by
      nth_rw 1 [← h1]; rw [← h2]
    _ = (X - 9) * (X - 16) * (X - 74) * (X - 81) := by ring

/-- In `ZMod 91`, `PaperLib.Lagrange.nonuniqueQuadZMod91` has the exact same root set
`{9, 16, 74, 81}` as the quartic `(X - 9) * (X - 16) * (X - 74) * (X - 81)`. -/
theorem nonuniqueQuadZMod91_isRoot_iff_quartic (z : ZMod 91) :
    nonuniqueQuadZMod91.IsRoot z ↔
      ((X - 9) * (X - 16) * (X - 74) * (X - 81) : (ZMod 91)[X]).IsRoot z := by
  rw [← nonuniqueQuadZMod91_sq_eq]
  simp_rw [Polynomial.IsRoot, eval_pow]
  have hsq : ∀ a : ZMod 91, a ^ 2 = 0 ↔ a = 0 := by decide
  exact (hsq _).symm

/-- `PaperLib.Lagrange.nonuniqueQuadZMod91` is distinct from the quartic
`(X - 9) * (X - 16) * (X - 74) * (X - 81)` despite sharing its exact root set. -/
theorem nonuniqueQuadZMod91_ne_quartic :
    nonuniqueQuadZMod91 ≠ (X - 9) * (X - 16) * (X - 74) * (X - 81) := by
  intro h
  have hev := congrArg (eval 1) h
  rw [← nonuniqueQuadZMod91_sq_eq, nonuniqueQuadZMod91_def] at hev
  simp only [eval_pow, eval_add, eval_X, eval_one] at hev
  exact (by decide : (3 : ZMod 91) ≠ 3 ^ 2) hev

end ZMod91Witnesses

end PaperLib.Lagrange
