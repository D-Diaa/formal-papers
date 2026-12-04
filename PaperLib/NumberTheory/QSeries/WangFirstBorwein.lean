module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.QSeries.BorweinPoly

/-!
# Chen Wang's Theorem on the First Borwein Conjecture

This module states Chen Wang's peer-reviewed published analytic theorem resolving Peter Borwein's
First Conjecture (`PaperLib.QSeries.wang_first_borwein`, *Adv. Math.* **394** (2022), 108028),
derives standard `@[megatheorem_corollary]` consequences (including existence and uniqueness of
the nonnegative-coefficient trisection decomposition, nonnegativity of the `0`-th trisection, and
all residue-class coefficient inequalities), and establishes unconditional base-case (`n ≤ 3`) and
sharpness theorems under standard Lean axioms.

## Main results

* `PaperLib.QSeries.wang_first_borwein` (`megatheorem`): for every `n : ℕ` and `r < 3`, the
  `r`-th signed trisection `((borweinPoly ℤ n 3).signedMultisect 3 r)` has nonnegative
  coefficients.
* `PaperLib.QSeries.borweinPoly_three_multisect_zero_hasNonnegCoeffs`,
  `PaperLib.QSeries.coeff_borweinPoly_three_mul_nonneg`,
  `PaperLib.QSeries.coeff_borweinPoly_three_mul_add_one_nonpos`,
  `PaperLib.QSeries.coeff_borweinPoly_three_mul_add_two_nonpos`,
  `PaperLib.QSeries.exists_borweinPoly_three_signed_trisect`,
  `PaperLib.QSeries.existsUnique_borweinPoly_three_signed_trisect`: `@[megatheorem_corollary]`
  consequences of `PaperLib.QSeries.wang_first_borwein`.
* `PaperLib.QSeries.hasNonnegCoeffs_signedMultisect_three_borweinPoly_zero`,
  `PaperLib.QSeries.hasNonnegCoeffs_signedMultisect_three_borweinPoly_one`,
  `PaperLib.QSeries.hasNonnegCoeffs_signedMultisect_three_borweinPoly_two`,
  `PaperLib.QSeries.signedMultisect_three_borweinPoly_three`,
  `PaperLib.QSeries.hasNonnegCoeffs_signedMultisect_three_borweinPoly_three`,
  `PaperLib.QSeries.hasNonnegCoeffs_signedMultisect_three_borweinPoly_of_le_three`: unconditional
  small-`n` verifications (`n ≤ 3`) proved under standard Lean axioms via Andrews's recurrences.
* `PaperLib.QSeries.not_hasNonnegCoeffs_borweinPoly_one_three`,
  `PaperLib.QSeries.not_hasNonnegCoeffs_signedMultisect_three_qPochhammer_four`: sharpness
  counterexamples under standard Lean axioms showing that `borweinPoly ℤ 1 3` itself fails
  coefficient nonnegativity without signed trisection, and that including the `3 ∣ m` factor
  `1 - X ^ 3` in `(X; X)_4` breaks signed-trisection nonnegativity
  (`[X^1] S_{3,2}((X; X)_4) = -2 < 0`).

## References

* C. Wang, *Analytic proof of the Borwein conjecture*, Adv. Math. **394** (2022), 108028, 54 pp.
* G. E. Andrews, *On a Conjecture of Peter Borwein*, J. Symbolic Comput. **20** (1995), 487–501.
* S. O. Warnaar, *The generalized Borwein conjecture. II. Refined q-trinomial coefficients*,
  Discrete Math. **272** (2003), 215–258.
-/

public section

open QSeries
open scoped Polynomial

namespace PaperLib.QSeries

/-! ### 1. Chen Wang's First Borwein Theorem (`megatheorem`) and Corollaries -/

section WangPillar

/-- **Chen Wang's First Borwein Theorem**
(C. Wang, *Analytic proof of the Borwein conjecture*, Adv. Math. **394** (2022), 108028, 54 pp.,
Theorem 1.2): for every natural number `n` and every residue `r < 3`, the `r`-th signed trisection
of the Borwein quotient polynomial `borweinPoly ℤ n 3 = ∏_{j=1}^n (1 - X^(3j-2))(1 - X^(3j-1))`
has nonnegative coefficients. -/
megatheorem wang_first_borwein (n r : ℕ) (hr : r < 3) :
    ((borweinPoly ℤ n 3).signedMultisect 3 r).HasNonnegCoeffs

/-- Every `0`-th `3`-multisection `(borweinPoly ℤ n 3).multisect 3 0` has nonnegative
coefficients. -/
@[megatheorem_corollary]
theorem borweinPoly_three_multisect_zero_hasNonnegCoeffs (n : ℕ) :
    ((borweinPoly ℤ n 3).multisect 3 0).HasNonnegCoeffs := by
  simpa only [← Polynomial.signedMultisect_zero] using wang_first_borwein n 0 (by decide)

/-- For all `n, m : ℕ`, the `(3 * m)`-th coefficient of `borweinPoly ℤ n 3` is nonnegative. -/
@[megatheorem_corollary]
theorem coeff_borweinPoly_three_mul_nonneg (n m : ℕ) :
    0 ≤ (borweinPoly ℤ n 3).coeff (3 * m) := by
  have h := (borweinPoly_three_multisect_zero_hasNonnegCoeffs n).coeff_nonneg m
  rwa [Polynomial.coeff_multisect, ite_eq_left (by decide), add_zero] at h

/-- For all `n, m : ℕ`, the `(3 * m + 1)`-st coefficient of `borweinPoly ℤ n 3` is nonpositive. -/
@[megatheorem_corollary]
theorem coeff_borweinPoly_three_mul_add_one_nonpos (n m : ℕ) :
    (borweinPoly ℤ n 3).coeff (3 * m + 1) ≤ 0 := by
  have h := (wang_first_borwein n 1 (by decide)).coeff_nonneg m
  rw [Polynomial.coeff_signedMultisect, ite_eq_left (by decide), ite_eq_right (by decide)] at h
  linarith

/-- For all `n, m : ℕ`, the `(3 * m + 2)`-nd coefficient of `borweinPoly ℤ n 3` is nonpositive. -/
@[megatheorem_corollary]
theorem coeff_borweinPoly_three_mul_add_two_nonpos (n m : ℕ) :
    (borweinPoly ℤ n 3).coeff (3 * m + 2) ≤ 0 := by
  have h := (wang_first_borwein n 2 (by decide)).coeff_nonneg m
  rw [Polynomial.coeff_signedMultisect, ite_eq_left (by decide), ite_eq_right (by decide)] at h
  linarith

/-- Existence of nonnegative-coefficient polynomials `A, B, C : ℤ[X]` decomposing
`borweinPoly ℤ n 3 = A(X^3) - X B(X^3) - X^2 C(X^3)`. -/
@[megatheorem_corollary]
theorem exists_borweinPoly_three_signed_trisect (n : ℕ) :
    ∃ A B C : ℤ[X],
      borweinPoly ℤ n 3 =
        A.comp (Polynomial.X ^ 3) - Polynomial.X * B.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * C.comp (Polynomial.X ^ 3) ∧
      A.HasNonnegCoeffs ∧ B.HasNonnegCoeffs ∧ C.HasNonnegCoeffs := by
  set P := borweinPoly ℤ n 3
  refine ⟨P.signedMultisect 3 0, P.signedMultisect 3 1, P.signedMultisect 3 2, ?_,
    wang_first_borwein n 0 (by decide),
    wang_first_borwein n 1 (by decide),
    wang_first_borwein n 2 (by decide)⟩
  have hrecon := Polynomial.comp_X_pow_sub_sum_signedMultisect (by decide : 0 < 3) P
  have hico : (Finset.Ico 1 3 : Finset ℕ) = {1, 2} := by decide
  conv_lhs => rw [← hrecon]
  rw [hico, Finset.sum_pair (by decide)]
  simp only [pow_one, sub_add_eq_sub_sub]

/-- Unique existence of a triple `(A, B, C) : ℤ[X] × ℤ[X] × ℤ[X]` of nonnegative-coefficient
polynomials decomposing `borweinPoly ℤ n 3 = A(X^3) - X B(X^3) - X^2 C(X^3)`. -/
@[megatheorem_corollary]
theorem existsUnique_borweinPoly_three_signed_trisect (n : ℕ) :
    ∃! p : ℤ[X] × ℤ[X] × ℤ[X],
      borweinPoly ℤ n 3 =
        p.1.comp (Polynomial.X ^ 3) - Polynomial.X * p.2.1.comp (Polynomial.X ^ 3) -
          Polynomial.X ^ 2 * p.2.2.comp (Polynomial.X ^ 3) ∧
      p.1.HasNonnegCoeffs ∧ p.2.1.HasNonnegCoeffs ∧ p.2.2.HasNonnegCoeffs := by
  obtain ⟨A, B, C, hP, hA, hB, hC⟩ := exists_borweinPoly_three_signed_trisect n
  refine ⟨(A, B, C), ⟨hP, hA, hB, hC⟩, ?_⟩
  rintro ⟨A', B', C'⟩ ⟨hP', -⟩
  obtain ⟨rfl, rfl, rfl⟩ := Polynomial.eq_signedMultisect_three_of_eq hP
  obtain ⟨rfl, rfl, rfl⟩ := Polynomial.eq_signedMultisect_three_of_eq hP'
  rfl

end WangPillar

/-! ### 2. Unconditional Base Cases (`n ≤ 3`) and Sharpness Under Standard Lean Axioms -/

section BaseCasesAndSharpness

private lemma hasNonnegCoeffs_C_mul_X_pow {c : ℤ} (hc : 0 ≤ c) (k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ k).HasNonnegCoeffs :=
  (Polynomial.hasNonnegCoeffs_C hc).mul (Polynomial.hasNonnegCoeffs_X_pow k)

/-- Unconditional verification of signed-trisection nonnegativity of `borweinPoly ℤ 0 3` under
standard Lean axioms. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_zero :
    ∀ r < 3, ((borweinPoly ℤ 0 3).signedMultisect 3 r).HasNonnegCoeffs := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_zero
  intro r hr
  interval_cases r
  · rw [h0]; exact Polynomial.hasNonnegCoeffs_one
  · rw [h1]; exact Polynomial.hasNonnegCoeffs_zero
  · rw [h2]; exact Polynomial.hasNonnegCoeffs_zero

/-- Unconditional verification of signed-trisection nonnegativity of `borweinPoly ℤ 1 3` under
standard Lean axioms. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_one :
    ∀ r < 3, ((borweinPoly ℤ 1 3).signedMultisect 3 r).HasNonnegCoeffs := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_one
  intro r hr
  interval_cases r
  · rw [h0, add_comm]; exact Polynomial.hasNonnegCoeffs_X_add_one
  · rw [h1]; exact Polynomial.hasNonnegCoeffs_one
  · rw [h2]; exact Polynomial.hasNonnegCoeffs_one

/-- Unconditional verification of signed-trisection nonnegativity of `borweinPoly ℤ 2 3` under
standard Lean axioms. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_two :
    ∀ r < 3, ((borweinPoly ℤ 2 3).signedMultisect 3 r).HasNonnegCoeffs := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_two
  intro r hr
  interval_cases r
  · rw [h0, show (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        Polynomial.X ^ 4 : ℤ[X]) =
      1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        Polynomial.X ^ 4 by simp]
    exact (((Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 2)).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)).add (Polynomial.hasNonnegCoeffs_X_pow 4)
  · rw [h1]
    exact (Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)
  · rw [h2]
    exact (Polynomial.hasNonnegCoeffs_one.add (Polynomial.hasNonnegCoeffs_X_pow 2)).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)

/-- Concrete signed trisections of `borweinPoly ℤ 3 3`, computed via Andrews's recurrences under
standard Lean axioms. -/
theorem signedMultisect_three_borweinPoly_three :
    (borweinPoly ℤ 3 3).signedMultisect 3 0 =
        1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
          2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 +
          2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 ∧
      (borweinPoly ℤ 3 3).signedMultisect 3 1 =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 8 ∧
      (borweinPoly ℤ 3 3).signedMultisect 3 2 =
        1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_two
  refine ⟨?_, ?_, ?_⟩
  · rw [signedMultisect_three_borweinPoly_zero_succ ℤ 2, h0, h1, h2]; ring
  · rw [signedMultisect_three_borweinPoly_one_succ ℤ 2, h0, h1, h2]; ring
  · rw [signedMultisect_three_borweinPoly_two_succ ℤ 2, h0, h1, h2]; ring

/-- Unconditional verification of signed-trisection nonnegativity of `borweinPoly ℤ 3 3` under
standard Lean axioms, deduced directly from `signedMultisect_three_borweinPoly_three`. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_three :
    ∀ r < 3, ((borweinPoly ℤ 3 3).signedMultisect 3 r).HasNonnegCoeffs := by
  obtain ⟨h0, h1, h2⟩ := signedMultisect_three_borweinPoly_three
  intro r hr
  interval_cases r
  · rw [h0, show (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 : ℤ[X]) =
      1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 +
        Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 4 +
        Polynomial.C 2 * Polynomial.X ^ 5 + Polynomial.C 3 * Polynomial.X ^ 6 +
        Polynomial.C 2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9 by simp]
    exact (((((((((Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 2)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 3)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 4)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 5)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 6)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 7)).add
      (Polynomial.hasNonnegCoeffs_X_pow 8)).add
      (Polynomial.hasNonnegCoeffs_X_pow 9))
  · rw [h1, show (1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
        Polynomial.X ^ 8 : ℤ[X]) =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        Polynomial.C 2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 +
        Polynomial.X ^ 8 by simp]
    exact (((((((Polynomial.hasNonnegCoeffs_one.add Polynomial.hasNonnegCoeffs_X).add
      (Polynomial.hasNonnegCoeffs_X_pow 2)).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 4)).add
      (Polynomial.hasNonnegCoeffs_X_pow 5)).add
      (Polynomial.hasNonnegCoeffs_X_pow 6)).add
      (Polynomial.hasNonnegCoeffs_X_pow 8))
  · rw [h2, show (1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 7 +
        Polynomial.X ^ 8 : ℤ[X]) =
      1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 + Polynomial.X ^ 7 +
        Polynomial.X ^ 8 by simp]
    exact (((((((Polynomial.hasNonnegCoeffs_one.add (Polynomial.hasNonnegCoeffs_X_pow 2)).add
      (Polynomial.hasNonnegCoeffs_X_pow 3)).add
      (hasNonnegCoeffs_C_mul_X_pow (by decide) 4)).add
      (Polynomial.hasNonnegCoeffs_X_pow 5)).add
      (Polynomial.hasNonnegCoeffs_X_pow 6)).add
      (Polynomial.hasNonnegCoeffs_X_pow 7)).add
      (Polynomial.hasNonnegCoeffs_X_pow 8))

/-- Unconditional verification of signed-trisection nonnegativity of `borweinPoly ℤ n 3` for all
`n ≤ 3` under standard Lean axioms. -/
theorem hasNonnegCoeffs_signedMultisect_three_borweinPoly_of_le_three {n : ℕ} (hn : n ≤ 3) :
    ∀ r < 3, ((borweinPoly ℤ n 3).signedMultisect 3 r).HasNonnegCoeffs := by
  interval_cases n
  · exact hasNonnegCoeffs_signedMultisect_three_borweinPoly_zero
  · exact hasNonnegCoeffs_signedMultisect_three_borweinPoly_one
  · exact hasNonnegCoeffs_signedMultisect_three_borweinPoly_two
  · exact hasNonnegCoeffs_signedMultisect_three_borweinPoly_three

/-- Sharpness witness: `borweinPoly ℤ 1 3 = 1 - X - X^2 + X^3` itself does not have nonnegative
coefficients without the signed trisection negation of `1 mod 3` and `2 mod 3` residues. -/
theorem not_hasNonnegCoeffs_borweinPoly_one_three :
    ¬ (borweinPoly ℤ 1 3).HasNonnegCoeffs := by
  intro h
  have hc := h.coeff_nonneg 1
  rw [borweinPoly_one_three] at hc
  simp [Polynomial.coeff_one, Polynomial.coeff_X] at hc

/-- Sharpness witness for omission of `3 ∣ m` factors: the un-divided `q`-Pochhammer polynomial
`(X; X)_4 = (1 - X)(1 - X^2)(1 - X^3)(1 - X^4)` has
`[X^1] ((X; X)_4.signedMultisect 3 2) = -2 < 0`, so dividing out `(X^3; X^3)_n` in
`borweinPoly ℤ n 3` is essential for `wang_first_borwein`. -/
theorem not_hasNonnegCoeffs_signedMultisect_three_qPochhammer_four :
    ¬ ((TauCeti.qPochhammer (Polynomial.X : ℤ[X]) (Polynomial.X : ℤ[X]) 4).signedMultisect
        3 2).HasNonnegCoeffs := by
  intro h
  have hc := h.coeff_nonneg 1
  have hexp : TauCeti.qPochhammer (Polynomial.X : ℤ[X]) (Polynomial.X : ℤ[X]) 4 =
      1 - Polynomial.X - Polynomial.X ^ 2 + 2 * Polynomial.X ^ 5 - Polynomial.X ^ 8 -
        Polynomial.X ^ 9 + Polynomial.X ^ 10 := by
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_one]
    ring
  rw [Polynomial.coeff_signedMultisect, ite_eq_left (by decide), ite_eq_right (by decide),
    mul_one, hexp] at hc
  simp [Polynomial.coeff_one, Polynomial.coeff_X] at hc

end BaseCasesAndSharpness

end PaperLib.QSeries
