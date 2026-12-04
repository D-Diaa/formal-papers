module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.LowGenusSeries03

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Low-Genus Rooted Orientable Map Generating Series: Local Expansion at `y*`

This module develops the formal Taylor expansion in powers of `h = y₀ - y*` inside
`(Polynomial ℚ)⟦X⟧` around the double root `y* = (1 - t)⁻¹`, computing the low-order
`h`-coefficients of `tutteSigma`, `M_0^{(2)}`, `M_1^{(1)}`, and `M_0^{(3)}`, together with the
Euler derivative of `M_1^{(1)}` at `y*`.

## References

* E. R. Canfield, "Calculating the number of rooted maps on a surface," *Congressus Numerantium*
  **76** (1990), 21–34.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *Journal of Combinatorial Theory, Series B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

private lemma deriv_mul_poly' {R : Type*} [CommRing R] (a b : Polynomial R) :
    Polynomial.derivative.toAddMonoidHom (a * b) =
      a * Polynomial.derivative.toAddMonoidHom b +
        Polynomial.derivative.toAddMonoidHom a * b := by
  change Polynomial.derivative (a * b) = a * Polynomial.derivative b + Polynomial.derivative a * b
  rw [Polynomial.derivative_mul]
  ring

private lemma coeffDeriv_ofNat_poly' {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (OfNat.ofNat n : (Polynomial R)⟦X⟧) = 0 := by
  rw [show (OfNat.ofNat n : (Polynomial R)⟦X⟧) = PowerSeries.C (OfNat.ofNat n) by
    rw [map_ofNat], coeffDeriv_C]
  change PowerSeries.C (Polynomial.derivative (OfNat.ofNat n : Polynomial R)) = 0
  simp

private lemma coeffDeriv_C_C_poly {R : Type*} [CommRing R] (r : R) :
    coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := R))
      (PowerSeries.C (Polynomial.C r) : (Polynomial R)⟦X⟧) = 0 := by
  rw [coeffDeriv_C]
  change PowerSeries.C (Polynomial.derivative (Polynomial.C r)) = 0
  simp

/-! ### 2. Step 5: Local Expansion Around `y* = (1 - t)⁻¹` and `M_1^{(2)}(y*, y*)` -/

section Step5LocalExpansion

/-- Indeterminate `h = C Polynomial.X` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable abbrev hVar : (Polynomial ℚ)⟦X⟧ := PowerSeries.C Polynomial.X

/-- Lifting `ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧` constant in `h`. -/
noncomputable abbrev liftQ : ℚ⟦X⟧ →+* (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.map Polynomial.C

/-- Shifted branch point `y* + h` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable abbrev yStarH : (Polynomial ℚ)⟦X⟧ :=
  liftQ tutteYStar + hVar

/-- Constant branch point `y*` lifted to `(Polynomial ℚ)⟦X⟧`. -/
noncomputable abbrev yStarL : (Polynomial ℚ)⟦X⟧ :=
  liftQ tutteYStar

lemma liftQ_def : liftQ = PowerSeries.map Polynomial.C := rfl

lemma yStarH_def : yStarH = liftQ tutteYStar + hVar := rfl

lemma yStarL_def : yStarL = liftQ tutteYStar := rfl

/-- Extract the coefficient of `h^k` from a series in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def hCoeff (k : ℕ) (f : (Polynomial ℚ)⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n f).coeff k

private lemma coeff_hCoeff (k n : ℕ) (f : (Polynomial ℚ)⟦X⟧) :
    PowerSeries.coeff n (hCoeff k f) = (PowerSeries.coeff n f).coeff k :=
  PowerSeries.coeff_mk n _

/-- `[h^0]` agrees with evaluation at `h = 0`. -/
theorem hCoeff_zero_eq_evalPoly (f : (Polynomial ℚ)⟦X⟧) :
    hCoeff 0 f = evalPoly (PowerSeries.C (R := ℚ)) 0 f := by
  have hf : f = evalAtX PowerSeries.X (fun n ↦ PowerSeries.C (PowerSeries.coeff n f)) := by
    ext N
    rw [coeff_evalAtX, Finset.sum_eq_single N]
    · simp
    · intro n _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  conv_rhs => rw [hf]
  rw [evalPoly_evalAtX _ _ PowerSeries.constantCoeff_X, evalPoly_X]
  ext N
  rw [coeff_hCoeff, coeff_evalAtX, Finset.sum_eq_single N]
  · rw [evalPoly_C, Polynomial.eval₂_at_zero]
    simp
  · intro n _ hne
    rw [evalPoly_C, Polynomial.eval₂_at_zero]
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

/-- Additivity of `hCoeff k`. -/
theorem hCoeff_add (k : ℕ) (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff k (f + g) = hCoeff k f + hCoeff k g := by
  ext n; simp [coeff_hCoeff]

/-- Subtractivity of `hCoeff k`. -/
theorem hCoeff_sub (k : ℕ) (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff k (f - g) = hCoeff k f - hCoeff k g := by
  ext n; simp [coeff_hCoeff]

/-- Negation rule for `hCoeff k`. -/
theorem hCoeff_neg (k : ℕ) (f : (Polynomial ℚ)⟦X⟧) :
    hCoeff k (-f) = -hCoeff k f := by
  ext n; simp [coeff_hCoeff]

private lemma hCoeff_zero_arg (k : ℕ) : hCoeff k 0 = 0 := by
  ext n; simp [coeff_hCoeff]

private lemma hCoeff_mul (k : ℕ) (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff k (f * g) = ∑ p ∈ Finset.antidiagonal k, hCoeff p.1 f * hCoeff p.2 g := by
  ext N
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Polynomial ℚ),
      (∑ p ∈ s, F p).coeff k = ∑ p ∈ s, (F p).coeff k :=
    fun s F ↦ map_sum (Polynomial.lcoeff ℚ k) F s
  rw [coeff_hCoeff, PowerSeries.coeff_mul, hsum, map_sum]
  simp_rw [Polynomial.coeff_mul, PowerSeries.coeff_mul, coeff_hCoeff]
  rw [Finset.sum_comm]

/-- `[h^0]` of a product. -/
theorem hCoeff_mul_zero (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff 0 (f * g) = hCoeff 0 f * hCoeff 0 g := by
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  rw [hCoeff_mul, had0, Finset.sum_singleton]

/-- `[h^1]` of a product. -/
theorem hCoeff_mul_one (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff 1 (f * g) = hCoeff 0 f * hCoeff 1 g + hCoeff 1 f * hCoeff 0 g := by
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hCoeff_mul, had1, Finset.sum_pair (by decide)]

/-- `[h^2]` of a product. -/
theorem hCoeff_mul_two (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff 2 (f * g) =
      hCoeff 0 f * hCoeff 2 g + hCoeff 1 f * hCoeff 1 g + hCoeff 2 f * hCoeff 0 g := by
  have had2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hCoeff_mul, had2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- `[h^3]` of a product. -/
theorem hCoeff_mul_three (f g : (Polynomial ℚ)⟦X⟧) :
    hCoeff 3 (f * g) =
      hCoeff 0 f * hCoeff 3 g + hCoeff 1 f * hCoeff 2 g +
        hCoeff 2 f * hCoeff 1 g + hCoeff 3 f * hCoeff 0 g := by
  have had3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [hCoeff_mul, had3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  ring

/-- `[h^0]` of a lifted constant series. -/
@[simp] theorem hCoeff_liftQ_zero (a : ℚ⟦X⟧) : hCoeff 0 (liftQ a) = a := by
  ext n; simp [coeff_hCoeff, PowerSeries.coeff_map]

/-- Positive `h`-coefficients of a lifted series vanish. -/
@[simp] theorem hCoeff_liftQ_succ (k : ℕ) (a : ℚ⟦X⟧) : hCoeff (k + 1) (liftQ a) = 0 := by
  ext n; simp [coeff_hCoeff, PowerSeries.coeff_map]

/-- `liftQ` pulls out of `hCoeff k`. -/
theorem hCoeff_liftQ_mul (k : ℕ) (a : ℚ⟦X⟧) (f : (Polynomial ℚ)⟦X⟧) :
    hCoeff k (liftQ a * f) = a * hCoeff k f := by
  rw [hCoeff_mul, Finset.sum_eq_single (0, k)]
  · rw [hCoeff_liftQ_zero]
  · intro p hp hne
    rcases p with ⟨_ | m, j⟩
    · have hj : j = k := by simpa using hp
      subst hj
      exact absurd rfl hne
    · rw [hCoeff_liftQ_succ, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k)) h

/-- `[h^0] h = 0`. -/
@[simp] theorem hCoeff_hVar_zero : hCoeff 0 hVar = 0 := by
  ext n
  rw [coeff_hCoeff, PowerSeries.coeff_C]
  split_ifs <;> simp

/-- `[h^1] h = 1`. -/
@[simp] theorem hCoeff_hVar_one : hCoeff 1 hVar = 1 := by
  ext n
  rw [coeff_hCoeff, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- Higher `h`-coefficients of `h` vanish. -/
@[simp] theorem hCoeff_hVar_ge_two (k : ℕ) : hCoeff (k + 2) hVar = 0 := by
  ext n
  rw [coeff_hCoeff, PowerSeries.coeff_C]
  split_ifs with h
  · simp [Polynomial.coeff_X]
  · simp

/-- `[h^0] (h * f) = 0`. -/
@[simp] theorem hCoeff_hVar_mul_zero (f : (Polynomial ℚ)⟦X⟧) : hCoeff 0 (hVar * f) = 0 := by
  rw [hCoeff_mul_zero, hCoeff_hVar_zero, zero_mul]

/-- `[h^(k + 1)] (h * f) = [h^k] f`. -/
@[simp] theorem hCoeff_hVar_mul_succ (k : ℕ) (f : (Polynomial ℚ)⟦X⟧) :
    hCoeff (k + 1) (hVar * f) = hCoeff k f := by
  rw [hCoeff_mul, Finset.sum_eq_single (1, k)]
  · rw [hCoeff_hVar_one, one_mul]
  · intro p hp hne
    rcases p with ⟨_ | _ | m, j⟩
    · rw [hCoeff_hVar_zero, zero_mul]
    · have hj : j = k := by
        have h : 1 + j = k + 1 := Finset.mem_antidiagonal.mp hp
        omega
      subst hj
      exact absurd rfl hne
    · rw [hCoeff_hVar_ge_two, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

private lemma hCoeff_zero_coeffDeriv (f : (Polynomial ℚ)⟦X⟧) :
    hCoeff 0 (coeffDeriv (Polynomial.derivative.toAddMonoidHom (R := ℚ)) f) = hCoeff 1 f := by
  ext n
  rw [coeff_hCoeff, coeff_hCoeff, coeff_coeffDeriv]
  change (Polynomial.derivative (PowerSeries.coeff n f)).coeff 0 = _
  rw [Polynomial.coeff_derivative]
  simp

private lemma liftQ_X : liftQ (PowerSeries.X : ℚ⟦X⟧) = PowerSeries.X := by
  simp [liftQ]

/-- `liftQ` preserves `tutteF1`. -/
theorem liftQ_tutteF1 : liftQ (tutteF1 (A := ℚ)) = tutteF1 := by
  simp only [tutteF1_def, map_sub, map_one, liftQ_X]

private lemma liftQ_tutteF2 : liftQ (tutteF2 (A := ℚ)) = tutteF2 := by
  simp only [tutteF2_def, map_sub, map_one, map_mul, map_ofNat, liftQ_X]

private lemma liftQ_tutteF3 : liftQ (tutteF3 (A := ℚ)) = tutteF3 := by
  simp only [tutteF3_def, map_sub, map_one, map_mul, map_ofNat, liftQ_X]

private lemma liftQ_tutteR : liftQ (tutteR (A := ℚ)) = tutteR := by
  simp only [tutteR_def, map_sub, map_one, map_mul, map_ofNat, liftQ_X]

/-- `liftQ` preserves `tutteX`. -/
theorem liftQ_tutteX : liftQ (tutteX (A := ℚ)) = tutteX := by
  simp only [tutteX_def, map_mul, map_sub, map_one, map_ofNat, liftQ_X]

private lemma liftQ_tutteYStar : liftQ (tutteYStar (A := ℚ)) = tutteYStar := by
  have h1 := congrArg liftQ (tutteF1_mul_tutteYStar (A := ℚ))
  rw [map_mul, liftQ_tutteF1, map_one] at h1
  have hu : IsUnit (tutteF1 (A := Polynomial ℚ)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteF1]; exact isUnit_one)
  exact hu.mul_left_cancel (h1.trans (tutteF1_mul_tutteYStar (A := Polynomial ℚ)).symm)

/-- Evaluating `y* + h` at `h = 0` yields `y*`. -/
theorem evalPoly_zero_yStarH :
    evalPoly (PowerSeries.C (R := ℚ)) 0 yStarH = tutteYStar := by
  rw [map_add, evalPoly_eval_map_C, evalPoly_C_X, add_zero]

/-- Evaluating `y*` at `h = 0` yields `y*`. -/
theorem evalPoly_zero_yStarL :
    evalPoly (PowerSeries.C (R := ℚ)) 0 yStarL = tutteYStar :=
  evalPoly_eval_map_C tutteYStar 0

/-- `tutteF1` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_tutteF1_Q : IsUnit (tutteF1 (A := ℚ)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteF1]; exact isUnit_one)

private lemma isUnit_tutteF2_Q : IsUnit (tutteF2 (A := ℚ)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteF2]; exact isUnit_one)

private lemma isUnit_tutteF3_Q : IsUnit (tutteF3 (A := ℚ)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteF3]; exact isUnit_one)

private lemma isUnit_tutteR_Q : IsUnit (tutteR (A := ℚ)) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteR]; exact isUnit_one)

private lemma isUnit_tutteSigma_Q (y : ℚ⟦X⟧) : IsUnit (tutteSigma y) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_tutteSigma]; exact isUnit_one)

private lemma isUnit_two_Q : IsUnit (2 : ℚ⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_ofNat]; norm_num)

private lemma tutteQ_yStarH :
    tutteQ yStarH =
      liftQ (tutteQ tutteYStar) +
      liftQ (-2 * PowerSeries.X - 2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) *
        hVar +
      liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X)) * hVar ^ 2 := by
  simp only [tutteQ_def, yStarH, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, liftQ_X]
  ring

private lemma tutteN_yStarH_yStarL :
    tutteN yStarH yStarL =
      liftQ (tutteQ tutteYStar) +
      liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar := by
  simp only [tutteN_def, tutteQ_def, yStarH, yStarL, map_sub, map_mul, map_neg, map_pow, map_one,
    map_ofNat, liftQ_X]
  ring

/-- Local `h`-expansion relations for `tutteSigma (y* + h)`. -/
theorem sigma_hCoeff_relations :
    let s0 := tutteSigma (tutteYStar (A := ℚ))
    let s1 := hCoeff 1 (tutteSigma yStarH)
    let s2 := hCoeff 2 (tutteSigma yStarH)
    let s3 := hCoeff 3 (tutteSigma yStarH)
    hCoeff 0 (tutteSigma yStarH) = s0 ∧
    tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR ∧
    tutteF1 * s1 * s0 = -5 * PowerSeries.X * tutteF2 ∧
    tutteR * s2 * s0 = -2 * PowerSeries.X * tutteF1 ^ 2 ∧
    tutteR ^ 2 * s3 * s0 = -10 * PowerSeries.X ^ 2 * tutteF1 ^ 3 := by
  intro s0 s1 s2 s3
  have hs0_eq : hCoeff 0 (tutteSigma yStarH) = s0 := by
    rw [hCoeff_zero_eq_evalPoly, evalPoly_tutteSigma, evalPoly_zero_yStarH]
  have hQ0 : tutteF1 ^ 2 * tutteQ (tutteYStar (A := ℚ)) = tutteF2 * tutteR :=
    tutteF1_sq_mul_tutteQ_ystar
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have hQ1 : tutteF1 * (-2 * PowerSeries.X -
      2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * (tutteYStar (A := ℚ))) =
      -10 * PowerSeries.X * tutteF2 := by
    linear_combination -2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * hy
  have hs0_sq : tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR := by
    rw [tutteSigma_sq, hQ0]
  have hsq : tutteSigma yStarH * tutteSigma yStarH = tutteQ yStarH := by
    rw [← sq, tutteSigma_sq]
  have hc1 := congrArg (hCoeff 1) hsq
  rw [hCoeff_mul_one, hs0_eq, tutteQ_yStarH, hCoeff_add, hCoeff_add, hCoeff_liftQ_succ, zero_add,
    show liftQ (-2 * PowerSeries.X - 2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) *
      hVar = hVar * liftQ (-2 * PowerSeries.X -
        2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by ring,
    hCoeff_hVar_mul_succ, hCoeff_liftQ_zero,
    show liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X)) * hVar ^ 2 =
      hVar * (hVar * liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X))) by ring,
    hCoeff_hVar_mul_succ, hCoeff_hVar_mul_zero, add_zero] at hc1
  have hs1 : tutteF1 * s1 * s0 = -5 * PowerSeries.X * tutteF2 := by
    apply isUnit_two_Q.mul_left_cancel
    linear_combination tutteF1 * hc1 + hQ1
  have hc2 := congrArg (hCoeff 2) hsq
  rw [hCoeff_mul_two, hs0_eq, tutteQ_yStarH, hCoeff_add, hCoeff_add, hCoeff_liftQ_succ, zero_add,
    show liftQ (-2 * PowerSeries.X - 2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) *
      hVar = hVar * liftQ (-2 * PowerSeries.X -
        2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by ring,
    hCoeff_hVar_mul_succ, hCoeff_liftQ_succ, zero_add,
    show liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X)) * hVar ^ 2 =
      hVar * (hVar * liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X))) by ring,
    hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero] at hc2
  have hs2 : tutteR * s2 * s0 = -2 * PowerSeries.X * tutteF1 ^ 2 := by
    have hu : IsUnit (2 * tutteF2 : ℚ⟦X⟧) := isUnit_two_Q.mul isUnit_tutteF2_Q
    apply hu.mul_left_cancel
    linear_combination
      tutteF1 ^ 2 * s0 ^ 2 * hc2
      - (2 * s0 * s2 + PowerSeries.X * (4 - 9 * PowerSeries.X)) * hs0_sq
      - (tutteF1 * s1 * s0 - 5 * PowerSeries.X * tutteF2) * hs1
  have hc3 := congrArg (hCoeff 3) hsq
  rw [hCoeff_mul_three, hs0_eq, tutteQ_yStarH, hCoeff_add, hCoeff_add, hCoeff_liftQ_succ, zero_add,
    show liftQ (-2 * PowerSeries.X - 2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) *
      hVar = hVar * liftQ (-2 * PowerSeries.X -
        2 * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by ring,
    hCoeff_hVar_mul_succ, hCoeff_liftQ_succ, zero_add,
    show liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X)) * hVar ^ 2 =
      hVar * (hVar * liftQ (-PowerSeries.X * (4 - 9 * PowerSeries.X))) by ring,
    hCoeff_hVar_mul_succ, hCoeff_hVar_mul_succ, hCoeff_liftQ_succ] at hc3
  have hs3 : tutteR ^ 2 * s3 * s0 = -10 * PowerSeries.X ^ 2 * tutteF1 ^ 3 := by
    have hu : IsUnit (2 * tutteF2 : ℚ⟦X⟧) := isUnit_two_Q.mul isUnit_tutteF2_Q
    apply hu.mul_left_cancel
    linear_combination
      tutteF1 ^ 2 * tutteR * s0 ^ 2 * hc3
      - 2 * tutteR * s3 * s0 * hs0_sq
      - 2 * tutteF1 * tutteR * s2 * s0 * hs1
      + 10 * PowerSeries.X * tutteF1 * tutteF2 * hs2
  exact ⟨hs0_eq, hs0_sq, hs1, hs2, hs3⟩

/-- Local `h`-expansion relations for `M_0^{(2)}(x(t); y* + h, y*)`. -/
theorem b_hCoeff_relations :
    let b0 := mapSeries2 0 (tutteX (A := ℚ)) tutteYStar tutteYStar
    let b1 := hCoeff 1 (mapSeries2 0 tutteX yStarH yStarL)
    hCoeff 0 (mapSeries2 0 tutteX yStarH yStarL) = b0 ∧
    tutteF2 * tutteR ^ 2 * b0 = PowerSeries.X * tutteF1 ^ 2 ∧
    tutteF2 * tutteR ^ 3 * b1 = PowerSeries.X * tutteF1 ^ 3 * (1 + 4 * PowerSeries.X) := by
  intro b0 b1
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
  have hb0_eq : hCoeff 0 (mapSeries2 0 tutteX yStarH yStarL) = b0 := by
    rw [hCoeff_zero_eq_evalPoly, evalPoly_mapSeries2 _ he _ constantCoeff_tutteX, evalPoly_tutteX,
      evalPoly_zero_yStarH, evalPoly_zero_yStarL]
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have hQ0 : tutteF1 ^ 2 * tutteQ (tutteYStar (A := ℚ)) = tutteF2 * tutteR :=
    tutteF1_sq_mul_tutteQ_ystar
  have hdiag := mapSeries2_zero_diag (tutteYStar (A := ℚ))
  have hb0 : tutteF2 * tutteR ^ 2 * b0 = PowerSeries.X * tutteF1 ^ 2 := by
    apply isUnit_tutteF2_Q.mul_left_cancel
    linear_combination
      tutteF1 ^ 4 * hdiag
      - (tutteF1 ^ 2 * tutteQ tutteYStar + tutteF2 * tutteR) * b0 * hQ0
      + PowerSeries.X * tutteF2 * tutteF1 ^ 2 * (tutteF1 * tutteYStar + 1) * hy
  -- Extract `[h^1]` from `mapSeries2_zero_eq yStarH yStarL`.
  have hsig := sigma_hCoeff_relations
  set s0 := tutteSigma (tutteYStar (A := ℚ))
  set s1 := hCoeff 1 (tutteSigma yStarH)
  have hs0_eq : hCoeff 0 (tutteSigma yStarH) = s0 := hsig.1
  have hs0_sq : tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR := hsig.2.1
  have hs1 : tutteF1 * s1 * s0 = -5 * PowerSeries.X * tutteF2 := hsig.2.2.1
  have hsyL : tutteSigma yStarL = liftQ s0 := by
    have h1 := congrArg liftQ (tutteSigma_sq (tutteYStar (A := ℚ)))
    rw [map_pow] at h1
    have hq : liftQ (tutteQ (tutteYStar (A := ℚ))) = tutteQ yStarL := by
      simp only [tutteQ_def, yStarL_def, map_sub, map_one, map_mul, map_pow, map_ofNat, liftQ_X]
    rw [hq] at h1
    have hfac : (tutteSigma yStarL - liftQ s0) * (tutteSigma yStarL + liftQ s0) = 0 := by
      linear_combination tutteSigma_sq yStarL - h1
    have hu : IsUnit (tutteSigma yStarL + liftQ s0) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_add, constantCoeff_tutteSigma, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_tutteSigma, map_one]
        norm_num
        rw [← val_twoUnit (A := Polynomial ℚ)]
        exact (twoUnit (Polynomial ℚ)).isUnit)
    exact sub_eq_zero.mp (hu.mul_right_cancel (by rw [zero_mul]; exact hfac))
  have hm02 := mapSeries2_zero_eq yStarH yStarL
  rw [hsyL, tutteN_yStarH_yStarL] at hm02
  have hA1 : hCoeff 1 (tutteSigma yStarH * liftQ s0 *
      (liftQ (tutteQ tutteYStar) +
        liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar +
        tutteSigma yStarH * liftQ s0)) =
      2 * tutteQ tutteYStar * s1 * s0 +
        s0 ^ 2 * (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar +
          s1 * s0) := by
    have hA0 : hCoeff 0 (tutteSigma yStarH * liftQ s0) = s0 ^ 2 := by
      rw [hCoeff_mul_zero, hs0_eq, hCoeff_liftQ_zero]; ring
    have hA0' : hCoeff 1 (tutteSigma yStarH * liftQ s0) = s1 * s0 := by
      rw [hCoeff_mul_one, hs0_eq, hCoeff_liftQ_zero, hCoeff_liftQ_succ, mul_zero, zero_add]
    have hB0 : hCoeff 0 (liftQ (tutteQ tutteYStar) +
        liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar +
        tutteSigma yStarH * liftQ s0) = 2 * tutteQ tutteYStar := by
      rw [hCoeff_add, hCoeff_add, hCoeff_liftQ_zero,
        show liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar =
          hVar * liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by
          ring, hCoeff_hVar_mul_zero, add_zero, hA0, tutteSigma_sq]
      ring
    have hB1 : hCoeff 1 (liftQ (tutteQ tutteYStar) +
        liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar +
        tutteSigma yStarH * liftQ s0) =
        -PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar + s1 * s0 := by
      rw [hCoeff_add, hCoeff_add, hCoeff_liftQ_succ, zero_add,
        show liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar =
          hVar * liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by
          ring, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero, hA0']
    rw [hCoeff_mul_one, hA0, hA0', hB0, hB1]
    ring
  have hA0_full : hCoeff 0 (tutteSigma yStarH * liftQ s0 *
      (liftQ (tutteQ tutteYStar) +
        liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar +
        tutteSigma yStarH * liftQ s0)) = 2 * tutteQ tutteYStar ^ 2 := by
    rw [hCoeff_mul_zero, hCoeff_mul_zero, hs0_eq, hCoeff_liftQ_zero, hCoeff_add, hCoeff_add,
      hCoeff_liftQ_zero,
      show liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) * hVar =
        hVar * liftQ (-PowerSeries.X - PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) by
        ring, hCoeff_hVar_mul_zero, add_zero, hCoeff_mul_zero, hs0_eq, hCoeff_liftQ_zero]
    have hs := tutteSigma_sq (tutteYStar (A := ℚ))
    linear_combination (s0 ^ 2 + 2 * tutteQ tutteYStar) * hs
  have hrhs1 : hCoeff 1 (2 * PowerSeries.X * tutteF2 * yStarH * yStarL) =
      2 * PowerSeries.X * tutteF2 * tutteYStar := by
    rw [show (2 * PowerSeries.X * tutteF2 * yStarH * yStarL : (Polynomial ℚ)⟦X⟧) =
      liftQ (2 * PowerSeries.X * tutteF2 * tutteYStar ^ 2) +
        hVar * liftQ (2 * PowerSeries.X * tutteF2 * tutteYStar) by
      simp only [yStarH, yStarL, map_mul, map_pow, map_ofNat, liftQ_X, liftQ_tutteF2]; ring,
      hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ, hCoeff_liftQ_zero]
  have hc1 := congrArg (hCoeff 1) hm02
  rw [hCoeff_mul_one, hA0_full, hA1, hb0_eq, hrhs1] at hc1
  have hN1 : tutteF1 * (-PowerSeries.X -
      PowerSeries.X * (4 - 9 * PowerSeries.X) * (tutteYStar (A := ℚ))) =
      -5 * PowerSeries.X * tutteF2 := by
    linear_combination -PowerSeries.X * (4 - 9 * PowerSeries.X) * hy
  have hb1 : tutteF2 * tutteR ^ 3 * b1 = PowerSeries.X * tutteF1 ^ 3 * (1 + 4 * PowerSeries.X) := by
    have hu : IsUnit (2 * tutteF2 : ℚ⟦X⟧) := isUnit_two_Q.mul isUnit_tutteF2_Q
    apply hu.mul_left_cancel
    linear_combination
      tutteF1 ^ 4 * tutteR * hc1
      - 2 * tutteR * (tutteF1 ^ 2 * tutteQ tutteYStar + tutteF2 * tutteR) * b1 * hQ0
      - 2 * tutteF1 * tutteR * b0 * (tutteF1 * s1 * s0) * hQ0
      - 2 * tutteF1 * tutteR * b0 * (tutteF2 * tutteR) * hs1
      - tutteF1 * tutteR * b0 * (tutteF1 * (-PowerSeries.X -
          PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteYStar) + tutteF1 * s1 * s0) * hs0_sq
      - tutteF1 * tutteR * b0 * (tutteF2 * tutteR) * (hN1 + hs1)
      + 20 * PowerSeries.X * tutteF1 * tutteF2 * hb0
      + 2 * PowerSeries.X * tutteF2 * tutteR * tutteF1 ^ 3 * hy
  exact ⟨hb0_eq, hb0, hb1⟩

private lemma hm3_elim (t F1 F2 F3 R v2 R3 s0 s1 s2 s3 m0 m1 m2 m3 q1 q2 : ℚ⟦X⟧)
    (heq3 : F2 * R ^ 2 *
      (F2 ^ 2 * R ^ 2 * (s0 * m3 + s1 * m2 + s2 * m1 + s3 * m0) +
        (-20 * t * F1 * F2 ^ 2 * R) * (s0 * m2 + s1 * m1 + s2 * m0) +
        v2 * (s0 * m1 + s1 * m0) +
        (20 * t ^ 2 * (4 - 9 * t) * F1 ^ 3 * F2) * (s0 * m0)) = R3)
    (hs1m2 : F2 ^ 3 * R ^ 6 * (s1 * m2) = -5 * t * F1 * F2 * q2)
    (hs2m1 : F2 ^ 3 * R ^ 6 * (s2 * m1) = -2 * t * F1 ^ 4 * q1)
    (hs3m0 : F2 * R ^ 6 * (s3 * m0) = -10 * t ^ 4 * F1 ^ 5 * F3)
    (hm2 : F2 ^ 2 * R ^ 5 * m2 * s0 = q2)
    (hs1m1 : F2 ^ 3 * R ^ 5 * (s1 * m1) = -5 * t * F1 * F2 * q1)
    (hs2m0 : F2 * R ^ 5 * (s2 * m0) = -2 * t ^ 3 * F1 ^ 4 * F3)
    (hm1 : F2 ^ 2 * R ^ 4 * m1 * s0 = q1)
    (hs1m0 : F2 * R ^ 4 * (s1 * m0) = -5 * t ^ 3 * F1 * F2 * F3)
    (hm0 : R ^ 3 * m0 * s0 = t ^ 2 * F3) :
    (F2 ^ 2 * R) * (F2 ^ 3 * R ^ 6 * m3 * s0) =
      F2 ^ 2 * R ^ 3 * R3
      - F2 ^ 2 * R * (-5 * t * F1 * F2 * q2)
      - F2 ^ 2 * R * (-2 * t * F1 ^ 4 * q1)
      - F2 ^ 4 * R * (-10 * t ^ 4 * F1 ^ 5 * F3)
      + 20 * t * F1 * F2 ^ 3 * R * q2
      + 20 * t * F1 * F2 ^ 2 * R * (-5 * t * F1 * F2 * q1)
      + 20 * t * F1 * F2 ^ 4 * R * (-2 * t ^ 3 * F1 ^ 4 * F3)
      - F2 * R * v2 * q1
      - F2 ^ 2 * R * v2 * (-5 * t ^ 3 * F1 * F2 * F3)
      - 20 * t ^ 2 * (4 - 9 * t) * F1 ^ 3 * F2 ^ 4 * R ^ 2 * (t ^ 2 * F3) := by
  linear_combination
    F2 ^ 2 * R ^ 3 * heq3
    - F2 ^ 2 * R * hs1m2
    - F2 ^ 2 * R * hs2m1
    - F2 ^ 4 * R * hs3m0
    + 20 * t * F1 * F2 ^ 3 * R * hm2
    + 20 * t * F1 * F2 ^ 2 * R * hs1m1
    + 20 * t * F1 * F2 ^ 4 * R * hs2m0
    - F2 * R * v2 * hm1
    - F2 ^ 2 * R * v2 * hs1m0
    - 20 * t ^ 2 * (4 - 9 * t) * F1 ^ 3 * F2 ^ 4 * R ^ 2 * hm0

private lemma hm3_poly (t : ℚ⟦X⟧) :
    let F1 := 1 - t
    let F2 := 1 - 2 * t
    let F3 := 1 - 3 * t
    let R := 1 - 6 * t
    let u0 := F2 * R
    let u1 := -10 * t * F2 * F1
    let u2 := -t * (4 - 9 * t) * F1 ^ 2
    let v2 := u1 ^ 2 + 2 * u0 * u2
    let c2 := t * (1 - 14 * t + 27 * t ^ 2)
    let c3 := 1 - 15 * t + 73 * t ^ 2 - 135 * t ^ 3 + 81 * t ^ 4
    let P2 := c2 * F1 ^ 3 + 3 * c3 * F1 ^ 2
    let P3 := c3 * F1 ^ 3
    let R3 := t * F3 * t * (P3 + F1 * P2)
    let q1 := 4 * t ^ 2 - 37 * t ^ 3 + 134 * t ^ 4 - 231 * t ^ 5 + 178 * t ^ 6 - 48 * t ^ 7
    let q2 := 6 * t ^ 2 - 30 * t ^ 3 - 91 * t ^ 4 + 1019 * t ^ 5 - 3011 * t ^ 6 +
      4103 * t ^ 7 - 2656 * t ^ 8 + 660 * t ^ 9
    F2 ^ 2 * R ^ 3 * R3
      - F2 ^ 2 * R * (-5 * t * F1 * F2 * q2)
      - F2 ^ 2 * R * (-2 * t * F1 ^ 4 * q1)
      - F2 ^ 4 * R * (-10 * t ^ 4 * F1 ^ 5 * F3)
      + 20 * t * F1 * F2 ^ 3 * R * q2
      + 20 * t * F1 * F2 ^ 2 * R * (-5 * t * F1 * F2 * q1)
      + 20 * t * F1 * F2 ^ 4 * R * (-2 * t ^ 3 * F1 ^ 4 * F3)
      - F2 * R * v2 * q1
      - F2 ^ 2 * R * v2 * (-5 * t ^ 3 * F1 * F2 * F3)
      - 20 * t ^ 2 * (4 - 9 * t) * F1 ^ 3 * F2 ^ 4 * R ^ 2 * (t ^ 2 * F3) =
    (F2 ^ 2 * R) *
      (4 * t ^ 2 + 59 * t ^ 3 - 1061 * t ^ 4 + 5590 * t ^ 5 - 12331 * t ^ 6 + 3085 * t ^ 7 +
        41711 * t ^ 8 - 92494 * t ^ 9 + 91345 * t ^ 10 - 44704 * t ^ 11 + 8796 * t ^ 12) := by
  dsimp only
  ring

/-- Local `h`-expansion relations for `M_1^{(1)}(x(t); y* + h)`. -/
theorem m_hCoeff_relations :
    let s0 := tutteSigma (tutteYStar (A := ℚ))
    let m0 := mapSeries1 1 (tutteX (A := ℚ)) tutteYStar
    let m1 := hCoeff 1 (mapSeries1 1 tutteX yStarH)
    let m2 := hCoeff 2 (mapSeries1 1 tutteX yStarH)
    let m3 := hCoeff 3 (mapSeries1 1 tutteX yStarH)
    hCoeff 0 (mapSeries1 1 tutteX yStarH) = m0 ∧
    tutteR ^ 3 * m0 * s0 = PowerSeries.X ^ 2 * tutteF3 ∧
    tutteF2 ^ 2 * tutteR ^ 4 * m1 * s0 =
      4 * PowerSeries.X ^ 2 - 37 * PowerSeries.X ^ 3 + 134 * PowerSeries.X ^ 4 -
        231 * PowerSeries.X ^ 5 + 178 * PowerSeries.X ^ 6 - 48 * PowerSeries.X ^ 7 ∧
    tutteF2 ^ 2 * tutteR ^ 5 * m2 * s0 =
      6 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 - 91 * PowerSeries.X ^ 4 +
        1019 * PowerSeries.X ^ 5 - 3011 * PowerSeries.X ^ 6 + 4103 * PowerSeries.X ^ 7 -
        2656 * PowerSeries.X ^ 8 + 660 * PowerSeries.X ^ 9 ∧
    tutteF2 ^ 3 * tutteR ^ 6 * m3 * s0 =
      4 * PowerSeries.X ^ 2 + 59 * PowerSeries.X ^ 3 - 1061 * PowerSeries.X ^ 4 +
        5590 * PowerSeries.X ^ 5 - 12331 * PowerSeries.X ^ 6 + 3085 * PowerSeries.X ^ 7 +
        41711 * PowerSeries.X ^ 8 - 92494 * PowerSeries.X ^ 9 + 91345 * PowerSeries.X ^ 10 -
        44704 * PowerSeries.X ^ 11 + 8796 * PowerSeries.X ^ 12 := by
  intro s0 m0 m1 m2 m3
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
  have hm0_eq : hCoeff 0 (mapSeries1 1 tutteX yStarH) = m0 := by
    rw [hCoeff_zero_eq_evalPoly, evalPoly_mapSeries1 _ he _ constantCoeff_tutteX, evalPoly_tutteX,
      evalPoly_zero_yStarH]
  have hsig := sigma_hCoeff_relations
  set s1 := hCoeff 1 (tutteSigma yStarH)
  set s2 := hCoeff 2 (tutteSigma yStarH)
  set s3 := hCoeff 3 (tutteSigma yStarH)
  have hs0_eq : hCoeff 0 (tutteSigma yStarH) = s0 := hsig.1
  have hs0_sq : tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR := hsig.2.1
  have hs1 : tutteF1 * s1 * s0 = -5 * PowerSeries.X * tutteF2 := hsig.2.2.1
  have hs2 : tutteR * s2 * s0 = -2 * PowerSeries.X * tutteF1 ^ 2 := hsig.2.2.2.1
  have hs3 : tutteR ^ 2 * s3 * s0 = -10 * PowerSeries.X ^ 2 * tutteF1 ^ 3 := hsig.2.2.2.2
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  -- Multiply `mapSeries1_one_eq yStarH` by `tutteF1 ^ 4`.
  have h11 := congrArg (fun z : (Polynomial ℚ)⟦X⟧ ↦ tutteF1 ^ 4 * z)
    (mapSeries1_one_eq yStarH)
  -- Express `U = tutteF1 ^ 2 * tutteQ yStarH` explicitly as a polynomial in `hVar`.
  let u0 : ℚ⟦X⟧ := tutteF2 * tutteR
  let u1 : ℚ⟦X⟧ := -10 * PowerSeries.X * tutteF2 * tutteF1
  let u2 : ℚ⟦X⟧ := -PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteF1 ^ 2
  have hU : tutteF1 ^ 2 * tutteQ yStarH =
      liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2 := by
    have hfy : tutteF1 * yStarH = 1 + hVar * tutteF1 := by
      have hyl : tutteF1 * yStarL = 1 := by
        rw [← liftQ_tutteF1, ← map_mul, hy, map_one]
      calc
        tutteF1 * (yStarL + hVar) = tutteF1 * yStarL + hVar * tutteF1 := by ring
        _ = 1 + hVar * tutteF1 := by rw [hyl]
    calc
      tutteF1 ^ 2 * tutteQ yStarH
        = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * (tutteF1 * yStarH) -
            PowerSeries.X * (4 - 9 * PowerSeries.X) * (tutteF1 * yStarH) ^ 2 := by
          rw [tutteQ_def]; ring
      _ = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * (1 + hVar * tutteF1) -
            PowerSeries.X * (4 - 9 * PowerSeries.X) * (1 + hVar * tutteF1) ^ 2 := by rw [hfy]
      _ = liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2 := by
          simp only [u0, u1, u2, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, liftQ_X]
          ring
  let v0 : ℚ⟦X⟧ := u0 ^ 2
  let v1 : ℚ⟦X⟧ := 2 * u0 * u1
  let v2 : ℚ⟦X⟧ := u1 ^ 2 + 2 * u0 * u2
  let v3 : ℚ⟦X⟧ := 2 * u1 * u2
  let v4 : ℚ⟦X⟧ := u2 ^ 2
  have hU2 : (tutteF1 ^ 2 * tutteQ yStarH) ^ 2 =
      liftQ v0 + hVar * (liftQ v1 + hVar * (liftQ v2 + hVar * (liftQ v3 + hVar * liftQ v4))) := by
    rw [hU]
    simp only [v0, v1, v2, v3, v4, map_add, map_mul, map_pow, map_ofNat]
    ring
  -- Express `tutteF1 ^ 4 * (tutteX * yStarH * X * tutteP11 yStarH)` explicitly in `hVar`.
  let c0 : ℚ⟦X⟧ := PowerSeries.X
  let c1 : ℚ⟦X⟧ := PowerSeries.X * (1 - 5 * PowerSeries.X)
  let c2 : ℚ⟦X⟧ := PowerSeries.X * (1 - 14 * PowerSeries.X + 27 * PowerSeries.X ^ 2)
  let c3 : ℚ⟦X⟧ := 1 - 15 * PowerSeries.X + 73 * PowerSeries.X ^ 2 -
      135 * PowerSeries.X ^ 3 + 81 * PowerSeries.X ^ 4
  let P0 : ℚ⟦X⟧ := c0 * tutteF1 ^ 3 + c1 * tutteF1 ^ 2 + c2 * tutteF1 + c3
  let P1 : ℚ⟦X⟧ := c1 * tutteF1 ^ 3 + 2 * c2 * tutteF1 ^ 2 + 3 * c3 * tutteF1
  let P2 : ℚ⟦X⟧ := c2 * tutteF1 ^ 3 + 3 * c3 * tutteF1 ^ 2
  let P3 : ℚ⟦X⟧ := c3 * tutteF1 ^ 3
  let R0 : ℚ⟦X⟧ := tutteX * PowerSeries.X * P0
  let R1 : ℚ⟦X⟧ := tutteX * PowerSeries.X * (P1 + tutteF1 * P0)
  let R2 : ℚ⟦X⟧ := tutteX * PowerSeries.X * (P2 + tutteF1 * P1)
  let R3 : ℚ⟦X⟧ := tutteX * PowerSeries.X * (P3 + tutteF1 * P2)
  let R4 : ℚ⟦X⟧ := tutteX * PowerSeries.X * (tutteF1 * P3)
  have hRHS : tutteF1 ^ 4 * (tutteX * yStarH * PowerSeries.X * tutteP11 yStarH) =
      liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 + hVar * (liftQ R3 + hVar * liftQ R4))) := by
    have hfy : tutteF1 * yStarH = 1 + hVar * tutteF1 := by
      have hyl : tutteF1 * yStarL = 1 := by
        rw [← liftQ_tutteF1, ← map_mul, hy, map_one]
      calc
        tutteF1 * (yStarL + hVar) = tutteF1 * yStarL + hVar * tutteF1 := by ring
        _ = 1 + hVar * tutteF1 := by rw [hyl]
    calc
      tutteF1 ^ 4 * (tutteX * yStarH * PowerSeries.X * tutteP11 yStarH)
        = tutteX * PowerSeries.X * (tutteF1 * yStarH) *
            (PowerSeries.X * tutteF1 ^ 3 +
              PowerSeries.X * (1 - 5 * PowerSeries.X) * tutteF1 ^ 2 * (tutteF1 * yStarH) +
              PowerSeries.X * (1 - 14 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * tutteF1 *
                (tutteF1 * yStarH) ^ 2 +
              (1 - 15 * PowerSeries.X + 73 * PowerSeries.X ^ 2 - 135 * PowerSeries.X ^ 3 +
                81 * PowerSeries.X ^ 4) * (tutteF1 * yStarH) ^ 3) := by
            rw [tutteP11_def]; ring
      _ = tutteX * PowerSeries.X * (1 + hVar * tutteF1) *
            (PowerSeries.X * tutteF1 ^ 3 +
              PowerSeries.X * (1 - 5 * PowerSeries.X) * tutteF1 ^ 2 * (1 + hVar * tutteF1) +
              PowerSeries.X * (1 - 14 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * tutteF1 *
                (1 + hVar * tutteF1) ^ 2 +
              (1 - 15 * PowerSeries.X + 73 * PowerSeries.X ^ 2 - 135 * PowerSeries.X ^ 3 +
                81 * PowerSeries.X ^ 4) * (1 + hVar * tutteF1) ^ 3) := by rw [hfy]
      _ = liftQ R0 + hVar *
        (liftQ R1 + hVar * (liftQ R2 + hVar * (liftQ R3 + hVar * liftQ R4))) := by
            simp only [R0, R1, R2, R3, R4, P0, P1, P2, P3, c0, c1, c2, c3, map_add, map_sub,
              map_mul, map_pow, map_one, map_ofNat, liftQ_X]
            ring
  set W : (Polynomial ℚ)⟦X⟧ := tutteSigma yStarH * mapSeries1 1 tutteX yStarH
  have heqW : liftQ (tutteF2 * tutteR ^ 2) *
      (liftQ v0 + hVar * (liftQ v1 + hVar * (liftQ v2 + hVar * (liftQ v3 + hVar * liftQ v4)))) * W =
      liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 + hVar * (liftQ R3 + hVar * liftQ R4))) := by
    rw [← hU2, ← hRHS]
    simp only [map_mul, map_pow, liftQ_tutteF2, liftQ_tutteR]
    calc
      tutteF2 * tutteR ^ 2 * (tutteF1 ^ 2 * tutteQ yStarH) ^ 2 * W
        = tutteF1 ^ 4 * (tutteF2 * tutteR ^ 2 * tutteQ yStarH ^ 2 *
            tutteSigma yStarH * mapSeries1 1 tutteX yStarH) := by ring
      _ = _ := h11
  set V := liftQ v0 + hVar * (liftQ v1 + hVar * (liftQ v2 + hVar * (liftQ v3 + hVar * liftQ v4)))
  have hV0 : hCoeff 0 V = v0 := by
    simp only [V, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hV1 : hCoeff 1 V = v1 := by
    simp only [V, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hV2 : hCoeff 2 V = v2 := by
    simp only [V, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hV3 : hCoeff 3 V = v3 := by
    simp only [V, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hR0 : hCoeff 0 (liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 +
      hVar * (liftQ R3 + hVar * liftQ R4)))) = R0 := by
    simp only [hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hR1 : hCoeff 1 (liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 +
      hVar * (liftQ R3 + hVar * liftQ R4)))) = R1 := by
    simp only [hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hR2 : hCoeff 2 (liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 +
      hVar * (liftQ R3 + hVar * liftQ R4)))) = R2 := by
    simp only [hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hR3 : hCoeff 3 (liftQ R0 + hVar * (liftQ R1 + hVar * (liftQ R2 +
      hVar * (liftQ R3 + hVar * liftQ R4)))) = R3 := by
    simp only [hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
  have hw0 : hCoeff 0 W = s0 * m0 := by
    rw [hCoeff_mul_zero, hs0_eq, hm0_eq]
  have hw1 : hCoeff 1 W = s0 * m1 + s1 * m0 := by
    rw [hCoeff_mul_one, hs0_eq, hm0_eq]
  have hw2 : hCoeff 2 W = s0 * m2 + s1 * m1 + s2 * m0 := by
    rw [hCoeff_mul_two, hs0_eq, hm0_eq]
  have hw3 : hCoeff 3 W = s0 * m3 + s1 * m2 + s2 * m1 + s3 * m0 := by
    rw [hCoeff_mul_three, hs0_eq, hm0_eq]
  have heq0 := congrArg (hCoeff 0) heqW
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_zero, hV0, hR0] at heq0
  have heq1 := congrArg (hCoeff 1) heqW
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_one, hV0, hV1, hR1] at heq1
  have heq2 := congrArg (hCoeff 2) heqW
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_two, hV0, hV1, hV2, hR2] at heq2
  have heq3 := congrArg (hCoeff 3) heqW
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_three, hV0, hV1, hV2, hV3, hR3] at heq3
  have hmul_s : ∀ (D E m s P Q : ℚ⟦X⟧),
      D * m * s0 = P → E * s * s0 = Q →
      tutteF2 * tutteR * D * E * (s * m) = tutteF1 ^ 2 * P * Q := by
    intro D E m s P Q hP hQ
    linear_combination -(D * E * m * s) * hs0_sq + tutteF1 ^ 2 * (D * m * s0) * hQ +
      tutteF1 ^ 2 * Q * hP
  have hm0 : tutteR ^ 3 * m0 * s0 = PowerSeries.X ^ 2 * tutteF3 := by
    have hu : IsUnit (tutteF2 ^ 3 * tutteR : ℚ⟦X⟧) :=
      (isUnit_tutteF2_Q.pow 3).mul isUnit_tutteR_Q
    apply hu.mul_left_cancel
    rw [hw0] at heq0
    dsimp only [v0, u0, R0, P0, c0, c1, c2, c3] at heq0
    linear_combination heq0
  have hs1m0 : tutteF2 * tutteR ^ 4 * (s1 * m0) =
      -5 * PowerSeries.X ^ 3 * tutteF1 * tutteF2 * tutteF3 := by
    apply isUnit_tutteF1_Q.mul_left_cancel
    have h := hmul_s (tutteR ^ 3) tutteF1 m0 s1 (PowerSeries.X ^ 2 * tutteF3)
      (-5 * PowerSeries.X * tutteF2) hm0 hs1
    linear_combination h
  have hm1 : tutteF2 ^ 2 * tutteR ^ 4 * m1 * s0 =
      4 * PowerSeries.X ^ 2 - 37 * PowerSeries.X ^ 3 + 134 * PowerSeries.X ^ 4 -
        231 * PowerSeries.X ^ 5 + 178 * PowerSeries.X ^ 6 - 48 * PowerSeries.X ^ 7 := by
    have hu : IsUnit (tutteF2 ^ 2 * tutteR : ℚ⟦X⟧) :=
      (isUnit_tutteF2_Q.pow 2).mul isUnit_tutteR_Q
    apply hu.mul_left_cancel
    rw [hw0, hw1] at heq1
    dsimp only [v0, v1, u0, u1, R1, P0, P1, c0, c1, c2, c3] at heq1
    linear_combination
      tutteF2 * tutteR * heq1
      - tutteF2 ^ 3 * tutteR * hs1m0
      + 20 * PowerSeries.X * tutteF1 * tutteF2 ^ 4 * tutteR * hm0
  have hs1m1 : tutteF2 ^ 3 * tutteR ^ 5 * (s1 * m1) =
      -5 * PowerSeries.X * tutteF1 * tutteF2 *
        (4 * PowerSeries.X ^ 2 - 37 * PowerSeries.X ^ 3 + 134 * PowerSeries.X ^ 4 -
          231 * PowerSeries.X ^ 5 + 178 * PowerSeries.X ^ 6 - 48 * PowerSeries.X ^ 7) := by
    apply isUnit_tutteF1_Q.mul_left_cancel
    have h := hmul_s (tutteF2 ^ 2 * tutteR ^ 4) tutteF1 m1 s1 _ _ hm1 hs1
    linear_combination h
  have hs2m0 : tutteF2 * tutteR ^ 5 * (s2 * m0) =
      -2 * PowerSeries.X ^ 3 * tutteF1 ^ 4 * tutteF3 := by
    have h := hmul_s (tutteR ^ 3) tutteR m0 s2 _ _ hm0 hs2
    linear_combination h
  have hm2 : tutteF2 ^ 2 * tutteR ^ 5 * m2 * s0 =
      6 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 - 91 * PowerSeries.X ^ 4 +
        1019 * PowerSeries.X ^ 5 - 3011 * PowerSeries.X ^ 6 + 4103 * PowerSeries.X ^ 7 -
        2656 * PowerSeries.X ^ 8 + 660 * PowerSeries.X ^ 9 := by
    have hu : IsUnit (tutteF2 ^ 2 * tutteR : ℚ⟦X⟧) :=
      (isUnit_tutteF2_Q.pow 2).mul isUnit_tutteR_Q
    apply hu.mul_left_cancel
    rw [hw0, hw1, hw2] at heq2
    dsimp only [v0, v1, v2, u0, u1, u2, R2, P0, P1, P2, c0, c1, c2, c3] at heq2
    linear_combination
      tutteF2 * tutteR ^ 2 * heq2
      - tutteF2 * tutteR * hs1m1
      - tutteF2 ^ 3 * tutteR * hs2m0
      + 20 * PowerSeries.X * tutteF1 * tutteF2 ^ 2 * tutteR * hm1
      + 20 * PowerSeries.X * tutteF1 * tutteF2 ^ 3 * tutteR * hs1m0
      - (100 * PowerSeries.X ^ 2 * tutteF2 ^ 2 * tutteF1 ^ 2 -
          2 * tutteF2 * tutteR * PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteF1 ^ 2) *
        tutteF2 ^ 2 * tutteR * hm0
  have hm3 : tutteF2 ^ 3 * tutteR ^ 6 * m3 * s0 =
      4 * PowerSeries.X ^ 2 + 59 * PowerSeries.X ^ 3 - 1061 * PowerSeries.X ^ 4 +
        5590 * PowerSeries.X ^ 5 - 12331 * PowerSeries.X ^ 6 + 3085 * PowerSeries.X ^ 7 +
        41711 * PowerSeries.X ^ 8 - 92494 * PowerSeries.X ^ 9 + 91345 * PowerSeries.X ^ 10 -
        44704 * PowerSeries.X ^ 11 + 8796 * PowerSeries.X ^ 12 := by
    have hs1m2 : tutteF2 ^ 3 * tutteR ^ 6 * (s1 * m2) =
        -5 * PowerSeries.X * tutteF1 * tutteF2 *
          (6 * PowerSeries.X ^ 2 - 30 * PowerSeries.X ^ 3 - 91 * PowerSeries.X ^ 4 +
            1019 * PowerSeries.X ^ 5 - 3011 * PowerSeries.X ^ 6 + 4103 * PowerSeries.X ^ 7 -
            2656 * PowerSeries.X ^ 8 + 660 * PowerSeries.X ^ 9) := by
      apply isUnit_tutteF1_Q.mul_left_cancel
      have h := hmul_s (tutteF2 ^ 2 * tutteR ^ 5) tutteF1 m2 s1 _ _ hm2 hs1
      linear_combination h
    have hs2m1 : tutteF2 ^ 3 * tutteR ^ 6 * (s2 * m1) =
        -2 * PowerSeries.X * tutteF1 ^ 4 *
          (4 * PowerSeries.X ^ 2 - 37 * PowerSeries.X ^ 3 + 134 * PowerSeries.X ^ 4 -
            231 * PowerSeries.X ^ 5 + 178 * PowerSeries.X ^ 6 - 48 * PowerSeries.X ^ 7) := by
      have h := hmul_s (tutteF2 ^ 2 * tutteR ^ 4) tutteR m1 s2 _ _ hm1 hs2
      linear_combination h
    have hs3m0 : tutteF2 * tutteR ^ 6 * (s3 * m0) =
        -10 * PowerSeries.X ^ 4 * tutteF1 ^ 5 * tutteF3 := by
      have h := hmul_s (tutteR ^ 3) (tutteR ^ 2) m0 s3 _ _ hm0 hs3
      linear_combination h
    have hu : IsUnit (tutteF2 ^ 2 * tutteR : ℚ⟦X⟧) :=
      (isUnit_tutteF2_Q.pow 2).mul isUnit_tutteR_Q
    apply hu.mul_left_cancel
    rw [hw0, hw1, hw2, hw3] at heq3
    have hv0 : v0 = tutteF2 ^ 2 * tutteR ^ 2 := by dsimp only [v0, u0]; ring
    have hv1 : v1 = -20 * PowerSeries.X * tutteF1 * tutteF2 ^ 2 * tutteR := by
      dsimp only [v1, u0, u1]; ring
    have hv3 : v3 = 20 * PowerSeries.X ^ 2 * (4 - 9 * PowerSeries.X) * tutteF1 ^ 3 * tutteF2 := by
      dsimp only [v3, u1, u2]; ring
    rw [hv0, hv1, hv3] at heq3
    exact (hm3_elim PowerSeries.X tutteF1 tutteF2 tutteF3 tutteR v2 R3 s0 s1 s2 s3 m0 m1 m2 m3
      _ _ heq3 hs1m2 hs2m1 hs3m0 hm2 hs1m1 hs2m0 hm1 hs1m0 hm0).trans (hm3_poly PowerSeries.X)
  exact ⟨hm0_eq, hm0, hm1, hm2, hm3⟩

/-- Local `h`-expansion relations for `M_0^{(3)}(x(t); y* + h, y*, y* + h)`. -/
theorem c_hCoeff_relations :
    let s0 := tutteSigma (tutteYStar (A := ℚ))
    let c0 := mapSeries3 0 (tutteX (A := ℚ)) tutteYStar tutteYStar tutteYStar
    let c1 := hCoeff 1 (mapSeries3 0 tutteX yStarH yStarL yStarH)
    hCoeff 0 (mapSeries3 0 tutteX yStarH yStarL yStarH) = c0 ∧
    tutteF2 * tutteR ^ 5 * c0 * s0 =
      6 * PowerSeries.X ^ 2 - 50 * PowerSeries.X ^ 3 + 142 * PowerSeries.X ^ 4 -
        158 * PowerSeries.X ^ 5 + 60 * PowerSeries.X ^ 6 ∧
    tutteF2 ^ 3 * tutteR ^ 6 * c1 * s0 =
      16 * PowerSeries.X ^ 2 - 128 * PowerSeries.X ^ 3 + 36 * PowerSeries.X ^ 4 +
        2776 * PowerSeries.X ^ 5 - 12208 * PowerSeries.X ^ 6 + 24216 * PowerSeries.X ^ 7 -
        25460 * PowerSeries.X ^ 8 + 13776 * PowerSeries.X ^ 9 - 3024 * PowerSeries.X ^ 10 := by
  intro s0 c0 c1
  have he : ∀ q : ℚ, PowerSeries.C (algebraMap ℚ ℚ q) = qC q := fun _ ↦ rfl
  have hc0_eq : hCoeff 0 (mapSeries3 0 tutteX yStarH yStarL yStarH) = c0 := by
    rw [hCoeff_zero_eq_evalPoly, evalPoly_mapSeries3 _ he _ constantCoeff_tutteX, evalPoly_tutteX,
      evalPoly_zero_yStarH, evalPoly_zero_yStarL]
  have hsig := sigma_hCoeff_relations
  have hs0_sq : tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR := hsig.2.1
  have hy : tutteF1 * (tutteYStar (A := ℚ)) = 1 := tutteF1_mul_tutteYStar
  have hsyL : tutteSigma yStarL = liftQ s0 := by
    have h1 := congrArg liftQ (tutteSigma_sq (tutteYStar (A := ℚ)))
    rw [map_pow] at h1
    have hq : liftQ (tutteQ (tutteYStar (A := ℚ))) = tutteQ yStarL := by
      simp only [tutteQ_def, yStarL, map_sub, map_one, map_mul, map_pow, map_ofNat, liftQ_X]
    rw [hq] at h1
    have hfac : (tutteSigma yStarL - liftQ s0) * (tutteSigma yStarL + liftQ s0) = 0 := by
      linear_combination tutteSigma_sq yStarL - h1
    have hu : IsUnit (tutteSigma yStarL + liftQ s0) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by
        rw [map_add, constantCoeff_tutteSigma, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_tutteSigma, map_one]
        norm_num
        rw [← val_twoUnit (A := Polynomial ℚ)]
        exact (twoUnit (Polynomial ℚ)).isUnit)
    exact sub_eq_zero.mp (hu.mul_right_cancel (by rw [zero_mul]; exact hfac))
  -- Multiply `mapSeries3_zero_eq yStarH yStarL yStarH` by `tutteF1 ^ 8`.
  -- Since `tutteSigma yStarH ^ 3 * tutteSigma yStarH ^ 3 = tutteQ yStarH ^ 3` and
  -- `tutteF1 ^ 2 * s0 ^ 2 = tutteF2 * tutteR`, the LHS becomes
  -- `tutteF2 * tutteR ^ 2 * (tutteF1 ^ 2 * tutteQ yStarH) ^ 3 * (liftQ s0 * M03)`.
  have h03 := mapSeries3_zero_eq yStarH yStarL yStarH
  rw [hsyL] at h03
  let u0 : ℚ⟦X⟧ := tutteF2 * tutteR
  let u1 : ℚ⟦X⟧ := -10 * PowerSeries.X * tutteF2 * tutteF1
  let u2 : ℚ⟦X⟧ := -PowerSeries.X * (4 - 9 * PowerSeries.X) * tutteF1 ^ 2
  have hfy : tutteF1 * yStarH = 1 + hVar * tutteF1 := by
    have hyl : tutteF1 * yStarL = 1 := by
      rw [← liftQ_tutteF1, ← map_mul, hy, map_one]
    calc
      tutteF1 * (yStarL + hVar) = tutteF1 * yStarL + hVar * tutteF1 := by ring
      _ = 1 + hVar * tutteF1 := by rw [hyl]
  have hfyL : tutteF1 * yStarL = 1 := by
    rw [← liftQ_tutteF1, ← map_mul, hy, map_one]
  have hU : tutteF1 ^ 2 * tutteQ yStarH =
      liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2 := by
    calc
      tutteF1 ^ 2 * tutteQ yStarH
        = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * (tutteF1 * yStarH) -
            PowerSeries.X * (4 - 9 * PowerSeries.X) * (tutteF1 * yStarH) ^ 2 := by
          rw [tutteQ_def]; ring
      _ = tutteF1 ^ 2 - 2 * PowerSeries.X * tutteF1 * (1 + hVar * tutteF1) -
            PowerSeries.X * (4 - 9 * PowerSeries.X) * (1 + hVar * tutteF1) ^ 2 := by rw [hfy]
      _ = liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2 := by
          simp only [u0, u1, u2, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, liftQ_X]
          ring
  let A0 : ℚ⟦X⟧ := PowerSeries.X
  let A1 : ℚ⟦X⟧ := 1 - 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2
  let A2 : ℚ⟦X⟧ := -PowerSeries.X * (2 - 18 * PowerSeries.X + 27 * PowerSeries.X ^ 2)
  let A3 : ℚ⟦X⟧ := PowerSeries.X * (4 - 33 * PowerSeries.X + 63 * PowerSeries.X ^ 2 -
      27 * PowerSeries.X ^ 3)
  let p03_0 : ℚ⟦X⟧ := A0 * tutteF1 ^ 3 + 3 * A1 * tutteF1 ^ 2 + 3 * A2 * tutteF1 + A3
  let p03_1 : ℚ⟦X⟧ := 2 * A1 * tutteF1 ^ 3 + 4 * A2 * tutteF1 ^ 2 + 2 * A3 * tutteF1
  let p03_2 : ℚ⟦X⟧ := A2 * tutteF1 ^ 3 + A3 * tutteF1 ^ 2
  have hP03 : tutteF1 ^ 3 * tutteP03 yStarH yStarL yStarH =
      liftQ p03_0 + hVar * (liftQ p03_1 + hVar * liftQ p03_2) := by
    calc
      tutteF1 ^ 3 * tutteP03 yStarH yStarL yStarH
        = PowerSeries.X * tutteF1 ^ 3 +
          (1 - 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2) * tutteF1 ^ 2 *
            (2 * (tutteF1 * yStarH) + tutteF1 * yStarL) -
          PowerSeries.X * (2 - 18 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * tutteF1 *
            (2 * (tutteF1 * yStarH) * (tutteF1 * yStarL) + (tutteF1 * yStarH) ^ 2) +
          PowerSeries.X * (4 - 33 * PowerSeries.X + 63 * PowerSeries.X ^ 2 -
            27 * PowerSeries.X ^ 3) * (tutteF1 * yStarH) ^ 2 * (tutteF1 * yStarL) := by
          rw [tutteP03_def]; ring
      _ = PowerSeries.X * tutteF1 ^ 3 +
          (1 - 7 * PowerSeries.X + 9 * PowerSeries.X ^ 2) * tutteF1 ^ 2 *
            (2 * (1 + hVar * tutteF1) + 1) -
          PowerSeries.X * (2 - 18 * PowerSeries.X + 27 * PowerSeries.X ^ 2) * tutteF1 *
            (2 * (1 + hVar * tutteF1) * 1 + (1 + hVar * tutteF1) ^ 2) +
          PowerSeries.X * (4 - 33 * PowerSeries.X + 63 * PowerSeries.X ^ 2 -
            27 * PowerSeries.X ^ 3) * (1 + hVar * tutteF1) ^ 2 * 1 := by rw [hfy, hfyL]
      _ = liftQ p03_0 + hVar * (liftQ p03_1 + hVar * liftQ p03_2) := by
          simp only [p03_0, p03_1, p03_2, A0, A1, A2, A3, map_add, map_sub, map_mul, map_neg,
            map_pow, map_one, map_ofNat, liftQ_X]
          ring
  have hs0_sqL : tutteF1 ^ 2 * liftQ s0 ^ 2 = liftQ (tutteF2 * tutteR) := by
    rw [← liftQ_tutteF1, ← map_pow, ← map_pow, ← map_mul, hs0_sq]
  have hM03_eq : liftQ (tutteF2 * tutteR ^ 2) * (tutteF1 ^ 2 * tutteQ yStarH) ^ 3 *
      (liftQ s0 * mapSeries3 0 tutteX yStarH yStarL yStarH) =
      liftQ (2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2) *
        (1 + hVar * liftQ tutteF1) ^ 2 *
        (liftQ p03_0 + hVar * (liftQ p03_1 + hVar * liftQ p03_2)) := by
    have hsqH := tutteSigma_sq yStarH
    calc
      liftQ (tutteF2 * tutteR ^ 2) * (tutteF1 ^ 2 * tutteQ yStarH) ^ 3 *
          (liftQ s0 * mapSeries3 0 tutteX yStarH yStarL yStarH)
        = tutteR * (tutteF1 ^ 2 * liftQ s0 ^ 2) * (tutteF1 ^ 2 * tutteQ yStarH) ^ 3 *
            (liftQ s0 * mapSeries3 0 tutteX yStarH yStarL yStarH) := by
          rw [hs0_sqL]
          simp only [map_mul, map_pow, liftQ_tutteF2, liftQ_tutteR]
          ring
      _ = tutteF1 ^ 8 * (tutteR * tutteSigma yStarH ^ 3 * liftQ s0 ^ 3 * tutteSigma yStarH ^ 3 *
            mapSeries3 0 tutteX yStarH yStarL yStarH) := by
          rw [← hsqH]; ring
      _ = tutteF1 ^ 8 * (2 * PowerSeries.X ^ 2 * tutteF3 * (yStarH * yStarL * yStarH) *
            tutteP03 yStarH yStarL yStarH) := by rw [h03]
      _ = 2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2 *
            (tutteF1 * yStarH) ^ 2 * (tutteF1 * yStarL) *
            (tutteF1 ^ 3 * tutteP03 yStarH yStarL yStarH) := by ring
      _ = _ := by
          rw [hfy, hfyL, hP03]
          simp only [map_mul, map_pow, map_ofNat, liftQ_X, liftQ_tutteF1, liftQ_tutteF3]
          ring
  have hU3_0 : hCoeff 0 ((tutteF1 ^ 2 * tutteQ yStarH) ^ 3) = u0 ^ 3 := by
    rw [hU]
    have h1 : hCoeff 0 (liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2) = u0 := by
      rw [hCoeff_add, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero,
        show hVar ^ 2 * liftQ u2 = hVar * (hVar * liftQ u2) by ring, hCoeff_hVar_mul_zero,
        add_zero, add_zero]
    rw [pow_succ, pow_two, hCoeff_mul_zero, hCoeff_mul_zero, h1]
    ring
  have hU3_1 : hCoeff 1 ((tutteF1 ^ 2 * tutteQ yStarH) ^ 3) = 3 * u0 ^ 2 * u1 := by
    rw [hU]
    have h0 : hCoeff 0 (liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2) = u0 := by
      rw [hCoeff_add, hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero,
        show hVar ^ 2 * liftQ u2 = hVar * (hVar * liftQ u2) by ring, hCoeff_hVar_mul_zero,
        add_zero, add_zero]
    have h1 : hCoeff 1 (liftQ u0 + hVar * liftQ u1 + hVar ^ 2 * liftQ u2) = u1 := by
      rw [hCoeff_add, hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
        hCoeff_liftQ_zero, show hVar ^ 2 * liftQ u2 = hVar * (hVar * liftQ u2) by ring,
        hCoeff_hVar_mul_succ, hCoeff_hVar_mul_zero, add_zero]
    rw [pow_succ, pow_two, hCoeff_mul_one, hCoeff_mul_zero, hCoeff_mul_one, h0, h1]
    ring
  have hrhsC0 : hCoeff 0 (liftQ (2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2) *
      (1 + hVar * liftQ tutteF1) ^ 2 *
      (liftQ p03_0 + hVar * (liftQ p03_1 + hVar * liftQ p03_2))) =
      2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2 * p03_0 := by
    rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_zero,
      show (1 + hVar * liftQ tutteF1) ^ 2 =
        liftQ 1 + hVar * (liftQ (2 * tutteF1) + hVar * liftQ (tutteF1 ^ 2)) by
        simp [map_mul, map_pow, map_ofNat]; ring,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero, one_mul]
  have hrhsC1 : hCoeff 1 (liftQ (2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2) *
      (1 + hVar * liftQ tutteF1) ^ 2 *
      (liftQ p03_0 + hVar * (liftQ p03_1 + hVar * liftQ p03_2))) =
      2 * PowerSeries.X ^ 2 * tutteF3 * tutteF1 ^ 2 * (p03_1 + 2 * tutteF1 * p03_0) := by
    rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_one,
      show (1 + hVar * liftQ tutteF1) ^ 2 =
        liftQ 1 + hVar * (liftQ (2 * tutteF1) + hVar * liftQ (tutteF1 ^ 2)) by
        simp [map_mul, map_pow, map_ofNat]; ring,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
      hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
      hCoeff_add, hCoeff_liftQ_succ, zero_add, hCoeff_hVar_mul_succ,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero,
      hCoeff_add, hCoeff_liftQ_zero, hCoeff_hVar_mul_zero, add_zero]
    ring
  have heqC0 := congrArg (hCoeff 0) hM03_eq
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_zero, hU3_0, hCoeff_liftQ_mul, hc0_eq,
    hrhsC0] at heqC0
  have heqC1 := congrArg (hCoeff 1) hM03_eq
  rw [mul_assoc, hCoeff_liftQ_mul, hCoeff_mul_one, hU3_0, hU3_1, hCoeff_liftQ_mul, hCoeff_liftQ_mul,
    hc0_eq, hrhsC1] at heqC1
  have hc0 : tutteF2 * tutteR ^ 5 * c0 * s0 =
      6 * PowerSeries.X ^ 2 - 50 * PowerSeries.X ^ 3 + 142 * PowerSeries.X ^ 4 -
        158 * PowerSeries.X ^ 5 + 60 * PowerSeries.X ^ 6 := by
    have hu : IsUnit (tutteF2 ^ 3 : ℚ⟦X⟧) := isUnit_tutteF2_Q.pow 3
    apply hu.mul_left_cancel
    dsimp only [u0, p03_0, A0, A1, A2, A3] at heqC0
    linear_combination heqC0
  have hc1 : tutteF2 ^ 3 * tutteR ^ 6 * c1 * s0 =
      16 * PowerSeries.X ^ 2 - 128 * PowerSeries.X ^ 3 + 36 * PowerSeries.X ^ 4 +
        2776 * PowerSeries.X ^ 5 - 12208 * PowerSeries.X ^ 6 + 24216 * PowerSeries.X ^ 7 -
        25460 * PowerSeries.X ^ 8 + 13776 * PowerSeries.X ^ 9 - 3024 * PowerSeries.X ^ 10 := by
    have hu : IsUnit (tutteF2 * tutteR ^ 2 : ℚ⟦X⟧) :=
      isUnit_tutteF2_Q.mul (isUnit_tutteR_Q.pow 2)
    apply hu.mul_left_cancel
    dsimp only [u0, u1, p03_0, p03_1, A0, A1, A2, A3] at heqC1
    linear_combination
      tutteR ^ 3 * heqC1
      + 30 * PowerSeries.X * tutteF1 * tutteF2 ^ 3 * tutteR ^ 2 * hc0
  exact ⟨hc0_eq, hc0, hc1⟩

/-- Euler derivative identity for `M_1^{(1)}` at `y*`. -/
theorem eulerSeries_one_ystar :
    eulerSeries (fun n m ↦ (qC (c1 1 n m) : ℚ⟦X⟧)) tutteX tutteYStar =
      tutteYStar * hCoeff 1 (mapSeries1 1 tutteX yStarH) := by
  let d : Polynomial ℚ →+ Polynomial ℚ := Polynomial.derivative.toAddMonoidHom
  have hd : ∀ a b : Polynomial ℚ, d (a * b) = a * d b + d a * b := deriv_mul_poly'
  have hdx : coeffDeriv d (PowerSeries.X : (Polynomial ℚ)⟦X⟧) = 0 := coeffDeriv_X d hd
  have hdtutteX : coeffDeriv d (tutteX (A := Polynomial ℚ)) = 0 := by
    rw [tutteX_def, coeffDeriv_mul d hd, hdx, zero_mul, add_zero, coeffDeriv_sub,
      coeffDeriv_one d hd, coeffDeriv_mul d hd, hdx, coeffDeriv_ofNat_poly' 3]
    ring
  have hdc : ∀ n m, coeffDeriv d (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧) = 0 := fun n m ↦
    coeffDeriv_C_C_poly (c1 1 n m)
  have hdy : coeffDeriv d yStarH = 1 := by
    rw [coeffDeriv_add]
    have h1 : coeffDeriv d yStarL = 0 := by
      refine PowerSeries.ext fun N ↦ ?_
      rw [coeff_coeffDeriv, PowerSeries.coeff_map]
      change Polynomial.derivative (Polynomial.C (PowerSeries.coeff N (tutteYStar (A := ℚ)))) = 0
      simp
    have h2 : coeffDeriv d hVar = 1 := by
      rw [coeffDeriv_C]
      change PowerSeries.C (Polynomial.derivative (Polynomial.X : Polynomial ℚ)) = 1
      simp
    rw [h1, h2, zero_add]
  have heul := eulerSeries_eq_mul_coeffDeriv d hd
    (fun n m ↦ (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧))
    hdc constantCoeff_tutteX hdtutteX hdy
  change eulerSeries (fun n m ↦ (qC (c1 1 n m) : (Polynomial ℚ)⟦X⟧)) tutteX yStarH =
    yStarH * coeffDeriv d (mapSeries1 1 tutteX yStarH) at heul
  have h0 := congrArg (hCoeff 0) heul
  rw [hCoeff_zero_eq_evalPoly, evalPoly_eulerSeries _ _ _ constantCoeff_tutteX, evalPoly_tutteX,
    evalPoly_zero_yStarH] at h0
  have hqC0 : ∀ q : ℚ, evalPoly (PowerSeries.C (R := ℚ)) 0 (qC q) = qC q := fun q ↦ by
    change evalPoly PowerSeries.C 0 (PowerSeries.C (Polynomial.C q)) = _
    rw [evalPoly_C_C]; rfl
  simp only [hqC0] at h0
  rw [hCoeff_mul_zero, hCoeff_zero_eq_evalPoly, evalPoly_zero_yStarH, hCoeff_zero_coeffDeriv] at h0
  exact h0

end Step5LocalExpansion

end PaperLib.RootedMap
