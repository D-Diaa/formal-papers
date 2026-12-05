module

public import PaperLib.NumberTheory.Cyclotomic.QuadraticResidue
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic

import Mathlib.FieldTheory.KummerExtension

/-!
# Algebraic Quadratic Gauss Sums, Period Polynomials, and Half-Cyclotomic Reciprocity
This module develops ring-polymorphic algebraic quadratic Gauss sums, universal quadratic period
polynomials, and monic residue/nonresidue half-cyclotomic polynomials over commutative rings:

1. **Parity signs, algebraic Gauss sums, and period polynomials** (`ZMod.algQuadGaussSum`,
   `ZMod.quadPeriodPoly`, `ZMod.halfCyclotomicRes`, `ZMod.halfCyclotomicNonres`): bridges
   $\varepsilon_p = \left(\frac{-1}{p}\right) = (-1)^{(p-1)/2}$ with
   `TauCeti.Multiquadratic.oddPrimeDiscriminant` and defines $g_p(z)$, $P_p(X) = X^2 + X +
   \frac{1 - (-1)^{(p-1)/2} p}{4}$, and $\Phi_{p, \pm}(z; X)$.
2. **Period difference and trinomial root pairing** (`ZMod.algQuadGaussSum_eq_sub`,
   `ZMod.trinomial_roots_empty_or_pair`, `ZMod.sum_legendreSym_trinomial_roots`): proves
   $g_p(z) = \mathscr{R}_p(z) - \mathscr{N}_p(z)$ and pairs roots of $x^2 + bx + c = 0$
   ($c \in N_p$).
3. **Gauss sum squares, period products, and Vieta factorization** (`ZMod.algQuadGaussSum_sq`,
   `ZMod.quadPeriodRes_mul_quadPeriodNonres_legendreSym`,
   `ZMod.X_sub_quadPeriodRes_mul_X_sub_quadPeriodNonres`,
   `ZMod.algQuadGaussSum_pow`): establishes $g_p(z)^2 = \varepsilon_p p$,
   $\mathscr{R}_p(z)\mathscr{N}_p(z) = \frac{1 - \varepsilon_p p}{4}$,
   $(X - \mathscr{R}_p(z))(X - \mathscr{N}_p(z)) = P_p(X)$, and
   $g_p(z^k) = \left(\frac{k}{p}\right) g_p(z)$.
4. **Half-cyclotomic factorization and reciprocity**
   (`ZMod.cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres`,
   `ZMod.X_pow_sub_one_eq_mul_halfCyclotomic`, `ZMod.reverse_halfCyclotomicRes_of_mod_four_eq_one`,
   `ZMod.reverse_halfCyclotomicRes_of_mod_four_eq_three`, `ZMod.reverse_halfCyclotomicRes_three`):
   proves $\Phi_p = \Phi_{p, +}\Phi_{p, -}$, $\sum_{x \in R_p} x = \sum_{x \in N_p} x = 0$
   ($p > 3$), $\Phi_{p, \pm}(z; 0) = \varepsilon_p$, and `Polynomial.reverse` reciprocity laws.

## Main declarations

- `ZMod.algQuadGaussSum`, `ZMod.quadPeriodPoly`, `ZMod.halfCyclotomicRes`,
  `ZMod.halfCyclotomicNonres`.
- `ZMod.algQuadGaussSum_eq_sub`, `ZMod.trinomial_roots_empty_or_pair`,
  `ZMod.sum_legendreSym_trinomial_roots`, `ZMod.algQuadGaussSum_sq`,
  `ZMod.quadPeriodRes_mul_quadPeriodNonres_legendreSym`,
  `ZMod.X_sub_quadPeriodRes_mul_X_sub_quadPeriodNonres`,
  `ZMod.algQuadGaussSum_pow`.
- `ZMod.cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres`,
  `ZMod.X_pow_sub_one_eq_mul_halfCyclotomic`, `ZMod.reverse_halfCyclotomicRes_of_mod_four_eq_one`,
  `ZMod.reverse_halfCyclotomicRes_of_mod_four_eq_three`, `ZMod.reverse_halfCyclotomicRes_three`.
-/

@[expose] public section

open scoped Polynomial Finset
open Polynomial TauCeti.Multiquadratic

namespace ZMod

section ParityAndDefs

/-- For any odd prime $p \ne 2$, $\left(\frac{-1}{p}\right) = (-1)^{(p - 1)/2}$. -/
theorem legendreSym_neg_one_eq_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2 with ⟨k, rfl⟩
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow (by omega)]; congr 1; omega

/-- Bridge to `TauCeti.Multiquadratic.oddPrimeDiscriminant`: $\left(\frac{-1}{p}\right) p = p^*$. -/
theorem legendreSym_neg_one_mul_eq_oddPrimeDiscriminant {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) * (p : ℤ) = oddPrimeDiscriminant p := by
  rw [legendreSym_neg_one_eq_pow hp2,
    oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul ((Fact.out : p.Prime).odd_of_ne_two hp2)]

/-- For any odd natural number $p$, $4$ divides $1 - p^*$ in $\mathbb{Z}$. -/
theorem four_dvd_one_sub_oddPrimeDiscriminant {p : ℕ} (hp : Odd p) :
    (4 : ℤ) ∣ 1 - oddPrimeDiscriminant p := by
  have := oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hp; omega

/-- For any odd natural number $p$, $4$ divides $1 - (-1)^{(p - 1)/2} p$ in $\mathbb{Z}$. -/
theorem four_dvd_one_sub_neg_one_pow_mul {p : ℕ} (hp : Odd p) :
    (4 : ℤ) ∣ 1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ) :=
  oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hp ▸ four_dvd_one_sub_oddPrimeDiscriminant hp

/-- For any odd prime $p \ne 2$, $4$ divides $1 - \left(\frac{-1}{p}\right) p$ in $\mathbb{Z}$. -/
theorem four_dvd_one_sub_legendreSym_neg_one_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (4 : ℤ) ∣ 1 - legendreSym p (-1) * (p : ℤ) :=
  legendreSym_neg_one_eq_pow hp2 ▸
    four_dvd_one_sub_neg_one_pow_mul ((Fact.out : p.Prime).odd_of_ne_two hp2)

/-- The **algebraic quadratic Gauss sum** $g_p(z) = \sum_{a \in \mathbb{Z}/p\mathbb{Z}}
\left(\frac{\widetilde{a}}{p}\right) z^{\widetilde{a}}$ over a commutative ring $R$ at $p \ne 0$. -/
def algQuadGaussSum {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) : R :=
  ∑ a : ZMod p, (jacobiSym a.val p : R) * z ^ a.val

/-- Definitional unfolding of `ZMod.algQuadGaussSum`. -/
theorem algQuadGaussSum_def {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    algQuadGaussSum p z = ∑ a : ZMod p, (jacobiSym a.val p : R) * z ^ a.val := rfl

/-- At a prime $p$, `ZMod.algQuadGaussSum p z` equals
$\sum_{a \in \mathbb{Z}/p\mathbb{Z}} \left(\frac{\widetilde{a}}{p}\right) z^{\widetilde{a}}$. -/
theorem algQuadGaussSum_eq_sum_legendreSym {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    (z : R) : algQuadGaussSum p z = ∑ a : ZMod p, (legendreSym p a.val : R) * z ^ a.val := by
  simp_rw [algQuadGaussSum_def, ← jacobiSym.legendreSym.to_jacobiSym]

/-- At modulus $p = 1$, the algebraic quadratic Gauss sum equals $1$. -/
@[simp, grind =]
theorem algQuadGaussSum_one_left {R : Type*} [CommRing R] (z : R) : algQuadGaussSum 1 z = 1 := by
  have hu : (Finset.univ : Finset (ZMod 1)) = {0} := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0), fun _ ↦ Finset.mem_univ _⟩
  rw [algQuadGaussSum_def, hu, Finset.sum_singleton, val_zero, pow_zero, jacobiSym.one_right,
    Int.cast_one, mul_one]

/-- Ring homomorphisms commute with `ZMod.algQuadGaussSum`. -/
theorem map_algQuadGaussSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ)
    [NeZero p] (z : R) : f (algQuadGaussSum p z) = algQuadGaussSum p (f z) := by
  simp only [algQuadGaussSum_def, map_sum, map_mul, map_intCast, map_pow]

/-- The **universal quadratic period polynomial**
$P_p(X) = X^2 + X + \frac{1 - (-1)^{(p - 1)/2} p}{4} \in R[X]$ over a commutative ring $R$. -/
noncomputable def quadPeriodPoly (p : ℕ) (R : Type*) [CommRing R] : R[X] :=
  X ^ 2 + X + C (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : R)

/-- Definitional unfolding of `ZMod.quadPeriodPoly`. -/
theorem quadPeriodPoly_def (p : ℕ) (R : Type*) [CommRing R] :
    quadPeriodPoly p R =
      X ^ 2 + X + C (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : R) := rfl

/-- For odd $p$, `ZMod.quadPeriodPoly p R` has constant term $(1 - p^*) / 4$. -/
theorem quadPeriodPoly_eq_oddPrimeDiscriminant {p : ℕ} (hp : Odd p) (R : Type*) [CommRing R] :
    quadPeriodPoly p R = X ^ 2 + X + C (((1 - oddPrimeDiscriminant p) / 4 : ℤ) : R) := by
  rw [quadPeriodPoly_def, oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hp]

/-- For an odd prime $p \ne 2$, `ZMod.quadPeriodPoly p R` has constant term
$\left(1 - \left(\frac{-1}{p}\right) p\right) / 4$. -/
theorem quadPeriodPoly_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (R : Type*)
    [CommRing R] :
    quadPeriodPoly p R = X ^ 2 + X + C (((1 - legendreSym p (-1) * (p : ℤ)) / 4 : ℤ) : R) := by
  rw [quadPeriodPoly_def, legendreSym_neg_one_eq_pow hp2]

/-- When $p \equiv 1 \pmod 4$, $P_p(X) = X^2 + X - \frac{p - 1}{4}$. -/
theorem quadPeriodPoly_of_mod_four_eq_one {p : ℕ} (hp4 : p % 4 = 1) (R : Type*) [CommRing R] :
    quadPeriodPoly p R = X ^ 2 + X - C (((p - 1) / 4 : ℕ) : R) := by
  rw [quadPeriodPoly_eq_oddPrimeDiscriminant (Nat.odd_iff.mpr (by omega)),
    oddPrimeDiscriminant_of_mod_four_eq_one hp4,
    show (1 - (p : ℤ)) / 4 = -(((p - 1) / 4 : ℕ) : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
    map_neg, sub_eq_add_neg]

/-- When $p \equiv 3 \pmod 4$, $P_p(X) = X^2 + X + \frac{p + 1}{4}$. -/
theorem quadPeriodPoly_of_mod_four_eq_three {p : ℕ} (hp4 : p % 4 = 3) (R : Type*) [CommRing R] :
    quadPeriodPoly p R = X ^ 2 + X + C (((p + 1) / 4 : ℕ) : R) := by
  rw [quadPeriodPoly_eq_oddPrimeDiscriminant (Nat.odd_iff.mpr (by omega)),
    oddPrimeDiscriminant_of_mod_four_eq_three hp4,
    show (1 - -(p : ℤ)) / 4 = (((p + 1) / 4 : ℕ) : ℤ) by omega, Int.cast_natCast]

/-- Base change along a ring homomorphism maps `ZMod.quadPeriodPoly p R` to
`ZMod.quadPeriodPoly p S`. -/
@[simp, grind =]
theorem map_quadPeriodPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) :
    (quadPeriodPoly p R).map f = quadPeriodPoly p S := by simp [quadPeriodPoly_def]

private lemma degree_X_add_C_lt_two {R : Type*} [CommRing R] (c : R) :
    (X + C c).degree < ((2 : ℕ) : WithBot ℕ) :=
  (degree_add_le _ _).trans_lt <|
    (max_le degree_X_le (degree_C_le.trans zero_le_one)).trans_lt (by decide)

/-- `ZMod.quadPeriodPoly p R` is monic over every commutative ring $R$. -/
theorem monic_quadPeriodPoly (p : ℕ) (R : Type*) [CommRing R] : (quadPeriodPoly p R).Monic := by
  rw [quadPeriodPoly_def, add_assoc]; exact monic_X_pow_add (degree_X_add_C_lt_two _)

/-- Over any nontrivial commutative ring $R$, `ZMod.quadPeriodPoly p R` has `natDegree` equal to
$2$. -/
@[simp, grind =] theorem natDegree_quadPeriodPoly (p : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (quadPeriodPoly p R).natDegree = 2 := by
  rw [quadPeriodPoly_def, add_assoc, natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow 2
  · rw [degree_X_pow]; exact degree_X_add_C_lt_two _

/-- Over any nontrivial commutative ring $R$, `ZMod.quadPeriodPoly p R` has degree $2$. -/
@[simp, grind =] theorem degree_quadPeriodPoly (p : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (quadPeriodPoly p R).degree = 2 := by
  rw [degree_eq_natDegree (monic_quadPeriodPoly p R).ne_zero, natDegree_quadPeriodPoly]; rfl

/-- The quadratic coefficient of `ZMod.quadPeriodPoly p R` is $1$. -/
@[simp, grind =] theorem coeff_quadPeriodPoly_two (p : ℕ) (R : Type*) [CommRing R] :
    (quadPeriodPoly p R).coeff 2 = 1 := by
  rw [quadPeriodPoly_def, coeff_add, coeff_add, coeff_X_pow_self, coeff_X_of_ne_one (by decide),
    coeff_C_of_ne_zero (by decide), add_zero, add_zero]

/-- The linear coefficient of `ZMod.quadPeriodPoly p R` is $1$. -/
@[simp, grind =] theorem coeff_quadPeriodPoly_one (p : ℕ) (R : Type*) [CommRing R] :
    (quadPeriodPoly p R).coeff 1 = 1 := by
  rw [quadPeriodPoly_def, coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by decide), coeff_X_one,
    coeff_C_of_ne_zero (by decide), zero_add, add_zero]

/-- The constant term of `ZMod.quadPeriodPoly p R` is $\frac{1 - (-1)^{(p - 1)/2} p}{4}$. -/
@[simp, grind =] theorem coeff_quadPeriodPoly_zero (p : ℕ) (R : Type*) [CommRing R] :
    (quadPeriodPoly p R).coeff 0 = (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : R) := by
  simp [quadPeriodPoly_def]

/-- Evaluation of `ZMod.quadPeriodPoly p R` at $x \in R$. -/
@[simp, grind =] theorem eval_quadPeriodPoly {R : Type*} [CommRing R] (p : ℕ) (x : R) :
    (quadPeriodPoly p R).eval x =
      x ^ 2 + x + (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : R) := by
  simp [quadPeriodPoly_def]

/-- Algebra evaluation of `ZMod.quadPeriodPoly p R` at $x \in A$. -/
@[simp, grind =]
theorem aeval_quadPeriodPoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : ℕ)
    (x : A) : aeval x (quadPeriodPoly p R) =
      x ^ 2 + x + (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : A) := by
  simp [quadPeriodPoly_def]

/-- Completing the square for `ZMod.quadPeriodPoly`: for odd $p$, $4 P_p(x) = (2x + 1)^2 - p^*$. -/
theorem four_mul_eval_quadPeriodPoly {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) (x : R) :
    4 * (quadPeriodPoly p R).eval x = (2 * x + 1) ^ 2 - (oddPrimeDiscriminant p : R) := by
  obtain ⟨m, hm⟩ := four_dvd_one_sub_oddPrimeDiscriminant hp
  rw [quadPeriodPoly_eq_oddPrimeDiscriminant hp, eval_add, eval_add, eval_pow, eval_X, eval_C,
    show (1 - oddPrimeDiscriminant p) / 4 = m by omega]
  linear_combination (by simpa using (congrArg (Int.cast (R := R)) hm).symm :
    4 * (m : R) = 1 - (oddPrimeDiscriminant p : R))

/-- The monic **residue half-cyclotomic polynomial**
$\Phi_{p, +}(z; X) = \prod_{x \in R_p} (X - z^{\widetilde{x}}) \in R[X]$ for $p \ne 0$. -/
noncomputable def halfCyclotomicRes {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) : R[X] :=
  ∏ x ∈ quadResidues p, (X - C (z ^ x.val))

/-- The monic **nonresidue half-cyclotomic polynomial**
$\Phi_{p, -}(z; X) = \prod_{x \in N_p} (X - z^{\widetilde{x}}) \in R[X]$ for $p \ne 0$. -/
noncomputable def halfCyclotomicNonres {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    R[X] := ∏ x ∈ quadNonresidues p, (X - C (z ^ x.val))

/-- Definitional unfolding of `ZMod.halfCyclotomicRes`. -/
theorem halfCyclotomicRes_def {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    halfCyclotomicRes p z = ∏ x ∈ quadResidues p, (X - C (z ^ x.val)) := rfl

/-- Definitional unfolding of `ZMod.halfCyclotomicNonres`. -/
theorem halfCyclotomicNonres_def {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    halfCyclotomicNonres p z = ∏ x ∈ quadNonresidues p, (X - C (z ^ x.val)) := rfl

/-- At $p = 1$, `ZMod.halfCyclotomicRes 1 z` equals $X - 1$. -/
@[simp, grind =] theorem halfCyclotomicRes_one_left {R : Type*} [CommRing R] (z : R) :
    halfCyclotomicRes 1 z = X - 1 := by
  have h1 : quadResidues 1 = {0} := by
    ext x
    simp [Subsingleton.elim x 0, Subsingleton.elim (0 : ZMod 1) 1, isQuadResidue_iff, IsSquare.one]
  rw [halfCyclotomicRes_def, h1, Finset.prod_singleton, val_zero, pow_zero, C_1]

/-- At $p = 1$, `ZMod.halfCyclotomicNonres 1 z` equals $1$. -/
@[simp, grind =] theorem halfCyclotomicNonres_one_left {R : Type*} [CommRing R] (z : R) :
    halfCyclotomicNonres 1 z = 1 := by
  have h1 : quadNonresidues 1 = ∅ := by
    ext x; simp [Subsingleton.elim x 0, isQuadNonresidue_iff, IsSquare.zero]
  rw [halfCyclotomicNonres_def, h1, Finset.prod_empty]

end ParityAndDefs

section PeriodDiffAndTrinomial

private lemma legendreSym_val_eq_quadraticChar {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    legendreSym p x.val = quadraticChar (ZMod p) x := by
  rw [legendreSym, Int.cast_natCast, natCast_zmod_val]

private lemma univ_erase_zero_eq_unitFinset (p : ℕ) [Fact p.Prime] :
    (Finset.univ : Finset (ZMod p)).erase 0 = unitFinset p := by
  ext x; simp [mem_unitFinset, isUnit_iff_ne_zero]

/-- At any prime $p$, $g_p(z) = \mathscr{R}_p(z) - \mathscr{N}_p(z)$. -/
theorem algQuadGaussSum_eq_sub {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (z : R) :
    algQuadGaussSum p z = quadPeriodRes p z - quadPeriodNonres p z := by
  rw [algQuadGaussSum_eq_sum_legendreSym,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), val_zero, Nat.cast_zero,
    legendreSym.at_zero, Int.cast_zero, zero_mul, zero_add, univ_erase_zero_eq_unitFinset,
    ← quadResidues_union_quadNonresidues,
    Finset.sum_union (disjoint_quadResidues_quadNonresidues p),
    quadPeriodRes_def, quadPeriodNonres_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(isQuadResidue_natCast_iff_legendreSym_eq_one x.val).mp
      (by simpa [natCast_zmod_val] using mem_quadResidues.mp hx), Int.cast_one, one_mul]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(isQuadNonresidue_natCast_iff_legendreSym_eq_neg_one x.val).mp
      (by simpa [natCast_zmod_val] using mem_quadNonresidues.mp hx), Int.cast_neg, Int.cast_one,
      neg_one_mul]

/-- For an odd prime $p \ne 2$, evaluating `ZMod.algQuadGaussSum p` at $1$ gives $0$. -/
@[simp, grind =]
theorem algQuadGaussSum_one_right {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algQuadGaussSum p (1 : R) = 0 := by
  rw [algQuadGaussSum_eq_sub, quadPeriodRes_one, quadPeriodNonres_one,
    card_quadResidues_eq_card_quadNonresidues_prime hp2, sub_self]

/-- For every prime $p$, evaluating `ZMod.algQuadGaussSum p` at $0$ gives $0$. -/
@[simp, grind =] theorem algQuadGaussSum_zero {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] :
    algQuadGaussSum p (0 : R) = 0 := by
  rw [algQuadGaussSum_eq_sub, quadPeriodRes_zero, quadPeriodNonres_zero, sub_self]

/-- **Trinomial root pairing modulo $p$**: for a prime $p$, $b \in \mathbb{Z}/p\mathbb{Z}$, and
$c \in N_p$, the root set $\{x \in \mathbb{Z}/p\mathbb{Z} : x^2 + bx + c = 0\}$ is either empty or
consists of two distinct roots $x_1 \in R_p$ and $x_2 \in N_p$. -/
theorem trinomial_roots_empty_or_pair {p : ℕ} [Fact p.Prime] (b : ZMod p) {c : ZMod p}
    (hc : c ∈ quadNonresidues p) :
    (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 + b * x + c = 0) = ∅ ∨
      ∃ x₁ ∈ quadResidues p, ∃ x₂ ∈ quadNonresidues p,
        x₁ ≠ x₂ ∧ (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 + b * x + c = 0) = {x₁, x₂} := by
  have hcn : c.IsQuadNonresidue := mem_quadNonresidues.mp hc
  set S := Finset.univ.filter fun x : ZMod p ↦ x ^ 2 + b * x + c = 0
  rcases S.eq_empty_or_nonempty with hS0 | ⟨r₀, hr₀⟩
  · exact Or.inl hS0
  · right
    have hr₀_eq : r₀ ^ 2 + b * r₀ + c = 0 := (Finset.mem_filter.mp hr₀).2
    let s₀ : ZMod p := -b - r₀
    have hprod : r₀ * s₀ = c := by dsimp only [s₀]; linear_combination -hr₀_eq
    have hS_eq : S = {r₀, s₀} := by
      ext x; simp [S, show x ^ 2 + b * x + c = (x - r₀) * (x - s₀) by
        dsimp only [s₀]; linear_combination hr₀_eq, sub_eq_zero]
    rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp
        (isUnit_of_mul_isUnit_left (hprod ▸ hcn.isUnit)) with hR | hN
    · have hsN : s₀.IsQuadNonresidue := (isQuadNonresidue_mul_iff_right hR).mp (hprod ▸ hcn)
      exact ⟨r₀, mem_quadResidues.mpr hR, s₀, mem_quadNonresidues.mpr hsN,
        fun heq ↦ hR.not_isQuadNonresidue (heq ▸ hsN), hS_eq⟩
    · have hsR : s₀.IsQuadResidue :=
        (isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp
          (isUnit_of_mul_isUnit_right (hprod ▸ hcn.isUnit))).resolve_right fun hN' ↦
          (hN.mul_isQuadNonresidue hN').not_isQuadNonresidue (hprod ▸ hcn)
      exact ⟨s₀, mem_quadResidues.mpr hsR, r₀, mem_quadNonresidues.mpr hN,
        fun heq ↦ hsR.not_isQuadNonresidue (heq ▸ hN), by rw [hS_eq, Finset.pair_comm]⟩

/-- For a prime $p$, $b \in \mathbb{Z}/p\mathbb{Z}$, and $c \in N_p$, the Legendre symbols of the
roots of $x^2 + bx + c = 0$ in $\mathbb{Z}/p\mathbb{Z}$ sum to zero. -/
theorem sum_legendreSym_trinomial_roots {p : ℕ} [Fact p.Prime] (b : ZMod p) {c : ZMod p}
    (hc : c ∈ quadNonresidues p) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 + b * x + c = 0), legendreSym p x.val = 0 := by
  rcases trinomial_roots_empty_or_pair b hc with hS0 | ⟨x₁, hx₁, x₂, hx₂, hne, hS_pair⟩
  · rw [hS0, Finset.sum_empty]
  · rw [hS_pair, Finset.sum_pair hne,
      (isQuadResidue_natCast_iff_legendreSym_eq_one x₁.val).mp
        (by simpa [natCast_zmod_val] using mem_quadResidues.mp hx₁),
      (isQuadNonresidue_natCast_iff_legendreSym_eq_neg_one x₂.val).mp
        (by simpa [natCast_zmod_val] using mem_quadNonresidues.mp hx₂), add_neg_cancel]

end PeriodDiffAndTrinomial

section GaussSumAndVieta

/-- Over any integral domain $R$, at an odd prime $p \ne 2$ and a primitive $p$-th root of unity
$z \in R$, the algebraic quadratic Gauss sum satisfies $g_p(z)^2 = \left(\frac{-1}{p}\right) p$. -/
theorem algQuadGaussSum_sq {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (algQuadGaussSum p z) ^ 2 = (legendreSym p (-1) : R) * (p : R) := by
  have hp : p.Prime := Fact.out
  have hg_eq : algQuadGaussSum p z =
      ∑ x ∈ unitFinset p, (quadraticChar (ZMod p) x : R) * z ^ x.val := by
    rw [algQuadGaussSum_eq_sum_legendreSym,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), val_zero, Nat.cast_zero,
      legendreSym.at_zero, Int.cast_zero, zero_mul, zero_add, univ_erase_zero_eq_unitFinset]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [legendreSym_val_eq_quadraticChar]
  rw [hg_eq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hreidx : ∀ y ∈ unitFinset p,
      (∑ x ∈ unitFinset p,
        ((quadraticChar (ZMod p) x : R) * z ^ x.val) *
          ((quadraticChar (ZMod p) y : R) * z ^ y.val)) =
      ∑ u ∈ unitFinset p, (quadraticChar (ZMod p) u : R) * z ^ (y * (u + 1)).val := by
    intro y hy
    have hyu : IsUnit y := mem_unitFinset.mp hy
    refine Finset.sum_bij (fun x _ ↦ x * y⁻¹)
      (fun x hx ↦ mem_unitFinset.mpr ((mem_unitFinset.mp hx).mul hyu.inv))
      (fun _ _ _ _ h ↦ by simpa [mul_assoc, inv_mul_cancel₀ hyu.ne_zero] using congrArg (· * y) h)
      (fun u hu ↦ ⟨u * y, mem_unitFinset.mpr ((mem_unitFinset.mp hu).mul hyu),
        by simp [mul_assoc, mul_inv_cancel₀ hyu.ne_zero]⟩) fun x _ ↦ ?_
    have hleg : quadraticChar (ZMod p) x * quadraticChar (ZMod p) y =
        quadraticChar (ZMod p) (x * y⁻¹) := by
      calc quadraticChar (ZMod p) x * quadraticChar (ZMod p) y
          = quadraticChar (ZMod p) (x * y⁻¹ * y) * quadraticChar (ZMod p) y := by
            rw [mul_assoc, inv_mul_cancel₀ hyu.ne_zero, mul_one]
        _ = quadraticChar (ZMod p) (x * y⁻¹) * quadraticChar (ZMod p) y ^ 2 := by rw [map_mul]; ring
        _ = quadraticChar (ZMod p) (x * y⁻¹) := by rw [quadraticChar_sq_one hyu.ne_zero, mul_one]
    have hpow : z ^ x.val * z ^ y.val = z ^ (y * (x * y⁻¹ + 1)).val := by
      rw [pow_val_mul_pow_val_eq hz.pow_eq_one]; congr 2
      rw [mul_add, mul_one, mul_comm y, mul_assoc, inv_mul_cancel₀ hyu.ne_zero, mul_one]
    calc ((quadraticChar (ZMod p) x : R) * z ^ x.val) *
          ((quadraticChar (ZMod p) y : R) * z ^ y.val)
        = ((quadraticChar (ZMod p) x * quadraticChar (ZMod p) y : ℤ) : R) *
            (z ^ x.val * z ^ y.val) := by push_cast; ring
      _ = (quadraticChar (ZMod p) (x * y⁻¹) : R) * z ^ (y * (x * y⁻¹ + 1)).val := by
          rw [hleg, hpow]
  rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hinner : ∀ u ∈ unitFinset p,
      ∑ y ∈ unitFinset p, z ^ (y * (u + 1)).val = if u = -1 then ((p - 1 : ℕ) : R) else -1 := by
    intro u _; split_ifs with hu1
    · subst hu1; simp [card_unitFinset p, Nat.totient_prime hp]
    · have hu1' : IsUnit (u + 1) :=
        isUnit_iff_ne_zero.mpr (by intro h; apply hu1; linear_combination h)
      have hbij : ∑ y ∈ unitFinset p, z ^ (y * (u + 1)).val = ∑ w ∈ unitFinset p, z ^ w.val :=
        Finset.sum_bij (fun y _ ↦ y * (u + 1))
          (fun y hy ↦ mem_unitFinset.mpr ((mem_unitFinset.mp hy).mul hu1'))
          (fun _ _ _ _ h ↦ mul_right_cancel₀ hu1'.ne_zero h)
          (fun w hw ↦ ⟨w * (u + 1)⁻¹, mem_unitFinset.mpr ((mem_unitFinset.mp hw).mul hu1'.inv),
            by simp [mul_assoc, inv_mul_cancel₀ hu1'.ne_zero]⟩) (fun _ _ ↦ rfl)
      rw [hbij, ← quadResidues_union_quadNonresidues p,
        Finset.sum_union (disjoint_quadResidues_quadNonresidues p),
        ← quadPeriodRes_def, ← quadPeriodNonres_def, quadPeriodRes_add_quadPeriodNonres hz]
  have hsum_leg : ∑ u ∈ unitFinset p, (quadraticChar (ZMod p) u : R) = 0 := by
    have h0 := quadraticChar_sum_zero ((ringChar_zmod_n p).substr hp2)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero,
      zero_add, univ_erase_zero_eq_unitFinset] at h0
    rw [← Int.cast_sum, h0, Int.cast_zero]
  have hsplit : ∀ u ∈ unitFinset p,
      (quadraticChar (ZMod p) u : R) * (∑ y ∈ unitFinset p, z ^ (y * (u + 1)).val) =
        (if u = -1 then (quadraticChar (ZMod p) (-1) : R) * (p : R) else 0) -
          (quadraticChar (ZMod p) u : R) := by
    intro u hu; rw [hinner u hu]; split_ifs with hu1
    · subst hu1; rw [Nat.cast_sub hp.pos, Nat.cast_one]; ring
    · ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hsum_leg, sub_zero,
    Finset.sum_ite_eq' _ _ _]
  simp only [mem_unitFinset.mpr isUnit_one.neg, ↓reduceIte, legendreSym, Int.cast_neg, Int.cast_one]

/-- Over an integral domain $R$, $g_p(z)^2 = (-1)^{(p - 1)/2} p$ for odd prime $p \ne 2$ and
primitive $p$-th root of unity $z$. -/
theorem algQuadGaussSum_sq_eq_pow {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (algQuadGaussSum p z) ^ 2 = (-1 : R) ^ ((p - 1) / 2) * (p : R) := by
  rw [algQuadGaussSum_sq hp2 hz, legendreSym_neg_one_eq_pow hp2, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- Over an integral domain $R$, $g_p(z)^2 = p^*$. -/
theorem algQuadGaussSum_sq_eq_oddPrimeDiscriminant {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (algQuadGaussSum p z) ^ 2 = (oddPrimeDiscriminant p : R) := by
  rw [algQuadGaussSum_sq hp2 hz, ← Int.cast_natCast p, ← Int.cast_mul,
    legendreSym_neg_one_mul_eq_oddPrimeDiscriminant hp2]

/-- Over an integral domain $R$, $(\mathscr{R}_p(z) - \mathscr{N}_p(z))^2 =
\left(\frac{-1}{p}\right) p$. -/
theorem quadPeriodRes_sub_quadPeriodNonres_sq_legendreSym {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (quadPeriodRes p z - quadPeriodNonres p z) ^ 2 = (legendreSym p (-1) : R) * (p : R) := by
  rw [← algQuadGaussSum_eq_sub, algQuadGaussSum_sq hp2 hz]

/-- Over an integral domain $R$, $(2 \mathscr{R}_p(z) + 1)^2 = \left(\frac{-1}{p}\right) p$. -/
theorem two_mul_quadPeriodRes_add_one_sq_legendreSym {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (2 * quadPeriodRes p z + 1) ^ 2 = (legendreSym p (-1) : R) * (p : R) := by
  rw [show 2 * quadPeriodRes p z + 1 = quadPeriodRes p z - quadPeriodNonres p z by
    linear_combination quadPeriodRes_add_quadPeriodNonres hz,
    quadPeriodRes_sub_quadPeriodNonres_sq_legendreSym hp2 hz]

private lemma isQuadResidue_neg_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    (-1 : ZMod p).IsQuadResidue :=
  isQuadResidue_iff.mpr ⟨isUnit_one.neg, exists_sq_eq_neg_one_iff.mpr (by omega)⟩

private lemma card_add_fiber_quadResidues_quadNonresidues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    let F (w : ZMod p) := (quadResidues p ×ˢ quadNonresidues p).filter fun rn ↦ rn.1 + rn.2 = w
    (# (F 0) = if p % 4 = 1 then 0 else (p - 1) / 2) ∧
    (∀ w : ZMod p, w ≠ 0 → # (F w) = if p % 4 = 1 then (p - 1) / 4 else (p - 3) / 4) := by
  have hp : p.Prime := Fact.out
  let F (w : ZMod p) := (quadResidues p ×ˢ quadNonresidues p).filter fun rn ↦ rn.1 + rn.2 = w
  have hbij {S T : Finset (ZMod p × ZMod p)} (f g : ZMod p × ZMod p → ZMod p × ZMod p)
      (hST : ∀ x ∈ S, f x ∈ T) (hTS : ∀ y ∈ T, g y ∈ S)
      (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y) : #S = #T :=
    Finset.card_bij (fun x _ ↦ f x) hST (fun x₁ h₁ x₂ h₂ h ↦ by rw [← hgf x₁ h₁, ← hgf x₂ h₂, h])
      (fun y hy ↦ ⟨g y, hTS y hy, hfg y hy⟩)
  have hF_const (w : ZMod p) (hw : w ≠ 0) : # (F w) = # (F 1) := by
    rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp (isUnit_iff_ne_zero.mpr hw) with
      hwR | hwN
    · refine hbij (fun rn ↦ (w⁻¹ * rn.1, w⁻¹ * rn.2)) (fun rn ↦ (w * rn.1, w * rn.2))
        (fun rn hrn ↦ ?_) (fun rn hrn ↦ ?_)
        (fun _ _ ↦ by ext <;> simp [← mul_assoc, mul_inv_cancel₀ hw])
        (fun _ _ ↦ by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hw])
      · simp only [F, Finset.mem_filter, Finset.mem_product, mem_quadResidues,
          mem_quadNonresidues] at hrn ⊢
        exact ⟨⟨hwR.inv.mul hrn.1.1, hwR.inv.mul_isQuadNonresidue hrn.1.2⟩,
          by rw [← mul_add, hrn.2, inv_mul_cancel₀ hw]⟩
      · simp only [F, Finset.mem_filter, Finset.mem_product, mem_quadResidues,
          mem_quadNonresidues] at hrn ⊢
        exact ⟨⟨hwR.mul hrn.1.1, hwR.mul_isQuadNonresidue hrn.1.2⟩,
          by rw [← mul_add, hrn.2, mul_one]⟩
    · refine hbij (fun rn ↦ (w⁻¹ * rn.2, w⁻¹ * rn.1)) (fun rn ↦ (w * rn.2, w * rn.1))
        (fun rn hrn ↦ ?_) (fun rn hrn ↦ ?_)
        (fun _ _ ↦ by ext <;> simp [← mul_assoc, mul_inv_cancel₀ hw])
        (fun _ _ ↦ by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hw])
      · simp only [F, Finset.mem_filter, Finset.mem_product, mem_quadResidues,
          mem_quadNonresidues] at hrn ⊢
        exact ⟨⟨hwN.inv.mul_isQuadNonresidue hrn.1.2, hwN.inv.mul_isQuadResidue hrn.1.1⟩,
          by rw [← mul_add, add_comm rn.2, hrn.2, inv_mul_cancel₀ hw]⟩
      · simp only [F, Finset.mem_filter, Finset.mem_product, mem_quadResidues,
          mem_quadNonresidues] at hrn ⊢
        exact ⟨⟨hwN.mul_isQuadNonresidue hrn.1.2, hwN.mul_isQuadResidue hrn.1.1⟩,
          by rw [← mul_add, add_comm rn.2, hrn.2, mul_one]⟩
  have hp4_or := Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hp.odd_of_ne_two hp2))
  have hF0 : # (F 0) = if p % 4 = 1 then 0 else (p - 1) / 2 := by
    split_ifs with hp1
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨r, n⟩ hrn hsum
      simp only [Finset.mem_product, mem_quadResidues, mem_quadNonresidues] at hrn
      exact ((by linear_combination hsum : n = (-1) * r) ▸
        (isQuadResidue_neg_one_of_mod_four_eq_one hp1).mul hrn.1).not_isQuadNonresidue hrn.2
    · have hp3 : p % 4 = 3 := hp4_or.resolve_left hp1
      rw [← card_quadResidues_prime hp2]
      exact Finset.card_bij (fun rn _ ↦ rn.1)
        (fun _ hrn ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hrn).1).1)
        (fun rn₁ h₁ rn₂ h₂ heq ↦ Prod.ext heq
          (by linear_combination (Finset.mem_filter.mp h₁).2 - (Finset.mem_filter.mp h₂).2 - heq))
        (fun r hr ↦ ⟨(r, -r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,
          mem_quadNonresidues.mpr ((isQuadNonresidue_neg_iff_isQuadResidue hp3 r).mpr
            (mem_quadResidues.mp hr))⟩, add_neg_cancel r⟩, rfl⟩)
  have hsum_F : ∑ w : ZMod p, # (F w) = ((p - 1) / 2) * ((p - 1) / 2) := by
    have hcard := Finset.card_eq_sum_card_image (fun rn : ZMod p × ZMod p ↦ rn.1 + rn.2)
      (quadResidues p ×ˢ quadNonresidues p)
    rw [Finset.card_product, card_quadResidues_prime hp2, card_quadNonresidues_prime hp2] at hcard
    rw [hcard]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun rn hrn hsum ↦ hw (Finset.mem_image.mpr ⟨rn, hrn, hsum⟩)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    Finset.sum_congr rfl (fun w hw ↦ hF_const w (Finset.ne_of_mem_erase hw)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card, smul_eq_mul,
    hF0] at hsum_F
  refine ⟨hF0, fun w hw ↦ ?_⟩; rw [hF_const w hw]
  rcases hp4_or with hp1 | hp3
  · simp only [hp1, ↓reduceIte, zero_add] at hsum_F ⊢
    obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    have hkpos : 0 < k := by have := hp.two_le; omega
    rw [show 4 * k + 1 - 1 = 4 * k by omega, show 4 * k / 2 = 2 * k by omega] at hsum_F
    have hF1k : # (F 1) = k := by nlinarith
    omega
  · have hnot1 : p % 4 ≠ 1 := by omega
    simp only [hnot1, ↓reduceIte] at hsum_F ⊢
    obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega,
      show (4 * k + 2) / 2 = 2 * k + 1 by omega] at hsum_F
    have hF1k : # (F 1) = k := by nlinarith
    omega

/-- Over any integral domain $R$ (including characteristic $2$), for an odd prime $p \ne 2$ and a
primitive $p$-th root of unity $z \in R$,
$\mathscr{R}_p(z) \mathscr{N}_p(z) = \frac{1 - \left(\frac{-1}{p}\right) p}{4}$. -/
theorem quadPeriodRes_mul_quadPeriodNonres_legendreSym {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    quadPeriodRes p z * quadPeriodNonres p z =
      (((1 - legendreSym p (-1) * (p : ℤ)) / 4 : ℤ) : R) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hF0, hFw⟩ := card_add_fiber_quadResidues_quadNonresidues (p := p) hp2
  let F (w : ZMod p) := (quadResidues p ×ˢ quadNonresidues p).filter fun rn ↦ rn.1 + rn.2 = w
  have hexpand : quadPeriodRes p z * quadPeriodNonres p z =
      ∑ w : ZMod p, (# (F w) : R) * z ^ w.val := by
    rw [quadPeriodRes_def, quadPeriodNonres_def, Finset.sum_mul_sum, ← Finset.sum_product']
    simp_rw [pow_val_mul_pow_val_eq hz.pow_eq_one]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun rn : ZMod p × ZMod p ↦ rn.1 + rn.2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_congr rfl (fun rn hrn ↦ by rw [(Finset.mem_filter.mp hrn).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hexpand, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    val_zero, pow_zero, mul_one, univ_erase_zero_eq_unitFinset,
    Finset.sum_congr rfl (fun w hw ↦ by rw [hFw w (mem_unitFinset.mp hw).ne_zero]),
    ← Finset.mul_sum, ← quadResidues_union_quadNonresidues p,
    Finset.sum_union (disjoint_quadResidues_quadNonresidues p), ← quadPeriodRes_def,
    ← quadPeriodNonres_def, quadPeriodRes_add_quadPeriodNonres hz, hF0]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hp.odd_of_ne_two hp2)) with hp1 | hp3
  · rw [legendreSym.at_neg_one hp2, χ₄_nat_one_mod_four hp1, one_mul]
    simp only [hp1, ↓reduceIte, Nat.cast_zero, zero_add]
    rw [show (1 - (p : ℤ)) / 4 = -(((p - 1) / 4 : ℕ) : ℤ) by omega, Int.cast_neg,
      Int.cast_natCast]; ring
  · have hnot1 : p % 4 ≠ 1 := by omega
    rw [legendreSym.at_neg_one hp2, χ₄_nat_three_mod_four hp3, neg_one_mul, sub_neg_eq_add]
    simp only [hnot1, ↓reduceIte]
    rw [show (1 + (p : ℤ)) / 4 = (((p - 1) / 2 : ℕ) : ℤ) - (((p - 3) / 4 : ℕ) : ℤ) by omega,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring

/-- Over any integral domain $R$, $\mathscr{R}_p(z) \mathscr{N}_p(z) =
\frac{1 - (-1)^{(p - 1)/2} p}{4}$ for odd prime $p \ne 2$ and primitive $p$-th root of unity $z$. -/
theorem quadPeriodRes_mul_quadPeriodNonres_eq_pow {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    quadPeriodRes p z * quadPeriodNonres p z =
      (((1 - (-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ)) / 4 : ℤ) : R) := by
  rw [quadPeriodRes_mul_quadPeriodNonres_legendreSym hp2 hz, legendreSym_neg_one_eq_pow hp2]

/-- **Vieta factorization of the universal quadratic period polynomial**: over an integral domain
$R$, $(X - \mathscr{R}_p(z))(X - \mathscr{N}_p(z)) = P_p(X)$ in $R[X]$. -/
theorem X_sub_quadPeriodRes_mul_X_sub_quadPeriodNonres {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (X - C (quadPeriodRes p z)) * (X - C (quadPeriodNonres p z)) = quadPeriodPoly p R := by
  have hsum : C (quadPeriodRes p z + quadPeriodNonres p z) = -1 := by
    rw [quadPeriodRes_add_quadPeriodNonres hz, map_neg, map_one]
  rw [quadPeriodPoly_def, ← quadPeriodRes_mul_quadPeriodNonres_eq_pow hp2 hz]
  calc (X - C (quadPeriodRes p z)) * (X - C (quadPeriodNonres p z))
      = X ^ 2 - C (quadPeriodRes p z + quadPeriodNonres p z) * X +
          C (quadPeriodRes p z * quadPeriodNonres p z) := by rw [map_add, map_mul]; ring
    _ = X ^ 2 + X + C (quadPeriodRes p z * quadPeriodNonres p z) := by rw [hsum]; ring

/-- $\mathscr{R}_p(z)$ is a root of `ZMod.quadPeriodPoly p R`. -/
theorem eval_quadPeriodRes_quadPeriodPoly {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (quadPeriodPoly p R).eval (quadPeriodRes p z) = 0 := by
  rw [← X_sub_quadPeriodRes_mul_X_sub_quadPeriodNonres hp2 hz]; simp

/-- $\mathscr{N}_p(z)$ is a root of `ZMod.quadPeriodPoly p R`. -/
theorem eval_quadPeriodNonres_quadPeriodPoly {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {z : R} (hz : IsPrimitiveRoot z p) :
    (quadPeriodPoly p R).eval (quadPeriodNonres p z) = 0 := by
  rw [← X_sub_quadPeriodRes_mul_X_sub_quadPeriodNonres hp2 hz]; simp

/-- `aeval` form: $\mathscr{R}_p(z)$ is a root of `ZMod.quadPeriodPoly p S`. -/
theorem aeval_quadPeriodRes_quadPeriodPoly (S : Type*) [CommRing S] {R : Type*} [CommRing R]
    [IsDomain R] [Algebra S R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : R}
    (hz : IsPrimitiveRoot z p) : aeval (quadPeriodRes p z) (quadPeriodPoly p S) = 0 := by
  rw [aeval_def, ← eval_map, map_quadPeriodPoly, eval_quadPeriodRes_quadPeriodPoly hp2 hz]

/-- `aeval` form: $\mathscr{N}_p(z)$ is a root of `ZMod.quadPeriodPoly p S`. -/
theorem aeval_quadPeriodNonres_quadPeriodPoly (S : Type*) [CommRing S] {R : Type*} [CommRing R]
    [IsDomain R] [Algebra S R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {z : R}
    (hz : IsPrimitiveRoot z p) : aeval (quadPeriodNonres p z) (quadPeriodPoly p S) = 0 := by
  rw [aeval_def, ← eval_map, map_quadPeriodPoly, eval_quadPeriodNonres_quadPeriodPoly hp2 hz]

/-- **Galois / power shift of the algebraic quadratic Gauss sum**: over any commutative ring $R$,
for an odd prime $p \ne 2$, primitive $p$-th root $z \in R$, and $k \in \mathbb{N}$,
$g_p(z^k) = \left(\frac{k}{p}\right) g_p(z)$. -/
theorem algQuadGaussSum_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {z : R} (hz : IsPrimitiveRoot z p) (k : ℕ) :
    algQuadGaussSum p (z ^ k) = (legendreSym p k : R) * algQuadGaussSum p z := by
  rw [← pow_val_natCast_eq_pow hz.pow_eq_one k]
  rcases eq_or_ne (k : ZMod p) 0 with hk0 | hk0
  · rw [hk0, val_zero, pow_zero, algQuadGaussSum_one_right hp2,
      (legendreSym.eq_zero_iff p k).mpr (by simpa using hk0), Int.cast_zero, zero_mul]
  · rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp (isUnit_iff_ne_zero.mpr hk0) with
      hkR | hkN
    · rw [(isQuadResidue_natCast_iff_legendreSym_eq_one k).mp hkR, Int.cast_one, one_mul,
        algQuadGaussSum_eq_sub, algQuadGaussSum_eq_sub,
        quadPeriodRes_pow_of_mem_quadResidues hz (mem_quadResidues.mpr hkR),
        quadPeriodNonres_pow_of_mem_quadResidues hz (mem_quadResidues.mpr hkR)]
    · rw [(isQuadNonresidue_natCast_iff_legendreSym_eq_neg_one k).mp hkN, Int.cast_neg,
        Int.cast_one, neg_one_mul, algQuadGaussSum_eq_sub, algQuadGaussSum_eq_sub,
        quadPeriodRes_pow_of_mem_quadNonresidues hz (mem_quadNonresidues.mpr hkN),
        quadPeriodNonres_pow_of_mem_quadNonresidues hz (mem_quadNonresidues.mpr hkN), neg_sub]

/-- Over any commutative ring $R$, $\sum_{x \in R_p} (z^{\widetilde{x}})^2 = \mathscr{R}_p(z^2)$. -/
theorem sum_quadResidues_pow_sq {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    ∑ x ∈ quadResidues p, (z ^ x.val) ^ 2 = quadPeriodRes p (z ^ 2) := by
  rw [quadPeriodRes_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm, pow_mul]

/-- Over any commutative ring $R$, $\sum_{x \in N_p} (z^{\widetilde{x}})^2 = \mathscr{N}_p(z^2)$. -/
theorem sum_quadNonresidues_pow_sq {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    ∑ x ∈ quadNonresidues p, (z ^ x.val) ^ 2 = quadPeriodNonres p (z ^ 2) := by
  rw [quadPeriodNonres_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm, pow_mul]

end GaussSumAndVieta

section HalfCyclotomicFactorization

/-- `ZMod.halfCyclotomicRes p z` is monic over every commutative ring $R$. -/
theorem monic_halfCyclotomicRes {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    (halfCyclotomicRes p z).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `ZMod.halfCyclotomicNonres p z` is monic over every commutative ring $R$. -/
theorem monic_halfCyclotomicNonres {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    (halfCyclotomicNonres p z).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- `ZMod.halfCyclotomicRes` commutes with ring homomorphisms. -/
@[simp, grind =]
theorem map_halfCyclotomicRes {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ)
    [NeZero p] (z : R) : (halfCyclotomicRes p z).map f = halfCyclotomicRes p (f z) := by
  simp [halfCyclotomicRes_def, Polynomial.map_prod]

/-- `ZMod.halfCyclotomicNonres` commutes with ring homomorphisms. -/
@[simp, grind =]
theorem map_halfCyclotomicNonres {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ)
    [NeZero p] (z : R) : (halfCyclotomicNonres p z).map f = halfCyclotomicNonres p (f z) := by
  simp [halfCyclotomicNonres_def, Polynomial.map_prod]

/-- The next-to-leading coefficient of $\Phi_{p, +}(z; X)$ is $-\mathscr{R}_p(z)$. -/
@[simp, grind =]
theorem nextCoeff_halfCyclotomicRes {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    (halfCyclotomicRes p z).nextCoeff = -quadPeriodRes p z := by
  rw [halfCyclotomicRes_def, prod_X_sub_C_nextCoeff, quadPeriodRes_def]

/-- The next-to-leading coefficient of $\Phi_{p, -}(z; X)$ is $-\mathscr{N}_p(z)$. -/
@[simp, grind =]
theorem nextCoeff_halfCyclotomicNonres {R : Type*} [CommRing R] (p : ℕ) [NeZero p] (z : R) :
    (halfCyclotomicNonres p z).nextCoeff = -quadPeriodNonres p z := by
  rw [halfCyclotomicNonres_def, prod_X_sub_C_nextCoeff, quadPeriodNonres_def]

/-- For an odd prime $p \ne 2$, the degree-$((p - 1)/2 - 1)$ coefficient of $\Phi_{p, +}(z; X)$ is
$-\mathscr{R}_p(z)$. -/
theorem coeff_sub_one_halfCyclotomicRes {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (z : R) :
    (halfCyclotomicRes p z).coeff ((p - 1) / 2 - 1) = -quadPeriodRes p z := by
  have hpos : 0 < #(quadResidues p) := by
    rw [card_quadResidues_prime hp2]; have := (Fact.out : p.Prime).two_le; omega
  rw [halfCyclotomicRes_def, ← card_quadResidues_prime hp2,
    prod_X_sub_C_coeff_card_pred _ _ hpos, quadPeriodRes_def]

/-- For an odd prime $p \ne 2$, the degree-$((p - 1)/2 - 1)$ coefficient of $\Phi_{p, -}(z; X)$ is
$-\mathscr{N}_p(z)$. -/
theorem coeff_sub_one_halfCyclotomicNonres {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (z : R) :
    (halfCyclotomicNonres p z).coeff ((p - 1) / 2 - 1) = -quadPeriodNonres p z := by
  have hpos : 0 < #(quadNonresidues p) := by
    rw [card_quadNonresidues_prime hp2]; have := (Fact.out : p.Prime).two_le; omega
  rw [halfCyclotomicNonres_def, ← card_quadNonresidues_prime hp2,
    prod_X_sub_C_coeff_card_pred _ _ hpos, quadPeriodNonres_def]

/-- Over a nontrivial commutative ring, $\Phi_{p, +}(z; X)$ has `natDegree` $(p - 1)/2$. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicRes {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (z : R) : (halfCyclotomicRes p z).natDegree = (p - 1) / 2 := by
  rw [halfCyclotomicRes_def, natDegree_finsetProd_X_sub_C_eq_card, card_quadResidues_prime hp2]

/-- Over a nontrivial commutative ring, $\Phi_{p, -}(z; X)$ has `natDegree` $(p - 1)/2$. -/
@[simp, grind =]
theorem natDegree_halfCyclotomicNonres {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (z : R) : (halfCyclotomicNonres p z).natDegree = (p - 1) / 2 := by
  rw [halfCyclotomicNonres_def, natDegree_finsetProd_X_sub_C_eq_card,
    card_quadNonresidues_prime hp2]

/-- Over a nontrivial commutative ring, $\Phi_{p, +}(z; X)$ has `degree` $(p - 1)/2$. -/
@[simp, grind =]
theorem degree_halfCyclotomicRes {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (z : R) : (halfCyclotomicRes p z).degree = ((p - 1) / 2 : ℕ) := by
  rw [degree_eq_natDegree (monic_halfCyclotomicRes p z).ne_zero, natDegree_halfCyclotomicRes hp2]

/-- Over a nontrivial commutative ring, $\Phi_{p, -}(z; X)$ has `degree` $(p - 1)/2$. -/
@[simp, grind =] theorem degree_halfCyclotomicNonres {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (z : R) :
    (halfCyclotomicNonres p z).degree = ((p - 1) / 2 : ℕ) := by
  rw [degree_eq_natDegree (monic_halfCyclotomicNonres p z).ne_zero,
    natDegree_halfCyclotomicNonres hp2]

private lemma prod_X_sub_C_pow_val_pow_val_eq_of_isUnit {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] {z : R} (hz : z ^ p = 1) {c : ZMod p} (hc : IsUnit c) {S T : Finset (ZMod p)}
    (hST : ∀ x ∈ S, c * x ∈ T) (hTS : ∀ y ∈ T, c⁻¹ * y ∈ S) :
    ∏ x ∈ S, (X - C ((z ^ c.val) ^ x.val)) = ∏ y ∈ T, (X - C (z ^ y.val)) :=
  Finset.prod_bij (fun x _ ↦ c * x) hST (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne_zero h)
    (fun y hy ↦ ⟨c⁻¹ * y, hTS y hy, by rw [← mul_assoc, mul_inv_cancel₀ hc.ne_zero, one_mul]⟩)
    (fun x _ ↦ by rw [pow_val_pow_val_eq hz c x])

/-- Galois invariance of $\Phi_{p, +}(z; X)$ under unit quadratic residue shifts when $z^p = 1$. -/
theorem halfCyclotomicRes_pow_of_mem_quadResidues {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    {z : R} (hz : z ^ p = 1) {c : ZMod p} (hc : c ∈ quadResidues p) :
    halfCyclotomicRes p (z ^ c.val) = halfCyclotomicRes p z :=
  prod_X_sub_C_pow_val_pow_val_eq_of_isUnit hz (mem_quadResidues.mp hc).isUnit
    (fun _ hx ↦ mem_quadResidues.mpr ((mem_quadResidues.mp hc).mul (mem_quadResidues.mp hx)))
    (fun _ hy ↦ mem_quadResidues.mpr ((mem_quadResidues.mp hc).inv.mul (mem_quadResidues.mp hy)))

/-- Galois invariance of $\Phi_{p, -}(z; X)$ under unit quadratic residue shifts when $z^p = 1$. -/
theorem halfCyclotomicNonres_pow_of_mem_quadResidues {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] {z : R} (hz : z ^ p = 1) {c : ZMod p} (hc : c ∈ quadResidues p) :
    halfCyclotomicNonres p (z ^ c.val) = halfCyclotomicNonres p z :=
  prod_X_sub_C_pow_val_pow_val_eq_of_isUnit hz (mem_quadResidues.mp hc).isUnit
    (fun _ hx ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_mul_iff_right (mem_quadResidues.mp hc)).mpr (mem_quadNonresidues.mp hx)))
    (fun _ hy ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_mul_iff_right (mem_quadResidues.mp hc).inv).mpr
        (mem_quadNonresidues.mp hy)))

/-- Galois transposition of $\Phi_{p, +}(z; X)$ to $\Phi_{p, -}(z; X)$ under $c \in N_p$. -/
theorem halfCyclotomicRes_pow_of_mem_quadNonresidues {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] {z : R} (hz : z ^ p = 1) {c : ZMod p} (hc : c ∈ quadNonresidues p) :
    halfCyclotomicRes p (z ^ c.val) = halfCyclotomicNonres p z :=
  prod_X_sub_C_pow_val_pow_val_eq_of_isUnit hz (mem_quadNonresidues.mp hc).isUnit
    (fun _ hx ↦ mem_quadNonresidues.mpr
      ((mem_quadNonresidues.mp hc).mul_isQuadResidue (mem_quadResidues.mp hx)))
    (fun _ hy ↦ mem_quadResidues.mpr
      ((mem_quadNonresidues.mp hc).inv.mul_isQuadNonresidue (mem_quadNonresidues.mp hy)))

/-- Galois transposition of $\Phi_{p, -}(z; X)$ to $\Phi_{p, +}(z; X)$ under $c \in N_p$. -/
theorem halfCyclotomicNonres_pow_of_mem_quadNonresidues {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] {z : R} (hz : z ^ p = 1) {c : ZMod p} (hc : c ∈ quadNonresidues p) :
    halfCyclotomicNonres p (z ^ c.val) = halfCyclotomicRes p z :=
  prod_X_sub_C_pow_val_pow_val_eq_of_isUnit hz (mem_quadNonresidues.mp hc).isUnit
    (fun _ hx ↦ mem_quadResidues.mpr
      ((mem_quadNonresidues.mp hc).mul_isQuadNonresidue (mem_quadNonresidues.mp hx)))
    (fun _ hy ↦ mem_quadNonresidues.mpr
      ((mem_quadNonresidues.mp hc).inv.mul_isQuadResidue (mem_quadResidues.mp hy)))

/-- **Factorization of $X^p - 1$ over an integral domain**: for any prime $p$ and primitive $p$-th
root of unity $z \in R$, $X^p - 1 = (X - 1)\,\Phi_{p, +}(z; X)\,\Phi_{p, -}(z; X)$. -/
theorem X_pow_sub_one_eq_mul_halfCyclotomic {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    [Fact p.Prime] {z : R} (hz : IsPrimitiveRoot z p) :
    (X : R[X]) ^ p - 1 = (X - 1) * halfCyclotomicRes p z * halfCyclotomicNonres p z := by
  have hp : p.Prime := Fact.out
  have h1 := X_pow_sub_C_eq_prod hz hp.pos (one_pow p)
  rw [C_1] at h1; simp only [mul_one] at h1
  have hbij : ∏ i ∈ Finset.range p, (X - C (z ^ i)) = ∏ x : ZMod p, (X - C (z ^ x.val)) :=
    Finset.prod_bij (fun i _ ↦ (i : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simpa [val_natCast_of_lt (Finset.mem_range.mp hi₁),
          val_natCast_of_lt (Finset.mem_range.mp hi₂)] using congrArg ZMod.val heq)
      (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr x.val_lt, natCast_zmod_val x⟩)
      (fun i hi ↦ by rw [val_natCast_of_lt (Finset.mem_range.mp hi)])
  rw [h1, hbij, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    val_zero, pow_zero, C_1, univ_erase_zero_eq_unitFinset, ← quadResidues_union_quadNonresidues,
    Finset.prod_union (disjoint_quadResidues_quadNonresidues p),
    ← halfCyclotomicRes_def, ← halfCyclotomicNonres_def, mul_assoc]

/-- **Half-cyclotomic factorization of $\Phi_p(X)$**: over an integral domain $R$, for any prime $p$
and primitive $p$-th root of unity $z \in R$, $\Phi_p(X) = \Phi_{p, +}(z; X)\,\Phi_{p, -}(z; X)$. -/
theorem cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres {R : Type*} [CommRing R]
    [IsDomain R] {p : ℕ} [Fact p.Prime] {z : R} (hz : IsPrimitiveRoot z p) :
    Polynomial.cyclotomic p R = halfCyclotomicRes p z * halfCyclotomicNonres p z := by
  apply mul_left_cancel₀ (show (X - 1 : R[X]) ≠ 0 by simpa [C_1] using X_sub_C_ne_zero (1 : R))
  rw [← mul_assoc, ← X_pow_sub_one_eq_mul_halfCyclotomic hz, mul_comm,
    cyclotomic_prime_mul_X_sub_one]

end HalfCyclotomicFactorization

section HalfCyclotomicReciprocity

private lemma sum_eq_zero_of_mul_closed {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (s : Finset (ZMod p))
    (hs : ∀ r : ZMod p, r.IsQuadResidue → ∀ x ∈ s, r * x ∈ s) : ∑ x ∈ s, x = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hcard : 1 < #(quadResidues p) := by
    rw [card_quadResidues_prime hp2]
    rcases (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2 with ⟨k, rfl⟩; omega
  obtain ⟨r, hr, hr1⟩ := Finset.exists_mem_ne hcard 1
  have hrR : r.IsQuadResidue := mem_quadResidues.mp hr
  have hmul : r * (∑ x ∈ s, x) = ∑ x ∈ s, x := by
    rw [Finset.mul_sum]
    exact Finset.sum_bij (fun x _ ↦ r * x) (hs r hrR)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hrR.isUnit.ne_zero h)
      (fun y hy ↦ ⟨r⁻¹ * y, hs r⁻¹ hrR.inv y hy,
        by rw [← mul_assoc, mul_inv_cancel₀ hrR.isUnit.ne_zero, one_mul]⟩) (fun _ _ ↦ rfl)
  exact (mul_eq_zero.mp (by linear_combination hmul : (r - 1) * ∑ x ∈ s, x = 0)).resolve_left
    (sub_ne_zero.mpr hr1)

/-- For any prime $p > 3$, $\sum_{x \in R_p} x = 0$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem sum_quadResidues_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∑ x ∈ quadResidues p, x = 0 :=
  sum_eq_zero_of_mul_closed hp3 _ fun _ hr _ hx ↦
    mem_quadResidues.mpr (hr.mul (mem_quadResidues.mp hx))

/-- For any prime $p > 3$, $\sum_{x \in N_p} x = 0$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem sum_quadNonresidues_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    ∑ x ∈ quadNonresidues p, x = 0 :=
  sum_eq_zero_of_mul_closed hp3 _ fun _ hr _ hx ↦
    mem_quadNonresidues.mpr (hr.mul_isQuadNonresidue (mem_quadNonresidues.mp hx))

private lemma pow_sum_val_eq_pow_val_sum {R : Type*} [CommMonoid R] {p : ℕ} [NeZero p]
    {z : R} (hz : z ^ p = 1) (s : Finset (ZMod p)) :
    ∏ x ∈ s, z ^ x.val = z ^ (∑ x ∈ s, x).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_val_mul_pow_val_eq hz]

private lemma eval_zero_prod_X_sub_C_pow_val {R : Type*} [CommRing R] {p : ℕ} [NeZero p]
    {z : R} (hz : z ^ p = 1) (s : Finset (ZMod p)) :
    (∏ x ∈ s, (X - C (z ^ x.val))).eval 0 = (-1 : R) ^ #s * z ^ (∑ x ∈ s, x).val := by
  rw [eval_prod, Finset.prod_congr rfl (fun x _ ↦ show (X - C (z ^ x.val)).eval 0 =
      (-1 : R) * z ^ x.val by simp), Finset.prod_mul_distrib, Finset.prod_const,
    pow_sum_val_eq_pow_val_sum hz]

/-- For a prime $p > 3$ and $z^p = 1$, $\Phi_{p, +}(z; 0) = \left(\frac{-1}{p}\right)$. -/
theorem eval_zero_halfCyclotomicRes {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {z : R} (hz : z ^ p = 1) : (halfCyclotomicRes p z).eval 0 = (legendreSym p (-1) : R) := by
  have hp2 : p ≠ 2 := by omega
  rw [halfCyclotomicRes_def, eval_zero_prod_X_sub_C_pow_val hz, card_quadResidues_prime hp2,
    sum_quadResidues_eq_zero hp3, val_zero, pow_zero, mul_one, legendreSym_neg_one_eq_pow hp2,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- For a prime $p > 3$ and $z^p = 1$, $\Phi_{p, -}(z; 0) = \left(\frac{-1}{p}\right)$. -/
theorem eval_zero_halfCyclotomicNonres {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) {z : R} (hz : z ^ p = 1) :
    (halfCyclotomicNonres p z).eval 0 = (legendreSym p (-1) : R) := by
  have hp2 : p ≠ 2 := by omega
  rw [halfCyclotomicNonres_def, eval_zero_prod_X_sub_C_pow_val hz, card_quadNonresidues_prime hp2,
    sum_quadNonresidues_eq_zero hp3, val_zero, pow_zero, mul_one, legendreSym_neg_one_eq_pow hp2,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma reverse_X_sub_C_of_mul_eq_one {R : Type*} [CommRing R] [Nontrivial R] {u v : R}
    (huv : u * v = 1) : (X - C u).reverse = -C u * (X - C v) := by
  rw [reverse, natDegree_X_sub_C, sub_eq_add_neg, reflect_add, reflect_one_X, ← C_neg, reflect_C,
    pow_one, C_neg, mul_sub, neg_mul, neg_mul, ← C_mul, huv, C_1]; ring

private lemma reverse_prod_monic {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (hf : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction with
  | empty => simpa using reverse_C (1 : R)
  | insert a s ha ih =>
    have hfa : (f a).Monic := hf a (Finset.mem_insert_self a s)
    have hfs : (∏ i ∈ s, f i).Monic := monic_prod_of_monic s f fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      reverse_mul (by rw [hfa.leadingCoeff, hfs.leadingCoeff, mul_one]; exact one_ne_zero),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma reverse_prod_X_sub_C_pow_val {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ}
    [NeZero p] {z : R} (hz : z ^ p = 1) (s : Finset (ZMod p)) :
    (∏ x ∈ s, (X - C (z ^ x.val))).reverse =
      (-1 : R[X]) ^ #s * C (z ^ (∑ x ∈ s, x).val) * ∏ x ∈ s, (X - C (z ^ (-x).val)) := by
  rw [reverse_prod_monic s _ (fun _ _ ↦ monic_X_sub_C _)]
  have hterm : ∀ x ∈ s, (X - C (z ^ x.val)).reverse =
      (-1 : R[X]) * C (z ^ x.val) * (X - C (z ^ (-x).val)) := fun x _ ↦ by
    rw [reverse_X_sub_C_of_mul_eq_one
      (by rw [pow_val_mul_pow_val_eq hz, add_neg_cancel, val_zero, pow_zero]), neg_one_mul]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, ← map_prod C, pow_sum_val_eq_pow_val_sum hz]

private lemma prod_X_sub_C_pow_neg_val {R : Type*} [CommRing R] {p : ℕ} (z : R)
    {S T : Finset (ZMod p)} (hST : ∀ x ∈ S, -x ∈ T) (hTS : ∀ y ∈ T, -y ∈ S) :
    ∏ x ∈ S, (X - C (z ^ (-x).val)) = ∏ y ∈ T, (X - C (z ^ y.val)) :=
  Finset.prod_bij (fun x _ ↦ -x) hST (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun y hy ↦ ⟨-y, hTS y hy, neg_neg y⟩) (fun _ _ ↦ rfl)

/-- **Self-reciprocity of $\Phi_{p, +}(z; X)$ for $p \equiv 1 \pmod 4$**: over a nontrivial
commutative ring $R$, when $p \equiv 1 \pmod 4$ is prime and $z^p = 1$,
$(\Phi_{p, +}(z; X))^{\mathrm{rev}} = \Phi_{p, +}(z; X)$. -/
theorem reverse_halfCyclotomicRes_of_mod_four_eq_one {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {z : R} (hz : z ^ p = 1) :
    (halfCyclotomicRes p z).reverse = halfCyclotomicRes p z := by
  have hp3 : 3 < p := by have := (Fact.out : p.Prime).two_le; omega
  have hm1 := isQuadResidue_neg_one_of_mod_four_eq_one hp4
  have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [halfCyclotomicRes_def, reverse_prod_X_sub_C_pow_val hz, card_quadResidues_prime (by omega),
    heven.neg_one_pow, sum_quadResidues_eq_zero hp3, val_zero, pow_zero, C_1, mul_one, one_mul]
  exact prod_X_sub_C_pow_neg_val z
    (fun _ hx ↦ mem_quadResidues.mpr (by simpa using hm1.mul (mem_quadResidues.mp hx)))
    (fun _ hy ↦ mem_quadResidues.mpr (by simpa using hm1.mul (mem_quadResidues.mp hy)))

/-- **Self-reciprocity of $\Phi_{p, -}(z; X)$ for $p \equiv 1 \pmod 4$**: over a nontrivial
commutative ring $R$, when $p \equiv 1 \pmod 4$ is prime and $z^p = 1$,
$(\Phi_{p, -}(z; X))^{\mathrm{rev}} = \Phi_{p, -}(z; X)$. -/
theorem reverse_halfCyclotomicNonres_of_mod_four_eq_one {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) {z : R} (hz : z ^ p = 1) :
    (halfCyclotomicNonres p z).reverse = halfCyclotomicNonres p z := by
  have hp3 : 3 < p := by have := (Fact.out : p.Prime).two_le; omega
  have hm1 := isQuadResidue_neg_one_of_mod_four_eq_one hp4
  have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [halfCyclotomicNonres_def, reverse_prod_X_sub_C_pow_val hz,
    card_quadNonresidues_prime (by omega), heven.neg_one_pow, sum_quadNonresidues_eq_zero hp3,
    val_zero, pow_zero, C_1, mul_one, one_mul]
  exact prod_X_sub_C_pow_neg_val z
    (fun _ hx ↦ mem_quadNonresidues.mpr
      (by simpa using hm1.mul_isQuadNonresidue (mem_quadNonresidues.mp hx)))
    (fun _ hy ↦ mem_quadNonresidues.mpr
      (by simpa using hm1.mul_isQuadNonresidue (mem_quadNonresidues.mp hy)))

/-- **Conjugate anti-reciprocity of $\Phi_{p, +}(z; X)$ for $p \equiv 3 \pmod 4$, $p > 3$**: over a
nontrivial commutative ring $R$, when $p \equiv 3 \pmod 4$ ($p > 3$) is prime and $z^p = 1$,
$(\Phi_{p, +}(z; X))^{\mathrm{rev}} = -\Phi_{p, -}(z; X)$. -/
theorem reverse_halfCyclotomicRes_of_mod_four_eq_three {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) {z : R} (hz : z ^ p = 1) :
    (halfCyclotomicRes p z).reverse = -halfCyclotomicNonres p z := by
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [halfCyclotomicRes_def, halfCyclotomicNonres_def, reverse_prod_X_sub_C_pow_val hz,
    card_quadResidues_prime (by omega), hodd.neg_one_pow, sum_quadResidues_eq_zero hp3, val_zero,
    pow_zero, C_1, mul_one, neg_one_mul]
  exact congrArg Neg.neg <| prod_X_sub_C_pow_neg_val z
    (fun x hx ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_neg_iff_isQuadResidue hp4 x).mpr (mem_quadResidues.mp hx)))
    (fun y hy ↦ mem_quadResidues.mpr
      ((isQuadResidue_neg_iff_isQuadNonresidue hp4 y).mpr (mem_quadNonresidues.mp hy)))

/-- **Conjugate anti-reciprocity of $\Phi_{p, -}(z; X)$ for $p \equiv 3 \pmod 4$, $p > 3$**: over a
nontrivial commutative ring $R$, when $p \equiv 3 \pmod 4$ ($p > 3$) is prime and $z^p = 1$,
$(\Phi_{p, -}(z; X))^{\mathrm{rev}} = -\Phi_{p, +}(z; X)$. -/
theorem reverse_halfCyclotomicNonres_of_mod_four_eq_three {R : Type*} [CommRing R] [Nontrivial R]
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) {z : R} (hz : z ^ p = 1) :
    (halfCyclotomicNonres p z).reverse = -halfCyclotomicRes p z := by
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [halfCyclotomicNonres_def, halfCyclotomicRes_def, reverse_prod_X_sub_C_pow_val hz,
    card_quadNonresidues_prime (by omega), hodd.neg_one_pow, sum_quadNonresidues_eq_zero hp3,
    val_zero, pow_zero, C_1, mul_one, neg_one_mul]
  exact congrArg Neg.neg <| prod_X_sub_C_pow_neg_val z
    (fun x hx ↦ mem_quadResidues.mpr
      ((isQuadResidue_neg_iff_isQuadNonresidue hp4 x).mpr (mem_quadNonresidues.mp hx)))
    (fun y hy ↦ mem_quadNonresidues.mpr
      ((isQuadNonresidue_neg_iff_isQuadResidue hp4 y).mpr (mem_quadResidues.mp hy)))

/-- At $p = 3$, over any nontrivial commutative ring $R$ with $z^3 = 1$,
$(\Phi_{3, +}(z; X))^{\mathrm{rev}} = -z\,\Phi_{3, -}(z; X)$. -/
theorem reverse_halfCyclotomicRes_three {R : Type*} [CommRing R] [Nontrivial R] {z : R}
    (hz : z ^ 3 = 1) : (halfCyclotomicRes 3 z).reverse = -C z * halfCyclotomicNonres 3 z := by
  rw [halfCyclotomicRes_def, halfCyclotomicNonres_def, reverse_prod_X_sub_C_pow_val hz,
    quadResidues_three, quadNonresidues_three]
  simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, Finset.prod_singleton,
    neg_one_mul]
  rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, show (-1 : ZMod 3) = 2 from rfl]

/-- At $p = 3$, over any nontrivial commutative ring $R$ with $z^3 = 1$,
$(\Phi_{3, -}(z; X))^{\mathrm{rev}} = -z^2\,\Phi_{3, +}(z; X)$. -/
theorem reverse_halfCyclotomicNonres_three {R : Type*} [CommRing R] [Nontrivial R] {z : R}
    (hz : z ^ 3 = 1) :
    (halfCyclotomicNonres 3 z).reverse = -C (z ^ 2) * halfCyclotomicRes 3 z := by
  rw [halfCyclotomicNonres_def, halfCyclotomicRes_def, reverse_prod_X_sub_C_pow_val hz,
    quadResidues_three, quadNonresidues_three]
  simp only [Finset.card_singleton, pow_one, Finset.sum_singleton, Finset.prod_singleton,
    neg_one_mul]
  rw [show (2 : ZMod 3).val = 2 from rfl, show (-2 : ZMod 3) = 1 from rfl]

end HalfCyclotomicReciprocity

section Witnesses

/-- Concrete witness at $p = 5 \equiv 1 \pmod 4$: $P_5(X) = X^2 + X - 1 \in \mathbb{Z}[X]$. -/
theorem quadPeriodPoly_five_int : quadPeriodPoly 5 ℤ = X ^ 2 + X - 1 := by
  rw [quadPeriodPoly_of_mod_four_eq_one (by decide : 5 % 4 = 1) ℤ]; norm_num

/-- Concrete witness at $p = 7 \equiv 3 \pmod 4$: $P_7(X) = X^2 + X + 2 \in \mathbb{Z}[X]$. -/
theorem quadPeriodPoly_seven_int : quadPeriodPoly 7 ℤ = X ^ 2 + X + 2 := by
  rw [quadPeriodPoly_of_mod_four_eq_three (by decide : 7 % 4 = 3) ℤ]; norm_num

private lemma isPrimitiveRoot_of_prime_pow_eq_one {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) {z : R} (hzp : z ^ p = 1) (hz1 : z ≠ 1) : IsPrimitiveRoot z p := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨hzp, fun l hl ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd (l.gcd p) (Nat.gcd_dvd_right l p) with hg1 | hgp
  · exfalso; apply hz1
    have hgcd : z ^ (l.gcd p) = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hl) (orderOf_dvd_of_pow_eq_one hzp))
    rwa [hg1, pow_one] at hgcd
  · exact hgp ▸ Nat.gcd_dvd_left l p

/-- Concrete `[Nontrivial]` non-vacuity witness at $p = 5$ in $\mathbb{Z}/11\mathbb{Z}$:
`ZMod.algQuadGaussSum 5 (4 : ZMod 11) ≠ 0` and its square equals $5$. -/
theorem exists_algQuadGaussSum_five_ne_zero :
    ∃ z : ZMod 11, IsPrimitiveRoot z 5 ∧ algQuadGaussSum 5 z ≠ 0 ∧
      (algQuadGaussSum 5 z) ^ 2 = 5 := by
  have hz : IsPrimitiveRoot (4 : ZMod 11) 5 :=
    isPrimitiveRoot_of_prime_pow_eq_one (by decide) (by decide) (by decide)
  have hne : (0 : ZMod 11) ≠ 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hsq : (algQuadGaussSum 5 (4 : ZMod 11)) ^ 2 = 5 := by
    rw [algQuadGaussSum_sq (by decide : 5 ≠ 2) hz, legendreSym.at_neg_one (by decide),
      χ₄_nat_one_mod_four (by decide), Int.cast_one, one_mul, Nat.cast_ofNat]
  exact ⟨4, hz, fun h0 ↦ hne (by rw [← hsq, h0, zero_pow (by decide)]), hsq⟩

/-- Concrete `[Nontrivial]` non-tautology witness at $p = 7$ in $\mathbb{Z}/29\mathbb{Z}$:
$\Phi_{7, +}(7; X) \ne \Phi_{7, -}(7; X)$ and $\Phi_{7, +}(7; X)\Phi_{7, -}(7; X) = \Phi_7(X)$. -/
theorem exists_halfCyclotomicRes_ne_halfCyclotomicNonres_seven :
    ∃ z : ZMod 29, IsPrimitiveRoot z 7 ∧
      halfCyclotomicRes 7 z ≠ halfCyclotomicNonres 7 z ∧
      halfCyclotomicRes 7 z * halfCyclotomicNonres 7 z = Polynomial.cyclotomic 7 (ZMod 29) := by
  have hz : IsPrimitiveRoot (7 : ZMod 29) 7 :=
    isPrimitiveRoot_of_prime_pow_eq_one (by decide) (by decide) (by decide)
  have hne : (0 : ZMod 29) ≠ -7 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  refine ⟨7, hz, fun heq ↦ ?_,
    (cyclotomic_eq_halfCyclotomicRes_mul_halfCyclotomicNonres hz).symm⟩
  have hnc := congrArg Polynomial.nextCoeff heq
  rw [nextCoeff_halfCyclotomicRes, nextCoeff_halfCyclotomicNonres, neg_inj,
    ← sub_eq_zero, ← algQuadGaussSum_eq_sub] at hnc
  have hsq := algQuadGaussSum_sq (by decide : 7 ≠ 2) hz
  rw [hnc, zero_pow (by decide), legendreSym.at_neg_one (by decide),
    χ₄_nat_three_mod_four (by decide), Int.cast_neg, Int.cast_one, neg_one_mul,
    Nat.cast_ofNat] at hsq
  exact hne hsq

end Witnesses

end ZMod
