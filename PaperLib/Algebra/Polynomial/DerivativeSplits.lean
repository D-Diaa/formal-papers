module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.Polynomial.Rolle

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.RootCoordinates
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Discriminant Shifts, Iterated Derivatives, and Rolle Splitting

This module develops discriminant invariance under affine translations, explicit non-monic
discriminant formulas in low degree, degree and leading-coefficient calculus for iterated formal
derivatives, falling-factorial cancellation identities, and splitting and discriminant
nonnegativity of derivatives over ordered fields with the polynomial Rolle property (and in
particular over ordered real closed fields such as `ℝ`):

1. **Shift invariance and non-monic low-degree discriminants**:
   combining `Polynomial.discr_comp_X_add_C` and `Polynomial.taylor_apply` yields shift invariance
   under `X ↦ X - a` (`Polynomial.discr_comp_X_sub_C`) and `Polynomial.taylor`
   (`Polynomial.discr_taylor`); specializing `Polynomial.discr_of_degree_eq_two`,
   `Polynomial.discr_of_degree_eq_three`, `Polynomial.discr_map_of_natDegree_eq`,
   `TauCeti.discr_C_mul`, and `TauCeti.discr_depressedQuartic` yields explicit non-monic formulas
   for quadratics (`Polynomial.discr_quadratic`), depressed cubics
   (`Polynomial.discr_depressedCubic_mul`), and depressed quartics over domains
   (`Polynomial.discr_depressedQuartic_mul`).
2. **Iterated derivatives and falling-factorial identities**:
   from `Polynomial.coeff_iterate_derivative` and `Polynomial.natDegree_iterate_derivative`, we
   derive exact coefficient (`Polynomial.coeff_iterate_derivative_eq`), degree
   (`Polynomial.natDegree_iterate_derivative_eq`), leading-coefficient
   (`Polynomial.leadingCoeff_iterate_derivative_eq`), and monic normalization
   (`Polynomial.monic_inv_descFactorial_mul_iterate_derivative`) formulas in characteristic zero,
   alongside the terminal falling-factorial cancellation law
   (`Polynomial.descFactorial_mul_factorial_terminal`) and its characteristic-zero division form
   (`Polynomial.factorial_div_factorial_mul_descFactorial`).
3. **Rolle splitting and discriminant nonnegativity**:
   combining `TauCeti.PolynomialRolle.charZero`,
   `TauCeti.PolynomialRolle.card_roots_le_derivative`, and
   `TauCeti.RealClosure.polynomialRolle_of_isRealClosed` establishes that formal derivatives and
   iterated derivatives preserve splitting over Rolle fields and ordered real closed fields
   (`Polynomial.Splits.derivative_of_polynomialRolle`,
   `Polynomial.Splits.iterate_derivative_of_polynomialRolle`, `Polynomial.Splits.derivative`,
   `Polynomial.Splits.iterate_derivative`). Using `Polynomial.exists_isRootEnumeration_iff_splits`
   and `Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`, we show every polynomial that
   splits over a domain has square discriminant (`Polynomial.Splits.isSquare_discr`) and hence
   nonnegative discriminant in any strictly ordered domain (`Polynomial.discr_nonneg_of_splits`).
4. **Positive and sharpness witnesses**:
   concrete witnesses verify the theorem on the real cubic `(X - C 1) * (X - C 2) * (X - C 4)`,
   show `Splits` is essential via `(X ^ 2 + 1 : ℝ[X])` with discriminant `-4`, and show
   `PolynomialRolle`/`IsRealClosed` is essential via `X * (X - 1) * (X + 1) : ℚ[X]`.

## Main declarations

* `Polynomial.discr_comp_X_sub_C`, `Polynomial.discr_taylor`
* `Polynomial.discr_quadratic`, `Polynomial.discr_depressedCubic_mul`,
  `Polynomial.discr_depressedQuartic_mul`
* `Polynomial.coeff_iterate_derivative_eq`, `Polynomial.natDegree_iterate_derivative_eq`,
  `Polynomial.leadingCoeff_iterate_derivative_eq`,
  `Polynomial.monic_inv_descFactorial_mul_iterate_derivative`
* `Polynomial.descFactorial_mul_factorial_terminal`,
  `Polynomial.factorial_div_factorial_mul_descFactorial`
* `Polynomial.Splits.derivative_of_polynomialRolle`,
  `Polynomial.Splits.iterate_derivative_of_polynomialRolle`, `Polynomial.Splits.derivative`,
  `Polynomial.Splits.iterate_derivative`
* `Polynomial.Splits.isSquare_discr`, `Polynomial.discr_nonneg_of_splits`,
  `Polynomial.discr_iterate_derivative_nonneg_of_polynomialRolle`,
  `Polynomial.discr_iterate_derivative_nonneg`
* `Polynomial.real_cubic_splits_derivative_splits_discr_nonneg`,
  `Polynomial.not_splits_X_sq_add_one_real`, `Polynomial.discr_X_sq_add_one_real_lt_zero`,
  `Polynomial.rat_cubic_splits_not_derivative_splits`
-/

public section

namespace Polynomial

/-! ### Shift invariance and non-monic low-degree discriminants -/

section DiscriminantShifts

/-- Substituting `X - C a` preserves the polynomial discriminant over any commutative ring. -/
theorem discr_comp_X_sub_C {R : Type*} [CommRing R] (f : R[X]) (a : R) :
    (f.comp (X - C a)).discr = f.discr := by
  rw [sub_eq_add_neg, ← C_neg, discr_comp_X_add_C]

/-- The Taylor shift `f.taylor a` has the same discriminant as `f` over any commutative ring. -/
theorem discr_taylor {R : Type*} [CommRing R] (f : R[X]) (a : R) :
    (f.taylor a).discr = f.discr := by
  rw [taylor_apply, discr_comp_X_add_C]

/-- Explicit discriminant formula `B^2 - 4 A C` for a non-monic quadratic polynomial
`C A * X^2 + C B * X + C C` with `A ≠ 0` over any commutative ring. -/
theorem discr_quadratic {R : Type*} [CommRing R] {A : R} (hA : A ≠ 0) (B C : R) :
    (Polynomial.C A * X ^ 2 + Polynomial.C B * X + Polynomial.C C).discr = B ^ 2 - 4 * A * C := by
  have hdeg : (Polynomial.C A * X ^ 2 + Polynomial.C B * X + Polynomial.C C).degree = 2 := by
    compute_degree!
  rw [discr_of_degree_eq_two hdeg]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- Explicit discriminant formula `-4 A B^3 - 27 A^2 C^2` for a non-monic depressed cubic
`C A * X^3 + C B * X + C C` with `A ≠ 0` over any commutative ring. -/
theorem discr_depressedCubic_mul {R : Type*} [CommRing R] {A : R} (hA : A ≠ 0) (B C : R) :
    (Polynomial.C A * X ^ 3 + Polynomial.C B * X + Polynomial.C C).discr =
      -4 * A * B ^ 3 - 27 * A ^ 2 * C ^ 2 := by
  have hdeg : (Polynomial.C A * X ^ 3 + Polynomial.C B * X + Polynomial.C C).degree = 3 := by
    compute_degree!
  rw [discr_of_degree_eq_three hdeg]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Explicit discriminant formula for a non-monic depressed quartic
`C A * X^4 + C B * X^2 + C C * X + C D` with `A ≠ 0` over any integral domain. -/
theorem discr_depressedQuartic_mul {R : Type*} [CommRing R] [IsDomain R] {A : R} (hA : A ≠ 0)
    (B C D : R) :
    (Polynomial.C A * X ^ 4 + Polynomial.C B * X ^ 2 + Polynomial.C C * X +
        Polynomial.C D).discr =
      256 * A ^ 3 * D ^ 3 - 128 * A ^ 2 * B ^ 2 * D ^ 2 + 144 * A ^ 2 * B * C ^ 2 * D -
        27 * A ^ 2 * C ^ 4 + 16 * A * B ^ 4 * D - 4 * A * B ^ 3 * C ^ 2 := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R K
  let f : R[X] :=
    Polynomial.C A * X ^ 4 + Polynomial.C B * X ^ 2 + Polynomial.C C * X + Polynomial.C D
  have ha : φ A ≠ 0 := (map_ne_zero_iff φ hφ).mpr hA
  let g : K[X] :=
    X ^ 4 + Polynomial.C (φ B / φ A) * X ^ 2 + Polynomial.C (φ C / φ A) * X +
      Polynomial.C (φ D / φ A)
  have hmap : f.map φ = Polynomial.C (φ A) * g := by
    dsimp [f, g]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X]
    rw [mul_add, mul_add, mul_add]
    congr 1
    · congr 1
      · congr 1
        · rw [← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]
      · rw [← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]
    · rw [← Polynomial.C_mul, mul_div_cancel₀ _ ha]
  have hgdeg : g.natDegree = 4 := by
    dsimp [g]
    compute_degree!
  have hscale := TauCeti.discr_C_mul (f := g) (φ A) ha
  rw [← hmap, discr_map_of_natDegree_eq φ (natDegree_map_eq_of_injective hφ f), hgdeg,
    TauCeti.discr_depressedQuartic] at hscale
  apply hφ
  rw [hscale]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  field_simp [ha]

end DiscriminantShifts

/-! ### Iterated derivatives, degree preservation, and falling-factorial identities -/

section IteratedDerivativeCalculus

/-- The `m`-th coefficient of the `k`-th formal derivative `derivative^[k] p` is
`((m + k).descFactorial k : R) * p.coeff (m + k)` over any semiring. -/
theorem coeff_iterate_derivative_eq {R : Type*} [Semiring R] (p : R[X]) (k m : ℕ) :
    (derivative^[k] p).coeff m = ((m + k).descFactorial k : R) * p.coeff (m + k) := by
  rw [coeff_iterate_derivative, nsmul_eq_mul]

/-- Over a zero-divisor-free commutative semiring of characteristic zero, taking `k ≤ p.natDegree`
derivatives lowers the degree by exactly `k`. -/
theorem natDegree_iterate_derivative_eq {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [CharZero R] {p : R[X]} {k : ℕ} (hk : k ≤ p.natDegree) :
    (derivative^[k] p).natDegree = p.natDegree - k := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [natDegree_zero, nonpos_iff_eq_zero] at hk
    subst hk
    simp
  have hcoeff : (derivative^[k] p).coeff (p.natDegree - k) ≠ 0 := by
    rw [coeff_iterate_derivative_eq, Nat.sub_add_cancel hk]
    refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hp)
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  exact le_antisymm (natDegree_iterate_derivative p k) (le_natDegree_of_ne_zero hcoeff)

/-- Over a zero-divisor-free commutative semiring of characteristic zero, the leading coefficient
of `derivative^[k] p` for `k ≤ p.natDegree` is `(p.natDegree.descFactorial k : R) * p.leadingCoeff`.
-/
theorem leadingCoeff_iterate_derivative_eq {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    [CharZero R] {p : R[X]} {k : ℕ} (hk : k ≤ p.natDegree) :
    (derivative^[k] p).leadingCoeff = (p.natDegree.descFactorial k : R) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_iterate_derivative_eq hk, coeff_iterate_derivative_eq,
    Nat.sub_add_cancel hk, leadingCoeff]

/-- Over a field of characteristic zero, scaling the `k`-th derivative (`k ≤ p.natDegree`) of a
monic polynomial `p` by `(p.natDegree.descFactorial k : R)⁻¹` yields a monic polynomial. -/
theorem monic_inv_descFactorial_mul_iterate_derivative {R : Type*} [Field R] [CharZero R]
    {p : R[X]} (hp : p.Monic) {k : ℕ} (hk : k ≤ p.natDegree) :
    (C ((p.natDegree.descFactorial k : R)⁻¹) * derivative^[k] p).Monic := by
  have hdesc : (p.natDegree.descFactorial k : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_iterate_derivative_eq hk,
    hp.leadingCoeff, mul_one, inv_mul_cancel₀ hdesc]

/-- Terminal falling-factorial cancellation identity in `ℕ`: for `j ≤ r` and `r ≤ n`,
`r! * (n - j).descFactorial (n - r) * n.descFactorial j = r.descFactorial j * n!`. -/
theorem descFactorial_mul_factorial_terminal {j r n : ℕ} (hj : j ≤ r) (hr : r ≤ n) :
    r.factorial * (n - j).descFactorial (n - r) * n.descFactorial j =
      r.descFactorial j * n.factorial := by
  apply Nat.mul_left_cancel (Nat.factorial_pos (r - j))
  have hsub : (n - j) - (n - r) = r - j := by omega
  have h1 : (r - j).factorial * (n - j).descFactorial (n - r) = (n - j).factorial := by
    rw [← hsub]
    exact Nat.factorial_mul_descFactorial (by omega)
  calc
    (r - j).factorial * (r.factorial * (n - j).descFactorial (n - r) * n.descFactorial j)
      = r.factorial * ((r - j).factorial * (n - j).descFactorial (n - r)) * n.descFactorial j := by
        ring
    _ = r.factorial * ((n - j).factorial * n.descFactorial j) := by rw [h1]; ring
    _ = r.factorial * n.factorial := by rw [Nat.factorial_mul_descFactorial (hj.trans hr)]
    _ = ((r - j).factorial * r.descFactorial j) * n.factorial := by
        rw [Nat.factorial_mul_descFactorial hj]
    _ = (r - j).factorial * (r.descFactorial j * n.factorial) := by ring

/-- Division form of `Polynomial.descFactorial_mul_factorial_terminal` over any field of
characteristic zero: for `j ≤ r` and `r ≤ n`,
`(r! : R) / (n! : R) * ((n - j).descFactorial (n - r) : R) =
(r.descFactorial j : R) / (n.descFactorial j : R)`. -/
theorem factorial_div_factorial_mul_descFactorial {R : Type*} [Field R] [CharZero R]
    {j r n : ℕ} (hj : j ≤ r) (hr : r ≤ n) :
    (r.factorial : R) / (n.factorial : R) * ((n - j).descFactorial (n - r) : R) =
      (r.descFactorial j : R) / (n.descFactorial j : R) := by
  have hnfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hndesc : (n.descFactorial j : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hj.trans hr)).ne'
  field_simp [hnfac, hndesc]
  exact_mod_cast (by
    rw [Nat.mul_comm n.factorial (r.descFactorial j)]
    exact descFactorial_mul_factorial_terminal hj hr)

end IteratedDerivativeCalculus

/-! ### Rolle splitting and discriminant nonnegativity -/

section RolleSplitting

/-- Over any linearly ordered field satisfying `TauCeti.PolynomialRolle`, the formal derivative of
a split polynomial also splits. -/
theorem Splits.derivative_of_polynomialRolle {R : Type*} [Field R] [LinearOrder R]
    (hR : TauCeti.PolynomialRolle R) {p : R[X]} (hp : p.Splits) : p.derivative.Splits := by
  have := hR.charZero
  by_cases hpdeg : p.natDegree = 0
  · rw [derivative_of_natDegree_zero hpdeg]
    exact Splits.zero
  have hpos : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hpdeg
  have hderdeg : p.derivative.natDegree = p.natDegree - 1 :=
    natDegree_iterate_derivative_eq (k := 1) hpos
  have hcard : p.derivative.natDegree ≤ p.derivative.roots.card := by
    have hrolle := hR.card_roots_le_derivative p
    rw [← hp.natDegree_eq_card_roots] at hrolle
    omega
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' p.derivative) hcard)

/-- Over any linearly ordered field satisfying `TauCeti.PolynomialRolle`, every iterated formal
derivative of a split polynomial splits. -/
theorem Splits.iterate_derivative_of_polynomialRolle {R : Type*} [Field R] [LinearOrder R]
    (hR : TauCeti.PolynomialRolle R) {p : R[X]} (hp : p.Splits) (k : ℕ) :
    (Polynomial.derivative^[k] p).Splits := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Splits.derivative_of_polynomialRolle hR ih

/-- Over any ordered real closed field, the formal derivative of a split polynomial splits. -/
theorem Splits.derivative {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {p : R[X]} (hp : p.Splits) : p.derivative.Splits :=
  Splits.derivative_of_polynomialRolle TauCeti.RealClosure.polynomialRolle_of_isRealClosed hp

/-- Over any ordered real closed field, every iterated formal derivative of a split polynomial
splits. -/
theorem Splits.iterate_derivative {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {p : R[X]} (hp : p.Splits) (k : ℕ) :
    (Polynomial.derivative^[k] p).Splits :=
  Splits.iterate_derivative_of_polynomialRolle
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed hp k

/-- Every polynomial that splits over an integral domain has a square discriminant. -/
theorem Splits.isSquare_discr {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p.Splits) : IsSquare p.discr := by
  classical
  have hdeg : (p.map (algebraMap R R)).natDegree = Fintype.card (Fin p.natDegree) := by simp
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hdeg).mpr (by simpa using hp)
  have hformula := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hformula
  let δ : R := p.leadingCoeff ^ (p.natDegree - 1) * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)
  refine ⟨δ, ?_⟩
  have hexp : 2 * p.natDegree - 2 = (p.natDegree - 1) + (p.natDegree - 1) := by omega
  have hprod :
      (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) * (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
        ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  calc
    p.discr = p.leadingCoeff ^ (2 * p.natDegree - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 :=
      hformula
    _ = (p.leadingCoeff ^ (p.natDegree - 1) * p.leadingCoeff ^ (p.natDegree - 1)) *
          ((∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j)) *
            (∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j))) := by
        rw [hexp, pow_add, hprod]
    _ = δ * δ := by dsimp [δ]; ring

/-- Any polynomial that splits over a strictly ordered ring (in particular `ℝ`) has
nonnegative discriminant. -/
theorem discr_nonneg_of_splits {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : R[X]} (hp : p.Splits) : 0 ≤ p.discr :=
  hp.isSquare_discr.nonneg

/-- Over a strictly ordered field satisfying `TauCeti.PolynomialRolle`, every iterated formal
derivative of a split polynomial has nonnegative discriminant. -/
theorem discr_iterate_derivative_nonneg_of_polynomialRolle {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (hR : TauCeti.PolynomialRolle R) {p : R[X]} (hp : p.Splits) (k : ℕ) :
    0 ≤ (Polynomial.derivative^[k] p).discr :=
  discr_nonneg_of_splits (Splits.iterate_derivative_of_polynomialRolle hR hp k)

/-- Over an ordered real closed field, every iterated formal derivative of a split polynomial has
nonnegative discriminant. -/
theorem discr_iterate_derivative_nonneg {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {p : R[X]} (hp : p.Splits) (k : ℕ) :
    0 ≤ (Polynomial.derivative^[k] p).discr :=
  discr_nonneg_of_splits (Splits.iterate_derivative hp k)

end RolleSplitting

/-! ### Positive and separating sharpness witnesses -/

section Witnesses

/-- Positive witness over `ℝ`: the cubic `(X - C 1) * (X - C 2) * (X - C 4)` splits, its
derivative splits, and its derivative has nonnegative discriminant (explicitly equal to `28`). -/
theorem real_cubic_splits_derivative_splits_discr_nonneg :
    let p : ℝ[X] := (X - C 1) * (X - C 2) * (X - C 4)
    p.Splits ∧ p.derivative.Splits ∧ 0 ≤ p.derivative.discr ∧ p.derivative.discr = 28 := by
  let p : ℝ[X] := (X - C 1) * (X - C 2) * (X - C 4)
  have hp : p.Splits := ((Splits.X_sub_C 1).mul (Splits.X_sub_C 2)).mul (Splits.X_sub_C 4)
  have hder : p.derivative.Splits := Splits.derivative hp
  have hnonneg : 0 ≤ p.derivative.discr := discr_nonneg_of_splits hder
  have hpoly : p.derivative = C 3 * X ^ 2 + C (-14) * X + C 14 := by
    have hexpand : p = X ^ 3 - C 7 * X ^ 2 + C 14 * X - C 8 := by
      dsimp [p]
      simp only [map_one, map_ofNat]
      ring
    rw [hexpand]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub]
    simp only [map_neg, map_ofNat]
    ring
  have hdisc : p.derivative.discr = 28 := by
    rw [hpoly, discr_quadratic (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  exact ⟨hp, hder, hnonneg, hdisc⟩

/-- Sharpness witness showing `Splits` is necessary in `Polynomial.discr_nonneg_of_splits`:
`X ^ 2 + 1 : ℝ[X]` does not split over `ℝ`. -/
theorem not_splits_X_sq_add_one_real : ¬ (X ^ 2 + 1 : ℝ[X]).Splits := by
  intro hsplits
  have hdeg : (X ^ 2 + 1 : ℝ[X]).degree ≠ 0 := by
    have hn : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
    exact degree_ne_of_natDegree_ne (by rw [hn]; decide)
  obtain ⟨x, hx⟩ := hsplits.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg x]

/-- Sharpness witness showing `X ^ 2 + 1 : ℝ[X]` has strictly negative discriminant (`-4 < 0`). -/
theorem discr_X_sq_add_one_real_lt_zero : (X ^ 2 + 1 : ℝ[X]).discr < 0 := by
  have hpoly : (X ^ 2 + 1 : ℝ[X]) = C 1 * X ^ 2 + C 0 * X + C 1 := by simp
  rw [hpoly, discr_quadratic (by norm_num : (1 : ℝ) ≠ 0)]
  norm_num

/-- Sharpness witness showing `TauCeti.PolynomialRolle` / `IsRealClosed` is essential in
`Polynomial.Splits.derivative`: `X * (X - 1) * (X + 1) : ℚ[X]` splits over `ℚ`, while its
derivative `3 * X ^ 2 - 1` does not split over `ℚ`. -/
theorem rat_cubic_splits_not_derivative_splits :
    let p : ℚ[X] := X * (X - 1) * (X + 1)
    p.Splits ∧ ¬ p.derivative.Splits := by
  let p : ℚ[X] := X * (X - 1) * (X + 1)
  have h1 : (X - 1 : ℚ[X]).Splits := by simpa using Splits.X_sub_C (1 : ℚ)
  have h2 : (X + 1 : ℚ[X]).Splits := by simpa using Splits.X_add_C (1 : ℚ)
  have hp : p.Splits := (Splits.X.mul h1).mul h2
  refine ⟨hp, ?_⟩
  intro hder
  have hpoly : p.derivative = C 3 * X ^ 2 - 1 := by
    have hexpand : p = X ^ 3 - X := by
      dsimp [p]
      ring
    rw [hexpand]
    simp only [derivative_sub, derivative_X_pow, derivative_X, Nat.cast_ofNat, Nat.reduceSub,
      map_ofNat]
  have hdeg : p.derivative.degree ≠ 0 := by
    rw [hpoly]
    have hn : (C 3 * X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    exact degree_ne_of_natDegree_ne (by rw [hn]; decide)
  obtain ⟨x, hx⟩ := hder.exists_eval_eq_zero hdeg
  rw [hpoly] at hx
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hx
  have h3sq : IsSquare (3 : ℚ) := ⟨3 * x, by linear_combination -3 * hx⟩
  rw [show (3 : ℚ) = ((3 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff] at h3sq
  rcases h3sq with ⟨r, hr⟩
  have hr_abs : r ≤ -2 ∨ (-1 ≤ r ∧ r ≤ 1) ∨ 2 ≤ r := by omega
  rcases hr_abs with h | ⟨h1, h2⟩ | h
  · nlinarith
  · nlinarith
  · nlinarith

end Witnesses

end Polynomial
