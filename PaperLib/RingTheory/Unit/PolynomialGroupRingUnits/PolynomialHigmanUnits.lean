module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Units of Polynomial, Laurent Polynomial, Power Series, and Group Rings, and Fuchs's Bounds

This module develops classical unit-group characterizations across polynomial rings, Laurent
polynomial rings, formal power series rings, and group rings of unique-product groups, together
with Fuchs's structural constraints on rings whose unit group is finite, all proved under
standard Lean axioms:

1. **Snapper's polynomial unit characterization**: For any commutative ring `R`, a polynomial
   `f : R[X]` is a unit if and only if `f.coeff 0` is a unit and `f.coeff i` is nilpotent for
   every `i ≥ 1`
   (`PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnit_iff_constantUnit_nilpotentTail`).
   Over a reduced commutative ring, the unit group of `R[X]` reduces canonically to `Rˣ`
   (`PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnit_iff_const_of_isReduced`,
   `PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnitsMulEquivOfIsReduced`).
2. **Laurent-polynomial units on connected reduced rings**: Introducing the connected-ring
   predicate `PaperLib.RingTheory.GaussSymbolicHigman.IsConnectedRing` (nontrivial commutative
   rings whose only idempotents are `0` and `1`, holding for every integral domain by
   `PaperLib.RingTheory.GaussSymbolicHigman.isConnectedRing_of_isDomain`), every unit of
   `LaurentPolynomial R` is a monomial `C u * T k`
   (`PaperLib.RingTheory.GaussSymbolicHigman.laurentPolynomialUnit_iff_unit_mul_T`), yielding the
   canonical group isomorphism
   `PaperLib.RingTheory.GaussSymbolicHigman.laurentPolynomialUnitsMulEquiv` from
   `(LaurentPolynomial R)ˣ` to `Rˣ × Multiplicative ℤ`.
3. **Formal power-series units and the unipotent subgroup**: Every formal power series is a unit
   if and only if its constant term is a unit
   (`PaperLib.RingTheory.GaussSymbolicHigman.powerSeriesUnit_iff_constantCoeff`), and the
   subgroup `PaperLib.RingTheory.GaussSymbolicHigman.unipotentPowerSeriesSubgroup R` of units of
   the form `1 + X * g` splits the unit group canonically via
   `PaperLib.RingTheory.GaussSymbolicHigman.powerSeriesUnitsMulEquiv`.
4. **Strojnowski–Higman trivial-units theorem**: Over any integral domain `D` (not necessarily
   commutative) and any `UniqueProds` group `G`, the group ring `MonoidAlgebra D G` has no zero
   divisors and only trivial units
   (`PaperLib.RingTheory.GaussSymbolicHigman.uniqueProductGroup_groupRing_trivialUnits`), yielding
   `PaperLib.RingTheory.GaussSymbolicHigman.rightOrderable_groupRing_trivialUnits` for
   right-orderable groups and the group isomorphism
   `PaperLib.RingTheory.GaussSymbolicHigman.groupRingUnitsMulEquiv`.
5. **Fuchs's structural bounds for rings with finite unit group**: When `Rˣ` is finite, oddness
   of `Nat.card Rˣ` forces `(2 : R) = 0`
   (`PaperLib.RingTheory.GaussSymbolicHigman.two_eq_zero_of_odd_card_units`, and
   `ringChar R = 2` when nontrivial), positive characteristic gives
   `Nat.totient (ringChar R) ∣ Nat.card Rˣ`, the nilradical is finite of cardinality at most
   `Nat.card Rˣ` and annihilated by its cardinality, and when `2` is a unit the idempotents form
   a finite set of cardinality at most `Nat.card Rˣ`
   (`PaperLib.RingTheory.GaussSymbolicHigman.fuchs_finiteUnitGroup_char_torsionBound`).
6. **Non-vacuity and sharpness witnesses**: Concrete witnesses over `ZMod 4`, `ℚ × ℚ`, `ℤ`,
   `MonoidAlgebra ℤ (Multiplicative ℤ)`, and `(ZMod 2)[X]`.

## Main definitions

* `PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnitsMulEquivOfIsReduced`:
  canonical group isomorphism `R[X]ˣ ≃* Rˣ` for any reduced commutative ring `R`.
* `PaperLib.RingTheory.GaussSymbolicHigman.IsConnectedRing`:
  predicate for nontrivial commutative rings whose only idempotents are `0` and `1`.
* `PaperLib.RingTheory.GaussSymbolicHigman.laurentPolynomialUnitsMulEquiv`:
  canonical group isomorphism `(LaurentPolynomial R)ˣ ≃* Rˣ × Multiplicative ℤ` for connected
  reduced commutative rings.
* `PaperLib.RingTheory.GaussSymbolicHigman.unipotentPowerSeriesSubgroup`:
  subgroup of `(PowerSeries R)ˣ` consisting of units with constant coefficient `1`.
* `PaperLib.RingTheory.GaussSymbolicHigman.powerSeriesUnitsMulEquiv`:
  canonical splitting `(PowerSeries R)ˣ ≃* Rˣ × unipotentPowerSeriesSubgroup R`.
* `PaperLib.RingTheory.GaussSymbolicHigman.groupRingUnitsMulEquiv`:
  canonical group isomorphism `(MonoidAlgebra D G)ˣ ≃* Dˣ × G` for an integral domain `D` and a
  `UniqueProds` group `G`.

## Main results

* `PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnit_iff_constantUnit_nilpotentTail`,
  `PaperLib.RingTheory.GaussSymbolicHigman.polynomialUnit_iff_const_of_isReduced`:
  Snapper's polynomial unit characterization and its specialization to reduced rings.
* `PaperLib.RingTheory.GaussSymbolicHigman.isConnectedRing_of_isDomain`:
  every commutative integral domain is connected.
* `PaperLib.RingTheory.GaussSymbolicHigman.laurentPolynomialUnit_iff_unit_mul_T`:
  monomial characterization of units in `LaurentPolynomial R` over connected reduced rings.
* `PaperLib.RingTheory.GaussSymbolicHigman.powerSeriesUnit_iff_constantCoeff`,
  `PaperLib.RingTheory.GaussSymbolicHigman.exists_eq_one_add_X_mul_of_mem_unipotent`:
  unit criterion for formal power series and `1 + X * g` representation of unipotent units.
* `PaperLib.RingTheory.GaussSymbolicHigman.uniqueProductGroup_groupRing_trivialUnits`,
  `PaperLib.RingTheory.GaussSymbolicHigman.rightOrderable_groupRing_trivialUnits`,
  `PaperLib.RingTheory.GaussSymbolicHigman.leftOrderable_groupRing_trivialUnits`:
  Strojnowski–Higman trivial-units theorems for unique-product and orderable group rings.
* `PaperLib.RingTheory.GaussSymbolicHigman.two_eq_zero_of_odd_card_units`,
  `PaperLib.RingTheory.GaussSymbolicHigman.ringChar_eq_two_of_odd_card_units`,
  `PaperLib.RingTheory.GaussSymbolicHigman.totient_ringChar_dvd_card_units`,
  `PaperLib.RingTheory.GaussSymbolicHigman.finite_nilradical_and_card_le_card_units`,
  `PaperLib.RingTheory.GaussSymbolicHigman.finite_idempotents_and_card_le_card_units`,
  `PaperLib.RingTheory.GaussSymbolicHigman.fuchs_finiteUnitGroup_char_torsionBound`:
  Fuchs's bounds on characteristic, totient divisibility, nilradical, and idempotents.

## References

* G. Higman, *The Units of Group-Rings*, Proc. London Math. Soc. (1940),
  `doi:10.1112/plms/s2-46.1.231`.
* E. Snapper, *Completely Primary Rings. I*, Ann. of Math. (1950), `doi:10.2307/1969441`.
* L. Fuchs, *Abelian Groups*, Pergamon Press, Oxford, 1960.
* R. W. Gilmer, *Finite Rings Having a Cyclic Multiplicative Group of Units*, Amer. J. Math. (1963),
  `doi:10.2307/2373134`.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969
  (`MR242802`, `Zbl 0175.03601`).
* D. S. Passman, *The Algebraic Structure of Group Rings*, John Wiley & Sons, New York, 1977.
-/

universe u v

namespace PaperLib.RingTheory.GaussSymbolicHigman

open scoped Polynomial PowerSeries

public section

/-! ### 1. Snapper's polynomial unit characterization -/

section Snapper

/-- **Snapper's polynomial unit characterization**: a polynomial `f : R[X]` over a commutative
ring `R` is a unit if and only if its constant coefficient `f.coeff 0` is a unit in `R` and
every higher coefficient `f.coeff i` (`1 ≤ i`) is nilpotent. -/
theorem polynomialUnit_iff_constantUnit_nilpotentTail {R : Type u} [CommRing R] (f : R[X]) :
    IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → IsNilpotent (f.coeff i) := by
  rw [Polynomial.isUnit_iff_coeff_isUnit_isNilpotent]
  constructor
  · rintro ⟨h0, hnil⟩
    exact ⟨h0, fun i hi ↦ hnil i (Nat.one_le_iff_ne_zero.mp hi)⟩
  · rintro ⟨h0, hnil⟩
    exact ⟨h0, fun i hi ↦ hnil i (Nat.one_le_iff_ne_zero.mpr hi)⟩

/-- Over a reduced commutative ring `R`, a polynomial `f : R[X]` is a unit if and only if it is
a constant polynomial `Polynomial.C (u : R)` for some unit `u : Rˣ`. -/
theorem polynomialUnit_iff_const_of_isReduced {R : Type u} [CommRing R] [IsReduced R] (f : R[X]) :
    IsUnit f ↔ ∃ u : Rˣ, f = Polynomial.C (u : R) := by
  constructor
  · intro hf
    obtain ⟨h0, hnil⟩ := (polynomialUnit_iff_constantUnit_nilpotentTail f).mp hf
    refine ⟨h0.unit, AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)⟩
    change f.coeff n = (Polynomial.C (h0.unit : R)).coeff n
    cases n with
    | zero => simp
    | succ k =>
      have hzero : f.coeff (k + 1) = 0 :=
        IsNilpotent.eq_zero (hnil (k + 1) (Nat.succ_pos k))
      simp [hzero]
  · rintro ⟨u, rfl⟩
    exact u.isUnit.map Polynomial.C

/-- Canonical group isomorphism `R[X]ˣ ≃* Rˣ` for any reduced commutative ring `R`. -/
noncomputable def polynomialUnitsMulEquivOfIsReduced (R : Type u) [CommRing R] [IsReduced R] :
    R[X]ˣ ≃* Rˣ where
  toFun := Units.map (Polynomial.constantCoeff : R[X] →+* R).toMonoidHom
  invFun := Units.map (Polynomial.C : R →+* R[X]).toMonoidHom
  left_inv u := Units.ext <| by
    obtain ⟨r, hr⟩ := (polynomialUnit_iff_const_of_isReduced (u : R[X])).mp u.isUnit
    change Polynomial.C (Polynomial.constantCoeff (u : R[X])) = (u : R[X])
    rw [hr, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
  right_inv u := Units.ext <| by
    change Polynomial.constantCoeff (Polynomial.C (u : R)) = (u : R)
    rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]
  map_mul' a b := map_mul (Units.map (Polynomial.constantCoeff : R[X] →+* R).toMonoidHom) a b

/-- Defining evaluation formula for `polynomialUnitsMulEquivOfIsReduced`. -/
theorem polynomialUnitsMulEquivOfIsReduced_def (R : Type u) [CommRing R] [IsReduced R]
    (u : R[X]ˣ) :
    polynomialUnitsMulEquivOfIsReduced R u =
      Units.map (Polynomial.constantCoeff : R[X] →+* R).toMonoidHom u := by
  dsimp [polynomialUnitsMulEquivOfIsReduced]

/-- Applying `polynomialUnitsMulEquivOfIsReduced` extracts the constant coefficient of a unit. -/
@[simp]
theorem coe_polynomialUnitsMulEquivOfIsReduced_apply {R : Type u} [CommRing R] [IsReduced R]
    (u : R[X]ˣ) :
    ((polynomialUnitsMulEquivOfIsReduced R u : Rˣ) : R) = (u : R[X]).coeff 0 := by
  dsimp [polynomialUnitsMulEquivOfIsReduced]
  rfl

/-- Applying the inverse of `polynomialUnitsMulEquivOfIsReduced` embeds a scalar unit as a
constant polynomial unit. -/
@[simp]
theorem coe_polynomialUnitsMulEquivOfIsReduced_symm_apply {R : Type u} [CommRing R] [IsReduced R]
    (u : Rˣ) :
    (((polynomialUnitsMulEquivOfIsReduced R).symm u : R[X]ˣ) : R[X]) = Polynomial.C (u : R) := by
  dsimp [polynomialUnitsMulEquivOfIsReduced]

end Snapper

/-! ### 2. Laurent-polynomial units on connected reduced rings -/

section Laurent

/-- A commutative ring `R` is *connected* (`IsConnectedRing R`) if it is nontrivial and its
only idempotent elements are `0` and `1` (equivalently, `Spec R` is connected and nonempty). -/
def IsConnectedRing (R : Type u) [CommRing R] : Prop :=
  Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1

/-- Defining equality for `IsConnectedRing`. -/
theorem isConnectedRing_def (R : Type u) [CommRing R] :
    IsConnectedRing R = (Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) := by
  dsimp [IsConnectedRing]

/-- Characterization of `IsConnectedRing` in terms of `Nontrivial` and trivial idempotents. -/
theorem isConnectedRing_iff (R : Type u) [CommRing R] :
    IsConnectedRing R ↔ Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  dsimp [IsConnectedRing]
  exact Iff.rfl

/-- A connected ring is nontrivial. -/
theorem IsConnectedRing.nontrivial {R : Type u} [CommRing R] (h : IsConnectedRing R) :
    Nontrivial R :=
  h.1

/-- Every idempotent in a connected ring is either `0` or `1`. -/
theorem IsConnectedRing.eq_zero_or_one {R : Type u} [CommRing R] (h : IsConnectedRing R)
    {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 :=
  h.2 e he

/-- Every commutative integral domain is a connected ring. -/
theorem isConnectedRing_of_isDomain {R : Type u} [CommRing R] [IsDomain R] :
    IsConnectedRing R := by
  refine ⟨inferInstance, fun e he ↦ ?_⟩
  have hmul : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma coeff_mul_coeff_eq_zero_of_mul_eq_X_pow {R : Type u} [CommRing R] [IsReduced R]
    {p q : R[X]} {N : ℕ} (hpq : p * q = Polynomial.X ^ N) {i j : ℕ} (hij : i ≠ j) :
    p.coeff i * p.coeff j = 0 := by
  rw [← isNilpotent_iff_eq_zero (R := R), ← mem_nilradical (R := R),
    nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP
  let π : R →+* R ⧸ P := Ideal.Quotient.mk P
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let p' : (R ⧸ P)[X] := p.map π
  let q' : (R ⧸ P)[X] := q.map π
  have hprod : p' * q' = (Polynomial.X : (R ⧸ P)[X]) ^ N := by
    have h := congrArg (Polynomial.mapRingHom π) hpq
    simpa [p', q'] using h
  have hX_ne : (Polynomial.X : (R ⧸ P)[X]) ^ N ≠ 0 := pow_ne_zero N Polynomial.X_ne_zero
  have hp'_ne : p' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hX_ne hprod.symm
  have hq'_ne : q' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hX_ne hprod.symm
  have hdeg : p'.natDegree + q'.natDegree = N := by
    rw [← Polynomial.natDegree_mul hp'_ne hq'_ne, hprod, Polynomial.natDegree_X_pow]
  have htrail : p'.natTrailingDegree + q'.natTrailingDegree = N := by
    rw [← Polynomial.natTrailingDegree_mul hp'_ne hq'_ne, hprod, Polynomial.natTrailingDegree_X_pow]
  have hp_le : p'.natTrailingDegree ≤ p'.natDegree := Polynomial.natTrailingDegree_le_natDegree p'
  have hq_le : q'.natTrailingDegree ≤ q'.natDegree := Polynomial.natTrailingDegree_le_natDegree q'
  have hp_eq : p'.natTrailingDegree = p'.natDegree := by omega
  have hzero_coeff : p'.coeff i = 0 ∨ p'.coeff j = 0 := by
    by_cases hi : i = p'.natDegree
    · right
      have hj : j ≠ p'.natDegree := fun h ↦ hij (hi.trans h.symm)
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hp_eq ▸ hlt)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    · left
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hp_eq ▸ hlt)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
  change π (p.coeff i) * π (p.coeff j) = 0
  have h1 : π (p.coeff i) = p'.coeff i := (Polynomial.coeff_map π i).symm
  have h2 : π (p.coeff j) = p'.coeff j := (Polynomial.coeff_map π j).symm
  rw [h1, h2]
  rcases hzero_coeff with h | h
  · rw [h, zero_mul]
  · rw [h, mul_zero]

/-- Over a connected reduced commutative ring `R`, an element `f : LaurentPolynomial R` is a
unit if and only if `f = LaurentPolynomial.C (u : R) * LaurentPolynomial.T k` for some unit
`u : Rˣ` and integer exponent `k : ℤ`. -/
theorem laurentPolynomialUnit_iff_unit_mul_T {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (f : LaurentPolynomial R) :
    IsUnit f ↔ ∃ (u : Rˣ) (k : ℤ), f = LaurentPolynomial.C (u : R) * LaurentPolynomial.T k := by
  constructor
  · intro hf
    have : Nontrivial R := hconn.1
    obtain ⟨g, hfg⟩ := hf.exists_right_inv
    obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow f
    obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow g
    let N : ℕ := m + n
    have hpq_laur : Polynomial.toLaurent (p * q) =
        Polynomial.toLaurent (Polynomial.X ^ N : R[X]) := by
      rw [map_mul, hp, hq, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
      calc
        f * LaurentPolynomial.T m * (g * LaurentPolynomial.T n)
            = (f * g) * (LaurentPolynomial.T m * LaurentPolynomial.T n) := by ring
        _ = 1 * LaurentPolynomial.T (m + n : ℤ) := by
            rw [hfg, ← LaurentPolynomial.T_add]
        _ = LaurentPolynomial.T ((N : ℕ) : ℤ) := by
            rw [one_mul]; rfl
    have hpq : p * q = Polynomial.X ^ N := Polynomial.toLaurent_injective hpq_laur
    have hpp : ∀ {i j : ℕ}, i ≠ j → p.coeff i * p.coeff j = 0 :=
      fun hij ↦ coeff_mul_coeff_eq_zero_of_mul_eq_X_pow hpq hij
    let e : ℕ → R := fun i ↦ p.coeff i * q.coeff (N - i)
    have hsum : ∑ i ∈ Finset.range (N + 1), e i = 1 := by
      have hN : (p * q).coeff N = (Polynomial.X ^ N : R[X]).coeff N := by rw [hpq]
      rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b)] at hN
      simpa [e] using hN
    have he_mul : ∀ i j : ℕ, i ≠ j → e i * e j = 0 := by
      intro i j hij
      dsimp only [e]
      calc
        p.coeff i * q.coeff (N - i) * (p.coeff j * q.coeff (N - j))
            = (p.coeff i * p.coeff j) * (q.coeff (N - i) * q.coeff (N - j)) := by ring
        _ = 0 := by rw [hpp hij, zero_mul]
    have he_idem : ∀ i ∈ Finset.range (N + 1), IsIdempotentElem (e i) := by
      intro i hi
      rw [isIdempotentElem_iff]
      have hsum_i : ∑ j ∈ Finset.range (N + 1), e i * e j = e i * e i := by
        refine Finset.sum_eq_single i (fun j _ hji ↦ he_mul i j hji.symm) ?_
        intro hnot
        exact False.elim (hnot hi)
      rw [← Finset.mul_sum, hsum, mul_one] at hsum_i
      exact hsum_i.symm
    have hex : ∃ i₀ ∈ Finset.range (N + 1), e i₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i ∈ Finset.range (N + 1), e i = 0 := Finset.sum_eq_zero hnone
      rw [hsum] at hzero
      exact one_ne_zero hzero
    obtain ⟨i₀, hi₀, hi₀_ne⟩ := hex
    have hi₀_one : e i₀ = 1 := (hconn.2 (e i₀) (he_idem i₀ hi₀)).resolve_left hi₀_ne
    have hp_unit : IsUnit (p.coeff i₀) :=
      ⟨⟨p.coeff i₀, q.coeff (N - i₀), hi₀_one,
        mul_comm (q.coeff (N - i₀)) (p.coeff i₀) ▸ hi₀_one⟩, rfl⟩
    let u : Rˣ := hp_unit.unit
    have hp_eq : p = Polynomial.C (u : R) * Polynomial.X ^ i₀ := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      change p.coeff j = (Polynomial.C (u : R) * Polynomial.X ^ i₀).coeff j
      by_cases hj : j = i₀
      · subst hj
        simp [u]
      · have hi₀_comm : q.coeff (N - i₀) * p.coeff i₀ = 1 := by
          rw [mul_comm]
          exact hi₀_one
        have h0 : p.coeff j = 0 := by
          calc
            p.coeff j = 1 * p.coeff j := (one_mul _).symm
            _ = (q.coeff (N - i₀) * p.coeff i₀) * p.coeff j := by rw [hi₀_comm]
            _ = q.coeff (N - i₀) * (p.coeff i₀ * p.coeff j) := mul_assoc _ _ _
            _ = 0 := by rw [hpp (Ne.symm hj), mul_zero]
        simp [h0, hj]
    refine ⟨u, (i₀ : ℤ) - m, ?_⟩
    have hT : f * LaurentPolynomial.T (m : ℤ) =
        LaurentPolynomial.C (u : R) * LaurentPolynomial.T (i₀ : ℤ) := by
      rw [← hp, hp_eq, Polynomial.toLaurent_C_mul_X_pow]
    calc
      f = f * (LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (-(m : ℤ))) := by
          rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = (f * LaurentPolynomial.T (m : ℤ)) * LaurentPolynomial.T (-(m : ℤ)) :=
        (mul_assoc _ _ _).symm
      _ = LaurentPolynomial.C (u : R) *
            (LaurentPolynomial.T (i₀ : ℤ) * LaurentPolynomial.T (-(m : ℤ))) := by
          rw [hT, mul_assoc]
      _ = LaurentPolynomial.C (u : R) * LaurentPolynomial.T ((i₀ : ℤ) - m) := by
          rw [← LaurentPolynomial.T_sub]
  · rintro ⟨u, k, rfl⟩
    exact (u.isUnit.map LaurentPolynomial.C).mul (LaurentPolynomial.isUnit_T k)

private lemma laurent_C_mul_T_inj {R : Type u} [CommRing R] [Nontrivial R]
    {u₁ u₂ : Rˣ} {k₁ k₂ : ℤ}
    (h : LaurentPolynomial.C (u₁ : R) * LaurentPolynomial.T k₁ =
      LaurentPolynomial.C (u₂ : R) * LaurentPolynomial.T k₂) :
    u₁ = u₂ ∧ k₁ = k₂ := by
  have hc : (LaurentPolynomial.C (u₁ : R) * LaurentPolynomial.T k₁).coeff k₁ =
      (LaurentPolynomial.C (u₂ : R) * LaurentPolynomial.T k₂).coeff k₁ :=
    congrArg (fun p : LaurentPolynomial R ↦ p.coeff k₁) h
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hc
  split_ifs at hc with hk
  · exact ⟨Units.ext hc, hk.symm⟩
  · exact False.elim (u₁.ne_zero hc)

/-- Canonical group isomorphism `(LaurentPolynomial R)ˣ ≃* Rˣ × Multiplicative ℤ` for any
connected reduced commutative ring `R`. -/
noncomputable def laurentPolynomialUnitsMulEquiv (R : Type u) [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) :
    (LaurentPolynomial R)ˣ ≃* Rˣ × Multiplicative ℤ :=
  let invHom : Rˣ × Multiplicative ℤ →* (LaurentPolynomial R)ˣ :=
    { toFun := fun p ↦ Units.map (LaurentPolynomial.C : R →+* LaurentPolynomial R).toMonoidHom p.1 *
        (LaurentPolynomial.isUnit_T (Multiplicative.toAdd p.2)).unit
      map_one' := Units.ext <| by simp
      map_mul' := fun p q ↦ Units.ext <| by
        simp only [Units.val_mul, Units.coe_map, IsUnit.unit_spec]
        change LaurentPolynomial.C ((p * q).1 : R) *
            LaurentPolynomial.T (Multiplicative.toAdd (p * q).2) =
          (LaurentPolynomial.C (p.1 : R) * LaurentPolynomial.T (Multiplicative.toAdd p.2)) *
            (LaurentPolynomial.C (q.1 : R) * LaurentPolynomial.T (Multiplicative.toAdd q.2))
        rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, toAdd_mul, LaurentPolynomial.T_add]
        ring }
  (MulEquiv.ofBijective invHom <| by
    have : Nontrivial R := hconn.1
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hval : (invHom p : LaurentPolynomial R) = (invHom q : LaurentPolynomial R) :=
        congrArg Units.val hpq
      simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.coe_map,
        IsUnit.unit_spec] at hval
      change LaurentPolynomial.C (p.1 : R) * LaurentPolynomial.T (Multiplicative.toAdd p.2) =
        LaurentPolynomial.C (q.1 : R) * LaurentPolynomial.T (Multiplicative.toAdd q.2) at hval
      obtain ⟨hu, hk⟩ := laurent_C_mul_T_inj hval
      exact Prod.ext hu (Multiplicative.toAdd.injective hk)
    · intro w
      obtain ⟨u, k, hw⟩ := (laurentPolynomialUnit_iff_unit_mul_T hconn (w : LaurentPolynomial R)).mp
        w.isUnit
      refine ⟨(u, Multiplicative.ofAdd k), Units.ext ?_⟩
      simp [invHom, hw]).symm

/-- Defining characterization of the inverse of `laurentPolynomialUnitsMulEquiv`. -/
theorem laurentPolynomialUnitsMulEquiv_symm_def {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (p : Rˣ × Multiplicative ℤ) :
    ((laurentPolynomialUnitsMulEquiv R hconn).symm p : (LaurentPolynomial R)ˣ) =
      Units.map (LaurentPolynomial.C : R →+* LaurentPolynomial R).toMonoidHom p.1 *
        (LaurentPolynomial.isUnit_T (Multiplicative.toAdd p.2)).unit := by
  dsimp [laurentPolynomialUnitsMulEquiv]
  rfl

/-- Coercion of `(laurentPolynomialUnitsMulEquiv R hconn).symm (u, k)` to `LaurentPolynomial R`
is `C u * T (toAdd k)`. -/
@[simp]
theorem coe_laurentPolynomialUnitsMulEquiv_symm_apply {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (p : Rˣ × Multiplicative ℤ) :
    (((laurentPolynomialUnitsMulEquiv R hconn).symm p : (LaurentPolynomial R)ˣ) :
      LaurentPolynomial R) =
      LaurentPolynomial.C (p.1 : R) * LaurentPolynomial.T (Multiplicative.toAdd p.2) := by
  dsimp [laurentPolynomialUnitsMulEquiv]
  rfl

/-- Explicit evaluation of `laurentPolynomialUnitsMulEquiv` on a monomial unit `C u * T k`. -/
theorem laurentPolynomialUnitsMulEquiv_apply_of_eq {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) {w : (LaurentPolynomial R)ˣ} {u : Rˣ} {k : ℤ}
    (hw : (w : LaurentPolynomial R) = LaurentPolynomial.C (u : R) * LaurentPolynomial.T k) :
    laurentPolynomialUnitsMulEquiv R hconn w = (u, Multiplicative.ofAdd k) := by
  refine (laurentPolynomialUnitsMulEquiv R hconn).symm.injective ?_
  rw [MulEquiv.symm_apply_apply]
  exact Units.ext (by simp [hw])

/-- Applying `laurentPolynomialUnitsMulEquiv` to `Units.map LaurentPolynomial.C u` yields
`(u, 1)`. -/
@[simp]
theorem laurentPolynomialUnitsMulEquiv_apply_C {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (u : Rˣ) :
    laurentPolynomialUnitsMulEquiv R hconn
      (Units.map (LaurentPolynomial.C : R →+* LaurentPolynomial R) u) = (u, 1) :=
  laurentPolynomialUnitsMulEquiv_apply_of_eq hconn (by simp)

/-- Applying `laurentPolynomialUnitsMulEquiv` to `(LaurentPolynomial.isUnit_T k).unit` yields
`(1, Multiplicative.ofAdd k)`. -/
@[simp]
theorem laurentPolynomialUnitsMulEquiv_apply_T {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (k : ℤ) :
    laurentPolynomialUnitsMulEquiv R hconn (LaurentPolynomial.isUnit_T k).unit =
      (1, Multiplicative.ofAdd k) :=
  laurentPolynomialUnitsMulEquiv_apply_of_eq hconn (by simp)

/-- Monomial unit representation of an arbitrary unit `w : (LaurentPolynomial R)ˣ` via
`laurentPolynomialUnitsMulEquiv`. -/
theorem coe_laurentPolynomialUnitsMulEquiv_eq {R : Type u} [CommRing R] [IsReduced R]
    (hconn : IsConnectedRing R) (w : (LaurentPolynomial R)ˣ) :
    (w : LaurentPolynomial R) =
      LaurentPolynomial.C ((laurentPolynomialUnitsMulEquiv R hconn w).1 : R) *
        LaurentPolynomial.T (Multiplicative.toAdd (laurentPolynomialUnitsMulEquiv R hconn w).2)
          := by
  conv_lhs => rw [← (laurentPolynomialUnitsMulEquiv R hconn).symm_apply_apply w]
  exact coe_laurentPolynomialUnitsMulEquiv_symm_apply hconn _

end Laurent

/-! ### 3. Formal power-series units and unipotent `1 + X R⟦X⟧` group structure -/

section PowerSeriesUnits

/-- A formal power series `f : R⟦X⟧` over a commutative ring `R` is a unit if and only if its
constant coefficient `PowerSeries.constantCoeff f` is a unit in `R`. -/
theorem powerSeriesUnit_iff_constantCoeff {R : Type u} [CommRing R] (f : R⟦X⟧) :
    IsUnit f ↔ IsUnit (PowerSeries.constantCoeff f) :=
  PowerSeries.isUnit_iff_constantCoeff

/-- The subgroup of unipotent formal power series units in `(PowerSeries R)ˣ`, consisting of
all units with constant coefficient `1`. -/
def unipotentPowerSeriesSubgroup (R : Type u) [CommRing R] : Subgroup (PowerSeries R)ˣ where
  carrier := {u | PowerSeries.constantCoeff ((u : (PowerSeries R)ˣ) : PowerSeries R) = 1}
  mul_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff ((a * b : (PowerSeries R)ˣ) : PowerSeries R) = 1
    rw [Units.val_mul, map_mul, ha, hb, mul_one]
  one_mem' := by
    change PowerSeries.constantCoeff ((1 : (PowerSeries R)ˣ) : PowerSeries R) = 1
    rw [Units.val_one, map_one]
  inv_mem' {a} ha := by
    change PowerSeries.constantCoeff ((a⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1
    have hmul : PowerSeries.constantCoeff ((a⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
        PowerSeries.constantCoeff (a : PowerSeries R) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [ha, mul_one] at hmul
    exact hmul

/-- Defining set equality for `unipotentPowerSeriesSubgroup`. -/
theorem unipotentPowerSeriesSubgroup_def (R : Type u) [CommRing R] :
    (unipotentPowerSeriesSubgroup R : Set (PowerSeries R)ˣ) =
      {u : (PowerSeries R)ˣ | PowerSeries.constantCoeff (u : PowerSeries R) = 1} := by
  dsimp [unipotentPowerSeriesSubgroup]

/-- Membership characterization for `unipotentPowerSeriesSubgroup`. -/
@[simp]
theorem mem_unipotentPowerSeriesSubgroup_iff {R : Type u} [CommRing R] (u : (PowerSeries R)ˣ) :
    u ∈ unipotentPowerSeriesSubgroup R ↔ PowerSeries.constantCoeff (u : PowerSeries R) = 1 := by
  dsimp [unipotentPowerSeriesSubgroup]
  rfl

/-- A unit `u : (PowerSeries R)ˣ` lies in `unipotentPowerSeriesSubgroup R` if and only if
`(u : PowerSeries R) = 1 + PowerSeries.X * g` for some formal power series `g : PowerSeries R`. -/
theorem exists_eq_one_add_X_mul_of_mem_unipotent {R : Type u} [CommRing R] (u : (PowerSeries R)ˣ) :
    u ∈ unipotentPowerSeriesSubgroup R ↔
      ∃ g : PowerSeries R, (u : PowerSeries R) = 1 + PowerSeries.X * g := by
  constructor
  · intro hu
    rw [mem_unipotentPowerSeriesSubgroup_iff] at hu
    refine ⟨PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) (u : PowerSeries R), ?_⟩
    have h := PowerSeries.sub_const_eq_X_mul_shift (u : PowerSeries R)
    rw [hu, map_one] at h
    exact eq_add_of_sub_eq' h
  · rintro ⟨g, hg⟩
    rw [mem_unipotentPowerSeriesSubgroup_iff, hg, map_add, map_one, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]

/-- Canonical splitting `(PowerSeries R)ˣ ≃* Rˣ × unipotentPowerSeriesSubgroup R` sending a
unit `u` to its constant coefficient and its unipotent normalization `C (constantCoeff u)⁻¹ * u`. -/
noncomputable def powerSeriesUnitsMulEquiv (R : Type u) [CommRing R] :
    (PowerSeries R)ˣ ≃* Rˣ × unipotentPowerSeriesSubgroup R where
  toFun u :=
    let c : Rˣ := Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom u
    let v : (PowerSeries R)ˣ :=
      (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom c)⁻¹ * u
    (c, ⟨v, by
      change PowerSeries.constantCoeff (v : PowerSeries R) = 1
      have hc : Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom v = 1 :=
        Units.ext <| by
          simp only [RingHom.toMonoidHom_eq_coe, map_mul, map_inv, Units.val_mul,
            Units.coe_map_inv, MonoidHom.coe_ofClass, PowerSeries.constantCoeff_C,
            Units.coe_map, Units.val_one, v, c]
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      exact congrArg Units.val hc⟩)
  invFun p := Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom p.1 * (p.2 : (PowerSeries R)ˣ)
  left_inv u := by
    dsimp only
    rw [mul_inv_cancel_left]
  right_inv p := by
    have hp2 : PowerSeries.constantCoeff ((p.2 : (PowerSeries R)ˣ) : PowerSeries R) = 1 := p.2.2
    have hfc : Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom
        (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom p.1 *
          (p.2 : (PowerSeries R)ˣ)) = p.1 :=
      Units.ext <| by simp [hp2]
    refine Prod.ext hfc (Subtype.ext ?_)
    dsimp only
    rw [hfc, inv_mul_cancel_left]
  map_mul' a b := by
    refine Prod.ext (map_mul _ a b) (Subtype.ext ?_)
    change (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom
        (Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom (a * b)))⁻¹ *
          (a * b) =
      ((Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom
          (Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom a))⁻¹ * a) *
        ((Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom
          (Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom b))⁻¹ * b)
    rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

/-- Unfolding formula for the two components of `powerSeriesUnitsMulEquiv`. -/
theorem powerSeriesUnitsMulEquiv_apply (R : Type u) [CommRing R] (u : (PowerSeries R)ˣ) :
    (powerSeriesUnitsMulEquiv R u).1 =
      Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom u ∧
      ((powerSeriesUnitsMulEquiv R u).2 : (PowerSeries R)ˣ) =
        (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom
          (Units.map (PowerSeries.constantCoeff : R⟦X⟧ →+* R).toMonoidHom u))⁻¹ * u :=
  ⟨rfl, rfl⟩

/-- First component of `powerSeriesUnitsMulEquiv` is the unit of the constant coefficient. -/
@[simp]
theorem coe_powerSeriesUnitsMulEquiv_fst {R : Type u} [CommRing R] (u : (PowerSeries R)ˣ) :
    (((powerSeriesUnitsMulEquiv R u).1 : Rˣ) : R) =
      PowerSeries.constantCoeff (u : PowerSeries R) := by
  dsimp [powerSeriesUnitsMulEquiv]

/-- Second component of `powerSeriesUnitsMulEquiv` in `PowerSeries R`. -/
@[simp]
theorem coe_powerSeriesUnitsMulEquiv_snd {R : Type u} [CommRing R] (u : (PowerSeries R)ˣ) :
    ((((powerSeriesUnitsMulEquiv R u).2 : unipotentPowerSeriesSubgroup R) : (PowerSeries R)ˣ) :
      PowerSeries R) =
      PowerSeries.C (((powerSeriesUnitsMulEquiv R u).1⁻¹ : Rˣ) : R) * (u : PowerSeries R) := by
  dsimp [powerSeriesUnitsMulEquiv]

/-- Coercion of `(powerSeriesUnitsMulEquiv R).symm (r, v)` to `PowerSeries R`. -/
@[simp]
theorem coe_powerSeriesUnitsMulEquiv_symm_apply {R : Type u} [CommRing R]
    (p : Rˣ × unipotentPowerSeriesSubgroup R) :
    (((powerSeriesUnitsMulEquiv R).symm p : (PowerSeries R)ˣ) : PowerSeries R) =
      PowerSeries.C (p.1 : R) * ((p.2 : (PowerSeries R)ˣ) : PowerSeries R) := by
  dsimp [powerSeriesUnitsMulEquiv]

end PowerSeriesUnits

/-! ### 4. Strojnowski–Higman theorem for group rings of unique-product groups -/

section Higman

private lemma monoidAlgebra_single_isUnit {D : Type u} {G : Type v} [Ring D] [Group G]
    (u : Dˣ) (g : G) : IsUnit (MonoidAlgebra.single g (u : D)) := by
  refine ⟨⟨MonoidAlgebra.single g (u : D), MonoidAlgebra.single g⁻¹ ((u⁻¹ : Dˣ) : D), ?_, ?_⟩, rfl⟩
  · rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, Units.mul_inv, MonoidAlgebra.one_def]
  · rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, Units.inv_mul, MonoidAlgebra.one_def]

/-- **Strojnowski–Higman trivial-units theorem**: if `D` is an integral domain (not necessarily
commutative) and `G` is a `UniqueProds` group, then `MonoidAlgebra D G` has no zero divisors and
every unit is trivial of the form `MonoidAlgebra.single g (u : D)` for `u : Dˣ` and `g : G`. -/
theorem uniqueProductGroup_groupRing_trivialUnits (D : Type u) (G : Type v)
    [Ring D] [IsDomain D] [Group G] [UniqueProds G] :
    NoZeroDivisors (MonoidAlgebra D G) ∧
      ∀ f : MonoidAlgebra D G, IsUnit f ↔
        ∃ (u : Dˣ) (g : G), f = MonoidAlgebra.single g (u : D) := by
  refine ⟨inferInstance, fun f ↦ ⟨fun hf ↦ ?_, ?_⟩⟩
  · have : TwoUniqueProds G := UniqueProds.toTwoUniqueProds_of_group
    obtain ⟨uf, rfl⟩ := hf
    let h : MonoidAlgebra D G := ((uf⁻¹ : (MonoidAlgebra D G)ˣ) : MonoidAlgebra D G)
    have hfh : (uf : MonoidAlgebra D G) * h = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hhf : h * (uf : MonoidAlgebra D G) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    let A : Finset G := (uf : MonoidAlgebra D G).coeff.support
    let B : Finset G := h.coeff.support
    have hA_ne : A.Nonempty := by
      by_contra hA0
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hA0
      have hf0 : (uf : MonoidAlgebra D G) = 0 := MonoidAlgebra.coeff_eq_zero.mp hA0
      rw [hf0, zero_mul] at hfh
      exact one_ne_zero hfh.symm
    have hB_ne : B.Nonempty := by
      by_contra hB0
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hB0
      have hh0 : h = 0 := MonoidAlgebra.coeff_eq_zero.mp hB0
      rw [hh0, mul_zero] at hfh
      exact one_ne_zero hfh.symm
    have hcard_le : A.card * B.card ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨p₁, hp₁, p₂, hp₂, hne, hu₁, hu₂⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hgt
      rw [Finset.mem_product] at hp₁ hp₂
      have hmul_ne : p₁.1 * p₁.2 ≠ p₂.1 * p₂.2 := by
        intro heq
        apply hne
        by_contra hp_ne
        have hdisj : p₂.1 ≠ p₁.1 ∨ p₂.2 ≠ p₁.2 := by
          by_contra hnot
          push Not at hnot
          exact hp_ne (Prod.ext hnot.1.symm hnot.2.symm)
        exact hu₁.mt hp₂.1 hp₂.2 hdisj heq.symm
      have hc₁ : ((uf : MonoidAlgebra D G) * h).coeff (p₁.1 * p₁.2) ≠ 0 := by
        rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu₁]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₁.1) (Finsupp.mem_support_iff.mp hp₁.2)
      have hc₂ : ((uf : MonoidAlgebra D G) * h).coeff (p₂.1 * p₂.2) ≠ 0 := by
        rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu₂]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₂.1) (Finsupp.mem_support_iff.mp hp₂.2)
      rw [hfh, MonoidAlgebra.one_def] at hc₁ hc₂
      have heq₁ : p₁.1 * p₁.2 = 1 := by
        by_contra h1
        exact hc₁ (by simp [MonoidAlgebra.coeff_single, Ne.symm h1])
      have heq₂ : p₂.1 * p₂.2 = 1 := by
        by_contra h2
        exact hc₂ (by simp [MonoidAlgebra.coeff_single, Ne.symm h2])
      exact hmul_ne (heq₁.trans heq₂.symm)
    have hA_one : A.card = 1 := by
      have hposA : 0 < A.card := Finset.Nonempty.card_pos hA_ne
      have hposB : 0 < B.card := Finset.Nonempty.card_pos hB_ne
      nlinarith
    have hB_one : B.card = 1 := by
      have hposB : 0 < B.card := Finset.Nonempty.card_pos hB_ne
      rw [hA_one, one_mul] at hcard_le
      omega
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hA_one
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hB_one
    have hf_supp : (uf : MonoidAlgebra D G).coeff.support = {g} := hg
    have hh_supp : h.coeff.support = {k} := hk
    have hf_single : (uf : MonoidAlgebra D G) =
        MonoidAlgebra.single g ((uf : MonoidAlgebra D G).coeff g) := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (uf : MonoidAlgebra D G)]
      rw [Finsupp.sum, hf_supp, Finset.sum_singleton]
    have hh_single : h = MonoidAlgebra.single k (h.coeff k) := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single h]
      rw [Finsupp.sum, hh_supp, Finset.sum_singleton]
    have h1 : (uf : MonoidAlgebra D G).coeff g * h.coeff k = 1 := by
      have hm := hfh
      rw [hf_single, hh_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] at hm
      exact ((MonoidAlgebra.single_inj.mp hm).resolve_right (by simp)).2
    have h2 : h.coeff k * (uf : MonoidAlgebra D G).coeff g = 1 := by
      have hm := hhf
      rw [hf_single, hh_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] at hm
      exact ((MonoidAlgebra.single_inj.mp hm).resolve_right (by simp)).2
    refine ⟨⟨(uf : MonoidAlgebra D G).coeff g, h.coeff k, h1, h2⟩, g, hf_single⟩
  · rintro ⟨u, g, rfl⟩
    exact monoidAlgebra_single_isUnit u g

/-- **Higman's theorem for right-orderable groups**: for any integral domain `D` and any linearly
right-ordered group `G`, `MonoidAlgebra D G` has no zero divisors and only trivial units. -/
theorem rightOrderable_groupRing_trivialUnits (D : Type u) (G : Type v)
    [Ring D] [IsDomain D] [Group G] [LinearOrder G] [MulRightStrictMono G] :
    NoZeroDivisors (MonoidAlgebra D G) ∧
      ∀ f : MonoidAlgebra D G, IsUnit f ↔ ∃ (u : Dˣ) (g : G), f = MonoidAlgebra.single g (u : D) :=
  let _ : TwoUniqueProds G := TwoUniqueProds.of_covariant_left
  uniqueProductGroup_groupRing_trivialUnits D G

/-- **Higman's theorem for left-orderable groups**: for any integral domain `D` and any linearly
left-ordered group `G`, `MonoidAlgebra D G` has no zero divisors and only trivial units. -/
theorem leftOrderable_groupRing_trivialUnits (D : Type u) (G : Type v)
    [Ring D] [IsDomain D] [Group G] [LinearOrder G] [MulLeftStrictMono G] :
    NoZeroDivisors (MonoidAlgebra D G) ∧
      ∀ f : MonoidAlgebra D G, IsUnit f ↔ ∃ (u : Dˣ) (g : G), f = MonoidAlgebra.single g (u : D) :=
  let _ : TwoUniqueProds G := TwoUniqueProds.of_covariant_right
  uniqueProductGroup_groupRing_trivialUnits D G

/-- Canonical group isomorphism `(MonoidAlgebra D G)ˣ ≃* Dˣ × G` for an integral domain `D`
and a `UniqueProds` group `G`. -/
noncomputable def groupRingUnitsMulEquiv (D : Type u) (G : Type v)
    [Ring D] [IsDomain D] [Group G] [UniqueProds G] :
    (MonoidAlgebra D G)ˣ ≃* Dˣ × G :=
  let invHom : Dˣ × G →* (MonoidAlgebra D G)ˣ :=
    { toFun := fun p ↦ (monoidAlgebra_single_isUnit p.1 p.2).unit
      map_one' := Units.ext <| by simp [MonoidAlgebra.one_def]
      map_mul' := fun p q ↦ Units.ext <| by
        simp [MonoidAlgebra.single_mul_single] }
  (MulEquiv.ofBijective invHom <| by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hval : MonoidAlgebra.single p.2 (p.1 : D) = MonoidAlgebra.single q.2 (q.1 : D) :=
        congrArg Units.val hpq
      have h := (MonoidAlgebra.single_inj.mp hval).resolve_right (by simp [p.1.ne_zero])
      exact Prod.ext (Units.ext h.2) h.1
    · intro w
      obtain ⟨u, g, hw⟩ :=
        ((uniqueProductGroup_groupRing_trivialUnits D G).2 (w : MonoidAlgebra D G)).mp w.isUnit
      exact ⟨(u, g), Units.ext hw.symm⟩).symm

/-- Coercion of `(groupRingUnitsMulEquiv D G).symm (u, g)` to `MonoidAlgebra D G`. -/
@[simp]
theorem coe_groupRingUnitsMulEquiv_symm_apply {D : Type u} {G : Type v}
    [Ring D] [IsDomain D] [Group G] [UniqueProds G] (p : Dˣ × G) :
    (((groupRingUnitsMulEquiv D G).symm p : (MonoidAlgebra D G)ˣ) : MonoidAlgebra D G) =
      MonoidAlgebra.single p.2 (p.1 : D) := by
  dsimp [groupRingUnitsMulEquiv]
  rfl

/-- Explicit evaluation of `groupRingUnitsMulEquiv` on a trivial unit `MonoidAlgebra.single g u`. -/
theorem groupRingUnitsMulEquiv_apply_of_eq {D : Type u} {G : Type v}
    [Ring D] [IsDomain D] [Group G] [UniqueProds G]
    {w : (MonoidAlgebra D G)ˣ} {u : Dˣ} {g : G}
    (hw : (w : MonoidAlgebra D G) = MonoidAlgebra.single g (u : D)) :
    groupRingUnitsMulEquiv D G w = (u, g) := by
  refine (groupRingUnitsMulEquiv D G).symm.injective ?_
  rw [MulEquiv.symm_apply_apply]
  exact Units.ext (by simp [hw])

/-- Monomial unit representation of an arbitrary unit `w : (MonoidAlgebra D G)ˣ` via
`groupRingUnitsMulEquiv`. -/
theorem coe_groupRingUnitsMulEquiv_eq {D : Type u} {G : Type v}
    [Ring D] [IsDomain D] [Group G] [UniqueProds G] (w : (MonoidAlgebra D G)ˣ) :
    (w : MonoidAlgebra D G) =
      MonoidAlgebra.single (groupRingUnitsMulEquiv D G w).2
        ((groupRingUnitsMulEquiv D G w).1 : D) := by
  conv_lhs => rw [← (groupRingUnitsMulEquiv D G).symm_apply_apply w]
  exact coe_groupRingUnitsMulEquiv_symm_apply _

end Higman

/-! ### 5. Fuchs's structural bounds on rings with finite unit group -/

section Fuchs

/-- **Fuchs's odd-unit-cardinality criterion**: if the unit group `Rˣ` of a ring `R` has odd
cardinality, then `(-1 : R) = 1` and hence `(2 : R) = 0`. -/
theorem two_eq_zero_of_odd_card_units {R : Type u} [Ring R]
    (hodd : Odd (Nat.card Rˣ)) : (2 : R) = 0 := by
  have hsq : (-1 : Rˣ) ^ 2 = 1 := by
    rw [sq, neg_one_mul, neg_neg]
  have hdvd2 : orderOf (-1 : Rˣ) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hdvdCard : orderOf (-1 : Rˣ) ∣ Nat.card Rˣ := orderOf_dvd_natCard (-1 : Rˣ)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · have hneg1 : (-1 : Rˣ) = 1 := orderOf_eq_one_iff.mp h1
    have hval : (-1 : R) = 1 := congrArg Units.val hneg1
    rw [← one_add_one_eq_two]
    calc
      (1 + 1 : R) = -1 + 1 := by rw [hval]
      _ = 0 := neg_add_cancel 1
  · rw [h2] at hdvdCard
    exact False.elim ((Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvdCard))

/-- When `R` is nontrivial and `Rˣ` has odd cardinality, `ringChar R = 2`. -/
theorem ringChar_eq_two_of_odd_card_units {R : Type u} [Ring R] [Nontrivial R]
    (hodd : Odd (Nat.card Rˣ)) : ringChar R = 2 := by
  have h2 : (2 : R) = 0 := two_eq_zero_of_odd_card_units hodd
  have hdvd : ringChar R ∣ 2 := ringChar.dvd h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact False.elim (CharP.ringChar_ne_one h1)
  · exact h2'

/-- **Fuchs's totient divisibility bound**: if a ring `R` has positive characteristic `ringChar R`,
then `Nat.totient (ringChar R)` divides `Nat.card Rˣ`. -/
theorem totient_ringChar_dvd_card_units {R : Type u} [Ring R]
    (hpos : 0 < ringChar R) : Nat.totient (ringChar R) ∣ Nat.card Rˣ := by
  let n : ℕ := ringChar R
  have : NeZero n := ⟨hpos.ne'⟩
  have : CharP R n := ringChar.charP (R := R)
  let φ : ZMod n →+* R := ZMod.castHom dvd_rfl R
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hval : (x.val : R) = 0 := by
      calc
        (x.val : R) = φ (x.val : ZMod n) := (map_natCast φ x.val).symm
        _ = φ x := by rw [ZMod.natCast_zmod_val]
        _ = 0 := hx
    have hdvd : n ∣ x.val := (ringChar.spec (R := R) x.val).mp hval
    have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
    rw [← ZMod.natCast_zmod_val x, hval0, Nat.cast_zero]
  let ψ : (ZMod n)ˣ →* Rˣ := Units.map φ.toMonoidHom
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    apply Units.ext
    apply hφ_inj
    exact congrArg Units.val hab
  have hdvd := Subgroup.card_dvd_of_injective ψ hψ_inj
  rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hdvd

/-- **Fuchs's nilradical finiteness and torsion bound**: for any commutative ring `R` with finite
unit group `Rˣ`, the nilradical is finite of cardinality at most `Nat.card Rˣ`, and its
cardinality annihilates every nilpotent element. -/
theorem finite_nilradical_and_card_le_card_units (R : Type u) [CommRing R] [Finite Rˣ] :
    Finite (nilradical R) ∧ Nat.card (nilradical R) ≤ Nat.card Rˣ ∧
      ∀ x ∈ nilradical R, (Nat.card (nilradical R)) • x = 0 := by
  let f : nilradical R → Rˣ := fun x ↦
    (IsNilpotent.isUnit_one_add ((mem_nilradical (R := R)).mp x.2)).unit
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : ((f x : Rˣ) : R) = ((f y : Rˣ) : R) := congrArg Units.val hxy
    simp only [f, IsUnit.unit_spec] at hval
    exact Subtype.ext (add_left_cancel hval)
  have : Finite (nilradical R) := Finite.of_injective f hf_inj
  have hcard : Nat.card (nilradical R) ≤ Nat.card Rˣ :=
    Finite.card_le_of_embedding ⟨f, hf_inj⟩
  refine ⟨inferInstance, hcard, fun x hx ↦ ?_⟩
  let x' : nilradical R := ⟨x, hx⟩
  have hord : addOrderOf x' ∣ Nat.card (nilradical R) := addOrderOf_dvd_natCard x'
  obtain ⟨k, hk⟩ := hord
  have hnsmul : (Nat.card (nilradical R)) • x' = 0 := by
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  exact congrArg Subtype.val hnsmul

/-- **Fuchs's idempotent bound**: for any ring `R` with finite unit group `Rˣ` in which `2` is
a unit, the set of idempotents `{e : R | IsIdempotentElem e}` is finite of cardinality at most
`Nat.card Rˣ`. -/
theorem finite_idempotents_and_card_le_card_units {R : Type u} [Ring R] [Finite Rˣ]
    (h2 : IsUnit (2 : R)) :
    Finite {e : R | IsIdempotentElem e} ∧
      Nat.card {e : R | IsIdempotentElem e} ≤ Nat.card Rˣ := by
  have hsq : ∀ e : {e : R | IsIdempotentElem e}, (1 - 2 * e.1) * (1 - 2 * e.1) = 1 := by
    intro e
    have he : e.1 * e.1 = e.1 := e.2.eq
    rw [two_mul e.1, sub_mul, mul_sub, mul_sub, one_mul, mul_one, add_mul, mul_add, mul_add, he]
    simp only [one_mul]
    abel
  let f : {e : R | IsIdempotentElem e} → Rˣ := fun e ↦
    ⟨1 - 2 * e.1, 1 - 2 * e.1, hsq e, hsq e⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    have hval : 1 - 2 * e₁.1 = 1 - 2 * e₂.1 := congrArg Units.val heq
    have h2e : (2 : R) * e₁.1 = 2 * e₂.1 := sub_right_inj.mp hval
    exact Subtype.ext (h2.mul_left_cancel h2e)
  have : Finite {e : R | IsIdempotentElem e} := Finite.of_injective f hf_inj
  exact ⟨inferInstance, Finite.card_le_of_embedding ⟨f, hf_inj⟩⟩

/-- **Fuchs's structural bounds on rings with finite unit group**: combines characteristic `2`
under odd unit cardinality, Euler-totient divisibility of `ringChar R`, nilradical finiteness and
additive torsion by its cardinality, and the idempotent bound when `2` is invertible. -/
theorem fuchs_finiteUnitGroup_char_torsionBound (R : Type u) [CommRing R] [Finite Rˣ] :
    (Odd (Nat.card Rˣ) → (2 : R) = 0) ∧
      (0 < ringChar R → Nat.totient (ringChar R) ∣ Nat.card Rˣ) ∧
      (Finite (nilradical R) ∧ Nat.card (nilradical R) ≤ Nat.card Rˣ ∧
        ∀ x ∈ nilradical R, (Nat.card (nilradical R)) • x = 0) ∧
      (IsUnit (2 : R) → Finite {e : R | IsIdempotentElem e} ∧
        Nat.card {e : R | IsIdempotentElem e} ≤ Nat.card Rˣ) :=
  ⟨two_eq_zero_of_odd_card_units, totient_ringChar_dvd_card_units,
    finite_nilradical_and_card_le_card_units R, finite_idempotents_and_card_le_card_units⟩

end Fuchs

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Over the non-reduced ring `ZMod 4`, the polynomial `1 + C 2 * X` is a non-constant unit. -/
theorem exists_nonconstant_unit_zmod4_polynomial :
    ∃ f : (ZMod 4)[X], IsUnit f ∧ 0 < f.natDegree ∧ ∀ r : ZMod 4, f ≠ Polynomial.C r := by
  let f : (ZMod 4)[X] := 1 + Polynomial.C (2 : ZMod 4) * Polynomial.X
  have hsq : f * f = 1 := by
    have hadd : (2 : ZMod 4) + 2 = 0 := by decide
    have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    calc
      f * f = 1 + Polynomial.C ((2 : ZMod 4) + 2) * Polynomial.X +
          Polynomial.C ((2 : ZMod 4) * 2) * Polynomial.X ^ 2 := by
        simp only [f, map_add, map_mul]
        ring
      _ = 1 := by
        rw [hadd, h22, map_zero, zero_mul, zero_mul, add_zero, add_zero]
  have hf_unit : IsUnit f := ⟨⟨f, f, hsq, hsq⟩, rfl⟩
  have hcoeff1 : f.coeff 1 = (2 : ZMod 4) := by
    simp [f, Polynomial.coeff_one]
  have hdeg : 0 < f.natDegree := by
    refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hcoeff1]
    decide
  refine ⟨f, hf_unit, hdeg, fun r hr ↦ ?_⟩
  have hc := congrArg (fun p : (ZMod 4)[X] ↦ p.coeff 1) hr
  rw [hcoeff1, Polynomial.coeff_C_of_ne_zero (by decide)] at hc
  exact absurd hc (by decide)

/-- The ring of integers `ℤ` is connected (`IsConnectedRing ℤ`). -/
theorem isConnectedRing_int : IsConnectedRing ℤ :=
  isConnectedRing_of_isDomain

/-- The product ring `ℚ × ℚ` is reduced yet not connected, as witnessed by `(1, 0)`. -/
theorem not_isConnectedRing_rat_prod_rat : ¬ IsConnectedRing (ℚ × ℚ) := by
  intro hconn
  have he : IsIdempotentElem ((1 : ℚ), (0 : ℚ)) := by
    rw [isIdempotentElem_iff]
    ext <;> norm_num
  rcases hconn.2 ((1 : ℚ), (0 : ℚ)) he with h0 | h1
  · have := congrArg Prod.fst h0
    norm_num at this
  · have := congrArg Prod.snd h1
    norm_num at this

/-- Over the disconnected reduced ring `ℚ × ℚ`, `(1, 0) + (0, 1) * T 1` is a unit not of the
form `C u * T k`, proving connectedness is essential in `laurentPolynomialUnit_iff_unit_mul_T`. -/
theorem exists_nonmonomial_unit_prod_laurent :
    ∃ f : LaurentPolynomial (ℚ × ℚ), IsUnit f ∧
      ∀ (u : (ℚ × ℚ)ˣ) (k : ℤ),
        f ≠ LaurentPolynomial.C (u : ℚ × ℚ) * LaurentPolynomial.T k := by
  let f : LaurentPolynomial (ℚ × ℚ) :=
    LaurentPolynomial.C (1, 0) + LaurentPolynomial.C (0, 1) * LaurentPolynomial.T 1
  let g : LaurentPolynomial (ℚ × ℚ) :=
    LaurentPolynomial.C (1, 0) + LaurentPolynomial.C (0, 1) * LaurentPolynomial.T (-1)
  have hfg : f * g = 1 := by
    have h10 : ((1 : ℚ), (0 : ℚ)) * (1, 0) = (1, 0) := by ext <;> norm_num
    have h10_01 : ((1 : ℚ), (0 : ℚ)) * (0, 1) = (0, 0) := by ext <;> norm_num
    have h01_10 : ((0 : ℚ), (1 : ℚ)) * (1, 0) = (0, 0) := by ext <;> norm_num
    have h01 : ((0 : ℚ), (1 : ℚ)) * (0, 1) = (0, 1) := by ext <;> norm_num
    have hc00 : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
    have hsum : ((1 : ℚ), (0 : ℚ)) + (0, 1) = 1 := by ext <;> norm_num
    calc
      f * g = LaurentPolynomial.C (((1 : ℚ), (0 : ℚ)) * (1, 0)) +
          LaurentPolynomial.C (((1 : ℚ), (0 : ℚ)) * (0, 1)) * LaurentPolynomial.T (-1) +
          LaurentPolynomial.C (((0 : ℚ), (1 : ℚ)) * (1, 0)) * LaurentPolynomial.T 1 +
          LaurentPolynomial.C (((0 : ℚ), (1 : ℚ)) * (0, 1)) *
            (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
        simp only [f, g, map_mul]
        ring
      _ = LaurentPolynomial.C ((1 : ℚ), (0 : ℚ)) + LaurentPolynomial.C ((0 : ℚ), (1 : ℚ)) := by
        rw [h10, h10_01, h01_10, h01, hc00, map_zero, zero_mul, zero_mul, add_zero, add_zero,
          ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = 1 := by
        rw [← map_add, hsum, map_one]
  have hf_unit : IsUnit f := ⟨⟨f, g, hfg, mul_comm f g ▸ hfg⟩, rfl⟩
  have hc0 : f.coeff 0 = (1, 0) := by
    dsimp [f]
    simp [LaurentPolynomial.C_apply, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single]
  have hc1 : f.coeff 1 = (0, 1) := by
    dsimp [f]
    simp [LaurentPolynomial.C_apply, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single]
  refine ⟨f, hf_unit, fun u k hk ↦ ?_⟩
  have h0 : f.coeff 0 = (LaurentPolynomial.C (u : ℚ × ℚ) * LaurentPolynomial.T k).coeff 0 :=
    congrArg (fun p : LaurentPolynomial (ℚ × ℚ) ↦ p.coeff 0) hk
  have h1 : f.coeff 1 = (LaurentPolynomial.C (u : ℚ × ℚ) * LaurentPolynomial.T k).coeff 1 :=
    congrArg (fun p : LaurentPolynomial (ℚ × ℚ) ↦ p.coeff 1) hk
  rw [hc0, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at h0
  rw [hc1, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at h1
  by_cases hk0 : k = 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hk0.symm.trans h) (by decide))] at h1
    have := congrArg Prod.snd h1
    norm_num at this
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)] at h0
    have := congrArg Prod.fst h0
    norm_num at this

/- The power series `1 + X` over `ℤ` defines a nontrivial element of
`unipotentPowerSeriesSubgroup ℤ`. -/
example :
    ∃ u ∈ unipotentPowerSeriesSubgroup ℤ, u ≠ 1 ∧
      (u : PowerSeries ℤ) = 1 + PowerSeries.X := by
  have hu : IsUnit ((1 : PowerSeries ℤ) + PowerSeries.X) := by
    rw [powerSeriesUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  refine ⟨hu.unit, ?_, ?_, hu.unit_spec⟩
  · rw [mem_unipotentPowerSeriesSubgroup_iff, hu.unit_spec, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero]
  · intro h1
    have hval := congrArg (fun w : (PowerSeries ℤ)ˣ ↦ PowerSeries.coeff 1 (w : PowerSeries ℤ)) h1
    rw [hu.unit_spec] at hval
    simp at hval

/-- Concrete instantiation of `uniqueProductGroup_groupRing_trivialUnits` to the Laurent group
ring `MonoidAlgebra ℤ (Multiplicative ℤ)`. -/
theorem monoidAlgebra_int_mulInt_trivialUnits :
    NoZeroDivisors (MonoidAlgebra ℤ (Multiplicative ℤ)) ∧
      ∀ f : MonoidAlgebra ℤ (Multiplicative ℤ),
        IsUnit f ↔ ∃ (u : ℤˣ) (g : Multiplicative ℤ), f = MonoidAlgebra.single g (u : ℤ) :=
  let _ : TwoUniqueProds (Multiplicative ℤ) := TwoUniqueProds.of_covariant_left
  uniqueProductGroup_groupRing_trivialUnits ℤ (Multiplicative ℤ)

/- Witness for Fuchs's theorem on the infinite ring `(ZMod 2)[X]`: its unit group has odd
cardinality `1`, forcing `(2 : (ZMod 2)[X]) = 0`. -/
example :
    Nat.card ((ZMod 2)[X]ˣ) = 1 ∧ Odd (Nat.card ((ZMod 2)[X]ˣ)) ∧ (2 : (ZMod 2)[X]) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e : (ZMod 2)[X]ˣ ≃* (ZMod 2)ˣ := polynomialUnitsMulEquivOfIsReduced (ZMod 2)
  have hcard : Nat.card ((ZMod 2)[X]ˣ) = 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_unique]
  have hodd : Odd (Nat.card ((ZMod 2)[X]ˣ)) := by
    rw [hcard]
    exact odd_one
  exact ⟨hcard, hodd, two_eq_zero_of_odd_card_units hodd⟩

/- Witness for Fuchs's nilradical bound on `ZMod 4`: `Nat.card (nilradical (ZMod 4)) = 2` and
`Nat.card (ZMod 4)ˣ = 2`. -/
example :
    Nat.card (nilradical (ZMod 4)) = 2 ∧ Nat.card (ZMod 4)ˣ = 2 ∧
      Nat.card (nilradical (ZMod 4)) ≤ Nat.card (ZMod 4)ˣ := by
  have hnil_card : Nat.card (nilradical (ZMod 4)) = 2 := by
    have : Fact (1 < 4) := ⟨by decide⟩
    have hnil_iff : ∀ x : ZMod 4, x ∈ nilradical (ZMod 4) ↔ x = 0 ∨ x = 2 := by
      intro x
      rw [mem_nilradical]
      constructor
      · intro hx
        fin_cases x
        · exact Or.inl rfl
        · exact False.elim (isUnit_one.not_isNilpotent hx)
        · exact Or.inr rfl
        · have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
          exact False.elim (hu.not_isNilpotent hx)
      · rintro (rfl | rfl)
        · exact IsNilpotent.zero
        · exact ⟨2, by decide⟩
    have e : nilradical (ZMod 4) ≃ Bool :=
      { toFun := fun x ↦ decide (x.1 = 2)
        invFun := fun b ↦ if b then ⟨2, (hnil_iff 2).mpr (Or.inr rfl)⟩ else
          ⟨0, (hnil_iff 0).mpr (Or.inl rfl)⟩
        left_inv := fun x ↦ by
          rcases (hnil_iff x.1).mp x.2 with h0 | h2
          · exact Subtype.ext (by dsimp only; rw [h0]; rfl)
          · exact Subtype.ext (by dsimp only; rw [h2]; rfl)
        right_inv := fun b ↦ by
          cases b <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hunits_card : Nat.card (ZMod 4)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  exact ⟨hnil_card, hunits_card, by omega⟩

end Witnesses

end

end PaperLib.RingTheory.GaussSymbolicHigman
