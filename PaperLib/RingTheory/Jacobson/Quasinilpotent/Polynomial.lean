module

public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy
public import PaperLib.RingTheory.Jacobson.Quasinilpotent.Basic

import PaperLib.RingTheory.Noncommutative.SkewSquareZero
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Polynomial Units, Radical Collapse, and Quasi-Nilpotent Elements over `2`-Primal Rings

We develop the structure of nilpotent elements, units, the Jacobson radical `Ring.jacobson`, the
Baer–McCoy prime radical `Ring.primeRadical`, and quasi-nilpotent elements
`PaperLib.Ring.IsQuasinilpotent` in univariate polynomial rings `R[X]` over reduced and `2`-primal
associative unital rings:

1. **Polynomials over reduced semirings (`IsReduced D`)**:
   - `PaperLib.Polynomial.isUnit_iff_of_isReduced`: every unit of `D[X]` is a constant polynomial
     whose constant term is a unit of `D` (`IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i ≥ 1, f.coeff i = 0`)
     (reusing `PaperLib.Polynomial.isReduced_of_isReduced` from
     `PaperLib.RingTheory.Noncommutative.SkewSquareZero`).
2. **Contraction and extension of two-sided prime ideals**:
   - `PaperLib.Polynomial.isTwoSidedPrime_comap_C`: the contraction `P.comap Polynomial.C` of any
     two-sided prime ideal `P` of `R[X]` is two-sided prime in `R`.
   - `PaperLib.Polynomial.isTwoSidedPrime_ker_mapRingHom`: the extension
     `RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk Q))` of any two-sided prime ideal `Q` of
     `R` is two-sided prime in `R[X]`.
3. **Prime radical, nilpotents, and `2`-primal permanence on `R[X]`**:
   - `PaperLib.Polynomial.mem_primeRadical_iff_forall_coeff` and
     `PaperLib.Polynomial.primeRadical_eq_ker_mapRingHom`: over any ring `R`,
     `Ring.primeRadical R[X]` consists of the polynomials all of whose coefficients lie in
     `Ring.primeRadical R`.
   - `PaperLib.Polynomial.isNilpotent_iff_forall_coeff_of_isTwoPrimal`,
     `PaperLib.Polynomial.isTwoPrimal_of_isTwoPrimal`, and `PaperLib.Polynomial.isTwoPrimal_iff`:
     when `R` is `2`-primal, a polynomial in `R[X]` is nilpotent iff every coefficient is nilpotent,
     and `R[X]` is `2`-primal.
4. **Chen's Unit Theorem and Radical / Quasi-Nilpotent Collapse**:
   - `PaperLib.Polynomial.isUnit_iff_of_isTwoPrimal` and
     `PaperLib.Polynomial.isUnit_iff_isNilpotent_of_isTwoPrimal`: over a `2`-primal ring `R`,
     `u : R[X]` is a unit iff `u.coeff 0` is a unit in `R` and `u.coeff i ∈ Ring.primeRadical R`
     (equivalently `IsNilpotent (u.coeff i)`) for all `i ≥ 1`.
   - `PaperLib.Polynomial.radical_collapse_tfae_of_isTwoPrimal`,
     `PaperLib.Polynomial.mem_jacobson_iff_of_isTwoPrimal`,
     `PaperLib.Polynomial.isQuasinilpotent_iff_of_isTwoPrimal`, and
     `PaperLib.Polynomial.jacobson_eq_primeRadical_of_isTwoPrimal`: over a `2`-primal ring `R`,
     `Ring.jacobson R[X]`, `PaperLib.Ring.IsQuasinilpotent`, `IsNilpotent`,
     `Ring.primeRadical R[X]`, and coefficientwise membership in `Ring.primeRadical R` all coincide.
5. **Concrete nontrivial positive and sharpness witnesses**:
   - Positive witnesses on the noncommutative `2`-primal upper-triangular matrix algebra
     `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)`.
   - Sharpness witnesses on the non-`2`-primal full matrix ring `Matrix (Fin 2) (Fin 2) ℚ`,
     separating coefficientwise nilpotence from polynomial nilpotence, showing unit coefficients
     outside `Ring.primeRadical`, and separating `PaperLib.Ring.IsQuasinilpotent` from
     `Ring.jacobson` and `Ring.primeRadical` on `(Matrix (Fin 2) (Fin 2) ℚ)[X]`.

## Main results

* `PaperLib.Polynomial.isUnit_iff_of_isReduced`.
* `PaperLib.Polynomial.isTwoSidedPrime_comap_C`,
  `PaperLib.Polynomial.isTwoSidedPrime_ker_mapRingHom`.
* `PaperLib.Polynomial.mem_primeRadical_iff_forall_coeff`,
  `PaperLib.Polynomial.primeRadical_eq_ker_mapRingHom`,
  `PaperLib.Polynomial.isNilpotent_iff_forall_coeff_of_isTwoPrimal`,
  `PaperLib.Polynomial.isTwoPrimal_of_isTwoPrimal`,
  `PaperLib.Polynomial.isTwoPrimal_iff`.
* `PaperLib.Polynomial.isUnit_iff_of_isTwoPrimal`,
  `PaperLib.Polynomial.isUnit_iff_isNilpotent_of_isTwoPrimal`.
* `PaperLib.Polynomial.radical_collapse_tfae_of_isTwoPrimal`,
  `PaperLib.Polynomial.mem_jacobson_iff_of_isTwoPrimal`,
  `PaperLib.Polynomial.mem_jacobson_iff_isNilpotent_of_isTwoPrimal`,
  `PaperLib.Polynomial.isQuasinilpotent_iff_of_isTwoPrimal`,
  `PaperLib.Polynomial.isQuasinilpotent_iff_mem_jacobson_of_isTwoPrimal`,
  `PaperLib.Polynomial.isQuasinilpotent_iff_isNilpotent_of_isTwoPrimal`,
  `PaperLib.Polynomial.isQuasinilpotent_iff_mem_primeRadical_of_isTwoPrimal`,
  `PaperLib.Polynomial.jacobson_eq_primeRadical_of_isTwoPrimal`,
  `PaperLib.Polynomial.jacobson_eq_ker_mapRingHom_of_isTwoPrimal`.
* `PaperLib.Matrix.isTwoPrimal_polynomial_upperTri_rat`,
  `PaperLib.Matrix.isUnit_one_add_E01_mul_X_upperTri_rat`,
  `PaperLib.Matrix.not_isUnit_one_add_E00_mul_X_upperTri_rat`,
  `PaperLib.Matrix.C_E01_mem_jacobson_and_isQuasinilpotent_upperTri_rat`,
  `PaperLib.Matrix.not_isQuasinilpotent_X_upperTri_rat`,
  `PaperLib.Matrix.E01_notMem_primeRadical_rat`,
  `PaperLib.Matrix.C_E01_add_C_E10_mul_X_not_isNilpotent_rat`,
  `PaperLib.Matrix.isUnit_one_add_C_E01_mul_X_notMem_primeRadical_rat`,
  `PaperLib.Matrix.C_E01_isQuasinilpotent_notMem_jacobson_rat`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001, DOI `10.1007/978-1-4419-8616-0`.
* K. R. Goodearl and R. B. Warfield Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., Cambridge University Press, 2004, DOI `10.1017/CBO9780511841699`.
* G. Marks, *On 2-primal Ore extensions*, Communications in Algebra 29 (2001), 2113–2123,
  DOI `10.1081/AGB-100002173`.
* G. Marks, *A taxonomy of 2-primal rings*, Journal of Algebra 266 (2003), 494–520,
  DOI `10.1016/S0021-8693(03)00301-6`.
-/

public section

namespace PaperLib

namespace Polynomial

open _root_.Polynomial

/-! ### 1. Polynomials and Units over Reduced Semirings -/

section Reduced

private theorem coeff_mul_leadingCoeff_eq_zero_of_mul_eq_one {D : Type*} [Semiring D] [IsReduced D]
    {f g : D[X]} (hfg : f * g = 1) (hm : 1 ≤ g.natDegree) :
    ∀ d r : ℕ, f.natDegree < r + d → f.coeff r * g.leadingCoeff = 0 := by
  let b : D := g.leadingCoeff
  intro d
  induction d with
  | zero =>
    intro r hr
    rw [Nat.add_zero] at hr
    rw [coeff_eq_zero_of_natDegree_lt hr, zero_mul]
  | succ d ih =>
    intro r hr
    by_cases hrf : f.natDegree < r
    · rw [coeff_eq_zero_of_natDegree_lt hrf, zero_mul]
    · have hpos : 0 < r + g.natDegree := lt_of_lt_of_le (Nat.zero_lt_of_lt hm) (Nat.le_add_left _ _)
      have hcoeff : (f * g).coeff (r + g.natDegree) = 0 := by
        rw [hfg, coeff_one, ite_eq_right_iff]
        intro hzero
        exact absurd hzero hpos.ne'
      rw [coeff_mul] at hcoeff
      have hmul :
          b * ∑ x ∈ Finset.antidiagonal (r + g.natDegree), f.coeff x.1 * g.coeff x.2 = 0 := by
        rw [hcoeff, mul_zero]
      rw [Finset.mul_sum, Finset.sum_eq_single (r, g.natDegree)] at hmul
      · have hb : b * f.coeff r = 0 := IsReduced.eq_zero (b * f.coeff r) ⟨2, by
          calc
            (b * f.coeff r) ^ 2 = (b * (f.coeff r * g.coeff g.natDegree)) * f.coeff r := by
              dsimp only [b, leadingCoeff]
              rw [sq]
              simp only [mul_assoc]
            _ = 0 := by rw [hmul, zero_mul]⟩
        exact _root_.Ring.IsReversible.mul_zero_comm hb
      · intro x hx hne
        have hxsum : x.1 + x.2 = r + g.natDegree := Finset.mem_antidiagonal.mp hx
        rcases lt_trichotomy x.2 g.natDegree with hlt | heq | hgt
        · have hx1 : f.natDegree < x.1 + d := by omega
          have hbx1 : b * f.coeff x.1 = 0 := _root_.Ring.IsReversible.mul_zero_comm (ih x.1 hx1)
          rw [← mul_assoc, hbx1, zero_mul]
        · exfalso
          apply hne
          ext <;> omega
        · rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : r + g.natDegree = r + g.natDegree)) hmem

/-- Over any reduced semiring `D` (not assumed commutative), a polynomial `f : D[X]` is a unit if
and only if `f.coeff 0` is a unit in `D` and every higher coefficient `f.coeff i` (`i ≥ 1`)
vanishes. -/
theorem isUnit_iff_of_isReduced {D : Type*} [Semiring D] [IsReduced D] {f : D[X]} :
    IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i ≥ 1, f.coeff i = 0 := by
  refine ⟨fun hf ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨h0, hi⟩ ↦ ?_⟩
  · simpa only [constantCoeff_apply] using hf.map (constantCoeff (R := D))
  · obtain ⟨u, rfl⟩ := hf
    let g : D[X] := ↑u⁻¹
    have hfg : (u : D[X]) * g = 1 := u.mul_inv
    have hgf : g * (u : D[X]) = 1 := u.inv_mul
    have hg0 : g.coeff 0 * (u : D[X]).coeff 0 = 1 := by
      simpa only [mul_coeff_zero, AddMonoidAlgebra.coeff_one_zero] using
        congrArg (fun p : D[X] ↦ p.coeff 0) hgf
    by_cases hm : g.natDegree = 0
    · have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hm
      have hci : ((u : D[X]) * g).coeff i = 0 := by
        rw [hfg, coeff_one, ite_eq_right_iff]
        intro hzero
        exact absurd hzero (Nat.ne_of_gt hi)
      rw [hgC, coeff_mul_C] at hci
      calc
        (u : D[X]).coeff i = (u : D[X]).coeff i * 1 := (mul_one _).symm
        _ = (u : D[X]).coeff i * (g.coeff 0 * (u : D[X]).coeff 0) := by rw [hg0]
        _ = ((u : D[X]).coeff i * g.coeff 0) * (u : D[X]).coeff 0 := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hci, zero_mul]
    · exfalso
      have hm1 : 1 ≤ g.natDegree := Nat.one_le_iff_ne_zero.mpr hm
      have h0lead : (u : D[X]).coeff 0 * g.leadingCoeff = 0 :=
        coeff_mul_leadingCoeff_eq_zero_of_mul_eq_one hfg hm1
          ((u : D[X]).natDegree + 1) 0 (by omega)
      have hlead0 : g.leadingCoeff = 0 := by
        calc
          g.leadingCoeff = 1 * g.leadingCoeff := (one_mul _).symm
          _ = (g.coeff 0 * (u : D[X]).coeff 0) * g.leadingCoeff := by rw [hg0]
          _ = g.coeff 0 * ((u : D[X]).coeff 0 * g.leadingCoeff) := mul_assoc _ _ _
          _ = 0 := by rw [h0lead, mul_zero]
      have hg_zero : g = 0 := leadingCoeff_eq_zero.mp hlead0
      rw [hg_zero, natDegree_zero] at hm
      exact hm rfl
  · have hfC : f = C (f.coeff 0) := by
      ext i
      cases i with
      | zero => simp
      | succ k => simp [hi (k + 1) (Nat.succ_pos k)]
    rw [hfC]
    exact h0.map C

end Reduced

/-! ### 2. Two-Sided Prime Contraction and Extension -/

section TwoSidedPrime

/-- Contraction along `Polynomial.C : R →+* R[X]` preserves two-sided primality of ideals over
any associative unital semiring `R`. -/
theorem isTwoSidedPrime_comap_C {R : Type*} [Semiring R] (P : Ideal R[X])
    [hP : P.IsTwoSidedPrime] : (P.comap (C : R →+* R[X])).IsTwoSidedPrime := by
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨inferInstance, Ideal.comap_ne_top (C : R →+* R[X]) hP.ne_top, fun a b hab ↦ ?_⟩
  have hmem : ∀ g : R[X], C a * g * C b ∈ P := by
    intro g
    induction g using _root_.Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, add_mul]
      exact P.add_mem hp hq
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc (C a) (C r * X ^ n) (C b),
        mul_assoc (C r) (X ^ n) (C b), (commute_X_pow (C b) n).eq,
        ← mul_assoc (C r) (C b) (X ^ n), ← mul_assoc (C a) (C r * C b) (X ^ n),
        ← mul_assoc (C a) (C r) (C b), ← C_mul, ← C_mul]
      exact @Ideal.mul_mem_right R[X] _ (X ^ n) _ P hP.toIsTwoSided (hab r)
  exact (Ideal.isTwoSidedPrime_iff_forall_mul_mem.mp hP).2.2 (C a) (C b) hmem

/-- Over any associative unital ring `R`, the extension
`RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk Q))` of a two-sided prime ideal `Q` of `R`
is two-sided prime in `R[X]`. -/
theorem isTwoSidedPrime_ker_mapRingHom {R : Type*} [Ring R] (Q : Ideal R)
    [hQ : Q.IsTwoSidedPrime] :
    (RingHom.ker (mapRingHom (Ideal.Quotient.mk Q))).IsTwoSidedPrime := by
  let π : R →+* R ⧸ Q := Ideal.Quotient.mk Q
  let Φ : R[X] →+* (R ⧸ Q)[X] := mapRingHom π
  have : Nontrivial (R ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  rw [Ideal.isTwoSidedPrime_iff_forall_mul_mem]
  refine ⟨inferInstance, RingHom.ker_ne_top Φ, fun g h hgh ↦ ?_⟩
  by_contra! hnot
  have hg' : g.map π ≠ 0 := fun hz ↦ hnot.1 (RingHom.mem_ker.mpr hz)
  have hh' : h.map π ≠ 0 := fun hz ↦ hnot.2 (RingHom.mem_ker.mpr hz)
  have hlead_zero : ∀ x : R, (g.map π).leadingCoeff * π x * (h.map π).leadingCoeff = 0 := by
    intro x
    have hmul0 : (g * C x * h).map π = 0 := RingHom.mem_ker.mp (hgh (C x))
    have hcoeff0 : (g.map π * C (π x) * h.map π).coeff
        ((g.map π).natDegree + (h.map π).natDegree) = 0 := by
      simpa only [_root_.Polynomial.map_mul, _root_.Polynomial.map_C, coeff_zero] using
        congrArg (fun p : (R ⧸ Q)[X] ↦ p.coeff ((g.map π).natDegree + (h.map π).natDegree)) hmul0
    have hlead_eq :
        (g.map π * C (π x) * h.map π).coeff ((g.map π).natDegree + (h.map π).natDegree) =
          (g.map π).leadingCoeff * π x * (h.map π).leadingCoeff := by
      rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_C_le _ _) le_rfl, coeff_mul_C]
      rfl
    exact hlead_eq.symm.trans hcoeff0
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g.map π).leadingCoeff
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (h.map π).leadingCoeff
  have hab : ∀ x : R, a * x * b ∈ Q := fun x ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (a * x * b) = 0
    rw [map_mul, map_mul, ha, hb]
    exact hlead_zero x
  rcases (Ideal.isTwoSidedPrime_iff_forall_mul_mem.mp hQ).2.2 a b hab with haQ | hbQ
  · have hlead0 : (g.map π).leadingCoeff = 0 :=
      ha.symm.trans ((Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr haQ)
    exact hg' (leadingCoeff_eq_zero.mp hlead0)
  · have hlead0 : (h.map π).leadingCoeff = 0 :=
      hb.symm.trans ((Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hbQ)
    exact hh' (leadingCoeff_eq_zero.mp hlead0)

end TwoSidedPrime

/-! ### 3. Prime Radical, Nilpotents, and `2`-Primal Permanence on `R[X]` -/

section PrimeRadicalAndTwoPrimal

private theorem mem_ker_mapRingHom_mk_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    {f : R[X]} :
    f ∈ RingHom.ker (mapRingHom (Ideal.Quotient.mk I)) ↔ ∀ i : ℕ, f.coeff i ∈ I := by
  rw [RingHom.mem_ker, coe_mapRingHom, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
  simp only [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- Over any associative unital ring `R`, a polynomial `f : R[X]` belongs to the Baer–McCoy prime
radical `Ring.primeRadical R[X]` if and only if every coefficient `f.coeff i` belongs to
`Ring.primeRadical R`. -/
theorem mem_primeRadical_iff_forall_coeff {R : Type*} [Ring R] {f : R[X]} :
    f ∈ _root_.Ring.primeRadical R[X] ↔ ∀ i : ℕ, f.coeff i ∈ _root_.Ring.primeRadical R := by
  refine ⟨fun hf i ↦ _root_.Ring.mem_primeRadical_iff.mpr fun Q hQ ↦ ?_,
    fun hcoeff ↦ _root_.Ring.mem_primeRadical_iff.mpr fun P hP ↦ ?_⟩
  · have hker : f ∈ RingHom.ker (mapRingHom (Ideal.Quotient.mk Q)) :=
      _root_.Ring.mem_primeRadical_iff.mp hf _ (isTwoSidedPrime_ker_mapRingHom Q)
    exact (mem_ker_mapRingHom_mk_iff Q).mp hker i
  · have hPC : (P.comap (C : R →+* R[X])).IsTwoSidedPrime := isTwoSidedPrime_comap_C P
    rw [← f.sum_C_mul_X_pow_eq]
    refine P.sum_mem fun i _ ↦ @Ideal.mul_mem_right R[X] _ (X ^ i) _ P hP.toIsTwoSided ?_
    exact Ideal.mem_comap.mp (_root_.Ring.mem_primeRadical_iff.mp (hcoeff i) _ hPC)

/-- Ideal characterization of the Baer–McCoy prime radical of `R[X]`: over any ring `R`,
`Ring.primeRadical R[X]` equals the kernel of coefficientwise reduction modulo
`Ring.primeRadical R`. -/
theorem primeRadical_eq_ker_mapRingHom (R : Type*) [Ring R] :
    _root_.Ring.primeRadical R[X] =
      RingHom.ker (mapRingHom (Ideal.Quotient.mk (_root_.Ring.primeRadical R))) := by
  ext f
  rw [mem_primeRadical_iff_forall_coeff, mem_ker_mapRingHom_mk_iff]

/-- Over a `2`-primal ring `R`, a polynomial `f : R[X]` is nilpotent if and only if every
coefficient `f.coeff i` is nilpotent in `R`. -/
theorem isNilpotent_iff_forall_coeff_of_isTwoPrimal {R : Type*} [Ring R]
    [_root_.Ring.IsTwoPrimal R] {f : R[X]} :
    IsNilpotent f ↔ ∀ i : ℕ, IsNilpotent (f.coeff i) := by
  refine ⟨fun hf i ↦ ?_, fun hcoeff ↦ ?_⟩
  · let π : R →+* R ⧸ _root_.Ring.primeRadical R := Ideal.Quotient.mk (_root_.Ring.primeRadical R)
    have hred : IsReduced (R ⧸ _root_.Ring.primeRadical R) :=
      _root_.Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
    have hredPoly : IsReduced (R ⧸ _root_.Ring.primeRadical R)[X] :=
      PaperLib.Polynomial.isReduced_of_isReduced
    have hmap0 : f.map π = 0 := hredPoly.eq_zero _ (hf.map (mapRingHom π))
    have hmem : f.coeff i ∈ _root_.Ring.primeRadical R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa only [coeff_map, coeff_zero] using congrArg (fun p ↦ p.coeff i) hmap0
    exact _root_.Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp hmem
  · have hmem : f ∈ _root_.Ring.primeRadical R[X] :=
      mem_primeRadical_iff_forall_coeff.mpr fun i ↦
        _root_.Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent (hcoeff i)
    exact (_root_.Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hmem).isNilpotent

/-- If `R` is a `2`-primal ring, then the polynomial ring `R[X]` is again `2`-primal. -/
theorem isTwoPrimal_of_isTwoPrimal (R : Type*) [Ring R] [_root_.Ring.IsTwoPrimal R] :
    _root_.Ring.IsTwoPrimal R[X] :=
  ⟨fun {_} hf ↦ mem_primeRadical_iff_forall_coeff.mpr fun i ↦
    _root_.Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent
      (isNilpotent_iff_forall_coeff_of_isTwoPrimal.mp hf i)⟩

/-- For any associative unital ring `R`, the polynomial ring `R[X]` is `2`-primal if and only if
`R` is `2`-primal. -/
theorem isTwoPrimal_iff {R : Type*} [Ring R] :
    _root_.Ring.IsTwoPrimal R[X] ↔ _root_.Ring.IsTwoPrimal R :=
  ⟨fun h ↦ ⟨fun {a} ha ↦ by
    have hC : (C a : R[X]) ∈ _root_.Ring.primeRadical R[X] :=
      h.mem_primeRadical_of_isNilpotent (isNilpotent_C_iff.mpr ha)
    simpa only [coeff_C_zero] using mem_primeRadical_iff_forall_coeff.mp hC 0⟩,
   fun _ ↦ isTwoPrimal_of_isTwoPrimal R⟩

end PrimeRadicalAndTwoPrimal

/-! ### 4. Chen's Unit Theorem and Radical / Quasi-Nilpotent Collapse -/

section ChenUnitsAndRadicalCollapse

/-- **Chen's Unit Theorem** (prime-radical form): over a `2`-primal ring `R`, a polynomial
`u : R[X]` is a unit in `R[X]` if and only if `u.coeff 0` is a unit in `R` and
`u.coeff i ∈ Ring.primeRadical R` for all `i ≥ 1`. -/
theorem isUnit_iff_of_isTwoPrimal {R : Type*} [Ring R] [_root_.Ring.IsTwoPrimal R] {u : R[X]} :
    IsUnit u ↔ IsUnit (u.coeff 0) ∧ ∀ i ≥ 1, u.coeff i ∈ _root_.Ring.primeRadical R := by
  let π : R →+* R ⧸ _root_.Ring.primeRadical R := Ideal.Quotient.mk (_root_.Ring.primeRadical R)
  have hred : IsReduced (R ⧸ _root_.Ring.primeRadical R) :=
    _root_.Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
  refine ⟨fun hu ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨h0, hi⟩ ↦ ?_⟩
  · simpa only [constantCoeff_apply] using hu.map (constantCoeff (R := R))
  · have huπ : IsUnit (u.map π) := hu.map (mapRingHom π)
    have hcoeff0 := (isUnit_iff_of_isReduced.mp huπ).2 i hi
    rwa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hcoeff0
  · obtain ⟨c₀, hc₀⟩ := h0
    let h : R[X] := u - C (u.coeff 0)
    have hmem : h ∈ _root_.Ring.primeRadical R[X] := by
      rw [mem_primeRadical_iff_forall_coeff]
      intro i
      cases i with
      | zero => simp [h]
      | succ k =>
        simpa [h, coeff_C_of_ne_zero (Nat.succ_ne_zero k)] using hi (k + 1) (Nat.succ_pos k)
    have hmul_mem : C (↑c₀⁻¹ : R) * h ∈ _root_.Ring.primeRadical R[X] :=
      (_root_.Ring.primeRadical R[X]).mul_mem_left (C (↑c₀⁻¹ : R)) hmem
    have hnil : IsNilpotent (C (↑c₀⁻¹ : R) * h) :=
      (_root_.Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hmul_mem).isNilpotent
    have h1add : IsUnit (1 + C (↑c₀⁻¹ : R) * h) := hnil.isUnit_one_add
    have hu_eq : C (u.coeff 0) * (1 + C (↑c₀⁻¹ : R) * h) = u := by
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, ← hc₀, Units.mul_inv, C_1, one_mul]
      dsimp only [h]
      rw [← hc₀]
      abel
    rw [← hu_eq, ← hc₀]
    exact (c₀.isUnit.map C).mul h1add

/-- **Chen's Unit Theorem** (nilpotent-coefficient form): over a `2`-primal ring `R`, a polynomial
`u : R[X]` is a unit in `R[X]` if and only if `u.coeff 0` is a unit in `R` and
`IsNilpotent (u.coeff i)` for all `i ≥ 1`. -/
theorem isUnit_iff_isNilpotent_of_isTwoPrimal {R : Type*} [Ring R] [_root_.Ring.IsTwoPrimal R]
    {u : R[X]} : IsUnit u ↔ IsUnit (u.coeff 0) ∧ ∀ i ≥ 1, IsNilpotent (u.coeff i) := by
  simp only [isUnit_iff_of_isTwoPrimal, _root_.Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent]

/-- **Radical and Quasi-Nilpotent Collapse on `R[X]`**: over any `2`-primal ring `R`, membership in
`Ring.jacobson R[X]`, quasi-nilpotence `PaperLib.Ring.IsQuasinilpotent`, nilpotence `IsNilpotent`,
membership in `Ring.primeRadical R[X]`, coefficientwise membership in `Ring.primeRadical R`, and
coefficientwise nilpotence are all equivalent. -/
theorem radical_collapse_tfae_of_isTwoPrimal {R : Type*} [Ring R] [_root_.Ring.IsTwoPrimal R]
    (f : R[X]) :
    List.TFAE
      [f ∈ _root_.Ring.jacobson R[X],
       PaperLib.Ring.IsQuasinilpotent f,
       IsNilpotent f,
       f ∈ _root_.Ring.primeRadical R[X],
       ∀ i : ℕ, f.coeff i ∈ _root_.Ring.primeRadical R,
       ∀ i : ℕ, IsNilpotent (f.coeff i)] := by
  tfae_have 1 → 2 := PaperLib.Ring.isQuasinilpotent_of_mem_jacobson
  tfae_have 2 → 5 := fun hq i ↦ by
    have hu : IsUnit (1 - f * X) :=
      PaperLib.Ring.isQuasinilpotent_iff_commute.mp hq X (commute_X f).symm
    have hi := (isUnit_iff_of_isTwoPrimal.mp hu).2 (i + 1) (Nat.succ_pos i)
    have hcoeff : (1 - f * X).coeff (i + 1) = -f.coeff i := by
      simp [coeff_one, coeff_mul_X]
    rw [hcoeff] at hi
    exact (_root_.Ring.primeRadical R).neg_mem_iff.mp hi
  tfae_have 5 → 4 := mem_primeRadical_iff_forall_coeff.mpr
  tfae_have 4 → 1 := fun hf ↦
    _root_.Ring.upperNilradical_le_jacobson R[X]
      (_root_.Ring.levitzkiRadical_le_upperNilradical R[X]
        (_root_.Ring.primeRadical_le_levitzkiRadical R[X] hf))
  have : _root_.Ring.IsTwoPrimal R[X] := isTwoPrimal_of_isTwoPrimal R
  tfae_have 4 ↔ 3 := _root_.Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent
  tfae_have 3 ↔ 6 := isNilpotent_iff_forall_coeff_of_isTwoPrimal
  tfae_finish

/-- Over a `2`-primal ring `R`, `f : R[X]` belongs to `Ring.jacobson R[X]` if and only if every
coefficient `f.coeff i` belongs to `Ring.primeRadical R`. -/
theorem mem_jacobson_iff_of_isTwoPrimal {R : Type*} [Ring R] [_root_.Ring.IsTwoPrimal R]
    {f : R[X]} : f ∈ _root_.Ring.jacobson R[X] ↔ ∀ i : ℕ, f.coeff i ∈ _root_.Ring.primeRadical R :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 1 5

/-- Over a `2`-primal ring `R`, `f : R[X]` belongs to `Ring.jacobson R[X]` if and only if every
coefficient `f.coeff i` is nilpotent in `R`. -/
theorem mem_jacobson_iff_isNilpotent_of_isTwoPrimal {R : Type*} [Ring R]
    [_root_.Ring.IsTwoPrimal R] {f : R[X]} :
    f ∈ _root_.Ring.jacobson R[X] ↔ ∀ i : ℕ, IsNilpotent (f.coeff i) :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 1 6

/-- Over a `2`-primal ring `R`, `f : R[X]` is quasi-nilpotent if and only if every coefficient
`f.coeff i` belongs to `Ring.primeRadical R`. -/
theorem isQuasinilpotent_iff_of_isTwoPrimal {R : Type*} [Ring R] [_root_.Ring.IsTwoPrimal R]
    {f : R[X]} :
    PaperLib.Ring.IsQuasinilpotent f ↔ ∀ i : ℕ, f.coeff i ∈ _root_.Ring.primeRadical R :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 2 5

/-- Over a `2`-primal ring `R`, `f : R[X]` is quasi-nilpotent if and only if it belongs to
`Ring.jacobson R[X]`. -/
theorem isQuasinilpotent_iff_mem_jacobson_of_isTwoPrimal {R : Type*} [Ring R]
    [_root_.Ring.IsTwoPrimal R] {f : R[X]} :
    PaperLib.Ring.IsQuasinilpotent f ↔ f ∈ _root_.Ring.jacobson R[X] :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 2 1

/-- Over a `2`-primal ring `R`, `f : R[X]` is quasi-nilpotent if and only if it is nilpotent. -/
theorem isQuasinilpotent_iff_isNilpotent_of_isTwoPrimal {R : Type*} [Ring R]
    [_root_.Ring.IsTwoPrimal R] {f : R[X]} :
    PaperLib.Ring.IsQuasinilpotent f ↔ IsNilpotent f :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 2 3

/-- Over a `2`-primal ring `R`, `f : R[X]` is quasi-nilpotent if and only if it belongs to
`Ring.primeRadical R[X]`. -/
theorem isQuasinilpotent_iff_mem_primeRadical_of_isTwoPrimal {R : Type*} [Ring R]
    [_root_.Ring.IsTwoPrimal R] {f : R[X]} :
    PaperLib.Ring.IsQuasinilpotent f ↔ f ∈ _root_.Ring.primeRadical R[X] :=
  (radical_collapse_tfae_of_isTwoPrimal f).out 2 4

/-- Over any `2`-primal ring `R`, the Jacobson radical of `R[X]` equals its Baer–McCoy prime
radical: `Ring.jacobson R[X] = Ring.primeRadical R[X]`. -/
theorem jacobson_eq_primeRadical_of_isTwoPrimal (R : Type*) [Ring R] [_root_.Ring.IsTwoPrimal R] :
    _root_.Ring.jacobson R[X] = _root_.Ring.primeRadical R[X] := by
  ext f
  exact (radical_collapse_tfae_of_isTwoPrimal f).out 1 4

/-- Over any `2`-primal ring `R`, `Ring.jacobson R[X]` equals the kernel of coefficientwise
reduction modulo `Ring.primeRadical R`. -/
theorem jacobson_eq_ker_mapRingHom_of_isTwoPrimal (R : Type*) [Ring R]
    [_root_.Ring.IsTwoPrimal R] :
    _root_.Ring.jacobson R[X] =
      RingHom.ker (mapRingHom (Ideal.Quotient.mk (_root_.Ring.primeRadical R))) :=
  (jacobson_eq_primeRadical_of_isTwoPrimal R).trans (primeRadical_eq_ker_mapRingHom R)

end ChenUnitsAndRadicalCollapse

end Polynomial

/-! ### 5. Concrete Nontrivial Positive and Sharpness Witnesses -/

namespace Matrix

open _root_.Polynomial

local notation "T₂ℚ" => _root_.Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)

private def matE01 : _root_.Matrix (Fin 2) (Fin 2) ℚ := _root_.Matrix.single 0 1 1

private def matE10 : _root_.Matrix (Fin 2) (Fin 2) ℚ := _root_.Matrix.single 1 0 1

private theorem matE01_sq : matE01 ^ 2 = 0 := by
  rw [sq]
  dsimp only [matE01]
  rw [_root_.Matrix.single_mul_single_of_ne (h := by decide)]

private theorem matE10_sq : matE10 ^ 2 = 0 := by
  rw [sq]
  dsimp only [matE10]
  rw [_root_.Matrix.single_mul_single_of_ne (h := by decide)]

private theorem matE01_ne_zero : matE01 ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℚ) <| by simpa [matE01] using congrFun (congrFun h0 0) 1

/-- The polynomial ring `T₂ℚ[X]` over the noncommutative `2`-primal upper-triangular matrix
algebra `T₂ℚ` is again `2`-primal. -/
theorem isTwoPrimal_polynomial_upperTri_rat : _root_.Ring.IsTwoPrimal T₂ℚ[X] := by
  have : _root_.Ring.IsTwoPrimal T₂ℚ :=
    _root_.Matrix.isTwoPrimal_blockTriangularSubalgebra_fin_two_rat
  exact PaperLib.Polynomial.isTwoPrimal_of_isTwoPrimal T₂ℚ

/-- Positive Chen-unit witness on the noncommutative `2`-primal ring `T₂ℚ`: `1 + C E₀₁ * X` is
a unit in `T₂ℚ[X]`. -/
theorem isUnit_one_add_E01_mul_X_upperTri_rat :
    let e01 : T₂ℚ :=
      ⟨_root_.Matrix.single 0 1 1,
        _root_.Matrix.blockTriangular_single (b := id) (by decide : (0 : Fin 2) ≤ 1) 1⟩
    IsUnit (1 + C e01 * X) := by
  intro e01
  have : _root_.Ring.IsTwoPrimal T₂ℚ :=
    _root_.Matrix.isTwoPrimal_blockTriangularSubalgebra_fin_two_rat
  rw [PaperLib.Polynomial.isUnit_iff_of_isTwoPrimal]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp [AddMonoidAlgebra.coeff_one_zero]
  · rw [coeff_add, coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hi),
      zero_add, coeff_C_mul_X]
    split_ifs
    · rw [_root_.Matrix.primeRadical_blockTriangularSubalgebra_fin_two_rat,
        _root_.Matrix.mem_strictUpperTriangularIdealRat_iff]
      exact ⟨by simp [e01], by simp [e01]⟩
    · exact Ideal.zero_mem _

/-- Negative Chen-unit witness on `T₂ℚ`: `1 + C E₀₀ * X` is not a unit in `T₂ℚ[X]` because `E₀₀`
has nonzero `(0, 0)`-entry and hence lies outside `Ring.primeRadical T₂ℚ`. -/
theorem not_isUnit_one_add_E00_mul_X_upperTri_rat :
    let e00 : T₂ℚ :=
      ⟨_root_.Matrix.single 0 0 1,
        _root_.Matrix.blockTriangular_single (b := id) (by decide : (0 : Fin 2) ≤ 0) 1⟩
    ¬ IsUnit (1 + C e00 * X) := by
  intro e00
  have : _root_.Ring.IsTwoPrimal T₂ℚ :=
    _root_.Matrix.isTwoPrimal_blockTriangularSubalgebra_fin_two_rat
  rw [PaperLib.Polynomial.isUnit_iff_of_isTwoPrimal]
  intro ⟨_, h1⟩
  have hmem := h1 1 le_rfl
  simp only [coeff_add, coeff_one, coeff_C_mul_X, one_ne_zero, ↓reduceIte, zero_add] at hmem
  rw [_root_.Matrix.primeRadical_blockTriangularSubalgebra_fin_two_rat,
    _root_.Matrix.mem_strictUpperTriangularIdealRat_iff] at hmem
  exact one_ne_zero (α := ℚ) (by simpa [e00] using hmem.1)

/-- Positive radical-collapse witness on `T₂ℚ[X]`: the constant polynomial `C E₀₁` belongs to
`Ring.jacobson T₂ℚ[X]`, is quasi-nilpotent, and belongs to `Ring.primeRadical T₂ℚ[X]`. -/
theorem C_E01_mem_jacobson_and_isQuasinilpotent_upperTri_rat :
    let e01 : T₂ℚ :=
      ⟨_root_.Matrix.single 0 1 1,
        _root_.Matrix.blockTriangular_single (b := id) (by decide : (0 : Fin 2) ≤ 1) 1⟩
    C e01 ∈ _root_.Ring.jacobson T₂ℚ[X] ∧
      PaperLib.Ring.IsQuasinilpotent (C e01) ∧
      C e01 ∈ _root_.Ring.primeRadical T₂ℚ[X] := by
  intro e01
  have : _root_.Ring.IsTwoPrimal T₂ℚ :=
    _root_.Matrix.isTwoPrimal_blockTriangularSubalgebra_fin_two_rat
  have hmem : ∀ i : ℕ, (C e01).coeff i ∈ _root_.Ring.primeRadical T₂ℚ := fun i ↦ by
    cases i with
    | zero =>
      rw [coeff_C_zero, _root_.Matrix.primeRadical_blockTriangularSubalgebra_fin_two_rat,
        _root_.Matrix.mem_strictUpperTriangularIdealRat_iff]
      exact ⟨by simp [e01], by simp [e01]⟩
    | succ k => simp
  exact ⟨PaperLib.Polynomial.mem_jacobson_iff_of_isTwoPrimal.mpr hmem,
    PaperLib.Polynomial.isQuasinilpotent_iff_of_isTwoPrimal.mpr hmem,
    PaperLib.Polynomial.mem_primeRadical_iff_forall_coeff.mpr hmem⟩

/-- Negative witness on `T₂ℚ[X]`: the indeterminate `X` is not quasi-nilpotent in `T₂ℚ[X]`. -/
theorem not_isQuasinilpotent_X_upperTri_rat : ¬ PaperLib.Ring.IsQuasinilpotent (X : T₂ℚ[X]) := by
  have : _root_.Ring.IsTwoPrimal T₂ℚ :=
    _root_.Matrix.isTwoPrimal_blockTriangularSubalgebra_fin_two_rat
  rw [PaperLib.Polynomial.isQuasinilpotent_iff_of_isTwoPrimal]
  intro h
  have h1 : (1 : T₂ℚ) ∈ _root_.Ring.primeRadical T₂ℚ := by
    simpa only [coeff_X_one (R := T₂ℚ)] using h 1
  rw [_root_.Matrix.primeRadical_blockTriangularSubalgebra_fin_two_rat,
    _root_.Matrix.mem_strictUpperTriangularIdealRat_iff] at h1
  exact one_ne_zero (α := ℚ) (by simpa using h1.1)

/-- Sharpness witness over the non-`2`-primal ring `Matrix (Fin 2) (Fin 2) ℚ`: the nilpotent
elementary matrix `E₀₁` does not belong to `Ring.primeRadical (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem E01_notMem_primeRadical_rat :
    _root_.Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∉
      _root_.Ring.primeRadical (_root_.Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [_root_.Ring.mem_primeRadical_iff_isStronglyNilpotent, isStronglyNilpotent_iff]
  push Not
  refine ⟨fun _ ↦ matE01, rfl, fun _ ↦ ⟨matE10, ?_⟩, fun _ ↦ matE01_ne_zero⟩
  dsimp only [matE01, matE10]
  rw [_root_.Matrix.single_mul_single_same, _root_.Matrix.single_mul_single_same, one_mul, one_mul]

/-- Sharpness witness for Part (1) over the non-`2`-primal ring `Matrix (Fin 2) (Fin 2) ℚ`: the
polynomial `C E₀₁ + C E₁₀ * X` has every coefficient nilpotent, yet its square is `X`, so it is not
nilpotent. -/
theorem C_E01_add_C_E10_mul_X_not_isNilpotent_rat :
    let f : (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] :=
      C (_root_.Matrix.single 0 1 1) + C (_root_.Matrix.single 1 0 1) * X
    (∀ i : ℕ, IsNilpotent (f.coeff i)) ∧ ¬ IsNilpotent f := by
  intro f
  refine ⟨fun i ↦ ?_, fun hnil ↦ ?_⟩
  · rcases i with _ | _ | k
    · exact ⟨2, by simpa [f, matE01] using matE01_sq⟩
    · exact ⟨2, by simpa [f, matE10] using matE10_sq⟩
    · simp [f]
  · have hsq : f ^ 2 = X := by
      have hf : f = C matE01 + C matE10 * X := rfl
      have hsum1 : matE01 * matE10 + matE10 * matE01 = 1 := by
        calc
          matE01 * matE10 + matE10 * matE01
            = _root_.Matrix.single 0 0 (1 : ℚ) + _root_.Matrix.single 1 1 1 := by
                simp only [matE01, matE10, _root_.Matrix.single_mul_single_same, one_mul]
          _ = ∑ i : Fin 2, _root_.Matrix.single i i (1 : ℚ) :=
                (Fin.sum_univ_two fun i : Fin 2 ↦ _root_.Matrix.single i i (1 : ℚ)).symm
          _ = 1 := _root_.Matrix.sum_single_one
      have h01 : matE01 * matE01 = 0 := by simpa [sq] using matE01_sq
      have h10 : matE10 * matE10 = 0 := by simpa [sq] using matE10_sq
      calc
        f ^ 2 = (C matE01 + C matE10 * X) * (C matE01 + C matE10 * X) := by rw [hf, sq]
        _ = C (matE01 * matE01) + C (matE01 * matE10 + matE10 * matE01) * X +
              C (matE10 * matE10) * X ^ 2 := by
            rw [add_mul, mul_add, mul_add, ← C_mul, ← mul_assoc (C matE01), ← C_mul,
              mul_assoc (C matE10) X (C matE01), X_mul_C, ← mul_assoc (C matE10), ← C_mul,
              mul_assoc (C matE10) X (C matE10 * X), ← mul_assoc X (C matE10) X, X_mul_C,
              mul_assoc (C matE10) X X, ← sq X, ← mul_assoc (C matE10), ← C_mul, map_add, add_mul]
            abel
        _ = X := by rw [h01, h10, hsum1, C_0, C_1, one_mul, zero_mul, zero_add, add_zero]
    obtain ⟨n, hn⟩ := hnil
    have hXn : (X : (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X]) ^ n = 0 := by
      rw [← hsq, ← pow_mul, mul_comm 2 n, pow_mul, hn, zero_pow two_ne_zero]
    have hcoeff := congrArg (fun p : (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] ↦ p.coeff n) hXn
    simp only [coeff_X_pow_self, coeff_zero] at hcoeff
    exact one_ne_zero (α := ℚ) (by simpa using congrFun (congrFun hcoeff 0) 0)

/-- Sharpness witness for Chen's unit theorem over the non-`2`-primal ring
`Matrix (Fin 2) (Fin 2) ℚ`: `1 + C E₀₁ * X` is a unit in `(Matrix (Fin 2) (Fin 2) ℚ)[X]`, yet
its degree-`1` coefficient `E₀₁` does not belong to
`Ring.primeRadical (Matrix (Fin 2) (Fin 2) ℚ)`. -/
theorem isUnit_one_add_C_E01_mul_X_notMem_primeRadical_rat :
    let u : (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] := 1 + C (_root_.Matrix.single 0 1 1) * X
    IsUnit u ∧ u.coeff 1 ∉ _root_.Ring.primeRadical (_root_.Matrix (Fin 2) (Fin 2) ℚ) := by
  intro u
  refine ⟨?_, ?_⟩
  · have hnil : IsNilpotent (C matE01 * X) :=
      ⟨2, by
        rw [(commute_X (C matE01)).symm.mul_pow, ← C_pow, matE01_sq, C_0, zero_mul]⟩
    simpa [u, matE01] using hnil.isUnit_one_add
  · simpa [u, coeff_one, coeff_C_mul_X] using E01_notMem_primeRadical_rat

/-- Sharpness witness for radical collapse over the non-`2`-primal ring
`Matrix (Fin 2) (Fin 2) ℚ`: `C E₀₁` is quasi-nilpotent in `(Matrix (Fin 2) (Fin 2) ℚ)[X]`, yet
lies outside both `Ring.jacobson (Matrix (Fin 2) (Fin 2) ℚ)[X]` and
`Ring.primeRadical (Matrix (Fin 2) (Fin 2) ℚ)[X]`. -/
theorem C_E01_isQuasinilpotent_notMem_jacobson_rat :
    let p : (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] := C (_root_.Matrix.single 0 1 1)
    PaperLib.Ring.IsQuasinilpotent p ∧
      p ∉ _root_.Ring.jacobson (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] ∧
      p ∉ _root_.Ring.primeRadical (_root_.Matrix (Fin 2) (Fin 2) ℚ)[X] := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · refine PaperLib.Ring.isQuasinilpotent_of_isNilpotent ⟨2, ?_⟩
    rw [← C_pow]
    simpa [p, matE01] using congrArg C matE01_sq
  · intro hmem
    apply PaperLib.Matrix.single_zero_one_notMem_jacobson_rat
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    have hu : IsUnit (1 + C y * p) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem (C y)
    simpa [p, constantCoeff_apply] using
      hu.map (constantCoeff (R := _root_.Matrix (Fin 2) (Fin 2) ℚ))
  · intro hmem
    exact E01_notMem_primeRadical_rat
      (by simpa [p] using PaperLib.Polynomial.mem_primeRadical_iff_forall_coeff.mp hmem 0)

end Matrix

end PaperLib
