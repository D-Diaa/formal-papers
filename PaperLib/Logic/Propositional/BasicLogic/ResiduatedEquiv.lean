module

public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Equational Characterizations of BL-Algebras and BL-Rings

This module develops two closely related pieces of algebraic fuzzy-logic infrastructure:

1. **Equational characterizations of prelinearity, divisibility, and BL-algebras inside integral
   commutative residuated lattices**: for a commutative residuated lattice `L`
   (`CommResiduatedLattice`) that is integral (`ResiduatedLattice.IsIntegral L`), we define
   `CommResiduatedLattice.IsPrelinear` and `CommResiduatedLattice.IsDivisible`, characterize
   prelinearity via `(x ⊓ y) ⇨ z = (x ⇨ z) ⊔ (y ⇨ z)` and via
   `x ⊓ y ≤ z → (x ⇨ z) ⊔ (y ⇨ z) = 1`, characterize divisibility via
   `x * (x ⇨ y) ≤ z → x ⊓ y ≤ z`, and prove the single-identity characterization of BL-algebras
   `(x * (x ⇨ y)) ⇨ z = (x ⇨ z) ⊔ (y ⇨ z)` alongside the bridge to `BLAlgebra` and the Chang
   MV-algebra criterion `(x ⇨ y) ⇨ y = (y ⇨ x) ⇨ x`.
2. **Residuated ideal lattices and BL-rings**: over any commutative semiring `R`, the complete
   lattice `Ideal R` equipped with ideal multiplication and ideal quotient `I ⇨ J := J.colon I`
   forms a bounded integral `CommResiduatedLattice`. We define `IsBLRing R` as prelinearity plus
   divisibility of `Ideal R`, establish the single-identity ideal-colon characterization
   `K.colon (I * J.colon I) = K.colon I ⊔ K.colon J`, prove closure under surjective homomorphisms,
   quotients, ring isomorphisms, binary products, and finite indexed products, prove that every
   principal ideal domain is a BL-ring whose ideal lattice is not an MV-algebra whenever it is not
   a field, and exhibit concrete separation witnesses (`ℤ` as a BL-ring and `ℤ[X]` as a
   non-BL-ring).

## Main declarations

- `CommResiduatedLattice.IsPrelinear`, `CommResiduatedLattice.IsDivisible`,
  `CommResiduatedLattice.isPrelinear_iff_inf_himp_eq_sup`,
  `CommResiduatedLattice.isPrelinear_iff_forall_inf_le`,
  `CommResiduatedLattice.isDivisible_iff_forall_mul_himp_le`,
  `CommResiduatedLattice.isPrelinear_and_isDivisible_tfae`,
  `CommResiduatedLattice.isPrelinear_and_isDivisible_iff_mul_himp_himp_eq_sup`,
  `CommResiduatedLattice.toBLAlgebra`, `CommResiduatedLattice.toMVAlgebraOfHimpHimpComm`,
  `CommResiduatedLattice.isPrelinear_and_isDivisible_of_himp_himp_comm`,
  `BLAlgebra.mul_resid_resid_eq_sup`, `BLAlgebra.isMVAlgebra_iff_resid_resid_comm`.
- `Ideal.instHImp`, `Ideal.instCommResiduatedLattice`, `Ideal.isIntegral_commResiduatedLattice`,
  `IsBLRing`, `IsBLRing.toBLAlgebra`, `isBLRing_iff_colon_mul_colon`, `isBLRing_of_surjective`,
  `isBLRing_quotient`, `isBLRing_ringEquiv`, `isBLRing_prod`, `isBLRing_pi`,
  `isBLRing_of_isPrincipalIdealRing_of_isDomain`,
  `not_isMVAlgebra_ideal_of_isPrincipalIdealRing_of_isDomain`, `isBLRing_int`,
  `not_isMVAlgebra_ideal_int`, `not_isBLRing_int_polynomial`.
-/

public section

namespace PaperLib

section CommResiduatedLatticeBL

namespace CommResiduatedLattice

open _root_.CommResiduatedLattice

section Predicates

variable (L : Type*) [_root_.CommResiduatedLattice L]

/-- Prelinearity predicate on a commutative residuated lattice `L`:
`(x ⇨ y) ⊔ (y ⇨ x) = 1` for all `x, y ∈ L`. -/
@[expose]
def IsPrelinear : Prop := ∀ x y : L, (x ⇨ y) ⊔ (y ⇨ x) = 1

/-- Divisibility predicate on a commutative residuated lattice `L`:
`x * (x ⇨ y) = x ⊓ y` for all `x, y ∈ L`. -/
@[expose]
def IsDivisible : Prop := ∀ x y : L, x * (x ⇨ y) = x ⊓ y

variable {L}

/-- Definitional unfolding of `CommResiduatedLattice.IsPrelinear`. -/
@[grind =]
lemma isPrelinear_iff : IsPrelinear L ↔ ∀ x y : L, (x ⇨ y) ⊔ (y ⇨ x) = 1 := Iff.rfl

/-- Definitional unfolding of `CommResiduatedLattice.IsDivisible`. -/
@[grind =]
lemma isDivisible_iff : IsDivisible L ↔ ∀ x y : L, x * (x ⇨ y) = x ⊓ y := Iff.rfl

end Predicates

section IntegralCalculus

variable {L : Type*} [_root_.CommResiduatedLattice L]

/-- In an integral commutative residuated lattice, `1 ≤ x` if and only if `x = 1`. -/
lemma one_le_iff_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) {x : L} :
    1 ≤ x ↔ x = 1 :=
  ⟨fun h ↦ le_antisymm (hInt x) h, fun h ↦ h ▸ le_rfl⟩

/-- In an integral commutative residuated lattice, `x ⇨ y = 1` if and only if `x ≤ y`. -/
lemma himp_eq_one_iff_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) {x y : L} :
    (x ⇨ y) = 1 ↔ x ≤ y := by
  rw [← one_le_iff_of_isIntegral hInt, one_le_himp_iff]

/-- In an integral commutative residuated lattice, `x ⇨ x = 1`. -/
lemma himp_self_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) (x : L) :
    (x ⇨ x) = 1 :=
  (himp_eq_one_iff_of_isIntegral hInt).mpr le_rfl

/-- In an integral commutative residuated lattice, `x ⇨ 1 = 1`. -/
lemma himp_one_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) (x : L) :
    (x ⇨ 1) = 1 :=
  (himp_eq_one_iff_of_isIntegral hInt).mpr (hInt x)

/-- In an integral commutative residuated lattice, `x * y ≤ x`. -/
lemma mul_le_left_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) (x y : L) :
    x * y ≤ x :=
  (ResiduatedLattice.mul_le_mul_left (hInt y) x).trans_eq (mul_one x)

/-- In an integral commutative residuated lattice, `x * y ≤ y`. -/
lemma mul_le_right_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) (x y : L) :
    x * y ≤ y :=
  (ResiduatedLattice.mul_le_mul_right (hInt x) y).trans_eq (one_mul y)

/-- In an integral commutative residuated lattice, `x * (x ⇨ y) ≤ x ⊓ y`. -/
lemma mul_himp_le_inf_of_isIntegral (hInt : ResiduatedLattice.IsIntegral L) (x y : L) :
    x * (x ⇨ y) ≤ x ⊓ y :=
  le_inf (mul_le_left_of_isIntegral hInt x (x ⇨ y)) (mul_himp_le x y)

/-- Residuation is antitone in its first argument in any commutative residuated lattice. -/
lemma himp_anti_left {x y : L} (h : x ≤ y) (z : L) : (y ⇨ z) ≤ (x ⇨ z) :=
  mul_le_iff_le_himp.mp ((ResiduatedLattice.mul_le_mul_right h (y ⇨ z)).trans (mul_himp_le y z))

/-- Residuation is monotone in its second argument in any commutative residuated lattice. -/
lemma himp_mono_right (x : L) {y z : L} (h : y ≤ z) : (x ⇨ y) ≤ (x ⇨ z) :=
  mul_le_iff_le_himp.mp ((mul_himp_le x y).trans h)

/-- Currying law `(x * y) ⇨ z = x ⇨ (y ⇨ z)` in any commutative residuated lattice. -/
lemma himp_himp_eq_mul_himp (x y z : L) : (x ⇨ (y ⇨ z)) = ((x * y) ⇨ z) := by
  apply le_antisymm
  · rw [← mul_le_iff_le_himp, mul_comm x y, mul_assoc, mul_le_iff_le_himp, mul_le_iff_le_himp]
  · rw [← mul_le_iff_le_himp, ← mul_le_iff_le_himp, ← mul_assoc, mul_comm y x]
    exact mul_himp_le (x * y) z

/-- Exchange law `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)` in any commutative residuated lattice. -/
lemma himp_comm_left (x y z : L) : (x ⇨ (y ⇨ z)) = (y ⇨ (x ⇨ z)) := by
  rw [himp_himp_eq_mul_himp, mul_comm, ← himp_himp_eq_mul_himp]

/-- Residuation distributes over binary meets in its second argument:
`x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z)`. -/
lemma himp_inf (x y z : L) : (x ⇨ (y ⊓ z)) = (x ⇨ y) ⊓ (x ⇨ z) :=
  (ResiduatedLattice.gc_mul_ldiv x).u_inf

/-- Residuation sends binary joins in the first argument to meets:
`(x ⊔ y) ⇨ z = (x ⇨ z) ⊓ (y ⇨ z)`. -/
lemma sup_himp (x y z : L) : ((x ⊔ y) ⇨ z) = (x ⇨ z) ⊓ (y ⇨ z) := by
  apply le_antisymm
  · exact le_inf (himp_anti_left le_sup_left z) (himp_anti_left le_sup_right z)
  · rw [← mul_le_iff_le_himp, ResiduatedLattice.sup_mul]
    exact sup_le
      ((ResiduatedLattice.mul_le_mul_left inf_le_left x).trans (mul_himp_le x z))
      ((ResiduatedLattice.mul_le_mul_left inf_le_right y).trans (mul_himp_le y z))

/-- In any commutative residuated lattice, `(x ⇨ z) ⊔ (y ⇨ z) ≤ (x ⊓ y) ⇨ z`. -/
lemma himp_sup_himp_le_inf_himp (x y z : L) : (x ⇨ z) ⊔ (y ⇨ z) ≤ (x ⊓ y) ⇨ z :=
  sup_le (himp_anti_left inf_le_left z) (himp_anti_left inf_le_right z)

/-- In any commutative residuated lattice, `(t ⇨ x) ⊔ (t ⇨ y) ≤ t ⇨ (x ⊔ y)`. -/
lemma himp_sup_le_himp_sup (t x y : L) : (t ⇨ x) ⊔ (t ⇨ y) ≤ t ⇨ (x ⊔ y) :=
  sup_le (himp_mono_right t le_sup_left) (himp_mono_right t le_sup_right)

/-- In an integral commutative residuated lattice, prelinearity holds if and only if
`(x ⊓ y) ⇨ z = (x ⇨ z) ⊔ (y ⇨ z)` for all `x, y, z ∈ L`. -/
theorem isPrelinear_iff_inf_himp_eq_sup (hInt : ResiduatedLattice.IsIntegral L) :
    IsPrelinear L ↔ ∀ x y z : L, ((x ⊓ y) ⇨ z) = (x ⇨ z) ⊔ (y ⇨ z) := by
  constructor
  · intro hprel x y z
    apply le_antisymm _ (himp_sup_himp_le_inf_himp x y z)
    have h1 : ((x ⊓ y) ⇨ z) * (x ⇨ y) ≤ x ⇨ z := by
      rw [← mul_le_iff_le_himp]
      have hmul : x * (x ⇨ y) ≤ x ⊓ y := mul_himp_le_inf_of_isIntegral hInt x y
      calc
        x * (((x ⊓ y) ⇨ z) * (x ⇨ y)) = (x * (x ⇨ y)) * ((x ⊓ y) ⇨ z) := by
          rw [mul_comm ((x ⊓ y) ⇨ z), mul_assoc]
        _ ≤ (x ⊓ y) * ((x ⊓ y) ⇨ z) := ResiduatedLattice.mul_le_mul_right hmul _
        _ ≤ z := mul_himp_le (x ⊓ y) z
    have h2 : ((x ⊓ y) ⇨ z) * (y ⇨ x) ≤ y ⇨ z := by
      rw [inf_comm, ← mul_le_iff_le_himp]
      have hmul : y * (y ⇨ x) ≤ y ⊓ x := mul_himp_le_inf_of_isIntegral hInt y x
      calc
        y * (((y ⊓ x) ⇨ z) * (y ⇨ x)) = (y * (y ⇨ x)) * ((y ⊓ x) ⇨ z) := by
          rw [mul_comm ((y ⊓ x) ⇨ z), mul_assoc]
        _ ≤ (y ⊓ x) * ((y ⊓ x) ⇨ z) := ResiduatedLattice.mul_le_mul_right hmul _
        _ ≤ z := mul_himp_le (y ⊓ x) z
    calc
      ((x ⊓ y) ⇨ z) = ((x ⊓ y) ⇨ z) * 1 := (mul_one _).symm
      _ = ((x ⊓ y) ⇨ z) * ((x ⇨ y) ⊔ (y ⇨ x)) := by rw [hprel x y]
      _ = ((x ⊓ y) ⇨ z) * (x ⇨ y) ⊔ ((x ⊓ y) ⇨ z) * (y ⇨ x) := ResiduatedLattice.mul_sup _ _ _
      _ ≤ (x ⇨ z) ⊔ (y ⇨ z) := sup_le_sup h1 h2
  · intro h x y
    have hxy := h x y (x ⊓ y)
    rw [himp_self_of_isIntegral hInt, himp_inf, himp_inf, himp_self_of_isIntegral hInt,
      himp_self_of_isIntegral hInt, inf_eq_right.mpr (hInt (x ⇨ y)),
      inf_eq_left.mpr (hInt (y ⇨ x))] at hxy
    exact hxy.symm

/-- In an integral commutative residuated lattice, prelinearity holds if and only if
`x ⊓ y ≤ z` implies `(x ⇨ z) ⊔ (y ⇨ z) = 1` for all `x, y, z ∈ L`. -/
theorem isPrelinear_iff_forall_inf_le (hInt : ResiduatedLattice.IsIntegral L) :
    IsPrelinear L ↔ ∀ x y z : L, x ⊓ y ≤ z → (x ⇨ z) ⊔ (y ⇨ z) = 1 := by
  constructor
  · intro hprel x y z hle
    rw [← (isPrelinear_iff_inf_himp_eq_sup hInt).mp hprel x y z]
    exact (himp_eq_one_iff_of_isIntegral hInt).mpr hle
  · intro h x y
    have h1 := h x y (x ⊓ y) le_rfl
    rw [himp_inf, himp_inf, himp_self_of_isIntegral hInt, himp_self_of_isIntegral hInt,
      inf_eq_right.mpr (hInt (x ⇨ y)), inf_eq_left.mpr (hInt (y ⇨ x))] at h1
    exact h1

/-- In an integral commutative residuated lattice, divisibility holds if and only if
`x * (x ⇨ y) ≤ z` implies `x ⊓ y ≤ z` for all `x, y, z ∈ L`. -/
theorem isDivisible_iff_forall_mul_himp_le (hInt : ResiduatedLattice.IsIntegral L) :
    IsDivisible L ↔ ∀ x y z : L, x * (x ⇨ y) ≤ z → x ⊓ y ≤ z := by
  constructor
  · intro hdiv x y z hle
    rwa [← hdiv x y]
  · intro h x y
    exact le_antisymm (mul_himp_le_inf_of_isIntegral hInt x y) (h x y (x * (x ⇨ y)) le_rfl)

/-- Three-way characterization of integral commutative residuated lattices that are BL-algebras
(prelinear and divisible):
1. `IsPrelinear L ∧ IsDivisible L`,
2. `∀ x y z : L, x * (x ⇨ y) ≤ z → (x ⇨ z) ⊔ (y ⇨ z) = 1`,
3. `∀ x y z : L, ((x * (x ⇨ y)) ⇨ z) = (x ⇨ z) ⊔ (y ⇨ z)`. -/
theorem isPrelinear_and_isDivisible_tfae (hInt : ResiduatedLattice.IsIntegral L) :
    List.TFAE
      [ IsPrelinear L ∧ IsDivisible L,
        ∀ x y z : L, x * (x ⇨ y) ≤ z → (x ⇨ z) ⊔ (y ⇨ z) = 1,
        ∀ x y z : L, ((x * (x ⇨ y)) ⇨ z) = (x ⇨ z) ⊔ (y ⇨ z) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨hprel, hdiv⟩ x y z hle
    have hinf : x ⊓ y ≤ z := (isDivisible_iff_forall_mul_himp_le hInt).mp hdiv x y z hle
    exact (isPrelinear_iff_forall_inf_le hInt).mp hprel x y z hinf
  tfae_have 2 → 1 := by
    intro h
    constructor
    · rw [isPrelinear_iff_forall_inf_le hInt]
      intro x y z hle
      exact h x y z ((mul_himp_le_inf_of_isIntegral hInt x y).trans hle)
    · rw [isDivisible_iff_forall_mul_himp_le hInt]
      intro x y z hle
      have h1 : (x ⇨ z) ⊔ (y ⇨ z) = 1 := h x y z hle
      have h2 : 1 ≤ (x ⊓ y) ⇨ z := h1 ▸ himp_sup_himp_le_inf_himp x y z
      exact one_le_himp_iff.mp h2
  tfae_have 3 → 2 := by
    intro h x y z hle
    rw [← h x y z]
    exact (himp_eq_one_iff_of_isIntegral hInt).mpr hle
  tfae_have 2 → 3 := by
    intro h x y z
    set t := (x * (x ⇨ y)) ⇨ z
    have hle : x * (x ⇨ y) ≤ t ⇨ z := by
      rw [← himp_eq_one_iff_of_isIntegral hInt, himp_comm_left]
      exact himp_self_of_isIntegral hInt t
    have h1 : (x ⇨ (t ⇨ z)) ⊔ (y ⇨ (t ⇨ z)) = 1 := h x y (t ⇨ z) hle
    rw [himp_comm_left x t z, himp_comm_left y t z] at h1
    have ht_le : t ≤ (x ⇨ z) ⊔ (y ⇨ z) :=
      one_le_himp_iff.mp (h1 ▸ himp_sup_le_himp_sup t (x ⇨ z) (y ⇨ z))
    have hle_t : (x ⇨ z) ⊔ (y ⇨ z) ≤ t :=
      (himp_sup_himp_le_inf_himp x y z).trans
        (himp_anti_left (mul_himp_le_inf_of_isIntegral hInt x y) z)
    exact le_antisymm ht_le hle_t
  tfae_finish

/-- Single-identity characterization of BL-algebras among integral commutative residuated lattices:
`L` is prelinear and divisible if and only if
`(x * (x ⇨ y)) ⇨ z = (x ⇨ z) ⊔ (y ⇨ z)` for all `x, y, z ∈ L`. -/
theorem isPrelinear_and_isDivisible_iff_mul_himp_himp_eq_sup
    (hInt : ResiduatedLattice.IsIntegral L) :
    (IsPrelinear L ∧ IsDivisible L) ↔
      ∀ x y z : L, ((x * (x ⇨ y)) ⇨ z) = (x ⇨ z) ⊔ (y ⇨ z) :=
  (isPrelinear_and_isDivisible_tfae hInt).out 1 3

/-- Construct a `BLAlgebra` structure from a bounded commutative residuated lattice with
`0 = ⊥`, `1 = ⊤`, prelinearity, and divisibility. -/
@[expose, instance_reducible]
def toBLAlgebra [BoundedOrder L] [Zero L] (hzero : (0 : L) = ⊥) (hone : (1 : L) = ⊤)
    (hprel : IsPrelinear L) (hdiv : IsDivisible L) : BLAlgebra L where
  zero_eq_bot := hzero
  one_eq_top := hone
  resid := (· ⇨ ·)
  le_resid_iff a b c := by rw [← mul_le_iff_le_himp, mul_comm]
  inf_eq_mul_resid a b := (hdiv a b).symm
  resid_sup_resid := hprel

/-- In `CommResiduatedLattice.toBLAlgebra`, residuation coincides with `⇨`. -/
@[simp, grind =]
lemma resid_toBLAlgebra [BoundedOrder L] [Zero L] (hzero : (0 : L) = ⊥) (hone : (1 : L) = ⊤)
    (hprel : IsPrelinear L) (hdiv : IsDivisible L) (x y : L) :
    @BLAlgebra.resid L (toBLAlgebra hzero hone hprel hdiv) x y = (x ⇨ y) := rfl

/-- Any integral commutative residuated lattice with bottom element `⊥` satisfying the Wajsberg
identity `(x ⇨ y) ⇨ y = (y ⇨ x) ⇨ x` carries a canonical Chang `MVAlgebra` structure with
`mvAdd x y = (x ⇨ ⊥) ⇨ y`, `mvNeg x = x ⇨ ⊥`, and `mvZero = ⊥`. -/
@[expose, instance_reducible]
def toMVAlgebraOfHimpHimpComm [OrderBot L] (hInt : ResiduatedLattice.IsIntegral L)
    (hW : ∀ x y : L, ((x ⇨ y) ⇨ y) = ((y ⇨ x) ⇨ x)) : _root_.MVAlgebra L where
  mvAdd x y := (x ⇨ ⊥) ⇨ y
  mvNeg x := x ⇨ ⊥
  mvZero := ⊥
  mvNeg_neg x := by rw [hW x ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
  mvAdd_zero x := by rw [hW x ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
  mvAdd_comm x y := by
    have hny : ((y ⇨ ⊥) ⇨ ⊥) = y := by
      rw [hW y ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    have hnx : ((x ⇨ ⊥) ⇨ ⊥) = x := by
      rw [hW x ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    calc
      ((x ⇨ ⊥) ⇨ y) = ((x ⇨ ⊥) ⇨ ((y ⇨ ⊥) ⇨ ⊥)) := by rw [hny]
      _ = ((y ⇨ ⊥) ⇨ ((x ⇨ ⊥) ⇨ ⊥)) := himp_comm_left _ _ _
      _ = ((y ⇨ ⊥) ⇨ x) := by rw [hnx]
  mvAdd_assoc x y z := by
    have hcomm : ∀ a b : L, ((a ⇨ ⊥) ⇨ b) = ((b ⇨ ⊥) ⇨ a) := fun a b ↦ by
      have hnb : ((b ⇨ ⊥) ⇨ ⊥) = b := by
        rw [hW b ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
      have hna : ((a ⇨ ⊥) ⇨ ⊥) = a := by
        rw [hW a ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
      calc
        ((a ⇨ ⊥) ⇨ b) = ((a ⇨ ⊥) ⇨ ((b ⇨ ⊥) ⇨ ⊥)) := by rw [hnb]
        _ = ((b ⇨ ⊥) ⇨ ((a ⇨ ⊥) ⇨ ⊥)) := himp_comm_left _ _ _
        _ = ((b ⇨ ⊥) ⇨ a) := by rw [hna]
    calc
      ((((x ⇨ ⊥) ⇨ y) ⇨ ⊥) ⇨ z) = ((z ⇨ ⊥) ⇨ ((x ⇨ ⊥) ⇨ y)) := hcomm _ _
      _ = ((x ⇨ ⊥) ⇨ ((z ⇨ ⊥) ⇨ y)) := himp_comm_left _ _ _
      _ = ((x ⇨ ⊥) ⇨ ((y ⇨ ⊥) ⇨ z)) := by rw [hcomm z y]
  mvAdd_neg_zero x := by
    rw [(himp_eq_one_iff_of_isIntegral hInt).mpr le_rfl, himp_one_of_isIntegral hInt]
  lukasiewicz x y := by
    have hnx : ((x ⇨ ⊥) ⇨ ⊥) = x := by
      rw [hW x ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    have hny : ((y ⇨ ⊥) ⇨ ⊥) = y := by
      rw [hW y ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    have h1 : (((x ⇨ ⊥) ⇨ ⊥) ⇨ y) = (x ⇨ y) := by rw [hnx]
    have h2 : (((y ⇨ ⊥) ⇨ ⊥) ⇨ x) = (y ⇨ x) := by rw [hny]
    have h3 : ((((x ⇨ y) ⇨ ⊥) ⇨ ⊥) ⇨ y) = ((x ⇨ y) ⇨ y) := by
      rw [hW (x ⇨ y) ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    have h4 : ((((y ⇨ x) ⇨ ⊥) ⇨ ⊥) ⇨ x) = ((y ⇨ x) ⇨ x) := by
      rw [hW (y ⇨ x) ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
    change (((((x ⇨ ⊥) ⇨ ⊥) ⇨ y) ⇨ ⊥) ⇨ ⊥) ⇨ y = (((((y ⇨ ⊥) ⇨ ⊥) ⇨ x) ⇨ ⊥) ⇨ ⊥) ⇨ x
    rw [h1, h2, h3, h4, hW x y]

/-- Every integral commutative residuated lattice with bottom element satisfying
`(x ⇨ y) ⇨ y = (y ⇨ x) ⇨ x` is automatically prelinear and divisible. -/
theorem isPrelinear_and_isDivisible_of_himp_himp_comm [OrderBot L]
    (hInt : ResiduatedLattice.IsIntegral L) (hW : ∀ x y : L, ((x ⇨ y) ⇨ y) = ((y ⇨ x) ⇨ x)) :
    IsPrelinear L ∧ IsDivisible L := by
  let _ : _root_.MVAlgebra L := toMVAlgebraOfHimpHimpComm hInt hW
  have hone : (_root_.MVAlgebra.mvOne : L) = 1 :=
    (himp_eq_one_iff_of_isIntegral hInt).mpr le_rfl
  have himp : ∀ a b : L, _root_.MVAlgebra.mvImp a b = (a ⇨ b) := fun a b ↦ by
    rw [_root_.MVAlgebra.mvImp_def]
    change ((a ⇨ ⊥) ⇨ ⊥) ⇨ b = a ⇨ b
    rw [hW a ⊥, (himp_eq_one_iff_of_isIntegral hInt).mpr bot_le, one_himp]
  have hle : ∀ a b : L, _root_.MVAlgebra.mvLe a b ↔ a ≤ b := fun a b ↦ by
    rw [_root_.MVAlgebra.mvLe_iff_mvImp_eq_one, himp, hone, himp_eq_one_iff_of_isIntegral hInt]
  have hsup : ∀ a b : L, _root_.MVAlgebra.mvSup a b = a ⊔ b := fun a b ↦
    le_antisymm
      ((hle _ _).mp
        (_root_.MVAlgebra.mvSup_le ((hle _ _).mpr le_sup_left) ((hle _ _).mpr le_sup_right)))
      (sup_le ((hle _ _).mp (_root_.MVAlgebra.mvLe_mvSup_left a b))
        ((hle _ _).mp (_root_.MVAlgebra.mvLe_mvSup_right a b)))
  have hinf : ∀ a b : L, _root_.MVAlgebra.mvInf a b = a ⊓ b := fun a b ↦
    le_antisymm
      (le_inf ((hle _ _).mp (_root_.MVAlgebra.mvInf_le_left a b))
        ((hle _ _).mp (_root_.MVAlgebra.mvInf_le_right a b)))
      ((hle _ _).mp
        (_root_.MVAlgebra.le_mvInf ((hle _ _).mpr inf_le_left) ((hle _ _).mpr inf_le_right)))
  have hmul : ∀ a b : L, _root_.MVAlgebra.mvMul a b = a * b := fun a b ↦ by
    apply le_antisymm
    · rw [← hle, _root_.MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp, hle, himp]
      exact le_himp_mul a b
    · rw [mul_le_iff_le_himp, ← himp, ← hle, ← _root_.MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp]
      exact _root_.MVAlgebra.mvLe_refl _
  constructor
  · intro x y
    rw [← himp, ← himp, ← hsup, ← hone]
    exact MVAlgebra.mvSup_mvImp_mvImp x y
  · intro x y
    rw [← himp, ← hmul, ← hinf]
    exact (_root_.MVAlgebra.mvInf_eq_mvMul_mvImp x y).symm

end IntegralCalculus

end CommResiduatedLattice

section BLAlgebraSpecialization

open scoped BLAlgebra

variable {L : Type*} [BLAlgebra L]

/-- The commutative residuated lattice `BLAlgebra.toCommResiduatedLattice L` is integral. -/
lemma BLAlgebra.isIntegral_toCommResiduatedLattice :
    @ResiduatedLattice.IsIntegral L
      (BLAlgebra.toCommResiduatedLattice L).toResiduatedLattice.toResiduatedLatticeOps :=
  fun x ↦ BLAlgebra.le_one x

/-- The commutative residuated lattice `BLAlgebra.toCommResiduatedLattice L` is prelinear. -/
lemma BLAlgebra.isPrelinear_toCommResiduatedLattice :
    @CommResiduatedLattice.IsPrelinear L (BLAlgebra.toCommResiduatedLattice L) :=
  BLAlgebra.resid_sup_resid

/-- The commutative residuated lattice `BLAlgebra.toCommResiduatedLattice L` is divisible. -/
lemma BLAlgebra.isDivisible_toCommResiduatedLattice :
    @CommResiduatedLattice.IsDivisible L (BLAlgebra.toCommResiduatedLattice L) :=
  fun x y ↦ (BLAlgebra.inf_eq_mul_resid x y).symm

/-- Every BL-algebra satisfies the single identity `(x * (x ↠ y)) ↠ z = (x ↠ z) ⊔ (y ↠ z)`. -/
theorem BLAlgebra.mul_resid_resid_eq_sup (x y z : L) :
    ((x * (x ↠ y)) ↠ z) = (x ↠ z) ⊔ (y ↠ z) := by
  let _ : _root_.CommResiduatedLattice L := BLAlgebra.toCommResiduatedLattice L
  exact ((CommResiduatedLattice.isPrelinear_and_isDivisible_iff_mul_himp_himp_eq_sup
    BLAlgebra.isIntegral_toCommResiduatedLattice).mp
      ⟨BLAlgebra.isPrelinear_toCommResiduatedLattice,
        BLAlgebra.isDivisible_toCommResiduatedLattice⟩) x y z

/-- A BL-algebra `L` is an MV-algebra (`BLAlgebra.IsMVAlgebra L`) if and only if
`(x ↠ y) ↠ y = (y ↠ x) ↠ x` for all `x, y ∈ L`. -/
theorem BLAlgebra.isMVAlgebra_iff_resid_resid_comm :
    BLAlgebra.IsMVAlgebra L ↔ ∀ x y : L, ((x ↠ y) ↠ y) = ((y ↠ x) ↠ x) := by
  constructor
  · intro h x y
    rw [h.resid_resid_eq_sup, h.resid_resid_eq_sup, sup_comm]
  · intro h x
    have h0 := h x 0
    rw [BLAlgebra.zero_resid, BLAlgebra.one_resid] at h0
    exact h0

end BLAlgebraSpecialization

end CommResiduatedLatticeBL

section IdealResiduatedLatticeAndBLRings

namespace Ideal

variable {R : Type*} [CommSemiring R]

/-- Residual implication on `Ideal R` given by the ideal quotient `I ⇨ J := J.colon (I : Set R)`. -/
scoped instance instHImp : HImp (_root_.Ideal R) where
  himp I J := J.colon (I : Set R)

/-- Definitional unfolding of `I ⇨ J` on `Ideal R` as `J.colon (I : Set R)`. -/
@[scoped simp, scoped grind =]
lemma himp_eq_colon (I J : _root_.Ideal R) : (I ⇨ J) = J.colon (I : Set R) := rfl

/-- Over any commutative semiring `R`, `Ideal R` forms a commutative residuated lattice with
ideal multiplication and ideal quotient `I ⇨ J = (J : I)`. -/
instance instCommResiduatedLattice : _root_.CommResiduatedLattice (_root_.Ideal R) where
  himp I J := J.colon (I : Set R)
  mul_le_iff_le_himp {I J K} := by
    rw [_root_.Ideal.le_colon_set_iff, _root_.Ideal.mul_comm]

/-- The residuated lattice `Ideal R` is integral (every ideal lies below `1 = ⊤`). -/
theorem isIntegral_commResiduatedLattice : ResiduatedLattice.IsIntegral (_root_.Ideal R) :=
  fun _ ↦ le_top.trans_eq _root_.Ideal.one_eq_top.symm

end Ideal

/-- A commutative semiring `R` is a *BL-ring* if its residuated lattice of ideals `Ideal R`
satisfies prelinearity and divisibility (equivalently, forms a BL-algebra). -/
@[expose]
def IsBLRing (R : Type*) [CommSemiring R] : Prop :=
  CommResiduatedLattice.IsPrelinear (_root_.Ideal R) ∧
    CommResiduatedLattice.IsDivisible (_root_.Ideal R)

/-- Definitional unfolding of `IsBLRing R`. -/
@[grind =]
lemma isBLRing_iff {R : Type*} [CommSemiring R] :
    IsBLRing R ↔
      (∀ I J : _root_.Ideal R, J.colon (I : Set R) ⊔ I.colon (J : Set R) = ⊤) ∧
        (∀ I J : _root_.Ideal R, I * J.colon (I : Set R) = I ⊓ J) := by
  simp only [IsBLRing, CommResiduatedLattice.isPrelinear_iff, CommResiduatedLattice.isDivisible_iff,
    Ideal.himp_eq_colon, _root_.Ideal.one_eq_top]

/-- The ideal lattice `Ideal R` of a BL-ring `R` carries a canonical `BLAlgebra` structure. -/
@[expose, instance_reducible]
def IsBLRing.toBLAlgebra {R : Type*} [CommSemiring R] (h : IsBLRing R) :
    BLAlgebra (_root_.Ideal R) :=
  CommResiduatedLattice.toBLAlgebra _root_.Ideal.zero_eq_bot _root_.Ideal.one_eq_top h.1 h.2

/-- In `IsBLRing.toBLAlgebra`, residuation coincides with `J.colon (I : Set R)`. -/
@[grind =]
lemma IsBLRing.resid_toBLAlgebra {R : Type*} [CommSemiring R] (h : IsBLRing R)
    (I J : _root_.Ideal R) :
    @BLAlgebra.resid (_root_.Ideal R) h.toBLAlgebra I J = J.colon (I : Set R) := rfl

/-- In `IsBLRing.toBLAlgebra`, residual negation `neg I` coincides with the annihilator
`⊥.colon (I : Set R) = I.annihilator`. -/
@[simp, grind =]
lemma IsBLRing.neg_toBLAlgebra {R : Type*} [CommSemiring R] (h : IsBLRing R)
    (I : _root_.Ideal R) :
    @BLAlgebra.neg (_root_.Ideal R) h.toBLAlgebra I = I.annihilator := by
  let _ : BLAlgebra (_root_.Ideal R) := h.toBLAlgebra
  rw [BLAlgebra.neg_def, IsBLRing.resid_toBLAlgebra, _root_.Ideal.zero_eq_bot, Submodule.bot_colon]

/-- Single-identity ideal-colon characterization of BL-rings: a commutative semiring `R` is a
BL-ring if and only if `K.colon (I * J.colon I) = K.colon I ⊔ K.colon J` for all ideals
`I, J, K` of `R`. -/
theorem isBLRing_iff_colon_mul_colon {R : Type*} [CommSemiring R] :
    IsBLRing R ↔
      ∀ I J K : _root_.Ideal R,
        K.colon ((I * J.colon (I : Set R) : _root_.Ideal R) : Set R) =
          K.colon (I : Set R) ⊔ K.colon (J : Set R) := by
  simpa only [IsBLRing, Ideal.himp_eq_colon] using
    CommResiduatedLattice.isPrelinear_and_isDivisible_iff_mul_himp_himp_eq_sup
      (Ideal.isIntegral_commResiduatedLattice (R := R))

section ClosureProperties

private lemma comap_colon_of_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I J : Ideal S) :
    (J.colon (I : Set S)).comap f = (J.comap f).colon ((I.comap f : Ideal R) : Set R) := by
  ext r
  simp only [Ideal.mem_comap, Ideal.mem_colon_set_iff]
  constructor
  · intro hr x hx
    rw [map_mul]
    exact hr (f x) hx
  · intro hr s hs
    obtain ⟨x, rfl⟩ := hf s
    rw [← map_mul]
    exact hr x hs

private lemma comap_mul_of_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I J : Ideal S) :
    Ideal.map f (I.comap f * J.comap f) = I * J := by
  rw [Ideal.map_mul, Ideal.map_comap_of_surjective f hf, Ideal.map_comap_of_surjective f hf]

/-- Homomorphic images of BL-rings are BL-rings: if `f : R →+* S` is a surjective ring
homomorphism and `R` is a BL-ring, then `S` is a BL-ring. -/
theorem isBLRing_of_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hR : IsBLRing R) : IsBLRing S := by
  rw [isBLRing_iff] at hR ⊢
  constructor
  · intro I J
    have hprel := hR.1 (I.comap f) (J.comap f)
    rw [← comap_colon_of_surjective f hf I J, ← comap_colon_of_surjective f hf J I] at hprel
    have hmap := congrArg (Ideal.map f) hprel
    rw [Ideal.map_sup, Ideal.map_comap_of_surjective f hf, Ideal.map_comap_of_surjective f hf,
      Ideal.map_top f] at hmap
    exact hmap
  · intro I J
    have hdiv := hR.2 (I.comap f) (J.comap f)
    rw [← comap_colon_of_surjective f hf I J, ← Ideal.comap_inf] at hdiv
    have hmap := congrArg (Ideal.map f) hdiv
    rw [comap_mul_of_surjective f hf, Ideal.map_comap_of_surjective f hf] at hmap
    exact hmap

/-- Every quotient ring `R ⧸ I` of a BL-ring `R` is a BL-ring. -/
theorem isBLRing_quotient {R : Type*} [CommRing R] (I : Ideal R) (hR : IsBLRing R) :
    IsBLRing (R ⧸ I) :=
  isBLRing_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective hR

/-- Being a BL-ring is preserved by ring isomorphisms. -/
theorem isBLRing_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsBLRing R ↔ IsBLRing S :=
  ⟨isBLRing_of_surjective e.toRingHom e.surjective,
    isBLRing_of_surjective e.symm.toRingHom e.symm.surjective⟩

private lemma idealProd_colon {R S : Type*} [CommRing R] [CommRing S]
    (I₁ J₁ : Ideal R) (I₂ J₂ : Ideal S) :
    (Ideal.prod J₁ J₂).colon ((Ideal.prod I₁ I₂ : Ideal (R × S)) : Set (R × S)) =
      Ideal.prod (J₁.colon (I₁ : Set R)) (J₂.colon (I₂ : Set S)) := by
  ext ⟨r, s⟩
  simp only [Ideal.mem_colon_set_iff, Ideal.mem_prod, Prod.forall, Prod.mk_mul_mk]
  constructor
  · intro h
    exact ⟨fun a ha ↦ (h a 0 ⟨ha, I₂.zero_mem⟩).1, fun b hb ↦ (h 0 b ⟨I₁.zero_mem, hb⟩).2⟩
  · rintro ⟨h1, h2⟩ a b ⟨ha, hb⟩
    exact ⟨h1 a ha, h2 b hb⟩

private lemma idealProd_mul {R S : Type*} [CommRing R] [CommRing S]
    (I₁ J₁ : Ideal R) (I₂ J₂ : Ideal S) :
    Ideal.prod I₁ I₂ * Ideal.prod J₁ J₂ = Ideal.prod (I₁ * J₁) (I₂ * J₂) := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩
    exact ⟨Ideal.mul_mem_mul ha₁ hb₁, Ideal.mul_mem_mul ha₂ hb₂⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x ∈ I₁ * J₁ at hx
    change y ∈ I₂ * J₂ at hy
    have hsplit : (x, y) = (x, (0 : S)) + ((0 : R), y) := by ext <;> simp
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mul_induction_on hx (C := fun r ↦ (r, (0 : S)) ∈ Ideal.prod I₁ I₂ *
          Ideal.prod J₁ J₂) ?_ ?_
      · intro a ha b hb
        have hmul : (a * b, (0 : S)) = (a, 0) * (b, 0) := by ext <;> simp
        rw [hmul]
        exact Ideal.mul_mem_mul (by simp [ha]) (by simp [hb])
      · intro x₁ x₂ hx₁ hx₂
        have hadd : (x₁ + x₂, (0 : S)) = (x₁, 0) + (x₂, 0) := by ext <;> simp
        rw [hadd]
        exact Submodule.add_mem _ hx₁ hx₂
    · refine Submodule.mul_induction_on hy (C := fun s ↦ ((0 : R), s) ∈ Ideal.prod I₁ I₂ *
          Ideal.prod J₁ J₂) ?_ ?_
      · intro a ha b hb
        have hmul : ((0 : R), a * b) = (0, a) * (0, b) := by ext <;> simp
        rw [hmul]
        exact Ideal.mul_mem_mul (by simp [ha]) (by simp [hb])
      · intro y₁ y₂ hy₁ hy₂
        have hadd : ((0 : R), y₁ + y₂) = (0, y₁) + (0, y₂) := by ext <;> simp
        rw [hadd]
        exact Submodule.add_mem _ hy₁ hy₂

private lemma idealProd_sup {R S : Type*} [CommRing R] [CommRing S]
    (I₁ J₁ : Ideal R) (I₂ J₂ : Ideal S) :
    Ideal.prod I₁ I₂ ⊔ Ideal.prod J₁ J₂ = Ideal.prod (I₁ ⊔ J₁) (I₂ ⊔ J₂) := by
  ext ⟨r, s⟩
  simp only [Ideal.mem_prod, Submodule.mem_sup]
  constructor
  · rintro ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hEq⟩
    cases hEq
    exact ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
    exact ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩

private lemma idealProd_inf {R S : Type*} [CommRing R] [CommRing S]
    (I₁ J₁ : Ideal R) (I₂ J₂ : Ideal S) :
    Ideal.prod I₁ I₂ ⊓ Ideal.prod J₁ J₂ = Ideal.prod (I₁ ⊓ J₁) (I₂ ⊓ J₂) := by
  ext ⟨r, s⟩
  simp only [Submodule.mem_inf, Ideal.mem_prod]
  tauto

/-- Binary direct products of BL-rings are BL-rings. -/
theorem isBLRing_prod {R S : Type*} [CommRing R] [CommRing S] (hR : IsBLRing R) (hS : IsBLRing S) :
    IsBLRing (R × S) := by
  rw [isBLRing_iff] at hR hS ⊢
  constructor
  · intro I J
    rw [Ideal.ideal_prod_eq I, Ideal.ideal_prod_eq J, idealProd_colon, idealProd_colon,
      idealProd_sup, hR.1, hS.1, Ideal.prod_top_top]
  · intro I J
    rw [Ideal.ideal_prod_eq I, Ideal.ideal_prod_eq J, idealProd_colon, idealProd_mul,
      idealProd_inf, hR.2, hS.2]

/-- The zero (subsingleton) commutative ring is a BL-ring. -/
theorem isBLRing_of_subsingleton {R : Type*} [CommSemiring R] [Subsingleton R] : IsBLRing R := by
  rw [isBLRing_iff]
  exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Finite indexed direct products of BL-rings are BL-rings. -/
theorem isBLRing_pi {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (h : ∀ i, IsBLRing (R i)) : IsBLRing (∀ i, R i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ (s : Finset ι), IsBLRing (∀ i : s, R i) by
    have e : (∀ i : (Finset.univ : Finset ι), R i) ≃+* (∀ i, R i) :=
      { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        invFun := fun f i ↦ f i.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact (isBLRing_ringEquiv e).mp (this Finset.univ)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact isBLRing_of_subsingleton
  | @insert a s ha ih =>
    have e : (R a × (∀ i : s, R i)) ≃+* (∀ i : (insert a s : Finset ι), R i) :=
      { toFun := fun p i ↦
          if hia : i.1 = a then Eq.ndrec p.1 hia.symm
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        invFun := fun f ↦
          (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨x, f⟩ ↦ by
          ext
          · simp
          · rename_i i
            have hne : i.1 ≠ a := fun heq ↦ ha (heq ▸ i.2)
            simp [hne]
        right_inv := fun f ↦ by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        map_mul' := fun p q ↦ by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        map_add' := fun p q ↦ by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia] }
    exact (isBLRing_ringEquiv e).mp (isBLRing_prod (h a) ih)

end ClosureProperties

section PrincipalIdealDomainBLRing

private lemma exists_span_singleton {R : Type*} [CommRing R] [IsPrincipalIdealRing R]
    (I : Ideal R) : ∃ a : R, I = Ideal.span {a} := by
  have _ := IsPrincipalIdealRing.principal I
  exact ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private lemma colon_span_singleton_of_isPrincipalIdealRing (a b : R) (ha : a ≠ 0) :
    ∃ a₁ b₁ d : R, d ≠ 0 ∧ a = a₁ * d ∧ b = b₁ * d ∧
      Ideal.span {a₁} ⊔ Ideal.span {b₁} = ⊤ ∧
      (Ideal.span {b}).colon ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {b₁} := by
  obtain ⟨d, hd⟩ := exists_span_singleton (Ideal.span {a} ⊔ Ideal.span {b})
  have had : d ∣ a := Ideal.span_singleton_le_span_singleton.mp (hd ▸ le_sup_left)
  have hbd : d ∣ b := Ideal.span_singleton_le_span_singleton.mp (hd ▸ le_sup_right)
  obtain ⟨a₁, ha₁⟩ := had
  obtain ⟨b₁, hb₁⟩ := hbd
  have ha₁' : a = a₁ * d := by rw [ha₁, mul_comm]
  have hb₁' : b = b₁ * d := by rw [hb₁, mul_comm]
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha₁'
    exact ha ha₁'
  have hmem_d : d ∈ Ideal.span {a} ⊔ Ideal.span {b} := by
    rw [hd]
    exact Ideal.subset_span rfl
  rw [Submodule.mem_sup] at hmem_d
  obtain ⟨u, hu, v, hv, huv⟩ := hmem_d
  rw [Ideal.mem_span_singleton] at hu hv
  obtain ⟨α, rfl⟩ := hu
  obtain ⟨β, rfl⟩ := hv
  have hbezout : a₁ * α + b₁ * β = 1 := by
    apply mul_right_cancel₀ hd0
    calc
      (a₁ * α + b₁ * β) * d = (a₁ * d) * α + (b₁ * d) * β := by ring
      _ = a * α + b * β := by rw [← ha₁', ← hb₁']
      _ = d := huv
      _ = 1 * d := (one_mul d).symm
  have hcop : Ideal.span {a₁} ⊔ Ideal.span {b₁} = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hbezout, Submodule.mem_sup]
    exact ⟨a₁ * α, Ideal.mem_span_singleton.mpr ⟨α, rfl⟩,
      b₁ * β, Ideal.mem_span_singleton.mpr ⟨β, rfl⟩, rfl⟩
  have hcolon : (Ideal.span {b}).colon ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {b₁} := by
    ext x
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hx : a₁ * x = b₁ * k := by
        apply mul_right_cancel₀ hd0
        calc
          a₁ * x * d = x * (a₁ * d) := by ring
          _ = x * a := by rw [← ha₁']
          _ = b * k := hk
          _ = b₁ * d * k := by rw [hb₁']
          _ = b₁ * k * d := by ring
      refine ⟨α * k + β * x, ?_⟩
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * (a₁ * α + b₁ * β) := by rw [← hbezout]
        _ = (a₁ * x) * α + b₁ * (β * x) := by ring
        _ = (b₁ * k) * α + b₁ * (β * x) := by rw [hx]
        _ = b₁ * (α * k + β * x) := by ring
    · rintro ⟨c, rfl⟩
      refine ⟨a₁ * c, ?_⟩
      rw [ha₁', hb₁']
      ring
  exact ⟨a₁, b₁, d, hd0, ha₁', hb₁', hcop, hcolon⟩

/-- Every principal ideal domain is a BL-ring. -/
theorem isBLRing_of_isPrincipalIdealRing_of_isDomain : IsBLRing R := by
  rw [isBLRing_iff]
  constructor
  · intro I J
    by_cases hI : I = ⊥
    · subst hI
      rw [Submodule.colon_bot, top_sup_eq]
    · by_cases hJ : J = ⊥
      · subst hJ
        rw [Submodule.colon_bot, sup_top_eq]
      · obtain ⟨a, rfl⟩ := exists_span_singleton I
        obtain ⟨b, rfl⟩ := exists_span_singleton J
        have ha : a ≠ 0 := by
          intro h0; subst h0; exact hI (by simp)
        obtain ⟨a₁, b₁, d, hd0, ha₁, hb₁, hcop, hcol1⟩ :=
          colon_span_singleton_of_isPrincipalIdealRing a b ha
        have hcol2 :
            (Ideal.span {a}).colon ((Ideal.span {b} : Ideal R) : Set R) = Ideal.span {a₁} := by
          ext x
          rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
          constructor
          · rintro ⟨k, hk⟩
            have hx : b₁ * x = a₁ * k := by
              apply mul_right_cancel₀ hd0
              calc
                b₁ * x * d = x * (b₁ * d) := by ring
                _ = x * b := by rw [← hb₁]
                _ = a * k := hk
                _ = a₁ * d * k := by rw [ha₁]
                _ = a₁ * k * d := by ring
            have h1 : (1 : R) ∈ Ideal.span {a₁} ⊔ Ideal.span {b₁} := hcop ▸ Submodule.mem_top
            rw [Submodule.mem_sup] at h1
            obtain ⟨u, hu, v, hv, huv⟩ := h1
            rw [Ideal.mem_span_singleton] at hu hv
            obtain ⟨α, rfl⟩ := hu
            obtain ⟨β, rfl⟩ := hv
            refine ⟨α * x + β * k, ?_⟩
            calc
              x = x * 1 := (mul_one x).symm
              _ = x * (a₁ * α + b₁ * β) := by rw [huv]
              _ = a₁ * (α * x) + (b₁ * x) * β := by ring
              _ = a₁ * (α * x) + (a₁ * k) * β := by rw [hx]
              _ = a₁ * (α * x + β * k) := by ring
          · rintro ⟨c, rfl⟩
            refine ⟨b₁ * c, ?_⟩
            rw [ha₁, hb₁]
            ring
        rw [hcol1, hcol2, sup_comm, hcop]
  · intro I J
    by_cases hI : I = ⊥
    · subst hI
      rw [Ideal.bot_mul, bot_inf_eq]
    · by_cases hJ : J = ⊥
      · subst hJ
        have hann : (⊥ : Ideal R).colon (I : Set R) = ⊥ := by
          ext x
          rw [Ideal.mem_colon_set_iff, Ideal.mem_bot]
          constructor
          · intro hx
            obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
            exact (mul_eq_zero.mp (Ideal.mem_bot.mp (hx a haI))).resolve_right ha0
          · rintro rfl y _
            simp
        rw [hann, Ideal.mul_bot, inf_bot_eq]
      · obtain ⟨a, rfl⟩ := exists_span_singleton I
        obtain ⟨b, rfl⟩ := exists_span_singleton J
        have ha : a ≠ 0 := by
          intro h0; subst h0; exact hI (by simp)
        obtain ⟨a₁, b₁, d, hd0, ha₁, hb₁, hcop, hcol⟩ :=
          colon_span_singleton_of_isPrincipalIdealRing a b ha
        rw [hcol, Ideal.span_singleton_mul_span_singleton]
        apply le_antisymm
        · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_inf, Ideal.mem_span_singleton,
            Ideal.mem_span_singleton]
          exact ⟨⟨b₁, rfl⟩, ⟨a₁, by rw [ha₁, hb₁]; ring⟩⟩
        · intro x hx
          rw [Submodule.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
          obtain ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩ := hx
          have h1 : (1 : R) ∈ Ideal.span {a₁} ⊔ Ideal.span {b₁} := hcop ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at h1
          obtain ⟨p, hp, q, hq, hpq⟩ := h1
          rw [Ideal.mem_span_singleton] at hp hq
          obtain ⟨α, rfl⟩ := hp
          obtain ⟨β, rfl⟩ := hq
          have huv : a₁ * u = b₁ * v := by
            apply mul_right_cancel₀ hd0
            calc
              a₁ * u * d = a₁ * d * u := by ring
              _ = a * u := by rw [← ha₁]
              _ = b * v := hv
              _ = b₁ * d * v := by rw [hb₁]
              _ = b₁ * v * d := by ring
          rw [Ideal.mem_span_singleton]
          refine ⟨α * v + β * u, ?_⟩
          calc
            a * u = a * (u * 1) := by ring
            _ = a * (u * (a₁ * α + b₁ * β)) := by rw [hpq]
            _ = a * ((a₁ * u) * α + b₁ * (β * u)) := by ring
            _ = a * ((b₁ * v) * α + b₁ * (β * u)) := by rw [huv]
            _ = a * b₁ * (α * v + β * u) := by ring

/-- In any integral domain `R`, the annihilator of a nonzero ideal `I` is `⊥`. -/
theorem annihilator_eq_bot_of_ne_bot {D : Type*} [CommRing D] [IsDomain D] {I : Ideal D}
    (hI : I ≠ ⊥) : I.annihilator = ⊥ := by
  ext x
  rw [Submodule.mem_annihilator, Ideal.mem_bot]
  constructor
  · intro hx
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact (mul_eq_zero.mp (hx a haI)).resolve_right ha0
  · rintro rfl a _
    simp

/-- In any principal ideal domain `R` that is not a field (equivalently, possesses a proper nonzero
ideal), the BL-algebra `Ideal R` is not an MV-algebra. -/
theorem not_isMVAlgebra_ideal_of_isPrincipalIdealRing_of_isDomain
    (hproper : ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤) :
    ¬ @BLAlgebra.IsMVAlgebra (Ideal R)
        (isBLRing_of_isPrincipalIdealRing_of_isDomain (R := R)).toBLAlgebra := by
  let _ : BLAlgebra (Ideal R) := isBLRing_of_isPrincipalIdealRing_of_isDomain.toBLAlgebra
  intro hmv
  obtain ⟨I, hI0, hI1⟩ := hproper
  have hnegI : BLAlgebra.neg I = ⊥ := by
    rw [IsBLRing.neg_toBLAlgebra, annihilator_eq_bot_of_ne_bot hI0]
  have hnegneg : BLAlgebra.neg (BLAlgebra.neg I) = ⊤ := by
    rw [hnegI, IsBLRing.neg_toBLAlgebra, Submodule.annihilator_bot]
  exact hI1 ((hmv I).symm.trans hnegneg)

/-- In any principal ideal domain, `(I : (I : J)) = I ⊔ J` for all nonzero ideals `I, J`. -/
theorem colon_colon_eq_sup_of_isPrincipalIdealRing {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    I.colon ((I.colon (J : Set R) : Ideal R) : Set R) = I ⊔ J := by
  obtain ⟨a, rfl⟩ := exists_span_singleton I
  obtain ⟨b, rfl⟩ := exists_span_singleton J
  have ha : a ≠ 0 := fun h0 ↦ hI (by simp [h0])
  have hb : b ≠ 0 := fun h0 ↦ hJ (by simp [h0])
  obtain ⟨b₁, a₁, d, hd0, hb₁, ha₁, hcop, hcol⟩ :=
    colon_span_singleton_of_isPrincipalIdealRing b a hb
  have hsup : Ideal.span {a} ⊔ Ideal.span {b} = Ideal.span {d} := by
    apply le_antisymm
    · exact sup_le
        (Ideal.span_singleton_le_span_singleton.mpr ⟨a₁, by rw [ha₁, mul_comm]⟩)
        (Ideal.span_singleton_le_span_singleton.mpr ⟨b₁, by rw [hb₁, mul_comm]⟩)
    · have h1 : (1 : R) ∈ Ideal.span {b₁} ⊔ Ideal.span {a₁} := hcop ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, v, hv, huv⟩ := h1
      rw [Ideal.mem_span_singleton] at hu hv
      obtain ⟨α, rfl⟩ := hu
      obtain ⟨β, rfl⟩ := hv
      rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_sup]
      refine ⟨a * β, Ideal.mem_span_singleton.mpr ⟨β, rfl⟩,
        b * α, Ideal.mem_span_singleton.mpr ⟨α, rfl⟩, ?_⟩
      calc
        a * β + b * α = (a₁ * d) * β + (b₁ * d) * α := by rw [← ha₁, ← hb₁]
        _ = (b₁ * α + a₁ * β) * d := by ring
        _ = 1 * d := by rw [huv]
        _ = d := one_mul d
  rw [hcol, hsup]
  ext x
  rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  have ha₁0 : a₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha₁; exact ha ha₁
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_right_cancel₀ ha₁0
    calc
      x * a₁ = a * k := hk
      _ = d * k * a₁ := by rw [ha₁]; ring
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [ha₁]; ring⟩

end PrincipalIdealDomainBLRing

section SeparationWitnesses

/-- Positive witness: `ℤ` is a BL-ring. -/
theorem isBLRing_int : IsBLRing ℤ :=
  isBLRing_of_isPrincipalIdealRing_of_isDomain

/-- Positive separation witness: the ideal BL-algebra `Ideal ℤ` is not an MV-algebra. -/
theorem not_isMVAlgebra_ideal_int :
    ¬ @BLAlgebra.IsMVAlgebra (Ideal ℤ) isBLRing_int.toBLAlgebra := by
  refine not_isMVAlgebra_ideal_of_isPrincipalIdealRing_of_isDomain
    ⟨Ideal.span {(2 : ℤ)}, ?_, ?_⟩
  · intro h
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h2
    omega
  · intro h
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨k, hk⟩ := h1
    omega

/-- Negative witness: the polynomial ring `ℤ[X]` is not a BL-ring (prelinearity fails for
`Ideal.span {2}` and `Ideal.span {X}`). -/
theorem not_isBLRing_int_polynomial : ¬ IsBLRing (Polynomial ℤ) := by
  intro h
  rw [isBLRing_iff] at h
  have hprel := h.1 (Ideal.span {(2 : Polynomial ℤ)}) (Ideal.span {Polynomial.X})
  have h1 : (1 : Polynomial ℤ) ∈
      (Ideal.span {Polynomial.X}).colon ((Ideal.span {(2 : Polynomial ℤ)} : Ideal (Polynomial ℤ)) :
          Set (Polynomial ℤ)) ⊔
        (Ideal.span {(2 : Polynomial ℤ)}).colon
          ((Ideal.span {Polynomial.X} : Ideal (Polynomial ℤ)) : Set (Polynomial ℤ)) :=
    hprel ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨p, hp, q, hq, hpq⟩ := h1
  rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton] at hp hq
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have hp0 : p.coeff 0 = 0 := by
    have h0 := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) ha
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_mul_zero] at h0
    omega
  have hq0 : 2 ∣ q.coeff 0 := by
    have h1c := congrArg (fun f : Polynomial ℤ ↦ f.coeff 1) hb
    rw [Polynomial.coeff_mul_X, show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl,
      Polynomial.coeff_C_mul] at h1c
    exact ⟨b.coeff 1, h1c⟩
  have hsum := congrArg (fun f : Polynomial ℤ ↦ f.coeff 0) hpq
  rw [Polynomial.coeff_add, Polynomial.coeff_one] at hsum
  simp only [↓reduceIte] at hsum
  obtain ⟨k, hk⟩ := hq0
  omega

end SeparationWitnesses

end IdealResiduatedLatticeAndBLRings

end PaperLib
