module

public import PaperLib.Algebra.Semiring.DistribDegree.Basic
public import PaperLib.Algebra.Semiring.DistribDegree.ClayNearRing
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring

/-!
# Exact Distribution Degree Formulas on Cyclic Additive Groups

This module establishes generator rigidity and exact additive-order and greatest-common-divisor
formulas for distributive fiber sizes, distributive triple counts, and rational distribution degrees
when the underlying additive group is cyclic:

- Defect zsmul linearity (`PaperLib.DistribDegree.leftDistribDefectHom_zsmul`), single-generator
  left-distributivity criteria
  (`PaperLib.DistribDegree.leftDistribClass_iff_mem_leftDistribSubgroup_of_zmultiples`,
  `PaperLib.DistribDegree.leftDistribClass_iff_forall_generator_of_zmultiples`), and automatic
  two-sided distributivity when a multiplicative identity generates `(R, +)` additively
  (`PaperLib.DistribDegree.leftDistribClass_of_zmultiples_one`,
  `PaperLib.DistribDegree.distribOfZmultiplesOne`).
- Defect range identification (`PaperLib.DistribDegree.range_leftDistribDefectHom_eq_zmultiples`),
  Lagrange's identity
  `Nat.card (leftDistribFiber b c) * addOrderOf (leftDistribDefectHom b c g) = Nat.card R` on
  additively cyclic right-distributive groups
  (`PaperLib.DistribDegree.card_leftDistribFiber_mul_addOrderOf_eq_natCard`,
  `PaperLib.DistribDegree.card_leftDistribFiber_mul_addOrderOf_eq_card`), exact fiber-cardinality
  division on finite additively cyclic right-distributive groups
  (`PaperLib.DistribDegree.card_leftDistribFiber_eq_div_addOrderOf`), and two-variable
  order-reciprocal sum formulas for `leftDistribCount` and `leftDistribDegree`
  (`PaperLib.DistribDegree.leftDistribCount_eq_sum_div_addOrderOf`,
  `PaperLib.DistribDegree.leftDistribDegree_eq_sum_inv_addOrderOf`).
- Specialization to Clay coupling structures `ClayNearRing f` over `ZMod n` (`n ≠ 0`), expressing
  fiber cardinalities, `leftDistribCount`, and `leftDistribDegree` as sums of greatest common
  divisors (`PaperLib.DistribDegree.ClayNearRing.card_leftDistribFiber_zmod`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmod`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmod`), together with explicit evaluations
  at the non-left-distributive Clay map `ClayNearRing.zmodFourClayMap` (`52` triples and degree
  `13 / 16`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.DistribDegree.distribOfZmultiplesOne`: constructs a two-sided `Distrib R` structure
  when `1` generates `(R, +)` additively in an additive commutative group with a right-distributive
  `MulOneClass` structure.

## Main results

- `PaperLib.DistribDegree.leftDistribDefectHom_zsmul`: integer scalar linearity of
  `leftDistribDefectHom b c`.
- `PaperLib.DistribDegree.leftDistribClass_iff_mem_leftDistribSubgroup_of_zmultiples`,
  `PaperLib.DistribDegree.leftDistribClass_iff_forall_generator_of_zmultiples`: single-generator
  left-distributivity characterizations when `g` generates `(R, +)` additively.
- `PaperLib.DistribDegree.leftDistribClass_of_zmultiples_one`: automatic left distributivity when
  `1` generates `(R, +)` additively.
- `PaperLib.DistribDegree.range_leftDistribDefectHom_eq_zmultiples`,
  `PaperLib.DistribDegree.card_leftDistribFiber_mul_addOrderOf_eq_natCard`,
  `PaperLib.DistribDegree.card_leftDistribFiber_mul_addOrderOf_eq_card`,
  `PaperLib.DistribDegree.card_leftDistribFiber_eq_div_addOrderOf`: range, Lagrange product, and
  exact quotient formulas for `leftDistribFiber b c` on cyclic additive groups.
- `PaperLib.DistribDegree.leftDistribCount_eq_sum_div_addOrderOf`,
  `PaperLib.DistribDegree.leftDistribDegree_eq_sum_inv_addOrderOf`: order-reciprocal sum formulas
  for `leftDistribCount R` and `leftDistribDegree R`.
- `PaperLib.DistribDegree.ClayNearRing.card_leftDistribFiber_zmod`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmod`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmod`: greatest-common-divisor formulas on
  `ClayNearRing (f : ZMod n → ZMod n)`.
- `PaperLib.DistribDegree.ClayNearRing.leftDistribCount_zmodFourClayMap`,
  `PaperLib.DistribDegree.ClayNearRing.leftDistribDegree_zmodFourClayMap`: exact values `52` and
  `13 / 16` on `ClayNearRing zmodFourClayMap`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–5,
  Ch. II, Section 1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  2–3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

distributive triple, distribution degree, cyclic group, near-ring, Clay coupling, additive order
-/

public section

open DistribDegree
open DistribDegree.ClayNearRing (equiv equiv_apply addEquiv toClay ofClay toClay_ofClay
  ofClay_toClay ofClay_sub ofClay_mul ofClay_add addEquiv_apply card_eq mem_zmultiples_toClay_iff
  zmodFourClayMap)

namespace PaperLib.DistribDegree

section CyclicGeneratorRigidity

variable {R : Type*} [AddCommGroup R] [Mul R] [RightDistribClass R]

/-- On an additive commutative group with right-distributive multiplication, the left-distributivity
defect endomorphism `leftDistribDefectHom b c` commutes with integer scalar multiplication:
`leftDistribDefectHom b c (k • g) = k • leftDistribDefectHom b c g`. -/
lemma leftDistribDefectHom_zsmul (b c : R) (k : ℤ) (g : R) :
    leftDistribDefectHom b c (k • g) = k • leftDistribDefectHom b c g :=
  map_zsmul (leftDistribDefectHom b c) k g

/-- If `g` generates `(R, +)` additively, then `R` satisfies `LeftDistribClass` if and only if `g`
belongs to the global left-distributive subgroup `leftDistribSubgroup R`. -/
theorem leftDistribClass_iff_mem_leftDistribSubgroup_of_zmultiples {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) :
    LeftDistribClass R ↔ g ∈ leftDistribSubgroup R := by
  rw [← leftDistribSubgroup_eq_top_iff, AddSubgroup.eq_top_iff']
  refine ⟨fun h ↦ h g, fun hg_mem x ↦ ?_⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp (hg x) with ⟨k, rfl⟩
  exact zsmul_mem hg_mem k

/-- If `g` generates `(R, +)` additively, then `R` satisfies `LeftDistribClass` if and only if
`g * (b + c) = g * b + g * c` holds for all `b, c : R`. -/
theorem leftDistribClass_iff_forall_generator_of_zmultiples {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) :
    LeftDistribClass R ↔ ∀ b c : R, g * (b + c) = g * b + g * c := by
  rw [leftDistribClass_iff_mem_leftDistribSubgroup_of_zmultiples hg, mem_leftDistribSubgroup_iff]
  simp only [isLeftDistribTriple_iff]

end CyclicGeneratorRigidity

section UnitalCyclicRigidity

variable {R : Type*} [AddCommGroup R] [MulOneClass R] [RightDistribClass R]

/-- If the multiplicative identity `1` generates `(R, +)` additively in an additive commutative
group with a right-distributive `MulOneClass` structure, then `R` is automatically
left-distributive. -/
theorem leftDistribClass_of_zmultiples_one
    (h1 : ∀ x : R, x ∈ AddSubgroup.zmultiples (1 : R)) : LeftDistribClass R :=
  (leftDistribClass_iff_forall_generator_of_zmultiples h1).mpr fun b c ↦ by
    simp only [one_mul]

/-- Constructs a two-sided `Distrib R` structure whenever the multiplicative identity `1` generates
`(R, +)` additively in an additive commutative group with a right-distributive `MulOneClass`
structure. -/
@[expose, instance_reducible]
def distribOfZmultiplesOne
    (h1 : ∀ x : R, x ∈ AddSubgroup.zmultiples (1 : R)) : Distrib R :=
  { left_distrib := (leftDistribClass_of_zmultiples_one h1).left_distrib
    right_distrib := right_distrib }

/-- The `Distrib` instance constructed by `distribOfZmultiplesOne` retains the ambient addition. -/
@[simp]
lemma distribOfZmultiplesOne_toAdd
    (h1 : ∀ x : R, x ∈ AddSubgroup.zmultiples (1 : R)) :
    (distribOfZmultiplesOne h1).toAdd = AddZeroClass.toAdd :=
  rfl

/-- The `Distrib` instance constructed by `distribOfZmultiplesOne` retains the ambient
multiplication. -/
@[simp]
lemma distribOfZmultiplesOne_toMul
    (h1 : ∀ x : R, x ∈ AddSubgroup.zmultiples (1 : R)) :
    (distribOfZmultiplesOne h1).toMul = MulOneClass.toMul :=
  rfl

end UnitalCyclicRigidity

section OrderReciprocalFormula

variable {R : Type*} [AddCommGroup R] [Mul R] [RightDistribClass R]

/-- If `g` generates `(R, +)` additively, then the additive range of `leftDistribDefectHom b c` is
the cyclic subgroup generated by `leftDistribDefectHom b c g`. -/
lemma range_leftDistribDefectHom_eq_zmultiples {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) (b c : R) :
    (leftDistribDefectHom b c).range = AddSubgroup.zmultiples (leftDistribDefectHom b c g) := by
  ext y
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k • g, by rw [leftDistribDefectHom_zsmul, hk]⟩⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp (hg x) with ⟨k, rfl⟩
  exact ⟨k, by rwa [leftDistribDefectHom_zsmul] at hx⟩

/-- Lagrange identity for left-distributive fibers on an additively cyclic right-distributive group:
`Nat.card (leftDistribFiber b c) * addOrderOf (leftDistribDefectHom b c g) = Nat.card R`
(holding unconditionally via `Nat.card` conventions, and giving the exact finite-group product when
`R` is finite). -/
theorem card_leftDistribFiber_mul_addOrderOf_eq_natCard {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) (b c : R) :
    Nat.card (leftDistribFiber b c) * addOrderOf (leftDistribDefectHom b c g) = Nat.card R := by
  rw [leftDistribFiber_def, ← Nat.card_zmultiples (leftDistribDefectHom b c g),
    ← range_leftDistribDefectHom_eq_zmultiples hg b c,
    AddSubgroup.card_ker_mul_card_range (leftDistribDefectHom b c)]

section FintypeOrderReciprocal

variable [Fintype R]

/-- Lagrange identity for left-distributive fibers on a finite additively cyclic right-distributive
group: `Nat.card (leftDistribFiber b c) * addOrderOf (leftDistribDefectHom b c g) = Fintype.card R`.
-/
theorem card_leftDistribFiber_mul_addOrderOf_eq_card {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) (b c : R) :
    Nat.card (leftDistribFiber b c) * addOrderOf (leftDistribDefectHom b c g) =
      Fintype.card R := by
  rw [card_leftDistribFiber_mul_addOrderOf_eq_natCard hg b c, Nat.card_eq_fintype_card]

/-- Exact quotient formula for the cardinality of `leftDistribFiber b c` on a finite additively
cyclic right-distributive group with generator `g`. -/
theorem card_leftDistribFiber_eq_div_addOrderOf {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) (b c : R) :
    Nat.card (leftDistribFiber b c) =
      Fintype.card R / addOrderOf (leftDistribDefectHom b c g) := by
  have hpos : 0 < addOrderOf (leftDistribDefectHom b c g) :=
    addOrderOf_pos (leftDistribDefectHom b c g)
  rw [← card_leftDistribFiber_mul_addOrderOf_eq_card hg b c, Nat.mul_div_cancel _ hpos]

/-- Two-variable sum formula expressing `leftDistribCount R` on a finite additively cyclic
right-distributive group in terms of the additive orders of the generator defects
`g * (b + c) - (g * b + g * c)`. -/
theorem leftDistribCount_eq_sum_div_addOrderOf {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) :
    leftDistribCount R =
      ∑ p : R × R, Fintype.card R / addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) := by
  rw [leftDistribCount_eq_sum_card_fiber]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [card_leftDistribFiber_eq_div_addOrderOf hg p.1 p.2, leftDistribDefectHom_apply]

/-- Order-reciprocal formula expressing the rational left distribution degree `leftDistribDegree R`
on a finite additively cyclic right-distributive group as $|R|^{-2}$ times the sum of reciprocals
of the additive orders of the generator defects `g * (b + c) - (g * b + g * c)`. -/
theorem leftDistribDegree_eq_sum_inv_addOrderOf {g : R}
    (hg : ∀ x : R, x ∈ AddSubgroup.zmultiples g) :
    leftDistribDegree R =
      (∑ p : R × R, (addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) : ℚ)⁻¹) /
        (Fintype.card R : ℚ) ^ 2 := by
  have hcard : (Fintype.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_eq_sum_div_addOrderOf hg,
    Nat.cast_sum]
  have hsum :
      (∑ p : R × R,
          ((Fintype.card R / addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) : ℕ) : ℚ)) =
        (Fintype.card R : ℚ) *
          ∑ p : R × R, (addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdvd : addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) ∣ Fintype.card R :=
      addOrderOf_dvd_card
    have hord : (addOrderOf (g * (p.1 + p.2) - (g * p.1 + g * p.2)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (addOrderOf_pos _).ne'
    rw [Nat.cast_div hdvd hord, div_eq_mul_inv]
  rw [hsum,
    show (Fintype.card R : ℚ) ^ 3 = (Fintype.card R : ℚ) * (Fintype.card R : ℚ) ^ 2 by ring,
    mul_div_mul_left _ _ hcard]

end FintypeOrderReciprocal

end OrderReciprocalFormula

namespace ClayNearRing

section ZModGCDFormula

private lemma forall_mem_zmultiples_toClay_one (n : ℕ) [NeZero n] (f : ZMod n → ZMod n) :
    ∀ x : ClayNearRing f, x ∈ AddSubgroup.zmultiples (toClay (f := f) 1) := by
  intro x
  rw [← toClay_ofClay x, mem_zmultiples_toClay_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨x.ofClay.val, by simp only [natCast_zsmul, nsmul_one, ZMod.natCast_zmod_val]⟩

/-- In the modular Clay coupling `ClayNearRing f` over `ZMod n` (`n ≠ 0`), the left-distributive
fiber at `(toClay b, toClay c)` has cardinality `Nat.gcd (f (b + c) - (f b + f c)).val n`. -/
theorem card_leftDistribFiber_zmod {n : ℕ} [NeZero n] (f : ZMod n → ZMod n) (b c : ZMod n) :
    Nat.card (leftDistribFiber (toClay (f := f) b) (toClay c)) =
      Nat.gcd (f (b + c) - (f b + f c)).val n := by
  rw [card_leftDistribFiber_eq_div_addOrderOf (forall_mem_zmultiples_toClay_one n f),
    card_eq f, ZMod.card n]
  have hdef :
      leftDistribDefectHom (toClay (f := f) b) (toClay c) (toClay 1) =
        toClay (f (b + c) - (f b + f c)) := by
    apply ClayNearRing.ext
    simp only [leftDistribDefectHom_apply, ofClay_sub, ofClay_mul, ofClay_add, one_mul]
  have hord :
      addOrderOf (toClay (f := f) (f (b + c) - (f b + f c))) =
        n / n.gcd (f (b + c) - (f b + f c)).val := by
    rw [← (addEquiv f).addOrderOf_eq, addEquiv_apply, ofClay_toClay]
    conv_lhs => rw [← ZMod.natCast_zmod_val (f (b + c) - (f b + f c))]
    exact ZMod.addOrderOf_coe _ (NeZero.ne n)
  rw [hdef, hord, Nat.div_div_self (Nat.gcd_dvd_left n _) (NeZero.ne n), Nat.gcd_comm]

/-- Greatest-common-divisor sum formula for the left-distributive triple count of `ClayNearRing f`
over `ZMod n` (`n ≠ 0`). -/
theorem leftDistribCount_zmod {n : ℕ} [NeZero n] (f : ZMod n → ZMod n) :
    leftDistribCount (ClayNearRing f) =
      ∑ p : ZMod n × ZMod n, Nat.gcd (f (p.1 + p.2) - (f p.1 + f p.2)).val n := by
  rw [leftDistribCount_eq_sum_card_fiber]
  refine Fintype.sum_equiv (Equiv.prodCongr (equiv f) (equiv f)) _ _ fun q ↦ ?_
  simpa only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, equiv_apply, toClay_ofClay] using
    card_leftDistribFiber_zmod f q.1.ofClay q.2.ofClay

/-- Greatest-common-divisor sum formula for the rational left distribution degree of
`ClayNearRing f` over `ZMod n` (`n ≠ 0`). -/
theorem leftDistribDegree_zmod {n : ℕ} [NeZero n] (f : ZMod n → ZMod n) :
    leftDistribDegree (ClayNearRing f) =
      (∑ p : ZMod n × ZMod n, (Nat.gcd (f (p.1 + p.2) - (f p.1 + f p.2)).val n : ℚ)) /
        (n : ℚ) ^ 3 := by
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_zmod f, card_eq f, ZMod.card n,
    Nat.cast_sum]

/-- The non-left-distributive modular Clay near-ring `ClayNearRing zmodFourClayMap` on `ZMod 4` has
exactly `52` left-distributive triples out of `64`. -/
theorem leftDistribCount_zmodFourClayMap :
    leftDistribCount (ClayNearRing zmodFourClayMap) = 52 := by
  rw [leftDistribCount_zmod]
  decide

/-- The non-left-distributive modular Clay near-ring `ClayNearRing zmodFourClayMap` on `ZMod 4` has
rational left distribution degree `13 / 16`. -/
theorem leftDistribDegree_zmodFourClayMap :
    leftDistribDegree (ClayNearRing zmodFourClayMap) = 13 / 16 := by
  rw [leftDistribDegree_eq_div_fintypeCard, leftDistribCount_zmodFourClayMap, card_eq, ZMod.card 4]
  norm_num

end ZModGCDFormula

end ClayNearRing

-- Sanity check verifying `distribOfZmultiplesOne` on `ZMod 4` retains addition and multiplication.
example :
    let h1 : ∀ x : ZMod 4, x ∈ AddSubgroup.zmultiples (1 : ZMod 4) := fun x ↦
      AddSubgroup.mem_zmultiples_iff.mpr ⟨x.val, by simp⟩
    (distribOfZmultiplesOne h1).toAdd = AddZeroClass.toAdd ∧
      (distribOfZmultiplesOne h1).toMul = MulOneClass.toMul := by
  intro h1
  exact ⟨distribOfZmultiplesOne_toAdd h1, distribOfZmultiplesOne_toMul h1⟩

end PaperLib.DistribDegree
