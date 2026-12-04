/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.IdealExtension
public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Congruence.Hom

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translations, Regular Congruence Probabilities, Retract Ideal Extensions, and Mediality

This module develops the theory of left and right translations of semigroups, the kernel
congruences of the left and right regular representations, coincidence probabilities of
congruences on finite magmas and semigroups, retract ideal extensions of left zero semigroups by
null semigroups, quotient criteria for mediality and one-sided commutativity, and the
classification of two-element left commutative semigroups, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Semigroup.IsRightTranslation`, `PaperLib.Semigroup.IsLeftTranslation`,
  `PaperLib.Semigroup.LeftTranslation`, `PaperLib.Semigroup.innerLeftTranslation`,
  `PaperLib.Semigroup.leftRegHom`, `PaperLib.Semigroup.leftRegCon`: left and right translation
  predicates, the left translation monoid, and the left regular kernel congruence.
- `PaperLib.MulEquiv.rightRegConQuotient`, `PaperLib.MulEquiv.leftRegConQuotient`:
  functoriality of right and left regular quotients under multiplicative equivalences.
- `PaperLib.Con.coincidenceProb`, `PaperLib.Semigroup.rightRegProb`: congruence coincidence
  probability on finite magmas and right regular coincidence probability on finite semigroups.
- `PaperLib.Semigroup.TwoSidedIdeal.reesCon`, `PaperLib.Semigroup.IsSemilatticeSemigroup`,
  `PaperLib.Semigroup.IsRetractLeftZeroByNull`: bundled Rees congruences, semilattices, and
  retract ideal extensions of left zero semigroups by null semigroups.
- `PaperLib.Semigroup.TwoElemSemilattice`, `PaperLib.Semigroup.TwoElemZeroSemigroup`,
  `PaperLib.Semigroup.TwoElemGroup`, `PaperLib.Semigroup.TwoElemRightZeroSemigroup`,
  `PaperLib.Semigroup.TwoElemRightZeroSemigroup.mulEquivRightZeroBool`: canonical models of the
  four isomorphism classes of two-element left commutative semigroups.

## Main results

- `PaperLib.Semigroup.subsingleton_mul_rightRegCon_class`,
  `PaperLib.Semigroup.card_image_mul_rightRegCon_class`,
  `PaperLib.Semigroup.subsingleton_leftRegCon_class_mul`: translate bounds on regular congruence
  classes.
- `PaperLib.Con.one_div_card_le_coincidenceProb`,
  `PaperLib.Con.coincidenceProb_eq_one_div_card_iff`,
  `PaperLib.Con.coincidenceProb_eq_half_iff_of_card_eq_two`,
  `PaperLib.Semigroup.one_div_card_le_rightRegProb`,
  `PaperLib.Semigroup.rightRegProb_eq_one_div_card_iff`,
  `PaperLib.Semigroup.rightRegProb_eq_half_iff_of_card_eq_two`: Cauchy--Schwarz lower bounds and
  equipartition equality criteria for coincidence probabilities.
- `PaperLib.Semigroup.isNullSemigroup_reesQuotient_iff`,
  `PaperLib.Semigroup.isRetractLeftZeroByNull_iff_exists_retractIdealExtensionByNull`,
  `PaperLib.Semigroup.rightRegCon_eq_top_iff`,
  `PaperLib.Semigroup.rightRegCon_class_retract_of_mul_closed`,
  `PaperLib.Semigroup.retract_leftZero_extension_props`: characterization and structure of retract
  left-zero extensions by null semigroups.
- `PaperLib.Semigroup.isMedial_iff_quotient_rightRegCon_isLeftCommutative`,
  `PaperLib.Semigroup.isRightCommutative_iff_quotient_rightRegCon_comm`,
  `PaperLib.Semigroup.isMedial_iff_quotient_leftRegCon_isRightCommutative`,
  `PaperLib.Semigroup.isLeftCommutative_iff_quotient_leftRegCon_comm`,
  `PaperLib.Semigroup.not_isLeftCommutative_of_isLeftZeroSemigroup`,
  `PaperLib.Semigroup.two_elem_isLeftCommutative_classification`: quotient criteria for mediality
  and one-sided commutativity, and classification of two-element left commutative semigroups.

## References

- J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs New
  Series 12, Oxford University Press, 1995, doi:10.1093/oso/9780198511946.001.0001.
- D. Rees, *On semi-groups*, Math. Proc. Cambridge Philos. Soc. **36** (1940), 387--400,
  doi:10.1017/s0305004100017436.
- P. M. Cohn, *Basic Algebra. Groups, Rings and Fields*, Springer, 2003,
  doi:10.1007/978-0-85729-428-9.
-/

public section

namespace PaperLib

open Semigroup
  (IsBand IsLeftCommutative IsLeftZeroSemigroup IsMedial IsNullSemigroup
    IsRetractHom IsRetractIdeal IsRetractIdealExtensionByNull IsRightCommutative
    IsRightZeroSemigroup LeftZeroSemigroup ReesQuotient RightTranslation
    RightZeroSemigroup TwoSidedIdeal innerRightTranslation
    isIdealExtensionByNull_iff_of_nonempty isTwoSidedIdeal_sqSubsemigroup
    mul_mem_sqSubsemigroup rightRegCon rightRegCon_iff
    sqSubsemigroup sqSubsemigroup_nonempty)
open Semigroup renaming reesCon → semigroupReesCon, reesCon_iff → semigroupReesCon_iff
open Semigroup.TwoSidedIdeal (ofSet isRetractIdeal_iff_isRetractIdealSet)
open Semigroup.LeftZeroSemigroup (isLeftZeroSemigroup)
open MulEquiv (apply_symm_apply symm_apply_apply)

/-! ### Left and right translations and regular congruence classes -/

namespace Semigroup

section Translations

/-- A transformation `ρ : S → S` is a right translation of `S` if `ρ (x * y) = x * ρ y` for all
`x, y ∈ S`. -/
@[expose] def IsRightTranslation {S : Type*} [Mul S] (ρ : S → S) : Prop :=
  ∀ x y : S, ρ (x * y) = x * ρ y

/-- Definitional expansion of `PaperLib.Semigroup.IsRightTranslation`. -/
lemma isRightTranslation_def {S : Type*} [Mul S] (ρ : S → S) :
    IsRightTranslation ρ = ∀ x y : S, ρ (x * y) = x * ρ y :=
  rfl

/-- Characterization of `PaperLib.Semigroup.IsRightTranslation`. -/
theorem isRightTranslation_iff {S : Type*} [Mul S] {ρ : S → S} :
    IsRightTranslation ρ ↔ ∀ x y : S, ρ (x * y) = x * ρ y :=
  Iff.rfl

/-- Every bundled right translation satisfies `IsRightTranslation`. -/
theorem RightTranslation.isRightTranslation {S : Type*} [Mul S] (ρ : RightTranslation S) :
    IsRightTranslation ρ :=
  ρ.map_mul_left

/-- Every inner right translation satisfies `IsRightTranslation`. -/
theorem isRightTranslation_innerRightTranslation {S : Type*} [Semigroup S] (a : S) :
    IsRightTranslation (innerRightTranslation a) :=
  RightTranslation.isRightTranslation (innerRightTranslation a)

/-- A transformation `l : S → S` is a left translation of `S` if `l (x * y) = l x * y` for all
`x, y ∈ S`. -/
@[expose] def IsLeftTranslation {S : Type*} [Mul S] (l : S → S) : Prop :=
  ∀ x y : S, l (x * y) = l x * y

/-- Definitional expansion of `PaperLib.Semigroup.IsLeftTranslation`. -/
lemma isLeftTranslation_def {S : Type*} [Mul S] (l : S → S) :
    IsLeftTranslation l = ∀ x y : S, l (x * y) = l x * y :=
  rfl

/-- Characterization of `PaperLib.Semigroup.IsLeftTranslation`. -/
theorem isLeftTranslation_iff {S : Type*} [Mul S] {l : S → S} :
    IsLeftTranslation l ↔ ∀ x y : S, l (x * y) = l x * y :=
  Iff.rfl

/-- The monoid of left translations of `S`, with multiplication `(l₁ * l₂) x = l₁ (l₂ x)`
corresponding to left-acting composition. -/
structure LeftTranslation (S : Type*) [Mul S] where
  /-- The underlying map `S → S`. -/
  toFun : S → S
  /-- Left translation compatibility with multiplication. -/
  map_mul_right' : ∀ x y : S, toFun (x * y) = toFun x * y

instance LeftTranslation.instFunLike {S : Type*} [Mul S] :
    FunLike (LeftTranslation S) S S where
  coe := LeftTranslation.toFun
  coe_injective l₁ l₂ h := by cases l₁; cases l₂; congr

/-- Extensionality for `LeftTranslation`. -/
@[ext]
theorem LeftTranslation.ext {S : Type*} [Mul S] {l₁ l₂ : LeftTranslation S}
    (h : ∀ x : S, l₁ x = l₂ x) : l₁ = l₂ :=
  DFunLike.ext l₁ l₂ h

/-- Simplification of coercion applied to `LeftTranslation.mk`. -/
@[simp]
theorem LeftTranslation.coe_mk {S : Type*} [Mul S] (f : S → S)
    (hf : ∀ x y : S, f (x * y) = f x * y) :
    ⇑(⟨f, hf⟩ : LeftTranslation S) = f :=
  rfl

/-- Compatibility of a `LeftTranslation` with right multiplication. -/
theorem LeftTranslation.map_mul_right {S : Type*} [Mul S] (l : LeftTranslation S) (x y : S) :
    l (x * y) = l x * y :=
  l.map_mul_right' x y

/-- Every bundled left translation satisfies `IsLeftTranslation`. -/
theorem LeftTranslation.isLeftTranslation {S : Type*} [Mul S] (l : LeftTranslation S) :
    IsLeftTranslation l :=
  l.map_mul_right

instance LeftTranslation.instMonoid {S : Type*} [Mul S] :
    Monoid (LeftTranslation S) where
  mul l₁ l₂ :=
    { toFun := fun x ↦ l₁ (l₂ x)
      map_mul_right' := fun x y ↦ by rw [l₂.map_mul_right, l₁.map_mul_right] }
  one :=
    { toFun := id
      map_mul_right' := fun _ _ ↦ rfl }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- Evaluation of a product of left translations. -/
@[simp]
theorem LeftTranslation.mul_apply {S : Type*} [Mul S] (l₁ l₂ : LeftTranslation S) (x : S) :
    (l₁ * l₂) x = l₁ (l₂ x) :=
  rfl

/-- Evaluation of the identity left translation. -/
@[simp]
theorem LeftTranslation.one_apply {S : Type*} [Mul S] (x : S) :
    (1 : LeftTranslation S) x = x :=
  rfl

/-- The inner left translation `x ↦ a * x` determined by `a ∈ S`. -/
@[expose] def innerLeftTranslation {S : Type*} [Semigroup S] (a : S) : LeftTranslation S where
  toFun := fun x ↦ a * x
  map_mul_right' := fun x y ↦ (mul_assoc a x y).symm

/-- Definitional expansion of `PaperLib.Semigroup.innerLeftTranslation`. -/
lemma innerLeftTranslation_def {S : Type*} [Semigroup S] (a : S) :
    innerLeftTranslation a = ⟨fun x ↦ a * x, fun x y ↦ (mul_assoc a x y).symm⟩ :=
  rfl

/-- Evaluation of an inner left translation. -/
@[simp]
theorem innerLeftTranslation_apply {S : Type*} [Semigroup S] (a x : S) :
    innerLeftTranslation a x = a * x :=
  rfl

/-- The left regular representation `S →ₙ* LeftTranslation S` sending `a` to `x ↦ a * x`. -/
@[expose] def leftRegHom (S : Type*) [Semigroup S] : S →ₙ* LeftTranslation S where
  toFun := innerLeftTranslation
  map_mul' a b := by
    ext x
    exact mul_assoc a b x

/-- Definitional expansion of `PaperLib.Semigroup.leftRegHom`. -/
lemma leftRegHom_def (S : Type*) [Semigroup S] :
    leftRegHom S = ⟨innerLeftTranslation, fun a b ↦ by ext x; exact mul_assoc a b x⟩ :=
  rfl

/-- Evaluation of `leftRegHom`. -/
@[simp]
theorem leftRegHom_apply {S : Type*} [Semigroup S] (a : S) :
    leftRegHom S a = innerLeftTranslation a :=
  rfl

/-- The kernel congruence of the left regular representation of `S`:
`leftRegCon S a b` iff `a * x = b * x` for all `x ∈ S`. -/
@[expose] def leftRegCon (S : Type*) [Semigroup S] : Con S :=
  Con.ker (leftRegHom S)

/-- Definitional expansion of `PaperLib.Semigroup.leftRegCon`. -/
lemma leftRegCon_def (S : Type*) [Semigroup S] :
    leftRegCon S = Con.ker (leftRegHom S) :=
  rfl

/-- Characterization of `PaperLib.Semigroup.leftRegCon`. -/
theorem leftRegCon_iff {S : Type*} [Semigroup S] {a b : S} :
    leftRegCon S a b ↔ ∀ x : S, a * x = b * x := by
  simp only [leftRegCon, Con.ker_rel, leftRegHom_apply, LeftTranslation.ext_iff,
    innerLeftTranslation_apply]

/-- For any congruence class `q` of `rightRegCon S` and any `s ∈ S`, the left translate
`{s * a | [a] = q}` has at most one element. -/
theorem subsingleton_mul_rightRegCon_class {S : Type*} [Semigroup S]
    (q : (rightRegCon S).Quotient) (s : S) :
    ({y : S | ∃ a : S, (a : (rightRegCon S).Quotient) = q ∧ s * a = y}).Subsingleton := by
  rintro _ ⟨a₁, h₁, rfl⟩ _ ⟨a₂, h₂, rfl⟩
  have hrel : rightRegCon S a₁ a₂ := (rightRegCon S).eq.mp (h₁.trans h₂.symm)
  exact (rightRegCon_iff.mp hrel) s

/-- For any congruence class `q` of `rightRegCon S` in a finite semigroup `S` and any `s ∈ S`,
the image of the class `q` under left multiplication by `s` has cardinality `1`. -/
theorem card_image_mul_rightRegCon_class {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S]
    (q : (rightRegCon S).Quotient) (s : S) :
    by
      classical
      exact ((Finset.univ.filter fun a : S ↦ (a : (rightRegCon S).Quotient) = q).image
        (fun a ↦ s * a)).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep q
  refine ⟨s * a₀, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨?_, fun hy ↦ ⟨a₀, ha₀, hy.symm⟩⟩
  rintro ⟨a, ha, rfl⟩
  have hrel : rightRegCon S a a₀ := (rightRegCon S).eq.mp (ha.trans ha₀.symm)
  exact (rightRegCon_iff.mp hrel) s

/-- Dual of `subsingleton_mul_rightRegCon_class`: for any congruence class `q` of `leftRegCon S`
and any `s ∈ S`, the right translate `{a * s | [a] = q}` has at most one element. -/
theorem subsingleton_leftRegCon_class_mul {S : Type*} [Semigroup S]
    (q : (leftRegCon S).Quotient) (s : S) :
    ({y : S | ∃ a : S, (a : (leftRegCon S).Quotient) = q ∧ a * s = y}).Subsingleton := by
  rintro _ ⟨a₁, h₁, rfl⟩ _ ⟨a₂, h₂, rfl⟩
  have hrel : leftRegCon S a₁ a₂ := (leftRegCon S).eq.mp (h₁.trans h₂.symm)
  exact (leftRegCon_iff.mp hrel) s

end Translations

end Semigroup

namespace MulEquiv

section RegularQuotientEquiv

/-- A multiplicative isomorphism `e : S ≃* T` induces a multiplicative isomorphism between the
quotients modulo the right regular kernel congruences. -/
@[expose] def rightRegConQuotient {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    (rightRegCon S).Quotient ≃* (rightRegCon T).Quotient where
  toFun x := (rightRegCon S).liftOn x
    (fun a : S ↦ (e a : (rightRegCon T).Quotient))
    (fun a b h ↦ by
      rw [(rightRegCon T).eq, rightRegCon_iff]
      rw [rightRegCon_iff] at h
      intro t
      have := congrArg e (h (e.symm t))
      simpa only [map_mul, apply_symm_apply] using this)
  invFun y := (rightRegCon T).liftOn y
    (fun b : T ↦ (e.symm b : (rightRegCon S).Quotient))
    (fun a b h ↦ by
      rw [(rightRegCon S).eq, rightRegCon_iff]
      rw [rightRegCon_iff] at h
      intro s
      have := congrArg e.symm (h (e s))
      simpa only [map_mul, symm_apply_apply] using this)
  left_inv x := by
    induction x using Con.induction_on with
    | H a =>
      change (e.symm (e a) : (rightRegCon S).Quotient) = a
      rw [symm_apply_apply]
  right_inv y := by
    induction y using Con.induction_on with
    | H b =>
      change (e (e.symm b) : (rightRegCon T).Quotient) = b
      rw [apply_symm_apply]
  map_mul' x y := by
    induction x using Con.induction_on with
    | H a =>
      induction y using Con.induction_on with
      | H b =>
        change (e (a * b) : (rightRegCon T).Quotient) =
          (e a : (rightRegCon T).Quotient) * (e b : (rightRegCon T).Quotient)
        rw [map_mul, Con.coe_mul]

/-- Evaluation of `rightRegConQuotient` on a congruence class representative. -/
@[simp]
theorem rightRegConQuotient_coe {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) (a : S) :
    rightRegConQuotient e (a : (rightRegCon S).Quotient) =
      (e a : (rightRegCon T).Quotient) :=
  rfl

/-- Symmetry compatibility for `rightRegConQuotient`. -/
@[simp]
theorem rightRegConQuotient_symm {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    (rightRegConQuotient e).symm = rightRegConQuotient e.symm :=
  rfl

/-- A multiplicative isomorphism `e : S ≃* T` induces a multiplicative isomorphism between the
quotients modulo the left regular kernel congruences. -/
@[expose] def leftRegConQuotient {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    (Semigroup.leftRegCon S).Quotient ≃* (Semigroup.leftRegCon T).Quotient where
  toFun x := (Semigroup.leftRegCon S).liftOn x
    (fun a : S ↦ (e a : (Semigroup.leftRegCon T).Quotient))
    (fun a b h ↦ by
      rw [(Semigroup.leftRegCon T).eq, Semigroup.leftRegCon_iff]
      rw [Semigroup.leftRegCon_iff] at h
      intro t
      have := congrArg e (h (e.symm t))
      simpa only [map_mul, apply_symm_apply] using this)
  invFun y := (Semigroup.leftRegCon T).liftOn y
    (fun b : T ↦ (e.symm b : (Semigroup.leftRegCon S).Quotient))
    (fun a b h ↦ by
      rw [(Semigroup.leftRegCon S).eq, Semigroup.leftRegCon_iff]
      rw [Semigroup.leftRegCon_iff] at h
      intro s
      have := congrArg e.symm (h (e s))
      simpa only [map_mul, symm_apply_apply] using this)
  left_inv x := by
    induction x using Con.induction_on with
    | H a =>
      change (e.symm (e a) : (Semigroup.leftRegCon S).Quotient) = a
      rw [symm_apply_apply]
  right_inv y := by
    induction y using Con.induction_on with
    | H b =>
      change (e (e.symm b) : (Semigroup.leftRegCon T).Quotient) = b
      rw [apply_symm_apply]
  map_mul' x y := by
    induction x using Con.induction_on with
    | H a =>
      induction y using Con.induction_on with
      | H b =>
        change (e (a * b) : (Semigroup.leftRegCon T).Quotient) =
          (e a : (Semigroup.leftRegCon T).Quotient) *
            (e b : (Semigroup.leftRegCon T).Quotient)
        rw [map_mul, Con.coe_mul]

/-- Evaluation of `leftRegConQuotient` on a congruence class representative. -/
@[simp]
theorem leftRegConQuotient_coe {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) (a : S) :
    leftRegConQuotient e (a : (Semigroup.leftRegCon S).Quotient) =
      (e a : (Semigroup.leftRegCon T).Quotient) :=
  rfl

/-- Symmetry compatibility for `leftRegConQuotient`. -/
@[simp]
theorem leftRegConQuotient_symm {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    (leftRegConQuotient e).symm = leftRegConQuotient e.symm :=
  rfl

end RegularQuotientEquiv

end MulEquiv

/-! ### Congruence coincidence probability and equipartition bounds -/

namespace Con

section CoincidenceProb

/-- The coincidence probability `P_c(S)` that two elements chosen independently and uniformly with
replacement from a finite magma `S` lie in the same congruence class of `c`. -/
noncomputable def coincidenceProb {S : Type*} [Mul S] [Fintype S] (c : _root_.Con S) : ℚ := by
  classical
  exact ((Finset.univ.filter fun p : S × S ↦ c p.1 p.2).card : ℚ) /
    ((Fintype.card S : ℚ) ^ 2)

private lemma card_con_pairs_eq_sum_sq {S : Type*} [Mul S] [Fintype S] (c : _root_.Con S)
    [Fintype c.Quotient] [DecidablePred fun p : S × S ↦ c p.1 p.2]
    [∀ q : c.Quotient, DecidablePred fun a : S ↦ (a : c.Quotient) = q] :
    (Finset.univ.filter fun p : S × S ↦ c p.1 p.2).card =
      ∑ q : c.Quotient, ((Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q).card) ^ 2 := by
  classical
  have hsq : ∀ q : c.Quotient,
      ((Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q).card) ^ 2 =
      (Finset.univ.filter fun p : S × S ↦
        (p.1 : c.Quotient) = q ∧ (p.2 : c.Quotient) = q).card := by
    intro q
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp
  rw [Finset.sum_congr rfl fun q _ ↦ hsq q]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [← c.eq]
  by_cases hab : (a : c.Quotient) = (b : c.Quotient)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h), Finset.sum_eq_single (b : c.Quotient)]
    · simp [hab]
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    symm
    apply Finset.sum_eq_zero
    intro x _
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hax hbx
    exact hab (hax.trans hbx.symm)

private lemma card_eq_sum_con_class_card {S : Type*} [Mul S] [Fintype S] (c : _root_.Con S)
    [Fintype c.Quotient]
    [∀ q : c.Quotient, DecidablePred fun a : S ↦ (a : c.Quotient) = q] :
    Fintype.card S =
      ∑ q : c.Quotient, (Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ a : S, (∑ q : c.Quotient, if (a : c.Quotient) = q then 1 else 0) = 1 := by
    intro a
    rw [Finset.sum_eq_single (a : c.Quotient)]
    · simp
    · intro x _ hx
      simp [hx.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp [h1]

private lemma sum_mul_sum_rat {ι : Type*} (s : Finset ι) (a b : ι → ℚ) :
    (∑ i ∈ s, a i) * (∑ j ∈ s, b j) = ∑ i ∈ s, ∑ j ∈ s, a i * b j := by
  classical
  have hconst : ∀ (t : Finset ι) (r : ℚ) (g : ι → ℚ), (∑ i ∈ t, r * g i) = r * ∑ i ∈ t, g i := by
    intro t r g
    induction t using Finset.induction_on with
    | empty => simp
    | insert y t hy ih => simp [Finset.sum_insert hy, ih, mul_add]
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx, add_mul, mul_add, ih, Finset.sum_add_distrib]
    simp_rw [mul_comm _ (b x)]
    rw [hconst s (b x) a, hconst s (a x) b]
    ring

private lemma natCast_sum_rat {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ((∑ i ∈ s, g i : ℕ) : ℚ) = ∑ i ∈ s, (g i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

private lemma sum_sq_diff_identity_rat {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 - (∑ i : ι, f i) ^ 2) := by
  classical
  have hterm : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j ↦ by
    ring
  have hconst : ∀ (r : ℚ) (g : ι → ℚ), (∑ i : ι, r * g i) = r * ∑ i : ι, g i := by
    intro r g
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih, mul_add]
  have hswap1 : (∑ i : ι, ∑ j : ι, f i ^ 2) = (Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hconst]
  have hswap2 : (∑ i : ι, ∑ j : ι, f j ^ 2) = (Fintype.card ι : ℚ) * ∑ i : ι, f i ^ 2 := by
    rw [Finset.sum_comm]
    exact hswap1
  have h2 : (∑ i : ι, ∑ j : ι, 2 * (f i * f j)) = 2 * ∑ i : ι, ∑ j : ι, f i * f j := by
    simp_rw [hconst 2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hswap1, hswap2, h2, sq, sum_mul_sum_rat]
  ring

/-- Cauchy--Schwarz lower bound for congruence coincidence probability: for every finite nonempty
magma `S` and congruence `c` on `S`, `1 / |S / c| ≤ P_c(S)`. -/
theorem one_div_card_le_coincidenceProb {S : Type*} [Mul S] [Fintype S] [Nonempty S]
    (c : _root_.Con S) :
    (1 : ℚ) / (Nat.card c.Quotient : ℚ) ≤ coincidenceProb c := by
  classical
  have : Finite c.Quotient := Finite.of_surjective _ Quotient.mk''_surjective
  have : Fintype c.Quotient := Fintype.ofFinite _
  have : Nonempty c.Quotient := Nonempty.map (↑) ‹Nonempty S›
  dsimp only [coincidenceProb]
  rw [card_con_pairs_eq_sum_sq c, Nat.card_eq_fintype_card]
  let f : c.Quotient → ℚ := fun q ↦
    ((Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q).card : ℚ)
  have hS : (Fintype.card S : ℚ) = ∑ q, f q := by
    have hcard := congrArg (Nat.cast : ℕ → ℚ) (card_eq_sum_con_class_card c)
    simpa only [natCast_sum_rat] using hcard
  have hSpos : (0 : ℚ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℚ) < Fintype.card c.Quotient := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : 0 ≤ ∑ q₁, ∑ q₂, (f q₁ - f q₂) ^ 2 :=
    Finset.sum_nonneg fun q₁ _ ↦ Finset.sum_nonneg fun q₂ _ ↦ sq_nonneg _
  rw [sum_sq_diff_identity_rat] at hnonneg
  rw [div_le_div_iff₀ hQpos (sq_pos_of_pos hSpos), one_mul, hS]
  simp only [natCast_sum_rat, Nat.cast_pow]
  linarith

/-- Equipartition characterization of equality in `one_div_card_le_coincidenceProb`:
`P_c(S) = 1 / |S / c|` if and only if all congruence classes of `c` have equal cardinality. -/
theorem coincidenceProb_eq_one_div_card_iff {S : Type*} [Mul S] [Fintype S] [Nonempty S]
    (c : _root_.Con S) :
    coincidenceProb c = (1 : ℚ) / (Nat.card c.Quotient : ℚ) ↔
      ∀ q₁ q₂ : c.Quotient,
        Nat.card {a : S // (a : c.Quotient) = q₁} = Nat.card {a : S // (a : c.Quotient) = q₂} := by
  classical
  have : Finite c.Quotient := Finite.of_surjective _ Quotient.mk''_surjective
  have : Fintype c.Quotient := Fintype.ofFinite _
  have : Nonempty c.Quotient := Nonempty.map (↑) ‹Nonempty S›
  dsimp only [coincidenceProb]
  rw [card_con_pairs_eq_sum_sq c, Nat.card_eq_fintype_card]
  let f : c.Quotient → ℚ := fun q ↦
    ((Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q).card : ℚ)
  have hS : (Fintype.card S : ℚ) = ∑ q, f q := by
    have hcard := congrArg (Nat.cast : ℕ → ℚ) (card_eq_sum_con_class_card c)
    simpa only [natCast_sum_rat] using hcard
  have hSpos : (0 : ℚ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hQpos : (0 : ℚ) < Fintype.card c.Quotient := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff (sq_pos_of_pos hSpos).ne' hQpos.ne', one_mul, hS]
  simp only [natCast_sum_rat, Nat.cast_pow]
  have hiff :
      (∑ q, f q ^ 2) * (Fintype.card c.Quotient : ℚ) = (∑ q, f q) ^ 2 ↔
        ∑ q₁, ∑ q₂, (f q₁ - f q₂) ^ 2 = 0 := by
    rw [sum_sq_diff_identity_rat]
    constructor <;> intro h <;> linarith
  rw [hiff,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro heq q₁ q₂
    have h1 := heq q₁ q₂
    dsimp only [f] at h1
    have hcard : (Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q₁).card =
        (Finset.univ.filter fun a : S ↦ (a : c.Quotient) = q₂).card := by
      exact_mod_cast h1
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard
  · intro heq q₁ q₂
    dsimp only [f]
    have hq := heq q₁ q₂
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hq
    exact_mod_cast hq

/-- Specialization of `coincidenceProb_eq_one_div_card_iff` when `|S / c| = 2`. -/
theorem coincidenceProb_eq_half_iff_of_card_eq_two {S : Type*} [Mul S] [Fintype S]
    (c : _root_.Con S) (h2 : Nat.card c.Quotient = 2) :
    coincidenceProb c = 1 / 2 ↔
      ∀ q₁ q₂ : c.Quotient,
        Nat.card {a : S // (a : c.Quotient) = q₁} = Nat.card {a : S // (a : c.Quotient) = q₂} := by
  have hneQ : Nonempty c.Quotient := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨a₀⟩⟩ := hneQ
  have : Nonempty S := ⟨a₀⟩
  have h := coincidenceProb_eq_one_div_card_iff c
  rw [h2] at h
  norm_num at h
  exact h

end CoincidenceProb

end Con

namespace Semigroup

section RightRegProb

/-- The coincidence probability of the right regular kernel congruence `rightRegCon S` on a finite
semigroup `S`. -/
@[expose] noncomputable def rightRegProb (S : Type*) [Semigroup S] [Fintype S] : ℚ :=
  Con.coincidenceProb (rightRegCon S)

/-- Definitional expansion of `PaperLib.Semigroup.rightRegProb`. -/
theorem rightRegProb_def (S : Type*) [Semigroup S] [Fintype S] :
    rightRegProb S = Con.coincidenceProb (rightRegCon S) :=
  rfl

/-- Lower bound for `rightRegProb`: `1 / |S / rightRegCon S| ≤ rightRegProb S`. -/
theorem one_div_card_le_rightRegProb (S : Type*) [Semigroup S] [Fintype S] [Nonempty S] :
    (1 : ℚ) / (Nat.card (rightRegCon S).Quotient : ℚ) ≤ rightRegProb S :=
  Con.one_div_card_le_coincidenceProb (rightRegCon S)

/-- Equality characterization for `rightRegProb`: `rightRegProb S = 1 / |S / rightRegCon S|`
if and only if every `rightRegCon S`-class has the same cardinality. -/
theorem rightRegProb_eq_one_div_card_iff (S : Type*) [Semigroup S] [Fintype S] [Nonempty S] :
    rightRegProb S = (1 : ℚ) / (Nat.card (rightRegCon S).Quotient : ℚ) ↔
      ∀ q₁ q₂ : (rightRegCon S).Quotient,
        Nat.card {a : S // (a : (rightRegCon S).Quotient) = q₁} =
          Nat.card {a : S // (a : (rightRegCon S).Quotient) = q₂} :=
  Con.coincidenceProb_eq_one_div_card_iff (rightRegCon S)

/-- Specialization of `rightRegProb_eq_one_div_card_iff` when `|S / rightRegCon S| = 2`. -/
theorem rightRegProb_eq_half_iff_of_card_eq_two (S : Type*) [Semigroup S] [Fintype S]
    (h2 : Nat.card (rightRegCon S).Quotient = 2) :
    rightRegProb S = 1 / 2 ↔
      ∀ q₁ q₂ : (rightRegCon S).Quotient,
        Nat.card {a : S // (a : (rightRegCon S).Quotient) = q₁} =
          Nat.card {a : S // (a : (rightRegCon S).Quotient) = q₂} :=
  Con.coincidenceProb_eq_half_iff_of_card_eq_two (rightRegCon S) h2

end RightRegProb

/-! ### Rees quotients, semilattices, and retract left-zero ideal extensions -/

section ReesAndRetract

/-- The Rees congruence determined by a bundled two-sided ideal `I` of `S`. -/
@[expose] def TwoSidedIdeal.reesCon {S : Type*} [Semigroup S]
    (I : TwoSidedIdeal S) : _root_.Con S :=
  semigroupReesCon I.isTwoSidedIdeal

/-- Definitional expansion of `PaperLib.Semigroup.TwoSidedIdeal.reesCon`. -/
lemma TwoSidedIdeal.reesCon_def {S : Type*} [Semigroup S] (I : TwoSidedIdeal S) :
    TwoSidedIdeal.reesCon I = semigroupReesCon I.isTwoSidedIdeal :=
  rfl

/-- Membership characterization for `PaperLib.Semigroup.TwoSidedIdeal.reesCon`. -/
@[simp]
theorem TwoSidedIdeal.reesCon_iff {S : Type*} [Semigroup S] {I : TwoSidedIdeal S} {a b : S} :
    TwoSidedIdeal.reesCon I a b ↔ a = b ∨ (a ∈ I ∧ b ∈ I) :=
  semigroupReesCon_iff

/-- A semigroup is a semilattice if it is a commutative band. -/
@[expose] def IsSemilatticeSemigroup (S : Type*) [Semigroup S] : Prop :=
  IsBand S ∧ ∀ a b : S, a * b = b * a

/-- Definitional expansion of `PaperLib.Semigroup.IsSemilatticeSemigroup`. -/
lemma isSemilatticeSemigroup_def (S : Type*) [Semigroup S] :
    IsSemilatticeSemigroup S = (IsBand S ∧ ∀ a b : S, a * b = b * a) :=
  rfl

/-- Characterization of `PaperLib.Semigroup.IsSemilatticeSemigroup`. -/
theorem isSemilatticeSemigroup_iff {S : Type*} [Semigroup S] :
    IsSemilatticeSemigroup S ↔ IsBand S ∧ ∀ a b : S, a * b = b * a :=
  Iff.rfl

/-- Every left zero semigroup is a band. -/
theorem IsLeftZeroSemigroup.isBand {S : Type*} [Semigroup S] (h : IsLeftZeroSemigroup S) :
    IsBand S :=
  fun e ↦ h e e

/-- Every right zero semigroup is a band. -/
theorem IsRightZeroSemigroup.isBand {S : Type*} [Semigroup S] (h : IsRightZeroSemigroup S) :
    IsBand S :=
  fun e ↦ h e e

/-- Every semilattice semigroup is a band. -/
theorem IsSemilatticeSemigroup.isBand {S : Type*} [Semigroup S] (h : IsSemilatticeSemigroup S) :
    IsBand S :=
  h.1

/-- For a nonempty two-sided ideal `I` of `S`, the Rees quotient `S / I` is a null semigroup
if and only if every product `x * y` in `S` belongs to `I`. -/
theorem isNullSemigroup_reesQuotient_iff {S : Type*} [Semigroup S] {I : TwoSidedIdeal S}
    (hne : (I : Set S).Nonempty) :
    IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal) ↔ ∀ x y : S, x * y ∈ I := by
  have h := isIdealExtensionByNull_iff_of_nonempty (S := S) (I := (I : Set S)) hne
  constructor
  · intro hnull
    exact (h.mp ⟨I.isTwoSidedIdeal, hnull⟩).2
  · intro hall
    obtain ⟨_, hnull⟩ := h.mpr ⟨I.isTwoSidedIdeal, hall⟩
    exact hnull

/-- A semigroup `S` is a retract ideal extension of a left zero semigroup by a null semigroup if
there exists a nonempty two-sided ideal `I` of `S` that is a left zero semigroup, a retract ideal
of `S`, and whose Rees quotient `S / I` is a null semigroup. -/
@[expose] def IsRetractLeftZeroByNull (S : Type*) [Semigroup S] : Prop :=
  ∃ I : TwoSidedIdeal S,
    (I : Set S).Nonempty ∧ IsLeftZeroSemigroup I ∧
      IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal) ∧ IsRetractIdeal I

/-- Definitional expansion of `PaperLib.Semigroup.IsRetractLeftZeroByNull`. -/
lemma isRetractLeftZeroByNull_def (S : Type*) [Semigroup S] :
    IsRetractLeftZeroByNull S =
      ∃ I : TwoSidedIdeal S,
        (I : Set S).Nonempty ∧ IsLeftZeroSemigroup I ∧
          IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal) ∧ IsRetractIdeal I :=
  rfl

/-- Characterization of `PaperLib.Semigroup.IsRetractLeftZeroByNull`. -/
theorem isRetractLeftZeroByNull_iff {S : Type*} [Semigroup S] :
    IsRetractLeftZeroByNull S ↔
      ∃ I : TwoSidedIdeal S,
        (I : Set S).Nonempty ∧ IsLeftZeroSemigroup I ∧
          IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal) ∧ IsRetractIdeal I :=
  Iff.rfl

/-- Equivalent formulation of `IsRetractLeftZeroByNull` in terms of `IsRetractIdealExtensionByNull`
on subsets of `S`. -/
theorem isRetractLeftZeroByNull_iff_exists_retractIdealExtensionByNull (S : Type*) [Semigroup S] :
    IsRetractLeftZeroByNull S ↔
      ∃ I : Set S, I.Nonempty ∧ IsRetractIdealExtensionByNull S I ∧
        ∀ x ∈ I, ∀ y ∈ I, x * y = x := by
  constructor
  · rintro ⟨I, hne, hI_lz, hI_null, hI_ret⟩
    refine ⟨(I : Set S), hne, ⟨⟨I.isTwoSidedIdeal, hI_null⟩,
      I.isRetractIdeal_iff_isRetractIdealSet.mp hI_ret⟩, ?_⟩
    intro x hx y hy
    exact congrArg Subtype.val (hI_lz ⟨x, hx⟩ ⟨y, hy⟩)
  · rintro ⟨I, hne, ⟨⟨hI, hI_null⟩, hI_ret⟩, hlz⟩
    let J : TwoSidedIdeal S := ofSet I hI
    refine ⟨J, hne, ?_, hI_null, J.isRetractIdeal_iff_isRetractIdealSet.mpr hI_ret⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext (hlz x hx y hy)

/-- A nonempty semigroup `S` has universal right regular kernel congruence `rightRegCon S = ⊤`
if and only if `S` is a retract ideal extension of a left zero semigroup by a null semigroup. -/
theorem rightRegCon_eq_top_iff (S : Type*) [Semigroup S] [Nonempty S] :
    rightRegCon S = ⊤ ↔ IsRetractLeftZeroByNull S := by
  constructor
  · intro htop
    have huniv : ∀ s a b : S, s * a = s * b := fun s a b ↦ by
      have hab : rightRegCon S a b := by rw [htop]; trivial
      exact (rightRegCon_iff.mp hab) s
    let I : TwoSidedIdeal S :=
      ofSet (sqSubsemigroup S : Set S) (isTwoSidedIdeal_sqSubsemigroup S)
    have hIne : (I : Set S).Nonempty := sqSubsemigroup_nonempty S
    have hI_lz : IsLeftZeroSemigroup I := by
      rintro ⟨_, u₁, v₁, rfl⟩ ⟨_, u₂, v₂, rfl⟩
      apply Subtype.ext
      calc
        (u₁ * v₁) * (u₂ * v₂) = u₁ * (v₁ * (u₂ * v₂)) := mul_assoc _ _ _
        _ = u₁ * v₁ := by rw [huniv u₁ (v₁ * (u₂ * v₂)) v₁]
    have hI_null : IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal) :=
      (isNullSemigroup_reesQuotient_iff hIne).mpr fun x y ↦ mul_mem_sqSubsemigroup x y
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let φ : S →ₙ* I :=
      { toFun := fun x ↦ ⟨x * s₀, mul_mem_sqSubsemigroup x s₀⟩
        map_mul' := fun x y ↦ by
          apply Subtype.ext
          change (x * y) * s₀ = (x * s₀) * (y * s₀)
          calc
            (x * y) * s₀ = x * (y * s₀) := mul_assoc x y s₀
            _ = x * (s₀ * (y * s₀)) := huniv x (y * s₀) (s₀ * (y * s₀))
            _ = (x * s₀) * (y * s₀) := (mul_assoc x s₀ (y * s₀)).symm }
    have hφ : IsRetractHom I φ := by
      rintro ⟨_, u, v, rfl⟩
      apply Subtype.ext
      change (u * v) * s₀ = u * v
      calc
        (u * v) * s₀ = u * (v * s₀) := mul_assoc u v s₀
        _ = u * v := huniv u (v * s₀) v
    exact ⟨I, hIne, hI_lz, hI_null, φ, hφ⟩
  · rintro ⟨I, hIne, hI_lz, hI_null, φ, hφ⟩
    have hall : ∀ x y : S, x * y ∈ I := (isNullSemigroup_reesQuotient_iff hIne).mp hI_null
    ext a b
    rw [rightRegCon_iff]
    refine ⟨fun _ ↦ trivial, fun _ s ↦ ?_⟩
    have h1 : (⟨s * a, hall s a⟩ : I) = φ s * φ a := by
      rw [← φ.map_mul, hφ ⟨s * a, hall s a⟩]
    have h2 : (⟨s * b, hall s b⟩ : I) = φ s * φ b := by
      rw [← φ.map_mul, hφ ⟨s * b, hall s b⟩]
    have h1' : s * a = (φ s : S) := by
      have := congrArg Subtype.val h1
      simpa [hI_lz (φ s) (φ a)] using this
    have h2' : s * b = (φ s : S) := by
      have := congrArg Subtype.val h2
      simpa [hI_lz (φ s) (φ b)] using this
    exact h1'.trans h2'.symm

/-- If a congruence class `q` of `rightRegCon S` is closed under multiplication, then the resulting
subsemigroup is a retract ideal extension of a left zero semigroup by a null semigroup. -/
theorem rightRegCon_class_retract_of_mul_closed {S : Type*} [Semigroup S]
    (q : (rightRegCon S).Quotient)
    (hmul : ∀ a b : S, (a : (rightRegCon S).Quotient) = q →
      (b : (rightRegCon S).Quotient) = q →
      ((a * b : S) : (rightRegCon S).Quotient) = q) :
    @IsRetractLeftZeroByNull {a : S // (a : (rightRegCon S).Quotient) = q}
      { mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 y.1 x.2 y.2⟩
        mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1) } := by
  let instA : _root_.Semigroup {a : S // (a : (rightRegCon S).Quotient) = q} :=
    { mul := fun x y ↦ ⟨x.1 * y.1, hmul x.1 y.1 x.2 y.2⟩
      mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1) }
  obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep q
  have : Nonempty {a : S // (a : (rightRegCon S).Quotient) = q} := ⟨⟨a₀, ha₀⟩⟩
  rw [← @rightRegCon_eq_top_iff _ instA _]
  apply _root_.Con.ext
  rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
  rw [@rightRegCon_iff _ instA]
  refine ⟨fun _ ↦ trivial, fun _ ⟨a, ha⟩ ↦ ?_⟩
  apply Subtype.ext
  have hrel : rightRegCon S a₁ a₂ := (rightRegCon S).eq.mp (ha₁.trans ha₂.symm)
  exact (rightRegCon_iff.mp hrel) a

/-- Structure of a retract ideal extension of a left zero semigroup `I` by a null semigroup:
the square `A²` and the set of idempotents of `A` both equal `I`, and multiplication in `A`
is given by `a₁ * a₂ = φ a₁` for the retraction `φ : A →ₙ* I`. -/
theorem retract_leftZero_extension_props {A : Type*} [Semigroup A] (I : TwoSidedIdeal A)
    (hI : IsLeftZeroSemigroup I) (hZ : IsNullSemigroup (ReesQuotient I.isTwoSidedIdeal))
    (φ : A →ₙ* I) (hφ : IsRetractHom I φ) :
    (Set.range (fun p : A × A ↦ p.1 * p.2) = (I : Set A)) ∧
    ({e : A | IsIdempotentElem e} = (I : Set A)) ∧
    (∀ a₁ a₂ : A, a₁ * a₂ = (φ a₁ : A)) := by
  by_cases hneA : Nonempty A
  · obtain ⟨a₀⟩ := hneA
    have hIne : (I : Set A).Nonempty := ⟨(φ a₀ : A), (φ a₀).2⟩
    have hall : ∀ x y : A, x * y ∈ I := (isNullSemigroup_reesQuotient_iff hIne).mp hZ
    have hprod : ∀ a₁ a₂ : A, a₁ * a₂ = (φ a₁ : A) := by
      intro a₁ a₂
      have h1 : (⟨a₁ * a₂, hall a₁ a₂⟩ : I) = φ a₁ * φ a₂ := by
        rw [← φ.map_mul, hφ ⟨a₁ * a₂, hall a₁ a₂⟩]
      have := congrArg Subtype.val h1
      simpa [hI (φ a₁) (φ a₂)] using this
    refine ⟨?_, ?_, hprod⟩
    · ext x
      simp only [Set.mem_range, Prod.exists, SetLike.mem_coe]
      refine ⟨?_, fun hx ↦ ⟨x, x, ?_⟩⟩
      · rintro ⟨a₁, a₂, rfl⟩
        exact hall a₁ a₂
      · exact congrArg Subtype.val (hI ⟨x, hx⟩ ⟨x, hx⟩)
    · ext e
      simp only [Set.mem_ofPred_eq, IsIdempotentElem, SetLike.mem_coe]
      refine ⟨fun he ↦ he ▸ hall e e, fun he ↦ ?_⟩
      exact congrArg Subtype.val (hI ⟨e, he⟩ ⟨e, he⟩)
  · have : IsEmpty A := not_nonempty_iff.mp hneA
    refine ⟨?_, ?_, fun a₁ ↦ isEmptyElim a₁⟩
    · ext x
      exact isEmptyElim x
    · ext e
      exact isEmptyElim e

end ReesAndRetract

/-! ### Quotient criteria for mediality and two-element left commutative semigroups -/

section MedialAndTwoElem

/-- A semigroup `S` is medial if and only if its quotient `S / rightRegCon S` is left
commutative. -/
theorem isMedial_iff_quotient_rightRegCon_isLeftCommutative (S : Type*) [Semigroup S] :
    IsMedial S ↔ IsLeftCommutative (rightRegCon S).Quotient := by
  constructor
  · intro hm x y a
    induction x using _root_.Con.induction_on with
    | H x =>
      induction y using _root_.Con.induction_on with
      | H y =>
        induction a using _root_.Con.induction_on with
        | H a =>
          simp only [← _root_.Con.coe_mul, _root_.Con.eq, rightRegCon_iff]
          intro s
          simpa only [mul_assoc] using hm s x y a
  · intro hlc a x y b
    have h := hlc x y b
    simp only [← _root_.Con.coe_mul, _root_.Con.eq, rightRegCon_iff] at h
    simpa only [mul_assoc] using h a

/-- A semigroup `S` is right commutative if and only if its quotient `S / rightRegCon S` is
commutative. -/
theorem isRightCommutative_iff_quotient_rightRegCon_comm (S : Type*) [Semigroup S] :
    IsRightCommutative S ↔ ∀ x y : (rightRegCon S).Quotient, x * y = y * x := by
  constructor
  · intro hrc x y
    induction x using _root_.Con.induction_on with
    | H x =>
      induction y using _root_.Con.induction_on with
      | H y =>
        simp only [← _root_.Con.coe_mul, _root_.Con.eq, rightRegCon_iff]
        intro a
        simpa only [mul_assoc] using hrc a x y
  · intro hcomm a x y
    have h := hcomm x y
    simp only [← _root_.Con.coe_mul, _root_.Con.eq, rightRegCon_iff] at h
    simpa only [mul_assoc] using h a

/-- Dual of `isMedial_iff_quotient_rightRegCon_isLeftCommutative`: a semigroup `S` is medial
if and only if its quotient `S / leftRegCon S` is right commutative. -/
theorem isMedial_iff_quotient_leftRegCon_isRightCommutative (S : Type*) [Semigroup S] :
    IsMedial S ↔ IsRightCommutative (leftRegCon S).Quotient := by
  constructor
  · intro hm a x y
    induction a using _root_.Con.induction_on with
    | H a =>
      induction x using _root_.Con.induction_on with
      | H x =>
        induction y using _root_.Con.induction_on with
        | H y =>
          simp only [← _root_.Con.coe_mul, _root_.Con.eq, leftRegCon_iff]
          intro b
          exact hm a x y b
  · intro hrc a x y b
    have h := hrc a x y
    simp only [← _root_.Con.coe_mul, _root_.Con.eq, leftRegCon_iff] at h
    exact h b

/-- Dual of `isRightCommutative_iff_quotient_rightRegCon_comm`: a semigroup `S` is left
commutative if and only if its quotient `S / leftRegCon S` is commutative. -/
theorem isLeftCommutative_iff_quotient_leftRegCon_comm (S : Type*) [Semigroup S] :
    IsLeftCommutative S ↔ ∀ x y : (leftRegCon S).Quotient, x * y = y * x := by
  constructor
  · intro hlc x y
    induction x using _root_.Con.induction_on with
    | H x =>
      induction y using _root_.Con.induction_on with
      | H y =>
        simp only [← _root_.Con.coe_mul, _root_.Con.eq, leftRegCon_iff]
        intro a
        exact hlc x y a
  · intro hcomm x y a
    have h := hcomm x y
    simp only [← _root_.Con.coe_mul, _root_.Con.eq, leftRegCon_iff] at h
    exact h a

/-- A nontrivial left zero semigroup is never left commutative. -/
theorem not_isLeftCommutative_of_isLeftZeroSemigroup {S : Type*} [Semigroup S] [Nontrivial S]
    (h : IsLeftZeroSemigroup S) : ¬ IsLeftCommutative S := by
  intro hlc
  obtain ⟨x, y, hne⟩ := exists_pair_ne S
  have h1 := hlc x y x
  rw [h x y, h x x, h y x, h y x] at h1
  exact hne h1

/-- Canonical two-element semilattice (`zero` absorbing, `one` identity). -/
inductive TwoElemSemilattice : Type
  /-- The absorbing zero element. -/
  | zero
  /-- The identity element. -/
  | one
  deriving DecidableEq

instance instFintypeTwoElemSemilattice : Fintype TwoElemSemilattice :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .one else .zero
      invFun := fun
        | .zero => false
        | .one => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instSemigroupTwoElemSemilattice : Semigroup TwoElemSemilattice where
  mul
    | .one, .one => .one
    | _, _ => .zero
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Canonical two-element null (zero) semigroup (`a * b = zero`). -/
inductive TwoElemZeroSemigroup : Type
  /-- The absorbing zero element. -/
  | zero
  /-- The non-zero element. -/
  | nonZero
  deriving DecidableEq

instance instFintypeTwoElemZeroSemigroup : Fintype TwoElemZeroSemigroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .nonZero else .zero
      invFun := fun
        | .zero => false
        | .nonZero => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instSemigroupTwoElemZeroSemigroup : Semigroup TwoElemZeroSemigroup where
  mul _ _ := .zero
  mul_assoc _ _ _ := rfl

/-- Canonical two-element group (`ℤ / 2ℤ`). -/
inductive TwoElemGroup : Type
  /-- The identity element. -/
  | one
  /-- The non-identity involution element. -/
  | inv
  deriving DecidableEq

instance instFintypeTwoElemGroup : Fintype TwoElemGroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .inv else .one
      invFun := fun
        | .one => false
        | .inv => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instSemigroupTwoElemGroup : Semigroup TwoElemGroup where
  mul
    | .one, x => x
    | x, .one => x
    | .inv, .inv => .one
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Canonical two-element right zero semigroup (`a * b = b`). -/
inductive TwoElemRightZeroSemigroup : Type
  /-- The first element. -/
  | fst
  /-- The second element. -/
  | snd
  deriving DecidableEq

instance instFintypeTwoElemRightZeroSemigroup : Fintype TwoElemRightZeroSemigroup :=
  Fintype.ofEquiv Bool
    { toFun := fun b ↦ if b then .snd else .fst
      invFun := fun
        | .fst => false
        | .snd => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance instSemigroupTwoElemRightZeroSemigroup :
    Semigroup TwoElemRightZeroSemigroup where
  mul _ b := b
  mul_assoc _ _ _ := rfl

/-- Canonical multiplicative isomorphism between `TwoElemRightZeroSemigroup` and
`RightZeroSemigroup Bool`. -/
@[expose] def TwoElemRightZeroSemigroup.mulEquivRightZeroBool :
    TwoElemRightZeroSemigroup ≃* RightZeroSemigroup Bool where
  toFun
    | .fst => ⟨false⟩
    | .snd => ⟨true⟩
  invFun
    | ⟨false⟩ => .fst
    | ⟨true⟩ => .snd
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨b⟩; cases b <;> rfl
  map_mul' a b := by cases a <;> cases b <;> rfl

private def boolMulTable (b₀₀ b₀₁ b₁₀ b₁₁ : Bool) : Bool → Bool → Bool
  | false, false => b₀₀
  | false, true => b₀₁
  | true, false => b₁₀
  | true, true => b₁₁

private lemma boolMulTable_leftComm_classification (b₀₀ b₀₁ b₁₀ b₁₁ : Bool)
    (hass : ∀ x y z : Bool,
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) z =
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ y z))
    (hlc : ∀ x y a : Bool,
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) a =
      boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ y x) a) :
    (∃ f : Bool → TwoElemSemilattice, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemZeroSemigroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemGroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) ∨
    (∃ f : Bool → TwoElemRightZeroSemigroup, Function.Bijective f ∧
      ∀ x y, f (boolMulTable b₀₀ b₀₁ b₁₀ b₁₁ x y) = f x * f y) := by
  revert b₀₀ b₀₁ b₁₀ b₁₁ hass hlc
  decide

private noncomputable def mulEquivOfBoolTable {Q T : Type*} [Mul Q] [Mul T]
    (e : Bool ≃ Q) (f : Bool → T) (hbij : Function.Bijective f)
    (hmul : ∀ x y, f (e.symm (e x * e y)) = f x * f y) : Q ≃* T where
  toEquiv := e.symm.trans (Equiv.ofBijective f hbij)
  map_mul' x y := by
    change f (e.symm (x * y)) = f (e.symm x) * f (e.symm y)
    rw [← hmul (e.symm x) (e.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Classification of two-element left commutative semigroups: every two-element left commutative
semigroup is isomorphic to `TwoElemSemilattice`, `TwoElemZeroSemigroup`, `TwoElemGroup`, or
`TwoElemRightZeroSemigroup`. -/
theorem two_elem_isLeftCommutative_classification (Q : Type*) [Semigroup Q]
    (hcard : Nat.card Q = 2) (hlc : IsLeftCommutative Q) :
    Nonempty (Q ≃* TwoElemSemilattice) ∨
    Nonempty (Q ≃* TwoElemZeroSemigroup) ∨
    Nonempty (Q ≃* TwoElemGroup) ∨
    Nonempty (Q ≃* TwoElemRightZeroSemigroup) := by
  classical
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype Q := Fintype.ofFinite Q
  have hfcard : (Finset.univ : Finset Q).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp hfcard
  have hcases : ∀ x : Q, x = u ∨ x = v := fun x ↦ by
    have hx : x ∈ (Finset.univ : Finset Q) := Finset.mem_univ x
    rw [huniv] at hx
    simpa using hx
  let e : Bool ≃ Q :=
    { toFun := fun b ↦ if b then v else u
      invFun := fun x ↦ if x = u then false else true
      left_inv := fun b ↦ by cases b <;> simp [huv.symm]
      right_inv := fun x ↦ by
        rcases hcases x with rfl | rfl <;> simp [huv.symm] }
  let op : Bool → Bool → Bool := fun x y ↦ e.symm (e x * e y)
  have hop_eq :
      op = boolMulTable (op false false) (op false true) (op true false) (op true true) := by
    funext x y
    cases x <;> cases y <;> rfl
  have hass : ∀ x y z : Bool, op (op x y) z = op x (op y z) := fun x y z ↦ by
    dsimp only [op]
    rw [Equiv.apply_symm_apply e, Equiv.apply_symm_apply e]
    exact congrArg e.symm (mul_assoc (e x) (e y) (e z))
  have hlcB : ∀ x y a : Bool, op (op x y) a = op (op y x) a := fun x y a ↦ by
    dsimp only [op]
    rw [Equiv.apply_symm_apply e, Equiv.apply_symm_apply e]
    exact congrArg e.symm (hlc (e x) (e y) (e a))
  rw [hop_eq] at hass hlcB
  rcases boolMulTable_leftComm_classification _ _ _ _ hass hlcB with
    ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩ | ⟨f, hbij, hmul⟩
  · exact Or.inl ⟨mulEquivOfBoolTable e f hbij fun x y ↦ by
      change f (op x y) = f x * f y; rw [hop_eq]; exact hmul x y⟩
  · exact Or.inr <| Or.inl ⟨mulEquivOfBoolTable e f hbij fun x y ↦ by
      change f (op x y) = f x * f y; rw [hop_eq]; exact hmul x y⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨mulEquivOfBoolTable e f hbij fun x y ↦ by
      change f (op x y) = f x * f y; rw [hop_eq]; exact hmul x y⟩
  · exact Or.inr <| Or.inr <| Or.inr ⟨mulEquivOfBoolTable e f hbij fun x y ↦ by
      change f (op x y) = f x * f y; rw [hop_eq]; exact hmul x y⟩

private lemma rightRegProb_eq_half_of_card_two {S : Type*} [Semigroup S] [Fintype S]
    (hcard : Fintype.card S = 2) (hfilt : ∀ a b : S, rightRegCon S a b → a = b) :
    rightRegProb S = 1 / 2 := by
  classical
  rw [rightRegProb_def, Con.coincidenceProb]
  have heq : (Finset.univ.filter fun p : S × S ↦ rightRegCon S p.1 p.2) =
      Finset.univ.filter fun p : S × S ↦ p.1 = p.2 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hfilt a b, fun hab ↦ hab ▸ (rightRegCon S).refl a⟩
  have hdiag : (Finset.univ.filter fun p : S × S ↦ p.1 = p.2).card = 2 := by
    have : (Finset.univ.filter fun p : S × S ↦ p.1 = p.2) =
        Finset.univ.image (fun a : S ↦ (a, a)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, hcard]
  rw [heq, hdiag, hcard]
  norm_num

private theorem exists_nontrivial_translation_medial_witnesses :
    (Nontrivial (LeftZeroSemigroup Bool) ∧
      IsRetractLeftZeroByNull (LeftZeroSemigroup Bool) ∧
      IsRightCommutative (LeftZeroSemigroup Bool) ∧
      IsMedial (LeftZeroSemigroup Bool) ∧
      ¬ IsLeftCommutative (LeftZeroSemigroup Bool)) ∧
    (Nontrivial TwoElemRightZeroSemigroup ∧
      IsLeftCommutative TwoElemRightZeroSemigroup ∧
      IsMedial TwoElemRightZeroSemigroup ∧
      ¬ IsRightCommutative TwoElemRightZeroSemigroup ∧
      rightRegProb TwoElemRightZeroSemigroup = 1 / 2) ∧
    (Nontrivial TwoElemSemilattice ∧
      IsSemilatticeSemigroup TwoElemSemilattice ∧
      rightRegProb TwoElemSemilattice = 1 / 2) ∧
    (Nontrivial TwoElemZeroSemigroup ∧
      IsNullSemigroup TwoElemZeroSemigroup ∧
      IsRetractLeftZeroByNull TwoElemZeroSemigroup ∧
      rightRegProb TwoElemZeroSemigroup = 1) := by
  have hLZ_top : rightRegCon (LeftZeroSemigroup Bool) = ⊤ := by
    ext a b
    rw [rightRegCon_iff]
    exact ⟨fun _ ↦ trivial, fun _ s ↦ rfl⟩
  have hLZ_ret : IsRetractLeftZeroByNull (LeftZeroSemigroup Bool) :=
    (rightRegCon_eq_top_iff (LeftZeroSemigroup Bool)).mp hLZ_top
  have hLZ_rc : IsRightCommutative (LeftZeroSemigroup Bool) := fun _ _ _ ↦ rfl
  have hLZ_not_lc : ¬ IsLeftCommutative (LeftZeroSemigroup Bool) :=
    not_isLeftCommutative_of_isLeftZeroSemigroup (isLeftZeroSemigroup Bool)
  have hRZ_nt : Nontrivial TwoElemRightZeroSemigroup :=
    ⟨⟨.fst, .snd, by decide⟩⟩
  have hRZ_lc : IsLeftCommutative TwoElemRightZeroSemigroup := fun _ _ _ ↦ rfl
  have hRZ_not_rc : ¬ IsRightCommutative TwoElemRightZeroSemigroup := by
    intro hrc
    exact absurd (hrc .fst .fst .snd) (by decide)
  have hRZ_prob : rightRegProb TwoElemRightZeroSemigroup = 1 / 2 :=
    rightRegProb_eq_half_of_card_two (by decide) fun _ _ h ↦ (rightRegCon_iff.mp h) .fst
  have hSL_nt : Nontrivial TwoElemSemilattice :=
    ⟨⟨.zero, .one, by decide⟩⟩
  have hSL_sl : IsSemilatticeSemigroup TwoElemSemilattice :=
    ⟨fun x ↦ by cases x <;> rfl, fun a b ↦ by cases a <;> cases b <;> rfl⟩
  have hSL_prob : rightRegProb TwoElemSemilattice = 1 / 2 :=
    rightRegProb_eq_half_of_card_two (by decide) fun a b h ↦ by
      have := (rightRegCon_iff.mp h) .one
      cases a <;> cases b <;> first | rfl | exact absurd this (by decide)
  have hZ_nt : Nontrivial TwoElemZeroSemigroup :=
    ⟨⟨.zero, .nonZero, by decide⟩⟩
  have hZ_null : IsNullSemigroup TwoElemZeroSemigroup := ⟨.zero, fun _ _ ↦ rfl⟩
  have hZ_top : rightRegCon TwoElemZeroSemigroup = ⊤ := by
    ext a b
    simp only [rightRegCon_iff]
    exact ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩
  have hZ_ret : IsRetractLeftZeroByNull TwoElemZeroSemigroup :=
    (rightRegCon_eq_top_iff TwoElemZeroSemigroup).mp hZ_top
  have hZ_prob : rightRegProb TwoElemZeroSemigroup = 1 := by
    classical
    rw [rightRegProb_def, Con.coincidenceProb]
    have hcard : Fintype.card TwoElemZeroSemigroup = 2 := by decide
    have hfilt : (Finset.univ.filter fun p : TwoElemZeroSemigroup × TwoElemZeroSemigroup ↦
        rightRegCon TwoElemZeroSemigroup p.1 p.2).card = 4 := by
      have heq : (Finset.univ.filter fun p : TwoElemZeroSemigroup × TwoElemZeroSemigroup ↦
          rightRegCon TwoElemZeroSemigroup p.1 p.2) = Finset.univ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rightRegCon_iff]
        exact ⟨fun _ ↦ trivial, fun _ _ ↦ rfl⟩
      rw [heq]
      decide
    rw [hfilt, hcard]
    norm_num
  exact ⟨⟨inferInstance, hLZ_ret, hLZ_rc, hLZ_rc.isMedial, hLZ_not_lc⟩,
    ⟨hRZ_nt, hRZ_lc, hRZ_lc.isMedial, hRZ_not_rc, hRZ_prob⟩,
    ⟨hSL_nt, hSL_sl, hSL_prob⟩,
    ⟨hZ_nt, hZ_null, hZ_ret, hZ_prob⟩⟩

end MedialAndTwoElem

end Semigroup

end PaperLib
