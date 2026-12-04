module

public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix
import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Idempotents.Corner.Jacobson

/-!
# Quasi-Nilpotent Elements, Rationally Closed Subrings, Corners, and Radical Quotients

Over an associative unital ring `R` (not assumed commutative), an element `a : R` is
*quasi-nilpotent* (`PaperLib.Ring.IsQuasinilpotent a`, imported from
`PaperLib.RingTheory.Jacobson.DeltaRadical.Defs`) if `1 + a * x` (equivalently `1 - a * x`) is a
unit in `R` for every `x : R` commuting with `a` (`Commute a x`). Over a commutative ring `C`,
quasi-nilpotence coincides with membership in the Jacobson radical `Ring.jacobson C`, whereas over
general noncommutative rings both the set of nilpotent elements and `Ring.jacobson R` are strictly
contained in the set of quasi-nilpotent elements.

This module extends the core predicate `PaperLib.Ring.IsQuasinilpotent` with elementwise
`Commute`-based characterizations and structural permanence results:

* **Elementwise API and radical comparisons**: four symmetric `Commute`-based `1 ± a * x` /
  `1 ± x * a` characterizations (`PaperLib.Ring.isQuasinilpotent_iff_commute`,
  `PaperLib.Ring.isQuasinilpotent_iff_commute_mul_left`,
  `PaperLib.Ring.isQuasinilpotent_iff_one_add`,
  `PaperLib.Ring.isQuasinilpotent_iff_one_add_mul_left`), behavior on `0`, `1`, units, and
  negation, commutative equivalence with `Ring.jacobson C`
  (`PaperLib.Ring.isQuasinilpotent_iff_mem_jacobson`), and invariance under unit conjugation,
  opposite rings (`PaperLib.Ring.isQuasinilpotent_op_iff`,
  `PaperLib.Ring.isQuasinilpotent_unop_iff`), and binary and arbitrary direct products
  (`PaperLib.Prod.isQuasinilpotent_iff`, `PaperLib.Pi.isQuasinilpotent_iff`).
* **Rationally closed subrings**: inverse-closed unital subrings
  (`PaperLib.Subring.IsRationallyClosed`, expressing $U(R) \cap S = U(S)$), closure under
  composition (`PaperLib.Subring.IsRationallyClosed.trans`), sections of ring homomorphisms
  (`PaperLib.Subring.isRationallyClosed_range_of_leftInverse`), rational closure of the center
  (`PaperLib.Subring.isRationallyClosed_center`), descent of quasi-nilpotence to rationally closed
  subrings (`PaperLib.Subring.IsRationallyClosed.isQuasinilpotent_of_coe`), and membership of
  central quasi-nilpotent elements in `Ring.jacobson (Subring.center R)`
  (`PaperLib.Ring.mem_jacobson_center_of_isQuasinilpotent`).
* **Idempotent corners and radical quotients**: two-way corner persistence
  `PaperLib.Ring.IsQuasinilpotent c ↔ PaperLib.Ring.IsQuasinilpotent c.1` on `he.Corner` for any
  idempotent `e` (`PaperLib.IsIdempotentElem.isQuasinilpotent_corner_iff`), and reflection of
  quasi-nilpotence from `R ⧸ I` to `R` modulo any two-sided ideal `I ≤ Ring.jacobson R`
  (`PaperLib.Ring.isQuasinilpotent_of_quotient_of_le_jacobson`,
  `PaperLib.Ring.isQuasinilpotent_of_quotient_jacobson`).
* **Concrete non-vacuity and strict separation witnesses**: positive and negative checks on
  `ZMod 4`, strict separation `Ring.jacobson R ⊊ {a | PaperLib.Ring.IsQuasinilpotent a}` via the
  elementary matrix `E₀₁` in `Matrix (Fin 2) (Fin 2) ℚ`, and strict separation
  `{a | IsNilpotent a} ⊊ {a | PaperLib.Ring.IsQuasinilpotent a}` via `X` in `PowerSeries ℚ`.

## Main definitions

* `PaperLib.Subring.IsRationallyClosed`: inverse-closed unital subrings ($U(R) \cap S = U(S)$).

## Main results

* `PaperLib.Ring.isQuasinilpotent_iff_commute`,
  `PaperLib.Ring.isQuasinilpotent_iff_commute_mul_left`,
  `PaperLib.Ring.isQuasinilpotent_iff_one_add`,
  `PaperLib.Ring.isQuasinilpotent_iff_one_add_mul_left`:
  `Commute`-based characterizations of `PaperLib.Ring.IsQuasinilpotent`.
* `PaperLib.Ring.IsQuasinilpotent.isUnit_one_sub`,
  `PaperLib.Ring.IsQuasinilpotent.isUnit_one_add`,
  `PaperLib.Ring.isQuasinilpotent_zero`, `PaperLib.Ring.isQuasinilpotent_of_subsingleton`,
  `PaperLib.Ring.IsQuasinilpotent.not_isUnit`, `PaperLib.Ring.not_isQuasinilpotent_of_isUnit`,
  `PaperLib.Ring.not_isQuasinilpotent_one`, `PaperLib.Ring.IsQuasinilpotent.neg`,
  `PaperLib.Ring.isQuasinilpotent_neg_iff`, `PaperLib.Ring.isQuasinilpotent_iff_mem_jacobson`:
  elementary properties and commutative radical characterization.
* `PaperLib.Ring.isQuasinilpotent_conj_iff`, `PaperLib.Ring.isQuasinilpotent_inv_conj_iff`,
  `PaperLib.Ring.isQuasinilpotent_op_iff`, `PaperLib.Ring.isQuasinilpotent_unop_iff`,
  `PaperLib.Prod.isQuasinilpotent_iff`, `PaperLib.Pi.isQuasinilpotent_iff`: invariance under
  conjugation, opposite rings, and products.
* `PaperLib.Subring.isRationallyClosed_def`, `PaperLib.Subring.isRationallyClosed_iff`,
  `PaperLib.Subring.IsRationallyClosed.isUnit_coe_iff`, `PaperLib.Subring.isRationallyClosed_top`,
  `PaperLib.Subring.IsRationallyClosed.trans`,
  `PaperLib.Subring.isRationallyClosed_range_of_leftInverse`,
  `PaperLib.Subring.isRationallyClosed_center`,
  `PaperLib.Subring.IsRationallyClosed.isQuasinilpotent_of_coe`,
  `PaperLib.Ring.mem_jacobson_center_of_isQuasinilpotent`: rationally closed subrings and descent of
  quasi-nilpotence.
* `PaperLib.IsIdempotentElem.isQuasinilpotent_corner_iff`,
  `PaperLib.Ring.isQuasinilpotent_of_quotient_of_le_jacobson`,
  `PaperLib.Ring.isQuasinilpotent_of_quotient_jacobson`: idempotent corner equivalence and lifting
  modulo two-sided ideals contained in `Ring.jacobson R`.
* `PaperLib.ZMod.isQuasinilpotent_two_four`, `PaperLib.ZMod.not_isQuasinilpotent_three_four`,
  `PaperLib.Matrix.isQuasinilpotent_single_zero_one_rat`,
  `PaperLib.Matrix.single_zero_one_notMem_jacobson_rat`,
  `PaperLib.PowerSeries.isQuasinilpotent_X_rat`, `PaperLib.PowerSeries.not_isNilpotent_X_rat`:
  concrete witnesses.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics, Springer,
  2001, DOI `10.1007/978-1-4419-8616-0`.
* N. Jacobson, *Structure of Rings*, American Mathematical Society, 1956.
* R. Harte, *Invertibility and Singularity for Bounded Linear Operators*, Marcel Dekker, 1988,
  ISBN `978-0-8247-7754-8`.
-/

public section

namespace PaperLib

/-! ### 1. Quasi-nilpotent elements and elementary properties -/

namespace Ring

section Basic

variable {R : Type*} [Ring R]

/-- `Commute`-based characterization of `PaperLib.Ring.IsQuasinilpotent`: `a` is quasi-nilpotent if
and only if `1 - a * x` is a unit whenever `Commute a x`. -/
theorem isQuasinilpotent_iff_commute {a : R} :
    PaperLib.Ring.IsQuasinilpotent a ↔ ∀ x : R, Commute a x → IsUnit (1 - a * x) := by
  rw [PaperLib.Ring.isQuasinilpotent_iff_one_sub]
  exact ⟨fun h x hx ↦ h x (PaperLib.Ring.mem_commutant_iff_commute.mpr hx),
    fun h x hx ↦ h x (PaperLib.Ring.mem_commutant_iff_commute.mp hx)⟩

/-- Left-multiplied `Commute`-based characterization of `PaperLib.Ring.IsQuasinilpotent`: `a` is
quasi-nilpotent if and only if `1 - x * a` is a unit whenever `Commute x a`. -/
theorem isQuasinilpotent_iff_commute_mul_left {a : R} :
    PaperLib.Ring.IsQuasinilpotent a ↔ ∀ x : R, Commute x a → IsUnit (1 - x * a) :=
  isQuasinilpotent_iff_commute.trans
    ⟨fun ha x hx ↦ hx.eq ▸ ha x hx.symm, fun ha x hx ↦ hx.eq.symm ▸ ha x hx.symm⟩

/-- Additive `Commute`-based characterization of `PaperLib.Ring.IsQuasinilpotent`: `a` is
quasi-nilpotent if and only if `1 + a * x` is a unit whenever `Commute a x`. -/
theorem isQuasinilpotent_iff_one_add {a : R} :
    PaperLib.Ring.IsQuasinilpotent a ↔ ∀ x : R, Commute a x → IsUnit (1 + a * x) := by
  rw [PaperLib.Ring.isQuasinilpotent_iff]
  exact ⟨fun h x hx ↦ h x (PaperLib.Ring.mem_commutant_iff_commute.mpr hx),
    fun h x hx ↦ h x (PaperLib.Ring.mem_commutant_iff_commute.mp hx)⟩

/-- Left-multiplied additive `Commute`-based characterization of `PaperLib.Ring.IsQuasinilpotent`:
`a` is quasi-nilpotent if and only if `1 + x * a` is a unit whenever `Commute x a`. -/
theorem isQuasinilpotent_iff_one_add_mul_left {a : R} :
    PaperLib.Ring.IsQuasinilpotent a ↔ ∀ x : R, Commute x a → IsUnit (1 + x * a) :=
  isQuasinilpotent_iff_one_add.trans
    ⟨fun ha x hx ↦ hx.eq ▸ ha x hx.symm, fun ha x hx ↦ hx.eq.symm ▸ ha x hx.symm⟩

/-- If `a` is quasi-nilpotent in `R`, then `1 - a` is a unit in `R`. -/
theorem IsQuasinilpotent.isUnit_one_sub {a : R} (ha : PaperLib.Ring.IsQuasinilpotent a) :
    IsUnit (1 - a) := by
  simpa only [mul_one] using isQuasinilpotent_iff_commute.mp ha 1 (Commute.one_right a)

/-- If `a` is quasi-nilpotent in `R`, then `1 + a` is a unit in `R`. -/
theorem IsQuasinilpotent.isUnit_one_add {a : R} (ha : PaperLib.Ring.IsQuasinilpotent a) :
    IsUnit (1 + a) := by
  simpa only [mul_one] using isQuasinilpotent_iff_one_add.mp ha 1 (Commute.one_right a)

/-- Zero is quasi-nilpotent in every ring. -/
theorem isQuasinilpotent_zero : PaperLib.Ring.IsQuasinilpotent (0 : R) :=
  isQuasinilpotent_iff_commute.mpr fun x _ ↦ by simp

/-- In a subsingleton ring, every element is quasi-nilpotent. -/
theorem isQuasinilpotent_of_subsingleton [Subsingleton R] (a : R) :
    PaperLib.Ring.IsQuasinilpotent a :=
  Subsingleton.elim a 0 ▸ isQuasinilpotent_zero

/-- In a nontrivial ring, no quasi-nilpotent element is a unit. -/
theorem IsQuasinilpotent.not_isUnit [Nontrivial R] {a : R}
    (ha : PaperLib.Ring.IsQuasinilpotent a) : ¬ IsUnit a := by
  rintro ⟨u, rfl⟩
  have hcomm : Commute (u : R) (↑u⁻¹ : R) := by
    change (u : R) * ↑u⁻¹ = ↑u⁻¹ * (u : R)
    rw [Units.mul_inv, Units.inv_mul]
  have hu : IsUnit (1 - (u : R) * ↑u⁻¹) := isQuasinilpotent_iff_commute.mp ha (↑u⁻¹) hcomm
  rw [Units.mul_inv, sub_self] at hu
  exact not_isUnit_zero hu

/-- In a nontrivial ring, no unit is quasi-nilpotent. -/
theorem not_isQuasinilpotent_of_isUnit [Nontrivial R] {u : R} (hu : IsUnit u) :
    ¬ PaperLib.Ring.IsQuasinilpotent u :=
  fun hq ↦ IsQuasinilpotent.not_isUnit hq hu

/-- In a nontrivial ring, `1` is not quasi-nilpotent. -/
theorem not_isQuasinilpotent_one [Nontrivial R] : ¬ PaperLib.Ring.IsQuasinilpotent (1 : R) :=
  not_isQuasinilpotent_of_isUnit isUnit_one

/-- Negation preserves quasi-nilpotence. -/
theorem IsQuasinilpotent.neg {a : R} (ha : PaperLib.Ring.IsQuasinilpotent a) :
    PaperLib.Ring.IsQuasinilpotent (-a) := by
  rw [isQuasinilpotent_iff_commute]
  intro x hx
  rw [neg_mul, sub_neg_eq_add]
  exact isQuasinilpotent_iff_one_add.mp ha x (Commute.neg_left_iff.mp hx)

/-- `-a` is quasi-nilpotent if and only if `a` is quasi-nilpotent. -/
@[grind =]
theorem isQuasinilpotent_neg_iff {a : R} :
    PaperLib.Ring.IsQuasinilpotent (-a) ↔ PaperLib.Ring.IsQuasinilpotent a :=
  ⟨fun h ↦ neg_neg a ▸ IsQuasinilpotent.neg h, IsQuasinilpotent.neg⟩

end Basic

section CommRing

variable {C : Type*} [CommRing C]

/-- Over a commutative ring `C`, an element is quasi-nilpotent if and only if it belongs to the
Jacobson radical `Ring.jacobson C`. -/
theorem isQuasinilpotent_iff_mem_jacobson {c : C} :
    PaperLib.Ring.IsQuasinilpotent c ↔ c ∈ Ring.jacobson C := by
  rw [isQuasinilpotent_iff_one_add, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  exact ⟨fun h x ↦ h x (Commute.all c x), fun h x _ ↦ h x⟩

end CommRing

end Ring

/-! ### 2. Conjugation, opposite rings, and direct products -/

namespace Ring

section Conj

variable {R : Type*} [Ring R]

/-- Inner automorphism `x ↦ u * x * u⁻¹` of a ring `R` attached to a unit `u : Rˣ`. -/
private def conjRingEquiv (u : Rˣ) : R ≃+* R where
  toFun x := (u : R) * x * ↑u⁻¹
  invFun x := (↑u⁻¹ : R) * x * u
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]

/-- Conjugating `a : R` by a unit `u : Rˣ` preserves and reflects quasi-nilpotence. -/
theorem isQuasinilpotent_conj_iff (u : Rˣ) {a : R} :
    PaperLib.Ring.IsQuasinilpotent ((u : R) * a * ↑u⁻¹) ↔ PaperLib.Ring.IsQuasinilpotent a :=
  PaperLib.RingEquiv.isQuasinilpotent_iff (conjRingEquiv u)

/-- Inverse conjugation `u⁻¹ * a * u` by a unit `u : Rˣ` preserves and reflects quasi-nilpotence. -/
theorem isQuasinilpotent_inv_conj_iff (u : Rˣ) {a : R} :
    PaperLib.Ring.IsQuasinilpotent ((↑u⁻¹ : R) * a * u) ↔ PaperLib.Ring.IsQuasinilpotent a :=
  PaperLib.RingEquiv.isQuasinilpotent_iff (conjRingEquiv u⁻¹)

/-- `MulOpposite.op a` is quasi-nilpotent in `Rᵐᵒᵖ` if and only if `a` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_op_iff {a : R} :
    PaperLib.Ring.IsQuasinilpotent (MulOpposite.op a) ↔ PaperLib.Ring.IsQuasinilpotent a := by
  rw [isQuasinilpotent_iff_commute, isQuasinilpotent_iff_commute_mul_left]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hcomm : Commute (MulOpposite.op a) (MulOpposite.op x) := by
      simpa only [Commute, SemiconjBy, ← MulOpposite.op_mul, MulOpposite.op_inj] using hx
    have hu : IsUnit (MulOpposite.op (1 - x * a)) := by
      simpa only [MulOpposite.op_sub, MulOpposite.op_one, MulOpposite.op_mul] using
        h (MulOpposite.op x) hcomm
    exact isUnit_op.mp hu
  · have hcomm : Commute y.unop a := by
      simpa only [Commute, SemiconjBy, MulOpposite.unop_mul, MulOpposite.unop_op] using
        congrArg MulOpposite.unop hy
    have hu : IsUnit (MulOpposite.op (1 - y.unop * a)) :=
      isUnit_op.mpr (h y.unop hcomm)
    simpa only [MulOpposite.op_sub, MulOpposite.op_one, MulOpposite.op_mul,
      MulOpposite.op_unop] using hu

/-- `MulOpposite.unop a` is quasi-nilpotent in `R` if and only if `a` is quasi-nilpotent in
`Rᵐᵒᵖ`. -/
theorem isQuasinilpotent_unop_iff {a : Rᵐᵒᵖ} :
    PaperLib.Ring.IsQuasinilpotent (MulOpposite.unop a) ↔ PaperLib.Ring.IsQuasinilpotent a :=
  (isQuasinilpotent_op_iff (a := a.unop)).symm

end Conj

end Ring

namespace Prod

section Quasinilpotent

variable {R S : Type*} [Ring R] [Ring S]

/-- An element `p` of a binary product ring `R × S` is quasi-nilpotent if and only if both
components `p.1` and `p.2` are quasi-nilpotent. -/
@[grind =]
theorem isQuasinilpotent_iff {p : R × S} :
    PaperLib.Ring.IsQuasinilpotent p ↔
      PaperLib.Ring.IsQuasinilpotent p.1 ∧ PaperLib.Ring.IsQuasinilpotent p.2 := by
  simp only [Ring.isQuasinilpotent_iff_commute]
  refine ⟨fun hp ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨hp₁, hp₂⟩ q hq ↦ ?_⟩
  · have hcomm : Commute p (x, 0) := Prod.ext hx (by simp)
    exact (Prod.isUnit_iff.mp (hp (x, 0) hcomm)).1
  · have hcomm : Commute p (0, y) := Prod.ext (by simp) hy
    exact (Prod.isUnit_iff.mp (hp (0, y) hcomm)).2
  · exact Prod.isUnit_iff.mpr
      ⟨hp₁ q.1 (congrArg Prod.fst hq), hp₂ q.2 (congrArg Prod.snd hq)⟩

end Quasinilpotent

end Prod

namespace Pi

section Quasinilpotent

variable {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]

/-- An element `f` of an arbitrary direct product of rings `∀ i, A i` is quasi-nilpotent if and only
if every coordinate `f i` is quasi-nilpotent. -/
theorem isQuasinilpotent_iff {f : ∀ i, A i} :
    PaperLib.Ring.IsQuasinilpotent f ↔ ∀ i, PaperLib.Ring.IsQuasinilpotent (f i) := by
  simp only [Ring.isQuasinilpotent_iff_commute]
  refine ⟨fun hf i x hx ↦ ?_, fun hf g hg ↦ ?_⟩
  · classical
    have hcomm : Commute f (Pi.single i x) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simpa only [Pi.mul_apply, Pi.single_eq_same] using hx.eq
      · simp [hji]
    have hu := Pi.isUnit_iff.mp (hf (Pi.single i x) hcomm) i
    simpa only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Pi.single_eq_same] using hu
  · exact Pi.isUnit_iff.mpr fun i ↦ hf i (g i) (congr_fun hg i)

end Quasinilpotent

end Pi

/-! ### 3. Rationally closed subrings and central descent -/

namespace Subring

section IsRationallyClosed

variable {R : Type*} [Ring R]

/-- A unital subring `S` of a ring `R` is *rationally closed* ($U(R) \cap S = U(S)$) if every
element of `S` that is invertible in the ambient ring `R` is already invertible in `S`. -/
@[expose] def IsRationallyClosed (S : Subring R) : Prop :=
  ∀ ⦃s : S⦄, IsUnit (s : R) → IsUnit s

/-- Definitional equality for `PaperLib.Subring.IsRationallyClosed`. -/
theorem isRationallyClosed_def (S : Subring R) :
    IsRationallyClosed S = ∀ ⦃s : S⦄, IsUnit (s : R) → IsUnit s := rfl

/-- Unfolding characterization of `PaperLib.Subring.IsRationallyClosed`. -/
@[grind =]
theorem isRationallyClosed_iff {S : Subring R} :
    IsRationallyClosed S ↔ ∀ ⦃s : S⦄, IsUnit (s : R) → IsUnit s := Iff.rfl

/-- For a rationally closed subring `S` of `R` and `s : S`, `(s : R)` is a unit in `R` if and only
if `s` is a unit in `S`. -/
theorem IsRationallyClosed.isUnit_coe_iff {S : Subring R} (hS : IsRationallyClosed S) {s : S} :
    IsUnit (s : R) ↔ IsUnit s :=
  ⟨fun hs ↦ hS hs, fun hs ↦ hs.map S.subtype⟩

/-- The top subring `⊤ : Subring R` is rationally closed in `R`. -/
theorem isRationallyClosed_top : IsRationallyClosed (⊤ : Subring R) :=
  fun s hs ↦ by
    have htop : Subring.topEquiv.symm (s : R) = s := Subtype.ext rfl
    exact htop ▸ hs.map Subring.topEquiv.symm

/-- Transitivity of rational closure along nested subrings: if `S` is a rationally closed subring of
`R` and `T` is a rationally closed subring of `S`, then `T.map S.subtype` is rationally closed in
`R`. -/
theorem IsRationallyClosed.trans {S : Subring R} (hS : IsRationallyClosed S) {T : Subring S}
    (hT : IsRationallyClosed T) : IsRationallyClosed (T.map S.subtype) := by
  intro x hx
  let e : T ≃+* T.map S.subtype := Subring.equivMapOfInjective T S.subtype Subtype.val_injective
  have he : (((e.symm x : T) : S) : R) = (x : R) :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have ht : IsUnit (e.symm x) := hT (hS (he.symm ▸ hx))
  simpa only [RingEquiv.apply_symm_apply] using ht.map e

variable (R) in
/-- The center `Subring.center R` of any ring `R` is rationally closed in `R`. -/
theorem isRationallyClosed_center : IsRationallyClosed (Subring.center R) := by
  intro z hz
  obtain ⟨u, hu⟩ := hz
  have hinv : (↑u⁻¹ : R) ∈ Subring.center R := by
    rw [Subring.mem_center_iff]
    intro r
    have hcomm : r * (u : R) = (u : R) * r := hu ▸ Subring.mem_center_iff.mp z.2 r
    calc
      r * ↑u⁻¹ = (↑u⁻¹ * (u : R)) * r * ↑u⁻¹ := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((u : R) * r) * ↑u⁻¹ := by rw [mul_assoc ↑u⁻¹ (u : R) r]
      _ = ↑u⁻¹ * (r * (u : R)) * ↑u⁻¹ := by rw [hcomm]
      _ = ↑u⁻¹ * r * ((u : R) * ↑u⁻¹) := by simp only [mul_assoc]
      _ = ↑u⁻¹ * r := by rw [Units.mul_inv, mul_one]
  have hval_inv : (z * ⟨↑u⁻¹, hinv⟩ : Subring.center R).1 = 1 := by
    rw [Submonoid.coe_mul, ← hu, Units.mul_inv]
  have hinv_val : (⟨↑u⁻¹, hinv⟩ * z : Subring.center R).1 = 1 := by
    rw [Submonoid.coe_mul, ← hu, Units.inv_mul]
  exact ⟨⟨z, ⟨↑u⁻¹, hinv⟩, Subtype.ext hval_inv, Subtype.ext hinv_val⟩, rfl⟩

/-- **Good subring lemma**: if `S` is a rationally closed subring of `R`, then every element `s : S`
that is quasi-nilpotent in `R` is quasi-nilpotent in `S` ($QN(R) \cap S \subseteq QN(S)$). -/
theorem IsRationallyClosed.isQuasinilpotent_of_coe {S : Subring R} (hS : IsRationallyClosed S)
    {s : S} (hs : PaperLib.Ring.IsQuasinilpotent (s : R)) : PaperLib.Ring.IsQuasinilpotent s :=
  Ring.isQuasinilpotent_iff_commute.mpr fun x hx ↦
    hS (Ring.isQuasinilpotent_iff_commute.mp hs (x : R) (hx.map S.subtype))

end IsRationallyClosed

section LeftInverse

variable {R S : Type*} [Ring R] [Ring S]

/-- If `φ : S →+* R` admits a left-inverse ring homomorphism `ψ : R →+* S`, then its range
`φ.range` is a rationally closed subring of `R`. -/
theorem isRationallyClosed_range_of_leftInverse {φ : S →+* R} {ψ : R →+* S}
    (h : Function.LeftInverse ψ φ) : IsRationallyClosed φ.range := by
  intro x hx
  obtain ⟨s, hs⟩ := x.2
  have hs_unit : IsUnit s := by
    have hψ : IsUnit (ψ (φ s)) := (hs ▸ hx).map ψ
    rwa [h s] at hψ
  have hrange : φ.rangeRestrict s = x := Subtype.ext hs
  exact hrange ▸ hs_unit.map φ.rangeRestrict

end LeftInverse

end Subring

namespace Ring

/-- Every central element of `R` that is quasi-nilpotent in `R` belongs to the Jacobson radical
`Ring.jacobson (Subring.center R)` of the center. -/
theorem mem_jacobson_center_of_isQuasinilpotent {R : Type*} [Ring R] {z : Subring.center R}
    (hz : PaperLib.Ring.IsQuasinilpotent (z : R)) : z ∈ Ring.jacobson (Subring.center R) :=
  isQuasinilpotent_iff_mem_jacobson.mp
    ((Subring.isRationallyClosed_center R).isQuasinilpotent_of_coe hz)

end Ring

/-! ### 4. Idempotent corner persistence and radical quotient lifting -/

namespace IsIdempotentElem

/-- **Ying--Chen corner persistence**: for any idempotent `e` of a ring `R` and any element
`c : he.Corner` of the corner ring `eRe`, `c` is quasi-nilpotent in `he.Corner` if and only if
`c.1` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_corner_iff {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    {c : he.Corner} : PaperLib.Ring.IsQuasinilpotent c ↔ PaperLib.Ring.IsQuasinilpotent c.1 := by
  simp only [Ring.isQuasinilpotent_iff_commute]
  refine ⟨fun hc x hx ↦ ?_, fun hc d hd ↦ ?_⟩
  · have hleft : c.1 * (e * x * e) = c.1 * x := by
      calc
        c.1 * (e * x * e) = (c.1 * e) * x * e := by simp only [mul_assoc]
        _ = (c.1 * x) * e := by rw [he.corner_val_mul]
        _ = (x * c.1) * e := by rw [hx.eq]
        _ = x * (c.1 * e) := by rw [mul_assoc]
        _ = x * c.1 := by rw [he.corner_val_mul]
        _ = c.1 * x := hx.eq.symm
    have hright : (e * x * e) * c.1 = c.1 * x := by
      calc
        (e * x * e) * c.1 = e * x * (e * c.1) := by rw [mul_assoc]
        _ = e * (x * c.1) := by rw [he.mul_corner_val, mul_assoc]
        _ = e * (c.1 * x) := by rw [hx.eq]
        _ = (e * c.1) * x := by rw [← mul_assoc]
        _ = c.1 * x := by rw [he.mul_corner_val]
    have hcomm : Commute c (he.compress x) := Subtype.ext <| by
      rw [_root_.IsIdempotentElem.Corner.val_mul, _root_.IsIdempotentElem.Corner.val_mul,
        _root_.IsIdempotentElem.val_compress, hleft, hright]
    have hu := he.isUnit_corner_iff.mp (hc (he.compress x) hcomm)
    have heq : 1 - e + (1 - c * he.compress x : he.Corner).1 = 1 - c.1 * x := by
      rw [_root_.IsIdempotentElem.Corner.val_sub, _root_.IsIdempotentElem.Corner.val_one,
        _root_.IsIdempotentElem.Corner.val_mul, _root_.IsIdempotentElem.val_compress, hleft]
      abel
    rwa [heq] at hu
  · have hcomm : Commute c.1 d.1 := congrArg Subtype.val hd
    have hu : IsUnit (1 - c.1 * d.1) := hc d.1 hcomm
    rw [he.isUnit_corner_iff]
    have heq : 1 - e + (1 - c * d : he.Corner).1 = 1 - c.1 * d.1 := by
      rw [_root_.IsIdempotentElem.Corner.val_sub, _root_.IsIdempotentElem.Corner.val_one,
        _root_.IsIdempotentElem.Corner.val_mul]
      abel
    rwa [heq]

end IsIdempotentElem

namespace Ring

section Quotient

variable {R : Type*} [Ring R]

/-- Over any ring `R` and two-sided ideal `I ≤ Ring.jacobson R`, if the residue class of `a : R` in
`R ⧸ I` is quasi-nilpotent, then `a` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_quotient_of_le_jacobson {I : Ideal R} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson R) {a : R}
    (ha : PaperLib.Ring.IsQuasinilpotent (Ideal.Quotient.mk I a)) :
    PaperLib.Ring.IsQuasinilpotent a := by
  rw [isQuasinilpotent_iff_commute] at ha ⊢
  intro x hx
  rw [← _root_.Ring.isUnit_quotient_mk_iff_of_le_jacobson hI, map_sub, map_one, map_mul]
  exact ha (Ideal.Quotient.mk I x) (hx.map (Ideal.Quotient.mk I))

/-- Over any ring `R`, if the residue class of `a : R` modulo `Ring.jacobson R` is quasi-nilpotent
in `R ⧸ Ring.jacobson R`, then `a` is quasi-nilpotent in `R`. -/
theorem isQuasinilpotent_of_quotient_jacobson {a : R}
    (ha : PaperLib.Ring.IsQuasinilpotent (Ideal.Quotient.mk (Ring.jacobson R) a)) :
    PaperLib.Ring.IsQuasinilpotent a :=
  isQuasinilpotent_of_quotient_of_le_jacobson le_rfl ha

end Quotient

end Ring

/-! ### 5. Concrete non-vacuity and strict separation witnesses -/

namespace ZMod

/-- In `ZMod 4`, the non-unit `2` is quasi-nilpotent. -/
theorem isQuasinilpotent_two_four : PaperLib.Ring.IsQuasinilpotent (2 : ZMod 4) :=
  PaperLib.Ring.isQuasinilpotent_of_mem_jacobson Ring.two_mem_jacobson_zmod_four

/-- In `ZMod 4`, the unit `3` is not quasi-nilpotent. -/
theorem not_isQuasinilpotent_three_four : ¬ PaperLib.Ring.IsQuasinilpotent (3 : ZMod 4) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact Ring.not_isQuasinilpotent_of_isUnit (by decide : IsUnit (3 : ZMod 4))

end ZMod

namespace Matrix

/-- The strictly upper-triangular elementary matrix `E₀₁` in `Matrix (Fin 2) (Fin 2) ℚ` is
quasi-nilpotent. -/
theorem isQuasinilpotent_single_zero_one_rat :
    PaperLib.Ring.IsQuasinilpotent (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) := by
  refine PaperLib.Ring.isQuasinilpotent_of_isNilpotent ⟨2, ?_⟩
  simp [sq]

/-- The elementary matrix `E₀₁` in `Matrix (Fin 2) (Fin 2) ℚ` does not lie in
`Ring.jacobson (Matrix (Fin 2) (Fin 2) ℚ)`, witnessing along with
`Matrix.isQuasinilpotent_single_zero_one_rat` that `Ring.jacobson R` can be strictly smaller than
the set of quasi-nilpotent elements. -/
theorem single_zero_one_notMem_jacobson_rat :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ∉
      Ring.jacobson (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hmem
  have hu : IsUnit
      (1 + (-Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hmem
      (-Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))
  rw [neg_mul, Matrix.single_mul_single_same, mul_one, ← sub_eq_add_neg] at hu
  obtain ⟨u, hu⟩ := hu
  let v : Matrix (Fin 2) (Fin 2) ℚ := ↑u⁻¹
  have h11 : ((1 - Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)) * v) 1 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
    rw [← hu, Units.mul_inv]
  have hzero : ((1 - Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)) * v) 1 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := rfl
  exact zero_ne_one (hzero.symm.trans (h11.trans hone))

end Matrix

namespace PowerSeries

/-- The indeterminate `X` in `PowerSeries ℚ` is quasi-nilpotent. -/
theorem isQuasinilpotent_X_rat :
    PaperLib.Ring.IsQuasinilpotent (PowerSeries.X : PowerSeries ℚ) := by
  rw [Ring.isQuasinilpotent_iff_commute]
  intro f _
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, sub_zero]
  exact isUnit_one

/-- The indeterminate `X` in `PowerSeries ℚ` is not nilpotent, witnessing along with
`PowerSeries.isQuasinilpotent_X_rat` that the set of nilpotent elements can be strictly smaller than
the set of quasi-nilpotent elements even over a commutative ring. -/
theorem not_isNilpotent_X_rat : ¬ IsNilpotent (PowerSeries.X : PowerSeries ℚ) := by
  rintro ⟨n, hn⟩
  have hc : PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℚ) ^ n) = 0 := by
    rw [hn, map_zero]
  rw [PowerSeries.coeff_X_pow_self] at hc
  exact one_ne_zero hc

end PowerSeries

end PaperLib
