module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.BooleanRing

import Mathlib.Tactic.NormNum

/-!
# Foulis–Bennett Effect Algebras and Sharp Elements

This module develops the foundational theory of **effect algebras** introduced by Foulis and
Bennett (*Found. Phys.* 24 (1994), 1331–1352) to axiomatize unsharp quantum events and bounded
positive operators, together with **sharp elements** in the sense of Gudder
(*Tatra Mt. Math. Publ.* 15 (1998), 23–30), effect algebra morphisms, and the canonical Boolean and
unit-interval models.

An effect algebra `(E, 0, 1, ⊕, ′)` carries a partial binary orthogonal sum
`oadd : E → E → Option E` satisfying partial commutativity `(EA1)`, partial associativity `(EA2)`,
unique orthosupplementation `(EA3)`, and the zero-one law `(EA4)`, with partial order `a ≤ b`
characterized by `∃ c, oadd a c = some b`. To interoperate seamlessly with carriers such as `Bool`
and `Set.Icc (0 : R) 1` that already carry canonical `Zero`, `One`, and `PartialOrder` instances,
`EffectAlgebra` extends `Zero E`, `One E`, and `PartialOrder E` via the compatibility law
`le_iff_exists_oadd`, while `EffectAlgebra.ofCore` derives the `PartialOrder` automatically from
`(EA1)`–`(EA4)` on fresh carriers and `EffectAlgebra.ofCoreWithOrder` reuses an existing
`PartialOrder` without diamonds.

## Main declarations

- `QuantumLogic.EffectAlgebra`: typeclass of Foulis–Bennett effect algebras extending `Zero`, `One`,
  and `PartialOrder`.
- `QuantumLogic.EffectAlgebra.ofCore`, `QuantumLogic.EffectAlgebra.ofCoreWithOrder`: smart
  constructors deriving the induced partial order from `(EA1)`–`(EA4)` or equipping a pre-existing
  `PartialOrder` diamond-freely.
- `QuantumLogic.EffectAlgebra.Orth`, `QuantumLogic.EffectAlgebra.osum`,
  `QuantumLogic.EffectAlgebra.twoSum`, `QuantumLogic.EffectAlgebra.odiff`: orthogonality
  predicate, totalized orthogonal sum (with `0` fallback outside `Orth`), doubling `2a`, and
  partial ortho-difference `b ⊖ a = (a ⊕ b')'`.
- `QuantumLogic.EffectAlgebra.oadd_left_cancel`, `QuantumLogic.EffectAlgebra.oadd_right_cancel`,
  `QuantumLogic.EffectAlgebra.eq_zero_of_oadd_eq_zero`, `QuantumLogic.EffectAlgebra.orth_assoc_iff`,
  `QuantumLogic.EffectAlgebra.osum_assoc`, `QuantumLogic.EffectAlgebra.orth_iff_le_ocompl`,
  `QuantumLogic.EffectAlgebra.ocompl_le_ocompl_iff`, `QuantumLogic.EffectAlgebra.osum_le_osum`,
  `QuantumLogic.EffectAlgebra.oadd_odiff`: cancellation, positivity, associativity, De Morgan order
  duality, monotonicity of `Orth` and `osum`, and unique ortho-difference witnesses.
- `QuantumLogic.EffectAlgebra.IsSharp`, `QuantumLogic.EffectAlgebra.isSharp_iff_isGLB`,
  `QuantumLogic.EffectAlgebra.sharpSet`,
  `QuantumLogic.EffectAlgebra.eq_zero_of_isSharp_of_orth_self`,
  `QuantumLogic.EffectAlgebra.eq_osum_of_isSharp_of_le`,
  `QuantumLogic.EffectAlgebra.IsOrthoalgebra`,
  `QuantumLogic.EffectAlgebra.isOrthoalgebra_iff_forall_orth_self_eq_zero`: Gudder's sharp elements
  (`a ∧ a' = 0`), minimal-upper-bound property, and orthoalgebras.
- `QuantumLogic.EffectHom`, `QuantumLogic.EffectHom.id`, `QuantumLogic.EffectHom.comp`: bundled
  morphisms of effect algebras preserving `1` and defined orthogonal sums, with automatic
  preservation of `0`, `ocompl`, `Orth`, `osum`, `odiff`, and `≤`.
- `QuantumLogic.EffectAlgebra.instEffectAlgebraBool`,
  `QuantumLogic.EffectAlgebra.instEffectAlgebraIcc`,
  `QuantumLogic.EffectAlgebra.instEffectAlgebraProd`,
  `QuantumLogic.EffectAlgebra.isSharp_prod_iff`, `QuantumLogic.EffectAlgebra.isSharp_icc_int`,
  `QuantumLogic.EffectAlgebra.not_isSharp_half_icc_rat`: canonical Boolean, ordered-ring
  unit-interval, and direct-product effect algebras, with sharp (`Set.Icc (0 : ℤ) 1`) and unsharp
  (`Set.Icc (0 : ℚ) 1`) benchmarks.
-/

@[expose] public section

universe u v w

namespace QuantumLogic

/-- An *effect algebra* (Foulis–Bennett 1994) is a carrier `E` with distinguished distinct elements
`0` and `1` and a partial binary operation `oadd : E → E → Option E` satisfying partial
commutativity `(EA1)`, partial associativity `(EA2)`, unique orthosupplementation `(EA3)`, and the
zero-one law `(EA4)`. -/
class EffectAlgebra (E : Type u) extends Zero E, One E, PartialOrder E where
  /-- The partial orthogonal sum `a ⊕ b`, returning `some c` when `a` and `b` are orthogonal with
  sum `c`, and `none` otherwise. -/
  oadd : E → E → Option E
  /-- The orthosupplement `a'` of `a`, the unique element with `a ⊕ a' = 1`. -/
  ocompl : E → E
  /-- `0` and `1` are distinct (`0 ≠ 1`). -/
  zero_ne_one : (0 : E) ≠ 1
  /-- `(EA1)` Partial commutativity: `a ⊕ b = b ⊕ a` as `Option E` values. -/
  oadd_comm (a b : E) : oadd a b = oadd b a
  /-- `(EA2)` Partial associativity: `(a ⊕ b) >>= (· ⊕ c) = (b ⊕ c) >>= oadd a`. -/
  oadd_bind_assoc (a b c : E) : (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a)
  /-- `(EA3)` Existence part: `a ⊕ a' = some 1`. -/
  oadd_ocompl (a : E) : oadd a (ocompl a) = some 1
  /-- `(EA3)` Uniqueness part: if `a ⊕ b = some 1`, then `b = a'`. -/
  eq_ocompl_of_oadd_eq_one {a b : E} : oadd a b = some 1 → b = ocompl a
  /-- `(EA4)` Zero-one law: if `a ⊕ 1` is defined, then `a = 0`. -/
  eq_zero_of_oadd_one_isSome {a : E} : (oadd a 1).isSome → a = 0
  /-- Compatibility of the partial order with `oadd`: `a ≤ b` iff `∃ c, oadd a c = some b`. -/
  le_iff_exists_oadd (a b : E) : a ≤ b ↔ ∃ c, oadd a c = some b

namespace EffectAlgebra

/-! ### 1. Bootstrap Partial-Order Derivation and Smart Constructors -/

section Bootstrap

private lemma core_ocompl_ocompl {E : Type u} (one : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some one)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some one → b = ocompl a) (a : E) :
    ocompl (ocompl a) = a :=
  (eq_ocompl_of_oadd_eq_one ((oadd_comm (ocompl a) a).trans (oadd_ocompl a))).symm

private lemma core_ocompl_one {E : Type u} (zero one : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some one)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a one).isSome → a = zero) :
    ocompl one = zero := by
  apply eq_zero_of_oadd_one_isSome
  rw [oadd_comm, oadd_ocompl]
  rfl

private lemma core_oadd_zero {E : Type u} (zero one : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some one)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some one → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a one).isSome → a = zero) (a : E) :
    oadd a zero = some a := by
  have hone : oadd one zero = some one := by
    rw [← core_ocompl_one zero one oadd ocompl oadd_comm oadd_ocompl eq_zero_of_oadd_one_isSome]
    exact oadd_ocompl one
  have hbind : ∀ x : E, oadd (ocompl x) zero = some (ocompl x) := fun x ↦ by
    have h := oadd_bind_assoc x (ocompl x) zero
    rw [oadd_ocompl, Option.bind_some, hone] at h
    cases hcz : oadd (ocompl x) zero with
    | none => rw [hcz, Option.bind_none] at h; cases h
    | some c =>
      rw [hcz, Option.bind_some] at h
      exact congrArg some (eq_ocompl_of_oadd_eq_one h.symm)
  have h := hbind (ocompl a)
  rwa [core_ocompl_ocompl one oadd ocompl oadd_comm oadd_ocompl eq_ocompl_of_oadd_eq_one] at h

private lemma core_left_cancel {E : Type u} (one : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some one)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some one → b = ocompl a)
    {a b c d : E} (hab : oadd a b = some d) (hac : oadd a c = some d) : b = c := by
  have hb := oadd_bind_assoc b a (ocompl d)
  rw [oadd_comm b a, hab, Option.bind_some, oadd_ocompl] at hb
  have hc := oadd_bind_assoc c a (ocompl d)
  rw [oadd_comm c a, hac, Option.bind_some, oadd_ocompl] at hc
  cases he : oadd a (ocompl d) with
  | none => rw [he, Option.bind_none] at hb; cases hb
  | some e =>
    rw [he, Option.bind_some, oadd_comm b e] at hb
    rw [he, Option.bind_some, oadd_comm c e] at hc
    exact (eq_ocompl_of_oadd_eq_one hb.symm).trans (eq_ocompl_of_oadd_eq_one hc.symm).symm

private lemma core_positivity {E : Type u} (zero one : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some one)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some one → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a one).isSome → a = zero)
    {u v : E} (huv : oadd u v = some zero) : u = zero := by
  have hone : oadd zero one = some one := by
    rw [oadd_comm]
    exact core_oadd_zero zero one oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
      eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome one
  have h := oadd_bind_assoc v u one
  rw [oadd_comm v u, huv, Option.bind_some, hone] at h
  apply eq_zero_of_oadd_one_isSome
  cases hu : oadd u one with
  | none => rw [hu, Option.bind_none] at h; cases h
  | some _ => rfl

private lemma core_le_refl {E : Type u} (zeroElt oneElt : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some oneElt)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some oneElt → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a oneElt).isSome → a = zeroElt) (a : E) :
    ∃ c, oadd a c = some a :=
  ⟨zeroElt, core_oadd_zero zeroElt oneElt oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
    eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome a⟩

private lemma core_le_trans {E : Type u} (oadd : E → E → Option E)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (a b c : E) : (∃ u, oadd a u = some b) → (∃ v, oadd b v = some c) → ∃ w, oadd a w = some c := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have h := oadd_bind_assoc a u v
  rw [hu, Option.bind_some, hv] at h
  cases hw : oadd u v with
  | none => rw [hw, Option.bind_none] at h; cases h
  | some w =>
    rw [hw, Option.bind_some] at h
    exact ⟨w, h.symm⟩

private lemma core_le_antisymm {E : Type u} (zeroElt oneElt : E) (oadd : E → E → Option E)
    (ocompl : E → E) (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some oneElt)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some oneElt → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a oneElt).isSome → a = zeroElt) (a b : E) :
    (∃ u, oadd a u = some b) → (∃ v, oadd b v = some a) → a = b := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have h := oadd_bind_assoc a u v
  rw [hu, Option.bind_some, hv] at h
  cases hw : oadd u v with
  | none => rw [hw, Option.bind_none] at h; cases h
  | some w =>
    rw [hw, Option.bind_some] at h
    have haz : oadd a zeroElt = some a :=
      core_oadd_zero zeroElt oneElt oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
        eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome a
    have hw0 : w = zeroElt :=
      core_left_cancel oneElt oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
        eq_ocompl_of_oadd_eq_one h.symm haz
    have hw' : oadd u v = some zeroElt := hw0 ▸ hw
    have hu0 : u = zeroElt :=
      core_positivity zeroElt oneElt oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
        eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome hw'
    have hu' : oadd a zeroElt = some b := hu0 ▸ hu
    exact Option.some.inj (haz.symm.trans hu')

/-- Construct an `EffectAlgebra E` directly from the Foulis–Bennett axioms `(EA1)`–`(EA4)`,
deriving the induced `PartialOrder E` (`a ≤ b ↔ ∃ c, oadd a c = some b`) automatically. -/
@[instance_reducible]
def ofCore {E : Type u}
    (z o : E)
    (oadd : E → E → Option E)
    (ocompl : E → E)
    (zero_ne_one : z ≠ o)
    (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some o)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some o → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a o).isSome → a = z) :
    EffectAlgebra E :=
  { toZero := { zero := z }
    toOne := { one := o }
    toPartialOrder :=
      { le := fun a b ↦ ∃ c, oadd a c = some b
        le_refl := by
          exact core_le_refl z o oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
            eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome
        le_trans := by
          exact core_le_trans oadd oadd_bind_assoc
        le_antisymm := by
          exact core_le_antisymm z o oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl
            eq_ocompl_of_oadd_eq_one eq_zero_of_oadd_one_isSome }
    oadd := oadd
    ocompl := ocompl
    zero_ne_one := zero_ne_one
    oadd_comm := oadd_comm
    oadd_bind_assoc := oadd_bind_assoc
    oadd_ocompl := oadd_ocompl
    eq_ocompl_of_oadd_eq_one := eq_ocompl_of_oadd_eq_one
    eq_zero_of_oadd_one_isSome := eq_zero_of_oadd_one_isSome
    le_iff_exists_oadd := fun _ _ ↦ Iff.rfl }

/-- Construct an `EffectAlgebra E` on a carrier that already carries `Zero E`, `One E`, and
`PartialOrder E` instances, avoiding `Zero`/`One`/`PartialOrder` typeclass diamonds via an explicit
compatibility equivalence `le_iff`. -/
@[instance_reducible]
def ofCoreWithOrder {E : Type u} [Zero E] [One E] [PartialOrder E]
    (oadd : E → E → Option E)
    (ocompl : E → E)
    (zero_ne_one : (0 : E) ≠ 1)
    (oadd_comm : ∀ a b : E, oadd a b = oadd b a)
    (oadd_bind_assoc : ∀ a b c : E, (oadd a b).bind (oadd · c) = (oadd b c).bind (oadd a))
    (oadd_ocompl : ∀ a : E, oadd a (ocompl a) = some 1)
    (eq_ocompl_of_oadd_eq_one : ∀ {a b : E}, oadd a b = some 1 → b = ocompl a)
    (eq_zero_of_oadd_one_isSome : ∀ {a : E}, (oadd a 1).isSome → a = 0)
    (le_iff : ∀ a b : E, a ≤ b ↔ ∃ c, oadd a c = some b) :
    EffectAlgebra E where
  oadd := oadd
  ocompl := ocompl
  zero_ne_one := zero_ne_one
  oadd_comm := oadd_comm
  oadd_bind_assoc := oadd_bind_assoc
  oadd_ocompl := oadd_ocompl
  eq_ocompl_of_oadd_eq_one := eq_ocompl_of_oadd_eq_one
  eq_zero_of_oadd_one_isSome := eq_zero_of_oadd_one_isSome
  le_iff_exists_oadd := le_iff

/-- Every effect algebra is nontrivial since `0 ≠ 1`. -/
instance instNontrivial {E : Type u} [EffectAlgebra E] : Nontrivial E :=
  ⟨⟨0, 1, EffectAlgebra.zero_ne_one⟩⟩

end Bootstrap

/-! ### 2. Orthogonality, Totalized Orthogonal Sum, and Doubling -/

section CoreAPI

variable {E : Type u} [EffectAlgebra E]

/-- `1 ≠ 0` in any effect algebra. -/
theorem one_ne_zero : (1 : E) ≠ 0 :=
  EffectAlgebra.zero_ne_one.symm

/-- Orthogonality predicate `a ⊥ b` in an effect algebra: `oadd a b` is defined (`isSome`). -/
def Orth (a b : E) : Prop :=
  (oadd a b).isSome

/-- Definitional unfolding of `EffectAlgebra.Orth`. -/
theorem orth_def (a b : E) : Orth a b ↔ (oadd a b).isSome :=
  Iff.rfl

/-- `a` and `b` are orthogonal iff `oadd a b = some c` for some `c : E`. -/
theorem orth_iff_exists {a b : E} : Orth a b ↔ ∃ c, oadd a b = some c :=
  Option.isSome_iff_exists

@[simp, grind =]
theorem isSome_oadd_iff {a b : E} : (oadd a b).isSome ↔ Orth a b :=
  Iff.rfl

@[simp, grind =]
theorem oadd_eq_none_iff {a b : E} : oadd a b = none ↔ ¬ Orth a b := by
  rw [orth_def, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- Totalized orthogonal sum `a ⊕ b` in an effect algebra, returning the unique orthogonal sum when
`Orth a b` holds and `0` otherwise. -/
def osum (a b : E) : E :=
  (oadd a b).getD 0

/-- Definitional unfolding of `EffectAlgebra.osum`. -/
theorem osum_def (a b : E) : osum a b = (oadd a b).getD 0 :=
  rfl

/-- When `oadd a b = some c`, the totalized orthogonal sum `osum a b` equals `c`. -/
@[simp low, grind →]
theorem osum_of_oadd_eq_some {a b c : E} (h : oadd a b = some c) : osum a b = c := by
  rw [osum_def, h, Option.getD_some]

/-- When `Orth a b` holds, `oadd a b` evaluates to `some (osum a b)`. -/
theorem oadd_eq_some_osum {a b : E} (h : Orth a b) : oadd a b = some (osum a b) := by
  obtain ⟨c, hc⟩ := orth_iff_exists.mp h
  rw [osum_of_oadd_eq_some hc, hc]

/-- `oadd a b = some c` iff `Orth a b` holds and `osum a b = c`. -/
theorem oadd_eq_some_iff {a b c : E} : oadd a b = some c ↔ Orth a b ∧ osum a b = c := by
  constructor
  · intro h
    exact ⟨orth_iff_exists.mpr ⟨c, h⟩, osum_of_oadd_eq_some h⟩
  · rintro ⟨h, rfl⟩
    exact oadd_eq_some_osum h

/-- Outside the orthogonality domain `¬ Orth a b`, `osum a b` defaults to `0`. -/
theorem osum_eq_zero_of_not_orth {a b : E} (h : ¬ Orth a b) : osum a b = 0 := by
  rw [osum_def, oadd_eq_none_iff.mpr h, Option.getD_none]

/-- Doubling `2a = a ⊕ a` of an effect `a` via the totalized orthogonal sum. -/
def twoSum (a : E) : E :=
  osum a a

/-- Definitional unfolding of `EffectAlgebra.twoSum`. -/
theorem twoSum_def (a : E) : twoSum a = osum a a :=
  rfl

/-- When `a` is orthogonal to itself (`Orth a a`), `oadd a a = some (twoSum a)`. -/
theorem oadd_self_eq_some_twoSum {a : E} (h : Orth a a) : oadd a a = some (twoSum a) :=
  oadd_eq_some_osum h

/-- When `oadd a a = some c`, `twoSum a = c`. -/
theorem twoSum_of_oadd_self_eq_some {a c : E} (h : oadd a a = some c) : twoSum a = c :=
  osum_of_oadd_eq_some h

/-! ### 3. Fundamental Foulis–Bennett Algebraic Laws -/

/-- Orthosupplementation is an involution: `a'' = a`. -/
@[simp, grind =]
theorem ocompl_ocompl (a : E) : ocompl (ocompl a) = a :=
  core_ocompl_ocompl 1 oadd ocompl oadd_comm oadd_ocompl eq_ocompl_of_oadd_eq_one a

/-- The orthosupplement of `1` is `0`. -/
@[simp, grind =]
theorem ocompl_one : ocompl (1 : E) = 0 :=
  core_ocompl_one 0 1 oadd ocompl oadd_comm oadd_ocompl eq_zero_of_oadd_one_isSome

/-- The orthosupplement of `0` is `1`. -/
@[simp, grind =]
theorem ocompl_zero : ocompl (0 : E) = 1 := by
  rw [← ocompl_one, ocompl_ocompl]

/-- Right neutral law for `oadd`: `a ⊕ 0 = some a`. -/
@[simp, grind =]
theorem oadd_zero (a : E) : oadd a 0 = some a :=
  core_oadd_zero 0 1 oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl eq_ocompl_of_oadd_eq_one
    eq_zero_of_oadd_one_isSome a

/-- Left neutral law for `oadd`: `0 ⊕ a = some a`. -/
@[simp, grind =]
theorem zero_oadd (a : E) : oadd 0 a = some a :=
  (oadd_comm 0 a).trans (oadd_zero a)

/-- Right neutral law for `osum`: `osum a 0 = a`. -/
@[simp, grind =]
theorem osum_zero (a : E) : osum a 0 = a :=
  osum_of_oadd_eq_some (oadd_zero a)

/-- Left neutral law for `osum`: `osum 0 a = a`. -/
@[simp, grind =]
theorem zero_osum (a : E) : osum 0 a = a :=
  osum_of_oadd_eq_some (zero_oadd a)

@[simp, grind =]
theorem twoSum_zero : twoSum (0 : E) = 0 :=
  osum_zero 0

@[simp]
theorem orth_zero_right (a : E) : Orth a 0 :=
  orth_iff_exists.mpr ⟨a, oadd_zero a⟩

@[simp]
theorem orth_zero_left (a : E) : Orth 0 a :=
  orth_iff_exists.mpr ⟨a, zero_oadd a⟩

@[simp]
theorem orth_one_right_iff {a : E} : Orth a 1 ↔ a = 0 :=
  ⟨eq_zero_of_oadd_one_isSome, fun h ↦ h ▸ orth_zero_left 1⟩

@[simp]
theorem orth_one_left_iff {a : E} : Orth 1 a ↔ a = 0 := by
  rw [orth_def, oadd_comm, ← orth_def, orth_one_right_iff]

@[simp]
theorem oadd_one_eq_some_iff {a c : E} : oadd a 1 = some c ↔ a = 0 ∧ c = 1 := by
  constructor
  · intro h
    have ha : a = 0 := eq_zero_of_oadd_one_isSome (orth_iff_exists.mpr ⟨c, h⟩)
    subst ha
    exact ⟨rfl, (Option.some.inj ((zero_oadd (1 : E)).symm.trans h)).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_oadd 1

@[simp]
theorem one_oadd_eq_some_iff {a c : E} : oadd 1 a = some c ↔ a = 0 ∧ c = 1 := by
  rw [oadd_comm, oadd_one_eq_some_iff]

@[simp]
theorem oadd_ocompl_self (a : E) : oadd a (ocompl a) = some 1 :=
  oadd_ocompl a

@[simp]
theorem ocompl_oadd_self (a : E) : oadd (ocompl a) a = some 1 :=
  (oadd_comm (ocompl a) a).trans (oadd_ocompl a)

@[simp]
theorem osum_ocompl_self (a : E) : osum a (ocompl a) = 1 :=
  osum_of_oadd_eq_some (oadd_ocompl a)

@[simp]
theorem ocompl_osum_self (a : E) : osum (ocompl a) a = 1 :=
  osum_of_oadd_eq_some (ocompl_oadd_self a)

@[simp]
theorem orth_ocompl_right (a : E) : Orth a (ocompl a) :=
  orth_iff_exists.mpr ⟨1, oadd_ocompl a⟩

@[simp]
theorem orth_ocompl_left (a : E) : Orth (ocompl a) a :=
  orth_iff_exists.mpr ⟨1, ocompl_oadd_self a⟩

/-- Symmetry of orthogonality `Orth`. -/
theorem orth_symm {a b : E} (h : Orth a b) : Orth b a := by
  rwa [orth_def, oadd_comm]

/-- Commutativity of orthogonality `Orth`. -/
theorem orth_comm {a b : E} : Orth a b ↔ Orth b a :=
  ⟨orth_symm, orth_symm⟩

/-- Commutativity of the totalized orthogonal sum `osum`. -/
theorem osum_comm (a b : E) : osum a b = osum b a := by
  rw [osum_def, oadd_comm, osum_def]

/-! ### 4. Cancellation, Positivity, and Partial Associativity -/

/-- Left cancellation for `oadd`: if `oadd a b = some d` and `oadd a c = some d`, then `b = c`. -/
theorem oadd_left_cancel {a b c d : E} (hab : oadd a b = some d) (hac : oadd a c = some d) :
    b = c :=
  core_left_cancel 1 oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl eq_ocompl_of_oadd_eq_one
    hab hac

/-- Right cancellation for `oadd`: if `oadd a c = some d` and `oadd b c = some d`, then `a = b`. -/
theorem oadd_right_cancel {a b c d : E} (hac : oadd a c = some d) (hbc : oadd b c = some d) :
    a = b :=
  oadd_left_cancel ((oadd_comm c a).trans hac) ((oadd_comm c b).trans hbc)

/-- Left cancellation for `osum` on orthogonal pairs. -/
theorem osum_left_cancel {a b c : E} (hab : Orth a b) (hac : Orth a c)
    (h : osum a b = osum a c) : b = c :=
  oadd_left_cancel (oadd_eq_some_osum hab) (h ▸ oadd_eq_some_osum hac)

/-- Right cancellation for `osum` on orthogonal pairs. -/
theorem osum_right_cancel {a b c : E} (hac : Orth a c) (hbc : Orth b c)
    (h : osum a c = osum b c) : a = b :=
  oadd_right_cancel (oadd_eq_some_osum hac) (h ▸ oadd_eq_some_osum hbc)

/-- Positivity law for `oadd`: if `oadd a b = some 0`, then both `a = 0` and `b = 0`. -/
theorem eq_zero_of_oadd_eq_zero {a b : E} (h : oadd a b = some 0) : a = 0 ∧ b = 0 := by
  have ha : a = 0 :=
    core_positivity 0 1 oadd ocompl oadd_comm oadd_bind_assoc oadd_ocompl eq_ocompl_of_oadd_eq_one
      eq_zero_of_oadd_one_isSome h
  subst ha
  exact ⟨rfl, (Option.some.inj ((zero_oadd b).symm.trans h))⟩

@[simp]
theorem oadd_eq_some_zero_iff {a b : E} : oadd a b = some 0 ↔ a = 0 ∧ b = 0 :=
  ⟨eq_zero_of_oadd_eq_zero, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact zero_oadd 0⟩

/-- Positivity law for `osum` on orthogonal pairs: `osum a b = 0 ↔ a = 0 ∧ b = 0`. -/
theorem osum_eq_zero_iff {a b : E} (h : Orth a b) : osum a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← oadd_eq_some_zero_iff]
  exact ⟨fun hs ↦ hs ▸ oadd_eq_some_osum h, osum_of_oadd_eq_some⟩

/-- Forward partial associativity for `oadd`: if `a ⊕ b = some ab` and `ab ⊕ c = some abc`, then
there exists `bc` such that `b ⊕ c = some bc` and `a ⊕ bc = some abc`. -/
theorem oadd_assoc_exists {a b c ab abc : E} (hab : oadd a b = some ab)
    (habc : oadd ab c = some abc) : ∃ bc, oadd b c = some bc ∧ oadd a bc = some abc := by
  have h := oadd_bind_assoc a b c
  rw [hab, Option.bind_some, habc] at h
  cases hbc : oadd b c with
  | none => rw [hbc, Option.bind_none] at h; cases h
  | some bc =>
    rw [hbc, Option.bind_some] at h
    exact ⟨bc, rfl, h.symm⟩

/-- Reverse partial associativity for `oadd`: if `b ⊕ c = some bc` and `a ⊕ bc = some abc`, then
there exists `ab` such that `a ⊕ b = some ab` and `ab ⊕ c = some abc`. -/
theorem oadd_assoc_exists' {a b c bc abc : E} (hbc : oadd b c = some bc)
    (habc : oadd a bc = some abc) : ∃ ab, oadd a b = some ab ∧ oadd ab c = some abc := by
  have h := oadd_bind_assoc a b c
  rw [hbc, Option.bind_some, habc] at h
  cases hab : oadd a b with
  | none => rw [hab, Option.bind_none] at h; cases h
  | some ab =>
    rw [hab, Option.bind_some] at h
    exact ⟨ab, rfl, h⟩

/-- Associativity of definedness (`Orth`): `(a ⊥ b ∧ (a ⊕ b) ⊥ c) ↔ (b ⊥ c ∧ a ⊥ (b ⊕ c))`. -/
theorem orth_assoc_iff {a b c : E} :
    (Orth a b ∧ Orth (osum a b) c) ↔ (Orth b c ∧ Orth a (osum b c)) := by
  constructor
  · rintro ⟨hab, habc⟩
    obtain ⟨abc, habc'⟩ := orth_iff_exists.mp habc
    obtain ⟨bc, hbc, habc''⟩ := oadd_assoc_exists (oadd_eq_some_osum hab) habc'
    rw [← osum_of_oadd_eq_some hbc] at habc''
    exact ⟨orth_iff_exists.mpr ⟨bc, hbc⟩, orth_iff_exists.mpr ⟨abc, habc''⟩⟩
  · rintro ⟨hbc, habc⟩
    obtain ⟨abc, habc'⟩ := orth_iff_exists.mp habc
    obtain ⟨ab, hab, habc''⟩ := oadd_assoc_exists' (oadd_eq_some_osum hbc) habc'
    rw [← osum_of_oadd_eq_some hab] at habc''
    exact ⟨orth_iff_exists.mpr ⟨ab, hab⟩, orth_iff_exists.mpr ⟨abc, habc''⟩⟩

/-- Associativity of `osum` whenever `(a ⊕ b) ⊕ c` is defined. -/
theorem osum_assoc {a b c : E} (hab : Orth a b) (habc : Orth (osum a b) c) :
    osum (osum a b) c = osum a (osum b c) := by
  obtain ⟨bc, hbc, habc'⟩ :=
    oadd_assoc_exists (oadd_eq_some_osum hab) (oadd_eq_some_osum habc)
  rw [← osum_of_oadd_eq_some hbc] at habc'
  exact (osum_of_oadd_eq_some habc').symm

/-! ### 5. Order, Orthogonality Characterization, Monotonicity, and Ortho-Difference -/

@[scoped simp]
theorem zero_le (a : E) : (0 : E) ≤ a :=
  (le_iff_exists_oadd 0 a).mpr ⟨a, zero_oadd a⟩

@[scoped simp]
theorem le_one (a : E) : a ≤ 1 :=
  (le_iff_exists_oadd a 1).mpr ⟨ocompl a, oadd_ocompl a⟩

@[scoped simp]
theorem le_zero_iff {a : E} : a ≤ (0 : E) ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h (zero_le a), fun h ↦ h ▸ le_rfl⟩

@[scoped simp]
theorem one_le_iff {a : E} : (1 : E) ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

variable (E) in
/-- Induced `BoundedOrder` structure on an effect algebra with `⊥ = 0` and `⊤ = 1` (provided as an
explicit `def` rather than a global instance to avoid diamonds on carriers with pre-existing
`BoundedOrder` instances). -/
@[instance_reducible]
def toBoundedOrder : BoundedOrder E where
  bot := 0
  bot_le := zero_le
  top := 1
  le_top := le_one

/-- Fundamental order characterization of orthogonality: `Orth a b ↔ a ≤ ocompl b`. -/
theorem orth_iff_le_ocompl {a b : E} : Orth a b ↔ a ≤ ocompl b := by
  rw [le_iff_exists_oadd]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := orth_iff_exists.mp h
    obtain ⟨d, had, hbd⟩ := oadd_assoc_exists ((oadd_comm b a).trans hc) (oadd_ocompl c)
    exact ⟨ocompl c, (eq_ocompl_of_oadd_eq_one hbd) ▸ had⟩
  · rintro ⟨d, hd⟩
    obtain ⟨e, hab, hde⟩ :=
      oadd_assoc_exists ((oadd_comm d a).trans hd) (ocompl_oadd_self b)
    exact orth_iff_exists.mpr ⟨e, hab⟩

/-- Symmetric order characterization of orthogonality: `Orth a b ↔ b ≤ ocompl a`. -/
theorem orth_iff_le_ocompl_left {a b : E} : Orth a b ↔ b ≤ ocompl a := by
  rw [orth_comm, orth_iff_le_ocompl]

/-- Order-reversing involution law: `ocompl a ≤ ocompl b ↔ b ≤ a`. -/
@[simp]
theorem ocompl_le_ocompl_iff {a b : E} : ocompl a ≤ ocompl b ↔ b ≤ a := by
  rw [← orth_iff_le_ocompl, orth_comm, orth_iff_le_ocompl, ocompl_ocompl]

/-- Orthosupplementation is antitone (`a ≤ b → ocompl b ≤ ocompl a`). -/
theorem ocompl_antitone : Antitone (ocompl : E → E) :=
  fun _ _ h ↦ ocompl_le_ocompl_iff.mpr h

/-- Orthosupplementation is injective. -/
theorem ocompl_injective : Function.Injective (ocompl : E → E) :=
  Function.Involutive.injective ocompl_ocompl

@[simp]
theorem ocompl_inj {a b : E} : ocompl a = ocompl b ↔ a = b :=
  ocompl_injective.eq_iff

@[simp]
theorem ocompl_eq_zero_iff {a : E} : ocompl a = 0 ↔ a = 1 := by
  rw [← ocompl_one, ocompl_inj]

@[simp]
theorem ocompl_eq_one_iff {a : E} : ocompl a = 1 ↔ a = 0 := by
  rw [← ocompl_zero, ocompl_inj]

/-- If `Orth a b`, then `a ≤ osum a b`. -/
theorem le_osum_left {a b : E} (h : Orth a b) : a ≤ osum a b :=
  (le_iff_exists_oadd a (osum a b)).mpr ⟨b, oadd_eq_some_osum h⟩

/-- If `Orth a b`, then `b ≤ osum a b`. -/
theorem le_osum_right {a b : E} (h : Orth a b) : b ≤ osum a b :=
  osum_comm b a ▸ le_osum_left (orth_symm h)

/-- Left downward closure of `Orth`: if `a₁ ≤ a₂` and `Orth a₂ b`, then `Orth a₁ b`. -/
theorem orth_mono_left {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (h : Orth a₂ b) : Orth a₁ b :=
  orth_iff_le_ocompl.mpr (le_trans ha (orth_iff_le_ocompl.mp h))

/-- Right downward closure of `Orth`: if `b₁ ≤ b₂` and `Orth a b₂`, then `Orth a b₁`. -/
theorem orth_mono_right {a b₁ b₂ : E} (hb : b₁ ≤ b₂) (h : Orth a b₂) : Orth a b₁ :=
  orth_symm (orth_mono_left hb (orth_symm h))

/-- Two-sided downward closure of `Orth`. -/
theorem orth_mono {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : Orth a₂ b₂) :
    Orth a₁ b₁ :=
  orth_mono_left ha (orth_mono_right hb h)

/-- Left monotonicity of `osum`: if `a₁ ≤ a₂` and `Orth a₂ b`, then `osum a₁ b ≤ osum a₂ b`. -/
theorem osum_le_osum_left {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (h : Orth a₂ b) :
    osum a₁ b ≤ osum a₂ b := by
  obtain ⟨c, hc⟩ := (le_iff_exists_oadd a₁ a₂).mp ha
  obtain ⟨d, hd, hcd⟩ :=
    oadd_assoc_exists ((oadd_comm c a₁).trans hc) (oadd_eq_some_osum h)
  rw [osum_of_oadd_eq_some hd]
  exact (le_iff_exists_oadd d (osum a₂ b)).mpr ⟨c, (oadd_comm d c).trans hcd⟩

/-- Right monotonicity of `osum`: if `b₁ ≤ b₂` and `Orth a b₂`, then `osum a b₁ ≤ osum a b₂`. -/
theorem osum_le_osum_right {a b₁ b₂ : E} (hb : b₁ ≤ b₂) (h : Orth a b₂) :
    osum a b₁ ≤ osum a b₂ := by
  rw [osum_comm a b₁, osum_comm a b₂]
  exact osum_le_osum_left hb (orth_symm h)

/-- Two-sided monotonicity of `osum`: if `a₁ ≤ a₂`, `b₁ ≤ b₂`, and `Orth a₂ b₂`, then
`osum a₁ b₁ ≤ osum a₂ b₂`. -/
theorem osum_le_osum {a₁ a₂ b₁ b₂ : E} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h₂ : Orth a₂ b₂) :
    osum a₁ b₁ ≤ osum a₂ b₂ :=
  le_trans (osum_le_osum_right hb (orth_mono_left ha h₂)) (osum_le_osum_left ha h₂)

/-- Ortho-difference `b ⊖ a := (a ⊕ b')'` in an effect algebra; when `a ≤ b`, this is the unique
element `c` satisfying `oadd a c = some b`. -/
def odiff (b a : E) : E :=
  ocompl (osum a (ocompl b))

/-- Definitional unfolding of `EffectAlgebra.odiff`. -/
theorem odiff_def (b a : E) : odiff b a = ocompl (osum a (ocompl b)) :=
  rfl

/-- When `a ≤ b`, `oadd a (odiff b a) = some b`. -/
theorem oadd_odiff {a b : E} (h : a ≤ b) : oadd a (odiff b a) = some b := by
  have horth : Orth a (ocompl b) :=
    orth_iff_le_ocompl.mpr (by simpa only [ocompl_ocompl] using h)
  have hs : oadd (ocompl b) a = some (osum a (ocompl b)) :=
    (oadd_comm (ocompl b) a).trans (oadd_eq_some_osum horth)
  obtain ⟨e, hae, hbe⟩ := oadd_assoc_exists hs (oadd_ocompl (osum a (ocompl b)))
  have heb : e = b := (eq_ocompl_of_oadd_eq_one hbe).trans (ocompl_ocompl b)
  rwa [heb] at hae

/-- When `a ≤ b`, `a` and `odiff b a` are orthogonal. -/
theorem orth_odiff {a b : E} (h : a ≤ b) : Orth a (odiff b a) :=
  orth_iff_exists.mpr ⟨b, oadd_odiff h⟩

@[simp]
theorem osum_odiff {a b : E} (h : a ≤ b) : osum a (odiff b a) = b :=
  osum_of_oadd_eq_some (oadd_odiff h)

/-- Uniqueness of the ortho-difference: if `oadd a c = some b`, then `c = odiff b a`. -/
theorem eq_odiff_of_oadd_eq {a b c : E} (h : oadd a c = some b) : c = odiff b a :=
  oadd_left_cancel h (oadd_odiff ((le_iff_exists_oadd a b).mpr ⟨c, h⟩))

/-- When `a ≤ b`, `odiff b a ≤ b`. -/
theorem odiff_le {a b : E} (h : a ≤ b) : odiff b a ≤ b :=
  (le_osum_right (orth_odiff h)).trans_eq (osum_odiff h)

@[simp, grind =]
theorem odiff_zero (b : E) : odiff b 0 = b := by
  rw [odiff_def, zero_osum, ocompl_ocompl]

@[simp, grind =]
theorem odiff_self (a : E) : odiff a a = 0 := by
  rw [odiff_def, osum_ocompl_self, ocompl_one]

@[simp, grind =]
theorem one_odiff (a : E) : odiff 1 a = ocompl a := by
  rw [odiff_def, ocompl_one, osum_zero]

/-- Double ortho-difference involution: when `a ≤ b`, `odiff b (odiff b a) = a`. -/
@[simp]
theorem odiff_odiff_self {a b : E} (h : a ≤ b) : odiff b (odiff b a) = a :=
  (eq_odiff_of_oadd_eq ((oadd_comm (odiff b a) a).trans (oadd_odiff h))).symm

/-- Cancellation of `osum` on the left by `odiff`: when `Orth a b`, `odiff (osum a b) a = b`. -/
@[simp]
theorem odiff_osum_left {a b : E} (h : Orth a b) : odiff (osum a b) a = b :=
  (eq_odiff_of_oadd_eq (oadd_eq_some_osum h)).symm

/-- Cancellation of `osum` on the right by `odiff`: when `Orth a b`, `odiff (osum a b) b = a`. -/
@[simp]
theorem odiff_osum_right_self {a b : E} (h : Orth a b) : odiff (osum a b) b = a := by
  rw [osum_comm, odiff_osum_left (orth_symm h)]

/-- Telescopic orthogonality of successive ortho-differences: if `a ≤ b` and `b ≤ c`, then
`Orth (odiff c b) (odiff b a)`. -/
theorem orth_odiff_odiff {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    Orth (odiff c b) (odiff b a) := by
  obtain ⟨w, hw, _⟩ := oadd_assoc_exists (oadd_odiff hab) (oadd_odiff hbc)
  exact orth_symm (orth_iff_exists.mpr ⟨w, hw⟩)

/-- Telescopic sum of successive ortho-differences: if `a ≤ b` and `b ≤ c`, then
`osum (odiff c b) (odiff b a) = odiff c a`. -/
theorem osum_odiff_odiff {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    osum (odiff c b) (odiff b a) = odiff c a := by
  obtain ⟨w, hw, haw⟩ := oadd_assoc_exists (oadd_odiff hab) (oadd_odiff hbc)
  rw [osum_comm, osum_of_oadd_eq_some hw]
  exact eq_odiff_of_oadd_eq haw

/-- If `a ≤ b` and `b ≤ c`, then `odiff c b ≤ odiff c a`. -/
theorem odiff_le_odiff_left {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    odiff c b ≤ odiff c a :=
  (le_osum_left (orth_odiff_odiff hab hbc)).trans_eq (osum_odiff_odiff hab hbc)

/-- If `a ≤ b` and `b ≤ c`, then `odiff (odiff c a) (odiff c b) = odiff b a`. -/
theorem odiff_odiff_right {a b c : E} (hab : a ≤ b) (hbc : b ≤ c) :
    odiff (odiff c a) (odiff c b) = odiff b a := by
  rw [← osum_odiff_odiff hab hbc, odiff_osum_left (orth_odiff_odiff hab hbc)]

/-- Translation invariance of `odiff`: if `a₁ ≤ a₂` and `Orth a₂ b`, then
`odiff (osum a₂ b) (osum a₁ b) = odiff a₂ a₁`. -/
theorem odiff_osum_right {a₁ a₂ b : E} (ha : a₁ ≤ a₂) (hb : Orth a₂ b) :
    odiff (osum a₂ b) (osum a₁ b) = odiff a₂ a₁ := by
  have h1 : oadd (odiff a₂ a₁) a₁ = some a₂ :=
    (oadd_comm (odiff a₂ a₁) a₁).trans (oadd_odiff ha)
  obtain ⟨s, hs, hsum⟩ := oadd_assoc_exists h1 (oadd_eq_some_osum hb)
  rw [← osum_of_oadd_eq_some hs] at hsum
  exact (eq_odiff_of_oadd_eq ((oadd_comm (osum a₁ b) (odiff a₂ a₁)).trans hsum)).symm

/-! ### 6. Sharp Elements (Gudder 1998) -/

/-- An element `a` of an effect algebra is *sharp* (Gudder 1998) if the greatest lower bound of
`a` and `a'` is `0`, i.e., every `x ≤ a` with `x ≤ ocompl a` satisfies `x = 0`. -/
def IsSharp (a : E) : Prop :=
  ∀ ⦃x : E⦄, x ≤ a → x ≤ ocompl a → x = 0

/-- Definitional unfolding of `EffectAlgebra.IsSharp`. -/
theorem isSharp_def (a : E) : IsSharp a ↔ ∀ ⦃x : E⦄, x ≤ a → x ≤ ocompl a → x = 0 :=
  Iff.rfl

/-- `IsSharp a` holds iff `0` is the greatest lower bound of `{a, ocompl a}`. -/
theorem isSharp_iff_isGLB {a : E} : IsSharp a ↔ IsGLB {a, ocompl a} (0 : E) := by
  constructor
  · intro hs
    refine ⟨fun y _ ↦ zero_le y, fun x hx ↦ le_zero_iff.mpr ?_⟩
    exact hs (hx (Set.mem_insert a _)) (hx (Set.mem_insert_of_mem a rfl))
  · rintro ⟨_, hglb⟩ x hxa hxa'
    refine le_zero_iff.mp (hglb ?_)
    rintro y (rfl | rfl)
    · exact hxa
    · exact hxa'

@[simp]
theorem isSharp_zero : IsSharp (0 : E) :=
  fun _ hx _ ↦ le_zero_iff.mp hx

@[simp]
theorem isSharp_one : IsSharp (1 : E) :=
  fun _ _ hx ↦ le_zero_iff.mp (ocompl_one (E := E) ▸ hx)

@[simp]
theorem isSharp_ocompl_iff {a : E} : IsSharp (ocompl a) ↔ IsSharp a := by
  constructor
  · intro h x hxa hxa'
    exact h hxa' ((ocompl_ocompl a).symm ▸ hxa)
  · intro h x hxa' hxa
    exact h ((ocompl_ocompl a) ▸ hxa) hxa'

/-- If `a` is sharp and orthogonal to itself (`Orth a a`), then `a = 0`. -/
theorem eq_zero_of_isSharp_of_orth_self {a : E} (hs : IsSharp a) (ho : Orth a a) : a = 0 :=
  hs le_rfl (orth_iff_le_ocompl.mp ho)

/-- Minimal-upper-bound property for sharp orthosums: if `IsSharp a`, `Orth a b`, `a ≤ u`,
`b ≤ u`, and `u ≤ osum a b`, then `u = osum a b`. -/
theorem eq_osum_of_isSharp_of_le {a b u : E} (ha : IsSharp a) (hab : Orth a b)
    (hau : a ≤ u) (hbu : b ≤ u) (hu : u ≤ osum a b) : u = osum a b := by
  let d := odiff (osum a b) u
  have hud : oadd u d = some (osum a b) := oadd_odiff hu
  have had : Orth a d := orth_mono_left hau (orth_odiff hu)
  have hd_le_a' : d ≤ ocompl a := orth_iff_le_ocompl_left.mp had
  obtain ⟨w, hbw, hbw_eq⟩ := oadd_assoc_exists (oadd_odiff hbu) hud
  have hw_eq_a : w = a :=
    oadd_left_cancel hbw_eq ((oadd_comm b a).trans (oadd_eq_some_osum hab))
  have hd_le_a : d ≤ a :=
    (le_iff_exists_oadd d a).mpr ⟨odiff u b, (oadd_comm d (odiff u b)).trans (hw_eq_a ▸ hbw)⟩
  have hd0 : d = 0 := ha hd_le_a hd_le_a'
  have hud0 : oadd u 0 = some (osum a b) := hd0 ▸ hud
  exact Option.some.inj ((oadd_zero u).symm.trans hud0)

variable (E) in
/-- The subset `{a : E | IsSharp a}` of sharp elements of an effect algebra `E`. -/
def sharpSet : Set E :=
  {a : E | IsSharp a}

variable (E) in
/-- Definitional unfolding of `EffectAlgebra.sharpSet`. -/
theorem sharpSet_def : sharpSet E = {a : E | IsSharp a} :=
  rfl

@[simp, grind =]
theorem mem_sharpSet_iff {a : E} : a ∈ sharpSet E ↔ IsSharp a :=
  Iff.rfl

variable (E) in
/-- An effect algebra `E` is an *orthoalgebra* if every element of `E` is sharp. -/
def IsOrthoalgebra : Prop :=
  ∀ a : E, IsSharp a

variable (E) in
/-- Definitional unfolding of `EffectAlgebra.IsOrthoalgebra`. -/
theorem isOrthoalgebra_def : IsOrthoalgebra E ↔ ∀ a : E, IsSharp a :=
  Iff.rfl

/-- An effect algebra is an orthoalgebra if and only if `0` is its unique isotropic element
(`∀ x : E, Orth x x → x = 0`). -/
theorem isOrthoalgebra_iff_forall_orth_self_eq_zero :
    IsOrthoalgebra E ↔ ∀ x : E, Orth x x → x = 0 := by
  constructor
  · exact fun h x hx ↦ eq_zero_of_isSharp_of_orth_self (h x) hx
  · intro h a x hxa hxa'
    exact h x (orth_mono_right hxa (orth_iff_le_ocompl.mpr hxa'))

end CoreAPI

end EffectAlgebra

/-! ### 7. Effect Algebra Morphisms -/

section Morphisms

/-- A morphism of effect algebras (Foulis–Bennett 1994) is a map `E → F` preserving `1` and all
defined orthogonal sums (`oadd a b = some c → oadd (f a) (f b) = some (f c)`). -/
structure EffectHom (E : Type u) (F : Type v) [EffectAlgebra E] [EffectAlgebra F] where
  /-- The underlying function of an effect algebra morphism. -/
  toFun : E → F
  /-- Preservation of the unit element `1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of defined orthogonal sums. -/
  map_oadd' : ∀ {a b c : E},
    EffectAlgebra.oadd a b = some c → EffectAlgebra.oadd (toFun a) (toFun b) = some (toFun c)

namespace EffectHom

variable {E : Type u} {F : Type v} {G : Type w} {H : Type*}
  [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G] [EffectAlgebra H]

/-- `FunLike` coercion for bundled effect algebra morphisms. -/
instance instFunLike : FunLike (EffectHom E F) E F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `EffectHom` is a `OneHomClass` morphism. -/
instance instOneHomClass : OneHomClass (EffectHom E F) E F where
  map_one f := f.map_one'

/-- Every `EffectHom` preserves `0` (`ZeroHomClass`). -/
instance instZeroHomClass : ZeroHomClass (EffectHom E F) E F where
  map_zero f := by
    have h := f.map_oadd' (EffectAlgebra.zero_oadd (1 : E))
    rw [f.map_one'] at h
    exact EffectAlgebra.eq_zero_of_oadd_one_isSome (EffectAlgebra.orth_iff_exists.mpr ⟨1, h⟩)

/-- Every `EffectHom` is monotone (`OrderHomClass`). -/
instance instOrderHomClass : OrderHomClass (EffectHom E F) E F where
  map_rel f a b hab := by
    obtain ⟨c, hc⟩ := (EffectAlgebra.le_iff_exists_oadd a b).mp hab
    exact (EffectAlgebra.le_iff_exists_oadd (f a) (f b)).mpr ⟨f c, f.map_oadd' hc⟩

@[simp, grind =]
theorem toFun_eq_coe (f : EffectHom E F) : f.toFun = f :=
  rfl

@[simp, grind =]
theorem coe_mk (f : E → F)
    (h1 : f 1 = 1)
    (hoadd : ∀ {a b c : E},
      EffectAlgebra.oadd a b = some c → EffectAlgebra.oadd (f a) (f b) = some (f c)) :
    ⇑(EffectHom.mk f h1 hoadd) = f :=
  rfl

/-- Extensionality for effect algebra morphisms. -/
@[ext]
theorem ext {f g : EffectHom E F} (h : ∀ a : E, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Effect algebra morphisms preserve `1`. -/
theorem map_one (f : EffectHom E F) : f 1 = 1 :=
  f.map_one'

/-- Effect algebra morphisms preserve defined orthogonal sums. -/
theorem map_oadd (f : EffectHom E F) {a b c : E} (h : EffectAlgebra.oadd a b = some c) :
    EffectAlgebra.oadd (f a) (f b) = some (f c) :=
  f.map_oadd' h

/-- Effect algebra morphisms preserve `0`. -/
theorem map_zero (f : EffectHom E F) : f 0 = 0 :=
  ZeroHomClass.map_zero f

/-- Effect algebra morphisms preserve orthosupplements. -/
@[simp, grind =]
theorem map_ocompl (f : EffectHom E F) (a : E) :
    f (EffectAlgebra.ocompl a) = EffectAlgebra.ocompl (f a) := by
  have h := f.map_oadd (EffectAlgebra.oadd_ocompl a)
  rw [f.map_one] at h
  exact EffectAlgebra.eq_ocompl_of_oadd_eq_one h

/-- Effect algebra morphisms preserve orthogonality (`Orth`). -/
theorem map_orth (f : EffectHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    EffectAlgebra.Orth (f a) (f b) :=
  EffectAlgebra.orth_iff_exists.mpr
    ⟨f (EffectAlgebra.osum a b), f.map_oadd (EffectAlgebra.oadd_eq_some_osum h)⟩

/-- Effect algebra morphisms preserve orthogonal sums `osum` on orthogonal pairs. -/
theorem map_osum (f : EffectHom E F) {a b : E} (h : EffectAlgebra.Orth a b) :
    f (EffectAlgebra.osum a b) = EffectAlgebra.osum (f a) (f b) :=
  (EffectAlgebra.osum_of_oadd_eq_some (f.map_oadd (EffectAlgebra.oadd_eq_some_osum h))).symm

/-- Effect algebra morphisms preserve ortho-differences `odiff` when `a ≤ b`. -/
theorem map_odiff (f : EffectHom E F) {a b : E} (h : a ≤ b) :
    f (EffectAlgebra.odiff b a) = EffectAlgebra.odiff (f b) (f a) :=
  EffectAlgebra.eq_odiff_of_oadd_eq (f.map_oadd (EffectAlgebra.oadd_odiff h))

/-- Every effect algebra morphism is monotone. -/
theorem mono (f : EffectHom E F) : Monotone f :=
  OrderHomClass.mono f

variable (E) in
/-- Identity morphism on an effect algebra `E`. -/
def id : EffectHom E E where
  toFun := _root_.id
  map_one' := rfl
  map_oadd' h := h

variable (E) in
/-- Definitional unfolding of `EffectHom.id`. -/
theorem id_def : EffectHom.id E = ⟨_root_.id, rfl, fun h ↦ h⟩ :=
  rfl

/-- `EffectHom E E` is inhabited by `EffectHom.id E`. -/
instance instInhabited : Inhabited (EffectHom E E) :=
  ⟨EffectHom.id E⟩

@[simp, grind =]
theorem coe_id : ⇑(EffectHom.id E) = _root_.id :=
  rfl

@[simp, grind =]
theorem id_apply (a : E) : EffectHom.id E a = a :=
  rfl

/-- Composition of effect algebra morphisms. -/
def comp (g : EffectHom F G) (f : EffectHom E F) : EffectHom E G where
  toFun a := g (f a)
  map_one' := (congrArg g f.map_one).trans g.map_one
  map_oadd' h := g.map_oadd (f.map_oadd h)

/-- Definitional unfolding of `EffectHom.comp`. -/
theorem comp_def (g : EffectHom F G) (f : EffectHom E F) :
    g.comp f =
      ⟨fun a ↦ g (f a), (congrArg g f.map_one).trans g.map_one,
        fun h ↦ g.map_oadd (f.map_oadd h)⟩ :=
  rfl

@[simp, grind =]
theorem coe_comp (g : EffectHom F G) (f : EffectHom E F) : ⇑(g.comp f) = g ∘ f :=
  rfl

@[simp, grind =]
theorem comp_apply (g : EffectHom F G) (f : EffectHom E F) (a : E) : g.comp f a = g (f a) :=
  rfl

@[simp, grind =]
theorem comp_id (f : EffectHom E F) : f.comp (EffectHom.id E) = f := by
  ext; rfl

@[simp, grind =]
theorem id_comp (f : EffectHom E F) : (EffectHom.id F).comp f = f := by
  ext; rfl

/-- Associativity of composition of effect algebra morphisms. -/
theorem comp_assoc (h : EffectHom G H) (g : EffectHom F G) (f : EffectHom E F) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end EffectHom

end Morphisms

/-! ### 8. Canonical Models: `Bool` and Ordered-Ring Unit Intervals `Set.Icc (0 : R) 1` -/

namespace EffectAlgebra

section BoolModel

/-- Canonical two-element Boolean effect algebra structure on `Bool` (`0 = false`, `1 = true`,
`ocompl = !`, and `a ⊕ b = some (a || b)` iff `¬(a && b)`), reusing Mathlib's `Zero`, `One`, and
`PartialOrder` instances without diamonds. -/
instance instEffectAlgebraBool : EffectAlgebra Bool :=
  ofCoreWithOrder
    (fun a b ↦ if a && b then none else some (a || b))
    (!·)
    Bool.false_ne_true
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun {a b} h ↦ by cases a <;> cases b <;> cases h <;> rfl)
    (fun {a} h ↦ by cases a <;> cases h; rfl)
    (fun a b ↦ by
      cases a <;> cases b
      · exact ⟨fun _ ↦ ⟨false, rfl⟩, fun _ ↦ le_rfl⟩
      · exact ⟨fun _ ↦ ⟨true, rfl⟩, fun _ ↦ Bool.false_le true⟩
      · constructor
        · intro h; cases Bool.false_ne_true (le_antisymm (Bool.false_le true) h)
        · rintro ⟨c, hc⟩; cases c <;> cases hc
      · exact ⟨fun _ ↦ ⟨false, rfl⟩, fun _ ↦ le_rfl⟩)

@[simp, grind =]
theorem ocompl_bool (a : Bool) : ocompl a = !a :=
  rfl

@[simp, grind =]
theorem orth_bool_iff {a b : Bool} : Orth a b ↔ (a && b) = false := by
  cases a <;> cases b
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩

@[simp, grind =]
theorem osum_bool (a b : Bool) : osum a b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

/-- Every element of the two-element Boolean effect algebra `Bool` is sharp. -/
@[simp]
theorem isSharp_bool (a : Bool) : IsSharp a := by
  cases a
  · exact isSharp_zero
  · exact isSharp_one

end BoolModel

section UnitIntervalModel

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma icc_dite_pos {a b : Set.Icc (0 : R) 1} {hdec : Decidable ((a : R) + b ≤ 1)}
    (h : (a : R) + b ≤ 1) :
    @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) hdec
      (fun hp ↦ some ⟨(a : R) + b, ⟨add_nonneg a.2.1 b.2.1, hp⟩⟩) (fun _ ↦ none) =
      some ⟨(a : R) + b, ⟨add_nonneg a.2.1 b.2.1, h⟩⟩ := by
  cases hdec with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma icc_dite_neg {a b : Set.Icc (0 : R) 1} {hdec : Decidable ((a : R) + b ≤ 1)}
    (h : ¬ ((a : R) + b ≤ 1)) :
    @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) hdec
      (fun hp ↦ some ⟨(a : R) + b, ⟨add_nonneg a.2.1 b.2.1, hp⟩⟩) (fun _ ↦ none) = none := by
  cases hdec with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

/-- Standard Foulis–Bennett interval effect algebra structure on `Set.Icc (0 : R) 1` over any
linearly ordered unital ring `R` (specializing simultaneously to `Set.Icc (0 : ℤ) 1`,
`Set.Icc (0 : ℚ) 1`, and `unitInterval = Set.Icc (0 : ℝ) 1`), reusing Mathlib's `Zero`, `One`, and
`PartialOrder` instances without diamonds. -/
noncomputable instance instEffectAlgebraIcc : EffectAlgebra (Set.Icc (0 : R) 1) :=
  ofCoreWithOrder
    (fun a b ↦
      @dite (Option (Set.Icc (0 : R) 1)) ((a : R) + b ≤ 1) (Classical.propDecidable _)
        (fun h ↦ some ⟨(a : R) + b, ⟨add_nonneg a.2.1 b.2.1, h⟩⟩)
        (fun _ ↦ none))
    (fun a ↦ ⟨1 - a, Set.Icc.one_sub_mem a.2⟩)
    (fun h ↦ _root_.zero_ne_one (α := R) (congrArg Subtype.val h))
    (fun a b ↦ by
      by_cases h : (a : R) + b ≤ 1
      · have h' : (b : R) + a ≤ 1 := by rwa [add_comm]
        rw [icc_dite_pos h, icc_dite_pos h']
        congr 1; ext; exact add_comm _ _
      · have h' : ¬ ((b : R) + a ≤ 1) := by rwa [add_comm]
        rw [icc_dite_neg h, icc_dite_neg h'])
    (fun a b c ↦ by
      by_cases hab : (a : R) + b ≤ 1
      · rw [icc_dite_pos hab, Option.bind_some]
        by_cases habc : ((a : R) + b) + c ≤ 1
        · have hbc : (b : R) + c ≤ 1 :=
            (le_add_of_nonneg_left a.2.1).trans (by rwa [← add_assoc])
          have habc' : (a : R) + (b + c) ≤ 1 := by rwa [← add_assoc]
          rw [icc_dite_pos habc, icc_dite_pos hbc, Option.bind_some, icc_dite_pos habc']
          congr 1; ext; exact add_assoc _ _ _
        · rw [icc_dite_neg habc]
          by_cases hbc : (b : R) + c ≤ 1
          · have habc' : ¬ ((a : R) + (b + c) ≤ 1) := by rwa [← add_assoc]
            rw [icc_dite_pos hbc, Option.bind_some, icc_dite_neg habc']
          · rw [icc_dite_neg hbc, Option.bind_none]
      · rw [icc_dite_neg hab, Option.bind_none]
        by_cases hbc : (b : R) + c ≤ 1
        · have habc' : ¬ ((a : R) + (b + c) ≤ 1) := by
            intro h
            apply hab
            exact (le_add_of_nonneg_right c.2.1).trans (by rwa [add_assoc])
          rw [icc_dite_pos hbc, Option.bind_some, icc_dite_neg habc']
        · rw [icc_dite_neg hbc, Option.bind_none])
    (fun a ↦ by
      have h : (a : R) + (1 - a) ≤ 1 := by rw [add_sub_cancel]
      rw [icc_dite_pos h]
      congr 1; ext; exact add_sub_cancel (a : R) 1)
    (fun {a b} h ↦ by
      by_cases hab : (a : R) + b ≤ 1
      · rw [icc_dite_pos hab] at h
        have hv : (a : R) + b = 1 := congrArg Subtype.val (Option.some.inj h)
        ext; exact eq_sub_of_add_eq' hv
      · rw [icc_dite_neg hab] at h; cases h)
    (fun {a} h ↦ by
      by_cases ha : (a : R) + (1 : Set.Icc (0 : R) 1) ≤ 1
      · ext
        have ha1 : (a : R) + 1 ≤ 1 := by simpa only [Set.Icc.coe_one] using ha
        have ha0 : (a : R) ≤ 0 := add_le_iff_nonpos_left.mp ha1
        exact le_antisymm ha0 a.2.1
      · rw [icc_dite_neg ha] at h; cases h)
    (fun a b ↦ by
      constructor
      · intro hab
        have hle : (a : R) ≤ b := hab
        refine ⟨⟨(b : R) - a, ⟨sub_nonneg.mpr hle, (sub_le_self (b : R) a.2.1).trans b.2.2⟩⟩, ?_⟩
        have hsum : (a : R) + ((b : R) - a) ≤ 1 := by rw [add_sub_cancel]; exact b.2.2
        rw [icc_dite_pos hsum]
        congr 1; ext; exact add_sub_cancel (a : R) b
      · rintro ⟨c, hc⟩
        by_cases hac : (a : R) + c ≤ 1
        · rw [icc_dite_pos hac] at hc
          have hv : (a : R) + c = b := congrArg Subtype.val (Option.some.inj hc)
          change (a : R) ≤ b
          rw [← hv]
          exact le_add_of_nonneg_right c.2.1
        · rw [icc_dite_neg hac] at hc; cases hc)

@[simp, grind =]
theorem coe_ocompl_icc (a : Set.Icc (0 : R) 1) :
    ((ocompl a : Set.Icc (0 : R) 1) : R) = 1 - a :=
  rfl

/-- When `(a : R) + b ≤ 1`, `oadd a b` in `Set.Icc (0 : R) 1` equals `some ⟨a + b, _⟩`. -/
theorem oadd_icc_of_add_le_one {a b : Set.Icc (0 : R) 1} (h : (a : R) + b ≤ 1) :
    oadd a b = some ⟨(a : R) + b, ⟨add_nonneg a.2.1 b.2.1, h⟩⟩ :=
  icc_dite_pos h

/-- When `1 < (a : R) + b`, `oadd a b` in `Set.Icc (0 : R) 1` equals `none`. -/
theorem oadd_icc_of_one_lt_add {a b : Set.Icc (0 : R) 1} (h : 1 < (a : R) + b) :
    oadd a b = none :=
  icc_dite_neg (not_le.mpr h)

@[simp, grind =]
theorem orth_icc_iff {a b : Set.Icc (0 : R) 1} :
    Orth a b ↔ (a : R) + b ≤ 1 := by
  constructor
  · intro h
    by_contra hlt
    rw [orth_def, oadd_icc_of_one_lt_add (not_le.mp hlt)] at h
    cases h
  · intro h
    rw [orth_def, oadd_icc_of_add_le_one h]
    rfl

@[simp, grind =]
theorem coe_osum_icc_of_add_le_one {a b : Set.Icc (0 : R) 1} (h : (a : R) + b ≤ 1) :
    ((osum a b : Set.Icc (0 : R) 1) : R) = a + b := by
  rw [osum_of_oadd_eq_some (oadd_icc_of_add_le_one h)]

/-- When `Orth a b` holds in `Set.Icc (0 : R) 1`, `(osum a b : R) = a + b`. -/
theorem coe_osum_icc_of_orth {a b : Set.Icc (0 : R) 1} (h : Orth a b) :
    ((osum a b : Set.Icc (0 : R) 1) : R) = a + b :=
  coe_osum_icc_of_add_le_one (orth_icc_iff.mp h)

@[simp, grind =]
theorem coe_odiff_icc {a b : Set.Icc (0 : R) 1} (h : a ≤ b) :
    ((odiff b a : Set.Icc (0 : R) 1) : R) = b - a := by
  have hab : (a : R) + (1 - b) ≤ 1 :=
    (add_le_add_left (show (a : R) ≤ b from h) _).trans_eq (add_sub_cancel _ _)
  rw [odiff_def, coe_ocompl_icc, coe_osum_icc_of_add_le_one (by simpa using hab),
    coe_ocompl_icc, add_comm (a : R) (1 - b), ← sub_sub, sub_sub_cancel]

/-- In the interval effect algebra `Set.Icc (0 : R) 1` over any linearly ordered unital ring `R`,
an element is sharp if and only if it equals `0` or `1`. -/
theorem isSharp_icc_iff {x : Set.Icc (0 : R) 1} : IsSharp x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hs
    rcases le_total x (ocompl x) with h | h
    · exact Or.inl (hs le_rfl h)
    · exact Or.inr (ocompl_eq_zero_iff.mp (hs h le_rfl))
  · rintro (rfl | rfl)
    · exact isSharp_zero
    · exact isSharp_one

end UnitIntervalModel

section ProdModel

variable {E F : Type*} [EffectAlgebra E] [EffectAlgebra F]

private lemma prodOadd_eq_some_iff {a b c : E × F} :
    ((oadd a.1 b.1).bind fun c₁ ↦ (oadd a.2 b.2).map (c₁, ·)) = some c ↔
      oadd a.1 b.1 = some c.1 ∧ oadd a.2 b.2 = some c.2 := by
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.ext_iff]
  constructor
  · rintro ⟨c₁, h₁, c₂, h₂, rfl, rfl⟩
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨c.1, h₁, c.2, h₂, rfl, rfl⟩

/-- Direct product `E × F` of two effect algebras, with componentwise `0 = (0, 0)`,
`1 = (1, 1)`, partial order, `ocompl`, and partial orthogonal sum, reusing Mathlib's `Zero`,
`One`, and `PartialOrder` instances on `E × F` without diamonds. -/
instance instEffectAlgebraProd : EffectAlgebra (E × F) :=
  ofCoreWithOrder
    (fun a b ↦ (oadd a.1 b.1).bind fun c₁ ↦ (oadd a.2 b.2).map (c₁, ·))
    (fun a ↦ (ocompl a.1, ocompl a.2))
    (fun h ↦ EffectAlgebra.zero_ne_one (E := E) (congrArg Prod.fst h))
    (fun a b ↦ by
      refine Option.ext (fun z ↦ ?_)
      simp only [prodOadd_eq_some_iff, oadd_comm a.1 b.1, oadd_comm a.2 b.2])
    (fun a b c ↦ by
      refine Option.ext (fun z ↦ ?_)
      rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
      simp only [prodOadd_eq_some_iff]
      constructor
      · rintro ⟨ab, ⟨hab₁, hab₂⟩, habc₁, habc₂⟩
        obtain ⟨bc₁, hbc₁, habc₁'⟩ := oadd_assoc_exists hab₁ habc₁
        obtain ⟨bc₂, hbc₂, habc₂'⟩ := oadd_assoc_exists hab₂ habc₂
        exact ⟨(bc₁, bc₂), ⟨hbc₁, hbc₂⟩, habc₁', habc₂'⟩
      · rintro ⟨bc, ⟨hbc₁, hbc₂⟩, habc₁, habc₂⟩
        obtain ⟨ab₁, hab₁, habc₁'⟩ := oadd_assoc_exists' hbc₁ habc₁
        obtain ⟨ab₂, hab₂, habc₂'⟩ := oadd_assoc_exists' hbc₂ habc₂
        exact ⟨(ab₁, ab₂), ⟨hab₁, hab₂⟩, habc₁', habc₂'⟩)
    (fun a ↦ by exact prodOadd_eq_some_iff.mpr ⟨oadd_ocompl a.1, oadd_ocompl a.2⟩)
    (fun {a b} h ↦ by
      obtain ⟨h₁, h₂⟩ := prodOadd_eq_some_iff.mp h
      exact Prod.ext (eq_ocompl_of_oadd_eq_one h₁) (eq_ocompl_of_oadd_eq_one h₂))
    (fun {a} h ↦ by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨h₁, h₂⟩ := prodOadd_eq_some_iff.mp hc
      exact Prod.ext
        (eq_zero_of_oadd_one_isSome (orth_iff_exists.mpr ⟨c.1, h₁⟩))
        (eq_zero_of_oadd_one_isSome (orth_iff_exists.mpr ⟨c.2, h₂⟩)))
    (fun a b ↦ by
      rw [Prod.le_def, le_iff_exists_oadd, le_iff_exists_oadd]
      constructor
      · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
        exact ⟨(c₁, c₂), prodOadd_eq_some_iff.mpr ⟨hc₁, hc₂⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨h₁, h₂⟩ := prodOadd_eq_some_iff.mp hc
        exact ⟨⟨c.1, h₁⟩, ⟨c.2, h₂⟩⟩)

@[simp, grind =]
theorem ocompl_prod (a : E × F) : ocompl a = (ocompl a.1, ocompl a.2) :=
  rfl

@[simp, grind =]
theorem orth_prod_iff {a b : E × F} : Orth a b ↔ Orth a.1 b.1 ∧ Orth a.2 b.2 := by
  rw [orth_iff_le_ocompl, Prod.le_def, ocompl_prod, orth_iff_le_ocompl, orth_iff_le_ocompl]

@[simp, grind =]
theorem oadd_prod_eq_some_iff {a b c : E × F} :
    oadd a b = some c ↔ oadd a.1 b.1 = some c.1 ∧ oadd a.2 b.2 = some c.2 :=
  prodOadd_eq_some_iff

/-- On orthogonal pairs in `E × F`, `osum` computes componentwise. -/
theorem osum_prod_of_orth {a b : E × F} (h : Orth a b) :
    osum a b = (osum a.1 b.1, osum a.2 b.2) := by
  obtain ⟨h₁, h₂⟩ := orth_prod_iff.mp h
  exact osum_of_oadd_eq_some (oadd_prod_eq_some_iff.mpr
    ⟨oadd_eq_some_osum h₁, oadd_eq_some_osum h₂⟩)

@[simp, grind =]
theorem isSharp_prod_iff {a : E × F} : IsSharp a ↔ IsSharp a.1 ∧ IsSharp a.2 := by
  constructor
  · intro hs
    refine ⟨fun x hx₁ hx₁' ↦ ?_, fun y hy₂ hy₂' ↦ ?_⟩
    · have h0 := hs (x := (x, 0)) ⟨hx₁, zero_le a.2⟩ ⟨hx₁', zero_le (ocompl a.2)⟩
      exact congrArg Prod.fst h0
    · have h0 := hs (x := (0, y)) ⟨zero_le a.1, hy₂⟩ ⟨zero_le (ocompl a.1), hy₂'⟩
      exact congrArg Prod.snd h0
  · rintro ⟨hs₁, hs₂⟩ ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨hx₁', hx₂'⟩
    exact Prod.ext (hs₁ hx₁ hx₁') (hs₂ hx₂ hx₂')

end ProdModel

section Benchmarks

/-- Every element of `Set.Icc (0 : ℤ) 1` is either `0` or `1`. -/
theorem eq_zero_or_eq_one_icc_int (x : Set.Icc (0 : ℤ) 1) : x = 0 ∨ x = 1 := by
  have hx0 : 0 ≤ (x : ℤ) := x.2.1
  have hx1 : (x : ℤ) ≤ 1 := x.2.2
  rcases (by omega : (x : ℤ) = 0 ∨ (x : ℤ) = 1) with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h1)

/-- Positive sharp benchmark: in the discrete interval effect algebra `Set.Icc (0 : ℤ) 1`, every
element is sharp. -/
theorem isSharp_icc_int (x : Set.Icc (0 : ℤ) 1) : IsSharp x :=
  isSharp_icc_iff.mpr (eq_zero_or_eq_one_icc_int x)

/-- `0` is sharp in `Set.Icc (0 : ℚ) 1`. -/
theorem isSharp_zero_icc_rat : IsSharp (0 : Set.Icc (0 : ℚ) 1) :=
  isSharp_zero

/-- `1` is sharp in `Set.Icc (0 : ℚ) 1`. -/
theorem isSharp_one_icc_rat : IsSharp (1 : Set.Icc (0 : ℚ) 1) :=
  isSharp_one

/-- Negative unsharp benchmark: the midpoint `1 / 2` in the rational interval effect algebra
`Set.Icc (0 : ℚ) 1` is not sharp (`1 / 2 ⊥ 1 / 2` while `1 / 2 ≠ 0`). -/
theorem not_isSharp_half_icc_rat :
    ¬ IsSharp (⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℚ) 1) := by
  intro hs
  let half : Set.Icc (0 : ℚ) 1 := ⟨1 / 2, by norm_num⟩
  have horth : Orth half half := by
    rw [orth_icc_iff]
    norm_num [half]
  have hzero : half = 0 := eq_zero_of_isSharp_of_orth_self hs horth
  have hval : (half : ℚ) = 0 := congrArg Subtype.val hzero
  norm_num [half] at hval

end Benchmarks

end EffectAlgebra

end QuantumLogic
