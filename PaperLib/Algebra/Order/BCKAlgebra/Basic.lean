module

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Commutative BCK-Algebras: Axioms, Order Calculus, Morphisms, Subalgebras, and Positive Cones

This module establishes the foundational equational and order-theoretic theory of commutative
BCK-algebras (`PaperLib.CommBCKAlgebra`, abbreviated cBCK-algebras), together with their
morphisms, isomorphisms, subalgebras, chains, indexed products, and canonical realizations on
positive cones of lattice-ordered abelian groups and Boolean algebras.

The class `PaperLib.CommBCKAlgebra` deliberately does not extend `LE`, `PartialOrder`, `Zero`,
or `Sub` to prevent typeclass diamonds on `NNReal`, `AddSubmonoid.nonneg`, `BooleanAlgebra`,
and dependent products.

## Main definitions

- `PaperLib.CommBCKAlgebra`: equational class of commutative BCK-algebras `(A, ⋆, 0)`.
- `PaperLib.CommBCKAlgebra.bckLe`, `PaperLib.CommBCKAlgebra.bckInf`: induced partial order and
  derived binary meet.
- `PaperLib.CommBCKAlgebra.toPartialOrder`, `PaperLib.CommBCKAlgebra.toOrderBot`,
  `PaperLib.CommBCKAlgebra.toSemilatticeInf`: explicit order and meet-semilattice conversions.
- `PaperLib.CommBCKAlgebra.bckIterSub`, `PaperLib.CommBCKAlgebra.bckFoldSub`: iterated and
  list-folded BCK-subtraction.
- `PaperLib.CommBCKAlgebra.IsChain`: totally ordered commutative BCK-algebras (cBCK-chains).
- `PaperLib.CommBCKAlgebra.Hom`, `PaperLib.CommBCKAlgebra.Equiv`,
  `PaperLib.CommBCKAlgebra.Subalgebra`: bundled homomorphisms, isomorphisms, and subalgebras.
- `PaperLib.Pi.instCommBCKAlgebra`, `PaperLib.AddSubmonoid.nonneg.instCommBCKAlgebra`,
  `PaperLib.NNReal.instCommBCKAlgebra`, `PaperLib.BooleanAlgebra.toCommBCKAlgebra`: canonical
  instances on indexed products, positive cones of lattice-ordered abelian groups, `ℝ≥0`, and
  Boolean algebras.

## Main results

- `PaperLib.CommBCKAlgebra.ext_inst`: instance extensionality from `bckSub`.
- `PaperLib.CommBCKAlgebra.bckLe_refl`, `PaperLib.CommBCKAlgebra.bckLe_antisymm`,
  `PaperLib.CommBCKAlgebra.bckLe_trans`, `PaperLib.CommBCKAlgebra.bckLe_bckInf_iff`: partial
  order and meet-semilattice axioms for `bckLe` and `bckInf`.
- `PaperLib.CommBCKAlgebra.bckSub_bckSub_bckSub_le`,
  `PaperLib.CommBCKAlgebra.bckSub_eq_self_iff_bckInf_eq_bckZero`: fundamental subtraction
  inequality and disjointness characterization.
- `PaperLib.CommBCKAlgebra.bckIterSub_add`, `PaperLib.CommBCKAlgebra.bckFoldSub_replicate`,
  `PaperLib.CommBCKAlgebra.bckInf_eq_bckZero_iff`: iterated/folded subtraction calculus and
  chain meet characterization.
- `PaperLib.AddSubmonoid.nonneg.instIsChainCommBCKAlgebra`,
  `PaperLib.NNReal.instIsChainCommBCKAlgebra`,
  `PaperLib.CommBCKAlgebra.exists_nontrivial_isChain`,
  `PaperLib.CommBCKAlgebra.not_isChain_bool_prod`,
  `PaperLib.CommBCKAlgebra.exists_nontrivial_not_isChain`: positive-cone chain instances and
  nontrivial chain/non-chain witnesses.

## References

- Y. Imai and K. Iséki, *On axiom systems of propositional calculi, XIV*,
  Proc. Japan Acad. Ser. A Math. Sci. **42** (1966), 19–22.
- K. Iséki, *On ideals in BCK-algebras*, Math. Seminar Notes **3** (1975), 1–12.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*,
  Graduate Texts in Mathematics **78**, Springer, New York, 1981.
- W. J. Blok and J. G. Raftery, *On the quasivariety of BCK-algebras and its subvarieties*,
  Algebra Universalis **33** (1995), 68–90.
- J. Meng, *Implicative commutative semigroups are equivalent to a class of BCK algebras*,
  Semigroup Forum **50** (1995), 89–96.
- W. J. Blok and C. J. Van Alten, *The finite embeddability property for residuated lattices,
  pocrims and BCK-algebras*, Algebra Universalis **48** (2002), 253–271.
-/

public section

namespace PaperLib

universe u

/-! ### Equational Definition and Instance Extensionality -/

/-- A commutative BCK-algebra `(A, ⋆, 0)` (cBCK-algebra) in the equational variety of
Tanaka–Iséki–Yutani: a binary subtraction `bckSub` and constant `bckZero` satisfying right
commutativity `(x ⋆ y) ⋆ z = (x ⋆ z) ⋆ y`, left symmetry `x ⋆ (x ⋆ y) = y ⋆ (y ⋆ x)`,
self-annihilation `x ⋆ x = 0`, and right zero identity `x ⋆ 0 = x`.

Deliberately does not extend `LE`, `PartialOrder`, `Zero`, or `Sub`, so instances on `NNReal`,
`AddSubmonoid.nonneg`, `BooleanAlgebra`, and dependent products coexist without typeclass
diamonds. -/
class CommBCKAlgebra (A : Type u) where
  /-- Binary BCK-subtraction operation `x ⋆ y`. -/
  bckSub : A → A → A
  /-- Distinguished least element `0`. -/
  bckZero : A
  /-- Right commutativity `(BCK1)`: `(x ⋆ y) ⋆ z = (x ⋆ z) ⋆ y`. -/
  bck_comm_right : ∀ x y z : A, bckSub (bckSub x y) z = bckSub (bckSub x z) y
  /-- Left symmetry `(BCK2)`: `x ⋆ (x ⋆ y) = y ⋆ (y ⋆ x)`. -/
  bck_comm_left : ∀ x y : A, bckSub x (bckSub x y) = bckSub y (bckSub y x)
  /-- Self-annihilation `(BCK3)`: `x ⋆ x = 0`. -/
  bck_self : ∀ x : A, bckSub x x = bckZero
  /-- Right zero identity `(BCK4)`: `x ⋆ 0 = x`. -/
  bck_zero_right : ∀ x : A, bckSub x bckZero = x

namespace CommBCKAlgebra

section ExtInst

/-- Extensionality for `CommBCKAlgebra` instances on the same carrier `A`: two instances with the
same `bckSub` operation are equal. -/
@[ext]
theorem ext_inst {A : Type u} {B₁ B₂ : CommBCKAlgebra A}
    (hSub : ∀ x y : A, @bckSub A B₁ x y = @bckSub A B₂ x y) : B₁ = B₂ := by
  cases B₁ with | mk f₁ z₁ _ _ hs₁ _ =>
  cases B₂ with | mk f₂ z₂ _ _ hs₂ _ =>
  have hS : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hSub x y
  have hZ : z₁ = z₂ :=
    (hs₁ z₁).symm.trans ((congrArg (fun f ↦ f z₁ z₁) hS).trans (hs₂ z₁))
  subst hS hZ
  rfl

end ExtInst

/-! ### Core Equational and Order Calculus -/

section CoreOrder
variable {A : Type*} [CommBCKAlgebra A]

/-- Self-annihilation `x ⋆ x = bckZero`. -/
@[simp, grind =] theorem bckSub_self (x : A) : bckSub x x = bckZero := bck_self x

/-- Right zero identity `x ⋆ bckZero = x`. -/
@[simp, grind =] theorem bckSub_bckZero (x : A) : bckSub x bckZero = x := bck_zero_right x

/-- Left zero annihilation `bckZero ⋆ x = bckZero`. -/
@[simp, grind =] theorem bckZero_bckSub (x : A) : bckSub bckZero x = bckZero := by
  have h0 : bckSub bckZero (bckSub bckZero x) = bckZero := by
    rw [bck_comm_left bckZero x, bckSub_bckZero, bckSub_self]
  calc
    bckSub bckZero x = bckSub (bckSub bckZero (bckSub bckZero x)) x := by rw [h0]
    _ = bckSub (bckSub bckZero x) (bckSub bckZero x) := bck_comm_right _ _ _
    _ = bckZero := bckSub_self _

/-- Induced partial order on a commutative BCK-algebra: `bckLe x y ↔ bckSub x y = bckZero`. -/
@[expose] def bckLe (x y : A) : Prop := bckSub x y = bckZero

/-- Definitional expansion of `CommBCKAlgebra.bckLe`. -/
theorem bckLe_def (x y : A) : bckLe x y = (bckSub x y = bckZero) := rfl

/-- Characterization of `bckLe x y` as `bckSub x y = bckZero`. -/
@[simp low, grind =] theorem bckLe_iff {x y : A} : bckLe x y ↔ bckSub x y = bckZero := Iff.rfl

/-- Derived lattice meet on a commutative BCK-algebra: `bckInf x y := y ⋆ (y ⋆ x)`. -/
@[expose] def bckInf (x y : A) : A := bckSub y (bckSub y x)

/-- Definitional expansion of `CommBCKAlgebra.bckInf`: `bckInf x y = bckSub y (bckSub y x)`. -/
theorem bckInf_def (x y : A) : bckInf x y = bckSub y (bckSub y x) := rfl

/-- Symmetric form of `CommBCKAlgebra.bckInf`: `bckInf x y = bckSub x (bckSub x y)`. -/
theorem bckInf_def' (x y : A) : bckInf x y = bckSub x (bckSub x y) := bck_comm_left y x

/-- Reflexivity of `bckLe`. -/
theorem bckLe_refl (x : A) : bckLe x x := bckSub_self x

/-- Antisymmetry of `bckLe`. -/
theorem bckLe_antisymm {x y : A} (hxy : bckLe x y) (hyx : bckLe y x) : x = y := by
  rw [← bckSub_bckZero x, ← bckLe_iff.mp hxy, bck_comm_left, bckLe_iff.mp hyx, bckSub_bckZero]

/-- Transitivity of `bckLe`. -/
theorem bckLe_trans {x y z : A} (hxy : bckLe x y) (hyz : bckLe y z) : bckLe x z := by
  rw [bckLe_iff]
  calc
    bckSub x z = bckSub (bckSub x (bckSub x y)) z := by rw [bckLe_iff.mp hxy, bckSub_bckZero]
    _ = bckSub (bckSub y (bckSub y x)) z := by rw [bck_comm_left]
    _ = bckSub (bckSub y z) (bckSub y x) := bck_comm_right _ _ _
    _ = bckZero := by rw [bckLe_iff.mp hyz, bckZero_bckSub]

/-- `bckZero` is the least element under `bckLe`. -/
theorem bckZero_bckLe (x : A) : bckLe bckZero x := bckZero_bckSub x

/-- An element lies below `bckZero` if and only if it equals `bckZero`. -/
theorem bckLe_bckZero_iff {x : A} : bckLe x bckZero ↔ x = bckZero := by
  rw [bckLe_iff, bckSub_bckZero]

/-- Subtraction inequality `(x ⋆ z) ⋆ (x ⋆ y) ≤ y ⋆ z`. -/
theorem bckSub_bckSub_bckSub_le (x y z : A) :
    bckLe (bckSub (bckSub x z) (bckSub x y)) (bckSub y z) := by
  rw [bckLe_iff]
  calc
    bckSub (bckSub (bckSub x z) (bckSub x y)) (bckSub y z)
      = bckSub (bckSub (bckSub x (bckSub x y)) z) (bckSub y z) := by
        rw [bck_comm_right x z (bckSub x y)]
    _ = bckSub (bckSub (bckSub y (bckSub y x)) z) (bckSub y z) := by rw [bck_comm_left]
    _ = bckSub (bckSub (bckSub y z) (bckSub y x)) (bckSub y z) := by
        rw [bck_comm_right y (bckSub y x) z]
    _ = bckSub (bckSub (bckSub y z) (bckSub y z)) (bckSub y x) := bck_comm_right _ _ _
    _ = bckZero := by rw [bckSub_self, bckZero_bckSub]

/-- Left monotonicity of `bckSub` with respect to `bckLe`. -/
theorem bckLe_bckSub_mono_left {x y : A} (h : bckLe x y) (z : A) :
    bckLe (bckSub x z) (bckSub y z) := by
  have h1 := bckLe_iff.mp (bckSub_bckSub_bckSub_le x y z)
  rwa [bck_comm_right, bckLe_iff.mp h, bckSub_bckZero] at h1

/-- Right antitonicity of `bckSub` with respect to `bckLe`. -/
theorem bckLe_bckSub_anti_right (z : A) {x y : A} (h : bckLe x y) :
    bckLe (bckSub z y) (bckSub z x) := by
  rw [bckLe_iff]
  calc
    bckSub (bckSub z y) (bckSub z x)
      = bckSub (bckSub z (bckSub z x)) y := bck_comm_right _ _ _
    _ = bckSub (bckSub x (bckSub x z)) y := by rw [bck_comm_left]
    _ = bckSub (bckSub x y) (bckSub x z) := bck_comm_right _ _ _
    _ = bckZero := by rw [bckLe_iff.mp h, bckZero_bckSub]

/-- Subtraction decreases elements: `bckSub x y ≤ x`. -/
theorem bckSub_le_self (x y : A) : bckLe (bckSub x y) x := by
  rw [bckLe_iff, bck_comm_right, bckSub_self, bckZero_bckSub]

/-- Commutativity of the derived meet `bckInf`. -/
theorem bckInf_comm (x y : A) : bckInf x y = bckInf y x := bck_comm_left y x

/-- Idempotence of the derived meet `bckInf`. -/
@[simp, grind =] theorem bckInf_self (x : A) : bckInf x x = x := by
  rw [bckInf_def, bckSub_self, bckSub_bckZero]

/-- Right zero annihilation of `bckInf`. -/
@[simp, grind =] theorem bckInf_bckZero (x : A) : bckInf x bckZero = bckZero := by
  rw [bckInf_def, bckZero_bckSub]

/-- Left zero annihilation of `bckInf`. -/
@[simp, grind =] theorem bckZero_bckInf (x : A) : bckInf bckZero x = bckZero := by
  rw [bckInf_comm, bckInf_bckZero]

/-- Left lower-bound property `bckInf x y ≤ x`. -/
theorem bckInf_le_left (x y : A) : bckLe (bckInf x y) x := by
  rw [bckInf_def']; exact bckSub_le_self x (bckSub x y)

/-- Right lower-bound property `bckInf x y ≤ y`. -/
theorem bckInf_le_right (x y : A) : bckLe (bckInf x y) y := by
  rw [bckInf_def]; exact bckSub_le_self y (bckSub y x)

/-- Greatest-lower-bound property of `bckInf`. -/
theorem le_bckInf {x y z : A} (hx : bckLe z x) (hy : bckLe z y) : bckLe z (bckInf x y) := by
  have hz : bckSub y (bckSub y z) = z := by
    rw [bck_comm_left, bckLe_iff.mp hy, bckSub_bckZero]
  have h1 : bckLe (bckSub y (bckSub y z)) (bckSub y (bckSub y x)) :=
    bckLe_bckSub_anti_right y (bckLe_bckSub_anti_right y hx)
  rwa [hz, ← bckInf_def] at h1

/-- Universal property of `bckInf`: `z ≤ bckInf x y ↔ z ≤ x ∧ z ≤ y`. -/
theorem bckLe_bckInf_iff {x y z : A} : bckLe z (bckInf x y) ↔ bckLe z x ∧ bckLe z y :=
  ⟨fun h ↦ ⟨bckLe_trans h (bckInf_le_left x y), bckLe_trans h (bckInf_le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ le_bckInf hx hy⟩

/-- Disjointness characterization: `x ⋆ y = x ↔ bckInf x y = bckZero`. -/
theorem bckSub_eq_self_iff_bckInf_eq_bckZero (x y : A) :
    bckSub x y = x ↔ bckInf x y = bckZero := by
  refine ⟨fun h ↦ ?_, fun h ↦ bckLe_antisymm (bckSub_le_self x y) ?_⟩
  · rw [bckInf_def', h, bckSub_self]
  · rw [bckLe_iff, ← bckInf_def', h]

variable (A) in
/-- Partial order on `A` induced by `CommBCKAlgebra.bckLe`. Exposed as an
`@[instance_reducible] def` (not a global instance) to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toPartialOrder : PartialOrder A where
  le := bckLe
  le_refl := bckLe_refl
  le_trans _ _ _ := bckLe_trans
  le_antisymm _ _ := bckLe_antisymm

/-- Order comparison under `CommBCKAlgebra.toPartialOrder` coincides with `bckLe`. -/
theorem toPartialOrder_le_iff (x y : A) :
    @LE.le A (toPartialOrder A).toLE x y ↔ bckLe x y := Iff.rfl

variable (A) in
/-- Bottom-element structure on `A` induced by `bckZero` and `CommBCKAlgebra.toPartialOrder`.
Exposed as an `@[instance_reducible] def` (not a global instance) to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toOrderBot : @OrderBot A (toPartialOrder A).toLE :=
  let _ := toPartialOrder A
  { bot := bckZero, bot_le := bckZero_bckLe }

/-- The bottom element of `CommBCKAlgebra.toOrderBot` equals `bckZero`. -/
theorem toOrderBot_bot :
    @Bot.bot A (@OrderBot.toBot A (toPartialOrder A).toLE (toOrderBot A)) = bckZero := rfl

variable (A) in
/-- Meet-semilattice structure on `A` induced by `CommBCKAlgebra.bckLe` and
`CommBCKAlgebra.bckInf`. Exposed as an `@[instance_reducible] def` (not a global instance) to
prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toSemilatticeInf : SemilatticeInf A where
  __ := toPartialOrder A
  inf := bckInf
  inf_le_left := bckInf_le_left
  inf_le_right := bckInf_le_right
  le_inf _ _ _ := le_bckInf

/-- Binary meet under `CommBCKAlgebra.toSemilatticeInf` evaluates to `bckInf`. -/
theorem toSemilatticeInf_inf (x y : A) :
    @Min.min A (toSemilatticeInf A).toMin x y = bckInf x y := rfl

/-! ### Iterated Subtraction and List-Folded Subtraction -/

/-- Iterated `n`-fold subtraction `x ⋆ yⁿ` in a commutative BCK-algebra (`bckIterSub x y 0 = x`,
`bckIterSub x y (n + 1) = bckSub (bckIterSub x y n) y`). -/
@[expose] def bckIterSub : A → A → ℕ → A
  | x, _, 0 => x
  | x, y, n + 1 => bckSub (bckIterSub x y n) y

/-- Definitional characterization of `CommBCKAlgebra.bckIterSub` via `Nat.rec`. -/
theorem bckIterSub_def (x y : A) (n : ℕ) :
    bckIterSub x y n = Nat.rec x (fun _ acc ↦ bckSub acc y) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (bckSub · y) ih

/-- Zero-step iterated subtraction returns the base element `x`. -/
@[simp, grind =] theorem bckIterSub_zero (x y : A) : bckIterSub x y 0 = x := rfl

/-- Successor-step recurrence for iterated subtraction. -/
@[simp, grind =] theorem bckIterSub_succ (x y : A) (n : ℕ) :
    bckIterSub x y (n + 1) = bckSub (bckIterSub x y n) y := rfl

/-- One-step iterated subtraction equals `bckSub x y`. -/
theorem bckIterSub_one (x y : A) : bckIterSub x y 1 = bckSub x y := rfl

/-- Iterated subtraction by `bckZero` leaves `x` unchanged. -/
@[simp, grind =] theorem bckIterSub_bckZero_right (x : A) (n : ℕ) :
    bckIterSub x bckZero n = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bckIterSub_succ, ih, bckSub_bckZero]

/-- Iterated subtraction from `bckZero` remains `bckZero`. -/
@[simp, grind =] theorem bckZero_bckIterSub (y : A) (n : ℕ) :
    bckIterSub bckZero y n = bckZero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bckIterSub_succ, ih, bckZero_bckSub]

/-- Each step of `bckIterSub` decreases in `bckLe`. -/
theorem bckIterSub_succ_le (x y : A) (n : ℕ) :
    bckLe (bckIterSub x y (n + 1)) (bckIterSub x y n) :=
  bckSub_le_self (bckIterSub x y n) y

/-- `bckIterSub x y` is antitone in the step count `n`. -/
theorem bckIterSub_antitone (x y : A) {m n : ℕ} (h : m ≤ n) :
    bckLe (bckIterSub x y n) (bckIterSub x y m) := by
  induction h with
  | refl => exact bckLe_refl _
  | @step k _ ih => exact bckLe_trans (bckIterSub_succ_le x y k) ih

/-- Every iterate `bckIterSub x y n` lies below `x`. -/
theorem bckIterSub_le_self (x y : A) (n : ℕ) : bckLe (bckIterSub x y n) x :=
  bckIterSub_antitone x y (Nat.zero_le n)

/-- Right commutation of `bckIterSub` with `bckSub`. -/
theorem bckIterSub_bckSub_comm (x y z : A) (n : ℕ) :
    bckSub (bckIterSub x y n) z = bckIterSub (bckSub x z) y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bckIterSub_succ, bck_comm_right, ih, bckIterSub_succ]

/-- Additivity of step counts in `bckIterSub`. -/
theorem bckIterSub_add (x y : A) (m n : ℕ) :
    bckIterSub x y (m + n) = bckIterSub (bckIterSub x y m) y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, bckIterSub_succ, bckIterSub_succ, ih]

/-- Left monotonicity of `bckIterSub` with respect to `bckLe`. -/
theorem bckIterSub_mono_left {x₁ x₂ : A} (h : bckLe x₁ x₂) (y : A) (n : ℕ) :
    bckLe (bckIterSub x₁ y n) (bckIterSub x₂ y n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact bckLe_bckSub_mono_left ih y

/-- Right antitonicity of `bckIterSub` with respect to `bckLe`. -/
theorem bckIterSub_anti_right (x : A) {y₁ y₂ : A} (h : bckLe y₁ y₂) (n : ℕ) :
    bckLe (bckIterSub x y₂ n) (bckIterSub x y₁ n) := by
  induction n with
  | zero => exact bckLe_refl x
  | succ n ih =>
    exact bckLe_trans (bckLe_bckSub_mono_left ih y₂)
      (bckLe_bckSub_anti_right (bckIterSub x y₁ n) h)

/-- Left-folded BCK-subtraction across a finite list: `(⋯((x ⋆ y₁) ⋆ y₂) ⋆ ⋯) ⋆ yₖ`. -/
@[expose] def bckFoldSub (x : A) (l : List A) : A := l.foldl bckSub x

/-- Definitional expansion of `CommBCKAlgebra.bckFoldSub`. -/
theorem bckFoldSub_def (x : A) (l : List A) : bckFoldSub x l = l.foldl bckSub x := rfl

/-- Folding subtraction over the empty list returns `x`. -/
@[simp, grind =] theorem bckFoldSub_nil (x : A) : bckFoldSub x [] = x := rfl

/-- Folding subtraction over a cons list subtracts the head element first. -/
@[simp, grind =] theorem bckFoldSub_cons (x y : A) (l : List A) :
    bckFoldSub x (y :: l) = bckFoldSub (bckSub x y) l := rfl

/-- Folding subtraction from `bckZero` stays `bckZero`. -/
@[simp, grind =] theorem bckZero_bckFoldSub (l : List A) :
    bckFoldSub (bckZero : A) l = bckZero := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [bckFoldSub_cons, bckZero_bckSub, ih]

/-- List-append associativity for `bckFoldSub`. -/
theorem bckFoldSub_append (x : A) (l₁ l₂ : List A) :
    bckFoldSub x (l₁ ++ l₂) = bckFoldSub (bckFoldSub x l₁) l₂ := List.foldl_append

/-- Right commutation of `bckFoldSub` with `bckSub`. -/
theorem bckFoldSub_bckSub_comm (x : A) (l : List A) (z : A) :
    bckSub (bckFoldSub x l) z = bckFoldSub (bckSub x z) l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [bckFoldSub_cons, bckFoldSub_cons, bck_comm_right, ih]

/-- Folding subtraction over any list decreases below `x`. -/
theorem bckFoldSub_le_self (x : A) (l : List A) : bckLe (bckFoldSub x l) x := by
  induction l generalizing x with
  | nil => exact bckLe_refl x
  | cons y l ih => exact bckLe_trans (ih (bckSub x y)) (bckSub_le_self x y)

/-- Left monotonicity of `bckFoldSub` with respect to `bckLe`. -/
theorem bckFoldSub_mono_left {x₁ x₂ : A} (h : bckLe x₁ x₂) (l : List A) :
    bckLe (bckFoldSub x₁ l) (bckFoldSub x₂ l) := by
  induction l generalizing x₁ x₂ with
  | nil => exact h
  | cons y _ ih => exact ih (bckLe_bckSub_mono_left h y)

/-- Folding subtraction over a replicated list agrees with `bckIterSub`. -/
theorem bckFoldSub_replicate (x y : A) (n : ℕ) :
    bckFoldSub x (List.replicate n y) = bckIterSub x y n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, bckFoldSub_cons, ih, ← bckIterSub_bckSub_comm, bckIterSub_succ]

end CoreOrder

/-! ### Commutative BCK-Chains -/

/-- A commutative BCK-algebra `A` is a *cBCK-chain* if its induced partial order `bckLe` is
total. -/
class IsChain (A : Type*) [CommBCKAlgebra A] : Prop where
  /-- Totality of `bckLe`. -/
  le_total : ∀ x y : A, bckLe x y ∨ bckLe y x

section IsChain

/-- Definitional equality characterizing `CommBCKAlgebra.IsChain A` via totality of `bckLe`. -/
theorem isChain_def (A : Type*) [CommBCKAlgebra A] :
    IsChain A = (∀ x y : A, bckLe x y ∨ bckLe y x) :=
  propext ⟨fun h ↦ h.le_total, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterizing `CommBCKAlgebra.IsChain A` via totality of `bckLe`. -/
theorem isChain_iff {A : Type*} [CommBCKAlgebra A] :
    IsChain A ↔ ∀ x y : A, bckLe x y ∨ bckLe y x :=
  ⟨fun h ↦ h.le_total, fun h ↦ ⟨h⟩⟩

variable {A : Type*} [CommBCKAlgebra A]

/-- When `x ≤ y`, the meet `bckInf x y` equals `x`. -/
theorem bckInf_eq_left_of_bckLe {x y : A} (h : bckLe x y) : bckInf x y = x := by
  rw [bckInf_def', bckLe_iff.mp h, bckSub_bckZero]

/-- When `y ≤ x`, the meet `bckInf x y` equals `y`. -/
theorem bckInf_eq_right_of_bckLe {x y : A} (h : bckLe y x) : bckInf x y = y := by
  rw [bckInf_def, bckLe_iff.mp h, bckSub_bckZero]

/-- In a cBCK-chain, every binary meet `bckInf x y` equals either `x` or `y`. -/
theorem bckInf_eq_left_or_right [IsChain A] (x y : A) :
    bckInf x y = x ∨ bckInf x y = y :=
  (IsChain.le_total x y).elim (fun h ↦ Or.inl (bckInf_eq_left_of_bckLe h))
    (fun h ↦ Or.inr (bckInf_eq_right_of_bckLe h))

/-- In a cBCK-chain, `bckInf x y = bckZero` if and only if `x = bckZero ∨ y = bckZero`. -/
theorem bckInf_eq_bckZero_iff [IsChain A] {x y : A} :
    bckInf x y = bckZero ↔ x = bckZero ∨ y = bckZero := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases bckInf_eq_left_or_right x y with hx | hy
    · exact Or.inl (hx.symm.trans h)
    · exact Or.inr (hy.symm.trans h)
  · rintro (rfl | rfl)
    · exact bckZero_bckInf y
    · exact bckInf_bckZero x

/-- In a cBCK-chain, `bckInf x y ≤ z` if and only if `x ≤ z ∨ y ≤ z`. -/
theorem bckInf_le_iff_of_isChain [IsChain A] {x y z : A} :
    bckLe (bckInf x y) z ↔ bckLe x z ∨ bckLe y z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases bckInf_eq_left_or_right x y with hx | hy
    · exact Or.inl (hx ▸ h)
    · exact Or.inr (hy ▸ h)
  · rintro (hx | hy)
    · exact bckLe_trans (bckInf_le_left x y) hx
    · exact bckLe_trans (bckInf_le_right x y) hy

end IsChain

/-! ### Homomorphisms and Isomorphisms -/

/-- Bundled homomorphism `f : A → B` between commutative BCK-algebras preserving `bckSub` (and hence
automatically preserving `bckZero`, `bckInf`, `bckLe`, `bckIterSub`, and `bckFoldSub`). -/
structure Hom (A B : Type*) [CommBCKAlgebra A] [CommBCKAlgebra B] where
  /-- Underlying function of a commutative BCK-algebra homomorphism. -/
  toFun : A → B
  /-- Preservation of BCK-subtraction `bckSub`. -/
  map_bckSub' (x y : A) : toFun (bckSub x y) = bckSub (toFun x) (toFun y)

namespace Hom
section
variable {A B C : Type*} [CommBCKAlgebra A] [CommBCKAlgebra B] [CommBCKAlgebra C]

/-- `FunLike` instance for commutative BCK-algebra homomorphisms. -/
instance instFunLike : FunLike (Hom A B) A B where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Extensionality for `CommBCKAlgebra.Hom`: two homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f₁ f₂ : Hom A B} (h : ∀ x : A, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Coercion equivalence between `f.toFun` and `⇑f`. -/
@[simp] theorem toFun_eq_coe (f : Hom A B) : f.toFun = f := rfl

/-- Every `CommBCKAlgebra.Hom` preserves `bckSub`. -/
@[simp, grind =] theorem map_bckSub (f : Hom A B) (x y : A) : f (bckSub x y) = bckSub (f x) (f y) :=
  f.map_bckSub' x y

/-- Every `CommBCKAlgebra.Hom` preserves `bckZero`. -/
@[simp, grind =] theorem map_bckZero (f : Hom A B) : f bckZero = bckZero := by
  rw [← bckSub_self (bckZero : A), map_bckSub, bckSub_self]

/-- Every `CommBCKAlgebra.Hom` preserves `bckInf`. -/
@[simp, grind =] theorem map_bckInf (f : Hom A B) (x y : A) :
    f (bckInf x y) = bckInf (f x) (f y) := by
  rw [bckInf_def, map_bckSub, map_bckSub, bckInf_def]

/-- Every `CommBCKAlgebra.Hom` preserves `bckLe`. -/
theorem map_bckLe {f : Hom A B} {x y : A} (h : bckLe x y) : bckLe (f x) (f y) := by
  rw [bckLe_iff, ← map_bckSub, bckLe_iff.mp h, map_bckZero]

/-- Every `CommBCKAlgebra.Hom` preserves iterated subtraction `bckIterSub`. -/
@[simp, grind =] theorem map_bckIterSub (f : Hom A B) (x y : A) (n : ℕ) :
    f (bckIterSub x y n) = bckIterSub (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bckIterSub_succ, map_bckSub, ih, bckIterSub_succ]

/-- Every `CommBCKAlgebra.Hom` preserves list-folded subtraction `bckFoldSub`. -/
@[simp, grind =] theorem map_bckFoldSub (f : Hom A B) (x : A) (l : List A) :
    f (bckFoldSub x l) = bckFoldSub (f x) (l.map f) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [bckFoldSub_cons, List.map_cons, bckFoldSub_cons, ih, map_bckSub]

variable (A) in
/-- Identity homomorphism on a commutative BCK-algebra `A`. -/
@[expose] def id : Hom A A := ⟨_root_.id, fun _ _ ↦ rfl⟩

variable (A) in
/-- Underlying function of `CommBCKAlgebra.Hom.id A`. -/
theorem id_def : ⇑(Hom.id A) = _root_.id := rfl

/-- Evaluation of the identity homomorphism `CommBCKAlgebra.Hom.id A`. -/
@[simp, grind =] theorem id_apply (x : A) : Hom.id A x = x := rfl

/-- Composition of commutative BCK-algebra homomorphisms. -/
@[expose] def comp (g : Hom B C) (f : Hom A B) : Hom A C :=
  ⟨g ∘ f, fun x y ↦ (congrArg g (f.map_bckSub x y)).trans (g.map_bckSub (f x) (f y))⟩

/-- Underlying function of `g.comp f`. -/
theorem comp_def (g : Hom B C) (f : Hom A B) : ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluation of a composite homomorphism `(g.comp f) x = g (f x)`. -/
@[simp, grind =] theorem comp_apply (g : Hom B C) (f : Hom A B) (x : A) : (g.comp f) x = g (f x) :=
  rfl

/-- Right identity law for homomorphism composition. -/
@[simp] theorem comp_id (f : Hom A B) : f.comp (Hom.id A) = f := ext fun _ ↦ rfl

/-- Left identity law for homomorphism composition. -/
@[simp] theorem id_comp (f : Hom A B) : (Hom.id B).comp f = f := ext fun _ ↦ rfl

/-- Associativity of homomorphism composition. -/
theorem comp_assoc {D : Type*} [CommBCKAlgebra D] (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end
end Hom

/-- Bundled isomorphism `e : CommBCKAlgebra.Equiv A B` between commutative BCK-algebras. -/
structure Equiv (A B : Type*) [CommBCKAlgebra A] [CommBCKAlgebra B] extends A ≃ B where
  /-- Preservation of BCK-subtraction `bckSub`. -/
  map_bckSub' (x y : A) : toFun (bckSub x y) = bckSub (toFun x) (toFun y)

namespace Equiv
section
variable {A B C : Type*} [CommBCKAlgebra A] [CommBCKAlgebra B] [CommBCKAlgebra C]

/-- `EquivLike` instance for commutative BCK-algebra isomorphisms. -/
instance instEquivLike : EquivLike (Equiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact _root_.Equiv.coe_fn_injective h

/-- Extensionality for `CommBCKAlgebra.Equiv`. -/
@[ext] theorem ext {e₁ e₂ : Equiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `Equiv` application agrees with `DFunLike` application. -/
@[simp, grind =] theorem toEquiv_apply (e : Equiv A B) (x : A) : e.toEquiv x = e x := rfl

/-- Underlying homomorphism `CommBCKAlgebra.Hom A B` of an isomorphism `e`. -/
@[expose] def toHom (e : Equiv A B) : Hom A B := ⟨e, e.map_bckSub'⟩

/-- Underlying function of `e.toHom`. -/
theorem toHom_def (e : Equiv A B) : ⇑e.toHom = ⇑e := rfl

/-- Evaluation of `e.toHom` agrees with evaluation of `e`. -/
@[simp, grind =] theorem toHom_apply (e : Equiv A B) (x : A) : e.toHom x = e x := rfl

/-- Every `CommBCKAlgebra.Equiv` preserves `bckSub`. -/
@[simp, grind =] theorem map_bckSub (e : Equiv A B) (x y : A) :
    e (bckSub x y) = bckSub (e x) (e y) := e.map_bckSub' x y

/-- Every `CommBCKAlgebra.Equiv` preserves `bckZero`. -/
@[simp, grind =] theorem map_bckZero (e : Equiv A B) : e bckZero = bckZero := e.toHom.map_bckZero

/-- Every `CommBCKAlgebra.Equiv` preserves `bckInf`. -/
@[simp, grind =] theorem map_bckInf (e : Equiv A B) (x y : A) :
    e (bckInf x y) = bckInf (e x) (e y) := e.toHom.map_bckInf x y

/-- Every `CommBCKAlgebra.Equiv` preserves `bckIterSub`. -/
@[simp, grind =] theorem map_bckIterSub (e : Equiv A B) (x y : A) (n : ℕ) :
    e (bckIterSub x y n) = bckIterSub (e x) (e y) n :=
  e.toHom.map_bckIterSub x y n

/-- Every `CommBCKAlgebra.Equiv` preserves `bckFoldSub`. -/
@[simp, grind =] theorem map_bckFoldSub (e : Equiv A B) (x : A) (l : List A) :
    e (bckFoldSub x l) = bckFoldSub (e x) (l.map e) :=
  e.toHom.map_bckFoldSub x l

variable (A) in
/-- Identity isomorphism on a commutative BCK-algebra `A`. -/
@[expose, refl] def refl : Equiv A A := ⟨_root_.Equiv.refl A, fun _ _ ↦ rfl⟩

variable (A) in
/-- Underlying function of `CommBCKAlgebra.Equiv.refl A`. -/
theorem refl_def : ⇑(Equiv.refl A) = _root_.id := rfl

/-- Evaluation of the identity isomorphism `CommBCKAlgebra.Equiv.refl A`. -/
@[simp, grind =] theorem refl_apply (x : A) : Equiv.refl A x = x := rfl

/-- Inverse of a commutative BCK-algebra isomorphism `e`. -/
@[expose, symm] def symm (e : Equiv A B) : Equiv B A where
  toEquiv := e.toEquiv.symm
  map_bckSub' y₁ y₂ := e.toEquiv.injective <|
    (e.right_inv (bckSub y₁ y₂)).trans
      ((congrArg₂ bckSub (e.right_inv y₁).symm (e.right_inv y₂).symm).trans
        (e.map_bckSub' _ _).symm)

/-- Underlying function of `e.symm`. -/
theorem symm_def (e : Equiv A B) : ⇑e.symm = e.invFun := rfl

/-- Underlying `Equiv.symm` application agrees with `e.symm`. -/
@[simp, grind =] theorem toEquiv_symm_apply (e : Equiv A B) (y : B) :
    e.toEquiv.symm y = e.symm y := rfl

/-- Left inverse identity `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : Equiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

/-- Right inverse identity `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : Equiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- Double inverse identity `e.symm.symm = e`. -/
@[simp] theorem symm_symm (e : Equiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Every `CommBCKAlgebra.Equiv` preserves and reflects `bckLe`. -/
theorem map_bckLe_iff (e : Equiv A B) {x y : A} : bckLe (e x) (e y) ↔ bckLe x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toHom.map_bckLe h⟩
  have h' := e.symm.toHom.map_bckLe h
  rwa [toHom_apply, toHom_apply, symm_apply_apply, symm_apply_apply] at h'

/-- Composition of commutative BCK-algebra isomorphisms. -/
@[expose, trans] def trans (e₁ : Equiv A B) (e₂ : Equiv B C) : Equiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_bckSub' x y :=
    (congrArg e₂.toFun (e₁.map_bckSub' x y)).trans (e₂.map_bckSub' (e₁.toFun x) (e₁.toFun y))

/-- Underlying function of `e₁.trans e₂`. -/
theorem trans_def (e₁ : Equiv A B) (e₂ : Equiv B C) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Evaluation of a composite isomorphism `(e₁.trans e₂) x = e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : Equiv A B) (e₂ : Equiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct a `CommBCKAlgebra.Equiv A B` from a bijective `CommBCKAlgebra.Hom A B`. -/
@[expose] noncomputable def ofBijective (f : Hom A B) (hf : Function.Bijective f) : Equiv A B :=
  ⟨_root_.Equiv.ofBijective f hf, f.map_bckSub⟩

/-- Underlying function of `CommBCKAlgebra.Equiv.ofBijective`. -/
theorem ofBijective_def (f : Hom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

/-- Evaluation of `CommBCKAlgebra.Equiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : Hom A B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

end
end Equiv

/-! ### Subalgebras -/

/-- A bundled commutative BCK-subalgebra of `A`: a subset containing `bckZero` and closed under
`bckSub`. -/
structure Subalgebra (A : Type*) [CommBCKAlgebra A] where
  /-- Underlying carrier subset of `A`. -/
  carrier : Set A
  /-- Closure under `bckZero`. -/
  bckZero_mem' : bckZero ∈ carrier
  /-- Closure under `bckSub`. -/
  bckSub_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → bckSub x y ∈ carrier

namespace Subalgebra
section
variable {A : Type*} [CommBCKAlgebra A]

/-- `SetLike` instance for `CommBCKAlgebra.Subalgebra A`. -/
instance instSetLike : SetLike (Subalgebra A) A :=
  ⟨Subalgebra.carrier, fun S₁ S₂ h ↦ by cases S₁; cases S₂; congr⟩

/-- Inclusion partial order on `CommBCKAlgebra.Subalgebra A`. -/
instance instPartialOrder : PartialOrder (Subalgebra A) :=
  PartialOrder.ofSetLike (Subalgebra A)

/-- Extensionality for `CommBCKAlgebra.Subalgebra A`. -/
@[ext] theorem ext {S₁ S₂ : Subalgebra A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- `bckZero` belongs to every subalgebra `S`. -/
@[simp] theorem bckZero_mem (S : Subalgebra A) : bckZero ∈ S := S.bckZero_mem'

/-- Subalgebras are closed under `bckSub`. -/
theorem bckSub_mem (S : Subalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : bckSub x y ∈ S :=
  S.bckSub_mem' hx hy

/-- Subalgebras are closed under `bckInf`. -/
theorem bckInf_mem (S : Subalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : bckInf x y ∈ S :=
  S.bckSub_mem hy (S.bckSub_mem hy hx)

/-- Subalgebras are closed under `bckIterSub`. -/
theorem bckIterSub_mem (S : Subalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) (n : ℕ) :
    bckIterSub x y n ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => exact S.bckSub_mem ih hy

/-- Subalgebras are closed under `bckFoldSub` along lists of elements in `S`. -/
theorem bckFoldSub_mem (S : Subalgebra A) {x : A} (hx : x ∈ S) {l : List A}
    (hl : ∀ y ∈ l, y ∈ S) : bckFoldSub x l ∈ S := by
  induction l generalizing x with
  | nil => exact hx
  | cons y l ih =>
    exact ih (S.bckSub_mem hx (hl y List.mem_cons_self))
      fun z hz ↦ hl z (List.mem_cons_of_mem y hz)

/-- Induced `CommBCKAlgebra` instance on the subtype of a `Subalgebra A`. -/
instance instCommBCKAlgebra (S : Subalgebra A) : CommBCKAlgebra S where
  bckSub x y := ⟨bckSub x.1 y.1, S.bckSub_mem x.2 y.2⟩
  bckZero := ⟨bckZero, S.bckZero_mem⟩
  bck_comm_right x y z := Subtype.ext (bck_comm_right x.1 y.1 z.1)
  bck_comm_left x y := Subtype.ext (bck_comm_left x.1 y.1)
  bck_self x := Subtype.ext (bck_self x.1)
  bck_zero_right x := Subtype.ext (bck_zero_right x.1)

/-- Coercion of `bckZero` from a subalgebra `S` to `A`. -/
@[simp, norm_cast] theorem coe_bckZero (S : Subalgebra A) : ((bckZero : S) : A) = bckZero := rfl

/-- Coercion of `bckSub` from a subalgebra `S` to `A`. -/
@[simp, norm_cast, grind =] theorem coe_bckSub (S : Subalgebra A) (x y : S) :
    ((bckSub x y : S) : A) = bckSub (x : A) (y : A) := rfl

/-- Coercion of `bckInf` from a subalgebra `S` to `A`. -/
@[simp, norm_cast, grind =] theorem coe_bckInf (S : Subalgebra A) (x y : S) :
    ((bckInf x y : S) : A) = bckInf (x : A) (y : A) := rfl

/-- Order comparison in a subalgebra `S` agrees with `bckLe` in `A`. -/
@[simp, grind =] theorem bckLe_iff {S : Subalgebra A} {x y : S} :
    bckLe x y ↔ bckLe (x : A) (y : A) := by
  simp only [CommBCKAlgebra.bckLe_iff, Subtype.ext_iff, coe_bckSub, coe_bckZero]

/-- Coercion of `bckIterSub` from a subalgebra `S` to `A`. -/
@[simp, norm_cast, grind =] theorem coe_bckIterSub (S : Subalgebra A) (x y : S) (n : ℕ) :
    ((bckIterSub x y n : S) : A) = bckIterSub (x : A) (y : A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bckIterSub_succ, coe_bckSub, ih, bckIterSub_succ]

/-- Coercion of `bckFoldSub` from a subalgebra `S` to `A`. -/
@[simp, norm_cast, grind =] theorem coe_bckFoldSub (S : Subalgebra A) (x : S) (l : List S) :
    ((bckFoldSub x l : S) : A) = bckFoldSub (x : A) (l.map Subtype.val) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [bckFoldSub_cons, List.map_cons, bckFoldSub_cons, ih, coe_bckSub]

/-- Canonical subtype inclusion `S → A` as a bundled `CommBCKAlgebra.Hom`. -/
@[expose] def subtypeHom (S : Subalgebra A) : Hom S A := ⟨Subtype.val, fun _ _ ↦ rfl⟩

/-- Underlying function of `S.subtypeHom`. -/
theorem subtypeHom_def (S : Subalgebra A) : ⇑S.subtypeHom = Subtype.val := rfl

/-- Evaluation of `S.subtypeHom` returns the coerced element. -/
@[simp, grind =] theorem subtypeHom_apply (S : Subalgebra A) (x : S) : S.subtypeHom x = (x : A) :=
  rfl

/-- The canonical inclusion homomorphism `S.subtypeHom` is injective. -/
theorem subtypeHom_injective (S : Subalgebra A) : Function.Injective S.subtypeHom :=
  Subtype.val_injective

end
end Subalgebra

end CommBCKAlgebra

/-! ### Indexed Pointwise Products -/

namespace Pi
section
variable {ι : Type*} {A : ι → Type*} [∀ i : ι, CommBCKAlgebra (A i)]

/-- Pointwise `CommBCKAlgebra` structure on the dependent product `∀ i, A i`. -/
instance instCommBCKAlgebra : CommBCKAlgebra (∀ i : ι, A i) where
  bckSub f g i := CommBCKAlgebra.bckSub (f i) (g i)
  bckZero _ := CommBCKAlgebra.bckZero
  bck_comm_right f g h := funext fun i ↦ CommBCKAlgebra.bck_comm_right (f i) (g i) (h i)
  bck_comm_left f g := funext fun i ↦ CommBCKAlgebra.bck_comm_left (f i) (g i)
  bck_self f := funext fun i ↦ CommBCKAlgebra.bck_self (f i)
  bck_zero_right f := funext fun i ↦ CommBCKAlgebra.bck_zero_right (f i)

/-- Coordinate evaluation of `bckZero` in a pointwise product. -/
@[simp] theorem bckZero_apply (i : ι) :
    (CommBCKAlgebra.bckZero : ∀ j : ι, A j) i = CommBCKAlgebra.bckZero := rfl

/-- Coordinate evaluation of `bckSub` in a pointwise product. -/
@[simp, grind =] theorem bckSub_apply (f g : ∀ j : ι, A j) (i : ι) :
    CommBCKAlgebra.bckSub f g i = CommBCKAlgebra.bckSub (f i) (g i) := rfl

/-- Coordinate evaluation of `bckInf` in a pointwise product. -/
@[simp, grind =] theorem bckInf_apply (f g : ∀ j : ι, A j) (i : ι) :
    CommBCKAlgebra.bckInf f g i = CommBCKAlgebra.bckInf (f i) (g i) := rfl

/-- Pointwise characterization of `bckLe` on `∀ i, A i`. -/
@[grind =] theorem bckLe_iff {f g : ∀ i : ι, A i} :
    CommBCKAlgebra.bckLe f g ↔ ∀ i : ι, CommBCKAlgebra.bckLe (f i) (g i) := by
  simp only [CommBCKAlgebra.bckLe_iff, funext_iff, bckSub_apply, bckZero_apply]

/-- Coordinate evaluation of `bckIterSub` in a pointwise product. -/
@[simp, grind =] theorem bckIterSub_apply (f g : ∀ j : ι, A j) (n : ℕ) (i : ι) :
    CommBCKAlgebra.bckIterSub f g n i = CommBCKAlgebra.bckIterSub (f i) (g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CommBCKAlgebra.bckIterSub_succ, bckSub_apply, ih, CommBCKAlgebra.bckIterSub_succ]

/-- Coordinate evaluation of `bckFoldSub` in a pointwise product. -/
@[simp, grind =] theorem bckFoldSub_apply (f : ∀ j : ι, A j) (l : List (∀ j : ι, A j)) (i : ι) :
    CommBCKAlgebra.bckFoldSub f l i =
      CommBCKAlgebra.bckFoldSub (f i) (l.map fun g ↦ g i) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    rw [CommBCKAlgebra.bckFoldSub_cons, List.map_cons, CommBCKAlgebra.bckFoldSub_cons, ih,
      bckSub_apply]

end
end Pi

/-! ### Positive Cones and Canonical Instances -/

namespace AddSubmonoid
namespace nonneg

section LatticeGroup
variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

private lemma posPart_sub_posPart_of_nonneg (a b : G) {c : G} (hc : 0 ≤ c) :
    ((a - b)⁺ - c)⁺ = (a - b - c)⁺ := by
  calc
    ((a - b)⁺ - c)⁺ = (((a - b) ⊔ 0) - c) ⊔ 0 := rfl
    _ = ((a - b - c) ⊔ (0 - c)) ⊔ 0 := by rw [sup_sub]
    _ = (a - b - c) ⊔ ((-c) ⊔ 0) := by rw [zero_sub, sup_assoc]
    _ = (a - b - c) ⊔ 0 := by rw [sup_of_le_right (neg_nonpos.mpr hc)]
    _ = (a - b - c)⁺ := rfl

private lemma sub_posPart_sub (a b : G) : a - (a - b)⁺ = a ⊓ b := by
  calc
    a - (a - b)⁺ = a - ((a - b) ⊔ 0) := rfl
    _ = (a - (a - b)) ⊓ (a - 0) := sub_sup _ _ _
    _ = b ⊓ a := by rw [sub_sub_cancel, sub_zero]
    _ = a ⊓ b := inf_comm b a

/-- Canonical `CommBCKAlgebra` structure on the positive cone `AddSubmonoid.nonneg G` of a
lattice-ordered abelian group `G`, with `bckSub x y = (x - y)⁺` and `bckZero = 0`. -/
instance instCommBCKAlgebra : CommBCKAlgebra (_root_.AddSubmonoid.nonneg G) where
  bckSub x y := ⟨(x.1 - y.1)⁺, posPart_nonneg _⟩
  bckZero := 0
  bck_comm_right x y z := Subtype.ext <| by
    dsimp only
    rw [posPart_sub_posPart_of_nonneg x.1 y.1 z.2,
      posPart_sub_posPart_of_nonneg x.1 z.1 y.2, sub_right_comm]
  bck_comm_left x y := Subtype.ext <| by
    dsimp only
    rw [sub_posPart_sub, sub_posPart_sub, posPart_eq_self.mpr (le_inf x.2 y.2),
      posPart_eq_self.mpr (le_inf y.2 x.2), inf_comm]
  bck_self x := Subtype.ext <| by simp [sub_self]
  bck_zero_right x := Subtype.ext <| by
    dsimp only
    rw [_root_.AddSubmonoid.coe_zero, sub_zero, posPart_eq_self.mpr x.2]

/-- `bckZero` on `AddSubmonoid.nonneg G` coincides with `0`. -/
@[simp] theorem bckZero_eq : (CommBCKAlgebra.bckZero : _root_.AddSubmonoid.nonneg G) = 0 := rfl

/-- `bckSub x y` on `AddSubmonoid.nonneg G` evaluates to `⟨(x.1 - y.1)⁺, _⟩`. -/
@[simp, grind =] theorem bckSub_eq (x y : _root_.AddSubmonoid.nonneg G) :
    CommBCKAlgebra.bckSub x y = ⟨(x.1 - y.1)⁺, posPart_nonneg _⟩ := rfl

/-- Underlying group element of `bckSub x y` on `AddSubmonoid.nonneg G`. -/
theorem coe_bckSub (x y : _root_.AddSubmonoid.nonneg G) :
    (CommBCKAlgebra.bckSub x y).1 = (x.1 - y.1)⁺ := rfl

/-- `bckLe` on `AddSubmonoid.nonneg G` coincides with the subtype partial order `≤`. -/
@[simp, grind =] theorem bckLe_iff {x y : _root_.AddSubmonoid.nonneg G} :
    CommBCKAlgebra.bckLe x y ↔ x ≤ y := by
  rw [CommBCKAlgebra.bckLe_iff, bckZero_eq, Subtype.ext_iff, _root_.AddSubmonoid.coe_zero,
    coe_bckSub, posPart_def, sup_eq_right, sub_nonpos, Subtype.coe_le_coe]

/-- `bckInf x y` on `AddSubmonoid.nonneg G` equals `⟨x.1 ⊓ y.1, le_inf x.2 y.2⟩`. -/
@[simp, grind =] theorem bckInf_eq (x y : _root_.AddSubmonoid.nonneg G) :
    CommBCKAlgebra.bckInf x y = ⟨x.1 ⊓ y.1, le_inf x.2 y.2⟩ := by
  apply Subtype.ext
  rw [CommBCKAlgebra.bckInf_def, coe_bckSub, coe_bckSub, sub_posPart_sub,
    posPart_eq_self.mpr (le_inf y.2 x.2), inf_comm]

/-- Underlying group element of `bckInf x y` on `AddSubmonoid.nonneg G`. -/
theorem coe_bckInf (x y : _root_.AddSubmonoid.nonneg G) :
    (CommBCKAlgebra.bckInf x y).1 = x.1 ⊓ y.1 := by simp

/-- Underlying group element of `bckIterSub x y n` on `AddSubmonoid.nonneg G`. -/
theorem coe_bckIterSub (x y : _root_.AddSubmonoid.nonneg G) (n : ℕ) :
    (CommBCKAlgebra.bckIterSub x y n).1 = (x.1 - n • y.1)⁺ := by
  induction n with
  | zero => simp [posPart_eq_self.mpr x.2]
  | succ n ih =>
    rw [CommBCKAlgebra.bckIterSub_succ, coe_bckSub, ih,
      posPart_sub_posPart_of_nonneg x.1 (n • y.1) y.2, sub_sub, ← succ_nsmul]

/-- Characterization of iterated subtraction reaching zero in `AddSubmonoid.nonneg G`. -/
theorem bckIterSub_eq_bckZero_iff (x y : _root_.AddSubmonoid.nonneg G) (n : ℕ) :
    CommBCKAlgebra.bckIterSub x y n = CommBCKAlgebra.bckZero ↔ x.1 ≤ n • y.1 := by
  rw [bckZero_eq, Subtype.ext_iff, _root_.AddSubmonoid.coe_zero, coe_bckIterSub, posPart_def,
    sup_eq_right, sub_nonpos]

end LatticeGroup

section LinearGroup
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- The positive cone of a totally ordered abelian group is a cBCK-chain. -/
instance instIsChainCommBCKAlgebra : CommBCKAlgebra.IsChain (_root_.AddSubmonoid.nonneg G) where
  le_total x y := by rw [bckLe_iff, bckLe_iff]; exact le_total x y

end LinearGroup

end nonneg
end AddSubmonoid

namespace NNReal

open scoped _root_.NNReal

/-- Canonical `CommBCKAlgebra` structure on the nonnegative reals `ℝ≥0` with truncated
subtraction `bckSub x y := x - y` and `bckZero := 0`. -/
instance instCommBCKAlgebra : CommBCKAlgebra ℝ≥0 where
  bckSub x y := x - y
  bckZero := 0
  bck_comm_right _ _ _ := tsub_right_comm
  bck_comm_left x y := by rw [tsub_tsub_eq_min, tsub_tsub_eq_min, min_comm]
  bck_self _ := tsub_self _
  bck_zero_right _ := tsub_zero _

/-- `bckZero` on `ℝ≥0` equals `0`. -/
@[simp, grind =] theorem bckZero_eq : (CommBCKAlgebra.bckZero : ℝ≥0) = 0 := rfl

/-- `bckSub x y` on `ℝ≥0` equals truncated subtraction `x - y`. -/
@[simp, grind =] theorem bckSub_eq (x y : ℝ≥0) : CommBCKAlgebra.bckSub x y = x - y := rfl

/-- `bckLe` on `ℝ≥0` coincides with the standard order `≤`. -/
@[simp, grind =] theorem bckLe_iff {x y : ℝ≥0} : CommBCKAlgebra.bckLe x y ↔ x ≤ y :=
  tsub_eq_zero_iff_le

/-- `bckInf x y` on `ℝ≥0` equals `x ⊓ y`. -/
@[simp, grind =] theorem bckInf_eq (x y : ℝ≥0) : CommBCKAlgebra.bckInf x y = x ⊓ y := by
  rw [CommBCKAlgebra.bckInf_def, bckSub_eq, bckSub_eq, tsub_tsub_eq_min, min_comm]

/-- Iterated subtraction `bckIterSub x y n` on `ℝ≥0` equals `x - n • y`. -/
theorem bckIterSub_eq (x y : ℝ≥0) (n : ℕ) : CommBCKAlgebra.bckIterSub x y n = x - n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [CommBCKAlgebra.bckIterSub_succ, bckSub_eq, ih, tsub_tsub, ← succ_nsmul]

/-- Characterization of iterated subtraction reaching zero in `ℝ≥0`. -/
theorem bckIterSub_eq_zero_iff (x y : ℝ≥0) (n : ℕ) :
    CommBCKAlgebra.bckIterSub x y n = CommBCKAlgebra.bckZero ↔ x ≤ n • y := by
  rw [bckIterSub_eq, bckZero_eq, tsub_eq_zero_iff_le]

/-- The nonnegative reals `ℝ≥0` form a cBCK-chain. -/
instance instIsChainCommBCKAlgebra : CommBCKAlgebra.IsChain ℝ≥0 where
  le_total x y := by rw [bckLe_iff, bckLe_iff]; exact le_total x y

end NNReal

namespace BooleanAlgebra

/-- Canonical `CommBCKAlgebra` structure on any `BooleanAlgebra A` via relative complementation
`bckSub x y := x \ y` and `bckZero := ⊥`. Exposed as an `@[instance_reducible] def` (not a global
instance) to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toCommBCKAlgebra (A : Type u) [_root_.BooleanAlgebra A] : CommBCKAlgebra A where
  bckSub x y := x \ y
  bckZero := ⊥
  bck_comm_right x y z := by rw [sdiff_sdiff_left, sup_comm, ← sdiff_sdiff_left]
  bck_comm_left x y := by rw [sdiff_sdiff_right_self, sdiff_sdiff_right_self, inf_comm]
  bck_self _ := sdiff_self
  bck_zero_right _ := sdiff_bot

section
variable {A : Type u} [_root_.BooleanAlgebra A]

/-- On `BooleanAlgebra.toCommBCKAlgebra A`, `bckZero` equals `⊥`. -/
theorem toCommBCKAlgebra_bckZero : @CommBCKAlgebra.bckZero A (toCommBCKAlgebra A) = ⊥ := rfl

/-- On `BooleanAlgebra.toCommBCKAlgebra A`, `bckSub x y` equals `x \ y`. -/
theorem toCommBCKAlgebra_bckSub (x y : A) :
    @CommBCKAlgebra.bckSub A (toCommBCKAlgebra A) x y = x \ y := rfl

/-- On `BooleanAlgebra.toCommBCKAlgebra A`, `bckLe x y` coincides with `x ≤ y`. -/
theorem toCommBCKAlgebra_bckLe_iff (x y : A) :
    @CommBCKAlgebra.bckLe A (toCommBCKAlgebra A) x y ↔ x ≤ y := sdiff_eq_bot_iff

/-- On `BooleanAlgebra.toCommBCKAlgebra A`, `bckInf x y` equals `x ⊓ y`. -/
theorem toCommBCKAlgebra_bckInf_eq (x y : A) :
    @CommBCKAlgebra.bckInf A (toCommBCKAlgebra A) x y = x ⊓ y := by
  change y \ (y \ x) = x ⊓ y
  rw [sdiff_sdiff_right_self, inf_comm]

end
end BooleanAlgebra

/-! ### Nontrivial Positive and Negative Chain Witnesses -/

namespace CommBCKAlgebra

/-- Positive witness: `NNReal` is a nontrivial commutative BCK-chain. -/
theorem exists_nontrivial_isChain :
    ∃ (A : Type) (_ : CommBCKAlgebra A), Nontrivial A ∧ IsChain A :=
  ⟨_root_.NNReal, NNReal.instCommBCKAlgebra, inferInstance, NNReal.instIsChainCommBCKAlgebra⟩

/-- Negative witness: `Bool × Bool` with `BooleanAlgebra.toCommBCKAlgebra` is not a cBCK-chain. -/
theorem not_isChain_bool_prod :
    ¬ @IsChain (Bool × Bool) (BooleanAlgebra.toCommBCKAlgebra (Bool × Bool)) := by
  let _ : CommBCKAlgebra (Bool × Bool) := BooleanAlgebra.toCommBCKAlgebra (Bool × Bool)
  intro h
  rcases h.le_total (true, false) (false, true) with h1 | h2
  · rw [BooleanAlgebra.toCommBCKAlgebra_bckLe_iff] at h1
    exact absurd h1 (by decide)
  · rw [BooleanAlgebra.toCommBCKAlgebra_bckLe_iff] at h2
    exact absurd h2 (by decide)

/-- Existence of a nontrivial commutative BCK-algebra that is not a cBCK-chain, witnessed by
`Bool × Bool`. -/
theorem exists_nontrivial_not_isChain :
    ∃ (A : Type) (_ : CommBCKAlgebra A), Nontrivial A ∧ ¬ IsChain A :=
  ⟨Bool × Bool, BooleanAlgebra.toCommBCKAlgebra (Bool × Bool), inferInstance,
    not_isChain_bool_prod⟩

end CommBCKAlgebra

end PaperLib
