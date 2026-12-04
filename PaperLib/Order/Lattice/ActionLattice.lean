module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Order.CompleteLattice.Defs

import Mathlib.Order.GaloisConnection.Basic

/-!
# Action Lattices, Complete Action Lattices, and $*$-Continuity

This module develops the algebraic and order-theoretic foundations of action lattices
$\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, /, {^*}, \bot \rangle$, extending residuated
lattices with a least element $\bot$ and a Kleene star operation $x^*$:

1. **Action lattices and equational characterization (`ActionLatticeOps`, `ActionLattice`)**:
   - Typeclasses `ActionLatticeOps` and `ActionLattice` with canonical reduction
     `ActionLattice.instResiduatedLattice`, characteristic predicate
     `ActionLattice.IsActionLattice`, full Kleene-star and bottom calculus (`le_kstar`,
     `kstar_mono`, `one_sup_mul_kstar_eq`, `one_sup_kstar_mul_eq`, `kstar_mul_le_kstar`,
     `kstar_one`, `kstar_bot`, `kstar_kstar`, `kstar_mul_kstar`, `pow_le_kstar`,
     `kstar_le_of_mul_le_left`, `kstar_le_of_mul_le_right`), and Pratt's equational
     characterization (`ActionLattice.ofEquational`,
     `ActionLattice.isActionLattice_iff_equational`).
2. **$*$-continuity and Galois-connection construction (`StarContinuousActionLattice`)**:
   - The $*$-continuity predicate `ActionLattice.IsStarContinuous` asserting
     $a^* = \bigvee \{a^n \mid n \in \mathbb{N}\}$, `StarContinuousActionLattice`, and the
     Galois-connection constructor `ActionLattice.ofStarContinuous`.
3. **Complete action lattices and Pratt's normality theorem (`CompleteActionLattice`)**:
   - `CompleteActionLattice` extending `CompleteLattice` and `ActionLattice`, Pratt's normality
     theorem (`CompleteActionLattice.kstar_eq_iSup`, `CompleteActionLattice.isStarContinuous`,
     `CompleteActionLattice.instStarContinuousActionLattice`), and infinitary star-multiplication
     distributivity (`CompleteActionLattice.kstar_mul_eq_iSup`,
     `CompleteActionLattice.mul_kstar_eq_iSup`).
4. **Concrete models, products, Kleene-algebra bridge, and separating witnesses**:
   - Complete action lattice structure on `ResiduatedLattice.PowerMonoid M` for any monoid `M`
     (including the nontrivial, non-commutative, non-integral, non-cancellative $*$-continuous
     action lattice `ResiduatedLattice.PowerMonoid (Function.End ℤ)`), binary and indexed product
     instances (`Prod.instActionLattice`, `Prod.instStarContinuousActionLattice`,
     `Pi.instActionLattice`, `Pi.instStarContinuousActionLattice`), bidirectional bridge with
     Mathlib's `KleeneAlgebra` (`ActionLattice.AsKleeneAlgebra`,
     `ActionLattice.AsKleeneAlgebra.instKleeneAlgebra`, `ActionLattice.ofKleeneAlgebra`), and
     separating witnesses (`ActionLattice.exists_isStarContinuous`,
     `ActionLattice.exists_not_isStarContinuous`).

## Main declarations

- `Order.ActionLatticeOps`, `Order.ActionLattice`, `Order.ActionLattice.instResiduatedLattice`,
  `Order.ActionLattice.IsActionLattice`: action lattice signature, axioms, and residuated lattice
  reduct.
- `Order.ActionLattice.le_kstar`, `Order.ActionLattice.kstar_mono`,
  `Order.ActionLattice.one_sup_mul_kstar_le`, `Order.ActionLattice.one_sup_mul_kstar_eq`,
  `Order.ActionLattice.kstar_mul_le_kstar`, `Order.ActionLattice.one_sup_kstar_mul_eq`,
  `Order.ActionLattice.kstar_one`, `Order.ActionLattice.kstar_bot`,
  `Order.ActionLattice.kstar_kstar`, `Order.ActionLattice.kstar_mul_kstar`,
  `Order.ActionLattice.pow_le_kstar`, `Order.ActionLattice.kstar_le_of_mul_le_left`,
  `Order.ActionLattice.kstar_le_of_mul_le_right`, `Order.ActionLattice.ofEquational`,
  `Order.ActionLattice.isActionLattice_iff_equational`: Kleene star calculus and Pratt's equational
  characterization.
- `Order.ActionLattice.IsStarContinuous`, `Order.ActionLattice.isStarContinuous_iff`,
  `Order.ActionLattice.isStarContinuous_iff_forall_pow_le`, `Order.StarContinuousActionLattice`,
  `Order.ActionLattice.ofStarContinuous`: $*$-continuous action lattices and Galois-connection
  constructor.
- `Order.CompleteActionLattice`, `Order.CompleteActionLattice.kstar_eq_iSup`,
  `Order.CompleteActionLattice.isStarContinuous`,
  `Order.CompleteActionLattice.instStarContinuousActionLattice`,
  `Order.CompleteActionLattice.kstar_mul_eq_iSup`, `Order.CompleteActionLattice.mul_kstar_eq_iSup`:
  complete action lattices and Pratt's normality theorem.
- `ResiduatedLattice.PowerMonoid.instCompleteLattice`,
  `ResiduatedLattice.PowerMonoid.instCompleteActionLattice`,
  `ResiduatedLattice.PowerMonoid.mem_kstar_iff`, `Prod.instActionLattice`,
  `Prod.instStarContinuousActionLattice`, `Pi.instActionLattice`,
  `Pi.instStarContinuousActionLattice`, `Order.ActionLattice.AsKleeneAlgebra`,
  `Order.ActionLattice.AsKleeneAlgebra.instKleeneAlgebra`, `Order.ActionLattice.ofKleeneAlgebra`,
  `Order.ActionLattice.exists_isStarContinuous`,
  `Order.ActionLattice.exists_not_isStarContinuous`: power-monoid, product, Kleene-algebra, and
  separating models.
-/

@[expose] public section

namespace Order

section ActionLatticeDefs

/-- Primitive operations of an action lattice
$\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, /, {^*}, \bot \rangle$, extending a residuated
lattice signature and bounded-below order with a unary Kleene star operation
$\mathrm{kstar}\;x = x^*$. -/
@[ext]
class ActionLatticeOps (A : Type*) extends ResiduatedLatticeOps A, OrderBot A where
  /-- Kleene star operation $x^*$ in an action lattice. -/
  kstar : A → A

export ActionLatticeOps (kstar)

/-- An action lattice is an algebra
$\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, /, {^*}, \bot \rangle$ such that
$\langle A; \sqcap, \sqcup, \cdot, 1, \backslash, / \rangle$ is a residuated lattice, $\bot$ is the
least element, and the Kleene star $x^*$ satisfies $1 \le x^*$, $x \cdot x^* \le x^*$,
$x \cdot y \le y \implies x^* \cdot y \le y$, and $y \cdot x \le y \implies y \cdot x^* \le y$. -/
@[ext]
class ActionLattice (A : Type*) extends ActionLatticeOps A where
  /-- Right residuation law: $x \cdot y \le z \iff x \le z / y$. -/
  mul_le_iff_le_rdiv : ∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y
  /-- Left residuation law: $x \cdot y \le z \iff y \le x \backslash z$. -/
  mul_le_iff_le_ldiv : ∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z
  /-- Unit bound for Kleene star: $1 \le x^*$. -/
  one_le_kstar : ∀ x : A, 1 ≤ kstar x
  /-- Left unfolding bound for Kleene star: $x \cdot x^* \le x^*$. -/
  mul_kstar_le_kstar : ∀ x : A, x * kstar x ≤ kstar x
  /-- Left induction rule for Kleene star: $x \cdot y \le y \implies x^* \cdot y \le y$. -/
  kstar_mul_le : ∀ x y : A, x * y ≤ y → kstar x * y ≤ y
  /-- Right induction rule for Kleene star: $y \cdot x \le y \implies y \cdot x^* \le y$. -/
  mul_kstar_le : ∀ x y : A, y * x ≤ y → y * kstar x ≤ y

attribute [simp] ActionLattice.one_le_kstar

namespace ActionLattice

/-- Every `ActionLattice` canonically restricts to a `ResiduatedLattice`. -/
@[instance_reducible]
instance instResiduatedLattice {A : Type*} [ActionLattice A] : ResiduatedLattice A where
  __ := ‹ActionLattice A›

/-- Characteristic predicate for an action lattice on an `ActionLatticeOps` signature. -/
def IsActionLattice (A : Type*) [ActionLatticeOps A] : Prop :=
  (∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y) ∧
    (∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z) ∧
    (∀ x : A, 1 ≤ kstar x) ∧
    (∀ x : A, x * kstar x ≤ kstar x) ∧
    (∀ x y : A, x * y ≤ y → kstar x * y ≤ y) ∧
    (∀ x y : A, y * x ≤ y → y * kstar x ≤ y)

/-- Definitional unfolding of `ActionLattice.IsActionLattice`. -/
@[simp, grind =]
lemma isActionLattice_iff {A : Type*} [ActionLatticeOps A] :
    IsActionLattice A ↔
      (∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y) ∧
        (∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z) ∧
        (∀ x : A, 1 ≤ kstar x) ∧
        (∀ x : A, x * kstar x ≤ kstar x) ∧
        (∀ x y : A, x * y ≤ y → kstar x * y ≤ y) ∧
        (∀ x y : A, y * x ≤ y → y * kstar x ≤ y) :=
  Iff.rfl

/-- Every `ActionLattice` satisfies `ActionLattice.IsActionLattice`. -/
lemma isActionLattice (A : Type*) [ActionLattice A] : IsActionLattice A :=
  ⟨mul_le_iff_le_rdiv, mul_le_iff_le_ldiv, one_le_kstar, mul_kstar_le_kstar,
    kstar_mul_le, mul_kstar_le⟩

/-- Package an `ActionLatticeOps` algebra satisfying `ActionLattice.IsActionLattice` into an
`ActionLattice` instance. -/
@[instance_reducible]
def ofIsActionLattice {A : Type*} [ActionLatticeOps A] (h : IsActionLattice A) :
    ActionLattice A where
  mul_le_iff_le_rdiv := h.1
  mul_le_iff_le_ldiv := h.2.1
  one_le_kstar := h.2.2.1
  mul_kstar_le_kstar := h.2.2.2.1
  kstar_mul_le := h.2.2.2.2.1
  mul_kstar_le := h.2.2.2.2.2

end ActionLattice

end ActionLatticeDefs

section ActionLatticeCalculus

namespace ActionLattice

variable {A : Type*} [ActionLattice A]

/-- Bottom is a left absorbing element for multiplication: $\bot \cdot x = \bot$. -/
@[simp, grind =]
theorem bot_mul (x : A) : ⊥ * x = ⊥ :=
  le_antisymm (ResiduatedLattice.mul_le_iff_le_rdiv ⊥ x ⊥ |>.mpr bot_le) bot_le

/-- Bottom is a right absorbing element for multiplication: $x \cdot \bot = \bot$. -/
@[simp, grind =]
theorem mul_bot (x : A) : x * ⊥ = ⊥ :=
  le_antisymm (ResiduatedLattice.mul_le_iff_le_ldiv x ⊥ ⊥ |>.mpr bot_le) bot_le

/-- Every element is bounded above by its Kleene star: $x \le x^*$. -/
@[simp]
theorem le_kstar (x : A) : x ≤ kstar x :=
  calc
    x = x * 1 := (mul_one x).symm
    _ ≤ x * kstar x := ResiduatedLattice.mul_le_mul_left (one_le_kstar x) x
    _ ≤ kstar x := mul_kstar_le_kstar x

/-- Kleene star is multiplicatively idempotent: $x^* \cdot x^* = x^*$. -/
@[simp, grind =]
theorem kstar_mul_kstar (x : A) : kstar x * kstar x = kstar x :=
  le_antisymm
    (kstar_mul_le x (kstar x) (mul_kstar_le_kstar x))
    (calc
      kstar x = 1 * kstar x := (one_mul (kstar x)).symm
      _ ≤ kstar x * kstar x := ResiduatedLattice.mul_le_mul_right (one_le_kstar x) (kstar x))

/-- Right unfolding bound for Kleene star: $x^* \cdot x \le x^*$. -/
theorem kstar_mul_le_kstar (x : A) : kstar x * x ≤ kstar x :=
  le_trans
    (ResiduatedLattice.mul_le_mul_left (le_kstar x) (kstar x))
    (kstar_mul_kstar x).le

/-- Kleene star is monotone: $x \le y \implies x^* \le y^*$. -/
@[gcongr, mono]
theorem kstar_mono : Monotone (kstar : A → A) := by
  intro x y hxy
  have hyx : kstar y * x ≤ kstar y :=
    le_trans (ResiduatedLattice.mul_le_mul_left hxy (kstar y)) (kstar_mul_le_kstar y)
  calc
    kstar x = 1 * kstar x := (one_mul (kstar x)).symm
    _ ≤ kstar y * kstar x := ResiduatedLattice.mul_le_mul_right (one_le_kstar y) (kstar x)
    _ ≤ kstar y := mul_kstar_le x (kstar y) hyx

/-- Combined left unfolding inequality: $1 \sqcup x \cdot x^* \le x^*$. -/
theorem one_sup_mul_kstar_le (x : A) : 1 ⊔ x * kstar x ≤ kstar x :=
  sup_le (one_le_kstar x) (mul_kstar_le_kstar x)

/-- Left unfolding equation: $1 \sqcup x \cdot x^* = x^*$. -/
@[simp, grind =]
theorem one_sup_mul_kstar_eq (x : A) : 1 ⊔ x * kstar x = kstar x := by
  refine le_antisymm (one_sup_mul_kstar_le x) ?_
  let u : A := 1 ⊔ x * kstar x
  have h1u : (1 : A) ≤ u := le_sup_left
  have hxu : x * u ≤ u := by
    rw [ResiduatedLattice.mul_sup, mul_one]
    refine sup_le ?_ ?_
    · exact le_trans (by simpa using ResiduatedLattice.mul_le_mul_left (one_le_kstar x) x)
        le_sup_right
    · exact le_trans (ResiduatedLattice.mul_le_mul_left (mul_kstar_le_kstar x) x) le_sup_right
  calc
    kstar x = kstar x * 1 := (mul_one (kstar x)).symm
    _ ≤ kstar x * u := ResiduatedLattice.mul_le_mul_left h1u (kstar x)
    _ ≤ u := kstar_mul_le x u hxu

/-- Combined right unfolding inequality: $1 \sqcup x^* \cdot x \le x^*$. -/
theorem one_sup_kstar_mul_le (x : A) : 1 ⊔ kstar x * x ≤ kstar x :=
  sup_le (one_le_kstar x) (kstar_mul_le_kstar x)

/-- Right unfolding equation: $1 \sqcup x^* \cdot x = x^*$. -/
@[simp, grind =]
theorem one_sup_kstar_mul_eq (x : A) : 1 ⊔ kstar x * x = kstar x := by
  refine le_antisymm (one_sup_kstar_mul_le x) ?_
  let u : A := 1 ⊔ kstar x * x
  have h1u : (1 : A) ≤ u := le_sup_left
  have hux : u * x ≤ u := by
    rw [ResiduatedLattice.sup_mul, one_mul]
    refine sup_le ?_ ?_
    · exact le_trans (by simpa using ResiduatedLattice.mul_le_mul_right (one_le_kstar x) x)
        le_sup_right
    · exact le_trans (ResiduatedLattice.mul_le_mul_right (kstar_mul_le_kstar x) x) le_sup_right
  calc
    kstar x = 1 * kstar x := (one_mul (kstar x)).symm
    _ ≤ u * kstar x := ResiduatedLattice.mul_le_mul_right h1u (kstar x)
    _ ≤ u := mul_kstar_le x u hux

/-- Left-invariant bound for Kleene star: $1 \le y \implies y \cdot x \le y \implies x^* \le y$. -/
theorem kstar_le_of_mul_le_left {x y : A} (h1 : 1 ≤ y) (hm : y * x ≤ y) : kstar x ≤ y :=
  calc
    kstar x = 1 * kstar x := (one_mul (kstar x)).symm
    _ ≤ y * kstar x := ResiduatedLattice.mul_le_mul_right h1 (kstar x)
    _ ≤ y := mul_kstar_le x y hm

/-- Right-invariant bound for Kleene star: $1 \le y \implies x \cdot y \le y \implies x^* \le y$. -/
theorem kstar_le_of_mul_le_right {x y : A} (h1 : 1 ≤ y) (hm : x * y ≤ y) : kstar x ≤ y :=
  calc
    kstar x = kstar x * 1 := (mul_one (kstar x)).symm
    _ ≤ kstar x * y := ResiduatedLattice.mul_le_mul_left h1 (kstar x)
    _ ≤ y := kstar_mul_le x y hm

/-- Generalized left induction: $y \le z \implies x \cdot z \le z \implies x^* \cdot y \le z$. -/
theorem kstar_mul_le_of_le {x y z : A} (hy : y ≤ z) (hx : x * z ≤ z) : kstar x * y ≤ z :=
  le_trans (ResiduatedLattice.mul_le_mul_left hy (kstar x)) (kstar_mul_le x z hx)

/-- Generalized right induction: $y \le z \implies z \cdot x \le z \implies y \cdot x^* \le z$. -/
theorem mul_kstar_le_of_le {x y z : A} (hy : y ≤ z) (hx : z * x ≤ z) : y * kstar x ≤ z :=
  le_trans (ResiduatedLattice.mul_le_mul_right hy (kstar x)) (mul_kstar_le x z hx)

/-- Characterization of $x^* \le 1$: $x^* \le 1 \iff x \le 1$. -/
@[simp, grind =]
theorem kstar_le_one_iff {x : A} : kstar x ≤ 1 ↔ x ≤ 1 :=
  ⟨fun h ↦ le_trans (le_kstar x) h,
   fun h ↦ kstar_le_of_mul_le_left le_rfl (by simpa only [one_mul] using h)⟩

/-- Characterization of $x^* = 1$: $x^* = 1 \iff x \le 1$. -/
@[simp, grind =]
theorem kstar_eq_one_iff {x : A} : kstar x = 1 ↔ x ≤ 1 :=
  ⟨fun h ↦ kstar_le_one_iff.mp h.le,
   fun h ↦ le_antisymm (kstar_le_one_iff.mpr h) (one_le_kstar x)⟩

/-- Kleene star of the monoidal unit is the monoidal unit: $1^* = 1$. -/
@[simp, grind =]
theorem kstar_one : kstar (1 : A) = 1 :=
  kstar_eq_one_iff.mpr le_rfl

/-- Kleene star of the bottom element is the monoidal unit: $\bot^* = 1$. -/
@[simp, grind =]
theorem kstar_bot : kstar (⊥ : A) = 1 :=
  kstar_eq_one_iff.mpr bot_le

/-- Fixed-point characterization of Kleene star: $x^* = x \iff x \cdot x = x \wedge 1 \le x$. -/
theorem kstar_eq_self_iff {x : A} : kstar x = x ↔ x * x = x ∧ 1 ≤ x :=
  ⟨fun h ↦ ⟨by rw [← h, kstar_mul_kstar], h ▸ one_le_kstar x⟩,
   fun ⟨hmm, h1⟩ ↦ le_antisymm (kstar_le_of_mul_le_left h1 hmm.le) (le_kstar x)⟩

/-- Idempotence of Kleene star: $(x^*)^* = x^*$. -/
@[simp, grind =]
theorem kstar_kstar (x : A) : kstar (kstar x) = kstar x :=
  kstar_eq_self_iff.mpr ⟨kstar_mul_kstar x, one_le_kstar x⟩

/-- Every finite power $x^n$ is bounded above by $x^*$: $x^n \le x^*$. -/
@[simp]
theorem pow_le_kstar (x : A) : ∀ n : ℕ, x ^ n ≤ kstar x
  | 0 => by rw [pow_zero]; exact one_le_kstar x
  | n + 1 => by
    rw [pow_succ]
    exact le_trans (ResiduatedLattice.mul_le_mul_right (pow_le_kstar x n) x)
      (kstar_mul_le_kstar x)

/-- Endomorphism left-residual identity: $(x \backslash x)^* = x \backslash x$. -/
@[simp, grind =]
theorem kstar_ldiv_self (x : A) : kstar (ldiv x x) = ldiv x x := by
  refine le_antisymm ?_ (le_kstar (ldiv x x))
  rw [← ResiduatedLattice.mul_le_iff_le_ldiv]
  exact mul_kstar_le (ldiv x x) x (ResiduatedLattice.mul_ldiv_le x x)

/-- Endomorphism right-residual identity: $(x / x)^* = x / x$. -/
@[simp, grind =]
theorem kstar_rdiv_self (x : A) : kstar (rdiv x x) = rdiv x x := by
  refine le_antisymm ?_ (le_kstar (rdiv x x))
  rw [← ResiduatedLattice.mul_le_iff_le_rdiv]
  exact kstar_mul_le (rdiv x x) x (ResiduatedLattice.rdiv_mul_le x x)

/-- Construct an `ActionLattice A` from a `ResiduatedLattice A` with `OrderBot A` and a unary
operation `kstar : A → A` satisfying Pratt's three equational axioms:
$1 \sqcup x \cdot x^* = x^*$, $x^* \sqcup (x \sqcup y)^* = (x \sqcup y)^*$, and
$(x \backslash x)^* = x \backslash x$. -/
@[instance_reducible]
def ofEquational {A : Type*} [ResiduatedLattice A] [OrderBot A] (kstar : A → A)
    (h_unfold : ∀ x : A, 1 ⊔ x * kstar x = kstar x)
    (h_mono : ∀ x y : A, kstar x ⊔ kstar (x ⊔ y) = kstar (x ⊔ y))
    (h_ind : ∀ x : A, kstar (ldiv x x) = ldiv x x) : ActionLattice A where
  __ := ‹ResiduatedLattice A›
  __ := ‹OrderBot A›
  kstar := kstar
  one_le_kstar x := le_sup_left.trans_eq (h_unfold x)
  mul_kstar_le_kstar x := le_sup_right.trans_eq (h_unfold x)
  mul_kstar_le x y hyx := by
    have hx : x ≤ ldiv y y := (ResiduatedLattice.mul_le_iff_le_ldiv y x y).mp hyx
    have hm : kstar x ≤ kstar (ldiv y y) := by
      have hsup := h_mono x (ldiv y y)
      rw [sup_eq_right.mpr hx] at hsup
      exact le_sup_left.trans_eq hsup
    rw [h_ind y] at hm
    exact (ResiduatedLattice.mul_le_iff_le_ldiv y (kstar x) y).mpr hm
  kstar_mul_le x y hxy := by
    have hxw : x ≤ rdiv y y := (ResiduatedLattice.mul_le_iff_le_rdiv x y y).mp hxy
    have h1w : (1 : A) ≤ rdiv y y := by
      rw [← ResiduatedLattice.mul_le_iff_le_rdiv, one_mul]
    have hww : rdiv y y * rdiv y y ≤ rdiv y y := by
      refine (ResiduatedLattice.mul_le_iff_le_rdiv (rdiv y y * rdiv y y) y y).mp ?_
      rw [mul_assoc]
      exact le_trans (ResiduatedLattice.mul_le_mul_left (ResiduatedLattice.rdiv_mul_le y y) _)
        (ResiduatedLattice.rdiv_mul_le y y)
    have hw_eq : ldiv (rdiv y y) (rdiv y y) = rdiv y y := by
      refine le_antisymm ?_ ((ResiduatedLattice.mul_le_iff_le_ldiv _ _ _).mp hww)
      calc
        ldiv (rdiv y y) (rdiv y y) = 1 * ldiv (rdiv y y) (rdiv y y) := (one_mul _).symm
        _ ≤ rdiv y y * ldiv (rdiv y y) (rdiv y y) :=
          ResiduatedLattice.mul_le_mul_right h1w _
        _ ≤ rdiv y y := ResiduatedLattice.mul_ldiv_le _ _
    have hm : kstar x ≤ kstar (rdiv y y) := by
      have hsup := h_mono x (rdiv y y)
      rw [sup_eq_right.mpr hxw] at hsup
      exact le_sup_left.trans_eq hsup
    have hkw : kstar x ≤ rdiv y y := by
      calc
        kstar x ≤ kstar (rdiv y y) := hm
        _ = kstar (ldiv (rdiv y y) (rdiv y y)) := by rw [hw_eq]
        _ = ldiv (rdiv y y) (rdiv y y) := h_ind (rdiv y y)
        _ = rdiv y y := hw_eq
    exact (ResiduatedLattice.mul_le_iff_le_rdiv (kstar x) y y).mpr hkw

/-- Evaluation of `kstar` on `ActionLattice.ofEquational`. -/
lemma kstar_ofEquational {A : Type*} [ResiduatedLattice A] [OrderBot A] (kstar : A → A)
    (h_unfold : ∀ x : A, 1 ⊔ x * kstar x = kstar x)
    (h_mono : ∀ x y : A, kstar x ⊔ kstar (x ⊔ y) = kstar (x ⊔ y))
    (h_ind : ∀ x : A, kstar (ldiv x x) = ldiv x x) (x : A) :
    @ActionLatticeOps.kstar A (@ActionLattice.toActionLatticeOps A
      (ofEquational kstar h_unfold h_mono h_ind)) x = kstar x :=
  rfl

/-- Pratt's equational characterization of action lattices: an `ActionLatticeOps` algebra is an
action lattice if and only if it satisfies the four lattice-residuation identities together with
Pratt's three Kleene star identities $1 \sqcup x \cdot x^* = x^*$,
$x^* \sqcup (x \sqcup y)^* = (x \sqcup y)^*$, and $(x \backslash x)^* = x \backslash x$. -/
theorem isActionLattice_iff_equational (A : Type*) [ActionLatticeOps A] :
    IsActionLattice A ↔
      (∀ x y z : A, x * (ldiv x z ⊓ y) ⊔ z = z) ∧
      (∀ x y z : A, y ⊔ ldiv x (x * y ⊔ z) = ldiv x (x * y ⊔ z)) ∧
      (∀ x y z : A, (rdiv z y ⊓ x) * y ⊔ z = z) ∧
      (∀ x y z : A, x ⊔ rdiv (x * y ⊔ z) y = rdiv (x * y ⊔ z) y) ∧
      (∀ x : A, 1 ⊔ x * kstar x = kstar x) ∧
      (∀ x y : A, kstar x ⊔ kstar (x ⊔ y) = kstar (x ⊔ y)) ∧
      (∀ x : A, kstar (ldiv x x) = ldiv x x) := by
  constructor
  · intro h
    let instAL : ActionLattice A := ofIsActionLattice h
    refine ⟨?_, ?_, ?_, ?_, one_sup_mul_kstar_eq, ?_, kstar_ldiv_self⟩
    · intro x y z
      exact sup_eq_right.mpr
        (le_trans (ResiduatedLattice.mul_le_mul_left inf_le_left x)
          (ResiduatedLattice.mul_ldiv_le x z))
    · intro x y z
      exact sup_eq_right.mpr
        ((ResiduatedLattice.mul_le_iff_le_ldiv x y (x * y ⊔ z)).mp le_sup_left)
    · intro x y z
      exact sup_eq_right.mpr
        (le_trans (ResiduatedLattice.mul_le_mul_right inf_le_left y)
          (ResiduatedLattice.rdiv_mul_le y z))
    · intro x y z
      exact sup_eq_right.mpr
        ((ResiduatedLattice.mul_le_iff_le_rdiv x y (x * y ⊔ z)).mp le_sup_left)
    · intro x y
      exact sup_eq_right.mpr (kstar_mono le_sup_left)
  · rintro ⟨h1, h2, h3, h4, h_unfold, h_mono, h_ind⟩
    have hrdiv : ∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y := fun x y z ↦
      ⟨fun hxy ↦ by
        have hz := h4 x y z
        rw [sup_eq_right.mpr hxy] at hz
        exact le_sup_left.trans_eq hz,
       fun hxr ↦ by
        have hz := h3 x y z
        rw [inf_eq_right.mpr hxr] at hz
        exact le_sup_left.trans_eq hz⟩
    have hldiv : ∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z := fun x y z ↦
      ⟨fun hxy ↦ by
        have hz := h2 x y z
        rw [sup_eq_right.mpr hxy] at hz
        exact le_sup_left.trans_eq hz,
       fun hyl ↦ by
        have hz := h1 x y z
        rw [inf_eq_right.mpr hyl] at hz
        exact le_sup_left.trans_eq hz⟩
    let instRL : ResiduatedLattice A :=
      { ‹ActionLatticeOps A›.toResiduatedLatticeOps with
        mul_le_iff_le_rdiv := hrdiv
        mul_le_iff_le_ldiv := hldiv }
    let instAL : ActionLattice A :=
      ofEquational (A := A) kstar h_unfold h_mono h_ind
    exact isActionLattice A

end ActionLattice

end ActionLatticeCalculus

section StarContinuousSection

namespace ActionLattice

/-- An algebra with `ActionLatticeOps` is $*$-continuous if for every element $a$, its Kleene
star $a^*$ is the least upper bound of the set of finite powers $\{a^n \mid n \in \mathbb{N}\}$. -/
def IsStarContinuous (A : Type*) [ActionLatticeOps A] : Prop :=
  ∀ a : A, IsLUB (Set.range (fun n : ℕ ↦ a ^ n)) (kstar a)

/-- Definitional unfolding of `ActionLattice.IsStarContinuous`. -/
@[simp, grind =]
lemma isStarContinuous_iff {A : Type*} [ActionLatticeOps A] :
    IsStarContinuous A ↔ ∀ a : A, IsLUB (Set.range (fun n : ℕ ↦ a ^ n)) (kstar a) :=
  Iff.rfl

/-- In any `ActionLattice`, $*$-continuity holds if and only if $a^*$ is the least upper bound of
$\{a^n \mid n \in \mathbb{N}\}$ with respect to arbitrary upper bounds $b$. -/
theorem isStarContinuous_iff_forall_pow_le {A : Type*} [ActionLattice A] :
    IsStarContinuous A ↔ ∀ a b : A, (∀ n : ℕ, a ^ n ≤ b) → kstar a ≤ b := by
  refine ⟨fun h a b hb ↦ (h a).2 ?_, fun h a ↦ ⟨?_, fun b hb ↦ h a b fun n ↦ hb ⟨n, rfl⟩⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact hb n
  · rintro _ ⟨n, rfl⟩
    exact pow_le_kstar a n

end ActionLattice

/-- A $*$-continuous action lattice is an action lattice in which every Kleene star $a^*$ is the
least upper bound of $\{a^n \mid n \in \mathbb{N}\}$. -/
@[ext]
class StarContinuousActionLattice (A : Type*) extends ActionLattice A where
  /-- Every Kleene star $a^*$ is the supremum of $\{a^n \mid n \in \mathbb{N}\}$. -/
  kstar_isLUB : ∀ a : A, IsLUB (Set.range (fun n : ℕ ↦ a ^ n)) (kstar a)

namespace StarContinuousActionLattice

/-- Every `StarContinuousActionLattice` satisfies `ActionLattice.IsStarContinuous`. -/
theorem isStarContinuous (A : Type*) [StarContinuousActionLattice A] :
    ActionLattice.IsStarContinuous A :=
  kstar_isLUB

variable {A : Type*} [StarContinuousActionLattice A]

/-- Induction principle for $*$-continuous action lattices:
if $a^n \le b$ for all $n \in \mathbb{N}$, then $a^* \le b$. -/
theorem kstar_le_of_forall_pow_le {a b : A} (h : ∀ n : ℕ, a ^ n ≤ b) : kstar a ≤ b :=
  (ActionLattice.isStarContinuous_iff_forall_pow_le.mp (isStarContinuous A)) a b h

/-- Right multiplication preserves the Kleene-star supremum:
$a^* \cdot b = \bigvee \{a^n \cdot b \mid n \in \mathbb{N}\}$. -/
theorem kstar_mul_isLUB (a b : A) :
    IsLUB (Set.range (fun n : ℕ ↦ a ^ n * b)) (kstar a * b) := by
  have h := (ResiduatedLattice.galoisConnection_mul_right b).isLUB_l_image (kstar_isLUB a)
  rwa [← Set.range_comp] at h

/-- Left multiplication preserves the Kleene-star supremum:
$a \cdot b^* = \bigvee \{a \cdot b^n \mid n \in \mathbb{N}\}$. -/
theorem mul_kstar_isLUB (a b : A) :
    IsLUB (Set.range (fun n : ℕ ↦ a * b ^ n)) (a * kstar b) := by
  have h := (ResiduatedLattice.galoisConnection_mul_left a).isLUB_l_image (kstar_isLUB b)
  rwa [← Set.range_comp] at h

end StarContinuousActionLattice

namespace ActionLattice

/-- Construct a `StarContinuousActionLattice A` (and hence an `ActionLattice A`) from a
`ResiduatedLattice A` with `OrderBot A` and a map `kstar : A → A` such that `kstar a` is the least
upper bound of $\{a^n \mid n \in \mathbb{N}\}$ for every $a \in A$, using the left and right
multiplication Galois connections. -/
@[instance_reducible]
def ofStarContinuous {A : Type*} [ResiduatedLattice A] [OrderBot A] (kstar : A → A)
    (hkstar : ∀ a : A, IsLUB (Set.range (fun n : ℕ ↦ a ^ n)) (kstar a)) :
    StarContinuousActionLattice A where
  __ := ‹ResiduatedLattice A›
  __ := ‹OrderBot A›
  kstar := kstar
  one_le_kstar x := (hkstar x).1 ⟨0, pow_zero x⟩
  mul_kstar_le_kstar x := by
    have hmul := (ResiduatedLattice.galoisConnection_mul_left x).isLUB_l_image (hkstar x)
    refine hmul.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (hkstar x).1 ⟨n + 1, pow_succ' x n⟩
  kstar_mul_le x y hxy := by
    have hpow : ∀ n : ℕ, x ^ n * y ≤ y := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_mul]
      | succ n ih =>
        rw [pow_succ, mul_assoc]
        exact le_trans (ResiduatedLattice.mul_le_mul_left hxy (x ^ n)) ih
    have hmul := (ResiduatedLattice.galoisConnection_mul_right y).isLUB_l_image (hkstar x)
    refine hmul.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hpow n
  mul_kstar_le x y hyx := by
    have hpow : ∀ n : ℕ, y * x ^ n ≤ y := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih =>
        rw [pow_succ', ← mul_assoc]
        exact le_trans (ResiduatedLattice.mul_le_mul_right hyx (x ^ n)) ih
    have hmul := (ResiduatedLattice.galoisConnection_mul_left y).isLUB_l_image (hkstar x)
    refine hmul.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hpow n
  kstar_isLUB := hkstar

/-- Evaluation of `kstar` on `ActionLattice.ofStarContinuous`. -/
lemma kstar_ofStarContinuous {A : Type*} [ResiduatedLattice A] [OrderBot A] (kstar : A → A)
    (hkstar : ∀ a : A, IsLUB (Set.range (fun n : ℕ ↦ a ^ n)) (kstar a)) (x : A) :
    @ActionLatticeOps.kstar A (@ActionLattice.toActionLatticeOps A
      (@StarContinuousActionLattice.toActionLattice A
        (ofStarContinuous kstar hkstar))) x = kstar x :=
  rfl

end ActionLattice

end StarContinuousSection

section CompleteActionLatticeSection

/-- A complete action lattice is an action lattice whose underlying lattice is complete. -/
@[ext]
class CompleteActionLattice (A : Type*) extends CompleteLattice A, ActionLattice A

namespace CompleteActionLattice

/-- **Pratt's Normality Theorem** (supremum identity): in any complete action lattice, the Kleene
star $a^*$ coincides with the countable join $\bigvee_{n \in \mathbb{N}} a^n$. -/
theorem kstar_eq_iSup {A : Type*} [CompleteActionLattice A] (a : A) :
    kstar a = ⨆ n : ℕ, a ^ n := by
  refine le_antisymm ?_ (iSup_le (ActionLattice.pow_le_kstar a))
  have h1 : (1 : A) ≤ ⨆ n : ℕ, a ^ n := by
    simpa only [pow_zero] using le_iSup (fun n : ℕ ↦ a ^ n) 0
  have has : a * (⨆ n : ℕ, a ^ n) ≤ ⨆ n : ℕ, a ^ n := by
    rw [(ResiduatedLattice.galoisConnection_mul_left a).l_iSup]
    refine iSup_le fun n ↦ ?_
    rw [← pow_succ']
    exact le_iSup (fun m : ℕ ↦ a ^ m) (n + 1)
  exact ActionLattice.kstar_le_of_mul_le_right h1 has

/-- **Pratt's Normality Theorem**: every complete action lattice is $*$-continuous. -/
theorem isStarContinuous (A : Type*) [CompleteActionLattice A] :
    ActionLattice.IsStarContinuous A := by
  intro a
  have hk : kstar a = ⨆ n : ℕ, a ^ n := kstar_eq_iSup a
  change IsLUB (Set.range fun n : ℕ ↦ a ^ n) (kstar a)
  rw [hk, ← sSup_range]
  exact isLUB_sSup _

/-- Every `CompleteActionLattice` is canonically a `StarContinuousActionLattice` by Pratt's
normality theorem. -/
@[instance_reducible]
instance instStarContinuousActionLattice (A : Type*) [CompleteActionLattice A] :
    StarContinuousActionLattice A where
  __ := ‹CompleteActionLattice A›
  kstar_isLUB := isStarContinuous A

variable {A : Type*} [CompleteActionLattice A]

/-- Left-multiplied Kleene star as a countable supremum:
$a^* \cdot b = \bigvee_{n \in \mathbb{N}} a^n \cdot b$. -/
theorem kstar_mul_eq_iSup (a b : A) : kstar a * b = ⨆ n : ℕ, a ^ n * b := by
  rw [kstar_eq_iSup a, (ResiduatedLattice.galoisConnection_mul_right b).l_iSup]

/-- Right-multiplied Kleene star as a countable supremum:
$a \cdot b^* = \bigvee_{n \in \mathbb{N}} a \cdot b^n$. -/
theorem mul_kstar_eq_iSup (a b : A) : a * kstar b = ⨆ n : ℕ, a * b ^ n := by
  rw [kstar_eq_iSup b, (ResiduatedLattice.galoisConnection_mul_left a).l_iSup]

/-- Left multiplication distributes over arbitrary suprema in a complete action lattice. -/
theorem mul_iSup {ι : Sort*} (a : A) (f : ι → A) : a * (⨆ i, f i) = ⨆ i, a * f i :=
  (ResiduatedLattice.galoisConnection_mul_left a).l_iSup

/-- Right multiplication distributes over arbitrary suprema in a complete action lattice. -/
theorem iSup_mul {ι : Sort*} (f : ι → A) (b : A) : (⨆ i, f i) * b = ⨆ i, f i * b :=
  (ResiduatedLattice.galoisConnection_mul_right b).l_iSup

end CompleteActionLattice

end CompleteActionLatticeSection

end Order

section ConcreteAndProductActionLattices

namespace ResiduatedLattice.PowerMonoid

open Order

/-- Complete lattice structure on `ResiduatedLattice.PowerMonoid M` ordered by subset inclusion,
extending the lattice reduct of `ResiduatedLattice.PowerMonoid.instResiduatedLattice`
definitionally. -/
@[instance_reducible]
instance instCompleteLattice {M : Type*} : CompleteLattice (PowerMonoid M) where
  le S T := S.carrier ⊆ T.carrier
  lt S T := S.carrier ⊆ T.carrier ∧ ¬ T.carrier ⊆ S.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup S T := ⟨S.carrier ∪ T.carrier⟩
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h₁ h₂ _ h := h.elim (h₁ ·) (h₂ ·)
  inf S T := ⟨S.carrier ∩ T.carrier⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sSup S := ⟨{z : M | ∃ T ∈ S, z ∈ T.carrier}⟩
  isLUB_sSup _ := ⟨fun _ hT _ hz ↦ ⟨_, hT, hz⟩, fun _ hU _ ⟨_, hT, hz⟩ ↦ hU hT hz⟩
  sInf S := ⟨{z : M | ∀ T ∈ S, z ∈ T.carrier}⟩
  isGLB_sInf _ := ⟨fun _ hT _ hz ↦ hz _ hT, fun _ hL _ hz _ hT ↦ hL hT hz⟩
  top := ⟨Set.univ⟩
  le_top _ _ _ := trivial
  bot := ⟨∅⟩
  bot_le _ _ hz := False.elim hz

/-- Membership criterion for arbitrary suprema in `ResiduatedLattice.PowerMonoid M`. -/
@[simp, grind =]
lemma mem_sSup_iff {M : Type*} {S : Set (PowerMonoid M)} {z : M} :
    z ∈ sSup S ↔ ∃ T ∈ S, z ∈ T :=
  Iff.rfl

/-- Membership criterion for arbitrary infima in `ResiduatedLattice.PowerMonoid M`. -/
@[simp, grind =]
lemma mem_sInf_iff {M : Type*} {S : Set (PowerMonoid M)} {z : M} :
    z ∈ sInf S ↔ ∀ T ∈ S, z ∈ T :=
  Iff.rfl

/-- Membership criterion for the top element in `ResiduatedLattice.PowerMonoid M`. -/
@[simp, grind =]
lemma mem_top_iff {M : Type*} {z : M} : z ∈ (⊤ : PowerMonoid M) ↔ True :=
  Iff.rfl

/-- Membership criterion for the bottom element in `ResiduatedLattice.PowerMonoid M`. -/
@[simp, grind =]
lemma mem_bot_iff {M : Type*} {z : M} : z ∈ (⊥ : PowerMonoid M) ↔ False :=
  Iff.rfl

/-- Complete action lattice structure on `ResiduatedLattice.PowerMonoid M` for any monoid `M`,
with Kleene star $X^* = \bigcup_{n \in \mathbb{N}} X^n$. -/
@[instance_reducible]
instance instCompleteActionLattice {M : Type*} [Monoid M] :
    CompleteActionLattice (PowerMonoid M) where
  toCompleteLattice := instCompleteLattice
  mul S T := ⟨{z : M | ∃ x ∈ S.carrier, ∃ y ∈ T.carrier, x * y = z}⟩
  one := ⟨{1}⟩
  mul_assoc S T U := ext <| Set.ext fun _ ↦
    ⟨by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
        exact ⟨x, hx, y * z, ⟨y, hy, z, hz, rfl⟩, (mul_assoc x y z).symm⟩,
     by rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
        exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, mul_assoc x y z⟩⟩
  one_mul S := ext <| Set.ext fun z ↦
    ⟨by rintro ⟨x, rfl : x = 1, y, hy, rfl⟩; simpa using hy,
     fun hz ↦ ⟨1, rfl, z, hz, one_mul z⟩⟩
  mul_one S := ext <| Set.ext fun z ↦
    ⟨by rintro ⟨x, hx, y, rfl : y = 1, rfl⟩; simpa using hx,
     fun hz ↦ ⟨z, hz, 1, rfl, mul_one z⟩⟩
  ldiv S U := ⟨{y : M | ∀ x ∈ S.carrier, x * y ∈ U.carrier}⟩
  rdiv U T := ⟨{x : M | ∀ y ∈ T.carrier, x * y ∈ U.carrier}⟩
  mul_le_iff_le_rdiv S T U :=
    ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
     by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hx y hy⟩
  mul_le_iff_le_ldiv S T U :=
    ⟨fun h y hy x hx ↦ h ⟨x, hx, y, hy, rfl⟩,
     by rintro h _ ⟨x, hx, y, hy, rfl⟩; exact h hy x hx⟩
  kstar X := ⟨{z : M | ∃ n : ℕ, z ∈ X ^ n}⟩
  one_le_kstar X z hz := ⟨0, (pow_zero X).symm ▸ hz⟩
  mul_kstar_le_kstar X z := by
    rintro ⟨x, hx, y, ⟨n, hy⟩, rfl⟩
    exact ⟨n + 1, by rw [pow_succ']; exact ⟨x, hx, y, hy, rfl⟩⟩
  kstar_mul_le X Y hXY z := by
    have hpow : ∀ n : ℕ, X ^ n * Y ≤ Y := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_mul]
      | succ n ih =>
        rw [pow_succ, mul_assoc]
        exact le_trans (ResiduatedLattice.mul_le_mul_left hXY (X ^ n)) ih
    rintro ⟨u, ⟨n, hu⟩, y, hy, rfl⟩
    exact hpow n ⟨u, hu, y, hy, rfl⟩
  mul_kstar_le X Y hYX z := by
    have hpow : ∀ n : ℕ, Y * X ^ n ≤ Y := by
      intro n
      induction n with
      | zero => rw [pow_zero, mul_one]
      | succ n ih =>
        rw [pow_succ', ← mul_assoc]
        exact le_trans (ResiduatedLattice.mul_le_mul_right hYX (X ^ n)) ih
    rintro ⟨y, hy, u, ⟨n, hu⟩, rfl⟩
    exact hpow n ⟨y, hy, u, hu, rfl⟩

/-- Membership criterion for Kleene star in `ResiduatedLattice.PowerMonoid M`. -/
@[simp, grind =]
lemma mem_kstar_iff {M : Type*} [Monoid M] {X : PowerMonoid M} {z : M} :
    z ∈ kstar X ↔ ∃ n : ℕ, z ∈ X ^ n :=
  Iff.rfl

/-- Non-integrality witness: `ResiduatedLattice.PowerMonoid (Function.End ℤ)` is not integral. -/
lemma not_isIntegral_end_int :
    ¬ ResiduatedLattice.IsIntegral (PowerMonoid (Function.End ℤ)) := by
  rw [ResiduatedLattice.isIntegral_iff]
  intro h
  have hle : (⊤ : PowerMonoid (Function.End ℤ)) ≤ 1 := h ⊤
  have hmem : (fun n : ℤ ↦ n + 1) ∈ (1 : PowerMonoid (Function.End ℤ)) := hle trivial
  have h0 : (1 : ℤ) = 0 := congrFun hmem 0
  exact absurd h0 (by decide)

end ResiduatedLattice.PowerMonoid

namespace Prod

open Order

/-- Binary product of two action lattices $A$ and $B$ with coordinatewise operations. -/
@[instance_reducible]
instance instActionLattice {A B : Type*} [ActionLattice A] [ActionLattice B] :
    ActionLattice (A × B) where
  __ := Prod.instResiduatedLattice
  bot := (⊥, ⊥)
  bot_le _ := ⟨bot_le, bot_le⟩
  kstar x := (kstar x.1, kstar x.2)
  one_le_kstar x := ⟨ActionLattice.one_le_kstar x.1, ActionLattice.one_le_kstar x.2⟩
  mul_kstar_le_kstar x :=
    ⟨ActionLattice.mul_kstar_le_kstar x.1, ActionLattice.mul_kstar_le_kstar x.2⟩
  kstar_mul_le x y h :=
    ⟨ActionLattice.kstar_mul_le x.1 y.1 h.1, ActionLattice.kstar_mul_le x.2 y.2 h.2⟩
  mul_kstar_le x y h :=
    ⟨ActionLattice.mul_kstar_le x.1 y.1 h.1, ActionLattice.mul_kstar_le x.2 y.2 h.2⟩

/-- Binary product of two $*$-continuous action lattices $A$ and $B$. -/
@[instance_reducible]
instance instStarContinuousActionLattice {A B : Type*}
    [StarContinuousActionLattice A] [StarContinuousActionLattice B] :
    StarContinuousActionLattice (A × B) where
  kstar_isLUB x := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [Prod.le_def]
      exact ⟨(StarContinuousActionLattice.kstar_isLUB x.1).1 ⟨n, rfl⟩,
        (StarContinuousActionLattice.kstar_isLUB x.2).1 ⟨n, rfl⟩⟩
    · rw [Prod.le_def]
      refine ⟨(StarContinuousActionLattice.kstar_isLUB x.1).2 ?_,
        (StarContinuousActionLattice.kstar_isLUB x.2).2 ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (hb ⟨n, rfl⟩).1
      · rintro _ ⟨n, rfl⟩
        exact (hb ⟨n, rfl⟩).2

end Prod

namespace Order.ActionLattice

/-- First projection of Kleene star in a binary product of action lattices. -/
@[simp, grind =]
lemma prod_fst_kstar {A B : Type*} [ActionLattice A] [ActionLattice B] (x : A × B) :
    (kstar x).1 = kstar x.1 :=
  rfl

/-- Second projection of Kleene star in a binary product of action lattices. -/
@[simp, grind =]
lemma prod_snd_kstar {A B : Type*} [ActionLattice A] [ActionLattice B] (x : A × B) :
    (kstar x).2 = kstar x.2 :=
  rfl

end Order.ActionLattice

namespace Pi

open Order

/-- Indexed direct product $\prod_{i : \iota} A_i$ of action lattices with coordinatewise
operations. -/
@[instance_reducible]
instance instActionLattice {ι : Type*} {A : ι → Type*} [∀ i, ActionLattice (A i)] :
    ActionLattice (∀ i, A i) where
  __ := Pi.instResiduatedLattice
  bot _ := ⊥
  bot_le x i := bot_le (a := x i)
  kstar x i := kstar (x i)
  one_le_kstar x i := ActionLattice.one_le_kstar (x i)
  mul_kstar_le_kstar x i := ActionLattice.mul_kstar_le_kstar (x i)
  kstar_mul_le x y h i := ActionLattice.kstar_mul_le (x i) (y i) (h i)
  mul_kstar_le x y h i := ActionLattice.mul_kstar_le (x i) (y i) (h i)

/-- Indexed direct product $\prod_{i : \iota} A_i$ of $*$-continuous action lattices. -/
@[instance_reducible]
instance instStarContinuousActionLattice {ι : Type*} {A : ι → Type*}
    [∀ i, StarContinuousActionLattice (A i)] :
    StarContinuousActionLattice (∀ i, A i) where
  kstar_isLUB x := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      rw [Pi.le_def]
      intro i
      exact (StarContinuousActionLattice.kstar_isLUB (x i)).1 ⟨n, rfl⟩
    · rw [Pi.le_def]
      intro i
      refine (StarContinuousActionLattice.kstar_isLUB (x i)).2 ?_
      rintro _ ⟨n, rfl⟩
      exact hb ⟨n, rfl⟩ i

end Pi

namespace Order.ActionLattice

/-- Coordinate evaluation of Kleene star in an indexed product of action lattices. -/
@[simp, grind =]
lemma pi_kstar_apply {ι : Type*} {A : ι → Type*} [∀ i, ActionLattice (A i)]
    (x : ∀ i, A i) (i : ι) : kstar x i = kstar (x i) :=
  rfl

end Order.ActionLattice

end ConcreteAndProductActionLattices

namespace Order

section ActionLatticeWitnesses

private inductive CounterStarAL : Type
  | bot : CounterStarAL
  | nat : ℕ → CounterStarAL
  | int : ℤ → CounterStarAL
  | top : CounterStarAL
  deriving DecidableEq

private def counterLE : CounterStarAL → CounterStarAL → Prop
  | .bot, _ => True
  | .nat m, .nat n => m ≤ n
  | .nat _, .int _ => True
  | .nat _, .top => True
  | .int j, .int k => j ≤ k
  | .int _, .top => True
  | .top, .top => True
  | _, _ => False

private instance instDecidableRelCounterLE : DecidableRel counterLE
  | .bot, _ => isTrue trivial
  | .nat _, .bot => isFalse id
  | .nat m, .nat n => inferInstanceAs (Decidable (m ≤ n))
  | .nat _, .int _ => isTrue trivial
  | .nat _, .top => isTrue trivial
  | .int _, .bot => isFalse id
  | .int _, .nat _ => isFalse id
  | .int j, .int k => inferInstanceAs (Decidable (j ≤ k))
  | .int _, .top => isTrue trivial
  | .top, .bot => isFalse id
  | .top, .nat _ => isFalse id
  | .top, .int _ => isFalse id
  | .top, .top => isTrue trivial

private instance instLinearOrderCounterStarAL : LinearOrder CounterStarAL where
  le := counterLE
  lt x y := counterLE x y ∧ ¬ counterLE y x
  le_refl x := by cases x <;> dsimp only [counterLE] <;> simp
  le_trans x y z := by
    intro hxy hyz
    rcases x with _ | m | j | _ <;> rcases y with _ | p | l | _ <;>
      rcases z with _ | n | k | _ <;> dsimp only [counterLE] at hxy hyz ⊢ <;> omega
  le_antisymm x y := by
    intro hxy hyx
    rcases x with _ | m | j | _ <;> rcases y with _ | n | k | _ <;>
      dsimp only [counterLE] at hxy hyx <;> congr 1 <;> omega
  le_total x y := by
    rcases x with _ | m | j | _ <;> rcases y with _ | n | k | _ <;>
      dsimp only [counterLE] <;>
      first | exact Or.inl trivial | exact Or.inr trivial | omega
  lt_iff_le_not_ge _ _ := Iff.rfl
  toDecidableLE := instDecidableRelCounterLE

private def counterMul : CounterStarAL → CounterStarAL → CounterStarAL
  | .bot, _ => .bot
  | _, .bot => .bot
  | .nat m, .nat n => .nat (m + n)
  | .nat m, .int k => .int (k + m)
  | .int k, .nat m => .int (k + m)
  | _, _ => .top

private def counterLdiv : CounterStarAL → CounterStarAL → CounterStarAL
  | .bot, _ => .top
  | _, .top => .top
  | .top, _ => .bot
  | .nat _, .bot => .bot
  | .nat m, .nat n => if m ≤ n then .nat (n - m) else .bot
  | .nat m, .int k => .int (k - m)
  | .int _, .bot => .bot
  | .int _, .nat _ => .bot
  | .int j, .int k => if j ≤ k then .nat (k - j).toNat else .bot

private def counterKstar : CounterStarAL → CounterStarAL
  | .bot => .nat 0
  | .nat 0 => .nat 0
  | .nat (_ + 1) => .top
  | .int _ => .top
  | .top => .top

private lemma counterMul_comm (x y : CounterStarAL) : counterMul x y = counterMul y x := by
  cases x <;> cases y <;> dsimp only [counterMul]; congr 1; omega

private lemma counterMul_one (x : CounterStarAL) : counterMul x (.nat 0) = x := by
  cases x
  · rfl
  · exact congrArg CounterStarAL.nat (Nat.add_zero _)
  · exact congrArg CounterStarAL.int (Int.add_zero _)
  · rfl

private lemma counterMul_le_iff (x y z : CounterStarAL) :
    counterLE (counterMul x y) z ↔ counterLE y (counterLdiv x z) := by
  rcases x with _ | m | j | _ <;> rcases y with _ | p | l | _ <;>
    rcases z with _ | n | k | _ <;>
    dsimp only [counterMul, counterLdiv, counterLE] <;>
    first
    | exact Iff.rfl
    | omega
    | (split_ifs with h <;> dsimp only [counterLE] <;>
       first
       | exact Iff.rfl
       | exact (Nat.le_sub_iff_add_le' h).symm
       | (rw [Int.le_toNat (Int.sub_nonneg_of_le h)]; omega)
       | exact ⟨fun h1 ↦ by omega, False.elim⟩)

private lemma counterMul_kstar_right_le (x y : CounterStarAL)
    (hyx : counterLE (counterMul y x) y) :
    counterLE (counterMul y (counterKstar x)) y := by
  rcases x with _ | ⟨_ | m⟩ | k | _
  · dsimp only [counterKstar]
    rw [counterMul_one]
    exact le_refl y
  · dsimp only [counterKstar]
    rw [counterMul_one]
    exact le_refl y
  · rcases y with _ | n | j | _
    · trivial
    · dsimp only [counterMul, counterLE] at hyx
      omega
    · dsimp only [counterMul, counterLE] at hyx
      omega
    · trivial
  · rcases y with _ | n | j | _
    · trivial
    · exact hyx
    · exact hyx
    · trivial
  · rcases y with _ | n | j | _
    · trivial
    · exact hyx
    · exact hyx
    · trivial

private instance instActionLatticeCounterStarAL : ActionLattice CounterStarAL where
  mul := counterMul
  one := .nat 0
  mul_assoc x y z := by
    change counterMul (counterMul x y) z = counterMul x (counterMul y z)
    rcases x with _ | m | j | _ <;> rcases y with _ | p | l | _ <;>
      rcases z with _ | n | k | _ <;>
      dsimp only [counterMul] <;> (congr 1; omega)
  one_mul x := by
    change counterMul (.nat 0) x = x
    rw [counterMul_comm]
    exact counterMul_one x
  mul_one x := counterMul_one x
  bot := .bot
  bot_le x := by cases x <;> trivial
  ldiv := counterLdiv
  rdiv z y := counterLdiv y z
  kstar := counterKstar
  mul_le_iff_le_rdiv x y z := by
    change counterLE (counterMul x y) z ↔ counterLE x (counterLdiv y z)
    rw [counterMul_comm]
    exact counterMul_le_iff y x z
  mul_le_iff_le_ldiv x y z := counterMul_le_iff x y z
  one_le_kstar x := by
    rcases x with _ | ⟨_ | m⟩ | k | _ <;> trivial
  mul_kstar_le_kstar x := by
    rcases x with _ | ⟨_ | m⟩ | k | _ <;> trivial
  mul_kstar_le x y hyx := counterMul_kstar_right_le x y hyx
  kstar_mul_le x y hxy := by
    change counterLE (counterMul (counterKstar x) y) y
    rw [counterMul_comm]
    refine counterMul_kstar_right_le x y ?_
    rw [counterMul_comm]
    exact hxy

private instance instNontrivialCounterStarAL : Nontrivial CounterStarAL :=
  ⟨.bot, .top, fun h ↦ CounterStarAL.noConfusion h⟩

private lemma counterStarAL_nat_one_pow (n : ℕ) :
    (CounterStarAL.nat 1) ^ n = CounterStarAL.nat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    rfl

private lemma counterStarAL_not_isStarContinuous :
    ¬ ActionLattice.IsStarContinuous CounterStarAL := by
  intro h
  have hpow : ∀ n : ℕ, (CounterStarAL.nat 1) ^ n ≤ CounterStarAL.int 0 := by
    intro n
    rw [counterStarAL_nat_one_pow]
    trivial
  have hk := (ActionLattice.isStarContinuous_iff_forall_pow_le.mp h)
    (CounterStarAL.nat 1) (CounterStarAL.int 0) hpow
  exact hk

namespace ActionLattice

/-- Positive intended-domain witness: `ResiduatedLattice.PowerMonoid (Function.End ℤ)` is a
nontrivial, non-commutative, non-integral, non-cancellative $*$-continuous action lattice. -/
theorem exists_isStarContinuous :
    ∃ (A : Type) (_ : ActionLattice A), Nontrivial A ∧ IsStarContinuous A :=
  ⟨ResiduatedLattice.PowerMonoid (Function.End ℤ), inferInstance, inferInstance,
    CompleteActionLattice.isStarContinuous _⟩

/-- Non-commutativity, non-integrality, and non-cancellativity witness for the $*$-continuous
action lattice `ResiduatedLattice.PowerMonoid (Function.End ℤ)`. -/
theorem exists_nonComm_nonIntegral_nonCancellative_starContinuous :
    ∃ (A : Type) (_ : StarContinuousActionLattice A),
      Nontrivial A ∧
        ¬ ResiduatedLattice.IsComm A ∧
        ¬ ResiduatedLattice.IsIntegral A ∧
        ¬ ResiduatedLattice.IsCancellative A := by
  refine ⟨ResiduatedLattice.PowerMonoid (Function.End ℤ), inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · intro h
    let f : Function.End ℤ := fun n ↦ n + 1
    let g : Function.End ℤ := fun n ↦ -n
    have hfg : f * g ∈ (⟨{f}⟩ : ResiduatedLattice.PowerMonoid (Function.End ℤ)) * ⟨{g}⟩ :=
      ⟨f, rfl, g, rfl, rfl⟩
    rw [h] at hfg
    rcases hfg with ⟨x, rfl : x = g, y, rfl : y = f, heq⟩
    exact absurd (congrFun heq 0) (by decide)
  · intro h
    have hle : (⊤ : ResiduatedLattice.PowerMonoid (Function.End ℤ)) ≤ 1 := h ⊤
    have hmem : (fun n : ℤ ↦ n + 1) ∈ (1 : ResiduatedLattice.PowerMonoid (Function.End ℤ)) :=
      hle trivial
    exact absurd (congrFun hmem 0) (by decide)
  · intro h
    have hmul :
        (⊥ : ResiduatedLattice.PowerMonoid (Function.End ℤ)) * ⊥ = ⊥ * ⊤ := by
      simp
    have heq := (h ⊥ ⊥ ⊤).1 hmul
    have hid :
        (1 : Function.End ℤ) ∈ (⊥ : ResiduatedLattice.PowerMonoid (Function.End ℤ)) :=
      heq ▸ trivial
    exact hid

/-- Separating witness: there exists a nontrivial action lattice that is not $*$-continuous. -/
theorem exists_not_isStarContinuous :
    ∃ (A : Type) (_ : ActionLattice A), Nontrivial A ∧ ¬ IsStarContinuous A :=
  ⟨CounterStarAL, instActionLatticeCounterStarAL, instNontrivialCounterStarAL,
    counterStarAL_not_isStarContinuous⟩

end ActionLattice

end ActionLatticeWitnesses

section ActionLatticeKleeneBridge

namespace ActionLattice

/-- Type wrapper equipping the $\{{\sqcap}, {\backslash}, {/}\}$-free reduct of an action lattice
`A` with a `KleeneAlgebra` structure via $x + y \coloneqq x \sqcup y$ and $0 \coloneqq \bot$. -/
structure AsKleeneAlgebra (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

namespace AsKleeneAlgebra

/-- Extensionality for `AsKleeneAlgebra`. -/
@[ext]
theorem ext {A : Type*} {x y : AsKleeneAlgebra A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical `KleeneAlgebra` structure on `AsKleeneAlgebra A` for any action lattice `A`. -/
instance instKleeneAlgebra {A : Type*} [ActionLattice A] : KleeneAlgebra (AsKleeneAlgebra A) where
  add x y := ⟨x.val ⊔ y.val⟩
  add_assoc x y z := ext (sup_assoc x.val y.val z.val)
  zero := ⟨⊥⟩
  zero_add x := ext (bot_sup_eq x.val)
  add_zero x := ext (sup_bot_eq x.val)
  nsmul
    | 0, _ => ⟨⊥⟩
    | _ + 1, x => x
  nsmul_zero _ := rfl
  nsmul_succ
    | 0, x => ext (bot_sup_eq x.val).symm
    | _ + 1, x => ext (sup_idem x.val).symm
  add_comm x y := ext (sup_comm x.val y.val)
  mul x y := ⟨x.val * y.val⟩
  mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
  one := ⟨1⟩
  one_mul x := ext (one_mul x.val)
  mul_one x := ext (mul_one x.val)
  zero_mul x := ext (ActionLattice.bot_mul x.val)
  mul_zero x := ext (ActionLattice.mul_bot x.val)
  left_distrib x y z := ext (ResiduatedLattice.mul_sup x.val y.val z.val)
  right_distrib x y z := ext (ResiduatedLattice.sup_mul x.val y.val z.val)
  npow n x := ⟨x.val ^ n⟩
  npow_zero x := ext (pow_zero x.val)
  npow_succ n x := ext (pow_succ x.val n)
  natCast
    | 0 => ⟨⊥⟩
    | _ + 1 => ⟨1⟩
  natCast_zero := rfl
  natCast_succ
    | 0 => ext (bot_sup_eq (1 : A)).symm
    | _ + 1 => ext (sup_idem (1 : A)).symm
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy hyx)
  sup x y := ⟨x.val ⊔ y.val⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
  sup_le _ _ _ := sup_le
  bot := ⟨⊥⟩
  bot_le x := bot_le (a := x.val)
  add_eq_sup _ _ := rfl
  kstar x := ⟨ActionLatticeOps.kstar x.val⟩
  one_le_kstar x := ActionLattice.one_le_kstar x.val
  mul_kstar_le_kstar x := ActionLattice.mul_kstar_le_kstar x.val
  kstar_mul_le_kstar x := ActionLattice.kstar_mul_le_kstar x.val
  mul_kstar_le_self x y := ActionLattice.mul_kstar_le x.val y.val
  kstar_mul_le_self x y := ActionLattice.kstar_mul_le x.val y.val

end AsKleeneAlgebra

/-- Construct an `ActionLattice A` from a `KleeneAlgebra A` equipped with a binary meet `⊓` and
residual operations `ldiv` and `rdiv`. -/
@[instance_reducible]
def ofKleeneAlgebra {A : Type*} [KleeneAlgebra A] [Min A]
    (h_inf_le_left : ∀ a b : A, a ⊓ b ≤ a) (h_inf_le_right : ∀ a b : A, a ⊓ b ≤ b)
    (h_le_inf : ∀ a b c : A, a ≤ b → a ≤ c → a ≤ b ⊓ c)
    (ldiv rdiv : A → A → A)
    (h_rdiv : ∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y)
    (h_ldiv : ∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z) : ActionLattice A where
  toSemilatticeSup := ‹KleeneAlgebra A›.toSemilatticeSup
  inf := (· ⊓ ·)
  inf_le_left := h_inf_le_left
  inf_le_right := h_inf_le_right
  le_inf := h_le_inf
  toMonoid := ‹KleeneAlgebra A›.toMonoid
  toOrderBot := ‹KleeneAlgebra A›.toOrderBot
  ldiv := ldiv
  rdiv := rdiv
  kstar := KStar.kstar
  mul_le_iff_le_rdiv := h_rdiv
  mul_le_iff_le_ldiv := h_ldiv
  one_le_kstar _ := _root_.one_le_kstar
  mul_kstar_le_kstar _ := _root_.mul_kstar_le_kstar
  kstar_mul_le _ _ := _root_.kstar_mul_le_self
  mul_kstar_le _ _ := _root_.mul_kstar_le_self

/-- Agreement of `ActionLatticeOps.kstar` with `KStar.kstar` on `ActionLattice.ofKleeneAlgebra`. -/
theorem kstar_ofKleeneAlgebra {A : Type*} [KleeneAlgebra A] [Min A]
    (h₁ : ∀ a b : A, a ⊓ b ≤ a) (h₂ : ∀ a b : A, a ⊓ b ≤ b)
    (h₃ : ∀ a b c : A, a ≤ b → a ≤ c → a ≤ b ⊓ c) (ldiv rdiv : A → A → A)
    (hr : ∀ x y z : A, x * y ≤ z ↔ x ≤ rdiv z y) (hl : ∀ x y z : A, x * y ≤ z ↔ y ≤ ldiv x z)
    (x : A) :
    @ActionLatticeOps.kstar A
      (@ActionLattice.toActionLatticeOps A (ofKleeneAlgebra h₁ h₂ h₃ ldiv rdiv hr hl)) x =
      KStar.kstar x :=
  rfl

end ActionLattice

end ActionLatticeKleeneBridge

end Order

end
