module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.GroupTheory.Semigroup.Monogenic

import Mathlib.Algebra.Group.Units.Opposite

/-!
# Abstract Factorization Primitives and Structural Monoid Predicates

This module develops the foundational preorder-based and divisibility-based primitives of abstract
factorization theory in arbitrary (possibly non-commutative, non-cancellative) monoids:
preorder units, strict preorder relations, preorder irreducibles, atoms, and quarks; two-sided
divisibility (`PaperLib.Monoid.TwoSidedDvd`), two-sided association
(`PaperLib.Monoid.TwoSidedAssociated`), proper two-sided divisibility
(`PaperLib.Monoid.ProperTwoSidedDvd`), unit-divisors (`PaperLib.Monoid.IsUnitDivisor`), and
their associated irreducible, atomic, and quark elements (`PaperLib.Monoid.IsIrreducibleDiv`,
`PaperLib.Monoid.IsAtomDiv`, `PaperLib.Monoid.IsQuarkDiv`) together with their bridges to Green's
$\mathcal{J}$ relations (`Semigroup.GreenJLE`, `Semigroup.GreenJ`); structural monoid predicates
(`PaperLib.Monoid.IsReduced`, `PaperLib.Monoid.IsAcyclic`, `PaperLib.Monoid.IsUnitCancellative`,
`PaperLib.Monoid.IsDivisorClosed`, `PaperLib.Monoid.IsNonUnitsSubsemigroup`) and their
relationships with Dedekind-finiteness and periodicity; invariance under `MulEquiv` and
`MulOpposite`; and concrete nontrivial examples.

## Main definitions

- `PaperLib.Monoid.PreorderStrict`, `PaperLib.Monoid.IsPreorderUnit`,
  `PaperLib.Monoid.IsPreorderIrreducible`, `PaperLib.Monoid.IsPreorderAtom`,
  `PaperLib.Monoid.IsPreorderQuark`: preorder-based factorization primitives.
- `PaperLib.Monoid.TwoSidedDvd`, `PaperLib.Monoid.TwoSidedAssociated`,
  `PaperLib.Monoid.ProperTwoSidedDvd`, `PaperLib.Monoid.IsUnitDivisor`,
  `PaperLib.Monoid.IsIrreducibleDiv`, `PaperLib.Monoid.IsAtomDiv`, `PaperLib.Monoid.IsQuarkDiv`,
  `PaperLib.Monoid.irreducibleDivSet`, `PaperLib.Monoid.atomDivSet`, `PaperLib.Monoid.quarkDivSet`:
  two-sided divisibility primitives.
- `PaperLib.Monoid.IsReduced`, `PaperLib.Monoid.IsAcyclic`, `PaperLib.Monoid.IsUnitCancellative`,
  `PaperLib.Monoid.IsDivisorClosed`, `PaperLib.Monoid.IsNonUnitsSubsemigroup`,
  `PaperLib.Monoid.nonUnitsSubsemigroup`, `PaperLib.Monoid.nonUnitsWithOne`: structural monoid
  predicates, divisor-closed submonoids, and non-unit subsemigroups.

## Main results

- `PaperLib.Monoid.IsPreorderAtom.isPreorderIrreducible`,
  `PaperLib.Monoid.IsPreorderQuark.isPreorderIrreducible`: preorder implications.
- `PaperLib.Monoid.twoSidedDvd_iff_greenJLE`, `PaperLib.Monoid.twoSidedAssociated_iff_greenJ`:
  bridges to Green's $\mathcal{J}$ relations.
- `PaperLib.Monoid.IsAcyclic.isDedekindFiniteMonoid`,
  `PaperLib.Monoid.IsAcyclic.isAtomDiv_iff_isIrreducibleDiv`,
  `PaperLib.Monoid.IsAcyclic.isQuarkDiv_iff_isAtomDiv`,
  `PaperLib.Monoid.isUnitCancellative_iff_isAcyclic`,
  `PaperLib.Monoid.isDedekindFiniteMonoid_of_isPeriodic`,
  `PaperLib.Monoid.isPeriodic_iff_forall_finite_submonoid`: structural implications and
  equivalences.
- `MulEquiv` and `MulOpposite` invariance theorems (`PaperLib.Monoid.twoSidedDvd_map_iff`,
  `PaperLib.Monoid.isIrreducibleDiv_map_iff`, `PaperLib.Monoid.isAcyclic_congr`,
  `PaperLib.Monoid.twoSidedDvd_op_iff`, `PaperLib.Monoid.isIrreducibleDiv_op_iff`,
  `PaperLib.Monoid.isAcyclic_op_iff`, and counterparts).

## References

* [A. Geroldinger and F. Halter-Koch, *Non-Unique Factorizations*][geroldinger_halterkoch_2006]
  (2006), Chapman & Hall/CRC, doi:10.1201/9781420003208.
* [A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*][clifford_preston_1964]
  (1964), American Mathematical Society.
* [S. Tringali, *An abstract factorization theorem and some applications*][tringali_2022] (2022),
  Journal of Algebra 602, 352–380, doi:10.1016/j.jalgebra.2022.03.023.
-/

public section

namespace PaperLib

namespace Monoid

/-! ### 1. Preorder-Based Factorization Primitives -/

section PreorderStrictSection

variable {M : Type*}

/-- Strict relation induced by a binary relation $r$ on a type $M$: $r(u, v) \land \neg r(v, u)$.
-/
def PreorderStrict (r : M → M → Prop) (u v : M) : Prop :=
  r u v ∧ ¬ r v u

/-- Definitional unfolding of `PaperLib.Monoid.PreorderStrict`. -/
lemma preorderStrict_def (r : M → M → Prop) (u v : M) :
    PreorderStrict r u v = (r u v ∧ ¬ r v u) := by rfl

/-- Characterization of `PaperLib.Monoid.PreorderStrict`. -/
@[simp, grind =] theorem preorderStrict_iff {r : M → M → Prop} {u v : M} :
    PreorderStrict r u v ↔ r u v ∧ ¬ r v u := Iff.rfl

/-- `PaperLib.Monoid.PreorderStrict r` is irreflexive for every relation $r$. -/
theorem PreorderStrict.irrefl {r : M → M → Prop} (u : M) : ¬ PreorderStrict r u u :=
  fun h ↦ h.2 h.1

/-- `PaperLib.Monoid.PreorderStrict r` is asymmetric for every relation $r$. -/
theorem PreorderStrict.asymm {r : M → M → Prop} {u v : M} (h : PreorderStrict r u v) :
    ¬ PreorderStrict r v u := fun h' ↦ h.2 h'.1

/-- Elements related by `PaperLib.Monoid.PreorderStrict r` are distinct. -/
theorem PreorderStrict.ne {r : M → M → Prop} {u v : M} (h : PreorderStrict r u v) : u ≠ v :=
  fun heq ↦ PreorderStrict.irrefl v (heq ▸ h)

end PreorderStrictSection

section PreorderPrimitives

variable {M : Type*} [Monoid M]

/-- An element $u$ of a monoid $M$ is a *preorder unit* with respect to a binary relation $r$ if
$r(1, u)$ and $r(u, 1)$ both hold. -/
def IsPreorderUnit (r : M → M → Prop) (u : M) : Prop :=
  r 1 u ∧ r u 1

/-- Definitional unfolding of `PaperLib.Monoid.IsPreorderUnit`. -/
lemma isPreorderUnit_def (r : M → M → Prop) (u : M) :
    IsPreorderUnit r u = (r 1 u ∧ r u 1) := by rfl

/-- Characterization of `PaperLib.Monoid.IsPreorderUnit`. -/
@[simp, grind =] theorem isPreorderUnit_iff {r : M → M → Prop} {u : M} :
    IsPreorderUnit r u ↔ r 1 u ∧ r u 1 := Iff.rfl

/-- An element $a$ of a monoid $M$ is *$r$-irreducible* if it is not an $r$-unit and cannot be
factored as $a = x y$ with both $x, y$ non-$r$-units strictly $r$-below $a$. -/
def IsPreorderIrreducible (r : M → M → Prop) (a : M) : Prop :=
  ¬ IsPreorderUnit r a ∧
    ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y →
      PreorderStrict r x a → PreorderStrict r y a → a ≠ x * y

/-- Definitional unfolding of `PaperLib.Monoid.IsPreorderIrreducible`. -/
lemma isPreorderIrreducible_def (r : M → M → Prop) (a : M) :
    IsPreorderIrreducible r a =
      (¬ IsPreorderUnit r a ∧
        ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y →
          PreorderStrict r x a → PreorderStrict r y a → a ≠ x * y) := by rfl

/-- Characterization of `PaperLib.Monoid.IsPreorderIrreducible`. -/
@[grind =] theorem isPreorderIrreducible_iff {r : M → M → Prop} {a : M} :
    IsPreorderIrreducible r a ↔
      ¬ IsPreorderUnit r a ∧
        ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y →
          PreorderStrict r x a → PreorderStrict r y a → a ≠ x * y := Iff.rfl

/-- An element $a$ of a monoid $M$ is an *$r$-atom* if it is not an $r$-unit and cannot be factored
as $a = x y$ with both $x$ and $y$ non-$r$-units. -/
def IsPreorderAtom (r : M → M → Prop) (a : M) : Prop :=
  ¬ IsPreorderUnit r a ∧ ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y → a ≠ x * y

/-- Definitional unfolding of `PaperLib.Monoid.IsPreorderAtom`. -/
lemma isPreorderAtom_def (r : M → M → Prop) (a : M) :
    IsPreorderAtom r a =
      (¬ IsPreorderUnit r a ∧
        ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y → a ≠ x * y) := by rfl

/-- Characterization of `PaperLib.Monoid.IsPreorderAtom`. -/
@[grind =] theorem isPreorderAtom_iff {r : M → M → Prop} {a : M} :
    IsPreorderAtom r a ↔
      ¬ IsPreorderUnit r a ∧
        ∀ x y : M, ¬ IsPreorderUnit r x → ¬ IsPreorderUnit r y → a ≠ x * y := Iff.rfl

/-- An element $a$ of a monoid $M$ is an *$r$-quark* if it is not an $r$-unit and every element
strictly $r$-below $a$ is an $r$-unit. -/
def IsPreorderQuark (r : M → M → Prop) (a : M) : Prop :=
  ¬ IsPreorderUnit r a ∧ ∀ b : M, PreorderStrict r b a → IsPreorderUnit r b

/-- Definitional unfolding of `PaperLib.Monoid.IsPreorderQuark`. -/
lemma isPreorderQuark_def (r : M → M → Prop) (a : M) :
    IsPreorderQuark r a =
      (¬ IsPreorderUnit r a ∧ ∀ b : M, PreorderStrict r b a → IsPreorderUnit r b) := by rfl

/-- Characterization of `PaperLib.Monoid.IsPreorderQuark`. -/
@[grind =] theorem isPreorderQuark_iff {r : M → M → Prop} {a : M} :
    IsPreorderQuark r a ↔
      ¬ IsPreorderUnit r a ∧ ∀ b : M, PreorderStrict r b a → IsPreorderUnit r b := Iff.rfl

/-- Every $r$-atom in a monoid $M$ is $r$-irreducible. -/
theorem IsPreorderAtom.isPreorderIrreducible {r : M → M → Prop} {a : M}
    (ha : IsPreorderAtom r a) : IsPreorderIrreducible r a :=
  ⟨ha.1, fun x y hx hy _ _ ↦ ha.2 x y hx hy⟩

/-- Every $r$-quark in a monoid $M$ is $r$-irreducible. -/
theorem IsPreorderQuark.isPreorderIrreducible {r : M → M → Prop} {a : M}
    (ha : IsPreorderQuark r a) : IsPreorderIrreducible r a :=
  ⟨ha.1, fun x _ hx _ hxa _ ↦ False.elim (hx (ha.2 x hxa))⟩

end PreorderPrimitives

/-! ### 2. Two-Sided Divisibility Preorder and Building Blocks -/

section TwoSidedDivisibility

variable {M : Type*} [Monoid M]

/-- Two-sided divisibility in a monoid $M$: $x \mid_M y$ iff $\exists u, v \in M,\, u x v = y$. -/
def TwoSidedDvd (x y : M) : Prop :=
  ∃ u v : M, u * x * v = y

/-- Definitional unfolding of `PaperLib.Monoid.TwoSidedDvd`. -/
lemma twoSidedDvd_def (x y : M) : TwoSidedDvd x y = ∃ u v : M, u * x * v = y := by rfl

/-- Characterization of `PaperLib.Monoid.TwoSidedDvd`. -/
@[grind =] theorem twoSidedDvd_iff {x y : M} :
    TwoSidedDvd x y ↔ ∃ u v : M, u * x * v = y := Iff.rfl

/-- On any monoid $M$, two-sided divisibility $x \mid_M y$ coincides with Green's two-sided
quasi-order $y \le_{\mathcal{J}} x$. -/
theorem twoSidedDvd_iff_greenJLE {x y : M} : TwoSidedDvd x y ↔ Semigroup.GreenJLE y x :=
  Semigroup.greenJLE_monoid_iff.symm

/-- Reflexivity of `Monoid.TwoSidedDvd`. -/
@[refl] theorem TwoSidedDvd.refl (x : M) : TwoSidedDvd x x := ⟨1, 1, by rw [one_mul, mul_one]⟩

/-- Transitivity of `Monoid.TwoSidedDvd`. -/
theorem TwoSidedDvd.trans {x y z : M} (hxy : TwoSidedDvd x y) (hyz : TwoSidedDvd y z) :
    TwoSidedDvd x z :=
  let ⟨u₁, v₁, h₁⟩ := hxy
  let ⟨u₂, v₂, h₂⟩ := hyz
  ⟨u₂ * u₁, v₁ * v₂, by
    calc (u₂ * u₁) * x * (v₁ * v₂) = u₂ * (u₁ * x * v₁) * v₂ := by simp only [mul_assoc]
      _ = z := by rw [h₁, h₂]⟩

/-- The identity element $1 \in M$ two-sided divides every element of $M$. -/
theorem one_twoSidedDvd (x : M) : TwoSidedDvd 1 x := ⟨x, 1, by rw [mul_one, mul_one]⟩

/-- Every element $y \in M$ two-sided divides $x y$. -/
theorem twoSidedDvd_mul_left (x y : M) : TwoSidedDvd y (x * y) := ⟨x, 1, mul_one (x * y)⟩

/-- Every element $x \in M$ two-sided divides $x y$. -/
theorem twoSidedDvd_mul_right (x y : M) : TwoSidedDvd x (x * y) := ⟨1, y, by rw [one_mul]⟩

/-- Monoid homomorphisms preserve `Monoid.TwoSidedDvd`. -/
theorem TwoSidedDvd.map {N : Type*} [Monoid N] (f : M →* N) {x y : M} (h : TwoSidedDvd x y) :
    TwoSidedDvd (f x) (f y) :=
  let ⟨u, v, huv⟩ := h; ⟨f u, f v, by rw [← map_mul, ← map_mul, huv]⟩

/-- Two-sided association in a monoid $M$: $x \mid_M y$ and $y \mid_M x$. -/
def TwoSidedAssociated (x y : M) : Prop :=
  TwoSidedDvd x y ∧ TwoSidedDvd y x

/-- Definitional unfolding of `Monoid.TwoSidedAssociated`. -/
lemma twoSidedAssociated_def (x y : M) :
    TwoSidedAssociated x y = (TwoSidedDvd x y ∧ TwoSidedDvd y x) := by rfl

/-- Characterization of `Monoid.TwoSidedAssociated`. -/
@[simp, grind =] theorem twoSidedAssociated_iff {x y : M} :
    TwoSidedAssociated x y ↔ TwoSidedDvd x y ∧ TwoSidedDvd y x := Iff.rfl

/-- On any monoid $M$, `Monoid.TwoSidedAssociated` coincides with Green's $\mathcal{J}$-relation
`Semigroup.GreenJ`. -/
theorem twoSidedAssociated_iff_greenJ {x y : M} :
    TwoSidedAssociated x y ↔ Semigroup.GreenJ x y :=
  (and_congr twoSidedDvd_iff_greenJLE twoSidedDvd_iff_greenJLE).trans and_comm

/-- Reflexivity of `Monoid.TwoSidedAssociated`. -/
@[refl] theorem TwoSidedAssociated.refl (x : M) : TwoSidedAssociated x x :=
  ⟨TwoSidedDvd.refl x, TwoSidedDvd.refl x⟩

/-- Symmetry of `Monoid.TwoSidedAssociated`. -/
@[symm] theorem TwoSidedAssociated.symm {x y : M} (h : TwoSidedAssociated x y) :
    TwoSidedAssociated y x := ⟨h.2, h.1⟩

/-- Transitivity of `Monoid.TwoSidedAssociated`. -/
theorem TwoSidedAssociated.trans {x y z : M} (hxy : TwoSidedAssociated x y)
    (hyz : TwoSidedAssociated y z) : TwoSidedAssociated x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- `Monoid.TwoSidedAssociated` is an equivalence relation on $M$. -/
theorem twoSidedAssociated_equivalence : Equivalence (TwoSidedAssociated (M := M)) :=
  ⟨.refl, .symm, .trans⟩

variable (M) in
/-- Setoid on $M$ induced by `Monoid.TwoSidedAssociated`. -/
def twoSidedAssociatedSetoid : Setoid M := ⟨TwoSidedAssociated, twoSidedAssociated_equivalence⟩

/-- Proper two-sided divisibility in a monoid $M$: $x \mid_M y$ and $y \nmid_M x$. -/
def ProperTwoSidedDvd (x y : M) : Prop :=
  TwoSidedDvd x y ∧ ¬ TwoSidedDvd y x

/-- Definitional unfolding of `Monoid.ProperTwoSidedDvd`. -/
lemma properTwoSidedDvd_def (x y : M) :
    ProperTwoSidedDvd x y = (TwoSidedDvd x y ∧ ¬ TwoSidedDvd y x) := by rfl

/-- Characterization of `Monoid.ProperTwoSidedDvd`. -/
@[simp, grind =] theorem properTwoSidedDvd_iff {x y : M} :
    ProperTwoSidedDvd x y ↔ TwoSidedDvd x y ∧ ¬ TwoSidedDvd y x := Iff.rfl

/-- `Monoid.ProperTwoSidedDvd` is the strict preorder relation induced by `Monoid.TwoSidedDvd`. -/
theorem properTwoSidedDvd_iff_preorderStrict {x y : M} :
    ProperTwoSidedDvd x y ↔ PreorderStrict TwoSidedDvd x y := Iff.rfl

/-- An element $x$ of a monoid $M$ is a *unit-divisor* if $x$ two-sided divides $1$. -/
def IsUnitDivisor (x : M) : Prop :=
  TwoSidedDvd x 1

/-- Definitional unfolding of `Monoid.IsUnitDivisor`. -/
lemma isUnitDivisor_def (x : M) : IsUnitDivisor x = TwoSidedDvd x 1 := by rfl

/-- Characterization of `Monoid.IsUnitDivisor`. -/
@[simp, grind =] theorem isUnitDivisor_iff {x : M} : IsUnitDivisor x ↔ TwoSidedDvd x 1 := Iff.rfl

/-- Unit-divisors in $M$ coincide with preorder units of `Monoid.TwoSidedDvd`. -/
theorem isUnitDivisor_iff_isPreorderUnit {x : M} :
    IsUnitDivisor x ↔ IsPreorderUnit TwoSidedDvd x :=
  ⟨fun h ↦ ⟨one_twoSidedDvd x, h⟩, And.right⟩

/-- Every unit of a monoid $M$ is a unit-divisor. -/
theorem isUnitDivisor_of_isUnit {x : M} (hx : IsUnit x) : IsUnitDivisor x :=
  let ⟨y, hy⟩ := hx.exists_right_inv; ⟨1, y, by rw [one_mul, hy]⟩

/-- The identity element $1 \in M$ is a unit-divisor. -/
theorem isUnitDivisor_one : IsUnitDivisor (1 : M) := isUnitDivisor_of_isUnit isUnit_one

/-- Every unit-divisor in $M$ two-sided divides every element of $M$. -/
theorem IsUnitDivisor.twoSidedDvd_all {x : M} (hx : IsUnitDivisor x) (y : M) : TwoSidedDvd x y :=
  hx.trans (one_twoSidedDvd y)

/-- Any two-sided divisor of a unit-divisor is again a unit-divisor. -/
theorem isUnitDivisor_of_twoSidedDvd {x y : M} (hxy : TwoSidedDvd x y) (hy : IsUnitDivisor y) :
    IsUnitDivisor x := hxy.trans hy

/-- In a Dedekind-finite monoid $M$, an element is a unit-divisor if and only if it is a unit. -/
theorem isUnitDivisor_iff_isUnit [IsDedekindFiniteMonoid M] {x : M} :
    IsUnitDivisor x ↔ IsUnit x :=
  ⟨fun ⟨u, v, huv⟩ ↦
      isUnit_of_mul_isUnit_left (IsUnit.of_mul_eq_one_right u (by rw [← mul_assoc]; exact huv)),
    isUnitDivisor_of_isUnit⟩

/-- An element $a$ of a monoid $M$ is *divisibility-irreducible* if it is preorder-irreducible with
respect to `PaperLib.Monoid.TwoSidedDvd`. -/
def IsIrreducibleDiv (a : M) : Prop :=
  IsPreorderIrreducible TwoSidedDvd a

/-- Definitional unfolding of `PaperLib.Monoid.IsIrreducibleDiv`. -/
lemma isIrreducibleDiv_def (a : M) :
    IsIrreducibleDiv a = IsPreorderIrreducible TwoSidedDvd a := by rfl

/-- Characterization of `PaperLib.Monoid.IsIrreducibleDiv` in terms of unit-divisors and proper
two-sided divisibility. -/
@[grind =] theorem isIrreducibleDiv_iff {a : M} :
    IsIrreducibleDiv a ↔
      ¬ IsUnitDivisor a ∧
        ∀ x y : M, ¬ IsUnitDivisor x → ¬ IsUnitDivisor y →
          ProperTwoSidedDvd x a → ProperTwoSidedDvd y a → a ≠ x * y := by
  simp only [isIrreducibleDiv_def, isPreorderIrreducible_iff, ← isUnitDivisor_iff_isPreorderUnit,
    ← properTwoSidedDvd_iff_preorderStrict]

/-- An element $a$ of a monoid $M$ is a *divisibility-atom* if it is a preorder-atom with respect
to `PaperLib.Monoid.TwoSidedDvd`. -/
def IsAtomDiv (a : M) : Prop :=
  IsPreorderAtom TwoSidedDvd a

/-- Definitional unfolding of `PaperLib.Monoid.IsAtomDiv`. -/
lemma isAtomDiv_def (a : M) : IsAtomDiv a = IsPreorderAtom TwoSidedDvd a := by rfl

/-- Characterization of `PaperLib.Monoid.IsAtomDiv` in terms of unit-divisors. -/
@[grind =] theorem isAtomDiv_iff {a : M} :
    IsAtomDiv a ↔
      ¬ IsUnitDivisor a ∧ ∀ x y : M, ¬ IsUnitDivisor x → ¬ IsUnitDivisor y → a ≠ x * y := by
  simp only [isAtomDiv_def, isPreorderAtom_iff, ← isUnitDivisor_iff_isPreorderUnit]

/-- In a Dedekind-finite monoid $M$, an element is a divisibility-atom if and only if it is a
non-unit that does not factor as a product of two non-units. -/
theorem isAtomDiv_iff_of_isDedekindFinite [IsDedekindFiniteMonoid M] {a : M} :
    IsAtomDiv a ↔ ¬ IsUnit a ∧ ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → a ≠ x * y := by
  simp only [isAtomDiv_iff, isUnitDivisor_iff_isUnit]

/-- No divisibility-atom in a monoid $M$ is idempotent. -/
theorem IsAtomDiv.not_isIdempotentElem {a : M} (ha : IsAtomDiv a) : ¬ IsIdempotentElem a :=
  fun hid ↦ (isAtomDiv_iff.mp ha).2 a a (isAtomDiv_iff.mp ha).1 (isAtomDiv_iff.mp ha).1 hid.eq.symm

/-- An element $a$ of a monoid $M$ is a *divisibility-quark* if it is a preorder-quark with respect
to `PaperLib.Monoid.TwoSidedDvd`. -/
def IsQuarkDiv (a : M) : Prop :=
  IsPreorderQuark TwoSidedDvd a

/-- Definitional unfolding of `PaperLib.Monoid.IsQuarkDiv`. -/
lemma isQuarkDiv_def (a : M) : IsQuarkDiv a = IsPreorderQuark TwoSidedDvd a := by rfl

/-- Characterization of `PaperLib.Monoid.IsQuarkDiv` in terms of unit-divisors and proper
two-sided divisibility. -/
@[grind =] theorem isQuarkDiv_iff {a : M} :
    IsQuarkDiv a ↔ ¬ IsUnitDivisor a ∧ ∀ b : M, ProperTwoSidedDvd b a → IsUnitDivisor b := by
  simp only [isQuarkDiv_def, isPreorderQuark_iff, ← isUnitDivisor_iff_isPreorderUnit,
    ← properTwoSidedDvd_iff_preorderStrict]

/-- Characterization of `Monoid.IsQuarkDiv`: $a$ is a quark if and only if it is not a
unit-divisor and every two-sided divisor of $a$ is either a unit-divisor or two-sided associated to
$a$. -/
theorem isQuarkDiv_iff_forall_twoSidedDvd {a : M} :
    IsQuarkDiv a ↔
      ¬ IsUnitDivisor a ∧ ∀ b : M, TwoSidedDvd b a → IsUnitDivisor b ∨ TwoSidedDvd a b := by
  rw [isQuarkDiv_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h b hba ↦ ?_, fun h b ⟨hba, hnab⟩ ↦ (h b hba).resolve_right hnab⟩
  by_cases hab : TwoSidedDvd a b
  · exact Or.inr hab
  · exact Or.inl (h b ⟨hba, hab⟩)

/-- Every divisibility-atom in a monoid $M$ is divisibility-irreducible. -/
theorem IsAtomDiv.isIrreducibleDiv {a : M} (ha : IsAtomDiv a) : IsIrreducibleDiv a :=
  IsPreorderAtom.isPreorderIrreducible ha

/-- Every divisibility-quark in a monoid $M$ is divisibility-irreducible. -/
theorem IsQuarkDiv.isIrreducibleDiv {a : M} (ha : IsQuarkDiv a) : IsIrreducibleDiv a :=
  IsPreorderQuark.isPreorderIrreducible ha

variable (M) in
/-- The set of divisibility-irreducible elements of a monoid $M$. -/
def irreducibleDivSet : Set M := {a | IsIrreducibleDiv a}

variable (M) in
/-- Definitional unfolding of `Monoid.irreducibleDivSet`. -/
lemma irreducibleDivSet_def : irreducibleDivSet M = {a | IsIrreducibleDiv a} := by rfl

/-- Membership characterization of `Monoid.irreducibleDivSet`. -/
@[simp, grind =] theorem mem_irreducibleDivSet {a : M} :
    a ∈ irreducibleDivSet M ↔ IsIrreducibleDiv a := Iff.rfl

variable (M) in
/-- The set of divisibility-atoms of a monoid $M$. -/
def atomDivSet : Set M := {a | IsAtomDiv a}

variable (M) in
/-- Definitional unfolding of `Monoid.atomDivSet`. -/
lemma atomDivSet_def : atomDivSet M = {a | IsAtomDiv a} := by rfl

/-- Membership characterization of `Monoid.atomDivSet`. -/
@[simp, grind =] theorem mem_atomDivSet {a : M} : a ∈ atomDivSet M ↔ IsAtomDiv a := Iff.rfl

variable (M) in
/-- The set of divisibility-quarks of a monoid $M$. -/
def quarkDivSet : Set M := {a | IsQuarkDiv a}

variable (M) in
/-- Definitional unfolding of `Monoid.quarkDivSet`. -/
lemma quarkDivSet_def : quarkDivSet M = {a | IsQuarkDiv a} := by rfl

/-- Membership characterization of `Monoid.quarkDivSet`. -/
@[simp, grind =] theorem mem_quarkDivSet {a : M} : a ∈ quarkDivSet M ↔ IsQuarkDiv a := Iff.rfl

/-- Every divisibility-atom belongs to `Monoid.irreducibleDivSet`. -/
theorem atomDivSet_subset_irreducibleDivSet : atomDivSet M ⊆ irreducibleDivSet M :=
  fun _ ↦ IsAtomDiv.isIrreducibleDiv

/-- Every divisibility-quark belongs to `Monoid.irreducibleDivSet`. -/
theorem quarkDivSet_subset_irreducibleDivSet : quarkDivSet M ⊆ irreducibleDivSet M :=
  fun _ ↦ IsQuarkDiv.isIrreducibleDiv

end TwoSidedDivisibility

/-! ### 3. Structural Monoid Predicates and Relationships -/

section StructuralPredicates

/-- A monoid $M$ is *reduced* if its only unit is $1$. -/
def IsReduced (M : Type*) [Monoid M] : Prop := ∀ u : Mˣ, u = 1

/-- Definitional unfolding of `Monoid.IsReduced`. -/
lemma isReduced_def (M : Type*) [Monoid M] : IsReduced M = ∀ u : Mˣ, u = 1 := by rfl

/-- Characterization of `Monoid.IsReduced`. -/
@[grind =] theorem isReduced_iff {M : Type*} [Monoid M] :
    IsReduced M ↔ ∀ u : Mˣ, u = 1 := Iff.rfl

/-- A monoid $M$ is reduced if and only if its group of units $M^\times$ is subsingleton. -/
theorem isReduced_iff_subsingleton_units {M : Type*} [Monoid M] :
    IsReduced M ↔ Subsingleton Mˣ :=
  ⟨fun h ↦ subsingleton_of_forall_eq 1 h, fun _ u ↦ Subsingleton.elim u 1⟩

/-- A monoid $M$ is reduced if and only if every unit of $M$ equals $1$. -/
theorem isReduced_iff_forall_isUnit {M : Type*} [Monoid M] :
    IsReduced M ↔ ∀ x : M, IsUnit x → x = 1 :=
  ⟨fun h _ ⟨u, hu⟩ ↦ hu ▸ congrArg Units.val (h u), fun h u ↦ Units.ext (h u u.isUnit)⟩

/-- A monoid $M$ is *acyclic* if $x = u x v$ never holds when at least one of $u, v \in M$ is a
non-unit. -/
def IsAcyclic (M : Type*) [Monoid M] : Prop :=
  ∀ u v x : M, (¬ IsUnit u ∨ ¬ IsUnit v) → x ≠ u * x * v

/-- Definitional unfolding of `PaperLib.Monoid.IsAcyclic`. -/
lemma isAcyclic_def (M : Type*) [Monoid M] :
    IsAcyclic M = ∀ u v x : M, (¬ IsUnit u ∨ ¬ IsUnit v) → x ≠ u * x * v := by rfl

/-- Characterization of `PaperLib.Monoid.IsAcyclic`. -/
@[grind =] theorem isAcyclic_iff {M : Type*} [Monoid M] :
    IsAcyclic M ↔ ∀ u v x : M, (¬ IsUnit u ∨ ¬ IsUnit v) → x ≠ u * x * v := Iff.rfl

/-- In an acyclic monoid $M$, the only idempotent element is $1$. -/
theorem IsAcyclic.isIdempotentElem_iff_eq_one {M : Type*} [Monoid M] (h : IsAcyclic M) {x : M}
    (hx : IsIdempotentElem x) : x = 1 := by
  have hu : IsUnit x := by
    by_contra hnu; exact h x 1 x (Or.inl hnu) (by rw [mul_one, hx.eq])
  obtain ⟨u, rfl⟩ := hu
  calc (u : M) = (u⁻¹ : Mˣ) * ((u : M) * u) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (u⁻¹ : Mˣ) * u := by rw [hx.eq]
    _ = 1 := Units.inv_mul u

/-- Every acyclic monoid is Dedekind-finite. -/
theorem IsAcyclic.isDedekindFiniteMonoid {M : Type*} [Monoid M] (h : IsAcyclic M) :
    IsDedekindFiniteMonoid M where
  mul_eq_one_symm {x y} hxy := by
    apply h.isIdempotentElem_iff_eq_one
    change (y * x) * (y * x) = y * x
    rw [mul_assoc, ← mul_assoc x y x, hxy, one_mul]

/-- In an acyclic monoid $M$, divisibility-atoms coincide with divisibility-irreducibles. -/
theorem IsAcyclic.isAtomDiv_iff_isIrreducibleDiv {M : Type*} [Monoid M] (h : IsAcyclic M)
    {a : M} : IsAtomDiv a ↔ IsIrreducibleDiv a := by
  have _ : IsDedekindFiniteMonoid M := h.isDedekindFiniteMonoid
  refine ⟨IsAtomDiv.isIrreducibleDiv, fun ha ↦ isAtomDiv_iff.mpr ⟨(isIrreducibleDiv_iff.mp ha).1,
    fun x y hx hy hxy ↦ ?_⟩⟩
  have hnx : ¬ IsUnit x := mt isUnitDivisor_iff_isUnit.mpr hx
  have hny : ¬ IsUnit y := mt isUnitDivisor_iff_isUnit.mpr hy
  have hpx : ProperTwoSidedDvd x a := by
    refine ⟨hxy ▸ twoSidedDvd_mul_right x y, fun ⟨u, v, huv⟩ ↦ ?_⟩
    have hnyv : ¬ IsUnit (y * v) := fun hunit ↦ hny (isUnit_of_mul_isUnit_left hunit)
    exact h u (y * v) x (Or.inr hnyv) (by
      calc x = u * a * v := huv.symm
        _ = u * (x * y) * v := by rw [hxy]
        _ = u * x * (y * v) := by simp only [mul_assoc])
  have hpy : ProperTwoSidedDvd y a := by
    refine ⟨hxy ▸ twoSidedDvd_mul_left x y, fun ⟨u, v, huv⟩ ↦ ?_⟩
    have hnux : ¬ IsUnit (u * x) := fun hunit ↦ hnx (isUnit_of_mul_isUnit_right hunit)
    exact h (u * x) v y (Or.inl hnux) (by
      calc y = u * a * v := huv.symm
        _ = u * (x * y) * v := by rw [hxy]
        _ = (u * x) * y * v := by simp only [mul_assoc])
  exact (isIrreducibleDiv_iff.mp ha).2 x y hx hy hpx hpy hxy

/-- In an acyclic monoid $M$, divisibility-quarks coincide with divisibility-atoms. -/
theorem IsAcyclic.isQuarkDiv_iff_isAtomDiv {M : Type*} [Monoid M] (h : IsAcyclic M) {a : M} :
    IsQuarkDiv a ↔ IsAtomDiv a := by
  have _ : IsDedekindFiniteMonoid M := h.isDedekindFiniteMonoid
  refine ⟨fun hq ↦ h.isAtomDiv_iff_isIrreducibleDiv.mpr hq.isIrreducibleDiv, fun ha ↦ ?_⟩
  rw [isQuarkDiv_iff]
  refine ⟨(isAtomDiv_iff.mp ha).1, fun b ⟨⟨u, v, huv⟩, hnab⟩ ↦ ?_⟩
  by_contra hnb
  have hnu : IsUnit u := by
    by_contra hnu
    have hnud : ¬ IsUnitDivisor u := mt isUnitDivisor_iff_isUnit.mp hnu
    have hnbv : ¬ IsUnitDivisor (b * v) := fun hbv ↦
      hnb (isUnitDivisor_of_twoSidedDvd (twoSidedDvd_mul_right b v) hbv)
    exact (isAtomDiv_iff.mp ha).2 u (b * v) hnud hnbv (by rw [← mul_assoc, huv])
  have hnv : IsUnit v := by
    by_contra hnv
    have hnvd : ¬ IsUnitDivisor v := mt isUnitDivisor_iff_isUnit.mp hnv
    have hnub : ¬ IsUnitDivisor (u * b) := fun hub ↦
      hnb (isUnitDivisor_of_twoSidedDvd (twoSidedDvd_mul_left u b) hub)
    exact (isAtomDiv_iff.mp ha).2 (u * b) v hnub hnvd huv.symm
  obtain ⟨u', rfl⟩ := hnu; obtain ⟨v', rfl⟩ := hnv
  refine hnab ⟨(u'⁻¹ : Mˣ), (v'⁻¹ : Mˣ), ?_⟩
  calc (u'⁻¹ : Mˣ) * a * (v'⁻¹ : Mˣ) = (u'⁻¹ : Mˣ) * ((u' : M) * b * (v' : M)) * (v'⁻¹ : Mˣ) := by
        rw [huv]
    _ = ((u'⁻¹ : Mˣ) * (u' : M)) * b * ((v' : M) * (v'⁻¹ : Mˣ)) := by simp only [mul_assoc]
    _ = b := by rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]

/-- In an acyclic monoid $M$, divisibility-quarks coincide with divisibility-irreducibles. -/
theorem IsAcyclic.isQuarkDiv_iff_isIrreducibleDiv {M : Type*} [Monoid M] (h : IsAcyclic M)
    {a : M} : IsQuarkDiv a ↔ IsIrreducibleDiv a :=
  h.isQuarkDiv_iff_isAtomDiv.trans h.isAtomDiv_iff_isIrreducibleDiv

/-- A monoid $M$ is *unit-cancellative* if $x y = x$ and $y x = x$ both imply that $y$ is a unit.
-/
def IsUnitCancellative (M : Type*) [Monoid M] : Prop :=
  ∀ x y : M, ¬ IsUnit y → x * y ≠ x ∧ y * x ≠ x

/-- Definitional unfolding of `Monoid.IsUnitCancellative`. -/
lemma isUnitCancellative_def (M : Type*) [Monoid M] :
    IsUnitCancellative M = ∀ x y : M, ¬ IsUnit y → x * y ≠ x ∧ y * x ≠ x := by rfl

/-- Characterization of `PaperLib.Monoid.IsUnitCancellative`. -/
@[grind =] theorem isUnitCancellative_iff {M : Type*} [Monoid M] :
    IsUnitCancellative M ↔ ∀ x y : M, ¬ IsUnit y → x * y ≠ x ∧ y * x ≠ x := Iff.rfl

/-- Every acyclic monoid is unit-cancellative. -/
theorem IsAcyclic.isUnitCancellative {M : Type*} [Monoid M] (h : IsAcyclic M) :
    IsUnitCancellative M := fun x y hy ↦
  ⟨fun hxy ↦ h 1 y x (Or.inr hy) (by rw [one_mul, hxy]),
   fun hyx ↦ h y 1 x (Or.inl hy) (by rw [mul_one, hyx])⟩

/-- In a commutative monoid $M$, unit-cancellativity is equivalent to acyclicity. -/
theorem isUnitCancellative_iff_isAcyclic {M : Type*} [CommMonoid M] :
    IsUnitCancellative M ↔ IsAcyclic M := by
  refine ⟨fun huc u v x huv huxv ↦ ?_, IsAcyclic.isUnitCancellative⟩
  have hnuv : ¬ IsUnit (u * v) := fun hunit ↦
    huv.elim (fun hu ↦ hu (isUnit_of_mul_isUnit_left hunit))
      (fun hv ↦ hv (isUnit_of_mul_isUnit_right hunit))
  refine (huc x (u * v) hnuv).1 ?_
  calc x * (u * v) = u * x * v := by rw [mul_left_comm, mul_assoc]
    _ = x := huxv.symm

/-- Every commutative cancellative monoid is acyclic. -/
theorem isAcyclic_of_isCancelMul {M : Type*} [CommMonoid M] [IsCancelMul M] : IsAcyclic M := by
  refine isUnitCancellative_iff_isAcyclic.mp fun x y hy ↦ ⟨fun hxy ↦ hy ?_, fun hyx ↦ hy ?_⟩
  · have hy1 : y = 1 := mul_left_cancel (hxy.trans (mul_one x).symm); rw [hy1]; exact isUnit_one
  · have hy1 : y = 1 := mul_right_cancel (hyx.trans (one_mul x).symm); rw [hy1]; exact isUnit_one

/-- Every periodic monoid is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_of_isPeriodic {M : Type*} [Monoid M] (h : Semigroup.IsPeriodic M) :
    IsDedekindFiniteMonoid M where
  mul_eq_one_symm {x y} hxy := by
    have hpow : ∀ k : ℕ, x ^ k * y ^ k = 1 := fun k ↦ by
      induction k with
      | zero => rw [pow_zero, pow_zero, mul_one]
      | succ k ih =>
        calc x ^ (k + 1) * y ^ (k + 1) = (x ^ k * x) * (y * y ^ k) := by rw [pow_succ, pow_succ']
          _ = x ^ k * (x * y) * y ^ k := by simp only [mul_assoc]
          _ = 1 := by rw [hxy, mul_one, ih]
    have hper : ∀ z : M, ∃ m r : ℕ+, Semigroup.ppow z m = Semigroup.ppow z (m + r) :=
      (Semigroup.isPeriodic_tfae.out 1 2).mp h
    obtain ⟨m, r, hmr⟩ := hper x
    rw [Semigroup.ppow_eq_pow, Semigroup.ppow_eq_pow, PNat.add_coe, add_comm, pow_add] at hmr
    have hxr : x ^ (r : ℕ) = 1 := by
      calc x ^ (r : ℕ) = x ^ (r : ℕ) * (x ^ (m : ℕ) * y ^ (m : ℕ)) := by rw [hpow, mul_one]
        _ = (x ^ (r : ℕ) * x ^ (m : ℕ)) * y ^ (m : ℕ) := (mul_assoc _ _ _).symm
        _ = x ^ (m : ℕ) * y ^ (m : ℕ) := by rw [← hmr]
        _ = 1 := hpow m
    have hr_split : (r : ℕ) - 1 + 1 = (r : ℕ) := Nat.sub_add_cancel r.pos
    have hxr1 : x ^ ((r : ℕ) - 1) * x = 1 := by rw [← pow_succ, hr_split, hxr]
    have hy_eq : y = x ^ ((r : ℕ) - 1) := by
      calc y = (x ^ ((r : ℕ) - 1) * x) * y := by rw [hxr1, one_mul]
        _ = x ^ ((r : ℕ) - 1) * (x * y) := mul_assoc _ _ _
        _ = x ^ ((r : ℕ) - 1) := by rw [hxy, mul_one]
    rw [hy_eq, hxr1]

/-- A monoid $M$ is periodic as a semigroup if and only if every cyclic submonoid of $M$ is finite.
-/
theorem isPeriodic_iff_forall_finite_submonoid {M : Type*} [Monoid M] :
    Semigroup.IsPeriodic M ↔ ∀ x : M, Finite (Submonoid.closure ({x} : Set M)) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · let T : Submonoid M :=
      { carrier := insert (1 : M) (Subsemigroup.closure ({x} : Set M) : Set M)
        one_mem' := Set.mem_insert 1 _
        mul_mem' := fun {a b} ha hb ↦ by
          rcases Set.mem_insert_iff.mp ha with rfl | ha'
          · rwa [one_mul]
          · rcases Set.mem_insert_iff.mp hb with rfl | hb'
            · rw [mul_one]; exact Set.mem_insert_of_mem 1 ha'
            · exact Set.mem_insert_of_mem 1 (mul_mem ha' hb') }
    have hsub : (Submonoid.closure ({x} : Set M) : Set M) ⊆ (T : Set M) :=
      Submonoid.closure_le.mpr (Set.singleton_subset_iff.mpr
        (Set.mem_insert_of_mem 1 (Subsemigroup.subset_closure rfl)))
    exact (((Set.finite_coe_iff.mp (h x)).insert 1).subset hsub).to_subtype
  · have hsub : (Subsemigroup.closure ({x} : Set M) : Set M) ⊆
        (Submonoid.closure ({x} : Set M) : Set M) :=
      Subsemigroup.closure_le (S := (Submonoid.closure ({x} : Set M)).toSubsemigroup) |>.mpr
        (Set.singleton_subset_iff.mpr (Submonoid.subset_closure rfl))
    exact ((Set.finite_coe_iff.mp (h x)).subset hsub).to_subtype

/-- A submonoid $S \le M$ is *divisor-closed* if every two-sided divisor in $M$ of an element of
$S$ belongs to $S$. -/
def IsDivisorClosed {M : Type*} [Monoid M] (S : Submonoid M) : Prop :=
  ∀ x y : M, x ∈ S → TwoSidedDvd y x → y ∈ S

/-- Definitional unfolding of `Monoid.IsDivisorClosed`. -/
lemma isDivisorClosed_def {M : Type*} [Monoid M] (S : Submonoid M) :
    IsDivisorClosed S = ∀ x y : M, x ∈ S → TwoSidedDvd y x → y ∈ S := by rfl

/-- Characterization of `PaperLib.Monoid.IsDivisorClosed`. -/
@[grind =] theorem isDivisorClosed_iff {M : Type*} [Monoid M] {S : Submonoid M} :
    IsDivisorClosed S ↔ ∀ x y : M, x ∈ S → TwoSidedDvd y x → y ∈ S := Iff.rfl

section DivisorClosedTransfer

variable {M : Type*} [Monoid M] {S : Submonoid M}

/-- Two-sided divisibility in a divisor-closed submonoid $S \le M$ agrees with two-sided
divisibility in $M$. -/
theorem IsDivisorClosed.twoSidedDvd_iff (hS : IsDivisorClosed S) {x y : S} :
    TwoSidedDvd x y ↔ TwoSidedDvd (x : M) (y : M) := by
  refine ⟨TwoSidedDvd.map S.subtype, fun ⟨u, v, huv⟩ ↦ ?_⟩
  have hu : u ∈ S := hS y u y.2 ⟨1, (x : M) * v, by rw [one_mul, ← mul_assoc, huv]⟩
  have hv : v ∈ S := hS y v y.2 ⟨u * (x : M), 1, by rw [mul_one, huv]⟩
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext huv⟩

/-- Two-sided association in a divisor-closed submonoid $S \le M$ agrees with two-sided
association in $M$. -/
theorem IsDivisorClosed.twoSidedAssociated_iff (hS : IsDivisorClosed S) {x y : S} :
    TwoSidedAssociated x y ↔ TwoSidedAssociated (x : M) (y : M) :=
  and_congr hS.twoSidedDvd_iff hS.twoSidedDvd_iff

/-- Proper two-sided divisibility in a divisor-closed submonoid $S \le M$ agrees with proper
two-sided divisibility in $M$. -/
theorem IsDivisorClosed.properTwoSidedDvd_iff (hS : IsDivisorClosed S) {x y : S} :
    ProperTwoSidedDvd x y ↔ ProperTwoSidedDvd (x : M) (y : M) :=
  and_congr hS.twoSidedDvd_iff (not_congr hS.twoSidedDvd_iff)

/-- Unit-divisors in a divisor-closed submonoid $S \le M$ coincide with elements of $S$ that are
unit-divisors in $M$. -/
theorem IsDivisorClosed.isUnitDivisor_iff (hS : IsDivisorClosed S) {x : S} :
    IsUnitDivisor x ↔ IsUnitDivisor (x : M) := hS.twoSidedDvd_iff (y := 1)

/-- Divisibility-irreducibles in a divisor-closed submonoid $S \le M$ coincide with elements of $S$
that are divisibility-irreducible in $M$. -/
theorem IsDivisorClosed.isIrreducibleDiv_iff (hS : IsDivisorClosed S) {a : S} :
    IsIrreducibleDiv a ↔ IsIrreducibleDiv (a : M) := by
  rw [Monoid.isIrreducibleDiv_iff, Monoid.isIrreducibleDiv_iff, hS.isUnitDivisor_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hx hy hpx hpy hxy ↦ ?_,
    fun h x y hx hy hpx hpy hxy ↦ h x y (mt hS.isUnitDivisor_iff.mpr hx)
      (mt hS.isUnitDivisor_iff.mpr hy) (hS.properTwoSidedDvd_iff.mp hpx)
      (hS.properTwoSidedDvd_iff.mp hpy) (congrArg Subtype.val hxy)⟩
  have hxS : x ∈ S := hS a x a.2 hpx.1
  have hyS : y ∈ S := hS a y a.2 hpy.1
  exact h ⟨x, hxS⟩ ⟨y, hyS⟩ (mt hS.isUnitDivisor_iff.mp hx) (mt hS.isUnitDivisor_iff.mp hy)
    (hS.properTwoSidedDvd_iff.mpr hpx) (hS.properTwoSidedDvd_iff.mpr hpy) (Subtype.ext hxy)

/-- Divisibility-atoms in a divisor-closed submonoid $S \le M$ coincide with elements of $S$ that
are divisibility-atoms in $M$. -/
theorem IsDivisorClosed.isAtomDiv_iff (hS : IsDivisorClosed S) {a : S} :
    IsAtomDiv a ↔ IsAtomDiv (a : M) := by
  rw [Monoid.isAtomDiv_iff, Monoid.isAtomDiv_iff, hS.isUnitDivisor_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hx hy hxy ↦ ?_,
    fun h x y hx hy hxy ↦ h x y (mt hS.isUnitDivisor_iff.mpr hx)
      (mt hS.isUnitDivisor_iff.mpr hy) (congrArg Subtype.val hxy)⟩
  have hxS : x ∈ S := hS a x a.2 (hxy ▸ twoSidedDvd_mul_right x y)
  have hyS : y ∈ S := hS a y a.2 (hxy ▸ twoSidedDvd_mul_left x y)
  exact h ⟨x, hxS⟩ ⟨y, hyS⟩ (mt hS.isUnitDivisor_iff.mp hx) (mt hS.isUnitDivisor_iff.mp hy)
    (Subtype.ext hxy)

/-- Divisibility-quarks in a divisor-closed submonoid $S \le M$ coincide with elements of $S$ that
are divisibility-quarks in $M$. -/
theorem IsDivisorClosed.isQuarkDiv_iff (hS : IsDivisorClosed S) {a : S} :
    IsQuarkDiv a ↔ IsQuarkDiv (a : M) := by
  rw [Monoid.isQuarkDiv_iff, Monoid.isQuarkDiv_iff, hS.isUnitDivisor_iff]
  refine and_congr_right fun _ ↦ ⟨fun h b hba ↦ ?_, fun h b hba ↦
    hS.isUnitDivisor_iff.mpr (h b (hS.properTwoSidedDvd_iff.mp hba))⟩
  have hbS : b ∈ S := hS a b a.2 hba.1
  exact hS.isUnitDivisor_iff.mp (h ⟨b, hbS⟩ (hS.properTwoSidedDvd_iff.mpr hba))

end DivisorClosedTransfer

/-- Predicate stating that the non-units of a monoid $M$ are closed under multiplication. -/
def IsNonUnitsSubsemigroup (M : Type*) [Monoid M] : Prop :=
  ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x * y)

/-- Definitional unfolding of `PaperLib.Monoid.IsNonUnitsSubsemigroup`. -/
lemma isNonUnitsSubsemigroup_def (M : Type*) [Monoid M] :
    IsNonUnitsSubsemigroup M = ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x * y) := by rfl

/-- Characterization of `PaperLib.Monoid.IsNonUnitsSubsemigroup`. -/
@[grind =] theorem isNonUnitsSubsemigroup_iff {M : Type*} [Monoid M] :
    IsNonUnitsSubsemigroup M ↔ ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x * y) := Iff.rfl

/-- In any Dedekind-finite monoid $M$, the non-units form a subsemigroup. -/
theorem isNonUnitsSubsemigroup_of_isDedekindFinite {M : Type*} [Monoid M]
    [IsDedekindFiniteMonoid M] : IsNonUnitsSubsemigroup M :=
  fun _ _ hx _ hxy ↦ hx (isUnit_of_mul_isUnit_left hxy)

/-- The subsemigroup of non-units of $M$, constructed from `Monoid.IsNonUnitsSubsemigroup M`. -/
def nonUnitsSubsemigroup (M : Type*) [Monoid M] (h : IsNonUnitsSubsemigroup M) :
    Subsemigroup M where
  carrier := {x : M | ¬ IsUnit x}
  mul_mem' hx hy := h _ _ hx hy

/-- Membership characterization of `Monoid.nonUnitsSubsemigroup`. -/
@[simp, grind =] theorem mem_nonUnitsSubsemigroup {M : Type*} [Monoid M]
    (h : IsNonUnitsSubsemigroup M) {x : M} : x ∈ nonUnitsSubsemigroup M h ↔ ¬ IsUnit x := Iff.rfl

/-- The submonoid of $M$ consisting of $1$ together with all non-units, constructed from
`Monoid.IsNonUnitsSubsemigroup M`. -/
def nonUnitsWithOne (M : Type*) [Monoid M] (h : IsNonUnitsSubsemigroup M) : Submonoid M where
  carrier := {x : M | x = 1 ∨ ¬ IsUnit x}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | ha'
    · rwa [one_mul]
    · rcases hb with rfl | hb'
      · rw [mul_one]; exact Or.inr ha'
      · exact Or.inr (h a b ha' hb')

/-- Membership characterization of `Monoid.nonUnitsWithOne`. -/
@[simp, grind =] theorem mem_nonUnitsWithOne {M : Type*} [Monoid M]
    (h : IsNonUnitsSubsemigroup M) {x : M} :
    x ∈ nonUnitsWithOne M h ↔ x = 1 ∨ ¬ IsUnit x := Iff.rfl

end StructuralPredicates

/-! ### 4. Invariance under `MulEquiv` and `MulOpposite` -/

section MulEquivInvariance

variable {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N)

/-- Multiplicative equivalences preserve and reflect `Monoid.TwoSidedDvd`. -/
@[grind =] theorem twoSidedDvd_map_iff {x y : M} : TwoSidedDvd (e x) (e y) ↔ TwoSidedDvd x y :=
  ⟨fun h ↦ by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        TwoSidedDvd.map e.symm.toMonoidHom h,
    TwoSidedDvd.map e.toMonoidHom⟩

/-- Multiplicative equivalences preserve and reflect `Monoid.TwoSidedAssociated`. -/
@[grind =] theorem twoSidedAssociated_map_iff {x y : M} :
    TwoSidedAssociated (e x) (e y) ↔ TwoSidedAssociated x y :=
  and_congr (twoSidedDvd_map_iff e) (twoSidedDvd_map_iff e)

/-- Multiplicative equivalences preserve and reflect `Monoid.ProperTwoSidedDvd`. -/
@[grind =] theorem properTwoSidedDvd_map_iff {x y : M} :
    ProperTwoSidedDvd (e x) (e y) ↔ ProperTwoSidedDvd x y :=
  and_congr (twoSidedDvd_map_iff e) (not_congr (twoSidedDvd_map_iff e))

/-- Multiplicative equivalences preserve and reflect `Monoid.IsUnitDivisor`. -/
@[grind =] theorem isUnitDivisor_map_iff {x : M} : IsUnitDivisor (e x) ↔ IsUnitDivisor x := by
  rw [isUnitDivisor_iff, isUnitDivisor_iff, ← map_one e, twoSidedDvd_map_iff]

/-- Multiplicative equivalences preserve and reflect `Monoid.IsIrreducibleDiv`. -/
@[grind =] theorem isIrreducibleDiv_map_iff {a : M} :
    IsIrreducibleDiv (e a) ↔ IsIrreducibleDiv a := by
  rw [isIrreducibleDiv_iff, isIrreducibleDiv_iff, isUnitDivisor_map_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [e.surjective.forall, isUnitDivisor_map_iff, properTwoSidedDvd_map_iff, ← map_mul,
    e.injective.ne_iff]

/-- Multiplicative equivalences preserve and reflect `Monoid.IsAtomDiv`. -/
@[grind =] theorem isAtomDiv_map_iff {a : M} : IsAtomDiv (e a) ↔ IsAtomDiv a := by
  rw [isAtomDiv_iff, isAtomDiv_iff, isUnitDivisor_map_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [e.surjective.forall, isUnitDivisor_map_iff, ← map_mul, e.injective.ne_iff]

/-- Multiplicative equivalences preserve and reflect `Monoid.IsQuarkDiv`. -/
@[grind =] theorem isQuarkDiv_map_iff {a : M} : IsQuarkDiv (e a) ↔ IsQuarkDiv a := by
  rw [isQuarkDiv_iff, isQuarkDiv_iff, isUnitDivisor_map_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [e.surjective.forall, properTwoSidedDvd_map_iff, isUnitDivisor_map_iff]
end MulEquivInvariance

section MulEquivCongr

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Multiplicative equivalences preserve `Monoid.IsReduced`. -/
theorem isReduced_congr (e : M ≃* N) : IsReduced M ↔ IsReduced N := by
  rw [isReduced_iff_forall_isUnit, isReduced_iff_forall_isUnit]
  simp only [e.surjective.forall, MulEquiv.isUnit_map, ← map_one e, e.injective.eq_iff]

/-- Multiplicative equivalences preserve `Monoid.IsAcyclic`. -/
theorem isAcyclic_congr (e : M ≃* N) : IsAcyclic M ↔ IsAcyclic N := by
  rw [isAcyclic_iff, isAcyclic_iff]
  simp only [e.surjective.forall, MulEquiv.isUnit_map, ← map_mul, e.injective.ne_iff]

/-- Multiplicative equivalences preserve `Monoid.IsUnitCancellative`. -/
theorem isUnitCancellative_congr (e : M ≃* N) : IsUnitCancellative M ↔ IsUnitCancellative N := by
  rw [isUnitCancellative_iff, isUnitCancellative_iff]
  simp only [e.surjective.forall, MulEquiv.isUnit_map, ← map_mul, e.injective.ne_iff]

end MulEquivCongr

section MulOppositeInvariance

variable {M : Type*} [Monoid M]

/-- Passing to `MulOpposite` preserves `Monoid.TwoSidedDvd`. -/
@[grind =] theorem twoSidedDvd_op_iff {x y : M} :
    TwoSidedDvd (MulOpposite.op x) (MulOpposite.op y) ↔ TwoSidedDvd x y :=
  twoSidedDvd_iff_greenJLE.trans (Semigroup.greenJLE_op_iff.trans twoSidedDvd_iff_greenJLE.symm)

/-- Passing to `MulOpposite` preserves `Monoid.TwoSidedAssociated`. -/
@[grind =] theorem twoSidedAssociated_op_iff {x y : M} :
    TwoSidedAssociated (MulOpposite.op x) (MulOpposite.op y) ↔ TwoSidedAssociated x y :=
  and_congr twoSidedDvd_op_iff twoSidedDvd_op_iff

/-- Passing to `MulOpposite` preserves `Monoid.ProperTwoSidedDvd`. -/
@[grind =] theorem properTwoSidedDvd_op_iff {x y : M} :
    ProperTwoSidedDvd (MulOpposite.op x) (MulOpposite.op y) ↔ ProperTwoSidedDvd x y :=
  and_congr twoSidedDvd_op_iff (not_congr twoSidedDvd_op_iff)

/-- Passing to `MulOpposite` preserves `Monoid.IsUnitDivisor`. -/
@[grind =] theorem isUnitDivisor_op_iff {x : M} :
    IsUnitDivisor (MulOpposite.op x) ↔ IsUnitDivisor x := by
  rw [isUnitDivisor_iff, isUnitDivisor_iff, ← MulOpposite.op_one, twoSidedDvd_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsIrreducibleDiv`. -/
@[grind =] theorem isIrreducibleDiv_op_iff {a : M} :
    IsIrreducibleDiv (MulOpposite.op a) ↔ IsIrreducibleDiv a := by
  rw [isIrreducibleDiv_iff, isIrreducibleDiv_iff, isUnitDivisor_op_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [MulOpposite.op_surjective.forall, isUnitDivisor_op_iff, properTwoSidedDvd_op_iff,
    ← MulOpposite.op_mul, MulOpposite.op_injective.ne_iff]
  exact ⟨fun h x y hx hy hpx hpy ↦ h y x hy hx hpy hpx,
    fun h x y hx hy hpx hpy ↦ h y x hy hx hpy hpx⟩

/-- Passing to `MulOpposite` preserves `Monoid.IsAtomDiv`. -/
@[grind =] theorem isAtomDiv_op_iff {a : M} : IsAtomDiv (MulOpposite.op a) ↔ IsAtomDiv a := by
  rw [isAtomDiv_iff, isAtomDiv_iff, isUnitDivisor_op_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [MulOpposite.op_surjective.forall, isUnitDivisor_op_iff, ← MulOpposite.op_mul,
    MulOpposite.op_injective.ne_iff]
  exact ⟨fun h x y hx hy ↦ h y x hy hx, fun h x y hx hy ↦ h y x hy hx⟩

/-- Passing to `MulOpposite` preserves `Monoid.IsQuarkDiv`. -/
@[grind =] theorem isQuarkDiv_op_iff {a : M} : IsQuarkDiv (MulOpposite.op a) ↔ IsQuarkDiv a := by
  rw [isQuarkDiv_iff, isQuarkDiv_iff, isUnitDivisor_op_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [MulOpposite.op_surjective.forall, properTwoSidedDvd_op_iff, isUnitDivisor_op_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsReduced`. -/
theorem isReduced_op_iff : IsReduced Mᵐᵒᵖ ↔ IsReduced M := by
  rw [isReduced_iff_forall_isUnit, isReduced_iff_forall_isUnit]
  simp only [MulOpposite.op_surjective.forall, isUnit_op, ← MulOpposite.op_one,
    MulOpposite.op_injective.eq_iff]

/-- Passing to `MulOpposite` preserves `Monoid.IsAcyclic`. -/
theorem isAcyclic_op_iff : IsAcyclic Mᵐᵒᵖ ↔ IsAcyclic M := by
  rw [isAcyclic_iff, isAcyclic_iff]
  simp only [MulOpposite.op_surjective.forall, isUnit_op, ← MulOpposite.op_mul,
    MulOpposite.op_injective.ne_iff]
  refine ⟨fun h u v x huv heq ↦ h v u x huv.symm (by simpa only [mul_assoc] using heq),
    fun h u v x huv heq ↦ h v u x huv.symm (by simpa only [mul_assoc] using heq)⟩

/-- Passing to `MulOpposite` preserves `Monoid.IsUnitCancellative`. -/
theorem isUnitCancellative_op_iff : IsUnitCancellative Mᵐᵒᵖ ↔ IsUnitCancellative M := by
  rw [isUnitCancellative_iff, isUnitCancellative_iff]
  simp only [MulOpposite.op_surjective.forall, isUnit_op, ← MulOpposite.op_mul,
    MulOpposite.op_injective.ne_iff]
  exact ⟨fun h x y hy ↦ (h x y hy).symm, fun h x y hy ↦ (h x y hy).symm⟩

end MulOppositeInvariance

/-! ### 5. Concrete Nontrivial Witnesses -/

section ConcreteWitnesses

/-- The nontrivial commutative cancellative monoid `Multiplicative ℕ` is acyclic. -/
theorem isAcyclic_multiplicative_nat : IsAcyclic (Multiplicative ℕ) := isAcyclic_of_isCancelMul

/-- The nontrivial monoid `Multiplicative ℕ` is reduced. -/
theorem isReduced_multiplicative_nat : IsReduced (Multiplicative ℕ) := by
  rw [isReduced_iff_forall_isUnit]
  intro x hx
  obtain ⟨y, hxy⟩ := hx.exists_right_inv
  have hadd : Multiplicative.toAdd x + Multiplicative.toAdd y = 0 := by
    simpa only [toAdd_mul, toAdd_one] using congrArg Multiplicative.toAdd hxy
  rw [← ofAdd_toAdd x, (Nat.add_eq_zero_iff.mp hadd).1, ofAdd_zero]

/-- The element `Multiplicative.ofAdd (1 : ℕ)` is divisibility-irreducible in `Multiplicative ℕ`.
-/
theorem isIrreducibleDiv_multiplicative_nat_one :
    IsIrreducibleDiv (Multiplicative.ofAdd (1 : ℕ)) := by
  refine IsAtomDiv.isIrreducibleDiv ?_
  rw [isAtomDiv_iff_of_isDedekindFinite]
  have hnotunit : ¬ IsUnit (Multiplicative.ofAdd (1 : ℕ)) := fun hu ↦ by
    have h10 : (1 : ℕ) = 0 := by
      simpa only [toAdd_ofAdd, toAdd_one] using
        congrArg Multiplicative.toAdd
          (isReduced_iff_forall_isUnit.mp isReduced_multiplicative_nat _ hu)
    exact Nat.one_ne_zero h10
  refine ⟨hnotunit, fun x y hx hy heq ↦ ?_⟩
  have hx0 : Multiplicative.toAdd x ≠ 0 := fun h0 ↦ hx (by
    rw [← ofAdd_toAdd x, h0, ofAdd_zero]; exact isUnit_one)
  have hy0 : Multiplicative.toAdd y ≠ 0 := fun h0 ↦ hy (by
    rw [← ofAdd_toAdd y, h0, ofAdd_zero]; exact isUnit_one)
  have hsum : (1 : ℕ) = Multiplicative.toAdd x + Multiplicative.toAdd y := by
    simpa only [toAdd_ofAdd, toAdd_mul] using congrArg Multiplicative.toAdd heq
  omega

/-- The nontrivial finite group `Multiplicative (ZMod 2)` is not reduced. -/
theorem not_isReduced_multiplicative_zmod_two : ¬ IsReduced (Multiplicative (ZMod 2)) := by
  rw [isReduced_iff_forall_isUnit]
  intro h
  have h10 : (1 : ZMod 2) = 0 := by
    simpa only [toAdd_ofAdd, toAdd_one] using
      congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd (1 : ZMod 2)) (Group.isUnit _))
  exact one_ne_zero h10

end ConcreteWitnesses

end Monoid

end PaperLib
