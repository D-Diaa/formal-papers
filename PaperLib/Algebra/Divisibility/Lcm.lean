module

public import PaperLib.Algebra.Divisibility.Defs

/-!
# Divisibility, Greatest Common Divisors, and Least Common Multiples in Monoids

This module develops left and right divisibility preorders in multiplicative monoids, their
antisymmetry in cancellative monoids without nontrivial units, subset and binary greatest common
divisors and least common multiples, the conditional least common multiple step, existence and
uniqueness of irreducible fractions, and concrete positive and negative witnesses on the additive
monoid of natural numbers and the numerical submonoid $\{e^n \mid n \neq 1\}$.

## Main declarations

- `Monoid.LeftDvd`, `Monoid.RightDvd`, `Monoid.leftDvd_iff_dvd`, `Monoid.rightDvd_iff_op_dvd`,
  `Monoid.rightDvd_iff_dvd_right`, `Monoid.leftDvd_antisymm`, `Monoid.rightDvd_antisymm`: left and
  right divisibility relations, divisibility bridges, and antisymmetry under cancellation and
  unit-freeness.
- `Monoid.IsLeftGcdSet`, `Monoid.IsRightLcmSet`, `Monoid.IsRightGcdSet`, `Monoid.IsLeftLcmSet`,
  `Monoid.IsLeftGcd`, `Monoid.IsRightLcm`, `Monoid.IsRightGcd`, `Monoid.IsLeftLcm`,
  `Monoid.HasLeftGcd`, `Monoid.HasRightLcm`, `Monoid.HasRightGcd`, `Monoid.HasLeftLcm`,
  `Monoid.leftGcd`, `Monoid.rightLcm`, `Monoid.rightGcd`, `Monoid.leftLcm`: subset and binary
  greatest common divisors and least common multiples, existence predicates, and totalized choice
  functions defaulting to $1$.
- `Monoid.isRightLcm_mul_left_iff`, `Monoid.hasRightLcm_mul_left_iff`,
  `Monoid.isLeftLcm_mul_right_iff`, `Monoid.hasLeftLcm_mul_right_iff`: conditional least common
  multiple step equivalences.
- `Monoid.IsLeftGcd.isLeftGcd_one_of_eq_mul`, `Monoid.IsLeftGcd.eq_denom_of_mul_eq_of_isRightLcm`,
  `Monoid.IsRightGcd.isRightGcd_one_of_eq_mul`,
  `Monoid.IsRightGcd.eq_denom_of_mul_eq_of_isLeftLcm`: existence and uniqueness of irreducible
  left and right fractions.
-/

@[expose] public section

section DivisibilityAndGcdLcm

namespace Monoid

private lemma forall_mem_pair_iff {α : Type*} {P : α → Prop} {x y : α} :
    (∀ a ∈ ({x, y} : Set α), P a) ↔ P x ∧ P y := by simp

variable {M : Type*} [Monoid M]

/-- Left divisibility $y \preccurlyeq x$ in a monoid $M$: $y$ left-divides $x$ if $x = y z$ for
some $z \in M$. -/
def LeftDvd (y x : M) : Prop := ∃ z : M, x = y * z

/-- Unfolding characterization of `LeftDvd`. -/
@[simp, grind =] lemma leftDvd_iff (y x : M) : LeftDvd y x ↔ ∃ z : M, x = y * z := Iff.rfl

/-- Left divisibility $y \preccurlyeq x$ in $M$ coincides with semigroup divisibility $y \mid x$. -/
theorem leftDvd_iff_dvd (y x : M) : LeftDvd y x ↔ y ∣ x := Iff.rfl

/-- Left divisibility in a monoid is reflexive. -/
lemma leftDvd_refl (x : M) : LeftDvd x x := ⟨1, (mul_one x).symm⟩

/-- Left divisibility in a monoid is transitive. -/
lemma leftDvd_trans {x y z : M} (hxy : LeftDvd x y) (hyz : LeftDvd y z) : LeftDvd x z := by
  rcases hxy with ⟨u, rfl⟩; rcases hyz with ⟨v, rfl⟩; exact ⟨u * v, mul_assoc x u v⟩

/-- The identity element $1 \in M$ left-divides every element $x \in M$. -/
lemma one_leftDvd (x : M) : LeftDvd 1 x := ⟨x, (one_mul x).symm⟩

/-- Every element $x \in M$ left-divides any right multiple $x y$. -/
lemma leftDvd_mul_right (x y : M) : LeftDvd x (x * y) := ⟨y, rfl⟩

/-- If $x$ left-divides $y$, then $x$ left-divides $y z$ for any $z \in M$. -/
lemma LeftDvd.mul_right {x y : M} (h : LeftDvd x y) (z : M) : LeftDvd x (y * z) :=
  leftDvd_trans h (leftDvd_mul_right y z)

/-- Left multiplication by $z \in M$ preserves left divisibility. -/
lemma LeftDvd.mul_left {x y : M} (h : LeftDvd x y) (z : M) : LeftDvd (z * x) (z * y) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u, (mul_assoc z x u).symm⟩

/-- In a left-cancellative monoid, $z y \preccurlyeq z x$ holds if and only if
$y \preccurlyeq x$. -/
lemma leftDvd_mul_left_iff [IsLeftCancelMul M] (z y x : M) :
    LeftDvd (z * y) (z * x) ↔ LeftDvd y x := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, mul_left_cancel (a := z) ?_⟩, fun h ↦ h.mul_left z⟩
  rwa [← mul_assoc]

/-- An element $x \in M$ left-divides $1$ if and only if $x$ is a left unit. -/
lemma leftDvd_one_iff_isLeftUnit (x : M) : LeftDvd x 1 ↔ IsLeftUnit x := by
  simp only [leftDvd_iff, isLeftUnit_iff, eq_comm]

/-- In a monoid with no nontrivial unit, $x \preccurlyeq 1$ holds if and only if $x = 1$. -/
lemma leftDvd_one_iff (hM : HasNoNontrivialUnit M) (x : M) : LeftDvd x 1 ↔ x = 1 := by
  rw [leftDvd_one_iff_isLeftUnit, hM.isLeftUnit_iff_eq_one]

/-- Antisymmetry of left divisibility in a left-cancellative monoid with no nontrivial unit. -/
lemma leftDvd_antisymm [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y : M} (hxy : LeftDvd x y) (hyx : LeftDvd y x) : x = y := by
  rcases hxy with ⟨u, rfl⟩; rcases hyx with ⟨v, hv⟩
  have huv : u * v = 1 := mul_left_cancel (a := x) (by rw [← mul_assoc, ← hv, mul_one])
  rw [hM.eq_one_left huv, mul_one]

/-- Left divisibility is preserved by any monoid homomorphism $\varphi : M \to N$. -/
lemma _root_.MonoidHom.map_leftDvd {N : Type*} [Monoid N]
    (φ : M →* N) {y x : M} (h : LeftDvd y x) : LeftDvd (φ y) (φ x) := by
  rcases h with ⟨z, rfl⟩; exact ⟨φ z, map_mul φ y z⟩

/-- Right divisibility $x \succcurlyeq y$ in a monoid $M$: $y$ right-divides $x$ if $x = z y$ for
some $z \in M$. -/
def RightDvd (x y : M) : Prop := ∃ z : M, x = z * y

/-- Unfolding characterization of `RightDvd`. -/
@[simp, grind =] lemma rightDvd_iff (x y : M) : RightDvd x y ↔ ∃ z : M, x = z * y := Iff.rfl

/-- Right divisibility $x \succcurlyeq y$ in $M$ coincides with $y^{\mathrm{op}} \mid
x^{\mathrm{op}}$ in $M^{\mathrm{op}}$. -/
theorem rightDvd_iff_op_dvd (x y : M) : RightDvd x y ↔ MulOpposite.op y ∣ MulOpposite.op x :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨MulOpposite.op z, by rw [hz, MulOpposite.op_mul]⟩,
    fun ⟨z, hz⟩ ↦ ⟨MulOpposite.unop z, by simpa using congrArg MulOpposite.unop hz⟩⟩

/-- Right divisibility $x \succcurlyeq y$ in $M$ coincides with right semigroup divisibility
$y \mid_r x$. -/
theorem rightDvd_iff_dvd_right (x y : M) : RightDvd x y ↔ y ∣ᵣ x := Iff.rfl

/-- Right divisibility in a monoid is reflexive. -/
lemma rightDvd_refl (x : M) : RightDvd x x := ⟨1, (one_mul x).symm⟩

/-- Right divisibility in a monoid is transitive. -/
lemma rightDvd_trans {x y z : M} (hxy : RightDvd x y) (hyz : RightDvd y z) : RightDvd x z := by
  rcases hxy with ⟨u, rfl⟩; rcases hyz with ⟨v, rfl⟩; exact ⟨u * v, (mul_assoc u v z).symm⟩

/-- The identity element $1 \in M$ right-divides every element $x \in M$. -/
lemma rightDvd_one (x : M) : RightDvd x 1 := ⟨x, (mul_one x).symm⟩

/-- Every element $y \in M$ right-divides any left multiple $x y$. -/
lemma rightDvd_mul_left (x y : M) : RightDvd (x * y) y := ⟨x, rfl⟩

/-- If $y$ right-divides $x$, then $y$ right-divides $z x$ for any $z \in M$. -/
lemma RightDvd.mul_left {x y : M} (h : RightDvd x y) (z : M) : RightDvd (z * x) y :=
  rightDvd_trans (rightDvd_mul_left z x) h

/-- Right multiplication by $z \in M$ preserves right divisibility. -/
lemma RightDvd.mul_right {x y : M} (h : RightDvd x y) (z : M) : RightDvd (x * z) (y * z) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u, mul_assoc u y z⟩

/-- In a right-cancellative monoid, $x z \succcurlyeq y z$ holds if and only if
$x \succcurlyeq y$. -/
lemma rightDvd_mul_right_iff [IsRightCancelMul M] (x y z : M) :
    RightDvd (x * z) (y * z) ↔ RightDvd x y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u, mul_right_cancel (b := z) ?_⟩, fun h ↦ h.mul_right z⟩
  rwa [mul_assoc]

/-- An element $x \in M$ right-divides $1$ if and only if $x$ is a right unit. -/
lemma one_rightDvd_iff_isRightUnit (x : M) : RightDvd 1 x ↔ IsRightUnit x := by
  simp only [rightDvd_iff, isRightUnit_iff, eq_comm]

/-- In a monoid with no nontrivial unit, $1 \succcurlyeq x$ holds if and only if $x = 1$. -/
lemma one_rightDvd_iff (hM : HasNoNontrivialUnit M) (x : M) : RightDvd 1 x ↔ x = 1 := by
  rw [one_rightDvd_iff_isRightUnit, hM.isRightUnit_iff_eq_one]

/-- Antisymmetry of right divisibility in a right-cancellative monoid with no nontrivial unit. -/
lemma rightDvd_antisymm [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y : M} (hxy : RightDvd x y) (hyx : RightDvd y x) : x = y := by
  rcases hxy with ⟨u, rfl⟩; rcases hyx with ⟨v, hv⟩
  have hvu : v * u = 1 := mul_right_cancel (b := y) (by rw [mul_assoc, ← hv, one_mul])
  rw [hM.eq_one_right hvu, one_mul]

/-- Right divisibility is preserved by any monoid homomorphism $\varphi : M \to N$. -/
lemma _root_.MonoidHom.map_rightDvd {N : Type*} [Monoid N]
    (φ : M →* N) {x y : M} (h : RightDvd x y) : RightDvd (φ x) (φ y) := by
  rcases h with ⟨z, rfl⟩; exact ⟨φ z, map_mul φ z y⟩

/-- An element $d \in M$ is a left greatest common divisor of a subset $X \subseteq M$ if
$d \preccurlyeq a$ for all $a \in X$ and every common left divisor $z \in M$ of $X$ satisfies
$z \preccurlyeq d$. -/
def IsLeftGcdSet (X : Set M) (d : M) : Prop :=
  (∀ x ∈ X, LeftDvd d x) ∧ ∀ z : M, (∀ x ∈ X, LeftDvd z x) → LeftDvd z d

/-- Unfolding characterization of `IsLeftGcdSet`. -/
@[simp, grind =] lemma isLeftGcdSet_iff (X : Set M) (d : M) :
    IsLeftGcdSet X d ↔ (∀ x ∈ X, LeftDvd d x) ∧ ∀ z : M, (∀ x ∈ X, LeftDvd z x) → LeftDvd z d :=
  Iff.rfl

/-- An element $m \in M$ is a right least common multiple of a subset $X \subseteq M$ if
$a \preccurlyeq m$ for all $a \in X$ and every common right multiple $z \in M$ of $X$ satisfies
$m \preccurlyeq z$. -/
def IsRightLcmSet (X : Set M) (m : M) : Prop :=
  (∀ x ∈ X, LeftDvd x m) ∧ ∀ z : M, (∀ x ∈ X, LeftDvd x z) → LeftDvd m z

/-- Unfolding characterization of `IsRightLcmSet`. -/
@[simp, grind =] lemma isRightLcmSet_iff (X : Set M) (m : M) :
    IsRightLcmSet X m ↔ (∀ x ∈ X, LeftDvd x m) ∧ ∀ z : M, (∀ x ∈ X, LeftDvd x z) → LeftDvd m z :=
  Iff.rfl

/-- An element $d \in M$ is a right greatest common divisor of a subset $X \subseteq M$ if
$a \succcurlyeq d$ for all $a \in X$ and every common right divisor $z \in M$ of $X$ satisfies
$d \succcurlyeq z$. -/
def IsRightGcdSet (X : Set M) (d : M) : Prop :=
  (∀ x ∈ X, RightDvd x d) ∧ ∀ z : M, (∀ x ∈ X, RightDvd x z) → RightDvd d z

/-- Unfolding characterization of `IsRightGcdSet`. -/
@[simp, grind =] lemma isRightGcdSet_iff (X : Set M) (d : M) :
    IsRightGcdSet X d ↔
      (∀ x ∈ X, RightDvd x d) ∧ ∀ z : M, (∀ x ∈ X, RightDvd x z) → RightDvd d z := Iff.rfl

/-- An element $m \in M$ is a left least common multiple of a subset $X \subseteq M$ if
$m \succcurlyeq a$ for all $a \in X$ and every common left multiple $z \in M$ of $X$ satisfies
$z \succcurlyeq m$. -/
def IsLeftLcmSet (X : Set M) (m : M) : Prop :=
  (∀ x ∈ X, RightDvd m x) ∧ ∀ z : M, (∀ x ∈ X, RightDvd z x) → RightDvd z m

/-- Unfolding characterization of `IsLeftLcmSet`. -/
@[simp, grind =] lemma isLeftLcmSet_iff (X : Set M) (m : M) :
    IsLeftLcmSet X m ↔
      (∀ x ∈ X, RightDvd m x) ∧ ∀ z : M, (∀ x ∈ X, RightDvd z x) → RightDvd z m := Iff.rfl

/-- Uniqueness of subset left greatest common divisors in a left-cancellative unit-free monoid. -/
lemma IsLeftGcdSet.unique [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {X : Set M} {d₁ d₂ : M} (h₁ : IsLeftGcdSet X d₁) (h₂ : IsLeftGcdSet X d₂) : d₁ = d₂ :=
  leftDvd_antisymm hM (h₂.2 d₁ h₁.1) (h₁.2 d₂ h₂.1)

/-- Uniqueness of subset right least common multiples in a left-cancellative unit-free monoid. -/
lemma IsRightLcmSet.unique [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {X : Set M} {m₁ m₂ : M} (h₁ : IsRightLcmSet X m₁) (h₂ : IsRightLcmSet X m₂) : m₁ = m₂ :=
  leftDvd_antisymm hM (h₁.2 m₂ h₂.1) (h₂.2 m₁ h₁.1)

/-- Uniqueness of subset right greatest common divisors in a right-cancellative unit-free monoid. -/
lemma IsRightGcdSet.unique [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {X : Set M} {d₁ d₂ : M} (h₁ : IsRightGcdSet X d₁) (h₂ : IsRightGcdSet X d₂) : d₁ = d₂ :=
  rightDvd_antisymm hM (h₁.2 d₂ h₂.1) (h₂.2 d₁ h₁.1)

/-- Uniqueness of subset left least common multiples in a right-cancellative unit-free monoid. -/
lemma IsLeftLcmSet.unique [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {X : Set M} {m₁ m₂ : M} (h₁ : IsLeftLcmSet X m₁) (h₂ : IsLeftLcmSet X m₂) : m₁ = m₂ :=
  rightDvd_antisymm hM (h₂.2 m₁ h₁.1) (h₁.2 m₂ h₂.1)

/-- An element $d \in M$ is a left greatest common divisor of $x, y \in M$ if $d \preccurlyeq x$,
$d \preccurlyeq y$, and $\forall z \in M,\; z \preccurlyeq x \to z \preccurlyeq y \to
z \preccurlyeq d$. -/
def IsLeftGcd (x y d : M) : Prop :=
  LeftDvd d x ∧ LeftDvd d y ∧ ∀ z : M, LeftDvd z x → LeftDvd z y → LeftDvd z d

/-- Unfolding characterization of `IsLeftGcd`. -/
@[simp, grind =] lemma isLeftGcd_iff (x y d : M) :
    IsLeftGcd x y d ↔
      LeftDvd d x ∧ LeftDvd d y ∧ ∀ z : M, LeftDvd z x → LeftDvd z y → LeftDvd z d := Iff.rfl

/-- An element $m \in M$ is a right least common multiple of $x, y \in M$ if $x \preccurlyeq m$,
$y \preccurlyeq m$, and $\forall z \in M,\; x \preccurlyeq z \to y \preccurlyeq z \to
m \preccurlyeq z$. -/
def IsRightLcm (x y m : M) : Prop :=
  LeftDvd x m ∧ LeftDvd y m ∧ ∀ z : M, LeftDvd x z → LeftDvd y z → LeftDvd m z

/-- Unfolding characterization of `IsRightLcm`. -/
@[simp, grind =] lemma isRightLcm_iff (x y m : M) :
    IsRightLcm x y m ↔
      LeftDvd x m ∧ LeftDvd y m ∧ ∀ z : M, LeftDvd x z → LeftDvd y z → LeftDvd m z := Iff.rfl

/-- An element $d \in M$ is a right greatest common divisor of $x, y \in M$ if $x \succcurlyeq d$,
$y \succcurlyeq d$, and $\forall z \in M,\; x \succcurlyeq z \to y \succcurlyeq z \to
d \succcurlyeq z$. -/
def IsRightGcd (x y d : M) : Prop :=
  RightDvd x d ∧ RightDvd y d ∧ ∀ z : M, RightDvd x z → RightDvd y z → RightDvd d z

/-- Unfolding characterization of `IsRightGcd`. -/
@[simp, grind =] lemma isRightGcd_iff (x y d : M) :
    IsRightGcd x y d ↔
      RightDvd x d ∧ RightDvd y d ∧ ∀ z : M, RightDvd x z → RightDvd y z → RightDvd d z := Iff.rfl

/-- An element $m \in M$ is a left least common multiple of $x, y \in M$ if $m \succcurlyeq x$,
$m \succcurlyeq y$, and $\forall z \in M,\; z \succcurlyeq x \to z \succcurlyeq y \to
z \succcurlyeq m$. -/
def IsLeftLcm (x y m : M) : Prop :=
  RightDvd m x ∧ RightDvd m y ∧ ∀ z : M, RightDvd z x → RightDvd z y → RightDvd z m

/-- Unfolding characterization of `IsLeftLcm`. -/
@[simp, grind =] lemma isLeftLcm_iff (x y m : M) :
    IsLeftLcm x y m ↔
      RightDvd m x ∧ RightDvd m y ∧ ∀ z : M, RightDvd z x → RightDvd z y → RightDvd z m := Iff.rfl

/-- Equivalence of subset $\{x, y\}$ and binary left greatest common divisors. -/
lemma isLeftGcdSet_pair_iff (x y d : M) : IsLeftGcdSet {x, y} d ↔ IsLeftGcd x y d := by
  simp only [isLeftGcdSet_iff, isLeftGcd_iff, forall_mem_pair_iff, and_imp, and_assoc]

/-- Equivalence of subset $\{x, y\}$ and binary right least common multiples. -/
lemma isRightLcmSet_pair_iff (x y m : M) : IsRightLcmSet {x, y} m ↔ IsRightLcm x y m := by
  simp only [isRightLcmSet_iff, isRightLcm_iff, forall_mem_pair_iff, and_imp, and_assoc]

/-- Equivalence of subset $\{x, y\}$ and binary right greatest common divisors. -/
lemma isRightGcdSet_pair_iff (x y d : M) : IsRightGcdSet {x, y} d ↔ IsRightGcd x y d := by
  simp only [isRightGcdSet_iff, isRightGcd_iff, forall_mem_pair_iff, and_imp, and_assoc]

/-- Equivalence of subset $\{x, y\}$ and binary left least common multiples. -/
lemma isLeftLcmSet_pair_iff (x y m : M) : IsLeftLcmSet {x, y} m ↔ IsLeftLcm x y m := by
  simp only [isLeftLcmSet_iff, isLeftLcm_iff, forall_mem_pair_iff, and_imp, and_assoc]

/-- Symmetry of the binary left greatest common divisor predicate in its first two arguments. -/
lemma IsLeftGcd.symm {x y d : M} (h : IsLeftGcd x y d) : IsLeftGcd y x d :=
  ⟨h.2.1, h.1, fun z hzx hzy ↦ h.2.2 z hzy hzx⟩

/-- Symmetry of the binary right least common multiple predicate in its first two arguments. -/
lemma IsRightLcm.symm {x y m : M} (h : IsRightLcm x y m) : IsRightLcm y x m :=
  ⟨h.2.1, h.1, fun z hzx hzy ↦ h.2.2 z hzy hzx⟩

/-- Symmetry of the binary right greatest common divisor predicate in its first two arguments. -/
lemma IsRightGcd.symm {x y d : M} (h : IsRightGcd x y d) : IsRightGcd y x d :=
  ⟨h.2.1, h.1, fun z hzx hzy ↦ h.2.2 z hzy hzx⟩

/-- Symmetry of the binary left least common multiple predicate in its first two arguments. -/
lemma IsLeftLcm.symm {x y m : M} (h : IsLeftLcm x y m) : IsLeftLcm y x m :=
  ⟨h.2.1, h.1, fun z hzx hzy ↦ h.2.2 z hzy hzx⟩

/-- Uniqueness of binary left greatest common divisors in a left-cancellative unit-free monoid. -/
lemma IsLeftGcd.unique [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y d₁ d₂ : M} (h₁ : IsLeftGcd x y d₁) (h₂ : IsLeftGcd x y d₂) : d₁ = d₂ :=
  leftDvd_antisymm hM (h₂.2.2 d₁ h₁.1 h₁.2.1) (h₁.2.2 d₂ h₂.1 h₂.2.1)

/-- Uniqueness of binary right least common multiples in a left-cancellative unit-free monoid. -/
lemma IsRightLcm.unique [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y m₁ m₂ : M} (h₁ : IsRightLcm x y m₁) (h₂ : IsRightLcm x y m₂) : m₁ = m₂ :=
  leftDvd_antisymm hM (h₁.2.2 m₂ h₂.1 h₂.2.1) (h₂.2.2 m₁ h₁.1 h₁.2.1)

/-- Uniqueness of binary right greatest common divisors in a right-cancellative unit-free monoid. -/
lemma IsRightGcd.unique [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y d₁ d₂ : M} (h₁ : IsRightGcd x y d₁) (h₂ : IsRightGcd x y d₂) : d₁ = d₂ :=
  rightDvd_antisymm hM (h₁.2.2 d₂ h₂.1 h₂.2.1) (h₂.2.2 d₁ h₁.1 h₁.2.1)

/-- Uniqueness of binary left least common multiples in a right-cancellative unit-free monoid. -/
lemma IsLeftLcm.unique [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y m₁ m₂ : M} (h₁ : IsLeftLcm x y m₁) (h₂ : IsLeftLcm x y m₂) : m₁ = m₂ :=
  rightDvd_antisymm hM (h₂.2.2 m₁ h₁.1 h₁.2.1) (h₁.2.2 m₂ h₂.1 h₂.2.1)

/-- Every element $x \in M$ is a left greatest common divisor of $x$ and $x$. -/
lemma isLeftGcd_self (x : M) : IsLeftGcd x x x := ⟨leftDvd_refl x, leftDvd_refl x, fun _ hx _ ↦ hx⟩

/-- Every element $x \in M$ is a right least common multiple of $x$ and $x$. -/
lemma isRightLcm_self (x : M) : IsRightLcm x x x :=
  ⟨leftDvd_refl x, leftDvd_refl x, fun _ hx _ ↦ hx⟩

/-- Every element $x \in M$ is a right greatest common divisor of $x$ and $x$. -/
lemma isRightGcd_self (x : M) : IsRightGcd x x x :=
  ⟨rightDvd_refl x, rightDvd_refl x, fun _ hx _ ↦ hx⟩

/-- Every element $x \in M$ is a left least common multiple of $x$ and $x$. -/
lemma isLeftLcm_self (x : M) : IsLeftLcm x x x :=
  ⟨rightDvd_refl x, rightDvd_refl x, fun _ hx _ ↦ hx⟩

/-- If $x \preccurlyeq y$, then $x$ is a left greatest common divisor of $x$ and $y$. -/
lemma LeftDvd.isLeftGcd {x y : M} (h : LeftDvd x y) : IsLeftGcd x y x :=
  ⟨leftDvd_refl x, h, fun _ hx _ ↦ hx⟩

/-- If $x \preccurlyeq y$, then $y$ is a right least common multiple of $x$ and $y$. -/
lemma LeftDvd.isRightLcm {x y : M} (h : LeftDvd x y) : IsRightLcm x y y :=
  ⟨h, leftDvd_refl y, fun _ _ hy ↦ hy⟩

/-- If $x \succcurlyeq y$, then $y$ is a right greatest common divisor of $x$ and $y$. -/
lemma RightDvd.isRightGcd {x y : M} (h : RightDvd x y) : IsRightGcd x y y :=
  ⟨h, rightDvd_refl y, fun _ _ hy ↦ hy⟩

/-- If $x \succcurlyeq y$, then $x$ is a left least common multiple of $y$ and $x$. -/
lemma RightDvd.isLeftLcm {x y : M} (h : RightDvd x y) : IsLeftLcm y x x :=
  ⟨h, rightDvd_refl x, fun _ _ hx ↦ hx⟩

/-- Existence of a left greatest common divisor of $x, y \in M$. -/
def HasLeftGcd (x y : M) : Prop := ∃ d : M, IsLeftGcd x y d

/-- Unfolding characterization of `HasLeftGcd`. -/
@[grind =] lemma hasLeftGcd_iff (x y : M) : HasLeftGcd x y ↔ ∃ d : M, IsLeftGcd x y d :=
  Iff.rfl

/-- Existence of a right least common multiple of $x, y \in M$. -/
def HasRightLcm (x y : M) : Prop := ∃ m : M, IsRightLcm x y m

/-- Unfolding characterization of `HasRightLcm`. -/
@[grind =] lemma hasRightLcm_iff (x y : M) : HasRightLcm x y ↔ ∃ m : M, IsRightLcm x y m :=
  Iff.rfl

/-- Existence of a right greatest common divisor of $x, y \in M$. -/
def HasRightGcd (x y : M) : Prop := ∃ d : M, IsRightGcd x y d

/-- Unfolding characterization of `HasRightGcd`. -/
@[grind =] lemma hasRightGcd_iff (x y : M) : HasRightGcd x y ↔ ∃ d : M, IsRightGcd x y d :=
  Iff.rfl

/-- Existence of a left least common multiple of $x, y \in M$. -/
def HasLeftLcm (x y : M) : Prop := ∃ m : M, IsLeftLcm x y m

/-- Unfolding characterization of `HasLeftLcm`. -/
@[grind =] lemma hasLeftLcm_iff (x y : M) : HasLeftLcm x y ↔ ∃ m : M, IsLeftLcm x y m :=
  Iff.rfl

/-- Symmetry of `HasLeftGcd`. -/
lemma HasLeftGcd.symm {x y : M} (h : HasLeftGcd x y) : HasLeftGcd y x :=
  let ⟨d, hd⟩ := h; ⟨d, hd.symm⟩

/-- Symmetry of `HasRightLcm`. -/
lemma HasRightLcm.symm {x y : M} (h : HasRightLcm x y) : HasRightLcm y x :=
  let ⟨m, hm⟩ := h; ⟨m, hm.symm⟩

/-- Symmetry of `HasRightGcd`. -/
lemma HasRightGcd.symm {x y : M} (h : HasRightGcd x y) : HasRightGcd y x :=
  let ⟨d, hd⟩ := h; ⟨d, hd.symm⟩

/-- Symmetry of `HasLeftLcm`. -/
lemma HasLeftLcm.symm {x y : M} (h : HasLeftLcm x y) : HasLeftLcm y x :=
  let ⟨m, hm⟩ := h; ⟨m, hm.symm⟩

/-- Chosen left greatest common divisor $x \wedge_L y$ of $x, y \in M$ when one exists, defaulting
to $1$ otherwise. -/
noncomputable def leftGcd (x y : M) : M := by
  classical exact if h : HasLeftGcd x y then h.choose else 1

/-- Definitional equation for `leftGcd`. -/
lemma leftGcd_def (x y : M) :
    leftGcd x y =
      @dite M (HasLeftGcd x y) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := rfl

/-- Chosen right least common multiple $x \vee_R y$ of $x, y \in M$ when one exists, defaulting to
$1$ otherwise. -/
noncomputable def rightLcm (x y : M) : M := by
  classical exact if h : HasRightLcm x y then h.choose else 1

/-- Definitional equation for `rightLcm`. -/
lemma rightLcm_def (x y : M) :
    rightLcm x y =
      @dite M (HasRightLcm x y) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := rfl

/-- Chosen right greatest common divisor $x \wedge_R y$ of $x, y \in M$ when one exists, defaulting
to $1$ otherwise. -/
noncomputable def rightGcd (x y : M) : M := by
  classical exact if h : HasRightGcd x y then h.choose else 1

/-- Definitional equation for `rightGcd`. -/
lemma rightGcd_def (x y : M) :
    rightGcd x y =
      @dite M (HasRightGcd x y) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := rfl

/-- Chosen left least common multiple $x \vee_L y$ of $x, y \in M$ when one exists, defaulting to
$1$ otherwise. -/
noncomputable def leftLcm (x y : M) : M := by
  classical exact if h : HasLeftLcm x y then h.choose else 1

/-- Definitional equation for `leftLcm`. -/
lemma leftLcm_def (x y : M) :
    leftLcm x y =
      @dite M (HasLeftLcm x y) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := rfl

/-- When $x$ and $y$ have no left greatest common divisor, `leftGcd x y` defaults to $1$. -/
@[simp] lemma leftGcd_of_not_hasLeftGcd {x y : M} (h : ¬ HasLeftGcd x y) : leftGcd x y = 1 := by
  simp only [leftGcd, h, ↓reduceDIte]

/-- When $x$ and $y$ have no right least common multiple, `rightLcm x y` defaults to $1$. -/
@[simp] lemma rightLcm_of_not_hasRightLcm {x y : M} (h : ¬ HasRightLcm x y) : rightLcm x y = 1 := by
  simp only [rightLcm, h, ↓reduceDIte]

/-- When $x$ and $y$ have no right greatest common divisor, `rightGcd x y` defaults to $1$. -/
@[simp] lemma rightGcd_of_not_hasRightGcd {x y : M} (h : ¬ HasRightGcd x y) : rightGcd x y = 1 := by
  simp only [rightGcd, h, ↓reduceDIte]

/-- When $x$ and $y$ have no left least common multiple, `leftLcm x y` defaults to $1$. -/
@[simp] lemma leftLcm_of_not_hasLeftLcm {x y : M} (h : ¬ HasLeftLcm x y) : leftLcm x y = 1 := by
  simp only [leftLcm, h, ↓reduceDIte]

/-- Whenever $x$ and $y$ admit a left greatest common divisor, `leftGcd x y` is one. -/
lemma HasLeftGcd.isLeftGcd_leftGcd {x y : M} (h : HasLeftGcd x y) :
    IsLeftGcd x y (leftGcd x y) := by simp only [leftGcd, h, ↓reduceDIte]; exact h.choose_spec

/-- In a left-cancellative unit-free monoid $M$, if $d$ is a left greatest common divisor of $x$
and $y$, then $x \wedge_L y = d$. -/
theorem IsLeftGcd.leftGcd_eq [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y d : M} (hd : IsLeftGcd x y d) : leftGcd x y = d :=
  (HasLeftGcd.isLeftGcd_leftGcd ⟨d, hd⟩).unique hM hd

/-- Whenever $x$ and $y$ admit a right least common multiple, `rightLcm x y` is one. -/
lemma HasRightLcm.isRightLcm_rightLcm {x y : M} (h : HasRightLcm x y) :
    IsRightLcm x y (rightLcm x y) := by simp only [rightLcm, h, ↓reduceDIte]; exact h.choose_spec

/-- In a left-cancellative unit-free monoid $M$, if $m$ is a right least common multiple of $x$ and
$y$, then $x \vee_R y = m$. -/
lemma IsRightLcm.rightLcm_eq [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y m : M} (hm : IsRightLcm x y m) : rightLcm x y = m :=
  (HasRightLcm.isRightLcm_rightLcm ⟨m, hm⟩).unique hM hm

/-- Whenever $x$ and $y$ admit a right greatest common divisor, `rightGcd x y` is one. -/
lemma HasRightGcd.isRightGcd_rightGcd {x y : M} (h : HasRightGcd x y) :
    IsRightGcd x y (rightGcd x y) := by simp only [rightGcd, h, ↓reduceDIte]; exact h.choose_spec

/-- In a right-cancellative unit-free monoid $M$, if $d$ is a right greatest common divisor of $x$
and $y$, then $x \wedge_R y = d$. -/
theorem IsRightGcd.rightGcd_eq [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y d : M} (hd : IsRightGcd x y d) : rightGcd x y = d :=
  (HasRightGcd.isRightGcd_rightGcd ⟨d, hd⟩).unique hM hd

/-- Whenever $x$ and $y$ admit a left least common multiple, `leftLcm x y` is one. -/
lemma HasLeftLcm.isLeftLcm_leftLcm {x y : M} (h : HasLeftLcm x y) :
    IsLeftLcm x y (leftLcm x y) := by simp only [leftLcm, h, ↓reduceDIte]; exact h.choose_spec

/-- In a right-cancellative unit-free monoid $M$, if $m$ is a left least common multiple of $x$ and
$y$, then $x \vee_L y = m$. -/
lemma IsLeftLcm.leftLcm_eq [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x y m : M} (hm : IsLeftLcm x y m) : leftLcm x y = m :=
  (HasLeftLcm.isLeftLcm_leftLcm ⟨m, hm⟩).unique hM hm

end Monoid

end DivisibilityAndGcdLcm

section CommDivisibility

namespace Monoid

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid $M$, $x \succcurlyeq y$ coincides with $y \preccurlyeq x$. -/
lemma rightDvd_iff_leftDvd (x y : M) : RightDvd x y ↔ LeftDvd y x :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.trans (mul_comm z y)⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.trans (mul_comm y z)⟩⟩

/-- In a commutative monoid $M$, right and left greatest common divisors of $X \subseteq M$
coincide. -/
lemma isRightGcdSet_iff_isLeftGcdSet (X : Set M) (d : M) :
    IsRightGcdSet X d ↔ IsLeftGcdSet X d := by
  simp only [isRightGcdSet_iff, isLeftGcdSet_iff, rightDvd_iff_leftDvd]

/-- In a commutative monoid $M$, left and right least common multiples of $X \subseteq M$
coincide. -/
lemma isLeftLcmSet_iff_isRightLcmSet (X : Set M) (m : M) :
    IsLeftLcmSet X m ↔ IsRightLcmSet X m := by
  simp only [isLeftLcmSet_iff, isRightLcmSet_iff, rightDvd_iff_leftDvd]

/-- In a commutative monoid $M$, right and left greatest common divisors coincide. -/
lemma isRightGcd_iff_isLeftGcd (x y d : M) : IsRightGcd x y d ↔ IsLeftGcd x y d := by
  simp only [isRightGcd_iff, isLeftGcd_iff, rightDvd_iff_leftDvd]

/-- In a commutative monoid $M$, left and right least common multiples coincide. -/
lemma isLeftLcm_iff_isRightLcm (x y m : M) : IsLeftLcm x y m ↔ IsRightLcm x y m := by
  simp only [isLeftLcm_iff, isRightLcm_iff, rightDvd_iff_leftDvd]

/-- In a commutative monoid $M$, existence of right and left greatest common divisors coincides. -/
lemma hasRightGcd_iff_hasLeftGcd (x y : M) : HasRightGcd x y ↔ HasLeftGcd x y :=
  exists_congr (isRightGcd_iff_isLeftGcd x y)

/-- In a commutative monoid $M$, existence of left and right least common multiples coincides. -/
lemma hasLeftLcm_iff_hasRightLcm (x y : M) : HasLeftLcm x y ↔ HasRightLcm x y :=
  exists_congr (isLeftLcm_iff_isRightLcm x y)

/-- In a cancellative commutative unit-free monoid $M$, chosen right and left greatest common
divisors coincide. -/
lemma rightGcd_eq_leftGcd [IsCancelMul M] (hM : HasNoNontrivialUnit M) (x y : M) :
    rightGcd x y = leftGcd x y := by
  by_cases h : HasLeftGcd x y
  · exact ((isRightGcd_iff_isLeftGcd x y _).mpr h.isLeftGcd_leftGcd).rightGcd_eq hM
  · rw [leftGcd_of_not_hasLeftGcd h,
      rightGcd_of_not_hasRightGcd (mt (hasRightGcd_iff_hasLeftGcd x y).mp h)]

/-- In a cancellative commutative unit-free monoid $M$, chosen left and right least common
multiples coincide. -/
lemma leftLcm_eq_rightLcm [IsCancelMul M] (hM : HasNoNontrivialUnit M) (x y : M) :
    leftLcm x y = rightLcm x y := by
  by_cases h : HasRightLcm x y
  · exact ((isLeftLcm_iff_isRightLcm x y _).mpr h.isRightLcm_rightLcm).leftLcm_eq hM
  · rw [rightLcm_of_not_hasRightLcm h,
      leftLcm_of_not_hasLeftLcm (mt (hasLeftLcm_iff_hasRightLcm x y).mp h)]

end Monoid

end CommDivisibility

section ConditionalLcmAndIrreducibleFractions

namespace Monoid

variable {M : Type*} [Monoid M]

/-- Conditional right least common multiple step (forward direction): in a left-cancellative monoid
$M$, if $m_1 = u w'$ is a right least common multiple of $u$ and $w$, and $m_2$ is a right least
common multiple of $v$ and $w'$, then $u m_2$ is a right least common multiple of $u v$ and $w$. -/
lemma IsRightLcm.mul_left [IsLeftCancelMul M] {u v w w' m₁ m₂ : M}
    (h₁ : IsRightLcm u w m₁) (hm₁ : m₁ = u * w') (h₂ : IsRightLcm v w' m₂) :
    IsRightLcm (u * v) w (u * m₂) := by
  refine ⟨h₂.1.mul_left u, leftDvd_trans (hm₁ ▸ h₁.2.1) (h₂.2.1.mul_left u), ?_⟩
  intro z huvz hwz
  have huz : LeftDvd u z := leftDvd_trans (leftDvd_mul_right u v) huvz
  rcases (hm₁ ▸ h₁.2.2 z huz hwz : LeftDvd (u * w') z) with ⟨k, rfl⟩
  rw [mul_assoc] at huvz ⊢
  have hv : LeftDvd v (w' * k) := (leftDvd_mul_left_iff u v (w' * k)).mp huvz
  exact (h₂.2.2 (w' * k) hv (leftDvd_mul_right w' k)).mul_left u

/-- Conditional right least common multiple step equivalence: in a left-cancellative monoid $M$, if
$m_1 = u w'$ is a right least common multiple of $u$ and $w$, then $m \in M$ is a right least
common multiple of $u v$ and $w$ iff $m = u m_2$ for some right least common multiple $m_2$ of $v$
and $w'$. -/
lemma isRightLcm_mul_left_iff [IsLeftCancelMul M] {u v w w' m₁ : M}
    (h₁ : IsRightLcm u w m₁) (hm₁ : m₁ = u * w') (m : M) :
    IsRightLcm (u * v) w m ↔ ∃ m₂ : M, IsRightLcm v w' m₂ ∧ m = u * m₂ := by
  constructor
  · intro hm
    have hum : LeftDvd u m := leftDvd_trans (leftDvd_mul_right u v) hm.1
    rcases (hm₁ ▸ h₁.2.2 m hum hm.2.1 : LeftDvd (u * w') m) with ⟨k, rfl⟩
    refine ⟨w' * k, ⟨?_, leftDvd_mul_right w' k, ?_⟩, mul_assoc u w' k⟩
    · apply (leftDvd_mul_left_iff u v (w' * k)).mp
      rw [← mul_assoc]; exact hm.1
    · intro z hvz hw'z
      apply (leftDvd_mul_left_iff u (w' * k) z).mp
      rw [← mul_assoc]
      exact hm.2.2 (u * z) (hvz.mul_left u) (leftDvd_trans (hm₁ ▸ h₁.2.1) (hw'z.mul_left u))
  · rintro ⟨m₂, hm₂, rfl⟩; exact h₁.mul_left hm₁ hm₂

/-- In a left-cancellative monoid $M$, if $m_1 = u w'$ is a right least common multiple of $u$ and
$w$, then $u v$ and $w$ admit a right least common multiple iff $v$ and $w'$ do. -/
theorem hasRightLcm_mul_left_iff [IsLeftCancelMul M] {u v w w' m₁ : M}
    (h₁ : IsRightLcm u w m₁) (hm₁ : m₁ = u * w') : HasRightLcm (u * v) w ↔ HasRightLcm v w' :=
  ⟨fun ⟨m, hm⟩ ↦ let ⟨m₂, hm₂, _⟩ := (isRightLcm_mul_left_iff h₁ hm₁ m).mp hm; ⟨m₂, hm₂⟩,
    fun ⟨m₂, hm₂⟩ ↦ ⟨u * m₂, h₁.mul_left hm₁ hm₂⟩⟩

/-- Conditional left least common multiple step (forward direction): in a right-cancellative monoid
$M$, if $m_1 = w' u$ is a left least common multiple of $u$ and $w$, and $m_2$ is a left least
common multiple of $v$ and $w'$, then $m_2 u$ is a left least common multiple of $v u$ and $w$. -/
lemma IsLeftLcm.mul_right [IsRightCancelMul M] {u v w w' m₁ m₂ : M}
    (h₁ : IsLeftLcm u w m₁) (hm₁ : m₁ = w' * u) (h₂ : IsLeftLcm v w' m₂) :
    IsLeftLcm (v * u) w (m₂ * u) := by
  refine ⟨h₂.1.mul_right u, rightDvd_trans (h₂.2.1.mul_right u) (hm₁ ▸ h₁.2.1), ?_⟩
  intro z hvuz hwz
  have huz : RightDvd z u := rightDvd_trans hvuz (rightDvd_mul_left v u)
  rcases (hm₁ ▸ h₁.2.2 z huz hwz : RightDvd z (w' * u)) with ⟨k, rfl⟩
  rw [← mul_assoc] at hvuz ⊢
  have hv : RightDvd (k * w') v := (rightDvd_mul_right_iff (k * w') v u).mp hvuz
  exact (h₂.2.2 (k * w') hv (rightDvd_mul_left k w')).mul_right u

/-- Conditional left least common multiple step equivalence: in a right-cancellative monoid $M$, if
$m_1 = w' u$ is a left least common multiple of $u$ and $w$, then $m \in M$ is a left least common
multiple of $v u$ and $w$ iff $m = m_2 u$ for some left least common multiple $m_2$ of $v$ and
$w'$. -/
lemma isLeftLcm_mul_right_iff [IsRightCancelMul M] {u v w w' m₁ : M}
    (h₁ : IsLeftLcm u w m₁) (hm₁ : m₁ = w' * u) (m : M) :
    IsLeftLcm (v * u) w m ↔ ∃ m₂ : M, IsLeftLcm v w' m₂ ∧ m = m₂ * u := by
  constructor
  · intro hm
    have hum : RightDvd m u := rightDvd_trans hm.1 (rightDvd_mul_left v u)
    rcases (hm₁ ▸ h₁.2.2 m hum hm.2.1 : RightDvd m (w' * u)) with ⟨k, rfl⟩
    refine ⟨k * w', ⟨?_, rightDvd_mul_left k w', ?_⟩, (mul_assoc k w' u).symm⟩
    · apply (rightDvd_mul_right_iff (k * w') v u).mp
      rw [mul_assoc]; exact hm.1
    · intro z hvz hw'z
      apply (rightDvd_mul_right_iff z (k * w') u).mp
      rw [mul_assoc]
      exact hm.2.2 (z * u) (hvz.mul_right u) (rightDvd_trans (hw'z.mul_right u) (hm₁ ▸ h₁.2.1))
  · rintro ⟨m₂, hm₂, rfl⟩; exact h₁.mul_right hm₁ hm₂

/-- In a right-cancellative monoid $M$, if $m_1 = w' u$ is a left least common multiple of $u$ and
$w$, then $v u$ and $w$ admit a left least common multiple iff $v$ and $w'$ do. -/
theorem hasLeftLcm_mul_right_iff [IsRightCancelMul M] {u v w w' m₁ : M}
    (h₁ : IsLeftLcm u w m₁) (hm₁ : m₁ = w' * u) : HasLeftLcm (v * u) w ↔ HasLeftLcm v w' :=
  ⟨fun ⟨m, hm⟩ ↦ let ⟨m₂, hm₂, _⟩ := (isLeftLcm_mul_right_iff h₁ hm₁ m).mp hm; ⟨m₂, hm₂⟩,
    fun ⟨m₂, hm₂⟩ ↦ ⟨m₂ * u, h₁.mul_right hm₁ hm₂⟩⟩

/-- Existence of irreducible left fractions: in a left-cancellative monoid $M$, if $d$ is a left
greatest common divisor of $x$ and $y$ with $x = d x'$ and $y = d y'$, then $1$ is a left greatest
common divisor of $x'$ and $y'$. -/
lemma IsLeftGcd.isLeftGcd_one_of_eq_mul [IsLeftCancelMul M] {x y d x' y' : M}
    (hd : IsLeftGcd x y d) (hx : x = d * x') (hy : y = d * y') : IsLeftGcd x' y' 1 := by
  refine ⟨one_leftDvd x', one_leftDvd y', fun z hzx' hzy' ↦ ?_⟩
  have hdzd : LeftDvd (d * z) (d * 1) := by
    rw [mul_one]; exact hd.2.2 (d * z) (hx ▸ hzx'.mul_left d) (hy ▸ hzy'.mul_left d)
  exact (leftDvd_mul_left_iff d z 1).mp hdzd

/-- If $x = d x'$ and $y = d y'$ in $M$, then $\iota(x)^{-1} \iota(y) = \iota(x')^{-1} \iota(y')$
for any homomorphism $\iota : M \to G$ into a group $G$. -/
lemma IsLeftGcd.inv_mul_eq_of_eq_mul {G : Type*} [Group G] (ι : M →* G)
    {x y d x' y' : M} (hx : x = d * x') (hy : y = d * y') : (ι x)⁻¹ * ι y = (ι x')⁻¹ * ι y' := by
  rw [hx, hy, map_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Uniqueness of the common left multiplier for irreducible left fractions in a left-cancellative
unit-free monoid. -/
lemma IsLeftGcd.eq_denom_of_mul_eq_of_isRightLcm [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsLeftGcd x₁ y₁ 1) (h₂ : IsLeftGcd x₂ y₂ 1)
    (hx : u * x₁ = v * x₂) (hy : u * y₁ = v * y₂) (hm : IsRightLcm u v m) : u = v := by
  rcases hm.1 with ⟨a, ha⟩; rcases hm.2.1 with ⟨b, hb⟩
  rcases hm.2.2 (u * x₁) (leftDvd_mul_right u x₁) ⟨x₂, hx⟩ with ⟨z₁, hz₁⟩
  rcases hm.2.2 (u * y₁) (leftDvd_mul_right u y₁) ⟨y₂, hy⟩ with ⟨z₂, hz₂⟩
  have hx₁ : x₁ = a * z₁ := mul_left_cancel (a := u) (by rw [hz₁, ha, mul_assoc])
  have hy₁ : y₁ = a * z₂ := mul_left_cancel (a := u) (by rw [hz₂, ha, mul_assoc])
  have hx₂ : x₂ = b * z₁ := mul_left_cancel (a := v) (by rw [← hx, hz₁, hb, mul_assoc])
  have hy₂ : y₂ = b * z₂ := mul_left_cancel (a := v) (by rw [← hy, hz₂, hb, mul_assoc])
  have ha1 : a = 1 := (leftDvd_one_iff hM a).mp (h₁.2.2 a ⟨z₁, hx₁⟩ ⟨z₂, hy₁⟩)
  have hb1 : b = 1 := (leftDvd_one_iff hM b).mp (h₂.2.2 b ⟨z₁, hx₂⟩ ⟨z₂, hy₂⟩)
  rw [← mul_one u, ← ha1, ← ha, hb, hb1, mul_one]

/-- Uniqueness of the first component for irreducible left fractions in a left-cancellative
unit-free monoid. -/
lemma IsLeftGcd.eq_left_of_mul_eq_of_isRightLcm [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsLeftGcd x₁ y₁ 1) (h₂ : IsLeftGcd x₂ y₂ 1)
    (hx : u * x₁ = v * x₂) (hy : u * y₁ = v * y₂) (hm : IsRightLcm u v m) : x₁ = x₂ := by
  have huv := h₁.eq_denom_of_mul_eq_of_isRightLcm hM h₂ hx hy hm
  subst huv; exact mul_left_cancel hx

/-- Uniqueness of the second component for irreducible left fractions in a left-cancellative
unit-free monoid. -/
lemma IsLeftGcd.eq_right_of_mul_eq_of_isRightLcm [IsLeftCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsLeftGcd x₁ y₁ 1) (h₂ : IsLeftGcd x₂ y₂ 1)
    (hx : u * x₁ = v * x₂) (hy : u * y₁ = v * y₂) (hm : IsRightLcm u v m) : y₁ = y₂ := by
  have huv := h₁.eq_denom_of_mul_eq_of_isRightLcm hM h₂ hx hy hm
  subst huv; exact mul_left_cancel hy

/-- Existence of irreducible right fractions: in a right-cancellative monoid $M$, if $d$ is a right
greatest common divisor of $x$ and $y$ with $x = x' d$ and $y = y' d$, then $1$ is a right greatest
common divisor of $x'$ and $y'$. -/
lemma IsRightGcd.isRightGcd_one_of_eq_mul [IsRightCancelMul M] {x y d x' y' : M}
    (hd : IsRightGcd x y d) (hx : x = x' * d) (hy : y = y' * d) : IsRightGcd x' y' 1 := by
  refine ⟨rightDvd_one x', rightDvd_one y', fun z hzx' hzy' ↦ ?_⟩
  have hdzd : RightDvd (1 * d) (z * d) := by
    rw [one_mul]; exact hd.2.2 (z * d) (hx ▸ hzx'.mul_right d) (hy ▸ hzy'.mul_right d)
  exact (rightDvd_mul_right_iff 1 z d).mp hdzd

/-- If $x = x' d$ and $y = y' d$ in $M$, then $\iota(x) \iota(y)^{-1} = \iota(x') \iota(y')^{-1}$
for any homomorphism $\iota : M \to G$ into a group $G$. -/
lemma IsRightGcd.mul_inv_eq_of_eq_mul {G : Type*} [Group G] (ι : M →* G)
    {x y d x' y' : M} (hx : x = x' * d) (hy : y = y' * d) : ι x * (ι y)⁻¹ = ι x' * (ι y')⁻¹ := by
  rw [hx, hy, map_mul, map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- Uniqueness of the common right multiplier for irreducible right fractions in a
right-cancellative unit-free monoid. -/
lemma IsRightGcd.eq_denom_of_mul_eq_of_isLeftLcm [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsRightGcd x₁ y₁ 1) (h₂ : IsRightGcd x₂ y₂ 1)
    (hx : x₁ * u = x₂ * v) (hy : y₁ * u = y₂ * v) (hm : IsLeftLcm u v m) : u = v := by
  rcases hm.1 with ⟨a, ha⟩; rcases hm.2.1 with ⟨b, hb⟩
  rcases hm.2.2 (x₁ * u) (rightDvd_mul_left x₁ u) ⟨x₂, hx⟩ with ⟨z₁, hz₁⟩
  rcases hm.2.2 (y₁ * u) (rightDvd_mul_left y₁ u) ⟨y₂, hy⟩ with ⟨z₂, hz₂⟩
  have hx₁ : x₁ = z₁ * a := mul_right_cancel (b := u) (by rw [hz₁, ha, ← mul_assoc])
  have hy₁ : y₁ = z₂ * a := mul_right_cancel (b := u) (by rw [hz₂, ha, ← mul_assoc])
  have hx₂ : x₂ = z₁ * b := mul_right_cancel (b := v) (by rw [← hx, hz₁, hb, ← mul_assoc])
  have hy₂ : y₂ = z₂ * b := mul_right_cancel (b := v) (by rw [← hy, hz₂, hb, ← mul_assoc])
  have ha1 : a = 1 := (one_rightDvd_iff hM a).mp (h₁.2.2 a ⟨z₁, hx₁⟩ ⟨z₂, hy₁⟩)
  have hb1 : b = 1 := (one_rightDvd_iff hM b).mp (h₂.2.2 b ⟨z₁, hx₂⟩ ⟨z₂, hy₂⟩)
  rw [← one_mul u, ← ha1, ← ha, hb, hb1, one_mul]

/-- Uniqueness of the first component for irreducible right fractions in a right-cancellative
unit-free monoid. -/
lemma IsRightGcd.eq_left_of_mul_eq_of_isLeftLcm [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsRightGcd x₁ y₁ 1) (h₂ : IsRightGcd x₂ y₂ 1)
    (hx : x₁ * u = x₂ * v) (hy : y₁ * u = y₂ * v) (hm : IsLeftLcm u v m) : x₁ = x₂ := by
  have huv := h₁.eq_denom_of_mul_eq_of_isLeftLcm hM h₂ hx hy hm
  subst huv; exact mul_right_cancel hx

/-- Uniqueness of the second component for irreducible right fractions in a right-cancellative
unit-free monoid. -/
lemma IsRightGcd.eq_right_of_mul_eq_of_isLeftLcm [IsRightCancelMul M] (hM : HasNoNontrivialUnit M)
    {x₁ y₁ x₂ y₂ u v m : M} (h₁ : IsRightGcd x₁ y₁ 1) (h₂ : IsRightGcd x₂ y₂ 1)
    (hx : x₁ * u = x₂ * v) (hy : y₁ * u = y₂ * v) (hm : IsLeftLcm u v m) : y₁ = y₂ := by
  have huv := h₁.eq_denom_of_mul_eq_of_isLeftLcm hM h₂ hx hy hm
  subst huv; exact mul_right_cancel hy

end Monoid

end ConditionalLcmAndIrreducibleFractions

section Examples

namespace Monoid

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^a \preccurlyeq e^b$ holds if and only if $a \le b$. -/
lemma leftDvd_ofAdd_iff {a b : ℕ} :
    LeftDvd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ a ≤ b := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨Multiplicative.ofAdd (b - a), ?_⟩⟩
  · have h1 : b = a + Multiplicative.toAdd z := by simpa using congrArg Multiplicative.toAdd hz
    omega
  · rw [← ofAdd_add, Nat.add_sub_of_le h]

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^a \succcurlyeq e^b$ holds if and only if $b \le a$. -/
lemma rightDvd_ofAdd_iff {a b : ℕ} :
    RightDvd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ b ≤ a :=
  (rightDvd_iff_leftDvd _ _).trans leftDvd_ofAdd_iff

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ left-divides $e^2$. -/
theorem leftDvd_ofAdd_one_two :
    LeftDvd (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ)) :=
  leftDvd_ofAdd_iff.mpr (by omega)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ does not left-divide $e^1$. -/
theorem not_leftDvd_ofAdd_two_one :
    ¬ LeftDvd (Multiplicative.ofAdd (2 : ℕ)) (Multiplicative.ofAdd (1 : ℕ)) := by
  rw [leftDvd_ofAdd_iff]; omega

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ right-divides $e^2$. -/
theorem rightDvd_ofAdd_two_one :
    RightDvd (Multiplicative.ofAdd (2 : ℕ)) (Multiplicative.ofAdd (1 : ℕ)) :=
  rightDvd_ofAdd_iff.mpr (by omega)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ does not right-divide $e^1$. -/
theorem not_rightDvd_ofAdd_one_two :
    ¬ RightDvd (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ)) := by
  rw [rightDvd_ofAdd_iff]; omega

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\min(a, b)}$ is the left greatest common divisor of $e^a$
and $e^b$. -/
theorem isLeftGcd_ofAdd (a b : ℕ) :
    IsLeftGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd (min a b)) := by
  refine ⟨leftDvd_ofAdd_iff.mpr (Nat.min_le_left a b),
    leftDvd_ofAdd_iff.mpr (Nat.min_le_right a b), fun z hza hzb ↦ ?_⟩
  rw [← ofAdd_toAdd z, leftDvd_ofAdd_iff] at hza hzb ⊢; exact le_min hza hzb

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ is not a left greatest common divisor of $e^1$ and
$e^2$. -/
theorem not_isLeftGcd_ofAdd_one_two_two :
    ¬ IsLeftGcd (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ))
      (Multiplicative.ofAdd (2 : ℕ)) :=
  fun h ↦ by have := leftDvd_ofAdd_iff.mp h.1; omega

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\max(a, b)}$ is the right least common multiple of $e^a$
and $e^b$. -/
theorem isRightLcm_ofAdd (a b : ℕ) :
    IsRightLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd (max a b)) := by
  refine ⟨leftDvd_ofAdd_iff.mpr (Nat.le_max_left a b),
    leftDvd_ofAdd_iff.mpr (Nat.le_max_right a b), fun z hxz hyz ↦ ?_⟩
  rw [← ofAdd_toAdd z, leftDvd_ofAdd_iff] at hxz hyz ⊢; exact max_le hxz hyz

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ is not a right least common multiple of $e^1$ and
$e^2$. -/
theorem not_isRightLcm_ofAdd_one_two_one :
    ¬ IsRightLcm (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ))
      (Multiplicative.ofAdd (1 : ℕ)) :=
  fun h ↦ by have := leftDvd_ofAdd_iff.mp h.2.1; omega

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\min(a, b)}$ is the right greatest common divisor of $e^a$
and $e^b$. -/
theorem isRightGcd_ofAdd (a b : ℕ) :
    IsRightGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd (min a b)) :=
  (isRightGcd_iff_isLeftGcd _ _ _).mpr (isLeftGcd_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ is not a right greatest common divisor of $e^1$ and
$e^2$. -/
theorem not_isRightGcd_ofAdd_one_two_two :
    ¬ IsRightGcd (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ))
      (Multiplicative.ofAdd (2 : ℕ)) :=
  mt (isRightGcd_iff_isLeftGcd _ _ _).mp not_isLeftGcd_ofAdd_one_two_two

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\max(a, b)}$ is the left least common multiple of $e^a$ and
$e^b$. -/
theorem isLeftLcm_ofAdd (a b : ℕ) :
    IsLeftLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
      (Multiplicative.ofAdd (max a b)) :=
  (isLeftLcm_iff_isRightLcm _ _ _).mpr (isRightLcm_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ is not a left least common multiple of $e^1$ and $e^2$. -/
theorem not_isLeftLcm_ofAdd_one_two_one :
    ¬ IsLeftLcm (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (2 : ℕ))
      (Multiplicative.ofAdd (1 : ℕ)) :=
  mt (isLeftLcm_iff_isRightLcm _ _ _).mp not_isRightLcm_ofAdd_one_two_one

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\min(a, b)}$ is the left greatest common divisor of
$\{e^a, e^b\}$. -/
theorem isLeftGcdSet_pair_ofAdd (a b : ℕ) :
    IsLeftGcdSet {Multiplicative.ofAdd a, Multiplicative.ofAdd b}
      (Multiplicative.ofAdd (min a b)) :=
  (isLeftGcdSet_pair_iff _ _ _).mpr (isLeftGcd_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ is not a left greatest common divisor of
$\{e^1, e^2\}$. -/
theorem not_isLeftGcdSet_pair_ofAdd_one_two_two :
    ¬ IsLeftGcdSet {Multiplicative.ofAdd (1 : ℕ), Multiplicative.ofAdd (2 : ℕ)}
      (Multiplicative.ofAdd (2 : ℕ)) :=
  mt (isLeftGcdSet_pair_iff _ _ _).mp not_isLeftGcd_ofAdd_one_two_two

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\max(a, b)}$ is the right least common multiple of
$\{e^a, e^b\}$. -/
theorem isRightLcmSet_pair_ofAdd (a b : ℕ) :
    IsRightLcmSet {Multiplicative.ofAdd a, Multiplicative.ofAdd b}
      (Multiplicative.ofAdd (max a b)) :=
  (isRightLcmSet_pair_iff _ _ _).mpr (isRightLcm_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ is not a right least common multiple of
$\{e^1, e^2\}$. -/
theorem not_isRightLcmSet_pair_ofAdd_one_two_one :
    ¬ IsRightLcmSet {Multiplicative.ofAdd (1 : ℕ), Multiplicative.ofAdd (2 : ℕ)}
      (Multiplicative.ofAdd (1 : ℕ)) :=
  mt (isRightLcmSet_pair_iff _ _ _).mp not_isRightLcm_ofAdd_one_two_one

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\min(a, b)}$ is the right greatest common divisor of
$\{e^a, e^b\}$. -/
theorem isRightGcdSet_pair_ofAdd (a b : ℕ) :
    IsRightGcdSet {Multiplicative.ofAdd a, Multiplicative.ofAdd b}
      (Multiplicative.ofAdd (min a b)) :=
  (isRightGcdSet_pair_iff _ _ _).mpr (isRightGcd_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^2$ is not a right greatest common divisor of
$\{e^1, e^2\}$. -/
theorem not_isRightGcdSet_pair_ofAdd_one_two_two :
    ¬ IsRightGcdSet {Multiplicative.ofAdd (1 : ℕ), Multiplicative.ofAdd (2 : ℕ)}
      (Multiplicative.ofAdd (2 : ℕ)) :=
  mt (isRightGcdSet_pair_iff _ _ _).mp not_isRightGcd_ofAdd_one_two_two

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^{\max(a, b)}$ is the left least common multiple of
$\{e^a, e^b\}$. -/
theorem isLeftLcmSet_pair_ofAdd (a b : ℕ) :
    IsLeftLcmSet {Multiplicative.ofAdd a, Multiplicative.ofAdd b}
      (Multiplicative.ofAdd (max a b)) :=
  (isLeftLcmSet_pair_iff _ _ _).mpr (isLeftLcm_ofAdd a b)

/-- In $\mathbb{N}_{\mathrm{add}}$, $e^1$ is not a left least common multiple of $\{e^1, e^2\}$. -/
theorem not_isLeftLcmSet_pair_ofAdd_one_two_one :
    ¬ IsLeftLcmSet {Multiplicative.ofAdd (1 : ℕ), Multiplicative.ofAdd (2 : ℕ)}
      (Multiplicative.ofAdd (1 : ℕ)) :=
  mt (isLeftLcmSet_pair_iff _ _ _).mp not_isLeftLcm_ofAdd_one_two_one

/-- Every pair $(e^a, e^b)$ in $\mathbb{N}_{\mathrm{add}}$ admits a left greatest common divisor. -/
theorem hasLeftGcd_ofAdd (a b : ℕ) :
    HasLeftGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  ⟨Multiplicative.ofAdd (min a b), isLeftGcd_ofAdd a b⟩

/-- Every pair $(e^a, e^b)$ in $\mathbb{N}_{\mathrm{add}}$ admits a right least common multiple. -/
theorem hasRightLcm_ofAdd (a b : ℕ) :
    HasRightLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  ⟨Multiplicative.ofAdd (max a b), isRightLcm_ofAdd a b⟩

/-- Every pair $(e^a, e^b)$ in $\mathbb{N}_{\mathrm{add}}$ admits a right greatest common
divisor. -/
theorem hasRightGcd_ofAdd (a b : ℕ) :
    HasRightGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  ⟨Multiplicative.ofAdd (min a b), isRightGcd_ofAdd a b⟩

/-- Every pair $(e^a, e^b)$ in $\mathbb{N}_{\mathrm{add}}$ admits a left least common multiple. -/
theorem hasLeftLcm_ofAdd (a b : ℕ) :
    HasLeftLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) :=
  ⟨Multiplicative.ofAdd (max a b), isLeftLcm_ofAdd a b⟩

/-- In $\mathbb{N}_{\mathrm{add}}$, the chosen left greatest common divisor of $e^a$ and $e^b$ is
$e^{\min(a, b)}$. -/
@[simp, grind =] lemma leftGcd_ofAdd (a b : ℕ) :
    leftGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (min a b) :=
  (isLeftGcd_ofAdd a b).leftGcd_eq hasNoNontrivialUnit_multiplicative_nat

/-- In $\mathbb{N}_{\mathrm{add}}$, the chosen right least common multiple of $e^a$ and $e^b$ is
$e^{\max(a, b)}$. -/
@[simp, grind =] lemma rightLcm_ofAdd (a b : ℕ) :
    rightLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (max a b) :=
  (isRightLcm_ofAdd a b).rightLcm_eq hasNoNontrivialUnit_multiplicative_nat

/-- In $\mathbb{N}_{\mathrm{add}}$, the chosen right greatest common divisor of $e^a$ and $e^b$ is
$e^{\min(a, b)}$. -/
@[simp, grind =] lemma rightGcd_ofAdd (a b : ℕ) :
    rightGcd (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (min a b) :=
  (isRightGcd_ofAdd a b).rightGcd_eq hasNoNontrivialUnit_multiplicative_nat

/-- In $\mathbb{N}_{\mathrm{add}}$, the chosen left least common multiple of $e^a$ and $e^b$ is
$e^{\max(a, b)}$. -/
@[simp, grind =] lemma leftLcm_ofAdd (a b : ℕ) :
    leftLcm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      Multiplicative.ofAdd (max a b) :=
  (isLeftLcm_ofAdd a b).leftLcm_eq hasNoNontrivialUnit_multiplicative_nat

/-- The numerical submonoid $\{e^n \in \mathbb{N}_{\mathrm{add}} \mid n \neq 1\}$. -/
def numSemigroup : Submonoid (Multiplicative ℕ) where
  carrier := {x : Multiplicative ℕ | Multiplicative.toAdd x ≠ 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred, toAdd_mul] at ha hb ⊢; omega

/-- Definitional equation for the carrier of `numSemigroup`. -/
lemma numSemigroup_def :
    (numSemigroup : Set (Multiplicative ℕ)) =
      {x : Multiplicative ℕ | Multiplicative.toAdd x ≠ 1} := rfl

/-- Membership characterization for `numSemigroup`. -/
@[simp, grind =] lemma mem_numSemigroup {x : Multiplicative ℕ} :
    x ∈ numSemigroup ↔ Multiplicative.toAdd x ≠ 1 := Iff.rfl

/-- In `numSemigroup`, $e^a \preccurlyeq e^b$ holds if and only if $a \le b$ and $b - a \neq 1$. -/
lemma numSemigroup_leftDvd_iff {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    LeftDvd (⟨Multiplicative.ofAdd a, ha⟩ : numSemigroup) ⟨Multiplicative.ofAdd b, hb⟩ ↔
      a ≤ b ∧ b - a ≠ 1 := by
  constructor
  · rintro ⟨⟨z, hz⟩, heq⟩
    have hval : b = a + Multiplicative.toAdd z := by
      simpa using congrArg (Multiplicative.toAdd ∘ Subtype.val) heq
    have hz1 : Multiplicative.toAdd z ≠ 1 := hz
    omega
  · rintro ⟨hle, hdiff⟩
    refine ⟨⟨Multiplicative.ofAdd (b - a), hdiff⟩, Subtype.ext ?_⟩
    simp only [Submonoid.coe_mul, ← ofAdd_add, Nat.add_sub_of_le hle]

/-- In `numSemigroup`, $e^a \succcurlyeq e^b$ holds if and only if $b \le a$ and $a - b \neq 1$. -/
lemma numSemigroup_rightDvd_iff {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    RightDvd (⟨Multiplicative.ofAdd a, ha⟩ : numSemigroup) ⟨Multiplicative.ofAdd b, hb⟩ ↔
      b ≤ a ∧ a - b ≠ 1 :=
  (rightDvd_iff_leftDvd _ _).trans (numSemigroup_leftDvd_iff hb ha)

private lemma numSemigroup_leftDvd_mk (a b : ℕ) (ha : a ≠ 1 := by decide)
    (hb : b ≠ 1 := by decide) (hle : a ≤ b := by decide) (hdiff : b - a ≠ 1 := by decide) :
    LeftDvd (⟨Multiplicative.ofAdd a, ha⟩ : numSemigroup) ⟨Multiplicative.ofAdd b, hb⟩ :=
  (numSemigroup_leftDvd_iff ha hb).mpr ⟨hle, hdiff⟩

/-- In $\{e^n \mid n \neq 1\}$, the elements $e^2$ and $e^3$ do not admit a right least common
multiple. -/
theorem not_hasRightLcm_numSemigroup_two_three :
    ¬ HasRightLcm (⟨Multiplicative.ofAdd 2, by simp⟩ : numSemigroup)
      ⟨Multiplicative.ofAdd 3, by simp⟩ := by
  rintro ⟨⟨m, hm⟩, h2m, h3m, hmin⟩
  have hk : Multiplicative.toAdd m ≠ 1 := hm
  rw [show (⟨m, hm⟩ : numSemigroup) = ⟨Multiplicative.ofAdd (Multiplicative.toAdd m), hk⟩ from
    Subtype.ext (ofAdd_toAdd m).symm] at h2m h3m hmin
  have h2k := (numSemigroup_leftDvd_iff (by decide) hk).mp h2m
  have h3k := (numSemigroup_leftDvd_iff (by decide) hk).mp h3m
  have hk5 := (numSemigroup_leftDvd_iff hk (by decide)).mp
    (hmin _ (numSemigroup_leftDvd_mk 2 5) (numSemigroup_leftDvd_mk 3 5))
  have hk6 := (numSemigroup_leftDvd_iff hk (by decide)).mp
    (hmin _ (numSemigroup_leftDvd_mk 2 6) (numSemigroup_leftDvd_mk 3 6))
  omega

/-- In $\{e^n \mid n \neq 1\}$, the elements $e^2$ and $e^3$ do not admit a left least common
multiple. -/
theorem not_hasLeftLcm_numSemigroup_two_three :
    ¬ HasLeftLcm (⟨Multiplicative.ofAdd 2, by simp⟩ : numSemigroup)
      ⟨Multiplicative.ofAdd 3, by simp⟩ :=
  mt (hasLeftLcm_iff_hasRightLcm _ _).mp not_hasRightLcm_numSemigroup_two_three

/-- In $\{e^n \mid n \neq 1\}$, the elements $e^5$ and $e^6$ do not admit a left greatest common
divisor. -/
theorem not_hasLeftGcd_numSemigroup_five_six :
    ¬ HasLeftGcd (⟨Multiplicative.ofAdd 5, by simp⟩ : numSemigroup)
      ⟨Multiplicative.ofAdd 6, by simp⟩ := by
  rintro ⟨⟨d, hd⟩, hd5, hd6, hmax⟩
  have hk : Multiplicative.toAdd d ≠ 1 := hd
  rw [show (⟨d, hd⟩ : numSemigroup) = ⟨Multiplicative.ofAdd (Multiplicative.toAdd d), hk⟩ from
    Subtype.ext (ofAdd_toAdd d).symm] at hd5 hd6 hmax
  have hk5 := (numSemigroup_leftDvd_iff hk (by decide)).mp hd5
  have hk6 := (numSemigroup_leftDvd_iff hk (by decide)).mp hd6
  have h2k := (numSemigroup_leftDvd_iff (by decide) hk).mp
    (hmax _ (numSemigroup_leftDvd_mk 2 5) (numSemigroup_leftDvd_mk 2 6))
  have h3k := (numSemigroup_leftDvd_iff (by decide) hk).mp
    (hmax _ (numSemigroup_leftDvd_mk 3 5) (numSemigroup_leftDvd_mk 3 6))
  omega

/-- In $\{e^n \mid n \neq 1\}$, the elements $e^5$ and $e^6$ do not admit a right greatest common
divisor. -/
theorem not_hasRightGcd_numSemigroup_five_six :
    ¬ HasRightGcd (⟨Multiplicative.ofAdd 5, by simp⟩ : numSemigroup)
      ⟨Multiplicative.ofAdd 6, by simp⟩ :=
  mt (hasRightGcd_iff_hasLeftGcd _ _).mp not_hasLeftGcd_numSemigroup_five_six

end Monoid

end Examples
