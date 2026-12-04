/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Divisibility.Lcm
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Least Common Multiple-Respecting and Least Common Multiple-Preserving Morphisms

This module develops monoid homomorphisms that respect least common multiples along an indexed
family of elements or preserve least common multiples globally across all pairs of elements, proved
unconditionally under standard Lean axioms. Morphisms preserving right (respectively, left) least
common multiples into a left-cancellative (respectively, right-cancellative) monoid without
nontrivial units reflect left (respectively, right) divisibility and are therefore injective
whenever their unit fiber is trivial. Concrete positive and negative examples are established for
power endomorphisms `powMonoidHom n` on `Multiplicative ℕ` and the product multiplication
homomorphism `mulMonoidHom` on cancellative unit-free commutative monoids.

## Main definitions

- `PaperLib.Monoid.RespectsRightLcm`, `PaperLib.Monoid.RespectsLeftLcm`,
  `PaperLib.Monoid.RespectsLcm`: monoid homomorphisms mapping a family `s : I → M₁` away from `1`
  and reflecting existence of and preserving least common multiples on all pairs `(s α, s β)`.
- `PaperLib.Monoid.PreservesRightLcm`, `PaperLib.Monoid.PreservesLeftLcm`,
  `PaperLib.Monoid.PreservesLcm`: monoid homomorphisms globally reflecting existence of and
  preserving least common multiples on all pairs in `M₁`.

## Main results

- `PaperLib.Monoid.preservesRightLcm_id`, `PaperLib.Monoid.preservesLeftLcm_id`,
  `PaperLib.Monoid.preservesLcm_id`, `PaperLib.Monoid.preservesRightLcm_mulEquiv`,
  `PaperLib.Monoid.preservesLeftLcm_mulEquiv`, `PaperLib.Monoid.preservesLcm_mulEquiv`,
  `PaperLib.Monoid.PreservesRightLcm.comp`, `PaperLib.Monoid.PreservesLeftLcm.comp`,
  `PaperLib.Monoid.PreservesLcm.comp`: closure under identity, multiplicative equivalences, and
  composition.
- `PaperLib.Monoid.PreservesRightLcm.respectsRightLcm`,
  `PaperLib.Monoid.PreservesLeftLcm.respectsLeftLcm`,
  `PaperLib.Monoid.PreservesLcm.respectsLcm`: global preservation implies generator-respecting
  when generators are mapped away from `1`.
- `PaperLib.Monoid.respectsLeftLcm_iff_respectsRightLcm`,
  `PaperLib.Monoid.respectsLcm_iff_respectsRightLcm`,
  `PaperLib.Monoid.respectsLcm_iff_respectsLeftLcm`,
  `PaperLib.Monoid.preservesLeftLcm_iff_preservesRightLcm`,
  `PaperLib.Monoid.preservesLcm_iff_preservesRightLcm`,
  `PaperLib.Monoid.preservesLcm_iff_preservesLeftLcm`: coincidence of left, right, and two-sided
  notions between commutative monoids.
- `PaperLib.Monoid.RespectsRightLcm.rightLcm_eq`,
  `PaperLib.Monoid.PreservesRightLcm.rightLcm_eq`,
  `PaperLib.Monoid.PreservesRightLcm.leftDvd_iff`,
  `PaperLib.Monoid.PreservesRightLcm.injective`,
  `PaperLib.Monoid.RespectsLeftLcm.leftLcm_eq`,
  `PaperLib.Monoid.PreservesLeftLcm.leftLcm_eq`,
  `PaperLib.Monoid.PreservesLeftLcm.rightDvd_iff`,
  `PaperLib.Monoid.PreservesLeftLcm.injective`: commutation with `rightLcm`/`leftLcm`,
  divisibility reflection, and injectivity for morphisms with trivial unit fiber.
- `PaperLib.Monoid.preservesRightLcm_powMonoidHom`,
  `PaperLib.Monoid.preservesLeftLcm_powMonoidHom`, `PaperLib.Monoid.preservesLcm_powMonoidHom`,
  `PaperLib.Monoid.injective_powMonoidHom`, `PaperLib.Monoid.powMonoidHom_ne_id`,
  `PaperLib.Monoid.respectsRightLcm_powMonoidHom_natOneTwoGen`,
  `PaperLib.Monoid.respectsLeftLcm_powMonoidHom_natOneTwoGen`,
  `PaperLib.Monoid.respectsLcm_powMonoidHom_natOneTwoGen`: positive family of LCM-preserving
  endomorphisms `powMonoidHom n` on `Multiplicative ℕ`.
- `PaperLib.Monoid.isRightLcm_prod_one_left_one_right`,
  `PaperLib.Monoid.isLeftLcm_prod_one_left_one_right`,
  `PaperLib.Monoid.isRightLcm_natProdGen_zero_one`,
  `PaperLib.Monoid.not_preservesRightLcm_mulMonoidHom`,
  `PaperLib.Monoid.not_preservesLeftLcm_mulMonoidHom`,
  `PaperLib.Monoid.not_preservesLcm_mulMonoidHom`,
  `PaperLib.Monoid.not_respectsRightLcm_mulMonoidHom_natProdGen`,
  `PaperLib.Monoid.not_respectsLeftLcm_mulMonoidHom_natProdGen`,
  `PaperLib.Monoid.not_respectsLcm_mulMonoidHom_natProdGen`: failure of LCM preservation and
  generator-respecting for `mulMonoidHom : M × M →* M`.

## References

* P. Dehornoy, F. Digne, E. Godelle, D. Krammer, and J. Michel, *Foundations of Garside Theory*,
  EMS Tracts in Mathematics 22, European Mathematical Society, 2015, Chapters II and IV.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Ch. 2–3, ISBN 1-85233-587-4, Zbl 1003.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

monoid homomorphism, least common multiple, divisibility, Garside monoid, injectivity
-/

public section

open _root_.Monoid (HasLeftLcm HasNoNontrivialUnit HasRightLcm IsLeftLcm IsRightLcm LeftDvd
  hasLeftLcm_iff_hasRightLcm hasNoNontrivialUnit_multiplicative_nat hasRightLcm_ofAdd
  isLeftLcm_iff isLeftLcm_iff_isRightLcm isLeftLcm_self isRightLcm_iff isRightLcm_ofAdd
  isRightLcm_self leftDvd_antisymm leftDvd_iff leftDvd_refl leftLcm natOneTwoGen natOneTwoGen_def
  natProdGen natProdGen_one natProdGen_zero rightDvd_antisymm rightDvd_iff rightDvd_refl rightLcm)

namespace PaperLib.Monoid

section LcmMorphisms

variable {I M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ respects right least common multiples with
respect to an indexed family $s : I \to M_1$ if $\varphi(s_\alpha) \neq 1$ for all $\alpha \in I$,
and for all $\alpha, \beta \in I$, $s_\alpha$ and $s_\beta$ admit a right least common multiple in
$M_1$ if and only if $\varphi(s_\alpha)$ and $\varphi(s_\beta)$ admit a right least common multiple
in $M_2$, in which case $\varphi(m)$ is a right least common multiple of $\varphi(s_\alpha)$ and
$\varphi(s_\beta)$ whenever $m$ is a right least common multiple of $s_\alpha$ and $s_\beta$. -/
def RespectsRightLcm (s : I → M₁) (φ : M₁ →* M₂) : Prop :=
  (∀ α : I, φ (s α) ≠ 1) ∧ ∀ α β : I,
    (HasRightLcm (s α) (s β) ↔ HasRightLcm (φ (s α)) (φ (s β))) ∧
      ∀ m : M₁, IsRightLcm (s α) (s β) m → IsRightLcm (φ (s α)) (φ (s β)) (φ m)

/-- Unfolding characterization of `RespectsRightLcm`. -/
theorem respectsRightLcm_iff (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsRightLcm s φ ↔ (∀ α : I, φ (s α) ≠ 1) ∧ ∀ α β : I,
      (HasRightLcm (s α) (s β) ↔ HasRightLcm (φ (s α)) (φ (s β))) ∧
        ∀ m : M₁, IsRightLcm (s α) (s β) m → IsRightLcm (φ (s α)) (φ (s β)) (φ m) := Iff.rfl

/-- Every homomorphism respects right least common multiples on an empty indexing type. -/
@[simp]
theorem respectsRightLcm_of_isEmpty [IsEmpty I] (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsRightLcm s φ :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- A morphism respecting right least common multiples maps every generator away from `1`. -/
lemma RespectsRightLcm.ne_one {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsRightLcm s φ) (α : I) : φ (s α) ≠ 1 :=
  hφ.1 α

/-- A morphism respecting right least common multiples reflects existence of right least common
multiples on generator pairs `(s α, s β)`. -/
lemma RespectsRightLcm.hasRightLcm_iff {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsRightLcm s φ) (α β : I) :
    HasRightLcm (s α) (s β) ↔ HasRightLcm (φ (s α)) (φ (s β)) :=
  (hφ.2 α β).1

/-- A morphism respecting right least common multiples maps any right least common multiple of a
generator pair `(s α, s β)` to a right least common multiple of `(φ (s α), φ (s β))`. -/
lemma RespectsRightLcm.isRightLcm {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsRightLcm s φ) {α β : I} {m : M₁} (hm : IsRightLcm (s α) (s β) m) :
    IsRightLcm (φ (s α)) (φ (s β)) (φ m) :=
  (hφ.2 α β).2 m hm

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ respects left least common multiples with respect
to $s : I \to M_1$ if $\varphi(s_\alpha) \neq 1$ for all $\alpha \in I$, and for all
$\alpha, \beta \in I$, $s_\alpha$ and $s_\beta$ admit a left least common multiple in $M_1$ if and
only if $\varphi(s_\alpha)$ and $\varphi(s_\beta)$ admit a left least common multiple in $M_2$, in
which case $\varphi(m)$ is a left least common multiple of $\varphi(s_\alpha)$ and
$\varphi(s_\beta)$ whenever $m$ is a left least common multiple of $s_\alpha$ and $s_\beta$. -/
def RespectsLeftLcm (s : I → M₁) (φ : M₁ →* M₂) : Prop :=
  (∀ α : I, φ (s α) ≠ 1) ∧ ∀ α β : I,
    (HasLeftLcm (s α) (s β) ↔ HasLeftLcm (φ (s α)) (φ (s β))) ∧
      ∀ m : M₁, IsLeftLcm (s α) (s β) m → IsLeftLcm (φ (s α)) (φ (s β)) (φ m)

/-- Unfolding characterization of `RespectsLeftLcm`. -/
theorem respectsLeftLcm_iff (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLeftLcm s φ ↔ (∀ α : I, φ (s α) ≠ 1) ∧ ∀ α β : I,
      (HasLeftLcm (s α) (s β) ↔ HasLeftLcm (φ (s α)) (φ (s β))) ∧
        ∀ m : M₁, IsLeftLcm (s α) (s β) m → IsLeftLcm (φ (s α)) (φ (s β)) (φ m) := Iff.rfl

/-- Every homomorphism respects left least common multiples on an empty indexing type. -/
@[simp]
theorem respectsLeftLcm_of_isEmpty [IsEmpty I] (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLeftLcm s φ :=
  ⟨isEmptyElim, isEmptyElim⟩

/-- A morphism respecting left least common multiples maps every generator away from `1`. -/
lemma RespectsLeftLcm.ne_one {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsLeftLcm s φ) (α : I) : φ (s α) ≠ 1 :=
  hφ.1 α

/-- A morphism respecting left least common multiples reflects existence of left least common
multiples on generator pairs `(s α, s β)`. -/
lemma RespectsLeftLcm.hasLeftLcm_iff {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsLeftLcm s φ) (α β : I) :
    HasLeftLcm (s α) (s β) ↔ HasLeftLcm (φ (s α)) (φ (s β)) :=
  (hφ.2 α β).1

/-- A morphism respecting left least common multiples maps any left least common multiple of a
generator pair `(s α, s β)` to a left least common multiple of `(φ (s α), φ (s β))`. -/
lemma RespectsLeftLcm.isLeftLcm {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : RespectsLeftLcm s φ) {α β : I} {m : M₁} (hm : IsLeftLcm (s α) (s β) m) :
    IsLeftLcm (φ (s α)) (φ (s β)) (φ m) :=
  (hφ.2 α β).2 m hm

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ respects least common multiples with respect to
$s : I \to M_1$ if it respects both right least common multiples and left least common multiples. -/
def RespectsLcm (s : I → M₁) (φ : M₁ →* M₂) : Prop :=
  RespectsRightLcm s φ ∧ RespectsLeftLcm s φ

/-- Unfolding characterization of `RespectsLcm`. -/
theorem respectsLcm_iff (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLcm s φ ↔ RespectsRightLcm s φ ∧ RespectsLeftLcm s φ := Iff.rfl

/-- Every homomorphism respects least common multiples on an empty indexing type. -/
@[simp]
theorem respectsLcm_of_isEmpty [IsEmpty I] (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLcm s φ :=
  ⟨respectsRightLcm_of_isEmpty s φ, respectsLeftLcm_of_isEmpty s φ⟩

/-- A morphism respecting two-sided least common multiples respects right least common
multiples. -/
lemma RespectsLcm.respectsRightLcm {s : I → M₁} {φ : M₁ →* M₂} (hφ : RespectsLcm s φ) :
    RespectsRightLcm s φ :=
  hφ.1

/-- A morphism respecting two-sided least common multiples respects left least common multiples. -/
lemma RespectsLcm.respectsLeftLcm {s : I → M₁} {φ : M₁ →* M₂} (hφ : RespectsLcm s φ) :
    RespectsLeftLcm s φ :=
  hφ.2

/-- A morphism respecting two-sided least common multiples maps every generator away from `1`. -/
lemma RespectsLcm.ne_one {s : I → M₁} {φ : M₁ →* M₂} (hφ : RespectsLcm s φ) (α : I) :
    φ (s α) ≠ 1 :=
  hφ.1.ne_one α

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ preserves right least common multiples globally
on $M_1$ if for all $x, y \in M_1$, $x$ and $y$ admit a right least common multiple in $M_1$ if and
only if $\varphi(x)$ and $\varphi(y)$ admit a right least common multiple in $M_2$, and
$\varphi(m)$ is a right least common multiple of $\varphi(x)$ and $\varphi(y)$ whenever $m$ is a
right least common multiple of $x$ and $y$. -/
def PreservesRightLcm (φ : M₁ →* M₂) : Prop :=
  ∀ x y : M₁,
    (HasRightLcm x y ↔ HasRightLcm (φ x) (φ y)) ∧
      ∀ m : M₁, IsRightLcm x y m → IsRightLcm (φ x) (φ y) (φ m)

/-- Unfolding characterization of `PreservesRightLcm`. -/
theorem preservesRightLcm_iff (φ : M₁ →* M₂) :
    PreservesRightLcm φ ↔ ∀ x y : M₁,
      (HasRightLcm x y ↔ HasRightLcm (φ x) (φ y)) ∧
        ∀ m : M₁, IsRightLcm x y m → IsRightLcm (φ x) (φ y) (φ m) := Iff.rfl

/-- Every homomorphism out of a subsingleton monoid preserves right least common multiples. -/
@[simp]
theorem preservesRightLcm_of_subsingleton [Subsingleton M₁] (φ : M₁ →* M₂) :
    PreservesRightLcm φ := by
  intro x y
  rw [Subsingleton.elim x 1, Subsingleton.elim y 1, map_one]
  refine ⟨⟨fun _ ↦ ⟨1, isRightLcm_self 1⟩, fun _ ↦ ⟨1, isRightLcm_self 1⟩⟩, fun m _ ↦ ?_⟩
  rw [Subsingleton.elim m 1, map_one]
  exact isRightLcm_self 1

/-- A morphism preserving right least common multiples reflects existence of right least common
multiples on all pairs `(x, y)`. -/
lemma PreservesRightLcm.hasRightLcm_iff {φ : M₁ →* M₂} (hφ : PreservesRightLcm φ) (x y : M₁) :
    HasRightLcm x y ↔ HasRightLcm (φ x) (φ y) :=
  (hφ x y).1

/-- A morphism preserving right least common multiples maps any right least common multiple of
`x` and `y` to a right least common multiple of `φ x` and `φ y`. -/
lemma PreservesRightLcm.isRightLcm {φ : M₁ →* M₂} (hφ : PreservesRightLcm φ) {x y m : M₁}
    (hm : IsRightLcm x y m) : IsRightLcm (φ x) (φ y) (φ m) :=
  (hφ x y).2 m hm

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ preserves left least common multiples globally on
$M_1$ if for all $x, y \in M_1$, $x$ and $y$ admit a left least common multiple in $M_1$ if and
only if $\varphi(x)$ and $\varphi(y)$ admit a left least common multiple in $M_2$, and $\varphi(m)$
is a left least common multiple of $\varphi(x)$ and $\varphi(y)$ whenever $m$ is a left least
common multiple of $x$ and $y$. -/
def PreservesLeftLcm (φ : M₁ →* M₂) : Prop :=
  ∀ x y : M₁,
    (HasLeftLcm x y ↔ HasLeftLcm (φ x) (φ y)) ∧
      ∀ m : M₁, IsLeftLcm x y m → IsLeftLcm (φ x) (φ y) (φ m)

/-- Unfolding characterization of `PreservesLeftLcm`. -/
theorem preservesLeftLcm_iff (φ : M₁ →* M₂) :
    PreservesLeftLcm φ ↔ ∀ x y : M₁,
      (HasLeftLcm x y ↔ HasLeftLcm (φ x) (φ y)) ∧
        ∀ m : M₁, IsLeftLcm x y m → IsLeftLcm (φ x) (φ y) (φ m) := Iff.rfl

/-- Every homomorphism out of a subsingleton monoid preserves left least common multiples. -/
@[simp]
theorem preservesLeftLcm_of_subsingleton [Subsingleton M₁] (φ : M₁ →* M₂) :
    PreservesLeftLcm φ := by
  intro x y
  rw [Subsingleton.elim x 1, Subsingleton.elim y 1, map_one]
  refine ⟨⟨fun _ ↦ ⟨1, isLeftLcm_self 1⟩, fun _ ↦ ⟨1, isLeftLcm_self 1⟩⟩, fun m _ ↦ ?_⟩
  rw [Subsingleton.elim m 1, map_one]
  exact isLeftLcm_self 1

/-- A morphism preserving left least common multiples reflects existence of left least common
multiples on all pairs `(x, y)`. -/
lemma PreservesLeftLcm.hasLeftLcm_iff {φ : M₁ →* M₂} (hφ : PreservesLeftLcm φ) (x y : M₁) :
    HasLeftLcm x y ↔ HasLeftLcm (φ x) (φ y) :=
  (hφ x y).1

/-- A morphism preserving left least common multiples maps any left least common multiple of
`x` and `y` to a left least common multiple of `φ x` and `φ y`. -/
lemma PreservesLeftLcm.isLeftLcm {φ : M₁ →* M₂} (hφ : PreservesLeftLcm φ) {x y m : M₁}
    (hm : IsLeftLcm x y m) : IsLeftLcm (φ x) (φ y) (φ m) :=
  (hφ x y).2 m hm

/-- A monoid homomorphism $\varphi : M_1 \to M_2$ preserves least common multiples globally on
$M_1$ if it preserves both right least common multiples and left least common multiples. -/
def PreservesLcm (φ : M₁ →* M₂) : Prop :=
  PreservesRightLcm φ ∧ PreservesLeftLcm φ

/-- Unfolding characterization of `PreservesLcm`. -/
theorem preservesLcm_iff (φ : M₁ →* M₂) :
    PreservesLcm φ ↔ PreservesRightLcm φ ∧ PreservesLeftLcm φ := Iff.rfl

/-- Every homomorphism out of a subsingleton monoid preserves least common multiples. -/
@[simp]
theorem preservesLcm_of_subsingleton [Subsingleton M₁] (φ : M₁ →* M₂) :
    PreservesLcm φ :=
  ⟨preservesRightLcm_of_subsingleton φ, preservesLeftLcm_of_subsingleton φ⟩

/-- A morphism preserving two-sided least common multiples preserves right least common
multiples. -/
lemma PreservesLcm.preservesRightLcm {φ : M₁ →* M₂} (hφ : PreservesLcm φ) :
    PreservesRightLcm φ :=
  hφ.1

/-- A morphism preserving two-sided least common multiples preserves left least common multiples. -/
lemma PreservesLcm.preservesLeftLcm {φ : M₁ →* M₂} (hφ : PreservesLcm φ) :
    PreservesLeftLcm φ :=
  hφ.2

/-- The identity homomorphism on any monoid $M$ preserves right least common multiples. -/
@[simp]
theorem preservesRightLcm_id (M : Type*) [Monoid M] : PreservesRightLcm (MonoidHom.id M) :=
  fun _ _ ↦ ⟨Iff.rfl, fun _ h ↦ h⟩

/-- The identity homomorphism on any monoid $M$ preserves left least common multiples. -/
@[simp]
theorem preservesLeftLcm_id (M : Type*) [Monoid M] : PreservesLeftLcm (MonoidHom.id M) :=
  fun _ _ ↦ ⟨Iff.rfl, fun _ h ↦ h⟩

/-- The identity homomorphism on any monoid $M$ preserves both right and left least common
multiples. -/
@[simp]
theorem preservesLcm_id (M : Type*) [Monoid M] : PreservesLcm (MonoidHom.id M) :=
  ⟨preservesRightLcm_id M, preservesLeftLcm_id M⟩

private lemma isRightLcm_mulEquiv_iff (e : M₁ ≃* M₂) {x y m : M₁} :
    IsRightLcm (e x) (e y) (e m) ↔ IsRightLcm x y m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := e.symm.toMonoidHom.map_leftDvd h.1
    have hy := e.symm.toMonoidHom.map_leftDvd h.2.1
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hx hy
    refine ⟨hx, hy, fun z hxz hyz ↦ ?_⟩
    have hz := e.symm.toMonoidHom.map_leftDvd
      (h.2.2 (e z) (e.toMonoidHom.map_leftDvd hxz) (e.toMonoidHom.map_leftDvd hyz))
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hz
  · exact ⟨e.toMonoidHom.map_leftDvd h.1, e.toMonoidHom.map_leftDvd h.2.1, fun z hxz hyz ↦ by
      have hz := e.toMonoidHom.map_leftDvd
        (h.2.2 (e.symm z)
          (by simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
            e.symm.toMonoidHom.map_leftDvd hxz)
          (by simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
            e.symm.toMonoidHom.map_leftDvd hyz))
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hz⟩

private lemma isLeftLcm_mulEquiv_iff (e : M₁ ≃* M₂) {x y m : M₁} :
    IsLeftLcm (e x) (e y) (e m) ↔ IsLeftLcm x y m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := e.symm.toMonoidHom.map_rightDvd h.1
    have hy := e.symm.toMonoidHom.map_rightDvd h.2.1
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hx hy
    refine ⟨hx, hy, fun z hzx hzy ↦ ?_⟩
    have hz := e.symm.toMonoidHom.map_rightDvd
      (h.2.2 (e z) (e.toMonoidHom.map_rightDvd hzx) (e.toMonoidHom.map_rightDvd hzy))
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hz
  · exact ⟨e.toMonoidHom.map_rightDvd h.1, e.toMonoidHom.map_rightDvd h.2.1, fun z hzx hzy ↦ by
      have hz := e.toMonoidHom.map_rightDvd
        (h.2.2 (e.symm z)
          (by simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
            e.symm.toMonoidHom.map_rightDvd hzx)
          (by simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
            e.symm.toMonoidHom.map_rightDvd hzy))
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using hz⟩

/-- Every multiplicative equivalence preserves right least common multiples globally. -/
@[simp]
theorem preservesRightLcm_mulEquiv (e : M₁ ≃* M₂) : PreservesRightLcm (e : M₁ →* M₂) := by
  intro x y
  refine ⟨⟨fun ⟨m, hm⟩ ↦ ⟨e m, (isRightLcm_mulEquiv_iff e).mpr hm⟩, fun ⟨m, hm⟩ ↦ ?_⟩,
    fun m hm ↦ (isRightLcm_mulEquiv_iff e).mpr hm⟩
  have hm' : IsRightLcm (e x) (e y) (e (e.symm m)) := by
    rw [MulEquiv.apply_symm_apply]
    exact hm
  exact ⟨e.symm m, (isRightLcm_mulEquiv_iff e).mp hm'⟩

/-- Every multiplicative equivalence preserves left least common multiples globally. -/
@[simp]
theorem preservesLeftLcm_mulEquiv (e : M₁ ≃* M₂) : PreservesLeftLcm (e : M₁ →* M₂) := by
  intro x y
  refine ⟨⟨fun ⟨m, hm⟩ ↦ ⟨e m, (isLeftLcm_mulEquiv_iff e).mpr hm⟩, fun ⟨m, hm⟩ ↦ ?_⟩,
    fun m hm ↦ (isLeftLcm_mulEquiv_iff e).mpr hm⟩
  have hm' : IsLeftLcm (e x) (e y) (e (e.symm m)) := by
    rw [MulEquiv.apply_symm_apply]
    exact hm
  exact ⟨e.symm m, (isLeftLcm_mulEquiv_iff e).mp hm'⟩

/-- Every multiplicative equivalence preserves both right and left least common multiples
globally. -/
@[simp]
theorem preservesLcm_mulEquiv (e : M₁ ≃* M₂) : PreservesLcm (e : M₁ →* M₂) :=
  ⟨preservesRightLcm_mulEquiv e, preservesLeftLcm_mulEquiv e⟩

/-- Composition of monoid homomorphisms preserving right least common multiples preserves right
least common multiples. -/
theorem PreservesRightLcm.comp {ψ : M₂ →* M₃} {φ : M₁ →* M₂}
    (hψ : PreservesRightLcm ψ) (hφ : PreservesRightLcm φ) : PreservesRightLcm (ψ.comp φ) :=
  fun x y ↦ ⟨(hφ.hasRightLcm_iff x y).trans (hψ.hasRightLcm_iff (φ x) (φ y)),
    fun _ hm ↦ hψ.isRightLcm (hφ.isRightLcm hm)⟩

/-- Composition of monoid homomorphisms preserving left least common multiples preserves left least
common multiples. -/
theorem PreservesLeftLcm.comp {ψ : M₂ →* M₃} {φ : M₁ →* M₂}
    (hψ : PreservesLeftLcm ψ) (hφ : PreservesLeftLcm φ) : PreservesLeftLcm (ψ.comp φ) :=
  fun x y ↦ ⟨(hφ.hasLeftLcm_iff x y).trans (hψ.hasLeftLcm_iff (φ x) (φ y)),
    fun _ hm ↦ hψ.isLeftLcm (hφ.isLeftLcm hm)⟩

/-- Composition of monoid homomorphisms preserving least common multiples preserves least common
multiples. -/
theorem PreservesLcm.comp {ψ : M₂ →* M₃} {φ : M₁ →* M₂}
    (hψ : PreservesLcm ψ) (hφ : PreservesLcm φ) : PreservesLcm (ψ.comp φ) :=
  ⟨hψ.preservesRightLcm.comp hφ.preservesRightLcm,
    hψ.preservesLeftLcm.comp hφ.preservesLeftLcm⟩

/-- Any homomorphism preserving all right least common multiples respects right least common
multiples with respect to any family $s$ mapped away from $1$. -/
theorem PreservesRightLcm.respectsRightLcm {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : PreservesRightLcm φ) (hs : ∀ α : I, φ (s α) ≠ 1) : RespectsRightLcm s φ :=
  ⟨hs, fun α β ↦ hφ (s α) (s β)⟩

/-- Any homomorphism preserving all left least common multiples respects left least common
multiples with respect to any family $s$ mapped away from $1$. -/
theorem PreservesLeftLcm.respectsLeftLcm {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : PreservesLeftLcm φ) (hs : ∀ α : I, φ (s α) ≠ 1) : RespectsLeftLcm s φ :=
  ⟨hs, fun α β ↦ hφ (s α) (s β)⟩

/-- Any homomorphism preserving all least common multiples respects least common multiples with
respect to any family $s$ mapped away from $1$. -/
theorem PreservesLcm.respectsLcm {s : I → M₁} {φ : M₁ →* M₂}
    (hφ : PreservesLcm φ) (hs : ∀ α : I, φ (s α) ≠ 1) : RespectsLcm s φ :=
  ⟨hφ.preservesRightLcm.respectsRightLcm hs, hφ.preservesLeftLcm.respectsLeftLcm hs⟩

/-- A homomorphism into a left-cancellative unit-free monoid that respects right least common
multiples along `s` commutes with `rightLcm` on generator pairs admitting a right least common
multiple. -/
theorem RespectsRightLcm.rightLcm_eq [IsLeftCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {s : I → M₁} {φ : M₁ →* M₂} (hφ : RespectsRightLcm s φ) {α β : I}
    (hαβ : HasRightLcm (s α) (s β)) :
    φ (rightLcm (s α) (s β)) = rightLcm (φ (s α)) (φ (s β)) :=
  (hφ.isRightLcm hαβ.isRightLcm_rightLcm).rightLcm_eq hM₂ |>.symm

/-- A homomorphism into a left-cancellative unit-free monoid that preserves right least common
multiples commutes with $x \vee_R y$ on pairs admitting a right least common multiple. -/
theorem PreservesRightLcm.rightLcm_eq [IsLeftCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesRightLcm φ) {x y : M₁} (hxy : HasRightLcm x y) :
    φ (rightLcm x y) = rightLcm (φ x) (φ y) :=
  (hφ.isRightLcm hxy.isRightLcm_rightLcm).rightLcm_eq hM₂ |>.symm

/-- Left divisibility reflection: if $M_2$ is left cancellative with no nontrivial unit,
$\varphi : M_1 \to M_2$ preserves right least common multiples, and $\varphi(z) = 1 \implies z = 1$
for all $z \in M_1$, then $\varphi(x) \preccurlyeq \varphi(y) \iff x \preccurlyeq y$ for all
$x, y \in M_1$. -/
theorem PreservesRightLcm.leftDvd_iff [IsLeftCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesRightLcm φ)
    (h_triv : ∀ z : M₁, φ z = 1 → z = 1) (x y : M₁) : LeftDvd (φ x) (φ y) ↔ LeftDvd x y := by
  refine ⟨fun h_dvd ↦ ?_, φ.map_leftDvd⟩
  have h_lcm₂ : IsRightLcm (φ x) (φ y) (φ y) := h_dvd.isRightLcm
  have h_has₁ : HasRightLcm x y := (hφ.hasRightLcm_iff x y).mpr ⟨φ y, h_lcm₂⟩
  rcases (_root_.Monoid.hasRightLcm_iff x y).mp h_has₁ with ⟨m, hm⟩
  have heq : φ m = φ y := (hφ.isRightLcm hm).unique hM₂ h_lcm₂
  rcases (_root_.Monoid.leftDvd_iff y m).mp ((isRightLcm_iff x y m).mp hm).2.1 with ⟨z, rfl⟩
  have hφz : φ z = 1 := mul_left_cancel (a := φ y) (by rw [← map_mul, heq, mul_one])
  rw [h_triv z hφz, mul_one] at hm
  exact ((isRightLcm_iff x y y).mp hm).1

/-- Injectivity of morphisms preserving right least common multiples: if $M_1$ and $M_2$ are left
cancellative with no nontrivial units, $\varphi : M_1 \to M_2$ preserves right least common
multiples, and $\varphi(z) = 1 \implies z = 1$ for all $z \in M_1$, then $\varphi$ is injective. -/
theorem PreservesRightLcm.injective [IsLeftCancelMul M₁] [IsLeftCancelMul M₂]
    (hM₁ : HasNoNontrivialUnit M₁) (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesRightLcm φ)
    (h_triv : ∀ z : M₁, φ z = 1 → z = 1) : Function.Injective φ := by
  intro x y hxy
  have h₁ : LeftDvd x y := (hφ.leftDvd_iff hM₂ h_triv x y).mp (hxy ▸ leftDvd_refl (φ x))
  have h₂ : LeftDvd y x := (hφ.leftDvd_iff hM₂ h_triv y x).mp (hxy ▸ leftDvd_refl (φ x))
  exact leftDvd_antisymm hM₁ h₁ h₂

/-- A homomorphism into a right-cancellative unit-free monoid that respects left least common
multiples along `s` commutes with `leftLcm` on generator pairs admitting a left least common
multiple. -/
theorem RespectsLeftLcm.leftLcm_eq [IsRightCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {s : I → M₁} {φ : M₁ →* M₂} (hφ : RespectsLeftLcm s φ) {α β : I}
    (hαβ : HasLeftLcm (s α) (s β)) :
    φ (leftLcm (s α) (s β)) = leftLcm (φ (s α)) (φ (s β)) :=
  (hφ.isLeftLcm hαβ.isLeftLcm_leftLcm).leftLcm_eq hM₂ |>.symm

/-- A homomorphism into a right-cancellative unit-free monoid that preserves left least common
multiples commutes with $x \vee_L y$ on pairs admitting a left least common multiple. -/
theorem PreservesLeftLcm.leftLcm_eq [IsRightCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesLeftLcm φ) {x y : M₁} (hxy : HasLeftLcm x y) :
    φ (leftLcm x y) = leftLcm (φ x) (φ y) :=
  (hφ.isLeftLcm hxy.isLeftLcm_leftLcm).leftLcm_eq hM₂ |>.symm

/-- Right divisibility reflection: if $M_2$ is right cancellative with no nontrivial unit,
$\varphi : M_1 \to M_2$ preserves left least common multiples, and $\varphi(z) = 1 \implies z = 1$
for all $z \in M_1$, then $\varphi(x) \succcurlyeq \varphi(y) \iff x \succcurlyeq y$ for all
$x, y \in M_1$. -/
theorem PreservesLeftLcm.rightDvd_iff [IsRightCancelMul M₂] (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesLeftLcm φ)
    (h_triv : ∀ z : M₁, φ z = 1 → z = 1) (x y : M₁) :
    _root_.Monoid.RightDvd (φ x) (φ y) ↔ _root_.Monoid.RightDvd x y := by
  refine ⟨fun h_dvd ↦ ?_, φ.map_rightDvd⟩
  have h_lcm₂ : IsLeftLcm (φ y) (φ x) (φ x) := h_dvd.isLeftLcm
  have h_has₁ : HasLeftLcm y x := (hφ.hasLeftLcm_iff y x).mpr ⟨φ x, h_lcm₂⟩
  rcases (_root_.Monoid.hasLeftLcm_iff y x).mp h_has₁ with ⟨m, hm⟩
  have heq : φ m = φ x := (hφ.isLeftLcm hm).unique hM₂ h_lcm₂
  rcases (_root_.Monoid.rightDvd_iff m x).mp ((isLeftLcm_iff y x m).mp hm).2.1 with ⟨z, rfl⟩
  have hφz : φ z = 1 := mul_right_cancel (b := φ x) (by rw [← map_mul, heq, one_mul])
  rw [h_triv z hφz, one_mul] at hm
  exact ((isLeftLcm_iff y x x).mp hm).1

/-- Injectivity of morphisms preserving left least common multiples: if $M_1$ and $M_2$ are right
cancellative with no nontrivial units, $\varphi : M_1 \to M_2$ preserves left least common
multiples, and $\varphi(z) = 1 \implies z = 1$ for all $z \in M_1$, then $\varphi$ is injective. -/
theorem PreservesLeftLcm.injective [IsRightCancelMul M₁] [IsRightCancelMul M₂]
    (hM₁ : HasNoNontrivialUnit M₁) (hM₂ : HasNoNontrivialUnit M₂)
    {φ : M₁ →* M₂} (hφ : PreservesLeftLcm φ)
    (h_triv : ∀ z : M₁, φ z = 1 → z = 1) : Function.Injective φ := by
  intro x y hxy
  have h₁ : _root_.Monoid.RightDvd x y :=
    (hφ.rightDvd_iff hM₂ h_triv x y).mp (hxy ▸ rightDvd_refl (φ x))
  have h₂ : _root_.Monoid.RightDvd y x :=
    (hφ.rightDvd_iff hM₂ h_triv y x).mp (hxy ▸ rightDvd_refl (φ x))
  exact rightDvd_antisymm hM₁ h₁ h₂

end LcmMorphisms

section CommLcmMorphisms

variable {I M₁ M₂ : Type*} [CommMonoid M₁] [CommMonoid M₂]

/-- Between commutative monoids, respecting left and right least common multiples coincide. -/
theorem respectsLeftLcm_iff_respectsRightLcm (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLeftLcm s φ ↔ RespectsRightLcm s φ := by
  simp only [respectsLeftLcm_iff, respectsRightLcm_iff, hasLeftLcm_iff_hasRightLcm,
    isLeftLcm_iff_isRightLcm]

/-- Between commutative monoids, respecting least common multiples is equivalent to respecting
right least common multiples. -/
theorem respectsLcm_iff_respectsRightLcm (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLcm s φ ↔ RespectsRightLcm s φ := by
  rw [respectsLcm_iff, respectsLeftLcm_iff_respectsRightLcm, and_self]

/-- Between commutative monoids, respecting least common multiples is equivalent to respecting left
least common multiples. -/
theorem respectsLcm_iff_respectsLeftLcm (s : I → M₁) (φ : M₁ →* M₂) :
    RespectsLcm s φ ↔ RespectsLeftLcm s φ := by
  rw [respectsLcm_iff_respectsRightLcm, respectsLeftLcm_iff_respectsRightLcm]

/-- Between commutative monoids, preserving left and right least common multiples coincide. -/
theorem preservesLeftLcm_iff_preservesRightLcm (φ : M₁ →* M₂) :
    PreservesLeftLcm φ ↔ PreservesRightLcm φ := by
  simp only [preservesLeftLcm_iff, preservesRightLcm_iff, hasLeftLcm_iff_hasRightLcm,
    isLeftLcm_iff_isRightLcm]

/-- Between commutative monoids, preserving least common multiples is equivalent to preserving
right least common multiples. -/
theorem preservesLcm_iff_preservesRightLcm (φ : M₁ →* M₂) :
    PreservesLcm φ ↔ PreservesRightLcm φ := by
  rw [preservesLcm_iff, preservesLeftLcm_iff_preservesRightLcm, and_self]

/-- Between commutative monoids, preserving least common multiples is equivalent to preserving left
least common multiples. -/
theorem preservesLcm_iff_preservesLeftLcm (φ : M₁ →* M₂) :
    PreservesLcm φ ↔ PreservesLeftLcm φ := by
  rw [preservesLcm_iff_preservesRightLcm, preservesLeftLcm_iff_preservesRightLcm]

end CommLcmMorphisms

section Examples

private lemma powMonoidHom_ofAdd (n k : ℕ) :
    powMonoidHom (α := Multiplicative ℕ) n (Multiplicative.ofAdd k) =
      Multiplicative.ofAdd (n * k) := by
  rw [powMonoidHom_apply, ← ofAdd_nsmul, Nat.nsmul_eq_mul]

/-- For every `n ≠ 1`, the `n`-th power endomorphism on `Multiplicative ℕ` is distinct from the
identity homomorphism. -/
theorem powMonoidHom_ne_id {n : ℕ} (hn : n ≠ 1) :
    powMonoidHom (α := Multiplicative ℕ) n ≠ MonoidHom.id (Multiplicative ℕ) := by
  intro h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  rw [powMonoidHom_ofAdd, mul_one, MonoidHom.id_apply] at h1
  exact hn (Multiplicative.ofAdd.injective h1)

/-- For every `n : ℕ`, the `n`-th power endomorphism on `Multiplicative ℕ` preserves right least
common multiples globally. -/
theorem preservesRightLcm_powMonoidHom (n : ℕ) :
    PreservesRightLcm (powMonoidHom (α := Multiplicative ℕ) n) := by
  intro x y
  rw [← ofAdd_toAdd x, ← ofAdd_toAdd y]
  refine ⟨⟨fun _ ↦ hasRightLcm_ofAdd _ _, fun _ ↦ hasRightLcm_ofAdd _ _⟩, fun m hm ↦ ?_⟩
  have hm_eq : m = Multiplicative.ofAdd (max (Multiplicative.toAdd x) (Multiplicative.toAdd y)) :=
    hm.unique hasNoNontrivialUnit_multiplicative_nat (isRightLcm_ofAdd _ _)
  rw [hm_eq, powMonoidHom_ofAdd, powMonoidHom_ofAdd, powMonoidHom_ofAdd, ← Nat.mul_max_mul_left]
  exact isRightLcm_ofAdd _ _

/-- For every `n : ℕ`, the `n`-th power endomorphism on `Multiplicative ℕ` preserves left least
common multiples globally. -/
theorem preservesLeftLcm_powMonoidHom (n : ℕ) :
    PreservesLeftLcm (powMonoidHom (α := Multiplicative ℕ) n) :=
  (preservesLeftLcm_iff_preservesRightLcm _).mpr (preservesRightLcm_powMonoidHom n)

/-- For every `n : ℕ`, the `n`-th power endomorphism on `Multiplicative ℕ` preserves both right and
left least common multiples globally. -/
theorem preservesLcm_powMonoidHom (n : ℕ) :
    PreservesLcm (powMonoidHom (α := Multiplicative ℕ) n) :=
  ⟨preservesRightLcm_powMonoidHom n, preservesLeftLcm_powMonoidHom n⟩

/-- For every `n ≠ 0`, the `n`-th power endomorphism on `Multiplicative ℕ` is injective. -/
theorem injective_powMonoidHom {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (powMonoidHom (α := Multiplicative ℕ) n) :=
  (preservesRightLcm_powMonoidHom n).injective hasNoNontrivialUnit_multiplicative_nat
    hasNoNontrivialUnit_multiplicative_nat fun z hz ↦ by
      rw [← ofAdd_toAdd z, powMonoidHom_ofAdd, ← ofAdd_zero] at hz
      have hmul : n * Multiplicative.toAdd z = 0 := Multiplicative.ofAdd.injective hz
      have hz0 : Multiplicative.toAdd z = 0 := (Nat.mul_eq_zero.mp hmul).resolve_left hn
      rw [← ofAdd_toAdd z, hz0, ofAdd_zero]

/-- For every `n ≠ 0`, the `n`-th power endomorphism on `Multiplicative ℕ` respects right least
common multiples with respect to the two-element family `0 ↦ e¹`, `1 ↦ e²`. -/
theorem respectsRightLcm_powMonoidHom_natOneTwoGen {n : ℕ} (hn : n ≠ 0) :
    RespectsRightLcm natOneTwoGen (powMonoidHom (α := Multiplicative ℕ) n) :=
  (preservesRightLcm_powMonoidHom n).respectsRightLcm fun i ↦ by
    rw [natOneTwoGen_def]
    split_ifs
    · rw [powMonoidHom_ofAdd, mul_one, ← ofAdd_zero, ne_eq, Multiplicative.ofAdd.injective.eq_iff]
      exact hn
    · rw [powMonoidHom_ofAdd, ← ofAdd_zero, ne_eq, Multiplicative.ofAdd.injective.eq_iff]
      exact Nat.mul_ne_zero hn two_ne_zero

/-- For every `n ≠ 0`, the `n`-th power endomorphism on `Multiplicative ℕ` respects left least
common multiples with respect to the two-element family `0 ↦ e¹`, `1 ↦ e²`. -/
theorem respectsLeftLcm_powMonoidHom_natOneTwoGen {n : ℕ} (hn : n ≠ 0) :
    RespectsLeftLcm natOneTwoGen (powMonoidHom (α := Multiplicative ℕ) n) :=
  (preservesLeftLcm_powMonoidHom n).respectsLeftLcm
    (respectsRightLcm_powMonoidHom_natOneTwoGen hn).ne_one

/-- For every `n ≠ 0`, the `n`-th power endomorphism on `Multiplicative ℕ` respects least common
multiples with respect to the two-element family `0 ↦ e¹`, `1 ↦ e²`. -/
theorem respectsLcm_powMonoidHom_natOneTwoGen {n : ℕ} (hn : n ≠ 0) :
    RespectsLcm natOneTwoGen (powMonoidHom (α := Multiplicative ℕ) n) :=
  ⟨respectsRightLcm_powMonoidHom_natOneTwoGen hn, respectsLeftLcm_powMonoidHom_natOneTwoGen hn⟩

/-- In any product monoid `M × M`, the diagonal element `(x, x)` is a right least common multiple
of `(x, 1)` and `(1, x)`. -/
theorem isRightLcm_prod_one_left_one_right {M : Type*} [Monoid M] (x : M) :
    IsRightLcm (x, (1 : M)) ((1 : M), x) (x, x) := by
  rw [isRightLcm_iff]
  refine ⟨⟨((1 : M), x), by ext <;> simp⟩, ⟨(x, (1 : M)), by ext <;> simp⟩, ?_⟩
  rintro ⟨z₁, z₂⟩ ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩
  have h1 : z₁ = x * u₁ := congrArg Prod.fst hu
  have h2 : z₂ = x * v₂ := congrArg Prod.snd hv
  exact ⟨(u₁, v₂), by ext <;> simp [h1, h2]⟩

/-- In any product monoid `M × M`, the diagonal element `(x, x)` is a left least common multiple of
`(x, 1)` and `(1, x)`. -/
theorem isLeftLcm_prod_one_left_one_right {M : Type*} [Monoid M] (x : M) :
    IsLeftLcm (x, (1 : M)) ((1 : M), x) (x, x) := by
  rw [isLeftLcm_iff]
  refine ⟨⟨((1 : M), x), by ext <;> simp⟩, ⟨(x, (1 : M)), by ext <;> simp⟩, ?_⟩
  rintro ⟨z₁, z₂⟩ ⟨⟨u₁, u₂⟩, hu⟩ ⟨⟨v₁, v₂⟩, hv⟩
  have h1 : z₁ = u₁ * x := congrArg Prod.fst hu
  have h2 : z₂ = v₂ * x := congrArg Prod.snd hv
  exact ⟨(u₁, v₂), by ext <;> simp [h1, h2]⟩

/-- On $\mathbb{N}_{\mathrm{add}} \times \mathbb{N}_{\mathrm{add}}$, $(e^1, e^1)$ is the right
least common multiple of $(e^1, 1)$ and $(1, e^1)$. -/
theorem isRightLcm_natProdGen_zero_one :
    IsRightLcm (natProdGen 0) (natProdGen 1)
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  simpa only [natProdGen_zero, natProdGen_one] using
    isRightLcm_prod_one_left_one_right (Multiplicative.ofAdd 1)

/-- For any nontrivial left-cancellative commutative monoid `M` with no nontrivial unit, the
multiplication homomorphism `mulMonoidHom : M × M →* M` does not preserve right least common
multiples. -/
theorem not_preservesRightLcm_mulMonoidHom {M : Type*} [CommMonoid M] [IsLeftCancelMul M]
    [Nontrivial M] (hM : HasNoNontrivialUnit M) :
    ¬ PreservesRightLcm (mulMonoidHom (α := M)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  have hm : IsRightLcm (x * (1 : M)) ((1 : M) * x) (x * x) :=
    h.isRightLcm (isRightLcm_prod_one_left_one_right x)
  rw [mul_one, one_mul] at hm
  obtain ⟨a, ha⟩ := (isRightLcm_iff x x (x * x)).mp hm |>.2.2 x (leftDvd_refl x) (leftDvd_refl x)
  have hxa : x * a = 1 := mul_left_cancel (a := x) (by rw [← mul_assoc, ← ha, mul_one])
  exact hx (hM.eq_one_left hxa)

/-- For any nontrivial left-cancellative commutative monoid `M` with no nontrivial unit, the
multiplication homomorphism `mulMonoidHom : M × M →* M` does not preserve left least common
multiples. -/
theorem not_preservesLeftLcm_mulMonoidHom {M : Type*} [CommMonoid M] [IsLeftCancelMul M]
    [Nontrivial M] (hM : HasNoNontrivialUnit M) :
    ¬ PreservesLeftLcm (mulMonoidHom (α := M)) :=
  mt (preservesLeftLcm_iff_preservesRightLcm _).mp (not_preservesRightLcm_mulMonoidHom hM)

/-- For any nontrivial left-cancellative commutative monoid `M` with no nontrivial unit, the
multiplication homomorphism `mulMonoidHom : M × M →* M` does not preserve least common multiples. -/
theorem not_preservesLcm_mulMonoidHom {M : Type*} [CommMonoid M] [IsLeftCancelMul M]
    [Nontrivial M] (hM : HasNoNontrivialUnit M) :
    ¬ PreservesLcm (mulMonoidHom (α := M)) :=
  fun h ↦ not_preservesRightLcm_mulMonoidHom hM h.preservesRightLcm

/-- The multiplication homomorphism `mulMonoidHom` on
$\mathbb{N}_{\mathrm{add}} \times \mathbb{N}_{\mathrm{add}} \to \mathbb{N}_{\mathrm{add}}$ does
not respect right least common multiples with respect to the coordinate generating family
`natProdGen`. -/
theorem not_respectsRightLcm_mulMonoidHom_natProdGen :
    ¬ RespectsRightLcm natProdGen (mulMonoidHom (α := Multiplicative ℕ)) := by
  intro h
  have hφm : IsRightLcm (Multiplicative.ofAdd (1 : ℕ) * 1) (1 * Multiplicative.ofAdd (1 : ℕ))
      (Multiplicative.ofAdd (1 : ℕ) * Multiplicative.ofAdd (1 : ℕ)) := by
    have hraw := h.isRightLcm isRightLcm_natProdGen_zero_one
    rwa [natProdGen_zero, natProdGen_one] at hraw
  rw [mul_one, one_mul] at hφm
  have hdvd : LeftDvd (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) :=
    ((isRightLcm_iff _ _ _).mp hφm).2.2 (Multiplicative.ofAdd 1) (leftDvd_refl _) (leftDvd_refl _)
  obtain ⟨a, ha⟩ := (leftDvd_iff _ _).mp hdvd
  have h1a : Multiplicative.ofAdd 1 * a = 1 :=
    mul_left_cancel (a := Multiplicative.ofAdd 1) (by rw [← mul_assoc, ← ha, mul_one])
  have h10 : Multiplicative.ofAdd (1 : ℕ) = 1 :=
    hasNoNontrivialUnit_multiplicative_nat.eq_one_left h1a
  have : (1 : ℕ) = 0 := Multiplicative.ofAdd.injective h10
  exact one_ne_zero this

/-- The multiplication homomorphism `mulMonoidHom` does not respect left least common multiples with
respect to the coordinate generating family `natProdGen`. -/
theorem not_respectsLeftLcm_mulMonoidHom_natProdGen :
    ¬ RespectsLeftLcm natProdGen (mulMonoidHom (α := Multiplicative ℕ)) :=
  mt (respectsLeftLcm_iff_respectsRightLcm _ _).mp not_respectsRightLcm_mulMonoidHom_natProdGen

/-- The multiplication homomorphism `mulMonoidHom` does not respect least common multiples with
respect to the coordinate generating family `natProdGen`. -/
theorem not_respectsLcm_mulMonoidHom_natProdGen :
    ¬ RespectsLcm natProdGen (mulMonoidHom (α := Multiplicative ℕ)) :=
  fun h ↦ not_respectsRightLcm_mulMonoidHom_natProdGen h.respectsRightLcm

-- Concrete positive and negative morphism witnesses on `Multiplicative ℕ`.
example :
    powMonoidHom (α := Multiplicative ℕ) 2 ≠ MonoidHom.id (Multiplicative ℕ) ∧
      PreservesLcm (powMonoidHom (α := Multiplicative ℕ) 2) ∧
        Function.Injective (powMonoidHom (α := Multiplicative ℕ) 2) ∧
          RespectsLcm natOneTwoGen (powMonoidHom (α := Multiplicative ℕ) 2) :=
  ⟨powMonoidHom_ne_id (by decide), preservesLcm_powMonoidHom 2,
    injective_powMonoidHom (by decide), respectsLcm_powMonoidHom_natOneTwoGen (by decide)⟩

example :
    ¬ RespectsLcm natProdGen (mulMonoidHom (α := Multiplicative ℕ)) ∧
      ¬ PreservesLcm (mulMonoidHom (α := Multiplicative ℕ)) :=
  ⟨not_respectsLcm_mulMonoidHom_natProdGen,
    not_preservesLcm_mulMonoidHom hasNoNontrivialUnit_multiplicative_nat⟩

end Examples

end PaperLib.Monoid
