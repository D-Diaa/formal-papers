module

public import PaperLib.Algebra.HomLie.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Left, Right, and Symmetric Hom-Leibniz Algebras

Foundational characteristic-free theory of left, right, and symmetric (two-sided) Hom-Leibniz
algebras over an arbitrary commutative ring `R`, extending `HomModule R L` without building
multiplicativity into the base structures.

## Main declarations

- `LeftHomLeibnizAlgebra`, `RightHomLeibnizAlgebra`, `SymmetricHomLeibnizAlgebra`: structures
  extending `HomModule R L` with an `R`-bilinear bracket satisfying the left, right, or two-sided
  Hom-Leibniz identity.
- `LeftHomLeibnizAlgebra.IsMultiplicative`, `LeftHomLeibnizAlgebra.IsAbelian`,
  `LeftHomLeibnizAlgebra.IsSymmetric`, `RightHomLeibnizAlgebra.IsMultiplicative`: structural
  mixins, canonical constructions (`LeftHomLeibnizAlgebra.abelian`, `LeftHomLeibnizAlgebra.prod`),
  and the symmetry characterization `LeftHomLeibnizAlgebra.isSymmetric_iff_twist_bracket_skew`.
- `LeftHomLeibnizHom`, `LeftHomLeibnizEquiv`, `RightHomLeibnizHom`, `RightHomLeibnizEquiv`:
  bundled morphisms and equivalences preserving the twisting map and bracket, together with
  invariance of `IsMultiplicative`, `IsAbelian`, and `IsSymmetric`.
- Bridges to ordinary Leibniz algebras and Hom-Lie algebras:
  `LeftHomLeibnizAlgebra.ofLeftLeibnizAlgebra`, `LeftHomLeibnizAlgebra.ofLeftLeibnizTwist`,
  `LeftHomLeibnizAlgebra.toLeftLeibnizAlgebra`, `LeftHomLeibnizAlgebra.ofHomLieAlgebra`,
  `LeftHomLeibnizAlgebra.toHomLieAlgebraOfBracketSelf`,
  `LeftHomLeibnizAlgebra.exists_homLieAlgebra_iff_bracket_self`,
  `RightHomLeibnizAlgebra.ofRightLeibnizAlgebra`, `RightHomLeibnizAlgebra.ofRightLeibnizTwist`,
  `RightHomLeibnizAlgebra.ofHomLieAlgebra`, `SymmetricHomLeibnizAlgebra.ofSymmetricLeibnizTwist`.
- Kurdiani–Pirashvili tensor-square constructions on `TensorProduct R G G`:
  `LieAlgebra.tensorRightBracket`, `LieAlgebra.tensorRightLeibnizRing`,
  `LieAlgebra.tensorRightLeibnizAlgebra`, and `LieAlgebra.tensorRightHomLeibnizAlgebra`.
-/

public section

open PaperLib

universe u v w w₁

/-! ### 1. Left, Right, and Symmetric Hom-Leibniz Algebras -/

section HomLeibnizStructures

/-- A *left Hom-Leibniz algebra* over a commutative ring `R` is a Hom-module `(L, α)` equipped
with an `R`-bilinear bracket `[·, ·]` satisfying
`[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, z]]` for all `x, y, z : L`. -/
@[ext]
structure LeftHomLeibnizAlgebra (R : Type u) (L : Type v)
    [CommRing R] [AddCommGroup L] [Module R L] extends HomModule R L where
  /-- The `R`-bilinear bracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Left Hom-Leibniz identity: `[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, z]]`. -/
  left_leibniz' : ∀ x y z : L,
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) + bracket (twist y) (bracket x z)

/-- A *right Hom-Leibniz algebra* over a commutative ring `R` is a Hom-module `(L, α)` equipped
with an `R`-bilinear bracket `[·, ·]` satisfying
`[α(x), [y, z]] = [[x, y], α(z)] - [[x, z], α(y)]` for all `x, y, z : L`. -/
@[ext]
structure RightHomLeibnizAlgebra (R : Type u) (L : Type v)
    [CommRing R] [AddCommGroup L] [Module R L] extends HomModule R L where
  /-- The `R`-bilinear bracket `L × L → L`. -/
  bracket : L →ₗ[R] L →ₗ[R] L
  /-- Right Hom-Leibniz identity: `[α(x), [y, z]] = [[x, y], α(z)] - [[x, z], α(y)]`. -/
  right_leibniz' : ∀ x y z : L,
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) - bracket (bracket x z) (twist y)

/-- A *symmetric (two-sided) Hom-Leibniz algebra* over a commutative ring `R` is a Hom-module
`(L, α)` equipped with an `R`-bilinear bracket satisfying both the left and right Hom-Leibniz
identities. -/
@[ext]
structure SymmetricHomLeibnizAlgebra (R : Type u) (L : Type v)
    [CommRing R] [AddCommGroup L] [Module R L] extends LeftHomLeibnizAlgebra R L where
  /-- Right Hom-Leibniz identity: `[α(x), [y, z]] = [[x, y], α(z)] - [[x, z], α(y)]`. -/
  right_leibniz' : ∀ x y z : L,
    bracket (twist x) (bracket y z) =
      bracket (bracket x y) (twist z) - bracket (bracket x z) (twist y)

end HomLeibnizStructures

namespace LeftHomLeibnizAlgebra

section Basic

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]

/-- The left Hom-Leibniz identity. -/
theorem left_leibniz (H : LeftHomLeibnizAlgebra R L) (x y z : L) :
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.twist y) (H.bracket x z) :=
  H.left_leibniz' x y z

/-- Left zero bracket vanishes. -/
theorem bracket_zero_left (H : LeftHomLeibnizAlgebra R L) (y : L) : H.bracket 0 y = 0 := by
  simp

/-- Right zero bracket vanishes. -/
@[simp]
theorem bracket_zero_right (H : LeftHomLeibnizAlgebra R L) (x : L) : H.bracket x 0 = 0 := by
  simp

/-- A left Hom-Leibniz algebra is *multiplicative* if `α([x, y]) = [α(x), α(y)]`. -/
class IsMultiplicative (H : LeftHomLeibnizAlgebra R L) : Prop where
  /-- Multiplicativity of the twisting map with respect to the bracket. -/
  map_bracket' : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `LeftHomLeibnizAlgebra.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (H : LeftHomLeibnizAlgebra R L) :
    H.IsMultiplicative ↔
      ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket', fun h ↦ ⟨h⟩⟩

/-- Multiplicativity of the twisting map in a multiplicative left Hom-Leibniz algebra. -/
@[simp, grind =]
theorem IsMultiplicative.map_bracket {H : LeftHomLeibnizAlgebra R L} [H.IsMultiplicative]
    (x y : L) : H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  IsMultiplicative.map_bracket' x y

/-- Iterates `α^n` preserve the bracket in a multiplicative left Hom-Leibniz algebra. -/
@[simp, grind =]
theorem IsMultiplicative.map_twistPow_bracket {H : LeftHomLeibnizAlgebra R L}
    [H.IsMultiplicative] (n : ℕ) (x y : L) :
    H.twistPow n (H.bracket x y) = H.bracket (H.twistPow n x) (H.twistPow n y) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

/-- A left Hom-Leibniz algebra is *abelian* if `[x, y] = 0` for all `x, y : L`. -/
class IsAbelian (H : LeftHomLeibnizAlgebra R L) : Prop where
  /-- Vanishing of all brackets. -/
  bracket_eq_zero : ∀ x y : L, H.bracket x y = 0

/-- Characterization of `LeftHomLeibnizAlgebra.IsAbelian`. -/
@[simp, grind =]
theorem isAbelian_iff (H : LeftHomLeibnizAlgebra R L) :
    H.IsAbelian ↔ ∀ x y : L, H.bracket x y = 0 :=
  ⟨fun h ↦ h.bracket_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Evaluation of the bracket in an abelian left Hom-Leibniz algebra. -/
theorem IsAbelian.bracket_apply {H : LeftHomLeibnizAlgebra R L} [H.IsAbelian] (x y : L) :
    H.bracket x y = 0 :=
  IsAbelian.bracket_eq_zero x y

/-- Every abelian left Hom-Leibniz algebra is multiplicative. -/
instance (priority := 100) IsAbelian.instIsMultiplicative {H : LeftHomLeibnizAlgebra R L}
    [H.IsAbelian] : H.IsMultiplicative where
  map_bracket' x y := by simp [IsAbelian.bracket_apply]

/-- A left Hom-Leibniz algebra is *symmetric* (two-sided) if it also satisfies the right
Hom-Leibniz identity. -/
@[expose] def IsSymmetric (H : LeftHomLeibnizAlgebra R L) : Prop :=
  ∀ x y z : L,
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) - H.bracket (H.bracket x z) (H.twist y)

/-- Definitional unfolding of `LeftHomLeibnizAlgebra.IsSymmetric`. -/
theorem isSymmetric_def (H : LeftHomLeibnizAlgebra R L) :
    H.IsSymmetric =
      (∀ x y z : L,
        H.bracket (H.twist x) (H.bracket y z) =
          H.bracket (H.bracket x y) (H.twist z) - H.bracket (H.bracket x z) (H.twist y)) :=
  rfl

/-- Characterization of `IsSymmetric`: a left Hom-Leibniz algebra is symmetric if and only if
`[α(y), [x, z]] = -[[x, z], α(y)]` for all `x, y, z : L`. -/
theorem isSymmetric_iff_twist_bracket_skew (H : LeftHomLeibnizAlgebra R L) :
    H.IsSymmetric ↔
      ∀ x y z : L, H.bracket (H.twist y) (H.bracket x z) = -H.bracket (H.bracket x z) (H.twist y) :=
  by
  refine ⟨fun hs x y z ↦ ?_, fun hk x y z ↦ ?_⟩
  · have hl := H.left_leibniz x y z
    have hr := hs x y z
    rw [hr, sub_eq_add_neg] at hl
    exact (add_left_cancel hl).symm
  · have hl := H.left_leibniz x y z
    rw [hk x y z, ← sub_eq_add_neg] at hl
    exact hl

/-- Every abelian left Hom-Leibniz algebra is symmetric. -/
theorem IsAbelian.isSymmetric {H : LeftHomLeibnizAlgebra R L} [H.IsAbelian] : H.IsSymmetric :=
  (H.isSymmetric_iff_twist_bracket_skew).mpr fun _ _ _ ↦ by
    simp [IsAbelian.bracket_apply]

/-- View a symmetric left Hom-Leibniz algebra as a `SymmetricHomLeibnizAlgebra`. -/
@[expose] def toSymmetric (H : LeftHomLeibnizAlgebra R L) (hs : H.IsSymmetric) :
    SymmetricHomLeibnizAlgebra R L where
  toLeftHomLeibnizAlgebra := H
  right_leibniz' := hs

@[simp, grind =]
theorem toSymmetric_twist (H : LeftHomLeibnizAlgebra R L) (hs : H.IsSymmetric) (x : L) :
    (H.toSymmetric hs).twist x = H.twist x := rfl

@[simp, grind =]
theorem toSymmetric_bracket (H : LeftHomLeibnizAlgebra R L) (hs : H.IsSymmetric) (x y : L) :
    (H.toSymmetric hs).bracket x y = H.bracket x y := rfl

/-- The abelian left Hom-Leibniz algebra with twist `α` and zero bracket. -/
@[expose] def abelian (α : L →ₗ[R] L) : LeftHomLeibnizAlgebra R L where
  twist := α
  bracket := 0
  left_leibniz' _ _ _ := by simp

/-- The twist of `abelian α` is `α`. -/
@[simp, grind =]
theorem abelian_twist (α : L →ₗ[R] L) (x : L) : (abelian (R := R) α).twist x = α x := rfl

/-- The bracket of `abelian α` is `0`. -/
@[simp, grind =]
theorem abelian_bracket (α : L →ₗ[R] L) (x y : L) : (abelian (R := R) α).bracket x y = 0 := rfl

/-- `abelian α` is abelian. -/
instance instIsAbelianAbelian (α : L →ₗ[R] L) : (abelian (R := R) α).IsAbelian where
  bracket_eq_zero _ _ := rfl

instance instInhabited : Inhabited (LeftHomLeibnizAlgebra R L) :=
  ⟨abelian LinearMap.id⟩

/-- Direct product `(L₁ × L₂, α₁ × α₂)` of two left Hom-Leibniz algebras. -/
@[expose] def prod {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : LeftHomLeibnizAlgebra R L) (H₂ : LeftHomLeibnizAlgebra R L₂) :
    LeftHomLeibnizAlgebra R (L × L₂) where
  toHomModule := H₁.toHomModule.prod H₂.toHomModule
  bracket :=
    LinearMap.mk₂ R (fun x y ↦ (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  left_leibniz' x y z := by
    simp only [HomModule.prod_twist_apply, LinearMap.mk₂_apply]
    exact Prod.ext (H₁.left_leibniz x.1 y.1 z.1) (H₂.left_leibniz x.2 y.2 z.2)

/-- Twist evaluation on a product left Hom-Leibniz algebra. -/
@[simp, grind =]
theorem prod_twist_apply {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : LeftHomLeibnizAlgebra R L) (H₂ : LeftHomLeibnizAlgebra R L₂) (x : L × L₂) :
    (H₁.prod H₂).twist x = (H₁.twist x.1, H₂.twist x.2) := rfl

/-- Bracket evaluation on a product left Hom-Leibniz algebra. -/
@[simp, grind =]
theorem prod_bracket_apply {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : LeftHomLeibnizAlgebra R L) (H₂ : LeftHomLeibnizAlgebra R L₂) (x y : L × L₂) :
    (H₁.prod H₂).bracket x y = (H₁.bracket x.1 y.1, H₂.bracket x.2 y.2) := rfl

end Basic

end LeftHomLeibnizAlgebra

namespace RightHomLeibnizAlgebra

section Basic

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]

/-- The right Hom-Leibniz identity. -/
theorem right_leibniz (H : RightHomLeibnizAlgebra R L) (x y z : L) :
    H.bracket (H.twist x) (H.bracket y z) =
      H.bracket (H.bracket x y) (H.twist z) - H.bracket (H.bracket x z) (H.twist y) :=
  H.right_leibniz' x y z

/-- A right Hom-Leibniz algebra is *multiplicative* if `α([x, y]) = [α(x), α(y)]`. -/
class IsMultiplicative (H : RightHomLeibnizAlgebra R L) : Prop where
  /-- Multiplicativity of the twisting map with respect to the bracket. -/
  map_bracket' : ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y)

/-- Characterization of `RightHomLeibnizAlgebra.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (H : RightHomLeibnizAlgebra R L) :
    H.IsMultiplicative ↔
      ∀ x y : L, H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_bracket', fun h ↦ ⟨h⟩⟩

/-- Multiplicativity of the twisting map in a multiplicative right Hom-Leibniz algebra. -/
@[simp, grind =]
theorem IsMultiplicative.map_bracket {H : RightHomLeibnizAlgebra R L} [H.IsMultiplicative]
    (x y : L) : H.twist (H.bracket x y) = H.bracket (H.twist x) (H.twist y) :=
  IsMultiplicative.map_bracket' x y

instance instInhabited : Inhabited (RightHomLeibnizAlgebra R L) :=
  ⟨{ twist := LinearMap.id, bracket := 0, right_leibniz' := fun _ _ _ ↦ by simp }⟩

end Basic

end RightHomLeibnizAlgebra

namespace SymmetricHomLeibnizAlgebra

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- View a symmetric Hom-Leibniz algebra as a right Hom-Leibniz algebra. -/
@[expose] def toRightHomLeibnizAlgebra (H : SymmetricHomLeibnizAlgebra R L) :
    RightHomLeibnizAlgebra R L where
  toHomModule := H.toHomModule
  bracket := H.bracket
  right_leibniz' := H.right_leibniz'

/-- Evaluation of `toRightHomLeibnizAlgebra.twist`. -/
@[simp, grind =]
theorem toRightHomLeibnizAlgebra_twist (H : SymmetricHomLeibnizAlgebra R L) (x : L) :
    H.toRightHomLeibnizAlgebra.twist x = H.twist x := rfl

/-- Evaluation of `toRightHomLeibnizAlgebra.bracket`. -/
@[simp, grind =]
theorem toRightHomLeibnizAlgebra_bracket (H : SymmetricHomLeibnizAlgebra R L) (x y : L) :
    H.toRightHomLeibnizAlgebra.bracket x y = H.bracket x y := rfl

/-- Every symmetric Hom-Leibniz algebra gives `IsSymmetric` on its underlying left algebra. -/
theorem isSymmetric (H : SymmetricHomLeibnizAlgebra R L) :
    H.toLeftHomLeibnizAlgebra.IsSymmetric :=
  H.right_leibniz'

end SymmetricHomLeibnizAlgebra

/-! ### 2. Morphisms and Equivalences -/

section Morphisms

/-- An `R`-linear homomorphism of left Hom-Leibniz algebras intertwining twists and brackets. -/
@[ext]
structure LeftHomLeibnizHom {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : LeftHomLeibnizAlgebra R L₁) (H₂ : LeftHomLeibnizAlgebra R L₂)
    extends HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- Compatibility with brackets: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' :
    ∀ x y : L₁, toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)

namespace LeftHomLeibnizHom

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : LeftHomLeibnizAlgebra R L₁} {H₂ : LeftHomLeibnizAlgebra R L₂}
variable {H₃ : LeftHomLeibnizAlgebra R L₃}

instance instFunLike : FunLike (LeftHomLeibnizHom H₁ H₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (LeftHomLeibnizHom H₁ H₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem coe_toHomModuleHom (f : LeftHomLeibnizHom H₁ H₂) (x : L₁) :
    f.toHomModuleHom x = f x := rfl

theorem coe_toLinearMap (f : LeftHomLeibnizHom H₁ H₂) (x : L₁) : f.toLinearMap x = f x := rfl

@[simp, grind =]
theorem map_twist (f : LeftHomLeibnizHom H₁ H₂) (x : L₁) : f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

@[simp, grind =]
theorem map_bracket (f : LeftHomLeibnizHom H₁ H₂) (x y : L₁) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) :=
  f.map_bracket' x y

/-- Identity homomorphism on a left Hom-Leibniz algebra. -/
@[expose] def id (H : LeftHomLeibnizAlgebra R L₁) : LeftHomLeibnizHom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem id_apply (H : LeftHomLeibnizAlgebra R L₁) (x : L₁) : id H x = x := rfl

/-- Composition of left Hom-Leibniz algebra homomorphisms. -/
@[expose] def comp (g : LeftHomLeibnizHom H₂ H₃) (f : LeftHomLeibnizHom H₁ H₂) :
    LeftHomLeibnizHom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_bracket' x y := by
    change g (f (H₁.bracket x y)) = H₃.bracket (g (f x)) (g (f y))
    simp

@[simp, grind =]
theorem comp_apply (g : LeftHomLeibnizHom H₂ H₃) (f : LeftHomLeibnizHom H₁ H₂) (x : L₁) :
    (g.comp f) x = g (f x) := rfl

end LeftHomLeibnizHom

/-- An isomorphism (equivalence) of left Hom-Leibniz algebras. -/
@[ext]
structure LeftHomLeibnizEquiv {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : LeftHomLeibnizAlgebra R L₁) (H₂ : LeftHomLeibnizAlgebra R L₂)
    extends HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- Compatibility with brackets: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' :
    ∀ x y : L₁, toLinearEquiv (H₁.bracket x y) = H₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace LeftHomLeibnizEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : LeftHomLeibnizAlgebra R L₁} {H₂ : LeftHomLeibnizAlgebra R L₂}
variable {H₃ : LeftHomLeibnizAlgebra R L₃}

instance instEquivLike : EquivLike (LeftHomLeibnizEquiv H₁ H₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h

instance instLinearEquivClass : LinearEquivClass (LeftHomLeibnizEquiv H₁ H₂) R L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, grind =]
theorem coe_toLinearEquiv (e : LeftHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e.toLinearEquiv x = e x := rfl

@[simp, grind =]
theorem map_twist (e : LeftHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

@[simp, grind =]
theorem map_bracket (e : LeftHomLeibnizEquiv H₁ H₂) (x y : L₁) :
    e (H₁.bracket x y) = H₂.bracket (e x) (e y) :=
  e.map_bracket' x y

/-- Underlying left Hom-Leibniz algebra homomorphism. -/
@[expose] def toLeftHomLeibnizHom (e : LeftHomLeibnizEquiv H₁ H₂) : LeftHomLeibnizHom H₁ H₂ where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_bracket' := e.map_bracket'

@[simp, grind =]
theorem toLeftHomLeibnizHom_apply (e : LeftHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e.toLeftHomLeibnizHom x = e x := rfl

/-- Reflexive isomorphism. -/
@[expose] def refl (H : LeftHomLeibnizAlgebra R L₁) : LeftHomLeibnizEquiv H H where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem refl_apply (H : LeftHomLeibnizAlgebra R L₁) (x : L₁) : refl H x = x := rfl

/-- Inverse isomorphism. -/
@[expose] def symm (e : LeftHomLeibnizEquiv H₁ H₂) : LeftHomLeibnizEquiv H₂ H₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective (by
    have h1 : ∀ z : L₂, e.toLinearEquiv (e.toHomModuleEquiv.symm.toLinearEquiv z) = z :=
      fun z ↦ e.toLinearEquiv.apply_symm_apply z
    rw [h1, e.map_bracket', h1, h1])

@[simp, grind =]
theorem symm_apply_apply (e : LeftHomLeibnizEquiv H₁ H₂) (x : L₁) :
    (LeftHomLeibnizEquiv.symm e) (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : LeftHomLeibnizEquiv H₁ H₂) (y : L₂) :
    e ((LeftHomLeibnizEquiv.symm e) y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of left Hom-Leibniz algebra isomorphisms. -/
@[expose] def trans (e₁ : LeftHomLeibnizEquiv H₁ H₂) (e₂ : LeftHomLeibnizEquiv H₂ H₃) :
    LeftHomLeibnizEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by
    change e₂ (e₁ (H₁.twist x)) = H₃.twist (e₂ (e₁ x))
    simp
  map_bracket' x y := by
    change e₂ (e₁ (H₁.bracket x y)) = H₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y))
    simp

@[simp, grind =]
theorem trans_apply (e₁ : LeftHomLeibnizEquiv H₁ H₂) (e₂ : LeftHomLeibnizEquiv H₂ H₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct an isomorphism from a bijective homomorphism. -/
@[expose] noncomputable def ofBijective (f : LeftHomLeibnizHom H₁ H₂)
    (hf : Function.Bijective f) : LeftHomLeibnizEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_bracket' := f.map_bracket'

@[simp, grind =]
theorem ofBijective_apply (f : LeftHomLeibnizHom H₁ H₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

/-- Isomorphism preserves multiplicativity. -/
theorem isMultiplicative_iff (e : LeftHomLeibnizEquiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative := by
  rw [LeftHomLeibnizAlgebra.isMultiplicative_iff, LeftHomLeibnizAlgebra.isMultiplicative_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have := congrArg e (h ((LeftHomLeibnizEquiv.symm e) x) ((LeftHomLeibnizEquiv.symm e) y))
    simpa [e.map_twist, e.map_bracket] using this
  · have := congrArg (LeftHomLeibnizEquiv.symm e) (h (e x) (e y))
    simpa [(LeftHomLeibnizEquiv.symm e).map_twist, (LeftHomLeibnizEquiv.symm e).map_bracket]
      using this

/-- Isomorphism preserves abelianness. -/
theorem isAbelian_iff (e : LeftHomLeibnizEquiv H₁ H₂) : H₁.IsAbelian ↔ H₂.IsAbelian := by
  rw [LeftHomLeibnizAlgebra.isAbelian_iff, LeftHomLeibnizAlgebra.isAbelian_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have := congrArg e (h ((LeftHomLeibnizEquiv.symm e) x) ((LeftHomLeibnizEquiv.symm e) y))
    simpa [e.map_bracket] using this
  · have := congrArg (LeftHomLeibnizEquiv.symm e) (h (e x) (e y))
    simpa [(LeftHomLeibnizEquiv.symm e).map_bracket] using this

/-- Isomorphism preserves symmetry. -/
theorem isSymmetric_iff (e : LeftHomLeibnizEquiv H₁ H₂) : H₁.IsSymmetric ↔ H₂.IsSymmetric := by
  rw [LeftHomLeibnizAlgebra.isSymmetric_iff_twist_bracket_skew,
    LeftHomLeibnizAlgebra.isSymmetric_iff_twist_bracket_skew]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have := congrArg e (h ((LeftHomLeibnizEquiv.symm e) x) ((LeftHomLeibnizEquiv.symm e) y)
      ((LeftHomLeibnizEquiv.symm e) z))
    simpa [e.map_twist, e.map_bracket] using this
  · have := congrArg (LeftHomLeibnizEquiv.symm e) (h (e x) (e y) (e z))
    simpa [(LeftHomLeibnizEquiv.symm e).map_twist, (LeftHomLeibnizEquiv.symm e).map_bracket]
      using this

end LeftHomLeibnizEquiv

/-- An `R`-linear homomorphism of right Hom-Leibniz algebras intertwining twists and brackets. -/
@[ext]
structure RightHomLeibnizHom {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : RightHomLeibnizAlgebra R L₁) (H₂ : RightHomLeibnizAlgebra R L₂)
    extends HomModuleHom H₁.toHomModule H₂.toHomModule where
  /-- Compatibility with brackets: `f([x, y]) = [f(x), f(y)]`. -/
  map_bracket' :
    ∀ x y : L₁, toLinearMap (H₁.bracket x y) = H₂.bracket (toLinearMap x) (toLinearMap y)

/-- An isomorphism (equivalence) of right Hom-Leibniz algebras. -/
@[ext]
structure RightHomLeibnizEquiv {R : Type u} [CommRing R]
    {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
    {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    (H₁ : RightHomLeibnizAlgebra R L₁) (H₂ : RightHomLeibnizAlgebra R L₂)
    extends HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- Compatibility with brackets: `e([x, y]) = [e(x), e(y)]`. -/
  map_bracket' :
    ∀ x y : L₁, toLinearEquiv (H₁.bracket x y) = H₂.bracket (toLinearEquiv x) (toLinearEquiv y)

namespace RightHomLeibnizHom

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : RightHomLeibnizAlgebra R L₁} {H₂ : RightHomLeibnizAlgebra R L₂}
variable {H₃ : RightHomLeibnizAlgebra R L₃}

instance instFunLike : FunLike (RightHomLeibnizHom H₁ H₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (RightHomLeibnizHom H₁ H₂) R L₁ L₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem coe_toHomModuleHom (f : RightHomLeibnizHom H₁ H₂) (x : L₁) :
    f.toHomModuleHom x = f x := rfl

theorem coe_toLinearMap (f : RightHomLeibnizHom H₁ H₂) (x : L₁) : f.toLinearMap x = f x := rfl

@[simp, grind =]
theorem map_twist (f : RightHomLeibnizHom H₁ H₂) (x : L₁) : f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

@[simp, grind =]
theorem map_bracket (f : RightHomLeibnizHom H₁ H₂) (x y : L₁) :
    f (H₁.bracket x y) = H₂.bracket (f x) (f y) :=
  f.map_bracket' x y

/-- Identity homomorphism on a right Hom-Leibniz algebra. -/
@[expose] def id (H : RightHomLeibnizAlgebra R L₁) : RightHomLeibnizHom H H where
  toHomModuleHom := HomModuleHom.id H.toHomModule
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem id_apply (H : RightHomLeibnizAlgebra R L₁) (x : L₁) : id H x = x := rfl

/-- Composition of right Hom-Leibniz algebra homomorphisms. -/
@[expose] def comp (g : RightHomLeibnizHom H₂ H₃) (f : RightHomLeibnizHom H₁ H₂) :
    RightHomLeibnizHom H₁ H₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_bracket' x y := by
    change g (f (H₁.bracket x y)) = H₃.bracket (g (f x)) (g (f y))
    simp

@[simp, grind =]
theorem comp_apply (g : RightHomLeibnizHom H₂ H₃) (f : RightHomLeibnizHom H₁ H₂) (x : L₁) :
    (g.comp f) x = g (f x) := rfl

end RightHomLeibnizHom

namespace RightHomLeibnizEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {L₃ : Type w₁} [AddCommGroup L₃] [Module R L₃]
variable {H₁ : RightHomLeibnizAlgebra R L₁} {H₂ : RightHomLeibnizAlgebra R L₂}
variable {H₃ : RightHomLeibnizAlgebra R L₃}

instance instEquivLike : EquivLike (RightHomLeibnizEquiv H₁ H₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance instLinearEquivClass : LinearEquivClass (RightHomLeibnizEquiv H₁ H₂) R L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, grind =]
theorem coe_toLinearEquiv (e : RightHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e.toLinearEquiv x = e x := rfl

@[simp, grind =]
theorem map_twist (e : RightHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

@[simp, grind =]
theorem map_bracket (e : RightHomLeibnizEquiv H₁ H₂) (x y : L₁) :
    e (H₁.bracket x y) = H₂.bracket (e x) (e y) :=
  e.map_bracket' x y

/-- Underlying right Hom-Leibniz algebra homomorphism. -/
@[expose] def toRightHomLeibnizHom (e : RightHomLeibnizEquiv H₁ H₂) :
    RightHomLeibnizHom H₁ H₂ where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_bracket' := e.map_bracket'

@[simp, grind =]
theorem toRightHomLeibnizHom_apply (e : RightHomLeibnizEquiv H₁ H₂) (x : L₁) :
    e.toRightHomLeibnizHom x = e x := rfl

/-- Reflexive isomorphism. -/
@[expose] def refl (H : RightHomLeibnizAlgebra R L₁) : RightHomLeibnizEquiv H H where
  toLinearEquiv := LinearEquiv.refl R L₁
  map_twist' _ := rfl
  map_bracket' _ _ := rfl

@[simp, grind =]
theorem refl_apply (H : RightHomLeibnizAlgebra R L₁) (x : L₁) : refl H x = x := rfl

/-- Inverse isomorphism. -/
@[expose] def symm (e : RightHomLeibnizEquiv H₁ H₂) : RightHomLeibnizEquiv H₂ H₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective (by
    have h1 : ∀ z : L₂, e.toLinearEquiv (e.toHomModuleEquiv.symm.toLinearEquiv z) = z :=
      fun z ↦ e.toLinearEquiv.apply_symm_apply z
    rw [h1, e.map_bracket', h1, h1])

@[simp, grind =]
theorem symm_apply_apply (e : RightHomLeibnizEquiv H₁ H₂) (x : L₁) :
    (RightHomLeibnizEquiv.symm e) (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : RightHomLeibnizEquiv H₁ H₂) (y : L₂) :
    e ((RightHomLeibnizEquiv.symm e) y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of right Hom-Leibniz algebra isomorphisms. -/
@[expose] def trans (e₁ : RightHomLeibnizEquiv H₁ H₂) (e₂ : RightHomLeibnizEquiv H₂ H₃) :
    RightHomLeibnizEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by
    change e₂ (e₁ (H₁.twist x)) = H₃.twist (e₂ (e₁ x))
    simp
  map_bracket' x y := by
    change e₂ (e₁ (H₁.bracket x y)) = H₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y))
    simp

@[simp, grind =]
theorem trans_apply (e₁ : RightHomLeibnizEquiv H₁ H₂) (e₂ : RightHomLeibnizEquiv H₂ H₃) (x : L₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct an isomorphism from a bijective homomorphism. -/
@[expose] noncomputable def ofBijective (f : RightHomLeibnizHom H₁ H₂)
    (hf : Function.Bijective f) : RightHomLeibnizEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_bracket' := f.map_bracket'

@[simp, grind =]
theorem ofBijective_apply (f : RightHomLeibnizHom H₁ H₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

/-- Isomorphism preserves multiplicativity for right Hom-Leibniz algebras. -/
theorem isMultiplicative_iff (e : RightHomLeibnizEquiv H₁ H₂) :
    H₁.IsMultiplicative ↔ H₂.IsMultiplicative := by
  rw [RightHomLeibnizAlgebra.isMultiplicative_iff, RightHomLeibnizAlgebra.isMultiplicative_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have := congrArg e (h ((RightHomLeibnizEquiv.symm e) x) ((RightHomLeibnizEquiv.symm e) y))
    simpa [e.map_twist, e.map_bracket] using this
  · have := congrArg (RightHomLeibnizEquiv.symm e) (h (e x) (e y))
    simpa [(RightHomLeibnizEquiv.symm e).map_twist, (RightHomLeibnizEquiv.symm e).map_bracket]
      using this

end RightHomLeibnizEquiv

end Morphisms

/-! ### 3. Bridges to Leibniz Algebras, Hom-Lie Algebras, and Yau Twists -/

section Bridges

namespace LeftHomLeibnizAlgebra

variable {R : Type u} [CommRing R]

section OfLeibniz

variable (R)
variable (L : Type v) [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Every ordinary left Leibniz algebra is a multiplicative left Hom-Leibniz algebra with
twisting map `id_L`. -/
@[expose] def ofLeftLeibnizAlgebra : LeftHomLeibnizAlgebra R L where
  twist := LinearMap.id
  bracket := LeftLeibnizAlgebra.bracketBil R L
  left_leibniz' x y z := by
    simp only [LinearMap.id_apply, LeftLeibnizAlgebra.bracketBil_apply]
    exact LeftLeibnizRing.leibniz_lie x y z

@[simp, grind =]
theorem ofLeftLeibnizAlgebra_twist (x : L) : (ofLeftLeibnizAlgebra R L).twist x = x := rfl

@[simp, grind =]
theorem ofLeftLeibnizAlgebra_bracket (x y : L) :
    (ofLeftLeibnizAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

instance instIsMultiplicativeOfLeftLeibnizAlgebra :
    (ofLeftLeibnizAlgebra R L).IsMultiplicative where
  map_bracket' _ _ := rfl

/-- Yau twist of a left Leibniz algebra by a Leibniz algebra endomorphism `α`:
`[x, y]_α = [α(x), α(y)]`. -/
@[expose] def ofLeftLeibnizTwist (α : LeibnizHom R L L) : LeftHomLeibnizAlgebra R L where
  twist := α.toLinearMap
  bracket :=
    LinearMap.mk₂ R (fun x y ↦ ⁅α x, α y⁆)
      (fun x₁ x₂ y ↦ by simp [map_add])
      (fun r x y ↦ by simp [map_smul])
      (fun x y₁ y₂ ↦ by simp [map_add])
      (fun r x y ↦ by simp [map_smul])
  left_leibniz' x y z := by
    simp only [LinearMap.mk₂_apply, LeibnizHom.coe_toLinearMap]
    rw [α.map_lie (α y) (α z), α.map_lie (α x) (α y), α.map_lie (α x) (α z)]
    exact LeftLeibnizRing.leibniz_lie (α (α x)) (α (α y)) (α (α z))

@[simp, grind =]
theorem ofLeftLeibnizTwist_twist (α : LeibnizHom R L L) (x : L) :
    (ofLeftLeibnizTwist R L α).twist x = α x := rfl

@[simp, grind =]
theorem ofLeftLeibnizTwist_bracket (α : LeibnizHom R L L) (x y : L) :
    (ofLeftLeibnizTwist R L α).bracket x y = ⁅α x, α y⁆ := rfl

theorem ofLeftLeibnizTwist_bracket_eq_map (α : LeibnizHom R L L) (x y : L) :
    (ofLeftLeibnizTwist R L α).bracket x y = α ⁅x, y⁆ := by
  rw [ofLeftLeibnizTwist_bracket, α.map_lie]

instance instIsMultiplicativeOfLeftLeibnizTwist (α : LeibnizHom R L L) :
    (ofLeftLeibnizTwist R L α).IsMultiplicative where
  map_bracket' x y := by simp [α.map_lie]

end OfLeibniz

section ToLeibniz

variable {L : Type v} [AddCommGroup L] [Module R L]

/-- Recover a `LeftLeibnizRing` when `H.twist = LinearMap.id`. -/
@[expose, instance_reducible]
def toLeftLeibnizRing (H : LeftHomLeibnizAlgebra R L) (ht : H.twist = LinearMap.id) :
    LeftLeibnizRing L where
  bracket := fun x y ↦ H.bracket x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  leibniz_lie x y z := by
    have h := H.left_leibniz x y z
    rw [ht] at h
    exact h

/-- Recover a `LeftLeibnizAlgebra R L` when `H.twist = LinearMap.id`. -/
@[expose, instance_reducible]
def toLeftLeibnizAlgebra (H : LeftHomLeibnizAlgebra R L) (ht : H.twist = LinearMap.id) :
    @LeftLeibnizAlgebra R L _ (H.toLeftLeibnizRing ht) :=
  let _ := H.toLeftLeibnizRing ht
  { smul_lie := fun r x y ↦ by change H.bracket (r • x) y = r • H.bracket x y; simp
    lie_smul := fun r x y ↦ by change H.bracket x (r • y) = r • H.bracket x y; simp }

theorem toLeftLeibnizRing_bracket (H : LeftHomLeibnizAlgebra R L) (ht : H.twist = LinearMap.id)
    (x y : L) : @Bracket.bracket L L (H.toLeftLeibnizRing ht).toBracket x y = H.bracket x y := rfl

end ToLeibniz

section HomLieBridges

variable {L : Type v} [AddCommGroup L] [Module R L]

/-- Every Hom-Lie algebra is a symmetric (in particular left) Hom-Leibniz algebra. -/
@[expose] def ofHomLieAlgebra (H : HomLieAlgebra R L) : LeftHomLeibnizAlgebra R L where
  toHomModule := H.toHomModule
  bracket := H.bracket
  left_leibniz' x y z := by
    have hj := H.hom_jacobi x y z
    have hxy : H.bracket (H.twist z) (H.bracket x y) = -H.bracket (H.bracket x y) (H.twist z) :=
      H.bracket_skew _ _
    have hzx : H.bracket (H.twist y) (H.bracket z x) = -H.bracket (H.twist y) (H.bracket x z) := by
      rw [H.bracket_skew z x, map_neg]
    rw [hxy, hzx] at hj
    have hsub : H.bracket (H.twist x) (H.bracket y z) -
        (H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.twist y) (H.bracket x z)) = 0 := by
      rw [← hj]
      abel
    exact eq_of_sub_eq_zero hsub

@[simp, grind =]
theorem ofHomLieAlgebra_twist (H : HomLieAlgebra R L) (x : L) :
    (ofHomLieAlgebra H).twist x = H.twist x := rfl

@[simp, grind =]
theorem ofHomLieAlgebra_bracket (H : HomLieAlgebra R L) (x y : L) :
    (ofHomLieAlgebra H).bracket x y = H.bracket x y := rfl

instance instIsMultiplicativeOfHomLieAlgebra (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    (ofHomLieAlgebra H).IsMultiplicative where
  map_bracket' x y := HomLieAlgebra.IsMultiplicative.map_bracket x y

instance instIsAbelianOfHomLieAlgebra (H : HomLieAlgebra R L) [H.IsAbelian] :
    (ofHomLieAlgebra H).IsAbelian where
  bracket_eq_zero x y := HomLieAlgebra.IsAbelian.bracket_apply x y

/-- Every Hom-Lie algebra is symmetric as a left Hom-Leibniz algebra. -/
theorem isSymmetric_ofHomLieAlgebra (H : HomLieAlgebra R L) :
    (ofHomLieAlgebra H).IsSymmetric :=
  (isSymmetric_iff_twist_bracket_skew _).mpr fun _ _ _ ↦ H.bracket_skew _ _

/-- A left Hom-Leibniz algebra satisfying `[x, x] = 0` for all `x` is a Hom-Lie algebra. -/
@[expose] def toHomLieAlgebraOfBracketSelf (H : LeftHomLeibnizAlgebra R L)
    (hself : ∀ x : L, H.bracket x x = 0) : HomLieAlgebra R L where
  toHomModule := H.toHomModule
  bracket := H.bracket
  bracket_skew' x y := by
    have h := hself (x + y)
    simp only [map_add, LinearMap.add_apply, hself x, hself y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  hom_jacobi' x y z := by
    have hskew : ∀ a b : L, H.bracket a b = -H.bracket b a := fun a b ↦ by
      have h := hself (a + b)
      simp only [map_add, LinearMap.add_apply, hself a, hself b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hl := H.left_leibniz x y z
    rw [hskew (H.bracket x y) (H.twist z), hskew x z, map_neg] at hl
    have hzx : H.bracket (H.twist y) (H.bracket z x) = -H.bracket (H.twist y) (H.bracket x z) := by
      rw [hskew z x, map_neg]
    rw [hl, hzx]
    abel

@[simp, grind =]
theorem toHomLieAlgebraOfBracketSelf_twist (H : LeftHomLeibnizAlgebra R L)
    (hself : ∀ x : L, H.bracket x x = 0) (x : L) :
    (H.toHomLieAlgebraOfBracketSelf hself).twist x = H.twist x := rfl

@[simp, grind =]
theorem toHomLieAlgebraOfBracketSelf_bracket (H : LeftHomLeibnizAlgebra R L)
    (hself : ∀ x : L, H.bracket x x = 0) (x y : L) :
    (H.toHomLieAlgebraOfBracketSelf hself).bracket x y = H.bracket x y := rfl

/-- Over a ring where `2` is invertible, a left Hom-Leibniz algebra arises from a Hom-Lie algebra
(with the same twist and bracket) if and only if `[x, x] = 0` for all `x`. -/
theorem exists_homLieAlgebra_iff_bracket_self (H : LeftHomLeibnizAlgebra R L)
    [Invertible (2 : R)] :
    (∃ G : HomLieAlgebra R L, G.twist = H.twist ∧ G.bracket = H.bracket) ↔
      ∀ x : L, H.bracket x x = 0 := by
  refine ⟨fun ⟨G, _, hbr⟩ x ↦ ?_, fun hself ↦ ⟨H.toHomLieAlgebraOfBracketSelf hself, rfl, rfl⟩⟩
  rw [← hbr]
  exact G.bracket_self x

end HomLieBridges

end LeftHomLeibnizAlgebra

namespace RightHomLeibnizAlgebra

variable {R : Type u} [CommRing R]

section OfRightLeibniz

variable (R)
variable (L : Type v) [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Every right Leibniz algebra is a multiplicative right Hom-Leibniz algebra with `α = id`. -/
@[expose] def ofRightLeibnizAlgebra : RightHomLeibnizAlgebra R L where
  twist := LinearMap.id
  bracket :=
    LinearMap.mk₂ R (fun x y ↦ ⁅x, y⁆)
      (fun x₁ x₂ y ↦ RightLeibnizRing.add_lie x₁ x₂ y)
      (fun r x y ↦ RightLeibnizAlgebra.smul_lie r x y)
      (fun x y₁ y₂ ↦ RightLeibnizRing.lie_add x y₁ y₂)
      (fun r x y ↦ RightLeibnizAlgebra.lie_smul r x y)
  right_leibniz' x y z := by
    simp only [LinearMap.id_apply, LinearMap.mk₂_apply]
    exact RightLeibnizRing.lie_leibniz x y z

@[simp, grind =]
theorem ofRightLeibnizAlgebra_twist (x : L) : (ofRightLeibnizAlgebra R L).twist x = x := rfl

@[simp, grind =]
theorem ofRightLeibnizAlgebra_bracket (x y : L) :
    (ofRightLeibnizAlgebra R L).bracket x y = ⁅x, y⁆ := rfl

instance instIsMultiplicativeOfRightLeibnizAlgebra :
    (ofRightLeibnizAlgebra R L).IsMultiplicative where
  map_bracket' _ _ := rfl

/-- Yau twist of a right Leibniz algebra by a right Leibniz endomorphism `α`:
`[x, y]_α = [α(x), α(y)]`. -/
@[expose] def ofRightLeibnizTwist (α : RightLeibnizHom R L L) : RightHomLeibnizAlgebra R L where
  twist := α.toLinearMap
  bracket :=
    LinearMap.mk₂ R (fun x y ↦ ⁅α x, α y⁆)
      (fun x₁ x₂ y ↦ by simp [map_add, RightLeibnizRing.add_lie])
      (fun r x y ↦ by simp [map_smul, RightLeibnizAlgebra.smul_lie])
      (fun x y₁ y₂ ↦ by simp [map_add, RightLeibnizRing.lie_add])
      (fun r x y ↦ by simp [map_smul, RightLeibnizAlgebra.lie_smul])
  right_leibniz' x y z := by
    simp only [LinearMap.mk₂_apply, RightLeibnizHom.coe_toLinearMap]
    rw [α.map_lie (α y) (α z), α.map_lie (α x) (α y), α.map_lie (α x) (α z)]
    exact RightLeibnizRing.lie_leibniz (α (α x)) (α (α y)) (α (α z))

@[simp, grind =]
theorem ofRightLeibnizTwist_twist (α : RightLeibnizHom R L L) (x : L) :
    (ofRightLeibnizTwist R L α).twist x = α x := rfl

@[simp, grind =]
theorem ofRightLeibnizTwist_bracket (α : RightLeibnizHom R L L) (x y : L) :
    (ofRightLeibnizTwist R L α).bracket x y = ⁅α x, α y⁆ := rfl

theorem ofRightLeibnizTwist_bracket_eq_map (α : RightLeibnizHom R L L) (x y : L) :
    (ofRightLeibnizTwist R L α).bracket x y = α ⁅x, y⁆ := by
  rw [ofRightLeibnizTwist_bracket, α.map_lie]

instance instIsMultiplicativeOfRightLeibnizTwist (α : RightLeibnizHom R L L) :
    (ofRightLeibnizTwist R L α).IsMultiplicative where
  map_bracket' x y := by simp [α.map_lie]

end OfRightLeibniz

section HomLieRight

variable {L : Type v} [AddCommGroup L] [Module R L]

/-- Every Hom-Lie algebra is a right Hom-Leibniz algebra. -/
@[expose] def ofHomLieAlgebra (H : HomLieAlgebra R L) : RightHomLeibnizAlgebra R L where
  toHomModule := H.toHomModule
  bracket := H.bracket
  right_leibniz' x y z := (LeftHomLeibnizAlgebra.isSymmetric_ofHomLieAlgebra H) x y z

@[simp, grind =]
theorem ofHomLieAlgebra_twist (H : HomLieAlgebra R L) (x : L) :
    (ofHomLieAlgebra H).twist x = H.twist x := rfl

@[simp, grind =]
theorem ofHomLieAlgebra_bracket (H : HomLieAlgebra R L) (x y : L) :
    (ofHomLieAlgebra H).bracket x y = H.bracket x y := rfl

instance instIsMultiplicativeOfHomLieAlgebra (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    (ofHomLieAlgebra H).IsMultiplicative where
  map_bracket' x y := HomLieAlgebra.IsMultiplicative.map_bracket x y

end HomLieRight

end RightHomLeibnizAlgebra

namespace SymmetricHomLeibnizAlgebra

/-- Yau twist of a symmetric Leibniz algebra `(L, [·, ·])` (both left and right Leibniz) by a
bracket-preserving endomorphism `α` yields a symmetric Hom-Leibniz algebra. -/
@[expose] def ofSymmetricLeibnizTwist (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hright : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    (α : LeibnizHom R L L) : SymmetricHomLeibnizAlgebra R L where
  toLeftHomLeibnizAlgebra := LeftHomLeibnizAlgebra.ofLeftLeibnizTwist R L α
  right_leibniz' x y z := by
    simp only [LeftHomLeibnizAlgebra.ofLeftLeibnizTwist_twist,
      LeftHomLeibnizAlgebra.ofLeftLeibnizTwist_bracket]
    rw [α.map_lie (α y) (α z), α.map_lie (α x) (α y), α.map_lie (α x) (α z)]
    exact hright (α (α x)) (α (α y)) (α (α z))

@[simp, grind =]
theorem ofSymmetricLeibnizTwist_twist (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hright : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    (α : LeibnizHom R L L) (x : L) :
    (ofSymmetricLeibnizTwist R L hright α).twist x = α x := rfl

@[simp, grind =]
theorem ofSymmetricLeibnizTwist_bracket (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hright : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    (α : LeibnizHom R L L) (x y : L) :
    (ofSymmetricLeibnizTwist R L hright α).bracket x y = ⁅α x, α y⁆ := rfl

theorem ofSymmetricLeibnizTwist_bracket_eq_map (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hright : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    (α : LeibnizHom R L L) (x y : L) :
    (ofSymmetricLeibnizTwist R L hright α).bracket x y = α ⁅x, y⁆ := by
  rw [ofSymmetricLeibnizTwist_bracket, α.map_lie]

instance instIsMultiplicativeOfSymmetricLeibnizTwist (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (hright : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆)
    (α : LeibnizHom R L L) :
    (ofSymmetricLeibnizTwist R L hright α).toLeftHomLeibnizAlgebra.IsMultiplicative where
  map_bracket' x y := by simp [α.map_lie]

end SymmetricHomLeibnizAlgebra

end Bridges

/-! ### 4. Kurdiani–Pirashvili Tensor Square Construction -/

section TensorSquare

namespace LieAlgebra

open TensorProduct

variable (R : Type u) (G : Type v) [CommRing R] [LieRing G] [LieAlgebra R G]

/-- The `R`-linear bracket on `G ⊗[R] G` sending `(x ⊗ y, a ⊗ b)` to
`[x, [a, b]] ⊗ y + x ⊗ [y, [a, b]]`. -/
def tensorRightBracket : (G ⊗[R] G) →ₗ[R] (G ⊗[R] G) →ₗ[R] (G ⊗[R] G) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun a b ↦ ⁅x, ⁅a, b⁆⁆ ⊗ₜ[R] y + x ⊗ₜ[R] ⁅y, ⁅a, b⁆⁆)
      (fun a₁ a₂ b ↦ by
        simp only [add_lie, lie_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
      (fun r a b ↦ by
        simp only [smul_lie, lie_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          smul_add])
      (fun a b₁ b₂ ↦ by
        simp only [lie_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel)
      (fun r a b ↦ by
        simp only [lie_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]))
    (fun x₁ x₂ y ↦ TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_lie,
        TensorProduct.add_tmul]
      abel)
    (fun r x y ↦ TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, smul_lie,
        TensorProduct.smul_tmul', smul_add])
    (fun x y₁ y₂ ↦ TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_lie,
        TensorProduct.tmul_add]
      abel)
    (fun r x y ↦ TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, smul_lie,
        TensorProduct.tmul_smul, smul_add])

@[simp, grind =]
theorem tensorRightBracket_tmul (x y a b : G) :
    tensorRightBracket R G (x ⊗ₜ[R] y) (a ⊗ₜ[R] b) =
      ⁅x, ⁅a, b⁆⁆ ⊗ₜ[R] y + x ⊗ₜ[R] ⁅y, ⁅a, b⁆⁆ := by
  simp [tensorRightBracket]

private theorem tensorRightBracket_lie_map (p : G ⊗[R] G) (q : G ⊗[R] G) :
    TensorProduct.lift (LinearMap.mk₂ R (fun u v : G ↦ ⁅u, v⁆)
      (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
      (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _))
      (tensorRightBracket R G p q) =
      ⁅TensorProduct.lift (LinearMap.mk₂ R (fun u v : G ↦ ⁅u, v⁆)
          (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
          (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)) p,
        TensorProduct.lift (LinearMap.mk₂ R (fun u v : G ↦ ⁅u, v⁆)
          (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
          (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)) q⁆ := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    induction q using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [tensorRightBracket_tmul, map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [leibniz_lie x y ⁅a, b⁆, ← lie_skew ⁅x, ⁅a, b⁆⁆ y]
      abel
    | add u v hu hv => simp [map_add, lie_add, hu, hv]
  | add x y hx hy => simp [map_add, add_lie, hx, hy]

private lemma tensorRightBracket_leibniz (u v w : G ⊗[R] G) :
    tensorRightBracket R G u (tensorRightBracket R G v w) =
      tensorRightBracket R G (tensorRightBracket R G u v) w -
        tensorRightBracket R G (tensorRightBracket R G u w) v := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      induction w using TensorProduct.inductionOn with
      | tmul c d =>
        have hmap := tensorRightBracket_lie_map R G (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)
        simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hmap
        have hbr : ∀ z : G ⊗[R] G, tensorRightBracket R G (x ⊗ₜ[R] y) z =
            ⁅x, TensorProduct.lift (LinearMap.mk₂ R (fun u v : G ↦ ⁅u, v⁆)
              (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
              (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)) z⁆ ⊗ₜ[R] y +
            x ⊗ₜ[R] ⁅y, TensorProduct.lift (LinearMap.mk₂ R (fun u v : G ↦ ⁅u, v⁆)
              (fun _ _ _ ↦ add_lie _ _ _) (fun _ _ _ ↦ smul_lie _ _ _)
              (fun _ _ _ ↦ lie_add _ _ _) (fun _ _ _ ↦ lie_smul _ _ _)) z⁆ := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul p q => simp
          | add z₁ z₂ hz₁ hz₂ =>
            simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, lie_add, hz₁, hz₂]
            abel
        rw [hbr (tensorRightBracket R G (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)), hmap]
        simp only [tensorRightBracket_tmul, map_add, LinearMap.add_apply]
        have hx : ⁅x, ⁅⁅a, b⁆, ⁅c, d⁆⁆⁆ =
            ⁅⁅x, ⁅a, b⁆⁆, ⁅c, d⁆⁆ - ⁅⁅x, ⁅c, d⁆⁆, ⁅a, b⁆⁆ := by
          rw [leibniz_lie x ⁅a, b⁆ ⁅c, d⁆, ← lie_skew ⁅x, ⁅c, d⁆⁆ ⁅a, b⁆, sub_eq_add_neg, neg_neg]
        have hy : ⁅y, ⁅⁅a, b⁆, ⁅c, d⁆⁆⁆ =
            ⁅⁅y, ⁅a, b⁆⁆, ⁅c, d⁆⁆ - ⁅⁅y, ⁅c, d⁆⁆, ⁅a, b⁆⁆ := by
          rw [leibniz_lie y ⁅a, b⁆ ⁅c, d⁆, ← lie_skew ⁅y, ⁅c, d⁆⁆ ⁅a, b⁆, sub_eq_add_neg, neg_neg]
        rw [hx, hy, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      | add w₁ w₂ hw₁ hw₂ =>
        simp [map_add, LinearMap.add_apply, hw₁, hw₂, sub_eq_add_neg]; abel
    | add v₁ v₂ hv₁ hv₂ =>
      simp [map_add, LinearMap.add_apply, hv₁, hv₂, sub_eq_add_neg]; abel
  | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy, sub_eq_add_neg]; abel

/-- Kurdiani–Pirashvili right Leibniz ring structure on `G ⊗[R] G` for any Lie algebra `G`. -/
@[instance_reducible]
def tensorRightLeibnizRing : RightLeibnizRing (G ⊗[R] G) where
  bracket := fun x y ↦ tensorRightBracket R G x y
  add_lie x y z := by simp
  lie_add x y z := by simp
  lie_leibniz := tensorRightBracket_leibniz R G

/-- Kurdiani–Pirashvili right Leibniz algebra structure on `G ⊗[R] G`. -/
@[instance_reducible]
def tensorRightLeibnizAlgebra :
    @RightLeibnizAlgebra R (G ⊗[R] G) _ (tensorRightLeibnizRing R G) :=
  let _ := tensorRightLeibnizRing R G
  { smul_lie := fun r x y ↦
      show tensorRightBracket R G (r • x) y = r • tensorRightBracket R G x y by simp
    lie_smul := fun r x y ↦
      show tensorRightBracket R G x (r • y) = r • tensorRightBracket R G x y by simp }

theorem tensorRightLeibnizRing_bracket (x y : G ⊗[R] G) :
    @Bracket.bracket (G ⊗[R] G) (G ⊗[R] G) (tensorRightLeibnizRing R G).toBracket x y =
      tensorRightBracket R G x y := by
  simp [Bracket.bracket]

/-- The Yau-twisted right Hom-Leibniz algebra on `G ⊗[R] G` induced by a Lie algebra
endomorphism `α : G →ₗ⁅R⁆ G`, with twisting map `α ⊗ α`. -/
def tensorRightHomLeibnizAlgebra (α : G →ₗ⁅R⁆ G) : RightHomLeibnizAlgebra R (G ⊗[R] G) :=
  let _ := tensorRightLeibnizRing R G
  let _ := tensorRightLeibnizAlgebra R G
  let φ : RightLeibnizHom R (G ⊗[R] G) (G ⊗[R] G) :=
    { toLinearMap := TensorProduct.map α.toLinearMap α.toLinearMap
      map_lie' := fun u v ↦ by
        change TensorProduct.map (α : G →ₗ[R] G) (α : G →ₗ[R] G) (tensorRightBracket R G u v) =
          tensorRightBracket R G (TensorProduct.map (α : G →ₗ[R] G) (α : G →ₗ[R] G) u)
            (TensorProduct.map (α : G →ₗ[R] G) (α : G →ₗ[R] G) v)
        induction u using TensorProduct.inductionOn with
        | tmul x y =>
          induction v using TensorProduct.inductionOn with
          | tmul a b => simp [map_add, α.map_lie]
          | add v₁ v₂ hv₁ hv₂ => simp [map_add, hv₁, hv₂]
        | add x y hx hy => simp [map_add, LinearMap.add_apply, hx, hy] }
  RightHomLeibnizAlgebra.ofRightLeibnizTwist R (G ⊗[R] G) φ

@[simp, grind =]
theorem tensorRightHomLeibnizAlgebra_twist_tmul (α : G →ₗ⁅R⁆ G) (x y : G) :
    (tensorRightHomLeibnizAlgebra R G α).twist (x ⊗ₜ[R] y) = (α x) ⊗ₜ[R] (α y) := by
  simp [tensorRightHomLeibnizAlgebra]

@[simp, grind =]
theorem tensorRightHomLeibnizAlgebra_bracket_tmul (α : G →ₗ⁅R⁆ G) (x y a b : G) :
    (tensorRightHomLeibnizAlgebra R G α).bracket (x ⊗ₜ[R] y) (a ⊗ₜ[R] b) =
      ⁅α x, ⁅α a, α b⁆⁆ ⊗ₜ[R] (α y) + (α x) ⊗ₜ[R] ⁅α y, ⁅α a, α b⁆⁆ := by
  simp [tensorRightHomLeibnizAlgebra, tensorRightLeibnizRing_bracket]

instance instIsMultiplicativeTensorRightHomLeibnizAlgebra (α : G →ₗ⁅R⁆ G) :
    (tensorRightHomLeibnizAlgebra R G α).IsMultiplicative := by
  rw [RightHomLeibnizAlgebra.isMultiplicative_iff]
  intro u v
  unfold tensorRightHomLeibnizAlgebra
  exact RightHomLeibnizAlgebra.IsMultiplicative.map_bracket u v

end LieAlgebra

end TensorSquare
