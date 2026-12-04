module

public import PaperLib.Algebra.HomAlgebra.Basic

/-!
# Equivalences of Multiplicative Hom-Algebras

This module defines bundled isomorphisms `HomAlgebra.Equiv` between multiplicative `HomAlgebra`
structures over a commutative ring `R`, together with `EquivLike`, `LinearEquivClass`, `refl`,
`symm`, `trans`, `ofBijective`, and transfer of `HomAlgebra.IsHomAssociative`, under standard Lean
axioms.

## Main declarations

- `HomAlgebra.Equiv`: bundled isomorphism between `HomAlgebra R A` and `HomAlgebra R B`.
- `HomAlgebra.Equiv.toHomAlgebraHom`, `HomAlgebra.Equiv.refl`, `HomAlgebra.Equiv.symm`,
  `HomAlgebra.Equiv.trans`, `HomAlgebra.Equiv.ofBijective`.
- `HomAlgebra.Equiv.isHomAssociative_iff`: transfer of Hom-associativity across a Hom-algebra
  equivalence.
-/

public section

universe u v w x

namespace HomAlgebra

/-- An equivalence (isomorphism) of multiplicative Hom-algebras `H₁ ≃ H₂`. -/
structure Equiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (H₁ : HomAlgebra R A) (H₂ : HomAlgebra R B) extends
    HomModuleEquiv H₁.toHomModule H₂.toHomModule where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A,
    toLinearEquiv (H₁.mul x y) = H₂.mul (toLinearEquiv x) (toLinearEquiv y)

namespace Equiv

section Basic

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {C : Type x} [AddCommGroup C] [Module R C]
variable {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} {H₃ : HomAlgebra R C}

/-- `EquivLike` instance on `HomAlgebra.Equiv`. -/
instance instEquivLike : EquivLike (Equiv H₁ H₂) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr
    exact HomModuleEquiv.ext (LinearEquiv.ext (congrFun h))

/-- `LinearEquivClass` instance on `HomAlgebra.Equiv`. -/
instance instLinearEquivClass : LinearEquivClass (Equiv H₁ H₂) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Extensionality for `HomAlgebra.Equiv`. -/
@[ext]
theorem ext {e₁ e₂ : Equiv H₁ H₂} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of `toHomModuleEquiv`. -/
@[simp, grind =]
theorem coe_toHomModuleEquiv (e : Equiv H₁ H₂) (x : A) :
    e.toHomModuleEquiv x = e x := rfl

/-- Evaluation of `toLinearEquiv`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (e : Equiv H₁ H₂) (x : A) : e.toLinearEquiv x = e x := rfl

/-- A Hom-algebra equivalence commutes with twisting maps. -/
@[simp, grind =]
theorem map_twist (e : Equiv H₁ H₂) (x : A) : e (H₁.twist x) = H₂.twist (e x) :=
  e.map_twist' x

/-- A Hom-algebra equivalence preserves multiplication. -/
@[simp, grind =]
theorem map_mul (e : Equiv H₁ H₂) (x y : A) :
    e (H₁.mul x y) = H₂.mul (e x) (e y) :=
  e.map_mul' x y

/-- Underlying Hom-algebra morphism of a Hom-algebra equivalence. -/
@[expose]
def toHomAlgebraHom (e : Equiv H₁ H₂) : HomAlgebraHom H₁ H₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_twist' := e.map_twist'
  map_mul' := e.map_mul'

/-- Evaluation of `toHomAlgebraHom`. -/
@[simp, grind =]
theorem toHomAlgebraHom_apply (e : Equiv H₁ H₂) (x : A) :
    e.toHomAlgebraHom x = e x := rfl

/-- Identity Hom-algebra equivalence. -/
@[expose, refl]
def refl (H : HomAlgebra R A) : Equiv H H where
  toLinearEquiv := LinearEquiv.refl R A
  map_twist' _ := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `HomAlgebra.Equiv.refl`. -/
@[simp, grind =]
theorem refl_apply (H : HomAlgebra R A) (x : A) : Equiv.refl H x = x := rfl

/-- Inhabited instance on `HomAlgebra.Equiv H H`. -/
instance instInhabited (H : HomAlgebra R A) : Inhabited (Equiv H H) :=
  ⟨Equiv.refl H⟩

/-- Inverse of a Hom-algebra equivalence. -/
@[expose, symm]
def symm (e : Equiv H₁ H₂) : Equiv H₂ H₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.mul x y)) =
      e (H₁.mul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_mul]
    simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply])

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (e : Equiv H₁ H₂) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =]
theorem apply_symm_apply (e : Equiv H₁ H₂) (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of Hom-algebra equivalences. -/
@[expose, trans]
def trans (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) : Equiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by change e₂ (e₁ (H₁.twist x)) = _; simp
  map_mul' x y := by change e₂ (e₁ (H₁.mul x y)) = _; simp

/-- Evaluation of a composition of Hom-algebra equivalences. -/
@[simp, grind =]
theorem trans_apply (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Left identity law for `HomAlgebra.Equiv.trans`. -/
@[simp]
theorem refl_trans (e : Equiv H₁ H₂) : (Equiv.refl H₁).trans e = e := by
  ext; rfl

/-- Right identity law for `HomAlgebra.Equiv.trans`. -/
@[simp]
theorem trans_refl (e : Equiv H₁ H₂) : e.trans (Equiv.refl H₂) = e := by
  ext; rfl

/-- Inversion reverses composition of Hom-algebra equivalences. -/
@[simp]
theorem symm_trans (e₁ : Equiv H₁ H₂) (e₂ : Equiv H₂ H₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext; rfl

/-- Construct a Hom-algebra equivalence from a bijective Hom-algebra morphism. -/
@[expose]
noncomputable def ofBijective (f : HomAlgebraHom H₁ H₂) (hf : Function.Bijective f) :
    Equiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' x := f.map_twist x
  map_mul' x y := f.map_mul x y

/-- Evaluation of `HomAlgebra.Equiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : HomAlgebraHom H₁ H₂) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

/-- Hom-associativity transfers along a Hom-algebra equivalence. -/
theorem isHomAssociative_iff (e : Equiv H₁ H₂) :
    H₁.IsHomAssociative ↔ H₂.IsHomAssociative := by
  simp only [HomAlgebra.isHomAssociative_iff, HomAlgebra.homAssociator_def]
  constructor
  · intro h x y z
    apply EquivLike.injective e.symm
    simp only [map_sub, map_mul, map_twist, map_zero]
    exact h (e.symm x) (e.symm y) (e.symm z)
  · intro h x y z
    apply EquivLike.injective e
    simp only [map_sub, map_mul, map_twist, map_zero]
    exact h (e x) (e y) (e z)

end Basic

end Equiv

end HomAlgebra
