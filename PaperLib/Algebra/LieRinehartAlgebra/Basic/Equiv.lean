module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# Left-Slot Leibniz Rule, Morphisms, and Equivalences of Lie–Rinehart Algebras

Building on `Mathlib.Algebra.LieRinehartAlgebra.Defs`, this module develops the basic Leibniz
identities, morphism API, and bundled equivalence infrastructure for Lie–Rinehart rings and
Lie–Rinehart algebras `(R, A, L)` over arbitrary commutative rings `R` and `A`:

1. **Left-slot Leibniz identity and unit annihilation**: `LieRinehartRing.smul_lie_left` and
   `LieRinehartRing.lie_one_right`.
2. **Morphism API**: extensionality and evaluation normal forms on `LieRinehartAlgebra.Hom`,
   base-preserving `A`-linearity (`LieRinehartAlgebra.Hom.toBaseLinearMap`), and anchor
   intertwining (`LieRinehartAlgebra.Hom.anchor_comp`).
3. **Lie–Rinehart equivalences**: bundled equivalences `LieRinehartAlgebra.Equiv` (`L₁ ≃ₗ⁅σ⁆ L₂`)
   over `σ : A₁ ≃ₐ[R] A₂`, reflexivity, symmetry, transitivity, `A`-linear equivalences
   `Equiv.toLinearEquiv`, and `Equiv.ofBijective`.

## Main declarations

- `LieRinehartRing.smul_lie_left`, `LieRinehartRing.lie_one_right`
- `LieRinehartAlgebra.Hom.ext`, `LieRinehartAlgebra.Hom.toBaseLinearMap`,
  `LieRinehartAlgebra.Hom.anchor_comp`
- `LieRinehartAlgebra.Equiv`, `LieRinehartAlgebra.Equiv.refl`, `LieRinehartAlgebra.Equiv.symm`,
  `LieRinehartAlgebra.Equiv.trans`, `LieRinehartAlgebra.Equiv.ofBijective`,
  `LieRinehartAlgebra.Equiv.toLinearEquiv`
-/

@[expose] public section

open scoped LieRinehartAlgebra

/-! ### Left-slot Leibniz identity and unit annihilation -/

namespace LieRinehartRing
section Basic
variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L]

/-- Left-slot Leibniz identity `⁅a • x, y⁆ = a • ⁅x, y⁆ - ⁅y, a⁆ • x` in any Lie–Rinehart ring. -/
theorem smul_lie_left (a : A) (x y : L) : ⁅a • x, y⁆ = a • ⁅x, y⁆ - ⁅y, a⁆ • x := by
  calc ⁅a • x, y⁆ = -⁅y, a • x⁆ := (lie_skew (a • x) y).symm
    _ = -(a • ⁅y, x⁆ + ⁅y, a⁆ • x) := by rw [leibniz_smul_right]
    _ = a • (-⁅y, x⁆) - ⁅y, a⁆ • x := by rw [neg_add, smul_neg, sub_eq_add_neg]
    _ = a • ⁅x, y⁆ - ⁅y, a⁆ • x := by rw [lie_skew x y]

/-- Every element of a Lie–Rinehart ring acts trivially by derivations on `1 : A`. -/
@[simp, grind =] theorem lie_one_right (x : L) : ⁅x, (1 : A)⁆ = 0 := by
  have h := leibniz_mul_right x (1 : A) 1; simp only [mul_one, one_smul] at h
  calc ⁅x, (1 : A)⁆ = (⁅x, (1 : A)⁆ + ⁅x, (1 : A)⁆) - ⁅x, (1 : A)⁆ := by abel
    _ = 0 := by rw [← h, sub_self]
end Basic
end LieRinehartRing

/-! ### Morphisms and equivalences of Lie–Rinehart algebras -/

namespace LieRinehartAlgebra

section HomAPI
variable {R A₁ A₂ A₃ A₄ L₁ L₂ L₃ L₄ : Type*} [CommRing R]
  [CommRing A₁] [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [Algebra R A₁] [LieAlgebra R L₁]
  [CommRing A₂] [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [Algebra R A₂] [LieAlgebra R L₂]
  [CommRing A₃] [LieRing L₃] [Module A₃ L₃] [LieRingModule L₃ A₃] [Algebra R A₃] [LieAlgebra R L₃]
  [CommRing A₄] [LieRing L₄] [Module A₄ L₄] [LieRingModule L₄ A₄] [Algebra R A₄] [LieAlgebra R L₄]

/-- Two Lie–Rinehart morphisms over `σ` are equal if they agree pointwise. -/
@[ext] theorem Hom.ext {σ : A₁ →ₐ[R] A₂} {f g : L₁ →ₗ⁅σ⁆ L₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact LieHom.ext h

@[simp] theorem Hom.coe_mk {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅R⁆ L₂) (h₁ h₂) :
    ⇑(Hom.mk (σ := σ) f h₁ h₂) = ⇑f := rfl

@[simp, grind =] theorem Hom.coe_toLieHom {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) :
    ⇑(f.toLieHom : L₁ →ₗ[R] L₂) = ⇑f := rfl

@[simp, grind =] theorem Hom.id_apply (x : L₁) : (Hom.id : L₁ →ₗ⁅AlgHom.id R A₁⁆ L₁) x = x := rfl

@[simp, grind =] theorem Hom.comp_apply {σ₁₂ : A₁ →ₐ[R] A₂} {σ₂₃ : A₂ →ₐ[R] A₃}
    (f : L₁ →ₗ⁅σ₁₂⁆ L₂) (g : L₂ →ₗ⁅σ₂₃⁆ L₃) (x : L₁) : (f.comp g) x = g (f x) := rfl

@[simp, grind =] theorem Hom.id_comp {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) : Hom.id.comp f = f := rfl

@[simp, grind =] theorem Hom.comp_id {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) : f.comp Hom.id = f := rfl

@[simp, grind =] theorem Hom.comp_assoc {σ₁₂ : A₁ →ₐ[R] A₂} {σ₂₃ : A₂ →ₐ[R] A₃} {σ₃₄ : A₃ →ₐ[R] A₄}
    (f : L₁ →ₗ⁅σ₁₂⁆ L₂) (g : L₂ →ₗ⁅σ₂₃⁆ L₃) (h : L₃ →ₗ⁅σ₃₄⁆ L₄) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

@[simp, grind =] theorem Hom.map_zero {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) : f 0 = 0 :=
  _root_.map_zero f.toLieHom

@[simp, grind =] theorem Hom.map_add {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) (x y : L₁) :
    f (x + y) = f x + f y := _root_.map_add f.toLieHom x y

@[simp, grind =] theorem Hom.map_neg {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) (x : L₁) :
    f (-x) = -f x := _root_.map_neg f.toLieHom x

@[simp, grind =] theorem Hom.map_sub {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) (x y : L₁) :
    f (x - y) = f x - f y := _root_.map_sub f.toLieHom x y

/-- A Lie–Rinehart morphism preserves `R`-scalar multiplication. -/
@[grind =] theorem Hom.map_smul {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) (r : R) (x : L₁) :
    f (r • x) = r • f x := _root_.map_smul f.toLieHom r x

/-- A Lie–Rinehart morphism preserves Lie brackets. -/
@[grind =] theorem Hom.map_lie {σ : A₁ →ₐ[R] A₂} (f : L₁ →ₗ⁅σ⁆ L₂) (x y : L₁) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ := LieHom.map_lie f.toLieHom x y
end HomAPI

section BasePreservingHom
variable {R A L₁ L₂ : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

@[simp, grind =] theorem Hom.map_smul_id (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (a : A) (x : L₁) :
    f (a • x) = a • f x := f.map_smul_apply a x

@[simp, grind =] theorem Hom.apply_lie_id (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (a : A) (x : L₁) :
    ⁅f x, a⁆ = ⁅x, a⁆ := (f.apply_lie a x).symm

/-- A base-preserving Lie–Rinehart morphism viewed as an `A`-linear map. -/
def Hom.toBaseLinearMap (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) : L₁ →ₗ[A] L₂ := f.toLinearMap'

@[simp, grind =] theorem Hom.toBaseLinearMap_apply (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (x : L₁) :
    Hom.toBaseLinearMap f x = f x := rfl

/-- Every base-preserving Lie–Rinehart morphism intertwines the anchors. -/
@[simp, grind =] theorem Hom.anchor_comp [LieRinehartRing A L₁] [LieRinehartAlgebra R A L₁]
    [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂] (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    f.comp (anchor R A L₂) = anchor R A L₁ := by ext x a; exact f.apply_lie_id a x
end BasePreservingHom

section Equiv
variable {R A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R] [CommRing A₁] [CommRing A₂] [CommRing A₃]
  [Algebra R A₁] [Algebra R A₂] [Algebra R A₃]

/-- A Lie–Rinehart equivalence over `σ : A₁ ≃ₐ[R] A₂` is a Lie `R`-algebra equivalence `L₁ ≃ₗ⁅R⁆ L₂`
compatible with `A`-module scaling and anchor brackets. -/
structure Equiv (σ : A₁ ≃ₐ[R] A₂) (L₁ L₂ : Type*)
    [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
    [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂] extends L₁ ≃ₗ⁅R⁆ L₂ where
  /-- Compatibility with `A`-module scalar multiplication along `σ`. -/
  map_smul_apply' (a : A₁) (x : L₁) : toLieEquiv (a • x) = σ a • toLieEquiv x
  /-- Compatibility with the Lie ring module action on the base algebra along `σ`. -/
  apply_lie' (a : A₁) (x : L₁) : σ ⁅x, a⁆ = ⁅toLieEquiv x, σ a⁆

@[inherit_doc] scoped notation:25 L₁ " ≃ₗ⁅" σ:25 "⁆ " L₂:0 => LieRinehartAlgebra.Equiv σ L₁ L₂

section EquivGeneral
variable [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
  [LieRing L₃] [Module A₃ L₃] [LieRingModule L₃ A₃] [LieAlgebra R L₃]

/-- `EquivLike` instance on `LieRinehartAlgebra.Equiv`. -/
instance Equiv.instEquivLike {σ : A₁ ≃ₐ[R] A₂} : EquivLike (L₁ ≃ₗ⁅σ⁆ L₂) L₁ L₂ where
  coe e := e.toLieEquiv
  inv e := e.toLieEquiv.symm
  left_inv e := e.toLieEquiv.left_inv
  right_inv e := e.toLieEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LieEquiv.ext (congrFun h)

@[simp, grind =] theorem Equiv.coe_toLieEquiv {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    ⇑e.toLieEquiv = ⇑e := rfl

@[simp] theorem Equiv.coe_mk {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅R⁆ L₂) (h₁ h₂) :
    ⇑(Equiv.mk (σ := σ) e h₁ h₂) = ⇑e := rfl

/-- Two Lie–Rinehart equivalences over `σ` are equal if they agree pointwise. -/
@[ext] theorem Equiv.ext {σ : A₁ ≃ₐ[R] A₂} {e₁ e₂ : L₁ ≃ₗ⁅σ⁆ L₂} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ := by cases e₁; cases e₂; congr; exact LieEquiv.ext h

/-- Every Lie–Rinehart equivalence is bijective. -/
theorem Equiv.bijective {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : Function.Bijective e :=
  EquivLike.bijective e

/-- Every Lie–Rinehart equivalence is injective. -/
theorem Equiv.injective {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : Function.Injective e :=
  EquivLike.injective e

/-- Every Lie–Rinehart equivalence is surjective. -/
theorem Equiv.surjective {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : Function.Surjective e :=
  EquivLike.surjective e

@[simp, grind =] theorem Equiv.map_smul_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (a : A₁)
    (x : L₁) : e (a • x) = σ a • e x := e.map_smul_apply' a x

@[simp, grind =] theorem Equiv.apply_lie {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (a : A₁) (x : L₁) :
    ⁅e x, σ a⁆ = σ ⁅x, a⁆ := (e.apply_lie' a x).symm

@[simp, grind =] theorem Equiv.map_zero {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : e 0 = 0 :=
  _root_.map_zero e.toLieEquiv

@[simp, grind =] theorem Equiv.map_add {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x y : L₁) :
    e (x + y) = e x + e y := _root_.map_add e.toLieEquiv x y

@[simp, grind =] theorem Equiv.map_neg {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x : L₁) :
    e (-x) = -e x := _root_.map_neg e.toLieEquiv x

@[simp, grind =] theorem Equiv.map_sub {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x y : L₁) :
    e (x - y) = e x - e y := _root_.map_sub e.toLieEquiv x y

/-- A Lie–Rinehart equivalence preserves `R`-scalar multiplication. -/
@[grind =] theorem Equiv.map_smul {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (r : R) (x : L₁) :
    e (r • x) = r • e x := _root_.map_smul e.toLieEquiv r x

@[simp, grind =] theorem Equiv.map_lie {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x y : L₁) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ := LieEquiv.map_lie e.toLieEquiv x y

/-- Forgetful conversion of a Lie–Rinehart equivalence to a morphism over `σ.toAlgHom`. -/
def Equiv.toHom {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : L₁ →ₗ⁅σ.toAlgHom⁆ L₂ :=
  ⟨e.toLieEquiv.toLieHom, e.map_smul_apply, fun a x ↦ (e.apply_lie a x).symm⟩

@[simp, grind =] theorem Equiv.toHom_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x : L₁) :
    e.toHom x = e x := rfl

/-- The forgetful map `Equiv.toHom` from equivalences to morphisms is injective. -/
theorem Equiv.toHom_injective {σ : A₁ ≃ₐ[R] A₂} :
    Function.Injective (Equiv.toHom : (L₁ ≃ₗ⁅σ⁆ L₂) → L₁ →ₗ⁅σ.toAlgHom⁆ L₂) :=
  fun _ _ h ↦ Equiv.ext fun x ↦ congrArg (fun f ↦ f x) h

/-- Identity Lie–Rinehart equivalence over `AlgEquiv.refl`. -/
def Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁ :=
  ⟨LieEquiv.refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Canonical `Inhabited` instance on Lie–Rinehart self-equivalences via `Equiv.refl`. -/
instance Equiv.instInhabited : Inhabited (L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁) := ⟨Equiv.refl⟩

@[simp, grind =] theorem Equiv.refl_apply (x : L₁) :
    (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁) x = x := rfl

@[simp] theorem Equiv.toHom_refl :
    (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁).toHom = Hom.id := rfl

/-- Inverse of a Lie–Rinehart equivalence over `σ`, yielding an equivalence over `σ.symm`. -/
@[symm] def Equiv.symm {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : L₂ ≃ₗ⁅σ.symm⁆ L₁ where
  toLieEquiv := e.toLieEquiv.symm
  map_smul_apply' b y := e.toLieEquiv.injective <| by
    change e.toLieEquiv (e.toLieEquiv.symm (b • y)) = e.toLieEquiv (σ.symm b • e.toLieEquiv.symm y)
    rw [e.toLieEquiv.apply_symm_apply, e.map_smul_apply', σ.apply_symm_apply,
      e.toLieEquiv.apply_symm_apply]
  apply_lie' b y := σ.injective <| by
    rw [σ.apply_symm_apply, e.apply_lie', σ.apply_symm_apply, e.toLieEquiv.apply_symm_apply]

/-- The underlying function of `e.symm` coincides with `e.toLieEquiv.symm`. -/
theorem Equiv.symm_def {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    (e.symm : L₂ → L₁) = ⇑e.toLieEquiv.symm := rfl

@[simp, grind =] theorem Equiv.symm_apply_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (x : L₁) :
    e.symm (e x) = x := e.toLieEquiv.symm_apply_apply x

@[simp, grind =] theorem Equiv.apply_symm_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (y : L₂) :
    e (e.symm y) = y := e.toLieEquiv.apply_symm_apply y

@[simp] theorem Equiv.symm_symm {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) : e.symm.symm = e := by
  ext x; rfl

/-- Inversion `Equiv.symm` is a bijection on Lie–Rinehart equivalences. -/
theorem Equiv.symm_bijective {σ : A₁ ≃ₐ[R] A₂} :
    Function.Bijective (Equiv.symm : (L₁ ≃ₗ⁅σ⁆ L₂) → L₂ ≃ₗ⁅σ.symm⁆ L₁) :=
  Function.bijective_iff_has_inverse.mpr ⟨Equiv.symm, Equiv.symm_symm, Equiv.symm_symm⟩

@[simp] theorem Equiv.symm_refl :
    (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁).symm = Equiv.refl := by ext x; rfl

/-- Composition of Lie–Rinehart equivalences over `σ₁₂` and `σ₂₃`. -/
@[trans] def Equiv.trans {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) : L₁ ≃ₗ⁅σ₁₂.trans σ₂₃⁆ L₃ where
  toLieEquiv := e₁.toLieEquiv.trans e₂.toLieEquiv
  map_smul_apply' a x := by
    change e₂.toLieEquiv (e₁.toLieEquiv (a • x)) = σ₂₃ (σ₁₂ a) • e₂.toLieEquiv (e₁.toLieEquiv x)
    rw [e₁.map_smul_apply', e₂.map_smul_apply']
  apply_lie' a x := by
    change σ₂₃ (σ₁₂ ⁅x, a⁆) = ⁅e₂.toLieEquiv (e₁.toLieEquiv x), σ₂₃ (σ₁₂ a)⁆
    rw [e₁.apply_lie', e₂.apply_lie']

@[simp, grind =] theorem Equiv.trans_apply {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) (x : L₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem Equiv.toHom_trans {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) :
    (e₁.trans e₂).toHom = e₁.toHom.comp e₂.toHom := rfl

@[simp] theorem Equiv.refl_trans {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    Equiv.refl.trans e = e := by ext x; rfl

@[simp] theorem Equiv.trans_refl {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) :
    e.trans Equiv.refl = e := by ext x; rfl

/-- Composition of Lie–Rinehart equivalences is associative. -/
theorem Equiv.trans_assoc {A₄ L₄ : Type*} [CommRing A₄] [Algebra R A₄]
    [LieRing L₄] [Module A₄ L₄] [LieRingModule L₄ A₄] [LieAlgebra R L₄]
    {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃} {σ₃₄ : A₃ ≃ₐ[R] A₄}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) (e₃ : L₃ ≃ₗ⁅σ₃₄⁆ L₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

@[simp] theorem Equiv.symm_trans {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext x; rfl
end EquivGeneral

section EquivBasePreserving
variable {A : Type*} [CommRing A] [Algebra R A]
  [LieRing L₁] [Module A L₁] [LieRingModule L₁ A] [LieAlgebra R L₁]
  [LieRing L₂] [Module A L₂] [LieRingModule L₂ A] [LieAlgebra R L₂]

@[simp, grind =] theorem Equiv.apply_lie_refl
    (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) (a : A) (x : L₁) :
    ⁅e x, a⁆ = ⁅x, a⁆ := (e.apply_lie' a x).symm

@[simp] theorem Equiv.self_trans_symm (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) :
    e.trans e.symm = Equiv.refl := by ext x; exact e.symm_apply_apply x

@[simp] theorem Equiv.symm_trans_self (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) :
    e.symm.trans e = Equiv.refl := by ext y; exact e.apply_symm_apply y

/-- Base-preserving Lie–Rinehart equivalence upgraded from a bijective base-preserving morphism. -/
noncomputable def Equiv.ofBijective (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (hf : Function.Bijective f) :
    L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂ where
  toLieEquiv := { LinearEquiv.ofBijective (f.toLieHom : L₁ →ₗ[R] L₂) hf with
    toFun := f, map_lie' := fun {x y} ↦ f.map_lie x y }
  map_smul_apply' a x := f.map_smul_id a x
  apply_lie' a x := f.apply_lie a x

@[simp, grind =] theorem Equiv.ofBijective_apply (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (hf : Function.Bijective f) (x : L₁) : Equiv.ofBijective f hf x = f x := rfl

/-- Underlying `A`-linear equivalence of a base-preserving Lie–Rinehart equivalence. -/
def Equiv.toLinearEquiv (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) : L₁ ≃ₗ[A] L₂ where
  toFun := e; invFun := e.symm; map_add' := e.map_add
  map_smul' a x := e.map_smul_apply a x
  left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply

@[simp, grind =] theorem Equiv.toLinearEquiv_apply
    (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) (x : L₁) : Equiv.toLinearEquiv e x = e x := rfl

@[simp, grind =] theorem Equiv.toLinearEquiv_symm_apply
    (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) (y : L₂) :
    (Equiv.toLinearEquiv e).symm y = e.symm y := rfl

@[simp] theorem Equiv.toLinearEquiv_refl :
    Equiv.toLinearEquiv (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₁) =
      LinearEquiv.refl A L₁ := by ext x; rfl

@[simp] theorem Equiv.toLinearEquiv_symm (e : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂) :
    Equiv.toLinearEquiv e.symm = (Equiv.toLinearEquiv e).symm := by ext y; rfl

@[simp] theorem Equiv.toLinearEquiv_trans {L₃ : Type*} [LieRing L₃] [Module A L₃]
    [LieRingModule L₃ A] [LieAlgebra R L₃] (e₁ : L₁ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₂)
    (e₂ : L₂ ≃ₗ⁅(AlgEquiv.refl : A ≃ₐ[R] A)⁆ L₃) :
    Equiv.toLinearEquiv (e₁.trans e₂) =
      (Equiv.toLinearEquiv e₁).trans (Equiv.toLinearEquiv e₂) := by ext x; rfl
end EquivBasePreserving
end Equiv
end LieRinehartAlgebra
