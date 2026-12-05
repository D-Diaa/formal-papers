module

public import Mathlib.Algebra.NonAssoc.PreLie.Basic
public import PaperLib.Algebra.NonAssociative.BiHomAlgebra.Dendriform
import Mathlib.Tactic.Ring

/-!
# BiHom-Pre-Lie Algebras, Yau Twisting, and the BiHom-Dendriform Bridge

Foundational theory of left BiHom-pre-Lie algebras over a commutative ring `R`, extending
`PaperLib.BiHomModule` with an `R`-bilinear multiplication `mul` (`⋆`), multiplicativity,
regularity, the twisted BiHom-associator, morphisms and equivalences, embeddings from ordinary left
pre-Lie algebras, Yau twisting, and the canonical left BiHom-pre-Lie structure induced by a regular
BiHom-dendriform algebra.

## Main declarations

- `PaperLib.BiHomPreLieAlgebra`, `PaperLib.BiHomPreLieAlgebra.IsMultiplicative`,
  `PaperLib.BiHomPreLieAlgebra.IsRegular`, `PaperLib.BiHomPreLieAlgebra.biHomAssociator`,
  `PaperLib.BiHomPreLieAlgebra.IsLeftBiHomPreLie`: carrier, multiplicativity, regularity
  (`leftInv_mul`, `rightInv_mul`), twisted associator, and left BiHom-pre-Lie axiom.
- `PaperLib.BiHomPreLieHom`, `PaperLib.BiHomPreLieEquiv`: morphisms and equivalences of
  BiHom-pre-Lie algebras.
- `PaperLib.BiHomPreLieAlgebra.ofLeftPreLieAlgebra`, `PaperLib.BiHomPreLieAlgebra.yauTwist`:
  embedding of ordinary left pre-Lie algebras and Yau twisting along commuting endomorphisms.
- `PaperLib.BiHomDendriformAlgebra.leftPreLieMul`,
  `PaperLib.BiHomDendriformAlgebra.toBiHomPreLie`,
  `PaperLib.BiHomDendriformAlgebra.instIsLeftBiHomPreLieToBiHomPreLie`,
  `PaperLib.BiHomDendriformHom.toBiHomPreLieHom`: regular BiHom-dendriform bridge and
  functoriality.
- `PaperLib.BiHomPreLieAlgebra.Examples`: concrete nontrivial positive and negative witnesses on
  `ℤ × ℤ`.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. BiHom-Pre-Lie Algebras, Multiplicativity, Regularity, and Axioms -/

section BiHomPreLieAlgebra

/-- A *BiHom-pre-Lie algebra* carrier over a commutative ring `R` is a `BiHomModule` `(L, α, β)`
equipped with an `R`-bilinear multiplication `mul : L →ₗ[R] L →ₗ[R] L`. Multiplicativity,
regularity, and the left BiHom-pre-Lie identity are recorded separately via typeclasses. -/
@[ext]
structure BiHomPreLieAlgebra (R : Type u) (L : Type v) [CommRing R] [AddCommGroup L]
    [Module R L] extends BiHomModule R L where
  /-- The `R`-bilinear multiplication map `x ⋆ y`. -/
  mul : L →ₗ[R] L →ₗ[R] L

namespace BiHomPreLieAlgebra
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

/-- Inhabited instance on `BiHomPreLieAlgebra R L` given by identity twists and zero product. -/
instance instInhabited : Inhabited (BiHomPreLieAlgebra R L) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id
     comm_twist' := fun _ ↦ rfl, mul := 0 }⟩

/-- A BiHom-pre-Lie algebra `H` is *multiplicative* if both twisting maps preserve `mul`. -/
class IsMultiplicative (H : BiHomPreLieAlgebra R L) : Prop where
  /-- Multiplicativity of `α`: `α(x ⋆ y) = α(x) ⋆ α(y)`. -/
  map_mul_left : ∀ x y : L, H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β`: `β(x ⋆ y) = β(x) ⋆ β(y)`. -/
  map_mul_right : ∀ x y : L, H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y)

/-- Characterization of `BiHomPreLieAlgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : BiHomPreLieAlgebra R L) :
    H.IsMultiplicative ↔
      (∀ x y : L, H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y)) ∧
      (∀ x y : L, H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y)) :=
  ⟨fun h ↦ ⟨h.map_mul_left, h.map_mul_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- Multiplicativity of `leftTwist` on a multiplicative BiHom-pre-Lie algebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_mul {H : BiHomPreLieAlgebra R L}
    [H.IsMultiplicative] (x y : L) :
    H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y) :=
  IsMultiplicative.map_mul_left x y

/-- Multiplicativity of `rightTwist` on a multiplicative BiHom-pre-Lie algebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_mul {H : BiHomPreLieAlgebra R L}
    [H.IsMultiplicative] (x y : L) :
    H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y) :=
  IsMultiplicative.map_mul_right x y

/-- A BiHom-pre-Lie algebra `H` is *regular* if it is multiplicative and both twisting maps are
bijective. -/
class IsRegular (H : BiHomPreLieAlgebra R L) : Prop extends
    H.IsMultiplicative, H.toBiHomModule.IsRegular

/-- Characterization of `BiHomPreLieAlgebra.IsRegular`. -/
@[grind =] theorem isRegular_iff (H : BiHomPreLieAlgebra R L) :
    H.IsRegular ↔ H.IsMultiplicative ∧ H.toBiHomModule.IsRegular :=
  ⟨fun h ↦ ⟨h.toIsMultiplicative, h.toIsRegular⟩, fun ⟨hm, hr⟩ ↦ { hm, hr with }⟩

private theorem inv_mul (tw inv : L →ₗ[R] L) (mul : L →ₗ[R] L →ₗ[R] L)
    (hinj : Function.Injective tw) (htw : ∀ x : L, tw (inv x) = x)
    (hmul : ∀ x y : L, tw (mul x y) = mul (tw x) (tw y)) (x y : L) :
    inv (mul x y) = mul (inv x) (inv y) := hinj (by rw [htw, hmul, htw, htw])

/-- The left inverse `α⁻¹` of a regular BiHom-pre-Lie algebra preserves `mul`. -/
theorem IsRegular.leftInv_mul {H : BiHomPreLieAlgebra R L} [h : H.IsRegular] (x y : L) :
    H.toBiHomModule.leftInv (H.mul x y) =
      H.mul (H.toBiHomModule.leftInv x) (H.toBiHomModule.leftInv y) :=
  inv_mul H.leftTwist _ _ h.bijective_leftTwist.injective
    H.toBiHomModule.leftTwist_leftInv IsMultiplicative.leftTwist_mul x y

/-- The right inverse `β⁻¹` of a regular BiHom-pre-Lie algebra preserves `mul`. -/
theorem IsRegular.rightInv_mul {H : BiHomPreLieAlgebra R L} [h : H.IsRegular] (x y : L) :
    H.toBiHomModule.rightInv (H.mul x y) =
      H.mul (H.toBiHomModule.rightInv x) (H.toBiHomModule.rightInv y) :=
  inv_mul H.rightTwist _ _ h.bijective_rightTwist.injective
    H.toBiHomModule.rightTwist_rightInv IsMultiplicative.rightTwist_mul x y

section Assoc
variable (H : BiHomPreLieAlgebra R L)

/-- The twisted *BiHom-pre-Lie associator*
`(x, y, z) ↦ α(β(x)) ⋆ (α(y) ⋆ z) - (β(x) ⋆ α(y)) ⋆ β(z)`. -/
def biHomAssociator (x y z : L) : L :=
  H.mul (H.leftTwist (H.rightTwist x)) (H.mul (H.leftTwist y) z) -
    H.mul (H.mul (H.rightTwist x) (H.leftTwist y)) (H.rightTwist z)

/-- Definitional unfolding of `BiHomPreLieAlgebra.biHomAssociator`. -/
theorem biHomAssociator_def (x y z : L) : H.biHomAssociator x y z =
    H.mul (H.leftTwist (H.rightTwist x)) (H.mul (H.leftTwist y) z) -
      H.mul (H.mul (H.rightTwist x) (H.leftTwist y)) (H.rightTwist z) := by rfl

/-- Additivity of `biHomAssociator` in its first argument. -/
theorem biHomAssociator_add_left (x₁ x₂ y z : L) :
    H.biHomAssociator (x₁ + x₂) y z = H.biHomAssociator x₁ y z + H.biHomAssociator x₂ y z := by
  simp only [biHomAssociator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `biHomAssociator` in its second argument. -/
theorem biHomAssociator_add_mid (x y₁ y₂ z : L) :
    H.biHomAssociator x (y₁ + y₂) z = H.biHomAssociator x y₁ z + H.biHomAssociator x y₂ z := by
  simp only [biHomAssociator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `biHomAssociator` in its third argument. -/
theorem biHomAssociator_add_right (x y z₁ z₂ : L) :
    H.biHomAssociator x y (z₁ + z₂) = H.biHomAssociator x y z₁ + H.biHomAssociator x y z₂ := by
  simp only [biHomAssociator_def, map_add]; abel

/-- Vanishing of `biHomAssociator` at `0` in its first argument. -/
@[simp] theorem biHomAssociator_zero_left (y z : L) : H.biHomAssociator 0 y z = 0 := by
  simp [biHomAssociator_def]

/-- Vanishing of `biHomAssociator` at `0` in its second argument. -/
@[simp] theorem biHomAssociator_zero_mid (x z : L) : H.biHomAssociator x 0 z = 0 := by
  simp [biHomAssociator_def]

/-- Vanishing of `biHomAssociator` at `0` in its third argument. -/
@[simp] theorem biHomAssociator_zero_right (x y : L) : H.biHomAssociator x y 0 = 0 := by
  simp [biHomAssociator_def]
end Assoc

/-- A BiHom-pre-Lie algebra carrier `H` is a *left BiHom-pre-Lie algebra* if its twisted
associator `α(β(x)) ⋆ (α(y) ⋆ z) - (β(x) ⋆ α(y)) ⋆ β(z)` is symmetric in `x` and `y`. -/
class IsLeftBiHomPreLie (H : BiHomPreLieAlgebra R L) : Prop where
  /-- Left BiHom-pre-Lie identity:
  `α(β(x)) ⋆ (α(y) ⋆ z) - (β(x) ⋆ α(y)) ⋆ β(z) = α(β(y)) ⋆ (α(x) ⋆ z) - (β(y) ⋆ α(x)) ⋆ β(z)`. -/
  left_symm (x y z : L) :
    H.mul (H.leftTwist (H.rightTwist x)) (H.mul (H.leftTwist y) z) -
      H.mul (H.mul (H.rightTwist x) (H.leftTwist y)) (H.rightTwist z) =
    H.mul (H.leftTwist (H.rightTwist y)) (H.mul (H.leftTwist x) z) -
      H.mul (H.mul (H.rightTwist y) (H.leftTwist x)) (H.rightTwist z)

/-- Characterization of `BiHomPreLieAlgebra.IsLeftBiHomPreLie`. -/
@[grind =] theorem isLeftBiHomPreLie_iff (H : BiHomPreLieAlgebra R L) :
    H.IsLeftBiHomPreLie ↔
      ∀ x y z : L,
        H.mul (H.leftTwist (H.rightTwist x)) (H.mul (H.leftTwist y) z) -
          H.mul (H.mul (H.rightTwist x) (H.leftTwist y)) (H.rightTwist z) =
        H.mul (H.leftTwist (H.rightTwist y)) (H.mul (H.leftTwist x) z) -
          H.mul (H.mul (H.rightTwist y) (H.leftTwist x)) (H.rightTwist z) :=
  ⟨fun h ↦ h.left_symm, fun h ↦ ⟨h⟩⟩

/-- Left symmetry of `biHomAssociator` in a left BiHom-pre-Lie algebra. -/
theorem IsLeftBiHomPreLie.biHomAssociator_symm {H : BiHomPreLieAlgebra R L}
    [h : H.IsLeftBiHomPreLie] (x y z : L) : H.biHomAssociator x y z = H.biHomAssociator y x z :=
  h.left_symm x y z

/-- Characterization of `IsLeftBiHomPreLie` in terms of `biHomAssociator`. -/
theorem isLeftBiHomPreLie_iff_biHomAssociator (H : BiHomPreLieAlgebra R L) :
    H.IsLeftBiHomPreLie ↔ ∀ x y z : L, H.biHomAssociator x y z = H.biHomAssociator y x z :=
  isLeftBiHomPreLie_iff H

end BiHomPreLieAlgebra
end BiHomPreLieAlgebra

/-! ### 2. Morphisms and Equivalences of BiHom-Pre-Lie Algebras -/

/-- A morphism of BiHom-pre-Lie algebras `f : H₁ → H₂` is a BiHom-module morphism preserving
`mul`. -/
structure BiHomPreLieHom {R : Type u} [CommRing R]
    {L : Type v} [AddCommGroup L] [Module R L] {L' : Type w} [AddCommGroup L'] [Module R L']
    (H₁ : BiHomPreLieAlgebra R L) (H₂ : BiHomPreLieAlgebra R L') extends
    BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of multiplication: `f (x ⋆ y) = f x ⋆ f y`. -/
  map_mul' : ∀ x y : L, toLinearMap (H₁.mul x y) = H₂.mul (toLinearMap x) (toLinearMap y)

namespace BiHomPreLieHom
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
  {L' : Type w} [AddCommGroup L'] [Module R L']
  {L'' : Type*} [AddCommGroup L''] [Module R L'']
  {H₁ : BiHomPreLieAlgebra R L} {H₂ : BiHomPreLieAlgebra R L'}
  {H₃ : BiHomPreLieAlgebra R L''}

/-- Coercion of a BiHom-pre-Lie morphism to a function `L → L'`. -/
instance instFunLike : FunLike (BiHomPreLieHom H₁ H₂) L L' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- `R`-linear map class instance on `BiHomPreLieHom H₁ H₂`. -/
instance instLinearMapClass : LinearMapClass (BiHomPreLieHom H₁ H₂) R L L' where
  map_add f := f.toLinearMap.map_add; map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two BiHom-pre-Lie morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : BiHomPreLieHom H₁ H₂} (h : ∀ x : L, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `R`-linear map of a BiHom-pre-Lie morphism. -/
theorem toLinearMap_apply (f : BiHomPreLieHom H₁ H₂) (x : L) : f.toLinearMap x = f x := by rfl

/-- Evaluation of a BiHom-pre-Lie morphism constructed via `mk`. -/
@[simp, grind =] theorem mk_apply (f : BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule)
    (hm : ∀ x y : L, f (H₁.mul x y) = H₂.mul (f x) (f y)) (x : L) :
    (BiHomPreLieHom.mk f hm) x = f x := by rfl

section Lemmas
variable (f : BiHomPreLieHom H₁ H₂)
/-- A BiHom-pre-Lie morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : L) : f (H₁.leftTwist x) = H₂.leftTwist (f x) :=
  f.map_leftTwist' x

/-- A BiHom-pre-Lie morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : L) : f (H₁.rightTwist x) = H₂.rightTwist (f x) :=
  f.map_rightTwist' x

/-- A BiHom-pre-Lie morphism preserves `mul`. -/
@[simp, grind =] theorem map_mul (x y : L) : f (H₁.mul x y) = H₂.mul (f x) (f y) :=
  f.map_mul' x y

/-- A BiHom-pre-Lie morphism preserves `biHomAssociator`. -/
theorem map_biHomAssociator (x y z : L) :
    f (H₁.biHomAssociator x y z) = H₂.biHomAssociator (f x) (f y) (f z) := by
  simp [BiHomPreLieAlgebra.biHomAssociator_def]
end Lemmas

/-- Identity morphism on a BiHom-pre-Lie algebra. -/
def id (H : BiHomPreLieAlgebra R L) : BiHomPreLieHom H H where
  toBiHomModuleHom := BiHomModuleHom.id H.toBiHomModule; map_mul' _ _ := rfl

/-- Definitional unfolding of `BiHomPreLieHom.id`. -/
theorem id_def (H : BiHomPreLieAlgebra R L) :
    id H = ⟨BiHomModuleHom.id H.toBiHomModule, fun _ _ ↦ rfl⟩ := by rfl

/-- Evaluation of `BiHomPreLieHom.id`. -/
@[simp, grind =] theorem id_apply (H : BiHomPreLieAlgebra R L) (x : L) :
    BiHomPreLieHom.id H x = x := by rfl

/-- Composition of BiHom-pre-Lie morphisms. -/
def comp (g : BiHomPreLieHom H₂ H₃) (f : BiHomPreLieHom H₁ H₂) :
    BiHomPreLieHom H₁ H₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_mul' x y := by change g (f (H₁.mul x y)) = H₃.mul (g (f x)) (g (f y)); simp

/-- Definitional unfolding of the linear map underlying `g.comp f`. -/
theorem comp_toLinearMap (g : BiHomPreLieHom H₂ H₃) (f : BiHomPreLieHom H₁ H₂) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

/-- Evaluation of a composition of BiHom-pre-Lie morphisms. -/
@[simp, grind =] theorem comp_apply (g : BiHomPreLieHom H₂ H₃) (f : BiHomPreLieHom H₁ H₂)
    (x : L) : (g.comp f) x = g (f x) := by rfl

/-- Associativity of composition of BiHom-pre-Lie morphisms. -/
theorem comp_assoc {L''' : Type*} [AddCommGroup L'''] [Module R L''']
    {H₄ : BiHomPreLieAlgebra R L'''} (h : BiHomPreLieHom H₃ H₄)
    (g : BiHomPreLieHom H₂ H₃) (f : BiHomPreLieHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Left identity law for composition of BiHom-pre-Lie morphisms. -/
@[simp, grind =] theorem id_comp (f : BiHomPreLieHom H₁ H₂) : (id H₂).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity law for composition of BiHom-pre-Lie morphisms. -/
@[simp, grind =] theorem comp_id (f : BiHomPreLieHom H₁ H₂) : f.comp (id H₁) = f :=
  ext fun _ ↦ rfl

end BiHomPreLieHom

/-- An equivalence (isomorphism) of BiHom-pre-Lie algebras. -/
structure BiHomPreLieEquiv {R : Type u} [CommRing R]
    {L : Type v} [AddCommGroup L] [Module R L] {L' : Type w} [AddCommGroup L'] [Module R L']
    (H₁ : BiHomPreLieAlgebra R L) (H₂ : BiHomPreLieAlgebra R L') extends
    BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of multiplication: `e (x ⋆ y) = e x ⋆ e y`. -/
  map_mul' : ∀ x y : L, toLinearEquiv (H₁.mul x y) = H₂.mul (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomPreLieEquiv
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
  {L' : Type w} [AddCommGroup L'] [Module R L']
  {L'' : Type*} [AddCommGroup L''] [Module R L'']
  {H₁ : BiHomPreLieAlgebra R L} {H₂ : BiHomPreLieAlgebra R L'}
  {H₃ : BiHomPreLieAlgebra R L''}

/-- Coercion of a BiHom-pre-Lie equivalence to a function `L → L'`. -/
instance instFunLike : FunLike (BiHomPreLieEquiv H₁ H₂) L L' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- `R`-linear map class instance on `BiHomPreLieEquiv H₁ H₂`. -/
instance instLinearMapClass : LinearMapClass (BiHomPreLieEquiv H₁ H₂) R L L' where
  map_add e := e.toLinearEquiv.map_add; map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two BiHom-pre-Lie equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : BiHomPreLieEquiv H₁ H₂} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of the underlying `R`-linear equivalence of a BiHom-pre-Lie equivalence. -/
theorem toLinearEquiv_apply (e : BiHomPreLieEquiv H₁ H₂) (x : L) :
    e.toLinearEquiv x = e x := by rfl

/-- Evaluation of a BiHom-pre-Lie equivalence constructed via `mk`. -/
@[simp, grind =] theorem mk_apply (e : BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule)
    (hm : ∀ x y : L, e (H₁.mul x y) = H₂.mul (e x) (e y)) (x : L) :
    (BiHomPreLieEquiv.mk e hm) x = e x := by rfl

/-- Reflexive equivalence on a BiHom-pre-Lie algebra. -/
def refl (H : BiHomPreLieAlgebra R L) : BiHomPreLieEquiv H H where
  toLinearEquiv := LinearEquiv.refl R L
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl; map_mul' _ _ := rfl

/-- Definitional unfolding of `BiHomPreLieEquiv.refl`. -/
theorem refl_def (H : BiHomPreLieAlgebra R L) : refl H =
    { toLinearEquiv := LinearEquiv.refl R L, map_leftTwist' := fun _ ↦ rfl
      map_rightTwist' := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl } := by rfl

/-- Evaluation of the reflexive BiHom-pre-Lie equivalence. -/
@[simp, grind =] theorem refl_apply (H : BiHomPreLieAlgebra R L) (x : L) :
    refl H x = x := by rfl

/-- Inverse of a BiHom-pre-Lie equivalence. -/
def symm (e : BiHomPreLieEquiv H₁ H₂) : BiHomPreLieEquiv H₂ H₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.mul x y)) =
      e.toLinearEquiv (H₁.mul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    simp only [LinearEquiv.apply_symm_apply, e.map_mul'])

/-- Definitional unfolding of the linear equivalence underlying `e.symm`. -/
theorem symm_toLinearEquiv (e : BiHomPreLieEquiv H₁ H₂) :
    e.symm.toLinearEquiv = e.toLinearEquiv.symm := by rfl

/-- Inverse of the reflexive BiHom-pre-Lie equivalence is itself. -/
@[simp, grind =] theorem symm_refl (H : BiHomPreLieAlgebra R L) : (refl H).symm = refl H :=
  ext fun _ ↦ rfl

section Lemmas
variable (e : BiHomPreLieEquiv H₁ H₂)
/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =] theorem symm_apply_apply (x : L) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =] theorem apply_symm_apply (y : L') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Double inverse of a BiHom-pre-Lie equivalence is the original equivalence. -/
@[simp, grind =] theorem symm_symm : e.symm.symm = e := ext fun _ ↦ rfl

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : L) : e (H₁.leftTwist x) = H₂.leftTwist (e x) :=
  e.map_leftTwist' x

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : L) : e (H₁.rightTwist x) = H₂.rightTwist (e x) :=
  e.map_rightTwist' x

/-- Preservation of `mul`. -/
@[simp, grind =] theorem map_mul (x y : L) : e (H₁.mul x y) = H₂.mul (e x) (e y) :=
  e.map_mul' x y

/-- Underlying BiHom-pre-Lie morphism of a BiHom-pre-Lie equivalence. -/
def toBiHomPreLieHom : BiHomPreLieHom H₁ H₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom; map_mul' := e.map_mul'

/-- Definitional unfolding of `BiHomPreLieEquiv.toBiHomPreLieHom`. -/
theorem toBiHomPreLieHom_def : e.toBiHomPreLieHom =
    { toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom
      map_mul' := e.map_mul' } := by rfl

/-- Evaluation of `e.toBiHomPreLieHom`. -/
@[simp, grind =] theorem toBiHomPreLieHom_apply (x : L) : e.toBiHomPreLieHom x = e x := by rfl
end Lemmas

/-- Composition of BiHom-pre-Lie equivalences. -/
def trans (e₁ : BiHomPreLieEquiv H₁ H₂) (e₂ : BiHomPreLieEquiv H₂ H₃) :
    BiHomPreLieEquiv H₁ H₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_leftTwist' x := by change e₂ (e₁ (H₁.leftTwist x)) = H₃.leftTwist (e₂ (e₁ x)); simp
  map_rightTwist' x := by change e₂ (e₁ (H₁.rightTwist x)) = H₃.rightTwist (e₂ (e₁ x)); simp
  map_mul' x y := by change e₂ (e₁ (H₁.mul x y)) = H₃.mul (e₂ (e₁ x)) (e₂ (e₁ y)); simp

/-- Definitional unfolding of the linear equivalence underlying `e₁.trans e₂`. -/
theorem trans_toLinearEquiv (e₁ : BiHomPreLieEquiv H₁ H₂) (e₂ : BiHomPreLieEquiv H₂ H₃) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := by rfl

/-- Evaluation of a composition of BiHom-pre-Lie equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : BiHomPreLieEquiv H₁ H₂)
    (e₂ : BiHomPreLieEquiv H₂ H₃) (x : L) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Associativity of composition of BiHom-pre-Lie equivalences. -/
theorem trans_assoc {L''' : Type*} [AddCommGroup L'''] [Module R L''']
    {H₄ : BiHomPreLieAlgebra R L'''} (e₁ : BiHomPreLieEquiv H₁ H₂)
    (e₂ : BiHomPreLieEquiv H₂ H₃) (e₃ : BiHomPreLieEquiv H₃ H₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := ext fun _ ↦ rfl

/-- Left identity law for composition of BiHom-pre-Lie equivalences. -/
@[simp, grind =] theorem refl_trans (e : BiHomPreLieEquiv H₁ H₂) : (refl H₁).trans e = e :=
  ext fun _ ↦ rfl

/-- Right identity law for composition of BiHom-pre-Lie equivalences. -/
@[simp, grind =] theorem trans_refl (e : BiHomPreLieEquiv H₁ H₂) : e.trans (refl H₂) = e :=
  ext fun _ ↦ rfl

/-- A bijective BiHom-pre-Lie morphism induces a BiHom-pre-Lie equivalence. -/
noncomputable def ofBijective (f : BiHomPreLieHom H₁ H₂) (hf : Function.Bijective f) :
    BiHomPreLieEquiv H₁ H₂ where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_leftTwist' := f.map_leftTwist'; map_rightTwist' := f.map_rightTwist'
  map_mul' := f.map_mul'

/-- Definitional unfolding of the linear equivalence underlying `ofBijective f hf`. -/
theorem ofBijective_toLinearEquiv (f : BiHomPreLieHom H₁ H₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toLinearEquiv = LinearEquiv.ofBijective f.toLinearMap hf := by rfl

/-- Evaluation of `BiHomPreLieEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : BiHomPreLieHom H₁ H₂)
    (hf : Function.Bijective f) (x : L) : ofBijective f hf x = f x := by rfl

end BiHomPreLieEquiv

/-! ### 3. Ordinary Left Pre-Lie Algebras and Yau Twisting -/

namespace BiHomPreLieAlgebra

section Ordinary
variable (R : Type u) (L : Type v) [CommRing R] [LeftPreLieRing L] [LeftPreLieAlgebra R L]

/-- Embedding of an ordinary `LeftPreLieAlgebra R L` into `BiHomPreLieAlgebra R L` with
identity twisting maps `leftTwist = id` and `rightTwist = id`. -/
def ofLeftPreLieAlgebra : BiHomPreLieAlgebra R L where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id
  comm_twist' _ := rfl; mul := LinearMap.mul R L

/-- Definitional unfolding of `BiHomPreLieAlgebra.ofLeftPreLieAlgebra`. -/
theorem ofLeftPreLieAlgebra_def : ofLeftPreLieAlgebra R L =
    { leftTwist := LinearMap.id, rightTwist := LinearMap.id
      comm_twist' := fun _ ↦ rfl, mul := LinearMap.mul R L } := by rfl

/-- Evaluation of `leftTwist` on `ofLeftPreLieAlgebra R L`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_leftTwist_apply (x : L) :
    (ofLeftPreLieAlgebra R L).leftTwist x = x := by rfl

/-- Evaluation of `rightTwist` on `ofLeftPreLieAlgebra R L`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_rightTwist_apply (x : L) :
    (ofLeftPreLieAlgebra R L).rightTwist x = x := by rfl

/-- Evaluation of `mul` on `ofLeftPreLieAlgebra R L`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_mul_apply (x y : L) :
    (ofLeftPreLieAlgebra R L).mul x y = x * y := by rfl

/-- Evaluation of `biHomAssociator` on `ofLeftPreLieAlgebra R L`. -/
@[simp, grind =] theorem ofLeftPreLieAlgebra_biHomAssociator (x y z : L) :
    (ofLeftPreLieAlgebra R L).biHomAssociator x y z = -associator x y z := by
  rw [biHomAssociator_def, associator_apply]
  simp [neg_sub]

/-- `ofLeftPreLieAlgebra R L` is multiplicative. -/
instance instIsMultiplicativeOfLeftPreLieAlgebra :
    (ofLeftPreLieAlgebra R L).IsMultiplicative where
  map_mul_left _ _ := rfl; map_mul_right _ _ := rfl

/-- `ofLeftPreLieAlgebra R L` is regular. -/
instance instIsRegularOfLeftPreLieAlgebra : (ofLeftPreLieAlgebra R L).IsRegular where
  toIsMultiplicative := instIsMultiplicativeOfLeftPreLieAlgebra R L
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id

/-- `ofLeftPreLieAlgebra R L` satisfies `IsLeftBiHomPreLie`. -/
instance instIsLeftBiHomPreLieOfLeftPreLieAlgebra :
    (ofLeftPreLieAlgebra R L).IsLeftBiHomPreLie where
  left_symm x y z := by
    change (ofLeftPreLieAlgebra R L).biHomAssociator x y z =
      (ofLeftPreLieAlgebra R L).biHomAssociator y x z
    simp [LeftPreLieRing.assoc_symm x y z]

end Ordinary

section YauTwist
variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable (H : BiHomPreLieAlgebra R L) (α' β' : BiHomPreLieHom H H)

/-- **Yau twisting** of a BiHom-pre-Lie algebra `H = (L, ⋆, α, β)` along two commuting
BiHom-pre-Lie endomorphisms `α', β' : BiHomPreLieHom H H`: replaces `mul` by
`(x, y) ↦ α' x ⋆ β' y`, `leftTwist` by `α ∘ α'`, and `rightTwist` by `β ∘ β'`. -/
def yauTwist (hcomm : ∀ x : L, α' (β' x) = β' (α' x)) : BiHomPreLieAlgebra R L where
  leftTwist := H.leftTwist.comp α'.toLinearMap
  rightTwist := H.rightTwist.comp β'.toLinearMap
  comm_twist' x := by
    change H.leftTwist (α' (H.rightTwist (β' x))) = H.rightTwist (β' (H.leftTwist (α' x)))
    rw [α'.map_rightTwist, H.comm_twist, hcomm, ← β'.map_leftTwist]
  mul :=
    { toFun := fun x ↦ (H.mul (α' x)).comp β'.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }

variable (hcomm : ∀ x : L, α' (β' x) = β' (α' x))
/-- Definitional unfolding of `leftTwist` on `H.yauTwist α' β' hcomm`. -/
theorem yauTwist_leftTwist :
    (H.yauTwist α' β' hcomm).leftTwist = H.leftTwist.comp α'.toLinearMap := by rfl

/-- Definitional unfolding of `rightTwist` on `H.yauTwist α' β' hcomm`. -/
theorem yauTwist_rightTwist :
    (H.yauTwist α' β' hcomm).rightTwist = H.rightTwist.comp β'.toLinearMap := by rfl

/-- Evaluation of `leftTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_leftTwist_apply (x : L) :
    (H.yauTwist α' β' hcomm).leftTwist x = H.leftTwist (α' x) := by rfl

/-- Evaluation of `rightTwist` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_rightTwist_apply (x : L) :
    (H.yauTwist α' β' hcomm).rightTwist x = H.rightTwist (β' x) := by rfl

/-- Evaluation of `mul` on `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_mul_apply (x y : L) :
    (H.yauTwist α' β' hcomm).mul x y = H.mul (α' x) (β' y) := by rfl

/-- The BiHom-pre-Lie associator of `H.yauTwist α' β' hcomm` equals
`H.biHomAssociator (α' (α' (β' x))) (α' (α' (β' y))) (β' (β' z))`. -/
theorem yauTwist_biHomAssociator (x y z : L) :
    (H.yauTwist α' β' hcomm).biHomAssociator x y z =
      H.biHomAssociator (α' (α' (β' x))) (α' (α' (β' y))) (β' (β' z)) := by
  rw [biHomAssociator_def, biHomAssociator_def]
  simp only [yauTwist_mul_apply, yauTwist_leftTwist_apply, yauTwist_rightTwist_apply,
    α'.map_mul, β'.map_mul, α'.map_leftTwist, α'.map_rightTwist, β'.map_leftTwist,
    β'.map_rightTwist, hcomm]

/-- Yau twisting preserves multiplicativity. -/
instance isMultiplicative_yauTwist [H.IsMultiplicative] :
    (H.yauTwist α' β' hcomm).IsMultiplicative where
  map_mul_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_mul_apply, α'.map_mul,
      IsMultiplicative.leftTwist_mul, α'.map_leftTwist]
    rw [hcomm y, ← β'.map_leftTwist]
  map_mul_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_mul_apply, β'.map_mul,
      IsMultiplicative.rightTwist_mul, β'.map_rightTwist]
    rw [← hcomm x, ← α'.map_rightTwist]

/-- Yau twisting preserves `IsLeftBiHomPreLie`. -/
instance isLeftBiHomPreLie_yauTwist [h : H.IsLeftBiHomPreLie] :
    (H.yauTwist α' β' hcomm).IsLeftBiHomPreLie where
  left_symm x y z := by
    change (H.yauTwist α' β' hcomm).biHomAssociator x y z =
      (H.yauTwist α' β' hcomm).biHomAssociator y x z
    rw [yauTwist_biHomAssociator, yauTwist_biHomAssociator]
    exact h.biHomAssociator_symm _ _ _

/-- Yau twisting preserves regularity whenever both twisting endomorphisms `α', β'` are
bijective. -/
theorem yauTwist_isRegular [hr : H.IsRegular] (hα' : Function.Bijective α')
    (hβ' : Function.Bijective β') : (H.yauTwist α' β' hcomm).IsRegular where
  toIsMultiplicative := isMultiplicative_yauTwist H α' β' hcomm
  bijective_leftTwist := hr.bijective_leftTwist.comp hα'
  bijective_rightTwist := hr.bijective_rightTwist.comp hβ'

end YauTwist
end BiHomPreLieAlgebra

/-! ### 4. Regular BiHom-Dendriform to Left BiHom-Pre-Lie Bridge -/

namespace BiHomDendriformAlgebra
section PreLieBridge
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- The twisted left pre-Lie product `x ⋆ y = x ≻ y - α⁻¹(β(y)) ≺ α(β⁻¹(x))` on a regular
BiHom-dendriform algebra `H`. -/
noncomputable def leftPreLieMul (H : BiHomDendriformAlgebra R D) [H.IsRegular] :
    D →ₗ[R] D →ₗ[R] D where
  toFun x :=
    { toFun := fun y ↦ H.succ x y -
        H.prec (H.toBiHomModule.leftInv (H.rightTwist y))
          (H.leftTwist (H.toBiHomModule.rightInv x))
      map_add' := fun _ _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ by simp [smul_sub] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_sub]

/-- Definitional unfolding of `BiHomDendriformAlgebra.leftPreLieMul`. -/
theorem leftPreLieMul_def (H : BiHomDendriformAlgebra R D) [H.IsRegular] :
    H.leftPreLieMul =
      { toFun := fun x ↦
          { toFun := fun y ↦ H.succ x y -
              H.prec (H.toBiHomModule.leftInv (H.rightTwist y))
                (H.leftTwist (H.toBiHomModule.rightInv x))
            map_add' := fun _ _ ↦ by simp; abel
            map_smul' := fun _ _ ↦ by simp [smul_sub] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] } := by rfl

/-- Evaluation of `BiHomDendriformAlgebra.leftPreLieMul`. -/
@[simp, grind =] theorem leftPreLieMul_apply (H : BiHomDendriformAlgebra R D) [H.IsRegular]
    (x y : D) : H.leftPreLieMul x y = H.succ x y -
      H.prec (H.toBiHomModule.leftInv (H.rightTwist y))
        (H.leftTwist (H.toBiHomModule.rightInv x)) := by rfl

/-- The `BiHomPreLieAlgebra` induced by a regular BiHom-dendriform algebra `H` with
multiplication `H.leftPreLieMul` and the same twisting maps. -/
noncomputable def toBiHomPreLie (H : BiHomDendriformAlgebra R D) [H.IsRegular] :
    BiHomPreLieAlgebra R D where
  toBiHomModule := H.toBiHomModule
  mul := H.leftPreLieMul

/-- Definitional unfolding of `BiHomDendriformAlgebra.toBiHomPreLie`. -/
theorem toBiHomPreLie_def (H : BiHomDendriformAlgebra R D) [H.IsRegular] :
    H.toBiHomPreLie = { toBiHomModule := H.toBiHomModule, mul := H.leftPreLieMul } := by rfl

/-- Evaluation of `leftTwist` on `H.toBiHomPreLie`. -/
@[simp, grind =] theorem toBiHomPreLie_leftTwist_apply (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] (x : D) : H.toBiHomPreLie.leftTwist x = H.leftTwist x := by rfl

/-- Evaluation of `rightTwist` on `H.toBiHomPreLie`. -/
@[simp, grind =] theorem toBiHomPreLie_rightTwist_apply (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] (x : D) : H.toBiHomPreLie.rightTwist x = H.rightTwist x := by rfl

/-- Evaluation of `mul` on `H.toBiHomPreLie`. -/
@[simp, grind =] theorem toBiHomPreLie_mul_apply (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] (x y : D) : H.toBiHomPreLie.mul x y = H.leftPreLieMul x y := by rfl

/-- `H.toBiHomPreLie` is multiplicative for any regular BiHom-dendriform algebra `H`. -/
instance instIsMultiplicativeToBiHomPreLie (H : BiHomDendriformAlgebra R D) [H.IsRegular] :
    H.toBiHomPreLie.IsMultiplicative where
  map_mul_left x y := by
    simp only [toBiHomPreLie_leftTwist_apply, toBiHomPreLie_mul_apply, leftPreLieMul_apply,
      map_sub, IsMultiplicative.leftTwist_succ, IsMultiplicative.leftTwist_prec,
      H.toBiHomModule.leftTwist_leftInv, H.toBiHomModule.comm_rightInv_leftTwist,
      ← H.comm_twist y, H.toBiHomModule.leftInv_leftTwist]
  map_mul_right x y := by
    simp only [toBiHomPreLie_rightTwist_apply, toBiHomPreLie_mul_apply, leftPreLieMul_apply,
      map_sub, IsMultiplicative.rightTwist_succ, IsMultiplicative.rightTwist_prec,
      ← H.toBiHomModule.comm_leftInv_rightTwist, ← H.comm_twist,
      H.toBiHomModule.rightTwist_rightInv, H.toBiHomModule.rightInv_rightTwist]

/-- `H.toBiHomPreLie` is regular whenever `H` is regular. -/
instance instIsRegularToBiHomPreLie (H : BiHomDendriformAlgebra R D) [hr : H.IsRegular] :
    H.toBiHomPreLie.IsRegular where
  toIsMultiplicative := instIsMultiplicativeToBiHomPreLie H
  bijective_leftTwist := hr.bijective_leftTwist
  bijective_rightTwist := hr.bijective_rightTwist

private noncomputable def dendriformAssocSymmTerm (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] (a b c : D) : D :=
  H.succ (H.prec (H.rightTwist a) (H.leftTwist b)) (H.rightTwist c) +
  H.succ (H.prec (H.rightTwist b) (H.leftTwist a)) (H.rightTwist c) +
  H.prec (H.rightTwist (H.rightTwist (H.toBiHomModule.leftInv c)))
    (H.succ (H.leftTwist b) (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv a)))) +
  H.prec (H.rightTwist (H.rightTwist (H.toBiHomModule.leftInv c)))
    (H.succ (H.leftTwist a) (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv b)))) -
  H.succ (H.leftTwist (H.rightTwist a))
    (H.prec (H.rightTwist (H.toBiHomModule.leftInv c))
      (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv b)))) -
  H.succ (H.leftTwist (H.rightTwist b))
    (H.prec (H.rightTwist (H.toBiHomModule.leftInv c))
      (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv a))))

private theorem toBiHomPreLie_biHomAssociator_eq (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] [H.IsBiHomDendriform] (a b c : D) :
    H.toBiHomPreLie.biHomAssociator a b c = dendriformAssocSymmTerm H a b c := by
  rw [BiHomPreLieAlgebra.biHomAssociator_def]
  simp only [toBiHomPreLie_mul_apply, toBiHomPreLie_leftTwist_apply,
    toBiHomPreLie_rightTwist_apply, leftPreLieMul_apply, map_sub, LinearMap.sub_apply,
    IsRegular.leftInv_succ, IsRegular.leftInv_prec, IsRegular.rightInv_succ,
    IsRegular.rightInv_prec, IsMultiplicative.leftTwist_succ, IsMultiplicative.leftTwist_prec,
    IsMultiplicative.rightTwist_succ, IsMultiplicative.rightTwist_prec, ← H.comm_twist,
    H.toBiHomModule.comm_rightInv_leftTwist, H.toBiHomModule.comm_leftInv_rightTwist,
    H.toBiHomModule.leftInv_leftTwist, H.toBiHomModule.rightInv_rightTwist,
    H.toBiHomModule.rightTwist_rightInv]
  have hαα (x : D) : H.leftTwist (H.leftTwist x) =
      H.rightTwist (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv x))) := by
    rw [← H.comm_twist, ← H.comm_twist, H.toBiHomModule.rightTwist_rightInv]
  have h1 : H.succ (H.leftTwist (H.rightTwist a)) (H.succ (H.leftTwist b) c) =
      H.succ (H.prec (H.rightTwist a) (H.leftTwist b)) (H.rightTwist c) +
        H.succ (H.succ (H.rightTwist a) (H.leftTwist b)) (H.rightTwist c) :=
    IsBiHomDendriform.succ_succ (H.rightTwist a) (H.leftTwist b) c
  have h2 : H.prec (H.succ (H.rightTwist b) (H.rightTwist (H.toBiHomModule.leftInv c)))
      (H.leftTwist (H.leftTwist a)) =
      H.succ (H.leftTwist (H.rightTwist b))
        (H.prec (H.rightTwist (H.toBiHomModule.leftInv c))
          (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv a)))) := by
    conv_lhs => rw [hαα a]
    exact IsBiHomDendriform.prec_succ _ _ _
  have h3 : H.prec (H.prec (H.rightTwist (H.rightTwist (H.toBiHomModule.leftInv
        (H.toBiHomModule.leftInv c)))) (H.leftTwist b)) (H.leftTwist (H.leftTwist a)) =
      H.prec (H.rightTwist (H.rightTwist (H.toBiHomModule.leftInv c)))
        (H.prec (H.leftTwist b) (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv a)))) +
      H.prec (H.rightTwist (H.rightTwist (H.toBiHomModule.leftInv c)))
        (H.succ (H.leftTwist b) (H.leftTwist (H.leftTwist (H.toBiHomModule.rightInv a)))) := by
    conv_lhs => rw [hαα a]
    rw [IsBiHomDendriform.prec_prec, H.comm_twist, H.comm_twist,
      H.toBiHomModule.leftTwist_leftInv]
  rw [h1, h2, h3]
  unfold dendriformAssocSymmTerm
  abel

/-- Every regular BiHom-dendriform algebra induces a left BiHom-pre-Lie algebra under
`x ⋆ y = x ≻ y - α⁻¹(β(y)) ≺ α(β⁻¹(x))`. -/
instance instIsLeftBiHomPreLieToBiHomPreLie (H : BiHomDendriformAlgebra R D)
    [H.IsRegular] [H.IsBiHomDendriform] : H.toBiHomPreLie.IsLeftBiHomPreLie where
  left_symm x y z := by
    change H.toBiHomPreLie.biHomAssociator x y z = H.toBiHomPreLie.biHomAssociator y x z
    rw [toBiHomPreLie_biHomAssociator_eq, toBiHomPreLie_biHomAssociator_eq]
    unfold dendriformAssocSymmTerm
    abel

end PreLieBridge
end BiHomDendriformAlgebra

namespace BiHomDendriformHom
variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']

private theorem map_leftInv {H₁ : BiHomDendriformAlgebra R D} {H₂ : BiHomDendriformAlgebra R D'}
    [H₁.IsRegular] [hr₂ : H₂.IsRegular] (f : BiHomDendriformHom H₁ H₂) (x : D) :
    f (H₁.toBiHomModule.leftInv x) = H₂.toBiHomModule.leftInv (f x) := by
  apply hr₂.bijective_leftTwist.injective
  rw [← f.map_leftTwist, H₁.toBiHomModule.leftTwist_leftInv, H₂.toBiHomModule.leftTwist_leftInv]

private theorem map_rightInv {H₁ : BiHomDendriformAlgebra R D} {H₂ : BiHomDendriformAlgebra R D'}
    [H₁.IsRegular] [hr₂ : H₂.IsRegular] (f : BiHomDendriformHom H₁ H₂) (x : D) :
    f (H₁.toBiHomModule.rightInv x) = H₂.toBiHomModule.rightInv (f x) := by
  apply hr₂.bijective_rightTwist.injective
  rw [← f.map_rightTwist, H₁.toBiHomModule.rightTwist_rightInv,
    H₂.toBiHomModule.rightTwist_rightInv]

/-- The induced `BiHomPreLieHom` between the left BiHom-pre-Lie algebras of regular
BiHom-dendriform algebras. -/
noncomputable def toBiHomPreLieHom {H₁ : BiHomDendriformAlgebra R D}
    {H₂ : BiHomDendriformAlgebra R D'} [H₁.IsRegular] [H₂.IsRegular]
    (f : BiHomDendriformHom H₁ H₂) : BiHomPreLieHom H₁.toBiHomPreLie H₂.toBiHomPreLie where
  toBiHomModuleHom := f.toBiHomModuleHom
  map_mul' x y := by
    change f (H₁.toBiHomPreLie.mul x y) = H₂.toBiHomPreLie.mul (f x) (f y)
    rw [BiHomDendriformAlgebra.toBiHomPreLie_mul_apply,
      BiHomDendriformAlgebra.toBiHomPreLie_mul_apply,
      BiHomDendriformAlgebra.leftPreLieMul_apply,
      BiHomDendriformAlgebra.leftPreLieMul_apply, map_sub, f.map_succ, f.map_prec,
      map_leftInv, f.map_rightTwist, f.map_leftTwist, map_rightInv]

/-- Definitional unfolding of the linear map underlying `f.toBiHomPreLieHom`. -/
theorem toBiHomPreLieHom_toLinearMap {H₁ : BiHomDendriformAlgebra R D}
    {H₂ : BiHomDendriformAlgebra R D'} [H₁.IsRegular] [H₂.IsRegular]
    (f : BiHomDendriformHom H₁ H₂) :
    f.toBiHomPreLieHom.toLinearMap = f.toLinearMap := by rfl

/-- Evaluation of `f.toBiHomPreLieHom`. -/
@[simp, grind =] theorem toBiHomPreLieHom_apply {H₁ : BiHomDendriformAlgebra R D}
    {H₂ : BiHomDendriformAlgebra R D'} [H₁.IsRegular] [H₂.IsRegular]
    (f : BiHomDendriformHom H₁ H₂) (x : D) : f.toBiHomPreLieHom x = f x := by rfl

end BiHomDendriformHom

/-! ### 5. Concrete Nontrivial Witnesses on `ℤ × ℤ` -/

namespace BiHomPreLieAlgebra.Examples

/-- Left BiHom-pre-Lie algebra induced by the regular BiHom-dendriform witness
`BiHomDendriformAlgebra.Examples.signIdTwist` on `ℤ × ℤ`. -/
noncomputable def signIdPreLie : BiHomPreLieAlgebra ℤ (ℤ × ℤ) :=
  BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomPreLie

/-- Definitional unfolding of `signIdPreLie`. -/
theorem signIdPreLie_def :
    signIdPreLie = BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomPreLie := by rfl

/-- Evaluation of `leftTwist` on `signIdPreLie`. -/
@[simp, grind =] theorem signIdPreLie_leftTwist_apply (x : ℤ × ℤ) :
    signIdPreLie.leftTwist x = (x.1, -x.2) := by
  rw [signIdPreLie_def, BiHomDendriformAlgebra.toBiHomPreLie_leftTwist_apply]
  exact BiHomDendriformAlgebra.Examples.signIdTwist_leftTwist_apply x

/-- Evaluation of `rightTwist` on `signIdPreLie`. -/
@[simp, grind =] theorem signIdPreLie_rightTwist_apply (x : ℤ × ℤ) :
    signIdPreLie.rightTwist x = x := by
  rw [signIdPreLie_def, BiHomDendriformAlgebra.toBiHomPreLie_rightTwist_apply]
  exact BiHomDendriformAlgebra.Examples.signIdTwist_rightTwist_apply x

/-- Evaluation of `mul` on `signIdPreLie`. -/
@[simp, grind =] theorem signIdPreLie_mul_apply (x y : ℤ × ℤ) :
    signIdPreLie.mul x y = (x.1 * y.1, 0) := by
  have h1 : BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomModule.leftInv
      (BiHomDendriformAlgebra.Examples.signIdTwist.rightTwist y) = (y.1, -y.2) := by
    apply BiHomDendriformAlgebra.Examples.instIsRegularSignIdTwist.bijective_leftTwist.injective
    rw [BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomModule.leftTwist_leftInv]
    simp
  have h2 : BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomModule.rightInv x = x := by
    apply BiHomDendriformAlgebra.Examples.instIsRegularSignIdTwist.bijective_rightTwist.injective
    rw [BiHomDendriformAlgebra.Examples.signIdTwist.toBiHomModule.rightTwist_rightInv]
    simp
  rw [signIdPreLie_def, BiHomDendriformAlgebra.toBiHomPreLie_mul_apply,
    BiHomDendriformAlgebra.leftPreLieMul_apply, h1, h2]
  ext <;> simp [mul_comm]

/-- `signIdPreLie` is regular. -/
instance instIsRegularSignIdPreLie : signIdPreLie.IsRegular :=
  BiHomDendriformAlgebra.instIsRegularToBiHomPreLie _

/-- `signIdPreLie` satisfies `IsLeftBiHomPreLie`. -/
instance instIsLeftBiHomPreLieSignIdPreLie : signIdPreLie.IsLeftBiHomPreLie :=
  BiHomDendriformAlgebra.instIsLeftBiHomPreLieToBiHomPreLie _

/-- The two twists of `signIdPreLie` are distinct (`α ≠ β`). -/
theorem signIdPreLie_leftTwist_ne_rightTwist :
    signIdPreLie.leftTwist ≠ signIdPreLie.rightTwist :=
  BiHomDendriformAlgebra.Examples.signIdTwist_leftTwist_ne_rightTwist

/-- Base non-associative untwisted left pre-Lie algebra on `ℤ × ℤ` with
`(x₁, x₂) ⋆₀ (y₁, y₂) = (2 x₁ y₁ + x₂ y₂, x₁ y₂)`. -/
def skewBase : BiHomPreLieAlgebra ℤ (ℤ × ℤ) where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id; comm_twist' _ := rfl
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2)
          map_add' := fun _ _ ↦ by ext <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring }

/-- Evaluation of `leftTwist` on `skewBase`. -/
@[simp, grind =] theorem skewBase_leftTwist_apply (x : ℤ × ℤ) :
    skewBase.leftTwist x = x := by rfl

/-- Evaluation of `rightTwist` on `skewBase`. -/
@[simp, grind =] theorem skewBase_rightTwist_apply (x : ℤ × ℤ) :
    skewBase.rightTwist x = x := by rfl

/-- Evaluation of `mul` on `skewBase`. -/
@[simp, grind =] theorem skewBase_mul_apply (x y : ℤ × ℤ) :
    skewBase.mul x y = (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2) := by rfl

/-- `skewBase` is regular. -/
instance instIsRegularSkewBase : skewBase.IsRegular where
  map_mul_left _ _ := rfl; map_mul_right _ _ := rfl
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id

/-- `skewBase` satisfies `IsLeftBiHomPreLie`. -/
instance instIsLeftBiHomPreLieSkewBase : skewBase.IsLeftBiHomPreLie where
  left_symm x y z := by ext <;> simp <;> ring

/-- The involutive automorphism `(x₁, x₂) ↦ (x₁, -x₂)` as a BiHom-pre-Lie endomorphism of
`skewBase`. -/
def signNegHom : BiHomPreLieHom skewBase skewBase where
  toLinearMap :=
    { toFun := fun x ↦ (x.1, -x.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp }
  map_leftTwist' _ := rfl; map_rightTwist' _ := rfl
  map_mul' _ _ := by ext <;> simp

/-- Evaluation of `signNegHom`. -/
@[simp, grind =] theorem signNegHom_apply (x : ℤ × ℤ) : signNegHom x = (x.1, -x.2) := by rfl

/-- Nontrivial non-associative, non-ordinary-pre-Lie regular left BiHom-pre-Lie algebra on
`ℤ × ℤ` obtained by Yau twisting `skewBase` along `(id, σ)` with `σ(x₁, x₂) = (x₁, -x₂)`. -/
def skewNegTwist : BiHomPreLieAlgebra ℤ (ℤ × ℤ) :=
  skewBase.yauTwist (BiHomPreLieHom.id skewBase) signNegHom (fun _ ↦ by simp)

/-- Definitional unfolding of `skewNegTwist`. -/
theorem skewNegTwist_def : skewNegTwist =
    skewBase.yauTwist (BiHomPreLieHom.id skewBase) signNegHom (fun _ ↦ by simp) := by rfl

/-- Evaluation of `leftTwist` on `skewNegTwist`. -/
@[simp, grind =] theorem skewNegTwist_leftTwist_apply (x : ℤ × ℤ) :
    skewNegTwist.leftTwist x = x := by rfl

/-- Evaluation of `rightTwist` on `skewNegTwist`. -/
@[simp, grind =] theorem skewNegTwist_rightTwist_apply (x : ℤ × ℤ) :
    skewNegTwist.rightTwist x = (x.1, -x.2) := by rfl

/-- Evaluation of `mul` on `skewNegTwist`. -/
@[simp, grind =] theorem skewNegTwist_mul_apply (x y : ℤ × ℤ) :
    skewNegTwist.mul x y = (2 * x.1 * y.1 - x.2 * y.2, -(x.1 * y.2)) := by
  rw [skewNegTwist_def, yauTwist_mul_apply, BiHomPreLieHom.id_apply, signNegHom_apply,
    skewBase_mul_apply]
  ext <;> simp [sub_eq_add_neg]

private theorem signNegHom_bijective : Function.Bijective signNegHom :=
  ⟨fun _ _ h ↦ by
      simp only [signNegHom_apply, Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 h.2,
   fun y ↦ ⟨(y.1, -y.2), by ext <;> simp⟩⟩

/-- `skewNegTwist` is regular. -/
instance instIsRegularSkewNegTwist : skewNegTwist.IsRegular :=
  yauTwist_isRegular skewBase (BiHomPreLieHom.id skewBase) signNegHom (fun _ ↦ by simp)
    Function.bijective_id signNegHom_bijective

/-- `skewNegTwist` satisfies `IsLeftBiHomPreLie`. -/
instance instIsLeftBiHomPreLieSkewNegTwist : skewNegTwist.IsLeftBiHomPreLie :=
  isLeftBiHomPreLie_yauTwist skewBase (BiHomPreLieHom.id skewBase) signNegHom (fun _ ↦ by simp)

/-- The two twists of `skewNegTwist` are distinct (`α ≠ β`). -/
theorem skewNegTwist_leftTwist_ne_rightTwist :
    skewNegTwist.leftTwist ≠ skewNegTwist.rightTwist := by
  intro h
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h (0, 1))
  simp only [skewNegTwist_leftTwist_apply, skewNegTwist_rightTwist_apply] at h1
  omega

/-- `skewNegTwist` is genuinely non-BiHom-associative (`biHomAssociator ≠ 0`). -/
theorem skewNegTwist_biHomAssociator_ne_zero :
    ∃ x y z : ℤ × ℤ, skewNegTwist.biHomAssociator x y z ≠ 0 := by
  refine ⟨(1, 0), (0, 1), (0, 1), fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  simp [biHomAssociator_def] at h1

/-- `skewNegTwist` is genuinely twisted (fails the untwisted left pre-Lie identity). -/
theorem skewNegTwist_not_ordinary :
    ∃ x y z : ℤ × ℤ,
      skewNegTwist.mul x (skewNegTwist.mul y z) - skewNegTwist.mul (skewNegTwist.mul x y) z ≠
        skewNegTwist.mul y (skewNegTwist.mul x z) -
          skewNegTwist.mul (skewNegTwist.mul y x) z := by
  refine ⟨(1, 0), (0, 1), (0, 1), fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  simp at h1

/-- Negative witness on `ℤ × ℤ`: equipping `skewBase`'s multiplication directly with `(id, σ)`
without Yau twisting gives a regular carrier failing `IsLeftBiHomPreLie`. -/
def skewUntwisted : BiHomPreLieAlgebra ℤ (ℤ × ℤ) where
  leftTwist := LinearMap.id; rightTwist := signNegHom.toLinearMap
  comm_twist' _ := rfl; mul := skewBase.mul

/-- Evaluation of `leftTwist` on `skewUntwisted`. -/
@[simp, grind =] theorem skewUntwisted_leftTwist_apply (x : ℤ × ℤ) :
    skewUntwisted.leftTwist x = x := by rfl

/-- Evaluation of `rightTwist` on `skewUntwisted`. -/
@[simp, grind =] theorem skewUntwisted_rightTwist_apply (x : ℤ × ℤ) :
    skewUntwisted.rightTwist x = (x.1, -x.2) := by rfl

/-- Evaluation of `mul` on `skewUntwisted`. -/
@[simp, grind =] theorem skewUntwisted_mul_apply (x y : ℤ × ℤ) :
    skewUntwisted.mul x y = (2 * x.1 * y.1 + x.2 * y.2, x.1 * y.2) := by rfl

/-- `skewUntwisted` is regular. -/
instance instIsRegularSkewUntwisted : skewUntwisted.IsRegular where
  map_mul_left _ _ := rfl
  map_mul_right _ _ := by ext <;> simp
  bijective_leftTwist := Function.bijective_id
  bijective_rightTwist := signNegHom_bijective

/-- `skewUntwisted` fails `IsLeftBiHomPreLie` on `((1, 0), (0, 1), (0, 1))`. -/
theorem skewUntwisted_not_isLeftBiHomPreLie : ¬ skewUntwisted.IsLeftBiHomPreLie := by
  intro h
  have h1 := congrArg Prod.fst (h.left_symm (1, 0) (0, 1) (0, 1))
  simp at h1

end BiHomPreLieAlgebra.Examples

end PaperLib
