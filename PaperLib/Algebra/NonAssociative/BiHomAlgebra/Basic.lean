module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.LinearMap.End
public import PaperLib.Algebra.HomAlgebra.Basic

/-!
# BiHom-Modules, BiHom-Algebras, and BiHom-Bimodules

Foundational theory of BiHom-modules, BiHom-algebras, multiplicative and regular BiHom-algebras,
the BiHom-associator, Yau twisting, and BiHom-associative bimodules over a commutative ring `R`.

## Main declarations

- `PaperLib.BiHomModule`, `PaperLib.BiHomModuleHom`, `PaperLib.BiHomModuleEquiv`: `R`-modules with
  commuting twists `(α, β)`, iterates `leftTwistPow`/`rightTwistPow`, and
  `PaperLib.BiHomModule.IsRegular` (`leftInv`, `rightInv`).
- `PaperLib.BiHomAlgebra`, `PaperLib.BiHomAlgebraHom`, `PaperLib.BiHomAlgebraEquiv`:
  BiHom-algebras `(A, μ, α, β)`, `biHomAssociator`, `IsBiHomAssociative`, `IsMultiplicative`, and
  `IsRegular`.
- `PaperLib.BiHomAlgebra.ofNonUnitalAlg`, `PaperLib.BiHomAlgebra.yauTwist`,
  `PaperLib.BiHomAlgebra.ofNonUnitalAlgTwist`: untwisted algebras and Yau twisting
  $(A, \mu \circ (\alpha' \otimes \beta'), \alpha \circ \alpha', \beta \circ \beta')$.
- `PaperLib.BiHomAlgebra.LeftAction`, `PaperLib.BiHomAlgebra.RightAction`,
  `PaperLib.BiHomAlgebra.BimoduleAction`, `PaperLib.BiHomAlgebra.BimoduleAction.IsEquivariant`,
  `PaperLib.BiHomAlgebra.IsBiHomAssocBimodule`, `PaperLib.BiHomAlgebra.splitNullExt`,
  `PaperLib.BiHomAlgebra.BimoduleHom`: actions, bimodules, and extensions.
- `PaperLib.BiHomAlgebra.Examples`: nontrivial positive and negative witnesses on `ℤ × ℤ`.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. BiHom-Modules, Iterates, Regularity, Morphisms, and Equivalences -/

section BiHomModule

/-- A *BiHom-module* over a commutative ring `R` is an `R`-module `M` equipped with two
commuting `R`-linear endomorphisms `leftTwist` (`α`) and `rightTwist` (`β`). -/
@[ext]
structure BiHomModule (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The left twisting `R`-linear endomorphism `α` of `M`. -/
  leftTwist : M →ₗ[R] M
  /-- The right twisting `R`-linear endomorphism `β` of `M`. -/
  rightTwist : M →ₗ[R] M
  /-- Commutativity of the twisting maps: `α (β m) = β (α m)`. -/
  comm_twist' : ∀ m : M, leftTwist (rightTwist m) = rightTwist (leftTwist m)

namespace BiHomModule

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- Commutativity of the twisting maps on a BiHom-module: `α (β m) = β (α m)`. -/
theorem comm_twist (V : BiHomModule R M) (m : M) :
    V.leftTwist (V.rightTwist m) = V.rightTwist (V.leftTwist m) := V.comm_twist' m

variable (R M) in
/-- The trivial BiHom-module `(M, id_M, id_M)` with identity twisting maps. -/
@[expose] def id : BiHomModule R M where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id; comm_twist' _ := rfl

/-- Evaluation of `leftTwist` on `BiHomModule.id`. -/
@[simp, grind =] theorem id_leftTwist (m : M) : (BiHomModule.id R M).leftTwist m = m := rfl

/-- Evaluation of `rightTwist` on `BiHomModule.id`. -/
@[simp, grind =] theorem id_rightTwist (m : M) : (BiHomModule.id R M).rightTwist m = m := rfl

/-- Inhabited instance on `BiHomModule R M` given by the identity twists. -/
instance instInhabited : Inhabited (BiHomModule R M) := ⟨BiHomModule.id R M⟩

/-- Viewing a `HomModule` `(M, α)` as a diagonal BiHom-module `(M, α, α)`. -/
@[expose] def ofHomModule (V : HomModule R M) : BiHomModule R M where
  leftTwist := V.twist; rightTwist := V.twist; comm_twist' _ := rfl

/-- Left twist of `BiHomModule.ofHomModule V` is `V.twist`. -/
@[simp, grind =] theorem ofHomModule_leftTwist (V : HomModule R M) (m : M) :
    (ofHomModule V).leftTwist m = V.twist m := rfl

/-- Right twist of `BiHomModule.ofHomModule V` is `V.twist`. -/
@[simp, grind =] theorem ofHomModule_rightTwist (V : HomModule R M) (m : M) :
    (ofHomModule V).rightTwist m = V.twist m := rfl

/-- Direct product BiHom-module `(M × N, α_M × α_N, β_M × β_N)`. -/
@[expose] def prod (V : BiHomModule R M) (W : BiHomModule R N) : BiHomModule R (M × N) where
  leftTwist :=
    { toFun := fun x ↦ (V.leftTwist x.1, W.leftTwist x.2)
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  rightTwist :=
    { toFun := fun x ↦ (V.rightTwist x.1, W.rightTwist x.2)
      map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }
  comm_twist' x := by ext <;> exact BiHomModule.comm_twist _ _

/-- Evaluation of `leftTwist` on a product BiHom-module. -/
@[simp, grind =] theorem prod_leftTwist_apply (V : BiHomModule R M) (W : BiHomModule R N)
    (x : M × N) : (V.prod W).leftTwist x = (V.leftTwist x.1, W.leftTwist x.2) := rfl

/-- Evaluation of `rightTwist` on a product BiHom-module. -/
@[simp, grind =] theorem prod_rightTwist_apply (V : BiHomModule R M) (W : BiHomModule R N)
    (x : M × N) : (V.prod W).rightTwist x = (V.rightTwist x.1, W.rightTwist x.2) := rfl

section Iterates
variable (V : BiHomModule R M)
/-- The `n`-fold iterate of the left twisting endomorphism of a BiHom-module. -/
@[expose] def leftTwistPow (n : ℕ) : Module.End R M := V.leftTwist ^ n

/-- The `0`-th iterate of `leftTwist` is the identity. -/
@[simp, grind =] theorem leftTwistPow_zero : V.leftTwistPow 0 = LinearMap.id := rfl

/-- Recursive step for `leftTwistPow`: `α^(n+1)(m) = α(α^n(m))`. -/
@[simp, grind =] theorem leftTwistPow_succ_apply (n : ℕ) (m : M) :
    V.leftTwistPow (n + 1) m = V.leftTwist (V.leftTwistPow n m) := by
  simp only [leftTwistPow, pow_succ', mul_apply_eq_comp]

/-- Additivity of exponents for `leftTwistPow`. -/
theorem leftTwistPow_add_apply (m n : ℕ) (x : M) :
    V.leftTwistPow (m + n) x = V.leftTwistPow m (V.leftTwistPow n x) := by
  simp only [leftTwistPow, pow_add, mul_apply_eq_comp]

/-- The `n`-fold iterate of the right twisting endomorphism of a BiHom-module. -/
@[expose] def rightTwistPow (n : ℕ) : Module.End R M := V.rightTwist ^ n

/-- The `0`-th iterate of `rightTwist` is the identity. -/
@[simp, grind =] theorem rightTwistPow_zero : V.rightTwistPow 0 = LinearMap.id := rfl

/-- Recursive step for `rightTwistPow`: `β^(n+1)(m) = β(β^n(m))`. -/
@[simp, grind =] theorem rightTwistPow_succ_apply (n : ℕ) (m : M) :
    V.rightTwistPow (n + 1) m = V.rightTwist (V.rightTwistPow n m) := by
  simp only [rightTwistPow, pow_succ', mul_apply_eq_comp]

/-- Additivity of exponents for `rightTwistPow`. -/
theorem rightTwistPow_add_apply (m n : ℕ) (x : M) :
    V.rightTwistPow (m + n) x = V.rightTwistPow m (V.rightTwistPow n x) := by
  simp only [rightTwistPow, pow_add, mul_apply_eq_comp]

/-- `leftTwist` commutes with iterates of `rightTwist`. -/
theorem comm_leftTwist_rightTwistPow (n : ℕ) (m : M) :
    V.leftTwist (V.rightTwistPow n m) = V.rightTwistPow n (V.leftTwist m) := by
  induction n with | zero => simp | succ k ih => simp [ih, V.comm_twist]

/-- Arbitrary iterates of `leftTwist` and `rightTwist` commute. -/
theorem comm_leftTwistPow_rightTwistPow (k l : ℕ) (m : M) :
    V.leftTwistPow k (V.rightTwistPow l m) = V.rightTwistPow l (V.leftTwistPow k m) := by
  induction k with | zero => simp | succ n ih => simp [ih, V.comm_leftTwist_rightTwistPow]
end Iterates

/-- A BiHom-module `V` is *regular* if both twisting maps `α` and `β` are bijective. -/
class IsRegular (V : BiHomModule R M) : Prop where
  /-- Bijectivity of the left twisting map `α`. -/
  bijective_leftTwist : Function.Bijective V.leftTwist
  /-- Bijectivity of the right twisting map `β`. -/
  bijective_rightTwist : Function.Bijective V.rightTwist

/-- Characterization of `BiHomModule.IsRegular`. -/
@[grind =] theorem isRegular_iff (V : BiHomModule R M) :
    V.IsRegular ↔ Function.Bijective V.leftTwist ∧ Function.Bijective V.rightTwist :=
  ⟨fun h ↦ ⟨h.bijective_leftTwist, h.bijective_rightTwist⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- The `R`-linear inverse `α⁻¹` of a regular BiHom-module's left twist. -/
@[expose] noncomputable def leftInv (V : BiHomModule R M) [h : V.IsRegular] : M →ₗ[R] M :=
  (LinearEquiv.ofBijective V.leftTwist h.bijective_leftTwist).symm.toLinearMap

/-- The `R`-linear inverse `β⁻¹` of a regular BiHom-module's right twist. -/
@[expose] noncomputable def rightInv (V : BiHomModule R M) [h : V.IsRegular] : M →ₗ[R] M :=
  (LinearEquiv.ofBijective V.rightTwist h.bijective_rightTwist).symm.toLinearMap

/-- Right inverse identity `α (α⁻¹ m) = m`. -/
@[simp, grind =] theorem leftTwist_leftInv (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.leftTwist (V.leftInv m) = m :=
  (LinearEquiv.ofBijective V.leftTwist h.bijective_leftTwist).apply_symm_apply m

/-- Left inverse identity `α⁻¹ (α m) = m`. -/
@[simp, grind =] theorem leftInv_leftTwist (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.leftInv (V.leftTwist m) = m :=
  (LinearEquiv.ofBijective V.leftTwist h.bijective_leftTwist).symm_apply_apply m

/-- Right inverse identity `β (β⁻¹ m) = m`. -/
@[simp, grind =] theorem rightTwist_rightInv (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.rightTwist (V.rightInv m) = m :=
  (LinearEquiv.ofBijective V.rightTwist h.bijective_rightTwist).apply_symm_apply m

/-- Left inverse identity `β⁻¹ (β m) = m`. -/
@[simp, grind =] theorem rightInv_rightTwist (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.rightInv (V.rightTwist m) = m :=
  (LinearEquiv.ofBijective V.rightTwist h.bijective_rightTwist).symm_apply_apply m

/-- Commutation of `α⁻¹` with `β`: `α⁻¹ (β m) = β (α⁻¹ m)`. -/
theorem comm_leftInv_rightTwist (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.leftInv (V.rightTwist m) = V.rightTwist (V.leftInv m) := by
  apply h.bijective_leftTwist.injective; rw [V.leftTwist_leftInv, V.comm_twist, V.leftTwist_leftInv]

/-- Commutation of `β⁻¹` with `α`: `β⁻¹ (α m) = α (β⁻¹ m)`. -/
theorem comm_rightInv_leftTwist (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.rightInv (V.leftTwist m) = V.leftTwist (V.rightInv m) := by
  apply h.bijective_rightTwist.injective
  rw [V.rightTwist_rightInv, ← V.comm_twist, V.rightTwist_rightInv]

/-- Commutation of `α⁻¹` and `β⁻¹`: `α⁻¹ (β⁻¹ m) = β⁻¹ (α⁻¹ m)`. -/
theorem comm_leftInv_rightInv (V : BiHomModule R M) [h : V.IsRegular] (m : M) :
    V.leftInv (V.rightInv m) = V.rightInv (V.leftInv m) := by
  apply h.bijective_leftTwist.injective
  rw [V.leftTwist_leftInv, ← V.comm_rightInv_leftTwist, V.leftTwist_leftInv]

/-- The trivial BiHom-module `BiHomModule.id R M` is regular. -/
instance instIsRegularId : (BiHomModule.id R M).IsRegular where
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id

omit [AddCommGroup M] [AddCommGroup N] in
private theorem prodMap_bijective {f : M → M} {g : N → N} (hf : Function.Bijective f)
    (hg : Function.Bijective g) : Function.Bijective (fun x : M × N ↦ (f x.1, g x.2)) :=
  ⟨fun _ _ h ↦ Prod.ext (hf.1 (congrArg Prod.fst h)) (hg.1 (congrArg Prod.snd h)),
   fun y ↦ ⟨((hf.2 y.1).choose, (hg.2 y.2).choose),
    Prod.ext (hf.2 y.1).choose_spec (hg.2 y.2).choose_spec⟩⟩

/-- The product of two regular BiHom-modules is regular. -/
instance instIsRegularProd (V : BiHomModule R M) (W : BiHomModule R N)
    [hv : V.IsRegular] [hw : W.IsRegular] : (V.prod W).IsRegular where
  bijective_leftTwist := prodMap_bijective hv.bijective_leftTwist hw.bijective_leftTwist
  bijective_rightTwist := prodMap_bijective hv.bijective_rightTwist hw.bijective_rightTwist
end BiHomModule

/-- A morphism of BiHom-modules `f : (M, α_M, β_M) → (N, α_N, β_N)` is an `R`-linear map
commuting with both twisting endomorphisms. -/
@[ext]
structure BiHomModuleHom {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (V : BiHomModule R M) (W : BiHomModule R N) where
  /-- The underlying `R`-linear map. -/
  toLinearMap : M →ₗ[R] N
  /-- Commutation with left twists: `f (α_M m) = α_N (f m)`. -/
  map_leftTwist' : ∀ m : M, toLinearMap (V.leftTwist m) = W.leftTwist (toLinearMap m)
  /-- Commutation with right twists: `f (β_M m) = β_N (f m)`. -/
  map_rightTwist' : ∀ m : M, toLinearMap (V.rightTwist m) = W.rightTwist (toLinearMap m)

namespace BiHomModuleHom

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N] {P : Type*} [AddCommGroup P] [Module R P]
variable {V : BiHomModule R M} {W : BiHomModule R N} {U : BiHomModule R P}

/-- Coercion of a BiHom-module morphism to a function `M → N`. -/
instance : FunLike (BiHomModuleHom V W) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
section Lemmas
variable (f : BiHomModuleHom V W)
/-- A BiHom-module morphism preserves addition. -/
@[simp] theorem map_add (x y : M) : f (x + y) = f x + f y := f.toLinearMap.map_add x y

/-- A BiHom-module morphism preserves zero. -/
@[simp] theorem map_zero : f 0 = 0 := f.toLinearMap.map_zero

/-- A BiHom-module morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (r : R) (x : M) : f (r • x) = r • f x := f.toLinearMap.map_smul r x

/-- A BiHom-module morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (m : M) : f (V.leftTwist m) = W.leftTwist (f m) :=
  f.map_leftTwist' m

/-- A BiHom-module morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (m : M) : f (V.rightTwist m) = W.rightTwist (f m) :=
  f.map_rightTwist' m
end Lemmas
/-- The identity morphism on a BiHom-module. -/
@[expose] def id (V : BiHomModule R M) : BiHomModuleHom V V where
  toLinearMap := LinearMap.id; map_leftTwist' _ := rfl; map_rightTwist' _ := rfl

/-- Evaluation of `BiHomModuleHom.id`. -/
@[simp, grind =] theorem id_apply (V : BiHomModule R M) (m : M) : BiHomModuleHom.id V m = m := rfl

/-- Composition of BiHom-module morphisms. -/
@[expose] def comp (g : BiHomModuleHom W U) (f : BiHomModuleHom V W) : BiHomModuleHom V U where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_leftTwist' m := by change g (f (V.leftTwist m)) = U.leftTwist (g (f m)); simp
  map_rightTwist' m := by change g (f (V.rightTwist m)) = U.rightTwist (g (f m)); simp

/-- Evaluation of `BiHomModuleHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : BiHomModuleHom W U) (f : BiHomModuleHom V W) (m : M) :
    (g.comp f) m = g (f m) := rfl
end BiHomModuleHom

/-- An equivalence (isomorphism) of BiHom-modules. -/
@[ext]
structure BiHomModuleEquiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (V : BiHomModule R M) (W : BiHomModule R N) where
  /-- The underlying `R`-linear equivalence. -/
  toLinearEquiv : M ≃ₗ[R] N
  /-- Commutation with left twisting maps. -/
  map_leftTwist' : ∀ m : M, toLinearEquiv (V.leftTwist m) = W.leftTwist (toLinearEquiv m)
  /-- Commutation with right twisting maps. -/
  map_rightTwist' : ∀ m : M, toLinearEquiv (V.rightTwist m) = W.rightTwist (toLinearEquiv m)

namespace BiHomModuleEquiv

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N] {V : BiHomModule R M} {W : BiHomModule R N}

/-- Coercion of a BiHom-module equivalence to a function `M → N`. -/
instance : FunLike (BiHomModuleEquiv V W) M N where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Inverse of a BiHom-module equivalence. -/
@[expose] def symm (e : BiHomModuleEquiv V W) : BiHomModuleEquiv W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_leftTwist' n := e.toLinearEquiv.injective (by simp [e.map_leftTwist'])
  map_rightTwist' n := e.toLinearEquiv.injective (by simp [e.map_rightTwist'])
section Lemmas
variable (e : BiHomModuleEquiv V W)
/-- Evaluation of `e.symm (e m)`. -/
@[simp, grind =] theorem symm_apply_apply (m : M) : e.symm (e m) = m :=
  e.toLinearEquiv.symm_apply_apply m

/-- Evaluation of `e (e.symm n)`. -/
@[simp, grind =] theorem apply_symm_apply (n : N) : e (e.symm n) = n :=
  e.toLinearEquiv.apply_symm_apply n

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (m : M) : e (V.leftTwist m) = W.leftTwist (e m) :=
  e.map_leftTwist' m

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (m : M) : e (V.rightTwist m) = W.rightTwist (e m) :=
  e.map_rightTwist' m

/-- Underlying BiHom-module morphism of a BiHom-module equivalence. -/
@[expose] def toBiHomModuleHom : BiHomModuleHom V W where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_leftTwist' := e.map_leftTwist'; map_rightTwist' := e.map_rightTwist'
end Lemmas
end BiHomModuleEquiv
end BiHomModule

/-! ### 2. BiHom-Algebras, Associator, Multiplicativity, Regularity, and Morphisms -/

section BiHomAlgebra

/-- A *BiHom-algebra* over a commutative ring `R` is an `R`-module `A` equipped with an
`R`-bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A` and two commuting twists `leftTwist` (`α`)
and `rightTwist` (`β`); multiplicativity is recorded separately via `IsMultiplicative`. -/
@[ext]
structure BiHomAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends BiHomModule R A where
  /-- The `R`-bilinear multiplication map `A × A → A`. -/
  mul : A →ₗ[R] A →ₗ[R] A

namespace BiHomAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Inhabited instance on `BiHomAlgebra R A` given by identity twists and zero multiplication. -/
instance instInhabited : Inhabited (BiHomAlgebra R A) :=
  ⟨{ leftTwist := LinearMap.id, rightTwist := LinearMap.id, comm_twist' := fun _ ↦ rfl, mul := 0 }⟩

section Assoc
variable (H : BiHomAlgebra R A)
/-- The *BiHom-associator* of `H`: `as_H(x, y, z) = (x * y) * β(z) - α(x) * (y * z)`. -/
@[expose] def biHomAssociator (x y z : A) : A :=
  H.mul (H.mul x y) (H.rightTwist z) - H.mul (H.leftTwist x) (H.mul y z)

/-- Definitional unfolding of `BiHomAlgebra.biHomAssociator`. -/
theorem biHomAssociator_def (x y z : A) : H.biHomAssociator x y z =
    H.mul (H.mul x y) (H.rightTwist z) - H.mul (H.leftTwist x) (H.mul y z) := rfl

/-- Additivity of `biHomAssociator` in its first argument. -/
theorem biHomAssociator_add_left (x₁ x₂ y z : A) :
    H.biHomAssociator (x₁ + x₂) y z = H.biHomAssociator x₁ y z + H.biHomAssociator x₂ y z := by
  simp only [biHomAssociator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `biHomAssociator` in its second argument. -/
theorem biHomAssociator_add_mid (x y₁ y₂ z : A) :
    H.biHomAssociator x (y₁ + y₂) z = H.biHomAssociator x y₁ z + H.biHomAssociator x y₂ z := by
  simp only [biHomAssociator_def, map_add, LinearMap.add_apply]; abel

/-- Additivity of `biHomAssociator` in its third argument. -/
theorem biHomAssociator_add_right (x y z₁ z₂ : A) :
    H.biHomAssociator x y (z₁ + z₂) = H.biHomAssociator x y z₁ + H.biHomAssociator x y z₂ := by
  simp only [biHomAssociator_def, map_add]; abel

/-- Vanishing of `biHomAssociator` at `0` in its first argument. -/
@[simp] theorem biHomAssociator_zero_left (y z : A) : H.biHomAssociator 0 y z = 0 := by
  simp [biHomAssociator_def]

/-- Vanishing of `biHomAssociator` at `0` in its second argument. -/
@[simp] theorem biHomAssociator_zero_mid (x z : A) : H.biHomAssociator x 0 z = 0 := by
  simp [biHomAssociator_def]

/-- Vanishing of `biHomAssociator` at `0` in its third argument. -/
@[simp] theorem biHomAssociator_zero_right (x y : A) : H.biHomAssociator x y 0 = 0 := by
  simp [biHomAssociator_def]
end Assoc

/-- A BiHom-algebra `H` is *BiHom-associative* if `(x * y) * β(z) = α(x) * (y * z)` for all
`x, y, z`. -/
class IsBiHomAssociative (H : BiHomAlgebra R A) : Prop where
  /-- Vanishing of the BiHom-associator. -/
  biHomAssociator_eq_zero : ∀ x y z : A, H.biHomAssociator x y z = 0

/-- Characterization of `IsBiHomAssociative` via vanishing of `biHomAssociator`. -/
@[grind =] theorem isBiHomAssociative_iff (H : BiHomAlgebra R A) :
    H.IsBiHomAssociative ↔ ∀ x y z : A, H.biHomAssociator x y z = 0 :=
  ⟨fun h ↦ h.biHomAssociator_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Equality form of BiHom-associativity: `(x * y) * β(z) = α(x) * (y * z)`. -/
theorem IsBiHomAssociative.mul_mul_rightTwist {H : BiHomAlgebra R A} [H.IsBiHomAssociative]
    (x y z : A) : H.mul (H.mul x y) (H.rightTwist z) = H.mul (H.leftTwist x) (H.mul y z) :=
  sub_eq_zero.mp (IsBiHomAssociative.biHomAssociator_eq_zero x y z)

/-- A BiHom-algebra `H` is *multiplicative* if both twisting maps preserve multiplication. -/
class IsMultiplicative (H : BiHomAlgebra R A) : Prop where
  /-- Multiplicativity of `α`: `α (x * y) = α x * α y`. -/
  map_mul_left : ∀ x y : A, H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y)
  /-- Multiplicativity of `β`: `β (x * y) = β x * β y`. -/
  map_mul_right : ∀ x y : A, H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y)

/-- Characterization of `BiHomAlgebra.IsMultiplicative`. -/
@[grind =] theorem isMultiplicative_iff (H : BiHomAlgebra R A) : H.IsMultiplicative ↔
    (∀ x y : A, H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y)) ∧
    (∀ x y : A, H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y)) :=
  ⟨fun h ↦ ⟨h.map_mul_left, h.map_mul_right⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- Multiplicativity of `leftTwist` on a multiplicative BiHom-algebra. -/
@[simp, grind =] theorem IsMultiplicative.leftTwist_mul {H : BiHomAlgebra R A}
    [H.IsMultiplicative] (x y : A) :
    H.leftTwist (H.mul x y) = H.mul (H.leftTwist x) (H.leftTwist y) :=
  IsMultiplicative.map_mul_left x y

/-- Multiplicativity of `rightTwist` on a multiplicative BiHom-algebra. -/
@[simp, grind =] theorem IsMultiplicative.rightTwist_mul {H : BiHomAlgebra R A}
    [H.IsMultiplicative] (x y : A) :
    H.rightTwist (H.mul x y) = H.mul (H.rightTwist x) (H.rightTwist y) :=
  IsMultiplicative.map_mul_right x y

/-- A BiHom-algebra `H` is *regular* if it is multiplicative and both twists are bijective. -/
class IsRegular (H : BiHomAlgebra R A) : Prop extends
    H.IsMultiplicative, H.toBiHomModule.IsRegular
end BiHomAlgebra

/-- A morphism of BiHom-algebras `f : H₁ → H₂` is a BiHom-module morphism preserving
multiplication: `f (x * y) = f x * f y`. -/
@[ext]
structure BiHomAlgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (H₁ : BiHomAlgebra R A) (H₂ : BiHomAlgebra R B) extends
    BiHomModuleHom H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A, toLinearMap (H₁.mul x y) = H₂.mul (toLinearMap x) (toLinearMap y)

namespace BiHomAlgebraHom

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B] {C : Type*} [AddCommGroup C] [Module R C]
variable {H₁ : BiHomAlgebra R A} {H₂ : BiHomAlgebra R B} {H₃ : BiHomAlgebra R C}

/-- Coercion of a BiHom-algebra morphism to a function `A → B`. -/
instance : FunLike (BiHomAlgebraHom H₁ H₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)
section Lemmas
variable (f : BiHomAlgebraHom H₁ H₂)
/-- A BiHom-algebra morphism preserves addition. -/
@[simp] theorem map_add (x y : A) : f (x + y) = f x + f y := f.toLinearMap.map_add x y

/-- A BiHom-algebra morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (r : R) (x : A) : f (r • x) = r • f x := f.toLinearMap.map_smul r x

/-- A BiHom-algebra morphism commutes with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : A) : f (H₁.leftTwist x) = H₂.leftTwist (f x) :=
  f.map_leftTwist' x

/-- A BiHom-algebra morphism commutes with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : A) : f (H₁.rightTwist x) = H₂.rightTwist (f x) :=
  f.map_rightTwist' x

/-- A BiHom-algebra morphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (x y : A) : f (H₁.mul x y) = H₂.mul (f x) (f y) := f.map_mul' x y

/-- A BiHom-algebra morphism preserves the BiHom-associator. -/
theorem map_biHomAssociator (x y z : A) :
    f (H₁.biHomAssociator x y z) = H₂.biHomAssociator (f x) (f y) (f z) := by
  have hsub (a b : A) : f (a - b) = f a - f b := f.toLinearMap.map_sub a b
  simp [BiHomAlgebra.biHomAssociator_def, hsub]
end Lemmas
/-- Identity BiHom-algebra morphism. -/
@[expose] def id (H : BiHomAlgebra R A) : BiHomAlgebraHom H H where
  toBiHomModuleHom := BiHomModuleHom.id H.toBiHomModule; map_mul' _ _ := rfl

/-- Composition of BiHom-algebra morphisms. -/
@[expose] def comp (g : BiHomAlgebraHom H₂ H₃) (f : BiHomAlgebraHom H₁ H₂) :
    BiHomAlgebraHom H₁ H₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_mul' x y := by change g (f (H₁.mul x y)) = H₃.mul (g (f x)) (g (f y)); simp
end BiHomAlgebraHom

/-- An equivalence (isomorphism) of BiHom-algebras. -/
@[ext]
structure BiHomAlgebraEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (H₁ : BiHomAlgebra R A) (H₂ : BiHomAlgebra R B) extends
    BiHomModuleEquiv H₁.toBiHomModule H₂.toBiHomModule where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ x y : A, toLinearEquiv (H₁.mul x y) = H₂.mul (toLinearEquiv x) (toLinearEquiv y)

namespace BiHomAlgebraEquiv

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B] {H₁ : BiHomAlgebra R A} {H₂ : BiHomAlgebra R B}

/-- Coercion of a BiHom-algebra equivalence to a function `A → B`. -/
instance : FunLike (BiHomAlgebraEquiv H₁ H₂) A B where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact BiHomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Inverse of a BiHom-algebra equivalence. -/
@[expose] def symm (e : BiHomAlgebraEquiv H₁ H₂) : BiHomAlgebraEquiv H₂ H₁ where
  toBiHomModuleEquiv := e.toBiHomModuleEquiv.symm
  map_mul' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (H₂.mul x y)) =
      e.toLinearEquiv (H₁.mul (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_mul']; simp only [LinearEquiv.apply_symm_apply])
section Lemmas
variable (e : BiHomAlgebraEquiv H₁ H₂)
/-- Evaluation of `e.symm (e x)`. -/
@[simp, grind =] theorem symm_apply_apply (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Evaluation of `e (e.symm y)`. -/
@[simp, grind =] theorem apply_symm_apply (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Commutation with left twisting maps. -/
@[simp, grind =] theorem map_leftTwist (x : A) : e (H₁.leftTwist x) = H₂.leftTwist (e x) :=
  e.map_leftTwist' x

/-- Commutation with right twisting maps. -/
@[simp, grind =] theorem map_rightTwist (x : A) : e (H₁.rightTwist x) = H₂.rightTwist (e x) :=
  e.map_rightTwist' x

/-- Preservation of multiplication. -/
@[simp, grind =] theorem map_mul (x y : A) : e (H₁.mul x y) = H₂.mul (e x) (e y) := e.map_mul' x y

/-- Underlying BiHom-algebra morphism of a BiHom-algebra equivalence. -/
@[expose] def toBiHomAlgebraHom : BiHomAlgebraHom H₁ H₂ where
  toBiHomModuleHom := e.toBiHomModuleEquiv.toBiHomModuleHom; map_mul' := e.map_mul'
end Lemmas
end BiHomAlgebraEquiv
end BiHomAlgebra

/-! ### 3. Ordinary Algebras and Yau Twisting -/

namespace BiHomAlgebra

section OrdinaryNonUnital

variable (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Viewing an ordinary non-unital non-associative `R`-algebra as `(A, μ, id_A, id_A)`. -/
@[expose] def ofNonUnitalAlg : BiHomAlgebra R A where
  leftTwist := LinearMap.id; rightTwist := LinearMap.id
  comm_twist' _ := rfl; mul := LinearMap.mul R A

/-- The left twist of `ofNonUnitalAlg` is `LinearMap.id`. -/
@[simp, grind =] theorem ofNonUnitalAlg_leftTwist (x : A) :
    (ofNonUnitalAlg R A).leftTwist x = x := rfl

/-- The right twist of `ofNonUnitalAlg` is `LinearMap.id`. -/
@[simp, grind =] theorem ofNonUnitalAlg_rightTwist (x : A) :
    (ofNonUnitalAlg R A).rightTwist x = x := rfl

/-- The multiplication of `ofNonUnitalAlg` is the algebra multiplication. -/
@[simp, grind =] theorem ofNonUnitalAlg_mul (x y : A) :
    (ofNonUnitalAlg R A).mul x y = x * y := rfl

/-- The BiHom-associator of `ofNonUnitalAlg` is the ordinary associator. -/
@[simp, grind =] theorem ofNonUnitalAlg_biHomAssociator (x y z : A) :
    (ofNonUnitalAlg R A).biHomAssociator x y z = x * y * z - x * (y * z) := rfl

/-- `ofNonUnitalAlg R A` is regular. -/
instance instIsRegularOfNonUnitalAlg : (ofNonUnitalAlg R A).IsRegular where
  map_mul_left _ _ := rfl; map_mul_right _ _ := rfl
  bijective_leftTwist := Function.bijective_id; bijective_rightTwist := Function.bijective_id
end OrdinaryNonUnital

/-- An ordinary non-unital associative `R`-algebra gives a BiHom-associative algebra. -/
instance instIsBiHomAssociativeOfNonUnitalAlg (R : Type u) (A : Type v) [CommRing R]
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (ofNonUnitalAlg R A).IsBiHomAssociative where
  biHomAssociator_eq_zero _ _ _ := by
    simp only [ofNonUnitalAlg_biHomAssociator, mul_assoc, sub_self]

section YauTwist

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable (H : BiHomAlgebra R A) (α' β' : BiHomAlgebraHom H H)
variable (hcomm : ∀ x : A, α' (β' x) = β' (α' x))

/-- **Yau twisting** of `H = (A, μ, α, β)` by two commuting BiHom-algebra endomorphisms
`α', β' : BiHomAlgebraHom H H`: replaces `μ` by `μ ∘ (α' ⊗ β')`, `α` by `α ∘ α'`, and `β` by
`β ∘ β'`. -/
@[expose] def yauTwist : BiHomAlgebra R A where
  leftTwist := H.leftTwist.comp α'.toLinearMap
  rightTwist := H.rightTwist.comp β'.toLinearMap
  comm_twist' x := by
    change H.leftTwist (α' (H.rightTwist (β' x))) = H.rightTwist (β' (H.leftTwist (α' x)))
    rw [α'.map_rightTwist, H.comm_twist, hcomm, ← β'.map_leftTwist]
  mul :=
    { toFun := fun x ↦ (H.mul (α' x)).comp β'.toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }

/-- Evaluation of the left twist map of `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_leftTwist_apply (x : A) :
    (H.yauTwist α' β' hcomm).leftTwist x = H.leftTwist (α' x) := rfl

/-- Evaluation of the right twist map of `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_rightTwist_apply (x : A) :
    (H.yauTwist α' β' hcomm).rightTwist x = H.rightTwist (β' x) := rfl

/-- Evaluation of the multiplication of `H.yauTwist α' β' hcomm`. -/
@[simp, grind =] theorem yauTwist_mul_apply (x y : A) :
    (H.yauTwist α' β' hcomm).mul x y = H.mul (α' x) (β' y) := rfl

/-- The BiHom-associator of `H.yauTwist α' β' hcomm` equals
`as_H(α'²(x), α'(β'(y)), β'²(z))`. -/
theorem yauTwist_biHomAssociator (x y z : A) :
    (H.yauTwist α' β' hcomm).biHomAssociator x y z =
      H.biHomAssociator (α' (α' x)) (α' (β' y)) (β' (β' z)) := by
  simp only [biHomAssociator_def, yauTwist_mul_apply, yauTwist_leftTwist_apply,
    yauTwist_rightTwist_apply, α'.map_mul, β'.map_mul, α'.map_leftTwist, β'.map_rightTwist,
    hcomm]

/-- Yau twisting preserves BiHom-associativity. -/
instance isBiHomAssociative_yauTwist [H.IsBiHomAssociative] :
    (H.yauTwist α' β' hcomm).IsBiHomAssociative where
  biHomAssociator_eq_zero x y z := by
    rw [yauTwist_biHomAssociator, IsBiHomAssociative.biHomAssociator_eq_zero]

/-- Yau twisting preserves multiplicativity. -/
instance isMultiplicative_yauTwist [H.IsMultiplicative] :
    (H.yauTwist α' β' hcomm).IsMultiplicative where
  map_mul_left x y := by
    simp only [yauTwist_leftTwist_apply, yauTwist_mul_apply, α'.map_mul,
      IsMultiplicative.leftTwist_mul, α'.map_leftTwist]
    have h1 : H.leftTwist (α' (β' y)) = β' (H.leftTwist (α' y)) := by
      rw [← α'.map_leftTwist, ← β'.map_leftTwist, hcomm, α'.map_leftTwist]
    rw [h1]
  map_mul_right x y := by
    simp only [yauTwist_rightTwist_apply, yauTwist_mul_apply, β'.map_mul,
      IsMultiplicative.rightTwist_mul, β'.map_rightTwist]
    have h1 : H.rightTwist (β' (α' x)) = α' (H.rightTwist (β' x)) := by
      rw [← β'.map_rightTwist, ← α'.map_rightTwist, ← hcomm, β'.map_rightTwist]
    rw [h1]
end YauTwist

section OrdinaryYauTwist

variable {R : Type u} [CommRing R] {A : Type v} [NonUnitalNonAssocRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Viewing `f : A →ₙₐ[R] A` as a BiHom-algebra endomorphism of `ofNonUnitalAlg R A`. -/
@[expose] def endOfNonUnitalAlgHom (f : A →ₙₐ[R] A) :
    BiHomAlgebraHom (ofNonUnitalAlg R A) (ofNonUnitalAlg R A) where
  toLinearMap := (f : A →ₗ[R] A); map_leftTwist' _ := rfl; map_rightTwist' _ := rfl
  map_mul' x y := _root_.map_mul f x y

/-- Yau twist of an ordinary non-unital `R`-algebra along two commuting algebra endomorphisms
`α', β' : A →ₙₐ[R] A`: `(A, (x, y) ↦ α' x * β' y, α', β')`. -/
@[expose] def ofNonUnitalAlgTwist (α' β' : A →ₙₐ[R] A)
    (hcomm : ∀ x : A, α' (β' x) = β' (α' x)) : BiHomAlgebra R A :=
  (ofNonUnitalAlg R A).yauTwist (endOfNonUnitalAlgHom α') (endOfNonUnitalAlgHom β') hcomm

/-- Yau twist of an ordinary non-unital algebra is multiplicative. -/
instance isMultiplicative_ofNonUnitalAlgTwist (α' β' : A →ₙₐ[R] A)
    (hcomm : ∀ x : A, α' (β' x) = β' (α' x)) :
    (ofNonUnitalAlgTwist α' β' hcomm).IsMultiplicative :=
  isMultiplicative_yauTwist (ofNonUnitalAlg R A) _ _ hcomm
end OrdinaryYauTwist

/-- Yau twist of an ordinary non-unital associative `R`-algebra along two commuting algebra
endomorphisms is BiHom-associative. -/
instance isBiHomAssociative_ofNonUnitalAlgTwist {R : Type u} [CommRing R] {A : Type v}
    [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (α' β' : A →ₙₐ[R] A) (hcomm : ∀ x : A, α' (β' x) = β' (α' x)) :
    (ofNonUnitalAlgTwist α' β' hcomm).IsBiHomAssociative :=
  isBiHomAssociative_yauTwist (ofNonUnitalAlg R A) _ _ hcomm

/-! ### 4. BiHom-Bimodules and Morphisms -/

section Bimodules

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {M : Type w} [AddCommGroup M] [Module R M]

/-- A *left action* of `H` on `V` is an `R`-bilinear map `act : A →ₗ[R] M →ₗ[R] M`. -/
@[ext]
structure LeftAction (H : BiHomAlgebra R A) (V : BiHomModule R M) where
  /-- The underlying `R`-bilinear left action `A →ₗ[R] M →ₗ[R] M`. -/
  act : A →ₗ[R] M →ₗ[R] M

/-- A *right action* of `H` on `V` is an `R`-bilinear map `act : M →ₗ[R] A →ₗ[R] M`. -/
@[ext]
structure RightAction (H : BiHomAlgebra R A) (V : BiHomModule R M) where
  /-- The underlying `R`-bilinear right action `M →ₗ[R] A →ₗ[R] M`. -/
  act : M →ₗ[R] A →ₗ[R] M

/-- Regular left action of `H` on itself via `H.mul`. -/
@[expose] def LeftAction.regular (H : BiHomAlgebra R A) : LeftAction H H.toBiHomModule where
  act := H.mul

/-- Evaluation of `LeftAction.regular`. -/
@[simp, grind =] theorem LeftAction.regular_act (H : BiHomAlgebra R A) (x y : A) :
    (LeftAction.regular H).act x y = H.mul x y := rfl

/-- Regular right action of `H` on itself via `H.mul`. -/
@[expose] def RightAction.regular (H : BiHomAlgebra R A) : RightAction H H.toBiHomModule where
  act := H.mul

/-- Evaluation of `RightAction.regular`. -/
@[simp, grind =] theorem RightAction.regular_act (H : BiHomAlgebra R A) (x y : A) :
    (RightAction.regular H).act x y = H.mul x y := rfl

/-- A left action `L` of `H` on `V` is *equivariant* (or *compatible* with twists) if
`α_M(a *_L m) = α_A(a) *_L α_M(m)` and `β_M(a *_L m) = β_A(a) *_L β_M(m)`. -/
class LeftAction.IsEquivariant {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (L : LeftAction H V) : Prop where
  /-- Left-twist equivariance of `L.act`. -/
  map_act_left : ∀ (a : A) (m : M),
    V.leftTwist (L.act a m) = L.act (H.leftTwist a) (V.leftTwist m)
  /-- Right-twist equivariance of `L.act`. -/
  map_act_right : ∀ (a : A) (m : M),
    V.rightTwist (L.act a m) = L.act (H.rightTwist a) (V.rightTwist m)

/-- A right action `R` of `H` on `V` is *equivariant* (or *compatible* with twists) if
`α_M(m *_R a) = α_M(m) *_R α_A(a)` and `β_M(m *_R a) = β_M(m) *_R β_A(a)`. -/
class RightAction.IsEquivariant {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (Ra : RightAction H V) : Prop where
  /-- Left-twist equivariance of `Ra.act`. -/
  map_act_left : ∀ (m : M) (a : A),
    V.leftTwist (Ra.act m a) = Ra.act (V.leftTwist m) (H.leftTwist a)
  /-- Right-twist equivariance of `Ra.act`. -/
  map_act_right : ∀ (m : M) (a : A),
    V.rightTwist (Ra.act m a) = Ra.act (V.rightTwist m) (H.rightTwist a)

/-- Regular left action is equivariant whenever `H` is multiplicative. -/
instance instIsEquivariantLeftRegular (H : BiHomAlgebra R A) [H.IsMultiplicative] :
    (LeftAction.regular H).IsEquivariant where
  map_act_left := IsMultiplicative.leftTwist_mul
  map_act_right := IsMultiplicative.rightTwist_mul

/-- Regular right action is equivariant whenever `H` is multiplicative. -/
instance instIsEquivariantRightRegular (H : BiHomAlgebra R A) [H.IsMultiplicative] :
    (RightAction.regular H).IsEquivariant where
  map_act_left := IsMultiplicative.leftTwist_mul
  map_act_right := IsMultiplicative.rightTwist_mul

/-- A pair of `R`-bilinear left and right actions of `H` on a BiHom-module `V`. -/
@[ext]
structure BimoduleAction (H : BiHomAlgebra R A) (V : BiHomModule R M) where
  /-- The left action `A × M → M`. -/
  left : LeftAction H V
  /-- The right action `M × A → M`. -/
  right : RightAction H V

/-- Regular bimodule action of `H` on itself via `H.mul` on both sides. -/
@[expose] def BimoduleAction.regular (H : BiHomAlgebra R A) :
    BimoduleAction H H.toBiHomModule where
  left := LeftAction.regular H; right := RightAction.regular H

/-- The regular bimodule of a BiHom-algebra `H` on its underlying BiHom-module. -/
abbrev regularBimodule (H : BiHomAlgebra R A) : BimoduleAction H H.toBiHomModule :=
  BimoduleAction.regular H

/-- A bimodule action `B` is *equivariant* if both `B.left` and `B.right` intertwine the twisting
maps of `H` and `V`. -/
class BimoduleAction.IsEquivariant {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) : Prop where
  /-- Equivariance of the left action. -/
  toLeftEquivariant : B.left.IsEquivariant
  /-- Equivariance of the right action. -/
  toRightEquivariant : B.right.IsEquivariant

/-- Equivariance of `B.left` extracted from `B.IsEquivariant`. -/
instance instIsEquivariantLeftOfBimodule {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) [hb : B.IsEquivariant] : B.left.IsEquivariant :=
  hb.toLeftEquivariant

/-- Equivariance of `B.right` extracted from `B.IsEquivariant`. -/
instance instIsEquivariantRightOfBimodule {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) [hb : B.IsEquivariant] : B.right.IsEquivariant :=
  hb.toRightEquivariant

/-- The regular bimodule action of a multiplicative BiHom-algebra is equivariant. -/
instance instIsEquivariantBimoduleRegular (H : BiHomAlgebra R A) [H.IsMultiplicative] :
    H.regularBimodule.IsEquivariant where
  toLeftEquivariant := instIsEquivariantLeftRegular H
  toRightEquivariant := instIsEquivariantRightRegular H

/-- Left-twist equivariance of `B.left.act`. -/
@[simp, grind =] theorem BimoduleAction.IsEquivariant.leftTwist_left
    {H : BiHomAlgebra R A} {V : BiHomModule R M} {B : BimoduleAction H V}
    [hb : B.IsEquivariant] (a : A) (m : M) :
    V.leftTwist (B.left.act a m) = B.left.act (H.leftTwist a) (V.leftTwist m) :=
  hb.toLeftEquivariant.map_act_left a m

/-- Right-twist equivariance of `B.left.act`. -/
@[simp, grind =] theorem BimoduleAction.IsEquivariant.rightTwist_left
    {H : BiHomAlgebra R A} {V : BiHomModule R M} {B : BimoduleAction H V}
    [hb : B.IsEquivariant] (a : A) (m : M) :
    V.rightTwist (B.left.act a m) = B.left.act (H.rightTwist a) (V.rightTwist m) :=
  hb.toLeftEquivariant.map_act_right a m

/-- Left-twist equivariance of `B.right.act`. -/
@[simp, grind =] theorem BimoduleAction.IsEquivariant.leftTwist_right
    {H : BiHomAlgebra R A} {V : BiHomModule R M} {B : BimoduleAction H V}
    [hb : B.IsEquivariant] (m : M) (a : A) :
    V.leftTwist (B.right.act m a) = B.right.act (V.leftTwist m) (H.leftTwist a) :=
  hb.toRightEquivariant.map_act_left m a

/-- Right-twist equivariance of `B.right.act`. -/
@[simp, grind =] theorem BimoduleAction.IsEquivariant.rightTwist_right
    {H : BiHomAlgebra R A} {V : BiHomModule R M} {B : BimoduleAction H V}
    [hb : B.IsEquivariant] (m : M) (a : A) :
    V.rightTwist (B.right.act m a) = B.right.act (V.rightTwist m) (H.rightTwist a) :=
  hb.toRightEquivariant.map_act_right m a

/-- A bimodule action `B` on `(M, α_M, β_M)` over `H = (A, μ, α, β)` is a
*BiHom-associative bimodule* if `α(x) *_L (y *_L m) = (x * y) *_L β_M(m)`,
`α(x) *_L (m *_R y) = (x *_L m) *_R β(y)`, and `α_M(m) *_R (x * y) = (m *_R x) *_R β(y)`. -/
class IsBiHomAssocBimodule {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) : Prop where
  /-- Left BiHom-module associativity: `α(x) *_L (y *_L m) = (x * y) *_L β_M(m)`. -/
  left_assoc : ∀ (x y : A) (m : M),
    B.left.act (H.leftTwist x) (B.left.act y m) = B.left.act (H.mul x y) (V.rightTwist m)
  /-- Middle BiHom-module associativity: `α(x) *_L (m *_R y) = (x *_L m) *_R β(y)`. -/
  mid_assoc : ∀ (x : A) (m : M) (y : A),
    B.left.act (H.leftTwist x) (B.right.act m y) = B.right.act (B.left.act x m) (H.rightTwist y)
  /-- Right BiHom-module associativity: `α_M(m) *_R (x * y) = (m *_R x) *_R β(y)`. -/
  right_assoc : ∀ (m : M) (x y : A),
    B.right.act (V.leftTwist m) (H.mul x y) = B.right.act (B.right.act m x) (H.rightTwist y)

/-- Every BiHom-associative algebra is a BiHom-associative bimodule over itself via
`H.regularBimodule`. -/
instance instIsBiHomAssocBimoduleRegular (H : BiHomAlgebra R A) [H.IsBiHomAssociative] :
    IsBiHomAssocBimodule H.regularBimodule where
  left_assoc x y m := (IsBiHomAssociative.mul_mul_rightTwist x y m).symm
  mid_assoc x m y := (IsBiHomAssociative.mul_mul_rightTwist x m y).symm
  right_assoc m x y := (IsBiHomAssociative.mul_mul_rightTwist m x y).symm

/-- The split null extension `BiHomAlgebra R (A × M)` built from `H`, `V`, and a
`BimoduleAction H V` via `(a, m) * (b, n) = (a * b, a *_L n + m *_R b)`. -/
@[expose] def splitNullExt {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) : BiHomAlgebra R (A × M) where
  toBiHomModule := H.toBiHomModule.prod V
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (H.mul x.1 y.1, B.left.act x.1 y.2 + B.right.act x.2 y.1)
          map_add' := fun _ _ ↦ by ext <;> simp; abel
          map_smul' := fun _ _ ↦ by ext <;> simp [smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [smul_add] }

/-- Multiplicativity of `splitNullExt B` is equivalent to `H.IsMultiplicative` and
`B.IsEquivariant`. -/
theorem splitNullExt_isMultiplicative_iff {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) :
    (splitNullExt B).IsMultiplicative ↔ H.IsMultiplicative ∧ B.IsEquivariant := by
  constructor
  · intro hm
    refine ⟨⟨fun a b ↦ ?_, fun a b ↦ ?_⟩,
      ⟨⟨fun a m ↦ ?_, fun a m ↦ ?_⟩, ⟨fun m a ↦ ?_, fun m a ↦ ?_⟩⟩⟩
    · exact congrArg Prod.fst (hm.map_mul_left (a, 0) (b, 0))
    · exact congrArg Prod.fst (hm.map_mul_right (a, 0) (b, 0))
    · simpa [splitNullExt] using congrArg Prod.snd (hm.map_mul_left (a, 0) (0, m))
    · simpa [splitNullExt] using congrArg Prod.snd (hm.map_mul_right (a, 0) (0, m))
    · simpa [splitNullExt] using congrArg Prod.snd (hm.map_mul_left (0, m) (a, 0))
    · simpa [splitNullExt] using congrArg Prod.snd (hm.map_mul_right (0, m) (a, 0))
  · rintro ⟨hm, heq⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · ext
      · exact hm.map_mul_left x.1 y.1
      · change V.leftTwist (B.left.act x.1 y.2 + B.right.act x.2 y.1) =
          B.left.act (H.leftTwist x.1) (V.leftTwist y.2) +
            B.right.act (V.leftTwist x.2) (H.leftTwist y.1)
        rw [map_add, heq.toLeftEquivariant.map_act_left, heq.toRightEquivariant.map_act_left]
    · ext
      · exact hm.map_mul_right x.1 y.1
      · change V.rightTwist (B.left.act x.1 y.2 + B.right.act x.2 y.1) =
          B.left.act (H.rightTwist x.1) (V.rightTwist y.2) +
            B.right.act (V.rightTwist x.2) (H.rightTwist y.1)
        rw [map_add, heq.toLeftEquivariant.map_act_right, heq.toRightEquivariant.map_act_right]

/-- `splitNullExt B` is BiHom-associative iff `H` is BiHom-associative and `B` is a
BiHom-associative bimodule. -/
theorem splitNullExt_isBiHomAssociative_iff {H : BiHomAlgebra R A} {V : BiHomModule R M}
    (B : BimoduleAction H V) :
    (splitNullExt B).IsBiHomAssociative ↔ H.IsBiHomAssociative ∧ IsBiHomAssocBimodule B := by
  constructor
  · intro ha
    refine ⟨⟨fun a b c ↦ ?_⟩, ⟨fun a b m ↦ ?_, fun a m b ↦ ?_, fun m a b ↦ ?_⟩⟩
    · have h1 := congrArg Prod.fst (ha.biHomAssociator_eq_zero (a, 0) (b, 0) (c, 0))
      simpa [biHomAssociator_def, splitNullExt] using h1
    · have h1 := congrArg Prod.snd (ha.biHomAssociator_eq_zero (a, 0) (b, 0) (0, m))
      simp only [biHomAssociator_def, splitNullExt, BiHomModule.prod_rightTwist_apply,
        BiHomModule.prod_leftTwist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        LinearMap.zero_apply, add_zero, Prod.snd_sub, Prod.snd_zero, sub_eq_zero] at h1
      exact h1.symm
    · have h1 := congrArg Prod.snd (ha.biHomAssociator_eq_zero (a, 0) (0, m) (b, 0))
      simp only [biHomAssociator_def, splitNullExt, BiHomModule.prod_rightTwist_apply,
        BiHomModule.prod_leftTwist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, Prod.snd_sub, Prod.snd_zero, sub_eq_zero] at h1
      exact h1.symm
    · have h1 := congrArg Prod.snd (ha.biHomAssociator_eq_zero (0, m) (a, 0) (b, 0))
      simp only [biHomAssociator_def, splitNullExt, BiHomModule.prod_rightTwist_apply,
        BiHomModule.prod_leftTwist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_zero,
        LinearMap.zero_apply, zero_add, Prod.snd_sub, Prod.snd_zero, sub_eq_zero] at h1
      exact h1.symm
  · rintro ⟨ha, hb⟩
    refine ⟨fun x y z ↦ ?_⟩
    rw [biHomAssociator_def]
    ext
    · simpa [splitNullExt, biHomAssociator_def] using ha.biHomAssociator_eq_zero x.1 y.1 z.1
    · change H.mul x.1 y.1 |> fun xy ↦
        (B.left.act xy (V.rightTwist z.2) + B.right.act (B.left.act x.1 y.2 +
          B.right.act x.2 y.1) (H.rightTwist z.1)) -
        (B.left.act (H.leftTwist x.1) (B.left.act y.1 z.2 + B.right.act y.2 z.1) +
          B.right.act (V.leftTwist x.2) (H.mul y.1 z.1)) = 0
      simp only [map_add, LinearMap.add_apply]
      rw [← hb.left_assoc x.1 y.1 z.2, ← hb.mid_assoc x.1 y.2 z.1, ← hb.right_assoc x.2 y.1 z.1]
      abel
end Bimodules

/-- A morphism of BiHom-bimodules `f : (M, B₁) → (N, B₂)` over `H` is a BiHom-module morphism
intertwining both left and right actions. -/
@[ext]
structure BimoduleHom {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
    {H : BiHomAlgebra R A} {M : Type w} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N]
    {V : BiHomModule R M} {W : BiHomModule R N}
    (B₁ : BimoduleAction H V) (B₂ : BimoduleAction H W)
    extends BiHomModuleHom V W where
  /-- Left equivariance: `f (a *_L m) = a *_L f m`. -/
  map_left' : ∀ (a : A) (m : M), toLinearMap (B₁.left.act a m) = B₂.left.act a (toLinearMap m)
  /-- Right equivariance: `f (m *_R a) = f m *_R a`. -/
  map_right' : ∀ (m : M) (a : A), toLinearMap (B₁.right.act m a) = B₂.right.act (toLinearMap m) a

namespace BimoduleHom

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
variable {H : BiHomAlgebra R A} {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N] {P : Type*} [AddCommGroup P] [Module R P]
variable {V : BiHomModule R M} {W : BiHomModule R N} {U : BiHomModule R P}
variable {B₁ : BimoduleAction H V} {B₂ : BimoduleAction H W} {B₃ : BimoduleAction H U}

/-- Coercion of a BiHom-bimodule morphism to a function `M → N`. -/
instance : FunLike (BimoduleHom B₁ B₂) M N where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact BiHomModuleHom.ext (LinearMap.ext fun m ↦ congrFun h m)
section Lemmas
variable (f : BimoduleHom B₁ B₂)
/-- Left equivariance of a BiHom-bimodule morphism: `f (a *_L m) = a *_L f m`. -/
@[simp, grind =] theorem map_left (a : A) (m : M) : f (B₁.left.act a m) = B₂.left.act a (f m) :=
  f.map_left' a m

/-- Right equivariance of a BiHom-bimodule morphism: `f (m *_R a) = f m *_R a`. -/
@[simp, grind =] theorem map_right (m : M) (a : A) : f (B₁.right.act m a) = B₂.right.act (f m) a :=
  f.map_right' m a

/-- Commutation of a BiHom-bimodule morphism with `leftTwist`. -/
@[simp, grind =] theorem map_leftTwist (m : M) : f (V.leftTwist m) = W.leftTwist (f m) :=
  f.map_leftTwist' m

/-- Commutation of a BiHom-bimodule morphism with `rightTwist`. -/
@[simp, grind =] theorem map_rightTwist (m : M) : f (V.rightTwist m) = W.rightTwist (f m) :=
  f.map_rightTwist' m
end Lemmas
/-- Identity morphism on a BiHom-bimodule. -/
@[expose] def id (B : BimoduleAction H V) : BimoduleHom B B where
  toBiHomModuleHom := BiHomModuleHom.id V; map_left' _ _ := rfl; map_right' _ _ := rfl

/-- Composition of BiHom-bimodule morphisms. -/
@[expose] def comp (g : BimoduleHom B₂ B₃) (f : BimoduleHom B₁ B₂) : BimoduleHom B₁ B₃ where
  toBiHomModuleHom := g.toBiHomModuleHom.comp f.toBiHomModuleHom
  map_left' a m := by change g (f (B₁.left.act a m)) = B₃.left.act a (g (f m)); simp
  map_right' m a := by change g (f (B₁.right.act m a)) = B₃.right.act (g (f m)) a; simp
end BimoduleHom

/-! ### 5. Concrete Nontrivial Witnesses on `ℤ × ℤ` -/

namespace Examples

/-- Coordinate-swap non-unital `ℤ`-algebra endomorphism on `ℤ × ℤ`. -/
@[expose] def swapNonUnitalAlgHom : (ℤ × ℤ) →ₙₐ[ℤ] (ℤ × ℤ) where
  toFun x := (x.2, x.1)
  map_zero' := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_mul' _ _ := rfl

/-- Nontrivial regular BiHom-associative algebra on `ℤ × ℤ` obtained by Yau twisting componentwise
multiplication along coordinate swap `α` and identity `β`, with `mul((x₁, x₂), (y₁, y₂)) =
(x₂ y₁, x₁ y₂)`. -/
@[expose] def swapIdTwist : BiHomAlgebra ℤ (ℤ × ℤ) :=
  ofNonUnitalAlgTwist swapNonUnitalAlgHom (NonUnitalAlgHom.id ℤ (ℤ × ℤ)) (fun _ ↦ rfl)

/-- `swapIdTwist` is BiHom-associative. -/
instance instIsBiHomAssociativeSwapIdTwist : swapIdTwist.IsBiHomAssociative :=
  isBiHomAssociative_ofNonUnitalAlgTwist swapNonUnitalAlgHom (NonUnitalAlgHom.id ℤ (ℤ × ℤ))
    (fun _ ↦ rfl)

/-- `swapIdTwist` is regular (multiplicative with bijective twists). -/
instance instIsRegularSwapIdTwist : swapIdTwist.IsRegular where
  map_mul_left _ _ := rfl; map_mul_right _ _ := rfl
  bijective_leftTwist :=
    ⟨fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
     fun y ↦ ⟨(y.2, y.1), by ext <;> rfl⟩⟩
  bijective_rightTwist := ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩

/-- The two twists of `swapIdTwist` are distinct (`α ≠ β`), so it is genuinely BiHom. -/
theorem swapIdTwist_leftTwist_ne_rightTwist :
    swapIdTwist.leftTwist ≠ swapIdTwist.rightTwist := by
  intro h; have h1 := congrArg Prod.fst (DFunLike.congr_fun h (1, 0))
  simp [swapIdTwist, ofNonUnitalAlgTwist, ofNonUnitalAlg, yauTwist, endOfNonUnitalAlgHom,
    swapNonUnitalAlgHom] at h1

/-- `swapIdTwist` is not ordinarily associative. -/
theorem swapIdTwist_not_associative :
    ∃ x y z : ℤ × ℤ,
      swapIdTwist.mul (swapIdTwist.mul x y) z ≠ swapIdTwist.mul x (swapIdTwist.mul y z) := by
  refine ⟨(1, 0), (1, 1), (1, 1), fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  change (1 : ℤ) = 0 at h1
  exact one_ne_zero h1

/-- The regular bimodule of `swapIdTwist` is a BiHom-associative bimodule. -/
instance instIsBiHomAssocBimoduleSwapIdTwist :
    IsBiHomAssocBimodule swapIdTwist.regularBimodule := inferInstance

/-- Negative witness on `ℤ × ℤ`: componentwise multiplication with coordinate swap `α` and
identity `β` gives a regular BiHom-algebra with `α ≠ β` that fails `IsBiHomAssociative`. -/
@[expose] def swapIdUntwisted : BiHomAlgebra ℤ (ℤ × ℤ) where
  leftTwist := (swapNonUnitalAlgHom : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))
  rightTwist := LinearMap.id; comm_twist' _ := rfl; mul := LinearMap.mul ℤ (ℤ × ℤ)

/-- `swapIdUntwisted` is regular (both `swap` and `id` preserve multiplication and are
bijective). -/
instance instIsRegularSwapIdUntwisted : swapIdUntwisted.IsRegular where
  map_mul_left x y := by ext <;> rfl
  map_mul_right _ _ := rfl
  bijective_leftTwist := instIsRegularSwapIdTwist.bijective_leftTwist
  bijective_rightTwist := Function.bijective_id

/-- `swapIdUntwisted` fails BiHom-associativity on `((1, 0), (1, 1), (1, 1))`. -/
theorem swapIdUntwisted_not_isBiHomAssociative : ¬ swapIdUntwisted.IsBiHomAssociative := by
  intro h
  have h0 := congrArg Prod.fst (h.biHomAssociator_eq_zero (1, 0) (1, 1) (1, 1))
  simp [swapIdUntwisted, biHomAssociator_def, swapNonUnitalAlgHom] at h0

end Examples

end BiHomAlgebra

end PaperLib
