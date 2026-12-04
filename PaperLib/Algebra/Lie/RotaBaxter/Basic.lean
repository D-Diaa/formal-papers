module

public import Mathlib.Algebra.Lie.Extension
public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic

/-!
# Rota–Baxter Lie Morphisms, Representations, Sub-Adjacent Modules, and Extensions

This module develops the foundational categorical and representation-theoretic infrastructure for
Lie Rota–Baxter algebras of arbitrary weight `wt : R` over a commutative ring `R`:

1. **Morphisms and automorphisms** (`RotaBaxter.LieRotaBaxterHom`,
   `RotaBaxter.LieRotaBaxterEquiv`): Lie algebra homomorphisms and isomorphisms intertwining
   distinguished Rota–Baxter operators, together with the automorphism group
   `Group (LieRotaBaxterEquiv T T)` acting by composition.
2. **Representations and pullback/sub-adjacent modules** (`RotaBaxter.IsLieRotaBaxterRep`,
   `RotaBaxter.LieRotaBaxterModuleHom`, `RotaBaxter.PullbackModule`,
   `RotaBaxter.SubAdjacentModule`): weight-`wt` Rota–Baxter Lie modules, adjoint
   self-representations, morphisms, pullbacks along Lie algebra homomorphisms, and the sub-adjacent
   module over `SubAdjacentLie (LieRotaBaxterPostLie wt T)` for arbitrary `wt : R`.
3. **Extensions and semidirect products** (`RotaBaxter.IsLieRotaBaxterExtension`,
   `RotaBaxter.LieRotaBaxterExtension`, `RotaBaxter.LieRotaBaxterExtension.equivOfDiagramComm`,
   `RotaBaxter.semidirectOp`, `RotaBaxter.semidirectExtension`): short exact sequences of
   Rota–Baxter Lie algebras, the Short Five Lemma over any commutative ring `R`, and semidirect
   product Rota–Baxter extensions.
4. **Non-vacuity and separation witnesses**: explicit `[Nontrivial R]` realizations on
   `Matrix (Fin 2) (Fin 2) R` with `RotaBaxter.lowerToUpperMatrixEnd R`.

## Main declarations

- `RotaBaxter.LieRotaBaxterHom`, `RotaBaxter.LieRotaBaxterHom.id`,
  `RotaBaxter.LieRotaBaxterHom.comp`, `RotaBaxter.LieRotaBaxterHom.inverse`.
- `RotaBaxter.LieRotaBaxterEquiv`, `RotaBaxter.LieRotaBaxterEquiv.refl`,
  `RotaBaxter.LieRotaBaxterEquiv.symm`, `RotaBaxter.LieRotaBaxterEquiv.trans`,
  `RotaBaxter.LieRotaBaxterEquiv.instGroup`.
- `RotaBaxter.IsLieRotaBaxterRep`, `RotaBaxter.isLieRotaBaxterRep_def`,
  `RotaBaxter.isLieRotaBaxterRep_iff`, `RotaBaxter.instIsLieRotaBaxterRepSelf`,
  `RotaBaxter.LieRotaBaxterModuleHom`.
- `RotaBaxter.PullbackModule`, `RotaBaxter.PullbackModule.op`,
  `RotaBaxter.PullbackModule.isLieRotaBaxterRep`.
- `RotaBaxter.LieRotaBaxterPostLie.subAdjacentLieLinearEquiv`,
  `RotaBaxter.SubAdjacentModule`, `RotaBaxter.SubAdjacentModule.op`,
  `RotaBaxter.SubAdjacentModule.instLieRingModule`,
  `RotaBaxter.SubAdjacentModule.instLieModule`.
- `RotaBaxter.IsLieRotaBaxterExtension`, `RotaBaxter.LieRotaBaxterExtension`,
  `RotaBaxter.LieRotaBaxterExtension.toKer`,
  `RotaBaxter.LieRotaBaxterExtension.bijective_of_diagram_comm_equiv`,
  `RotaBaxter.LieRotaBaxterExtension.equivOfDiagramComm`.
- `RotaBaxter.semidirectOp`, `RotaBaxter.instIsLieRotaBaxterOpSemidirectOp`,
  `RotaBaxter.semidirectExtension`.
- `RotaBaxter.matrixConjShearEquiv`, `RotaBaxter.matrixConjShearEquiv_ne_one`,
  `RotaBaxter.not_commute_matrixConjLower`, `RotaBaxter.prodMatrixExtension`.
-/

@[expose] public section

open PaperLib

namespace RotaBaxter

/-! ### Morphisms and Automorphisms of Rota–Baxter Lie Algebras -/

section HomEquiv

variable {R L L' L'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']

/-- A morphism between Lie algebras `(L, T)` and `(L', T')` equipped with linear endomorphisms is
a Lie algebra homomorphism `φ : L →ₗ⁅R⁆ L'` satisfying `φ (T x) = T' (φ x)`. -/
structure LieRotaBaxterHom (T : L →ₗ[R] L) (T' : L' →ₗ[R] L') extends L →ₗ⁅R⁆ L' where
  /-- Commutation with the distinguished Rota–Baxter operators: `φ (T x) = T' (φ x)`. -/
  map_op' : ∀ x : L, toFun (T x) = T' (toFun x)

namespace LieRotaBaxterHom

variable {T : L →ₗ[R] L} {T' : L' →ₗ[R] L'} {T'' : L'' →ₗ[R] L''}

instance : FunLike (LieRotaBaxterHom T T') L L' where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass (LieRotaBaxterHom T T') R L L' where
  map_add f x y := f.toLieHom.map_add x y
  map_smulₛₗ f c x := f.toLieHom.map_smul c x

/-- Extensionality for `RotaBaxter.LieRotaBaxterHom`. -/
@[ext]
theorem ext {f g : LieRotaBaxterHom T T'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `LieRotaBaxterHom` to `L →ₗ⁅R⁆ L'` preserves pointwise evaluation. -/
@[simp, grind =]
theorem coe_toLieHom (f : LieRotaBaxterHom T T') : ⇑f.toLieHom = f := rfl

/-- Evaluation of `toFun` matches `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (f : LieRotaBaxterHom T T') : f.toFun = ⇑f := rfl

/-- A `LieRotaBaxterHom` preserves the Lie bracket. -/
@[simp, grind =]
theorem map_lie (f : LieRotaBaxterHom T T') (x y : L) : f ⁅x, y⁆ = ⁅f x, f y⁆ :=
  f.toLieHom.map_lie x y

/-- A `LieRotaBaxterHom` intertwines the Rota–Baxter operators. -/
@[simp, grind =]
theorem map_op (f : LieRotaBaxterHom T T') (x : L) : f (T x) = T' (f x) :=
  f.map_op' x

/-- The identity Rota–Baxter Lie morphism on `(L, T)`. -/
def id (T : L →ₗ[R] L) : LieRotaBaxterHom T T :=
  { (LieHom.id : L →ₗ⁅R⁆ L) with map_op' := fun _ ↦ rfl }

/-- Composition of Rota–Baxter Lie morphisms. -/
def comp (g : LieRotaBaxterHom T' T'') (f : LieRotaBaxterHom T T') : LieRotaBaxterHom T T'' :=
  { g.toLieHom.comp f.toLieHom with
    map_op' := fun x ↦ by simp }

/-- Evaluation formula for `LieRotaBaxterHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : LieRotaBaxterHom T' T'') (f : LieRotaBaxterHom T T') (x : L) :
    g.comp f x = g (f x) := rfl

/-- Coercion to `LieHom` commutes with composition. -/
@[simp, grind =]
theorem toLieHom_comp (g : LieRotaBaxterHom T' T'') (f : LieRotaBaxterHom T T') :
    (g.comp f).toLieHom = g.toLieHom.comp f.toLieHom := rfl

instance : Zero (LieRotaBaxterHom T T') :=
  ⟨{ (0 : L →ₗ⁅R⁆ L') with map_op' := fun _ ↦ by simp }⟩

instance : IsZeroApply (LieRotaBaxterHom T T') where

instance : Inhabited (LieRotaBaxterHom T T') := ⟨0⟩

instance : One (LieRotaBaxterHom T T) := ⟨id T⟩

instance : IsOneApplyEqSelf (LieRotaBaxterHom T T) where

/-- Composition with the identity on the right is the identity. -/
@[simp]
theorem comp_id (f : LieRotaBaxterHom T T') : f.comp (id T) = f := rfl

/-- Composition with the identity on the left is the identity. -/
@[simp]
theorem id_comp (f : LieRotaBaxterHom T T') : (id T').comp f = f := rfl

/-- The two-sided inverse of a bijective `LieRotaBaxterHom` is again a `LieRotaBaxterHom`. -/
def inverse (f : LieRotaBaxterHom T T') (g : L' → L)
    (h₁ : Function.LeftInverse g f) (h₂ : Function.RightInverse g f) :
    LieRotaBaxterHom T' T :=
  { LieHom.inverse f.toLieHom g h₁ h₂ with
    map_op' := fun y ↦ by
      change g (T' y) = T (g y)
      calc
        g (T' y) = g (T' (f (g y))) := by rw [h₂ y]
        _ = g (f (T (g y))) := by rw [f.map_op]
        _ = T (g y) := h₁ (T (g y)) }

end LieRotaBaxterHom

/-- An isomorphism between Lie algebras `(L, T)` and `(L', T')` equipped with linear endomorphisms
is a Lie algebra equivalence `φ : L ≃ₗ⁅R⁆ L'` intertwining `T` and `T'`. -/
structure LieRotaBaxterEquiv (T : L →ₗ[R] L) (T' : L' →ₗ[R] L') extends L ≃ₗ⁅R⁆ L' where
  /-- Commutation with the distinguished Rota–Baxter operators: `φ (T x) = T' (φ x)`. -/
  map_op' : ∀ x : L, toFun (T x) = T' (toFun x)

namespace LieRotaBaxterEquiv

variable {T : L →ₗ[R] L} {T' : L' →ₗ[R] L'} {T'' : L'' →ₗ[R] L''}

/-- View a `LieRotaBaxterEquiv` as a `LieRotaBaxterHom`. -/
def toLieRotaBaxterHom (e : LieRotaBaxterEquiv T T') : LieRotaBaxterHom T T' :=
  { e.toLieEquiv.toLieHom with map_op' := e.map_op' }

instance : EquivLike (LieRotaBaxterEquiv T T') L L' where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h₁

instance : LinearEquivClass (LieRotaBaxterEquiv T T') R L L' where
  map_add f x y := f.toLieEquiv.map_add x y
  map_smulₛₗ f c x := f.toLieEquiv.map_smul c x

/-- Extensionality for `RotaBaxter.LieRotaBaxterEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : LieRotaBaxterEquiv T T'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion to `LieRotaBaxterHom` preserves pointwise evaluation. -/
@[simp, grind =]
theorem coe_toLieRotaBaxterHom (e : LieRotaBaxterEquiv T T') :
    ⇑e.toLieRotaBaxterHom = e := rfl

/-- Coercion to `LieEquiv` preserves pointwise evaluation. -/
@[simp, grind =]
theorem coe_toLieEquiv (e : LieRotaBaxterEquiv T T') : ⇑e.toLieEquiv = e := rfl

/-- Coercion to `LinearEquiv` via `toLieEquiv` preserves pointwise evaluation. -/
@[simp]
theorem coe_toLinearEquiv (e : LieRotaBaxterEquiv T T') :
    ⇑(e.toLieEquiv : L ≃ₗ[R] L') = e := rfl

/-- Underlying `LieHom` of `toLieRotaBaxterHom` agrees with `toLieEquiv.toLieHom`. -/
@[simp]
theorem toLieHom_toLieRotaBaxterHom (e : LieRotaBaxterEquiv T T') :
    e.toLieRotaBaxterHom.toLieHom = e.toLieEquiv.toLieHom := rfl

/-- A `LieRotaBaxterEquiv` preserves the Lie bracket. -/
@[simp, grind =]
theorem map_lie (e : LieRotaBaxterEquiv T T') (x y : L) : e ⁅x, y⁆ = ⁅e x, e y⁆ :=
  e.toLieEquiv.map_lie x y

/-- A `LieRotaBaxterEquiv` intertwines the Rota–Baxter operators. -/
@[simp, grind =]
theorem map_op (e : LieRotaBaxterEquiv T T') (x : L) : e (T x) = T' (e x) :=
  e.map_op' x

/-- Applying `e` to `e.symm y` recovers `y`. -/
@[simp]
theorem apply_symm_apply (e : LieRotaBaxterEquiv T T') (y : L') : e (e.symm y) = y :=
  e.right_inv y

/-- Applying `e.symm` to `e x` recovers `x`. -/
@[simp]
theorem symm_apply_apply (e : LieRotaBaxterEquiv T T') (x : L) : e.symm (e x) = x :=
  e.left_inv x

/-- The identity Rota–Baxter Lie isomorphism on `(L, T)`. -/
def refl (T : L →ₗ[R] L) : LieRotaBaxterEquiv T T :=
  { (LieEquiv.refl : L ≃ₗ⁅R⁆ L) with map_op' := fun _ ↦ rfl }

/-- Evaluation of `LieRotaBaxterEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (x : L) : (refl T) x = x := rfl

/-- The inverse of a Rota–Baxter Lie isomorphism. -/
@[symm]
def symm (e : LieRotaBaxterEquiv T T') : LieRotaBaxterEquiv T' T :=
  { e.toLieEquiv.symm with
    map_op' := fun y ↦ EquivLike.injective e <| by
      change e (e.toLieEquiv.symm (T' y)) = e (T (e.toLieEquiv.symm y))
      have h1 : e (e.toLieEquiv.symm (T' y)) = T' y := e.toLieEquiv.apply_symm_apply (T' y)
      have h2 : e (e.toLieEquiv.symm y) = y := e.toLieEquiv.apply_symm_apply y
      rw [h1, e.map_op, h2] }

/-- Double inversion is the identity on `LieRotaBaxterEquiv`. -/
@[simp]
theorem symm_symm (e : LieRotaBaxterEquiv T T') : e.symm.symm = e := rfl

/-- Pointwise evaluation of `e.symm` matches `(e.toLieEquiv).symm`. -/
theorem symm_apply (e : LieRotaBaxterEquiv T T') (y : L') :
    e.symm y = e.toLieEquiv.symm y := rfl

/-- Inverses intertwine the Rota–Baxter operators in the reverse direction. -/
theorem symm_map_op (e : LieRotaBaxterEquiv T T') (y : L') :
    e.symm (T' y) = T (e.symm y) :=
  e.symm.map_op y

/-- Symmetry characterization `e.symm y = x ↔ y = e x`. -/
theorem symm_apply_eq (e : LieRotaBaxterEquiv T T') {x : L} {y : L'} :
    e.symm y = x ↔ y = e x :=
  e.toLieEquiv.symm_apply_eq

/-- Forward-order composition of `LieRotaBaxterEquiv`. -/
@[trans]
def trans (e₁ : LieRotaBaxterEquiv T T') (e₂ : LieRotaBaxterEquiv T' T'') :
    LieRotaBaxterEquiv T T'' :=
  { e₁.toLieEquiv.trans e₂.toLieEquiv with
    map_op' := fun x ↦ by
      change e₂ (e₁ (T x)) = T'' (e₂ (e₁ x))
      simp }

/-- Evaluation formula for `LieRotaBaxterEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply (e₁ : LieRotaBaxterEquiv T T') (e₂ : LieRotaBaxterEquiv T' T'') (x : L) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- The automorphism group `Aut(L_T)` under composition `(γ * η) x = γ (η x)`. -/
instance instGroup : Group (LieRotaBaxterEquiv T T) where
  mul γ η := η.trans γ
  one := refl T
  inv γ := γ.symm
  mul_assoc _ _ _ := rfl
  mul_one γ := ext fun _ ↦ rfl
  one_mul γ := ext fun _ ↦ rfl
  inv_mul_cancel γ := ext fun x ↦ γ.symm_apply_apply x

instance : IsOneApplyEqSelf (LieRotaBaxterEquiv T T) where

instance : IsMulApplyEqComp (LieRotaBaxterEquiv T T) where

instance : Inhabited (LieRotaBaxterEquiv T T) := ⟨1⟩

/-- Inversion in the automorphism group is `.symm`. -/
@[simp]
theorem coe_inv (γ : LieRotaBaxterEquiv T T) : ⇑(γ⁻¹) = ⇑γ.symm := rfl

/-- Underlying `LieEquiv` of `1 : LieRotaBaxterEquiv T T` is `LieEquiv.refl`. -/
@[simp]
theorem toLieEquiv_one : (1 : LieRotaBaxterEquiv T T).toLieEquiv = LieEquiv.refl := rfl

/-- Underlying `LieEquiv` of `γ⁻¹` is `γ.toLieEquiv.symm`. -/
@[simp]
theorem toLieEquiv_inv (γ : LieRotaBaxterEquiv T T) :
    γ⁻¹.toLieEquiv = γ.toLieEquiv.symm := rfl

/-- Underlying `LieEquiv` of `γ * η` is `η.toLieEquiv.trans γ.toLieEquiv`. -/
@[simp]
theorem toLieEquiv_mul (γ η : LieRotaBaxterEquiv T T) :
    (γ * η).toLieEquiv = η.toLieEquiv.trans γ.toLieEquiv := rfl

/-- Group equality for `LieRotaBaxterEquiv.trans`: `e₁.trans e₂ = e₂ * e₁`. -/
theorem mul_eq_trans (γ η : LieRotaBaxterEquiv T T) : γ * η = η.trans γ := rfl

end LieRotaBaxterEquiv

end HomEquiv

/-! ### Rota–Baxter Representations, Morphisms, and Pullbacks -/

section Representation

section Predicates

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- A `LieModule R L M` equipped with `S : M →ₗ[R] M` is a Rota–Baxter representation of `(L, T)`
of weight `wt : R` if `⁅T x, S m⁆ = S (⁅T x, m⁆ + ⁅x, S m⁆ + wt • ⁅x, m⁆)` for all `x : L` and
`m : M`. -/
class IsLieRotaBaxterRep (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M) : Prop where
  /-- Compatibility of the module bracket with `T` and `S`. -/
  lie_op (x : L) (m : M) : ⁅T x, S m⁆ = S (⁅T x, m⁆ + ⁅x, S m⁆ + wt • ⁅x, m⁆)

/-- Definitional characterization of `RotaBaxter.IsLieRotaBaxterRep`. -/
theorem isLieRotaBaxterRep_def (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    IsLieRotaBaxterRep wt T S ↔
      ∀ x : L, ∀ m : M, ⁅T x, S m⁆ = S (⁅T x, m⁆ + ⁅x, S m⁆ + wt • ⁅x, m⁆) :=
  ⟨fun h ↦ h.lie_op, fun h ↦ ⟨h⟩⟩

/-- Simplification characterization of `RotaBaxter.IsLieRotaBaxterRep wt T S`. -/
@[simp, grind =]
theorem isLieRotaBaxterRep_iff {wt : R} {T : L →ₗ[R] L} {S : M →ₗ[R] M} :
    IsLieRotaBaxterRep wt T S ↔
      ∀ x : L, ∀ m : M, ⁅T x, S m⁆ = S (⁅T x, m⁆ + ⁅x, S m⁆ + wt • ⁅x, m⁆) :=
  isLieRotaBaxterRep_def wt T S

/-- Weight-zero characterization of `RotaBaxter.IsLieRotaBaxterRep`. -/
theorem isLieRotaBaxterRep_zero_weight_iff (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    IsLieRotaBaxterRep (0 : R) T S ↔
      ∀ x : L, ∀ m : M, ⁅T x, S m⁆ = S (⁅T x, m⁆ + ⁅x, S m⁆) := by
  simp only [isLieRotaBaxterRep_iff, zero_smul, add_zero]

/-- Any Lie Rota–Baxter algebra `(L, T)` of weight `wt` is a Rota–Baxter representation of itself
under the adjoint action. -/
instance instIsLieRotaBaxterRepSelf {wt : R} {T : L →ₗ[R] L} [IsLieRotaBaxterOp wt T] :
    IsLieRotaBaxterRep wt T T where
  lie_op := IsLieRotaBaxterOp.map_lie_rotaBaxter

/-- Any trivial Lie module equipped with any linear endomorphism `S` is a Rota–Baxter
representation of any weight `wt`. -/
instance instIsLieRotaBaxterRepOfIsTrivial {wt : R} {T : L →ₗ[R] L} {S : M →ₗ[R] M}
    [LieModule.IsTrivial L M] : IsLieRotaBaxterRep wt T S where
  lie_op x m := by simp [trivial_lie_zero]

end Predicates

section ModuleHom

/-- A morphism of Rota–Baxter representations `(M, S) → (M', S')` over `L` is an `L`-module
homomorphism `f : M →ₗ⁅R,L⁆ M'` satisfying `f (S m) = S' (f m)`. -/
structure LieRotaBaxterModuleHom (L : Type*) {R M M' : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup M'] [Module R M'] [LieRingModule L M'] [LieModule R L M']
    (S : M →ₗ[R] M) (S' : M' →ₗ[R] M') extends M →ₗ⁅R,L⁆ M' where
  /-- Commutation with the representation operators: `f (S m) = S' (f m)`. -/
  map_op' : ∀ m : M, toFun (S m) = S' (toFun m)

namespace LieRotaBaxterModuleHom

variable {R L M M' M'' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L M'] [LieModule R L M']
  [AddCommGroup M''] [Module R M''] [LieRingModule L M''] [LieModule R L M'']
  {S : M →ₗ[R] M} {S' : M' →ₗ[R] M'} {S'' : M'' →ₗ[R] M''}

instance : FunLike (LieRotaBaxterModuleHom L S S') M M' where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass (LieRotaBaxterModuleHom L S S') R M M' where
  map_add f x y := f.toLieModuleHom.map_add x y
  map_smulₛₗ f c x := f.toLieModuleHom.map_smul c x

/-- Extensionality for `RotaBaxter.LieRotaBaxterModuleHom`. -/
@[ext]
theorem ext {f g : LieRotaBaxterModuleHom L S S'} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `LieModuleHom` preserves pointwise evaluation. -/
@[simp, grind =]
theorem coe_toLieModuleHom (f : LieRotaBaxterModuleHom L S S') : ⇑f.toLieModuleHom = f := rfl

/-- Evaluation of `toFun` matches `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (f : LieRotaBaxterModuleHom L S S') : f.toFun = ⇑f := rfl

/-- Preservation of the `L`-module action. -/
@[simp, grind =]
theorem map_lie (f : LieRotaBaxterModuleHom L S S') (x : L) (m : M) : f ⁅x, m⁆ = ⁅x, f m⁆ :=
  f.toLieModuleHom.map_lie x m

/-- Commutation with the representation operators. -/
@[simp, grind =]
theorem map_op (f : LieRotaBaxterModuleHom L S S') (m : M) : f (S m) = S' (f m) :=
  f.map_op' m

/-- The identity morphism of Rota–Baxter representations. -/
def id (S : M →ₗ[R] M) : LieRotaBaxterModuleHom L S S :=
  { (LieModuleHom.id : M →ₗ⁅R,L⁆ M) with map_op' := fun _ ↦ rfl }

/-- Composition of Rota–Baxter representation morphisms. -/
def comp (g : LieRotaBaxterModuleHom L S' S'') (f : LieRotaBaxterModuleHom L S S') :
    LieRotaBaxterModuleHom L S S'' :=
  { g.toLieModuleHom.comp f.toLieModuleHom with
    map_op' := fun m ↦ by simp }

/-- Evaluation formula for `LieRotaBaxterModuleHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : LieRotaBaxterModuleHom L S' S'') (f : LieRotaBaxterModuleHom L S S')
    (m : M) :
    g.comp f m = g (f m) := rfl

end LieRotaBaxterModuleHom

end ModuleHom

section Pullback

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Type synonym pulling back an `L`-module `M` along a Lie algebra homomorphism `α : L' →ₗ⁅R⁆ L`.
-/
def PullbackModule (_α : L' →ₗ⁅R⁆ L) (M : Type*) : Type _ := M

namespace PullbackModule

/-- Canonical equivalence between `M` and `PullbackModule α M`. -/
def ofPullback (α : L' →ₗ⁅R⁆ L) {M : Type*} : M ≃ PullbackModule α M := Equiv.refl M

section Basic

variable {M : Type*} [AddCommGroup M] {α : L' →ₗ⁅R⁆ L}

instance : AddCommGroup (PullbackModule α M) := inferInstanceAs (AddCommGroup M)

/-- `(ofPullback α).symm` sends `0` to `0`. -/
@[simp, grind =]
theorem symm_zero : (ofPullback α (M := M)).symm 0 = 0 := rfl

/-- `(ofPullback α).symm` preserves addition. -/
@[simp, grind =]
theorem symm_add (m n : PullbackModule α M) :
    (ofPullback α).symm (m + n) = (ofPullback α).symm m + (ofPullback α).symm n := rfl

/-- `(ofPullback α).symm` preserves subtraction. -/
@[simp, grind =]
theorem symm_sub (m n : PullbackModule α M) :
    (ofPullback α).symm (m - n) = (ofPullback α).symm m - (ofPullback α).symm n := rfl

section Scalar

variable [Module R M]

instance : Module R (PullbackModule α M) := inferInstanceAs (Module R M)

/-- `(ofPullback α).symm` preserves scalar multiplication. -/
@[simp, grind =]
theorem symm_smul (r : R) (m : PullbackModule α M) :
    (ofPullback α).symm (r • m) = r • (ofPullback α).symm m := rfl

/-- The linear endomorphism `S : M →ₗ[R] M` transported to `PullbackModule α M`. -/
def op (α : L' →ₗ⁅R⁆ L) (S : M →ₗ[R] M) :
    PullbackModule α M →ₗ[R] PullbackModule α M :=
  S

/-- Under `(ofPullback α).symm`, `PullbackModule.op α S` acts as `S`. -/
@[simp, grind =]
theorem symm_op (S : M →ₗ[R] M) (m : PullbackModule α M) :
    (ofPullback α).symm (op α S m) = S ((ofPullback α).symm m) := rfl

/-- `PullbackModule.op α S` evaluated on `ofPullback α m`. -/
@[simp]
theorem op_ofPullback (S : M →ₗ[R] M) (m : M) :
    op α S (ofPullback α m) = ofPullback α (S m) := rfl

end Scalar

section RingModule

variable [LieRingModule L M]

instance instBracket : Bracket L' (PullbackModule α M) where
  bracket x m := ofPullback α ⁅α x, (ofPullback α).symm m⁆

/-- Bracket on `PullbackModule α M` under `(ofPullback α).symm`. -/
@[simp, grind =]
theorem symm_lie (x : L') (m : PullbackModule α M) :
    (ofPullback α).symm ⁅x, m⁆ = ⁅α x, (ofPullback α).symm m⁆ := rfl

/-- Bracket on `PullbackModule α M` evaluated on `ofPullback α m`. -/
@[simp]
theorem lie_ofPullback (x : L') (m : M) :
    ⁅x, ofPullback α m⁆ = ofPullback α ⁅α x, m⁆ := rfl

instance instLieRingModule : LieRingModule L' (PullbackModule α M) where
  add_lie x y m := (ofPullback α).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, add_lie]
  lie_add x m n := (ofPullback α).symm.injective <| by
    simp only [symm_lie, symm_add, lie_add]
  leibniz_lie x y m := (ofPullback α).symm.injective <| by
    simp only [symm_lie, symm_add, LieHom.map_lie]
    exact LieRingModule.leibniz_lie (α x) (α y) ((ofPullback α).symm m)

end RingModule

section Module

variable [Module R M] [LieRingModule L M]

instance instLieModule [LieModule R L M] : LieModule R L' (PullbackModule α M) where
  smul_lie r x m := (ofPullback α).symm.injective <| by
    rw [symm_lie, symm_smul, symm_lie, map_smul]
    exact smul_lie r (α x) ((ofPullback α).symm m)
  lie_smul r x m := (ofPullback α).symm.injective <| by
    rw [symm_lie, symm_smul, symm_smul, symm_lie]
    exact lie_smul r (α x) ((ofPullback α).symm m)

/-- Whenever `α : L' →ₗ⁅R⁆ L` intertwines `T'` and `T`, pulling back a weight-`wt` Rota–Baxter
representation `(M, S)` of `(L, T)` gives a weight-`wt` Rota–Baxter representation of `(L', T')`.
-/
theorem isLieRotaBaxterRep {wt : R} {T : L →ₗ[R] L} {T' : L' →ₗ[R] L'} {S : M →ₗ[R] M}
    [hS : IsLieRotaBaxterRep wt T S] (hα : ∀ x : L', α (T' x) = T (α x)) :
    IsLieRotaBaxterRep wt T' (op α S) where
  lie_op x m := (ofPullback α).symm.injective <| by
    simp only [symm_lie, symm_op, symm_add, symm_smul, hα x]
    exact hS.lie_op (α x) ((ofPullback α).symm m)

end Module

end Basic

end PullbackModule

end Pullback

end Representation

/-! ### Sub-Adjacent Lie Algebra Equivalence and Sub-Adjacent Modules -/

section SubAdjacent

namespace LieRotaBaxterPostLie

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The canonical `R`-linear equivalence `L ≃ₗ[R] SubAdjacentLie (LieRotaBaxterPostLie wt T)`
without unfolding the underlying type synonyms downstream. -/
def subAdjacentLieLinearEquiv (wt : R) (T : L →ₗ[R] L) [IsLieRotaBaxterOp wt T] :
    L ≃ₗ[R] SubAdjacentLie (LieRotaBaxterPostLie wt T) where
  toEquiv := (LieRotaBaxterPostLie.ofLie wt T).trans SubAdjacentLie.ofSubAdjacent
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Application of `(subAdjacentLieLinearEquiv wt T).symm` computes the underlying `L`-element. -/
theorem symm_subAdjacentLieLinearEquiv_symm_eq {wt : R} {T : L →ₗ[R] L} [IsLieRotaBaxterOp wt T]
    (x : SubAdjacentLie (LieRotaBaxterPostLie wt T)) :
    (subAdjacentLieLinearEquiv wt T).symm x =
      (LieRotaBaxterPostLie.ofLie wt T).symm (SubAdjacentLie.ofSubAdjacent.symm x) := rfl

/-- Transported bracket formula under `(subAdjacentLieLinearEquiv wt T).symm`. -/
@[simp]
theorem symm_subAdjacentLieLinearEquiv_lie {wt : R} {T : L →ₗ[R] L} [IsLieRotaBaxterOp wt T]
    (x y : SubAdjacentLie (LieRotaBaxterPostLie wt T)) :
    (subAdjacentLieLinearEquiv wt T).symm ⁅x, y⁆ =
      ⁅T ((subAdjacentLieLinearEquiv wt T).symm x), (subAdjacentLieLinearEquiv wt T).symm y⁆ +
        ⁅(subAdjacentLieLinearEquiv wt T).symm x, T ((subAdjacentLieLinearEquiv wt T).symm y)⁆ +
        wt • ⁅(subAdjacentLieLinearEquiv wt T).symm x, (subAdjacentLieLinearEquiv wt T).symm y⁆ :=
  LieRotaBaxterPostLie.symm_subAdjacent_lie x y

/-- Transported bracket formula applied to `subAdjacentLieLinearEquiv wt T x` and `y`. -/
theorem lie_subAdjacentLieLinearEquiv {wt : R} {T : L →ₗ[R] L} [IsLieRotaBaxterOp wt T]
    (x y : L) :
    ⁅subAdjacentLieLinearEquiv wt T x, subAdjacentLieLinearEquiv wt T y⁆ =
      subAdjacentLieLinearEquiv wt T (⁅T x, y⁆ + ⁅x, T y⁆ + wt • ⁅x, y⁆) :=
  (subAdjacentLieLinearEquiv wt T).symm.injective <| by
    simp only [symm_subAdjacentLieLinearEquiv_lie, LinearEquiv.symm_apply_apply]

/-- Transported formula for `subAdjacentToTargetLieHom` via `subAdjacentLieLinearEquiv`. -/
theorem subAdjacentToTargetLieHom_subAdjacentLieLinearEquiv {wt : R} {T : L →ₗ[R] L}
    [IsLieRotaBaxterOp wt T] (x : L) :
    LieRotaBaxterPostLie.subAdjacentToTargetLieHom (wt := wt) (P := T)
      (subAdjacentLieLinearEquiv wt T x) = T x := by
  simp [LieRotaBaxterPostLie.subAdjacentToTargetLieHom_apply,
    ← symm_subAdjacentLieLinearEquiv_symm_eq]

end LieRotaBaxterPostLie

/-- Type synonym equipping a weight-`wt` Rota–Baxter module `(M, S)` with the sub-adjacent
representation `x ⋆ m = ⁅T x, m⁆ - S ⁅x, m⁆` over
`SubAdjacentLie (LieRotaBaxterPostLie wt T)`. -/
def SubAdjacentModule (M : Type*) {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] (_wt : R) (_T : L →ₗ[R] L) (_S : M →ₗ[R] M) : Type _ := M

namespace SubAdjacentModule

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- Canonical equivalence between `M` and `SubAdjacentModule M wt T S`. -/
def ofSubAdjacent (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    M ≃ SubAdjacentModule M wt T S :=
  Equiv.refl M

section Basic

variable {wt : R} {T : L →ₗ[R] L} {S : M →ₗ[R] M}

instance : AddCommGroup (SubAdjacentModule M wt T S) := inferInstanceAs (AddCommGroup M)

instance : Module R (SubAdjacentModule M wt T S) := inferInstanceAs (Module R M)

/-- Canonical `R`-linear equivalence `M ≃ₗ[R] SubAdjacentModule M wt T S`. -/
def linearEquiv (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    M ≃ₗ[R] SubAdjacentModule M wt T S where
  toEquiv := ofSubAdjacent wt T S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `(ofSubAdjacent wt T S).symm` sends `0` to `0`. -/
@[simp, grind =]
theorem symm_zero : (ofSubAdjacent wt T S).symm (0 : SubAdjacentModule M wt T S) = 0 := rfl

/-- `(ofSubAdjacent wt T S).symm` preserves addition. -/
@[simp, grind =]
theorem symm_add (m n : SubAdjacentModule M wt T S) :
    (ofSubAdjacent wt T S).symm (m + n) =
      (ofSubAdjacent wt T S).symm m + (ofSubAdjacent wt T S).symm n := rfl

/-- `(ofSubAdjacent wt T S).symm` preserves subtraction. -/
@[simp, grind =]
theorem symm_sub (m n : SubAdjacentModule M wt T S) :
    (ofSubAdjacent wt T S).symm (m - n) =
      (ofSubAdjacent wt T S).symm m - (ofSubAdjacent wt T S).symm n := rfl

/-- `(ofSubAdjacent wt T S).symm` preserves scalar multiplication. -/
@[simp, grind =]
theorem symm_smul (r : R) (m : SubAdjacentModule M wt T S) :
    (ofSubAdjacent wt T S).symm (r • m) = r • (ofSubAdjacent wt T S).symm m := rfl

/-- Forward application of `linearEquiv wt T S` coincides with `ofSubAdjacent wt T S`. -/
@[simp]
theorem linearEquiv_apply (m : M) :
    linearEquiv wt T S m = ofSubAdjacent wt T S m := rfl

/-- Inverse application of `linearEquiv wt T S` coincides with `(ofSubAdjacent wt T S).symm`. -/
@[simp]
theorem linearEquiv_symm_apply (m : SubAdjacentModule M wt T S) :
    (linearEquiv wt T S).symm m = (ofSubAdjacent wt T S).symm m := rfl

/-- The operator `S` transported to `SubAdjacentModule M wt T S`. -/
def op (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    SubAdjacentModule M wt T S →ₗ[R] SubAdjacentModule M wt T S :=
  S

/-- Under `(ofSubAdjacent wt T S).symm`, `SubAdjacentModule.op wt T S` acts as `S`. -/
@[simp, grind =]
theorem symm_op (m : SubAdjacentModule M wt T S) :
    (ofSubAdjacent wt T S).symm (op wt T S m) = S ((ofSubAdjacent wt T S).symm m) := rfl

section Bracket

variable [LieRingModule L M] [hT : IsLieRotaBaxterOp wt T]

/-- Sub-adjacent bracket action `x ⋆ m = ⁅T x, m⁆ - S ⁅x, m⁆` on
`SubAdjacentModule M wt T S`. -/
instance instBracket :
    Bracket (SubAdjacentLie (LieRotaBaxterPostLie wt T)) (SubAdjacentModule M wt T S) where
  bracket x m := ofSubAdjacent wt T S
    (⁅T ((LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm x),
        (ofSubAdjacent wt T S).symm m⁆ -
      S ⁅(LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm x,
        (ofSubAdjacent wt T S).symm m⁆)

/-- Bracket formula on `SubAdjacentModule M wt T S` under `(ofSubAdjacent wt T S).symm`. -/
@[simp, grind =]
theorem symm_lie (x : SubAdjacentLie (LieRotaBaxterPostLie wt T))
    (m : SubAdjacentModule M wt T S) :
    (ofSubAdjacent wt T S).symm ⁅x, m⁆ =
      ⁅T ((LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm x),
          (ofSubAdjacent wt T S).symm m⁆ -
        S ⁅(LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm x,
          (ofSubAdjacent wt T S).symm m⁆ := rfl

/-- Sub-adjacent bracket evaluated on canonical embeddings. -/
theorem lie_ofSubAdjacent (x : L) (m : M) :
    ⁅LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T x, ofSubAdjacent wt T S m⁆ =
      ofSubAdjacent wt T S (⁅T x, m⁆ - S ⁅x, m⁆) := rfl

section LieModule

variable [LieModule R L M]

/-- Any weight-`wt` Rota–Baxter representation `(M, S)` over `(L, T)` induces a `LieRingModule`
structure on `SubAdjacentModule M wt T S` over `SubAdjacentLie (LieRotaBaxterPostLie wt T)`. -/
instance instLieRingModule [hS : IsLieRotaBaxterRep wt T S] :
    LieRingModule (SubAdjacentLie (LieRotaBaxterPostLie wt T)) (SubAdjacentModule M wt T S) where
  add_lie x y m := (ofSubAdjacent wt T S).symm.injective <| by
    simp only [symm_lie, symm_add, map_add, add_lie]; abel
  lie_add x m n := (ofSubAdjacent wt T S).symm.injective <| by
    simp only [symm_lie, symm_add, lie_add, map_add]; abel
  leibniz_lie x y m := (ofSubAdjacent wt T S).symm.injective <| by
    simp only [symm_lie, symm_add, LieRotaBaxterPostLie.symm_subAdjacentLieLinearEquiv_lie]
    set u := (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm x
    set v := (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv wt T).symm y
    set n := (ofSubAdjacent wt T S).symm m
    rw [← hT.map_lie_rotaBaxter u v]
    simp only [lie_sub, map_sub]
    have hTu : ⁅T u, S ⁅v, n⁆⁆ - S ⁅u, S ⁅v, n⁆⁆ =
        S ⁅T u, ⁅v, n⁆⁆ + wt • S ⁅u, ⁅v, n⁆⁆ := by
      rw [hS.lie_op u ⁅v, n⁆, map_add, map_add, map_smul]; abel
    have hTv : ⁅T v, S ⁅u, n⁆⁆ - S ⁅v, S ⁅u, n⁆⁆ =
        S ⁅T v, ⁅u, n⁆⁆ + wt • S ⁅v, ⁅u, n⁆⁆ := by
      rw [hS.lie_op v ⁅u, n⁆, map_add, map_add, map_smul]; abel
    have h1 := leibniz_lie (T u) (T v) n
    have h2 : ⁅⁅T u, v⁆, n⁆ = ⁅T u, ⁅v, n⁆⁆ - ⁅v, ⁅T u, n⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie (T u) v n).symm
    have h3 : ⁅⁅u, T v⁆, n⁆ = ⁅u, ⁅T v, n⁆⁆ - ⁅T v, ⁅u, n⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie u (T v) n).symm
    have h4 : ⁅⁅u, v⁆, n⁆ = ⁅u, ⁅v, n⁆⁆ - ⁅v, ⁅u, n⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie u v n).symm
    have hJ : S ⁅⁅T u, v⁆ + ⁅u, T v⁆ + wt • ⁅u, v⁆, n⁆ =
        S ⁅T u, ⁅v, n⁆⁆ - S ⁅v, ⁅T u, n⁆⁆ + S ⁅u, ⁅T v, n⁆⁆ - S ⁅T v, ⁅u, n⁆⁆ +
          wt • S ⁅u, ⁅v, n⁆⁆ - wt • S ⁅v, ⁅u, n⁆⁆ := by
      rw [add_lie, add_lie, smul_lie, h2, h3, h4]
      simp only [map_add, map_sub, map_smul, smul_sub]; abel
    calc ⁅T u, ⁅T v, n⁆⁆ - ⁅T u, S ⁅v, n⁆⁆ - (S ⁅u, ⁅T v, n⁆⁆ - S ⁅u, S ⁅v, n⁆⁆)
        = ⁅T u, ⁅T v, n⁆⁆ - (⁅T u, S ⁅v, n⁆⁆ - S ⁅u, S ⁅v, n⁆⁆) - S ⁅u, ⁅T v, n⁆⁆ := by abel
      _ = ⁅T u, ⁅T v, n⁆⁆ - (S ⁅T u, ⁅v, n⁆⁆ + wt • S ⁅u, ⁅v, n⁆⁆) - S ⁅u, ⁅T v, n⁆⁆ := by
          rw [hTu]
      _ = (⁅⁅T u, T v⁆, n⁆ + ⁅T v, ⁅T u, n⁆⁆) -
            (S ⁅T u, ⁅v, n⁆⁆ + wt • S ⁅u, ⁅v, n⁆⁆) - S ⁅u, ⁅T v, n⁆⁆ := by rw [← h1]
      _ = (⁅⁅T u, T v⁆, n⁆ - S ⁅⁅T u, v⁆ + ⁅u, T v⁆ + wt • ⁅u, v⁆, n⁆) +
            (⁅T v, ⁅T u, n⁆⁆ - (S ⁅T v, ⁅u, n⁆⁆ + wt • S ⁅v, ⁅u, n⁆⁆) - S ⁅v, ⁅T u, n⁆⁆) := by
          rw [hJ]; abel
      _ = (⁅⁅T u, T v⁆, n⁆ - S ⁅⁅T u, v⁆ + ⁅u, T v⁆ + wt • ⁅u, v⁆, n⁆) +
            (⁅T v, ⁅T u, n⁆⁆ - (⁅T v, S ⁅u, n⁆⁆ - S ⁅v, S ⁅u, n⁆⁆) - S ⁅v, ⁅T u, n⁆⁆) := by
          rw [hTv]
      _ = ⁅⁅T u, T v⁆, n⁆ - S ⁅⁅T u, v⁆ + ⁅u, T v⁆ + wt • ⁅u, v⁆, n⁆ +
            (⁅T v, ⁅T u, n⁆⁆ - ⁅T v, S ⁅u, n⁆⁆ - (S ⁅v, ⁅T u, n⁆⁆ - S ⁅v, S ⁅u, n⁆⁆)) := by abel

/-- Any weight-`wt` Rota–Baxter representation `(M, S)` over `(L, T)` induces a `LieModule` over
`SubAdjacentLie (LieRotaBaxterPostLie wt T)`. -/
instance instLieModule [IsLieRotaBaxterRep wt T S] :
    LieModule R (SubAdjacentLie (LieRotaBaxterPostLie wt T)) (SubAdjacentModule M wt T S) where
  smul_lie r x m := (ofSubAdjacent wt T S).symm.injective <| by
    simp only [symm_lie, symm_smul, map_smul, smul_lie, smul_sub]
  lie_smul r x m := (ofSubAdjacent wt T S).symm.injective <| by
    simp only [symm_lie, symm_smul, lie_smul, map_smul, smul_sub]

end LieModule

end Bracket

section PullbackHom

variable [LieRingModule L M] [LieModule R L M]

/-- `S` is a Lie module homomorphism from `PullbackModule (subAdjacentToTargetLieHom) M` to
`SubAdjacentModule M wt T S` when `wt = 0`. -/
def ofPullbackModuleHom [IsLieRotaBaxterOp (0 : R) T] [hS : IsLieRotaBaxterRep (0 : R) T S] :
    PullbackModule (LieRotaBaxterPostLie.subAdjacentToTargetLieHom (wt := (0 : R)) (P := T)) M →ₗ⁅R,
        SubAdjacentLie (LieRotaBaxterPostLie (0 : R) T)⁆
      SubAdjacentModule M (0 : R) T S where
  toFun m := ofSubAdjacent (0 : R) T S (S ((PullbackModule.ofPullback _).symm m))
  map_add' _ _ := (ofSubAdjacent _ _ _).symm.injective <| by simp
  map_smul' _ _ := (ofSubAdjacent _ _ _).symm.injective <| by simp
  map_lie' {x m} := (ofSubAdjacent _ _ _).symm.injective <| by
    let u := (LieRotaBaxterPostLie.subAdjacentLieLinearEquiv (0 : R) T).symm x
    let n := (PullbackModule.ofPullback _).symm m
    have hrep := hS.lie_op u n
    rw [zero_smul, add_zero] at hrep
    change S ⁅T u, n⁆ = ⁅T u, S n⁆ - S ⁅u, S n⁆
    rw [hrep, map_add]; abel

/-- Pointwise evaluation of `SubAdjacentModule.ofPullbackModuleHom`. -/
@[simp, grind =]
theorem ofPullbackModuleHom_apply [IsLieRotaBaxterOp (0 : R) T] [IsLieRotaBaxterRep (0 : R) T S]
    (m : M) :
    ofPullbackModuleHom (R := R) (L := L) (T := T) (S := S)
      (PullbackModule.ofPullback _ m) = ofSubAdjacent (0 : R) T S (S m) := rfl

end PullbackHom

end Basic

end SubAdjacentModule

end SubAdjacent

/-! ### Short Exact Sequences, Short Five Lemma, and Semidirect Products -/

section Extensions

/-- A pair of Rota–Baxter Lie homomorphisms `i : H_S → E_U` and `p : E_U → G_T` forms a
Rota–Baxter Lie extension if the underlying Lie homomorphisms form a short exact sequence. -/
class IsLieRotaBaxterExtension {R H E G : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
    [LieRing E] [LieAlgebra R E] [LieRing G] [LieAlgebra R G]
    {S : H →ₗ[R] H} {U : E →ₗ[R] E} {T : G →ₗ[R] G}
    (i : LieRotaBaxterHom S U) (p : LieRotaBaxterHom U T) : Prop extends
    LieAlgebra.IsExtension i.toLieHom p.toLieHom

/-- Unbundled characterization of `RotaBaxter.IsLieRotaBaxterExtension`. -/
theorem isLieRotaBaxterExtension_iff {R H E G : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
    [LieRing E] [LieAlgebra R E] [LieRing G] [LieAlgebra R G]
    {S : H →ₗ[R] H} {U : E →ₗ[R] E} {T : G →ₗ[R] G}
    (i : LieRotaBaxterHom S U) (p : LieRotaBaxterHom U T) :
    IsLieRotaBaxterExtension i p ↔ LieAlgebra.IsExtension i.toLieHom p.toLieHom :=
  ⟨fun h ↦ h.toIsExtension, fun h ↦ { toIsExtension := h }⟩

/-- Bundled short exact sequence `0 → H_S → E_U → G_T → 0` of weight-`wt` Rota–Baxter Lie algebras
over `R`. -/
structure LieRotaBaxterExtension (R H G : Type*) [CommRing R] [LieRing H] [LieAlgebra R H]
    [LieRing G] [LieAlgebra R G] (wt : R) (S : H →ₗ[R] H) (T : G →ₗ[R] G) where
  /-- The middle Lie algebra in the extension. -/
  E : Type*
  /-- `E` is a Lie ring. -/
  instLieRing : LieRing E
  /-- `E` is an `R`-Lie algebra. -/
  instLieAlgebra : LieAlgebra R E
  /-- The Rota–Baxter operator `U` on `E`. -/
  op : E →ₗ[R] E
  /-- `op` is a Lie Rota–Baxter operator of weight `wt` on `E`. -/
  instIsLieRotaBaxterOp : IsLieRotaBaxterOp wt op
  /-- The inclusion morphism `H_S → E_U`. -/
  incl : LieRotaBaxterHom S op
  /-- The projection morphism `E_U → G_T`. -/
  proj : LieRotaBaxterHom op T
  /-- Exactness of `0 → H_S → E_U → G_T → 0`. -/
  isExtension : IsLieRotaBaxterExtension incl proj

namespace LieRotaBaxterExtension

section Basic

variable {R H G : Type*} [CommRing R] [LieRing H] [LieAlgebra R H]
  [LieRing G] [LieAlgebra R G] {wt : R} {S : H →ₗ[R] H} {T : G →ₗ[R] G}

instance (ext : LieRotaBaxterExtension R H G wt S T) : LieRing ext.E := ext.instLieRing

instance (ext : LieRotaBaxterExtension R H G wt S T) : LieAlgebra R ext.E := ext.instLieAlgebra

instance (ext : LieRotaBaxterExtension R H G wt S T) : IsLieRotaBaxterOp wt ext.op :=
  ext.instIsLieRotaBaxterOp

instance (ext : LieRotaBaxterExtension R H G wt S T) :
    IsLieRotaBaxterExtension ext.incl ext.proj :=
  ext.isExtension

/-- Forgetful projection to Mathlib's `LieAlgebra.Extension R H G`. -/
def toLieExtension (ext : LieRotaBaxterExtension R H G wt S T) : LieAlgebra.Extension R H G where
  L := ext.E
  instLieRing := ext.instLieRing
  instLieAlgebra := ext.instLieAlgebra
  incl := ext.incl.toLieHom
  proj := ext.proj.toLieHom
  IsExtension := ext.isExtension.toIsExtension

/-- `ext.incl` is injective. -/
theorem incl_injective (ext : LieRotaBaxterExtension R H G wt S T) :
    Function.Injective ext.incl :=
  ext.toLieExtension.incl_injective

/-- `ext.proj` is surjective. -/
theorem proj_surjective (ext : LieRotaBaxterExtension R H G wt S T) :
    Function.Surjective ext.proj :=
  ext.toLieExtension.proj_surjective

/-- Composition `ext.proj (ext.incl h) = 0`. -/
@[simp, grind =]
theorem proj_incl (ext : LieRotaBaxterExtension R H G wt S T) (h : H) :
    ext.proj (ext.incl h) = 0 :=
  ext.toLieExtension.proj_incl h

/-- Exactness criterion: an element `e : ext.E` lies in `ker ext.proj` iff `e = ext.incl h` for
a (unique) `h : H`. -/
theorem mem_ker_iff_exists_incl (ext : LieRotaBaxterExtension R H G wt S T) (e : ext.E) :
    ext.proj e = 0 ↔ ∃ h : H, ext.incl h = e := by
  have hker : ext.proj e = 0 ↔ e ∈ (ext.proj.toLieHom.ker : LieSubalgebra R ext.E) := by
    rw [LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker]; rfl
  rw [hker, ← ext.isExtension.exact]
  exact LieHom.mem_range (f := ext.incl.toLieHom) e

/-- Canonical Lie algebra isomorphism `H ≃ₗ⁅R⁆ ext.proj.toLieHom.ker` from the kernel of the
extension to the kernel ideal of the projection. -/
noncomputable def toKer (ext : LieRotaBaxterExtension R H G wt S T) :
    H ≃ₗ⁅R⁆ ext.proj.toLieHom.ker :=
  ext.toLieExtension.toKer

/-- Coercion of `ext.toKer h` to `ext.E` is `ext.incl h`. -/
@[simp]
theorem coe_toKer (ext : LieRotaBaxterExtension R H G wt S T) (h : H) :
    (ext.toKer h : ext.E) = ext.incl h := rfl

/-- Applying `ext.incl` to `ext.toKer.symm v` recovers `(v : ext.E)`. -/
@[simp]
theorem incl_toKer_symm (ext : LieRotaBaxterExtension R H G wt S T) (v : ext.proj.toLieHom.ker) :
    ext.incl (ext.toKer.symm v) = v :=
  (coe_toKer ext (ext.toKer.symm v)).symm.trans
    (congrArg Subtype.val (ext.toKer.apply_symm_apply v))

/-- `ext.toKer.symm` applied to `⟨ext.incl h, _⟩` returns `h`. -/
@[simp]
theorem toKer_symm_incl (ext : LieRotaBaxterExtension R H G wt S T) (h : H)
    (hh : ext.incl h ∈ ext.proj.toLieHom.ker) :
    ext.toKer.symm ⟨ext.incl h, hh⟩ = h :=
  ext.incl_injective <| by simp

/-- The Rota–Baxter operator `ext.op` preserves `ext.proj.toLieHom.ker`. -/
theorem op_mem_ker (ext : LieRotaBaxterExtension R H G wt S T) {e : ext.E}
    (he : e ∈ ext.proj.toLieHom.ker) : ext.op e ∈ ext.proj.toLieHom.ker := by
  rw [LieHom.mem_ker] at he ⊢
  change ext.proj (ext.op e) = 0
  rw [ext.proj.map_op, show ext.proj e = 0 from he, map_zero]

/-- On `ext.proj.toLieHom.ker`, `ext.op` corresponds via `ext.toKer` to `S`. -/
@[simp]
theorem toKer_symm_op (ext : LieRotaBaxterExtension R H G wt S T) {e : ext.E}
    (he : e ∈ ext.proj.toLieHom.ker) :
    ext.toKer.symm ⟨ext.op e, ext.op_mem_ker he⟩ = S (ext.toKer.symm ⟨e, he⟩) := by
  apply ext.incl_injective
  calc
    ext.incl (ext.toKer.symm ⟨ext.op e, ext.op_mem_ker he⟩)
        = ext.op e := ext.incl_toKer_symm ⟨ext.op e, ext.op_mem_ker he⟩
    _ = ext.op (ext.incl (ext.toKer.symm ⟨e, he⟩)) := by rw [ext.incl_toKer_symm]
    _ = ext.incl (S (ext.toKer.symm ⟨e, he⟩)) := (ext.incl.map_op _).symm

end Basic

section ShortFive

variable {R H H' G G' : Type*} [CommRing R]
  [LieRing H] [LieAlgebra R H] [LieRing H'] [LieAlgebra R H']
  [LieRing G] [LieAlgebra R G] [LieRing G'] [LieAlgebra R G']
  {wt : R} {S : H →ₗ[R] H} {S' : H' →ₗ[R] H'} {T : G →ₗ[R] G} {T' : G' →ₗ[R] G'}

/-- **Short Five Lemma** for Rota–Baxter Lie extensions over an arbitrary commutative ring `R`:
any Rota–Baxter Lie morphism `φ : ext.E → ext'.E` sitting in a commuting diagram between
equivalences `β : H_S ≃ H'_S'` and `α : G_T ≃ G'_T'` is bijective. -/
theorem bijective_of_diagram_comm_equiv
    (ext : LieRotaBaxterExtension R H G wt S T)
    (ext' : LieRotaBaxterExtension R H' G' wt S' T')
    (β : LieRotaBaxterEquiv S S') (α : LieRotaBaxterEquiv T T')
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl.comp β.toLieRotaBaxterHom)
    (hproj : ext'.proj.comp φ = α.toLieRotaBaxterHom.comp ext.proj) :
    Function.Bijective φ := by
  refine ⟨fun x y hxy ↦ sub_eq_zero.mp ?_, fun y ↦ ?_⟩
  · have hpx : ext.proj (x - y) = 0 := by
      have hp0 : α (ext.proj (x - y)) = 0 := by
        have := congrArg (fun f : LieRotaBaxterHom ext.op T' ↦ f (x - y)) hproj
        simpa [LieRotaBaxterHom.comp_apply, map_sub, hxy] using this.symm
      exact EquivLike.injective α (by simpa using hp0)
    obtain ⟨h, hh⟩ := (ext.mem_ker_iff_exists_incl (x - y)).mp hpx
    have hbh : φ (ext.incl h) = 0 := by rw [hh, map_sub, hxy, sub_self]
    have hcomp := congrArg (fun f : LieRotaBaxterHom S ext'.op ↦ f h) hincl
    simp only [LieRotaBaxterHom.comp_apply, hbh,
      LieRotaBaxterEquiv.coe_toLieRotaBaxterHom] at hcomp
    have hh0 : h = 0 := EquivLike.injective β (ext'.incl_injective (by simpa using hcomp.symm))
    rw [← hh, hh0, map_zero]
  · obtain ⟨x₁, hx₁⟩ := ext.proj_surjective (α.symm (ext'.proj y))
    have hy : ext'.proj (y - φ x₁) = 0 := by
      have hc := congrArg (fun f : LieRotaBaxterHom ext.op T' ↦ f x₁) hproj
      simp only [LieRotaBaxterHom.comp_apply, LieRotaBaxterEquiv.coe_toLieRotaBaxterHom,
        hx₁] at hc
      change ext'.proj (y - φ x₁) = 0
      have ha : α (α.symm (ext'.proj y)) = ext'.proj y := α.apply_symm_apply (ext'.proj y)
      rw [map_sub, hc, ha, sub_self]
    obtain ⟨h', hh'⟩ := (ext'.mem_ker_iff_exists_incl (y - φ x₁)).mp hy
    refine ⟨x₁ + ext.incl (β.symm h'), ?_⟩
    have hc := congrArg (fun f : LieRotaBaxterHom S ext'.op ↦ f (β.symm h')) hincl
    simp only [LieRotaBaxterHom.comp_apply, LieRotaBaxterEquiv.coe_toLieRotaBaxterHom] at hc
    have hb : β (β.symm h') = h' := β.apply_symm_apply h'
    rw [map_add, hc, hb, hh']
    abel

/-- Special case of the Short Five Lemma when `β = id` and `α = id`: any morphism between
extensions of `G_T` by `H_S` commuting with inclusions and projections is bijective. -/
theorem bijective_of_diagram_comm
    (ext ext' : LieRotaBaxterExtension R H G wt S T)
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl)
    (hproj : ext'.proj.comp φ = ext.proj) :
    Function.Bijective φ :=
  bijective_of_diagram_comm_equiv ext ext' (LieRotaBaxterEquiv.refl S)
    (LieRotaBaxterEquiv.refl T) φ hincl hproj

/-- Canonical Rota–Baxter Lie equivalence constructed from a morphism of extensions commuting with
inclusions and projections. -/
noncomputable def equivOfDiagramComm
    (ext ext' : LieRotaBaxterExtension R H G wt S T)
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl)
    (hproj : ext'.proj.comp φ = ext.proj) :
    LieRotaBaxterEquiv ext.op ext'.op :=
  let bij := bijective_of_diagram_comm ext ext' φ hincl hproj
  let e : ext.E ≃ ext'.E := Equiv.ofBijective φ bij
  { (LieHom.inverse φ.toLieHom e.symm e.left_inv e.right_inv |> fun _ ↦
      { φ.toLieHom with
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv } : ext.E ≃ₗ⁅R⁆ ext'.E) with
    map_op' := φ.map_op }

/-- Evaluation of `equivOfDiagramComm` coincides with `φ`. -/
@[simp, grind =]
theorem equivOfDiagramComm_apply
    (ext ext' : LieRotaBaxterExtension R H G wt S T)
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl)
    (hproj : ext'.proj.comp φ = ext.proj) (x : ext.E) :
    equivOfDiagramComm ext ext' φ hincl hproj x = φ x := rfl

/-- `equivOfDiagramComm` preserves `incl`. -/
theorem equivOfDiagramComm_incl
    (ext ext' : LieRotaBaxterExtension R H G wt S T)
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl)
    (hproj : ext'.proj.comp φ = ext.proj) (h : H) :
    equivOfDiagramComm ext ext' φ hincl hproj (ext.incl h) = ext'.incl h :=
  congrArg (fun f : LieRotaBaxterHom S ext'.op ↦ f h) hincl

/-- `equivOfDiagramComm` commutes with `proj`. -/
theorem proj_equivOfDiagramComm
    (ext ext' : LieRotaBaxterExtension R H G wt S T)
    (φ : LieRotaBaxterHom ext.op ext'.op)
    (hincl : φ.comp ext.incl = ext'.incl)
    (hproj : ext'.proj.comp φ = ext.proj) (x : ext.E) :
    ext'.proj (equivOfDiagramComm ext ext' φ hincl hproj x) = ext.proj x :=
  congrArg (fun f : LieRotaBaxterHom ext.op T ↦ f x) hproj

end ShortFive

end LieRotaBaxterExtension

section SemidirectProduct

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Op

variable [AddCommGroup M] [Module R M]

/-- The componentwise linear endomorphism `T ⊕ S` on the representation semidirect product
`LieAlgebra.LieModuleSemidirect L M`. -/
def semidirectOp (T : L →ₗ[R] L) (S : M →ₗ[R] M) :
    LieAlgebra.LieModuleSemidirect L M →ₗ[R] LieAlgebra.LieModuleSemidirect L M where
  toFun z := ⟨T z.liePart, S z.modPart⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- `liePart` of `semidirectOp T S z`. -/
@[simp, grind =]
theorem liePart_semidirectOp (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (z : LieAlgebra.LieModuleSemidirect L M) :
    (semidirectOp T S z).liePart = T z.liePart := rfl

/-- `modPart` of `semidirectOp T S z`. -/
@[simp, grind =]
theorem modPart_semidirectOp (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    (z : LieAlgebra.LieModuleSemidirect L M) :
    (semidirectOp T S z).modPart = S z.modPart := rfl

/-- For any weight-`wt` Rota–Baxter Lie algebra `(L, T)` and weight-`wt` Rota–Baxter
representation `(M, S)`, the direct-sum operator `T ⊕ S` is a weight-`wt` Lie Rota–Baxter
operator on `LieAlgebra.LieModuleSemidirect L M`. -/
instance instIsLieRotaBaxterOpSemidirectOp [LieRingModule L M] [LieModule R L M]
    {wt : R} {T : L →ₗ[R] L} {S : M →ₗ[R] M}
    [hT : IsLieRotaBaxterOp wt T] [hS : IsLieRotaBaxterRep wt T S] :
    IsLieRotaBaxterOp wt (semidirectOp T S) where
  map_lie_rotaBaxter z₁ z₂ := by
    ext
    · simp only [LieAlgebra.LieModuleSemidirect.liePart_lie, liePart_semidirectOp,
        LieAlgebra.LieModuleSemidirect.liePart_add, LieAlgebra.LieModuleSemidirect.liePart_smul]
      exact hT.map_lie_rotaBaxter z₁.liePart z₂.liePart
    · simp only [LieAlgebra.LieModuleSemidirect.modPart_lie, modPart_semidirectOp,
        liePart_semidirectOp, LieAlgebra.LieModuleSemidirect.modPart_add,
        LieAlgebra.LieModuleSemidirect.modPart_smul, map_add, map_sub, map_smul, smul_sub]
      rw [hS.lie_op z₁.liePart z₂.modPart, hS.lie_op z₂.liePart z₁.modPart]
      simp only [map_add, map_smul]
      abel

end Op

section SemidirectExtension

variable [LieRing M] [LieAlgebra R M] [IsLieAbelian M] [LieRingModule L M] [LieModule R L M]

/-- Canonical split Rota–Baxter Lie extension
`0 → M_S → (L ⋊ M)_{T ⊕ S} → L_T → 0` associated to an abelian Rota–Baxter Lie representation
`(M, S)` of `(L, T)`. -/
def semidirectExtension (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp wt T] [IsLieRotaBaxterRep wt T S] :
    LieRotaBaxterExtension R M L wt S T where
  E := LieAlgebra.LieModuleSemidirect L M
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  op := semidirectOp T S
  instIsLieRotaBaxterOp := instIsLieRotaBaxterOpSemidirectOp
  incl :=
    { toLinearMap := LieAlgebra.LieModuleSemidirect.inrLinearMap R L M
      map_lie' := fun {m₁ m₂} ↦ by
        ext
        · simp
        · simp [trivial_lie_zero]
      map_op' := fun m ↦ by ext <;> simp }
  proj :=
    { toLieHom := LieAlgebra.LieModuleSemidirect.fstLieHom R L M
      map_op' := fun z ↦ rfl }
  isExtension :=
    { ker_eq_bot := by
        rw [LieHom.ker_eq_bot]
        intro m₁ m₂ hm
        exact congrArg LieAlgebra.LieModuleSemidirect.modPart hm
      range_eq_top := by
        rw [LieHom.range_eq_top]
        intro x
        exact ⟨LieAlgebra.LieModuleSemidirect.inlLieHom R L M x, rfl⟩
      exact := by
        ext z
        simp only [LieHom.mem_range]
        constructor
        · rintro ⟨m, rfl⟩; rfl
        · intro hz
          rw [LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker] at hz
          change z.liePart = 0 at hz
          refine ⟨z.modPart, ?_⟩
          ext
          · exact hz.symm
          · rfl }

/-- Inclusion formula in `semidirectExtension`. -/
@[simp, grind =]
theorem semidirectExtension_incl (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp wt T] [IsLieRotaBaxterRep wt T S] (m : M) :
    (semidirectExtension wt T S).incl m = LieAlgebra.LieModuleSemidirect.inrLinearMap R L M m := rfl

/-- Projection formula in `semidirectExtension`. -/
@[simp, grind =]
theorem semidirectExtension_proj (wt : R) (T : L →ₗ[R] L) (S : M →ₗ[R] M)
    [IsLieRotaBaxterOp wt T] [IsLieRotaBaxterRep wt T S]
    (z : LieAlgebra.LieModuleSemidirect L M) :
    (semidirectExtension wt T S).proj z = z.liePart := rfl

end SemidirectExtension

end SemidirectProduct

end Extensions

/-! ### Non-Vacuity and Separation Witnesses on `M₂(R)` -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

section ConjHelper

variable {R : Type*} [CommRing R]

private def conjMatrixLieEquiv
    (P PInv : Matrix (Fin 2) (Fin 2) R)
    (h1 : P * PInv = 1) (h2 : PInv * P = 1) :
    Matrix (Fin 2) (Fin 2) R ≃ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R where
  toFun X := P * X * PInv
  invFun X := PInv * X * P
  left_inv X := by
    calc PInv * (P * X * PInv) * P
        = (PInv * P) * X * (PInv * P) := by simp only [mul_assoc]
      _ = X := by rw [h2, one_mul, mul_one]
  right_inv X := by
    calc P * (PInv * X * P) * PInv
        = (P * PInv) * X * (P * PInv) := by simp only [mul_assoc]
      _ = X := by rw [h1, one_mul, mul_one]
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp
  map_lie' {X Y} := by
    simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
    have hXY : P * X * PInv * (P * Y * PInv) = P * (X * Y) * PInv := by
      calc P * X * PInv * (P * Y * PInv)
          = P * X * (PInv * P) * Y * PInv := by simp only [mul_assoc]
        _ = P * (X * Y) * PInv := by rw [h2]; simp [mul_assoc]
    have hYX : P * Y * PInv * (P * X * PInv) = P * (Y * X) * PInv := by
      calc P * Y * PInv * (P * X * PInv)
          = P * Y * (PInv * P) * X * PInv := by simp only [mul_assoc]
        _ = P * (Y * X) * PInv := by rw [h2]; simp [mul_assoc]
    rw [hXY, hYX]

private theorem conjMatrixLieEquiv_apply
    (P PInv : Matrix (Fin 2) (Fin 2) R)
    (h1 : P * PInv = 1) (h2 : PInv * P = 1) (X : Matrix (Fin 2) (Fin 2) R) :
    conjMatrixLieEquiv P PInv h1 h2 X = P * X * PInv := rfl

end ConjHelper

variable (R : Type*) [CommRing R]

/-- Conjugation by `I + E_{0,1}` on `M₂(R)` is a Rota–Baxter Lie automorphism with respect to
`RotaBaxter.lowerToUpperMatrixEnd R`. -/
def matrixConjShearEquiv :
    LieRotaBaxterEquiv (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R) :=
  let P : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![0, 1]]
  let PInv : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, -1], ![0, 1]]
  have h1 : P * PInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, PInv, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : PInv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, PInv, Matrix.mul_apply, Fin.sum_univ_two]
  { toFun X := P * X * PInv
    invFun X := PInv * X * P
    left_inv X := by
      calc PInv * (P * X * PInv) * P
          = (PInv * P) * X * (PInv * P) := by simp only [mul_assoc]
        _ = X := by rw [h2, one_mul, mul_one]
    right_inv X := by
      calc P * (PInv * X * P) * PInv
          = (P * PInv) * X * (P * PInv) := by simp only [mul_assoc]
        _ = X := by rw [h1, one_mul, mul_one]
    map_add' _ _ := by simp [mul_add, add_mul]
    map_smul' _ _ := by simp
    map_lie' {X Y} := by
      simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul]
      have hXY : P * X * PInv * (P * Y * PInv) = P * (X * Y) * PInv := by
        calc P * X * PInv * (P * Y * PInv)
            = P * X * (PInv * P) * Y * PInv := by simp only [mul_assoc]
          _ = P * (X * Y) * PInv := by rw [h2]; simp [mul_assoc]
      have hYX : P * Y * PInv * (P * X * PInv) = P * (Y * X) * PInv := by
        calc P * Y * PInv * (P * X * PInv)
            = P * Y * (PInv * P) * X * PInv := by simp only [mul_assoc]
          _ = P * (Y * X) * PInv := by rw [h2]; simp [mul_assoc]
      rw [hXY, hYX]
    map_op' := fun X ↦ by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, PInv, lowerToUpperMatrixEnd_apply, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two] }

/-- Evaluation formula for `matrixConjShearEquiv R`. -/
@[simp]
theorem matrixConjShearEquiv_apply (X : Matrix (Fin 2) (Fin 2) R) :
    matrixConjShearEquiv R X =
      Matrix.of ![![1, 1], ![0, 1]] * X * Matrix.of ![![1, -1], ![0, 1]] := rfl

/-- Over any nontrivial commutative ring `R`, `matrixConjShearEquiv R` is a nontrivial
Rota–Baxter Lie automorphism. -/
theorem matrixConjShearEquiv_ne_one [Nontrivial R] : matrixConjShearEquiv R ≠ 1 := fun h ↦ by
  have h2 := congr_fun₂ (DFunLike.congr_fun h (Matrix.of ![![0, 0], ![0, 1]])) 0 1
  simp only [matrixConjShearEquiv_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, mul_one, zero_mul, add_zero, zero_add] at h2
  change (1 : R) = 0 at h2
  exact one_ne_zero h2

private def shearLowerMatrix : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![1, 1]]

private def shearLowerMatrixInv : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![-1, 1]]

private lemma shearLowerMatrix_mul_inv :
    shearLowerMatrix R * shearLowerMatrixInv R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearLowerMatrix, shearLowerMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma shearLowerMatrixInv_mul :
    shearLowerMatrixInv R * shearLowerMatrix R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [shearLowerMatrix, shearLowerMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by `I + E_{1,0}` is a Lie algebra automorphism of `M₂(R)` that does not commute
with `RotaBaxter.lowerToUpperMatrixEnd R` over any nontrivial commutative ring `R`. -/
theorem not_commute_matrixConjLower [Nontrivial R] :
    ∃ φ : Matrix (Fin 2) (Fin 2) R ≃ₗ⁅R⁆ Matrix (Fin 2) (Fin 2) R,
      ∃ X : Matrix (Fin 2) (Fin 2) R,
        φ (lowerToUpperMatrixEnd R X) ≠ lowerToUpperMatrixEnd R (φ X) := by
  refine ⟨conjMatrixLieEquiv (shearLowerMatrix R) (shearLowerMatrixInv R)
      (shearLowerMatrix_mul_inv R) (shearLowerMatrixInv_mul R),
    Matrix.of ![![1, 0], ![0, 0]], fun h ↦ ?_⟩
  have h01 := congr_fun₂ h 0 1
  simp [conjMatrixLieEquiv_apply, shearLowerMatrix, shearLowerMatrixInv,
    lowerToUpperMatrixEnd_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit non-abelian weight-zero Rota–Baxter Lie extension
`0 → M₂(R)_T → (M₂(R) × M₂(R))_{T × T} → M₂(R)_T → 0` over any commutative ring `R`. -/
def prodMatrixExtension :
    LieRotaBaxterExtension R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) 0
      (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R) where
  E := Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R
  instLieRing := inferInstance
  instLieAlgebra := inferInstance
  op := LinearMap.prodMap (lowerToUpperMatrixEnd R) (lowerToUpperMatrixEnd R)
  instIsLieRotaBaxterOp :=
    { map_lie_rotaBaxter := fun x y ↦ by
        ext i j
        · exact congr_fun₂
            (IsLieRotaBaxterOp.map_lie_rotaBaxter (wt := (0 : R)) (P := lowerToUpperMatrixEnd R)
              x.1 y.1) i j
        · exact congr_fun₂
            (IsLieRotaBaxterOp.map_lie_rotaBaxter (wt := (0 : R)) (P := lowerToUpperMatrixEnd R)
              x.2 y.2) i j }
  incl :=
    { toLieHom := LieHom.inl R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
      map_op' := fun x ↦ by
        change (lowerToUpperMatrixEnd R x, (0 : Matrix (Fin 2) (Fin 2) R)) =
          (lowerToUpperMatrixEnd R x, lowerToUpperMatrixEnd R 0)
        exact Prod.ext rfl (map_zero (lowerToUpperMatrixEnd R)).symm }
  proj :=
    { toLieHom := LieHom.snd R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R)
      map_op' := fun _ ↦ rfl }
  isExtension :=
    { ker_eq_bot := by
        rw [LieHom.ker_eq_bot]
        intro a b hab
        exact congrArg Prod.fst hab
      range_eq_top := by
        rw [LieHom.range_eq_top]
        intro y
        exact ⟨(0, y), rfl⟩
      exact := by
        ext z
        simp only [LieHom.mem_range]
        constructor
        · rintro ⟨a, rfl⟩; rfl
        · intro hz
          rw [LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker] at hz
          change z.2 = 0 at hz
          exact ⟨z.1, Prod.ext rfl hz.symm⟩ }

end Witnesses

end RotaBaxter
