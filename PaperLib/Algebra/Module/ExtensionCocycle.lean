module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Additivity of the Yoneda Comparison and Symmetric Two-Cocycle Extensions

Additivity and linearity of the Yoneda-to-derived $\mathrm{Ext}^1$ comparison on
`TauCeti.CategoryTheory.Exact.YonedaExt` and symmetric $2$-cocycle classification of abelian group
extensions:

1. **Additivity and linearity of `toExt` (`namespace TauCeti.ExactStructure.Ext1`)**: `toExt`
   preserves Baer addition, negation, subtraction, and `R`-scalar action, upgrading `abelianEquiv`
   to `abelianAddEquiv` and `abelianLinearEquiv`.
2. **Symmetric $2$-cocycles and Baer-sum classification (`namespace AddCommGroup`)**: pointed
   symmetric $2$-cocycles modulo pointed $2$-coboundaries (`SymmetricCocycleExt A B`) are
   isomorphic via `symmetricCocycleExtAddEquiv` to Yoneda $\mathrm{Ext}^1_{\mathrm{Ab}}$ via
   `TwistedBiprod f`, yielding Baer divisible splitting and the modulo-$2$ carry extension.

## Main declarations

- `TauCeti.ExactStructure.Ext1.toExt_add`, `TauCeti.ExactStructure.Ext1.toExtAddMonoidHom`,
  `TauCeti.ExactStructure.Ext1.abelianAddEquiv`, `TauCeti.ExactStructure.Ext1.abelianLinearEquiv`
- `AddCommGroup.IsSymmetricTwoCocycle`, `AddCommGroup.SymmetricTwoCocycle`,
  `AddCommGroup.symmetricTwoCoboundary`, `AddCommGroup.SymmetricCocycleExt`,
  `AddCommGroup.TwistedBiprod`, `AddCommGroup.cocycleExtension`,
  `AddCommGroup.symmetricCocycleExtAddEquiv`,
  `AddCommGroup.SymmetricCocycleExt.instSubsingletonOfDivisibleBy`,
  `AddCommGroup.modTwoCarryCocycle`, `AddCommGroup.twistedBiprodModTwoCarryAddEquivZModFour`,
  `AddCommGroup.nontrivial_symmetricCocycleExt_zmod_two`
-/

@[expose] public section

/-! ### Additivity of the Yoneda--Derived `Ext¹` Comparison -/

namespace TauCeti.ExactStructure.Ext1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {E : ExactStructure C} {Z X : C}

/-- The comparison `toExt` from Yoneda extensions of any exact structure on an abelian category to
Mathlib's derived `Ext` preserves the Baer sum. -/
@[simp] theorem toExt_add (ξ₁ ξ₂ : E.Ext1 Z X) : (ξ₁ + ξ₂).toExt = ξ₁.toExt + ξ₂.toExt := by
  have hdesc : Limits.biprod.desc (𝟙 X) (𝟙 X) = Limits.biprod.fst + Limits.biprod.snd := by
    apply Limits.biprod.hom_ext' <;> simp
  rw [add_def, toExt_pullback, toExt_pushout, hdesc, Ext.mk₀_add, Ext.comp_add,
    ← toExt_pushout, ← toExt_pushout, biprod_pushout_fst, biprod_pushout_snd,
    Ext.comp_add, ← toExt_pullback, ← toExt_pullback]
  simp

/-- The comparison `toExt` preserves negation of Yoneda extension classes. -/
@[simp] theorem toExt_neg (ξ : E.Ext1 Z X) : (-ξ).toExt = -ξ.toExt := by
  rw [neg_eq_pushout, toExt_pushout, Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id]

/-- The comparison `toExt` preserves subtraction of Yoneda extension classes. -/
@[simp] theorem toExt_sub (ξ₁ ξ₂ : E.Ext1 Z X) : (ξ₁ - ξ₂).toExt = ξ₁.toExt - ξ₂.toExt := by
  rw [sub_eq_add_neg, toExt_add, toExt_neg, ← sub_eq_add_neg]

/-- Bundled additive group homomorphism `E.Ext1 Z X →+ Ext.{w} Z X 1` comparing the Baer sum on
Yoneda extensions with addition in derived `Ext`. -/
noncomputable def toExtAddMonoidHom (E : ExactStructure C) (Z X : C) :
    E.Ext1 Z X →+ Ext.{w} Z X 1 where
  toFun := toExt
  map_zero' := toExt_zero
  map_add' := toExt_add

/-- Definitional underlying function of `toExtAddMonoidHom`. -/
theorem toExtAddMonoidHom_def (E : ExactStructure C) (Z X : C) :
    (toExtAddMonoidHom E Z X : E.Ext1 Z X → Ext.{w} Z X 1) = toExt := rfl

@[simp, grind =] theorem toExtAddMonoidHom_apply (ξ : E.Ext1 Z X) :
    toExtAddMonoidHom E Z X ξ = ξ.toExt := rfl

/-- In an abelian category with enough projectives, Yoneda `Ext¹` for the canonical abelian exact
structure with its Baer sum is canonically isomorphic as an abelian group to derived `Ext¹`. -/
noncomputable def abelianAddEquiv [EnoughProjectives C] (Z X : C) :
    (ExactStructure.abelian C).Ext1 Z X ≃+ Ext.{w} Z X 1 where
  toEquiv := abelianEquiv Z X
  map_add' x y := by simp [toExt_add]

@[simp, grind =] theorem abelianAddEquiv_apply [EnoughProjectives C]
    (ξ : (ExactStructure.abelian C).Ext1 Z X) :
    (abelianAddEquiv Z X ξ : Ext.{w} Z X 1) = ξ.toExt := abelianEquiv_apply ξ

@[simp, grind =] theorem abelianAddEquiv_symm_apply [EnoughProjectives C] (α : Ext.{w} Z X 1) :
    (abelianAddEquiv Z X).symm α = (abelianEquiv Z X).symm α := rfl

@[simp] theorem abelianAddEquiv_toEquiv [EnoughProjectives C] (Z X : C) :
    ((abelianAddEquiv Z X : (ExactStructure.abelian C).Ext1 Z X ≃+ Ext.{w} Z X 1) :
      (ExactStructure.abelian C).Ext1 Z X ≃ Ext.{w} Z X 1) = abelianEquiv Z X := rfl

section Linear

variable (R : Type t) [Ring R] [Linear R C]

/-- In an `R`-linear abelian category, `toExt` is `R`-linear. -/
@[simp]
theorem toExt_smul (r : R) (ξ : E.Ext1 Z X) : (r • ξ).toExt = r • ξ.toExt := by
  rw [smul_eq_pushout, toExt_pushout, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]

/-- Bundled `R`-linear comparison map `E.Ext1 Z X →ₗ[R] Ext.{w} Z X 1`. -/
noncomputable def toExtLinearMap (E : ExactStructure C) (Z X : C) :
    E.Ext1 Z X →ₗ[R] Ext.{w} Z X 1 where
  toFun := toExt
  map_add' := toExt_add
  map_smul' := toExt_smul R

/-- Definitional underlying function of `toExtLinearMap`. -/
theorem toExtLinearMap_def (E : ExactStructure C) (Z X : C) :
    (toExtLinearMap R E Z X : E.Ext1 Z X → Ext.{w} Z X 1) = toExt := rfl

@[simp, grind =] theorem toExtLinearMap_apply (ξ : E.Ext1 Z X) :
    toExtLinearMap R E Z X ξ = ξ.toExt := rfl

/-- In an `R`-linear abelian category with enough projectives, Yoneda `Ext¹` is `R`-linearly
isomorphic to derived `Ext¹`. -/
noncomputable def abelianLinearEquiv [EnoughProjectives C] (Z X : C) :
    (ExactStructure.abelian C).Ext1 Z X ≃ₗ[R] Ext.{w} Z X 1 where
  __ := abelianAddEquiv Z X
  map_smul' r x := by simp [toExt_smul]

@[simp, grind =] theorem abelianLinearEquiv_apply [EnoughProjectives C]
    (ξ : (ExactStructure.abelian C).Ext1 Z X) :
    (abelianLinearEquiv R Z X ξ : Ext.{w} Z X 1) = ξ.toExt := abelianEquiv_apply ξ

@[simp, grind =] theorem abelianLinearEquiv_symm_apply [EnoughProjectives C] (α : Ext.{w} Z X 1) :
    (abelianLinearEquiv R Z X).symm α = (abelianEquiv Z X).symm α := rfl

end Linear

end TauCeti.ExactStructure.Ext1

/-! ### Symmetric Two-Cocycles and Classification of Abelian Extensions -/

namespace AddCommGroup

section SymmetricTwoCocycle

universe u v u' v'

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
variable {A' : Type u'} {B' : Type v'} [AddCommGroup A'] [AddCommGroup B']

/-- A curried binary map `f : A → A → B` between additive commutative groups is a *pointed
symmetric $2$-cocycle* if `f 0 b = 0`, `f a 0 = 0`, `f a b = f b a`, and
`f a b + f (a + b) c = f b c + f a (b + c)`. -/
def IsSymmetricTwoCocycle (f : A → A → B) : Prop :=
  (∀ b : A, f 0 b = 0) ∧ (∀ a : A, f a 0 = 0) ∧ (∀ a b : A, f a b = f b a) ∧
    ∀ a b c : A, f a b + f (a + b) c = f b c + f a (b + c)

/-- Definitional expansion of `AddCommGroup.IsSymmetricTwoCocycle`. -/
theorem isSymmetricTwoCocycle_def (f : A → A → B) :
    IsSymmetricTwoCocycle f =
      ((∀ b : A, f 0 b = 0) ∧ (∀ a : A, f a 0 = 0) ∧ (∀ a b : A, f a b = f b a) ∧
        ∀ a b c : A, f a b + f (a + b) c = f b c + f a (b + c)) := rfl

@[simp, grind =]
theorem isSymmetricTwoCocycle_iff (f : A → A → B) :
    IsSymmetricTwoCocycle f ↔
      (∀ b : A, f 0 b = 0) ∧ (∀ a : A, f a 0 = 0) ∧ (∀ a b : A, f a b = f b a) ∧
        ∀ a b c : A, f a b + f (a + b) c = f b c + f a (b + c) := Iff.rfl

/-- The zero binary map is a pointed symmetric $2$-cocycle. -/
theorem IsSymmetricTwoCocycle.zero : IsSymmetricTwoCocycle (0 : A → A → B) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Pointwise sum of pointed symmetric $2$-cocycles. -/
theorem IsSymmetricTwoCocycle.add {f g : A → A → B} (hf : IsSymmetricTwoCocycle f)
    (hg : IsSymmetricTwoCocycle g) : IsSymmetricTwoCocycle (f + g) := by
  rcases hf with ⟨hf0l, hf0r, hfc, hfk⟩; rcases hg with ⟨hg0l, hg0r, hgc, hgk⟩
  refine ⟨fun b ↦ by simp [hf0l, hg0l], fun a ↦ by simp [hf0r, hg0r],
    fun a b ↦ by simp [hfc a b, hgc a b], fun a b c ↦ ?_⟩
  simp only [Pi.add_apply]
  calc f a b + g a b + (f (a + b) c + g (a + b) c)
      = (f a b + f (a + b) c) + (g a b + g (a + b) c) := by abel
    _ = (f b c + f a (b + c)) + (g b c + g a (b + c)) := by rw [hfk a b c, hgk a b c]
    _ = f b c + g b c + (f a (b + c) + g a (b + c)) := by abel

/-- Pointwise negation of a pointed symmetric $2$-cocycle. -/
theorem IsSymmetricTwoCocycle.neg {f : A → A → B} (hf : IsSymmetricTwoCocycle f) :
    IsSymmetricTwoCocycle (-f) := by
  rcases hf with ⟨hf0l, hf0r, hfc, hfk⟩
  refine ⟨fun b ↦ by simp [hf0l], fun a ↦ by simp [hf0r],
    fun a b ↦ by simp [hfc a b], fun a b c ↦ ?_⟩
  simp only [Pi.neg_apply]
  have h := congrArg Neg.neg (hfk a b c)
  calc -f a b + -f (a + b) c = -(f a b + f (a + b) c) := by abel
    _ = -(f b c + f a (b + c)) := h
    _ = -f b c + -f a (b + c) := by abel

/-- Non-tautology witness: the constant map `(a, b) ↦ (1 : ℤ)` is not a pointed symmetric
$2$-cocycle. -/
theorem not_isSymmetricTwoCocycle_const_one_int :
    ¬ IsSymmetricTwoCocycle (fun _ _ : ℤ ↦ (1 : ℤ)) :=
  fun h ↦ one_ne_zero (h.1 0)

variable (A B) in
/-- Bundled pointed symmetric $2$-cocycle `f : A → A → B` between additive commutative groups. -/
@[ext]
structure SymmetricTwoCocycle : Type (max u v) where
  /-- Underlying binary factor-set map `A → A → B`. -/
  toFun : A → A → B
  /-- Left normalization `f 0 b = 0`. -/
  map_zero_left' : ∀ b : A, toFun 0 b = 0
  /-- Right normalization `f a 0 = 0`. -/
  map_zero_right' : ∀ a : A, toFun a 0 = 0
  /-- Symmetry `f a b = f b a`. -/
  map_comm' : ∀ a b : A, toFun a b = toFun b a
  /-- Associativity $2$-cocycle law `f a b + f (a + b) c = f b c + f a (b + c)`. -/
  cocycle' : ∀ a b c : A, toFun a b + toFun (a + b) c = toFun b c + toFun a (b + c)

namespace SymmetricTwoCocycle

/-- Coercion of `SymmetricTwoCocycle A B` to a curried binary function `A → A → B`. -/
instance instCoeFun : CoeFun (SymmetricTwoCocycle A B) (fun _ ↦ A → A → B) :=
  ⟨SymmetricTwoCocycle.toFun⟩

@[simp, grind =] theorem map_zero_left (f : SymmetricTwoCocycle A B) (b : A) : f 0 b = 0 :=
  f.map_zero_left' b

@[simp, grind =] theorem map_zero_right (f : SymmetricTwoCocycle A B) (a : A) : f a 0 = 0 :=
  f.map_zero_right' a

/-- Symmetry of a pointed symmetric $2$-cocycle: `f a b = f b a`. -/
theorem map_comm (f : SymmetricTwoCocycle A B) (a b : A) : f a b = f b a := f.map_comm' a b

/-- Associativity $2$-cocycle identity: `f a b + f (a + b) c = f b c + f a (b + c)`. -/
theorem cocycle (f : SymmetricTwoCocycle A B) (a b c : A) :
    f a b + f (a + b) c = f b c + f a (b + c) := f.cocycle' a b c

/-- Every bundled `SymmetricTwoCocycle` satisfies `IsSymmetricTwoCocycle`. -/
theorem isSymmetricTwoCocycle (f : SymmetricTwoCocycle A B) : IsSymmetricTwoCocycle f :=
  ⟨f.map_zero_left, f.map_zero_right, f.map_comm, f.cocycle⟩

/-- Bundles `f : A → A → B` satisfying `IsSymmetricTwoCocycle f` into `SymmetricTwoCocycle A B`. -/
def ofIsSymmetricTwoCocycle (f : A → A → B) (hf : IsSymmetricTwoCocycle f) :
    SymmetricTwoCocycle A B := ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

@[simp, grind =]
theorem ofIsSymmetricTwoCocycle_apply (f : A → A → B) (hf : IsSymmetricTwoCocycle f) (a b : A) :
    ofIsSymmetricTwoCocycle f hf a b = f a b := rfl

/-- Zero pointed symmetric $2$-cocycle. -/
instance instZero : Zero (SymmetricTwoCocycle A B) :=
  ⟨ofIsSymmetricTwoCocycle 0 IsSymmetricTwoCocycle.zero⟩

/-- Pointwise addition of pointed symmetric $2$-cocycles. -/
instance instAdd : Add (SymmetricTwoCocycle A B) :=
  ⟨fun f g ↦
    ofIsSymmetricTwoCocycle (⇑f + ⇑g) (f.isSymmetricTwoCocycle.add g.isSymmetricTwoCocycle)⟩

/-- Pointwise negation of a pointed symmetric $2$-cocycle. -/
instance instNeg : Neg (SymmetricTwoCocycle A B) :=
  ⟨fun f ↦ ofIsSymmetricTwoCocycle (-⇑f) f.isSymmetricTwoCocycle.neg⟩

@[simp, grind =] theorem zero_apply (a b : A) : (0 : SymmetricTwoCocycle A B) a b = 0 := rfl

@[simp, grind =] theorem add_apply (f g : SymmetricTwoCocycle A B) (a b : A) :
    (f + g) a b = f a b + g a b := rfl

@[simp, grind =] theorem neg_apply (f : SymmetricTwoCocycle A B) (a b : A) : (-f) a b = -f a b :=
  rfl

/-- Pointwise additive commutative group structure on `SymmetricTwoCocycle A B`. -/
instance instAddCommGroup : AddCommGroup (SymmetricTwoCocycle A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ add_assoc _ _ _)
  zero_add _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ zero_add _)
  add_zero _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ add_zero _)
  neg_add_cancel _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ neg_add_cancel _)
  add_comm _ _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ add_comm _ _)

@[simp, grind =] theorem sub_apply (f g : SymmetricTwoCocycle A B) (a b : A) :
    (f - g) a b = f a b - g a b := by rw [sub_eq_add_neg, add_apply, neg_apply, ← sub_eq_add_neg]

/-- Contravariant pullback of pointed symmetric $2$-cocycles along `v : A' →+ A`. -/
def pullback (v : A' →+ A) : SymmetricTwoCocycle A B →+ SymmetricTwoCocycle A' B where
  toFun f := ⟨fun a b ↦ f (v a) (v b), fun _ ↦ by simp, fun _ ↦ by simp,
    fun a b ↦ f.map_comm (v a) (v b),
    fun a b c ↦ by simpa only [map_add] using f.cocycle (v a) (v b) (v c)⟩
  map_zero' := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ rfl)
  map_add' _ _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ rfl)

@[simp, grind =] theorem pullback_apply (v : A' →+ A) (f : SymmetricTwoCocycle A B) (a b : A') :
    pullback v f a b = f (v a) (v b) := rfl

/-- Covariant pushout of pointed symmetric $2$-cocycles along `u : B →+ B'`. -/
def pushout (u : B →+ B') : SymmetricTwoCocycle A B →+ SymmetricTwoCocycle A B' where
  toFun f := ⟨fun a b ↦ u (f a b), fun _ ↦ by simp, fun _ ↦ by simp,
    fun a b ↦ congrArg u (f.map_comm a b),
    fun a b c ↦ by simpa only [map_add] using congrArg u (f.cocycle a b c)⟩
  map_zero' := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ map_zero u)
  map_add' f₁ f₂ := SymmetricTwoCocycle.ext (funext₂ fun a b ↦ map_add u (f₁ a b) (f₂ a b))

@[simp, grind =] theorem pushout_apply (u : B →+ B') (f : SymmetricTwoCocycle A B) (a b : A) :
    pushout u f a b = u (f a b) := rfl

end SymmetricTwoCocycle

/-- Additive coboundary homomorphism sending a pointed map `g : ZeroHom A B` (`g 0 = 0`) to its
symmetric $2$-coboundary `(a, b) ↦ g a + g b - g (a + b)`. -/
def symmetricTwoCoboundary : ZeroHom A B →+ SymmetricTwoCocycle A B where
  toFun g := ⟨fun a b ↦ g a + g b - g (a + b), fun _ ↦ by simp, fun _ ↦ by simp,
    fun a b ↦ by rw [add_comm (g a) (g b), add_comm a b],
    fun a b c ↦ by rw [add_assoc a b c]; abel⟩
  map_zero' := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ by simp)
  map_add' _ _ := SymmetricTwoCocycle.ext (funext₂ fun _ _ ↦ by
    simp only [add_apply, SymmetricTwoCocycle.add_apply]; abel)

/-- Definitional expansion of `AddCommGroup.symmetricTwoCoboundary`. -/
theorem symmetricTwoCoboundary_def (g : ZeroHom A B) :
    ⇑(symmetricTwoCoboundary g) = fun a b ↦ g a + g b - g (a + b) := rfl

@[simp, grind =] theorem symmetricTwoCoboundary_apply (g : ZeroHom A B) (a b : A) :
    symmetricTwoCoboundary g a b = g a + g b - g (a + b) := rfl

/-- `g : ZeroHom A B` lies in `ker symmetricTwoCoboundary` iff `g` is additive. -/
theorem mem_ker_symmetricTwoCoboundary_iff {g : ZeroHom A B} :
    g ∈ symmetricTwoCoboundary.ker ↔ ∀ a b : A, g (a + b) = g a + g b := by
  simp only [AddMonoidHom.mem_ker, SymmetricTwoCocycle.ext_iff, funext_iff,
    symmetricTwoCoboundary_apply, SymmetricTwoCocycle.zero_apply, sub_eq_zero]
  exact forall₂_congr fun _ _ ↦ eq_comm

variable (A B) in
/-- Additive subgroup of `SymmetricTwoCocycle A B` consisting of pointed $2$-coboundaries. -/
def symmetricTwoCoboundarySubgroup : AddSubgroup (SymmetricTwoCocycle A B) :=
  symmetricTwoCoboundary.range

/-- Definitional expansion of `AddCommGroup.symmetricTwoCoboundarySubgroup`. -/
theorem symmetricTwoCoboundarySubgroup_def :
    symmetricTwoCoboundarySubgroup A B = symmetricTwoCoboundary.range := rfl

@[simp, grind =] theorem mem_symmetricTwoCoboundarySubgroup_iff {f : SymmetricTwoCocycle A B} :
    f ∈ symmetricTwoCoboundarySubgroup A B ↔ ∃ g : ZeroHom A B, symmetricTwoCoboundary g = f :=
  Iff.rfl

variable (A B) in
/-- Symmetric $2$-cocycle cohomology group
`SymmetricTwoCocycle A B ⧸ symmetricTwoCoboundarySubgroup A B`. -/
def SymmetricCocycleExt : Type (max u v) :=
  SymmetricTwoCocycle A B ⧸ symmetricTwoCoboundarySubgroup A B

/-- Definitional expansion of `AddCommGroup.SymmetricCocycleExt`. -/
theorem symmetricCocycleExt_def :
    SymmetricCocycleExt A B = (SymmetricTwoCocycle A B ⧸ symmetricTwoCoboundarySubgroup A B) := rfl

/-- Canonical additive commutative group structure on `SymmetricCocycleExt A B`. -/
instance SymmetricCocycleExt.instAddCommGroup : AddCommGroup (SymmetricCocycleExt A B) :=
  inferInstanceAs (AddCommGroup (SymmetricTwoCocycle A B ⧸ symmetricTwoCoboundarySubgroup A B))

/-- Canonical quotient homomorphism `SymmetricTwoCocycle A B →+ SymmetricCocycleExt A B`. -/
def SymmetricCocycleExt.mk : SymmetricTwoCocycle A B →+ SymmetricCocycleExt A B :=
  QuotientAddGroup.mk' (symmetricTwoCoboundarySubgroup A B)

/-- `SymmetricCocycleExt.mk` is surjective. -/
theorem SymmetricCocycleExt.mk_surjective :
    Function.Surjective
      (SymmetricCocycleExt.mk : SymmetricTwoCocycle A B → SymmetricCocycleExt A B) :=
  QuotientAddGroup.mk'_surjective (symmetricTwoCoboundarySubgroup A B)

@[simp, grind =]
theorem SymmetricCocycleExt.mk_eq_zero_iff {f : SymmetricTwoCocycle A B} :
    SymmetricCocycleExt.mk f = 0 ↔ f ∈ symmetricTwoCoboundarySubgroup A B :=
  QuotientAddGroup.eq_zero_iff f

/-- Two pointed symmetric $2$-cocycles define the same class in `SymmetricCocycleExt A B` iff their
difference is a $2$-coboundary. -/
theorem SymmetricCocycleExt.mk_eq_mk_iff {f₁ f₂ : SymmetricTwoCocycle A B} :
    SymmetricCocycleExt.mk f₁ = SymmetricCocycleExt.mk f₂ ↔
      f₁ - f₂ ∈ symmetricTwoCoboundarySubgroup A B := by
  rw [← sub_eq_zero, ← map_sub, SymmetricCocycleExt.mk_eq_zero_iff]

/-- Contravariant pullback on `SymmetricCocycleExt` along `v : A' →+ A`. -/
def SymmetricCocycleExt.pullback (v : A' →+ A) :
    SymmetricCocycleExt A B →+ SymmetricCocycleExt A' B :=
  QuotientAddGroup.map (symmetricTwoCoboundarySubgroup A B) (symmetricTwoCoboundarySubgroup A' B)
    (SymmetricTwoCocycle.pullback v) (by
      rintro _ ⟨g, rfl⟩; refine ⟨g.comp v.toZeroHom, ?_⟩; ext a b; simp)

@[simp, grind =]
theorem SymmetricCocycleExt.pullback_mk (v : A' →+ A) (f : SymmetricTwoCocycle A B) :
    SymmetricCocycleExt.pullback v (SymmetricCocycleExt.mk f) =
      SymmetricCocycleExt.mk (SymmetricTwoCocycle.pullback v f) := rfl

/-- Covariant pushout on `SymmetricCocycleExt` along `u : B →+ B'`. -/
def SymmetricCocycleExt.pushout (u : B →+ B') :
    SymmetricCocycleExt A B →+ SymmetricCocycleExt A B' :=
  QuotientAddGroup.map (symmetricTwoCoboundarySubgroup A B) (symmetricTwoCoboundarySubgroup A B')
    (SymmetricTwoCocycle.pushout u) (by
      rintro _ ⟨g, rfl⟩; refine ⟨u.toZeroHom.comp g, ?_⟩; ext a b; simp)

@[simp, grind =]
theorem SymmetricCocycleExt.pushout_mk (u : B →+ B') (f : SymmetricTwoCocycle A B) :
    SymmetricCocycleExt.pushout u (SymmetricCocycleExt.mk f) =
      SymmetricCocycleExt.mk (SymmetricTwoCocycle.pushout u f) := rfl

/-- Covariant pushout on `SymmetricCocycleExt` is additive in `u : B →+ B'`. -/
@[simp]
theorem SymmetricCocycleExt.pushout_add (u₁ u₂ : B →+ B') (x : SymmetricCocycleExt A B) :
    SymmetricCocycleExt.pushout (u₁ + u₂) x =
      SymmetricCocycleExt.pushout u₁ x + SymmetricCocycleExt.pushout u₂ x := by
  obtain ⟨f, rfl⟩ := SymmetricCocycleExt.mk_surjective x
  rw [SymmetricCocycleExt.pushout_mk, SymmetricCocycleExt.pushout_mk,
    SymmetricCocycleExt.pushout_mk, ← map_add]
  congr 1

/-! #### Twisted Biproduct Extension $B \times_f A$ -/

/-- Twisted biproduct carrier $B \times_f A$ of `f : SymmetricTwoCocycle A B`, with addition
`(b₁, a₁) + (b₂, a₂) = (b₁ + b₂ + f a₁ a₂, a₁ + a₂)`. -/
@[ext]
structure TwistedBiprod (f : SymmetricTwoCocycle A B) : Type (max u v) where
  /-- First coordinate in the kernel abelian group `B`. -/
  fst : B
  /-- Second coordinate in the quotient abelian group `A`. -/
  snd : A

namespace TwistedBiprod

/-- Zero element `(0, 0)` of `TwistedBiprod f`. -/
instance instZero (f : SymmetricTwoCocycle A B) : Zero (TwistedBiprod f) := ⟨⟨0, 0⟩⟩

/-- Twisted addition `(b₁, a₁) + (b₂, a₂) = (b₁ + b₂ + f a₁ a₂, a₁ + a₂)` on `TwistedBiprod f`. -/
instance instAdd (f : SymmetricTwoCocycle A B) : Add (TwistedBiprod f) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst + f x.snd y.snd, x.snd + y.snd⟩⟩

/-- Twisted negation `-(b, a) = (-b - f a (-a), -a)` on `TwistedBiprod f`. -/
instance instNeg (f : SymmetricTwoCocycle A B) : Neg (TwistedBiprod f) :=
  ⟨fun x ↦ ⟨-x.fst - f x.snd (-x.snd), -x.snd⟩⟩

@[simp, grind =] theorem zero_fst (f : SymmetricTwoCocycle A B) :
    (0 : TwistedBiprod f).fst = 0 := rfl

@[simp, grind =] theorem zero_snd (f : SymmetricTwoCocycle A B) :
    (0 : TwistedBiprod f).snd = 0 := rfl

@[simp, grind =] theorem add_fst (f : SymmetricTwoCocycle A B) (x y : TwistedBiprod f) :
    (x + y).fst = x.fst + y.fst + f x.snd y.snd := rfl

@[simp, grind =] theorem add_snd (f : SymmetricTwoCocycle A B) (x y : TwistedBiprod f) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (f : SymmetricTwoCocycle A B) (x : TwistedBiprod f) :
    (-x).fst = -x.fst - f x.snd (-x.snd) := rfl

@[simp, grind =] theorem neg_snd (f : SymmetricTwoCocycle A B) (x : TwistedBiprod f) :
    (-x).snd = -x.snd := rfl

/-- Twisted additive commutative group structure on `TwistedBiprod f`. -/
instance instAddCommGroup (f : SymmetricTwoCocycle A B) : AddCommGroup (TwistedBiprod f) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := TwistedBiprod.ext (by
    have hc := f.cocycle x.snd y.snd z.snd
    simp only [add_fst, add_snd]
    calc x.fst + y.fst + f x.snd y.snd + z.fst + f (x.snd + y.snd) z.snd
        = x.fst + y.fst + z.fst + (f x.snd y.snd + f (x.snd + y.snd) z.snd) := by abel
      _ = x.fst + y.fst + z.fst + (f y.snd z.snd + f x.snd (y.snd + z.snd)) := by rw [hc]
      _ = x.fst + (y.fst + z.fst + f y.snd z.snd) + f x.snd (y.snd + z.snd) := by abel)
    (add_assoc x.snd y.snd z.snd)
  zero_add x := TwistedBiprod.ext (by simp) (zero_add x.snd)
  add_zero x := TwistedBiprod.ext (by simp) (add_zero x.snd)
  neg_add_cancel x := TwistedBiprod.ext
    (by simp only [add_fst, neg_fst, neg_snd, zero_fst]; rw [f.map_comm (-x.snd) x.snd]; abel)
    (neg_add_cancel x.snd)
  add_comm x y := TwistedBiprod.ext
    (by simp only [add_fst]; rw [f.map_comm x.snd y.snd]; abel)
    (add_comm x.snd y.snd)

@[simp, grind =] theorem sub_snd (f : SymmetricTwoCocycle A B) (x y : TwistedBiprod f) :
    (x - y).snd = x.snd - y.snd := by rw [sub_eq_add_neg, add_snd, neg_snd, ← sub_eq_add_neg]

@[simp, grind =] theorem sub_fst (f : SymmetricTwoCocycle A B) (x y : TwistedBiprod f) :
    (x - y).fst = x.fst + (-y.fst - f y.snd (-y.snd)) + f x.snd (-y.snd) := by
  rw [sub_eq_add_neg, add_fst, neg_fst, neg_snd]

/-- Canonical left inclusion `b ↦ (b, 0)` of `B` into `TwistedBiprod f`. -/
def inl (f : SymmetricTwoCocycle A B) : B →+ TwistedBiprod f where
  toFun b := ⟨b, 0⟩
  map_zero' := rfl
  map_add' _ _ := TwistedBiprod.ext (by simp) (by simp)

@[simp, grind =] theorem inl_apply (f : SymmetricTwoCocycle A B) (b : B) : inl f b = ⟨b, 0⟩ := rfl

/-- Canonical right projection `(b, a) ↦ a` from `TwistedBiprod f` onto `A`. -/
def sndHom (f : SymmetricTwoCocycle A B) : TwistedBiprod f →+ A where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem sndHom_apply (f : SymmetricTwoCocycle A B) (x : TwistedBiprod f) :
    sndHom f x = x.snd := rfl

/-- The canonical left inclusion `inl f : B →+ TwistedBiprod f` is injective. -/
theorem inl_injective (f : SymmetricTwoCocycle A B) : Function.Injective (inl f) :=
  fun _ _ h ↦ congrArg TwistedBiprod.fst h

/-- The canonical right projection `sndHom f : TwistedBiprod f →+ A` is surjective. -/
theorem sndHom_surjective (f : SymmetricTwoCocycle A B) : Function.Surjective (sndHom f) :=
  fun a ↦ ⟨⟨0, a⟩, rfl⟩

/-- The pair `inl f` and `sndHom f` is exact at `TwistedBiprod f`. -/
theorem exact_inl_sndHom (f : SymmetricTwoCocycle A B) : Function.Exact (inl f) (sndHom f) :=
  fun x ↦ ⟨fun hx ↦ ⟨x.fst, TwistedBiprod.ext rfl hx.symm⟩,
    fun ⟨_, hb⟩ ↦ congrArg TwistedBiprod.snd hb.symm⟩

end TwistedBiprod

end SymmetricTwoCocycle

/-! #### Baer-Sum Isomorphism with Yoneda `Ext¹` of `AddCommGrpCat` -/

section YonedaClassification

open CategoryTheory CategoryTheory.Limits TauCeti.ExactStructure

universe u

variable {A B B' : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']

/-- The canonical short exact Yoneda extension `0 → B → B ×_f A → A → 0` in `AddCommGrpCat.{u}`
associated to `f : SymmetricTwoCocycle A B`. -/
noncomputable def cocycleExtension (f : SymmetricTwoCocycle A B) :
    (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B) where
  obj := AddCommGrpCat.of (TwistedBiprod f)
  f := AddCommGrpCat.ofHom (TwistedBiprod.inl f)
  g := AddCommGrpCat.ofHom (TwistedBiprod.sndHom f)
  zero := by ext b; rfl
  conflation := by
    rw [TauCeti.ExactStructure.abelian_conflation]
    exact ShortComplex.ShortExact.mk'
      ((ShortComplex.ab_exact_iff_function_exact _).mpr (TwistedBiprod.exact_inl_sndHom f))
      ((AddCommGrpCat.mono_iff_injective _).mpr (TwistedBiprod.inl_injective f))
      ((AddCommGrpCat.epi_iff_surjective _).mpr (TwistedBiprod.sndHom_surjective f))

@[simp, grind =] theorem cocycleExtension_obj (f : SymmetricTwoCocycle A B) :
    (cocycleExtension f).obj = AddCommGrpCat.of (TwistedBiprod f) := rfl

@[simp, grind =] theorem cocycleExtension_f (f : SymmetricTwoCocycle A B) :
    (cocycleExtension f).f = AddCommGrpCat.ofHom (TwistedBiprod.inl f) := rfl

@[simp, grind =] theorem cocycleExtension_g (f : SymmetricTwoCocycle A B) :
    (cocycleExtension f).g = AddCommGrpCat.ofHom (TwistedBiprod.sndHom f) := rfl

/-- Chosen pointed set-theoretic section `ZeroHom A e.obj` of an extension `e` in
`AddCommGrpCat.{u}`. -/
noncomputable def extensionPointedSection
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B)) : ZeroHom A e.obj where
  toFun a := by classical exact if a = 0 then 0 else (e.shortExact.ab_surjective_g a).choose
  map_zero' := by simp

@[simp]
theorem g_extensionPointedSection
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B)) (a : A) :
    e.g (extensionPointedSection e a) = a := by
  classical
  dsimp [extensionPointedSection]
  split_ifs with ha
  · subst ha; exact map_zero e.g.hom
  · exact (e.shortExact.ab_surjective_g a).choose_spec

/-- The pointed symmetric $2$-cocycle `f_s : SymmetricTwoCocycle A B` extracted from a pointed
section `s : ZeroHom A e.obj` (`∀ a, e.g (s a) = a`) of an abelian group extension `e`,
characterized uniquely by `e.f (f_s a₁ a₂) = s a₁ + s a₂ - s (a₁ + a₂)`. -/
noncomputable def extensionSectionCocycle
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) :
    SymmetricTwoCocycle A B :=
  have hex : ∀ a₁ a₂ : A, ∃ b : B, e.f b = s a₁ + s a₂ - s (a₁ + a₂) := fun a₁ a₂ ↦
    ((ShortComplex.ab_exact_iff_function_exact _).mp e.shortExact.exact _).mp
      (by rw [map_sub e.g.hom, map_add e.g.hom, hs a₁, hs a₂, hs (a₁ + a₂), sub_self])
  { toFun := fun a₁ a₂ ↦ (hex a₁ a₂).choose
    map_zero_left' := fun b ↦ e.shortExact.ab_injective_f (by
      rw [(hex 0 b).choose_spec, map_zero, zero_add, zero_add, sub_self, map_zero e.f.hom])
    map_zero_right' := fun a ↦ e.shortExact.ab_injective_f (by
      rw [(hex a 0).choose_spec, map_zero, add_zero, add_zero, sub_self, map_zero e.f.hom])
    map_comm' := fun a₁ a₂ ↦ e.shortExact.ab_injective_f (by
      rw [(hex a₁ a₂).choose_spec, (hex a₂ a₁).choose_spec, add_comm (s a₁) (s a₂),
        add_comm a₁ a₂])
    cocycle' := fun a₁ a₂ a₃ ↦ e.shortExact.ab_injective_f (by
      rw [map_add e.f.hom, map_add e.f.hom, (hex a₁ a₂).choose_spec,
        (hex (a₁ + a₂) a₃).choose_spec, (hex a₂ a₃).choose_spec,
        (hex a₁ (a₂ + a₃)).choose_spec, add_assoc a₁ a₂ a₃]
      abel) }

@[simp, grind =] theorem f_extensionSectionCocycle
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) (a₁ a₂ : A) :
    e.f (extensionSectionCocycle e s hs a₁ a₂) = s a₁ + s a₂ - s (a₁ + a₂) :=
  Exists.choose_spec (p := fun b : B ↦ e.f b = s a₁ + s a₂ - s (a₁ + a₂)) _

/-- Uniqueness of the pointed symmetric $2$-cocycle associated to a pointed section `(s, hs)`. -/
theorem eq_extensionSectionCocycle
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) (f : SymmetricTwoCocycle A B)
    (hf : ∀ a₁ a₂ : A, e.f (f a₁ a₂) = s a₁ + s a₂ - s (a₁ + a₂)) :
    f = extensionSectionCocycle e s hs :=
  SymmetricTwoCocycle.ext (funext₂ fun a₁ a₂ ↦ e.shortExact.ab_injective_f
    ((hf a₁ a₂).trans (f_extensionSectionCocycle e s hs a₁ a₂).symm))

/-- Every abelian group extension `e` is Yoneda equivalent to `cocycleExtension` of the factor set
of any pointed section `(s, hs)`. -/
theorem cocycleExtension_rel_of_section
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) :
    (cocycleExtension (extensionSectionCocycle e s hs)).Rel e := by
  let fs := extensionSectionCocycle e s hs
  let φ : TwistedBiprod fs →+ e.obj :=
    { toFun := fun x ↦ e.f x.fst + s x.snd
      map_zero' := by simp [map_zero e.f.hom]
      map_add' := fun x y ↦ by
        change e.f.hom ((x + y).fst) + s ((x + y).snd) =
          (e.f.hom x.fst + s x.snd) + (e.f.hom y.fst + s y.snd)
        rw [TwistedBiprod.add_fst, TwistedBiprod.add_snd, map_add e.f.hom, map_add e.f.hom]
        change (e.f.hom x.fst + e.f.hom y.fst + e.f (fs x.snd y.snd)) + s (x.snd + y.snd) =
          (e.f.hom x.fst + s x.snd) + (e.f.hom y.fst + s y.snd)
        rw [f_extensionSectionCocycle e s hs x.snd y.snd]
        abel }
  refine (Extension.rel_def _ _).mpr ⟨AddCommGrpCat.ofHom φ, ?_, ?_⟩
  · ext b
    change e.f b + s 0 = e.f b
    rw [map_zero s, add_zero]
  · ext x
    change e.g (e.f x.fst + s x.snd) = x.snd
    rw [map_add e.g.hom, ShortComplex.ab_zero_apply e.shortComplex x.fst, zero_add, hs x.snd]

private lemma sectionCocycle_sub_mem_coboundary_of_rel
    {e₁ e₂ : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B)}
    (hrel : e₁.Rel e₂)
    (s₁ : ZeroHom A e₁.obj) (hs₁ : ∀ a : A, e₁.g (s₁ a) = a)
    (s₂ : ZeroHom A e₂.obj) (hs₂ : ∀ a : A, e₂.g (s₂ a) = a) :
    extensionSectionCocycle e₁ s₁ hs₁ - extensionSectionCocycle e₂ s₂ hs₂ ∈
      symmetricTwoCoboundarySubgroup A B := by
  obtain ⟨φ, hfφ, hgφ⟩ := (Extension.rel_def _ _).mp hrel
  have hex : ∀ a : A, ∃ b : B, e₂.f b = φ (s₁ a) - s₂ a := fun a ↦ by
    apply ((ShortComplex.ab_exact_iff_function_exact _).mp e₂.shortExact.exact _).mp
    have hg_eq : e₂.g.hom (φ (s₁ a)) = e₁.g (s₁ a) := ConcreteCategory.congr_hom hgφ (s₁ a)
    change e₂.g.hom (φ (s₁ a) - s₂ a) = 0
    rw [map_sub e₂.g.hom, hg_eq]
    exact sub_eq_zero.mpr ((hs₁ a).trans (hs₂ a).symm)
  let g : ZeroHom A B :=
    { toFun := fun a ↦ (hex a).choose
      map_zero' := e₂.shortExact.ab_injective_f (by
        rw [(hex 0).choose_spec, map_zero s₁, map_zero s₂]
        exact (sub_zero _).trans ((map_zero φ.hom).trans (map_zero e₂.f.hom).symm)) }
  have hg_spec : ∀ a : A, e₂.f (g a) = φ (s₁ a) - s₂ a := fun a ↦ (hex a).choose_spec
  refine ⟨g, ?_⟩
  ext a₁ a₂
  apply e₂.shortExact.ab_injective_f
  have hf_eq : φ (e₁.f (extensionSectionCocycle e₁ s₁ hs₁ a₁ a₂)) =
      e₂.f (extensionSectionCocycle e₁ s₁ hs₁ a₁ a₂) :=
    ConcreteCategory.congr_hom hfφ (extensionSectionCocycle e₁ s₁ hs₁ a₁ a₂)
  calc e₂.f (symmetricTwoCoboundary g a₁ a₂)
      = e₂.f (g a₁) + e₂.f (g a₂) - e₂.f (g (a₁ + a₂)) := by
          rw [symmetricTwoCoboundary_apply]
          exact (map_sub e₂.f.hom (g a₁ + g a₂) (g (a₁ + a₂))).trans
            (congrArg (· - _) (map_add e₂.f.hom (g a₁) (g a₂)))
    _ = (φ (s₁ a₁) - s₂ a₁) + (φ (s₁ a₂) - s₂ a₂) - (φ (s₁ (a₁ + a₂)) - s₂ (a₁ + a₂)) := by
          rw [hg_spec a₁, hg_spec a₂, hg_spec (a₁ + a₂)]
    _ = φ (s₁ a₁ + s₁ a₂ - s₁ (a₁ + a₂)) - (s₂ a₁ + s₂ a₂ - s₂ (a₁ + a₂)) := by
          have hφ : φ (s₁ a₁ + s₁ a₂ - s₁ (a₁ + a₂)) = φ (s₁ a₁) + φ (s₁ a₂) - φ (s₁ (a₁ + a₂)) :=
            (map_sub φ.hom _ _).trans (congrArg (· - _) (map_add φ.hom _ _))
          rw [hφ]; abel
    _ = φ (e₁.f (extensionSectionCocycle e₁ s₁ hs₁ a₁ a₂)) -
          e₂.f (extensionSectionCocycle e₂ s₂ hs₂ a₁ a₂) := by
          rw [f_extensionSectionCocycle, f_extensionSectionCocycle]
    _ = e₂.f ((extensionSectionCocycle e₁ s₁ hs₁ - extensionSectionCocycle e₂ s₂ hs₂) a₁ a₂) := by
          rw [hf_eq, SymmetricTwoCocycle.sub_apply]
          exact (map_sub e₂.f.hom _ _).symm

private lemma extensionSectionCocycle_cocycleExtension (f : SymmetricTwoCocycle A B) :
    extensionSectionCocycle (cocycleExtension f)
      ({ toFun := fun a : A ↦ (⟨0, a⟩ : (cocycleExtension f).obj), map_zero' := rfl } :
        ZeroHom A (cocycleExtension f).obj)
      (fun _ ↦ rfl) = f := by
  let s₀ : ZeroHom A (cocycleExtension f).obj :=
    { toFun := fun a ↦ (⟨0, a⟩ : (cocycleExtension f).obj), map_zero' := rfl }
  ext a₁ a₂
  apply (cocycleExtension f).shortExact.ab_injective_f
  have hf := f_extensionSectionCocycle (cocycleExtension f) s₀ (fun _ ↦ rfl) a₁ a₂
  refine hf.trans ?_
  refine TwistedBiprod.ext ?_ ?_
  · change ((⟨0, a₁⟩ : TwistedBiprod f) + ⟨0, a₂⟩ - ⟨0, a₁ + a₂⟩).fst = f a₁ a₂
    simp only [TwistedBiprod.sub_fst, TwistedBiprod.add_fst, TwistedBiprod.add_snd]; abel
  · change ((⟨0, a₁⟩ : TwistedBiprod f) + ⟨0, a₂⟩ - ⟨0, a₁ + a₂⟩).snd = 0
    simp only [TwistedBiprod.sub_snd, TwistedBiprod.add_snd, sub_self]

/-- Two twisted biproduct extensions `cocycleExtension f₁` and `cocycleExtension f₂` are Yoneda
equivalent if and only if `f₁ - f₂` is a pointed $2$-coboundary. -/
theorem cocycleExtension_rel_iff {f₁ f₂ : SymmetricTwoCocycle A B} :
    (cocycleExtension f₁).Rel (cocycleExtension f₂) ↔
      f₁ - f₂ ∈ symmetricTwoCoboundarySubgroup A B := by
  refine ⟨fun hrel ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hmem := sectionCocycle_sub_mem_coboundary_of_rel hrel
      ⟨fun a ↦ (⟨0, a⟩ : (cocycleExtension f₁).obj), rfl⟩ (fun _ ↦ rfl)
      ⟨fun a ↦ (⟨0, a⟩ : (cocycleExtension f₂).obj), rfl⟩ (fun _ ↦ rfl)
    rwa [extensionSectionCocycle_cocycleExtension f₁,
      extensionSectionCocycle_cocycleExtension f₂] at hmem
  · have hfg : ∀ a₁ a₂ : A, f₁ a₁ a₂ - f₂ a₁ a₂ = g a₁ + g a₂ - g (a₁ + a₂) := fun a₁ a₂ ↦ by
      rw [← SymmetricTwoCocycle.sub_apply, ← hg]; rfl
    let ψ : TwistedBiprod f₁ →+ TwistedBiprod f₂ :=
      { toFun := fun x ↦ ⟨x.fst + g x.snd, x.snd⟩
        map_zero' := TwistedBiprod.ext (by simp) rfl
        map_add' := fun x y ↦ TwistedBiprod.ext (by
          simp only [TwistedBiprod.add_fst, TwistedBiprod.add_snd]
          calc x.fst + y.fst + f₁ x.snd y.snd + g (x.snd + y.snd)
              = x.fst + y.fst + f₂ x.snd y.snd +
                  (f₁ x.snd y.snd - f₂ x.snd y.snd) + g (x.snd + y.snd) := by abel
            _ = x.fst + y.fst + f₂ x.snd y.snd +
                  (g x.snd + g y.snd - g (x.snd + y.snd)) + g (x.snd + y.snd) := by
                  rw [hfg x.snd y.snd]
            _ = x.fst + g x.snd + (y.fst + g y.snd) + f₂ x.snd y.snd := by abel) rfl }
    refine (Extension.rel_def _ _).mpr ⟨AddCommGrpCat.ofHom ψ, ?_, ?_⟩
    · ext b; exact TwistedBiprod.ext (by change b + g 0 = b; simp) rfl
    · ext x; rfl

private noncomputable def ext1ToCocycleFun :
    (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
      (AddCommGrpCat.of A) (AddCommGrpCat.of B) → SymmetricCocycleExt A B :=
  Ext1.lift
    (fun e ↦ SymmetricCocycleExt.mk
      (extensionSectionCocycle e (extensionPointedSection e) (g_extensionPointedSection e)))
    (fun e₁ e₂ h ↦ SymmetricCocycleExt.mk_eq_mk_iff.mpr
      (sectionCocycle_sub_mem_coboundary_of_rel h
        (extensionPointedSection e₁) (g_extensionPointedSection e₁)
        (extensionPointedSection e₂) (g_extensionPointedSection e₂)))

private lemma ext1ToCocycleFun_mk_of_section
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) :
    ext1ToCocycleFun (Ext1.mk e) = SymmetricCocycleExt.mk (extensionSectionCocycle e s hs) := by
  rw [ext1ToCocycleFun, Ext1.lift_mk]
  exact SymmetricCocycleExt.mk_eq_mk_iff.mpr
    (sectionCocycle_sub_mem_coboundary_of_rel (Extension.Rel.refl e)
      (extensionPointedSection e) (g_extensionPointedSection e) s hs)

private lemma ext1ToCocycleFun_pushout
    (ξ : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (u : AddCommGrpCat.of B ⟶ AddCommGrpCat.of B') :
    ext1ToCocycleFun (ξ.pushout u) = SymmetricCocycleExt.pushout u.hom (ext1ToCocycleFun ξ) := by
  induction ξ using Ext1.induction with
  | h e =>
    let s := extensionPointedSection e
    have hs := g_extensionPointedSection e
    let s' : ZeroHom A (e.pushout u).obj :=
      ⟨fun a ↦ e.pushoutInl u (s a), by rw [map_zero s, map_zero (e.pushoutInl u).hom]⟩
    have hs' : ∀ a : A, (e.pushout u).g (s' a) = a := fun a ↦
      (ConcreteCategory.congr_hom (e.pushoutInl_pushout_g u) (s a)).trans (hs a)
    rw [Ext1.pushout_mk, ext1ToCocycleFun_mk_of_section (e.pushout u) s' hs',
      ext1ToCocycleFun_mk_of_section e s hs, SymmetricCocycleExt.pushout_mk]
    congr 1; ext a₁ a₂
    apply (e.pushout u).shortExact.ab_injective_f
    rw [f_extensionSectionCocycle]
    have hfu := ConcreteCategory.congr_hom (e.f_pushoutInl u)
      (extensionSectionCocycle e s hs a₁ a₂)
    simp only [ConcreteCategory.comp_apply] at hfu
    rw [SymmetricTwoCocycle.pushout_apply, ← hfu, f_extensionSectionCocycle,
      map_sub (e.pushoutInl u).hom, map_add (e.pushoutInl u).hom]
    rfl

private lemma ext1ToCocycleFun_add
    (ξ₁ ξ₂ : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
      (AddCommGrpCat.of A) (AddCommGrpCat.of B)) :
    ext1ToCocycleFun (ξ₁ + ξ₂) = ext1ToCocycleFun ξ₁ + ext1ToCocycleFun ξ₂ := by
  let X := AddCommGrpCat.of B
  let iso := AddCommGrpCat.biprodIsoProd X X
  let π₁ : AddCommGrpCat.of (X × X) ⟶ X := AddCommGrpCat.ofHom (AddMonoidHom.fst X X)
  let π₂ : AddCommGrpCat.of (X × X) ⟶ X := AddCommGrpCat.ofHom (AddMonoidHom.snd X X)
  have hfst : iso.hom ≫ π₁ = Limits.biprod.fst := by
    rw [← Iso.eq_inv_comp, AddCommGrpCat.biprodIsoProd_inv_comp_fst]
  have hsnd : iso.hom ≫ π₂ = Limits.biprod.snd := by
    rw [← Iso.eq_inv_comp, AddCommGrpCat.biprodIsoProd_inv_comp_snd]
  let θ := ((ξ₁.biprod ξ₂).pullback (Limits.biprod.lift (𝟙 _) (𝟙 _))).pushout iso.hom
  have hθ₁ : θ.pushout π₁ = ξ₁ := by
    rw [Ext1.pushout_pushout, hfst, ← Ext1.pushout_pullback, Ext1.biprod_pushout_fst,
      Ext1.pullback_pullback, Limits.biprod.lift_fst, Ext1.pullback_id]
  have hθ₂ : θ.pushout π₂ = ξ₂ := by
    rw [Ext1.pushout_pushout, hsnd, ← Ext1.pushout_pullback, Ext1.biprod_pushout_snd,
      Ext1.pullback_pullback, Limits.biprod.lift_snd, Ext1.pullback_id]
  have hsum : ξ₁ + ξ₂ = θ.pushout (π₁ + π₂) := by rw [Ext1.pushout_add, hθ₁, hθ₂]
  rw [hsum, ← hθ₁, ← hθ₂, ext1ToCocycleFun_pushout θ (π₁ + π₂),
    ext1ToCocycleFun_pushout θ π₁, ext1ToCocycleFun_pushout θ π₂]
  exact SymmetricCocycleExt.pushout_add π₁.hom π₂.hom (ext1ToCocycleFun θ)

variable (A B) in
/-- **Baer-sum cocycle classification of abelian group extensions**: canonical additive isomorphism
between pointed symmetric $2$-cocycles modulo pointed $2$-coboundaries (`SymmetricCocycleExt A B`)
and Yoneda `Ext¹` of `AddCommGrpCat.{u}` with the Baer sum, sending `[f]` to the twisted biproduct
extension `B ×_f A` and extracting a pointed section's factor set on the inverse. -/
noncomputable def symmetricCocycleExtAddEquiv :
    SymmetricCocycleExt A B ≃+
      (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
        (AddCommGrpCat.of A) (AddCommGrpCat.of B) :=
  let toExt1 : SymmetricCocycleExt A B →
      (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
        (AddCommGrpCat.of A) (AddCommGrpCat.of B) :=
    Quotient.lift (fun f : SymmetricTwoCocycle A B ↦ Ext1.mk (cocycleExtension f))
      (fun f₁ f₂ h ↦ (Ext1.mk_eq_mk_iff _ _).mpr <| cocycleExtension_rel_iff.mpr <| by
        have hmem : -f₁ + f₂ ∈ symmetricTwoCoboundarySubgroup A B := by
          simpa [QuotientAddGroup.leftRel_apply] using h
        simpa [sub_eq_add_neg, add_comm] using (symmetricTwoCoboundarySubgroup A B).neg_mem hmem)
  let invMap : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
      (AddCommGrpCat.of A) (AddCommGrpCat.of B) → SymmetricCocycleExt A B :=
    Ext1.lift
      (fun e ↦ SymmetricCocycleExt.mk
        (extensionSectionCocycle e (extensionPointedSection e) (g_extensionPointedSection e)))
      (fun e₁ e₂ h ↦ by
        exact SymmetricCocycleExt.mk_eq_mk_iff.mpr
          (sectionCocycle_sub_mem_coboundary_of_rel h
            (extensionPointedSection e₁) (g_extensionPointedSection e₁)
            (extensionPointedSection e₂) (g_extensionPointedSection e₂)))
  let eqv : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
        (AddCommGrpCat.of A) (AddCommGrpCat.of B) ≃+ SymmetricCocycleExt A B :=
    { toFun := invMap
      invFun := toExt1
      left_inv := fun ξ ↦ by
        induction ξ using Ext1.induction with
        | h e =>
          have hlift : invMap (Ext1.mk e) = SymmetricCocycleExt.mk
              (extensionSectionCocycle e (extensionPointedSection e)
                (g_extensionPointedSection e)) := Ext1.lift_mk _ _ e
          rw [hlift]
          exact (Ext1.mk_eq_mk_iff _ _).mpr (cocycleExtension_rel_of_section e
            (extensionPointedSection e) (g_extensionPointedSection e))
      right_inv := fun c ↦ by
        obtain ⟨f, rfl⟩ := SymmetricCocycleExt.mk_surjective c
        change invMap (Ext1.mk (cocycleExtension f)) = SymmetricCocycleExt.mk f
        have hlift : invMap (Ext1.mk (cocycleExtension f)) =
            ext1ToCocycleFun (Ext1.mk (cocycleExtension f)) := rfl
        rw [hlift, ext1ToCocycleFun_mk_of_section (cocycleExtension f)
          ⟨fun a ↦ (⟨0, a⟩ : (cocycleExtension f).obj), rfl⟩ (fun _ ↦ rfl),
          extensionSectionCocycle_cocycleExtension f]
      map_add' := fun ξ₁ ξ₂ ↦ by exact ext1ToCocycleFun_add ξ₁ ξ₂ }
  eqv.symm

@[simp, grind =] theorem symmetricCocycleExtAddEquiv_mk (f : SymmetricTwoCocycle A B) :
    symmetricCocycleExtAddEquiv A B (SymmetricCocycleExt.mk f) = Ext1.mk (cocycleExtension f) :=
  rfl

/-- Evaluating `(symmetricCocycleExtAddEquiv A B).symm` on `Ext1.mk e` with any pointed section
`(s, hs)` yields the class of `extensionSectionCocycle e s hs`. -/
theorem symmetricCocycleExtAddEquiv_symm_mk_of_section
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B))
    (s : ZeroHom A e.obj) (hs : ∀ a : A, e.g (s a) = a) :
    (symmetricCocycleExtAddEquiv A B).symm (Ext1.mk e) =
      SymmetricCocycleExt.mk (extensionSectionCocycle e s hs) :=
  ext1ToCocycleFun_mk_of_section e s hs

@[simp] theorem symmetricCocycleExtAddEquiv_symm_mk
    (e : (TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Extension
      (AddCommGrpCat.of A) (AddCommGrpCat.of B)) :
    (symmetricCocycleExtAddEquiv A B).symm (Ext1.mk e) =
      SymmetricCocycleExt.mk
        (extensionSectionCocycle e (extensionPointedSection e) (g_extensionPointedSection e)) :=
  symmetricCocycleExtAddEquiv_symm_mk_of_section e
    (extensionPointedSection e) (g_extensionPointedSection e)

end YonedaClassification

/-! #### Baer Divisible Splitting and Modulo-Two Carry Witness -/

section DivisibleAndCarryWitness

universe u v

/-- **Baer divisible splitting for symmetric $2$-cocycles**: if `B` is divisible
(`[DivisibleBy B ℤ]`, hence injective over `ℤ` via `Module.Baer.of_divisible`), every pointed
symmetric $2$-cocycle `f : SymmetricTwoCocycle A B` is a pointed $2$-coboundary. -/
theorem mem_symmetricTwoCoboundarySubgroup_of_divisibleBy
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] [DivisibleBy B ℤ]
    (f : SymmetricTwoCocycle A B) :
    f ∈ symmetricTwoCoboundarySubgroup A B := by
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible B).extension_property
    (TwistedBiprod.inl f).toIntLinearMap (TwistedBiprod.inl_injective f) LinearMap.id
  refine ⟨⟨fun a ↦ r ⟨0, a⟩, map_zero r⟩, ?_⟩
  ext a₁ a₂
  have hrel : (⟨0, a₁⟩ : TwistedBiprod f) + ⟨0, a₂⟩ =
      TwistedBiprod.inl f (f a₁ a₂) + ⟨0, a₁ + a₂⟩ := TwistedBiprod.ext (by simp) (by simp)
  have hmap := congrArg r hrel
  have hr_inl : r (TwistedBiprod.inl f (f a₁ a₂)) = f a₁ a₂ := LinearMap.congr_fun hr (f a₁ a₂)
  rw [map_add, map_add, hr_inl] at hmap
  change r ⟨0, a₁⟩ + r ⟨0, a₂⟩ - r ⟨0, a₁ + a₂⟩ = f a₁ a₂
  rw [hmap, add_sub_cancel_right]

/-- **Baer divisible splitting**: `SymmetricCocycleExt A B` vanishes (`Subsingleton`) whenever `B`
is a divisible abelian group (`[DivisibleBy B ℤ]`). -/
instance SymmetricCocycleExt.instSubsingletonOfDivisibleBy
    {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] [DivisibleBy B ℤ] :
    Subsingleton (SymmetricCocycleExt A B) := by
  change Subsingleton (SymmetricTwoCocycle A B ⧸ symmetricTwoCoboundarySubgroup A B)
  rw [QuotientAddGroup.subsingleton_iff]
  ext f; simp [mem_symmetricTwoCoboundarySubgroup_of_divisibleBy f]

/-- Every Yoneda extension in `AddCommGrpCat.{u}` by a divisible abelian group `B` splits, so
`(ExactStructure.abelian AddCommGrpCat.{u}).Ext1 (AddCommGrpCat.of A) (AddCommGrpCat.of B)` is a
`Subsingleton`. -/
theorem subsingleton_abelianExt1_of_divisibleBy
    (A B : Type u) [AddCommGroup A] [AddCommGroup B] [DivisibleBy B ℤ] :
    Subsingleton
      ((TauCeti.ExactStructure.abelian AddCommGrpCat.{u}).Ext1
        (AddCommGrpCat.of A) (AddCommGrpCat.of B)) :=
  (symmetricCocycleExtAddEquiv A B).toEquiv.symm.subsingleton

/-- The modulo-$2$ binary carry cocycle `(x, y) ↦ x * y` in
`SymmetricTwoCocycle (ZMod 2) (ZMod 2)`. -/
def modTwoCarryCocycle : SymmetricTwoCocycle (ZMod 2) (ZMod 2) where
  toFun x y := x * y
  map_zero_left' := zero_mul
  map_zero_right' := mul_zero
  map_comm' := mul_comm
  cocycle' _ _ _ := by ring

/-- Definitional expansion of `AddCommGroup.modTwoCarryCocycle`. -/
theorem modTwoCarryCocycle_def : ⇑modTwoCarryCocycle = fun x y : ZMod 2 ↦ x * y := rfl

@[simp, grind =] theorem modTwoCarryCocycle_apply (x y : ZMod 2) :
    modTwoCarryCocycle x y = x * y := rfl

/-- The modulo-$2$ carry cocycle is not a pointed $2$-coboundary on `ZMod 2`. -/
theorem not_mem_symmetricTwoCoboundarySubgroup_modTwoCarry :
    modTwoCarryCocycle ∉ symmetricTwoCoboundarySubgroup (ZMod 2) (ZMod 2) := by
  rintro ⟨g, hg⟩
  have h11 : symmetricTwoCoboundary g 1 1 = modTwoCarryCocycle 1 1 :=
    congrArg (fun k : SymmetricTwoCocycle (ZMod 2) (ZMod 2) ↦ k 1 1) hg
  have htwo : ((1 : ZMod 2) + 1) = 0 := rfl
  simp only [symmetricTwoCoboundary_apply, htwo, map_zero, sub_zero, modTwoCarryCocycle_apply,
    mul_one] at h11
  have hg1 : g 1 + g 1 = 0 := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (g 1) with h | h <;> rw [h] <;> rfl
  rw [hg1] at h11
  exact zero_ne_one h11

/-- Explicit additive isomorphism `TwistedBiprod modTwoCarryCocycle ≃+ ZMod 4` sending `(b, a)` to
`2 * b.val + a.val`, realizing the non-split extension `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`. -/
def twistedBiprodModTwoCarryAddEquivZModFour :
    TwistedBiprod modTwoCarryCocycle ≃+ ZMod 4 where
  toFun x := 2 * (x.fst.val : ZMod 4) + (x.snd.val : ZMod 4)
  invFun z := ⟨((z.val / 2 : ℕ) : ZMod 2), ((z.val % 2 : ℕ) : ZMod 2)⟩
  left_inv x := by
    rcases x with ⟨b, a⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a with rfl | rfl <;>
      (apply TwistedBiprod.ext <;> decide)
  right_inv z := by
    rcases (by decide : ∀ c : ZMod 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) z with
      rfl | rfl | rfl | rfl <;> decide
  map_add' x y := by
    rcases x with ⟨b₁, a₁⟩; rcases y with ⟨b₂, a₂⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b₁ with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a₁ with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b₂ with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) a₂ with rfl | rfl <;> decide

@[simp, grind =] theorem twistedBiprodModTwoCarryAddEquivZModFour_apply
    (x : TwistedBiprod modTwoCarryCocycle) :
    twistedBiprodModTwoCarryAddEquivZModFour x =
      2 * (x.fst.val : ZMod 4) + (x.snd.val : ZMod 4) := rfl

@[simp, grind =] theorem twistedBiprodModTwoCarryAddEquivZModFour_symm_apply (z : ZMod 4) :
    twistedBiprodModTwoCarryAddEquivZModFour.symm z =
      ⟨((z.val / 2 : ℕ) : ZMod 2), ((z.val % 2 : ℕ) : ZMod 2)⟩ := rfl

/-- `SymmetricCocycleExt (ZMod 2) (ZMod 2)` is nontrivial, witnessed by `modTwoCarryCocycle`
classifying `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`. -/
theorem nontrivial_symmetricCocycleExt_zmod_two :
    Nontrivial (SymmetricCocycleExt (ZMod 2) (ZMod 2)) :=
  ⟨⟨SymmetricCocycleExt.mk modTwoCarryCocycle, 0, fun h ↦
    not_mem_symmetricTwoCoboundarySubgroup_modTwoCarry
      (SymmetricCocycleExt.mk_eq_zero_iff.mp h)⟩⟩

/-- Canonical `Nontrivial` instance on `SymmetricCocycleExt (ZMod 2) (ZMod 2)`. -/
instance SymmetricCocycleExt.instNontrivialZModTwo :
    Nontrivial (SymmetricCocycleExt (ZMod 2) (ZMod 2)) :=
  nontrivial_symmetricCocycleExt_zmod_two

end DivisibleAndCarryWitness

end AddCommGroup
