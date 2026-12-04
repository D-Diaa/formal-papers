module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.CategoryTheory.Equivalence.Transport
public import TauCeti.CategoryTheory.Groupoid.SingleObj

/-!
# Skeleton Permutations, Discrete Autoequivalences, and Outer Automorphisms of Groupoids

This module develops the action of autoequivalence class groups on categorical skeletons,
completely classifies natural-isomorphism classes of endofunctors and autoequivalences of discrete
categories, and establishes the outer-automorphism classification of autoequivalence groups for
one-object categories and connected groupoids.

1. **Skeleton permutation representation (`CategoryTheory.autoequivalenceSkeletonPerm`)**:
   Every element of `TauCeti.AutoequivalenceClass C` is represented by a bundled self-equivalence
   `e : C ≌ C` (`CategoryTheory.Equivalence.toAutoequivalenceClass_surjective`). Sending `[e]` to
   the object bijection `e.skeletonIsoCat.objEquiv` defines a canonical group homomorphism
   `autoequivalenceSkeletonPerm C : TauCeti.AutoequivalenceClass C →* Equiv.Perm (Skeleton C)`
   whose kernel consists of those self-equivalences fixing every object up to isomorphism
   (`CategoryTheory.mem_ker_autoequivalenceSkeletonPerm_iff`).
2. **Discrete category classification (`Discrete.endofunctorClassOpMulEquiv`,
   `Discrete.autoequivalenceClassMulEquivPerm`)**:
   For any type `I`, opposite endofunctor classes `(Skeleton (Discrete I ⥤ Discrete I))ᵐᵒᵖ` are
   canonically isomorphic as a monoid to `Function.End I`, and `TauCeti.AutoequivalenceClass`
   of `Discrete I` is canonically isomorphic to `Equiv.Perm I` with inverse sending `σ` to
   `(Discrete.equivalence σ).toAutoequivalenceClass`. Moreover, `autoequivalenceSkeletonPerm` is
   injective on `Discrete I`. Compatibility with `autoequivalenceSkeletonPerm (Discrete I)` along
   `Discrete.skeletonEquiv` is given by `Discrete.skeletonEquiv_conj_autoequivalenceSkeletonPerm`.
3. **Conjugation criterion and outer automorphisms (`MulAut.innerAut`, `MulAut.OutAut`,
   `SingleObj.outAutMulEquivAutoequivalenceClass`,
   `CategoryTheory.connectedGroupoidOutAutMulEquiv`)**:
   For monoid homomorphisms `f, g : M →* N`, `SingleObj.mapHom M N f` and `SingleObj.mapHom M N g`
   are naturally isomorphic if and only if `g` is conjugate to `f` by a unit of `N`. For any group
   `G`, sending `φ : MulAut G` to `φ.toSingleObjEquiv.toAutoequivalenceClass` defines a surjective
   homomorphism `SingleObj.mulAutToAutoequivalenceClass G` with kernel `MulAut.innerAut G`, inducing
   `MulAut.OutAut G ≃* TauCeti.AutoequivalenceClass (SingleObj G)` (and `MulAut G ≃* ...` when `G`
   is commutative) as well as `MulAut.OutAut (End x₀) ≃* TauCeti.AutoequivalenceClass C` for every
   connected groupoid `C`.
4. **Abelian and nonabelian witnesses**:
   Inversion on `Multiplicative ℤ` induces a nontrivial involutive autoequivalence class of order
   `2` on `SingleObj (Multiplicative ℤ)`, whereas inner conjugation by `Equiv.swap 0 1` on
   `Equiv.Perm (Fin 3)` is a nontrivial group automorphism whose induced autoequivalence class on
   `SingleObj (Equiv.Perm (Fin 3))` is trivial.

## Main declarations

- `CategoryTheory.Equivalence.exists_toAutoequivalenceClass_eq`,
  `CategoryTheory.Equivalence.toAutoequivalenceClass_surjective`: surjectivity of
  `Equivalence.toAutoequivalenceClass`.
- `CategoryTheory.autoequivalenceSkeletonPerm`,
  `CategoryTheory.autoequivalenceSkeletonPerm_toAutoequivalenceClass`,
  `CategoryTheory.autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton`,
  `CategoryTheory.autoequivalenceSkeletonPerm_inv_toAutoequivalenceClass_toSkeleton`,
  `CategoryTheory.autoequivalenceSkeletonPerm_toAutoequivalenceClass_eq_one_iff`,
  `CategoryTheory.mem_ker_autoequivalenceSkeletonPerm_iff`,
  `CategoryTheory.autoequivalenceSkeletonPerm_autoequivalenceClassCongr`: skeleton permutation
  representation of `TauCeti.AutoequivalenceClass C`, its kernel, and equivariance under equivalence
  transport.
- `CategoryTheory.Discrete.skeletonEquiv`,
  `CategoryTheory.Discrete.endofunctorClassOpMulEquiv`,
  `CategoryTheory.Discrete.autoequivalenceClassMulEquivPerm`,
  `CategoryTheory.Discrete.skeletonEquiv_conj_autoequivalenceSkeletonPerm`,
  `CategoryTheory.Discrete.autoequivalenceSkeletonPerm_injective`,
  `CategoryTheory.Discrete.ker_autoequivalenceSkeletonPerm`: complete monoid and group
  classifications of endofunctor and autoequivalence classes on `Discrete I`.
- `CategoryTheory.SingleObj.mapHomIsoOfConj`,
  `CategoryTheory.SingleObj.nonempty_mapHom_iso_iff`: unit-conjugation characterization of natural
  isomorphisms between functors `SingleObj M ⥤ SingleObj N`.
- `MulAut.innerAut`, `MulAut.instNormalInnerAut`, `MulAut.OutAut`,
  `MulAut.innerAut_eq_bot_of_commGroup`: inner and outer automorphism groups of a group `G`.
- `CategoryTheory.SingleObj.mulAutToAutoequivalenceClass`,
  `CategoryTheory.SingleObj.mulAutToAutoequivalenceClass_surjective`,
  `CategoryTheory.SingleObj.ker_mulAutToAutoequivalenceClass`,
  `CategoryTheory.SingleObj.outAutMulEquivAutoequivalenceClass`,
  `CategoryTheory.SingleObj.mulAutEquivAutoequivalenceClassOfComm`: canonical outer-automorphism
  classification of `TauCeti.AutoequivalenceClass (SingleObj G)`.
- `CategoryTheory.connectedGroupoidOutAutMulEquiv`: canonical group isomorphism
  `MulAut.OutAut (End x₀) ≃* TauCeti.AutoequivalenceClass C` for a connected groupoid `C`.
- `CategoryTheory.SingleObj.mulAutToAutoequivalenceClass_inv_multiplicative_int_ne_one`,
  `CategoryTheory.SingleObj.orderOf_mulAutToAutoequivalenceClass_inv_multiplicative_int`,
  `CategoryTheory.SingleObj.toSingleObjEquiv_conj_toAutoequivalenceClass`,
  `CategoryTheory.SingleObj.mulAut_conj_swap_perm_fin_three_ne_one`,
  `CategoryTheory.SingleObj.mulAutToAutoequivalenceClass_conj_swap_perm_fin_three`: concrete
  abelian (`Multiplicative ℤ`) and nonabelian (`Equiv.Perm (Fin 3)`) witnesses.
-/

@[expose] public section
noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

/-! ### Representation of autoequivalence classes and skeleton permutation representation -/

section AutoequivalenceRepresentative

variable {C : Type u₁} [Category.{v₁} C]

attribute [local instance] endofunctorMonoidalCategory

/-- Every element of `TauCeti.AutoequivalenceClass C` is the class of some bundled self-equivalence
`e : C ≌ C`. -/
theorem Equivalence.exists_toAutoequivalenceClass_eq (x : TauCeti.AutoequivalenceClass C) :
    ∃ e : C ≌ C, e.toAutoequivalenceClass = x := by
  obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨v, g, hvg, hgv⟩ := u
  induction v using Quotient.inductionOn with | h F =>
  induction g using Quotient.inductionOn with | h G =>
  have hFG : Nonempty ((F ⋙ G) ≅ 𝟭 C) := by
    rw [← toSkeleton_eq_toSkeleton_iff]
    exact (Skeleton.toSkeleton_tensorObj F G).trans hvg
  have hGF : Nonempty ((G ⋙ F) ≅ 𝟭 C) := by
    rw [← toSkeleton_eq_toSkeleton_iff]
    exact (Skeleton.toSkeleton_tensorObj G F).trans hgv
  refine ⟨Equivalence.mk F G hFG.some.symm hGF.some, ?_⟩
  apply MulOpposite.unop_injective
  apply Units.ext
  exact Equivalence.toAutoequivalenceClass_val _

/-- The canonical projection sending a self-equivalence `e : C ≌ C` to its natural-isomorphism
class in `TauCeti.AutoequivalenceClass C` is surjective. -/
theorem Equivalence.toAutoequivalenceClass_surjective :
    Function.Surjective (Equivalence.toAutoequivalenceClass (C := C)) :=
  Equivalence.exists_toAutoequivalenceClass_eq

end AutoequivalenceRepresentative

section SkeletonPermutation

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The bijection on skeletons induced by an equivalence `e : C ≌ D` maps the isomorphism class of
`X : C` to the isomorphism class of `e.functor.obj X`. -/
theorem Equivalence.skeletonIsoCat_objEquiv_toSkeleton (e : C ≌ D) (X : C) :
    e.skeletonIsoCat.objEquiv (toSkeleton X) = toSkeleton (e.functor.obj X) :=
  e.functor.mapSkeleton_obj_toSkeleton X

/-- Forward functor of `e.skeletonIsoCat` on `toSkeleton X`. -/
@[simp]
theorem Equivalence.skeletonIsoCat_functor_obj_toSkeleton (e : C ≌ D) (X : C) :
    e.skeletonIsoCat.functor.obj (toSkeleton X) = toSkeleton (e.functor.obj X) :=
  e.skeletonIsoCat_objEquiv_toSkeleton X

/-- The inverse bijection on skeletons induced by an equivalence `e : C ≌ D` maps the isomorphism
class of `Y : D` to the isomorphism class of `e.inverse.obj Y`. -/
theorem Equivalence.skeletonIsoCat_objEquiv_symm_toSkeleton (e : C ≌ D) (Y : D) :
    e.skeletonIsoCat.objEquiv.symm (toSkeleton Y) = toSkeleton (e.inverse.obj Y) := by
  apply e.skeletonIsoCat.objEquiv.injective
  rw [Equiv.apply_symm_apply, e.skeletonIsoCat_objEquiv_toSkeleton]
  exact (congr_toSkeleton_of_iso (e.counitIso.app Y)).symm

/-- Inverse functor of `e.skeletonIsoCat` on `toSkeleton Y`. -/
@[simp]
theorem Equivalence.skeletonIsoCat_inverse_obj_toSkeleton (e : C ≌ D) (Y : D) :
    e.skeletonIsoCat.inverse.obj (toSkeleton Y) = toSkeleton (e.inverse.obj Y) :=
  e.skeletonIsoCat_objEquiv_symm_toSkeleton Y

/-- Equivalences `e₁, e₂ : C ≌ D` with naturally isomorphic forward functors induce the same
bijection `Skeleton C ≃ Skeleton D`. -/
theorem Equivalence.skeletonIsoCat_objEquiv_eq_of_iso {e₁ e₂ : C ≌ D}
    (h : e₁.functor ≅ e₂.functor) :
    e₁.skeletonIsoCat.objEquiv = e₂.skeletonIsoCat.objEquiv := by
  ext x
  induction x using Quotient.inductionOn with | h X =>
  change e₁.skeletonIsoCat.objEquiv (toSkeleton X) = e₂.skeletonIsoCat.objEquiv (toSkeleton X)
  rw [e₁.skeletonIsoCat_objEquiv_toSkeleton, e₂.skeletonIsoCat_objEquiv_toSkeleton]
  exact congr_toSkeleton_of_iso (h.app X)

variable (C) in
/-- Canonical group homomorphism from `TauCeti.AutoequivalenceClass C` to the symmetric group
`Equiv.Perm (Skeleton C)` of isomorphism classes of objects of `C`, sending `[e]` to
`e.skeletonIsoCat.objEquiv`. -/
def autoequivalenceSkeletonPerm :
    TauCeti.AutoequivalenceClass C →* Equiv.Perm (Skeleton C) where
  toFun x := (Equivalence.exists_toAutoequivalenceClass_eq x).choose.skeletonIsoCat.objEquiv
  map_one' := by
    set e1 :=
      (Equivalence.exists_toAutoequivalenceClass_eq (1 : TauCeti.AutoequivalenceClass C)).choose
    have h1 : e1.toAutoequivalenceClass = (Equivalence.refl (C := C)).toAutoequivalenceClass :=
      (Equivalence.exists_toAutoequivalenceClass_eq
        (1 : TauCeti.AutoequivalenceClass C)).choose_spec.trans
        Equivalence.toAutoequivalenceClass_refl.symm
    rw [Equivalence.toAutoequivalenceClass_eq_iff] at h1
    rw [Equivalence.skeletonIsoCat_objEquiv_eq_of_iso h1.some]
    ext x
    induction x using Quotient.inductionOn with | h X =>
    change (Equivalence.refl (C := C)).skeletonIsoCat.objEquiv (toSkeleton X) = toSkeleton X
    rw [Equivalence.skeletonIsoCat_objEquiv_toSkeleton]
    rfl
  map_mul' x y := by
    set ex := (Equivalence.exists_toAutoequivalenceClass_eq x).choose
    have hex : ex.toAutoequivalenceClass = x :=
      (Equivalence.exists_toAutoequivalenceClass_eq x).choose_spec
    set ey := (Equivalence.exists_toAutoequivalenceClass_eq y).choose
    have hey : ey.toAutoequivalenceClass = y :=
      (Equivalence.exists_toAutoequivalenceClass_eq y).choose_spec
    set exy := (Equivalence.exists_toAutoequivalenceClass_eq (x * y)).choose
    have hexy : exy.toAutoequivalenceClass = (ey.trans ex).toAutoequivalenceClass := by
      rw [(Equivalence.exists_toAutoequivalenceClass_eq (x * y)).choose_spec,
        Equivalence.toAutoequivalenceClass_trans, hex, hey]
    rw [Equivalence.toAutoequivalenceClass_eq_iff] at hexy
    rw [Equivalence.skeletonIsoCat_objEquiv_eq_of_iso hexy.some]
    ext z
    induction z using Quotient.inductionOn with | h X =>
    change (ey.trans ex).skeletonIsoCat.objEquiv (toSkeleton X) =
      ex.skeletonIsoCat.objEquiv (ey.skeletonIsoCat.objEquiv (toSkeleton X))
    rw [Equivalence.skeletonIsoCat_objEquiv_toSkeleton,
      Equivalence.skeletonIsoCat_objEquiv_toSkeleton,
      Equivalence.skeletonIsoCat_objEquiv_toSkeleton]
    rfl

/-- Definitional formula for `CategoryTheory.autoequivalenceSkeletonPerm` on an arbitrary class. -/
theorem autoequivalenceSkeletonPerm_def (x : TauCeti.AutoequivalenceClass C) :
    autoequivalenceSkeletonPerm C x =
      (Equivalence.exists_toAutoequivalenceClass_eq x).choose.skeletonIsoCat.objEquiv :=
  rfl

/-- Evaluating `autoequivalenceSkeletonPerm C` at the class of a self-equivalence `e : C ≌ C`
recovers `e.skeletonIsoCat.objEquiv`. -/
theorem autoequivalenceSkeletonPerm_toAutoequivalenceClass (e : C ≌ C) :
    autoequivalenceSkeletonPerm C e.toAutoequivalenceClass = e.skeletonIsoCat.objEquiv := by
  have he :
      (Equivalence.exists_toAutoequivalenceClass_eq
        e.toAutoequivalenceClass).choose.toAutoequivalenceClass =
        e.toAutoequivalenceClass :=
    (Equivalence.exists_toAutoequivalenceClass_eq e.toAutoequivalenceClass).choose_spec
  rw [Equivalence.toAutoequivalenceClass_eq_iff] at he
  exact Equivalence.skeletonIsoCat_objEquiv_eq_of_iso he.some

/-- Action of `autoequivalenceSkeletonPerm C e.toAutoequivalenceClass` on `toSkeleton X`. -/
@[simp]
theorem autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton (e : C ≌ C) (X : C) :
    autoequivalenceSkeletonPerm C e.toAutoequivalenceClass (toSkeleton X) =
      toSkeleton (e.functor.obj X) := by
  rw [autoequivalenceSkeletonPerm_toAutoequivalenceClass,
    Equivalence.skeletonIsoCat_objEquiv_toSkeleton]

/-- Action of `(autoequivalenceSkeletonPerm C e.toAutoequivalenceClass)⁻¹` on `toSkeleton X`. -/
@[simp]
theorem autoequivalenceSkeletonPerm_inv_toAutoequivalenceClass_toSkeleton (e : C ≌ C) (X : C) :
    (autoequivalenceSkeletonPerm C e.toAutoequivalenceClass)⁻¹ (toSkeleton X) =
      toSkeleton (e.inverse.obj X) := by
  rw [← map_inv, ← Equivalence.toAutoequivalenceClass_symm,
    autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton, Equivalence.symm_functor]

/-- Action of `(autoequivalenceSkeletonPerm C e.toAutoequivalenceClass).symm` on `toSkeleton X`. -/
@[simp]
theorem autoequivalenceSkeletonPerm_symm_toAutoequivalenceClass_toSkeleton (e : C ≌ C) (X : C) :
    (autoequivalenceSkeletonPerm C e.toAutoequivalenceClass).symm (toSkeleton X) =
      toSkeleton (e.inverse.obj X) :=
  autoequivalenceSkeletonPerm_inv_toAutoequivalenceClass_toSkeleton e X

/-- The skeleton permutation induced by a self-equivalence `e : C ≌ C` is trivial if and only if
`e.functor.obj X` is isomorphic to `X` for every object `X : C`. -/
@[grind =]
theorem autoequivalenceSkeletonPerm_toAutoequivalenceClass_eq_one_iff (e : C ≌ C) :
    autoequivalenceSkeletonPerm C e.toAutoequivalenceClass = 1 ↔
      ∀ X : C, Nonempty (e.functor.obj X ≅ X) := by
  rw [Equiv.Perm.ext_iff]
  constructor
  · intro h X
    rw [← toSkeleton_eq_toSkeleton_iff]
    simpa only [autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton,
      Equiv.Perm.coe_one, id_eq] using h (toSkeleton X)
  · intro h x
    induction x using Quotient.inductionOn with | h X =>
    change autoequivalenceSkeletonPerm C e.toAutoequivalenceClass (toSkeleton X) = toSkeleton X
    rw [autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton, toSkeleton_eq_toSkeleton_iff]
    exact h X

/-- A self-equivalence `e : C ≌ C` lies in the kernel of `autoequivalenceSkeletonPerm C` if and
only if `e.functor.obj X` is isomorphic to `X` for every object `X : C`. -/
@[grind =]
theorem mem_ker_autoequivalenceSkeletonPerm_iff (e : C ≌ C) :
    e.toAutoequivalenceClass ∈ (autoequivalenceSkeletonPerm C).ker ↔
      ∀ X : C, Nonempty (e.functor.obj X ≅ X) := by
  rw [MonoidHom.mem_ker, autoequivalenceSkeletonPerm_toAutoequivalenceClass_eq_one_iff]

/-- Transporting an autoequivalence class along `f : C ≌ D` conjugates its skeleton permutation by
`f.skeletonIsoCat.objEquiv`. -/
theorem autoequivalenceSkeletonPerm_autoequivalenceClassCongr
    (f : C ≌ D) (x : TauCeti.AutoequivalenceClass C) :
    autoequivalenceSkeletonPerm D (f.autoequivalenceClassCongr x) =
      f.skeletonIsoCat.objEquiv.symm.trans
        ((autoequivalenceSkeletonPerm C x).trans f.skeletonIsoCat.objEquiv) := by
  obtain ⟨e, rfl⟩ := Equivalence.exists_toAutoequivalenceClass_eq x
  rw [Equivalence.autoequivalenceClassCongr_toAutoequivalenceClass]
  ext z
  induction z using Quotient.inductionOn with | h Y =>
  change autoequivalenceSkeletonPerm D
      (((f.symm.trans e).trans f).toAutoequivalenceClass) (toSkeleton Y) =
    f.skeletonIsoCat.objEquiv
      (autoequivalenceSkeletonPerm C e.toAutoequivalenceClass
        (f.skeletonIsoCat.objEquiv.symm (toSkeleton Y)))
  rw [autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton,
    f.skeletonIsoCat_objEquiv_symm_toSkeleton,
    autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton,
    f.skeletonIsoCat_objEquiv_toSkeleton]
  rfl

end SkeletonPermutation

/-! ### Endofunctor and autoequivalence classifications for discrete categories -/

namespace Discrete

section DiscreteClassification

variable (I : Type u₁)

attribute [local instance] endofunctorMonoidalCategory

/-- Every discrete category `Discrete I` is skeletal: isomorphic objects are equal. -/
theorem skeletal : Skeletal (Discrete I) := by
  rintro ⟨i⟩ ⟨j⟩ ⟨h⟩
  congr
  exact Discrete.eq_of_hom h.hom

/-- Canonical bijection between `Skeleton (Discrete I)` and `I` sending `toSkeleton ⟨i⟩` to `i`. -/
def skeletonEquiv : Skeleton (Discrete I) ≃ I where
  toFun x := Quotient.liftOn x Discrete.as fun _ _ h ↦ Discrete.eq_of_hom h.some.hom
  invFun i := toSkeleton ⟨i⟩
  left_inv x := by
    induction x using Quotient.inductionOn with | h X =>
    cases X
    rfl
  right_inv _ := rfl

/-- Definitional formula for `Discrete.skeletonEquiv`. -/
theorem skeletonEquiv_def (x : Skeleton (Discrete I)) :
    skeletonEquiv I x =
      Quotient.liftOn x Discrete.as (fun _ _ h ↦ Discrete.eq_of_hom h.some.hom) :=
  rfl

/-- Evaluating `Discrete.skeletonEquiv I` on `toSkeleton X` recovers `X.as`. -/
@[simp]
theorem skeletonEquiv_toSkeleton (X : Discrete I) :
    skeletonEquiv I (toSkeleton X) = X.as :=
  rfl

/-- The inverse of `Discrete.skeletonEquiv I` sends `i` to `toSkeleton ⟨i⟩`. -/
@[simp]
theorem skeletonEquiv_symm_apply (i : I) :
    (skeletonEquiv I).symm i = toSkeleton ⟨i⟩ :=
  rfl

variable {I} in
/-- Two endofunctors of `Discrete I` are naturally isomorphic if and only if they are equal. -/
@[simp]
theorem nonempty_iso_iff_eq {F G : Discrete I ⥤ Discrete I} :
    Nonempty (F ≅ G) ↔ F = G := by
  constructor
  · rintro ⟨h⟩
    exact Functor.eq_of_iso (skeletal I) h
  · rintro rfl
    exact ⟨Iso.refl F⟩

/-- Canonical monoid isomorphism from the opposite monoid of natural-isomorphism classes of
endofunctors of `Discrete I` (with functional composition order) onto `Function.End I`. -/
def endofunctorClassOpMulEquiv :
    (Skeleton (Discrete I ⥤ Discrete I))ᵐᵒᵖ ≃* Function.End I where
  toFun x := Quotient.liftOn x.unop (fun F i ↦ (F.obj ⟨i⟩).as) (by
    intro F G h
    funext i
    exact Discrete.eq_of_hom (h.some.hom.app ⟨i⟩))
  invFun f := MulOpposite.op (toSkeleton (Discrete.functor (Discrete.mk ∘ f)))
  left_inv x := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
    induction y using Quotient.inductionOn with | h F =>
    apply MulOpposite.unop_injective
    change toSkeleton (Discrete.functor (Discrete.mk ∘ fun i ↦ (F.obj ⟨i⟩).as)) = toSkeleton F
    rw [toSkeleton_eq_toSkeleton_iff, nonempty_iso_iff_eq]
    ext i
    rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨u, rfl⟩ := MulOpposite.op_surjective x
    obtain ⟨v, rfl⟩ := MulOpposite.op_surjective y
    induction u using Quotient.inductionOn with | h F =>
    induction v using Quotient.inductionOn with | h G =>
    change Quotient.liftOn (toSkeleton G * toSkeleton F) (fun H i ↦ (H.obj ⟨i⟩).as) _ =
      fun i ↦ (F.obj ⟨(G.obj ⟨i⟩).as⟩).as
    rw [← Skeleton.toSkeleton_tensorObj]
    rfl

/-- Definitional formula for `Discrete.endofunctorClassOpMulEquiv`. -/
theorem endofunctorClassOpMulEquiv_def (x : (Skeleton (Discrete I ⥤ Discrete I))ᵐᵒᵖ) :
    endofunctorClassOpMulEquiv I x =
      Quotient.liftOn x.unop (fun F i ↦ (F.obj ⟨i⟩).as) (by
        intro F G h
        funext i
        exact Discrete.eq_of_hom (h.some.hom.app ⟨i⟩)) :=
  rfl

/-- Evaluation of `Discrete.endofunctorClassOpMulEquiv I` on an endofunctor class. -/
@[simp]
theorem endofunctorClassOpMulEquiv_op_toSkeleton (F : Discrete I ⥤ Discrete I) :
    endofunctorClassOpMulEquiv I (MulOpposite.op (toSkeleton F)) = fun i ↦ (F.obj ⟨i⟩).as :=
  rfl

/-- Evaluation of `Discrete.endofunctorClassOpMulEquiv I` on `Discrete.functor f`. -/
@[simp]
theorem endofunctorClassOpMulEquiv_op_toSkeleton_functor (f : I → Discrete I) :
    endofunctorClassOpMulEquiv I (MulOpposite.op (toSkeleton (Discrete.functor f))) =
      fun i ↦ (f i).as :=
  rfl

/-- Inverse evaluation of `Discrete.endofunctorClassOpMulEquiv I` on `f : Function.End I`. -/
@[simp]
theorem endofunctorClassOpMulEquiv_symm_apply (f : Function.End I) :
    (endofunctorClassOpMulEquiv I).symm f =
      MulOpposite.op (toSkeleton (Discrete.functor (Discrete.mk ∘ f))) :=
  rfl

/-- Canonical group isomorphism between `TauCeti.AutoequivalenceClass (Discrete I)` and the
symmetric group `Equiv.Perm I`, with inverse sending `σ : Equiv.Perm I` to
`(Discrete.equivalence σ).toAutoequivalenceClass`. -/
def autoequivalenceClassMulEquivPerm :
    TauCeti.AutoequivalenceClass (Discrete I) ≃* Equiv.Perm I where
  toFun x := Equiv.Perm.equivUnitsEnd.symm
    (Units.mapEquiv (endofunctorClassOpMulEquiv I) (Units.opEquiv.symm x))
  invFun σ := (Discrete.equivalence σ).toAutoequivalenceClass
  left_inv x := by
    apply (Units.opEquiv.symm.trans
      ((Units.mapEquiv (endofunctorClassOpMulEquiv I)).trans
        Equiv.Perm.equivUnitsEnd.symm)).injective
    ext i
    change endofunctorClassOpMulEquiv I
        (MulOpposite.op ((Discrete.equivalence
          (Equiv.Perm.equivUnitsEnd.symm
            (Units.mapEquiv (endofunctorClassOpMulEquiv I)
              (Units.opEquiv.symm x)))).toAutoequivalenceClass.unop.val)) i =
      endofunctorClassOpMulEquiv I (MulOpposite.op x.unop.val) i
    rw [Equivalence.toAutoequivalenceClass_val]
    rfl
  right_inv σ := by
    ext i
    change endofunctorClassOpMulEquiv I
      (MulOpposite.op (Discrete.equivalence σ).toAutoequivalenceClass.unop.val) i = σ i
    rw [Equivalence.toAutoequivalenceClass_val]
    rfl
  map_mul' x y :=
    map_mul (Units.opEquiv.symm.trans
      ((Units.mapEquiv (endofunctorClassOpMulEquiv I)).trans Equiv.Perm.equivUnitsEnd.symm)) x y

/-- Definitional formula for `Discrete.autoequivalenceClassMulEquivPerm`. -/
theorem autoequivalenceClassMulEquivPerm_def
    (x : TauCeti.AutoequivalenceClass (Discrete I)) :
    autoequivalenceClassMulEquivPerm I x =
      Equiv.Perm.equivUnitsEnd.symm
        (Units.mapEquiv (endofunctorClassOpMulEquiv I) (Units.opEquiv.symm x)) :=
  rfl

/-- Evaluation of `Discrete.autoequivalenceClassMulEquivPerm I` on `e.toAutoequivalenceClass`. -/
@[simp]
theorem autoequivalenceClassMulEquivPerm_apply_toAutoequivalenceClass
    (e : Discrete I ≌ Discrete I) :
    autoequivalenceClassMulEquivPerm I e.toAutoequivalenceClass =
      Discrete.equivOfEquivalence e := by
  ext i
  change endofunctorClassOpMulEquiv I
    (MulOpposite.op e.toAutoequivalenceClass.unop.val) i = (Discrete.equivOfEquivalence e) i
  rw [Equivalence.toAutoequivalenceClass_val]
  rfl

/-- Inverse evaluation of `Discrete.autoequivalenceClassMulEquivPerm I` on `σ : Equiv.Perm I`. -/
@[simp]
theorem autoequivalenceClassMulEquivPerm_symm_apply (σ : Equiv.Perm I) :
    (autoequivalenceClassMulEquivPerm I).symm σ =
      (Discrete.equivalence σ).toAutoequivalenceClass :=
  rfl

/-- Under `Discrete.skeletonEquiv I : Skeleton (Discrete I) ≃ I`, the skeleton permutation
representation `autoequivalenceSkeletonPerm (Discrete I)` agrees with
`Discrete.autoequivalenceClassMulEquivPerm I`. -/
theorem skeletonEquiv_conj_autoequivalenceSkeletonPerm
    (x : TauCeti.AutoequivalenceClass (Discrete I)) :
    (skeletonEquiv I).symm.trans
        ((autoequivalenceSkeletonPerm (Discrete I) x).trans (skeletonEquiv I)) =
      autoequivalenceClassMulEquivPerm I x := by
  obtain ⟨e, rfl⟩ := Equivalence.exists_toAutoequivalenceClass_eq x
  ext i
  simp only [Equiv.trans_apply, skeletonEquiv_symm_apply,
    autoequivalenceSkeletonPerm_toAutoequivalenceClass_toSkeleton, skeletonEquiv_toSkeleton,
    autoequivalenceClassMulEquivPerm_apply_toAutoequivalenceClass,
    Discrete.equivOfEquivalence_apply, Function.comp_apply]

/-- On any discrete category `Discrete I`, the skeleton permutation homomorphism
`autoequivalenceSkeletonPerm (Discrete I)` is injective. -/
theorem autoequivalenceSkeletonPerm_injective :
    Function.Injective (autoequivalenceSkeletonPerm (Discrete I)) := by
  intro x y h
  apply (autoequivalenceClassMulEquivPerm I).injective
  rw [← skeletonEquiv_conj_autoequivalenceSkeletonPerm,
    ← skeletonEquiv_conj_autoequivalenceSkeletonPerm, h]

/-- On any discrete category `Discrete I`, the kernel of `autoequivalenceSkeletonPerm (Discrete I)`
is trivial. -/
@[simp]
theorem ker_autoequivalenceSkeletonPerm :
    (autoequivalenceSkeletonPerm (Discrete I)).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr (autoequivalenceSkeletonPerm_injective I)

end DiscreteClassification

end Discrete

end CategoryTheory

/-! ### Inner and outer automorphism groups of a group -/

namespace MulAut

section InnerAndOuterAut

variable (G : Type u₁) [Group G]

/-- The subgroup `Inn(G) ≤ MulAut G` of inner automorphisms `x ↦ g * x * g⁻¹`, defined as the range
of `MulAut.conj : G →* MulAut G`. -/
def innerAut : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

/-- Definitional equality for `MulAut.innerAut`. -/
theorem innerAut_def : innerAut G = (MulAut.conj : G →* MulAut G).range :=
  rfl

variable {G} in
/-- An automorphism `φ : MulAut G` belongs to `MulAut.innerAut G` iff `φ = MulAut.conj g` for
some `g : G`. -/
@[grind =]
theorem mem_innerAut_iff {φ : MulAut G} :
    φ ∈ innerAut G ↔ ∃ g : G, MulAut.conj g = φ :=
  Iff.rfl

/-- The inner automorphism subgroup `MulAut.innerAut G` is normal in `MulAut G`. -/
instance instNormalInnerAut : (innerAut G).Normal where
  conj_mem _ hφ ψ := by
    rcases hφ with ⟨g, rfl⟩
    refine ⟨ψ g, ?_⟩
    ext x
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply]

/-- The outer automorphism group `Out(G) = MulAut G ⧸ MulAut.innerAut G` of a group `G`. -/
abbrev OutAut : Type u₁ :=
  MulAut G ⧸ innerAut G

end InnerAndOuterAut

/-- For a commutative group `G`, every inner automorphism is trivial, so `MulAut.innerAut G = ⊥`. -/
@[simp]
theorem innerAut_eq_bot_of_commGroup (G : Type u₁) [CommGroup G] :
    innerAut G = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨g, rfl⟩
  rw [Subgroup.mem_bot]
  ext x
  simp [mul_comm g x]

end MulAut

/-! ### Conjugation criterion and outer automorphism classification for `SingleObj` -/

namespace CategoryTheory.SingleObj

section MonoidConjugation

variable {M : Type u₁} {N : Type u₂} [Monoid M] [Monoid N]

/-- Given monoid homomorphisms `f, g : M →* N` and a unit `u : Nˣ` conjugating `f` into `g` via
`g x = u * f x * u⁻¹`, construct the induced natural isomorphism
`SingleObj.mapHom M N f ≅ SingleObj.mapHom M N g`. -/
def mapHomIsoOfConj {f g : M →* N} (u : Nˣ) (hu : ∀ x : M, g x = ↑u * f x * ↑u⁻¹) :
    SingleObj.mapHom M N f ≅ SingleObj.mapHom M N g where
  hom := SingleObj.natTrans (u : N) fun x ↦ by
    change (u : N) * f x = g x * (u : N)
    rw [hu x, mul_assoc, u.inv_mul, mul_one]
  inv := SingleObj.natTrans (↑u⁻¹ : N) fun x ↦ by
    change (↑u⁻¹ : N) * g x = f x * (↑u⁻¹ : N)
    rw [hu x, ← mul_assoc, ← mul_assoc, u.inv_mul, one_mul]
  hom_inv_id := by
    ext ⟨⟩
    exact u.inv_mul
  inv_hom_id := by
    ext ⟨⟩
    exact u.mul_inv

/-- Definitional formula for `SingleObj.mapHomIsoOfConj` in terms of `SingleObj.natTrans`. -/
theorem mapHomIsoOfConj_def {f g : M →* N} (u : Nˣ) (hu : ∀ x : M, g x = ↑u * f x * ↑u⁻¹) :
    (mapHomIsoOfConj u hu).hom =
      SingleObj.natTrans (u : N) (fun x ↦ by
        change (u : N) * f x = g x * (u : N)
        rw [hu x, mul_assoc, u.inv_mul, mul_one]) :=
  rfl

/-- Forward component of `SingleObj.mapHomIsoOfConj u hu` at `X : SingleObj M`. -/
@[simp]
theorem mapHomIsoOfConj_hom_app {f g : M →* N} (u : Nˣ) (hu : ∀ x : M, g x = ↑u * f x * ↑u⁻¹)
    (X : SingleObj M) :
    (mapHomIsoOfConj u hu).hom.app X = (u : N) :=
  rfl

/-- Inverse component of `SingleObj.mapHomIsoOfConj u hu` at `X : SingleObj M`. -/
@[simp]
theorem mapHomIsoOfConj_inv_app {f g : M →* N} (u : Nˣ) (hu : ∀ x : M, g x = ↑u * f x * ↑u⁻¹)
    (X : SingleObj M) :
    (mapHomIsoOfConj u hu).inv.app X = (↑u⁻¹ : N) :=
  rfl

/-- Two functors `SingleObj.mapHom M N f` and `SingleObj.mapHom M N g` between one-object
categories are naturally isomorphic if and only if `g` is conjugate to `f` by a unit `u : Nˣ`. -/
theorem nonempty_mapHom_iso_iff (f g : M →* N) :
    Nonempty (SingleObj.mapHom M N f ≅ SingleObj.mapHom M N g) ↔
      ∃ u : Nˣ, ∀ x : M, g x = ↑u * f x * ↑u⁻¹ := by
  constructor
  · rintro ⟨η⟩
    let u : Nˣ :=
      { val := η.hom.app (SingleObj.star M)
        inv := η.inv.app (SingleObj.star M)
        val_inv := η.inv_hom_id_app (SingleObj.star M)
        inv_val := η.hom_inv_id_app (SingleObj.star M) }
    refine ⟨u, fun x ↦ ?_⟩
    have hnat : (u : N) * f x = g x * (u : N) :=
      η.hom.naturality (X := SingleObj.star M) (Y := SingleObj.star M) x
    calc
      g x = g x * (u : N) * ↑u⁻¹ := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = ↑u * f x * ↑u⁻¹ := by rw [← hnat]
  · rintro ⟨u, hu⟩
    exact ⟨mapHomIsoOfConj u hu⟩

end MonoidConjugation

section GroupOuterAut

variable (G : Type u₁) [Group G]

/-- Canonical group homomorphism `MulAut G →* TauCeti.AutoequivalenceClass (SingleObj G)` sending
each group automorphism `φ` to the autoequivalence class of `φ.toSingleObjEquiv`. -/
def mulAutToAutoequivalenceClass :
    MulAut G →* TauCeti.AutoequivalenceClass (SingleObj G) where
  toFun φ := φ.toSingleObjEquiv.toAutoequivalenceClass
  map_one' := by
    rw [← Equivalence.toAutoequivalenceClass_refl, Equivalence.toAutoequivalenceClass_eq_iff]
    exact ⟨Iso.refl _⟩
  map_mul' _ _ := by
    rw [← Equivalence.toAutoequivalenceClass_trans, Equivalence.toAutoequivalenceClass_eq_iff]
    exact ⟨Iso.refl _⟩

/-- Definitional evaluation formula for `SingleObj.mulAutToAutoequivalenceClass`. -/
@[simp, grind =]
theorem mulAutToAutoequivalenceClass_apply (φ : MulAut G) :
    mulAutToAutoequivalenceClass G φ = φ.toSingleObjEquiv.toAutoequivalenceClass :=
  rfl

/-- Every autoequivalence class of the one-object groupoid `SingleObj G` is induced by a group
automorphism `φ : MulAut G`. -/
theorem mulAutToAutoequivalenceClass_surjective :
    Function.Surjective (mulAutToAutoequivalenceClass G) := by
  intro x
  obtain ⟨e, rfl⟩ := Equivalence.exists_toAutoequivalenceClass_eq x
  let f : G →* G := (SingleObj.mapHom G G).symm e.functor
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · exact e.functor.map_injective (X := SingleObj.star G) (Y := SingleObj.star G) hab
    · exact e.functor.map_surjective (X := SingleObj.star G) (Y := SingleObj.star G) y
  let φ : MulAut G := MulEquiv.ofBijective f hf_bij
  refine ⟨φ, ?_⟩
  rw [mulAutToAutoequivalenceClass_apply, Equivalence.toAutoequivalenceClass_eq_iff]
  have hcoe : φ.toMonoidHom = f := by ext z; rfl
  have hfun : φ.toSingleObjEquiv.functor = e.functor := by
    change SingleObj.mapHom G G φ.toMonoidHom = e.functor
    rw [hcoe]
    exact (SingleObj.mapHom G G).apply_symm_apply e.functor
  exact ⟨eqToIso hfun⟩

/-- A group automorphism `φ : MulAut G` induces the trivial autoequivalence class on `SingleObj G`
if and only if `φ` is an inner automorphism. -/
theorem mem_ker_mulAutToAutoequivalenceClass_iff {φ : MulAut G} :
    φ ∈ (mulAutToAutoequivalenceClass G).ker ↔ φ ∈ MulAut.innerAut G := by
  rw [MonoidHom.mem_ker, mulAutToAutoequivalenceClass_apply,
    ← Equivalence.toAutoequivalenceClass_refl, Equivalence.toAutoequivalenceClass_eq_iff]
  change Nonempty (SingleObj.mapHom G G φ.toMonoidHom ≅ SingleObj.mapHom G G (MonoidHom.id G)) ↔
    φ ∈ MulAut.innerAut G
  rw [nonempty_mapHom_iso_iff, MulAut.mem_innerAut_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(↑u⁻¹ : G), ?_⟩
    ext x
    change (↑u⁻¹ : G) * x * (↑u⁻¹ : G)⁻¹ = φ x
    have hx := hu x
    simp only [MonoidHom.id_apply, MulEquiv.coe_toMonoidHom] at hx
    calc
      (↑u⁻¹ : G) * x * (↑u⁻¹ : G)⁻¹ = (↑u⁻¹ : G) * (↑u * φ x * ↑u⁻¹) * (u : G) := by
        rw [← hx, Units.val_inv_eq_inv_val, inv_inv]
      _ = φ x := by
        rw [Units.val_inv_eq_inv_val]
        group
  · rintro ⟨g, rfl⟩
    refine ⟨toUnits g⁻¹, fun x ↦ ?_⟩
    simp [mul_assoc]

/-- The kernel of `SingleObj.mulAutToAutoequivalenceClass G` is `MulAut.innerAut G`. -/
@[simp]
theorem ker_mulAutToAutoequivalenceClass :
    (mulAutToAutoequivalenceClass G).ker = MulAut.innerAut G :=
  Subgroup.ext fun _ ↦ mem_ker_mulAutToAutoequivalenceClass_iff G

/-- Canonical group isomorphism `Out(G) ≃* TauCeti.AutoequivalenceClass (SingleObj G)` identifying
the outer automorphism group of `G` with the autoequivalence class group of `SingleObj G`. -/
def outAutMulEquivAutoequivalenceClass :
    MulAut.OutAut G ≃* TauCeti.AutoequivalenceClass (SingleObj G) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_mulAutToAutoequivalenceClass G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (mulAutToAutoequivalenceClass G)
      (mulAutToAutoequivalenceClass_surjective G))

/-- Definitional formula for `SingleObj.outAutMulEquivAutoequivalenceClass`. -/
theorem outAutMulEquivAutoequivalenceClass_def :
    outAutMulEquivAutoequivalenceClass G =
      (QuotientGroup.quotientMulEquivOfEq (ker_mulAutToAutoequivalenceClass G).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (mulAutToAutoequivalenceClass G)
          (mulAutToAutoequivalenceClass_surjective G)) :=
  rfl

/-- Evaluation of `SingleObj.outAutMulEquivAutoequivalenceClass G` on a coset `QuotientGroup.mk φ`.
-/
@[simp]
theorem outAutMulEquivAutoequivalenceClass_mk (φ : MulAut G) :
    outAutMulEquivAutoequivalenceClass G (QuotientGroup.mk φ) =
      mulAutToAutoequivalenceClass G φ :=
  rfl

end GroupOuterAut

section CommGroupOuterAut

variable (G : Type u₁) [CommGroup G]

/-- When `G` is a commutative group, `SingleObj.mulAutToAutoequivalenceClass G` is injective. -/
theorem mulAutToAutoequivalenceClass_injective_of_commGroup :
    Function.Injective (mulAutToAutoequivalenceClass G) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_mulAutToAutoequivalenceClass,
    MulAut.innerAut_eq_bot_of_commGroup]

/-- When `G` is a commutative group, `SingleObj.mulAutToAutoequivalenceClass G` upgrades to a
canonical group isomorphism `MulAut G ≃* TauCeti.AutoequivalenceClass (SingleObj G)`. -/
def mulAutEquivAutoequivalenceClassOfComm :
    MulAut G ≃* TauCeti.AutoequivalenceClass (SingleObj G) :=
  MulEquiv.ofBijective (mulAutToAutoequivalenceClass G)
    ⟨mulAutToAutoequivalenceClass_injective_of_commGroup G,
      mulAutToAutoequivalenceClass_surjective G⟩

/-- Definitional formula for `SingleObj.mulAutEquivAutoequivalenceClassOfComm`. -/
theorem mulAutEquivAutoequivalenceClassOfComm_def :
    mulAutEquivAutoequivalenceClassOfComm G =
      MulEquiv.ofBijective (mulAutToAutoequivalenceClass G)
        ⟨mulAutToAutoequivalenceClass_injective_of_commGroup G,
          mulAutToAutoequivalenceClass_surjective G⟩ :=
  rfl

/-- Evaluation of `SingleObj.mulAutEquivAutoequivalenceClassOfComm G` on `φ : MulAut G`. -/
@[simp]
theorem mulAutEquivAutoequivalenceClassOfComm_apply (φ : MulAut G) :
    mulAutEquivAutoequivalenceClassOfComm G φ = mulAutToAutoequivalenceClass G φ :=
  rfl

/-- Inverse evaluation of `SingleObj.mulAutEquivAutoequivalenceClassOfComm G` on
`φ.toSingleObjEquiv.toAutoequivalenceClass`. -/
@[simp]
theorem mulAutEquivAutoequivalenceClassOfComm_symm_toAutoequivalenceClass (φ : MulAut G) :
    (mulAutEquivAutoequivalenceClassOfComm G).symm φ.toSingleObjEquiv.toAutoequivalenceClass =
      φ :=
  (mulAutEquivAutoequivalenceClassOfComm G).symm_apply_apply φ

end CommGroupOuterAut

end CategoryTheory.SingleObj

/-! ### Connected groupoids and concrete abelian / nonabelian witnesses -/

namespace CategoryTheory

section ConnectedGroupoid

variable {C : Type u₁} [Groupoid.{v₁} C]

/-- For a groupoid `C` and a base object `x₀ : C` admitting a morphism to every object of `C`,
transport along the canonical vertex equivalence `TauCeti.Groupoid.singleObjEquivalence x₀ hconn`
identifies the outer automorphism group `MulAut.OutAut (End x₀)` of the vertex group at `x₀` with
`TauCeti.AutoequivalenceClass C`. -/
def connectedGroupoidOutAutMulEquiv (x₀ : C) (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    MulAut.OutAut (End x₀) ≃* TauCeti.AutoequivalenceClass C :=
  (SingleObj.outAutMulEquivAutoequivalenceClass (End x₀)).trans
    (TauCeti.Groupoid.singleObjEquivalence x₀ hconn).autoequivalenceClassCongr

/-- Definitional formula for `CategoryTheory.connectedGroupoidOutAutMulEquiv`. -/
theorem connectedGroupoidOutAutMulEquiv_def (x₀ : C) (hconn : ∀ x : C, Nonempty (x₀ ⟶ x)) :
    connectedGroupoidOutAutMulEquiv x₀ hconn =
      (SingleObj.outAutMulEquivAutoequivalenceClass (End x₀)).trans
        (TauCeti.Groupoid.singleObjEquivalence x₀ hconn).autoequivalenceClassCongr :=
  rfl

/-- Evaluation of `CategoryTheory.connectedGroupoidOutAutMulEquiv x₀ hconn` on a coset
`QuotientGroup.mk φ`. -/
@[simp]
theorem connectedGroupoidOutAutMulEquiv_mk (x₀ : C) (hconn : ∀ x : C, Nonempty (x₀ ⟶ x))
    (φ : MulAut (End x₀)) :
    connectedGroupoidOutAutMulEquiv x₀ hconn (QuotientGroup.mk φ) =
      (((TauCeti.Groupoid.singleObjEquivalence x₀ hconn).symm.trans φ.toSingleObjEquiv).trans
        (TauCeti.Groupoid.singleObjEquivalence x₀ hconn)).toAutoequivalenceClass := by
  rw [connectedGroupoidOutAutMulEquiv_def, MulEquiv.trans_apply,
    SingleObj.outAutMulEquivAutoequivalenceClass_mk, SingleObj.mulAutToAutoequivalenceClass_apply,
    Equivalence.autoequivalenceClassCongr_toAutoequivalenceClass]

end ConnectedGroupoid

namespace SingleObj

section Witnesses

/-- Inversion `x ↦ x⁻¹` on the infinite cyclic group `Multiplicative ℤ` is a nontrivial group
automorphism. -/
theorem mulAut_inv_multiplicative_int_ne_one :
    (MulEquiv.inv (Multiplicative ℤ) : MulAut (Multiplicative ℤ)) ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ))
  have h2 : (-1 : ℤ) = 1 := Multiplicative.ofAdd.injective h1
  omega

/-- Inversion on `Multiplicative ℤ` has exact order `2` in `MulAut (Multiplicative ℤ)`. -/
theorem orderOf_mulAut_inv_multiplicative_int :
    orderOf (MulEquiv.inv (Multiplicative ℤ) : MulAut (Multiplicative ℤ)) = 2 := by
  refine orderOf_eq_prime ?_ mulAut_inv_multiplicative_int_ne_one
  ext x
  rw [sq, MulAut.mul_apply, MulEquiv.inv_apply, MulEquiv.inv_apply, inv_inv, MulAut.one_apply]

/-- On `SingleObj (Multiplicative ℤ)`, the autoequivalence class induced by group inversion
`MulEquiv.inv (Multiplicative ℤ)` is nontrivial (`≠ 1`). -/
theorem mulAutToAutoequivalenceClass_inv_multiplicative_int_ne_one :
    mulAutToAutoequivalenceClass (Multiplicative ℤ)
      (MulEquiv.inv (Multiplicative ℤ)) ≠ 1 := by
  have h := (mulAutEquivAutoequivalenceClassOfComm (Multiplicative ℤ)).map_ne_one_iff
    (x := MulEquiv.inv (Multiplicative ℤ))
  rw [mulAutEquivAutoequivalenceClassOfComm_apply] at h
  exact h.mpr mulAut_inv_multiplicative_int_ne_one

/-- On `SingleObj (Multiplicative ℤ)`, the autoequivalence class induced by group inversion
`MulEquiv.inv (Multiplicative ℤ)` has exact order `2`. -/
theorem orderOf_mulAutToAutoequivalenceClass_inv_multiplicative_int :
    orderOf (mulAutToAutoequivalenceClass (Multiplicative ℤ)
      (MulEquiv.inv (Multiplicative ℤ))) = 2 := by
  rw [← mulAutEquivAutoequivalenceClassOfComm_apply, MulEquiv.orderOf_eq,
    orderOf_mulAut_inv_multiplicative_int]

/-- Inner conjugation by the transposition `Equiv.swap 0 1` in `Equiv.Perm (Fin 3)` is a nontrivial
automorphism (`≠ 1`) in `MulAut (Equiv.Perm (Fin 3))`. -/
theorem mulAut_conj_swap_perm_fin_three_ne_one :
    MulAut.conj (Equiv.swap (0 : Fin 3) 1) ≠ (1 : MulAut (Equiv.Perm (Fin 3))) := by
  intro h
  have hσ := DFunLike.congr_fun h (Equiv.swap (1 : Fin 3) 2)
  have h0 := Equiv.Perm.ext_iff.mp hσ 0
  revert h0
  decide

/-- For any element `g : G` of a group `G`, the inner automorphism `MulAut.conj g` induces the
trivial autoequivalence class on `SingleObj G`. -/
@[simp]
theorem toSingleObjEquiv_conj_toAutoequivalenceClass {G : Type u₁} [Group G] (g : G) :
    (MulAut.conj g).toSingleObjEquiv.toAutoequivalenceClass = 1 := by
  rw [← mulAutToAutoequivalenceClass_apply, ← MonoidHom.mem_ker,
    ker_mulAutToAutoequivalenceClass, MulAut.mem_innerAut_iff]
  exact ⟨g, rfl⟩

/-- Although `MulAut.conj (Equiv.swap 0 1)` is nontrivial in `MulAut (Equiv.Perm (Fin 3))`, its
induced autoequivalence class in `TauCeti.AutoequivalenceClass (SingleObj (Equiv.Perm (Fin 3)))` is
trivial (`= 1`). -/
theorem mulAutToAutoequivalenceClass_conj_swap_perm_fin_three :
    mulAutToAutoequivalenceClass (Equiv.Perm (Fin 3))
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) = 1 := by
  rw [← MonoidHom.mem_ker, ker_mulAutToAutoequivalenceClass, MulAut.mem_innerAut_iff]
  exact ⟨Equiv.swap 0 1, rfl⟩

/-- The outer automorphism class of `MulAut.conj (Equiv.swap 0 1)` in
`MulAut.OutAut (Equiv.Perm (Fin 3))` is trivial (`= 1`). -/
@[simp]
theorem outAut_mk_conj_swap_perm_fin_three :
    (QuotientGroup.mk (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) :
      MulAut.OutAut (Equiv.Perm (Fin 3))) = 1 := by
  rw [QuotientGroup.eq_one_iff, MulAut.mem_innerAut_iff]
  exact ⟨Equiv.swap 0 1, rfl⟩

end Witnesses

end SingleObj

end CategoryTheory
