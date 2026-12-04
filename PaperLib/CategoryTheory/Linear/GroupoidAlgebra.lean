module

public import PaperLib.CategoryTheory.Linear.CategoryAlgebra
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

open scoped NonUnitalAlgEquiv

/-!
# Functoriality of Category Algebras and Locally Trivial Groupoid Algebras

This module develops functoriality of the category algebra $k\mathcal{C}$ along injective-on-objects
functors and strict category isomorphisms, introduces *locally trivial* categories (categories in
which every endomorphism is an identity morphism, equivalently thin groupoids when $\mathcal{C}$ is
a groupoid), and proves the explicit Wedderburn–Artin matrix decomposition and Maschke-type
semisimplicity for finite locally trivial groupoids.

Under the right-to-left functional convolution product on `CategoryTheory.CategoryAlgebra k C`, a
morphism $u \colon X \to Y$ in a finite locally trivial groupoid $\mathcal{C}$ maps to the standard
matrix unit $E_{Y, X}$ (`Matrix.single Y X 1`) in the block indexed by the isomorphism class of
$X$ and $Y$, so composition $v \circ u \colon X \to Z$ of $u \colon X \to Y$ followed by
$v \colon Y \to Z$ matches matrix multiplication $E_{Z, Y} E_{Y, X} = E_{Z, X}$.

## Main declarations

- `CategoryTheory.CatMor.map`, `CategoryTheory.CategoryAlgebra.mapNonUnitalAlgHom`,
  `CategoryTheory.CategoryAlgebra.congrNonUnitalAlgEquiv`,
  `CategoryTheory.CategoryAlgebra.congrAlgEquiv`,
  `CategoryTheory.CategoryAlgebra.nonUnitalAlgEquivOfCatIso`,
  `CategoryTheory.CategoryAlgebra.algEquivOfCatIso`: functoriality and invariance of $k\mathcal{C}$
  under injective-on-objects functors and strict category isomorphisms.
- `CategoryTheory.CategoryAlgebra.IsLocallyTrivial`: categories with trivial endomorphism monoids,
  with instances for thin categories (`instIsLocallyTrivialOfIsThin`), discrete categories
  (`instIsLocallyTrivialDiscrete`), codiscrete categories (`instIsLocallyTrivialCodiscrete`), and
  free action groupoids (`instIsLocallyTrivialActionCategory`), equivalence with `Quiver.IsThin`
  for groupoids (`isLocallyTrivial_iff_isThin`), connected non-skeletal 2-object groupoid witness
  on `ActionCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))`
  (`isLocallyTrivial_actionCategory_zmod_two`), and negative witness on
  `SingleObj (Multiplicative (ZMod 2))` (`not_isLocallyTrivial_singleObj_zmod_two`).
- `CategoryTheory.CategoryAlgebra.algEquivPiMatrixOfLocallyTrivialGroupoid` and
  `CategoryTheory.CategoryAlgebra.algEquivMatrixOfConnectedLocallyTrivialGroupoid`: explicit
  $k$-algebra isomorphisms $k\mathcal{C} \cong \prod_{[X]} M_{|[X]|}(k)$ (and
  $k\mathcal{C} \cong M_{|\mathcal{C}|}(k)$ when $\mathcal{C}$ is connected), sending $a[u]$ for
  $u \colon X \to Y$ to $a E_{Y, X}$.
- `CategoryTheory.CategoryAlgebra.isSemisimpleRing_of_locallyTrivial_groupoid`: over any field $k$,
  the groupoid algebra of a finite locally trivial groupoid is semisimple.

## References

- Benjamin Steinberg, *Representation Theory of Finite Monoids*, Universitext, Springer, 2016.
- Peter Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016.
- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001.
-/

public noncomputable section

open Finsupp

namespace CategoryTheory

universe w v u v' u'

/-! ### 1. Action of Functors on Bundled Morphisms and Category Algebras -/

namespace CatMor

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Pushforward of a bundled morphism `m : CatMor C` along a functor `F : C ⥤ D`. -/
@[expose]
def map (F : C ⥤ D) (m : CatMor C) : CatMor D :=
  ⟨F.obj m.src, F.obj m.tgt, F.map m.hom⟩

/-- Definitional formula for `CatMor.map`. -/
theorem map_def (F : C ⥤ D) (m : CatMor C) :
    m.map F = ⟨F.obj m.src, F.obj m.tgt, F.map m.hom⟩ := by rfl

/-- Source of `m.map F`. -/
@[simp, grind =]
theorem map_src (F : C ⥤ D) (m : CatMor C) : (m.map F).src = F.obj m.src := by rfl

/-- Target of `m.map F`. -/
@[simp, grind =]
theorem map_tgt (F : C ⥤ D) (m : CatMor C) : (m.map F).tgt = F.obj m.tgt := by rfl

/-- Underlying morphism of `m.map F`. -/
@[simp, grind =]
theorem map_hom (F : C ⥤ D) (m : CatMor C) : (m.map F).hom = F.map m.hom := by rfl

/-- Action of `CatMor.map F` on an explicit triple `⟨X, Y, u⟩`. -/
@[simp, grind =]
theorem map_mk (F : C ⥤ D) {X Y : C} (u : X ⟶ Y) :
    (⟨X, Y, u⟩ : CatMor C).map F = ⟨F.obj X, F.obj Y, F.map u⟩ := by rfl

/-- Mapping along the identity functor `𝟭 C` is the identity on `CatMor C`. -/
@[simp, grind =]
theorem map_id (m : CatMor C) : m.map (𝟭 C) = m := by
  rcases m with ⟨X, Y, u⟩; rfl

end CatMor

namespace CategoryAlgebra

section Functoriality

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D]

/-- A functor `F : C ⥤ D` that is injective on objects induces a non-unital `k`-algebra
homomorphism `CategoryAlgebra k C →ₙₐ[k] CategoryAlgebra k D`. -/
def mapNonUnitalAlgHom (F : C ⥤ D) (hF : Function.Injective F.obj) :
    CategoryAlgebra k C →ₙₐ[k] CategoryAlgebra k D where
  toFun x := ofCoeff (x.coeff.mapDomain (CatMor.map F))
  map_zero' := by ext m; simp
  map_add' x y := by ext m; simp [Finsupp.mapDomain_add]
  map_smul' r x := by
    ext m
    change (r • x.coeff).mapDomain (CatMor.map F) m = _
    simp [Finsupp.mapDomain_smul]
  map_mul' x y := by
    let φ : CategoryAlgebra k C →+ CategoryAlgebra k D :=
      { toFun := fun z ↦ ofCoeff (z.coeff.mapDomain (CatMor.map F))
        map_zero' := by ext m; simp
        map_add' := fun z₁ z₂ ↦ by ext m; simp [Finsupp.mapDomain_add] }
    change φ (x * y) = φ x * φ y
    have hsingle : ∀ (m : CatMor C) (a : k), φ (single m a) = single (m.map F) a := by
      intro m a
      ext n
      simp [φ, Finsupp.mapDomain_single]
    induction x using induction_on with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
    | single m₁ a =>
      induction y using induction_on with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
      | single m₂ b =>
        rw [hsingle, hsingle]
        by_cases h : m₂.tgt = m₁.src
        · rcases m₁ with ⟨Y, Z, v⟩; rcases m₂ with ⟨X, Y', u⟩
          dsimp only at h; subst h
          rw [single_mul_single_of_eq, hsingle, CatMor.map_mk, CatMor.map_mk, CatMor.map_mk,
            single_mul_single_of_eq, F.map_comp]
        · have hFne : (m₂.map F).tgt ≠ (m₁.map F).src := fun heq ↦ h (hF heq)
          rw [single_mul_single_of_ne h, single_mul_single_of_ne hFne, map_zero]

/-- Action of `CategoryAlgebra.mapNonUnitalAlgHom` on a basis singleton. -/
@[simp, grind =]
theorem mapNonUnitalAlgHom_single (F : C ⥤ D) (hF : Function.Injective F.obj)
    (m : CatMor C) (a : k) :
    mapNonUnitalAlgHom (k := k) F hF (single m a) = single (m.map F) a := by
  ext n
  change ((single m a).coeff.mapDomain (CatMor.map F)) n = (single (m.map F) a).coeff n
  rw [coeff_single, Finsupp.mapDomain_single, coeff_single]

/-- `CategoryAlgebra.mapNonUnitalAlgHom` sends `idMor X` to `idMor (F.obj X)`. -/
@[simp, grind =]
theorem mapNonUnitalAlgHom_idMor (F : C ⥤ D) (hF : Function.Injective F.obj) (X : C) :
    mapNonUnitalAlgHom (k := k) F hF (idMor X) = idMor (F.obj X) := by
  rw [idMor_def, mapNonUnitalAlgHom_single, CatMor.map_mk, F.map_id, idMor_def]

private theorem map_comp_eq_self_of_comp_eq_id {F : C ⥤ D} {G : D ⥤ C}
    (hFG : F ⋙ G = 𝟭 C) (m : CatMor C) : (m.map F).map G = m := by
  rcases m with ⟨X, Y, u⟩
  rw [CatMor.map_mk, CatMor.map_mk]
  have hX : (F ⋙ G).obj X = X := congrArg (fun K ↦ K.obj X) hFG
  have hY : (F ⋙ G).obj Y = Y := congrArg (fun K ↦ K.obj Y) hFG
  have hu : (F ⋙ G).map u = eqToHom hX ≫ u ≫ eqToHom hY.symm := by
    simpa using Functor.congr_hom hFG u
  exact (CatMor.eq_of_eqToHom hX.symm hY.symm (by simpa using hu)).symm

/-- Mutually inverse functors `F : C ⥤ D` and `G : D ⥤ C` (`F ⋙ G = 𝟭 C`, `G ⋙ F = 𝟭 D`)
induce a non-unital `k`-algebra isomorphism `CategoryAlgebra k C ≃ₙₐ[k] CategoryAlgebra k D`. -/
def congrNonUnitalAlgEquiv (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) :
    CategoryAlgebra k C ≃ₙₐ[k] CategoryAlgebra k D :=
  let hFinj : Function.Injective F.obj := fun X Y h ↦ by
    have h1 : (F ⋙ G).obj X = (F ⋙ G).obj Y := congrArg G.obj h
    rwa [hFG] at h1
  let hGinj : Function.Injective G.obj := fun X Y h ↦ by
    have h1 : (G ⋙ F).obj X = (G ⋙ F).obj Y := congrArg F.obj h
    rwa [hGF] at h1
  let φ := mapNonUnitalAlgHom (k := k) F hFinj
  let ψ := mapNonUnitalAlgHom (k := k) G hGinj
  { toFun := φ
    invFun := ψ
    left_inv := fun x ↦ by
      induction x using induction_on with
      | zero => simp [φ, ψ]
      | add x₁ x₂ ih₁ ih₂ =>
        change ψ (φ (x₁ + x₂)) = x₁ + x₂
        rw [map_add, map_add, ih₁, ih₂]
      | single m a =>
        change ψ (φ (single m a)) = single m a
        rw [mapNonUnitalAlgHom_single, mapNonUnitalAlgHom_single,
          map_comp_eq_self_of_comp_eq_id hFG]
    right_inv := fun y ↦ by
      induction y using induction_on with
      | zero => simp [φ, ψ]
      | add y₁ y₂ ih₁ ih₂ =>
        change φ (ψ (y₁ + y₂)) = y₁ + y₂
        rw [map_add, map_add, ih₁, ih₂]
      | single n b =>
        change φ (ψ (single n b)) = single n b
        rw [mapNonUnitalAlgHom_single, mapNonUnitalAlgHom_single,
          map_comp_eq_self_of_comp_eq_id hGF]
    map_mul' := φ.map_mul'
    map_add' := φ.map_add'
    map_smul' := φ.map_smul' }

/-- Action of `CategoryAlgebra.congrNonUnitalAlgEquiv` on a basis singleton. -/
@[simp, grind =]
theorem congrNonUnitalAlgEquiv_single (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) (m : CatMor C) (a : k) :
    congrNonUnitalAlgEquiv (k := k) F G hFG hGF (single m a) = single (m.map F) a := by
  have hFinj : Function.Injective F.obj := fun X Y h ↦ by
    have h1 : (F ⋙ G).obj X = (F ⋙ G).obj Y := congrArg G.obj h
    rwa [hFG] at h1
  exact mapNonUnitalAlgHom_single F hFinj m a

/-- Action of `(CategoryAlgebra.congrNonUnitalAlgEquiv ...).symm` on a basis singleton. -/
@[simp, grind =]
theorem congrNonUnitalAlgEquiv_symm_single (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) (n : CatMor D) (b : k) :
    (congrNonUnitalAlgEquiv (k := k) F G hFG hGF).symm (single n b) = single (n.map G) b := by
  have hGinj : Function.Injective G.obj := fun X Y h ↦ by
    have h1 : (G ⋙ F).obj X = (G ⋙ F).obj Y := congrArg F.obj h
    rwa [hGF] at h1
  exact mapNonUnitalAlgHom_single G hGinj n b

/-- Mutually inverse functors between finite-object categories induce a unital `k`-algebra
isomorphism `CategoryAlgebra k C ≃ₐ[k] CategoryAlgebra k D`. -/
def congrAlgEquiv [Fintype C] [Fintype D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) :
    CategoryAlgebra k C ≃ₐ[k] CategoryAlgebra k D where
  __ := congrNonUnitalAlgEquiv (k := k) F G hFG hGF
  commutes' r := by
    let e := congrNonUnitalAlgEquiv (k := k) F G hFG hGF
    have h1 : e (1 : CategoryAlgebra k C) = (1 : CategoryAlgebra k D) := by
      let eObj : C ≃ D :=
        { toFun := F.obj
          invFun := G.obj
          left_inv := fun X ↦ congrArg (fun K ↦ K.obj X) hFG
          right_inv := fun A ↦ congrArg (fun K ↦ K.obj A) hGF }
      change e (∑ X : C, idMor X) = ∑ A : D, idMor A
      rw [map_sum]
      refine Fintype.sum_equiv eObj _ _ fun X ↦ ?_
      dsimp only [eObj, e]
      rw [idMor_def, congrNonUnitalAlgEquiv_single, CatMor.map_mk, F.map_id, idMor_def]
      rfl
    change e (r • (1 : CategoryAlgebra k C)) = r • (1 : CategoryAlgebra k D)
    rw [map_smul, h1]

/-- Action of `CategoryAlgebra.congrAlgEquiv` on a basis singleton. -/
@[simp, grind =]
theorem congrAlgEquiv_single [Fintype C] [Fintype D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) (m : CatMor C) (a : k) :
    congrAlgEquiv (k := k) F G hFG hGF (single m a) = single (m.map F) a :=
  congrNonUnitalAlgEquiv_single F G hFG hGF m a

/-- Action of `(CategoryAlgebra.congrAlgEquiv ...).symm` on a basis singleton. -/
@[simp, grind =]
theorem congrAlgEquiv_symm_single [Fintype C] [Fintype D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) (n : CatMor D) (b : k) :
    (congrAlgEquiv (k := k) F G hFG hGF).symm (single n b) = single (n.map G) b :=
  congrNonUnitalAlgEquiv_symm_single F G hFG hGF n b

/-- `CategoryAlgebra.congrAlgEquiv` maps `idMor X` to `idMor (F.obj X)`. -/
@[simp, grind =]
theorem congrAlgEquiv_idMor [Fintype C] [Fintype D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G = 𝟭 C) (hGF : G ⋙ F = 𝟭 D) (X : C) :
    congrAlgEquiv (k := k) F G hFG hGF (idMor X) = idMor (F.obj X) := by
  rw [idMor_def, congrAlgEquiv_single, CatMor.map_mk, F.map_id, idMor_def]

/-- An isomorphism `Cat.of C ≅ Cat.of C'` in `Cat` induces a non-unital `k`-algebra isomorphism
`CategoryAlgebra k C ≃ₙₐ[k] CategoryAlgebra k C'`. -/
def nonUnitalAlgEquivOfCatIso {C' : Type u} [Category.{v} C'] (e : Cat.of C ≅ Cat.of C') :
    CategoryAlgebra k C ≃ₙₐ[k] CategoryAlgebra k C' :=
  congrNonUnitalAlgEquiv (C := C) (D := C') e.hom.toFunctor e.inv.toFunctor
    (by rw [← Cat.Hom.comp_toFunctor, e.hom_inv_id]; exact Cat.Hom.id_toFunctor)
    (by rw [← Cat.Hom.comp_toFunctor, e.inv_hom_id]; exact Cat.Hom.id_toFunctor)

/-- Action of `CategoryAlgebra.nonUnitalAlgEquivOfCatIso` on a basis singleton. -/
@[simp, grind =]
theorem nonUnitalAlgEquivOfCatIso_single {C' : Type u} [Category.{v} C']
    (e : Cat.of C ≅ Cat.of C') (m : CatMor C) (a : k) :
    nonUnitalAlgEquivOfCatIso (k := k) e (single m a) =
      single (m.map (e.hom.toFunctor : C ⥤ C')) a :=
  congrNonUnitalAlgEquiv_single (C := C) (D := C') _ _ _ _ m a

/-- An isomorphism `Cat.of C ≅ Cat.of C'` between finite-object categories in `Cat` induces a
unital `k`-algebra isomorphism `CategoryAlgebra k C ≃ₐ[k] CategoryAlgebra k C'`. -/
def algEquivOfCatIso {C' : Type u} [Category.{v} C'] [Fintype C] [Fintype C']
    (e : Cat.of C ≅ Cat.of C') :
    CategoryAlgebra k C ≃ₐ[k] CategoryAlgebra k C' :=
  congrAlgEquiv (C := C) (D := C') e.hom.toFunctor e.inv.toFunctor
    (by rw [← Cat.Hom.comp_toFunctor, e.hom_inv_id]; exact Cat.Hom.id_toFunctor)
    (by rw [← Cat.Hom.comp_toFunctor, e.inv_hom_id]; exact Cat.Hom.id_toFunctor)

/-- Action of `CategoryAlgebra.algEquivOfCatIso` on a basis singleton. -/
@[simp, grind =]
theorem algEquivOfCatIso_single {C' : Type u} [Category.{v} C'] [Fintype C] [Fintype C']
    (e : Cat.of C ≅ Cat.of C') (m : CatMor C) (a : k) :
    algEquivOfCatIso (k := k) e (single m a) =
      single (m.map (e.hom.toFunctor : C ⥤ C')) a :=
  congrAlgEquiv_single (C := C) (D := C') _ _ _ _ m a

end Functoriality

/-! ### 2. Locally Trivial Categories and Groupoids -/

section LocallyTrivial

/-- A category `C` is *locally trivial* if every endomorphism `u : X ⟶ X` equals `𝟙 X`. -/
class IsLocallyTrivial (C : Type u) [Category.{v} C] : Prop where
  /-- Every endomorphism of any object in `C` is the identity morphism. -/
  endomorphism_eq_id : ∀ (X : C) (u : X ⟶ X), u = 𝟙 X

/-- Every thin category (`Quiver.IsThin C`) is locally trivial. -/
instance instIsLocallyTrivialOfIsThin {C : Type u} [Category.{v} C] [Quiver.IsThin C] :
    IsLocallyTrivial C where
  endomorphism_eq_id _ u := Subsingleton.elim u (𝟙 _)

/-- Every discrete category `Discrete α` is locally trivial. -/
instance instIsLocallyTrivialDiscrete {α : Type u} : IsLocallyTrivial (Discrete α) where
  endomorphism_eq_id _ u := Subsingleton.elim u (𝟙 _)

/-- Every codiscrete category `Codiscrete α` is locally trivial. -/
instance instIsLocallyTrivialCodiscrete {α : Type u} : IsLocallyTrivial (Codiscrete α) :=
  inferInstance

/-- Any action category `ActionCategory M X` of a cancellative action (`[IsCancelSMul M X]`,
in particular any free group action or left regular action of a group on itself) is locally
trivial. -/
instance instIsLocallyTrivialActionCategory {M : Type u} {X : Type v} [Monoid M]
    [MulAction M X] [IsCancelSMul M X] : IsLocallyTrivial (ActionCategory M X) where
  endomorphism_eq_id p u := by
    apply Functor.Elements.Hom.ext
    let m : M := u.hom
    let x : X := p.val
    have h1 : m • x = x := u.2
    have hu : m • x = (1 : M) • x := h1.trans (one_smul M x).symm
    exact (IsCancelSMul.right_cancel m 1 x hu).trans (ActionCategory.id_hom p).symm

/-- In a locally trivial groupoid `C`, every hom-set `X ⟶ Y` has at most one morphism. -/
theorem isLocallyTrivial_subsingleton_hom {C : Type u} [Groupoid.{v} C] [IsLocallyTrivial C]
    (X Y : C) : Subsingleton (X ⟶ Y) where
  allEq u v := by
    have h : u ≫ Groupoid.inv v = 𝟙 X := IsLocallyTrivial.endomorphism_eq_id X _
    calc
      u = u ≫ (Groupoid.inv v ≫ v) := by simp
      _ = (u ≫ Groupoid.inv v) ≫ v := by rw [Category.assoc]
      _ = v := by rw [h, Category.id_comp]

/-- For a groupoid `C`, `IsLocallyTrivial C` is equivalent to `Quiver.IsThin C`. -/
theorem isLocallyTrivial_iff_isThin (C : Type u) [Groupoid.{v} C] :
    IsLocallyTrivial C ↔ Quiver.IsThin C :=
  ⟨fun _ X Y ↦ isLocallyTrivial_subsingleton_hom X Y, fun _ ↦ inferInstance⟩

/-- Non-discrete multi-object groupoid witness: the translation groupoid
`ActionCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))` of the cyclic group of order
`2` acting on itself is locally trivial, connected, and has two distinct isomorphic objects. -/
theorem isLocallyTrivial_actionCategory_zmod_two :
    IsLocallyTrivial (ActionCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ∧
      IsConnected (ActionCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) ∧
      ∃ X Y : ActionCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)),
        X ≠ Y ∧ Nonempty (X ⟶ Y) := by
  let G := Multiplicative (ZMod 2)
  refine ⟨inferInstance, inferInstance,
    ActionCategory.objEquiv G G (Multiplicative.ofAdd 0),
    ActionCategory.objEquiv G G (Multiplicative.ofAdd 1), ?_, ?_⟩
  · intro heq
    have h01 : (0 : ZMod 2) = 1 :=
      Multiplicative.ofAdd.injective ((ActionCategory.objEquiv G G).injective heq)
    revert h01; decide
  · exact nonempty_hom_of_preconnected_groupoid _ _

/-- Negative witness: the 1-object groupoid `SingleObj (Multiplicative (ZMod 2))` of the cyclic
group of order `2` is not locally trivial. -/
theorem not_isLocallyTrivial_singleObj_zmod_two :
    ¬ IsLocallyTrivial (SingleObj (Multiplicative (ZMod 2))) := fun h ↦ by
  have heq : (Multiplicative.ofAdd (1 : ZMod 2) :
      SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star _) =
      𝟙 (SingleObj.star (Multiplicative (ZMod 2))) :=
    h.endomorphism_eq_id _ _
  have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective heq
  revert h10; decide

end LocallyTrivial

/-! ### 3. Wedderburn–Artin Matrix Decomposition and Semisimplicity -/

section WedderburnArtin

variable {k : Type w} {C : Type u}

private def locallyTrivialIsoHom [Groupoid.{v} C] (X Y : C)
    (h : Quotient.mk (isIsomorphicSetoid C) X = Quotient.mk (isIsomorphicSetoid C) Y) :
    X ⟶ Y :=
  Classical.choice ((Groupoid.isIsomorphic_iff_nonempty_hom).1 (Quotient.exact h))

/-- Explicit `k`-algebra isomorphism between `CategoryAlgebra k C` and the finite product of matrix
algebras indexed by isomorphism classes `Quotient (isIsomorphicSetoid C)`, for any finite locally
trivial groupoid `C` over a commutative semiring `k`. Under right-to-left functional convolution, a
basis morphism `u : X ⟶ Y` maps to the matrix unit `Matrix.single ⟨Y, _⟩ ⟨X, _⟩ 1` (row `Y`,
column `X`). -/
def algEquivPiMatrixOfLocallyTrivialGroupoid [CommSemiring k] [Fintype C] [DecidableEq C]
    [Groupoid.{v} C] [IsLocallyTrivial C]
    [DecidableEq (Quotient (isIsomorphicSetoid C))]
    [∀ q : Quotient (isIsomorphicSetoid C),
      Fintype {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}] :
    CategoryAlgebra k C ≃ₐ[k]
      ∀ q : Quotient (isIsomorphicSetoid C),
        Matrix {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}
          {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} k := by
  have : ∀ X Y : C, Subsingleton (X ⟶ Y) := isLocallyTrivial_subsingleton_hom
  let isoHom := @locallyTrivialIsoHom C _
  let fwd : CategoryAlgebra k C →
      ∀ q : Quotient (isIsomorphicSetoid C),
        Matrix {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}
          {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} k :=
    fun x q ↦ Matrix.of fun Y X ↦ x.coeff ⟨X.1, Y.1, isoHom X.1 Y.1 (X.2.trans Y.2.symm)⟩
  let bwd : (∀ q : Quotient (isIsomorphicSetoid C),
        Matrix {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}
          {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} k) → CategoryAlgebra k C :=
    fun M ↦
      ∑ X : C, ∑ Y : C,
        if h : Quotient.mk (isIsomorphicSetoid C) X = Quotient.mk (isIsomorphicSetoid C) Y then
          single ⟨X, Y, isoHom X Y h⟩
            (M (Quotient.mk (isIsomorphicSetoid C) X) ⟨Y, h.symm⟩ ⟨X, rfl⟩)
        else 0
  have hfwd_add : ∀ a b, fwd (a + b) = fwd a + fwd b := fun a b ↦ by ext q Y X; simp [fwd]
  have hfwd_zero : fwd 0 = 0 := by ext q Y X; simp [fwd]
  have hbwd_add : ∀ M₁ M₂, bwd (M₁ + M₂) = bwd M₁ + bwd M₂ := fun M₁ M₂ ↦ by
    simp only [bwd]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs with h <;> simp [single_add]
  have hleft : ∀ x : CategoryAlgebra k C, bwd (fwd x) = x := by
    intro x
    induction x using induction_on with
    | zero => simp [fwd, bwd]
    | add x₁ x₂ ih₁ ih₂ => rw [hfwd_add, hbwd_add, ih₁, ih₂]
    | single m a =>
      rcases m with ⟨X₀, Y₀, u₀⟩
      have hq : Quotient.mk (isIsomorphicSetoid C) X₀ = Quotient.mk (isIsomorphicSetoid C) Y₀ :=
        Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.2 ⟨u₀⟩)
      have hu : isoHom X₀ Y₀ hq = u₀ := Subsingleton.elim _ _
      dsimp only [bwd, fwd]
      rw [Finset.sum_eq_single X₀]
      · rw [Finset.sum_eq_single Y₀]
        · simp only [hq, ↓reduceDIte, Matrix.of_apply, coeff_single, hu, Finsupp.single_eq_same]
        · intro Y _ hYY₀
          split_ifs with h
          · have hne : (⟨X₀, Y, isoHom X₀ Y h⟩ : CatMor C) ≠ ⟨X₀, Y₀, u₀⟩ :=
              fun heq ↦ hYY₀ (congrArg CatMor.tgt heq)
            simp [Matrix.of_apply, coeff_single, Finsupp.single_eq_of_ne hne]
          · rfl
        · exact fun hY₀ ↦ absurd (Finset.mem_univ Y₀) hY₀
      · intro X _ hXX₀
        refine Finset.sum_eq_zero fun Y _ ↦ ?_
        split_ifs with h
        · have hne : (⟨X, Y, isoHom X Y h⟩ : CatMor C) ≠ ⟨X₀, Y₀, u₀⟩ :=
            fun heq ↦ hXX₀ (congrArg CatMor.src heq)
          simp [Matrix.of_apply, coeff_single, Finsupp.single_eq_of_ne hne]
        · rfl
      · exact fun hX₀ ↦ absurd (Finset.mem_univ X₀) hX₀
  have hright : ∀ M, fwd (bwd M) = M := by
    intro M
    ext q Y X
    rcases Y with ⟨Y, hY⟩; rcases X with ⟨X, hX⟩
    have hXY : Quotient.mk (isIsomorphicSetoid C) X = Quotient.mk (isIsomorphicSetoid C) Y :=
      hX.trans hY.symm
    dsimp only [fwd, bwd]
    simp only [Matrix.of_apply, coeff_finset_sum_apply]
    rw [Finset.sum_eq_single X]
    · rw [Finset.sum_eq_single Y]
      · simp only [hXY, ↓reduceDIte, coeff_single, Finsupp.single_eq_same]
        subst hX; rfl
      · intro Y' _ hY'Y
        split_ifs with h
        · have hne : (⟨X, Y', isoHom X Y' h⟩ : CatMor C) ≠ ⟨X, Y, isoHom X Y hXY⟩ :=
            fun heq ↦ hY'Y (congrArg CatMor.tgt heq)
          simp only [coeff_single]
          exact Finsupp.single_eq_of_ne hne.symm
        · rfl
      · exact fun hYm ↦ absurd (Finset.mem_univ Y) hYm
    · intro X' _ hX'X
      refine Finset.sum_eq_zero fun Y' _ ↦ ?_
      split_ifs with h
      · have hne : (⟨X', Y', isoHom X' Y' h⟩ : CatMor C) ≠ ⟨X, Y, isoHom X Y hXY⟩ :=
          fun heq ↦ hX'X (congrArg CatMor.src heq)
        simp only [coeff_single]
        exact Finsupp.single_eq_of_ne hne.symm
      · rfl
    · exact fun hXm ↦ absurd (Finset.mem_univ X) hXm
  have hmul : ∀ x y : CategoryAlgebra k C, fwd (x * y) = fwd x * fwd y := by
    intro x y
    induction x using induction_on with
    | zero => rw [zero_mul, hfwd_zero, zero_mul]
    | add x₁ x₂ ih₁ ih₂ => rw [add_mul, hfwd_add, hfwd_add, add_mul, ih₁, ih₂]
    | single m₁ a =>
      induction y using induction_on with
      | zero => rw [mul_zero, hfwd_zero, mul_zero]
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, hfwd_add, hfwd_add, mul_add, ih₁, ih₂]
      | single m₂ b =>
        classical
        rcases m₁ with ⟨Y₁, Z₁, v₁⟩; rcases m₂ with ⟨X₂, Y₂, u₂⟩
        ext q Z X
        simp only [Pi.mul_apply, Matrix.mul_apply, fwd, Matrix.of_apply]
        by_cases h12 : Y₂ = Y₁
        · subst Y₂
          rw [single_mul_single_of_eq]
          simp only [coeff_single, Finsupp.single_apply]
          symm
          by_cases hXZ : X₂ = X.1 ∧ Z₁ = Z.1
          · rcases hXZ with ⟨hX2, hZ1⟩
            subst X₂; subst Z₁
            have hq1 : Quotient.mk (isIsomorphicSetoid C) Y₁ = q := by
              have hXY1 : Quotient.mk (isIsomorphicSetoid C) X.1 =
                  Quotient.mk (isIsomorphicSetoid C) Y₁ :=
                Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.2 ⟨u₂⟩)
              exact hXY1.symm.trans X.2
            have hR : (⟨X.1, Z.1, u₂ ≫ v₁⟩ : CatMor C) =
                ⟨X.1, Z.1, isoHom X.1 Z.1 (X.2.trans Z.2.symm)⟩ :=
              congrArg (CatMor.mk X.1 Z.1) (Subsingleton.elim _ _)
            simp only [hR, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨Y₁, hq1⟩]
            · have h1 : (⟨Y₁, Z.1, v₁⟩ : CatMor C) =
                  ⟨Y₁, Z.1, isoHom Y₁ Z.1 (hq1.trans Z.2.symm)⟩ :=
                congrArg (CatMor.mk Y₁ Z.1) (Subsingleton.elim _ _)
              have h2 : (⟨X.1, Y₁, u₂⟩ : CatMor C) =
                  ⟨X.1, Y₁, isoHom X.1 Y₁ (X.2.trans hq1.symm)⟩ :=
                congrArg (CatMor.mk X.1 Y₁) (Subsingleton.elim _ _)
              simp only [h1, h2, ↓reduceIte]
            · intro Y _ hYY₁
              have hne : (⟨Y₁, Z.1, v₁⟩ : CatMor C) ≠
                  ⟨Y.1, Z.1, isoHom Y.1 Z.1 (Y.2.trans Z.2.symm)⟩ := fun heq ↦
                hYY₁ (Subtype.ext (congrArg CatMor.src heq).symm)
              simp only [hne, ↓reduceIte, zero_mul]
            · exact fun hm ↦ absurd (Finset.mem_univ _) hm
          · have hR : (⟨X₂, Z₁, u₂ ≫ v₁⟩ : CatMor C) ≠
                ⟨X.1, Z.1, isoHom X.1 Z.1 (X.2.trans Z.2.symm)⟩ :=
              fun heq ↦ hXZ ⟨congrArg CatMor.src heq, congrArg CatMor.tgt heq⟩
            simp only [hR, ↓reduceIte]
            refine Finset.sum_eq_zero fun Y _ ↦ ?_
            by_cases h1 : Y₁ = Y.1 ∧ Z₁ = Z.1
            · have h2 : ¬ (X₂ = X.1 ∧ Y₁ = Y.1) := fun h2' ↦ hXZ ⟨h2'.1, h1.2⟩
              have hne : (⟨X₂, Y₁, u₂⟩ : CatMor C) ≠
                  ⟨X.1, Y.1, isoHom X.1 Y.1 (X.2.trans Y.2.symm)⟩ :=
                fun heq ↦ h2 ⟨congrArg CatMor.src heq, congrArg CatMor.tgt heq⟩
              simp only [hne, ↓reduceIte, mul_zero]
            · have hne : (⟨Y₁, Z₁, v₁⟩ : CatMor C) ≠
                  ⟨Y.1, Z.1, isoHom Y.1 Z.1 (Y.2.trans Z.2.symm)⟩ :=
                fun heq ↦ h1 ⟨congrArg CatMor.src heq, congrArg CatMor.tgt heq⟩
              simp only [hne, ↓reduceIte, zero_mul]
        · rw [single_mul_single_of_ne h12, coeff_zero, Finsupp.zero_apply]
          symm
          refine Finset.sum_eq_zero fun Y _ ↦ ?_
          by_cases hY : Y.1 = Y₁
          · have hne : (⟨X₂, Y₂, u₂⟩ : CatMor C) ≠
                ⟨X.1, Y.1, isoHom X.1 Y.1 (X.2.trans Y.2.symm)⟩ :=
              fun heq ↦ h12 ((congrArg CatMor.tgt heq).trans hY)
            simp [coeff_single, Finsupp.single_apply, hne]
          · have hne : (⟨Y₁, Z₁, v₁⟩ : CatMor C) ≠
                ⟨Y.1, Z.1, isoHom Y.1 Z.1 (Y.2.trans Z.2.symm)⟩ :=
              fun heq ↦ hY (congrArg CatMor.src heq).symm
            simp [coeff_single, Finsupp.single_apply, hne]
  have hone : fwd (1 : CategoryAlgebra k C) = 1 := by
    ext q Y X
    simp only [Pi.one_apply, Matrix.one_apply, fwd, Matrix.of_apply, one_def]
    rw [coeff_finset_sum_apply]
    by_cases hYX : Y = X
    · subst hYX
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single Y.1]
      · simp only [idMor_def, coeff_single]
        have heq : (⟨Y.1, Y.1, 𝟙 Y.1⟩ : CatMor C) =
            ⟨Y.1, Y.1, isoHom Y.1 Y.1 (Y.2.trans Y.2.symm)⟩ :=
          congrArg (CatMor.mk Y.1 Y.1) (Subsingleton.elim _ _)
        rw [heq, Finsupp.single_eq_same]
      · intro Z _ hZY
        have hne : (⟨Z, Z, 𝟙 Z⟩ : CatMor C) ≠
            ⟨Y.1, Y.1, isoHom Y.1 Y.1 (Y.2.trans Y.2.symm)⟩ :=
          fun heq ↦ hZY (congrArg CatMor.src heq)
        simp only [idMor_def, coeff_single]
        exact Finsupp.single_eq_of_ne hne.symm
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · simp only [hYX, ↓reduceIte]
      refine Finset.sum_eq_zero fun Z _ ↦ ?_
      have hne : (⟨Z, Z, 𝟙 Z⟩ : CatMor C) ≠
          ⟨X.1, Y.1, isoHom X.1 Y.1 (X.2.trans Y.2.symm)⟩ := fun heq ↦
        hYX (Subtype.ext ((congrArg CatMor.tgt heq).symm.trans (congrArg CatMor.src heq)))
      simp only [idMor_def, coeff_single]
      exact Finsupp.single_eq_of_ne hne.symm
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_mul' := hmul
      map_add' := hfwd_add
      commutes' := fun r ↦ by
        have hsmul : ∀ (c : k) (x : CategoryAlgebra k C), fwd (c • x) = c • fwd x :=
          fun c x ↦ by ext q Y X; simp [fwd]
        rw [algebraMap_apply, hsmul, hone, Algebra.algebraMap_eq_smul_one] }

/-- Under `algEquivPiMatrixOfLocallyTrivialGroupoid`, a basis morphism `u : X ⟶ Y` in component
`q` maps to the matrix unit `Matrix.single ⟨Y, hqY⟩ ⟨X, hqX⟩ a` (row `Y`, column `X`). -/
@[simp, grind =]
theorem algEquivPiMatrixOfLocallyTrivialGroupoid_single_same [CommSemiring k] [Fintype C]
    [DecidableEq C] [Groupoid.{v} C] [IsLocallyTrivial C]
    [DecidableEq (Quotient (isIsomorphicSetoid C))]
    [∀ q : Quotient (isIsomorphicSetoid C),
      Fintype {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}]
    {X Y : C} (u : X ⟶ Y) (a : k) {q : Quotient (isIsomorphicSetoid C)}
    (hqX : Quotient.mk (isIsomorphicSetoid C) X = q)
    (hqY : Quotient.mk (isIsomorphicSetoid C) Y = q) :
    algEquivPiMatrixOfLocallyTrivialGroupoid (single ⟨X, Y, u⟩ a) q =
      Matrix.single
        (⟨Y, hqY⟩ : {Z : C // Quotient.mk (isIsomorphicSetoid C) Z = q})
        (⟨X, hqX⟩ : {Z : C // Quotient.mk (isIsomorphicSetoid C) Z = q}) a := by
  have : ∀ A B : C, Subsingleton (A ⟶ B) := isLocallyTrivial_subsingleton_hom
  ext ⟨R, hR⟩ ⟨S, hS⟩
  let uSR : S ⟶ R := locallyTrivialIsoHom S R (hS.trans hR.symm)
  change (single ⟨X, Y, u⟩ a).coeff ⟨S, R, uSR⟩ =
    Matrix.single
      (⟨Y, hqY⟩ : {Z : C // Quotient.mk (isIsomorphicSetoid C) Z = q})
      (⟨X, hqX⟩ : {Z : C // Quotient.mk (isIsomorphicSetoid C) Z = q}) a
      ⟨R, hR⟩ ⟨S, hS⟩
  rw [coeff_single, Matrix.single_apply]
  simp only [Subtype.mk.injEq]
  by_cases hYX : Y = R ∧ X = S
  · rcases hYX with ⟨rfl, rfl⟩
    have hm : (⟨X, Y, u⟩ : CatMor C) = ⟨X, Y, uSR⟩ :=
      congrArg (CatMor.mk X Y) (Subsingleton.elim _ _)
    simp only [hm, Finsupp.single_eq_same, and_self, ↓reduceIte]
  · have hne : (⟨S, R, uSR⟩ : CatMor C) ≠ ⟨X, Y, u⟩ :=
      fun heq ↦ hYX ⟨(congrArg CatMor.tgt heq).symm, (congrArg CatMor.src heq).symm⟩
    simp only [Finsupp.single_eq_of_ne hne, hYX, ↓reduceIte]

/-- Under `algEquivPiMatrixOfLocallyTrivialGroupoid`, a basis morphism `u : X ⟶ Y` vanishes in
every component `q` distinct from `⟦X⟧`. -/
@[simp, grind =]
theorem algEquivPiMatrixOfLocallyTrivialGroupoid_single_of_ne [CommSemiring k] [Fintype C]
    [DecidableEq C] [Groupoid.{v} C] [IsLocallyTrivial C]
    [DecidableEq (Quotient (isIsomorphicSetoid C))]
    [∀ q : Quotient (isIsomorphicSetoid C),
      Fintype {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}]
    {X Y : C} (u : X ⟶ Y) (a : k) {q : Quotient (isIsomorphicSetoid C)}
    (hq : Quotient.mk (isIsomorphicSetoid C) X ≠ q) :
    algEquivPiMatrixOfLocallyTrivialGroupoid (single ⟨X, Y, u⟩ a) q = 0 := by
  ext ⟨R, hR⟩ ⟨S, hS⟩
  let uSR : S ⟶ R := locallyTrivialIsoHom S R (hS.trans hR.symm)
  change (single ⟨X, Y, u⟩ a).coeff ⟨S, R, uSR⟩ = 0
  rw [coeff_single]
  have hne : (⟨S, R, uSR⟩ : CatMor C) ≠ ⟨X, Y, u⟩ := fun heq ↦ by
    have hSX : Quotient.mk (isIsomorphicSetoid C) S = Quotient.mk (isIsomorphicSetoid C) X :=
      congrArg (Quotient.mk (isIsomorphicSetoid C)) (congrArg CatMor.src heq)
    exact hq (hSX.symm.trans hS)
  exact Finsupp.single_eq_of_ne hne

/-- For a connected finite locally trivial groupoid `C`, `CategoryAlgebra k C` is `k`-algebra
isomorphic to the single full matrix algebra `Matrix C C k`, mapping `single ⟨X, Y, u⟩ a` to
`Matrix.single Y X a` (row `Y`, column `X`). -/
def algEquivMatrixOfConnectedLocallyTrivialGroupoid [CommSemiring k] [Fintype C] [DecidableEq C]
    [Groupoid.{v} C] [IsConnected C] [IsLocallyTrivial C] :
    CategoryAlgebra k C ≃ₐ[k] Matrix C C k := by
  classical
  let X₀ : C := Classical.arbitrary C
  let q₀ : Quotient (isIsomorphicSetoid C) := Quotient.mk (isIsomorphicSetoid C) X₀
  have hconn : ∀ X : C, Quotient.mk (isIsomorphicSetoid C) X = q₀ := fun X ↦
    constant_of_preserves_morphisms (Quotient.mk (isIsomorphicSetoid C))
      (fun _ _ u ↦ Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.2 ⟨u⟩)) X X₀
  have hq : ∀ q : Quotient (isIsomorphicSetoid C), q = q₀ := Quotient.ind hconn
  let eSub : {X : C // Quotient.mk (isIsomorphicSetoid C) X = q₀} ≃ C :=
    { toFun := Subtype.val
      invFun := fun X ↦ ⟨X, hconn X⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : ∀ q : Quotient (isIsomorphicSetoid C),
      Fintype {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} := fun _ ↦ inferInstance
  let eConn :
      (∀ q : Quotient (isIsomorphicSetoid C),
        Matrix {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}
          {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} k) ≃ₐ[k] Matrix C C k :=
    { toFun := fun M ↦ Matrix.of fun Y X ↦ M q₀ ⟨Y, hconn Y⟩ ⟨X, hconn X⟩
      invFun := fun N _ ↦ Matrix.of fun Y X ↦ N Y.1 X.1
      left_inv := fun M ↦ by
        ext q ⟨Y, hY⟩ ⟨X, hX⟩
        cases hq q
        rfl
      right_inv := fun _ ↦ by ext Y X; rfl
      map_mul' := fun M₁ M₂ ↦ by
        ext Z X
        simp only [Matrix.of_apply, Matrix.mul_apply, Pi.mul_apply]
        exact Fintype.sum_equiv eSub _ _ fun _ ↦ rfl
      map_add' := fun _ _ ↦ by ext Y X; rfl
      commutes' := fun r ↦ by
        ext Y X
        simp [Pi.algebraMap_apply, Matrix.algebraMap_matrix_apply, Subtype.mk.injEq] }
  exact algEquivPiMatrixOfLocallyTrivialGroupoid.trans eConn

/-- Under `algEquivMatrixOfConnectedLocallyTrivialGroupoid`, a basis morphism `u : X ⟶ Y` maps
directly to `Matrix.single Y X a` (row `Y`, column `X`). -/
@[simp, grind =]
theorem algEquivMatrixOfConnectedLocallyTrivialGroupoid_single [CommSemiring k] [Fintype C]
    [DecidableEq C] [Groupoid.{v} C] [IsConnected C] [IsLocallyTrivial C]
    {X Y : C} (u : X ⟶ Y) (a : k) :
    algEquivMatrixOfConnectedLocallyTrivialGroupoid (single ⟨X, Y, u⟩ a) =
      Matrix.single Y X a := by
  have : ∀ A B : C, Subsingleton (A ⟶ B) := isLocallyTrivial_subsingleton_hom
  ext R S
  have hSR : Quotient.mk (isIsomorphicSetoid C) S = Quotient.mk (isIsomorphicSetoid C) R :=
    constant_of_preserves_morphisms (Quotient.mk (isIsomorphicSetoid C))
      (fun _ _ v ↦ Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.2 ⟨v⟩)) S R
  let uSR : S ⟶ R := locallyTrivialIsoHom S R hSR
  change (single ⟨X, Y, u⟩ a).coeff ⟨S, R, uSR⟩ = Matrix.single Y X a R S
  rw [coeff_single, Matrix.single_apply]
  by_cases hYX : Y = R ∧ X = S
  · rcases hYX with ⟨rfl, rfl⟩
    have hm : (⟨X, Y, u⟩ : CatMor C) = ⟨X, Y, uSR⟩ :=
      congrArg (CatMor.mk X Y) (Subsingleton.elim _ _)
    simp only [hm, Finsupp.single_eq_same, and_self, ↓reduceIte]
  · have hne : (⟨S, R, uSR⟩ : CatMor C) ≠ ⟨X, Y, u⟩ :=
      fun heq ↦ hYX ⟨(congrArg CatMor.tgt heq).symm, (congrArg CatMor.src heq).symm⟩
    simp only [Finsupp.single_eq_of_ne hne, hYX, ↓reduceIte]

/-- Over any field `k`, the category algebra `CategoryAlgebra k C` of a finite locally trivial
groupoid `C` is semisimple. -/
theorem isSemisimpleRing_of_locallyTrivial_groupoid {k : Type w} [Field k]
    {C : Type u} [Fintype C] [Groupoid.{v} C] [IsLocallyTrivial C] :
    IsSemisimpleRing (CategoryAlgebra k C) := by
  classical
  have : ∀ q : Quotient (isIsomorphicSetoid C),
      Fintype {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} := fun _ ↦ inferInstance
  let e : CategoryAlgebra k C ≃ₐ[k]
      ∀ q : Quotient (isIsomorphicSetoid C),
        Matrix {X : C // Quotient.mk (isIsomorphicSetoid C) X = q}
          {X : C // Quotient.mk (isIsomorphicSetoid C) X = q} k :=
    algEquivPiMatrixOfLocallyTrivialGroupoid
  exact (RingEquiv.isSemisimpleRing_iff e.toRingEquiv).2 inferInstance

end WedderburnArtin

end CategoryAlgebra

end CategoryTheory
