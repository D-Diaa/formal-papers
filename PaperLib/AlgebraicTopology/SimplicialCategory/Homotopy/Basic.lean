module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Topology.Homotopy.TopCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Enriched Functors, Standard Simplicial Enrichments, and Elementary Homotopies

This module develops the foundational constructions on simplicially enriched ordinary categories
(`CategoryTheory.SimplicialCategory`): the underlying ordinary functor of an enriched functor,
standard discrete and topological simplicial enrichments (`DiscreteEnriched` and
`TopCat.Simplicial`), elementary simplicial homotopies (`Homotopy`) with their whiskering and
horizontal composition calculus, and concrete homotopy characterizations on `DiscreteEnriched C`,
`SSet.{v}`, and `TopCat.{u}`.

## Main declarations

* `CategoryTheory.EnrichedFunctor.toFunctor`: the underlying ordinary functor `C ⥤ D` of an
  enriched functor `F : EnrichedFunctor V C D` between `V`-enriched ordinary categories, preserving
  identities and composition strictly (`toFunctor_id`, `toFunctor_comp`).
* `CategoryTheory.SimplicialCategory.DiscreteEnriched`: wrapper equipping any ordinary category `C`
  with the discrete simplicial enrichment `sHom X Y = (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y)`
  and canonical equivalence `DiscreteEnriched.equiv : DiscreteEnriched C ≌ C`.
* `TopCat.Simplicial.instSimplicialCategory`: scoped `SimplicialCategory TopCat.{u}` instance with
  `n`-simplices `C(X × Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), Y)`.
* `CategoryTheory.SimplicialCategory.Homotopy`: elementary simplicial homotopies (`1`-simplices in
  `sHom X Y` with `d₁ = f` and `d₀ = g`), bundled edge and `Δ[1]` equivalences (`edgeEquiv`,
  `stdSimplexEquiv`), whiskering and horizontal composition (`refl`, `ofEq`, `whiskerLeft`,
  `whiskerRight`, `hcomp`, `map`), and concrete equivalences on `DiscreteEnriched C`
  (`DiscreteEnriched.homotopyEquivEq`), `SSet.{v}` (`ssetHomotopyEquiv`), and `TopCat.{u}`
  (`TopCat.simplicialHomotopyEquiv`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial

/-! ### 1. Underlying ordinary functor of an enriched functor -/

namespace CategoryTheory.EnrichedFunctor

section EnrichedOrdinary

universe v' v₁ v₂ v₃ u' u₁ u₂ u₃

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
  {C : Type u₁} [Category.{v₁} C] [EnrichedOrdinaryCategory V C]
  {D : Type u₂} [Category.{v₂} D] [EnrichedOrdinaryCategory V D]

/-- The underlying ordinary functor `C ⥤ D` of an enriched functor `F : EnrichedFunctor V C D`
between `V`-enriched ordinary categories, acting on morphisms by postcomposing their `𝟙_ V`-shaped
representatives with `F.map`. -/
noncomputable def toFunctor (F : EnrichedFunctor V C D) : C ⥤ D where
  obj X := F.obj X
  map f := (eHomEquiv V).symm (eHomEquiv V f ≫ F.map _ _)
  map_id X := by rw [eHomEquiv_id, F.map_id, ← eHomEquiv_id, Equiv.symm_apply_apply]
  map_comp {X Y Z} f g := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp_assoc, F.map_comp,
      ← Category.assoc ((eHomEquiv V) f ⊗ₘ (eHomEquiv V) g), tensorHom_comp_tensorHom,
      eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `F.toFunctor` acts on objects as `F.obj`. -/
@[simp] lemma toFunctor_obj (F : EnrichedFunctor V C D) (X : C) : F.toFunctor.obj X = F.obj X := rfl

/-- Explicit formula for the action of `F.toFunctor` on morphisms. -/
lemma toFunctor_map_def (F : EnrichedFunctor V C D) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map f = (eHomEquiv V).symm (eHomEquiv V f ≫ F.map X Y) := rfl

/-- Under `eHomEquiv`, `F.toFunctor.map f` postcomposes `eHomEquiv V f` with `F.map X Y`. -/
@[simp]
lemma eHomEquiv_toFunctor_map (F : EnrichedFunctor V C D) {X Y : C} (f : X ⟶ Y) :
    eHomEquiv V (X := F.obj X) (Y := F.obj Y) (F.toFunctor.map f) = eHomEquiv V f ≫ F.map X Y :=
  Equiv.apply_symm_apply _ _

/-- The underlying ordinary functor of the identity enriched functor is the identity functor. -/
@[simp]
lemma toFunctor_id : (EnrichedFunctor.id V C).toFunctor = 𝟭 C :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (congrArg (eHomEquiv V).symm (Category.comp_id _)).trans <|
      ((eHomEquiv V).symm_apply_apply f).trans <|
        (Category.comp_id f).symm.trans (Category.id_comp _).symm

/-- Taking the underlying ordinary functor strictly preserves composition of enriched functors. -/
@[simp]
lemma toFunctor_comp {E : Type u₃} [Category.{v₃} E] [EnrichedOrdinaryCategory V E]
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E) :
    (F.comp V G).toFunctor = F.toFunctor ⋙ G.toFunctor :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦
    (congrArg (eHomEquiv V).symm (Category.assoc _ _ _).symm).trans <|
      (congrArg (fun u ↦ (eHomEquiv V).symm (u ≫ G.map (F.obj X) (F.obj Y)))
        ((eHomEquiv V).apply_symm_apply _).symm).trans <|
        (Category.comp_id ((F.toFunctor ⋙ G.toFunctor).map f)).symm.trans (Category.id_comp _).symm

end EnrichedOrdinary

section Simplicial

universe v u₁ u₂

variable {C : Type u₁} [Category.{v} C] [SimplicialCategory C]
  {D : Type u₂} [Category.{v} D] [SimplicialCategory D]

/-- Under `homEquiv'`, the underlying ordinary functor of a simplicially enriched functor acts on
morphisms by the `0`-simplex map of mapping simplicial sets. -/
@[simp]
lemma homEquiv'_toFunctor_map (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    SimplicialCategory.homEquiv' (F.obj X) (F.obj Y) (F.toFunctor.map f) =
      (F.map X Y).app (op ⦋0⦌) (SimplicialCategory.homEquiv' X Y f) :=
  congrArg (fun φ : 𝟙_ SSet.{v} ⟶ F.obj X ⟶[SSet.{v}] F.obj Y ↦ φ.app (op ⦋0⦌) PUnit.unit)
    (eHomEquiv_toFunctor_map F f)

end Simplicial

end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.SimplicialCategory

section HomEquivLemmas

universe v u

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `homEquiv' X Y f` evaluates `eHomEquiv SSet f` at the unique `0`-simplex of `𝟙_ SSet`. -/
private lemma homEquiv'_def {X Y : C} (f : X ⟶ Y) :
    homEquiv' X Y f = (eHomEquiv SSet.{v} f).app (op ⦋0⦌) PUnit.unit := rfl

/-- Under `homEquiv'`, the identity morphism corresponds to the `0`-simplex of `eId`. -/
@[simp]
lemma homEquiv'_id (X : C) :
    homEquiv' X X (𝟙 X) = (eId SSet.{v} X).app (op ⦋0⦌) PUnit.unit := by
  simp [homEquiv'_def]

/-- Under `homEquiv'`, composition in `C` corresponds to the `0`-simplex map of `sHomComp`. -/
lemma homEquiv'_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) = (sHomComp X Y Z).app (op ⦋0⦌) (homEquiv' X Y f, homEquiv' Y Z g) := by
  rw [homEquiv'_def, eHomEquiv_comp]; rfl

/-- Precomposition whiskering `eHomWhiskerRight` acts on `0`-simplices by precomposition. -/
@[simp]
lemma eHomWhiskerRight_app_zero {W X : C} (u : W ⟶ X) (Y : C) (f : X ⟶ Y) :
    (eHomWhiskerRight SSet.{v} u Y).app (op ⦋0⦌) (homEquiv' X Y f) = homEquiv' W Y (u ≫ f) := by
  rw [homEquiv'_comp]; rfl

/-- Postcomposition whiskering `eHomWhiskerLeft` acts on `0`-simplices by postcomposition. -/
@[simp]
lemma eHomWhiskerLeft_app_zero (X : C) {Y Z : C} (v : Y ⟶ Z) (f : X ⟶ Y) :
    (eHomWhiskerLeft SSet.{v} X v).app (op ⦋0⦌) (homEquiv' X Y f) = homEquiv' X Z (f ≫ v) := by
  rw [homEquiv'_comp]; rfl

end HomEquivLemmas

/-! ### 2. Discrete and standard-simplex topological simplicial categories -/

section DiscreteEnriched

universe v u

/-- Type wrapper equipping an ordinary category `C` with the discrete simplicial enrichment whose
mapping simplicial sets are constant at `X.as ⟶ Y.as`. -/
structure DiscreteEnriched (C : Type u) : Type u where
  /-- Wrap an object of `C` as an object of `DiscreteEnriched C`. -/
  of ::
  /-- The underlying object of `C`. -/
  as : C

namespace DiscreteEnriched

variable {C : Type u}

/-- Wrapping the underlying object `X.as` recovers `X`. -/
@[simp] lemma of_as (X : DiscreteEnriched C) : of X.as = X := rfl

/-- `DiscreteEnriched` preserves `Inhabited`. -/
instance [Inhabited C] : Inhabited (DiscreteEnriched C) := ⟨of default⟩

/-- `DiscreteEnriched` preserves `Nontrivial`. -/
instance [Nontrivial C] : Nontrivial (DiscreteEnriched C) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨of x, of y, fun h ↦ hxy (congrArg as h)⟩

section Category

variable {C : Type u} [Category.{v} C]

/-- The ordinary category structure on `DiscreteEnriched C` induced from `C`. -/
instance : Category.{v} (DiscreteEnriched C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g

/-- Forgetful functor `DiscreteEnriched C ⥤ C`. -/
def functor : DiscreteEnriched C ⥤ C := { obj X := X.as, map f := f }

/-- Inclusion functor `C ⥤ DiscreteEnriched C`. -/
def inverse : C ⥤ DiscreteEnriched C := { obj X := of X, map f := f }

/-- Object action of `DiscreteEnriched.functor`. -/
@[simp] lemma functor_obj (X : DiscreteEnriched C) : functor.obj X = X.as := rfl

/-- Morphism action of `DiscreteEnriched.functor`. -/
@[simp] lemma functor_map {X Y : DiscreteEnriched C} (f : X ⟶ Y) : functor.map f = f := rfl

/-- Object action of `DiscreteEnriched.inverse`. -/
@[simp] lemma inverse_obj (X : C) : inverse.obj X = of X := rfl

/-- Morphism action of `DiscreteEnriched.inverse`. -/
@[simp] lemma inverse_map {X Y : C} (f : X ⟶ Y) : inverse.map f = f := rfl

/-- Canonical equivalence of categories between `DiscreteEnriched C` and `C`. -/
def equiv : DiscreteEnriched C ≌ C where
  functor := functor
  inverse := inverse
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Forward functor of `DiscreteEnriched.equiv`. -/
@[simp] lemma equiv_functor : (equiv (C := C)).functor = functor := rfl

/-- Inverse functor of `DiscreteEnriched.equiv`. -/
@[simp] lemma equiv_inverse : (equiv (C := C)).inverse = inverse := rfl

/-- The discrete simplicial enrichment on `DiscreteEnriched C`, with `sHom X Y` given by the
constant simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj (X.as ⟶ Y.as)`. -/
noncomputable instance : SimplicialCategory (DiscreteEnriched C) where
  Hom X Y := (Functor.const SimplexCategoryᵒᵖ).obj (X.as ⟶ Y.as)
  id X := (SSet.unitHomEquiv ((Functor.const SimplexCategoryᵒᵖ).obj (X.as ⟶ X.as))).symm (𝟙 X.as)
  comp X Y Z := { app _ := ↾fun fg : (X.as ⟶ Y.as) × (Y.as ⟶ Z.as) ↦ fg.1 ≫ fg.2 }
  id_comp X Y := by ext Δ f; exact Category.id_comp f
  comp_id X Y := by ext Δ f; exact Category.comp_id f
  assoc W X Y Z := by ext Δ x; exact Category.assoc x.1 x.2.1 x.2.2
  homEquiv {X Y} := (SSet.unitHomEquiv ((Functor.const SimplexCategoryᵒᵖ).obj (X.as ⟶ Y.as))).symm
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := by ext Δ ⟨⟩; rfl

/-- Explicit constant-functor formula for `sHom X Y` in `DiscreteEnriched C`. -/
lemma sHom_def (X Y : DiscreteEnriched C) :
    sHom X Y = (Functor.const SimplexCategoryᵒᵖ).obj (X.as ⟶ Y.as) := rfl

/-- Levelwise simplex type of `sHom X Y` in `DiscreteEnriched C`. -/
lemma sHom_obj (X Y : DiscreteEnriched C) (n : SimplexCategoryᵒᵖ) :
    (sHom X Y).obj n = (X.as ⟶ Y.as) := rfl

/-- Simplicial structure maps on `sHom X Y` in `DiscreteEnriched C` are the identity. -/
@[simp] lemma sHom_map_apply (X Y : DiscreteEnriched C) {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (f : (sHom X Y).obj m) : (sHom X Y).map φ f = f := rfl

/-- Face maps on `sHom X Y` in `DiscreteEnriched C` are the identity. -/
@[simp] lemma sHom_δ_apply (X Y : DiscreteEnriched C) {n : ℕ} (i : Fin (n + 2))
    (f : sHom X Y _⦋n + 1⦌) : (sHom X Y).δ i f = f := rfl

/-- Degeneracy maps on `sHom X Y` in `DiscreteEnriched C` are the identity. -/
@[simp] lemma sHom_σ_apply (X Y : DiscreteEnriched C) {n : ℕ} (i : Fin (n + 1))
    (f : sHom X Y _⦋n⦌) : (sHom X Y).σ i f = f := rfl

/-- Enriched composition on `DiscreteEnriched C` acts levelwise by composition in `C`. -/
@[simp] lemma sHomComp_app_apply (X Y Z : DiscreteEnriched C) (n : SimplexCategoryᵒᵖ)
    (fg : (sHom X Y ⊗ sHom Y Z).obj n) :
    dsimp% (sHomComp X Y Z).app n fg = (fg.1 ≫ fg.2 : X.as ⟶ Z.as) := rfl

/-- On `DiscreteEnriched C`, `homEquiv'` is the identity map on morphisms. -/
@[simp] lemma homEquiv'_apply (X Y : DiscreteEnriched C) (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv (sHom X Y)).apply_symm_apply f

/-- On `DiscreteEnriched C`, `(homEquiv' X Y).symm` is the identity map on `0`-simplices. -/
@[simp] lemma homEquiv'_symm_apply (X Y : DiscreteEnriched C) (f : sHom X Y _⦋0⦌) :
    (homEquiv' X Y).symm f = f :=
  (homEquiv' X Y).injective ((Equiv.apply_symm_apply _ f).trans (homEquiv'_apply X Y f).symm)

end Category

end DiscreteEnriched

end DiscreteEnriched

end CategoryTheory.SimplicialCategory

namespace TopCat.Simplicial

universe u

open CategoryTheory SimplicialCategory Convexity

/-- Bijection between morphisms `X ⟶ Y` in `TopCat.{u}` and continuous maps
`C(X × StdSimplex ℝ (Fin 1), Y)` out of the product with the unique `0`-simplex. -/
noncomputable def homZeroEquiv (X Y : TopCat.{u}) :
    (X ⟶ Y) ≃ C(X × StdSimplex ℝ (Fin (⦋0⦌.len + 1)), Y) where
  toFun f := f.hom.comp ContinuousMap.fst
  invFun g := TopCat.ofHom
    (g.comp (ContinuousMap.prodMk (.id X) (ContinuousMap.const X default)))
  left_inv f := by ext x; rfl
  right_inv g := by ext ⟨x, w⟩; obtain rfl : w = default := Subsingleton.elim w default; rfl

/-- Evaluation formula for `homZeroEquiv X Y f`. -/
@[simp] lemma homZeroEquiv_apply (X Y : TopCat.{u}) (f : X ⟶ Y)
    (p : X × StdSimplex ℝ (Fin (⦋0⦌.len + 1))) : homZeroEquiv X Y f p = f p.1 := rfl

/-- Evaluation formula for `(homZeroEquiv X Y).symm g`. -/
@[simp] lemma homZeroEquiv_symm_apply (X Y : TopCat.{u})
    (g : C(X × StdSimplex ℝ (Fin (⦋0⦌.len + 1)), Y)) (x : X) :
    (homZeroEquiv X Y).symm g x = g (x, default) := rfl

/-- Mapping simplicial set between topological spaces `X` and `Y`, with `n`-simplices
`C(X × StdSimplex ℝ (Fin (n.unop.len + 1)), Y)`. -/
noncomputable def sHomObj (X Y : TopCat.{u}) : SSet.{u} where
  obj n := C(X × StdSimplex ℝ (Fin (n.unop.len + 1)), Y)
  map f := ↾fun g ↦ g.comp
    (ContinuousMap.prodMap (.id X) ⟨StdSimplex.map f.unop, StdSimplex.continuous_map ℝ _⟩)
  map_id _ := by ext g ⟨x, w⟩; exact congrArg (fun z ↦ g (x, z)) (StdSimplex.map_id w)
  map_comp φ ψ := by ext g ⟨x, w⟩; exact congrArg (fun z ↦ g (x, z)) (w.map_comp ψ.unop φ.unop)

/-- Standard-simplex enrichment making `TopCat.{u}` a simplicial category, scoped under
`TopCat.Simplicial`. -/
noncomputable scoped instance instSimplicialCategory : SimplicialCategory TopCat.{u} where
  Hom := sHomObj
  id _ := { app _ := ↾fun _ ↦ ContinuousMap.fst }
  comp _ _ _ := { app _ := ↾fun fg ↦ fg.2.comp (ContinuousMap.prodMk fg.1 ContinuousMap.snd) }
  id_comp _ _ := by ext; rfl
  comp_id _ _ := by ext; rfl
  assoc _ _ _ _ := by ext; rfl
  homEquiv {X Y} := (homZeroEquiv X Y).trans (SSet.unitHomEquiv (sHomObj X Y)).symm
  homEquiv_id X := (SSet.unitHomEquiv (sHomObj X X)).injective (ContinuousMap.ext fun _ ↦ rfl)
  homEquiv_comp _ _ := (SSet.unitHomEquiv (sHomObj _ _)).injective (ContinuousMap.ext fun _ ↦ rfl)

/-- Simplices of `X ⟶[SSet.{u}] Y` coerce to continuous functions on
`X × StdSimplex ℝ (Fin (n.unop.len + 1))`. -/
scoped instance instFunLikeSHomObj (X Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    FunLike ((X ⟶[SSet.{u}] Y).obj n) (X × StdSimplex ℝ (Fin (n.unop.len + 1))) Y :=
  inferInstanceAs (FunLike C(X × StdSimplex ℝ (Fin (n.unop.len + 1)), Y) _ Y)

/-- Definitional identification of `sHom X Y` with `sHomObj X Y` in `TopCat.Simplicial`. -/
lemma sHom_def (X Y : TopCat.{u}) : sHom X Y = sHomObj X Y := rfl

/-- Levelwise simplex type of `sHomObj X Y`. -/
@[simp] lemma sHomObj_obj (X Y : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (sHomObj X Y).obj n = C(X × StdSimplex ℝ (Fin (n.unop.len + 1)), Y) := rfl

/-- Action of simplicial operators on `sHom X Y` in `TopCat.Simplicial`. -/
@[simp] lemma sHom_map_apply (X Y : TopCat.{u}) {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (g : (sHom X Y).obj m) (x : X) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((sHom X Y).map φ g) (x, w) = g (x, StdSimplex.map φ.unop w) := rfl

/-- Action of face maps on `sHom X Y` in `TopCat.Simplicial`. -/
@[simp] lemma sHom_δ_apply (X Y : TopCat.{u}) {n : ℕ} (i : Fin (n + 2))
    (g : sHom X Y _⦋n + 1⦌) (x : X) (w : StdSimplex ℝ (Fin (n + 1))) :
    ((sHom X Y).δ i g) (x, w) = g (x, StdSimplex.map i.succAbove w) := rfl

/-- Action of degeneracy maps on `sHom X Y` in `TopCat.Simplicial`. -/
@[simp] lemma sHom_σ_apply (X Y : TopCat.{u}) {n : ℕ} (i : Fin (n + 1))
    (g : sHom X Y _⦋n⦌) (x : X) (w : StdSimplex ℝ (Fin (n + 2))) :
    ((sHom X Y).σ i g) (x, w) = g (x, StdSimplex.map i.predAbove w) := rfl

/-- Evaluation formula for the enriched identity `eId SSet X` in `TopCat.Simplicial`. -/
@[simp] lemma eId_app_apply (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) (u : (𝟙_ SSet.{u}).obj n)
    (x : X) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    dsimp% ((eId SSet.{u} X).app n u) (x, w) = x := rfl

/-- Evaluation formula for enriched composition `sHomComp X Y Z` in `TopCat.Simplicial`. -/
@[simp] lemma sHomComp_app_apply (X Y Z : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (fg : (sHom X Y ⊗ sHom Y Z).obj n) (x : X) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    dsimp% ((sHomComp X Y Z).app n fg) (x, w) = fg.2 (fg.1 (x, w), w) := rfl

/-- Evaluation formula for `homEquiv' X Y f` in `TopCat.Simplicial`. -/
@[simp] lemma homEquiv'_apply (X Y : TopCat.{u}) (f : X ⟶ Y) (x : X)
    (w : StdSimplex ℝ (Fin (⦋0⦌.len + 1))) : (homEquiv' X Y f) (x, w) = f x :=
  DFunLike.congr_fun ((SSet.unitHomEquiv (sHom X Y)).apply_symm_apply (homZeroEquiv X Y f)) (x, w)

/-- Evaluation formula for `(homEquiv' X Y).symm g` in `TopCat.Simplicial`. -/
@[simp] lemma homEquiv'_symm_apply (X Y : TopCat.{u}) (g : sHom X Y _⦋0⦌) (x : X) :
    ((homEquiv' X Y).symm g) x = g (x, default) :=
  DFunLike.congr_fun
    (congrArg Hom.hom (congrArg (homZeroEquiv X Y).symm
      ((SSet.unitHomEquiv (sHomObj X Y)).apply_symm_apply g))) x

end TopCat.Simplicial

/-! ### 3. Elementary simplicial homotopies -/

namespace CategoryTheory.SimplicialCategory

section Homotopy

universe v u u'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- An elementary simplicial homotopy from `f` to `g` in a simplicial category `C`: an edge
(`1`-simplex) in `sHom X Y` from `homEquiv' X Y f` (`d₁`, vertex `0`) to `homEquiv' X Y g`
(`d₀`, vertex `1`). -/
abbrev Homotopy {X Y : C} (f g : X ⟶ Y) : Type v :=
  (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g)

namespace Homotopy

/-- The `1`-st face (`d₁`, source vertex `0`) of an elementary simplicial homotopy is `f`. -/
lemma δ_one {X Y : C} {f g : X ⟶ Y} (H : Homotopy f g) :
    (sHom X Y).δ 1 H.edge = homEquiv' X Y f := H.src_eq

/-- The `0`-th face (`d₀`, target vertex `1`) of an elementary simplicial homotopy is `g`. -/
lemma δ_zero {X Y : C} {f g : X ⟶ Y} (H : Homotopy f g) :
    (sHom X Y).δ 0 H.edge = homEquiv' X Y g := H.tgt_eq

section Calculus

variable {W X Y Z : C}

/-- Equivalence between elementary simplicial homotopies `Homotopy f g` and simplicial edges of
`sHom X Y` from `homEquiv' X Y f` to `homEquiv' X Y g`. -/
def edgeEquiv (f g : X ⟶ Y) :
    Homotopy f g ≃ (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g) :=
  Equiv.refl _

/-- The underlying edge of `edgeEquiv f g H` is `H.edge`. -/
@[simp]
lemma edgeEquiv_apply_edge (f g : X ⟶ Y) (H : Homotopy f g) : (edgeEquiv f g H).edge = H.edge := rfl

/-- The underlying edge of `(edgeEquiv f g).symm e` is `e.edge`. -/
@[simp] lemma edgeEquiv_symm_apply_edge (f g : X ⟶ Y)
    (e : (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    ((edgeEquiv f g).symm e).edge = e.edge := rfl

/-- Equivalence between elementary simplicial homotopies `Homotopy f g` and morphisms
`Δ[1] ⟶ sHom X Y` restricting along `δ 1` and `δ 0` to `f` and `g`. -/
def stdSimplexEquiv (f g : X ⟶ Y) :
    Homotopy f g ≃
      { φ : (Δ[1] : SSet.{v}) ⟶ sHom X Y //
        SSet.stdSimplex.δ 1 ≫ φ = SSet.const (homEquiv' X Y f) ∧
          SSet.stdSimplex.δ 0 ≫ φ = SSet.const (homEquiv' X Y g) } where
  toFun H := ⟨SSet.yonedaEquiv.symm H.edge,
    by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, H.δ_one, SSet.yonedaEquiv_symm_zero],
    by rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, H.δ_zero, SSet.yonedaEquiv_symm_zero]⟩
  invFun φ := SSet.Edge.mk (SSet.yonedaEquiv φ.1)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, φ.2.1, SSet.yonedaEquiv_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, φ.2.2, SSet.yonedaEquiv_const])
  left_inv _ := SSet.Edge.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- Underlying morphism `Δ[1] ⟶ sHom X Y` of `stdSimplexEquiv f g H`. -/
@[simp] lemma stdSimplexEquiv_apply_coe (f g : X ⟶ Y) (H : Homotopy f g) :
    (stdSimplexEquiv f g H).1 = SSet.yonedaEquiv.symm H.edge := rfl

/-- Underlying `1`-simplex of `(stdSimplexEquiv f g).symm φ`. -/
@[simp] lemma stdSimplexEquiv_symm_apply_edge (f g : X ⟶ Y)
    (φ : { φ : (Δ[1] : SSet.{v}) ⟶ sHom X Y //
      SSet.stdSimplex.δ 1 ≫ φ = SSet.const (homEquiv' X Y f) ∧
        SSet.stdSimplex.δ 0 ≫ φ = SSet.const (homEquiv' X Y g) }) :
    ((stdSimplexEquiv f g).symm φ).edge = SSet.yonedaEquiv φ.1 := rfl

/-- Reflexive homotopy of `f : X ⟶ Y`, given by the degenerate `1`-simplex `σ 0` on `f`. -/
def refl (f : X ⟶ Y) : Homotopy f f := SSet.Edge.id (homEquiv' X Y f)

/-- Underlying `1`-simplex of the reflexive homotopy `refl f`. -/
@[simp] lemma refl_edge (f : X ⟶ Y) : (refl f).edge = (sHom X Y).σ 0 (homEquiv' X Y f) := rfl

/-- Self-homotopies are inhabited by the reflexive homotopy `refl f`. -/
instance (f : X ⟶ Y) : Inhabited (Homotopy f f) := ⟨refl f⟩

/-- Elementary simplicial homotopy induced by an equality of morphisms `f = g`. -/
def ofEq {f g : X ⟶ Y} (h : f = g) : Homotopy f g :=
  SSet.Edge.mk ((sHom X Y).σ 0 (homEquiv' X Y f))
    ((sHom X Y).δ_comp_σ_succ_apply 0 (homEquiv' X Y f))
    (h ▸ (sHom X Y).δ_comp_σ_self_apply 0 (homEquiv' X Y f))

/-- Underlying `1`-simplex of `ofEq h`. -/
@[simp] lemma ofEq_edge {f g : X ⟶ Y} (h : f = g) :
    (ofEq h).edge = (sHom X Y).σ 0 (homEquiv' X Y f) := rfl

/-- `ofEq rfl` coincides with the reflexive homotopy `refl f`. -/
@[simp] lemma ofEq_rfl (f : X ⟶ Y) : ofEq (rfl : f = f) = refl f := SSet.Edge.ext rfl

/-- Precomposition of an elementary simplicial homotopy `H : Homotopy f g` with `u : W ⟶ X`. -/
noncomputable def whiskerLeft (u : W ⟶ X) {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (u ≫ f) (u ≫ g) :=
  SSet.Edge.mk ((eHomWhiskerRight SSet.{v} u Y).app (op ⦋1⦌) H.edge)
    (by rw [← SSet.δ_naturality_apply, H.δ_one, eHomWhiskerRight_app_zero])
    (by rw [← SSet.δ_naturality_apply, H.δ_zero, eHomWhiskerRight_app_zero])

/-- Underlying `1`-simplex of `H.whiskerLeft u`. -/
@[simp] lemma whiskerLeft_edge (u : W ⟶ X) {f g : X ⟶ Y} (H : Homotopy f g) :
    (H.whiskerLeft u).edge = (eHomWhiskerRight SSet.{v} u Y).app (op ⦋1⦌) H.edge := rfl

/-- Left whiskering a reflexive homotopy produces the reflexive homotopy of the composite. -/
@[simp] lemma whiskerLeft_refl (u : W ⟶ X) (f : X ⟶ Y) :
    (refl f).whiskerLeft u = refl (u ≫ f) := SSet.Edge.ext (by simp [SSet.σ_naturality_apply])

/-- Postcomposition of an elementary simplicial homotopy `H : Homotopy f g` with `v : Y ⟶ Z`. -/
noncomputable def whiskerRight {f g : X ⟶ Y} (H : Homotopy f g) (v : Y ⟶ Z) :
    Homotopy (f ≫ v) (g ≫ v) :=
  SSet.Edge.mk ((eHomWhiskerLeft SSet.{v} X v).app (op ⦋1⦌) H.edge)
    (by rw [← SSet.δ_naturality_apply, H.δ_one, eHomWhiskerLeft_app_zero])
    (by rw [← SSet.δ_naturality_apply, H.δ_zero, eHomWhiskerLeft_app_zero])

/-- Underlying `1`-simplex of `H.whiskerRight v`. -/
@[simp] lemma whiskerRight_edge {f g : X ⟶ Y} (H : Homotopy f g) (v : Y ⟶ Z) :
    (H.whiskerRight v).edge = (eHomWhiskerLeft SSet.{v} X v).app (op ⦋1⦌) H.edge := rfl

/-- Right whiskering a reflexive homotopy produces the reflexive homotopy of the composite. -/
@[simp] lemma refl_whiskerRight (f : X ⟶ Y) (v : Y ⟶ Z) :
    (refl f).whiskerRight v = refl (f ≫ v) := SSet.Edge.ext (by simp [SSet.σ_naturality_apply])

/-- Horizontal composition of elementary simplicial homotopies `H₁ : Homotopy f₁ g₁` and
`H₂ : Homotopy f₂ g₂` via `sHomComp`. -/
noncomputable def hcomp {f₁ g₁ : X ⟶ Y} {f₂ g₂ : Y ⟶ Z}
    (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂) : Homotopy (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  SSet.Edge.mk ((sHomComp X Y Z).app (op ⦋1⦌) (H₁.edge, H₂.edge))
    ((SSet.δ_naturality_apply (sHomComp X Y Z) 1 (H₁.edge, H₂.edge)).symm.trans <| by
      rw [homEquiv'_comp]
      exact congrArg ((sHomComp X Y Z).app (op ⦋0⦌)) (Prod.ext H₁.δ_one H₂.δ_one))
    ((SSet.δ_naturality_apply (sHomComp X Y Z) 0 (H₁.edge, H₂.edge)).symm.trans <| by
      rw [homEquiv'_comp]
      exact congrArg ((sHomComp X Y Z).app (op ⦋0⦌)) (Prod.ext H₁.δ_zero H₂.δ_zero))

/-- Underlying `1`-simplex of the horizontal composite `H₁.hcomp H₂`. -/
@[simp] lemma hcomp_edge {f₁ g₁ : X ⟶ Y} {f₂ g₂ : Y ⟶ Z}
    (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂) :
    (H₁.hcomp H₂).edge = (sHomComp X Y Z).app (op ⦋1⦌) (H₁.edge, H₂.edge) := rfl

/-- Horizontal composition of reflexive homotopies is the reflexive homotopy of the composite. -/
@[simp] lemma refl_hcomp_refl (f : X ⟶ Y) (g : Y ⟶ Z) : (refl f).hcomp (refl g) = refl (f ≫ g) := by
  apply SSet.Edge.ext
  rw [hcomp_edge, refl_edge, refl_edge, refl_edge, homEquiv'_comp]
  exact SSet.σ_naturality_apply (sHomComp X Y Z) 0 (homEquiv' X Y f, homEquiv' Y Z g)

/-- Action of a simplicially enriched functor `F : EnrichedFunctor SSet.{v} C D` on an elementary
simplicial homotopy `H : Homotopy f g`. -/
noncomputable def map {D : Type u'} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (F.toFunctor.map f) (F.toFunctor.map g) :=
  SSet.Edge.mk ((F.map X Y).app (op ⦋1⦌) H.edge)
    ((SSet.δ_naturality_apply (F.map X Y) 1 H.edge).symm.trans <|
      (congrArg ((F.map X Y).app (op ⦋0⦌)) H.δ_one).trans
        (EnrichedFunctor.homEquiv'_toFunctor_map F f).symm)
    ((SSet.δ_naturality_apply (F.map X Y) 0 H.edge).symm.trans <|
      (congrArg ((F.map X Y).app (op ⦋0⦌)) H.δ_zero).trans
        (EnrichedFunctor.homEquiv'_toFunctor_map F g).symm)

/-- Underlying `1`-simplex of `H.map F`. -/
@[simp] lemma map_edge {D : Type u'} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {f g : X ⟶ Y} (H : Homotopy f g) :
    (H.map F).edge = (F.map X Y).app (op ⦋1⦌) H.edge := rfl

/-- Simplicially enriched functors send reflexive homotopies to reflexive homotopies. -/
@[simp] lemma map_refl {D : Type u'} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) (f : X ⟶ Y) :
    (refl f).map F = refl (F.toFunctor.map f) :=
  SSet.Edge.ext <| (SSet.σ_naturality_apply (F.map X Y) 0 (homEquiv' X Y f)).trans <|
    congrArg ((sHom (F.obj X) (F.obj Y)).σ 0) (EnrichedFunctor.homEquiv'_toFunctor_map F f).symm

end Calculus

end Homotopy

end Homotopy

/-! ### Concrete homotopy equivalences on `DiscreteEnriched C`, `SSet.{v}`, and `TopCat.{u}` -/

namespace DiscreteEnriched

universe v u

variable {C : Type u} [Category.{v} C] {X Y : DiscreteEnriched C}

/-- In a discretely enriched category, elementary simplicial homotopies between `f` and `g` are in
canonical bijection with `PLift (f = g)`. -/
noncomputable def homotopyEquivEq (f g : X ⟶ Y) : Homotopy f g ≃ PLift (f = g) where
  toFun H := ⟨by
    have h₁ : H.edge = f :=
      (sHom_δ_apply X Y 1 H.edge).symm.trans (H.δ_one.trans (homEquiv'_apply X Y f))
    have h₀ : H.edge = g :=
      (sHom_δ_apply X Y 0 H.edge).symm.trans (H.δ_zero.trans (homEquiv'_apply X Y g))
    exact h₁.symm.trans h₀⟩
  invFun h := Homotopy.ofEq h.down
  left_inv H := SSet.Edge.ext <| by
    have h₁ : H.edge = f :=
      (sHom_δ_apply X Y 1 H.edge).symm.trans (H.δ_one.trans (homEquiv'_apply X Y f))
    exact (Homotopy.ofEq_edge _).trans
      ((sHom_σ_apply X Y 0 _).trans ((homEquiv'_apply X Y f).trans h₁.symm))
  right_inv _ := Subsingleton.elim _ _

/-- Inverse direction of `DiscreteEnriched.homotopyEquivEq`. -/
@[simp] lemma homotopyEquivEq_symm_apply (f g : X ⟶ Y) (h : PLift (f = g)) :
    (homotopyEquivEq f g).symm h = Homotopy.ofEq h.down := rfl

/-- In `DiscreteEnriched C`, an elementary simplicial homotopy exists if and only if `f = g`. -/
@[simp] lemma nonempty_homotopy_iff (f g : X ⟶ Y) : Nonempty (Homotopy f g) ↔ f = g :=
  (homotopyEquivEq f g).nonempty_congr.trans ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

end DiscreteEnriched

section SSetHomotopy

universe v

open MonoidalClosed CartesianMonoidalCategory

/-- On `SSet.{v}`, `homEquiv'` agrees with `(SSet.ihomObj₀Equiv K L).symm`. -/
lemma homEquiv'_sset_eq {K L : SSet.{v}} (f : K ⟶ L) :
    homEquiv' K L f = (SSet.ihomObj₀Equiv K L).symm f := by
  let v : ((ihom K).obj L) _⦋0⦌ := homEquiv' K L f
  apply (SSet.ihomObj₀Equiv K L).injective
  rw [Equiv.apply_symm_apply]; change SSet.ihomObj₀Equiv K L v = f
  rw [SSet.ihomObj₀Equiv_apply]; ext ⟨n⟩ x; rfl

/-- Equivalence between elementary simplicial homotopies in the simplicial category `SSet.{v}` and
cylinder homotopies `SSet.Homotopy f g`. -/
noncomputable def ssetHomotopyEquiv {K L : SSet.{v}} (f g : K ⟶ L) :
    Homotopy f g ≃ SSet.Homotopy f g :=
  (Equiv.mk
    (fun e ↦ e.ofEq (homEquiv'_sset_eq f) (homEquiv'_sset_eq g))
    (fun e ↦ e.ofEq (homEquiv'_sset_eq f).symm (homEquiv'_sset_eq g).symm)
    (fun _ ↦ SSet.Edge.ext rfl) (fun _ ↦ SSet.Edge.ext rfl)).trans (SSet.ihomEdgeEquiv f g)

/-- Cylinder morphism of `ssetHomotopyEquiv f g H`. -/
@[simp] lemma ssetHomotopyEquiv_apply_h {K L : SSet.{v}} (f g : K ⟶ L) (H : Homotopy f g) :
    (ssetHomotopyEquiv f g H).h = uncurry (SSet.yonedaEquiv.symm H.edge) :=
  SSet.ihomEdgeEquiv_apply_h f g _

/-- Underlying `1`-simplex of `(ssetHomotopyEquiv f g).symm H`. -/
@[simp] lemma ssetHomotopyEquiv_symm_apply_edge {K L : SSet.{v}} (f g : K ⟶ L)
    (H : SSet.Homotopy f g) :
    ((ssetHomotopyEquiv f g).symm H).edge = SSet.yonedaEquiv (curry H.h) :=
  SSet.ihomEdgeEquiv_symm_apply_edge f g H

/-- Existence of an elementary simplicial homotopy in `SSet.{v}` is equivalent to existence of a
cylinder homotopy `SSet.Homotopy f g`. -/
lemma nonempty_ssetHomotopy_iff {K L : SSet.{v}} (f g : K ⟶ L) :
    Nonempty (Homotopy f g) ↔ Nonempty (SSet.Homotopy f g) :=
  (ssetHomotopyEquiv f g).nonempty_congr

end SSetHomotopy

end CategoryTheory.SimplicialCategory

namespace TopCat

universe u

open CategoryTheory SimplicialCategory Convexity
open scoped TopCat.Simplicial

/-- Equivalence between elementary simplicial homotopies in `TopCat.{u}` (with the standard-simplex
enrichment `TopCat.Simplicial`) and ordinary topological homotopies `TopCat.Homotopy f g`, induced
by `Convexity.StdSimplex.homeomorphI : StdSimplex ℝ (Fin 2) ≃ₜ unitInterval`. -/
noncomputable def simplicialHomotopyEquiv {X Y : TopCat.{u}} (f g : X ⟶ Y) :
    SimplicialCategory.Homotopy f g ≃ TopCat.Homotopy f g where
  toFun H :=
    { toContinuousMap := H.edge.comp
        (ContinuousMap.prodMk ContinuousMap.snd
          ((StdSimplex.homeomorphI.symm : C(unitInterval, StdSimplex ℝ (Fin 2))).comp
            ContinuousMap.fst))
      map_zero_left x := by
        have h₁ := DFunLike.congr_fun H.δ_one (x, StdSimplex.single 0)
        rw [Simplicial.sHom_δ_apply, Simplicial.homEquiv'_apply, StdSimplex.map_single] at h₁
        change H.edge (x, StdSimplex.homeomorphI.symm 0) = f x
        rwa [StdSimplex.homeomorphI_symm_zero]
      map_one_left x := by
        have h₀ := DFunLike.congr_fun H.δ_zero (x, StdSimplex.single 0)
        rw [Simplicial.sHom_δ_apply, Simplicial.homEquiv'_apply, StdSimplex.map_single] at h₀
        change H.edge (x, StdSimplex.homeomorphI.symm 1) = g x
        rwa [StdSimplex.homeomorphI_symm_one] }
  invFun F :=
    let e : sHom X Y _⦋1⦌ := F.toContinuousMap.comp
      (ContinuousMap.prodMk
        ((StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), unitInterval)).comp ContinuousMap.snd)
        ContinuousMap.fst)
    SSet.Edge.mk e
      (DFunLike.ext _ _ fun ⟨x, (w : StdSimplex ℝ (Fin 1))⟩ ↦ by
        rw [Simplicial.sHom_δ_apply, Simplicial.homEquiv'_apply]
        change F (StdSimplex.homeomorphI (StdSimplex.map (Fin.succAbove 1) w), x) = f x; simp)
      (DFunLike.ext _ _ fun ⟨x, (w : StdSimplex ℝ (Fin 1))⟩ ↦ by
        rw [Simplicial.sHom_δ_apply, Simplicial.homEquiv'_apply]
        change F (StdSimplex.homeomorphI (StdSimplex.map (Fin.succAbove 0) w), x) = g x
        rw [StdSimplex.homeomorphI_map_succAbove_zero]; exact F.apply_one x)
  left_inv H := SSet.Edge.ext <| DFunLike.ext _ _ fun ⟨x, w⟩ ↦
    congrArg (fun z ↦ H.edge (x, z)) (StdSimplex.homeomorphI.symm_apply_apply w)
  right_inv F := by
    ext ⟨t, x⟩; exact congrArg (fun s ↦ F (s, x)) (StdSimplex.homeomorphI.apply_symm_apply t)

/-- Evaluation formula for the topological homotopy `simplicialHomotopyEquiv f g H`. -/
@[simp] lemma simplicialHomotopyEquiv_apply {X Y : TopCat.{u}} (f g : X ⟶ Y)
    (H : SimplicialCategory.Homotopy f g) (t : unitInterval) (x : X) :
    simplicialHomotopyEquiv f g H (t, x) = H.edge (x, StdSimplex.homeomorphI.symm t) := rfl

/-- Evaluation formula for the underlying `1`-simplex of `(simplicialHomotopyEquiv f g).symm F`. -/
@[simp] lemma simplicialHomotopyEquiv_symm_apply_edge_apply {X Y : TopCat.{u}} (f g : X ⟶ Y)
    (F : TopCat.Homotopy f g) (x : X) (w : StdSimplex ℝ (Fin 2)) :
    ((simplicialHomotopyEquiv f g).symm F).edge (x, w) = F (StdSimplex.homeomorphI w, x) := rfl

/-- Existence of an elementary simplicial homotopy in `TopCat.{u}` is equivalent to
`ContinuousMap.Homotopic f.hom g.hom`. -/
lemma nonempty_simplicialHomotopy_iff {X Y : TopCat.{u}} (f g : X ⟶ Y) :
    Nonempty (SimplicialCategory.Homotopy f g) ↔ ContinuousMap.Homotopic f.hom g.hom :=
  (simplicialHomotopyEquiv f g).nonempty_congr

end TopCat
