module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.EnrichedPresentable
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Quotient

/-!
# Fixed-Object Simplicially Enriched Categories `FixedObjCat O`

This module defines the category `CategoryTheory.EnrichedCat.FixedObjCat O` of `SSet`-enriched
categories with a fixed object type `O : Type u` and identity-on-objects enriched functors,
together with:

- Completeness (`HasLimitsOfSize.{u, u}`) and cocompleteness (`HasColimitsOfSize.{u, u}` via
  levelwise quotient path categories);
- Hom-wise computation of filtered colimits
  (`PreservesFilteredColimitsOfSize.{u, u} (evalHom O x y)`);
- Free single-arrow categories `freeArrowCatFunctor O x y ⊣ evalHom O x y`, lifting
  characterization `hasLiftingProperty_freeArrow_iff`, and finite presentability
  `isCardinalPresentable_freeArrowCat`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  MorphismProperty

universe u

/-! ### 3. Fixed-Object Simplicially Enriched Categories `FixedObjCat O` -/

namespace CategoryTheory.EnrichedCat

/-- Simplicially enriched categories with a fixed object type `O : Type u`. -/
structure FixedObjCat (O : Type u) where
  /-- The underlying `SSet`-enriched category structure on `O`. -/
  str : EnrichedCategory SSet.{u} O

namespace FixedObjCat

/-- Hom-space `(x ⟶ y)` in `C : FixedObjCat O`. -/
abbrev Hom {O : Type u} (C : FixedObjCat O) (x y : O) : SSet.{u} :=
  C.str.Hom x y

/-- Identity morphism `𝟙_ SSet ⟶ C.Hom x x`. -/
abbrev idHom {O : Type u} (C : FixedObjCat O) (x : O) : 𝟙_ SSet.{u} ⟶ C.Hom x x :=
  C.str.id x

/-- Composition morphism `C.Hom x y ⊗ C.Hom y z ⟶ C.Hom x z`. -/
abbrev compHom {O : Type u} (C : FixedObjCat O) (x y z : O) :
    C.Hom x y ⊗ C.Hom y z ⟶ C.Hom x z :=
  C.str.comp x y z

/-- Identity-on-objects enriched functors in `FixedObjCat O`. -/
@[ext] structure FixedObjHom {O : Type u} (C D : FixedObjCat O) where
  /-- Action on mapping spaces. -/
  map : ∀ x y : O, C.Hom x y ⟶ D.Hom x y
  /-- Preservation of identities. -/
  map_id : ∀ x : O, C.idHom x ≫ map x x = D.idHom x
  /-- Preservation of composition. -/
  map_comp : ∀ x y z : O, C.compHom x y z ≫ map x z = (map x y ⊗ₘ map y z) ≫ D.compHom x y z

instance instCategory (O : Type u) : Category.{u} (FixedObjCat O) where
  Hom := FixedObjHom
  id C :=
    { map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }
  comp F G :=
    { map x y := F.map x y ≫ G.map x y
      map_id x := by rw [← Category.assoc, F.map_id, G.map_id]
      map_comp x y z := by
        rw [← Category.assoc, F.map_comp, Category.assoc, G.map_comp,
          ← MonoidalCategory.tensorHom_comp_tensorHom_assoc] }
  id_comp _ := FixedObjHom.ext (funext₂ fun _ _ ↦ Category.id_comp _)
  comp_id _ := FixedObjHom.ext (funext₂ fun _ _ ↦ Category.comp_id _)
  assoc _ _ _ := FixedObjHom.ext (funext₂ fun _ _ ↦ Category.assoc _ _ _)

@[ext] lemma hom_ext {O : Type u} {C D : FixedObjCat O} {F G : C ⟶ D}
    (h : ∀ x y : O, F.map x y = G.map x y) : F = G :=
  FixedObjHom.ext (funext₂ h)

@[simp] lemma id_map {O : Type u} (C : FixedObjCat O) (x y : O) :
    (𝟙 C : C ⟶ C).map x y = 𝟙 (C.Hom x y) := rfl

@[simp] lemma comp_map {O : Type u} {C D E : FixedObjCat O} (F : C ⟶ D) (G : D ⟶ E) (x y : O) :
    (F ≫ G).map x y = F.map x y ≫ G.map x y := rfl

/-- Evaluate a `FixedObjCat O` at a pair of objects `(x, y)`. -/
abbrev evalHom (O : Type u) (x y : O) : FixedObjCat O ⥤ SSet.{u} where
  obj C := C.Hom x y
  map F := F.map x y

/-- Underlying `EnrichedCat SSet` object of `C : FixedObjCat O`. -/
@[expose] def toEnrichedCatObj {O : Type u} (C : FixedObjCat O) :
    EnrichedCat.{u, u + 1, u} SSet.{u} :=
  @EnrichedCat.of SSet.{u} _ _ O C.str

/-- Forget fixed-object status and embed `FixedObjCat O` into
`EnrichedCat.{u, u + 1, u} SSet.{u}`. -/
@[expose] def toEnrichedCat (O : Type u) : FixedObjCat O ⥤ EnrichedCat.{u, u + 1, u} SSet.{u} where
  obj C := toEnrichedCatObj C
  map {C D} F :=
    let _ : EnrichedCategory SSet.{u} O := C.str
    let _ : EnrichedCategory SSet.{u} O := D.str
    { obj := id
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }
  map_id C :=
    let _ : EnrichedCategory SSet.{u} O := C.str
    EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)
  map_comp {C _ E} _ _ :=
    let _ : EnrichedCategory SSet.{u} O := C.str
    let _ : EnrichedCategory SSet.{u} O := E.str
    EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)

@[simp] lemma toEnrichedCat_obj_α {O : Type u} (C : FixedObjCat O) :
    ((toEnrichedCat O).obj C).α = O := rfl

@[simp] lemma toEnrichedCat_map_obj {O : Type u} {C D : FixedObjCat O} (F : C ⟶ D) (x : O) :
    ((toEnrichedCat O).map F).obj x = x := rfl

@[simp] lemma toEnrichedCat_map_map {O : Type u} {C D : FixedObjCat O} (F : C ⟶ D) (x y : O) :
    ((toEnrichedCat O).map F).map x y = F.map x y := rfl

/-- View any `C : EnrichedCat.{u, u + 1, u} SSet.{u}` as an object of `FixedObjCat C.α`. -/
@[expose] def ofEnrichedCat (C : EnrichedCat.{u, u + 1, u} SSet.{u}) : FixedObjCat C.α :=
  ⟨C.str⟩

/-- Degree-`n` identity element in `C.Hom x x`. -/
@[expose] def degId {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ) (x : O) :
    (C.Hom x x).obj n :=
  (C.idHom x).app n PUnit.unit

/-- Degree-`n` composition in `C`. -/
@[expose] def degComp {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {x y z : O} (f : (C.Hom x y).obj n) (g : (C.Hom y z).obj n) : (C.Hom x z).obj n :=
  (C.compHom x y z).app n ((f, g) : (C.Hom x y ⊗ C.Hom y z).obj n)

lemma degId_comp {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {x y : O} (f : (C.Hom x y).obj n) :
    degComp C n (degId C n x) f = f :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (C.str.id_comp x y) n) f

lemma degComp_id {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {x y : O} (f : (C.Hom x y).obj n) :
    degComp C n f (degId C n y) = f :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (C.str.comp_id x y) n) f

lemma degComp_assoc {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ)
    {x y z w : O} (f : (C.Hom x y).obj n) (g : (C.Hom y z).obj n) (h : (C.Hom z w).obj n) :
    degComp C n (degComp C n f g) h = degComp C n f (degComp C n g h) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (C.str.assoc x y z w) n)
    ((f, (g, h)) : (C.Hom x y ⊗ C.Hom y z ⊗ C.Hom z w).obj n)

lemma degMap_id {O : Type u} (C : FixedObjCat O) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (x : O) : (C.Hom x x).map θ (degId C m x) = degId C n x :=
  (ConcreteCategory.congr_hom ((C.idHom x).naturality θ) PUnit.unit).symm

lemma degMap_comp {O : Type u} (C : FixedObjCat O) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    {x y z : O} (f : (C.Hom x y).obj m) (g : (C.Hom y z).obj m) :
    (C.Hom x z).map θ (degComp C m f g) =
      degComp C n ((C.Hom x y).map θ f) ((C.Hom y z).map θ g) :=
  (ConcreteCategory.congr_hom ((C.compHom x y z).naturality θ)
    ((f, g) : (C.Hom x y ⊗ C.Hom y z).obj m)).symm

lemma hom_degId {O : Type u} {C D : FixedObjCat O} (F : C ⟶ D)
    (n : SimplexCategoryᵒᵖ) (x : O) :
    (F.map x x).app n (degId C n x) = degId D n x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id x) n) PUnit.unit

lemma hom_degComp {O : Type u} {C D : FixedObjCat O} (F : C ⟶ D)
    (n : SimplexCategoryᵒᵖ) {x y z : O} (f : (C.Hom x y).obj n) (g : (C.Hom y z).obj n) :
    (F.map x z).app n (degComp C n f g) =
      degComp D n ((F.map x y).app n f) ((F.map y z).app n g) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp x y z) n)
    ((f, g) : (C.Hom x y ⊗ C.Hom y z).obj n)

/-- Degree-`n` ordinary category of a `FixedObjCat O`. -/
structure DegCat {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ) where
  /-- Underlying object in `O`. -/
  val : O

instance instCategoryDegCat {O : Type u} (C : FixedObjCat O) (n : SimplexCategoryᵒᵖ) :
    Category.{u} (DegCat C n) where
  Hom a b := (C.Hom a.val b.val).obj n
  id a := degId C n a.val
  comp f g := degComp C n f g
  id_comp f := degId_comp C n f
  comp_id f := degComp_id C n f
  assoc f g h := degComp_assoc C n f g h

/-- Build a `FixedObjCat O` from a simplicial family of ordinary categories on `O` with strict
identity-on-objects transition functors. -/
@[expose] def ofDegCat {O : Type u}
    (hom : SimplexCategoryᵒᵖ → O → O → Type u)
    (id : ∀ n x, hom n x x)
    (comp : ∀ n {x y z}, hom n x y → hom n y z → hom n x z)
    (id_comp : ∀ n {x y} (f : hom n x y), comp n (id n x) f = f)
    (comp_id : ∀ n {x y} (f : hom n x y), comp n f (id n y) = f)
    (assoc : ∀ n {x y z w} (f : hom n x y) (g : hom n y z) (h : hom n z w),
      comp n (comp n f g) h = comp n f (comp n g h))
    (smap : ∀ {m n : SimplexCategoryᵒᵖ}, (m ⟶ n) → ∀ {x y}, hom m x y → hom n x y)
    (smap_id : ∀ n {x y} (f : hom n x y), smap (𝟙 n) f = f)
    (smap_comp : ∀ {l m n} (θ₁ : l ⟶ m) (θ₂ : m ⟶ n) {x y} (f : hom l x y),
      smap (θ₁ ≫ θ₂) f = smap θ₂ (smap θ₁ f))
    (smap_oid : ∀ {m n} (θ : m ⟶ n) x, smap θ (id m x) = id n x)
    (smap_ocomp : ∀ {m n} (θ : m ⟶ n) {x y z} (f : hom m x y) (g : hom m y z),
      smap θ (comp m f g) = comp n (smap θ f) (smap θ g)) :
    FixedObjCat O where
  str :=
    { Hom x y :=
        { obj n := hom n x y
          map θ := ↾smap θ
          map_id n := by ext f; exact smap_id n f
          map_comp θ₁ θ₂ := by ext f; exact smap_comp θ₁ θ₂ f }
      id x :=
        { app n := ↾fun _ ↦ id n x
          naturality _ _ θ := by ext _; exact (smap_oid θ x).symm }
      comp x y z :=
        { app n := ↾fun p ↦ comp n p.1 p.2
          naturality _ _ θ := by ext p; exact (smap_ocomp θ p.1 p.2).symm }
      id_comp x y := by ext n f; exact id_comp n f
      comp_id x y := by ext n f; exact comp_id n f
      assoc x y z w := by ext n p; exact assoc n p.1 p.2.1 p.2.2 }

/-- The discrete (initial) object of `FixedObjCat O`: `Hom x x = Δ[0]`, `Hom x y = ∅` for
`x ≠ y`. -/
@[expose] def discrete (O : Type u) : FixedObjCat O :=
  ofDegCat
    (fun _ x y ↦ ULift.{u} (PLift (x = y)))
    (fun _ _ ↦ ULift.up (PLift.up rfl))
    (fun _ _ _ _ f g ↦ ULift.up (PLift.up (f.down.down.trans g.down.down)))
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ f ↦ f)
    (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ _ _ _ ↦ rfl)

/-- `discrete O` is initial in `FixedObjCat O`. -/
def isInitialDiscrete (O : Type u) : IsInitial (discrete O) :=
  IsInitial.ofUniqueHom
    (fun C ↦
      { map x y :=
          { app n := ↾fun (h : ULift.{u} (PLift (x = y))) ↦ h.down.down ▸ degId C n x
            naturality _ _ θ := by
              ext (h : ULift.{u} (PLift (x = y)))
              rcases h with ⟨⟨rfl⟩⟩
              exact (degMap_id C θ x).symm }
        map_id _ := by ext _ _; rfl
        map_comp x y z := by
          ext n (p : ULift.{u} (PLift (x = y)) × ULift.{u} (PLift (y = z)))
          rcases p with ⟨⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
          exact (degId_comp C n (degId C n x)).symm })
    (fun C m ↦ by
      refine hom_ext fun x y ↦ ?_
      ext n (h : ULift.{u} (PLift (x = y)))
      rcases h with ⟨⟨rfl⟩⟩
      exact hom_degId m n x)

/-! #### 3a. Completeness of `FixedObjCat O` -/

section Limits

variable {O : Type u} {J : Type u} [Category.{u} J] (D : J ⥤ FixedObjCat O)

private noncomputable def limObj : FixedObjCat O where
  str :=
    { Hom x y := limit (D ⋙ evalHom O x y)
      id x := limit.lift (D ⋙ evalHom O x x)
        { pt := 𝟙_ SSet.{u}
          π :=
            { app j := (D.obj j).idHom x
              naturality _ _ f := by
                dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                  Functor.comp_map]
                rw [Category.id_comp, (D.map f).map_id] } }
      comp x y z := limit.lift (D ⋙ evalHom O x z)
        { pt := limit (D ⋙ evalHom O x y) ⊗ limit (D ⋙ evalHom O y z)
          π :=
            { app j := (limit.π (D ⋙ evalHom O x y) j ⊗ₘ limit.π (D ⋙ evalHom O y z) j) ≫
                (D.obj j).compHom x y z
              naturality _ _ f := by
                dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                  Functor.comp_map]
                rw [Category.id_comp, Category.assoc, (D.map f).map_comp,
                  MonoidalCategory.tensorHom_comp_tensorHom_assoc]
                have w1 : limit.π (D ⋙ evalHom O x y) _ ≫ (D.map f).map x y =
                    limit.π (D ⋙ evalHom O x y) _ := limit.w (D ⋙ evalHom O x y) f
                have w2 : limit.π (D ⋙ evalHom O y z) _ ≫ (D.map f).map y z =
                    limit.π (D ⋙ evalHom O y z) _ := limit.w (D ⋙ evalHom O y z) f
                rw [w1, w2] } }
      id_comp x y := by
        apply limit.hom_ext; intro j
        simp only [Category.assoc, limit.lift_π]
        rw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc, limit.lift_π]
        dsimp only [Functor.comp_obj]
        rw [Category.id_comp, MonoidalCategory.tensorHom_def', Category.assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        exact (congrArg (limit.π (D ⋙ evalHom O x y) j ≫ ·)
          ((D.obj j).str.id_comp x y)).trans (Category.comp_id _)
      comp_id x y := by
        apply limit.hom_ext; intro j
        simp only [Category.assoc, limit.lift_π]
        rw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, limit.lift_π]
        dsimp only [Functor.comp_obj]
        rw [Category.id_comp, MonoidalCategory.tensorHom_def, Category.assoc,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
        exact (congrArg (limit.π (D ⋙ evalHom O x y) j ≫ ·)
          ((D.obj j).str.comp_id x y)).trans (Category.comp_id _)
      assoc x y z w := by
        apply limit.hom_ext; intro j
        simp only [Category.assoc, limit.lift_π]
        have h1 : (((limit.π (D ⋙ evalHom O x y) j ⊗ₘ limit.π (D ⋙ evalHom O y z) j) ≫
            (D.obj j).compHom x y z) ⊗ₘ limit.π (D ⋙ evalHom O z w) j) =
            ((limit.π (D ⋙ evalHom O x y) j ⊗ₘ limit.π (D ⋙ evalHom O y z) j) ⊗ₘ
              limit.π (D ⋙ evalHom O z w) j) ≫
              ((D.obj j).compHom x y z ▷ (D.obj j).Hom z w) := by
          rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
          exact congrArg (_ ⊗ₘ ·) (Category.comp_id (limit.π (D ⋙ evalHom O z w) j)).symm
        have h2 : (limit.π (D ⋙ evalHom O x y) j ⊗ₘ
            ((limit.π (D ⋙ evalHom O y z) j ⊗ₘ limit.π (D ⋙ evalHom O z w) j) ≫
              (D.obj j).compHom y z w)) =
            (limit.π (D ⋙ evalHom O x y) j ⊗ₘ
              (limit.π (D ⋙ evalHom O y z) j ⊗ₘ limit.π (D ⋙ evalHom O z w) j)) ≫
              ((D.obj j).Hom x y ◁ (D.obj j).compHom y z w) := by
          rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
          exact congrArg (· ⊗ₘ _) (Category.comp_id (limit.π (D ⋙ evalHom O x y) j)).symm
        rw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc, limit.lift_π,
          MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, limit.lift_π]
        dsimp only [Functor.comp_obj] at h1 h2 ⊢
        rw [h1, h2, Category.assoc, Category.assoc,
          ← MonoidalCategory.associator_inv_naturality_assoc]
        exact congrArg ((limit.π (D ⋙ evalHom O x y) j ⊗ₘ
          (limit.π (D ⋙ evalHom O y z) j ⊗ₘ limit.π (D ⋙ evalHom O z w) j)) ≫ ·)
          ((D.obj j).str.assoc x y z w) }

private noncomputable def limCone : Cone D where
  pt := limObj D
  π :=
    { app j :=
        { map x y := limit.π (D ⋙ evalHom O x y) j
          map_id _ := limit.lift_π _ j
          map_comp _ _ _ := limit.lift_π _ j }
      naturality _ _ f :=
        hom_ext fun x y ↦ (Category.id_comp _).trans (limit.w (D ⋙ evalHom O x y) f).symm }

private noncomputable def isLimitLimCone : IsLimit (limCone D) where
  lift s :=
    { map x y := limit.lift (D ⋙ evalHom O x y) ((evalHom O x y).mapCone s)
      map_id x := by
        apply limit.hom_ext; intro j
        have hid : (limObj D).idHom x ≫ limit.π (D ⋙ evalHom O x x) j = (D.obj j).idHom x :=
          limit.lift_π _ j
        change (s.pt.idHom x ≫ limit.lift (D ⋙ evalHom O x x) ((evalHom O x x).mapCone s)) ≫
            limit.π (D ⋙ evalHom O x x) j =
          (limObj D).idHom x ≫ limit.π (D ⋙ evalHom O x x) j
        rw [Category.assoc, limit.lift_π, hid]
        exact (s.π.app j).map_id x
      map_comp x y z := by
        apply limit.hom_ext; intro j
        have hcomp : (limObj D).compHom x y z ≫ limit.π (D ⋙ evalHom O x z) j =
            (limit.π (D ⋙ evalHom O x y) j ⊗ₘ limit.π (D ⋙ evalHom O y z) j) ≫
              (D.obj j).compHom x y z := limit.lift_π _ j
        have hassoc : ((limit.lift (D ⋙ evalHom O x y) ((evalHom O x y).mapCone s) ⊗ₘ
              limit.lift (D ⋙ evalHom O y z) ((evalHom O y z).mapCone s)) ≫
            (limObj D).compHom x y z) ≫ limit.π (D ⋙ evalHom O x z) j =
          (limit.lift (D ⋙ evalHom O x y) ((evalHom O x y).mapCone s) ⊗ₘ
              limit.lift (D ⋙ evalHom O y z) ((evalHom O y z).mapCone s)) ≫
            ((limObj D).compHom x y z ≫ limit.π (D ⋙ evalHom O x z) j) :=
          Category.assoc _ _ _
        exact (Category.assoc _ _ _).trans <|
          (congrArg (s.pt.compHom x y z ≫ ·)
            (limit.lift_π ((evalHom O x z).mapCone s) j)).trans <|
          ((s.π.app j).map_comp x y z).trans <|
          (congrArg (· ≫ (D.obj j).compHom x y z)
            (congrArg₂ (· ⊗ₘ ·)
              (limit.lift_π ((evalHom O x y).mapCone s) j).symm
              (limit.lift_π ((evalHom O y z).mapCone s) j).symm)).trans <|
          (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm.trans <|
          (congrArg (_ ≫ ·) hcomp.symm).trans hassoc.symm }
  fac s j := hom_ext fun x y ↦ limit.lift_π ((evalHom O x y).mapCone s) j
  uniq s m hm := hom_ext fun x y ↦ by
    apply limit.hom_ext; intro j
    rw [limit.lift_π]
    exact congrArg (fun φ : s.pt ⟶ D.obj j ↦ φ.map x y) (hm j)

noncomputable instance instHasLimitsOfSize (O : Type u) :
    HasLimitsOfSize.{u, u} (FixedObjCat O) where
  has_limits_of_shape _ _ :=
    { has_limit := fun D ↦ ⟨⟨limCone D, isLimitLimCone D⟩⟩ }

end Limits

/-! #### 3b. Cocompleteness of `FixedObjCat O` via Levelwise Quotient Path Categories -/

section Colimits

variable {O : Type u} {J : Type u} [Category.{u} J] (D : J ⥤ FixedObjCat O)

private structure ColimQuiv (D : J ⥤ FixedObjCat O) (n : SimplexCategoryᵒᵖ) where
  obj : O

private instance instQuiverColimQuiv (n : SimplexCategoryᵒᵖ) :
    Quiver.{u} (ColimQuiv D n) where
  Hom a b := Σ j : J, ((D.obj j).Hom a.obj b.obj).obj n

private def colimRel (n : SimplexCategoryᵒᵖ) : HomRel (Paths (ColimQuiv D n)) :=
  fun a b p q ↦
    (∃ (j : J) (h : a = b),
      p = (Paths.of (ColimQuiv D n)).map ⟨j, h ▸ degId (D.obj j) n a.obj⟩ ∧ q = eqToHom h) ∨
    (∃ (j : J) (c : ColimQuiv D n)
      (f : ((D.obj j).Hom a.obj c.obj).obj n) (g : ((D.obj j).Hom c.obj b.obj).obj n),
      p = (Paths.of (ColimQuiv D n)).map ⟨j, degComp (D.obj j) n f g⟩ ∧
      q = (Paths.of (ColimQuiv D n)).map ⟨j, f⟩ ≫ (Paths.of (ColimQuiv D n)).map ⟨j, g⟩) ∨
    (∃ (j k : J) (u : j ⟶ k) (f : ((D.obj j).Hom a.obj b.obj).obj n),
      p = (Paths.of (ColimQuiv D n)).map ⟨k, ((D.map u).map a.obj b.obj).app n f⟩ ∧
      q = (Paths.of (ColimQuiv D n)).map ⟨j, f⟩)

private def colimQuotObj (n : SimplexCategoryᵒᵖ) (x : O) :
    Quotient (colimRel D n) :=
  (Quotient.functor (colimRel D n)).obj ((Paths.of (ColimQuiv D n)).obj ⟨x⟩)

private def colimPathPrefunctor {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    Prefunctor (ColimQuiv D m) (ColimQuiv D n) where
  obj a := ⟨a.obj⟩
  map {a b} e := ⟨e.1, ((D.obj e.1).Hom a.obj b.obj).map θ e.2⟩

private def colimQuotMapFunctor {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    Quotient (colimRel D m) ⥤ Quotient (colimRel D n) :=
  Quotient.lift (colimRel D m)
    (Paths.lift (colimPathPrefunctor D θ ⋙q Paths.of (ColimQuiv D n)) ⋙
      Quotient.functor (colimRel D n))
    (by
      intro a b p q hrel
      rcases hrel with ⟨j, rfl, rfl, rfl⟩ | ⟨j, c, f, g, rfl, rfl⟩ | ⟨j, k, u, f, rfl, rfl⟩
      · simp only [Functor.comp_map, eqToHom_refl, Functor.map_id]
        exact Quotient.sound (colimRel D n)
          (Or.inl ⟨j, rfl,
            congrArg (fun v ↦ (Paths.of (ColimQuiv D n)).map
              (⟨j, v⟩ : (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨a.obj⟩))
              (degMap_id (D.obj j) θ a.obj),
            rfl⟩)
      · exact Quotient.sound (colimRel D n)
          (Or.inr (Or.inl ⟨j, ⟨c.obj⟩, ((D.obj j).Hom a.obj c.obj).map θ f,
            ((D.obj j).Hom c.obj b.obj).map θ g,
            congrArg (fun v ↦ (Paths.of (ColimQuiv D n)).map
              (⟨j, v⟩ : (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨b.obj⟩))
              (degMap_comp (D.obj j) θ f g),
            rfl⟩))
      · have hnat := NatTrans.naturality_apply ((D.map u).map a.obj b.obj) θ f
        exact Quotient.sound (colimRel D n)
          (Or.inr (Or.inr ⟨j, k, u, ((D.obj j).Hom a.obj b.obj).map θ f,
            congrArg (fun v ↦ (Paths.of (ColimQuiv D n)).map
              (⟨k, v⟩ : (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨b.obj⟩)) hnat.symm, rfl⟩)))

private lemma id_heq {C : Type u} [Category.{u} C] {X Y : C} (h : X = Y) :
    HEq (𝟙 X) (𝟙 Y) := by
  subst h; rfl

private lemma comp_heq {C : Type u} [Category.{u} C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst h₁ h₂ h₃; cases hf; cases hg; rfl

private lemma paths_map_heq {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    (F G : Paths V ⥤ C)
    (hobj : ∀ a : Paths V, F.obj a = G.obj a)
    (hgen : ∀ (a b : V) (e : a ⟶ b),
      HEq (F.map ((Paths.of V).map e)) (G.map ((Paths.of V).map e)))
    {a b : V} (p : Quiver.Path a b) :
    HEq (F.map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      (G.map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) := by
  induction p with
  | nil =>
    change HEq (F.map (𝟙 ((Paths.of V).obj a))) (G.map (𝟙 ((Paths.of V).obj a)))
    rw [F.map_id, G.map_id]
    exact id_heq (hobj _)
  | @cons c d q e ih =>
    let q' : (Paths.of V).obj a ⟶ (Paths.of V).obj c := q
    change HEq (F.map (q' ≫ (Paths.of V).map e)) (G.map (q' ≫ (Paths.of V).map e))
    rw [F.map_comp, G.map_comp]
    exact comp_heq (hobj _) (hobj _) (hobj _) ih (hgen c d e)

private lemma paths_lift_of_map {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    (φ : V ⥤q C) {a b : V} (e : a ⟶ b) :
    (Paths.lift φ).map ((Paths.of V).map e) = φ.map e :=
  Category.id_comp _

private lemma quotient_paths_map_heq {V : Type u} [Quiver.{u} V] {C : Type u} [Category.{u} C]
    {r : HomRel (Paths V)} (F G : Quotient r ⥤ C)
    (hobj : ∀ a : Quotient r, F.obj a = G.obj a)
    (hgen : ∀ (a b : V) (e : a ⟶ b),
      HEq (F.map ((Quotient.functor r).map ((Paths.of V).map e)))
        (G.map ((Quotient.functor r).map ((Paths.of V).map e))))
    {a b : Quotient r} (f : a ⟶ b) :
    HEq (F.map f) (G.map f) := by
  induction f using Quot.ind with
  | _ p =>
    exact paths_map_heq (Quotient.functor r ⋙ F) (Quotient.functor r ⋙ G)
      (fun x ↦ hobj ((Quotient.functor r).obj x)) hgen p

private lemma colimQuotMapFunctor_id_map (n : SimplexCategoryᵒᵖ)
    {x y : O} (f : colimQuotObj D n x ⟶ colimQuotObj D n y) :
    (colimQuotMapFunctor D (𝟙 n)).map f = f :=
  eq_of_heq <| quotient_paths_map_heq
    (colimQuotMapFunctor D (𝟙 n)) (𝟭 (Quotient (colimRel D n))) (fun _ ↦ rfl)
    (fun a b ⟨j, e⟩ ↦ heq_of_eq <| by
      have hm : ((D.obj j).Hom a.obj b.obj).map (𝟙 n) e = e := by rw [Functor.map_id]; rfl
      change (Quotient.functor (colimRel D n)).map
          (Quiver.Hom.toPath (⟨j, ((D.obj j).Hom a.obj b.obj).map (𝟙 n) e⟩ :
            (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨b.obj⟩)) =
        (Quotient.functor (colimRel D n)).map (Quiver.Hom.toPath ⟨j, e⟩)
      rw [hm]) f

private lemma colimQuotMapFunctor_comp_map {l m n : SimplexCategoryᵒᵖ} (θ₁ : l ⟶ m) (θ₂ : m ⟶ n)
    {x y : O} (f : colimQuotObj D l x ⟶ colimQuotObj D l y) :
    (colimQuotMapFunctor D (θ₁ ≫ θ₂)).map f =
      (colimQuotMapFunctor D θ₂).map ((colimQuotMapFunctor D θ₁).map f) :=
  eq_of_heq <| quotient_paths_map_heq
    (colimQuotMapFunctor D (θ₁ ≫ θ₂))
    (colimQuotMapFunctor D θ₁ ⋙ colimQuotMapFunctor D θ₂) (fun _ ↦ rfl)
    (fun a b ⟨j, e⟩ ↦ heq_of_eq <| by
      have hm : ((D.obj j).Hom a.obj b.obj).map (θ₁ ≫ θ₂) e =
          ((D.obj j).Hom a.obj b.obj).map θ₂ (((D.obj j).Hom a.obj b.obj).map θ₁ e) := by
        rw [Functor.map_comp]; rfl
      change (Quotient.functor (colimRel D n)).map
          (Quiver.Hom.toPath (⟨j, ((D.obj j).Hom a.obj b.obj).map (θ₁ ≫ θ₂) e⟩ :
            (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨b.obj⟩)) =
        (Quotient.functor (colimRel D n)).map
          (Quiver.Hom.toPath
            (⟨j, ((D.obj j).Hom a.obj b.obj).map θ₂ (((D.obj j).Hom a.obj b.obj).map θ₁ e)⟩ :
              (⟨a.obj⟩ : ColimQuiv D n) ⟶ ⟨b.obj⟩))
      rw [hm]) f

private def colimObj : FixedObjCat O :=
  ofDegCat
    (fun n x y ↦ colimQuotObj D n x ⟶ colimQuotObj D n y)
    (fun n x ↦ 𝟙 (colimQuotObj D n x))
    (fun _ _ _ _ f g ↦ f ≫ g)
    (fun _ _ _ f ↦ Category.id_comp f)
    (fun _ _ _ f ↦ Category.comp_id f)
    (fun _ _ _ _ _ f g h ↦ Category.assoc f g h)
    (fun {_ _} θ _ _ f ↦ (colimQuotMapFunctor D θ).map f)
    (fun n _ _ f ↦ colimQuotMapFunctor_id_map D n f)
    (fun {_ _ _} θ₁ θ₂ _ _ f ↦ colimQuotMapFunctor_comp_map D θ₁ θ₂ f)
    (fun {_ _} θ x ↦ (colimQuotMapFunctor D θ).map_id (colimQuotObj D _ x))
    (fun {_ _} θ _ _ _ f g ↦ (colimQuotMapFunctor D θ).map_comp f g)

private def colimCocone : Cocone D where
  pt := colimObj D
  ι :=
    { app j :=
        { map x y :=
            { app n := ↾fun f ↦
                (Quotient.functor (colimRel D n)).map ((Paths.of (ColimQuiv D n)).map ⟨j, f⟩)
              naturality _ _ _ := by ext _; rfl }
          map_id x := by
            ext n _
            exact Quotient.sound (colimRel D n) (Or.inl ⟨j, rfl, rfl, rfl⟩)
          map_comp x y z := by
            ext n p
            exact Quotient.sound (colimRel D n) (Or.inr (Or.inl ⟨j, ⟨y⟩, p.1, p.2, rfl, rfl⟩)) }
      naturality _ _ u := hom_ext fun x y ↦ by
        ext n f
        exact Quotient.sound (colimRel D n) (Or.inr (Or.inr ⟨_, _, u, f, rfl, rfl⟩)) }

private def degMapFunctor (C : FixedObjCat O) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    DegCat C m ⥤ DegCat C n where
  obj a := ⟨a.val⟩
  map {a b} g := (C.Hom a.val b.val).map θ g
  map_id a := degMap_id C θ a.val
  map_comp f₁ f₂ := degMap_comp C θ f₁ f₂

private def colimDescPrefunctor (s : Cocone D) (n : SimplexCategoryᵒᵖ) :
    ColimQuiv D n ⥤q DegCat s.pt n where
  obj a := ⟨a.obj⟩
  map {a b} e := ((s.ι.app e.1).map a.obj b.obj).app n e.2

private def colimDescDeg (s : Cocone D) (n : SimplexCategoryᵒᵖ) :
    Quotient (colimRel D n) ⥤ DegCat s.pt n :=
  Quotient.lift (colimRel D n) (Paths.lift (colimDescPrefunctor D s n))
    (by
      intro a b p q hrel
      rcases hrel with ⟨j, rfl, rfl, rfl⟩ | ⟨j, c, f, g, rfl, rfl⟩ | ⟨j, k, u, f, rfl, rfl⟩
      · exact (paths_lift_of_map (colimDescPrefunctor D s n) _).trans
          (hom_degId (s.ι.app j) n a.obj)
      · let a' : ColimQuiv D n := a
        let b' : ColimQuiv D n := b
        have hf := paths_lift_of_map (colimDescPrefunctor D s n) (⟨j, f⟩ : a' ⟶ c)
        have hg := paths_lift_of_map (colimDescPrefunctor D s n) (⟨j, g⟩ : c ⟶ b')
        have hfg := paths_lift_of_map (colimDescPrefunctor D s n)
          (⟨j, (D.obj j).degComp n f g⟩ : a' ⟶ b')
        have hmc := (Paths.lift (colimDescPrefunctor D s n)).map_comp
          ((Paths.of (ColimQuiv D n)).map (⟨j, f⟩ : a' ⟶ c))
          ((Paths.of (ColimQuiv D n)).map (⟨j, g⟩ : c ⟶ b'))
        exact hfg.trans ((hom_degComp (s.ι.app j) n f g).trans
          ((congrArg₂ (· ≫ ·) hf.symm hg.symm).trans hmc.symm))
      · let a' : ColimQuiv D n := a
        let b' : ColimQuiv D n := b
        have h1 := paths_lift_of_map (colimDescPrefunctor D s n)
          (⟨k, ((D.map u).map a.obj b.obj).app n f⟩ : a' ⟶ b')
        have h2 := paths_lift_of_map (colimDescPrefunctor D s n) (⟨j, f⟩ : a' ⟶ b')
        exact h1.trans
          ((congrArg (fun φ : D.obj j ⟶ s.pt ↦ (φ.map a.obj b.obj).app n f) (s.w u)).trans
            h2.symm))

private def isColimitColimCocone : IsColimit (colimCocone D) where
  desc s :=
    { map x y :=
        { app n := ↾fun f ↦ (colimDescDeg D s n).map f
          naturality m n θ := by
            ext f
            exact eq_of_heq <| quotient_paths_map_heq
              (colimQuotMapFunctor D θ ⋙ colimDescDeg D s n)
              (colimDescDeg D s m ⋙ degMapFunctor s.pt θ)
              (fun _ ↦ rfl)
              (fun a b ⟨j, e⟩ ↦ heq_of_eq <| by
                have h1 : (colimQuotMapFunctor D θ ⋙ colimDescDeg D s n).map
                    ((Quotient.functor (colimRel D m)).map
                      ((Paths.of (ColimQuiv D m)).map ⟨j, e⟩)) =
                    ((s.ι.app j).map a.obj b.obj).app n (((D.obj j).Hom a.obj b.obj).map θ e) := by
                  change (colimDescDeg D s n).map ((Quotient.functor (colimRel D n)).map
                    ((Paths.lift (colimPathPrefunctor D θ ⋙q Paths.of (ColimQuiv D n))).map
                      ((Paths.of (ColimQuiv D m)).map ⟨j, e⟩))) = _
                  rw [paths_lift_of_map]
                  exact paths_lift_of_map (colimDescPrefunctor D s n) _
                have h2 : (colimDescDeg D s m ⋙ degMapFunctor s.pt θ).map
                    ((Quotient.functor (colimRel D m)).map
                      ((Paths.of (ColimQuiv D m)).map ⟨j, e⟩)) =
                    (s.pt.Hom a.obj b.obj).map θ (((s.ι.app j).map a.obj b.obj).app m e) :=
                  congrArg ((s.pt.Hom a.obj b.obj).map θ)
                    (paths_lift_of_map (colimDescPrefunctor D s m) _)
                exact h1.trans ((NatTrans.naturality_apply ((s.ι.app j).map a.obj b.obj) θ e).trans
                  h2.symm)) f }
      map_id x := by ext n _; exact (colimDescDeg D s n).map_id (colimQuotObj D n x)
      map_comp x y z := by ext n p; exact (colimDescDeg D s n).map_comp p.1 p.2 }
  fac s j := hom_ext fun x y ↦ by ext n f; exact Category.id_comp _
  uniq s m hm := hom_ext fun x y ↦ by
    ext n f
    exact (eq_of_heq <| quotient_paths_map_heq
      (colimDescDeg D s n)
      { obj := fun a ↦ ⟨a.as.obj⟩
        map := fun {a b} g ↦ (m.map a.as.obj b.as.obj).app n g
        map_id := fun a ↦ hom_degId m n a.as.obj
        map_comp := fun f₁ f₂ ↦ hom_degComp m n f₁ f₂ }
      (fun _ ↦ rfl)
      (fun a b ⟨j, e⟩ ↦ heq_of_eq <|
        (Category.id_comp _).trans
          (congrArg (fun φ : D.obj j ⟶ s.pt ↦ (φ.map a.obj b.obj).app n e) (hm j)).symm)
      f).symm

instance instHasColimitsOfSize (O : Type u) :
    HasColimitsOfSize.{u, u} (FixedObjCat O) where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun D ↦ ⟨⟨colimCocone D, isColimitColimCocone D⟩⟩ }

end Colimits

/-! #### 3c. Filtered Colimits in `FixedObjCat O` Are Computed Hom-Wise -/

section FilteredColimits

variable {O : Type u} {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ FixedObjCat O)

private noncomputable def filtCompAtStage (x y z : O) (j₁ j₂ : J) :
    (D.obj j₁).Hom x y ⊗ (D.obj j₂).Hom y z ⟶ colimit (D ⋙ evalHom O x z) :=
  ((D.map (IsFiltered.leftToMax j₁ j₂)).map x y ⊗ₘ
      (D.map (IsFiltered.rightToMax j₁ j₂)).map y z) ≫
    (D.obj (IsFiltered.max j₁ j₂)).compHom x y z ≫
    colimit.ι (D ⋙ evalHom O x z) (IsFiltered.max j₁ j₂)

private lemma filtCompAtStage_eq (x y z : O) {j₁ j₂ k : J} (u₁ : j₁ ⟶ k) (u₂ : j₂ ⟶ k) :
    ((D.map u₁).map x y ⊗ₘ (D.map u₂).map y z) ≫ (D.obj k).compHom x y z ≫
      colimit.ι (D ⋙ evalHom O x z) k = filtCompAtStage D x y z j₁ j₂ := by
  let m := IsFiltered.max j₁ j₂
  let k' := IsFiltered.max k m
  let vk : k ⟶ k' := IsFiltered.leftToMax k m
  let vm : m ⟶ k' := IsFiltered.rightToMax k m
  let eq₁ : k' ⟶ IsFiltered.coeq (u₁ ≫ vk) (IsFiltered.leftToMax j₁ j₂ ≫ vm) :=
    IsFiltered.coeqHom (u₁ ≫ vk) (IsFiltered.leftToMax j₁ j₂ ≫ vm)
  let c₁ := IsFiltered.coeq (u₁ ≫ vk) (IsFiltered.leftToMax j₁ j₂ ≫ vm)
  let eq₂ : c₁ ⟶ IsFiltered.coeq (u₂ ≫ vk ≫ eq₁) (IsFiltered.rightToMax j₁ j₂ ≫ vm ≫ eq₁) :=
    IsFiltered.coeqHom (u₂ ≫ vk ≫ eq₁) (IsFiltered.rightToMax j₁ j₂ ≫ vm ≫ eq₁)
  let c₂ := IsFiltered.coeq (u₂ ≫ vk ≫ eq₁) (IsFiltered.rightToMax j₁ j₂ ≫ vm ≫ eq₁)
  let wk : k ⟶ c₂ := vk ≫ eq₁ ≫ eq₂
  let wm : m ⟶ c₂ := vm ≫ eq₁ ≫ eq₂
  have h1 : u₁ ≫ wk = IsFiltered.leftToMax j₁ j₂ ≫ wm := by
    have := IsFiltered.coeq_condition (u₁ ≫ vk) (IsFiltered.leftToMax j₁ j₂ ≫ vm)
    simpa [wk, wm, Category.assoc] using congrArg (· ≫ eq₂) this
  have h2 : u₂ ≫ wk = IsFiltered.rightToMax j₁ j₂ ≫ wm := by
    simpa [wk, wm, Category.assoc] using
      IsFiltered.coeq_condition (u₂ ≫ vk ≫ eq₁) (IsFiltered.rightToMax j₁ j₂ ≫ vm ≫ eq₁)
  have hstep : ∀ {r : J} (v₁ : j₁ ⟶ r) (v₂ : j₂ ⟶ r) (w : r ⟶ c₂),
      ((D.map v₁).map x y ⊗ₘ (D.map v₂).map y z) ≫ (D.obj r).compHom x y z ≫
        colimit.ι (D ⋙ evalHom O x z) r =
      ((D.map (v₁ ≫ w)).map x y ⊗ₘ (D.map (v₂ ≫ w)).map y z) ≫
        (D.obj c₂).compHom x y z ≫ colimit.ι (D ⋙ evalHom O x z) c₂ := fun v₁ v₂ w ↦ by
    have hw : (D.map w).map x z ≫ colimit.ι (D ⋙ evalHom O x z) c₂ =
        colimit.ι (D ⋙ evalHom O x z) _ := colimit.w (D ⋙ evalHom O x z) w
    rw [← hw, ← Category.assoc ((D.obj _).compHom _ _ _), (D.map w).map_comp,
      Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      ← comp_map, ← comp_map, ← D.map_comp, ← D.map_comp]
  rw [hstep u₁ u₂ wk, h1, h2, ← hstep (IsFiltered.leftToMax j₁ j₂) (IsFiltered.rightToMax j₁ j₂) wm]
  rfl

private noncomputable def filtCompRight (x y z : O) (j₁ : J) :
    (D.obj j₁).Hom x y ⊗ colimit (D ⋙ evalHom O y z) ⟶ colimit (D ⋙ evalHom O x z) :=
  (isColimitOfPreserves (MonoidalCategory.tensorLeft ((D.obj j₁).Hom x y))
    (colimit.isColimit (D ⋙ evalHom O y z))).desc
    { pt := colimit (D ⋙ evalHom O x z)
      ι :=
        { app j₂ := filtCompAtStage D x y z j₁ j₂
          naturality j₂ j₂' v := by
            change ((D.obj j₁).Hom x y ◁ (D.map v).map y z) ≫ filtCompAtStage D x y z j₁ j₂' =
              filtCompAtStage D x y z j₁ j₂ ≫ 𝟙 _
            rw [Category.comp_id, ← filtCompAtStage_eq D x y z
              (IsFiltered.leftToMax j₁ j₂') (v ≫ IsFiltered.rightToMax j₁ j₂')]
            rw [D.map_comp, comp_map, ← MonoidalCategory.whiskerLeft_comp_tensorHom_assoc]
            rfl } }

private noncomputable def filtCompHom (x y z : O) :
    colimit (D ⋙ evalHom O x y) ⊗ colimit (D ⋙ evalHom O y z) ⟶ colimit (D ⋙ evalHom O x z) :=
  (isColimitOfPreserves (MonoidalCategory.tensorRight (colimit (D ⋙ evalHom O y z)))
    (colimit.isColimit (D ⋙ evalHom O x y))).desc
    { pt := colimit (D ⋙ evalHom O x z)
      ι :=
        { app j₁ := filtCompRight D x y z j₁
          naturality j₁ j₁' u := by
            change ((D.map u).map x y ▷ colimit (D ⋙ evalHom O y z)) ≫
                filtCompRight D x y z j₁' = filtCompRight D x y z j₁ ≫ 𝟙 _
            rw [Category.comp_id]
            apply (isColimitOfPreserves (MonoidalCategory.tensorLeft ((D.obj j₁).Hom x y))
              (colimit.isColimit (D ⋙ evalHom O y z))).hom_ext
            intro j₂
            change (((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
                ((D.map u).map x y ▷ colimit (D ⋙ evalHom O y z))) ≫ _ =
              ((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫ filtCompRight D x y z j₁
            have h1 : ((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
                ((D.map u).map x y ▷ colimit (D ⋙ evalHom O y z)) =
                ((D.map u).map x y ▷ (D.obj j₂).Hom y z) ≫
                  ((D.obj j₁').Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) :=
              MonoidalCategory.whisker_exchange ((D.map u).map x y)
                (colimit.ι (D ⋙ evalHom O y z) j₂)
            have hfac (k : J) : ((D.obj k).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
                filtCompRight D x y z k = filtCompAtStage D x y z k j₂ :=
              (isColimitOfPreserves (MonoidalCategory.tensorLeft ((D.obj k).Hom x y))
                (colimit.isColimit (D ⋙ evalHom O y z))).fac _ j₂
            rw [h1, Category.assoc, hfac j₁', hfac j₁]
            rw [← filtCompAtStage_eq D x y z
              (u ≫ IsFiltered.leftToMax j₁' j₂) (IsFiltered.rightToMax j₁' j₂),
              D.map_comp, comp_map, ← MonoidalCategory.whiskerRight_comp_tensorHom_assoc]
            rfl } }

private lemma filtCompHom_ι₂ (x y z : O) (j₁ j₂ : J) :
    (colimit.ι (D ⋙ evalHom O x y) j₁ ⊗ₘ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
      filtCompHom D x y z = filtCompAtStage D x y z j₁ j₂ := by
  have h1 : colimit.ι (D ⋙ evalHom O x y) j₁ ⊗ₘ colimit.ι (D ⋙ evalHom O y z) j₂ =
      ((D ⋙ evalHom O x y).obj j₁ ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
        (colimit.ι (D ⋙ evalHom O x y) j₁ ▷ colimit (D ⋙ evalHom O y z)) :=
    MonoidalCategory.tensorHom_def' _ _
  rw [h1, Category.assoc]
  have hfac1 : (colimit.ι (D ⋙ evalHom O x y) j₁ ▷ colimit (D ⋙ evalHom O y z)) ≫
      filtCompHom D x y z = filtCompRight D x y z j₁ :=
    (isColimitOfPreserves (MonoidalCategory.tensorRight (colimit (D ⋙ evalHom O y z)))
      (colimit.isColimit (D ⋙ evalHom O x y))).fac _ j₁
  rw [hfac1]
  exact (isColimitOfPreserves (MonoidalCategory.tensorLeft ((D.obj j₁).Hom x y))
    (colimit.isColimit (D ⋙ evalHom O y z))).fac _ j₂

private lemma filtCompHom_ι (x y z : O) (j : J) :
    (colimit.ι (D ⋙ evalHom O x y) j ⊗ₘ colimit.ι (D ⋙ evalHom O y z) j) ≫
      filtCompHom D x y z =
    (D.obj j).compHom x y z ≫ colimit.ι (D ⋙ evalHom O x z) j := by
  rw [filtCompHom_ι₂, ← filtCompAtStage_eq D x y z (𝟙 j) (𝟙 j), D.map_id, id_map, id_map,
    tensorHom_id, id_whiskerRight, Category.id_comp]

private noncomputable def filtColimObj : FixedObjCat O where
  str :=
    { Hom x y := colimit (D ⋙ evalHom O x y)
      id x := (D.obj IsFiltered.nonempty.some).idHom x ≫
        colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some
      comp x y z := filtCompHom D x y z
      id_comp x y := by
        apply colimit.hom_ext; intro j
        have hid : (D.obj IsFiltered.nonempty.some).idHom x ≫
            colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some =
            (D.obj j).idHom x ≫ colimit.ι (D ⋙ evalHom O x x) j := by
          have w1 : (D.map (IsFiltered.leftToMax IsFiltered.nonempty.some j)).map x x ≫
              colimit.ι (D ⋙ evalHom O x x) _ =
              colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some :=
            colimit.w (D ⋙ evalHom O x x) _
          have w2 : (D.map (IsFiltered.rightToMax IsFiltered.nonempty.some j)).map x x ≫
              colimit.ι (D ⋙ evalHom O x x) _ = colimit.ι (D ⋙ evalHom O x x) j :=
            colimit.w (D ⋙ evalHom O x x) _
          rw [← w1, ← w2, ← Category.assoc, (D.map _).map_id, ← Category.assoc, (D.map _).map_id]
        rw [hid, Category.comp_id, MonoidalCategory.leftUnitor_inv_naturality_assoc,
          MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.comp_whiskerRight_assoc]
        dsimp only [Functor.comp_obj]
        rw [← MonoidalCategory.tensorHom_def_assoc, filtCompHom_ι,
          ← Category.assoc, ← Category.assoc, Category.assoc ((λ_ _).inv)]
        exact (congrArg (· ≫ colimit.ι (D ⋙ evalHom O x y) j)
          ((D.obj j).str.id_comp x y)).trans (Category.id_comp _)
      comp_id x y := by
        apply colimit.hom_ext; intro j
        have hid : (D.obj IsFiltered.nonempty.some).idHom y ≫
            colimit.ι (D ⋙ evalHom O y y) IsFiltered.nonempty.some =
            (D.obj j).idHom y ≫ colimit.ι (D ⋙ evalHom O y y) j := by
          have w1 : (D.map (IsFiltered.leftToMax IsFiltered.nonempty.some j)).map y y ≫
              colimit.ι (D ⋙ evalHom O y y) _ =
              colimit.ι (D ⋙ evalHom O y y) IsFiltered.nonempty.some :=
            colimit.w (D ⋙ evalHom O y y) _
          have w2 : (D.map (IsFiltered.rightToMax IsFiltered.nonempty.some j)).map y y ≫
              colimit.ι (D ⋙ evalHom O y y) _ = colimit.ι (D ⋙ evalHom O y y) j :=
            colimit.w (D ⋙ evalHom O y y) _
          rw [← w1, ← w2, ← Category.assoc, (D.map _).map_id, ← Category.assoc, (D.map _).map_id]
        rw [hid, Category.comp_id, MonoidalCategory.rightUnitor_inv_naturality_assoc,
          ← MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.whiskerLeft_comp_assoc]
        dsimp only [Functor.comp_obj]
        rw [← MonoidalCategory.tensorHom_def'_assoc, filtCompHom_ι,
          ← Category.assoc, ← Category.assoc, Category.assoc ((ρ_ _).inv)]
        exact (congrArg (· ≫ colimit.ι (D ⋙ evalHom O x y) j)
          ((D.obj j).str.comp_id x y)).trans (Category.id_comp _)
      assoc x y z w := by
        ext n p
        rcases p with ⟨a, b, c⟩
        let Exy : SSet.{u} ⥤ Type u := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
        obtain ⟨j₁, a₀, rfl⟩ := Types.jointly_surjective_of_isColimit
          (isColimitOfPreserves Exy (colimit.isColimit (D ⋙ evalHom O x y))) a
        obtain ⟨j₂, b₀, rfl⟩ := Types.jointly_surjective_of_isColimit
          (isColimitOfPreserves Exy (colimit.isColimit (D ⋙ evalHom O y z))) b
        obtain ⟨j₃, c₀, rfl⟩ := Types.jointly_surjective_of_isColimit
          (isColimitOfPreserves Exy (colimit.isColimit (D ⋙ evalHom O z w))) c
        let k₁₂ := IsFiltered.max j₁ j₂
        let k := IsFiltered.max k₁₂ j₃
        let u₁ : j₁ ⟶ k := IsFiltered.leftToMax j₁ j₂ ≫ IsFiltered.leftToMax k₁₂ j₃
        let u₂ : j₂ ⟶ k := IsFiltered.rightToMax j₁ j₂ ≫ IsFiltered.leftToMax k₁₂ j₃
        let u₃ : j₃ ⟶ k := IsFiltered.rightToMax k₁₂ j₃
        have ha : (colimit.ι (D ⋙ evalHom O x y) j₁).app n a₀ =
            (colimit.ι (D ⋙ evalHom O x y) k).app n (((D.map u₁).map x y).app n a₀) := by
          simpa using (ConcreteCategory.congr_hom
            (NatTrans.congr_app (colimit.w (D ⋙ evalHom O x y) u₁) n) a₀).symm
        have hb : (colimit.ι (D ⋙ evalHom O y z) j₂).app n b₀ =
            (colimit.ι (D ⋙ evalHom O y z) k).app n (((D.map u₂).map y z).app n b₀) := by
          simpa using (ConcreteCategory.congr_hom
            (NatTrans.congr_app (colimit.w (D ⋙ evalHom O y z) u₂) n) b₀).symm
        have hc : (colimit.ι (D ⋙ evalHom O z w) j₃).app n c₀ =
            (colimit.ι (D ⋙ evalHom O z w) k).app n (((D.map u₃).map z w).app n c₀) := by
          simpa using (ConcreteCategory.congr_hom
            (NatTrans.congr_app (colimit.w (D ⋙ evalHom O z w) u₃) n) c₀).symm
        let a' := ((D.map u₁).map x y).app n a₀
        let b' := ((D.map u₂).map y z).app n b₀
        let c' := ((D.map u₃).map z w).app n c₀
        have hl₁ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (filtCompHom_ι D x y z k) n)
          ((a', b') : ((D.obj k).Hom x y ⊗ (D.obj k).Hom y z).obj n)
        have hr₁ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (filtCompHom_ι D y z w k) n)
          ((b', c') : ((D.obj k).Hom y z ⊗ (D.obj k).Hom z w).obj n)
        have hl₂ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (filtCompHom_ι D x z w k) n)
          ((degComp (D.obj k) n a' b', c') : ((D.obj k).Hom x z ⊗ (D.obj k).Hom z w).obj n)
        have hr₂ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (filtCompHom_ι D x y w k) n)
          ((a', degComp (D.obj k) n b' c') : ((D.obj k).Hom x y ⊗ (D.obj k).Hom y w).obj n)
        change (filtCompHom D x z w).app n
            ((filtCompHom D x y z).app n
              ((colimit.ι (D ⋙ evalHom O x y) j₁).app n a₀,
               (colimit.ι (D ⋙ evalHom O y z) j₂).app n b₀),
             (colimit.ι (D ⋙ evalHom O z w) j₃).app n c₀) =
          (filtCompHom D x y w).app n
            ((colimit.ι (D ⋙ evalHom O x y) j₁).app n a₀,
             (filtCompHom D y z w).app n
              ((colimit.ι (D ⋙ evalHom O y z) j₂).app n b₀,
               (colimit.ι (D ⋙ evalHom O z w) j₃).app n c₀))
        rw [ha, hb, hc]
        simp only [NatTrans.comp_app] at hl₁ hr₁ hl₂ hr₂
        erw [hl₁, hr₁, hl₂, hr₂]
        exact congrArg ((colimit.ι (D ⋙ evalHom O x w) k).app n)
          (degComp_assoc (D.obj k) n a' b' c') }

private noncomputable def filtColimCocone : Cocone D where
  pt := filtColimObj D
  ι :=
    { app j :=
        { map x y := colimit.ι (D ⋙ evalHom O x y) j
          map_id x := by
            have w1 : (D.map (IsFiltered.leftToMax IsFiltered.nonempty.some j)).map x x ≫
                colimit.ι (D ⋙ evalHom O x x) _ =
                colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some :=
              colimit.w (D ⋙ evalHom O x x) _
            have w2 : (D.map (IsFiltered.rightToMax IsFiltered.nonempty.some j)).map x x ≫
                colimit.ι (D ⋙ evalHom O x x) _ = colimit.ι (D ⋙ evalHom O x x) j :=
              colimit.w (D ⋙ evalHom O x x) _
            change (D.obj j).idHom x ≫ colimit.ι (D ⋙ evalHom O x x) j =
              (D.obj IsFiltered.nonempty.some).idHom x ≫
                colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some
            rw [← w1, ← w2, ← Category.assoc, (D.map _).map_id, ← Category.assoc, (D.map _).map_id]
          map_comp x y z := (filtCompHom_ι D x y z j).symm }
      naturality _ _ u := hom_ext fun x y ↦ colimit.w (D ⋙ evalHom O x y) u }

private noncomputable def isColimitFiltColimCocone : IsColimit (filtColimCocone D) where
  desc s :=
    { map x y := colimit.desc (D ⋙ evalHom O x y) ((evalHom O x y).mapCocone s)
      map_id x := by
        change ((D.obj IsFiltered.nonempty.some).idHom x ≫
          colimit.ι (D ⋙ evalHom O x x) IsFiltered.nonempty.some) ≫ _ = _
        rw [Category.assoc, colimit.ι_desc]
        exact (s.ι.app IsFiltered.nonempty.some).map_id x
      map_comp x y z := by
        dsimp only [filtColimCocone, filtColimObj]
        apply (isColimitOfPreserves (MonoidalCategory.tensorRight (colimit (D ⋙ evalHom O y z)))
          (colimit.isColimit (D ⋙ evalHom O x y))).hom_ext
        intro j₁
        apply (isColimitOfPreserves (MonoidalCategory.tensorLeft ((D.obj j₁).Hom x y))
          (colimit.isColimit (D ⋙ evalHom O y z))).hom_ext
        intro j₂
        have hswap : ((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
            (colimit.ι (D ⋙ evalHom O x y) j₁ ▷ colimit (D ⋙ evalHom O y z)) =
            colimit.ι (D ⋙ evalHom O x y) j₁ ⊗ₘ colimit.ι (D ⋙ evalHom O y z) j₂ :=
          (MonoidalCategory.tensorHom_def' _ _).symm
        change ((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
            (colimit.ι (D ⋙ evalHom O x y) j₁ ▷ colimit (D ⋙ evalHom O y z)) ≫
              filtCompHom D x y z ≫
                colimit.desc (D ⋙ evalHom O x z) ((evalHom O x z).mapCocone s) =
          ((D.obj j₁).Hom x y ◁ colimit.ι (D ⋙ evalHom O y z) j₂) ≫
            (colimit.ι (D ⋙ evalHom O x y) j₁ ▷ colimit (D ⋙ evalHom O y z)) ≫
              (colimit.desc (D ⋙ evalHom O x y) ((evalHom O x y).mapCocone s) ⊗ₘ
                colimit.desc (D ⋙ evalHom O y z) ((evalHom O y z).mapCocone s)) ≫
                s.pt.compHom x y z
        rw [← Category.assoc, ← Category.assoc, hswap, ← Category.assoc,
          filtCompHom_ι₂ D x y z j₁ j₂]
        dsimp only [filtCompAtStage]
        rw [Category.assoc, Category.assoc, colimit.ι_desc]
        dsimp only [Functor.mapCocone_ι_app]
        rw [← Category.assoc, ← Category.assoc, hswap,
          MonoidalCategory.tensorHom_comp_tensorHom, colimit.ι_desc, colimit.ι_desc]
        dsimp only [Functor.mapCocone_ι_app]
        rw [Category.assoc, (s.ι.app (IsFiltered.max j₁ j₂)).map_comp, ← Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
        have w₁ := congrArg (fun φ : D.obj j₁ ⟶ s.pt ↦ φ.map x y)
          (s.w (IsFiltered.leftToMax j₁ j₂))
        have w₂ := congrArg (fun φ : D.obj j₂ ⟶ s.pt ↦ φ.map y z)
          (s.w (IsFiltered.rightToMax j₁ j₂))
        rw [← comp_map, ← comp_map, w₁, w₂] }
  fac s j := hom_ext fun x y ↦ colimit.ι_desc ((evalHom O x y).mapCocone s) j
  uniq s m hm := hom_ext fun x y ↦ by
    apply colimit.hom_ext; intro j
    rw [colimit.ι_desc]
    exact congrArg (fun φ : D.obj j ⟶ s.pt ↦ φ.map x y) (hm j)

end FilteredColimits

/-- For every `x y : O`, `evalHom O x y : FixedObjCat O ⥤ SSet.{u}` preserves `J`-colimits for
every `u`-small filtered category `J`. -/
noncomputable instance instPreservesColimitsOfShapeEvalHom (O : Type u) (x y : O)
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (evalHom O x y) where
  preservesColimit {D} :=
    preservesColimit_of_preserves_colimit_cocone (isColimitFiltColimCocone D)
      (IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ evalHom O x y))
        (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))

/-- For every `x y : O`, `evalHom O x y : FixedObjCat O ⥤ SSet.{u}` preserves all `u`-small
filtered colimits. -/
noncomputable instance instPreservesFilteredColimitsOfSizeEvalHom (O : Type u) (x y : O) :
    PreservesFilteredColimitsOfSize.{u, u} (evalHom O x y) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-! #### 3d. Free Single-Arrow Categories `freeArrowCatFunctor O x y ⊣ evalHom O x y` -/

section FreeArrow

/-- Quiver of degree-`n` generators for the free single-arrow category `freeArrowCat O x y K`. -/
structure SingleArrowQuiv (O : Type u) (x y : O) (K : SSet.{u})
    (n : SimplexCategoryᵒᵖ) where
  /-- Underlying object in `O`. -/
  obj : O

instance instQuiverSingleArrowQuiv (O : Type u) (x y : O) (K : SSet.{u})
    (n : SimplexCategoryᵒᵖ) : Quiver.{u} (SingleArrowQuiv.{u} O x y K n) where
  Hom a b := ULift.{u} (PLift (a.obj = x ∧ b.obj = y)) × K.obj n

/-- Simplicial transition functor on paths of `SingleArrowQuiv`. -/
@[expose] def freeArrowPathMap {O : Type u} {x y : O} {K : SSet.{u}}
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    Paths (SingleArrowQuiv.{u} O x y K m) ⥤ Paths (SingleArrowQuiv.{u} O x y K n) :=
  Paths.lift
    { obj := fun a ↦ (Paths.of (SingleArrowQuiv.{u} O x y K n)).obj ⟨a.obj⟩
      map := fun e ↦ (Paths.of (SingleArrowQuiv.{u} O x y K n)).map (e.1, K.map θ e.2) }

/-- Identity law for `freeArrowPathMap` on morphisms. -/
lemma freeArrowPathMap_id_map (O : Type u) (x y : O) (K : SSet.{u})
    (n : SimplexCategoryᵒᵖ) {a b : Paths (SingleArrowQuiv.{u} O x y K n)} (p : a ⟶ b) :
    (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) (𝟙 n)).map p = p :=
  eq_of_heq <| paths_map_heq
    (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) (𝟙 n))
    (𝟭 (Paths (SingleArrowQuiv.{u} O x y K n))) (fun _ ↦ rfl)
    (fun a b ⟨h, k⟩ ↦ heq_of_eq <| by
      have hk : K.map (𝟙 n) k = k := by rw [K.map_id]; rfl
      exact (Category.id_comp _).trans (congrArg (fun v ↦
        (Paths.of (SingleArrowQuiv.{u} O x y K n)).map
          ((h, v) : (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y K n) ⟶ ⟨b.obj⟩)) hk)) p

/-- Composition law for `freeArrowPathMap` on morphisms. -/
lemma freeArrowPathMap_comp_map (O : Type u) (x y : O) (K : SSet.{u})
    {l m n : SimplexCategoryᵒᵖ} (θ₁ : l ⟶ m) (θ₂ : m ⟶ n)
    {a b : Paths (SingleArrowQuiv.{u} O x y K l)} (p : a ⟶ b) :
    (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) (θ₁ ≫ θ₂)).map p =
      (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ₂).map
        ((freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ₁).map p) :=
  eq_of_heq <| paths_map_heq
    (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) (θ₁ ≫ θ₂))
    (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ₁ ⋙
      freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ₂) (fun _ ↦ rfl)
    (fun a b ⟨h, k⟩ ↦ heq_of_eq <| by
      have hk : K.map (θ₁ ≫ θ₂) k = K.map θ₂ (K.map θ₁ k) := by rw [K.map_comp]; rfl
      exact (Category.id_comp _).trans ((congrArg (fun v ↦
        (Paths.of (SingleArrowQuiv.{u} O x y K n)).map
          ((h, v) : (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y K n) ⟶ ⟨b.obj⟩)) hk).trans
        (Category.id_comp _).symm)) p

/-- The free fixed-object simplicial category `F_O(x, y, K)` on a single arrow space `K` from
`x` to `y` (handles both `x ≠ y` and `x = y` uniformly). -/
@[expose] def freeArrowCat (O : Type u) (x y : O) (K : SSet.{u}) : FixedObjCat O :=
  ofDegCat
    (fun n a b ↦ ((Paths.of (SingleArrowQuiv.{u} O x y K n)).obj ⟨a⟩) ⟶
      (Paths.of (SingleArrowQuiv.{u} O x y K n)).obj ⟨b⟩)
    (fun n a ↦ 𝟙 ((Paths.of (SingleArrowQuiv.{u} O x y K n)).obj ⟨a⟩))
    (fun _ _ _ _ f g ↦ f ≫ g)
    (fun _ _ _ f ↦ Category.id_comp f)
    (fun _ _ _ f ↦ Category.comp_id f)
    (fun _ _ _ _ _ f g h ↦ Category.assoc f g h)
    (fun {_ _} θ _ _ f ↦ (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ).map f)
    (fun n _ _ f ↦ freeArrowPathMap_id_map O x y K n f)
    (fun {_ _ _} θ₁ θ₂ _ _ f ↦ freeArrowPathMap_comp_map O x y K θ₁ θ₂ f)
    (fun {_ _} θ a ↦
      (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ).map_id
        ((Paths.of (SingleArrowQuiv.{u} O x y K _)).obj ⟨a⟩))
    (fun {_ _} θ _ _ _ f g ↦
      (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ).map_comp f g)

/-- Levelwise functor induced on paths by a map `f : K ⟶ L` of simplicial sets. -/
@[expose] def freeArrowMapDeg {O : Type u} {x y : O} {K L : SSet.{u}} (f : K ⟶ L)
    (n : SimplexCategoryᵒᵖ) :
    Paths (SingleArrowQuiv.{u} O x y K n) ⥤ Paths (SingleArrowQuiv.{u} O x y L n) :=
  Paths.lift
    { obj := fun a ↦ (Paths.of (SingleArrowQuiv.{u} O x y L n)).obj ⟨a.obj⟩
      map := fun e ↦ (Paths.of (SingleArrowQuiv.{u} O x y L n)).map (e.1, f.app n e.2) }

/-- Functor `F_O(x, y, -) : SSet.{u} ⥤ FixedObjCat O`, left adjoint to `evalHom O x y`. -/
@[expose] def freeArrowCatFunctor (O : Type u) (x y : O) : SSet.{u} ⥤ FixedObjCat O where
  obj K := freeArrowCat O x y K
  map {K L} f :=
    { map a b :=
        { app n := ↾fun p ↦ (freeArrowMapDeg (O := O) (x := x) (y := y) f n).map p
          naturality m n θ := by
            ext p
            exact eq_of_heq <| paths_map_heq
              (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ ⋙
                freeArrowMapDeg (O := O) (x := x) (y := y) f n)
              (freeArrowMapDeg (O := O) (x := x) (y := y) f m ⋙
                freeArrowPathMap (O := O) (x := x) (y := y) (K := L) θ)
              (fun _ ↦ rfl)
              (fun a b ⟨h, k⟩ ↦ heq_of_eq <| by
                have h1 : (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ ⋙
                    freeArrowMapDeg (O := O) (x := x) (y := y) f n).map
                    ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map (h, k)) =
                    (Paths.of (SingleArrowQuiv.{u} O x y L n)).map
                      ((h, f.app n (K.map θ k)) :
                        (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y L n) ⟶ ⟨b.obj⟩) := by
                  have hp : (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ).map
                      ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map (h, k)) =
                      (Paths.of (SingleArrowQuiv.{u} O x y K n)).map
                        ((h, K.map θ k) :
                          (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y K n) ⟶ ⟨b.obj⟩) :=
                    paths_lift_of_map _ _
                  exact (congrArg (freeArrowMapDeg (O := O) (x := x) (y := y) f n).map hp).trans
                    (paths_lift_of_map _ _)
                have h2 : (freeArrowMapDeg (O := O) (x := x) (y := y) f m ⋙
                    freeArrowPathMap (O := O) (x := x) (y := y) (K := L) θ).map
                    ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map (h, k)) =
                    (Paths.of (SingleArrowQuiv.{u} O x y L n)).map
                      ((h, L.map θ (f.app m k)) :
                        (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y L n) ⟶ ⟨b.obj⟩) := by
                  have hm : (freeArrowMapDeg (O := O) (x := x) (y := y) f m).map
                      ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map (h, k)) =
                      (Paths.of (SingleArrowQuiv.{u} O x y L m)).map
                        ((h, f.app m k) :
                          (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y L m) ⟶ ⟨b.obj⟩) :=
                    paths_lift_of_map _ _
                  exact (congrArg
                    (freeArrowPathMap (O := O) (x := x) (y := y) (K := L) θ).map hm).trans
                    (paths_lift_of_map _ _)
                exact h1.trans ((congrArg (fun v ↦
                  (Paths.of (SingleArrowQuiv.{u} O x y L n)).map
                    ((h, v) : (⟨a.obj⟩ : SingleArrowQuiv.{u} O x y L n) ⟶ ⟨b.obj⟩))
                  (NatTrans.naturality_apply f θ k)).trans h2.symm)) p }
      map_id a := by ext n _; exact (freeArrowMapDeg f n).map_id _
      map_comp a b c := by ext n p; exact (freeArrowMapDeg f n).map_comp p.1 p.2 }
  map_id K := hom_ext fun a b ↦ by
    ext n p
    exact eq_of_heq <| paths_map_heq
      (freeArrowMapDeg (O := O) (x := x) (y := y) (𝟙 K) n)
      (𝟭 (Paths (SingleArrowQuiv.{u} O x y K n))) (fun _ ↦ rfl)
      (fun a b ⟨h, k⟩ ↦ heq_of_eq (Category.id_comp _)) p
  map_comp {K L M} f g := hom_ext fun a b ↦ by
    ext n p
    exact eq_of_heq <| paths_map_heq
      (freeArrowMapDeg (O := O) (x := x) (y := y) (f ≫ g) n)
      (freeArrowMapDeg (O := O) (x := x) (y := y) f n ⋙
        freeArrowMapDeg (O := O) (x := x) (y := y) g n) (fun _ ↦ rfl)
      (fun a b ⟨h, k⟩ ↦ heq_of_eq rfl) p

private def freeArrowLiftDeg {O : Type u} {x y : O} {K : SSet.{u}} {C : FixedObjCat O}
    (φ : K ⟶ C.Hom x y) (n : SimplexCategoryᵒᵖ) :
    Paths (SingleArrowQuiv.{u} O x y K n) ⥤ DegCat C n :=
  Paths.lift
    { obj := fun a ↦ ⟨a.obj⟩
      map := fun {a b} e ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        rcases e with ⟨⟨⟨ha, hb⟩⟩, k⟩
        dsimp only at ha hb
        subst ha hb
        exact φ.app n k }

/-- Adjunction `freeArrowCatFunctor O x y ⊣ evalHom O x y`. -/
def freeArrowAdj (O : Type u) (x y : O) :
    freeArrowCatFunctor O x y ⊣ evalHom O x y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K C ↦
        { toFun := fun F ↦
            { app n := ↾fun k ↦
                (F.map x y).app n
                  ((Paths.of (SingleArrowQuiv.{u} O x y K n)).map
                    (ULift.up (PLift.up ⟨rfl, rfl⟩), k))
              naturality m n θ := by
                ext k
                have h := NatTrans.naturality_apply (F.map x y) θ
                  ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map
                    (ULift.up (PLift.up ⟨rfl, rfl⟩), k))
                change (F.map x y).app n
                    ((Paths.of (SingleArrowQuiv.{u} O x y K n)).map
                      (ULift.up (PLift.up ⟨rfl, rfl⟩), K.map θ k)) =
                  (C.Hom x y).map θ ((F.map x y).app m
                    ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map
                      (ULift.up (PLift.up ⟨rfl, rfl⟩), k)))
                exact (congrArg ((F.map x y).app n) (Category.id_comp _).symm).trans h }
          invFun := fun φ ↦
            { map a b :=
                { app n := ↾fun p ↦ (freeArrowLiftDeg φ n).map p
                  naturality m n θ := by
                    ext p
                    exact eq_of_heq <| paths_map_heq
                      (freeArrowPathMap (O := O) (x := x) (y := y) (K := K) θ ⋙
                        freeArrowLiftDeg φ n)
                      (freeArrowLiftDeg φ m ⋙ degMapFunctor C θ)
                      (fun _ ↦ rfl)
                      (fun a b e ↦ heq_of_eq <| by
                        rcases a with ⟨a⟩; rcases b with ⟨b⟩
                        rcases e with ⟨⟨⟨ha, hb⟩⟩, k⟩
                        dsimp only at ha hb
                        subst ha hb
                        have hp : (freeArrowPathMap (O := O) (x := a) (y := b) (K := K) θ).map
                            ((Paths.of (SingleArrowQuiv.{u} O a b K m)).map
                              (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                            (Paths.of (SingleArrowQuiv.{u} O a b K n)).map
                              ((ULift.up (PLift.up ⟨rfl, rfl⟩), K.map θ k) :
                                (⟨a⟩ : SingleArrowQuiv.{u} O a b K n) ⟶ ⟨b⟩) :=
                          paths_lift_of_map _ _
                        have h1 : (freeArrowPathMap (O := O) (x := a) (y := b) (K := K) θ ⋙
                            freeArrowLiftDeg φ n).map
                            ((Paths.of (SingleArrowQuiv.{u} O a b K m)).map
                              (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                            φ.app n (K.map θ k) :=
                          (congrArg (freeArrowLiftDeg φ n).map hp).trans (paths_lift_of_map _ _)
                        have h2 : (freeArrowLiftDeg φ m ⋙ degMapFunctor C θ).map
                            ((Paths.of (SingleArrowQuiv.{u} O a b K m)).map
                              (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                            (C.Hom a b).map θ (φ.app m k) :=
                          congrArg ((C.Hom a b).map θ) (paths_lift_of_map _ _)
                        exact h1.trans ((NatTrans.naturality_apply φ θ k).trans h2.symm)) p }
              map_id a := by ext n _; exact (freeArrowLiftDeg φ n).map_id _
              map_comp a b c := by ext n p; exact (freeArrowLiftDeg φ n).map_comp p.1 p.2 }
          left_inv := fun F ↦ hom_ext fun a b ↦ by
            ext n p
            exact eq_of_heq <| paths_map_heq
              (freeArrowLiftDeg
                { app := fun n ↦ ↾fun k ↦
                    (F.map x y).app n ((Paths.of (SingleArrowQuiv.{u} O x y K n)).map
                      (ULift.up (PLift.up ⟨rfl, rfl⟩), k))
                  naturality := fun m n θ ↦ by
                    ext k
                    have h := NatTrans.naturality_apply (F.map x y) θ
                      ((Paths.of (SingleArrowQuiv.{u} O x y K m)).map
                        (ULift.up (PLift.up ⟨rfl, rfl⟩), k))
                    exact (congrArg ((F.map x y).app n) (Category.id_comp _).symm).trans h } n)
              { obj := fun a : Paths (SingleArrowQuiv.{u} O x y K n) ↦ (⟨a.obj⟩ : DegCat C n)
                map := fun {a b} q ↦ (F.map a.obj b.obj).app n q
                map_id := fun a ↦ hom_degId F n a.obj
                map_comp := fun f₁ f₂ ↦ hom_degComp F n f₁ f₂ }
              (fun _ ↦ rfl)
              (fun a b e ↦ heq_of_eq <| by
                rcases a with ⟨a⟩; rcases b with ⟨b⟩
                rcases e with ⟨⟨⟨ha, hb⟩⟩, k⟩
                dsimp only at ha hb
                subst ha hb
                exact Category.id_comp _) p
          right_inv := fun φ ↦ by
            ext n k
            exact @Category.id_comp (DegCat C n) _ ⟨x⟩ ⟨y⟩ (φ.app n k) }
      homEquiv_naturality_left_symm := fun {K' K C} f φ ↦ hom_ext fun a b ↦ by
        ext n p
        exact eq_of_heq <| paths_map_heq
          (freeArrowLiftDeg (f ≫ φ) n)
          (freeArrowMapDeg (O := O) (x := x) (y := y) f n ⋙ freeArrowLiftDeg φ n)
          (fun _ ↦ rfl)
          (fun a b e ↦ heq_of_eq <| by
            rcases a with ⟨a⟩; rcases b with ⟨b⟩
            rcases e with ⟨⟨⟨ha, hb⟩⟩, k⟩
            dsimp only at ha hb
            subst ha hb
            have h1 : (freeArrowLiftDeg (f ≫ φ) n).map
                ((Paths.of (SingleArrowQuiv.{u} O a b K' n)).map
                  (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                (f ≫ φ).app n k :=
              paths_lift_of_map _ _
            have hm : (freeArrowMapDeg (O := O) (x := a) (y := b) f n).map
                ((Paths.of (SingleArrowQuiv.{u} O a b K' n)).map
                  (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                (Paths.of (SingleArrowQuiv.{u} O a b K n)).map
                  ((ULift.up (PLift.up ⟨rfl, rfl⟩), f.app n k) :
                    (⟨a⟩ : SingleArrowQuiv.{u} O a b K n) ⟶ ⟨b⟩) :=
              paths_lift_of_map _ _
            have h2 : (freeArrowMapDeg (O := O) (x := a) (y := b) f n ⋙
                freeArrowLiftDeg φ n).map
                ((Paths.of (SingleArrowQuiv.{u} O a b K' n)).map
                  (ULift.up (PLift.up ⟨rfl, rfl⟩), k)) =
                φ.app n (f.app n k) :=
              (congrArg (freeArrowLiftDeg φ n).map hm).trans (paths_lift_of_map _ _)
            exact h1.trans h2.symm) p
      homEquiv_naturality_right := fun _ _ ↦ by ext n k; rfl }

/-- Lifting characterization for `freeArrowCatFunctor O x y |>.map g`. -/
theorem hasLiftingProperty_freeArrow_iff {O : Type u} (x y : O)
    {A B : SSet.{u}} (g : A ⟶ B) {C D : FixedObjCat O} (p : C ⟶ D) :
    HasLiftingProperty ((freeArrowCatFunctor O x y).map g) p ↔
      HasLiftingProperty g (p.map x y) :=
  (freeArrowAdj O x y).hasLiftingProperty_iff g p

/-- If `K : SSet.{u}` is `ℵ₀`-presentable, then `freeArrowCat O x y K` is `ℵ₀`-presentable in
`FixedObjCat O`. -/
theorem isCardinalPresentable_freeArrowCat (O : Type u) (x y : O) (K : SSet.{u})
    [Fact (Cardinal.aleph0.{u}).IsRegular] [IsCardinalPresentable K Cardinal.aleph0.{u}] :
    IsCardinalPresentable (freeArrowCat O x y K) Cardinal.aleph0.{u} := by
  change IsCardinalPresentable ((freeArrowCatFunctor O x y).obj K) Cardinal.aleph0.{u}
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hc' : IsColimit ((evalHom O x y).mapCocone c) := isColimitOfPreserves (evalHom O x y) hc
  constructor
  · intro g
    obtain ⟨j, f, hf⟩ := IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{u} hc'
      ((freeArrowAdj O x y).homEquiv K c.pt g)
    refine ⟨j, ((freeArrowAdj O x y).homEquiv K (F.obj j)).symm f, ?_⟩
    apply ((freeArrowAdj O x y).homEquiv K c.pt).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hf
  · intro j f₁ f₂ hf
    have hf' : (freeArrowAdj O x y).homEquiv K (F.obj j) f₁ ≫
        ((evalHom O x y).mapCocone c).ι.app j =
      (freeArrowAdj O x y).homEquiv K (F.obj j) f₂ ≫
        ((evalHom O x y).mapCocone c).ι.app j := by
      rw [Functor.mapCocone_ι_app, ← Adjunction.homEquiv_naturality_right,
        ← Adjunction.homEquiv_naturality_right, hf]
    obtain ⟨j', a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc'
      ((freeArrowAdj O x y).homEquiv K (F.obj j) f₁)
      ((freeArrowAdj O x y).homEquiv K (F.obj j) f₂) hf'
    refine ⟨j', a, ((freeArrowAdj O x y).homEquiv K (F.obj j')).injective ?_⟩
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    exact ha

end FreeArrow

end FixedObjCat

end CategoryTheory.EnrichedCat
