module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Pi.Monoidal
public import Mathlib.CategoryTheory.Types.Basic

import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Categorical and Symmetric Monoidal Lax Equalizers

This module develops the category of lax equalizers (also known as inserters)
$\mathrm{LEq}(F, G)$ of a parallel pair of functors $F, G : \mathcal{C} \to \mathcal{D}$,
its symmetric monoidal structure, its creation and lifting of limits and colimits, and its
functoriality (including constant-family functors into indexed products).

An object of `CategoryTheory.LaxEqualizer F G` is a pair $(X, \varphi)$ consisting of an object
$X \in \mathcal{C}$ and a morphism $\varphi : F(X) \to G(X)$ in $\mathcal{D}$; a morphism
$(X, \varphi) \to (Y, \psi)$ is a morphism $f : X \to Y$ in $\mathcal{C}$ such that
$\psi \circ F(f) = G(f) \circ \varphi$.

When $\mathcal{C}$ and $\mathcal{D}$ are monoidal categories, $F$ is oplax monoidal, and $G$ is
lax monoidal, the lax equalizer carries a canonical monoidal structure with tensor unit
$(\mathbf{1}_{\mathcal{C}}, \varepsilon_G \circ \eta_F)$ and tensor product
$(X, \varphi) \otimes (Y, \psi) = (X \otimes Y, \mu_G(X, Y) \circ (\varphi \otimes \psi)
\circ \delta_F(X, Y))$, for which the forgetful functor
`CategoryTheory.LaxEqualizer.forget F G` is strong monoidal. When $\mathcal{C}$ and $\mathcal{D}$
are braided (respectively, symmetric) monoidal categories, $F$ is braided, and $G$ is lax
braided, `CategoryTheory.LaxEqualizer F G` inherits a braided (respectively, symmetric) monoidal
structure making `CategoryTheory.LaxEqualizer.forget F G` braided.

## Main declarations

- `CategoryTheory.LaxEqualizer`: the lax equalizer (inserter) category of parallel functors
  `F G : C ⥤ D`, together with `CategoryTheory.LaxEqualizer.Hom` and `Category` structure.
- `CategoryTheory.LaxEqualizer.forget`: the faithful, isomorphism-reflecting forgetful functor
  `LaxEqualizer F G ⥤ C`, with `CategoryTheory.LaxEqualizer.isoMk` and
  `CategoryTheory.LaxEqualizer.isIso_iff_isIso_forget`.
- `CategoryTheory.LaxEqualizer.equivInserter`: canonical equivalence of categories
  `LaxEqualizer F G ≌ Inserter F G` linking to Mathlib's `CategoryTheory.Inserter`.
- `CategoryTheory.LaxEqualizer.map`: functoriality of lax equalizers with respect to functors
  `H : C ⥤ C'`, `K : D ⥤ D'` and natural transformations `α : H ⋙ F' ⟶ F ⋙ K`,
  `β : G ⋙ K ⟶ H ⋙ G'`.
- `CategoryTheory.LaxEqualizer.constPi`: constant-family functor from `LaxEqualizer F G` into
  the indexed-product lax equalizer, together with its monoidal and braided instances when the
  ambient categories and functors are monoidal/braided.
- `CategoryTheory.LaxEqualizer.instMonoidalCategory`: monoidal structure on `LaxEqualizer F G`
  for oplax monoidal `F` and lax monoidal `G`, with `Functor.Monoidal (forget F G)`.
- `CategoryTheory.LaxEqualizer.instBraidedCategory` and
  `CategoryTheory.LaxEqualizer.instSymmetricCategory`: braided and symmetric monoidal structures
  on `LaxEqualizer F G` for braided `F` and lax braided `G`, with `Functor.Braided (forget F G)`.
- `CategoryTheory.LaxEqualizer.coneOfPreserves`,
  `CategoryTheory.LaxEqualizer.isLimitConeOfPreserves`,
  `CategoryTheory.LaxEqualizer.instCreatesLimitForget`: lifting and creation of limits preserved
  by `G`.
- `CategoryTheory.LaxEqualizer.coconeOfPreserves`,
  `CategoryTheory.LaxEqualizer.isColimitCoconeOfPreserves`,
  `CategoryTheory.LaxEqualizer.instCreatesColimitForget`: lifting and creation of colimits
  preserved by `F`.
- `CategoryTheory.LaxEqualizer.boolNotObj` and
  `CategoryTheory.LaxEqualizer.not_full_forget_id_type`: nontrivial positive object witness
  `(Bool, not)` and negative witness showing `forget (𝟭 (Type 0)) (𝟭 (Type 0))` is not full.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Basic

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The lax equalizer (inserter) category of a parallel pair of functors `F G : C ⥤ D`.
Objects are pairs `(obj, hom)` consisting of an object `obj : C` and a morphism
`hom : F.obj obj ⟶ G.obj obj` in `D`. -/
structure LaxEqualizer (F G : C ⥤ D) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The structure morphism `F.obj obj ⟶ G.obj obj` in `D`. -/
  hom : F.obj obj ⟶ G.obj obj

namespace LaxEqualizer

variable {F G : C ⥤ D}

/-- A morphism in `LaxEqualizer F G` from `X` to `Y` is a morphism `hom : X.obj ⟶ Y.obj` in `C`
intertwining the structure morphisms `X.hom` and `Y.hom`. -/
@[ext]
structure Hom (X Y : LaxEqualizer F G) where
  /-- The underlying morphism in `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- Naturality square `F.map hom ≫ Y.hom = X.hom ≫ G.map hom`. -/
  w : F.map hom ≫ Y.hom = X.hom ≫ G.map hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.w

/-- Category structure on `LaxEqualizer F G`. -/
@[simps]
instance instCategory : Category.{v₁} (LaxEqualizer F G) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [Functor.map_comp, Hom.w_assoc, Hom.w]⟩

@[ext]
lemma hom_ext {X Y : LaxEqualizer F G} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (F G)

/-- The forgetful functor `LaxEqualizer F G ⥤ C` sending `(X, φ)` to `X`. -/
@[simps]
def forget : LaxEqualizer F G ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- The structure morphisms of objects in `LaxEqualizer F G` assemble into a canonical natural
transformation `forget F G ⋙ F ⟶ forget F G ⋙ G`. -/
@[simps]
def natTrans : forget F G ⋙ F ⟶ forget F G ⋙ G where
  app X := X.hom
  naturality _ _ f := f.w

/-- The forgetful functor `forget F G` is faithful. -/
instance instFaithfulForget : (forget F G).Faithful where
  map_injective h := hom_ext h

variable {F G}

/-- Construct an isomorphism in `LaxEqualizer F G` from an isomorphism of underlying objects in `C`
whose forward direction intertwines the structure morphisms. -/
@[simps]
def isoMk {X Y : LaxEqualizer F G} (e : X.obj ≅ Y.obj)
    (h : F.map e.hom ≫ Y.hom = X.hom ≫ G.map e.hom := by cat_disch) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv :=
    ⟨e.inv, by
      rw [← F.mapIso_inv e, Iso.inv_comp_eq, F.mapIso_hom, ← Category.assoc, h,
        Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id, Category.comp_id]⟩

instance instIsIsoHom {X Y : LaxEqualizer F G} (f : X ⟶ Y) [IsIso f] : IsIso f.hom :=
  (forget F G).map_isIso f

@[simp]
lemma inv_hom {X Y : LaxEqualizer F G} (f : X ⟶ Y) [IsIso f] :
    (inv f).hom = inv f.hom := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← comp_hom, IsIso.hom_inv_id, id_hom]

/-- The forgetful functor `forget F G` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget F G).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have h_iso : IsIso f.hom := hf
    let e : X ≅ Y := isoMk (asIso f.hom) f.w
    have heq : f = e.hom := hom_ext rfl
    rw [heq]
    infer_instance

/-- A morphism in `LaxEqualizer F G` is an isomorphism if and only if its underlying morphism
under `forget F G` is an isomorphism in `C`. -/
theorem isIso_iff_isIso_forget {X Y : LaxEqualizer F G} (f : X ⟶ Y) :
    IsIso f ↔ IsIso ((forget F G).map f) :=
  (isIso_iff_of_reflects_iso f (forget F G)).symm

/-- Canonical equivalence of categories between `LaxEqualizer F G` and Mathlib's `Inserter F G`. -/
@[simps]
def equivInserter (F G : C ⥤ D) : LaxEqualizer F G ≌ Inserter F G where
  functor :=
    { obj := fun X ↦ ⟨X.hom⟩
      map := fun f ↦ ⟨f.hom, f.w⟩ }
  inverse :=
    { obj := fun X ↦ ⟨X.obj, X.hom⟩
      map := fun f ↦ ⟨f.hom, f.comm⟩ }
  unitIso := NatIso.ofComponents (fun X ↦ isoMk (Iso.refl X.obj) (by simp))
  counitIso := NatIso.ofComponents (fun X ↦ Inserter.mkIso (Iso.refl X.obj) (by simp))

end LaxEqualizer

end Basic

section Functoriality

namespace LaxEqualizer

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
variable {F G : C ⥤ D} {F' G' : C' ⥤ D'}

/-- Functoriality of lax equalizers: given functors `H : C ⥤ C'`, `K : D ⥤ D'` and natural
transformations `α : H ⋙ F' ⟶ F ⋙ K` and `β : G ⋙ K ⟶ H ⋙ G'`, send `(X, φ)` to
`(H(X), β_X ∘ K(φ) ∘ α_X)`. -/
@[simps]
def map {H : C ⥤ C'} {K : D ⥤ D'} (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ K ⟶ H ⋙ G') :
    LaxEqualizer F G ⥤ LaxEqualizer F' G' where
  obj X := ⟨H.obj X.obj, α.app X.obj ≫ K.map X.hom ≫ β.app X.obj⟩
  map f :=
    ⟨H.map f.hom, by
      dsimp only
      rw [← Category.assoc, ← Functor.comp_map, α.naturality, Category.assoc, Category.assoc,
        ← Functor.comp_map, Category.assoc, ← β.naturality]
      dsimp only [Functor.comp_obj, Functor.comp_map]
      rw [← K.map_comp_assoc, ← K.map_comp_assoc, f.w]⟩

/-- The induced functor `map α β` is faithful whenever `H` is faithful. -/
instance instFaithfulMap {H : C ⥤ C'} {K : D ⥤ D'} [H.Faithful]
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ K ⟶ H ⋙ G') : (map α β).Faithful where
  map_injective h := hom_ext (H.map_injective (congrArg Hom.hom h))

/-- The natural isomorphism `map α β ⋙ forget F' G' ≅ forget F G ⋙ H`. -/
@[simps!]
def mapCompForgetIso {H : C ⥤ C'} {K : D ⥤ D'}
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ K ⟶ H ⋙ G') :
    map α β ⋙ forget F' G' ≅ forget F G ⋙ H :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    change H.map f.hom ≫ 𝟙 _ = 𝟙 _ ≫ H.map f.hom
    rw [Category.comp_id, Category.id_comp])

/-- Constant-family functor from a single lax equalizer `LaxEqualizer F G` into the lax equalizer
of the pointwise functors `Functor.pi (fun _ : ι ↦ F)` and `Functor.pi (fun _ : ι ↦ G)` on the
product category `ι → C`. -/
@[simps]
def constPi (ι : Type w) (F G : C ⥤ D) :
    LaxEqualizer F G ⥤
      LaxEqualizer (Functor.pi (fun _ : ι ↦ F)) (Functor.pi (fun _ : ι ↦ G)) where
  obj X := ⟨fun _ ↦ X.obj, fun _ ↦ X.hom⟩
  map f := ⟨fun _ ↦ f.hom, by funext i; exact f.w⟩

/-- When the indexing type `ι` is nonempty, `constPi ι F G` is faithful. -/
instance instFaithfulConstPi (ι : Type w) [Nonempty ι] (F G : C ⥤ D) :
    (constPi ι F G).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hom_ext (congrFun (congrArg Hom.hom h) i)

end LaxEqualizer

end Functoriality

section Monoidal

namespace LaxEqualizer

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
variable {F G : C ⥤ D}

section MonoidalStructure

variable [F.OplaxMonoidal] [G.LaxMonoidal]

/-- Compatibility of the associator of `C` with the tensor structure morphisms in
`LaxEqualizer F G`. -/
lemma associator_w (X Y Z : LaxEqualizer F G) :
    F.map (α_ X.obj Y.obj Z.obj).hom ≫
        (δ F X.obj (Y.obj ⊗ Z.obj) ≫
          (X.hom ⊗ₘ (δ F Y.obj Z.obj ≫ (Y.hom ⊗ₘ Z.hom) ≫ μ G Y.obj Z.obj)) ≫
            μ G X.obj (Y.obj ⊗ Z.obj)) =
      (δ F (X.obj ⊗ Y.obj) Z.obj ≫
        ((δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ⊗ₘ Z.hom) ≫
          μ G (X.obj ⊗ Y.obj) Z.obj) ≫ G.map (α_ X.obj Y.obj Z.obj).hom := by
  have hL :
      δ F X.obj (Y.obj ⊗ Z.obj) ≫
          (X.hom ⊗ₘ (δ F Y.obj Z.obj ≫ (Y.hom ⊗ₘ Z.hom) ≫ μ G Y.obj Z.obj)) ≫
            μ G X.obj (Y.obj ⊗ Z.obj) =
        δ F X.obj (Y.obj ⊗ Z.obj) ≫ F.obj X.obj ◁ δ F Y.obj Z.obj ≫
          (X.hom ⊗ₘ (Y.hom ⊗ₘ Z.hom)) ≫ G.obj X.obj ◁ μ G Y.obj Z.obj ≫
            μ G X.obj (Y.obj ⊗ Z.obj) := by
    rw [tensorHom_def' X.hom, tensorHom_def' X.hom (Y.hom ⊗ₘ Z.hom)]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
  have hR :
      δ F (X.obj ⊗ Y.obj) Z.obj ≫
          ((δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ⊗ₘ Z.hom) ≫
            μ G (X.obj ⊗ Y.obj) Z.obj =
        δ F (X.obj ⊗ Y.obj) Z.obj ≫ δ F X.obj Y.obj ▷ F.obj Z.obj ≫
          ((X.hom ⊗ₘ Y.hom) ⊗ₘ Z.hom) ≫ μ G X.obj Y.obj ▷ G.obj Z.obj ≫
            μ G (X.obj ⊗ Y.obj) Z.obj := by
    rw [tensorHom_def _ Z.hom, tensorHom_def (X.hom ⊗ₘ Y.hom) Z.hom]
    simp only [comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc]
  rw [hL, hR]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (F.map (α_ X.obj Y.obj Z.obj).hom),
    ← Functor.OplaxMonoidal.associativity F X.obj Y.obj Z.obj]
  simp only [Category.assoc]
  rw [← associator_naturality_assoc X.hom Y.hom Z.hom]
  rw [← Functor.LaxMonoidal.associativity G X.obj Y.obj Z.obj]

/-- Compatibility of the left unitor of `C` with the unit and tensor structure morphisms in
`LaxEqualizer F G`. -/
lemma leftUnitor_w (X : LaxEqualizer F G) :
    F.map (λ_ X.obj).hom ≫ X.hom =
      (δ F (𝟙_ C) X.obj ≫ ((η F ≫ ε G) ⊗ₘ X.hom) ≫ μ G (𝟙_ C) X.obj) ≫
        G.map (λ_ X.obj).hom := by
  calc
    F.map (λ_ X.obj).hom ≫ X.hom
      = (δ F (𝟙_ C) X.obj ≫ η F ▷ F.obj X.obj ≫ (λ_ (F.obj X.obj)).hom) ≫ X.hom := by
          rw [Functor.OplaxMonoidal.left_unitality_hom]
    _ = δ F (𝟙_ C) X.obj ≫ η F ▷ F.obj X.obj ≫
          (𝟙_ D ◁ X.hom ≫ (λ_ (G.obj X.obj)).hom) := by
          simp only [Category.assoc, leftUnitor_naturality]
    _ = δ F (𝟙_ C) X.obj ≫ η F ▷ F.obj X.obj ≫ 𝟙_ D ◁ X.hom ≫
          ε G ▷ G.obj X.obj ≫ μ G (𝟙_ C) X.obj ≫ G.map (λ_ X.obj).hom := by
          rw [Functor.LaxMonoidal.left_unitality]
    _ = δ F (𝟙_ C) X.obj ≫ (η F ▷ F.obj X.obj ≫ ε G ▷ F.obj X.obj) ≫
          G.obj (𝟙_ C) ◁ X.hom ≫ μ G (𝟙_ C) X.obj ≫ G.map (λ_ X.obj).hom := by
          simp only [Category.assoc, ← whisker_exchange_assoc]
    _ = (δ F (𝟙_ C) X.obj ≫ ((η F ≫ ε G) ⊗ₘ X.hom) ≫ μ G (𝟙_ C) X.obj) ≫
          G.map (λ_ X.obj).hom := by
          simp only [tensorHom_def, comp_whiskerRight, Category.assoc]

/-- Compatibility of the right unitor of `C` with the unit and tensor structure morphisms in
`LaxEqualizer F G`. -/
lemma rightUnitor_w (X : LaxEqualizer F G) :
    F.map (ρ_ X.obj).hom ≫ X.hom =
      (δ F X.obj (𝟙_ C) ≫ (X.hom ⊗ₘ (η F ≫ ε G)) ≫ μ G X.obj (𝟙_ C)) ≫
        G.map (ρ_ X.obj).hom := by
  calc
    F.map (ρ_ X.obj).hom ≫ X.hom
      = (δ F X.obj (𝟙_ C) ≫ F.obj X.obj ◁ η F ≫ (ρ_ (F.obj X.obj)).hom) ≫ X.hom := by
          rw [Functor.OplaxMonoidal.right_unitality_hom]
    _ = δ F X.obj (𝟙_ C) ≫ F.obj X.obj ◁ η F ≫
          (X.hom ▷ 𝟙_ D ≫ (ρ_ (G.obj X.obj)).hom) := by
          simp only [Category.assoc, rightUnitor_naturality]
    _ = δ F X.obj (𝟙_ C) ≫ F.obj X.obj ◁ η F ≫ X.hom ▷ 𝟙_ D ≫
          G.obj X.obj ◁ ε G ≫ μ G X.obj (𝟙_ C) ≫ G.map (ρ_ X.obj).hom := by
          rw [Functor.LaxMonoidal.right_unitality]
    _ = δ F X.obj (𝟙_ C) ≫ X.hom ▷ F.obj (𝟙_ C) ≫
          (G.obj X.obj ◁ η F ≫ G.obj X.obj ◁ ε G) ≫
            μ G X.obj (𝟙_ C) ≫ G.map (ρ_ X.obj).hom := by
          simp only [Category.assoc, whisker_exchange_assoc]
    _ = (δ F X.obj (𝟙_ C) ≫ (X.hom ⊗ₘ (η F ≫ ε G)) ≫ μ G X.obj (𝟙_ C)) ≫
          G.map (ρ_ X.obj).hom := by
          simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The monoidal category structure data on `LaxEqualizer F G` when `F` is oplax monoidal and
`G` is lax monoidal. -/
@[simps tensorObj_obj tensorObj_hom tensorUnit_obj tensorUnit_hom
  whiskerLeft_hom whiskerRight_hom tensorHom_hom]
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (LaxEqualizer F G) where
  tensorObj X Y :=
    ⟨X.obj ⊗ Y.obj, δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj⟩
  whiskerLeft X {Y₁ Y₂} f :=
    ⟨X.obj ◁ f.hom, by
      dsimp only
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
      have hcomm :
          F.obj X.obj ◁ F.map f.hom ≫ (X.hom ⊗ₘ Y₂.hom) =
            (X.hom ⊗ₘ Y₁.hom) ≫ G.obj X.obj ◁ G.map f.hom := by
        rw [tensorHom_def', tensorHom_def, ← MonoidalCategory.whiskerLeft_comp_assoc, f.w,
          MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange, Category.assoc,
          ← whisker_exchange_assoc]
      rw [← Category.assoc (F.obj X.obj ◁ F.map f.hom), hcomm, Category.assoc,
        Functor.LaxMonoidal.μ_natural_right, Category.assoc, Category.assoc]⟩
  whiskerRight {X₁ X₂} f Y :=
    ⟨f.hom ▷ Y.obj, by
      dsimp only
      rw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
      have hcomm :
          F.map f.hom ▷ F.obj Y.obj ≫ (X₂.hom ⊗ₘ Y.hom) =
            (X₁.hom ⊗ₘ Y.hom) ≫ G.map f.hom ▷ G.obj Y.obj := by
        rw [tensorHom_def, tensorHom_def', ← comp_whiskerRight_assoc, f.w,
          comp_whiskerRight_assoc, ← whisker_exchange, Category.assoc,
          whisker_exchange_assoc]
      rw [← Category.assoc (F.map f.hom ▷ F.obj Y.obj), hcomm, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left, Category.assoc, Category.assoc]⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    ⟨f.hom ⊗ₘ g.hom, by
      dsimp only
      rw [← Functor.OplaxMonoidal.δ_natural_assoc,
        ← Category.assoc (F.map f.hom ⊗ₘ F.map g.hom),
        tensorHom_comp_tensorHom, f.w, g.w, ← tensorHom_comp_tensorHom, Category.assoc,
        Functor.LaxMonoidal.μ_natural, Category.assoc, Category.assoc]⟩
  tensorUnit := ⟨𝟙_ C, η F ≫ ε G⟩
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (associator_w X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (leftUnitor_w X)
  rightUnitor X := isoMk (ρ_ X.obj) (rightUnitor_w X)

@[simp]
lemma associator_hom_hom (X Y Z : LaxEqualizer F G) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

@[simp]
lemma associator_inv_hom (X Y Z : LaxEqualizer F G) :
    (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv :=
  rfl

@[simp]
lemma leftUnitor_hom_hom (X : LaxEqualizer F G) :
    (λ_ X).hom.hom = (λ_ X.obj).hom :=
  rfl

@[simp]
lemma leftUnitor_inv_hom (X : LaxEqualizer F G) :
    (λ_ X).inv.hom = (λ_ X.obj).inv :=
  rfl

@[simp]
lemma rightUnitor_hom_hom (X : LaxEqualizer F G) :
    (ρ_ X).hom.hom = (ρ_ X.obj).hom :=
  rfl

@[simp]
lemma rightUnitor_inv_hom (X : LaxEqualizer F G) :
    (ρ_ X).inv.hom = (ρ_ X.obj).inv :=
  rfl

/-- The monoidal category structure on `LaxEqualizer F G` when `F` is oplax monoidal and `G` is
lax monoidal. -/
instance instMonoidalCategory : MonoidalCategory.{v₁} (LaxEqualizer F G) where
  tensorHom_def f g := hom_ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := hom_ext (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := hom_ext (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := hom_ext (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    hom_ext (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon W X Y Z := hom_ext (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := hom_ext (MonoidalCategory.triangle X.obj Y.obj)

/-- The forgetful functor `forget F G : LaxEqualizer F G ⥤ C` is strictly (hence strongly)
monoidal. -/
instance instMonoidalForget : (forget F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun X Y ↦ Iso.refl (X.obj ⊗ Y.obj)
      μIso_hom_natural_left := fun f X' ↦ by
        change f.hom ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ X'.obj
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun X' f ↦ by
        change X'.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.hom
        rw [Category.comp_id, Category.id_comp]
      associativity := fun X Y Z ↦ by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp
      left_unitality := fun X ↦ by
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
        simp
      right_unitality := fun X ↦ by
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
        simp }

@[simp]
lemma forget_ε : ε (forget F G) = 𝟙 (𝟙_ C) :=
  rfl

@[simp]
lemma forget_η : η (forget F G) = 𝟙 (𝟙_ C) :=
  rfl

@[simp]
lemma forget_μ (X Y : LaxEqualizer F G) : μ (forget F G) X Y = 𝟙 (X.obj ⊗ Y.obj) :=
  rfl

@[simp]
lemma forget_δ (X Y : LaxEqualizer F G) : δ (forget F G) X Y = 𝟙 (X.obj ⊗ Y.obj) :=
  rfl

/-- The constant-family functor `constPi ι F G` is strong monoidal. -/
instance instMonoidalConstPi (ι : Type w) : (constPi ι F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        isoMk (Iso.refl (fun _ : ι ↦ 𝟙_ C)) (by
          funext _
          change F.map (𝟙 (𝟙_ C)) ≫ (η F ≫ ε G) =
            (η F ≫ ε G) ≫ G.map (𝟙 (𝟙_ C))
          simp)
      μIso := fun X Y ↦
        isoMk (Iso.refl (fun _ : ι ↦ X.obj ⊗ Y.obj)) (by
          funext _
          change F.map (𝟙 (X.obj ⊗ Y.obj)) ≫
              (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) =
            (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ≫
              G.map (𝟙 (X.obj ⊗ Y.obj))
          simp)
      μIso_hom_natural_left := fun f X' ↦ by
        apply hom_ext; funext _
        change f.hom ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ X'.obj
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun X' f ↦ by
        apply hom_ext; funext _
        change X'.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.hom
        rw [Category.comp_id, Category.id_comp]
      associativity := fun X Y Z ↦ by
        apply hom_ext; funext _
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp
      left_unitality := fun X ↦ by
        apply hom_ext; funext _
        change (λ_ X.obj).hom = 𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom
        simp
      right_unitality := fun X ↦ by
        apply hom_ext; funext _
        change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.obj).hom
        simp }

end MonoidalStructure

section BraidedStructure

variable [BraidedCategory C] [BraidedCategory D] [F.Braided] [G.LaxBraided]

/-- Compatibility of the braiding of `C` with the tensor structure morphisms in
`LaxEqualizer F G`. -/
lemma braiding_w (X Y : LaxEqualizer F G) :
    F.map (β_ X.obj Y.obj).hom ≫
        (δ F Y.obj X.obj ≫ (Y.hom ⊗ₘ X.hom) ≫ μ G Y.obj X.obj) =
      (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ≫
        G.map (β_ X.obj Y.obj).hom := by
  calc
    F.map (β_ X.obj Y.obj).hom ≫
        (δ F Y.obj X.obj ≫ (Y.hom ⊗ₘ X.hom) ≫ μ G Y.obj X.obj)
      = (F.map (β_ X.obj Y.obj).hom ≫ δ F Y.obj X.obj) ≫
          (Y.hom ⊗ₘ X.hom) ≫ μ G Y.obj X.obj := by
          simp only [Category.assoc]
    _ = (δ F X.obj Y.obj ≫ (β_ (F.obj X.obj) (F.obj Y.obj)).hom) ≫
          (Y.hom ⊗ₘ X.hom) ≫ μ G Y.obj X.obj := by
          rw [← Functor.δ_braiding F X.obj Y.obj]
    _ = δ F X.obj Y.obj ≫ ((X.hom ⊗ₘ Y.hom) ≫ (β_ (G.obj X.obj) (G.obj Y.obj)).hom) ≫
          μ G Y.obj X.obj := by
          simp only [Category.assoc, braiding_naturality]
    _ = (δ F X.obj Y.obj ≫ (X.hom ⊗ₘ Y.hom) ≫ μ G X.obj Y.obj) ≫
          G.map (β_ X.obj Y.obj).hom := by
          simp only [Category.assoc, ← Functor.LaxBraided.braided]

/-- Braided monoidal category structure on `LaxEqualizer F G` when `C` and `D` are braided,
`F` is braided, and `G` is lax braided. -/
instance instBraidedCategory : BraidedCategory (LaxEqualizer F G) :=
  BraidedCategory.ofFaithful (forget F G)
    (fun X Y ↦ isoMk (β_ X.obj Y.obj) (braiding_w X Y))
    (fun X Y ↦ by
      change 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom =
        (β_ X.obj Y.obj).hom ≫ 𝟙 (Y.obj ⊗ X.obj)
      rw [Category.id_comp, Category.comp_id])

@[simp]
lemma braiding_hom_hom (X Y : LaxEqualizer F G) :
    (β_ X Y).hom.hom = (β_ X.obj Y.obj).hom :=
  rfl

@[simp]
lemma braiding_inv_hom (X Y : LaxEqualizer F G) :
    (β_ X Y).inv.hom = (β_ X.obj Y.obj).inv :=
  rfl

/-- The forgetful functor `forget F G` is braided. -/
instance instBraidedForget : (forget F G).Braided where
  braided X Y := by
    change 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom =
      (β_ X.obj Y.obj).hom ≫ 𝟙 (Y.obj ⊗ X.obj)
    rw [Category.id_comp, Category.comp_id]

/-- The constant-family functor `constPi ι F G` is braided. -/
instance instBraidedConstPi (ι : Type w) : (constPi ι F G).Braided where
  braided X Y := by
    apply hom_ext; funext _
    change 𝟙 (X.obj ⊗ Y.obj) ≫ (β_ X.obj Y.obj).hom =
      (β_ X.obj Y.obj).hom ≫ 𝟙 (Y.obj ⊗ X.obj)
    rw [Category.id_comp, Category.comp_id]

end BraidedStructure

section SymmetricStructure

variable [SymmetricCategory C] [SymmetricCategory D] [F.Braided] [G.LaxBraided]

/-- Symmetric monoidal category structure on `LaxEqualizer F G` when `C` and `D` are symmetric
monoidal, `F` is braided, and `G` is lax braided. -/
instance instSymmetricCategory : SymmetricCategory (LaxEqualizer F G) :=
  SymmetricCategory.ofFaithful (forget F G)

end SymmetricStructure

end LaxEqualizer

end Monoidal

section LimitsAndColimits

namespace LaxEqualizer

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : Type w} [Category.{w'} J]
variable {F G : C ⥤ D}

section Limits

/-- Auxiliary cone in `D` used to lift a limit cone from `C` to `LaxEqualizer F G`. -/
def limitAuxCone {K : J ⥤ LaxEqualizer F G} (c : Cone (K ⋙ forget F G)) :
    Cone ((K ⋙ forget F G) ⋙ G) :=
  (Cone.postcompose (Functor.whiskerLeft K (natTrans F G))).obj (F.mapCone c)

/-- Given a diagram `K : J ⥤ LaxEqualizer F G` and a limit cone `c` for `K ⋙ forget F G`
preserved by `G`, lift `c` to a cone over `K` in `LaxEqualizer F G`. -/
@[implicit_reducible, simps! pt_obj π_app_hom]
noncomputable def coneOfPreserves {K : J ⥤ LaxEqualizer F G}
    [PreservesLimit (K ⋙ forget F G) G]
    {c : Cone (K ⋙ forget F G)} (hc : IsLimit c) : Cone K where
  pt :=
    { obj := c.pt
      hom := (isLimitOfPreserves G hc).lift (limitAuxCone c) }
  π :=
    { app := fun j ↦
        { hom := c.π.app j
          w := ((isLimitOfPreserves G hc).fac (limitAuxCone c) j).symm }
      naturality := fun j₁ j₂ u ↦ by
        apply hom_ext
        have hw : c.π.app j₁ ≫ (K.map u).hom = c.π.app j₂ := c.w u
        change 𝟙 c.pt ≫ c.π.app j₂ = c.π.app j₁ ≫ (K.map u).hom
        exact (Category.id_comp _).trans hw.symm }

@[reassoc (attr := simp)]
lemma coneOfPreserves_pt_hom_comp_map_π {K : J ⥤ LaxEqualizer F G}
    [PreservesLimit (K ⋙ forget F G) G]
    {c : Cone (K ⋙ forget F G)} (hc : IsLimit c) (j : J) :
    (coneOfPreserves hc).pt.hom ≫ G.map (c.π.app j) = F.map (c.π.app j) ≫ (K.obj j).hom :=
  ((coneOfPreserves hc).π.app j).w.symm

/-- The lifted cone `coneOfPreserves hc` is a limit cone in `LaxEqualizer F G`. -/
noncomputable def isLimitConeOfPreserves {K : J ⥤ LaxEqualizer F G}
    [PreservesLimit (K ⋙ forget F G) G]
    {c : Cone (K ⋙ forget F G)} (hc : IsLimit c) :
    IsLimit (coneOfPreserves hc) where
  lift s :=
    { hom := hc.lift ((forget F G).mapCone s)
      w := by
        apply (isLimitOfPreserves G hc).hom_ext
        intro j
        let l : s.pt.obj ⟶ c.pt := hc.lift ((forget F G).mapCone s)
        let πj : c.pt ⟶ (K.obj j).obj := c.π.app j
        have hfac : l ≫ πj = (s.π.app j).hom := hc.fac ((forget F G).mapCone s) j
        have hpt : (coneOfPreserves hc).pt.hom ≫ G.map πj = F.map πj ≫ (K.obj j).hom :=
          coneOfPreserves_pt_hom_comp_map_π hc j
        change (F.map l ≫ (coneOfPreserves hc).pt.hom) ≫ G.map πj =
          (s.pt.hom ≫ G.map l) ≫ G.map πj
        rw [Category.assoc, Category.assoc, hpt, ← F.map_comp_assoc, ← G.map_comp, hfac]
        exact (s.π.app j).w }
  fac s j := by
    apply hom_ext
    exact dsimp% hc.fac ((forget F G).mapCone s) j
  uniq s m hm := by
    apply hom_ext
    apply hc.hom_ext
    intro j
    have hfac : hc.lift ((forget F G).mapCone s) ≫ c.π.app j = (s.π.app j).hom :=
      hc.fac ((forget F G).mapCone s) j
    have hmj : m.hom ≫ c.π.app j = (s.π.app j).hom := congrArg Hom.hom (hm j)
    exact hmj.trans hfac.symm

/-- When `G` preserves the limit of `K ⋙ forget F G`, the forgetful functor `forget F G` creates
the limit of `K`. -/
noncomputable instance instCreatesLimitForget (K : J ⥤ LaxEqualizer F G)
    [PreservesLimit (K ⋙ forget F G) G] : CreatesLimit K (forget F G) :=
  createsLimitOfReflectsIso fun c hc ↦
    { liftedCone := coneOfPreserves hc
      validLift :=
        Cone.ext (Iso.refl c.pt) (fun j ↦ (Category.id_comp (c.π.app j)).symm)
      makesLimit := isLimitConeOfPreserves hc }

/-- When `G` preserves limits of shape `J`, `forget F G` creates limits of shape `J`. -/
noncomputable instance instCreatesLimitsOfShapeForget [PreservesLimitsOfShape J G] :
    CreatesLimitsOfShape J (forget F G) where

/-- When `C` has limits of shape `J` and `G` preserves them, `LaxEqualizer F G` has limits of
shape `J`. -/
instance instHasLimitsOfShape [HasLimitsOfShape J C] [PreservesLimitsOfShape J G] :
    HasLimitsOfShape J (LaxEqualizer F G) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget F G)

end Limits

section Colimits

/-- Auxiliary cocone in `D` used to lift a colimit cocone from `C` to `LaxEqualizer F G`. -/
def colimitAuxCocone {K : J ⥤ LaxEqualizer F G} (c : Cocone (K ⋙ forget F G)) :
    Cocone ((K ⋙ forget F G) ⋙ F) :=
  (Cocone.precompose (Functor.whiskerLeft K (natTrans F G))).obj (G.mapCocone c)

/-- Given a diagram `K : J ⥤ LaxEqualizer F G` and a colimit cocone `c` for `K ⋙ forget F G`
preserved by `F`, lift `c` to a cocone under `K` in `LaxEqualizer F G`. -/
@[implicit_reducible, simps! pt_obj ι_app_hom]
noncomputable def coconeOfPreserves {K : J ⥤ LaxEqualizer F G}
    [PreservesColimit (K ⋙ forget F G) F]
    {c : Cocone (K ⋙ forget F G)} (hc : IsColimit c) : Cocone K where
  pt :=
    { obj := c.pt
      hom := (isColimitOfPreserves F hc).desc (colimitAuxCocone c) }
  ι :=
    { app := fun j ↦
        { hom := c.ι.app j
          w := (isColimitOfPreserves F hc).fac (colimitAuxCocone c) j }
      naturality := fun j₁ j₂ u ↦ by
        apply hom_ext
        have hw : (K.map u).hom ≫ c.ι.app j₂ = c.ι.app j₁ := c.w u
        simpa using hw }

@[reassoc (attr := simp)]
lemma map_ι_comp_coconeOfPreserves_pt_hom {K : J ⥤ LaxEqualizer F G}
    [PreservesColimit (K ⋙ forget F G) F]
    {c : Cocone (K ⋙ forget F G)} (hc : IsColimit c) (j : J) :
    F.map (c.ι.app j) ≫ (coconeOfPreserves hc).pt.hom = (K.obj j).hom ≫ G.map (c.ι.app j) :=
  ((coconeOfPreserves hc).ι.app j).w

/-- The lifted cocone `coconeOfPreserves hc` is a colimit cocone in `LaxEqualizer F G`. -/
noncomputable def isColimitCoconeOfPreserves {K : J ⥤ LaxEqualizer F G}
    [PreservesColimit (K ⋙ forget F G) F]
    {c : Cocone (K ⋙ forget F G)} (hc : IsColimit c) :
    IsColimit (coconeOfPreserves hc) where
  desc s :=
    { hom := hc.desc ((forget F G).mapCocone s)
      w := by
        apply (isColimitOfPreserves F hc).hom_ext
        intro j
        let d : c.pt ⟶ s.pt.obj := hc.desc ((forget F G).mapCocone s)
        let ιj : (K.obj j).obj ⟶ c.pt := c.ι.app j
        have hfac : ιj ≫ d = (s.ι.app j).hom := hc.fac ((forget F G).mapCocone s) j
        have hpt : F.map ιj ≫ (coconeOfPreserves hc).pt.hom = (K.obj j).hom ≫ G.map ιj :=
          map_ι_comp_coconeOfPreserves_pt_hom hc j
        change F.map ιj ≫ (F.map d ≫ s.pt.hom) =
          F.map ιj ≫ ((coconeOfPreserves hc).pt.hom ≫ G.map d)
        rw [← F.map_comp_assoc, ← Category.assoc, hpt, Category.assoc, ← G.map_comp, hfac]
        exact (s.ι.app j).w }
  fac s j := by
    apply hom_ext
    exact dsimp% hc.fac ((forget F G).mapCocone s) j
  uniq s m hm := by
    apply hom_ext
    apply hc.hom_ext
    intro j
    have hfac : c.ι.app j ≫ hc.desc ((forget F G).mapCocone s) = (s.ι.app j).hom :=
      hc.fac ((forget F G).mapCocone s) j
    have hmj : c.ι.app j ≫ m.hom = (s.ι.app j).hom := congrArg Hom.hom (hm j)
    exact hmj.trans hfac.symm

/-- When `F` preserves the colimit of `K ⋙ forget F G`, the forgetful functor `forget F G`
creates the colimit of `K`. -/
noncomputable instance instCreatesColimitForget (K : J ⥤ LaxEqualizer F G)
    [PreservesColimit (K ⋙ forget F G) F] : CreatesColimit K (forget F G) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := coconeOfPreserves hc
      validLift :=
        Cocone.ext (Iso.refl c.pt) (fun j ↦ Category.comp_id (c.ι.app j))
      makesColimit := isColimitCoconeOfPreserves hc }

/-- When `F` preserves colimits of shape `J`, `forget F G` creates colimits of shape `J`. -/
noncomputable instance instCreatesColimitsOfShapeForget [PreservesColimitsOfShape J F] :
    CreatesColimitsOfShape J (forget F G) where

/-- When `C` has colimits of shape `J` and `F` preserves them, `LaxEqualizer F G` has colimits of
shape `J`. -/
instance instHasColimitsOfShape [HasColimitsOfShape J C] [PreservesColimitsOfShape J F] :
    HasColimitsOfShape J (LaxEqualizer F G) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget F G)

end Colimits

end LaxEqualizer

end LimitsAndColimits

section Witnesses

namespace LaxEqualizer

/-- Positive nontrivial witness in `LaxEqualizer (𝟭 (Type 0)) (𝟭 (Type 0))`: the two-element
type `Bool` equipped with boolean negation `not`. -/
def boolNotObj : LaxEqualizer (𝟭 (Type 0)) (𝟭 (Type 0)) :=
  ⟨Bool, TypeCat.ofHom Bool.not⟩

/-- The two-element type `Bool` equipped with the identity endomorphism, used together with
`boolNotObj` to separate `forget` from full functors. -/
def boolIdObj : LaxEqualizer (𝟭 (Type 0)) (𝟭 (Type 0)) :=
  ⟨Bool, 𝟙 Bool⟩

/-- The structure morphism of `boolNotObj` is nontrivial (distinct from the identity on `Bool`). -/
theorem boolNotObj_hom_ne_id : boolNotObj.hom ≠ 𝟙 Bool := by
  intro h
  have hfalse : (boolNotObj.hom : Bool → Bool) false = (𝟙 Bool : Bool → Bool) false :=
    congrFun (congrArg (fun f : Bool ⟶ Bool ↦ (f : Bool → Bool)) h) false
  exact Bool.noConfusion hfalse

/-- Negative witness: the forgetful functor `forget (𝟭 (Type 0)) (𝟭 (Type 0))` is not full,
because `𝟙 Bool : boolIdObj.obj ⟶ boolNotObj.obj` does not commute with `𝟙 Bool` and
`Bool.not`. -/
theorem not_full_forget_id_type : ¬ (forget (𝟭 (Type 0)) (𝟭 (Type 0))).Full := by
  intro hfull
  obtain ⟨f, hf⟩ := hfull.map_surjective (X := boolIdObj) (Y := boolNotObj) (𝟙 Bool)
  have hw := f.w
  change f.hom ≫ boolNotObj.hom = boolIdObj.hom ≫ f.hom at hw
  have hhom : f.hom = 𝟙 Bool := hf
  rw [hhom] at hw
  have hfalse :
      ((𝟙 Bool ≫ boolNotObj.hom : Bool ⟶ Bool) : Bool → Bool) false =
        ((boolIdObj.hom ≫ 𝟙 Bool : Bool ⟶ Bool) : Bool → Bool) false :=
    congrFun (congrArg (fun g : Bool ⟶ Bool ↦ (g : Bool → Bool)) hw) false
  exact Bool.noConfusion hfalse

end LaxEqualizer

end Witnesses

end CategoryTheory
