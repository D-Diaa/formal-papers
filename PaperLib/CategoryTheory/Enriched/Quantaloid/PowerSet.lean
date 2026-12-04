module

public import PaperLib.CategoryTheory.Dagger.Monoidal
public import PaperLib.CategoryTheory.Enriched.Quantaloid.LocallyPosetal

/-!
# The Power-Set Quantaloid (Free Quantaloid) of a Category

This module formalizes the power-set category `PowerSet C` ($\mathcal{P}[\mathbf{C}]$) of a
category `C` (also known as the free quantaloid on `C`), whose objects are those of `C`, whose
morphisms `A ⟶ B` are subsets (`Set (A ⟶ B)`) of hom-sets of `C`, and whose local partial order
is subset inclusion, forming a complete-lattice-enriched `LocallyPosetal` `2`-category
(quantaloid), all under standard Lean axioms.

When `C` is equipped with monoidal, braided, symmetric, rigid/compact closed, or dagger
structure, `PowerSet C` canonically inherits `MonoidalCategory`, `BraidedCategory`,
`SymmetricCategory`, `RightRigidCategory`, `LeftRigidCategory`, `RigidCategory`, `DaggerCategory`,
`DaggerMonoidalCategory`, `DaggerBraidedCategory`, `DaggerCompactClosed`, `LocallyPosetalMonoidal`,
and `LocallyPosetalDagger` instances, together with singleton inclusion
`PowerSet.singletonFunctor` and monoidal-singleton preservation lemmas.

## Main definitions

- `PaperLib.CategoryTheory.PowerSet`: wrapper around `C` carrying the power-set `2`-category
  structure, with `Hom A B := PowerSet.Hom A B` wrapping `Set (A.as ⟶ B.as)`.
- `PaperLib.CategoryTheory.PowerSet.singleton`, `PaperLib.CategoryTheory.PowerSet.singletonOf`,
  `PaperLib.CategoryTheory.PowerSet.singletonFunctor`: singleton subset injection `{f}` as a
  faithful functor `C ⥤ PowerSet C`.
- `PaperLib.CategoryTheory.PowerSet.subsetTensor`: elementwise tensor product of hom-subsets.

## Main results

- `PaperLib.CategoryTheory.PowerSet.instCompleteLatticeHom`,
  `PaperLib.CategoryTheory.PowerSet.instLocallyPosetal`,
  `PaperLib.CategoryTheory.PowerSet.comp_iSup_left`,
  `PaperLib.CategoryTheory.PowerSet.comp_iSup_right`: complete-lattice hom-posets, monotone
  relational-style composition, and arbitrary-join distributivity.
- `PaperLib.CategoryTheory.PowerSet.instMonoidalCategory`,
  `PaperLib.CategoryTheory.PowerSet.instBraidedCategory`,
  `PaperLib.CategoryTheory.PowerSet.instSymmetricCategory`,
  `PaperLib.CategoryTheory.PowerSet.instHasRightDual`,
  `PaperLib.CategoryTheory.PowerSet.instHasLeftDual`,
  `PaperLib.CategoryTheory.PowerSet.instRightRigidCategory`,
  `PaperLib.CategoryTheory.PowerSet.instLeftRigidCategory`,
  `PaperLib.CategoryTheory.PowerSet.instRigidCategory`,
  `PaperLib.CategoryTheory.PowerSet.instDaggerCategory`,
  `PaperLib.CategoryTheory.PowerSet.instDaggerMonoidalCategory`,
  `PaperLib.CategoryTheory.PowerSet.instDaggerBraidedCategory`,
  `PaperLib.CategoryTheory.PowerSet.instDaggerCompactClosed`,
  `PaperLib.CategoryTheory.PowerSet.instLocallyPosetalMonoidal`,
  `PaperLib.CategoryTheory.PowerSet.instLocallyPosetalDagger`: lifted categorical, monoidal,
  braided, rigid, compact closed, and dagger structures on `PowerSet C`.
- `PaperLib.CategoryTheory.PowerSet.exists_strict_order_powerSet_relProd`,
  `PaperLib.CategoryTheory.PowerSet.exists_comp_inf_strict_powerSet_relProd`: concrete witnesses
  showing strict hom-poset ordering (`⊥ < 𝟙 X < ⊤`) and non-distributivity of composition over
  binary meets (`(S₁ ⊓ S₂) ≫ T < (S₁ ≫ T) ⊓ (S₂ ≫ T)`).

## References

- K. I. Rosenthal, *The Theory of Quantaloids*, Pitman Research Notes in Mathematics Series,
  vol. 348, Chapman & Hall/CRC, Boca Raton, 1996. DOI: `10.1201/9781498710404`.
- I. Stubbe, *Categorical structures enriched in a quantaloid: categories, distributors and
  functors*, Theory and Applications of Categories 14 (2005), no. 1, 1–45.
  DOI: `10.70930/tac/3d34lf7w`.
- P. J. Freyd and A. Scedrov, *Categories, Allegories*, North-Holland Mathematical Library,
  vol. 39, North-Holland, Amsterdam, 1990. DOI: `10.1016/s0924-6509(08)x7003-5`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory DaggerCategory ExactPairing

namespace PaperLib.CategoryTheory

universe v u

/-- Wrapper around the objects of a category `C`, forming the objects of the power-set
quantaloid `PowerSet C` ($\mathcal{P}[\mathbf{C}]$). -/
@[ext]
structure PowerSet (C : Type u) : Type u where
  /-- Underlying object of `C`. -/
  as : C

namespace PowerSet

@[simp]
lemma mk_as {C : Type u} (X : PowerSet C) : mk X.as = X := rfl

/-- Morphisms from `A` to `B` in `PowerSet C` are subsets of `A.as ⟶ B.as`. -/
@[ext]
structure Hom {C : Type u} [Category.{v} C] (A B : PowerSet C) : Type v where
  /-- Underlying subset of morphisms in `C`. -/
  carrier : Set (A.as ⟶ B.as)

section CategoryStructure

variable {C : Type u} [Category.{v} C]

lemma hom_ext_mem {A B : PowerSet C} {S T : Hom A B}
    (h : ∀ f : A.as ⟶ B.as, f ∈ S.carrier ↔ f ∈ T.carrier) : S = T :=
  Hom.ext (Set.ext h)

instance instCategory : Category.{v, u} (PowerSet C) where
  Hom A B := Hom A B
  id A := ⟨{f | f = 𝟙 A.as}⟩
  comp S T := ⟨{h | ∃ f ∈ S.carrier, ∃ g ∈ T.carrier, f ≫ g = h}⟩
  id_comp S := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨f, hf, g, hg, rfl⟩
      have hf' : f = 𝟙 _ := hf
      rw [hf', Category.id_comp]
      exact hg
    · intro hh
      exact ⟨𝟙 _, rfl, h, hh, Category.id_comp h⟩
  comp_id S := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨f, hf, g, hg, rfl⟩
      have hg' : g = 𝟙 _ := hg
      rw [hg', Category.comp_id]
      exact hf
    · intro hh
      exact ⟨h, hh, 𝟙 _, rfl, Category.comp_id h⟩
  assoc S T U := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, k, hk, rfl⟩
      exact ⟨f, hf, g ≫ k, ⟨g, hg, k, hk, rfl⟩, (Category.assoc f g k).symm⟩
    · rintro ⟨f, hf, _, ⟨g, hg, k, hk, rfl⟩, rfl⟩
      exact ⟨f ≫ g, ⟨f, hf, g, hg, rfl⟩, k, hk, Category.assoc f g k⟩

@[simp]
lemma mem_id_iff (A : PowerSet C) (f : A.as ⟶ A.as) :
    f ∈ (𝟙 A : A ⟶ A).carrier ↔ f = 𝟙 A.as :=
  Iff.rfl

lemma mem_comp_iff {A B D : PowerSet C} (S : A ⟶ B) (T : B ⟶ D) (h : A.as ⟶ D.as) :
    h ∈ (S ≫ T).carrier ↔ ∃ f ∈ S.carrier, ∃ g ∈ T.carrier, f ≫ g = h :=
  Iff.rfl

/-- Singleton subset morphism `{f} : A ⟶ B` in `PowerSet C`. -/
@[expose]
def singletonOf {A B : PowerSet C} (f : A.as ⟶ B.as) : A ⟶ B :=
  ⟨{g | g = f}⟩

/-- Singleton subset morphism `{f} : mk X ⟶ mk Y` in `PowerSet C`. -/
@[expose]
def singleton {X Y : C} (f : X ⟶ Y) : (⟨X⟩ : PowerSet C) ⟶ ⟨Y⟩ :=
  singletonOf f

@[simp]
lemma mem_singletonOf_iff {A B : PowerSet C} (f g : A.as ⟶ B.as) :
    g ∈ (singletonOf (A := A) (B := B) f).carrier ↔ g = f :=
  Iff.rfl

@[simp]
lemma mem_singleton_iff {X Y : C} (f g : X ⟶ Y) :
    g ∈ (singleton f).carrier ↔ g = f :=
  Iff.rfl

@[simp]
lemma singletonOf_id (A : PowerSet C) : singletonOf (A := A) (B := A) (𝟙 A.as) = 𝟙 A := rfl

@[simp]
lemma singleton_id (X : C) : singleton (𝟙 X) = 𝟙 (⟨X⟩ : PowerSet C) := rfl

@[simp]
lemma singletonOf_comp {A B D : PowerSet C} (f : A.as ⟶ B.as) (g : B.as ⟶ D.as) :
    singletonOf (A := A) (B := D) (f ≫ g) = singletonOf f ≫ singletonOf g := by
  apply hom_ext_mem
  intro h
  constructor
  · intro hh
    exact ⟨f, rfl, g, rfl, hh.symm⟩
  · rintro ⟨f', hf', g', hg', rfl⟩
    have hf'' : f' = f := hf'
    have hg'' : g' = g := hg'
    rw [hf'', hg'']
    rfl

@[simp]
lemma singleton_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleton (f ≫ g) = singleton f ≫ singleton g :=
  singletonOf_comp (A := ⟨X⟩) (B := ⟨Y⟩) (D := ⟨Z⟩) f g

/-- Functor embedding `C` into `PowerSet C` via singleton hom-subsets `{f}`. -/
@[expose, simps]
def singletonFunctor (C : Type u) [Category.{v} C] : C ⥤ PowerSet C where
  obj X := ⟨X⟩
  map f := singleton f
  map_id _ := rfl
  map_comp _ _ := singleton_comp _ _

instance singletonFunctor_faithful : (singletonFunctor C).Faithful where
  map_injective {X Y f g} h := by
    have hm : f ∈ (singleton f).carrier := rfl
    rw [show singleton f = singleton g from h] at hm
    exact hm

end CategoryStructure

section OrderStructure

variable {C : Type u} [Category.{v} C]

instance instCompleteLatticeHom (A B : PowerSet C) : CompleteLattice (A ⟶ B) where
  le S T := S.carrier ⊆ T.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 _ hx := h2 (h1 hx)
  le_antisymm _ _ h1 h2 := Hom.ext (Set.Subset.antisymm h1 h2)
  sup S T := ⟨S.carrier ∪ T.carrier⟩
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr h
  sup_le _ _ _ h1 h2 _ hx := hx.elim (fun h ↦ h1 h) (fun h ↦ h2 h)
  inf S T := ⟨S.carrier ∩ T.carrier⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h1 h2 _ hx := ⟨h1 hx, h2 hx⟩
  sSup ℱ := ⟨{f | ∃ S ∈ ℱ, f ∈ S.carrier}⟩
  isLUB_sSup ℱ :=
    ⟨fun _ hS _ hf ↦ ⟨_, hS, hf⟩,
      fun _ hT _ ⟨_, hS, hxs⟩ ↦ hT hS hxs⟩
  sInf ℱ := ⟨{f | ∀ S ∈ ℱ, f ∈ S.carrier}⟩
  isGLB_sInf ℱ :=
    ⟨fun _ hS _ hf ↦ hf _ hS,
      fun _ hT _ hf _ hS ↦ hT hS hf⟩
  top := ⟨Set.univ⟩
  le_top _ _ _ := Set.mem_univ _
  bot := ⟨∅⟩
  bot_le _ _ h := False.elim h

lemma le_iff {A B : PowerSet C} (S T : A ⟶ B) : S ≤ T ↔ S.carrier ⊆ T.carrier := Iff.rfl

@[simp]
lemma mem_inf_iff {A B : PowerSet C} (S T : A ⟶ B) (f : A.as ⟶ B.as) :
    f ∈ (S ⊓ T).carrier ↔ f ∈ S.carrier ∧ f ∈ T.carrier := Iff.rfl

@[simp]
lemma mem_sup_iff {A B : PowerSet C} (S T : A ⟶ B) (f : A.as ⟶ B.as) :
    f ∈ (S ⊔ T).carrier ↔ f ∈ S.carrier ∨ f ∈ T.carrier := Iff.rfl

@[simp]
lemma mem_top {A B : PowerSet C} (f : A.as ⟶ B.as) : f ∈ (⊤ : A ⟶ B).carrier :=
  Set.mem_univ f

@[simp]
lemma notMem_bot {A B : PowerSet C} (f : A.as ⟶ B.as) : ¬ f ∈ (⊥ : A ⟶ B).carrier :=
  id

lemma mem_sInf_iff {A B : PowerSet C} (ℱ : Set (A ⟶ B)) (f : A.as ⟶ B.as) :
    f ∈ (sInf ℱ).carrier ↔ ∀ S ∈ ℱ, f ∈ S.carrier := Iff.rfl

lemma mem_iInf_iff {A B : PowerSet C} {ι : Sort*} (S : ι → (A ⟶ B)) (f : A.as ⟶ B.as) :
    f ∈ (⨅ i, S i).carrier ↔ ∀ i, f ∈ (S i).carrier := by
  simp [iInf, mem_sInf_iff]

lemma mem_sSup_iff {A B : PowerSet C} (ℱ : Set (A ⟶ B)) (f : A.as ⟶ B.as) :
    f ∈ (sSup ℱ).carrier ↔ ∃ S ∈ ℱ, f ∈ S.carrier := Iff.rfl

lemma mem_iSup_iff {A B : PowerSet C} {ι : Sort*} (S : ι → (A ⟶ B)) (f : A.as ⟶ B.as) :
    f ∈ (⨆ i, S i).carrier ↔ ∃ i, f ∈ (S i).carrier := by
  simp [iSup, mem_sSup_iff]

@[simp]
lemma singleton_le_iff {X Y : C} (f : X ⟶ Y) (S : (⟨X⟩ : PowerSet C) ⟶ ⟨Y⟩) :
    singleton f ≤ S ↔ f ∈ S.carrier :=
  ⟨fun h ↦ h rfl, fun h _ hg ↦ (Eq.symm hg) ▸ h⟩

instance instLocallyPosetal : LocallyPosetal (PowerSet C) where
  comp_mono {A B D S S' T T'} hS hT _ hh := by
    obtain ⟨f, hf, g, hg, rfl⟩ := hh
    exact ⟨f, hS hf, g, hT hg, rfl⟩

lemma comp_iSup_left {A B D : PowerSet C} {ι : Type*} (S : ι → (A ⟶ B)) (T : B ⟶ D) :
    (⨆ i, S i) ≫ T = ⨆ i, (S i ≫ T) := by
  apply hom_ext_mem
  intro h
  constructor
  · rintro ⟨f, ⟨_, ⟨i, rfl⟩, hfi⟩, g, hg, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, f, hfi, g, hg, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, f, hfi, g, hg, rfl⟩
    exact ⟨f, ⟨_, ⟨i, rfl⟩, hfi⟩, g, hg, rfl⟩

lemma comp_iSup_right {A B D : PowerSet C} (S : A ⟶ B) {ι : Type*} (T : ι → (B ⟶ D)) :
    S ≫ (⨆ i, T i) = ⨆ i, (S ≫ T i) := by
  apply hom_ext_mem
  intro h
  constructor
  · rintro ⟨f, hf, g, ⟨_, ⟨i, rfl⟩, hgi⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, f, hf, g, hgi, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, f, hf, g, hgi, rfl⟩
    exact ⟨f, hf, g, ⟨_, ⟨i, rfl⟩, hgi⟩, rfl⟩

end OrderStructure

section DaggerStructure

variable {C : Type u} [DaggerCategory.{v} C]

instance instDaggerCategory : DaggerCategory (PowerSet C) where
  dagger S := ⟨{f | f† ∈ S.carrier}⟩
  dagger_id A := hom_ext_mem fun f ↦ by
    constructor
    · intro h
      have h' : f† = 𝟙 A.as := h
      calc f = (f†)† := (dagger_dagger f).symm
        _ = (𝟙 A.as)† := congrArg DaggerCategory.dagger h'
        _ = 𝟙 A.as := dagger_id A.as
    · intro h
      have h' : f = 𝟙 A.as := h
      change f† = 𝟙 A.as
      rw [h', dagger_id]
  dagger_comp S T := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨f, hf, g, hg, hcomp⟩
      refine ⟨g†, ?_, f†, ?_, ?_⟩
      · change (g†)† ∈ T.carrier; rw [dagger_dagger]; exact hg
      · change (f†)† ∈ S.carrier; rw [dagger_dagger]; exact hf
      · rw [← dagger_comp, hcomp, dagger_dagger]
    · rintro ⟨g', hg', f', hf', hcomp⟩
      have hg'' : g'† ∈ T.carrier := hg'
      have hf'' : f'† ∈ S.carrier := hf'
      exact ⟨f'†, hf'', g'†, hg'', by rw [← dagger_comp, hcomp]⟩
  dagger_dagger S := hom_ext_mem fun f ↦ by
    change (f†)† ∈ S.carrier ↔ f ∈ S.carrier
    rw [dagger_dagger]

@[simp]
lemma mem_dagger_iff {A B : PowerSet C} (S : A ⟶ B) (f : B.as ⟶ A.as) :
    f ∈ (S†).carrier ↔ f† ∈ S.carrier :=
  Iff.rfl

@[simp]
lemma singletonOf_dagger {A B : PowerSet C} (f : A.as ⟶ B.as) :
    (singletonOf (A := A) (B := B) f)† = singletonOf (A := B) (B := A) (f†) :=
  hom_ext_mem fun g ↦ by
    constructor
    · intro hg
      have hg' : g† = f := hg
      calc g = (g†)† := (dagger_dagger g).symm
        _ = f† := congrArg DaggerCategory.dagger hg'
    · intro hg
      have hg' : g = f† := hg
      change g† = f
      rw [hg', dagger_dagger]

@[simp]
lemma singleton_dagger {X Y : C} (f : X ⟶ Y) :
    (singleton f)† = singleton (f†) :=
  singletonOf_dagger (A := ⟨X⟩) (B := ⟨Y⟩) f

instance instLocallyPosetalDagger : LocallyPosetalDagger (PowerSet C) where
  dagger_mono h _ hf := h hf

end DaggerStructure

section MonoidalStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor product of hom-subsets in `PowerSet C`. -/
@[expose]
def subsetTensor {W X Y Z : PowerSet C} (S : W ⟶ X) (T : Y ⟶ Z) :
    (⟨W.as ⊗ Y.as⟩ : PowerSet C) ⟶ ⟨X.as ⊗ Z.as⟩ :=
  ⟨{h | ∃ f ∈ S.carrier, ∃ g ∈ T.carrier, f ⊗ₘ g = h}⟩

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (PowerSet C) where
  tensorObj A B := ⟨A.as ⊗ B.as⟩
  whiskerLeft A {_ _} T := subsetTensor (𝟙 A) T
  whiskerRight S B := subsetTensor S (𝟙 B)
  tensorHom := subsetTensor
  tensorUnit := ⟨𝟙_ C⟩
  associator A B D :=
    { hom := singletonOf (A := ⟨(A.as ⊗ B.as) ⊗ D.as⟩) (B := ⟨A.as ⊗ (B.as ⊗ D.as)⟩)
        (α_ A.as B.as D.as).hom
      inv := singletonOf (A := ⟨A.as ⊗ (B.as ⊗ D.as)⟩) (B := ⟨(A.as ⊗ B.as) ⊗ D.as⟩)
        (α_ A.as B.as D.as).inv
      hom_inv_id := by
        change singletonOf (α_ A.as B.as D.as).hom ≫ singletonOf (α_ A.as B.as D.as).inv = _
        rw [← singletonOf_comp, Iso.hom_inv_id]; rfl
      inv_hom_id := by
        change singletonOf (α_ A.as B.as D.as).inv ≫ singletonOf (α_ A.as B.as D.as).hom = _
        rw [← singletonOf_comp, Iso.inv_hom_id]; rfl }
  leftUnitor A :=
    { hom := singletonOf (A := ⟨𝟙_ C ⊗ A.as⟩) (B := A) (λ_ A.as).hom
      inv := singletonOf (A := A) (B := ⟨𝟙_ C ⊗ A.as⟩) (λ_ A.as).inv
      hom_inv_id := by
        change singletonOf (λ_ A.as).hom ≫ singletonOf (λ_ A.as).inv = _
        rw [← singletonOf_comp, Iso.hom_inv_id]; rfl
      inv_hom_id := by
        change singletonOf (λ_ A.as).inv ≫ singletonOf (λ_ A.as).hom = _
        rw [← singletonOf_comp, Iso.inv_hom_id]; rfl }
  rightUnitor A :=
    { hom := singletonOf (A := ⟨A.as ⊗ 𝟙_ C⟩) (B := A) (ρ_ A.as).hom
      inv := singletonOf (A := A) (B := ⟨A.as ⊗ 𝟙_ C⟩) (ρ_ A.as).inv
      hom_inv_id := by
        change singletonOf (ρ_ A.as).hom ≫ singletonOf (ρ_ A.as).inv = _
        rw [← singletonOf_comp, Iso.hom_inv_id]; rfl
      inv_hom_id := by
        change singletonOf (ρ_ A.as).inv ≫ singletonOf (ρ_ A.as).hom = _
        rw [← singletonOf_comp, Iso.inv_hom_id]; rfl }

@[simp]
lemma tensorObj_as (A B : PowerSet C) : (A ⊗ B).as = (A.as ⊗ B.as) := rfl

@[simp]
lemma tensorUnit_as : (𝟙_ (PowerSet C)).as = 𝟙_ C := rfl

@[simp]
lemma associator_hom (A B D : PowerSet C) :
    (α_ A B D).hom = singletonOf (A := (A ⊗ B) ⊗ D) (B := A ⊗ (B ⊗ D)) (α_ A.as B.as D.as).hom :=
  rfl

@[simp]
lemma associator_inv (A B D : PowerSet C) :
    (α_ A B D).inv = singletonOf (A := A ⊗ (B ⊗ D)) (B := (A ⊗ B) ⊗ D) (α_ A.as B.as D.as).inv :=
  rfl

@[simp]
lemma leftUnitor_hom (A : PowerSet C) :
    (λ_ A).hom = singletonOf (A := 𝟙_ (PowerSet C) ⊗ A) (B := A) (λ_ A.as).hom :=
  rfl

@[simp]
lemma leftUnitor_inv (A : PowerSet C) :
    (λ_ A).inv = singletonOf (A := A) (B := 𝟙_ (PowerSet C) ⊗ A) (λ_ A.as).inv :=
  rfl

@[simp]
lemma rightUnitor_hom (A : PowerSet C) :
    (ρ_ A).hom = singletonOf (A := A ⊗ 𝟙_ (PowerSet C)) (B := A) (ρ_ A.as).hom :=
  rfl

@[simp]
lemma rightUnitor_inv (A : PowerSet C) :
    (ρ_ A).inv = singletonOf (A := A) (B := A ⊗ 𝟙_ (PowerSet C)) (ρ_ A.as).inv :=
  rfl

lemma mem_tensorHom_iff {W X Y Z : PowerSet C} (S : W ⟶ X) (T : Y ⟶ Z)
    (h : (W ⊗ Y).as ⟶ (X ⊗ Z).as) :
    h ∈ (S ⊗ₘ T).carrier ↔ ∃ f ∈ S.carrier, ∃ g ∈ T.carrier, f ⊗ₘ g = h :=
  Iff.rfl

@[simp]
lemma singletonOf_tensor {W X Y Z : PowerSet C} (f : W.as ⟶ X.as) (g : Y.as ⟶ Z.as) :
    singletonOf (A := W ⊗ Y) (B := X ⊗ Z) (f ⊗ₘ g) =
      singletonOf f ⊗ₘ singletonOf g := by
  apply hom_ext_mem
  intro h
  constructor
  · intro hh
    exact ⟨f, rfl, g, rfl, hh.symm⟩
  · rintro ⟨f', hf', g', hg', rfl⟩
    have hf'' : f' = f := hf'
    have hg'' : g' = g := hg'
    rw [hf'', hg'']
    rfl

@[simp]
lemma singleton_tensor {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    singleton (f ⊗ₘ g) = singleton f ⊗ₘ singleton g :=
  singletonOf_tensor (W := ⟨W⟩) (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) f g

instance instMonoidalCategory : MonoidalCategory (PowerSet C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun A B ↦ hom_ext_mem fun h ↦ by
      constructor
      · rintro ⟨f, hf, g, hg, rfl⟩
        have hf' : f = 𝟙 A.as := hf
        have hg' : g = 𝟙 B.as := hg
        change f ⊗ₘ g = 𝟙 (A.as ⊗ B.as)
        rw [hf', hg', MonoidalCategory.id_tensorHom_id]
      · intro hh
        have hh' : h = 𝟙 (A.as ⊗ B.as) := hh
        exact ⟨𝟙 A.as, rfl, 𝟙 B.as, rfl, by rw [MonoidalCategory.id_tensorHom_id, hh']⟩)
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun S₁ S₂ T₁ T₂ ↦ hom_ext_mem fun h ↦ by
      constructor
      · rintro ⟨u, ⟨f₁, hf₁, g₁, hg₁, rfl⟩, v, ⟨f₂, hf₂, g₂, hg₂, rfl⟩, rfl⟩
        exact ⟨f₁ ≫ f₂, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, g₁ ≫ g₂, ⟨g₁, hg₁, g₂, hg₂, rfl⟩,
          (MonoidalCategory.tensorHom_comp_tensorHom f₁ g₁ f₂ g₂).symm⟩
      · rintro ⟨f, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, g, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩
        exact ⟨f₁ ⊗ₘ g₁, ⟨f₁, hf₁, g₁, hg₁, rfl⟩, f₂ ⊗ₘ g₂, ⟨f₂, hf₂, g₂, hg₂, rfl⟩,
          MonoidalCategory.tensorHom_comp_tensorHom f₁ g₁ f₂ g₂⟩)
    (associator_naturality := fun {A₁ A₂ A₃ B₁ B₂ B₃} S₁ S₂ S₃ ↦ hom_ext_mem fun h ↦ by
      constructor
      · rintro ⟨u, ⟨w, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, f₃, hf₃, rfl⟩, a, ha, rfl⟩
        have ha' : a = (α_ B₁.as B₂.as B₃.as).hom := ha
        refine ⟨(α_ A₁.as A₂.as A₃.as).hom, rfl,
          f₁ ⊗ₘ (f₂ ⊗ₘ f₃), ⟨f₁, hf₁, f₂ ⊗ₘ f₃, ⟨f₂, hf₂, f₃, hf₃, rfl⟩, rfl⟩, ?_⟩
        rw [ha', MonoidalCategory.associator_naturality]
      · rintro ⟨a, ha, u, ⟨f₁, hf₁, w, ⟨f₂, hf₂, f₃, hf₃, rfl⟩, rfl⟩, rfl⟩
        have ha' : a = (α_ A₁.as A₂.as A₃.as).hom := ha
        refine ⟨(f₁ ⊗ₘ f₂) ⊗ₘ f₃, ⟨f₁ ⊗ₘ f₂, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, f₃, hf₃, rfl⟩,
          (α_ B₁.as B₂.as B₃.as).hom, rfl, ?_⟩
        rw [ha', ← MonoidalCategory.associator_naturality])
    (leftUnitor_naturality := fun {A B} S ↦ hom_ext_mem fun h ↦ by
      constructor
      · rintro ⟨u, ⟨e, he, f, hf, rfl⟩, a, ha, rfl⟩
        have he' : e = 𝟙 (𝟙_ C) := he
        have ha' : a = (λ_ B.as).hom := ha
        refine ⟨(λ_ A.as).hom, rfl, f, hf, ?_⟩
        rw [he', ha']
        exact ((MonoidalCategory.id_tensorHom (𝟙_ C) f).symm ▸
          (MonoidalCategory.leftUnitor_naturality f)).symm
      · rintro ⟨a, ha, f, hf, rfl⟩
        have ha' : a = (λ_ A.as).hom := ha
        refine ⟨𝟙 (𝟙_ C) ⊗ₘ f, ⟨𝟙 (𝟙_ C), rfl, f, hf, rfl⟩, (λ_ B.as).hom, rfl, ?_⟩
        rw [ha']
        exact (MonoidalCategory.id_tensorHom (𝟙_ C) f).symm ▸
          MonoidalCategory.leftUnitor_naturality f)
    (rightUnitor_naturality := fun {A B} S ↦ hom_ext_mem fun h ↦ by
      constructor
      · rintro ⟨u, ⟨f, hf, e, he, rfl⟩, a, ha, rfl⟩
        have he' : e = 𝟙 (𝟙_ C) := he
        have ha' : a = (ρ_ B.as).hom := ha
        refine ⟨(ρ_ A.as).hom, rfl, f, hf, ?_⟩
        rw [he', ha']
        exact ((MonoidalCategory.tensorHom_id f (𝟙_ C)).symm ▸
          (MonoidalCategory.rightUnitor_naturality f)).symm
      · rintro ⟨a, ha, f, hf, rfl⟩
        have ha' : a = (ρ_ A.as).hom := ha
        refine ⟨f ⊗ₘ 𝟙 (𝟙_ C), ⟨f, hf, 𝟙 (𝟙_ C), rfl, rfl⟩, (ρ_ B.as).hom, rfl, ?_⟩
        rw [ha']
        exact (MonoidalCategory.tensorHom_id f (𝟙_ C)).symm ▸
          MonoidalCategory.rightUnitor_naturality f)
    (pentagon := fun A B D E ↦ by
      change (singletonOf (α_ A.as B.as D.as).hom ⊗ₘ
            singletonOf (A := E) (B := E) (𝟙 E.as)) ≫
          singletonOf (α_ A.as (B.as ⊗ D.as) E.as).hom ≫
          (singletonOf (A := A) (B := A) (𝟙 A.as) ⊗ₘ
            singletonOf (α_ B.as D.as E.as).hom) =
        singletonOf (α_ (A.as ⊗ B.as) D.as E.as).hom ≫
          singletonOf (α_ A.as B.as (D.as ⊗ E.as)).hom
      rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp, ← singletonOf_comp,
        ← singletonOf_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
        MonoidalCategory.pentagon])
    (triangle := fun A B ↦ by
      change singletonOf (α_ A.as (𝟙_ C) B.as).hom ≫
          (singletonOf (A := A) (B := A) (𝟙 A.as) ⊗ₘ singletonOf (λ_ B.as).hom) =
        singletonOf (ρ_ A.as).hom ⊗ₘ singletonOf (A := B) (B := B) (𝟙 B.as)
      rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp,
        MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
        MonoidalCategory.triangle])

instance instLocallyPosetalMonoidal : LocallyPosetalMonoidal (PowerSet C) where
  tensorHom_mono hS hT _ hm := by
    obtain ⟨f, hf, g, hg, rfl⟩ := hm
    exact ⟨f, hS hf, g, hT hg, rfl⟩

end MonoidalStructure

section BraidedAndSymmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance instBraidedCategory [BraidedCategory C] : BraidedCategory (PowerSet C) where
  braiding A B :=
    { hom := singletonOf (A := A ⊗ B) (B := B ⊗ A) (β_ A.as B.as).hom
      inv := singletonOf (A := B ⊗ A) (B := A ⊗ B) (β_ A.as B.as).inv
      hom_inv_id := by
        change singletonOf (β_ A.as B.as).hom ≫ singletonOf (β_ A.as B.as).inv = _
        rw [← singletonOf_comp, Iso.hom_inv_id]; rfl
      inv_hom_id := by
        change singletonOf (β_ A.as B.as).inv ≫ singletonOf (β_ A.as B.as).hom = _
        rw [← singletonOf_comp, Iso.inv_hom_id]; rfl }
  braiding_naturality_right A {_ _} T := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨u, ⟨e, he, f, hf, rfl⟩, b, hb, rfl⟩
      have he' : e = 𝟙 A.as := he
      have hb' : b = (β_ _ _).hom := hb
      refine ⟨(β_ _ _).hom, rfl, f ⊗ₘ 𝟙 A.as, ⟨f, hf, 𝟙 A.as, rfl, rfl⟩, ?_⟩
      rw [he', hb']
      simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
        (BraidedCategory.braiding_naturality_right A.as f).symm
    · rintro ⟨b, hb, u, ⟨f, hf, e, he, rfl⟩, rfl⟩
      have he' : e = 𝟙 A.as := he
      have hb' : b = (β_ _ _).hom := hb
      refine ⟨𝟙 A.as ⊗ₘ f, ⟨𝟙 A.as, rfl, f, hf, rfl⟩, (β_ _ _).hom, rfl, ?_⟩
      rw [he', hb']
      simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] using
        BraidedCategory.braiding_naturality_right A.as f
  braiding_naturality_left {_ _} S D := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨u, ⟨f, hf, e, he, rfl⟩, b, hb, rfl⟩
      have he' : e = 𝟙 D.as := he
      have hb' : b = (β_ _ _).hom := hb
      refine ⟨(β_ _ _).hom, rfl, 𝟙 D.as ⊗ₘ f, ⟨𝟙 D.as, rfl, f, hf, rfl⟩, ?_⟩
      rw [he', hb']
      simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
        (BraidedCategory.braiding_naturality_left f D.as).symm
    · rintro ⟨b, hb, u, ⟨e, he, f, hf, rfl⟩, rfl⟩
      have he' : e = 𝟙 D.as := he
      have hb' : b = (β_ _ _).hom := hb
      refine ⟨f ⊗ₘ 𝟙 D.as, ⟨f, hf, 𝟙 D.as, rfl, rfl⟩, (β_ _ _).hom, rfl, ?_⟩
      rw [he', hb']
      simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
        BraidedCategory.braiding_naturality_left f D.as
  hexagon_forward A B D := by
    change singletonOf (α_ A.as B.as D.as).hom ≫
        singletonOf (β_ A.as (B.as ⊗ D.as)).hom ≫
        singletonOf (α_ B.as D.as A.as).hom =
      (singletonOf (β_ A.as B.as).hom ⊗ₘ singletonOf (A := D) (B := D) (𝟙 D.as)) ≫
        singletonOf (α_ B.as A.as D.as).hom ≫
        (singletonOf (A := B) (B := B) (𝟙 B.as) ⊗ₘ singletonOf (β_ A.as D.as).hom)
    rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp, ← singletonOf_comp,
      ← singletonOf_comp, ← singletonOf_comp, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom, BraidedCategory.hexagon_forward]
  hexagon_reverse A B D := by
    change singletonOf (α_ A.as B.as D.as).inv ≫
        singletonOf (β_ (A.as ⊗ B.as) D.as).hom ≫
        singletonOf (α_ D.as A.as B.as).inv =
      (singletonOf (A := A) (B := A) (𝟙 A.as) ⊗ₘ singletonOf (β_ B.as D.as).hom) ≫
        singletonOf (α_ A.as D.as B.as).inv ≫
        (singletonOf (β_ A.as D.as).hom ⊗ₘ singletonOf (A := B) (B := B) (𝟙 B.as))
    rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp, ← singletonOf_comp,
      ← singletonOf_comp, ← singletonOf_comp, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id, BraidedCategory.hexagon_reverse]

@[simp]
lemma braiding_hom [BraidedCategory C] (A B : PowerSet C) :
    (β_ A B).hom = singletonOf (A := A ⊗ B) (B := B ⊗ A) (β_ A.as B.as).hom := rfl

@[simp]
lemma braiding_inv [BraidedCategory C] (A B : PowerSet C) :
    (β_ A B).inv = singletonOf (A := B ⊗ A) (B := A ⊗ B) (β_ A.as B.as).inv := rfl

instance instSymmetricCategory [SymmetricCategory C] : SymmetricCategory (PowerSet C) where
  symmetry A B := by
    change singletonOf (β_ A.as B.as).hom ≫ singletonOf (β_ B.as A.as).hom = 𝟙 (A ⊗ B)
    rw [← singletonOf_comp, SymmetricCategory.symmetry]
    rfl

end BraidedAndSymmetric

section RigidAndDaggerMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance instExactPairing (A B : PowerSet C) [ExactPairing A.as B.as] :
    ExactPairing A B where
  coevaluation' := singletonOf (A := 𝟙_ (PowerSet C)) (B := A ⊗ B) (η_ A.as B.as)
  evaluation' := singletonOf (A := B ⊗ A) (B := 𝟙_ (PowerSet C)) (ε_ A.as B.as)
  coevaluation_evaluation' := by
    change (singletonOf (A := B) (B := B) (𝟙 B.as) ⊗ₘ singletonOf (η_ A.as B.as)) ≫
        singletonOf (α_ B.as A.as B.as).inv ≫
        (singletonOf (ε_ A.as B.as) ⊗ₘ singletonOf (A := B) (B := B) (𝟙 B.as)) =
      singletonOf (ρ_ B.as).hom ≫ singletonOf (λ_ B.as).inv
    rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp, ← singletonOf_comp,
      ← singletonOf_comp, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      ExactPairing.coevaluation_evaluation]
  evaluation_coevaluation' := by
    change (singletonOf (η_ A.as B.as) ⊗ₘ singletonOf (A := A) (B := A) (𝟙 A.as)) ≫
        singletonOf (α_ A.as B.as A.as).hom ≫
        (singletonOf (A := A) (B := A) (𝟙 A.as) ⊗ₘ singletonOf (ε_ A.as B.as)) =
      singletonOf (λ_ A.as).hom ≫ singletonOf (ρ_ A.as).inv
    rw [← singletonOf_tensor, ← singletonOf_tensor, ← singletonOf_comp, ← singletonOf_comp,
      ← singletonOf_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom,
      ExactPairing.evaluation_coevaluation]

instance instHasRightDual (A : PowerSet C) [HasRightDual A.as] :
    HasRightDual A where
  rightDual := ⟨A.asᘁ⟩

instance instHasLeftDual (A : PowerSet C) [HasLeftDual A.as] :
    HasLeftDual A where
  leftDual := ⟨ᘁA.as⟩

instance instRightRigidCategory [RightRigidCategory C] : RightRigidCategory (PowerSet C) where

instance instLeftRigidCategory [LeftRigidCategory C] : LeftRigidCategory (PowerSet C) where

instance instRigidCategory [RigidCategory C] : RigidCategory (PowerSet C) where

@[simp]
lemma coevaluation_eq (A B : PowerSet C) [ExactPairing A.as B.as] :
    (η_ A B : 𝟙_ (PowerSet C) ⟶ A ⊗ B) =
      singletonOf (A := 𝟙_ (PowerSet C)) (B := A ⊗ B) (η_ A.as B.as) := rfl

@[simp]
lemma evaluation_eq (A B : PowerSet C) [ExactPairing A.as B.as] :
    (ε_ A B : B ⊗ A ⟶ 𝟙_ (PowerSet C)) =
      singletonOf (A := B ⊗ A) (B := 𝟙_ (PowerSet C)) (ε_ A.as B.as) := rfl

end RigidAndDaggerMonoidal

section DaggerMonoidalLifts

variable {C : Type u} [DaggerCategory.{v} C] [MonoidalCategory C]

instance instDaggerMonoidalCategory [DaggerMonoidalCategory C] :
    DaggerMonoidalCategory (PowerSet C) where
  tensorHom_dagger {W X Y Z} S T := hom_ext_mem fun h ↦ by
    constructor
    · rintro ⟨f, hf, g, hg, hfg⟩
      refine ⟨f†, ?_, g†, ?_, ?_⟩
      · change (f†)† ∈ S.carrier; rw [dagger_dagger]; exact hf
      · change (g†)† ∈ T.carrier; rw [dagger_dagger]; exact hg
      · have hfg' : f ⊗ₘ g = h† := hfg
        have h' := congrArg DaggerCategory.dagger hfg'
        rw [DaggerMonoidalCategory.tensorHom_dagger, dagger_dagger] at h'
        exact h'
    · rintro ⟨f', hf', g', hg', hfg⟩
      have hf'' : f'† ∈ S.carrier := hf'
      have hg'' : g'† ∈ T.carrier := hg'
      refine ⟨f'†, hf'', g'†, hg'', ?_⟩
      have hfg' : f' ⊗ₘ g' = h := hfg
      have h' := congrArg DaggerCategory.dagger hfg'
      rw [DaggerMonoidalCategory.tensorHom_dagger] at h'
      exact h'
  unitary_associator A B D := by
    refine ⟨?_, ?_⟩
    · change singletonOf (α_ A.as B.as D.as).hom ≫
          (singletonOf (α_ A.as B.as D.as).hom)† = 𝟙 ((A ⊗ B) ⊗ D)
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_associator A.as B.as D.as).1]
      rfl
    · change (singletonOf (α_ A.as B.as D.as).hom)† ≫
          singletonOf (α_ A.as B.as D.as).hom = 𝟙 (A ⊗ B ⊗ D)
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_associator A.as B.as D.as).2]
      rfl
  unitary_leftUnitor A := by
    refine ⟨?_, ?_⟩
    · change singletonOf (λ_ A.as).hom ≫ (singletonOf (λ_ A.as).hom)† =
          𝟙 (𝟙_ (PowerSet C) ⊗ A)
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_leftUnitor A.as).1]
      rfl
    · change (singletonOf (λ_ A.as).hom)† ≫ singletonOf (λ_ A.as).hom = 𝟙 A
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_leftUnitor A.as).2]
      rfl
  unitary_rightUnitor A := by
    refine ⟨?_, ?_⟩
    · change singletonOf (ρ_ A.as).hom ≫ (singletonOf (ρ_ A.as).hom)† =
          𝟙 (A ⊗ 𝟙_ (PowerSet C))
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_rightUnitor A.as).1]
      rfl
    · change (singletonOf (ρ_ A.as).hom)† ≫ singletonOf (ρ_ A.as).hom = 𝟙 A
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerMonoidalCategory.unitary_rightUnitor A.as).2]
      rfl

instance instDaggerBraidedCategory [BraidedCategory C] [DaggerBraidedCategory C] :
    DaggerBraidedCategory (PowerSet C) where
  unitary_braiding A B := by
    refine ⟨?_, ?_⟩
    · change singletonOf (β_ A.as B.as).hom ≫ (singletonOf (β_ A.as B.as).hom)† = 𝟙 (A ⊗ B)
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerBraidedCategory.unitary_braiding A.as B.as).1]
      rfl
    · change (singletonOf (β_ A.as B.as).hom)† ≫ singletonOf (β_ A.as B.as).hom = 𝟙 (B ⊗ A)
      rw [singletonOf_dagger, ← singletonOf_comp,
        (DaggerBraidedCategory.unitary_braiding A.as B.as).2]
      rfl

instance instDaggerCompactClosed [SymmetricCategory C] [RightRigidCategory C]
    [DaggerCompactClosed C] : DaggerCompactClosed (PowerSet C) where
  dagger_coevaluation A := by
    change (singletonOf (η_ A.as A.asᘁ))† =
      singletonOf (β_ A.as A.asᘁ).hom ≫ singletonOf (ε_ A.as A.asᘁ)
    rw [singletonOf_dagger, ← singletonOf_comp, DaggerCompactClosed.dagger_coevaluation]

end DaggerMonoidalLifts

section SeparationWitness

/-- `PowerSet (RelProd.{0})` strictly enlarges `RelProd.{0}` via the empty subset `⊥` and universal
subset `⊤`, and satisfies `⊥ < 𝟙 X < ⊤` on `X := ⟨⟨Bool⟩⟩`. -/
theorem exists_strict_order_powerSet_relProd :
    ∃ (X : PowerSet RelProd.{0}), (⊥ : X ⟶ X) < 𝟙 X ∧ 𝟙 X < (⊤ : X ⟶ X) := by
  let X : PowerSet RelProd.{0} := ⟨⟨Bool⟩⟩
  refine ⟨X, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun h ↦ ?_
    have hm : (𝟙 X.as : X.as ⟶ X.as) ∈ (𝟙 X : X ⟶ X).carrier := rfl
    rw [← h] at hm
    exact hm
  · refine lt_of_le_of_ne le_top fun h ↦ ?_
    have hm : (.ofRel ∅ : X.as ⟶ X.as) ∈ (⊤ : X ⟶ X).carrier := Set.mem_univ _
    rw [← h] at hm
    have hbot : (false, false) ∈ (𝟙 X.as : X.as ⟶ X.as).rel := rfl
    rw [← hm] at hbot
    exact hbot

/-- In `PowerSet`, binary joins preserve composition while arbitrary composition fails to distribute
over binary meets in general (`(S₁ ⊓ S₂) ≫ T < (S₁ ≫ T) ⊓ (S₂ ≫ T)` on `RelProd.{0}`). -/
theorem exists_comp_inf_strict_powerSet_relProd :
    ∃ (X : PowerSet RelProd.{0}) (S₁ S₂ T : X ⟶ X),
      (S₁ ⊓ S₂) ≫ T < (S₁ ≫ T) ⊓ (S₂ ≫ T) := by
  let B : RelProd.{0} := ⟨Bool⟩
  let X : PowerSet RelProd.{0} := ⟨B⟩
  let r₀ : B ⟶ B := .ofRel {p | p.1 = false ∧ p.2 = false}
  let r₁ : B ⟶ B := .ofRel {p | p.1 = true ∧ p.2 = true}
  let z : B ⟶ B := .ofRel ∅
  let S₁ : X ⟶ X := ⟨{r₀}⟩
  let S₂ : X ⟶ X := ⟨{r₁}⟩
  let T : X ⟶ X := ⟨{z}⟩
  refine ⟨X, S₁, S₂, T, ?_⟩
  refine lt_of_le_of_ne
    (le_inf (LocallyPosetal.comp_whiskerRight_mono inf_le_left _)
      (LocallyPosetal.comp_whiskerRight_mono inf_le_right _)) ?_
  intro heq
  have hmem : z ∈ ((S₁ ≫ T) ⊓ (S₂ ≫ T)).carrier := by
    refine ⟨⟨r₀, rfl, z, rfl, ?_⟩, ⟨r₁, rfl, z, rfl, ?_⟩⟩
    · exact RelProd.hom_ext_mem fun _ _ ↦ ⟨fun ⟨_, _, hf⟩ ↦ hf, False.elim⟩
    · exact RelProd.hom_ext_mem fun _ _ ↦ ⟨fun ⟨_, _, hf⟩ ↦ hf, False.elim⟩
  rw [← heq] at hmem
  rcases hmem with ⟨f, ⟨hf0, hf1⟩, _⟩
  have h0 : f = r₀ := hf0
  have h1 : f = r₁ := hf1
  have hr : (false, false) ∈ r₀.rel := ⟨rfl, rfl⟩
  rw [← h0, h1] at hr
  exact Bool.false_ne_true hr.1

end SeparationWitness

end PowerSet

end PaperLib.CategoryTheory
