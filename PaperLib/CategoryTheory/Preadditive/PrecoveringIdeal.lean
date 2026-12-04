module

public import PaperLib.CategoryTheory.Preadditive.MorphismIdeal
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Pushforward Morphism Ideals, Precovering Ideals, and Adjoint Transport

This module develops the pushforward (image) construction `TauCeti.MorphismIdeal.mapIdeal` for
two-sided morphism ideals along an additive functor, ideal-theoretic precovers and preenvelopes
(`TauCeti.MorphismIdeal.IsPrecover`, `TauCeti.MorphismIdeal.IsPreenvelope`,
`TauCeti.MorphismIdeal.IsPrecovering`, `TauCeti.MorphismIdeal.IsPreenveloping`), closure under
binary joins and ideal products, and adjoint transport along additive adjunctions (Lemma `PC` in
ideal approximation theory), together with concrete examples and non-examples on
`SingleObj ℤ` and `SingleObj (Polynomial ℤ)`.

## Main declarations

- `TauCeti.MorphismIdeal.mem_sup_hom_iff`, `TauCeti.MorphismIdeal.mem_hom_of_isZero_left`,
  `TauCeti.MorphismIdeal.mem_hom_of_isZero_right`, `TauCeti.MorphismIdeal.biprod_desc_mem`,
  `TauCeti.MorphismIdeal.biprod_lift_mem`, `TauCeti.MorphismIdeal.biprod_map_mem`:
  additive-join, zero-object, and binary-biproduct membership criteria for morphism ideals.
- `TauCeti.MorphismIdeal.mapIdeal`: pushforward two-sided morphism ideal `I.mapIdeal F` along an
  additive functor `F : C ⥤ D`, forming a Galois connection with `TauCeti.MorphismIdeal.comap`
  (`TauCeti.MorphismIdeal.mapIdeal_le_iff`).
- `TauCeti.MorphismIdeal.mapIdeal_hom_eq_closure`, `TauCeti.MorphismIdeal.mem_mapIdeal_hom_iff`:
  explicit two-sided composite additive-closure formula in general, collapsing to a single
  factorization `g ≫ F.map α ≫ h` whenever `C` has a zero object and binary biproducts.
- `TauCeti.MorphismIdeal.mapIdeal_mapIdeal_of_comp_iso_id`,
  `TauCeti.MorphismIdeal.comap_mapIdeal_of_comp_iso_id`,
  `TauCeti.MorphismIdeal.mapIdeal_mapIdeal_eq_bot_of_isZero`: round-trip and vanishing identities
  for pushforward ideals along composable additive functors.
- `TauCeti.MorphismIdeal.IsPrecover`, `TauCeti.MorphismIdeal.IsPreenvelope`,
  `TauCeti.MorphismIdeal.IsPrecovering`, `TauCeti.MorphismIdeal.IsPreenveloping`: ideal precovers,
  preenvelopes, precovering ideals, and preenveloping ideals, with opposite-category duality and
  closure under `⊥`, `⊤`, binary joins (`IsPrecovering.sup`, `IsPreenveloping.sup`), and ideal
  products (`IsPrecovering.mul`, `IsPreenveloping.mul`).
- `TauCeti.MorphismIdeal.IsPrecover.mapIdeal_of_adjunction`,
  `TauCeti.MorphismIdeal.IsPrecovering.mapIdeal_of_adjunction`,
  `TauCeti.MorphismIdeal.IsPreenvelope.mapIdeal_of_adjunction`,
  `TauCeti.MorphismIdeal.IsPreenveloping.mapIdeal_of_adjunction`: adjoint transport of precovers,
  precovering ideals, preenvelopes, and preenveloping ideals along additive adjunctions `F ⊣ G`.
- `TauCeti.MorphismIdeal.intPolyTwoXIdeal`,
  `TauCeti.MorphismIdeal.not_isPrecovering_intPolyTwoXIdeal`,
  `TauCeti.MorphismIdeal.not_isPreenveloping_intPolyTwoXIdeal`,
  `TauCeti.MorphismIdeal.not_isPrecover_zero_top_singleObj_int`,
  `TauCeti.MorphismIdeal.not_isPreenvelope_zero_top_singleObj_int`: concrete examples and
  non-examples on `SingleObj ℤ` and `SingleObj (Polynomial ℤ)`.
-/

public section

universe v u v' u' v'' u''

namespace TauCeti.MorphismIdeal

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

/-! ### Auxiliary zero-object, binary-biproduct, and binary-join helpers -/

section Helpers

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism lies in the binary join `I₁ ⊔ I₂` iff it is a sum of a morphism in `I₁` and a
morphism in `I₂`. -/
theorem mem_sup_hom_iff {I₁ I₂ : MorphismIdeal C} {X Y : C} {f : X ⟶ Y} :
    f ∈ (I₁ ⊔ I₂).hom X Y ↔ ∃ f₁ ∈ I₁.hom X Y, ∃ f₂ ∈ I₂.hom X Y, f₁ + f₂ = f := by
  rw [sup_hom, AddSubgroup.mem_sup]

/-- Any morphism out of a zero object lies in every two-sided morphism ideal. -/
theorem mem_hom_of_isZero_left (I : MorphismIdeal C) {X Y : C} (hX : IsZero X) (f : X ⟶ Y) :
    f ∈ I.hom X Y := by
  rw [hX.eq_of_src f 0]
  exact zero_mem _

/-- Any morphism into a zero object lies in every two-sided morphism ideal. -/
theorem mem_hom_of_isZero_right (I : MorphismIdeal C) {X Y : C} (hY : IsZero Y) (f : X ⟶ Y) :
    f ∈ I.hom X Y := by
  rw [hY.eq_of_tgt f 0]
  exact zero_mem _

/-- The copairing `biprod.desc f₁ f₂` of two morphisms in `I` belongs to `I`. -/
theorem biprod_desc_mem (I : MorphismIdeal C) {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]
    {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y} (hf₁ : f₁ ∈ I.hom X₁ Y) (hf₂ : f₂ ∈ I.hom X₂ Y) :
    biprod.desc f₁ f₂ ∈ I.hom (X₁ ⊞ X₂) Y := by
  rw [biprod.desc_eq]
  exact add_mem (I.comp_mem_left biprod.fst hf₁) (I.comp_mem_left biprod.snd hf₂)

/-- A copairing `biprod.desc f₁ f₂` belongs to `I` iff both components `f₁` and `f₂` belong to
`I`. -/
@[simp, grind =]
theorem biprod_desc_mem_iff (I : MorphismIdeal C) {X₁ X₂ Y : C} [HasBinaryBiproduct X₁ X₂]
    {f₁ : X₁ ⟶ Y} {f₂ : X₂ ⟶ Y} :
    biprod.desc f₁ f₂ ∈ I.hom (X₁ ⊞ X₂) Y ↔ f₁ ∈ I.hom X₁ Y ∧ f₂ ∈ I.hom X₂ Y :=
  ⟨fun h ↦ ⟨by simpa using I.comp_mem_left biprod.inl h,
    by simpa using I.comp_mem_left biprod.inr h⟩,
    fun ⟨h₁, h₂⟩ ↦ I.biprod_desc_mem h₁ h₂⟩

/-- The pairing `biprod.lift f₁ f₂` of two morphisms in `I` belongs to `I`. -/
theorem biprod_lift_mem (I : MorphismIdeal C) {X Y₁ Y₂ : C} [HasBinaryBiproduct Y₁ Y₂]
    {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} (hf₁ : f₁ ∈ I.hom X Y₁) (hf₂ : f₂ ∈ I.hom X Y₂) :
    biprod.lift f₁ f₂ ∈ I.hom X (Y₁ ⊞ Y₂) := by
  rw [biprod.lift_eq]
  exact add_mem (I.comp_mem_right biprod.inl hf₁) (I.comp_mem_right biprod.inr hf₂)

/-- A pairing `biprod.lift f₁ f₂` belongs to `I` iff both components `f₁` and `f₂` belong to `I`. -/
@[simp, grind =]
theorem biprod_lift_mem_iff (I : MorphismIdeal C) {X Y₁ Y₂ : C} [HasBinaryBiproduct Y₁ Y₂]
    {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} :
    biprod.lift f₁ f₂ ∈ I.hom X (Y₁ ⊞ Y₂) ↔ f₁ ∈ I.hom X Y₁ ∧ f₂ ∈ I.hom X Y₂ :=
  ⟨fun h ↦ ⟨by simpa using I.comp_mem_right biprod.fst h,
    by simpa using I.comp_mem_right biprod.snd h⟩,
    fun ⟨h₁, h₂⟩ ↦ I.biprod_lift_mem h₁ h₂⟩

/-- The diagonal biproduct morphism `biprod.map f₁ f₂` of two morphisms in `I` belongs to `I`. -/
theorem biprod_map_mem (I : MorphismIdeal C) {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂]
    [HasBinaryBiproduct Y₁ Y₂] {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hf₁ : f₁ ∈ I.hom X₁ Y₁) (hf₂ : f₂ ∈ I.hom X₂ Y₂) :
    biprod.map f₁ f₂ ∈ I.hom (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) := by
  have hmap : biprod.map f₁ f₂ =
      biprod.fst ≫ f₁ ≫ biprod.inl + biprod.snd ≫ f₂ ≫ biprod.inr := by
    apply biprod.hom_ext' <;> simp
  rw [hmap]
  exact add_mem (I.comp_mem_left biprod.fst (I.comp_mem_right biprod.inl hf₁))
    (I.comp_mem_left biprod.snd (I.comp_mem_right biprod.inr hf₂))

/-- A diagonal biproduct morphism `biprod.map f₁ f₂` belongs to `I` iff both `f₁` and `f₂` belong
to `I`. -/
@[simp, grind =]
theorem biprod_map_mem_iff (I : MorphismIdeal C) {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂]
    [HasBinaryBiproduct Y₁ Y₂] {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} :
    biprod.map f₁ f₂ ∈ I.hom (X₁ ⊞ X₂) (Y₁ ⊞ Y₂) ↔ f₁ ∈ I.hom X₁ Y₁ ∧ f₂ ∈ I.hom X₂ Y₂ :=
  ⟨fun h ↦
    ⟨by simpa using I.comp_mem_left biprod.inl (I.comp_mem_right biprod.fst h),
     by simpa using I.comp_mem_left biprod.inr (I.comp_mem_right biprod.snd h)⟩,
    fun ⟨h₁, h₂⟩ ↦ I.biprod_map_mem h₁ h₂⟩

end Helpers

/-! ### Pushforward (image) morphism ideals along additive functors -/

section MapIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E]

/-- The **pushforward (image) morphism ideal** `I.mapIdeal F` of a two-sided morphism ideal `I`
along an additive functor `F : C ⥤ D`: the least morphism ideal `J` of `D` whose pullback
`J.comap F` contains `I`. -/
@[expose]
def mapIdeal (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] : MorphismIdeal D :=
  sInf {J | I ≤ J.comap F}

/-- Definitional `sInf` formula for `I.mapIdeal F`. -/
theorem mapIdeal_def (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] :
    I.mapIdeal F = sInf {J | I ≤ J.comap F} := rfl

/-- The image under `F` of any morphism in `I` belongs to `I.mapIdeal F`. -/
theorem map_mem_mapIdeal {I : MorphismIdeal C} (F : C ⥤ D) [F.Additive] {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ I.hom X Y) : F.map f ∈ (I.mapIdeal F).hom (F.obj X) (F.obj Y) :=
  mem_sInf_hom.mpr fun J hJ ↦ (mem_comap_hom J F).mp (le_def.mp hJ f hf)

/-- Galois adjunction between pushforward `mapIdeal` and pullback `comap` of morphism ideals. -/
@[simp, grind =]
theorem mapIdeal_le_iff {I : MorphismIdeal C} {F : C ⥤ D} [F.Additive] {J : MorphismIdeal D} :
    I.mapIdeal F ≤ J ↔ I ≤ J.comap F :=
  ⟨fun h ↦ le_def.mpr fun _ _ f hf ↦ (mem_comap_hom J F).mpr
    (le_def.mp h (F.map f) (map_mem_mapIdeal F hf)),
   fun h ↦ sInf_le h⟩

/-- Every ideal `I` is contained in the pullback of its pushforward `(I.mapIdeal F).comap F`. -/
theorem le_comap_mapIdeal (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] :
    I ≤ (I.mapIdeal F).comap F :=
  mapIdeal_le_iff.mp le_rfl

/-- Pushing forward the pullback `J.comap F` along `F` stays inside `J`. -/
theorem mapIdeal_comap_le (J : MorphismIdeal D) (F : C ⥤ D) [F.Additive] :
    (J.comap F).mapIdeal F ≤ J :=
  mapIdeal_le_iff.mpr le_rfl

/-- `mapIdeal` and `comap` along an additive functor `F` form a Galois connection on lattices of
morphism ideals. -/
theorem mapIdeal_gc (F : C ⥤ D) [F.Additive] :
    GaloisConnection (fun I : MorphismIdeal C ↦ I.mapIdeal F)
      (fun J : MorphismIdeal D ↦ J.comap F) :=
  fun _ _ ↦ mapIdeal_le_iff

/-- Pushforward of morphism ideals along an additive functor is monotone. -/
theorem mapIdeal_mono (F : C ⥤ D) [F.Additive] {I₁ I₂ : MorphismIdeal C} (h : I₁ ≤ I₂) :
    I₁.mapIdeal F ≤ I₂.mapIdeal F :=
  (mapIdeal_gc F).monotone_l h

/-- Pushing forward the zero morphism ideal yields the zero morphism ideal. -/
@[simp]
theorem mapIdeal_bot (F : C ⥤ D) [F.Additive] : (⊥ : MorphismIdeal C).mapIdeal F = ⊥ :=
  (mapIdeal_gc F).l_bot

/-- Pushing forward a morphism ideal along the identity functor leaves it unchanged. -/
@[simp]
theorem mapIdeal_id (I : MorphismIdeal C) : I.mapIdeal (𝟭 C) = I := by
  refine le_antisymm (mapIdeal_le_iff.mpr (by simp)) ?_
  simpa using le_comap_mapIdeal I (𝟭 C)

/-- Pushforward of morphism ideals is functorial under composition of additive functors. -/
theorem mapIdeal_comp (I : MorphismIdeal C) (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    (I.mapIdeal F).mapIdeal G = I.mapIdeal (F ⋙ G) := by
  refine le_antisymm ?_ ?_
  · rw [mapIdeal_le_iff, mapIdeal_le_iff, ← comap_comp]
    exact le_comap_mapIdeal I (F ⋙ G)
  · rw [mapIdeal_le_iff, comap_comp]
    exact (le_comap_mapIdeal I F).trans (comap_mono F (le_comap_mapIdeal (I.mapIdeal F) G))

/-- Pushforward of morphism ideals preserves binary joins. -/
@[simp]
theorem mapIdeal_sup (I₁ I₂ : MorphismIdeal C) (F : C ⥤ D) [F.Additive] :
    (I₁ ⊔ I₂).mapIdeal F = I₁.mapIdeal F ⊔ I₂.mapIdeal F :=
  (mapIdeal_gc F).l_sup

/-- Pushforward of morphism ideals preserves arbitrary suprema. -/
theorem mapIdeal_sSup (S : Set (MorphismIdeal C)) (F : C ⥤ D) [F.Additive] :
    (sSup S).mapIdeal F = ⨆ I ∈ S, I.mapIdeal F :=
  (mapIdeal_gc F).l_sSup

/-- Pushforward of morphism ideals depends on the additive functor only up to natural
isomorphism. -/
theorem mapIdeal_congr_iso (I : MorphismIdeal C) {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : I.mapIdeal F = I.mapIdeal G := by
  refine le_antisymm ?_ ?_
  · rw [mapIdeal_le_iff, comap_eq_of_iso _ e]
    exact le_comap_mapIdeal I G
  · rw [mapIdeal_le_iff, ← comap_eq_of_iso _ e]
    exact le_comap_mapIdeal I F

private def mapIdealClosure (I : MorphismIdeal C) (F : C ⥤ D) : MorphismIdeal D where
  hom X Y := AddSubgroup.closure
    {f : X ⟶ Y |
      ∃ (A B : C) (α : A ⟶ B) (g : X ⟶ F.obj A) (h : F.obj B ⟶ Y),
        α ∈ I.hom A B ∧ f = g ≫ F.map α ≫ h}
  comp_mem_left {_ _ _} u {_} hf := by
    induction hf using AddSubgroup.closure_induction with
    | mem _ hf =>
      obtain ⟨A, B, α, g, h, hα, rfl⟩ := hf
      exact AddSubgroup.subset_closure ⟨A, B, α, u ≫ g, h, hα, by simp [Category.assoc]⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa using add_mem hx hy
    | neg _ _ hx => simpa using neg_mem hx
  comp_mem_right {_ _ _} {_} v hf := by
    induction hf using AddSubgroup.closure_induction with
    | mem _ hf =>
      obtain ⟨A, B, α, g, h, hα, rfl⟩ := hf
      exact AddSubgroup.subset_closure ⟨A, B, α, g, h ≫ v, hα, by simp [Category.assoc]⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa using add_mem hx hy
    | neg _ _ hx => simpa using neg_mem hx

/-- Explicit constructive formula for `I.mapIdeal F`: on each hom group `X ⟶ Y`,
`(I.mapIdeal F).hom X Y` is the additive subgroup generated by two-sided composites
`g ≫ F.map α ≫ h` with `α ∈ I.hom A B`. -/
theorem mapIdeal_hom_eq_closure (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] (X Y : D) :
    (I.mapIdeal F).hom X Y = AddSubgroup.closure
      {f : X ⟶ Y |
        ∃ (A B : C) (α : A ⟶ B) (g : X ⟶ F.obj A) (h : F.obj B ⟶ Y),
          α ∈ I.hom A B ∧ f = g ≫ F.map α ≫ h} := by
  have heq : I.mapIdeal F = mapIdealClosure I F := by
    refine le_antisymm ?_ ?_
    · rw [mapIdeal_le_iff]
      intro A B α hα
      rw [mem_comap_hom]
      exact AddSubgroup.subset_closure ⟨A, B, α, 𝟙 (F.obj A), 𝟙 (F.obj B), hα, by simp⟩
    · refine le_def.mpr fun U V _ hf ↦
        (AddSubgroup.closure_le ((I.mapIdeal F).hom U V)).mpr ?_ hf
      rintro _ ⟨A, B, α, g, h, hα, rfl⟩
      exact (I.mapIdeal F).comp_mem_left g ((I.mapIdeal F).comp_mem_right h (map_mem_mapIdeal F hα))
  rw [heq]; rfl

private def mapIdealSingle [HasZeroObject C] [HasBinaryBiproducts C]
    (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] : MorphismIdeal D where
  hom X Y :=
    { carrier :=
        {f : X ⟶ Y |
          ∃ (A B : C) (α : A ⟶ B) (g : X ⟶ F.obj A) (h : F.obj B ⟶ Y),
            α ∈ I.hom A B ∧ f = g ≫ F.map α ≫ h}
      zero_mem' := ⟨0, 0, 0, 0, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A₁, B₁, α₁, g₁, h₁, hα₁, rfl⟩ ⟨A₂, B₂, α₂, g₂, h₂, hα₂, rfl⟩
        refine ⟨A₁ ⊞ A₂, B₁ ⊞ B₂, biprod.map α₁ α₂,
          g₁ ≫ F.map biprod.inl + g₂ ≫ F.map biprod.inr,
          F.map biprod.fst ≫ h₁ + F.map biprod.snd ≫ h₂,
          I.biprod_map_mem hα₁ hα₂, ?_⟩
        have h11 : F.map biprod.inl ≫ F.map (biprod.map α₁ α₂) ≫ F.map biprod.fst =
            F.map α₁ := by
          rw [← F.map_comp, ← F.map_comp, ← Category.assoc, biprod.inl_map, Category.assoc,
            biprod.inl_fst, Category.comp_id]
        have h12 : F.map biprod.inl ≫ F.map (biprod.map α₁ α₂) ≫ F.map biprod.snd = 0 := by
          rw [← F.map_comp, ← F.map_comp, ← Category.assoc, biprod.inl_map, Category.assoc,
            biprod.inl_snd, comp_zero, F.map_zero]
        have h21 : F.map biprod.inr ≫ F.map (biprod.map α₁ α₂) ≫ F.map biprod.fst = 0 := by
          rw [← F.map_comp, ← F.map_comp, ← Category.assoc, biprod.inr_map, Category.assoc,
            biprod.inr_fst, comp_zero, F.map_zero]
        have h22 : F.map biprod.inr ≫ F.map (biprod.map α₁ α₂) ≫ F.map biprod.snd =
            F.map α₂ := by
          rw [← F.map_comp, ← F.map_comp, ← Category.assoc, biprod.inr_map, Category.assoc,
            biprod.inr_snd, Category.comp_id]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
        simp only [reassoc_of% h11, reassoc_of% h12, reassoc_of% h21, reassoc_of% h22,
          zero_comp, comp_zero, add_zero, zero_add]
      neg_mem' := by
        rintro _ ⟨A, B, α, g, h, hα, rfl⟩
        exact ⟨A, B, -α, g, h, neg_mem hα, by simp⟩ }
  comp_mem_left {_ _ _} u {_} := by
    rintro ⟨A, B, α, g, h, hα, rfl⟩
    exact ⟨A, B, α, u ≫ g, h, hα, by simp [Category.assoc]⟩
  comp_mem_right {_ _ _} {_} v := by
    rintro ⟨A, B, α, g, h, hα, rfl⟩
    exact ⟨A, B, α, g, h ≫ v, hα, by simp [Category.assoc]⟩

/-- When `C` admits a zero object and binary biproducts, every morphism in `(I.mapIdeal F).hom X Y`
admits a single factorization `g ≫ F.map α ≫ h` with `α ∈ I.hom A B` (requiring no biproduct
hypothesis on `D`). -/
theorem mem_mapIdeal_hom_iff [HasZeroObject C] [HasBinaryBiproducts C]
    (I : MorphismIdeal C) (F : C ⥤ D) [F.Additive] {X Y : D} {f : X ⟶ Y} :
    f ∈ (I.mapIdeal F).hom X Y ↔
      ∃ (A B : C) (α : A ⟶ B) (g : X ⟶ F.obj A) (h : F.obj B ⟶ Y),
        α ∈ I.hom A B ∧ f = g ≫ F.map α ≫ h := by
  have heq : I.mapIdeal F = mapIdealSingle I F := by
    refine le_antisymm ?_ ?_
    · rw [mapIdeal_le_iff]
      intro A B α hα
      rw [mem_comap_hom]
      exact ⟨A, B, α, 𝟙 (F.obj A), 𝟙 (F.obj B), hα, by simp⟩
    · refine le_def.mpr fun U V _ hf ↦ ?_
      obtain ⟨A, B, α, g, h, hα, rfl⟩ := hf
      exact (I.mapIdeal F).comp_mem_left g ((I.mapIdeal F).comp_mem_right h (map_mem_mapIdeal F hα))
  rw [heq]; rfl

/-- If `F ⋙ G ≅ 𝟭 C`, pushing an ideal forward along `F` and then along `G` recovers the original
ideal. -/
theorem mapIdeal_mapIdeal_of_comp_iso_id (I : MorphismIdeal C) {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [G.Additive] (e : F ⋙ G ≅ 𝟭 C) :
    (I.mapIdeal F).mapIdeal G = I := by
  rw [mapIdeal_comp, mapIdeal_congr_iso I e, mapIdeal_id]

/-- If `F ⋙ G ≅ 𝟭 C`, pulling back the pushforward `I.mapIdeal F` along `F` recovers `I`. -/
theorem comap_mapIdeal_of_comp_iso_id (I : MorphismIdeal C) {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [G.Additive] (e : F ⋙ G ≅ 𝟭 C) :
    (I.mapIdeal F).comap F = I := by
  refine le_antisymm ?_ (le_comap_mapIdeal I F)
  have h1 : I.mapIdeal F ≤ I.comap G := by
    rw [mapIdeal_le_iff, ← comap_comp, comap_eq_of_iso I e, comap_id]
  calc
    (I.mapIdeal F).comap F ≤ (I.comap G).comap F := comap_mono F h1
    _ = I.comap (F ⋙ G) := (comap_comp I F G).symm
    _ = I := by rw [comap_eq_of_iso I e, comap_id]

/-- Pushing any morphism ideal forward along an additive functor that kills all objects yields the
zero morphism ideal `⊥`. -/
theorem mapIdeal_eq_bot_of_isZero (I : MorphismIdeal C) {F : C ⥤ D} [F.Additive]
    (h : ∀ X : C, IsZero (F.obj X)) : I.mapIdeal F = ⊥ := by
  rw [← le_bot_iff, mapIdeal_le_iff]
  intro X Y f _
  rw [mem_comap_hom, mem_bot]
  exact (h X).eq_of_src _ _

/-- If `G.obj (F.obj X)` is a zero object for every `X : C`, then `(I.mapIdeal F).mapIdeal G = ⊥`.
-/
theorem mapIdeal_mapIdeal_eq_bot_of_isZero (I : MorphismIdeal C) {F : C ⥤ D} {G : D ⥤ E}
    [F.Additive] [G.Additive] (h : ∀ X : C, IsZero (G.obj (F.obj X))) :
    (I.mapIdeal F).mapIdeal G = ⊥ := by
  rw [mapIdeal_comp]
  exact mapIdeal_eq_bot_of_isZero I h

end MapIdeal

/-! ### Precovers, preenvelopes, precovering ideals, and preenveloping ideals -/

section Precovering

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism `i : X ⟶ A` is an **`I`-precover** of `A` if `i ∈ I.hom X A` and every morphism
`i' : X' ⟶ A` in `I` factors through `i` on the left (`τ ≫ i = i'`). -/
@[expose]
def IsPrecover (I : MorphismIdeal C) {X A : C} (i : X ⟶ A) : Prop :=
  i ∈ I.hom X A ∧ ∀ ⦃X' : C⦄ (i' : X' ⟶ A), i' ∈ I.hom X' A → ∃ τ : X' ⟶ X, τ ≫ i = i'

/-- A morphism `j : A ⟶ Y` is an **`I`-preenvelope** of `A` if `j ∈ I.hom A Y` and every morphism
`j' : A ⟶ Y'` in `I` factors through `j` on the right (`j ≫ τ = j'`). -/
@[expose]
def IsPreenvelope (I : MorphismIdeal C) {A Y : C} (j : A ⟶ Y) : Prop :=
  j ∈ I.hom A Y ∧ ∀ ⦃Y' : C⦄ (j' : A ⟶ Y'), j' ∈ I.hom A Y' → ∃ τ : Y ⟶ Y', j ≫ τ = j'

/-- A two-sided morphism ideal `I` is **precovering** if every object `A : C` admits an
`I`-precover. -/
@[expose]
def IsPrecovering (I : MorphismIdeal C) : Prop :=
  ∀ A : C, ∃ (X : C) (i : X ⟶ A), I.IsPrecover i

/-- A two-sided morphism ideal `I` is **preenveloping** if every object `A : C` admits an
`I`-preenvelope. -/
@[expose]
def IsPreenveloping (I : MorphismIdeal C) : Prop :=
  ∀ A : C, ∃ (Y : C) (j : A ⟶ Y), I.IsPreenvelope j

/-- Characterization of `I.IsPrecover i`. -/
theorem isPrecover_iff (I : MorphismIdeal C) {X A : C} (i : X ⟶ A) :
    I.IsPrecover i ↔
      i ∈ I.hom X A ∧ ∀ ⦃X' : C⦄ (i' : X' ⟶ A), i' ∈ I.hom X' A → ∃ τ : X' ⟶ X, τ ≫ i = i' :=
  Iff.rfl

/-- Characterization of `I.IsPreenvelope j`. -/
theorem isPreenvelope_iff (I : MorphismIdeal C) {A Y : C} (j : A ⟶ Y) :
    I.IsPreenvelope j ↔
      j ∈ I.hom A Y ∧ ∀ ⦃Y' : C⦄ (j' : A ⟶ Y'), j' ∈ I.hom A Y' → ∃ τ : Y ⟶ Y', j ≫ τ = j' :=
  Iff.rfl

/-- Characterization of `I.IsPrecovering`. -/
theorem isPrecovering_iff (I : MorphismIdeal C) :
    I.IsPrecovering ↔ ∀ A : C, ∃ (X : C) (i : X ⟶ A), I.IsPrecover i :=
  Iff.rfl

/-- Characterization of `I.IsPreenveloping`. -/
theorem isPreenveloping_iff (I : MorphismIdeal C) :
    I.IsPreenveloping ↔ ∀ A : C, ∃ (Y : C) (j : A ⟶ Y), I.IsPreenvelope j :=
  Iff.rfl

/-- An `I`-precover belongs to the morphism ideal `I`. -/
theorem IsPrecover.mem {I : MorphismIdeal C} {X A : C} {i : X ⟶ A} (h : I.IsPrecover i) :
    i ∈ I.hom X A :=
  h.1

/-- Any morphism into `A` lying in `I` factors through an `I`-precover of `A`. -/
theorem IsPrecover.exists_factor {I : MorphismIdeal C} {X A : C} {i : X ⟶ A}
    (h : I.IsPrecover i) {X' : C} {i' : X' ⟶ A} (hi' : i' ∈ I.hom X' A) :
    ∃ τ : X' ⟶ X, τ ≫ i = i' :=
  h.2 i' hi'

/-- An `I`-preenvelope belongs to the morphism ideal `I`. -/
theorem IsPreenvelope.mem {I : MorphismIdeal C} {A Y : C} {j : A ⟶ Y} (h : I.IsPreenvelope j) :
    j ∈ I.hom A Y :=
  h.1

/-- Any morphism out of `A` lying in `I` factors through an `I`-preenvelope of `A`. -/
theorem IsPreenvelope.exists_factor {I : MorphismIdeal C} {A Y : C} {j : A ⟶ Y}
    (h : I.IsPreenvelope j) {Y' : C} {j' : A ⟶ Y'} (hj' : j' ∈ I.hom A Y') :
    ∃ τ : Y ⟶ Y', j ≫ τ = j' :=
  h.2 j' hj'

/-- Opposite duality: `f.op` is an `I.op`-precover in `Cᵒᵖ` iff `f` is an `I`-preenvelope in `C`. -/
theorem isPrecover_op_iff (I : MorphismIdeal C) {A Y : C} (f : A ⟶ Y) :
    I.op.IsPrecover f.op ↔ I.IsPreenvelope f := by
  constructor
  · rintro ⟨hf, hfac⟩
    refine ⟨(I.mem_op_hom f.op).mp hf, fun Y' j' hj' ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hfac j'.op ((I.mem_op_hom j'.op).mpr hj')
    exact ⟨τ.unop, Quiver.Hom.op_inj (by simpa using hτ)⟩
  · rintro ⟨hf, hfac⟩
    refine ⟨(I.mem_op_hom f.op).mpr hf, fun Y' j' hj' ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hfac j'.unop ((I.mem_op_hom j').mp hj')
    exact ⟨τ.op, Quiver.Hom.unop_inj (by simpa using hτ)⟩

/-- Opposite duality: `f.op` is an `I.op`-preenvelope in `Cᵒᵖ` iff `f` is an `I`-precover in `C`. -/
theorem isPreenvelope_op_iff (I : MorphismIdeal C) {X A : C} (f : X ⟶ A) :
    I.op.IsPreenvelope f.op ↔ I.IsPrecover f := by
  constructor
  · rintro ⟨hf, hfac⟩
    refine ⟨(I.mem_op_hom f.op).mp hf, fun X' i' hi' ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hfac i'.op ((I.mem_op_hom i'.op).mpr hi')
    exact ⟨τ.unop, Quiver.Hom.op_inj (by simpa using hτ)⟩
  · rintro ⟨hf, hfac⟩
    refine ⟨(I.mem_op_hom f.op).mpr hf, fun X' i' hi' ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := hfac i'.unop ((I.mem_op_hom i').mp hi')
    exact ⟨τ.op, Quiver.Hom.unop_inj (by simpa using hτ)⟩

/-- Opposite duality: `I.op` is precovering in `Cᵒᵖ` iff `I` is preenveloping in `C`. -/
theorem isPrecovering_op_iff (I : MorphismIdeal C) : I.op.IsPrecovering ↔ I.IsPreenveloping := by
  constructor
  · intro h A
    obtain ⟨Y, j, hj⟩ := h (Opposite.op A)
    exact ⟨Y.unop, j.unop, (isPrecover_op_iff I j.unop).mp (by simpa using hj)⟩
  · intro h A
    obtain ⟨Y, j, hj⟩ := h A.unop
    exact ⟨Opposite.op Y, j.op, (isPrecover_op_iff I j).mpr hj⟩

/-- Opposite duality: `I.op` is preenveloping in `Cᵒᵖ` iff `I` is precovering in `C`. -/
theorem isPreenveloping_op_iff (I : MorphismIdeal C) : I.op.IsPreenveloping ↔ I.IsPrecovering := by
  constructor
  · intro h A
    obtain ⟨X, i, hi⟩ := h (Opposite.op A)
    exact ⟨X.unop, i.unop, (isPreenvelope_op_iff I i.unop).mp (by simpa using hi)⟩
  · intro h A
    obtain ⟨X, i, hi⟩ := h A.unop
    exact ⟨Opposite.op X, i.op, (isPreenvelope_op_iff I i).mpr hi⟩

/-- Any zero morphism `0 : X ⟶ A` is a `⊥`-precover of `A`. -/
theorem isPrecover_zero_bot (X A : C) : (⊥ : MorphismIdeal C).IsPrecover (0 : X ⟶ A) :=
  ⟨zero_mem _, fun _ _ hi' ↦ ⟨0, by rw [mem_bot.mp hi', zero_comp]⟩⟩

/-- Every identity morphism `𝟙 A` is a `⊤`-precover of `A`. -/
theorem isPrecover_id_top (A : C) : (⊤ : MorphismIdeal C).IsPrecover (𝟙 A) :=
  ⟨mem_top _, fun _ i' _ ↦ ⟨i', Category.comp_id i'⟩⟩

/-- Any zero morphism `0 : A ⟶ Y` is a `⊥`-preenvelope of `A`. -/
theorem isPreenvelope_zero_bot (A Y : C) : (⊥ : MorphismIdeal C).IsPreenvelope (0 : A ⟶ Y) :=
  ⟨zero_mem _, fun _ _ hj' ↦ ⟨0, by rw [mem_bot.mp hj', comp_zero]⟩⟩

/-- Every identity morphism `𝟙 A` is a `⊤`-preenvelope of `A`. -/
theorem isPreenvelope_id_top (A : C) : (⊤ : MorphismIdeal C).IsPreenvelope (𝟙 A) :=
  ⟨mem_top _, fun _ j' _ ↦ ⟨j', Category.id_comp j'⟩⟩

/-- The zero morphism ideal `⊥` is precovering in every preadditive category. -/
theorem isPrecovering_bot : (⊥ : MorphismIdeal C).IsPrecovering :=
  fun A ↦ ⟨A, 0, isPrecover_zero_bot A A⟩

/-- The top morphism ideal `⊤` is precovering in every preadditive category. -/
theorem isPrecovering_top : (⊤ : MorphismIdeal C).IsPrecovering :=
  fun A ↦ ⟨A, 𝟙 A, isPrecover_id_top A⟩

/-- The zero morphism ideal `⊥` is preenveloping in every preadditive category. -/
theorem isPreenveloping_bot : (⊥ : MorphismIdeal C).IsPreenveloping :=
  fun A ↦ ⟨A, 0, isPreenvelope_zero_bot A A⟩

/-- The top morphism ideal `⊤` is preenveloping in every preadditive category. -/
theorem isPreenveloping_top : (⊤ : MorphismIdeal C).IsPreenveloping :=
  fun A ↦ ⟨A, 𝟙 A, isPreenvelope_id_top A⟩

section BiproductClosure

variable [HasBinaryBiproducts C]

/-- The copairing `biprod.desc i₁ i₂` of an `I₁`-precover and an `I₂`-precover of `A` is an
`(I₁ ⊔ I₂)`-precover of `A`. -/
theorem IsPrecover.biprod_desc {I₁ I₂ : MorphismIdeal C} {X₁ X₂ A : C}
    {i₁ : X₁ ⟶ A} {i₂ : X₂ ⟶ A} (h₁ : I₁.IsPrecover i₁) (h₂ : I₂.IsPrecover i₂) :
    (I₁ ⊔ I₂).IsPrecover (biprod.desc i₁ i₂) := by
  refine ⟨(I₁ ⊔ I₂).biprod_desc_mem (mem_sup_left h₁.mem) (mem_sup_right h₂.mem),
    fun X' i' hi' ↦ ?_⟩
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_sup_hom_iff.mp hi'
  obtain ⟨τ₁, hτ₁⟩ := h₁.exists_factor hf₁
  obtain ⟨τ₂, hτ₂⟩ := h₂.exists_factor hf₂
  exact ⟨biprod.lift τ₁ τ₂, by rw [biprod.lift_desc, hτ₁, hτ₂]⟩

/-- In a preadditive category with binary biproducts, the binary join of two precovering ideals is
precovering. -/
theorem IsPrecovering.sup {I₁ I₂ : MorphismIdeal C}
    (h₁ : I₁.IsPrecovering) (h₂ : I₂.IsPrecovering) : (I₁ ⊔ I₂).IsPrecovering := fun A ↦ by
  obtain ⟨X₁, i₁, hi₁⟩ := h₁ A
  obtain ⟨X₂, i₂, hi₂⟩ := h₂ A
  exact ⟨X₁ ⊞ X₂, biprod.desc i₁ i₂, hi₁.biprod_desc hi₂⟩

/-- The pairing `biprod.lift j₁ j₂` of an `I₁`-preenvelope and an `I₂`-preenvelope of `A` is an
`(I₁ ⊔ I₂)`-preenvelope of `A`. -/
theorem IsPreenvelope.biprod_lift {I₁ I₂ : MorphismIdeal C} {A Y₁ Y₂ : C}
    {j₁ : A ⟶ Y₁} {j₂ : A ⟶ Y₂} (h₁ : I₁.IsPreenvelope j₁) (h₂ : I₂.IsPreenvelope j₂) :
    (I₁ ⊔ I₂).IsPreenvelope (biprod.lift j₁ j₂) := by
  refine ⟨(I₁ ⊔ I₂).biprod_lift_mem (mem_sup_left h₁.mem) (mem_sup_right h₂.mem),
    fun Y' j' hj' ↦ ?_⟩
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := mem_sup_hom_iff.mp hj'
  obtain ⟨τ₁, hτ₁⟩ := h₁.exists_factor hf₁
  obtain ⟨τ₂, hτ₂⟩ := h₂.exists_factor hf₂
  exact ⟨biprod.desc τ₁ τ₂, by rw [biprod.lift_desc, hτ₁, hτ₂]⟩

/-- In a preadditive category with binary biproducts, the binary join of two preenveloping ideals is
preenveloping. -/
theorem IsPreenveloping.sup {I₁ I₂ : MorphismIdeal C}
    (h₁ : I₁.IsPreenveloping) (h₂ : I₂.IsPreenveloping) : (I₁ ⊔ I₂).IsPreenveloping := fun A ↦ by
  obtain ⟨Y₁, j₁, hj₁⟩ := h₁ A
  obtain ⟨Y₂, j₂, hj₂⟩ := h₂ A
  exact ⟨Y₁ ⊞ Y₂, biprod.lift j₁ j₂, hj₁.biprod_lift hj₂⟩

/-- Composing an `I₂`-precover `i₂ : Y ⟶ X` with an `I₁`-precover `i₁ : X ⟶ A` yields an
`(I₁ * I₂)`-precover of `A`. -/
theorem IsPrecover.comp_mul {I₁ I₂ : MorphismIdeal C} {Y X A : C}
    {i₁ : X ⟶ A} {i₂ : Y ⟶ X} (h₁ : I₁.IsPrecover i₁) (h₂ : I₂.IsPrecover i₂) :
    (I₁ * I₂).IsPrecover (i₂ ≫ i₁) := by
  refine ⟨comp_mem_mul h₂.mem h₁.mem, fun W h hh ↦ ?_⟩
  obtain ⟨Z, g, f, hg, hf, rfl⟩ := mem_mul_iff_exists_comp.mp hh
  obtain ⟨σ, hσ⟩ := h₁.exists_factor hf
  obtain ⟨τ, hτ⟩ := h₂.exists_factor (I₂.comp_mem_right σ hg)
  exact ⟨τ, by rw [← Category.assoc, hτ, Category.assoc, hσ]⟩

/-- In a preadditive category with binary biproducts, the product of two precovering ideals is
precovering. -/
theorem IsPrecovering.mul {I₁ I₂ : MorphismIdeal C}
    (h₁ : I₁.IsPrecovering) (h₂ : I₂.IsPrecovering) : (I₁ * I₂).IsPrecovering := fun A ↦ by
  obtain ⟨X, i₁, hi₁⟩ := h₁ A
  obtain ⟨Y, i₂, hi₂⟩ := h₂ X
  exact ⟨Y, i₂ ≫ i₁, hi₁.comp_mul hi₂⟩

/-- Composing an `I₂`-preenvelope `j₂ : A ⟶ X` with an `I₁`-preenvelope `j₁ : X ⟶ Y` yields an
`(I₁ * I₂)`-preenvelope of `A`. -/
theorem IsPreenvelope.comp_mul {I₁ I₂ : MorphismIdeal C} {A X Y : C}
    {j₂ : A ⟶ X} {j₁ : X ⟶ Y} (h₂ : I₂.IsPreenvelope j₂) (h₁ : I₁.IsPreenvelope j₁) :
    (I₁ * I₂).IsPreenvelope (j₂ ≫ j₁) := by
  refine ⟨comp_mem_mul h₂.mem h₁.mem, fun W h hh ↦ ?_⟩
  obtain ⟨Z, g, f, hg, hf, rfl⟩ := mem_mul_iff_exists_comp.mp hh
  obtain ⟨σ, hσ⟩ := h₂.exists_factor hg
  obtain ⟨τ, hτ⟩ := h₁.exists_factor (I₁.comp_mem_left σ hf)
  exact ⟨τ, by rw [Category.assoc, hτ, ← Category.assoc, hσ]⟩

/-- In a preadditive category with binary biproducts, the product of two preenveloping ideals is
preenveloping. -/
theorem IsPreenveloping.mul {I₁ I₂ : MorphismIdeal C}
    (h₁ : I₁.IsPreenveloping) (h₂ : I₂.IsPreenveloping) : (I₁ * I₂).IsPreenveloping := fun A ↦ by
  obtain ⟨X, j₂, hj₂⟩ := h₂ A
  obtain ⟨Y, j₁, hj₁⟩ := h₁ X
  exact ⟨Y, j₂ ≫ j₁, hj₂.comp_mul hj₁⟩

end BiproductClosure

end Precovering

/-! ### Adjoint transport of precovering and preenveloping ideals -/

section AdjointTransport

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

private def factorThroughLeftIdeal {X A : D} (p : X ⟶ A) : MorphismIdeal D where
  hom U V :=
    { carrier := {f : U ⟶ V | ∀ h : V ⟶ A, ∃ τ : U ⟶ X, τ ≫ p = f ≫ h}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := fun hf₁ hf₂ h ↦ by
        obtain ⟨τ₁, hτ₁⟩ := hf₁ h
        obtain ⟨τ₂, hτ₂⟩ := hf₂ h
        exact ⟨τ₁ + τ₂, by rw [Preadditive.add_comp, Preadditive.add_comp, hτ₁, hτ₂]⟩
      neg_mem' := fun hf h ↦ by
        obtain ⟨τ, hτ⟩ := hf h
        exact ⟨-τ, by rw [Preadditive.neg_comp, Preadditive.neg_comp, hτ]⟩ }
  comp_mem_left {_ _ _} u {_} hf h := by
    obtain ⟨τ, hτ⟩ := hf h
    exact ⟨u ≫ τ, by rw [Category.assoc, hτ, Category.assoc]⟩
  comp_mem_right {_ _ _} {_} v hf h := by
    obtain ⟨τ, hτ⟩ := hf (v ≫ h)
    exact ⟨τ, by rw [hτ, Category.assoc]⟩

private def factorThroughRightIdeal {A Y : C} (q : A ⟶ Y) : MorphismIdeal C where
  hom U V :=
    { carrier := {f : U ⟶ V | ∀ g : A ⟶ U, ∃ τ : Y ⟶ V, q ≫ τ = g ≫ f}
      zero_mem' := fun _ ↦ ⟨0, by simp⟩
      add_mem' := fun hf₁ hf₂ g ↦ by
        obtain ⟨τ₁, hτ₁⟩ := hf₁ g
        obtain ⟨τ₂, hτ₂⟩ := hf₂ g
        exact ⟨τ₁ + τ₂, by rw [Preadditive.comp_add, Preadditive.comp_add, hτ₁, hτ₂]⟩
      neg_mem' := fun hf g ↦ by
        obtain ⟨τ, hτ⟩ := hf g
        exact ⟨-τ, by rw [Preadditive.comp_neg, Preadditive.comp_neg, hτ]⟩ }
  comp_mem_left {_ _ _} u {_} hf g := by
    obtain ⟨τ, hτ⟩ := hf (g ≫ u)
    exact ⟨τ, by rw [hτ, Category.assoc]⟩
  comp_mem_right {_ _ _} {_} v hf g := by
    obtain ⟨τ, hτ⟩ := hf g
    exact ⟨τ ≫ v, by rw [← Category.assoc, hτ, Category.assoc]⟩

/-- **Adjoint transport of ideal precovers**: for an adjunction `adj : F ⊣ G` between preadditive
categories with `F` additive, if `i₀ : X ⟶ G.obj A` is an `I`-precover of `G.obj A`, then
`F.map i₀ ≫ adj.counit.app A : F.obj X ⟶ A` is an `(I.mapIdeal F)`-precover of `A`. -/
theorem IsPrecover.mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive]
    {I : MorphismIdeal C} {A : D} {X : C} {i₀ : X ⟶ G.obj A} (hi₀ : I.IsPrecover i₀) :
    (I.mapIdeal F).IsPrecover (F.map i₀ ≫ adj.counit.app A) := by
  refine ⟨(I.mapIdeal F).comp_mem_right (adj.counit.app A) (map_mem_mapIdeal F hi₀.mem),
    fun X' i' hi' ↦ ?_⟩
  have hle : I.mapIdeal F ≤ factorThroughLeftIdeal (F.map i₀ ≫ adj.counit.app A) := by
    rw [mapIdeal_le_iff]
    intro A₀ B₀ α hα
    rw [mem_comap_hom]
    intro h
    obtain ⟨σ, hσ⟩ := hi₀.exists_factor (I.comp_mem_right (adj.homEquiv B₀ A h) hα)
    refine ⟨F.map σ, ?_⟩
    calc
      F.map σ ≫ F.map i₀ ≫ adj.counit.app A = F.map (σ ≫ i₀) ≫ adj.counit.app A := by
        rw [← Category.assoc, ← F.map_comp]
      _ = F.map (α ≫ adj.homEquiv B₀ A h) ≫ adj.counit.app A := by rw [hσ]
      _ = F.map α ≫ F.map (adj.homEquiv B₀ A h) ≫ adj.counit.app A := by
        rw [F.map_comp, Category.assoc]
      _ = F.map α ≫ (adj.homEquiv B₀ A).symm (adj.homEquiv B₀ A h) := by
        rw [adj.homEquiv_counit]
      _ = F.map α ≫ h := by rw [(adj.homEquiv B₀ A).symm_apply_apply]
  have hfac := le_def.mp hle i' hi' (𝟙 A)
  simpa using hfac

/-- **Adjoint transport of precovering ideals**: pushing a precovering ideal forward along an
additive left adjoint preserves the precovering property. -/
theorem IsPrecovering.mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive]
    {I : MorphismIdeal C} (hI : I.IsPrecovering) :
    (I.mapIdeal F).IsPrecovering := fun A ↦ by
  obtain ⟨X, i₀, hi₀⟩ := hI (G.obj A)
  exact ⟨F.obj X, F.map i₀ ≫ adj.counit.app A, hi₀.mapIdeal_of_adjunction adj⟩

/-- **Adjoint transport of ideal preenvelopes**: for an adjunction `adj : F ⊣ G` between
preadditive categories with `G` additive, if `j₀ : F.obj A ⟶ Y` is a `J`-preenvelope of `F.obj A`,
then `adj.unit.app A ≫ G.map j₀ : A ⟶ G.obj Y` is a `(J.mapIdeal G)`-preenvelope of `A`. -/
theorem IsPreenvelope.mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Additive]
    {J : MorphismIdeal D} {A : C} {Y : D} {j₀ : F.obj A ⟶ Y} (hj₀ : J.IsPreenvelope j₀) :
    (J.mapIdeal G).IsPreenvelope (adj.unit.app A ≫ G.map j₀) := by
  refine ⟨(J.mapIdeal G).comp_mem_left (adj.unit.app A) (map_mem_mapIdeal G hj₀.mem),
    fun Y' j' hj' ↦ ?_⟩
  have hle : J.mapIdeal G ≤ factorThroughRightIdeal (adj.unit.app A ≫ G.map j₀) := by
    rw [mapIdeal_le_iff]
    intro A₀ B₀ β hβ
    rw [mem_comap_hom]
    intro g
    obtain ⟨σ, hσ⟩ := hj₀.exists_factor (J.comp_mem_left ((adj.homEquiv A A₀).symm g) hβ)
    refine ⟨G.map σ, ?_⟩
    calc
      (adj.unit.app A ≫ G.map j₀) ≫ G.map σ = adj.unit.app A ≫ G.map (j₀ ≫ σ) := by
        rw [Category.assoc, ← G.map_comp]
      _ = adj.unit.app A ≫ G.map ((adj.homEquiv A A₀).symm g ≫ β) := by rw [hσ]
      _ = (adj.unit.app A ≫ G.map ((adj.homEquiv A A₀).symm g)) ≫ G.map β := by
        rw [G.map_comp, Category.assoc]
      _ = adj.homEquiv A A₀ ((adj.homEquiv A A₀).symm g) ≫ G.map β := by
        rw [adj.homEquiv_unit]
      _ = g ≫ G.map β := by rw [(adj.homEquiv A A₀).apply_symm_apply]
  have hfac := le_def.mp hle j' hj' (𝟙 A)
  simpa using hfac

/-- **Adjoint transport of preenveloping ideals**: pushing a preenveloping ideal forward along an
additive right adjoint preserves the preenveloping property. -/
theorem IsPreenveloping.mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Additive]
    {J : MorphismIdeal D} (hJ : J.IsPreenveloping) :
    (J.mapIdeal G).IsPreenveloping := fun A ↦ by
  obtain ⟨Y, j₀, hj₀⟩ := hJ (F.obj A)
  exact ⟨G.obj Y, adj.unit.app A ≫ G.map j₀, hj₀.mapIdeal_of_adjunction adj⟩

end AdjointTransport

/-! ### Concrete examples and non-examples -/

section Witnesses

/-- `⊥` is precovering in `SingleObj ℤ`. -/
theorem isPrecovering_bot_singleObj_int :
    (⊥ : MorphismIdeal (SingleObj ℤ)).IsPrecovering :=
  isPrecovering_bot

/-- `⊤` is precovering in `SingleObj ℤ`. -/
theorem isPrecovering_top_singleObj_int :
    (⊤ : MorphismIdeal (SingleObj ℤ)).IsPrecovering :=
  isPrecovering_top

/-- `⊥` is preenveloping in `SingleObj ℤ`. -/
theorem isPreenveloping_bot_singleObj_int :
    (⊥ : MorphismIdeal (SingleObj ℤ)).IsPreenveloping :=
  isPreenveloping_bot

/-- `⊤` is preenveloping in `SingleObj ℤ`. -/
theorem isPreenveloping_top_singleObj_int :
    (⊤ : MorphismIdeal (SingleObj ℤ)).IsPreenveloping :=
  isPreenveloping_top

/-- `𝟙 (SingleObj.star ℤ)` is a `⊤`-precover in `SingleObj ℤ`. -/
theorem isPrecover_id_top_singleObj_int :
    (⊤ : MorphismIdeal (SingleObj ℤ)).IsPrecover (𝟙 (SingleObj.star ℤ)) :=
  isPrecover_id_top _

/-- `𝟙 (SingleObj.star ℤ)` is a `⊤`-preenvelope in `SingleObj ℤ`. -/
theorem isPreenvelope_id_top_singleObj_int :
    (⊤ : MorphismIdeal (SingleObj ℤ)).IsPreenvelope (𝟙 (SingleObj.star ℤ)) :=
  isPreenvelope_id_top _

/-- `0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ` is not a `⊤`-precover. -/
theorem not_isPrecover_zero_top_singleObj_int :
    ¬ (⊤ : MorphismIdeal (SingleObj ℤ)).IsPrecover (0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ) := by
  intro h
  obtain ⟨τ, hτ⟩ := h.exists_factor (mem_top (𝟙 (SingleObj.star ℤ)))
  rw [comp_zero] at hτ
  have h01 : (0 : ℤ) = 1 := hτ
  exact zero_ne_one h01

/-- `0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ` is not a `⊤`-preenvelope. -/
theorem not_isPreenvelope_zero_top_singleObj_int :
    ¬ (⊤ : MorphismIdeal (SingleObj ℤ)).IsPreenvelope
      (0 : SingleObj.star ℤ ⟶ SingleObj.star ℤ) := by
  intro h
  obtain ⟨τ, hτ⟩ := h.exists_factor (mem_top (𝟙 (SingleObj.star ℤ)))
  rw [zero_comp] at hτ
  have h01 : (0 : ℤ) = 1 := hτ
  exact zero_ne_one h01

private abbrev polyVal {X Y : SingleObj (Polynomial ℤ)} (f : X ⟶ Y) : Polynomial ℤ := f

/-- The morphism ideal in `SingleObj (Polynomial ℤ)` corresponding to the non-principal two-sided
ideal `(2, X)` of `Polynomial ℤ`. -/
@[expose]
noncomputable def intPolyTwoXIdeal : MorphismIdeal (SingleObj (Polynomial ℤ)) :=
  (SingleObj.morphismIdealOrderIso (Polynomial ℤ)).symm
    (TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X})

/-- Definitional formula for `intPolyTwoXIdeal` via `SingleObj.morphismIdealOrderIso.symm`. -/
theorem intPolyTwoXIdeal_def :
    intPolyTwoXIdeal =
      (SingleObj.morphismIdealOrderIso (Polynomial ℤ)).symm
        (TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X}) := rfl

/-- Membership in `intPolyTwoXIdeal` coincides with membership in the two-sided ideal `(2, X)` of
`Polynomial ℤ`. -/
@[simp, grind =]
theorem mem_intPolyTwoXIdeal_hom_iff {X Y : SingleObj (Polynomial ℤ)} {f : X ⟶ Y} :
    f ∈ intPolyTwoXIdeal.hom X Y ↔
      (f : Polynomial ℤ) ∈ TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X} :=
  SingleObj.mem_morphismIdealOrderIso_symm_hom_iff

private noncomputable def evenConstPolyIdeal : TwoSidedIdeal (Polynomial ℤ) :=
  TwoSidedIdeal.mk' {p : Polynomial ℤ | (2 : ℤ) ∣ p.coeff 0}
    (by simp)
    (fun ha hb ↦ by simpa [Polynomial.coeff_add] using dvd_add ha hb)
    (fun ha ↦ by simpa [Polynomial.coeff_neg] using dvd_neg.mpr ha)
    (fun {x _} hy ↦ by simpa [Polynomial.mul_coeff_zero] using dvd_mul_of_dvd_right hy (x.coeff 0))
    (fun {_ y} hx ↦ by simpa [Polynomial.mul_coeff_zero] using dvd_mul_of_dvd_left hx (y.coeff 0))

private theorem two_dvd_coeff_zero_of_mem_span_two_X {p : Polynomial ℤ}
    (hp : p ∈ TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X}) :
    (2 : ℤ) ∣ p.coeff 0 := by
  have hle : TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X} ≤ evenConstPolyIdeal := by
    rw [TwoSidedIdeal.span_le]
    rintro q (rfl | rfl)
    · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (by simp)
    · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr (by simp)
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p).mp (hle hp)

private theorem false_of_mem_span_two_X_dvd_two_and_X {p : Polynomial ℤ}
    (hp : p ∈ TwoSidedIdeal.span {(2 : Polynomial ℤ), Polynomial.X})
    (h2 : p ∣ (2 : Polynomial ℤ)) (hX : p ∣ Polynomial.X) : False := by
  obtain ⟨a, ha⟩ := h2
  have h2ne : (2 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc : ((2 : Polynomial ℤ)).coeff 0 = 0 := by rw [h0]; simp
    simp at hc
  have hpne : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at ha
    exact h2ne ha
  have hane : a ≠ 0 := by
    intro ha0
    rw [ha0, mul_zero] at ha
    exact h2ne ha
  have hdeg : p.natDegree = 0 := by
    have hsum : p.natDegree + a.natDegree = (2 : Polynomial ℤ).natDegree := by
      rw [← Polynomial.natDegree_mul hpne hane, ← ha]
    have h2deg : (2 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_ofNat 2
    omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨b, hb⟩ := hX
  rw [hpC] at hb
  have hc1 : (1 : ℤ) = p.coeff 0 * b.coeff 1 := by
    have h := congrArg (fun q : Polynomial ℤ ↦ q.coeff 1) hb
    simpa [Polynomial.coeff_X, Polynomial.coeff_C_mul] using h
  have h2dvd : (2 : ℤ) ∣ p.coeff 0 := two_dvd_coeff_zero_of_mem_span_two_X hp
  have hdvd1 : (2 : ℤ) ∣ 1 := dvd_trans h2dvd ⟨b.coeff 1, hc1⟩
  omega

/-- `intPolyTwoXIdeal` is not a precovering ideal in `SingleObj (Polynomial ℤ)` because `(2, X)`
is not principal in `Polynomial ℤ`. -/
theorem not_isPrecovering_intPolyTwoXIdeal : ¬ intPolyTwoXIdeal.IsPrecovering := by
  intro h
  obtain ⟨⟨⟩, p, hp⟩ := h (SingleObj.star (Polynomial ℤ))
  have h2mem : (show SingleObj.star (Polynomial ℤ) ⟶ SingleObj.star (Polynomial ℤ) from
      (2 : Polynomial ℤ)) ∈
      intPolyTwoXIdeal.hom (SingleObj.star (Polynomial ℤ)) (SingleObj.star (Polynomial ℤ)) :=
    mem_intPolyTwoXIdeal_hom_iff.mpr (TwoSidedIdeal.subset_span (by simp))
  have hXmem : (show SingleObj.star (Polynomial ℤ) ⟶ SingleObj.star (Polynomial ℤ) from
      Polynomial.X) ∈
      intPolyTwoXIdeal.hom (SingleObj.star (Polynomial ℤ)) (SingleObj.star (Polynomial ℤ)) :=
    mem_intPolyTwoXIdeal_hom_iff.mpr (TwoSidedIdeal.subset_span (by simp))
  obtain ⟨a, ha⟩ := hp.exists_factor h2mem
  obtain ⟨b, hb⟩ := hp.exists_factor hXmem
  exact false_of_mem_span_two_X_dvd_two_and_X (mem_intPolyTwoXIdeal_hom_iff.mp hp.mem)
    ⟨polyVal a, (ha : polyVal p * polyVal a = 2).symm⟩
    ⟨polyVal b, (hb : polyVal p * polyVal b = Polynomial.X).symm⟩

/-- `intPolyTwoXIdeal` is not a preenveloping ideal in `SingleObj (Polynomial ℤ)` because
`(2, X)` is not principal in `Polynomial ℤ`. -/
theorem not_isPreenveloping_intPolyTwoXIdeal : ¬ intPolyTwoXIdeal.IsPreenveloping := by
  intro h
  obtain ⟨⟨⟩, p, hp⟩ := h (SingleObj.star (Polynomial ℤ))
  have h2mem : (show SingleObj.star (Polynomial ℤ) ⟶ SingleObj.star (Polynomial ℤ) from
      (2 : Polynomial ℤ)) ∈
      intPolyTwoXIdeal.hom (SingleObj.star (Polynomial ℤ)) (SingleObj.star (Polynomial ℤ)) :=
    mem_intPolyTwoXIdeal_hom_iff.mpr (TwoSidedIdeal.subset_span (by simp))
  have hXmem : (show SingleObj.star (Polynomial ℤ) ⟶ SingleObj.star (Polynomial ℤ) from
      Polynomial.X) ∈
      intPolyTwoXIdeal.hom (SingleObj.star (Polynomial ℤ)) (SingleObj.star (Polynomial ℤ)) :=
    mem_intPolyTwoXIdeal_hom_iff.mpr (TwoSidedIdeal.subset_span (by simp))
  obtain ⟨a, ha⟩ := hp.exists_factor h2mem
  obtain ⟨b, hb⟩ := hp.exists_factor hXmem
  have ha' : (2 : Polynomial ℤ) = polyVal p * polyVal a := by
    have ha0 : polyVal a * polyVal p = 2 := ha
    rw [mul_comm] at ha0
    exact ha0.symm
  have hb' : Polynomial.X = polyVal p * polyVal b := by
    have hb0 : polyVal b * polyVal p = Polynomial.X := hb
    rw [mul_comm] at hb0
    exact hb0.symm
  exact false_of_mem_span_two_X_dvd_two_and_X (mem_intPolyTwoXIdeal_hom_iff.mp hp.mem)
    ⟨polyVal a, ha'⟩ ⟨polyVal b, hb'⟩

end Witnesses

end TauCeti.MorphismIdeal
