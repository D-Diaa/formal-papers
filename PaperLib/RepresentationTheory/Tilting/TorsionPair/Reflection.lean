module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Adjoint Reflection Equivalence on Counit- and Unit-Reflexive Subcategories

This module develops the general categorical reflection equivalence for an adjunction
`adj : G ⊣ F` between categories `A` and `B`:

1. **Counit- and unit-reflexive subcategories (`counitIsoObj`, `unitIsoObj`)**: object properties
   selecting objects where the counit `adj.counit.app M` or unit `adj.unit.app N` is an
   isomorphism, triangle-identity invariance under `F` and `G`, stability under retracts, and
   closure under zero objects and binary products when `F` and `G` are additive.
2. **Restricted and full reflection equivalences (`subpropertyEquivalence`,
   `counitUnitEquivalence`)**: categorical equivalences between invariant subproperties of
   `adj.counitIsoObj` and `adj.unitIsoObj`, together with `@[simp]` evaluation lemmas on objects
   and morphisms.

## Main declarations

* `CategoryTheory.Adjunction.counitIsoObj`, `CategoryTheory.Adjunction.unitIsoObj`: counit- and
  unit-reflexive object properties of an adjunction.
* `CategoryTheory.Adjunction.unitIsoObj_functor_obj`,
  `CategoryTheory.Adjunction.counitIsoObj_leftAdjoint_obj`: triangle-identity invariance under
  the adjoint functors.
* `CategoryTheory.Adjunction.subpropertyEquivalence`,
  `CategoryTheory.Adjunction.counitUnitEquivalence`: restricted and full reflection equivalences
  between counit- and unit-reflexive full subcategories.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.Adjunction

section Reflection

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {G : B ⥤ A} {F : A ⥤ B}

/-- The counit-reflexive object property $\mathrm{Fix}_{\varepsilon}(G \dashv F)$ of
`adj : G ⊣ F`. -/
def counitIsoObj (adj : G ⊣ F) : ObjectProperty A := fun M ↦ IsIso (adj.counit.app M)

/-- Definitional equation for `counitIsoObj`. -/
lemma counitIsoObj_def (adj : G ⊣ F) :
    adj.counitIsoObj = fun M ↦ IsIso (adj.counit.app M) := rfl

/-- Membership characterization for `adj.counitIsoObj`. -/
@[simp, grind =]
lemma counitIsoObj_iff (adj : G ⊣ F) (M : A) : adj.counitIsoObj M ↔ IsIso (adj.counit.app M) :=
  Iff.rfl

/-- The unit-reflexive object property $\mathrm{Fix}_{\eta}(G \dashv F)$ of `adj : G ⊣ F`. -/
def unitIsoObj (adj : G ⊣ F) : ObjectProperty B := fun N ↦ IsIso (adj.unit.app N)

/-- Definitional equation for `unitIsoObj`. -/
lemma unitIsoObj_def (adj : G ⊣ F) : adj.unitIsoObj = fun N ↦ IsIso (adj.unit.app N) := rfl

/-- Membership characterization for `adj.unitIsoObj`. -/
@[simp, grind =]
lemma unitIsoObj_iff (adj : G ⊣ F) (N : B) :
    adj.unitIsoObj N ↔ IsIso (adj.unit.app N) := Iff.rfl

/-- Right triangle invariance: `M ∈ adj.counitIsoObj → F.obj M ∈ adj.unitIsoObj`. -/
theorem unitIsoObj_functor_obj (adj : G ⊣ F) {M : A} (hM : adj.counitIsoObj M) :
    adj.unitIsoObj (F.obj M) := by
  rw [unitIsoObj_iff]
  have : IsIso (adj.counit.app M) := (adj.counitIsoObj_iff M).mp hM
  have : IsIso (adj.unit.app (F.obj M) ≫ F.map (adj.counit.app M)) :=
    (adj.right_triangle_components M).symm ▸ (inferInstance : IsIso (𝟙 (F.obj M)))
  exact IsIso.of_isIso_comp_right (adj.unit.app (F.obj M)) (F.map (adj.counit.app M))

/-- Left triangle invariance: `N ∈ adj.unitIsoObj → G.obj N ∈ adj.counitIsoObj`. -/
theorem counitIsoObj_leftAdjoint_obj (adj : G ⊣ F) {N : B} (hN : adj.unitIsoObj N) :
    adj.counitIsoObj (G.obj N) := by
  rw [counitIsoObj_iff]
  have : IsIso (adj.unit.app N) := (adj.unitIsoObj_iff N).mp hN
  have : IsIso (G.map (adj.unit.app N) ≫ adj.counit.app (G.obj N)) :=
    (adj.left_triangle_components N).symm ▸ (inferInstance : IsIso (𝟙 (G.obj N)))
  exact IsIso.of_isIso_comp_left (G.map (adj.unit.app N)) (adj.counit.app (G.obj N))

/-- `adj.counitIsoObj` is stable under retracts (and hence closed under isomorphisms). -/
instance instIsStableUnderRetractsCounitIsoObj (adj : G ⊣ F) :
    adj.counitIsoObj.IsStableUnderRetracts where
  of_retract r hY := (adj.counitIsoObj_iff _).mpr <|
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
      (adj.counit.retractArrowApp r) ((adj.counitIsoObj_iff _).mp hY)

/-- `adj.unitIsoObj` is stable under retracts (and hence closed under isomorphisms). -/
instance instIsStableUnderRetractsUnitIsoObj (adj : G ⊣ F) :
    adj.unitIsoObj.IsStableUnderRetracts where
  of_retract r hY := (adj.unitIsoObj_iff _).mpr <|
    MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
      (adj.unit.retractArrowApp r) ((adj.unitIsoObj_iff _).mp hY)

/-- When `F` and `G` are additive, `adj.counitIsoObj` contains zero objects. -/
instance instContainsZeroCounitIsoObj [Preadditive A] [Preadditive B] [G.Additive] [F.Additive]
    [HasZeroObject A] (adj : G ⊣ F) : adj.counitIsoObj.ContainsZero where
  exists_zero := ⟨0, isZero_zero A,
    (adj.counitIsoObj_iff 0).mpr ((G.map_isZero (F.map_isZero (isZero_zero A))).isIso
      (isZero_zero A) _)⟩

/-- When `F` and `G` are additive, `adj.unitIsoObj` contains zero objects. -/
instance instContainsZeroUnitIsoObj [Preadditive A] [Preadditive B] [G.Additive] [F.Additive]
    [HasZeroObject B] (adj : G ⊣ F) : adj.unitIsoObj.ContainsZero where
  exists_zero := ⟨0, isZero_zero B,
    (adj.unitIsoObj_iff 0).mpr ((isZero_zero B).isIso
      (F.map_isZero (G.map_isZero (isZero_zero B))) _)⟩

private lemma isIso_app_of_limit_pair {D : Type*} [Category* D] [Preadditive D]
    {K₁ K₂ : D ⥤ D} [K₁.Additive] [K₂.Additive] (α : K₁ ⟶ K₂) {X : D}
    {P : ObjectProperty D} (p : P.LimitOfShape (Discrete WalkingPair) X)
    (hP : ∀ j, IsIso (α.app (p.diag.obj j))) : IsIso (α.app X) := by
  let c : BinaryFan (p.diag.obj ⟨.left⟩) (p.diag.obj ⟨.right⟩) :=
    BinaryFan.mk (p.cone.π.app ⟨.left⟩) (p.cone.π.app ⟨.right⟩)
  have hc : IsLimit c := (IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) p.cone).symm
    p.isLimit |>.ofIsoLimit (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c]))
  let i₁ : p.diag.obj ⟨.left⟩ ⟶ X := hc.lift (BinaryFan.mk (𝟙 _) 0)
  let i₂ : p.diag.obj ⟨.right⟩ ⟶ X := hc.lift (BinaryFan.mk 0 (𝟙 _))
  have htot : c.fst ≫ i₁ + c.snd ≫ i₂ = 𝟙 X := hc.hom_ext fun ⟨j⟩ ↦ by
    cases j
    · change (c.fst ≫ i₁ + c.snd ≫ i₂) ≫ c.fst = 𝟙 X ≫ c.fst
      simp [i₁, i₂]
    · change (c.fst ≫ i₁ + c.snd ≫ i₂) ≫ c.snd = 𝟙 X ≫ c.snd
      simp [i₁, i₂]
  have := hP ⟨.left⟩; have := hP ⟨.right⟩
  refine ⟨⟨K₂.map c.fst ≫ inv (α.app _) ≫ K₁.map i₁ +
    K₂.map c.snd ≫ inv (α.app _) ≫ K₁.map i₂, ?_, ?_⟩⟩
  · have h1 : α.app X ≫ K₂.map c.fst = K₁.map c.fst ≫ α.app _ :=
      (α.naturality c.fst).symm
    have h2 : α.app X ≫ K₂.map c.snd = K₁.map c.snd ≫ α.app _ :=
      (α.naturality c.snd).symm
    rw [Preadditive.comp_add, ← Category.assoc (α.app X), ← Category.assoc (α.app X),
      h1, h2, Category.assoc, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, ← K₁.map_comp, ← K₁.map_comp,
      ← K₁.map_add, htot]
    exact K₁.map_id X
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      α.naturality i₁, α.naturality i₂, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc,
      ← K₂.map_comp, ← K₂.map_comp, ← K₂.map_add, htot]
    exact K₂.map_id X

/-- When `F` and `G` are additive, `adj.counitIsoObj` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsCounitIsoObj [Preadditive A] [Preadditive B] [G.Additive]
    [F.Additive] (adj : G ⊣ F) : adj.counitIsoObj.IsClosedUnderBinaryProducts where
  limitsOfShape_le _ := fun ⟨p⟩ ↦ (adj.counitIsoObj_iff _).mpr
    (isIso_app_of_limit_pair adj.counit p fun j ↦ (adj.counitIsoObj_iff _).mp (p.prop_diag_obj j))

/-- When `F` and `G` are additive, `adj.unitIsoObj` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsUnitIsoObj [Preadditive A] [Preadditive B] [G.Additive]
    [F.Additive] (adj : G ⊣ F) : adj.unitIsoObj.IsClosedUnderBinaryProducts where
  limitsOfShape_le _ := fun ⟨p⟩ ↦ (adj.unitIsoObj_iff _).mpr
    (isIso_app_of_limit_pair adj.unit p fun j ↦ (adj.unitIsoObj_iff _).mp (p.prop_diag_obj j))

/-- **Invariant-subproperty reflection equivalence**: if `P ≤ adj.counitIsoObj` and
`Q ≤ adj.unitIsoObj` are invariant under `F` and `G`, then `F` and `G` restrict to an equivalence
`P.FullSubcategory ≌ Q.FullSubcategory`. -/
noncomputable def subpropertyEquivalence (adj : G ⊣ F) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hP : P ≤ adj.counitIsoObj) (hQ : Q ≤ adj.unitIsoObj)
    (hFP : ∀ M, P M → Q (F.obj M)) (hGQ : ∀ N, Q N → P (G.obj N)) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ F) (fun M ↦ hFP M.obj M.property)
  inverse := P.lift (Q.ι ⋙ G) (fun N ↦ hGQ N.obj N.property)
  unitIso := NatIso.ofComponents
    (fun M ↦ (P.isoMk (@asIso A _ (G.obj (F.obj M.obj)) M.obj (adj.counit.app M.obj)
      ((adj.counitIsoObj_iff M.obj).mp (hP M.obj M.property)))).symm)
    (fun {M₁ M₂} f ↦ by
      have : IsIso (adj.counit.app M₁.obj) :=
        (adj.counitIsoObj_iff _).mp (hP M₁.obj M₁.property)
      have : IsIso (adj.counit.app M₂.obj) :=
        (adj.counitIsoObj_iff _).mp (hP M₂.obj M₂.property)
      apply ObjectProperty.hom_ext
      change f.hom ≫ inv (adj.counit.app M₂.obj) =
        inv (adj.counit.app M₁.obj) ≫ G.map (F.map f.hom)
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (adj.counit.naturality f.hom).symm)
  counitIso := NatIso.ofComponents
    (fun N ↦ (Q.isoMk (@asIso B _ N.obj (F.obj (G.obj N.obj)) (adj.unit.app N.obj)
      ((adj.unitIsoObj_iff N.obj).mp (hQ N.obj N.property)))).symm)
    (fun {N₁ N₂} g ↦ by
      have : IsIso (adj.unit.app N₁.obj) := (adj.unitIsoObj_iff _).mp (hQ N₁.obj N₁.property)
      have : IsIso (adj.unit.app N₂.obj) := (adj.unitIsoObj_iff _).mp (hQ N₂.obj N₂.property)
      apply ObjectProperty.hom_ext
      change F.map (G.map g.hom) ≫ inv (adj.unit.app N₂.obj) =
        inv (adj.unit.app N₁.obj) ≫ g.hom
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (adj.unit.naturality g.hom).symm)
  functor_unitIso_comp M := by
    have : IsIso (adj.counit.app M.obj) := (adj.counitIsoObj_iff _).mp (hP M.obj M.property)
    have : IsIso (adj.unit.app (F.obj M.obj)) :=
      (adj.unitIsoObj_iff _).mp (hQ _ (hFP M.obj M.property))
    apply ObjectProperty.hom_ext
    change F.map (inv (adj.counit.app M.obj)) ≫ inv (adj.unit.app (F.obj M.obj)) =
      𝟙 (F.obj M.obj)
    rw [Functor.map_inv, IsIso.inv_comp_eq]
    refine (IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components M.obj)).trans ?_
    exact (Category.comp_id _).symm

/-- The forward functor of `subpropertyEquivalence` acts on underlying objects as `F.obj`. -/
@[simp]
lemma subpropertyEquivalence_functor_obj_obj (adj : G ⊣ F) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hP : P ≤ adj.counitIsoObj) (hQ : Q ≤ adj.unitIsoObj)
    (hFP : ∀ M, P M → Q (F.obj M)) (hGQ : ∀ N, Q N → P (G.obj N)) (M : P.FullSubcategory) :
    ((adj.subpropertyEquivalence P Q hP hQ hFP hGQ).functor.obj M).obj = F.obj M.obj := rfl

/-- The forward functor of `subpropertyEquivalence` acts on underlying morphisms as `F.map`. -/
@[simp]
lemma subpropertyEquivalence_functor_map_hom (adj : G ⊣ F) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hP : P ≤ adj.counitIsoObj) (hQ : Q ≤ adj.unitIsoObj)
    (hFP : ∀ M, P M → Q (F.obj M)) (hGQ : ∀ N, Q N → P (G.obj N))
    {M₁ M₂ : P.FullSubcategory} (f : M₁ ⟶ M₂) :
    ((adj.subpropertyEquivalence P Q hP hQ hFP hGQ).functor.map f).hom = F.map f.hom := rfl

/-- The inverse functor of `subpropertyEquivalence` acts on underlying objects as `G.obj`. -/
@[simp]
lemma subpropertyEquivalence_inverse_obj_obj (adj : G ⊣ F) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hP : P ≤ adj.counitIsoObj) (hQ : Q ≤ adj.unitIsoObj)
    (hFP : ∀ M, P M → Q (F.obj M)) (hGQ : ∀ N, Q N → P (G.obj N)) (N : Q.FullSubcategory) :
    ((adj.subpropertyEquivalence P Q hP hQ hFP hGQ).inverse.obj N).obj = G.obj N.obj := rfl

/-- The inverse functor of `subpropertyEquivalence` acts on underlying morphisms as `G.map`. -/
@[simp]
lemma subpropertyEquivalence_inverse_map_hom (adj : G ⊣ F) (P : ObjectProperty A)
    (Q : ObjectProperty B) (hP : P ≤ adj.counitIsoObj) (hQ : Q ≤ adj.unitIsoObj)
    (hFP : ∀ M, P M → Q (F.obj M)) (hGQ : ∀ N, Q N → P (G.obj N))
    {N₁ N₂ : Q.FullSubcategory} (g : N₁ ⟶ N₂) :
    ((adj.subpropertyEquivalence P Q hP hQ hFP hGQ).inverse.map g).hom = G.map g.hom := rfl

/-- **Adjoint reflection equivalence** between `adj.counitIsoObj` and `adj.unitIsoObj`. -/
noncomputable def counitUnitEquivalence (adj : G ⊣ F) :
    adj.counitIsoObj.FullSubcategory ≌ adj.unitIsoObj.FullSubcategory :=
  adj.subpropertyEquivalence adj.counitIsoObj adj.unitIsoObj le_rfl le_rfl
    (fun _ hM ↦ adj.unitIsoObj_functor_obj hM) (fun _ hN ↦ adj.counitIsoObj_leftAdjoint_obj hN)

/-- The forward functor of `counitUnitEquivalence` acts on underlying objects as `F.obj`. -/
@[simp]
lemma counitUnitEquivalence_functor_obj_obj (adj : G ⊣ F) (M : adj.counitIsoObj.FullSubcategory) :
    (adj.counitUnitEquivalence.functor.obj M).obj = F.obj M.obj := rfl

/-- The forward functor of `counitUnitEquivalence` acts on underlying morphisms as `F.map`. -/
@[simp]
lemma counitUnitEquivalence_functor_map_hom (adj : G ⊣ F)
    {M₁ M₂ : adj.counitIsoObj.FullSubcategory} (f : M₁ ⟶ M₂) :
    (adj.counitUnitEquivalence.functor.map f).hom = F.map f.hom := rfl

/-- The inverse functor of `counitUnitEquivalence` acts on underlying objects as `G.obj`. -/
@[simp]
lemma counitUnitEquivalence_inverse_obj_obj (adj : G ⊣ F) (N : adj.unitIsoObj.FullSubcategory) :
    (adj.counitUnitEquivalence.inverse.obj N).obj = G.obj N.obj := rfl

/-- The inverse functor of `counitUnitEquivalence` acts on underlying morphisms as `G.map`. -/
@[simp]
lemma counitUnitEquivalence_inverse_map_hom (adj : G ⊣ F)
    {N₁ N₂ : adj.unitIsoObj.FullSubcategory} (g : N₁ ⟶ N₂) :
    (adj.counitUnitEquivalence.inverse.map g).hom = G.map g.hom := rfl

end Reflection

end CategoryTheory.Adjunction
