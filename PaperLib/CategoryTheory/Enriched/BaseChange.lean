module

public import PaperLib.CategoryTheory.Enriched.EnrichedCatLimits

/-!
# Enriched Change of Base, Homotopy Category Functor, and Homotopy Isofibrations

Building on `PaperLib.CategoryTheory.Enriched.EnrichedCatLimits`, this module develops change of
base and homotopy-category morphism properties along a lax monoidal functor $L : \mathcal{V} \to
\mathcal{W}$:
1. **Change of Base and Homotopy Category Functor**:
   Transport of enriched functors (`CategoryTheory.EnrichedFunctor.transport`), the change-of-base
   functor `CategoryTheory.EnrichedCat.changeOfBase`, the underlying-category functor
   `CategoryTheory.EnrichedCat.forgetEnrichmentFunctor`, their composite
   `CategoryTheory.EnrichedCat.hoCat`, and the hom-set equivalence
   `CategoryTheory.EnrichedCat.hoCatHomEquiv`.
2. **Local Inversion and Finite Product Preservation**:
   Full faithfulness of `((hoCat L).map p).toFunctor` when `p` is locally in a class inverted by
   `L` (`CategoryTheory.EnrichedCat.hoCatMapFullyFaithfulOfIsLocallyIn`), and preservation of
   terminal and binary product $\mathcal{V}$-categories up to categorical equivalence
   (`CategoryTheory.EnrichedCat.hoCatTerminalEquiv`, `CategoryTheory.EnrichedCat.hoCatProdEquiv`).
3. **Isofibrations, Essential Surjections, and Base-Change Stability**:
   Morphism properties `CategoryTheory.Cat.isIsofibration` and `CategoryTheory.Cat.isEssSurj` on
   `CategoryTheory.Cat`, their inverse images `CategoryTheory.EnrichedCat.isHoEssSurj` and
   `CategoryTheory.EnrichedCat.isHoIsofibration` on `CategoryTheory.EnrichedCat` with closure,
   cancellation, and separation witnesses, and pullback stability of `isHoIsofibration` when `L`
   preserves pullbacks (`CategoryTheory.EnrichedCat.instIsStableUnderBaseChangeIsHoIsofibration`).

## Main declarations
- `CategoryTheory.EnrichedFunctor.transport`, `CategoryTheory.EnrichedCat.changeOfBase`,
  `CategoryTheory.EnrichedCat.forgetEnrichmentFunctor`, `CategoryTheory.EnrichedCat.hoCat`,
  `CategoryTheory.EnrichedCat.hoCatHomEquiv`
- `CategoryTheory.EnrichedCat.hoCatMapFullyFaithfulOfIsLocallyIn`,
  `CategoryTheory.EnrichedCat.hoCatTerminalEquiv`, `CategoryTheory.EnrichedCat.hoCatProdEquiv`
- `CategoryTheory.Cat.isIsofibration`, `CategoryTheory.Cat.isEssSurj`,
  `CategoryTheory.EnrichedCat.isHoEssSurj`, `CategoryTheory.EnrichedCat.isHoIsofibration`,
  `CategoryTheory.EnrichedCat.hoCatPullbackHomLift`,
  `CategoryTheory.EnrichedCat.isHoIsofibration_pullbackFst`,
  `CategoryTheory.EnrichedCat.instIsStableUnderBaseChangeIsHoIsofibration`
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

section ChangeOfBase

universe w w' v v' u u₁ u₂ u₃

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {W : Type v'} [Category.{w'} W] [MonoidalCategory W]

namespace CategoryTheory.EnrichedFunctor

variable (F : V ⥤ W) [F.LaxMonoidal]

/-- Transport a `V`-functor `p : EnrichedFunctor V C D` along a lax monoidal functor `F : V ⥤ W`. -/
@[simps]
def transport {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (p : EnrichedFunctor V C D) :
    EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D) where
  obj x := p.obj x
  map x y := F.map (p.map x y)
  map_id (x : C) := (Category.assoc _ _ _).trans ((congrArg _ (F.map_comp _ _).symm).trans
    (congrArg (Functor.LaxMonoidal.ε F ≫ F.map ·) (p.map_id x)))
  map_comp (x y z : C) := (Category.assoc _ _ _).trans
    ((congrArg _ ((F.map_comp _ _).symm.trans (congrArg F.map (p.map_comp x y z)))).trans
      ((congrArg _ (F.map_comp _ _)).trans (Functor.LaxMonoidal.μ_natural_assoc F _ _ _).symm))

/-- Transporting the identity `V`-functor along `F` yields the identity `W`-functor. -/
@[simp] lemma transport_id (C : Type u₁) [EnrichedCategory V C] :
    transport F (EnrichedFunctor.id V C) = EnrichedFunctor.id W (TransportEnrichment F C) :=
  EnrichedFunctor.ext W (fun _ ↦ rfl) fun (x y : C) ↦
    (Category.comp_id _).trans (F.map_id (x ⟶[V] y))

/-- Transporting a composite of `V`-functors along `F` yields the composite of transported ones. -/
@[simp] lemma transport_comp {C : Type u₁} [EnrichedCategory V C] {D : Type u₂}
    [EnrichedCategory V D] {E : Type u₃} [EnrichedCategory V E] (p : EnrichedFunctor V C D)
    (q : EnrichedFunctor V D E) : transport F (p.comp V q) = (transport F p).comp W (transport F q)
    := EnrichedFunctor.ext W (fun _ ↦ rfl) fun (x y : C) ↦
      (Category.comp_id _).trans (F.map_comp (p.map x y) (q.map (p.obj x) (p.obj y)))

/-- The underlying ordinary functor of the identity `W`-functor equals `Functor.id`. -/
@[simp] lemma forget_id_eq (C : Type u₁) [EnrichedCategory W C] :
    (EnrichedFunctor.id W C).forget = Functor.id (ForgetEnrichment W C) :=
  Functor.ext (fun _ ↦ rfl) fun _ _ f ↦
    (congrArg (ForgetEnrichment.homOf W) (Category.comp_id (ForgetEnrichment.homTo W f))).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The underlying ordinary functor of a composite of `W`-functors preserves composition. -/
@[simp] lemma forget_comp_eq {C : Type u₁} [EnrichedCategory W C] {D : Type u₂}
    [EnrichedCategory W D] {E : Type u₃} [EnrichedCategory W E] (p : EnrichedFunctor W C D)
    (q : EnrichedFunctor W D E) : (p.comp W q).forget = p.forget ⋙ q.forget :=
  Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    (congrArg (ForgetEnrichment.homOf W) (Category.assoc _ _ _).symm).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.EnrichedCat

/-- Change of enrichment base `EnrichedCat V ⥤ EnrichedCat W` along `F : V ⥤ W`. -/
@[simps obj]
def changeOfBase (F : V ⥤ W) [F.LaxMonoidal] :
    EnrichedCat.{w, v, u} V ⥤ EnrichedCat.{w', v', u} W where
  obj A := EnrichedCat.of W (TransportEnrichment F A)
  map {A B} p := EnrichedFunctor.transport F (C := A) (D := B) p
  map_id A := EnrichedFunctor.transport_id F A
  map_comp p q := EnrichedFunctor.transport_comp F p q

/-- Action of `changeOfBase` on morphisms. -/
@[simp] lemma changeOfBase_map (F : V ⥤ W) [F.LaxMonoidal] {A B : EnrichedCat.{w, v, u} V}
    (p : A ⟶ B) : (changeOfBase F).map p = EnrichedFunctor.transport F (C := A) (D := B) p := rfl

variable (W) in
/-- The underlying-category functor `EnrichedCat W ⥤ Cat` sending `A` to `ForgetEnrichment W A`. -/
@[simps]
def forgetEnrichmentFunctor : EnrichedCat.{w', v', u} W ⥤ Cat.{w', u} where
  obj A := Cat.of (ForgetEnrichment W A)
  map p := (EnrichedFunctor.forget (W := W) p).toCatHom
  map_id A := congrArg Functor.toCatHom (EnrichedFunctor.forget_id_eq A)
  map_comp p q := congrArg Functor.toCatHom (EnrichedFunctor.forget_comp_eq p q)

/-- The homotopy category functor `EnrichedCat V ⥤ Cat` along a lax monoidal `L : V ⥤ W`. -/
def hoCat (L : V ⥤ W) [L.LaxMonoidal] : EnrichedCat.{w, v, u} V ⥤ Cat.{w', u} where
  obj A := Cat.of (ForgetEnrichment W (TransportEnrichment L A))
  map p := (EnrichedFunctor.forget (W := W) (EnrichedFunctor.transport L p)).toCatHom
  map_id A := congrArg Functor.toCatHom ((congrArg (EnrichedFunctor.forget (W := W))
    (EnrichedFunctor.transport_id L A)).trans (EnrichedFunctor.forget_id_eq _))
  map_comp p q := congrArg Functor.toCatHom ((congrArg (EnrichedFunctor.forget (W := W))
    (EnrichedFunctor.transport_comp L p q)).trans (EnrichedFunctor.forget_comp_eq _ _))

/-- The homotopy category functor `hoCat L` equals `changeOfBase L ⋙ forgetEnrichmentFunctor W`. -/
lemma hoCat_eq_comp (L : V ⥤ W) [L.LaxMonoidal] :
    hoCat.{w, w', v, v', u} L = changeOfBase L ⋙ forgetEnrichmentFunctor W := rfl

/-- Object action of `hoCat L`. -/
lemma hoCat_obj (L : V ⥤ W) [L.LaxMonoidal] (A : EnrichedCat.{w, v, u} V) :
    (hoCat L).obj A = Cat.of (ForgetEnrichment W (TransportEnrichment L A)) := rfl

/-- Morphism action of `hoCat L`. -/
lemma hoCat_map (L : V ⥤ W) [L.LaxMonoidal] {A B : EnrichedCat.{w, v, u} V} (p : A ⟶ B) :
    (hoCat L).map p = (EnrichedFunctor.forget (W := W) (EnrichedFunctor.transport L p)).toCatHom :=
  rfl

/-- View an object of `A : EnrichedCat V` as an object of `(hoCat L).obj A`. -/
abbrev hoCatObjOf (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V} (a : A) :
    (hoCat L).obj A := ForgetEnrichment.of W (C := TransportEnrichment L A) a

/-- View an object of `(hoCat L).obj A` as an object of `A : EnrichedCat V`. -/
abbrev hoCatObjTo (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (a : (hoCat L).obj A) : A := ForgetEnrichment.to W (C := TransportEnrichment L A) a

/-- Two objects of `(hoCat L).obj A` are equal iff their underlying objects in `A` are equal. -/
lemma hoCatObj_eq_iff (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (x y : (hoCat L).obj A) : x = y ↔ (hoCatObjTo L x : A) = (hoCatObjTo L y : A) := Iff.rfl

/-- Equivalence `(x ⟶ y) ≃ (𝟙_ W ⟶ L.obj (x ⟶[V] y))` for `x, y : (hoCat L).obj A`. -/
def hoCatHomEquiv (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (x y : (hoCat L).obj A) : (x ⟶ y) ≃ (𝟙_ W ⟶ L.obj (hoCatObjTo L x ⟶[V] hoCatObjTo L y)) where
  toFun f := ForgetEnrichment.homTo W (C := TransportEnrichment L A) f
  invFun g := ForgetEnrichment.homOf W (C := TransportEnrichment L A) g
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward direction of `hoCatHomEquiv`. -/
lemma hoCatHomEquiv_apply (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (x y : (hoCat L).obj A) (f : x ⟶ y) :
    hoCatHomEquiv L x y f = ForgetEnrichment.homTo W (C := TransportEnrichment L A) f := rfl

/-- Inverse direction of `hoCatHomEquiv`. -/
@[simp, grind =] lemma hoCatHomEquiv_symm_apply (L : V ⥤ W) [L.LaxMonoidal]
    {A : EnrichedCat.{w, v, u} V} (x y : (hoCat L).obj A)
    (g : 𝟙_ W ⟶ L.obj (hoCatObjTo L x ⟶[V] hoCatObjTo L y)) :
    (hoCatHomEquiv L x y).symm g = ForgetEnrichment.homOf W (C := TransportEnrichment L A) g := rfl

/-- Applying `hoCatHomEquiv` to `ForgetEnrichment.homOf` recovers the underlying morphism. -/
@[simp] lemma hoCatHomEquiv_homOf (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (x y : (hoCat L).obj A) (g : 𝟙_ W ⟶ L.obj (hoCatObjTo L x ⟶[V] hoCatObjTo L y)) :
    hoCatHomEquiv L x y (ForgetEnrichment.homOf W (C := TransportEnrichment L A) g) = g := rfl

/-- Evaluation of `hoCatHomEquiv` on an identity morphism. -/
@[simp, grind =] lemma hoCatHomEquiv_id (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    (x : (hoCat L).obj A) :
    hoCatHomEquiv L x x (𝟙 x) = Functor.LaxMonoidal.ε L ≫ L.map (eId V (hoCatObjTo L x)) :=
  ForgetEnrichment.homTo_id W (C := TransportEnrichment L A) x

/-- Evaluation of `hoCatHomEquiv` on a composite morphism. -/
@[simp, grind =] lemma hoCatHomEquiv_comp (L : V ⥤ W) [L.LaxMonoidal] {A : EnrichedCat.{w, v, u} V}
    {x y z : (hoCat L).obj A} (f : x ⟶ y) (g : y ⟶ z) :
    hoCatHomEquiv L x z (f ≫ g) =
      (λ_ (𝟙_ W)).inv ≫ (hoCatHomEquiv L x y f ⊗ₘ hoCatHomEquiv L y z g) ≫
        Functor.LaxMonoidal.μ L _ _ ≫
          L.map (eComp V (hoCatObjTo L x) (hoCatObjTo L y) (hoCatObjTo L z)) :=
  (ForgetEnrichment.homTo_comp W (C := TransportEnrichment L A) f g).trans (Category.assoc _ _ _)

/-- Action of `((hoCat L).map p).toFunctor` on objects. -/
lemma hoCat_map_toFunctor_obj (L : V ⥤ W) [L.LaxMonoidal] {A B : EnrichedCat.{w, v, u} V}
    (p : A ⟶ B) (x : (hoCat L).obj A) :
    ((hoCat L).map p).toFunctor.obj x = hoCatObjOf L (p.obj (hoCatObjTo L x)) := rfl

/-- Action of `((hoCat L).map p).toFunctor` on morphisms under `hoCatHomEquiv`. -/
@[simp, grind =] lemma hoCatHomEquiv_map (L : V ⥤ W) [L.LaxMonoidal] {A B : EnrichedCat.{w, v, u} V}
    (p : A ⟶ B) {x y : (hoCat L).obj A} (f : x ⟶ y) :
    hoCatHomEquiv L (((hoCat L).map p).toFunctor.obj x) (((hoCat L).map p).toFunctor.obj y)
        (((hoCat L).map p).toFunctor.map f) =
      hoCatHomEquiv L x y f ≫ L.map (p.map (hoCatObjTo L x) (hoCatObjTo L y)) :=
  EnrichedFunctor.forget_map (EnrichedFunctor.transport L p) f

/-- If `p : A ⟶ B` is locally in `K` and `L` sends `K` to isomorphisms in `W`, then
`((hoCat L).map p).toFunctor` is fully faithful. -/
noncomputable def hoCatMapFullyFaithfulOfIsLocallyIn (L : V ⥤ W) [L.LaxMonoidal]
    {K : MorphismProperty V} (hK : K ≤ (MorphismProperty.isomorphisms W).inverseImage L)
    {A B : EnrichedCat.{w, v, u} V} {p : A ⟶ B} (hp : isLocallyIn K p) :
    ((hoCat L).map p).toFunctor.FullyFaithful where
  preimage {x y} f :=
    let gIso := @asIso _ _ _ _ (L.map (p.map (hoCatObjTo L x) (hoCatObjTo L y)))
      (hK _ (hp (hoCatObjTo L x) (hoCatObjTo L y)))
    (hoCatHomEquiv L x y).symm (hoCatHomEquiv L _ _ f ≫ gIso.inv)
  map_preimage {x y} _ :=
    let gIso := @asIso _ _ _ _ (L.map (p.map (hoCatObjTo L x) (hoCatObjTo L y)))
      (hK _ (hp (hoCatObjTo L x) (hoCatObjTo L y)))
    (hoCatHomEquiv L _ _).injective ((hoCatHomEquiv_map L p _).trans
      ((congrArg (· ≫ _) ((hoCatHomEquiv L x y).apply_symm_apply _)).trans
        ((Category.assoc _ _ _).trans ((congrArg _ gIso.inv_hom_id).trans (Category.comp_id _)))))
  preimage_map {x y} f :=
    let gIso := @asIso _ _ _ _ (L.map (p.map (hoCatObjTo L x) (hoCatObjTo L y)))
      (hK _ (hp (hoCatObjTo L x) (hoCatObjTo L y)))
    (hoCatHomEquiv L x y).injective (((hoCatHomEquiv L x y).apply_symm_apply _).trans
      ((congrArg (· ≫ gIso.inv) (hoCatHomEquiv_map L p f)).trans
        ((Category.assoc _ _ _).trans ((congrArg _ gIso.hom_inv_id).trans (Category.comp_id _)))))

/-- Fullness of `((hoCat L).map p).toFunctor` when `p` is locally in `K` inverted by `L`. -/
theorem hoCat_map_full_of_isLocallyIn (L : V ⥤ W) [L.LaxMonoidal]
    {K : MorphismProperty V} (hK : K ≤ (MorphismProperty.isomorphisms W).inverseImage L)
    {A B : EnrichedCat.{w, v, u} V} {p : A ⟶ B} (hp : isLocallyIn K p) :
    ((hoCat L).map p).toFunctor.Full := (hoCatMapFullyFaithfulOfIsLocallyIn L hK hp).full

/-- Faithfulness of `((hoCat L).map p).toFunctor` when `p` is locally in `K` inverted by `L`. -/
theorem hoCat_map_faithful_of_isLocallyIn (L : V ⥤ W) [L.LaxMonoidal]
    {K : MorphismProperty V} (hK : K ≤ (MorphismProperty.isomorphisms W).inverseImage L)
    {A B : EnrichedCat.{w, v, u} V} {p : A ⟶ B} (hp : isLocallyIn K p) :
    ((hoCat L).map p).toFunctor.Faithful := (hoCatMapFullyFaithfulOfIsLocallyIn L hK hp).faithful

/-- Canonical comparison functor `(hoCat L).obj (terminalVCat V) ⥤ Discrete PUnit.{u + 1}`. -/
noncomputable def hoCatTerminalComparison [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal] :
    (hoCat L).obj (terminalVCat.{w, v, u} V) ⥤ Discrete PUnit.{u + 1} :=
  (Functor.const _).obj (Discrete.mk PUnit.unit)

/-- Object action of `hoCatTerminalComparison L`. -/
@[simp] lemma hoCatTerminalComparison_obj [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    (x : (hoCat L).obj (terminalVCat.{w, v, u} V)) :
    (hoCatTerminalComparison L).obj x = Discrete.mk PUnit.unit := rfl

/-- Morphism action of `hoCatTerminalComparison L`. -/
@[simp] lemma hoCatTerminalComparison_map [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    {x y : (hoCat L).obj (terminalVCat.{w, v, u} V)} (f : x ⟶ y) :
    (hoCatTerminalComparison L).map f = 𝟙 (Discrete.mk PUnit.unit) := rfl

/-- When `L : V ⥤ W` preserves the terminal object, `hoCatTerminalComparison L` is fully
faithful. -/
noncomputable def hoCatTerminalComparisonFullyFaithful [HasTerminal V]
    (L : V ⥤ W) [L.LaxMonoidal] [PreservesLimit (Functor.empty.{0} V) L] :
    (hoCatTerminalComparison.{w, w', v, v', u} L).FullyFaithful where
  preimage {x _} _ := 𝟙 x
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ :=
    (hoCatHomEquiv L _ _).injective ((isLimitOfHasTerminalOfPreservesLimit L).hom_ext _ _)

/-- Inverse functor `Discrete PUnit.{u + 1} ⥤ (hoCat L).obj (terminalVCat V)`. -/
noncomputable def hoCatTerminalInverse [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal] :
    Discrete PUnit.{u + 1} ⥤ (hoCat L).obj (terminalVCat.{w, v, u} V) :=
  (Functor.const _).obj (hoCatObjOf L TerminalVCatObj.mk)

/-- Object action of `hoCatTerminalInverse L`. -/
@[simp] lemma hoCatTerminalInverse_obj [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    (x : Discrete PUnit.{u + 1}) :
    (hoCatTerminalInverse.{w, w', v, v', u} L).obj x =
      hoCatObjOf L (A := terminalVCat.{w, v, u} V) TerminalVCatObj.mk := rfl

/-- Morphism action of `hoCatTerminalInverse L`. -/
@[simp] lemma hoCatTerminalInverse_map [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    {x y : Discrete PUnit.{u + 1}} (f : x ⟶ y) :
    (hoCatTerminalInverse.{w, w', v, v', u} L).map f =
      𝟙 (hoCatObjOf L (A := terminalVCat.{w, v, u} V) TerminalVCatObj.mk) := rfl

/-- Equivalence `(hoCat L).obj (terminalVCat V) ≌ Discrete PUnit.{u + 1}` when `L` preserves
`⊤_ V`. -/
noncomputable def hoCatTerminalEquiv [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimit (Functor.empty.{0} V) L] :
    (hoCat L).obj (terminalVCat.{w, v, u} V) ≌ Discrete PUnit.{u + 1} where
  functor := hoCatTerminalComparison L
  inverse := hoCatTerminalInverse L
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id _).trans
    (((Category.id_comp _).trans ((hoCatTerminalComparisonFullyFaithful L).preimage_map f)).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Subsingleton.elim _ _
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The forward functor of `hoCatTerminalEquiv L` is `hoCatTerminalComparison L`. -/
@[simp] lemma hoCatTerminalEquiv_functor [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimit (Functor.empty.{0} V) L] :
    (hoCatTerminalEquiv.{w, w', v, v', u} L).functor = hoCatTerminalComparison L := rfl

/-- The inverse functor of `hoCatTerminalEquiv L` is `hoCatTerminalInverse L`. -/
@[simp] lemma hoCatTerminalEquiv_inverse [HasTerminal V] (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimit (Functor.empty.{0} V) L] :
    (hoCatTerminalEquiv.{w, w', v, v', u} L).inverse = hoCatTerminalInverse L := rfl

section BinaryProducts

attribute [local instance] instEnrichedCategoryProd
variable [HasBinaryProducts V]

/-- Comparison functor `(hoCat L).obj (prodVCat A B) ⥤ (hoCat L).obj A × (hoCat L).obj B`. -/
noncomputable def hoCatProdComparison (L : V ⥤ W) [L.LaxMonoidal]
    (A B : EnrichedCat.{w, v, u} V) :
    (hoCat L).obj (prodVCat A B) ⥤ (hoCat L).obj A × (hoCat L).obj B :=
  ((hoCat L).map (prodFst A B)).toFunctor.prod' ((hoCat L).map (prodSnd A B)).toFunctor

/-- Object action of `hoCatProdComparison L A B`. -/
@[simp, grind =] lemma hoCatProdComparison_obj (L : V ⥤ W) [L.LaxMonoidal]
    (A B : EnrichedCat.{w, v, u} V) (x : (hoCat L).obj (prodVCat A B)) :
    (hoCatProdComparison L A B).obj x =
      (hoCatObjOf L (hoCatObjTo L x).1, hoCatObjOf L (hoCatObjTo L x).2) := rfl

/-- Morphism action of `hoCatProdComparison L A B`. -/
@[simp, grind =] lemma hoCatProdComparison_map (L : V ⥤ W) [L.LaxMonoidal]
    (A B : EnrichedCat.{w, v, u} V) {x y : (hoCat L).obj (prodVCat A B)} (f : x ⟶ y) :
    (hoCatProdComparison L A B).map f =
      (((hoCat L).map (prodFst A B)).toFunctor.map f,
       ((hoCat L).map (prodSnd A B)).toFunctor.map f) := rfl

/-- When `L : V ⥤ W` preserves binary products, `hoCatProdComparison L A B` is fully faithful. -/
noncomputable def hoCatProdComparisonFullyFaithful (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V) :
    (hoCatProdComparison L A B).FullyFaithful where
  preimage {x y} fg :=
    let lim := isLimitOfHasBinaryProductOfPreservesLimit L
      ((hoCatObjTo L x).1 ⟶[V] (hoCatObjTo L y).1) ((hoCatObjTo L x).2 ⟶[V] (hoCatObjTo L y).2)
    (hoCatHomEquiv L x y).symm
      (lim.lift (BinaryFan.mk (hoCatHomEquiv L _ _ fg.1) (hoCatHomEquiv L _ _ fg.2)))
  map_preimage {x y} _ :=
    let lim := isLimitOfHasBinaryProductOfPreservesLimit L
      ((hoCatObjTo L x).1 ⟶[V] (hoCatObjTo L y).1) ((hoCatObjTo L x).2 ⟶[V] (hoCatObjTo L y).2)
    Prod.ext
      ((hoCatHomEquiv L _ _).injective ((hoCatHomEquiv_map L (prodFst A B) _).trans
        ((congrArg (· ≫ _) ((hoCatHomEquiv L x y).apply_symm_apply _)).trans
          (lim.fac _ ⟨WalkingPair.left⟩))))
      ((hoCatHomEquiv L _ _).injective ((hoCatHomEquiv_map L (prodSnd A B) _).trans
        ((congrArg (· ≫ _) ((hoCatHomEquiv L x y).apply_symm_apply _)).trans
          (lim.fac _ ⟨WalkingPair.right⟩))))
  preimage_map {x y} f :=
    let lim := isLimitOfHasBinaryProductOfPreservesLimit L
      ((hoCatObjTo L x).1 ⟶[V] (hoCatObjTo L y).1) ((hoCatObjTo L x).2 ⟶[V] (hoCatObjTo L y).2)
    (hoCatHomEquiv L x y).injective (((hoCatHomEquiv L x y).apply_symm_apply _).trans
      (lim.hom_ext fun
        | ⟨WalkingPair.left⟩ => (lim.fac (BinaryFan.mk _ _) ⟨WalkingPair.left⟩).trans
            (hoCatHomEquiv_map L (prodFst A B) f)
        | ⟨WalkingPair.right⟩ => (lim.fac (BinaryFan.mk _ _) ⟨WalkingPair.right⟩).trans
            (hoCatHomEquiv_map L (prodSnd A B) f)))

/-- Inverse functor `(hoCat L).obj A × (hoCat L).obj B ⥤ (hoCat L).obj (prodVCat A B)` when `L`
preserves binary products. -/
noncomputable def hoCatProdInverse (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V) :
    (hoCat L).obj A × (hoCat L).obj B ⥤ (hoCat L).obj (prodVCat A B) where
  obj x := hoCatObjOf L (A := prodVCat A B) (hoCatObjTo L x.1, hoCatObjTo L x.2)
  map fg := (hoCatProdComparisonFullyFaithful L A B).preimage fg
  map_id x := (hoCatProdComparisonFullyFaithful L A B).map_injective
    (((hoCatProdComparisonFullyFaithful L A B).map_preimage (𝟙 x)).trans
      ((hoCatProdComparison L A B).map_id
        (hoCatObjOf L (A := prodVCat A B) (hoCatObjTo L x.1, hoCatObjTo L x.2))).symm)
  map_comp f g := (hoCatProdComparisonFullyFaithful L A B).map_injective
    (((hoCatProdComparisonFullyFaithful L A B).map_preimage (f ≫ g)).trans
      ((((hoCatProdComparison L A B).map_comp
        ((hoCatProdComparisonFullyFaithful L A B).preimage f)
        ((hoCatProdComparisonFullyFaithful L A B).preimage g)).trans
        (congrArg₂ (· ≫ ·) ((hoCatProdComparisonFullyFaithful L A B).map_preimage f)
          ((hoCatProdComparisonFullyFaithful L A B).map_preimage g))).symm))

/-- Object action of `hoCatProdInverse L A B`. -/
@[simp, grind =] lemma hoCatProdInverse_obj (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V)
    (x : (hoCat L).obj A × (hoCat L).obj B) :
    (hoCatProdInverse L A B).obj x =
      hoCatObjOf L (A := prodVCat A B) (hoCatObjTo L x.1, hoCatObjTo L x.2) := rfl

/-- Morphism action of `hoCatProdInverse L A B`. -/
@[simp, grind =] lemma hoCatProdInverse_map (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V)
    {x y : (hoCat L).obj A × (hoCat L).obj B} (fg : x ⟶ y) :
    (hoCatProdInverse L A B).map fg = (hoCatProdComparisonFullyFaithful L A B).preimage
      (X := (hoCatProdInverse L A B).obj x) (Y := (hoCatProdInverse L A B).obj y) fg := rfl

/-- Explicit equivalence `(hoCat L).obj (prodVCat A B) ≌ (hoCat L).obj A × (hoCat L).obj B` when
`L` preserves binary products. -/
noncomputable def hoCatProdEquiv (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V) :
    (hoCat L).obj (prodVCat A B) ≌ (hoCat L).obj A × (hoCat L).obj B where
  functor := hoCatProdComparison L A B
  inverse := hoCatProdInverse L A B
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ (Category.comp_id f).trans
    (((Category.id_comp ((hoCatProdComparisonFullyFaithful L A B).preimage
      ((hoCatProdComparison L A B).map f))).trans
      ((hoCatProdComparisonFullyFaithful L A B).preimage_map f)).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun fg ↦
    (Category.comp_id ((hoCatProdComparison L A B).map ((hoCatProdInverse L A B).map fg))).trans
      (((hoCatProdComparisonFullyFaithful L A B).map_preimage fg).trans (Category.id_comp fg).symm)
  functor_unitIso_comp x :=
    (Category.comp_id ((hoCatProdComparison L A B).map (𝟙 x))).trans
      ((hoCatProdComparison L A B).map_id x)

/-- The forward functor of `hoCatProdEquiv L A B` is `hoCatProdComparison L A B`. -/
@[simp, grind =] lemma hoCatProdEquiv_functor (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V) :
    (hoCatProdEquiv L A B).functor = hoCatProdComparison L A B := rfl

/-- The inverse functor of `hoCatProdEquiv L A B` is `hoCatProdInverse L A B`. -/
@[simp] lemma hoCatProdEquiv_inverse (L : V ⥤ W) [L.LaxMonoidal]
    [PreservesLimitsOfShape (Discrete WalkingPair) L] (A B : EnrichedCat.{w, v, u} V) :
    (hoCatProdEquiv L A B).inverse = hoCatProdInverse L A B := rfl

end BinaryProducts

end CategoryTheory.EnrichedCat

end ChangeOfBase

section IsofibrationsAndEssSurj

universe w w' v v' u

namespace CategoryTheory.Cat

/-- A morphism `P : C ⟶ D` in `Cat` is an isofibration if every isomorphism `v : y' ⟶ P.obj x` in
`D` lifts to an object `x' : C`, an equality `hx' : P.obj x' = y'`, and an isomorphism `u : x' ⟶ x`
with `P.map u = eqToHom hx' ≫ v`. -/
def isIsofibration : MorphismProperty Cat.{w', u} :=
  fun C D P ↦ ∀ (x : C) {y' : D} (v : y' ⟶ P.toFunctor.obj x) [IsIso v],
    ∃ (x' : C) (hx' : P.toFunctor.obj x' = y') (u : x' ⟶ x),
      IsIso u ∧ P.toFunctor.map u = eqToHom hx' ≫ v

/-- Unfolding equation for `Cat.isIsofibration`. -/
lemma isIsofibration_def :
    isIsofibration.{w', u} = (fun C D P ↦ ∀ (x : C) {y' : D} (v : y' ⟶ P.toFunctor.obj x) [IsIso v],
      ∃ (x' : C) (hx' : P.toFunctor.obj x' = y') (u : x' ⟶ x),
        IsIso u ∧ P.toFunctor.map u = eqToHom hx' ≫ v : MorphismProperty Cat.{w', u}) := rfl

/-- Membership characterization for `Cat.isIsofibration`. -/
@[grind =] lemma isIsofibration_iff {C D : Cat.{w', u}} (P : C ⟶ D) :
    isIsofibration P ↔ ∀ (x : C) {y' : D} (v : y' ⟶ P.toFunctor.obj x) [IsIso v],
      ∃ (x' : C) (hx' : P.toFunctor.obj x' = y') (u : x' ⟶ x),
        IsIso u ∧ P.toFunctor.map u = eqToHom hx' ≫ v := Iff.rfl

/-- `Cat.isIsofibration` contains all identity morphisms. -/
instance instContainsIdentitiesIsIsofibration : isIsofibration.{w', u}.ContainsIdentities where
  id_mem _ _ y' v _ := ⟨y', rfl, v, inferInstance, (Category.id_comp v).symm⟩

/-- `Cat.isIsofibration` is closed under composition. -/
instance instIsMultiplicativeIsIsofibration : isIsofibration.{w', u}.IsMultiplicative where
  comp_mem {_ _ _} F G hF hG x _ v _ := by
    obtain ⟨y', hy', w, hw, hw_eq⟩ := hG (F.toFunctor.obj x) v
    obtain ⟨x', hx', u, hu, hu_eq⟩ := hF x w
    refine ⟨x', (congrArg G.toFunctor.obj hx').trans hy', u, hu, ?_⟩
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map]
    rw [hu_eq, Functor.map_comp, hw_eq, eqToHom_map, eqToHom_trans_assoc]

/-- `Cat.isIsofibration` is stable under retracts. -/
instance instIsStableUnderRetractsIsIsofibration :
    isIsofibration.{w', u}.IsStableUnderRetracts where
  of_retract {A B C D} {P Q} hR hQ x y' v _ := by
    let PF : A.α ⥤ B.α := P.toFunctor; let QF : C.α ⥤ D.α := Q.toFunctor
    let iL : A.α ⥤ C.α := hR.i.left.toFunctor; let rL : C.α ⥤ A.α := hR.r.left.toFunctor
    let iR : B.α ⥤ D.α := hR.i.right.toFunctor; let rR : D.α ⥤ B.α := hR.r.right.toFunctor
    have hi : iL ⋙ QF = PF ⋙ iR := congrArg Cat.Hom.toFunctor hR.i_w
    have hr : rL ⋙ PF = QF ⋙ rR := congrArg Cat.Hom.toFunctor hR.r_w
    have hL : iL ⋙ rL = 𝟭 A.α := congrArg Cat.Hom.toFunctor hR.retract_left
    have hR_id : iR ⋙ rR = 𝟭 B.α := congrArg Cat.Hom.toFunctor hR.retract_right
    let vD : iR.obj y' ⟶ QF.obj (iL.obj x) := iR.map v ≫ eqToHom (Functor.congr_obj hi.symm x)
    have : IsIso vD := inferInstance
    obtain ⟨c', hc', w, _, hw_eq⟩ := hQ (iL.obj x) vD
    refine ⟨rL.obj c',
      (Functor.congr_obj hr c').trans ((congrArg rR.obj hc').trans (Functor.congr_obj hR_id y')),
      rL.map w ≫ eqToHom (Functor.congr_obj hL x), inferInstance, ?_⟩
    have h₁ : PF.map (rL.map w) = eqToHom (Functor.congr_obj hr c') ≫ rR.map (QF.map w) ≫
        eqToHom (Functor.congr_obj hr (iL.obj x)).symm := Functor.congr_hom hr w
    have h₂ : rR.map (iR.map v) = eqToHom (Functor.congr_obj hR_id y') ≫ v ≫
        eqToHom (Functor.congr_obj hR_id (PF.obj x)).symm := Functor.congr_hom hR_id v
    rw [Functor.map_comp, h₁, hw_eq, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map, eqToHom_map, h₂]
    simp

/-- The morphism property on `Cat` consisting of essentially surjective functors. -/
def isEssSurj : MorphismProperty Cat.{w', u} := fun _ _ P ↦ P.toFunctor.EssSurj

/-- Unfolding equation for `Cat.isEssSurj`. -/
lemma isEssSurj_def :
    isEssSurj.{w', u} = (fun _ _ P ↦ P.toFunctor.EssSurj : MorphismProperty Cat.{w', u}) := rfl

/-- Membership characterization for `Cat.isEssSurj`. -/
@[simp, grind =] lemma isEssSurj_iff {C D : Cat.{w', u}} (P : C ⟶ D) :
    isEssSurj P ↔ P.toFunctor.EssSurj := Iff.rfl

/-- `Cat.isEssSurj` contains all identity morphisms. -/
instance instContainsIdentitiesIsEssSurj : isEssSurj.{w', u}.ContainsIdentities where
  id_mem _ := ⟨fun Y ↦ ⟨Y, ⟨Iso.refl Y⟩⟩⟩

/-- `Cat.isEssSurj` is closed under composition. -/
instance instIsMultiplicativeIsEssSurj : isEssSurj.{w', u}.IsMultiplicative where
  comp_mem {_ _ _} F G hF hG :=
    have : F.toFunctor.EssSurj := hF; have : G.toFunctor.EssSurj := hG
    ⟨fun z ↦
      let y := G.toFunctor.objPreimage z
      ⟨F.toFunctor.objPreimage y,
        ⟨G.toFunctor.mapIso (F.toFunctor.objObjPreimageIso y) ≪≫ G.toFunctor.objObjPreimageIso z⟩⟩⟩

/-- `Cat.isEssSurj` is stable under retracts. -/
instance instIsStableUnderRetractsIsEssSurj : isEssSurj.{w', u}.IsStableUnderRetracts where
  of_retract {_ _ _ _} {f g} hR hg := ⟨fun y ↦ by
    have : g.toFunctor.EssSurj := hg
    let x₀ := g.toFunctor.objPreimage (hR.i.right.toFunctor.obj y)
    have hcomm : (g ≫ hR.r.right).toFunctor.obj x₀ = (hR.r.left ≫ f).toFunctor.obj x₀ := by
      rw [← hR.r_w]
    have hret : (hR.i.right ≫ hR.r.right).toFunctor.obj y = y := by rw [hR.retract_right]; rfl
    exact ⟨hR.r.left.toFunctor.obj x₀,
      ⟨eqToIso hcomm.symm ≪≫ hR.r.right.toFunctor.mapIso (g.toFunctor.objObjPreimageIso _) ≪≫
        eqToIso hret⟩⟩⟩

/-- Right cancellation for `Cat.isEssSurj`: if `F ≫ G` is essentially surjective, so is `G`. -/
theorem isEssSurj_of_precomp {A B C : Cat.{w', u}} (F : A ⟶ B) (G : B ⟶ C)
    (hFG : isEssSurj (F ≫ G)) : isEssSurj G :=
  have : (F.toFunctor ⋙ G.toFunctor).EssSurj := hFG
  ⟨fun z ↦ ⟨F.toFunctor.obj ((F.toFunctor ⋙ G.toFunctor).objPreimage z),
    ⟨(F.toFunctor ⋙ G.toFunctor).objObjPreimageIso z⟩⟩⟩

/-- Left cancellation for `Cat.isEssSurj` along a fully faithful functor `G`. -/
theorem isEssSurj_of_postcomp_of_fullyFaithful {A B C : Cat.{w', u}} (F : A ⟶ B) (G : B ⟶ C)
    (ffG : G.toFunctor.FullyFaithful) (hFG : isEssSurj (F ≫ G)) : isEssSurj F :=
  have : (F.toFunctor ⋙ G.toFunctor).EssSurj := hFG
  ⟨fun y ↦ ⟨(F.toFunctor ⋙ G.toFunctor).objPreimage (G.toFunctor.obj y),
    ⟨ffG.preimageIso ((F.toFunctor ⋙ G.toFunctor).objObjPreimageIso (G.toFunctor.obj y))⟩⟩⟩

end CategoryTheory.Cat

namespace CategoryTheory.EnrichedCat

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
variable (L : V ⥤ W) [L.LaxMonoidal]

/-- `V`-functors whose image under `hoCat L` is essentially surjective. -/
def isHoEssSurj : MorphismProperty (EnrichedCat.{w, v, u} V) :=
  Cat.isEssSurj.inverseImage (hoCat L)

/-- Unfolding equation for `isHoEssSurj L`. -/
lemma isHoEssSurj_def :
    isHoEssSurj.{w, w', v, v', u} L = Cat.isEssSurj.inverseImage (hoCat L) := rfl

/-- Membership characterization for `isHoEssSurj L`. -/
@[simp, grind =] lemma isHoEssSurj_iff {A B : EnrichedCat.{w, v, u} V} (f : A ⟶ B) :
    isHoEssSurj L f ↔ ((hoCat L).map f).toFunctor.EssSurj := Iff.rfl

/-- `isHoEssSurj L` contains identities. -/
instance instContainsIdentitiesIsHoEssSurj :
    (isHoEssSurj.{w, w', v, v', u} L).ContainsIdentities :=
  inferInstanceAs (Cat.isEssSurj.inverseImage (hoCat L)).ContainsIdentities

/-- `isHoEssSurj L` is closed under composition. -/
instance instIsMultiplicativeIsHoEssSurj :
    (isHoEssSurj.{w, w', v, v', u} L).IsMultiplicative :=
  inferInstanceAs (Cat.isEssSurj.inverseImage (hoCat L)).IsMultiplicative

/-- `isHoEssSurj L` is stable under retracts. -/
instance instIsStableUnderRetractsIsHoEssSurj :
    (isHoEssSurj.{w, w', v, v', u} L).IsStableUnderRetracts :=
  inferInstanceAs (Cat.isEssSurj.inverseImage (hoCat L)).IsStableUnderRetracts

/-- Right cancellation for `isHoEssSurj L`: if `f ≫ g` is in `isHoEssSurj L`, so is `g`. -/
theorem isHoEssSurj_of_precomp {A B C : EnrichedCat.{w, v, u} V} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : isHoEssSurj L (f ≫ g)) : isHoEssSurj L g :=
  Cat.isEssSurj_of_precomp ((hoCat L).map f) ((hoCat L).map g)
    (by rw [← (hoCat L).map_comp]; exact hfg)

/-- Every `V`-functor surjective on objects belongs to `isHoEssSurj L`. -/
theorem isHoEssSurj_of_surjectiveOnObj {A B : EnrichedCat.{w, v, u} V} {f : A ⟶ B}
    (hf : surjectiveOnObj f) : isHoEssSurj L f :=
  ⟨fun y ↦ let ⟨x, hx⟩ := hf (hoCatObjTo L y)
    ⟨hoCatObjOf L x, ⟨eqToIso ((hoCatObj_eq_iff L _ _).mpr hx)⟩⟩⟩

/-- `V`-functors whose image under `hoCat L` is an isofibration in `Cat`. -/
def isHoIsofibration : MorphismProperty (EnrichedCat.{w, v, u} V) :=
  Cat.isIsofibration.inverseImage (hoCat L)

/-- Unfolding equation for `isHoIsofibration L`. -/
lemma isHoIsofibration_def :
    isHoIsofibration.{w, w', v, v', u} L = Cat.isIsofibration.inverseImage (hoCat L) := rfl

/-- Membership characterization for `isHoIsofibration L`. -/
@[grind =] lemma isHoIsofibration_iff {A B : EnrichedCat.{w, v, u} V} (f : A ⟶ B) :
    isHoIsofibration L f ↔ ∀ (x : (hoCat L).obj A) {y' : (hoCat L).obj B}
      (v : y' ⟶ ((hoCat L).map f).toFunctor.obj x) [IsIso v],
      ∃ (x' : (hoCat L).obj A) (hx' : ((hoCat L).map f).toFunctor.obj x' = y') (u : x' ⟶ x),
        IsIso u ∧ ((hoCat L).map f).toFunctor.map u = eqToHom hx' ≫ v := Iff.rfl

/-- `isHoIsofibration L` contains identities. -/
instance instContainsIdentitiesIsHoIsofibration :
    (isHoIsofibration.{w, w', v, v', u} L).ContainsIdentities :=
  inferInstanceAs (Cat.isIsofibration.inverseImage (hoCat L)).ContainsIdentities

/-- `isHoIsofibration L` is closed under composition. -/
instance instIsMultiplicativeIsHoIsofibration :
    (isHoIsofibration.{w, w', v, v', u} L).IsMultiplicative :=
  inferInstanceAs (Cat.isIsofibration.inverseImage (hoCat L)).IsMultiplicative

/-- `isHoIsofibration L` is stable under retracts. -/
instance instIsStableUnderRetractsIsHoIsofibration :
    (isHoIsofibration.{w, w', v, v', u} L).IsStableUnderRetracts :=
  inferInstanceAs (Cat.isIsofibration.inverseImage (hoCat L)).IsStableUnderRetracts

/-- Isomorphism invariance in `(hoCat L).obj B` for `P.inverseImage L (g.map b₁ b₂)`. -/
theorem map_mem_inverseImage_iff_of_iso (P : MorphismProperty W) [P.RespectsIso]
    {B C : EnrichedCat.{w, v, u} V} (g : B ⟶ C) {b₁ b₁' b₂ b₂' : (hoCat L).obj B}
    (e₁ : b₁ ≅ b₁') (e₂ : b₂ ≅ b₂') :
    P.inverseImage L (g.map (hoCatObjTo L b₁) (hoCatObjTo L b₂)) ↔
      P.inverseImage L (g.map (hoCatObjTo L b₁') (hoCatObjTo L b₂')) :=
  (EnrichedFunctor.transport L g).map_mem_iff_of_iso P e₁ e₂

/-- When `L` preserves `⊤_ V`, `terminalVCatTo A` belongs to `isHoIsofibration L`. -/
theorem isHoIsofibration_terminalVCatTo [HasTerminal V] [PreservesLimit (Functor.empty.{0} V) L]
    (A : EnrichedCat.{w, v, u} V) : isHoIsofibration L (terminalVCatTo A) := fun x _ _ _ ↦
  ⟨x, rfl, 𝟙 x, inferInstance,
    (hoCatHomEquiv L _ _).injective ((isLimitOfHasTerminalOfPreservesLimit L).hom_ext _ _)⟩

/-- `initialVCatFrom (terminalVCat V)` does not belong to `isHoEssSurj L`. -/
theorem not_isHoEssSurj_initialVCatFrom [HasTerminal V] :
    ¬ isHoEssSurj L (initialVCatFrom (terminalVCat.{w, v, u} V)) := fun h ↦ by
  have : ((hoCat L).map (initialVCatFrom (terminalVCat.{w, v, u} V))).toFunctor.EssSurj := h
  exact nomatch (hoCatObjTo L (A := initialVCat V)
    (((hoCat L).map (initialVCatFrom (terminalVCat.{w, v, u} V))).toFunctor.objPreimage
      (hoCatObjOf L TerminalVCatObj.mk)))

section ChaoticWitness

attribute [local instance] instEnrichedCategoryChaoticInt

/-- `terminalToChaoticInt` does not belong to `isHoIsofibration L`. -/
theorem not_isHoIsofibration_terminalToChaoticInt [HasTerminal V] :
    ¬ isHoIsofibration L (terminalToChaoticInt.{w, v, u} (V := V)) := by
  intro hIso
  let x : (hoCat L).obj (terminalVCat.{w, v, u} V) := hoCatObjOf L TerminalVCatObj.mk
  let z : (hoCat L).obj (chaoticIntObj.{w, v, u} (V := V)) :=
    ((hoCat L).map terminalToChaoticInt).toFunctor.obj x
  let y' : (hoCat L).obj (chaoticIntObj.{w, v, u} (V := V)) := hoCatObjOf L (ULift.up (1 : ℤ))
  let φ : 𝟙_ W ⟶ L.obj (⊤_ V) := Functor.LaxMonoidal.ε L ≫ L.map (terminal.from (𝟙_ V))
  have hcomp (a b : (hoCat L).obj (chaoticIntObj.{w, v, u} (V := V))) :
      (hoCatHomEquiv L a b).symm φ ≫ (hoCatHomEquiv L b a).symm φ = 𝟙 a :=
    (hoCatHomEquiv L a a).injective ((hoCatHomEquiv_comp L _ _).trans
      ((congrArg (fun t ↦ (λ_ (𝟙_ W)).inv ≫ t ≫ _) (congrArg₂ (· ⊗ₘ ·)
        (((hoCatHomEquiv L a b).apply_symm_apply φ).trans (hoCatHomEquiv_id L a).symm)
        (((hoCatHomEquiv L b a).apply_symm_apply φ).trans (hoCatHomEquiv_id L a).symm))).trans
        ((hoCatHomEquiv_comp L (𝟙 a) (𝟙 a)).symm.trans
          (congrArg (hoCatHomEquiv L a a) (Category.id_comp (𝟙 a))))))
  let v : y' ⟶ z := (hoCatHomEquiv L y' z).symm φ
  have : IsIso v := ⟨⟨(hoCatHomEquiv L z y').symm φ, hcomp y' z, hcomp z y'⟩⟩
  obtain ⟨_, hx', _, _, _⟩ := hIso x v
  exact Int.zero_ne_one (ULift.up.inj ((hoCatObj_eq_iff L _ _).mp hx'))

end ChaoticWitness

end CategoryTheory.EnrichedCat

end IsofibrationsAndEssSurj

section PullbackBaseChange

universe w w' v v' u

namespace CategoryTheory.EnrichedCat

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {W : Type v'} [Category.{w'} W] [MonoidalCategory W]
variable (L : V ⥤ W) [L.LaxMonoidal] [HasPullbacks V]

/-- Compatibility of `((hoCat L).map f).toFunctor.map m₁` and `((hoCat L).map g).toFunctor.map m₂`
in `(hoCat L).obj C` implies the pullback cone condition in `W`. -/
theorem pullbackHom_comm_of_hoCatMap {A B C : EnrichedCat.{w, v, u} V} (f : A ⟶ C) (g : B ⟶ C)
    (x y : (hoCat L).obj (pullbackVCat f g))
    (m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y)
    (m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y)
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂) :
    hoCatHomEquiv L _ _ m₁ ≫ L.map (f.map (hoCatObjTo L x).fst (hoCatObjTo L y).fst) =
      hoCatHomEquiv L _ _ m₂ ≫ L.map (g.map (hoCatObjTo L x).snd (hoCatObjTo L y).snd ≫
        eqToHom (pullbackHomEq (hoCatObjTo L x) (hoCatObjTo L y))) := by
  have heq : ∀ {c₁ c₂ d₁ d₂ : C.α} (hx : c₁ = c₂) (hy : d₁ = d₂)
      {u₁ : hoCatObjOf L (A := C) c₁ ⟶ hoCatObjOf L (A := C) d₁}
      {u₂ : hoCatObjOf L (A := C) c₂ ⟶ hoCatObjOf L (A := C) d₂},
      u₁ ≫ eqToHom (congrArg (hoCatObjOf L (A := C)) hy) =
        eqToHom (congrArg (hoCatObjOf L (A := C)) hx) ≫ u₂ →
      hoCatHomEquiv L _ _ u₁ = hoCatHomEquiv L _ _ u₂ ≫
        L.map (eqToHom (congrArg₂ (fun a b : C.α ↦ (a ⟶[V] b)) hx.symm hy.symm)) := by
    rintro _ _ _ _ rfl rfl u₁ u₂ hu
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, L.map_id] at hu ⊢
    exact hu
  exact (hoCatHomEquiv_map L f m₁).symm.trans
    ((heq (hoCatObjTo L x).eq (hoCatObjTo L y).eq h).trans
      ((congrArg (· ≫ _) (hoCatHomEquiv_map L g m₂)).trans
        ((Category.assoc _ _ _).trans (congrArg _ (L.map_comp _ _).symm))))

variable [PreservesLimitsOfShape WalkingCospan L]

/-- Morphisms in `(hoCat L).obj (pullbackVCat f g)` are determined by their two projections. -/
theorem hoCatPullback_hom_ext {A B C : EnrichedCat.{w, v, u} V} {f : A ⟶ C} {g : B ⟶ C}
    {x y : (hoCat L).obj (pullbackVCat f g)} {m₁ m₂ : x ⟶ y}
    (h₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.map m₁ =
      ((hoCat L).map (pullbackFst f g)).toFunctor.map m₂)
    (h₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.map m₁ =
      ((hoCat L).map (pullbackSnd f g)).toFunctor.map m₂) : m₁ = m₂ := by
  let x₀ : PullbackVCatObj f g := hoCatObjTo L x
  let y₀ : PullbackVCatObj f g := hoCatObjTo L y
  let lim := isLimitOfHasPullbackOfPreservesLimit L
    (f.map x₀.fst y₀.fst) (g.map x₀.snd y₀.snd ≫ eqToHom (pullbackHomEq x₀ y₀))
  exact (hoCatHomEquiv L x y).injective (PullbackCone.IsLimit.hom_ext lim
    ((hoCatHomEquiv_map L (pullbackFst f g) m₁).symm.trans
      ((congrArg (hoCatHomEquiv L _ _) h₁).trans (hoCatHomEquiv_map L (pullbackFst f g) m₂)))
    ((hoCatHomEquiv_map L (pullbackSnd f g) m₁).symm.trans
      ((congrArg (hoCatHomEquiv L _ _) h₂).trans (hoCatHomEquiv_map L (pullbackSnd f g) m₂))))

/-- Lift a compatible pair `(m₁, m₂)` to `x ⟶ y` in `(hoCat L).obj (pullbackVCat f g)`. -/
noncomputable def hoCatPullbackHomLift {A B C : EnrichedCat.{w, v, u} V} (f : A ⟶ C) (g : B ⟶ C)
    (x y : (hoCat L).obj (pullbackVCat f g))
    (m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y)
    (m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y)
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂) : x ⟶ y :=
  let x₀ : PullbackVCatObj f g := hoCatObjTo L x
  let y₀ : PullbackVCatObj f g := hoCatObjTo L y
  let lim := isLimitOfHasPullbackOfPreservesLimit L
    (f.map x₀.fst y₀.fst) (g.map x₀.snd y₀.snd ≫ eqToHom (pullbackHomEq x₀ y₀))
  (hoCatHomEquiv L x y).symm (PullbackCone.IsLimit.lift lim
    (hoCatHomEquiv L _ _ m₁) (hoCatHomEquiv L _ _ m₂)
    (pullbackHom_comm_of_hoCatMap L f g x y m₁ m₂ h))

/-- First projection of `hoCatPullbackHomLift`. -/
@[simp, grind =] lemma hoCatPullbackHomLift_fst {A B C : EnrichedCat.{w, v, u} V}
    (f : A ⟶ C) (g : B ⟶ C) (x y : (hoCat L).obj (pullbackVCat f g))
    (m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y)
    (m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y)
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂) :
    ((hoCat L).map (pullbackFst f g)).toFunctor.map (hoCatPullbackHomLift L f g x y m₁ m₂ h) = m₁ :=
  (hoCatHomEquiv L _ _).injective ((hoCatHomEquiv_map L (pullbackFst f g) _).trans
    ((congrArg (· ≫ _) ((hoCatHomEquiv L x y).apply_symm_apply _)).trans
      (PullbackCone.IsLimit.lift_fst _ _ _ _)))

/-- Second projection of `hoCatPullbackHomLift`. -/
@[simp, grind =] lemma hoCatPullbackHomLift_snd {A B C : EnrichedCat.{w, v, u} V}
    (f : A ⟶ C) (g : B ⟶ C) (x y : (hoCat L).obj (pullbackVCat f g))
    (m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y)
    (m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y)
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂) :
    ((hoCat L).map (pullbackSnd f g)).toFunctor.map (hoCatPullbackHomLift L f g x y m₁ m₂ h) = m₂ :=
  (hoCatHomEquiv L _ _).injective ((hoCatHomEquiv_map L (pullbackSnd f g) _).trans
    ((congrArg (· ≫ _) ((hoCatHomEquiv L x y).apply_symm_apply _)).trans
      (PullbackCone.IsLimit.lift_snd _ _ _ _)))

private lemma hoCatPullbackHomLift_comp_eq_id {A B C : EnrichedCat.{w, v, u} V}
    {f : A ⟶ C} {g : B ⟶ C} {x y : (hoCat L).obj (pullbackVCat f g)}
    {m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y}
    {m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y}
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂)
    {n₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj y ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj x}
    {n₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x}
    (h' : ((hoCat L).map f).toFunctor.map n₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq) ≫
        ((hoCat L).map g).toFunctor.map n₂)
    (h₁ : m₁ ≫ n₁ = 𝟙 _) (h₂ : m₂ ≫ n₂ = 𝟙 _) :
    hoCatPullbackHomLift L f g x y m₁ m₂ h ≫ hoCatPullbackHomLift L f g y x n₁ n₂ h' = 𝟙 x :=
  hoCatPullback_hom_ext L
    ((((hoCat L).map (pullbackFst f g)).toFunctor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hoCatPullbackHomLift_fst L f g x y m₁ m₂ h)
        (hoCatPullbackHomLift_fst L f g y x n₁ n₂ h')).trans
        (h₁.trans (((hoCat L).map (pullbackFst f g)).toFunctor.map_id x).symm)))
    ((((hoCat L).map (pullbackSnd f g)).toFunctor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hoCatPullbackHomLift_snd L f g x y m₁ m₂ h)
        (hoCatPullbackHomLift_snd L f g y x n₁ n₂ h')).trans
        (h₂.trans (((hoCat L).map (pullbackSnd f g)).toFunctor.map_id x).symm)))

/-- `hoCatPullbackHomLift` lifts pairs of isomorphisms to an isomorphism in
`(hoCat L).obj (pullbackVCat f g)`. -/
theorem isIso_hoCatPullbackHomLift {A B C : EnrichedCat.{w, v, u} V} (f : A ⟶ C) (g : B ⟶ C)
    (x y : (hoCat L).obj (pullbackVCat f g))
    (m₁ : ((hoCat L).map (pullbackFst f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackFst f g)).toFunctor.obj y) [hm₁ : IsIso m₁]
    (m₂ : ((hoCat L).map (pullbackSnd f g)).toFunctor.obj x ⟶
      ((hoCat L).map (pullbackSnd f g)).toFunctor.obj y) [hm₂ : IsIso m₂]
    (h : ((hoCat L).map f).toFunctor.map m₁ ≫ eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq)
      = eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) ≫
        ((hoCat L).map g).toFunctor.map m₂) :
    IsIso (hoCatPullbackHomLift L f g x y m₁ m₂ h) := by
  let e₁ := @asIso _ _ _ _ m₁ hm₁; let e₂ := @asIso _ _ _ _ m₂ hm₂
  let fe₁ := ((hoCat L).map f).toFunctor.mapIso e₁
  let ge₂ := ((hoCat L).map g).toFunctor.mapIso e₂
  have h_inv : ((hoCat L).map f).toFunctor.map e₁.inv ≫
      eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L x).eq) =
    eqToHom (congrArg (hoCatObjOf L) (hoCatObjTo L y).eq) ≫
      ((hoCat L).map g).toFunctor.map e₂.inv :=
    fe₁.inv_comp_eq.2 ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ge₂.inv) h).trans ((Category.assoc _ _ _).trans
        ((congrArg _ ge₂.hom_inv_id).trans (Category.comp_id _))))).symm
  exact ⟨⟨hoCatPullbackHomLift L f g y x e₁.inv e₂.inv h_inv,
    hoCatPullbackHomLift_comp_eq_id L h h_inv e₁.hom_inv_id e₂.hom_inv_id,
    hoCatPullbackHomLift_comp_eq_id L h_inv h e₁.inv_hom_id e₂.inv_hom_id⟩⟩

/-- When `L` preserves pullbacks, `pullbackFst f g` is in `isHoIsofibration L` whenever `g` is. -/
theorem isHoIsofibration_pullbackFst {A B C : EnrichedCat.{w, v, u} V} (f : A ⟶ C) (g : B ⟶ C)
    (hg : isHoIsofibration L g) : isHoIsofibration L (pullbackFst f g) := by
  intro x a' uA huA
  let x₀ : PullbackVCatObj f g := hoCatObjTo L x
  let vC : ((hoCat L).map f).toFunctor.obj a' ⟶
      ((hoCat L).map g).toFunctor.obj (hoCatObjOf L x₀.snd) :=
    ((hoCat L).map f).toFunctor.map uA ≫ eqToHom (congrArg (hoCatObjOf L) x₀.eq)
  have : IsIso vC := @IsIso.comp_isIso _ _ _ _ _ _ _
    (((hoCat L).map f).toFunctor.mapIso (@asIso _ _ _ _ uA huA)).isIso_hom inferInstance
  obtain ⟨b', hb', uB, huB, huB_eq⟩ := hg (hoCatObjOf L x₀.snd) vC
  have hab' : f.obj (hoCatObjTo L a') = g.obj (hoCatObjTo L b') :=
    ((hoCatObj_eq_iff L _ _).mp hb').symm
  let x'₀ : PullbackVCatObj f g := ⟨hoCatObjTo L a', hoCatObjTo L b', hab'⟩
  let x' : (hoCat L).obj (pullbackVCat f g) := hoCatObjOf L x'₀
  have hcomm : ((hoCat L).map f).toFunctor.map uA ≫ eqToHom (congrArg (hoCatObjOf L) x₀.eq) =
      eqToHom (congrArg (hoCatObjOf L) x'₀.eq) ≫ ((hoCat L).map g).toFunctor.map uB :=
    (((Category.id_comp vC).symm.trans
      (congrArg (· ≫ vC) (eqToHom_trans (congrArg (hoCatObjOf L) x'₀.eq) hb').symm)).trans
      (Category.assoc _ _ _)).trans (congrArg _ huB_eq.symm)
  exact ⟨x', rfl, hoCatPullbackHomLift L f g x' x uA uB hcomm,
    @isIso_hoCatPullbackHomLift _ _ _ _ _ _ L _ _ _ _ _ _ f g x' x uA huA uB huB hcomm,
    (hoCatPullbackHomLift_fst L f g x' x uA uB hcomm).trans (Category.id_comp uA).symm⟩

/-- When `L : V ⥤ W` preserves pullbacks, `isHoIsofibration L` is stable under base change in
`EnrichedCat V`. -/
instance instIsStableUnderBaseChangeIsHoIsofibration :
    (isHoIsofibration.{w, w', v, v', u} L).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
    (fun f g _ hg ↦ ⟨pullbackVCat f g, pullbackFst f g, pullbackSnd f g,
      pullbackIsPullback f g, isHoIsofibration_pullbackFst L f g hg⟩)

end CategoryTheory.EnrichedCat

end PullbackBaseChange
