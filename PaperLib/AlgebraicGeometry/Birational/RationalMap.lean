module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.Birational.Composition

/-!
# Birational Rational Maps and Birational Automorphism Groups

This module develops the theory of birational rational maps (`Scheme.RationalMap.IsBirational`),
their birational inverses (`Scheme.RationalMap.inv`), and the birational automorphism group
(`Scheme.BirationalAut`) of an irreducible scheme on top of Mathlib's `Scheme.PartialIso`,
`Scheme.RationalMap`, and `Scheme.RationalMap.comp`.

We introduce `RationalMap.IsBirational`, `RationalMap.partialIso`, `RationalMap.inv`, and
`BirationalAut`, prove dominance and composition closure alongside compatibility with
`Scheme.PartialIso`, establish unconditional representative-independence of symmetric rational maps
(`PartialIso.toRationalMap_symm`), inverse uniqueness on irreducible schemes, relative
`S`-compatibility (`PartialIso.isOver_of_toRationalMap_isOver`, `RationalMap.isOver_inv`), and the
group structure on `X.BirationalAut` with `BirationalAut.ofAut : Aut X →* X.BirationalAut`. On
$\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$ we construct the Cremona reciprocal
involution `X ↦ X⁻¹` of exact order `2` outside the range of `BirationalAut.ofAut`, together with
non-dominant and dominant non-birational rational self-maps.

## Main declarations

* `AlgebraicGeometry.Scheme.RationalMap.IsBirational`, `RationalMap.partialIso`,
  `RationalMap.inv`, `AlgebraicGeometry.Scheme.BirationalAut`.
* `PartialIso.isBirational_toRationalMap`, `RationalMap.IsBirational.isDominant`,
  `birational_iff_exists_isBirational`, `birationalOver_iff_exists_isBirational_isOver`,
  `IsBirational.toRationalMap_partialIso`, `Hom.isBirational_toRationalMap_of_isBirational`,
  `Hom.isBirational_toRationalMap_of_isIso`,
  `Hom.isBirational_toRationalMap_of_isOpenImmersion_of_isDominant`,
  `PartialIso.toRationalMap_trans`, `RationalMap.IsBirational.comp`.
* `PartialIso.toRationalMap_symm`, `RationalMap.comp_inv`, `RationalMap.inv_comp`,
  `RationalMap.eq_inv_iff`, `RationalMap.existsUnique_comp_eq_id`,
  `RationalMap.eq_inv_iff_comp_eq_id`, `RationalMap.existsUnique_isDominant_comp_eq_id`,
  `RationalMap.inv_id`, `RationalMap.inv_inv`, `RationalMap.inv_comp_eq`,
  `PartialIso.isOver_of_toRationalMap_isOver`, `RationalMap.isOver_inv`,
  `RationalMap.isOver_inv_iff`, `BirationalAut.instGroup`, `BirationalAut.ofAut`,
  `BirationalAut.ofAut_injective`.
* `PartialIso.cremonaInvolution`, `BirationalAut.cremonaInvolution`,
  `BirationalAut.orderOf_cremonaInvolution`, `BirationalAut.cremonaInvolution_notMem_range_ofAut`,
  `BirationalAut.instNontrivialSpecRatPolynomial`, `RationalMap.exists_not_isBirational`,
  `RationalMap.exists_isDominant_not_isBirational`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Polynomial

namespace AlgebraicGeometry.Scheme

/-! ### Definitions of birational rational maps and birational automorphisms -/

section Defs

variable {X Y : Scheme.{u}}

/-- A rational map `f : X ⤏ Y` between schemes is *birational* if it is represented by a partial
isomorphism between dense open subschemes of `X` and `Y`. -/
protected class RationalMap.IsBirational (f : X ⤏ Y) : Prop where
  /-- A birational rational map admits a representing partial isomorphism. -/
  exists_partialIso : ∃ e : X.PartialIso Y, e.toRationalMap = f

/-- A rational map `f : X ⤏ Y` is birational if and only if it is represented by some partial
isomorphism `e : X.PartialIso Y`. -/
theorem RationalMap.isBirational_iff (f : X ⤏ Y) :
    f.IsBirational ↔ ∃ e : X.PartialIso Y, e.toRationalMap = f :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A chosen partial isomorphism `X.PartialIso Y` representing a birational rational map
`f : X ⤏ Y`. -/
noncomputable def RationalMap.partialIso (f : X ⤏ Y) [f.IsBirational] : X.PartialIso Y :=
  (IsBirational.exists_partialIso (f := f)).choose

/-- The chosen partial isomorphism `f.partialIso` represents `f` as a rational map. -/
@[simp, grind =] theorem RationalMap.toRationalMap_partialIso (f : X ⤏ Y) [f.IsBirational] :
    f.partialIso.toRationalMap = f :=
  (IsBirational.exists_partialIso (f := f)).choose_spec

/-- The birational inverse `Y ⤏ X` of a birational rational map `f : X ⤏ Y`, defined as the
rational map associated with the inverse of a representing partial isomorphism. -/
noncomputable def RationalMap.inv (f : X ⤏ Y) [f.IsBirational] : Y ⤏ X :=
  f.partialIso.symm.toRationalMap

/-- Definitional expansion of `RationalMap.inv` via `RationalMap.partialIso`. -/
theorem RationalMap.inv_def (f : X ⤏ Y) [f.IsBirational] :
    f.inv = f.partialIso.symm.toRationalMap := (rfl)

/-- Congruence for `RationalMap.inv` across equality of birational rational maps. -/
theorem RationalMap.inv_congr {f₁ f₂ : X ⤏ Y} [f₁.IsBirational] [f₂.IsBirational]
    (h : f₁ = f₂) : f₁.inv = f₂.inv := by subst h; rfl

/-- The type of birational self-maps (birational automorphisms) of a scheme `X`. When `X` is
irreducible, `X.BirationalAut` carries a canonical `Group` structure with multiplication
`(f * g : X ⤏ X) = g.comp f` compatible with `CategoryTheory.Aut X`. -/
@[expose]
def BirationalAut (X : Scheme.{u}) : Type u := { f : X ⤏ X // f.IsBirational }

namespace BirationalAut

/-- Coercion from a birational automorphism of `X` to its underlying rational map `X ⤏ X`. -/
instance instCoeOut (X : Scheme.{u}) : CoeOut X.BirationalAut (X ⤏ X) where coe f := f.1

/-- The underlying rational map of any element of `X.BirationalAut` is birational. -/
instance isBirational (f : X.BirationalAut) : (f : X ⤏ X).IsBirational := f.2

/-- Two birational automorphisms of `X` are equal if and only if their underlying rational maps
are equal. -/
theorem ext_iff {f g : X.BirationalAut} : f = g ↔ (f : X ⤏ X) = (g : X ⤏ X) := Subtype.ext_iff

/-- Extensionality for birational automorphisms via their underlying rational maps. -/
@[ext]
theorem ext {f g : X.BirationalAut} (h : (f : X ⤏ X) = (g : X ⤏ X)) : f = g := Subtype.ext h

/-- Coercing a birational automorphism constructed from a birational rational map `f : X ⤏ X`
recovers `f`. -/
@[simp]
theorem coe_mk (f : X ⤏ X) (hf : f.IsBirational) : ((⟨f, hf⟩ : X.BirationalAut) : X ⤏ X) = f := rfl

/-- Reconstructing a birational automorphism from its coerced rational map and birationality
proof recovers the original automorphism. -/
@[simp, grind =]
theorem mk_coe (f : X.BirationalAut) : (⟨(f : X ⤏ X), f.isBirational⟩ : X.BirationalAut) = f := rfl

end BirationalAut

end Defs

/-! ### Partial isomorphism compatibility and closure properties -/

section Closure

variable {X Y Z : Scheme.{u}}

/-- Congruence in both arguments of `RationalMap.comp`. -/
theorem RationalMap.comp_congr [PreirreducibleSpace X] [Nonempty Y]
    {f₁ f₂ : X ⤏ Y} [f₁.IsDominant] [f₂.IsDominant] (hf : f₁ = f₂)
    {g₁ g₂ : Y ⤏ Z} (hg : g₁ = g₂) : f₁.comp g₁ = f₂.comp g₂ := by subst hf hg; rfl

/-- Congruence in the left argument of `RationalMap.comp`. -/
theorem RationalMap.comp_congr_left [PreirreducibleSpace X] [Nonempty Y]
    {f₁ f₂ : X ⤏ Y} [f₁.IsDominant] [f₂.IsDominant] (h : f₁ = f₂) (g : Y ⤏ Z) :
    f₁.comp g = f₂.comp g := comp_congr h rfl

namespace PartialIso

/-- The underlying partial map morphism of any partial isomorphism is dominant, since it factors
as an isomorphism followed by the inclusion of a dense open subscheme. -/
instance isDominant_toPartialMap_hom (e : X.PartialIso Y) : IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

/-- Every partial isomorphism `e : X.PartialIso Y` induces a birational rational map `X ⤏ Y`. -/
instance isBirational_toRationalMap (e : X.PartialIso Y) : e.toRationalMap.IsBirational :=
  ⟨⟨e, rfl⟩⟩

/-- Every partial isomorphism induces a dominant rational map. -/
instance isDominant_toRationalMap (e : X.PartialIso Y) : e.toRationalMap.IsDominant :=
  inferInstanceAs (PartialMap.toRationalMap e.toPartialMap).IsDominant

/-- Taking the inverse of a partial isomorphism twice recovers the original partial
isomorphism. -/
@[simp, grind =] theorem symm_symm (e : X.PartialIso Y) : e.symm.symm = e := rfl

/-- The inverse of the reflexive partial isomorphism on any scheme `X` is itself. -/
@[simp, grind =]
theorem refl_symm (X : Scheme.{u}) : (PartialIso.refl X).symm = PartialIso.refl X := rfl

/-- The partial map underlying the reflexive partial isomorphism on `X` is `PartialMap.id X`. -/
@[simp, grind =] theorem toPartialMap_refl (X : Scheme.{u}) :
    (PartialIso.refl X).toPartialMap = PartialMap.id X := by
  refine PartialMap.ext _ _ rfl ?_
  change 𝟙 _ ≫ (⊤ : X.Opens).ι = (X.isoOfEq rfl).hom ≫ X.topIso.hom ≫ 𝟙 X; simp

/-- The rational map induced by the reflexive partial isomorphism on `X` is `RationalMap.id X`. -/
@[simp, grind =] theorem toRationalMap_refl (X : Scheme.{u}) :
    (PartialIso.refl X).toRationalMap = RationalMap.id X := by
  rw [toRationalMap, toPartialMap_refl]

/-- The partial map underlying `PartialIso.ofIso e` for an isomorphism `e : X ≅ Y` coincides with
`e.hom.toPartialMap`. -/
@[simp, grind =] theorem toPartialMap_ofIso (e : X ≅ Y) :
    (PartialIso.ofIso e).toPartialMap = e.hom.toPartialMap := by
  refine PartialMap.ext _ _ rfl ?_
  change (X.topIso.hom ≫ e.hom ≫ Y.topIso.inv) ≫ (⊤ : Y.Opens).ι =
    (X.isoOfEq rfl).hom ≫ X.topIso.hom ≫ e.hom
  simp

/-- The rational map induced by `PartialIso.ofIso e` for an isomorphism `e : X ≅ Y` coincides with
`e.hom.toRationalMap`. -/
@[simp, grind =] theorem toRationalMap_ofIso (e : X ≅ Y) :
    (PartialIso.ofIso e).toRationalMap = e.hom.toRationalMap := by
  rw [toRationalMap, toPartialMap_ofIso]

/-- Restricting the source of a partial isomorphism restricts its underlying partial map. -/
@[simp, grind =]
theorem toPartialMap_restrictSource (e : X.PartialIso Y) (U : X.Opens) (hU : Dense (U : Set X))
    (hU' : U ≤ e.source) :
    (e.restrictSource U hU hU').toPartialMap =
      e.toPartialMap.restrict U hU (hU'.trans_eq e.toPartialMap_domain.symm) := by
  refine PartialMap.ext _ _ rfl ?_
  have h1 : (Opens.isoOfLE hU').symm.hom ≫ (e.source.ι ⁻¹ᵁ U).ι = X.homOfLE hU' := by
    rw [← cancel_mono e.source.ι, Iso.symm_hom, Category.assoc, Opens.isoOfLE_inv_ι, homOfLE_ι]
  change ((Opens.isoOfLE hU').symm.hom ≫ (e.iso.hom.isoImage (e.source.ι ⁻¹ᵁ U)).hom ≫
      (e.target.ι.isoImage (e.iso.hom ''ᵁ e.source.ι ⁻¹ᵁ U)).hom) ≫
      (e.target.ι ''ᵁ e.iso.hom ''ᵁ e.source.ι ⁻¹ᵁ U).ι =
    (X.isoOfEq rfl).hom ≫ X.homOfLE hU' ≫ e.iso.hom ≫ e.target.ι
  simp only [Category.assoc, Hom.isoImage_hom_ι, Hom.isoImage_hom_ι_assoc, isoOfEq_rfl,
    Iso.refl_hom, Category.id_comp]
  rw [reassoc_of% h1]

/-- Restricting a partial isomorphism `e : X.PartialIso Y` to a dense open subscheme
`U ≤ e.source` does not change its induced rational map. -/
@[simp, grind =]
theorem toRationalMap_restrictSource (e : X.PartialIso Y) (U : X.Opens) (hU : Dense (U : Set X))
    (hU' : U ≤ e.source) : (e.restrictSource U hU hU').toRationalMap = e.toRationalMap := by
  rw [toRationalMap, toPartialMap_restrictSource, PartialMap.restrict_toRationalMap]

private lemma restrictTarget_source_le (e : X.PartialIso Y) (V : Y.Opens) (hV : Dense (V : Set Y))
    (hV' : V ≤ e.target) : (e.restrictTarget V hV hV').source ≤ e.source :=
  (Set.image_subset_range _ _).trans_eq Subtype.range_val

private lemma toPartialMap_restrictTarget (e : X.PartialIso Y) (V : Y.Opens)
    (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) :
    (e.restrictTarget V hV hV').toPartialMap =
      e.toPartialMap.restrict (e.restrictTarget V hV hV').source
        (e.restrictTarget V hV hV').dense_source
        ((restrictTarget_source_le e V hV hV').trans_eq e.toPartialMap_domain.symm) := by
  let T : e.target.toScheme.Opens := e.target.ι ⁻¹ᵁ V
  let W : e.source.toScheme.Opens := e.iso.inv ''ᵁ T
  have hle : e.source.ι ''ᵁ W ≤ e.source := (Set.image_subset_range _ _).trans_eq Subtype.range_val
  have h1 : (Opens.isoOfLE hV').symm.inv ≫ V.ι = T.ι ≫ e.target.ι := by
    rw [Iso.symm_inv, Opens.isoOfLE_hom_ι]
  have h2 : (e.iso.inv.isoImage T).inv ≫ T.ι = W.ι ≫ e.iso.hom := by
    rw [Iso.inv_comp_eq, reassoc_of% (e.iso.inv.isoImage_hom_ι T), Iso.inv_hom_id, Category.comp_id]
  have h3 : (e.source.ι.isoImage W).inv ≫ W.ι = X.homOfLE hle := by
    rw [← cancel_mono e.source.ι]; simp
  refine PartialMap.ext _ _ rfl ?_
  change ((Opens.isoOfLE hV').symm ≪≫ e.iso.inv.isoImage T ≪≫
      e.source.ι.isoImage W).symm.hom ≫ V.ι =
    (X.isoOfEq rfl).hom ≫ X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι
  simp only [Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Category.assoc, isoOfEq_rfl,
    Iso.refl_hom, Category.id_comp]
  rw [h1, reassoc_of% h2, reassoc_of% h3]

/-- Restricting a partial isomorphism `e : X.PartialIso Y` to a dense open subscheme
`V ≤ e.target` does not change its induced rational map. -/
@[simp, grind =]
theorem toRationalMap_restrictTarget (e : X.PartialIso Y) (V : Y.Opens) (hV : Dense (V : Set Y))
    (hV' : V ≤ e.target) : (e.restrictTarget V hV hV').toRationalMap = e.toRationalMap := by
  rw [toRationalMap, toPartialMap_restrictTarget, PartialMap.restrict_toRationalMap]

private lemma toPartialMap_trans'_symm (e : X.PartialIso Y) (he : e.target = e.symm.source) :
    (e.trans' e.symm he).toPartialMap =
      (PartialMap.id X).restrict e.source e.dense_source
        (le_top.trans_eq (Hom.toPartialMap_domain (𝟙 X)).symm) := by
  refine PartialMap.ext _ _ rfl ?_
  have hsymm : e.iso.hom ≫ (Y.isoOfEq he).hom ≫ e.symm.iso.hom =
      (X.isoOfEq e.symm_target.symm).hom := by
    have : IsOpenImmersion (e.symm.iso.inv ≫ e.symm.source.ι) := inferInstance
    rw [← cancel_mono (e.symm.iso.inv ≫ e.symm.source.ι)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, isoOfEq_hom_ι]
    change e.iso.hom ≫ e.target.ι = (X.isoOfEq rfl).hom ≫ e.iso.hom ≫ e.target.ι; simp
  have hid : (e.iso.hom ≫ (Y.isoOfEq he).hom ≫ e.symm.iso.hom) ≫ e.symm.target.ι = e.source.ι := by
    rw [hsymm, isoOfEq_hom_ι]
  change (e.iso.hom ≫ (Y.isoOfEq he).hom ≫ e.symm.iso.hom) ≫ e.symm.target.ι =
    (X.isoOfEq rfl).hom ≫ X.homOfLE (le_top : e.source ≤ ⊤) ≫ X.topIso.hom ≫ 𝟙 X
  rw [hid]; simp

/-- Composing any partial isomorphism `e : X.PartialIso Y` with `e.symm` via `PartialIso.trans`
induces the identity rational map on `X`. -/
@[simp, grind =] theorem toRationalMap_trans_symm (e : X.PartialIso Y) :
    (e.trans e.symm).toRationalMap = RationalMap.id X := by
  have hd : Dense ((e.target ⊓ e.symm.source : Y.Opens) : Set Y) :=
    e.dense_target.inter_of_isOpen_right e.symm.dense_source e.symm.source.2
  let e' := e.restrictTarget (e.target ⊓ e.symm.source) hd inf_le_left
  have htrans : e.trans e.symm = e'.trans' e'.symm e'.symm_source.symm := rfl
  rw [htrans, toRationalMap, toPartialMap_trans'_symm, PartialMap.restrict_toRationalMap]

/-- Composing `e.symm` with `e` via `PartialIso.trans` induces the identity rational map on `Y`. -/
@[simp, grind =] theorem toRationalMap_symm_trans (e : X.PartialIso Y) :
    (e.symm.trans e).toRationalMap = RationalMap.id Y := toRationalMap_trans_symm e.symm

private lemma toPartialMap_trans' [PreirreducibleSpace X] [Nonempty Y] (e₁ : X.PartialIso Y)
    (e₂ : Y.PartialIso Z) (he : e₁.target = e₂.source) :
    (e₁.trans' e₂ he).toPartialMap = e₁.toPartialMap.comp e₂.toPartialMap := by
  let U₀ : e₁.source.toScheme.Opens := (e₁.iso.hom ≫ e₁.target.ι) ⁻¹ᵁ e₂.source
  have hdom' : e₁.source = e₁.source.ι ''ᵁ U₀ := by ext x; simp [U₀, ← he]
  refine PartialMap.ext _ _ hdom' ?_
  change (e₁.iso.hom ≫ (Y.isoOfEq he).hom ≫ e₂.iso.hom) ≫ e₂.target.ι =
    (X.isoOfEq hdom').hom ≫ (e₁.source.ι.isoImage U₀).inv ≫
      ((e₁.iso.hom ≫ e₁.target.ι) ∣_ e₂.source) ≫ e₂.iso.hom ≫ e₂.target.ι
  suffices hmid : e₁.iso.hom ≫ (Y.isoOfEq he).hom =
      (X.isoOfEq hdom').hom ≫ (e₁.source.ι.isoImage U₀).inv ≫
        ((e₁.iso.hom ≫ e₁.target.ι) ∣_ e₂.source) by
    simp only [Category.assoc, reassoc_of% hmid]
  rw [← cancel_mono e₂.source.ι]
  simp only [Category.assoc, isoOfEq_hom_ι, morphismRestrict_ι]
  have hid : (X.isoOfEq hdom').hom ≫ (e₁.source.ι.isoImage U₀).inv ≫ U₀.ι =
      𝟙 e₁.source.toScheme := by
    rw [← cancel_mono e₁.source.ι]; simp [X.isoOfEq_hom_ι hdom']
  change e₁.iso.hom ≫ e₁.target.ι =
    (X.isoOfEq hdom').hom ≫ (e₁.source.ι.isoImage U₀).inv ≫ U₀.ι ≫ e₁.iso.hom ≫ e₁.target.ι
  rw [reassoc_of% hid]

/-- Composition of partial isomorphisms via `PartialIso.trans` commutes with composition of
rational maps whenever `X` is preirreducible and `Y` is nonempty. -/
theorem toRationalMap_trans [PreirreducibleSpace X] [Nonempty Y] (e₁ : X.PartialIso Y)
    (e₂ : Y.PartialIso Z) :
    (e₁.trans e₂).toRationalMap = e₁.toRationalMap.comp e₂.toRationalMap := by
  have hd : Dense ((e₁.target ⊓ e₂.source : Y.Opens) : Set Y) :=
    e₁.dense_target.inter_of_isOpen_right e₂.dense_source e₂.source.2
  let e₁' := e₁.restrictTarget (e₁.target ⊓ e₂.source) hd inf_le_left
  let e₂' := e₂.restrictSource (e₁.target ⊓ e₂.source) hd inf_le_right
  have he : e₁'.target = e₂'.source :=
    (restrictTarget_target e₁ _ hd inf_le_left).trans
      (restrictSource_source e₂ _ hd inf_le_right).symm
  have htrans : e₁.trans e₂ = e₁'.trans' e₂' he := rfl
  rw [htrans, toRationalMap, toPartialMap_trans', ← RationalMap.toRationalMap_comp]
  exact RationalMap.comp_congr (toRationalMap_restrictTarget _ _ _ _)
    (toRationalMap_restrictSource _ _ _ _)

end PartialIso

namespace RationalMap.IsBirational

/-- Every birational rational map is dominant. -/
instance (priority := 100) isDominant (f : X ⤏ Y) [f.IsBirational] : f.IsDominant := by
  rw [← f.toRationalMap_partialIso]; infer_instance

/-- A birational rational map `f : X ⤏ Y` witnesses that `X` and `Y` are birational schemes. -/
theorem birational {f : X ⤏ Y} (hf : f.IsBirational) : X.Birational Y :=
  let ⟨e, _⟩ := hf; ⟨e⟩

/-- The identity rational map on any scheme `X` is birational. -/
instance id (X : Scheme.{u}) : (RationalMap.id X).IsBirational := by
  rw [← PartialIso.toRationalMap_refl]; infer_instance

end RationalMap.IsBirational

/-- Two schemes `X` and `Y` are birational if and only if there exists a birational rational map
`X ⤏ Y`. -/
theorem birational_iff_exists_isBirational : X.Birational Y ↔ ∃ f : X ⤏ Y, f.IsBirational :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toRationalMap, inferInstance⟩, fun ⟨_, hf⟩ ↦ hf.birational⟩

/-- For a dense open subscheme `U : X.Opens`, the partial map underlying `U.partialIsoOfDense hU`
coincides with the inclusion partial map `U.ι.toPartialMap`. -/
@[simp, grind =]
theorem Opens.toPartialMap_partialIsoOfDense (U : X.Opens) (hU : Dense (U : Set X)) :
    (U.partialIsoOfDense hU).toPartialMap = U.ι.toPartialMap := by
  refine PartialMap.ext _ _ rfl ?_
  change U.toScheme.topIso.hom ≫ U.ι = (U.toScheme.isoOfEq rfl).hom ≫ U.toScheme.topIso.hom ≫ U.ι
  simp

/-- For a dense open subscheme `U : X.Opens`, the rational map induced by `U.partialIsoOfDense hU`
coincides with `U.ι.toRationalMap`. -/
@[simp, grind =]
theorem Opens.toRationalMap_partialIsoOfDense (U : X.Opens) (hU : Dense (U : Set X)) :
    (U.partialIsoOfDense hU).toRationalMap = U.ι.toRationalMap := by
  rw [PartialIso.toRationalMap, Opens.toPartialMap_partialIsoOfDense]

/-- The chosen partial isomorphism `IsBirational.partialIso f` of a birational morphism `f : X ⟶ Y`
represents `f.toRationalMap`. -/
@[simp, grind =]
theorem _root_.AlgebraicGeometry.IsBirational.toRationalMap_partialIso (f : X ⟶ Y)
    [IsBirational f] : (IsBirational.partialIso f).toRationalMap = f.toRationalMap := by
  let e := IsBirational.partialIso f
  have hover : e.iso.hom ≫ e.target.ι ≫ 𝟙 Y = e.source.ι ≫ f := IsBirational.partialIso_isOver f
  rw [Category.comp_id] at hover
  refine PartialMap.toRationalMap_eq_iff.mpr ⟨e.source, e.dense_source,
    le_rfl.trans_eq e.toPartialMap_domain.symm,
    le_top.trans_eq (Hom.toPartialMap_domain f).symm, ?_⟩
  have hid : X.homOfLE (le_rfl : e.source ≤ e.source) = 𝟙 _ := by
    rw [← cancel_mono e.source.ι]; simp
  change X.homOfLE (le_rfl : e.source ≤ e.source) ≫ e.iso.hom ≫ e.target.ι =
    X.homOfLE (le_top : e.source ≤ ⊤) ≫ X.topIso.hom ≫ f
  rw [hid, Category.id_comp, hover, Scheme.topIso_hom, homOfLE_ι_assoc]

namespace Hom

/-- Any isomorphism of schemes induces a birational rational map. -/
instance isBirational_toRationalMap_of_isIso (f : X ⟶ Y) [IsIso f] :
    f.toRationalMap.IsBirational := by
  have h := PartialIso.toRationalMap_ofIso (asIso f)
  rw [asIso_hom] at h; rw [← h]; infer_instance

/-- For a dominant open immersion `f : X ⟶ Y`, the partial map underlying `f.partialIso` coincides
with `f.toPartialMap`. -/
@[simp, grind =] theorem toPartialMap_partialIso (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] :
    f.partialIso.toPartialMap = f.toPartialMap := by
  refine PartialMap.ext _ _ rfl ?_
  change ((X.topIso.hom ≫ f.isoOpensRange.hom ≫ f.opensRange.toScheme.topIso.inv) ≫
      (f.opensRange.toScheme.isoOfEq rfl).hom ≫ f.opensRange.toScheme.topIso.hom) ≫
      f.opensRange.ι = (X.isoOfEq rfl).hom ≫ X.topIso.hom ≫ f
  simp

/-- For a dominant open immersion `f : X ⟶ Y`, the rational map induced by `f.partialIso` coincides
with `f.toRationalMap`. -/
@[simp, grind =]
theorem toRationalMap_partialIso (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] :
    f.partialIso.toRationalMap = f.toRationalMap := by
  rw [PartialIso.toRationalMap, toPartialMap_partialIso]

/-- Any dominant open immersion of schemes induces a birational rational map. -/
instance isBirational_toRationalMap_of_isOpenImmersion_of_isDominant
    (f : X ⟶ Y) [IsOpenImmersion f] [IsDominant f] : f.toRationalMap.IsBirational :=
  ⟨⟨f.partialIso, f.toRationalMap_partialIso⟩⟩

/-- Every birational morphism of schemes induces a birational rational map. -/
instance (priority := 100) isBirational_toRationalMap_of_isBirational
    (f : X ⟶ Y) [IsBirational f] : f.toRationalMap.IsBirational :=
  ⟨⟨IsBirational.partialIso f, IsBirational.toRationalMap_partialIso f⟩⟩

/-- The rational map induced by the identity morphism `𝟙 X` is `RationalMap.id X`. -/
@[simp, grind =]
theorem toRationalMap_id (X : Scheme.{u}) : (𝟙 X : X ⟶ X).toRationalMap = RationalMap.id X :=
  rfl

/-- Diagrammatic composition of a dominant scheme morphism `f : X ⟶ Y` with any morphism
`g : Y ⟶ Z` commutes with `Hom.toRationalMap`. -/
@[simp, grind =] theorem toRationalMap_comp [PreirreducibleSpace X] [Nonempty Y]
    (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Z) :
    (f ≫ g).toRationalMap = f.toRationalMap.comp g.toRationalMap := by
  rw [RationalMap.comp_toRationalMap, Hom.toRationalMap, ← RationalMap.compHom_toRationalMap,
    Hom.toPartialMap_compHom]

end Hom

namespace RationalMap.IsBirational

/-- Birational rational maps are closed under composition whenever `X` is preirreducible and `Y`
is nonempty. -/
instance comp [PreirreducibleSpace X] [Nonempty Y]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ Z) [g.IsBirational] : (f.comp g).IsBirational :=
  ⟨⟨f.partialIso.trans g.partialIso, by
    rw [PartialIso.toRationalMap_trans]
    exact comp_congr f.toRationalMap_partialIso g.toRationalMap_partialIso⟩⟩

end RationalMap.IsBirational

end Closure

/-! ### Birational inverse calculus, relative compatibility, and `BirationalAut` -/

section Inverse

variable {X Y Z S : Scheme.{u}}

private lemma range_comp_of_isIso {U V W : Scheme.{u}} (g : U ⟶ V) [IsIso g] (k : V ⟶ W) :
    Set.range (g ≫ k) = Set.range k := by
  ext w; refine ⟨fun ⟨u, hu⟩ ↦ ⟨g u, hu⟩, fun ⟨v, hv⟩ ↦ ⟨inv g v, ?_⟩⟩
  simpa [← Scheme.Hom.comp_apply] using hv

/-- Two partial isomorphisms with equal underlying partial maps are equal. -/
theorem PartialIso.eq_of_toPartialMap_eq {e₁ e₂ : X.PartialIso Y}
    (h : e₁.toPartialMap = e₂.toPartialMap) : e₁ = e₂ := by
  obtain ⟨hs, hh⟩ := (PartialMap.ext_iff _ _).mp h
  have hs' : e₁.source = e₂.source := hs
  have hh' : e₁.iso.hom ≫ e₁.target.ι = (X.isoOfEq hs').hom ≫ e₂.iso.hom ≫ e₂.target.ι := hh
  have ht : e₂.target = e₁.target := by
    apply SetLike.coe_injective
    rw [← Opens.range_ι, ← Opens.range_ι, ← range_comp_of_isIso e₁.iso.hom e₁.target.ι, hh',
      range_comp_of_isIso (X.isoOfEq hs').hom, range_comp_of_isIso e₂.iso.hom]
  refine PartialIso.ext e₁ e₂ hs' ht ?_
  ext1; rw [← cancel_mono e₁.target.ι]; simp [hh']

/-- Two partial isomorphisms inducing the same rational map also induce the same symmetric
rational map, without any irreducibility assumptions on `X` or `Y`. -/
theorem PartialIso.toRationalMap_symm_congr {e₁ e₂ : X.PartialIso Y}
    (h : e₁.toRationalMap = e₂.toRationalMap) :
    e₁.symm.toRationalMap = e₂.symm.toRationalMap := by
  obtain ⟨W, hW, hW₁, hW₂, hh⟩ := PartialMap.toRationalMap_eq_iff.mp h
  have hW₁' : W ≤ e₁.source := hW₁.trans_eq e₁.toPartialMap_domain
  have hW₂' : W ≤ e₂.source := hW₂.trans_eq e₂.toPartialMap_domain
  have hpm : (e₁.restrictSource W hW hW₁').toPartialMap =
      (e₂.restrictSource W hW hW₂').toPartialMap := by
    have hh' : X.homOfLE hW₁ ≫ e₁.toPartialMap.hom = X.homOfLE hW₂ ≫ e₂.toPartialMap.hom := hh
    rw [toPartialMap_restrictSource, toPartialMap_restrictSource]
    have hdomW :
        (e₁.toPartialMap.restrict W hW (hW₁'.trans_eq e₁.toPartialMap_domain.symm)).domain =
          (e₂.toPartialMap.restrict W hW (hW₂'.trans_eq e₂.toPartialMap_domain.symm)).domain := rfl
    refine PartialMap.ext _ _ hdomW ?_
    change X.homOfLE hW₁ ≫ e₁.toPartialMap.hom =
      (X.isoOfEq rfl).hom ≫ X.homOfLE hW₂ ≫ e₂.toPartialMap.hom
    simpa using hh'
  have hpi : (e₁.restrictSource W hW hW₁').symm = (e₂.restrictSource W hW hW₂').symm :=
    congrArg PartialIso.symm (eq_of_toPartialMap_eq hpm)
  rw [← e₁.symm.toRationalMap_restrictTarget W hW hW₁',
    ← e₂.symm.toRationalMap_restrictTarget W hW hW₂']
  exact congrArg PartialIso.toRationalMap hpi

/-- For every partial isomorphism `e : X.PartialIso Y`, the rational map induced by `e.symm`
coincides with the birational inverse of `e.toRationalMap`. -/
@[simp, grind =] theorem PartialIso.toRationalMap_symm (e : X.PartialIso Y) :
    e.symm.toRationalMap = e.toRationalMap.inv :=
  toRationalMap_symm_congr e.toRationalMap.toRationalMap_partialIso.symm

/-- For any partial isomorphism `e` representing a birational rational map `f`, the birational
inverse `f.inv` equals `e.symm.toRationalMap`, independent of the representative `e`. -/
theorem RationalMap.inv_eq_of_toRationalMap_eq {f : X ⤏ Y} [f.IsBirational]
    {e : X.PartialIso Y} (he : e.toRationalMap = f) : f.inv = e.symm.toRationalMap := by
  rw [← inv_congr he, PartialIso.toRationalMap_symm]

namespace RationalMap.IsBirational

/-- The birational inverse of any birational rational map is itself birational. -/
instance inv (f : X ⤏ Y) [f.IsBirational] : f.inv.IsBirational := by
  rw [inv_def]; infer_instance

end RationalMap.IsBirational

/-- Right inverse law for a birational rational map: `f.comp f.inv = RationalMap.id X`. -/
@[simp, grind =]
theorem RationalMap.comp_inv [PreirreducibleSpace X] [Nonempty Y] (f : X ⤏ Y) [f.IsBirational] :
    f.comp f.inv = RationalMap.id X := by
  rw [comp_congr_left f.toRationalMap_partialIso.symm, inv_def,
    ← PartialIso.toRationalMap_trans, PartialIso.toRationalMap_trans_symm]

/-- Left inverse law for a birational rational map: `f.inv.comp f = RationalMap.id Y`. -/
@[simp, grind =]
theorem RationalMap.inv_comp [Nonempty X] [PreirreducibleSpace Y] (f : X ⤏ Y) [f.IsBirational] :
    f.inv.comp f = RationalMap.id Y := by
  rw [comp_congr (inv_def f) f.toRationalMap_partialIso.symm,
    ← PartialIso.toRationalMap_trans, PartialIso.toRationalMap_symm_trans]

/-- The birational inverse of the identity rational map on `X` is the identity rational map. -/
@[simp, grind =] theorem RationalMap.inv_id : (RationalMap.id X).inv = RationalMap.id X := by
  rw [← inv_congr (PartialIso.toRationalMap_refl X), ← PartialIso.toRationalMap_symm,
    PartialIso.refl_symm, PartialIso.toRationalMap_refl]

/-- Taking the birational inverse twice recovers the original birational rational map. -/
@[simp, grind =] theorem RationalMap.inv_inv (f : X ⤏ Y) [f.IsBirational] : f.inv.inv = f := by
  rw [inv_congr (inv_def f), ← PartialIso.toRationalMap_symm, PartialIso.symm_symm,
    f.toRationalMap_partialIso]

/-- Uniqueness of the birational inverse via right composition: between irreducible schemes,
`g = f.inv` if and only if `f.comp g = RationalMap.id X`. -/
theorem RationalMap.eq_inv_iff [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ X) : g = f.inv ↔ f.comp g = RationalMap.id X := by
  refine ⟨fun h ↦ h ▸ f.comp_inv, fun h ↦ ?_⟩
  calc
    g = (RationalMap.id Y).comp g := (RationalMap.id_comp g).symm
    _ = (f.inv.comp f).comp g := comp_congr_left f.inv_comp.symm g
    _ = f.inv.comp (f.comp g) := f.inv.comp_assoc f g
    _ = f.inv.comp (RationalMap.id X) := by rw [h]
    _ = f.inv := f.inv.comp_id

/-- Symmetric form of `RationalMap.eq_inv_iff`: between irreducible schemes, `f.inv = g` if and
only if `f.comp g = RationalMap.id X`. -/
theorem RationalMap.inv_eq_iff [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ X) : f.inv = g ↔ f.comp g = RationalMap.id X := by
  rw [eq_comm, eq_inv_iff]

/-- Between irreducible schemes, there exists a unique rational map `g : Y ⤏ X` satisfying
`f.comp g = RationalMap.id X`, namely `f.inv`. -/
theorem RationalMap.existsUnique_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] : ∃! g : Y ⤏ X, f.comp g = RationalMap.id X :=
  ⟨f.inv, f.comp_inv, fun _ hg ↦ (f.eq_inv_iff _).mpr hg⟩

/-- Uniqueness of the birational inverse via left composition: between irreducible schemes, for a
dominant rational map `g : Y ⤏ X`, `g = f.inv` if and only if `g.comp f = RationalMap.id Y`. -/
theorem RationalMap.eq_inv_iff_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ X) [g.IsDominant] :
    g = f.inv ↔ g.comp f = RationalMap.id Y := by
  refine ⟨fun h ↦ by subst h; exact f.inv_comp, fun h ↦ ?_⟩
  calc
    g = g.comp (RationalMap.id X) := g.comp_id.symm
    _ = g.comp (f.comp f.inv) := by rw [f.comp_inv]
    _ = (g.comp f).comp f.inv := (g.comp_assoc f f.inv).symm
    _ = (RationalMap.id Y).comp f.inv := comp_congr_left h f.inv
    _ = f.inv := RationalMap.id_comp f.inv

/-- Symmetric form of `RationalMap.eq_inv_iff_comp_eq_id`: between irreducible schemes, for a
dominant rational map `g : Y ⤏ X`, `f.inv = g` if and only if `g.comp f = RationalMap.id Y`. -/
theorem RationalMap.inv_eq_iff_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ X) [g.IsDominant] :
    f.inv = g ↔ g.comp f = RationalMap.id Y := by rw [eq_comm, eq_inv_iff_comp_eq_id]

/-- Between irreducible schemes, there exists a unique dominant rational map `g : Y ⤏ X`
satisfying `g.comp f = RationalMap.id Y`, namely `f.inv`. -/
theorem RationalMap.existsUnique_isDominant_comp_eq_id [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⤏ Y) [f.IsBirational] :
    ∃! g : Y ⤏ X, ∃ _ : g.IsDominant, g.comp f = RationalMap.id Y :=
  ⟨f.inv, ⟨inferInstance, f.inv_comp⟩, fun g ⟨_, hg⟩ ↦ (f.eq_inv_iff_comp_eq_id g).mpr hg⟩

/-- Birational inversion reverses composition of birational rational maps between irreducible
schemes. -/
theorem RationalMap.inv_comp_eq [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : X ⤏ Y) [f.IsBirational] (g : Y ⤏ Z) [g.IsBirational] :
    (f.comp g).inv = g.inv.comp f.inv := by
  symm
  rw [eq_inv_iff, comp_assoc, ← comp_assoc g g.inv f.inv, comp_congr_left g.comp_inv f.inv,
    id_comp, comp_inv]

/-- For `S`-schemes `X` and `Y`, a partial isomorphism `e : X.PartialIso Y` is an `S`-partial
isomorphism if and only if its underlying partial map is an `S`-partial map. -/
theorem PartialIso.isOver_toPartialMap_iff [Scheme.Over X S] [Scheme.Over Y S]
    (e : X.PartialIso Y) : e.toPartialMap.IsOver (X ↘ S) (Y ↘ S) ↔ e.IsOver (X ↘ S) (Y ↘ S) := by
  rw [PartialMap.isOver_iff]
  change (e.iso.hom ≫ e.target.ι) ≫ (Y ↘ S) = e.source.ι ≫ (X ↘ S) ↔
    e.iso.hom ≫ e.target.ι ≫ (Y ↘ S) = e.source.ι ≫ (X ↘ S)
  rw [Category.assoc]

/-- Over a separated base `S`, if `X` is a reduced `S`-scheme and `e : X.PartialIso Y` induces an
`S`-rational map, then `e` is itself an `S`-partial isomorphism. -/
theorem PartialIso.isOver_of_toRationalMap_isOver [Scheme.Over X S] [Scheme.Over Y S]
    [Scheme.IsSeparated S] [IsReduced X] (e : X.PartialIso Y)
    [e.toRationalMap.IsOver (X ↘ S) (Y ↘ S)] :
    e.IsOver (X ↘ S) (Y ↘ S) :=
  (e.isOver_toPartialMap_iff (S := S)).mp
    (PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp ‹_›)

/-- Over a separated base `S` with `X` reduced, a partial isomorphism `e : X.PartialIso Y` induces
an `S`-rational map if and only if `e` is an `S`-partial isomorphism. -/
@[simp, grind =]
theorem PartialIso.isOver_toRationalMap_iff_of_isSeparated [Scheme.Over X S] [Scheme.Over Y S]
    [Scheme.IsSeparated S] [IsReduced X] (e : X.PartialIso Y) :
    e.toRationalMap.IsOver (X ↘ S) (Y ↘ S) ↔ e.IsOver (X ↘ S) (Y ↘ S) :=
  ⟨fun _ ↦ e.isOver_of_toRationalMap_isOver (S := S),
    fun h ↦ ⟨e.toPartialMap, (e.isOver_toPartialMap_iff (S := S)).mpr h, rfl⟩⟩

/-- Over a separated base `S` with `X` reduced, every partial isomorphism representing an
`S`-rational map `f : X ⤏ Y` is an `S`-partial isomorphism. -/
theorem RationalMap.isOver_of_toRationalMap_eq [Scheme.Over X S] [Scheme.Over Y S]
    [Scheme.IsSeparated S] [IsReduced X] {f : X ⤏ Y} [f.IsOver (X ↘ S) (Y ↘ S)]
    {e : X.PartialIso Y} (he : e.toRationalMap = f) : e.IsOver (X ↘ S) (Y ↘ S) := by
  have : e.toRationalMap.IsOver (X ↘ S) (Y ↘ S) := he ▸ ‹_›
  exact e.isOver_of_toRationalMap_isOver (S := S)

/-- Over a separated base `S` with `X` reduced, `X` and `Y` are birational over `S` if and only if
there exists a birational `S`-rational map `X ⤏ Y`. -/
theorem birationalOver_iff_exists_isBirational_isOver [Scheme.Over X S] [Scheme.Over Y S]
    [Scheme.IsSeparated S] [IsReduced X] :
    BirationalOver (X ↘ S) (Y ↘ S) ↔
      ∃ f : X ⤏ Y, f.IsBirational ∧ f.IsOver (X ↘ S) (Y ↘ S) :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.toRationalMap, inferInstance,
      (e.isOver_toRationalMap_iff_of_isSeparated (S := S)).mpr he⟩,
    fun ⟨f, hf, hS⟩ ↦ ⟨@RationalMap.partialIso X Y f hf,
      @RationalMap.isOver_of_toRationalMap_eq X Y S _ _ _ _ f hS _
        (@RationalMap.toRationalMap_partialIso X Y f hf)⟩⟩

namespace RationalMap

/-- If `f : X ⤏ Y` is an `S`-rational birational map from a reduced `S`-scheme `X` to an
`S`-scheme `Y` over a separated base `S`, then its birational inverse `f.inv : Y ⤏ X` is also an
`S`-rational map. -/
instance isOver_inv [Scheme.Over X S] [Scheme.Over Y S] [Scheme.IsSeparated S]
    [IsReduced X] (f : X ⤏ Y) [f.IsBirational] [f.IsOver (X ↘ S) (Y ↘ S)] :
    f.inv.IsOver (Y ↘ S) (X ↘ S) := by
  have hpiso : f.partialIso.IsOver (X ↘ S) (Y ↘ S) :=
    isOver_of_toRationalMap_eq (S := S) f.toRationalMap_partialIso
  exact ⟨f.partialIso.symm.toPartialMap,
    (f.partialIso.symm.isOver_toPartialMap_iff (S := S)).mpr hpiso.symm, rfl⟩

/-- Over a separated base `S`, a birational rational map between reduced `S`-schemes is an
`S`-rational map if and only if its birational inverse is an `S`-rational map. -/
@[simp, grind =]
theorem isOver_inv_iff [Scheme.Over X S] [Scheme.Over Y S] [Scheme.IsSeparated S]
    [IsReduced X] [IsReduced Y] (f : X ⤏ Y) [f.IsBirational] :
    f.inv.IsOver (Y ↘ S) (X ↘ S) ↔ f.IsOver (X ↘ S) (Y ↘ S) :=
  ⟨fun _ ↦ by simpa using isOver_inv (S := S) f.inv, fun _ ↦ inferInstance⟩

end RationalMap

/-- From a reduced scheme `X` to a separated scheme `Y`, `Hom.toRationalMap` is injective:
two morphisms agreeing on a dense open subscheme of `X` are equal everywhere. -/
theorem Hom.toRationalMap_injective [IsReduced X] [Scheme.IsSeparated Y] :
    Function.Injective (@Hom.toRationalMap X Y) := by
  intro f₁ f₂ h
  have hpm : f₁.toPartialMap = f₂.toPartialMap :=
    (PartialMap.equiv_iff_of_domain_eq_of_isSeparated (X ↘ ⊤_ Scheme) (Y ↘ ⊤_ Scheme)
      (f := f₁.toPartialMap) (g := f₂.toPartialMap) rfl).mp
      (PartialMap.toRationalMap_eq_iff.mp h)
  obtain ⟨_, hhom⟩ := (PartialMap.ext_iff _ _).mp hpm
  change X.topIso.hom ≫ f₁ = (X.isoOfEq rfl).hom ≫ X.topIso.hom ≫ f₂ at hhom
  rw [isoOfEq_rfl, Iso.refl_hom, Category.id_comp] at hhom
  exact (cancel_epi X.topIso.hom).mp hhom

/-- From a reduced scheme `X` to a separated scheme `Y`, two morphisms induce the same rational map
if and only if they are equal. -/
@[simp] theorem Hom.toRationalMap_inj [IsReduced X] [Scheme.IsSeparated Y] {f₁ f₂ : X ⟶ Y} :
    f₁.toRationalMap = f₂.toRationalMap ↔ f₁ = f₂ := Hom.toRationalMap_injective.eq_iff

namespace BirationalAut

/-- The identity birational automorphism of a scheme `X`. -/
instance instOne : One X.BirationalAut where one := ⟨RationalMap.id X, inferInstance⟩

/-- Inversion of a birational automorphism via `RationalMap.inv`. -/
noncomputable instance instInv : Inv X.BirationalAut where inv f := ⟨(f : X ⤏ X).inv, inferInstance⟩

/-- Every scheme has at least its identity birational automorphism. -/
instance instInhabited : Inhabited X.BirationalAut := ⟨1⟩

/-- The underlying rational map of `1 : X.BirationalAut` is `RationalMap.id X`. -/
@[simp, norm_cast, grind =]
theorem one_coe : ((1 : X.BirationalAut) : X ⤏ X) = RationalMap.id X := rfl

/-- The underlying rational map of `f⁻¹ : X.BirationalAut` is the birational inverse of `f`. -/
@[simp, norm_cast, grind =]
theorem inv_coe (f : X.BirationalAut) : ((f⁻¹ : X.BirationalAut) : X ⤏ X) = (f : X ⤏ X).inv := rfl

/-- Multiplication on `X.BirationalAut` for an irreducible scheme `X`, defined by
`(f * g : X ⤏ X) = g.comp f` to match `(e₁ * e₂).asIso.hom = e₂.asIso.hom ≫ e₁.asIso.hom` on
`Aut X`. -/
noncomputable instance instMul [IrreducibleSpace X] : Mul X.BirationalAut where
  mul f g := ⟨(g : X ⤏ X).comp (f : X ⤏ X), inferInstance⟩

/-- On an irreducible scheme `X`, the underlying rational map of `f * g : X.BirationalAut` is
`(g : X ⤏ X).comp (f : X ⤏ X)`. -/
@[simp, norm_cast, grind =] theorem mul_coe [IrreducibleSpace X] (f g : X.BirationalAut) :
    ((f * g : X.BirationalAut) : X ⤏ X) = (g : X ⤏ X).comp (f : X ⤏ X) := rfl

/-- The group structure on `X.BirationalAut` for an irreducible scheme `X`. -/
noncomputable instance instGroup [IrreducibleSpace X] : Group X.BirationalAut where
  mul_assoc f g h := ext (RationalMap.comp_assoc (h : X ⤏ X) (g : X ⤏ X) (f : X ⤏ X)).symm
  one_mul f := ext (f : X ⤏ X).comp_id
  mul_one f := ext (RationalMap.id_comp (f : X ⤏ X))
  inv_mul_cancel f := ext (f : X ⤏ X).comp_inv

/-- The canonical group homomorphism sending a regular automorphism `e : Aut X` of an irreducible
scheme `X` to its induced birational automorphism. -/
noncomputable def ofAut [IrreducibleSpace X] : Aut X →* X.BirationalAut where
  toFun e := ⟨e.asIso.hom.toRationalMap, inferInstance⟩
  map_one' := rfl
  map_mul' e₁ e₂ := ext (Hom.toRationalMap_comp e₂.asIso.hom e₁.asIso.hom)

/-- Definitional expansion of `BirationalAut.ofAut e` as the subtype element with underlying
rational map `e.asIso.hom.toRationalMap`. -/
theorem ofAut_def [IrreducibleSpace X] (e : Aut X) :
    ofAut e = ⟨e.asIso.hom.toRationalMap, inferInstance⟩ := (rfl)

/-- The underlying rational map of `BirationalAut.ofAut e` is `e.asIso.hom.toRationalMap`. -/
@[simp, grind =] theorem coe_ofAut [IrreducibleSpace X] (e : Aut X) :
    (ofAut e : X ⤏ X) = e.asIso.hom.toRationalMap := (rfl)

/-- When `X` is an irreducible, reduced, separated scheme, the canonical homomorphism
`BirationalAut.ofAut : Aut X →* X.BirationalAut` is injective. -/
theorem ofAut_injective [IrreducibleSpace X] [IsReduced X] [Scheme.IsSeparated X] :
    Function.Injective (ofAut (X := X)) := by
  intro e₁ e₂ h
  have hrat : e₁.asIso.hom.toRationalMap = e₂.asIso.hom.toRationalMap :=
    (coe_ofAut e₁).symm.trans ((congrArg Subtype.val h).trans (coe_ofAut e₂))
  ext1; ext1; exact Hom.toRationalMap_injective hrat

end BirationalAut

end Inverse

/-! ### Cremona reciprocal involution and separation witnesses -/

section Witnesses

private abbrev LocX := Localization.Away (Polynomial.X : ℚ[X])

private noncomputable def cremonaLocalizationHom : LocX →+* LocX :=
  let u : LocX := IsLocalization.Away.invSelf (Polynomial.X : ℚ[X])
  let g : ℚ[X] →+* LocX := (Polynomial.aeval u).toRingHom
  have hg : IsUnit (g Polynomial.X) := by
    simpa [g] using
      IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (S := LocX) Polynomial.X)
  IsLocalization.Away.lift (Polynomial.X : ℚ[X]) hg

private lemma cremonaLocalizationHom_X :
    cremonaLocalizationHom (algebraMap ℚ[X] LocX Polynomial.X) =
      IsLocalization.Away.invSelf (S := LocX) (Polynomial.X : ℚ[X]) := by
  simp [cremonaLocalizationHom]

private lemma cremonaLocalizationHom_C (q : ℚ) :
    cremonaLocalizationHom (algebraMap ℚ[X] LocX (Polynomial.C q)) =
      algebraMap ℚ[X] LocX (Polynomial.C q) := by
  rw [cremonaLocalizationHom, IsLocalization.Away.lift_eq]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
  exact IsScalarTower.algebraMap_apply ℚ ℚ[X] LocX q

private lemma cremonaLocalizationHom_invSelf :
    cremonaLocalizationHom (IsLocalization.Away.invSelf (S := LocX) (Polynomial.X : ℚ[X])) =
      algebraMap ℚ[X] LocX Polynomial.X := by
  let u : LocX := IsLocalization.Away.invSelf (Polynomial.X : ℚ[X])
  have hmul : algebraMap ℚ[X] LocX Polynomial.X * u = 1 :=
    IsLocalization.Away.mul_invSelf (Polynomial.X : ℚ[X])
  refine (IsUnit.of_mul_eq_one_right _ hmul).mul_left_cancel ?_
  calc
    u * cremonaLocalizationHom u
        = cremonaLocalizationHom (algebraMap ℚ[X] LocX Polynomial.X * u) := by
          rw [map_mul, cremonaLocalizationHom_X]
    _ = 1 := by rw [hmul, map_one]
    _ = u * algebraMap ℚ[X] LocX Polynomial.X := by rw [mul_comm, hmul]

private lemma cremonaLocalizationHom_comp_self :
    cremonaLocalizationHom.comp cremonaLocalizationHom = RingHom.id LocX := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : ℚ[X]))
  apply Polynomial.ringHom_ext'
  · ext q; simp [cremonaLocalizationHom_C]
  · simp [cremonaLocalizationHom_X, cremonaLocalizationHom_invSelf]

private noncomputable abbrev cremonaOpen : (Spec (.of ℚ[X])).Opens :=
  PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])

private lemma dense_basicOpen_X : Dense (cremonaOpen : Set (Spec (.of ℚ[X]))) := by
  refine cremonaOpen.isOpen.dense ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  change Polynomial.X ∉ (⊥ : Ideal ℚ[X]); simp [Polynomial.X_ne_zero]

/-- The Cremona reciprocal involution `X ↦ X⁻¹` on `Spec (.of ℚ[X])`, constructed as an explicit
`PartialIso` on the dense open subscheme `PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])` via
`basicOpenIsoSpecAway`. -/
noncomputable def PartialIso.cremonaInvolution :
    (Spec (.of ℚ[X])).PartialIso (Spec (.of ℚ[X])) where
  source := cremonaOpen
  dense_source := dense_basicOpen_X
  target := cremonaOpen
  dense_target := dense_basicOpen_X
  iso :=
    let b := basicOpenIsoSpecAway (R := .of ℚ[X]) Polynomial.X
    let ψ : CommRingCat.of LocX ⟶ CommRingCat.of LocX := CommRingCat.ofHom cremonaLocalizationHom
    have hψ : ψ ≫ ψ = 𝟙 _ := CommRingCat.hom_ext cremonaLocalizationHom_comp_self
    have hid : (b.hom ≫ Spec.map ψ ≫ b.inv) ≫ b.hom ≫ Spec.map ψ ≫ b.inv = 𝟙 _ := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp_assoc, hψ,
        Spec.map_id, Category.id_comp, Iso.hom_inv_id]
    { hom := b.hom ≫ Spec.map ψ ≫ b.inv
      inv := b.hom ≫ Spec.map ψ ≫ b.inv
      hom_inv_id := hid
      inv_hom_id := hid }

/-- The source open subscheme of `PartialIso.cremonaInvolution` is the principal open
`PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])`. -/
@[simp, grind =] theorem PartialIso.cremonaInvolution_source :
    PartialIso.cremonaInvolution.source = PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) := (rfl)

/-- The target open subscheme of `PartialIso.cremonaInvolution` is the principal open
`PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X])`. -/
@[simp, grind =] theorem PartialIso.cremonaInvolution_target :
    PartialIso.cremonaInvolution.target = PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) := (rfl)

/-- `PartialIso.cremonaInvolution` is equal to its own inverse partial isomorphism. -/
@[simp, grind =] theorem PartialIso.cremonaInvolution_symm :
    PartialIso.cremonaInvolution.symm = PartialIso.cremonaInvolution := (rfl)

/-- The Cremona reciprocal involution `X ↦ X⁻¹` is not represented by any globally defined
morphism `Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X])`, since `X` is not a unit in `ℚ[X]`. -/
theorem PartialIso.cremonaInvolution_toRationalMap_ne_toRationalMap
    (g : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X])) :
    PartialIso.cremonaInvolution.toRationalMap ≠ g.toRationalMap := by
  intro h
  have hhom : PartialIso.cremonaInvolution.toPartialMap.hom =
      PartialIso.cremonaInvolution.source.ι ≫ g :=
    (PartialMap.equiv_toPartialMap_iff_of_isSeparated (_ ↘ ⊤_ Scheme) (_ ↘ ⊤_ Scheme)
      (Limits.terminal.hom_ext _ _)).mp (PartialMap.toRationalMap_eq_iff.mp h)
  let b := basicOpenIsoSpecAway (R := .of ℚ[X]) Polynomial.X
  let ιLoc : CommRingCat.of ℚ[X] ⟶ CommRingCat.of LocX := CommRingCat.ofHom (algebraMap ℚ[X] LocX)
  let ψ : CommRingCat.of LocX ⟶ CommRingCat.of LocX := CommRingCat.ofHom cremonaLocalizationHom
  have hb : b.inv ≫ cremonaOpen.ι = Spec.map ιLoc := by
    rw [Iso.inv_comp_eq]; exact (basicOpenIsoSpecAway_hom_SpecMap (R := .of ℚ[X]) Polynomial.X).symm
  have hspec : Spec.map (ιLoc ≫ ψ) = Spec.map (Spec.preimage g ≫ ιLoc) := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage]
    calc
      Spec.map ψ ≫ Spec.map ιLoc
          = b.inv ≫ b.hom ≫ Spec.map ψ ≫ b.inv ≫ cremonaOpen.ι := by
            rw [Iso.inv_hom_id_assoc, ← Category.assoc (Spec.map ψ), Category.assoc, hb]
      _ = b.inv ≫ PartialIso.cremonaInvolution.toPartialMap.hom := rfl
      _ = (b.inv ≫ cremonaOpen.ι) ≫ g := by rw [hhom, Category.assoc]; rfl
      _ = Spec.map ιLoc ≫ g := by rw [hb]
  have hring := Spec.map_inj.mp hspec
  have heval : cremonaLocalizationHom (algebraMap ℚ[X] LocX Polynomial.X) =
      algebraMap ℚ[X] LocX ((Spec.preimage g).hom Polynomial.X) :=
    congr(($hring).hom Polynomial.X)
  rw [cremonaLocalizationHom_X] at heval
  have hmul : algebraMap ℚ[X] LocX (Polynomial.X * (Spec.preimage g).hom Polynomial.X) =
      algebraMap ℚ[X] LocX 1 := by
    rw [map_mul, ← heval, IsLocalization.Away.mul_invSelf, map_one]
  have hinj : Function.Injective (algebraMap ℚ[X] LocX) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one _ (hinj hmul))

namespace BirationalAut

/-- The Cremona reciprocal involution `X ↦ X⁻¹` as an element of
`(Spec (.of ℚ[X])).BirationalAut`. -/
noncomputable def cremonaInvolution : (Spec (.of ℚ[X])).BirationalAut :=
  ⟨PartialIso.cremonaInvolution.toRationalMap, inferInstance⟩

/-- Definitional expansion of `BirationalAut.cremonaInvolution` via
`PartialIso.cremonaInvolution.toRationalMap`. -/
theorem cremonaInvolution_def :
    cremonaInvolution =
      ⟨PartialIso.cremonaInvolution.toRationalMap, inferInstance⟩ := (rfl)

/-- The underlying rational map of `BirationalAut.cremonaInvolution` is
`PartialIso.cremonaInvolution.toRationalMap`. -/
@[simp, grind =] theorem coe_cremonaInvolution :
    (cremonaInvolution : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X])) =
      PartialIso.cremonaInvolution.toRationalMap := (rfl)

/-- `BirationalAut.cremonaInvolution` is equal to its own inverse in
`(Spec (.of ℚ[X])).BirationalAut`. -/
@[simp, grind =] theorem cremonaInvolution_inv :
    cremonaInvolution⁻¹ = cremonaInvolution := by
  ext1
  rw [inv_coe, RationalMap.inv_congr coe_cremonaInvolution, ← PartialIso.toRationalMap_symm,
    PartialIso.cremonaInvolution_symm, coe_cremonaInvolution]

/-- The Cremona reciprocal involution is an involution in `(Spec (.of ℚ[X])).BirationalAut`. -/
@[simp, grind =] theorem cremonaInvolution_mul_self :
    cremonaInvolution * cremonaInvolution = 1 := by
  nth_rw 1 [← cremonaInvolution_inv]; exact inv_mul_cancel _

/-- The Cremona reciprocal involution does not lie in the image of
`BirationalAut.ofAut : Aut (Spec (.of ℚ[X])) →* (Spec (.of ℚ[X])).BirationalAut`. -/
theorem cremonaInvolution_notMem_range_ofAut :
    cremonaInvolution ∉ (ofAut (X := Spec (.of ℚ[X]))).range := by
  rintro ⟨e, he⟩
  have hrat : PartialIso.cremonaInvolution.toRationalMap = e.asIso.hom.toRationalMap :=
    coe_cremonaInvolution.symm.trans ((congrArg Subtype.val he.symm).trans (coe_ofAut e))
  exact PartialIso.cremonaInvolution_toRationalMap_ne_toRationalMap e.asIso.hom hrat

/-- The Cremona reciprocal involution is distinct from the identity in
`(Spec (.of ℚ[X])).BirationalAut`. -/
theorem cremonaInvolution_ne_one : cremonaInvolution ≠ 1 :=
  fun h ↦ cremonaInvolution_notMem_range_ofAut ⟨1, (map_one _).trans h.symm⟩

/-- The Cremona reciprocal involution has exact order `2` in `(Spec (.of ℚ[X])).BirationalAut`. -/
@[simp, grind =]
theorem orderOf_cremonaInvolution : orderOf cremonaInvolution = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [sq, cremonaInvolution_mul_self]) cremonaInvolution_ne_one

/-- The birational automorphism group of $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$
is nontrivial. -/
scoped instance instNontrivialSpecRatPolynomial :
    Nontrivial (Spec (.of ℚ[X])).BirationalAut :=
  ⟨⟨cremonaInvolution, 1, cremonaInvolution_ne_one⟩⟩

end BirationalAut

/-- There exists a rational self-map of `Spec (.of ℚ[X])` that is not birational (witnessed by the
constant morphism collapsing $\mathbb{A}^1_{\mathbb{Q}}$ to the origin). -/
theorem RationalMap.exists_not_isBirational :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]), ¬ f.IsBirational := by
  let ev0 : ℚ[X] →+* ℚ[X] := Polynomial.C.comp (Polynomial.evalRingHom 0)
  let c : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) := Spec.map (CommRingCat.ofHom ev0)
  refine ⟨c.toRationalMap, fun hbir ↦ ?_⟩
  have hdomHom : IsDominant c.toPartialMap.hom :=
    c.toPartialMap.isDominant_toRationalMap_iff.mp (inferInstance : c.toRationalMap.IsDominant)
  have hdom : IsDominant c := IsDominant.of_comp (Spec (.of ℚ[X])).topIso.hom c (H := hdomHom)
  obtain ⟨x, hx⟩ := hdom.denseRange.exists_mem_open cremonaOpen.isOpen
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by change Polynomial.X ∉ (⊥ : Ideal ℚ[X]); simp [Polynomial.X_ne_zero]⟩
  have hx' : ev0 Polynomial.X ∉ x.asIdeal := hx
  simp [ev0] at hx'

private lemma exists_rat_ne_zero_eval_ne_zero {r : ℚ[X]} (hr : r ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ r.eval q ≠ 0 := by
  classical
  let S : Finset ℚ := (Finset.range (r.roots.card + 1)).image (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ))
  have hcard : r.roots.toFinset.card < S.card := by
    have h1 : r.roots.toFinset.card ≤ r.roots.card := Multiset.toFinset_card_le r.roots
    have h2 : S.card = r.roots.card + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      exact fun a b hab ↦ Nat.succ.inj (Nat.cast_injective (R := ℚ) hab)
    omega
  obtain ⟨q, hqS, hqNotRoot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hqS
  refine ⟨((k + 1 : ℕ) : ℚ), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k), fun heval ↦ ?_⟩
  exact hqNotRoot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr).mpr heval))

/-- Active separation witness showing `RationalMap.IsDominant` is strictly weaker than
`RationalMap.IsBirational` on `Spec (.of ℚ[X])`: the squaring map `X ↦ X²` is dominant (it fixes
the generic point `(0)`) yet fails to be birational because it identifies opposite nonzero rational
points on every dense open subset. -/
theorem RationalMap.exists_isDominant_not_isBirational :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]), f.IsDominant ∧ ¬ f.IsBirational := by
  let sq : ℚ[X] →+* ℚ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  let g : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) := Spec.map (CommRingCat.ofHom sq)
  have hsq_comp : ∀ p : ℚ[X], sq p = p.comp (Polynomial.X ^ 2) := fun _ ↦ rfl
  have hsq_inj : Function.Injective sq := by
    intro p q hpq; by_contra hpq_ne
    have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq_ne
    have hcomp : (p - q).comp (Polynomial.X ^ 2) = 0 := by rw [← hsq_comp, map_sub, hpq, sub_self]
    have hdeg := Polynomial.natDegree_comp (p := p - q) (q := Polynomial.X ^ 2)
    by_cases hc : (p - q).natDegree = 0
    · obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hc
      rw [← hr, Polynomial.C_comp] at hcomp; rw [← hr] at hd; exact hd hcomp
    · rw [hcomp, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hdeg; omega
  have hg_dom : IsDominant g := by
    refine ⟨fun p ↦ closure_mono (s := {⟨⊥, Ideal.isPrime_bot⟩}) ?_
      ((PrimeSpectrum.le_iff_mem_closure ⟨⊥, Ideal.isPrime_bot⟩ p).mp bot_le)⟩
    refine Set.singleton_subset_iff.mpr
      ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
    change sq x ∈ (⊥ : Ideal ℚ[X]) ↔ x ∈ (⊥ : Ideal ℚ[X]); simp [map_eq_zero_iff sq hsq_inj]
  refine ⟨g.toRationalMap, inferInstance, fun ⟨e, he⟩ ↦ ?_⟩
  have hhom : e.toPartialMap.hom = e.source.ι ≫ g :=
    (PartialMap.equiv_toPartialMap_iff_of_isSeparated (_ ↘ ⊤_ Scheme) (_ ↘ ⊤_ Scheme)
      (Limits.terminal.hom_ext _ _)).mp (PartialMap.toRationalMap_eq_iff.mp he)
  obtain ⟨x, hx⟩ : (e.source : Set (Spec (.of ℚ[X]))).Nonempty := e.dense_source.nonempty
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxV, hVsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx e.source.isOpen
  have hr0 : r ≠ 0 := by rintro rfl; rw [PrimeSpectrum.basicOpen_zero] at hxV; exact hxV
  let rSym : ℚ[X] := r * r.comp (-Polynomial.X)
  have hrSym0 : rSym ≠ 0 := mul_ne_zero hr0 fun h0 ↦ hr0 <| by
    have h2 : (r.comp (-Polynomial.X)).comp (-Polynomial.X) = r := by
      rw [Polynomial.comp_assoc]; simp
    rw [← h2, h0, Polynomial.zero_comp]
  obtain ⟨q, hq0, hq_eval⟩ := exists_rat_ne_zero_eval_ne_zero hrSym0
  have hq_eval_split : r.eval q * r.eval (-q) ≠ 0 := by
    simpa [rSym, Polynomial.eval_mul, Polynomial.eval_comp] using hq_eval
  let pt (a : ℚ) : Spec (.of ℚ[X]) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom a) ⟨⊥, Ideal.isPrime_bot⟩
  let uPos : e.source.toScheme :=
    ⟨pt q, hVsub (show r.eval q ≠ 0 from left_ne_zero_of_mul hq_eval_split)⟩
  let uNeg : e.source.toScheme :=
    ⟨pt (-q), hVsub (show r.eval (-q) ≠ 0 from right_ne_zero_of_mul hq_eval_split)⟩
  have hg_eq : g (pt q) = g (pt (-q)) := PrimeSpectrum.ext <| Ideal.ext fun p ↦ by
    change (sq p).eval q = 0 ↔ (sq p).eval (-q) = 0
    simp only [hsq_comp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, neg_sq]
  have hcomp_eq : (e.source.ι ≫ g) uPos = (e.source.ι ≫ g) uNeg := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hg_eq
  rw [← hhom] at hcomp_eq
  have hcomp_eq' : e.target.ι (e.iso.hom uPos) = e.target.ι (e.iso.hom uNeg) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]; exact hcomp_eq
  have htarget_eq : e.iso.hom uPos = e.iso.hom uNeg :=
    e.target.ι.isOpenEmbedding.injective hcomp_eq'
  have hsrc_eq : uPos = uNeg := by
    have hinv := congrArg e.iso.inv htarget_eq
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e.iso.hom_inv_id] at hinv
    simpa using hinv
  have hpt_eq : pt q = pt (-q) := congrArg Subtype.val hsrc_eq
  have hmem : (Polynomial.X - Polynomial.C q : ℚ[X]) ∈ (pt q).asIdeal := by
    change Polynomial.eval q (Polynomial.X - Polynomial.C q) = 0; simp
  rw [hpt_eq] at hmem
  have hmem' : Polynomial.eval (-q) (Polynomial.X - Polynomial.C q) = 0 := hmem
  simp at hmem'
  exact hq0 (by linarith)

end Witnesses

end AlgebraicGeometry.Scheme
