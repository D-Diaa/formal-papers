module

public import PaperLib.AlgebraicGeometry.FormalScheme.Affine
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.HasColimits
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.GlueMorphisms

import Mathlib.Topology.Sheaves.Skyscraper
import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Restrict

/-!
# Global Formal Schemes, Affine Formal Open Bases, Gluing, and Scheme Embedding

This module develops global Grothendieck formal schemes as locally ringed spaces covered by affine
formal open subsets, establishes the topological basis characterization and permanence under open
immersions and small categorical coproducts, constructs local morphism gluing and extensionality on
open covers, and embeds the category of ordinary schemes fully and faithfully into formal schemes:

1. **Affine formal opens and global formal schemes**:
   `AlgebraicGeometry.LocallyRingedSpace.affineFormalOpens`,
   `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme`,
   `AlgebraicGeometry.LocallyRingedSpace.isFormalScheme`, and the full subcategory
   `AlgebraicGeometry.FormalScheme` inside `LocallyRingedSpace.{u}`, together with `T₀` separation
   `AlgebraicGeometry.LocallyRingedSpace.t0Space_of_isFormalScheme`.
2. **Topological basis and open-immersion permanence**:
   `TauCeti.FormalScheme.Spf.basicOpen_mem_affineFormalOpens`,
   `TauCeti.FormalScheme.Spf.isBasis_affineFormalOpens`,
   `AlgebraicGeometry.LocallyRingedSpace.isFormalScheme_iff_isBasis_affineFormalOpens`,
   `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme.of_isOpenImmersion`,
   `AlgebraicGeometry.LocallyRingedSpace.instIsFormalSchemeRestrict`, and
   `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme.of_openImmersion_cover`.
3. **Small coproducts, initial formal schemes, local gluing, and scheme embedding**:
   small coproducts and creation/preservation in `AlgebraicGeometry.FormalScheme`, initiality of
   empty formal schemes and `Spf PUnit`, local morphism gluing and extensionality
   (`AlgebraicGeometry.LocallyRingedSpace.glueMorphisms`,
   `AlgebraicGeometry.FormalScheme.glueMorphisms`), the fully faithful functor
   `AlgebraicGeometry.Scheme.toFormalSchemeFunctor`, and separation witnesses.

## Main declarations

* `AlgebraicGeometry.LocallyRingedSpace.affineFormalOpens`,
  `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme`,
  `AlgebraicGeometry.LocallyRingedSpace.isFormalScheme`,
  `AlgebraicGeometry.FormalScheme`
* `TauCeti.FormalScheme.Spf.basicOpen_mem_affineFormalOpens`,
  `TauCeti.FormalScheme.Spf.isBasis_affineFormalOpens`,
  `AlgebraicGeometry.LocallyRingedSpace.isFormalScheme_iff_isBasis_affineFormalOpens`
* `AlgebraicGeometry.LocallyRingedSpace.restrictIsoOfRangeEq`,
  `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme.of_isOpenImmersion`,
  `AlgebraicGeometry.LocallyRingedSpace.IsFormalScheme.of_openImmersion_cover`
* `AlgebraicGeometry.LocallyRingedSpace.instIsClosedUnderColimitsOfShapeDiscreteIsFormalScheme`,
  `AlgebraicGeometry.FormalScheme.instHasColimitsOfShapeDiscrete`,
  `AlgebraicGeometry.FormalScheme.isInitialOfIsEmpty`
* `AlgebraicGeometry.LocallyRingedSpace.hom_ext_of_ofRestrict`,
  `AlgebraicGeometry.LocallyRingedSpace.glueMorphisms`,
  `AlgebraicGeometry.FormalScheme.hom_ext_of_ofRestrict`,
  `AlgebraicGeometry.FormalScheme.glueMorphisms`
* `AlgebraicGeometry.Scheme.toFormalSchemeFunctor`,
  `AlgebraicGeometry.Scheme.toFormalSchemeFunctorFullyFaithful`,
  `AlgebraicGeometry.FormalScheme.exists_not_essImage_toFormalSchemeFunctor`,
  `AlgebraicGeometry.LocallyRingedSpace.exists_nontrivial_not_isFormalScheme`
-/

@[expose] public section

universe w v u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry Topology

/-! ### 1. Open-immersion range comparison and empty locally ringed spaces -/

namespace AlgebraicGeometry.LocallyRingedSpace

/-- Two open immersions of locally ringed spaces into `X` with equal set-theoretic range have
canonically isomorphic sources. -/
noncomputable def restrictIsoOfRangeEq {Y₁ Y₂ X : LocallyRingedSpace.{u}}
    (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [hi₁ : LocallyRingedSpace.IsOpenImmersion i₁]
    [hi₂ : LocallyRingedSpace.IsOpenImmersion i₂]
    (hrange : Set.range i₁.base = Set.range i₂.base) : Y₁ ≅ Y₂ :=
  LocallyRingedSpace.isoOfSheafedSpaceIso <|
    SheafedSpace.isoMk <|
      @PresheafedSpace.IsOpenImmersion.isoOfRangeEq _ _ _ _ _
        i₁.toHom hi₁ i₂.toHom hi₂ hrange

/-- Composing the forward map of `restrictIsoOfRangeEq i₁ i₂ hrange` with `i₂` recovers `i₁`. -/
@[reassoc (attr := simp)]
theorem restrictIsoOfRangeEq_hom_fac {Y₁ Y₂ X : LocallyRingedSpace.{u}}
    (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [hi₁ : LocallyRingedSpace.IsOpenImmersion i₁]
    [hi₂ : LocallyRingedSpace.IsOpenImmersion i₂]
    (hrange : Set.range i₁.base = Set.range i₂.base) :
    (restrictIsoOfRangeEq i₁ i₂ hrange).hom ≫ i₂ = i₁ := by
  apply LocallyRingedSpace.Hom.ext'
  exact @PresheafedSpace.IsOpenImmersion.lift_fac _ _ _ _ _ _ hi₂ _ (le_of_eq hrange)

/-- Composing the inverse map of `restrictIsoOfRangeEq i₁ i₂ hrange` with `i₁` recovers `i₂`. -/
@[reassoc (attr := simp)]
theorem restrictIsoOfRangeEq_inv_fac {Y₁ Y₂ X : LocallyRingedSpace.{u}}
    (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [hi₁ : LocallyRingedSpace.IsOpenImmersion i₁]
    [hi₂ : LocallyRingedSpace.IsOpenImmersion i₂]
    (hrange : Set.range i₁.base = Set.range i₂.base) :
    (restrictIsoOfRangeEq i₁ i₂ hrange).inv ≫ i₁ = i₂ := by
  apply LocallyRingedSpace.Hom.ext'
  exact @PresheafedSpace.IsOpenImmersion.lift_fac _ _ _ _ _ _ hi₁ _ (le_of_eq hrange.symm)

/-- The canonical morphism `∅ ⟶ X` in `LocallyRingedSpace` is an open immersion. -/
theorem isOpenImmersion_emptyTo (X : LocallyRingedSpace.{u}) :
    LocallyRingedSpace.IsOpenImmersion (LocallyRingedSpace.emptyTo X) :=
  have : IsEmpty (∅ : LocallyRingedSpace.{u}).toPresheafedSpace := PEmpty.instIsEmpty
  LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _
    (IsOpenEmbedding.of_isEmpty _) (stalk_iso := fun x ↦ PEmpty.elim x)

/-- Every locally ringed space whose underlying carrier is empty is canonically isomorphic to
`∅`. -/
noncomputable def emptyIsoOfIsEmpty (X : LocallyRingedSpace.{u}) [hX : IsEmpty X] :
    (∅ : LocallyRingedSpace.{u}) ≅ X := by
  have : LocallyRingedSpace.IsOpenImmersion (LocallyRingedSpace.emptyTo X) :=
    isOpenImmersion_emptyTo X
  have : Epi (LocallyRingedSpace.emptyTo X).base := by
    rw [TopCat.epi_iff_surjective]
    intro x
    exact (hX.false x).elim
  have : IsIso (LocallyRingedSpace.emptyTo X) :=
    LocallyRingedSpace.IsOpenImmersion.to_iso (LocallyRingedSpace.emptyTo X)
  exact asIso (LocallyRingedSpace.emptyTo X)

/-- Every empty locally ringed space is an affine formal scheme (isomorphic to `Spf PUnit`). -/
instance instIsAffineFormalSchemeOfIsEmpty (X : LocallyRingedSpace.{u}) [IsEmpty X] :
    X.IsAffineFormalScheme := by
  let S : LocallyRingedSpace.{u} := Spec.locallyRingedSpaceObj (CommRingCat.of PUnit.{u + 1})
  have : IsEmpty S := inferInstanceAs (IsEmpty (PrimeSpectrum PUnit.{u + 1}))
  let e : S ≅ X := (emptyIsoOfIsEmpty S).symm ≪≫ emptyIsoOfIsEmpty X
  exact IsAffineFormalScheme.of_iso e

/-! ### 2. Affine formal opens and global formal schemes -/

/-- The set of affine formal open subsets of a locally ringed space `X`: open subsets `U ⊆ X`
whose restricted locally ringed space `X|_U` is an affine formal scheme. -/
def affineFormalOpens (X : LocallyRingedSpace.{u}) : Set (Opens X) :=
  {U : Opens X | (X.restrict U.isOpenEmbedding).IsAffineFormalScheme}

/-- Explicit definition of `LocallyRingedSpace.affineFormalOpens`. -/
theorem affineFormalOpens_def (X : LocallyRingedSpace.{u}) :
    X.affineFormalOpens = {U : Opens X | (X.restrict U.isOpenEmbedding).IsAffineFormalScheme} :=
  rfl

/-- An open subset `U` of `X` belongs to `X.affineFormalOpens` if and only if the open
restriction `X|_U` is an affine formal scheme. -/
@[simp, grind =]
theorem mem_affineFormalOpens_iff {X : LocallyRingedSpace.{u}} {U : Opens X} :
    U ∈ X.affineFormalOpens ↔ (X.restrict U.isOpenEmbedding).IsAffineFormalScheme :=
  Iff.rfl

/-- The whole space `⊤` is an affine formal open of `X` if and only if `X` is an affine formal
scheme. -/
theorem top_mem_affineFormalOpens_iff (X : LocallyRingedSpace.{u}) :
    (⊤ : Opens X) ∈ X.affineFormalOpens ↔ X.IsAffineFormalScheme :=
  isAffineFormalScheme_iff_of_iso X.restrictTopIso

/-- The empty open subset `⊥` of any locally ringed space `X` is an affine formal open. -/
theorem bot_mem_affineFormalOpens (X : LocallyRingedSpace.{u}) :
    (⊥ : Opens X) ∈ X.affineFormalOpens := by
  rw [mem_affineFormalOpens_iff]
  have : IsEmpty (X.restrict (⊥ : Opens X).isOpenEmbedding) :=
    ⟨fun x ↦ x.2⟩
  infer_instance

/-- A locally ringed space `X` is a formal scheme if every point `x ∈ X` admits an affine formal
open neighborhood `U ∈ X.affineFormalOpens`. -/
class IsFormalScheme (X : LocallyRingedSpace.{u}) : Prop where
  /-- Existence of an affine formal open neighborhood around every point of `X`. -/
  exists_affineFormalOpen : ∀ x : X, ∃ U ∈ X.affineFormalOpens, x ∈ U

/-- Characterization of `IsFormalScheme`: `X` is a formal scheme if and only if every point of `X`
admits an affine formal open neighborhood. -/
@[grind =]
theorem isFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    X.IsFormalScheme ↔ ∀ x : X, ∃ U ∈ X.affineFormalOpens, x ∈ U :=
  ⟨fun h ↦ h.exists_affineFormalOpen, fun h ↦ ⟨h⟩⟩

/-- `X` is a formal scheme if and only if the supremum of its affine formal opens is `⊤`. -/
theorem isFormalScheme_iff_sSup_eq_top (X : LocallyRingedSpace.{u}) :
    X.IsFormalScheme ↔ sSup X.affineFormalOpens = ⊤ := by
  rw [isFormalScheme_iff]
  refine ⟨fun h ↦ Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), fun h x ↦ ?_⟩
  · obtain ⟨U, hU, hxU⟩ := h x
    exact Opens.mem_sSup.mpr ⟨U, hU, hxU⟩
  · have hx : x ∈ sSup X.affineFormalOpens := h.symm ▸ Opens.mem_top x
    exact Opens.mem_sSup.mp hx

/-- On a formal scheme `X`, the indexed supremum of all affine formal open subsets equals `⊤`. -/
theorem IsFormalScheme.iSup_affineFormalOpens_eq_top (X : LocallyRingedSpace.{u})
    [hX : X.IsFormalScheme] :
    ⨆ U : X.affineFormalOpens, (U : Opens X) = ⊤ :=
  (sSup_eq_iSup' X.affineFormalOpens).symm.trans ((isFormalScheme_iff_sSup_eq_top X).mp hX)

namespace IsAffineFormalScheme

/-- Every affine formal scheme is a formal scheme (covered by `⊤`). -/
instance toIsFormalScheme (X : LocallyRingedSpace.{u})
    [hX : X.IsAffineFormalScheme] : X.IsFormalScheme :=
  ⟨fun x ↦ ⟨⊤, (top_mem_affineFormalOpens_iff X).mpr hX, Opens.mem_top x⟩⟩

end IsAffineFormalScheme

namespace IsFormalScheme

/-- Every formal spectrum `Spf A` of an adic ring of finite ideal type is a formal scheme. -/
instance spf (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] : (TauCeti.FormalScheme.Spf A).IsFormalScheme :=
  inferInstance

end IsFormalScheme

/-- Every empty locally ringed space is a formal scheme. -/
instance instIsFormalSchemeOfIsEmpty (X : LocallyRingedSpace.{u}) [IsEmpty X] :
    X.IsFormalScheme :=
  inferInstance

/-- The underlying topological space of every formal scheme is a `T₀` space. -/
theorem t0Space_of_isFormalScheme (X : LocallyRingedSpace.{u}) [hX : X.IsFormalScheme] :
    T0Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := hX.exists_affineFormalOpen x
  have hyU : y ∈ U := (inseparable_iff_specializes_and.mp hxy).2.mem_open U.isOpen hxU
  have : (X.restrict U.isOpenEmbedding).IsAffineFormalScheme := hU
  have hT0U : T0Space (X.restrict U.isOpenEmbedding) :=
    t0Space_of_isAffineFormalScheme (X.restrict U.isOpenEmbedding)
  let u : X.restrict U.isOpenEmbedding := ⟨x, hxU⟩
  let v : X.restrict U.isOpenEmbedding := ⟨y, hyU⟩
  have huv : Inseparable u v := U.isOpenEmbedding.isInducing.inseparable_iff.mp hxy
  exact congrArg Subtype.val (@Inseparable.eq _ _ hT0U u v huv)

/-- The object property on `LocallyRingedSpace` cutting out formal schemes. -/
def isFormalScheme : ObjectProperty LocallyRingedSpace.{u} :=
  fun X ↦ X.IsFormalScheme

/-- A locally ringed space satisfies the object property `isFormalScheme` if and only if it is a
formal scheme. -/
@[simp, grind =]
theorem prop_isFormalScheme_iff (X : LocallyRingedSpace.{u}) :
    isFormalScheme X ↔ X.IsFormalScheme :=
  Iff.rfl

end AlgebraicGeometry.LocallyRingedSpace

namespace AlgebraicGeometry

/-- The category of formal schemes, realized as the full subcategory of `LocallyRingedSpace`
spanned by objects satisfying `LocallyRingedSpace.IsFormalScheme`. -/
abbrev FormalScheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory LocallyRingedSpace.isFormalScheme.{u}

namespace FormalScheme

/-- Underlying locally ringed space of a formal scheme, supporting coercion to `Type u`. -/
@[reducible]
def carrier (X : FormalScheme.{u}) : Type u :=
  X.obj

attribute [coe] carrier

/-- Coercion of a formal scheme to its underlying point type. -/
instance instCoeSort : CoeSort FormalScheme.{u} (Type u) :=
  ⟨carrier⟩

/-- Topology on the underlying carrier of a formal scheme. -/
instance instTopologicalSpace (X : FormalScheme.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace X.obj)

/-- The underlying locally ringed space of any bundled `FormalScheme` satisfies
`IsFormalScheme`. -/
instance instIsFormalSchemeObj (X : FormalScheme.{u}) : X.obj.IsFormalScheme :=
  X.property

/-- Construct a bundled `FormalScheme` from a locally ringed space with `[X.IsFormalScheme]`. -/
def of (X : LocallyRingedSpace.{u}) [X.IsFormalScheme] : FormalScheme.{u} :=
  ⟨X, (LocallyRingedSpace.prop_isFormalScheme_iff X).mpr inferInstance⟩

/-- Explicit definition of `FormalScheme.of`. -/
theorem of_def (X : LocallyRingedSpace.{u}) [X.IsFormalScheme] :
    of X = ⟨X, (LocallyRingedSpace.prop_isFormalScheme_iff X).mpr inferInstance⟩ :=
  rfl

/-- The underlying locally ringed space of `FormalScheme.of X` is `X`. -/
@[simp, grind =]
theorem of_obj (X : LocallyRingedSpace.{u}) [X.IsFormalScheme] :
    (of X).obj = X :=
  rfl

end FormalScheme

end AlgebraicGeometry

/-! ### 3. Basis of affine formal opens and permanence under open immersions -/

namespace TauCeti.FormalScheme.Spf

/-- For an adic ring `A` of finite ideal type and `f ∈ A`, the distinguished basic open subset
`D(f) ⊆ Spf A` is an affine formal open of `Spf A`, isomorphic to `Spf(A_{f})`. -/
theorem basicOpen_mem_affineFormalOpens {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] (f : A) :
    (basicOpen f : Opens (Spf A)) ∈ (Spf A).affineFormalOpens :=
  LocallyRingedSpace.IsAffineFormalScheme.of_iso (restrictBasicOpenIso f).symm

/-- For any adic ring `A` of finite ideal type, the affine formal opens of `Spf A` form a basis for
its topology. -/
theorem isBasis_affineFormalOpens (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsAdicRing A] :
    Opens.IsBasis (Spf A).affineFormalOpens := by
  rw [Opens.isBasis_iff_nbhd]
  intro W p hpW
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfW⟩ := (Opens.isBasis_iff_nbhd.mp isBasis_basicOpen) hpW
  exact ⟨basicOpen f, basicOpen_mem_affineFormalOpens f, hpf, hfW⟩

end TauCeti.FormalScheme.Spf

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A locally ringed space `X` is a formal scheme if and only if its affine formal opens
`X.affineFormalOpens` form a topological basis of `X`. -/
theorem isFormalScheme_iff_isBasis_affineFormalOpens (X : LocallyRingedSpace.{u}) :
    X.IsFormalScheme ↔ Opens.IsBasis X.affineFormalOpens := by
  refine ⟨fun hX ↦ ?_, fun hB ↦ ⟨fun x ↦ ?_⟩⟩
  · rw [Opens.isBasis_iff_nbhd]
    intro W x hxW
    obtain ⟨U, hUaff, hxU⟩ := hX.exists_affineFormalOpen x
    rw [mem_affineFormalOpens_iff, isAffineFormalScheme_iff] at hUaff
    obtain ⟨A, hCR, hTS, hTR, hAdic, ⟨e⟩⟩ := hUaff
    let u0 : X.restrict U.isOpenEmbedding := ⟨x, hxU⟩
    let i_U : X.restrict U.isOpenEmbedding ⟶ X := X.ofRestrict U.isOpenEmbedding
    have hi_U_open : IsOpenEmbedding i_U.base := U.isOpenEmbedding
    let W_U : Opens (X.restrict U.isOpenEmbedding) := (Opens.map i_U.base).obj W
    have hu0_WU : u0 ∈ W_U := hxW
    let W_Spf : Opens (TauCeti.FormalScheme.Spf A) := (Opens.map e.inv.base).obj W_U
    have hp_WSpf : e.hom.base u0 ∈ W_Spf := by
      change e.inv.base (e.hom.base u0) ∈ W_U
      rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
      exact hu0_WU
    obtain ⟨V_Spf, hV_Spf_aff, hp_VSpf, hV_Spf_le⟩ :=
      (Opens.isBasis_iff_nbhd.mp (TauCeti.FormalScheme.Spf.isBasis_affineFormalOpens A)) hp_WSpf
    let V_U : Opens (X.restrict U.isOpenEmbedding) := (Opens.map e.hom.base).obj V_Spf
    let V : Opens X := hi_U_open.functor.obj V_U
    have hxV : x ∈ V := ⟨u0, hp_VSpf, rfl⟩
    have hVW : V ≤ W := by
      rintro _ ⟨u, hu, rfl⟩
      have hu_inv : e.inv.base (e.hom.base u) ∈ W_U := hV_Spf_le hu
      rw [LocallyRingedSpace.iso_hom_base_inv_base_apply] at hu_inv
      exact hu_inv
    refine ⟨V, ?_, hxV, hVW⟩
    rw [mem_affineFormalOpens_iff]
    let j1 : (TauCeti.FormalScheme.Spf A).restrict V_Spf.isOpenEmbedding ⟶ X :=
      (TauCeti.FormalScheme.Spf A).ofRestrict V_Spf.isOpenEmbedding ≫ e.inv ≫ i_U
    let j2 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
    have : LocallyRingedSpace.IsOpenImmersion j1 := inferInstance
    have : LocallyRingedSpace.IsOpenImmersion j2 := inferInstance
    have hrange : Set.range j1.base = Set.range j2.base := by
      ext z
      simp only [j1, j2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
        Set.mem_range]
      constructor
      · rintro ⟨q, rfl⟩
        have hq : e.hom.base (e.inv.base q.1) ∈ V_Spf := by
          rw [LocallyRingedSpace.iso_inv_base_hom_base_apply]
          exact q.2
        exact ⟨⟨i_U.base (e.inv.base q.1), ⟨e.inv.base q.1, hq, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
        refine ⟨⟨e.hom.base u, hu⟩, ?_⟩
        change i_U.base (e.inv.base (e.hom.base u)) = i_U.base u
        rw [LocallyRingedSpace.iso_hom_base_inv_base_apply]
    have : ((TauCeti.FormalScheme.Spf A).restrict V_Spf.isOpenEmbedding).IsAffineFormalScheme :=
      hV_Spf_aff
    exact IsAffineFormalScheme.of_iso (restrictIsoOfRangeEq j1 j2 hrange)
  · obtain ⟨U, hU, hxU, -⟩ := (Opens.isBasis_iff_nbhd.mp hB) (Opens.mem_top x)
    exact ⟨U, hU, hxU⟩

/-- On any affine formal scheme `X`, the affine formal opens form a topological basis. -/
theorem IsAffineFormalScheme.isBasis_affineFormalOpens (X : LocallyRingedSpace.{u})
    [X.IsAffineFormalScheme] : Opens.IsBasis X.affineFormalOpens :=
  (isFormalScheme_iff_isBasis_affineFormalOpens X).mp inferInstance

/-- If `j : Y ⟶ X` is an open immersion of locally ringed spaces into a formal scheme `X`, then
`Y` is a formal scheme. -/
theorem IsFormalScheme.of_isOpenImmersion {Y X : LocallyRingedSpace.{u}} (j : Y ⟶ X)
    [hj : LocallyRingedSpace.IsOpenImmersion j] [hX : X.IsFormalScheme] :
    Y.IsFormalScheme := by
  refine ⟨fun y ↦ ?_⟩
  have hB : Opens.IsBasis X.affineFormalOpens :=
    (isFormalScheme_iff_isBasis_affineFormalOpens X).mp hX
  let U_j : Opens X := ⟨Set.range j.base, hj.base_open.isOpen_range⟩
  have hjy : j.base y ∈ U_j := ⟨y, rfl⟩
  obtain ⟨V, hVaff, hjyV, hVle⟩ := (Opens.isBasis_iff_nbhd.mp hB) hjy
  let V0 : Opens Y := (Opens.map j.base).obj V
  have hyV0 : y ∈ V0 := hjyV
  refine ⟨V0, ?_, hyV0⟩
  rw [mem_affineFormalOpens_iff]
  let i1 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
  let i2 : Y.restrict V0.isOpenEmbedding ⟶ X := Y.ofRestrict V0.isOpenEmbedding ≫ j
  have : LocallyRingedSpace.IsOpenImmersion i1 := inferInstance
  have : LocallyRingedSpace.IsOpenImmersion i2 := inferInstance
  have hrange : Set.range i1.base = Set.range i2.base := by
    ext x
    simp only [i1, i2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
      Set.mem_range]
    constructor
    · rintro ⟨⟨x, hxV⟩, rfl⟩
      obtain ⟨y', rfl⟩ := hVle hxV
      exact ⟨⟨y', hxV⟩, rfl⟩
    · rintro ⟨⟨y', hy'⟩, rfl⟩
      exact ⟨⟨j.base y', hy'⟩, rfl⟩
  have : (X.restrict V.isOpenEmbedding).IsAffineFormalScheme := hVaff
  exact IsAffineFormalScheme.of_iso (restrictIsoOfRangeEq i1 i2 hrange)

/-- Every open restriction `X|_U` of a formal scheme `X` is a formal scheme. -/
instance instIsFormalSchemeRestrict (X : LocallyRingedSpace.{u}) [X.IsFormalScheme]
    (U : Opens X) : (X.restrict U.isOpenEmbedding).IsFormalScheme :=
  IsFormalScheme.of_isOpenImmersion (X.ofRestrict U.isOpenEmbedding)

/-- Open cover criterion: if a locally ringed space `X` is covered by a family of open immersions
`j i : U i ⟶ X` whose sources `U i` are formal schemes, then `X` is a formal scheme. -/
theorem IsFormalScheme.of_openImmersion_cover {ι : Type*} {U : ι → LocallyRingedSpace.{u}}
    {X : LocallyRingedSpace.{u}} (j : ∀ i, U i ⟶ X)
    [hj : ∀ i, LocallyRingedSpace.IsOpenImmersion (j i)]
    [hU : ∀ i, (U i).IsFormalScheme]
    (hcov : ∀ x : X, ∃ (i : ι) (u : U i), (j i).base u = x) :
    X.IsFormalScheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨i, u, rfl⟩ := hcov x
  obtain ⟨W, hWaff, huW⟩ := (hU i).exists_affineFormalOpen u
  let V : Opens X := (hj i).base_open.functor.obj W
  have hjuV : (j i).base u ∈ V := ⟨u, huW, rfl⟩
  refine ⟨V, ?_, hjuV⟩
  rw [mem_affineFormalOpens_iff]
  let i1 : (U i).restrict W.isOpenEmbedding ⟶ X := (U i).ofRestrict W.isOpenEmbedding ≫ j i
  let i2 : X.restrict V.isOpenEmbedding ⟶ X := X.ofRestrict V.isOpenEmbedding
  have : LocallyRingedSpace.IsOpenImmersion i1 := inferInstance
  have : LocallyRingedSpace.IsOpenImmersion i2 := inferInstance
  have hrange : Set.range i1.base = Set.range i2.base := by
    ext z
    simp only [i1, i2, LocallyRingedSpace.comp_base, TopCat.coe_comp, Function.comp_apply,
      Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨(j i).base w.1, ⟨w.1, w.2, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨w, hw, rfl⟩⟩, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  have : ((U i).restrict W.isOpenEmbedding).IsAffineFormalScheme := hWaff
  exact IsAffineFormalScheme.of_iso (restrictIsoOfRangeEq i1 i2 hrange)

/-- Being a formal scheme transfers along isomorphisms in `LocallyRingedSpace`. -/
theorem IsFormalScheme.of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) [X.IsFormalScheme] :
    Y.IsFormalScheme :=
  IsFormalScheme.of_isOpenImmersion e.inv

/-- Isomorphic locally ringed spaces are simultaneously formal schemes. -/
theorem isFormalScheme_iff_of_iso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) :
    X.IsFormalScheme ↔ Y.IsFormalScheme :=
  ⟨fun _ ↦ IsFormalScheme.of_iso e, fun _ ↦ IsFormalScheme.of_iso e.symm⟩

/-- `LocallyRingedSpace.isFormalScheme` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsFormalScheme :
    isFormalScheme.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := @IsFormalScheme.of_iso _ _ e hX

/-! ### 4. Small coproducts of formal schemes and initial formal schemes -/

/-- Each coproduct injection into a small-indexed coproduct in `LocallyRingedSpace` is an open
immersion. -/
instance instIsOpenImmersionColimitDiscreteι {ι : Type v} [Small.{u} ι]
    (F : Discrete ι ⥤ LocallyRingedSpace.{u}) (i : Discrete ι) :
    LocallyRingedSpace.IsOpenImmersion (colimit.ι F i) := by
  change SheafedSpace.IsOpenImmersion (LocallyRingedSpace.forgetToSheafedSpace.map (colimit.ι F i))
  have h := ι_preservesColimitIso_inv LocallyRingedSpace.forgetToSheafedSpace F i
  rw [← h]
  have : SheafedSpace.IsOpenImmersion
      (colimit.ι (F ⋙ LocallyRingedSpace.forgetToSheafedSpace) i) := inferInstance
  have : SheafedSpace.IsOpenImmersion
      (preservesColimitIso LocallyRingedSpace.forgetToSheafedSpace F).inv :=
    PresheafedSpace.IsOpenImmersion.ofIsIso _
  exact PresheafedSpace.IsOpenImmersion.comp _ _

/-- The coproduct injections of a small-indexed coproduct in `LocallyRingedSpace` are jointly
surjective on underlying points. -/
theorem colimit_discrete_exists_rep {ι : Type v} [Small.{u} ι]
    (F : Discrete ι ⥤ LocallyRingedSpace.{u})
    (x : (colimit (C := LocallyRingedSpace.{u}) F : Type u)) :
    ∃ (i : Discrete ι) (y : F.obj i), (colimit.ι F i).base y = x := by
  let e := preservesColimitIso LocallyRingedSpace.forgetToSheafedSpace F
  let x' : colimit (C := SheafedSpace.{u + 1, u, u} CommRingCat.{u})
      (F ⋙ LocallyRingedSpace.forgetToSheafedSpace) := e.hom.hom.base x
  obtain ⟨i, y, hy⟩ := SheafedSpace.colimit_exists_rep
    (F ⋙ LocallyRingedSpace.forgetToSheafedSpace) x'
  refine ⟨i, y, ?_⟩
  have h := ι_preservesColimitIso_inv LocallyRingedSpace.forgetToSheafedSpace F i
  have happ : e.inv.hom.base
      ((colimit.ι (F ⋙ LocallyRingedSpace.forgetToSheafedSpace) i).hom.base y) =
      (colimit.ι F i).base y :=
    ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.base) h) y
  rw [← happ, hy]
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.base) e.hom_inv_id) x

/-- Any small-indexed categorical coproduct of formal schemes in `LocallyRingedSpace` is a formal
scheme. -/
instance instIsFormalSchemeColimitDiscrete {ι : Type v} [Small.{u} ι]
    (F : Discrete ι ⥤ LocallyRingedSpace.{u}) [∀ i, (F.obj i).IsFormalScheme] :
    (colimit (C := LocallyRingedSpace.{u}) F).IsFormalScheme :=
  IsFormalScheme.of_openImmersion_cover (fun i : Discrete ι ↦ colimit.ι F i)
    (colimit_discrete_exists_rep F)

/-- `LocallyRingedSpace.isFormalScheme` is closed under small coproducts. -/
instance instIsClosedUnderColimitsOfShapeDiscreteIsFormalScheme (ι : Type v) [Small.{u} ι] :
    isFormalScheme.{u}.IsClosedUnderColimitsOfShape (Discrete ι) :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun _ ⟨F, hF⟩ ↦
    @instIsFormalSchemeColimitDiscrete ι _ F hF

/-! ### 5. Local morphism gluing and extensionality on open covers -/

section Gluing

variable {X Y : LocallyRingedSpace.{u}} {ι : Type w} (U : ι → Opens X)

/-- Two morphisms `g, g' : X ⟶ Y` of locally ringed spaces that restrict to the same morphism on
each open subset `U i` of an open cover of `X` are equal. -/
theorem hom_ext_of_ofRestrict (hU : ⨆ i, U i = ⊤) {g g' : X ⟶ Y}
    (h : ∀ i, X.ofRestrict (U i).isOpenEmbedding ≫ g = X.ofRestrict (U i).isOpenEmbedding ≫ g') :
    g = g' :=
  LocallyRingedSpace.Hom.ext' <|
    PresheafedSpace.hom_ext_of_ofRestrict X.IsSheaf U hU fun i ↦ congrArg Hom.toHom (h i)

/-- Compatibility of open-cover morphisms in `LocallyRingedSpace` descends to
`PresheafedSpace CommRingCat`. -/
theorem hf_toPresheafedSpace
    (f : ∀ i, X.restrict (U i).isOpenEmbedding ⟶ Y)
    (hf : ∀ i j,
      pullback.fst (X.ofRestrict (U i).isOpenEmbedding) (X.ofRestrict (U j).isOpenEmbedding) ≫
        f i = pullback.snd _ _ ≫ f j) (i j : ι) :
    pullback.fst (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding)
        (X.toPresheafedSpace.ofRestrict (U j).isOpenEmbedding) ≫ (f i).toHom =
      pullback.snd _ _ ≫ (f j).toHom := by
  let F := LocallyRingedSpace.forgetToSheafedSpace.{u} ⋙ SheafedSpace.forgetToPresheafedSpace
  let isoP := PreservesPullback.iso F (X.ofRestrict (U i).isOpenEmbedding)
    (X.ofRestrict (U j).isOpenEmbedding)
  have hfst : isoP.hom ≫ pullback.fst _ _ =
      F.map (pullback.fst (X.ofRestrict (U i).isOpenEmbedding)
        (X.ofRestrict (U j).isOpenEmbedding)) :=
    PreservesPullback.iso_hom_fst F (X.ofRestrict (U i).isOpenEmbedding)
      (X.ofRestrict (U j).isOpenEmbedding)
  have hsnd : isoP.hom ≫ pullback.snd _ _ =
      F.map (pullback.snd (X.ofRestrict (U i).isOpenEmbedding)
        (X.ofRestrict (U j).isOpenEmbedding)) :=
    PreservesPullback.iso_hom_snd F (X.ofRestrict (U i).isOpenEmbedding)
      (X.ofRestrict (U j).isOpenEmbedding)
  have hmap := congrArg F.map (hf i j)
  rw [Functor.map_comp, Functor.map_comp, ← hfst, ← hsnd, Category.assoc, Category.assoc] at hmap
  exact (cancel_epi isoP.hom).mp hmap

/-- Any family of morphisms `f i : X.restrict (U i).isOpenEmbedding ⟶ Y` on an open cover of a
locally ringed space `X` agreeing on pairwise pullbacks glues to a morphism `X ⟶ Y`. -/
noncomputable def glueMorphisms (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, X.restrict (U i).isOpenEmbedding ⟶ Y)
    (hf : ∀ i j,
      pullback.fst (X.ofRestrict (U i).isOpenEmbedding) (X.ofRestrict (U j).isOpenEmbedding) ≫
        f i = pullback.snd _ _ ≫ f j) :
    X ⟶ Y where
  toHom := PresheafedSpace.glueMorphisms X.IsSheaf U hU (fun i ↦ (f i).toHom)
    (hf_toPresheafedSpace U f hf)
  prop x := by
    let g0 := PresheafedSpace.glueMorphisms X.IsSheaf U hU (fun i ↦ (f i).toHom)
      (hf_toPresheafedSpace U f hf)
    have hx_top : x ∈ (⊤ : Opens X) := Opens.mem_top x
    rw [← hU, Opens.mem_iSup] at hx_top
    obtain ⟨i, hxi⟩ := hx_top
    let u : X.toPresheafedSpace.restrict (U i).isOpenEmbedding := ⟨x, hxi⟩
    have hfac := PresheafedSpace.ofRestrict_glueMorphisms X.IsSheaf U hU
      (fun k ↦ (f k).toHom) (hf_toPresheafedSpace U f hf) i
    have hstalk := PresheafedSpace.stalkMap.congr_hom
      (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding ≫ g0) (f i).toHom hfac u
    rw [PresheafedSpace.stalkMap.comp] at hstalk
    have hpt : (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding ≫ g0).base u =
        (f i).toHom.base u := congrArg (fun k ↦ k.base u) hfac
    let eqHom : Y.presheaf.stalk ((X.toPresheafedSpace.ofRestrict
        (U i).isOpenEmbedding ≫ g0).base u) ⟶ Y.presheaf.stalk ((f i).toHom.base u) :=
      eqToHom (congrArg Y.presheaf.stalk hpt)
    have : IsLocalHom eqHom.hom := isLocalHom_of_isIso eqHom
    have : IsLocalHom ((f i).toHom.stalkMap u).hom := (f i).prop u
    have : IsLocalHom (eqHom ≫ (f i).toHom.stalkMap u).hom :=
      RingHom.isLocalHom_comp _ _
    have hcomp_loc : IsLocalHom ((g0.stalkMap ((X.toPresheafedSpace.ofRestrict
        (U i).isOpenEmbedding).base u) ≫
        (X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding).stalkMap u).hom) := by
      rwa [hstalk]
    exact @isLocalHom_of_comp _ _ _ _ _ _
      (g0.stalkMap x).hom
      ((X.toPresheafedSpace.ofRestrict (U i).isOpenEmbedding).stalkMap u).hom
      hcomp_loc

/-- Restricting `LocallyRingedSpace.glueMorphisms U hU f hf` along the open immersion for `U i`
recovers `f i`. -/
@[reassoc (attr := simp)]
theorem ofRestrict_glueMorphisms (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, X.restrict (U i).isOpenEmbedding ⟶ Y)
    (hf : ∀ i j,
      pullback.fst (X.ofRestrict (U i).isOpenEmbedding) (X.ofRestrict (U j).isOpenEmbedding) ≫
        f i = pullback.snd _ _ ≫ f j) (i : ι) :
    X.ofRestrict (U i).isOpenEmbedding ≫ glueMorphisms U hU f hf = f i :=
  LocallyRingedSpace.Hom.ext' <|
    PresheafedSpace.ofRestrict_glueMorphisms X.IsSheaf U hU (fun k ↦ (f k).toHom)
      (hf_toPresheafedSpace U f hf) i

end Gluing

end AlgebraicGeometry.LocallyRingedSpace

/-! ### 6. Categorical coproducts, initiality, and gluing in `FormalScheme` -/

namespace AlgebraicGeometry.FormalScheme

/-- The category `FormalScheme` admits all small coproducts. -/
instance instHasColimitsOfShapeDiscrete (ι : Type v) [Small.{u} ι] :
    HasColimitsOfShape (Discrete ι) FormalScheme.{u} :=
  hasColimitsOfShape_of_closedUnderColimits (Discrete ι) LocallyRingedSpace.isFormalScheme.{u}

/-- The forgetful inclusion `FormalScheme ⥤ LocallyRingedSpace` creates all small coproducts. -/
noncomputable instance instCreatesColimitsOfShapeDiscreteInclusion (ι : Type v) [Small.{u} ι] :
    CreatesColimitsOfShape (Discrete ι) LocallyRingedSpace.isFormalScheme.{u}.ι :=
  createsColimitsOfShapeFullSubcategoryInclusion (Discrete ι)
    LocallyRingedSpace.isFormalScheme.{u}

/-- The forgetful inclusion `FormalScheme ⥤ LocallyRingedSpace` preserves all small coproducts. -/
instance instPreservesColimitsOfShapeDiscreteInclusion (ι : Type v) [Small.{u} ι] :
    PreservesColimitsOfShape (Discrete ι) LocallyRingedSpace.isFormalScheme.{u}.ι :=
  inferInstance

/-- Any formal scheme with empty underlying space is an initial object in `FormalScheme`. -/
noncomputable def isInitialOfIsEmpty (X : FormalScheme.{u}) [IsEmpty X] : IsInitial X := by
  have hEmptyObj : IsEmpty X.obj := ‹IsEmpty X›
  let hInitLRS : IsInitial X.obj :=
    LocallyRingedSpace.emptyIsInitial.ofIso (LocallyRingedSpace.emptyIsoOfIsEmpty X.obj)
  exact IsInitial.ofUniqueHom
    (fun Y ↦ ObjectProperty.homMk (hInitLRS.to Y.obj))
    (fun Y m ↦ ObjectProperty.hom_ext _ (hInitLRS.hom_ext m.hom (hInitLRS.to Y.obj)))

/-- `Spf PUnit` (with the discrete topology on `PUnit`) is an initial formal scheme. -/
noncomputable def spfPUnitIsInitial :
    IsInitial (of (TauCeti.FormalScheme.Spf
      (TauCeti.AdicTopCommRingCat.ofDiscrete PUnit.{u + 1}))) := by
  let R := TauCeti.AdicTopCommRingCat.ofDiscrete PUnit.{u + 1}
  have hSubR : Subsingleton R := by
    rw [TauCeti.AdicTopCommRingCat.coe_ofDiscrete]
    infer_instance
  have hcar : TauCeti.FormalScheme.Spf.carrier R = ∅ :=
    (TauCeti.FormalScheme.Spf.carrier_eq_empty_iff
      (TauCeti.IsAdicRing.ideal_spec R).2.1).mpr
      ((Ideal.eq_top_iff_one _).mpr (Subsingleton.elim (0 : R) (1 : R) ▸ Ideal.zero_mem _))
  have : IsEmpty (of (TauCeti.FormalScheme.Spf R)) := by
    refine ⟨fun (p : TauCeti.FormalScheme.Spf.carrier R) ↦ ?_⟩
    exact (congrArg (p.1 ∈ ·) hcar).mp p.2
  exact isInitialOfIsEmpty _

/-- Open restriction of a bundled formal scheme `X` to an open subset `U ⊆ X`. -/
noncomputable def restrictOpen (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    FormalScheme.{u} :=
  of (X.obj.restrict U.isOpenEmbedding)

/-- Explicit definition of `FormalScheme.restrictOpen`. -/
theorem restrictOpen_def (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    X.restrictOpen U = of (X.obj.restrict U.isOpenEmbedding) :=
  rfl

/-- The underlying locally ringed space of `X.restrictOpen U` is
`X.obj.restrict U.isOpenEmbedding`. -/
@[simp, grind =]
theorem restrictOpen_obj (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    (X.restrictOpen U).obj = X.obj.restrict U.isOpenEmbedding :=
  rfl

/-- Canonical open-immersion morphism `X.restrictOpen U ⟶ X` in `FormalScheme`. -/
noncomputable def ofRestrictOpen (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    X.restrictOpen U ⟶ X :=
  ObjectProperty.homMk (X.obj.ofRestrict U.isOpenEmbedding)

/-- Explicit definition of `FormalScheme.ofRestrictOpen`. -/
theorem ofRestrictOpen_def (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    X.ofRestrictOpen U = ObjectProperty.homMk (X.obj.ofRestrict U.isOpenEmbedding) :=
  rfl

/-- The underlying locally ringed space morphism of `X.ofRestrictOpen U` is
`X.obj.ofRestrict U.isOpenEmbedding`. -/
@[simp, grind =]
theorem ofRestrictOpen_hom (X : FormalScheme.{u}) (U : Opens X.obj.toTopCat) :
    (X.ofRestrictOpen U).hom = X.obj.ofRestrict U.isOpenEmbedding :=
  rfl

/-- Morphisms in `FormalScheme` are determined locally on any open cover. -/
theorem hom_ext_of_ofRestrict {X Y : FormalScheme.{u}} {ι : Type w}
    (U : ι → Opens X.obj.toTopCat) (hU : ⨆ i, U i = ⊤) {g g' : X ⟶ Y}
    (h : ∀ i, X.ofRestrictOpen (U i) ≫ g = X.ofRestrictOpen (U i) ≫ g') :
    g = g' :=
  ObjectProperty.hom_ext _ <|
    LocallyRingedSpace.hom_ext_of_ofRestrict U hU fun i ↦ congrArg InducedCategory.Hom.hom (h i)

/-- Compatible morphisms `f i : X.restrictOpen (U i) ⟶ Y` of formal schemes on an open cover glue
to a morphism `X ⟶ Y` in `FormalScheme`. -/
noncomputable def glueMorphisms {X Y : FormalScheme.{u}} {ι : Type w}
    (U : ι → Opens X.obj.toTopCat) (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, X.restrictOpen (U i) ⟶ Y)
    (hf : ∀ i j,
      pullback.fst (X.obj.ofRestrict (U i).isOpenEmbedding)
          (X.obj.ofRestrict (U j).isOpenEmbedding) ≫ (f i).hom =
        pullback.snd (X.obj.ofRestrict (U i).isOpenEmbedding)
          (X.obj.ofRestrict (U j).isOpenEmbedding) ≫ (f j).hom) :
    X ⟶ Y :=
  ObjectProperty.homMk (LocallyRingedSpace.glueMorphisms U hU (fun i ↦ (f i).hom) hf)

/-- Restricting `FormalScheme.glueMorphisms U hU f hf` along `X.ofRestrictOpen (U i)` recovers
`f i`. -/
@[reassoc (attr := simp)]
theorem ofRestrict_glueMorphisms {X Y : FormalScheme.{u}} {ι : Type w}
    (U : ι → Opens X.obj.toTopCat) (hU : ⨆ i, U i = ⊤)
    (f : ∀ i, X.restrictOpen (U i) ⟶ Y)
    (hf : ∀ i j,
      pullback.fst (X.obj.ofRestrict (U i).isOpenEmbedding)
          (X.obj.ofRestrict (U j).isOpenEmbedding) ≫ (f i).hom =
        pullback.snd (X.obj.ofRestrict (U i).isOpenEmbedding)
          (X.obj.ofRestrict (U j).isOpenEmbedding) ≫ (f j).hom) (i : ι) :
    X.ofRestrictOpen (U i) ≫ glueMorphisms U hU f hf = f i :=
  ObjectProperty.hom_ext _ (LocallyRingedSpace.ofRestrict_glueMorphisms U hU (fun k ↦ (f k).hom)
    hf i)

end AlgebraicGeometry.FormalScheme

/-! ### 7. Embedding of ordinary schemes into formal schemes and separation witnesses -/

namespace AlgebraicGeometry.Scheme

/-- For every scheme `X`, its underlying locally ringed space `X.toLocallyRingedSpace` is a formal
scheme. -/
instance instIsFormalSchemeToLocallyRingedSpace (X : Scheme.{u}) :
    X.toLocallyRingedSpace.IsFormalScheme := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, R, ⟨e⟩⟩ := X.local_affine x
  refine ⟨U.1, ?_, U.2⟩
  rw [LocallyRingedSpace.mem_affineFormalOpens_iff]
  have : (Spec.toLocallyRingedSpace.obj (op R)).IsAffineFormalScheme :=
    LocallyRingedSpace.IsAffineFormalScheme.specLocallyRingedSpaceObj R
  exact LocallyRingedSpace.IsAffineFormalScheme.of_iso e.symm

/-- The canonical functor embedding ordinary schemes into `FormalScheme`. -/
def toFormalSchemeFunctor : Scheme.{u} ⥤ FormalScheme.{u} :=
  LocallyRingedSpace.isFormalScheme.{u}.lift Scheme.forgetToLocallyRingedSpace
    fun X ↦ (LocallyRingedSpace.prop_isFormalScheme_iff X.toLocallyRingedSpace).mpr inferInstance

/-- Explicit definition of `Scheme.toFormalSchemeFunctor`. -/
theorem toFormalSchemeFunctor_def :
    toFormalSchemeFunctor.{u} =
      LocallyRingedSpace.isFormalScheme.{u}.lift Scheme.forgetToLocallyRingedSpace
        fun X ↦ (LocallyRingedSpace.prop_isFormalScheme_iff
          X.toLocallyRingedSpace).mpr inferInstance :=
  rfl

/-- The underlying locally ringed space of `Scheme.toFormalSchemeFunctor.obj X` is
`X.toLocallyRingedSpace`. -/
@[simp, grind =]
theorem toFormalSchemeFunctor_obj_obj (X : Scheme.{u}) :
    (toFormalSchemeFunctor.obj X).obj = X.toLocallyRingedSpace :=
  rfl

/-- The underlying locally ringed space morphism of `Scheme.toFormalSchemeFunctor.map f` is
`f.toLRSHom`. -/
@[simp, grind =]
theorem toFormalSchemeFunctor_map_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (toFormalSchemeFunctor.map f).hom = f.toLRSHom :=
  rfl

/-- Composing `Scheme.toFormalSchemeFunctor` with the forgetful inclusion into `LocallyRingedSpace`
recovers `Scheme.forgetToLocallyRingedSpace`. -/
theorem toFormalSchemeFunctor_comp_ι :
    toFormalSchemeFunctor.{u} ⋙ LocallyRingedSpace.isFormalScheme.{u}.ι =
      Scheme.forgetToLocallyRingedSpace :=
  rfl

/-- The embedding functor `Scheme.toFormalSchemeFunctor` is fully faithful. -/
def toFormalSchemeFunctorFullyFaithful : toFormalSchemeFunctor.{u}.FullyFaithful where
  preimage f := Scheme.Hom.mk f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `Scheme.toFormalSchemeFunctor` is full. -/
instance instFullToFormalSchemeFunctor : toFormalSchemeFunctor.{u}.Full :=
  toFormalSchemeFunctorFullyFaithful.full

/-- `Scheme.toFormalSchemeFunctor` is faithful. -/
instance instFaithfulToFormalSchemeFunctor : toFormalSchemeFunctor.{u}.Faithful :=
  toFormalSchemeFunctorFullyFaithful.faithful

end AlgebraicGeometry.Scheme

namespace TauCeti.FormalScheme

/-- Every value of `TauCeti.FormalScheme.spfFunctor` is a formal scheme. -/
instance instIsFormalSchemeSpfFunctorObj (R : TauCeti.AdicTopCommRingCat.{u}ᵒᵖ) :
    (spfFunctor.obj R).IsFormalScheme := by
  rw [spfFunctor_obj]
  infer_instance

end TauCeti.FormalScheme

namespace AlgebraicGeometry.FormalScheme

/-- Over any field `k`, the formal spectrum `Spf(k⟦X⟧)` (viewed as an object of `FormalScheme`)
does not lie in the essential image of `Scheme.toFormalSchemeFunctor`. -/
theorem not_essImage_toFormalSchemeFunctor_spfPowerSeries (k : Type u) [Field k] :
    ¬ Scheme.toFormalSchemeFunctor.{u}.essImage
      (of (TauCeti.FormalScheme.spfFunctor.obj (op (PowerSeries.adicTopCommRingCat k)))) := by
  rintro ⟨S, ⟨e⟩⟩
  exact PowerSeries.not_exists_scheme_iso_spf_powerSeries k
    ⟨S, ⟨LocallyRingedSpace.isFormalScheme.{u}.ι.mapIso e⟩⟩

/-- For any field `k`, there exists a formal scheme (`Spf(k⟦X⟧)`) outside the essential image of
`Scheme.toFormalSchemeFunctor`. -/
theorem exists_not_essImage_toFormalSchemeFunctor (k : Type u) [Field k] :
    ∃ X : FormalScheme.{u}, ¬ Scheme.toFormalSchemeFunctor.{u}.essImage X :=
  ⟨of (TauCeti.FormalScheme.spfFunctor.obj (op (PowerSeries.adicTopCommRingCat k))),
    not_essImage_toFormalSchemeFunctor_spfPowerSeries k⟩

end AlgebraicGeometry.FormalScheme

namespace AlgebraicGeometry.LocallyRingedSpace

private inductive IndiscreteTwoPt : Type
  | fst : IndiscreteTwoPt
  | snd : IndiscreteTwoPt

private instance : TopologicalSpace IndiscreteTwoPt := ⊤

private theorem indiscreteTwoPt_specializes (x y : IndiscreteTwoPt) : x ⤳ y := by
  rw [specializes_iff_nhds]
  intro s hs
  rw [mem_nhds_iff] at hs ⊢
  obtain ⟨u, hus, hu_open, hyu⟩ := hs
  rw [TopologicalSpace.isOpen_top_iff] at hu_open
  rcases hu_open with rfl | rfl
  · exact False.elim hyu
  · exact ⟨Set.univ, hus, isOpen_univ, trivial⟩

/-- There exists a nontrivial locally ringed space that is a formal scheme. -/
theorem exists_nontrivial_isFormalScheme :
    ∃ X : LocallyRingedSpace.{0}, Nontrivial X ∧ X.IsFormalScheme := by
  obtain ⟨X, hNontriv, hAff⟩ := exists_nontrivial_isAffineFormalScheme
  exact ⟨X, hNontriv, @IsAffineFormalScheme.toIsFormalScheme X hAff⟩

/-- There exists a nontrivial locally ringed space (a two-point indiscrete space carrying the
constant sheaf `ℚ`) that is not a formal scheme. -/
theorem exists_nontrivial_not_isFormalScheme :
    ∃ X : LocallyRingedSpace.{0}, Nontrivial X ∧ ¬ X.IsFormalScheme := by
  classical
  let T : TopCat.{0} := TopCat.of IndiscreteTwoPt
  let S := skyscraperSheaf (X := T) (IndiscreteTwoPt.fst : T) (CommRingCat.of ℚ)
  let X : LocallyRingedSpace.{0} :=
    { carrier := T
      presheaf := S.obj
      IsSheaf := S.property
      isLocalRing := fun y ↦ by
        let iso : TopCat.Presheaf.stalk (C := CommRingCat) S.obj y ≅ CommRingCat.of ℚ :=
          skyscraperPresheafStalkOfSpecializes (X := T) (IndiscreteTwoPt.fst : T)
            (CommRingCat.of ℚ) (indiscreteTwoPt_specializes IndiscreteTwoPt.fst y)
        exact iso.commRingCatIsoToRingEquiv.symm.isLocalRing }
  have hne : (IndiscreteTwoPt.fst : X) ≠ (IndiscreteTwoPt.snd : X) := by
    intro h
    cases h
  refine ⟨X, ⟨⟨IndiscreteTwoPt.fst, IndiscreteTwoPt.snd, hne⟩⟩, ?_⟩
  intro hFS
  have hT0 : T0Space X := @t0Space_of_isFormalScheme X hFS
  have hInsep : @Inseparable X _ IndiscreteTwoPt.fst IndiscreteTwoPt.snd :=
    inseparable_iff_specializes_and.mpr
      ⟨indiscreteTwoPt_specializes IndiscreteTwoPt.fst IndiscreteTwoPt.snd,
        indiscreteTwoPt_specializes IndiscreteTwoPt.snd IndiscreteTwoPt.fst⟩
  exact hne (@Inseparable.eq X _ hT0 _ _ hInsep)

end AlgebraicGeometry.LocallyRingedSpace
