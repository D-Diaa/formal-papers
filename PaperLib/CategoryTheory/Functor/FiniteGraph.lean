module

public import PaperLib.CategoryTheory.Limits.Coimage
public import PaperLib.CategoryTheory.RegularCategory.ProperFactorization
public import PaperLib.CategoryTheory.Yoneda.HomCounting
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.Data.Sym.Sym2

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Coimages of Proper Epi–Mono Systems, Finite Presheaves, and Finite Graphs

This module establishes three foundational components of categorical subobject, coimage, and
hom-counting theory under standard Lean axioms:

1. **Simultaneous categorical coimage and image of `(epimorphisms C, monomorphisms C)`
   factorizations**: when `(epimorphisms C, monomorphisms C)` forms a proper factorization system
   on `C`, every `(epimorphisms C, monomorphisms C)`-factorization `d` of `f : X ⟶ Y`
   simultaneously satisfies the universal property of a categorical coimage
   (`d.isCoimageOfProperEpiMono`) and of a categorical image (`d.isImageOfProperEpiMono`), yielding
   `PaperLib.CategoryTheory.Limits.HasCoimages C` and `CategoryTheory.Limits.HasImages C` together
   with `Mono f ↔ IsIso (coimage.π f)`.
2. **Finite presheaf categories `J ⥤ FintypeCat.{u}` and directed graphs `FinDigraphCat.{u}`**:
   pointwise monomorphism, epimorphism, and isomorphism characterizations on `FintypeCat.{u}` and
   `K ⥤ FintypeCat.{u}`, balanced structure, categorical coimages and strong epi–mono
   factorizations, subobject and quotient-object finiteness when `[FinCategory J]`, and
   combinatoriality via Pultr's theorem
   (`PaperLib.CategoryTheory.instIsCombinatorialFunctorFintypeCat`), specializing immediately to
   `PaperLib.CategoryTheory.FinDigraphCat`.
3. **Finite undirected multigraphs `FinUndirGraphCat.{u}`**: genuine finite undirected graphs with
   vertex object `V : FintypeCat.{u}`, edge object `E : FintypeCat.{u}`, and unordered endpoint-pair
   incidence map `inc : E → Sym2 V` (allowing loops and parallel edges), together with local
   finiteness, componentwise monomorphism/epimorphism/isomorphism characterizations, balancedness,
   pushouts, categorical coimages and images, subobject and quotient-object finiteness, Pultr
   combinatoriality (`PaperLib.CategoryTheory.FinUndirGraphCat.instIsCombinatorial`), and a concrete
   hom-counting separation witness between the 2-edge dipole and the 2-vertex 2-loop graph.

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.toEpiFactorisationOfEpiMono`,
  `PaperLib.CategoryTheory.MorphismProperty.toMonoFactorisationOfEpiMono`,
  `PaperLib.CategoryTheory.MorphismProperty.isCoimageOfProperEpiMono`,
  `PaperLib.CategoryTheory.MorphismProperty.isImageOfProperEpiMono`,
  `PaperLib.CategoryTheory.FinDigraphCat`, `PaperLib.CategoryTheory.FinUndirGraphCat`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.Hom`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.isoMk`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.dipoleGraph`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.twoLoopsGraph`: coimage/image factorizations from
  proper epi–mono systems, finite directed graphs, and finite undirected multigraphs.

## Main results

- `PaperLib.CategoryTheory.MorphismProperty.hasCoimages_of_isProperFactorization_epi_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.hasImages_of_isProperFactorization_epi_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.mono_coimage_ι_of_isProperFactorization_epi_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.mono_iff_isIso_coimage_π_of_proper_epi_mono`:
  simultaneous categorical coimages and images from proper `(epimorphisms C, monomorphisms C)`
  factorization systems.
- `PaperLib.FintypeCat.mono_iff_injective`, `PaperLib.FintypeCat.epi_iff_surjective`,
  `PaperLib.FintypeCat.isIso_iff_bijective`, `PaperLib.FintypeCat.instBalanced`,
  `PaperLib.CategoryTheory.natTrans_fintypeCat_mono_iff`,
  `PaperLib.CategoryTheory.natTrans_fintypeCat_epi_iff`,
  `PaperLib.CategoryTheory.natTrans_fintypeCat_isIso_iff`,
  `PaperLib.CategoryTheory.instBalancedFunctorFintypeCat`,
  `PaperLib.CategoryTheory.instIsProperFactorizationFunctorFintypeCat`,
  `PaperLib.CategoryTheory.instHasCoimagesFunctorFintypeCat`,
  `PaperLib.CategoryTheory.mono_iff_isIso_coimage_π_functor_fintypeCat`,
  `PaperLib.CategoryTheory.instHasStrongEpiMonoFactorisationsFunctorFintypeCat`,
  `PaperLib.CategoryTheory.instStrongEpiCategoryFunctorFintypeCat`,
  `PaperLib.CategoryTheory.epi_of_isPultrQuotient_functor_fintypeCat`,
  `PaperLib.CategoryTheory.finite_subobject_functor_fintypeCat`,
  `PaperLib.CategoryTheory.finite_quotientObject_functor_fintypeCat`,
  `PaperLib.CategoryTheory.finite_coatom_quotientObject_functor_fintypeCat`,
  `PaperLib.CategoryTheory.wellFoundedLT_quotientObject_functor_fintypeCat`,
  `PaperLib.CategoryTheory.exists_coatom_ge_of_lt_top_functor_fintypeCat`,
  `PaperLib.CategoryTheory.instIsCombinatorialFunctorFintypeCat`: categorical structure and Pultr
  combinatoriality of finite presheaf categories `J ⥤ FintypeCat.{u}` and `FinDigraphCat.{u}`.
- `PaperLib.CategoryTheory.FinUndirGraphCat.instIsLocallyFinite`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.mono_iff`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.epi_iff`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.isIso_iff`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instBalanced`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instHasPushouts`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instStrongEpiCategory`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instIsProperFactorization`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instHasCoimages`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.mono_iff_isIso_coimage_π`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.finite_subobject`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.finite_quotientObject`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.instIsCombinatorial`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.not_nonempty_iso_dipoleGraph_twoLoopsGraph`,
  `PaperLib.CategoryTheory.FinUndirGraphCat.exists_natCard_hom_ne_dipoleGraph_twoLoopsGraph`:
  categorical structure, Pultr combinatoriality, and hom-counting separation in
  `FinUndirGraphCat.{u}`.

## References

- Pavol Hell and Jaroslav Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in
  Mathematics and Its Applications 28, Oxford University Press, 2004, ISBN `0-19-852817-5`.
- László Lovász, *Large Networks and Graph Limits*, American Mathematical Society Colloquium
  Publications 60, American Mathematical Society, Providence, RI, 2012,
  DOI `10.1090/coll/060`.
- Jiří Adámek, Horst Herrlich, and George E. Strecker, *Abstract and Concrete Categories: The Joy
  of Cats*, John Wiley & Sons, New York, 1990, ISBN `0-471-60922-6`.
- Aleš Pultr, *Isomorphism types of objects in categories determined by numbers of morphisms*,
  Acta Scientiarum Mathematicarum 35 (1973), 155–160, zbMATH `0278.18001`.
- László Lovász, *Operations with structures*, Acta Mathematica Academiae Scientiarum Hungaricae
  18 (1967), 321–328, DOI `10.1007/bf02280291`.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.MorphismProperty

/-! ### 1. Simultaneous Coimage and Image of `(epimorphisms C, monomorphisms C)`-Factorizations -/

namespace PaperLib.CategoryTheory.MorphismProperty
section ProperEpiMonoCoimageImage
universe v u
variable {C : Type u} [Category.{v} C]

/-- Underlying `PaperLib.CategoryTheory.Limits.EpiFactorisation` of an
`(epimorphisms C, monomorphisms C)`-factorization
`d : MapFactorizationData (epimorphisms C) (monomorphisms C) f`. -/
@[expose]
def toEpiFactorisationOfEpiMono {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    PaperLib.CategoryTheory.Limits.EpiFactorisation f :=
  { I := d.Z, e := d.i, e_epi := d.hi, m := d.p, fac := d.fac }

/-- Intermediate object of `toEpiFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toEpiFactorisationOfEpiMono_I {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toEpiFactorisationOfEpiMono d).I = d.Z := rfl

/-- Epimorphic left factor of `toEpiFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toEpiFactorisationOfEpiMono_e {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toEpiFactorisationOfEpiMono d).e = d.i := rfl

/-- Monomorphic right factor of `toEpiFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toEpiFactorisationOfEpiMono_m {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toEpiFactorisationOfEpiMono d).m = d.p := rfl

/-- Underlying `_root_.CategoryTheory.Limits.MonoFactorisation` of an
`(epimorphisms C, monomorphisms C)`-factorization
`d : MapFactorizationData (epimorphisms C) (monomorphisms C) f`. -/
@[expose]
def toMonoFactorisationOfEpiMono {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    _root_.CategoryTheory.Limits.MonoFactorisation f :=
  { I := d.Z, m := d.p, m_mono := d.hp, e := d.i, fac := d.fac }

/-- Intermediate object of `toMonoFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toMonoFactorisationOfEpiMono_I {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toMonoFactorisationOfEpiMono d).I = d.Z := rfl

/-- Monomorphic right factor of `toMonoFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toMonoFactorisationOfEpiMono_m {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toMonoFactorisationOfEpiMono d).m = d.p := rfl

/-- Epimorphic left factor of `toMonoFactorisationOfEpiMono d`. -/
@[simp, grind =] theorem toMonoFactorisationOfEpiMono_e {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    (toMonoFactorisationOfEpiMono d).e = d.i := rfl

section UnderProperEpiMono

variable [IsProperFactorization (epimorphisms C) (monomorphisms C)]

/-- When `(epimorphisms C, monomorphisms C)` is a proper factorization system on `C`, every
`(epimorphisms C, monomorphisms C)`-factorization `d` of `f` is a categorical coimage of `f`. -/
@[expose]
noncomputable def isCoimageOfProperEpiMono {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    PaperLib.CategoryTheory.Limits.IsCoimage (toEpiFactorisationOfEpiMono d) where
  lift F' :=
    have : HasUniqueLiftingProperty F'.e d.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem F'.e d.p
        (epimorphisms.infer_property F'.e) d.hp
    (CommSq.mk (d.fac.trans F'.fac.symm) : CommSq d.i F'.e d.p F'.m).lift
  fac_lift F' := by
    have : HasUniqueLiftingProperty F'.e d.p :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem F'.e d.p
        (epimorphisms.infer_property F'.e) d.hp
    exact (CommSq.mk (d.fac.trans F'.fac.symm) : CommSq d.i F'.e d.p F'.m).fac_left

/-- When `(epimorphisms C, monomorphisms C)` is a proper factorization system on `C`, every
`(epimorphisms C, monomorphisms C)`-factorization `d` of `f` is a categorical image of `f`. -/
@[expose]
noncomputable def isImageOfProperEpiMono {X Y : C} {f : X ⟶ Y}
    (d : MapFactorizationData (epimorphisms C) (monomorphisms C) f) :
    _root_.CategoryTheory.Limits.IsImage (toMonoFactorisationOfEpiMono d) where
  lift F' :=
    have : HasUniqueLiftingProperty d.i F'.m :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i F'.m
        d.hi (monomorphisms.infer_property F'.m)
    (CommSq.mk (F'.fac.trans d.fac.symm) : CommSq F'.e d.i F'.m d.p).lift
  lift_fac F' := by
    have : HasUniqueLiftingProperty d.i F'.m :=
      IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem d.i F'.m
        d.hi (monomorphisms.infer_property F'.m)
    exact (CommSq.mk (F'.fac.trans d.fac.symm) : CommSq F'.e d.i F'.m d.p).fac_right

/-- Every category admitting `(epimorphisms C, monomorphisms C)` as a proper factorization system
has all categorical coimages. -/
theorem hasCoimages_of_isProperFactorization_epi_mono :
    PaperLib.CategoryTheory.Limits.HasCoimages C where
  has_coimage f :=
    let d := factorizationData (epimorphisms C) (monomorphisms C) f
    PaperLib.CategoryTheory.Limits.HasCoimage.mk
      ⟨toEpiFactorisationOfEpiMono d, isCoimageOfProperEpiMono d⟩

/-- Every category admitting `(epimorphisms C, monomorphisms C)` as a proper factorization system
has all categorical images. -/
theorem hasImages_of_isProperFactorization_epi_mono :
    _root_.CategoryTheory.Limits.HasImages C where
  has_image f :=
    let d := factorizationData (epimorphisms C) (monomorphisms C) f
    _root_.CategoryTheory.Limits.HasImage.mk
      ⟨toMonoFactorisationOfEpiMono d, isImageOfProperEpiMono d⟩

/-- When `(epimorphisms C, monomorphisms C)` is a proper factorization system on a category with
coimages, the canonical map `PaperLib.CategoryTheory.Limits.coimage.ι f` out of the coimage is
always a monomorphism. -/
theorem mono_coimage_ι_of_isProperFactorization_epi_mono
    [PaperLib.CategoryTheory.Limits.HasCoimages C] {X Y : C} (f : X ⟶ Y) :
    Mono (PaperLib.CategoryTheory.Limits.coimage.ι f) := by
  let d := factorizationData (epimorphisms C) (monomorphisms C) f
  have : Mono (toEpiFactorisationOfEpiMono d).m := d.hp
  change Mono (PaperLib.CategoryTheory.Limits.Coimage.epiFactorisation f).m
  rw [← PaperLib.CategoryTheory.Limits.IsCoimage.isoExt_hom_m
    (PaperLib.CategoryTheory.Limits.coimage.isCoimage f) (isCoimageOfProperEpiMono d)]
  exact mono_comp _ _

/-- When `(epimorphisms C, monomorphisms C)` is a proper factorization system on a category with
coimages, a morphism `f` is a monomorphism if and only if
`PaperLib.CategoryTheory.Limits.coimage.π f` is an isomorphism. -/
theorem mono_iff_isIso_coimage_π_of_proper_epi_mono
    [PaperLib.CategoryTheory.Limits.HasCoimages C] {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ IsIso (PaperLib.CategoryTheory.Limits.coimage.π f) := by
  have : Balanced C := IsProperFactorization.balanced
  exact PaperLib.CategoryTheory.Limits.mono_iff_isIso_coimage_π_of_balanced
    (fun _ _ g ↦ mono_coimage_ι_of_isProperFactorization_epi_mono g) f

end UnderProperEpiMono
end ProperEpiMonoCoimageImage
end PaperLib.CategoryTheory.MorphismProperty

/-! ### 2. Shared Helpers for Pultr Quotients and `epimorphisms`-Quotient Posets -/

namespace PaperLib.CategoryTheory
section SharedHelpers
universe v u

private lemma epi_of_isPultrQuotient_of_hasStrongEpiMonoFactorisations
    {C : Type u} [Category.{v} C] [_root_.CategoryTheory.Limits.HasStrongEpiMonoFactorisations C]
    {X Y : C} (e : X ⟶ Y) (hq : IsPultrQuotient e) : Epi e := by
  obtain ⟨hIm⟩ := (isPultrQuotient_iff e).mp hq
  let F' : _root_.CategoryTheory.Limits.MonoFactorisation e :=
    { I := _root_.CategoryTheory.Limits.image e
      m := _root_.CategoryTheory.Limits.image.ι e
      e := _root_.CategoryTheory.Limits.factorThruImage e }
  let l : Y ⟶ F'.I := hIm.lift F'
  have hl : l ≫ F'.m = 𝟙 Y := hIm.lift_fac F'
  have hml : F'.m ≫ l = 𝟙 F'.I :=
    (cancel_mono F'.m).mp (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp])
  have : IsIso F'.m := ⟨⟨l, hml, hl⟩⟩
  have : Epi F'.e := inferInstanceAs (Epi (_root_.CategoryTheory.Limits.factorThruImage e))
  rw [← F'.fac]; exact epi_comp F'.e F'.m

private lemma isQuotientWellFounded_epimorphisms_of_finite_quotientObject
    {C : Type u} [Category.{v} C] (hfin : ∀ X : C, Finite (QuotientObject X)) :
    MorphismProperty.IsQuotientWellFounded (epimorphisms C) := by
  refine MorphismProperty.IsQuotientWellFounded.of_finite fun X ↦ ?_
  have : Finite (QuotientObject X) := hfin X
  let toQuot : MorphismProperty.QuotientPoset (epimorphisms C) X → QuotientObject X :=
    Quotient.lift
      (fun r : MorphismProperty.WQuotientRep (epimorphisms C) X ↦
        @QuotientObject.mk C _ X r.1.right r.1.hom r.2)
      fun r₁ r₂ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦
        le_antisymm
          ((@QuotientObject.mk_le_mk_iff C _ X _ _ r₂.1.hom r₂.2 r₁.1.hom r₁.2).mpr ⟨h₁, hh₁⟩)
          ((@QuotientObject.mk_le_mk_iff C _ X _ _ r₁.1.hom r₁.2 r₂.1.hom r₂.2).mpr ⟨h₂, hh₂⟩)
  refine Finite.of_injective toQuot fun a b hab ↦ ?_
  induction a using MorphismProperty.QuotientPoset.ind with | _ q₁ hq₁ =>
  induction b using MorphismProperty.QuotientPoset.ind with | _ q₂ hq₂ =>
  have heq : @QuotientObject.mk C _ X _ q₁ hq₁ = @QuotientObject.mk C _ X _ q₂ hq₂ := hab
  obtain ⟨e, he⟩ := (@QuotientObject.mk_eq_mk_iff_iso C _ X _ _ q₁ hq₁ q₂ hq₂).mp heq
  exact (MorphismProperty.QuotientPoset.mk_eq_mk_iff_of_le_epimorphisms le_rfl).mpr ⟨e, he⟩

private lemma finite_sym2_of_finite {α : Type u} [Finite α] : Finite (Sym2 α) :=
  Finite.of_surjective (Sym2.mk (α := α)).uncurry Sym2.mk_surjective

end SharedHelpers
end PaperLib.CategoryTheory

/-! ### 3. Finite Presheaf Categories `J ⥤ FintypeCat.{u}` and Directed Graphs `FinDigraphCat` -/

namespace PaperLib.FintypeCat
section EpiMono
universe u

/-- A morphism in `_root_.FintypeCat.{u}` is a monomorphism if and only if it is injective. -/
@[grind =] theorem mono_iff_injective {X Y : _root_.FintypeCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f := by
  refine ⟨fun _ x₁ x₂ hx ↦ ?_, fun hinj ↦ ConcreteCategory.mono_of_injective f hinj⟩
  let pt : _root_.FintypeCat.{u} := _root_.FintypeCat.of (ULift.{u} PUnit)
  have hfg : (_root_.FintypeCat.homMk fun _ : pt ↦ x₁) ≫ f =
      (_root_.FintypeCat.homMk fun _ : pt ↦ x₂) ≫ f :=
    _root_.FintypeCat.hom_ext _ _ fun _ ↦ hx
  exact congrArg (fun k : pt ⟶ X ↦ k (ULift.up PUnit.unit)) ((cancel_mono f).mp hfg)

/-- A morphism in `_root_.FintypeCat.{u}` is an epimorphism if and only if it is surjective. -/
@[grind =] theorem epi_iff_surjective {X Y : _root_.FintypeCat.{u}} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f := by
  refine ⟨fun _ y ↦ ?_, fun hsurj ↦ ConcreteCategory.epi_of_surjective f hsurj⟩
  classical
  let two : _root_.FintypeCat.{u} := _root_.FintypeCat.of (ULift.{u} Bool)
  let g₁ : Y ⟶ two := _root_.FintypeCat.homMk fun _ ↦ ULift.up true
  let g₂ : Y ⟶ two := _root_.FintypeCat.homMk fun z ↦ ULift.up (decide (∃ x : X, f x = z))
  have hfg : f ≫ g₁ = f ≫ g₂ := _root_.FintypeCat.hom_ext _ _ fun _ ↦ by simp [g₁, g₂]
  simpa [g₁, g₂] using (congrArg (fun k : Y ⟶ two ↦ (k y).down) ((cancel_epi f).mp hfg)).symm

/-- A morphism in `_root_.FintypeCat.{u}` is an isomorphism if and only if it is bijective. -/
@[grind =] theorem isIso_iff_bijective {X Y : _root_.FintypeCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ ⟨(mono_iff_injective f).mp inferInstance,
      (epi_iff_surjective f).mp inferInstance⟩, fun hbij ↦ ?_⟩
  let e : X ≃ Y := Equiv.ofBijective f hbij
  exact ⟨⟨_root_.FintypeCat.homMk e.symm, _root_.FintypeCat.hom_ext _ _ e.symm_apply_apply,
    _root_.FintypeCat.hom_ext _ _ e.apply_symm_apply⟩⟩

/-- `_root_.FintypeCat.{u}` is a balanced category (scoped instance to avoid global orphan
instances on `CategoryTheory.Balanced`). -/
scoped instance instBalanced : Balanced _root_.FintypeCat.{u} where
  isIso_of_mono_of_epi f hm he :=
    (isIso_iff_bijective f).mpr ⟨(mono_iff_injective f).mp hm, (epi_iff_surjective f).mp he⟩

end EpiMono
end PaperLib.FintypeCat

namespace PaperLib.CategoryTheory
open scoped PaperLib.FintypeCat

section FunctorFintypeCatGeneral
universe w v u
variable {K : Type v} [Category.{w} K]

/-- A natural transformation in `K ⥤ _root_.FintypeCat.{u}` is monic iff pointwise injective. -/
theorem natTrans_fintypeCat_mono_iff
    {F G : K ⥤ _root_.FintypeCat.{u}} (α : F ⟶ G) :
    Mono α ↔ ∀ j : K, Function.Injective (α.app j) :=
  (NatTrans.mono_iff_mono_app α).trans
    (forall_congr' fun j ↦ PaperLib.FintypeCat.mono_iff_injective (α.app j))

/-- A natural transformation in `K ⥤ _root_.FintypeCat.{u}` is epic iff pointwise surjective. -/
theorem natTrans_fintypeCat_epi_iff
    {F G : K ⥤ _root_.FintypeCat.{u}} (α : F ⟶ G) :
    Epi α ↔ ∀ j : K, Function.Surjective (α.app j) :=
  (NatTrans.epi_iff_epi_app α).trans
    (forall_congr' fun j ↦ PaperLib.FintypeCat.epi_iff_surjective (α.app j))

/-- A natural transformation in `K ⥤ _root_.FintypeCat.{u}` is an isomorphism iff pointwise
bijective. -/
theorem natTrans_fintypeCat_isIso_iff
    {F G : K ⥤ _root_.FintypeCat.{u}} (α : F ⟶ G) :
    IsIso α ↔ ∀ j : K, Function.Bijective (α.app j) :=
  (NatTrans.isIso_iff_isIso_app α).trans
    (forall_congr' fun j ↦ PaperLib.FintypeCat.isIso_iff_bijective (α.app j))

/-- Every functor category `K ⥤ _root_.FintypeCat.{u}` is balanced (scoped instance to avoid
global orphan instances on `CategoryTheory.Balanced`). -/
scoped instance instBalancedFunctorFintypeCat : Balanced (K ⥤ _root_.FintypeCat.{u}) where
  isIso_of_mono_of_epi α hm he :=
    (natTrans_fintypeCat_isIso_iff α).mpr fun j ↦
      ⟨(natTrans_fintypeCat_mono_iff α).mp hm j, (natTrans_fintypeCat_epi_iff α).mp he j⟩

private def functorFintypeCatRangeObj {F G : K ⥤ _root_.FintypeCat.{u}} (α : F ⟶ G) :
    K ⥤ _root_.FintypeCat.{u} where
  obj j := _root_.FintypeCat.of (Set.range (α.app j))
  map u := _root_.FintypeCat.homMk fun y ↦ ⟨G.map u y.1, let ⟨x, hx⟩ := y.2;
    ⟨F.map u x, (FunctorToFintypeCat.naturality F G α u x).trans (congrArg (G.map u) hx)⟩⟩
  map_id j := _root_.FintypeCat.hom_ext _ _ fun y ↦
    Subtype.ext (by change G.map (𝟙 j) y.1 = y.1; rw [G.map_id]; rfl)
  map_comp u v := _root_.FintypeCat.hom_ext _ _ fun y ↦
    Subtype.ext (by change G.map (u ≫ v) y.1 = G.map v (G.map u y.1); rw [G.map_comp]; rfl)

/-- On `K ⥤ _root_.FintypeCat.{u}`, `(epimorphisms, monomorphisms)` forms a proper factorization
system. -/
instance instIsProperFactorizationFunctorFintypeCat :
    MorphismProperty.IsProperFactorization
      (epimorphisms (K ⥤ _root_.FintypeCat.{u}))
      (monomorphisms (K ⥤ _root_.FintypeCat.{u})) := by
  have hfac : HasFactorization
      (epimorphisms (K ⥤ _root_.FintypeCat.{u}))
      (monomorphisms (K ⥤ _root_.FintypeCat.{u})) :=
    ⟨fun {F G} α ↦ ⟨{
      Z := functorFintypeCatRangeObj α
      i := { app := fun j ↦ _root_.FintypeCat.homMk (Set.rangeFactorization (α.app j))
             naturality := fun _ _ u ↦ _root_.FintypeCat.hom_ext _ _ fun x ↦
               Subtype.ext (FunctorToFintypeCat.naturality F G α u x) }
      p := { app := fun _ ↦ _root_.FintypeCat.homMk Subtype.val
             naturality := fun _ _ _ ↦ _root_.FintypeCat.hom_ext _ _ fun _ ↦ rfl }
      fac := NatTrans.ext (funext fun _ ↦ _root_.FintypeCat.hom_ext _ _ fun _ ↦ rfl)
      hi := (natTrans_fintypeCat_epi_iff _).mpr fun _ ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
      hp := (natTrans_fintypeCat_mono_iff _).mpr fun _ ↦ Subtype.val_injective }⟩⟩
  exact (MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff_of_hasPullbacks
    (C := K ⥤ _root_.FintypeCat.{u})).mpr ⟨inferInstance, hfac⟩

/-- Every functor category `K ⥤ _root_.FintypeCat.{u}` admits all categorical coimages. -/
instance instHasCoimagesFunctorFintypeCat :
    Limits.HasCoimages (K ⥤ _root_.FintypeCat.{u}) :=
  MorphismProperty.hasCoimages_of_isProperFactorization_epi_mono

/-- In `K ⥤ _root_.FintypeCat.{u}`, `Limits.coimage.ι α` is always a monomorphism. -/
instance instMonoCoimageιFunctorFintypeCat {F G : K ⥤ _root_.FintypeCat.{u}} (α : F ⟶ G) :
    Mono (Limits.coimage.ι α) :=
  MorphismProperty.mono_coimage_ι_of_isProperFactorization_epi_mono α

/-- In `K ⥤ _root_.FintypeCat.{u}`, `Mono α ↔ IsIso (Limits.coimage.π α)`. -/
theorem mono_iff_isIso_coimage_π_functor_fintypeCat
    ⦃F G : K ⥤ _root_.FintypeCat.{u}⦄ (α : F ⟶ G) :
    Mono α ↔ IsIso (Limits.coimage.π α) :=
  MorphismProperty.mono_iff_isIso_coimage_π_of_proper_epi_mono α

/-- `K ⥤ _root_.FintypeCat.{u}` admits strong epi–mono factorizations and hence all categorical
images (scoped instance to avoid global orphan instances on
`CategoryTheory.Limits.HasStrongEpiMonoFactorisations`). -/
scoped instance instHasStrongEpiMonoFactorisationsFunctorFintypeCat :
    _root_.CategoryTheory.Limits.HasStrongEpiMonoFactorisations (K ⥤ _root_.FintypeCat.{u}) :=
  ((MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff
    (C := K ⥤ _root_.FintypeCat.{u})).mp inferInstance).1

/-- Every epimorphism in `K ⥤ _root_.FintypeCat.{u}` is a strong epimorphism (scoped instance to
avoid global orphan instances on `CategoryTheory.StrongEpiCategory`). -/
scoped instance instStrongEpiCategoryFunctorFintypeCat :
    StrongEpiCategory (K ⥤ _root_.FintypeCat.{u}) :=
  ((MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory
    (C := K ⥤ _root_.FintypeCat.{u})).mp inferInstance).1

/-- Every Pultr quotient morphism in `K ⥤ _root_.FintypeCat.{u}` is an epimorphism. -/
theorem epi_of_isPultrQuotient_functor_fintypeCat
    ⦃F G : K ⥤ _root_.FintypeCat.{u}⦄ (e : F ⟶ G) (hq : IsPultrQuotient e) : Epi e :=
  epi_of_isPultrQuotient_of_hasStrongEpiMonoFactorisations e hq

end FunctorFintypeCatGeneral

section FinCategoryFunctorFintypeCat
universe v u
variable {J : Type v} [SmallCategory J] [FinCategory J]

/-- For `[FinCategory J]`, every object `F : J ⥤ _root_.FintypeCat.{u}` has finitely many
quotient objects. -/
theorem finite_quotientObject_functor_fintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    Finite (QuotientObject F) := by
  have : Finite J := FinCategory.fintypeObj.finite
  have (j : J) : Finite (Setoid (F.obj j)) :=
    Finite.of_injective (fun s : Setoid (F.obj j) ↦ s.r) fun _ _ h ↦
      Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b)
  refine Finite.of_injective
    (fun (q : QuotientObject F) (j : J) ↦ Setoid.ker (q.arrow.app j)) fun q₁ q₂ hker ↦ ?_
  have hle_of_ker {a b : QuotientObject F}
      (h : ∀ j : J, Setoid.ker (a.arrow.app j) ≤ Setoid.ker (b.arrow.app j)) : b ≤ a := by
    have hsurj : ∀ j : J, Function.Surjective (a.arrow.app j) :=
      (natTrans_fintypeCat_epi_iff a.arrow).mp inferInstance
    let φ : a.obj ⟶ b.obj :=
      { app := fun j ↦ _root_.FintypeCat.homMk fun z ↦ b.arrow.app j (hsurj j z).choose
        naturality := fun j k u ↦ _root_.FintypeCat.hom_ext _ _ fun z ↦ by
          obtain ⟨x, rfl⟩ := hsurj j z
          have hx₁ : b.arrow.app j (hsurj j (a.arrow.app j x)).choose = b.arrow.app j x :=
            h j (hsurj j (a.arrow.app j x)).choose_spec
          have hx₂ : b.arrow.app k (hsurj k (a.arrow.app k (F.map u x))).choose =
              b.arrow.app k (F.map u x) :=
            h k (hsurj k (a.arrow.app k (F.map u x))).choose_spec
          change b.arrow.app k (hsurj k (a.obj.map u (a.arrow.app j x))).choose =
            b.obj.map u (b.arrow.app j (hsurj j (a.arrow.app j x)).choose)
          rw [← FunctorToFintypeCat.naturality F a.obj a.arrow u x, hx₂, hx₁,
            FunctorToFintypeCat.naturality F b.obj b.arrow u x] }
    rw [← a.mk_arrow, ← b.mk_arrow]
    exact QuotientObject.mk_le_mk_of_comm φ
      (NatTrans.ext (funext fun j ↦ _root_.FintypeCat.hom_ext _ _ fun x ↦
        h j (hsurj j (a.arrow.app j x)).choose_spec))
  exact le_antisymm
    (hle_of_ker fun j ↦ (congrFun hker j).ge) (hle_of_ker fun j ↦ (congrFun hker j).le)

/-- `QuotientObject F` is finite for every `F : J ⥤ _root_.FintypeCat.{u}` when
`[FinCategory J]`. -/
instance instFiniteQuotientObjectFunctorFintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    Finite (QuotientObject F) := finite_quotientObject_functor_fintypeCat F

/-- Every `F : J ⥤ _root_.FintypeCat.{u}` has finitely many maximal proper quotient objects. -/
theorem finite_coatom_quotientObject_functor_fintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    Finite { q : QuotientObject F // IsCoatom q } := Subtype.finite

/-- `<` on `QuotientObject F` is well-founded for every `F : J ⥤ _root_.FintypeCat.{u}`. -/
theorem wellFoundedLT_quotientObject_functor_fintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    WellFoundedLT (QuotientObject F) := Finite.to_wellFoundedLT

/-- Every proper quotient object `q < ⊤` of `F : J ⥤ _root_.FintypeCat.{u}` lies below a
coatom. -/
theorem exists_coatom_ge_of_lt_top_functor_fintypeCat {F : J ⥤ _root_.FintypeCat.{u}}
    (q : QuotientObject F) (hq : q < ⊤) :
    ∃ q' : QuotientObject F, IsCoatom q' ∧ q ≤ q' := by
  have : WellFoundedGT (QuotientObject F) := Finite.to_wellFoundedGT
  exact (eq_top_or_exists_le_coatom q).resolve_left hq.ne

/-- For `[FinCategory J]`, every object `F : J ⥤ _root_.FintypeCat.{u}` has finitely many
subobjects. -/
theorem finite_subobject_functor_fintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    Finite (Subobject F) := by
  have : Finite J := FinCategory.fintypeObj.finite
  refine Finite.of_injective
    (fun (s : Subobject F) (j : J) ↦
      Set.range ((s.arrow : (s : J ⥤ _root_.FintypeCat.{u}) ⟶ F).app j))
    fun s₁ s₂ hrange ↦ ?_
  have hle_of_range {S₁ S₂ : J ⥤ _root_.FintypeCat.{u}} (ι₁ : S₁ ⟶ F) (ι₂ : S₂ ⟶ F) [Mono ι₂]
      (hsub : ∀ j : J, Set.range (ι₁.app j) ⊆ Set.range (ι₂.app j)) :
      ∃ φ : S₁ ⟶ S₂, φ ≫ ι₂ = ι₁ := by
    have hinj : ∀ j : J, Function.Injective (ι₂.app j) :=
      (natTrans_fintypeCat_mono_iff ι₂).mp inferInstance
    have hex (j : J) (x : S₁.obj j) : ∃ y : S₂.obj j, ι₂.app j y = ι₁.app j x := hsub j ⟨x, rfl⟩
    exact ⟨{ app := fun j ↦ _root_.FintypeCat.homMk fun x ↦ (hex j x).choose
             naturality := fun j k u ↦ _root_.FintypeCat.hom_ext _ _ fun x ↦ hinj k (by
               change ι₂.app k (hex k (S₁.map u x)).choose =
                 ι₂.app k (S₂.map u (hex j x).choose)
               calc ι₂.app k (hex k (S₁.map u x)).choose
                 _ = ι₁.app k (S₁.map u x) := (hex k (S₁.map u x)).choose_spec
                 _ = F.map u (ι₁.app j x) := FunctorToFintypeCat.naturality S₁ F ι₁ u x
                 _ = F.map u (ι₂.app j (hex j x).choose) :=
                     congrArg (F.map u) (hex j x).choose_spec.symm
                 _ = ι₂.app k (S₂.map u (hex j x).choose) :=
                     (FunctorToFintypeCat.naturality S₂ F ι₂ u (hex j x).choose).symm) },
      NatTrans.ext (funext fun j ↦ _root_.FintypeCat.hom_ext _ _ fun x ↦ (hex j x).choose_spec)⟩
  obtain ⟨φ, hφ⟩ := hle_of_range s₁.arrow s₂.arrow fun j ↦ (congrFun hrange j).le
  obtain ⟨ψ, hψ⟩ := hle_of_range s₂.arrow s₁.arrow fun j ↦ (congrFun hrange j).ge
  exact le_antisymm (Subobject.le_of_comm φ hφ) (Subobject.le_of_comm ψ hψ)

/-- `Subobject F` is finite for every `F : J ⥤ _root_.FintypeCat.{u}` when `[FinCategory J]`
(scoped instance to avoid global orphan instances on `Finite`). -/
scoped instance instFiniteSubobjectFunctorFintypeCat (F : J ⥤ _root_.FintypeCat.{u}) :
    Finite (Subobject F) := finite_subobject_functor_fintypeCat F

/-- For `[FinCategory J]`, `epimorphisms (J ⥤ _root_.FintypeCat.{u})` is
quotient-well-founded. -/
instance instIsQuotientWellFoundedEpimorphismsFunctorFintypeCat :
    MorphismProperty.IsQuotientWellFounded (epimorphisms (J ⥤ _root_.FintypeCat.{u})) :=
  isQuotientWellFounded_epimorphisms_of_finite_quotientObject
    finite_quotientObject_functor_fintypeCat

/-- Every functor category `J ⥤ _root_.FintypeCat.{u}` from a finite small category to finite
types is combinatorial, proved via Pultr's subobject-finite combinatoriality theorem. -/
instance instIsCombinatorialFunctorFintypeCat : IsCombinatorial (J ⥤ _root_.FintypeCat.{u}) :=
  isCombinatorial_of_pultrQuotient_epi finite_subobject_functor_fintypeCat
    epi_of_isPultrQuotient_functor_fintypeCat

end FinCategoryFunctorFintypeCat

section FinDigraph
universe u

/-- The category of finite directed graphs (finite directed multigraphs / quivers), defined as the
functor category `_root_.CategoryTheory.Limits.WalkingParallelPair ⥤ _root_.FintypeCat.{u}`; it
inherits `IsLocallyFinite` and `IsCombinatorial` automatically as a finite-diagram presheaf
category. -/
abbrev FinDigraphCat : Type (u + 1) :=
  _root_.CategoryTheory.Limits.WalkingParallelPair ⥤ _root_.FintypeCat.{u}

end FinDigraph

/-! ### 4. Category `FinUndirGraphCat` of Finite Undirected Multigraphs -/

section FinUndirGraph
universe u

/-- An object of `FinUndirGraphCat.{u}` is a finite undirected multigraph (allowing loops and
parallel edges), consisting of finite vertex and edge objects `V, E : _root_.FintypeCat.{u}` and
an incidence map `inc : E → Sym2 V` assigning to each edge its unordered pair of endpoints. -/
@[ext]
structure FinUndirGraphCat : Type (u + 1) where
  /-- The finite type of vertices. -/
  V : _root_.FintypeCat.{u}
  /-- The finite type of edges. -/
  E : _root_.FintypeCat.{u}
  /-- The endpoint-incidence map sending each edge to its unordered pair of endpoints. -/
  inc : E → Sym2 V

namespace FinUndirGraphCat

open scoped PaperLib.CategoryTheory

/-- A homomorphism `G ⟶ H` of finite undirected multigraphs consists of a vertex map
`homV : G.V ⟶ H.V` and an edge map `homE : G.E ⟶ H.E` commuting with unordered endpoint pairs. -/
@[ext]
structure Hom (G H : FinUndirGraphCat.{u}) : Type u where
  /-- Underlying morphism on vertices in `_root_.FintypeCat.{u}`. -/
  homV : G.V ⟶ H.V
  /-- Underlying morphism on edges in `_root_.FintypeCat.{u}`. -/
  homE : G.E ⟶ H.E
  /-- Compatibility with the endpoint-incidence maps via `Sym2.map homV`. -/
  comm : ∀ e : G.E, H.inc (homE e) = Sym2.map homV (G.inc e) := by cat_disch

/-- Category structure on `FinUndirGraphCat.{u}` given by componentwise composition in
`_root_.FintypeCat.{u}`. -/
instance instCategory : Category.{u} FinUndirGraphCat.{u} where
  Hom := Hom
  id G := { homV := 𝟙 G.V, homE := 𝟙 G.E, comm := fun _ ↦ by simp }
  comp {G H K} f g :=
    { homV := f.homV ≫ g.homV
      homE := f.homE ≫ g.homE
      comm := fun e ↦ by
        change K.inc (g.homE (f.homE e)) = Sym2.map (g.homV ∘ f.homV) (G.inc e)
        rw [g.comm (f.homE e), f.comm e, Sym2.map_map] }

/-- Extensionality for morphisms in `FinUndirGraphCat.{u}` via their vertex and edge
components. -/
@[ext] theorem hom_ext {G H : FinUndirGraphCat.{u}} {f g : G ⟶ H}
    (hV : f.homV = g.homV) (hE : f.homE = g.homE) : f = g := Hom.ext hV hE

/-- Vertex component of the identity morphism in `FinUndirGraphCat.{u}`. -/
@[simp, grind =] theorem id_homV (G : FinUndirGraphCat.{u}) : (𝟙 G : G ⟶ G).homV = 𝟙 G.V := rfl

/-- Edge component of the identity morphism in `FinUndirGraphCat.{u}`. -/
@[simp, grind =] theorem id_homE (G : FinUndirGraphCat.{u}) : (𝟙 G : G ⟶ G).homE = 𝟙 G.E := rfl

/-- Vertex component of a composite morphism in `FinUndirGraphCat.{u}`. -/
@[simp, grind =] theorem comp_homV {G H K : FinUndirGraphCat.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).homV = f.homV ≫ g.homV := rfl

/-- Edge component of a composite morphism in `FinUndirGraphCat.{u}`. -/
@[simp, grind =] theorem comp_homE {G H K : FinUndirGraphCat.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).homE = f.homE ≫ g.homE := rfl

/-- Constructs an isomorphism `G ≅ H` in `FinUndirGraphCat.{u}` from vertex and edge isomorphisms
`eV : G.V ≅ H.V` and `eE : G.E ≅ H.E` commuting with `inc`. -/
@[expose]
def isoMk {G H : FinUndirGraphCat.{u}} (eV : G.V ≅ H.V) (eE : G.E ≅ H.E)
    (hcomm : ∀ e : G.E, H.inc (eE.hom e) = Sym2.map eV.hom (G.inc e) := by cat_disch) :
    G ≅ H where
  hom := { homV := eV.hom, homE := eE.hom, comm := hcomm }
  inv :=
    { homV := eV.inv, homE := eE.inv
      comm := fun e' ↦ by
        have hcomp : (eV.inv ∘ eV.hom : G.V → G.V) = id :=
          funext (_root_.FintypeCat.hom_inv_id_apply eV)
        calc G.inc (eE.inv e')
          _ = Sym2.map (eV.inv ∘ eV.hom) (G.inc (eE.inv e')) := by rw [hcomp, Sym2.map_id]; rfl
          _ = Sym2.map eV.inv (Sym2.map eV.hom (G.inc (eE.inv e'))) := (Sym2.map_map _).symm
          _ = Sym2.map eV.inv (H.inc (eE.hom (eE.inv e'))) := by rw [← hcomm]
          _ = Sym2.map eV.inv (H.inc e') := by rw [_root_.FintypeCat.inv_hom_id_apply] }

/-- Forward vertex isomorphism of `FinUndirGraphCat.isoMk`. -/
@[simp, grind =] theorem isoMk_hom_homV {G H : FinUndirGraphCat.{u}} (eV : G.V ≅ H.V)
    (eE : G.E ≅ H.E) (hcomm : ∀ e : G.E, H.inc (eE.hom e) = Sym2.map eV.hom (G.inc e)) :
    (isoMk eV eE hcomm).hom.homV = eV.hom := rfl

/-- Forward edge isomorphism of `FinUndirGraphCat.isoMk`. -/
@[simp, grind =] theorem isoMk_hom_homE {G H : FinUndirGraphCat.{u}} (eV : G.V ≅ H.V)
    (eE : G.E ≅ H.E) (hcomm : ∀ e : G.E, H.inc (eE.hom e) = Sym2.map eV.hom (G.inc e)) :
    (isoMk eV eE hcomm).hom.homE = eE.hom := rfl

/-- Inverse vertex isomorphism of `FinUndirGraphCat.isoMk`. -/
@[simp, grind =] theorem isoMk_inv_homV {G H : FinUndirGraphCat.{u}} (eV : G.V ≅ H.V)
    (eE : G.E ≅ H.E) (hcomm : ∀ e : G.E, H.inc (eE.hom e) = Sym2.map eV.hom (G.inc e)) :
    (isoMk eV eE hcomm).inv.homV = eV.inv := rfl

/-- Inverse edge isomorphism of `FinUndirGraphCat.isoMk`. -/
@[simp, grind =] theorem isoMk_inv_homE {G H : FinUndirGraphCat.{u}} (eV : G.V ≅ H.V)
    (eE : G.E ≅ H.E) (hcomm : ∀ e : G.E, H.inc (eE.hom e) = Sym2.map eV.hom (G.inc e)) :
    (isoMk eV eE hcomm).inv.homE = eE.inv := rfl

/-- The category `FinUndirGraphCat.{u}` of finite undirected multigraphs is locally finite. -/
instance instIsLocallyFinite : IsLocallyFinite FinUndirGraphCat.{u} where
  finite_hom G H := Finite.of_injective (fun f : G ⟶ H ↦ (f.homV, f.homE)) fun _ _ h ↦
    hom_ext (congrArg _root_.Prod.fst h) (congrArg _root_.Prod.snd h)

/-- A morphism `f : G ⟶ H` in `FinUndirGraphCat.{u}` is a monomorphism if and only if both `f.homV`
and `f.homE` are injective. -/
@[grind =] theorem mono_iff {G H : FinUndirGraphCat.{u}} (f : G ⟶ H) :
    Mono f ↔ Function.Injective f.homV ∧ Function.Injective f.homE := by
  refine ⟨fun _ ↦ ?_, fun ⟨hfV, hfE⟩ ↦ ?_⟩
  · have hfV : Function.Injective f.homV := fun v₁ v₂ hv ↦ by
      let P₀ : FinUndirGraphCat.{u} :=
        { V := _root_.FintypeCat.of (ULift.{u} PUnit)
          E := _root_.FintypeCat.of (ULift.{u} PEmpty)
          inc := fun e ↦ PEmpty.elim e.down }
      let ptHom (v : G.V) : P₀ ⟶ G :=
        { homV := _root_.FintypeCat.homMk fun _ ↦ v
          homE := _root_.FintypeCat.homMk fun e ↦ PEmpty.elim e.down
          comm := fun e ↦ PEmpty.elim e.down }
      have hcomp : ptHom v₁ ≫ f = ptHom v₂ ≫ f :=
        hom_ext (_root_.FintypeCat.hom_ext _ _ fun _ ↦ hv)
          (_root_.FintypeCat.hom_ext _ _ fun e ↦ PEmpty.elim e.down)
      exact congrArg (fun k : P₀ ⟶ G ↦ k.homV (ULift.up PUnit.unit)) ((cancel_mono f).mp hcomp)
    refine ⟨hfV, fun e₁ e₂ he ↦ ?_⟩
    have hinc : G.inc e₁ = G.inc e₂ :=
      Sym2.map.injective hfV ((f.comm e₁).symm.trans ((congrArg H.inc he).trans (f.comm e₂)))
    let u : G.V := (G.inc e₁).out.1
    let w : G.V := (G.inc e₁).out.2
    have huw₁ : G.inc e₁ = s(u, w) := (G.inc e₁).mk_fst_out_snd_out.symm
    have huw₂ : G.inc e₂ = s(u, w) := hinc.symm.trans huw₁
    let E₁ : FinUndirGraphCat.{u} :=
      { V := _root_.FintypeCat.of (ULift.{u} Bool)
        E := _root_.FintypeCat.of (ULift.{u} PUnit)
        inc := fun _ ↦ s(ULift.up false, ULift.up true) }
    let edgeHom (e : G.E) (he_inc : G.inc e = s(u, w)) : E₁ ⟶ G :=
      { homV := _root_.FintypeCat.homMk fun b ↦ cond b.down w u
        homE := _root_.FintypeCat.homMk fun _ ↦ e
        comm := fun _ ↦ he_inc }
    have hcomp : edgeHom e₁ huw₁ ≫ f = edgeHom e₂ huw₂ ≫ f :=
      hom_ext rfl (_root_.FintypeCat.hom_ext _ _ fun _ ↦ he)
    exact congrArg (fun k : E₁ ⟶ G ↦ k.homE (ULift.up PUnit.unit)) ((cancel_mono f).mp hcomp)
  · have : Mono f.homV := (PaperLib.FintypeCat.mono_iff_injective f.homV).mpr hfV
    have : Mono f.homE := (PaperLib.FintypeCat.mono_iff_injective f.homE).mpr hfE
    exact ⟨fun _ _ h ↦ hom_ext ((cancel_mono f.homV).mp (congrArg Hom.homV h))
      ((cancel_mono f.homE).mp (congrArg Hom.homE h))⟩

/-- A morphism `f : G ⟶ H` in `FinUndirGraphCat.{u}` is an epimorphism if and only if both `f.homV`
and `f.homE` are surjective. -/
@[grind =] theorem epi_iff {G H : FinUndirGraphCat.{u}} (f : G ⟶ H) :
    Epi f ↔ Function.Surjective f.homV ∧ Function.Surjective f.homE := by
  refine ⟨fun _ ↦ ?_, fun ⟨hfV, hfE⟩ ↦ ?_⟩
  · classical
    have : Finite (Sym2 (ULift.{u} Bool)) := finite_sym2_of_finite
    have hfV : Function.Surjective f.homV := fun v₀ ↦ by
      let K₂ : FinUndirGraphCat.{u} :=
        { V := _root_.FintypeCat.of (ULift.{u} Bool)
          E := _root_.FintypeCat.of (Sym2 (ULift.{u} Bool))
          inc := id }
      let toK₂ (k : H.V → ULift.{u} Bool) : H ⟶ K₂ :=
        { homV := _root_.FintypeCat.homMk k
          homE := _root_.FintypeCat.homMk (Sym2.map k ∘ H.inc)
          comm := fun _ ↦ rfl }
      let k₁ : H.V → ULift.{u} Bool := fun _ ↦ ULift.up true
      let k₂ : H.V → ULift.{u} Bool := fun z ↦ ULift.up (decide (∃ x : G.V, f.homV x = z))
      have hk_eq : k₁ ∘ f.homV = k₂ ∘ f.homV := funext fun x ↦ by simp [k₁, k₂]
      have hcomp : f ≫ toK₂ k₁ = f ≫ toK₂ k₂ :=
        hom_ext (_root_.FintypeCat.hom_ext _ _ fun x ↦ congrFun hk_eq x)
          (_root_.FintypeCat.hom_ext _ _ fun e ↦ by
            change Sym2.map k₁ (H.inc (f.homE e)) = Sym2.map k₂ (H.inc (f.homE e))
            rw [f.comm e, Sym2.map_map, Sym2.map_map, hk_eq])
      simpa [toK₂, k₁, k₂] using
        (congrArg (fun u : H ⟶ K₂ ↦ (u.homV v₀).down) ((cancel_epi f).mp hcomp)).symm
    refine ⟨hfV, fun e₀ ↦ ?_⟩
    by_contra hnot
    let H' : FinUndirGraphCat.{u} :=
      { V := H.V
        E := _root_.FintypeCat.of (Option H.E)
        inc := fun o ↦ o.elim (H.inc e₀) H.inc }
    let u₁ : H ⟶ H' :=
      { homV := 𝟙 H.V
        homE := _root_.FintypeCat.homMk (X := H.E) (Y := H'.E) some
        comm := fun e ↦ (congrFun Sym2.map_id' (H.inc e)).symm }
    let u₂ : H ⟶ H' :=
      { homV := 𝟙 H.V
        homE := _root_.FintypeCat.homMk (X := H.E) (Y := H'.E) fun e ↦
          if e = e₀ then none else some e
        comm := fun e ↦ by
          have hid : Sym2.map (𝟙 H.V : H.V ⟶ H.V) (H.inc e) = H.inc e :=
            congrFun Sym2.map_id' (H.inc e)
          change (if e = e₀ then none else some e).elim (H.inc e₀) H.inc = _
          split_ifs with he
          · subst he; exact hid.symm
          · exact hid.symm }
    have hcomp : f ≫ u₁ = f ≫ u₂ :=
      hom_ext rfl (_root_.FintypeCat.hom_ext _ _ fun d ↦ by
        have hne : f.homE d ≠ e₀ := fun hd ↦ hnot ⟨d, hd⟩
        simp [u₁, u₂, hne])
    have heq := congrArg (fun u : H ⟶ H' ↦ u.homE e₀) ((cancel_epi f).mp hcomp)
    simp [u₁, u₂] at heq
  · have : Epi f.homV := (PaperLib.FintypeCat.epi_iff_surjective f.homV).mpr hfV
    have : Epi f.homE := (PaperLib.FintypeCat.epi_iff_surjective f.homE).mpr hfE
    exact ⟨fun _ _ h ↦ hom_ext ((cancel_epi f.homV).mp (congrArg Hom.homV h))
      ((cancel_epi f.homE).mp (congrArg Hom.homE h))⟩

/-- A morphism `f : G ⟶ H` in `FinUndirGraphCat.{u}` is an isomorphism if and only if both `f.homV`
and `f.homE` are bijective. -/
@[grind =] theorem isIso_iff {G H : FinUndirGraphCat.{u}} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective f.homV ∧ Function.Bijective f.homE := by
  refine ⟨fun _ ↦ ?_, fun ⟨hbijV, hbijE⟩ ↦ ?_⟩
  · obtain ⟨hinjV, hinjE⟩ := (mono_iff f).mp inferInstance
    obtain ⟨hsurjV, hsurjE⟩ := (epi_iff f).mp inferInstance
    exact ⟨⟨hinjV, hsurjV⟩, ⟨hinjE, hsurjE⟩⟩
  · have : IsIso f.homV := (PaperLib.FintypeCat.isIso_iff_bijective f.homV).mpr hbijV
    have : IsIso f.homE := (PaperLib.FintypeCat.isIso_iff_bijective f.homE).mpr hbijE
    exact ⟨⟨(isoMk (asIso f.homV) (asIso f.homE) f.comm).inv,
      (isoMk (asIso f.homV) (asIso f.homE) f.comm).hom_inv_id,
      (isoMk (asIso f.homV) (asIso f.homE) f.comm).inv_hom_id⟩⟩

/-- `FinUndirGraphCat.{u}` is a balanced category. -/
instance instBalanced : Balanced FinUndirGraphCat.{u} where
  isIso_of_mono_of_epi f hm he := by
    obtain ⟨hinjV, hinjE⟩ := (mono_iff f).mp hm
    obtain ⟨hsurjV, hsurjE⟩ := (epi_iff f).mp he
    exact (isIso_iff f).mpr ⟨⟨hinjV, hsurjV⟩, ⟨hinjE, hsurjE⟩⟩

private theorem hasPushout_finUndirGraphCat {A B D : FinUndirGraphCat.{u}}
    (f : A ⟶ B) (g : A ⟶ D) : _root_.CategoryTheory.Limits.HasPushout f g := by
  let PV : _root_.FintypeCat.{u} := _root_.CategoryTheory.Limits.pushout f.homV g.homV
  let inlV : B.V ⟶ PV := _root_.CategoryTheory.Limits.pushout.inl f.homV g.homV
  let inrV : D.V ⟶ PV := _root_.CategoryTheory.Limits.pushout.inr f.homV g.homV
  let PE : _root_.FintypeCat.{u} := _root_.CategoryTheory.Limits.pushout f.homE g.homE
  let inlE : B.E ⟶ PE := _root_.CategoryTheory.Limits.pushout.inl f.homE g.homE
  let inrE : D.E ⟶ PE := _root_.CategoryTheory.Limits.pushout.inr f.homE g.homE
  have : Finite (Sym2 PV) := finite_sym2_of_finite
  let SPV : _root_.FintypeCat.{u} := _root_.FintypeCat.of (Sym2 PV)
  let bInc : B.E ⟶ SPV := _root_.FintypeCat.homMk (Sym2.map inlV ∘ B.inc)
  let dInc : D.E ⟶ SPV := _root_.FintypeCat.homMk (Sym2.map inrV ∘ D.inc)
  have hcomm_inc : f.homE ≫ bInc = g.homE ≫ dInc := _root_.FintypeCat.hom_ext _ _ fun e ↦ by
    change Sym2.map inlV (B.inc (f.homE e)) = Sym2.map inrV (D.inc (g.homE e))
    rw [f.comm e, g.comm e, Sym2.map_map, Sym2.map_map]
    have hv : (inlV ∘ f.homV : A.V → PV) = inrV ∘ g.homV := funext fun v ↦
      congrArg (fun k : A.V ⟶ PV ↦ k v)
        (_root_.CategoryTheory.Limits.pushout.condition (f := f.homV) (g := g.homV))
    rw [hv]
  let incHom : PE ⟶ SPV := _root_.CategoryTheory.Limits.pushout.desc bInc dInc hcomm_inc
  let P : FinUndirGraphCat.{u} := { V := PV, E := PE, inc := incHom }
  let inl : B ⟶ P :=
    { homV := inlV, homE := inlE
      comm := fun e ↦ congrArg (fun k : B.E ⟶ SPV ↦ k e)
        (_root_.CategoryTheory.Limits.pushout.inl_desc bInc dInc hcomm_inc) }
  let inr : D ⟶ P :=
    { homV := inrV, homE := inrE
      comm := fun e ↦ congrArg (fun k : D.E ⟶ SPV ↦ k e)
        (_root_.CategoryTheory.Limits.pushout.inr_desc bInc dInc hcomm_inc) }
  have hcond : f ≫ inl = g ≫ inr :=
    hom_ext _root_.CategoryTheory.Limits.pushout.condition
      _root_.CategoryTheory.Limits.pushout.condition
  refine _root_.CategoryTheory.Limits.HasColimit.mk
    ⟨_root_.CategoryTheory.Limits.PushoutCocone.mk inl inr hcond,
    _root_.CategoryTheory.Limits.PushoutCocone.IsColimit.mk hcond (fun s ↦ ?_) (fun _ ↦ ?_)
      (fun _ ↦ ?_) fun _ _ hm₁ hm₂ ↦ ?_⟩
  · let descV : PV ⟶ s.pt.V :=
      _root_.CategoryTheory.Limits.pushout.desc
        s.inl.homV s.inr.homV (congrArg Hom.homV s.condition)
    let descE : PE ⟶ s.pt.E :=
      _root_.CategoryTheory.Limits.pushout.desc
        s.inl.homE s.inr.homE (congrArg Hom.homE s.condition)
    have : Finite (Sym2 s.pt.V) := finite_sym2_of_finite
    let SS : _root_.FintypeCat.{u} := _root_.FintypeCat.of (Sym2 s.pt.V)
    have hcomm_s : descE ≫ _root_.FintypeCat.homMk (X := s.pt.E) (Y := SS) s.pt.inc =
        incHom ≫ _root_.FintypeCat.homMk (X := SPV) (Y := SS) (Sym2.map descV) := by
      apply _root_.CategoryTheory.Limits.pushout.hom_ext
      · rw [← Category.assoc, _root_.CategoryTheory.Limits.pushout.inl_desc, ← Category.assoc,
          _root_.CategoryTheory.Limits.pushout.inl_desc]
        refine _root_.FintypeCat.hom_ext _ _ fun e ↦ ?_
        change s.pt.inc (s.inl.homE e) = Sym2.map descV (Sym2.map inlV (B.inc e))
        rw [s.inl.comm e, Sym2.map_map]
        have hv : (descV ∘ inlV : B.V → s.pt.V) = s.inl.homV := funext fun v ↦
          congrArg (fun k : B.V ⟶ s.pt.V ↦ k v)
            (_root_.CategoryTheory.Limits.pushout.inl_desc s.inl.homV s.inr.homV
              (congrArg Hom.homV s.condition))
        rw [hv]
      · rw [← Category.assoc, _root_.CategoryTheory.Limits.pushout.inr_desc, ← Category.assoc,
          _root_.CategoryTheory.Limits.pushout.inr_desc]
        refine _root_.FintypeCat.hom_ext _ _ fun e ↦ ?_
        change s.pt.inc (s.inr.homE e) = Sym2.map descV (Sym2.map inrV (D.inc e))
        rw [s.inr.comm e, Sym2.map_map]
        have hv : (descV ∘ inrV : D.V → s.pt.V) = s.inr.homV := funext fun v ↦
          congrArg (fun k : D.V ⟶ s.pt.V ↦ k v)
            (_root_.CategoryTheory.Limits.pushout.inr_desc s.inl.homV s.inr.homV
              (congrArg Hom.homV s.condition))
        rw [hv]
    exact { homV := descV, homE := descE
            comm := fun e ↦ congrArg (fun k : PE ⟶ SS ↦ k e) hcomm_s }
  · exact hom_ext (_root_.CategoryTheory.Limits.pushout.inl_desc _ _ _)
      (_root_.CategoryTheory.Limits.pushout.inl_desc _ _ _)
  · exact hom_ext (_root_.CategoryTheory.Limits.pushout.inr_desc _ _ _)
      (_root_.CategoryTheory.Limits.pushout.inr_desc _ _ _)
  · exact hom_ext
      (_root_.CategoryTheory.Limits.pushout.hom_ext
        ((congrArg Hom.homV hm₁).trans (_root_.CategoryTheory.Limits.pushout.inl_desc _ _ _).symm)
        ((congrArg Hom.homV hm₂).trans (_root_.CategoryTheory.Limits.pushout.inr_desc _ _ _).symm))
      (_root_.CategoryTheory.Limits.pushout.hom_ext
        ((congrArg Hom.homE hm₁).trans (_root_.CategoryTheory.Limits.pushout.inl_desc _ _ _).symm)
        ((congrArg Hom.homE hm₂).trans (_root_.CategoryTheory.Limits.pushout.inr_desc _ _ _).symm))

/-- `FinUndirGraphCat.{u}` admits all binary pushouts, constructed componentwise on vertices and
edges in `_root_.FintypeCat.{u}`. -/
instance instHasPushouts : _root_.CategoryTheory.Limits.HasPushouts FinUndirGraphCat.{u} :=
  have {A B D : FinUndirGraphCat.{u}} {f : A ⟶ B} {g : A ⟶ D} :
      _root_.CategoryTheory.Limits.HasColimit (_root_.CategoryTheory.Limits.span f g) :=
    hasPushout_finUndirGraphCat f g
  _root_.CategoryTheory.Limits.hasPushouts_of_hasColimit_span FinUndirGraphCat.{u}

/-- Every epimorphism in `FinUndirGraphCat.{u}` is a strong epimorphism. -/
instance instStrongEpiCategory : StrongEpiCategory FinUndirGraphCat.{u} where
  strongEpi_of_epi {A B} p hp :=
    { epi := hp
      llp := fun {X Y} m hm ↦ ⟨fun {f g} sq ↦ ⟨⟨by
        obtain ⟨hpV, hpE⟩ := (epi_iff p).mp hp
        obtain ⟨hmV, hmE⟩ := (mono_iff m).mp hm
        have hexV (b : B.V) : ∃ x : X.V, m.homV x = g.homV b :=
          let ⟨a, ha⟩ := hpV b; ⟨f.homV a, ha ▸ congrArg (fun k : A ⟶ Y ↦ k.homV a) sq.w⟩
        have hexE (e : B.E) : ∃ d : X.E, m.homE d = g.homE e :=
          let ⟨c, hc⟩ := hpE e; ⟨f.homE c, hc ▸ congrArg (fun k : A ⟶ Y ↦ k.homE c) sq.w⟩
        let lV : B.V ⟶ X.V := _root_.FintypeCat.homMk fun b ↦ (hexV b).choose
        let lE : B.E ⟶ X.E := _root_.FintypeCat.homMk fun e ↦ (hexE e).choose
        have hlV_spec : (m.homV ∘ lV : B.V → Y.V) = g.homV := funext fun b ↦ (hexV b).choose_spec
        exact
          { l :=
              { homV := lV
                homE := lE
                comm := fun e ↦ Sym2.map.injective hmV (by
                  rw [← m.comm (lE e), Sym2.map_map, hlV_spec, ← g.comm e]
                  exact congrArg Y.inc ((hexE e).choose_spec)) }
            fac_left := hom_ext
              (_root_.FintypeCat.hom_ext _ _ fun a ↦ hmV (((hexV (p.homV a)).choose_spec).trans
                (congrArg (fun k : A ⟶ Y ↦ k.homV a) sq.w).symm))
              (_root_.FintypeCat.hom_ext _ _ fun c ↦ hmE (((hexE (p.homE c)).choose_spec).trans
                (congrArg (fun k : A ⟶ Y ↦ k.homE c) sq.w).symm))
            fac_right := hom_ext (_root_.FintypeCat.hom_ext _ _ fun b ↦ (hexV b).choose_spec)
              (_root_.FintypeCat.hom_ext _ _ fun e ↦ (hexE e).choose_spec) }⟩⟩⟩ }

/-- On `FinUndirGraphCat.{u}`, `(epimorphisms, monomorphisms)` forms a proper factorization
system. -/
instance instIsProperFactorization :
    MorphismProperty.IsProperFactorization
      (epimorphisms FinUndirGraphCat.{u})
      (monomorphisms FinUndirGraphCat.{u}) := by
  refine (MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory
    (C := FinUndirGraphCat.{u})).mpr ⟨inferInstance, ⟨fun {G H} f ↦ ?_⟩⟩
  let IV : _root_.FintypeCat.{u} := _root_.FintypeCat.of (Set.range f.homV)
  let IE : _root_.FintypeCat.{u} := _root_.FintypeCat.of (Set.range f.homE)
  let Iinc : IE → Sym2 IV :=
    fun e' ↦ Sym2.map (Set.rangeFactorization f.homV) (G.inc e'.2.choose)
  have hIinc (e : G.E) (e' : IE) (he : f.homE e = e'.1) :
      Iinc e' = Sym2.map (Set.rangeFactorization f.homV) (G.inc e) :=
    Sym2.map.injective (Subtype.val_injective (p := (· ∈ Set.range f.homV))) (by
      change Sym2.map Subtype.val
        (Sym2.map (Set.rangeFactorization f.homV) (G.inc e'.2.choose)) = _
      rw [Sym2.map_map, Sym2.map_map]
      change Sym2.map f.homV (G.inc e'.2.choose) = Sym2.map f.homV (G.inc e)
      rw [← f.comm e'.2.choose, ← f.comm e, e'.2.choose_spec, he])
  exact ⟨{
    Z := { V := IV, E := IE, inc := Iinc }
    i := { homV := _root_.FintypeCat.homMk (Set.rangeFactorization f.homV)
           homE := _root_.FintypeCat.homMk (Set.rangeFactorization f.homE)
           comm := fun e ↦ hIinc e (Set.rangeFactorization f.homE e) rfl }
    p := { homV := _root_.FintypeCat.homMk Subtype.val
           homE := _root_.FintypeCat.homMk Subtype.val
           comm := fun e' ↦ by
             let e : G.E := e'.2.choose
             have he : f.homE e = e'.1 := e'.2.choose_spec
             change H.inc e'.1 =
               Sym2.map Subtype.val (Sym2.map (Set.rangeFactorization f.homV) (G.inc e))
             rw [Sym2.map_map, ← he, f.comm e]; rfl }
    fac := hom_ext (_root_.FintypeCat.hom_ext _ _ fun _ ↦ rfl)
      (_root_.FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    hi := (epi_iff _).mpr ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩,
      fun ⟨_, e, he⟩ ↦ ⟨e, Subtype.ext he⟩⟩
    hp := (mono_iff _).mpr ⟨Subtype.val_injective, Subtype.val_injective⟩ }⟩

/-- `FinUndirGraphCat.{u}` admits strong epi–mono factorizations and hence all categorical
images. -/
instance instHasStrongEpiMonoFactorisations :
    _root_.CategoryTheory.Limits.HasStrongEpiMonoFactorisations FinUndirGraphCat.{u} :=
  ((MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff
    (C := FinUndirGraphCat.{u})).mp inferInstance).1

/-- `FinUndirGraphCat.{u}` admits all categorical coimages. -/
instance instHasCoimages : Limits.HasCoimages FinUndirGraphCat.{u} :=
  MorphismProperty.hasCoimages_of_isProperFactorization_epi_mono

/-- In `FinUndirGraphCat.{u}`, `Limits.coimage.ι f` is always a monomorphism. -/
instance instMonoCoimageι {G H : FinUndirGraphCat.{u}} (f : G ⟶ H) :
    Mono (Limits.coimage.ι f) :=
  MorphismProperty.mono_coimage_ι_of_isProperFactorization_epi_mono f

/-- In `FinUndirGraphCat.{u}`, `Mono f ↔ IsIso (Limits.coimage.π f)`. -/
theorem mono_iff_isIso_coimage_π
    ⦃G H : FinUndirGraphCat.{u}⦄ (f : G ⟶ H) :
    Mono f ↔ IsIso (Limits.coimage.π f) :=
  MorphismProperty.mono_iff_isIso_coimage_π_of_proper_epi_mono f

/-- Every Pultr quotient morphism in `FinUndirGraphCat.{u}` is an epimorphism. -/
theorem epi_of_isPultrQuotient :
    ∀ ⦃G H : FinUndirGraphCat.{u}⦄ (e : G ⟶ H), IsPultrQuotient e → Epi e :=
  fun _ _ e hq ↦ epi_of_isPultrQuotient_of_hasStrongEpiMonoFactorisations e hq

/-- Every finite undirected multigraph `G : FinUndirGraphCat.{u}` has finitely many subobjects. -/
theorem finite_subobject (G : FinUndirGraphCat.{u}) : Finite (Subobject G) := by
  refine Finite.of_injective
    (fun s : Subobject G ↦
      (Set.range (s.arrow : (s : FinUndirGraphCat.{u}) ⟶ G).homV,
       Set.range (s.arrow : (s : FinUndirGraphCat.{u}) ⟶ G).homE))
    fun s₁ s₂ hrange ↦ ?_
  have hV_eq := congrArg _root_.Prod.fst hrange
  have hE_eq := congrArg _root_.Prod.snd hrange
  have hle_of_range {S₁ S₂ : FinUndirGraphCat.{u}} (ι₁ : S₁ ⟶ G) (ι₂ : S₂ ⟶ G) [Mono ι₂]
      (hsubV : Set.range ι₁.homV ⊆ Set.range ι₂.homV)
      (hsubE : Set.range ι₁.homE ⊆ Set.range ι₂.homE) : ∃ φ : S₁ ⟶ S₂, φ ≫ ι₂ = ι₁ := by
    obtain ⟨hinjV, _⟩ := (mono_iff ι₂).mp inferInstance
    have hexV (v : S₁.V) : ∃ w : S₂.V, ι₂.homV w = ι₁.homV v := hsubV ⟨v, rfl⟩
    have hexE (e : S₁.E) : ∃ d : S₂.E, ι₂.homE d = ι₁.homE e := hsubE ⟨e, rfl⟩
    let φV : S₁.V ⟶ S₂.V := _root_.FintypeCat.homMk fun v ↦ (hexV v).choose
    let φE : S₁.E ⟶ S₂.E := _root_.FintypeCat.homMk fun e ↦ (hexE e).choose
    have hφV_spec : (ι₂.homV ∘ φV : S₁.V → G.V) = ι₁.homV := funext fun v ↦ (hexV v).choose_spec
    exact ⟨{ homV := φV
             homE := φE
             comm := fun e ↦ Sym2.map.injective hinjV (by
               rw [← ι₂.comm (φE e), Sym2.map_map, hφV_spec, ← ι₁.comm e]
               exact congrArg G.inc ((hexE e).choose_spec)) },
      hom_ext (_root_.FintypeCat.hom_ext _ _ fun v ↦ (hexV v).choose_spec)
        (_root_.FintypeCat.hom_ext _ _ fun e ↦ (hexE e).choose_spec)⟩
  obtain ⟨φ, hφ⟩ := hle_of_range s₁.arrow s₂.arrow hV_eq.le hE_eq.le
  obtain ⟨ψ, hψ⟩ := hle_of_range s₂.arrow s₁.arrow hV_eq.ge hE_eq.ge
  exact le_antisymm (Subobject.le_of_comm φ hφ) (Subobject.le_of_comm ψ hψ)

/-- `Subobject G` is finite for every `G : FinUndirGraphCat.{u}`. -/
instance instFiniteSubobject (G : FinUndirGraphCat.{u}) : Finite (Subobject G) :=
  finite_subobject G

/-- Every finite undirected multigraph `G : FinUndirGraphCat.{u}` has finitely many quotient
objects. -/
theorem finite_quotientObject (G : FinUndirGraphCat.{u}) : Finite (QuotientObject G) := by
  have : Finite (Setoid G.V) := Finite.of_injective (fun s : Setoid G.V ↦ s.r) fun _ _ h ↦
    Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b)
  have : Finite (Setoid G.E) := Finite.of_injective (fun s : Setoid G.E ↦ s.r) fun _ _ h ↦
    Setoid.ext fun a b ↦ iff_of_eq (congrFun (congrFun h a) b)
  refine Finite.of_injective
    (fun q : QuotientObject G ↦ (Setoid.ker q.arrow.homV, Setoid.ker q.arrow.homE))
    fun q₁ q₂ hker ↦ ?_
  have hkerV := congrArg _root_.Prod.fst hker
  have hkerE := congrArg _root_.Prod.snd hker
  have hle_of_ker {a b : QuotientObject G}
      (hV : Setoid.ker a.arrow.homV ≤ Setoid.ker b.arrow.homV)
      (hE : Setoid.ker a.arrow.homE ≤ Setoid.ker b.arrow.homE) : b ≤ a := by
    obtain ⟨hsurjV, hsurjE⟩ := (epi_iff a.arrow).mp inferInstance
    let φV : a.obj.V ⟶ b.obj.V :=
      _root_.FintypeCat.homMk fun v ↦ b.arrow.homV (hsurjV v).choose
    let φE : a.obj.E ⟶ b.obj.E :=
      _root_.FintypeCat.homMk fun e ↦ b.arrow.homE (hsurjE e).choose
    have hφV_fac : (φV ∘ a.arrow.homV : G.V → b.obj.V) = b.arrow.homV :=
      funext fun v ↦ hV (hsurjV (a.arrow.homV v)).choose_spec
    let φ : a.obj ⟶ b.obj :=
      { homV := φV
        homE := φE
        comm := fun e' ↦ by
          let e : G.E := (hsurjE e').choose
          have he : a.arrow.homE e = e' := (hsurjE e').choose_spec
          change b.obj.inc (b.arrow.homE e) = Sym2.map φV (a.obj.inc e')
          rw [b.arrow.comm e, ← he, a.arrow.comm e, Sym2.map_map, hφV_fac] }
    rw [← a.mk_arrow, ← b.mk_arrow]
    exact QuotientObject.mk_le_mk_of_comm φ
      (hom_ext (_root_.FintypeCat.hom_ext _ _ fun v ↦ congrFun hφV_fac v)
        (_root_.FintypeCat.hom_ext _ _ fun e ↦ hE (hsurjE (a.arrow.homE e)).choose_spec))
  exact le_antisymm (hle_of_ker hkerV.ge hkerE.ge) (hle_of_ker hkerV.le hkerE.le)

/-- `QuotientObject G` is finite for every `G : FinUndirGraphCat.{u}`. -/
instance instFiniteQuotientObject (G : FinUndirGraphCat.{u}) : Finite (QuotientObject G) :=
  finite_quotientObject G

/-- Every `G : FinUndirGraphCat.{u}` has finitely many maximal proper quotient objects. -/
theorem finite_coatom_quotientObject (G : FinUndirGraphCat.{u}) :
    Finite { q : QuotientObject G // IsCoatom q } := Subtype.finite

/-- `<` on `QuotientObject G` is well-founded for every `G : FinUndirGraphCat.{u}`. -/
theorem wellFoundedLT_quotientObject (G : FinUndirGraphCat.{u}) :
    WellFoundedLT (QuotientObject G) := Finite.to_wellFoundedLT

/-- Every proper quotient object `q < ⊤` of `G : FinUndirGraphCat.{u}` lies below a coatom. -/
theorem exists_coatom_ge_of_lt_top {G : FinUndirGraphCat.{u}}
    (q : QuotientObject G) (hq : q < ⊤) :
    ∃ q' : QuotientObject G, IsCoatom q' ∧ q ≤ q' := by
  have : WellFoundedGT (QuotientObject G) := Finite.to_wellFoundedGT
  exact (eq_top_or_exists_le_coatom q).resolve_left hq.ne

/-- `epimorphisms FinUndirGraphCat.{u}` is quotient-well-founded. -/
instance instIsQuotientWellFoundedEpimorphisms :
    MorphismProperty.IsQuotientWellFounded (epimorphisms FinUndirGraphCat.{u}) :=
  isQuotientWellFounded_epimorphisms_of_finite_quotientObject finite_quotientObject

/-- The category `FinUndirGraphCat.{u}` of finite undirected multigraphs is combinatorial, proved
via Pultr's subobject-finite combinatoriality theorem (`isCombinatorial_of_finite_subobject`). -/
instance instIsCombinatorial : IsCombinatorial FinUndirGraphCat.{u} :=
  isCombinatorial_of_finite_subobject finite_subobject fun _ _ _ F hF ↦
    have hq := IsPultrQuotient.of_isImage F hF
    have := epi_of_isPultrQuotient F.e hq
    hq.extremalEpi

/-- The 2-vertex dipole graph in `FinUndirGraphCat.{u}`, with two parallel edges connecting
`ULift.up false` and `ULift.up true`. -/
@[expose]
def dipoleGraph : FinUndirGraphCat.{u} where
  V := _root_.FintypeCat.of (ULift.{u} Bool)
  E := _root_.FintypeCat.of (ULift.{u} Bool)
  inc _ := s(ULift.up false, ULift.up true)

/-- The 2-vertex, 2-loop graph in `FinUndirGraphCat.{u}`, with one self-loop at each vertex. -/
@[expose]
def twoLoopsGraph : FinUndirGraphCat.{u} where
  V := _root_.FintypeCat.of (ULift.{u} Bool)
  E := _root_.FintypeCat.of (ULift.{u} Bool)
  inc e := s(e, e)

/-- Non-isomorphism sanity check: the 2-vertex dipole and the 2-vertex 2-loop graph have identical
vertex and edge cardinalities (`2` and `2`) yet are non-isomorphic in `FinUndirGraphCat.{u}`. -/
theorem not_nonempty_iso_dipoleGraph_twoLoopsGraph :
    ¬ Nonempty (dipoleGraph.{u} ≅ twoLoopsGraph.{u}) := by
  rintro ⟨φ⟩
  obtain ⟨⟨hinjV, _⟩, _⟩ := (isIso_iff φ.hom).mp inferInstance
  have hcomm := φ.hom.comm (ULift.up false)
  change s(φ.hom.homE (ULift.up false), φ.hom.homE (ULift.up false)) =
    s(φ.hom.homV (ULift.up false), φ.hom.homV (ULift.up true)) at hcomm
  have hpair := Sym2.eq_iff.mp hcomm
  have hv_eq : φ.hom.homV (ULift.up false) = φ.hom.homV (ULift.up true) := by
    rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₁.symm.trans h₂
    · exact h₂.symm.trans h₁
  exact absurd (congrArg ULift.down (hinjV hv_eq)) Bool.false_ne_true

/-- Hom-counting separation sanity check: combinatoriality of `FinUndirGraphCat.{u}` separates the
non-isomorphic 2-edge graphs `dipoleGraph` and `twoLoopsGraph` by a finite test graph `X`. -/
theorem exists_natCard_hom_ne_dipoleGraph_twoLoopsGraph :
    ∃ X : FinUndirGraphCat.{u},
      Nat.card (X ⟶ dipoleGraph.{u}) ≠ Nat.card (X ⟶ twoLoopsGraph.{u}) := by
  by_contra! hall
  exact not_nonempty_iso_dipoleGraph_twoLoopsGraph
    (IsCombinatorial.nonempty_iso_of_natCard_hom_eq hall)

end FinUndirGraphCat
end FinUndirGraph
end PaperLib.CategoryTheory
