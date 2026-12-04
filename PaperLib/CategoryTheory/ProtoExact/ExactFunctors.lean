module

public import PaperLib.CategoryTheory.ProtoExact.GrothendieckGroup
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Exact Functors and Product Proto-Exact Structures

This module develops exact functors between proto-exact categories, induced maps on Grothendieck
groups, opposite exact functors, and componentwise product proto-exact structures `P.prod Q`,
building on `PaperLib.CategoryTheory.ProtoExact.GrothendieckGroup`.

## Main declarations

* `CategoryTheory.ProtoExact.ExactFunctor`: exact functors preserving zero objects, admissible
  monomorphisms, admissible epimorphisms, and admissible pullback squares, with `mapK0`, `id`,
  `comp`, `ofNatIso`, `op`, `fst`, `snd`, and `prod`.
* `CategoryTheory.ProtoExactStructure.isZero_prod_zero`,
  `CategoryTheory.ProtoExactStructure.prod`, `CategoryTheory.AdmissibleExtension.prod`:
  componentwise product proto-exact structures and product admissible extensions.

## References

* Tobias Dyckerhoff and Mikhail Kapranov, *Higher Segal Spaces*, Lecture Notes in Mathematics
  **2244**, Springer, 2019.
* Matt Szczęsny, *Representations of quivers over $\mathbb{F}_1$ and Hall algebras*, Bull.
  London Math. Soc. **44** (2012), 237–254.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Exact functors between proto-exact categories -/

namespace ProtoExact

/-- An exact functor between proto-exact categories `(C, P)` and `(D, Q)` is a functor `C ⥤ D`
preserving zero objects, admissible monomorphisms, admissible epimorphisms, and pullback squares
of admissible monomorphisms along admissible epimorphisms. -/
structure ExactFunctor
    {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]
    (P : ProtoExactStructure C) (Q : ProtoExactStructure D) where
  /-- The underlying functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- Zero objects are sent to zero objects. -/
  map_isZero : ∀ {Z : C}, IsZero Z → IsZero (toFunctor.obj Z)
  /-- Admissible monomorphisms are preserved. -/
  map_admissibleMono : ∀ {X Y : C} {f : X ⟶ Y},
    P.admissibleMonos f → Q.admissibleMonos (toFunctor.map f)
  /-- Admissible epimorphisms are preserved. -/
  map_admissibleEpi : ∀ {X Y : C} {f : X ⟶ Y},
    P.admissibleEpis f → Q.admissibleEpis (toFunctor.map f)
  /-- Pullback squares of an admissible monomorphism along an admissible epimorphism are
  preserved. -/
  map_isPullback :
    ∀ {A B C' D' : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D'} {i₂ : C' ⟶ D'},
      P.admissibleMonos i₁ → P.admissibleMonos i₂ → P.admissibleEpis p₁ → P.admissibleEpis p₂ →
      IsPullback i₁ p₁ p₂ i₂ →
      IsPullback (toFunctor.map i₁) (toFunctor.map p₁) (toFunctor.map p₂) (toFunctor.map i₂)

namespace ExactFunctor

section Basic

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]
variable {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [HasZeroObject E]
variable {P : ProtoExactStructure C} {Q : ProtoExactStructure D} {R : ProtoExactStructure E}

instance : CoeOut (ExactFunctor P Q) (C ⥤ D) where coe F := F.toFunctor

/-- Two exact functors are equal if their underlying functors are equal. -/
@[ext]
theorem ext {F G : ExactFunctor P Q} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; simp only [mk.injEq]; exact h

/-- An exact functor preserves zero morphisms. -/
instance preservesZeroMorphisms (F : ExactFunctor P Q) :
    F.toFunctor.PreservesZeroMorphisms where
  map_zero X Y := by
    have hZ : IsZero (F.toFunctor.obj (0 : C)) := F.map_isZero (isZero_zero C)
    have hcomp : (0 : X ⟶ Y) = (0 : X ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ Y) := by simp
    rw [hcomp, F.toFunctor.map_comp, hZ.eq_zero_of_src (F.toFunctor.map _), comp_zero]

/-- An exact functor preserves pushout squares of an admissible monomorphism along an admissible
epimorphism. -/
theorem map_isPushout (F : ExactFunctor P Q)
    {A B C' D' : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D'} {i₂ : C' ⟶ D'}
    (hi₁ : P.admissibleMonos i₁) (hi₂ : P.admissibleMonos i₂)
    (hp₁ : P.admissibleEpis p₁) (hp₂ : P.admissibleEpis p₂)
    (hpo : IsPushout i₁ p₁ p₂ i₂) :
    IsPushout (F.toFunctor.map i₁) (F.toFunctor.map p₁) (F.toFunctor.map p₂) (F.toFunctor.map i₂) :=
  (Q.isPullback_iff_isPushout (F.map_admissibleMono hi₁) (F.map_admissibleMono hi₂)
    (F.map_admissibleEpi hp₁) (F.map_admissibleEpi hp₂)).mp
    (F.map_isPullback hi₁ hi₂ hp₁ hp₂
      ((P.isPullback_iff_isPushout hi₁ hi₂ hp₁ hp₂).mpr hpo))

/-- An exact functor sends admissible extensions to admissible extensions. -/
noncomputable def mapAdmissibleExtension (F : ExactFunctor P Q) {A B C' : C}
    (ext : AdmissibleExtension P A B C') :
    AdmissibleExtension Q (F.toFunctor.obj A) (F.toFunctor.obj B) (F.toFunctor.obj C') :=
  AdmissibleExtension.ofIsPullbackOfIsZero (F.map_isZero (isZero_zero C))
    (F.toFunctor.map ext.hom) (F.toFunctor.map ext.epi)
    (F.map_admissibleMono ext.admMono) (F.map_admissibleEpi ext.admEpi)
    (by
      have hpb := F.map_isPullback ext.admMono (P.zero_to_mem' C') (P.to_zero_mem' A)
        ext.admEpi ext.isPullback
      simpa using hpb)

/-- An exact functor induces an additive homomorphism on Grothendieck groups. -/
def mapK0 (F : ExactFunctor P Q) : GrothendieckGroup P →+ GrothendieckGroup Q :=
  GrothendieckGroup.lift P
    (fun A => GrothendieckGroup.of Q (F.toFunctor.obj A))
    (fun e => GrothendieckGroup.of_congr Q (F.toFunctor.mapIso e))
    (fun ext => GrothendieckGroup.of_extension Q (F.mapAdmissibleExtension ext))

/-- Evaluation of `ExactFunctor.mapK0` on object classes. -/
@[simp]
theorem mapK0_of (F : ExactFunctor P Q) (A : C) :
    F.mapK0 (GrothendieckGroup.of P A) = GrothendieckGroup.of Q (F.toFunctor.obj A) :=
  GrothendieckGroup.lift_of P
    (fun A => GrothendieckGroup.of Q (F.toFunctor.obj A))
    (fun e => GrothendieckGroup.of_congr Q (F.toFunctor.mapIso e))
    (fun ext => GrothendieckGroup.of_extension Q (F.mapAdmissibleExtension ext)) A

/-- The identity exact functor on `(C, P)`. -/
protected def id (P : ProtoExactStructure C) : ExactFunctor P P where
  toFunctor := 𝟭 C
  map_isZero hZ := hZ
  map_admissibleMono hf := hf
  map_admissibleEpi hf := hf
  map_isPullback _ _ _ _ hpb := hpb

/-- Composition of exact functors. -/
protected def comp (F : ExactFunctor P Q) (G : ExactFunctor Q R) : ExactFunctor P R where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_isZero hZ := G.map_isZero (F.map_isZero hZ)
  map_admissibleMono hf := G.map_admissibleMono (F.map_admissibleMono hf)
  map_admissibleEpi hf := G.map_admissibleEpi (F.map_admissibleEpi hf)
  map_isPullback hi₁ hi₂ hp₁ hp₂ hpb :=
    G.map_isPullback (F.map_admissibleMono hi₁) (F.map_admissibleMono hi₂)
      (F.map_admissibleEpi hp₁) (F.map_admissibleEpi hp₂)
      (F.map_isPullback hi₁ hi₂ hp₁ hp₂ hpb)

/-- `mapK0` preserves the identity exact functor. -/
@[simp]
theorem mapK0_id (P : ProtoExactStructure C) :
    (ExactFunctor.id P).mapK0 = AddMonoidHom.id (GrothendieckGroup P) := by
  ext A; simp only [mapK0_of, ExactFunctor.id, AddMonoidHom.id_apply]; rfl

/-- `mapK0` preserves composition of exact functors. -/
@[simp]
theorem mapK0_comp (F : ExactFunctor P Q) (G : ExactFunctor Q R) :
    (F.comp G).mapK0 = G.mapK0.comp F.mapK0 := by
  ext A; simp only [AddMonoidHom.comp_apply, mapK0_of]; rfl

/-- A functor naturally isomorphic to an exact functor is exact. -/
def ofNatIso (F : ExactFunctor P Q) {G : C ⥤ D} (e : F.toFunctor ≅ G) : ExactFunctor P Q where
  toFunctor := G
  map_isZero hZ := (F.map_isZero hZ).of_iso (e.app _).symm
  map_admissibleMono {X Y f} hf :=
    (Q.admissibleMonos.arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mp (F.map_admissibleMono hf)
  map_admissibleEpi {X Y f} hf :=
    (Q.admissibleEpis.arrow_mk_iso_iff
      (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).mp (F.map_admissibleEpi hf)
  map_isPullback hi₁ hi₂ hp₁ hp₂ hpb :=
    (F.map_isPullback hi₁ hi₂ hp₁ hp₂ hpb).of_iso
      (e.app _) (e.app _) (e.app _) (e.app _)
      (e.hom.naturality _) (e.hom.naturality _)
      (e.hom.naturality _) (e.hom.naturality _)

end Basic

end ExactFunctor

end ProtoExact


namespace ProtoExactStructure

section Product

/-- The pair of chosen zero objects `((0 : C), (0 : D))` is a zero object in `C × D`. -/
theorem isZero_prod_zero (C : Type u₁) [Category.{v₁} C] [HasZeroObject C]
    (D : Type u₂) [Category.{v₂} D] [HasZeroObject D] :
    IsZero (((0 : C), (0 : D)) : C × D) where
  unique_to Y := ⟨⟨((isZero_zero C).to_ Y.1, (isZero_zero D).to_ Y.2)⟩,
    fun f => Prod.hom_ext ((isZero_zero C).eq_to f.1) ((isZero_zero D).eq_to f.2)⟩
  unique_from Y := ⟨⟨((isZero_zero C).from_ Y.1, (isZero_zero D).from_ Y.2)⟩,
    fun f => Prod.hom_ext ((isZero_zero C).eq_from f.1) ((isZero_zero D).eq_from f.2)⟩

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]

/-- The componentwise proto-exact structure `P.prod Q` on the product category `C × D`. -/
def prod (P : ProtoExactStructure C) (Q : ProtoExactStructure D) :
    ProtoExactStructure (C × D) where
  inflations := P.inflations.prod Q.inflations
  deflations := P.deflations.prod Q.deflations
  zero_to_mem_inflations {Z A} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_src f 0
    have e := hZ.iso (isZero_prod_zero C D)
    exact ⟨P.zero_to_mem (IsZero.of_iso (isZero_zero C) ((CategoryTheory.Prod.fst C D).mapIso e)),
      Q.zero_to_mem (IsZero.of_iso (isZero_zero D) ((CategoryTheory.Prod.snd C D).mapIso e))⟩
  to_zero_mem_deflations {A Z} f hZ := by
    obtain rfl : f = 0 := hZ.eq_of_tgt f 0
    have e := hZ.iso (isZero_prod_zero C D)
    exact ⟨P.to_zero_mem (IsZero.of_iso (isZero_zero C) ((CategoryTheory.Prod.fst C D).mapIso e)),
      Q.to_zero_mem (IsZero.of_iso (isZero_zero D) ((CategoryTheory.Prod.snd C D).mapIso e))⟩
  inflations_comp := ⟨fun _ _ hf hg =>
    ⟨P.comp_mono.comp_mem _ _ hf.1 hg.1, Q.comp_mono.comp_mem _ _ hf.2 hg.2⟩⟩
  deflations_comp := ⟨fun _ _ hf hg =>
    ⟨P.comp_epi.comp_mem _ _ hf.1 hg.1, Q.comp_epi.comp_mem _ _ hf.2 hg.2⟩⟩
  of_isIso_mem_inflations _ _ := by
    rename_i f _
    have : IsIso f.1 := (CategoryTheory.Prod.fst C D).map_isIso f
    have : IsIso f.2 := (CategoryTheory.Prod.snd C D).map_isIso f
    exact ⟨P.of_isIso_mem_inflations f.1, Q.of_isIso_mem_inflations f.2⟩
  of_isIso_mem_deflations _ _ := by
    rename_i f _
    have : IsIso f.1 := (CategoryTheory.Prod.fst C D).map_isIso f
    have : IsIso f.2 := (CategoryTheory.Prod.snd C D).map_isIso f
    exact ⟨P.of_isIso_mem_deflations f.1, Q.of_isIso_mem_deflations f.2⟩
  isPullback_iff_isPushout {A B C' D' i₁ p₁ p₂ i₂} hi₁ hi₂ hp₁ hp₂ := by
    have hpb : IsPullback i₁ p₁ p₂ i₂ ↔
        IsPullback i₁.1 p₁.1 p₂.1 i₂.1 ∧ IsPullback i₁.2 p₁.2 p₂.2 i₂.2 :=
      ⟨fun h => ⟨h.fst, h.snd⟩, fun h => IsPullback.prod h.1 h.2⟩
    have hpo : IsPushout i₁ p₁ p₂ i₂ ↔
        IsPushout i₁.1 p₁.1 p₂.1 i₂.1 ∧ IsPushout i₁.2 p₁.2 p₂.2 i₂.2 :=
      ⟨fun h => ⟨h.fst, h.snd⟩, fun h => IsPushout.prod h.1 h.2⟩
    rw [hpb, hpo]
    refine and_congr ?_ ?_
    · exact P.isPullback_iff_isPushout hi₁.1 hi₂.1 hp₁.1 hp₂.1
    · exact Q.isPullback_iff_isPushout hi₁.2 hi₂.2 hp₁.2 hp₂.2
  exists_isPullback i₂ p₂ hi₂ hp₂ := by
    obtain ⟨A₁, i₁₁, p₁₁, hi₁₁, hp₁₁, hpb₁⟩ := P.exists_pullback hi₂.1 hp₂.1
    obtain ⟨A₂, i₁₂, p₁₂, hi₁₂, hp₁₂, hpb₂⟩ := Q.exists_pullback hi₂.2 hp₂.2
    exact ⟨(A₁, A₂), (i₁₁, i₁₂), (p₁₁, p₁₂), ⟨hi₁₁, hi₁₂⟩, ⟨hp₁₁, hp₁₂⟩,
      IsPullback.prod hpb₁ hpb₂⟩
  exists_isPushout i₁ p₁ hi₁ hp₁ := by
    obtain ⟨D₁, i₂₁, p₂₁, hi₂₁, hp₂₁, hpo₁⟩ := P.exists_pushout hi₁.1 hp₁.1
    obtain ⟨D₂, i₂₂, p₂₂, hi₂₂, hp₂₂, hpo₂⟩ := Q.exists_pushout hi₁.2 hp₁.2
    exact ⟨(D₁, D₂), (p₂₁, p₂₂), (i₂₁, i₂₂), ⟨hi₂₁, hi₂₂⟩, ⟨hp₂₁, hp₂₂⟩,
      IsPushout.prod hpo₁ hpo₂⟩

/-- Admissible monomorphisms of `P.prod Q` are componentwise admissible monomorphisms. -/
@[simp]
theorem prod_admissibleMonos (P : ProtoExactStructure C) (Q : ProtoExactStructure D) :
    (P.prod Q).admissibleMonos = P.admissibleMonos.prod Q.admissibleMonos := rfl

/-- Admissible epimorphisms of `P.prod Q` are componentwise admissible epimorphisms. -/
@[simp]
theorem prod_admissibleEpis (P : ProtoExactStructure C) (Q : ProtoExactStructure D) :
    (P.prod Q).admissibleEpis = P.admissibleEpis.prod Q.admissibleEpis := rfl

end Product

end ProtoExactStructure

namespace AdmissibleExtension

section Product

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]

/-- The product of two admissible extensions is an admissible extension in `(C × D, P.prod Q)`. -/
noncomputable def prod {P : ProtoExactStructure C} {Q : ProtoExactStructure D}
    {A₁ B₁ C₁ : C} {A₂ B₂ C₂ : D}
    (ext₁ : AdmissibleExtension P A₁ B₁ C₁) (ext₂ : AdmissibleExtension Q A₂ B₂ C₂) :
    AdmissibleExtension (P.prod Q) (A₁, A₂) (B₁, B₂) (C₁, C₂) :=
  ofIsPullbackOfIsZero (ProtoExactStructure.isZero_prod_zero C D)
    (ext₁.hom, ext₂.hom) (ext₁.epi, ext₂.epi)
    ⟨ext₁.admMono, ext₂.admMono⟩ ⟨ext₁.admEpi, ext₂.admEpi⟩
    (IsPullback.prod ext₁.isPullback ext₂.isPullback)

end Product

end AdmissibleExtension

namespace ProtoExact.ExactFunctor

section OppositeAndProduct

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [HasZeroObject D]
variable {C' : Type u₃} [Category.{v₃} C'] [HasZeroMorphisms C'] [HasZeroObject C']

/-- The opposite functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ` of an exact functor is exact for the opposite
proto-exact structures. -/
def op {P : ProtoExactStructure C} {Q : ProtoExactStructure D} (F : ExactFunctor P Q) :
    ExactFunctor P.op Q.op where
  toFunctor := F.toFunctor.op
  map_isZero hZ := (F.map_isZero hZ.unop).op
  map_admissibleMono {X Y f} hf := F.map_admissibleEpi (f := f.unop) hf
  map_admissibleEpi {X Y f} hf := F.map_admissibleMono (f := f.unop) hf
  map_isPullback {A B C' D' i₁ p₁ p₂ i₂} hi₁ hi₂ hp₁ hp₂ hpb := by
    have hpo : IsPushout (F.toFunctor.map p₂.unop) (F.toFunctor.map i₂.unop)
        (F.toFunctor.map i₁.unop) (F.toFunctor.map p₁.unop) :=
      F.map_isPushout (i₁ := p₂.unop) (p₁ := i₂.unop) (p₂ := i₁.unop) (i₂ := p₁.unop)
        hp₂ hp₁ hi₂ hi₁ (IsPullback.op_iff.mp hpb.flip)
    exact (IsPullback.op_iff.mpr hpo).flip

/-- The first projection `C × D ⥤ C` is an exact functor from `P.prod Q` to `P`. -/
def fst (P : ProtoExactStructure C) (Q : ProtoExactStructure D) :
    ExactFunctor (P.prod Q) P where
  toFunctor := CategoryTheory.Prod.fst C D
  map_isZero hZ :=
    IsZero.of_iso (isZero_zero C)
      ((CategoryTheory.Prod.fst C D).mapIso (hZ.iso (ProtoExactStructure.isZero_prod_zero C D)))
  map_admissibleMono hf := hf.1
  map_admissibleEpi hf := hf.1
  map_isPullback _ _ _ _ hpb := hpb.fst

/-- The second projection `C × D ⥤ D` is an exact functor from `P.prod Q` to `Q`. -/
def snd (P : ProtoExactStructure C) (Q : ProtoExactStructure D) :
    ExactFunctor (P.prod Q) Q where
  toFunctor := CategoryTheory.Prod.snd C D
  map_isZero hZ :=
    IsZero.of_iso (isZero_zero D)
      ((CategoryTheory.Prod.snd C D).mapIso (hZ.iso (ProtoExactStructure.isZero_prod_zero C D)))
  map_admissibleMono hf := hf.2
  map_admissibleEpi hf := hf.2
  map_isPullback _ _ _ _ hpb := hpb.snd

/-- The product of two exact functors is exact for the product proto-exact structures. -/
def prod {P₁ : ProtoExactStructure C} {Q₁ : ProtoExactStructure D}
    {P₂ : ProtoExactStructure C'} {Q₂ : ProtoExactStructure D}
    (F : ExactFunctor P₁ Q₁) (G : ExactFunctor P₂ Q₂) :
    ExactFunctor (P₁.prod P₂) (Q₁.prod Q₂) where
  toFunctor := F.toFunctor.prod G.toFunctor
  map_isZero hZ := by
    have e := hZ.iso (ProtoExactStructure.isZero_prod_zero C C')
    have hZ₁ : IsZero (F.toFunctor.obj _) :=
      F.map_isZero (IsZero.of_iso (isZero_zero C) ((CategoryTheory.Prod.fst C C').mapIso e))
    have hZ₂ : IsZero (G.toFunctor.obj _) :=
      G.map_isZero (IsZero.of_iso (isZero_zero C') ((CategoryTheory.Prod.snd C C').mapIso e))
    exact IsZero.of_iso (ProtoExactStructure.isZero_prod_zero D D)
      (Iso.prod (hZ₁.iso (isZero_zero D)) (hZ₂.iso (isZero_zero D)))
  map_admissibleMono hf := ⟨F.map_admissibleMono hf.1, G.map_admissibleMono hf.2⟩
  map_admissibleEpi hf := ⟨F.map_admissibleEpi hf.1, G.map_admissibleEpi hf.2⟩
  map_isPullback hi₁ hi₂ hp₁ hp₂ hpb :=
    IsPullback.prod
      (F.map_isPullback hi₁.1 hi₂.1 hp₁.1 hp₂.1 hpb.fst)
      (G.map_isPullback hi₁.2 hi₂.2 hp₁.2 hp₂.2 hpb.snd)

end OppositeAndProduct

end ProtoExact.ExactFunctor


end CategoryTheory
