module

public import PaperLib.CategoryTheory.ProtoExact.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Admissible Extensions and Admissible Subobjects in Proto-Exact Categories

This module develops admissible short exact sequences (`CategoryTheory.AdmissibleExtension`) and
admissible subobject posets (`CategoryTheory.AdmissibleSubobject`) on top of
`PaperLib.CategoryTheory.ProtoExact.Basic`.

## Main declarations

* `CategoryTheory.ProtoExactStructure.admissibleMonos`,
  `CategoryTheory.ProtoExactStructure.admissibleEpis`,
  `CategoryTheory.ProtoExactStructure.ofAdmissible`,
  `CategoryTheory.ProtoExactStructure.mono_of_admissible`,
  `CategoryTheory.ProtoExactStructure.epi_of_admissible`: compatibility API and regularity lemmas
  for admissible monomorphisms and epimorphisms.
* `CategoryTheory.AdmissibleExtension`: admissible short exact sequences `A ↪ B ↠ C'`, together
  with kernel/cokernel universal properties, existence and uniqueness up to unique isomorphism of
  quotients and kernels (`AdmissibleExtension.exists_of_admissibleMono`,
  `AdmissibleExtension.quotIso`, `AdmissibleExtension.exists_of_admissibleEpi`,
  `AdmissibleExtension.kerIso`), zero-object criteria
  (`AdmissibleExtension.isZero_right_iff_isIso`, `AdmissibleExtension.isZero_left_iff_isIso`),
  duality (`AdmissibleExtension.op`), and extension equivalence classes
  (`AdmissibleExtension.Equiv`, `AdmissibleExtension.ExtSet`).
* `CategoryTheory.AdmissibleSubobject`: the subtype `{ S : Subobject M // P.admissibleMonos
  S.arrow }` equipped with `PartialOrder`, `BoundedOrder`, `AdmissibleSubobject.mk`, and the
  admissible-inclusion preorder `AdmissibleSubobject.admLe`.

## References

* Tobias Dyckerhoff and Mikhail Kapranov, *Higher Segal Spaces*, Lecture Notes in Mathematics
  **2244**, Springer, 2019.
* Matt Szczęsny, *Representations of quivers over $\mathbb{F}_1$ and Hall algebras*, Bull.
  London Math. Soc. **44** (2012), 237–254.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject

universe v u

namespace ProtoExactStructure

section Compat

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The class of admissible monomorphisms (`inflations`) of a proto-exact structure. -/
abbrev admissibleMonos (P : ProtoExactStructure C) : MorphismProperty C := P.inflations

/-- The class of admissible epimorphisms (`deflations`) of a proto-exact structure. -/
abbrev admissibleEpis (P : ProtoExactStructure C) : MorphismProperty C := P.deflations

/-- Construct a `ProtoExactStructure C` from admissible monomorphisms and epimorphisms stated
using zero-morphisms-at-zero-objects and `MorphismProperty.isomorphisms C` inclusions. -/
def ofAdmissible
    (admissibleMonos admissibleEpis : MorphismProperty C)
    (zero_to_mem : ∀ {Z A : C}, IsZero Z → admissibleMonos (0 : Z ⟶ A))
    (to_zero_mem : ∀ {A Z : C}, IsZero Z → admissibleEpis (0 : A ⟶ Z))
    (comp_mono : admissibleMonos.IsStableUnderComposition)
    (comp_epi : admissibleEpis.IsStableUnderComposition)
    (iso_mono : MorphismProperty.isomorphisms C ≤ admissibleMonos)
    (iso_epi : MorphismProperty.isomorphisms C ≤ admissibleEpis)
    (isPullback_iff_isPushout :
      ∀ {A B C' D : C} {i₁ : A ⟶ B} {p₁ : A ⟶ C'} {p₂ : B ⟶ D} {i₂ : C' ⟶ D},
        admissibleMonos i₁ → admissibleMonos i₂ → admissibleEpis p₁ → admissibleEpis p₂ →
        CommSq i₁ p₁ p₂ i₂ → (IsPullback i₁ p₁ p₂ i₂ ↔ IsPushout i₁ p₁ p₂ i₂))
    (exists_pullback :
      ∀ {C' D B : C} {i₂ : C' ⟶ D} {p₂ : B ⟶ D},
        admissibleMonos i₂ → admissibleEpis p₂ →
        ∃ (A : C) (i₁ : A ⟶ B) (p₁ : A ⟶ C'),
          admissibleMonos i₁ ∧ admissibleEpis p₁ ∧ IsPullback i₁ p₁ p₂ i₂)
    (exists_pushout :
      ∀ {C' A B : C} {p₁ : A ⟶ C'} {i₁ : A ⟶ B},
        admissibleMonos i₁ → admissibleEpis p₁ →
        ∃ (D : C) (i₂ : C' ⟶ D) (p₂ : B ⟶ D),
          admissibleMonos i₂ ∧ admissibleEpis p₂ ∧ IsPushout i₁ p₁ p₂ i₂) :
    ProtoExactStructure C where
  inflations := admissibleMonos
  deflations := admissibleEpis
  zero_to_mem_inflations {Z M} f hZ := by
    have hf : f = 0 := hZ.eq_of_src f 0
    subst hf; exact zero_to_mem hZ
  to_zero_mem_deflations {M Z} f hZ := by
    have hf : f = 0 := hZ.eq_of_tgt f 0
    subst hf; exact to_zero_mem hZ
  inflations_comp := comp_mono
  deflations_comp := comp_epi
  of_isIso_mem_inflations _ _ := iso_mono _ (MorphismProperty.isomorphisms.infer_property _)
  of_isIso_mem_deflations _ _ := iso_epi _ (MorphismProperty.isomorphisms.infer_property _)
  isPullback_iff_isPushout hi₁ hi₂ hp₁ hp₂ :=
    ⟨fun hpb => (isPullback_iff_isPushout hi₁ hi₂ hp₁ hp₂ hpb.toCommSq).mp hpb,
     fun hpo => (isPullback_iff_isPushout hi₁ hi₂ hp₁ hp₂ hpo.toCommSq).mpr hpo⟩
  exists_isPullback i' j' hi' hj' := exists_pullback hi' hj'
  exists_isPushout i j hi hj := by
    obtain ⟨D, i₂, p₂, hi₂, hp₂, hpo⟩ := exists_pushout hi hj
    exact ⟨D, p₂, i₂, hi₂, hp₂, hpo⟩

variable (P : ProtoExactStructure C)

/-- Admissible monomorphisms are closed under composition. -/
theorem comp_mono : P.admissibleMonos.IsStableUnderComposition := P.inflations_comp

/-- Admissible epimorphisms are closed under composition. -/
theorem comp_epi : P.admissibleEpis.IsStableUnderComposition := P.deflations_comp

/-- Every isomorphism is an admissible monomorphism. -/
theorem iso_mono : MorphismProperty.isomorphisms C ≤ P.admissibleMonos :=
  fun _ _ f _ => P.of_isIso_mem_inflations f

/-- Every isomorphism is an admissible epimorphism. -/
theorem iso_epi : MorphismProperty.isomorphisms C ≤ P.admissibleEpis :=
  fun _ _ f _ => P.of_isIso_mem_deflations f

/-- Every zero morphism out of a zero object is an admissible monomorphism. -/
theorem zero_to_mem {Z A : C} (hZ : IsZero Z) : P.admissibleMonos (0 : Z ⟶ A) :=
  P.zero_to_mem_inflations 0 hZ

/-- Every zero morphism into a zero object is an admissible epimorphism. -/
theorem to_zero_mem {A Z : C} (hZ : IsZero Z) : P.admissibleEpis (0 : A ⟶ Z) :=
  P.to_zero_mem_deflations 0 hZ

/-- Every identity morphism is an admissible monomorphism. -/
theorem id_mem_admissibleMonos (A : C) : P.admissibleMonos (𝟙 A) := P.id_isInflation A

/-- Every identity morphism is an admissible epimorphism. -/
theorem id_mem_admissibleEpis (A : C) : P.admissibleEpis (𝟙 A) := P.id_isDeflation A

/-- The zero morphism out of the chosen zero object into `A` is an admissible monomorphism. -/
theorem zero_to_mem' (A : C) : P.admissibleMonos (0 : (0 : C) ⟶ A) := P.zero_isInflation A

/-- The zero morphism from `A` into the chosen zero object is an admissible epimorphism. -/
theorem to_zero_mem' (A : C) : P.admissibleEpis (0 : A ⟶ (0 : C)) := P.zero_isDeflation A

/-- Every admissible monomorphism is a monomorphism in `C`. -/
theorem mono_of_admissible {A B : C} {i : A ⟶ B} (hi : P.admissibleMonos i) : Mono i :=
  P.mono_of_isInflation hi

/-- Every admissible epimorphism is an epimorphism in `C`. -/
theorem epi_of_admissible {B D : C} {p : B ⟶ D} (hp : P.admissibleEpis p) : Epi p :=
  P.epi_of_isDeflation hp

/-- Pullback existence along admissible monomorphisms and epimorphisms. -/
theorem exists_pullback {C' D B : C} {i₂ : C' ⟶ D} {p₂ : B ⟶ D}
    (hi₂ : P.admissibleMonos i₂) (hp₂ : P.admissibleEpis p₂) :
    ∃ (A : C) (i₁ : A ⟶ B) (p₁ : A ⟶ C'),
      P.admissibleMonos i₁ ∧ P.admissibleEpis p₁ ∧ IsPullback i₁ p₁ p₂ i₂ :=
  P.exists_isPullback i₂ p₂ hi₂ hp₂

/-- Pushout existence along admissible epimorphisms and monomorphisms. -/
theorem exists_pushout {C' A B : C} {p₁ : A ⟶ C'} {i₁ : A ⟶ B}
    (hi₁ : P.admissibleMonos i₁) (hp₁ : P.admissibleEpis p₁) :
    ∃ (D : C) (i₂ : C' ⟶ D) (p₂ : B ⟶ D),
      P.admissibleMonos i₂ ∧ P.admissibleEpis p₂ ∧ IsPushout i₁ p₁ p₂ i₂ := by
  obtain ⟨D, p₂, i₂, hi₂, hp₂, hpo⟩ := P.exists_isPushout i₁ p₁ hi₁ hp₁
  exact ⟨D, i₂, p₂, hi₂, hp₂, hpo⟩

/-- Admissible monomorphisms of `P.op` are opposites of admissible epimorphisms of `P`. -/
@[simp]
theorem op_admissibleMonos : P.op.admissibleMonos = P.admissibleEpis.op := rfl

/-- Admissible epimorphisms of `P.op` are opposites of admissible monomorphisms of `P`. -/
@[simp]
theorem op_admissibleEpis : P.op.admissibleEpis = P.admissibleMonos.op := rfl

end Compat

end ProtoExactStructure


/-- An admissible extension `A ↪ B ↠ C'` in a proto-exact category `(C, P)` consists of an
admissible monomorphism `hom : A ⟶ B` and an admissible epimorphism `epi : B ⟶ C'` such that the
square through `0` is bicartesian. -/
structure AdmissibleExtension {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] (P : ProtoExactStructure C) (A B C' : C) where
  /-- The admissible monomorphism `A ↪ B`. -/
  hom : A ⟶ B
  /-- The admissible epimorphism `B ↠ C'`. -/
  epi : B ⟶ C'
  /-- `hom` is an admissible monomorphism. -/
  admMono : P.admissibleMonos hom
  /-- `epi` is an admissible epimorphism. -/
  admEpi : P.admissibleEpis epi
  /-- The zero-square `A ⟶ B ⟶ C'` through `0` is a pullback square. -/
  isPullback : IsPullback hom (0 : A ⟶ (0 : C)) epi (0 : (0 : C) ⟶ C')

namespace AdmissibleExtension

section Basic

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {P : ProtoExactStructure C} {A B C' : C}

/-- Two admissible extensions with the same endpoints are equal if their `hom` and `epi` morphisms
are equal. -/
@[ext]
theorem ext {ext₁ ext₂ : AdmissibleExtension P A B C'}
    (hh : ext₁.hom = ext₂.hom) (he : ext₁.epi = ext₂.epi) : ext₁ = ext₂ := by
  cases ext₁; cases ext₂; simp only [mk.injEq]; exact ⟨hh, he⟩

/-- The composition `ext.hom ≫ ext.epi` of an admissible extension vanishes. -/
@[reassoc (attr := simp)]
theorem w (ext : AdmissibleExtension P A B C') : ext.hom ≫ ext.epi = 0 := by
  simpa using ext.isPullback.w

/-- The zero-square of an admissible extension is also a pushout square. -/
theorem isPushout (ext : AdmissibleExtension P A B C') :
    IsPushout ext.hom (0 : A ⟶ (0 : C)) ext.epi (0 : (0 : C) ⟶ C') :=
  (P.isPullback_iff_isPushout ext.admMono (P.zero_to_mem' C') (P.to_zero_mem' A)
    ext.admEpi).mp ext.isPullback

/-- The zero-square of an admissible extension through any zero object `Z` is a pullback
square. -/
theorem isPullback_of_isZero (ext : AdmissibleExtension P A B C') {Z : C} (hZ : IsZero Z) :
    IsPullback ext.hom (0 : A ⟶ Z) ext.epi (0 : Z ⟶ C') :=
  ext.isPullback.of_iso (Iso.refl A) (Iso.refl B) ((isZero_zero C).iso hZ) (Iso.refl C')
    (by simp) (by simp) (by simp) (by simp)

/-- The zero-square of an admissible extension through any zero object `Z` is a pushout
square. -/
theorem isPushout_of_isZero (ext : AdmissibleExtension P A B C') {Z : C} (hZ : IsZero Z) :
    IsPushout ext.hom (0 : A ⟶ Z) ext.epi (0 : Z ⟶ C') :=
  ext.isPushout.of_iso (Iso.refl A) (Iso.refl B) ((isZero_zero C).iso hZ) (Iso.refl C')
    (by simp) (by simp) (by simp) (by simp)

/-- Construct an admissible extension from a pullback square through any zero object `Z`. -/
def ofIsPullbackOfIsZero {Z : C} (hZ : IsZero Z) (hom : A ⟶ B) (epi : B ⟶ C')
    (admMono : P.admissibleMonos hom) (admEpi : P.admissibleEpis epi)
    (hpb : IsPullback hom (0 : A ⟶ Z) epi (0 : Z ⟶ C')) :
    AdmissibleExtension P A B C' where
  hom := hom; epi := epi; admMono := admMono; admEpi := admEpi
  isPullback := hpb.of_iso (Iso.refl A) (Iso.refl B) (hZ.iso (isZero_zero C)) (Iso.refl C')
    (by simp) (by simp) (by simp) (by simp)

/-- Construct an admissible extension from a pushout square through any zero object `Z`. -/
def ofIsPushoutOfIsZero {Z : C} (hZ : IsZero Z) (hom : A ⟶ B) (epi : B ⟶ C')
    (admMono : P.admissibleMonos hom) (admEpi : P.admissibleEpis epi)
    (hpo : IsPushout hom (0 : A ⟶ Z) epi (0 : Z ⟶ C')) :
    AdmissibleExtension P A B C' :=
  ofIsPullbackOfIsZero hZ hom epi admMono admEpi
    ((P.isPullback_iff_isPushout admMono (P.zero_to_mem hZ) (P.to_zero_mem hZ)
      admEpi).mpr hpo)

/-- In an admissible extension `A ↪ B ↠ C'`, `hom` is a kernel of `epi`. -/
noncomputable def isKernel (ext : AdmissibleExtension P A B C') :
    IsLimit (KernelFork.ofι ext.hom ext.w) :=
  have := P.mono_of_admissible ext.admMono
  KernelFork.IsLimit.ofι' ext.hom ext.w fun {T} k hk =>
    ⟨ext.isPullback.lift k 0 (by simp [hk]), ext.isPullback.lift_fst _ _ _⟩

/-- In an admissible extension `A ↪ B ↠ C'`, `epi` is a cokernel of `hom`. -/
noncomputable def isCokernel (ext : AdmissibleExtension P A B C') :
    IsColimit (CokernelCofork.ofπ ext.epi ext.w) :=
  have := P.epi_of_admissible ext.admEpi
  CokernelCofork.IsColimit.ofπ' ext.epi ext.w fun {T} k hk =>
    ⟨ext.isPushout.desc k 0 (by simp [hk]), ext.isPushout.inl_desc _ _ _⟩

/-- Construct an admissible extension from an admissible monomorphism and an admissible
epimorphism exhibiting the former as the kernel of the latter. -/
noncomputable def ofIsKernel (hom : A ⟶ B) (epi : B ⟶ C')
    (admMono : P.admissibleMonos hom) (admEpi : P.admissibleEpis epi)
    (w : hom ≫ epi = 0) (hk : IsLimit (KernelFork.ofι hom w)) :
    AdmissibleExtension P A B C' where
  hom := hom; epi := epi; admMono := admMono; admEpi := admEpi
  isPullback := by
    refine IsPullback.of_isLimit' ⟨by simp [w]⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun s => hk.lift (KernelFork.ofι s.fst (by simpa using s.condition)))
      (fun s => hk.fac _ WalkingParallelPair.zero) (fun s => (isZero_zero C).eq_of_tgt _ _) ?_
    intro s m hm _
    refine hk.hom_ext fun j => ?_
    rcases j with _ | _
    · exact hm.trans (hk.fac (KernelFork.ofι s.fst _) WalkingParallelPair.zero).symm
    · simp only [KernelFork.app_one, comp_zero]

/-- Construct an admissible extension from an admissible monomorphism and an admissible
epimorphism exhibiting the latter as the cokernel of the former. -/
noncomputable def ofIsCokernel (hom : A ⟶ B) (epi : B ⟶ C')
    (admMono : P.admissibleMonos hom) (admEpi : P.admissibleEpis epi)
    (w : hom ≫ epi = 0) (hc : IsColimit (CokernelCofork.ofπ epi w)) :
    AdmissibleExtension P A B C' :=
  ofIsPushoutOfIsZero (isZero_zero C) hom epi admMono admEpi <| by
    refine IsPushout.of_isColimit' ⟨by simp [w]⟩ ?_
    refine PushoutCocone.IsColimit.mk _
      (fun s => hc.desc (CokernelCofork.ofπ s.inl (by simpa using s.condition)))
      (fun s => hc.fac _ WalkingParallelPair.one) (fun s => (isZero_zero C).eq_of_src _ _) ?_
    intro s m hm _
    refine hc.hom_ext fun j => ?_
    rcases j with _ | _
    · rw [CokernelCofork.π_eq_zero, zero_comp, zero_comp]
    · exact hm.trans (hc.fac (CokernelCofork.ofπ s.inl _) WalkingParallelPair.one).symm

/-- Every admissible monomorphism `i : A ⟶ B` extends to an admissible extension `A ↪ B ↠ Q`
for some quotient object `Q : C`. -/
theorem exists_of_admissibleMono {i : A ⟶ B} (hi : P.admissibleMonos i) :
    ∃ (Q : C) (ext : AdmissibleExtension P A B Q), ext.hom = i := by
  obtain ⟨Q, z, p, hz, hp, hpo⟩ := P.exists_pushout hi (P.to_zero_mem' A)
  obtain rfl : z = 0 := (isZero_zero C).eq_zero_of_src z
  exact ⟨Q, ofIsPushoutOfIsZero (isZero_zero C) i p hi hp hpo, rfl⟩

/-- Any two quotients of the same admissible monomorphism `A ↪ B` are canonically isomorphic. -/
noncomputable def quotIso {Q₁ Q₂ : C} (ext₁ : AdmissibleExtension P A B Q₁)
    (ext₂ : AdmissibleExtension P A B Q₂) (h : ext₁.hom = ext₂.hom) : Q₁ ≅ Q₂ :=
  ext₁.isPushout.isoIsPushout B (0 : C)
    (ext₂.isPushout.of_iso (f' := ext₁.hom) (g' := (0 : A ⟶ (0 : C)))
      (inl' := ext₂.epi) (inr' := (0 : (0 : C) ⟶ Q₂))
      (Iso.refl A) (Iso.refl B) (Iso.refl (0 : C)) (Iso.refl Q₂)
      (by simp [h]) (by simp) (by simp) (by simp))

/-- The canonical quotient isomorphism intertwines the quotient epimorphisms. -/
@[reassoc (attr := simp)]
theorem epi_quotIso_hom {Q₁ Q₂ : C} (ext₁ : AdmissibleExtension P A B Q₁)
    (ext₂ : AdmissibleExtension P A B Q₂) (h : ext₁.hom = ext₂.hom) :
    ext₁.epi ≫ (quotIso ext₁ ext₂ h).hom = ext₂.epi :=
  IsPushout.inl_isoIsPushout_hom B (0 : C) ext₁.isPushout
    (ext₂.isPushout.of_iso (f' := ext₁.hom) (g' := (0 : A ⟶ (0 : C)))
      (inl' := ext₂.epi) (inr' := (0 : (0 : C) ⟶ Q₂))
      (Iso.refl A) (Iso.refl B) (Iso.refl (0 : C)) (Iso.refl Q₂)
      (by simp [h]) (by simp) (by simp) (by simp))

/-- The inverse of the canonical quotient isomorphism intertwines the quotient epimorphisms. -/
@[reassoc (attr := simp)]
theorem epi_quotIso_inv {Q₁ Q₂ : C} (ext₁ : AdmissibleExtension P A B Q₁)
    (ext₂ : AdmissibleExtension P A B Q₂) (h : ext₁.hom = ext₂.hom) :
    ext₂.epi ≫ (quotIso ext₁ ext₂ h).inv = ext₁.epi := by
  rw [Iso.comp_inv_eq, epi_quotIso_hom]

/-- The canonical quotient isomorphism is the unique morphism intertwining the quotient
epimorphisms. -/
theorem quotIso_hom_unique {Q₁ Q₂ : C} (ext₁ : AdmissibleExtension P A B Q₁)
    (ext₂ : AdmissibleExtension P A B Q₂) (h : ext₁.hom = ext₂.hom)
    {f : Q₁ ⟶ Q₂} (hf : ext₁.epi ≫ f = ext₂.epi) : f = (quotIso ext₁ ext₂ h).hom := by
  have := P.epi_of_admissible ext₁.admEpi
  rw [← cancel_epi ext₁.epi, hf, epi_quotIso_hom]

/-- Every admissible epimorphism `p : B ⟶ C'` extends to an admissible extension `K ↪ B ↠ C'`
for some kernel object `K : C`. -/
theorem exists_of_admissibleEpi {p : B ⟶ C'} (hp : P.admissibleEpis p) :
    ∃ (K : C) (ext : AdmissibleExtension P K B C'), ext.epi = p := by
  obtain ⟨K, i, z, hi, hz, hpb⟩ := P.exists_pullback (P.zero_to_mem' C') hp
  obtain rfl : z = 0 := (isZero_zero C).eq_zero_of_tgt z
  exact ⟨K, ofIsPullbackOfIsZero (isZero_zero C) i p hi hp hpb, rfl⟩

/-- Any two kernels of the same admissible epimorphism `B ↠ C'` are canonically isomorphic. -/
noncomputable def kerIso {K₁ K₂ : C} (ext₁ : AdmissibleExtension P K₁ B C')
    (ext₂ : AdmissibleExtension P K₂ B C') (h : ext₁.epi = ext₂.epi) : K₁ ≅ K₂ :=
  ext₁.isPullback.isoIsPullback B (0 : C)
    (ext₂.isPullback.of_iso (fst' := ext₂.hom) (snd' := (0 : K₂ ⟶ (0 : C)))
      (f' := ext₁.epi) (g' := (0 : (0 : C) ⟶ C'))
      (Iso.refl K₂) (Iso.refl B) (Iso.refl (0 : C)) (Iso.refl C')
      (by simp) (by simp) (by simp [h]) (by simp))

/-- The canonical kernel isomorphism intertwines the kernel monomorphisms. -/
@[reassoc (attr := simp)]
theorem kerIso_hom_hom {K₁ K₂ : C} (ext₁ : AdmissibleExtension P K₁ B C')
    (ext₂ : AdmissibleExtension P K₂ B C') (h : ext₁.epi = ext₂.epi) :
    (kerIso ext₁ ext₂ h).hom ≫ ext₂.hom = ext₁.hom :=
  IsPullback.isoIsPullback_hom_fst B (0 : C) ext₁.isPullback
    (ext₂.isPullback.of_iso (fst' := ext₂.hom) (snd' := (0 : K₂ ⟶ (0 : C)))
      (f' := ext₁.epi) (g' := (0 : (0 : C) ⟶ C'))
      (Iso.refl K₂) (Iso.refl B) (Iso.refl (0 : C)) (Iso.refl C')
      (by simp) (by simp) (by simp [h]) (by simp))

/-- The inverse of the canonical kernel isomorphism intertwines the kernel monomorphisms. -/
@[reassoc (attr := simp)]
theorem kerIso_inv_hom {K₁ K₂ : C} (ext₁ : AdmissibleExtension P K₁ B C')
    (ext₂ : AdmissibleExtension P K₂ B C') (h : ext₁.epi = ext₂.epi) :
    (kerIso ext₁ ext₂ h).inv ≫ ext₁.hom = ext₂.hom := by
  rw [Iso.inv_comp_eq, kerIso_hom_hom]

/-- The canonical kernel isomorphism is the unique morphism intertwining the kernel
monomorphisms. -/
theorem kerIso_hom_unique {K₁ K₂ : C} (ext₁ : AdmissibleExtension P K₁ B C')
    (ext₂ : AdmissibleExtension P K₂ B C') (h : ext₁.epi = ext₂.epi)
    {f : K₁ ⟶ K₂} (hf : f ≫ ext₂.hom = ext₁.hom) : f = (kerIso ext₁ ext₂ h).hom := by
  have := P.mono_of_admissible ext₂.admMono
  rw [← cancel_mono ext₂.hom, hf, kerIso_hom_hom]

/-- In an admissible extension `A ↪ B ↠ C'`, the quotient `C'` is a zero object if and only if
`ext.hom : A ⟶ B` is an isomorphism. -/
theorem isZero_right_iff_isIso (ext : AdmissibleExtension P A B C') :
    IsZero C' ↔ IsIso ext.hom := by
  constructor
  · intro hC
    have : IsIso (0 : (0 : C) ⟶ C') := (isZero_zero C).isIso hC _
    exact ext.isPullback.isIso_fst_of_isIso
  · intro _
    have := P.epi_of_admissible ext.admEpi
    have hepi : ext.epi = 0 := by rw [← cancel_epi ext.hom, ext.w, comp_zero]
    exact IsZero.of_epi_eq_zero ext.epi hepi

/-- In an admissible extension `A ↪ B ↠ C'`, the kernel `A` is a zero object if and only if
`ext.epi : B ⟶ C'` is an isomorphism. -/
theorem isZero_left_iff_isIso (ext : AdmissibleExtension P A B C') :
    IsZero A ↔ IsIso ext.epi := by
  constructor
  · intro hA
    have : IsIso (0 : A ⟶ (0 : C)) := hA.isIso (isZero_zero C) _
    exact ext.isPushout.isIso_inl_of_isIso
  · intro _
    have := P.mono_of_admissible ext.admMono
    have hhom : ext.hom = 0 := by rw [← cancel_mono ext.epi, ext.w, zero_comp]
    exact IsZero.of_mono_eq_zero ext.hom hhom

/-- Equivalence of admissible extensions between `A` and `C'`: an isomorphism `e : B₁ ≅ B₂`
commuting with `𝟙 A` on the left and `𝟙 C'` on the right. -/
def Equiv {B₁ B₂ : C} (ext₁ : AdmissibleExtension P A B₁ C')
    (ext₂ : AdmissibleExtension P A B₂ C') : Prop :=
  ∃ e : B₁ ≅ B₂, ext₁.hom ≫ e.hom = ext₂.hom ∧ e.hom ≫ ext₂.epi = ext₁.epi

/-- `Equiv` is reflexive. -/
theorem equiv_refl (ext : AdmissibleExtension P A B C') : Equiv ext ext :=
  ⟨Iso.refl B, Category.comp_id _, Category.id_comp _⟩

/-- `Equiv` is symmetric. -/
theorem equiv_symm {B₁ B₂ : C} {ext₁ : AdmissibleExtension P A B₁ C'}
    {ext₂ : AdmissibleExtension P A B₂ C'} (h : Equiv ext₁ ext₂) : Equiv ext₂ ext₁ := by
  obtain ⟨e, h₁, h₂⟩ := h
  exact ⟨e.symm, by simp [Iso.comp_inv_eq, h₁], by simp [Iso.inv_comp_eq, h₂]⟩

/-- `Equiv` is transitive. -/
theorem equiv_trans {B₁ B₂ B₃ : C} {ext₁ : AdmissibleExtension P A B₁ C'}
    {ext₂ : AdmissibleExtension P A B₂ C'} {ext₃ : AdmissibleExtension P A B₃ C'}
    (h₁₂ : Equiv ext₁ ext₂) (h₂₃ : Equiv ext₂ ext₃) : Equiv ext₁ ext₃ := by
  obtain ⟨e₁₂, ha₁, hc₁⟩ := h₁₂; obtain ⟨e₂₃, ha₂, hc₂⟩ := h₂₃
  exact ⟨e₁₂.trans e₂₃, by simp [← Category.assoc, ha₁, ha₂], by simp [Category.assoc, hc₂, hc₁]⟩

/-- `Equiv` is an equivalence relation on admissible extensions with fixed middle object. -/
theorem equiv_equivalence (P : ProtoExactStructure C) (A B C' : C) :
    _root_.Equivalence (fun ext₁ ext₂ : AdmissibleExtension P A B C' => Equiv ext₁ ext₂) where
  refl := equiv_refl; symm := equiv_symm; trans := equiv_trans

/-- `Equiv` induces an equivalence relation on the sigma type of all admissible extensions from
`A` to `C'`. -/
theorem bundledEquivalence (P : ProtoExactStructure C) (A C' : C) :
    _root_.Equivalence (fun x y : Σ B : C, AdmissibleExtension P A B C' => Equiv x.2 y.2) where
  refl x := equiv_refl x.2; symm h := equiv_symm h; trans h₁ h₂ := equiv_trans h₁ h₂

/-- The setoid of admissible extensions from `A` to `C'` up to isomorphism of the middle term. -/
def setoid (P : ProtoExactStructure C) (A C' : C) :
    Setoid (Σ B : C, AdmissibleExtension P A B C') where
  r x y := Equiv x.2 y.2
  iseqv := bundledEquivalence P A C'

/-- The set `Ext¹(C', A)` of isomorphism classes of admissible extensions `A ↪ B ↠ C'`. -/
def ExtSet (P : ProtoExactStructure C) (C' A : C) : Type max u v := Quotient (setoid P A C')

/-- The equivalence class in `ExtSet P C' A` of an admissible extension `ext`. -/
def ExtSet.mk (ext : AdmissibleExtension P A B C') : ExtSet P C' A :=
  Quotient.mk (setoid P A C') ⟨B, ext⟩

end Basic

end AdmissibleExtension

/-! ### Admissible subobjects -/

/-- An admissible subobject of `M : C` with respect to `P : ProtoExactStructure C` is a
subobject of `M` whose canonical inclusion into `M` is an admissible monomorphism. -/
def AdmissibleSubobject {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    (P : ProtoExactStructure C) (M : C) : Type max u v :=
  { S : Subobject M // P.admissibleMonos S.arrow }

namespace AdmissibleSubobject

section Basic

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {P : ProtoExactStructure C} {M : C}

noncomputable instance : CoeOut (AdmissibleSubobject P M) C where coe W := (W.1 : C)

/-- The canonical admissible monomorphism `(W : C) ⟶ M` of an admissible subobject. -/
noncomputable def arrow (W : AdmissibleSubobject P M) : (W : C) ⟶ M := W.1.arrow

/-- The inclusion morphism of an admissible subobject is an admissible monomorphism. -/
theorem admissibleMono (W : AdmissibleSubobject P M) : P.admissibleMonos W.arrow := W.2

noncomputable instance arrow_mono (W : AdmissibleSubobject P M) : Mono W.arrow :=
  P.mono_of_admissible W.2

instance : PartialOrder (AdmissibleSubobject P M) :=
  inferInstanceAs <| PartialOrder { S : Subobject M // P.admissibleMonos S.arrow }

/-- Two admissible subobjects of `M` are equal if their underlying subobjects are equal. -/
@[ext]
theorem ext {W V : AdmissibleSubobject P M} (h : W.1 = V.1) : W = V := Subtype.ext h

/-- Two admissible subobjects of `M` are equal if there is an isomorphism between their
underlying objects commuting with the inclusions into `M`. -/
theorem eq_of_comm {W V : AdmissibleSubobject P M} (f : (W : C) ≅ (V : C))
    (w : f.hom ≫ V.arrow = W.arrow) : W = V :=
  Subtype.ext (Subobject.eq_of_comm f w)

/-- Construct an admissible subobject of `M` from an admissible monomorphism `i : W ⟶ M`. -/
noncomputable def mk {W : C} (i : W ⟶ M) (hi : P.admissibleMonos i) : AdmissibleSubobject P M :=
  have := P.mono_of_admissible hi
  ⟨Subobject.mk i, by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk i]
    exact MorphismProperty.RespectsIso.precomp P.admissibleMonos _ i hi⟩

/-- The underlying subobject of `AdmissibleSubobject.mk i hi` is `Subobject.mk i`. -/
@[simp]
theorem mk_coe {W : C} (i : W ⟶ M) (hi : P.admissibleMonos i) :
    (mk i hi).1 = @Subobject.mk _ _ _ _ i (P.mono_of_admissible hi) := rfl

/-- Constructing an admissible subobject from `W.arrow` recovers `W`. -/
@[simp]
theorem mk_arrow_eq (W : AdmissibleSubobject P M) : mk W.arrow W.admissibleMono = W :=
  Subtype.ext (Subobject.mk_arrow W.1)

/-- The canonical isomorphism between the chosen representative object of `mk i hi` and `W`. -/
noncomputable def underlyingIso {W : C} (i : W ⟶ M) (hi : P.admissibleMonos i) :
    ((mk i hi : AdmissibleSubobject P M) : C) ≅ W :=
  have := P.mono_of_admissible hi
  Subobject.underlyingIso i

/-- Compatibility of `underlyingIso` with `i` and `(mk i hi).arrow`. -/
@[reassoc (attr := simp)]
theorem underlyingIso_hom_comp_eq_mk {W : C} (i : W ⟶ M) (hi : P.admissibleMonos i) :
    (underlyingIso i hi).hom ≫ i = (mk i hi).arrow :=
  have := P.mono_of_admissible hi
  Subobject.underlyingIso_hom_comp_eq_mk i

/-- Compatibility of `(underlyingIso i hi).inv` with `(mk i hi).arrow` and `i`. -/
@[reassoc (attr := simp)]
theorem underlyingIso_inv_arrow {W : C} (i : W ⟶ M) (hi : P.admissibleMonos i) :
    (underlyingIso i hi).inv ≫ (mk i hi).arrow = i :=
  have := P.mono_of_admissible hi
  Subobject.underlyingIso_arrow i

noncomputable instance : Bot (AdmissibleSubobject P M) where
  bot := ⟨⊥, by
    have hZ : IsZero ((⊥ : Subobject M) : C) :=
      IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero
    rw [Subobject.bot_arrow]
    exact P.zero_to_mem hZ⟩

noncomputable instance : Top (AdmissibleSubobject P M) where
  top := ⟨⊤, P.iso_mono _ (MorphismProperty.isomorphisms.infer_property _)⟩

noncomputable instance : BoundedOrder (AdmissibleSubobject P M) where
  le_top W := le_top (a := W.1)
  bot_le W := bot_le (a := W.1)

/-- The underlying subobject of `⊥ : AdmissibleSubobject P M` is `⊥ : Subobject M`. -/
@[simp]
theorem coe_bot : (⊥ : AdmissibleSubobject P M).1 = ⊥ := rfl

/-- The underlying subobject of `⊤ : AdmissibleSubobject P M` is `⊤ : Subobject M`. -/
@[simp]
theorem coe_top : (⊤ : AdmissibleSubobject P M).1 = ⊤ := rfl

/-- The inclusion morphism of `⊥ : AdmissibleSubobject P M` is `0`. -/
@[simp]
theorem bot_arrow : (⊥ : AdmissibleSubobject P M).arrow = 0 := Subobject.bot_arrow

/-- The inclusion morphism of `⊤ : AdmissibleSubobject P M` is an isomorphism. -/
noncomputable instance isIso_top_arrow : IsIso (⊤ : AdmissibleSubobject P M).arrow :=
  Subobject.isIso_top_arrow

/-- `⊥ : AdmissibleSubobject P M` is represented by `0 : 0 ⟶ M`. -/
theorem bot_eq_mk_zero :
    (⊥ : AdmissibleSubobject P M) = mk (0 : (0 : C) ⟶ M) (P.zero_to_mem' M) :=
  Subtype.ext Subobject.bot_eq_zero

/-- `⊤ : AdmissibleSubobject P M` is represented by `𝟙 M`. -/
theorem top_eq_mk_id :
    (⊤ : AdmissibleSubobject P M) = mk (𝟙 M) (P.id_mem_admissibleMonos M) :=
  Subtype.ext (Subobject.mk_eq_top_of_isIso (𝟙 M)).symm

/-- An admissible subobject is `⊥` if and only if its inclusion morphism is `0`. -/
theorem eq_bot_iff_arrow_eq_zero (W : AdmissibleSubobject P M) : W = ⊥ ↔ W.arrow = 0 := by
  refine ⟨fun h => by rw [h, bot_arrow], fun h => ?_⟩
  rw [AdmissibleSubobject.ext_iff, coe_bot, ← Subobject.mk_arrow W.1]
  exact Subobject.mk_eq_bot_iff_zero.mpr h

/-- An admissible subobject is `⊤` if and only if its inclusion morphism is an isomorphism. -/
theorem eq_top_iff_isIso_arrow (W : AdmissibleSubobject P M) : W = ⊤ ↔ IsIso W.arrow := by
  rw [AdmissibleSubobject.ext_iff, coe_top]
  exact (Subobject.isIso_arrow_iff_eq_top W.1).symm

/-- The inclusion morphism witnessing `W ≤ V` in `Subobject M`. -/
noncomputable def ofLE {W V : AdmissibleSubobject P M} (h : W ≤ V) : (W : C) ⟶ (V : C) :=
  Subobject.ofLE W.1 V.1 h

/-- Compatibility of `AdmissibleSubobject.ofLE` with the inclusions into `M`. -/
@[reassoc (attr := simp)]
theorem ofLE_arrow {W V : AdmissibleSubobject P M} (h : W ≤ V) :
    ofLE h ≫ V.arrow = W.arrow :=
  Subobject.ofLE_arrow h

/-- Characterization of the inherited subobject order `W ≤ V` by existence of a factoring
morphism `(W : C) ⟶ (V : C)`. -/
theorem le_iff_exists_hom {W V : AdmissibleSubobject P M} :
    W ≤ V ↔ ∃ (f : (W : C) ⟶ (V : C)), f ≫ V.arrow = W.arrow :=
  ⟨fun h => ⟨ofLE h, ofLE_arrow h⟩, fun ⟨f, hf⟩ => Subobject.le_of_comm f hf⟩

/-- The admissible-inclusion relation `W ≤_adm V` on admissible subobjects of `M`: there exists
an admissible monomorphism `f : (W : C) ⟶ (V : C)` commuting with the inclusions into `M`. -/
def admLe (W V : AdmissibleSubobject P M) : Prop :=
  ∃ (f : (W : C) ⟶ (V : C)), P.admissibleMonos f ∧ f ≫ V.arrow = W.arrow

/-- Unfolding lemma for `AdmissibleSubobject.admLe`. -/
theorem admLe_iff_exists_admissibleMono {W V : AdmissibleSubobject P M} :
    admLe W V ↔ ∃ (f : (W : C) ⟶ (V : C)), P.admissibleMonos f ∧ f ≫ V.arrow = W.arrow :=
  Iff.rfl

/-- An admissible inclusion `admLe W V` implies `W ≤ V` in the underlying subobject partial
order. -/
theorem admLe.le {W V : AdmissibleSubobject P M} (h : admLe W V) : W ≤ V :=
  le_iff_exists_hom.mpr ⟨h.choose, h.choose_spec.2⟩

/-- `admLe` is reflexive. -/
theorem admLe_refl (W : AdmissibleSubobject P M) : admLe W W :=
  ⟨𝟙 (W : C), P.id_mem_admissibleMonos _, Category.id_comp _⟩

/-- `admLe` is transitive. -/
theorem admLe_trans {U V W : AdmissibleSubobject P M}
    (h₁ : admLe U V) (h₂ : admLe V W) : admLe U W := by
  obtain ⟨f₁, hf₁, w₁⟩ := h₁; obtain ⟨f₂, hf₂, w₂⟩ := h₂
  exact ⟨f₁ ≫ f₂, P.comp_mono.comp_mem f₁ f₂ hf₁ hf₂, by rw [Category.assoc, w₂, w₁]⟩

/-- `⊥` is `admLe`-below every admissible subobject. -/
theorem bot_admLe (W : AdmissibleSubobject P M) : admLe ⊥ W := by
  have hZ : IsZero ((⊥ : AdmissibleSubobject P M) : C) :=
    IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero
  exact ⟨0, P.zero_to_mem hZ, by simp⟩

/-- Every admissible subobject is `admLe`-below `⊤`. -/
theorem admLe_top (W : AdmissibleSubobject P M) : admLe W ⊤ := by
  let e : ((⊤ : AdmissibleSubobject P M) : C) ≅ M := asIso (⊤ : AdmissibleSubobject P M).arrow
  refine ⟨W.arrow ≫ e.inv, MorphismProperty.RespectsIso.postcomp P.admissibleMonos _ _ W.2, ?_⟩
  simp [e]

/-- `admLe` between two `AdmissibleSubobject.mk` values from a commuting admissible
monomorphism. -/
theorem admLe_mk_mk_of_comm {A₁ A₂ : C} {f₁ : A₁ ⟶ M} {f₂ : A₂ ⟶ M}
    (hf₁ : P.admissibleMonos f₁) (hf₂ : P.admissibleMonos f₂)
    (g : A₁ ⟶ A₂) (hg : P.admissibleMonos g) (w : g ≫ f₂ = f₁) :
    admLe (mk f₁ hf₁) (mk f₂ hf₂) := by
  refine ⟨(underlyingIso f₁ hf₁).hom ≫ g ≫ (underlyingIso f₂ hf₂).inv, ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.precomp P.admissibleMonos _ _
      (MorphismProperty.RespectsIso.postcomp P.admissibleMonos _ _ hg)
  · simp only [Category.assoc, underlyingIso_inv_arrow, w, underlyingIso_hom_comp_eq_mk]

/-- The preorder on `AdmissibleSubobject P M` given by admissible inclusions `admLe`. -/
@[implicit_reducible]
def admPreorder (P : ProtoExactStructure C) (M : C) : Preorder (AdmissibleSubobject P M) where
  le := admLe
  lt W V := admLe W V ∧ ¬ admLe V W
  le_refl := admLe_refl
  le_trans _ _ _ := admLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- When admissible monomorphisms satisfy left-cancellation (`f ≫ g ∈ 𝔐` and `g ∈ 𝔐` imply
`f ∈ 𝔐`), `admLe W V` coincides with `W ≤ V`. -/
theorem admLe_iff_le_of_cancel
    (hcancel : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      P.admissibleMonos g → P.admissibleMonos (f ≫ g) → P.admissibleMonos f)
    {W V : AdmissibleSubobject P M} : admLe W V ↔ W ≤ V := by
  refine ⟨admLe.le, fun h => ⟨ofLE h, hcancel (ofLE h) V.arrow V.2 ?_, ofLE_arrow h⟩⟩
  rw [ofLE_arrow]; exact W.2

/-- An admissible inclusion `admLe W V` yields a quotient object `Q` and an admissible extension
`W ↪ V ↠ Q`. -/
theorem exists_quotient_of_admLe {W V : AdmissibleSubobject P M} (h : admLe W V) :
    ∃ (Q : C) (ext : AdmissibleExtension P (W : C) (V : C) Q),
      ext.hom ≫ V.arrow = W.arrow := by
  obtain ⟨f, hf, hfw⟩ := h
  obtain ⟨Q, ext, rfl⟩ := AdmissibleExtension.exists_of_admissibleMono hf
  exact ⟨Q, ext, hfw⟩

end Basic

end AdmissibleSubobject


namespace AdmissibleExtension

section Opposite

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The opposite of an admissible extension `A ↪ B ↠ C'` is an admissible extension
`op C' ↪ op B ↠ op A` in `(Cᵒᵖ, P.op)`. -/
noncomputable def op {P : ProtoExactStructure C} {A B C' : C} (ext : AdmissibleExtension P A B C') :
    AdmissibleExtension P.op (Opposite.op C') (Opposite.op B) (Opposite.op A) :=
  ofIsPullbackOfIsZero (isZero_zero C).op ext.epi.op ext.hom.op ext.admEpi ext.admMono
    (IsPullback.op_iff.mpr ext.isPushout).flip

end Opposite

end AdmissibleExtension

end CategoryTheory
