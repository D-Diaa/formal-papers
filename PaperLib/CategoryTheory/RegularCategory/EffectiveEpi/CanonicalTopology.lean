module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Universal
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic

import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.RegularTopology
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# The Canonical Grothendieck Topology and Universally Effective Epimorphic Sieves

This module introduces universally effective epimorphic sieves and presieves
(`PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic`,
`PaperLib.CategoryTheory.Presieve.UniversallyEffectiveEpimorphic`) on an arbitrary category `C` and
proves that they are precisely the covering sieves of the canonical Grothendieck topology
`CategoryTheory.Sheaf.canonicalTopology C`:

- **Canonical topology characterization and closure**: a sieve `S` on `X : C` belongs to
  `Sheaf.canonicalTopology C X` if and only if every pullback `S.pullback g` is effective
  epimorphic (`Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic`). Consequently,
  canonical covering sieves are effective epimorphic, universally effective epimorphic sieves
  satisfy maximality, pullback stability, transitivity, upward closure, and binary intersection
  closure, and a Grothendieck topology `J` is subcanonical if and only if all `J`-covering sieves
  are universally effective epimorphic
  (`GrothendieckTopology.subcanonical_iff_forall_universallyEffectiveEpimorphic`).
- **Singleton and family coverings and canonical Yoneda exactness**: pullback formulas for
  singleton-generated and family-generated sieves (`Sieve.pullback_generate_singleton`,
  `Sieve.pullback_ofArrows`) identify canonical singleton and family coverings with
  `UniversalEffectiveEpi` and `UniversalEffectiveEpiFamily`, and show via
  `TauCeti.CategoryTheory.Sites.KernelPair` that `(Sheaf.canonicalTopology C).yoneda` sends every
  universally effective epimorphism with pullbacks along itself to the coequalizer of its kernel
  pair, hence to a regular and effective epimorphism of canonical sheaves.
- **Comparisons with regular, coherent, extensive, and `Type u` topologies**: subcanonical inclusion
  comparisons `regularTopology C ≤ Sheaf.canonicalTopology C`,
  `coherentTopology C ≤ Sheaf.canonicalTopology C`, and
  `extensiveTopology C ≤ Sheaf.canonicalTopology C`, the three-way regular-category equivalence
  between `IsRegularEpi f`, singleton `regularTopology` membership, and singleton
  `Sheaf.canonicalTopology` membership, the joint-surjectivity criterion on `Type u`, and
  `[Nontrivial]` positive and negative witnesses on `Fin 2`.

## Main declarations

- `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_def`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_iff`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_iff_forall_isSheafFor_yoneda`,
  `PaperLib.CategoryTheory.Presieve.UniversallyEffectiveEpimorphic`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_def`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_iff`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_iff_forall_pullback`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_arrows_iff`: universally effective
  epimorphic sieves and presieves.
- `PaperLib.CategoryTheory.Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic`,
  `PaperLib.CategoryTheory.Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.effectiveEpimorphic`,
  `PaperLib.CategoryTheory.Presieve.UniversallyEffectiveEpimorphic.effectiveEpimorphic`,
  `PaperLib.CategoryTheory.Sheaf.effectiveEpimorphic_of_mem_canonicalTopology`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.top`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.pullback`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.transitive`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.mono`,
  `PaperLib.CategoryTheory.Sieve.UniversallyEffectiveEpimorphic.inter`,
  `PaperLib.CategoryTheory.Presieve.UniversallyEffectiveEpimorphic.mono`: equivalence with
  `Sheaf.canonicalTopology` and closure properties.
- Under `PaperLib.CategoryTheory.GrothendieckTopology`:
  `universallyEffectiveEpimorphic_of_mem_of_subcanonical`,
  `effectiveEpimorphic_of_mem_of_subcanonical`,
  `subcanonical_iff_forall_universallyEffectiveEpimorphic`: subcanonicality criterion and
  consequences for covering sieves.
- `PaperLib.CategoryTheory.Sieve.pullback_generate_singleton`,
  `PaperLib.CategoryTheory.Sieve.pullback_generateSingleton`,
  `PaperLib.CategoryTheory.Sieve.pullback_ofArrows`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_singleton_iff`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_generateSingleton_iff`,
  `PaperLib.CategoryTheory.Sheaf.singleton_mem_canonicalTopology_iff`,
  `PaperLib.CategoryTheory.Sheaf.generateSingleton_mem_canonicalTopology_iff`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_iff`,
  `PaperLib.CategoryTheory.Sheaf.ofArrows_mem_canonicalTopology_iff`,
  `PaperLib.CategoryTheory.IsKernelPair.isColimitCanonicalYonedaCofork`,
  `PaperLib.CategoryTheory.Sheaf.isColimitCoforkCanonicalYoneda`,
  `PaperLib.CategoryTheory.Sheaf.isRegularEpi_canonicalYoneda_map`,
  `PaperLib.CategoryTheory.Sheaf.instEffectiveEpiCanonicalYonedaMap`: singleton and family coverings
  in the canonical topology and exactness of `(Sheaf.canonicalTopology C).yoneda`.
- `PaperLib.CategoryTheory.regularTopology_le_canonicalTopology`,
  `PaperLib.CategoryTheory.Sheaf.singleton_mem_canonicalTopology_of_effectiveEpi`,
  `PaperLib.CategoryTheory.Sieve.universallyEffectiveEpimorphic_generate_singleton_of_effectiveEpi`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_singleton_of_effectiveEpi`,
  `PaperLib.CategoryTheory.Regular.isRegularEpi_iff_singleton_mem_regularTopology`,
  `PaperLib.CategoryTheory.Regular.isRegularEpi_iff_singleton_mem_canonicalTopology`,
  `PaperLib.CategoryTheory.Regular.singleton_mem_regularTopology_iff_mem_canonicalTopology`,
  `PaperLib.CategoryTheory.coherentTopology_le_canonicalTopology`,
  `PaperLib.CategoryTheory.Sheaf.ofArrows_mem_canonicalTopology_of_effectiveEpiFamily`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_of_effectiveEpiFamily`,
  `PaperLib.CategoryTheory.extensiveTopology_le_canonicalTopology`,
  `PaperLib.CategoryTheory.Sheaf.ofArrows_mem_canonicalTopology_of_isIso_sigmaDesc`,
  `PaperLib.CategoryTheory.Presieve.universallyEffectiveEpimorphic_ofArrows_of_isIso_sigmaDesc`,
  `PaperLib.CategoryTheory.Types.universallyEffectiveEpimorphic_iff_surjective`,
  `PaperLib.CategoryTheory.Types.mem_canonicalTopology_iff_surjective`,
  `PaperLib.CategoryTheory.exists_nontrivial_universallyEffectiveEpimorphic`,
  `PaperLib.CategoryTheory.exists_not_universallyEffectiveEpimorphic`: subcanonical comparisons,
  `Type u` characterization, and `[Nontrivial]` witnesses.
-/

public section

universe w v u

namespace PaperLib

open _root_.CategoryTheory

namespace CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

section Definitions

variable {C : Type u} [Category.{v} C]

/-- A sieve `S` on `X : C` is *universally effective epimorphic* if for every object `Y : C` and
every morphism `g : Y ⟶ X`, the pulled-back sieve `S.pullback g` on `Y` is effective epimorphic. -/
@[expose] def Sieve.UniversallyEffectiveEpimorphic {X : C} (S : Sieve X) : Prop :=
  ∀ ⦃Y : C⦄ (g : Y ⟶ X), (S.pullback g).EffectiveEpimorphic

/-- Definitional unfolding of `Sieve.UniversallyEffectiveEpimorphic`. -/
lemma Sieve.universallyEffectiveEpimorphic_def {X : C} (S : Sieve X) :
    Sieve.UniversallyEffectiveEpimorphic S =
      ∀ ⦃Y : C⦄ (g : Y ⟶ X), (S.pullback g).EffectiveEpimorphic :=
  rfl

/-- `Sieve.UniversallyEffectiveEpimorphic S` holds if and only if every pullback `S.pullback g` is
effective epimorphic. -/
@[grind =]
theorem Sieve.universallyEffectiveEpimorphic_iff {X : C} (S : Sieve X) :
    Sieve.UniversallyEffectiveEpimorphic S ↔
      ∀ ⦃Y : C⦄ (g : Y ⟶ X), (S.pullback g).EffectiveEpimorphic :=
  Iff.rfl

/-- A sieve `S` on `X : C` is universally effective epimorphic if and only if every representable
presheaf `yoneda.obj W` satisfies the sheaf condition along every pullback `S.pullback g`. -/
theorem Sieve.universallyEffectiveEpimorphic_iff_forall_isSheafFor_yoneda {X : C} (S : Sieve X) :
    Sieve.UniversallyEffectiveEpimorphic S ↔
      ∀ (W : C) ⦃Y : C⦄ (g : Y ⟶ X), (S.pullback g).arrows.IsSheafFor (yoneda.obj W) := by
  simp only [Sieve.universallyEffectiveEpimorphic_iff,
    Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  exact ⟨fun h W Y g ↦ h g W, fun h Y g W ↦ h W g⟩

/-- A presieve `R` on `X : C` is *universally effective epimorphic* if the sieve `Sieve.generate R`
generated by `R` is universally effective epimorphic. -/
@[expose] def Presieve.UniversallyEffectiveEpimorphic {X : C} (R : Presieve X) : Prop :=
  Sieve.UniversallyEffectiveEpimorphic (Sieve.generate R)

/-- Definitional unfolding of `Presieve.UniversallyEffectiveEpimorphic`. -/
lemma Presieve.universallyEffectiveEpimorphic_def {X : C} (R : Presieve X) :
    Presieve.UniversallyEffectiveEpimorphic R =
      Sieve.UniversallyEffectiveEpimorphic (Sieve.generate R) :=
  rfl

/-- `Presieve.UniversallyEffectiveEpimorphic R` holds if and only if `Sieve.generate R` is
universally effective epimorphic. -/
@[simp, grind =]
theorem Presieve.universallyEffectiveEpimorphic_iff {X : C} (R : Presieve X) :
    Presieve.UniversallyEffectiveEpimorphic R ↔
      Sieve.UniversallyEffectiveEpimorphic (Sieve.generate R) :=
  Iff.rfl

/-- Explicit pullback characterization of `Presieve.UniversallyEffectiveEpimorphic`. -/
theorem Presieve.universallyEffectiveEpimorphic_iff_forall_pullback {X : C} (R : Presieve X) :
    Presieve.UniversallyEffectiveEpimorphic R ↔
      ∀ ⦃Y : C⦄ (g : Y ⟶ X), ((Sieve.generate R).pullback g).EffectiveEpimorphic :=
  Iff.rfl

/-- Viewing a sieve `S` as a presieve preserves `UniversallyEffectiveEpimorphic`. -/
theorem Sieve.universallyEffectiveEpimorphic_arrows_iff {X : C} (S : Sieve X) :
    Presieve.UniversallyEffectiveEpimorphic (S : Presieve X) ↔
      Sieve.UniversallyEffectiveEpimorphic S := by
  rw [Presieve.universallyEffectiveEpimorphic_iff, Sieve.generate_sieve]

end Definitions

section CanonicalCharacterization

variable {C : Type u} [Category.{v} C]

/-- **Characterization of the Canonical Grothendieck Topology.** On any category `C`, a sieve `S` on
`X : C` belongs to `Sheaf.canonicalTopology C X` if and only if `S` is universally effective
epimorphic. -/
theorem Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic {X : C} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology C X ↔ Sieve.UniversallyEffectiveEpimorphic S := by
  rw [Sieve.universallyEffectiveEpimorphic_iff_forall_isSheafFor_yoneda]
  refine ⟨fun hS W Y g ↦ Sheaf.isSheaf_yoneda_obj W _
      ((Sheaf.canonicalTopology C).pullback_stable g hS),
    fun hS ↦ Sheaf.mem_finestTopology_of_forall_isSheafFor ?_⟩
  rintro P ⟨W, rfl⟩ Y g
  exact hS W g

/-- The sieve generated by a presieve `R` on `X : C` belongs to `Sheaf.canonicalTopology C X` if and
only if `R` is universally effective epimorphic. -/
theorem Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic {X : C}
    (R : Presieve X) :
    Sieve.generate R ∈ Sheaf.canonicalTopology C X ↔ Presieve.UniversallyEffectiveEpimorphic R :=
  Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic (Sieve.generate R)

/-- Every universally effective epimorphic sieve is effective epimorphic. -/
theorem Sieve.UniversallyEffectiveEpimorphic.effectiveEpimorphic {X : C} {S : Sieve X}
    (hS : Sieve.UniversallyEffectiveEpimorphic S) : S.EffectiveEpimorphic := by
  simpa using hS (𝟙 X)

/-- Every universally effective epimorphic presieve is effective epimorphic. -/
theorem Presieve.UniversallyEffectiveEpimorphic.effectiveEpimorphic {X : C} {R : Presieve X}
    (hR : Presieve.UniversallyEffectiveEpimorphic R) : R.EffectiveEpimorphic :=
  Sieve.UniversallyEffectiveEpimorphic.effectiveEpimorphic hR

/-- Every covering sieve of the canonical Grothendieck topology `Sheaf.canonicalTopology C` is
effective epimorphic. -/
theorem Sheaf.effectiveEpimorphic_of_mem_canonicalTopology {X : C} {S : Sieve X}
    (hS : S ∈ Sheaf.canonicalTopology C X) : S.EffectiveEpimorphic :=
  ((Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic S).mp hS).effectiveEpimorphic

/-- The maximal sieve `⊤ : Sieve X` on any object `X : C` is universally effective epimorphic. -/
theorem Sieve.UniversallyEffectiveEpimorphic.top (X : C) :
    Sieve.UniversallyEffectiveEpimorphic (⊤ : Sieve X) :=
  (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic ⊤).mp
    ((Sheaf.canonicalTopology C).top_mem' X)

/-- Universally effective epimorphic sieves are stable under pullback along arbitrary morphisms. -/
theorem Sieve.UniversallyEffectiveEpimorphic.pullback {X Y : C} {S : Sieve X}
    (hS : Sieve.UniversallyEffectiveEpimorphic S) (f : Y ⟶ X) :
    Sieve.UniversallyEffectiveEpimorphic (S.pullback f) := by
  intro Z g
  rw [← Sieve.pullback_comp]
  exact hS (g ≫ f)

/-- Grothendieck transitivity for universally effective epimorphic sieves: if `S` is universally
effective epimorphic on `X` and `R.pullback f` is universally effective epimorphic for every arrow
`f` in `S`, then `R` is universally effective epimorphic. -/
theorem Sieve.UniversallyEffectiveEpimorphic.transitive {X : C} {S R : Sieve X}
    (hS : Sieve.UniversallyEffectiveEpimorphic S)
    (hR : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, S f → Sieve.UniversallyEffectiveEpimorphic (R.pullback f)) :
    Sieve.UniversallyEffectiveEpimorphic R := by
  rw [← Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic] at hS ⊢
  exact (Sheaf.canonicalTopology C).transitive hS R fun Y f hf ↦
    (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic (R.pullback f)).mpr (hR hf)

/-- Upward closure of universally effective epimorphic sieves: if `S ≤ S'` and `S` is universally
effective epimorphic, then `S'` is universally effective epimorphic. -/
theorem Sieve.UniversallyEffectiveEpimorphic.mono {X : C} {S S' : Sieve X} (hle : S ≤ S')
    (hS : Sieve.UniversallyEffectiveEpimorphic S) : Sieve.UniversallyEffectiveEpimorphic S' := by
  rw [← Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic] at hS ⊢
  exact (Sheaf.canonicalTopology C).superset_covering hle hS

/-- Binary intersection closure of universally effective epimorphic sieves. -/
theorem Sieve.UniversallyEffectiveEpimorphic.inter {X : C} {S R : Sieve X}
    (hS : Sieve.UniversallyEffectiveEpimorphic S) (hR : Sieve.UniversallyEffectiveEpimorphic R) :
    Sieve.UniversallyEffectiveEpimorphic (S ⊓ R) := by
  rw [← Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic] at hS hR ⊢
  exact (Sheaf.canonicalTopology C).intersection_covering hS hR

/-- Upward closure of universally effective epimorphic presieves. -/
theorem Presieve.UniversallyEffectiveEpimorphic.mono {X : C} {R R' : Presieve X} (hle : R ≤ R')
    (hR : Presieve.UniversallyEffectiveEpimorphic R) :
    Presieve.UniversallyEffectiveEpimorphic R' :=
  Sieve.UniversallyEffectiveEpimorphic.mono (Sieve.giGenerate.gc.monotone_l hle) hR

/-- Every covering sieve of a subcanonical Grothendieck topology `J` is universally effective
epimorphic. -/
theorem GrothendieckTopology.universallyEffectiveEpimorphic_of_mem_of_subcanonical
    {J : GrothendieckTopology C} [J.Subcanonical] {X : C} {S : Sieve X} (hS : S ∈ J X) :
    Sieve.UniversallyEffectiveEpimorphic S :=
  (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic S).mp (J.le_canonical X hS)

/-- Every covering sieve of a subcanonical Grothendieck topology `J` is effective epimorphic. -/
theorem GrothendieckTopology.effectiveEpimorphic_of_mem_of_subcanonical
    {J : GrothendieckTopology C} [J.Subcanonical] {X : C} {S : Sieve X} (hS : S ∈ J X) :
    S.EffectiveEpimorphic :=
  (GrothendieckTopology.universallyEffectiveEpimorphic_of_mem_of_subcanonical
    hS).effectiveEpimorphic

/-- A Grothendieck topology `J` on `C` is subcanonical if and only if every `J`-covering sieve is
universally effective epimorphic. -/
theorem GrothendieckTopology.subcanonical_iff_forall_universallyEffectiveEpimorphic
    (J : GrothendieckTopology C) :
    J.Subcanonical ↔
      ∀ ⦃X : C⦄ {S : Sieve X}, S ∈ J X → Sieve.UniversallyEffectiveEpimorphic S :=
  ⟨fun _ _ _ hS ↦ GrothendieckTopology.universallyEffectiveEpimorphic_of_mem_of_subcanonical hS,
    fun h ↦ ⟨fun _ S hS ↦
      (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic S).mpr (h hS)⟩⟩

end CanonicalCharacterization

section SingletonAndFamily

variable {C : Type u} [Category.{v} C]

/-- Pulling back the principal sieve generated by `f : Y ⟶ X` along `g : Z ⟶ X` yields the principal
sieve generated by `pullback.fst g f`. -/
theorem Sieve.pullback_generate_singleton {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ X) [HasPullback g f] :
    (Sieve.generate (Presieve.singleton f)).pullback g =
      Sieve.generate (Presieve.singleton (pullback.fst g f)) := by
  refine Sieve.ext fun W u ↦ ⟨?_, ?_⟩
  · rintro ⟨_, v, _, ⟨⟩, hvp⟩
    exact ⟨Limits.pullback g f, pullback.lift u v hvp.symm, pullback.fst g f,
      Presieve.singleton.mk, pullback.lift_fst u v hvp.symm⟩
  · rintro ⟨_, v, _, ⟨⟩, rfl⟩
    exact ⟨_, v ≫ pullback.snd g f, f, Presieve.singleton.mk, by
      rw [assoc, ← pullback.condition, ← assoc]⟩

/-- Pulling back `Sieve.generateSingleton f` along `g : Z ⟶ X` yields
`Sieve.generateSingleton (pullback.fst g f)`. -/
theorem Sieve.pullback_generateSingleton {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ X) [HasPullback g f] :
    (Sieve.generateSingleton f).pullback g = Sieve.generateSingleton (pullback.fst g f) := by
  rw [← Sieve.generateSingleton_eq, ← Sieve.generateSingleton_eq,
    Sieve.pullback_generate_singleton]

/-- Pulling back `Sieve.ofArrows X π` generated by an indexed family `π` along `g : B' ⟶ B` yields
the sieve generated by the pulled-back family `fun a ↦ pullback.fst g (π a)`. -/
theorem Sieve.pullback_ofArrows {B B' : C} {α : Type*} (X : α → C) (π : (a : α) → X a ⟶ B)
    (g : B' ⟶ B) [∀ a, HasPullback g (π a)] :
    (Sieve.ofArrows X π).pullback g =
      Sieve.ofArrows (fun a ↦ Limits.pullback g (π a)) (fun a ↦ pullback.fst g (π a)) := by
  ext W u
  simp only [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
  constructor
  · rintro ⟨a, v, huv⟩
    exact ⟨a, pullback.lift u v huv, (pullback.lift_fst u v huv).symm⟩
  · rintro ⟨a, l, rfl⟩
    exact ⟨a, l ≫ pullback.snd g (π a), by rw [assoc, pullback.condition, assoc]⟩

/-- When pullbacks along `f : Y ⟶ X` exist, the singleton presieve `Presieve.singleton f` is
universally effective epimorphic if and only if `f` is a universally effective epimorphism. -/
theorem Presieve.universallyEffectiveEpimorphic_singleton_iff {X Y : C} (f : Y ⟶ X)
    [HasPullbacksAlong f] :
    Presieve.UniversallyEffectiveEpimorphic (Presieve.singleton f) ↔ UniversalEffectiveEpi f := by
  rw [Presieve.universallyEffectiveEpimorphic_iff, Sieve.universallyEffectiveEpimorphic_iff,
    universalEffectiveEpi_iff_forall_pullback_fst]
  refine forall_congr' fun Z ↦ forall_congr' fun g ↦ ?_
  rw [Sieve.pullback_generate_singleton, ← Sieve.effectiveEpimorphic_singleton]

/-- When pullbacks along `f : Y ⟶ X` exist, `Sieve.generateSingleton f` is universally effective
epimorphic if and only if `f` is a universally effective epimorphism. -/
theorem Sieve.universallyEffectiveEpimorphic_generateSingleton_iff {X Y : C} (f : Y ⟶ X)
    [HasPullbacksAlong f] :
    Sieve.UniversallyEffectiveEpimorphic (Sieve.generateSingleton f) ↔
      UniversalEffectiveEpi f := by
  rw [← Sieve.generateSingleton_eq, ← Presieve.universallyEffectiveEpimorphic_iff,
    Presieve.universallyEffectiveEpimorphic_singleton_iff]

/-- **Singleton Coverings in the Canonical Topology.** When pullbacks along `f : Y ⟶ X` exist (in
particular, in any category with pullbacks), the principal sieve
`Sieve.generate (Presieve.singleton f)` belongs to `Sheaf.canonicalTopology C X` if and only if `f`
is a universally effective epimorphism. -/
theorem Sheaf.singleton_mem_canonicalTopology_iff {X Y : C} (f : Y ⟶ X) [HasPullbacksAlong f] :
    Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology C X ↔
      UniversalEffectiveEpi f := by
  rw [Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    Presieve.universallyEffectiveEpimorphic_singleton_iff]

/-- When pullbacks along `f : Y ⟶ X` exist, `Sieve.generateSingleton f` belongs to
`Sheaf.canonicalTopology C X` if and only if `f` is a universally effective epimorphism. -/
theorem Sheaf.generateSingleton_mem_canonicalTopology_iff {X Y : C} (f : Y ⟶ X)
    [HasPullbacksAlong f] :
    Sieve.generateSingleton f ∈ Sheaf.canonicalTopology C X ↔ UniversalEffectiveEpi f := by
  rw [← Sieve.generateSingleton_eq, Sheaf.singleton_mem_canonicalTopology_iff]

/-- In a category with pullbacks, the family presieve `Presieve.ofArrows X π` is universally
effective epimorphic if and only if `π` is a universally effective epimorphic family. -/
theorem Presieve.universallyEffectiveEpimorphic_ofArrows_iff [HasPullbacks C] {B : C} {α : Type*}
    (X : α → C) (π : (a : α) → X a ⟶ B) :
    Presieve.UniversallyEffectiveEpimorphic (Presieve.ofArrows X π) ↔
      UniversalEffectiveEpiFamily X π := by
  rw [Presieve.universallyEffectiveEpimorphic_iff, Sieve.universallyEffectiveEpimorphic_iff,
    universalEffectiveEpiFamily_iff_forall_pullback_fst]
  refine forall_congr' fun B' ↦ forall_congr' fun g ↦ ?_
  rw [← Sieve.effectiveEpimorphic_family]
  exact (congrArg Sieve.EffectiveEpimorphic (Sieve.pullback_ofArrows X π g)).to_iff

/-- **Family Coverings in the Canonical Topology.** In a category with pullbacks, the generated
sieve `Sieve.ofArrows X π` belongs to `Sheaf.canonicalTopology C B` if and only if `π` is a
universally effective epimorphic family. -/
theorem Sheaf.ofArrows_mem_canonicalTopology_iff [HasPullbacks C] {B : C} {α : Type*} (X : α → C)
    (π : (a : α) → X a ⟶ B) :
    Sieve.ofArrows X π ∈ Sheaf.canonicalTopology C B ↔ UniversalEffectiveEpiFamily X π := by
  rw [Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    Presieve.universallyEffectiveEpimorphic_ofArrows_iff]

/-- For a universally effective epimorphism `q : X ⟶ Y` with pullbacks along `q` and any kernel pair
`p₁ p₂ : R ⟶ X` of `q`, the canonical Yoneda embedding `(Sheaf.canonicalTopology C).yoneda` sends
the kernel-pair cofork `R ⇉ X ⟶ Y` to a coequalizer in
`Sheaf (Sheaf.canonicalTopology C) (Type v)`. -/
noncomputable def IsKernelPair.isColimitCanonicalYonedaCofork {R X Y : C} {p₁ p₂ : R ⟶ X}
    {q : X ⟶ Y} (h : IsKernelPair q p₁ p₂) [HasPullbacksAlong q] [UniversalEffectiveEpi q] :
    IsColimit (Cofork.ofπ ((Sheaf.canonicalTopology C).yoneda.map q)
      (by simp only [← Functor.map_comp, h.w]) :
      Cofork ((Sheaf.canonicalTopology C).yoneda.map p₁)
        ((Sheaf.canonicalTopology C).yoneda.map p₂)) :=
  IsKernelPair.isColimitYonedaCofork (Sheaf.canonicalTopology C) h
    ((Sheaf.singleton_mem_canonicalTopology_iff q).mpr inferInstance)

/-- **Canonical Yoneda Coequalizer.** When pullbacks along a universally effective epimorphism
`q : X ⟶ Y` exist (in particular, in any category with pullbacks), the canonical Yoneda embedding
`(Sheaf.canonicalTopology C).yoneda` sends the chosen kernel-pair cofork
`pullback q q ⇉ X ⟶ Y` to a coequalizer in `Sheaf (Sheaf.canonicalTopology C) (Type v)`. -/
noncomputable def Sheaf.isColimitCoforkCanonicalYoneda {X Y : C} (q : X ⟶ Y) [HasPullbacksAlong q]
    [UniversalEffectiveEpi q] :
    IsColimit (Cofork.ofπ ((Sheaf.canonicalTopology C).yoneda.map q)
      (by simp only [← Functor.map_comp, pullback.condition]) :
      Cofork ((Sheaf.canonicalTopology C).yoneda.map (pullback.fst q q))
        ((Sheaf.canonicalTopology C).yoneda.map (pullback.snd q q))) :=
  IsKernelPair.isColimitCanonicalYonedaCofork (IsPullback.of_hasPullback q q)

/-- The canonical Yoneda embedding `(Sheaf.canonicalTopology C).yoneda` maps every universally
effective epimorphism `q : X ⟶ Y` with pullbacks along `q` to a regular epimorphism in
`Sheaf (Sheaf.canonicalTopology C) (Type v)`. -/
theorem Sheaf.isRegularEpi_canonicalYoneda_map {X Y : C} (q : X ⟶ Y) [HasPullbacksAlong q]
    [UniversalEffectiveEpi q] :
    IsRegularEpi ((Sheaf.canonicalTopology C).yoneda.map q) :=
  ⟨⟨{
    W := (Sheaf.canonicalTopology C).yoneda.obj (pullback q q)
    left := (Sheaf.canonicalTopology C).yoneda.map (pullback.fst q q)
    right := (Sheaf.canonicalTopology C).yoneda.map (pullback.snd q q)
    w := by simp only [← Functor.map_comp, pullback.condition]
    isColimit := Sheaf.isColimitCoforkCanonicalYoneda q }⟩⟩

/-- The canonical Yoneda embedding `(Sheaf.canonicalTopology C).yoneda` maps every universally
effective epimorphism `q : X ⟶ Y` with pullbacks along `q` to an effective epimorphism in
`Sheaf (Sheaf.canonicalTopology C) (Type v)`. -/
theorem Sheaf.instEffectiveEpiCanonicalYonedaMap {X Y : C} (q : X ⟶ Y) [HasPullbacksAlong q]
    [UniversalEffectiveEpi q] :
    EffectiveEpi ((Sheaf.canonicalTopology C).yoneda.map q) := by
  have : IsRegularEpi ((Sheaf.canonicalTopology C).yoneda.map q) :=
    Sheaf.isRegularEpi_canonicalYoneda_map q
  infer_instance

attribute [scoped instance] Sheaf.instEffectiveEpiCanonicalYonedaMap

end SingletonAndFamily

section SubcanonicalComparisons

section GeneralCategory

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- On any preregular category `C`, the regular Grothendieck topology is coarser than the canonical
Grothendieck topology: `regularTopology C ≤ Sheaf.canonicalTopology C`. -/
theorem regularTopology_le_canonicalTopology [Preregular C] :
    regularTopology C ≤ Sheaf.canonicalTopology C :=
  (regularTopology C).le_canonical

/-- On any preregular category `C`, every effective epimorphism `f : Y ⟶ X` generates a covering
sieve of `Sheaf.canonicalTopology C`. -/
theorem Sheaf.singleton_mem_canonicalTopology_of_effectiveEpi [Preregular C] {X Y : C} (f : Y ⟶ X)
    [EffectiveEpi f] :
    Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology C X := by
  apply regularTopology_le_canonicalTopology C
  exact regularTopology.mem_sieves_of_hasEffectiveEpi _
    ⟨Y, f, inferInstance, Y, 𝟙 Y, f, Presieve.singleton.mk, id_comp f⟩

/-- On any preregular category `C`, the principal sieve generated by an effective epimorphism
`f : Y ⟶ X` is universally effective epimorphic. -/
theorem Sieve.universallyEffectiveEpimorphic_generate_singleton_of_effectiveEpi [Preregular C]
    {X Y : C} (f : Y ⟶ X) [EffectiveEpi f] :
    Sieve.UniversallyEffectiveEpimorphic (Sieve.generate (Presieve.singleton f)) :=
  (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic _).mp
    (Sheaf.singleton_mem_canonicalTopology_of_effectiveEpi f)

/-- On any preregular category `C`, the singleton presieve of an effective epimorphism `f : Y ⟶ X`
is universally effective epimorphic. -/
theorem Presieve.universallyEffectiveEpimorphic_singleton_of_effectiveEpi [Preregular C]
    {X Y : C} (f : Y ⟶ X) [EffectiveEpi f] :
    Presieve.UniversallyEffectiveEpimorphic (Presieve.singleton f) :=
  Sieve.universallyEffectiveEpimorphic_generate_singleton_of_effectiveEpi f

/-- On a regular category `C`, a morphism `f : Y ⟶ X` is a regular epimorphism if and only if its
principal sieve `Sieve.generate (Presieve.singleton f)` belongs to `regularTopology C X`. -/
theorem Regular.isRegularEpi_iff_singleton_mem_regularTopology [Regular C] {X Y : C} (f : Y ⟶ X) :
    IsRegularEpi f ↔ Sieve.generate (Presieve.singleton f) ∈ regularTopology C X := by
  refine ⟨fun hf ↦ ?_, fun hmem ↦ ?_⟩
  · have : EffectiveEpi f := (isRegularEpi_iff_effectiveEpi f).mp hf
    exact regularTopology.mem_sieves_of_hasEffectiveEpi _
      ⟨Y, f, inferInstance, Y, 𝟙 Y, f, Presieve.singleton.mk, id_comp f⟩
  · have hcan : Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology C X :=
      regularTopology_le_canonicalTopology C X hmem
    have : UniversalEffectiveEpi f := (Sheaf.singleton_mem_canonicalTopology_iff f).mp hcan
    exact (universalEffectiveEpi_iff_isRegularEpi_of_regular f).mp inferInstance

/-- On a regular category `C`, a morphism `f : Y ⟶ X` is a regular epimorphism if and only if its
principal sieve `Sieve.generate (Presieve.singleton f)` belongs to `Sheaf.canonicalTopology C X`. -/
theorem Regular.isRegularEpi_iff_singleton_mem_canonicalTopology [Regular C] {X Y : C}
    (f : Y ⟶ X) :
    IsRegularEpi f ↔ Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology C X := by
  rw [← universalEffectiveEpi_iff_isRegularEpi_of_regular,
    Sheaf.singleton_mem_canonicalTopology_iff]

/-- On a regular category `C`, the principal sieve `Sieve.generate (Presieve.singleton f)` belongs
to `regularTopology C X` if and only if it belongs to `Sheaf.canonicalTopology C X`. -/
theorem Regular.singleton_mem_regularTopology_iff_mem_canonicalTopology [Regular C] {X Y : C}
    (f : Y ⟶ X) :
    Sieve.generate (Presieve.singleton f) ∈ regularTopology C X ↔
      Sieve.generate (Presieve.singleton f) ∈ Sheaf.canonicalTopology C X := by
  rw [← Regular.isRegularEpi_iff_singleton_mem_regularTopology,
    Regular.isRegularEpi_iff_singleton_mem_canonicalTopology]

variable (C) in
/-- On any precoherent category `C`, the coherent Grothendieck topology is coarser than the
canonical Grothendieck topology: `coherentTopology C ≤ Sheaf.canonicalTopology C`. -/
theorem coherentTopology_le_canonicalTopology [Precoherent C] :
    coherentTopology C ≤ Sheaf.canonicalTopology C :=
  (coherentTopology C).le_canonical

/-- On any precoherent category `C`, every finite effective epimorphic family
`π : (a : α) → X a ⟶ B` generates a covering sieve of `Sheaf.canonicalTopology C`. -/
theorem Sheaf.ofArrows_mem_canonicalTopology_of_effectiveEpiFamily [Precoherent C] {B : C}
    {α : Type*} [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B) [EffectiveEpiFamily X π] :
    Sieve.ofArrows X π ∈ Sheaf.canonicalTopology C B := by
  apply coherentTopology_le_canonicalTopology C
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hpres :
      Presieve.ofArrows (fun i : Fin n ↦ X (e.symm i)) (fun i ↦ π (e.symm i)) =
        Presieve.ofArrows X π := by
    funext Z f
    refine propext ⟨?_, ?_⟩
    · rintro ⟨i⟩
      exact ⟨e.symm i⟩
    · rintro ⟨a⟩
      obtain ⟨i, rfl⟩ := e.symm.surjective a
      exact ⟨i⟩
  have heff : EffectiveEpiFamily (fun i : Fin n ↦ X (e.symm i)) (fun i ↦ π (e.symm i)) := by
    rw [← Sieve.effectiveEpimorphic_family, hpres, Sieve.effectiveEpimorphic_family]
    infer_instance
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨Fin n, inferInstance, fun i ↦ X (e.symm i), fun i ↦ π (e.symm i), heff,
      fun i ↦ Sieve.ofArrows_mk X π (e.symm i)⟩

/-- On any precoherent category `C`, the presieve of any finite effective epimorphic family
`π : (a : α) → X a ⟶ B` is universally effective epimorphic. -/
theorem Presieve.universallyEffectiveEpimorphic_ofArrows_of_effectiveEpiFamily [Precoherent C]
    {B : C} {α : Type*} [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B) [EffectiveEpiFamily X π] :
    Presieve.UniversallyEffectiveEpimorphic (Presieve.ofArrows X π) :=
  (Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic _).mp
    (Sheaf.ofArrows_mem_canonicalTopology_of_effectiveEpiFamily X π)

variable (C) in
/-- On any finitary pre-extensive category `C`, the extensive Grothendieck topology is coarser than
the canonical Grothendieck topology: `extensiveTopology C ≤ Sheaf.canonicalTopology C`. -/
theorem extensiveTopology_le_canonicalTopology [FinitaryPreExtensive C] :
    extensiveTopology C ≤ Sheaf.canonicalTopology C :=
  (extensiveTopology C).le_canonical

/-- On any finitary pre-extensive category `C`, every finite family `π : (a : α) → X a ⟶ B` whose
coproduct comparison `Sigma.desc π` is an isomorphism generates a covering sieve of
`Sheaf.canonicalTopology C`. -/
theorem Sheaf.ofArrows_mem_canonicalTopology_of_isIso_sigmaDesc [FinitaryPreExtensive C] {B : C}
    {α : Type*} [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B) [hπ : IsIso (Sigma.desc π)] :
    Sieve.ofArrows X π ∈ Sheaf.canonicalTopology C B := by
  apply extensiveTopology_le_canonicalTopology C
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hπ' : IsIso (Sigma.desc (Cofan.mk B π).inj) := by simpa using hπ
  have hc : IsColimit (Cofan.mk B π) :=
    ((Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk B π)).mpr hπ').some
  have hc_re : IsColimit (Cofan.mk B fun i : Fin n ↦ π (e.symm i)) :=
    (IsColimit.whiskerEquivalenceEquiv (Discrete.equivalence e.symm)) hc
  have hiso_re : IsIso (Sigma.desc fun i : Fin n ↦ π (e.symm i)) := by
    simpa using (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
      (Cofan.mk B fun i : Fin n ↦ π (e.symm i))).mp ⟨hc_re⟩
  apply (extensiveCoverage C).mem_toGrothendieck_sieves_of_superset
    (R := Presieve.ofArrows (fun i : Fin n ↦ X (e.symm i)) (fun i ↦ π (e.symm i)))
  · rintro _ _ ⟨i⟩
    exact Sieve.ofArrows_mk X π (e.symm i)
  · exact ⟨Fin n, inferInstance, _, _, rfl, hiso_re⟩

/-- On any finitary pre-extensive category `C`, every finite family `π : (a : α) → X a ⟶ B` with
`[IsIso (Sigma.desc π)]` forms a universally effective epimorphic presieve. -/
theorem Presieve.universallyEffectiveEpimorphic_ofArrows_of_isIso_sigmaDesc
    [FinitaryPreExtensive C] {B : C} {α : Type*} [Finite α] (X : α → C) (π : (a : α) → X a ⟶ B)
    [IsIso (Sigma.desc π)] :
    Presieve.UniversallyEffectiveEpimorphic (Presieve.ofArrows X π) :=
  (Sheaf.generate_mem_canonicalTopology_iff_universallyEffectiveEpimorphic _).mp
    (Sheaf.ofArrows_mem_canonicalTopology_of_isIso_sigmaDesc X π)

end GeneralCategory

namespace Types

/-- In `Type u`, a sieve `S` on `X` is universally effective epimorphic if and only if the arrows in
`S` are jointly surjective onto `X`. -/
theorem universallyEffectiveEpimorphic_iff_surjective {X : Type u} (S : Sieve X) :
    Sieve.UniversallyEffectiveEpimorphic S ↔
      ∀ x : X, ∃ (Y : Type u) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x := by
  conv_lhs => rw [← Sieve.ofArrows_category S]
  rw [← Presieve.universallyEffectiveEpimorphic_iff,
    Presieve.universallyEffectiveEpimorphic_ofArrows_iff, Types.universalEffectiveEpiFamily_iff]
  refine forall_congr' fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨a, y, hy⟩
    exact ⟨a.obj.left, a.obj.hom, a.property, y, hy⟩
  · rintro ⟨Y, f, hf, y, hy⟩
    exact ⟨⟨Over.mk f, hf⟩, y, hy⟩

/-- In `Type u`, a sieve `S` on `X` belongs to `Sheaf.canonicalTopology (Type u) X` if and only if
the arrows in `S` are jointly surjective onto `X`. -/
theorem mem_canonicalTopology_iff_surjective {X : Type u} (S : Sieve X) :
    S ∈ Sheaf.canonicalTopology (Type u) X ↔
      ∀ x : X, ∃ (Y : Type u) (f : Y ⟶ X), S f ∧ ∃ y : Y, f y = x := by
  rw [Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic,
    Types.universallyEffectiveEpimorphic_iff_surjective]

end Types

section Witnesses

/-- Positive `[Nontrivial]` witness: on `Fin 2`, the maximal sieve is universally effective
epimorphic and belongs to `Sheaf.canonicalTopology Type (Fin 2)`. -/
theorem exists_nontrivial_universallyEffectiveEpimorphic :
    ∃ (X : Type) (S : Sieve X),
      Nontrivial X ∧ Sieve.UniversallyEffectiveEpimorphic S ∧
        S ∈ Sheaf.canonicalTopology Type X :=
  ⟨Fin 2, ⊤, inferInstance, Sieve.UniversallyEffectiveEpimorphic.top (Fin 2),
    (Sheaf.canonicalTopology Type).top_mem' (Fin 2)⟩

/-- Negative `[Nontrivial]` witness: on `Fin 2`, the non-empty sieve generated by the inclusion
`PUnit ⟶ Fin 2` sending `PUnit.unit ↦ 0` misses `1 : Fin 2`, hence is neither universally effective
epimorphic nor a covering sieve of `Sheaf.canonicalTopology Type`. -/
theorem exists_not_universallyEffectiveEpimorphic :
    ∃ (X : Type) (S : Sieve X),
      Nontrivial X ∧ S ≠ ⊥ ∧ ¬ Sieve.UniversallyEffectiveEpimorphic S ∧
        S ∉ Sheaf.canonicalTopology Type X := by
  let ι : PUnit ⟶ Fin 2 := TypeCat.ofHom fun _ ↦ 0
  let S : Sieve (Fin 2) := Sieve.generate (Presieve.singleton ι)
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hι : S ι := ⟨PUnit, 𝟙 PUnit, ι, Presieve.singleton.mk, id_comp ι⟩
    rw [hbot] at hι
    exact hι
  have hnot : ¬ Sieve.UniversallyEffectiveEpimorphic S := by
    rw [Types.universallyEffectiveEpimorphic_iff_surjective]
    intro hsurj
    obtain ⟨Y, f, ⟨Z, g, p, ⟨⟩, rfl⟩, _y, hy⟩ := hsurj 1
    have hval : (0 : Fin 2) = 1 := hy
    exact absurd (congrArg Fin.val hval) (by decide)
  refine ⟨Fin 2, S, inferInstance, hS_ne_bot, hnot, fun hmem ↦ hnot ?_⟩
  exact (Sheaf.mem_canonicalTopology_iff_universallyEffectiveEpimorphic S).mp hmem

end Witnesses

end SubcanonicalComparisons

end CategoryTheory

end PaperLib
